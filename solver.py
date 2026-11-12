"""
COMP3070 Symbolic AI - Coursework 1
Z3-based Exam Timetabling Solver

read_file() and the Instance class are taken from the module template, with
only minor fixes (a missing f-string prefix in an error message, a raw
string for the regex, a stray semicolon removed, and tolerance for trailing
whitespace and blank lines). Everything else is our own work.

Formulations:
    - Formulation A: Integer CSP encoding (Baseline)
    - Formulation B: Boolean one-hot encoding with pseudo-Boolean constraints (Fast)
    - Formulation C: Slot-only encoding; rooms handled by Hall's condition (Compact)

Usage:
    python solver.py instances/sat1.txt                 # Run Formulation C (default, fastest)
    python solver.py -f a instances/sat1.txt            # Run Formulation A
    python solver.py -f b instances/sat1.txt            # Run Formulation B
    python solver.py -v instances/sat1.txt              # Also print file name and verification result
    python solver.py --timeout 60 instances/sat1.txt    # Give up after 60 s and print 'unknown'
    python solver.py --extended instances/sat1.txt      # Run with extended constraints X1-X3
    python solver.py --extended --constraints X1,X3 instances/sat1.txt   # Only some of X1-X3
    python solver.py --extended --invigilators 2 --max-per-day 2 instances/sat9.txt   # Tune X1-X3
    python solver.py --check-unique instances/sat1.txt  # Check if solution is unique
    python solver.py --explain instances/unsat1.txt     # Explain unsat with a reduced UNSAT core
    python solver.py --stats instances/sat1.txt         # Print Z3 statistics (conflicts/decisions)
    python solver.py --test                             # Run the test suite
    python solver.py --benchmark                        # Scaling experiment A vs B vs C

    A bare file name that does not exist (e.g. sat1.txt) is also looked up
    in the instances/ folder next to this script.

------------------------------------------------------------------------------
Notation (matches the report)
    E = {0..|E|-1}  exams        S = {0..|S|-1}  students
    T = {0..|T|-1}  slots        R = {0..|R|-1}  rooms
    c(r)            capacity of room r
    n(e)            number of students taking exam e
    St(s)           set of exams taken by student s

Decision variables
    Formulation A (Z3 Ints)
        slot[e] in T    the slot exam e is timetabled in
        room[e] in R    the room exam e is timetabled in
    Formulation B (Z3 Bools)
        x[e,t,r]        exam e is held in slot t, room r (only created if c(r) >= n(e))
        y[e][t]         auxiliary: exam e is held in slot t (in any room)
    Formulation C (Z3 Bools)
        y[e][t]         exam e is held in slot t; rooms are assigned after solving

Main constraints (always on - these define correctness)
    C1  each exam in exactly one room and one slot
    C2  at most one exam per (room, slot)
    C3  room capacity: n(e) <= c(r) for the room r of exam e
    C4  no consecutive slots for a student
    C5  no two exams in the same slot for a student
        (C4 + C5 together give |slot[a] - slot[b]| > 1 for a,b in St(s))

Additional constraints (only with --extended; parameters in ExtendedConfig)
    X1  invigilator limit: at most k exams may run in any one slot
    X2  room unavailability: some rooms cannot be used in some slots
    X3  daily load: a student sits at most m exams per day (slots grouped into days)
------------------------------------------------------------------------------
"""
from z3 import *
import argparse
import csv
import glob
import io
import itertools
import os
import random
import re
import time
import unittest
from collections import defaultdict
from contextlib import redirect_stdout
from itertools import combinations


# ============ Template code (minor fixes only) =======================
class Instance:
    def __init__(self):
        self.number_of_students = 0
        self.number_of_exams = 0
        self.number_of_slots = 0
        self.number_of_rooms = 0
        self.room_capacities = []
        self.exams_to_students = []


def read_file(filename):
    def read_attribute(name):
        line = f.readline()
        match = re.match(f'{name}:\\s*(\\d+)\\s*$', line)   # our fix: allow trailing spaces
        if match:
            return int(match.group(1))
        else:
            raise Exception(f"Could not parse line {line}; expected the {name} attribute")

    instance = Instance()
    with open(filename) as f:
        instance.number_of_students = read_attribute("Number of students")
        instance.number_of_exams = read_attribute("Number of exams")
        instance.number_of_slots = read_attribute("Number of slots")
        instance.number_of_rooms = read_attribute("Number of rooms")

        for r in range(instance.number_of_rooms):
            instance.room_capacities.append(read_attribute(f"Room {r} capacity"))

        while True:
            l = f.readline()
            if l == "":
                break
            if l.strip() == "":   # our fix: skip blank lines (e.g. a trailing empty line)
                continue
            m = re.match(r'^\s*(\d+)\s+(\d+)\s*$', l)
            if m:
                instance.exams_to_students.append((int(m.group(1)), int(m.group(2))))
            else:
                raise Exception(f'Failed to parse this line: {l}')

    return instance
# =================== End of template code ============================


EXTENDED_CONSTRAINTS = ("X1", "X2", "X3")


class ExtendedConfig:
    """Parameters for the additional constraints X1-X3.

    The instance files carry no data for these, so the defaults are chosen
    to be realistic but are only applied with --extended. This keeps the
    core sat/unsat answers identical to the specification on unseen instances.
    Every parameter can be overridden from the command line, and `enabled`
    selects which of X1-X3 are added.

    The sample instances are small and tightly packed, so each of X1-X3 on
    its own already turns some sat samples unsat (e.g. sat4 needs both rooms
    in its only slot, so any invigilator limit below 2 breaks it). That is
    the intended effect of a binding constraint; --explain names the cause.
    """
    def __init__(self, inst, enabled=EXTENDED_CONSTRAINTS):
        self.enabled = set(enabled)
        # X1: invigilators available per slot (default: one fewer than rooms, min 1)
        self.max_exams_per_slot = max(1, inst.number_of_rooms - 1)
        # X2: {room: set of slots it is unavailable}; default: the largest room
        #     (e.g. the main hall) is booked for another event in the first slot.
        #     Skipped with a single room, where it would just delete a slot.
        self.room_unavailable = {}
        if inst.number_of_rooms > 1 and inst.number_of_slots > 0:
            largest = max(range(inst.number_of_rooms), key=lambda r: inst.room_capacities[r])
            self.room_unavailable = {largest: {0}}
        # X3: slots per day and max exams per student per day. With 3 slots a
        #     day C4 already allows at most 2 (slots 0 and 2), so m = 1 is the
        #     value that actually adds a restriction.
        self.slots_per_day = 3
        self.max_exams_per_day = 1

    def number_of_days(self, T):
        return (T + self.slots_per_day - 1) // self.slots_per_day


# --------------------------- Preprocessing ---------------------------
def preprocess(inst):
    """Build the derived sets n(e) and St(s) from the (exam, student) pairs.

    ASSUMPTION: each data line is "<exam> <student>", as suggested by the
    attribute name exams_to_students. Duplicate lines are ignored (set).
    Raises ValueError if an exam number is outside 0..|E|-1.
    """
    students_of = defaultdict(set)   # exam    -> students
    exams_of = defaultdict(set)      # student -> exams  (St(s))
    for e, s in inst.exams_to_students:
        if not 0 <= e < inst.number_of_exams:
            raise ValueError(f"exam {e} (student {s}) is out of range: "
                             f"the instance declares {inst.number_of_exams} exam(s), numbered 0..{inst.number_of_exams - 1}")
        students_of[e].add(s)
        exams_of[s].add(e)
    n = [len(students_of[e]) for e in range(inst.number_of_exams)]

    # Conflict graph: two exams conflict if they share at least one student.
    # Using the set of conflicting pairs (instead of looping per student)
    # avoids adding the same constraint once for every shared student.
    conflicts = set()
    for exams in exams_of.values():
        for a, b in combinations(sorted(exams), 2):
            conflicts.add((a, b))
    return n, exams_of, conflicts


# --------------------------- Formulation A (Integer CSP) -------------
def build_model_a(inst, extended=False, cfg=None, track_unsat=False):
    """Formulation A: one Int slot[e] and one Int room[e] per exam.

    With track_unsat=True every constraint is added with a label so
    that solver.unsat_core() can name the constraints that cause unsat.
    """
    E, T, R = inst.number_of_exams, inst.number_of_slots, inst.number_of_rooms
    cap = inst.room_capacities
    n, exams_of, conflicts = preprocess(inst)

    s = Solver()
    if track_unsat:
        s.set("core.minimize", True)

    # Add a constraint, tracked under `label` when unsat cores are requested
    def add_c(expr, label):
        if track_unsat:
            s.assert_and_track(expr, label)
        else:
            s.add(expr)

    slot = [Int(f"slot_{e}") for e in range(E)]
    room = [Int(f"room_{e}") for e in range(E)]

    # C1: exactly one slot and one room per exam. Because slot[e] and room[e]
    #     are single integer variables, "exactly one" holds by construction;
    #     we only need to bound their domains.
    for e in range(E):
        add_c(slot[e] >= 0, f"C1_slot_lower_exam_{e}")
        add_c(slot[e] < T, f"C1_slot_upper_exam_{e}")
        add_c(room[e] >= 0, f"C1_room_lower_exam_{e}")
        add_c(room[e] < R, f"C1_room_upper_exam_{e}")

    # C3: capacity. Rather than an implication per room, restrict room[e]
    #     to the rooms that are big enough (preprocessing / domain filtering).
    #     If no room fits, Or([]) == False and the instance is unsat.
    for e in range(E):
        fitting = [room[e] == r for r in range(R) if cap[r] >= n[e]]
        add_c(Or(fitting), f"C3: exam {e} ({n[e]} students) must fit room")

    # C2: at most one exam per room per slot -> no two exams share both.
    for a, b in combinations(range(E), 2):
        add_c(Or(slot[a] != slot[b], room[a] != room[b]), f"C2: collision exams {a},{b}")

    # C4 + C5: for every pair of exams sharing a student, the slots must be
    #     at least 2 apart (C5 forbids difference 0, C4 forbids difference 1).
    for a, b in conflicts:
        add_c(slot[a] != slot[b], f"C5: student clash exams {a},{b} in same slot")
        add_c(slot[a] - slot[b] != 1, f"C4: student clash exams {a},{b} consecutive")
        add_c(slot[b] - slot[a] != 1, f"C4: student clash exams {b},{a} consecutive")

    if extended:
        cfg = cfg or ExtendedConfig(inst)
        # X1: invigilator limit - at most k exams per slot.
        #     (Z3's AtMost needs at least one literal, so skip it when E = 0.)
        if "X1" in cfg.enabled and E > 0:
            for t in range(T):
                add_c(AtMost(*[slot[e] == t for e in range(E)], cfg.max_exams_per_slot),
                      f"X1: at most {cfg.max_exams_per_slot} exams in slot {t}")
        # X2: room unavailability.
        if "X2" in cfg.enabled:
            for r, bad_slots in cfg.room_unavailable.items():
                for e in range(E):
                    for t in bad_slots:
                        add_c(Not(And(room[e] == r, slot[e] == t)),
                              f"X2: room {r} unavailable in slot {t} (exam {e})")
        # X3: daily load per student; day(e) = slot[e] / slots_per_day.
        if "X3" in cfg.enabled:
            for st, exams in exams_of.items():
                if len(exams) > cfg.max_exams_per_day:
                    for d in range(cfg.number_of_days(T)):
                        on_day = [slot[e] / cfg.slots_per_day == d for e in exams]
                        add_c(AtMost(*on_day, cfg.max_exams_per_day),
                              f"X3: student {st} at most {cfg.max_exams_per_day} exam(s) on day {d}")

    return s, (slot, room)


# --------------------------- Formulation B (Boolean One-Hot) ---------
def build_model_b(inst, extended=False, cfg=None, track_unsat=False):
    """Formulation B: one Bool x[e,t,r] per (exam, slot, room) assignment.

    Every constraint becomes a purely Boolean / pseudo-Boolean one, which
    Z3's SAT core handles directly (no integer arithmetic). Labels for
    unsat cores work the same way as in Formulation A.
    """
    E, T, R = inst.number_of_exams, inst.number_of_slots, inst.number_of_rooms
    cap = inst.room_capacities
    n, exams_of, conflicts = preprocess(inst)
    if extended:
        cfg = cfg or ExtendedConfig(inst)

    s = Solver()
    if track_unsat:
        s.set("core.minimize", True)

    # Add a constraint, tracked under `label` when unsat cores are requested
    def add_c(expr, label):
        if track_unsat:
            s.assert_and_track(expr, label)
        else:
            s.add(expr)

    # C3 by omission: only create x[e, t, r] if room capacity fits exam size
    x = {
        (e, t, r): Bool(f"x_{e}_{t}_{r}")
        for e in range(E) for t in range(T) for r in range(R)
        if cap[r] >= n[e]
    }
    # y[e][t] is true iff exam e is in slot t; lets C4/C5 talk about slots only
    y = [[Bool(f"y_{e}_{t}") for t in range(T)] for e in range(E)]

    # C1: exactly one (slot, room) per exam, as a pseudo-Boolean sum = 1.
    #     Since x only holds capacity-feasible rooms, this also enforces C3;
    #     if no room fits, the list is empty and the constraint is False.
    for e in range(E):
        lits = [(x[e, t, r], 1) for (ee, t, r) in x if ee == e]
        add_c(PbEq(lits, 1) if lits else BoolVal(False), f"C1_C3: exam {e} ({n[e]} students) needs valid room/slot")

    # Link y[e, t] <-> Or(x[e, t, r]). This is a definition, not a timetabling
    # rule, so it is never tracked and cannot appear in an unsat core.
    for e in range(E):
        for t in range(T):
            matching = [x[e, t, r] for r in range(R) if (e, t, r) in x]
            s.add(y[e][t] == Or(matching if matching else [False]))

    # C2: at most one exam per room per slot, as a cardinality constraint on
    #     each (t, r) cell. Cells with 0 or 1 candidate exams need no constraint.
    for t in range(T):
        for r in range(R):
            cell_lits = [x[e, t, r] for e in range(E) if (e, t, r) in x]
            if len(cell_lits) > 1:
                add_c(AtMost(*cell_lits, 1), f"C2: room {r} in slot {t}")

    add_slot_constraints(add_c, y, inst, conflicts, exams_of, cfg if extended else None)

    if extended:
        # X2: room unavailability - simply switch off the matching x variables.
        if "X2" in cfg.enabled:
            for r, bad_slots in cfg.room_unavailable.items():
                for e in range(E):
                    for t in bad_slots:
                        if (e, t, r) in x:
                            add_c(Not(x[e, t, r]), f"X2: room {r} unavailable in slot {t} (exam {e})")

    return s, (x, y)


def add_slot_constraints(add_c, y, inst, conflicts, exams_of, cfg=None):
    """Constraints that only talk about slots, shared by Formulations B and C:
    C4 + C5, and X1 + X3 when cfg is given. y[e][t] means "exam e is in slot t"."""
    E, T = inst.number_of_exams, inst.number_of_slots

    # C4 + C5: for every pair of conflicting exams, forbid them in the same
    #     slot (C5) and in adjacent slots t, t+1 in either order (C4).
    #     Each is a binary clause Not(y_a_t And y_b_t'), ideal for the SAT core.
    for a, b in conflicts:
        for t in range(T):
            add_c(Not(And(y[a][t], y[b][t])), f"C5: exams {a},{b} share student in slot {t}")
            if t + 1 < T:
                add_c(Not(And(y[a][t], y[b][t + 1])), f"C4: exams {a},{b} back-to-back at {t},{t+1}")
                add_c(Not(And(y[b][t], y[a][t + 1])), f"C4: exams {b},{a} back-to-back at {t},{t+1}")

    if cfg is None:
        return
    # X1: invigilator limit - at most k exams per slot.
    #     (Z3's AtMost needs at least one literal, so skip it when E = 0.)
    if "X1" in cfg.enabled and E > 0:
        for t in range(T):
            add_c(AtMost(*[y[e][t] for e in range(E)], cfg.max_exams_per_slot),
                  f"X1: at most {cfg.max_exams_per_slot} exams in slot {t}")
    # X3: daily load per student - count y over the slots of each day.
    if "X3" in cfg.enabled:
        for st, exams in exams_of.items():
            if len(exams) > cfg.max_exams_per_day:
                for d in range(cfg.number_of_days(T)):
                    day_slots = range(d * cfg.slots_per_day, min(T, (d + 1) * cfg.slots_per_day))
                    on_day = [y[e][t] for e in exams for t in day_slots]
                    add_c(AtMost(*on_day, cfg.max_exams_per_day),
                          f"X3: student {st} at most {cfg.max_exams_per_day} exam(s) on day {d}")


# --------------------------- Formulation C (Slot-only + Hall) --------
def build_model_c(inst, extended=False, cfg=None, track_unsat=False):
    """Formulation C: decide slots only; rooms are abstracted away.

    Variables: one Bool y[e][t] per (exam, slot) - no room variables at all,
    so the model has |E|*|T| variables instead of up to |E|*|T|*|R| (B).

    Why rooms can be dropped (C2 + C3 together): in a slot t, the exams must be
    matched to distinct available rooms they fit in. "Fits" is a threshold
    relation (e fits r iff c(r) >= n(e)), so the bipartite graph is nested and
    Hall's marriage theorem reduces to one counting condition per size v:

        |{e in slot t : n(e) >= v}|  <=  |{r available in t : c(r) >= v}|

    It is enough to check v = each distinct exam size. Each condition is a
    single AtMost over the y literals. When it holds, giving the i-th largest
    exam the i-th largest room is always valid (see assign_rooms), so a room
    assignment is recovered after solving without any search.
    """
    E, T, R = inst.number_of_exams, inst.number_of_slots, inst.number_of_rooms
    cap = inst.room_capacities
    n, exams_of, conflicts = preprocess(inst)
    if extended:
        cfg = cfg or ExtendedConfig(inst)

    s = Solver()
    if track_unsat:
        s.set("core.minimize", True)

    # Add a constraint, tracked under `label` when unsat cores are requested
    def add_c(expr, label):
        if track_unsat:
            s.assert_and_track(expr, label)
        else:
            s.add(expr)

    # Rooms usable in each slot, largest first (X2 removes closed rooms here)
    closed = cfg.room_unavailable if extended and "X2" in cfg.enabled else {}
    rooms_in = [sorted((r for r in range(R) if t not in closed.get(r, ())),
                       key=lambda r: -cap[r]) for t in range(T)]
    rooms_fitting = lambda rooms, v: sum(1 for r in rooms if cap[r] >= v)

    y = [[Bool(f"y_{e}_{t}") for t in range(T)] for e in range(E)]

    # C1: exactly one slot per exam (the room is fixed later by assign_rooms)
    for e in range(E):
        add_c(PbEq([(y[e][t], 1) for t in range(T)], 1) if T else BoolVal(False),
              f"C1: exam {e} needs exactly one slot")

    # C2 + C3 via Hall's condition, one cardinality constraint per (slot, size).
    # X2 is added as a second, tighter constraint over the open rooms only, so
    # an unsat core blames X2 (not C2_C3) when closed rooms are the real cause.
    for t in range(T):
        for v in sorted(set(n)):
            lits = [y[e][t] for e in range(E) if n[e] >= v]
            k_all = rooms_fitting(range(R), v)
            k_open = rooms_fitting(rooms_in[t], v)
            if len(lits) > k_all:   # otherwise the constraint can never be violated
                add_c(AtMost(*lits, k_all),
                      f"C2_C3: slot {t} has only {k_all} room(s) with capacity >= {v}")
            if k_open < k_all and len(lits) > k_open:
                add_c(AtMost(*lits, k_open),
                      f"X2: closures leave slot {t} only {k_open} room(s) with capacity >= {v}")

    add_slot_constraints(add_c, y, inst, conflicts, exams_of, cfg if extended else None)

    return s, (y, rooms_in, n, cap)


def assign_rooms(slot_of, rooms_in, n):
    """Greedy room assignment for Formulation C, done after Z3 has picked slots.
    In each slot, the i-th largest exam gets the i-th largest available room.
    Hall's condition with v = n(i-th exam) says at least i rooms have capacity
    >= n(i-th exam), so the i-th largest room always fits. Returns {exam: room}."""
    by_slot = defaultdict(list)
    for e, t in slot_of.items():
        by_slot[t].append(e)
    room_of = {}
    for t, exams in by_slot.items():
        for e, r in zip(sorted(exams, key=lambda e: -n[e]), rooms_in[t]):
            room_of[e] = r
    return room_of


def other_room_assignment_exists(timetable, rooms_in, n, cap):
    """Formulation C: can the rooms be changed while keeping every slot fixed?
    Because "fits" is nested, any other valid room matching can be reached
    by either moving one exam into a free room it fits, or swapping the rooms
    of two exams in the same slot that fit each other's rooms."""
    by_slot = defaultdict(list)
    for e, t, r in timetable:
        by_slot[t].append((e, r))
    for t, placed in by_slot.items():
        used = {r for _, r in placed}
        for e, r in placed:
            if any(r2 not in used and cap[r2] >= n[e] for r2 in rooms_in[t]):
                return True
        for (a, ra), (b, rb) in combinations(placed, 2):
            if cap[rb] >= n[a] and cap[ra] >= n[b]:
                return True
    return False


# --------------------------- Solver Execution ------------------------
def build_model(inst, formulation="a", extended=False, cfg=None, track_unsat=False):
    """Dispatch to Formulation A, B or C."""
    builder = {"a": build_model_a, "b": build_model_b, "c": build_model_c}[formulation]
    return builder(inst, extended=extended, cfg=cfg, track_unsat=track_unsat)


def decode(model, handles, formulation, inst):
    """Turn a Z3 model into a list of (exam, slot, room) triples."""
    if formulation == "c":
        # Z3 only chose slots; rooms are filled in greedily (always valid by Hall)
        y, rooms_in, n, _ = handles
        slot_of = {e: t for e in range(inst.number_of_exams)
                   for t in range(inst.number_of_slots) if is_true(model.eval(y[e][t]))}
        room_of = assign_rooms(slot_of, rooms_in, n)
        return [(e, slot_of[e], room_of[e]) for e in range(inst.number_of_exams)]
    if formulation == "b":
        # exactly one x[e,t,r] is true per exam (C1), so collect the true ones
        x, _ = handles
        return [(e, t, r) for (e, t, r), var in x.items() if is_true(model.eval(var))]
    slot, room = handles
    return [(e, model.eval(slot[e]).as_long(), model.eval(room[e]).as_long())
            for e in range(inst.number_of_exams)]


def another_timetable_exists(solver, handles, formulation, timetable):
    """Multiple solutions: block the found timetable and ask Z3 again.
    sat means a different timetable exists; unsat means it was unique.
    The blocking clause is added inside push/pop so the solver is left unchanged.
    Formulation C has no room variables, so it first checks (without Z3) whether
    the same slots allow other rooms, then asks Z3 for a different slot assignment."""
    if formulation == "c":
        _, rooms_in, n, cap = handles
        if other_room_assignment_exists(timetable, rooms_in, n, cap):
            return True
    solver.push()
    if formulation == "c":
        y = handles[0]
        solver.add(Or([Not(y[e][t]) for e, t, _ in timetable]))
    elif formulation == "b":
        x, _ = handles
        solver.add(Or([Not(x[e, t, r]) for e, t, r in timetable]))
    else:
        slot, room = handles
        solver.add(Or([Or(slot[e] != t, room[e] != r) for e, t, r in timetable]))
    result = solver.check()
    solver.pop()
    return result == sat


def z3_stat(stats, key, default=0):
    """Read one counter from a Z3 Statistics object (0 if Z3 did not record it)."""
    return stats.get_key_value(key) if key in stats.keys() else default


def solve(instance, formulation="c", extended=False, cfg=None, check_unique=False, explain=False,
          show_stats=False, verbose=False, timeout_s=None):
    """Build the chosen formulation, check it, and print the result.

    Output follows the specification: 'sat' + timetable, or 'unsat', then
    the time. verbose=True also prints the result of the independent check
    (a failed check is always printed). timeout_s makes Z3 give up and
    report 'unknown' instead of running indefinitely.

    Returns (result, timetable, elapsed_ms); timetable is a list of
    (exam, slot, room) triples, or None if the instance is not sat.
    """
    if extended:
        cfg = cfg or ExtendedConfig(instance)
    solver, handles = build_model(instance, formulation, extended=extended, cfg=cfg, track_unsat=explain)
    if timeout_s is not None:
        solver.set("timeout", int(timeout_s * 1000))   # Z3 expects milliseconds

    # Step 3 of the spec: time only the satisfiability check (Step 2),
    # not file reading, encoding or model extraction.
    start = time.perf_counter()
    result = solver.check()
    elapsed_ms = (time.perf_counter() - start) * 1000

    timetable = decode(solver.model(), handles, formulation, instance) if result == sat else None

    if result == sat:
        print("sat")
        print_timetable(timetable)
        problems = verify(instance, timetable, cfg if extended else None)
        if problems:
            print("VERIFICATION FAILED:\n  " + "\n  ".join(problems))
        elif verbose:
            checked = "main and additional" if extended else "main"
            print(f"Verified: all {checked} constraints hold")
    elif result == unknown:
        # Only happens on a timeout / resource limit; we cannot claim sat or unsat
        print(f"unknown ({solver.reason_unknown()})")
    else:
        print("unsat")
        # The unsat core is a subset of the labelled constraints that is
        # already unsatisfiable on its own, i.e. the reason there is no timetable.
        if explain:
            core = solver.unsat_core()
            # core.minimize shrinks the core but does not guarantee it is minimal
            print(f"\n--- Reduced UNSAT Core ({len(core)} constraints) ---")
            for c in core:
                print(f"  * {c}")

    print(f"Time taken: {elapsed_ms:.2f} ms")

    # Search effort counters, used to compare Formulations A, B and C
    if show_stats:
        print("\n--- Z3 Statistics ---")
        stats = solver.statistics()
        for k in ["conflicts", "decisions", "propagations", "restarts"]:
            if k in stats.keys():
                print(f"  {k}: {z3_stat(stats, k)}")

    if check_unique and result == sat:
        print("Another timetable exists" if another_timetable_exists(solver, handles, formulation, timetable)
              else "Timetable is unique")

    return result, timetable, elapsed_ms


def verify(inst, timetable, cfg=None):
    """Independent plain-Python check of C1-C5, and of the enabled X1-X3
    when cfg is given (does not use Z3).
    Returns a list of violation messages; empty means the timetable is valid."""
    n, exams_of, _ = preprocess(inst)
    where = {e: (t, r) for e, t, r in timetable}
    errors = []
    for e in range(inst.number_of_exams):                                   # C1
        if e not in where:
            errors.append(f"C1: exam {e} not scheduled")
            continue
        t, r = where[e]
        if not (0 <= t < inst.number_of_slots and 0 <= r < inst.number_of_rooms):
            errors.append(f"C1: exam {e} out of range")
        elif n[e] > inst.room_capacities[r]:                                # C3
            errors.append(f"C3: exam {e} ({n[e]} students) in room {r} (cap {inst.room_capacities[r]})")
    if errors:
        return errors   # the checks below assume every exam has a valid (slot, room)
    used = defaultdict(list)
    for e, (t, r) in where.items():                                         # C2
        used[(t, r)].append(e)
    errors += [f"C2: exams {es} share room {r}, slot {t}" for (t, r), es in used.items() if len(es) > 1]
    for st, exams in exams_of.items():                                      # C4, C5
        for a, b in combinations(sorted(exams), 2):
            d = abs(where[a][0] - where[b][0])
            if d == 0:
                errors.append(f"C5: student {st} has exams {a},{b} in the same slot")
            elif d == 1:
                errors.append(f"C4: student {st} has exams {a},{b} in consecutive slots")

    if cfg is None:
        return errors
    if "X1" in cfg.enabled:                                                 # X1
        per_slot = defaultdict(int)
        for t, _ in where.values():
            per_slot[t] += 1
        errors += [f"X1: {k} exams in slot {t} (limit {cfg.max_exams_per_slot})"
                   for t, k in per_slot.items() if k > cfg.max_exams_per_slot]
    if "X2" in cfg.enabled:                                                 # X2
        errors += [f"X2: exam {e} in room {r}, unavailable in slot {t}"
                   for e, (t, r) in where.items() if t in cfg.room_unavailable.get(r, ())]
    if "X3" in cfg.enabled:                                                 # X3
        for st, exams in exams_of.items():
            per_day = defaultdict(int)
            for e in exams:
                per_day[where[e][0] // cfg.slots_per_day] += 1
            errors += [f"X3: student {st} has {k} exams on day {d} (limit {cfg.max_exams_per_day})"
                       for d, k in per_day.items() if k > cfg.max_exams_per_day]
    return errors


def print_timetable(timetable):
    """Print one line per exam, ordered by slot then room."""
    for e, t, r in sorted(timetable, key=lambda x: (x[1], x[2])):
        print(f"Exam: {e:2d}  Room: {r:2d}  Slot: {t:2d}")


# --------------------------- Benchmark (A vs B vs C) -----------------
def generate_random_instance(filename, num_exams=30, num_students=50, num_slots=10, num_rooms=5, seed=42):
    """Write a random instance in the coursework .txt format."""
    rng = random.Random(seed)

    # Cap room capacities between 15 and 60
    room_capacities = [rng.randint(15, 60) for _ in range(num_rooms)]

    # Each student enrolls in k random exams (2 to 5)
    exams_to_students = []
    for s in range(num_students):
        k = rng.randint(2, min(5, num_exams))
        for e in rng.sample(range(num_exams), k):
            exams_to_students.append((e, s))

    with open(filename, "w") as f:
        f.write(f"Number of students: {num_students}\n")
        f.write(f"Number of exams: {num_exams}\n")
        f.write(f"Number of slots: {num_slots}\n")
        f.write(f"Number of rooms: {num_rooms}\n")
        for r, cap in enumerate(room_capacities):
            f.write(f"Room {r} capacity: {cap}\n")
        for e, s in exams_to_students:
            f.write(f"{e} {s}\n")


def benchmark_formulation(formulation, inst, runs=3):
    """Times solver.check() over several runs and reports the median run
    (its time and its conflict / decision counters)."""
    samples = []
    for _ in range(runs):
        solver, _ = build_model(inst, formulation)
        start = time.perf_counter()
        res = solver.check()
        elapsed = (time.perf_counter() - start) * 1000
        stats = solver.statistics()
        samples.append((elapsed, str(res), z3_stat(stats, "conflicts"), z3_stat(stats, "decisions")))

    samples.sort(key=lambda sample: sample[0])
    median_time, status, conflicts, decisions = samples[len(samples) // 2]
    return status, median_time, conflicts, decisions


def run_scaling_experiment(exam_sizes=(10, 20, 30, 40, 50), out_dir="benchmark_tests",
                           csv_file="scaling_results.csv"):
    os.makedirs(out_dir, exist_ok=True)
    results = []

    print(f"{'Exams':<8}{'Status':<8}{'Time A (ms)':<14}{'Time B (ms)':<14}{'Time C (ms)':<14}"
          f"{'A/B':<9}{'A/C':<9}")
    print("-" * 76)

    for E in exam_sizes:
        test_file = os.path.join(out_dir, f"test_{E}.txt")
        generate_random_instance(
            test_file,
            num_exams=E,
            num_students=E * 2,
            num_slots=max(5, E // 3),
            num_rooms=max(3, E // 5),
            seed=100 + E
        )

        inst = read_file(test_file)

        status_a, time_a, conf_a, dec_a = benchmark_formulation("a", inst)
        status_b, time_b, conf_b, dec_b = benchmark_formulation("b", inst)
        status_c, time_c, conf_c, dec_c = benchmark_formulation("c", inst)
        # All formulations model the same problem, so they must agree
        if not status_a == status_b == status_c:
            raise RuntimeError(f"{test_file}: A says {status_a}, B says {status_b}, C says {status_c}")

        speedup = time_a / time_b if time_b > 0 else 1.0
        speedup_c = time_a / time_c if time_c > 0 else 1.0
        print(f"{E:<8}{status_a:<8}{time_a:<14.2f}{time_b:<14.2f}{time_c:<14.2f}"
              f"{speedup:<9.2f}{speedup_c:<9.2f}")

        results.append({
            "Exams": E,
            "Result": status_a,
            "Time_A_ms": round(time_a, 2),
            "Time_B_ms": round(time_b, 2),
            "Time_C_ms": round(time_c, 2),
            "Speedup": round(speedup, 2),          # A / B
            "Speedup_C": round(speedup_c, 2),      # A / C
            "Conflicts_A": conf_a,
            "Conflicts_B": conf_b,
            "Conflicts_C": conf_c,
            "Decisions_A": dec_a,
            "Decisions_B": dec_b,
            "Decisions_C": dec_c
        })

    with open(csv_file, "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=results[0].keys())
        writer.writeheader()
        writer.writerows(results)

    print(f"\nBenchmark complete! Results saved to '{csv_file}'.")


# --------------------------- Tests -----------------------------------
INSTANCE_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "instances")


def random_instance(rng, max_exams=4, max_slots=4, max_rooms=3, max_students=5):
    """A small random Instance (kept small enough for brute force)."""
    inst = Instance()
    inst.number_of_exams = E = rng.randint(0, max_exams)
    inst.number_of_slots = rng.randint(0, max_slots)
    inst.number_of_rooms = R = rng.randint(1, max_rooms)
    inst.number_of_students = S = rng.randint(1, max_students)
    inst.room_capacities = [rng.randint(0, 4) for _ in range(R)]
    inst.exams_to_students = [(e, s) for e in range(E) for s in range(S) if rng.random() < 0.35]
    return inst


def brute_force_sat(inst, cfg=None):
    """Reference answer without Z3: try every assignment of exams to distinct
    (slot, room) cells and accept the first one verify() finds no fault with."""
    cells = [(t, r) for t in range(inst.number_of_slots) for r in range(inst.number_of_rooms)]
    for assignment in itertools.permutations(cells, inst.number_of_exams):
        timetable = [(e, t, r) for e, (t, r) in enumerate(assignment)]
        if not verify(inst, timetable, cfg):
            return True
    return False


def quiet_solve(inst, **kwargs):
    """solve() with its printed output captured and returned as well."""
    with redirect_stdout(io.StringIO()) as out:
        result = solve(inst, **kwargs)
    return result, out.getvalue()


class SolverTests(unittest.TestCase):

    def sample_files(self):
        files = sorted(glob.glob(os.path.join(INSTANCE_DIR, "sat*.txt")) +
                       glob.glob(os.path.join(INSTANCE_DIR, "unsat*.txt")))
        if not files:
            self.skipTest("no sample instances in instances/")
        return files

    def test_sample_instances(self):
        """Every provided instance gets the answer its file name promises, with all three formulations."""
        for fn in self.sample_files():
            expected = unsat if os.path.basename(fn).startswith("unsat") else sat
            inst = read_file(fn)
            for f in "abc":
                with self.subTest(file=os.path.basename(fn), formulation=f):
                    (result, timetable, _), _ = quiet_solve(inst, formulation=f)
                    self.assertEqual(result, expected)
                    if result == sat:
                        self.assertEqual(verify(inst, timetable), [])

    def test_against_brute_force(self):
        """All formulations agree with exhaustive search on random small instances."""
        rng = random.Random(1)
        for i in range(300):
            inst = random_instance(rng)
            expected = sat if brute_force_sat(inst) else unsat
            for f in "abc":
                with self.subTest(case=i, formulation=f):
                    (result, timetable, _), _ = quiet_solve(inst, formulation=f)
                    self.assertEqual(result, expected)
                    if result == sat:
                        self.assertEqual(verify(inst, timetable), [])

    def test_extended_against_brute_force(self):
        """Same check with X1-X3 switched on (one at a time and all together)."""
        rng = random.Random(2)
        subsets = [("X1",), ("X2",), ("X3",), EXTENDED_CONSTRAINTS]
        for i in range(150):
            inst = random_instance(rng, max_slots=5)
            cfg = ExtendedConfig(inst, enabled=subsets[i % len(subsets)])
            cfg.slots_per_day = rng.randint(1, 3)
            cfg.max_exams_per_day = rng.randint(1, 2)
            expected = sat if brute_force_sat(inst, cfg) else unsat
            for f in "abc":
                with self.subTest(case=i, formulation=f, enabled=sorted(cfg.enabled)):
                    (result, timetable, _), _ = quiet_solve(inst, formulation=f, extended=True, cfg=cfg)
                    self.assertEqual(result, expected)
                    if result == sat:
                        self.assertEqual(verify(inst, timetable, cfg), [])

    def test_unsat_cores_are_unsat(self):
        """The reported core really is unsatisfiable on its own."""
        for fn in self.sample_files():
            if not os.path.basename(fn).startswith("unsat"):
                continue
            inst = read_file(fn)
            for f in "abc":
                with self.subTest(file=os.path.basename(fn), formulation=f):
                    solver, _ = build_model(inst, f, track_unsat=True)
                    self.assertEqual(solver.check(), unsat)
                    core = solver.unsat_core()
                    self.assertTrue(len(core) > 0)
                    self.assertEqual(solver.check(*core), unsat)

    def test_unsat_core_names_x2(self):
        """When a closed room is the only reason for unsat, every formulation's core blames X2."""
        inst = Instance()
        inst.number_of_exams, inst.number_of_slots, inst.number_of_rooms = 1, 1, 2
        inst.room_capacities = [1, 5]
        inst.exams_to_students = [(0, 0), (0, 1), (0, 2)]   # 3 students: only room 1 fits
        cfg = ExtendedConfig(inst, enabled=("X2",))
        cfg.room_unavailable = {1: {0}}                      # ...and room 1 is closed in slot 0
        for f in "abc":
            with self.subTest(formulation=f):
                (result, _, _), out = quiet_solve(inst, formulation=f, extended=True, cfg=cfg, explain=True)
                self.assertEqual(result, unsat)
                self.assertIn("X2", out.split("UNSAT Core")[1])

    def test_check_unique(self):
        """sat1 (1 exam, 1 slot, 1 room) has one timetable; sat6 has several."""
        for name, unique in [("sat1.txt", True), ("sat6.txt", False)]:
            path = os.path.join(INSTANCE_DIR, name)
            if not os.path.exists(path):
                self.skipTest(f"{name} missing")
            for f in "abc":
                with self.subTest(file=name, formulation=f):
                    _, out = quiet_solve(read_file(path), formulation=f, check_unique=True)
                    self.assertIn("Timetable is unique" if unique else "Another timetable exists", out)

    def test_uniqueness_c_matches_b(self):
        """Formulation C decides uniqueness partly outside Z3 (room moves/swaps),
        so compare its answer with B, which blocks full (exam, slot, room) assignments."""
        rng = random.Random(3)
        for i in range(200):
            inst = random_instance(rng)
            answers = {}
            for f in "bc":
                (result, _, _), out = quiet_solve(inst, formulation=f, check_unique=True)
                answers[f] = (result, "Another timetable exists" in out)
            with self.subTest(case=i):
                self.assertEqual(answers["b"], answers["c"])

    def test_reader_and_input_checks(self):
        """Blank lines / trailing spaces are accepted; an out-of-range exam number is a clear error."""
        import tempfile
        header = ("Number of students: 2 \nNumber of exams: 1\nNumber of slots: 1\n"
                  "Number of rooms: 1\nRoom 0 capacity: 2\n")
        with tempfile.TemporaryDirectory() as d:
            ok, bad = os.path.join(d, "ok.txt"), os.path.join(d, "bad.txt")
            with open(ok, "w") as f:
                f.write(header + "0 0\n\n0 1\n\n")
            with open(bad, "w") as f:
                f.write(header + "0 0\n1 0\n")
            inst = read_file(ok)
            self.assertEqual(sorted(inst.exams_to_students), [(0, 0), (0, 1)])
            (result, _, _), _ = quiet_solve(inst)
            self.assertEqual(result, sat)
            with self.assertRaisesRegex(ValueError, "exam 1 .* out of range"):
                preprocess(read_file(bad))

    def test_verify_catches_violations(self):
        """verify() itself rejects each kind of broken timetable."""
        inst = Instance()
        inst.number_of_exams, inst.number_of_slots, inst.number_of_rooms = 2, 3, 2
        inst.room_capacities = [1, 2]
        inst.exams_to_students = [(0, 0), (0, 1), (1, 1)]     # exam 0: 2 students; exams 0,1 share student 1
        cases = {
            "C1": [(0, 0, 1)],                    # exam 1 missing
            "C3": [(0, 0, 0), (1, 2, 1)],         # exam 0 does not fit room 0
            "C2": [(0, 0, 1), (1, 0, 1)],         # same room and slot (also C5)
            "C5": [(0, 0, 1), (1, 0, 0)],         # shared student, same slot
            "C4": [(0, 0, 1), (1, 1, 0)],         # shared student, consecutive slots
        }
        for code, timetable in cases.items():
            with self.subTest(constraint=code):
                self.assertTrue(any(msg.startswith(code) for msg in verify(inst, timetable)))
        self.assertEqual(verify(inst, [(0, 0, 1), (1, 2, 0)]), [])


# --------------------------- Command line ----------------------------
def parse_closed(text):
    """Parse an X2 closure 'ROOM:SLOT' into a (room, slot) pair."""
    try:
        r, t = text.split(":")
        r, t = int(r), int(t)
    except ValueError:
        raise argparse.ArgumentTypeError(f"expected ROOM:SLOT, got '{text}'")
    if r < 0 or t < 0:
        raise argparse.ArgumentTypeError(f"room and slot must be non-negative, got '{text}'")
    return r, t


def int_at_least(minimum):
    """argparse type: an integer that is >= minimum."""
    def parse(text):
        try:
            value = int(text)
        except ValueError:
            raise argparse.ArgumentTypeError(f"expected an integer, got '{text}'")
        if value < minimum:
            raise argparse.ArgumentTypeError(f"must be at least {minimum}, got {value}")
        return value
    return parse


def parse_constraints(text):
    """Parse a comma-separated subset of X1,X2,X3."""
    names = {c.strip().upper() for c in text.split(",") if c.strip()}
    if not names <= set(EXTENDED_CONSTRAINTS):
        raise argparse.ArgumentTypeError(f"choose from {','.join(EXTENDED_CONSTRAINTS)}")
    return names


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description="Z3-based exam timetabling solver")
    parser.add_argument("files", nargs="*", help="instance file(s) to solve")
    parser.add_argument("-f", dest="formulation", type=str.lower, choices=["a", "b", "c"], default="c",
                        help="formulation: a = Integer CSP, b = Boolean one-hot, c = slot-only + Hall (default)")
    parser.add_argument("--check-unique", action="store_true", help="check whether the timetable is unique")
    parser.add_argument("--explain", action="store_true", help="print a reduced unsat core when unsat")
    parser.add_argument("-v", "--verbose", action="store_true",
                        help="also print the file name and the result of the independent check")
    parser.add_argument("--timeout", type=int_at_least(1), metavar="SECONDS",
                        help="give up after this many seconds and print 'unknown'")
    parser.add_argument("--stats", action="store_true", help="print Z3 search statistics")
    parser.add_argument("--test", action="store_true", help="run the test suite and exit")
    parser.add_argument("--benchmark", action="store_true", help="run the A vs B vs C scaling experiment and exit")

    ext = parser.add_argument_group("additional constraints (used with --extended)")
    ext.add_argument("--extended", action="store_true", help="add the additional constraints X1-X3")
    ext.add_argument("--constraints", type=parse_constraints, default=None,
                     help="comma-separated subset of X1,X2,X3 to add (default: all)")
    ext.add_argument("--invigilators", type=int_at_least(0), metavar="K", help="X1: max exams per slot (default: rooms - 1)")
    ext.add_argument("--closed", type=parse_closed, action="append", metavar="ROOM:SLOT",
                     help="X2: room unavailable in slot; repeatable (default: largest room in slot 0)")
    ext.add_argument("--slots-per-day", type=int_at_least(1), metavar="N", help="X3: slots per day (default: 3)")
    ext.add_argument("--max-per-day", type=int_at_least(0), metavar="M", help="X3: max exams per student per day (default: 1)")
    args = parser.parse_args()

    # The X1-X3 options only matter with --extended; refuse rather than ignore them
    ext_options = {"--constraints": args.constraints, "--invigilators": args.invigilators,
                   "--closed": args.closed, "--slots-per-day": args.slots_per_day,
                   "--max-per-day": args.max_per_day}
    given = [name for name, value in ext_options.items() if value is not None]
    if given and not args.extended:
        parser.error(f"{', '.join(given)} only take(s) effect together with --extended")

    if args.test:
        unittest.main(argv=["solver.py", "-v"])
    elif args.benchmark:
        run_scaling_experiment()
    else:
        # No instance given: show how to use the solver instead of failing
        if not args.files:
            parser.print_help()
            parser.exit(1, "\nerror: give at least one instance file, e.g. python solver.py sat1.txt\n")

        # Resolve every file before solving any, so a typo is reported up front.
        # Shortcut: "sat1.txt" also finds instances/sat1.txt next to this script.
        files = []
        for fn in args.files:
            if not os.path.isfile(fn) and os.path.isfile(os.path.join(INSTANCE_DIR, fn)):
                fn = os.path.join(INSTANCE_DIR, fn)
            if not os.path.isfile(fn):
                parser.error(f"file not found: {fn}")
            files.append(fn)

        for fn in files:
            # The header is only needed to tell several files apart
            if args.verbose or len(args.files) > 1:
                print(f"\n=== {fn} [Formulation {args.formulation.upper()}] ===")
            inst = read_file(fn)
            cfg = ExtendedConfig(inst, enabled=args.constraints or EXTENDED_CONSTRAINTS)
            if args.invigilators is not None:
                cfg.max_exams_per_slot = args.invigilators
            if args.closed:
                cfg.room_unavailable = defaultdict(set)
                for r, t in args.closed:
                    if r >= inst.number_of_rooms or t >= inst.number_of_slots:
                        parser.error(f"--closed {r}:{t} is outside this instance "
                                     f"({inst.number_of_rooms} rooms, {inst.number_of_slots} slots)")
                    cfg.room_unavailable[r].add(t)
            if args.slots_per_day is not None:
                cfg.slots_per_day = args.slots_per_day
            if args.max_per_day is not None:
                cfg.max_exams_per_day = args.max_per_day
            solve(inst,
                  formulation=args.formulation,
                  extended=args.extended,
                  cfg=cfg,
                  check_unique=args.check_unique,
                  explain=args.explain,
                  show_stats=args.stats,
                  verbose=args.verbose,
                  timeout_s=args.timeout)
