"""
COMP3070 Symbolic AI - Coursework 1
Z3-based Exam Timetabling Solver

read_file() and the Instance class are taken unchanged from the module
template. Everything else is our own work.

Formulations:
    - Formulation A: Integer CSP encoding (Baseline)
    - Formulation B: Boolean one-hot encoding with pseudo-Boolean constraints (Fast)

Usage:
    python solver.py sat1.txt                           # Run Formulation A (default)
    python solver.py -f b sat1.txt                      # Run Formulation B
    python solver.py --extended sat1.txt                # Run with extended constraints X1-X3
    python solver.py --check-unique sat1.txt            # Check if solution is unique
    python solver.py --explain unsat1.txt               # Extract minimal UNSAT core explanation
    python solver.py --stats sat1.txt                   # Print Z3 statistics (conflicts/decisions)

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
import re
import sys
import time
from collections import defaultdict
from itertools import combinations


# ===================== Template code (unchanged) =====================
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
        match = re.match(f'{name}:\\s*(\\d+)$', line)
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
            m = re.match(r'^\s*(\d+)\s+(\d+)\s*$', l)
            if m:
                instance.exams_to_students.append((int(m.group(1)), int(m.group(2))))
            else:
                raise Exception(f'Failed to parse this line: {l}')

    return instance
# =================== End of template code ============================


class ExtendedConfig:
    """Parameters for the additional constraints X1-X3.

    The instance files carry no data for these, so the defaults are chosen
    to be realistic but are only applied with --extended. This keeps the
    core sat/unsat answers identical to the specification on unseen instances.
    """
    def __init__(self, inst):
        # X1: invigilators available per slot (default: one fewer than rooms, min 1)
        self.max_exams_per_slot = max(1, inst.number_of_rooms - 1)
        # X2: {room: set of slots it is unavailable}; default: room 0 closed in the last slot
        self.room_unavailable = {0: {inst.number_of_slots - 1}} if inst.number_of_slots > 1 else {}
        # X3: slots per day and max exams per student per day
        self.slots_per_day = 3
        self.max_exams_per_day = 1


# --------------------------- Preprocessing ---------------------------
def preprocess(inst):
    """Build the derived sets n(e) and St(s) from the (exam, student) pairs.

    ASSUMPTION: each data line is "<exam> <student>", as suggested by the
    attribute name exams_to_students. Duplicate lines are ignored (set).
    """
    students_of = defaultdict(set)   # exam    -> students
    exams_of = defaultdict(set)      # student -> exams  (St(s))
    for e, s in inst.exams_to_students:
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

    With track_unsat=True every main constraint is added with a label so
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
        for t in range(T):
            s.add(AtMost(*[slot[e] == t for e in range(E)], cfg.max_exams_per_slot))
        # X2: room unavailability.
        for r, bad_slots in cfg.room_unavailable.items():
            for e in range(E):
                for t in bad_slots:
                    s.add(Not(And(room[e] == r, slot[e] == t)))
        # X3: daily load per student; day(e) = slot[e] / slots_per_day.
        for st, exams in exams_of.items():
            if len(exams) > cfg.max_exams_per_day:
                for d in range((T + cfg.slots_per_day - 1) // cfg.slots_per_day):
                    on_day = [slot[e] / cfg.slots_per_day == d for e in exams]
                    s.add(AtMost(*on_day, cfg.max_exams_per_day))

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
        add_c(PbEq(lits, 1) if lits else False, f"C1_C3: exam {e} ({n[e]} students) needs valid room/slot")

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

    # C4 + C5: for every pair of conflicting exams, forbid them in the same
    #     slot (C5) and in adjacent slots t, t+1 in either order (C4).
    #     Each is a binary clause Not(y_a_t And y_b_t'), ideal for the SAT core.
    for a, b in conflicts:
        for t in range(T):
            add_c(Not(And(y[a][t], y[b][t])), f"C5: exams {a},{b} share student in slot {t}")
            if t + 1 < T:
                add_c(Not(And(y[a][t], y[b][t + 1])), f"C4: exams {a},{b} back-to-back at {t},{t+1}")
                add_c(Not(And(y[b][t], y[a][t + 1])), f"C4: exams {b},{a} back-to-back at {t},{t+1}")

    if extended:
        cfg = cfg or ExtendedConfig(inst)
        # X1: invigilator limit - at most k exams per slot.
        for t in range(T):
            s.add(AtMost(*[y[e][t] for e in range(E)], cfg.max_exams_per_slot))
        # X2: room unavailability - simply switch off the matching x variables.
        for r, bad_slots in cfg.room_unavailable.items():
            for e in range(E):
                for t in bad_slots:
                    if (e, t, r) in x:
                        s.add(Not(x[e, t, r]))
        # X3: daily load per student - count y over the slots of each day.
        for st, exams in exams_of.items():
            if len(exams) > cfg.max_exams_per_day:
                for d in range((T + cfg.slots_per_day - 1) // cfg.slots_per_day):
                    day_slots = range(d * cfg.slots_per_day, min(T, (d + 1) * cfg.slots_per_day))
                    on_day = [y[e][t] for e in exams for t in day_slots]
                    s.add(AtMost(*on_day, cfg.max_exams_per_day))

    return s, (x, y)


# --------------------------- Solver Execution ------------------------
def solve(instance, formulation="a", extended=False, check_unique=False, explain=False, show_stats=False):
    """Build the chosen formulation, check it, and print the result.

    Returns (result, timetable, elapsed_ms); timetable is a list of
    (exam, slot, room) triples, or None if the instance is unsat.
    """
    if formulation == "b":
        solver, handles = build_model_b(instance, extended=extended, track_unsat=explain)
    else:
        solver, handles = build_model_a(instance, extended=extended, track_unsat=explain)

    # Step 3 of the spec: time only the satisfiability check (Step 2),
    # not file reading, encoding or model extraction.
    start = time.perf_counter()
    result = solver.check()
    elapsed_ms = (time.perf_counter() - start) * 1000

    # Decode the Z3 model into (exam, slot, room) triples
    timetable = None
    if result == sat:
        m = solver.model()
        if formulation == "b":
            # exactly one x[e,t,r] is true per exam (C1), so collect the true ones
            x, _ = handles
            timetable = []
            for (e, t, r), var in x.items():
                if is_true(m.eval(var)):
                    timetable.append((e, t, r))
        else:
            slot, room = handles
            timetable = [(e, m.eval(slot[e]).as_long(), m.eval(room[e]).as_long())
                         for e in range(instance.number_of_exams)]

    if result == sat:
        print("sat")
        print_timetable(timetable)
        problems = verify(instance, timetable)
        print("Verified: all main constraints hold" if not problems
              else "VERIFICATION FAILED:\n  " + "\n  ".join(problems))
    else:
        print("unsat")   # (unknown is also reported here; it would only occur on a timeout)
        # The unsat core is a subset of the labelled constraints that is
        # already unsatisfiable on its own, i.e. the reason there is no timetable.
        if explain:
            core = solver.unsat_core()
            print(f"\n--- Minimal UNSAT Core ({len(core)} constraints) ---")
            for c in core:
                print(f"  * {c}")

    print(f"Time taken: {elapsed_ms:.2f} ms")

    # Search effort counters, used to compare Formulation A and B
    if show_stats:
        print("\n--- Z3 Statistics ---")
        stats = solver.statistics()
        for k in ["conflicts", "decisions", "propagations", "restarts"]:
            if k in stats.keys():
                print(f"  {k}: {stats[k]}")

    # Multiple solutions: block the found timetable and ask Z3 again.
    # sat means a different timetable exists; unsat means it was unique.
    if check_unique and result == sat:
        if formulation == "b":
            x, _ = handles
            solver.add(Or([Not(var) for (e, t, r), var in x.items() if (e, t, r) in timetable]))
        else:
            slot, room = handles
            solver.add(Or([Or(slot[e] != t, room[e] != r) for e, t, r in timetable]))
        print("Another timetable exists" if solver.check() == sat else "Timetable is unique")

    return result, timetable, elapsed_ms


def verify(inst, timetable):
    """Independent plain-Python check of C1-C5 (does not use Z3).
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
    return errors


def print_timetable(timetable):
    """Print one line per exam, ordered by slot then room."""
    for e, t, r in sorted(timetable, key=lambda x: (x[1], x[2])):
        print(f"Exam: {e:2d}  Room: {r:2d}  Slot: {t:2d}")


if __name__ == '__main__':
    args = sys.argv[1:]
    extended = "--extended" in args
    check_unique = "--check-unique" in args
    explain = "--explain" in args
    show_stats = "--stats" in args

    # -f a | -f b selects the formulation (default: A)
    formulation = "a"
    if "-f" in args:
        idx = args.index("-f")
        if idx + 1 < len(args):
            formulation = args[idx + 1].lower()

    # Every remaining argument is an instance file (sat1.txt if none given)
    flags = {"--extended", "--check-unique", "--explain", "--stats", "-f", "a", "b"}
    files = [a for a in args if a not in flags and not a.startswith("-")] or ["sat1.txt"]

    for fn in files:
        print(f"\n=== {fn} [Formulation {formulation.upper()}] ===")
        solve(read_file(fn),
              formulation=formulation,
              extended=extended,
              check_unique=check_unique,
              explain=explain,
              show_stats=show_stats)