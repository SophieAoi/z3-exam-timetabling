"""
COMP3070 Symbolic AI - Coursework 1
Z3-based Exam Timetabling Solver  -  Formulation A (Integer encoding)

read_file() and the Instance class are taken unchanged from the module
template. Everything else is our own work.

Usage:
    python solver.py sat1.txt [unsat1.txt ...]          # core constraints only
    python solver.py --extended sat1.txt                 # core + additional constraints
    python solver.py --check-unique sat1.txt             # also test if the timetable is unique

------------------------------------------------------------------------------
Notation (matches the report)
    E = {0..|E|-1}  exams        S = {0..|S|-1}  students
    T = {0..|T|-1}  slots        R = {0..|R|-1}  rooms
    c(r)            capacity of room r
    n(e)            number of students taking exam e
    St(s)           set of exams taken by student s

Decision variables (Z3 Ints)
    slot[e] in T    the slot exam e is timetabled in
    room[e] in R    the room exam e is timetabled in

Main constraints (always on - these define correctness)
    C1  each exam in exactly one room and one slot  -> domain bounds on slot[e], room[e]
    C2  at most one exam per (room, slot)           -> pairs (slot,room) pairwise distinct
    C3  room capacity                                -> room[e] restricted to rooms with c(r) >= n(e)
    C4  no consecutive slots for a student           -> |slot[a] - slot[b]| != 1 for a,b in St(s)
    C5  no two exams in the same slot for a student  -> slot[a] != slot[b] for a,b in St(s)
        (C4 + C5 together give |slot[a] - slot[b]| > 1)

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
            raise Exception("Could not parse line {line}; expected the {name} attribute")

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
                break;
            m = re.match('^\\s*(\\d+)\\s+(\\d+)\\s*$', l)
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


# --------------------------- Encoding --------------------------------
def build_model(inst, extended=False, cfg=None):
    E, T, R = inst.number_of_exams, inst.number_of_slots, inst.number_of_rooms
    cap = inst.room_capacities
    n, exams_of, conflicts = preprocess(inst)

    s = Solver()
    slot = [Int(f"slot_{e}") for e in range(E)]
    room = [Int(f"room_{e}") for e in range(E)]

    # C1: exactly one slot and one room per exam. Because slot[e] and room[e]
    #     are single integer variables, "exactly one" holds by construction;
    #     we only need to bound their domains.
    for e in range(E):
        s.add(slot[e] >= 0, slot[e] < T)
        s.add(room[e] >= 0, room[e] < R)

    # C3: capacity. Rather than an implication per room, restrict room[e]
    #     to the rooms that are big enough (preprocessing / domain filtering).
    #     If no room fits, Or([]) == False and the instance is unsat.
    for e in range(E):
        fitting = [r for r in range(R) if cap[r] >= n[e]]
        s.add(Or([room[e] == r for r in fitting]))

    # C2: at most one exam per room per slot -> no two exams share both.
    for a, b in combinations(range(E), 2):
        s.add(Or(slot[a] != slot[b], room[a] != room[b]))

    # C4 + C5: for every pair of exams sharing a student, the slots must be
    #     at least 2 apart (C5 forbids difference 0, C4 forbids difference 1).
    for a, b in conflicts:
        s.add(slot[a] != slot[b])           # C5
        s.add(slot[a] - slot[b] != 1)       # C4
        s.add(slot[b] - slot[a] != 1)       # C4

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

    return s, slot, room


# --------------------------- Solving ---------------------------------
def solve(instance, extended=False, check_unique=False):
    solver, slot, room = build_model(instance, extended)

    # Step 3 of the spec: time only the satisfiability check (Step 2)
    # including model extraction, not file reading or encoding.
    start = time.perf_counter()
    result = solver.check()
    timetable = None
    if result == sat:
        m = solver.model()
        timetable = [(e, m.eval(slot[e]).as_long(), m.eval(room[e]).as_long())
                     for e in range(instance.number_of_exams)]
    elapsed_ms = (time.perf_counter() - start) * 1000

    if result == sat:
        print("sat")
        print_timetable(timetable)
        problems = verify(instance, timetable)
        print("Verified: all main constraints hold" if not problems
              else "VERIFICATION FAILED:\n  " + "\n  ".join(problems))
    else:
        print("unsat")   # (unknown is also reported here; it would only occur on a timeout)
    print(f"Time taken: {elapsed_ms:.2f} ms")

    # Multiple solutions: block the found timetable and ask Z3 again.
    if check_unique and result == sat:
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
    for e, t, r in sorted(timetable, key=lambda x: (x[1], x[2])):
        print(f"Exam: {e}  Room: {r}  Slot: {t}")


if __name__ == '__main__':
    args = sys.argv[1:]
    extended = "--extended" in args
    check_unique = "--check-unique" in args
    files = [a for a in args if not a.startswith("--")] or ["sat1.txt"]
    for fn in files:
        print(f"=== {fn} ===")
        solve(read_file(fn), extended=extended, check_unique=check_unique)