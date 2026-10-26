"""
COMP3070 Symbolic AI - Coursework 1
Z3-based Exam Timetabling Solver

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
    def __init__(self, inst):
        self.max_exams_per_slot = max(1, inst.number_of_rooms - 1)
        self.room_unavailable = {0: {inst.number_of_slots - 1}} if inst.number_of_slots > 1 else {}
        self.slots_per_day = 3
        self.max_exams_per_day = 1


def preprocess(inst):
    students_of = defaultdict(set)
    exams_of = defaultdict(set)
    for e, s in inst.exams_to_students:
        students_of[e].add(s)
        exams_of[s].add(e)
    n = [len(students_of[e]) for e in range(inst.number_of_exams)]

    conflicts = set()
    for exams in exams_of.values():
        for a, b in combinations(sorted(exams), 2):
            conflicts.add((a, b))
    return n, exams_of, conflicts


# --------------------------- Formulation A (Integer CSP) -------------
def build_model_a(inst, extended=False, cfg=None, track_unsat=False):
    E, T, R = inst.number_of_exams, inst.number_of_slots, inst.number_of_rooms
    cap = inst.room_capacities
    n, exams_of, conflicts = preprocess(inst)

    s = Solver()
    if track_unsat:
        s.set("core.minimize", True)

    def add_c(expr, label):
        if track_unsat:
            s.assert_and_track(expr, label)
        else:
            s.add(expr)

    slot = [Int(f"slot_{e}") for e in range(E)]
    room = [Int(f"room_{e}") for e in range(E)]

    for e in range(E):
        add_c(slot[e] >= 0, f"C1_slot_lower_exam_{e}")
        add_c(slot[e] < T, f"C1_slot_upper_exam_{e}")
        add_c(room[e] >= 0, f"C1_room_lower_exam_{e}")
        add_c(room[e] < R, f"C1_room_upper_exam_{e}")

    for e in range(E):
        fitting = [room[e] == r for r in range(R) if cap[r] >= n[e]]
        add_c(Or(fitting), f"C3: exam {e} ({n[e]} students) must fit room")

    for a, b in combinations(range(E), 2):
        add_c(Or(slot[a] != slot[b], room[a] != room[b]), f"C2: collision exams {a},{b}")

    for a, b in conflicts:
        add_c(slot[a] != slot[b], f"C5: student clash exams {a},{b} in same slot")
        add_c(slot[a] - slot[b] != 1, f"C4: student clash exams {a},{b} consecutive")
        add_c(slot[b] - slot[a] != 1, f"C4: student clash exams {b},{a} consecutive")

    if extended:
        cfg = cfg or ExtendedConfig(inst)
        for t in range(T):
            s.add(AtMost(*[slot[e] == t for e in range(E)], cfg.max_exams_per_slot))
        for r, bad_slots in cfg.room_unavailable.items():
            for e in range(E):
                for t in bad_slots:
                    s.add(Not(And(room[e] == r, slot[e] == t)))
        for st, exams in exams_of.items():
            if len(exams) > cfg.max_exams_per_day:
                for d in range((T + cfg.slots_per_day - 1) // cfg.slots_per_day):
                    on_day = [slot[e] / cfg.slots_per_day == d for e in exams]
                    s.add(AtMost(*on_day, cfg.max_exams_per_day))

    return s, (slot, room)


# --------------------------- Formulation B (Boolean One-Hot) ---------
def build_model_b(inst, extended=False, cfg=None, track_unsat=False):
    E, T, R = inst.number_of_exams, inst.number_of_slots, inst.number_of_rooms
    cap = inst.room_capacities
    n, exams_of, conflicts = preprocess(inst)

    s = Solver()
    if track_unsat:
        s.set("core.minimize", True)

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
    y = [[Bool(f"y_{e}_{t}") for t in range(T)] for e in range(E)]

    # C1: Exactly one (slot, room) per exam
    for e in range(E):
        lits = [(x[e, t, r], 1) for (ee, t, r) in x if ee == e]
        add_c(PbEq(lits, 1) if lits else False, f"C1_C3: exam {e} ({n[e]} students) needs valid room/slot")

    # Link y[e, t] <-> Or(x[e, t, r])
    for e in range(E):
        for t in range(T):
            matching = [x[e, t, r] for r in range(R) if (e, t, r) in x]
            s.add(y[e][t] == Or(matching if matching else [False]))

    # C2: At most one exam per room per slot
    for t in range(T):
        for r in range(R):
            cell_lits = [x[e, t, r] for e in range(E) if (e, t, r) in x]
            if len(cell_lits) > 1:
                add_c(AtMost(*cell_lits, 1), f"C2: room {r} in slot {t}")

    # C4 & C5: Student clash constraints
    for a, b in conflicts:
        for t in range(T):
            add_c(Not(And(y[a][t], y[b][t])), f"C5: exams {a},{b} share student in slot {t}")
            if t + 1 < T:
                add_c(Not(And(y[a][t], y[b][t + 1])), f"C4: exams {a},{b} back-to-back at {t},{t+1}")
                add_c(Not(And(y[b][t], y[a][t + 1])), f"C4: exams {b},{a} back-to-back at {t},{t+1}")

    if extended:
        cfg = cfg or ExtendedConfig(inst)
        for t in range(T):
            s.add(AtMost(*[y[e][t] for e in range(E)], cfg.max_exams_per_slot))
        for r, bad_slots in cfg.room_unavailable.items():
            for e in range(E):
                for t in bad_slots:
                    if (e, t, r) in x:
                        s.add(Not(x[e, t, r]))
        for st, exams in exams_of.items():
            if len(exams) > cfg.max_exams_per_day:
                for d in range((T + cfg.slots_per_day - 1) // cfg.slots_per_day):
                    day_slots = range(d * cfg.slots_per_day, min(T, (d + 1) * cfg.slots_per_day))
                    on_day = [y[e][t] for e in exams for t in day_slots]
                    s.add(AtMost(*on_day, cfg.max_exams_per_day))

    return s, (x, y)


# --------------------------- Solver Execution ------------------------
def solve(instance, formulation="a", extended=False, check_unique=False, explain=False, show_stats=False):
    if formulation == "b":
        solver, handles = build_model_b(instance, extended=extended, track_unsat=explain)
    else:
        solver, handles = build_model_a(instance, extended=extended, track_unsat=explain)

    start = time.perf_counter()
    result = solver.check()
    elapsed_ms = (time.perf_counter() - start) * 1000

    timetable = None
    if result == sat:
        m = solver.model()
        if formulation == "b":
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
        print("unsat")
        if explain:
            core = solver.unsat_core()
            print(f"\n--- Minimal UNSAT Core ({len(core)} constraints) ---")
            for c in core:
                print(f"  * {c}")

    print(f"Time taken: {elapsed_ms:.2f} ms")

    if show_stats:
        print("\n--- Z3 Statistics ---")
        stats = solver.statistics()
        for k in ["conflicts", "decisions", "propagations", "restarts"]:
            if k in stats.keys():
                print(f"  {k}: {stats[k]}")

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
    n, exams_of, _ = preprocess(inst)
    where = {e: (t, r) for e, t, r in timetable}
    errors = []
    for e in range(inst.number_of_exams):
        if e not in where:
            errors.append(f"C1: exam {e} not scheduled")
            continue
        t, r = where[e]
        if not (0 <= t < inst.number_of_slots and 0 <= r < inst.number_of_rooms):
            errors.append(f"C1: exam {e} out of range")
        elif n[e] > inst.room_capacities[r]:
            errors.append(f"C3: exam {e} ({n[e]} students) in room {r} (cap {inst.room_capacities[r]})")
    used = defaultdict(list)
    for e, (t, r) in where.items():
        used[(t, r)].append(e)
    errors += [f"C2: exams {es} share room {r}, slot {t}" for (t, r), es in used.items() if len(es) > 1]
    for st, exams in exams_of.items():
        for a, b in combinations(sorted(exams), 2):
            d = abs(where[a][0] - where[b][0])
            if d == 0:
                errors.append(f"C5: student {st} has exams {a},{b} in the same slot")
            elif d == 1:
                errors.append(f"C4: student {st} has exams {a},{b} in consecutive slots")
    return errors


def print_timetable(timetable):
    for e, t, r in sorted(timetable, key=lambda x: (x[1], x[2])):
        print(f"Exam: {e:2d}  Room: {r:2d}  Slot: {t:2d}")


if __name__ == '__main__':
    args = sys.argv[1:]
    extended = "--extended" in args
    check_unique = "--check-unique" in args
    explain = "--explain" in args
    show_stats = "--stats" in args

    formulation = "a"
    if "-f" in args:
        idx = args.index("-f")
        if idx + 1 < len(args):
            formulation = args[idx + 1].lower()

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