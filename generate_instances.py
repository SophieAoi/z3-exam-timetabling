"""
COMP3070 SAI CW1 - Benchmark & Instance Generator
Generates scaled instances and benchmarks Formulation A vs Formulation B.
"""
import random
import time
import os
import csv
from solver import Instance, read_file, build_model_a, build_model_b
from z3 import sat, unsat

def generate_random_instance(filename, num_exams=30, num_students=50, num_slots=10, num_rooms=5, seed=42):
    random.seed(seed)
    
    # Cap room capacities between 15 and 60
    room_capacities = [random.randint(15, 60) for _ in range(num_rooms)]
    
    # Each student enrolls in k random exams (2 to 5)
    exams_to_students = []
    for s in range(num_students):
        k = random.randint(2, min(5, num_exams))
        chosen_exams = random.sample(range(num_exams), k)
        for e in chosen_exams:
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


def extract_z3_stat(stats, key):
    """Safely extracts a statistic value from a Z3 Statistics object without calling .get()."""
    try:
        for k, v in stats:
            if k == key:
                return v
    except Exception:
        pass
    return 0


def benchmark_formulation(solver_builder, inst, runs=3):
    """Times solver.check() and takes the median runtime across runs."""
    times = []
    status = None
    conflicts = 0
    decisions = 0

    for _ in range(runs):
        solver, handles = solver_builder(inst)
        start = time.perf_counter()
        res = solver.check()
        elapsed = (time.perf_counter() - start) * 1000
        status = "sat" if res == sat else "unsat"

        stats = solver.statistics()
        conflicts = extract_z3_stat(stats, "conflicts")
        decisions = extract_z3_stat(stats, "decisions")

        times.append(elapsed)

    times.sort()
    median_time = times[len(times) // 2]
    return status, median_time, conflicts, decisions


def run_scaling_experiment():
    exam_sizes = [10, 20, 30, 40, 50]
    os.makedirs("benchmark_tests", exist_ok=True)
    results = []

    print(f"{'Exams':<8}{'Status':<8}{'Time A (ms)':<15}{'Time B (ms)':<15}{'Speedup':<10}")
    print("-" * 56)

    for E in exam_sizes:
        test_file = f"benchmark_tests/test_{E}.txt"
        generate_random_instance(
            test_file,
            num_exams=E,
            num_students=E * 2,
            num_slots=max(5, E // 3),
            num_rooms=max(3, E // 5),
            seed=100 + E
        )

        inst = read_file(test_file)

        status_a, time_a, conf_a, dec_a = benchmark_formulation(build_model_a, inst)
        status_b, time_b, conf_b, dec_b = benchmark_formulation(build_model_b, inst)

        speedup = time_a / time_b if time_b > 0 else 1.0
        print(f"{E:<8}{status_a:<8}{time_a:<15.2f}{time_b:<15.2f}{speedup:<10.2f}x")

        results.append({
            "Exams": E,
            "Result": status_a,
            "Time_A_ms": round(time_a, 2),
            "Time_B_ms": round(time_b, 2),
            "Speedup": round(speedup, 2),
            "Conflicts_A": conf_a,
            "Conflicts_B": conf_b,
            "Decisions_A": dec_a,
            "Decisions_B": dec_b
        })

    with open("scaling_results.csv", "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=results[0].keys())
        writer.writeheader()
        writer.writerows(results)

    print("\nBenchmark complete! Results saved to 'scaling_results.csv'.")


if __name__ == "__main__":
    run_scaling_experiment()