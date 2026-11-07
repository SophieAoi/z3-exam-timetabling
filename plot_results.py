from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter

FORMULATIONS = ("A: Integer CSP", "B: Boolean one-hot", "C: Slot-only + Hall")
SHORT_FORMULATIONS = ("A", "B", "C")

# Figures reported in the comparison-table image for the 50-exam instance
# (16 slots, 10 rooms, 458 conflicting exam pairs). Edit these if updated.
VARIABLE_COUNTS = (100, 8_800, 800)
ASSERTION_COUNTS = (2_849, 22_078, 21_246)

REQUIRED_FIELDS = ("Exams", "Result", "Time_A_ms", "Time_B_ms", "Time_C_ms")

def load_benchmarks(path: Path) -> list[dict]:
    if not path.is_file():
        raise FileNotFoundError(f"Benchmark CSV not found: {path}\nRun 'python solver.py ==benchmark' first.")
    with path.open("r", newline="", encoding="utf-8-sig") as stream:
        reader = csv.DictReader(stream)
        if not reader.fieldnames or not set(REQUIRED_FIELDS).issubset(reader.fieldnames):
            raise ValueError(f"CSV must contain these columns: {', '.join(REQUIRED_FIELDS)}")
        records = []
        for lineno, row in enumerate(reader, start=2):
            try:
                record = {"exams": int(row["Exams"]), "result": row["Result"].strip()}
                for f in SHORT_FORMULATIONS:
                    ms = float(row[f"Time_{f}_ms"])
                    if not math.isfinite(ms) or ms <= 0:
                        raise ValueError(f"Time_{f}_ms must be positive and finite")
                    record[f] = ms / 1000  # seconds
            except (ValueError, TypeError) as error:
                raise ValueError(f"Invalid CSV row {lineno}: {error}") from error
            records.append(record)
    if not records:
        raise ValueError("The benchmark CSV has no data rows")
    if len({r["exams"] for r in records}) != len(records):
        raise ValueError("Duplicate exam counts in benchmark CSV")
    return sorted(records, key=lambda r: r["exams"])

def layout(title: str, ylabel: str, footnote: str = "", wide: bool = False):
    fig, ax = plt.subplots(figsize=(12.4, 6.0) if wide else (10.4, 5.8))
    fig.subplots_adjust(left=0.12, right=0.96, top=0.86, bottom=0.16)
    ax.set_title(title, fontweight="bold", fontsize=15, pad=20)
    ax.set_ylabel(ylabel, fontsize=11)
    ax.grid(axis="y", alpha=0.20)
    ax.set_axisbelow(True)
    return fig, ax

def save(fig, output: Path, stem: str, formats: tuple[str, ...]):
    for suffix in formats:
        path = output / f"{stem}.{suffix}"
        fig.savefig(path, dpi=220, bbox_inches="tight")
        print(f"Created: {path}")
    plt.close(fig)

def plot_comparison(output: Path, formats: tuple[str, ...], stem: str,
                    title: str, ylabel: str, values: list[float], fmt,
                    footnote: str = ""):
    fig, ax = layout(title, ylabel, footnote)
    bars = ax.bar(FORMULATIONS, values, width=0.56)
    ax.set_ylim(0, max(values) * 1.23)
    ax.tick_params(axis="x", labelsize=10)
    ax.yaxis.set_major_formatter(FuncFormatter(lambda n, _: f"{n:,.0f}" if n >= 1 else f"{n:g}"))
    for bar, value in zip(bars, values):
        ax.annotate(fmt(value), xy=(bar.get_x() + bar.get_width() / 2, value),
                    xytext=(0, 7), textcoords="offset points",
                    ha="center", va="bottom", fontsize=11, fontweight="bold")
    save(fig, output, stem, formats)

def plot_scaling(output: Path, formats: tuple[str, ...], rows: list[dict]):
    if len(rows) == 0:
        return
    fig, ax = layout("Solving time vs. problem size: A, B and C", "Solving time (seconds, log scale)",
                     "Source: scaling_results.csv (median solver.check() time). "
                     "Logarithmic y-axis allows small and large runtimes to be compared.", wide=True)
    width = 0.26
    xs = list(range(len(rows)))
    hatches = ("", "//", "xx")
    all_values = [r[f] for r in rows for f in SHORT_FORMULATIONS]
    for i, f in enumerate(SHORT_FORMULATIONS):
        positions = [x + (i - 1) * width for x in xs]
        values = [r[f] for r in rows]
        bars = ax.bar(positions, values, width=width, label=FORMULATIONS[i],
                      hatch=hatches[i], linewidth=0.8, edgecolor="black")
        for bar, value in zip(bars, values):
            label = f"{value:.2f}" if value >= 0.1 else f"{value:.3f}"
            ax.annotate(label, xy=(bar.get_x() + bar.get_width()/2, value),
                        xytext=(0, 3), textcoords="offset points", ha="center",
                        va="bottom", rotation=90, fontsize=8)
    ax.set_yscale("log")
    ax.set_ylim(min(all_values) / 2.5, max(all_values) * 3)
    ax.set_xticks(xs, [str(r["exams"]) for r in rows])
    ax.set_xlabel("Number of examinations", fontsize=11)
    ax.legend(loc="upper left", fontsize=9)
    save(fig, output, "scaling_solve_time", formats)

def main():
    base = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description="Generate bar charts from the COMP3070 benchmark results")
    parser.add_argument("--csv", type=Path, default=base / "scaling_results.csv",
                        help="benchmark CSV generated by solver.py --benchmark")
    parser.add_argument("--output", type=Path, default=base / "charts",
                        help="directory in which to save the charts")
    parser.add_argument("--exams", type=int, default=50,
                        help="exam count for the comparison chart (default: 50)")
    parser.add_argument("--format", choices=("png", "svg", "both"), default="png",
                        help="chart image formats (default: png)")
    args = parser.parse_args()

    if args.exams != 50:
        parser.error("Variable and assertion counts are only supplied for the 50-exam instance. "
                     "Use --exams 50, or update the metric constants and script text.")
    rows = load_benchmarks(args.csv)
    selected = next((r for r in rows if r["exams"] == args.exams), None)
    if selected is None:
        parser.error(f"No {args.exams}-exam row found in {args.csv}")
    output = args.output.expanduser().resolve()
    output.mkdir(parents=True, exist_ok=True)
    formats = ("png", "svg") if args.format == "both" else (args.format,)

    plot_comparison(
        output, formats, "comparison_variables",
        "Decision variables: 50-exam comparison", "Variables (count)",
        list(VARIABLE_COUNTS), lambda n: f"{n:,.0f}",
        "B = theoretical upper bound of 8,800 (capacity filtering can reduce its actual count). "
        "A = 100 integer variables; C = 800 Boolean variables. Source: comparison table.",
    )
    plot_comparison(
        output, formats, "comparison_assertions",
        "Assertions: 50-exam comparison", "Constraints added (count)",
        list(ASSERTION_COUNTS), lambda n: f"{n:,.0f}",
        "Source: comparison table for 50 exams, 16 slots and 10 rooms. "
        "These are reported numbers, not recalculated from the current solver.",
    )
    plot_comparison(
        output, formats, "comparison_solve_time",
        "Solving time: 50-exam comparison", "Solving time (seconds)",
        [selected[f] for f in SHORT_FORMULATIONS], lambda v: f"{v:.2f} s",
        "Source: scaling_results.csv. Times measure solver.check() only, not model construction. "
        f"Instance status: {selected['result']}.",
    )
    plot_scaling(output, formats, rows)
    print("\nDone. The comparison counts are sourced from the table; benchmark times are read from the CSV.")


if __name__ == "__main__":
    main()