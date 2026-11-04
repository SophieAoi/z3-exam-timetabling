# COMP3070 Coursework 1 — Group Report

**Group:** P

**Members:**

- Qian, Chengyu
- Ralph Matthew Tay Rivera
- Sophie Tejasukmana Onuki
- Yau Jia Wei

---

## 1. Report Contents

### 1.1 Problem Overview

The coursework asks for a solver for exam timetabling. The input gives a set of students S, a set of exams E, an ordered set of timeslots T, rooms R with capacities c(r), and the pairs saying which student sits which exam. The solver has to place every exam in a timeslot and a room so that no student is asked to be in two places at once and no room seats more people than it holds; inputs that admit no timetable have to be recognised as well.

### 1.2 Proposed Approach

We wrote the solver in Python on top of the Z3 theorem prover. The main solution, Formulation A, treats the task as a small integer constraint problem: every exam owns one variable for its slot and one for its room. The alternative, Formulation B, replaces these with Boolean variables x(e, t, r) and states the rules as cardinality and pseudo-Boolean conditions. Both encodings carry the same five main constraints C1–C5 and the same three additional constraints X1–X3 of our own choosing. Beyond the specification, the program re-checks each timetable with a verifier that does not call Z3, tests whether a solution is unique, explains unsatisfiable inputs through minimal unsat cores, and compares the two encodings on instances of growing size.

### 1.3 Report Structure

Section 2 fixes the notation and gives the main formulation in full, Section 3 the alternative formulation and the comparison between the two. Section 4 describes the implementation and Section 5 reports the experiments, on which Section 6 builds its discussion. Section 7 concludes and Section 8 lists the references.

## 2. Formulations of the Problem(s)

### 2.1 Notation and Derived Quantities

We write |E|, |S|, |T| and |R| for the sizes of the four sets; the slots keep the input order, since rules about consecutive slots only mean something against an order. Two quantities derived from the enrollment pairs are used throughout:

- n(e), the number of students sitting exam e;
- St(s), the set of exams student s sits.

Two distinct exams a and b form a conflicting pair when St(a) and St(b) share a student, that is, when somebody has to sit both. We compute the set of conflicting pairs once, before any Z3 object exists, so the number of student-related constraints grows with the pairs of clashing exams rather than with the students: a pair sharing ten students does not get the same clause asserted ten times.

### 2.2 Decision Variables

In Formulation A every exam e owns two Z3 integer variables: slot(e), the index of its timeslot, and room(e), the index of its room. The encoding needs 2|E| variables in total, one pair per exam.

### 2.3 Domain Constraints (non-constraint part)

Both variables have to refer to something that exists:

0 <= slot(e) < |T| and 0 <= room(e) < |R|, for every e in E.

These bounds are not timetabling rules: they say what a candidate solution looks like rather than which combinations are allowed, which is why they sit apart from C1–C5. In the code they are four assertions per exam, labelled e.g. `C1_slot_lower_exam_0`.

### 2.4 Main Constraints

Each constraint below is stated as a formula, then its meaning, why the formula is the right one, and where it appears in the code.

#### 2.4.1 C1 — One room and one slot per exam

Formula: every exam e takes exactly one value of slot(e) and exactly one value of room(e).

Meaning: no exam is left unscheduled, and no exam is scheduled twice.

Why it is correct: under this encoding C1 costs no extra assertions — an integer variable holds one value in any model, and the bounds of 2.3 make it a legal slot and a legal room. An explicit "exactly one" mechanism is only needed when the assignment is spread over many variables, as in Formulation B (3.2).

Code: the bounds of 2.3 in `build_model_a`.

#### 2.4.2 C2 — At most one exam per room per slot

Formula: for all distinct a and b, slot(a) != slot(b) or room(a) != room(b).

Meaning: two exams never occupy the same room at the same time.

Why it is correct: two exams collide precisely when their slots and rooms are both equal, and requiring either to differ is the negation of that conjunction. The clause covers all |E| choose 2 exam pairs, which is enough: any collision is caught by the clause of the two exams involved.

Code: one `Or` of two disequalities per pair, labelled `C2: collision exams a,b`.

#### 2.4.3 C3 — Room capacity

Formula: n(e) <= c(room(e)), for every e.

Meaning: an exam is placed only in a room that can seat all of its students.

Why it is correct: instead of one implication per room we restrict the domain of room(e) to rooms large enough for the exam, as a disjunction of `room(e) == r` over the rooms with c(r) >= n(e), equivalent to the implicational form. The filtered version also settles the hopeless case without search: if no room fits exam e the disjunction is empty, reads as false, and the instance is refuted at once.

Code: `Or(fitting)` in `build_model_a`, labelled `C3: exam e (n students) must fit room`.

#### 2.4.4 C4 — No consecutive slots per student

Formula: for every conflicting pair a and b, |slot(a) - slot(b)| != 1.

Meaning: a student never has two exams back to back.

Why it is correct: only the distance between the two slots matters, and we exclude a gap of one in either direction with the two directed forms `slot(a) - slot(b) != 1` and `slot(b) - slot(a) != 1`, simpler for the solver than a branch on absolute value. Exams with no student in common may sit in consecutive slots.

Code: two disequality assertions per pair, labelled `C4: student clash exams a,b consecutive`.

#### 2.4.5 C5 — No same-slot clash per student

Formula: for every conflicting pair a and b, slot(a) != slot(b).

Meaning: a student sits at most one exam at a given time.

Why it is correct: this reads the requirement directly, and constrains slots only — a student cannot be in two places at once no matter how many rooms are free. Together with C4 the two rules put the slots of a conflicting pair at least two apart, |slot(a) - slot(b)| > 1.

Code: `slot[a] != slot[b]`, labelled `C5: student clash exams a,b in same slot`.

### 2.5 Additional Constraints

The specification asks for at least three further constraints of our own choosing; we picked three a real exam office would plausibly impose. They are off by default and switched on with `--extended` or, individually, `--constraints`, so they do not alter the verdicts reported for the graded instances. The instance files say nothing about invigilators, closures or how slots form days, so the parameters below are ours, overridable on the command line.

#### 2.5.1 X1 — Invigilator limit

Formula: for every slot t, at most k exams have slot(e) = t.

Meaning: no more exams run at the same time than there are invigilators to supervise them.

Why it is correct: the requirement bounds how many exams share a slot, which is what Z3's `AtMost` expresses over the literals `slot(e) == t`. We take k = max(1, |R| - 1): one supervisor fewer than the number of rooms leaves a room always idle, and the floor of one stops single-room instances from being emptied.

Code: `AtMost` over the slot literals of each slot; skipped on instances without exams, since `AtMost` needs at least one literal.

#### 2.5.2 X2 — Room unavailability

Formula: not (room(e) = r and slot(e) = t), for each closed pair (r, t) and each exam e.

Meaning: some rooms cannot be used in some slots, e.g. when the main hall hosts another event in slot 0.

Why it is correct: the clause forbids exactly the assignments that put an exam in a closed room at a closed time and leaves every other option open. Our default closes the largest room in slot 0; the constraint is skipped on single-room instances, where closing the one room in one slot only costs a slot. Formulation B states the same rule with per-exam clauses `Not(x[e, t, r])`.

Code: one `Not(And(...))` per exam and closed slot, labelled `X2: room r unavailable in slot t`.

#### 2.5.3 X3 — Daily exam load per student

Formula: the slots are grouped into days of three, and for each student s and day d at most m exams of St(s) fall on day d.

Meaning: no student has to sit a whole day of exams.

Why it is correct: `AtMost` over the literals `slot(e) / 3 == d` counts one student's exams falling on one day, which is the constraint as stated. The default m = 1 needs a word of justification: with three slots a day, C4 already limits a student to two exams a day (slots 0 and 2 can be used with slot 1 squeezed out), so a limit of two would add nothing and one is the smallest value that genuinely restricts the schedule.

Code: `AtMost` over the day literals per student; students who sit no more exams than the limit are skipped.

### 2.6 Correctness of the Formulation

We claim that Formulation A has a model exactly when a legal timetable exists.

Soundness. Take any model of the constraint set. By 2.3 each exam receives a real slot and room index, and since slot(e) and room(e) are single variables, C1 holds. Two exams sharing a room at a time would falsify that pair's C2 clause, which a model cannot do. C3 holds because room(e) was confined to rooms large enough, and for a conflicting pair C5 rules out equal slots while C4 rules out a gap of one. Every rule is therefore satisfied.

Completeness. Take any legal timetable and set slot(e) and room(e) to the slot and room it assigns to exam e. The bounds of 2.3 hold since those are valid indices; C2 and C3 hold because the timetable uses each cell once and seats each exam; C4 and C5 restate the student rules. The assignment is a model.

The two directions together mean Z3 answers unsat exactly when no timetable exists. Since all variables range over finite sets, the system is a finite constraint satisfaction problem that Z3 decides in finitely many steps.

## 3. Alternative Formulation(s) and Solution(s)

### 3.1 Boolean One-Hot Encoding

### 3.2 Constraints under Formulation B

### 3.3 Definitions vs Rules

### 3.4 Comparison with the Main Formulation

### 3.5 Strengths and Weaknesses of Each

## 4. Implementation

### 4.1 Dependencies and How to Run

The solver is a single file, `solver.py`, needing only Python 3 and the `z3-solver` package. A bare run solves one instance under the main formulation:

    python solver.py instances/sat1.txt

The most useful switches are `-f b` to select Formulation B, `--extended` to add X1 to X3 (with `--constraints X1,X3` for a subset and `--invigilators`, `--closed`, `--slots-per-day`, `--max-per-day` to change their parameters), `--check-unique`, `--explain`, `--stats`, `--test` and `--benchmark` for the scaling experiment of 5.5. Any number of instance files can be given at once, and a file name missing from the working directory is looked up in the `instances` folder next to the script. Appendix B lists every option.

### 4.2 Input Parsing and Integrity Statement

`read_file()` and the `Instance` class come from the module template. We made three changes to them, all syntax fixes: a missing `f` prefix on an error message, a regular expression moved into a raw string, and a stray semicolon removed. Everything else — the preprocessing, both encodings, the solver driver, the verifier, the tests and the command line — is our own work. The parser reads the four counts, then the room capacities, then the enrollment lines as `<exam> <student>` pairs under the template's own attribute name; repeated lines are ignored since the pairs are held in sets.

### 4.3 Solving Pipeline

Solving runs through five stages. `read_file` builds an `Instance`; `preprocess` computes n(e), St(s) and the conflicting pairs without touching Z3; `build_model` dispatches to `build_model_a` or `build_model_b` and returns a `Solver` with its variables; `solve` calls `check`, and on `sat` hands the model to `decode`, which produces (exam, slot, room) triples either by reading off the two integers per exam or by collecting the true `x(e, t, r)` variables. The triples go to `verify` before anything is claimed about them.

### 4.4 Output Format and Timing Methodology

On `sat` the program prints `sat`, then one line per exam ordered by slot and then room:

    Exam:  0  Room:  0  Slot:  0

On `unsat` it prints `unsat`, followed by the core when `--explain` was asked for. The last line reports the time, for example `Time taken: 12.08 ms`. That figure measures `solver.check()` alone, timed with `time.perf_counter`, matching the coursework's separation of Step 2 from the reading and encoding steps: parsing, model construction and model extraction are excluded by design. If Z3 returns `unknown` under a resource limit, the program prints `unknown` with Z3's reason rather than claiming unsat.

### 4.5 Handling Multiple Solutions

The specification asks what happens when more than one timetable exists: after decoding, `another_timetable_exists` adds a blocking clause demanding that at least one exam differ from the timetable just found — for Formulation A a disjunction of `slot(e) != t or room(e) != r` over its triples, for Formulation B a disjunction of `Not(x[e, t, r])` — and calls `check` again. `sat` means a second timetable exists, `unsat` that the one found was unique. The clause lives inside `push` and `pop`, so the solver returns to its original state and the reported time and statistics belong to the first check.

### 4.6 UNSAT-Core Explanation

A bare `unsat` says only that no timetable exists, not why. With `--explain`, every constraint goes in through `assert_and_track` with a label naming the constraint and the exams or rooms involved, and `core.minimize` keeps the core as small as Z3 can; the surviving labels are unsatisfiable on their own. On `unsat1.txt` the core is a single constraint, `C3: exam 0 (3 students) must fit room`: exam 0 is larger than every room available. The definitions linking `y(e, t)` to the `x(e, t, r)` variables are asserted outside the tracking mechanism — they are part of the encoding, not a rule about the timetable, and should not be named as a cause of unsatisfiability.

### 4.7 Independent Verification and Test Suite

`verify` checks a timetable in plain Python, with no Z3 object anywhere: every exam has an in-range slot and room (C1), no cell holds two exams (C2), each room seats its exam (C3), and no student has clashing or consecutive exams (C4, C5); given an extended configuration it checks the enabled X1–X3 the same way. It runs on every timetable the solver produces, and the printed verification line keeps a solver bug distinct from a verifier complaint.

Correctness rests on `python solver.py --test`, six cases that pass in about nine seconds. All twenty provided instances must return the verdict their file name promises, under both formulations. Three hundred random small instances must agree with `brute_force_sat`, which enumerates every way of assigning distinct slot-room cells and asks `verify` about each; the instances stay small enough for this exhaustive reference to be quick. A further one hundred and fifty repeat the comparison with the additional constraints on, one at a time and all together, with randomised day sizes. Every reported unsat core must itself be unsatisfiable when re-checked, `sat1` must be unique and `sat6` not. A final fault-injection case hands `verify` one deliberately broken timetable per constraint, so the verifier cannot be vacuously agreeing.

### 4.8 Known Bugs and Limitations

Neither the test suite nor the comparison against exhaustive search found a wrong verdict. Three limitations are worth stating before a reader discovers them. The parameters of X1 to X3 are ours rather than derived from the data, so an instance solved with `--extended` answers a question we invented alongside the official one; that is why they are off by default. There is no timeout or fallback strategy, and Formulation A slows sharply on tightly packed inputs — about 48 seconds on one of our 40-exam instances — so a much larger unseen instance could run for a long time. And the solver answers feasibility only: it does not prefer one legal timetable over another, so nothing here optimises room utilisation or convenience.

## 5. Evaluation

### 5.1 Experimental Setup

*Machine specification and Python/Z3 versions to be provided by the group / 运行机器配置与 Python/Z3 版本待组员提供*

### 5.2 Correctness on the 20 Provided Instances

*Full run needed: 20 instances × Formulations A/B, with timing and verification columns / 待跑全量实验：20 实例 × A/B，含耗时与校验列*

### 5.3 Effect of Additional Constraints

*Run with --extended and record sat→unsat cases / 待跑 --extended，记录 sat→unsat 案例*

### 5.4 Uniqueness and UNSAT Core Results

*Run --check-unique and --explain to collect samples / 待跑 --check-unique 与 --explain 取样例*

### 5.5 Scaling Experiment: A vs B

*Data already in repo (scaling_results.csv); add conflict/decision columns when drafting / 数据已在仓库，写作时补 conflicts/decisions 列*

### 5.6 Cross-Validation against Brute Force

## 6. Discussions

### 6.1 Why B Scales Better on Large Instances

### 6.2 The Non-Monotonic Crossover at 30 Exams

### 6.3 Constraint Tightening and Satisfiability

### 6.4 Limitations

## 7. Conclusion

### 7.1 Summary of Achievements

### 7.2 Future Extensions

## 8. References

## Appendix A: Full terminal outputs for selected instances

## Appendix B: Command-line reference
