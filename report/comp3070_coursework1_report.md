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

### 1.2 Proposed Approach

### 1.3 Report Structure

## 2. Formulations of the Problem(s)

### 2.1 Notation and Derived Quantities

### 2.2 Decision Variables

### 2.3 Domain Constraints (non-constraint part)

### 2.4 Main Constraints

#### 2.4.1 C1 — One room and one slot per exam

#### 2.4.2 C2 — At most one exam per room per slot

#### 2.4.3 C3 — Room capacity

#### 2.4.4 C4 — No consecutive slots per student

#### 2.4.5 C5 — No same-slot clash per student

*Each constraint follows the same four-part structure: mathematical formula → meaning → why it is correct → corresponding Z3 API. / 每条统一四段式：公式→含义→正确性论证→对应 Z3 API*

### 2.5 Additional Constraints

#### 2.5.1 X1 — Invigilator limit

#### 2.5.2 X2 — Room unavailability

#### 2.5.3 X3 — Daily exam load per student

*X1/X2 default parameters to be confirmed by the group / 默认参数是否定稿，待组员确认*

### 2.6 Correctness of the Formulation

## 3. Alternative Formulation(s) and Solution(s)

### 3.1 Boolean One-Hot Encoding

### 3.2 Constraints under Formulation B

### 3.3 Definitions vs Rules

### 3.4 Comparison with the Main Formulation

### 3.5 Strengths and Weaknesses of Each

## 4. Implementation

### 4.1 Dependencies and How to Run

### 4.2 Input Parsing and Integrity Statement

### 4.3 Solving Pipeline

### 4.4 Output Format and Timing Methodology

### 4.5 Handling Multiple Solutions

### 4.6 UNSAT-Core Explanation

### 4.7 Independent Verification and Test Suite

### 4.8 Known Bugs and Limitations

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
