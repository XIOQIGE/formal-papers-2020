# Results on Competitiveness of Online Shortest Remaining Processing Time (SRPT) Scheduling with Special Classes of Inputs

Lean 4 (`v4.36.0`) formalization of Sheetal Swain, Rakesh Mohanty, and Debasis Dwibedy, *Results on Competitiveness of Online Shortest Remaining Processing Time(SRPT) Scheduling with Special Classes of Inputs* (`arXiv:2012.10307`). All definitions and Theorems 3.1–3.5 (plus the exact analysis of class `S₅`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2012_10307`.

## Source & Attribution

- **Title**: *Results on Competitiveness of Online Shortest Remaining Processing Time(SRPT) Scheduling with Special Classes of Inputs*
- **Author(s)**: Sheetal Swain, Rakesh Mohanty, Debasis Dwibedy
- **Copyright**: Copyright © 2020 Sheetal Swain, Rakesh Mohanty, Debasis Dwibedy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10307 (`arXiv:2012.10307`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2012_10307/Defs.lean`: discrete-time multiprocessor scheduling instances (`SchedulingInstance`), offline reduction with all arrival times set to `0` (`SchedulingInstance.offline`), valid preemptive schedules (`Schedule`), job completion times (`Schedule.completionTime`), makespan (`Schedule.makespan`), optimal offline makespan (`optMakespan`), McNaughton wrap-around exact characterization (`optMakespan_uniform`), and input classes `S₁`–`S₅` (`classS1`–`classS5`, `classS3Shifted`).
- `Papers/arxiv_2012_10307/SRPT.lean`: executable step-by-step online SRPT algorithm (`srptLe`, `srptAvail`, `srptOrderedAvail`, `srptStepAssign`, `srptStepRem`, `srptRem`, `srptAssign`), proof of schedule validity (`srptSchedule`), SRPT makespan (`srptMakespan`), competitive ratio (`srptCompetitiveRatio`, `IsSRPTCompetitive`), and exact closed-form SRPT trajectory and makespan on uniform unit-arrival instances (`srptRem_uniform`, `srptCompletionTime_uniform`, `srptMakespan_uniform`).
- `Papers/arxiv_2012_10307/CompetitiveAnalysis.lean`: Theorems 3.1–3.5, exact characterization of class `S₅`, permutation invariance on uniform equal-length sequences, compiling witnesses for the intermediate formula discrepancies below, and non-degenerate concrete witnesses.
- `Papers/arxiv_2012_10307.lean`: top-level re-export module for `Papers.arxiv_2012_10307`.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2012_10307.*`) | Statement summary |
| :--- | :--- | :--- |
| Section 2.1 (`main.tex:61-71`) | `SchedulingInstance`, `Schedule`, `Schedule.makespan`, `optMakespan`, `srptCompetitiveRatio` | Multiprocessor scheduling model, makespan `w`, `w_OPT`, `w_SRPT`, and `CR_SRPT = w_SRPT / w_OPT` |
| Section 2.2 (`main.tex:81-88`) | `srptSchedule`, `srptMakespan_uniform` | Valid online SRPT execution and exact uniform makespan `((N - 1) / m + 1) * p + (N - 1) % m` for `0 < m ≤ p` |
| Classes `S₁`–`S₅` (`main.tex:92-96`) | `classS1`, `classS2`, `classS3`, `classS4`, `classS5` | Special uniform unit-arrival input job sequences |
| Theorem 3.1 (`main.tex:97-113`) | `theorem_3_1`, `theorem_3_1_competitive`, `srptCompetitiveRatio_classS1_two_eq`, `theorem_3_1_sharp_two` | SRPT is `3/2`-competitive on `S₁` with `m = 2` and even `n ≥ 2`, with exact ratio `3/2 - (n^2 - 4)/(2n^2)` (attained at `n = 2`) |
| Theorem 3.2 (`main.tex:115-131`) | `theorem_3_2`, `theorem_3_2_competitive` | Exact competitive ratio `2 - 1/n` on `S₁` with `m = n ≥ 1` (`w_SRPT = 2n - 1`, `w_OPT = n`) |
| Theorem 3.3 (`main.tex:133-149`) | `theorem_3_3`, `theorem_3_3_eq`, `theorem_3_3_competitive` | SRPT is `(2 - 2/(n + 1))`-competitive on `S₂` for all `1 ≤ m ≤ n`, with exact equality at `m = n` (`w_SRPT = 2n`, `w_OPT = n + 1`) |
| Theorem 3.4 (`main.tex:150-165`) | `theorem_3_4`, `theorem_3_4_competitive`, `srptCompetitiveRatio_classS3_eq`, `theorem_3_4_shifted` | SRPT is `(2 - 3/(n + 2))`-competitive on literal `S₃` (`p = 2n`) for all `1 ≤ m ≤ n` (exact ratio `3/2 - 1/(2n)` at `m = n`); exact ratio `2 - 3/(n + 2)` holds on `S₃'` (`p = n + 2`, `m = n`) |
| Theorem 3.5 (`main.tex:166-181`) | `theorem_3_5`, `theorem_3_5_eq`, `theorem_3_5_competitive` | SRPT is `(3/2 - 1/(2n))`-competitive on `S₄` for all `1 ≤ m ≤ n`, with exact equality at `m = n` (`w_SRPT = 3n - 1`, `w_OPT = 2n`) |
| Class `S₅` (`main.tex:96`) | `srptMakespan_classS5`, `optMakespan_classS5`, `srptCompetitiveRatio_classS5` | Exact analysis of `S₅` (`2n` jobs, `n` processors, processing time `2n`): `w_SRPT = 5n - 1`, `w_OPT = 4n`, `CR_SRPT = 5/4 - 1/(4n)` |

## Formalization Notes

1. **Intermediate SRPT makespan expression in the proof of Theorem 3.1 (`main.tex:99, 113`, `arXiv:2012.10307`)**: In the proof of Theorem 3.1 (`S₁` with `m = 2` and even `n ≥ 2`), the intermediate makespan is written as `w_SRPT = (n/2)(n + 1)` on `main.tex:99` and in the numerator of `main.tex:113`, whereas the subsequent simplification `(n^2 + 2) / n^2 = 3/2 - (n^2 - 4)/(2n^2) ≤ 1.5` on `main.tex:113` corresponds to the actual SRPT makespan `w_SRPT = (n/2)n + 1 = n^2/2 + 1`. The theorem statement (`CR_SRPT ≤ 1.5`) holds unconditionally (`Papers.arxiv_2012_10307.theorem_3_1`). The discrepancy in the intermediate expression is verified under all standing constraints at `n = 4` by `Papers.arxiv_2012_10307.theorem_3_1_makespan_formula_counterexample` (`w_SRPT = 9 ≠ 10 = (4/2)(4 + 1)`).
2. **Proof-sketch equations for Class `S₃` in Theorem 3.4 (`main.tex:94, 150-165`, `arXiv:2012.10307`)**: Class `S₃` is defined on `main.tex:94` as `n` jobs each of processing time `2n`, for which `m = n` gives `w_SRPT = 3n - 1`, `w_OPT = 2n`, and `CR_SRPT = (3n - 1)/(2n) = 3/2 - 1/(2n)` (`Papers.arxiv_2012_10307.srptCompetitiveRatio_classS3_eq`). Because `(3n - 1)/(2n) ≤ 2 - 3/(n + 2)` holds for every `n ≥ 1` (with equality at `n = 1, 2`), and the same upper bound holds for all `1 ≤ m ≤ n`, the literal theorem statement of Theorem 3.4 holds unconditionally (`Papers.arxiv_2012_10307.theorem_3_4`). However, the intermediate equations `w_SRPT = 2n + 1`, `w_OPT = n + 2`, and `CR_SRPT = (2n + 1)/(n + 2) = 2 - 3/(n + 2)` in the proof sketch (`main.tex:151, 158, 165`) do not hold for `S₃` when `n ≠ 2`, as verified under all standing constraints at `m = n = 3` by `Papers.arxiv_2012_10307.theorem_3_4_proof_sketch_counterexample` (`w_SRPT = 8 ≠ 7`, `w_OPT = 6 ≠ 5`, `CR_SRPT = 4/3 ≠ 7/5`). Those three equations hold identically for the companion class `S₃'` of `n` jobs of processing time `n + 2` on `m = n` processors (`Papers.arxiv_2012_10307.theorem_3_4_shifted`).
3. **Processor count in Theorems 3.3–3.5 (`main.tex:133, 150, 166`)**: Although the statements of Theorems 3.3, 3.4, and 3.5 do not repeat `m = n`, their proofs take `m = n` processors. In our formalization we prove both the exact `m = n` makespan and competitive-ratio equalities (`theorem_3_3_eq`, `srptCompetitiveRatio_classS3_eq`, `theorem_3_5_eq`) and the full general upper bounds valid for every `1 ≤ m ≤ n` satisfying the standing constraints of Section 2.2 (`theorem_3_3`, `theorem_3_4`, `theorem_3_5`).
4. **Class `S₅` (`main.tex:96`)**: Section 3 defines class `S₅` (`2n` jobs on `n` processors, each of processing time `2n`) without stating a separate numbered theorem; we include its exact SRPT makespan, optimal offline makespan, and competitive ratio in `srptMakespan_classS5`, `optMakespan_classS5`, and `srptCompetitiveRatio_classS5`.
