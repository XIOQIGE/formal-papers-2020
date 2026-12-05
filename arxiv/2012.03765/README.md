# Certified Robustness of Nearest Neighbors against Data Poisoning and Backdoor Attacks (`arXiv:2012.03765`)

## Source & Attribution

- **Title**: *Certified Robustness of Nearest Neighbors against Data Poisoning and Backdoor Attacks*
- **Author(s)**: Jinyuan Jia, Yupei Liu, Xiaoyu Cao, Neil Zhenqiang Gong
- **Copyright**: Copyright © 2020 Jinyuan Jia, Yupei Liu, Xiaoyu Cao, Neil Zhenqiang Gong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03765 (`arXiv:2012.03765v2`, AAAI 2022 camera-ready)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, theorems (Theorems 1–4), and grouping guarantees from Jinyuan Jia, Yupei Liu, Xiaoyu Cao, and Neil Zhenqiang Gong, *"Certified Robustness of Nearest Neighbors against Data Poisoning and Backdoor Attacks"* (`arXiv:2012.03765v2`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, the formalization covers:
- **Problem setup (Section 2)**: multiset datasets allowing duplicate training examples, the poisoning size $S(D_{tr}, D_{tr}^*) = \max\{|D_{tr}^*|, |D_{tr}|\} - |D_{tr}^* \cap D_{tr}|$, its metric properties and exact equivalence with minimum single-example edit distance (add/remove/modify), deterministic majority-vote prediction for kNN (with collision-free deterministic tie-breaking ranking) and rNN on arbitrary pseudometric spaces, and certified accuracy $CA(e)$ (Equation (1)) together with exact attainment of the minimum.
- **Individual certification (Section 3.1, Appendices A–B)**: multiset neighborhood stability under data poisoning for both rNN and kNN, **Theorem 1** (Equation (2)) for both kNN and rNN plus tightness of the certified radius for rNN, and **Theorem 2** (Equation (3)) for both kNN and rNN.
- **Joint certification & ISLAND grouping (Section 3.2, Appendix C)**: **Theorem 3** (Equations (4)–(5)) for rNN (with a counterexample to the literal tie-unadjusted ordering of Equation (4) and sharp repaired versions; see Formalization Notes below), **Theorem 4** (Equation (6)), and a complete formalization of the **ISLAND** grouping strategy proving partition validity, certification soundness, and dominance over Theorem 2 individual certification.
- **Concrete witnesses and counterexamples**: a concrete counterexample to literal Equation (4) in Theorem 3, a concrete counterexample illustrating Section 3.2's remark that kNN does not support joint certification, a Figure 1 instance (`e = 3`, two test examples) where joint certification yields `1 / 2` while individual certification yields `0`, and unconditional non-degenerate joint-hypothesis non-vacuity witnesses for Theorems 1–4.

Section 4 of `arXiv:2012.03765v2` presents empirical evaluations on MNIST and CIFAR10 (HOG and CLIP feature extractors and plots) rather than mathematical claims and is outside the mathematical theorem scope.

## Main Results

All declarations reside in `namespace Papers.arxiv_2012_03765`.

| Paper reference (`main.tex`) | Lean declaration(s) | Description |
| :--- | :--- | :--- |
| Section 2 (`main.tex:194`) | `poisoningSize`, `poisoningSize_eq_sInf_reachableInEdits` | Poisoning size $S(D_{tr}, D_{tr}^*)$ and exact equivalence with minimal add/remove/modify edits |
| Section 2, Eq. (1) (`main.tex:199-203`) | `certifiedAccuracy`, `exists_poisoned_eq_certifiedAccuracy` | Certified accuracy $CA(e)$ and exact attainment of the minimum |
| Section 3.1 (`main.tex:216-224`) | `rnnNeighbors`, `rnnPredict`, `knnNeighbors`, `knnPredict`, `majorityVote`, `runnerUpLabel`, `certifiedRadius` | rNN, kNN with deterministic collision-free ranking, lexicographic label tie-breaking, and certified radius $e^*$ |
| Theorem 1, Eq. (2) (`main.tex:225-232`, App. A) | `knn_certified_prediction`, `rnn_certified_prediction`, `rnn_certifiedRadius_sharp` | Individual certified label invariance for kNN and rNN (plus tightness for rNN) |
| Theorem 2, Eq. (3) (`main.tex:239-246`, App. B) | `knn_individual_certification`, `rnn_individual_certification` | Individual certification lower bound on $CA(e)$ for kNN and rNN |
| Theorem 3, Eqs. (4)–(5) (`main.tex:261-277`) | `rnn_joint_group_certification`, `rnn_joint_group_certification_of_antitone_cost`, `rnn_joint_group_certification_sorted`, `theorem_3_literal_ordering_counterexample` | Joint certification lower bound for a group $\mathcal{U}$ in rNN under repaired tie-adjusted ordering (and counterexample to literal Eq. (4)) |
| Theorem 4, Eq. (6) (`main.tex:290-298`, App. C) | `joint_certification_aggregate`, `rnn_joint_certification`, `rnn_joint_certification_ordered` | Weighted-average aggregation of group certified accuracy bounds over disjoint partitions |
| Section 3.2 ISLAND (`main.tex:308-314`) | `islandGroups`, `islandGroups_valid`, `islandCertBound`, `island_certification_sound`, `individual_le_island_bound` | ISLAND grouping algorithm, validity, soundness, and dominance over individual certification |
| Section 1 Fig. 1 & Section 3.2 remark (`main.tex:142-149, 256, 281`) | `joint_strictly_beats_individual_witness`, `knn_joint_certification_counterexample` | Strict improvement of joint over individual certification, and failure of joint certification for kNN |

## Formalization Notes

- **Ordering condition in Theorem 3 (Section 3.2 of `arXiv:2012.03765v2`)**:
  In Theorem 3 (`main.tex:266-276`), the group $\mathcal{U} = \{(\mathbf{x}_i, y_i)\}_{i=1}^m$ is ordered according to Equation (4) (`main.tex:268`),
  $$(s_{a_1} - s_{b_1}) \cdot \mathbb{I}(a_1 = y_1) \ge (s_{a_2} - s_{b_2}) \cdot \mathbb{I}(a_2 = y_2) \ge \cdots \ge (s_{a_m} - s_{b_m}) \cdot \mathbb{I}(a_m = y_m),$$
  and the proof (`main.tex:285`) deduces from Equation (4) that the per-example cost in Equation (5),
  $$c_i = \max(s_{a_i} - s_{b_i} - e + \mathbb{I}(a_i > b_i), 0) \cdot \mathbb{I}(a_i = y_i),$$
  is non-increasing in $i$. Because Equation (4) omits the tie-breaking term $+ \mathbb{I}(a_i > b_i)$ present in Equation (5), two examples with equal vote gap $s_{a_i} - s_{b_i}$ and opposite tie-breaking directions (e.g., $a_1 < b_1$ placed before $a_2 > b_2$) can satisfy Equation (4) while having $c_1 < c_2$. In that situation, the tail sum in Equation (5) overestimates the minimum misclassification cost and produces a bound strictly exceeding $CA(e)$.
  - **Counterexample**: `Papers.arxiv_2012_03765.theorem_3_literal_ordering_counterexample` constructs an explicit duplicate-free training dataset `D_tr` on `ℝ` with `Fin 3` labels, radius `r = 1`, poisoning size `e = 1`, and a group `U` of size `m = 3` with pairwise distinct predicted labels and strict clean vote margins (`s_a > s_b`, zero clean ties) satisfying literal Equation (4) (`2 ≥ 2 ≥ 0`) with optimal index `w = 3 ≤ m` (yielding `(w - 1) / m = 2 / 3`), while a single training-example modification achieves accuracy `1 / 3 < 2 / 3`.
  - **Repair**: Ordering $\mathcal{U}$ by the tie-adjusted margin `(s_{a_i} - s_{b_i} + I(a_i > b_i)) · I(a_i = y_i)` (`tieAdjustedCorrectMargin`) ensures `c_i = max(tieAdjustedCorrectMargin - e, 0)` is non-increasing for every `e ≥ 0`. Theorem 3 is proved under this repaired ordering (`rnn_joint_group_certification`), under the even more general condition `Antitone c` (`rnn_joint_group_certification_of_antitone_cost`), and in an ordering-free variant (`rnn_joint_group_certification_sorted`) that sorts any label-distinct group automatically. Theorem 4 (`rnn_joint_certification`) and ISLAND (`island_certification_sound`) build directly on the repaired Theorem 3.
- **Consistent deterministic tie-breaking for runner-up labels**: For multiclass classification (`[Fintype L] [LinearOrder L] [Nontrivial L]`, covering any $c \ge 2$ classes), the runner-up label `runnerUpLabel` is selected among $l \ne a$ using the same lexicographic `(voteCount, label)` tie-breaking rule as `majorityVote`. This ensures `tieAdjustedMargin_le_competitor` controls every competitor label $l \ne a$, making Theorems 1–4 hold for arbitrary numbers of classes.
- **Deterministic kNN ranking and metric generality**: Following `main.tex:219`, kNN tie-breaking is formalized via an injective embedding `rank : X × L ↪ R` into a linear order `R`, breaking distance ties in favor of larger `rank`. Both kNN and rNN are formalized on arbitrary `[PseudoMetricSpace X]` carriers (subsuming every `MetricSpace X` as well as feature-extractor pseudometrics).

## Module Layout

- `Papers/arxiv_2012_03765.lean`: top-level module importing all four submodules.
- `Papers/arxiv_2012_03765/Defs.lean`: core definitions and API for poisoning size, edit distance, majority voting, rNN/kNN, certified radius, and certified accuracy.
- `Papers/arxiv_2012_03765/IndividualCertification.lean`: neighborhood stability and Theorems 1–2 (plus rNN radius sharpness).
- `Papers/arxiv_2012_03765/JointCertification.lean`: Theorems 3–4 and the ISLAND grouping strategy.
- `Papers/arxiv_2012_03765/Witnesses.lean`: counterexamples, Figure 1 witness, and unconditional non-vacuity witnesses for Theorems 1–4.
