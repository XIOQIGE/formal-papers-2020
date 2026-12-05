# Formalization of *A limitation on the KPT interpolation* (`arXiv:2004.02448v1`)

Formalization in Lean 4 of Jan Krajíček, *"A limitation on the KPT interpolation"*, Logical
Methods in Computer Science 16(3:9)2020 (`arXiv:2004.02448v1`, submitted `2020-04-07`, published
`2020-08-12`, `limitation-lmcs.tex`).

## Source & Attribution

- **Title**: *A limitation on the KPT interpolation*
- **Author(s)**: Jan Krajíček
- **Copyright**: Copyright © 2020 Jan Krajíček (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.02448 (`arXiv:2004.02448v1`, submitted `2020-04-07`); published in *Logical Methods in Computer Science*, Vol. 16, Issue 3, Paper 9 (`2020-08-12`), DOI: https://doi.org/10.23638/lmcs-16(3:9)2020 (`limitation-lmcs.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- All definitions, intermediate claims, and theorems from `limitation-lmcs.tex` (Definition 1,
  Theorem 2, Claims 1–2, and Remarks (1) and (3)) are formalized in `Papers.arxiv_2004_02448`
  with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
  only.
- Theorem 2 (`no_kptInterpolation_of_containsLK32`, `no_kptInterpolation_of_hardDisjointNPPair`,
  `no_kptInterpolationCR_of_containsLK32`, `no_kptInterpolation_lk32CutVerify`) and the Remark (3)
  generalization (`no_kptInterpolation_of_modusPonens`) prove unconditionally that no
  propositional proof system satisfying the stated simulation and disjointness-proof assumptions
  admits KPT interpolation.
- In accordance with Remark (1) of the paper, `isHardDisjointNPPair_of_oneWayPerm_hardCore` proves
  that a polynomial-time one-way permutation with a polynomial-circuit hard-core bit generates a
  hard disjoint $\mathrm{NP}$ pair (`IsHardDisjointNPPair`), conditioned explicitly on the
  hard-core bit hypothesis. Remark (2) is a literature citation to Krajíček's monograph
  (*Proof Complexity*, Sec. 18.7) listing systems (`EF`, `F`, $\mathrm{TC}^0$-`F`,
  $\mathrm{AC}^0$-`F` above small depth) satisfying these assumptions under cryptographic
  hypotheses.

## Module Structure

| Module | Contents | Source correspondence |
| :--- | :--- | :--- |
| [`HybridFrequency`](Papers/arxiv_2004_02448/HybridFrequency.lean) | Language slices, `pmfProb`, `IsHardSliceDist`, `IsHardDisjointNPPair`, hybrid distributions $W_i[m]$ / $W[m]$, Claim 2, coordinate averaging, finite `(n = 2, c = 1)` witness | `limitation-lmcs.tex`, lines 137–144, 244–269, 276–285 |
| [`Defs`](Papers/arxiv_2004_02448/Defs.lean) | `DisjointYVars`, `KPTWinAt`, `HasKPTInterpolation`, `HasKPTInterpolationCR`, Definition 1 $m = 2$ positive benchmark (`truthTableVerify`), `disjointnessFormula`, `HasShortDisjointnessProofs`, `kptInductionDisjuncts`, `kptInductionFormula` (Equation (5)), `ContainsCutFreeLK`, `HasPolyModusPonens` | `limitation-lmcs.tex`, lines 89–121, 135, 166–170, 181–215 |
| [`InductionClaim`](Papers/arxiv_2004_02448/InductionClaim.lean) | Disjunct evaluation and falsification witnesses, unique tautology on $W_i[m]$, Claim 1 via `ContainsLK32`, Remark (3) proof via `ContainsCutFreeLK` + `HasPolyModusPonens` | `limitation-lmcs.tex`, lines 166–170, 216–226 |
| [`AdviceReduction`](Papers/arxiv_2004_02448/AdviceReduction.lean) | Segment-prefix polynomial-time round simulation, canonical falsification witnesses `canonDisjB`, binary-search reduction `exists_kpt_sepCircuit` | `limitation-lmcs.tex`, lines 274–326 |
| [`MainTheorem`](Papers/arxiv_2004_02448/MainTheorem.lean) | `exists_eval_le_pow_of_le`, `no_kptInterpolation_of_inductionProofs`, Theorem 2 variants, Remark (3) (`no_kptInterpolation_of_modusPonens`), Remark (1) OWF / OWP construction | `limitation-lmcs.tex`, lines 130–170, 230–326 |

## Key Formalized Results

- **Definition 1 ($m = 2$ positive benchmark)** (`Defs.lean`): `exists_kpt_m_eq_two_benchmark`,
  `exists_kpt_m_eq_two_truthTable`.
- **Claim 1** (`InductionClaim.lean`): `claim_first_kptInductionFormula`,
  `claim_first_kptInductionFormula_fixed_m`, and `claim_first_kptInductionFormula_of_modusPonens`
  (Remark (3)).
- **Claim 2** (`HybridFrequency.lean`): `claim_second_hybrid_bound`,
  `claim_second_hybrid_bound_prodSlice`, `claim_second_hybrid_bound_uniform`, together with
  coordinate-fixing averaging (`exists_fix_prefix_ge_avg_div`, `exists_fix_suffix_ge_avg_div`)
  and an explicit unconditional `(n = 2, c = 1)` `IsHardSliceDist` witness
  (`exists_finite_hardSliceDist_witness`).
- **Binary-search advice reduction** (`AdviceReduction.lean`): `exists_kpt_sepCircuit`.
- **Theorem 2 & Remarks** (`MainTheorem.lean`): `no_kptInterpolation_of_containsLK32`,
  `no_kptInterpolation_of_hardDisjointNPPair`, `no_kptInterpolationCR_of_containsLK32`,
  `no_kptInterpolation_lk32CutVerify`, `no_kptInterpolation_of_modusPonens`, and the Remark (1)
  one-way permutation / injective OWF construction (`isHardSliceDist_of_injOWF_hardCore`,
  `map_owfSliceMap_uniformFinPMF`, `isHardDisjointNPPair_of_oneWayPerm_hardCore`).

## Formalization Notes

- **Claim 2 (negligible error term, `limitation-lmcs.tex`, line 259):** In the printed statement
  of Claim 2, the lower bound on the frequency on $W_{i_1}[m]$ appears as $\gamma - n^{\omega(1)}$,
  immediately clarified in the same sentence as "at least $1/m$ modulo a negligible error"
  (a typographical sign omission for $n^{-\omega(1)}$). In `HybridFrequency.lean`
  (`claim_second_hybrid_bound`, `claim_second_hybrid_bound_prodSlice`, and
  `claim_second_hybrid_bound_uniform`), we prove the explicit quantitative two-sided bound
  $\lvert \Pr_{W_{i_1}[m]}[C = 1] - \Pr_{W[m]}[C = 1] \rvert \le 8 m n^{-c}$ for every circuit $C$
  of size at most $n^c$ under `IsHardSliceDist U V n c D` ($n \ge 1$, $c \ge 1$, and $m \ge 2$
  for the $W[m]$ specialization `claim_second_hybrid_bound_prodSlice`), which is negligible for
  $m = n^{O(1)}$ and arbitrarily large $c$.
- **Proof of Theorem 2 (multi-round survival probability and deterministic circuit,
  `limitation-lmcs.tex`, lines 274–326):** In step (3) of the binary-search reduction
  (`limitation-lmcs.tex`, line 321), the survival probability across $k - 1$ rounds is summarized
  informally as $\ge 1/(2m)$. Selecting the most frequent index among the $m + 1$ disjuncts in
  each of $k - 1$ rounds multiplies the survival factor by $1/(m + 1)$ per round, giving the
  explicit lower bound $(m + 1)^{-(k - 1)} - 16 m k n^{-c}$ (still a positive constant up to a
  negligible term for fixed $k \ge 1$ and $m = 3 \cdot 2^{k - 1}$). In
  `AdviceReduction.exists_kpt_sepCircuit`, we formalize this bound and construct a deterministic
  one-sided separating circuit $C_U$ with $\Pr_{D_V}[C_U(x) = 1] = 0$ and
  $\Pr_{D_U}[C_U(x) = 1] \ge (m + 1)^{-(k - 1)} - 16 m k n^{-c}$, directly yielding the
  contradiction in `MainTheorem.no_kptInterpolation_of_inductionProofs` without needing the
  randomized fallback step on line 323.
