# Formalization of `arxiv-2012.06471`: *Approximate Completely Positive Semidefinite Factorizations and Their Ranks*

## Formalization Notes

Paper: Paria Abbasi, Andreas Klingler, and Tim Netzer, *Approximate Completely Positive Semidefinite
Factorizations and Their Ranks* (`arXiv:2012.06471v3`, `main.tex`).

### Note 1: Singleton Diameter-Zero Edge Case in the Approximate Carathéodory Theorem (Theorem 8)

1. **Exact source location**: `main.tex`, Section 2, Theorem 8 (lines 306–312):
   > Let $P \subseteq \mathbb{R}^d$ be a bounded set and $\varepsilon > 0$. Then for
   > $k = \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil$ the set $\mathrm{conv}_k(P)$ is
   > $\varepsilon$-dense in $\mathrm{conv}(P)$, meaning that for each $a \in \mathrm{conv}(P)$
   > there exists some $b \in \mathrm{conv}_k(P)$ such that $\|a - b\|_2 < \varepsilon$.

2. **Mathematical counterexample**: Take any singleton $P = \{x_0\} \subseteq \mathbb{R}^d$ and any
   $\varepsilon > 0$. Then $P$ is bounded and $a = x_0 \in \mathrm{conv}(P) = \{x_0\}$, satisfying
   every hypothesis of Theorem 8. However, $\mathrm{diam}(P) = 0$, so
   $$k = \left\lceil \frac{\mathrm{diam}(P)^2}{2\varepsilon^2} \right\rceil = \lceil 0 \rceil = 0.$$
   A convex combination of at most $0$ elements of $P$ (whose weights are nonnegative and sum to
   $1$) does not exist, so $\mathrm{conv}_0(P) = \emptyset$, and no $b \in \mathrm{conv}_0(P)$ can
   satisfy $\|x_0 - b\|_2 < \varepsilon$.

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2012_06471.not_exists_mem_boundedConvexHull_ceil_singleton_euclidean` in
     `Papers/arxiv_2012_06471/PrelimApprox.lean` (and Hilbert-space form
     `Convex.not_exists_mem_boundedConvexHull_ceil_singleton` in
     `PaperLib/Geometry/Convex/ApproxCaratheodory.lean`) proves that for every $d \in \mathbb{N}$,
     $x_0 \in \mathbb{R}^d$, and $\varepsilon > 0$, `{x₀}` is bounded and `x₀ ∈ convexHull ℝ {x₀}`,
     yet `¬ ∃ b ∈ Convex.boundedConvexHull ℝ ⌈Metric.diam {x₀} ^ 2 / (2 * ε ^ 2)⌉₊ {x₀}, ‖x₀ - b‖ < ε`.

4. **Sharp amended theorems**:
   - **Positive-diameter hypothesis repair**:
     `Papers.arxiv_2012_06471.exists_mem_boundedConvexHull_euclidean_lt_of_diam_pos` in
     `Papers/arxiv_2012_06471/PrelimApprox.lean` adds `0 < Metric.diam P` and proves the exact
     formula $k = \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil$.
   - **Clamped-cardinality conclusion repair**:
     `Papers.arxiv_2012_06471.exists_mem_boundedConvexHull_max_one_euclidean_lt` in
     `Papers/arxiv_2012_06471/PrelimApprox.lean` keeps all hypotheses unchanged and replaces $k$ by
     $\max(1, \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil)$.
   - **Zero downstream impact**: Corollary 9 (`main.tex`, lines 315–322), Theorem 11 (lines
     345–350), the Section 3 completely positive commentary paragraph (lines 403–404), and
     Corollary 12 (lines 410–415) all hold **unconditionally as stated** without any repair
     hypothesis (`Papers.arxiv_2012_06471.exists_posSemidef_trace_eq_frobenius_lt_rank_le`,
     `Papers.arxiv_2012_06471.exists_cpsdRank_approx`,
     `Papers.arxiv_2012_06471.exists_completelyPosRank_approx`,
     `Papers.arxiv_2012_06471.exists_cpsdRank_approx_of_proj`), because $A = 0 \in \mathcal{S}_+^d$
     is approximated by $B = 0$ of rank $0$ while every nonzero $A \in \mathcal{S}_+^d$ has
     $\mathrm{tr}(A) > 0$ and $\lceil \mathrm{tr}(A)^2 / \varepsilon^2 \rceil \ge 1$.

## Source & Attribution

- **Title**: *Approximate Completely Positive Semidefinite Factorizations and Their Ranks*
- **Author(s)**: Paria Abbasi, Andreas Klingler, Tim Netzer
- **Copyright**: Copyright © 2023 Paria Abbasi, Andreas Klingler, Tim Netzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.06471 (`arXiv:2012.06471v3`); DOI: https://doi.org/10.1016/j.laa.2023.08.005; Linear Algebra and its Applications 677, 323–336 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

Read-only staged source: `main.tex` (arXiv preprint version `arXiv:2012.06471v3`, titled *Approximate Completely Positive Semidefinite Factorizations and Their Ranks* and published under the DOI above).
Lean umbrella module: `Papers.arxiv_2012_06471` (`Papers/arxiv_2012_06471.lean`).

## Module Overview

### `PaperLib/` Dependencies

- `PaperLib/Geometry/Convex/ApproxCaratheodory.lean`: cardinality-bounded convex hulls
  `Convex.boundedConvexHull`, exact Carathéodory stabilization at `Module.finrank ℝ E + 1`, Maurey's
  empirical-variance Hilbert-space Approximate Carathéodory theorem (positive-diameter and `max 1`
  ceiling forms), singleton diameter-zero disproof, and simplex lower-bound sharpness.
- `PaperLib/Probability/Concentration/GaussianInnerProjection.lean`: polynomial-balanced
  chi-squared Chernoff tail bounds ($w(\varepsilon) = 1 + \varepsilon^2 / 3$ on
  `TauCeti.Probability.chiSquaredMeasure`), balanced Gaussian linear projections
  `ProbabilityTheory.balancedGaussianProjectionLinearMap`, deterministic three-term polarization
  (`ProbabilityTheory.inner_sub_map_le_of_norm_sq_and_dist`), and the Udell–Townsend multiplicative
  inner-product Johnson–Lindenstrauss theorem.

### `Papers/arxiv_2012_06471/` (`namespace Papers.arxiv_2012_06471`)

- `Papers/arxiv_2012_06471/Defs.lean` (`main.tex`, lines 210–237):
  Euclidean Gram characterizations of positive semidefinite matrices (`sInf_gram_dim_eq_rank`),
  doubly nonnegative matrices (`IsDoublyNonneg`, `dnnCone`, `isSalient_dnnCone`), completely
  positive matrices and rank (`IsCompletelyPos`, `completelyPosRank`), and completely positive
  semidefinite matrices (Definition 1: `IsCompletelyPosSemidef`, `cpsdCone`,
  `cpsdCone_subset_dnnCone`, `salient_cpsdCone`).
- `Papers/arxiv_2012_06471/Cones.lean` (`main.tex`, lines 210–237):
  Closedness, solidity, and regularity of `cpCone` and `dnnCone` (`isRegular_cpCone`,
  `isRegular_dnnCone`), cone chain Eq. (1) $\mathcal{CP}^n \subseteq \mathcal{CPSD}^n \subseteq
  \mathcal{DNN}^n$ (`cpCone_subset_cpsdCone`, `cpCone_le_dnnCone`), and full-dimensionality of
  $\mathcal{CPSD}^n$ (`interior_cpsdCone_nonempty`).
- `Papers/arxiv_2012_06471/CpsdRank.lean` (`main.tex`, lines 239–282):
  `cpsdRank` (Definition 2), complex Hermitian realification `hermRealify` (Remark 3, factor at most
  $2$), `gramCpsdRank` (Definition 4), Lemma 5 (`gramCpsdRank_le_cpsdRank_and_cpsdRank_le_mul`),
  the bounded-size filtration `cpsdLeSet` / `symmFrobeniusCpsdLeSet`, and exact identity-matrix
  ranks (`completelyPosRank_one`, `cpsdRank_one`, `gramCpsdRank_one`).
- `Papers/arxiv_2012_06471/Filtration.lean` (`main.tex`, lines 283–293):
  Lemma 6: closedness (`isClosed_symmFrobeniusCpsdLeSet`, `isClosed_cpsdLeSet`) and
  semialgebraicity (`isSemialgebraic_cpsdLeSet`, `isSemialgebraic_symmFrobeniusCpsdLeSet`,
  `isClosed_and_isSemialgebraic_symmFrobeniusCpsdLeSet`).
- `Papers/arxiv_2012_06471/NonClosedness.lean` (`main.tex`, lines 237, 294–299):
  Sturmian 5-projection rational-scalar sum (`exists_five_symmProj_sum_eq_smul_one`),
  non-closedness of $\mathcal{CPSD}^n$ for $n \ge 10$ (`not_isClosed_cpsdCone_of_ten_le`,
  `not_isClosed_isCompletelyPosSemidef_of_ten_le`), and Corollary 7 unboundedness of `cpsdRank` for
  $n \ge 10$ (`not_bddAbove_cpsdRank_of_ten_le`, `forall_exists_cpsdRank_gt_of_ten_le`).
- `Papers/arxiv_2012_06471/PrelimApprox.lean` (`main.tex`, lines 302–337):
  Bounded convex hull chain on $\mathbb{R}^d$, Approximate Carathéodory Theorem 8 with singleton
  disproof and sharp repairs, low-rank PSD Frobenius approximation Corollary 9
  (`exists_posSemidef_trace_eq_frobenius_lt_rank_le`), and Udell–Townsend JL Theorem 10
  (`exists_linearMap_udellTownsend_euclidean`, `exists_matrix_udellTownsend_dotProduct`).
- `Papers/arxiv_2012_06471/MainResult.lean` (`main.tex`, lines 342–419):
  Main `cpsdRank` approximation Theorem 11 (`exists_cpsdRank_approx`,
  `exists_cpsdRank_approx_fintype`, `exists_cpsdRank_approx_of_lt_half_sq`), completely positive
  `completelyPosRank` approximation from the Section 3 commentary paragraph (lines 403–404:
  `exists_completelyPosRank_approx`, `exists_completelyPosRank_approx_of_pos`), and
  orthogonal-projection Gram representation Corollary 12 (`exists_cpsdRank_approx_of_proj`,
  `exists_cpsdRank_approx_of_proj_fintype`).
- `Papers/arxiv_2012_06471/Examples.lean` (`main.tex`, lines 401–406, 421–422):
  Section 3 commentary paragraphs (lines 401–406): asymptotic crossover between the linear-$n$ and
  logarithmic-$n$ bounds as $n \to \infty$ vs $\varepsilon \to 0^+$, non-uniqueness of $\ell$, and
  $\ell \le L$ when nonzero eigenvalues are $\ge 1$; Example 13 ($I_n$): logarithmic `cpsdRank`
  approximation (`exists_cpsdRank_approx_one`), asymptotic strict rank compression
  (`eventually_exists_cpsdRank_lt_one`), concrete benchmark verification at $\varepsilon = 1/10,
  n = 2.9 \times 10^6$ (`exists_cpsdRank_lt_one_2900000`, `exists_cpsdRank_lt_one_2900000_of_proj`),
  and the $\varepsilon = 1/2$ crossover between $80\,000$ and $83\,000$.
- `Papers/arxiv_2012_06471/ShakedMonderer.lean` (`main.tex`, lines 424–444):
  Example 14 (lines 424–428): unit-diagonal completely positive matrices
  (`exists_unit_vec_gram_of_isCompletelyPos_unit_diag`,
  `exists_completelyPosRank_approx_of_unit_diag`); Example 15 (lines 430–444): the Shaked–Monderer
  Kronecker family $V = (b \otimes C \mid D \otimes a)$ with exact $\mathrm{cp\text{-}rank}(M) =
  n^2$ (`completelyPosRank_shakedMondererMatrix`) and geometric-series compression
  $\mathrm{cp\text{-}rank}(N) \le 2n \lceil 9 / (2\varepsilon^2) \rceil$
  (`exists_completelyPosRank_approx_shakedMondererGeom`,
  `exists_completelyPosRank_lt_shakedMondererGeom_4000`).
