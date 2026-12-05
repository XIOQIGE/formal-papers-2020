# Faster Projective Clustering Approximation of Big Data (`arXiv:2011.13476v1`)

Lean 4 (`v4.36.0`) formalization of Adiel Statman, Liat Rozenberg, and Dan Feldman,
*"Faster Projective Clustering Approximation of Big Data"* (`arXiv:2011.13476v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Faster Projective Clustering Approximation of Big Data*
- **Author(s)**: Adiel Statman, Liat Rozenberg, Dan Feldman
- **Copyright**: Copyright © 2020 Adiel Statman, Liat Rozenberg, Dan Feldman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.13476v1 (`arXiv:2011.13476v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2011_13476.lean`: public re-export umbrella for `Papers.arxiv_2011_13476`.
- `Papers/arxiv_2011_13476/Defs.lean`: Euclidean space `Euc d`, clustering costs (`pointSetDist`, `cost`, `opt`, `optAmbient`), Voronoi partitions (`IsPartitionOver`, `IsOptimalPartition`), `j`-subspace family `subspaceFamily`, projective clustering costs (`sqDist`, `sqDistToSubspace`, `sqDistToSubspaces`, `cost0`, `opt0`), spherical antipodal line metric (`unitVec`, `lineDist`, `lineThrough`, `costLine`, `optLine`, `lineWeight`), `IsRhoDistance`, `IsRhoPhiPsiMetric`, `IsLogLogLipschitz`, and coreset predicates (`IsSubspaceCoreset`, `IsSingleSubspaceCoreset`).
- `Papers/arxiv_2011_13476/LineMetric.lean`: Lemma 6, Lemma 10, Lemma 11, Lemma 16, and Corollary 17.
- `Papers/arxiv_2011_13476/ClusteringPP.lean`: finite-support `PMF` semantics of Algorithm 1 (`Clustering++`) and generalized Arthur–Vassilvitskii Theorem 13 (Theorem 7 of `[statman2020k]`).
- `Papers/arxiv_2011_13476/KLineMeans.lean`: repaired Algorithm 2 (`k-Line-Means++`), Theorem 14 (approximation + `O(n k d)` operation count), counterexample to literal unweighted Algorithm 2, and exponential bi-criteria tail bounds.
- `Papers/arxiv_2011_13476/Coreset.lean`: repaired Algorithm 3 (`k j-Subspace-Coreset`), Theorem 20 (coreset accuracy + repaired bi-criteria size/runtime), and counterexamples to literal line-693 scaling and the literal `O(m* log n)` size claim.
- `Papers/arxiv_2011_13476/BSS.lean`: Batson–Spielman–Srivastava (2012) trace-potential barrier spectral sparsifier for general (possibly singular) Gram matrices.
- `Papers/arxiv_2011_13476/CNW.lean`: Cohen–Elder–Musco–Musco–Persu (CEMMP 2015) Lemma 11 and repaired Lemma 22 of this paper, coreset composition and Algorithm 5 two-stage fixed-size coreset, and witness to literal Lemma 22 / Algorithm 4 parameter discrepancies.
- `Papers/arxiv_2011_13476/NonVacuity.lean`: concrete, unconditional, non-degenerate joint-hypothesis witnesses in `ℝ³` (`P = {e₀, e₁, e₂}`, `opt₀(P, 2, 1) = 1 > 0`).

## Formalized Results

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2011_13476.*`) |
| --- | --- |
| Definition 1, Definition 2 (`main.tex:313-336`) | `pointSetDist`, `cost`, `opt`, `IsPartitionOver`, `IsOptimalPartition` |
| Definition 3, Definition 4 (`main.tex:338-355`) | `subspaceFamily`, `sqDist`, `sqDistToSubspace`, `sqDistToSubspaces`, `cost0`, `opt0` |
| Definition 5 (`main.tex:358-371`) | `unitVec`, `lineDist`, `lineThrough`, `lineDistToSubspace`, `lineDistToSubspaces`, `costLine`, `optLine`, `lineWeight` |
| Lemma 6 (`main.tex:387-404`) | `lemma_2app_pointwise`, `lemma_2app_cost`, `lemma_2app_opt` |
| Definition 8, Definition 9 (`main.tex:535-548`) | `IsRhoDistance`, `IsRhoPhiPsiMetric` |
| Lemma 10 (`main.tex:553-565`) | `IsLogLogLipschitz`, `lemma_leolem_rho`, `lemma_leolem_gt_one`, `lemma_leolem_le_one`, `sqDist_isRhoPhiPsiMetric` |
| Lemma 11 (`main.tex:567-582`) | `lineDist_isTwoDistance`, `lemma_2dist` |
| Algorithm 1 (`main.tex:594-611`), Theorem 13 (`main.tex:612-618`) | `clusteringPPStep`, `clusteringPP`, `clusteringPP_expected_cost_le_optAmbient`, `theorem_mainthe` |
| Algorithm 2 (`main.tex:619-627`), Theorem 14 (`main.tex:628-647`) | `kLineMeansPP`, `linesOfCenters`, `theorem_badconst`, `kLineMeansPP_time_bound` |
| Lemma 16 (`main.tex:652-658`), Corollary 17 (`main.tex:660-668`) | `lemma_col8`, `lemma_col8_subspaces`, `corollary_costeq` |
| Definition 19 (`main.tex:669-672`), Algorithm 3 (`main.tex:674-695`) | `IsSubspaceCoreset`, `IsSingleSubspaceCoreset`, `nearestLineRep`, `projectedLineWeights` |
| Theorem 20 (`main.tex:698-737`) | `theorem_mainth_coreset`, `theorem_mainth_bicriteria_size` |
| Lemma 22 (citing CEMMP 2015 Lemma 11; `main.tex:833-835`), Algorithm 4 (`main.tex:837-875`) | `bss_spectral_sparsifier`, `matrix_cnw_sparsifier`, `lemma_cnw2_repaired` |
| Algorithm 5 (`main.tex:878-889`) | `isSubspaceCoreset_comp`, `isSingleSubspaceCoreset_comp`, `theorem_algorithm5_fixed_size_coreset` |

## Formalization Notes

During formalization of the compiled source (`main.tex`, `arXiv:2011.13476v1`), four literal discrepancies between the pseudocode/statements and their intended mathematical claims were identified, verified with compiling counterexamples under standard Lean axioms, and proved in repaired form:

1. **Unweighted sampling call in Algorithm 2 (`main.tex:626`) and Theorem 14 (`main.tex:628-647`)**:
   Line 626 literally invokes `Clustering++(P, w, X, t, f_ℓ)` with the original weight `w` rather than the norm-squared lifted weight `w_ℓ(p) = w(p) ‖p‖²` used in the proof of Theorem 14 (`main.tex:640`). On an 11-point dataset in `ℝ²` (`5` short points on each coordinate axis and `1` far point `(10⁶, 10⁶)`), `theorem_badconst_unweighted_counterexample` proves that literal `kLineMeansPPUnweighted` violates Theorem 14 at `k = 2, δ = 1/2` (`opt₀(P, 2, 1) ≤ 1`, while the literal algorithm outputs cost `≥ 10¹²` with probability `≥ 25/33 > 1/2`). Passing `lineWeight w` (`kLineMeansPP`) restores Theorem 14 (`theorem_badconst`, `kLineMeansPP_time_bound`).

2. **Point-scaling step in Algorithm 3 (`main.tex:693`) and Theorem 20 Part 1 (`main.tex:698-727`)**:
   Line 693 literally sums cluster weights `u = ∑_{p ∈ P_i} w(p)` and scales `c'_i ← u · c_i`, which contradicts the Abstract (`main.tex:218`, *"We then project the points on these lines..."*) and fails the coreset property because squared distances scale quadratically with vector norms and unprojected points on a line do not preserve distance to other subspaces. On a 4-point dataset in `ℝ²`, `theorem_mainth_literal_scaling_counterexample` refutes both literal `u • c_i` scaling and unprojected `(c_i, u)` weighting even when `cost₀(P, L(C)) = 0`. Projecting each `p ∈ P_c` orthogonally onto `ℓ(c)` and collapsing via `projectedLineWeights` (`u(c) = ∑_{p ∈ P_c} w(p) (⟨c, p⟩ / ‖c‖²)²`) proves `cost0_projectedLineWeights_eq` and the exact `((1/ψ + 2ψ) ε α + 2ψ, 𝕊(j))`-coreset bound (`theorem_mainth_coreset`).

3. **Literal `|C'| = O(m* log n)` size claim in Theorem 20 Part 2 (`main.tex:702-703`)**:
   Theorem 20 claims that Algorithm 3 outputs `C ⊆ P` of size `|C'| = O(m* log n)` where `m*` is the smallest `m` with `opt₀(P, m, 1) ≤ ε α opt₀(P, k, j)`. Because `opt₀(P, m, 1)` minimizes over arbitrary lines in `ℝ^d` whereas Algorithm 3 selects lines passing through input points `c ∈ P`, there is an unbounded gap when an optimal line (such as `span(e₀)`) passes through the midpoint of pairs of input points. For every universal constant `K : ℝ`, `theorem_mainth_literal_size_bound_counterexample` constructs an instance in `ℝ^(N+4)` with `m* ≤ 4` where every `C ⊆ P` achieving `cost₀(P, L(C)) < ε opt₀(P, 2, 1)` requires `|C| > N / 2 > K · 4 · ln |P|`. Using the bi-criteria threshold `128 · opt₀(P, w, m, 1) ≤ ε · cost₀(P, w, C̃)`, `theorem_mainth_bicriteria_size` proves that `1 + ⌈8 m + 8 ln(1/δ)⌉` steps of repaired `k-Line-Means++` achieve the stopping condition and coreset guarantee with probability `≥ 1 - δ` in `≤ 8 n (1 + t) d` arithmetic operations.

4. **Parameter range and cardinality expression in Lemma 22 (citing CEMMP 2015 Lemma 11) / Algorithm 4 (`main.tex:833-875`) and Algorithm 5 (`main.tex:878-889`)**:
   Compiled Lemma 22 of this paper (which cites Lemma 11 of Cohen–Elder–Musco–Musco–Persu 2015) literally states `ε ∈ (0, 9/10]`, uses the macro `\KSC` (`(ε, 𝕊(j))`-coreset with unbound `j` rather than `k`), and states exact cardinality `|C| = k / ε²`, while Algorithm 4 line 852 sets `δ_ℓ = ε - 2 ε²`. As witnessed by `lemma_cnw2_literal_param_discrepancy`, at `ε = 9/10` we have `δ_ℓ = -18/25 < 0` and `1 / ε² = 100/81 ∉ ℤ`. In `BSS.lean` and `CNW.lean`, we prove a self-contained Batson–Spielman–Srivastava spectral sparsifier (`bss_spectral_sparsifier`), CEMMP (2015) Lemma 11 (`matrix_cnw_sparsifier`), and repaired Lemma 22 of this paper (`lemma_cnw2_repaired`, valid for all `ε ∈ (0, 1]` and `k ≥ 1`, outputting `C ⊆ P` with `|C| ≤ ⌈3200 k / ε²⌉`), together with the two-stage composition `theorem_algorithm5_fixed_size_coreset` (composing two `(ε / 3)`-coresets to guarantee `ε/3 + ε/3 + ε²/9 ≤ ε` for all `ε ∈ (0, 1]`, repairing the `(ε / 2)` composition in Algorithm 5 lines 885–886 whose composed error is `ε + ε² / 4`).

## Upstream Libraries Used

- **Mathlib**: `EuclideanSpace`, `Submodule.starProjection`, `PMF`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.IsHermitian.spectral_theorem`, `Matrix.frobenius_norm_def`, `Real.young_inequality_of_nonneg`, `convexOn_rpow`.
- **TauCeti**: `TauCeti.Analysis.Matrix.Sqrt` (`PosDef.posDef_inv_sub_smul_iff`, `PosSemidef.trace_sqrt_mul_mul_sqrt`, `PosDef.isUnit_det_sqrt`), `TauCeti.Analysis.Matrix.EuclideanLin` (`rank_eq_finrank_range_toEuclideanLin`), `TauCeti.LinearAlgebra.Matrix.PosSemidef` (`toBlocks₁₁`, `toBlocks₂₂`).
- **CslibFrontier**: `CslibFrontier.Probability.PMF.{Event,ToReal}` (`toOuterMeasure_toReal_add_compl`, `toOuterMeasure_eq_tsum_mul_indicator`, `toOuterMeasure_toReal_mono`).
- **PaperLib**: `PaperLib.LinearAlgebra.Matrix.OrderedSVD.{Basic,WeylMirskyEckart}` (`exists_svd_factorization`, `tail_sum_sq_singVal_le_frobenius_norm_sub_sq_of_rank_le`, `vonNeumann_abs_re_trace_le`, `sum_sq_singVal_eq_frobenius_norm_sq`), `PaperLib.LinearAlgebra.Matrix.Woodbury` (`sherman_morrison_inv_add_smul_vecMulVec`).
