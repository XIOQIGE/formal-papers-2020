# Sparse Coresets for SVD on Infinite Streams (`arXiv:2002.06296`)

Unconditional Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of *Sparse Coresets for SVD on Infinite Streams* (`arXiv:2002.06296`). Every
compiled definition, fact, lemma, algorithm, and theorem in the source paper
is formalized with zero `sorry`s and zero megatheorem axioms inside
`namespace Papers.arxiv_2002_06296`.

## Source & Attribution

- **Title**: *Sparse Coresets for SVD on Infinite Streams*
- **Author(s)**: Vladimir Braverman, Dan Feldman, Harry Lang, Daniela Rus, Adiel Statman
- **Copyright**: Copyright © 2020 Vladimir Braverman, Dan Feldman, Harry Lang, Daniela Rus, Adiel Statman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.06296 (`arXiv:2002.06296`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2002_06296.lean`: Public re-export umbrella for the entire package.
- `Papers/arxiv_2002_06296/Defs.lean`: Hyperplane squared distances, linear and affine SVD
  `ε`-coresets, homogeneous lifting, row sensitivity, Thin SVD, Algorithm 1 specification, and
  Algorithm 2 packaged as a `Cslib.Streaming.Algorithm`.
- `Papers/arxiv_2002_06296/Sensitivity.lean`: Fact 1, Thin SVD existence and singular-value
  uniqueness, Lemmas 1–3, Algorithm 1 correctness and Theorem 3 (`thm:ram`), plus the
  counterexample to the un-squared sensitivity formula (`main.tex:285,359`).
- `Papers/arxiv_2002_06296/GoldenThompson.lean`: Self-contained proof of the Golden–Thompson
  trace inequality `tr(exp(A + B)) ≤ tr(exp(A) exp(B))` for real symmetric matrices via weak
  log-majorization, spectral-radius doubling, compound matrices, and symmetric Lie–Trotter.
- `Papers/arxiv_2002_06296/MatrixChernoff.lean`: Golden–Thompson i.i.d. Matrix Chernoff bounds
  and Theorem 2 (`thm:coreset`) for linear and lifted affine hyperplanes.
- `Papers/arxiv_2002_06296/StreamingBase.lean`: Deterministic monotonicity invariant of
  Algorithm 2, `Cslib.Streaming.Algorithm` invariants, infinite-stream product measure
  `streamMeasure` (`MeasureTheory.Measure.infinitePi`), finite survival-grid pushforward, and
  single-sampler Lemmas 4–6 (including the counterexample to Lemma 5's equality `main.tex:533`).
- `Papers/arxiv_2002_06296/Streaming.lean`: Multi-sampler concentration (Lemmas 7–8), exact
  conditional i.i.d. disintegration, Theorem 4 (`thm:streaming`), Theorem 1 (`O(d log d / ε²)`
  space), affine-hyperplane streaming theorem, per-update operation complexity, counterexamples
  for `main.tex:197,271`, and the unconditional non-degenerate joint-hypothesis witness
  `nondegenerate_witness_all_theorems`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2002_06296` |
| :--- | :--- |
| Definition 1 (`main.tex:176`) | `sqDistPt`, `sqDistMat`, `sqDistWeighted`, `sqDistPt_perpHyperplane`, `sqDistPt_affineHyperplane` |
| Definition 2 (`main.tex:195`) | `IsLinearSVDCoreset`, `IsAffineSVDCoreset`, `IsWeightedLinearSVDCoreset`, `IsWeightedAffineSVDCoreset`, `IsWeightedSubset` |
| Definition 3 (`main.tex:212`) | `sensitivity`, `sensitivity_nonneg`, `sensitivity_le_one`, `div_sqDistMat_le_sensitivity` |
| Definition 4 (`main.tex:225`) | `ThinSVD`, `exists_thinSVD`, `thinSVD_singVals_unique` |
| Definition 5 (`main.tex:386`) | `prefixMatrix`, `StreamState`, `svdStreamingAlgorithm` (`Cslib.Streaming.Algorithm`) |
| Fact 1 (`main.tex:343`) | `rank_transpose_mul_self` |
| Lemma 1 (`main.tex:296`) | `sensitivity_eq_row_norm_sq`, `sensitivity_eq_sum_sq_row` |
| Lemma 2 (`main.tex:321`) | `offline_mul_orthonormal`, `offline_mul_invariant`, `offlineThinSVD` |
| Lemma 3 (`main.tex:495`) | `sum_sensitivity_eq_rank` |
| Lemma 4 (`main.tex:520`) | `prob_singleton_eq_given_card_eq_one` |
| Lemma 5 (`main.tex:532`) | `expected_sampler_card_le_one`, `expected_sampler_card_lt_one`, `expected_sampler_card_eq_one_counterexample` |
| Lemma 6 (`main.tex:544`) | `prob_singleton_eq_emptyProb`, `prob_singleton_ge_quarter`, `prob_singleton_ge_one_third` |
| Lemma 7 (`main.tex:565`) | `prob_singleton_count_ge_m` |
| Lemma 8 (`main.tex:578`) | `prob_total_rows_lt_sixteen_m` |
| Algorithm 1 (`main.tex:362`) | `IsOfflineOutput`, `offlineAlg`, `offlineAlg_isOfflineOutput`, `offlineAlgOps`, `offlineAlgOps_le` |
| Algorithm 2 (`main.tex:402`) | `sampleSize`, `sampleSizeLog`, `keepThreshold`, `samplerState`, `singletonSamplers`, `svdStreamingAlgorithm`, `streamingUpdateOps` |
| Theorem 1 (`main.tex:92`) | `main_theorem_streaming_log_space` |
| Theorem 2 (`main.tex:268`) | `coreset_sampling_prob`, `coreset_sampling_affine_prob` |
| Theorem 3 (`main.tex:283`) | `ram_sensitivity_eq_sq`, `ram_sensitivity_eq_transpose_mulVec_norm_sq`, `exists_offlineOutput`, `gramSensitivity_eq_sensitivity` |
| Theorem 4 (`main.tex:485`) | `streaming_coreset_theorem`, `streaming_coreset_affine_theorem` |
| Joint non-vacuity witness | `nondegenerate_witness_all_theorems` |

## Upstream Declarations Reused

- **Mathlib**: `MeasureTheory.Measure.infinitePi` and `MeasureTheory.Measure.infinitePi_pi`
  (infinite product probability space on coin tapes), `Matrix.IsHermitian.spectral_theorem`,
  `Matrix.exp_conj`, `Matrix.exp_diagonal`, `Matrix.exp_add_of_commute`, `Matrix.exp_nsmul`,
  and `Real.volume_Ico` / `Real.volume_Icc`.
- **TauCeti**: `Submodule.inner_starProjection_orthogonal_eq_infDist_sq`
  (`TauCeti.Analysis.InnerProductSpace.Projection.Basic`) and
  `Set.powersetCard.prod_comp_ofFinEmbEquiv_symm` (`TauCeti.Order.Hom.PowersetCard`).
- **CslibFrontier**: `Cslib.Streaming.Algorithm` (`CslibFrontier.Computability.Streaming.Basic`),
  `Cslib.Probability.PMF.pi` / `sum_pi_mul_sum` (`CslibFrontier.Probability.Product`),
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` / `pi_sum_ge_one_add_mul`
  (`CslibFrontier.Probability.Chernoff`), and `CslibFrontier.Probability.PMF.{Event,ToReal}`.
- **PaperLib**: `PaperLib.LinearAlgebra.Matrix.OrderedSVD.exists_svd_factorization` /
  `singVal_eq_of_svd_factorization` (`PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`) and
  `Matrix.compound` / `compound_mul` / `compound_transpose` / `compound_one`
  (`PaperLib.LinearAlgebra.Matrix.Adjugate`).

## Formalization Notes

All core results of `arXiv:2002.06296` hold unconditionally under standard Lean axioms once the
following five localized discrepancies in the compiled source text are clarified and repaired
(each accompanied by a compiling standard-Lean-axioms counterexample where a literal statement
fails):

1. **Square-root scaling in Theorem 2 (`main.tex:271`):** The literal formula in Theorem 2 sets
   each sampled row of `C` to `(t / (m · s_A(a_i))) · a_i`, which scales squared distances by
   `(t / (m · s_A(a_i)))²` rather than `t / (m · s_A(a_i))`. For `A = [[1, 0], [1, 0]]` (`t = 1`,
   `s_A(a_i) = 1 / 2`) and `m = 1`, this yields `C = [[2, 0]]` with `μ(A, e₁⊥) = 2` vs.
   `μ(C, e₁⊥) = 4` (`Papers.arxiv_2002_06296.coreset_unrooted_scaling_counterexample`). The
   sharp repair scales each sampled row by `√(t / (m · s_A(a_i)))`, equivalently returning a
   weighted subset with weight `t / (m · s_A(a_i))` matching Algorithm 2 Line 458
   (`Papers.arxiv_2002_06296.coreset_sampling_prob`).
2. **Linear vs. affine hyperplanes (`main.tex:197, 271, 599`):** Even with square-root row
   scaling, a rescaled-row matrix `C` cannot approximate squared distances to affine hyperplanes
   (on `A = [[1, 0], [1, 0]]`, `C = [[√2, 0]]`, and `S = {x | x₀ = 1}`, `μ(A, S) = 0` while
   `μ(C, S) = (√2 - 1)² > 0`, proved in
   `Papers.arxiv_2002_06296.coreset_affine_rescaled_counterexample`). Moreover, unlifted linear
   sensitivities assign sensitivity `0` to zero rows, preventing affine approximation even with
   weighted points (`Papers.arxiv_2002_06296.coreset_affine_unlifted_counterexample`). Following
   the paper's own citation at `main.tex:599` (Section 4 of Maalouf–Jubran–Feldman 2019), linear
   hyperplanes are proved directly for both scaled-row matrices and weighted subsets, while affine
   hyperplanes are proved via the homogeneous lift `a_i ↦ (a_i, 1) ∈ ℝ^{d+1}` in
   `Papers.arxiv_2002_06296.coreset_sampling_affine_prob` and
   `Papers.arxiv_2002_06296.streaming_coreset_affine_theorem`.
3. **Missing square in Theorem 3 (`main.tex:285, 359`) and transpose shape in Algorithm 1
   (`main.tex:372`):** Theorem 3 writes `s_A(a_i) = ‖A_{i•} Z‖₂` without the square (and
   Algorithm 1 Line 372 states `Z ∈ ℝ^{r × d}` while multiplying `D Vᵀ Z = I_r` and `A Z`),
   whereas Lemma 1 (`main.tex:303`), the proof of Theorem 3 (`main.tex:381`), and Algorithm 2
   Line 440 (`main.tex:440`) use the squared norm `‖Zᵀ a_i‖₂²` with `Z ∈ ℝ^{d × r}`. The literal
   un-squared equality fails on `A = [[1], [1]] ∈ ℝ^{2 × 1}` where `s_A(a_0) = 1 / 2 ≠ 1 / √2`
   (`Papers.arxiv_2002_06296.ram_unsquared_counterexample`), and the repaired squared identity
   is proved in `Papers.arxiv_2002_06296.ram_sensitivity_eq_sq` and
   `Papers.arxiv_2002_06296.ram_sensitivity_eq_transpose_mulVec_norm_sq`.
4. **Expectation equality vs. inequality in Lemma 5 (`main.tex:533`):** Lemma 5 states
   `𝔼[|M_y^{(n)}|] = 1`, while its own proof (`main.tex:539`) establishes `≤ 1`; whenever
   `A_n ≠ 0`, strict inequality `< 1` holds (`Papers.arxiv_2002_06296.expected_sampler_card_lt_one`),
   and on `A = (1) ∈ ℝ^{1 × 1}` we have `𝔼[|M_y^{(1)}|] = 1 / 2 ≠ 1`
   (`Papers.arxiv_2002_06296.expected_sampler_card_eq_one_counterexample`). All downstream
   lemmas only use the repaired upper bound `≤ 1`
   (`Papers.arxiv_2002_06296.expected_sampler_card_le_one`).
5. **Lemma 7 intermediate step at `d = 1` (`main.tex:572`), log-power (`main.tex:93` vs.
   `main.tex:488`), and update complexity (`main.tex:93, 488, 598`):** In the proof of Lemma 7,
   the intermediate inequality `m / 4 ≥ ln(2 / δ)` fails at `d = 1` when `ε ∈ (√3 / 2, 1)`, but
   Lemma 7's conclusion `Pr(|Γ_n| ≥ m) ≥ 1 - δ / 2` still holds unconditionally for all `d ≥ 1`
   and `ε, δ ∈ (0, 1)` by observing `Pr(|M_y^{(n)}| = 1) = ∏_i (1 + s_i / r_n)⁻¹ ≥ e⁻¹ > 1 / 3`
   (`Papers.arxiv_2002_06296.prob_singleton_ge_one_third`), which gives lower Chernoff exponent
   `25 m / 48 ≥ 25 / 16 · ln(2 / δ) > ln(2 / δ)` (`Papers.arxiv_2002_06296.prob_singleton_count_ge_m`).
   Both Algorithm 2's `log₂² d` sample size (`sampleSize`, Theorem 4) and the sharper `log₂ d`
   sample size (`sampleSizeLog`, Theorem 1) are formalized. For per-update cost, Algorithm 1
   uses at most `3 d³` scalar operations (`offlineAlgOps_le`, i.e., `O(d²)` row operations), while
   Algorithm 2 also inserts the new row into all `8 m` samplers and updates all `X_n` stored rows
   (`streamingUpdateOps_le`: at most `4 d³ + 8 m + 16 m d²` scalar operations whenever
   `X_n < 16 m`).
