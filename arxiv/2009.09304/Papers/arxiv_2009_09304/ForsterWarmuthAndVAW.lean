module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2009_09304.RidgeAndForsterWarmuth

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Forster–Warmuth Modified VAW Distribution-Free Excess-Risk Bound

This module formalizes the distribution-free leave-one-out excess-risk bound for the
Forster–Warmuth modified Vovk–Azoury–Warmuth (VAW) non-linear predictor (Appendix E and Section 3.1)
from Vaškevičius and Zhivotovskiy, *Suboptimality of constrained least squares and improvements via
non-linear predictors* (`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023) in Lean 4 under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2009_09304.pinvLeverage`, `Papers.arxiv_2009_09304.erisk`,
  `Papers.arxiv_2009_09304.extRisk`, `Papers.arxiv_2009_09304.extUnconstrainedMinRisk`,
  `Papers.arxiv_2009_09304.extUnconstrainedMinRisk_eq_unconstrainedMinRisk`,
  `Papers.arxiv_2009_09304.modifiedVawPredictor_removeNth_apply`,
  `Papers.arxiv_2009_09304.sum_pinvLeverage_eq_rank`,
  `Papers.arxiv_2009_09304.sum_pinvLeverage_le_dim`,
  `Papers.arxiv_2009_09304.modifiedVawPredictor_excess_erisk_le_of_integrable`,
  `Papers.arxiv_2009_09304.modifiedVawPredictor_excess_erisk_le_of_memLp`,
  `Papers.arxiv_2009_09304.modifiedVawPredictor_excess_erisk_le`,
  `Papers.arxiv_2009_09304.modifiedVawPredictor_excess_risk_le`,
  `Papers.arxiv_2009_09304.IsIIDSample.modifiedVawPredictor_excess_erisk_le`,
  `Papers.arxiv_2009_09304.modifiedVawPredictor_excess_extUnconstrainedMinRisk_le`,
  `Papers.arxiv_2009_09304.IsIIDSample.modifiedVawPredictor_excess_extUnconstrainedMinRisk_le`:
  leave-one-out pseudoinverse prediction identity, rank-trace bound `∑ h_j = rank(Σ̃) ≤ d`, and
  the covariate-assumption-free Forster–Warmuth `2 d m^2 / n` excess-risk guarantee.

## Source correspondence

- Section 3.1 (Equation (18), Unnumbered Forster–Warmuth Theorem, Equation (19)) and Appendix E
  (Proof of the Theorem by Forster and Warmuth): `pinvLeverage`, `erisk`, `extRisk`,
  `extUnconstrainedMinRisk`, `modifiedVawPredictor_removeNth_apply`, `sum_pinvLeverage_eq_rank`,
  `sum_pinvLeverage_le_dim`, `modifiedVawPredictor_excess_erisk_le_of_integrable`,
  `modifiedVawPredictor_excess_erisk_le_of_memLp`, `modifiedVawPredictor_excess_erisk_le`,
  `modifiedVawPredictor_excess_risk_le`, `IsIIDSample.modifiedVawPredictor_excess_erisk_le`,
  `modifiedVawPredictor_excess_extUnconstrainedMinRisk_le`,
  `IsIIDSample.modifiedVawPredictor_excess_extUnconstrainedMinRisk_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2009_09304

/-! ### 1. Forster–Warmuth Modified VAW Predictor and Distribution-Free Bound -/

/-- Moore–Penrose empirical leverage score `h_j = X_jᵀ (∑ i, X_i X_iᵀ)† X_j` of a sample. -/
def pinvLeverage {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) : ℝ :=
  ⟪X j, (unnormRegGram X 0).pinv.toEuclideanLin (X j)⟫_ℝ

/-- Definitional expansion of `pinvLeverage`. -/
theorem pinvLeverage_def {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    pinvLeverage X j = ⟪X j, (unnormRegGram X 0).pinv.toEuclideanLin (X j)⟫_ℝ := rfl

/-- On `(n + 1)` points, `pinvLeverage X j` equals `sampleLeverage (j.removeNth X) (X j)`. -/
theorem pinvLeverage_eq_sampleLeverage_removeNth {d n : ℕ}
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin (n + 1)) :
    pinvLeverage X j = sampleLeverage (j.removeNth X) (X j) := by
  have hgram : (∑ k : Fin n, outerProd (j.removeNth X k)) + outerProd (X j) =
      unnormRegGram X 0 := by
    rw [unnormRegGram_zero, Fin.sum_univ_succAbove _ j]
    simp only [Fin.removeNth, add_comm]
  rw [pinvLeverage_def, sampleLeverage_def, hgram]

/-- Every `pinvLeverage X j` lies in `[0, 1]`. -/
theorem pinvLeverage_mem_Icc {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    0 ≤ pinvLeverage X j ∧ pinvLeverage X j ≤ 1 := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [pinvLeverage_eq_sampleLeverage_removeNth]
    exact sampleLeverage_mem_Icc (j.removeNth X) (X j)

/-- Sum of `pinvLeverage X j` equals the rank of `unnormRegGram X 0`. -/
theorem sum_pinvLeverage_eq_rank {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin m, pinvLeverage X j) = ((unnormRegGram X 0).rank : ℝ) := by
  let S : Matrix (Fin d) (Fin d) ℝ := unnormRegGram X 0
  have hsum : (∑ j : Fin m, pinvLeverage X j) = (S.pinv * S).trace := by
    calc (∑ j : Fin m, pinvLeverage X j)
        = ∑ j : Fin m, (S.pinv * outerProd (X j)).trace := by
          refine Finset.sum_congr rfl fun j _ ↦ (trace_mul_outerProd S.pinv (X j)).symm
      _ = (S.pinv * ∑ j : Fin m, outerProd (X j)).trace := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
      _ = (S.pinv * S).trace := by rw [← unnormRegGram_zero]
  have hidem : (S.pinv * S) * (S.pinv * S) = S.pinv * S := by
    calc (S.pinv * S) * (S.pinv * S)
        = (S.pinv * S * S.pinv) * S := by simp only [Matrix.mul_assoc]
      _ = S.pinv * S := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hsym : (S.pinv * S).IsHermitian := Matrix.isHermitian_pinv_mul S
  have htr_rank : (S.pinv * S).trace = ((S.pinv * S).rank : ℝ) := by
    let P := S.pinv * S
    have heig_idem : ∀ i : Fin d, hsym.eigenvalues i = 0 ∨ hsym.eigenvalues i = 1 := by
      have hspec : P = Unitary.conjStarAlgAut ℝ _ hsym.eigenvectorUnitary
          (Matrix.diagonal hsym.eigenvalues) := by
        simpa [Function.comp_def] using hsym.spectral_theorem
      have hdiag_sq : Matrix.diagonal hsym.eigenvalues * Matrix.diagonal hsym.eigenvalues =
          Matrix.diagonal hsym.eigenvalues := by
        let U := hsym.eigenvectorUnitary
        have h1 : Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal hsym.eigenvalues *
            Matrix.diagonal hsym.eigenvalues) =
            Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal hsym.eigenvalues) := by
          rw [map_mul, ← hspec]; exact hidem
        exact (Unitary.conjStarAlgAut ℝ _ U).injective h1
      intro i
      have hi := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i i) hdiag_sq
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
      have hfac : hsym.eigenvalues i * (hsym.eigenvalues i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rw [hsym.trace_eq_sum_eigenvalues, hsym.rank_eq_card_non_zero_eigs]
    have hcard : (Fintype.card {i : Fin d // hsym.eigenvalues i ≠ 0} : ℝ) =
        ∑ i : Fin d, if hsym.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
      rw [Fintype.card_subtype, Finset.sum_boole]
    rw [hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases heig_idem i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hrank_eq : (S.pinv * S).rank = S.rank := by
    refine le_antisymm (Matrix.rank_mul_le_right S.pinv S) ?_
    calc S.rank = (S * (S.pinv * S)).rank := by
          rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
      _ ≤ (S.pinv * S).rank := Matrix.rank_mul_le_right S (S.pinv * S)
  rw [hsum, htr_rank, hrank_eq]

/-- Rank bound `∑ j, pinvLeverage X j ≤ d` (without any boundedness on `X`). -/
theorem sum_pinvLeverage_le_dim {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin m, pinvLeverage X j) ≤ d := by
  rw [sum_pinvLeverage_eq_rank]
  simpa only [Fintype.card_fin] using
    (Nat.cast_le (α := ℝ)).mpr (unnormRegGram X 0).rank_le_card_height

/-- **Leave-one-out Forster–Warmuth prediction identity**:
`modifiedVawPredictor (j.removeNth X) (j.removeNth Y) (X j) =
  (1 - h_j) * (⟪ω̂_∞, X j⟫_ℝ - h_j * Y j)`. -/
theorem modifiedVawPredictor_removeNth_apply {d n : ℕ}
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (Y : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    modifiedVawPredictor (j.removeNth X) (j.removeNth Y) (X j) =
      (1 - pinvLeverage X j) * (⟪minNormSampleERM X Y, X j⟫_ℝ - pinvLeverage X j * Y j) := by
  have hgram : (∑ k : Fin n, outerProd (j.removeNth X k)) + outerProd (X j) =
      unnormRegGram X 0 := by
    rw [unnormRegGram_zero, Fin.sum_univ_succAbove _ j]
    simp only [Fin.removeNth, add_comm]
  have hvaw0 : vawWeight (j.removeNth X) (j.removeNth Y) 0 (X j) =
      (unnormRegGram X 0).pinv.toEuclideanLin
        ((∑ i : Fin (n + 1), Y i • X i) - Y j • X j) := by
    rw [vawWeight_def, zero_smul, zero_add, hgram]
    congr 1
    rw [sum_smul_eq_removeNth_add X Y j, add_sub_cancel_right]
  rw [modifiedVawPredictor_def, ← pinvLeverage_eq_sampleLeverage_removeNth, vawPredictor_def, hvaw0,
    map_sub, map_smul, inner_sub_left, real_inner_smul_left]
  have h1 : ⟪(unnormRegGram X 0).pinv.toEuclideanLin (∑ i : Fin (n + 1), Y i • X i), X j⟫_ℝ =
      ⟪minNormSampleERM X Y, X j⟫_ℝ := rfl
  have h2 : ⟪(unnormRegGram X 0).pinv.toEuclideanLin (X j), X j⟫_ℝ = pinvLeverage X j := by
    rw [real_inner_comm, pinvLeverage_def]
  rw [h1, h2, mul_comm (Y j)]

/-- **Pointwise Forster–Warmuth quadratic trade-off inequality**: for `h ∈ [0, 1]` and any
`a, y : ℝ`, `((1 - h) * (a - h * y) - y) ^ 2 - (a - y) ^ 2 ≤ 2 * h * y ^ 2`. -/
theorem forsterWarmuth_pointwise_le {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (a y : ℝ) :
    ((1 - h) * (a - h * y) - y) ^ 2 - (a - y) ^ 2 ≤ 2 * h * y ^ 2 := by
  have hexact : (2 * h - h ^ 2) * y ^ 2 - (((1 - h) * (a - h * y) - y) ^ 2 - (a - y) ^ 2) =
      (2 * h - h ^ 2) * (a - h * y) ^ 2 := by ring
  have h2h : 0 ≤ 2 * h - h ^ 2 := by nlinarith
  have hnn : 0 ≤ (2 * h - h ^ 2) * (a - h * y) ^ 2 := mul_nonneg h2h (sq_nonneg _)
  nlinarith [sq_nonneg h, sq_nonneg y]

/-- Deterministic sample-of-size-`(n + 1)` leave-one-out excess-loss bound for the Forster–Warmuth
modified VAW predictor: for **any** `X`, `Y`, and **any** comparator `ω : EuclideanSpace ℝ (Fin d)`,
`∑ j, (f̂^{(-j)}(X_j) - Y_j)^2 - ∑ j, (⟪ω, X_j⟫ - Y_j)^2 ≤ 2 * ∑ j, h_j * Y_j^2`. -/
theorem modifiedVawPredictor_loo_sum_sub_le {d n : ℕ}
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (Y : Fin (n + 1) → ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin (n + 1),
        (modifiedVawPredictor (j.removeNth X) (j.removeNth Y) (X j) - Y j) ^ 2) -
        (∑ j : Fin (n + 1), (⟪ω, X j⟫_ℝ - Y j) ^ 2) ≤
      2 * ∑ j : Fin (n + 1), pinvLeverage X j * Y j ^ 2 := by
  have hmin : (∑ j : Fin (n + 1), (⟪minNormSampleERM X Y, X j⟫_ℝ - Y j) ^ 2) ≤
      ∑ j : Fin (n + 1), (⟪ω, X j⟫_ℝ - Y j) ^ 2 := by
    have h1 := (minNormSampleERM_min_norm X Y).1 ω
    simp only [empiricalSumSqLoss_def] at h1
    have hsq : ∀ v : EuclideanSpace ℝ (Fin d),
        (∑ j : Fin (n + 1), (⟪v, X j⟫_ℝ - Y j) ^ 2) =
          ∑ j : Fin (n + 1), (Y j - ⟪v, X j⟫_ℝ) ^ 2 := fun v ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
    simpa [hsq] using h1
  have hsum : (∑ j : Fin (n + 1),
      ((modifiedVawPredictor (j.removeNth X) (j.removeNth Y) (X j) - Y j) ^ 2 -
        (⟪minNormSampleERM X Y, X j⟫_ℝ - Y j) ^ 2)) ≤
      2 * ∑ j : Fin (n + 1), pinvLeverage X j * Y j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [modifiedVawPredictor_removeNth_apply]
    have hj := pinvLeverage_mem_Icc X j
    have hpt := forsterWarmuth_pointwise_le hj.1 hj.2 ⟪minNormSampleERM X Y, X j⟫_ℝ (Y j)
    linarith
  rw [Finset.sum_sub_distrib] at hsum
  linarith

private lemma isMoorePenroseInverse_conjStarAlgAut {d : ℕ}
    (U : unitaryGroup (Fin d) ℝ) {D G : Matrix (Fin d) (Fin d) ℝ}
    (hDG : Matrix.IsMoorePenroseInverse D G) :
    Matrix.IsMoorePenroseInverse (Unitary.conjStarAlgAut ℝ _ U D)
      (Unitary.conjStarAlgAut ℝ _ U G) := by
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
  have hmem : ∀ X : Matrix (Fin d) (Fin d) ℝ,
      φ (Xᴴ) = (φ X)ᴴ := fun X ↦ by
    change φ (star X) = star (φ X)
    exact map_star φ X
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, hDG.1]
  · rw [← map_mul, ← map_mul, hDG.2.1]
  · rw [← map_mul]; change (φ (D * G)).IsHermitian
    rw [Matrix.IsHermitian, ← hmem, hDG.2.2.1.eq]
  · rw [← map_mul]; change (φ (G * D)).IsHermitian
    rw [Matrix.IsHermitian, ← hmem, hDG.2.2.2.eq]

private lemma isMoorePenroseInverse_diagonal {d : ℕ} (v : Fin d → ℝ) :
    Matrix.IsMoorePenroseInverse (Matrix.diagonal v) (Matrix.diagonal fun i ↦ (v i)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; by_cases hv : v i = 0 <;> simp [hv]
    · simp
  · ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; by_cases hv : v i = 0 <;> simp [hv]
    · simp
  · rw [Matrix.diagonal_mul_diagonal, Matrix.isHermitian_iff_isSymm]
    ext i j; simp only [Matrix.transpose_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all
  · rw [Matrix.diagonal_mul_diagonal, Matrix.isHermitian_iff_isSymm]
    ext i j; simp only [Matrix.transpose_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all

private lemma tendsto_tikhonov_hermitian_pinv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsHermitian) :
    Tendsto (fun k : ℕ ↦ (A * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * A)
      atTop (nhds A.pinv) := by
  let U := hA.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
  let v := hA.eigenvalues
  have hspec : A = φ (Matrix.diagonal v) := by
    simpa [φ, U, v, Function.comp_def] using hA.spectral_theorem
  have hpinv_eq : A.pinv = φ (Matrix.diagonal fun i ↦ (v i)⁻¹) := by
    rw [hspec]
    exact (isMoorePenroseInverse_conjStarAlgAut U (isMoorePenroseInverse_diagonal v)).eq_pinv.symm
  have happrox : ∀ k : ℕ,
      (A * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * A =
        φ (Matrix.diagonal fun i ↦ v i / (v i ^ 2 + ((k : ℝ) + 1)⁻¹)) := by
    intro k
    let ε : ℝ := ((k : ℝ) + 1)⁻¹
    let D_k : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i ↦ v i ^ 2 + ε
    let D_k_inv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i ↦ (v i ^ 2 + ε)⁻¹
    have hD_inv : D_k * D_k_inv = 1 := by
      ext i j; simp only [D_k, D_k_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply]
      split_ifs with hij
      · subst hij; exact mul_inv_cancel₀ (by positivity)
      · rfl
    have hAA_eq : A * A + ε • (1 : Matrix (Fin d) (Fin d) ℝ) = φ D_k := by
      have hsmul : ε • (1 : Matrix (Fin d) (Fin d) ℝ) = φ (Matrix.diagonal fun _ ↦ ε) := by
        rw [show (Matrix.diagonal fun _ : Fin d ↦ ε) = ε • (1 : Matrix (Fin d) (Fin d) ℝ) by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply], map_smul, map_one]
      rw [hspec, ← map_mul, hsmul, ← map_add]
      congr 1; ext i j
      simp only [D_k, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with hij <;> simp [sq]
    have hinv_eq : (A * A + ε • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = φ D_k_inv := by
      rw [hAA_eq]; refine Matrix.inv_eq_right_inv ?_; rw [← map_mul, hD_inv, map_one]
    rw [hinv_eq, hspec, ← map_mul]
    congr 1; ext i j
    simp only [D_k_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; simp [ε, div_eq_inv_mul]
    · rfl
  simp_rw [happrox]
  rw [hpinv_eq]
  have hcont_φ : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ φ M) :=
    ((continuous_const.mul continuous_id).mul continuous_const :
      Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦
        (U : Matrix (Fin d) (Fin d) ℝ) * M * star (U : Matrix (Fin d) (Fin d) ℝ))
  have hcont_diag : Continuous (Matrix.diagonal : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_matrix fun i j ↦ by
      simp only [Matrix.diagonal_apply]; split_ifs with hij
      · exact continuous_apply i
      · exact continuous_const
  refine (hcont_φ.comp hcont_diag).continuousAt.tendsto.comp ?_
  rw [tendsto_pi_nhds]; intro i
  by_cases hv : v i = 0
  · simp [hv]
  · have hε_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hden_lim : Tendsto (fun k : ℕ ↦ v i ^ 2 + ((k : ℝ) + 1)⁻¹) atTop (nhds (v i ^ 2)) := by
      simpa using tendsto_const_nhds.add hε_tend
    have hlim : Tendsto (fun k : ℕ ↦ v i / (v i ^ 2 + ((k : ℝ) + 1)⁻¹)) atTop
        (nhds (v i / v i ^ 2)) := tendsto_const_nhds.div hden_lim (pow_ne_zero 2 hv)
    exact (by field_simp : v i / v i ^ 2 = (v i)⁻¹) ▸ hlim

private lemma measurable_tikhonov_step {α : Type*} [MeasurableSpace α] {d : ℕ}
    {A : α → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) (k : ℕ) :
    Measurable (fun a ↦
      (A a * A a + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * A a) := by
  have hmul : Measurable (fun a ↦ A a * A a) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦ (hA.eval_matrix).mul (hA.eval_matrix)
  have hinv : Measurable (fun a ↦
      (A a * A a + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) :=
    measurable_inv_matrix_local.comp (hmul.add_const _)
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun l _ ↦ (hinv.eval_matrix).mul (hA.eval_matrix)

/-- Borel measurability of Moore–Penrose pseudoinverse on any measurable family of real Hermitian
matrices via Tikhonov regularization. -/
theorem measurable_pinv_of_isHermitian {α : Type*} [MeasurableSpace α] {d : ℕ}
    {A : α → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) (hH : ∀ a, (A a).IsHermitian) :
    Measurable (fun a ↦ (A a).pinv) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hstep : ∀ k : ℕ, Measurable (fun a ↦
      ((A a * A a + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * A a) i j) :=
    fun k ↦ (measurable_tikhonov_step hA k).eval_matrix
  refine measurable_of_tendsto_metrizable' atTop hstep (tendsto_pi_nhds.mpr fun a ↦ ?_)
  exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (tendsto_tikhonov_hermitian_pinv (A a)
    (hH a))) i)) j

private lemma measurable_modifiedVawPredictor {d n : ℕ} :
    Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      modifiedVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) p.1.1) := by
  let S : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) →
      Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ (∑ k : Fin n, outerProd (p.2 k).1) + outerProd p.1.1
  have hS_meas : Measurable S := by
    refine Measurable.of_eval_matrix _ fun a b ↦ ?_
    have hfun : (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        S p a b) =
        fun p ↦ (∑ k : Fin n, (p.2 k).1.ofLp a * (p.2 k).1.ofLp b) +
          p.1.1.ofLp a * p.1.1.ofLp b := by
      ext p; simp [S, Matrix.add_apply, Matrix.sum_apply, outerProd_apply]
    rw [hfun]
    have hx0 : Measurable (fun p :
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.1.ofLp) :=
      (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (measurable_fst.comp measurable_fst)
    have hxk : ∀ k : Fin n, Measurable (fun p :
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.2 k).1.ofLp) := fun k ↦
      (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp
        (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd))
    refine (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply a).comp (hxk k)).mul ((measurable_pi_apply b).comp (hxk k))).add
      (((measurable_pi_apply a).comp hx0).mul ((measurable_pi_apply b).comp hx0))
  have hS_herm : ∀ p, (S p).IsHermitian := fun p ↦ by
    rw [Matrix.isHermitian_iff_isSymm]; ext a b
    simp [S, Matrix.add_apply, Matrix.sum_apply, outerProd_apply, mul_comm]
  have hPinv_meas : Measurable (fun p ↦ (S p).pinv) :=
    measurable_pinv_of_isHermitian hS_meas hS_herm
  have hx_meas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hrhs_meas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∑ k : Fin n, (p.2 k).2 • (p.2 k).1) := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hy : Measurable (fun p :
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ (p.2 k).2) :=
      measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)
    have hx : Measurable (fun p :
        (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ (p.2 k).1) :=
      measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
    exact hy.smul hx
  have hlev_meas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      sampleLeverage (fun k ↦ (p.2 k).1) p.1.1) :=
    continuous_inner.measurable.comp
      (hx_meas.prodMk (measurable_toEuclideanLin_apply hPinv_meas hx_meas))
  have hvaw_meas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      vawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 0 p.1.1) := by
    have heq : (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        vawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 0 p.1.1) =
        fun p ↦ ⟪(S p).pinv.toEuclideanLin (∑ k : Fin n, (p.2 k).2 • (p.2 k).1), p.1.1⟫_ℝ := by
      ext p; simp [vawPredictor_def, vawWeight_def, S]
    rw [heq]
    exact continuous_inner.measurable.comp
      ((measurable_toEuclideanLin_apply hPinv_meas hrhs_meas).prodMk hx_meas)
  have hfun_eq : (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      modifiedVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) p.1.1) =
      fun p ↦ (1 - sampleLeverage (fun k ↦ (p.2 k).1) p.1.1) *
        vawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 0 p.1.1 := by
    ext p; rfl
  rw [hfun_eq]
  exact (measurable_const.sub hlev_meas).mul hvaw_meas

private lemma abs_modifiedVawPredictor_le {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |modifiedVawPredictor X Y x| ≤ Real.sqrt (∑ k : Fin n, Y k ^ 2) := by
  let X' : Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x
  let Y' : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) Y 0
  have hgram : (∑ k : Fin n, outerProd (X k)) + outerProd x = unnormRegGram X' 0 := by
    rw [unnormRegGram_zero, Fin.sum_univ_castSucc]; simp [X']
  have hvaw_eq : vawPredictor X Y 0 x = ⟪minNormSampleERM X' Y', x⟫_ℝ := by
    rw [vawPredictor_def, vawWeight_def, minNormSampleERM_def, zero_smul, zero_add, hgram]
    congr 2; rw [Fin.sum_univ_castSucc]; simp [X', Y']
  have hmin := (minNormSampleERM_min_norm X' Y').1 0
  simp only [empiricalSumSqLoss_def] at hmin
  have hloss_0 : (∑ i : Fin (n + 1), (Y' i - ⟪(0 : EuclideanSpace ℝ (Fin d)), X' i⟫_ℝ) ^ 2) =
      ∑ k : Fin n, Y k ^ 2 := by
    rw [Fin.sum_univ_castSucc]; simp [Y']
  rw [hloss_0] at hmin
  have hlast : (⟪minNormSampleERM X' Y', x⟫_ℝ) ^ 2 ≤ ∑ k : Fin n, Y k ^ 2 := by
    have hmem : (Y' (Fin.last n) - ⟪minNormSampleERM X' Y', X' (Fin.last n)⟫_ℝ) ^ 2 ≤
        ∑ i : Fin (n + 1), (Y' i - ⟪minNormSampleERM X' Y', X' i⟫_ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin (n + 1) ↦
        (Y' i - ⟪minNormSampleERM X' Y', X' i⟫_ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (Fin.last n))
    have heval : (Y' (Fin.last n) - ⟪minNormSampleERM X' Y', X' (Fin.last n)⟫_ℝ) ^ 2 =
        (⟪minNormSampleERM X' Y', x⟫_ℝ) ^ 2 := by
      simp [X', Y']
    linarith
  have hlev := sampleLeverage_mem_Icc X x
  have h1m : |1 - sampleLeverage X x| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hvaw_abs : |vawPredictor X Y 0 x| ≤ Real.sqrt (∑ k : Fin n, Y k ^ 2) := by
    rw [hvaw_eq, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hlast
  rw [modifiedVawPredictor_def, abs_mul]
  calc |1 - sampleLeverage X x| * |vawPredictor X Y 0 x|
      ≤ 1 * Real.sqrt (∑ k : Fin n, Y k ^ 2) :=
        mul_le_mul h1m hvaw_abs (abs_nonneg _) zero_le_one
    _ = Real.sqrt (∑ k : Fin n, Y k ^ 2) := one_mul _

private lemma integrable_prod_modifiedVaw_sq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hY : HasSquareIntegrableResponse P) :
    Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (p.1.2 - modifiedVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) p.1.1) ^ 2)
      (P.prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hmeas_y : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  have hmeas : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      (p.1.2 - modifiedVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) p.1.1) ^ 2) :=
    (continuous_pow 2).measurable.comp (hmeas_y.sub measurable_modifiedVawPredictor)
  have hint_y1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * z.2 ^ 2) P :=
    hY.integrable_sq.const_mul 2
  have hint_ysum : Integrable (fun u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      2 * ∑ k : Fin n, (u k).2 ^ 2) μn :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) k).integrable_comp_of_integrable
        hY.integrable_sq).const_mul 2
  have hint_dom : Integrable
      (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        2 * p.1.2 ^ 2 + 2 * ∑ k : Fin n, (p.2 k).2 ^ 2)
      (P.prod μn) :=
    (hint_y1.comp_fst μn).add (hint_ysum.comp_snd P)
  refine hint_dom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hpred := abs_modifiedVawPredictor_le (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) p.1.1
  have hsq_le : (modifiedVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) p.1.1) ^ 2 ≤
      ∑ k : Fin n, (p.2 k).2 ^ 2 := by
    have h1 := sq_le_sq.mpr (hpred.trans (le_abs_self _))
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  nlinarith [sq_nonneg (p.1.2 +
    modifiedVawPredictor (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) p.1.1)]

/-- Convenient scalar risk wrapper matching the paper's notation `R(f̂(X)) = predictorRisk P f`. -/
def erisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := predictorRisk P f

/-- Definitional expansion of `erisk`. -/
theorem erisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : erisk P f = predictorRisk P f := rfl

/-- Integrability of `s ↦ erisk P (modifiedVawPredictor ...)` on `P^n` under
`HasSquareIntegrableResponse P` (requiring **zero** boundedness on covariates `X`). -/
theorem integrable_erisk_modifiedVawPredictor {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hY : HasSquareIntegrableResponse P) :
    Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      erisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2)))
      (Measure.pi fun _ : Fin n ↦ P) := by
  let G : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ modifiedVawPredictor (fun k ↦ (u k).1) (fun k ↦ (u k).2) x
  exact (integral_loo_sq_eq_integral_predictorRisk G (integrable_prod_modifiedVaw_sq hY)).1

/-- Extended `[0, ∞]`-valued population squared-loss risk
`∫⁻ z, ENNReal.ofReal ((z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) ∂P` of a linear predictor `ω`, equal to `⊤`
whenever `(z.2 - ⟪ω, z.1⟫_ℝ) ^ 2` is not `P`-integrable (avoiding Bochner totalization to `0`
under heavy-tailed or unbounded covariates). -/
def extRisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) ∂P

/-- Definitional expansion of `extRisk`. -/
theorem extRisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ω : EuclideanSpace ℝ (Fin d)) :
    extRisk P ω = ∫⁻ z, ENNReal.ofReal ((z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) ∂P := rfl

/-- When `(z.2 - ⟪ω, z.1⟫_ℝ) ^ 2` is `P`-integrable, `extRisk P ω` agrees with
`ENNReal.ofReal (risk P ω)`. -/
theorem extRisk_eq_ofReal_risk {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {ω : EuclideanSpace ℝ (Fin d)}
    (hω : Integrable (fun z ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) P) :
    extRisk P ω = ENNReal.ofReal (risk P ω) := by
  rw [extRisk_def, risk_def,
    ofReal_integral_eq_lintegral_ofReal hω (Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- When `(z.2 - ⟪ω, z.1⟫_ℝ) ^ 2` is not `P`-integrable, `extRisk P ω = ⊤`. -/
theorem extRisk_eq_top_of_not_integrable {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ¬ Integrable (fun z ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) P) :
    extRisk P ω = ⊤ := by
  by_contra hne
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) :=
    by fun_prop
  have hfin : HasFiniteIntegral (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) P := by
    rw [hasFiniteIntegral_def]
    have heq : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖(z.2 - ⟪ω, z.1⟫_ℝ) ^ 2‖ₑ) =
        fun z ↦ ENNReal.ofReal ((z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) := by
      ext z
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [lintegral_congr_ae (Eventually.of_forall (congrFun heq)), ← extRisk_def]
    exact lt_top_iff_ne_top.mpr hne
  exact hω ⟨hcont.measurable.aestronglyMeasurable, hfin⟩

/-- Extended unconstrained minimum linear risk `(⨅ ω, extRisk P ω).toReal`, well-defined without
any moment or integrability assumptions on the covariate marginal `Prod.fst`. -/
def extUnconstrainedMinRisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  (⨅ ω : EuclideanSpace ℝ (Fin d), extRisk P ω).toReal

/-- Definitional expansion of `extUnconstrainedMinRisk`. -/
theorem extUnconstrainedMinRisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    extUnconstrainedMinRisk P = (⨅ ω : EuclideanSpace ℝ (Fin d), extRisk P ω).toReal := rfl

/-- Nonnegativity of `extUnconstrainedMinRisk`. -/
theorem extUnconstrainedMinRisk_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    0 ≤ extUnconstrainedMinRisk P :=
  ENNReal.toReal_nonneg

/-- Under `HasSquareIntegrableResponse P`, `⨅ ω, extRisk P ω ≠ ⊤` via the zero comparator
`ω = 0` (requiring no covariate assumptions). -/
theorem iInf_extRisk_ne_top {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hY : HasSquareIntegrableResponse P) :
    (⨅ ω : EuclideanSpace ℝ (Fin d), extRisk P ω) ≠ ⊤ := by
  have hint0 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (z.2 - ⟪(0 : EuclideanSpace ℝ (Fin d)), z.1⟫_ℝ) ^ 2) P := by
    simpa only [inner_zero_left, sub_zero] using hY.integrable_sq
  have hle : (⨅ ω : EuclideanSpace ℝ (Fin d), extRisk P ω) ≤ extRisk P 0 := iInf_le _ 0
  rw [extRisk_eq_ofReal_risk hint0] at hle
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- Whenever `MemLp Prod.fst 2 P` and `HasSquareIntegrableResponse P`, every linear predictor has
integrable squared loss and `extUnconstrainedMinRisk P` coincides with `unconstrainedMinRisk P`. -/
theorem extUnconstrainedMinRisk_eq_unconstrainedMinRisk {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) :
    extUnconstrainedMinRisk P = unconstrainedMinRisk P := by
  refine le_antisymm ?_ ?_
  · rw [unconstrainedMinRisk_def]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨ω, rfl⟩
    have hω : Integrable (fun z ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) P :=
      integrable_sq_sub_inner_of_memLp hX hY ω
    have hle : (⨅ ω' : EuclideanSpace ℝ (Fin d), extRisk P ω') ≤ ENNReal.ofReal (risk P ω) :=
      (iInf_le _ ω).trans_eq (extRisk_eq_ofReal_risk hω)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (risk_nonneg P ω))
  · have hmin_nn : 0 ≤ unconstrainedMinRisk P := by
      rw [unconstrainedMinRisk_def]
      exact Real.sInf_nonneg (by rintro _ ⟨ω, rfl⟩; exact risk_nonneg P ω)
    have hbdd : BddBelow (Set.range (risk P)) :=
      ⟨0, by rintro _ ⟨ω, rfl⟩; exact risk_nonneg P ω⟩
    have hle_iInf : ENNReal.ofReal (unconstrainedMinRisk P) ≤
        ⨅ ω : EuclideanSpace ℝ (Fin d), extRisk P ω := by
      refine le_iInf fun ω ↦ ?_
      rw [extRisk_eq_ofReal_risk (integrable_sq_sub_inner_of_memLp hX hY ω)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [unconstrainedMinRisk_def]
      exact csInf_le hbdd ⟨ω, rfl⟩
    have hmono := ENNReal.toReal_mono (iInf_extRisk_ne_top hY) hle_iInf
    rwa [ENNReal.toReal_ofReal hmin_nn] at hmono

/-- **Covariate-Assumption-Free Forster–Warmuth Excess-Risk Theorem (integrable comparator `ω`)**:
for **any** probability measure `P` with `IsResponseBounded P m`, **any** `0 < n`, and **any**
comparator `ω : EuclideanSpace ℝ (Fin d)` whose squared loss `(z.2 - ⟪ω, z.1⟫_ℝ) ^ 2` is
`P`-integrable (with **zero** moment or boundedness assumptions on `Prod.fst`),
`𝔼[R(f̂_FW)] - R(ω) ≤ 2 * d * m ^ 2 / (n + 1)`. -/
theorem modifiedVawPredictor_excess_erisk_le_of_integrable {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {m : ℝ} (hm : IsResponseBounded P m) {ω : EuclideanSpace ℝ (Fin d)}
    (hω : Integrable (fun z ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) P) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        erisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
        ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ω ≤
      2 * (d : ℝ) * m ^ 2 / ((n : ℝ) + 1) := by
  have hY : HasSquareIntegrableResponse P := hm.hasSquareIntegrableResponse
  let μn1 := Measure.pi fun _ : Fin (n + 1) ↦ P
  let G : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ modifiedVawPredictor (fun k ↦ (u k).1) (fun k ↦ (u k).2) x
  have hloo := (integral_loo_sq_eq_integral_predictorRisk G
    (integrable_prod_modifiedVaw_sq hY)).2
  have hint_star : ∀ i : Fin (n + 1), Integrable
      (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2) μn1 := by
    intro i
    have heq : (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2) =
        fun s ↦ ((s i).2 - ⟪ω, (s i).1⟫_ℝ) ^ 2 := by ext s; ring
    rw [heq]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin (n + 1) ↦ P) i).integrable_comp_of_integrable hω
  have hint_star_eq : ∀ i : Fin (n + 1),
      (∫ s, (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2 ∂μn1) = risk P ω := by
    intro i
    have heq : (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2) =
        fun s ↦ ((s i).2 - ⟪ω, (s i).1⟫_ℝ) ^ 2 := by ext s; ring
    rw [heq]
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) :=
      by fun_prop
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i
    have him : (∫ z : EuclideanSpace ℝ (Fin d) × ℝ, (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2
        ∂Measure.map (Function.eval i) μn1) =
        ∫ s, ((s i).2 - ⟪ω, (s i).1⟫_ℝ) ^ 2 ∂μn1 :=
      MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        hcont.measurable.aestronglyMeasurable
    rw [hmp.map_eq] at him
    simpa [risk_def] using him.symm
  have hint_loo_rev : ∀ i : Fin (n + 1), Integrable
      (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (G (i.removeNth s) (s i).1 - (s i).2) ^ 2) μn1 := by
    intro i
    have heq : (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (G (i.removeNth s) (s i).1 - (s i).2) ^ 2) =
        fun s ↦ ((s i).2 - G (i.removeNth s) (s i).1) ^ 2 := by ext s; ring
    rw [heq]; exact (hloo i).1
  have hlhs_eq : (∫ u : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      erisk P (modifiedVawPredictor (fun k ↦ (u k).1) (fun k ↦ (u k).2))
      ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ω =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∫ s, ∑ i : Fin (n + 1),
        ((G (i.removeNth s) (s i).1 - (s i).2) ^ 2 - (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2) ∂μn1 := by
    have hint_diff : ∀ i : Fin (n + 1), Integrable
        (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
          (G (i.removeNth s) (s i).1 - (s i).2) ^ 2 - (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2) μn1 :=
      fun i ↦ (hint_loo_rev i).sub (hint_star i)
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_diff i]
    have heach : ∀ i : Fin (n + 1),
        (∫ s, ((G (i.removeNth s) (s i).1 - (s i).2) ^ 2 - (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2)
          ∂μn1) =
        (∫ u, erisk P (modifiedVawPredictor (fun k ↦ (u k).1) (fun k ↦ (u k).2))
          ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ω := by
      intro i
      rw [integral_sub (hint_loo_rev i) (hint_star i), hint_star_eq i]
      have heq_l : (∫ s, (G (i.removeNth s) (s i).1 - (s i).2) ^ 2 ∂μn1) =
          ∫ s, ((s i).2 - G (i.removeNth s) (s i).1) ^ 2 ∂μn1 :=
        integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
      rw [heq_l, (hloo i).2]; rfl
    have hsum_const : (∑ i : Fin (n + 1),
        ∫ s, ((G (i.removeNth s) (s i).1 - (s i).2) ^ 2 - (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2)
          ∂μn1) =
        ((n + 1 : ℕ) : ℝ) * ((∫ u, erisk P (modifiedVawPredictor (fun k ↦ (u k).1)
            (fun k ↦ (u k).2)) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ω) := by
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_const, ← mul_assoc, inv_mul_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), one_mul]
  have hint_lhs : Integrable (fun s : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∑ i : Fin (n + 1),
        ((G (i.removeNth s) (s i).1 - (s i).2) ^ 2 - (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2)) μn1 :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hint_loo_rev i).sub (hint_star i)
  have hae_bound : ∀ᵐ s ∂μn1,
      (∑ i : Fin (n + 1),
        ((G (i.removeNth s) (s i).1 - (s i).2) ^ 2 - (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2)) ≤
      2 * (d : ℝ) * m ^ 2 := by
    have hall : ∀ i : Fin (n + 1), ∀ᵐ s ∂μn1, |(s i).2| ≤ m := fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i).quasiMeasurePreserving.ae
        hm.2
    rw [← eventually_all] at hall
    filter_upwards [hall] with s hs
    have hdet := modifiedVawPredictor_loo_sum_sub_le (fun k ↦ (s k).1) (fun k ↦ (s k).2) ω
    have hsum_lev : 2 * ∑ j : Fin (n + 1), pinvLeverage (fun k ↦ (s k).1) j * (s j).2 ^ 2 ≤
        2 * (d : ℝ) * m ^ 2 := by
      have hsq_le : ∀ j : Fin (n + 1), (s j).2 ^ 2 ≤ m ^ 2 := fun j ↦
        sq_le_sq.mpr ((hs j).trans (le_abs_self m))
      have hsum1 : ∑ j : Fin (n + 1), pinvLeverage (fun k ↦ (s k).1) j * (s j).2 ^ 2 ≤
          ∑ j : Fin (n + 1), pinvLeverage (fun k ↦ (s k).1) j * m ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hsq_le j) (pinvLeverage_mem_Icc _ j).1
      rw [← Finset.sum_mul] at hsum1
      have hsum2 : (∑ j : Fin (n + 1), pinvLeverage (fun k ↦ (s k).1) j) * m ^ 2 ≤
          (d : ℝ) * m ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_pinvLeverage_le_dim (fun k ↦ (s k).1)) (sq_nonneg m)
      linarith
    have hG_eq : (∑ i : Fin (n + 1),
        ((G (i.removeNth s) (s i).1 - (s i).2) ^ 2 - (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2)) =
        (∑ i : Fin (n + 1),
          (modifiedVawPredictor (i.removeNth fun k ↦ (s k).1)
            (i.removeNth fun k ↦ (s k).2) (s i).1 - (s i).2) ^ 2) -
          (∑ i : Fin (n + 1), (⟪ω, (s i).1⟫_ℝ - (s i).2) ^ 2) := by
      rw [Finset.sum_sub_distrib]; rfl
    linarith
  have hint_le := integral_mono_ae hint_lhs (integrable_const _) hae_bound
  rw [integral_const, probReal_univ, one_smul] at hint_le
  rw [hlhs_eq]
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Nat.cast_nonneg (n + 1)))
  have hrhs : ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * (d : ℝ) * m ^ 2) =
      2 * (d : ℝ) * m ^ 2 / ((n : ℝ) + 1) := by rw [Nat.cast_add_one]; ring
  exact hmul.trans_eq hrhs

/-- **Distribution-Free Forster–Warmuth Excess-Risk Theorem (comparator `ω` form)**:
for **any** probability measure `P` with `MemLp Prod.fst 2 P` and `IsResponseBounded P m`, **any**
`0 < n`, and **any** `ω : EuclideanSpace ℝ (Fin d)`, the modified VAW predictor satisfies
`𝔼[R(f̂_FW)] - R(ω) ≤ 2 * d * m ^ 2 / (n + 1)` (with no covariate boundedness needed). -/
theorem modifiedVawPredictor_excess_erisk_le_of_memLp {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {m : ℝ} (hX : MemLp Prod.fst 2 P) (hm : IsResponseBounded P m)
    (ω : EuclideanSpace ℝ (Fin d)) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        erisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
        ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ω ≤
      2 * (d : ℝ) * m ^ 2 / ((n : ℝ) + 1) :=
  modifiedVawPredictor_excess_erisk_le_of_integrable hn hm
    (integrable_sq_sub_inner_of_memLp hX hm.hasSquareIntegrableResponse ω)

/-- **Distribution-Free Forster–Warmuth Excess-Risk Theorem (`unconstrainedMinRisk` form)**:
for **any** probability measure `P` with `MemLp Prod.fst 2 P` and `IsResponseBounded P m`, and
**any** `0 < n`, `𝔼[R(f̂_FW)] - inf_{ω ∈ ℝ^d} R(ω) ≤ 2 * d * m ^ 2 / n`. -/
theorem modifiedVawPredictor_excess_erisk_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {m : ℝ} (hX : MemLp Prod.fst 2 P) (hm : IsResponseBounded P m) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        erisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
        ∂(Measure.pi fun _ : Fin n ↦ P)) - unconstrainedMinRisk P ≤
      2 * (d : ℝ) * m ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle_succ : 2 * (d : ℝ) * m ^ 2 / ((n : ℝ) + 1) ≤ 2 * (d : ℝ) * m ^ 2 / (n : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)
  have hsub : (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      erisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
      ∂(Measure.pi fun _ : Fin n ↦ P)) - (2 * (d : ℝ) * m ^ 2 / (n : ℝ)) ≤
      unconstrainedMinRisk P := by
    rw [unconstrainedMinRisk_def]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨ω, rfl⟩
    have hω := (modifiedVawPredictor_excess_erisk_le_of_memLp hn hX hm ω).trans hle_succ
    linarith
  linarith

/-- Distribution-free Forster–Warmuth excess-risk theorem against `unconstrainedMinRisk` written
directly with `predictorRisk`. -/
theorem modifiedVawPredictor_excess_risk_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {m : ℝ} (hX : MemLp Prod.fst 2 P) (hm : IsResponseBounded P m) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        predictorRisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
        ∂(Measure.pi fun _ : Fin n ↦ P)) - unconstrainedMinRisk P ≤
      2 * (d : ℝ) * m ^ 2 / (n : ℝ) :=
  modifiedVawPredictor_excess_erisk_le hn hX hm

/-- Abstract-probability-space version of the Forster–Warmuth distribution-free `2 d m^2 / n`
excess-risk guarantee for any i.i.d. sample `IsIIDSample μ P X Y` of size `n > 0`. -/
theorem IsIIDSample.modifiedVawPredictor_excess_erisk_le {Ω : Type*} [MeasurableSpace Ω]
    {d n : ℕ} {μ : Measure Ω}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    (hiid : IsIIDSample μ P X Y) (hn : 0 < n) {m : ℝ} (hX : MemLp Prod.fst 2 P)
    (hm : IsResponseBounded P m) :
    (∫ ω₀, erisk P (modifiedVawPredictor (fun k ↦ X k ω₀) (fun k ↦ Y k ω₀)) ∂μ) -
        unconstrainedMinRisk P ≤
      2 * (d : ℝ) * m ^ 2 / (n : ℝ) := by
  have hlaw := hiid.hasLaw_bundleSample
  have hint := integrable_erisk_modifiedVawPredictor (n := n) hm.hasSquareIntegrableResponse
  have heq : (∫ ω₀, erisk P (modifiedVawPredictor (fun k ↦ X k ω₀) (fun k ↦ Y k ω₀)) ∂μ) =
      ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        erisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
    simpa [bundleSample_def] using hlaw.integral_comp hint.aestronglyMeasurable
  rw [heq]
  exact Papers.arxiv_2009_09304.modifiedVawPredictor_excess_erisk_le hn hX hm

/-- **Completely Covariate-Assumption-Free Forster–Warmuth Excess-Risk Theorem**:
for **any** probability measure `P` satisfying `IsResponseBounded P m` (with **no** assumptions on
the distribution, moments, or integrability of the covariates `Prod.fst`), **any** dimension `d`,
and **any** sample size `0 < n`,
`𝔼[R(f̂_FW)] - extUnconstrainedMinRisk P ≤ 2 * d * m ^ 2 / n`. -/
theorem modifiedVawPredictor_excess_extUnconstrainedMinRisk_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {m : ℝ} (hm : IsResponseBounded P m) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        predictorRisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
        ∂(Measure.pi fun _ : Fin n ↦ P)) - extUnconstrainedMinRisk P ≤
      2 * (d : ℝ) * m ^ 2 / (n : ℝ) := by
  let L : ℝ := ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
    predictorRisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
    ∂(Measure.pi fun _ : Fin n ↦ P)
  let B : ℝ := 2 * (d : ℝ) * m ^ 2 / (n : ℝ)
  suffices hsub : L - B ≤ extUnconstrainedMinRisk P by linarith
  rcases le_total (L - B) 0 with hneg | hpos
  · exact hneg.trans (extUnconstrainedMinRisk_nonneg P)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle_succ : 2 * (d : ℝ) * m ^ 2 / ((n : ℝ) + 1) ≤ B :=
      div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)
    have hle_iInf : ENNReal.ofReal (L - B) ≤ ⨅ ω : EuclideanSpace ℝ (Fin d), extRisk P ω := by
      refine le_iInf fun ω ↦ ?_
      by_cases hω : Integrable (fun z ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) P
      · rw [extRisk_eq_ofReal_risk hω]
        have h1 : L - risk P ω ≤ B :=
          (modifiedVawPredictor_excess_erisk_le_of_integrable hn hm hω).trans hle_succ
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [extRisk_eq_top_of_not_integrable hω]
        exact le_top
    have hmono := ENNReal.toReal_mono (iInf_extRisk_ne_top hm.hasSquareIntegrableResponse) hle_iInf
    rwa [ENNReal.toReal_ofReal hpos] at hmono

/-- Abstract-probability-space version of the completely covariate-assumption-free Forster–Warmuth
`2 d m^2 / n` excess-risk guarantee for any i.i.d. sample `IsIIDSample μ P X Y` of size `n > 0`. -/
theorem IsIIDSample.modifiedVawPredictor_excess_extUnconstrainedMinRisk_le
    {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} {μ : Measure Ω}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    (hiid : IsIIDSample μ P X Y) (hn : 0 < n) {m : ℝ} (hm : IsResponseBounded P m) :
    (∫ ω₀, predictorRisk P (modifiedVawPredictor (fun k ↦ X k ω₀) (fun k ↦ Y k ω₀)) ∂μ) -
        extUnconstrainedMinRisk P ≤
      2 * (d : ℝ) * m ^ 2 / (n : ℝ) := by
  have hlaw := hiid.hasLaw_bundleSample
  have hint := integrable_erisk_modifiedVawPredictor (n := n) hm.hasSquareIntegrableResponse
  have heq : (∫ ω₀, predictorRisk P (modifiedVawPredictor (fun k ↦ X k ω₀) (fun k ↦ Y k ω₀)) ∂μ) =
      ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        predictorRisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
    simpa [bundleSample_def, erisk_def] using hlaw.integral_comp hint.aestronglyMeasurable
  rw [heq]
  exact Papers.arxiv_2009_09304.modifiedVawPredictor_excess_extUnconstrainedMinRisk_le hn hm

end Papers.arxiv_2009_09304
