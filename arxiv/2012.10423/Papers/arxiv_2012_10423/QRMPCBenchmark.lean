module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad and Gionata Cimini,
   "Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems",
   arXiv:2012.10423 (v1), https://arxiv.org/abs/2012.10423v1. Original paper copyright (c) 2020
   Alberto Bemporad and Gionata Cimini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2012_10423.QRMPC
public import PaperLib.Optimization.ADMM.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities

/-!
# Over-Relaxed ADMM Solver and Quality/Throughput Metrics for QR-MPC

Lean 4 formalization of the over-relaxed ADMM algorithm (`\label{eq:ADMMiter}`) and benchmark
performance metrics (`\label{ex:QR-efficiency}`, `\label{eq:SGM}`) from Section 5.1 of Alberto
Bemporad and Gionata Cimini, *"Reduction of the Number of Variables in Parametric Constrained
Least-Squares Problems"*, `arXiv:2012.10423v1`.

## Main declarations

- **Over-relaxed ADMM (`\label{eq:ADMMiter}`)**:
  `admmMpcStep`, `admmMpcStep_def`, `admmMpcStep_fixed_iff_kkt`, `admmMpcLagrangian`,
  `admmMpcStep_fixed_isAdmmSaddlePoint_and_opt`, `exists_counterexample_admm_printed_s_iter`.
- **Solution quality and shifted geometric mean metrics (`\label{ex:QR-efficiency}`,
  `\label{eq:SGM}`)**:
  `muO`, `muO_def`, `muO_nonneg`, `muO_self`, `muO_eq_zero_iff`, `eqRowNorm`, `ineqRowNorm`, `muF`,
  `muF_def`, `muF_nonneg`, `muF_eq_zero_iff_isPCLSFeasible`, `shiftedGeomMean`,
  `shiftedGeomMean_def`, `shiftedGeomMean_nonneg`, `shiftedGeomMean_le_arithMean`.

## Formalization Notes

1. **Primal iterate `s^j` vs slack `h^j` in `\eqref{eq:ADMMiter}` (`arXiv:2012.10423v1`, Sec. 5.1,
   L1095)**: The `s^{j+1}` update prints `(s^j + w^j - g_r)` instead of `(h^j + w^j - g_r)`,
   which fails to fix the true optimum `(0, 1, 0)` (`exists_counterexample_admm_printed_s_iter`).
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

open scoped Matrix InnerProductSpace

/-! ### 1. Over-Relaxed ADMM (`eq:ADMMiter`) -/

section ADMMAndBenchmarks

/-- One over-relaxed ADMM iteration `(s^j, h^j, w^j) ↦ (s^{j+1}, h^{j+1}, w^{j+1})` for the
reduced CLS problem `\min_s (1/2) ‖A_r s - b_r‖₂²` s.t. `G_r s + h = g_r, h ≥ 0`
(`\eqref{eq:ADMMiter}`, with `h^j` repaired in the `s^{j+1}` step and `α₁ = 1 - α`). -/
noncomputable def admmMpcStep {n_c n_i n : ℕ}
    (A_r : Matrix (Fin n_c) (Fin n) ℝ) (b_r : Fin n_c → ℝ)
    (G_r : Matrix (Fin n_i) (Fin n) ℝ) (g_r : Fin n_i → ℝ)
    (ρ α : ℝ) (state : (Fin n → ℝ) × (Fin n_i → ℝ) × (Fin n_i → ℝ)) :
    (Fin n → ℝ) × (Fin n_i → ℝ) × (Fin n_i → ℝ) :=
  let h := state.2.1; let w := state.2.2; let α₁ := 1 - α
  let sNext := (A_rᵀ * A_r + ρ • (G_rᵀ * G_r))⁻¹ *ᵥ (A_rᵀ *ᵥ b_r - ρ • (G_rᵀ *ᵥ (h + w - g_r)))
  let hNext : Fin n_i → ℝ := fun i ↦ max 0 (α₁ * h i - α * ((G_r *ᵥ sNext) i - g_r i) - w i)
  let wNext := w + α • (G_r *ᵥ sNext + hNext - g_r) + α₁ • (hNext - h)
  (sNext, hNext, wNext)

/-- Definitional unfolding of `admmMpcStep`. -/
theorem admmMpcStep_def {n_c n_i n : ℕ}
    (A_r : Matrix (Fin n_c) (Fin n) ℝ) (b_r : Fin n_c → ℝ)
    (G_r : Matrix (Fin n_i) (Fin n) ℝ) (g_r : Fin n_i → ℝ)
    (ρ α : ℝ) (state : (Fin n → ℝ) × (Fin n_i → ℝ) × (Fin n_i → ℝ)) :
    admmMpcStep A_r b_r G_r g_r ρ α state =
      let h := state.2.1; let w := state.2.2; let α₁ := 1 - α
      let sNext := (A_rᵀ * A_r + ρ • (G_rᵀ * G_r))⁻¹ *ᵥ (A_rᵀ *ᵥ b_r - ρ • (G_rᵀ *ᵥ (h + w - g_r)))
      let hNext : Fin n_i → ℝ := fun i ↦ max 0 (α₁ * h i - α * ((G_r *ᵥ sNext) i - g_r i) - w i)
      let wNext := w + α • (G_r *ᵥ sNext + hNext - g_r) + α₁ • (hNext - h)
      (sNext, hNext, wNext) := rfl

private lemma eq_max_zero_sub_iff (h w : ℝ) : h = max 0 (h - w) ↔ 0 ≤ h ∧ 0 ≤ w ∧ w * h = 0 := by
  constructor
  · intro heq
    have hh : 0 ≤ h := heq ▸ le_max_left 0 (h - w)
    have hle : h - w ≤ h := (le_max_right 0 (h - w)).trans_eq heq.symm
    have hw : 0 ≤ w := by linarith
    refine ⟨hh, hw, ?_⟩
    rcases eq_or_lt_of_le hh with rfl | hpos
    · ring
    · rcases lt_or_ge (h - w) 0 with hneg | hnonneg
      · rw [max_eq_left hneg.le] at heq; linarith
      · rw [max_eq_right hnonneg] at heq
        have hw0 : w = 0 := by linarith
        rw [hw0, zero_mul]
  · rintro ⟨hh, hw, hcomp⟩
    rcases mul_eq_zero.mp hcomp with rfl | rfl
    · simp [max_eq_right hh]
    · simp [max_eq_left (neg_nonpos.mpr hw)]

/-- **Fixed-point ↔ KKT optimality equivalence for over-relaxed ADMM (`\eqref{eq:ADMMiter}`)**:
for `α ≠ 0` and invertible `H = A_rᵀ A_r + ρ G_rᵀ G_r`, `(s, h, w)` is a fixed point of
`admmMpcStep` if and only if primal feasibility `G_r s + h = g_r`, slack/dual nonnegativity
`0 ≤ h, 0 ≤ w`, complementarity `w_i h_i = 0`, and dual stationarity
`A_rᵀ (A_r s - b_r) + ρ G_rᵀ w = 0` hold. -/
theorem admmMpcStep_fixed_iff_kkt {n_c n_i n : ℕ}
    {A_r : Matrix (Fin n_c) (Fin n) ℝ} {b_r : Fin n_c → ℝ}
    {G_r : Matrix (Fin n_i) (Fin n) ℝ} {g_r : Fin n_i → ℝ}
    {ρ α : ℝ} (hα : α ≠ 0)
    (hH : IsUnit (A_rᵀ * A_r + ρ • (G_rᵀ * G_r))) (s : Fin n → ℝ) (h w : Fin n_i → ℝ) :
    admmMpcStep A_r b_r G_r g_r ρ α (s, h, w) = (s, h, w) ↔
      G_r *ᵥ s + h = g_r ∧ (∀ i, 0 ≤ h i) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, w i * h i = 0) ∧
        A_rᵀ *ᵥ (A_r *ᵥ s - b_r) + ρ • (G_rᵀ *ᵥ w) = 0 := by
  let H := A_rᵀ * A_r + ρ • (G_rᵀ * G_r)
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHs_iff : H⁻¹ *ᵥ (A_rᵀ *ᵥ b_r - ρ • (G_rᵀ *ᵥ (h + w - g_r))) = s ↔
      H *ᵥ s = A_rᵀ *ᵥ b_r - ρ • (G_rᵀ *ᵥ (h + w - g_r)) :=
    ⟨fun hs ↦ by
      rw [← hs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH_det, Matrix.one_mulVec],
     fun hHs ↦ by
      rw [← hHs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hH_det, Matrix.one_mulVec]⟩
  constructor
  · intro hfix
    have hs_eq : H⁻¹ *ᵥ (A_rᵀ *ᵥ b_r - ρ • (G_rᵀ *ᵥ (h + w - g_r))) = s := congrArg Prod.fst hfix
    have hh_eq : (fun i ↦ max 0 ((1 - α) * h i - α * ((G_r *ᵥ s) i - g_r i) - w i)) = h := by
      have hh0 := congrArg (fun p ↦ p.2.1) hfix; dsimp only [admmMpcStep] at hh0; rwa [hs_eq] at hh0
    have hw_eq : w + α • (G_r *ᵥ s + h - g_r) + (1 - α) • (h - h) = w := by
      have hw0 := congrArg (fun p ↦ p.2.2) hfix
      dsimp only [admmMpcStep] at hw0; rwa [hs_eq, hh_eq] at hw0
    have hfeas : G_r *ᵥ s + h = g_r := by
      rw [sub_self, smul_zero, add_zero, add_eq_left, smul_eq_zero] at hw_eq
      rcases hw_eq with rfl | hzero
      · exact absurd rfl hα
      · exact sub_eq_zero.mp hzero
    have hkkt_i : ∀ i, 0 ≤ h i ∧ 0 ≤ w i ∧ w i * h i = 0 := fun i ↦ by
      have hi := congrFun hh_eq i
      have hri : (G_r *ᵥ s) i - g_r i = -h i := by
        have := congrFun hfeas i; simp only [Pi.add_apply] at this; linarith
      rw [hri, show (1 - α) * h i - α * -h i - w i = h i - w i by ring] at hi
      exact (eq_max_zero_sub_iff (h i) (w i)).mp hi.symm
    have hHs := hHs_iff.mp hs_eq
    have hstat : A_rᵀ *ᵥ (A_r *ᵥ s - b_r) + ρ • (G_rᵀ *ᵥ w) = 0 := by
      have hsum' : h + w - g_r = w - G_r *ᵥ s := by
        ext i; have hi := congrFun hfeas i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
      rw [hsum'] at hHs; ext i; have hi := congrFun hHs i
      simp only [H, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hi ⊢
      linarith
    exact ⟨hfeas, fun i ↦ (hkkt_i i).1, fun i ↦ (hkkt_i i).2.1, fun i ↦ (hkkt_i i).2.2, hstat⟩
  · rintro ⟨hfeas, hh0, hw0, hcomp, hstat⟩
    have hsum' : h + w - g_r = w - G_r *ᵥ s := by
      ext i; have hi := congrFun hfeas i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
    have hHs : H *ᵥ s = A_rᵀ *ᵥ b_r - ρ • (G_rᵀ *ᵥ (h + w - g_r)) := by
      rw [hsum']; ext i; have hi := congrFun hstat i
      simp only [H, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hi ⊢
      linarith
    have hh_eq : (fun i ↦ max 0 ((1 - α) * h i - α * ((G_r *ᵥ s) i - g_r i) - w i)) = h := by
      ext i
      have hri : (G_r *ᵥ s) i - g_r i = -h i := by
        have := congrFun hfeas i; simp only [Pi.add_apply] at this; linarith
      rw [hri, show (1 - α) * h i - α * -h i - w i = h i - w i by ring]
      exact ((eq_max_zero_sub_iff (h i) (w i)).mpr ⟨hh0 i, hw0 i, hcomp i⟩).symm
    dsimp only [admmMpcStep]
    rw [hHs_iff.mpr hHs, hh_eq, hfeas, sub_self, smul_zero, add_zero, sub_self, smul_zero, add_zero]

/-- `ADMM.admmLagrangian` instantiation for the reduced CLS problem
`\min_s (1/2) ‖A_r s - b_r‖₂²` subject to `G_r s + h = g_r`, `h ≥ 0` (`\eqref{eq:ADMMiter}`). -/
noncomputable def admmMpcLagrangian {n_c n_i n : ℕ}
    (A_r : Matrix (Fin n_c) (Fin n) ℝ) (b_r : Fin n_c → ℝ)
    (G_r : Matrix (Fin n_i) (Fin n) ℝ) (g_r : Fin n_i → ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (h lam : EuclideanSpace ℝ (Fin n_i)) : EReal :=
  ADMM.admmLagrangian
    (fun x : EuclideanSpace ℝ (Fin n) ↦ ((pclsCost A_r b_r x.ofLp : ℝ) : EReal))
    (VariationalAnalysis.charIndicator {y : EuclideanSpace ℝ (Fin n_i) | ∀ i, 0 ≤ y.ofLp i})
    (G_r.toLpLin 2 2).toContinuousLinearMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_i)))
    (WithLp.toLp 2 g_r) s h lam

/-- **ADMM saddle-point and `IsReducedCLSOpt` optimality of `admmMpcStep` fixed points**:
every fixed point `(s, h, w)` of `admmMpcStep` (for `α ≠ 0`, `0 < ρ`, `IsUnit H`) yields an
`ADMM.IsAdmmSaddlePoint` `(s, h, ρ • w)` of `admmMpcLagrangian` and globally solves the reduced
constrained least-squares problem `IsReducedCLSOpt A_r b_r G_r g_r s`. -/
theorem admmMpcStep_fixed_isAdmmSaddlePoint_and_opt {n_c n_i n : ℕ}
    {A_r : Matrix (Fin n_c) (Fin n) ℝ} {b_r : Fin n_c → ℝ}
    {G_r : Matrix (Fin n_i) (Fin n) ℝ} {g_r : Fin n_i → ℝ}
    {ρ α : ℝ} (hα : α ≠ 0) (hρ : 0 < ρ)
    (hH : IsUnit (A_rᵀ * A_r + ρ • (G_rᵀ * G_r)))
    {s : Fin n → ℝ} {h w : Fin n_i → ℝ}
    (hfix : admmMpcStep A_r b_r G_r g_r ρ α (s, h, w) = (s, h, w)) :
    ADMM.IsAdmmSaddlePoint
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((pclsCost A_r b_r x.ofLp : ℝ) : EReal))
      (VariationalAnalysis.charIndicator {y : EuclideanSpace ℝ (Fin n_i) | ∀ i, 0 ≤ y.ofLp i})
      (G_r.toLpLin 2 2).toContinuousLinearMap
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_i)))
      (WithLp.toLp 2 g_r)
      (WithLp.toLp 2 s) (WithLp.toLp 2 h) (WithLp.toLp 2 (ρ • w)) ∧
    IsReducedCLSOpt A_r b_r G_r g_r s := by
  obtain ⟨hfeas, hh0, hw0, hcomp, hstat⟩ := (admmMpcStep_fixed_iff_kkt hα hH s h w).mp hfix
  set f : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ ((pclsCost A_r b_r x.ofLp : ℝ) : EReal)
  set g : EuclideanSpace ℝ (Fin n_i) → EReal :=
    VariationalAnalysis.charIndicator {y : EuclideanSpace ℝ (Fin n_i) | ∀ i, 0 ≤ y.ofLp i}
  set Gop := (G_r.toLpLin 2 2).toContinuousLinearMap
  set Iop := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_i))
  set c := WithLp.toLp 2 g_r
  have hprimal : Gop (WithLp.toLp 2 s) + Iop (WithLp.toLp 2 h) = c := by
    ext i; exact congrFun hfeas i
  have hsad : ADMM.IsAdmmSaddlePoint f g Gop Iop c
      (WithLp.toLp 2 s) (WithLp.toLp 2 h) (WithLp.toLp 2 (ρ • w)) := by
    refine ⟨fun lam ↦ ?_, fun s' h' ↦ ?_⟩
    · rw [ADMM.admmLagrangian_of_feasible f g hprimal, ADMM.admmLagrangian_of_feasible f g hprimal]
    · by_cases hh' : ∀ i, 0 ≤ h'.ofLp i
      · rw [ADMM.admmLagrangian_of_feasible f g hprimal, ADMM.admmLagrangian_def]
        dsimp only [f, g]
        rw [VariationalAnalysis.charIndicator_of_mem hh0, add_zero,
          VariationalAnalysis.charIndicator_of_mem hh', add_zero,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hvec : WithLp.toLp 2 (A_r *ᵥ s'.ofLp - b_r) =
            WithLp.toLp 2 (A_r *ᵥ s - b_r) + WithLp.toLp 2 (A_r *ᵥ (s'.ofLp - s)) := by
          ext i
          change (A_r *ᵥ s'.ofLp - b_r) i = (A_r *ᵥ s - b_r) i + (A_r *ᵥ (s'.ofLp - s)) i
          simp only [Pi.sub_apply, Matrix.mulVec_sub]; ring
        have hadj : ⟪WithLp.toLp 2 (A_r *ᵥ s - b_r), WithLp.toLp 2 (A_r *ᵥ (s'.ofLp - s))⟫_ℝ +
            ⟪WithLp.toLp 2 (ρ • w), WithLp.toLp 2 (G_r *ᵥ (s'.ofLp - s))⟫_ℝ = 0 := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
            dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have h1 : ∑ i : Fin n_c, (∑ j : Fin n, A_r i j * (s'.ofLp j - s j)) *
              (∑ k : Fin n, A_r i k * s k - b_r i) =
              ∑ j : Fin n, (s'.ofLp j - s j) *
                (∑ i : Fin n_c, A_r i j * (∑ k : Fin n, A_r i k * s k - b_r i)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          have h2 : ∑ i : Fin n_i, (∑ j : Fin n, G_r i j * (s'.ofLp j - s j)) * (ρ * w i) =
              ∑ j : Fin n, (s'.ofLp j - s j) * (ρ * ∑ i : Fin n_i, G_r i j * w i) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj := congrFun hstat j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
            Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hj
          rw [← mul_add, hj, mul_zero]
        have hres : Gop s' + Iop h' - c =
            WithLp.toLp 2 (G_r *ᵥ (s'.ofLp - s)) + WithLp.toLp 2 (h'.ofLp - h) := by
          ext i; have hi := congrFun hfeas i
          change (G_r *ᵥ s'.ofLp + h'.ofLp - g_r) i = (G_r *ᵥ (s'.ofLp - s) + (h'.ofLp - h)) i
          simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_sub] at hi ⊢; linarith
        have hdual_h : 0 ≤ ⟪WithLp.toLp 2 (ρ • w), WithLp.toLp 2 (h'.ofLp - h)⟫_ℝ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul]
          refine Finset.sum_nonneg fun i _ ↦ ?_
          have hmul : (h'.ofLp i - h i) * (ρ * w i) = ρ * (w i * h'.ofLp i - w i * h i) := by ring
          rw [hmul, hcomp i, sub_zero]
          exact mul_nonneg hρ.le (mul_nonneg (hw0 i) (hh' i))
        have hnorm_sq : ‖WithLp.toLp 2 (A_r *ᵥ s'.ofLp - b_r)‖ ^ 2 =
            ‖WithLp.toLp 2 (A_r *ᵥ s - b_r)‖ ^ 2 +
            2 * ⟪WithLp.toLp 2 (A_r *ᵥ s - b_r), WithLp.toLp 2 (A_r *ᵥ (s'.ofLp - s))⟫_ℝ +
            ‖WithLp.toLp 2 (A_r *ᵥ (s'.ofLp - s))‖ ^ 2 := by
          rw [hvec, norm_add_sq_real]
        rw [pclsCost_def, pclsCost_def, hnorm_sq, hres, inner_add_right]
        have hsq_nonneg : 0 ≤ ‖WithLp.toLp 2 (A_r *ᵥ (s'.ofLp - s))‖ ^ 2 := sq_nonneg _
        linarith
      · rw [ADMM.admmLagrangian_def]
        change f _ + g _ + _ ≤ f _ + g _ + _
        dsimp only [g]
        rw [VariationalAnalysis.charIndicator_of_notMem
            (show h' ∉ {y : EuclideanSpace ℝ (Fin n_i) | ∀ i, 0 ≤ y.ofLp i} from hh'),
          EReal.coe_add_top, EReal.top_add_coe]
        exact le_top
  refine ⟨hsad, ⟨fun i ↦ ?_, fun s' hs' ↦ ?_⟩⟩
  · have hi := congrFun hfeas i; simp only [Pi.add_apply] at hi; linarith [hh0 i]
  · set h' : Fin n_i → ℝ := g_r - G_r *ᵥ s'
    have hh' : ∀ i, 0 ≤ h' i := fun i ↦ by simp only [h', Pi.sub_apply]; linarith [hs' i]
    have hfeas' : Gop (WithLp.toLp 2 s') + Iop (WithLp.toLp 2 h') = c := by
      ext i; simp [Gop, Iop, c, h', Matrix.toLpLin_apply]
    have hopt := hsad.primal_optimal (fun _ ↦ EReal.coe_ne_bot _)
      (VariationalAnalysis.charIndicator_ne_bot _)
      ⟨WithLp.toLp 2 s, WithLp.toLp 2 h, EReal.coe_ne_top _, by
        rw [VariationalAnalysis.charIndicator_of_mem hh0]; exact EReal.zero_ne_top⟩ hfeas'
    rw [VariationalAnalysis.charIndicator_of_mem hh0,
      VariationalAnalysis.charIndicator_of_mem hh', add_zero, add_zero,
      EReal.coe_le_coe_iff] at hopt
    exact hopt

/-- **Erratum counterexample for `\eqref{eq:ADMMiter}` L1095 (`s^j` vs `h^j`)**:
On `n = n_i = 1`, `A_r = 1, b_r = 0, G_r = 1, g_r = 1, ρ = 1, α = 1`, the true KKT optimum
`(0, 1, 0)` is fixed by the repaired `admmMpcStep`, whereas the literal printed `s^{j+1}` formula
`(A_r' A_r + ρ G_r' G_r)^{-1} (A_r' b_r - ρ G_r' (s^j + w^j - g_r))` moves `s` to `1 / 2 ≠ 0`. -/
theorem exists_counterexample_admm_printed_s_iter :
    let A_r : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b_r : Fin 1 → ℝ := 0
    let G_r : Matrix (Fin 1) (Fin 1) ℝ := 1
    let g_r : Fin 1 → ℝ := fun _ ↦ 1
    let s : Fin 1 → ℝ := 0
    let h : Fin 1 → ℝ := fun _ ↦ 1
    let w : Fin 1 → ℝ := 0
    let s_printed :=
      (A_rᵀ * A_r + (1 : ℝ) • (G_rᵀ * G_r))⁻¹ *ᵥ (A_rᵀ *ᵥ b_r - (1 : ℝ) • (G_rᵀ *ᵥ (s + w - g_r)))
    admmMpcStep A_r b_r G_r g_r 1 1 (s, h, w) = (s, h, w) ∧
      s_printed 0 = 1 / 2 ∧ s_printed ≠ s := by
  intro A_r b_r G_r g_r s h w s_printed
  have hH : A_rᵀ * A_r + (1 : ℝ) • (G_rᵀ * G_r) = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [A_r, G_r]; norm_num
  have hH_inv : (A_rᵀ * A_r + (1 : ℝ) • (G_rᵀ * G_r))⁻¹ =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hH]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hH_unit : IsUnit (A_rᵀ * A_r + (1 : ℝ) • (G_rᵀ * G_r)) :=
    ⟨⟨A_rᵀ * A_r + (1 : ℝ) • (G_rᵀ * G_r), (1 / 2 : ℝ) • 1,
      by rw [hH]; ext i j; fin_cases i; fin_cases j; simp,
      by rw [hH]; ext i j; fin_cases i; fin_cases j; simp⟩, rfl⟩
  have hfix : admmMpcStep A_r b_r G_r g_r 1 1 (s, h, w) = (s, h, w) := by
    rw [admmMpcStep_fixed_iff_kkt one_ne_zero hH_unit]
    refine ⟨?_, fun i ↦ by fin_cases i; simp [h], fun i ↦ by fin_cases i; simp [w],
      fun i ↦ by fin_cases i; simp [w, h], ?_⟩
    · ext i; fin_cases i; simp [G_r, s, h, g_r]
    · ext i; fin_cases i; simp [A_r, b_r, G_r, s, w]
  have hsp : s_printed 0 = 1 / 2 := by
    dsimp only [s_printed]; rw [hH_inv]; simp [A_r, b_r, G_r, s, w, g_r, Matrix.mulVec, dotProduct]
  refine ⟨hfix, hsp, fun hcontra ↦ ?_⟩
  have h0 := congrFun hcontra 0; rw [hsp] at h0; simp [s] at h0

/-! ### 2. Solution Quality Metrics (`muO`, `muF`) and Shifted Geometric Mean (`eq:SGM`) -/

/-- Relative optimizer error `\mu_o(z) = ‖z^* - z‖₂ / ‖z^*‖₂` (`ex:QR-efficiency`, L1109). -/
noncomputable def muO {ℓ : ℕ} (zStar z : Fin ℓ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (zStar - z)‖ / ‖WithLp.toLp 2 zStar‖

/-- Definitional unfolding of `muO`. -/
theorem muO_def {ℓ : ℕ} (zStar z : Fin ℓ → ℝ) :
    muO zStar z = ‖WithLp.toLp 2 (zStar - z)‖ / ‖WithLp.toLp 2 zStar‖ := rfl

/-- `muO` is everywhere nonnegative. -/
theorem muO_nonneg {ℓ : ℕ} (zStar z : Fin ℓ → ℝ) : 0 ≤ muO zStar z :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At `z = zStar`, `muO zStar zStar = 0`. -/
@[simp, grind =] theorem muO_self {ℓ : ℕ} (zStar : Fin ℓ → ℝ) : muO zStar zStar = 0 := by
  simp [muO_def]

/-- When `zStar ≠ 0`, `muO zStar z = 0` if and only if `z = zStar`. -/
theorem muO_eq_zero_iff {ℓ : ℕ} {zStar : Fin ℓ → ℝ} (hz : zStar ≠ 0) (z : Fin ℓ → ℝ) :
    muO zStar z = 0 ↔ z = zStar := by
  have hnorm : ‖WithLp.toLp 2 zStar‖ ≠ 0 := fun h0 ↦ hz (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
  rw [muO_def, div_eq_zero_iff, norm_eq_zero]; simp only [hnorm, or_false]
  exact ⟨fun h ↦ (sub_eq_zero.mp (congrArg WithLp.ofLp h)).symm, fun h ↦ by subst h; simp⟩

/-- Row Euclidean norm `‖[C_i  e_i]‖₂` for row-normalized constraint violation (`L1113–1115`). -/
noncomputable def eqRowNorm {n_e ℓ : ℕ} (C : Matrix (Fin n_e) (Fin ℓ) ℝ) (e : Fin n_e → ℝ)
    (i : Fin n_e) : ℝ := Real.sqrt ((∑ j : Fin ℓ, (C i j) ^ 2) + (e i) ^ 2)

/-- Row Euclidean norm `‖[G_k  g_k]‖₂` for row-normalized constraint violation (`L1113–1115`). -/
noncomputable def ineqRowNorm {n_i ℓ : ℕ} (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (g : Fin n_i → ℝ)
    (k : Fin n_i) : ℝ := Real.sqrt ((∑ j : Fin ℓ, (G k j) ^ 2) + (g k) ^ 2)

/-- Maximum row-normalized constraint violation `\mu_f(z)` (`ex:QR-efficiency`, L1109–1115). -/
noncomputable def muF {n_e n_i ℓ : ℕ} (C : Matrix (Fin n_e) (Fin ℓ) ℝ) (e : Fin n_e → ℝ)
    (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (g : Fin n_i → ℝ) (z : Fin ℓ → ℝ) : ℝ :=
  max
    (Finset.univ.fold max 0 fun i : Fin n_e ↦ |(C *ᵥ z) i - e i| / eqRowNorm C e i)
    (Finset.univ.fold max 0 fun k : Fin n_i ↦ max 0 ((G *ᵥ z) k - g k) / ineqRowNorm G g k)

/-- Definitional unfolding of `muF`. -/
theorem muF_def {n_e n_i ℓ : ℕ} (C : Matrix (Fin n_e) (Fin ℓ) ℝ) (e : Fin n_e → ℝ)
    (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (g : Fin n_i → ℝ) (z : Fin ℓ → ℝ) :
    muF C e G g z =
      max
        (Finset.univ.fold max 0 fun i : Fin n_e ↦ |(C *ᵥ z) i - e i| / eqRowNorm C e i)
        (Finset.univ.fold max 0 fun k : Fin n_i ↦ max 0 ((G *ᵥ z) k - g k) / ineqRowNorm G g k) :=
  rfl

private lemma fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

private lemma fold_max_zero_eq_zero_iff {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) : s.fold max 0 f = 0 ↔ ∀ a ∈ s, f a = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hfold0 := fold_max_zero_nonneg s f
    constructor
    · intro hmax b hb
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact le_antisymm ((le_max_left _ (s.fold max 0 f)).trans_eq hmax) ha0
      · exact (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)).mp
          (le_antisymm ((le_max_right _ (s.fold max 0 f)).trans_eq hmax) hfold0) b hbs
    · intro hall
      rw [hall a (Finset.mem_insert_self a s),
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)).mpr
          fun x hx ↦ hall x (Finset.mem_insert_of_mem hx), max_self]

/-- `muF` is everywhere nonnegative. -/
theorem muF_nonneg {n_e n_i ℓ : ℕ} (C : Matrix (Fin n_e) (Fin ℓ) ℝ) (e : Fin n_e → ℝ)
    (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (g : Fin n_i → ℝ) (z : Fin ℓ → ℝ) : 0 ≤ muF C e G g z :=
  le_max_of_le_left (fold_max_zero_nonneg _ _)

private lemma row_zero_of_sqrt_sum_sq_add_sq_eq_zero {ℓ : ℕ} (row : Fin ℓ → ℝ) (rhs : ℝ)
    (h : Real.sqrt ((∑ j : Fin ℓ, (row j) ^ 2) + rhs ^ 2) = 0) :
    (∀ j : Fin ℓ, row j = 0) ∧ rhs = 0 := by
  have hsq : (∑ j : Fin ℓ, (row j) ^ 2) + rhs ^ 2 = 0 :=
    (Real.sqrt_eq_zero (by positivity)).mp h
  have hsum_nonneg : 0 ≤ ∑ j : Fin ℓ, (row j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum0 : ∑ j : Fin ℓ, (row j) ^ 2 = 0 := by linarith [sq_nonneg rhs]
  exact ⟨fun j ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun j' _ ↦ sq_nonneg (row j')).mp hsum0 j (Finset.mem_univ j)),
    sq_eq_zero_iff.mp (by linarith)⟩

/-- **Feasibility equivalence for `muF`**: `muF C e G g z = 0` holds if and only if
`IsPCLSFeasible C e G g z`. -/
theorem muF_eq_zero_iff_isPCLSFeasible {n_e n_i ℓ : ℕ}
    (C : Matrix (Fin n_e) (Fin ℓ) ℝ) (e : Fin n_e → ℝ)
    (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (g : Fin n_i → ℝ) (z : Fin ℓ → ℝ) :
    muF C e G g z = 0 ↔ IsPCLSFeasible C e G g z := by
  have hmax0 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (max a b = 0 ↔ a = 0 ∧ b = 0) := fun a b ha hb ↦
    ⟨fun h ↦ ⟨le_antisymm (h ▸ le_max_left a b) ha, le_antisymm (h ▸ le_max_right a b) hb⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2, max_self]⟩
  rw [muF_def, hmax0 _ _ (fold_max_zero_nonneg _ _) (fold_max_zero_nonneg _ _),
    fold_max_zero_eq_zero_iff (f := fun i : Fin n_e ↦ |(C *ᵥ z) i - e i| / eqRowNorm C e i) _
      (fun _ _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
    fold_max_zero_eq_zero_iff
      (f := fun k : Fin n_i ↦ max 0 ((G *ᵥ z) k - g k) / ineqRowNorm G g k) _
      (fun _ _ ↦ div_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)),
    isPCLSFeasible_iff]
  refine ⟨fun ⟨he, hg⟩ ↦ ⟨funext fun i ↦ ?_, fun k ↦ ?_⟩,
    fun ⟨he, hg⟩ ↦ ⟨fun i _ ↦ ?_, fun k _ ↦ ?_⟩⟩
  · rcases div_eq_zero_iff.mp (he i (Finset.mem_univ i)) with habs | hnorm
    · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    · obtain ⟨hC0, he0⟩ := row_zero_of_sqrt_sum_sq_add_sq_eq_zero (C i) (e i) hnorm
      simp [Matrix.mulVec, dotProduct, hC0, he0]
  · rcases div_eq_zero_iff.mp (hg k (Finset.mem_univ k)) with hpos | hnorm
    · linarith [hpos ▸ le_max_right 0 ((G *ᵥ z) k - g k)]
    · obtain ⟨hG0, hg0⟩ := row_zero_of_sqrt_sum_sq_add_sq_eq_zero (G k) (g k) hnorm
      simp [Matrix.mulVec, dotProduct, hG0, hg0]
  · simp [congrFun he i]
  · rw [max_eq_left (sub_nonpos.mpr (hg k)), zero_div]

/-- Shifted geometric mean `\nu(t) = (\prod_{i=1}^{n_t} (t_i + h_t))^{1/n_t}` (`\eqref{eq:SGM}`,
L1118, evaluated at `h_t = 10` in `ex:QR-efficiency`). -/
noncomputable def shiftedGeomMean {n_t : ℕ} (h_t : ℝ) (t : Fin n_t → ℝ) : ℝ :=
  (∏ i : Fin n_t, (t i + h_t)) ^ ((1 : ℝ) / (n_t : ℝ))

/-- Definitional unfolding of `shiftedGeomMean`. -/
theorem shiftedGeomMean_def {n_t : ℕ} (h_t : ℝ) (t : Fin n_t → ℝ) :
    shiftedGeomMean h_t t = (∏ i : Fin n_t, (t i + h_t)) ^ ((1 : ℝ) / (n_t : ℝ)) := rfl

/-- `shiftedGeomMean h_t t` is nonnegative whenever `0 ≤ t` and `0 ≤ h_t`. -/
theorem shiftedGeomMean_nonneg {n_t : ℕ} {h_t : ℝ} (hh : 0 ≤ h_t) {t : Fin n_t → ℝ}
    (ht : ∀ i, 0 ≤ t i) : 0 ≤ shiftedGeomMean h_t t :=
  Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ add_nonneg (ht i) hh) _

/-- **AM-GM upper bound for `shiftedGeomMean`**: for `0 < n_t`, `0 ≤ t`, and `0 < h_t`,
`shiftedGeomMean h_t t ≤ (∑ i, (t i + h_t)) / n_t`. -/
theorem shiftedGeomMean_le_arithMean {n_t : ℕ} (hn : 0 < n_t) {h_t : ℝ} (hh : 0 < h_t)
    {t : Fin n_t → ℝ} (ht : ∀ i, 0 ≤ t i) :
    shiftedGeomMean h_t t ≤ (∑ i : Fin n_t, (t i + h_t)) / (n_t : ℝ) := by
  have hsum_w : ∑ _i ∈ (Finset.univ : Finset (Fin n_t)), (1 : ℝ) = (n_t : ℝ) := by simp
  have hsum_pos : 0 < ∑ _i ∈ (Finset.univ : Finset (Fin n_t)), (1 : ℝ) := by
    rw [hsum_w]; exact Nat.cast_pos.mpr hn
  have hamgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin n_t))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ t i + h_t) (fun _ _ ↦ zero_le_one) hsum_pos
    (fun i _ ↦ add_nonneg (ht i) hh.le)
  simpa only [Real.rpow_one, one_mul, hsum_w, one_div, shiftedGeomMean_def] using hamgm

end ADMMAndBenchmarks

end Papers.arxiv_2012_10423
