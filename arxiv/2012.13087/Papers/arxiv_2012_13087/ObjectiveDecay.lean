module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_13087.Convergence
public import Papers.arxiv_2012_13087.ConvergenceDecay
public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.SpectralBounds
public import Papers.arxiv_2012_13087.Trajectory

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sketch Objective Decay Ratios, Linear Contraction, and Cesàro Rates for SSD

Formalizes Theorem 13 (`th:ssd3`) for Stochastic Steepest Descent (`SSD`) from
Morshed–Ahmad–Noor-E-Alam (`arXiv:2012.13087v1`):

1. **One-step sketch objective identity and expected decay ratios (`th:ssd3`, parts 1–2)**:
   `SketchProblem.sketchDecayRatio`, `SketchProblem.sketchObj_ssdStep_eq`,
   `SketchProblem.expected_sketchDecayRatio_le_psd`,
   `SketchProblem.expected_sketchDecayRatio_le_posDef`.
2. **Global expected objective linear contraction (`th:ssd3`, parts 3–4)**:
   `SketchProblem.ssd_expectedObj_contraction_psd_succ`,
   `SketchProblem.ssd_expectedObj_contraction_psd`,
   `SketchProblem.ssd_expectedObj_contraction_posDef_self`,
   `SketchProblem.ssd_expectedObj_contraction_posDef`.
3. **Cesàro expected-objective `O(1/k)` convergence (`th:ssd3`, part 5)**:
   `SketchProblem.ssd_avg_expectedObj_le`, `SketchProblem.ssd_avg_expectedObj_succ_le`,
   `SketchProblem.convexOn_expectedObj_pmf`, `SketchProblem.ssd_cesaroAvg0_expectedObj_le`,
   `SketchProblem.ssd_cesaroAvg1_expectedObj_le`.

## Source correspondence

- `sample.tex`:
  - Section 5, Theorem 13 (`th:ssd3`) lines 639–655 & proof lines 1187–1224:
    `sketchDecayRatio`, `sketchObj_ssdStep_eq`, `expected_sketchDecayRatio_le_*`,
    `ssd_expectedObj_contraction_*`, `ssd_avg_expectedObj*`, `convexOn_expectedObj_pmf`,
    `ssd_cesaroAvg*_expectedObj_le`

## Formalization Notes

- Theorem 13 (`th:ssd3`) writes `\tilde{x}_k = ∑_{l=0}^{k-1} x_l` without `1 / k` normalization
  (unlike proof line 1221) and deduces `E[f(x_k)]` under `T_i ≻ 0` via `E[‖r_k‖^2]` (where the
  `4 σ_i / (1 + σ_i)^2` bound fails, see `th_jm4_posDef_counterexample`); using
  `posDef_sketchT_implies_sketchZ_eq_B` (`Z_i = B`), `f_i = f` directly yields the exact `T_i ≻ 0`
  expected-objective decay rate without passing through `E[‖r_k‖^2]`.
-/

public section

namespace Papers.arxiv_2012_13087

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

section PrivateHelpers

private theorem sketchGradG_eq_invHalf_T {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.sketchGradG i x = matrixInvHalf P.G *ᵥ (P.sketchT i *ᵥ P.errTransform x xStar) := by
  rw [P.sketchGradG_eq_Ginv_Z_mulVec i hxStar x, ← P.matrixHalf_mul_sketchT_mul_matrixHalf i,
    SketchProblem.errTransform_def, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [show P.G⁻¹ * (matrixHalf P.G * P.sketchT i * matrixHalf P.G) =
      matrixInvHalf P.G * P.sketchT i * matrixHalf P.G by
    rw [← matrixInvHalf_mul_self P.G_posDef]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matrixInvHalf P.G) (matrixHalf P.G),
      matrixInvHalf_mul_matrixHalf P.G_posDef, Matrix.one_mul], ← mulVec_mulVec]

private theorem matNormSq_G_sketchGradG_eq {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    matNormSq P.G (P.sketchGradG i x) =
      P.errTransform x xStar ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ P.errTransform x xStar) := by
  rw [sketchGradG_eq_invHalf_T P i hxStar x, matNormSq_def,
    matInner_congr_mul (isSymm_matrixInvHalf P.G_posDef)]
  have hmid : matrixInvHalf P.G * P.G * matrixInvHalf P.G = 1 := by
    calc matrixInvHalf P.G * P.G * matrixInvHalf P.G
        = (matrixInvHalf P.G * matrixHalf P.G) * (matrixHalf P.G * matrixInvHalf P.G) := by
          nth_rw 2 [← matrixHalf_mul_self P.G_posDef.posSemidef]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [matrixInvHalf_mul_matrixHalf P.G_posDef,
          matrixHalf_mul_matrixInvHalf P.G_posDef, Matrix.one_mul]
  rw [hmid, matInner_congr_mul (P.isSymm_sketchT i), Matrix.mul_one, sq]

private theorem matNormSq_Z_sketchGradG_eq {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    matNormSq (P.sketchZ i) (P.sketchGradG i x) =
      P.errTransform x xStar ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ P.errTransform x xStar) := by
  rw [sketchGradG_eq_invHalf_T P i hxStar x, matNormSq_def,
    matInner_congr_mul (isSymm_matrixInvHalf P.G_posDef), ← SketchProblem.sketchT_def P i,
    matInner_congr_mul (P.isSymm_sketchT i),
    show P.sketchT i * P.sketchT i * P.sketchT i = P.sketchT i ^ 3 by
      rw [pow_succ, pow_succ, pow_one]]

private theorem two_mul_expectedObj_le_globalMu2 {m n p q : ℕ} (P : SketchProblem m n p q)
    (w : Fin q → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin q, w i = 1)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    2 * P.expectedObj w x ≤ P.globalMu2 * matNormSq P.G (x - xStar) := by
  set r := P.errTransform x xStar
  have hnorm_eq : matNormSq P.G (x - xStar) = r ⬝ᵥ r :=
    (matNormSq_matrixHalf_eq P.G_posDef.posSemidef (x - xStar)).symm
  have hr_nn : 0 ≤ r ⬝ᵥ r := by simpa only [star_trivial] using dotProduct_self_star_nonneg r
  have hray : ∀ i : Fin q, r ⬝ᵥ (P.sketchT i *ᵥ r) ≤ P.mu2Of i * (r ⬝ᵥ r) := fun i ↦ by
    rw [SketchProblem.mu2Of_def]
    exact dotProduct_le_maxEigenvalueReal_mul (P.posSemidef_sketchT i).isHermitian r
  calc 2 * P.expectedObj w x
      = ∑ i : Fin q, w i * (r ⬝ᵥ (P.sketchT i *ᵥ r)) := by
        rw [SketchProblem.expectedObj_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [P.sketchObj_eq_normSq_T i hxStar x, matNormSq_def]; ring
    _ ≤ ∑ i : Fin q, w i * (P.mu2Of i * (r ⬝ᵥ r)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hray i) (hw_nn i)
    _ ≤ ∑ i : Fin q, w i * (P.globalMu2 * (r ⬝ᵥ r)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (P.mu2Of_le_globalMu2 i) hr_nn) (hw_nn i)
    _ = P.globalMu2 * matNormSq P.G (x - xStar) := by
        rw [← Finset.sum_mul, hw_sum, one_mul, hnorm_eq]

private theorem sigmaOf_ge_one_of_ne_zero {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    (hT : P.sketchT i ≠ 0) : 1 ≤ P.sigmaOf i ∧ 0 < P.sigmaOf i := by
  have hmu1_pos : 0 < P.mu1PosOf i := by
    rw [SketchProblem.mu1PosOf_def, minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)]; exact hT
  have hsig : 1 ≤ P.sigmaOf i := by
    rw [SketchProblem.sigmaOf_def]
    exact (one_le_div hmu1_pos).mpr
      (by rw [SketchProblem.mu1PosOf_def, SketchProblem.mu2Of_def]
          exact minPosEigenvalue_le_maxEigenvalueReal (P.posSemidef_sketchT i))
  exact ⟨hsig, lt_of_lt_of_le zero_lt_one hsig⟩

private theorem sketchT_ne_zero_of_posDef {m n p q : ℕ} [NeZero n] (P : SketchProblem m n p q)
    (i : Fin q) (hT : (P.sketchT i).PosDef) : P.sketchT i ≠ 0 := fun h0 ↦ by
  have hpos := hT.eigenvalues_pos (0 : Fin n)
  rw [hT.isHermitian.eigenvalues_eq_zero_iff.mpr h0] at hpos; simp at hpos

private theorem measurable_expectedObj_const {m n p q : ℕ} (P : SketchProblem m n p q)
    (w : Fin q → ℝ) : Measurable (fun x : Fin n → ℝ ↦ P.expectedObj w x) := by
  simp_rw [SketchProblem.expectedObj_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (P.continuous_sketchObj i).measurable

end PrivateHelpers

section ObjectiveDecayTheorems

namespace SketchProblem

variable {m n p q : ℕ} (P : SketchProblem m n p q)

/-- One-step sketch objective decay ratio `f_i(ssdStep ω i x) / f_i(x)` (guarded to `0` when
`f_i(x) = 0`, at which `ssdStep ω i x = x`). -/
noncomputable def sketchDecayRatio (ω : ℝ) (i : Fin q) (x : Fin n → ℝ) : ℝ :=
  P.sketchObj i (P.ssdStep ω i x) / P.sketchObj i x

/-- Definitional unfolding of `sketchDecayRatio`. -/
theorem sketchDecayRatio_def (ω : ℝ) (i : Fin q) (x : Fin n → ℝ) :
    P.sketchDecayRatio ω i x = P.sketchObj i (P.ssdStep ω i x) / P.sketchObj i x := by rfl

/-- **Exact one-step sketch objective identity (`th:ssd3`, eq. `(jm20)`)**:
`f_i(ssdStep ω i x) = f_i(x) - ((2ω - ω^2) α_i(x) / 2) * (r ⬝ᵥ T_i^2 r)`. -/
theorem sketchObj_ssdStep_eq (ω : ℝ) (i : Fin q) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.sketchObj i (P.ssdStep ω i x) =
      P.sketchObj i x -
        ((2 * ω - ω ^ 2) * P.ssdStepsize i x / 2) *
          (P.errTransform x xStar ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ P.errTransform x xStar)) := by
  set α := P.ssdStepsize i x; set g := P.sketchGradG i x; set r := P.errTransform x xStar
  have hdiff : P.ssdStep ω i x - xStar = (x - xStar) - (ω * α) • g := by rw [ssdStep_def]; abel
  have hGdet : IsUnit P.G.det := (Matrix.isUnit_iff_isUnit_det _).mp P.G_posDef.isUnit
  have hGg : P.G *ᵥ g = P.sketchGrad i x := by
    change P.G *ᵥ (P.G⁻¹ *ᵥ P.sketchGrad i x) = P.sketchGrad i x
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv P.G hGdet, one_mulVec]
  have hcross : matInner (P.sketchZ i) (x - xStar) ((ω * α) • g) =
      ω * α * matNormSq P.G g := by
    rw [matInner_def, symm_dotProduct_mulVec_comm (P.isSymm_sketchZ i),
      ← P.sketchGrad_eq_Z_mulVec i hxStar x, smul_dotProduct, smul_eq_mul, matNormSq_def, hGg]
  rw [P.sketchObj_eq_normSq_Z i hxStar (P.ssdStep ω i x), P.sketchObj_eq_normSq_Z i hxStar x, hdiff,
    matNormSq_sub (P.isSymm_sketchZ i), matNormSq_smul, hcross,
    matNormSq_G_sketchGradG_eq P i hxStar x]
  have hquad : α ^ 2 * matNormSq (P.sketchZ i) g =
      α * (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) := by
    by_cases hden : matNormSq (P.sketchZ i) g = 0
    · have hg0 : P.sketchGradG i x = 0 :=
        (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff i x).mp hden
      have hm2 : r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r) = 0 := by
        rw [← matNormSq_G_sketchGradG_eq P i hxStar x, hg0, matNormSq_zero_vec]
      rw [hden, hm2, mul_zero, mul_zero]
    · have hα : α = matNormSq P.G g / matNormSq (P.sketchZ i) g := by
        change P.ssdStepsize i x = _; rw [ssdStepsize_def, ite_eq_right hden]
      rw [← matNormSq_G_sketchGradG_eq P i hxStar x]
      calc α ^ 2 * matNormSq (P.sketchZ i) g
          = α * (α * matNormSq (P.sketchZ i) g) := by ring
        _ = α * matNormSq P.G g := by rw [hα, div_mul_cancel₀ _ hden]
  calc (1 / 2 : ℝ) * (matNormSq (P.sketchZ i) (x - xStar) -
          2 * (ω * α * (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r))) + (ω * α) ^ 2 * matNormSq (P.sketchZ i) g)
      = (1 / 2 : ℝ) * matNormSq (P.sketchZ i) (x - xStar) -
          ω * α * (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) +
          (1 / 2 : ℝ) * ω ^ 2 * (α ^ 2 * matNormSq (P.sketchZ i) g) := by ring
    _ = (1 / 2 : ℝ) * matNormSq (P.sketchZ i) (x - xStar) -
          ((2 * ω - ω ^ 2) * α / 2) * (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) := by rw [hquad]; ring

private lemma sketchDecayRatio_eq_of_ne_zero (ω : ℝ) (i : Fin q) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) {x : Fin n → ℝ} (hx0 : P.sketchObj i x ≠ 0) :
    let r := P.errTransform x xStar
    let M1 := r ⬝ᵥ (P.sketchT i *ᵥ r)
    let M2 := r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)
    let M3 := r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)
    0 < M1 ∧ 0 < M3 ∧
      P.sketchDecayRatio ω i x = 1 - (2 * ω - ω ^ 2) * (M2 ^ 2 / (M1 * M3)) := by
  dsimp only; set r := P.errTransform x xStar; set M1 := r ⬝ᵥ (P.sketchT i *ᵥ r)
  set M2 := r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r); set M3 := r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)
  have hobj_eq : P.sketchObj i x = M1 / 2 := by
    rw [P.sketchObj_eq_normSq_T i hxStar x, matNormSq_def]; ring
  have hM1_pos : 0 < M1 := lt_of_le_of_ne (by linarith [P.sketchObj_nonneg i x])
    (fun h0 ↦ hx0 (by rw [hobj_eq, ← h0, zero_div]))
  have hden_ne : matNormSq (P.sketchZ i) (P.sketchGradG i x) ≠ 0 :=
    mt (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff_sketchObj_eq_zero i x).mp hx0
  have hM3_pos : 0 < M3 := by
    change 0 < r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r); rw [← matNormSq_Z_sketchGradG_eq P i hxStar x]
    exact lt_of_le_of_ne (matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchZ i) _) hden_ne.symm
  have hα : P.ssdStepsize i x = M2 / M3 := by
    have h := P.ssdStepsize_eq_ratio_T i hxStar x; dsimp only at h
    rw [h, ite_eq_right hM3_pos.ne']
  refine ⟨hM1_pos, hM3_pos, ?_⟩
  rw [sketchDecayRatio_def, P.sketchObj_ssdStep_eq ω i hxStar x, hα, hobj_eq]
  change (M1 / 2 - (2 * ω - ω ^ 2) * (M2 / M3) / 2 * M2) / (M1 / 2) = _
  field_simp [hM1_pos.ne', hM3_pos.ne']

private lemma sketchDecayRatio_le_inv_sigma (i : Fin q) (hT : P.sketchT i ≠ 0)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (x : Fin n → ℝ) :
    P.sketchDecayRatio ω i x ≤ 1 - (2 * ω - ω ^ 2) / P.sigmaOf i := by
  have ⟨hsig_ge, hsig_pos⟩ := sigmaOf_ge_one_of_ne_zero P i hT
  have hω_nn : 0 ≤ 2 * ω - ω ^ 2 := by nlinarith
  by_cases hx0 : P.sketchObj i x = 0
  · rw [sketchDecayRatio_def, hx0, div_zero, sub_nonneg, div_le_one hsig_pos]
    exact (show 2 * ω - ω ^ 2 ≤ 1 by nlinarith [sq_nonneg (1 - ω)]).trans hsig_ge
  · obtain ⟨xStar, hxStar⟩ := P.consistent
    have ⟨hM1_pos, hM3_pos, hratio_eq⟩ := P.sketchDecayRatio_eq_of_ne_zero ω i hxStar hx0
    set r := P.errTransform x xStar; set M1 := r ⬝ᵥ (P.sketchT i *ᵥ r)
    set M2 := r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r); set M3 := r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)
    have hmu1_pos : 0 < P.mu1PosOf i := by
      rw [mu1PosOf_def, minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)]; exact hT
    have hmu2_pos : 0 < P.mu2Of i :=
      hmu1_pos.trans_le (minPosEigenvalue_le_maxEigenvalueReal (P.posSemidef_sketchT i))
    have hsq := (sketchT_sq_bounds P i r).1
    have hcube := (sketchT_cube_bounds P i r).2
    have hM2_nn : 0 ≤ M2 := (mul_nonneg hmu1_pos.le hM1_pos.le).trans hsq
    have hprod : P.mu1PosOf i * (M1 * M3) ≤ M2 ^ 2 * P.mu2Of i := by
      calc P.mu1PosOf i * (M1 * M3) = (P.mu1PosOf i * M1) * M3 := by ring
        _ ≤ M2 * (P.mu2Of i * M2) := mul_le_mul hsq hcube hM3_pos.le hM2_nn
        _ = M2 ^ 2 * P.mu2Of i := by ring
    have hfrac : (P.sigmaOf i)⁻¹ ≤ M2 ^ 2 / (M1 * M3) := by
      rw [sigmaOf_def, inv_div, div_le_div_iff₀ hmu2_pos (mul_pos hM1_pos hM3_pos)]
      exact hprod
    rw [hratio_eq, div_eq_mul_inv (2 * ω - ω ^ 2)]
    linarith [mul_le_mul_of_nonneg_left hfrac hω_nn]

private lemma sketchDecayRatio_le_four_add_sq (i : Fin q) (hT : P.sketchT i ≠ 0)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (x : Fin n → ℝ) :
    P.sketchDecayRatio ω i x ≤ 1 - 4 * (2 * ω - ω ^ 2) / (4 + P.sigmaOf i ^ 2) := by
  have ⟨hsig_ge, _⟩ := sigmaOf_ge_one_of_ne_zero P i hT
  have hω_nn : 0 ≤ 2 * ω - ω ^ 2 := by nlinarith
  have hden_pos : 0 < 4 + P.sigmaOf i ^ 2 := by positivity
  by_cases hx0 : P.sketchObj i x = 0
  · rw [sketchDecayRatio_def, hx0, div_zero, sub_nonneg, div_le_one hden_pos]
    have hsq1 : 1 ≤ P.sigmaOf i ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - ω)]
  · obtain ⟨xStar, hxStar⟩ := P.consistent
    have ⟨hM1_pos, hM3_pos, hratio_eq⟩ := P.sketchDecayRatio_eq_of_ne_zero ω i hxStar hx0
    set r := P.errTransform x xStar; set M1 := r ⬝ᵥ (P.sketchT i *ᵥ r)
    set M2 := r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r); set M3 := r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)
    have hmu1_pos : 0 < P.mu1PosOf i := by
      rw [mu1PosOf_def, minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)]; exact hT
    have hmom := moment_ratio_psd P i r
    have hmom' : M1 * M3 ≤ (1 + P.sigmaOf i ^ 2 / 4) * M2 ^ 2 :=
      hmom.2.1.trans (mul_le_mul_of_nonneg_right (hmom.2.2 hmu1_pos) (sq_nonneg M2))
    have hfrac : 4 / (4 + P.sigmaOf i ^ 2) ≤ M2 ^ 2 / (M1 * M3) := by
      rw [div_le_div_iff₀ hden_pos (mul_pos hM1_pos hM3_pos)]; linarith
    have hmul := mul_le_mul_of_nonneg_left hfrac hω_nn
    rw [hratio_eq, show 4 * (2 * ω - ω ^ 2) / (4 + P.sigmaOf i ^ 2) =
        (2 * ω - ω ^ 2) * (4 / (4 + P.sigmaOf i ^ 2)) by ring]
    linarith

/-- **Expected sketch decay ratio (`th:ssd3`, PSD case)**:
When `0 < μ_1^+` (so every `T_i ≠ 0`) and `0 < ω < 2`, for any distribution `prob : PMF (Fin q)`,
`E[f_i(ssdStep ω i x) / f_i(x)] ≤ 1 - 4 (2ω - ω^2) / min(4 E[σ_i], 4 + E[σ_i^2])`. -/
theorem expected_sketchDecayRatio_le_psd (hμ1 : 0 < P.globalMu1Pos) {ω : ℝ} (hω0 : 0 < ω)
    (hω2 : ω < 2) (prob : PMF (Fin q)) (x : Fin n → ℝ) :
    ∑ i : Fin q, (prob i).toReal * P.sketchDecayRatio ω i x ≤
      1 - 4 * (2 * ω - ω ^ 2) /
        min (4 * ∑ i : Fin q, (prob i).toReal * P.sigmaOf i)
            (4 + ∑ i : Fin q, (prob i).toReal * P.sigmaOf i ^ 2) := by
  have hq_pos : 0 < q := by
    by_contra hq0; have hq : q = 0 := Nat.eq_zero_of_not_pos hq0
    subst hq; have h1 := PMF.sum_toReal_eq_one prob; simp at h1
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hT : ∀ i : Fin q, P.sketchT i ≠ 0 := P.globalMu1Pos_pos_iff.mp hμ1
  have hsig_pos : ∀ i : Fin q, 0 < P.sigmaOf i := fun i ↦ (sigmaOf_ge_one_of_ne_zero P i (hT i)).2
  have hω_nn : 0 ≤ 2 * ω - ω ^ 2 := by nlinarith
  have hsum_p : ∑ i : Fin q, (prob i).toReal = 1 := PMF.sum_toReal_eq_one prob
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ u ^ (-1 : ℤ)) := convexOn_zpow (-1)
  have h1 : ∑ i : Fin q, (prob i).toReal * P.sketchDecayRatio ω i x ≤
      1 - 4 * (2 * ω - ω ^ 2) / (4 * ∑ i : Fin q, (prob i).toReal * P.sigmaOf i) := by
    have hpt : ∑ i : Fin q, (prob i).toReal * P.sketchDecayRatio ω i x ≤
        1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (prob i).toReal * (P.sigmaOf i)⁻¹ := by
      calc ∑ i : Fin q, (prob i).toReal * P.sketchDecayRatio ω i x
          ≤ ∑ i : Fin q, (prob i).toReal * (1 - (2 * ω - ω ^ 2) * (P.sigmaOf i)⁻¹) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left (P.sketchDecayRatio_le_inv_sigma i (hT i) hω0 hω2 x)
                ENNReal.toReal_nonneg
        _ = 1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (prob i).toReal * (P.sigmaOf i)⁻¹ := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_p]
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hj := hconv.map_sum_le (fun _ _ ↦ ENNReal.toReal_nonneg) hsum_p
      (fun i _ ↦ Set.mem_Ioi.mpr (hsig_pos i))
    simp only [smul_eq_mul, _root_.zpow_neg_one] at hj
    have hj' : (4 * ∑ i : Fin q, (prob i).toReal * P.sigmaOf i)⁻¹ * 4 ≤
        ∑ i : Fin q, (prob i).toReal * (P.sigmaOf i)⁻¹ := by
      rw [mul_inv, mul_comm (4 : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
      exact hj
    have hmul := mul_le_mul_of_nonneg_left hj' hω_nn
    rw [show (2 * ω - ω ^ 2) * ((4 * ∑ i : Fin q, (prob i).toReal * P.sigmaOf i)⁻¹ * 4) =
        4 * (2 * ω - ω ^ 2) / (4 * ∑ i : Fin q, (prob i).toReal * P.sigmaOf i) by ring] at hmul
    linarith
  have h2 : ∑ i : Fin q, (prob i).toReal * P.sketchDecayRatio ω i x ≤
      1 - 4 * (2 * ω - ω ^ 2) / (4 + ∑ i : Fin q, (prob i).toReal * P.sigmaOf i ^ 2) := by
    have hpt : ∑ i : Fin q, (prob i).toReal * P.sketchDecayRatio ω i x ≤
        1 - 4 * (2 * ω - ω ^ 2) * ∑ i : Fin q, (prob i).toReal * (4 + P.sigmaOf i ^ 2)⁻¹ := by
      calc ∑ i : Fin q, (prob i).toReal * P.sketchDecayRatio ω i x
          ≤ ∑ i : Fin q, (prob i).toReal *
              (1 - 4 * (2 * ω - ω ^ 2) * (4 + P.sigmaOf i ^ 2)⁻¹) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left
                (P.sketchDecayRatio_le_four_add_sq i (hT i) hω0 hω2 x) ENNReal.toReal_nonneg
        _ = 1 - 4 * (2 * ω - ω ^ 2) *
              ∑ i : Fin q, (prob i).toReal * (4 + P.sigmaOf i ^ 2)⁻¹ := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_p]
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hj := hconv.map_sum_le (fun _ _ ↦ ENNReal.toReal_nonneg) hsum_p
      (fun i _ ↦ Set.mem_Ioi.mpr (by positivity : 0 < 4 + P.sigmaOf i ^ 2))
    simp only [smul_eq_mul, _root_.zpow_neg_one] at hj
    have heq : ∑ i : Fin q, (prob i).toReal * (4 + P.sigmaOf i ^ 2) =
        4 + ∑ i : Fin q, (prob i).toReal * P.sigmaOf i ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_p, one_mul]
    rw [heq] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (by nlinarith : 0 ≤ 4 * (2 * ω - ω ^ 2))
    rw [← div_eq_mul_inv] at hmul; linarith
  rcases le_total (4 * ∑ i : Fin q, (prob i).toReal * P.sigmaOf i)
      (4 + ∑ i : Fin q, (prob i).toReal * P.sigmaOf i ^ 2) with hmin | hmin
  · rwa [min_eq_left hmin]
  · rwa [min_eq_right hmin]

/-- **Expected sketch decay ratio (`th:ssd3`, `PosDef` case)**:
When `∀ i, (P.sketchT i).PosDef` and `0 < ω < 2`, for any distribution `prob : PMF (Fin q)`,
`E[f_i(ssdStep ω i x) / f_i(x)] ≤ 1 - (2ω - ω^2) E[4 σ_i / (1 + σ_i)^2]`. -/
theorem expected_sketchDecayRatio_le_posDef [NeZero n]
    (hT_pd : ∀ i : Fin q, (P.sketchT i).PosDef) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (prob : PMF (Fin q)) (x : Fin n → ℝ) :
    ∑ i : Fin q, (prob i).toReal * P.sketchDecayRatio ω i x ≤
      1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (prob i).toReal *
        (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2) := by
  have hω_nn : 0 ≤ 2 * ω - ω ^ 2 := by nlinarith
  have hpt : ∀ i : Fin q, P.sketchDecayRatio ω i x ≤
      1 - (2 * ω - ω ^ 2) * (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2) := fun i ↦ by
    have hT_ne := sketchT_ne_zero_of_posDef P i (hT_pd i)
    have ⟨hsig_ge, hsig_pos⟩ := sigmaOf_ge_one_of_ne_zero P i hT_ne
    have hden_pos : 0 < (1 + P.sigmaOf i) ^ 2 := by positivity
    by_cases hx0 : P.sketchObj i x = 0
    · rw [sketchDecayRatio_def, hx0, div_zero, sub_nonneg]
      have h1 : 4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2 ≤ 1 := by
        rw [div_le_one hden_pos]; nlinarith [sq_nonneg (1 - P.sigmaOf i)]
      exact (mul_le_mul (by nlinarith [sq_nonneg (1 - ω)]) h1
        (div_nonneg (by positivity) hden_pos.le) zero_le_one).trans_eq (one_mul 1)
    · obtain ⟨xStar, hxStar⟩ := P.consistent
      have ⟨hM1_pos, hM3_pos, hratio_eq⟩ := P.sketchDecayRatio_eq_of_ne_zero ω i hxStar hx0
      set r := P.errTransform x xStar; set M1 := r ⬝ᵥ (P.sketchT i *ᵥ r)
      set M2 := r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r); set M3 := r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)
      have hmom := moment_ratio_posDef P i (hT_pd i) r
      rw [div_mul_eq_mul_div] at hmom
      have h2 := (le_div_iff₀ (show 0 < 4 * P.sigmaOf i by positivity)).mp hmom
      have hfrac : 4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2 ≤ M2 ^ 2 / (M1 * M3) := by
        rw [div_le_div_iff₀ hden_pos (mul_pos hM1_pos hM3_pos)]; linarith
      rw [hratio_eq]; linarith [mul_le_mul_of_nonneg_left hfrac hω_nn]
  calc ∑ i : Fin q, (prob i).toReal * P.sketchDecayRatio ω i x
      ≤ ∑ i : Fin q, (prob i).toReal *
          (1 - (2 * ω - ω ^ 2) * (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) ENNReal.toReal_nonneg
    _ = 1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (prob i).toReal *
          (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one prob]
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Global expected-objective contraction (tight `^(k+1)` PSD form, `th:ssd3`, part 3)**:
`E[f(x_{k+1})] ≤ (lam2 / 2) * (1 - (2ω - ω^2) lam1 / μ_2)^{k+1} * ‖x₀ - x*‖_G^2`. -/
theorem ssd_expectedObj_contraction_psd_succ {ω lam1 lam2 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (hlam1_nn : 0 ≤ lam1) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (hspec1 : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x)
    (hspec2 : ∀ x : Fin n → ℝ, Inv x →
      2 * P.expectedObj (fun i ↦ (rule x i).toReal) x ≤ lam2 * matNormSq P.G (x - xStar))
    (k : ℕ) :
    let μ := P.ssdTrajLaw ω x₀ rule hrule
    ∫ x, P.expectedObj (fun i ↦ (rule (x (k + 1)) i).toReal) (x (k + 1)) ∂μ ≤
      (lam2 / 2) * (1 - (2 * ω - ω ^ 2) * lam1 / P.globalMu2) ^ (k + 1) *
        matNormSq P.G (x₀ - xStar) := by
  dsimp only; set μ := P.ssdTrajLaw ω x₀ rule hrule
  have hae := P.ae_invariant_ssdTrajLaw ω x₀ rule hrule hInv₀ hInv_step (k + 1)
  have h1 : ∫ x, P.expectedObj (fun i ↦ (rule (x (k + 1)) i).toReal) (x (k + 1)) ∂μ ≤
      (lam2 / 2) * ∫ x, matNormSq P.G (x (k + 1) - xStar) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae
      (P.integrable_eval_ssdTrajLaw ω x₀ rule hrule (k + 1)
        (fun y ↦ P.expectedObj (fun i ↦ (rule y i).toReal) y))
      ((P.integrable_eval_ssdTrajLaw ω x₀ rule hrule (k + 1)
        (fun y ↦ matNormSq P.G (y - xStar))).const_mul (lam2 / 2))
      (hae.mono fun x hx ↦ by linarith [hspec2 (x (k + 1)) hx])
  by_cases hlam2_nn : 0 ≤ lam2
  · have h2 := P.ssd_l2_contraction_psd hω0 hω2 hlam1_nn hμ2 x₀ rule hrule hxStar hInv₀
      hInv_step hspec1 (k + 1)
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  · push Not at hlam2_nn
    have h0_le := hspec2 x₀ hInv₀
    have hf0 : 0 ≤ P.expectedObj (fun i ↦ (rule x₀ i).toReal) x₀ := by
      rw [expectedObj_def]; exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg ENNReal.toReal_nonneg (P.sketchObj_nonneg i x₀)
    have hnorm0 : matNormSq P.G (x₀ - xStar) = 0 := by
      nlinarith [matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef (x₀ - xStar)]
    have hxeq : x₀ = xStar :=
      sub_eq_zero.mp ((matNormSq_eq_zero_iff_of_posDef P.G_posDef _).mp hnorm0)
    have hx₀ : P.A *ᵥ x₀ = P.b := hxeq ▸ hxStar
    have hstep0 : ∀ (x : Fin n → ℝ) (i : Fin q), x = x₀ → P.ssdStep ω i x = x₀ := by
      intro x i hx; rw [hx]
      have hg : P.sketchGradG i x₀ = 0 :=
        (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i x₀).mp
          (by rw [P.sketchObj_def, hx₀, sub_self, matNormSq_zero_vec, mul_zero])
      simp [ssdStep_def, hg]
    have hae0 :=
      P.ae_invariant_ssdTrajLaw ω x₀ rule hrule (Inv := fun y ↦ y = x₀) rfl hstep0 (k + 1)
    have hlhs0 : ∫ x, P.expectedObj (fun i ↦ (rule (x (k + 1)) i).toReal) (x (k + 1)) ∂μ = 0 := by
      have hzero : ∀ᵐ x ∂μ,
          P.expectedObj (fun i ↦ (rule (x (k + 1)) i).toReal) (x (k + 1)) = 0 :=
        hae0.mono fun x hx ↦ by
          rw [hx, expectedObj_def]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [sketchObj_def, hx₀, sub_self, matNormSq_zero_vec, mul_zero, mul_zero]
      rw [integral_congr_ae hzero, integral_zero]
    rw [hlhs0, hnorm0, mul_zero]

/-- **Global expected-objective contraction (literal `^k` PSD form, `th:ssd3`, part 3)**:
`E[f(x_{k+1})] ≤ (lam2 / 2) * (1 - (2ω - ω^2) lam1 / μ_2)^k * ‖x₀ - x*‖_G^2`. -/
theorem ssd_expectedObj_contraction_psd {ω lam1 lam2 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (hlam1_nn : 0 ≤ lam1) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (hspec1 : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x)
    (hspec2 : ∀ x : Fin n → ℝ, Inv x →
      2 * P.expectedObj (fun i ↦ (rule x i).toReal) x ≤ lam2 * matNormSq P.G (x - xStar))
    (k : ℕ) :
    let μ := P.ssdTrajLaw ω x₀ rule hrule
    ∫ x, P.expectedObj (fun i ↦ (rule (x (k + 1)) i).toReal) (x (k + 1)) ∂μ ≤
      (lam2 / 2) * (1 - (2 * ω - ω ^ 2) * lam1 / P.globalMu2) ^ k *
        matNormSq P.G (x₀ - xStar) := by
  dsimp only
  have hsucc := P.ssd_expectedObj_contraction_psd_succ hω0 hω2 hlam1_nn hμ2 x₀ rule hrule hxStar
    hInv₀ hInv_step hspec1 hspec2 k
  dsimp only at hsucc
  by_cases hxeq : x₀ = xStar
  · subst hxeq; simpa [matNormSq_zero_vec] using hsucc
  · have hpos0 : 0 < matNormSq P.G (x₀ - xStar) :=
      matNormSq_pos_of_posDef P.G_posDef (sub_ne_zero.mpr hxeq)
    have hupper0 := two_mul_expectedObj_le_globalMu2 P (fun i ↦ (rule x₀ i).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one (rule x₀)) hxStar x₀
    have hlam1_le : lam1 ≤ P.globalMu2 := by nlinarith [hspec1 x₀ hInv₀]
    have hlam2_nn : 0 ≤ lam2 := by
      have hf0 : 0 ≤ P.expectedObj (fun i ↦ (rule x₀ i).toReal) x₀ := by
        rw [expectedObj_def]; exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg ENNReal.toReal_nonneg (P.sketchObj_nonneg i x₀)
      nlinarith [hspec2 x₀ hInv₀]
    set ρ := 1 - (2 * ω - ω ^ 2) * lam1 / P.globalMu2
    have hρ_nn : 0 ≤ ρ := by
      rw [sub_nonneg, div_le_one hμ2]
      exact (mul_le_mul (by nlinarith [sq_nonneg (1 - ω)]) hlam1_le hlam1_nn zero_le_one).trans_eq
        (one_mul _)
    have hρ_le : ρ ≤ 1 := by
      have hterm : 0 ≤ (2 * ω - ω ^ 2) * lam1 / P.globalMu2 :=
        div_nonneg (mul_nonneg (by nlinarith) hlam1_nn) hμ2.le
      linarith
    have hpow : ρ ^ (k + 1) ≤ ρ ^ k := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ_nn k) hρ_le
    exact hsucc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) hpos0.le)

/-- **Self-referential expected-objective contraction (`th:ssd3`, `PosDef`, no `λ_2` needed)**:
When `∀ i, (P.sketchT i).PosDef`, `Z_i = B` makes every `f_i` equal `f`, yielding
`E[f(x_k)] ≤ (1 - (2ω - ω^2) E[4 σ_i / (1 + σ_i)^2])^k * f(x₀)`. -/
theorem ssd_expectedObj_contraction_posDef_self [NeZero n]
    (hT_pd : ∀ i : Fin q, (P.sketchT i).PosDef) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (x₀ : Fin n → ℝ) (pDist : PMF (Fin q)) (k : ℕ) :
    ∫ x, P.expectedObj (fun i ↦ (pDist i).toReal) (x k)
        ∂(P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const) ≤
      (1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (pDist i).toReal *
          (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2)) ^ k *
        P.expectedObj (fun i ↦ (pDist i).toReal) x₀ := by
  set w : Fin q → ℝ := fun i ↦ (pDist i).toReal
  set ρ := 1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, w i * (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2)
  have hsum_w : ∑ i : Fin q, w i = 1 := PMF.sum_toReal_eq_one pDist
  obtain ⟨xStar, hxStar⟩ := P.consistent
  have hcollapse : ∀ (i : Fin q) (y : Fin n → ℝ), P.sketchObj i y = P.expectedObj w y := by
    intro i y
    have hall : ∀ j : Fin q, P.sketchObj j y = (1 / 2 : ℝ) * matNormSq P.B (y - xStar) := fun j ↦ by
      rw [P.sketchObj_eq_normSq_Z j hxStar y, (P.posDef_sketchT_implies_sketchZ_eq_B j (hT_pd j)).1]
    rw [expectedObj_def, hall i]; simp_rw [hall]; rw [← Finset.sum_mul, hsum_w, one_mul]
  have hρ_nn : 0 ≤ ρ := by
    have hterm : ∀ i : Fin q, 4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2 ≤ 1 := fun i ↦ by
      have hT_ne := sketchT_ne_zero_of_posDef P i (hT_pd i)
      have ⟨_, hsig_pos⟩ := sigmaOf_ge_one_of_ne_zero P i hT_ne
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - P.sigmaOf i)]
    have hterm_nn : ∀ i : Fin q, 0 ≤ 4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2 := fun i ↦ by
      have hT_ne := sketchT_ne_zero_of_posDef P i (hT_pd i)
      have ⟨_, hsig_pos⟩ := sigmaOf_ge_one_of_ne_zero P i hT_ne
      positivity
    have hsum_le : ∑ i : Fin q, w i * (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2) ≤ 1 :=
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i)
        ENNReal.toReal_nonneg).trans_eq (by simp [w, hsum_w])
    have hsum_nn : 0 ≤ ∑ i : Fin q, w i * (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hterm_nn i)
    have hprod := mul_le_mul (by nlinarith [sq_nonneg (1 - ω)] : 2 * ω - ω ^ 2 ≤ 1)
      hsum_le hsum_nn zero_le_one
    linarith
  have hV_nn : ∀ y : Fin n → ℝ, 0 ≤ P.expectedObj w y := fun y ↦ by
    rw [expectedObj_def]; exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg ENNReal.toReal_nonneg (P.sketchObj_nonneg i y)
  have hdecay : ∀ y : Fin n → ℝ,
      ∑ i : Fin q, w i * P.expectedObj w (P.ssdStep ω i y) ≤ ρ * P.expectedObj w y := fun y ↦ by
    by_cases hy0 : P.expectedObj w y = 0
    · have h0 : ∀ i : Fin q, P.ssdStep ω i y = y := fun i ↦ by
        have hfi : P.sketchObj i y = 0 := (hcollapse i y).trans hy0
        simp [ssdStep_def, (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i y).mp hfi]
      simp [h0, hy0]
    · have heq : ∑ i : Fin q, w i * P.expectedObj w (P.ssdStep ω i y) =
          (∑ i : Fin q, w i * P.sketchDecayRatio ω i y) * P.expectedObj w y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfi_ne : P.sketchObj i y ≠ 0 := by rwa [hcollapse i y]
        rw [← hcollapse i (P.ssdStep ω i y), ← hcollapse i y, sketchDecayRatio_def, mul_assoc,
          div_mul_cancel₀ _ hfi_ne]
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (P.expected_sketchDecayRatio_le_posDef hT_pd hω0 hω2 pDist y) (hV_nn y)
  exact P.integral_le_pow_mul_ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
    (Inv := fun _ ↦ True) trivial (fun _ _ _ ↦ trivial)
    (P.expectedObj w) (measurable_expectedObj_const P w) hV_nn ρ hρ_nn (fun y _ ↦ hdecay y) k

/-- **Global expected-objective contraction (`th:ssd3`, `PosDef` case, part 4)**:
When `∀ i, (P.sketchT i).PosDef`,
`E[f(x_k)] ≤ (lam2 / 2) * (1 - (2ω - ω^2) E[4 σ_i / (1 + σ_i)^2])^k * ‖x₀ - x*‖_G^2`. -/
theorem ssd_expectedObj_contraction_posDef [NeZero n]
    (hT_pd : ∀ i : Fin q, (P.sketchT i).PosDef) {ω lam2 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (x₀ : Fin n → ℝ) (pDist : PMF (Fin q)) {xStar : Fin n → ℝ}
    (hspec2 : 2 * P.expectedObj (fun i ↦ (pDist i).toReal) x₀ ≤ lam2 * matNormSq P.G (x₀ - xStar))
    (k : ℕ) :
    ∫ x, P.expectedObj (fun i ↦ (pDist i).toReal) (x k)
        ∂(P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const) ≤
      (lam2 / 2) * (1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (pDist i).toReal *
          (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2)) ^ k *
        matNormSq P.G (x₀ - xStar) := by
  have hself := P.ssd_expectedObj_contraction_posDef_self hT_pd hω0 hω2 x₀ pDist k
  have hsum_w : ∑ i : Fin q, (pDist i).toReal = 1 := PMF.sum_toReal_eq_one pDist
  have hterm : ∀ i : Fin q, 4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2 ≤ 1 := fun i ↦ by
    have hT_ne := sketchT_ne_zero_of_posDef P i (hT_pd i)
    have ⟨_, hsig_pos⟩ := sigmaOf_ge_one_of_ne_zero P i hT_ne
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - P.sigmaOf i)]
  have hterm_nn : ∀ i : Fin q, 0 ≤ 4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2 := fun i ↦ by
    have hT_ne := sketchT_ne_zero_of_posDef P i (hT_pd i)
    have ⟨_, hsig_pos⟩ := sigmaOf_ge_one_of_ne_zero P i hT_ne
    positivity
  have hsum_le : ∑ i : Fin q, (pDist i).toReal * (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2) ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i)
      ENNReal.toReal_nonneg).trans_eq (by simp [hsum_w])
  have hsum_nn : 0 ≤ ∑ i : Fin q, (pDist i).toReal * (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hterm_nn i)
  have hρ_nn : 0 ≤ 1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (pDist i).toReal *
      (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2) := by
    have hprod := mul_le_mul (by nlinarith [sq_nonneg (1 - ω)] : 2 * ω - ω ^ 2 ≤ 1)
      hsum_le hsum_nn zero_le_one
    linarith
  have hobj0 : P.expectedObj (fun i ↦ (pDist i).toReal) x₀ ≤
      (lam2 / 2) * matNormSq P.G (x₀ - xStar) := by linarith
  exact hself.trans ((mul_le_mul_of_nonneg_left hobj0 (pow_nonneg hρ_nn k)).trans_eq (by ring))

/-- **Time-averaged expected objective `O(1/k)` convergence (`l = 0 .. k - 1`)**:
`(1/k) ∑_{l=0}^{k-1} E[f(x_l)] ≤ μ_2 ‖x₀ - x*‖_G^2 / (2 ω k (2 - ω))`. -/
theorem ssd_avg_expectedObj_le {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k,
        ∫ x, P.expectedObj (fun i ↦ (rule (x l) i).toReal) (x l)
          ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * ω * (k : ℝ) * (2 - ω)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h1 : ∑ l ∈ Finset.range k,
      ∫ x, P.expectedObj (fun i ↦ (rule (x l) i).toReal) (x l)
        ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * (2 * ω - ω ^ 2)) := by
    rw [le_div_iff₀ (show 0 < 2 * (2 * ω - ω ^ 2) by nlinarith)]
    have hmul := mul_le_mul_of_nonneg_left
      (P.ssd_sum_expectedObj_le hω0 hω2 hμ2 x₀ rule hrule hxStar k) hμ2.le
    rw [← mul_assoc, mul_div_cancel₀ _ hμ2.ne'] at hmul; linarith
  calc (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k,
        ∫ x, P.expectedObj (fun i ↦ (rule (x l) i).toReal) (x l)
          ∂(P.ssdTrajLaw ω x₀ rule hrule)
      ≤ (k : ℝ)⁻¹ * (P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * (2 * ω - ω ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk_pos.le)
    _ = P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * ω * (k : ℝ) * (2 - ω)) := by
        rw [inv_mul_eq_div, div_div]; ring_nf

/-- **Shifted time-averaged expected objective `O(1/k)` convergence (`l = 1 .. k`)**:
`(1/k) ∑_{l=0}^{k-1} E[f(x_{l+1})] ≤ μ_2 ‖x₀ - x*‖_G^2 / (2 ω k (2 - ω))`. -/
theorem ssd_avg_expectedObj_succ_le {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k,
        ∫ x, P.expectedObj (fun i ↦ (rule (x (l + 1)) i).toReal) (x (l + 1))
          ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * ω * (k : ℝ) * (2 - ω)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h1 : ∑ l ∈ Finset.range k,
      ∫ x, P.expectedObj (fun i ↦ (rule (x (l + 1)) i).toReal) (x (l + 1))
        ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * (2 * ω - ω ^ 2)) := by
    rw [le_div_iff₀ (show 0 < 2 * (2 * ω - ω ^ 2) by nlinarith)]
    have hmul := mul_le_mul_of_nonneg_left
      (P.ssd_sum_expectedObj_succ_le hω0 hω2 hμ2 x₀ rule hrule hxStar k) hμ2.le
    rw [← mul_assoc, mul_div_cancel₀ _ hμ2.ne'] at hmul; linarith
  calc (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k,
        ∫ x, P.expectedObj (fun i ↦ (rule (x (l + 1)) i).toReal) (x (l + 1))
          ∂(P.ssdTrajLaw ω x₀ rule hrule)
      ≤ (k : ℝ)⁻¹ * (P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * (2 * ω - ω ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk_pos.le)
    _ = P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * ω * (k : ℝ) * (2 - ω)) := by
        rw [inv_mul_eq_div, div_div]; ring_nf

/-- Global convexity of `P.expectedObj p` on `ℝ^n` for any nonnegative weight vector `p`. -/
theorem convexOn_expectedObj_pmf {p : Fin q → ℝ} (hp : ∀ i : Fin q, 0 ≤ p i) :
    ConvexOn ℝ Set.univ (P.expectedObj p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [P.expectedObj_eq_normSq_H p, smul_eq_mul]
  have hH_psd := P.posSemidef_expectedH hp
  have hH_symm := hH_psd.isHermitian.isSymm
  have hres : P.A *ᵥ (a • x + b • y) - P.b = a • (P.A *ᵥ x - P.b) + b • (P.A *ᵥ y - P.b) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc a • (P.A *ᵥ x) + b • (P.A *ᵥ y) - P.b
        = a • (P.A *ᵥ x) + b • (P.A *ᵥ y) - (a + b) • P.b := by rw [hab, one_smul]
      _ = a • (P.A *ᵥ x - P.b) + b • (P.A *ᵥ y - P.b) := by simp only [add_smul, smul_sub]; abel
  set u := P.A *ᵥ x - P.b; set v := P.A *ᵥ y - P.b
  have hnn : 0 ≤ (a * b) * matNormSq (P.expectedH p) (u - v) :=
    mul_nonneg (mul_nonneg ha hb) (matNormSq_nonneg_of_posSemidef hH_psd (u - v))
  have hcomb : matNormSq (P.expectedH p) (a • u + b • v) =
      a ^ 2 * matNormSq (P.expectedH p) u + 2 * a * b * matInner (P.expectedH p) u v +
        b ^ 2 * matNormSq (P.expectedH p) v := by
    rw [matNormSq_add hH_symm, matNormSq_smul, matNormSq_smul]
    have hi : matInner (P.expectedH p) (a • u) (b • v) = a * b * matInner (P.expectedH p) u v := by
      rw [matInner_def, matInner_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]; ring
    rw [hi]; ring
  have hsub := matNormSq_sub hH_symm u v
  have ha2 : a = a ^ 2 + a * b := by calc a = a * (a + b) := by rw [hab, mul_one]
    _ = a ^ 2 + a * b := by ring
  have hb2 : b = a * b + b ^ 2 := by calc b = b * (a + b) := by rw [hab, mul_one]
    _ = a * b + b ^ 2 := by ring
  rw [hres, hcomb]
  have hid : a * ((1 / 2 : ℝ) * matNormSq (P.expectedH p) u) +
      b * ((1 / 2 : ℝ) * matNormSq (P.expectedH p) v) -
      (1 / 2 : ℝ) * (a ^ 2 * matNormSq (P.expectedH p) u +
        2 * a * b * matInner (P.expectedH p) u v + b ^ 2 * matNormSq (P.expectedH p) v) =
      (1 / 2 : ℝ) * ((a * b) * matNormSq (P.expectedH p) (u - v)) := by
    rw [hsub]
    calc a * ((1 / 2 : ℝ) * matNormSq (P.expectedH p) u) +
          b * ((1 / 2 : ℝ) * matNormSq (P.expectedH p) v) -
          (1 / 2 : ℝ) * (a ^ 2 * matNormSq (P.expectedH p) u +
            2 * a * b * matInner (P.expectedH p) u v + b ^ 2 * matNormSq (P.expectedH p) v)
        = (a ^ 2 + a * b) * ((1 / 2 : ℝ) * matNormSq (P.expectedH p) u) +
          (a * b + b ^ 2) * ((1 / 2 : ℝ) * matNormSq (P.expectedH p) v) -
          (1 / 2 : ℝ) * (a ^ 2 * matNormSq (P.expectedH p) u +
            2 * a * b * matInner (P.expectedH p) u v + b ^ 2 * matNormSq (P.expectedH p) v) := by
          rw [← ha2, ← hb2]
      _ = _ := by ring
  linarith

/-- **Zero-indexed Cesàro expected-objective `O(1/k)` convergence (`th:ssd3`, part 5)**:
Under convexity of `x ↦ f(x)` (automatic for state-independent rules via `convexOn_expectedObj_pmf`
and for greedy sketching), `E[f(cesaroAvg0 x k)] ≤ μ_2 ‖x₀ - x*‖_G^2 / (2 ω k (2 - ω))`. -/
theorem ssd_cesaroAvg0_expectedObj_le {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {k : ℕ} (hk : 1 ≤ k)
    (hconv : ConvexOn ℝ Set.univ (fun y ↦ P.expectedObj (fun i ↦ (rule y i).toReal) y)) :
    ∫ x, P.expectedObj (fun i ↦ (rule (cesaroAvg0 x k) i).toReal) (cesaroAvg0 x k)
        ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * ω * (k : ℝ) * (2 - ω)) := by
  set μ := P.ssdTrajLaw ω x₀ rule hrule
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hsum_w : ∑ _ ∈ Finset.range k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  have hpt : ∀ x : ℕ → Fin n → ℝ,
      P.expectedObj (fun i ↦ (rule (cesaroAvg0 x k) i).toReal) (cesaroAvg0 x k) ≤
        (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k,
          P.expectedObj (fun i ↦ (rule (x l) i).toReal) (x l) := fun x ↦ by
    have hj := hconv.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hk_pos.le) hsum_w
      (fun _ _ ↦ Set.mem_univ _) (p := fun l ↦ x l)
    simpa only [← Finset.smul_sum, ← cesaroAvg0_def, smul_eq_mul, ← Finset.mul_sum] using hj
  have hint_l : ∀ l : ℕ, Integrable (fun x : ℕ → Fin n → ℝ ↦
      P.expectedObj (fun i ↦ (rule (x l) i).toReal) (x l)) μ := fun l ↦
    P.integrable_eval_ssdTrajLaw ω x₀ rule hrule l
      (fun y ↦ P.expectedObj (fun i ↦ (rule y i).toReal) y)
  have hint_avg : Integrable (fun x : ℕ → Fin n → ℝ ↦
      P.expectedObj (fun i ↦ (rule (cesaroAvg0 x k) i).toReal) (cesaroAvg0 x k)) μ :=
    P.integrable_cesaroAvg0_ssdTrajLaw ω x₀ rule hrule k
      (fun y ↦ P.expectedObj (fun i ↦ (rule y i).toReal) y)
  have hint_mono := integral_mono hint_avg ((integrable_finsetSum (Finset.range k)
    fun l _ ↦ hint_l l).const_mul (k : ℝ)⁻¹) hpt
  rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hint_l l] at hint_mono
  exact hint_mono.trans (P.ssd_avg_expectedObj_le hω0 hω2 hμ2 x₀ rule hrule hxStar hk)

/-- **One-indexed Cesàro expected-objective `O(1/k)` convergence (`th:ssd3`, part 5)**:
Under convexity of `x ↦ f(x)`, `E[f(cesaroAvg1 x k)] ≤ μ_2 ‖x₀ - x*‖_G^2 / (2 ω k (2 - ω))`. -/
theorem ssd_cesaroAvg1_expectedObj_le {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {k : ℕ} (hk : 1 ≤ k)
    (hconv : ConvexOn ℝ Set.univ (fun y ↦ P.expectedObj (fun i ↦ (rule y i).toReal) y)) :
    ∫ x, P.expectedObj (fun i ↦ (rule (cesaroAvg1 x k) i).toReal) (cesaroAvg1 x k)
        ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (2 * ω * (k : ℝ) * (2 - ω)) := by
  set μ := P.ssdTrajLaw ω x₀ rule hrule
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hsum_w : ∑ _ ∈ Finset.range k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  have hpt : ∀ x : ℕ → Fin n → ℝ,
      P.expectedObj (fun i ↦ (rule (cesaroAvg1 x k) i).toReal) (cesaroAvg1 x k) ≤
        (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k,
          P.expectedObj (fun i ↦ (rule (x (l + 1)) i).toReal) (x (l + 1)) := fun x ↦ by
    have hj := hconv.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hk_pos.le) hsum_w
      (fun _ _ ↦ Set.mem_univ _) (p := fun l ↦ x (l + 1))
    simpa only [← Finset.smul_sum, ← cesaroAvg1_def, smul_eq_mul, ← Finset.mul_sum] using hj
  have hint_l : ∀ l : ℕ, Integrable (fun x : ℕ → Fin n → ℝ ↦
      P.expectedObj (fun i ↦ (rule (x (l + 1)) i).toReal) (x (l + 1))) μ := fun l ↦
    P.integrable_eval_ssdTrajLaw ω x₀ rule hrule (l + 1)
      (fun y ↦ P.expectedObj (fun i ↦ (rule y i).toReal) y)
  have hint_avg : Integrable (fun x : ℕ → Fin n → ℝ ↦
      P.expectedObj (fun i ↦ (rule (cesaroAvg1 x k) i).toReal) (cesaroAvg1 x k)) μ :=
    P.integrable_cesaroAvg1_ssdTrajLaw ω x₀ rule hrule k
      (fun y ↦ P.expectedObj (fun i ↦ (rule y i).toReal) y)
  have hint_mono := integral_mono hint_avg ((integrable_finsetSum (Finset.range k)
    fun l _ ↦ hint_l l).const_mul (k : ℝ)⁻¹) hpt
  rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hint_l l] at hint_mono
  exact hint_mono.trans (P.ssd_avg_expectedObj_succ_le hω0 hω2 hμ2 x₀ rule hrule hxStar hk)

end SketchProblem

end ObjectiveDecayTheorems

end Papers.arxiv_2012_13087
