/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06782.DualAveraging
public import Papers.arxiv_2006_06782.GrowthConvergence
public import Papers.arxiv_2006_06782.SuffixAveraging

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Implicit Accelerated Dual Averaging (iDAM+): Robustness, Growth Rate, and Tail Averaging

Formalization of iDAM+ (`arXiv:2006.06782v4`, Sections 4.2, 5, and Appendix C / Lemma 9.1),
including:
- **Lemma 9.1**: pathwise one-step gap inequality (`iadaGap_step_le`) and base step
  (`iadaGap_one_le`).
- **Theorem 4.2**: stochastic robustness (`iada_hasRobustConvergence`) and deterministic
  accelerated rate (`iada_deterministic_accelerated_rate`), with non-vacuity witness
  `exists_nontrivial_iada_hasRobustConvergence`.
- **Corollary 4.2**: accelerated convergence under the growth condition for `δ ∈ [0, 1)`
  (`iada_cor_growth_rate`).
- **Theorem 5.2**: horizon-free tail averaging (`iadaScheduleWeight_horizonFree`,
  `iada_v4_recurrence`, `iada_tail_averaging_nonasymptotic`, `iada_tail_averaging`,
  `iada_tail_averaging_noiseless`).
-/

public section
noncomputable section
open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2006_06782

local notation "WS" => adaWeightSum
local notation "MD" => adaModulus
local notation "CG" => adaConjGrad
local notation "DP" => adaDualPoint
local notation "SG" => adaStochGap
local notation "IC" => Finset.Icc
private lemma memI {p q j : ℕ} (hp : p ≤ j) (hq : j ≤ q) : j ∈ IC p q :=
  Finset.mem_Icc.mpr ⟨hp, hq⟩
private lemma iccR {p q r j : ℕ} (h : q ≤ r) (hj : j ∈ IC p q) : j ∈ IC p r :=
  Finset.Icc_subset_Icc_right h hj
private lemma iccB {p q j : ℕ} (hj : j ∈ IC p q) : p ≤ j ∧ j ≤ q := Finset.mem_Icc.mp hj
section StepDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Primal iterate update `y_k = (A_{k - 1} / A_k) • y_{k - 1} + (a_k / A_k) • ∇φ_k^\star(z_k)`. -/
def iadaYStep (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E) (x y z : ℕ → E) (k : ℕ) : E :=
  (WS a (k - 1) / WS a k) • y (k - 1) + (a k / WS a k) • CG m m0 a x0 x k (z k)
theorem iadaYStep_def (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E) (x y z : ℕ → E) (k : ℕ) :
    iadaYStep m m0 a x0 x y z k = (adaWeightSum a (k - 1) / adaWeightSum a k) • y (k - 1) +
      (a k / adaWeightSum a k) • adaConjGrad m m0 a x0 x k (z k) := by rfl
@[simp, grind =] theorem iadaYStep_apply (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E) (x y z : ℕ → E) (k : ℕ) :
    iadaYStep m m0 a x0 x y z k = (adaWeightSum a (k - 1) / adaWeightSum a k) • y (k - 1) +
      (a k / adaWeightSum a k) • adaConjGrad m m0 a x0 x k (z k) := by rfl
/-- Exact affine difference `∇φ_k^\star(z_1) - ∇φ_k^\star(z_2) = M_k⁻¹ • (z_1 - z_2)`. -/
theorem adaConjGrad_sub_eq (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E) (x : ℕ → E) (k : ℕ) (z₁ z₂ : E) :
    adaConjGrad m m0 a x0 x k z₁ - adaConjGrad m m0 a x0 x k z₂ =
      (adaModulus m m0 a k)⁻¹ • (z₁ - z₂) := by
  rw [adaConjGrad_apply, adaConjGrad_apply, ← adaModulus_apply, ← smul_sub]; congr 1; abel
/-- Exact iADA primal–query step difference along `x_k` and `y_k = iadaYStep`. -/
theorem iadaYStep_sub_eq {m m0 : ℝ} {a : ℕ → ℝ} {x0 ω : E} {x y z : ℕ → E} {k : ℕ}
    (hx : x k = (adaWeightSum a (k - 1) / adaWeightSum a k) • y (k - 1) +
      (a k / adaWeightSum a k) • adaConjGrad m m0 a x0 x k (z (k - 1)))
    (hy : y k = iadaYStep m m0 a x0 x y z k) (hz : z k = z (k - 1) - a k • ω) :
    y k - x k = (a k / adaWeightSum a k) • (adaConjGrad m m0 a x0 x k (z k) -
        adaConjGrad m m0 a x0 x k (z (k - 1))) ∧
      y k - x k = -((a k) ^ 2 / (adaWeightSum a k * adaModulus m m0 a k)) • ω := by
  have hd : y k - x k = (a k / WS a k) • (CG m m0 a x0 x k (z k) - CG m m0 a x0 x k (z (k - 1))) :=
    by rw [hy, hx, iadaYStep_apply, smul_sub]; abel
  refine ⟨hd, ?_⟩; rw [hd, adaConjGrad_sub_eq, show z k - z (k - 1) = -(a k • ω) by rw [hz]; abel,
    smul_neg, smul_smul, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
/-- Repaired primal-regularizer conjugate-gradient barycenter recursion (`\eqref{eq:phik}`). -/
theorem adaConjGrad_step_eq {m m0 : ℝ} {a : ℕ → ℝ} (x0 : E) (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k)
    (hMk : adaModulus m m0 a k ≠ 0) (hMk1 : adaModulus m m0 a (k - 1) ≠ 0) (z : E) :
    adaConjGrad m m0 a x0 x k z = (adaModulus m m0 a (k - 1) / adaModulus m m0 a k) •
      adaConjGrad m m0 a x0 x (k - 1) z + (a k * m / adaModulus m m0 a k) • x k := by
  have hm : MD m m0 a k • ((MD m m0 a (k - 1) / MD m m0 a k) • CG m m0 a x0 x (k - 1) z +
      (a k * m / MD m m0 a k) • x k) = z + ∑ i ∈ IC 1 k, (a i * m) • x i + m0 • x0 := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hMk, adaConjGrad_apply, ← adaModulus_apply,
      smul_inv_smul₀ hMk1, smul_smul, mul_div_cancel₀ _ hMk, show ∑ i ∈ IC 1 k, (a i * m) • x i =
        ∑ i ∈ IC 1 (k - 1), (a i * m) • x i + (a k * m) • x k by
        rw [show k = k - 1 + 1 by omega, Finset.sum_Icc_succ_top (by omega)]; rfl]; abel
  rw [adaConjGrad_apply, ← adaModulus_apply, ← hm, inv_smul_smul₀ hMk]
end StepDefs
/-- Repaired iADA gradient-norm margin for `m_0 = 0`. -/
def iadaMargin (m L : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (m / 2 - (a k / WS a k) ^ 2 * L / 2) * (a k / WS a k) ^ 2 / m ^ 2
theorem iadaMargin_def (m L : ℝ) (a : ℕ → ℝ) (k : ℕ) : iadaMargin m L a k =
    (m / 2 - (a k / adaWeightSum a k) ^ 2 * L / 2) * (a k / adaWeightSum a k) ^ 2 / m ^ 2 := by rfl
@[simp, grind =] theorem iadaMargin_apply (m L : ℝ) (a : ℕ → ℝ) (k : ℕ) : iadaMargin m L a k =
    (m / 2 - (a k / adaWeightSum a k) ^ 2 * L / 2) * (a k / adaWeightSum a k) ^ 2 / m ^ 2 := by rfl
/-- Repaired iADA noise-variance sensitivity for `m_0 = 0`. -/
def iadaNoiseSens (m L : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (a k / WS a k) ^ 2 / m - (m / 2 - (a k / WS a k) ^ 2 * L / 2) * (a k / WS a k) ^ 2 / m ^ 2
theorem iadaNoiseSens_def (m L : ℝ) (a : ℕ → ℝ) (k : ℕ) : iadaNoiseSens m L a k =
    (a k / adaWeightSum a k) ^ 2 / m - (m / 2 - (a k / adaWeightSum a k) ^ 2 * L / 2) *
      (a k / adaWeightSum a k) ^ 2 / m ^ 2 := by rfl
@[simp, grind =] theorem iadaNoiseSens_apply (m L : ℝ) (a : ℕ → ℝ) (k : ℕ) : iadaNoiseSens m L a k =
    (a k / adaWeightSum a k) ^ 2 / m - (m / 2 - (a k / adaWeightSum a k) ^ 2 * L / 2) *
      (a k / adaWeightSum a k) ^ 2 / m ^ 2 := by rfl
/-- Accelerated contraction rate `√(m * (1 - δ) / (L * (1 + δ)))` (`\eqref{eq:rate-ADA-iADA}`). -/
def iadaGrowthRate (m L δ : ℝ) : ℝ := Real.sqrt (m * (1 - δ) / (L * (1 + δ)))
theorem iadaGrowthRate_def (m L δ : ℝ) :
    iadaGrowthRate m L δ = Real.sqrt (m * (1 - δ) / (L * (1 + δ))) := by rfl
@[simp, grind =] theorem iadaGrowthRate_apply (m L δ : ℝ) :
    iadaGrowthRate m L δ = Real.sqrt (m * (1 - δ) / (L * (1 + δ))) := by rfl
section PathwiseGap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma iada_breg_eq {m m0 : ℝ} {g : E → E} {a : ℕ → ℝ} {x_star x0 : E} {x ξ : ℕ → E}
    {k : ℕ} (hk : 1 ≤ k) (hak : 0 ≤ a k) (hMk : 0 < MD m m0 a k) :
    let z := DP a g x ξ; let v := CG m m0 a x0 x k (z k)
    convexConj (adaReg m m0 a x0 x k) (z (k - 1)) - convexConj (adaReg m m0 a x0 x k) (z k) -
        a k * ⟪ξ k, x_star⟫_ℝ - a k * ⟪g (x k), x k⟫_ℝ =
      a k * ⟪g (x k), v - x k⟫_ℝ + (a k) ^ 2 / (2 * MD m m0 a k) * ‖g (x k) + ξ k‖ ^ 2 -
        a k * ⟪ξ k, x_star - v⟫_ℝ := by
  intro z v; have hb := bregmanDivergence_convexConj_adaReg x0 x hMk (z (k - 1)) (z k)
  have hdz : z (k - 1) - z k = a k • (g (x k) + ξ k) := by
    dsimp only [z]; rw [adaDualPoint_eq_sub_of_one_le a g x ξ hk]; abel
  rw [bregmanDivergence_eq_of_hasFDerivAt (hasFDerivAt_convexConj_adaReg x0 x hMk (z k)),
    innerSL_apply_apply, hdz,
    norm_smul, Real.norm_of_nonneg hak, mul_pow, real_inner_smul_right, real_inner_comm,
    inner_add_left] at hb; dsimp only [v]; rw [inner_sub_right, inner_sub_right]
  linarith [hb, show (a k) ^ 2 * ‖g (x k) + ξ k‖ ^ 2 / (2 * MD m m0 a k) =
    (a k) ^ 2 / (2 * MD m m0 a k) * ‖g (x k) + ξ k‖ ^ 2 by ring]
/-- Pathwise iADA lower-bound step inequality (`\eqref{eq:lb-iADA}`, `2 ≤ k`). -/
theorem iadaLowerBound_step_ge {m m0 : ℝ} (f : E → ℝ) (g : E → E) {a : ℕ → ℝ} (x_star x0 : E)
    (x ξ : ℕ → E) {k : ℕ} (hk : 2 ≤ k) (hm : 0 ≤ m) (hAk1 : 0 < adaWeightSum a (k - 1))
    (hak : 0 ≤ a k) (hMk1 : 0 < adaModulus m m0 a (k - 1)) (hMk : 0 < adaModulus m m0 a k) :
    a k * f (x k) + a k * ⟪g (x k), adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ k) - x k⟫_ℝ +
        (a k) ^ 2 / (2 * adaModulus m m0 a k) * ‖g (x k) + ξ k‖ ^ 2 -
        a k * ⟪ξ k, x_star - adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ k)⟫_ℝ ≤
      adaWeightSum a k * adaLowerBound m m0 f g a x_star x0 x ξ k -
        adaWeightSum a (k - 1) * adaLowerBound m m0 f g a x_star x0 x ξ (k - 1) := by
  have hAk : 0 < WS a k := by rw [adaWeightSum_eq_add_of_one_le a (by omega)]; linarith
  linarith [mul_adaLowerBound_sub_pred (m := m) (m0 := m0) f g x_star x0 x ξ hk hAk.ne' hAk1.ne',
    convexConj_adaReg_le_pred x0 x (by omega) (mul_nonneg hak hm) hMk1 (DP a g x ξ (k - 1)),
    iada_breg_eq (g := g) (x_star := x_star) (x0 := x0) (x := x) (ξ := ξ) (by omega) hak hMk]
private lemma iada_sm_comb {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {a : ℕ → ℝ} {x0 : E} {x y ξ : ℕ → E}
    {k : ℕ} (hk : 1 ≤ k) (hsm : TauCeti.HasLipschitzGrad L f g) (hAk : 0 < WS a k)
    (hMk : 0 < MD m m0 a k) (hx : x k = (WS a (k - 1) / WS a k) • y (k - 1) + (a k / WS a k) •
      CG m m0 a x0 x k (DP a g x ξ (k - 1))) (hy : y k = iadaYStep m m0 a x0 x y (DP a g x ξ) k) :
    let z := DP a g x ξ; let M := MD m m0 a k
    WS a k * (f (y k) - f (x k)) + a k * ⟪g (x k), CG m m0 a x0 x k (z (k - 1)) - x k⟫_ℝ - a k *
      ⟪g (x k), CG m m0 a x0 x k (z k) - x k⟫_ℝ - (a k) ^ 2 / (2 * M) * ‖g (x k) + ξ k‖ ^ 2 ≤
      ((a k) ^ 2 * L / (2 * WS a k) - M / 2) * ((a k) ^ 2 / M ^ 2) * ‖g (x k) + ξ k‖ ^ 2 := by
  intro z M; obtain ⟨hy1, hy2⟩ := iadaYStep_sub_eq hx hy (adaDualPoint_eq_sub_of_one_le a g x ξ hk)
  have hin : a k * ⟪g (x k), CG m m0 a x0 x k (z (k - 1)) - x k⟫_ℝ - a k * ⟪g (x k), CG m m0 a x0
      x k (z k) - x k⟫_ℝ = -(WS a k * ⟪g (x k), y k - x k⟫_ℝ) := by
    dsimp only [z]; rw [hy1, real_inner_smul_right, ← mul_assoc, mul_div_cancel₀ _ hAk.ne',
      inner_sub_right, inner_sub_right, inner_sub_right]; ring
  have hq : WS a k * (L / 2 * ‖y k - x k‖ ^ 2) - (a k) ^ 2 / (2 * M) * ‖g (x k) + ξ k‖ ^ 2 =
      ((a k) ^ 2 * L / (2 * WS a k) - M / 2) * ((a k) ^ 2 / M ^ 2) * ‖g (x k) + ξ k‖ ^ 2 := by
    dsimp only [M]; rw [hy2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    field_simp [hAk.ne', hMk.ne']
  linarith [mul_le_mul_of_nonneg_left (hsm.apply_le_add_inner_add_div_norm_sq (x k) (y k)) hAk.le]
/-- Base `k = 1` pathwise iADA gap inequality for `A_1 * G_1`. -/
theorem iadaGap_one_le {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {a : ℕ → ℝ} (x_star x0 : E)
    {x y ξ : ℕ → E} (hm : 0 ≤ m) (hm0 : 0 ≤ m0) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (ha1 : 0 < a 1) (hM1 : 0 < adaModulus m m0 a 1)
    (hx1 : x 1 = (adaWeightSum a 0 / adaWeightSum a 1) • y 0 +
      (a 1 / adaWeightSum a 1) • adaConjGrad m m0 a x0 x 1 (adaDualPoint a g x ξ 0))
    (hy1 : y 1 = iadaYStep m m0 a x0 x y (adaDualPoint a g x ξ) 1) :
    adaWeightSum a 1 * adaGap m m0 f g a x_star x0 x y ξ 1 ≤ (m0 / 2) * ‖x_star - x0‖ ^ 2 +
      ((a 1) ^ 2 * L / (2 * adaWeightSum a 1) - adaModulus m m0 a 1 / 2) *
        ((a 1) ^ 2 / (adaModulus m m0 a 1) ^ 2) * ‖g (x 1) + ξ 1‖ ^ 2 +
      a 1 * ⟪ξ 1, x_star - adaConjGrad m m0 a x0 x 1 (adaDualPoint a g x ξ 1)⟫_ℝ := by
  have hA1 : 0 < WS a 1 := by simpa using ha1
  have hub := adaUpperBound_step_le (Nat.le_refl 1) (strongConvexOn_convexOn hf hm)
    hsmooth.hasFDerivAt (by rw [Nat.sub_self, adaWeightSum_zero]) hA1.ne' hx1
  have hlb := mul_adaLowerBound_one (m := m) (m0 := m0) f g x_star x0 x ξ ha1.ne'
  have hmn := (convexConj_adaReg_zero_at_zero hm0 a x0 x).2 (mul_nonneg ha1.le hm)
  have hb := iada_breg_eq (g := g) (x_star := x_star) (x0 := x0) (x := x) (ξ := ξ) le_rfl ha1.le hM1
  have hc := iada_sm_comb le_rfl hsmooth hA1 hM1 hx1 hy1
  simp only [Nat.sub_self, adaWeightSum_zero, zero_mul, sub_zero, adaDualPoint_zero] at *
  rw [adaGap_apply, mul_sub]; linarith
/-- Pathwise one-step iADA gap inequality (`\eqref{eq:up-iDAA}`, `main.tex` line 1140, `2 ≤ k`). -/
theorem iadaGap_step_le {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {a : ℕ → ℝ} (x_star x0 : E)
    {x y ξ : ℕ → E} {k : ℕ} (hk : 2 ≤ k) (hm : 0 ≤ m) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hAk1 : 0 < adaWeightSum a (k - 1))
    (hak : 0 ≤ a k) (hMk1 : 0 < adaModulus m m0 a (k - 1)) (hMk : 0 < adaModulus m m0 a k)
    (hx : x k = (adaWeightSum a (k - 1) / adaWeightSum a k) • y (k - 1) +
      (a k / adaWeightSum a k) • adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ (k - 1)))
    (hy : y k = iadaYStep m m0 a x0 x y (adaDualPoint a g x ξ) k) :
    adaWeightSum a k * adaGap m m0 f g a x_star x0 x y ξ k -
        adaWeightSum a (k - 1) * adaGap m m0 f g a x_star x0 x y ξ (k - 1) ≤
      ((a k) ^ 2 * L / (2 * adaWeightSum a k) - adaModulus m m0 a k / 2) *
          ((a k) ^ 2 / (adaModulus m m0 a k) ^ 2) * ‖g (x k) + ξ k‖ ^ 2 +
        a k * ⟪ξ k, x_star - adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ k)⟫_ℝ := by
  have hAk : 0 < WS a k := by rw [adaWeightSum_eq_add_of_one_le a (by omega)]; linarith
  have hub := adaUpperBound_step_le (by omega) (strongConvexOn_convexOn hf hm)
    hsmooth.hasFDerivAt hAk1.le hAk.ne' hx
  have hlb := iadaLowerBound_step_ge (m := m) (m0 := m0) f g x_star x0 x ξ hk hm hAk1 hak hMk1 hMk
  have hc := iada_sm_comb (by omega) hsmooth hAk hMk hx hy
  dsimp only at hc; rw [adaGap_apply, adaGap_apply]; linarith
end PathwiseGap
private lemma iada_pos_wts {m : ℝ} (hm : 0 < m) {a : ℕ → ℝ} {K : ℕ} (ha1 : 0 < a 1)
    (ha : ∀ j ∈ IC 1 K, 0 < a j) : (∀ j ∈ IC 1 K, 0 < WS a j) ∧ (∀ j ∈ IC 1 K, 0 < MD m 0 a j) ∧
      (∀ j ∈ IC 2 K, WS a j * MD m 0 a j - (a j) ^ 2 * m ≠ 0) :=
  let hA := fun j (hj : j ∈ IC 1 K) ↦ adaWeightSum_pos (iccB hj).1 ha1 fun i hi ↦
    (ha i (iccR (iccB hj).2 hi)).le
  ⟨hA, fun j hj ↦ by rw [adaModulus_apply, add_zero]; exact mul_pos (hA j hj) hm, fun j hj ↦
    ((adaImplicitDenom_eq_and_pos m 0 a j).2.1 (iccB hj).1 ha1 (fun i hi ↦
      (ha i (iccR (iccB hj).2 hi)).le) hm le_rfl).ne'⟩
private lemma adaSched_props {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let a := adaScheduleWeight (fun _ ↦ r)
    (∀ n, a (n + 2) / WS a (n + 2) = r) ∧ 0 < a 1 ∧ (∀ j ≥ 1, 0 < a j) ∧ (∀ j ≥ 1, 0 < WS a j) := by
  intro a; have hap : ∀ j ≥ 1, 0 < a j := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | _; · simp [a]
    · simpa [a, show j - 2 + 2 = j by omega] using adaScheduleWeight_pos (r := fun _ ↦ r)
        (n := j - 2) fun _ _ ↦ ⟨hr0, hr1⟩
  exact ⟨fun _ ↦ adaScheduleWeight_div_adaWeightSum fun _ _ ↦ hr1.ne, hap 1 le_rfl, hap,
    fun j hj ↦ adaWeightSum_pos hj (hap 1 le_rfl) fun i hi ↦ (hap i (iccB hi).1).le⟩
private lemma iada_ratio_sub {a : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hAne : WS a k ≠ 0) :
    WS a (k - 1) / WS a k = 1 - a k / WS a k := by
  have := adaWeightSum_eq_add_of_one_le a hk; rw [div_eq_iff hAne, sub_mul, one_mul,
    div_mul_cancel₀ _ hAne]; linarith
section StochasticRegularity
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ} {m L m0 : ℝ} {f : E → ℝ} {g : E → E}
  {x_star x0 : E} {a : ℕ → ℝ} {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
section StochasticIterates
variable {k : ℕ} (hm : 0 ≤ m) (hf : StrongConvexOn univ m f)
  (hsmooth : TauCeti.HasLipschitzGrad L f g)
  (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
  (hx1_mem : MemLp (x 1) 2 μ) (hx_step : ∀ j ∈ Finset.Icc 2 k, ∀ s, x j s =
    (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s + (a j / adaWeightSum a j) •
      adaConjGrad m m0 a x0 (fun i ↦ x i s) j (adaDualPoint a g (fun i ↦ x i s)
        (fun i ↦ ε i (x i s) s) (j - 1))) (hy_step : ∀ j ∈ Finset.Icc 1 k, ∀ s, y j s =
    iadaYStep m m0 a x0 (fun i ↦ x i s) (fun i ↦ y i s) (adaDualPoint a g (fun i ↦ x i s)
      (fun i ↦ ε i (x i s) s)) j)
include hm hf hsmooth hnoise hx1_mem hx_step hy_step
/-- Inductive `L²` iterate propagation and `adaStochGap` measurability/integrability for iADA. -/
theorem iada_memLp_and_gap_integrable (hAk : ∀ j ∈ Finset.Icc 1 k, adaWeightSum a j ≠ 0)
    (hMk : ∀ j ∈ Finset.Icc 1 k, 0 < adaModulus m m0 a j)
    (hD : ∀ j ∈ Finset.Icc 2 k, adaWeightSum a j * adaModulus m m0 a j - (a j) ^ 2 * m ≠ 0) :
    let z := fun j s ↦ adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) j
    ∀ j ∈ Finset.Icc 1 k, StronglyMeasurable[𝒢 (j - 1)] (x j) ∧ MemLp (x j) 2 μ ∧
      StronglyMeasurable[𝒢 j] (y j) ∧ MemLp (y j) 2 μ ∧ StronglyMeasurable[𝒢 j] (z j) ∧
      MemLp (z j) 2 μ ∧ StronglyMeasurable[𝒢 j] (adaStochGap m m0 f g a x_star x0 x y ε j) ∧
      Integrable (adaStochGap m m0 f g a x_star x0 x y ε j) μ := by
  intro z; let ω : ℕ → Ω → E := fun j s ↦ g (x j s) + ε j (x j s) s
  have hit : ∀ n ≤ k, ∀ j ∈ IC 1 n, StronglyMeasurable[𝒢 (j - 1)] (x j) ∧ MemLp (x j) 2 μ ∧
      StronglyMeasurable[𝒢 j] (y j) ∧ MemLp (y j) 2 μ ∧ StronglyMeasurable[𝒢 j] (z j) ∧
      MemLp (z j) 2 μ := fun n hn ↦ by
    induction n with
    | zero => intro j hj; have := iccB hj; omega
    | succ n ih =>
      intro j hj; rcases lt_or_eq_of_le (iccB hj).2 with _ | rfl
      · exact ih (by omega) j (memI (iccB hj).1 (by omega))
      · obtain ⟨hxm, hεm, hεl, -⟩ := (isFilteredZeroMeanNoise_iff.mp hnoise) n
        have hp := ih (by omega); have hzn : StronglyMeasurable[𝒢 n] (z n) ∧ MemLp (z n) 2 μ := by
          rcases n with _ | n
          · simp only [z, adaDualPoint_zero]; exact ⟨stronglyMeasurable_const, memLp_const 0⟩
          · exact (hp (n + 1) (memI (by omega) le_rfl)).2.2.2.2
        have hxl : MemLp (x (n + 1)) 2 μ := by
          rcases n with _ | n; · exact hx1_mem
          · rw [show x (n + 2) = fun s ↦ adaExplicitStep m m0 a x0 (fun i ↦ x i s) (fun i ↦ y i s)
              (fun i ↦ z i s) (n + 2) from funext fun s ↦ (ada_implicit_step_iff (x0 := x0)
                (x := fun i ↦ x i s) (y := fun i ↦ y i s) (z := fun i ↦ z i s) (by omega)
                (hAk _ (memI (by omega) hn)) (hMk _ (memI (by omega) hn)).ne'
                (hD _ (memI (by omega) hn))).mp (hx_step _ (memI (by omega) hn) s)]
            simp only [adaExplicitStep_def, show n + 2 - 1 = n + 1 by omega]
            exact (((hp (n + 1) (memI (by omega) le_rfl)).2.2.2.1.const_smul _).add (((hzn.2.add
              (memLp_finsetSum _ fun i hi ↦ (hp i hi).2.1.const_smul _)).add
                (memLp_const _)).const_smul _)).const_smul _
        obtain ⟨hgm, hgl⟩ := memLp_grad_of_memLp (𝒢.le n) hsmooth hxm hxl
        have hzq : z (n + 1) = z n - a (n + 1) • ω (n + 1) :=
          funext fun s ↦ adaDualPoint_eq_sub_of_one_le a g _ _ (k := n + 1) (by omega)
        have hzm := hzq ▸ (hzn.1.mono (𝒢.mono (Nat.le_succ n))).sub
          (((hgm.mono (𝒢.mono (Nat.le_succ n))).add hεm).const_smul _)
        have hzl := hzq ▸ hzn.2.sub ((hgl.add hεl).const_smul _)
        rcases n with _ | n
        · have hy1 : y 1 = fun s ↦ (a 1 / WS a 1) • ((WS a 1 * m + m0)⁻¹ • (z 1 s + (a 1 * m) •
              x 1 s + m0 • x0)) := by ext s; rw [hy_step 1 (memI le_rfl hn) s, iadaYStep_apply,
            Nat.sub_self, adaWeightSum_zero, zero_div, zero_smul, zero_add, adaConjGrad_apply,
            Finset.Icc_self, Finset.sum_singleton]
          exact ⟨hxm, hxl, hy1 ▸ (((hzm.add ((hxm.mono (𝒢.mono (Nat.le_succ 0))).const_smul
            _)).add stronglyMeasurable_const).const_smul _).const_smul _, hy1 ▸ (((hzl.add
              (hxl.const_smul _)).add (memLp_const _)).const_smul _).const_smul _, hzm, hzl⟩
        · have hyq : y (n + 2) = x (n + 2) + (-((a (n + 2)) ^ 2 / (WS a (n + 2) *
              MD m m0 a (n + 2)))) • ω (n + 2) := by
            ext s; have hs := (iadaYStep_sub_eq (x := fun i ↦ x i s) (y := fun i ↦ y i s)
              (hx_step _ (memI (by omega) hn) s) (hy_step _ (memI (by omega) hn) s)
              (adaDualPoint_eq_sub_of_one_le a g _ _ (k := n + 2) (by omega))).2
            dsimp only [Pi.add_apply, Pi.smul_apply, ω]; rw [← sub_add_cancel (y _ s) (x _ s), hs]
            abel
          exact ⟨hxm, hxl, hyq ▸ (hxm.mono (𝒢.mono (Nat.le_succ _))).add (((hgm.mono (𝒢.mono
            (Nat.le_succ _))).add hεm).const_smul _), hyq ▸ hxl.add ((hgl.add hεl).const_smul _),
            hzm, hzl⟩
  have hall := hit k le_rfl; intro j hj; obtain ⟨xm, xl, ym, yl, zm, zl⟩ := hall j hj
  obtain ⟨gm, gi⟩ := stronglyMeasurable_and_integrable_adaStochGap (x_star := x_star) (x0 := x0) hm
    hf hsmooth hnoise (hMk j hj) (fun i hi ↦ let h := hall i (iccR (iccB hj).2 hi); ⟨h.1, h.2.1⟩)
    ym yl zm zl; exact ⟨xm, xl, ym, yl, zm, zl, gm, gi⟩
/-- General `m_0 ≥ 0` expected one-step iADA gap inequality (`main.tex` lines 1165–1166). -/
theorem iada_expected_gap_step_le_general [CompleteSpace E] (hk : 2 ≤ k)
    (hAk : ∀ j ∈ Finset.Icc 1 k, 0 < adaWeightSum a j) (hak : 0 ≤ a k)
    (hMk : ∀ j ∈ Finset.Icc 1 k, 0 < adaModulus m m0 a j)
    (hD : ∀ j ∈ Finset.Icc 2 k, adaWeightSum a j * adaModulus m m0 a j - (a j) ^ 2 * m ≠ 0) :
    ∫ s, adaStochGap m m0 f g a x_star x0 x y ε k s ∂μ ≤
      (adaWeightSum a (k - 1) / adaWeightSum a k) *
          ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (k - 1) s ∂μ -
        (adaModulus m m0 a k / (2 * adaWeightSum a k) -
          (a k) ^ 2 * L / (2 * (adaWeightSum a k) ^ 2)) *
          ((a k) ^ 2 / (adaModulus m m0 a k) ^ 2) * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ +
        ((a k) ^ 2 / (adaWeightSum a k * adaModulus m m0 a k) -
          (adaModulus m m0 a k / (2 * adaWeightSum a k) -
            (a k) ^ 2 * L / (2 * (adaWeightSum a k) ^ 2)) *
            ((a k) ^ 2 / (adaModulus m m0 a k) ^ 2)) * ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ := by
  have hkm := memI (p := 1) (q := k) (by omega) le_rfl
  have hk1m := memI (p := 1) (q := k) (j := k - 1) (by omega) (by omega)
  have hall := iada_memLp_and_gap_integrable (x_star := x_star) hm hf hsmooth hnoise hx1_mem hx_step
    hy_step (fun j hj ↦ (hAk j hj).ne') hMk hD
  have hnk := (isFilteredZeroMeanNoise_iff.mp hnoise) (k - 1)
  rw [show k - 1 + 1 = k by omega] at hnk; obtain ⟨hxkm, -, hεkl, hεce⟩ := hnk
  obtain ⟨hgkm, hgkl⟩ := memLp_grad_of_memLp (𝒢.le (k - 1)) hsmooth hxkm (hall k hkm).2.1
  obtain ⟨-, -, -, -, hzk1m, hzk1l, -, -⟩ := hall (k - 1) hk1m
  let vH : Ω → E := fun s ↦ CG m m0 a x0 (fun i ↦ x i s) k
    (DP a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (k - 1) - a k • g (x k s))
  have hvHm : StronglyMeasurable[𝒢 (k - 1)] vH := by
    simp only [vH, adaConjGrad_apply]
    exact (((hzk1m.sub (hgkm.const_smul _)).add (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      ((hall i (iccR (by omega) hi)).1.mono (𝒢.mono (by have := (iccB hi).2; omega))).const_smul
      _)).add stronglyMeasurable_const).const_smul _
  have hvHl : MemLp vH 2 μ := by
    simp only [vH, adaConjGrad_apply]; exact (((hzk1l.sub (hgkl.const_smul _)).add
      (memLp_finsetSum _ fun i hi ↦ (hall i hi).2.1.const_smul _)).add (memLp_const _)).const_smul _
  obtain ⟨huεi, huε0⟩ := integral_inner_eq_zero_of_condExp_eq_zero (𝒢.le (k - 1))
    (stronglyMeasurable_const.sub hvHm) ((memLp_const x_star).sub hvHl) hεkl hεce
  have hpy := (integral_norm_add_sq_of_condExp_eq_zero (𝒢.le (k - 1)) hgkm hgkl hεkl hεce).1
  set C0 := ((a k) ^ 2 * L / (2 * WS a k) - MD m m0 a k / 2) * ((a k) ^ 2 / (MD m m0 a k) ^ 2)
  have hGi := (hall k hkm).2.2.2.2.2.2.2; have hG1i := (hall (k - 1) hk1m).2.2.2.2.2.2.2
  have hωi := (hgkl.add hεkl).integrable_norm_pow two_ne_zero
  have hε2i := hεkl.integrable_norm_pow two_ne_zero
  have hint := integral_mono ((hGi.smul (WS a k)).sub (hG1i.smul (WS a (k - 1))))
    (((hωi.smul C0).add (huεi.smul (a k))).add (hε2i.smul ((a k) ^ 2 / MD m m0 a k))) fun s ↦ by
      have hst := iadaGap_step_le (m := m) (L := L) (m0 := m0) x_star x0 (x := fun i ↦ x i s)
        (y := fun i ↦ y i s) (ξ := fun i ↦ ε i (x i s) s) hk hm hf hsmooth (hAk (k - 1) hk1m) hak
        (hMk (k - 1) hk1m) (hMk k hkm) (hx_step k (memI hk le_rfl) s) (hy_step k hkm s)
      set vk := CG m m0 a x0 (fun i ↦ x i s) k (DP a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) k)
      have hvd : vH s - vk = (a k / MD m m0 a k) • ε k (x k s) s := by
        dsimp only [vH, vk]; rw [adaConjGrad_sub_eq, adaDualPoint_eq_sub_of_one_le a g _ _ (k := k)
          (by omega), smul_add, show ∀ p q r : E, (p - q) - (p - (q + r)) = r by intros; abel,
          smul_smul, inv_mul_eq_div]
      have hin : a k * ⟪ε k (x k s) s, x_star - vk⟫_ℝ = a k * ⟪x_star - vH s, ε k (x k s) s⟫_ℝ +
          ((a k) ^ 2 / MD m m0 a k) * ‖ε k (x k s) s‖ ^ 2 := by
        rw [show x_star - vk = (x_star - vH s) + (vH s - vk) by abel, hvd, inner_add_right,
          real_inner_comm _ (x_star - vH s), real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, adaStochGap_apply,
        C0] at hst hin ⊢; linarith
  rw [Pi.sub_def, integral_sub (hGi.smul _) (hG1i.smul _), Pi.add_def, integral_add ((hωi.smul
    C0).add (huεi.smul _)) (hε2i.smul _), Pi.add_def, integral_add (hωi.smul C0) (huεi.smul _)]
    at hint; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul, hpy, huε0,
    mul_zero, add_zero] at hint; refine le_of_mul_le_mul_left ?_ (hAk k hkm)
  set cm := (MD m m0 a k / (2 * WS a k) - (a k) ^ 2 * L / (2 * (WS a k) ^ 2)) *
    ((a k) ^ 2 / (MD m m0 a k) ^ 2)
  have h1 : WS a k * (-cm) = C0 := by
    dsimp only [cm, C0]; field_simp [(hAk k hkm).ne', (hMk k hkm).ne']; ring
  have h2 : WS a k * ((a k) ^ 2 / (WS a k * MD m m0 a k) - cm) = C0 + (a k) ^ 2 / MD m m0 a k := by
    dsimp only [cm, C0]; field_simp [(hAk k hkm).ne', (hMk k hkm).ne']; ring
  have hid : WS a k * ((WS a (k - 1) / WS a k) * ∫ s, SG m m0 f g a x_star x0 x y ε (k - 1) s ∂μ -
      cm * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ + ((a k) ^ 2 / (WS a k * MD m m0 a k) - cm) *
        ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ) = WS a (k - 1) * ∫ s, SG m m0 f g a x_star x0 x y ε (k - 1) s
      ∂μ + C0 * (∫ s, ‖g (x k s)‖ ^ 2 ∂μ + ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ) + ((a k) ^ 2 / MD m m0 a k)
      * ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ := by
    calc _ = (WS a k * (WS a (k - 1) / WS a k)) * ∫ s, SG m m0 f g a x_star x0 x y ε (k - 1) s ∂μ
          + (WS a k * (-cm)) * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ
          + (WS a k * ((a k) ^ 2 / (WS a k * MD m m0 a k) - cm)) * ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ :=
          by ring
      _ = _ := by rw [mul_div_cancel₀ _ (hAk k hkm).ne', h1, h2]; ring
  linarith
end StochasticIterates
private lemma iada_exp_step0 [CompleteSpace E] {k : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hf : StrongConvexOn univ m f) (hsm : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hx1 : MemLp (x 1) 2 μ) (hx_step : ∀ j ∈ IC 2 k, ∀ s, x j s = (WS a (j - 1) / WS a j) •
      y (j - 1) s + (a j / WS a j) • CG m 0 a x0 (fun i ↦ x i s) j (DP a g (fun i ↦ x i s)
        (fun i ↦ ε i (x i s) s) (j - 1))) (hy_step : ∀ j ∈ IC 1 k, ∀ s, y j s = iadaYStep m 0 a x0
      (fun i ↦ x i s) (fun i ↦ y i s) (DP a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s)) j)
    (ha1 : 0 < a 1) (ha_pos : ∀ j ∈ IC 1 k, 0 < a j) :
    ∫ s, SG m 0 f g a x_star x0 x y ε k s ∂μ ≤ (1 - a k / WS a k) * ∫ s, SG m 0 f g a x_star x0 x
      y ε (k - 1) s ∂μ - iadaMargin m L a k * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ + iadaNoiseSens m L a k *
      ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ := by
  obtain ⟨hAk, hMk, hD⟩ := iada_pos_wts hm ha1 ha_pos
  have hAne := (hAk k (memI (by omega) le_rfl)).ne'
  have hst := iada_expected_gap_step_le_general (x_star := x_star) (m0 := 0) hm.le hf hsm hnoise hx1
    hx_step hy_step hk hAk (ha_pos k (memI (by omega) le_rfl)).le hMk hD
  have hm_eq : (WS a k * m / (2 * WS a k) - (a k) ^ 2 * L / (2 * (WS a k) ^ 2)) *
      ((a k) ^ 2 / (WS a k * m) ^ 2) = iadaMargin m L a k := by
    rw [iadaMargin_apply]; field_simp [hAne, hm.ne']
  have hn_eq : (a k) ^ 2 / (WS a k * (WS a k * m)) - iadaMargin m L a k = iadaNoiseSens m L a k :=
    by rw [iadaMargin_apply, iadaNoiseSens_apply]; field_simp [hAne, hm.ne']
  simp only [adaModulus_apply, add_zero] at hst
  rw [iada_ratio_sub (by omega) hAne, hm_eq, hn_eq] at hst
  exact hst
/-- **Repaired Theorem 2 (`\label{thm:iADA-robust}`, `main.tex` lines 416–423, 1165–1169).** -/
theorem iada_hasRobustConvergence [CompleteSpace E] (hm : 0 < m) (hmL : m ≤ L)
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ x_star)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hx1_mem : MemLp (x 1) 2 μ)
    (hx_step : ∀ j ≥ 2, ∀ s, x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
      (a j / adaWeightSum a j) • adaConjGrad m 0 a x0 (fun i ↦ x i s) j
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s, y j s = iadaYStep m 0 a x0 (fun i ↦ x i s) (fun i ↦ y i s)
      (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s)) j)
    (ha1 : 0 < a 1)
    (ha : ∀ n : ℕ, 0 < a (n + 2) ∧ (a (n + 2) / adaWeightSum a (n + 2)) ^ 2 < m / L) :
    HasRobustConvergence μ (adaShiftFiltration 𝒢 1) g (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2))
      (fun n ↦ adaStochGap m 0 f g a x_star x0 x y ε (n + 1))
      (fun n ↦ a (n + 2) / adaWeightSum a (n + 2)) (fun n ↦ iadaMargin m L a (n + 2))
      (fun n ↦ iadaNoiseSens m L a (n + 2)) := by
  have hL := hm.trans_le hmL; have hap : ∀ j ≥ 1, 0 < a j := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | _; · exact ha1
    · simpa [show j - 2 + 2 = j by omega] using (ha (j - 2)).1
  rw [hasRobustConvergence_iff]; intro n
  obtain ⟨hAk, hMk, hD⟩ := iada_pos_wts hm ha1 (K := n + 2) fun j hj ↦ hap j (iccB hj).1
  have hxl := fun j (hj : j ∈ IC 2 (n + 2)) ↦ hx_step j (iccB hj).1
  have hyl := fun j (hj : j ∈ IC 1 (n + 2)) ↦ hy_step j (iccB hj).1
  have hall := iada_memLp_and_gap_integrable (x_star := x_star) (k := n + 2) hm.le hf hsmooth
    hnoise hx1_mem hxl hyl (fun j hj ↦ (hAk j hj).ne') hMk hD
  have hn1 := memI (p := 1) (q := n + 2) (j := n + 1) (by omega) (by omega)
  obtain ⟨hGm, hGi⟩ := (hall (n + 1) hn1).2.2.2.2.2.2
  obtain ⟨hxm, hxlp, -, -⟩ := hall (n + 2) (memI (p := 1) (q := n + 2) (by omega) le_rfl)
  have hAn2 := hAk (n + 2) (memI (p := 1) (q := n + 2) (by omega) le_rfl)
  have hAeq := adaWeightSum_eq_add_of_one_le a (k := n + 2) (by omega)
  simp only [show n + 2 - 1 = n + 1 by omega] at hAeq; set γ := a (n + 2) / WS a (n + 2)
  have hγp := div_pos (ha n).1 hAn2; have hγL := (lt_div_iff₀ hL).mp (ha n).2
  have hst := iada_exp_step0 (x_star := x_star) (k := n + 2) (by omega) hm hf hsmooth hnoise hx1_mem
    hxl hyl ha1 fun j hj ↦ hap j (iccB hj).1
  simp only [show n + 2 - 1 = n + 1 by omega] at hst; rw [adaShiftFiltration_apply]
  have hgnn : 0 ≤ ∫ s, SG m 0 f g a x_star x0 x y ε (n + 1) s ∂μ := integral_nonneg fun s ↦ by
    rw [adaStochGap_apply]
    have hd := sub_le_adaGap_of_isMinOn x0 (fun i ↦ x i s) (fun i ↦ y i s) (fun i ↦ ε i (x i s) s)
      hf hsmooth.hasFDerivAt hmin (fun i hi ↦ (hap i (iccB hi).1).le) (hAk (n + 1) hn1)
      (hMk (n + 1) hn1)
    exact hd.1.trans hd.2
  have hn_id : γ ^ 2 / m - (m / 2 - γ ^ 2 * L / 2) * γ ^ 2 / m ^ 2 =
      γ ^ 2 * (m + γ ^ 2 * L) / (2 * m ^ 2) := by field_simp [hm.ne']; ring
  refine ⟨hGm, hxm, hGi, (memLp_grad_of_memLp (𝒢.le (n + 1)) hsmooth hxm
    hxlp).2.integrable_norm_pow two_ne_zero, (((isFilteredZeroMeanNoise_iff.mp hnoise)
    (n + 1)).2.2.1).integrable_norm_pow two_ne_zero, hgnn, hγp, (div_lt_one hAn2).mpr
    (by linarith [hAk (n + 1) hn1]), ?_, ?_, hst⟩
  · rw [iadaMargin_apply]
    exact div_pos (mul_pos (by linarith) (sq_pos_of_pos hγp)) (sq_pos_of_pos hm)
  · rw [iadaNoiseSens_apply, hn_id]; positivity
end StochasticRegularity
/-- Deterministic (`ξ = 0`, `m_0 = 0`) accelerated rate `1 - √(m / L)` (`main.tex` line 425). -/
theorem iada_deterministic_accelerated_rate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m L : ℝ} {f : E → ℝ} {g : E → E} {x_star x0 : E} {x y : ℕ → E}
    (hm : 0 < m) (hmL : m < L) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ x_star)
    (hx_step : ∀ j ≥ 2, let a := adaScheduleWeight (fun _ ↦ Real.sqrt (m / L))
      x j = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) +
        (a j / adaWeightSum a j) • adaConjGrad m 0 a x0 x j (adaDualPoint a g x 0 (j - 1)))
    (hy_step : ∀ j ≥ 1, let a := adaScheduleWeight (fun _ ↦ Real.sqrt (m / L))
      y j = iadaYStep m 0 a x0 x y (adaDualPoint a g x 0) j) :
    let a := adaScheduleWeight (fun _ ↦ Real.sqrt (m / L))
    (∀ n : ℕ, a (n + 2) / adaWeightSum a (n + 2) = Real.sqrt (m / L)) ∧
      ∀ k : ℕ, 0 ≤ f (y (k + 1)) - f x_star ∧
        f (y (k + 1)) - f x_star ≤ adaGap m 0 f g a x_star x0 x y 0 (k + 1) ∧
        adaGap m 0 f g a x_star x0 x y 0 (k + 1) ≤
          (1 - Real.sqrt (m / L)) ^ k * adaGap m 0 f g a x_star x0 x y 0 1 := by
  intro a; have hL := hm.trans hmL; have hrp := Real.sqrt_pos.mpr (div_pos hm hL)
  have hrl : Real.sqrt (m / L) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (div_pos hm hL).le ((div_lt_one hL).mpr hmL)
  obtain ⟨hrat, -, hap, hAp⟩ := adaSched_props hrp hrl; refine ⟨hrat, fun k ↦ ?_⟩
  have hMk : ∀ j ≥ 1, 0 < MD m 0 a j := fun j hj ↦ by
    rw [adaModulus_apply, add_zero]; exact mul_pos (hAp j hj) hm
  have hd := sub_le_adaGap_of_isMinOn (a := a) x0 x y 0 (k := k + 1) hf hsmooth.hasFDerivAt hmin
    (fun i hi ↦ (hap i (iccB hi).1).le) (hAp (k + 1) (by omega)) (hMk (k + 1) (by omega))
  refine ⟨hd.1, hd.2, ?_⟩
  simpa using rec_const_rate_exact_bound_zero (e := fun n ↦ adaGap m 0 f g a x_star x0 x y 0
    (n + 1)) (v := 0) hrp hrl.le (k := k) fun j _ ↦ by
      have hA2 := hAp (j + 2) (by omega); have hA1 := hAp (j + 1) (by omega)
      have hst := iadaGap_step_le (m := m) (L := L) (m0 := 0) (a := a) x_star x0 (x := x) (y := y)
        (ξ := 0) (k := j + 2) (by omega) hm.le hf hsmooth hA1 (hap (j + 2) (by omega)).le
        (hMk (j + 1) (by omega)) (hMk (j + 2) (by omega)) (hx_step (j + 2) (by omega))
        (hy_step (j + 2) (by omega))
      simp only [show j + 2 - 1 = j + 1 by omega, Pi.zero_apply, inner_zero_left, mul_zero,
        add_zero, adaModulus_apply] at hst
      have hsq : (a (j + 2) / WS a (j + 2)) ^ 2 = m / L := by
        rw [hrat j]; exact Real.sq_sqrt (div_pos hm hL).le
      rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hA2.ne') hL.ne'] at hsq
      rw [show (a (j + 2)) ^ 2 * L / (2 * WS a (j + 2)) - WS a (j + 2) * m / 2 = 0 by
        field_simp [hA2.ne']; rw [hsq]; ring, zero_mul, zero_mul] at hst
      have hr : WS a (j + 1) / WS a (j + 2) = 1 - Real.sqrt (m / L) := by
        rw [← hrat j, show j + 1 = j + 2 - 1 by omega, iada_ratio_sub (by omega) hA2.ne']
      rw [add_zero, ← hr, div_mul_eq_mul_div, le_div_iff₀ hA2]; linarith
private def iadaSt {E : Type*} [AddCommGroup E] [Module ℝ E] (m : ℝ) (g : E → E) (a : ℕ → ℝ)
    (y0 x1 : E) (εs : ℕ → E → E) : ℕ → E × E × E × E
  | 0 => (x1, y0, 0, 0)
  | 1 => let S1 := (a 1 * m) • x1; let z1 := -(a 1 • (g x1 + εs 1 x1))
    (x1, (a 1 / adaWeightSum a 1) • ((adaWeightSum a 1 * m)⁻¹ • (z1 + S1)), z1, S1)
  | n + 2 => let st := iadaSt m g a y0 x1 εs (n + 1); let k := n + 2
    let xk := (WS a k * MD m 0 a k - (a k) ^ 2 * m)⁻¹ •
      ((WS a (n + 1) * MD m 0 a k) • st.2.1 + a k • (st.2.2.1 + st.2.2.2))
    let Sk := st.2.2.2 + (a k * m) • xk; let zk := st.2.2.1 - a k • (g xk + εs k xk)
    (xk, (WS a (n + 1) / WS a k) • st.2.1 + (a k / WS a k) • ((WS a k * m)⁻¹ • (zk + Sk)), zk, Sk)
private lemma iadaSt_spec {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℝ} (hm : 0 < m)
    (g : E → E) (y0 x1 : E) (εs : ℕ → E → E) : let a : ℕ → ℝ := fun _ ↦ 1
    let x := fun k ↦ (iadaSt m g a y0 x1 εs k).1; let y := fun k ↦ (iadaSt m g a y0 x1 εs k).2.1
    (∀ j ≥ 1, x j = (WS a (j - 1) / WS a j) • y (j - 1) + (a j / WS a j) • CG m 0 a 0 x j
      (DP a g x (fun i ↦ εs i (x i)) (j - 1))) ∧ (∀ j ≥ 1, y j = iadaYStep m 0 a 0 x y
      (DP a g x (fun i ↦ εs i (x i))) j) := by
  intro a x y; have hInv : ∀ k, (iadaSt m g a y0 x1 εs k).2.2.1 = DP a g x (fun i ↦ εs i (x i)) k
      ∧ (iadaSt m g a y0 x1 εs k).2.2.2 = ∑ i ∈ IC 1 k, (a i * m) • x i := by
    intro k; induction k with
    | zero => simp [iadaSt, adaDualPoint_zero]
    | succ n ih =>
      rcases n with _ | n
      · simp [iadaSt, adaDualPoint_def, x]
      · exact ⟨by rw [adaDualPoint_eq_sub_of_one_le a g x _ (by omega), show n + 1 + 1 = n + 2
          from rfl, show n + 2 - 1 = n + 1 by omega, ← ih.1]; rfl,
          by rw [Finset.sum_Icc_succ_top (by omega), ← ih.2]; rfl⟩
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rcases eq_or_lt_of_le hj with rfl | _
    · simp only [Nat.sub_self, adaWeightSum_zero, zero_div, zero_smul, zero_add, adaWeightSum_one,
        div_self one_ne_zero, one_smul, adaDualPoint_zero, adaConjGrad_apply, add_zero, smul_zero,
        Finset.Icc_self, Finset.sum_singleton, a]; rw [one_mul, inv_smul_smul₀ hm.ne']
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
      obtain ⟨hAk, hMk, hD⟩ := iada_pos_wts hm zero_lt_one (K := n + 2) fun _ _ ↦ zero_lt_one
      have hm1 := memI (p := 1) (q := n + 2) (by omega) le_rfl
      rw [ada_implicit_step_iff (by omega) (hAk _ hm1).ne' (hMk _ hm1).ne'
        (hD _ (memI (by omega) le_rfl))]
      simp only [x, y, iadaSt, adaExplicitStep_def, show n + 2 - 1 = n + 1 by omega, smul_zero,
        add_zero, (hInv (n + 1)).1, (hInv (n + 1)).2, a]
  · rcases eq_or_lt_of_le hj with rfl | _
    · simp only [y, iadaYStep_apply, Nat.sub_self, adaWeightSum_zero, zero_div, zero_smul, zero_add,
        adaConjGrad_apply, add_zero, smul_zero, ← (hInv 1).1, ← (hInv 1).2]; rfl
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
      simp only [y, iadaYStep_apply, show n + 2 - 1 = n + 1 by omega, adaConjGrad_apply, add_zero,
        smul_zero, ← (hInv (n + 2)).1, ← (hInv (n + 2)).2]; rfl
private def iadaRadF : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq k := if k ≤ 1 then ⊥ else ⊤
  mono' _ _ _ := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' _ := le_top
private abbrev iadaRadM : @Measure Bool ⊤ :=
  (2⁻¹ : ℝ≥0∞) • (@Measure.dirac Bool ⊤ true + @Measure.dirac Bool ⊤ false)
private def iadaRadN {E : Type*} [Zero E] [Neg E] (v₀ : E) : ℕ → E → Bool → E
  | 2, _, b => if b then v₀ else -v₀ | _, _, _ => 0
private abbrev iadaRadX {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m L : ℝ)
    (y0 x1 v₀ : E) (k : ℕ) (b : Bool) : E :=
  (iadaSt m (adaQuadRegGrad L 0) (fun _ ↦ 1) y0 x1 (fun i u ↦ iadaRadN v₀ i u b) k).1
private lemma int_iadaRadM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : Bool → F) : ∫ b, h b ∂iadaRadM = (2⁻¹ : ℝ) • (h true + h false) := by
  let : MeasurableSpace Bool := ⊤; rw [integral_smul_measure, integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac]; simp
private lemma iadaRad_setup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) (y0 x1 v₀ : E) :
    @IsProbabilityMeasure Bool ⊤ iadaRadM ∧ (∀ k, WS (fun _ ↦ 1) k = (k : ℝ)) ∧
      StrongConvexOn univ m (adaQuadReg L (0 : E)) ∧ TauCeti.HasLipschitzGrad L
        (adaQuadReg L (0 : E)) (adaQuadRegGrad L (0 : E)) ∧ IsMinOn (adaQuadReg L (0 : E)) univ 0
      ∧ @MemLp Bool E ⊤ _ _ (iadaRadX m L y0 x1 v₀ 1) 2 iadaRadM ∧ @IsFilteredZeroMeanNoise Bool E
        ⊤ _ _ iadaRadM iadaRadF (fun j ↦ iadaRadX m L y0 x1 v₀ (j + 1)) (fun j ↦ iadaRadN v₀
        (j + 1)) ∧ ((1 / 4 : ℝ) < m / L → ∀ n, 0 < (1 : ℝ) ∧ ((1 : ℝ) / WS (fun _ ↦ 1)
        (n + 2)) ^ 2 < m / L) := by
  let : MeasurableSpace Bool := ⊤
  have hpr : IsProbabilityMeasure iadaRadM := ⟨(by simp [iadaRadM, ← two_mul] :
    iadaRadM univ = 2 * 2⁻¹).trans (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)⟩
  have hAs : ∀ k, WS (fun _ ↦ 1) k = (k : ℝ) := fun k ↦ by simp [adaWeightSum_def]
  have hbm : ∀ h : Bool → E, StronglyMeasurable[⊤] h ∧ MemLp h 2 iadaRadM := fun h ↦ by
    have heq : h = ({true} : Set Bool).indicator (fun _ ↦ h true) +
        ({false} : Set Bool).indicator (fun _ ↦ h false) := by ext b; cases b <;> simp
    have ht : MeasurableSet[⊤] ({true} : Set Bool) := trivial
    have hf0 : MeasurableSet[⊤] ({false} : Set Bool) := trivial
    exact ⟨heq ▸ (stronglyMeasurable_const.indicator ht).add (stronglyMeasurable_const.indicator
      hf0), heq ▸ ((memLp_const _).indicator ht.nullMeasurableSet).add ((memLp_const _).indicator
        hf0.nullMeasurableSet)⟩
  have hsc : StrongConvexOn univ m (adaQuadReg L (0 : E)) := by
    have hcv := strongConvexOn_convexOn (strongConvexOn_adaQuadReg (E := E) (L - m) 0)
      (sub_nonneg.mpr hmL)
    refine strongConvexOn_iff_convex.mpr (hcv.congr fun u _ ↦ ?_); simp [adaQuadReg_apply]; ring
  have hmn : IsMinOn (adaQuadReg L (0 : E)) univ 0 := isMinOn_iff.mpr fun u _ ↦ by
    simp only [adaQuadReg_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    have := hm.trans_le hmL; positivity
  refine ⟨hpr, hAs, hsc, hasLipschitzGrad_adaQuadReg (hm.trans_le hmL).le 0, hmn, (hbm _).2,
    isFilteredZeroMeanNoise_iff.mpr fun j ↦ ?_, fun hq n ↦ ⟨zero_lt_one, by
      rw [hAs (n + 2)]; have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast Nat.le_add_left 2 n : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
      nlinarith [show 0 ≤ (1 : ℝ) / (n + 2 : ℕ) by positivity]⟩⟩
  rcases j with _ | _ | j2
  · exact ⟨stronglyMeasurable_const, stronglyMeasurable_zero, MemLp.zero,
      by change iadaRadM[(0 : Bool → E) | iadaRadF 0] =ᵐ[iadaRadM] 0; rw [condExp_zero]⟩
  · rw [show iadaRadX m L y0 x1 v₀ 2 = fun _ ↦ iadaRadX m L y0 x1 v₀ 2 true from funext fun b ↦
      by cases b <;> rfl]
    refine ⟨stronglyMeasurable_const, (hbm _).1, (hbm _).2, by
      change iadaRadM[fun b : Bool ↦ if b then v₀ else -v₀ | ⊥] =ᵐ[iadaRadM] 0
      rw [condExp_bot, int_iadaRadM]; simp; rfl⟩
  · refine ⟨?_, stronglyMeasurable_zero, MemLp.zero, by
      change iadaRadM[(0 : Bool → E) | iadaRadF (j2 + 2)] =ᵐ[iadaRadM] 0; rw [condExp_zero]⟩
    change StronglyMeasurable[iadaRadF (j2 + 2)] (iadaRadX m L y0 x1 v₀ (j2 + 3))
    rw [show iadaRadF (j2 + 2) = ⊤ by simp [iadaRadF]]; exact (hbm _).1
/-- Positive non-vacuity witness on any nontrivial real Hilbert space `E` for
`iada_hasRobustConvergence` on `f = adaQuadReg 2 0` (`m = 1, L = 2`). -/
theorem exists_nontrivial_iada_hasRobustConvergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (a : ℕ → ℝ) (x y : ℕ → Bool → E) (ε : ℕ → E → Bool → E),
      0 < ∫ b, adaStochGap 1 0 (adaQuadReg 2 0) (adaQuadRegGrad 2 0) a 0 0 x y ε 1 b ∂μ ∧
      0 < ∫ b, ‖adaQuadRegGrad 2 0 (x 2 b)‖ ^ 2 ∂μ ∧ 0 < ∫ b, ‖ε 2 (x 2 b) b‖ ^ 2 ∂μ ∧
      HasRobustConvergence μ (adaShiftFiltration 𝒢 1) (adaQuadRegGrad 2 0)
        (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2))
        (fun n ↦ adaStochGap 1 0 (adaQuadReg 2 0) (adaQuadRegGrad 2 0) a 0 0 x y ε (n + 1))
        (fun n ↦ a (n + 2) / adaWeightSum a (n + 2)) (fun n ↦ iadaMargin 1 2 a (n + 2))
        (fun n ↦ iadaNoiseSens 1 2 a (n + 2)) := by
  let : MeasurableSpace Bool := ⊤; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  obtain ⟨hpr, hAs, hsc, hsm, hmin, hx1l, hns, hac⟩ :=
    iadaRad_setup (m := 1) (L := 2) zero_lt_one one_le_two v₀ v₀ v₀
  let f : E → ℝ := adaQuadReg 2 0; let g : E → E := adaQuadRegGrad 2 0; let a : ℕ → ℝ := fun _ ↦ 1
  let ε := iadaRadN v₀; let x := iadaRadX 1 2 v₀ v₀ v₀
  let y := fun k b ↦ (iadaSt 1 g a v₀ v₀ (fun i u ↦ ε i u b) k).2.1
  have hsp := fun b ↦ iadaSt_spec (m := 1) zero_lt_one g v₀ v₀ (fun i u ↦ ε i u b)
  have hy1 (b : Bool) : y 1 b = -v₀ := by
    change (1 / WS a 1) • ((WS a 1 * 1)⁻¹ • (-(1 • (g v₀ + 0)) + (1 * 1) • v₀)) = -v₀
    rw [hAs 1, show g v₀ = (2 : ℝ) • v₀ by simp [g, adaQuadRegGrad_apply]]; module
  have hx2 (b : Bool) : x 2 b = -v₀ := by
    change (WS a 2 * MD 1 0 a 2 - 1 ^ 2 * 1)⁻¹ •
      ((WS a 1 * MD 1 0 a 2) • y 1 b + (1 : ℝ) • (-(1 • (g v₀ + 0)) + (1 * 1) • v₀)) = -v₀
    rw [adaModulus_apply, hAs 1, hAs 2, hy1 b, show g v₀ = (2 : ℝ) • v₀ by
      simp [g, adaQuadRegGrad_apply]]; norm_num; module
  have hG1 (b : Bool) : ‖v₀‖ ^ 2 ≤ SG 1 0 f g a 0 0 x y ε 1 b := by
    have hd := (sub_le_adaGap_of_isMinOn (m := 1) (m0 := 0) (a := a) 0 (fun i ↦ x i b) (fun i ↦ y
      i b) (fun i ↦ ε i (x i b) b) (k := 1) hsc hsm.hasFDerivAt hmin (fun _ _ ↦ zero_le_one)
      (by simp [a]) (by simp [adaModulus_apply, a])).2
    have hfy : f (y 1 b) - f 0 = ‖v₀‖ ^ 2 := by
      simp only [hy1 b, f, adaQuadReg_apply, sub_zero, norm_neg, sub_self, norm_zero]; ring
    rw [adaStochGap_apply]; linarith
  refine ⟨iadaRadM, hpr, iadaRadF, a, x, y, ε,
    by have := sq_pos_of_pos (norm_pos_iff.mpr hv₀); rw [int_iadaRadM, smul_eq_mul]; nlinarith
      [hG1 true, hG1 false],
    by rw [int_iadaRadM, smul_eq_mul]; simp only [hx2, adaQuadRegGrad_apply, sub_zero, smul_neg,
      norm_neg, norm_smul, Real.norm_eq_abs]; positivity,
    by rw [int_iadaRadM, smul_eq_mul]; simp only [ε, iadaRadN, ite_true, Bool.false_eq_true,
      ite_false, norm_neg]; positivity,
    iada_hasRobustConvergence zero_lt_one one_le_two hsc hsm hmin hns hx1l
      (fun j hj b ↦ (hsp b).1 j (by omega)) (fun j hj b ↦ (hsp b).2 j hj) zero_lt_one
      (hac (by norm_num))⟩
section GrowthAndOptimalAveraging
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ}
  {m L δ σ_sq : ℝ} {f : E → ℝ} {g : E → E} {x_star x0 : E} {a : ℕ → ℝ} {x y : ℕ → Ω → E}
  {ε : ℕ → E → Ω → E}
private lemma iada_mn_id (L δ : ℝ) (hm : 0 < m) (a : ℕ → ℝ) (k : ℕ) : let γ := a k / WS a k
    iadaNoiseSens m L a k = γ ^ 2 * (m + γ ^ 2 * L) / (2 * m ^ 2) ∧ δ * iadaNoiseSens m L a k -
      iadaMargin m L a k = γ ^ 2 * ((1 + δ) * L * γ ^ 2 - m * (1 - δ)) / (2 * m ^ 2) := by
  intro γ; rw [iadaNoiseSens_apply, iadaMargin_apply]
  exact ⟨by field_simp [hm.ne']; ring, by field_simp [hm.ne']; ring⟩
private lemma iada_d_props (hm : 0 < m) (hmL : m ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let d := Real.sqrt (L * (1 + δ) / (m * (1 - δ)))
    0 < d ∧ (1 / 2 : ℝ) ≤ d ∧ 1 ≤ d ∧ d⁻¹ = iadaGrowthRate m L δ := by
  intro d; have hg1 : 1 ≤ d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div (mul_pos hm (sub_pos.mpr hδ1))).mpr
      ((mul_le_mul_of_nonneg_right hmL (sub_nonneg.mpr hδ1.le)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (hm.trans_le hmL).le)))
  exact ⟨by linarith, by linarith, hg1, by rw [iadaGrowthRate_apply, ← Real.sqrt_inv, inv_div]⟩
/-- **Corollary 4 for iADA (`\label{cor:ADA-iADA-RMM}`, `main.tex` lines 524–529, 1421–1428).** -/
theorem iada_cor_growth_rate (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hstrict : m * (1 - δ) < L * (1 + δ)) (hσ : 0 ≤ σ_sq) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ)
    (hx_step : ∀ j ≥ 2, ∀ s, let a := adaScheduleWeight (fun _ ↦ iadaGrowthRate m L δ)
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m 0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s, let a := adaScheduleWeight (fun _ ↦ iadaGrowthRate m L δ)
      y j s = iadaYStep m 0 a x0 (fun i ↦ x i s) (fun i ↦ y i s)
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s)) j) :
    let r := iadaGrowthRate m L δ; let a := adaScheduleWeight (fun _ ↦ r)
    0 < r ∧ r < 1 ∧ (∀ n, a (n + 2) / adaWeightSum a (n + 2) = r) ∧
      (∀ n, δ * iadaNoiseSens m L a (n + 2) - iadaMargin m L a (n + 2) = 0) ∧
      (∀ n, ∫ s, adaStochGap m 0 f g a x_star x0 x y ε (n + 2) s ∂μ ≤
        (1 - r) * ∫ s, adaStochGap m 0 f g a x_star x0 x y ε (n + 1) s ∂μ +
          ((1 - δ) / (L * (1 + δ) ^ 2)) * σ_sq) ∧
      (∀ k, ∫ s, adaStochGap m 0 f g a x_star x0 x y ε (k + 1) s ∂μ ≤
        (1 - r) ^ k * ∫ s, adaStochGap m 0 f g a x_star x0 x y ε 1 s ∂μ +
          ((1 - δ) / (L * (1 + δ) ^ 2)) * σ_sq / r) := by
  intro r a; have hnum := mul_pos hm (sub_pos.mpr hδ1); have hden := hnum.trans hstrict
  have hL := pos_of_mul_pos_left hden (by linarith); have h1d : 1 + δ ≠ 0 := by linarith
  have hrp : 0 < r := Real.sqrt_pos.mpr (div_pos hnum hden)
  have hrl : r < 1 := by
    dsimp only [r]; rw [iadaGrowthRate_apply]; conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_pos hnum hden).le ((div_lt_one hden).mpr hstrict)
  have hrq : r ^ 2 = m * (1 - δ) / (L * (1 + δ)) := by
    dsimp only [r]; rw [iadaGrowthRate_apply]; exact Real.sq_sqrt (div_pos hnum hden).le
  obtain ⟨hrat, ha1, hap, -⟩ := adaSched_props hrp hrl
  have hm0 : ∀ n, δ * iadaNoiseSens m L a (n + 2) - iadaMargin m L a (n + 2) = 0 := fun n ↦ by
    rw [(iada_mn_id L δ hm a (n + 2)).2, hrat n, hrq]; field_simp [hL.ne', h1d]; ring
  have hnv : ∀ n, iadaNoiseSens m L a (n + 2) = (1 - δ) / (L * (1 + δ) ^ 2) := fun n ↦ by
    rw [(iada_mn_id L δ hm a (n + 2)).1, hrat n, hrq]; field_simp [hm.ne', hL.ne', h1d]; ring
  have hone : ∀ n, ∫ s, SG m 0 f g a x_star x0 x y ε (n + 2) s ∂μ ≤ (1 - r) * ∫ s,
      SG m 0 f g a x_star x0 x y ε (n + 1) s ∂μ + ((1 - δ) / (L * (1 + δ) ^ 2)) * σ_sq := fun n ↦ by
    have hst := iada_exp_step0 (a := a) (x_star := x_star) (k := n + 2) (by omega) hm hf hsmooth
      hnoise hx1_mem (fun j hj ↦ hx_step j (iccB hj).1) (fun j hj ↦ hy_step j (iccB hj).1) ha1
      fun j hj ↦ hap j (iccB hj).1
    have hm1 := mul_le_mul_of_nonneg_left ((satisfiesAdaptedGrowthCondition_iff.mp hgc) n).2
      (by rw [hnv n]; positivity : 0 ≤ iadaNoiseSens m L a (n + 2))
    rw [show n + 2 - 1 = n + 1 by omega, hrat n, show iadaMargin m L a (n + 2) = δ *
      iadaNoiseSens m L a (n + 2) by linarith [hm0 n], hnv n] at hst; rw [hnv n, mul_add] at hm1
    linarith
  exact ⟨hrp, hrl, hrat, hm0, hone, fun k ↦ rec_const_rate_bound_zero (e := fun n ↦
    ∫ s, SG m 0 f g a x_star x0 x y ε (n + 1) s ∂μ) hrp hrl.le (by positivity) fun j _ ↦ hone j⟩
/-! ### Section 4: Theorem 5.2 (Horizon-Free Tail Averaging for iDAM+) -/

section Theorem52

/-- Global constructive realization of the horizon-free iDAM+ weight ratio
`a (j + 1) / adaWeightSum a (j + 1) = horizonFreeStep α (1 / 2) γ₄ j` for all `j ≥ 1`,
where `γ₄ = √((1 + δ) * (L / m) / (1 - δ)) > 1` (using `m * (1 - δ) < L * (1 + δ)`) and
`0 ≤ α ≤ 1 / 2`. -/
theorem iadaScheduleWeight_horizonFree {m L δ α : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hstrict : m * (1 - δ) < L * (1 + δ)) (hα_le : α ≤ 1 / 2) :
    let γ₄ := Real.sqrt ((1 + δ) * (L / m) / (1 - δ))
    let a := adaScheduleWeight (fun j ↦ horizonFreeStep α (1 / 2) γ₄ (j - 1))
    0 < a 1 ∧ (∀ j ≥ 1, 0 < a (j + 1)) ∧ (∀ i ≥ 1, 0 < a i) ∧
      (∀ j ≥ 1, a (j + 1) / adaWeightSum a (j + 1) = horizonFreeStep α (1 / 2) γ₄ j) := by
  intro γ₄ a
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1pδ : 0 < 1 + δ := by linarith
  have hL : 0 < L := pos_of_mul_pos_left ((mul_pos hm h1mδ).trans hstrict) h1pδ.le
  have hγ₄_gt1 : 1 < γ₄ := by
    dsimp only [γ₄]
    conv_lhs => rw [← Real.sqrt_one]
    refine Real.sqrt_lt_sqrt zero_le_one ?_
    rw [one_lt_div h1mδ]
    have h1 : (1 + δ) * (L / m) = L * (1 + δ) / m := by ring
    rw [h1, lt_div_iff₀ hm]
    linarith
  have hγ₄_pos : 0 < γ₄ := zero_lt_one.trans hγ₄_gt1
  have hr_bounds : ∀ i ≥ 2,
      0 < horizonFreeStep α (1 / 2) γ₄ (i - 1) ∧ horizonFreeStep α (1 / 2) γ₄ (i - 1) < 1 := by
    intro i hi
    have hpos := horizonFreeStep_pos (α := α) (by norm_num : (0 : ℝ) < 1 / 2) hγ₄_pos
      (show 1 ≤ i - 1 by omega)
    have hle := horizonFreeStep_le_inv (γ₁ := 1 / 2) hα_le hγ₄_pos (i - 1)
    exact ⟨hpos, hle.trans_lt ((div_lt_one hγ₄_pos).mpr hγ₄_gt1)⟩
  have ha1 : 0 < a 1 := by simp [a]
  have ha_pos : ∀ j ≥ 1, 0 < a (j + 1) := fun j hj ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 1 + n + 1 = n + 2 by omega]
    exact adaScheduleWeight_pos fun i hi ↦ hr_bounds i (Finset.mem_Icc.mp hi).1
  have ha_all : ∀ i ≥ 1, 0 < a i := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hgt
    · exact ha1
    · simpa only [show i - 1 + 1 = i by omega] using ha_pos (i - 1) (by omega)
  refine ⟨ha1, ha_pos, ha_all, fun j hj ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hrat := adaScheduleWeight_div_adaWeightSum
    (r := fun i ↦ horizonFreeStep α (1 / 2) γ₄ (i - 1))
    (n := n) fun i hi ↦ (hr_bounds i (Finset.mem_Icc.mp hi).1).2.ne
  simpa only [show 1 + n + 1 = n + 2 by omega, show n + 2 - 1 = 1 + n by omega] using hrat

/-- **Theorem 5.2 one-step recurrence (`main.tex` eq. (5.17)–(5.18))**:
when `γ = a (k + 1) / A (k + 1)` satisfies `γ ^ 2 ≤ (1 - δ) * m / ((1 + δ) * L)`,
`e (k + 1) ≤ (1 - (1 / 2) * γ) * e k - (1 / 2) * γ * e k + (σ_sq / ((1 + δ) * m)) * γ ^ 2`. -/
theorem iada_v4_recurrence {k : ℕ} (hk : 1 ≤ k) (hm : 0 < m) (hmL : m ≤ L)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hσ : 0 ≤ σ_sq)
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1)
    (ha_pos : ∀ j ∈ Finset.Icc 1 (k + 1), 0 < a j)
    (hx_step : ∀ j ∈ Finset.Icc 2 (k + 1), ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m 0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ∈ Finset.Icc 1 (k + 1), ∀ s,
      y j s = iadaYStep m 0 a x0 (fun i ↦ x i s) (fun i ↦ y i s)
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s)) j)
    (hγ : (a (k + 1) / adaWeightSum a (k + 1)) ^ 2 ≤ (1 - δ) * m / ((1 + δ) * L)) :
    let γ := a (k + 1) / adaWeightSum a (k + 1)
    let e := fun j ↦ ∫ s, adaStochGap m 0 f g a x_star x0 x y ε j s ∂μ
    e (k + 1) ≤ (1 - (1 / 2) * γ) * e k - (1 / 2) * γ * e k +
      (σ_sq / ((1 + δ) * m)) * γ ^ 2 := by
  intro γ e
  have hL := hm.trans_le hmL
  have h1d : 0 < 1 + δ := by linarith
  have hst := iada_exp_step0 (x_star := x_star) (k := k + 1) (by omega) hm hf hsmooth hnoise
    hx1_mem hx_step hy_step ha1 ha_pos
  simp only [Nat.add_sub_cancel] at hst
  obtain ⟨hnid, hmid⟩ := iada_mn_id L δ hm a (k + 1)
  have hgk := ((satisfiesAdaptedGrowthCondition_iff.mp hgc) (k - 1)).2
  rw [show k - 1 + 2 = k + 1 by omega] at hgk
  have hmg := mul_le_mul_of_nonneg_left hgk (by rw [hnid]; positivity : 0 ≤ iadaNoiseSens m L a _)
  have hγL : (1 + δ) * L * γ ^ 2 ≤ m * (1 - δ) := by
    have h := mul_le_mul_of_nonneg_left hγ (mul_pos h1d hL).le
    have hsimp : (1 + δ) * L * ((1 - δ) * m / ((1 + δ) * L)) = m * (1 - δ) := by
      field_simp [hL.ne', h1d.ne']
    linarith
  have hmle : δ * iadaNoiseSens m L a (k + 1) - iadaMargin m L a (k + 1) ≤ 0 := by
    rw [hmid]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) (by positivity)
  have hnle : iadaNoiseSens m L a (k + 1) ≤ γ ^ 2 / ((1 + δ) * m) := by
    rw [hnid]
    have hγL_le : γ ^ 2 * L ≤ (1 - δ) * m / (1 + δ) := by
      rw [le_div_iff₀ h1d]; linarith
    have hsum : m + γ ^ 2 * L ≤ 2 * m / (1 + δ) := by
      have hid : m + (1 - δ) * m / (1 + δ) = 2 * m / (1 + δ) := by
        field_simp [h1d.ne']; ring
      linarith
    have hnum := mul_le_mul_of_nonneg_left hsum (sq_nonneg γ)
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * m ^ 2)
    have hsimp : γ ^ 2 * (2 * m / (1 + δ)) / (2 * m ^ 2) = γ ^ 2 / ((1 + δ) * m) := by
      field_simp [hm.ne', h1d.ne']
    linarith
  dsimp only [e, γ] at hst ⊢
  linarith [mul_nonpos_of_nonpos_of_nonneg hmle
      (integral_nonneg (μ := μ) fun s ↦ sq_nonneg ‖g (x (k + 1) s)‖),
    mul_le_mul_of_nonneg_right hnle hσ,
    show iadaNoiseSens m L a (k + 1) * (δ * ∫ s, ‖g (x (k + 1) s)‖ ^ 2 ∂μ + σ_sq) =
        (δ * iadaNoiseSens m L a (k + 1)) * ∫ s, ‖g (x (k + 1) s)‖ ^ 2 ∂μ +
        iadaNoiseSens m L a (k + 1) * σ_sq by ring,
    show (a (k + 1) / WS a (k + 1)) ^ 2 / ((1 + δ) * m) * σ_sq =
        σ_sq / ((1 + δ) * m) * (a (k + 1) / WS a (k + 1)) ^ 2 by ring]

private lemma iada_gamma4_props {m L δ : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hstrict : m * (1 - δ) < L * (1 + δ)) :
    let γ₄ := Real.sqrt ((1 + δ) * (L / m) / (1 - δ))
    0 < L ∧ 1 < γ₄ ∧ 0 < γ₄ ∧ (1 / 2 : ℝ) ≤ γ₄ ∧
      (1 / γ₄) ^ 2 = (1 - δ) * m / ((1 + δ) * L) ∧
      (1 / 2 : ℝ) / γ₄ = (1 / 2 : ℝ) * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m))) := by
  intro γ₄
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1pδ : 0 < 1 + δ := by linarith
  have hL : 0 < L := pos_of_mul_pos_left ((mul_pos hm h1mδ).trans hstrict) h1pδ.le
  have harg_gt1 : 1 < (1 + δ) * (L / m) / (1 - δ) := by
    rw [one_lt_div h1mδ, show (1 + δ) * (L / m) = L * (1 + δ) / m by ring, lt_div_iff₀ hm]
    linarith
  have hγ₄_gt1 : 1 < γ₄ := by
    dsimp only [γ₄]; conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one harg_gt1
  have hγ₄_pos : 0 < γ₄ := zero_lt_one.trans hγ₄_gt1
  have hinv_sq : (1 / γ₄) ^ 2 = (1 - δ) * m / ((1 + δ) * L) := by
    rw [one_div, inv_pow, Real.sq_sqrt (zero_lt_one.trans harg_gt1).le]
    field_simp [hm.ne', hL.ne', h1mδ.ne', h1pδ.ne']
  have hinv : 1 / γ₄ = Real.sqrt ((1 - δ) / ((1 + δ) * (L / m))) := by
    dsimp only [γ₄]; rw [one_div, ← Real.sqrt_inv, inv_div]
  exact ⟨hL, hγ₄_gt1, hγ₄_pos, by linarith, hinv_sq, by rw [div_eq_mul_one_div, hinv]⟩

private lemma iada_horizonFree_bridge {α : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hstrict : m * (1 - δ) < L * (1 + δ)) (hσ : 0 ≤ σ_sq)
    (hα0 : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ x_star)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1)
    (hr : ∀ j ≥ 1, a (j + 1) / adaWeightSum a (j + 1) =
      horizonFreeStep α (1 / 2) (Real.sqrt ((1 + δ) * (L / m) / (1 - δ))) j)
    (hx_step : ∀ j ≥ 2, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m 0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s,
      y j s = iadaYStep m 0 a x0 (fun i ↦ x i s) (fun i ↦ y i s)
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s)) j) :
    let γ₄ := Real.sqrt ((1 + δ) * (L / m) / (1 - δ))
    let e := fun j ↦ ∫ s, adaStochGap m 0 f g a x_star x0 x y ε j s ∂μ
    (∀ j ≥ 1, 0 ≤ e j) ∧
    (∀ j ≥ 1,
      e (j + 1) ≤ (1 - (1 / 2) * horizonFreeStep α (1 / 2) γ₄ j) * e j -
        (1 / 2) * horizonFreeStep α (1 / 2) γ₄ j * e j +
        (σ_sq / ((1 + δ) * m)) * (horizonFreeStep α (1 / 2) γ₄ j) ^ 2) ∧
    (∀ k ≥ 1,
      Integrable (fun s ↦
        f (weightedIterateAvg (horizonFreeWeight α γ₄ k) (fun t ↦ y t s) k) - f x_star) μ ∧
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight α γ₄ k)
          (fun t ↦ y t s) k) - f x_star) ∂μ ≤
        (1 / horizonFreeWeightSum α γ₄ k) *
          ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t * e t) := by
  intro γ₄ e
  obtain ⟨hL, hγ₄_gt1, hγ₄_pos, -, hinv_sq, -⟩ := iada_gamma4_props hm hδ0 hδ1 hstrict
  have hr_bd : ∀ j ≥ 1, 0 < a (j + 1) / WS a (j + 1) ∧
      a (j + 1) / WS a (j + 1) ≤ 1 / γ₄ ∧ a (j + 1) / WS a (j + 1) < 1 := fun j hj ↦ by
    rw [hr j hj]
    have hpos := horizonFreeStep_pos (α := α) (by norm_num : (0 : ℝ) < 1 / 2) hγ₄_pos hj
    have hle := horizonFreeStep_le_inv (γ₁ := 1 / 2) hα_le hγ₄_pos j
    exact ⟨hpos, hle, hle.trans_lt ((div_lt_one hγ₄_pos).mpr hγ₄_gt1)⟩
  have hap : ∀ n : ℕ, 0 < a (n + 1) ∧ 0 < WS a (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨ha1, by simpa using ha1⟩
    | succ m' ih =>
      obtain ⟨hr0, -, hr1⟩ := hr_bd (m' + 1) (by omega)
      have hAeq := adaWeightSum_eq_add_of_one_le a (k := m' + 2) (by omega)
      simp only [show m' + 2 - 1 = m' + 1 by omega] at hAeq
      have hne : WS a (m' + 2) ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hr0; linarith
      have hmul := div_mul_cancel₀ (a (m' + 2)) hne
      have hA2 : 0 < WS a (m' + 2) := by by_contra! hle; nlinarith [ih.2]
      exact ⟨by linarith [mul_pos hr0 hA2], hA2⟩
  have ha_pos : ∀ j ≥ 1, 0 < a j := fun j hj ↦ by
    simpa only [show j - 1 + 1 = j by omega] using (hap (j - 1)).1
  have hfc := strongConvexOn_convexOn hf hm.le
  have hys : ∀ k ≥ 1, ∀ j ∈ IC 1 k,
      Integrable (fun s ↦ f (y j s) - f x_star) μ ∧
      0 ≤ ∫ s, (f (y j s) - f x_star) ∂μ ∧
      ∫ s, (f (y j s) - f x_star) ∂μ ≤ e j ∧ 0 ≤ e j := by
    intro k hk j hj
    obtain ⟨hAk, hMk, hD⟩ := iada_pos_wts hm ha1 (K := k) fun i hi ↦ ha_pos i (iccB hi).1
    have hall := iada_memLp_and_gap_integrable (x_star := x_star) (k := k) hm.le hf hsmooth
      hnoise hx1_mem (fun i hi ↦ hx_step i (iccB hi).1) (fun i hi ↦ hy_step i (iccB hi).1)
      (fun i hi ↦ (hAk i hi).ne') hMk hD
    obtain ⟨-, -, hym, hyl, -, -, -, hGi⟩ := hall j hj
    have hp (s : Ω) : 0 ≤ f (y j s) - f x_star ∧
        f (y j s) - f x_star ≤ SG m 0 f g a x_star x0 x y ε j s := by
      rw [adaStochGap_apply]
      exact sub_le_adaGap_of_isMinOn x0 (fun i ↦ x i s) (fun i ↦ y i s) (fun i ↦ ε i (x i s) s) hf
        hsmooth.hasFDerivAt hmin (fun i hi ↦ (ha_pos i (iccB hi).1).le) (hAk j hj) (hMk j hj)
    have hij := (integrable_obj_of_memLp (𝒢.le j) hfc hsmooth hym hyl).2.sub
      (integrable_const (f x_star))
    have hnn : 0 ≤ ∫ s, (f (y j s) - f x_star) ∂μ := integral_nonneg fun s ↦ (hp s).1
    have hle := integral_mono hij hGi fun s ↦ (hp s).2
    exact ⟨hij, hnn, hle, hnn.trans hle⟩
  have he_nn : ∀ j ≥ 1, 0 ≤ e j := fun j hj ↦ (hys j hj j (memI hj le_rfl)).2.2.2
  have hrec : ∀ j ≥ 1,
      e (j + 1) ≤ (1 - (1 / 2) * horizonFreeStep α (1 / 2) γ₄ j) * e j -
        (1 / 2) * horizonFreeStep α (1 / 2) γ₄ j * e j +
        (σ_sq / ((1 + δ) * m)) * (horizonFreeStep α (1 / 2) γ₄ j) ^ 2 := fun j hj ↦ by
    have hsq : (a (j + 1) / WS a (j + 1)) ^ 2 ≤ (1 - δ) * m / ((1 + δ) * L) :=
      (pow_le_pow_left₀ (hr_bd j hj).1.le (hr_bd j hj).2.1 2).trans_eq hinv_sq
    have hraw := iada_v4_recurrence (x_star := x_star) (x0 := x0) hj hm hmL hδ0 hδ1 hσ hf hsmooth
      hnoise hgc hx1_mem ha1 (fun i hi ↦ ha_pos i (iccB hi).1)
      (fun i hi ↦ hx_step i (iccB hi).1) (fun i hi ↦ hy_step i (iccB hi).1) hsq
    dsimp only at hraw
    simpa only [hr j hj] using hraw
  refine ⟨he_nn, hrec, fun k hk ↦ ?_⟩
  obtain ⟨hAk, hMk, hD⟩ := iada_pos_wts hm ha1 (K := k) fun i hi ↦ ha_pos i (iccB hi).1
  have hall := iada_memLp_and_gap_integrable (x_star := x_star) (k := k) hm.le hf hsmooth hnoise
    hx1_mem (fun i hi ↦ hx_step i (iccB hi).1) (fun i hi ↦ hy_step i (iccB hi).1)
    (fun i hi ↦ (hAk i hi).ne') hMk hD
  have hW_pos : 0 < ∑ t ∈ IC 1 k, horizonFreeWeight α γ₄ k t := by
    rw [← horizonFreeWeightSum_def]; exact horizonFreeWeightSum_pos hα0 hγ₄_pos hk
  obtain ⟨-, hybi, hjn⟩ := integral_subopt_weightedIterateAvg_le hfc hsmooth x_star
    (fun t _ ↦ horizonFreeWeight_nonneg α γ₄ k t) hW_pos
    (fun t ht ↦ (hall t ht).2.2.1.mono (𝒢.le t))
    (fun t ht ↦ (hall t ht).2.2.2.1)
  have hsl := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hys k hk t ht).2.2.1
      (horizonFreeWeight_nonneg α γ₄ k t))
    (inv_nonneg.mpr hW_pos.le)
  refine ⟨hybi, (hjn.trans hsl).trans_eq ?_⟩
  rw [← horizonFreeWeightSum_def, one_div]

/-- **Theorem 5.2 (Explicit Non-Asymptotic Two-Phase Bound for iDAM+, `σ_sq ≥ 0`)**:
under the horizon-free schedule eq. (5.5) with `γ₁ = 1 / 2`, `γ₄ = √((1 + δ) * (L / m) / (1 - δ))`,
and `0 < α ≤ 1 / 2`, letting `k₀ = ⌈γ₄ / α⌉`, every horizon `k ≥ 1` simultaneously obeys explicit
Phase-1 and Phase-2 suboptimality bounds. -/
theorem iada_tail_averaging_nonasymptotic {α : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hstrict : m * (1 - δ) < L * (1 + δ)) (hσ : 0 ≤ σ_sq)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / 2)
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ x_star)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1)
    (hr : ∀ j ≥ 1, a (j + 1) / adaWeightSum a (j + 1) =
      horizonFreeStep α (1 / 2) (Real.sqrt ((1 + δ) * (L / m) / (1 - δ))) j)
    (hx_step : ∀ j ≥ 2, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m 0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s,
      y j s = iadaYStep m 0 a x0 (fun i ↦ x i s) (fun i ↦ y i s)
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s)) j) :
    let γ₄ := Real.sqrt ((1 + δ) * (L / m) / (1 - δ))
    let e1 := ∫ s, adaStochGap m 0 f g a x_star x0 x y ε 1 s ∂μ
    let k₀ := Nat.ceil (γ₄ / α)
    (∀ (k : ℕ), 1 ≤ k → α * (k : ℝ) < γ₄ →
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight α γ₄ k)
          (fun t ↦ y t s) k) - f x_star) ∂μ ≤
        (2 * γ₄) * e1 * Real.exp (-(k : ℝ) / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))) +
          (4 * γ₄ * σ_sq) / ((1 + δ) * m * α * (k : ℝ))) ∧
    (∀ (k : ℕ), 1 ≤ k → γ₄ ≤ α * (k : ℝ) →
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight α γ₄ k)
          (fun t ↦ y t s) k) - f x_star) ∂μ ≤
        (2 / ((k - k₀ + 1 : ℕ) : ℝ)) *
          ((γ₄ / (2 * α)) *
              (e1 * Real.exp (-((k₀ - 1 : ℕ) : ℝ) / 2 *
                  Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))) +
                2 * σ_sq / ((1 + δ) * m * γ₄)) +
            (2 * σ_sq / ((1 + δ) * m)) * (1 + Real.log (k : ℝ)))) := by
  intro γ₄ e1 k₀
  obtain ⟨-, -, hγ₄_pos, hγ₁₄, -, hratio⟩ := iada_gamma4_props hm hδ0 hδ1 hstrict
  have h1pδ : 0 < 1 + δ := by linarith
  obtain ⟨he_nn, hrec, hjensen⟩ := iada_horizonFree_bridge hm hmL hδ0 hδ1 hstrict hσ hα0.le hα_le
    hf hsmooth hmin hnoise hgc hx1_mem ha1 hr hx_step hy_step
  obtain ⟨hph1, hph2⟩ := horizonFree_averaging_nonasymptotic hα0 (by norm_num : (0 : ℝ) < 1 / 2)
    hγ₁₄ (by norm_num : (0 : ℝ) < 1 / 2) (by positivity) he_nn he_nn hrec
  have hexp_id : ∀ t : ℝ, -(1 / 2 : ℝ) * t / γ₄ =
      -t / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m))) := fun t ↦ by
    have h1 : -(1 / 2 : ℝ) * t / γ₄ = -t * ((1 / 2 : ℝ) / γ₄) := by ring
    rw [h1, hratio]; ring
  refine ⟨fun k hk hk_lt ↦ ?_, fun k hk hk_ge ↦ ?_⟩
  · have h1 := (hjensen k hk).2.trans (hph1 k hk hk_lt)
    rw [hexp_id (k : ℝ)] at h1
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    refine h1.trans_eq ?_
    dsimp only [γ₄, e1]
    field_simp [hm.ne', h1pδ.ne', hα0.ne', hkpos.ne']
    ring
  · have h1 := (hjensen k hk).2.trans (hph2 k hk hk_ge)
    rw [hexp_id ((k₀ - 1 : ℕ) : ℝ)] at h1
    have hk₀_le : k₀ ≤ k := by
      rw [← not_lt, Nat.lt_ceil, lt_div_iff₀' hα0]; exact not_lt.mpr hk_ge
    have hW_pos : (0 : ℝ) < ((k - k₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine h1.trans_eq ?_
    dsimp only [γ₄, e1, k₀] at hW_pos ⊢
    field_simp [hm.ne', h1pδ.ne', hα0.ne', hγ₄_pos.ne', hW_pos.ne']

/-- **Theorem 5.2 (`\label{thm:iADA-suffix-averaging}`, eq. (5.16))**:
for iDAM+ under the growth condition with `δ ∈ [0, 1)`, `m * (1 - δ) < L * (1 + δ)`, `σ_sq > 0`,
and the horizon-free schedule eq. (5.5) with `γ₁ = 1 / 2`,
`γ₄ = √((1 + δ) * (L / m) / (1 - δ))`, and any `0 < α ≤ 1 / 2`, there exists `C > 0` such that
simultaneously for ALL `k ≥ 1`,
`𝔼[f(ȳ_k) - f(x_star)] ≤ C * (exp(-(k / 2) * √((1 - δ) / ((1 + δ) * (L / m)))) +`
`(log k / k) * σ_sq)`. -/
theorem iada_tail_averaging {α : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hstrict : m * (1 - δ) < L * (1 + δ)) (hσ : 0 < σ_sq)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / 2)
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ x_star)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1)
    (hr : ∀ j ≥ 1, a (j + 1) / adaWeightSum a (j + 1) =
      horizonFreeStep α (1 / 2) (Real.sqrt ((1 + δ) * (L / m) / (1 - δ))) j)
    (hx_step : ∀ j ≥ 2, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m 0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s,
      y j s = iadaYStep m 0 a x0 (fun i ↦ x i s) (fun i ↦ y i s)
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s)) j) :
    let γ₄ := Real.sqrt ((1 + δ) * (L / m) / (1 - δ))
    ∃ C > 0, ∀ k ≥ 1,
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight α γ₄ k)
          (fun t ↦ y t s) k) - f x_star) ∂μ ≤
        C * (Real.exp (-(k : ℝ) / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))) +
          (Real.log (k : ℝ) / (k : ℝ)) * σ_sq) := by
  intro γ₄
  obtain ⟨-, -, -, hγ₁₄, -, hratio⟩ := iada_gamma4_props hm hδ0 hδ1 hstrict
  have h1pδ : 0 < 1 + δ := by linarith
  obtain ⟨he_nn, hrec, hjensen⟩ := iada_horizonFree_bridge hm hmL hδ0 hδ1 hstrict hσ.le
    hα0.le hα_le hf hsmooth hmin hnoise hgc hx1_mem ha1 hr hx_step hy_step
  obtain ⟨C0, hC0_pos, hC0⟩ := horizonFree_averaging_bound hα0 (by norm_num : (0 : ℝ) < 1 / 2)
    hγ₁₄ (by norm_num : (0 : ℝ) < 1 / 2) (by positivity) he_nn he_nn hrec
  set scale := max 1 (1 / ((1 + δ) * m))
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C0 * scale, mul_pos hC0_pos hscale_pos, fun k hk ↦ ?_⟩
  have h1 := (hjensen k hk).2.trans (hC0 k hk)
  have hexp_eq : -(1 / 2 : ℝ) * (k : ℝ) / γ₄ =
      -(k : ℝ) / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m))) := by
    have h0 : -(1 / 2 : ℝ) * (k : ℝ) / γ₄ = -(k : ℝ) * ((1 / 2 : ℝ) / γ₄) := by ring
    rw [h0, hratio]; ring
  rw [hexp_eq] at h1
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ht1 : Real.exp (-(k : ℝ) / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))) ≤
      scale * Real.exp (-(k : ℝ) / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))) :=
    le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
  have ht2 : σ_sq / ((1 + δ) * m) * Real.log (k : ℝ) / (k : ℝ) ≤
      scale * ((Real.log (k : ℝ) / (k : ℝ)) * σ_sq) := by
    have hrew : σ_sq / ((1 + δ) * m) * Real.log (k : ℝ) / (k : ℝ) =
        (1 / ((1 + δ) * m)) * ((Real.log (k : ℝ) / (k : ℝ)) * σ_sq) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC0_pos.le
  linarith [show C0 * (scale * Real.exp (-(k : ℝ) / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))) +
      scale * ((Real.log (k : ℝ) / (k : ℝ)) * σ_sq)) =
    C0 * scale * (Real.exp (-(k : ℝ) / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))) +
      (Real.log (k : ℝ) / (k : ℝ)) * σ_sq) by ring]

/-- **Theorem 5.2 (Noiseless / Over-Parameterized Regime, `α = 0, σ_sq = 0`)**:
choosing `α = 0` recovers the pure exponential rate
`exp(-(k / 2) * √((1 - δ) / ((1 + δ) * (L / m))))` simultaneously for all `k ≥ 1`. -/
theorem iada_tail_averaging_noiseless (hm : 0 < m) (hmL : m ≤ L)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hstrict : m * (1 - δ) < L * (1 + δ))
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f univ x_star)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2)) δ 0)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1)
    (hr : ∀ j ≥ 1, a (j + 1) / adaWeightSum a (j + 1) =
      horizonFreeStep 0 (1 / 2) (Real.sqrt ((1 + δ) * (L / m) / (1 - δ))) j)
    (hx_step : ∀ j ≥ 2, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m 0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s,
      y j s = iadaYStep m 0 a x0 (fun i ↦ x i s) (fun i ↦ y i s)
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s)) j) :
    let γ₄ := Real.sqrt ((1 + δ) * (L / m) / (1 - δ))
    let e1 := ∫ s, adaStochGap m 0 f g a x_star x0 x y ε 1 s ∂μ
    ∀ k ≥ 1,
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight 0 γ₄ k)
          (fun t ↦ y t s) k) - f x_star) ∂μ ≤
        (2 * γ₄) * e1 * Real.exp (-(k : ℝ) / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))) := by
  intro γ₄ e1 k hk
  obtain ⟨-, -, -, hγ₁₄, -, hratio⟩ := iada_gamma4_props hm hδ0 hδ1 hstrict
  obtain ⟨he_nn, hrec, hjensen⟩ := iada_horizonFree_bridge hm hmL hδ0 hδ1 hstrict le_rfl
    le_rfl (by norm_num) hf hsmooth hmin hnoise hgc hx1_mem ha1 hr hx_step hy_step
  have hrec0 : ∀ j ≥ 1,
      ∫ s, adaStochGap m 0 f g a x_star x0 x y ε (j + 1) s ∂μ ≤
        (1 - (1 / 2) * horizonFreeStep 0 (1 / 2) γ₄ j) *
            ∫ s, adaStochGap m 0 f g a x_star x0 x y ε j s ∂μ -
          (1 / 2) * horizonFreeStep 0 (1 / 2) γ₄ j *
            ∫ s, adaStochGap m 0 f g a x_star x0 x y ε j s ∂μ := fun j hj ↦ by
    simpa only [zero_div, zero_mul, add_zero] using hrec j hj
  have hnl := horizonFree_averaging_noiseless (by norm_num : (0 : ℝ) < 1 / 2) hγ₁₄
    (by norm_num : (0 : ℝ) < 1 / 2) he_nn he_nn hrec0 k hk
  have h1 := (hjensen k hk).2.trans hnl
  have hexp_eq : -(1 / 2 : ℝ) * (k : ℝ) / γ₄ =
      -(k : ℝ) / 2 * Real.sqrt ((1 - δ) / ((1 + δ) * (L / m))) := by
    have h0 : -(1 / 2 : ℝ) * (k : ℝ) / γ₄ = -(k : ℝ) * ((1 / 2 : ℝ) / γ₄) := by ring
    rw [h0, hratio]; ring
  rw [hexp_eq] at h1
  refine h1.trans_eq ?_
  ring

end Theorem52

end GrowthAndOptimalAveraging
end Papers.arxiv_2006_06782
