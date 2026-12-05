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
public import Papers.arxiv_2006_06782.RobustMomentum

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Robust Momentum Method: Potential Recursion (`Theorem 3.2`) and Rates (`Corollary 3.2`)

Coordinate-free Hilbert-space formalization of Section 3.2 and Appendix A of Chen–Na–Kolar
(`arXiv:2006.06782v4`): deterministic and stochastic Robust Momentum Method (RMM) Lyapunov
recursions, exact v4 potential recursion (`Theorem 3.2`), two-case accelerated convergence for
`δ = 0` and `δ ∈ (0, 1 / 4)` (`Corollary 3.2`), and sharp `O(ρ ^ (2 * k) + σ ^ 2)` expected
squared iterate convergence.

## Main declarations

- **Deterministic RMM**: `norm_grad_sub_tilted_sq_ge`, `norm_grad_sub_tilted_sq_ge_v4`,
  `rmmDetLyapunov`, `rmmDetLyapunov_nonneg`, `rmmDetLyapunov_step_le`,
  `rmmDetLyapunov_accelerated_le`.
- **Stochastic RMM (`Theorem 3.2`)**: `rmmMemGain`, `rmmMargin`, `rmmNoiseSens`,
  `rmmStochLyapunov`, `rmmV4Potential`, `rmm_memLp_and_lyapunov_integrable`,
  `rmm_v4_potential_step_le`, `rmm_hasRobustConvergence`,
  `exists_nontrivial_rmm_hasRobustConvergence`.
- **Accelerated rate & iterate convergence (`Corollary 3.2`)**: `rmmEta_le_one_add`, `rmmBeta_le`,
  `rmm_v4_noise_le_three_sq_add_one`, `rmm_iterate_unroll_eq`,
  `rmm_expected_norm_sub_sq_le_rho_sq`, `rmm_cor_case_a`, `rmm_cor_case_b`.

## Source correspondence

Read against `main.tex` (arXiv:2006.06782v4):

- Section 3.2 & Appendix A (`Theorem 3.2`, eqs. (3.13) and (3.15)):
  `rmmV4Potential`, `norm_grad_sub_tilted_sq_ge_v4`, `rmm_v4_potential_step_le`.
- Section 3.2 & Appendix A (`Corollary 3.2`, eq. (3.16) and iterate rate `O(ρ ^ (2 * k) + σ ^ 2)`):
  `rmmEta_le_one_add`, `rmmBeta_le`, `rmm_v4_noise_le_three_sq_add_one`,
  `rmm_expected_norm_sub_sq_le_rho_sq`, `rmm_cor_case_a`, `rmm_cor_case_b`.
-/
public section
noncomputable section
open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Real Set TauCeti Finset
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2006_06782

private lemma rmm_sc_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ m : ℝ}
    {f : E → ℝ} (hf : StrongConvexOn univ m f) (hτm : τ ≤ m) : StrongConvexOn univ τ f := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ (hf.2 hx hy ha hb hab).trans ?_⟩
  simp only [smul_eq_mul]
  have h1 : τ / 2 * ‖x - y‖ ^ 2 ≤ m / 2 * ‖x - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h2 : a * (b * (τ / 2 * ‖x - y‖ ^ 2)) ≤ a * (b * (m / 2 * ‖x - y‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hb) ha
  linarith

private def rμ : @Measure Bool ⊤ :=
  (2⁻¹ : ℝ≥0∞) • (@Measure.dirac Bool ⊤ true + @Measure.dirac Bool ⊤ false)
private lemma prob_rad : IsProbabilityMeasure rμ := by
  let : MeasurableSpace Bool := ⊤
  exact ⟨(by simp [rμ, ← two_mul] : rμ univ = 2 * 2⁻¹).trans
    (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)⟩
private lemma int_rad {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : Bool → F) : ∫ b, h b ∂rμ = (2⁻¹ : ℝ) • (h true + h false) := by
  let : MeasurableSpace Bool := ⊤; dsimp only [rμ]; rw [integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]; simp
private def pℱ (k₀ : ℕ) : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq k := if k ≤ k₀ then ⊥ else ⊤
  mono' _ _ _ := by dsimp only; split_ifs <;> [exact le_rfl; exact bot_le; omega; exact le_rfl]
  le' _ := le_top
private def pN {E : Type*} [AddCommGroup E] (k₀ : ℕ) (v₀ : E) : ℕ → E → Bool → E :=
  fun k _ b ↦ if k = k₀ then (if b then v₀ else -v₀) else 0
private def bTr {E : Type*} [AddCommGroup E] [Module ℝ E] (β η L : ℝ) (g : E → E) (k₀ : ℕ)
    (v₀ x0 : E) : ℕ → Bool → E × E
  | 0, _ => (x0, 0)
  | k + 1, b => let p := bTr β η L g k₀ v₀ x0 k b; let yk := rmmY β η p.1 p.2
    let z1 := rmmZNext β η L p.2 (g yk + pN k₀ v₀ k yk b); (p.1 + z1, z1)
private lemma bTr_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (β η L : ℝ) (g : E → E) (k₀ : ℕ)
    (v₀ x0 : E) : ∀ k ≤ k₀, ∀ b, bTr β η L g k₀ v₀ x0 k b = bTr β η L g k₀ v₀ x0 k true
  | 0, _, _ => rfl
  | k + 1, _, b => by simp [bTr, bTr_eq β η L g k₀ v₀ x0 k (by omega) b, pN, show k ≠ k₀ by omega]
private lemma pε_ok {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (β η L : ℝ) (g : E → E) (k₀ : ℕ) (v₀ x0 : E) : IsFilteredZeroMeanNoise rμ (pℱ k₀)
      (fun k b ↦ rmmY β η (bTr β η L g k₀ v₀ x0 k b).1 (bTr β η L g k₀ v₀ x0 k b).2)
      (pN k₀ v₀) := by
  let : MeasurableSpace Bool := ⊤; have := prob_rad; rw [isFilteredZeroMeanNoise_iff]; intro k
  have hm : StronglyMeasurable[pℱ k₀ k]
      (fun b ↦ rmmY β η (bTr β η L g k₀ v₀ x0 k b).1 (bTr β η L g k₀ v₀ x0 k b).2) := by
    by_cases hk : k ≤ k₀
    · rw [show pℱ k₀ k = ⊥ from by simp [pℱ, hk]]
      exact (show (fun b ↦ rmmY β η (bTr β η L g k₀ v₀ x0 k b).1
        (bTr β η L g k₀ v₀ x0 k b).2) = fun _ ↦ _ from funext fun b ↦ by
        rw [bTr_eq β η L g k₀ v₀ x0 k hk b]) ▸ stronglyMeasurable_const
    · rw [show pℱ k₀ k = ⊤ from by simp [pℱ, hk]]
      exact @StronglyMeasurable.of_discrete Bool _ ⊤ _ _ _ _
  rcases eq_or_ne k k₀ with rfl | hne
  · refine ⟨hm, (by rw [show pℱ k (k + 1) = ⊤ from by simp [pℱ]]; exact
      @StronglyMeasurable.of_discrete Bool _ ⊤ _ _ _ _), @MemLp.of_discrete Bool _ ⊤ 2 rμ _ _ _ _ _,
      ?_⟩; rw [show (fun b : Bool ↦ pN k v₀ k (rmmY β η (bTr β η L g k v₀ x0 k b).1
      (bTr β η L g k v₀ x0 k b).2) b) = fun b ↦ if b then v₀ else -v₀ from by ext; simp [pN],
      show pℱ k k = ⊥ from by simp [pℱ], condExp_bot, int_rad]; simp; rfl
  · have h0 : ∀ u : Bool → E, (fun b ↦ pN k₀ v₀ k (u b) b) = 0 := fun _ ↦ by ext; simp [pN, hne]
    refine ⟨hm, (h0 _) ▸ stronglyMeasurable_zero, (h0 _) ▸ MemLp.zero, ?_⟩
    rw [show (fun b ↦ pN k₀ v₀ k (rmmY β η (bTr β η L g k₀ v₀ x0 k b).1
      (bTr β η L g k₀ v₀ x0 k b).2) b) = 0 from h0 _, condExp_zero]
private lemma sq16 : sqrt ((16 / 25 : ℝ) * 1 / 4) = 2 / 5 := by
  rw [show (16 / 25 : ℝ) * 1 / 4 = (2 / 5 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]

section DeterministicRMM
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {g : E → E} {x_star : E} {θ m L ρ : ℝ}
/-- **Sharp tilted gradient-margin lower bound:** `(1 - θ) ^ 2 * ‖g y‖ ^ 2 ≤ ‖g y - θ m ỹ‖ ^ 2`. -/
theorem norm_grad_sub_tilted_sq_ge (hf : StrongConvexOn univ m f) (hd : ∀ u : E,
    HasFDerivAt f (innerSL ℝ (g u)) u) (hstar : g x_star = 0) (hm : 0 ≤ m) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (y : E) : (1 - θ) ^ 2 * ‖g y‖ ^ 2 ≤ ‖g y - (θ * m) • (y - x_star)‖ ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (by
    simpa only [hstar, sub_zero] using strongConvexOn_norm_grad_sub_ge hf hd y x_star) hθ0
  have h2 : ‖(θ * m) • (y - x_star)‖ = θ * (m * ‖y - x_star‖) := by
    rw [norm_smul, norm_of_nonneg (mul_nonneg hθ0 hm), mul_assoc]
  exact (by ring : (1 - θ) ^ 2 * ‖g y‖ ^ 2 = ((1 - θ) * ‖g y‖) ^ 2).trans_le (pow_le_pow_left₀
    (mul_nonneg (sub_nonneg.2 hθ1) (norm_nonneg _))
    (by linarith [norm_sub_norm_le (g y) ((θ * m) • (y - x_star))]) 2)

/-- **Tilted gradient lower bound (`Theorem 3.2`, Appendix A)**:
for `0 < m`, `0 < L`, `0 ≤ θ`,
`(1 - 2 * θ + (θ * m / L) ^ 2) * ‖g y‖ ^ 2 ≤ ‖g y - (θ * m) • (y - x_star)‖ ^ 2`. -/
theorem norm_grad_sub_tilted_sq_ge_v4 (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0) (hm : 0 < m) (hL : 0 < L)
    (hθ0 : 0 ≤ θ) (y : E) :
    (1 - 2 * θ + (θ * m / L) ^ 2) * ‖g y‖ ^ 2 ≤ ‖g y - (θ * m) • (y - x_star)‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hθ0 hm.le), mul_pow,
    real_inner_smul_right]
  have hlip : ‖g y‖ ≤ L * ‖y - x_star‖ := by
    simpa only [hstar, sub_zero] using hsmooth.lipschitz y x_star
  have hlow_norm : (θ * m / L) ^ 2 * ‖g y‖ ^ 2 ≤ (θ * m) ^ 2 * ‖y - x_star‖ ^ 2 := by
    have h1 : ‖g y‖ ^ 2 ≤ (L * ‖y - x_star‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (θ * m / L))
    have h3 : (θ * m / L) ^ 2 * (L * ‖y - x_star‖) ^ 2 = (θ * m) ^ 2 * ‖y - x_star‖ ^ 2 := by
      field_simp [hL.ne']
    linarith
  have hcoer : m * ‖y - x_star‖ ≤ ‖g y‖ := by
    simpa only [hstar, sub_zero] using
      strongConvexOn_norm_grad_sub_ge hf hsmooth.hasFDerivAt y x_star
  have hin_le : m * ⟪g y, y - x_star⟫_ℝ ≤ ‖g y‖ ^ 2 := by
    have hcs := real_inner_le_norm (g y) (y - x_star)
    have h1 : m * ⟪g y, y - x_star⟫_ℝ ≤ ‖g y‖ * (m * ‖y - x_star‖) := by nlinarith
    have h2 : ‖g y‖ * (m * ‖y - x_star‖) ≤ ‖g y‖ * ‖g y‖ :=
      mul_le_mul_of_nonneg_left hcoer (norm_nonneg _)
    nlinarith
  have h2θ : 2 * (θ * m * ⟪g y, y - x_star⟫_ℝ) ≤ 2 * θ * ‖g y‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hin_le (mul_nonneg zero_le_two hθ0)
    linarith
  linarith
/-- Deterministic Lyapunov potential `λ * ‖rmmState ρ x_star x z‖ ^ 2 + iqcResidual ... y_prev`. -/
def rmmDetLyapunov (f : E → ℝ) (g : E → E) (x_star : E) (θ m L ρ : ℝ) (x y_prev z : E) : ℝ :=
  rmmLambda θ m L ρ * ‖rmmState ρ x_star x z‖ ^ 2 + iqcResidual f g x_star θ m L y_prev
theorem rmmDetLyapunov_def (f : E → ℝ) (g : E → E) (x_star : E) (θ m L ρ : ℝ) : rmmDetLyapunov f g
    x_star θ m L ρ = fun x y_prev z ↦ rmmLambda θ m L ρ * ‖rmmState ρ x_star x z‖ ^ 2 +
      iqcResidual f g x_star θ m L y_prev := by rfl
@[simp, grind =] theorem rmmDetLyapunov_apply (f : E → ℝ) (g : E → E) (x_star : E) (θ m L ρ : ℝ)
    (x y_prev z : E) : rmmDetLyapunov f g x_star θ m L ρ x y_prev z = rmmLambda θ m L ρ *
      ‖rmmState ρ x_star x z‖ ^ 2 + iqcResidual f g x_star θ m L y_prev := by rfl
private lemma rmm_win (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L) (hlo : 1 - sqrt (θ * m / L) ≤ ρ)
    (hhi : ρ ≤ sqrt (1 - θ * m / L)) :
    0 < L ∧ 0 < ρ ∧ ρ < 1 ∧ 0 ≤ rmmNu θ m L ρ ∧ 0 ≤ rmmLambda θ m L ρ := by
  obtain ⟨h0_lo, _, _, h1⟩ := rmm_positivity_window_chain hθ hm hθmL
  have hL := (mul_pos hθ hm).trans hθmL; have hρ0 := h0_lo.trans_le hlo; have hρ1 := hhi.trans_lt h1
  exact ⟨hL, hρ0, hρ1, (rmmNu_nonneg_iff hθ hm hL hρ0).2 <| (pow_le_pow_left₀ (sub_nonneg.2 hρ1.le)
      (by linarith) 2).trans_eq (sq_sqrt (div_pos (mul_pos hθ hm) hL).le),
    (rmmLambda_nonneg_iff hθ hm hL hρ0 hρ1).2 <| (pow_le_pow_left₀ hρ0.le hhi 2).trans_eq
      (sq_sqrt (sub_pos.2 ((div_lt_one hL).2 hθmL)).le)⟩
/-- Nonnegativity of `rmmDetLyapunov` on `1 - √(θ * m / L) ≤ ρ ≤ √(1 - θ * m / L)`. -/
theorem rmmDetLyapunov_nonneg (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g)
    (hstar : g x_star = 0) (hm : 0 < m) (hmL : m ≤ L) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθmL : θ * m < L) (hlo : 1 - sqrt (θ * m / L) ≤ ρ) (hhi : ρ ≤ sqrt (1 - θ * m / L))
    (x y_prev z : E) : 0 ≤ rmmDetLyapunov f g x_star θ m L ρ x y_prev z := by
  rw [rmmDetLyapunov_apply]; exact add_nonneg (mul_nonneg (rmm_win hθ0 hm hθmL hlo hhi).2.2.2.2
    (sq_nonneg _)) (iqcResidual_nonneg hf hsmooth hstar hm.le hmL hθ1 y_prev)
/-- **One-step deterministic RMM Lyapunov contraction (`main.tex` lines 474–476).** -/
theorem rmmDetLyapunov_step_le {x z y : ℕ → E} (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0) (hm : 0 < m) (hmL : m ≤ L)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθmL : θ * m < L) (hlo : 1 - sqrt (θ * m / L) ≤ ρ)
    (hhi : ρ ≤ sqrt (1 - θ * m / L)) (hz : ∀ j, z (j + 1) = rmmZNext (rmmBeta θ m L ρ)
      (rmmEta θ m L ρ) L (z j) (g (y j))) (hx : ∀ j, x (j + 1) = x j + z (j + 1))
    (hy : ∀ j, y j = rmmY (rmmBeta θ m L ρ) (rmmEta θ m L ρ) (x j) (z j)) (k : ℕ) :
    rmmDetLyapunov f g x_star θ m L ρ (x (k + 2)) (y (k + 1)) (z (k + 2)) ≤
      ρ ^ 2 * rmmDetLyapunov f g x_star θ m L ρ (x (k + 1)) (y k) (z (k + 1)) -
        rmmNu θ m L ρ * (1 - θ) ^ 2 * ‖g (y (k + 1))‖ ^ 2 := by
  obtain ⟨_, hρ0, hρ1, hnu, _⟩ := rmm_win hθ0 hm hθmL hlo hhi; simp only [rmmDetLyapunov_apply]
  linarith [rmm_trajectory_lme (x := x) (z := z) (y := y) (ω := fun j ↦ g (y j)) hθ0 hm hθmL hρ0
      hρ1 (fun j ↦ by rw [hz j, rmmZNext_apply]) hx (fun j ↦ by
        rw [hy j, rmmY_apply, ← rmmAlpha_apply]) x_star k,
    iqc_two_point_lower_bound hf hsmooth hstar hm.le hmL hθ1 hρ0.le hρ1.le (y (k + 1)) (y k),
    mul_le_mul_of_nonneg_left (norm_grad_sub_tilted_sq_ge hf hsmooth.hasFDerivAt hstar hm.le hθ0.le
      hθ1 (y (k + 1))) hnu]
/-- **Accelerated deterministic RMM convergence at `θ = 1` (`main.tex` lines 474–476).** -/
theorem rmmDetLyapunov_accelerated_le {x z y : ℕ → E} (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0) (hm : 0 < m) (hmL : m < L)
    (hlo : 1 - sqrt (m / L) ≤ ρ) (hhi : ρ ≤ 1 - m / L) (hz : ∀ j, z (j + 1) =
      rmmZNext (rmmBeta 1 m L ρ) (rmmEta 1 m L ρ) L (z j) (g (y j)))
    (hx : ∀ j, x (j + 1) = x j + z (j + 1))
    (hy : ∀ j, y j = rmmY (rmmBeta 1 m L ρ) (rmmEta 1 m L ρ) (x j) (z j)) (k : ℕ) :
    rmmDetLyapunov f g x_star 1 m L ρ (x (k + 1)) (y k) (z (k + 1)) ≤
      (ρ ^ 2) ^ k * rmmDetLyapunov f g x_star 1 m L ρ (x 1) (y 0) (z 1) ∧
    rmmDetLyapunov f g x_star 1 m L ρ (x (k + 1)) (y k) (z (k + 1)) ≤
      ρ ^ k * rmmDetLyapunov f g x_star 1 m L ρ (x 1) (y 0) (z 1) := by
  have hθmL : 1 * m < L := by linarith
  have hlo1 : 1 - sqrt (1 * m / L) ≤ ρ := by simpa only [one_mul] using hlo
  have hhi1 := (by simpa only [one_mul] using hhi : ρ ≤ 1 - 1 * m / L).trans
    (rmm_positivity_window_chain zero_lt_one hm hθmL).2.2.1.le
  have hpow : rmmDetLyapunov f g x_star 1 m L ρ (x (k + 1)) (y k) (z (k + 1)) ≤
      (ρ ^ 2) ^ k * rmmDetLyapunov f g x_star 1 m L ρ (x 1) (y 0) (z 1) := by
    induction k with | zero => simp | succ n ih =>
      have hst := rmmDetLyapunov_step_le hf hsmooth hstar hm hmL.le zero_lt_one le_rfl hθmL hlo1
        hhi1 hz hx hy n
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero] at hst
      rw [pow_succ']; linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)]
  obtain ⟨_, _, hρ1, _⟩ := rmm_win zero_lt_one hm hθmL hlo1 hhi1
  exact ⟨hpow, hpow.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg ρ) (by nlinarith)
    k) (rmmDetLyapunov_nonneg hf hsmooth hstar hm hmL.le zero_lt_one le_rfl hθmL hlo1 hhi1 _ _ _))⟩
end DeterministicRMM

section StochasticRMM
/-- Momentum-memory noise gain `((L - θ * m) / L) * (rmmEta θ m L ρ + rmmBeta θ m L ρ)`. -/
def rmmMemGain (θ m L ρ : ℝ) : ℝ := ((L - θ * m) / L) * (rmmEta θ m L ρ + rmmBeta θ m L ρ)
theorem rmmMemGain_def :
    rmmMemGain = fun θ m L ρ ↦ ((L - θ * m) / L) * (rmmEta θ m L ρ + rmmBeta θ m L ρ) := by rfl
@[simp, grind =] theorem rmmMemGain_apply (θ m L ρ : ℝ) :
    rmmMemGain θ m L ρ = ((L - θ * m) / L) * (rmmEta θ m L ρ + rmmBeta θ m L ρ) := by rfl
/-- Repaired RMM robustness gradient margin `rmmNu θ m L ρ * (1 - θ) ^ 2`. -/
def rmmMargin (θ m L ρ : ℝ) : ℝ := rmmNu θ m L ρ * (1 - θ) ^ 2
theorem rmmMargin_def : rmmMargin = fun θ m L ρ ↦ rmmNu θ m L ρ * (1 - θ) ^ 2 := by rfl
@[simp, grind =] theorem rmmMargin_apply (θ m L ρ : ℝ) :
    rmmMargin θ m L ρ = rmmNu θ m L ρ * (1 - θ) ^ 2 := by rfl
/-- Repaired RMM noise sensitivity `1 - rmmNu θ m L ρ + rmmMemGain θ m L ρ`. -/
def rmmNoiseSens (θ m L ρ : ℝ) : ℝ := 1 - rmmNu θ m L ρ + rmmMemGain θ m L ρ
theorem rmmNoiseSens_def :
    rmmNoiseSens = fun θ m L ρ ↦ 1 - rmmNu θ m L ρ + rmmMemGain θ m L ρ := by rfl
@[simp, grind =] theorem rmmNoiseSens_apply (θ m L ρ : ℝ) :
    rmmNoiseSens θ m L ρ = 1 - rmmNu θ m L ρ + rmmMemGain θ m L ρ := by rfl
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Repaired stochastic Lyapunov potential for RMM at shifted step `n`. -/
def rmmStochLyapunov (f : E → ℝ) (g : E → E) (x_star : E) (θ m L ρ : ℝ) (x y z : ℕ → Ω → E)
    (ε : ℕ → E → Ω → E) (n : ℕ) (s : Ω) : ℝ :=
  rmmLambda θ m L ρ * ‖rmmState ρ x_star (x (n + 1) s) (z (n + 1) s)‖ ^ 2 +
    iqcResidual f g x_star θ m L (y n s) + rmmMemGain θ m L ρ * ‖ε n (y n s) s‖ ^ 2
theorem rmmStochLyapunov_def (f : E → ℝ) (g : E → E) (x_star : E) (θ m L ρ : ℝ)
    (x y z : ℕ → Ω → E) (ε : ℕ → E → Ω → E) (n : ℕ) : rmmStochLyapunov f g x_star θ m L ρ x y z ε
      n = fun s ↦ rmmLambda θ m L ρ * ‖rmmState ρ x_star (x (n + 1) s) (z (n + 1) s)‖ ^ 2 +
      iqcResidual f g x_star θ m L (y n s) + rmmMemGain θ m L ρ * ‖ε n (y n s) s‖ ^ 2 := by rfl
@[simp, grind =] theorem rmmStochLyapunov_apply (f : E → ℝ) (g : E → E) (x_star : E) (θ m L ρ : ℝ)
    (x y z : ℕ → Ω → E) (ε : ℕ → E → Ω → E) (n : ℕ) (s : Ω) : rmmStochLyapunov f g x_star θ m L ρ x
      y z ε n s = rmmLambda θ m L ρ * ‖rmmState ρ x_star (x (n + 1) s) (z (n + 1) s)‖ ^ 2 +
      iqcResidual f g x_star θ m L (y n s) + rmmMemGain θ m L ρ * ‖ε n (y n s) s‖ ^ 2 := by rfl
private lemma beta_pos {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L) (hρ0 : 0 < ρ) :
    0 < rmmBeta θ m L ρ := by
  rw [rmmBeta_apply]; have hθm := mul_pos hθ hm
  exact div_pos (mul_pos (div_pos (hθm.trans hθmL) hθm) (pow_pos hρ0 3))
    (sub_pos.2 ((one_lt_div hθm).2 hθmL))
private lemma memGain_pos {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < rmmMemGain θ m L ρ := by
  have hL := (mul_pos hθ hm).trans hθmL; rw [rmmMemGain_apply]
  exact mul_pos (div_pos (sub_pos.2 hθmL) hL)
    (add_pos (rmmEta_pos hθ hm hL hρ0 hρ1) (beta_pos hθ hm hθmL hρ0))
private lemma tilt_lip {f : E → ℝ} {g : E → E} {xs : E} {θ m L : ℝ} (hf : StrongConvexOn univ m f)
    (hsm : HasLipschitzGrad L f g) (hm : 0 < m) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθmL : θ * m < L)
    (u v : E) : ‖(g u - (θ * m) • (u - xs)) - (g v - (θ * m) • (v - xs))‖ ≤ (L - θ * m) * ‖u - v‖
    := by
  have hθm := mul_pos hθ0 hm; have hL := hθm.trans hθmL; have hsum := add_pos hθm hL
  have hmul := mul_le_mul_of_nonneg_left (nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
    hθm hL (rmm_sc_mono hf (mul_le_of_le_one_left hm.le hθ1)) hsm u v) hsum.le
  rw [show (θ * m + L) * ((θ * m) * L / (θ * m + L) * ‖u - v‖ ^ 2 + 1 / (θ * m + L) *
    ‖g u - g v‖ ^ 2) = (θ * m) * L * ‖u - v‖ ^ 2 + ‖g u - g v‖ ^ 2 by
      have := hsum.ne'; field_simp] at hmul
  set d := (g u - (θ * m) • (u - xs)) - (g v - (θ * m) • (v - xs))
  have hd_eq : d = (g u - g v) - (θ * m) • (u - v) := by dsimp only [d]; module
  generalize g u - g v = a at hmul hd_eq; generalize u - v = b at hmul hd_eq ⊢
  have : ‖d‖ ^ 2 - (L - θ * m) * ⟪d, b⟫_ℝ = ‖a‖ ^ 2 + (θ * m) * L * ‖b‖ ^ 2 -
      (θ * m + L) * ⟪a, b⟫_ℝ := by
    rw [hd_eq, norm_sub_sq_real, norm_smul, norm_of_nonneg hθm.le, mul_pow, real_inner_smul_right,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hcs : ‖d‖ ^ 2 ≤ (L - θ * m) * (‖d‖ * ‖b‖) :=
    (by linarith : ‖d‖ ^ 2 ≤ _).trans (mul_le_mul_of_nonneg_left (real_inner_le_norm d b)
      (sub_pos.2 hθmL).le)
  rcases eq_or_ne ‖d‖ 0 with hd0 | hd0
  · rw [hd0]; exact mul_nonneg (sub_pos.2 hθmL).le (norm_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0))

section MeasurableStochastic
variable [m0 : MeasurableSpace Ω] {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {f : E → ℝ} {g : E → E} {x_star : E} {θ m L ρ : ℝ} {x z y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
private lemma int_lin3 {a c : ℝ} {f1 f2 f3 : Ω → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) : ∫ s, (a * f1 s + f2 s + c * f3 s) ∂μ =
      a * ∫ s, f1 s ∂μ + ∫ s, f2 s ∂μ + c * ∫ s, f3 s ∂μ := by
  have h12 : Integrable (fun s ↦ a * f1 s + f2 s) μ := (h1.const_mul a).add h2
  rw [integral_add h12 (h3.const_mul c), integral_add (h1.const_mul a) h2, integral_const_mul,
    integral_const_mul]
private lemma int_lin4 {a b c d : ℝ} {f1 f2 f3 f4 : Ω → ℝ} (h1 : Integrable f1 μ)
    (h2 : Integrable f2 μ) (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) :
    ∫ s, (a * f1 s + b * f2 s - c * f3 s + d * f4 s) ∂μ =
      a * ∫ s, f1 s ∂μ + b * ∫ s, f2 s ∂μ - c * ∫ s, f3 s ∂μ + d * ∫ s, f4 s ∂μ := by
  have h12 : Integrable (fun s ↦ a * f1 s + b * f2 s) μ := (h1.const_mul a).add (h2.const_mul b)
  have h123 : Integrable (fun s ↦ a * f1 s + b * f2 s - c * f3 s) μ := h12.sub (h3.const_mul c)
  rw [integral_add h123 (h4.const_mul d), integral_sub h12 (h3.const_mul c),
    integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
private lemma rmm_iter_memLp [IsFiniteMeasure μ] (hsm : HasLipschitzGrad L f g)
    (hx0m : StronglyMeasurable[𝒢 0] (x 0)) (hz0m : StronglyMeasurable[𝒢 0] (z 0))
    (hx0p : MemLp (x 0) 2 μ) (hz0p : MemLp (z 0) 2 μ) (hnoise : IsFilteredZeroMeanNoise μ 𝒢 y ε)
    (hzs : ∀ j s, z (j + 1) s = rmmZNext (rmmBeta θ m L ρ) (rmmEta θ m L ρ) L (z j s)
      (g (y j s) + ε j (y j s) s)) (hxs : ∀ j s, x (j + 1) s = x j s + z (j + 1) s)
    (hys : ∀ j s, y j s = rmmY (rmmBeta θ m L ρ) (rmmEta θ m L ρ) (x j s) (z j s)) (n : ℕ) :
    StronglyMeasurable[𝒢 n] (x n) ∧ StronglyMeasurable[𝒢 n] (z n) ∧ MemLp (x n) 2 μ ∧
      MemLp (z n) 2 μ ∧ MemLp (y n) 2 μ ∧ StronglyMeasurable[𝒢 n] (fun s ↦ g (y n s)) ∧
      MemLp (fun s ↦ g (y n s)) 2 μ := by
  have hy_eq : ∀ j, y j = fun s ↦ x j s + (rmmBeta θ m L ρ / rmmEta θ m L ρ) • z j s :=
    fun j ↦ funext fun s ↦ by rw [hys j s, rmmY_apply]
  induction n with
  | zero =>
    have hy0 : MemLp (y 0) 2 μ := hy_eq 0 ▸ hx0p.add (hz0p.const_smul _)
    obtain ⟨gm, gp⟩ := memLp_grad_of_memLp (𝒢.le 0) hsm (hnoise 0).1 hy0
    exact ⟨hx0m, hz0m, hx0p, hz0p, hy0, gm, gp⟩
  | succ n ih =>
    obtain ⟨xm, zm, xp, zp, _, gm, gp⟩ := ih; obtain ⟨_, εm, εp, _⟩ := hnoise n
    have hl := 𝒢.mono n.le_succ
    have hz1 : z (n + 1) = fun s ↦ rmmBeta θ m L ρ • z n s -
        (rmmEta θ m L ρ / L) • (g (y n s) + ε n (y n s) s) :=
      funext fun s ↦ by rw [hzs n s, rmmZNext_apply]
    have z1m : StronglyMeasurable[𝒢 (n + 1)] (z (n + 1)) :=
      hz1 ▸ ((zm.mono hl).const_smul _).sub (((gm.mono hl).add εm).const_smul _)
    have z1p : MemLp (z (n + 1)) 2 μ := hz1 ▸ (zp.const_smul _).sub ((gp.add εp).const_smul _)
    have x1m : StronglyMeasurable[𝒢 (n + 1)] (x (n + 1)) := (funext (hxs n)) ▸ (xm.mono hl).add z1m
    have x1p : MemLp (x (n + 1)) 2 μ := (funext (hxs n)) ▸ xp.add z1p
    have y1p : MemLp (y (n + 1)) 2 μ := hy_eq (n + 1) ▸ x1p.add (z1p.const_smul _)
    obtain ⟨g1m, g1p⟩ := memLp_grad_of_memLp (𝒢.le (n + 1)) hsm (hnoise (n + 1)).1 y1p
    exact ⟨x1m, z1m, x1p, z1p, y1p, g1m, g1p⟩
/-- **Inductive `L²` iterate propagation and Lyapunov measurability/integrability for RMM.** -/
theorem rmm_memLp_and_lyapunov_integrable [IsFiniteMeasure μ] (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad L f g) (hm : 0 ≤ m)
    (hx0_meas : StronglyMeasurable[𝒢 0] (x 0)) (hz0_meas : StronglyMeasurable[𝒢 0] (z 0))
    (hx0_mem : MemLp (x 0) 2 μ) (hz0_mem : MemLp (z 0) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 y ε)
    (hz_step : ∀ j s, z (j + 1) s = rmmZNext (rmmBeta θ m L ρ) (rmmEta θ m L ρ) L (z j s)
      (g (y j s) + ε j (y j s) s)) (hx_step : ∀ j s, x (j + 1) s = x j s + z (j + 1) s)
    (hy_step : ∀ j s, y j s = rmmY (rmmBeta θ m L ρ) (rmmEta θ m L ρ) (x j s) (z j s)) (k : ℕ) :
    StronglyMeasurable[𝒢 k] (x k) ∧ StronglyMeasurable[𝒢 k] (z k) ∧ MemLp (x k) 2 μ ∧
      MemLp (z k) 2 μ ∧ MemLp (y k) 2 μ ∧ StronglyMeasurable[𝒢 k] (fun s ↦ g (y k s)) ∧
      MemLp (fun s ↦ g (y k s)) 2 μ ∧
      MemLp (fun s ↦ rmmState ρ x_star (x (k + 1) s) (z (k + 1) s)) 2 μ ∧
      Integrable (fun s ↦ iqcResidual f g x_star θ m L (y k s)) μ ∧
      StronglyMeasurable[adaShiftFiltration 𝒢 1 k]
        (rmmStochLyapunov f g x_star θ m L ρ x y z ε k) ∧
      Integrable (rmmStochLyapunov f g x_star θ m L ρ x y z ε k) μ := by
  have hiter := rmm_iter_memLp hsmooth hx0_meas hz0_meas hx0_mem hz0_mem hnoise hz_step hx_step
    hy_step
  obtain ⟨xm, zm, xp, zp, yp, gm, gp⟩ := hiter k; obtain ⟨x1m, z1m, x1p, z1p, _⟩ := hiter (k + 1)
  obtain ⟨ym, εm, εp, _⟩ := hnoise k
  obtain ⟨fm, fi⟩ := integrable_obj_of_memLp (𝒢.le k) (strongConvexOn_convexOn hf hm)
    hsmooth ym yp
  have w_eq : (fun s ↦ rmmState ρ x_star (x (k + 1) s) (z (k + 1) s)) =
      fun s ↦ (1 - ρ ^ 2) • (x (k + 1) s - x_star) + ρ ^ 2 • z (k + 1) s :=
    funext fun _ ↦ rmmState_apply _ _ _ _
  have wm : StronglyMeasurable[𝒢 (k + 1)]
      (fun s ↦ rmmState ρ x_star (x (k + 1) s) (z (k + 1) s)) :=
    w_eq ▸ ((x1m.sub stronglyMeasurable_const).const_smul _).add (z1m.const_smul _)
  have wp : MemLp (fun s ↦ rmmState ρ x_star (x (k + 1) s) (z (k + 1) s)) 2 μ :=
    w_eq ▸ ((x1p.sub (memLp_const x_star)).const_smul _).add (z1p.const_smul _)
  have q_eq : (fun s ↦ iqcResidual f g x_star θ m L (y k s)) = fun s ↦ (L - θ * m) * (f (y k s) -
      f x_star - (θ * m / 2) * ‖y k s - x_star‖ ^ 2) -
      (1 / 2) * ‖g (y k s) - (θ * m) • (y k s - x_star)‖ ^ 2 := by
    ext s; rw [iqcResidual_apply, tiltedSubopt_apply]; ring
  have qm : StronglyMeasurable[𝒢 (k + 1)] (fun s ↦ iqcResidual f g x_star θ m L (y k s)) :=
    q_eq ▸ ((((fm.sub stronglyMeasurable_const).sub (((ym.sub stronglyMeasurable_const).norm).pow
      2 |>.const_mul _)).const_mul _).sub (((gm.sub ((ym.sub
      stronglyMeasurable_const).const_smul _)).norm).pow 2 |>.const_mul _)).mono (𝒢.mono k.le_succ)
  have qi : Integrable (fun s ↦ iqcResidual f g x_star θ m L (y k s)) μ := q_eq ▸
    ((((fi.sub (integrable_const _)).sub (((yp.sub (memLp_const x_star)).integrable_norm_pow
      two_ne_zero).const_mul _)).const_mul _).sub (((gp.sub ((yp.sub
      (memLp_const x_star)).const_smul _)).integrable_norm_pow two_ne_zero).const_mul _))
  exact ⟨xm, zm, xp, zp, yp, gm, gp, wp, qi,
    by rw [adaShiftFiltration_apply, rmmStochLyapunov_def]; exact
      ((((wm.norm).pow 2).const_mul _).add qm).add (((εm.norm).pow 2).const_mul _),
    by rw [rmmStochLyapunov_def]; exact (((wp.integrable_norm_pow two_ne_zero).const_mul _).add
      qi).add ((εp.integrable_norm_pow two_ne_zero).const_mul _)⟩
private lemma stochLyap_step_le [CompleteSpace E] [IsFiniteMeasure μ] (hf : StrongConvexOn univ m f)
    (hsm : HasLipschitzGrad L f g) (hstar : g x_star = 0) (hm : 0 < m) (hmL : m ≤ L)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθmL : θ * m < L) (hlo : 1 - sqrt (θ * m / L) ≤ ρ)
    (hhi : ρ ≤ sqrt (1 - θ * m / L)) (hx0m : StronglyMeasurable[𝒢 0] (x 0))
    (hz0m : StronglyMeasurable[𝒢 0] (z 0)) (hx0p : MemLp (x 0) 2 μ) (hz0p : MemLp (z 0) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 y ε)
    (hzs : ∀ j s, z (j + 1) s = rmmZNext (rmmBeta θ m L ρ) (rmmEta θ m L ρ) L (z j s)
      (g (y j s) + ε j (y j s) s)) (hxs : ∀ j s, x (j + 1) s = x j s + z (j + 1) s)
    (hys : ∀ j s, y j s = rmmY (rmmBeta θ m L ρ) (rmmEta θ m L ρ) (x j s) (z j s)) (n : ℕ) :
    0 ≤ ∫ s, rmmStochLyapunov f g x_star θ m L ρ x y z ε n s ∂μ ∧
      ∫ s, rmmStochLyapunov f g x_star θ m L ρ x y z ε (n + 1) s ∂μ ≤
        ρ ^ 2 * ∫ s, rmmStochLyapunov f g x_star θ m L ρ x y z ε n s ∂μ -
          rmmMargin θ m L ρ * ∫ s, ‖g (y (n + 1) s)‖ ^ 2 ∂μ +
          rmmNoiseSens θ m L ρ * ∫ s, ‖ε (n + 1) (y (n + 1) s) s‖ ^ 2 ∂μ := by
  obtain ⟨hL, hρ0, hρ1, hnu_nn, hlam_nn⟩ := rmm_win hθ0 hm hθmL hlo hhi
  have hmem_pos := memGain_pos hθ0 hm hθmL hρ0 hρ1
  let hreg := rmm_memLp_and_lyapunov_integrable (x_star := x_star) hf hsm hm.le hx0m hz0m hx0p hz0p
    hnoise hzs hxs hys
  obtain ⟨hxnm, hznm, hxnp, hznp, _, hgnm, hgnp, hw1p, hiqcni, _, _⟩ := hreg n
  obtain ⟨hx1m, hz1m, hx1p, hz1p, hy1p, hg1m, hg1p, hw2p, hiqc1i, _, _⟩ := hreg (n + 1)
  obtain ⟨_, _, henp, hen_ce⟩ := hnoise n; obtain ⟨_, _, he1p, he1_ce⟩ := hnoise (n + 1)
  refine ⟨integral_nonneg fun s ↦ ?_, ?_⟩
  · rw [rmmStochLyapunov_apply]; exact add_nonneg (add_nonneg (mul_nonneg hlam_nn (sq_nonneg _))
      (iqcResidual_nonneg hf hsm hstar hm.le hmL hθ1 (y n s)))
      (mul_nonneg hmem_pos.le (sq_nonneg _))
  let β := rmmBeta θ m L ρ; let η := rmmEta θ m L ρ; let lam := rmmLambda θ m L ρ
  let mrg := rmmMargin θ m L ρ; have hηp := rmmEta_pos hθ0 hm hL hρ0 hρ1
  let en : Ω → E := fun s ↦ ε n (y n s) s; let e1 : Ω → E := fun s ↦ ε (n + 1) (y (n + 1) s) s
  let wd : Ω → E := fun s ↦
    (1 - ρ ^ 2) • (x (n + 1) s - x_star) + (β • z (n + 1) s - (η / L) • g (y (n + 1) s))
  let w1 : Ω → E := fun s ↦ rmmState ρ x_star (x (n + 1) s) (z (n + 1) s)
  have hwdm : StronglyMeasurable[𝒢 (n + 1)] wd := ((hx1m.sub stronglyMeasurable_const).const_smul
    (1 - ρ ^ 2)).add ((hz1m.const_smul β).sub (hg1m.const_smul (η / L)))
  have hwdp : MemLp wd 2 μ := ((hx1p.sub (memLp_const x_star)).const_smul (1 - ρ ^ 2)).add
    ((hz1p.const_smul β).sub (hg1p.const_smul (η / L)))
  have hpyth := (integral_norm_add_sq_of_condExp_eq_zero (𝒢.le (n + 1)) hwdm hwdp
    (show MemLp (fun s ↦ (-(η / L)) • e1 s) 2 μ from he1p.const_smul _) (by
      filter_upwards [condExp_smul (-(η / L)) e1 (𝒢 (n + 1)), he1_ce] with s hs h0
      change μ[fun s ↦ (-(η / L)) • e1 s | 𝒢 (n + 1)] s = (-(η / L)) • μ[e1 | 𝒢 (n + 1)] s at hs
      change μ[e1 | 𝒢 (n + 1)] s = 0 at h0; rw [hs, h0, smul_zero]; rfl)).1
  have hw2_eq : lam * ∫ s, ‖rmmState ρ x_star (x (n + 2) s) (z (n + 2) s)‖ ^ 2 ∂μ =
      lam * ∫ s, ‖wd s‖ ^ 2 ∂μ + (1 - rmmNu θ m L ρ) * ∫ s, ‖e1 s‖ ^ 2 ∂μ := by
    simp_rw [(show ∀ s, rmmState ρ x_star (x (n + 2) s) (z (n + 2) s) = wd s + (-(η / L)) • e1 s
      from fun s ↦ by rw [hxs (n + 1) s, rmmState_step, hzs (n + 1) s, rmmZNext_apply]
                      dsimp only [wd, e1, β, η]; module), hpyth,
      (show ∀ s, ‖(-(η / L)) • e1 s‖ ^ 2 = (η / L) ^ 2 * ‖e1 s‖ ^ 2 from fun s ↦ by
        rw [norm_smul, norm_eq_abs, mul_pow, sq_abs, neg_sq]), integral_const_mul]
    linear_combination (∫ s, ‖e1 s‖ ^ 2 ∂μ) * rmmLambda_mul_eta_div_sq hθ0 hm hL hρ0 hρ1
  let gh : E → E := fun u ↦ g u - (θ * m) • (u - x_star)
  let yh : Ω → E := fun s ↦ x n s + (1 + β / η) • (β • z n s - (η / L) • g (y n s))
  have hyhm : StronglyMeasurable[𝒢 n] yh :=
    hxnm.add (((hznm.const_smul _).sub (hgnm.const_smul _)).const_smul _)
  have hyhp : MemLp yh 2 μ := hxnp.add (((hznp.const_smul _).sub (hgnp.const_smul _)).const_smul _)
  obtain ⟨hi, hz⟩ := integral_inner_eq_zero_of_condExp_eq_zero (𝒢.le n) (u := fun s ↦ gh (yh s))
    ((hsm.continuous_grad.comp_stronglyMeasurable hyhm).sub ((hyhm.sub
      stronglyMeasurable_const).const_smul _)) ((memLp_grad_of_memLp (𝒢.le n) hsm hyhm hyhp).2.sub
      ((hyhp.sub (memLp_const x_star)).const_smul _)) henp hen_ce
  have hcr_i : Integrable (fun s ↦ -⟪gh (y (n + 1) s), en s⟫_ℝ) μ := (integrable_inner_memLp_two
    (E := E) (hg1p.sub ((hy1p.sub (memLp_const x_star)).const_smul (θ * m))) henp).neg
  have he2 : Integrable (fun s ↦ ‖en s‖ ^ 2) μ := henp.integrable_norm_pow two_ne_zero
  have hcr_le : ∫ s, (-⟪gh (y (n + 1) s), en s⟫_ℝ) ∂μ ≤ rmmMemGain θ m L ρ * ∫ s, ‖en s‖ ^ 2 ∂μ
      := by
    have hni : Integrable (fun s ↦ -⟪gh (yh s), en s⟫_ℝ) μ := hi.neg
    have hmi := integral_mono hcr_i (show Integrable (fun s ↦ -⟪gh (yh s), en s⟫_ℝ +
        rmmMemGain θ m L ρ * ‖en s‖ ^ 2) μ from hni.add (he2.const_mul _)) fun s ↦ by
      have hlip := tilt_lip (xs := x_star) hf hsm hm hθ0 hθ1 hθmL (y (n + 1) s) (yh s)
      have hy_d : y (n + 1) s - yh s = -(((η + β) / L) • en s) := by
        have hsc : (1 + β / η) * (η / L) = (η + β) / L := by
          have := hηp.ne'; have := hL.ne'; dsimp only [β, η]; field_simp
        rw [hys (n + 1) s, hxs n s, hzs n s, rmmY_apply, rmmZNext_apply]
        dsimp only [yh, en]; rw [← hsc, ← smul_smul]; module
      rw [hy_d, norm_neg, norm_smul, norm_of_nonneg (div_nonneg (add_nonneg hηp.le
        (beta_pos hθ0 hm hθmL hρ0).le) hL.le)] at hlip
      have hcs := (norm_sub_rev (gh (yh s)) (gh (y (n + 1) s))).symm ▸
        real_inner_le_norm (gh (yh s) - gh (y (n + 1) s)) (en s)
      have := mul_le_mul_of_nonneg_right hlip (norm_nonneg (en s))
      have : (L - θ * m) * (((η + β) / L) * ‖en s‖) * ‖en s‖ =
          rmmMemGain θ m L ρ * ‖en s‖ ^ 2 := by rw [rmmMemGain_apply]; dsimp only [η, β]; ring
      dsimp only [gh] at hcs ⊢; linarith [inner_sub_left (𝕜 := ℝ) (gh (yh s)) (gh (y (n + 1) s))
        (en s), norm_sub_rev (g (yh s) - (θ * m) • (yh s - x_star))
        (g (y (n + 1) s) - (θ * m) • (y (n + 1) s - x_star))]
    rw [integral_add hni (he2.const_mul _), integral_const_mul, show ∫ s, (-⟪gh (yh s), en s⟫_ℝ)
      ∂μ = 0 by rw [integral_neg]; dsimp only [en]; rw [hz, neg_zero], zero_add] at hmi; exact hmi
  have hwd2 := hwdp.integrable_norm_pow two_ne_zero; have hw12 := hw1p.integrable_norm_pow
    two_ne_zero; have hg12 := hg1p.integrable_norm_pow two_ne_zero
  have hdet_i := integral_mono (show Integrable (fun s ↦ lam * ‖wd s‖ ^ 2 + iqcResidual f g x_star
      θ m L (y (n + 1) s)) μ from (hwd2.const_mul _).add hiqc1i)
    (show Integrable (fun s ↦ (ρ ^ 2 * lam) * ‖w1 s‖ ^ 2 + ρ ^ 2 *
      iqcResidual f g x_star θ m L (y n s) - mrg * ‖g (y (n + 1) s)‖ ^ 2 +
      ρ ^ 2 * (-⟪gh (y (n + 1) s), en s⟫_ℝ)) μ from
      (((hw12.const_mul _).add (hiqcni.const_mul _)).sub (hg12.const_mul _)).add
        (hcr_i.const_mul _)) fun s ↦ by
    have hlme := rmm_two_step_lme hθ0 hm hθmL hρ0 hρ1 x_star (x n s) (z n s) (g (y n s) + en s)
      (g (y (n + 1) s)); dsimp only at hlme
    rw [show x n s + rmmAlpha θ m L ρ • z n s = y n s by rw [hys n s, rmmY_apply, ← rmmAlpha_apply],
      show β • z n s - (η / L) • (g (y n s) + en s) = z (n + 1) s by rw [hzs n s, rmmZNext_apply],
      (hxs n s).symm, show x (n + 1) s + rmmAlpha θ m L ρ • z (n + 1) s = y (n + 1) s by
        rw [hys (n + 1) s, rmmY_apply, ← rmmAlpha_apply],
      rmmState_step ρ x_star (x (n + 1) s) (β • z (n + 1) s - (η / L) • g (y (n + 1) s))] at hlme
    have hiqc := iqc_two_point_lower_bound hf hsm hstar hm.le hmL hθ1 hρ0.le hρ1.le (y (n + 1) s)
      (y n s)
    have hgrad := mul_le_mul_of_nonneg_left
      (norm_grad_sub_tilted_sq_ge hf hsm.hasFDerivAt hstar hm.le hθ0.le hθ1 (y (n + 1) s)) hnu_nn
    simp only [smul_add, inner_sub_right, inner_add_right, real_inner_smul_right] at hlme hiqc
    dsimp only [wd, gh, w1, lam, mrg] at hlme hiqc hgrad ⊢; rw [rmmMargin_apply]; linarith
  rw [integral_add (hwd2.const_mul lam) hiqc1i, integral_const_mul,
    int_lin4 hw12 hiqcni hg12 hcr_i] at hdet_i
  simp_rw [rmmStochLyapunov_apply]; rw [int_lin3 (hw2p.integrable_norm_pow two_ne_zero) hiqc1i
    (he1p.integrable_norm_pow two_ne_zero), int_lin3 hw12 hiqcni he2, rmmNoiseSens_apply]
  dsimp only [e1, en, w1, lam, mrg] at hw2_eq hdet_i hcr_le ⊢
  rw [hw2_eq]; linarith [mul_le_mul_of_nonneg_left hcr_le (sq_nonneg ρ)]
/-- **Repaired Theorem 3 (`\label{thm:conv-gc}`, `main.tex` lines 448–470):** RMM satisfies
`HasRobustConvergence` on `adaShiftFiltration 𝒢 1` at both `1 - ρ ^ 2` and `1 - ρ`. -/
theorem rmm_hasRobustConvergence [CompleteSpace E] [IsFiniteMeasure μ]
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hmL : m ≤ L) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hlo : 1 - sqrt (θ * m / L) < ρ)
    (hhi : ρ < sqrt (1 - θ * m / L)) (hx0_meas : StronglyMeasurable[𝒢 0] (x 0))
    (hz0_meas : StronglyMeasurable[𝒢 0] (z 0)) (hx0_mem : MemLp (x 0) 2 μ)
    (hz0_mem : MemLp (z 0) 2 μ) (hnoise : IsFilteredZeroMeanNoise μ 𝒢 y ε)
    (hz_step : ∀ j s, z (j + 1) s = rmmZNext (rmmBeta θ m L ρ) (rmmEta θ m L ρ) L (z j s)
      (g (y j s) + ε j (y j s) s)) (hx_step : ∀ j s, x (j + 1) s = x j s + z (j + 1) s)
    (hy_step : ∀ j s, y j s = rmmY (rmmBeta θ m L ρ) (rmmEta θ m L ρ) (x j s) (z j s)) :
    HasRobustConvergence μ (adaShiftFiltration 𝒢 1) g (fun n ↦ y (n + 1)) (fun n ↦ ε (n + 1))
        (rmmStochLyapunov f g x_star θ m L ρ x y z ε) (fun _ ↦ 1 - ρ ^ 2)
        (fun _ ↦ rmmMargin θ m L ρ) (fun _ ↦ rmmNoiseSens θ m L ρ) ∧
      HasRobustConvergence μ (adaShiftFiltration 𝒢 1) g (fun n ↦ y (n + 1)) (fun n ↦ ε (n + 1))
        (rmmStochLyapunov f g x_star θ m L ρ x y z ε) (fun _ ↦ 1 - ρ)
        (fun _ ↦ rmmMargin θ m L ρ) (fun _ ↦ rmmNoiseSens θ m L ρ) := by
  have hθmL := (mul_lt_of_lt_one_left hm hθ1).trans_le hmL
  obtain ⟨hL, hρ0, hρ1, _, _⟩ := rmm_win hθ0 hm hθmL hlo.le hhi.le
  have hm_pos : 0 < rmmMargin θ m L ρ := rmmMargin_apply _ _ _ _ ▸ mul_pos
    ((rmmNu_pos_iff_one_sub_sqrt_lt hθ0 hm hL hρ0 hρ1).2 hlo) (sq_pos_of_pos (sub_pos.2 hθ1))
  have hn_pos : 0 < rmmNoiseSens θ m L ρ := rmmNoiseSens_apply _ _ _ _ ▸ add_pos (sub_pos.2
    ((rmmNu_lt_one_iff hθ0 hm hL hρ0 hρ1).2 ((rmmLambda_pos_iff_lt_sqrt hθ0 hm hθmL hρ0 hρ1).2
      hhi))) (memGain_pos hθ0 hm hθmL hρ0 hρ1)
  have hsharp : HasRobustConvergence μ (adaShiftFiltration 𝒢 1) g (fun n ↦ y (n + 1))
      (fun n ↦ ε (n + 1)) (rmmStochLyapunov f g x_star θ m L ρ x y z ε) (fun _ ↦ 1 - ρ ^ 2)
      (fun _ ↦ rmmMargin θ m L ρ) (fun _ ↦ rmmNoiseSens θ m L ρ) := hasRobustConvergence_iff.2
    fun n ↦ by
      let hreg := rmm_memLp_and_lyapunov_integrable (x_star := x_star) hf hsmooth hm.le hx0_meas
        hz0_meas hx0_mem hz0_mem hnoise hz_step hx_step hy_step
      obtain ⟨hnn, hstep⟩ := stochLyap_step_le hf hsmooth hstar hm hmL hθ0 hθ1.le hθmL hlo.le
        hhi.le hx0_meas hz0_meas hx0_mem hz0_mem hnoise hz_step hx_step hy_step n
      exact ⟨(hreg n).2.2.2.2.2.2.2.2.2.1, adaShiftFiltration_apply _ _ _ ▸ (hnoise (n + 1)).1,
        (hreg n).2.2.2.2.2.2.2.2.2.2, (hreg (n + 1)).2.2.2.2.2.2.1.integrable_norm_pow two_ne_zero,
        (hnoise (n + 1)).2.2.1.integrable_norm_pow two_ne_zero, hnn, by nlinarith, by nlinarith,
        hm_pos, hn_pos, by simpa only [sub_sub_cancel] using hstep⟩
  refine ⟨hsharp, hasRobustConvergence_iff.2 fun n ↦ ?_⟩
  obtain ⟨hm_E, hm_y, hi_E, hi_g, hi_e, hnn, _, _, _, _, hstep⟩ :=
    hasRobustConvergence_iff.1 hsharp n
  exact ⟨hm_E, hm_y, hi_E, hi_g, hi_e, hnn, sub_pos.2 hρ1, by linarith, hm_pos, hn_pos,
    by linarith [mul_le_mul_of_nonneg_right (show 1 - (1 - ρ ^ 2) ≤ 1 - (1 - ρ) by nlinarith) hnn]⟩
end MeasurableStochastic
/-- **Nontrivial Hilbert-space joint non-vacuity witness for `rmm_hasRobustConvergence`.** -/
theorem exists_nontrivial_rmm_hasRobustConvergence [CompleteSpace E] [Nontrivial E] :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ) (𝒢 : Filtration ℕ ⊤) (f : E → ℝ)
      (g : E → E) (θ m L ρ : ℝ) (x z y : ℕ → Bool → E) (ε : ℕ → E → Bool → E),
      0 < ∫ b, rmmStochLyapunov f g 0 θ m L ρ x y z ε 0 b ∂μ ∧ 0 < ∫ b, ‖g (y 1 b)‖ ^ 2 ∂μ ∧
      0 < ∫ b, ‖ε 1 (y 1 b) b‖ ^ 2 ∂μ ∧ IsFilteredZeroMeanNoise μ 𝒢 y ε ∧
      HasRobustConvergence μ (adaShiftFiltration 𝒢 1) g (fun n ↦ y (n + 1)) (fun n ↦ ε (n + 1))
        (rmmStochLyapunov f g 0 θ m L ρ x y z ε) (fun _ ↦ 1 - ρ ^ 2)
        (fun _ ↦ rmmMargin θ m L ρ) (fun _ ↦ rmmNoiseSens θ m L ρ) := by
  let : MeasurableSpace Bool := ⊤; have := prob_rad
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); have hv_pos := sq_pos_of_pos (norm_pos_iff.2 hv₀)
  let θ : ℝ := 16 / 25; let m : ℝ := 1; let L : ℝ := 4; let ρ : ℝ := 4 / 5
  let β := rmmBeta θ m L ρ; let η := rmmEta θ m L ρ
  let xz := bTr β η L (adaQuadRegGrad 1 (0 : E)) 1 v₀ v₀
  let x : ℕ → Bool → E := fun k b ↦ (xz k b).1; let z : ℕ → Bool → E := fun k b ↦ (xz k b).2
  let y : ℕ → Bool → E := fun k b ↦ rmmY β η (x k b) (z k b)
  have hnoise := pε_ok β η L (adaQuadRegGrad 1 (0 : E)) 1 v₀ v₀
  have h0_bot : pℱ 1 0 = ⊥ := rfl
  have hrob := (rmm_hasRobustConvergence (μ := rμ) (𝒢 := pℱ 1) (x_star := 0)
    (strongConvexOn_adaQuadReg 1 0) ((hasLipschitzGrad_adaQuadReg zero_le_one 0).mono (by norm_num))
    (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [θ, m, L, ρ]; rw [sq16]; norm_num)
    (by rw [lt_sqrt (by norm_num)]; dsimp only [θ, m, L, ρ]; norm_num)
    (h0_bot ▸ stronglyMeasurable_const) (h0_bot ▸ stronglyMeasurable_const) (memLp_const v₀)
    (memLp_const 0) hnoise (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).1
  have hy0 : ∀ b, y 0 b = v₀ := fun b ↦ by simp [y, x, z, xz, bTr, rmmY_apply]
  have hy1 : ∀ b, y 1 b = (247 / 336 : ℝ) • v₀ := fun b ↦ by
    have hz1 : z 1 b = (-9 / 80 : ℝ) • v₀ := by
      simp only [z, xz, bTr, pN, Nat.zero_ne_one, ↓reduceIte, β, η, θ, m, L, ρ,
        adaQuadRegGrad_apply, rmmY_apply, rmmZNext_apply, rmmBeta_apply, rmmEta_apply, sub_zero,
        smul_zero, zero_sub, add_zero, one_smul]; norm_num
    change rmmY β η (v₀ + z 1 b) (z 1 b) = _
    simp only [hz1, rmmY_apply, β, η, θ, m, L, ρ, rmmBeta_apply, rmmEta_apply]; norm_num; module
  refine ⟨rμ, inferInstance, pℱ 1, adaQuadReg 1 0, adaQuadRegGrad 1 0, θ, m, L, ρ, x, z, y,
    pN 1 v₀, ?_, ?_, ?_, hnoise, hrob⟩
  · rw [int_rad]; have hval : ∀ b, 0 < rmmStochLyapunov (adaQuadReg 1 0) (adaQuadRegGrad 1 0) 0 θ
        m L ρ x y z (pN 1 v₀) 0 b := fun b ↦ by
      rw [rmmStochLyapunov_apply]
      have hlam_nn := mul_nonneg (show 0 ≤ rmmLambda θ m L ρ by rw [rmmLambda_apply]; norm_num)
        (sq_nonneg ‖rmmState ρ 0 (x 1 b) (z 1 b)‖)
      have hgh : v₀ - ((16 / 25 : ℝ) * 1) • v₀ = (9 / 25 : ℝ) • v₀ := by norm_num; module
      simp only [hy0, pN, Nat.zero_ne_one, ↓reduceIte, θ, m, L, adaQuadReg_apply,
        adaQuadRegGrad_apply, iqcResidual_apply, tiltedSubopt_apply, sub_zero, one_smul, norm_zero,
        hgh, norm_smul, norm_eq_abs, mul_pow, sq_abs]; nlinarith
    have := hval true; have := hval false; simp only [smul_eq_mul]; linarith
  · rw [int_rad]; simp only [hy1, adaQuadRegGrad_apply, sub_zero, one_smul, norm_smul, norm_eq_abs,
      mul_pow, sq_abs, smul_eq_mul]; nlinarith
  · rw [int_rad]; simp only [pN, ↓reduceIte, Bool.false_eq_true, norm_neg, smul_eq_mul]; linarith
end StochasticRMM

section IterateUnrolling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- **Exact pathwise Lyapunov-to-iterate unrolling (`main.tex` line 1389).** -/
theorem rmm_iterate_unroll_eq (ρ : ℝ) (x_star : E) {x z : ℕ → E} {k : ℕ}
    (hz : ∀ t ∈ Finset.Icc 1 k, z t = x t - x (t - 1)) : x k - x_star = (ρ ^ 2) ^ k •
      (x 0 - x_star) + ∑ t ∈ Finset.Icc 1 k, (ρ ^ 2) ^ (k - t) • rmmState ρ x_star (x t) (z t) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun t ht ↦ hz t (mem_Icc.mpr ⟨(mem_Icc.mp ht).1,
      Nat.le_succ_of_le (mem_Icc.mp ht).2⟩)
    have htop := hz (n + 1) (mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩)
    simp only [Nat.add_sub_cancel] at htop
    have hx_step : x (n + 1) - x_star = ρ ^ 2 • (x n - x_star) +
        rmmState ρ x_star (x (n + 1)) (z (n + 1)) := by
      rw [rmmState_eq_sub_of_eq_sub ρ x_star (x (n + 1)) (x n) (z (n + 1)) htop]; abel
    rw [hx_step, hprev, smul_add, smul_smul, ← pow_succ', smul_sum, sum_Icc_succ_top
      (Nat.le_add_left 1 n), Nat.sub_self, pow_zero, one_smul, add_assoc]
    congr 2; refine sum_congr rfl fun t ht ↦ ?_; have := (mem_Icc.mp ht).2
    rw [smul_smul, ← pow_succ', show n - t + 1 = n + 1 - t by omega]

private lemma sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, r ^ (k - t) ≤ (1 - r)⁻¹ := by
  have h1r := sub_pos.2 hr1; induction k with
  | zero => rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty]; exact inv_nonneg.2 h1r.le
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.sub_self, pow_zero,
      show ∑ t ∈ Finset.Icc 1 n, r ^ (n + 1 - t) = r * ∑ t ∈ Finset.Icc 1 n, r ^ (n - t) by
        rw [mul_sum]; refine sum_congr rfl fun t ht ↦ ?_; have := (mem_Icc.mp ht).2
        rw [show n + 1 - t = (n - t) + 1 by omega, pow_succ']]
    have : r * (1 - r)⁻¹ + 1 = (1 - r)⁻¹ := by have := h1r.ne'; field_simp; ring
    linarith [mul_le_mul_of_nonneg_left ih hr0]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}

omit [InnerProductSpace ℝ E] in
private lemma int_tri_sum {u u0 : Ω → ℝ} {wt : ℕ → Ω → ℝ} {c0 : ℝ} {c : ℕ → ℝ}
    (hu : Integrable u μ) (hu0 : Integrable u0 μ)
    (hwt : ∀ t ∈ Finset.Icc 1 k, Integrable (wt t) μ)
    (hpw : ∀ s, u s ≤ c0 * u0 s + ∑ t ∈ Finset.Icc 1 k, c t * wt t s) :
    ∫ s, u s ∂μ ≤ c0 * ∫ s, u0 s ∂μ + ∑ t ∈ Finset.Icc 1 k, c t * ∫ s, wt t s ∂μ := by
  have hs := integrable_finsetSum (Finset.Icc 1 k) fun t ht ↦ (hwt t ht).const_mul (c t)
  have hr : Integrable (fun s ↦ c0 * u0 s + ∑ t ∈ Finset.Icc 1 k, c t * wt t s) μ :=
    (hu0.const_mul c0).add hs
  have hi := integral_mono hu hr hpw
  rwa [integral_add (hu0.const_mul c0) hs, integral_const_mul,
    integral_finsetSum _ fun t ht ↦ (hwt t ht).const_mul _,
    show ∑ t ∈ Finset.Icc 1 k, ∫ s, c t * wt t s ∂μ =
      ∑ t ∈ Finset.Icc 1 k, c t * ∫ s, wt t s ∂μ by simp_rw [integral_const_mul]] at hi
end IterateUnrolling

/-! ### Section 5: Theorem 3.2 and Corollary 3.2 (v4 Potential & Two-Case Accelerated Rates) -/

section V4TheoremAndCorollary

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **v4 RMM potential function (`Theorem 3.2`, eq. (3.13))**:
`V_k = λ * ‖rmmState ρ x_star (x k) (z k)‖ ^ 2 + h_θ(y (k - 1)) +
  δ * ((L - θ * m) / L) * (η + β) * ‖g (y (k - 1))‖ ^ 2`. -/
def rmmV4Potential (f : E → ℝ) (g : E → E) (x_star : E) (θ m L ρ δ : ℝ)
    (x y z : ℕ → Ω → E) (k : ℕ) (s : Ω) : ℝ :=
  rmmLambda θ m L ρ * ‖rmmState ρ x_star (x k s) (z k s)‖ ^ 2 +
    iqcResidual f g x_star θ m L (y (k - 1) s) +
    δ * rmmMemGain θ m L ρ * ‖g (y (k - 1) s)‖ ^ 2

theorem rmmV4Potential_def (f : E → ℝ) (g : E → E) (x_star : E) (θ m L ρ δ : ℝ)
    (x y z : ℕ → Ω → E) (k : ℕ) :
    rmmV4Potential f g x_star θ m L ρ δ x y z k = fun s ↦
      rmmLambda θ m L ρ * ‖rmmState ρ x_star (x k s) (z k s)‖ ^ 2 +
        iqcResidual f g x_star θ m L (y (k - 1) s) +
        δ * rmmMemGain θ m L ρ * ‖g (y (k - 1) s)‖ ^ 2 := by rfl

@[simp, grind =]
theorem rmmV4Potential_apply (f : E → ℝ) (g : E → E) (x_star : E) (θ m L ρ δ : ℝ)
    (x y z : ℕ → Ω → E) (k : ℕ) (s : Ω) :
    rmmV4Potential f g x_star θ m L ρ δ x y z k s =
      rmmLambda θ m L ρ * ‖rmmState ρ x_star (x k s) (z k s)‖ ^ 2 +
        iqcResidual f g x_star θ m L (y (k - 1) s) +
        δ * rmmMemGain θ m L ρ * ‖g (y (k - 1) s)‖ ^ 2 := by rfl

/-- Pointwise nonnegativity of `rmmV4Potential` on the closed RMM window. -/
theorem rmmV4Potential_nonneg {f : E → ℝ} {g : E → E} {x_star : E} {θ m L ρ δ : ℝ}
    {x y z : ℕ → Ω → E} (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g)
    (hstar : g x_star = 0) (hm : 0 < m) (hmL : m ≤ L) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθmL : θ * m < L) (hlo : 1 - sqrt (θ * m / L) ≤ ρ) (hhi : ρ ≤ sqrt (1 - θ * m / L))
    (hδ : 0 ≤ δ) (k : ℕ) (s : Ω) :
    0 ≤ rmmV4Potential f g x_star θ m L ρ δ x y z k s := by
  obtain ⟨_, hρ0, hρ1, _, hlam_nn⟩ := rmm_win hθ0 hm hθmL hlo hhi
  rw [rmmV4Potential_apply]
  exact add_nonneg
    (add_nonneg (mul_nonneg hlam_nn (sq_nonneg _))
      (iqcResidual_nonneg hf hsmooth hstar hm.le hmL hθ1 (y (k - 1) s)))
    (mul_nonneg (mul_nonneg hδ (memGain_pos hθ0 hm hθmL hρ0 hρ1).le) (sq_nonneg _))

/-- Parameter upper bound `rmmEta θ m L ρ ≤ 1 + ρ` on `1 - √(θ * m / L) ≤ ρ < 1`
(eq. (A.10) of `main.tex`). -/
theorem rmmEta_le_one_add {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L)
    (hlo : 1 - sqrt (θ * m / L) ≤ ρ) (hρ1 : ρ < 1) :
    rmmEta θ m L ρ ≤ 1 + ρ := by
  have hθm := mul_pos hθ hm
  have hL := hθm.trans hθmL
  have hρ0 := (rmm_positivity_window_chain hθ hm hθmL).1.trans_le hlo
  have h1ρ_sq : (1 - ρ) ^ 2 ≤ θ * m / L :=
    (pow_le_pow_left₀ (sub_pos.2 hρ1).le (by linarith) 2).trans_eq (sq_sqrt (div_pos hθm hL).le)
  have hfac : rmmEta θ m L ρ = (L / (θ * m)) * (1 - ρ) ^ 2 * (1 + ρ) := by
    rw [rmmEta_apply]; ring
  have hmul := mul_le_mul_of_nonneg_left h1ρ_sq (div_pos hL hθm).le
  rw [show L / (θ * m) * (θ * m / L) = 1 by field_simp [hθm.ne', hL.ne']] at hmul
  rw [hfac]
  nlinarith [show 0 < 1 + ρ by linarith]

/-- Parameter upper bound `rmmBeta θ m L ρ ≤ ρ` on `0 < ρ ≤ √(1 - θ * m / L)`
(eq. (A.10) of `main.tex`). -/
theorem rmmBeta_le {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L)
    (hρ0 : 0 < ρ) (hhi : ρ ≤ sqrt (1 - θ * m / L)) :
    rmmBeta θ m L ρ ≤ ρ := by
  have hθm := mul_pos hθ hm
  have hL := hθm.trans hθmL
  have hρ_sq : ρ ^ 2 ≤ 1 - θ * m / L :=
    (pow_le_pow_left₀ hρ0.le hhi 2).trans_eq (sq_sqrt (sub_pos.2 ((div_lt_one hL).2 hθmL)).le)
  have hden : 0 < L / (θ * m) - 1 := sub_pos.2 ((one_lt_div hθm).2 hθmL)
  have h1 : (L / (θ * m)) * ρ ^ 2 ≤ L / (θ * m) - 1 := by
    have hmul := mul_le_mul_of_nonneg_left hρ_sq (div_pos hL hθm).le
    have heq : L / (θ * m) * (1 - θ * m / L) = L / (θ * m) - 1 := by
      field_simp [hθm.ne', hL.ne']
    linarith
  rw [rmmBeta_apply, div_le_iff₀ hden]
  have hrhs : ρ * (L / (θ * m) - 1) = (L / (θ * m) - 1) * ρ := mul_comm _ _
  have hlhs : L / (θ * m) * ρ ^ 3 = (L / (θ * m) * ρ ^ 2) * ρ := by ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_right h1 hρ0.le

/-- Noise-coefficient simplification `ρ ^ 2 * (η + β) + (1 - ν) ≤ 3 * ρ ^ 2 + 1` on the closed RMM
window (`Corollary 3.2`, eq. (A.11)). -/
theorem rmm_v4_noise_le_three_sq_add_one {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m)
    (hθmL : θ * m < L) (hlo : 1 - sqrt (θ * m / L) ≤ ρ) (hhi : ρ ≤ sqrt (1 - θ * m / L)) :
    ρ ^ 2 * (rmmEta θ m L ρ + rmmBeta θ m L ρ) + (1 - rmmNu θ m L ρ) ≤ 3 * ρ ^ 2 + 1 := by
  obtain ⟨_, hρ0, hρ1, hnu_nn, _⟩ := rmm_win hθ hm hθmL hlo hhi
  have hη := rmmEta_le_one_add hθ hm hθmL hlo hρ1
  have hβ := rmmBeta_le hθ hm hθmL hρ0 hhi
  have hsum : rmmEta θ m L ρ + rmmBeta θ m L ρ ≤ 3 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg ρ)
  linarith

/-- **Theorem 3.2 (`\label{thm:rmm}`, eq. (3.15))**: expected v4 potential recursion for RMM on the
full closed regime `0 < θ ≤ 1`, `1 - 1 / √κ̃ ≤ ρ ≤ √(1 - 1 / κ̃)`, valid for all `k ≥ 1`. -/
theorem rmm_v4_potential_step_le [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [CompleteSpace E] {𝒢 : Filtration ℕ m0} {f : E → ℝ} {g : E → E} {x_star : E}
    {θ m L ρ δ σ_sq : ℝ} {x z y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hmL : m ≤ L) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθmL : θ * m < L)
    (hlo : 1 - sqrt (θ * m / L) ≤ ρ) (hhi : ρ ≤ sqrt (1 - θ * m / L))
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ_sq)
    (hx0_meas : StronglyMeasurable[𝒢 0] (x 0)) (hz0_meas : StronglyMeasurable[𝒢 0] (z 0))
    (hx0_mem : MemLp (x 0) 2 μ) (hz0_mem : MemLp (z 0) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 y ε)
    (hgc : SatisfiesAdaptedGrowthCondition μ g y ε δ σ_sq)
    (hz_step : ∀ j s, z (j + 1) s = rmmZNext (rmmBeta θ m L ρ) (rmmEta θ m L ρ) L (z j s)
      (g (y j s) + ε j (y j s) s))
    (hx_step : ∀ j s, x (j + 1) s = x j s + z (j + 1) s)
    (hy_step : ∀ j s, y j s = rmmY (rmmBeta θ m L ρ) (rmmEta θ m L ρ) (x j s) (z j s))
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (rmmV4Potential f g x_star θ m L ρ δ x y z k) μ ∧
    Integrable (rmmV4Potential f g x_star θ m L ρ δ x y z (k + 1)) μ ∧
    ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z (k + 1) s ∂μ ≤
      ρ ^ 2 * ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z k s ∂μ -
        (rmmNu θ m L ρ * (1 - 2 * θ + (θ * m / L) ^ 2) -
          δ * (1 - rmmNu θ m L ρ + rmmEta θ m L ρ + rmmBeta θ m L ρ)) *
            ∫ s, ‖g (y k s)‖ ^ 2 ∂μ +
        (ρ ^ 2 * (rmmEta θ m L ρ + rmmBeta θ m L ρ) + (1 - rmmNu θ m L ρ)) * σ_sq := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 n]
  obtain ⟨hL, hρ0, hρ1, hnu_nn, hlam_nn⟩ := rmm_win hθ0 hm hθmL hlo hhi
  have hmem_pos := memGain_pos hθ0 hm hθmL hρ0 hρ1
  let hreg := rmm_memLp_and_lyapunov_integrable (x_star := x_star) hf hsmooth hm.le hx0_meas
    hz0_meas hx0_mem hz0_mem hnoise hz_step hx_step hy_step
  obtain ⟨hxnm, hznm, hxnp, hznp, _, hgnm, hgnp, hw1p, hiqcni, _, _⟩ := hreg n
  obtain ⟨hx1m, hz1m, hx1p, hz1p, hy1p, hg1m, hg1p, hw2p, hiqc1i, _, _⟩ := hreg (n + 1)
  obtain ⟨_, _, henp, hen_ce⟩ := hnoise n
  obtain ⟨_, _, he1p, he1_ce⟩ := hnoise (n + 1)
  have hV_int_n : Integrable (rmmV4Potential f g x_star θ m L ρ δ x y z (n + 1)) μ := by
    rw [rmmV4Potential_def, Nat.add_sub_cancel]
    exact (((hw1p.integrable_norm_pow two_ne_zero).const_mul _).add hiqcni).add
      ((hgnp.integrable_norm_pow two_ne_zero).const_mul _)
  have hV_int_n1 : Integrable (rmmV4Potential f g x_star θ m L ρ δ x y z (n + 2)) μ := by
    rw [rmmV4Potential_def, show n + 2 - 1 = n + 1 by omega]
    exact (((hw2p.integrable_norm_pow two_ne_zero).const_mul _).add hiqc1i).add
      ((hg1p.integrable_norm_pow two_ne_zero).const_mul _)
  refine ⟨hV_int_n, hV_int_n1, ?_⟩
  let β := rmmBeta θ m L ρ
  let η := rmmEta θ m L ρ
  let lam := rmmLambda θ m L ρ
  let mrg_v4 := rmmNu θ m L ρ * (1 - 2 * θ + (θ * m / L) ^ 2)
  have hηp := rmmEta_pos hθ0 hm hL hρ0 hρ1
  let en : Ω → E := fun s ↦ ε n (y n s) s
  let e1 : Ω → E := fun s ↦ ε (n + 1) (y (n + 1) s) s
  let wd : Ω → E := fun s ↦
    (1 - ρ ^ 2) • (x (n + 1) s - x_star) + (β • z (n + 1) s - (η / L) • g (y (n + 1) s))
  let w1 : Ω → E := fun s ↦ rmmState ρ x_star (x (n + 1) s) (z (n + 1) s)
  have hwdm : StronglyMeasurable[𝒢 (n + 1)] wd :=
    ((hx1m.sub stronglyMeasurable_const).const_smul (1 - ρ ^ 2)).add
      ((hz1m.const_smul β).sub (hg1m.const_smul (η / L)))
  have hwdp : MemLp wd 2 μ :=
    ((hx1p.sub (memLp_const x_star)).const_smul (1 - ρ ^ 2)).add
      ((hz1p.const_smul β).sub (hg1p.const_smul (η / L)))
  have hpyth := (integral_norm_add_sq_of_condExp_eq_zero (𝒢.le (n + 1)) hwdm hwdp
    (show MemLp (fun s ↦ (-(η / L)) • e1 s) 2 μ from he1p.const_smul _) (by
      filter_upwards [condExp_smul (-(η / L)) e1 (𝒢 (n + 1)), he1_ce] with s hs h0
      change μ[fun s ↦ (-(η / L)) • e1 s | 𝒢 (n + 1)] s = (-(η / L)) • μ[e1 | 𝒢 (n + 1)] s at hs
      change μ[e1 | 𝒢 (n + 1)] s = 0 at h0; rw [hs, h0, smul_zero]; rfl)).1
  have hw2_eq : lam * ∫ s, ‖rmmState ρ x_star (x (n + 2) s) (z (n + 2) s)‖ ^ 2 ∂μ =
      lam * ∫ s, ‖wd s‖ ^ 2 ∂μ + (1 - rmmNu θ m L ρ) * ∫ s, ‖e1 s‖ ^ 2 ∂μ := by
    simp_rw [(show ∀ s, rmmState ρ x_star (x (n + 2) s) (z (n + 2) s) = wd s + (-(η / L)) • e1 s
      from fun s ↦ by rw [hx_step (n + 1) s, rmmState_step, hz_step (n + 1) s, rmmZNext_apply]
                      dsimp only [wd, e1, β, η]; module), hpyth,
      (show ∀ s, ‖(-(η / L)) • e1 s‖ ^ 2 = (η / L) ^ 2 * ‖e1 s‖ ^ 2 from fun s ↦ by
        rw [norm_smul, norm_eq_abs, mul_pow, sq_abs, neg_sq]), integral_const_mul]
    linear_combination (∫ s, ‖e1 s‖ ^ 2 ∂μ) * rmmLambda_mul_eta_div_sq hθ0 hm hL hρ0 hρ1
  let gh : E → E := fun u ↦ g u - (θ * m) • (u - x_star)
  let yh : Ω → E := fun s ↦ x n s + (1 + β / η) • (β • z n s - (η / L) • g (y n s))
  have hyhm : StronglyMeasurable[𝒢 n] yh :=
    hxnm.add (((hznm.const_smul _).sub (hgnm.const_smul _)).const_smul _)
  have hyhp : MemLp yh 2 μ := hxnp.add (((hznp.const_smul _).sub (hgnp.const_smul _)).const_smul _)
  obtain ⟨hi, hz⟩ := integral_inner_eq_zero_of_condExp_eq_zero (𝒢.le n) (u := fun s ↦ gh (yh s))
    ((hsmooth.continuous_grad.comp_stronglyMeasurable hyhm).sub
      ((hyhm.sub stronglyMeasurable_const).const_smul _))
    ((memLp_grad_of_memLp (𝒢.le n) hsmooth hyhm hyhp).2.sub
      ((hyhp.sub (memLp_const x_star)).const_smul _)) henp hen_ce
  have hcr_i : Integrable (fun s ↦ -⟪gh (y (n + 1) s), en s⟫_ℝ) μ :=
    (integrable_inner_memLp_two (E := E)
      (hg1p.sub ((hy1p.sub (memLp_const x_star)).const_smul (θ * m))) henp).neg
  have he2 : Integrable (fun s ↦ ‖en s‖ ^ 2) μ := henp.integrable_norm_pow two_ne_zero
  have hcr_le : ∫ s, (-⟪gh (y (n + 1) s), en s⟫_ℝ) ∂μ ≤
      rmmMemGain θ m L ρ * ∫ s, ‖en s‖ ^ 2 ∂μ := by
    have hni : Integrable (fun s ↦ -⟪gh (yh s), en s⟫_ℝ) μ := hi.neg
    have hmi := integral_mono hcr_i (show Integrable (fun s ↦ -⟪gh (yh s), en s⟫_ℝ +
        rmmMemGain θ m L ρ * ‖en s‖ ^ 2) μ from hni.add (he2.const_mul _)) fun s ↦ by
      have hlip := tilt_lip (xs := x_star) hf hsmooth hm hθ0 hθ1 hθmL (y (n + 1) s) (yh s)
      have hy_d : y (n + 1) s - yh s = -(((η + β) / L) • en s) := by
        have hsc : (1 + β / η) * (η / L) = (η + β) / L := by
          have := hηp.ne'; have := hL.ne'; dsimp only [β, η]; field_simp
        rw [hy_step (n + 1) s, hx_step n s, hz_step n s, rmmY_apply, rmmZNext_apply]
        dsimp only [yh, en]; rw [← hsc, ← smul_smul]; module
      rw [hy_d, norm_neg, norm_smul, norm_of_nonneg (div_nonneg (add_nonneg hηp.le
        (beta_pos hθ0 hm hθmL hρ0).le) hL.le)] at hlip
      have hcs := (norm_sub_rev (gh (yh s)) (gh (y (n + 1) s))).symm ▸
        real_inner_le_norm (gh (yh s) - gh (y (n + 1) s)) (en s)
      have := mul_le_mul_of_nonneg_right hlip (norm_nonneg (en s))
      have : (L - θ * m) * (((η + β) / L) * ‖en s‖) * ‖en s‖ =
          rmmMemGain θ m L ρ * ‖en s‖ ^ 2 := by rw [rmmMemGain_apply]; dsimp only [η, β]; ring
      dsimp only [gh] at hcs ⊢; linarith [inner_sub_left (𝕜 := ℝ) (gh (yh s)) (gh (y (n + 1) s))
        (en s), norm_sub_rev (g (yh s) - (θ * m) • (yh s - x_star))
        (g (y (n + 1) s) - (θ * m) • (y (n + 1) s - x_star))]
    rw [integral_add hni (he2.const_mul _), integral_const_mul, show ∫ s, (-⟪gh (yh s), en s⟫_ℝ)
      ∂μ = 0 by rw [integral_neg]; dsimp only [en]; rw [hz, neg_zero], zero_add] at hmi
    exact hmi
  have hwd2 := hwdp.integrable_norm_pow two_ne_zero
  have hw12 := hw1p.integrable_norm_pow two_ne_zero
  have hg12 := hg1p.integrable_norm_pow two_ne_zero
  have hgn2 := hgnp.integrable_norm_pow two_ne_zero
  have hdet_i := integral_mono
    (show Integrable (fun s ↦ lam * ‖wd s‖ ^ 2 + iqcResidual f g x_star θ m L (y (n + 1) s)) μ
      from (hwd2.const_mul _).add hiqc1i)
    (show Integrable (fun s ↦ (ρ ^ 2 * lam) * ‖w1 s‖ ^ 2 + ρ ^ 2 *
        iqcResidual f g x_star θ m L (y n s) - mrg_v4 * ‖g (y (n + 1) s)‖ ^ 2 +
        ρ ^ 2 * (-⟪gh (y (n + 1) s), en s⟫_ℝ)) μ
      from (((hw12.const_mul _).add (hiqcni.const_mul _)).sub (hg12.const_mul _)).add
        (hcr_i.const_mul _)) fun s ↦ by
    have hlme := rmm_two_step_lme hθ0 hm hθmL hρ0 hρ1 x_star (x n s) (z n s) (g (y n s) + en s)
      (g (y (n + 1) s))
    dsimp only at hlme
    rw [show x n s + rmmAlpha θ m L ρ • z n s = y n s by
          rw [hy_step n s, rmmY_apply, ← rmmAlpha_apply],
      show β • z n s - (η / L) • (g (y n s) + en s) = z (n + 1) s by
        rw [hz_step n s, rmmZNext_apply],
      (hx_step n s).symm,
      show x (n + 1) s + rmmAlpha θ m L ρ • z (n + 1) s = y (n + 1) s by
        rw [hy_step (n + 1) s, rmmY_apply, ← rmmAlpha_apply],
      rmmState_step ρ x_star (x (n + 1) s) (β • z (n + 1) s - (η / L) • g (y (n + 1) s))] at hlme
    have hiqc := iqc_two_point_lower_bound hf hsmooth hstar hm.le hmL hθ1 hρ0.le hρ1.le
      (y (n + 1) s) (y n s)
    have hgrad := mul_le_mul_of_nonneg_left
      (norm_grad_sub_tilted_sq_ge_v4 hf hsmooth hstar hm hL hθ0.le (y (n + 1) s)) hnu_nn
    simp only [smul_add, inner_sub_right, inner_add_right, real_inner_smul_right] at hlme hiqc
    dsimp only [wd, gh, w1, lam, mrg_v4] at hlme hiqc hgrad ⊢
    linarith
  rw [integral_add (hwd2.const_mul lam) hiqc1i, integral_const_mul,
    int_lin4 hw12 hiqcni hg12 hcr_i] at hdet_i
  have h1mnu_nn : 0 ≤ 1 - rmmNu θ m L ρ := by
    have heq := rmmLambda_mul_eta_div_sq hθ0 hm hL hρ0 hρ1
    have hnn : 0 ≤ rmmLambda θ m L ρ * (rmmEta θ m L ρ / L) ^ 2 :=
      mul_nonneg hlam_nn (sq_nonneg _)
    linarith
  have hmem_le : rmmMemGain θ m L ρ ≤ η + β := by
    rw [rmmMemGain_apply]
    have hfac : (L - θ * m) / L ≤ 1 := (div_le_one hL).mpr (by linarith [mul_pos hθ0 hm])
    have hsum_nn : 0 ≤ η + β := add_nonneg hηp.le (beta_pos hθ0 hm hθmL hρ0).le
    have := mul_le_mul_of_nonneg_right hfac hsum_nn
    dsimp only [η, β] at this ⊢; linarith
  have hgc_n := mul_le_mul_of_nonneg_left (satisfiesAdaptedGrowthCondition_iff.mp hgc n).2
    (mul_nonneg (sq_nonneg ρ) hmem_pos.le)
  have hgc_n1 := mul_le_mul_of_nonneg_left (satisfiesAdaptedGrowthCondition_iff.mp hgc (n + 1)).2
    h1mnu_nn
  have hmem_g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmem_le hδ)
    (integral_nonneg (μ := μ) fun s ↦ sq_nonneg ‖g (y (n + 1) s)‖)
  have hmem_σ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmem_le (sq_nonneg ρ)) hσ
  have hcr_mul := mul_le_mul_of_nonneg_left hcr_le (sq_nonneg ρ)
  simp only [rmmV4Potential_apply, Nat.add_sub_cancel]
  rw [int_lin3 (hw2p.integrable_norm_pow two_ne_zero) hiqc1i hg12,
    int_lin3 hw12 hiqcni hgn2]
  dsimp only [e1, en, w1, lam, mrg_v4, η, β] at hw2_eq hdet_i hcr_mul hgc_n hgc_n1 hmem_g hmem_σ ⊢
  linarith

/-- **Sharp `O(ρ ^ (2 * k) + σ ^ 2)` expected squared iterate convergence from `rmmV4Potential`**
(`Corollary 3.2`): using `s = √ρ` Cauchy–Schwarz
(`ρ ^ (2 * (k - t)) = s ^ (k - t) * s ^ (3 * (k - t))`),
any geometric decay `∫ V_{n+1} ≤ ρ ^ (2 * n) * E₀ + C_σ * σ_sq` implies
`∫ ‖x k - x_star‖ ^ 2 ≤ C * (ρ ^ (2 * k) + σ_sq)` for all `k : ℕ`. -/
theorem rmm_expected_norm_sub_sq_le_rho_sq [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → ℝ} {g : E → E} {x_star : E} {θ m L ρ δ E₀ C_σ σ_sq : ℝ}
    {x y z : ℕ → Ω → E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hmL : m ≤ L) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθmL : θ * m < L)
    (hlo : 1 - sqrt (θ * m / L) ≤ ρ) (hhi : ρ < sqrt (1 - θ * m / L))
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (hCσ : 0 ≤ C_σ) (hσ : 0 ≤ σ_sq)
    (hx_step : ∀ n s, x (n + 1) s = x n s + z (n + 1) s)
    (hx0 : MemLp (fun s ↦ x 0 s - x_star) 2 μ)
    (hw_mem : ∀ t : ℕ, 1 ≤ t → MemLp (fun s ↦ rmmState ρ x_star (x t s) (z t s)) 2 μ)
    (hV_int : ∀ n : ℕ, 1 ≤ n → Integrable (rmmV4Potential f g x_star θ m L ρ δ x y z n) μ)
    (hV_le : ∀ n : ℕ,
      ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z (n + 1) s ∂μ ≤
        ρ ^ (2 * n) * E₀ + C_σ * σ_sq) :
    ∃ C > 0, ∀ k : ℕ, ∫ s, ‖x k s - x_star‖ ^ 2 ∂μ ≤ C * (ρ ^ (2 * k) + σ_sq) := by
  obtain ⟨_, hρ0, hρ1, _, _⟩ := rmm_win hθ0 hm hθmL hlo hhi.le
  have hlam := (rmmLambda_pos_iff_lt_sqrt hθ0 hm hθmL hρ0 hρ1).2 hhi
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hρ3_lt1 : ρ ^ 3 < 1 := by
    have : ρ ^ 2 ≤ ρ := by nlinarith
    nlinarith
  have h1ρ3 : 0 < 1 - ρ ^ 3 := sub_pos.2 hρ3_lt1
  have hw_bound : ∀ t : ℕ, 1 ≤ t →
      ∫ s, ‖rmmState ρ x_star (x t s) (z t s)‖ ^ 2 ∂μ ≤
        (rmmLambda θ m L ρ)⁻¹ * (ρ ^ (2 * (t - 1)) * E₀ + C_σ * σ_sq) := fun t ht ↦ by
    have hm_int := integral_mono
      (((hw_mem t ht).integrable_norm_pow two_ne_zero).const_mul (rmmLambda θ m L ρ))
      (hV_int t ht) fun s ↦ by
        rw [rmmV4Potential_apply]
        linarith [iqcResidual_nonneg hf hsmooth hstar hm.le hmL hθ1 (y (t - 1) s),
          mul_nonneg (mul_nonneg hδ (memGain_pos hθ0 hm hθmL hρ0 hρ1).le)
            (sq_nonneg ‖g (y (t - 1) s)‖)]
    rw [integral_const_mul] at hm_int
    have hV_t : ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z t s ∂μ ≤
        ρ ^ (2 * (t - 1)) * E₀ + C_σ * σ_sq := by
      have ht_eq : t - 1 + 1 = t := by omega
      simpa only [ht_eq] using hV_le (t - 1)
    have hmul := mul_le_mul_of_nonneg_left (hm_int.trans hV_t) (inv_nonneg.2 hlam.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hmul
  set s_rt : ℝ := Real.sqrt ρ
  have hs_nn : 0 ≤ s_rt := Real.sqrt_nonneg ρ
  have hs_sq : s_rt ^ 2 = ρ := Real.sq_sqrt hρ0.le
  set C1 := 2 * ∫ s, ‖x 0 s - x_star‖ ^ 2 ∂μ +
    2 * E₀ / (rmmLambda θ m L ρ * ρ ^ 2 * (1 - ρ) ^ 2)
  set C2 := 2 * C_σ / (rmmLambda θ m L ρ * (1 - ρ) * (1 - ρ ^ 3))
  refine ⟨max 1 (max C1 C2), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
  have hun : ∀ s, x k s - x_star = (ρ ^ 2) ^ k • (x 0 s - x_star) +
      ∑ t ∈ Finset.Icc 1 k, (ρ ^ 2) ^ (k - t) • rmmState ρ x_star (x t s) (z t s) := fun s ↦
    rmm_iterate_unroll_eq ρ x_star (x := fun t ↦ x t s) (z := fun t ↦ z t s) fun t ht ↦ by
      have := (mem_Icc.mp ht).1
      have h := hx_step (t - 1) s
      rw [show t - 1 + 1 = t by omega] at h
      rw [h, add_sub_cancel_left]
  have hxk_mem : MemLp (fun s ↦ x k s - x_star) 2 μ :=
    (funext hun) ▸ (hx0.const_smul _).add
      (memLp_finsetSum _ fun t ht ↦ (hw_mem t (mem_Icc.mp ht).1).const_smul _)
  let w : ℕ → Ω → E := fun t s ↦ rmmState ρ x_star (x t s) (z t s)
  have hpw : ∀ s, ‖x k s - x_star‖ ^ 2 ≤
      2 * (ρ ^ 4) ^ k * ‖x 0 s - x_star‖ ^ 2 +
        ∑ t ∈ Finset.Icc 1 k, (2 * (1 - ρ)⁻¹ * ρ ^ (3 * (k - t))) * ‖w t s‖ ^ 2 := fun s ↦ by
    set A0 := (ρ ^ 2) ^ k * ‖x 0 s - x_star‖
    set S1 := ∑ t ∈ Finset.Icc 1 k, (ρ ^ 2) ^ (k - t) * ‖w t s‖
    have htri : ‖x k s - x_star‖ ≤ A0 + S1 := by
      rw [hun s]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      · refine (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq : ‖x k s - x_star‖ ^ 2 ≤ 2 * (ρ ^ 4) ^ k * ‖x 0 s - x_star‖ ^ 2 + 2 * S1 ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hA : A0 ^ 2 = (ρ ^ 4) ^ k * ‖x 0 s - x_star‖ ^ 2 := by dsimp only [A0]; ring
      nlinarith [sq_nonneg (A0 - S1)]
    have hcs := sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 k)
      (fun t ↦ s_rt ^ (k - t)) (fun t ↦ s_rt ^ (3 * (k - t)) * ‖w t s‖)
    have hcs_lhs : ∑ t ∈ Finset.Icc 1 k,
        s_rt ^ (k - t) * (s_rt ^ (3 * (k - t)) * ‖w t s‖) = S1 := by
      refine sum_congr rfl fun t _ ↦ ?_
      rw [← mul_assoc, ← pow_add, show k - t + 3 * (k - t) = 2 * (2 * (k - t)) by omega,
        pow_mul, hs_sq, pow_mul]
    have hcs_r1 : ∑ t ∈ Finset.Icc 1 k, (s_rt ^ (k - t)) ^ 2 =
        ∑ t ∈ Finset.Icc 1 k, ρ ^ (k - t) :=
      sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm (k - t) 2, pow_mul, hs_sq]
    have hcs_r2 : ∑ t ∈ Finset.Icc 1 k, (s_rt ^ (3 * (k - t)) * ‖w t s‖) ^ 2 =
        ∑ t ∈ Finset.Icc 1 k, ρ ^ (3 * (k - t)) * ‖w t s‖ ^ 2 :=
      sum_congr rfl fun t _ ↦ by rw [mul_pow, ← pow_mul, mul_comm (3 * (k - t)) 2, pow_mul, hs_sq]
    rw [hcs_lhs, hcs_r1, hcs_r2] at hcs
    have hgeom := sum_geom_le hρ0.le hρ1 k
    have hcs_bound : S1 ^ 2 ≤ (1 - ρ)⁻¹ * ∑ t ∈ Finset.Icc 1 k, ρ ^ (3 * (k - t)) * ‖w t s‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hgeom (sum_nonneg fun _ _ ↦ by positivity))
    have hsum_eq : ∑ t ∈ Finset.Icc 1 k, (2 * (1 - ρ)⁻¹ * ρ ^ (3 * (k - t))) * ‖w t s‖ ^ 2 =
        2 * ((1 - ρ)⁻¹ * ∑ t ∈ Finset.Icc 1 k, ρ ^ (3 * (k - t)) * ‖w t s‖ ^ 2) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hint_le := int_tri_sum (c0 := 2 * (ρ ^ 4) ^ k) (hxk_mem.integrable_norm_pow two_ne_zero)
    (hx0.integrable_norm_pow two_ne_zero)
    (fun t ht ↦ (hw_mem t (mem_Icc.mp ht).1).integrable_norm_pow two_ne_zero) hpw
  have hsum_le : ∑ t ∈ Finset.Icc 1 k,
      2 * (1 - ρ)⁻¹ * ρ ^ (3 * (k - t)) * ∫ s, ‖w t s‖ ^ 2 ∂μ ≤
      (2 * E₀ / (rmmLambda θ m L ρ * ρ ^ 2 * (1 - ρ) ^ 2)) * ρ ^ (2 * k) + C2 * σ_sq := by
    have hstep_sum : ∑ t ∈ Finset.Icc 1 k,
        2 * (1 - ρ)⁻¹ * ρ ^ (3 * (k - t)) * ∫ s, ‖w t s‖ ^ 2 ∂μ ≤
        2 * (1 - ρ)⁻¹ * (rmmLambda θ m L ρ)⁻¹ *
          (E₀ * ∑ t ∈ Finset.Icc 1 k, ρ ^ (3 * (k - t)) * ρ ^ (2 * (t - 1)) +
            C_σ * σ_sq * ∑ t ∈ Finset.Icc 1 k, ρ ^ (3 * (k - t))) := by
      rw [mul_add, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun t ht ↦ ?_
      have hb := mul_le_mul_of_nonneg_left (hw_bound t (mem_Icc.mp ht).1)
        (by positivity : 0 ≤ 2 * (1 - ρ)⁻¹ * ρ ^ (3 * (k - t)))
      dsimp only [w]
      linarith
    have h1 : ∑ t ∈ Finset.Icc 1 k, ρ ^ (3 * (k - t)) * ρ ^ (2 * (t - 1)) ≤
        (ρ ^ 2 * (1 - ρ))⁻¹ * ρ ^ (2 * k) := by
      cases k with
      | zero =>
        rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty]; positivity
      | succ n =>
        have heq : ∑ t ∈ Finset.Icc 1 (n + 1), ρ ^ (3 * (n + 1 - t)) * ρ ^ (2 * (t - 1)) =
            ρ ^ (2 * n) * ∑ t ∈ Finset.Icc 1 (n + 1), ρ ^ (n + 1 - t) := by
          rw [mul_sum]
          refine sum_congr rfl fun t ht ↦ ?_
          obtain ⟨ht1, htn⟩ := mem_Icc.mp ht
          rw [← pow_add, ← pow_add]
          congr 1; omega
        rw [heq]
        refine (mul_le_mul_of_nonneg_left (sum_geom_le hρ0.le hρ1 (n + 1))
          (pow_nonneg hρ0.le _)).trans_eq ?_
        have hpow_eq : ρ ^ (2 * (n + 1)) = ρ ^ 2 * ρ ^ (2 * n) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_eq]; field_simp [hρ0.ne', h1ρ.ne']
    have h2 : ∑ t ∈ Finset.Icc 1 k, ρ ^ (3 * (k - t)) ≤ (1 - ρ ^ 3)⁻¹ := by
      have heq : ∑ t ∈ Finset.Icc 1 k, ρ ^ (3 * (k - t)) =
          ∑ t ∈ Finset.Icc 1 k, (ρ ^ 3) ^ (k - t) := sum_congr rfl fun _ _ ↦ by rw [← pow_mul]
      rw [heq]; exact sum_geom_le (pow_nonneg hρ0.le 3) hρ3_lt1 k
    have hb_comb := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h1 hE₀)
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg hCσ hσ)))
      (by positivity : 0 ≤ 2 * (1 - ρ)⁻¹ * (rmmLambda θ m L ρ)⁻¹)
    have hrhs_eq : 2 * (1 - ρ)⁻¹ * (rmmLambda θ m L ρ)⁻¹ *
        (E₀ * ((ρ ^ 2 * (1 - ρ))⁻¹ * ρ ^ (2 * k)) + C_σ * σ_sq * (1 - ρ ^ 3)⁻¹) =
        (2 * E₀ / (rmmLambda θ m L ρ * ρ ^ 2 * (1 - ρ) ^ 2)) * ρ ^ (2 * k) + C2 * σ_sq := by
      dsimp only [C2]; field_simp [hlam.ne', hρ0.ne', h1ρ.ne', h1ρ3.ne']
    linarith
  have hpow4 : (ρ ^ 4) ^ k ≤ ρ ^ (2 * k) := by
    rw [show ρ ^ (2 * k) = (ρ ^ 2) ^ k by rw [pow_mul]]
    have hle : ρ ^ 4 ≤ ρ ^ 2 := by
      have hsq : ρ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ρ, show ρ ^ 4 = ρ ^ 2 * ρ ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hle k
  have hx0_nn : 0 ≤ ∫ s, ‖x 0 s - x_star‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hterm0 : 2 * (ρ ^ 4) ^ k * ∫ s, ‖x 0 s - x_star‖ ^ 2 ∂μ ≤
      (2 * ∫ s, ‖x 0 s - x_star‖ ^ 2 ∂μ) * ρ ^ (2 * k) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 zero_le_two) hx0_nn
    linarith
  have hC1 : C1 ≤ max 1 (max C1 C2) := (le_max_left C1 C2).trans (le_max_right 1 _)
  have hC2 : C2 ≤ max 1 (max C1 C2) := (le_max_right C1 C2).trans (le_max_right 1 _)
  have h1 := mul_le_mul_of_nonneg_right hC1 (pow_nonneg hρ0.le (2 * k))
  have h2 := mul_le_mul_of_nonneg_right hC2 hσ
  dsimp only [C1] at h1
  linarith

/-- **Corollary 3.2(a) (`\label{cor:rmm}`, `δ = 0`)**:
when `δ = 0` and `0 < m < L`, setting `θ = 1` and `ρ = 1 - 1 / √(L / m)` gives
`∫ V_{k+1} ≤ ρ ^ 2 * ∫ V_k + (3 * ρ ^ 2 + 1) * σ_sq` for all `k ≥ 1`, and
`∃ C > 0, ∀ k : ℕ, ∫ ‖x k - x_star‖ ^ 2 ≤ C * (ρ ^ (2 * k) + σ_sq)`. -/
theorem rmm_cor_case_a [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [CompleteSpace E] {𝒢 : Filtration ℕ m0} {f : E → ℝ} {g : E → E} {x_star : E}
    {m L σ_sq : ℝ} {x z y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hmL : m < L) (hσ : 0 ≤ σ_sq)
    (hx0_meas : StronglyMeasurable[𝒢 0] (x 0)) (hz0_meas : StronglyMeasurable[𝒢 0] (z 0))
    (hx0_mem : MemLp (x 0) 2 μ) (hz0_mem : MemLp (z 0) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 y ε)
    (hgc : SatisfiesAdaptedGrowthCondition μ g y ε 0 σ_sq)
    (hz_step : ∀ j s, z (j + 1) s =
      rmmZNext (rmmBeta 1 m L (1 - 1 / Real.sqrt (L / m)))
        (rmmEta 1 m L (1 - 1 / Real.sqrt (L / m))) L (z j s) (g (y j s) + ε j (y j s) s))
    (hx_step : ∀ j s, x (j + 1) s = x j s + z (j + 1) s)
    (hy_step : ∀ j s, y j s =
      rmmY (rmmBeta 1 m L (1 - 1 / Real.sqrt (L / m)))
        (rmmEta 1 m L (1 - 1 / Real.sqrt (L / m))) (x j s) (z j s)) :
    let ρ := 1 - 1 / Real.sqrt (L / m)
    (∀ k ≥ 1,
      ∫ s, rmmV4Potential f g x_star 1 m L ρ 0 x y z (k + 1) s ∂μ ≤
        ρ ^ 2 * ∫ s, rmmV4Potential f g x_star 1 m L ρ 0 x y z k s ∂μ +
          (3 * ρ ^ 2 + 1) * σ_sq) ∧
    (∃ C > 0, ∀ k : ℕ, ∫ s, ‖x k s - x_star‖ ^ 2 ∂μ ≤ C * (ρ ^ (2 * k) + σ_sq)) := by
  intro ρ
  have hL : 0 < L := hm.trans hmL
  have hθmL : (1 : ℝ) * m < L := by linarith
  have hκ_gt1 : 1 < L / m := (one_lt_div hm).mpr hmL
  have hsqκ_gt1 : 1 < Real.sqrt (L / m) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ_gt1
  have hρ_eq : ρ = 1 - Real.sqrt (1 * m / L) := by
    dsimp only [ρ]
    rw [one_mul, Real.sqrt_div hm.le, Real.sqrt_div hL.le]
    field_simp [(Real.sqrt_pos.mpr hm).ne', (Real.sqrt_pos.mpr hL).ne']
  have hlo : 1 - Real.sqrt (1 * m / L) ≤ ρ := hρ_eq.ge
  have hρ0 : 0 < ρ := by
    dsimp only [ρ]
    have : 1 / Real.sqrt (L / m) < 1 := (div_lt_one (by positivity)).mpr hsqκ_gt1
    linarith
  have hhi : ρ < Real.sqrt (1 - 1 * m / L) := by
    have hsq_lt : ρ ^ 2 < 1 - 1 * m / L := by
      have h1 : (1 / Real.sqrt (L / m)) ^ 2 = m / L := by
        rw [div_pow, one_pow, Real.sq_sqrt (div_nonneg hL.le hm.le), one_div, inv_div]
      have h2 : 1 / (L / m) < 1 / Real.sqrt (L / m) := by
        have hlt : Real.sqrt (L / m) < L / m := by
          have := Real.sq_sqrt (div_nonneg hL.le hm.le)
          nlinarith
        exact one_div_lt_one_div_of_lt (by positivity) hlt
      have h3 : m / L = 1 / (L / m) := by field_simp [hm.ne', hL.ne']
      dsimp only [ρ]
      have hexp : (1 - 1 / Real.sqrt (L / m)) ^ 2 =
          1 - 2 * (1 / Real.sqrt (L / m)) + (1 / Real.sqrt (L / m)) ^ 2 := by ring
      linarith
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ0.le).symm
      _ < Real.sqrt (1 - 1 * m / L) := Real.sqrt_lt_sqrt (sq_nonneg ρ) hsq_lt
  have hnu0 : rmmNu 1 m L ρ = 0 := by rw [hρ_eq]; exact rmmNu_one_sub_sqrt zero_lt_one hm hθmL
  have hnoise_le := rmm_v4_noise_le_three_sq_add_one zero_lt_one hm hθmL hlo hhi.le
  have hstep_all : ∀ k ≥ 1,
      Integrable (rmmV4Potential f g x_star 1 m L ρ 0 x y z k) μ ∧
      ∫ s, rmmV4Potential f g x_star 1 m L ρ 0 x y z (k + 1) s ∂μ ≤
        ρ ^ 2 * ∫ s, rmmV4Potential f g x_star 1 m L ρ 0 x y z k s ∂μ +
          (3 * ρ ^ 2 + 1) * σ_sq := fun k hk ↦ by
    obtain ⟨hVi, _, hst⟩ := rmm_v4_potential_step_le hf hsmooth hstar hm hmL.le zero_lt_one le_rfl
      hθmL hlo hhi.le le_rfl hσ hx0_meas hz0_meas hx0_mem hz0_mem hnoise hgc hz_step hx_step
      hy_step hk
    rw [hnu0] at hst hnoise_le
    simp only [zero_mul, sub_zero] at hst
    exact ⟨hVi, hst.trans (by linarith [mul_le_mul_of_nonneg_right hnoise_le hσ])⟩
  refine ⟨fun k hk ↦ (hstep_all k hk).2, ?_⟩
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]; linarith [div_pos zero_lt_one (Real.sqrt_pos.mpr (div_pos hL hm))]
  have hV_unroll : ∀ n : ℕ,
      ∫ s, rmmV4Potential f g x_star 1 m L ρ 0 x y z (n + 1) s ∂μ ≤
        ρ ^ (2 * n) * ∫ s, rmmV4Potential f g x_star 1 m L ρ 0 x y z 1 s ∂μ +
          ((3 * ρ ^ 2 + 1) / (1 - ρ ^ 2)) * σ_sq := fun n ↦ by
    have hrec := rec_const_rate_bound_one
      (e := fun j ↦ ∫ s, rmmV4Potential f g x_star 1 m L ρ 0 x y z j s ∂μ)
      (r := 1 - ρ ^ 2) (v := (3 * ρ ^ 2 + 1) * σ_sq) (by nlinarith) (by nlinarith)
      (by positivity) (k := n) fun j hj ↦ by
        simpa only [sub_sub_cancel] using (hstep_all j (mem_Icc.mp hj).1).2
    simpa only [sub_sub_cancel, ← pow_mul, mul_div_right_comm] using hrec
  have hreg := rmm_memLp_and_lyapunov_integrable (x_star := x_star) hf hsmooth hm.le hx0_meas
    hz0_meas hx0_mem hz0_mem hnoise hz_step hx_step hy_step
  have hV1_nn : 0 ≤ ∫ s, rmmV4Potential f g x_star 1 m L ρ 0 x y z 1 s ∂μ :=
    integral_nonneg fun s ↦ rmmV4Potential_nonneg hf hsmooth hstar hm hmL.le zero_lt_one le_rfl
      hθmL hlo hhi.le le_rfl 1 s
  exact rmm_expected_norm_sub_sq_le_rho_sq hf hsmooth hstar hm hmL.le zero_lt_one le_rfl hθmL
    hlo hhi le_rfl hV1_nn (div_nonneg (by positivity) (by nlinarith : 0 ≤ 1 - ρ ^ 2)) hσ
    hx_step (hx0_mem.sub (memLp_const x_star))
    (fun t ht ↦ by
      have ht_eq : t - 1 + 1 = t := by omega
      simpa only [ht_eq] using (hreg (t - 1)).2.2.2.2.2.2.2.1)
    (fun n hn ↦ (hstep_all n hn).1) hV_unroll

/-- **Corollary 3.2(b) (`\label{cor:rmm}`, `δ ∈ (0, 1 / 4)`)**:
for any `0 < δ < 1 / 4` and any `0 < m ≤ L`, setting `θ = 1 / 2 - √δ` and
`ρ = 1 - √2 * θ / √(L / m)` automatically satisfies `1 - 1 / √κ̃ ≤ ρ < √(1 - 1 / κ̃)` and yields
`∫ V_{k+1} ≤ ρ ^ 2 * ∫ V_k + (3 * ρ ^ 2 + 1) * σ_sq` for all `k ≥ 1`, and
`∃ C > 0, ∀ k : ℕ, ∫ ‖x k - x_star‖ ^ 2 ≤ C * (ρ ^ (2 * k) + σ_sq)`. -/
theorem rmm_cor_case_b [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [CompleteSpace E] {𝒢 : Filtration ℕ m0} {f : E → ℝ} {g : E → E} {x_star : E}
    {m L δ σ_sq : ℝ} {x z y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hmL : m ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hσ : 0 ≤ σ_sq)
    (hx0_meas : StronglyMeasurable[𝒢 0] (x 0)) (hz0_meas : StronglyMeasurable[𝒢 0] (z 0))
    (hx0_mem : MemLp (x 0) 2 μ) (hz0_mem : MemLp (z 0) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 y ε)
    (hgc : SatisfiesAdaptedGrowthCondition μ g y ε δ σ_sq)
    (hz_step : ∀ j s, z (j + 1) s =
      rmmZNext
        (rmmBeta (1 / 2 - Real.sqrt δ) m L
          (1 - Real.sqrt 2 * (1 / 2 - Real.sqrt δ) / Real.sqrt (L / m)))
        (rmmEta (1 / 2 - Real.sqrt δ) m L
          (1 - Real.sqrt 2 * (1 / 2 - Real.sqrt δ) / Real.sqrt (L / m)))
        L (z j s) (g (y j s) + ε j (y j s) s))
    (hx_step : ∀ j s, x (j + 1) s = x j s + z (j + 1) s)
    (hy_step : ∀ j s, y j s =
      rmmY
        (rmmBeta (1 / 2 - Real.sqrt δ) m L
          (1 - Real.sqrt 2 * (1 / 2 - Real.sqrt δ) / Real.sqrt (L / m)))
        (rmmEta (1 / 2 - Real.sqrt δ) m L
          (1 - Real.sqrt 2 * (1 / 2 - Real.sqrt δ) / Real.sqrt (L / m)))
        (x j s) (z j s)) :
    let θ := 1 / 2 - Real.sqrt δ
    let ρ := 1 - Real.sqrt 2 * θ / Real.sqrt (L / m)
    (∀ k ≥ 1,
      ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z (k + 1) s ∂μ ≤
        ρ ^ 2 * ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z k s ∂μ +
          (3 * ρ ^ 2 + 1) * σ_sq) ∧
    (∃ C > 0, ∀ k : ℕ, ∫ s, ‖x k s - x_star‖ ^ 2 ∂μ ≤ C * (ρ ^ (2 * k) + σ_sq)) := by
  intro θ ρ
  have hL : 0 < L := hm.trans_le hmL
  have hsqδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqδ_lt : Real.sqrt δ < 1 / 2 := by
    calc Real.sqrt δ < Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt hδ0.le (by linarith)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hθ0 : 0 < θ := sub_pos.mpr hsqδ_lt
  have hθ_lt_half : θ < 1 / 2 := by dsimp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hθmL : θ * m < L := by nlinarith
  have hκ_ge1 : 1 ≤ L / m := (one_le_div hm).mpr hmL
  have hsqκ_ge1 : 1 ≤ Real.sqrt (L / m) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ_ge1
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqκ_sq : Real.sqrt (L / m) ^ 2 = L / m := Real.sq_sqrt (div_nonneg hL.le hm.le)
  have hr_pos : 0 < Real.sqrt 2 * θ / Real.sqrt (L / m) := by positivity
  have hr_lt1 : Real.sqrt 2 * θ / Real.sqrt (L / m) < 1 := by
    rw [div_lt_one (by positivity)]
    have hsq2_lt2 : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
        _ = 2 := Real.sqrt_sq zero_le_two
    nlinarith
  have hρ0 : 0 < ρ := sub_pos.mpr hr_lt1
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hlo : 1 - Real.sqrt (θ * m / L) ≤ ρ := by
    have hsq_le : (Real.sqrt 2 * θ / Real.sqrt (L / m)) ^ 2 ≤ θ * m / L := by
      rw [div_pow, mul_pow, hsq2_sq, hsqκ_sq]
      have hlhs : 2 * θ ^ 2 / (L / m) = (2 * θ) * (θ * m / L) := by field_simp [hm.ne', hL.ne']
      rw [hlhs]
      have hnn : 0 ≤ θ * m / L := div_nonneg (mul_nonneg hθ0.le hm.le) hL.le
      nlinarith
    have hle : Real.sqrt 2 * θ / Real.sqrt (L / m) ≤ Real.sqrt (θ * m / L) := by
      calc Real.sqrt 2 * θ / Real.sqrt (L / m)
          = Real.sqrt ((Real.sqrt 2 * θ / Real.sqrt (L / m)) ^ 2) := (Real.sqrt_sq hr_pos.le).symm
        _ ≤ Real.sqrt (θ * m / L) := Real.sqrt_le_sqrt hsq_le
    dsimp only [ρ]; linarith
  have hhi : ρ < Real.sqrt (1 - θ * m / L) := by
    have hsq_lt : ρ ^ 2 < 1 - θ * m / L := by
      have h1 : (Real.sqrt 2 * θ / Real.sqrt (L / m)) ^ 2 = 2 * θ ^ 2 * m / L := by
        rw [div_pow, mul_pow, hsq2_sq, hsqκ_sq]; field_simp [hm.ne', hL.ne']
      have h2 : (2 * θ + 1) * θ * m / L < 2 * Real.sqrt 2 * θ / Real.sqrt (L / m) := by
        have hsq2_gt : (2 : ℝ) < 2 * Real.sqrt 2 := by
          have : (1 : ℝ) < Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
          linarith
        have hmul : (2 * θ + 1) / Real.sqrt (L / m) < 2 * Real.sqrt 2 := by
          have hle1 : (2 * θ + 1) / Real.sqrt (L / m) ≤ 2 * θ + 1 :=
            div_le_self (by linarith) hsqκ_ge1
          linarith
        have hpos_fac : 0 < θ / Real.sqrt (L / m) := by positivity
        have hscaled := mul_lt_mul_of_pos_right hmul hpos_fac
        have hlhs : (2 * θ + 1) / Real.sqrt (L / m) * (θ / Real.sqrt (L / m)) =
            (2 * θ + 1) * θ * m / L := by
          have heq : Real.sqrt (L / m) * Real.sqrt (L / m) = L / m := by
            rw [← sq, hsqκ_sq]
          rw [div_mul_div_comm, heq]; field_simp [hm.ne', hL.ne']
        have hrhs : 2 * Real.sqrt 2 * (θ / Real.sqrt (L / m)) =
            2 * Real.sqrt 2 * θ / Real.sqrt (L / m) := by ring
        linarith
      dsimp only [ρ]
      have hexp : (1 - Real.sqrt 2 * θ / Real.sqrt (L / m)) ^ 2 =
          1 - 2 * Real.sqrt 2 * θ / Real.sqrt (L / m) +
            (Real.sqrt 2 * θ / Real.sqrt (L / m)) ^ 2 := by ring
      rw [hexp, h1]
      have hdiff : (2 * θ + 1) * θ * m / L = 2 * θ ^ 2 * m / L + θ * m / L := by ring
      linarith
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ0.le).symm
      _ < Real.sqrt (1 - θ * m / L) := Real.sqrt_lt_sqrt (sq_nonneg ρ) hsq_lt
  have hnu_eq : rmmNu θ m L ρ = (1 + ρ) * Real.sqrt δ / ρ := by
    have h1mρ_sq : (L / (θ * m)) * (1 - ρ) ^ 2 = 2 * θ := by
      have hsub : 1 - ρ = Real.sqrt 2 * θ / Real.sqrt (L / m) := by dsimp only [ρ]; ring
      rw [hsub, div_pow, mul_pow, hsq2_sq, hsqκ_sq]
      field_simp [hθ0.ne', hm.ne', hL.ne']
    rw [rmmNu_apply]
    have hnum : 1 - L / (θ * m) + 2 * (L / (θ * m)) * ρ - (L / (θ * m)) * ρ ^ 2 =
        1 - (L / (θ * m)) * (1 - ρ) ^ 2 := by ring
    rw [hnum, h1mρ_sq]
    have h1m2θ : 1 - 2 * θ = 2 * Real.sqrt δ := by dsimp only [θ]; ring
    rw [h1m2θ]
    field_simp [hρ0.ne']
  have hmargin_nn : 0 ≤ rmmNu θ m L ρ * (1 - 2 * θ + (θ * m / L) ^ 2) -
      δ * (1 - rmmNu θ m L ρ + rmmEta θ m L ρ + rmmBeta θ m L ρ) := by
    have hnu_nn : 0 ≤ rmmNu θ m L ρ := by rw [hnu_eq]; positivity
    have hη_le := rmmEta_le_one_add hθ0 hm hθmL hlo hρ1
    have hβ_le := rmmBeta_le hθ0 hm hθmL hρ0 hhi.le
    have h1m2θ : 2 * Real.sqrt δ ≤ 1 - 2 * θ + (θ * m / L) ^ 2 := by
      have : 1 - 2 * θ = 2 * Real.sqrt δ := by dsimp only [θ]; ring
      linarith [sq_nonneg (θ * m / L)]
    have hnu_lb : 2 * δ * (1 + ρ) / ρ ≤ rmmNu θ m L ρ * (1 - 2 * θ + (θ * m / L) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left h1m2θ hnu_nn
      have h2 : rmmNu θ m L ρ * (2 * Real.sqrt δ) = 2 * δ * (1 + ρ) / ρ := by
        rw [hnu_eq]
        have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
        calc (1 + ρ) * Real.sqrt δ / ρ * (2 * Real.sqrt δ)
            = 2 * (Real.sqrt δ * Real.sqrt δ) * (1 + ρ) / ρ := by ring
          _ = 2 * δ * (1 + ρ) / ρ := by rw [hsq]
      linarith
    have hge : 2 * δ * (1 + ρ) ≤ 2 * δ * (1 + ρ) / ρ := by
      rw [le_div_iff₀ hρ0]
      nlinarith [show 0 < 2 * δ * (1 + ρ) by positivity]
    have hub : δ * (1 - rmmNu θ m L ρ + rmmEta θ m L ρ + rmmBeta θ m L ρ) ≤ 2 * δ * (1 + ρ) := by
      have hsum : 1 - rmmNu θ m L ρ + rmmEta θ m L ρ + rmmBeta θ m L ρ ≤ 2 * (1 + ρ) := by linarith
      have := mul_le_mul_of_nonneg_left hsum hδ0.le
      linarith
    linarith
  have hnoise_le := rmm_v4_noise_le_three_sq_add_one hθ0 hm hθmL hlo hhi.le
  have hstep_all : ∀ k ≥ 1,
      Integrable (rmmV4Potential f g x_star θ m L ρ δ x y z k) μ ∧
      ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z (k + 1) s ∂μ ≤
        ρ ^ 2 * ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z k s ∂μ +
          (3 * ρ ^ 2 + 1) * σ_sq := fun k hk ↦ by
    obtain ⟨hVi, _, hst⟩ := rmm_v4_potential_step_le hf hsmooth hstar hm hmL hθ0 hθ1 hθmL hlo
      hhi.le hδ0.le hσ hx0_meas hz0_meas hx0_mem hz0_mem hnoise hgc hz_step hx_step hy_step hk
    have hdrop : 0 ≤ (rmmNu θ m L ρ * (1 - 2 * θ + (θ * m / L) ^ 2) -
        δ * (1 - rmmNu θ m L ρ + rmmEta θ m L ρ + rmmBeta θ m L ρ)) *
          ∫ s, ‖g (y k s)‖ ^ 2 ∂μ :=
      mul_nonneg hmargin_nn (integral_nonneg fun _ ↦ sq_nonneg _)
    exact ⟨hVi, by linarith [mul_le_mul_of_nonneg_right hnoise_le hσ]⟩
  refine ⟨fun k hk ↦ (hstep_all k hk).2, ?_⟩
  have hV_unroll : ∀ n : ℕ,
      ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z (n + 1) s ∂μ ≤
        ρ ^ (2 * n) * ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z 1 s ∂μ +
          ((3 * ρ ^ 2 + 1) / (1 - ρ ^ 2)) * σ_sq := fun n ↦ by
    have hrec := rec_const_rate_bound_one
      (e := fun j ↦ ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z j s ∂μ)
      (r := 1 - ρ ^ 2) (v := (3 * ρ ^ 2 + 1) * σ_sq) (by nlinarith) (by nlinarith)
      (by positivity) (k := n) fun j hj ↦ by
        simpa only [sub_sub_cancel] using (hstep_all j (mem_Icc.mp hj).1).2
    simpa only [sub_sub_cancel, ← pow_mul, mul_div_right_comm] using hrec
  have hreg := rmm_memLp_and_lyapunov_integrable (x_star := x_star) hf hsmooth hm.le hx0_meas
    hz0_meas hx0_mem hz0_mem hnoise hz_step hx_step hy_step
  have hV1_nn : 0 ≤ ∫ s, rmmV4Potential f g x_star θ m L ρ δ x y z 1 s ∂μ :=
    integral_nonneg fun s ↦ rmmV4Potential_nonneg hf hsmooth hstar hm hmL hθ0 hθ1 hθmL hlo
      hhi.le hδ0.le 1 s
  exact rmm_expected_norm_sub_sq_le_rho_sq hf hsmooth hstar hm hmL hθ0 hθ1 hθmL hlo hhi hδ0.le
    hV1_nn (div_nonneg (by positivity) (by nlinarith : 0 ≤ 1 - ρ ^ 2)) hσ
    hx_step (hx0_mem.sub (memLp_const x_star))
    (fun t ht ↦ by
      have ht_eq : t - 1 + 1 = t := by omega
      simpa only [ht_eq] using (hreg (t - 1)).2.2.2.2.2.2.2.1)
    (fun n hn ↦ (hstep_all n hn).1) hV_unroll

end V4TheoremAndCorollary

end Papers.arxiv_2006_06782
end
