module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Grinevich, P M Santini, "The linear and
   nonlinear instability of the Akhmediev breather", arXiv:2011.11402,
   https://arxiv.org/abs/2011.11402, DOI: https://doi.org/10.1088/1361-6544/ac3143. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_11402.ModulationSpectrum
public import Papers.arxiv_2011_11402.NonlinearInstability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Perturbed Akhmediev Breather FPUT Recurrence & Instability (`arXiv:2011.11402`, §4–§5)

Formalizes §4–§5 (lines 659–795) of Grinevich–Santini under standard Lean axioms:
1. Period-$L$ AB Fourier series (`hasSum_akhmedievBreather_abModalAngle`, etc.).
2. Perturbed Cauchy data & gaps (`abPerturbed{Init,Alpha,Beta}`,
   `exists_norm_abPerturbed{Alpha,Beta}_sub_le*`).
3. FPUT recurrence & double-scaling limits (`exists_int_fput{First,Shift}Pos_abAlphaLead`,
   `fput{FirstPos,ShiftPos}_abAlphaLead_mod`, `fput{First,Recurrence}Time_abAlphaLead`,
   `tendsto_fput{FirstPos,FirstTime,ShiftPos,RecurrenceTime}_abPerturbed*`,
   `periodic_fputMultiBreather_abModalAngle`, `norm_fputMultiBreather_abPerturbed_at_peak_sub_le`,
   `fputMultiBreather_abPerturbed_singleMode`, `doubleScaling_regime_nonvacuous_witness`).
4. Timescale hierarchy & Figure 1 (`instability_timescale_*`,
   `fputRecurrenceTime_abAlphaLead_lt_background`, `eventually_fputRecurrenceTime_*`,
   `fputRecurrenceTime_abAlphaLead_strictMono`, `tendsto_fputRecurrenceTime_abAlphaLead_zero`,
   `figureOne_L6_witness`, `figureOne_L6_perturbed_witness`).

**Source correspondence & errata**: `akhm_instability_last_03Dec.tex`, lines 663–764 & 784–792.
None in lines 659–795.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_11402

open Filter MeasureTheory Set PDE TauCeti
open scoped Topology

/-! ### 1. Period-`L` saturation-mode Fourier series -/

private lemma cexp_periodicIntWavenumber_eq {L : ℝ} (hL : Real.pi < L) (n : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * n * (2 * Real.pi * x / (Real.pi / Real.cos (abModalAngle L 1)))) =
      Complex.exp (Complex.I * periodicIntWavenumber L n * x) := by
  rw [← Complex.ofReal_div, period_abModalAngle_one hL.le, periodicIntWavenumber_def]
  congr 1; push_cast; ring

/-- Pointwise Fourier `HasSum` expansion of the saturation-mode AB on period $L > \pi$. -/
theorem hasSum_akhmedievBreather_abModalAngle {L : ℝ} (hL : Real.pi < L) (X T t x : ℝ) :
    HasSum (fun n : ℤ ↦ akhmedievFourierCoeff (abModalAngle L 1) X T t n *
      Complex.exp (Complex.I * periodicIntWavenumber L n * x))
      (akhmedievBreather (abModalAngle L 1) X T t x) :=
  (hasSum_akhmedievBreather_fourier (abModalAngle_one_pos hL)
    (abModalAngle_one_lt_pi_div_two hL) X T t x).congr_fun fun n ↦ by
      rw [cexp_periodicIntWavenumber_eq hL]

/-- Uniform spatial convergence on $\mathbb{R}$ of the saturation-mode AB Fourier partial sums. -/
theorem tendstoUniformly_akhmedievBreather_abModalAngle {L : ℝ} (hL : Real.pi < L) (X T t : ℝ) :
    TendstoUniformly (fun s : Finset ℤ ↦ fun x : ℝ ↦
      ∑ n ∈ s, akhmedievFourierCoeff (abModalAngle L 1) X T t n *
        Complex.exp (Complex.I * periodicIntWavenumber L n * x))
      (akhmedievBreather (abModalAngle L 1) X T t) atTop := by
  convert tendstoUniformly_akhmedievBreather_fourier (abModalAngle_one_pos hL)
    (abModalAngle_one_lt_pi_div_two hL) X T t using 3 with s x
  exact Finset.sum_congr rfl fun n _ ↦ by rw [cexp_periodicIntWavenumber_eq hL]

/-- Exact interval Fourier coefficients on $[0, L]$ of the saturation-mode AB for $L > \pi$. -/
theorem fourierCoeffOn_akhmedievBreather_abModalAngle {L : ℝ} (hL : Real.pi < L) (X T t : ℝ)
    (n : ℤ) :
    fourierCoeffOn (Real.pi_pos.trans hL) (akhmedievBreather (abModalAngle L 1) X T t) n =
      akhmedievFourierCoeff (abModalAngle L 1) X T t n := by
  have hgen : ∀ p : ℝ, p = Real.pi / Real.cos (abModalAngle L 1) → ∀ h0 : 0 < p,
      fourierCoeffOn h0 (akhmedievBreather (abModalAngle L 1) X T t) n =
        akhmedievFourierCoeff (abModalAngle L 1) X T t n := by
    rintro _ rfl h0; exact fourierCoeffOn_akhmedievBreather (abModalAngle_one_pos hL)
      (abModalAngle_one_lt_pi_div_two hL) X T t n
  exact hgen L (period_abModalAngle_one hL.le).symm (Real.pi_pos.trans hL)

/-! ### 2. Perturbed AB Cauchy data and spectral gap parameters -/

/-- Perturbed AB initial data $u(x,0) = e^{2i\phi}\mathcal{A}(x,0;\phi,X,T) + \varepsilon v(x)$. -/
def abPerturbedInit (φ X T ε : ℝ) (v : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Complex.I * φ) * akhmedievBreather φ X T 0 x + (ε : ℂ) * v x

lemma abPerturbedInit_def (φ X T ε : ℝ) (v : ℝ → ℂ) (x : ℝ) :
    abPerturbedInit φ X T ε v x =
      Complex.exp (2 * Complex.I * φ) * akhmedievBreather φ X T 0 x + (ε : ℂ) * v x := by rfl

@[simp, grind =] lemma abPerturbedInit_zero_eps (φ X T : ℝ) (v : ℝ → ℂ) (x : ℝ) :
    abPerturbedInit φ X T 0 v x =
      Complex.exp (2 * Complex.I * φ) * akhmedievBreather φ X T 0 x := by simp [abPerturbedInit_def]

/-- Spatial $(\pi / \cos\phi)$-periodicity of `abPerturbedInit` (`\eqref{Cauchy_1}`). -/
theorem periodic_abPerturbedInit {φ : ℝ} (hcos : Real.cos φ ≠ 0) (X T ε : ℝ) {v : ℝ → ℂ}
    (hv : Function.Periodic v (Real.pi / Real.cos φ)) :
    Function.Periodic (abPerturbedInit φ X T ε v) (Real.pi / Real.cos φ) := fun x ↦ by
  simp only [abPerturbedInit_def, periodic_akhmedievBreather hcos X T 0 x, hv x]

private lemma sin_ne_one_of_mem_Ioo {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Real.sin φ ≠ 1 := by
  have hc : 0 < Real.cos φ ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩)
  intro h; nlinarith [Real.sin_sq_add_cos_sq φ]

/-- Interval Fourier coefficients on $[0, \pi / \cos\phi]$ of `abPerturbedInit`. -/
theorem fourierCoeffOn_abPerturbedInit {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T ε : ℝ) {v : ℝ → ℂ} (hv : IntervalIntegrable v volume 0 (Real.pi / Real.cos φ)) (n : ℤ) :
    fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) (abPerturbedInit φ X T ε v) n =
      Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 n +
        (ε : ℂ) * fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) v n := by
  have hAB : IntervalIntegrable (akhmedievBreather φ X T 0) volume 0 (Real.pi / Real.cos φ) :=
    (contDiff_akhmedievBreather_space (sin_ne_one_of_mem_Ioo hφ₀ hφ₁) X T 0).continuous
      |>.intervalIntegrable 0 (Real.pi / Real.cos φ)
  rw [funext (abPerturbedInit_def φ X T ε v),
    TauCeti.fourierCoeffOn_add (akhmedievPeriod_pos hφ₀ hφ₁) (hAB.const_mul _) (hv.const_mul _),
    fourierCoeffOn.const_mul, fourierCoeffOn.const_mul, fourierCoeffOn_akhmedievBreather hφ₀ hφ₁]

/-- Perturbed AB $\alpha$-gap parameter $\tilde\alpha(\phi, X, T, \varepsilon; v_1, v_{-1})$. -/
def abPerturbedAlpha (φ X T ε : ℝ) (vPos vNeg : ℂ) : ℂ :=
  abGapAlpha φ 1
    (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 1 + (ε : ℂ) * vPos)
    (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 (-1) + (ε : ℂ) * vNeg)

lemma abPerturbedAlpha_def (φ X T ε : ℝ) (vPos vNeg : ℂ) :
    abPerturbedAlpha φ X T ε vPos vNeg = abGapAlpha φ 1
      (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 1 + (ε : ℂ) * vPos)
      (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 (-1) + (ε : ℂ) * vNeg) := by
  rfl

/-- Perturbed AB $\beta$-gap parameter $\tilde\beta(\phi, X, T, \varepsilon; v_1, v_{-1})$. -/
def abPerturbedBeta (φ X T ε : ℝ) (vPos vNeg : ℂ) : ℂ :=
  abGapBeta φ 1
    (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 1 + (ε : ℂ) * vPos)
    (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 (-1) + (ε : ℂ) * vNeg)

lemma abPerturbedBeta_def (φ X T ε : ℝ) (vPos vNeg : ℂ) :
    abPerturbedBeta φ X T ε vPos vNeg = abGapBeta φ 1
      (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 1 + (ε : ℂ) * vPos)
      (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 (-1) + (ε : ℂ) * vNeg) := by
  rfl

/-- Identification of `abPerturbedAlpha` on `v`'s modes with `abGapAlpha` on `abPerturbedInit`. -/
theorem abPerturbedAlpha_eq_abGapAlpha_fourierCoeffOn {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (X T ε : ℝ) {v : ℝ → ℂ}
    (hv : IntervalIntegrable v volume 0 (Real.pi / Real.cos φ)) :
    abPerturbedAlpha φ X T ε (fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) v 1)
        (fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) v (-1)) =
      abGapAlpha φ 1
        (fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) (abPerturbedInit φ X T ε v) 1)
        (fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) (abPerturbedInit φ X T ε v) (-1)) := by
  rw [abPerturbedAlpha_def, fourierCoeffOn_abPerturbedInit hφ₀ hφ₁ X T ε hv 1,
    fourierCoeffOn_abPerturbedInit hφ₀ hφ₁ X T ε hv (-1)]

/-- Identification of `abPerturbedBeta` on `v`'s modes with `abGapBeta` on `abPerturbedInit`. -/
theorem abPerturbedBeta_eq_abGapBeta_fourierCoeffOn {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (X T ε : ℝ) {v : ℝ → ℂ}
    (hv : IntervalIntegrable v volume 0 (Real.pi / Real.cos φ)) :
    abPerturbedBeta φ X T ε (fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) v 1)
        (fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) v (-1)) =
      abGapBeta φ 1
        (fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) (abPerturbedInit φ X T ε v) 1)
        (fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) (abPerturbedInit φ X T ε v) (-1)) := by
  rw [abPerturbedBeta_def, fourierCoeffOn_abPerturbedInit hφ₀ hφ₁ X T ε hv 1,
    fourierCoeffOn_abPerturbedInit hφ₀ hφ₁ X T ε hv (-1)]

private lemma abPerturbedAlpha_eq_add (φ X T ε : ℝ) (vPos vNeg : ℂ) :
    abPerturbedAlpha φ X T ε vPos vNeg =
      abGapAlpha φ 1 (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 1)
        (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 (-1)) +
        abGapAlpha φ ε vPos vNeg := by
  simp only [abPerturbedAlpha_def, abGapAlpha_def, Complex.ofReal_one, map_add, map_mul,
    Complex.conj_ofReal]; ring

private lemma abPerturbedBeta_eq_add (φ X T ε : ℝ) (vPos vNeg : ℂ) :
    abPerturbedBeta φ X T ε vPos vNeg =
      abGapBeta φ 1 (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 1)
        (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 (-1)) +
        abGapBeta φ ε vPos vNeg := by
  simp only [abPerturbedBeta_def, abGapBeta_def, Complex.ofReal_one, map_add, map_mul,
    Complex.conj_ofReal]; ring

private lemma norm_abGapAlpha_eps_eq (φ ε : ℝ) (vPos vNeg : ℂ) :
    ‖abGapAlpha φ ε vPos vNeg‖ = |ε| * ‖abGapAlpha φ 1 vPos vNeg‖ := by
  rw [abGapAlpha_def, abGapAlpha_one_eps, norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_abGapBeta_eps_eq (φ ε : ℝ) (vPos vNeg : ℂ) :
    ‖abGapBeta φ ε vPos vNeg‖ = |ε| * ‖abGapBeta φ 1 vPos vNeg‖ := by
  rw [abGapBeta_def, abGapBeta_one_eps, norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_abPerturbedAlpha_sub_lead_le_of_delta_le {φ T : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hδ : abInitDelta φ T ≤ 1 / 2) (X ε : ℝ) (vPos vNeg : ℂ) :
    ‖abPerturbedAlpha φ X T ε vPos vNeg - abAlphaLead φ X T‖ ≤
      48 * abInitDelta φ T ^ 3 + |ε| * ‖abGapAlpha φ 1 vPos vNeg‖ := by
  rw [abPerturbedAlpha_eq_add, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  have h0 : ‖abGapAlpha φ 1 (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 1)
      (Complex.exp (2 * Complex.I * φ) * akhmedievFourierCoeff φ X T 0 (-1)) -
      abAlphaLead φ X T‖ ≤ 48 * abInitDelta φ T ^ 3 := by
    rw [← abGapAlpha_mode_lead_eq φ X T, abGapAlpha_sub]
    exact (norm_abGapAlpha_one_le _ _ _).trans (by
      linarith [norm_cexp_two_I_mul_akhmedievFourierCoeff_sub_le hφ₀ hφ₁ hδ X (Or.inl rfl),
        norm_cexp_two_I_mul_akhmedievFourierCoeff_sub_le hφ₀ hφ₁ hδ X (Or.inr rfl)])
  rw [norm_abGapAlpha_eps_eq]; linarith

private lemma norm_abPerturbedBeta_sub_le_of_delta_le {φ T : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hδ : abInitDelta φ T ≤ 1 / 2) (X ε : ℝ) (vPos vNeg : ℂ) :
    ‖abPerturbedBeta φ X T ε vPos vNeg - abGapBeta φ ε vPos vNeg‖ ≤ 48 * abInitDelta φ T ^ 3 := by
  rw [abPerturbedBeta_eq_add, add_sub_cancel_right, ← sub_zero (abGapBeta φ 1 _ _),
    ← abGapBeta_mode_lead_eq_zero φ X T, abGapBeta_sub]
  exact (norm_abGapBeta_one_le _ _ _).trans (by
    linarith [norm_cexp_two_I_mul_akhmedievFourierCoeff_sub_le hφ₀ hφ₁ hδ X (Or.inl rfl),
      norm_cexp_two_I_mul_akhmedievFourierCoeff_sub_le hφ₀ hφ₁ hδ X (Or.inr rfl)])

/-- Sharp $O(|\varepsilon| + \delta^3)$ bound for `abPerturbedAlpha` (`\eqref{alpha_beta_pert}`). -/
theorem exists_norm_abPerturbedAlpha_sub_le_add {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (vPos vNeg : ℂ) :
    ∃ C > 0, ∀ᶠ T in atTop, ∀ X ε : ℝ,
      ‖abPerturbedAlpha φ X T ε vPos vNeg - abAlphaLead φ X T‖ ≤
        C * (|ε| + abInitDelta φ T ^ 3) := by
  let C := 48 + ‖abGapAlpha φ 1 vPos vNeg‖
  refine ⟨C, by positivity, ((tendsto_order.mp (tendsto_abInitDelta_atTop hφ₀ hφ₁)).2 (1 / 2)
    (by norm_num)).mono fun T hT X ε ↦ ?_⟩
  have hδ3 : 0 ≤ abInitDelta φ T ^ 3 := pow_nonneg (abInitDelta_pos φ T).le 3
  refine (norm_abPerturbedAlpha_sub_lead_le_of_delta_le hφ₀ hφ₁ hT.le X ε vPos vNeg).trans ?_
  dsimp only [C]; nlinarith [abs_nonneg ε, norm_nonneg (abGapAlpha φ 1 vPos vNeg)]

/-- Quantitative $\max(|\varepsilon|, \delta^2)$ bound for `abPerturbedAlpha`. -/
theorem exists_norm_abPerturbedAlpha_sub_le_max {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (vPos vNeg : ℂ) :
    ∃ C > 0, ∀ᶠ T in atTop, ∀ X ε : ℝ,
      ‖abPerturbedAlpha φ X T ε vPos vNeg - abAlphaLead φ X T‖ ≤
        C * max |ε| (abInitDelta φ T ^ 2) := by
  obtain ⟨C₀, hC₀, hev⟩ := exists_norm_abPerturbedAlpha_sub_le_add hφ₀ hφ₁ vPos vNeg
  refine ⟨2 * C₀, by positivity, ?_⟩
  filter_upwards [hev,
    (tendsto_order.mp (tendsto_abInitDelta_atTop hφ₀ hφ₁)).2 1 zero_lt_one] with T hb hT X ε
  have hδ3 : abInitDelta φ T ^ 3 ≤ abInitDelta φ T ^ 2 := by nlinarith [abInitDelta_pos φ T]
  refine (hb X ε).trans ?_
  nlinarith [le_max_left |ε| (abInitDelta φ T ^ 2), hδ3.trans (le_max_right |ε| _)]

/-- Quantitative $O(\delta^3)$ bound for `abPerturbedBeta` (`\eqref{alpha_beta_pert}`). -/
theorem exists_norm_abPerturbedBeta_sub_le {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (vPos vNeg : ℂ) :
    ∃ C > 0, ∀ᶠ T in atTop, ∀ X ε : ℝ,
      ‖abPerturbedBeta φ X T ε vPos vNeg - abGapBeta φ ε vPos vNeg‖ ≤
        C * abInitDelta φ T ^ 3 :=
  ⟨48, by norm_num, ((tendsto_order.mp (tendsto_abInitDelta_atTop hφ₀ hφ₁)).2 (1 / 2)
    (by norm_num)).mono fun _ hT X ε ↦
      norm_abPerturbedBeta_sub_le_of_delta_le hφ₀ hφ₁ hT.le X ε vPos vNeg⟩

/-- Quantitative $\max(\delta^3, \varepsilon^2)$ bound for `abPerturbedBeta`. -/
theorem exists_norm_abPerturbedBeta_sub_le_max {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (vPos vNeg : ℂ) :
    ∃ C > 0, ∀ᶠ T in atTop, ∀ X ε : ℝ,
      ‖abPerturbedBeta φ X T ε vPos vNeg - abGapBeta φ ε vPos vNeg‖ ≤
        C * max (abInitDelta φ T ^ 3) (ε ^ 2) := by
  obtain ⟨C, hC, hev⟩ := exists_norm_abPerturbedBeta_sub_le hφ₀ hφ₁ vPos vNeg
  exact ⟨C, hC, hev.mono fun T hT X ε ↦ (hT X ε).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le)⟩

/-! ### 3. Perturbed AB FPUT recurrence and double-scaling limits -/

private lemma abAlphaLead_eq_polar (φ X T : ℝ) :
    abAlphaLead φ X T = ((2 * abInitDelta φ T * Real.sin (2 * φ) ^ 2 : ℝ) : ℂ) *
      (Complex.cos ((akhmedievWavenumber φ * X - Real.pi / 2 : ℝ) : ℂ) +
        Complex.sin ((akhmedievWavenumber φ * X - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [abAlphaLead_def, show Complex.I * ((akhmedievWavenumber φ : ℂ) * X) =
      ((akhmedievWavenumber φ * X : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
  linear_combination 2 * (abInitDelta φ T : ℂ) * (Real.sin (akhmedievWavenumber φ * X) : ℂ) *
    ((Real.sin (2 * φ) ^ 2 : ℝ) : ℂ) * (-Complex.I_sq)

private lemma addCircle_coe_add_int_mul (x p : ℝ) (m : ℤ) :
    ((x + m * p : ℝ) : AddCircle p) = (x : AddCircle p) := by
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero,
    add_zero]

private lemma arg_mul_eq_add_floor {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Complex.arg (a * b) = Complex.arg a + Complex.arg b +
      2 * Real.pi * (⌊(Real.pi - (Complex.arg a + Complex.arg b)) / (2 * Real.pi)⌋ : ℝ) := by
  have hprod : a * b = ((‖a‖ * ‖b‖ : ℝ) : ℂ) *
      (Complex.cos ((Complex.arg a + Complex.arg b : ℝ) : ℂ) +
        Complex.sin ((Complex.arg a + Complex.arg b : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a, ← Complex.norm_mul_exp_arg_mul_I b]
    rw [← Complex.exp_mul_I, Complex.ofReal_mul, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have harg := Complex.arg_mul_cos_add_sin_mul_I_sub
    (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)) (Complex.arg a + Complex.arg b)
  rw [← hprod] at harg; linarith

/-- Integer-period lift $x^{(1)}(\alpha_{\mathrm{lead}}) = X + m (\pi / \cos\phi)$. -/
theorem exists_int_fputFirstPos_abAlphaLead {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T : ℝ) :
    ∃ m : ℤ, fputFirstPos φ (abAlphaLead φ X T) = X + m * (Real.pi / Real.cos φ) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩
  have hr : 0 < 2 * abInitDelta φ T * Real.sin (2 * φ) ^ 2 := mul_pos
    (mul_pos zero_lt_two (abInitDelta_pos φ T))
    (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
  let θ := akhmedievWavenumber φ * X - Real.pi / 2
  have harg := Complex.arg_mul_cos_add_sin_mul_I_sub hr θ
  rw [← abAlphaLead_eq_polar φ X T] at harg
  refine ⟨⌊(Real.pi - θ) / (2 * Real.pi)⌋, ?_⟩
  rw [fputFirstPos_def, show Complex.arg (abAlphaLead φ X T) =
      θ + 2 * Real.pi * (⌊(Real.pi - θ) / (2 * Real.pi)⌋ : ℝ) by linarith]
  dsimp only [θ]; rw [akhmedievWavenumber_def]; field_simp [hcos.ne']; ring

/-- Congruence $x^{(1)}(\alpha_{\mathrm{lead}}) \equiv X \pmod{\pi / \cos\phi}$. -/
theorem fputFirstPos_abAlphaLead_mod {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X T : ℝ) :
    ((fputFirstPos φ (abAlphaLead φ X T) : ℝ) : AddCircle (Real.pi / Real.cos φ)) =
      (X : AddCircle (Real.pi / Real.cos φ)) := by
  obtain ⟨m, hm⟩ := exists_int_fputFirstPos_abAlphaLead hφ₀ hφ₁ X T
  rw [hm, addCircle_coe_add_int_mul]

/-- Exact identity $t^{(1)}(\alpha_{\mathrm{lead}}) = T$ (`\eqref{parameters_2n}`). -/
theorem fputFirstTime_abAlphaLead {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X T : ℝ) :
    fputFirstTime φ (abAlphaLead φ X T) = T := by
  have hσ := akhmedievGrowth_pos hφ₀ hφ₁
  have hnorm : 2 * ‖abAlphaLead φ X T‖ = akhmedievGrowth φ ^ 2 * abInitDelta φ T := by
    rw [norm_abAlphaLead, akhmedievGrowth_def]; ring
  rw [fputFirstTime_def, hnorm, show akhmedievGrowth φ ^ 2 / (akhmedievGrowth φ ^ 2 *
      abInitDelta φ T) = Real.exp (akhmedievGrowth φ * T) by
      rw [abInitDelta_def, neg_mul, Real.exp_neg]; field_simp [hσ.ne', (Real.exp_pos _).ne'],
    Real.log_exp, inv_mul_cancel_left₀ hσ.ne']

/-- Integer-period lift of the leading-order spatial shift $\Delta X$ (`\eqref{parameters_2n}`). -/
theorem exists_int_fputShiftPos_abAlphaLead {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T : ℝ) {ε : ℝ} (hε : 0 < ε) {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    ∃ m : ℤ, fputShiftPos φ (abAlphaLead φ X T) (abGapBeta φ ε vPos vNeg) =
      X + Complex.arg (abGapBeta φ 1 vPos vNeg) / akhmedievWavenumber φ -
        (Real.pi / Real.cos φ) / 4 + m * (Real.pi / Real.cos φ) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩
  obtain ⟨m₁, hm₁⟩ := exists_int_fputFirstPos_abAlphaLead hφ₀ hφ₁ X T
  have hβ_eq : abGapBeta φ ε vPos vNeg = (ε : ℂ) * abGapBeta φ 1 vPos vNeg := by
    rw [abGapBeta_def, abGapBeta_one_eps]
  have hβ_ne : abGapBeta φ ε vPos vNeg ≠ 0 := by
    rw [hβ_eq]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') hβv
  have hβ_arg : Complex.arg (abGapBeta φ ε vPos vNeg) = Complex.arg (abGapBeta φ 1 vPos vNeg) := by
    rw [hβ_eq, Complex.arg_real_mul _ hε]
  let m₂ : ℤ := ⌊(Real.pi - (Complex.arg (abAlphaLead φ X T) +
    Complex.arg (abGapBeta φ ε vPos vNeg))) / (2 * Real.pi)⌋
  refine ⟨m₁ + m₂, ?_⟩
  rw [fputFirstPos_def] at hm₁
  rw [fputShiftPos_def, arg_mul_eq_add_floor (abAlphaLead_ne_zero hφ₀ hφ₁ X T) hβ_ne, hβ_arg]
  have hk : akhmedievWavenumber φ ≠ 0 := (akhmedievWavenumber_pos hφ₀ hφ₁).ne'
  rw [add_div, add_div, show Complex.arg (abAlphaLead φ X T) / akhmedievWavenumber φ =
    X + (m₁ : ℝ) * (Real.pi / Real.cos φ) - (Real.pi / Real.cos φ) / 4 by linarith]
  dsimp only [m₂]; rw [hβ_arg, akhmedievWavenumber_def, Int.cast_add]; field_simp [hcos.ne']; ring

/-- Congruence for the leading-order spatial shift $\Delta X$ in `AddCircle`. -/
theorem fputShiftPos_abAlphaLead_mod {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T : ℝ) {ε : ℝ} (hε : 0 < ε) {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    ((fputShiftPos φ (abAlphaLead φ X T) (abGapBeta φ ε vPos vNeg) : ℝ) :
        AddCircle (Real.pi / Real.cos φ)) =
      ((X + Complex.arg (abGapBeta φ 1 vPos vNeg) / akhmedievWavenumber φ -
        (Real.pi / Real.cos φ) / 4 : ℝ) : AddCircle (Real.pi / Real.cos φ)) := by
  obtain ⟨m, hm⟩ := exists_int_fputShiftPos_abAlphaLead hφ₀ hφ₁ X T hε hβv
  rw [hm, addCircle_coe_add_int_mul]

/-- Leading-order FPUT recurrence time $\Delta T$ (`\eqref{parameters_2n}`, lines 742–743). -/
theorem fputRecurrenceTime_abAlphaLead {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T : ℝ) {ε : ℝ} (hε : 0 < ε) {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    fputRecurrenceTime φ (abAlphaLead φ X T) (abGapBeta φ ε vPos vNeg) =
      T + (akhmedievGrowth φ)⁻¹ *
        Real.log (akhmedievGrowth φ ^ 2 / (2 * ε * ‖abGapBeta φ 1 vPos vNeg‖)) := by
  have hβ_norm : ‖abGapBeta φ ε vPos vNeg‖ = ε * ‖abGapBeta φ 1 vPos vNeg‖ := by
    rw [norm_abGapBeta_eps_eq, abs_of_pos hε]
  have hβ_ne : abGapBeta φ ε vPos vNeg ≠ 0 := by
    rw [← norm_ne_zero_iff, hβ_norm]; exact mul_ne_zero hε.ne' (norm_ne_zero_iff.mpr hβv)
  rw [fputRecurrenceTime_eq_add φ (abAlphaLead_ne_zero hφ₀ hφ₁ X T) hβ_ne,
    fputFirstTime_abAlphaLead hφ₀ hφ₁ X T, fputFirstTime_def, hβ_norm, ← mul_assoc]

private lemma tendsto_abPerturbedAlpha_div_lead {ι : Type*} {l : Filter ι} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X : ℝ) {T ε : ι → ℝ} (hT : Tendsto T l atTop)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hεδ : Tendsto (fun i ↦ ε i / abInitDelta φ (T i)) l (𝓝 0)) (vPos vNeg : ℂ) :
    Tendsto (fun i ↦ abPerturbedAlpha φ X (T i) (ε i) vPos vNeg / abAlphaLead φ X (T i))
      l (𝓝 1) := by
  obtain ⟨C, _, hev⟩ := exists_norm_abPerturbedAlpha_sub_le_add hφ₀ hφ₁ vPos vNeg
  have hsin2 : 0 < 2 * Real.sin (2 * φ) ^ 2 :=
    mul_pos zero_lt_two (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
  have hδ2 : Tendsto (fun i ↦ abInitDelta φ (T i) ^ 2) l (𝓝 0) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero] using
      ((tendsto_abInitDelta_atTop hφ₀ hφ₁).comp hT).pow 2
  have hsub : Tendsto (fun i ↦
      abPerturbedAlpha φ X (T i) (ε i) vPos vNeg / abAlphaLead φ X (T i) - 1) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [add_zero, mul_zero] using
        (hεδ.add hδ2).const_mul (C / (2 * Real.sin (2 * φ) ^ 2)))
    filter_upwards [hT.eventually hev, hε_pos] with i hb hεi
    have hδi : 0 < abInitDelta φ (T i) := abInitDelta_pos φ (T i)
    rw [div_sub_one (abAlphaLead_ne_zero hφ₀ hφ₁ X (T i)), norm_div, norm_abAlphaLead]
    exact (div_le_div_of_nonneg_right (hb X (ε i)) (by positivity)).trans_eq
      (by rw [abs_of_pos hεi]; field_simp [hδi.ne', hsin2.ne'])
  simpa using hsub.add_const (1 : ℂ)

private lemma tendsto_abPerturbedBeta_div_lead {ι : Type*} {l : Filter ι} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X : ℝ) {T ε : ι → ℝ} (hT : Tendsto T l atTop)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hδ3ε : Tendsto (fun i ↦ abInitDelta φ (T i) ^ 3 / ε i) l (𝓝 0))
    {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    Tendsto (fun i ↦ abPerturbedBeta φ X (T i) (ε i) vPos vNeg / abGapBeta φ (ε i) vPos vNeg)
      l (𝓝 1) := by
  obtain ⟨C, _, hev⟩ := exists_norm_abPerturbedBeta_sub_le hφ₀ hφ₁ vPos vNeg
  have hβ1 : 0 < ‖abGapBeta φ 1 vPos vNeg‖ := norm_pos_iff.mpr hβv
  have hsub : Tendsto (fun i ↦
      abPerturbedBeta φ X (T i) (ε i) vPos vNeg / abGapBeta φ (ε i) vPos vNeg - 1) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using hδ3ε.const_mul (C / ‖abGapBeta φ 1 vPos vNeg‖))
    filter_upwards [hT.eventually hev, hε_pos] with i hb hεi
    have hβ_norm : ‖abGapBeta φ (ε i) vPos vNeg‖ = ε i * ‖abGapBeta φ 1 vPos vNeg‖ := by
      rw [norm_abGapBeta_eps_eq, abs_of_pos hεi]
    have hβ_ne : abGapBeta φ (ε i) vPos vNeg ≠ 0 := by rw [← norm_ne_zero_iff, hβ_norm]; positivity
    rw [div_sub_one hβ_ne, norm_div, hβ_norm]
    exact (div_le_div_of_nonneg_right (hb X (ε i)) (by positivity)).trans_eq
      (by field_simp [hεi.ne', hβ1.ne'])
  simpa using hsub.add_const (1 : ℂ)

private lemma tendsto_arg_div_k_addCircle_of_div_one {ι : Type*} {l : Filter ι} {φ : ℝ}
    (hcos : 0 < Real.cos φ) {z w : ι → ℂ} (hzw : Tendsto (fun i ↦ z i / w i) l (𝓝 1))
    (c target : ℝ)
    (hw : ∀ᶠ i in l, ((Complex.arg (w i) / akhmedievWavenumber φ + c : ℝ) :
      AddCircle (Real.pi / Real.cos φ)) = (target : AddCircle (Real.pi / Real.cos φ))) :
    Tendsto (fun i ↦ ((Complex.arg (z i) / akhmedievWavenumber φ + c : ℝ) :
      AddCircle (Real.pi / Real.cos φ))) l (𝓝 (target : AddCircle (Real.pi / Real.cos φ))) := by
  have h1 : Tendsto (fun i ↦ Complex.arg (z i / w i)) l (𝓝 0) := by
    simpa only [Function.comp_def, Complex.arg_one] using
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hzw
  have harg0 : Tendsto (fun i ↦ Complex.arg (z i / w i) / akhmedievWavenumber φ + target)
      l (𝓝 target) := by
    simpa only [zero_div, zero_add] using (h1.div_const (akhmedievWavenumber φ)).add_const target
  refine ((AddCircle.continuous_mk' (Real.pi / Real.cos φ)).continuousAt.tendsto.comp
    harg0).congr' ?_
  filter_upwards [hzw.eventually_ne one_ne_zero, hw] with i hq_ne hwi
  obtain ⟨_, hwi_ne⟩ := div_ne_zero_iff.mp hq_ne
  let m : ℤ := ⌊(Real.pi - (Complex.arg (z i / w i) + Complex.arg (w i))) / (2 * Real.pi)⌋
  have hsplit : Complex.arg (z i) / akhmedievWavenumber φ + c =
      Complex.arg (z i / w i) / akhmedievWavenumber φ +
        (Complex.arg (w i) / akhmedievWavenumber φ + c) + m * (Real.pi / Real.cos φ) := by
    have harg := arg_mul_eq_add_floor hq_ne hwi_ne
    rw [div_mul_cancel₀ (z i) hwi_ne] at harg
    rw [harg, akhmedievWavenumber_def]; dsimp only [m]; field_simp [hcos.ne']; ring
  change ((Complex.arg (z i / w i) / akhmedievWavenumber φ + target : ℝ) :
      AddCircle (Real.pi / Real.cos φ)) = _
  rw [hsplit, addCircle_coe_add_int_mul, AddCircle.coe_add, AddCircle.coe_add, hwi]

private lemma tendsto_log_norm_sub_of_div_one {ι : Type*} {l : Filter ι} {φ A : ℝ} (hA : 0 < A)
    {z w : ι → ℂ} (hzw : Tendsto (fun i ↦ z i / w i) l (𝓝 1)) :
    Tendsto (fun i ↦ (akhmedievGrowth φ)⁻¹ * Real.log (A / ‖z i‖) -
      (akhmedievGrowth φ)⁻¹ * Real.log (A / ‖w i‖)) l (𝓝 0) := by
  have hnorm : Tendsto (fun i ↦ ‖z i / w i‖) l (𝓝 1) := by
    simpa only [Function.comp_def, norm_one] using continuous_norm.continuousAt.tendsto.comp hzw
  have hlog : Tendsto (fun i ↦ -(akhmedievGrowth φ)⁻¹ * Real.log ‖z i / w i‖) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one, mul_zero] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hnorm).const_mul (-(akhmedievGrowth φ)⁻¹)
  refine hlog.congr' ?_
  filter_upwards [hzw.eventually_ne one_ne_zero] with i hq_ne
  obtain ⟨hzi, hwi⟩ := div_ne_zero_iff.mp hq_ne
  have hzn := norm_pos_iff.mpr hzi; have hwn := norm_pos_iff.mpr hwi
  rw [← mul_sub, ← Real.log_div (div_pos hA hzn).ne' (div_pos hA hwn).ne',
    show (A / ‖z i‖) / (A / ‖w i‖) = (‖z i / w i‖)⁻¹ by
      rw [norm_div]; field_simp [hA.ne', hzn.ne', hwn.ne'], Real.log_inv]; ring

/-- Convergence $x^{(1)}(\tilde\alpha) \to X$ in `AddCircle (Real.pi / Real.cos φ)`. -/
theorem tendsto_fputFirstPos_abPerturbed {ι : Type*} {l : Filter ι} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X : ℝ) {T ε : ι → ℝ} (hT : Tendsto T l atTop)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hεδ : Tendsto (fun i ↦ ε i / abInitDelta φ (T i)) l (𝓝 0)) (vPos vNeg : ℂ) :
    Tendsto (fun i ↦ ((fputFirstPos φ (abPerturbedAlpha φ X (T i) (ε i) vPos vNeg) : ℝ) :
        AddCircle (Real.pi / Real.cos φ)))
      l (𝓝 (X : AddCircle (Real.pi / Real.cos φ))) := by
  simp_rw [fputFirstPos_def]
  exact tendsto_arg_div_k_addCircle_of_div_one (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩)
    (tendsto_abPerturbedAlpha_div_lead hφ₀ hφ₁ X hT hε_pos hεδ vPos vNeg) _ X
    (Eventually.of_forall fun i ↦ by
      rw [← fputFirstPos_def]; exact fputFirstPos_abAlphaLead_mod hφ₀ hφ₁ X (T i))

/-- Convergence $t^{(1)}(\tilde\alpha) - T_i \to 0$ for $\varepsilon / \delta \to 0$. -/
theorem tendsto_fputFirstTime_abPerturbed_sub {ι : Type*} {l : Filter ι} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X : ℝ) {T ε : ι → ℝ} (hT : Tendsto T l atTop)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hεδ : Tendsto (fun i ↦ ε i / abInitDelta φ (T i)) l (𝓝 0)) (vPos vNeg : ℂ) :
    Tendsto (fun i ↦ fputFirstTime φ (abPerturbedAlpha φ X (T i) (ε i) vPos vNeg) - T i)
      l (𝓝 0) := by
  have hσ2 : 0 < akhmedievGrowth φ ^ 2 / 2 :=
    div_pos (sq_pos_of_pos (akhmedievGrowth_pos hφ₀ hφ₁)) zero_lt_two
  refine (tendsto_log_norm_sub_of_div_one (φ := φ) hσ2
    (tendsto_abPerturbedAlpha_div_lead hφ₀ hφ₁ X hT hε_pos hεδ vPos vNeg)).congr fun i ↦ ?_
  conv_rhs => enter [2]; rw [← fputFirstTime_abAlphaLead hφ₀ hφ₁ X (T i)]
  simp only [fputFirstTime_def, div_div]

private lemma tendsto_abPerturbedProd_div_lead {ι : Type*} {l : Filter ι} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X : ℝ) {T ε : ι → ℝ} (hT : Tendsto T l atTop)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hεδ : Tendsto (fun i ↦ ε i / abInitDelta φ (T i)) l (𝓝 0))
    (hδ3ε : Tendsto (fun i ↦ abInitDelta φ (T i) ^ 3 / ε i) l (𝓝 0))
    {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    Tendsto (fun i ↦
      (abPerturbedAlpha φ X (T i) (ε i) vPos vNeg * abPerturbedBeta φ X (T i) (ε i) vPos vNeg) /
        (abAlphaLead φ X (T i) * abGapBeta φ (ε i) vPos vNeg)) l (𝓝 1) := by
  simpa only [mul_div_mul_comm, mul_one] using
    (tendsto_abPerturbedAlpha_div_lead hφ₀ hφ₁ X hT hε_pos hεδ vPos vNeg).mul
      (tendsto_abPerturbedBeta_div_lead hφ₀ hφ₁ X hT hε_pos hδ3ε hβv)

private lemma tendsto_norm_abPerturbedProd_div_lead {ι : Type*} {l : Filter ι} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X : ℝ) {T ε : ι → ℝ} (hT : Tendsto T l atTop)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hεδ : Tendsto (fun i ↦ ε i / abInitDelta φ (T i)) l (𝓝 0))
    (hδ3ε : Tendsto (fun i ↦ abInitDelta φ (T i) ^ 3 / ε i) l (𝓝 0))
    {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    Tendsto (fun i ↦
      ‖abPerturbedAlpha φ X (T i) (ε i) vPos vNeg * abPerturbedBeta φ X (T i) (ε i) vPos vNeg‖ /
        ‖abAlphaLead φ X (T i) * abGapBeta φ (ε i) vPos vNeg‖) l (𝓝 1) := by
  simpa only [Function.comp_def, norm_div, norm_one] using
    continuous_norm.continuousAt.tendsto.comp
      (tendsto_abPerturbedProd_div_lead hφ₀ hφ₁ X hT hε_pos hεδ hδ3ε hβv)

/-- Double-scaling convergence of $\Delta X(\tilde\alpha, \tilde\beta)$ in `AddCircle`. -/
theorem tendsto_fputShiftPos_abPerturbed {ι : Type*} {l : Filter ι} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X : ℝ) {T ε : ι → ℝ} (hT : Tendsto T l atTop)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hεδ : Tendsto (fun i ↦ ε i / abInitDelta φ (T i)) l (𝓝 0))
    (hδ3ε : Tendsto (fun i ↦ abInitDelta φ (T i) ^ 3 / ε i) l (𝓝 0))
    {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    Tendsto (fun i ↦ ((fputShiftPos φ (abPerturbedAlpha φ X (T i) (ε i) vPos vNeg)
          (abPerturbedBeta φ X (T i) (ε i) vPos vNeg) : ℝ) : AddCircle (Real.pi / Real.cos φ)))
      l (𝓝 ((X + Complex.arg (abGapBeta φ 1 vPos vNeg) / akhmedievWavenumber φ -
        (Real.pi / Real.cos φ) / 4 : ℝ) : AddCircle (Real.pi / Real.cos φ))) := by
  have h := tendsto_arg_div_k_addCircle_of_div_one (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩)
    (tendsto_abPerturbedProd_div_lead hφ₀ hφ₁ X hT hε_pos hεδ hδ3ε hβv) 0
    (X + Complex.arg (abGapBeta φ 1 vPos vNeg) / akhmedievWavenumber φ -
      (Real.pi / Real.cos φ) / 4)
    (hε_pos.mono fun i hεi ↦ by
      rw [add_zero, ← fputShiftPos_def]; exact fputShiftPos_abAlphaLead_mod hφ₀ hφ₁ X (T i) hεi hβv)
  simpa only [fputShiftPos_def, add_zero] using h

/-- Double-scaling convergence of $\Delta T(\tilde\alpha, \tilde\beta)$ (lines 742–743). -/
theorem tendsto_fputRecurrenceTime_abPerturbed_sub {ι : Type*} {l : Filter ι} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X : ℝ) {T ε : ι → ℝ} (hT : Tendsto T l atTop)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hεδ : Tendsto (fun i ↦ ε i / abInitDelta φ (T i)) l (𝓝 0))
    (hδ3ε : Tendsto (fun i ↦ abInitDelta φ (T i) ^ 3 / ε i) l (𝓝 0))
    {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    Tendsto (fun i ↦ fputRecurrenceTime φ (abPerturbedAlpha φ X (T i) (ε i) vPos vNeg)
        (abPerturbedBeta φ X (T i) (ε i) vPos vNeg) -
      (T i + (akhmedievGrowth φ)⁻¹ *
        Real.log (akhmedievGrowth φ ^ 2 / (2 * ε i * ‖abGapBeta φ 1 vPos vNeg‖)))) l (𝓝 0) := by
  have hσ4 : 0 < akhmedievGrowth φ ^ 4 / 4 :=
    div_pos (pow_pos (akhmedievGrowth_pos hφ₀ hφ₁) 4) (by norm_num)
  refine (tendsto_log_norm_sub_of_div_one (φ := φ) hσ4
    (tendsto_abPerturbedProd_div_lead hφ₀ hφ₁ X hT hε_pos hεδ hδ3ε hβv)).congr' ?_
  filter_upwards [hε_pos] with i hεi
  rw [← fputRecurrenceTime_abAlphaLead hφ₀ hφ₁ X (T i) hεi hβv, fputRecurrenceTime_def,
    fputRecurrenceTime_def, div_div, div_div]

/-- Spatial $L$-periodicity of `fputMultiBreather (abModalAngle L 1)` for $L > \pi$. -/
theorem periodic_fputMultiBreather_abModalAngle {L : ℝ} (hL : Real.pi < L)
    (α₁ β₁ : ℂ) (n : ℕ) (t : ℝ) :
    Function.Periodic (fputMultiBreather (abModalAngle L 1) α₁ β₁ n t) L := by
  simpa only [period_abModalAngle_one hL.le] using
    periodic_fputMultiBreather (abModalAngle_one_pos hL) (abModalAngle_one_lt_pi_div_two hL)
      α₁ β₁ n t

/-- Peak isolation bound for `fputMultiBreather (abModalAngle L 1)`. -/
theorem norm_fputMultiBreather_abPerturbed_at_peak_sub_le {L : ℝ} (hL : Real.pi < L)
    (X T ε : ℝ) (vPos vNeg : ℂ) {k n : ℕ} (hk : k ≤ n)
    (hdT : 0 ≤ fputRecurrenceTime (abModalAngle L 1)
      (abPerturbedAlpha (abModalAngle L 1) X T ε vPos vNeg)
      (abPerturbedBeta (abModalAngle L 1) X T ε vPos vNeg)) :
    let φ := abModalAngle L 1
    let α := abPerturbedAlpha φ X T ε vPos vNeg
    let β := abPerturbedBeta φ X T ε vPos vNeg
    ‖fputMultiBreather φ α β n (fputAppearanceTime φ α β k) (fputAppearancePos φ α β k) -
        Complex.exp (Complex.I * fputPhase φ k + 2 * Complex.I * fputAppearanceTime φ α β k) *
          ((1 + 2 * Real.sin φ : ℝ) : ℂ)‖ ≤
      (4 * n / (1 - Real.sin φ)) *
        Real.exp (-akhmedievGrowth φ * fputRecurrenceTime φ α β) :=
  norm_fputMultiBreather_at_peak_sub_le (abModalAngle_one_pos hL)
    (abModalAngle_one_lt_pi_div_two hL) _ _ hk hdT

/-- Single-mode ($N = 1$, $\pi < L < 2\pi$) synthesis for `\eqref{unif_sol_Cauchy_2}`. -/
theorem fputMultiBreather_abPerturbed_singleMode {L : ℝ} (hL₁ : Real.pi < L)
    (hL₂ : L < 2 * Real.pi) (X T ε : ℝ) (vPos vNeg : ℂ) (n : ℕ) (t : ℝ) :
    {j ∈ Finset.Icc 1 ⌊L / Real.pi⌋₊ | 0 < miGrowthRate (periodicWavenumber L j)} = {1} ∧
      abModalAngle L 1 < Real.pi / 3 ∧
      Function.Periodic (fputMultiBreather (abModalAngle L 1)
        (abPerturbedAlpha (abModalAngle L 1) X T ε vPos vNeg)
        (abPerturbedBeta (abModalAngle L 1) X T ε vPos vNeg) n t) L :=
  ⟨filter_miGrowthRate_periodicWavenumber_pos_eq_singleton hL₁ hL₂,
    abModalAngle_one_lt_pi_div_three hL₁ hL₂, periodic_fputMultiBreather_abModalAngle hL₁ _ _ n t⟩

/-- Joint non-vacuity witness $T_n = n$, $\varepsilon_n = \delta(\phi, n)^2$. -/
theorem doubleScaling_regime_nonvacuous_witness {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    let T : ℕ → ℝ := fun n ↦ (n : ℝ)
    let ε : ℕ → ℝ := fun n ↦ abInitDelta φ n ^ 2
    Tendsto T atTop atTop ∧ (∀ᶠ n in atTop, 0 < ε n) ∧
      Tendsto (fun n ↦ ε n / abInitDelta φ (T n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ abInitDelta φ (T n) ^ 3 / ε n) atTop (𝓝 0) := by
  intro T ε
  have hT : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop
  have hδ0 : Tendsto (fun n : ℕ ↦ abInitDelta φ (T n)) atTop (𝓝 0) :=
    (tendsto_abInitDelta_atTop hφ₀ hφ₁).comp hT
  refine ⟨hT, Eventually.of_forall fun n ↦ sq_pos_of_pos (abInitDelta_pos φ n),
    hδ0.congr fun n ↦ by
      dsimp only [T, ε]; rw [sq, mul_div_cancel_right₀ _ (abInitDelta_pos φ n).ne'],
    hδ0.congr fun n ↦ by dsimp only [T, ε]; field_simp [(abInitDelta_pos φ n).ne']⟩

/-! ### 4. Instability timescale hierarchy -/

/-- Positivity $0 < \sigma^{-1} |\log \varepsilon|$ for $0 < \varepsilon < \delta < 1$. -/
theorem instability_timescale_pos {σ ε δ : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hεδ : ε < δ)
    (hδ1 : δ < 1) : 0 < σ⁻¹ * |Real.log ε| :=
  mul_pos (inv_pos.mpr hσ) (abs_pos.mpr (Real.log_neg hε (hεδ.trans hδ1)).ne)

/-- First hierarchy inequality: $\sigma^{-1}|\log\varepsilon|$ is below the AB-product scale. -/
theorem instability_timescale_lt_product {σ ε δ : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hεδ : ε < δ)
    (hδ1 : δ < 1) : σ⁻¹ * |Real.log ε| < σ⁻¹ * |Real.log (ε * δ)| := by
  have hlt := Real.log_lt_log (mul_pos hε (hε.trans hεδ)) (mul_lt_of_lt_one_right hε hδ1)
  have hneg := Real.log_neg hε (hεδ.trans hδ1)
  rw [abs_of_neg hneg, abs_of_neg (hlt.trans hneg)]
  exact mul_lt_mul_of_pos_left (neg_lt_neg hlt) (inv_pos.mpr hσ)

/-- Second hierarchy inequality: AB-product scale is below Stokes-background scale. -/
theorem instability_timescale_product_lt_sq {σ ε δ : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hεδ : ε < δ)
    (hδ1 : δ < 1) : σ⁻¹ * |Real.log (ε * δ)| < σ⁻¹ * |Real.log (ε ^ 2)| := by
  have hlt := Real.log_lt_log (sq_pos_of_pos hε) (by rw [sq]; exact mul_lt_mul_of_pos_left hεδ hε)
  have hneg := Real.log_neg (mul_pos hε (hε.trans hεδ))
    ((mul_lt_of_lt_one_right hε hδ1).trans (hεδ.trans hδ1))
  rw [abs_of_neg hneg, abs_of_neg (hlt.trans hneg)]
  exact mul_lt_mul_of_pos_left (neg_lt_neg hlt) (inv_pos.mpr hσ)

private lemma fputRecurrenceTime_lt_of_norm_lt {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {α₁ β₁ α₂ β₂ : ℂ} (h0 : 0 < ‖α₂ * β₂‖) (hlt : ‖α₂ * β₂‖ < ‖α₁ * β₁‖) :
    fputRecurrenceTime φ α₁ β₁ < fputRecurrenceTime φ α₂ β₂ := by
  have hσ := akhmedievGrowth_pos hφ₀ hφ₁
  have hσ4 : 0 < akhmedievGrowth φ ^ 4 := pow_pos hσ 4
  rw [fputRecurrenceTime_def, fputRecurrenceTime_def]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hσ4 (by linarith))
    (div_lt_div_of_pos_left hσ4 (by positivity) (by linarith))) (inv_pos.mpr hσ)

/-- Leading-order AB vs Stokes-background recurrence-time comparison (lines 753–757). -/
theorem fputRecurrenceTime_abAlphaLead_lt_background {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (X T : ℝ) {ε : ℝ} (hε : 0 < ε) {vPos vNeg : ℂ}
    (hαv : abGapAlpha φ 1 vPos vNeg ≠ 0) (hβv : abGapBeta φ 1 vPos vNeg ≠ 0)
    (hscale : ε * ‖abGapAlpha φ 1 vPos vNeg‖ < 2 * abInitDelta φ T * Real.sin (2 * φ) ^ 2) :
    fputRecurrenceTime φ (abAlphaLead φ X T) (abGapBeta φ ε vPos vNeg) <
      fputRecurrenceTime φ (abGapAlpha φ ε vPos vNeg) (abGapBeta φ ε vPos vNeg) := by
  have hα_norm : ‖abGapAlpha φ ε vPos vNeg‖ = ε * ‖abGapAlpha φ 1 vPos vNeg‖ := by
    rw [norm_abGapAlpha_eps_eq, abs_of_pos hε]
  have hβ_pos : 0 < ‖abGapBeta φ ε vPos vNeg‖ := by
    rw [norm_abGapBeta_eps_eq, abs_of_pos hε]; exact mul_pos hε (norm_pos_iff.mpr hβv)
  refine fputRecurrenceTime_lt_of_norm_lt hφ₀ hφ₁ ?_ ?_
  · rw [norm_mul, hα_norm]; exact mul_pos (mul_pos hε (norm_pos_iff.mpr hαv)) hβ_pos
  · rw [norm_mul, norm_mul, hα_norm, norm_abAlphaLead]; exact mul_lt_mul_of_pos_right hscale hβ_pos

/-- Asymptotic AB vs Stokes-background recurrence comparison on $(\tilde\alpha, \tilde\beta)$. -/
theorem eventually_fputRecurrenceTime_abPerturbed_lt_background {ι : Type*} {l : Filter ι}
    {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (X : ℝ) {T ε : ι → ℝ}
    (hT : Tendsto T l atTop) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hεδ : Tendsto (fun i ↦ ε i / abInitDelta φ (T i)) l (𝓝 0))
    (hδ3ε : Tendsto (fun i ↦ abInitDelta φ (T i) ^ 3 / ε i) l (𝓝 0))
    {vPos vNeg : ℂ} (hαv : abGapAlpha φ 1 vPos vNeg ≠ 0) (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    ∀ᶠ i in l, fputRecurrenceTime φ (abPerturbedAlpha φ X (T i) (ε i) vPos vNeg)
        (abPerturbedBeta φ X (T i) (ε i) vPos vNeg) <
      fputRecurrenceTime φ (abGapAlpha φ (ε i) vPos vNeg) (abGapBeta φ (ε i) vPos vNeg) := by
  have hnorm := tendsto_norm_abPerturbedProd_div_lead hφ₀ hφ₁ X hT hε_pos hεδ hδ3ε hβv
  have hsin2 : 0 < 2 * Real.sin (2 * φ) ^ 2 :=
    mul_pos zero_lt_two (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
  have hbg_ratio : Tendsto (fun i ↦ (‖abGapAlpha φ 1 vPos vNeg‖ / (2 * Real.sin (2 * φ) ^ 2)) *
      (ε i / abInitDelta φ (T i))) l (𝓝 0) := by
    simpa only [mul_zero] using
      hεδ.const_mul (‖abGapAlpha φ 1 vPos vNeg‖ / (2 * Real.sin (2 * φ) ^ 2))
  filter_upwards [hε_pos, (tendsto_order.mp hnorm).1 (1 / 2) (by norm_num),
    (tendsto_order.mp hbg_ratio).2 (1 / 2) (by norm_num)] with i hεi hp_gt hbg_lt
  have hα_bg : ‖abGapAlpha φ (ε i) vPos vNeg‖ = ε i * ‖abGapAlpha φ 1 vPos vNeg‖ := by
    rw [norm_abGapAlpha_eps_eq, abs_of_pos hεi]
  have hβ_bg : 0 < ‖abGapBeta φ (ε i) vPos vNeg‖ := by
    rw [norm_abGapBeta_eps_eq, abs_of_pos hεi]; exact mul_pos hεi (norm_pos_iff.mpr hβv)
  have hδi := abInitDelta_pos φ (T i)
  have hden_pos : 0 < 2 * abInitDelta φ (T i) * Real.sin (2 * φ) ^ 2 := by
    linarith [mul_pos hδi hsin2]
  have hp_low : (1 / 2) * ‖abAlphaLead φ X (T i) * abGapBeta φ (ε i) vPos vNeg‖ <
      ‖abPerturbedAlpha φ X (T i) (ε i) vPos vNeg * abPerturbedBeta φ X (T i) (ε i) vPos vNeg‖ :=
    (lt_div_iff₀ (by rw [norm_mul, norm_abAlphaLead]; exact mul_pos hden_pos hβ_bg)).mp hp_gt
  have hbg_up : ‖abGapAlpha φ (ε i) vPos vNeg * abGapBeta φ (ε i) vPos vNeg‖ <
      (1 / 2) * ‖abAlphaLead φ X (T i) * abGapBeta φ (ε i) vPos vNeg‖ := by
    have h1 : (ε i * ‖abGapAlpha φ 1 vPos vNeg‖) /
        (2 * abInitDelta φ (T i) * Real.sin (2 * φ) ^ 2) < 1 / 2 := by
      rwa [show (ε i * ‖abGapAlpha φ 1 vPos vNeg‖) /
          (2 * abInitDelta φ (T i) * Real.sin (2 * φ) ^ 2) =
        (‖abGapAlpha φ 1 vPos vNeg‖ / (2 * Real.sin (2 * φ) ^ 2)) * (ε i / abInitDelta φ (T i)) by
          field_simp [hδi.ne', hsin2.ne']]
    rw [norm_mul, norm_mul, hα_bg, norm_abAlphaLead, ← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hden_pos).mp h1) hβ_bg
  refine fputRecurrenceTime_lt_of_norm_lt hφ₀ hφ₁ ?_ (hbg_up.trans hp_low)
  rw [norm_mul, hα_bg]; exact mul_pos (mul_pos hεi (norm_pos_iff.mpr hαv)) hβ_bg

/-- Strict monotonicity in $T$ of the leading-order perturbed AB recurrence time (line 763). -/
theorem fputRecurrenceTime_abAlphaLead_strictMono {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X : ℝ) {ε : ℝ} (hε : 0 < ε) {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0)
    {T₁ T₂ : ℝ} (hT : T₁ < T₂) :
    fputRecurrenceTime φ (abAlphaLead φ X T₁) (abGapBeta φ ε vPos vNeg) <
      fputRecurrenceTime φ (abAlphaLead φ X T₂) (abGapBeta φ ε vPos vNeg) := by
  rw [fputRecurrenceTime_abAlphaLead hφ₀ hφ₁ X T₁ hε hβv,
    fputRecurrenceTime_abAlphaLead hφ₀ hφ₁ X T₂ hε hβv]; linarith

/-- Limit of the leading-order perturbed AB recurrence time as $T \to 0$ (line 763). -/
theorem tendsto_fputRecurrenceTime_abAlphaLead_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X : ℝ) {ε : ℝ} (hε : 0 < ε) {vPos vNeg : ℂ} (hβv : abGapBeta φ 1 vPos vNeg ≠ 0) :
    Tendsto (fun T ↦ fputRecurrenceTime φ (abAlphaLead φ X T) (abGapBeta φ ε vPos vNeg)) (𝓝 0)
      (𝓝 ((akhmedievGrowth φ)⁻¹ *
        Real.log (akhmedievGrowth φ ^ 2 / (2 * ε * ‖abGapBeta φ 1 vPos vNeg‖)))) := by
  simp_rw [fun T ↦ fputRecurrenceTime_abAlphaLead hφ₀ hφ₁ X T hε hβv]
  simpa only [id_eq, zero_add] using (tendsto_id (x := 𝓝 (0 : ℝ))).add_const _

/-! ### 5. Figure 1 numerical experiment witness -/

private lemma figureOne_growth_and_delta_bounds :
    3 < akhmedievGrowth (abModalAngle 6 1) ^ 2 ∧
      80 / 10000 < abInitDelta (abModalAngle 6 1) (27 / 10) ∧
      abInitDelta (abModalAngle 6 1) (27 / 10) < 82 / 10000 := by
  have hL₁ : Real.pi < 6 := by linarith [Real.pi_lt_d4]
  have hσ_pos := akhmedievGrowth_pos (abModalAngle_one_pos hL₁) (abModalAngle_one_lt_pi_div_two hL₁)
  have hk : periodicWavenumber 6 1 = Real.pi / 3 := by rw [periodicWavenumber_one]; ring
  have hσ2 : akhmedievGrowth (abModalAngle 6 1) ^ 2 =
      (Real.pi / 3) ^ 2 * (4 - (Real.pi / 3) ^ 2) := by
    rw [akhmedievGrowth_abModalAngle_one hL₁.le, miGrowthRate_sq
      (by rw [hk, abs_of_pos (by positivity)]; linarith [Real.pi_lt_d4]), hk]
  have hu_lo : (109654 / 100000 : ℝ) < (Real.pi / 3) ^ 2 := by nlinarith [Real.pi_gt_d4]
  have hu_hi : (Real.pi / 3) ^ 2 < 109663 / 100000 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hσ2_lo : 31837 / 10000 < akhmedievGrowth (abModalAngle 6 1) ^ 2 := by rw [hσ2]; nlinarith
  have hσ2_hi : akhmedievGrowth (abModalAngle 6 1) ^ 2 < 31841 / 10000 := by rw [hσ2]; nlinarith
  let x := akhmedievGrowth (abModalAngle 6 1) * (27 / 10)
  have hx_pos : 0 < x := by positivity
  have hx_lo : 4817 / 1000 < x := by
    nlinarith [show (4817 / 1000 : ℝ) ^ 2 < x ^ 2 by dsimp only [x]; rw [mul_pow]; linarith]
  have hx_hi : x < 4818 / 1000 := by
    nlinarith [show x ^ 2 < (4818 / 1000 : ℝ) ^ 2 by dsimp only [x]; rw [mul_pow]; linarith]
  let y := 5 - x
  have hy_lo : (182 / 1000 : ℝ) < y := by dsimp only [y]; linarith
  have hy_hi : y < 183 / 1000 := by dsimp only [y]; linarith
  have hexp_y_lo : (11985 / 10000 : ℝ) < Real.exp y := by
    have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ y) 3
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, div_one,
      Nat.cast_ofNat] at hs
    nlinarith
  have hexp_y_hi : Real.exp y < 12012 / 10000 := by
    have hb := Real.exp_bound' (by linarith : 0 ≤ y) (by linarith : y ≤ 1) (by norm_num : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, div_one,
      show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] at hb
    have hy3 : y ^ 3 < (183 / 1000 : ℝ) ^ 3 := by nlinarith
    norm_num at hb; nlinarith
  have he5_lo : (1484131 / 10000 : ℝ) < Real.exp 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : 5 ≠ 0),
      show (1484131 / 10000 : ℝ) < (2.7182818283 : ℝ) ^ 5 by norm_num]
  have he5_hi : Real.exp 5 < 1484132 / 10000 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide : 5 ≠ 0),
      show (2.7182818286 : ℝ) ^ 5 < (1484132 / 10000 : ℝ) by norm_num]
  have hδ_eq : abInitDelta (abModalAngle 6 1) (27 / 10) = Real.exp y / Real.exp 5 := by
    rw [abInitDelta_def, neg_mul, show -x = y - 5 by dsimp only [y]; ring, Real.exp_sub]
  exact ⟨by linarith, by rw [hδ_eq, lt_div_iff₀ (Real.exp_pos 5)]; linarith,
    by rw [hδ_eq, div_lt_iff₀ (Real.exp_pos 5)]; linarith⟩

private lemma figureOne_gap_bounds :
    let φ := abModalAngle 6 1
    let v₁ : ℂ := 1 / 10 - (1 / 2) * Complex.I
    let vm1 : ℂ := -(1 / 10) + (1 / 10) * Complex.I
    abGapAlpha φ 1 v₁ vm1 ≠ 0 ∧ abGapBeta φ 1 v₁ vm1 ≠ 0 ∧
      ‖abGapAlpha φ 1 v₁ vm1‖ ≤ 4 / 5 ∧ ‖abGapBeta φ 1 v₁ vm1‖ ≤ 4 / 5 ∧
      2 / 5 < ‖abGapBeta φ 1 v₁ vm1‖ := by
  intro φ v₁ vm1
  have hL₁ : Real.pi < 6 := by linarith [Real.pi_lt_d4]
  have hφ₀ := abModalAngle_one_pos hL₁; have hφ₁ := abModalAngle_one_lt_pi_div_two hL₁
  have hcos : Real.cos φ = Real.pi / 6 := cos_abModalAngle_one hL₁.le
  have hcos_nn : 0 ≤ Real.cos φ := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).le
  have hcos_hi : Real.cos φ < 524 / 1000 := by rw [hcos]; linarith [Real.pi_lt_d4]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)
  have hsin_lo : 17 / 20 < Real.sin φ := by nlinarith [Real.sin_sq_add_cos_sq φ]
  have hexp_pos : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hexp_neg : Complex.exp (-Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hv1 : ‖v₁‖ ≤ 3 / 5 := (norm_sub_le (1 / 10 : ℂ) ((1 / 2 : ℂ) * Complex.I)).trans (by
    rw [norm_mul, Complex.norm_I, mul_one, show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Complex.norm_real]
    norm_num)
  have hvm1 : ‖vm1‖ ≤ 1 / 5 := (norm_add_le (-(1 / 10 : ℂ)) ((1 / 10 : ℂ) * Complex.I)).trans (by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one,
      show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]; norm_num)
  have hα_ne : abGapAlpha φ 1 v₁ vm1 ≠ 0 := fun h ↦ by
    have him : (abGapAlpha φ 1 v₁ vm1).im = (2 / 5) * Real.cos φ := by
      rw [abGapAlpha_one_eps, hexp_pos, hexp_neg]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, v₁, vm1]; ring
    rw [h, Complex.zero_im, hcos] at him; linarith [Real.pi_pos]
  have hβ_gt : 2 / 5 < ‖abGapBeta φ 1 v₁ vm1‖ := by
    have hre : (abGapBeta φ 1 v₁ vm1).re = -(1 / 5) * Real.cos φ + (3 / 5) * Real.sin φ := by
      rw [abGapBeta_one_eps, hexp_pos, hexp_neg]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, v₁, vm1]; ring
    exact (by linarith : 2 / 5 < (abGapBeta φ 1 v₁ vm1).re).trans_le
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact ⟨hα_ne, norm_ne_zero_iff.mp (by linarith), (norm_abGapAlpha_one_le _ _ _).trans
    (by linarith), (norm_abGapBeta_one_le _ _ _).trans (by linarith), hβ_gt⟩

/-- Figure 1 (`\label{a1}`, lines 784–792) witness at $L=6$, $T=2.7$, $\varepsilon=10^{-4}$. -/
theorem figureOne_L6_witness (X : ℝ) :
    let φ := abModalAngle 6 1
    let v₁ : ℂ := 1 / 10 - (1 / 2) * Complex.I
    let vm1 : ℂ := -(1 / 10) + (1 / 10) * Complex.I
    (Real.pi < 6 ∧ 6 < 2 * Real.pi) ∧ (0 < φ ∧ φ < Real.pi / 3) ∧
      (abGapAlpha φ 1 v₁ vm1 ≠ 0 ∧ abGapBeta φ 1 v₁ vm1 ≠ 0) ∧
      |abInitDelta φ (27 / 10) - 81 / 10000| < 1 / 10000 ∧
      fputRecurrenceTime φ (abAlphaLead φ X (27 / 10)) (abGapBeta φ (1 / 10000) v₁ vm1) <
        fputRecurrenceTime φ (abGapAlpha φ (1 / 10000) v₁ vm1)
          (abGapBeta φ (1 / 10000) v₁ vm1) := by
  intro φ v₁ vm1
  have hL₁ : Real.pi < 6 := by linarith [Real.pi_lt_d4]
  have hL₂ : 6 < 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have hφ₀ := abModalAngle_one_pos hL₁; have hφ₃ := abModalAngle_one_lt_pi_div_three hL₁ hL₂
  obtain ⟨hσ2, hδ_lo, hδ_hi⟩ := figureOne_growth_and_delta_bounds
  obtain ⟨hαv, hβv, hα_le, _, _⟩ := figureOne_gap_bounds
  have hsin2 : 3 / 4 < Real.sin (2 * φ) ^ 2 := by rw [akhmedievGrowth_def] at hσ2; linarith
  have hscale : (1 / 10000 : ℝ) * ‖abGapAlpha φ 1 v₁ vm1‖ <
      2 * abInitDelta φ (27 / 10) * Real.sin (2 * φ) ^ 2 := by nlinarith
  exact ⟨⟨hL₁, hL₂⟩, ⟨hφ₀, hφ₃⟩, ⟨hαv, hβv⟩, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
    fputRecurrenceTime_abAlphaLead_lt_background hφ₀ (hφ₃.trans (by linarith [Real.pi_pos]))
      X (27 / 10) (by norm_num) hαv hβv hscale⟩

/-- Exact perturbed-parameter Figure 1 comparison (`abPerturbedAlpha` and `abPerturbedBeta`). -/
theorem figureOne_L6_perturbed_witness (X : ℝ) :
    let φ := abModalAngle 6 1
    let v₁ : ℂ := 1 / 10 - (1 / 2) * Complex.I
    let vm1 : ℂ := -(1 / 10) + (1 / 10) * Complex.I
    fputRecurrenceTime φ (abPerturbedAlpha φ X (27 / 10) (1 / 10000) v₁ vm1)
        (abPerturbedBeta φ X (27 / 10) (1 / 10000) v₁ vm1) <
      fputRecurrenceTime φ (abGapAlpha φ (1 / 10000) v₁ vm1)
        (abGapBeta φ (1 / 10000) v₁ vm1) := by
  intro φ v₁ vm1
  have hL₁ : Real.pi < 6 := by linarith [Real.pi_lt_d4]
  have hφ₀ := abModalAngle_one_pos hL₁; have hφ₁ := abModalAngle_one_lt_pi_div_two hL₁
  obtain ⟨hσ2, hδ_lo, hδ_hi⟩ := figureOne_growth_and_delta_bounds
  obtain ⟨hαv, hβv, hα_le, hβ_le, hβ_ge⟩ := figureOne_gap_bounds
  have hsin2 : 3 / 4 < Real.sin (2 * φ) ^ 2 := by rw [akhmedievGrowth_def] at hσ2; linarith
  have hδ3 : abInitDelta φ (27 / 10) ^ 3 < (82 / 10000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hδ_hi (abInitDelta_pos _ _).le (by decide)
  have hα_err := norm_abPerturbedAlpha_sub_lead_le_of_delta_le (T := 27 / 10) hφ₀ hφ₁
    (by linarith) X (1 / 10000) v₁ vm1
  have hβ_err := norm_abPerturbedBeta_sub_le_of_delta_le (T := 27 / 10) hφ₀ hφ₁
    (by linarith) X (1 / 10000) v₁ vm1
  have hα_lo : 1 / 100 < ‖abPerturbedAlpha φ X (27 / 10) (1 / 10000) v₁ vm1‖ := by
    have hlead : 12 / 1000 < ‖abAlphaLead φ X (27 / 10)‖ := by rw [norm_abAlphaLead]; nlinarith
    have htri := norm_sub_norm_le (abAlphaLead φ X (27 / 10))
      (abPerturbedAlpha φ X (27 / 10) (1 / 10000) v₁ vm1)
    rw [norm_sub_rev] at htri; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)] at hα_err
    nlinarith [show 48 * (82 / 10000 : ℝ) ^ 3 + (1 / 10000) * (4 / 5) < 1 / 1000 by norm_num]
  have hβ_lo : 13 / 1000000 < ‖abPerturbedBeta φ X (27 / 10) (1 / 10000) v₁ vm1‖ := by
    have htri := norm_sub_norm_le (abGapBeta φ (1 / 10000) v₁ vm1)
      (abPerturbedBeta φ X (27 / 10) (1 / 10000) v₁ vm1)
    rw [norm_sub_rev, norm_abGapBeta_eps_eq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)] at htri
    nlinarith [show 48 * (82 / 10000 : ℝ) ^ 3 < (27 / 1000000 : ℝ) by norm_num]
  have hbg_pos : 0 < ‖abGapAlpha φ (1 / 10000) v₁ vm1 * abGapBeta φ (1 / 10000) v₁ vm1‖ := by
    rw [norm_mul, norm_abGapAlpha_eps_eq, norm_abGapBeta_eps_eq,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)]
    exact mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hαv))
      (mul_pos (by norm_num) (norm_pos_iff.mpr hβv))
  have hbg_hi : ‖abGapAlpha φ (1 / 10000) v₁ vm1 * abGapBeta φ (1 / 10000) v₁ vm1‖ ≤
      1 / 100000000 := by
    rw [norm_mul, norm_abGapAlpha_eps_eq, norm_abGapBeta_eps_eq,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)]
    nlinarith [norm_nonneg (abGapAlpha φ 1 v₁ vm1), norm_nonneg (abGapBeta φ 1 v₁ vm1)]
  have hpert_lo : 13 / 100000000 < ‖abPerturbedAlpha φ X (27 / 10) (1 / 10000) v₁ vm1 *
      abPerturbedBeta φ X (27 / 10) (1 / 10000) v₁ vm1‖ := by rw [norm_mul]; nlinarith
  exact fputRecurrenceTime_lt_of_norm_lt hφ₀ hφ₁ hbg_pos (by linarith)

end Papers.arxiv_2011_11402

end
