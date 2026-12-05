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

public import Papers.arxiv_2011_11402.ClosedFormSymmetries
public import Papers.arxiv_2011_11402.ModulationSpectrum

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential-Growth Asymptotics and Blow-Up of Periodic Symmetries (`arXiv:2011.11402`, §3.2)

Exact $\Theta(e^{\sigma |t|})$ bidirectional asymptotics, amplitude norm identities, uniform
space-time $O(e^{\sigma |t|})$ upper bounds, unshifted symmetry blow-up corollaries, and
single-mode saturation-regime ($\pi < L < 2\pi$) periodicity and blow-up theorems for the
closed-form periodic Akhmediev breather symmetries in §3.2 (lines 543–657) of P. G. Grinevich
and P. M. Santini, *"The linear and nonlinear instability of the Akhmediev breather"*
(`arXiv:2011.11402`). All results are proved under the standard Lean axioms.

## Main declarations

- **Leading asymptotic coefficients (`lines 566, 598, 652`)**: `abOddSym1AsymptCoeff`,
  `norm_abOddSym1AsymptCoeff`, `norm_abOddSym1AsymptCoeff_neg`, `abEvenSym2AsymptCoeff`,
  `norm_abEvenSym2AsymptCoeff`, `norm_abEvenSym2AsymptCoeff_neg`.
- **Rescaled limits & blow-up**: `tendsto_exp_neg_mul_abOddSym1_atTop`,
  `tendsto_exp_mul_abOddSym1_atBot`, `tendsto_exp_neg_mul_norm_abOddSym1_atTop`,
  `tendsto_exp_mul_norm_abOddSym1_atBot`, `tendsto_norm_abOddSym1_atTop`,
  `tendsto_norm_abOddSym1_atBot`, `tendsto_norm_nlsPhaseGauge_abOddSym1_atTop`,
  `tendsto_norm_nlsPhaseGauge_abOddSym1_atBot`, and the matching `abEvenSym2` theorems.
- **Global $O(e^{\sigma |t|})$ bounds & unshifted corollaries**:
  `exists_norm_abOddSym1_le_exp_abs`, `exists_norm_abEvenSym2_le_exp_abs`,
  `exists_norm_abSym1Closed_sub_abOddSym1_le`, `exists_norm_abSym1Closed_le_exp_abs`,
  `tendsto_norm_abSym1Closed_atTop`, `tendsto_norm_abSym1Closed_atBot`,
  `exists_norm_abSym2Closed_le_exp_abs`, `tendsto_norm_abSym2Closed_atTop`,
  `tendsto_norm_abSym2Closed_atBot`.
- **Saturation-regime ($\pi < L < 2\pi$) specializations**:
  `periodic_and_isNLSSolution_abEvenProfile_modal`, `periodic_and_blowup_abOddSym1_modal`,
  `periodic_and_blowup_abEvenSym2_modal` (all inside `namespace Papers.arxiv_2011_11402`).

## Source correspondence & errata

- `akhm_instability_last_03Dec.tex`, lines 543–657 (`\eqref{Sym1}`–`\eqref{Sym2bis}`, lines 566,
  598, 652). No source discrepancies in this scope.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_11402

open Filter Set PDE PaperLib.PDE TauCeti
open scoped Topology

/-! ### 1. Exact leading asymptotic coefficients and amplitude norm identities -/

private lemma akhmedievGrowth_sq_eq {φ : ℝ} :
    akhmedievGrowth φ ^ 2 = akhmedievWavenumber φ ^ 2 * (4 - akhmedievWavenumber φ ^ 2) := by
  rw [akhmedievGrowth_eq_four_sin_cos, akhmedievWavenumber_def]
  linear_combination 16 * Real.cos φ ^ 2 * Real.sin_sq_add_cos_sq φ

private lemma sin_lt_one_of_pos_of_lt_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Real.sin φ < 1 := by
  have hc : 0 < Real.cos φ ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩)
  nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_le_one φ]

/-- Leading forward-time asymptotic coefficient of `abOddSym1`:
$2 k(\phi)^2 (k(\phi)^2 - 3) + 2 i \sigma(\phi) (k(\phi)^2 - 1)$. -/
def abOddSym1AsymptCoeff (φ : ℝ) : ℂ :=
  ((2 * akhmedievWavenumber φ ^ 2 * (akhmedievWavenumber φ ^ 2 - 3) : ℝ) : ℂ) +
    Complex.I * ((2 * akhmedievGrowth φ * (akhmedievWavenumber φ ^ 2 - 1) : ℝ) : ℂ)
lemma abOddSym1AsymptCoeff_def (φ : ℝ) :
    abOddSym1AsymptCoeff φ =
      ((2 * akhmedievWavenumber φ ^ 2 * (akhmedievWavenumber φ ^ 2 - 3) : ℝ) : ℂ) +
        Complex.I * ((2 * akhmedievGrowth φ * (akhmedievWavenumber φ ^ 2 - 1) : ℝ) : ℂ) := by rfl
@[simp, grind =] lemma abOddSym1AsymptCoeff_zero : abOddSym1AsymptCoeff 0 = 8 := by
  rw [abOddSym1AsymptCoeff_def, akhmedievWavenumber_zero, akhmedievGrowth_zero]; norm_num
@[simp, grind =] lemma abOddSym1AsymptCoeff_pi_div_two :
    abOddSym1AsymptCoeff (Real.pi / 2) = 0 := by
  rw [abOddSym1AsymptCoeff_def, akhmedievWavenumber_pi_div_two, akhmedievGrowth_pi_div_two]
  norm_num

/-- Exact norm identity $\|c_1(\phi)\| = 4 k(\phi)$ for the forward-time leading asymptotic
coefficient of `abOddSym1` on $0 < \phi < \pi / 2$. -/
theorem norm_abOddSym1AsymptCoeff {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ‖abOddSym1AsymptCoeff φ‖ = 4 * akhmedievWavenumber φ := by
  have hk_pos : 0 < akhmedievWavenumber φ := akhmedievWavenumber_pos hφ₀ hφ₁
  rw [abOddSym1AsymptCoeff_def, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero,
    zero_add, add_zero]
  have hsq : (2 * akhmedievWavenumber φ ^ 2 * (akhmedievWavenumber φ ^ 2 - 3)) *
        (2 * akhmedievWavenumber φ ^ 2 * (akhmedievWavenumber φ ^ 2 - 3)) +
      (2 * akhmedievGrowth φ * (akhmedievWavenumber φ ^ 2 - 1)) *
        (2 * akhmedievGrowth φ * (akhmedievWavenumber φ ^ 2 - 1)) =
      (4 * akhmedievWavenumber φ) ^ 2 := by
    linear_combination 4 * (akhmedievWavenumber φ ^ 2 - 1) ^ 2 * akhmedievGrowth_sq_eq
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Exact norm identity $\|-\overline{c_1(\phi)}\| = 4 k(\phi)$ for the backward-time leading
asymptotic coefficient of `abOddSym1` on $0 < \phi < \pi / 2$. -/
theorem norm_abOddSym1AsymptCoeff_neg {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ‖-starRingEnd ℂ (abOddSym1AsymptCoeff φ)‖ = 4 * akhmedievWavenumber φ := by
  rw [norm_neg, RCLike.norm_conj]; exact norm_abOddSym1AsymptCoeff hφ₀ hφ₁

/-- Leading forward-time asymptotic coefficient of `abEvenSym2`:
$4 k(\phi) (k(\phi)^2 - 3) + 4 i \sigma(\phi) (k(\phi)^2 - 1) / k(\phi)$. -/
def abEvenSym2AsymptCoeff (φ : ℝ) : ℂ :=
  ((4 * akhmedievWavenumber φ * (akhmedievWavenumber φ ^ 2 - 3) : ℝ) : ℂ) +
    Complex.I * ((4 * akhmedievGrowth φ * (akhmedievWavenumber φ ^ 2 - 1) /
      akhmedievWavenumber φ : ℝ) : ℂ)
lemma abEvenSym2AsymptCoeff_def (φ : ℝ) :
    abEvenSym2AsymptCoeff φ =
      ((4 * akhmedievWavenumber φ * (akhmedievWavenumber φ ^ 2 - 3) : ℝ) : ℂ) +
        Complex.I * ((4 * akhmedievGrowth φ * (akhmedievWavenumber φ ^ 2 - 1) /
          akhmedievWavenumber φ : ℝ) : ℂ) := by rfl
@[simp, grind =] lemma abEvenSym2AsymptCoeff_zero : abEvenSym2AsymptCoeff 0 = 8 := by
  rw [abEvenSym2AsymptCoeff_def, akhmedievWavenumber_zero, akhmedievGrowth_zero]; norm_num
@[simp, grind =] lemma abEvenSym2AsymptCoeff_pi_div_two :
    abEvenSym2AsymptCoeff (Real.pi / 2) = 0 := by
  rw [abEvenSym2AsymptCoeff_def, akhmedievWavenumber_pi_div_two, akhmedievGrowth_pi_div_two]
  norm_num

/-- Exact norm identity $\|c_2(\phi)\| = 8$ for the forward-time leading asymptotic coefficient
of `abEvenSym2` on $0 < \phi < \pi / 2$. -/
theorem norm_abEvenSym2AsymptCoeff {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ‖abEvenSym2AsymptCoeff φ‖ = 8 := by
  have hk_pos : 0 < akhmedievWavenumber φ := akhmedievWavenumber_pos hφ₀ hφ₁
  have hscale : abEvenSym2AsymptCoeff φ =
      ((2 / akhmedievWavenumber φ : ℝ) : ℂ) * abOddSym1AsymptCoeff φ := by
    have hk_c : (akhmedievWavenumber φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
    rw [abEvenSym2AsymptCoeff_def, abOddSym1AsymptCoeff_def]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]; field_simp [hk_c]; ring
  rw [hscale, norm_mul, norm_abOddSym1AsymptCoeff hφ₀ hφ₁, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  field_simp [hk_pos.ne']; ring

/-- Exact norm identity $\|\overline{c_2(\phi)}\| = 8$ for the backward-time leading asymptotic
coefficient of `abEvenSym2` on $0 < \phi < \pi / 2$. -/
theorem norm_abEvenSym2AsymptCoeff_neg {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ‖starRingEnd ℂ (abEvenSym2AsymptCoeff φ)‖ = 8 := by
  rw [RCLike.norm_conj]; exact norm_abEvenSym2AsymptCoeff hφ₀ hφ₁

/-! ### 2. Exact $e^{-\sigma |t|}$-rescaled limits and bidirectional blow-up -/

section AsymptoticHelpers

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
private lemma tendsto_t_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t)) atTop (𝓝 0) :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ _ ↦ by dsimp only; rw [Real.rpow_one, neg_mul])
private lemma exp_neg_three_mul_hyp (ε σ m t : ℝ) :
    Real.exp (-3 * σ * t) * ((Real.exp (m * σ * t) + ε * Real.exp (-(m * σ * t))) / 2) =
      (Real.exp (-((3 - m) * σ) * t) + ε * Real.exp (-((3 + m) * σ) * t)) / 2 := by
  have h1 : Real.exp (-3 * σ * t) * Real.exp (m * σ * t) = Real.exp (-((3 - m) * σ) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-3 * σ * t) * Real.exp (-(m * σ * t)) = Real.exp (-((3 + m) * σ) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (h1 + ε * h2) / 2
private lemma tendsto_exp_neg_three_hyp_atTop (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) {m : ℝ} (hm : 0 ≤ m)
    (hm3 : m ≤ 3) :
    Tendsto (fun t : ℝ ↦ (((Real.exp (-3 * σ * t) *
        ((Real.exp (m * σ * t) + ε * Real.exp (-(m * σ * t))) / 2) : ℝ)) : ℂ))
      atTop (𝓝 (if m = 3 then (1 / 2 : ℂ) else 0)) := by
  suffices hreal : Tendsto (fun t : ℝ ↦ Real.exp (-3 * σ * t) *
      ((Real.exp (m * σ * t) + ε * Real.exp (-(m * σ * t))) / 2))
      atTop (𝓝 (if m = 3 then (1 / 2 : ℝ) else 0)) by
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).trans_eq ?_
    by_cases h3 : m = 3 <;> simp [h3]
  have hp := (tendsto_exp_neg_mul_atTop
    (show 0 < (3 + m) * σ from mul_pos (by linarith) hσ)).const_mul ε
  simp only [exp_neg_three_mul_hyp]
  by_cases h3 : m = 3
  · subst h3; simp only [↓reduceIte, sub_self, zero_mul, neg_zero, Real.exp_zero]
    rw [show (1 / 2 : ℝ) = (1 + ε * 0) / 2 by ring]; exact (tendsto_const_nhds.add hp).div_const 2
  · simp only [h3, ↓reduceIte]; rw [show (0 : ℝ) = (0 + ε * 0) / 2 by ring]
    have hm_lt : m < 3 := lt_of_le_of_ne hm3 h3
    exact ((tendsto_exp_neg_mul_atTop (show 0 < (3 - m) * σ from mul_pos (by linarith) hσ)).add
      hp).div_const 2
private lemma tendsto_t_exp_neg_three_hyp_atTop (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) {m : ℝ} (hm : 0 ≤ m)
    (hm2 : m ≤ 2) :
    Tendsto (fun t : ℝ ↦ (((t * (Real.exp (-3 * σ * t) *
        ((Real.exp (m * σ * t) + ε * Real.exp (-(m * σ * t))) / 2)) : ℝ)) : ℂ)) atTop (𝓝 0) := by
  suffices hreal : Tendsto (fun t : ℝ ↦ t * (Real.exp (-3 * σ * t) *
      ((Real.exp (m * σ * t) + ε * Real.exp (-(m * σ * t))) / 2))) atTop (𝓝 0) by
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).trans_eq (by simp)
  have hfun : (fun t : ℝ ↦ t * (Real.exp (-3 * σ * t) *
      ((Real.exp (m * σ * t) + ε * Real.exp (-(m * σ * t))) / 2))) =
      fun t ↦ (t * Real.exp (-((3 - m) * σ) * t) + ε * (t * Real.exp (-((3 + m) * σ) * t))) / 2 :=
    funext fun t ↦ by rw [exp_neg_three_mul_hyp]; ring
  rw [hfun, show (0 : ℝ) = (0 + ε * 0) / 2 by ring]
  exact ((tendsto_t_mul_exp_neg_mul_atTop (mul_pos (by linarith) hσ)).add
    ((tendsto_t_mul_exp_neg_mul_atTop (mul_pos (by linarith) hσ)).const_mul ε)).div_const 2
private lemma exp_neg_three_basic_limits {σ : ℝ} (hσ : 0 < σ) :
    let e3 (t : ℝ) := Real.exp (-3 * σ * t)
    Tendsto (fun t : ℝ ↦ (e3 t : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((e3 t * Real.cosh (σ * t) : ℝ) : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((e3 t * Real.sinh (σ * t) : ℝ) : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((e3 t * Real.cosh (2 * σ * t) : ℝ) : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((e3 t * Real.sinh (2 * σ * t) : ℝ) : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((e3 t * Real.cosh (3 * σ * t) : ℝ) : ℂ)) atTop (𝓝 (1 / 2 : ℂ)) ∧
    Tendsto (fun t : ℝ ↦ ((e3 t * Real.sinh (3 * σ * t) : ℝ) : ℂ)) atTop (𝓝 (1 / 2 : ℂ)) ∧
    Tendsto (fun t : ℝ ↦ ((t * e3 t : ℝ) : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((t * (e3 t * Real.cosh (σ * t)) : ℝ) : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((t * (e3 t * Real.sinh (σ * t)) : ℝ) : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((t * (e3 t * Real.cosh (2 * σ * t)) : ℝ) : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((t * (e3 t * Real.sinh (2 * σ * t)) : ℝ) : ℂ)) atTop (𝓝 0) :=
  ⟨by simpa [Real.cosh_eq, zero_mul] using
      tendsto_exp_neg_three_hyp_atTop 1 hσ le_rfl (by norm_num),
   by simpa [Real.cosh_eq] using tendsto_exp_neg_three_hyp_atTop 1 hσ zero_le_one (by norm_num),
   by simpa [Real.sinh_eq, ← sub_eq_add_neg] using
      tendsto_exp_neg_three_hyp_atTop (-1) hσ zero_le_one (by norm_num),
   by simpa [Real.cosh_eq, show (2 : ℝ) ≠ 3 by norm_num] using
      tendsto_exp_neg_three_hyp_atTop 1 hσ zero_le_two (by norm_num),
   by simpa [Real.sinh_eq, ← sub_eq_add_neg, show (2 : ℝ) ≠ 3 by norm_num] using
      tendsto_exp_neg_three_hyp_atTop (-1) hσ zero_le_two (by norm_num),
   by simpa [Real.cosh_eq] using tendsto_exp_neg_three_hyp_atTop 1 hσ (by norm_num) le_rfl,
   by simpa [Real.sinh_eq, ← sub_eq_add_neg] using
      tendsto_exp_neg_three_hyp_atTop (-1) hσ (by norm_num) le_rfl,
   by simpa [Real.cosh_eq, zero_mul] using
      tendsto_t_exp_neg_three_hyp_atTop 1 hσ le_rfl zero_le_two,
   by simpa [Real.cosh_eq] using tendsto_t_exp_neg_three_hyp_atTop 1 hσ zero_le_one (by norm_num),
   by simpa [Real.sinh_eq, ← sub_eq_add_neg] using
      tendsto_t_exp_neg_three_hyp_atTop (-1) hσ zero_le_one (by norm_num),
   by simpa [Real.cosh_eq] using tendsto_t_exp_neg_three_hyp_atTop 1 hσ zero_le_two le_rfl,
   by simpa [Real.sinh_eq, ← sub_eq_add_neg] using
      tendsto_t_exp_neg_three_hyp_atTop (-1) hσ zero_le_two le_rfl⟩
private lemma exp_neg_three_eq (σ t : ℝ) :
    (Real.exp (-3 * σ * t) : ℂ) = (Real.exp (-σ * t) : ℂ) * (Real.exp (-σ * t) : ℂ) ^ 2 := by
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2; ring
private lemma tendsto_exp_neg_mul_akhmedievDenom_atTop {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ ((Real.exp (-akhmedievGrowth φ * t) * akhmedievDenom φ 0 0 t x : ℝ) : ℂ))
      atTop (𝓝 (1 / 2 : ℂ)) := by
  let σ := akhmedievGrowth φ; have hσ : 0 < σ := akhmedievGrowth_pos hφ₀ hφ₁
  have hch : Tendsto (fun t : ℝ ↦ ((Real.exp (-σ * t) * Real.cosh (σ * t) : ℝ) : ℂ))
      atTop (𝓝 (1 / 2 : ℂ)) := by
    simpa [Real.cosh_eq, one_mul, show (3 : ℝ) * (σ / 3) = σ by ring,
      show -3 * (σ / 3) = -σ by ring] using
      tendsto_exp_neg_three_hyp_atTop 1 (σ := σ / 3) (by positivity) (m := 3) (by norm_num) le_rfl
  have hexp : Tendsto (fun t : ℝ ↦ (Real.exp (-σ * t) : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_exp_neg_mul_atTop hσ)).trans_eq (by simp)
  have hfun : (fun t : ℝ ↦ ((Real.exp (-σ * t) * akhmedievDenom φ 0 0 t x : ℝ) : ℂ)) =
      fun t ↦ ((Real.exp (-σ * t) * Real.cosh (σ * t) : ℝ) : ℂ) -
        ((Real.sin φ * Real.cos (akhmedievWavenumber φ * x) : ℝ) : ℂ) *
          (Real.exp (-σ * t) : ℂ) := by
    ext t; rw [akhmedievDenom_def, sub_zero, sub_zero]; push_cast; ring
  rw [hfun, show (1 / 2 : ℂ) = 1 / 2 -
    ((Real.sin φ * Real.cos (akhmedievWavenumber φ * x) : ℝ) : ℂ) * 0 by ring]
  exact hch.sub (hexp.const_mul _)
private lemma tendsto_exp_neg_three_mul_abOddSym1Numer_atTop {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.exp (-3 * akhmedievGrowth φ * t) : ℂ) * abOddSym1Numer φ t x)
      atTop (𝓝 (4 * abOddSym1AsymptCoeff φ * (Real.sin (akhmedievWavenumber φ * x) : ℂ))) := by
  let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
  obtain ⟨hc0, hc1, hs1, hc2, hs2, hc3, hs3, _, htc1, hts1, _, _⟩ :=
    exp_neg_three_basic_limits (akhmedievGrowth_pos hφ₀ hφ₁)
  let A1 : ℂ := 48 * σ * k ^ 4 - 8 * σ * k ^ 6; let C2 : ℂ := 32 * σ * k - 8 * σ * k ^ 3
  let A2 : ℂ := 192 * Complex.I * k ^ 4 + 8 * Complex.I * k ^ 8 - 80 * Complex.I * k ^ 6
  let B1 : ℂ := -16 * Complex.I * σ + 16 * Complex.I * σ * k ^ 2
  let B2 : ℂ := -64 * Complex.I * σ + 40 * Complex.I * σ * k ^ 2 - Complex.I * k ^ 4 * σ
  let B3 : ℂ := 16 * k ^ 4 - 48 * k ^ 2; let B4 : ℂ := -64 * k ^ 2 - k ^ 6 + 24 * k ^ 4
  let C1 : ℂ := -48 * Complex.I * k ^ 3 + 64 * Complex.I * k + 8 * Complex.I * k ^ 5
  let C3 : ℂ := 8 * Complex.I * k ^ 5 - 48 * Complex.I * k ^ 3 + 64 * Complex.I * k
  let D1 : ℂ := 8 * Complex.I * σ * k ^ 2 - Complex.I * σ * k ^ 4 - 16 * Complex.I * σ
  let D2 : ℂ := 8 * k ^ 4 - 16 * k ^ 2 - k ^ 6
  have hrew : (fun t : ℝ ↦ (Real.exp (-3 * σ * t) : ℂ) * abOddSym1Numer φ t x) = fun t ↦
      ((A1 * ((t * (Real.exp (-3 * σ * t) * Real.cosh (σ * t)) : ℝ) : ℂ) +
        A2 * ((t * (Real.exp (-3 * σ * t) * Real.sinh (σ * t)) : ℝ) : ℂ) +
        B1 * ((Real.exp (-3 * σ * t) * Real.cosh (3 * σ * t) : ℝ) : ℂ) +
        B2 * ((Real.exp (-3 * σ * t) * Real.cosh (σ * t) : ℝ) : ℂ) +
        B3 * ((Real.exp (-3 * σ * t) * Real.sinh (3 * σ * t) : ℝ) : ℂ) +
        B4 * ((Real.exp (-3 * σ * t) * Real.sinh (σ * t) : ℝ) : ℂ)) * (Real.sin (k * x) : ℂ)) +
      ((C1 * ((Real.exp (-3 * σ * t) * Real.cosh (2 * σ * t) : ℝ) : ℂ) +
        C2 * ((Real.exp (-3 * σ * t) * Real.sinh (2 * σ * t) : ℝ) : ℂ) +
        C3 * (Real.exp (-3 * σ * t) : ℂ)) * (Real.sin (2 * k * x) : ℂ)) +
      ((D1 * ((Real.exp (-3 * σ * t) * Real.cosh (σ * t) : ℝ) : ℂ) +
        D2 * ((Real.exp (-3 * σ * t) * Real.sinh (σ * t) : ℝ) : ℂ)) *
        (Real.sin (3 * k * x) : ℂ)) := by
    ext t; rw [abOddSym1Numer_def]; dsimp only [k, σ, A1, A2, B1, B2, B3, B4, C1, C2, C3, D1, D2]
    push_cast; ring
  rw [hrew]
  refine (((((((((htc1.const_mul A1).add (hts1.const_mul A2)).add (hc3.const_mul B1)).add
    (hc1.const_mul B2)).add (hs3.const_mul B3)).add (hs1.const_mul B4)).mul_const
    (Real.sin (k * x) : ℂ)).add
    ((((hc2.const_mul C1).add (hs2.const_mul C2)).add (hc0.const_mul C3)).mul_const
      (Real.sin (2 * k * x) : ℂ))).add
    (((hc1.const_mul D1).add (hs1.const_mul D2)).mul_const
      (Real.sin (3 * k * x) : ℂ))).trans_eq ?_
  congr 1; rw [abOddSym1AsymptCoeff_def]
  simp only [B1, B3, k, σ, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_one]; ring
private lemma tendsto_exp_neg_three_mul_abEvenSym2Numer_atTop {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.exp (-3 * akhmedievGrowth φ * t) : ℂ) * abEvenSym2Numer φ t x)
      atTop (𝓝 (4 * (akhmedievWavenumber φ : ℂ) * abEvenSym2AsymptCoeff φ *
        (Real.cos (akhmedievWavenumber φ * x) : ℂ))) := by
  let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
  have hk_ne : (akhmedievWavenumber φ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (akhmedievWavenumber_pos hφ₀ hφ₁).ne'
  obtain ⟨hc0, hc1, hs1, hc2, hs2, hc3, hs3, htc0, htc1, hts1, htc2, hts2⟩ :=
    exp_neg_three_basic_limits (akhmedievGrowth_pos hφ₀ hφ₁)
  let P1 : ℂ := (256 * Complex.I * σ * k - 192 * Complex.I * k ^ 3 * σ +
    32 * Complex.I * k ^ 5 * σ) * (Real.cos (2 * k * x) : ℂ) -
    64 * k * (-Complex.I * k ^ 4 * σ + 8 * Complex.I * σ * k ^ 2 - 8 * Complex.I * σ)
  let P2 : ℂ := (2176 * Complex.I * k ^ 4 + 48 * Complex.I * k ^ 8 -
    2048 * Complex.I * k ^ 2 - 608 * Complex.I * k ^ 6) * (Real.cos (k * x) : ℂ)
  let P3 : ℂ := (416 * (σ : ℂ) * k ^ 4 - 48 * σ * k ^ 6 - 512 * σ * k ^ 2) *
    (Real.cos (k * x) : ℂ)
  let P4 : ℂ := -64 * k * (6 * k ^ 4 - 8 * k ^ 2 - k ^ 6); let Q5 : ℂ := 128 * k * σ
  let P5 : ℂ := -64 * k * (4 * Complex.I * σ * k ^ 2 - Complex.I * k ^ 4 * σ - 4 * Complex.I * σ)
  let Q1 : ℂ := (-2 * k ^ 6 - 32 * k ^ 2 + 16 * k ^ 4) * Real.cos (3 * k * x) +
    (-640 * k ^ 2 + 112 * k ^ 4 - 6 * k ^ 6) * Real.cos (k * x)
  let Q2 : ℂ := (-2 * Complex.I * σ * k ^ 4 + 16 * Complex.I * σ * k ^ 2 - 32 * Complex.I * σ) *
    Real.cos (3 * k * x) + (-6 * Complex.I * σ * k ^ 4 + 80 * Complex.I * σ * k ^ 2 -
      128 * Complex.I * σ) * Real.cos (k * x)
  let Q3 : ℂ := (64 * σ * k - 16 * σ * k ^ 3) * Real.cos (2 * k * x)
  let Q4 : ℂ := (-96 * Complex.I * k ^ 3 + 128 * Complex.I * k + 16 * Complex.I * k ^ 5) *
    Real.cos (2 * k * x) - 64 * k * (2 * Complex.I * k ^ 2 - 2 * Complex.I)
  let R1 : ℂ := (-96 * k ^ 2 + 32 * k ^ 4) * Real.cos (k * x)
  let R2 : ℂ := (32 * Complex.I * σ * k ^ 2 - 32 * Complex.I * σ) * Real.cos (k * x)
  have hrew : (fun t : ℝ ↦ (Real.exp (-3 * σ * t) : ℂ) * abEvenSym2Numer φ t x) = fun t ↦
      P1 * ((t * Real.exp (-3 * σ * t) : ℝ) : ℂ) +
      P2 * ((t * (Real.exp (-3 * σ * t) * Real.cosh (σ * t)) : ℝ) : ℂ) +
      P3 * ((t * (Real.exp (-3 * σ * t) * Real.sinh (σ * t)) : ℝ) : ℂ) +
      P4 * ((t * (Real.exp (-3 * σ * t) * Real.sinh (2 * σ * t)) : ℝ) : ℂ) +
      P5 * ((t * (Real.exp (-3 * σ * t) * Real.cosh (2 * σ * t)) : ℝ) : ℂ) +
      Q1 * ((Real.exp (-3 * σ * t) * Real.cosh (σ * t) : ℝ) : ℂ) +
      Q2 * ((Real.exp (-3 * σ * t) * Real.sinh (σ * t) : ℝ) : ℂ) +
      (Q3 + Q5) * ((Real.exp (-3 * σ * t) * Real.cosh (2 * σ * t) : ℝ) : ℂ) +
      Q4 * ((Real.exp (-3 * σ * t) * Real.sinh (2 * σ * t) : ℝ) : ℂ) +
      (Q3 + Q5) * (Real.exp (-3 * σ * t) : ℂ) + R1 * ((Real.exp (-3 * σ * t) *
        Real.cosh (3 * σ * t) : ℝ) : ℂ) + R2 * ((Real.exp (-3 * σ * t) *
        Real.sinh (3 * σ * t) : ℝ) : ℂ) := by
    ext t; rw [abEvenSym2Numer_def]
    dsimp only [k, σ, P1, P2, P3, P4, P5, Q1, Q2, Q3, Q4, Q5, R1, R2]; push_cast; ring
  rw [hrew]
  refine ((((((((((((htc0.const_mul P1).add (htc1.const_mul P2)).add (hts1.const_mul P3)).add
    (hts2.const_mul P4)).add (htc2.const_mul P5)).add (hc1.const_mul Q1)).add
    (hs1.const_mul Q2)).add (hc2.const_mul (Q3 + Q5))).add (hs2.const_mul Q4)).add
    (hc0.const_mul (Q3 + Q5))).add (hc3.const_mul R1)).add (hs3.const_mul R2)).trans_eq ?_
  congr 1; rw [abEvenSym2AsymptCoeff_def]
  simp only [R1, R2, k, σ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  field_simp [hk_ne]; ring
private lemma tendsto_exp_mul_norm_of_smul {c : ℝ} {f : ℝ → ℂ} {l : Filter ℝ} {v : ℂ}
    (h : Tendsto (fun t : ℝ ↦ Real.exp (c * t) • f t) l (𝓝 v)) :
    Tendsto (fun t : ℝ ↦ Real.exp (c * t) * ‖f t‖) l (𝓝 ‖v‖) :=
  h.norm.congr fun t ↦ by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
private lemma sin_mul_pi_div_two_mul {k : ℝ} (hk : k ≠ 0) :
    Real.sin (k * (Real.pi / (2 * k))) = 1 := by
  rw [show k * (Real.pi / (2 * k)) = Real.pi / 2 by field_simp [hk], Real.sin_pi_div_two]
private lemma tendsto_atTop_of_exp_neg_mul_pos {f : ℝ → ℝ} {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hlim : Tendsto (fun t ↦ Real.exp (-σ * t) * f t) atTop (𝓝 c)) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hσ)).const_mul_atTop (half_pos hc))
  filter_upwards [(tendsto_order.mp hlim).1 (c / 2) (half_lt_self hc)] with t ht
  dsimp only [Function.comp_def, id_eq]
  have h1 := mul_lt_mul_of_pos_left ht (Real.exp_pos (σ * t))
  have h2 : Real.exp (σ * t) * (Real.exp (-σ * t) * f t) = f t := by
    rw [← mul_assoc, ← Real.exp_add, show σ * t + -σ * t = 0 by ring, Real.exp_zero, one_mul]
  linarith
private lemma tendsto_atBot_of_exp_mul_pos {f : ℝ → ℝ} {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hlim : Tendsto (fun t ↦ Real.exp (σ * t) * f t) atBot (𝓝 c)) :
    Tendsto f atBot atTop := by
  have htop : Tendsto (fun s : ℝ ↦ f (-s)) atTop atTop :=
    tendsto_atTop_of_exp_neg_mul_pos hσ hc
      ((hlim.comp tendsto_neg_atTop_atBot).congr fun s ↦ by
        dsimp only [Function.comp_def]; congr 2; ring)
  exact (htop.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp

end AsymptoticHelpers

/-- Exact forward-time asymptotic limit as $t \to +\infty$ of
$e^{-\sigma(\phi) t} \widehat{\mathrm{Sym}}_1(\phi; t, x)$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_exp_neg_mul_abOddSym1_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-akhmedievGrowth φ * t) • abOddSym1 φ t x) atTop
      (𝓝 (abOddSym1AsymptCoeff φ * (Real.sin (akhmedievWavenumber φ * x) : ℂ))) := by
  let σ := akhmedievGrowth φ
  have hk_ne : (akhmedievWavenumber φ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (akhmedievWavenumber_pos hφ₀ hφ₁).ne'
  have hrew : (fun t : ℝ ↦ Real.exp (-σ * t) • abOddSym1 φ t x) =
      fun t ↦ (((Real.exp (-3 * σ * t) : ℂ) * abOddSym1Numer φ t x) / 16) /
        (((Real.exp (-σ * t) * akhmedievDenom φ 0 0 t x : ℝ) : ℂ) ^ 2) := by
    ext t; rw [Complex.real_smul, abOddSym1_def, abEvenSymDenom_eq_sixteen_mul_sq, exp_neg_three_eq]
    have hexp_ne : (Real.exp (-σ * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    push_cast; field_simp [hk_ne, hexp_ne]
  rw [hrew]
  refine (((tendsto_exp_neg_three_mul_abOddSym1Numer_atTop hφ₀ hφ₁ x).div_const (16 : ℂ)).div
    ((tendsto_exp_neg_mul_akhmedievDenom_atTop hφ₀ hφ₁ x).pow 2) (by norm_num)).trans_eq ?_
  congr 1; ring

/-- Exact backward-time asymptotic limit as $t \to -\infty$ of
$e^{\sigma(\phi) t} \widehat{\mathrm{Sym}}_1(\phi; t, x)$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_exp_mul_abOddSym1_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (akhmedievGrowth φ * t) • abOddSym1 φ t x) atBot
      (𝓝 (-starRingEnd ℂ (abOddSym1AsymptCoeff φ) *
        (Real.sin (akhmedievWavenumber φ * x) : ℂ))) := by
  have hrew : (fun t : ℝ ↦ Real.exp (akhmedievGrowth φ * t) • abOddSym1 φ t x) =
      fun t ↦ -starRingEnd ℂ (Real.exp (-akhmedievGrowth φ * (-t)) • abOddSym1 φ (-t) x) := by
    ext t; have h1 := abOddSym1_neg_time φ (-t) x; rw [neg_neg] at h1
    rw [h1, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_neg, neg_inj,
      show -akhmedievGrowth φ * -t = akhmedievGrowth φ * t by ring]
  rw [hrew]
  refine (((continuous_neg.comp Complex.continuous_conj).tendsto _).comp
    ((tendsto_exp_neg_mul_abOddSym1_atTop hφ₀ hφ₁ x).comp tendsto_neg_atBot_atTop)).trans_eq ?_
  congr 1; simp only [Function.comp_apply, map_mul, Complex.conj_ofReal, neg_mul]

/-- Forward-time rescaled norm limit at $x = \pi / (2 k(\phi))$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_exp_neg_mul_norm_abOddSym1_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ Real.exp (-akhmedievGrowth φ * t) *
        ‖abOddSym1 φ t (Real.pi / (2 * akhmedievWavenumber φ))‖)
      atTop (𝓝 (4 * akhmedievWavenumber φ)) :=
  (tendsto_exp_mul_norm_of_smul (tendsto_exp_neg_mul_abOddSym1_atTop hφ₀ hφ₁ _)).trans_eq (by
    rw [sin_mul_pi_div_two_mul (akhmedievWavenumber_pos hφ₀ hφ₁).ne', Complex.ofReal_one, mul_one,
      norm_abOddSym1AsymptCoeff hφ₀ hφ₁])

/-- Backward-time rescaled norm limit at $x = \pi / (2 k(\phi))$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_exp_mul_norm_abOddSym1_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ Real.exp (akhmedievGrowth φ * t) *
        ‖abOddSym1 φ t (Real.pi / (2 * akhmedievWavenumber φ))‖)
      atBot (𝓝 (4 * akhmedievWavenumber φ)) :=
  (tendsto_exp_mul_norm_of_smul (tendsto_exp_mul_abOddSym1_atBot hφ₀ hφ₁ _)).trans_eq (by
    rw [sin_mul_pi_div_two_mul (akhmedievWavenumber_pos hφ₀ hφ₁).ne', Complex.ofReal_one, mul_one,
      norm_abOddSym1AsymptCoeff_neg hφ₀ hφ₁])

/-- Forward-time blow-up of `abOddSym1` at $x = \pi / (2 k(\phi))$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_norm_abOddSym1_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖abOddSym1 φ t (Real.pi / (2 * akhmedievWavenumber φ))‖) atTop atTop :=
  tendsto_atTop_of_exp_neg_mul_pos (akhmedievGrowth_pos hφ₀ hφ₁)
    (mul_pos (by norm_num) (akhmedievWavenumber_pos hφ₀ hφ₁))
    (tendsto_exp_neg_mul_norm_abOddSym1_atTop hφ₀ hφ₁)

/-- Backward-time blow-up of `abOddSym1` at $x = \pi / (2 k(\phi))$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_norm_abOddSym1_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖abOddSym1 φ t (Real.pi / (2 * akhmedievWavenumber φ))‖) atBot atTop :=
  tendsto_atBot_of_exp_mul_pos (akhmedievGrowth_pos hφ₀ hφ₁)
    (mul_pos (by norm_num) (akhmedievWavenumber_pos hφ₀ hφ₁))
    (tendsto_exp_mul_norm_abOddSym1_atBot hφ₀ hφ₁)

/-- Forward-time blow-up of the unshifted gauge symmetry `nlsPhaseGauge 2 (abOddSym1 φ)`. -/
theorem tendsto_norm_nlsPhaseGauge_abOddSym1_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto
      (fun t : ℝ ↦ ‖nlsPhaseGauge 2 (abOddSym1 φ) t (Real.pi / (2 * akhmedievWavenumber φ))‖)
      atTop atTop := by simpa only [norm_nlsPhaseGauge] using tendsto_norm_abOddSym1_atTop hφ₀ hφ₁

/-- Backward-time blow-up of the unshifted gauge symmetry `nlsPhaseGauge 2 (abOddSym1 φ)`. -/
theorem tendsto_norm_nlsPhaseGauge_abOddSym1_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto
      (fun t : ℝ ↦ ‖nlsPhaseGauge 2 (abOddSym1 φ) t (Real.pi / (2 * akhmedievWavenumber φ))‖)
      atBot atTop := by simpa only [norm_nlsPhaseGauge] using tendsto_norm_abOddSym1_atBot hφ₀ hφ₁

/-- Exact forward-time asymptotic limit of $e^{-\sigma(\phi) t} \mathrm{Sym}_{2,\mathrm{even}}$
as $t \to +\infty$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_exp_neg_mul_abEvenSym2_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-akhmedievGrowth φ * t) • abEvenSym2 φ t x) atTop
      (𝓝 (abEvenSym2AsymptCoeff φ * (Real.cos (akhmedievWavenumber φ * x) : ℂ))) := by
  let σ := akhmedievGrowth φ
  have hk_ne : (akhmedievWavenumber φ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (akhmedievWavenumber_pos hφ₀ hφ₁).ne'
  have hrew : (fun t : ℝ ↦ Real.exp (-σ * t) • abEvenSym2 φ t x) =
      fun t ↦ (((Real.exp (-3 * σ * t) : ℂ) * abEvenSym2Numer φ t x) /
        (16 * (akhmedievWavenumber φ : ℂ))) /
        (((Real.exp (-σ * t) * akhmedievDenom φ 0 0 t x : ℝ) : ℂ) ^ 2) := by
    ext t
    rw [Complex.real_smul, abEvenSym2_def, abEvenSymDenom_eq_sixteen_mul_sq, exp_neg_three_eq]
    have hexp_ne : (Real.exp (-σ * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    push_cast; field_simp [hk_ne, hexp_ne]
  rw [hrew]
  refine (((tendsto_exp_neg_three_mul_abEvenSym2Numer_atTop hφ₀ hφ₁ x).div_const
      (16 * (akhmedievWavenumber φ : ℂ))).div
    ((tendsto_exp_neg_mul_akhmedievDenom_atTop hφ₀ hφ₁ x).pow 2) (by norm_num)).trans_eq ?_
  congr 1; field_simp [hk_ne]; ring

/-- Exact backward-time asymptotic limit of $e^{\sigma(\phi) t} \mathrm{Sym}_{2,\mathrm{even}}$
as $t \to -\infty$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_exp_mul_abEvenSym2_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (akhmedievGrowth φ * t) • abEvenSym2 φ t x) atBot
      (𝓝 (starRingEnd ℂ (abEvenSym2AsymptCoeff φ) *
        (Real.cos (akhmedievWavenumber φ * x) : ℂ))) := by
  have hrew : (fun t : ℝ ↦ Real.exp (akhmedievGrowth φ * t) • abEvenSym2 φ t x) =
      fun t ↦ starRingEnd ℂ (Real.exp (-akhmedievGrowth φ * (-t)) • abEvenSym2 φ (-t) x) := by
    ext t; have h1 := abEvenSym2_neg_time φ (-t) x; rw [neg_neg] at h1
    rw [h1, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
      show -akhmedievGrowth φ * -t = akhmedievGrowth φ * t by ring]
  rw [hrew]
  refine ((Complex.continuous_conj.tendsto _).comp
    ((tendsto_exp_neg_mul_abEvenSym2_atTop hφ₀ hφ₁ x).comp tendsto_neg_atBot_atTop)).trans_eq ?_
  congr 1; simp only [map_mul, Complex.conj_ofReal]

/-- Forward-time rescaled norm limit of `abEvenSym2` at $x = 0$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_exp_neg_mul_norm_abEvenSym2_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ Real.exp (-akhmedievGrowth φ * t) * ‖abEvenSym2 φ t 0‖) atTop (𝓝 8) :=
  (tendsto_exp_mul_norm_of_smul (tendsto_exp_neg_mul_abEvenSym2_atTop hφ₀ hφ₁ 0)).trans_eq (by
    rw [mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one, norm_abEvenSym2AsymptCoeff hφ₀ hφ₁])

/-- Backward-time rescaled norm limit of `abEvenSym2` at $x = 0$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_exp_mul_norm_abEvenSym2_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ Real.exp (akhmedievGrowth φ * t) * ‖abEvenSym2 φ t 0‖) atBot (𝓝 8) :=
  (tendsto_exp_mul_norm_of_smul (tendsto_exp_mul_abEvenSym2_atBot hφ₀ hφ₁ 0)).trans_eq (by
    rw [mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one,
      norm_abEvenSym2AsymptCoeff_neg hφ₀ hφ₁])

/-- Forward-time blow-up of `abEvenSym2` at $x = 0$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_norm_abEvenSym2_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖abEvenSym2 φ t 0‖) atTop atTop :=
  tendsto_atTop_of_exp_neg_mul_pos (akhmedievGrowth_pos hφ₀ hφ₁) (by norm_num)
    (tendsto_exp_neg_mul_norm_abEvenSym2_atTop hφ₀ hφ₁)

/-- Backward-time blow-up of `abEvenSym2` at $x = 0$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_norm_abEvenSym2_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖abEvenSym2 φ t 0‖) atBot atTop :=
  tendsto_atBot_of_exp_mul_pos (akhmedievGrowth_pos hφ₀ hφ₁) (by norm_num)
    (tendsto_exp_mul_norm_abEvenSym2_atBot hφ₀ hφ₁)

/-- Forward-time blow-up of the unshifted gauge symmetry `nlsPhaseGauge 2 (abEvenSym2 φ)`. -/
theorem tendsto_norm_nlsPhaseGauge_abEvenSym2_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖nlsPhaseGauge 2 (abEvenSym2 φ) t 0‖) atTop atTop := by
  simpa only [norm_nlsPhaseGauge] using tendsto_norm_abEvenSym2_atTop hφ₀ hφ₁

/-- Backward-time blow-up of the unshifted gauge symmetry `nlsPhaseGauge 2 (abEvenSym2 φ)`. -/
theorem tendsto_norm_nlsPhaseGauge_abEvenSym2_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖nlsPhaseGauge 2 (abEvenSym2 φ) t 0‖) atBot atTop := by
  simpa only [norm_nlsPhaseGauge] using tendsto_norm_abEvenSym2_atBot hφ₀ hφ₁

/-! ### 3. Uniform space-time $O(e^{\sigma |t|})$ bounds and unshifted symmetry corollaries -/

section GlobalUpperBounds

private lemma abs_cosh_le_exp_abs (u : ℝ) : |Real.cosh u| ≤ Real.exp |u| := by
  rw [abs_of_pos (Real.cosh_pos u), ← Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (show -|u| ≤ |u| by linarith [abs_nonneg u])]
private lemma abs_sinh_le_exp_abs (u : ℝ) : |Real.sinh u| ≤ Real.exp |u| := by
  have hle : |Real.sinh u| ≤ Real.cosh u := by
    rw [← abs_of_pos (Real.cosh_pos u), ← sq_le_sq]; nlinarith [Real.cosh_sq_sub_sinh_sq u]
  exact hle.trans ((abs_of_pos (Real.cosh_pos u)).symm.trans_le (abs_cosh_le_exp_abs u))
private lemma norm_mul_hyp_le (a : ℂ) {σ : ℝ} (hσ : 0 ≤ σ) {m : ℝ} (hm₀ : 0 ≤ m) (hm₃ : m ≤ 3)
    {f : ℝ → ℝ} (hf : ∀ u, |f u| ≤ Real.exp |u|) (t : ℝ) :
    ‖a * (f (m * σ * t) : ℂ)‖ ≤ ‖a‖ * Real.exp (3 * σ * |t|) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((hf _).trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg a)
  rw [abs_mul, abs_mul, abs_of_nonneg hm₀, abs_of_nonneg hσ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₃ hσ) (abs_nonneg t)
private lemma norm_mul_t_hyp_le (a : ℂ) {σ : ℝ} (hσ : 0 < σ) {m : ℝ} (hm₀ : 0 ≤ m) (hm₂ : m ≤ 2)
    {f : ℝ → ℝ} (hf : ∀ u, |f u| ≤ Real.exp |u|) (t : ℝ) :
    ‖a * (t : ℂ) * (f (m * σ * t) : ℂ)‖ ≤ (‖a‖ * σ⁻¹) * Real.exp (3 * σ * |t|) := by
  rw [mul_assoc (a : ℂ), norm_mul, mul_assoc (‖a‖)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
  have ht : |t| ≤ σ⁻¹ * Real.exp (σ * |t|) :=
    (le_inv_mul_iff₀ hσ).mpr ((Real.add_one_le_exp (σ * |t|)).trans' (by linarith))
  have hfm : |f (m * σ * t)| ≤ Real.exp (2 * σ * |t|) :=
    (hf _).trans (Real.exp_le_exp.mpr (by
      rw [abs_mul, abs_mul, abs_of_nonneg hm₀, abs_of_nonneg hσ.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₂ hσ.le) (abs_nonneg t)))
  calc |t| * |f (m * σ * t)|
      ≤ (σ⁻¹ * Real.exp (σ * |t|)) * Real.exp (2 * σ * |t|) :=
        mul_le_mul ht hfm (abs_nonneg _) (by positivity)
    _ = σ⁻¹ * Real.exp (3 * σ * |t|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma norm_add_le_mul {z₁ z₂ : ℂ} {c₁ c₂ E : ℝ} (h₁ : ‖z₁‖ ≤ c₁ * E)
    (h₂ : ‖z₂‖ ≤ c₂ * E) : ‖z₁ + z₂‖ ≤ (c₁ + c₂) * E :=
  (norm_add_le z₁ z₂).trans ((add_le_add h₁ h₂).trans_eq (add_mul c₁ c₂ E).symm)
private lemma norm_mul_trig_le {z : ℂ} {c E : ℝ} (hz : ‖z‖ ≤ c * E) {g : ℝ → ℝ}
    (hg : ∀ u, |g u| ≤ 1) (u : ℝ) : ‖z * (g u : ℂ)‖ ≤ c * E := by
  refine (?_ : ‖z * (g u : ℂ)‖ ≤ ‖z‖).trans hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg z) (hg u)
private lemma abEvenSymDenom_ge_exp_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    4 * akhmedievWavenumber φ * (1 - Real.sin φ) ^ 2 * Real.exp (2 * akhmedievGrowth φ * |t|) ≤
      abEvenSymDenom φ t x := by
  have hk_pos : 0 < akhmedievWavenumber φ := akhmedievWavenumber_pos hφ₀ hφ₁
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)
  have h1s_pos : 0 < 1 - Real.sin φ := sub_pos.mpr (sin_lt_one_of_pos_of_lt_pi_div_two hφ₀ hφ₁)
  let τ := akhmedievGrowth φ * |t|
  have hch_abs : Real.cosh (akhmedievGrowth φ * t) = Real.cosh τ := by
    dsimp only [τ]; rw [← Real.cosh_abs, abs_mul, abs_of_pos (akhmedievGrowth_pos hφ₀ hφ₁)]
  have h1cosh : 1 ≤ Real.cosh τ := by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp τ, Real.add_one_le_exp (-τ)]
  have hd_ge : (1 - Real.sin φ) / 2 * Real.exp τ ≤ akhmedievDenom φ 0 0 t x := by
    have h1 : (1 - Real.sin φ) * Real.cosh τ ≤ akhmedievDenom φ 0 0 t x := by
      rw [akhmedievDenom_def, sub_zero, sub_zero, hch_abs]
      linarith [mul_le_of_le_one_right hsin_pos.le (Real.cos_le_one (akhmedievWavenumber φ * x)),
        le_mul_of_one_le_right hsin_pos.le h1cosh]
    have h2 : Real.exp τ / 2 ≤ Real.cosh τ := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-τ)]
    exact (by ring : (1 - Real.sin φ) / 2 * Real.exp τ =
      (1 - Real.sin φ) * (Real.exp τ / 2)).trans_le
      ((mul_le_mul_of_nonneg_left h2 h1s_pos.le).trans h1)
  rw [abEvenSymDenom_eq_sixteen_mul_sq]
  calc 4 * akhmedievWavenumber φ * (1 - Real.sin φ) ^ 2 *
        Real.exp (2 * akhmedievGrowth φ * |t|)
      = 16 * akhmedievWavenumber φ * ((1 - Real.sin φ) / 2 * Real.exp τ) ^ 2 := by
        dsimp only [τ]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    _ ≤ 16 * akhmedievWavenumber φ * akhmedievDenom φ 0 0 t x ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd_ge 2) (by positivity)
private lemma norm_div_abEvenSymDenom_le {φ t x M : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hM : 0 ≤ M) {z : ℂ} (hz : ‖z‖ ≤ M * Real.exp (3 * akhmedievGrowth φ * |t|)) :
    ‖z / (abEvenSymDenom φ t x : ℂ)‖ ≤
      M / (4 * akhmedievWavenumber φ * (1 - Real.sin φ) ^ 2) *
        Real.exp (akhmedievGrowth φ * |t|) := by
  have hk_pos : 0 < akhmedievWavenumber φ := akhmedievWavenumber_pos hφ₀ hφ₁
  have h1s_pos : 0 < 1 - Real.sin φ := sub_pos.mpr (sin_lt_one_of_pos_of_lt_pi_div_two hφ₀ hφ₁)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (abEvenSymDenom_pos hφ₀ hφ₁ t x).le]
  calc ‖z‖ / abEvenSymDenom φ t x
      ≤ (M * Real.exp (3 * akhmedievGrowth φ * |t|)) /
          (4 * akhmedievWavenumber φ * (1 - Real.sin φ) ^ 2 *
            Real.exp (2 * akhmedievGrowth φ * |t|)) :=
        div_le_div₀ (by positivity) hz (by positivity) (abEvenSymDenom_ge_exp_two hφ₀ hφ₁ t x)
    _ = M / (4 * akhmedievWavenumber φ * (1 - Real.sin φ) ^ 2) *
          Real.exp (akhmedievGrowth φ * |t|) := by
        rw [show Real.exp (3 * akhmedievGrowth φ * |t|) =
            Real.exp (akhmedievGrowth φ * |t|) * Real.exp (2 * akhmedievGrowth φ * |t|) by
          rw [← Real.exp_add]; congr 1; ring]
        field_simp [hk_pos.ne', h1s_pos.ne', (Real.exp_pos (2 * akhmedievGrowth φ * |t|)).ne']

/-- Uniform space-time $O(e^{\sigma(\phi) |t|})$ upper bound on `abOddSym1` across
$\mathbb{R}^2$ for $0 < \phi < \pi / 2$. -/
theorem exists_norm_abOddSym1_le_exp_abs {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ∃ C > 0, ∀ t x : ℝ, ‖abOddSym1 φ t x‖ ≤ C * Real.exp (akhmedievGrowth φ * |t|) := by
  let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
  have hk_pos : 0 < k := akhmedievWavenumber_pos hφ₀ hφ₁
  have hσ : 0 < σ := akhmedievGrowth_pos hφ₀ hφ₁
  have h1s_pos : 0 < 1 - Real.sin φ := sub_pos.mpr (sin_lt_one_of_pos_of_lt_pi_div_two hφ₀ hφ₁)
  let A1 : ℂ := 48 * σ * k ^ 4 - 8 * σ * k ^ 6; let C2 : ℂ := 32 * σ * k - 8 * σ * k ^ 3
  let A2 : ℂ := 192 * Complex.I * k ^ 4 + 8 * Complex.I * k ^ 8 - 80 * Complex.I * k ^ 6
  let B1 : ℂ := -16 * Complex.I * σ + 16 * Complex.I * σ * k ^ 2
  let B2 : ℂ := -64 * Complex.I * σ + 40 * Complex.I * σ * k ^ 2 - Complex.I * k ^ 4 * σ
  let B3 : ℂ := 16 * k ^ 4 - 48 * k ^ 2; let B4 : ℂ := -64 * k ^ 2 - k ^ 6 + 24 * k ^ 4
  let C1 : ℂ := -48 * Complex.I * k ^ 3 + 64 * Complex.I * k + 8 * Complex.I * k ^ 5
  let C3 : ℂ := 8 * Complex.I * k ^ 5 - 48 * Complex.I * k ^ 3 + 64 * Complex.I * k
  let D1 : ℂ := 8 * Complex.I * σ * k ^ 2 - Complex.I * σ * k ^ 4 - 16 * Complex.I * σ
  let D2 : ℂ := 8 * k ^ 4 - 16 * k ^ 2 - k ^ 6
  let M : ℝ := 1 + (((((‖A1‖ * σ⁻¹ + ‖A2‖ * σ⁻¹) + ‖B1‖) + ‖B2‖) + ‖B3‖) + ‖B4‖ +
    ((‖C1‖ + ‖C2‖) + ‖C3‖) + (‖D1‖ + ‖D2‖))
  refine ⟨M / (4 * (1 - Real.sin φ) ^ 2), div_pos (by positivity) (by positivity), fun t x ↦ ?_⟩
  have hsplit : abOddSym1Numer φ t x =
      ((((((A1 * (t : ℂ) * Real.cosh (1 * σ * t) + A2 * (t : ℂ) * Real.sinh (1 * σ * t)) +
          B1 * Real.cosh (3 * σ * t)) + B2 * Real.cosh (1 * σ * t)) +
          B3 * Real.sinh (3 * σ * t)) + B4 * Real.sinh (1 * σ * t)) * Real.sin (k * x)) +
      (((C1 * Real.cosh (2 * σ * t) + C2 * Real.sinh (2 * σ * t)) +
        C3 * Real.cosh (0 * σ * t)) * Real.sin (2 * k * x)) +
      ((D1 * Real.cosh (1 * σ * t) + D2 * Real.sinh (1 * σ * t)) * Real.sin (3 * k * x)) := by
    rw [abOddSym1Numer_def]; dsimp only [k, σ, A1, A2, B1, B2, B3, B4, C1, C2, C3, D1, D2]
    simp only [one_mul, zero_mul, Real.cosh_zero, Complex.ofReal_one]; ring
  let ch := abs_cosh_le_exp_abs; let sh := abs_sinh_le_exp_abs; let sn := Real.abs_sin_le_one
  have hb0 := norm_add_le_mul (norm_add_le_mul
    (norm_mul_trig_le (norm_add_le_mul (norm_add_le_mul (norm_add_le_mul (norm_add_le_mul
      (norm_add_le_mul (norm_mul_t_hyp_le A1 hσ zero_le_one (by norm_num) ch t)
        (norm_mul_t_hyp_le A2 hσ zero_le_one (by norm_num) sh t))
      (norm_mul_hyp_le B1 hσ.le (by norm_num) le_rfl ch t))
      (norm_mul_hyp_le B2 hσ.le zero_le_one (by norm_num) ch t))
      (norm_mul_hyp_le B3 hσ.le (by norm_num) le_rfl sh t))
      (norm_mul_hyp_le B4 hσ.le zero_le_one (by norm_num) sh t)) sn (k * x))
    (norm_mul_trig_le (norm_add_le_mul (norm_add_le_mul
      (norm_mul_hyp_le C1 hσ.le zero_le_two (by norm_num) ch t)
      (norm_mul_hyp_le C2 hσ.le zero_le_two (by norm_num) sh t))
      (norm_mul_hyp_le C3 hσ.le le_rfl (by norm_num) ch t)) sn (2 * k * x)))
    (norm_mul_trig_le (norm_add_le_mul (norm_mul_hyp_le D1 hσ.le zero_le_one (by norm_num) ch t)
      (norm_mul_hyp_le D2 hσ.le zero_le_one (by norm_num) sh t)) sn (3 * k * x))
  rw [← hsplit] at hb0
  have hnum : ‖(k : ℂ) * abOddSym1Numer φ t x‖ ≤ (k * M) * Real.exp (3 * σ * |t|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_pos.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hb0.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.exp_pos _).le))
      hk_pos.le
  rw [abOddSym1_def]
  exact (norm_div_abEvenSymDenom_le hφ₀ hφ₁ (by positivity) hnum).trans_eq (by
    dsimp only [k] at hk_pos ⊢; field_simp [hk_pos.ne', h1s_pos.ne'])

/-- Uniform space-time $O(e^{\sigma(\phi) |t|})$ upper bound on `abEvenSym2` across
$\mathbb{R}^2$ for $0 < \phi < \pi / 2$. -/
theorem exists_norm_abEvenSym2_le_exp_abs {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ∃ C > 0, ∀ t x : ℝ, ‖abEvenSym2 φ t x‖ ≤ C * Real.exp (akhmedievGrowth φ * |t|) := by
  let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
  have hk_pos : 0 < k := akhmedievWavenumber_pos hφ₀ hφ₁
  have hσ : 0 < σ := akhmedievGrowth_pos hφ₀ hφ₁
  have h1s_pos : 0 < 1 - Real.sin φ := sub_pos.mpr (sin_lt_one_of_pos_of_lt_pi_div_two hφ₀ hφ₁)
  let A1 : ℂ := 256 * Complex.I * σ * k - 192 * Complex.I * k ^ 3 * σ + 32 * Complex.I * k ^ 5 * σ
  let A2 : ℂ := 2176 * Complex.I * k ^ 4 + 48 * Complex.I * k ^ 8 - 2048 * Complex.I * k ^ 2 -
    608 * Complex.I * k ^ 6
  let A3 : ℂ := 416 * (σ : ℂ) * k ^ 4 - 48 * σ * k ^ 6 - 512 * σ * k ^ 2
  let A4 : ℂ := -64 * (k : ℂ) * (6 * k ^ 4 - 8 * k ^ 2 - k ^ 6)
  let A5 : ℂ := -64 * (k : ℂ) * (4 * Complex.I * σ * k ^ 2 - Complex.I * k ^ 4 * σ -
    4 * Complex.I * σ)
  let A6 : ℂ := -64 * (k : ℂ) * (-Complex.I * k ^ 4 * σ + 8 * Complex.I * σ * k ^ 2 -
    8 * Complex.I * σ)
  let B1 : ℂ := -2 * k ^ 6 - 32 * k ^ 2 + 16 * k ^ 4; let B3 : ℂ := 64 * σ * k - 16 * σ * k ^ 3
  let B2 : ℂ := -2 * Complex.I * σ * k ^ 4 + 16 * Complex.I * σ * k ^ 2 - 32 * Complex.I * σ
  let B4 : ℂ := -96 * Complex.I * k ^ 3 + 128 * Complex.I * k + 16 * Complex.I * k ^ 5
  let B5 : ℂ := -96 * k ^ 2 + 32 * k ^ 4; let B6 : ℂ := -640 * k ^ 2 + 112 * k ^ 4 - 6 * k ^ 6
  let B7 : ℂ := 32 * Complex.I * σ * k ^ 2 - 32 * Complex.I * σ; let B10 : ℂ := 128 * k * σ
  let B8 : ℂ := -6 * Complex.I * σ * k ^ 4 + 80 * Complex.I * σ * k ^ 2 - 128 * Complex.I * σ
  let B9 : ℂ := -64 * k * (2 * Complex.I * k ^ 2 - 2 * Complex.I)
  let M : ℝ := 1 + (((‖A1‖ * σ⁻¹ + (‖A2‖ * σ⁻¹ + ‖A3‖ * σ⁻¹)) +
      ((‖A4‖ * σ⁻¹ + ‖A5‖ * σ⁻¹) + ‖A6‖ * σ⁻¹)) +
    ((‖B1‖ + ‖B2‖) + ((‖B3‖ + ‖B4‖) + ‖B3‖)) +
    ((((‖B5‖ + ‖B6‖) + ‖B7‖) + ‖B8‖) + ((‖B9‖ + ‖B10‖) + ‖B10‖)))
  refine ⟨M / (4 * k * (1 - Real.sin φ) ^ 2), div_pos (by positivity) (by positivity), fun t x ↦ ?_⟩
  have hsplit : abEvenSym2Numer φ t x =
      (((A1 * (t : ℂ) * Real.cosh (0 * σ * t)) * Real.cos (2 * k * x) +
        (A2 * (t : ℂ) * Real.cosh (1 * σ * t) + A3 * (t : ℂ) * Real.sinh (1 * σ * t)) *
          Real.cos (k * x)) +
        ((A4 * (t : ℂ) * Real.sinh (2 * σ * t) + A5 * (t : ℂ) * Real.cosh (2 * σ * t)) +
          A6 * (t : ℂ) * Real.cosh (0 * σ * t))) +
      (((B1 * Real.cosh (1 * σ * t) + B2 * Real.sinh (1 * σ * t)) * Real.cos (3 * k * x)) +
        (((B3 * Real.cosh (2 * σ * t) + B4 * Real.sinh (2 * σ * t)) + B3 * Real.cosh (0 * σ * t)) *
          Real.cos (2 * k * x))) +
      (((((B5 * Real.cosh (3 * σ * t) + B6 * Real.cosh (1 * σ * t)) +
          B7 * Real.sinh (3 * σ * t)) + B8 * Real.sinh (1 * σ * t)) * Real.cos (k * x)) +
        ((B9 * Real.sinh (2 * σ * t) + B10 * Real.cosh (2 * σ * t)) +
          B10 * Real.cosh (0 * σ * t))) := by
    rw [abEvenSym2Numer_def]
    dsimp only [k, σ, A1, A2, A3, A4, A5, A6, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10]
    simp only [one_mul, zero_mul, Real.cosh_zero, Complex.ofReal_one]; ring
  let ch := abs_cosh_le_exp_abs; let sh := abs_sinh_le_exp_abs; let cs := Real.abs_cos_le_one
  have hb0 := norm_add_le_mul (norm_add_le_mul
    (norm_add_le_mul
      (norm_add_le_mul
        (norm_mul_trig_le (norm_mul_t_hyp_le A1 hσ le_rfl zero_le_two ch t) cs (2 * k * x))
        (norm_mul_trig_le (norm_add_le_mul (norm_mul_t_hyp_le A2 hσ zero_le_one (by norm_num) ch t)
          (norm_mul_t_hyp_le A3 hσ zero_le_one (by norm_num) sh t)) cs (k * x)))
      (norm_add_le_mul (norm_add_le_mul (norm_mul_t_hyp_le A4 hσ zero_le_two le_rfl sh t)
          (norm_mul_t_hyp_le A5 hσ zero_le_two le_rfl ch t))
        (norm_mul_t_hyp_le A6 hσ le_rfl zero_le_two ch t)))
    (norm_add_le_mul
      (norm_mul_trig_le (norm_add_le_mul (norm_mul_hyp_le B1 hσ.le zero_le_one (by norm_num) ch t)
        (norm_mul_hyp_le B2 hσ.le zero_le_one (by norm_num) sh t)) cs (3 * k * x))
      (norm_mul_trig_le (norm_add_le_mul (norm_add_le_mul
        (norm_mul_hyp_le B3 hσ.le zero_le_two (by norm_num) ch t)
        (norm_mul_hyp_le B4 hσ.le zero_le_two (by norm_num) sh t))
        (norm_mul_hyp_le B3 hσ.le le_rfl (by norm_num) ch t)) cs (2 * k * x))))
    (norm_add_le_mul
      (norm_mul_trig_le (norm_add_le_mul (norm_add_le_mul (norm_add_le_mul
        (norm_mul_hyp_le B5 hσ.le (by norm_num) le_rfl ch t)
        (norm_mul_hyp_le B6 hσ.le zero_le_one (by norm_num) ch t))
        (norm_mul_hyp_le B7 hσ.le (by norm_num) le_rfl sh t))
        (norm_mul_hyp_le B8 hσ.le zero_le_one (by norm_num) sh t)) cs (k * x))
      (norm_add_le_mul (norm_add_le_mul (norm_mul_hyp_le B9 hσ.le zero_le_two (by norm_num) sh t)
        (norm_mul_hyp_le B10 hσ.le zero_le_two (by norm_num) ch t))
        (norm_mul_hyp_le B10 hσ.le le_rfl (by norm_num) ch t)))
  rw [← hsplit] at hb0; rw [abEvenSym2_def]
  exact norm_div_abEvenSymDenom_le hφ₀ hφ₁ (by positivity)
    (hb0.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.exp_pos _).le))

private lemma quarter_shift_trigs {φ : ℝ} (hcos : Real.cos φ ≠ 0) (x : ℝ) :
    let y := x - (Real.pi / Real.cos φ) / 4; let k := akhmedievWavenumber φ
    Real.cos (k * y) = Real.sin (k * x) ∧ Real.sin (2 * k * y) = -Real.sin (2 * k * x) ∧
      Real.cos (2 * k * y) = -Real.cos (2 * k * x) ∧ Real.cos (3 * k * y) = -Real.sin (3 * k * x) :=
  by
    have h1 : akhmedievWavenumber φ * (x - (Real.pi / Real.cos φ) / 4) =
        akhmedievWavenumber φ * x - Real.pi / 2 := by
      rw [akhmedievWavenumber_def]; field_simp [hcos]; ring
    exact ⟨by rw [h1, Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring,
      by rw [show 2 * akhmedievWavenumber φ * (x - (Real.pi / Real.cos φ) / 4) =
          2 * akhmedievWavenumber φ * x - Real.pi by linear_combination 2 * h1, Real.sin_sub_pi],
      by rw [show 2 * akhmedievWavenumber φ * (x - (Real.pi / Real.cos φ) / 4) =
          2 * akhmedievWavenumber φ * x - Real.pi by linear_combination 2 * h1, Real.cos_sub_pi],
      by rw [show 3 * akhmedievWavenumber φ * (x - (Real.pi / Real.cos φ) / 4) =
          (3 * akhmedievWavenumber φ * x - Real.pi / 2) - Real.pi by linear_combination 3 * h1,
        Real.cos_sub_pi, Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring⟩

private lemma norm_mul_hyp_two_le (a : ℂ) {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ}
    (hf : ∀ u, |f u| ≤ Real.exp |u|) (t : ℝ) :
    ‖a * (f (2 * σ * t) : ℂ)‖ ≤ ‖a‖ * Real.exp (2 * σ * |t|) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((hf _).trans_eq ?_) (norm_nonneg a)
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hσ]

/-- The spatially even remainder dropped when passing from the quarter-period shifted symmetry
`abSym1Closed` to its odd part `abOddSym1` is uniformly bounded across $\mathbb{R}^2$ for
$0 < \phi < \pi / 2$. -/
theorem exists_norm_abSym1Closed_sub_abOddSym1_le {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    ∃ C > 0, ∀ t x : ℝ,
      ‖abSym1Closed φ t (x - (Real.pi / Real.cos φ) / 4) - abOddSym1 φ t x‖ ≤ C := by
  let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
  have hk_pos : 0 < k := akhmedievWavenumber_pos hφ₀ hφ₁
  have hσ : 0 < σ := akhmedievGrowth_pos hφ₀ hφ₁
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  have h1s_pos : 0 < 1 - Real.sin φ := sub_pos.mpr (sin_lt_one_of_pos_of_lt_pi_div_two hφ₀ hφ₁)
  let E1 : ℂ := 32 * k ^ 2 * σ - 8 * k ^ 4 * σ
  let E2 : ℂ := 64 * Complex.I * k ^ 2 - 48 * Complex.I * k ^ 4 + 8 * Complex.I * k ^ 6
  let E3 : ℂ := 64 * Complex.I * k ^ 2 - 32 * Complex.I * k ^ 4 + 4 * Complex.I * k ^ 6
  let E4 : ℂ := -128 * Complex.I * k ^ 2 + 48 * Complex.I * k ^ 4 - 4 * Complex.I * k ^ 6
  let M : ℝ := 1 + (‖E1‖ + ‖E2‖ + ‖E3‖ + ‖E4‖)
  refine ⟨M / (4 * (1 - Real.sin φ) ^ 2), div_pos (by positivity) (by positivity), fun t x ↦ ?_⟩
  have hsub : abSym1Closed φ t (x - (Real.pi / Real.cos φ) / 4) - abOddSym1 φ t x =
      (k : ℂ) * (E1 * (Real.sinh (2 * σ * t) : ℂ) + E2 * (Real.cosh (2 * σ * t) : ℂ) +
        E3 * (Real.cos (2 * k * x) : ℂ) + E4) / (abEvenSymDenom φ t x : ℂ) := by
    obtain ⟨hcx, hs2x, hc2x, hc3x⟩ := quarter_shift_trigs hcos x
    rw [abSym1Closed_def, abOddSym1_def, abSymDenom_shift_quarter_period hcos, ← sub_div,
      ← mul_sub, abSym1Numer_def, abOddSym1Numer_def]
    simp only [hcx, hs2x, hc2x, hc3x, Complex.ofReal_neg]
    dsimp only [k, σ, E1, E2, E3, E4]; ring
  have h1e : (1 : ℝ) ≤ Real.exp (2 * σ * |t|) := Real.one_le_exp (by positivity)
  have hnum : ‖E1 * (Real.sinh (2 * σ * t) : ℂ) + E2 * (Real.cosh (2 * σ * t) : ℂ) +
      E3 * (Real.cos (2 * k * x) : ℂ) + E4‖ ≤ M * Real.exp (2 * σ * |t|) :=
    (norm_add_le_mul (norm_add_le_mul (norm_add_le_mul
      (norm_mul_hyp_two_le E1 hσ abs_sinh_le_exp_abs t)
      (norm_mul_hyp_two_le E2 hσ abs_cosh_le_exp_abs t))
      (norm_mul_trig_le (le_mul_of_one_le_right (norm_nonneg E3) h1e)
        Real.abs_cos_le_one (2 * k * x)))
      (le_mul_of_one_le_right (norm_nonneg E4) h1e)).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.exp_pos _).le)
  rw [hsub, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_pos.le,
    Complex.norm_real, Real.norm_of_nonneg (abEvenSymDenom_pos hφ₀ hφ₁ t x).le]
  calc k * ‖E1 * (Real.sinh (2 * σ * t) : ℂ) + E2 * (Real.cosh (2 * σ * t) : ℂ) +
        E3 * (Real.cos (2 * k * x) : ℂ) + E4‖ / abEvenSymDenom φ t x
      ≤ (k * (M * Real.exp (2 * σ * |t|))) /
          (4 * k * (1 - Real.sin φ) ^ 2 * Real.exp (2 * σ * |t|)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hk_pos.le)
          (by positivity) (abEvenSymDenom_ge_exp_two hφ₀ hφ₁ t x)
    _ = M / (4 * (1 - Real.sin φ) ^ 2) := by
        field_simp [hk_pos.ne', h1s_pos.ne', (Real.exp_pos (2 * σ * |t|)).ne']

/-- Uniform space-time $O(e^{\sigma(\phi) |t|})$ upper bound on the unshifted symmetry
`abSym1Closed` across $\mathbb{R}^2$ for $0 < \phi < \pi / 2$. -/
theorem exists_norm_abSym1Closed_le_exp_abs {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ∃ C > 0, ∀ t x : ℝ, ‖abSym1Closed φ t x‖ ≤ C * Real.exp (akhmedievGrowth φ * |t|) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_abOddSym1_le_exp_abs hφ₀ hφ₁
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_abSym1Closed_sub_abOddSym1_le hφ₀ hφ₁
  have hσ : 0 < akhmedievGrowth φ := akhmedievGrowth_pos hφ₀ hφ₁
  refine ⟨C₁ + C₀, add_pos hC₁ hC₀, fun t x ↦ ?_⟩
  let y := x + (Real.pi / Real.cos φ) / 4
  have hy : y - (Real.pi / Real.cos φ) / 4 = x := add_sub_cancel_right x _
  have htri : ‖abSym1Closed φ t x‖ ≤
      ‖abSym1Closed φ t (y - (Real.pi / Real.cos φ) / 4) - abOddSym1 φ t y‖ +
        ‖abOddSym1 φ t y‖ := by
    simpa only [hy, sub_add_cancel] using norm_add_le (abSym1Closed φ t x - abOddSym1 φ t y)
      (abOddSym1 φ t y)
  have h1e : (1 : ℝ) ≤ Real.exp (akhmedievGrowth φ * |t|) := Real.one_le_exp (by positivity)
  nlinarith [h₀ t y, h₁ t y]

private lemma tendsto_norm_abSym1Closed_of_tendsto {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {l : Filter ℝ}
    (hodd : Tendsto (fun t : ℝ ↦ ‖abOddSym1 φ t (Real.pi / (2 * akhmedievWavenumber φ))‖) l atTop) :
    Tendsto (fun t : ℝ ↦ ‖abSym1Closed φ t 0‖) l atTop := by
  obtain ⟨C₀, _, h₀⟩ := exists_norm_abSym1Closed_sub_abOddSym1_le hφ₀ hφ₁
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  have hx0 : Real.pi / (2 * akhmedievWavenumber φ) - (Real.pi / Real.cos φ) / 4 = 0 := by
    rw [akhmedievWavenumber_def]; field_simp [hcos]; ring
  refine tendsto_atTop_mono (fun t ↦ ?_) (hodd.atTop_add (tendsto_const_nhds (x := -C₀)))
  have h := h₀ t (Real.pi / (2 * akhmedievWavenumber φ)); rw [hx0] at h
  linarith [norm_sub_norm_le (abOddSym1 φ t (Real.pi / (2 * akhmedievWavenumber φ)))
    (abSym1Closed φ t 0), norm_sub_rev (abSym1Closed φ t 0)
    (abOddSym1 φ t (Real.pi / (2 * akhmedievWavenumber φ)))]

/-- Forward-time blow-up of `abSym1Closed` at $x = 0$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_norm_abSym1Closed_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖abSym1Closed φ t 0‖) atTop atTop :=
  tendsto_norm_abSym1Closed_of_tendsto hφ₀ hφ₁ (tendsto_norm_abOddSym1_atTop hφ₀ hφ₁)

/-- Backward-time blow-up of `abSym1Closed` at $x = 0$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_norm_abSym1Closed_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖abSym1Closed φ t 0‖) atBot atTop :=
  tendsto_norm_abSym1Closed_of_tendsto hφ₀ hφ₁ (tendsto_norm_abOddSym1_atBot hφ₀ hφ₁)

/-- Uniform $O(e^{\sigma(\phi) |t|})$ bound on `abSym2Closed` across $\mathbb{R}^2$. -/
theorem exists_norm_abSym2Closed_le_exp_abs {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ∃ C > 0, ∀ t x : ℝ, ‖abSym2Closed φ t x‖ ≤ C * Real.exp (akhmedievGrowth φ * |t|) := by
  obtain ⟨C, hC, h⟩ := exists_norm_abEvenSym2_le_exp_abs hφ₀ hφ₁
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  refine ⟨C, hC, fun t x ↦ ?_⟩
  have hshift := abEvenSym2_eq_shift hcos t (x + (Real.pi / Real.cos φ) / 4)
  rw [add_sub_cancel_right] at hshift; rw [hshift]; exact h t _

private lemma abSym2Closed_neg_quarter {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t : ℝ) :
    abSym2Closed φ t (-(Real.pi / Real.cos φ) / 4) = abEvenSym2 φ t 0 := by
  simpa only [zero_sub, ← neg_div] using abEvenSym2_eq_shift hcos t 0

/-- Forward-time blow-up of `abSym2Closed` at $x = -(\pi / \cos\phi) / 4$. -/
theorem tendsto_norm_abSym2Closed_atTop {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖abSym2Closed φ t (-(Real.pi / Real.cos φ) / 4)‖) atTop atTop :=
  (tendsto_norm_abEvenSym2_atTop hφ₀ hφ₁).congr fun t ↦ by
    rw [abSym2Closed_neg_quarter (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne']

/-- Backward-time blow-up of `abSym2Closed` at $x = -(\pi / \cos\phi) / 4$. -/
theorem tendsto_norm_abSym2Closed_atBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ ↦ ‖abSym2Closed φ t (-(Real.pi / Real.cos φ) / 4)‖) atBot atTop :=
  (tendsto_norm_abEvenSym2_atBot hφ₀ hφ₁).congr fun t ↦ by
    rw [abSym2Closed_neg_quarter (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne']

end GlobalUpperBounds

/-! ### 4. Single-mode period specializations ($\pi < L < 2\pi$, $\phi_1 = \arccos(\pi / L)$) -/

private lemma abModalAngle_one_bounds {L : ℝ} (hL₁ : Real.pi < L) (hL₂ : L < 2 * Real.pi) :
    0 < abModalAngle L 1 ∧ abModalAngle L 1 < Real.pi / 2 ∧
      Real.cos (abModalAngle L 1) ≠ 0 := by
  have hφ₀ := abModalAngle_one_pos hL₁
  have hφ₁ : abModalAngle L 1 < Real.pi / 2 :=
    (abModalAngle_one_lt_pi_div_three hL₁ hL₂).trans (by linarith [Real.pi_pos])
  exact ⟨hφ₀, hφ₁, (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'⟩

/-- On $\pi < L < 2\pi$, `abEvenProfile (abModalAngle L 1)` has spatial period $L$ and solves the
background-shifted focusing cubic NLS equation. -/
theorem periodic_and_isNLSSolution_abEvenProfile_modal {L : ℝ} (hL₁ : Real.pi < L)
    (hL₂ : L < 2 * Real.pi) :
    (∀ t : ℝ, Function.Periodic (abEvenProfile (abModalAngle L 1) t) L) ∧
      IsNLSSolution 2 (fun s ↦ s - 1) (abEvenProfile (abModalAngle L 1)) := by
  obtain ⟨hφ₀, hφ₁, hcos⟩ := abModalAngle_one_bounds hL₁ hL₂
  refine ⟨fun t ↦ ?_, isNLSSolution_shifted_abEvenProfile hφ₀ hφ₁⟩
  simpa only [period_abModalAngle_one hL₁.le] using periodic_abEvenProfile hcos t

/-- On $\pi < L < 2\pi$, `abOddSym1 (abModalAngle L 1)` is spatially $L$-periodic and blows up
exponentially at $x = L / 4$ as $t \to +\infty$ and as $t \to -\infty$. -/
theorem periodic_and_blowup_abOddSym1_modal {L : ℝ} (hL₁ : Real.pi < L) (hL₂ : L < 2 * Real.pi) :
    (∀ t : ℝ, Function.Periodic (abOddSym1 (abModalAngle L 1) t) L) ∧
      Tendsto (fun t : ℝ ↦ ‖abOddSym1 (abModalAngle L 1) t (L / 4)‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖abOddSym1 (abModalAngle L 1) t (L / 4)‖) atBot atTop := by
  obtain ⟨hφ₀, hφ₁, hcos⟩ := abModalAngle_one_bounds hL₁ hL₂
  have hquarter : Real.pi / (2 * akhmedievWavenumber (abModalAngle L 1)) = L / 4 := by
    rw [akhmedievWavenumber_abModalAngle_one hL₁.le, periodicWavenumber_one]
    have hL0 : L ≠ 0 := (Real.pi_pos.trans hL₁).ne'
    field_simp [Real.pi_ne_zero, hL0]; ring
  refine ⟨fun t ↦ by simpa only [period_abModalAngle_one hL₁.le] using periodic_abOddSym1 hcos t,
    by simpa only [hquarter] using tendsto_norm_abOddSym1_atTop hφ₀ hφ₁,
    by simpa only [hquarter] using tendsto_norm_abOddSym1_atBot hφ₀ hφ₁⟩

/-- On $\pi < L < 2\pi$, `abEvenSym2 (abModalAngle L 1)` is spatially $L$-periodic and blows up
exponentially at $x = 0$ as $t \to +\infty$ and as $t \to -\infty$. -/
theorem periodic_and_blowup_abEvenSym2_modal {L : ℝ} (hL₁ : Real.pi < L) (hL₂ : L < 2 * Real.pi) :
    (∀ t : ℝ, Function.Periodic (abEvenSym2 (abModalAngle L 1) t) L) ∧
      Tendsto (fun t : ℝ ↦ ‖abEvenSym2 (abModalAngle L 1) t 0‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖abEvenSym2 (abModalAngle L 1) t 0‖) atBot atTop := by
  obtain ⟨hφ₀, hφ₁, hcos⟩ := abModalAngle_one_bounds hL₁ hL₂
  exact ⟨fun t ↦ by simpa only [period_abModalAngle_one hL₁.le] using periodic_abEvenSym2 hcos t,
    tendsto_norm_abEvenSym2_atTop hφ₀ hφ₁,
    tendsto_norm_abEvenSym2_atBot hφ₀ hφ₁⟩

end Papers.arxiv_2011_11402

end
