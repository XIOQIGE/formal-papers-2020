module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, "The Non-Iterative
   Transformation Method", arXiv:2003.07730v1, https://arxiv.org/abs/2003.07730. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_07730.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Similarity Analysis, Parameter Extensions, Gasification, and Falkner–Skan

Formalization of Sections 5–8 of Riccardo Fazio, *The Non-Iterative Transformation Method*
(`arXiv:2003.07730v1`):

- **General third-order BVP scaling analysis (Eqs. (28)–(34))**:
  derivative scaling laws for `generalScaleForward` and `generalScaleInverse`, boundary-condition
  scaling invariance (`general_bc_scaling_invariance`) and its `δ = 0` necessity counterexample
  (`general_bc_scaling_invariance_delta_zero_counterexample`), characterization of
  scaling-invariant right-hand sides via reduced functions
  (`invariantRHSFromReduced_isScalingInvariant`, `isScalingInvariantRHS_iff_exists_reduced`),
  the general non-iterative IVP-to-BVP recovery theorem (`general_noniterative_bvp_from_ivp`),
  and a counterexample to the printed exponents in Eq. (30) (`erratum_eq_condition_counterexample`).
- **Na's parameter extension, moving wall, and slip flow (Eqs. (35)–(44))**:
  boundary-condition invariance under parameter scaling (`na_boundary_condition_invariance`),
  non-iterative BVP recovery for the moving-wall Blasius problem
  (`moving_wall_noniterative_bvp_from_ivp`) and its Sakiadis specialization
  (`sakiadis_case_of_zero_asymptotic_slope`), non-iterative BVP recovery for the slip-flow Blasius
  problem (`slip_flow_noniterative_bvp_from_ivp`), and a counterexample to the Eq. (16)
  cross-reference in Section 6.2 (`slip_flow_lambda_ref_counterexample`).
- **Surface gasification boundary condition (Eqs. (45)–(49))**:
  non-iterative BVP recovery (`surface_gasification_noniterative_bvp_from_ivp`) and a
  counterexample to the printed missing initial condition formula in Eq. (49)
  (`erratum_eq_MICs_gas_counterexample`).
- **Falkner–Skan scaling impossibility (Eqs. (50)–(52))**:
  transformed residual identity (`falkner_skan_residual_scaling`), unique zero solution of the
  scaling exponent system (`falkner_skan_exponent_system_unique_zero`), exact biconditional
  necessity of the exponent system for ODE scaling invariance
  (`falkner_skan_ode_scaling_invariance`, `falkner_skan_ode_scaling_invariance_iff_zero`), and
  impossibility of nontrivial BVP scaling (`falkner_skan_bvp_no_nontrivial_scaling`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2003_07730

open Filter Topology

section ScalingDerivatives

private lemma rpow_mul_natCast_eq {lam α : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (lam ^ α) ^ n = lam ^ ((n : ℝ) * α) := by
  rw [← Real.rpow_natCast (lam ^ α) n, ← Real.rpow_mul (le_of_lt hlam), mul_comm]

private lemma mul_rpow_self {lam α : ℝ} (hlam : 0 < lam) :
    lam * lam ^ α = lam ^ (1 + α) := by
  have h := Real.rpow_add hlam 1 α
  rw [Real.rpow_one] at h
  exact h.symm

private lemma iteratedDeriv_affine_scale (a c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    {n : ℕ} (hn : (n : WithTop ℕ∞) ≤ 3) (x : ℝ) :
    iteratedDeriv n (fun t ↦ a * g (c * t)) x = a * c ^ n * iteratedDeriv n g (c * x) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (hg.of_le hn) c]
  ring

private lemma contDiff_affine_scale (a c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 3 (fun t ↦ a * g (c * t)) := by
  have hlin : ContDiff ℝ 3 (fun t : ℝ ↦ c * t) := contDiff_const.mul contDiff_id
  exact contDiff_const.mul (hg.comp hlin)

/-- Smoothness (`C³`) is preserved by the forward scaling transformation `generalScaleForward`. -/
theorem generalScaleForward_contDiff (lam δ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (generalScaleForward lam δ f) := by
  have hfun : generalScaleForward lam δ f = fun ηStar ↦ lam * f (lam ^ (-δ) * ηStar) := by
    ext ηStar
    exact generalScaleForward_def lam δ f ηStar
  rw [hfun]
  exact contDiff_affine_scale lam (lam ^ (-δ)) hf

/-- Smoothness (`C³`) is preserved by the inverse scaling transformation `generalScaleInverse`. -/
theorem generalScaleInverse_contDiff (lam δ : ℝ) {fStar : ℝ → ℝ} (hfStar : ContDiff ℝ 3 fStar) :
    ContDiff ℝ 3 (generalScaleInverse lam δ fStar) := by
  have hfun : generalScaleInverse lam δ fStar = fun η ↦ lam⁻¹ * fStar (lam ^ δ * η) := by
    ext η
    exact generalScaleInverse_def lam δ fStar η
  rw [hfun]
  exact contDiff_affine_scale lam⁻¹ (lam ^ δ) hfStar

/-- First derivative scaling law `(f*)'(η*) = λ^{1 - δ} f'(λ^{-δ} η*)` under
`generalScaleForward` (Eq. (29)). -/
theorem generalScaleForward_deriv {lam δ : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (ηStar : ℝ) :
    deriv (generalScaleForward lam δ f) ηStar = lam ^ (1 - δ) * deriv f (lam ^ (-δ) * ηStar) := by
  have hfun : generalScaleForward lam δ f = fun t ↦ lam * f (lam ^ (-δ) * t) := by
    ext t
    exact generalScaleForward_def lam δ f t
  rw [← iteratedDeriv_one, hfun,
    iteratedDeriv_affine_scale lam (lam ^ (-δ)) hf (by decide) ηStar,
    iteratedDeriv_one, pow_one, mul_rpow_self hlam, ← sub_eq_add_neg]

/-- Second derivative scaling law `(f*)''(η*) = λ^{1 - 2δ} f''(λ^{-δ} η*)` under
`generalScaleForward` (Eq. (29)). -/
theorem generalScaleForward_iteratedDeriv_two {lam δ : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (ηStar : ℝ) :
    iteratedDeriv 2 (generalScaleForward lam δ f) ηStar =
      lam ^ (1 - 2 * δ) * iteratedDeriv 2 f (lam ^ (-δ) * ηStar) := by
  have hfun : generalScaleForward lam δ f = fun t ↦ lam * f (lam ^ (-δ) * t) := by
    ext t
    exact generalScaleForward_def lam δ f t
  rw [hfun, iteratedDeriv_affine_scale lam (lam ^ (-δ)) hf (by decide) ηStar,
    rpow_mul_natCast_eq hlam 2, mul_rpow_self hlam]
  congr 2
  push_cast
  ring

/-- Third derivative scaling law `(f*)'''(η*) = λ^{1 - 3δ} f'''(λ^{-δ} η*)` under
`generalScaleForward` (Eq. (29)). -/
theorem generalScaleForward_iteratedDeriv_three {lam δ : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (ηStar : ℝ) :
    iteratedDeriv 3 (generalScaleForward lam δ f) ηStar =
      lam ^ (1 - 3 * δ) * iteratedDeriv 3 f (lam ^ (-δ) * ηStar) := by
  have hfun : generalScaleForward lam δ f = fun t ↦ lam * f (lam ^ (-δ) * t) := by
    ext t
    exact generalScaleForward_def lam δ f t
  rw [hfun, iteratedDeriv_affine_scale lam (lam ^ (-δ)) hf le_rfl ηStar,
    rpow_mul_natCast_eq hlam 3, mul_rpow_self hlam]
  congr 2
  push_cast
  ring

/-- First derivative scaling law `f'(η) = λ^{δ - 1} (f*)'(λ^δ η)` under
`generalScaleInverse` (Eq. (34)). -/
theorem generalScaleInverse_deriv {lam δ : ℝ} (hlam : 0 < lam) {fStar : ℝ → ℝ}
    (hfStar : ContDiff ℝ 3 fStar) (η : ℝ) :
    deriv (generalScaleInverse lam δ fStar) η = lam ^ (δ - 1) * deriv fStar (lam ^ δ * η) := by
  have hfun : generalScaleInverse lam δ fStar = fun t ↦ lam⁻¹ * fStar (lam ^ δ * t) := by
    ext t
    exact generalScaleInverse_def lam δ fStar t
  rw [← iteratedDeriv_one, hfun,
    iteratedDeriv_affine_scale lam⁻¹ (lam ^ δ) hfStar (by decide) η,
    iteratedDeriv_one]
  have hexp : lam⁻¹ * (lam ^ δ) ^ 1 = lam ^ (δ - 1) := by
    rw [pow_one, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
    ring_nf
  rw [hexp]

/-- Second derivative scaling law `f''(η) = λ^{2δ - 1} (f*)''(λ^δ η)` under
`generalScaleInverse` (Eq. (34)). -/
theorem generalScaleInverse_iteratedDeriv_two {lam δ : ℝ} (hlam : 0 < lam) {fStar : ℝ → ℝ}
    (hfStar : ContDiff ℝ 3 fStar) (η : ℝ) :
    iteratedDeriv 2 (generalScaleInverse lam δ fStar) η =
      lam ^ (2 * δ - 1) * iteratedDeriv 2 fStar (lam ^ δ * η) := by
  have hfun : generalScaleInverse lam δ fStar = fun t ↦ lam⁻¹ * fStar (lam ^ δ * t) := by
    ext t
    exact generalScaleInverse_def lam δ fStar t
  rw [hfun, iteratedDeriv_affine_scale lam⁻¹ (lam ^ δ) hfStar (by decide) η]
  have hexp : lam⁻¹ * (lam ^ δ) ^ 2 = lam ^ (2 * δ - 1) := by
    rw [rpow_mul_natCast_eq hlam 2, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
    congr 1
    push_cast
    ring
  rw [hexp]

/-- Third derivative scaling law `f'''(η) = λ^{3δ - 1} (f*)'''(λ^δ η)` under
`generalScaleInverse` (Eq. (34)). -/
theorem generalScaleInverse_iteratedDeriv_three {lam δ : ℝ} (hlam : 0 < lam) {fStar : ℝ → ℝ}
    (hfStar : ContDiff ℝ 3 fStar) (η : ℝ) :
    iteratedDeriv 3 (generalScaleInverse lam δ fStar) η =
      lam ^ (3 * δ - 1) * iteratedDeriv 3 fStar (lam ^ δ * η) := by
  have hfun : generalScaleInverse lam δ fStar = fun t ↦ lam⁻¹ * fStar (lam ^ δ * t) := by
    ext t
    exact generalScaleInverse_def lam δ fStar t
  rw [hfun, iteratedDeriv_affine_scale lam⁻¹ (lam ^ δ) hfStar le_rfl η]
  have hexp : lam⁻¹ * (lam ^ δ) ^ 3 = lam ^ (3 * δ - 1) := by
    rw [rpow_mul_natCast_eq hlam 3, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
    congr 1
    push_cast
    ring
  rw [hexp]

end ScalingDerivatives

section GeneralSimilarityAnalysis

private lemma two_rpow_ne_one {x : ℝ} (hx : x ≠ 0) : (2 : ℝ) ^ x ≠ 1 := by
  intro heq
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.rpow_def_of_pos h2, Real.exp_eq_one_iff, mul_eq_zero] at heq
  rcases heq with hlog | hx0
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hlog
  · exact hx hx0

/-- Scaling invariance of the wall boundary conditions at `η = 0` under `f* = λ f`, `η* = λ^δ η`
forces `a = b = c = 0` whenever `δ ≠ 0` and `δ ≠ 1` (Eqs. (28)–(29)). -/
theorem general_bc_scaling_invariance {δ a b c : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    (ha : ∀ lam : ℝ, 0 < lam → a = lam * a)
    (hb : ∀ lam : ℝ, 0 < lam → b = lam ^ (1 - δ) * b)
    (hc : ∀ lam : ℝ, 0 < lam → c = lam ^ δ * c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have ha0 : a = 0 := by
    have h := ha 2 h2
    linarith
  have hb0 : b = 0 := by
    have h := hb 2 h2
    have hpow_ne : (2 : ℝ) ^ (1 - δ) ≠ 1 := two_rpow_ne_one (sub_ne_zero.mpr hδ1.symm)
    have hmul : (1 - (2 : ℝ) ^ (1 - δ)) * b = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2b
    · exact absurd (sub_eq_zero.mp h1).symm hpow_ne
    · exact h2b
  have hc0 : c = 0 := by
    have h := hc 2 h2
    have hpow_ne : (2 : ℝ) ^ δ ≠ 1 := two_rpow_ne_one hδ0
    have hmul : (1 - (2 : ℝ) ^ δ) * c = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2c
    · exact absurd (sub_eq_zero.mp h1).symm hpow_ne
    · exact h2c
  exact ⟨ha0, hb0, hc0⟩

/-- Counterexample showing the necessity of `δ ≠ 0` in `general_bc_scaling_invariance`
(`Fazio2019.tex`, Section 5, line 505): when `δ = 0` (which satisfies `δ ≠ 1`), `c = 1 ≠ 0` is
fixed by `c* = λ^0 c = c` and the wall boundary condition `f(0) = 0, f'(0) = 1 · f''(0)` is
invariant under `f*(η*) = λ f(η*)` for every `λ > 0` and every `C³` function `f`. -/
theorem general_bc_scaling_invariance_delta_zero_counterexample :
    (0 : ℝ) ≠ 1 ∧
      (∃ c : ℝ, c ≠ 0 ∧ (∀ lam : ℝ, 0 < lam → c = lam ^ (0 : ℝ) * c) ∧
        ∀ lam : ℝ, 0 < lam → ∀ f : ℝ → ℝ, ContDiff ℝ 3 f →
          let fStar := generalScaleForward lam 0 f
          (fStar 0 = 0 ∧ deriv fStar 0 = c * iteratedDeriv 2 fStar 0) ↔
            (f 0 = 0 ∧ deriv f 0 = c * iteratedDeriv 2 f 0)) := by
  refine ⟨by norm_num, 1, by norm_num, fun _ _ ↦ by simp, fun lam hlam f hf ↦ ?_⟩
  dsimp only
  rw [generalScaleForward_def, generalScaleForward_deriv hlam hf 0,
    generalScaleForward_iteratedDeriv_two hlam hf 0]
  simp only [mul_zero, sub_zero, Real.rpow_one, one_mul]
  exact and_congr (mul_eq_zero_iff_left hlam.ne') (mul_right_inj' hlam.ne')

/-- Any right-hand side constructed from a reduced three-variable function `Φ` via
`invariantRHSFromReduced` satisfies `IsScalingInvariantRHS δ` (corrected Eq. (30)). -/
theorem invariantRHSFromReduced_isScalingInvariant {δ : ℝ} (hδ : δ ≠ 0)
    (Φ : ℝ → ℝ → ℝ → ℝ) :
    IsScalingInvariantRHS δ (invariantRHSFromReduced δ Φ) := by
  rw [isScalingInvariantRHS_def]
  intro lam η u₀ u₁ u₂ hlam hη
  rw [invariantRHSFromReduced_def, invariantRHSFromReduced_def]
  have hlamδ : 0 < lam ^ δ := Real.rpow_pos_of_pos hlam δ
  have hpref :
      (lam ^ δ * η) ^ ((1 - 3 * δ) / δ) =
        lam ^ (1 - 3 * δ) * η ^ ((1 - 3 * δ) / δ) := by
    rw [Real.mul_rpow (le_of_lt hlamδ) (le_of_lt hη), ← Real.rpow_mul (le_of_lt hlam)]
    have hexp : δ * ((1 - 3 * δ) / δ) = 1 - 3 * δ := by
      field_simp [hδ]
    rw [hexp]
  have harg0 : (lam ^ δ * η) ^ (-1 / δ) * (lam * u₀) = η ^ (-1 / δ) * u₀ := by
    rw [Real.mul_rpow (le_of_lt hlamδ) (le_of_lt hη), ← Real.rpow_mul (le_of_lt hlam)]
    have h1 :
        lam ^ (δ * (-1 / δ)) * η ^ (-1 / δ) * (lam * u₀) =
          (lam ^ (δ * (-1 / δ)) * lam) * (η ^ (-1 / δ) * u₀) := by ring
    rw [h1]
    have hlam0 : lam ^ (δ * (-1 / δ)) * lam = 1 := by
      conv_lhs => rhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam]
      have hexp : δ * (-1 / δ) + 1 = 0 := by
        field_simp [hδ]
        ring
      rw [hexp, Real.rpow_zero]
    rw [hlam0, one_mul]
  have harg1 :
      (lam ^ δ * η) ^ ((δ - 1) / δ) * (lam ^ (1 - δ) * u₁) = η ^ ((δ - 1) / δ) * u₁ := by
    rw [Real.mul_rpow (le_of_lt hlamδ) (le_of_lt hη), ← Real.rpow_mul (le_of_lt hlam)]
    have h1 :
        lam ^ (δ * ((δ - 1) / δ)) * η ^ ((δ - 1) / δ) * (lam ^ (1 - δ) * u₁) =
          (lam ^ (δ * ((δ - 1) / δ)) * lam ^ (1 - δ)) * (η ^ ((δ - 1) / δ) * u₁) := by ring
    rw [h1]
    have hlam0 : lam ^ (δ * ((δ - 1) / δ)) * lam ^ (1 - δ) = 1 := by
      rw [← Real.rpow_add hlam]
      have hexp : δ * ((δ - 1) / δ) + (1 - δ) = 0 := by
        field_simp [hδ]
        ring
      rw [hexp, Real.rpow_zero]
    rw [hlam0, one_mul]
  have harg2 :
      (lam ^ δ * η) ^ ((2 * δ - 1) / δ) * (lam ^ (1 - 2 * δ) * u₂) =
        η ^ ((2 * δ - 1) / δ) * u₂ := by
    rw [Real.mul_rpow (le_of_lt hlamδ) (le_of_lt hη), ← Real.rpow_mul (le_of_lt hlam)]
    have h1 :
        lam ^ (δ * ((2 * δ - 1) / δ)) * η ^ ((2 * δ - 1) / δ) * (lam ^ (1 - 2 * δ) * u₂) =
          (lam ^ (δ * ((2 * δ - 1) / δ)) * lam ^ (1 - 2 * δ)) * (η ^ ((2 * δ - 1) / δ) * u₂) := by
      ring
    rw [h1]
    have hlam0 : lam ^ (δ * ((2 * δ - 1) / δ)) * lam ^ (1 - 2 * δ) = 1 := by
      rw [← Real.rpow_add hlam]
      have hexp : δ * ((2 * δ - 1) / δ) + (1 - 2 * δ) = 0 := by
        field_simp [hδ]
        ring
      rw [hexp, Real.rpow_zero]
    rw [hlam0, one_mul]
  rw [hpref, harg0, harg1, harg2, mul_assoc]

/-- Characterization of scaling-invariant right-hand sides `φ` on `η > 0` in terms of a
three-variable reduced function `Φ` (corrected Eq. (30)). -/
theorem isScalingInvariantRHS_iff_exists_reduced {δ : ℝ} (hδ : δ ≠ 0)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsScalingInvariantRHS δ φ ↔
      ∃ Φ : ℝ → ℝ → ℝ → ℝ, ∀ η u₀ u₁ u₂ : ℝ, 0 < η →
        φ η u₀ u₁ u₂ = invariantRHSFromReduced δ Φ η u₀ u₁ u₂ := by
  constructor
  · intro hφ
    refine ⟨fun v₀ v₁ v₂ ↦ φ 1 v₀ v₁ v₂, ?_⟩
    intro η u₀ u₁ u₂ hη
    rw [isScalingInvariantRHS_def] at hφ
    rw [invariantRHSFromReduced_def]
    set lam := η ^ (-1 / δ)
    have hlam : 0 < lam := Real.rpow_pos_of_pos hη (-1 / δ)
    have hspec := hφ lam η u₀ u₁ u₂ hlam hη
    have hη1 : lam ^ δ * η = 1 := by
      dsimp [lam]
      rw [← Real.rpow_mul (le_of_lt hη)]
      conv_lhs => rhs; rw [← Real.rpow_one η]
      rw [← Real.rpow_add hη]
      have hexp : -1 / δ * δ + 1 = 0 := by
        field_simp [hδ]
        ring
      rw [hexp, Real.rpow_zero]
    have hu1 : lam ^ (1 - δ) * u₁ = η ^ ((δ - 1) / δ) * u₁ := by
      dsimp [lam]
      rw [← Real.rpow_mul (le_of_lt hη)]
      have hexp : -1 / δ * (1 - δ) = (δ - 1) / δ := by
        field_simp [hδ]
        ring
      rw [hexp]
    have hu2 : lam ^ (1 - 2 * δ) * u₂ = η ^ ((2 * δ - 1) / δ) * u₂ := by
      dsimp [lam]
      rw [← Real.rpow_mul (le_of_lt hη)]
      have hexp : -1 / δ * (1 - 2 * δ) = (2 * δ - 1) / δ := by
        field_simp [hδ]
        ring
      rw [hexp]
    have hlam3 : lam ^ (1 - 3 * δ) = η ^ ((3 * δ - 1) / δ) := by
      rw [← Real.rpow_mul (le_of_lt hη)]
      have hexp : -1 / δ * (1 - 3 * δ) = (3 * δ - 1) / δ := by
        field_simp [hδ]
        ring
      rw [hexp]
    rw [hη1, hu1, hu2, hlam3] at hspec
    have hmul := congrArg (fun x ↦ η ^ ((1 - 3 * δ) / δ) * x) hspec
    rw [← mul_assoc, ← Real.rpow_add hη] at hmul
    have hexp0 : (1 - 3 * δ) / δ + (3 * δ - 1) / δ = 0 := by
      field_simp [hδ]
      ring
    rw [hexp0, Real.rpow_zero, one_mul] at hmul
    exact hmul.symm
  · rintro ⟨Φ, hΦ⟩
    rw [isScalingInvariantRHS_def]
    intro lam η u₀ u₁ u₂ hlam hη
    have hη' : 0 < lam ^ δ * η := mul_pos (Real.rpow_pos_of_pos hlam δ) hη
    rw [hΦ (lam ^ δ * η) _ _ _ hη', hΦ η u₀ u₁ u₂ hη]
    have hinv := invariantRHSFromReduced_isScalingInvariant hδ Φ
    rw [isScalingInvariantRHS_def] at hinv
    exact hinv lam η u₀ u₁ u₂ hlam hη

/-- General non-iterative transformation method (Eqs. (31), (33), (34)): rescaling a solution
`fStar` of the auxiliary IVP with asymptotic slope `L` (`0 < L / d`) by
`lam = generalLambdaFromSlope δ d L` yields a solution `f = generalScaleInverse lam δ fStar` of
the general homogeneous-wall third-order BVP with `f''(0) = lam^{2δ - 1} p`. -/
theorem general_noniterative_bvp_from_ivp {φ : ℝ → ℝ → ℝ → ℝ → ℝ} {δ d p L : ℝ}
    (hδ1 : δ ≠ 1) (hd : d ≠ 0) (hφ : IsScalingInvariantRHS δ φ)
    {fStar : ℝ → ℝ} (hivp : IsGeneralAuxiliaryIVPSolution φ p fStar)
    (hL : Tendsto (deriv fStar) atTop (nhds L)) (hLd : 0 < L / d)
    (hcont_φ :
      ContinuousAt (fun η ↦
        φ η (generalScaleInverse (generalLambdaFromSlope δ d L) δ fStar η)
          (deriv (generalScaleInverse (generalLambdaFromSlope δ d L) δ fStar) η)
          (iteratedDeriv 2 (generalScaleInverse (generalLambdaFromSlope δ d L) δ fStar) η)) 0) :
    let lam := generalLambdaFromSlope δ d L
    let f := generalScaleInverse lam δ fStar
    IsGeneralThirdOrderBVPSolution φ 0 0 0 d f ∧
      iteratedDeriv 2 f 0 = lam ^ (2 * δ - 1) * p := by
  intro lam f
  rw [isGeneralAuxiliaryIVPSolution_def] at hivp
  rcases hivp with ⟨hfStar_cd, hfStar_ode, hfStar0, hdfStar0, hddfStar0⟩
  have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ1.symm
  have hlam : 0 < lam := by
    dsimp [lam]
    rw [generalLambdaFromSlope_def]
    exact Real.rpow_pos_of_pos hLd (1 / (1 - δ))
  have hf_cd : ContDiff ℝ 3 f := generalScaleInverse_contDiff lam δ hfStar_cd
  have hddf0 : iteratedDeriv 2 f 0 = lam ^ (2 * δ - 1) * p := by
    dsimp [f]
    rw [generalScaleInverse_iteratedDeriv_two hlam hfStar_cd 0, mul_zero, hddfStar0]
  have hf_ode_pos : ∀ η : ℝ, 0 < η →
      iteratedDeriv 3 f η = φ η (f η) (deriv f η) (iteratedDeriv 2 f η) := by
    intro η hη
    have hηStar : 0 < lam ^ δ * η := mul_pos (Real.rpow_pos_of_pos hlam δ) hη
    have hstar_eq := hfStar_ode (lam ^ δ * η) (le_of_lt hηStar)
    have hf_rel : fStar (lam ^ δ * η) = lam * f η := by
      dsimp [f]
      rw [generalScaleInverse_def, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    have hdf_rel : deriv fStar (lam ^ δ * η) = lam ^ (1 - δ) * deriv f η := by
      dsimp [f]
      rw [generalScaleInverse_deriv hlam hfStar_cd η, ← mul_assoc, ← Real.rpow_add hlam]
      have hexp : 1 - δ + (δ - 1) = 0 := by ring
      rw [hexp, Real.rpow_zero, one_mul]
    have hddf_rel :
        iteratedDeriv 2 fStar (lam ^ δ * η) = lam ^ (1 - 2 * δ) * iteratedDeriv 2 f η := by
      dsimp [f]
      rw [generalScaleInverse_iteratedDeriv_two hlam hfStar_cd η, ← mul_assoc, ← Real.rpow_add hlam]
      have hexp : 1 - 2 * δ + (2 * δ - 1) = 0 := by ring
      rw [hexp, Real.rpow_zero, one_mul]
    rw [isScalingInvariantRHS_def] at hφ
    have hφ_rel := hφ lam η (f η) (deriv f η) (iteratedDeriv 2 f η) hlam hη
    dsimp [f]
    rw [generalScaleInverse_iteratedDeriv_three hlam hfStar_cd η, hstar_eq, hf_rel, hdf_rel,
      hddf_rel, hφ_rel, ← mul_assoc, ← Real.rpow_add hlam]
    have hexp : 3 * δ - 1 + (1 - 3 * δ) = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
  have hf_ode : ∀ η : ℝ, 0 ≤ η →
      iteratedDeriv 3 f η = φ η (f η) (deriv f η) (iteratedDeriv 2 f η) := by
    intro η hη
    rcases eq_or_lt_of_le hη with rfl | hpos
    · have hcont_lhs : ContinuousAt (iteratedDeriv 3 f) 0 :=
        (hf_cd.continuous_iteratedDeriv 3 le_rfl).continuousAt
      have hev : iteratedDeriv 3 f =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
          fun t ↦ φ t (f t) (deriv f t) (iteratedDeriv 2 f t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hf_ode_pos t ht
      exact tendsto_nhds_unique
        (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcont_φ.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · exact hf_ode_pos η hpos
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [generalScaleInverse_def, mul_zero, hfStar0, mul_zero]
  have hdf0 : deriv f 0 = 0 + 0 * iteratedDeriv 2 f 0 := by
    dsimp [f]
    rw [generalScaleInverse_deriv hlam hfStar_cd 0, mul_zero, hdfStar0, mul_zero, zero_add,
      zero_mul]
  have htend : Tendsto (deriv f) atTop (nhds d) := by
    have hfun : deriv f = fun η ↦ lam ^ (δ - 1) * deriv fStar (lam ^ δ * η) := by
      ext η
      exact generalScaleInverse_deriv hlam hfStar_cd η
    rw [hfun]
    have hcomp : Tendsto (fun η ↦ deriv fStar (lam ^ δ * η)) atTop (nhds L) :=
      hL.comp (Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hlam δ) tendsto_id)
    have hlim : lam ^ (δ - 1) * L = d := by
      dsimp [lam]
      rw [generalLambdaFromSlope_def, ← Real.rpow_mul (le_of_lt hLd)]
      have hexp : 1 / (1 - δ) * (δ - 1) = -1 := by
        field_simp [h1δ]
        ring
      rw [hexp, Real.rpow_neg_one, inv_div]
      have hL_ne : L ≠ 0 := by
        intro hL0
        rw [hL0, zero_div] at hLd
        exact lt_irrefl 0 hLd
      field_simp [hd, hL_ne]
    simpa [hlim] using hcomp.const_mul (lam ^ (δ - 1))
  rw [isGeneralThirdOrderBVPSolution_def]
  exact ⟨⟨hf_cd, hf_ode, hf0, hdf0, htend⟩, hddf0⟩

/-- Counterexample showing that the printed formula `paperPrintedRHSFromReduced` in
Eq. (30) of `Fazio2019.tex` fails `IsScalingInvariantRHS (-1)` (for instance on
the constant reduced function `Φ ≡ 1` at `λ = 2, η = 1`). -/
theorem erratum_eq_condition_counterexample :
    ¬ IsScalingInvariantRHS (-1) (paperPrintedRHSFromReduced (-1) (fun _ _ _ ↦ (1 : ℝ))) := by
  rw [isScalingInvariantRHS_def]
  intro h
  have hspec := h 2 1 0 0 0 (by norm_num) (by norm_num)
  rw [paperPrintedRHSFromReduced_def, paperPrintedRHSFromReduced_def] at hspec
  norm_num at hspec

end GeneralSimilarityAnalysis

section NaMovingWallSlip

/-- Invariance of the general wall boundary conditions `f(0) = a`, `f'(0) = b + c f''(0)` under
Na's parameter transformation `(a*, b*, c*) = (λ a, λ^{1-δ} b, λ^δ c)` (Eq. (35)). -/
theorem na_boundary_condition_invariance {lam δ a b c : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) :
    let params := naScaledParams lam δ a b c
    let fStar := generalScaleForward lam δ f
    (fStar 0 = params.1 ∧ deriv fStar 0 = params.2.1 + params.2.2 * iteratedDeriv 2 fStar 0) ↔
      (f 0 = a ∧ deriv f 0 = b + c * iteratedDeriv 2 f 0) := by
  intro params fStar
  have hfStar0 : fStar 0 = lam * f 0 := by
    dsimp [fStar]
    rw [generalScaleForward_def, mul_zero]
  have hdfStar0 : deriv fStar 0 = lam ^ (1 - δ) * deriv f 0 := by
    dsimp [fStar]
    rw [generalScaleForward_deriv hlam hf 0, mul_zero]
  have hddfStar0 : iteratedDeriv 2 fStar 0 = lam ^ (1 - 2 * δ) * iteratedDeriv 2 f 0 := by
    dsimp [fStar]
    rw [generalScaleForward_iteratedDeriv_two hlam hf 0, mul_zero]
  have hp1 : params.1 = lam * a := by
    dsimp [params]
    rw [naScaledParams_def]
  have hp21 : params.2.1 = lam ^ (1 - δ) * b := by
    dsimp [params]
    rw [naScaledParams_def]
  have hp22 : params.2.2 = lam ^ δ * c := by
    dsimp [params]
    rw [naScaledParams_def]
  rw [hfStar0, hdfStar0, hddfStar0, hp1, hp21, hp22]
  have hpow_comb :
      lam ^ (1 - δ) * b + lam ^ δ * c * (lam ^ (1 - 2 * δ) * iteratedDeriv 2 f 0) =
        lam ^ (1 - δ) * (b + c * iteratedDeriv 2 f 0) := by
    have hmul :
        lam ^ δ * c * (lam ^ (1 - 2 * δ) * iteratedDeriv 2 f 0) =
          (lam ^ δ * lam ^ (1 - 2 * δ)) * (c * iteratedDeriv 2 f 0) := by ring
    rw [hmul, ← Real.rpow_add hlam]
    have hexp : δ + (1 - 2 * δ) = 1 - δ := by ring
    rw [hexp]
    ring
  rw [hpow_comb]
  have hlam1δ_ne : (lam ^ (1 - δ)) ≠ 0 := (Real.rpow_pos_of_pos hlam (1 - δ)).ne'
  exact and_congr (mul_right_inj' hlam.ne') (mul_right_inj' hlam1δ_ne)

private lemma blasiusODE_scaleInverse {c₀ lam : ℝ} (hlam : 0 < lam) {fStar : ℝ → ℝ}
    (hfStar_cd : ContDiff ℝ 3 fStar) (hode : IsBlasiusODE c₀ fStar) :
    IsBlasiusODE c₀ (generalScaleInverse lam (-1) fStar) := by
  rw [isBlasiusODE_def] at hode ⊢
  intro η hη
  have hηStar : 0 ≤ lam ^ (-1 : ℝ) * η := mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) _) hη
  have hstar := hode (lam ^ (-1 : ℝ) * η) hηStar
  rw [generalScaleInverse_iteratedDeriv_three hlam hfStar_cd η,
    generalScaleInverse_def,
    generalScaleInverse_iteratedDeriv_two hlam hfStar_cd η]
  have hexp3 : 3 * (-1 : ℝ) - 1 = -4 := by ring
  have hexp2 : 2 * (-1 : ℝ) - 1 = -3 := by ring
  rw [hexp3, hexp2]
  have hterm :
      c₀ * (lam⁻¹ * fStar (lam ^ (-1 : ℝ) * η)) *
          (lam ^ (-3 : ℝ) * iteratedDeriv 2 fStar (lam ^ (-1 : ℝ) * η)) =
        lam ^ (-4 : ℝ) * (c₀ * fStar (lam ^ (-1 : ℝ) * η) *
          iteratedDeriv 2 fStar (lam ^ (-1 : ℝ) * η)) := by
    have hmul :
        c₀ * (lam⁻¹ * fStar (lam ^ (-1 : ℝ) * η)) *
            (lam ^ (-3 : ℝ) * iteratedDeriv 2 fStar (lam ^ (-1 : ℝ) * η)) =
          (lam⁻¹ * lam ^ (-3 : ℝ)) * (c₀ * fStar (lam ^ (-1 : ℝ) * η) *
            iteratedDeriv 2 fStar (lam ^ (-1 : ℝ) * η)) := by ring
    rw [hmul, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
    norm_num
  rw [hterm, ← mul_add, hstar, mul_zero]

private lemma tendsto_deriv_scaleInverse_blasius {lam L : ℝ} (hlam : 0 < lam)
    {fStar : ℝ → ℝ} (hfStar_cd : ContDiff ℝ 3 fStar)
    (hL : Tendsto (deriv fStar) atTop (nhds L)) :
    Tendsto (deriv (generalScaleInverse lam (-1) fStar)) atTop (nhds (lam ^ (-2 : ℝ) * L)) := by
  have hfun : deriv (generalScaleInverse lam (-1) fStar) =
      fun η ↦ lam ^ (-2 : ℝ) * deriv fStar (lam ^ (-1 : ℝ) * η) := by
    ext η
    rw [generalScaleInverse_deriv hlam hfStar_cd η]
    norm_num
  rw [hfun]
  have hcomp : Tendsto (fun η ↦ deriv fStar (lam ^ (-1 : ℝ) * η)) atTop (nhds L) :=
    hL.comp (Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hlam (-1 : ℝ)) tendsto_id)
  exact hcomp.const_mul (lam ^ (-2 : ℝ))

/-- Non-iterative transformation method for the moving-wall Blasius problem (Eqs. (36)–(40)):
solving the auxiliary IVP with `(f*)'(0) = b*` and `(f*)''(0) = p` yields a moving-wall BVP
solution for `b = λ^{-2} b*` with `λ = (L + b*)^{1/2}`, `f''(0) = λ^{-3} p`, and
`1 - b = L / (L + b*)`. -/
theorem moving_wall_noniterative_bvp_from_ivp {bStar p L : ℝ} {fStar : ℝ → ℝ}
    (hivp : IsMovingWallAuxiliaryIVPSolution bStar p fStar)
    (hL : Tendsto (deriv fStar) atTop (nhds L)) (hLb : 0 < L + bStar) :
    let lam := movingWallLambda L bStar
    let b := lam ^ (-2 : ℝ) * bStar
    let f := generalScaleInverse lam (-1) fStar
    IsMovingWallBVPSolution b f ∧
      iteratedDeriv 2 f 0 = lam ^ (-3 : ℝ) * p ∧
      1 - b = L / (L + bStar) := by
  intro lam b f
  rw [isMovingWallAuxiliaryIVPSolution_def] at hivp
  rcases hivp with ⟨hfStar_cd, hfStar_ode, hfStar0, hdfStar0, hddfStar0⟩
  have hlam : 0 < lam := by
    dsimp [lam]
    rw [movingWallLambda_def]
    exact Real.rpow_pos_of_pos hLb (1 / 2 : ℝ)
  have hlam2 : lam ^ (2 : ℝ) = L + bStar := by
    dsimp [lam]
    rw [movingWallLambda_def, ← Real.rpow_mul (le_of_lt hLb)]
    norm_num
  have hlam_m2 : lam ^ (-2 : ℝ) = (L + bStar)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hlam), hlam2]
  have hb_val : b = bStar / (L + bStar) := by
    dsimp [b]
    rw [hlam_m2, div_eq_inv_mul]
  have h1b : 1 - b = L / (L + bStar) := by
    rw [hb_val]
    have hne : L + bStar ≠ 0 := hLb.ne'
    field_simp [hne]
    ring
  have hf_cd : ContDiff ℝ 3 f := generalScaleInverse_contDiff lam (-1) hfStar_cd
  have hf_ode : IsBlasiusODE (1 / 2) f := blasiusODE_scaleInverse hlam hfStar_cd hfStar_ode
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [generalScaleInverse_def, mul_zero, hfStar0, mul_zero]
  have hdf0 : deriv f 0 = b := by
    dsimp [f, b]
    rw [generalScaleInverse_deriv hlam hfStar_cd 0, mul_zero, hdfStar0]
    norm_num
  have hddf0 : iteratedDeriv 2 f 0 = lam ^ (-3 : ℝ) * p := by
    dsimp [f]
    rw [generalScaleInverse_iteratedDeriv_two hlam hfStar_cd 0, mul_zero, hddfStar0]
    norm_num
  have htend : Tendsto (deriv f) atTop (nhds (1 - b)) := by
    have hlim : lam ^ (-2 : ℝ) * L = 1 - b := by
      rw [hlam_m2, h1b, div_eq_inv_mul]
    convert tendsto_deriv_scaleInverse_blasius hlam hfStar_cd hL using 2
    exact hlim.symm
  rw [isMovingWallBVPSolution_def]
  exact ⟨⟨hf_cd, hf_ode, hf0, hdf0, htend⟩, hddf0, h1b⟩

/-- Sakiadis specialization (`b = 1`, `d = 1 - b = 0`): when `L = 0` and `0 < bStar`, the
moving-wall scaling produces `b = 1` and `1 - b = 0` (Section 6.1). -/
theorem sakiadis_case_of_zero_asymptotic_slope {bStar : ℝ} (hbStar : 0 < bStar) :
    let lam := movingWallLambda 0 bStar
    let b := lam ^ (-2 : ℝ) * bStar
    b = 1 ∧ 1 - b = 0 := by
  intro lam b
  have hlam : 0 < lam := by
    dsimp [lam]
    rw [movingWallLambda_def, zero_add]
    exact Real.rpow_pos_of_pos hbStar (1 / 2 : ℝ)
  have hlam2 : lam ^ (2 : ℝ) = bStar := by
    dsimp [lam]
    rw [movingWallLambda_def, zero_add, ← Real.rpow_mul (le_of_lt hbStar)]
    norm_num
  have hb1 : b = 1 := by
    dsimp [b]
    rw [Real.rpow_neg (le_of_lt hlam), hlam2, inv_mul_cancel₀ hbStar.ne']
  exact ⟨hb1, sub_eq_zero.mpr hb1.symm⟩

/-- Non-iterative transformation method for the Blasius problem with slip flow boundary condition
(Eqs. (42) and (44), Section 6.2): solving the auxiliary IVP with `(f*)'(0) = c*` and
`(f*)''(0) = 1` gives `λ = L^{1/2}` (`0 < L`), `c = λ c*`, `f'(0) = λ^{-2} c*`, and
`f''(0) = λ^{-3}`. -/
theorem slip_flow_noniterative_bvp_from_ivp {cStar L : ℝ} {fStar : ℝ → ℝ}
    (hivp : IsSlipFlowAuxiliaryIVPSolution cStar fStar)
    (hL : Tendsto (deriv fStar) atTop (nhds L)) (hLpos : 0 < L) :
    let lam := L ^ (1 / 2 : ℝ)
    let c := lam * cStar
    let f := generalScaleInverse lam (-1) fStar
    IsSlipFlowBVPSolution c f ∧
      deriv f 0 = lam ^ (-2 : ℝ) * cStar ∧
      iteratedDeriv 2 f 0 = lam ^ (-3 : ℝ) := by
  intro lam c f
  rw [isSlipFlowAuxiliaryIVPSolution_def] at hivp
  rcases hivp with ⟨hfStar_cd, hfStar_ode, hfStar0, hdfStar0, hddfStar0⟩
  have hlam : 0 < lam := Real.rpow_pos_of_pos hLpos (1 / 2 : ℝ)
  have hlam2 : lam ^ (2 : ℝ) = L := by
    dsimp [lam]
    rw [← Real.rpow_mul (le_of_lt hLpos)]
    norm_num
  have hlam_m2 : lam ^ (-2 : ℝ) = L⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hlam), hlam2]
  have hf_cd : ContDiff ℝ 3 f := generalScaleInverse_contDiff lam (-1) hfStar_cd
  have hf_ode : IsBlasiusODE (1 / 2) f := blasiusODE_scaleInverse hlam hfStar_cd hfStar_ode
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [generalScaleInverse_def, mul_zero, hfStar0, mul_zero]
  have hdf0 : deriv f 0 = lam ^ (-2 : ℝ) * cStar := by
    dsimp [f]
    rw [generalScaleInverse_deriv hlam hfStar_cd 0, mul_zero, hdfStar0]
    norm_num
  have hddf0 : iteratedDeriv 2 f 0 = lam ^ (-3 : ℝ) := by
    dsimp [f]
    rw [generalScaleInverse_iteratedDeriv_two hlam hfStar_cd 0, mul_zero, hddfStar0, mul_one]
    norm_num
  have hslip_bc : deriv f 0 = c * iteratedDeriv 2 f 0 := by
    rw [hdf0, hddf0]
    dsimp [c]
    have hmul : lam * cStar * lam ^ (-3 : ℝ) = (lam * lam ^ (-3 : ℝ)) * cStar := by ring
    rw [hmul, mul_rpow_self hlam]
    norm_num
  have htend : Tendsto (deriv f) atTop (nhds 1) := by
    have hlim : lam ^ (-2 : ℝ) * L = 1 := by
      rw [hlam_m2, inv_mul_cancel₀ hLpos.ne']
    convert tendsto_deriv_scaleInverse_blasius hlam hfStar_cd hL using 2
    exact hlim.symm
  rw [isSlipFlowBVPSolution_def]
  exact ⟨⟨hf_cd, hf_ode, hf0, hslip_bc, htend⟩, hdf0, hddf0⟩

/-- Counterexample showing that Section 6.2 (`Fazio2019.tex`, line 677) misreferences Eq. (16)
(`λ = L^{-3/2}`) instead of `λ = L^{1/2}` under the `δ = -1` scaling group Eq. (44): at `L = 4`,
using `lam₁₆ = toepferLambdaFromSlope 4 = 4^{-3/2}` yields rescaled asymptotic slope
`lam₁₆^{-2} L = 256 ≠ 1`, whereas `lam = 4^{1/2}` yields `lam^{-2} L = 1`. -/
theorem slip_flow_lambda_ref_counterexample :
    (toepferLambdaFromSlope 4) ^ (-2 : ℝ) * 4 = 256 ∧
      (toepferLambdaFromSlope 4) ^ (-2 : ℝ) * 4 ≠ 1 ∧
      ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ (-2 : ℝ) * 4 = 1 := by
  have h1 : (toepferLambdaFromSlope 4) ^ (-2 : ℝ) * 4 = 256 := by
    rw [toepferLambdaFromSlope_def, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have h2 : ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ (-2 : ℝ) * 4 = 1 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  exact ⟨h1, by linarith, h2⟩

end NaMovingWallSlip

section SurfaceGasification

/-- Non-iterative transformation method for the surface gasification Blasius problem
(Eqs. (45)–(49), Section 7): solving the auxiliary IVP with `f*(0) = -s*`,
`(f*)'(0) = 0`, and `(f*)''(0) = 1` yields `λ = L^{1/2}` (`0 < L`), `s = λ^2 s*`,
`f(0) = -λ^{-1} s*`, and `f''(0) = λ^{-3}`. -/
theorem surface_gasification_noniterative_bvp_from_ivp {sStar L : ℝ} {fStar : ℝ → ℝ}
    (hivp : IsSurfaceGasificationAuxiliaryIVPSolution sStar fStar)
    (hL : Tendsto (deriv fStar) atTop (nhds L)) (hLpos : 0 < L) :
    let lam := L ^ (1 / 2 : ℝ)
    let s := lam ^ (2 : ℝ) * sStar
    let f := generalScaleInverse lam (-1) fStar
    IsSurfaceGasificationBVPSolution s f ∧
      f 0 = -lam ^ (-1 : ℝ) * sStar ∧
      iteratedDeriv 2 f 0 = lam ^ (-3 : ℝ) := by
  intro lam s f
  rw [isSurfaceGasificationAuxiliaryIVPSolution_def] at hivp
  rcases hivp with ⟨hfStar_cd, hfStar_ode, hfStar0, hdfStar0, hddfStar0⟩
  have hlam : 0 < lam := Real.rpow_pos_of_pos hLpos (1 / 2 : ℝ)
  have hlam2 : lam ^ (2 : ℝ) = L := by
    dsimp [lam]
    rw [← Real.rpow_mul (le_of_lt hLpos)]
    norm_num
  have hlam_m2 : lam ^ (-2 : ℝ) = L⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hlam), hlam2]
  have hf_cd : ContDiff ℝ 3 f := generalScaleInverse_contDiff lam (-1) hfStar_cd
  have hf_ode : IsBlasiusODE 1 f := blasiusODE_scaleInverse hlam hfStar_cd hfStar_ode
  have hf0 : f 0 = -lam ^ (-1 : ℝ) * sStar := by
    dsimp [f]
    rw [generalScaleInverse_def, mul_zero, hfStar0, Real.rpow_neg_one]
    ring
  have hdf0 : deriv f 0 = 0 := by
    dsimp [f]
    rw [generalScaleInverse_deriv hlam hfStar_cd 0, mul_zero, hdfStar0, mul_zero]
  have hddf0 : iteratedDeriv 2 f 0 = lam ^ (-3 : ℝ) := by
    dsimp [f]
    rw [generalScaleInverse_iteratedDeriv_two hlam hfStar_cd 0, mul_zero, hddfStar0, mul_one]
    norm_num
  have hgas_bc : f 0 = -s * iteratedDeriv 2 f 0 := by
    rw [hf0, hddf0]
    dsimp [s]
    have hmul :
        -(lam ^ (2 : ℝ) * sStar) * lam ^ (-3 : ℝ) =
          -(lam ^ (2 : ℝ) * lam ^ (-3 : ℝ)) * sStar := by ring
    rw [hmul, ← Real.rpow_add hlam]
    norm_num
  have htend : Tendsto (deriv f) atTop (nhds 1) := by
    have hlim : lam ^ (-2 : ℝ) * L = 1 := by
      rw [hlam_m2, inv_mul_cancel₀ hLpos.ne']
    convert tendsto_deriv_scaleInverse_blasius hlam hfStar_cd hL using 2
    exact hlim.symm
  rw [isSurfaceGasificationBVPSolution_def]
  exact ⟨⟨hf_cd, hf_ode, hgas_bc, hdf0, htend⟩, hf0, hddf0⟩

/-- Counterexample showing that for `s* = 1`, `λ = 2`, and `f*(0) = -s*`, the exact rescaled
initial condition `f(0) = λ^{-1} f*(0) = -λ^{-1} s* = -1/2` satisfies `f(0) = -s f''(0)` and
differs from the printed formula `λ^{-2} s* = 1/4` in Eq. (49). -/
theorem erratum_eq_MICs_gas_counterexample {fStar : ℝ → ℝ} (hf0 : fStar 0 = -(1 : ℝ)) :
    generalScaleInverse 2 (-1) fStar 0 = -(1 / 2 : ℝ) ∧
      generalScaleInverse 2 (-1) fStar 0 ≠ (2 : ℝ) ^ (-2 : ℝ) * (1 : ℝ) ∧
      -((2 : ℝ) ^ (2 : ℝ) * (1 : ℝ)) * ((2 : ℝ) ^ (-3 : ℝ)) = -(1 / 2 : ℝ) := by
  have hval : generalScaleInverse 2 (-1) fStar 0 = -(1 / 2 : ℝ) := by
    rw [generalScaleInverse_def, mul_zero, hf0]
    norm_num
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    norm_num
  · norm_num

end SurfaceGasification

section FalknerSkanImpossibility

private lemma rpow_inj_of_pos_of_ne_one {lam x y : ℝ}
    (hpos : 0 < lam) (hne : lam ≠ 1) (heq : lam ^ x = lam ^ y) : x = y := by
  rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos] at heq
  have hmul : Real.log lam * x = Real.log lam * y := Real.exp_injective heq
  have hlog : Real.log lam ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · linarith
    · exact hne h
    · linarith
  exact mul_left_cancel₀ hlog hmul

private def cubicPoly (c₀ c₁ c₂ c₃ η : ℝ) : ℝ :=
  c₀ + c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3

private lemma cubicPoly_props (c₀ c₁ c₂ c₃ : ℝ) :
    ContDiff ℝ 3 (cubicPoly c₀ c₁ c₂ c₃) ∧
      cubicPoly c₀ c₁ c₂ c₃ 0 = c₀ ∧
      deriv (cubicPoly c₀ c₁ c₂ c₃) 0 = c₁ ∧
      iteratedDeriv 2 (cubicPoly c₀ c₁ c₂ c₃) 0 = 2 * c₂ ∧
      iteratedDeriv 3 (cubicPoly c₀ c₁ c₂ c₃) 0 = 6 * c₃ := by
  have hd1 : ∀ η, deriv (cubicPoly c₀ c₁ c₂ c₃) η = c₁ + 2 * c₂ * η + 3 * c₃ * η ^ 2 := by
    intro η
    have h : HasDerivAt (cubicPoly c₀ c₁ c₂ c₃)
        (((0 + c₁ * 1) + c₂ * (2 * η ^ 1)) + c₃ * (3 * η ^ 2)) η :=
      (((hasDerivAt_const η c₀).add ((hasDerivAt_id η).const_mul c₁)).add
        ((hasDerivAt_pow 2 η).const_mul c₂)).add ((hasDerivAt_pow 3 η).const_mul c₃)
    rw [h.deriv]
    ring
  have hd2 : ∀ η, iteratedDeriv 2 (cubicPoly c₀ c₁ c₂ c₃) η = 2 * c₂ + 6 * c₃ * η := by
    intro η
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    have h : HasDerivAt (fun t : ℝ ↦ c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2)
        ((0 + 2 * c₂ * 1) + 3 * c₃ * (2 * η ^ 1)) η :=
      ((hasDerivAt_const η c₁).add ((hasDerivAt_id η).const_mul (2 * c₂))).add
        ((hasDerivAt_pow 2 η).const_mul (3 * c₃))
    rw [h.deriv]
    ring
  have hd3 : iteratedDeriv 3 (cubicPoly c₀ c₁ c₂ c₃) 0 = 6 * c₃ := by
    rw [iteratedDeriv_succ, funext hd2]
    have h : HasDerivAt (fun t : ℝ ↦ 2 * c₂ + 6 * c₃ * t) (0 + 6 * c₃ * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (2 * c₂)).add ((hasDerivAt_id 0).const_mul (6 * c₃))
    rw [h.deriv]
    ring
  refine ⟨(((contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul (contDiff_id.pow 3))),
    by simp [cubicPoly], ?_, ?_, hd3⟩
  · rw [hd1]; ring
  · rw [hd2]; ring

/-- The linear scaling-invariance exponent system `α₂ - 3 α₁ = 2 (α₂ - α₁) = α₃ = α₃ + 2 (α₂ - α₁)`
(Eq. (52)) for the Falkner–Skan equation has the unique solution `α₁ = α₂ = α₃ = 0`. -/
theorem falkner_skan_exponent_system_unique_zero (α₁ α₂ α₃ : ℝ) :
    IsFalknerSkanExponentInvariant α₁ α₂ α₃ ↔ α₁ = 0 ∧ α₂ = 0 ∧ α₃ = 0 := by
  rw [isFalknerSkanExponentInvariant_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Exact scaling law for the Falkner–Skan differential-equation residual under the extended
scaling group `η* = λ^{α₁} η`, `f* = λ^{α₂} f`, `P* = λ^{α₃} P` (Eqs. (50)–(51)) for arbitrary
exponents `α₁, α₂, α₃ ∈ ℝ`, exhibiting the four scaling powers in Eq. (52). -/
theorem falkner_skan_residual_scaling {α₁ α₂ α₃ lam P : ℝ} (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (ηStar : ℝ) :
    let fStar : ℝ → ℝ := fun t ↦ lam ^ α₂ * f (lam ^ (-α₁) * t)
    let PStar : ℝ := lam ^ α₃ * P
    let η : ℝ := lam ^ (-α₁) * ηStar
    iteratedDeriv 3 fStar ηStar + fStar ηStar * iteratedDeriv 2 fStar ηStar +
        PStar * (1 - (deriv fStar ηStar) ^ 2) =
      lam ^ (α₂ - 3 * α₁) * iteratedDeriv 3 f η +
        lam ^ (2 * (α₂ - α₁)) * (f η * iteratedDeriv 2 f η) +
        lam ^ α₃ * P -
        lam ^ (α₃ + 2 * (α₂ - α₁)) * (P * (deriv f η) ^ 2) := by
  intro fStar PStar η
  have hd1 : deriv fStar ηStar = lam ^ (α₂ - α₁) * deriv f η := by
    dsimp [fStar, η]
    rw [← iteratedDeriv_one,
      iteratedDeriv_affine_scale (lam ^ α₂) (lam ^ (-α₁)) hf (by decide) ηStar,
      iteratedDeriv_one, pow_one, ← Real.rpow_add hlam, sub_eq_add_neg]
  have hd2 : iteratedDeriv 2 fStar ηStar = lam ^ (α₂ - 2 * α₁) * iteratedDeriv 2 f η := by
    dsimp [fStar, η]
    rw [iteratedDeriv_affine_scale (lam ^ α₂) (lam ^ (-α₁)) hf (by decide) ηStar,
      rpow_mul_natCast_eq hlam 2, ← Real.rpow_add hlam]
    congr 1
    push_cast
    ring_nf
  have hd3 : iteratedDeriv 3 fStar ηStar = lam ^ (α₂ - 3 * α₁) * iteratedDeriv 3 f η := by
    dsimp [fStar, η]
    rw [iteratedDeriv_affine_scale (lam ^ α₂) (lam ^ (-α₁)) hf le_rfl ηStar,
      rpow_mul_natCast_eq hlam 3, ← Real.rpow_add hlam]
    congr 1
    push_cast
    ring_nf
  have hquad :
      fStar ηStar * iteratedDeriv 2 fStar ηStar =
        lam ^ (2 * (α₂ - α₁)) * (f η * iteratedDeriv 2 f η) := by
    dsimp [fStar, η]
    rw [hd2]
    have hmul :
        lam ^ α₂ * f η * (lam ^ (α₂ - 2 * α₁) * iteratedDeriv 2 f η) =
          (lam ^ α₂ * lam ^ (α₂ - 2 * α₁)) * (f η * iteratedDeriv 2 f η) := by ring
    rw [hmul, ← Real.rpow_add hlam]
    have hexp : α₂ + (α₂ - 2 * α₁) = 2 * (α₂ - α₁) := by ring
    rw [hexp]
  have hPquad :
      PStar * (deriv fStar ηStar) ^ 2 =
        lam ^ (α₃ + 2 * (α₂ - α₁)) * (P * (deriv f η) ^ 2) := by
    dsimp [PStar]
    rw [hd1, mul_pow, rpow_mul_natCast_eq hlam 2]
    have hmul :
        lam ^ α₃ * P * (lam ^ ((2 : ℕ) * (α₂ - α₁)) * (deriv f η) ^ 2) =
          (lam ^ α₃ * lam ^ ((2 : ℕ) * (α₂ - α₁))) * (P * (deriv f η) ^ 2) := by ring
    rw [hmul, ← Real.rpow_add hlam]
    have hexp : α₃ + ((2 : ℕ) : ℝ) * (α₂ - α₁) = α₃ + 2 * (α₂ - α₁) := by
      push_cast
      ring
    rw [hexp]
  rw [hd3, hquad, mul_sub PStar, mul_one PStar, hPquad]
  dsimp [PStar]
  ring

/-- Scaling invariance of the Falkner–Skan governing differential equation (Eq. (50)) under the
extended scaling group Eq. (51) holds if and only if the exponents satisfy the linear system
Eq. (52) (`IsFalknerSkanExponentInvariant α₁ α₂ α₃`). -/
theorem falkner_skan_ode_scaling_invariance (α₁ α₂ α₃ : ℝ) :
    (∀ (lam : ℝ), 0 < lam → ∀ (P : ℝ) (f : ℝ → ℝ), ContDiff ℝ 3 f →
      ∀ (η : ℝ), 0 ≤ η →
        iteratedDeriv 3 f η + f η * iteratedDeriv 2 f η + P * (1 - (deriv f η) ^ 2) = 0 →
        let fStar : ℝ → ℝ := fun t ↦ lam ^ α₂ * f (lam ^ (-α₁) * t)
        let PStar : ℝ := lam ^ α₃ * P
        iteratedDeriv 3 fStar (lam ^ α₁ * η) +
          fStar (lam ^ α₁ * η) * iteratedDeriv 2 fStar (lam ^ α₁ * η) +
          PStar * (1 - (deriv fStar (lam ^ α₁ * η)) ^ 2) = 0) ↔
      IsFalknerSkanExponentInvariant α₁ α₂ α₃ := by
  constructor
  · intro hode
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h2ne : (2 : ℝ) ≠ 1 := by norm_num
    have htest : ∀ c₀ c₁ c₂ c₃ P : ℝ,
        6 * c₃ + c₀ * (2 * c₂) + P * (1 - c₁ ^ 2) = 0 →
        (2 : ℝ) ^ (α₂ - 3 * α₁) * (6 * c₃) +
          (2 : ℝ) ^ (2 * (α₂ - α₁)) * (c₀ * (2 * c₂)) +
          (2 : ℝ) ^ α₃ * P -
          (2 : ℝ) ^ (α₃ + 2 * (α₂ - α₁)) * (P * c₁ ^ 2) = 0 := by
      intro c₀ c₁ c₂ c₃ P heq
      obtain ⟨hcd, h0, hd1, hd2, hd3⟩ := cubicPoly_props c₀ c₁ c₂ c₃
      have hres := hode 2 h2pos P (cubicPoly c₀ c₁ c₂ c₃) hcd 0 le_rfl
        (by rw [h0, hd1, hd2, hd3]; exact heq)
      have hscal := falkner_skan_residual_scaling (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
        (P := P) h2pos hcd 0
      dsimp only at hres hscal
      simp only [mul_zero] at hres hscal
      rw [hscal, h0, hd1, hd2, hd3] at hres
      exact hres
    have heq_34 : α₃ = α₃ + 2 * (α₂ - α₁) := by
      have hres := htest 0 1 0 0 1 (by ring)
      exact rpow_inj_of_pos_of_ne_one h2pos h2ne (by linarith)
    have heq_13 : α₂ - 3 * α₁ = α₃ := by
      have hres := htest 0 0 0 (-(1 / 6)) 1 (by ring)
      exact rpow_inj_of_pos_of_ne_one h2pos h2ne (by linarith)
    have heq_12 : α₂ - 3 * α₁ = 2 * (α₂ - α₁) := by
      have hres := htest 1 0 (1 / 2) (-(1 / 6)) 0 (by ring)
      exact rpow_inj_of_pos_of_ne_one h2pos h2ne (by linarith)
    rw [isFalknerSkanExponentInvariant_def]
    exact ⟨heq_12, by linarith, heq_34⟩
  · intro hinv lam hlam P f hf η _ hη_ode
    rw [isFalknerSkanExponentInvariant_def] at hinv
    rcases hinv with ⟨h12, h23, h34⟩
    have hscal := falkner_skan_residual_scaling (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
      (P := P) hlam hf (lam ^ α₁ * η)
    have hη_cancel : lam ^ (-α₁) * (lam ^ α₁ * η) = η := by
      rw [← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul]
    dsimp only at hscal ⊢
    rw [hη_cancel] at hscal ⊢
    rw [hscal, ← h34, ← h23, ← h12]
    calc
      lam ^ (α₂ - 3 * α₁) * iteratedDeriv 3 f η +
          lam ^ (α₂ - 3 * α₁) * (f η * iteratedDeriv 2 f η) +
          lam ^ (α₂ - 3 * α₁) * P -
          lam ^ (α₂ - 3 * α₁) * (P * (deriv f η) ^ 2)
        = lam ^ (α₂ - 3 * α₁) *
            (iteratedDeriv 3 f η + f η * iteratedDeriv 2 f η +
              P * (1 - (deriv f η) ^ 2)) := by ring
      _ = 0 := by rw [hη_ode, mul_zero]

/-- Impossibility of a nontrivial scaling group for the Falkner–Skan governing ODE (Eqs. (50)–(52)):
scaling invariance under Eq. (51) holds if and only if `α₁ = α₂ = α₃ = 0`. -/
theorem falkner_skan_ode_scaling_invariance_iff_zero (α₁ α₂ α₃ : ℝ) :
    (∀ (lam : ℝ), 0 < lam → ∀ (P : ℝ) (f : ℝ → ℝ), ContDiff ℝ 3 f →
      ∀ (η : ℝ), 0 ≤ η →
        iteratedDeriv 3 f η + f η * iteratedDeriv 2 f η + P * (1 - (deriv f η) ^ 2) = 0 →
        let fStar : ℝ → ℝ := fun t ↦ lam ^ α₂ * f (lam ^ (-α₁) * t)
        let PStar : ℝ := lam ^ α₃ * P
        iteratedDeriv 3 fStar (lam ^ α₁ * η) +
          fStar (lam ^ α₁ * η) * iteratedDeriv 2 fStar (lam ^ α₁ * η) +
          PStar * (1 - (deriv fStar (lam ^ α₁ * η)) ^ 2) = 0) ↔
      (α₁ = 0 ∧ α₂ = 0 ∧ α₃ = 0) :=
  (falkner_skan_ode_scaling_invariance α₁ α₂ α₃).trans
    (falkner_skan_exponent_system_unique_zero α₁ α₂ α₃)

/-- Impossibility of a nontrivial scaling transformation on any Falkner–Skan BVP solution with
`P ≠ 0` and a point `η₀ ≥ 0` where `f(η₀) f''(η₀) ≠ 0` (Eqs. (50)–(52)): if the rescaled pair
`(f*, P*)` under Eq. (51) at some `λ > 0`, `λ ≠ 1` also solves `IsFalknerSkanBVPSolution`, then
`IsFalknerSkanExponentInvariant α₁ α₂ α₃` and `α₁ = α₂ = α₃ = 0`. -/
theorem falkner_skan_bvp_no_nontrivial_scaling {α₁ α₂ α₃ lam P η₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1) (hP : P ≠ 0) {f : ℝ → ℝ}
    (hf : IsFalknerSkanBVPSolution P f)
    (hη₀ : 0 ≤ η₀) (hf_nontriv : f η₀ * iteratedDeriv 2 f η₀ ≠ 0)
    (hfStar : IsFalknerSkanBVPSolution (lam ^ α₃ * P)
      (fun t ↦ lam ^ α₂ * f (lam ^ (-α₁) * t))) :
    IsFalknerSkanExponentInvariant α₁ α₂ α₃ ∧ α₁ = 0 ∧ α₂ = 0 ∧ α₃ = 0 := by
  rw [isFalknerSkanBVPSolution_def, isFalknerSkanODE_def] at hf hfStar
  obtain ⟨hf_cd, hf_ode, hf0, hdf0, hf_tend⟩ := hf
  obtain ⟨_, hfStar_ode, _, _, hfStar_tend⟩ := hfStar
  have hd_star : deriv (fun t ↦ lam ^ α₂ * f (lam ^ (-α₁) * t)) =
      fun t ↦ lam ^ (α₂ - α₁) * deriv f (lam ^ (-α₁) * t) := by
    ext t
    rw [← iteratedDeriv_one,
      iteratedDeriv_affine_scale (lam ^ α₂) (lam ^ (-α₁)) hf_cd (by decide) t,
      iteratedDeriv_one, pow_one, ← Real.rpow_add hlam_pos, sub_eq_add_neg]
  have hfStar_tend' : Tendsto (deriv (fun t ↦ lam ^ α₂ * f (lam ^ (-α₁) * t)))
      atTop (nhds (lam ^ (α₂ - α₁))) := by
    rw [hd_star]
    have hcomp : Tendsto (fun t ↦ deriv f (lam ^ (-α₁) * t)) atTop (nhds 1) :=
      hf_tend.comp (Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hlam_pos (-α₁)) tendsto_id)
    simpa using hcomp.const_mul (lam ^ (α₂ - α₁))
  have hpow12 : lam ^ (α₂ - α₁) = 1 := tendsto_nhds_unique hfStar_tend' hfStar_tend
  have ha12 : α₂ = α₁ := by
    have h0 : α₂ - α₁ = 0 :=
      rpow_inj_of_pos_of_ne_one hlam_pos hlam_ne (by simpa using hpow12)
    linarith
  have hf_ode0 := hf_ode 0 le_rfl
  rw [hf0, hdf0] at hf_ode0
  have hddd0 : iteratedDeriv 3 f 0 = -P := by linarith
  have hscal0 := falkner_skan_residual_scaling (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    (P := P) hlam_pos hf_cd 0
  have hodeStar0 := hfStar_ode 0 le_rfl
  dsimp only at hscal0
  simp only [mul_zero, hf0, hdf0, hddd0] at hscal0 hodeStar0
  have hpow13 : lam ^ (α₂ - 3 * α₁) = lam ^ α₃ := by
    have hdiff : (lam ^ α₃ - lam ^ (α₂ - 3 * α₁)) * P = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h0 | hP0
    · linarith
    · exact absurd hP0 hP
  have ha13 : α₂ - 3 * α₁ = α₃ := rpow_inj_of_pos_of_ne_one hlam_pos hlam_ne hpow13
  have hηStar₀ : 0 ≤ lam ^ α₁ * η₀ :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hlam_pos) _) hη₀
  have hodeStar_η₀ := hfStar_ode (lam ^ α₁ * η₀) hηStar₀
  have hscal_η₀ := falkner_skan_residual_scaling (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    (P := P) hlam_pos hf_cd (lam ^ α₁ * η₀)
  have hη₀_cancel : lam ^ (-α₁) * (lam ^ α₁ * η₀) = η₀ := by
    rw [← mul_assoc, ← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  dsimp only at hscal_η₀
  rw [hη₀_cancel] at hscal_η₀ hodeStar_η₀
  have hode_η₀ := hf_ode η₀ hη₀
  have hexp_eq1 : 2 * (α₂ - α₁) = 0 := by linarith
  rw [hexp_eq1, add_zero, Real.rpow_zero, one_mul, ha13] at hscal_η₀
  have hfactor : (1 - lam ^ α₃) * (f η₀ * iteratedDeriv 2 f η₀) = 0 := by
    have hsub : lam ^ α₃ * (iteratedDeriv 3 f η₀ + f η₀ * iteratedDeriv 2 f η₀ +
        P * (1 - (deriv f η₀) ^ 2)) = 0 := by rw [hode_η₀, mul_zero]
    linarith
  have hpow3 : lam ^ α₃ = 1 := by
    rcases mul_eq_zero.mp hfactor with h0 | hnt
    · linarith
    · exact absurd hnt hf_nontriv
  have ha3 : α₃ = 0 := rpow_inj_of_pos_of_ne_one hlam_pos hlam_ne (by simpa using hpow3)
  have hzero : α₁ = 0 ∧ α₂ = 0 ∧ α₃ = 0 := ⟨by linarith, by linarith, ha3⟩
  exact ⟨(falkner_skan_exponent_system_unique_zero α₁ α₂ α₃).mpr hzero, hzero⟩

end FalknerSkanImpossibility

end Papers.arxiv_2003_07730
