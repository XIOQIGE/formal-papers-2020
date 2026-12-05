module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Morrison, Yoshifumi Kimura, "A
   Hamiltonian description of finite-time singularity in Euler's fluid equations",
   arXiv:2011.10864 (v2), https://arxiv.org/abs/2011.10864. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10864.HamiltonianBracket
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PlanarHamiltonian.Quadrature

/-!
# Reduction to Quadrature, Exact Leray Solutions, and Near-Origin Analysis

Formalization of Sections 4.2, 4.3, and 4.4 of Morrison and Kimura (`arXiv:2011.10864v2`) under
standard Lean axioms: reduction of the inviscid MK system to scalar quadrature, exact finite-time
Leray blowup solutions at zero Hamiltonian for both `C₀ = 0` and `C₀ ≠ 0`, and near-origin
analysis of `u = δ ^ 2 / 2` with repaired difference derivative, uniqueness, equilibrium,
and Leray asymptotic scaling.
-/

public section
noncomputable section
namespace Papers.arxiv_2011_10864

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

/-! ### Reduction to quadrature -/
section Quadrature

private lemma sqrt_pi_mul_erf_eq {c x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.pi * x) * TauCeti.Real.erf (c * Real.sqrt x) =
      2 * c * x * Real.gaussianErfFactor (c ^ 2 * x) := by
  rw [Real.erf_eq_mul_gaussianErfFactor_sq, mul_pow, Real.sq_sqrt hx,
    Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; rw [Real.sq_sqrt hx]; ring
private lemma c₁_div_s_eq {α β₁ δ s H₀ : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hH : mkHamiltonian β₁ δ s = H₀) :
    c₁ α / s = c₁ α / δ * Real.exp (-δ ^ 2 * H₀ + β₁ - 1 / 2) := by
  conv_lhs => rw [(mkHamiltonian_eq_iff hδ hs).mp hH]
  rw [div_mul_eq_div_div, div_eq_mul_inv (c₁ α / δ), ← Real.exp_neg]; congr 2; ring
private lemma casimir_level_identity {α β₁ δ s κ H₀ : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hH : mkHamiltonian β₁ δ s = H₀) : c₂ α / 2 * κ - mkCasimir α β₁ δ s κ =
    2 * c₁ α * Real.exp (β₁ - 1 / 2) * δ * H₀ * Real.gaussianErfFactor (δ ^ 2 * H₀) +
      c₁ α / δ * Real.exp (-δ ^ 2 * H₀ + β₁ - 1 / 2) := by
  have hlog : Real.log (s / δ) + β₁ - 1 / 2 = δ ^ 2 * H₀ := by
    rw [mkHamiltonian_def, mkLambda_def, div_eq_iff (sq_pos_of_pos hδ).ne'] at hH; linarith
  rw [← c₁_div_s_eq hδ hs hH, mkCasimir_def, mkCasimirLambda_def, mkPoissonCoeffA_def, hlog]
  field_simp [hδ.ne', hs.ne']; ring
/-- Level-set Casimir relation Eq. (65) in terms of `TauCeti.Real.erf` for `0 ≤ H₀`. -/
theorem mkCasimir_eq_erf_of_hamiltonian {α β₁ δ s κ H₀ : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hH₀ : 0 ≤ H₀) (hH : mkHamiltonian β₁ δ s = H₀) :
    mkCasimir α β₁ δ s κ = c₂ α / 2 * κ - c₁ α * Real.exp (β₁ - 1 / 2) *
      Real.sqrt (Real.pi * H₀) * TauCeti.Real.erf (δ * Real.sqrt H₀) - c₁ α / s := by
  rw [mul_assoc (c₁ α * Real.exp (β₁ - 1 / 2)), sqrt_pi_mul_erf_eq hH₀]
  linarith [casimir_level_identity (α := α) (κ := κ) hδ hs hH, c₁_div_s_eq (α := α) hδ hs hH]
/-- Explicit Eq. (67) formula on a level set `(H, C) = (H₀, C₀)` for any `H₀ : ℝ`. -/
theorem mkCasimir_on_level_set {α β₁ δ s κ H₀ C₀ : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hH : mkHamiltonian β₁ δ s = H₀) (hC : mkCasimir α β₁ δ s κ = C₀) :
    c₂ α / 2 * κ = C₀ + 2 * c₁ α * Real.exp (β₁ - 1 / 2) * δ * H₀ *
      Real.gaussianErfFactor (δ ^ 2 * H₀) + c₁ α / δ * Real.exp (-δ ^ 2 * H₀ + β₁ - 1 / 2) := by
  linarith [casimir_level_identity (α := α) (κ := κ) hδ hs hH, hC]
/-- Error-function form of Eq. (67) for `0 ≤ H₀`. -/
theorem mkCasimir_on_level_set_erf {α β₁ δ s κ H₀ C₀ : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hH₀ : 0 ≤ H₀) (hH : mkHamiltonian β₁ δ s = H₀) (hC : mkCasimir α β₁ δ s κ = C₀) :
    c₂ α / 2 * κ = C₀ + c₁ α * Real.exp (β₁ - 1 / 2) * Real.sqrt (Real.pi * H₀) *
      TauCeti.Real.erf (δ * Real.sqrt H₀) + c₁ α / δ * Real.exp (-δ ^ 2 * H₀ + β₁ - 1 / 2) := by
  linarith [mkCasimir_eq_erf_of_hamiltonian (α := α) (κ := κ) hδ hs hH₀ hH, hC,
    c₁_div_s_eq (α := α) hδ hs hH]
/-- Analytic continuation of Eq. (67) via `Complex.erf` for `w ^ 2 = H₀`. -/
theorem mkCasimir_on_level_set_complex {α β₁ δ s κ H₀ C₀ : ℝ} {w : ℂ} (hδ : 0 < δ) (hs : 0 < s)
    (hw : w ^ 2 = (H₀ : ℂ)) (hH : mkHamiltonian β₁ δ s = H₀) (hC : mkCasimir α β₁ δ s κ = C₀) :
    ((c₂ α / 2 * κ : ℝ) : ℂ) = (C₀ : ℂ) + ((c₁ α * Real.exp (β₁ - 1 / 2) : ℝ) : ℂ) *
      (Real.sqrt Real.pi : ℂ) * w * Complex.erf ((δ : ℂ) * w) +
      ((c₁ α / δ * Real.exp (-δ ^ 2 * H₀ + β₁ - 1 / 2) : ℝ) : ℂ) := by
  have hid := congrArg Complex.ofReal (mkCasimir_on_level_set hδ hs hH hC)
  have hce : w * Complex.erf ((δ : ℂ) * w) = ((2 * δ * H₀ / Real.sqrt Real.pi *
      Real.gaussianErfFactor (δ ^ 2 * H₀) : ℝ) : ℂ) := by
    rw [Complex.erf_eq_mul_gaussianErfFactor_sq, mul_pow, hw, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.gaussianErfFactor_ofReal]; push_cast
    linear_combination (2 * (δ : ℂ) * (Real.gaussianErfFactor (δ ^ 2 * H₀) : ℂ) /
      (Real.sqrt Real.pi : ℂ)) * hw
  rw [mul_assoc (_ * (Real.sqrt Real.pi : ℂ)), hce]; push_cast at hid ⊢; rw [hid]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
/-- Denominator appearing in the MK scalar quadrature Eq. (69). -/
def mkQuadDenom (α β₁ H₀ C₀ d : ℝ) : ℝ := d * Real.exp (-β₁ + 1 / 2) * C₀ +
  2 * c₁ α * d ^ 2 * H₀ * Real.gaussianErfFactor (d ^ 2 * H₀) + c₁ α * Real.exp (-d ^ 2 * H₀)
/-- Definitional expansion of `mkQuadDenom`. -/
theorem mkQuadDenom_def (α β₁ H₀ C₀ : ℝ) : mkQuadDenom α β₁ H₀ C₀ = fun d ↦ d *
    Real.exp (-β₁ + 1 / 2) * C₀ + 2 * c₁ α * d ^ 2 * H₀ * Real.gaussianErfFactor (d ^ 2 * H₀) +
    c₁ α * Real.exp (-d ^ 2 * H₀) := by rfl
/-- Pointwise evaluation formula for `mkQuadDenom`. -/
@[simp, grind =] theorem mkQuadDenom_apply (α β₁ H₀ C₀ d : ℝ) : mkQuadDenom α β₁ H₀ C₀ d = d *
    Real.exp (-β₁ + 1 / 2) * C₀ + 2 * c₁ α * d ^ 2 * H₀ * Real.gaussianErfFactor (d ^ 2 * H₀) +
    c₁ α * Real.exp (-d ^ 2 * H₀) := by rfl
/-- Value of `mkQuadDenom` at `d = 0`. -/
theorem mkQuadDenom_zero (α β₁ H₀ C₀ : ℝ) : mkQuadDenom α β₁ H₀ C₀ 0 = c₁ α := by simp
/-- Positivity of `mkQuadDenom` when `0 < c₁ α`, `0 ≤ H₀`, `0 ≤ C₀`, and `0 ≤ d`. -/
theorem mkQuadDenom_pos_of_nonneg {α β₁ H₀ C₀ d : ℝ} (hc₁ : 0 < c₁ α) (hH₀ : 0 ≤ H₀)
    (hC₀ : 0 ≤ C₀) (hd : 0 ≤ d) : 0 < mkQuadDenom α β₁ H₀ C₀ d := by
  rw [mkQuadDenom_apply]; have := Real.gaussianErfFactor_nonneg (d ^ 2 * H₀); positivity
private lemma mkQuadDenom_eq_invariant {α β₁ δ s κ H₀ C₀ : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hH : mkHamiltonian β₁ δ s = H₀) (hC : mkCasimir α β₁ δ s κ = C₀) :
    mkQuadDenom α β₁ H₀ C₀ δ = c₂ α / 2 * κ * δ * Real.exp (-β₁ + 1 / 2) := by
  rw [mkQuadDenom_apply, mkCasimir_on_level_set (α := α) (κ := κ) hδ hs hH hC]
  have h1 : Real.exp (β₁ - 1 / 2) * Real.exp (-β₁ + 1 / 2) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-δ ^ 2 * H₀ + β₁ - 1 / 2) * Real.exp (-β₁ + 1 / 2) =
      Real.exp (-δ ^ 2 * H₀) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : (C₀ + 2 * c₁ α * Real.exp (β₁ - 1 / 2) * δ * H₀ * Real.gaussianErfFactor (δ ^ 2 * H₀) +
      c₁ α / δ * Real.exp (-δ ^ 2 * H₀ + β₁ - 1 / 2)) * δ * Real.exp (-β₁ + 1 / 2) =
      δ * Real.exp (-β₁ + 1 / 2) * C₀ +
      2 * c₁ α * δ ^ 2 * H₀ * Real.gaussianErfFactor (δ ^ 2 * H₀) *
        (Real.exp (β₁ - 1 / 2) * Real.exp (-β₁ + 1 / 2)) +
      c₁ α * (Real.exp (-δ ^ 2 * H₀ + β₁ - 1 / 2) * Real.exp (-β₁ + 1 / 2)) := by
    field_simp [hδ.ne']
  rw [h3, h1, h2, mul_one]
/-- Reduced scalar ODE Eq. (68) for `δ` along any `IsMKSolution` on convex `I`. -/
theorem IsMKSolution.hasDerivWithinAt_delta_reduced {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsMKSolution α β₁ δ s κ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    let H₀ := mkHamiltonian β₁ (δ t₀) (s t₀); let C₀ := mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀)
    HasDerivWithinAt δ (-(C₀ + 2 * c₁ α * Real.exp (β₁ - 1 / 2) * δ t * H₀ *
      Real.gaussianErfFactor (δ t ^ 2 * H₀) + c₁ α / δ t *
      Real.exp (-δ t ^ 2 * H₀ + β₁ - 1 / 2)) * Real.exp (-δ t ^ 2 * H₀ + β₁ - 1 / 2)) I t := by
  intro H₀ C₀; have hδ := hsol.delta_pos ht; have hs := hsol.s_pos ht
  have hH := hsol.mkHamiltonian_eq_const hI ht₀ ht
  refine (hsol.hasDerivWithinAt_delta ht).congr_deriv ?_
  rw [show -(c₂ α / 2) * (κ t * δ t / s t) = -(c₂ α / 2 * κ t) * (δ t / s t) by ring,
    mkCasimir_on_level_set (α := α) (κ := κ t) hδ hs hH (hsol.mkCasimir_eq_const hI ht₀ ht),
    show δ t / s t = Real.exp (-δ t ^ 2 * H₀ + β₁ - 1 / 2) by rw [(mkHamiltonian_eq_iff hδ hs).mp
      hH, div_mul_eq_div_div, div_self hδ.ne', one_div, ← Real.exp_neg]; congr 1; ring]
/-- Integrand of the MK quadrature Eq. (69) and Eq. (70). -/
def mkQuadIntegrand (α β₁ H₀ C₀ d : ℝ) : ℝ :=
  Real.exp (d ^ 2 * H₀) * d / mkQuadDenom α β₁ H₀ C₀ d
/-- Definitional expansion of `mkQuadIntegrand`. -/
theorem mkQuadIntegrand_def (α β₁ H₀ C₀ : ℝ) : mkQuadIntegrand α β₁ H₀ C₀ = fun d ↦
    Real.exp (d ^ 2 * H₀) * d / mkQuadDenom α β₁ H₀ C₀ d := by rfl
/-- Pointwise evaluation formula for `mkQuadIntegrand`. -/
@[simp, grind =] theorem mkQuadIntegrand_apply (α β₁ H₀ C₀ d : ℝ) :
    mkQuadIntegrand α β₁ H₀ C₀ d = Real.exp (d ^ 2 * H₀) * d / mkQuadDenom α β₁ H₀ C₀ d := by
  rfl
/-- Value of `mkQuadIntegrand` at `d = 0`. -/
theorem mkQuadIntegrand_zero (α β₁ H₀ C₀ : ℝ) : mkQuadIntegrand α β₁ H₀ C₀ 0 = 0 := by simp
private lemma continuousOn_mkQuadIntegrand {α β₁ H₀ C₀ : ℝ} {S : Set ℝ}
    (hS : ∀ d ∈ S, mkQuadDenom α β₁ H₀ C₀ d ≠ 0) :
    ContinuousOn (mkQuadIntegrand α β₁ H₀ C₀) S := by
  rw [mkQuadIntegrand_def]
  exact ContinuousOn.div (by fun_prop) (by rw [mkQuadDenom_def]; fun_prop) hS
private lemma quadrature_eq_of_le {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsMKSolution α β₁ δ s κ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hle : t₀ ≤ t) (hc₂ : c₂ α ≠ 0) (hκ : ∀ u ∈ Icc t₀ t, κ u ≠ 0) :
    let H₀ := mkHamiltonian β₁ (δ t₀) (s t₀); let C₀ := mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀)
    t₀ - t = Real.exp (-2 * β₁ + 1) * ∫ d' in (δ t₀)..(δ t), mkQuadIntegrand α β₁ H₀ C₀ d' := by
  intro H₀ C₀; rcases eq_or_lt_of_le hle with rfl | hlt; · simp
  have hsub : Icc t₀ t ⊆ I := by simpa [uIcc_of_le hle] using hI.ordConnected.uIcc_subset ht₀ ht
  let U := {d' | mkQuadDenom α β₁ H₀ C₀ d' ≠ 0}
  have hU_open : IsOpen U := isOpen_compl_singleton.preimage (by rw [mkQuadDenom_def]; fun_prop)
  have hU_cont : ContinuousOn (mkQuadIntegrand α β₁ H₀ C₀) U :=
    continuousOn_mkQuadIntegrand fun _ h ↦ h
  have hδ_deriv : ∀ u ∈ Icc t₀ t, HasDerivWithinAt δ (-(c₂ α / 2 * κ u) *
      Real.exp (-δ u ^ 2 * H₀ + β₁ - 1 / 2)) (Icc t₀ t) u := fun u hu ↦ by
    have huI := hsub hu
    refine ((hsol.hasDerivWithinAt_delta_reduced hI ht₀ huI).mono hsub).congr_deriv ?_
    rw [← mkCasimir_on_level_set (α := α) (κ := κ u) (hsol.delta_pos huI) (hsol.s_pos huI)
      (hsol.mkHamiltonian_eq_const hI ht₀ huI) (hsol.mkCasimir_eq_const hI ht₀ huI)]
  have hδ_cont : ContinuousOn δ (Icc t₀ t) := fun u hu ↦ (hδ_deriv u hu).continuousWithinAt
  have hδ_mem : ∀ u ∈ Icc t₀ t, δ u ∈ U := fun u hu ↦ by
    have huI := hsub hu; change mkQuadDenom α β₁ H₀ C₀ (δ u) ≠ 0
    rw [mkQuadDenom_eq_invariant (hsol.delta_pos huI) (hsol.s_pos huI)
      (hsol.mkHamiltonian_eq_const hI ht₀ huI) (hsol.mkCasimir_eq_const hI ht₀ huI)]
    simp [hc₂, hκ u hu, (hsol.delta_pos huI).ne', Real.exp_ne_zero]
  have hP_int : ∀ u ∈ Icc t₀ t,
      IntervalIntegrable (mkQuadIntegrand α β₁ H₀ C₀) volume (δ t₀) (δ u) := fun u hu ↦
    (hU_cont.mono fun x hx ↦ by
      have htu := (convex_Icc t₀ t).ordConnected.uIcc_subset ⟨le_rfl, hle⟩ hu
      obtain ⟨v, hv, rfl⟩ := intermediate_value_uIcc (hδ_cont.mono htu) hx
      exact hδ_mem v (htu hv)).intervalIntegrable
  let P : ℝ → ℝ := fun d' ↦ ∫ x in (δ t₀)..d', mkQuadIntegrand α β₁ H₀ C₀ x
  have hnorm := (convex_Icc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ Real.exp (-2 * β₁ + 1) * P (δ u) - (t₀ - u)) (f' := fun _ ↦ 0) (C := 0)
    (fun u hu ↦ by
      have huI := hsub hu
      have hP_at : HasDerivAt P (mkQuadIntegrand α β₁ H₀ C₀ (δ u)) (δ u) :=
        intervalIntegral.integral_hasDerivAt_right (hP_int u hu)
          (hU_cont.stronglyMeasurableAtFilter hU_open (δ u) (hδ_mem u hu))
          (hU_cont.continuousAt (hU_open.mem_nhds (hδ_mem u hu)))
      refine (((hP_at.comp_hasDerivWithinAt u (hδ_deriv u hu)).const_mul
        (Real.exp (-2 * β₁ + 1))).sub
        (by simpa using (hasDerivWithinAt_id u (Icc t₀ t)).const_sub t₀)).congr_deriv ?_
      rw [mkQuadIntegrand_apply, mkQuadDenom_eq_invariant (hsol.delta_pos huI) (hsol.s_pos huI)
        (hsol.mkHamiltonian_eq_const hI ht₀ huI) (hsol.mkCasimir_eq_const hI ht₀ huI)]
      have hexp : Real.exp (-2 * β₁ + 1) * Real.exp (δ u ^ 2 * H₀) *
          Real.exp (-δ u ^ 2 * H₀ + β₁ - 1 / 2) = Real.exp (-β₁ + 1 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have halg : Real.exp (-2 * β₁ + 1) * (Real.exp (δ u ^ 2 * H₀) * δ u /
          (c₂ α / 2 * κ u * δ u * Real.exp (-β₁ + 1 / 2)) *
          (-(c₂ α / 2 * κ u) * Real.exp (-δ u ^ 2 * H₀ + β₁ - 1 / 2))) - -1 =
          -(Real.exp (-2 * β₁ + 1) * Real.exp (δ u ^ 2 * H₀) *
            Real.exp (-δ u ^ 2 * H₀ + β₁ - 1 / 2)) / Real.exp (-β₁ + 1 / 2) + 1 := by
        field_simp [hc₂, hκ u hu, (hsol.delta_pos huI).ne', Real.exp_ne_zero]; rw [sub_neg_eq_add]
      rw [halg, hexp, neg_div, div_self (Real.exp_ne_zero _), neg_add_cancel])
    (fun _ _ ↦ by norm_num) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm; dsimp only [P] at hnorm
  simp only [intervalIntegral.integral_same, mul_zero, sub_self] at hnorm
  exact (sub_eq_zero.mp hnorm).symm
/-- Exact MK quadrature relation Eq. (69) where `c₂ α ≠ 0` and `κ` never vanishes. -/
theorem IsMKSolution.quadrature_eq {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsMKSolution α β₁ δ s κ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hc₂ : c₂ α ≠ 0) (hκ : ∀ u ∈ uIcc t₀ t, κ u ≠ 0) :
    let H₀ := mkHamiltonian β₁ (δ t₀) (s t₀); let C₀ := mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀)
    t₀ - t = Real.exp (-2 * β₁ + 1) * ∫ d' in (δ t₀)..(δ t), mkQuadIntegrand α β₁ H₀ C₀ d' := by
  intro H₀ C₀; rcases le_total t₀ t with hle | hle
  · exact quadrature_eq_of_le hI hsol ht₀ ht hle hc₂ fun u hu ↦ hκ u (uIcc_of_le hle ▸ hu)
  · have hq := quadrature_eq_of_le hI hsol ht ht₀ hle hc₂ fun u hu ↦
      hκ u (by rwa [uIcc_comm, uIcc_of_le hle])
    dsimp only at hq; rw [hsol.mkHamiltonian_eq_const hI ht₀ ht,
      hsol.mkCasimir_eq_const hI ht₀ ht, intervalIntegral.integral_symm (δ t₀) (δ t)] at hq
    linarith
/-- General finite-time blowup time formula Eq. (70) from initial core radius `δ₀`. -/
def mkBlowupTimeGeneral (α β₁ H₀ C₀ t₀ δ₀ : ℝ) : ℝ :=
  t₀ + Real.exp (-2 * β₁ + 1) * ∫ d' in (0 : ℝ)..δ₀, mkQuadIntegrand α β₁ H₀ C₀ d'
/-- Definitional expansion of `mkBlowupTimeGeneral`. -/
theorem mkBlowupTimeGeneral_def (α β₁ H₀ C₀ t₀ : ℝ) : mkBlowupTimeGeneral α β₁ H₀ C₀ t₀ =
    fun δ₀ ↦ t₀ + Real.exp (-2 * β₁ + 1) *
      ∫ d' in (0 : ℝ)..δ₀, mkQuadIntegrand α β₁ H₀ C₀ d' := by rfl
/-- Pointwise evaluation formula for `mkBlowupTimeGeneral`. -/
@[simp, grind =] theorem mkBlowupTimeGeneral_apply (α β₁ H₀ C₀ t₀ δ₀ : ℝ) :
    mkBlowupTimeGeneral α β₁ H₀ C₀ t₀ δ₀ = t₀ + Real.exp (-2 * β₁ + 1) *
      ∫ d' in (0 : ℝ)..δ₀, mkQuadIntegrand α β₁ H₀ C₀ d' := by rfl
/-- Integrability of `mkQuadIntegrand` on `[0, δ₀]` when `mkQuadDenom` never vanishes. -/
theorem intervalIntegrable_mkQuadIntegrand {α β₁ H₀ C₀ δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hden : ∀ d' ∈ Icc 0 δ₀, mkQuadDenom α β₁ H₀ C₀ d' ≠ 0) :
    IntervalIntegrable (mkQuadIntegrand α β₁ H₀ C₀) volume 0 δ₀ :=
  (continuousOn_mkQuadIntegrand hden).intervalIntegrable_of_Icc hδ₀
/-- Unconditional integrability of `mkQuadIntegrand` on `[0, δ₀]` for `0 < c₁ α, 0 ≤ H₀, C₀`. -/
theorem intervalIntegrable_mkQuadIntegrand_of_nonneg {α β₁ H₀ C₀ δ₀ : ℝ} (hc₁ : 0 < c₁ α)
    (hH₀ : 0 ≤ H₀) (hC₀ : 0 ≤ C₀) (hδ₀ : 0 ≤ δ₀) :
    IntervalIntegrable (mkQuadIntegrand α β₁ H₀ C₀) volume 0 δ₀ :=
  intervalIntegrable_mkQuadIntegrand hδ₀ fun _ h ↦ (mkQuadDenom_pos_of_nonneg hc₁ hH₀ hC₀ h.1).ne'
/-- When `δ t → 0` as `t → tInf⁻`, `tInf` equals `mkBlowupTimeGeneral`. -/
theorem IsMKSolution.tendsto_eq_mkBlowupTimeGeneral {α β₁ t₀ tInf : ℝ} {δ s κ : ℝ → ℝ}
    (ht : t₀ < tInf) (hsol : IsMKSolution α β₁ δ s κ (Ico t₀ tInf)) (hc₂ : c₂ α ≠ 0)
    (hκ : ∀ u ∈ Ico t₀ tInf, κ u ≠ 0)
    (hden : ∀ d' ∈ Icc 0 (δ t₀), mkQuadDenom α β₁ (mkHamiltonian β₁ (δ t₀) (s t₀))
      (mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀)) d' ≠ 0)
    (hlim : Tendsto δ (𝓝[<] tInf) (𝓝 0)) :
    tInf = mkBlowupTimeGeneral α β₁ (mkHamiltonian β₁ (δ t₀) (s t₀))
      (mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀)) t₀ (δ t₀) := by
  let H₀ := mkHamiltonian β₁ (δ t₀) (s t₀); let C₀ := mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀)
  have hδ₀ : 0 < δ t₀ := hsol.delta_pos ⟨le_rfl, ht⟩
  let P : ℝ → ℝ := fun d ↦ ∫ d' in (δ t₀)..d, mkQuadIntegrand α β₁ H₀ C₀ d'
  have hP_cont : ContinuousOn P (Icc 0 (δ t₀)) := by
    simpa [P, uIcc_of_le hδ₀.le] using intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_mkQuadIntegrand hδ₀.le hden) right_mem_uIcc
  have hq : ∀ t ∈ Ico t₀ tInf, t₀ - t = Real.exp (-2 * β₁ + 1) * P (δ t) := fun t hm ↦
    hsol.quadrature_eq (convex_Ico t₀ tInf) ⟨le_rfl, ht⟩ hm hc₂ fun u hu ↦
      hκ u ((convex_Ico t₀ tInf).ordConnected.uIcc_subset ⟨le_rfl, ht⟩ hm hu)
  have hδ_le : ∀ t ∈ Ico t₀ tInf, δ t ∈ Icc 0 (δ t₀) := fun t hm ↦ by
    refine ⟨(hsol.delta_pos hm).le, ?_⟩; by_contra hgt; push Not at hgt
    obtain ⟨u, hu1, hu2⟩ := ((hlim.eventually (gt_mem_nhds hδ₀)).and (Ioo_mem_nhdsLT hm.2)).exists
    have hsub : Icc t u ⊆ Ico t₀ tInf := fun v hv ↦ ⟨hm.1.trans hv.1, hv.2.trans_lt hu2.2⟩
    obtain ⟨w, hw, hw_eq⟩ := intermediate_value_Icc' hu2.1.le (fun v hv ↦
      (hsol.hasDerivWithinAt_delta (hsub hv)).continuousWithinAt.mono hsub) ⟨hu1.le, hgt.le⟩
    have hqw := hq w (hsub hw); dsimp only [P] at hqw
    rw [hw_eq, intervalIntegral.integral_same, mul_zero] at hqw
    linarith [lt_of_le_of_ne hm.1 (by rintro rfl; linarith), hw.1]
  have heq := tendsto_nhds_unique ((continuous_const.sub continuous_id).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds) ((((hP_cont 0 ⟨le_rfl, hδ₀.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.eventually_of_mem (Ioo_mem_nhdsLT ht) fun u hu ↦
        hδ_le u ⟨hu.1.le, hu.2⟩⟩)).const_mul (Real.exp (-2 * β₁ + 1))).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht) fun t hm ↦ (hq t ⟨hm.1.le, hm.2⟩).symm))
  dsimp only [P, Pi.sub_apply, id_eq] at heq; rw [intervalIntegral.integral_symm] at heq
  rw [mkBlowupTimeGeneral_apply]; linarith
/-- Persistence of `δ < s` on `H = H₀ > (β₁ - 1 / 2) / δ₀ ^ 2` when `β₁ < 1 / 2`, `0 < δ ≤ δ₀`. -/
theorem mkLowerInequality_persists {β₁ δ δ₀ s H₀ : ℝ} (hβ : β₁ < 1 / 2) (hδ : 0 < δ)
    (hδle : δ ≤ δ₀) (hs : 0 < s) (hH₀ : (β₁ - 1 / 2) / δ₀ ^ 2 < H₀)
    (hH : mkHamiltonian β₁ δ s = H₀) : δ < s := by
  have hle_div : (β₁ - 1 / 2) / δ ^ 2 ≤ (β₁ - 1 / 2) / δ₀ ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left ((inv_le_inv₀ (sq_pos_of_pos (hδ.trans_le hδle))
      (sq_pos_of_pos hδ)).mpr (sq_le_sq' (by linarith) hδle)) (by linarith)
  have hlt : (β₁ - 1 / 2) / δ ^ 2 < H₀ := hle_div.trans_lt hH₀
  rw [← hH, mkHamiltonian_def, div_lt_div_iff_of_pos_right (sq_pos_of_pos hδ), mkLambda_def] at hlt
  exact (one_lt_div hδ).mp ((Real.log_pos_iff (div_pos hs hδ).le).mp (by linarith))

end Quadrature

/-! ### Zero-Hamiltonian reduction and exact Leray solutions -/
section ZeroHamiltonian

/-- At `H = 0`, `s = δ * exp(1 / 2 - β₁)` (Eq. (71)). -/
theorem mkHamiltonian_eq_zero_iff {β₁ δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) :
    mkHamiltonian β₁ δ s = 0 ↔ s = δ * Real.exp (1 / 2 - β₁) := by
  rw [mkHamiltonian_eq_iff hδ hs, mul_zero, zero_sub]; ring_nf
/-- At `H = 0`, `mkLambda β₁ δ s = 1 / 2`. -/
theorem mkLambda_eq_half_of_mkHamiltonian_eq_zero {β₁ δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hH : mkHamiltonian β₁ δ s = 0) : mkLambda β₁ δ s = 1 / 2 :=
  (mkLambda_eq_half_iff hδ hs).mpr (by
    rw [(mkHamiltonian_eq_zero_iff hδ hs).mp hH, mul_div_cancel_left₀ _ hδ.ne', mkCriticalX_def])
/-- Casimir reduction Eq. (74) at `H = 0`: `C = (c₂ / 2) * κ - c₁ / s`. -/
theorem mkCasimir_of_mkHamiltonian_eq_zero {α β₁ δ s : ℝ} (κ : ℝ) (hδ : 0 < δ) (hs : 0 < s)
    (hH : mkHamiltonian β₁ δ s = 0) : mkCasimir α β₁ δ s κ = c₂ α / 2 * κ - c₁ α / s := by
  have hlam : Real.log (s / δ) + β₁ - 1 / 2 = 0 := by
    rw [← mkLambda_def, mkLambda_eq_half_of_mkHamiltonian_eq_zero hδ hs hH, sub_self]
  rw [mkCasimir_def, mkCasimirLambda_def, hlam, mul_zero, zero_sub, neg_div]
  field_simp [hδ.ne', hs.ne']; ring
/-- Reduced ODE characterization Eq. (73) along `s = δ * exp (1 / 2 - β₁)`. -/
theorem isMKSolution_zero_hamiltonian_iff {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hs_rel : ∀ t ∈ I, s t = δ t * Real.exp (1 / 2 - β₁)) :
    IsMKSolution α β₁ δ s κ I ↔ ∀ t ∈ I, 0 < δ t ∧ HasDerivWithinAt s (-(c₂ α / 2) * κ t) I t ∧
      HasDerivWithinAt κ (c₁ α * (κ t / s t ^ 2)) I t := by
  rw [isMKSolution_iff]; refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hδ, hs, _, hds, hdκ⟩ := h t ht
    rw [mkLambda_eq_half_of_mkHamiltonian_eq_zero hδ hs
      ((mkHamiltonian_eq_zero_iff hδ hs).mpr (hs_rel t ht))] at hds
    exact ⟨hδ, hds.congr_deriv (by ring), hdκ⟩
  · obtain ⟨hδ, hds, hdκ⟩ := h t ht
    have hs : 0 < s t := hs_rel t ht ▸ mul_pos hδ (Real.exp_pos _)
    have hexp : ∀ u ∈ I, s u * Real.exp (β₁ - 1 / 2) = δ u := fun u hu ↦ by
      rw [hs_rel u hu, mul_assoc, ← Real.exp_add]; simp
    have hdδ : HasDerivWithinAt δ (-(c₂ α / 2) * (κ t * δ t / s t)) I t :=
      ((hds.mul_const (Real.exp (β₁ - 1 / 2))).congr (fun u hu ↦ (hexp u hu).symm)
        (hexp t ht).symm).congr_deriv (by rw [← hexp t ht]; field_simp [hs.ne'])
    rw [mkLambda_eq_half_of_mkHamiltonian_eq_zero hδ hs
      ((mkHamiltonian_eq_zero_iff hδ hs).mpr (hs_rel t ht))]
    exact ⟨hδ, hs, hdδ, hds.congr_deriv (by ring), hdκ⟩

end ZeroHamiltonian

/-! ### Exact Leray solution for `H₀ = 0, C₀ = 0` -/
section LerayZero

private lemma cos_ne_zero_of_Ioo {α : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) : Real.cos α ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩).ne'
private lemma sin_lt_half {α : ℝ} (hα : 0 < α ∧ α < Real.pi / 6) : Real.sin α < 1 / 2 := by
  have hpi := Real.pi_pos; rw [← Real.sin_pi_div_six]
  exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hα.2
private lemma hasDerivAt_const_mul_sub (c T t : ℝ) : HasDerivAt (fun u ↦ c * (T - u)) (-c) t := by
  simpa using ((hasDerivAt_id' t).const_sub T).const_mul c
private lemma tendsto_const_mul_sub_nhdsGT {c T : ℝ} (hc : 0 < c) :
    Tendsto (fun t ↦ c * (T - t)) (𝓝[<] T) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul (continuous_const.sub
    continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp),
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ mul_pos hc (sub_pos.mpr ht)⟩
/-- Finite-time blowup instant Eq. (80) for `H₀ = 0, C₀ = 0`. -/
def lerayZeroTInf (α t₀ κ₀ : ℝ) : ℝ := t₀ + 8 * Real.pi * Real.tan α / κ₀ ^ 2
/-- Definitional expansion of `lerayZeroTInf`. -/
theorem lerayZeroTInf_def (α t₀ κ₀ : ℝ) :
    lerayZeroTInf α t₀ κ₀ = t₀ + 8 * Real.pi * Real.tan α / κ₀ ^ 2 := by rfl
/-- Pointwise evaluation formula for `lerayZeroTInf`. -/
@[simp, grind =] theorem lerayZeroTInf_apply (α t₀ κ₀ : ℝ) :
    lerayZeroTInf α t₀ κ₀ = t₀ + 8 * Real.pi * Real.tan α / κ₀ ^ 2 := by rfl
/-- Constant equivalence `lerayZeroTInf α t₀ κ₀ = t₀ + 2 * c₁ α / (c₂ α ^ 2 * κ₀ ^ 2)`. -/
theorem lerayZeroTInf_eq (α t₀ κ₀ : ℝ) (hcos : Real.cos α ≠ 0) :
    lerayZeroTInf α t₀ κ₀ = t₀ + 2 * c₁ α / (c₂ α ^ 2 * κ₀ ^ 2) := by
  rw [lerayZeroTInf_apply, c₁_def, c₂_def, Real.tan_eq_sin_div_cos]
  field_simp [hcos, Real.pi_pos.ne']; ring
/-- Strict positivity of `lerayZeroTInf α t₀ κ₀ - t₀` for `0 < α < π / 2` and `κ₀ ≠ 0`. -/
theorem lt_lerayZeroTInf {α t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) (hκ₀ : κ₀ ≠ 0) :
    t₀ < lerayZeroTInf α t₀ κ₀ := by
  have htan : 0 < Real.tan α := (Real.tan_eq_sin_div_cos α).symm ▸ div_pos
    (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩)
  rw [lerayZeroTInf_apply]; linarith [show 0 < 8 * Real.pi * Real.tan α / κ₀ ^ 2 by positivity]
/-- Exact curvature `κ(t)` of Eq. (79) for `H₀ = 0, C₀ = 0`. -/
def lerayZeroKappa (α t₀ κ₀ t : ℝ) : ℝ :=
  (Real.sqrt (c₂ α ^ 2 / (2 * c₁ α) * (lerayZeroTInf α t₀ κ₀ - t)))⁻¹
/-- Definitional expansion of `lerayZeroKappa`. -/
theorem lerayZeroKappa_def (α t₀ κ₀ : ℝ) : lerayZeroKappa α t₀ κ₀ = fun t ↦
    (Real.sqrt (c₂ α ^ 2 / (2 * c₁ α) * (lerayZeroTInf α t₀ κ₀ - t)))⁻¹ := by rfl
/-- Pointwise evaluation formula for `lerayZeroKappa`. -/
@[simp, grind =] theorem lerayZeroKappa_apply (α t₀ κ₀ t : ℝ) : lerayZeroKappa α t₀ κ₀ t =
    (Real.sqrt (c₂ α ^ 2 / (2 * c₁ α) * (lerayZeroTInf α t₀ κ₀ - t)))⁻¹ := by rfl
/-- Exact separation `s(t)` of Eq. (81) for `H₀ = 0, C₀ = 0`. -/
def lerayZeroS (α t₀ κ₀ t : ℝ) : ℝ := Real.sqrt (2 * c₁ α * (lerayZeroTInf α t₀ κ₀ - t))
/-- Definitional expansion of `lerayZeroS`. -/
theorem lerayZeroS_def (α t₀ κ₀ : ℝ) :
    lerayZeroS α t₀ κ₀ = fun t ↦ Real.sqrt (2 * c₁ α * (lerayZeroTInf α t₀ κ₀ - t)) := by rfl
/-- Pointwise evaluation formula for `lerayZeroS`. -/
@[simp, grind =] theorem lerayZeroS_apply (α t₀ κ₀ t : ℝ) :
    lerayZeroS α t₀ κ₀ t = Real.sqrt (2 * c₁ α * (lerayZeroTInf α t₀ κ₀ - t)) := by rfl
/-- Exact core radius `δ(t)` of Eq. (81) for `H₀ = 0, C₀ = 0`. -/
def lerayZeroDelta (α β₁ t₀ κ₀ t : ℝ) : ℝ := lerayZeroS α t₀ κ₀ t * Real.exp (β₁ - 1 / 2)
/-- Definitional expansion of `lerayZeroDelta`. -/
theorem lerayZeroDelta_def (α β₁ t₀ κ₀ : ℝ) :
    lerayZeroDelta α β₁ t₀ κ₀ = fun t ↦ lerayZeroS α t₀ κ₀ t * Real.exp (β₁ - 1 / 2) := by rfl
/-- Pointwise evaluation formula for `lerayZeroDelta`. -/
@[simp, grind =] theorem lerayZeroDelta_apply (α β₁ t₀ κ₀ t : ℝ) :
    lerayZeroDelta α β₁ t₀ κ₀ t = lerayZeroS α t₀ κ₀ t * Real.exp (β₁ - 1 / 2) := by rfl
/-- Trigonometric Eq. (79) form of `(lerayZeroKappa α t₀ κ₀ t)⁻¹`. -/
theorem lerayZeroKappa_inv_eq_sqrt_cot {α t₀ κ₀ t : ℝ} (hcos : Real.cos α ≠ 0)
    (hsin : Real.sin α ≠ 0) : (lerayZeroKappa α t₀ κ₀ t)⁻¹ =
      Real.sqrt (Real.cos α / Real.sin α / (8 * Real.pi) * (lerayZeroTInf α t₀ κ₀ - t)) := by
  rw [lerayZeroKappa_apply, inv_inv, c₂_sq_div_two_mul_c₁ hcos hsin]
/-- Trigonometric Eq. (81) form of `lerayZeroS`. -/
theorem lerayZeroS_eq_sqrt_sin_two_mul (α t₀ κ₀ t : ℝ) : lerayZeroS α t₀ κ₀ t =
    Real.sqrt (Real.sin (2 * α) / (4 * Real.pi) * (lerayZeroTInf α t₀ κ₀ - t)) := by
  rw [lerayZeroS_apply, c₁_def, Real.sin_two_mul]; ring_nf
/-- Invariant product `s(t) * κ(t) = 2 * sin α` along the `(H₀, C₀) = (0, 0)` solution. -/
theorem lerayZeroS_mul_lerayZeroKappa {α t₀ κ₀ t : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (ht : t < lerayZeroTInf α t₀ κ₀) :
    lerayZeroS α t₀ κ₀ t * lerayZeroKappa α t₀ κ₀ t = 2 * Real.sin α := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα; have hdt := sub_pos.mpr ht
  rw [lerayZeroS_apply, lerayZeroKappa_apply, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity),
    show 2 * c₁ α * (lerayZeroTInf α t₀ κ₀ - t) / (c₂ α ^ 2 / (2 * c₁ α) *
      (lerayZeroTInf α t₀ κ₀ - t)) = (2 * c₁ α / c₂ α) ^ 2 by field_simp [hc₁.ne', hc₂.ne',
        hdt.ne'], Real.sqrt_sq (by positivity), two_mul_c₁_div_c₂ (cos_ne_zero_of_Ioo hα)]
/-- Initial value `lerayZeroKappa α t₀ κ₀ t₀ = κ₀` for `0 < α < π / 2` and `0 < κ₀`. -/
theorem lerayZeroKappa_t₀ {α t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) (hκ₀ : 0 < κ₀) :
    lerayZeroKappa α t₀ κ₀ t₀ = κ₀ := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα
  rw [lerayZeroKappa_apply, lerayZeroTInf_eq α t₀ κ₀ (cos_ne_zero_of_Ioo hα), add_sub_cancel_left,
    show c₂ α ^ 2 / (2 * c₁ α) * (2 * c₁ α / (c₂ α ^ 2 * κ₀ ^ 2)) = (κ₀⁻¹) ^ 2 by
      field_simp [hc₁.ne', hc₂.ne', hκ₀.ne'], Real.sqrt_sq (by positivity), inv_inv]
/-- Initial value `lerayZeroS α t₀ κ₀ t₀ = 2 * sin α / κ₀` for `0 < α < π / 2` and `0 < κ₀`. -/
theorem lerayZeroS_t₀ {α t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) (hκ₀ : 0 < κ₀) :
    lerayZeroS α t₀ κ₀ t₀ = 2 * Real.sin α / κ₀ := by
  have hprod := lerayZeroS_mul_lerayZeroKappa hα (lt_lerayZeroTInf (t₀ := t₀) hα hκ₀.ne')
  rw [lerayZeroKappa_t₀ hα hκ₀] at hprod; exact (eq_div_iff hκ₀.ne').mpr hprod
/-- Initial value `lerayZeroDelta α β₁ t₀ κ₀ t₀ = 2 * sin α / κ₀ * exp (β₁ - 1 / 2)`. -/
theorem lerayZeroDelta_t₀ {α β₁ t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) (hκ₀ : 0 < κ₀) :
    lerayZeroDelta α β₁ t₀ κ₀ t₀ = 2 * Real.sin α / κ₀ * Real.exp (β₁ - 1 / 2) := by
  rw [lerayZeroDelta_apply, lerayZeroS_t₀ hα hκ₀]
private lemma lerayZero_hs_rel (α β₁ t₀ κ₀ t : ℝ) :
    lerayZeroS α t₀ κ₀ t = lerayZeroDelta α β₁ t₀ κ₀ t * Real.exp (1 / 2 - β₁) := by
  rw [lerayZeroDelta_apply, mul_assoc, ← Real.exp_add]; simp
/-- `(lerayZeroDelta, lerayZeroS, lerayZeroKappa)` solves `IsMKSolution` on `[t₀, tInf)`. -/
theorem isMKSolution_lerayZero {α β₁ t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) :
    IsMKSolution α β₁ (lerayZeroDelta α β₁ t₀ κ₀) (lerayZeroS α t₀ κ₀)
      (lerayZeroKappa α t₀ κ₀) (Ico t₀ (lerayZeroTInf α t₀ κ₀)) := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα; have hcos := cos_ne_zero_of_Ioo hα
  refine (isMKSolution_zero_hamiltonian_iff fun t _ ↦ lerayZero_hs_rel α β₁ t₀ κ₀ t).mpr
    fun t ht ↦ ?_
  have hdt := sub_pos.mpr ht.2
  have hs_pos : 0 < lerayZeroS α t₀ κ₀ t := by rw [lerayZeroS_apply]; positivity
  have hprod : ∀ u < lerayZeroTInf α t₀ κ₀,
      c₂ α * (lerayZeroS α t₀ κ₀ u * lerayZeroKappa α t₀ κ₀ u) = 2 * c₁ α := fun u hu ↦ by
    rw [lerayZeroS_mul_lerayZeroKappa hα hu, ← two_mul_c₁_div_c₂ hcos, mul_div_cancel₀ _ hc₂.ne']
  have hds : HasDerivAt (lerayZeroS α t₀ κ₀) (-(c₂ α / 2) * lerayZeroKappa α t₀ κ₀ t) t := by
    refine (((hasDerivAt_const_mul_sub (2 * c₁ α) (lerayZeroTInf α t₀ κ₀) t).sqrt
      (by positivity)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (lerayZeroS_apply ..).symm)).congr_deriv ?_
    rw [← lerayZeroS_apply, div_eq_iff (mul_ne_zero two_ne_zero hs_pos.ne')]
    linear_combination hprod t ht.2
  have hdκ : HasDerivAt (lerayZeroKappa α t₀ κ₀)
      (c₁ α * (lerayZeroKappa α t₀ κ₀ t / lerayZeroS α t₀ κ₀ t ^ 2)) t := by
    refine (((hds.inv hs_pos.ne').const_mul (2 * c₁ α / c₂ α)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht.2) fun u hu ↦ by
        have hdu := sub_pos.mpr hu
        have hs_u : lerayZeroS α t₀ κ₀ u ≠ 0 := by rw [lerayZeroS_apply]; positivity
        dsimp only [Pi.inv_apply]; field_simp [hc₂.ne', hs_u]; linarith [hprod u hu])).congr_deriv
      (by field_simp [hc₁.ne', hc₂.ne', hs_pos.ne'])
  exact ⟨by rw [lerayZeroDelta_apply]; positivity, hds.hasDerivWithinAt, hdκ.hasDerivWithinAt⟩
/-- `mkHamiltonian ≡ 0` along the exact `(H₀, C₀) = (0, 0)` Leray solution. -/
theorem mkHamiltonian_lerayZero {α β₁ t₀ κ₀ t : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (ht : t < lerayZeroTInf α t₀ κ₀) :
    mkHamiltonian β₁ (lerayZeroDelta α β₁ t₀ κ₀ t) (lerayZeroS α t₀ κ₀ t) = 0 := by
  have hc₁ := c₁_pos hα; have hdt := sub_pos.mpr ht
  exact (mkHamiltonian_eq_zero_iff (by rw [lerayZeroDelta_apply, lerayZeroS_apply]; positivity)
    (by rw [lerayZeroS_apply]; positivity)).mpr (lerayZero_hs_rel α β₁ t₀ κ₀ t)
/-- `mkCasimir ≡ 0` along the exact `(H₀, C₀) = (0, 0)` Leray solution. -/
theorem mkCasimir_lerayZero {α β₁ t₀ κ₀ t : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (ht : t < lerayZeroTInf α t₀ κ₀) : mkCasimir α β₁ (lerayZeroDelta α β₁ t₀ κ₀ t)
      (lerayZeroS α t₀ κ₀ t) (lerayZeroKappa α t₀ κ₀ t) = 0 := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα; have hdt := sub_pos.mpr ht
  have hs : 0 < lerayZeroS α t₀ κ₀ t := by rw [lerayZeroS_apply]; positivity
  rw [mkCasimir_of_mkHamiltonian_eq_zero _ (by rw [lerayZeroDelta_apply]; positivity) hs
    (mkHamiltonian_lerayZero hα ht)]
  have hprod := lerayZeroS_mul_lerayZeroKappa hα ht
  rw [← two_mul_c₁_div_c₂ (cos_ne_zero_of_Ioo hα)] at hprod
  field_simp [hs.ne', hc₂.ne'] at hprod ⊢; linarith
/-- Admissibility `0 < δ < s < 1 / κ` on `[t₀, tInf)` for `0 < α < π / 6`, `β₁ < 1 / 2`. -/
theorem mkAdmissible_lerayZero {α β₁ t₀ κ₀ t : ℝ} (hα : 0 < α ∧ α < Real.pi / 6)
    (hβ : β₁ < 1 / 2) (ht : t < lerayZeroTInf α t₀ κ₀) : mkAdmissible
      (lerayZeroDelta α β₁ t₀ κ₀ t) (lerayZeroS α t₀ κ₀ t) (lerayZeroKappa α t₀ κ₀ t) := by
  have hα2 : 0 < α ∧ α < Real.pi / 2 := ⟨hα.1, by linarith [Real.pi_pos]⟩
  have hc₁ := c₁_pos hα2; have hc₂ := c₂_pos hα2; have hdt := sub_pos.mpr ht
  have hs : 0 < lerayZeroS α t₀ κ₀ t := by rw [lerayZeroS_apply]; positivity
  have hκ : 0 < lerayZeroKappa α t₀ κ₀ t := by rw [lerayZeroKappa_apply]; positivity
  rw [mkAdmissible_iff, lerayZeroDelta_apply]
  refine ⟨mul_pos hs (Real.exp_pos _), ?_, hκ, (lt_div_iff₀ hκ).mpr ?_⟩
  · nlinarith [Real.exp_lt_one_iff.mpr (by linarith : β₁ - 1 / 2 < 0)]
  · rw [lerayZeroS_mul_lerayZeroKappa hα2 ht]; linarith [sin_lt_half hα]
/-- At `α = π / 4`, the `H₀ = 0, C₀ = 0` solution violates `s < 1 / κ` on the entire interval. -/
theorem not_mkAdmissible_lerayZero_pi_div_four {β₁ t₀ κ₀ t : ℝ}
    (ht : t < lerayZeroTInf (Real.pi / 4) t₀ κ₀) :
    ¬ mkAdmissible (lerayZeroDelta (Real.pi / 4) β₁ t₀ κ₀ t)
        (lerayZeroS (Real.pi / 4) t₀ κ₀ t) (lerayZeroKappa (Real.pi / 4) t₀ κ₀ t) := by
  have hα : 0 < Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα; have hdt := sub_pos.mpr ht
  have hκ : 0 < lerayZeroKappa (Real.pi / 4) t₀ κ₀ t := by rw [lerayZeroKappa_apply]; positivity
  intro h; rw [mkAdmissible_iff] at h; have hsκ := (lt_div_iff₀ hκ).mp h.2.2.2
  rw [lerayZeroS_mul_lerayZeroKappa hα ht, Real.sin_pi_div_four] at hsκ
  nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
/-- Curvature blowup `κ(t) → +∞` as `t → tInf⁻` for `H₀ = 0, C₀ = 0`. -/
theorem tendsto_lerayZeroKappa_atTop {α t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) :
    Tendsto (lerayZeroKappa α t₀ κ₀) (𝓝[<] (lerayZeroTInf α t₀ κ₀)) atTop := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα
  have h := tendsto_const_mul_sub_nhdsGT (c := c₂ α ^ 2 / (2 * c₁ α))
    (T := lerayZeroTInf α t₀ κ₀) (by positivity)
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨((Real.continuous_sqrt.tendsto 0).comp (h.mono_right nhdsWithin_le_nhds)).trans_eq (by simp),
      h.eventually_mem self_mem_nhdsWithin |>.mono fun _ ht ↦ Real.sqrt_pos.mpr ht⟩)
/-- Core-separation collapse `s(t) → 0` as `t → tInf⁻` for `H₀ = 0, C₀ = 0`. -/
theorem tendsto_lerayZeroS_zero (α t₀ κ₀ : ℝ) :
    Tendsto (lerayZeroS α t₀ κ₀) (𝓝[<] (lerayZeroTInf α t₀ κ₀)) (𝓝 0) :=
  ((by rw [lerayZeroS_def]; fun_prop : Continuous (lerayZeroS α t₀ κ₀)).continuousAt
    |>.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
/-- Core-radius collapse `δ(t) → 0` as `t → tInf⁻` for `H₀ = 0, C₀ = 0`. -/
theorem tendsto_lerayZeroDelta_zero (α β₁ t₀ κ₀ : ℝ) :
    Tendsto (lerayZeroDelta α β₁ t₀ κ₀) (𝓝[<] (lerayZeroTInf α t₀ κ₀)) (𝓝 0) := by
  rw [lerayZeroDelta_def]
  simpa using (tendsto_lerayZeroS_zero α t₀ κ₀).mul_const (Real.exp (β₁ - 1 / 2))

end LerayZero

/-! ### Exact Leray solution for `H₀ = 0, C₀ ≠ 0` -/
section LerayNonzero

/-- Logarithmic quadrature kernel Eq. (83) for `H₀ = 0, C₀ ≠ 0` with `a = 2 * C₀ / c₂`. -/
def mkLogKernel (a κ : ℝ) : ℝ := Real.log (1 - a / κ) + a / (κ * (1 - a / κ))
/-- Definitional expansion of `mkLogKernel`. -/
theorem mkLogKernel_def (a : ℝ) :
    mkLogKernel a = fun κ ↦ Real.log (1 - a / κ) + a / (κ * (1 - a / κ)) := by rfl
/-- Pointwise evaluation formula for `mkLogKernel`. -/
@[simp, grind =] theorem mkLogKernel_apply (a κ : ℝ) :
    mkLogKernel a κ = Real.log (1 - a / κ) + a / (κ * (1 - a / κ)) := by rfl
private lemma mkLogKernel_eq_sub {a κ : ℝ} (hκ : κ ≠ 0) :
    mkLogKernel a κ = Real.log (1 - a / κ) + a / (κ - a) := by
  rw [mkLogKernel_apply, show κ * (1 - a / κ) = κ - a by field_simp [hκ]]
/-- Positivity of `Real.log X + 1 / X - 1` for `0 < X`, `X ≠ 1`. -/
theorem log_add_inv_sub_one_pos {X : ℝ} (hX : 0 < X) (hX1 : X ≠ 1) :
    0 < Real.log X + 1 / X - 1 := by
  have hlt := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hX)
    fun h ↦ hX1 (by field_simp [hX.ne'] at h; linarith)
  rw [one_div, Real.log_inv] at hlt; rw [one_div]; linarith
/-- Equivalence `mkLogKernel a κ = Real.log X + 1 / X - 1` with `X = 1 - a / κ`. -/
theorem mkLogKernel_eq_log_add_inv_sub_one {a κ : ℝ} (hκ : κ ≠ 0) (hκa : κ ≠ a) :
    mkLogKernel a κ = Real.log (1 - a / κ) + 1 / (1 - a / κ) - 1 := by
  have h1 : 1 - a / κ ≠ 0 := fun h ↦ hκa (by field_simp [hκ] at h; linarith)
  rw [mkLogKernel_apply]; field_simp [hκ, h1]; ring
/-- Derivative of `mkLogKernel a` on `κ ≠ 0, a`: `-a ^ 2 / (κ * (κ - a) ^ 2)`. -/
theorem hasDerivAt_mkLogKernel {a κ : ℝ} (hκ : κ ≠ 0) (hκa : κ ≠ a) :
    HasDerivAt (mkLogKernel a) (-a ^ 2 / (κ * (κ - a) ^ 2)) κ := by
  have h1 : 1 - a / κ ≠ 0 := fun h ↦ hκa (by field_simp [hκ] at h; linarith)
  refine ((((Real.hasDerivAt_log h1).comp κ (((hasDerivAt_const κ a).div
    (hasDerivAt_id' κ) hκ).const_sub 1)).add ((hasDerivAt_const κ a).div
    ((hasDerivAt_id' κ).sub_const a) (sub_ne_zero.mpr hκa))).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hκ) fun _ hu ↦
      mkLogKernel_eq_sub hu)).congr_deriv (by field_simp [hκ, hκa, h1]; ring)
/-- Positivity of `mkLogKernel a κ` on `Set.Ioi (max 0 a)` for `a ≠ 0`. -/
theorem mkLogKernel_pos {a κ : ℝ} (ha : a ≠ 0) (hκ : κ ∈ Ioi (max 0 a)) :
    0 < mkLogKernel a κ := by
  have hκ0 := (le_max_left 0 a).trans_lt hκ; have hκa := (le_max_right 0 a).trans_lt hκ
  rw [mkLogKernel_eq_log_add_inv_sub_one hκ0.ne' hκa.ne']
  exact log_add_inv_sub_one_pos (by rw [sub_pos, div_lt_one hκ0]; exact hκa)
    fun h ↦ ha (by field_simp [hκ0.ne'] at h; linarith)
/-- `mkLogKernel a` is strictly antitone on `Set.Ioi (max 0 a)` when `a ≠ 0`. -/
theorem strictAntiOn_mkLogKernel {a : ℝ} (ha : a ≠ 0) :
    StrictAntiOn (mkLogKernel a) (Ioi (max 0 a)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (max 0 a)) (fun κ hκ ↦ (hasDerivAt_mkLogKernel
    ((le_max_left 0 a).trans_lt hκ).ne' ((le_max_right 0 a).trans_lt hκ).ne').continuousAt
    |>.continuousWithinAt) fun κ hκ ↦ ?_
  rw [interior_Ioi] at hκ; have hκ0 := (le_max_left 0 a).trans_lt hκ
  have hκa := (le_max_right 0 a).trans_lt hκ
  rw [(hasDerivAt_mkLogKernel hκ0.ne' hκa.ne').deriv, neg_div, neg_lt_zero]
  exact div_pos (sq_pos_iff.mpr ha) (mul_pos hκ0 (sq_pos_of_pos (sub_pos.mpr hκa)))
/-- `-mkLogKernel a` is strictly monotone on `Set.Ioi (max 0 a)` when `a ≠ 0`. -/
theorem strictMonoOn_neg_mkLogKernel {a : ℝ} (ha : a ≠ 0) :
    StrictMonoOn (fun κ ↦ -mkLogKernel a κ) (Ioi (max 0 a)) :=
  fun _ h₁ _ h₂ h ↦ neg_lt_neg ((strictAntiOn_mkLogKernel ha) h₁ h₂ h)
private lemma tendsto_mkLogKernel_atTop (a : ℝ) : Tendsto (mkLogKernel a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun κ : ℝ ↦ 1 - a / κ) atTop (𝓝 1) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := a)).div_atTop
      (tendsto_id : Tendsto (fun κ : ℝ ↦ κ) atTop atTop))).trans_eq (by simp)
  have hlog : Tendsto (fun κ : ℝ ↦ Real.log (1 - a / κ)) atTop (𝓝 0) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).trans_eq (by simp)
  exact ((hlog.add ((tendsto_const_nhds (x := a)).div_atTop
    (tendsto_atTop_add_const_right atTop (-a) tendsto_id))).congr' (Filter.eventually_of_mem
    (eventually_gt_atTop (0 : ℝ)) fun _ hκ ↦ (mkLogKernel_eq_sub hκ.ne').symm)).trans_eq (by simp)
private lemma tendsto_mkLogKernel_nhdsGT_max {a : ℝ} (ha : a ≠ 0) :
    Tendsto (mkLogKernel a) (𝓝[>] (max 0 a)) atTop := by
  have hg_top : Tendsto (fun X : ℝ ↦ Real.log X + 1 / X - 1) atTop atTop := tendsto_atTop_mono'
    atTop ((eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦ by
      linarith [one_div_pos.mpr (zero_lt_one.trans_le hX)])
    (Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hg_zero : Tendsto (fun X : ℝ ↦ Real.log X + 1 / X - 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0) (Filter.eventually_of_mem self_mem_nhdsWithin fun X hX ↦ by
      have hY0 := one_div_pos.mpr hX; have hle := Real.log_le_sub_one_of_pos (half_pos hY0)
      rw [Real.log_div hY0.ne' two_ne_zero, one_div, Real.log_inv] at hle
      dsimp only; rw [one_div]; linarith)
      ((tendsto_inv_nhdsGT_zero.atTop_div_const two_pos).atTop_add
        (tendsto_const_nhds (x := -Real.log 2)))
  refine Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun κ hκ ↦
    (mkLogKernel_eq_log_add_inv_sub_one ((le_max_left 0 a).trans_lt hκ).ne'
      ((le_max_right 0 a).trans_lt hκ).ne').symm) ?_
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [max_eq_left ha_neg.le]
    exact hg_top.comp (((tendsto_inv_nhdsGT_zero.const_mul_atTop (neg_pos.mpr ha_neg)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).congr fun κ ↦ by ring)
  · rw [max_eq_right ha_pos.le]
    exact hg_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨((continuousAt_const.sub
      (continuousAt_const.div continuousAt_id ha_pos.ne')).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp [div_self ha_pos.ne']),
      Filter.eventually_of_mem self_mem_nhdsWithin fun κ hκ ↦
        sub_pos.mpr ((div_lt_one (ha_pos.trans hκ)).mpr hκ)⟩)
/-- Surjectivity of `mkLogKernel a` from `(max 0 a, ∞)` onto `(0, ∞)` when `a ≠ 0`. -/
theorem exists_mkLogKernel_eq {a y : ℝ} (ha : a ≠ 0) (hy : 0 < y) :
    ∃ κ ∈ Ioi (max 0 a), mkLogKernel a κ = y := by
  obtain ⟨κ₁, hκ₁, hκ₁_mem⟩ := ((tendsto_mkLogKernel_nhdsGT_max ha).eventually
    (eventually_gt_atTop y) |>.and self_mem_nhdsWithin).exists
  obtain ⟨κ₂, hκ₂, hκ₁₂⟩ := ((tendsto_mkLogKernel_atTop a).eventually (gt_mem_nhds hy) |>.and
    (eventually_gt_atTop κ₁)).exists
  obtain ⟨κ, hκ, hκ_eq⟩ := intermediate_value_Icc' hκ₁₂.le (fun κ hκ ↦ by
    have hm := lt_of_lt_of_le hκ₁_mem hκ.1; exact (hasDerivAt_mkLogKernel
      ((le_max_left 0 a).trans_lt hm).ne' ((le_max_right 0 a).trans_lt hm).ne').continuousAt
      |>.continuousWithinAt) ⟨hκ₂.le, hκ₁.le⟩
  exact ⟨κ, lt_of_lt_of_le hκ₁_mem hκ.1, hκ_eq⟩
/-- Inverse of `mkLogKernel a` mapping `(0, ∞)` onto `(max 0 a, ∞)` for `a ≠ 0`. -/
def mkLogKernelInv (a y : ℝ) : ℝ :=
  if h : a ≠ 0 ∧ 0 < y then Classical.choose (exists_mkLogKernel_eq h.1 h.2) else 0
/-- Definitional expansion of `mkLogKernelInv`. -/
theorem mkLogKernelInv_def (a : ℝ) : mkLogKernelInv a = fun y ↦
    if h : a ≠ 0 ∧ 0 < y then Classical.choose (exists_mkLogKernel_eq h.1 h.2) else 0 := by rfl
/-- Pointwise evaluation formula for `mkLogKernelInv`. -/
theorem mkLogKernelInv_apply (a y : ℝ) : mkLogKernelInv a y =
    if h : a ≠ 0 ∧ 0 < y then Classical.choose (exists_mkLogKernel_eq h.1 h.2) else 0 := by rfl
/-- `mkLogKernelInv a y` lies in `Set.Ioi (max 0 a)` whenever `a ≠ 0` and `0 < y`. -/
theorem mkLogKernelInv_mem_Ioi {a y : ℝ} (ha : a ≠ 0) (hy : 0 < y) :
    mkLogKernelInv a y ∈ Ioi (max 0 a) := by
  rw [mkLogKernelInv_apply]; split_ifs with h
  exacts [(Classical.choose_spec (exists_mkLogKernel_eq h.1 h.2)).1, absurd ⟨ha, hy⟩ h]
/-- Right-inverse identity `mkLogKernel a (mkLogKernelInv a y) = y` for `a ≠ 0`, `0 < y`. -/
theorem mkLogKernel_mkLogKernelInv {a y : ℝ} (ha : a ≠ 0) (hy : 0 < y) :
    mkLogKernel a (mkLogKernelInv a y) = y := by
  rw [mkLogKernelInv_apply]; split_ifs with h
  exacts [(Classical.choose_spec (exists_mkLogKernel_eq h.1 h.2)).2, absurd ⟨ha, hy⟩ h]
/-- Left-inverse identity `mkLogKernelInv a (mkLogKernel a κ) = κ` on `Set.Ioi (max 0 a)`. -/
theorem mkLogKernelInv_mkLogKernel {a κ : ℝ} (ha : a ≠ 0) (hκ : κ ∈ Ioi (max 0 a)) :
    mkLogKernelInv a (mkLogKernel a κ) = κ :=
  (strictAntiOn_mkLogKernel ha).injOn (mkLogKernelInv_mem_Ioi ha (mkLogKernel_pos ha hκ)) hκ
    (mkLogKernel_mkLogKernelInv ha (mkLogKernel_pos ha hκ))
/-- `mkLogKernelInv a` is strictly antitone on `(0, ∞)` for `a ≠ 0`. -/
theorem strictAntiOn_mkLogKernelInv {a : ℝ} (ha : a ≠ 0) :
    StrictAntiOn (mkLogKernelInv a) (Ioi 0) := fun _ hy₁ _ hy₂ _ ↦ by
  by_contra hle; push Not at hle
  linarith [mkLogKernel_mkLogKernelInv ha hy₁, mkLogKernel_mkLogKernelInv ha hy₂,
    (strictAntiOn_mkLogKernel ha).antitoneOn (mkLogKernelInv_mem_Ioi ha hy₁)
      (mkLogKernelInv_mem_Ioi ha hy₂) hle]
/-- Continuity of `mkLogKernelInv a` on `(0, ∞)` for `a ≠ 0`. -/
theorem continuousOn_mkLogKernelInv {a : ℝ} (ha : a ≠ 0) :
    ContinuousOn (mkLogKernelInv a) (Ioi 0) :=
  ((ODE.strictMono_inv_continuousOn (strictMonoOn_neg_mkLogKernel ha) (g := fun y ↦
    mkLogKernelInv a (-y)) (T := Iio 0) (fun _ ht ↦ mkLogKernelInv_mem_Ioi ha (neg_pos.mpr ht))
    (fun _ ht ↦ by rw [mkLogKernel_mkLogKernelInv ha (neg_pos.mpr ht), neg_neg])
    (convex_Ioi (max 0 a))).comp continuous_neg.continuousOn fun _ hy ↦
      neg_lt_zero.mpr hy).congr fun _ _ ↦ congrArg (mkLogKernelInv a) (neg_neg _).symm
/-- Derivative of `mkLogKernelInv a` on `(0, ∞)` for `a ≠ 0`. -/
theorem hasDerivAt_mkLogKernelInv {a y : ℝ} (ha : a ≠ 0) (hy : 0 < y) : HasDerivAt
    (mkLogKernelInv a) (-(mkLogKernelInv a y * (mkLogKernelInv a y - a) ^ 2 / a ^ 2)) y := by
  have hm := mkLogKernelInv_mem_Ioi ha hy
  have hκ0 := ((le_max_left 0 a).trans_lt hm).ne'; have hκa := ((le_max_right 0 a).trans_lt hm).ne'
  refine ((hasDerivAt_mkLogKernel (a := a) hκ0 hκa).of_local_left_inverse
    ((continuousOn_mkLogKernelInv ha).continuousAt (isOpen_Ioi.mem_nhds hy))
    (by simp [ha, hκ0, sub_ne_zero.mpr hκa]) (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy)
      fun _ hu ↦ mkLogKernel_mkLogKernelInv ha hu)).congr_deriv (by rw [inv_div]; ring)
/-- Blowup `mkLogKernelInv a y → +∞` as `y → 0⁺` for `a ≠ 0`. -/
theorem tendsto_mkLogKernelInv_atTop {a : ℝ} (ha : a ≠ 0) :
    Tendsto (mkLogKernelInv a) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro M
  have hm : max 0 a < max M (max 0 a + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hy₀ := mkLogKernel_pos ha hm
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hy₀))] with y hy
  have hlt := strictAntiOn_mkLogKernelInv ha hy.1 hy₀ hy.2
  rw [mkLogKernelInv_mkLogKernel ha hm] at hlt; exact (le_max_left M (max 0 a + 1)).trans hlt.le
/-- Finite-time blowup instant Eq. (84) for `H₀ = 0, C₀ ≠ 0`. -/
def lerayNonzeroTInf (α C₀ t₀ κ₀ : ℝ) : ℝ :=
  t₀ + c₁ α / C₀ ^ 2 * mkLogKernel (2 * C₀ / c₂ α) κ₀
/-- Definitional expansion of `lerayNonzeroTInf`. -/
theorem lerayNonzeroTInf_def (α C₀ t₀ κ₀ : ℝ) : lerayNonzeroTInf α C₀ t₀ κ₀ =
    t₀ + c₁ α / C₀ ^ 2 * mkLogKernel (2 * C₀ / c₂ α) κ₀ := by rfl
/-- Pointwise evaluation formula for `lerayNonzeroTInf`. -/
@[simp, grind =] theorem lerayNonzeroTInf_apply (α C₀ t₀ κ₀ : ℝ) : lerayNonzeroTInf α C₀ t₀ κ₀ =
    t₀ + c₁ α / C₀ ^ 2 * mkLogKernel (2 * C₀ / c₂ α) κ₀ := by rfl
/-- Expressing `lerayNonzeroTInf` via `X = 2 * sin α / (κ₀ * s₀)`. -/
theorem lerayNonzeroTInf_eq_of_mkCasimir {α β₁ δ₀ s₀ κ₀ t₀ : ℝ}
    (hα : 0 < α ∧ α < Real.pi / 2) (hδ₀ : 0 < δ₀) (hs₀ : 0 < s₀) (hκ₀ : 0 < κ₀)
    (hH₀ : mkHamiltonian β₁ δ₀ s₀ = 0) (hC₀ : mkCasimir α β₁ δ₀ s₀ κ₀ ≠ 0) :
    let C₀ := mkCasimir α β₁ δ₀ s₀ κ₀; let X := 2 * Real.sin α / (κ₀ * s₀)
    lerayNonzeroTInf α C₀ t₀ κ₀ = t₀ + c₁ α / C₀ ^ 2 * (Real.log X + 1 / X - 1) ∧
      t₀ < lerayNonzeroTInf α C₀ t₀ κ₀ := by
  intro C₀ X; have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα
  set a := 2 * C₀ / c₂ α; have ha : a ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hC₀) hc₂.ne'
  have hκa : κ₀ - a = 2 * c₁ α / (c₂ α * s₀) := by
    dsimp only [a, C₀]; rw [mkCasimir_of_mkHamiltonian_eq_zero κ₀ hδ₀ hs₀ hH₀]
    field_simp [hc₂.ne', hs₀.ne']; ring
  have hκ_mem : κ₀ ∈ Ioi (max 0 a) := max_lt hκ₀ (by rw [← sub_pos, hκa]; positivity)
  have h1a : 1 - a / κ₀ = X := by
    dsimp only [X]; rw [show 1 - a / κ₀ = (κ₀ - a) / κ₀ by field_simp [hκ₀.ne'], hκa,
      ← two_mul_c₁_div_c₂ (cos_ne_zero_of_Ioo hα)]; field_simp [hc₂.ne', hκ₀.ne', hs₀.ne']
  rw [lerayNonzeroTInf_apply]
  exact ⟨by rw [mkLogKernel_eq_log_add_inv_sub_one hκ₀.ne'
      ((le_max_right 0 a).trans_lt hκ_mem).ne', h1a],
    by linarith [mul_pos (div_pos hc₁ (sq_pos_iff.mpr hC₀)) (mkLogKernel_pos ha hκ_mem)]⟩
/-- Exact curvature `κ(t)` for `H₀ = 0, C₀ ≠ 0` solving Eq. (83). -/
def lerayNonzeroKappa (α C₀ t₀ κ₀ t : ℝ) : ℝ :=
  mkLogKernelInv (2 * C₀ / c₂ α) (C₀ ^ 2 / c₁ α * (lerayNonzeroTInf α C₀ t₀ κ₀ - t))
/-- Definitional expansion of `lerayNonzeroKappa`. -/
theorem lerayNonzeroKappa_def (α C₀ t₀ κ₀ : ℝ) : lerayNonzeroKappa α C₀ t₀ κ₀ = fun t ↦
    mkLogKernelInv (2 * C₀ / c₂ α) (C₀ ^ 2 / c₁ α * (lerayNonzeroTInf α C₀ t₀ κ₀ - t)) := by rfl
/-- Pointwise evaluation formula for `lerayNonzeroKappa`. -/
@[simp, grind =] theorem lerayNonzeroKappa_apply (α C₀ t₀ κ₀ t : ℝ) :
    lerayNonzeroKappa α C₀ t₀ κ₀ t = mkLogKernelInv (2 * C₀ / c₂ α)
      (C₀ ^ 2 / c₁ α * (lerayNonzeroTInf α C₀ t₀ κ₀ - t)) := by rfl
/-- Exact separation `s(t)` of Eq. (88) for `H₀ = 0, C₀ ≠ 0`. -/
def lerayNonzeroS (α C₀ t₀ κ₀ t : ℝ) : ℝ :=
  2 * c₁ α / (c₂ α * (lerayNonzeroKappa α C₀ t₀ κ₀ t - 2 * C₀ / c₂ α))
/-- Definitional expansion of `lerayNonzeroS`. -/
theorem lerayNonzeroS_def (α C₀ t₀ κ₀ : ℝ) : lerayNonzeroS α C₀ t₀ κ₀ = fun t ↦
    2 * c₁ α / (c₂ α * (lerayNonzeroKappa α C₀ t₀ κ₀ t - 2 * C₀ / c₂ α)) := by rfl
/-- Pointwise evaluation formula for `lerayNonzeroS`. -/
@[simp, grind =] theorem lerayNonzeroS_apply (α C₀ t₀ κ₀ t : ℝ) : lerayNonzeroS α C₀ t₀ κ₀ t =
    2 * c₁ α / (c₂ α * (lerayNonzeroKappa α C₀ t₀ κ₀ t - 2 * C₀ / c₂ α)) := by rfl
/-- Exact core radius `δ(t)` of Eq. (88) for `H₀ = 0, C₀ ≠ 0`. -/
def lerayNonzeroDelta (α β₁ C₀ t₀ κ₀ t : ℝ) : ℝ :=
  lerayNonzeroS α C₀ t₀ κ₀ t * Real.exp (β₁ - 1 / 2)
/-- Definitional expansion of `lerayNonzeroDelta`. -/
theorem lerayNonzeroDelta_def (α β₁ C₀ t₀ κ₀ : ℝ) : lerayNonzeroDelta α β₁ C₀ t₀ κ₀ =
    fun t ↦ lerayNonzeroS α C₀ t₀ κ₀ t * Real.exp (β₁ - 1 / 2) := by rfl
/-- Pointwise evaluation formula for `lerayNonzeroDelta`. -/
@[simp, grind =] theorem lerayNonzeroDelta_apply (α β₁ C₀ t₀ κ₀ t : ℝ) :
    lerayNonzeroDelta α β₁ C₀ t₀ κ₀ t =
      lerayNonzeroS α C₀ t₀ κ₀ t * Real.exp (β₁ - 1 / 2) := by rfl
/-- Implicit quadrature identity Eq. (83) along `lerayNonzeroKappa`. -/
theorem mkLogKernel_lerayNonzeroKappa {α C₀ t₀ κ₀ t : ℝ} (hc₁ : 0 < c₁ α) (hc₂ : c₂ α ≠ 0)
    (hC₀ : C₀ ≠ 0) (ht : t < lerayNonzeroTInf α C₀ t₀ κ₀) :
    mkLogKernel (2 * C₀ / c₂ α) (lerayNonzeroKappa α C₀ t₀ κ₀ t) -
      mkLogKernel (2 * C₀ / c₂ α) κ₀ = -(C₀ ^ 2 / c₁ α) * (t - t₀) := by
  have hdt := sub_pos.mpr ht
  rw [lerayNonzeroKappa_apply, mkLogKernel_mkLogKernelInv (by simp [hC₀, hc₂]) (by positivity),
    lerayNonzeroTInf_apply]
  field_simp [hc₁.ne', hC₀]; ring
private lemma lerayNonzero_kappa_gt {α β₁ δ₀ s₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hδ₀ : 0 < δ₀) (hs₀ : 0 < s₀) (hκ₀ : 0 < κ₀) (hH₀ : mkHamiltonian β₁ δ₀ s₀ = 0) :
    max 0 (2 * mkCasimir α β₁ δ₀ s₀ κ₀ / c₂ α) < κ₀ := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα
  refine max_lt hκ₀ ?_; rw [← sub_pos, mkCasimir_of_mkHamiltonian_eq_zero (α := α) κ₀ hδ₀ hs₀ hH₀,
    show κ₀ - 2 * (c₂ α / 2 * κ₀ - c₁ α / s₀) / c₂ α = 2 * c₁ α / (c₂ α * s₀) by
      field_simp [hc₂.ne', hs₀.ne']; ring]; positivity
private lemma lerayNonzero_pos_of_lt {α C₀ t₀ κ₀ t : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hC₀ : C₀ ≠ 0) (ht : t < lerayNonzeroTInf α C₀ t₀ κ₀) :
    max 0 (2 * C₀ / c₂ α) < lerayNonzeroKappa α C₀ t₀ κ₀ t ∧ 0 < lerayNonzeroS α C₀ t₀ κ₀ t := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα; have hdt := sub_pos.mpr ht
  have hκ : max 0 (2 * C₀ / c₂ α) < lerayNonzeroKappa α C₀ t₀ κ₀ t := by
    rw [lerayNonzeroKappa_apply]
    exact mkLogKernelInv_mem_Ioi (by simp [hC₀, hc₂.ne']) (by positivity)
  refine ⟨hκ, ?_⟩; rw [lerayNonzeroS_apply]
  exact div_pos (by positivity) (mul_pos hc₂ (sub_pos.mpr ((le_max_right 0 _).trans_lt hκ)))
private lemma lerayNonzero_hs_rel (α β₁ C₀ t₀ κ₀ t : ℝ) :
    lerayNonzeroS α C₀ t₀ κ₀ t = lerayNonzeroDelta α β₁ C₀ t₀ κ₀ t * Real.exp (1 / 2 - β₁) := by
  rw [lerayNonzeroDelta_apply, mul_assoc, ← Real.exp_add]; simp
/-- Initial values `(δ(t₀), s(t₀), κ(t₀)) = (δ₀, s₀, κ₀)` for the `H₀ = 0, C₀ ≠ 0` solution. -/
theorem lerayNonzero_t₀ {α β₁ δ₀ s₀ κ₀ t₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hδ₀ : 0 < δ₀) (hs₀ : 0 < s₀) (hκ₀ : 0 < κ₀) (hH₀ : mkHamiltonian β₁ δ₀ s₀ = 0)
    (hC₀ : mkCasimir α β₁ δ₀ s₀ κ₀ ≠ 0) : let C₀ := mkCasimir α β₁ δ₀ s₀ κ₀
    lerayNonzeroKappa α C₀ t₀ κ₀ t₀ = κ₀ ∧ lerayNonzeroS α C₀ t₀ κ₀ t₀ = s₀ ∧
      lerayNonzeroDelta α β₁ C₀ t₀ κ₀ t₀ = δ₀ := by
  intro C₀; have hC₀' : C₀ ≠ 0 := hC₀; have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα
  have hκ_eq : lerayNonzeroKappa α C₀ t₀ κ₀ t₀ = κ₀ := by
    rw [lerayNonzeroKappa_apply, lerayNonzeroTInf_apply, add_sub_cancel_left,
      show C₀ ^ 2 / c₁ α * (c₁ α / C₀ ^ 2 * mkLogKernel (2 * C₀ / c₂ α) κ₀) =
        mkLogKernel (2 * C₀ / c₂ α) κ₀ by field_simp [hc₁.ne', hC₀'],
      mkLogKernelInv_mkLogKernel (div_ne_zero (mul_ne_zero two_ne_zero hC₀') hc₂.ne')
        (lerayNonzero_kappa_gt hα hδ₀ hs₀ hκ₀ hH₀)]
  have hs_eq : lerayNonzeroS α C₀ t₀ κ₀ t₀ = s₀ := by
    rw [lerayNonzeroS_apply, hκ_eq]; dsimp only [C₀]
    rw [mkCasimir_of_mkHamiltonian_eq_zero κ₀ hδ₀ hs₀ hH₀]
    field_simp [hc₁.ne', hc₂.ne', hs₀.ne']; ring
  exact ⟨hκ_eq, hs_eq, by rw [lerayNonzeroDelta_apply, hs_eq,
    (mkHamiltonian_eq_zero_iff hδ₀ hs₀).mp hH₀, mul_assoc, ← Real.exp_add]; simp⟩
/-- Exact `H ≡ 0, C ≡ C₀` solution `(lerayNonzeroDelta, lerayNonzeroS, lerayNonzeroKappa)`. -/
theorem isMKSolution_lerayNonzero {α β₁ C₀ t₀ κ₀ : ℝ}
    (hα : 0 < α ∧ α < Real.pi / 2) (hC₀ : C₀ ≠ 0) :
    IsMKSolution α β₁ (lerayNonzeroDelta α β₁ C₀ t₀ κ₀) (lerayNonzeroS α C₀ t₀ κ₀)
        (lerayNonzeroKappa α C₀ t₀ κ₀) (Ico t₀ (lerayNonzeroTInf α C₀ t₀ κ₀)) ∧
      (∀ t < lerayNonzeroTInf α C₀ t₀ κ₀,
        mkHamiltonian β₁ (lerayNonzeroDelta α β₁ C₀ t₀ κ₀ t) (lerayNonzeroS α C₀ t₀ κ₀ t) = 0) ∧
      (∀ t < lerayNonzeroTInf α C₀ t₀ κ₀, mkCasimir α β₁ (lerayNonzeroDelta α β₁ C₀ t₀ κ₀ t)
        (lerayNonzeroS α C₀ t₀ κ₀ t) (lerayNonzeroKappa α C₀ t₀ κ₀ t) = C₀) := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα
  set a := 2 * C₀ / c₂ α; have ha : a ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hC₀) hc₂.ne'
  refine ⟨(isMKSolution_zero_hamiltonian_iff fun t _ ↦ lerayNonzero_hs_rel α β₁ C₀ t₀ κ₀ t).mpr
    fun t ht ↦ ?_, (fun t ht ↦ (mkHamiltonian_eq_zero_iff
      (by rw [lerayNonzeroDelta_apply]
          exact mul_pos (lerayNonzero_pos_of_lt hα hC₀ ht).2 (Real.exp_pos _))
      (lerayNonzero_pos_of_lt hα hC₀ ht).2).mpr (lerayNonzero_hs_rel α β₁ C₀ t₀ κ₀ t)),
    fun t ht ↦ ?_⟩
  · obtain ⟨hκ_mem, hs_pos⟩ := lerayNonzero_pos_of_lt hα hC₀ ht.2; have hdt := sub_pos.mpr ht.2
    have hdκ : HasDerivAt (lerayNonzeroKappa α C₀ t₀ κ₀)
        (c₁ α * (lerayNonzeroKappa α C₀ t₀ κ₀ t / lerayNonzeroS α C₀ t₀ κ₀ t ^ 2)) t :=
      ((((hasDerivAt_mkLogKernelInv ha (by positivity)).comp t (hasDerivAt_const_mul_sub
        (C₀ ^ 2 / c₁ α) (lerayNonzeroTInf α C₀ t₀ κ₀) t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ (lerayNonzeroKappa_apply ..).symm)).congr_deriv
        (by dsimp only [a]; rw [← lerayNonzeroKappa_apply, lerayNonzeroS_apply]
            field_simp [hc₁.ne', hc₂.ne', hC₀]))
    have hka := (sub_pos.mpr ((le_max_right 0 a).trans_lt hκ_mem)).ne'
    have hds : HasDerivAt (lerayNonzeroS α C₀ t₀ κ₀)
        (-(c₂ α / 2) * lerayNonzeroKappa α C₀ t₀ κ₀ t) t :=
      ((((hdκ.sub_const a).inv hka).const_mul (2 * c₁ α / c₂ α)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by
          rw [lerayNonzeroS_apply, show 2 * C₀ / c₂ α = a from rfl, div_mul_eq_div_div,
            div_eq_mul_inv]; rfl)).congr_deriv (by
          dsimp only [a] at hka ⊢; rw [lerayNonzeroS_apply]
          have hka' : c₂ α * lerayNonzeroKappa α C₀ t₀ κ₀ t - 2 * C₀ ≠ 0 := by
            intro h; apply hka; rw [sub_eq_zero] at h ⊢; field_simp [hc₂.ne']; linarith
          field_simp [hc₁.ne', hc₂.ne', hka, hka'])
    exact ⟨by rw [lerayNonzeroDelta_apply]; positivity, hds.hasDerivWithinAt, hdκ.hasDerivWithinAt⟩
  · obtain ⟨hκ_mem, hs_pos⟩ := lerayNonzero_pos_of_lt hα hC₀ ht
    have hδ : 0 < lerayNonzeroDelta α β₁ C₀ t₀ κ₀ t := by rw [lerayNonzeroDelta_apply]; positivity
    have hka := (sub_pos.mpr ((le_max_right 0 a).trans_lt hκ_mem)).ne'
    rw [mkCasimir_of_mkHamiltonian_eq_zero _ hδ hs_pos ((mkHamiltonian_eq_zero_iff hδ hs_pos).mpr
      (lerayNonzero_hs_rel α β₁ C₀ t₀ κ₀ t)), lerayNonzeroS_apply]
    dsimp only [a] at hka ⊢; field_simp [hc₁.ne', hc₂.ne', hka]; ring
/-- Persistence of `mkAdmissible` on `[t₀, tInf)` when `0 < α < π / 6`, `β₁ < 1 / 2`. -/
theorem mkAdmissible_lerayNonzero {α β₁ δ₀ s₀ κ₀ t₀ t : ℝ} (hα : 0 < α ∧ α < Real.pi / 6)
    (hβ : β₁ < 1 / 2) (hadm : mkAdmissible δ₀ s₀ κ₀) (hH₀ : mkHamiltonian β₁ δ₀ s₀ = 0)
    (hC₀ : mkCasimir α β₁ δ₀ s₀ κ₀ ≠ 0)
    (ht : t ∈ Ico t₀ (lerayNonzeroTInf α (mkCasimir α β₁ δ₀ s₀ κ₀) t₀ κ₀)) :
    let C₀ := mkCasimir α β₁ δ₀ s₀ κ₀
    mkAdmissible (lerayNonzeroDelta α β₁ C₀ t₀ κ₀ t) (lerayNonzeroS α C₀ t₀ κ₀ t)
      (lerayNonzeroKappa α C₀ t₀ κ₀ t) := by
  intro C₀; have hα2 : 0 < α ∧ α < Real.pi / 2 := ⟨hα.1, by linarith [Real.pi_pos]⟩
  have hc₁ := c₁_pos hα2; have hc₂ := c₂_pos hα2; have hcos := cos_ne_zero_of_Ioo hα2
  rw [mkAdmissible_iff] at hadm ⊢
  obtain ⟨hδ₀, hδs₀, hκ₀, hsκ₀⟩ := hadm; have hs₀ := hδ₀.trans hδs₀
  set a := 2 * C₀ / c₂ α; have ha : a ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hC₀) hc₂.ne'
  obtain ⟨hκ_mem, hs_pos⟩ := lerayNonzero_pos_of_lt hα2 hC₀ ht.2
  have hκ_pos := (le_max_left 0 a).trans_lt hκ_mem
  have hka_pos := sub_pos.mpr ((le_max_right 0 a).trans_lt hκ_mem)
  have hδs : lerayNonzeroDelta α β₁ C₀ t₀ κ₀ t < lerayNonzeroS α C₀ t₀ κ₀ t := by
    rw [lerayNonzeroDelta_apply]; nlinarith [Real.exp_lt_one_iff.mpr (by linarith : β₁ - 1 / 2 < 0)]
  have hsκ : lerayNonzeroS α C₀ t₀ κ₀ t * lerayNonzeroKappa α C₀ t₀ κ₀ t < 1 := by
    rw [show lerayNonzeroS α C₀ t₀ κ₀ t * lerayNonzeroKappa α C₀ t₀ κ₀ t = (2 * Real.sin α) *
        (lerayNonzeroKappa α C₀ t₀ κ₀ t / (lerayNonzeroKappa α C₀ t₀ κ₀ t - a)) by
      rw [lerayNonzeroS_apply, ← two_mul_c₁_div_c₂ hcos]; dsimp only [a]
      field_simp [hc₂.ne', hka_pos.ne']]
    have hsin_pos : 0 < 2 * Real.sin α := by
      linarith [Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos])]
    rcases lt_or_gt_of_ne hC₀ with hC_neg | hC_pos
    · have ha_neg : a < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hC_neg) hc₂
      exact (mul_lt_mul_of_pos_left ((div_lt_one hka_pos).mpr (by linarith)) hsin_pos).trans
        (by linarith [sin_lt_half hα])
    · have hκ₀_le : κ₀ ≤ lerayNonzeroKappa α C₀ t₀ κ₀ t := by
        have hdt₀ :=
          sub_pos.mpr (lerayNonzeroTInf_eq_of_mkCasimir (t₀ := t₀) hα2 hδ₀ hs₀ hκ₀ hH₀ hC₀).2
        have hdt := sub_pos.mpr ht.2
        have hcpos : 0 < C₀ ^ 2 / c₁ α := div_pos (sq_pos_iff.mpr hC₀) hc₁
        nth_rw 1 [← (lerayNonzero_t₀ (t₀ := t₀) hα2 hδ₀ hs₀ hκ₀ hH₀ hC₀).1]
        exact (strictAntiOn_mkLogKernelInv ha).antitoneOn (mul_pos hcpos hdt)
          (mul_pos hcpos hdt₀) (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 _) hcpos.le)
      have hκ₀_mem := (le_max_right 0 a).trans_lt (lerayNonzero_kappa_gt hα2 hδ₀ hs₀ hκ₀ hH₀)
      have hrat_le : lerayNonzeroKappa α C₀ t₀ κ₀ t /
          (lerayNonzeroKappa α C₀ t₀ κ₀ t - a) ≤ κ₀ / (κ₀ - a) := by
        rw [div_le_div_iff₀ hka_pos (sub_pos.mpr hκ₀_mem)]; nlinarith [show 0 < a by positivity]
      have h0 : 2 * Real.sin α * (κ₀ / (κ₀ - a)) = s₀ * κ₀ := by
        rw [← two_mul_c₁_div_c₂ hcos]; dsimp only [a, C₀]
        rw [mkCasimir_of_mkHamiltonian_eq_zero κ₀ hδ₀ hs₀ hH₀]; field_simp [hc₂.ne', hs₀.ne']; ring
      exact (mul_le_mul_of_nonneg_left hrat_le hsin_pos.le).trans_lt
        (h0 ▸ (lt_div_iff₀ hκ₀).mp hsκ₀)
  exact ⟨by rw [lerayNonzeroDelta_apply]; positivity, hδs, hκ_pos, (lt_div_iff₀ hκ_pos).mpr hsκ⟩
/-- Blowup `κ(t) → +∞` as `t → tInf⁻` for `H₀ = 0, C₀ ≠ 0`. -/
theorem tendsto_lerayNonzeroKappa_atTop {α C₀ t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hC₀ : C₀ ≠ 0) :
    Tendsto (lerayNonzeroKappa α C₀ t₀ κ₀) (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) atTop :=
  (tendsto_mkLogKernelInv_atTop (div_ne_zero (mul_ne_zero two_ne_zero hC₀) (c₂_pos hα).ne')).comp
    (tendsto_const_mul_sub_nhdsGT (div_pos (sq_pos_iff.mpr hC₀) (c₁_pos hα)))
/-- Repaired late-time product `κ(t) * s(t) → 2 * c₁ α / c₂ α` as `t → tInf⁻`. -/
theorem tendsto_lerayNonzeroKappa_mul_s {α C₀ t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hC₀ : C₀ ≠ 0) : Tendsto (fun t ↦ lerayNonzeroKappa α C₀ t₀ κ₀ t * lerayNonzeroS α C₀ t₀ κ₀ t)
      (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) (𝓝 (2 * c₁ α / c₂ α)) := by
  have hc₂ := c₂_pos hα; set a := 2 * C₀ / c₂ α
  have hκ_top := tendsto_lerayNonzeroKappa_atTop (t₀ := t₀) (κ₀ := κ₀) hα hC₀
  have hlim : Tendsto (fun t ↦ (2 * c₁ α / c₂ α) / (1 - a / lerayNonzeroKappa α C₀ t₀ κ₀ t))
      (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) (𝓝 (2 * c₁ α / c₂ α)) :=
    ((tendsto_const_nhds (x := 2 * c₁ α / c₂ α)).div (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop hκ_top)) (by norm_num : (1 : ℝ) - 0 ≠ 0)).trans_eq (by simp)
  refine hlim.congr' ?_
  filter_upwards [hκ_top.eventually (eventually_gt_atTop (max 0 a))] with t ht
  have hκ0 := ((le_max_left 0 a).trans_lt ht).ne'
  have hka := (sub_pos.mpr ((le_max_right 0 a).trans_lt ht)).ne'
  rw [lerayNonzeroS_apply]; dsimp only [a] at hka ⊢; field_simp [hc₂.ne', hκ0, hka]
/-- Repaired late-time product `κ(t) * s(t) → 2 * sin α` as `t → tInf⁻`. -/
theorem tendsto_lerayNonzeroKappa_mul_s_sin {α C₀ t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hC₀ : C₀ ≠ 0) : Tendsto (fun t ↦ lerayNonzeroKappa α C₀ t₀ κ₀ t * lerayNonzeroS α C₀ t₀ κ₀ t)
      (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) (𝓝 (2 * Real.sin α)) := by
  simpa only [two_mul_c₁_div_c₂ (cos_ne_zero_of_Ioo hα)] using
    tendsto_lerayNonzeroKappa_mul_s (t₀ := t₀) (κ₀ := κ₀) hα hC₀
private lemma abs_log_sub_add_div_sub_sq_le {v : ℝ} (hv : |v| ≤ 1 / 2) :
    |Real.log (1 - v) + v / (1 - v) - v ^ 2 / 2| ≤ 12 * |v| ^ 3 := by
  let φ : ℝ → ℝ := fun u ↦ Real.log (1 - u) + u / (1 - u) - u ^ 2 / 2
  have hξv : ∀ ξ ∈ uIcc 0 v, |ξ| ≤ |v| := fun ξ hξ ↦ abs_le.mpr (by
    rcases mem_uIcc.mp hξ with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;>
      linarith [neg_abs_le v, le_abs_self v])
  have hd : ∀ ξ ∈ uIcc 0 v, HasDerivWithinAt φ (ξ ^ 2 * (2 - ξ) / (1 - ξ) ^ 2) (uIcc 0 v) ξ :=
    fun ξ hξ ↦ by
      have h1ξ : 1 - ξ ≠ 0 := by linarith [(abs_le.mp ((hξv ξ hξ).trans hv)).2]
      exact ((((Real.hasDerivAt_log h1ξ).comp ξ ((hasDerivAt_id' ξ).const_sub 1)).add
        ((hasDerivAt_id' ξ).div ((hasDerivAt_id' ξ).const_sub 1) h1ξ)).sub
        ((hasDerivAt_pow 2 ξ).div_const 2)).hasDerivWithinAt.congr_deriv
        (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [h1ξ]; ring)
  have hbd : ∀ ξ ∈ uIcc 0 v, ‖ξ ^ 2 * (2 - ξ) / (1 - ξ) ^ 2‖ ≤ 12 * v ^ 2 := fun ξ hξ ↦ by
    have hξa := abs_le.mp ((hξv ξ hξ).trans hv); have hsq : ξ ^ 2 ≤ v ^ 2 := sq_le_sq.mpr (hξv ξ hξ)
    have hden : (1 / 4 : ℝ) ≤ (1 - ξ) ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg ξ) (by linarith)) (sq_nonneg _)),
      div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ξ, sq_nonneg v]
  have hmvt := (convex_Icc (0 ⊓ v) (0 ⊔ v)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    left_mem_uIcc right_mem_uIcc
  rw [show φ 0 = 0 by simp [φ], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
    ← sq_abs v] at hmvt
  linarith [show 12 * |v| ^ 2 * |v| = 12 * |v| ^ 3 by ring]
/-- Late-time Leray Eq. (89): `κ(t)⁻¹ / √(c₂²/(2c₁) * (tInf - t)) → 1`. -/
theorem tendsto_lerayNonzeroKappa_inv_div_sqrt {α C₀ t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hC₀ : C₀ ≠ 0) : Tendsto (fun t ↦ (lerayNonzeroKappa α C₀ t₀ κ₀ t)⁻¹ /
        Real.sqrt (c₂ α ^ 2 / (2 * c₁ α) * (lerayNonzeroTInf α C₀ t₀ κ₀ - t)))
      (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) (𝓝 1) := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα; set a := 2 * C₀ / c₂ α
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hC₀) hc₂.ne'
  have hκ_top := tendsto_lerayNonzeroKappa_atTop (t₀ := t₀) (κ₀ := κ₀) hα hC₀
  have hrem : Tendsto (fun t ↦ c₂ α ^ 2 / (2 * C₀ ^ 2) * lerayNonzeroKappa α C₀ t₀ κ₀ t ^ 2 *
      (mkLogKernel a (lerayNonzeroKappa α C₀ t₀ κ₀ t) -
        (a / lerayNonzeroKappa α C₀ t₀ κ₀ t) ^ 2 / 2))
      (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := c₂ α ^ 2 / (2 * C₀ ^ 2) * (12 * |a| ^ 3))).div_atTop hκ_top)
    filter_upwards [hκ_top.eventually (eventually_gt_atTop (max 0 (2 * |a|)))] with t ht
    set κ := lerayNonzeroKappa α C₀ t₀ κ₀ t; have hκ0 := (le_max_left 0 _).trans_lt ht
    have hbd := abs_log_sub_add_div_sub_sq_le (v := a / κ) (by
      rw [abs_div, abs_of_pos hκ0, div_le_iff₀ hκ0]; linarith [(le_max_right 0 _).trans_lt ht])
    rw [show Real.log (1 - a / κ) + (a / κ) / (1 - a / κ) = mkLogKernel a κ by
      rw [mkLogKernel_apply]; field_simp [hκ0.ne']] at hbd
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < c₂ α ^ 2 / (2 * C₀ ^ 2)),
      abs_of_pos (sq_pos_of_pos hκ0), mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (sq_nonneg _))
      (by positivity)).trans_eq ?_
    rw [abs_div, abs_of_pos hκ0, div_pow]; field_simp [hκ0.ne']
  have hprod_lim : Tendsto (fun t ↦ c₂ α ^ 2 / (2 * c₁ α) * (lerayNonzeroTInf α C₀ t₀ κ₀ - t) *
      lerayNonzeroKappa α C₀ t₀ κ₀ t ^ 2) (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) (𝓝 1) := by
    refine Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hrem)
    have hκ0 := ((le_max_left 0 a).trans_lt (lerayNonzero_pos_of_lt hα hC₀ ht).1).ne'
    have hk : mkLogKernel a (lerayNonzeroKappa α C₀ t₀ κ₀ t) =
        C₀ ^ 2 / c₁ α * (lerayNonzeroTInf α C₀ t₀ κ₀ - t) := by
      rw [lerayNonzeroKappa_apply]
      exact mkLogKernel_mkLogKernelInv ha
        (mul_pos (div_pos (sq_pos_iff.mpr hC₀) hc₁) (sub_pos.mpr ht))
    rw [hk]; dsimp only [a]; field_simp [hc₁.ne', hc₂.ne', hC₀, hκ0]; ring
  have hinv : Tendsto (fun t ↦ (Real.sqrt (c₂ α ^ 2 / (2 * c₁ α) *
      (lerayNonzeroTInf α C₀ t₀ κ₀ - t) * lerayNonzeroKappa α C₀ t₀ κ₀ t ^ 2))⁻¹)
      (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) (𝓝 1) :=
    ((Real.continuous_sqrt.tendsto 1 |>.comp hprod_lim).inv₀
      (by norm_num : Real.sqrt 1 ≠ 0)).trans_eq (by simp)
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hκ_top.eventually (eventually_gt_atTop 0)] with t ht hκ
  have hdt := sub_pos.mpr ht
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hκ.le, mul_inv, mul_comm, ← div_eq_mul_inv]
/-- Late-time Leray Eq. (90): `s(t) / √(2 * c₁ α * (tInf - t)) → 1`. -/
theorem tendsto_lerayNonzeroS_div_sqrt {α C₀ t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hC₀ : C₀ ≠ 0) : Tendsto (fun t ↦ lerayNonzeroS α C₀ t₀ κ₀ t /
        Real.sqrt (2 * c₁ α * (lerayNonzeroTInf α C₀ t₀ κ₀ - t)))
      (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) (𝓝 1) := by
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα
  have hmul := ((tendsto_lerayNonzeroKappa_mul_s (t₀ := t₀) (κ₀ := κ₀) hα hC₀).mul
    (tendsto_lerayNonzeroKappa_inv_div_sqrt (t₀ := t₀) (κ₀ := κ₀) hα hC₀)).div_const
      (2 * c₁ α / c₂ α)
  rw [mul_one, div_self (div_ne_zero (mul_ne_zero two_ne_zero hc₁.ne') hc₂.ne')] at hmul
  refine hmul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
  have hdt := sub_pos.mpr ht
  have hκ0 := ((le_max_left 0 _).trans_lt (lerayNonzero_pos_of_lt hα hC₀ ht).1).ne'
  rw [show Real.sqrt (c₂ α ^ 2 / (2 * c₁ α) * (lerayNonzeroTInf α C₀ t₀ κ₀ - t)) =
      c₂ α / (2 * c₁ α) * Real.sqrt (2 * c₁ α * (lerayNonzeroTInf α C₀ t₀ κ₀ - t)) by
    rw [show c₂ α ^ 2 / (2 * c₁ α) * (lerayNonzeroTInf α C₀ t₀ κ₀ - t) = (c₂ α / (2 * c₁ α)) ^ 2 *
      (2 * c₁ α * (lerayNonzeroTInf α C₀ t₀ κ₀ - t)) by field_simp [hc₁.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  field_simp [hc₁.ne', hc₂.ne', hκ0, (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hc₁) hdt)).ne']
/-- Late-time Leray Eq. (90) for `δ`: `δ(t) / (exp(β₁ - 1/2) * √(2c₁(tInf - t))) → 1`. -/
theorem tendsto_lerayNonzeroDelta_div_sqrt {α β₁ C₀ t₀ κ₀ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hC₀ : C₀ ≠ 0) : Tendsto (fun t ↦ lerayNonzeroDelta α β₁ C₀ t₀ κ₀ t /
        (Real.exp (β₁ - 1 / 2) * Real.sqrt (2 * c₁ α * (lerayNonzeroTInf α C₀ t₀ κ₀ - t))))
      (𝓝[<] (lerayNonzeroTInf α C₀ t₀ κ₀)) (𝓝 1) := by
  refine (tendsto_lerayNonzeroS_div_sqrt (t₀ := t₀) (κ₀ := κ₀) hα hC₀).congr fun t ↦ ?_
  rw [lerayNonzeroDelta_apply, mul_comm (Real.exp (β₁ - 1 / 2)),
    mul_div_mul_right _ _ (Real.exp_pos _).ne']

end LerayNonzero

/-! ### General small-`δ` analysis -/
section GeneralAnalysis

/-- Integration-by-parts identity Eq. (94): `(d/dx)(x erf x + exp(-x²)/√π) = erf x`. -/
theorem hasDerivAt_erf_id_add_exp (x : ℝ) :
    HasDerivAt (fun t ↦ t * TauCeti.Real.erf t + Real.exp (-t ^ 2) / Real.sqrt Real.pi)
      (TauCeti.Real.erf x) x := by
  refine (((hasDerivAt_id' x).mul (TauCeti.Real.hasDerivAt_erf x)).add (((hasDerivAt_pow 2
    x).neg.exp).div_const (Real.sqrt Real.pi))).congr_deriv ?_
  dsimp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, id_eq]
  simp only [Nat.add_one_sub_one, pow_one]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
/-- Analytic coefficient `f(u)` in Eq. (96) written globally via `Real.gaussianErfFactor`. -/
def mkSmallF (α β₁ H₀ u : ℝ) : ℝ := c₁ α * Real.exp (-2 * H₀ * u + 2 * β₁ - 1) *
  (4 * H₀ * u * Real.gaussianErfFactor (2 * H₀ * u) + Real.exp (-2 * H₀ * u))
/-- Definitional expansion of `mkSmallF`. -/
theorem mkSmallF_def (α β₁ H₀ : ℝ) : mkSmallF α β₁ H₀ = fun u ↦ c₁ α *
    Real.exp (-2 * H₀ * u + 2 * β₁ - 1) *
      (4 * H₀ * u * Real.gaussianErfFactor (2 * H₀ * u) + Real.exp (-2 * H₀ * u)) := by rfl
/-- Pointwise evaluation formula for `mkSmallF`. -/
@[simp, grind =] theorem mkSmallF_apply (α β₁ H₀ u : ℝ) : mkSmallF α β₁ H₀ u = c₁ α *
    Real.exp (-2 * H₀ * u + 2 * β₁ - 1) *
      (4 * H₀ * u * Real.gaussianErfFactor (2 * H₀ * u) + Real.exp (-2 * H₀ * u)) := by rfl
/-- Value `mkSmallF α β₁ H₀ 0 = c₁ α * exp (2 * β₁ - 1)`. -/
theorem mkSmallF_zero (α β₁ H₀ : ℝ) : mkSmallF α β₁ H₀ 0 = c₁ α * Real.exp (2 * β₁ - 1) := by simp
/-- Analytic coefficient `g(u)` in Eq. (97). -/
def mkSmallG (β₁ H₀ C₀ u : ℝ) : ℝ := -Real.sqrt 2 * C₀ * Real.exp (-2 * H₀ * u + β₁ - 1 / 2)
/-- Definitional expansion of `mkSmallG`. -/
theorem mkSmallG_def (β₁ H₀ C₀ : ℝ) :
    mkSmallG β₁ H₀ C₀ = fun u ↦ -Real.sqrt 2 * C₀ * Real.exp (-2 * H₀ * u + β₁ - 1 / 2) := by rfl
/-- Pointwise evaluation formula for `mkSmallG`. -/
@[simp, grind =] theorem mkSmallG_apply (β₁ H₀ C₀ u : ℝ) :
    mkSmallG β₁ H₀ C₀ u = -Real.sqrt 2 * C₀ * Real.exp (-2 * H₀ * u + β₁ - 1 / 2) := by rfl
/-- Value `mkSmallG β₁ H₀ C₀ 0 = -√2 * C₀ * exp (β₁ - 1 / 2)`. -/
theorem mkSmallG_zero (β₁ H₀ C₀ : ℝ) :
    mkSmallG β₁ H₀ C₀ 0 = -Real.sqrt 2 * C₀ * Real.exp (β₁ - 1 / 2) := by simp
/-- Error-function form Eq. (96) of `mkSmallF` whenever `0 ≤ 2 * H₀ * u`. -/
theorem mkSmallF_eq_erf {α β₁ H₀ u : ℝ} (hu : 0 ≤ 2 * H₀ * u) :
    mkSmallF α β₁ H₀ u = c₁ α * Real.exp (-2 * H₀ * u + 2 * β₁ - 1) *
      (Real.sqrt (2 * Real.pi * H₀ * u) * TauCeti.Real.erf (Real.sqrt (2 * H₀ * u)) +
        Real.exp (-2 * H₀ * u)) := by
  have h := sqrt_pi_mul_erf_eq (c := 1) hu; rw [one_mul, one_pow, one_mul, mul_one] at h
  rw [mkSmallF_apply, show 2 * Real.pi * H₀ * u = Real.pi * (2 * H₀ * u) by ring, h]; ring_nf
/-- Smoothness `C^∞` of `mkSmallF α β₁ H₀` on `ℝ`. -/
theorem contDiff_mkSmallF (α β₁ H₀ : ℝ) : ContDiff ℝ ∞ (mkSmallF α β₁ H₀) := by
  rw [mkSmallF_def]
  exact (contDiff_const.mul (((contDiff_const.mul contDiff_id).add contDiff_const).sub
    contDiff_const |>.exp)).mul (((contDiff_const.mul contDiff_id).mul
    (Real.contDiff_gaussianErfFactor.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul contDiff_id).exp)
/-- Smoothness `C^∞` of `mkSmallG β₁ H₀ C₀` on `ℝ`. -/
theorem contDiff_mkSmallG (β₁ H₀ C₀ : ℝ) : ContDiff ℝ ∞ (mkSmallG β₁ H₀ C₀) := by
  rw [mkSmallG_def]; fun_prop
/-- Transformed ODE `\dot u = √u * g(u) - f(u)` for `u = δ ^ 2 / 2` along `IsMKSolution`. -/
theorem IsMKSolution.hasDerivWithinAt_half_delta_sq {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsMKSolution α β₁ δ s κ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    let H₀ := mkHamiltonian β₁ (δ t₀) (s t₀); let C₀ := mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀)
    HasDerivWithinAt (fun τ ↦ δ τ ^ 2 / 2) (Real.sqrt (δ t ^ 2 / 2) *
      mkSmallG β₁ H₀ C₀ (δ t ^ 2 / 2) - mkSmallF α β₁ H₀ (δ t ^ 2 / 2)) I t := by
  intro H₀ C₀; have hδ := hsol.delta_pos ht
  refine (((hsol.hasDerivWithinAt_delta_reduced hI ht₀ ht).pow 2).div_const 2).congr_deriv ?_
  dsimp only [H₀, C₀]; set H := mkHamiltonian β₁ (δ t₀) (s t₀)
  set C := mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀)
  rw [mkSmallG_apply, mkSmallF_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hδ.le,
    show -2 * H * (δ t ^ 2 / 2) + β₁ - 1 / 2 = -δ t ^ 2 * H + β₁ - 1 / 2 by ring,
    show -2 * H * (δ t ^ 2 / 2) + 2 * β₁ - 1 = -δ t ^ 2 * H + 2 * β₁ - 1 by ring,
    show 2 * H * (δ t ^ 2 / 2) = δ t ^ 2 * H by ring,
    show 4 * H * (δ t ^ 2 / 2) = 2 * H * δ t ^ 2 by ring,
    show -2 * H * (δ t ^ 2 / 2) = -δ t ^ 2 * H by ring,
    show δ t / Real.sqrt 2 * (-Real.sqrt 2 * C * Real.exp (-δ t ^ 2 * H + β₁ - 1 / 2)) =
      -δ t * C * Real.exp (-δ t ^ 2 * H + β₁ - 1 / 2) by
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']]
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  set E0 := Real.exp (-δ t ^ 2 * H); set E1 := Real.exp (-δ t ^ 2 * H + β₁ - 1 / 2)
  set E2 := Real.exp (β₁ - 1 / 2); set E3 := Real.exp (-δ t ^ 2 * H + 2 * β₁ - 1)
  have he1 : E1 * E1 = E3 * E0 := by
    dsimp [E0, E1, E3]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he2 : E2 * E1 = E3 := by dsimp [E1, E2, E3]; rw [← Real.exp_add]; congr 1; ring
  field_simp [hδ.ne']
  linear_combination -2 * c₁ α * δ t ^ 2 * H * Real.gaussianErfFactor (δ t ^ 2 * H) * he2 -
    c₁ α * he1
/-- Positivity of `mkSmallF α β₁ H₀ u` whenever `0 < c₁ α` and `-1 / 2 ≤ 2 * H₀ * u`. -/
theorem mkSmallF_pos_of_le {α β₁ H₀ u : ℝ} (hc₁ : 0 < c₁ α) (hy : -1 / 2 ≤ 2 * H₀ * u) :
    0 < mkSmallF α β₁ H₀ u := by
  have he : Real.exp (-2 * H₀ * u) * Real.exp (2 * H₀ * u) = 1 := by rw [← Real.exp_add]; simp
  rw [mkSmallF_apply, show 4 * H₀ * u * Real.gaussianErfFactor (2 * H₀ * u) +
      Real.exp (-2 * H₀ * u) = Real.exp (-2 * H₀ * u) * (1 + 2 * (2 * H₀ * u) *
      Real.exp (2 * H₀ * u) * Real.gaussianErfFactor (2 * H₀ * u)) by
    linear_combination -4 * H₀ * u * Real.gaussianErfFactor (2 * H₀ * u) * he]
  exact mul_pos (by positivity) (mul_pos (Real.exp_pos _)
    (Real.one_add_two_mul_exp_mul_gaussianErfFactor_pos hy))
/-- Positivity of `mkSmallF α β₁ H₀ u` for `0 < c₁ α`, `0 ≤ H₀`, and `0 ≤ u`. -/
theorem mkSmallF_pos_of_nonneg {α β₁ H₀ u : ℝ} (hc₁ : 0 < c₁ α) (hH : 0 ≤ H₀) (hu : 0 ≤ u) :
    0 < mkSmallF α β₁ H₀ u := mkSmallF_pos_of_le hc₁ (by nlinarith)
/-- Positivity of `mkSmallF α β₁ (mkHamiltonian β₁ δ s)` on `[0, δ²/2]`. -/
theorem mkSmallF_pos_of_lt {α β₁ δ s u : ℝ} (hc₁ : 0 < c₁ α) (hβ : 0 ≤ β₁)
    (hδ : 0 < δ) (hδs : δ < s) (hu : u ∈ Icc 0 (δ ^ 2 / 2)) :
    0 < mkSmallF α β₁ (mkHamiltonian β₁ δ s) u := by
  refine mkSmallF_pos_of_le hc₁ ?_; have hlam := mkLambda_pos_log hβ hδ hδs
  have hH_ge : -(1 / 2 : ℝ) < δ ^ 2 * mkHamiltonian β₁ δ s := by
    rw [mkHamiltonian_def, mul_div_cancel₀ _ (sq_pos_of_pos hδ).ne']; linarith
  rcases le_total 0 (mkHamiltonian β₁ δ s) with hH0 | hH0 <;> nlinarith [hu.1, hu.2]
/-- `mkSmallF α β₁ H₀` is strictly antitone on `[0, ∞)` whenever `0 < c₁ α` and `H₀ ≠ 0`. -/
theorem strictAntiOn_mkSmallF {α β₁ H₀ : ℝ} (hc₁ : 0 < c₁ α) (hH : H₀ ≠ 0) :
    StrictAntiOn (mkSmallF α β₁ H₀) (Ici 0) := by
  let h : ℝ → ℝ := fun y ↦ Real.exp (-y) * (2 * y * Real.gaussianErfFactor y + Real.exp (-y))
  have hh_deriv : ∀ y : ℝ, HasDerivAt h (-2 * y * Real.exp (-y) *
      ∫ t in (0 : ℝ)..1, (1 - t ^ 2) * Real.exp (-y * t ^ 2)) y := fun y ↦ by
    have he : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_neg y).exp
    have hφ := (Real.differentiable_gaussianErfFactor y).hasDerivAt
    have hsub_int : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) * Real.exp (-y * t ^ 2) =
        Real.gaussianErfFactor y + deriv Real.gaussianErfFactor y := by
      rw [Real.gaussianErfFactor_def y, Real.deriv_gaussianErfFactor]; dsimp only
      rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable
        (by fun_prop) 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    refine (he.mul ((((hasDerivAt_id' y).const_mul 2).mul hφ).add he)).congr_deriv ?_
    rw [hφ.deriv, hsub_int]; dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
    linear_combination 2 * Real.exp (-y) * (by linarith [Real.ode_gaussianErfFactor y] :
      2 * y * deriv Real.gaussianErfFactor y + Real.gaussianErfFactor y = Real.exp (-y))
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (contDiff_mkSmallF α β₁ H₀).continuous.continuousOn fun u hu ↦ ?_
  rw [interior_Ici] at hu; have hu0 : 0 < u := hu
  have hd : HasDerivAt (mkSmallF α β₁ H₀) (c₁ α * Real.exp (2 * β₁ - 1) * ((-2 * (2 * H₀ * u) *
      Real.exp (-(2 * H₀ * u)) * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) *
      Real.exp (-(2 * H₀ * u) * t ^ 2)) * (2 * H₀))) u :=
    (((hh_deriv (2 * H₀ * u)).comp u (by simpa using (hasDerivAt_id' u).const_mul (2 * H₀)))
      |>.const_mul (c₁ α * Real.exp (2 * β₁ - 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by
        rw [mkSmallF_apply]; dsimp only [h, Function.comp_apply]
        rw [show 4 * H₀ * v = 2 * (2 * H₀ * v) by ring, show -2 * H₀ * v = -(2 * H₀ * v) by ring,
          show Real.exp (-(2 * H₀ * v) + 2 * β₁ - 1) = Real.exp (2 * β₁ - 1) *
            Real.exp (-(2 * H₀ * v)) by rw [← Real.exp_add]; congr 1; ring]; ring)
  have hI_pos : 0 < ∫ t in (0 : ℝ)..1, (1 - t ^ 2) * Real.exp (-(2 * H₀ * u) * t ^ 2) :=
    intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop)) (fun t ht ↦
      mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2)) (Real.exp_pos _).le)
      ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩
  rw [hd.deriv]; linarith [mul_pos (by have := sq_pos_iff.mpr hH; positivity : 0 < 8 * c₁ α *
    Real.exp (2 * β₁ - 1) * H₀ ^ 2 * u * Real.exp (-(2 * H₀ * u))) hI_pos]
/-- Repaired difference derivative for Eq. (99) along positive solutions `u₁, u₂`. -/
theorem hasDerivWithinAt_sqrt_diff_sq {f₀ g₀ : ℝ} {u₁ u₂ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hu₁ : 0 < u₁ t) (hu₂ : 0 < u₂ t)
    (hd₁ : HasDerivWithinAt u₁ (Real.sqrt (u₁ t) * g₀ - f₀) I t)
    (hd₂ : HasDerivWithinAt u₂ (Real.sqrt (u₂ t) * g₀ - f₀) I t) :
    HasDerivWithinAt (fun τ ↦ (Real.sqrt (u₁ τ) - Real.sqrt (u₂ τ)) ^ 2)
      (f₀ / Real.sqrt (u₁ t * u₂ t) * (Real.sqrt (u₁ t) - Real.sqrt (u₂ t)) ^ 2) I t := by
  refine ((((Real.hasDerivAt_sqrt hu₁.ne').comp_hasDerivWithinAt t hd₁).sub
    ((Real.hasDerivAt_sqrt hu₂.ne').comp_hasDerivWithinAt t hd₂)).pow 2).congr_deriv ?_
  dsimp only [Pi.sub_apply, Function.comp_apply]; rw [Real.sqrt_mul hu₁.le]
  field_simp [(Real.sqrt_pos.mpr hu₁).ne', (Real.sqrt_pos.mpr hu₂).ne']; ring
/-- Uniqueness for positive solutions of Eq. (99) coinciding at a point `t₀ ∈ I`. -/
theorem nearOrigin_eq_of_coincide {f₀ g₀ : ℝ} {u₁ u₂ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hu₁ : ∀ t ∈ I, 0 < u₁ t ∧ HasDerivWithinAt u₁ (Real.sqrt (u₁ t) * g₀ - f₀) I t)
    (hu₂ : ∀ t ∈ I, 0 < u₂ t ∧ HasDerivWithinAt u₂ (Real.sqrt (u₂ t) * g₀ - f₀) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (heq : u₁ t₀ = u₂ t₀) : u₁ t = u₂ t := by
  let D : ℝ → ℝ := fun τ ↦ (Real.sqrt (u₁ τ) - Real.sqrt (u₂ τ)) ^ 2
  have hsubI := hI.ordConnected.uIcc_subset ht₀ ht
  have hD : ∀ τ ∈ uIcc t₀ t, HasDerivWithinAt D
      (f₀ / Real.sqrt (u₁ τ * u₂ τ) * D τ) (uIcc t₀ t) τ := fun τ hτ ↦
    (hasDerivWithinAt_sqrt_diff_sq (hu₁ τ (hsubI hτ)).1 (hu₂ τ (hsubI hτ)).1
      (hu₁ τ (hsubI hτ)).2 (hu₂ τ (hsubI hτ)).2).mono hsubI
  obtain ⟨τm, _, hτm⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc (show ContinuousOn
      (fun τ ↦ |f₀ / Real.sqrt (u₁ τ * u₂ τ)|) (uIcc t₀ t) from
    (continuousOn_const.div (Real.continuous_sqrt.continuousOn.comp (fun τ hτ ↦
      ((hu₁ τ (hsubI hτ)).2.continuousWithinAt.mono hsubI).mul
      ((hu₂ τ (hsubI hτ)).2.continuousWithinAt.mono hsubI)) (mapsTo_univ _ _))
      fun τ hτ ↦ (Real.sqrt_pos.mpr (mul_pos (hu₁ τ (hsubI hτ)).1
        (hu₂ τ (hsubI hτ)).1)).ne').abs)
  set M := |f₀ / Real.sqrt (u₁ τm * u₂ τm)|
  have hE : ∀ (σ a b : ℝ), Icc a b ⊆ uIcc t₀ t → ContinuousOn (fun τ ↦
      Real.exp (σ * M * τ) * D τ) (Icc a b) ∧ ∀ τ ∈ interior (Icc a b), HasDerivWithinAt
      (fun τ ↦ Real.exp (σ * M * τ) * D τ) (Real.exp (σ * M * τ) *
      (f₀ / Real.sqrt (u₁ τ * u₂ τ) + σ * M) * D τ) (interior (Icc a b)) τ :=
    fun σ a b hsub ↦ ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)
      |>.continuousOn).mul fun τ hτ ↦ (hD τ (hsub hτ)).continuousWithinAt.mono hsub, fun τ hτ ↦
        ((((hasDerivAt_id' τ).const_mul (σ * M)).exp.hasDerivWithinAt.mul ((hD τ
          (hsub (interior_subset hτ))).mono (interior_subset.trans hsub))).congr
          (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)⟩
  have hD0 : D t₀ = 0 := by simp [D, heq]
  have hDt : D t ≤ 0 := by
    rcases le_total t₀ t with hle | hle
    · have hs : Icc t₀ t ⊆ uIcc t₀ t := by rw [uIcc_of_le hle]
      have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t) (hE (-1) t₀ t hs).1
        (hE (-1) t₀ t hs).2 (fun τ hτ ↦ mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith
            [(abs_le.mp (hτm (hs (interior_subset hτ)))).2])) (sq_nonneg _)) ⟨le_rfl, hle⟩
        ⟨hle, le_rfl⟩ hle
      dsimp only at h; rw [hD0, mul_zero] at h
      exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
    · have hs : Icc t t₀ ⊆ uIcc t₀ t := by rw [uIcc_comm, uIcc_of_le hle]
      have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t t₀) (hE 1 t t₀ hs).1
        (hE 1 t t₀ hs).2 (fun τ hτ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith
          [(abs_le.mp (hτm (hs (interior_subset hτ)))).1])) (sq_nonneg _)) ⟨le_rfl, hle⟩
        ⟨hle, le_rfl⟩ hle
      dsimp only at h; rw [hD0, mul_zero] at h
      exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  have h1 := congrArg (· ^ 2) (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hDt (sq_nonneg _))))
  rwa [Real.sq_sqrt (hu₁ t ht).1.le, Real.sq_sqrt (hu₂ t ht).1.le] at h1
/-- Near-origin implicit quadrature potential Eq. (102) for `\dot u = √u * g₀ - f₀`. -/
def mkNearOriginPhi (f₀ g₀ u : ℝ) : ℝ :=
  2 / g₀ * (Real.sqrt u + f₀ / g₀ * Real.log (1 - Real.sqrt u * g₀ / f₀))
/-- Definitional expansion of `mkNearOriginPhi`. -/
theorem mkNearOriginPhi_def (f₀ g₀ : ℝ) : mkNearOriginPhi f₀ g₀ =
    fun u ↦ 2 / g₀ * (Real.sqrt u + f₀ / g₀ * Real.log (1 - Real.sqrt u * g₀ / f₀)) := by rfl
/-- Pointwise evaluation formula for `mkNearOriginPhi`. -/
@[simp, grind =] theorem mkNearOriginPhi_apply (f₀ g₀ u : ℝ) : mkNearOriginPhi f₀ g₀ u =
    2 / g₀ * (Real.sqrt u + f₀ / g₀ * Real.log (1 - Real.sqrt u * g₀ / f₀)) := by rfl
/-- Derivative of `mkNearOriginPhi f₀ g₀` at `0 < u` when `f₀, g₀, 1 - √u * g₀ / f₀ ≠ 0`. -/
theorem hasDerivAt_mkNearOriginPhi {f₀ g₀ u : ℝ} (hf₀ : f₀ ≠ 0) (hg₀ : g₀ ≠ 0)
    (hu : 0 < u) (hne : 1 - Real.sqrt u * g₀ / f₀ ≠ 0) :
    HasDerivAt (mkNearOriginPhi f₀ g₀) (1 / (Real.sqrt u * g₀ - f₀)) u := by
  have hs := Real.hasDerivAt_sqrt hu.ne'
  have harg : HasDerivAt (fun v ↦ 1 - Real.sqrt v * g₀ / f₀) (-(g₀ / f₀ / (2 * Real.sqrt u))) u :=
    (((hs.mul_const (g₀ / f₀)).const_sub 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  refine ((hs.add (((Real.hasDerivAt_log hne).comp u harg).const_mul (f₀ / g₀))).const_mul (2 / g₀)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦
      (mkNearOriginPhi_apply f₀ g₀ v).symm)).congr_deriv ?_
  have hfg : Real.sqrt u * g₀ - f₀ ≠ 0 :=
    fun h ↦ hne (by rw [sub_eq_zero, eq_div_iff hf₀]; linarith)
  have h1 : f₀ - g₀ * Real.sqrt u ≠ 0 := fun h ↦ hfg (by linarith)
  have h2 : -f₀ + g₀ * Real.sqrt u ≠ 0 := fun h ↦ hfg (by linarith)
  have h3 : g₀ * Real.sqrt u - f₀ ≠ 0 := fun h ↦ hfg (by linarith)
  field_simp [hf₀, hg₀, (Real.sqrt_pos.mpr hu).ne', hne, hfg, h1, h2, h3]; ring
/-- Implicit quadrature solution Eq. (102) of `\dot u = √u * g₀ - f₀` on convex `I`. -/
theorem nearOrigin_quadrature_eq {f₀ g₀ : ℝ} {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf₀ : f₀ ≠ 0) (hg₀ : g₀ ≠ 0) (hu : ∀ t ∈ I, 0 < u t ∧ 1 - Real.sqrt (u t) * g₀ / f₀ ≠ 0 ∧
      HasDerivWithinAt u (Real.sqrt (u t) * g₀ - f₀) I t) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    mkNearOriginPhi f₀ g₀ (u t) - mkNearOriginPhi f₀ g₀ (u t₀) = t - t₀ := by
  have hnorm := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (fun τ hτ ↦ by
    obtain ⟨huτ, hneτ, hdτ⟩ := hu τ hτ
    refine (((hasDerivAt_mkNearOriginPhi hf₀ hg₀ huτ hneτ).comp_hasDerivWithinAt τ hdτ).sub
      (hasDerivWithinAt_id τ I)).congr_deriv ?_
    change 1 / (Real.sqrt (u τ) * g₀ - f₀) * (Real.sqrt (u τ) * g₀ - f₀) - 1 = 0
    rw [one_div_mul_cancel fun h ↦ hneτ (by rw [sub_eq_zero, eq_div_iff hf₀]; linarith),
      sub_self]) (fun _ _ ↦ by norm_num) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  dsimp only [Pi.sub_apply, Function.comp_apply, id_eq] at hnorm; linarith
/-- Repaired equilibrium existence condition for Eq. (99) (`C₀ < 0` iff equilibrium). -/
theorem exists_nearOrigin_equilibrium_iff {α β₁ H₀ C₀ : ℝ} (hc₁ : 0 < c₁ α) :
    (∃ u : ℝ, 0 ≤ u ∧ Real.sqrt u * mkSmallG β₁ H₀ C₀ 0 - mkSmallF α β₁ H₀ 0 = 0) ↔ C₀ < 0 := by
  rw [mkSmallG_zero, mkSmallF_zero]; refine ⟨fun ⟨u, _, heq⟩ ↦ ?_, fun hC ↦ ?_⟩
  · have hf : 0 < c₁ α * Real.exp (2 * β₁ - 1) := mul_pos hc₁ (Real.exp_pos _); by_contra hC
    push Not at hC; have hle : -Real.sqrt 2 * C₀ * Real.exp (β₁ - 1 / 2) ≤ 0 := by
      linarith [show 0 ≤ Real.sqrt 2 * C₀ * Real.exp (β₁ - 1 / 2) by positivity]
    linarith [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg u) hle]
  · let r := -c₁ α * Real.exp (β₁ - 1 / 2) / (Real.sqrt 2 * C₀)
    have hr : 0 < r := div_pos_of_neg_of_neg (by linarith [mul_pos hc₁ (Real.exp_pos
      (β₁ - 1 / 2))]) (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) hC)
    refine ⟨r ^ 2, sq_nonneg r, ?_⟩; rw [Real.sqrt_sq hr.le, ← mul_assoc, show r *
      (-Real.sqrt 2 * C₀) = c₁ α * Real.exp (β₁ - 1 / 2) by dsimp only [r]; field_simp
      [(Real.sqrt_pos.mpr two_pos).ne', hC.ne], mul_assoc, ← Real.exp_add, show β₁ - 1 / 2 +
      (β₁ - 1 / 2) = 2 * β₁ - 1 by ring, sub_self]
/-- Repaired equilibrium value `\sqrt{u_0} = -c₁ α * exp (β₁ - 1 / 2) / (√2 * C₀)`. -/
theorem nearOrigin_equilibrium_sqrt_eq {α β₁ H₀ C₀ u₀ : ℝ} (hC₀ : C₀ ≠ 0)
    (heq : Real.sqrt u₀ * mkSmallG β₁ H₀ C₀ 0 - mkSmallF α β₁ H₀ 0 = 0) :
    Real.sqrt u₀ = -c₁ α * Real.exp (β₁ - 1 / 2) / (Real.sqrt 2 * C₀) := by
  rw [mkSmallG_zero, mkSmallF_zero] at heq
  have hexp : Real.exp (2 * β₁ - 1) = Real.exp (β₁ - 1 / 2) * Real.exp (β₁ - 1 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' hC₀)]
  apply mul_right_cancel₀ (Real.exp_pos (β₁ - 1 / 2)).ne'; linear_combination -heq - c₁ α * hexp
private lemma tendsto_div_neg_slope {t₀ tInf f₀ : ℝ} {u u' : ℝ → ℝ} (ht₀ : t₀ < tInf)
    (hf₀ : 0 < f₀) (hu' : ∀ t ∈ Ico t₀ tInf, HasDerivWithinAt u (u' t) (Ico t₀ tInf) t)
    (hlim_u : Tendsto u (𝓝[<] tInf) (𝓝 0)) (hlim_u' : Tendsto u' (𝓝[<] tInf) (𝓝 (-f₀))) :
    Tendsto (fun t ↦ u t / (f₀ * (tInf - t))) (𝓝[<] tInf) (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let η := min (ε * f₀ / 2) (f₀ / 2); have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim_u' η hη))
  filter_upwards [Ioo_mem_nhdsLT (max_lt ht₀ (by linarith : tInf - r / 2 < tInf))] with t ht
  have ht_Ioo : t ∈ Ioo t₀ tInf := ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  have hbound : ∀ τ ∈ Ioo t tInf,
      -(f₀ + η) * (τ - t) ≤ u τ - u t ∧ u τ - u t ≤ -(f₀ - η) * (τ - t) := fun τ hτ ↦ by
    have hsub : Icc t τ ⊆ Ico t₀ tInf := fun s hs ↦ ⟨ht_Ioo.1.le.trans hs.1, hs.2.trans_lt hτ.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u u' hτ.1 (fun s hs ↦
      (hu' s (hsub hs)).continuousWithinAt.mono hsub) (fun s hs ↦ (hu' s (hsub
      (Ioo_subset_Icc_self hs))).hasDerivAt (Ico_mem_nhds (ht_Ioo.1.trans hs.1)
      (hs.2.trans hτ.2)))
    have hξ_ball := hball (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hξ.2.trans hτ.2))]
      linarith [le_max_right t₀ (tInf - r / 2), ht.1, hξ.1]) (hξ.2.trans hτ.2)
    rw [Real.dist_eq, abs_sub_lt_iff] at hξ_ball
    rw [(div_eq_iff (sub_pos.mpr hτ.1).ne').mp hslope.symm]
    constructor <;> nlinarith [sub_pos.mpr hτ.1]
  have hlim_sub : Tendsto (fun τ ↦ u τ - u t) (𝓝[<] tInf) (𝓝 (-u t)) := by
    simpa using hlim_u.sub tendsto_const_nhds
  have hl : ∀ c : ℝ, Tendsto (fun τ ↦ c * (τ - t)) (𝓝[<] tInf) (𝓝 (c * (tInf - t))) := fun c ↦
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hlo := le_of_tendsto_of_tendsto (hl (-(f₀ + η))) hlim_sub
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht.2) fun τ hτ ↦ (hbound τ hτ).1)
  have hhi := le_of_tendsto_of_tendsto hlim_sub (hl (-(f₀ - η)))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht.2) fun τ hτ ↦ (hbound τ hτ).2)
  have hdt := sub_pos.mpr ht.2
  have hηdt : η * (tInf - t) ≤ ε * f₀ / 2 * (tInf - t) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hdt.le
  have heps : 0 < ε * f₀ / 2 * (tInf - t) := by positivity
  rw [Real.dist_eq, abs_lt]
  refine ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ (mul_pos hf₀ hdt)]; linarith,
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ (mul_pos hf₀ hdt)]; linarith⟩
private lemma tendsto_sqrt_two_div {t₀ tInf f₀ : ℝ} {u : ℝ → ℝ} (ht₀ : t₀ < tInf)
    (hu_nn : ∀ t ∈ Ioo t₀ tInf, 0 ≤ u t)
    (h : Tendsto (fun t ↦ u t / (f₀ * (tInf - t))) (𝓝[<] tInf) (𝓝 1)) :
    Tendsto (fun t ↦ Real.sqrt (2 * u t) / Real.sqrt (2 * f₀ * (tInf - t)))
      (𝓝[<] tInf) (𝓝 1) := by
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (u t / (f₀ * (tInf - t)))) (𝓝[<] tInf) (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h
  refine hsqrt.congr' ?_; filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
  rw [Real.sqrt_div (hu_nn t ht), ← mul_div_mul_left _ _ (Real.sqrt_pos.mpr two_pos).ne',
    ← Real.sqrt_mul two_pos.le, ← Real.sqrt_mul two_pos.le, ← mul_assoc]
/-- Late-time Leray scaling Eq. (103): `√(2 * u t) / √(2 * f₀ * (tInf - t)) → 1`. -/
theorem nearOrigin_leray_asymptotic {t₀ tInf f₀ g₀ : ℝ} {u : ℝ → ℝ} (ht₀ : t₀ < tInf)
    (hf₀ : 0 < f₀) (hu : ∀ t ∈ Ico t₀ tInf, 0 < u t ∧
      HasDerivWithinAt u (Real.sqrt (u t) * g₀ - f₀) (Ico t₀ tInf) t)
    (hlim : Tendsto u (𝓝[<] tInf) (𝓝 0)) :
    Tendsto (fun t ↦ Real.sqrt (2 * u t) / Real.sqrt (2 * f₀ * (tInf - t)))
      (𝓝[<] tInf) (𝓝 1) :=
  tendsto_sqrt_two_div ht₀ (fun t ht ↦ (hu t ⟨ht.1.le, ht.2⟩).1.le)
    (tendsto_div_neg_slope ht₀ hf₀ (fun t ht ↦ (hu t ht).2) hlim (by
      simpa only [Function.comp_def, Real.sqrt_zero, zero_mul, zero_sub] using
        (((Real.continuous_sqrt.tendsto 0).comp hlim).mul_const g₀).sub_const f₀))
/-- Core-radius Leray scaling `√(2 * u t) / √(2 * f₀ * (tInf - t)) → 1` for Eq. (99). -/
theorem delta_leray_asymptotic {t₀ tInf f₀ g₀ : ℝ} {u : ℝ → ℝ} (ht₀ : t₀ < tInf) (hf₀ : 0 < f₀)
    (hu : ∀ t ∈ Ico t₀ tInf, 0 < u t ∧ HasDerivWithinAt u (Real.sqrt (u t) * g₀ - f₀)
      (Ico t₀ tInf) t) (hlim : Tendsto u (𝓝[<] tInf) (𝓝 0)) :
    Tendsto (fun t ↦ Real.sqrt (2 * u t) / √(2 * f₀ * (tInf - t))) (𝓝[<] tInf) (𝓝 1) :=
  nearOrigin_leray_asymptotic ht₀ hf₀ hu hlim
/-- Full MK Leray asymptotic Eq. (103): `δ t / (exp(β₁ - 1/2) * √(2c₁(tInf - t))) → 1`. -/
theorem IsMKSolution.tendsto_delta_div_leray {α β₁ t₀ tInf : ℝ} {δ s κ : ℝ → ℝ}
    (ht₀ : t₀ < tInf) (hc₁ : 0 < c₁ α) (hsol : IsMKSolution α β₁ δ s κ (Ico t₀ tInf))
    (hlim : Tendsto δ (𝓝[<] tInf) (𝓝 0)) :
    Tendsto (fun t ↦ δ t / (Real.exp (β₁ - 1 / 2) * Real.sqrt (2 * c₁ α * (tInf - t))))
      (𝓝[<] tInf) (𝓝 1) := by
  let H₀ := mkHamiltonian β₁ (δ t₀) (s t₀); let C₀ := mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀)
  let u : ℝ → ℝ := fun t ↦ δ t ^ 2 / 2
  let u' : ℝ → ℝ := fun t ↦ Real.sqrt (u t) * mkSmallG β₁ H₀ C₀ (u t) - mkSmallF α β₁ H₀ (u t)
  have hlim_u : Tendsto u (𝓝[<] tInf) (𝓝 0) := by simpa [u] using ((hlim.pow 2).div_const 2)
  have hlim_u' : Tendsto u' (𝓝[<] tInf) (𝓝 (-(c₁ α * Real.exp (2 * β₁ - 1)))) := by
    simpa [u'] using (((Real.continuous_sqrt.tendsto 0).comp hlim_u).mul ((contDiff_mkSmallG β₁ H₀
      C₀).continuous.continuousAt.tendsto.comp hlim_u)).sub ((contDiff_mkSmallF α β₁
      H₀).continuous.continuousAt.tendsto.comp hlim_u)
  have hmain := tendsto_sqrt_two_div (f₀ := c₁ α * Real.exp (2 * β₁ - 1)) ht₀
    (fun _ _ ↦ div_nonneg (sq_nonneg _) zero_le_two) (tendsto_div_neg_slope ht₀
      (mul_pos hc₁ (Real.exp_pos _)) (fun t ht ↦ hsol.hasDerivWithinAt_half_delta_sq
        (convex_Ico t₀ tInf) ⟨le_rfl, ht₀⟩ ht) hlim_u hlim_u')
  refine hmain.congr' ?_; filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
  have he : Real.exp (2 * β₁ - 1) = Real.exp (β₁ - 1 / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [show Real.sqrt (2 * u t) = δ t by dsimp only [u]; rw [mul_div_cancel₀ _ two_ne_zero,
      Real.sqrt_sq (hsol.delta_pos ⟨ht.1.le, ht.2⟩).le], show Real.sqrt (2 * (c₁ α * Real.exp
      (2 * β₁ - 1)) * (tInf - t)) = Real.exp (β₁ - 1 / 2) * Real.sqrt (2 * c₁ α * (tInf - t)) by
      rw [show 2 * (c₁ α * Real.exp (2 * β₁ - 1)) * (tInf - t) = Real.exp (β₁ - 1 / 2) ^ 2 *
        (2 * c₁ α * (tInf - t)) by rw [he]; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
        (Real.exp_pos _).le]]

end GeneralAnalysis

end Papers.arxiv_2011_10864

end
