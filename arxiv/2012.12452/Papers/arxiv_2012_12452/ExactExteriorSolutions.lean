module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12452.ExactSolutionHelpers
public import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Closed-Form Exterior Monopole Solutions and Exact Energies

Closed-form exterior monopole profiles `W₁, W₂, W₃`, the canonical-height trial family `W_h`,
singular loci and radial distributions of `W₃`, exact exterior energies (including the closed-form
energy of `W_h` and `W₂` and the elastic vs. potential partition of `W₁`), and infinite-energy
divergence of `W₃` under standard Lean axioms.

## Main declarations
`contDiff_extW1`, `hasDerivAt_extW1`, `isExtStaticSol_extW1`, `isHalfLineStaticSol_extW1`,
`extW1_neg`, `strictMono_extW1`, `abs_extW1_lt_one`, `tendsto_extW1_atBot`, `tendsto_extW1_atTop`,
`isAdmEta_extW1`, `isAdmEta0_extW1`, `isAdmHalfLine_extW1`, `contDiff_trialWh`, `contDiff_extW2`,
`trialWh_zero`, `trialHeightParam_canonicalHeight`, `trialWh_canonicalHeight`, `extW2_zero`,
`isExtStaticSol_extW2`, `isAdmSigma0_extW2`, `extW2_eq_zero_iff`, `extSingPos_pos`,
`two_mul_cosh_extSingPos`, `extW3_denom_eq_zero_iff`, `contDiffOn_extW3`, `extW3_ode_of_ne`,
`lt_extSingRadiusNeg`, `extSingRadiusNeg_lt_two_mul`, `two_mul_lt_extSingRadiusPos`,
`extSingRadius_midpoint`, `two_mul_lt_extSingRadius_midpoint`, `tendsto_abs_extW3_extSingPos`,
`tendsto_abs_extW3_neg_extSingPos`, `extEnergyDensity_extW1`, `integrable_extEnergyDensity_extW1`,
`extStaticEnergy_extW1`, `extStaticEnergyENN_extW1`, `integrableOn_halfLineDensity_extW1`,
`halfLineEnergy_extW1`, `halfLineEnergyENN_extW1`, `halfLineEnergy_zero`, `halfLineEnergyENN_zero`,
`integral_extW1_potential`, `integral_extW1_elastic`, `trialWhNormalizedEnergy`,
`integrable_extEnergyDensity_trialWh`, `extStaticEnergy_trialWh_eq`,
`extStaticEnergyENN_trialWh_eq`,
`integrable_extEnergyDensity_extW2`, `extStaticEnergy_extW2`, `extStaticEnergyENN_extW2`,
`extStaticEnergyENN_extW3`, `not_integrable_extEnergyDensity_extW3`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): `\label{3.1}`,
`\label{3.2}`, `\label{3.8}`, `\label{3.10}`–`\label{3.12}`, `(4.10)`, `(4.13)`, `\label{5.10}`,
`\label{5.24}`.
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### 1. Exterior Exact Profiles `extW1`, `extW2`, `trialWh`, and `extW3` -/
section ExteriorProfiles

/-- Smoothness of the first regular exterior monopole profile `extW1`. -/
theorem contDiff_extW1 {n : WithTop ℕ∞} : ContDiff ℝ n extW1 := by
  rw [extW1_def]
  exact Real.contDiff_tanh.comp (contDiff_id.div_const 2)

/-- Pointwise derivative `W₁'(x) = (2 C(x)²)⁻¹` on `ℝ`. -/
theorem hasDerivAt_extW1 (x : ℝ) : HasDerivAt extW1 ((2 * extC x ^ 2)⁻¹) x := by
  rw [extW1_def]
  refine ((Real.hasDerivAt_tanh (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)).congr_deriv ?_
  rw [extC_def]; ring

/-- Global derivative identity `deriv extW1 x = (2 * extC x ^ 2)⁻¹`. -/
theorem deriv_extW1 (x : ℝ) : deriv extW1 x = (2 * extC x ^ 2)⁻¹ :=
  (hasDerivAt_extW1 x).deriv

/-- `extW1` solves the static exterior monopole equation on `ℝ`. -/
theorem isExtStaticSol_extW1 : IsExtStaticSol extW1 := by
  rw [isExtStaticSol_iff_isExtStaticDivSol, isExtStaticDivSol_iff]
  refine ⟨contDiff_extW1, fun x ↦ ?_⟩
  have hC0 : extC x ≠ 0 := (extC_pos x).ne'
  have hfn : (fun y ↦ deriv extW1 y / extC y ^ 2) = fun y ↦ ((extC y ^ 2)⁻¹) ^ 2 / 2 := by
    ext y; rw [deriv_extW1]; field_simp [(extC_pos y).ne']
  have hd : HasDerivAt (fun y ↦ ((extC y ^ 2)⁻¹) ^ 2 / 2)
      (-Real.tanh (x / 2) / extC x ^ 4) x := by
    refine (((hasDerivAt_inv_extC_sq x).fun_pow 2).div_const 2).congr_deriv ?_
    rw [inv_pow]; field_simp [hC0]; ring
  rw [hfn, hd.deriv, extW1_apply, Real.one_sub_tanh_sq, ← extC_def]
  field_simp [hC0]; ring

/-- `extW1` restricts to a classical solution of the half-line static initial-value problem. -/
theorem isHalfLineStaticSol_extW1 : IsHalfLineStaticSol extW1 :=
  isExtStaticSol_extW1.isHalfLineStaticSol extW1_zero

/-- Odd symmetry `extW1 (-x) = -extW1 x` on `ℝ`. -/
theorem extW1_neg (x : ℝ) : extW1 (-x) = -extW1 x := by
  rw [extW1_apply, extW1_apply, neg_div, Real.tanh_neg]

/-- Strict monotonicity of `extW1` on `ℝ`. -/
theorem strictMono_extW1 : StrictMono extW1 := fun _ _ h ↦ by
  rw [extW1_apply, extW1_apply]
  exact Real.tanh_strictMono (by linarith)

/-- Strict unit bound `|extW1 x| < 1` for all `x : ℝ`. -/
theorem abs_extW1_lt_one (x : ℝ) : |extW1 x| < 1 := by
  rw [extW1_apply, abs_lt]
  exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- Asymptotic limit `extW1(x) → -1` as `x → -∞`. -/
theorem tendsto_extW1_atBot : Tendsto extW1 atBot (𝓝 (-1)) := by
  rw [extW1_def]
  exact Real.tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const two_pos)

/-- Asymptotic limit `extW1(x) → 1` as `x → +∞`. -/
theorem tendsto_extW1_atTop : Tendsto extW1 atTop (𝓝 1) := by
  rw [extW1_def]
  exact Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const two_pos)

/-- Membership of `extW1` in the unconstrained domain-wall class `IsAdmEta`. -/
theorem isAdmEta_extW1 : IsAdmEta extW1 :=
  isAdmEta_iff.mpr ⟨ContDiff.isLocAC contDiff_extW1, tendsto_extW1_atBot, tendsto_extW1_atTop⟩

/-- Membership of `extW1` in the pinned domain-wall class `IsAdmEta0`. -/
theorem isAdmEta0_extW1 : IsAdmEta0 extW1 :=
  isAdmEta0_iff.mpr
    ⟨ContDiff.isLocAC contDiff_extW1, tendsto_extW1_atBot, tendsto_extW1_atTop, extW1_zero⟩

/-- Membership of `extW1` in the half-line admissible class `IsAdmHalfLine`. -/
theorem isAdmHalfLine_extW1 : IsAdmHalfLine extW1 :=
  isAdmHalfLine_iff.mpr
    ⟨isLocACOnIci_iff.mpr fun b hb ↦ isLocAC_iff.mp (ContDiff.isLocAC contDiff_extW1) 0 b hb,
     extW1_zero, tendsto_extW1_atTop⟩

private theorem extW2_denom_pos (x : ℝ) : 0 < 2 * Real.cosh x + 4 + 3 * Real.sqrt 6 := by
  have hc := Real.cosh_pos x; positivity

private theorem trialWh_eq_ratCosh (h : ℝ) :
    trialWh h = ratCosh (-trialHeightParam h) (4 + 3 * Real.sqrt 6) := by
  ext x; rw [trialWh_apply, ratCosh_apply]; ring

private theorem extW2_eq_ratCosh :
    extW2 = ratCosh (-2 - Real.sqrt 6) (4 + 3 * Real.sqrt 6) := by
  ext x; rw [extW2_apply, ratCosh_apply]; ring

/-- Smoothness of every trial profile `trialWh h` on `ℝ`. -/
theorem contDiff_trialWh {n : WithTop ℕ∞} (h : ℝ) : ContDiff ℝ n (trialWh h) := by
  rw [trialWh_eq_ratCosh]
  exact contDiff_ratCosh fun x ↦ (by linarith [extW2_denom_pos x])

/-- Smoothness of the second regular exterior monopole profile `extW2` on `ℝ`. -/
theorem contDiff_extW2 {n : WithTop ℕ∞} : ContDiff ℝ n extW2 := by
  rw [extW2_eq_ratCosh]
  exact contDiff_ratCosh fun x ↦ (by linarith [extW2_denom_pos x])

/-- Origin value `W_h(0) = -h` of the trial profile family. -/
theorem trialWh_zero (h : ℝ) : trialWh h 0 = -h := by
  rw [trialWh_apply, trialHeightParam_apply, Real.cosh_zero]
  have hd : (2 * (1 : ℝ) + 4 + 3 * Real.sqrt 6) ≠ 0 := by positivity
  field_simp [hd]; ring

/-- Canonical height parameter identity `d(h₀) = (12 + 5 √6) / (3 + √6) = 2 + √6`. -/
theorem trialHeightParam_canonicalHeight :
    trialHeightParam canonicalHeight = (12 + 5 * Real.sqrt 6) / (3 + Real.sqrt 6) := by
  rw [trialHeightParam_apply, canonicalHeight_def]
  have hd : (3 + Real.sqrt 6 : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- Agreement `W_{h₀} = W₂` at the canonical height `h₀ = 1 / (3 + √6)`. -/
theorem trialWh_canonicalHeight : trialWh canonicalHeight = extW2 := by
  ext x
  rw [trialWh_apply, extW2_apply, trialHeightParam_canonicalHeight]
  have hd1 : (3 + Real.sqrt 6 : ℝ) ≠ 0 := by positivity
  have hd2 : (12 + 5 * Real.sqrt 6) / (3 + Real.sqrt 6) = 2 + Real.sqrt 6 := by
    field_simp [hd1]
    linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  rw [hd2]; ring

/-- Origin value `W₂(0) = -h₀ = -1 / (3 + √6)`. -/
theorem extW2_zero : extW2 0 = -canonicalHeight := by
  rw [← trialWh_canonicalHeight, trialWh_zero]

/-- `extW2` solves the static exterior monopole equation on `ℝ`. -/
theorem isExtStaticSol_extW2 : IsExtStaticSol extW2 := by
  rw [isExtStaticSol_iff]
  refine ⟨contDiff_extW2, fun x ↦ ?_⟩
  rw [extW2_eq_ratCosh]
  refine ratCosh_ext_ode (by ring) ?_ (by linarith [extW2_denom_pos x])
  linear_combination -2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

/-- Even symmetry `trialWh h (-x) = trialWh h x` on `ℝ`. -/
theorem trialWh_neg (h x : ℝ) : trialWh h (-x) = trialWh h x := by
  rw [trialWh_apply, trialWh_apply, Real.cosh_neg]

/-- Even symmetry `extW2 (-x) = extW2 x` on `ℝ`. -/
theorem extW2_neg (x : ℝ) : extW2 (-x) = extW2 x := by
  rw [← trialWh_canonicalHeight, trialWh_neg]

/-- Asymptotic limit `trialWh h x → 1` as `x → -∞`. -/
theorem tendsto_trialWh_atBot (h : ℝ) : Tendsto (trialWh h) atBot (𝓝 1) := by
  rw [trialWh_eq_ratCosh]
  exact tendsto_ratCosh_of_tendsto_cosh Real.tendsto_cosh_atBot

/-- Asymptotic limit `trialWh h x → 1` as `x → +∞`. -/
theorem tendsto_trialWh_atTop (h : ℝ) : Tendsto (trialWh h) atTop (𝓝 1) := by
  rw [trialWh_eq_ratCosh]
  exact tendsto_ratCosh_of_tendsto_cosh Real.tendsto_cosh_atTop

/-- Asymptotic limit `extW2(x) → 1` as `x → -∞`. -/
theorem tendsto_extW2_atBot : Tendsto extW2 atBot (𝓝 1) := by
  rw [← trialWh_canonicalHeight]; exact tendsto_trialWh_atBot _

/-- Asymptotic limit `extW2(x) → 1` as `x → +∞`. -/
theorem tendsto_extW2_atTop : Tendsto extW2 atTop (𝓝 1) := by
  rw [← trialWh_canonicalHeight]; exact tendsto_trialWh_atTop _

/-- Membership of `extW2` in the same-vacuum admissible class `IsAdmSigma0`. -/
theorem isAdmSigma0_extW2 : IsAdmSigma0 extW2 := by
  rw [isAdmSigma0_iff]
  refine ⟨ContDiff.isLocAC contDiff_extW2, tendsto_extW2_atBot, tendsto_extW2_atTop, ?_⟩
  rw [extW2_zero, canonicalHeight_def]
  linarith [show (0 : ℝ) < 1 / (3 + Real.sqrt 6) by positivity]

/-- Strict positivity of the positive zero `extW2ZeroPos` of `W₂`. -/
theorem extW2ZeroPos_pos : 0 < extW2ZeroPos := by
  rw [extW2ZeroPos_def]
  apply Real.log_pos
  have h1 : 0 < Real.sqrt 6 := by positivity
  have h2 : 0 < Real.sqrt (6 + 4 * Real.sqrt 6) := by positivity
  linarith

/-- Conjugate logarithm identity `log(1 + √6 / 2 - √(6 + 4 √6) / 2) = -extW2ZeroPos`. -/
theorem extW2ZeroNeg_eq_neg :
    Real.log (1 + Real.sqrt 6 / 2 - Real.sqrt (6 + 4 * Real.sqrt 6) / 2) = -extW2ZeroPos := by
  let u := 1 + Real.sqrt 6 / 2 + Real.sqrt (6 + 4 * Real.sqrt 6) / 2
  let v := 1 + Real.sqrt 6 / 2 - Real.sqrt (6 + 4 * Real.sqrt 6) / 2
  have hu : 0 < u := by positivity
  have hprod : u * v = 1 := by
    dsimp [u, v]
    have hs1 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    have hs2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 + 4 * Real.sqrt 6)
    linear_combination hs1 / 4 - hs2 / 4
  have hv : v = u⁻¹ := eq_inv_of_mul_eq_one_right hprod
  rw [extW2ZeroPos_def, show 1 + Real.sqrt 6 / 2 - Real.sqrt (6 + 4 * Real.sqrt 6) / 2 = v from rfl,
    hv, Real.log_inv]

/-- Hyperbolic cosine identity `2 cosh(extW2ZeroPos) = 2 + √6`. -/
theorem two_mul_cosh_extW2ZeroPos : 2 * Real.cosh extW2ZeroPos = 2 + Real.sqrt 6 := by
  let u := 1 + Real.sqrt 6 / 2 + Real.sqrt (6 + 4 * Real.sqrt 6) / 2
  let v := 1 + Real.sqrt 6 / 2 - Real.sqrt (6 + 4 * Real.sqrt 6) / 2
  have hu : 0 < u := by positivity
  have hprod : u * v = 1 := by
    dsimp [u, v]
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6) / 4 -
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 + 4 * Real.sqrt 6) / 4
  have hv : u⁻¹ = v := (eq_inv_of_mul_eq_one_right hprod).symm
  rw [extW2ZeroPos_def, Real.cosh_eq, Real.exp_neg, Real.exp_log hu, hv]
  dsimp [u, v]; ring

/-- Exact zero locus of `W₂`: `extW2 x = 0 ↔ x = extW2ZeroPos ∨ x = -extW2ZeroPos`. -/
theorem extW2_eq_zero_iff {x : ℝ} :
    extW2 x = 0 ↔ x = extW2ZeroPos ∨ x = -extW2ZeroPos := by
  let u := 1 + Real.sqrt 6 / 2 + Real.sqrt (6 + 4 * Real.sqrt 6) / 2
  have hu : 0 < u := by positivity
  have hsum : u + u⁻¹ = 2 + Real.sqrt 6 := by
    have h := two_mul_cosh_extW2ZeroPos
    rwa [extW2ZeroPos_def, Real.cosh_eq, Real.exp_neg, Real.exp_log hu,
      show 2 * ((u + u⁻¹) / 2) = u + u⁻¹ by ring] at h
  rw [extW2_apply, div_eq_zero_iff,
    show (2 * Real.cosh x + 4 + 3 * Real.sqrt 6 = 0) ↔ False from
      iff_false_intro (extW2_denom_pos x).ne', or_false,
    show 2 * Real.cosh x - 2 - Real.sqrt 6 = 0 ↔ 2 * Real.cosh x = 2 + Real.sqrt 6 by
      constructor <;> intro h <;> linarith,
    ← hsum, two_mul_cosh_eq_add_inv_iff hu, ← extW2ZeroPos_def]

/-- The two zeros `±extW2ZeroPos` of `W₂` have midpoint `0`. -/
theorem extW2_zeros_midpoint : (extW2ZeroPos + -extW2ZeroPos) / 2 = 0 := by ring

private theorem extSingPos_arg_gt_two :
    2 < 3 * Real.sqrt 6 / 2 + 2 * Real.sqrt 3 - 2 - 3 * Real.sqrt 2 / 2 := by
  linarith [sqrt2_bounds.2, sqrt3_bounds.1, sqrt6_bounds.1]

/-- Strict positivity `0 < extSingPos` of the positive singular point `x₊` of `W₃`. -/
theorem extSingPos_pos : 0 < extSingPos := by
  rw [extSingPos_def]
  exact Real.log_pos (by linarith [extSingPos_arg_gt_two])

/-- Hyperbolic cosine evaluation `2 cosh(extSingPos) = 3 √6 - 4`. -/
theorem two_mul_cosh_extSingPos : 2 * Real.cosh extSingPos = 3 * Real.sqrt 6 - 4 := by
  let u := 3 * Real.sqrt 6 / 2 + 2 * Real.sqrt 3 - 2 - 3 * Real.sqrt 2 / 2
  let v := 3 * Real.sqrt 6 / 2 - 2 * Real.sqrt 3 - 2 + 3 * Real.sqrt 2 / 2
  have hu : 0 < u := by dsimp [u]; linarith [extSingPos_arg_gt_two]
  have hprod : u * v = 1 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hexp : u * v = (9 / 4 * Real.sqrt 2 ^ 2 - 4) * Real.sqrt 3 ^ 2 -
        9 / 4 * Real.sqrt 2 ^ 2 + 4 := by
      dsimp [u, v]; rw [sqrt6_eq_mul]; ring
    rw [hexp, hsq2, hsq3]; norm_num
  have hv : u⁻¹ = v := (eq_inv_of_mul_eq_one_right hprod).symm
  rw [extSingPos_def, Real.cosh_eq, Real.exp_neg, Real.exp_log hu, hv]
  dsimp [u, v]; ring

/-- Denominator vanishing locus `2 cosh x + 4 - 3 √6 = 0 ↔ x = extSingPos ∨ x = -extSingPos`. -/
theorem extW3_denom_eq_zero_iff {x : ℝ} :
    2 * Real.cosh x + 4 - 3 * Real.sqrt 6 = 0 ↔ x = extSingPos ∨ x = -extSingPos := by
  let u := 3 * Real.sqrt 6 / 2 + 2 * Real.sqrt 3 - 2 - 3 * Real.sqrt 2 / 2
  have hu : 0 < u := by dsimp [u]; linarith [extSingPos_arg_gt_two]
  have hsum : u + u⁻¹ = 3 * Real.sqrt 6 - 4 := by
    have h := two_mul_cosh_extSingPos
    rwa [extSingPos_def, Real.cosh_eq, Real.exp_neg, Real.exp_log hu,
      show 2 * ((u + u⁻¹) / 2) = u + u⁻¹ by ring] at h
  rw [show 2 * Real.cosh x + 4 - 3 * Real.sqrt 6 = 0 ↔ 2 * Real.cosh x = 3 * Real.sqrt 6 - 4 by
      constructor <;> intro h <;> linarith,
    ← hsum, two_mul_cosh_eq_add_inv_iff hu, ← extSingPos_def]

/-- Even symmetry `extW3 (-x) = extW3 x` on `ℝ`. -/
theorem extW3_neg (x : ℝ) : extW3 (-x) = extW3 x := by
  rw [extW3_apply, extW3_apply, Real.cosh_neg]

private theorem extW3_eq_ratCosh :
    extW3 = ratCosh (-2 + Real.sqrt 6) (4 - 3 * Real.sqrt 6) := by
  ext x; rw [extW3_apply, ratCosh_apply]; ring

/-- `C²` regularity of `extW3` on `ℝ \ {extSingPos, -extSingPos}`. -/
theorem contDiffOn_extW3 : ContDiffOn ℝ 2 extW3 {x | x ≠ extSingPos ∧ x ≠ -extSingPos} := by
  rw [extW3_eq_ratCosh]
  refine (contDiffOn_ratCosh (-2 + Real.sqrt 6) (4 - 3 * Real.sqrt 6)).mono fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, show 2 * Real.cosh x + (4 - 3 * Real.sqrt 6) =
    2 * Real.cosh x + 4 - 3 * Real.sqrt 6 by ring, ne_eq, extW3_denom_eq_zero_iff]
  rintro (rfl | rfl)
  · exact hx.1 rfl
  · exact hx.2 rfl

/-- `extW3` satisfies the exterior static monopole ODE at every point away from `±extSingPos`. -/
theorem extW3_ode_of_ne {x : ℝ} (hx1 : x ≠ extSingPos) (hx2 : x ≠ -extSingPos) :
    deriv (deriv extW3) x - Real.tanh (x / 2) * deriv extW3 x +
      extW3 x * (1 - extW3 x ^ 2) = 0 := by
  rw [extW3_eq_ratCosh]
  have hB : 2 * Real.cosh x + (4 - 3 * Real.sqrt 6) ≠ 0 := by
    rw [show 2 * Real.cosh x + (4 - 3 * Real.sqrt 6) =
      2 * Real.cosh x + 4 - 3 * Real.sqrt 6 by ring, ne_eq, extW3_denom_eq_zero_iff]
    rintro (rfl | rfl) <;> contradiction
  refine ratCosh_ext_ode (by ring) ?_ hB
  linear_combination -2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

/-- Inner singular radius lower bound `M < r₋` for `0 < M`. -/
theorem lt_extSingRadiusNeg {M : ℝ} (hM : 0 < M) : M < extSingRadiusNeg M := by
  rw [extSingRadiusNeg_def]
  nlinarith [Real.exp_pos (-extSingPos)]

/-- Inner singular radius lies strictly inside the Schwarzschild radius `r₋ < 2M` for `0 < M`. -/
theorem extSingRadiusNeg_lt_two_mul {M : ℝ} (hM : 0 < M) : extSingRadiusNeg M < 2 * M := by
  rw [extSingRadiusNeg_def]
  have he : Real.exp (-extSingPos) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr extSingPos_pos)
  nlinarith

/-- Outer singular radius lies strictly outside the Schwarzschild radius `2M < r₊` for `0 < M`. -/
theorem two_mul_lt_extSingRadiusPos {M : ℝ} (hM : 0 < M) : 2 * M < extSingRadiusPos M := by
  rw [extSingRadiusPos_def]
  have he : 1 < Real.exp extSingPos := Real.one_lt_exp_iff.mpr extSingPos_pos
  nlinarith

/-- Arithmetic mean `(r₋ + r₊) / 2 = (1 + cosh(x₊)) M` of the singular radii of `W₃`. -/
theorem extSingRadius_midpoint (M : ℝ) :
    (extSingRadiusNeg M + extSingRadiusPos M) / 2 = (1 + Real.cosh extSingPos) * M := by
  rw [extSingRadiusNeg_def, extSingRadiusPos_def, Real.cosh_eq]; ring

/-- The midpoint `(r₋ + r₊) / 2` strictly exceeds the Schwarzschild radius `2M` for `0 < M`. -/
theorem two_mul_lt_extSingRadius_midpoint {M : ℝ} (hM : 0 < M) :
    2 * M < (extSingRadiusNeg M + extSingRadiusPos M) / 2 := by
  rw [extSingRadius_midpoint]
  have hc : 1 < Real.cosh extSingPos := Real.one_lt_cosh.mpr extSingPos_pos.ne'
  nlinarith

/-- Pointwise blowup `|W₃(x)| → +∞` as `x → extSingPos` (`x ≠ extSingPos`). -/
theorem tendsto_abs_extW3_extSingPos :
    Tendsto (fun x ↦ |extW3 x|) (𝓝[≠] extSingPos) atTop := by
  rw [extW3_eq_ratCosh]
  have hAB : -2 + Real.sqrt 6 ≠ 4 - 3 * Real.sqrt 6 := by linarith [sqrt6_bounds.1]
  have h0 : 2 * Real.cosh extSingPos + (4 - 3 * Real.sqrt 6) = 0 := by
    linarith [two_mul_cosh_extSingPos]
  have hne_neg : extSingPos ≠ -extSingPos := by linarith [extSingPos_pos]
  have hiso : ∀ᶠ x in 𝓝[≠] extSingPos, 2 * Real.cosh x + (4 - 3 * Real.sqrt 6) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne_neg)] with x hx1 hx2 h
    have h' : 2 * Real.cosh x + 4 - 3 * Real.sqrt 6 = 0 := by linarith
    rcases extW3_denom_eq_zero_iff.mp h' with rfl | rfl
    · exact hx1 rfl
    · exact hx2 rfl
  exact tendsto_abs_ratCosh_nhdsNE_atTop hAB h0 hiso

/-- Pointwise blowup `|W₃(x)| → +∞` as `x → -extSingPos` (`x ≠ -extSingPos`). -/
theorem tendsto_abs_extW3_neg_extSingPos :
    Tendsto (fun x ↦ |extW3 x|) (𝓝[≠] (-extSingPos)) atTop := by
  have hmap : Tendsto Neg.neg (𝓝[≠] (-extSingPos)) (𝓝[≠] extSingPos) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_neg.tendsto (-extSingPos)).mono_left nhdsWithin_le_nhds
        |>.trans (by rw [neg_neg]),
       Filter.mem_of_superset self_mem_nhdsWithin fun x hx h ↦ by
         simp only [mem_compl_iff, mem_singleton_iff] at hx h; exact hx (by linarith)⟩
  exact (tendsto_abs_extW3_extSingPos.comp hmap).congr fun x ↦ by
    dsimp; rw [extW3_neg]

end ExteriorProfiles

/-! ### 2. Exact Exterior Energies, Trial Family Closed Form, and `extW3` Divergence -/
section ExteriorEnergies

private noncomputable def extCInv6Antideriv (x : ℝ) : ℝ :=
  2 * (extW1 x - 2 * extW1 x ^ 3 / 3 + extW1 x ^ 5 / 5)

private theorem hasDerivAt_extCInv6Antideriv (x : ℝ) :
    HasDerivAt extCInv6Antideriv ((extC x ^ 6)⁻¹) x := by
  have hw := hasDerivAt_extW1 x
  have hp : HasDerivAt extCInv6Antideriv
      (2 * ((1 - extW1 x ^ 2) ^ 2 * (2 * extC x ^ 2)⁻¹)) x := by
    unfold extCInv6Antideriv
    refine ((hw.fun_sub ((hw.fun_pow 3).const_mul 2 |>.div_const 3)).fun_add
      ((hw.fun_pow 5).div_const 5)).const_mul 2 |>.congr_deriv ?_
    ring
  refine hp.congr_deriv ?_
  rw [one_sub_extW1_sq]
  have hC0 : extC x ≠ 0 := (extC_pos x).ne'
  field_simp [hC0]

private theorem tendsto_extCInv6Antideriv_atTop :
    Tendsto extCInv6Antideriv atTop (𝓝 (16 / 15)) := by
  unfold extCInv6Antideriv
  have h := tendsto_extW1_atTop
  have hlim := ((h.sub ((h.pow 3).const_mul 2 |>.div_const 3)).add
    ((h.pow 5).div_const 5)).const_mul 2
  convert hlim using 2; norm_num

private theorem tendsto_extCInv6Antideriv_atBot :
    Tendsto extCInv6Antideriv atBot (𝓝 (-16 / 15)) := by
  unfold extCInv6Antideriv
  have h := tendsto_extW1_atBot
  have hlim := ((h.sub ((h.pow 3).const_mul 2 |>.div_const 3)).add
    ((h.pow 5).div_const 5)).const_mul 2
  convert hlim using 2; norm_num

private theorem integrable_and_integral_inv_extC_pow6 :
    Integrable (fun x : ℝ ↦ (extC x ^ 6)⁻¹) ∧ ∫ x : ℝ, (extC x ^ 6)⁻¹ = 32 / 15 := by
  have h := integrable_and_integral_of_hasDerivAt_of_nonneg hasDerivAt_extCInv6Antideriv
    (fun x ↦ by positivity) tendsto_extCInv6Antideriv_atBot tendsto_extCInv6Antideriv_atTop
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem setIntegral_Ioi_inv_extC_pow6 :
    ∫ x in Ioi (0 : ℝ), (extC x ^ 6)⁻¹ = 16 / 15 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun x _ ↦ hasDerivAt_extCInv6Antideriv x) (fun x _ ↦ by positivity)
    tendsto_extCInv6Antideriv_atTop
  rw [h, extCInv6Antideriv, extW1_zero]; norm_num

/-- Closed-form exterior energy density `ℋ_{W₁}(x) = 3 / (8 C(x)⁶)` of `W₁`. -/
theorem extEnergyDensity_extW1 (x : ℝ) :
    extEnergyDensity extW1 x = 3 / (8 * extC x ^ 6) := by
  rw [extEnergyDensity_apply, deriv_extW1, one_sub_extW1_sq]
  have hC0 : extC x ≠ 0 := (extC_pos x).ne'
  field_simp [hC0]; ring

/-- Integrability of `extEnergyDensity extW1` over `ℝ`. -/
theorem integrable_extEnergyDensity_extW1 : Integrable (extEnergyDensity extW1) := by
  have heq : extEnergyDensity extW1 = fun x ↦ (3 / 8 : ℝ) * (extC x ^ 6)⁻¹ := by
    ext x; rw [extEnergyDensity_extW1]; ring
  rw [heq]; exact integrable_and_integral_inv_extC_pow6.1.const_mul (3 / 8)

/-- Exact total exterior energy `E(W₁) = 8π / 5`. -/
theorem extStaticEnergy_extW1 : extStaticEnergy extW1 = 8 * Real.pi / 5 := by
  have heq : extEnergyDensity extW1 = fun x ↦ (3 / 8 : ℝ) * (extC x ^ 6)⁻¹ := by
    ext x; rw [extEnergyDensity_extW1]; ring
  rw [extStaticEnergy_def, heq, integral_const_mul, integrable_and_integral_inv_extC_pow6.2]; ring

/-- Extended (`ℝ≥0∞`) total exterior energy `E(W₁) = 8π / 5`. -/
theorem extStaticEnergyENN_extW1 :
    extStaticEnergyENN extW1 = ENNReal.ofReal (8 * Real.pi / 5) := by
  rw [extStaticEnergyENN_eq_ofReal integrable_extEnergyDensity_extW1, extStaticEnergy_extW1]

/-- Integrability of `halfLineDensity extW1` on `(0, ∞)`. -/
theorem integrableOn_halfLineDensity_extW1 : IntegrableOn (halfLineDensity extW1) (Ioi 0) := by
  rw [funext (halfLineDensity_eq_two_mul_extEnergyDensity extW1)]
  exact (integrable_extEnergyDensity_extW1.const_mul 2).integrableOn

/-- Exact half-line functional value `I(W₁) = 4 / 5`. -/
theorem halfLineEnergy_extW1 : halfLineEnergy extW1 = 4 / 5 := by
  have heq : halfLineDensity extW1 = fun x ↦ (3 / 4 : ℝ) * (extC x ^ 6)⁻¹ := by
    ext x; rw [halfLineDensity_eq_two_mul_extEnergyDensity, extEnergyDensity_extW1]; ring
  rw [halfLineEnergy_def, heq, integral_const_mul, setIntegral_Ioi_inv_extC_pow6]; norm_num

/-- Extended (`ℝ≥0∞`) half-line functional value `I(W₁) = 4 / 5`. -/
theorem halfLineEnergyENN_extW1 : halfLineEnergyENN extW1 = ENNReal.ofReal (4 / 5) := by
  rw [halfLineEnergyENN_eq_ofReal integrableOn_halfLineDensity_extW1, halfLineEnergy_extW1]

/-- Exact half-line functional value `I(0) = 1` of the zero configuration. -/
theorem halfLineEnergy_zero : halfLineEnergy 0 = 1 := by
  have heq : halfLineDensity 0 = fun x ↦ (1 / 2 : ℝ) * (extC x ^ 2)⁻¹ := by
    ext x
    rw [halfLineDensity_apply, Pi.zero_apply, show deriv (0 : ℝ → ℝ) x = 0 from deriv_const x 0]
    ring
  rw [halfLineEnergy_def, heq, integral_const_mul, setIntegral_Ioi_inv_extC_sq]; norm_num

/-- Extended (`ℝ≥0∞`) half-line functional value `I(0) = 1` of the zero configuration. -/
theorem halfLineEnergyENN_zero : halfLineEnergyENN 0 = 1 := by
  have heq : halfLineDensity 0 = fun x ↦ (1 / 2 : ℝ) * (extC x ^ 2)⁻¹ := by
    ext x
    rw [halfLineDensity_apply, Pi.zero_apply, show deriv (0 : ℝ → ℝ) x = 0 from deriv_const x 0]
    ring
  have hint : IntegrableOn (halfLineDensity 0) (Ioi 0) := by
    rw [heq]; exact (integrable_inv_extC_sq.const_mul (1 / 2)).integrableOn
  rw [halfLineEnergyENN_eq_ofReal hint, halfLineEnergy_zero, ENNReal.ofReal_one]

/-- Exact potential energy integral `∫ x, (W₁(x)² - 1)² / (4 C(x)²) = 8 / 15`. -/
theorem integral_extW1_potential :
    ∫ x : ℝ, (extW1 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2) = 8 / 15 := by
  have heq : (fun x : ℝ ↦ (extW1 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2)) =
      fun x ↦ (1 / 4 : ℝ) * (extC x ^ 6)⁻¹ := by
    ext x; rw [show (extW1 x ^ 2 - 1) ^ 2 = (1 - extW1 x ^ 2) ^ 2 by ring, one_sub_extW1_sq]
    field_simp [(extC_pos x).ne']
  rw [heq, integral_const_mul, integrable_and_integral_inv_extC_pow6.2]; norm_num

/-- Exact elastic energy integral `∫ x, W₁'(x)² / (2 C(x)²) = 4 / 15`. -/
theorem integral_extW1_elastic :
    ∫ x : ℝ, deriv extW1 x ^ 2 / (2 * extC x ^ 2) = 4 / 15 := by
  have heq : (fun x : ℝ ↦ deriv extW1 x ^ 2 / (2 * extC x ^ 2)) =
      fun x ↦ (1 / 8 : ℝ) * (extC x ^ 6)⁻¹ := by
    ext x; rw [deriv_extW1]; field_simp [(extC_pos x).ne']; ring
  rw [heq, integral_const_mul, integrable_and_integral_inv_extC_pow6.2]; norm_num

/-- Normalized closed-form energy `E(W_h) / (2π)` of the trial profile family `W_h`. -/
noncomputable def trialWhNormalizedEnergy (h : ℝ) : ℝ :=
  let L := Real.artanh (5 / (3 * Real.sqrt 2 + Real.sqrt 3))
  (-25448 * L * Real.sqrt 2 / 15625 - 91168 * L * Real.sqrt 3 / 46875 +
      6248 * Real.sqrt 6 / 3125 + 15218 / 3125) * (h + 1) ^ 2 +
    (53856 * L * Real.sqrt 2 / 15625 + 53232 * L * Real.sqrt 3 / 15625 -
      10206 * Real.sqrt 6 / 3125 - 23796 / 3125) * (h + 1) ^ 3 +
    (-634956 * L * Real.sqrt 2 / 390625 - 564932 * L * Real.sqrt 3 / 390625 +
      103806 * Real.sqrt 6 / 78125 + 246396 / 78125) * (h + 1) ^ 4

theorem trialWhNormalizedEnergy_def : trialWhNormalizedEnergy = fun h ↦
    let L := Real.artanh (5 / (3 * Real.sqrt 2 + Real.sqrt 3))
    (-25448 * L * Real.sqrt 2 / 15625 - 91168 * L * Real.sqrt 3 / 46875 +
        6248 * Real.sqrt 6 / 3125 + 15218 / 3125) * (h + 1) ^ 2 +
      (53856 * L * Real.sqrt 2 / 15625 + 53232 * L * Real.sqrt 3 / 15625 -
        10206 * Real.sqrt 6 / 3125 - 23796 / 3125) * (h + 1) ^ 3 +
      (-634956 * L * Real.sqrt 2 / 390625 - 564932 * L * Real.sqrt 3 / 390625 +
        103806 * Real.sqrt 6 / 78125 + 246396 / 78125) * (h + 1) ^ 4 := by rfl

@[simp, grind =] theorem trialWhNormalizedEnergy_apply (h : ℝ) :
    trialWhNormalizedEnergy h =
      let L := Real.artanh (5 / (3 * Real.sqrt 2 + Real.sqrt 3))
      (-25448 * L * Real.sqrt 2 / 15625 - 91168 * L * Real.sqrt 3 / 46875 +
          6248 * Real.sqrt 6 / 3125 + 15218 / 3125) * (h + 1) ^ 2 +
        (53856 * L * Real.sqrt 2 / 15625 + 53232 * L * Real.sqrt 3 / 15625 -
          10206 * Real.sqrt 6 / 3125 - 23796 / 3125) * (h + 1) ^ 3 +
        (-634956 * L * Real.sqrt 2 / 390625 - 564932 * L * Real.sqrt 3 / 390625 +
          103806 * Real.sqrt 6 / 78125 + 246396 / 78125) * (h + 1) ^ 4 := by rfl

private noncomputable def trialParamA : ℝ := 5 / (3 * Real.sqrt 2 + Real.sqrt 3)

private theorem trialParamA_eq :
    trialParamA = (3 * Real.sqrt 2 - Real.sqrt 3) / 3 := by
  unfold trialParamA
  have hd : 3 * Real.sqrt 2 + Real.sqrt 3 ≠ 0 := by positivity
  rw [div_eq_div_iff hd three_ne_zero]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination -9 * hs2 + hs3

private theorem trialParamA_bounds : 0 < trialParamA ∧ trialParamA < 1 := by
  rw [trialParamA_eq]
  exact ⟨by linarith [sqrt2_bounds.1, sqrt3_bounds.2],
         by linarith [sqrt2_bounds.2, sqrt3_bounds.1]⟩

private theorem trialParamA_sq : trialParamA ^ 2 = (7 - 2 * Real.sqrt 6) / 3 := by
  rw [trialParamA_eq, sqrt6_eq_mul]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination hs2 + hs3 / 9

private theorem trialWh_eq_tanh_form (h x : ℝ) :
    trialWh h x =
      1 - (h + 1) * (1 - extW1 x ^ 2) / (1 - trialParamA ^ 2 * extW1 x ^ 2) := by
  have hu : 1 - extW1 x ^ 2 = (extC x ^ 2)⁻¹ := one_sub_extW1_sq x
  have hcosh : Real.cosh x = 2 * extC x ^ 2 - 1 := by
    calc Real.cosh x = Real.cosh (x / 2 + x / 2) := by rw [add_halves]
      _ = 2 * extC x ^ 2 - 1 := by
        rw [Real.cosh_add, extC_def]; linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
  have h1 : 1 - trialParamA ^ 2 * extW1 x ^ 2 > 0 := by
    have ha2 : trialParamA ^ 2 < 1 := by nlinarith [trialParamA_bounds.1, trialParamA_bounds.2]
    have hw2 : extW1 x ^ 2 < 1 := by nlinarith [abs_lt.mp (abs_extW1_lt_one x)]
    nlinarith [sq_nonneg trialParamA, sq_nonneg (extW1 x)]
  have hd1 : 2 * Real.cosh x + 4 + 3 * Real.sqrt 6 ≠ 0 := (extW2_denom_pos x).ne'
  have hC0 : extC x ≠ 0 := (extC_pos x).ne'
  have hu2 : extW1 x ^ 2 = 1 - (extC x ^ 2)⁻¹ := by linarith
  rw [trialWh_apply, trialHeightParam_apply, hu, hu2, trialParamA_sq, hcosh]
  set C2 := extC x ^ 2
  have hC2 : C2 ≠ 0 := pow_ne_zero 2 hC0
  have hd1' : 2 * (2 * C2 - 1) + 4 + 3 * Real.sqrt 6 ≠ 0 := by
    rw [← hcosh]; exact hd1
  have h1' : 1 - (7 - 2 * Real.sqrt 6) / 3 * (1 - C2⁻¹) ≠ 0 := by
    rw [← trialParamA_sq, ← hu2]; exact h1.ne'
  have h1'' : 3 * C2 - (7 - 2 * Real.sqrt 6) * (C2 - 1) ≠ 0 := by
    intro h0; apply h1'
    have heq : 1 - (7 - 2 * Real.sqrt 6) / 3 * (1 - C2⁻¹) =
        (3 * C2 - (7 - 2 * Real.sqrt 6) * (C2 - 1)) / (3 * C2) := by
      field_simp [hC2]
    rw [heq, h0, zero_div]
  have hrhs : 1 - (h + 1) * C2⁻¹ / (1 - (7 - 2 * Real.sqrt 6) / 3 * (1 - C2⁻¹)) =
      (3 * C2 - (7 - 2 * Real.sqrt 6) * (C2 - 1) - 3 * (h + 1)) /
        (3 * C2 - (7 - 2 * Real.sqrt 6) * (C2 - 1)) := by
    have hsub : 1 - (7 - 2 * Real.sqrt 6) / 3 * (1 - C2⁻¹) =
        (3 * C2 - (7 - 2 * Real.sqrt 6) * (C2 - 1)) / (3 * C2) := by
      field_simp [hC2]
    rw [hsub, div_div_eq_mul_div, mul_comm ((h + 1) * C2⁻¹) (3 * C2),
      show (3 * C2) * ((h + 1) * C2⁻¹) = 3 * (h + 1) * (C2 * C2⁻¹) by ring,
      mul_inv_cancel₀ hC2, mul_one, one_sub_div h1'']
  have hlhs : (2 * (2 * C2 - 1) - (2 + 3 * (2 + Real.sqrt 6) * h)) /
        (2 * (2 * C2 - 1) + 4 + 3 * Real.sqrt 6) =
      (4 * C2 - 4 - 3 * (2 + Real.sqrt 6) * h) / (4 * C2 + 2 + 3 * Real.sqrt 6) := by
    ring
  rw [hrhs, hlhs]
  have hd1'' : 4 * C2 + 2 + 3 * Real.sqrt 6 ≠ 0 := by
    intro h0; apply hd1'; linarith
  rw [div_eq_div_iff hd1'' h1'']
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hdiff : (4 * C2 - 4 - 3 * (2 + Real.sqrt 6) * h) *
        (3 * C2 - (7 - 2 * Real.sqrt 6) * (C2 - 1)) -
      (3 * C2 - (7 - 2 * Real.sqrt 6) * (C2 - 1) - 3 * (h + 1)) *
        (4 * C2 + 2 + 3 * Real.sqrt 6) =
      (6 - Real.sqrt 6 ^ 2) * (6 * C2 * h + 6 * C2 - 6 * h - 6) := by
    ring
  rw [hs6, sub_self, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

private noncomputable def trialAntiderivU (a c u : ℝ) : ℝ :=
  let b := a ^ 2
  let p1 := c ^ 2 * (2 * b ^ 5 + (11 * c ^ 2 - 40 * c + 32) * b ^ 4 +
    (-4 * c ^ 2 + 24 * c - 60) * b ^ 3 + (-6 * c ^ 2 + 72 * c + 80) * b ^ 2 +
    (-20 * c ^ 2 - 120 * c + 10) * b + 35 * c ^ 2) / (32 * b ^ 4)
  let p3 := c ^ 2 * (2 * b ^ 5 + (-5 * c ^ 2 + 24 * c - 32) * b ^ 4 +
    (-4 * c ^ 2 + 48) * b ^ 3 + (6 * c ^ 2 - 72 * c - 80) * b ^ 2 +
    (20 * c ^ 2 + 120 * c - 10) * b - 35 * c ^ 2) / (12 * b ^ 3)
  let p5 := -c ^ 2 * (2 * b ^ 5 + (-5 * c ^ 2 + 24 * c - 32) * b ^ 4 +
    (-4 * c ^ 2 + 24 * c + 36) * b ^ 3 + (-6 * c ^ 2 - 120 * c - 176) * b ^ 2 +
    (44 * c ^ 2 + 264 * c - 22) * b - 77 * c ^ 2) / (32 * b ^ 2)
  let p7 := -c ^ 2 * (2 * b - c) ^ 2 / (2 * b)
  let q := -c ^ 2 * (b - 1) * (2 * b ^ 4 + (-5 * c ^ 2 + 24 * c - 30) * b ^ 3 +
    (-9 * c ^ 2 + 48 * c - 90) * b ^ 2 + (-15 * c ^ 2 + 120 * c - 10) * b - 35 * c ^ 2) /
    (32 * b ^ 4)
  (p1 * u + p3 * u ^ 3 + p5 * u ^ 5 + p7 * u ^ 7) / (1 - b * u ^ 2) ^ 3 +
    (q / a) * Real.artanh (a * u)

private theorem hasDerivAt_trialAntideriv (h x : ℝ) :
    HasDerivAt (fun y ↦ trialAntiderivU trialParamA (h + 1) (extW1 y))
      (extEnergyDensity (trialWh h) x) x := by
  let a := trialParamA
  let c := h + 1
  let u := extW1 x
  let J := (2 * extC x ^ 2)⁻¹
  have ha0 : 0 < a := trialParamA_bounds.1
  have ha1 : a < 1 := trialParamA_bounds.2
  have hu_abs : |u| < 1 := abs_extW1_lt_one x
  have hau : a * u ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos ha0]
    calc a * |u| < 1 * 1 := mul_lt_mul'' ha1 hu_abs ha0.le (abs_nonneg u)
      _ = 1 := mul_one 1
  have hden : 1 - a ^ 2 * u ^ 2 ≠ 0 := by
    intro h0; nlinarith [hau.1, hau.2, show a ^ 2 * u ^ 2 = (a * u) ^ 2 by ring]
  have hw : HasDerivAt extW1 J x := hasDerivAt_extW1 x
  have hd_trial : HasDerivAt (trialWh h)
      ((2 * c * (1 - a ^ 2) * u / (1 - a ^ 2 * u ^ 2) ^ 2) * J) x := by
    rw [funext (trialWh_eq_tanh_form h)]
    have hn : HasDerivAt (fun y ↦ c * (1 - extW1 y ^ 2)) (-2 * c * u * J) x := by
      refine (((hasDerivAt_const x (1 : ℝ)).fun_sub (hw.fun_pow 2)).const_mul c).congr_deriv ?_
      dsimp [u]; ring
    have hd : HasDerivAt (fun y ↦ 1 - a ^ 2 * extW1 y ^ 2) (-2 * a ^ 2 * u * J) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).fun_sub
        ((hw.fun_pow 2).const_mul (a ^ 2))).congr_deriv ?_
      dsimp [u]; ring
    refine ((hasDerivAt_const x (1 : ℝ)).fun_sub (hn.fun_div hd hden)).congr_deriv ?_
    field_simp [hden]; ring
  have hed : extEnergyDensity (trialWh h) x =
      (((1 - u ^ 2) ^ 2 / 4) * (2 * c * (1 - a ^ 2) * u / (1 - a ^ 2 * u ^ 2) ^ 2) ^ 2 +
        (1 - (1 - c * (1 - u ^ 2) / (1 - a ^ 2 * u ^ 2)) ^ 2) ^ 2 / 2) * J := by
    rw [extEnergyDensity_apply, hd_trial.deriv, trialWh_eq_tanh_form h x]
    set d := 2 * c * (1 - a ^ 2) * u / (1 - a ^ 2 * u ^ 2) ^ 2
    set w := 1 - c * (1 - extW1 x ^ 2) / (1 - trialParamA ^ 2 * extW1 x ^ 2)
    have h1u : 1 - u ^ 2 = 1 / extC x ^ 2 := by dsimp [u]; rw [one_sub_extW1_sq, inv_eq_one_div]
    change (d * J) ^ 2 / (2 * extC x ^ 2) + (1 - w ^ 2) ^ 2 / (4 * extC x ^ 2) =
      ((1 - u ^ 2) ^ 2 / 4 * d ^ 2 + (1 - w ^ 2) ^ 2 / 2) * J
    rw [h1u]; dsimp [J]; simp only [inv_eq_one_div]
    field_simp [(extC_pos x).ne']; ring
  unfold trialAntiderivU; dsimp only
  let b := a ^ 2
  let p1 := c ^ 2 * (2 * b ^ 5 + (11 * c ^ 2 - 40 * c + 32) * b ^ 4 +
    (-4 * c ^ 2 + 24 * c - 60) * b ^ 3 + (-6 * c ^ 2 + 72 * c + 80) * b ^ 2 +
    (-20 * c ^ 2 - 120 * c + 10) * b + 35 * c ^ 2) / (32 * b ^ 4)
  let p3 := c ^ 2 * (2 * b ^ 5 + (-5 * c ^ 2 + 24 * c - 32) * b ^ 4 +
    (-4 * c ^ 2 + 48) * b ^ 3 + (6 * c ^ 2 - 72 * c - 80) * b ^ 2 +
    (20 * c ^ 2 + 120 * c - 10) * b - 35 * c ^ 2) / (12 * b ^ 3)
  let p5 := -c ^ 2 * (2 * b ^ 5 + (-5 * c ^ 2 + 24 * c - 32) * b ^ 4 +
    (-4 * c ^ 2 + 24 * c + 36) * b ^ 3 + (-6 * c ^ 2 - 120 * c - 176) * b ^ 2 +
    (44 * c ^ 2 + 264 * c - 22) * b - 77 * c ^ 2) / (32 * b ^ 2)
  let p7 := -c ^ 2 * (2 * b - c) ^ 2 / (2 * b)
  let q := -c ^ 2 * (b - 1) * (2 * b ^ 4 + (-5 * c ^ 2 + 24 * c - 30) * b ^ 3 +
    (-9 * c ^ 2 + 48 * c - 90) * b ^ 2 + (-15 * c ^ 2 + 120 * c - 10) * b - 35 * c ^ 2) /
    (32 * b ^ 4)
  have hpoly : HasDerivAt (fun y ↦ p1 * extW1 y + p3 * extW1 y ^ 3 + p5 * extW1 y ^ 5 +
      p7 * extW1 y ^ 7) ((p1 + 3 * p3 * u ^ 2 + 5 * p5 * u ^ 4 + 7 * p7 * u ^ 6) * J) x := by
    refine (((hw.const_mul p1).fun_add ((hw.fun_pow 3).const_mul p3)).fun_add
      ((hw.fun_pow 5).const_mul p5) |>.fun_add ((hw.fun_pow 7).const_mul p7)).congr_deriv ?_
    dsimp [u]; ring
  have hden3 : HasDerivAt (fun y ↦ (1 - b * extW1 y ^ 2) ^ 3)
      (3 * (1 - b * u ^ 2) ^ 2 * (-2 * b * u * J)) x := by
    refine (((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hw.fun_pow 2).const_mul b)).fun_pow 3).congr_deriv ?_
    dsimp [u]; ring
  have hart : HasDerivAt (fun y ↦ (q / a) * Real.artanh (a * extW1 y))
      ((q / (1 - b * u ^ 2)) * J) x := by
    refine (((hw.const_mul a).artanh hau).const_mul (q / a)).congr_deriv ?_
    have hden' : 1 - (a * u) ^ 2 ≠ 0 := by rwa [show (a * u) ^ 2 = a ^ 2 * u ^ 2 by ring]
    dsimp [b, u]; simp only [inv_eq_one_div]; field_simp [ha0.ne', hden, hden']
  refine ((hpoly.fun_div hden3 (pow_ne_zero 3 hden)).fun_add hart).congr_deriv ?_
  rw [hed]
  have hb_ne : b ≠ 0 := pow_ne_zero 2 ha0.ne'
  have hden_b : 1 - b * u ^ 2 ≠ 0 := hden
  change (((p1 + 3 * p3 * u ^ 2 + 5 * p5 * u ^ 4 + 7 * p7 * u ^ 6) * J * (1 - b * u ^ 2) ^ 3 -
      (p1 * u + p3 * u ^ 3 + p5 * u ^ 5 + p7 * u ^ 7) *
        (3 * (1 - b * u ^ 2) ^ 2 * (-2 * b * u * J))) / ((1 - b * u ^ 2) ^ 3) ^ 2 +
      q / (1 - b * u ^ 2) * J) =
    (((1 - u ^ 2) ^ 2 / 4) * (2 * c * (1 - b) * u / (1 - b * u ^ 2) ^ 2) ^ 2 +
      (1 - (1 - c * (1 - u ^ 2) / (1 - b * u ^ 2)) ^ 2) ^ 2 / 2) * J
  dsimp only [p1, p3, p5, p7, q]
  field_simp [hden_b, hb_ne]
  ring

private theorem continuousAt_trialAntiderivU (h : ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    ContinuousAt (trialAntiderivU trialParamA (h + 1)) u := by
  have ha0 : 0 < trialParamA := trialParamA_bounds.1
  have ha1 : trialParamA < 1 := trialParamA_bounds.2
  have hau : trialParamA * u ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos ha0]
    calc trialParamA * |u| ≤ trialParamA * 1 := mul_le_mul_of_nonneg_left hu ha0.le
      _ < 1 := by linarith
  have hden : (1 - trialParamA ^ 2 * u ^ 2) ^ 3 ≠ 0 := by
    apply pow_ne_zero 3
    intro h0; nlinarith [hau.1, hau.2, show trialParamA ^ 2 * u ^ 2 = (trialParamA * u) ^ 2 by ring]
  unfold trialAntiderivU; dsimp only
  refine ContinuousAt.add (ContinuousAt.div (by fun_prop) (by fun_prop) hden)
    (continuousAt_const.mul
      ((Real.continuousAt_artanh hau).comp (continuous_const.mul continuous_id).continuousAt))

private theorem trialAntiderivU_odd (a c u : ℝ) :
    trialAntiderivU a c (-u) = -trialAntiderivU a c u := by
  unfold trialAntiderivU; dsimp only
  simp only [mul_neg, Real.artanh_neg_eq_neg_artanh]
  have h2 : (-u) ^ 2 = u ^ 2 := by ring
  have h3 : (-u) ^ 3 = -u ^ 3 := by ring
  have h5 : (-u) ^ 5 = -u ^ 5 := by ring
  have h7 : (-u) ^ 7 = -u ^ 7 := by ring
  rw [h2, h3, h5, h7]; ring

private theorem two_mul_trialAntiderivU_one_eq (h : ℝ) :
    2 * trialAntiderivU trialParamA (h + 1) 1 = trialWhNormalizedEnergy h := by
  unfold trialAntiderivU
  rw [trialWhNormalizedEnergy_apply]; dsimp only
  have ha_inv : trialParamA⁻¹ = (3 * Real.sqrt 2 + Real.sqrt 3) / 5 := by
    unfold trialParamA; field_simp
  have hb_eq : trialParamA ^ 2 = (7 - 2 * Real.sqrt 6) / 3 := trialParamA_sq
  have hb_inv : (trialParamA ^ 2)⁻¹ = 3 * (7 + 2 * Real.sqrt 6) / 25 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hb_eq]
    linear_combination -(4 / 25) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h1b_inv : (1 - trialParamA ^ 2)⁻¹ = 3 * (2 + Real.sqrt 6) / 4 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hb_eq]
    linear_combination (1 / 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  simp only [mul_one, one_pow, div_eq_mul_inv, mul_inv]
  rw [← inv_pow (trialParamA ^ 2) 3, ← inv_pow (trialParamA ^ 2) 2,
    ← inv_pow (1 - trialParamA ^ 2) 3, hb_inv, h1b_inv, ha_inv, hb_eq]
  set s2 := Real.sqrt 2
  set s3 := Real.sqrt 3
  set s6 := s2 * s3
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : s6 ^ 2 = 6 := by
    calc s6 ^ 2 = s2 ^ 2 * s3 ^ 2 := by dsimp [s6]; ring
      _ = 6 := by rw [hs2, hs3]; norm_num
  have h1 : (2 + s6) ^ 3 = 44 + 18 * s6 := by
    calc (2 + s6) ^ 3 = 8 + 12 * s6 + 6 * s6 ^ 2 + s6 ^ 2 * s6 := by ring
      _ = 44 + 18 * s6 := by rw [hs6]; ring
  have h2 : (7 - 2 * s6) ^ 2 = 73 - 28 * s6 := by
    calc (7 - 2 * s6) ^ 2 = 49 - 28 * s6 + 4 * s6 ^ 2 := by ring
      _ = 73 - 28 * s6 := by rw [hs6]; ring
  have h3 : (7 - 2 * s6) ^ 3 = 847 - 342 * s6 := by
    calc (7 - 2 * s6) ^ 3 = (7 - 2 * s6) ^ 2 * (7 - 2 * s6) := by ring
      _ = 511 - 342 * s6 + 56 * s6 ^ 2 := by rw [h2]; ring
      _ = 847 - 342 * s6 := by rw [hs6]; ring
  have h4 : (7 - 2 * s6) ^ 4 = 10033 - 4088 * s6 := by
    calc (7 - 2 * s6) ^ 4 = (7 - 2 * s6) ^ 3 * (7 - 2 * s6) := by ring
      _ = 5929 - 4088 * s6 + 684 * s6 ^ 2 := by rw [h3]; ring
      _ = 10033 - 4088 * s6 := by rw [hs6]; ring
  have h5 : (7 - 2 * s6) ^ 5 = 119287 - 48682 * s6 := by
    calc (7 - 2 * s6) ^ 5 = (7 - 2 * s6) ^ 4 * (7 - 2 * s6) := by ring
      _ = 70231 - 48682 * s6 + 8176 * s6 ^ 2 := by rw [h4]; ring
      _ = 119287 - 48682 * s6 := by rw [hs6]; ring
  have h6 : (7 + 2 * s6) ^ 2 = 73 + 28 * s6 := by
    calc (7 + 2 * s6) ^ 2 = 49 + 28 * s6 + 4 * s6 ^ 2 := by ring
      _ = 73 + 28 * s6 := by rw [hs6]; ring
  have h7 : (7 + 2 * s6) ^ 3 = 847 + 342 * s6 := by
    calc (7 + 2 * s6) ^ 3 = (7 + 2 * s6) ^ 2 * (7 + 2 * s6) := by ring
      _ = 511 + 342 * s6 + 56 * s6 ^ 2 := by rw [h6]; ring
      _ = 847 + 342 * s6 := by rw [hs6]; ring
  have h8 : (7 + 2 * s6) ^ 4 = 10033 + 4088 * s6 := by
    calc (7 + 2 * s6) ^ 4 = (7 + 2 * s6) ^ 3 * (7 + 2 * s6) := by ring
      _ = 5929 + 4088 * s6 + 684 * s6 ^ 2 := by rw [h7]; ring
      _ = 10033 + 4088 * s6 := by rw [hs6]; ring
  rw [show trialParamA = 5 / (3 * s2 + s3) from rfl, sqrt6_eq_mul, ← show s6 = s2 * s3 from rfl]
  have hb_inv4 : ((((7 - 2 * s6) / 3) ^ 4)⁻¹ : ℝ) = ((trialParamA ^ 2)⁻¹) ^ 4 := by
    rw [← inv_pow, show s6 = Real.sqrt 6 from sqrt6_eq_mul.symm, ← hb_eq]
  rw [show (3 * (2 + s6) / 4) ^ 3 = 27 / 64 * (2 + s6) ^ 3 by ring, hb_inv4]
  rw [hb_inv, sqrt6_eq_mul, ← show s6 = s2 * s3 from rfl,
    show (3 * (7 + 2 * s6) / 25) ^ 4 = (81 / 390625) * (7 + 2 * s6) ^ 4 by ring,
    show (3 * (7 + 2 * s6) / 25) ^ 3 = (27 / 15625) * (7 + 2 * s6) ^ 3 by ring,
    show (3 * (7 + 2 * s6) / 25) ^ 2 = (9 / 625) * (7 + 2 * s6) ^ 2 by ring,
    show ((7 - 2 * s6) / 3) ^ 5 = (7 - 2 * s6) ^ 5 / 243 by ring,
    show ((7 - 2 * s6) / 3) ^ 4 = (7 - 2 * s6) ^ 4 / 81 by ring,
    show ((7 - 2 * s6) / 3) ^ 3 = (7 - 2 * s6) ^ 3 / 27 by ring,
    show ((7 - 2 * s6) / 3) ^ 2 = (7 - 2 * s6) ^ 2 / 9 by ring]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  set L := Real.artanh (5 * (3 * s2 + s3)⁻¹)
  change _ = _
  have hs6_3 : s6 ^ 3 = 6 * s6 := by calc s6 ^ 3 = s6 ^ 2 * s6 := by ring
    _ = 6 * s6 := by rw [hs6]
  have hs2_4 : s2 ^ 4 = 4 := by
    calc s2 ^ 4 = (s2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  have hs3_4 : s3 ^ 4 = 9 := by
    calc s3 ^ 4 = (s3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hs3]; norm_num
  have hL : Real.artanh ((s2 * 3 + s3)⁻¹ * 5) = L := by dsimp [L]; ring_nf
  ring_nf
  rw [hL, hs6, hs6_3]
  dsimp [s6]
  ring_nf
  rw [hs2_4, hs3_4, hs2, hs3]
  ring_nf

private theorem integrable_and_integral_trialWh (h : ℝ) :
    Integrable (extEnergyDensity (trialWh h)) ∧
      ∫ x : ℝ, extEnergyDensity (trialWh h) x = trialWhNormalizedEnergy h := by
  have htop : Tendsto (fun y ↦ trialAntiderivU trialParamA (h + 1) (extW1 y))
      atTop (𝓝 (trialAntiderivU trialParamA (h + 1) 1)) :=
    (continuousAt_trialAntiderivU h (by norm_num)).tendsto.comp tendsto_extW1_atTop
  have hbot : Tendsto (fun y ↦ trialAntiderivU trialParamA (h + 1) (extW1 y))
      atBot (𝓝 (-trialAntiderivU trialParamA (h + 1) 1)) := by
    rw [← trialAntiderivU_odd]
    exact (continuousAt_trialAntiderivU h (by norm_num)).tendsto.comp tendsto_extW1_atBot
  have hint := integrable_and_integral_of_hasDerivAt_of_nonneg (hasDerivAt_trialAntideriv h)
    (extEnergyDensity_nonneg (trialWh h)) hbot htop
  exact ⟨hint.1, by rw [hint.2, sub_neg_eq_add, ← two_mul, two_mul_trialAntiderivU_one_eq]⟩

/-- Integrability of `extEnergyDensity (trialWh h)` over `ℝ` for every `h : ℝ`. -/
theorem integrable_extEnergyDensity_trialWh (h : ℝ) :
    Integrable (extEnergyDensity (trialWh h)) :=
  (integrable_and_integral_trialWh h).1

/-- Exact closed-form exterior energy `E(W_h) = 2π · trialWhNormalizedEnergy h` for every
`h : ℝ`. -/
theorem extStaticEnergy_trialWh_eq (h : ℝ) :
    extStaticEnergy (trialWh h) = 2 * Real.pi * trialWhNormalizedEnergy h := by
  rw [extStaticEnergy_def, (integrable_and_integral_trialWh h).2]

/-- Extended (`ℝ≥0∞`) closed-form exterior energy of `trialWh h`. -/
theorem extStaticEnergyENN_trialWh_eq (h : ℝ) :
    extStaticEnergyENN (trialWh h) = ENNReal.ofReal (2 * Real.pi * trialWhNormalizedEnergy h) := by
  rw [extStaticEnergyENN_eq_ofReal (integrable_extEnergyDensity_trialWh h),
    extStaticEnergy_trialWh_eq]

/-- Integrability of `extEnergyDensity extW2` over `ℝ`. -/
theorem integrable_extEnergyDensity_extW2 : Integrable (extEnergyDensity extW2) := by
  rw [← trialWh_canonicalHeight]; exact integrable_extEnergyDensity_trialWh canonicalHeight

/-- Exact closed-form exterior energy `E(W₂) = extW2EnergyExact`. -/
theorem extStaticEnergy_extW2 : extStaticEnergy extW2 = extW2EnergyExact := by
  rw [← trialWh_canonicalHeight, extStaticEnergy_trialWh_eq, extW2EnergyExact_def,
    trialWhNormalizedEnergy_apply]
  dsimp only
  have hc0 : canonicalHeight + 1 = (6 - Real.sqrt 6) / 3 := by
    rw [canonicalHeight_def]
    have hd : (3 + Real.sqrt 6 : ℝ) ≠ 0 := by positivity
    rw [div_add_one hd, div_eq_div_iff hd three_ne_zero]
    have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    linear_combination hs6
  have hden : 35368572 * Real.sqrt 3 + 43079049 * Real.sqrt 2 ≠ 0 := by positivity
  rw [hc0, mul_eq_mul_left_iff]; left
  rw [eq_div_iff hden, sqrt6_eq_mul]
  set L := Real.artanh (5 / (3 * Real.sqrt 2 + Real.sqrt 3))
  set s2 := Real.sqrt 2
  set s3 := Real.sqrt 3
  have hs2_2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_3 : s2 ^ 3 = 2 * s2 := by calc s2 ^ 3 = s2 ^ 2 * s2 := by ring
    _ = 2 * s2 := by rw [hs2_2]
  have hs2_4 : s2 ^ 4 = 4 := by calc s2 ^ 4 = (s2 ^ 2) ^ 2 := by ring
    _ = 4 := by rw [hs2_2]; norm_num
  have hs2_5 : s2 ^ 5 = 4 * s2 := by calc s2 ^ 5 = s2 ^ 4 * s2 := by ring
    _ = 4 * s2 := by rw [hs2_4]
  have hs2_6 : s2 ^ 6 = 8 := by calc s2 ^ 6 = (s2 ^ 2) ^ 3 := by ring
    _ = 8 := by rw [hs2_2]; norm_num
  have hs3_2 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by calc s3 ^ 3 = s3 ^ 2 * s3 := by ring
    _ = 3 * s3 := by rw [hs3_2]
  have hs3_4 : s3 ^ 4 = 9 := by calc s3 ^ 4 = (s3 ^ 2) ^ 2 := by ring
    _ = 9 := by rw [hs3_2]; norm_num
  have hs3_5 : s3 ^ 5 = 9 * s3 := by calc s3 ^ 5 = s3 ^ 4 * s3 := by ring
    _ = 9 * s3 := by rw [hs3_4]
  have hs3_6 : s3 ^ 6 = 27 := by calc s3 ^ 6 = (s3 ^ 2) ^ 3 := by ring
    _ = 27 := by rw [hs3_2]; norm_num
  ring_nf
  rw [hs2_6, hs2_5, hs2_4, hs2_3, hs2_2, hs3_6, hs3_5, hs3_4, hs3_3, hs3_2]
  ring

/-- Extended (`ℝ≥0∞`) closed-form exterior energy `E(W₂) = ENNReal.ofReal extW2EnergyExact`. -/
theorem extStaticEnergyENN_extW2 :
    extStaticEnergyENN extW2 = ENNReal.ofReal extW2EnergyExact := by
  rw [extStaticEnergyENN_eq_ofReal integrable_extEnergyDensity_extW2, extStaticEnergy_extW2]

/-- Infinite total exterior energy `E(W₃) = ⊤` of the singular solution `W₃`. -/
theorem extStaticEnergyENN_extW3 : extStaticEnergyENN extW3 = ⊤ := by
  rw [extStaticEnergyENN_def]
  have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  let M1 : ℝ := 2 * Real.cosh (extSingPos + 1)
  let C1 : ℝ := extC (extSingPos + 1)
  have hM1 : 0 < M1 := by dsimp [M1]; positivity
  have hC1 : 0 < C1 := extC_pos _
  have htop : ∫⁻ x : ℝ, ENNReal.ofReal (extEnergyDensity extW3 x) = ⊤ := by
    rw [← setLIntegral_univ]
    refine setLIntegral_eq_top_of_inv_sq_right (x₀ := extSingPos) (δ := 1)
      (c := 9 / (M1 ^ 2 * C1 ^ 2)) (by positivity) zero_lt_one (subset_univ _) fun x hx ↦ ?_
    have hx_pos : 0 < x - extSingPos := sub_pos.mpr hx.1
    let D : ℝ → ℝ := fun y ↦ 2 * Real.cosh y + 4 - 3 * Real.sqrt 6
    have hD0 : D extSingPos = 0 := by dsimp [D]; linarith [two_mul_cosh_extSingPos]
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope D (fun y ↦ 2 * Real.sinh y) hx.1
      (((continuous_const.mul Real.continuous_cosh).add continuous_const).sub
        continuous_const).continuousOn
      (fun y _ ↦ (((Real.hasDerivAt_cosh y).const_mul 2).add_const 4).sub_const _)
    have hsinh_pos : 0 < 2 * Real.sinh ξ :=
      mul_pos two_pos (Real.sinh_pos_iff.mpr (extSingPos_pos.trans hξ.1))
    have hsinh_le : 2 * Real.sinh ξ ≤ M1 := by
      dsimp [M1]
      have h1 : Real.sinh ξ ≤ Real.cosh ξ := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-ξ)]
      have h2 : Real.cosh ξ ≤ Real.cosh (extSingPos + 1) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (extSingPos_pos.trans hξ.1).le,
          abs_of_nonneg (by linarith [extSingPos_pos])]
        exact (hξ.2.trans hx.2).le
      linarith
    have hDx_eq : D x = 2 * Real.sinh ξ * (x - extSingPos) := by
      rw [hD0, sub_zero, eq_div_iff hx_pos.ne'] at hmvt; linarith
    have hDx_pos : 0 < D x := by rw [hDx_eq]; positivity
    have hDx_le : D x ≤ M1 * (x - extSingPos) := by
      rw [hDx_eq]; exact mul_le_mul_of_nonneg_right hsinh_le hx_pos.le
    have hw3_eq : extW3 x = 1 + (4 * Real.sqrt 6 - 6) / D x := by
      rw [extW3_apply]
      change (2 * Real.cosh x - 2 + Real.sqrt 6) / D x = 1 + (4 * Real.sqrt 6 - 6) / D x
      field_simp [hDx_pos.ne']
      dsimp [D]; ring
    have hw3_sub : 3 / (M1 * (x - extSingPos)) ≤ extW3 x - 1 := by
      rw [hw3_eq, add_sub_cancel_left]
      exact (div_le_div_of_nonneg_left (by norm_num) hDx_pos hDx_le).trans
        (div_le_div_of_nonneg_right (by linarith [sqrt6_bounds.1]) hDx_pos.le)
    have hw3_sq : 6 / (M1 * (x - extSingPos)) ≤ extW3 x ^ 2 - 1 := by
      calc 6 / (M1 * (x - extSingPos)) = 2 * (3 / (M1 * (x - extSingPos))) := by ring
        _ ≤ (extW3 x + 1) * (extW3 x - 1) := by
          nlinarith [show 0 < 3 / (M1 * (x - extSingPos)) by positivity]
        _ = extW3 x ^ 2 - 1 := by ring
    have hsq1 : (6 / (M1 * (x - extSingPos))) ^ 2 ≤ (1 - extW3 x ^ 2) ^ 2 := by
      rw [show (1 - extW3 x ^ 2) ^ 2 = (extW3 x ^ 2 - 1) ^ 2 by ring]
      exact sq_le_sq' (by linarith [show 0 ≤ 6 / (M1 * (x - extSingPos)) by positivity]) hw3_sq
    have hC_sq_le : 4 * extC x ^ 2 ≤ 4 * C1 ^ 2 := by
      have hC_le : extC x ≤ C1 := by
        dsimp [C1]; rw [extC_def, extC_def, Real.cosh_le_cosh,
          abs_of_nonneg (by linarith [extSingPos_pos, hx.1]),
          abs_of_nonneg (by linarith [extSingPos_pos])]
        linarith [hx.2]
      nlinarith [extC_pos x]
    rw [extEnergyDensity_apply]
    have hkin : 0 ≤ deriv extW3 x ^ 2 / (2 * extC x ^ 2) := by
      have := extC_pos x; positivity
    have hpot : 9 / (M1 ^ 2 * C1 ^ 2) / (x - extSingPos) ^ 2 ≤
        (1 - extW3 x ^ 2) ^ 2 / (4 * extC x ^ 2) := by
      calc 9 / (M1 ^ 2 * C1 ^ 2) / (x - extSingPos) ^ 2
          = (6 / (M1 * (x - extSingPos))) ^ 2 / (4 * C1 ^ 2) := by
            field_simp [hM1.ne', hC1.ne', hx_pos.ne']; ring
        _ ≤ (6 / (M1 * (x - extSingPos))) ^ 2 / (4 * extC x ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by have := extC_pos x; positivity) hC_sq_le
        _ ≤ (1 - extW3 x ^ 2) ^ 2 / (4 * extC x ^ 2) :=
          div_le_div_of_nonneg_right hsq1 (by have := extC_pos x; positivity)
    linarith
  rw [htop, ENNReal.mul_top hpi]

/-- Non-integrability of `extEnergyDensity extW3` on `ℝ`. -/
theorem not_integrable_extEnergyDensity_extW3 : ¬ Integrable (extEnergyDensity extW3) :=
  fun h ↦ ENNReal.ofReal_ne_top
    ((extStaticEnergyENN_eq_ofReal h).symm.trans extStaticEnergyENN_extW3)

end ExteriorEnergies

end Papers.arxiv_2012_12452
