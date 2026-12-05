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

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2012_12452.ConformalCharts

/-!
# Static Monopole Equations, Closed-Form Profiles, and Energy Functionals

Shared canonical definitions and foundational equivalences for the exterior and interior static
Yang–Mills monopole ODEs, closed-form regular and singular profiles `W₁, W₂, W₃` and
`w₁, w₂, w₃`, the `W_h` trial profile family at canonical height `h₀ = 1 / (3 + √6)`, extended
(`ℝ≥0∞`) and real-valued static energy functionals, local absolute continuity classes, and the
four variational infima `η, η₀, I₀, σ₀` under standard Lean axioms.

## Main declarations
`IsExtStaticSol`, `IsExtStaticDivSol`, `isExtStaticSol_iff_isExtStaticDivSol`,
`IsHalfLineStaticSol`, `IsIntStaticSol`, `IsIntStaticDivSol`,
`isIntStaticSol_iff_isIntStaticDivSol`, `extW1`, `extW2`, `extW3`, `extSingPos`,
`extSingRadiusPos`, `extSingRadiusNeg`, `extW2ZeroPos`, `extW2EnergyExact`, `intW1`, `intW2`,
`intW3`, `intSingX0`, `intThresholdRadiusCoeff`, `canonicalHeight`, `trialHeightParam`,
`trialWh`, `extEnergyDensity`, `extStaticEnergyENN`, `extStaticEnergy`, `halfLineDensity`,
`halfLineEnergyENN`, `halfLineEnergy`, `partialHalfLineEnergy`, `intEnergyDensity`,
`intStaticEnergyENN`, `intTruncEnergyENN`, `intTruncEnergy`, `IsLocAC`, `IsLocACOnIci`,
`IsAdmEta`, `etaInfENN`, `etaInf`, `IsAdmEta0`, `eta0InfENN`, `eta0Inf`, `IsAdmHalfLine`,
`halfLineInfENN`, `halfLineInf`, `IsAdmSigma0`, `sigma0InfENN`, `sigma0Inf`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): `\label{xx2.15}`,
`\label{x2.21}`, `\label{3.1}`, `\label{3.2}`, `\label{3.4}`–`\label{3.7}`, `\label{3.10}`–
`\label{3.16}`, `\label{4.1}`, `\label{4.5}`, `\label{4.6}`, `\label{5.1}`, `\label{5.7}`,
`\label{5.21}`, `\label{5.24}`.
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### 1. Static Monopole ODEs and Divergence-Form Equivalences -/
section StaticODEs
/-- Exterior static monopole equation `W'' - tanh(x / 2) W' + W (1 - W²) = 0` on `ℝ`. -/
def IsExtStaticSol (W : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 W ∧
    ∀ x : ℝ, deriv (deriv W) x - Real.tanh (x / 2) * deriv W x + W x * (1 - W x ^ 2) = 0

theorem isExtStaticSol_def (W : ℝ → ℝ) :
    IsExtStaticSol W = (ContDiff ℝ 2 W ∧
      ∀ x : ℝ, deriv (deriv W) x - Real.tanh (x / 2) * deriv W x + W x * (1 - W x ^ 2) = 0) :=
  by rfl

@[simp, grind =] theorem isExtStaticSol_iff {W : ℝ → ℝ} :
    IsExtStaticSol W ↔ ContDiff ℝ 2 W ∧
      ∀ x : ℝ, deriv (deriv W) x - Real.tanh (x / 2) * deriv W x + W x * (1 - W x ^ 2) = 0 :=
  by rfl

/-- Divergence-form exterior static equation `(W' / C²)′ + (1 - W²) W / C² = 0` on `ℝ`. -/
def IsExtStaticDivSol (W : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 W ∧
    ∀ x : ℝ, deriv (fun y ↦ deriv W y / extC y ^ 2) x + (1 - W x ^ 2) * W x / extC x ^ 2 = 0

theorem isExtStaticDivSol_def (W : ℝ → ℝ) :
    IsExtStaticDivSol W = (ContDiff ℝ 2 W ∧
      ∀ x : ℝ, deriv (fun y ↦ deriv W y / extC y ^ 2) x +
        (1 - W x ^ 2) * W x / extC x ^ 2 = 0) := by rfl

@[simp, grind =] theorem isExtStaticDivSol_iff {W : ℝ → ℝ} :
    IsExtStaticDivSol W ↔ ContDiff ℝ 2 W ∧
      ∀ x : ℝ, deriv (fun y ↦ deriv W y / extC y ^ 2) x +
        (1 - W x ^ 2) * W x / extC x ^ 2 = 0 := by rfl

/-- Pointwise derivative identity `(W' / C²)′ = (W'' - tanh(x / 2) W') / C²` for `C²` functions. -/
theorem hasDerivAt_deriv_div_extC_sq {W : ℝ → ℝ} {x : ℝ} (hW : ContDiffAt ℝ 2 W x) :
    HasDerivAt (fun y ↦ deriv W y / extC y ^ 2)
      ((deriv (deriv W) x - Real.tanh (x / 2) * deriv W x) / extC x ^ 2) x := by
  have hdW : HasDerivAt (deriv W) (deriv (deriv W) x) x :=
    ((hW.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide)).hasDerivAt
  have hC0 : extC x ^ 2 ≠ 0 := pow_ne_zero 2 (extC_pos x).ne'
  refine ((hdW.fun_mul (hasDerivAt_inv_extC_sq x)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
  field_simp [hC0]; ring

/-- Equivalence between `IsExtStaticSol` and `IsExtStaticDivSol` on `ℝ`. -/
theorem isExtStaticSol_iff_isExtStaticDivSol {W : ℝ → ℝ} :
    IsExtStaticSol W ↔ IsExtStaticDivSol W := by
  rw [isExtStaticSol_iff, isExtStaticDivSol_iff]
  refine and_congr_right fun hW ↦ forall_congr' fun x ↦ ?_
  rw [(hasDerivAt_deriv_div_extC_sq hW.contDiffAt).deriv, ← add_div,
    div_eq_zero_iff]
  have hC0 : extC x ^ 2 ≠ 0 := pow_ne_zero 2 (extC_pos x).ne'
  simp only [hC0, or_false]
  constructor <;> intro h <;> linarith

/-- Half-line static initial-value equation `(W' / C²)′ + C⁻² (1 - W²) W = 0, W(0) = 0` on
`[0, ∞)`. -/
def IsHalfLineStaticSol (W : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 W (Ici 0) ∧ W 0 = 0 ∧
    ∀ x ∈ Ici (0 : ℝ),
      derivWithin (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) (Ici 0) x +
        (1 - W x ^ 2) * W x / extC x ^ 2 = 0

theorem isHalfLineStaticSol_def (W : ℝ → ℝ) :
    IsHalfLineStaticSol W = (ContDiffOn ℝ 2 W (Ici 0) ∧ W 0 = 0 ∧
      ∀ x ∈ Ici (0 : ℝ),
        derivWithin (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) (Ici 0) x +
          (1 - W x ^ 2) * W x / extC x ^ 2 = 0) := by rfl

@[simp, grind =] theorem isHalfLineStaticSol_iff {W : ℝ → ℝ} :
    IsHalfLineStaticSol W ↔ ContDiffOn ℝ 2 W (Ici 0) ∧ W 0 = 0 ∧
      ∀ x ∈ Ici (0 : ℝ),
        derivWithin (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) (Ici 0) x +
          (1 - W x ^ 2) * W x / extC x ^ 2 = 0 := by rfl

/-- Any full-line static solution `W` with `W 0 = 0` restricts to a half-line static solution. -/
theorem IsExtStaticSol.isHalfLineStaticSol {W : ℝ → ℝ} (hW : IsExtStaticSol W) (h0 : W 0 = 0) :
    IsHalfLineStaticSol W := by
  have hdiv := isExtStaticSol_iff_isExtStaticDivSol.mp hW
  refine ⟨hW.1.contDiffOn, h0, fun x hx ↦ ?_⟩
  have hd1 : EqOn (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2)
      (fun y ↦ deriv W y / extC y ^ 2) (Ici 0) := fun y hy ↦ by
    dsimp only
    rw [(hW.1.differentiable (by decide) y).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 y hy)]
  have hdiffq : DifferentiableAt ℝ (fun y ↦ deriv W y / extC y ^ 2) x :=
    (hasDerivAt_deriv_div_extC_sq hW.1.contDiffAt).differentiableAt
  rw [derivWithin_congr hd1 (hd1 hx),
    hdiffq.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)]
  exact hdiv.2 x

/-- On `(0, ∞)`, any half-line static solution satisfies the ordinary divergence and non-divergence
equations with standard `deriv`. -/
theorem IsHalfLineStaticSol.eq_on_Ioi {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) {x : ℝ}
    (hx : 0 < x) :
    deriv (fun y ↦ deriv W y / extC y ^ 2) x + (1 - W x ^ 2) * W x / extC x ^ 2 = 0 ∧
      deriv (deriv W) x - Real.tanh (x / 2) * deriv W x + W x * (1 - W x ^ 2) = 0 := by
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 x := Ici_mem_nhds hx
  have hW2 : ContDiffAt ℝ 2 W x := hW.1.contDiffAt hnhds
  have hev : (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) =ᶠ[𝓝 x]
      fun y ↦ deriv W y / extC y ^ 2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
  have hdiv0 := hW.2.2 x hx.le
  rw [derivWithin_of_mem_nhds hnhds, hev.deriv_eq] at hdiv0
  refine ⟨hdiv0, ?_⟩
  have hq := (hasDerivAt_deriv_div_extC_sq hW2).deriv
  rw [hq, ← add_div, div_eq_zero_iff] at hdiv0
  rcases hdiv0 with h0 | hC
  · linarith
  · exact absurd hC (pow_ne_zero 2 (extC_pos x).ne')

/-- Interior static monopole equation `W'' - coth(x / 2) W' + W (1 - W²) = 0` on `(-∞, 0)`. -/
def IsIntStaticSol (W : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 W (Iio 0) ∧
    ∀ x < 0, deriv (deriv W) x - (Real.tanh (x / 2))⁻¹ * deriv W x + W x * (1 - W x ^ 2) = 0

theorem isIntStaticSol_def (W : ℝ → ℝ) :
    IsIntStaticSol W = (ContDiffOn ℝ 2 W (Iio 0) ∧
      ∀ x < 0,
        deriv (deriv W) x - (Real.tanh (x / 2))⁻¹ * deriv W x + W x * (1 - W x ^ 2) = 0) := by rfl

@[simp, grind =] theorem isIntStaticSol_iff {W : ℝ → ℝ} :
    IsIntStaticSol W ↔ ContDiffOn ℝ 2 W (Iio 0) ∧
      ∀ x < 0,
        deriv (deriv W) x - (Real.tanh (x / 2))⁻¹ * deriv W x + W x * (1 - W x ^ 2) = 0 :=
  by rfl

/-- Divergence-form interior static equation `(W' / S²)′ + (1 - W²) W / S² = 0` on `(-∞, 0)`. -/
def IsIntStaticDivSol (W : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 W (Iio 0) ∧
    ∀ x < 0, deriv (fun y ↦ deriv W y / intS y ^ 2) x + (1 - W x ^ 2) * W x / intS x ^ 2 = 0

theorem isIntStaticDivSol_def (W : ℝ → ℝ) :
    IsIntStaticDivSol W = (ContDiffOn ℝ 2 W (Iio 0) ∧
      ∀ x < 0,
        deriv (fun y ↦ deriv W y / intS y ^ 2) x + (1 - W x ^ 2) * W x / intS x ^ 2 = 0) := by rfl

@[simp, grind =] theorem isIntStaticDivSol_iff {W : ℝ → ℝ} :
    IsIntStaticDivSol W ↔ ContDiffOn ℝ 2 W (Iio 0) ∧
      ∀ x < 0,
        deriv (fun y ↦ deriv W y / intS y ^ 2) x + (1 - W x ^ 2) * W x / intS x ^ 2 = 0 :=
  by rfl

/-- Pointwise derivative `(W' / S²)′ = (W'' - coth(x / 2) W') / S²` away from `x = 0`. -/
theorem hasDerivAt_deriv_div_intS_sq {W : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hW : ContDiffAt ℝ 2 W x) :
    HasDerivAt (fun y ↦ deriv W y / intS y ^ 2)
      ((deriv (deriv W) x - (Real.tanh (x / 2))⁻¹ * deriv W x) / intS x ^ 2) x := by
  have hdW : HasDerivAt (deriv W) (deriv (deriv W) x) x :=
    ((hW.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide)).hasDerivAt
  have hS0 : intS x ^ 2 ≠ 0 := pow_ne_zero 2 (intS_ne_zero hx)
  refine ((hdW.fun_mul (hasDerivAt_inv_intS_sq hx)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
  field_simp [hS0]; ring

/-- Equivalence between `IsIntStaticSol` and `IsIntStaticDivSol` on `(-∞, 0)`. -/
theorem isIntStaticSol_iff_isIntStaticDivSol {W : ℝ → ℝ} :
    IsIntStaticSol W ↔ IsIntStaticDivSol W := by
  rw [isIntStaticSol_iff, isIntStaticDivSol_iff]
  refine and_congr_right fun hW ↦ forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
  have hW2 : ContDiffAt ℝ 2 W x := hW.contDiffAt (Iio_mem_nhds hx)
  have hS0 : intS x ^ 2 ≠ 0 := pow_ne_zero 2 (intS_ne_zero hx.ne)
  rw [(hasDerivAt_deriv_div_intS_sq hx.ne hW2).deriv, ← add_div, div_eq_zero_iff]
  simp only [hS0, or_false]
  constructor <;> intro h <;> linarith
end StaticODEs

/-! ### 2. Closed-Form Exterior and Interior Profiles and Trial Family -/
section ExactProfiles
/-- First closed-form regular exterior monopole profile `W₁(x) = tanh(x / 2)`. -/
noncomputable def extW1 (x : ℝ) : ℝ := Real.tanh (x / 2)
theorem extW1_def : extW1 = fun x ↦ Real.tanh (x / 2) := by rfl
@[simp, grind =] theorem extW1_apply (x : ℝ) : extW1 x = Real.tanh (x / 2) := by rfl
/-- Value of `extW1` at the origin `x = 0`. -/
theorem extW1_zero : extW1 0 = 0 := by simp

/-- Second closed-form regular exterior monopole profile
`W₂(x) = (2 cosh x - 2 - √6) / (2 cosh x + 4 + 3 √6)`. -/
noncomputable def extW2 (x : ℝ) : ℝ :=
  (2 * Real.cosh x - 2 - Real.sqrt 6) / (2 * Real.cosh x + 4 + 3 * Real.sqrt 6)
theorem extW2_def : extW2 = fun x ↦
    (2 * Real.cosh x - 2 - Real.sqrt 6) / (2 * Real.cosh x + 4 + 3 * Real.sqrt 6) := by rfl
@[simp, grind =] theorem extW2_apply (x : ℝ) : extW2 x =
    (2 * Real.cosh x - 2 - Real.sqrt 6) / (2 * Real.cosh x + 4 + 3 * Real.sqrt 6) := by rfl

/-- Third closed-form singular exterior monopole profile
`W₃(x) = (2 cosh x - 2 + √6) / (2 cosh x + 4 - 3 √6)`. -/
noncomputable def extW3 (x : ℝ) : ℝ :=
  (2 * Real.cosh x - 2 + Real.sqrt 6) / (2 * Real.cosh x + 4 - 3 * Real.sqrt 6)
theorem extW3_def : extW3 = fun x ↦
    (2 * Real.cosh x - 2 + Real.sqrt 6) / (2 * Real.cosh x + 4 - 3 * Real.sqrt 6) := by rfl
@[simp, grind =] theorem extW3_apply (x : ℝ) : extW3 x =
    (2 * Real.cosh x - 2 + Real.sqrt 6) / (2 * Real.cosh x + 4 - 3 * Real.sqrt 6) := by rfl

/-- Positive singular coordinate `x₊ = log (3 √6 / 2 + 2 √3 - 2 - 3 √2 / 2)` of `W₃`. -/
noncomputable def extSingPos : ℝ :=
  Real.log (3 * Real.sqrt 6 / 2 + 2 * Real.sqrt 3 - 2 - 3 * Real.sqrt 2 / 2)
theorem extSingPos_def :
    extSingPos = Real.log (3 * Real.sqrt 6 / 2 + 2 * Real.sqrt 3 - 2 - 3 * Real.sqrt 2 / 2) :=
  by rfl

/-- Outer singular radius `r₊ = (1 + exp x₊) M` of `W₃`. -/
noncomputable def extSingRadiusPos (M : ℝ) : ℝ := (1 + Real.exp extSingPos) * M
theorem extSingRadiusPos_def (M : ℝ) : extSingRadiusPos M = (1 + Real.exp extSingPos) * M :=
  by rfl

/-- Inner singular radius `r₋ = (1 + exp(-x₊)) M` of `W₃`. -/
noncomputable def extSingRadiusNeg (M : ℝ) : ℝ := (1 + Real.exp (-extSingPos)) * M
theorem extSingRadiusNeg_def (M : ℝ) : extSingRadiusNeg M = (1 + Real.exp (-extSingPos)) * M :=
  by rfl

/-- Positive zero `x₀⁺ = log (1 + √6 / 2 + √(6 + 4 √6) / 2)` of `W₂`. -/
noncomputable def extW2ZeroPos : ℝ :=
  Real.log (1 + Real.sqrt 6 / 2 + Real.sqrt (6 + 4 * Real.sqrt 6) / 2)
theorem extW2ZeroPos_def :
    extW2ZeroPos = Real.log (1 + Real.sqrt 6 / 2 + Real.sqrt (6 + 4 * Real.sqrt 6) / 2) := by rfl

/-- Exact closed-form energy expression for `E(W₂)`. -/
noncomputable def extW2EnergyExact : ℝ :=
  2 * Real.pi *
    (((12198704 * Real.sqrt 2 * Real.sqrt 3 + 30388736) *
        Real.artanh (5 / (3 * Real.sqrt 2 + Real.sqrt 3)) +
        15707196 * Real.sqrt 2 + 13222288 * Real.sqrt 3) /
      (35368572 * Real.sqrt 3 + 43079049 * Real.sqrt 2))
theorem extW2EnergyExact_def : extW2EnergyExact =
  2 * Real.pi *
    (((12198704 * Real.sqrt 2 * Real.sqrt 3 + 30388736) *
        Real.artanh (5 / (3 * Real.sqrt 2 + Real.sqrt 3)) +
        15707196 * Real.sqrt 2 + 13222288 * Real.sqrt 3) /
      (35368572 * Real.sqrt 3 + 43079049 * Real.sqrt 2)) := by rfl

/-- First interior closed-form monopole profile `w₁(x) = coth(x / 2)`. -/
noncomputable def intW1 (x : ℝ) : ℝ := (Real.tanh (x / 2))⁻¹
theorem intW1_def : intW1 = fun x ↦ (Real.tanh (x / 2))⁻¹ := by rfl
@[simp, grind =] theorem intW1_apply (x : ℝ) : intW1 x = (Real.tanh (x / 2))⁻¹ := by rfl

/-- Second interior closed-form monopole profile
`w₂(x) = (2 cosh x + 2 - √6) / (2 cosh x - 4 + 3 √6)`. -/
noncomputable def intW2 (x : ℝ) : ℝ :=
  (2 * Real.cosh x + 2 - Real.sqrt 6) / (2 * Real.cosh x - 4 + 3 * Real.sqrt 6)
theorem intW2_def : intW2 = fun x ↦
    (2 * Real.cosh x + 2 - Real.sqrt 6) / (2 * Real.cosh x - 4 + 3 * Real.sqrt 6) := by rfl
@[simp, grind =] theorem intW2_apply (x : ℝ) : intW2 x =
    (2 * Real.cosh x + 2 - Real.sqrt 6) / (2 * Real.cosh x - 4 + 3 * Real.sqrt 6) := by rfl

/-- Third interior closed-form singular monopole profile
`w₃(x) = (2 cosh x + 2 + √6) / (2 cosh x - 4 - 3 √6)`. -/
noncomputable def intW3 (x : ℝ) : ℝ :=
  (2 * Real.cosh x + 2 + Real.sqrt 6) / (2 * Real.cosh x - 4 - 3 * Real.sqrt 6)
theorem intW3_def : intW3 = fun x ↦
    (2 * Real.cosh x + 2 + Real.sqrt 6) / (2 * Real.cosh x - 4 - 3 * Real.sqrt 6) := by rfl
@[simp, grind =] theorem intW3_apply (x : ℝ) : intW3 x =
    (2 * Real.cosh x + 2 + Real.sqrt 6) / (2 * Real.cosh x - 4 - 3 * Real.sqrt 6) := by rfl

/-- Negative singular coordinate `x₀ = -log (2 (1 + √3) + (3 / √2) (1 + √3))` of `w₃`. -/
noncomputable def intSingX0 : ℝ :=
  -Real.log (2 * (1 + Real.sqrt 3) + 3 / Real.sqrt 2 * (1 + Real.sqrt 3))
theorem intSingX0_def :
    intSingX0 = -Real.log (2 * (1 + Real.sqrt 3) + 3 / Real.sqrt 2 * (1 + Real.sqrt 3)) := by rfl

/-- Dimensionless interior finite-energy threshold coefficient
`((3 + 3 √3) √2 + 4 √3 + 2) / ((3 + 3 √3) √2 + 4 √3 + 4)` for `r_B / M`. -/
noncomputable def intThresholdRadiusCoeff : ℝ :=
  ((3 + 3 * Real.sqrt 3) * Real.sqrt 2 + 4 * Real.sqrt 3 + 2) /
    ((3 + 3 * Real.sqrt 3) * Real.sqrt 2 + 4 * Real.sqrt 3 + 4)
theorem intThresholdRadiusCoeff_def : intThresholdRadiusCoeff =
    ((3 + 3 * Real.sqrt 3) * Real.sqrt 2 + 4 * Real.sqrt 3 + 2) /
      ((3 + 3 * Real.sqrt 3) * Real.sqrt 2 + 4 * Real.sqrt 3 + 4) := by rfl

/-- Canonical height `h₀ = 1 / (3 + √6)` at which `W₂(0) = -h₀`. -/
noncomputable def canonicalHeight : ℝ := 1 / (3 + Real.sqrt 6)
theorem canonicalHeight_def : canonicalHeight = 1 / (3 + Real.sqrt 6) := by rfl

/-- Parameter `d(h) = 2 + 3 (2 + √6) h` in the trial profile family `W_h`. -/
noncomputable def trialHeightParam (h : ℝ) : ℝ := 2 + 3 * (2 + Real.sqrt 6) * h
theorem trialHeightParam_def : trialHeightParam = fun h ↦ 2 + 3 * (2 + Real.sqrt 6) * h := by rfl
@[simp, grind =] theorem trialHeightParam_apply (h : ℝ) :
    trialHeightParam h = 2 + 3 * (2 + Real.sqrt 6) * h := by rfl

/-- Trial profile family `W_h(x) = (2 cosh x - d(h)) / (2 cosh x + 4 + 3 √6)` satisfying
`W_h(0) = -h` and `W_{h₀} = W₂`. -/
noncomputable def trialWh (h x : ℝ) : ℝ :=
  (2 * Real.cosh x - trialHeightParam h) / (2 * Real.cosh x + 4 + 3 * Real.sqrt 6)
theorem trialWh_def : trialWh = fun h x ↦
    (2 * Real.cosh x - trialHeightParam h) / (2 * Real.cosh x + 4 + 3 * Real.sqrt 6) := by rfl
@[simp, grind =] theorem trialWh_apply (h x : ℝ) : trialWh h x =
    (2 * Real.cosh x - trialHeightParam h) / (2 * Real.cosh x + 4 + 3 * Real.sqrt 6) := by rfl
end ExactProfiles

/-! ### 3. Energy Densities, Functionals, Admissible Classes, and Variational Infima -/
section EnergyAndInfima
/-- Static exterior Hamiltonian energy density
`ℋ_W(x) = W'(x)² / (2 C(x)²) + (1 - W(x)²)² / (4 C(x)²)`. -/
noncomputable def extEnergyDensity (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv W x ^ 2 / (2 * extC x ^ 2) + (1 - W x ^ 2) ^ 2 / (4 * extC x ^ 2)
theorem extEnergyDensity_def (W : ℝ → ℝ) : extEnergyDensity W = fun x ↦
    deriv W x ^ 2 / (2 * extC x ^ 2) + (1 - W x ^ 2) ^ 2 / (4 * extC x ^ 2) := by rfl
@[simp, grind =] theorem extEnergyDensity_apply (W : ℝ → ℝ) (x : ℝ) :
    extEnergyDensity W x =
      deriv W x ^ 2 / (2 * extC x ^ 2) + (1 - W x ^ 2) ^ 2 / (4 * extC x ^ 2) := by rfl

/-- Pointwise nonnegativity of `extEnergyDensity W x`. -/
theorem extEnergyDensity_nonneg (W : ℝ → ℝ) (x : ℝ) : 0 ≤ extEnergyDensity W x := by
  rw [extEnergyDensity_apply]
  have hC := extC_pos x
  positivity

/-- Extended (`ℝ≥0∞`) total static exterior energy `E(W) = 2π ∫⁻ x, ℋ_W(x)`. -/
noncomputable def extStaticEnergyENN (W : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ x : ℝ, ENNReal.ofReal (extEnergyDensity W x)
theorem extStaticEnergyENN_def (W : ℝ → ℝ) :
    extStaticEnergyENN W =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ x : ℝ, ENNReal.ofReal (extEnergyDensity W x) := by rfl

/-- Real-valued total static exterior energy `2π ∫ x, ℋ_W(x)` for integrable configurations. -/
noncomputable def extStaticEnergy (W : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ x : ℝ, extEnergyDensity W x
theorem extStaticEnergy_def (W : ℝ → ℝ) :
    extStaticEnergy W = 2 * Real.pi * ∫ x : ℝ, extEnergyDensity W x := by rfl

/-- Exact agreement between `extStaticEnergyENN` and `ENNReal.ofReal (extStaticEnergy W)` whenever
`extEnergyDensity W` is integrable on `ℝ`. -/
theorem extStaticEnergyENN_eq_ofReal {W : ℝ → ℝ} (hInt : Integrable (extEnergyDensity W)) :
    extStaticEnergyENN W = ENNReal.ofReal (extStaticEnergy W) := by
  rw [extStaticEnergyENN_def, extStaticEnergy_def,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi),
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (extEnergyDensity_nonneg W))]

/-- Real recovery `(extStaticEnergyENN W).toReal = extStaticEnergy W` for integrable densities. -/
theorem toReal_extStaticEnergyENN {W : ℝ → ℝ} (hInt : Integrable (extEnergyDensity W)) :
    (extStaticEnergyENN W).toReal = extStaticEnergy W := by
  rw [extStaticEnergyENN_eq_ofReal hInt, extStaticEnergy_def,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (integral_nonneg (extEnergyDensity_nonneg W)))]

/-- Divergence characterization: `extStaticEnergyENN W = ⊤` when `extEnergyDensity W` is
a.e. measurable and not integrable. -/
theorem extStaticEnergyENN_eq_top_of_not_integrable {W : ℝ → ℝ}
    (hm : AEStronglyMeasurable (extEnergyDensity W) volume)
    (hni : ¬ Integrable (extEnergyDensity W)) :
    extStaticEnergyENN W = ⊤ := by
  rw [extStaticEnergyENN_def]
  have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have htop : (∫⁻ x : ℝ, ENNReal.ofReal (extEnergyDensity W x)) = ⊤ := by
    by_contra hlt
    apply hni
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (extEnergyDensity_nonneg W))]
    exact lt_top_iff_ne_top.mpr hlt
  rw [htop, ENNReal.mul_top hpi]

/-- Half-line normalized integrand `C(x)⁻² (W'(x)² + (W(x)² - 1)² / 2)` for `I(W)`. -/
noncomputable def halfLineDensity (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv W x ^ 2 + (W x ^ 2 - 1) ^ 2 / 2) / extC x ^ 2
theorem halfLineDensity_def (W : ℝ → ℝ) : halfLineDensity W = fun x ↦
    (deriv W x ^ 2 + (W x ^ 2 - 1) ^ 2 / 2) / extC x ^ 2 := by rfl
@[simp, grind =] theorem halfLineDensity_apply (W : ℝ → ℝ) (x : ℝ) :
    halfLineDensity W x = (deriv W x ^ 2 + (W x ^ 2 - 1) ^ 2 / 2) / extC x ^ 2 := by rfl

/-- Pointwise relation `halfLineDensity W x = 2 * extEnergyDensity W x`. -/
theorem halfLineDensity_eq_two_mul_extEnergyDensity (W : ℝ → ℝ) (x : ℝ) :
    halfLineDensity W x = 2 * extEnergyDensity W x := by
  rw [halfLineDensity_apply, extEnergyDensity_apply]; ring

/-- Pointwise nonnegativity of `halfLineDensity W x`. -/
theorem halfLineDensity_nonneg (W : ℝ → ℝ) (x : ℝ) : 0 ≤ halfLineDensity W x := by
  rw [halfLineDensity_eq_two_mul_extEnergyDensity]
  exact mul_nonneg zero_le_two (extEnergyDensity_nonneg W x)

/-- Extended (`ℝ≥0∞`) half-line functional `I(W) = ∫⁻ x in (0, ∞), halfLineDensity W x`. -/
noncomputable def halfLineEnergyENN (W : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (halfLineDensity W x)
theorem halfLineEnergyENN_def (W : ℝ → ℝ) :
    halfLineEnergyENN W = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (halfLineDensity W x) := by rfl

/-- Real-valued half-line functional `∫ x in (0, ∞), halfLineDensity W x`. -/
noncomputable def halfLineEnergy (W : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), halfLineDensity W x
theorem halfLineEnergy_def (W : ℝ → ℝ) :
    halfLineEnergy W = ∫ x in Ioi (0 : ℝ), halfLineDensity W x := by rfl

/-- Bridge `halfLineEnergyENN W = ENNReal.ofReal (halfLineEnergy W)` for integrable `W` on
`(0, ∞)`. -/
theorem halfLineEnergyENN_eq_ofReal {W : ℝ → ℝ}
    (hInt : IntegrableOn (halfLineDensity W) (Ioi 0)) :
    halfLineEnergyENN W = ENNReal.ofReal (halfLineEnergy W) := by
  rw [halfLineEnergyENN_def, halfLineEnergy_def,
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (halfLineDensity_nonneg W))]

/-- Truncated half-line functional `I_a(W) = ∫ x in (0, a), halfLineDensity W x`. -/
noncomputable def partialHalfLineEnergy (a : ℝ) (W : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 a, halfLineDensity W x
theorem partialHalfLineEnergy_def (a : ℝ) (W : ℝ → ℝ) :
    partialHalfLineEnergy a W = ∫ x in Ioo 0 a, halfLineDensity W x := by rfl

/-- Interior static Hamiltonian energy density
`ℋ^{(int)}_W(x) = W'(x)² / (2 S(x)²) + (1 - W(x)²)² / (4 S(x)²)`. -/
noncomputable def intEnergyDensity (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv W x ^ 2 / (2 * intS x ^ 2) + (1 - W x ^ 2) ^ 2 / (4 * intS x ^ 2)
theorem intEnergyDensity_def (W : ℝ → ℝ) : intEnergyDensity W = fun x ↦
    deriv W x ^ 2 / (2 * intS x ^ 2) + (1 - W x ^ 2) ^ 2 / (4 * intS x ^ 2) := by rfl
@[simp, grind =] theorem intEnergyDensity_apply (W : ℝ → ℝ) (x : ℝ) :
    intEnergyDensity W x =
      deriv W x ^ 2 / (2 * intS x ^ 2) + (1 - W x ^ 2) ^ 2 / (4 * intS x ^ 2) := by rfl

/-- Pointwise nonnegativity of `intEnergyDensity W x`. -/
theorem intEnergyDensity_nonneg (W : ℝ → ℝ) (x : ℝ) : 0 ≤ intEnergyDensity W x := by
  rw [intEnergyDensity_apply]; positivity

/-- Extended (`ℝ≥0∞`) full interior static energy `2π ∫⁻ x in (-∞, 0), ℋ^{(int)}_W(x)`. -/
noncomputable def intStaticEnergyENN (W : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (intEnergyDensity W x)
theorem intStaticEnergyENN_def (W : ℝ → ℝ) :
    intStaticEnergyENN W =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (intEnergyDensity W x) :=
  by rfl

/-- Extended (`ℝ≥0∞`) regularized interior static energy on `(-∞, x_B)`. -/
noncomputable def intTruncEnergyENN (xB : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ x in Iio xB, ENNReal.ofReal (intEnergyDensity W x)
theorem intTruncEnergyENN_def (xB : ℝ) (W : ℝ → ℝ) :
    intTruncEnergyENN xB W =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ x in Iio xB, ENNReal.ofReal (intEnergyDensity W x) :=
  by rfl

/-- Real-valued regularized interior static energy `2π ∫ x in (-∞, x_B), ℋ^{(int)}_W(x)`. -/
noncomputable def intTruncEnergy (xB : ℝ) (W : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ x in Iio xB, intEnergyDensity W x
theorem intTruncEnergy_def (xB : ℝ) (W : ℝ → ℝ) :
    intTruncEnergy xB W = 2 * Real.pi * ∫ x in Iio xB, intEnergyDensity W x := by rfl

/-- Exact bridge `intTruncEnergyENN xB W = ENNReal.ofReal (intTruncEnergy xB W)` when integrable
on `(-∞, x_B)`. -/
theorem intTruncEnergyENN_eq_ofReal {xB : ℝ} {W : ℝ → ℝ}
    (hInt : IntegrableOn (intEnergyDensity W) (Iio xB)) :
    intTruncEnergyENN xB W = ENNReal.ofReal (intTruncEnergy xB W) := by
  rw [intTruncEnergyENN_def, intTruncEnergy_def,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi),
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (intEnergyDensity_nonneg W))]

/-- Local absolute continuity on every compact subinterval `[a, b] ⊆ ℝ`. -/
def IsLocAC (W : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval W a b
theorem isLocAC_def (W : ℝ → ℝ) :
    IsLocAC W = (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval W a b) := by rfl
@[simp, grind =] theorem isLocAC_iff {W : ℝ → ℝ} :
    IsLocAC W ↔ ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval W a b := by rfl

/-- Local absolute continuity on every compact subinterval `[0, b] ⊆ [0, ∞)`. -/
def IsLocACOnIci (W : ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval W 0 b
theorem isLocACOnIci_def (W : ℝ → ℝ) :
    IsLocACOnIci W = (∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval W 0 b) := by rfl
@[simp, grind =] theorem isLocACOnIci_iff {W : ℝ → ℝ} :
    IsLocACOnIci W ↔ ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval W 0 b := by rfl

/-- Any `C¹` function on `ℝ` is locally absolutely continuous. -/
theorem ContDiff.isLocAC {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W) : IsLocAC W :=
  fun _ _ _ ↦ hW.contDiffOn.absolutelyContinuousOnInterval

/-- Any locally absolutely continuous function on `ℝ` is continuous everywhere. -/
theorem IsLocAC.continuous {W : ℝ → ℝ} (hW : IsLocAC W) : Continuous W := by
  rw [continuous_iff_continuousAt]; intro x
  have hac := hW (x - 1) (x + 1) (by linarith)
  have hc := hac.continuousOn
  rw [uIcc_of_le (by linarith : x - 1 ≤ x + 1)] at hc
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Any locally absolutely continuous function on `[0, ∞)` is continuous on `[0, ∞)`. -/
theorem IsLocACOnIci.continuousOn {W : ℝ → ℝ} (hW : IsLocACOnIci W) :
    ContinuousOn W (Ici 0) := by
  intro x (hx : 0 ≤ x)
  have hac := hW (x + 1) (by linarith)
  have hc := hac.continuousOn
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1)] at hc
  have hmem : Icc 0 (x + 1) ∈ nhdsWithin x (Ici 0) :=
    Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))))
      (fun y hy ↦ ⟨hy.1, hy.2.le⟩)
  exact (hc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Admissible class `{W | IsLocAC W ∧ W(-∞) = -1 ∧ W(∞) = 1}` for `η`. -/
def IsAdmEta (W : ℝ → ℝ) : Prop :=
  IsLocAC W ∧ Tendsto W atBot (𝓝 (-1)) ∧ Tendsto W atTop (𝓝 1)
@[simp, grind =] theorem isAdmEta_iff {W : ℝ → ℝ} :
    IsAdmEta W ↔ IsLocAC W ∧ Tendsto W atBot (𝓝 (-1)) ∧ Tendsto W atTop (𝓝 1) := by rfl

/-- Extended (`ℝ≥0∞`) unconstrained domain-wall infimum `η`. -/
noncomputable def etaInfENN : ℝ≥0∞ := sInf (extStaticEnergyENN '' {W | IsAdmEta W})
theorem etaInfENN_def : etaInfENN = sInf (extStaticEnergyENN '' {W | IsAdmEta W}) := by rfl

/-- Real-valued unconstrained domain-wall infimum `η`. -/
noncomputable def etaInf : ℝ := etaInfENN.toReal
theorem etaInf_def : etaInf = etaInfENN.toReal := by rfl

/-- Admissible pinned domain-wall class `{W | IsLocAC W ∧ W(-∞) = -1 ∧ W(∞) = 1 ∧ W(0) = 0}`
for `η₀`. -/
def IsAdmEta0 (W : ℝ → ℝ) : Prop :=
  IsLocAC W ∧ Tendsto W atBot (𝓝 (-1)) ∧ Tendsto W atTop (𝓝 1) ∧ W 0 = 0
@[simp, grind =] theorem isAdmEta0_iff {W : ℝ → ℝ} :
    IsAdmEta0 W ↔ IsLocAC W ∧ Tendsto W atBot (𝓝 (-1)) ∧ Tendsto W atTop (𝓝 1) ∧ W 0 = 0 :=
  by rfl

/-- Extended (`ℝ≥0∞`) pinned domain-wall infimum `η₀`. -/
noncomputable def eta0InfENN : ℝ≥0∞ := sInf (extStaticEnergyENN '' {W | IsAdmEta0 W})
theorem eta0InfENN_def : eta0InfENN = sInf (extStaticEnergyENN '' {W | IsAdmEta0 W}) := by rfl

/-- Real-valued pinned domain-wall infimum `η₀`. -/
noncomputable def eta0Inf : ℝ := eta0InfENN.toReal
theorem eta0Inf_def : eta0Inf = eta0InfENN.toReal := by rfl

/-- Admissible half-line class `{W | IsLocACOnIci W ∧ W(0) = 0 ∧ W(∞) = 1}` for `I₀`. -/
def IsAdmHalfLine (W : ℝ → ℝ) : Prop :=
  IsLocACOnIci W ∧ W 0 = 0 ∧ Tendsto W atTop (𝓝 1)
@[simp, grind =] theorem isAdmHalfLine_iff {W : ℝ → ℝ} :
    IsAdmHalfLine W ↔ IsLocACOnIci W ∧ W 0 = 0 ∧ Tendsto W atTop (𝓝 1) := by rfl

/-- Extended (`ℝ≥0∞`) half-line infimum `I₀`. -/
noncomputable def halfLineInfENN : ℝ≥0∞ := sInf (halfLineEnergyENN '' {W | IsAdmHalfLine W})
theorem halfLineInfENN_def :
    halfLineInfENN = sInf (halfLineEnergyENN '' {W | IsAdmHalfLine W}) := by rfl

/-- Real-valued half-line infimum `I₀`. -/
noncomputable def halfLineInf : ℝ := halfLineInfENN.toReal
theorem halfLineInf_def : halfLineInf = halfLineInfENN.toReal := by rfl

/-- Admissible same-vacuum class `{W | IsLocAC W ∧ W(-∞) = 1 ∧ W(∞) = 1 ∧ W(0) ≤ 0}` for `σ₀`. -/
def IsAdmSigma0 (W : ℝ → ℝ) : Prop :=
  IsLocAC W ∧ Tendsto W atBot (𝓝 1) ∧ Tendsto W atTop (𝓝 1) ∧ W 0 ≤ 0
@[simp, grind =] theorem isAdmSigma0_iff {W : ℝ → ℝ} :
    IsAdmSigma0 W ↔ IsLocAC W ∧ Tendsto W atBot (𝓝 1) ∧ Tendsto W atTop (𝓝 1) ∧ W 0 ≤ 0 :=
  by rfl

/-- Extended (`ℝ≥0∞`) same-vacuum infimum `σ₀`. -/
noncomputable def sigma0InfENN : ℝ≥0∞ := sInf (extStaticEnergyENN '' {W | IsAdmSigma0 W})
theorem sigma0InfENN_def : sigma0InfENN = sInf (extStaticEnergyENN '' {W | IsAdmSigma0 W}) :=
  by rfl

/-- Real-valued same-vacuum infimum `σ₀`. -/
noncomputable def sigma0Inf : ℝ := sigma0InfENN.toReal
theorem sigma0Inf_def : sigma0Inf = sigma0InfENN.toReal := by rfl
end EnergyAndInfima

end Papers.arxiv_2012_12452
