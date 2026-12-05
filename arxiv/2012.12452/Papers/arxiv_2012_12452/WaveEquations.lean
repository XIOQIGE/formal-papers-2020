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

public import Papers.arxiv_2012_12452.ActionAndWaveDefs

/-!
# First-Variation Equivalence and Static Reduction of Yang–Mills Wave Equations

Variational characterization of exterior and interior Yang–Mills wave solutions on rectangles and
static reduction to `IsExtStaticSol` and `IsIntStaticSol` under standard Lean axioms.

## Main declarations
`deriv_extReducedAction_zero`, `isExtWaveSol_iff_firstVariation_eq_zero`,
`deriv_intReducedAction_zero`, `isIntWaveSol_iff_firstVariation_eq_zero`,
`isExtWaveSol_static_iff`, `isIntWaveSol_static_iff`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): Section 2 lines 248–263
(`\label{x2.21}`) and Section 3 lines 303–315.
Source discrepancies: None.
-/
public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped BigOperators Matrix Topology

section WaveEquations

/-- First variation of the exterior reduced action on a rectangle `[τ₁, τ₂] × [x₁, x₂]` for
`C²` perturbations vanishing on the boundary. -/
theorem deriv_extReducedAction_zero
    {u η : ℝ → ℝ → ℝ} {τ₁ τ₂ x₁ x₂ : ℝ} (hτ : τ₁ < τ₂) (hx : x₁ < x₂)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hη : ContDiff ℝ 2 (Function.uncurry η))
    (hη_bdry_τ : ∀ x ∈ Set.Icc x₁ x₂, η τ₁ x = 0 ∧ η τ₂ x = 0)
    (hη_bdry_x : ∀ τ ∈ Set.Icc τ₁ τ₂, η τ x₁ = 0 ∧ η τ x₂ = 0) :
    deriv (fun ε : ℝ ↦ ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂,
        extReducedLag (fun t z ↦ u t z + ε * η t z) τ x) 0 =
      ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂,
        (extC x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ -
          deriv (fun z ↦ (extC z ^ 2)⁻¹ * deriv (u τ) z) x -
          (extC x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2)) * η τ x := by
  have h := reducedLag_variation_rect (w := extC) (x₁ := x₁) (x₂ := x₂) (τ₁ := τ₁) (τ₂ := τ₂)
    contDiff_extC isOpen_univ (Set.subset_univ _) hx hτ
    (fun x _ ↦ (extC_pos x).ne') hu.contDiffOn hη hη_bdry_τ hη_bdry_x
  simpa [extReducedLag_def] using h.deriv

/-- Variational equivalence: a `C²` function `u` is an exterior Yang–Mills wave solution iff
the first variation of the exterior reduced action vanishes for all compactly supported `C²`
perturbations on every rectangle. -/
theorem isExtWaveSol_iff_firstVariation_eq_zero {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    IsExtWaveSol u ↔
      ∀ (τ₁ τ₂ x₁ x₂ : ℝ), τ₁ < τ₂ → x₁ < x₂ →
        ∀ η : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry η) →
          (∀ τ x, (τ, x) ∉ Set.Ioo τ₁ τ₂ ×ˢ Set.Ioo x₁ x₂ → η τ x = 0) →
          deriv (fun ε : ℝ ↦ ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂,
              extReducedLag (fun t z ↦ u t z + ε * η t z) τ x) 0 = 0 := by
  have hbd : ∀ (τ₁ τ₂ x₁ x₂ : ℝ) (η : ℝ → ℝ → ℝ),
      (∀ τ x, (τ, x) ∉ Set.Ioo τ₁ τ₂ ×ˢ Set.Ioo x₁ x₂ → η τ x = 0) →
      (∀ x ∈ Set.Icc x₁ x₂, η τ₁ x = 0 ∧ η τ₂ x = 0) ∧
        (∀ τ ∈ Set.Icc τ₁ τ₂, η τ x₁ = 0 ∧ η τ x₂ = 0) := by
    intro τ₁ τ₂ x₁ x₂ η hsupp
    refine ⟨fun x _ ↦ ⟨hsupp τ₁ x fun h ↦ lt_irrefl _ h.1.1,
        hsupp τ₂ x fun h ↦ lt_irrefl _ h.1.2⟩,
      fun τ _ ↦ ⟨hsupp τ x₁ fun h ↦ lt_irrefl _ h.2.1,
        hsupp τ x₂ fun h ↦ lt_irrefl _ h.2.2⟩⟩
  rw [isExtWaveSol_iff]
  constructor
  · rintro ⟨_, heq⟩ τ₁ τ₂ x₁ x₂ hτ hx η hη hsupp
    have hbd' := hbd τ₁ τ₂ x₁ x₂ η hsupp
    rw [deriv_extReducedAction_zero hτ hx hu hη hbd'.1 hbd'.2]
    have h0 : ∀ τ x : ℝ, (extC x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ -
        deriv (fun z ↦ (extC z ^ 2)⁻¹ * deriv (u τ) z) x -
        (extC x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2)) * η τ x = 0 := fun τ x ↦ by
      have hC0 : extC x ^ 2 ≠ 0 := pow_ne_zero 2 (extC_pos x).ne'
      have hτx := heq τ x
      have hlin : extC x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ -
          deriv (fun z ↦ (extC z ^ 2)⁻¹ * deriv (u τ) z) x -
          (extC x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2) = 0 := by
        have hmul := congrArg (extC x ^ 2 * ·) hτx
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hC0, one_mul] at hmul
        have hmul' : extC x ^ 2 * ((extC x ^ 4)⁻¹ * u τ x * (1 - u τ x ^ 2)) =
            (extC x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2) := by
          field_simp [hC0]
        linarith [hmul, hmul']
      rw [hlin, zero_mul]
    simp_rw [h0, intervalIntegral.integral_zero]
  · intro hvar
    refine ⟨hu, fun τ₀ x₀ ↦ ?_⟩
    have hEL := reducedEL_eq_zero_of_firstVariation_eq_zero (w := extC) contDiff_extC
      (S := Set.univ) isOpen_univ (fun x _ ↦ (extC_pos x).ne') hu.contDiffOn
      (fun τ₁ τ₂ x₁ x₂ hτ hx _ η hη hsupp ↦ by
        have hbd' := hbd τ₁ τ₂ x₁ x₂ η hsupp
        rw [← deriv_extReducedAction_zero hτ hx hu hη hbd'.1 hbd'.2]
        exact hvar τ₁ τ₂ x₁ x₂ hτ hx η hη hsupp) (τ₀ := τ₀) (x₀ := x₀) (Set.mem_univ x₀)
    have hC0 : extC x₀ ^ 2 ≠ 0 := pow_ne_zero 2 (extC_pos x₀).ne'
    have hdiv := congrArg ((extC x₀ ^ 2)⁻¹ * ·) hEL
    rw [mul_zero, mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hC0, one_mul] at hdiv
    have hdiv' : (extC x₀ ^ 2)⁻¹ * ((extC x₀ ^ 2)⁻¹ * u τ₀ x₀ * (1 - u τ₀ x₀ ^ 2)) =
        (extC x₀ ^ 4)⁻¹ * u τ₀ x₀ * (1 - u τ₀ x₀ ^ 2) := by
      field_simp [hC0]
    linarith [hdiv, hdiv']

/-- First variation of the interior reduced action on a rectangle `[τ₁, τ₂] × [x₁, x₂]` with
`x₂ < 0` for `C²` perturbations vanishing on the boundary. -/
theorem deriv_intReducedAction_zero
    {u η : ℝ → ℝ → ℝ} {τ₁ τ₂ x₁ x₂ : ℝ} (hτ : τ₁ < τ₂) (hx : x₁ < x₂) (hx2 : x₂ < 0)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Iio 0))
    (hη : ContDiff ℝ 2 (Function.uncurry η))
    (hη_bdry_τ : ∀ x ∈ Set.Icc x₁ x₂, η τ₁ x = 0 ∧ η τ₂ x = 0)
    (hη_bdry_x : ∀ τ ∈ Set.Icc τ₁ τ₂, η τ x₁ = 0 ∧ η τ x₂ = 0) :
    deriv (fun ε : ℝ ↦ ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂,
        intReducedLag (fun t z ↦ u t z + ε * η t z) τ x) 0 =
      ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂,
        (intS x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ -
          deriv (fun z ↦ (intS z ^ 2)⁻¹ * deriv (u τ) z) x -
          (intS x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2)) * η τ x := by
  have h := reducedLag_variation_rect (w := intS) (x₁ := x₁) (x₂ := x₂) (τ₁ := τ₁) (τ₂ := τ₂)
    contDiff_intS isOpen_Iio (fun x hxI ↦ lt_of_le_of_lt hxI.2 hx2) hx hτ
    (fun x hxI ↦ intS_ne_zero hxI.ne) hu hη hη_bdry_τ hη_bdry_x
  simpa [intReducedLag_def] using h.deriv

/-- Variational equivalence: `u` is an interior Yang–Mills wave solution iff the first variation
of the interior reduced action vanishes for all compactly supported `C²` perturbations on every
interior rectangle `[τ₁, τ₂] × [x₁, x₂]` (`x₂ < 0`). -/
theorem isIntWaveSol_iff_firstVariation_eq_zero {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Iio 0)) :
    IsIntWaveSol u ↔
      ∀ (τ₁ τ₂ x₁ x₂ : ℝ), τ₁ < τ₂ → x₁ < x₂ → x₂ < 0 →
        ∀ η : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry η) →
          (∀ τ x, (τ, x) ∉ Set.Ioo τ₁ τ₂ ×ˢ Set.Ioo x₁ x₂ → η τ x = 0) →
          deriv (fun ε : ℝ ↦ ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂,
              intReducedLag (fun t z ↦ u t z + ε * η t z) τ x) 0 = 0 := by
  have hbd : ∀ (τ₁ τ₂ x₁ x₂ : ℝ) (η : ℝ → ℝ → ℝ),
      (∀ τ x, (τ, x) ∉ Set.Ioo τ₁ τ₂ ×ˢ Set.Ioo x₁ x₂ → η τ x = 0) →
      (∀ x ∈ Set.Icc x₁ x₂, η τ₁ x = 0 ∧ η τ₂ x = 0) ∧
        (∀ τ ∈ Set.Icc τ₁ τ₂, η τ x₁ = 0 ∧ η τ x₂ = 0) := by
    intro τ₁ τ₂ x₁ x₂ η hsupp
    refine ⟨fun x _ ↦ ⟨hsupp τ₁ x fun h ↦ lt_irrefl _ h.1.1,
        hsupp τ₂ x fun h ↦ lt_irrefl _ h.1.2⟩,
      fun τ _ ↦ ⟨hsupp τ x₁ fun h ↦ lt_irrefl _ h.2.1,
        hsupp τ x₂ fun h ↦ lt_irrefl _ h.2.2⟩⟩
  rw [isIntWaveSol_iff]
  constructor
  · rintro ⟨_, heq⟩ τ₁ τ₂ x₁ x₂ hτ hx hx2 η hη hsupp
    have hbd' := hbd τ₁ τ₂ x₁ x₂ η hsupp
    rw [deriv_intReducedAction_zero hτ hx hx2 hu hη hbd'.1 hbd'.2]
    have h0 : ∀ (τ : ℝ) (x : ℝ), x ∈ Set.uIcc x₁ x₂ →
        (intS x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ -
          deriv (fun z ↦ (intS z ^ 2)⁻¹ * deriv (u τ) z) x -
          (intS x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2)) * η τ x = 0 := fun τ x hxI ↦ by
      rw [Set.uIcc_of_le hx.le] at hxI
      have hx0 : x < 0 := lt_of_le_of_lt hxI.2 hx2
      have hS0 : intS x ^ 2 ≠ 0 := pow_ne_zero 2 (intS_ne_zero hx0.ne)
      have hτx := heq τ x hx0
      have hlin : intS x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ -
          deriv (fun z ↦ (intS z ^ 2)⁻¹ * deriv (u τ) z) x -
          (intS x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2) = 0 := by
        have hmul := congrArg (intS x ^ 2 * ·) hτx
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hS0, one_mul] at hmul
        have hmul' : intS x ^ 2 * ((intS x ^ 4)⁻¹ * (1 - u τ x ^ 2) * u τ x) =
            (intS x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2) := by
          field_simp [hS0]
        linarith [hmul, hmul']
      rw [hlin, zero_mul]
    rw [intervalIntegral.integral_congr fun τ _ ↦ by
      rw [intervalIntegral.integral_congr (h0 τ), intervalIntegral.integral_zero],
      intervalIntegral.integral_zero]
  · intro hvar
    refine ⟨hu, fun τ₀ x₀ hx₀ ↦ ?_⟩
    have hEL := reducedEL_eq_zero_of_firstVariation_eq_zero (w := intS) contDiff_intS
      (S := Set.Iio 0) isOpen_Iio (fun x hx ↦ intS_ne_zero hx.ne) hu
      (fun τ₁ τ₂ x₁ x₂ hτ hx hsub η hη hsupp ↦ by
        have hbd' := hbd τ₁ τ₂ x₁ x₂ η hsupp
        have hx2 : x₂ < 0 := hsub ⟨hx.le, le_rfl⟩
        rw [← deriv_intReducedAction_zero hτ hx hx2 hu hη hbd'.1 hbd'.2]
        exact hvar τ₁ τ₂ x₁ x₂ hτ hx hx2 η hη hsupp) (τ₀ := τ₀) (x₀ := x₀) hx₀
    have hS0 : intS x₀ ^ 2 ≠ 0 := pow_ne_zero 2 (intS_ne_zero hx₀.ne)
    have hdiv := congrArg ((intS x₀ ^ 2)⁻¹ * ·) hEL
    rw [mul_zero, mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hS0, one_mul] at hdiv
    have hdiv' : (intS x₀ ^ 2)⁻¹ * ((intS x₀ ^ 2)⁻¹ * u τ₀ x₀ * (1 - u τ₀ x₀ ^ 2)) =
        (intS x₀ ^ 4)⁻¹ * (1 - u τ₀ x₀ ^ 2) * u τ₀ x₀ := by
      field_simp [hS0]
    linarith [hdiv, hdiv']

/-- Static reduction of the exterior Yang–Mills wave equation to `IsExtStaticSol`. -/
theorem isExtWaveSol_static_iff (W : ℝ → ℝ) :
    IsExtWaveSol (fun _ x ↦ W x) ↔ IsExtStaticSol W := by
  rw [isExtWaveSol_iff, isExtStaticSol_iff_isExtStaticDivSol, isExtStaticDivSol_iff]
  constructor
  · rintro ⟨hW, heq⟩
    have hW1 : ContDiff ℝ 2 W := by
      change ContDiff ℝ 2 (Function.uncurry (fun (_ : ℝ) (x : ℝ) ↦ W x) ∘ fun x ↦ ((0 : ℝ), x))
      exact hW.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨hW1, fun x ↦ ?_⟩
    have h0 := heq 0 x
    simp only [deriv_const', deriv_const] at h0
    have hC0 : extC x ^ 2 ≠ 0 := pow_ne_zero 2 (extC_pos x).ne'
    have hmul := congrArg (extC x ^ 2 * ·) h0
    rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hC0, one_mul] at hmul
    have hmul' : extC x ^ 2 * ((extC x ^ 4)⁻¹ * W x * (1 - W x ^ 2)) =
        (1 - W x ^ 2) * W x / extC x ^ 2 := by
      field_simp [hC0]
    rw [show (fun z ↦ deriv W z / extC z ^ 2) = fun z ↦ (extC z ^ 2)⁻¹ * deriv W z by
      ext z; ring]
    linarith [hmul, hmul']
  · rintro ⟨hW, heq⟩
    have hW2 : ContDiff ℝ 2 (Function.uncurry fun (_ : ℝ) (x : ℝ) ↦ W x) := by
      change ContDiff ℝ 2 (W ∘ Prod.snd)
      exact hW.comp contDiff_snd
    refine ⟨hW2, fun τ x ↦ ?_⟩
    have h0 := heq x
    have hC0 : extC x ^ 2 ≠ 0 := pow_ne_zero 2 (extC_pos x).ne'
    have hd0 : deriv (fun _ : ℝ ↦ W x) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [hd0, deriv_const]
    rw [show (fun z ↦ (extC z ^ 2)⁻¹ * deriv W z) = fun z ↦ deriv W z / extC z ^ 2 by
      ext z; ring]
    calc (0 : ℝ) = (extC x ^ 2)⁻¹ *
          (deriv (fun z ↦ deriv W z / extC z ^ 2) x + (1 - W x ^ 2) * W x / extC x ^ 2) := by
          rw [h0, mul_zero]
      _ = (extC x ^ 2)⁻¹ * deriv (fun z ↦ deriv W z / extC z ^ 2) x +
          (extC x ^ 4)⁻¹ * W x * (1 - W x ^ 2) := by
          field_simp [(extC_pos x).ne']

/-- Static reduction of the interior Yang–Mills wave equation to `IsIntStaticSol`. -/
theorem isIntWaveSol_static_iff (W : ℝ → ℝ) :
    IsIntWaveSol (fun _ x ↦ W x) ↔ IsIntStaticSol W := by
  rw [isIntWaveSol_iff, isIntStaticSol_iff_isIntStaticDivSol, isIntStaticDivSol_iff]
  constructor
  · rintro ⟨hW, heq⟩
    have hW1 : ContDiffOn ℝ 2 W (Set.Iio 0) := by
      refine hW.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn ?_
      intro x hx; exact ⟨Set.mem_univ (0 : ℝ), hx⟩
    refine ⟨hW1, fun x hx ↦ ?_⟩
    have h0 := heq 0 x hx
    simp only [deriv_const', deriv_const] at h0
    have hS0 : intS x ^ 2 ≠ 0 := pow_ne_zero 2 (intS_ne_zero hx.ne)
    have hmul := congrArg (intS x ^ 2 * ·) h0
    rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hS0, one_mul] at hmul
    have hmul' : intS x ^ 2 * ((intS x ^ 4)⁻¹ * (1 - W x ^ 2) * W x) =
        (1 - W x ^ 2) * W x / intS x ^ 2 := by
      field_simp [hS0]
    rw [show (fun z ↦ deriv W z / intS z ^ 2) = fun z ↦ (intS z ^ 2)⁻¹ * deriv W z by
      ext z; ring]
    linarith [hmul, hmul']
  · rintro ⟨hW, heq⟩
    have hW2 : ContDiffOn ℝ 2 (Function.uncurry fun (_ : ℝ) (x : ℝ) ↦ W x)
        (Set.univ ×ˢ Set.Iio 0) := by
      refine hW.comp contDiff_snd.contDiffOn ?_
      intro p hp; exact hp.2
    refine ⟨hW2, fun τ x hx ↦ ?_⟩
    have h0 := heq x hx
    have hS0 : intS x ^ 2 ≠ 0 := pow_ne_zero 2 (intS_ne_zero hx.ne)
    have hd0 : deriv (fun _ : ℝ ↦ W x) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [hd0, deriv_const]
    rw [show (fun z ↦ (intS z ^ 2)⁻¹ * deriv W z) = fun z ↦ deriv W z / intS z ^ 2 by
      ext z; ring]
    calc (0 : ℝ) = (intS x ^ 2)⁻¹ *
          (deriv (fun z ↦ deriv W z / intS z ^ 2) x + (1 - W x ^ 2) * W x / intS x ^ 2) := by
          rw [h0, mul_zero]
      _ = (intS x ^ 2)⁻¹ * deriv (fun z ↦ deriv W z / intS z ^ 2) x +
          (intS x ^ 4)⁻¹ * (1 - W x ^ 2) * W x := by
          field_simp [intS_ne_zero hx.ne]

end WaveEquations

end Papers.arxiv_2012_12452
