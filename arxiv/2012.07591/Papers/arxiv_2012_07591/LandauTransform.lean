module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Nepal, Robert Meyer, Nils Hendrik
   Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, Ulrich Giese, "A moving boundary
   approach of capturing diffusants penetration into rubber: FEM approximation and comparison
   with laboratory measurements", arXiv:2012.07591, https://arxiv.org/abs/2012.07591. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07591.MovingBoundaryModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Landau Fixed-Domain Transformation

Formalization of the fixed-domain coordinate transformation (Section 3.2):

1. **Fixed cylindrical domains**: `fixedDomain Tstar = {(τ, y) | τ ∈ (0, T*) ∧ y ∈ (0, 1)}` and
   `closedFixedDomain Tstar = {(τ, y) | τ ∈ [0, T*] ∧ y ∈ [0, 1]}`.
2. **Coordinate maps**: `landauPullback u h τ y = u τ (y * h τ)` (mapping moving-domain fields
   on `Q_h(T*)` to fixed-domain fields on `Q(T*)`) and `landauPushforward w h τ z = w τ (z / h τ)`.
3. **Fixed-domain PDE system**: `IsFixedDomainRegular` and `SolvesLandauModel`, capturing the
   advection-diffusion PDE with moving-mesh convection `-y (h'(τ)/h(τ)) ∂_y u - h(τ)⁻² ∂_y² u = 0`,
   left Robin condition, right Stefan condition, interface speed ODE, and initial data.
4. **Equivalence theorem**: `solvesLandauModel_iff_solvesDimensionlessModel` proving the exact
   equivalence between solutions on `Q_h(T*)` and solutions on `Q(T*)`, together with the unit
   initial profile specialization `solvesLandauModel_constOne_iff`.

## Main declarations
- `Papers.arxiv_2012_07591.fixedDomain`
- `Papers.arxiv_2012_07591.closedFixedDomain`
- `Papers.arxiv_2012_07591.landauPullback`
- `Papers.arxiv_2012_07591.landauPushforward`
- `Papers.arxiv_2012_07591.IsFixedDomainRegular`
- `Papers.arxiv_2012_07591.SolvesLandauModel`
- `Papers.arxiv_2012_07591.solvesLandauModel_iff_solvesDimensionlessModel`
- `Papers.arxiv_2012_07591.solvesLandauModel_constOne_iff`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2012_07591

open Set

/-! ### Fixed Cylindrical Space-Time Domains and Coordinate Maps -/

/-- Open cylindrical domain `Q(T*) = {(τ, y) | τ ∈ (0, T*) ∧ y ∈ (0, 1)}`. -/
def fixedDomain (Tstar : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo 0 Tstar ∧ p.2 ∈ Set.Ioo 0 1}

/-- Definitional expansion of `fixedDomain`. -/
theorem fixedDomain_def (Tstar : ℝ) :
    fixedDomain Tstar = {p | p.1 ∈ Set.Ioo 0 Tstar ∧ p.2 ∈ Set.Ioo 0 1} :=
  rfl

@[simp, grind =]
theorem mem_fixedDomain_iff {Tstar : ℝ} {p : ℝ × ℝ} :
    p ∈ fixedDomain Tstar ↔ (0 < p.1 ∧ p.1 < Tstar) ∧ (0 < p.2 ∧ p.2 < 1) :=
  Iff.rfl

/-- Closed cylindrical domain `{ (τ, y) | τ ∈ [0, T*] ∧ y ∈ [0, 1] }`. -/
def closedFixedDomain (Tstar : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 Tstar ∧ p.2 ∈ Set.Icc 0 1}

/-- Definitional expansion of `closedFixedDomain`. -/
theorem closedFixedDomain_def (Tstar : ℝ) :
    closedFixedDomain Tstar = {p | p.1 ∈ Set.Icc 0 Tstar ∧ p.2 ∈ Set.Icc 0 1} :=
  rfl

@[simp, grind =]
theorem mem_closedFixedDomain_iff {Tstar : ℝ} {p : ℝ × ℝ} :
    p ∈ closedFixedDomain Tstar ↔ (0 ≤ p.1 ∧ p.1 ≤ Tstar) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) :=
  Iff.rfl

/-- Landau pullback `y = z / h(τ)` mapping moving-domain fields `u(τ, z)` on `Q_h(T*)` to
fixed-domain fields `w(τ, y) = u(τ, y * h(τ))` on `Q(T*)`. -/
def landauPullback (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ y : ℝ) : ℝ :=
  u τ (y * h τ)

/-- Definitional expansion of `landauPullback`. -/
theorem landauPullback_def (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ y : ℝ) :
    landauPullback u h τ y = u τ (y * h τ) :=
  rfl

@[simp, grind =]
theorem landauPullback_apply (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ y : ℝ) :
    landauPullback u h τ y = u τ (y * h τ) :=
  rfl

/-- Inverse Landau pushforward mapping fixed-domain fields `w(τ, y)` on `Q(T*)` to
moving-domain fields `u(τ, z) = w(τ, z / h(τ))` on `Q_h(T*)`. -/
def landauPushforward (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ z : ℝ) : ℝ :=
  w τ (z / h τ)

/-- Definitional expansion of `landauPushforward`. -/
theorem landauPushforward_def (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ z : ℝ) :
    landauPushforward w h τ z = w τ (z / h τ) :=
  rfl

@[simp, grind =]
theorem landauPushforward_apply (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ z : ℝ) :
    landauPushforward w h τ z = w τ (z / h τ) :=
  rfl

/-- Inverting `landauPushforward` via `landauPullback` when `h(τ) ≠ 0`. -/
theorem landauPullback_landauPushforward {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {τ : ℝ}
    (hh : h τ ≠ 0) (y : ℝ) :
    landauPullback (landauPushforward w h) h τ y = w τ y := by
  simp [mul_div_cancel_right₀ y hh]

/-- Inverting `landauPullback` via `landauPushforward` when `h(τ) ≠ 0`. -/
theorem landauPushforward_landauPullback {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {τ : ℝ}
    (hh : h τ ≠ 0) (z : ℝ) :
    landauPushforward (landauPullback u h) h τ z = u τ z := by
  simp [div_mul_cancel₀ z hh]

/-! ### Fixed-Domain Regularity and Landau PDE System -/

/-- Classical `C^{1,2}` space-time regularity of fixed-domain field `w`
on `[0, T*] × [0, 1]`. -/
def IsFixedDomainRegular (Tstar : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry w) (closedFixedDomain Tstar) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, DifferentiableOn ℝ (w τ) (Set.Icc 0 1)) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, ∀ y ∈ Set.Ioo 0 1,
    DifferentiableAt ℝ (Function.uncurry w) (τ, y) ∧
    DifferentiableAt ℝ (derivWithin (w τ) (Set.Icc 0 1)) y)

/-- Definitional expansion of `IsFixedDomainRegular`. -/
theorem isFixedDomainRegular_def (Tstar : ℝ) (w : ℝ → ℝ → ℝ) :
    IsFixedDomainRegular Tstar w =
      (ContinuousOn (Function.uncurry w) (closedFixedDomain Tstar) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, DifferentiableOn ℝ (w τ) (Set.Icc 0 1)) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, ∀ y ∈ Set.Ioo 0 1,
        DifferentiableAt ℝ (Function.uncurry w) (τ, y) ∧
        DifferentiableAt ℝ (derivWithin (w τ) (Set.Icc 0 1)) y)) :=
  rfl

/-- Classical solution predicate for the Landau fixed-domain problem on `Q(T*) = (0, T*) × (0, 1)`:
- front positivity and regularity on `[0, T*]`: `0 < h 0`, `∀ τ ∈ [0, T*], 0 < h τ`,
  `ContinuousOn h [0, T*]`, `DifferentiableOn ℝ h (0, T*)`,
- field regularity `IsFixedDomainRegular Tstar w`,
- transformed PDE `∂_τ w - y (h'(τ)/h(τ)) ∂_y w - h(τ)⁻² ∂_y² w = 0` in `Q(T*)`,
- left Robin inflow condition `-(1 / h(τ)) ∂_y w(τ, 0) = Bi (bDim(τ) - H w(τ, 0))`,
- right Stefan condition `-(1 / h(τ)) ∂_y w(τ, 1) = h'(τ) w(τ, 1)`,
- kinetic moving-front ODE `h'(τ) = A₀ (w(τ, 1) - σDim(h(τ)))`,
- initial conditions `w(0, y) = w₀(y)` on `[0, 1]` and `h(0) = h₀`. -/
def SolvesLandauModel (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim w₀ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  0 < h 0 ∧
  (∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
  ContinuousOn h (Set.Icc 0 Tstar) ∧
  DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
  IsFixedDomainRegular Tstar w ∧
  (∀ τ y : ℝ, (τ, y) ∈ fixedDomain Tstar →
    deriv (fun τ' ↦ w τ' y) τ -
      y * (deriv h τ / h τ) * derivWithin (w τ) (Set.Icc 0 1) y -
      (1 / (h τ) ^ 2) * deriv (derivWithin (w τ) (Set.Icc 0 1)) y = 0) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    -(1 / h τ) * derivWithin (w τ) (Set.Icc 0 1) 0 = Bi * (bDim τ - H * w τ 0)) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    -(1 / h τ) * derivWithin (w τ) (Set.Icc 0 1) 1 = deriv h τ * w τ 1) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    deriv h τ = A₀ * (w τ 1 - σDim (h τ))) ∧
  (∀ y ∈ Set.Icc 0 1, w 0 y = w₀ y) ∧
  h 0 = h₀

/-- Definitional expansion of `SolvesLandauModel`. -/
theorem solvesLandauModel_def (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim w₀ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) :
    SolvesLandauModel Bi A₀ H h₀ Tstar bDim σDim w₀ w h =
      (0 < h 0 ∧
      (∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
      ContinuousOn h (Set.Icc 0 Tstar) ∧
      DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
      IsFixedDomainRegular Tstar w ∧
      (∀ τ y : ℝ, (τ, y) ∈ fixedDomain Tstar →
        deriv (fun τ' ↦ w τ' y) τ -
          y * (deriv h τ / h τ) * derivWithin (w τ) (Set.Icc 0 1) y -
          (1 / (h τ) ^ 2) * deriv (derivWithin (w τ) (Set.Icc 0 1)) y = 0) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        -(1 / h τ) * derivWithin (w τ) (Set.Icc 0 1) 0 = Bi * (bDim τ - H * w τ 0)) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        -(1 / h τ) * derivWithin (w τ) (Set.Icc 0 1) 1 = deriv h τ * w τ 1) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        deriv h τ = A₀ * (w τ 1 - σDim (h τ))) ∧
      (∀ y ∈ Set.Icc 0 1, w 0 y = w₀ y) ∧
      h 0 = h₀) :=
  rfl

/-! ### Private Chain-Rule Helpers for the Landau Map -/

private lemma derivWithin_pullback_space (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    {τ : ℝ} (hL : 0 < h τ) (hd : DifferentiableOn ℝ (u τ) (Set.Icc 0 (h τ)))
    {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    derivWithin (landauPullback u h τ) (Set.Icc 0 1) y =
      h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ) := by
  have hz : y * h τ ∈ Set.Icc 0 (h τ) :=
    ⟨mul_nonneg hy.1 hL.le, mul_le_of_le_one_left hL.le hy.2⟩
  have hdu : HasDerivWithinAt (u τ)
      (derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ)) (Set.Icc 0 (h τ)) (y * h τ) :=
    (hd (y * h τ) hz).hasDerivWithinAt
  have hlin : HasDerivWithinAt (fun η : ℝ ↦ η * h τ) (h τ) (Set.Icc 0 1) y := by
    simpa using (hasDerivWithinAt_id y (Set.Icc 0 1)).mul_const (h τ)
  have hcomp : HasDerivWithinAt (landauPullback u h τ)
      (derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ) * h τ) (Set.Icc 0 1) y := by
    refine hdu.comp y hlin ?_
    intro η hη
    exact ⟨mul_nonneg hη.1 hL.le, mul_le_of_le_one_left hL.le hη.2⟩
  rw [hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy), mul_comm]

private lemma derivWithin_pushforward_space (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    {τ : ℝ} (hL : 0 < h τ) (hd : DifferentiableOn ℝ (w τ) (Set.Icc 0 1))
    {z : ℝ} (hz : z ∈ Set.Icc 0 (h τ)) :
    derivWithin (landauPushforward w h τ) (Set.Icc 0 (h τ)) z =
      (h τ)⁻¹ * derivWithin (w τ) (Set.Icc 0 1) (z / h τ) := by
  have hy : z / h τ ∈ Set.Icc 0 1 := ⟨div_nonneg hz.1 hL.le, (div_le_one hL).mpr hz.2⟩
  have hdw : HasDerivWithinAt (w τ)
      (derivWithin (w τ) (Set.Icc 0 1) (z / h τ)) (Set.Icc 0 1) (z / h τ) :=
    (hd (z / h τ) hy).hasDerivWithinAt
  have hlin : HasDerivWithinAt (fun ξ : ℝ ↦ ξ / h τ) (h τ)⁻¹ (Set.Icc 0 (h τ)) z := by
    simpa [div_eq_mul_inv] using (hasDerivWithinAt_id z (Set.Icc 0 (h τ))).mul_const (h τ)⁻¹
  have hcomp : HasDerivWithinAt (landauPushforward w h τ)
      (derivWithin (w τ) (Set.Icc 0 1) (z / h τ) * (h τ)⁻¹) (Set.Icc 0 (h τ)) z := by
    refine hdw.comp z hlin ?_
    intro ξ hξ
    exact ⟨div_nonneg hξ.1 hL.le, (div_le_one hL).mpr hξ.2⟩
  rw [hcomp.derivWithin (uniqueDiffOn_Icc hL z hz), mul_comm]

private lemma second_deriv_pullback_space (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    {τ : ℝ} (hL : 0 < h τ) (hd : DifferentiableOn ℝ (u τ) (Set.Icc 0 (h τ)))
    {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    deriv (derivWithin (landauPullback u h τ) (Set.Icc 0 1)) y =
      (h τ) ^ 2 * deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) (y * h τ) := by
  have hnhds : Set.Icc 0 1 ∈ nhds y :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Ioo_subset_Icc_self, isOpen_Ioo, hy⟩
  have hev : (fun η ↦ derivWithin (landauPullback u h τ) (Set.Icc 0 1) η) =ᶠ[nhds y]
      (fun η ↦ h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (η * h τ)) := by
    filter_upwards [hnhds] with η hη
    exact derivWithin_pullback_space u h hL hd hη
  rw [hev.deriv.eq_of_nhds, deriv_const_mul_field]
  have hlin : HasDerivAt (fun η : ℝ ↦ η * h τ) (h τ) y := by
    simpa using (hasDerivAt_id y).mul_const (h τ)
  by_cases hdiff : DifferentiableAt ℝ (derivWithin (u τ) (Set.Icc 0 (h τ))) (y * h τ)
  · rw [show (fun η ↦ derivWithin (u τ) (Set.Icc 0 (h τ)) (η * h τ)) =
      derivWithin (u τ) (Set.Icc 0 (h τ)) ∘ (fun η ↦ η * h τ) from rfl,
      (hdiff.hasDerivAt.comp y hlin).deriv]; ring
  · have hndiff :
        ¬ DifferentiableAt ℝ (fun η ↦ derivWithin (u τ) (Set.Icc 0 (h τ)) (η * h τ)) y := by
      intro hc
      let f₁ : ℝ → ℝ := fun η ↦ derivWithin (u τ) (Set.Icc 0 (h τ)) (η * h τ)
      have hinv : derivWithin (u τ) (Set.Icc 0 (h τ)) = fun ξ ↦ f₁ (ξ * (h τ)⁻¹) := by
        ext ξ; simp [f₁, mul_assoc, inv_mul_cancel₀ hL.ne']
      have hlin2 : HasDerivAt (fun ξ : ℝ ↦ ξ * (h τ)⁻¹) (h τ)⁻¹ (y * h τ) := by
        simpa using (hasDerivAt_id (y * h τ)).mul_const (h τ)⁻¹
      have hc' : DifferentiableAt ℝ f₁ ((y * h τ) * (h τ)⁻¹) := by
        rw [mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]; exact hc
      have hcomp2 : DifferentiableAt ℝ (f₁ ∘ fun ξ : ℝ ↦ ξ * (h τ)⁻¹) (y * h τ) :=
        hc'.comp (y * h τ) hlin2.differentiableAt
      exact hdiff (hinv ▸ hcomp2)
    rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff,
      mul_zero, mul_zero]

private lemma deriv_pullback_time (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    {τ y : ℝ} (hL : 0 < h τ) (_hd : DifferentiableOn ℝ (u τ) (Set.Icc 0 (h τ)))
    (hy : y ∈ Set.Ioo 0 1) (hdh : DifferentiableAt ℝ h τ)
    (hdu : DifferentiableAt ℝ (Function.uncurry u) (τ, y * h τ)) :
    HasFDerivAt (Function.uncurry (landauPullback u h))
      ((fderiv ℝ (Function.uncurry u) (τ, y * h τ)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((y * deriv h τ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            h τ • ContinuousLinearMap.snd ℝ ℝ ℝ))) (τ, y) ∧
    deriv (fun τ' ↦ landauPullback u h τ' y) τ =
      deriv (fun τ' ↦ u τ' (y * h τ)) τ +
        y * deriv h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ) := by
  let F := Function.uncurry u
  let dF := fderiv ℝ F (τ, y * h τ)
  have hdF : HasFDerivAt F dF (τ, y * h τ) := hdu.hasFDerivAt
  let L₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hPhi1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) L₁ (τ, y) := ContinuousLinearMap.hasFDerivAt L₁
  have hPhi2_snd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) L₂ (τ, y) :=
    ContinuousLinearMap.hasFDerivAt L₂
  have hhcomp : HasFDerivAt (fun p : ℝ × ℝ ↦ h p.1) (deriv h τ • L₁) (τ, y) := by
    refine (hdh.hasFDerivAt.comp (τ, y) hPhi1).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun p ↦ by simp [L₁, smul_eq_mul, mul_comm]
  have hPhi2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * h p.1)
      ((y * deriv h τ) • L₁ + h τ • L₂) (τ, y) := by
    refine (hPhi2_snd.mul hhcomp).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun p ↦ by simp [L₁, L₂]; ring
  have hfun : Function.uncurry (landauPullback u h) =
      fun p : ℝ × ℝ ↦ F (p.1, p.2 * h p.1) := by
    ext ⟨τ', y'⟩; rfl
  have hFDeriv : HasFDerivAt (Function.uncurry (landauPullback u h))
      (dF.comp (L₁.prod ((y * deriv h τ) • L₁ + h τ • L₂))) (τ, y) := by
    rw [hfun]; exact hdF.comp (τ, y) (hPhi1.prodMk hPhi2)
  refine ⟨hFDeriv, ?_⟩
  have hcurve1 := (hasDerivAt_id τ).hasFDerivAt.prodMk (hasDerivAt_const τ y).hasFDerivAt
  have ht_pull : HasDerivAt (fun τ' ↦ landauPullback u h τ' y)
      (dF (1, y * deriv h τ)) τ := by
    simpa [Function.comp_def, L₁, L₂, landauPullback_apply] using
      (hFDeriv.comp τ hcurve1).hasDerivAt
  have hcurve2 := (hasDerivAt_id τ).hasFDerivAt.prodMk (hasDerivAt_const τ (y * h τ)).hasFDerivAt
  have ht_u : HasDerivAt (fun τ' ↦ u τ' (y * h τ)) (dF (1, 0)) τ := by
    simpa [Function.comp_def, F] using (hdF.comp τ hcurve2).hasDerivAt
  have hz_mem : y * h τ ∈ Set.Ioo 0 (h τ) := ⟨mul_pos hy.1 hL, mul_lt_of_lt_one_left hL hy.2⟩
  have hcurve3 :=
    (hasDerivAt_const (y * h τ) τ).hasFDerivAt.prodMk (hasDerivAt_id (y * h τ)).hasFDerivAt
  have hz_u : HasDerivAt (fun ξ ↦ u τ ξ) (dF (0, 1)) (y * h τ) := by
    simpa [Function.comp_def, F] using (hdF.comp (y * h τ) hcurve3).hasDerivAt
  have hnhds : Set.Icc 0 (h τ) ∈ nhds (y * h τ) :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 (h τ), Ioo_subset_Icc_self, isOpen_Ioo, hz_mem⟩
  have hdw_eq : derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ) = dF (0, 1) := by
    rw [derivWithin_of_mem_nhds hnhds, hz_u.deriv]
  have hvec : ((1 : ℝ), y * deriv h τ) =
      ((1 : ℝ), (0 : ℝ)) + (y * deriv h τ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [ht_pull.deriv, ht_u.deriv, hdw_eq, hvec, map_add, map_smul, smul_eq_mul]

private lemma pushforward_differentiableAt_prod (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    {τ z : ℝ} (hL : 0 < h τ) (hdh : DifferentiableAt ℝ h τ)
    (hdw : DifferentiableAt ℝ (Function.uncurry w) (τ, z / h τ)) :
    DifferentiableAt ℝ (Function.uncurry (landauPushforward w h)) (τ, z) := by
  let G := Function.uncurry w
  have hdG : HasFDerivAt G (fderiv ℝ G (τ, z / h τ)) (τ, z / h τ) := hdw.hasFDerivAt
  let L₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hPsi1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) L₁ (τ, z) := ContinuousLinearMap.hasFDerivAt L₁
  have hPsi2_snd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) L₂ (τ, z) :=
    ContinuousLinearMap.hasFDerivAt L₂
  have hPsi2 :=
    HasFDerivAt.mul hPsi2_snd ((hdh.hasDerivAt.inv hL.ne').hasFDerivAt.comp (τ, z) hPsi1)
  have hfun : Function.uncurry (landauPushforward w h) =
      fun p : ℝ × ℝ ↦ G (p.1, p.2 * (h p.1)⁻¹) := by
    ext ⟨τ', z'⟩; simp [G, div_eq_mul_inv]
  rw [hfun]
  exact (hdG.comp (τ, z) (hPsi1.prodMk hPsi2)).differentiableAt

private lemma pushforward_differentiableAt_second_space (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    {τ z : ℝ} (hL : 0 < h τ) (hd : DifferentiableOn ℝ (w τ) (Set.Icc 0 1))
    (hz : z ∈ Set.Ioo 0 (h τ))
    (hdz : DifferentiableAt ℝ (derivWithin (w τ) (Set.Icc 0 1)) (z / h τ)) :
    DifferentiableAt ℝ (derivWithin (landauPushforward w h τ) (Set.Icc 0 (h τ))) z := by
  have hnhds : Set.Icc 0 (h τ) ∈ nhds z :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 (h τ), Ioo_subset_Icc_self, isOpen_Ioo, hz⟩
  have hev : (fun ξ ↦ derivWithin (landauPushforward w h τ) (Set.Icc 0 (h τ)) ξ) =ᶠ[nhds z]
      (fun ξ ↦ (h τ)⁻¹ * derivWithin (w τ) (Set.Icc 0 1) (ξ / h τ)) := by
    filter_upwards [hnhds] with ξ hξ
    exact derivWithin_pushforward_space w h hL hd hξ
  exact ((hdz.comp z ((differentiableAt_id).div_const (h τ))).const_mul
    (h τ)⁻¹).congr_of_eventuallyEq (by simpa [Function.comp_def] using hev)

private lemma pullback_differentiableAt_second_space' (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    {τ y : ℝ} (hL : 0 < h τ) (hd : DifferentiableOn ℝ (u τ) (Set.Icc 0 (h τ)))
    (hy : y ∈ Set.Ioo 0 1)
    (hdy : DifferentiableAt ℝ (derivWithin (u τ) (Set.Icc 0 (h τ))) (y * h τ)) :
    DifferentiableAt ℝ (derivWithin (landauPullback u h τ) (Set.Icc 0 1)) y := by
  have hnhds : Set.Icc 0 1 ∈ nhds y :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Ioo_subset_Icc_self, isOpen_Ioo, hy⟩
  have hev : (fun η ↦ derivWithin (landauPullback u h τ) (Set.Icc 0 1) η) =ᶠ[nhds y]
      (fun η ↦ h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (η * h τ)) := by
    filter_upwards [hnhds] with η hη
    exact derivWithin_pullback_space u h hL hd hη
  exact ((hdy.comp y ((differentiableAt_id).mul_const (h τ))).const_mul
    (h τ)).congr_of_eventuallyEq (by simpa [Function.comp_def] using hev)

private lemma isFixedDomainRegular_pullback {Tstar : ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hReg : IsMovingDomainRegular h Tstar u) :
    IsFixedDomainRegular Tstar (landauPullback u h) := by
  rcases hReg with ⟨_, hLpos, hLcont, hLdiff, huCont, huDiff, huInt⟩
  have hSpace : ∀ τ ∈ Set.Ioo 0 Tstar,
      DifferentiableOn ℝ (landauPullback u h τ) (Set.Icc 0 1) := by
    intro τ hτ y hy
    have hL : 0 < h τ := hLpos τ (Ioo_subset_Icc_self hτ)
    refine (huDiff τ hτ (y * h τ) ?_).comp y (differentiableWithinAt_id.mul_const (h τ)) ?_
    · exact ⟨mul_nonneg hy.1 hL.le, mul_le_of_le_one_left hL.le hy.2⟩
    · intro η hη; exact ⟨mul_nonneg hη.1 hL.le, mul_le_of_le_one_left hL.le hη.2⟩
  refine ⟨?_, hSpace, ?_⟩
  · have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2 * h p.1)) (closedFixedDomain Tstar) := by
      refine continuousOn_fst.prodMk (continuousOn_snd.mul ?_)
      exact hLcont.comp continuousOn_fst fun p hp ↦ hp.1
    refine huCont.comp hmap fun p hp ↦ ?_
    rw [mem_closedFixedDomain_iff] at hp
    rw [mem_closedMovingDomain_iff]
    have hL : 0 < h p.1 := hLpos p.1 hp.1
    exact ⟨hp.1, ⟨mul_nonneg hp.2.1 hL.le, mul_le_of_le_one_left hL.le hp.2.2⟩⟩
  · intro τ hτ y hy
    have hL : 0 < h τ := hLpos τ (Ioo_subset_Icc_self hτ)
    have hdh : DifferentiableAt ℝ h τ := (hLdiff τ hτ).differentiableAt (isOpen_Ioo.mem_nhds hτ)
    obtain ⟨hdu, hdw⟩ := huInt τ hτ (y * h τ) ⟨mul_pos hy.1 hL, mul_lt_of_lt_one_left hL hy.2⟩
    refine ⟨(deriv_pullback_time u h hL (huDiff τ hτ) hy hdh hdu).1.differentiableAt, ?_⟩
    exact pullback_differentiableAt_second_space' u h hL (huDiff τ hτ) hy hdw

private lemma isMovingDomainRegular_pushforward {Tstar : ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (h0pos : 0 < h 0) (hLpos : ∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ)
    (hLcont : ContinuousOn h (Set.Icc 0 Tstar))
    (hLdiff : DifferentiableOn ℝ h (Set.Ioo 0 Tstar))
    (hReg : IsFixedDomainRegular Tstar w) :
    IsMovingDomainRegular h Tstar (landauPushforward w h) := by
  rcases hReg with ⟨hwCont, hwDiff, hwInt⟩
  have hSpace : ∀ τ ∈ Set.Ioo 0 Tstar,
      DifferentiableOn ℝ (landauPushforward w h τ) (Set.Icc 0 (h τ)) := by
    intro τ hτ z hz
    have hL : 0 < h τ := hLpos τ (Ioo_subset_Icc_self hτ)
    refine (hwDiff τ hτ (z / h τ) ?_).comp z (differentiableWithinAt_id.div_const (h τ)) ?_
    · exact ⟨div_nonneg hz.1 hL.le, (div_le_one hL).mpr hz.2⟩
    · intro ξ hξ; exact ⟨div_nonneg hξ.1 hL.le, (div_le_one hL).mpr hξ.2⟩
  refine ⟨h0pos, hLpos, hLcont, hLdiff, ?_, hSpace, ?_⟩
  · have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2 / h p.1))
        (closedMovingDomain h Tstar) := by
      refine continuousOn_fst.prodMk (continuousOn_snd.div ?_ ?_)
      · exact hLcont.comp continuousOn_fst fun p hp ↦ hp.1
      · intro p hp; exact (hLpos p.1 hp.1).ne'
    refine hwCont.comp hmap fun p hp ↦ ?_
    rw [mem_closedMovingDomain_iff] at hp
    rw [mem_closedFixedDomain_iff]
    have hL : 0 < h p.1 := hLpos p.1 hp.1
    exact ⟨hp.1, ⟨div_nonneg hp.2.1 hL.le, (div_le_one hL).mpr hp.2.2⟩⟩
  · intro τ hτ z hz
    have hL : 0 < h τ := hLpos τ (Ioo_subset_Icc_self hτ)
    have hdh : DifferentiableAt ℝ h τ := (hLdiff τ hτ).differentiableAt (isOpen_Ioo.mem_nhds hτ)
    obtain ⟨hdw, hdz⟩ := hwInt τ hτ (z / h τ) ⟨div_pos hz.1 hL, (div_lt_one hL).mpr hz.2⟩
    exact ⟨pushforward_differentiableAt_prod w h hL hdh hdw,
      pushforward_differentiableAt_second_space w h hL (hwDiff τ hτ) hz hdz⟩

/-- **Landau fixed-domain transformation equivalence theorem**:
a pair `(u, h)` solves the dimensionless moving-boundary problem on `Q_h(T*)` if and only if
`(landauPullback u h, h)` solves the transformed convection-diffusion problem on the fixed
cylindrical domain `Q(T*) = (0, T*) × (0, 1)`. -/
theorem solvesLandauModel_iff_solvesDimensionlessModel
    {Bi A₀ H h₀ Tstar : ℝ} (bDim σDim u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) :
    SolvesLandauModel Bi A₀ H h₀ Tstar bDim σDim (fun y ↦ u₀ (y * h 0))
        (landauPullback u h) h ↔
      SolvesDimensionlessModel Bi A₀ H h₀ Tstar bDim σDim u₀ u h := by
  rw [solvesLandauModel_def, solvesDimensionlessModel_def, isMovingDomainRegular_def]
  constructor
  · rintro ⟨h0pos, hLpos, hLcont, hLdiff, hWReg, hPDE, hBC0, hBC1, hODE, hInitW, hInitH⟩
    have hUReg := isMovingDomainRegular_pushforward h0pos hLpos hLcont hLdiff hWReg
    have hu_eq : ∀ τ ∈ Set.Icc 0 Tstar, ∀ z,
        landauPushforward (landauPullback u h) h τ z = u τ z := fun τ hτ z ↦
      landauPushforward_landauPullback (hLpos τ hτ).ne' z
    rcases hUReg with ⟨_, _, _, _, huCont, huDiff, huInt⟩
    refine ⟨⟨h0pos, hLpos, hLcont, hLdiff, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hInitH⟩
    · refine huCont.congr fun p hp ↦ ?_
      exact (hu_eq p.1 hp.1 p.2).symm
    · intro τ hτ
      have hτIcc := Ioo_subset_Icc_self hτ
      exact (huDiff τ hτ).congr (fun z _ ↦ (hu_eq τ hτIcc z).symm)
    · intro τ hτ z hz
      have hτIcc := Ioo_subset_Icc_self hτ
      obtain ⟨hp1, hp2⟩ := huInt τ hτ z hz
      refine ⟨?_, ?_⟩
      · have heq : Function.uncurry (landauPushforward (landauPullback u h) h) =ᶠ[nhds (τ, z)]
            Function.uncurry u := by
          have hT : Set.Ioo 0 Tstar ∈ nhds τ := isOpen_Ioo.mem_nhds hτ
          have hprod : Set.Ioo 0 Tstar ×ˢ (Set.univ : Set ℝ) ∈ nhds (τ, z) :=
            prod_mem_nhds hT Filter.univ_mem
          filter_upwards [hprod] with p hp
          exact hu_eq p.1 (Ioo_subset_Icc_self hp.1) p.2
        exact hp1.congr_of_eventuallyEq heq.symm
      · have hnhds : Set.Icc 0 (h τ) ∈ nhds z :=
          mem_nhds_iff.mpr ⟨Set.Ioo 0 (h τ), Ioo_subset_Icc_self, isOpen_Ioo, hz⟩
        have hev : derivWithin (landauPushforward (landauPullback u h) h τ) (Set.Icc 0 (h τ))
            =ᶠ[nhds z] derivWithin (u τ) (Set.Icc 0 (h τ)) := by
          filter_upwards [hnhds] with ξ hξ
          exact derivWithin_congr (fun y _ ↦ hu_eq τ hτIcc y) (hu_eq τ hτIcc ξ)
        exact hp2.congr_of_eventuallyEq hev.symm
    · intro τ z hτz
      rw [mem_movingDomain_iff] at hτz
      have hτIcc := Ioo_subset_Icc_self hτz.1
      have hL : 0 < h τ := hLpos τ hτIcc
      have hdh : DifferentiableAt ℝ h τ :=
        (hLdiff τ hτz.1).differentiableAt (isOpen_Ioo.mem_nhds hτz.1)
      set y := z / h τ
      have hy_mem : y ∈ Set.Ioo 0 1 := ⟨div_pos hτz.2.1 hL, (div_lt_one hL).mpr hτz.2.2⟩
      have hpde := hPDE τ y ⟨hτz.1, hy_mem⟩
      have hdu_eq : Function.uncurry u =ᶠ[nhds (τ, z)]
          Function.uncurry (landauPushforward (landauPullback u h) h) := by
        have hprod : Set.Ioo 0 Tstar ×ˢ (Set.univ : Set ℝ) ∈ nhds (τ, z) :=
          prod_mem_nhds (isOpen_Ioo.mem_nhds hτz.1) Filter.univ_mem
        filter_upwards [hprod] with p hp
        exact (hu_eq p.1 (Ioo_subset_Icc_self hp.1) p.2).symm
      have hdu : DifferentiableAt ℝ (Function.uncurry u) (τ, z) :=
        (huInt τ hτz.1 z hτz.2).1.congr_of_eventuallyEq hdu_eq
      have hdu_space : DifferentiableOn ℝ (u τ) (Set.Icc 0 (h τ)) :=
        (huDiff τ hτz.1).congr (fun ξ _ ↦ (hu_eq τ hτIcc ξ).symm)
      have hyh : y * h τ = z := div_mul_cancel₀ z hL.ne'
      have hdt := (deriv_pullback_time u h hL hdu_space hy_mem hdh (hyh ▸ hdu)).2
      have hdzz := second_deriv_pullback_space u h hL hdu_space hy_mem
      rw [hyh] at hdt hdzz
      have hdy : derivWithin (landauPullback u h τ) (Set.Icc 0 1) y =
          h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) z := by
        simpa [hyh] using derivWithin_pullback_space u h hL hdu_space (Ioo_subset_Icc_self hy_mem)
      rw [hdt, hdy, hdzz] at hpde
      have halg : deriv (fun τ' ↦ u τ' z) τ +
          y * deriv h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) z -
          y * (deriv h τ / h τ) * (h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) z) -
          1 / h τ ^ 2 * (h τ ^ 2 * deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) z) =
          deriv (fun τ' ↦ u τ' z) τ -
            deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) z := by
        have h1 : y * (deriv h τ / h τ) * (h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) z) =
            y * deriv h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) z := by
          rw [mul_assoc y, ← mul_assoc (deriv h τ / h τ), div_mul_cancel₀ _ hL.ne', mul_assoc]
        have h2 : 1 / h τ ^ 2 * (h τ ^ 2 * deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) z) =
            deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) z := by
          rw [← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hL.ne'), one_mul]
        rw [h1, h2]; ring
      exact halg ▸ hpde
    · intro τ hτ
      have hτIcc := Ioo_subset_Icc_self hτ
      have hL : 0 < h τ := hLpos τ hτIcc
      have hdu_space : DifferentiableOn ℝ (u τ) (Set.Icc 0 (h τ)) :=
        (huDiff τ hτ).congr (fun ξ _ ↦ (hu_eq τ hτIcc ξ).symm)
      have hbc0 := hBC0 τ hτ
      have hdx0 := derivWithin_pullback_space u h hL hdu_space ⟨le_rfl, zero_le_one⟩
      rw [zero_mul] at hdx0
      rw [hdx0] at hbc0
      simp only [landauPullback_apply, zero_mul] at hbc0
      have halg : -(1 / h τ) * (h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) 0) =
          -derivWithin (u τ) (Set.Icc 0 (h τ)) 0 := by
        field_simp [hL.ne']
      exact halg ▸ hbc0
    · intro τ hτ
      have hτIcc := Ioo_subset_Icc_self hτ
      have hL : 0 < h τ := hLpos τ hτIcc
      have hdu_space : DifferentiableOn ℝ (u τ) (Set.Icc 0 (h τ)) :=
        (huDiff τ hτ).congr (fun ξ _ ↦ (hu_eq τ hτIcc ξ).symm)
      have hbc1 := hBC1 τ hτ
      have hdx1 := derivWithin_pullback_space u h hL hdu_space ⟨zero_le_one, le_rfl⟩
      rw [one_mul] at hdx1
      rw [hdx1] at hbc1
      simp only [landauPullback_apply, one_mul] at hbc1
      have halg : -(1 / h τ) * (h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ)) =
          -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) := by
        field_simp [hL.ne']
      exact halg ▸ hbc1
    · intro τ hτ
      simpa [landauPullback_apply, one_mul] using hODE τ hτ
    · intro z hz
      have hL0 : 0 < h 0 := h0pos
      have hy : z / h 0 ∈ Set.Icc 0 1 := ⟨div_nonneg hz.1 hL0.le, (div_le_one hL0).mpr hz.2⟩
      have hi := hInitW (z / h 0) hy
      simpa [landauPullback_apply, div_mul_cancel₀ z hL0.ne'] using hi
  · rintro ⟨⟨h0pos, hLpos, hLcont, hLdiff, huCont, huDiff, huInt⟩,
      hPDE, hBC0, hBCs, hODE, hInitU, hInitH⟩
    have hUReg : IsMovingDomainRegular h Tstar u :=
      ⟨h0pos, hLpos, hLcont, hLdiff, huCont, huDiff, huInt⟩
    refine ⟨h0pos, hLpos, hLcont, hLdiff, isFixedDomainRegular_pullback hUReg,
      ?_, ?_, ?_, ?_, ?_, hInitH⟩
    · intro τ y hτy
      rw [mem_fixedDomain_iff] at hτy
      have hL : 0 < h τ := hLpos τ (Ioo_subset_Icc_self hτy.1)
      have hdh : DifferentiableAt ℝ h τ :=
        (hLdiff τ hτy.1).differentiableAt (isOpen_Ioo.mem_nhds hτy.1)
      have hz_mem : y * h τ ∈ Set.Ioo 0 (h τ) :=
        ⟨mul_pos hτy.2.1 hL, mul_lt_of_lt_one_left hL hτy.2.2⟩
      have hpde := hPDE τ (y * h τ) ⟨hτy.1, hz_mem⟩
      obtain ⟨hdu, _⟩ := huInt τ hτy.1 (y * h τ) hz_mem
      have hdt := (deriv_pullback_time u h hL (huDiff τ hτy.1) hτy.2 hdh hdu).2
      have hdy := derivWithin_pullback_space u h hL (huDiff τ hτy.1) (Ioo_subset_Icc_self hτy.2)
      have hdyy := second_deriv_pullback_space u h hL (huDiff τ hτy.1) hτy.2
      rw [hdt, hdy, hdyy]
      have halg : deriv (fun τ' ↦ u τ' (y * h τ)) τ +
          y * deriv h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ) -
          y * (deriv h τ / h τ) * (h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ)) -
          1 / h τ ^ 2 * (h τ ^ 2 * deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) (y * h τ)) =
          deriv (fun τ' ↦ u τ' (y * h τ)) τ -
            deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) (y * h τ) := by
        have h1 : y * (deriv h τ / h τ) * (h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ)) =
            y * deriv h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ) := by
          rw [mul_assoc y, ← mul_assoc (deriv h τ / h τ), div_mul_cancel₀ _ hL.ne', mul_assoc]
        have h2 :
            1 / h τ ^ 2 * (h τ ^ 2 * deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) (y * h τ)) =
            deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) (y * h τ) := by
          rw [← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hL.ne'), one_mul]
        rw [h1, h2]; ring
      rw [halg, hpde]
    · intro τ hτ
      have hL : 0 < h τ := hLpos τ (Ioo_subset_Icc_self hτ)
      have hbc := hBC0 τ hτ
      have hdx0 := derivWithin_pullback_space u h hL (huDiff τ hτ) ⟨le_rfl, zero_le_one⟩
      rw [zero_mul] at hdx0
      rw [hdx0]
      simp only [landauPullback_apply, zero_mul]
      have halg : -(1 / h τ) * (h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) 0) =
          -derivWithin (u τ) (Set.Icc 0 (h τ)) 0 := by
        field_simp [hL.ne']
      rw [halg, hbc]
    · intro τ hτ
      have hL : 0 < h τ := hLpos τ (Ioo_subset_Icc_self hτ)
      have hbc := hBCs τ hτ
      have hdx1 := derivWithin_pullback_space u h hL (huDiff τ hτ) ⟨zero_le_one, le_rfl⟩
      rw [one_mul] at hdx1
      rw [hdx1]
      simp only [landauPullback_apply, one_mul]
      have halg : -(1 / h τ) * (h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ)) =
          -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) := by
        field_simp [hL.ne']
      rw [halg, hbc]
    · intro τ hτ
      simpa [landauPullback_apply, one_mul] using hODE τ hτ
    · intro y hy
      have hL0 : 0 < h 0 := h0pos
      have hz : y * h 0 ∈ Set.Icc 0 (h 0) :=
        ⟨mul_nonneg hy.1 hL0.le, mul_le_of_le_one_left hL0.le hy.2⟩
      simp only [landauPullback_apply, hInitU (y * h 0) hz]

/-- When `u₀ ≡ 1`, the Landau initial condition simplifies to `w(0, y) = 1` on `[0, 1]`. -/
theorem solvesLandauModel_constOne_iff
    {Bi A₀ H h₀ Tstar : ℝ} (bDim σDim : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) :
    SolvesLandauModel Bi A₀ H h₀ Tstar bDim σDim (fun _ ↦ 1) (landauPullback u h) h ↔
      SolvesDimensionlessModel Bi A₀ H h₀ Tstar bDim σDim (fun _ ↦ 1) u h := by
  simpa using solvesLandauModel_iff_solvesDimensionlessModel bDim σDim (fun _ ↦ (1 : ℝ)) u h

end Papers.arxiv_2012_07591
end
