module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.Milnor
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry

/-!
# Foundations for Left-Invariant Conformal Killing-Yano Forms on Metric Lie Algebras

Core definitions and algebraic equivalences for left-invariant conformal Killing-Yano (CKY),
Killing-Yano (KY), and $*$-Killing-Yano ($*$-KY) $p$-forms and $2$-tensors on finite-dimensional
real metric Lie algebras (`LieAlgebra.InnerProductLieAlgebra ℝ L`).

## Main declarations

* `Papers.arxiv_2012_11054.IsIsometricLieEquiv`,
  `Papers.arxiv_2012_11054.IsIsometricLieIsomorphic`,
  `Papers.arxiv_2012_11054.GramLieAlgebra`: isometric Lie algebra equivalences and a
  positive-definite Gram matrix builder for concrete finite-dimensional real metric Lie algebras.
* `Papers.arxiv_2012_11054.dualOneForm`,
  `Papers.arxiv_2012_11054.wedgeLeftForm`,
  `Papers.arxiv_2012_11054.metricLeviCivitaEnd`,
  `Papers.arxiv_2012_11054.covariantDerivForm`,
  `Papers.arxiv_2012_11054.extDerivForm`,
  `Papers.arxiv_2012_11054.codiffSucc`,
  `Papers.arxiv_2012_11054.IsClosedForm`,
  `Papers.arxiv_2012_11054.IsCoclosedForm`,
  `Papers.arxiv_2012_11054.IsCKYForm`,
  `Papers.arxiv_2012_11054.IsKYForm`,
  `Papers.arxiv_2012_11054.IsStarKYForm`: left-invariant differential operators, CKY/KY/$*$-KY
  form equations, and submodules `ckyFormSubmodule`, `kyFormSubmodule`, `starKyFormSubmodule`.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 1: `dualOneForm`, `wedgeLeftForm`, `covariantDerivForm`,
  `extDerivForm`, `codiffSucc`, `IsClosedForm`, `IsCoclosedForm`, `IsCKYForm`, `IsKYForm`,
  `IsStarKYForm`, `ckyFormSubmodule`, `kyFormSubmodule`, `starKyFormSubmodule`.

## Formalization Notes

None.
-/

@[expose] public section

open Module TauCeti
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 1. Isometric Lie Equivalences and Concrete Gram Metric Lie Algebras -/

section IsometricLieEquiv

variable {L₁ L₂ L₃ : Type*}
  [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁]
  [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂]
  [TauCeti.NormedLieRing L₃] [LieAlgebra.InnerProductLieAlgebra ℝ L₃]

/-- A linear isometric equivalence between real metric Lie algebras is an *isometric Lie
equivalence* if it preserves the Lie bracket. -/
def IsIsometricLieEquiv (e : L₁ ≃ₗᵢ[ℝ] L₂) : Prop :=
  ∀ x y : L₁, e ⁅x, y⁆ = ⁅e x, e y⁆

/-- Definitional unfolding of `IsIsometricLieEquiv`. -/
theorem isIsometricLieEquiv_def (e : L₁ ≃ₗᵢ[ℝ] L₂) :
    IsIsometricLieEquiv e ↔ ∀ x y : L₁, e ⁅x, y⁆ = ⁅e x, e y⁆ := Iff.rfl

/-- Characterization of `IsIsometricLieEquiv` by bracket preservation. -/
@[simp, grind =]
theorem isIsometricLieEquiv_iff (e : L₁ ≃ₗᵢ[ℝ] L₂) :
    IsIsometricLieEquiv e ↔ ∀ x y : L₁, e ⁅x, y⁆ = ⁅e x, e y⁆ := Iff.rfl

namespace IsIsometricLieEquiv

/-- The identity linear isometry is an isometric Lie equivalence. -/
theorem refl : IsIsometricLieEquiv (LinearIsometryEquiv.refl ℝ L₁) :=
  fun _ _ ↦ rfl

/-- The inverse of an isometric Lie equivalence is an isometric Lie equivalence. -/
theorem symm {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) :
    IsIsometricLieEquiv e.symm := fun x y ↦
  e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply])

/-- Composition of isometric Lie equivalences. -/
theorem trans {e₁ : L₁ ≃ₗᵢ[ℝ] L₂} {e₂ : L₂ ≃ₗᵢ[ℝ] L₃}
    (h₁ : IsIsometricLieEquiv e₁) (h₂ : IsIsometricLieEquiv e₂) :
    IsIsometricLieEquiv (e₁.trans e₂) := fun x y ↦ by
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, h₁, h₂]

/-- Bundled `LieEquiv` underlying an isometric Lie equivalence. -/
def toLieEquiv {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) : L₁ ≃ₗ⁅ℝ⁆ L₂ :=
  { e.toLinearEquiv with map_lie' := @he }

@[simp]
theorem toLieEquiv_apply {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) (x : L₁) :
    he.toLieEquiv x = e x := rfl

@[simp]
theorem toLieEquiv_symm_apply {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) (y : L₂) :
    he.toLieEquiv.symm y = e.symm y := rfl

/-- An isometric Lie equivalence intertwines `LieAlgebra.metricLeviCivita`. -/
theorem map_metricLeviCivita [FiniteDimensional ℝ L₁] [FiniteDimensional ℝ L₂]
    {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) (x y : L₁) :
    e (LieAlgebra.metricLeviCivita x y) = LieAlgebra.metricLeviCivita (e x) (e y) :=
  LieAlgebra.map_metricLeviCivita e he x y

/-- An isometric Lie equivalence maps the center of `L₁` onto the center of `L₂`. -/
theorem mem_center_iff {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) (x : L₁) :
    e x ∈ LieAlgebra.center ℝ L₂ ↔ x ∈ LieAlgebra.center ℝ L₁ := by
  simp only [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h y ↦ e.injective (by rw [he, h (e y), map_zero]), fun h z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective z
  rw [← he, h y, map_zero]

/-- Submodule image of the center under an isometric Lie equivalence. -/
theorem map_center {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) :
    (LieAlgebra.center ℝ L₁).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (LieAlgebra.center ℝ L₂).toSubmodule := by
  ext z
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LieSubmodule.mem_toSubmodule]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact (he.mem_center_iff x).mpr hx, fun hz ↦ ?_⟩
  exact ⟨e.symm z, (he.mem_center_iff (e.symm z)).mp (by simpa using hz), e.apply_symm_apply z⟩

/-- Linear equivalence between centers induced by an isometric Lie equivalence. -/
def centerEquiv {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) :
    LieAlgebra.center ℝ L₁ ≃ₗ[ℝ] LieAlgebra.center ℝ L₂ :=
  LinearEquiv.ofSubmodules e.toLinearEquiv (LieAlgebra.center ℝ L₁).toSubmodule
    (LieAlgebra.center ℝ L₂).toSubmodule he.map_center

/-- An isometric Lie equivalence preserves `Module.finrank`. -/
theorem finrank_eq {e : L₁ ≃ₗᵢ[ℝ] L₂} (_he : IsIsometricLieEquiv e) :
    Module.finrank ℝ L₁ = Module.finrank ℝ L₂ :=
  e.toLinearEquiv.finrank_eq

/-- An isometric Lie equivalence preserves the dimension of the center. -/
theorem finrank_center_eq {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) :
    Module.finrank ℝ (LieAlgebra.center ℝ L₁) = Module.finrank ℝ (LieAlgebra.center ℝ L₂) :=
  he.centerEquiv.finrank_eq

end IsIsometricLieEquiv

end IsometricLieEquiv

/-- Two real metric Lie algebras are *isometrically isomorphic* if there exists a bracket-preserving
linear isometric equivalence between them. -/
def IsIsometricLieIsomorphic (L₁ L₂ : Type*)
    [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁]
    [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂] : Prop :=
  ∃ e : L₁ ≃ₗᵢ[ℝ] L₂, IsIsometricLieEquiv e

namespace IsIsometricLieIsomorphic

theorem refl (L₁ : Type*) [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁] :
    IsIsometricLieIsomorphic L₁ L₁ :=
  ⟨LinearIsometryEquiv.refl ℝ L₁, IsIsometricLieEquiv.refl⟩

end IsIsometricLieIsomorphic

section IsometricLieIsoProps

variable {L₁ L₂ L₃ : Type*}
  [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁]
  [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂]
  [TauCeti.NormedLieRing L₃] [LieAlgebra.InnerProductLieAlgebra ℝ L₃]

/-- Definitional unfolding of `IsIsometricLieIsomorphic`. -/
theorem isIsometricLieIsomorphic_def :
    IsIsometricLieIsomorphic L₁ L₂ ↔ ∃ e : L₁ ≃ₗᵢ[ℝ] L₂, IsIsometricLieEquiv e := Iff.rfl

@[simp, grind =]
theorem isIsometricLieIsomorphic_iff :
    IsIsometricLieIsomorphic L₁ L₂ ↔ ∃ e : L₁ ≃ₗᵢ[ℝ] L₂, IsIsometricLieEquiv e := Iff.rfl

namespace IsIsometricLieIsomorphic

theorem symm (h : IsIsometricLieIsomorphic L₁ L₂) : IsIsometricLieIsomorphic L₂ L₁ :=
  let ⟨e, he⟩ := h; ⟨e.symm, he.symm⟩

theorem trans (h₁ : IsIsometricLieIsomorphic L₁ L₂) (h₂ : IsIsometricLieIsomorphic L₂ L₃) :
    IsIsometricLieIsomorphic L₁ L₃ :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, he₁.trans he₂⟩

end IsIsometricLieIsomorphic

end IsometricLieIsoProps

section GramLieAlgebra

/-- A concrete finite-dimensional real metric Lie algebra built from an `n`-dimensional real Lie
algebra `L₀` with basis `b` and a positive-definite real `n × n` Gram matrix `G`. -/
def GramLieAlgebra (n : ℕ) (L₀ : Type*) [LieRing L₀] [LieAlgebra ℝ L₀]
    (_b : Module.Basis (Fin n) ℝ L₀) (G : Matrix (Fin n) (Fin n) ℝ) (_hG : G.PosDef) : Type _ :=
  L₀

namespace GramLieAlgebra

variable {n : ℕ} {L₀ : Type*} [LieRing L₀] [LieAlgebra ℝ L₀]
  {b : Module.Basis (Fin n) ℝ L₀} {G : Matrix (Fin n) (Fin n) ℝ} {hG : G.PosDef}

/-- Underlying element of `L₀` from `GramLieAlgebra n L₀ b G hG`. -/
def toLie (x : GramLieAlgebra n L₀ b G hG) : L₀ := x

/-- Package an element of `L₀` into `GramLieAlgebra n L₀ b G hG`. -/
def ofLie (x : L₀) : GramLieAlgebra n L₀ b G hG := x

@[simp]
theorem toLie_ofLie (x : L₀) : (ofLie x : GramLieAlgebra n L₀ b G hG).toLie = x := rfl

@[simp]
theorem ofLie_toLie (x : GramLieAlgebra n L₀ b G hG) : ofLie x.toLie = x := rfl

/-- The `InnerProductSpace.Core` induced on `L₀` by the Gram matrix `G` in basis `b`. -/
@[instance_reducible]
def gramCore (b : Module.Basis (Fin n) ℝ L₀) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) : InnerProductSpace.Core ℝ L₀ where
  inner x y := star (b.equivFun x) ⬝ᵥ (G *ᵥ b.equivFun y)
  conj_inner_symm x y := by
    simpa only [star_trivial, starRingEnd_apply] using
      (hG.isHermitian.star_dotProduct_mulVec_comm (b.equivFun x) (b.equivFun y)).symm
  re_inner_nonneg x := by
    simpa only [RCLike.re_to_real] using hG.posSemidef.dotProduct_mulVec_nonneg (b.equivFun x)
  add_left x y z := by
    simp only [map_add, star_add, add_dotProduct]
  smul_left x y r := by
    simp only [map_smul, smul_dotProduct, smul_eq_mul, star_trivial, starRingEnd_apply]
  definite x hx := by
    by_contra hne
    have hbx : b.equivFun x ≠ 0 := fun h0 ↦ hne (b.equivFun.injective (h0.trans (map_zero _).symm))
    exact (hG.dotProduct_mulVec_pos hbx).ne' hx

instance instNormedLieRing : TauCeti.NormedLieRing (GramLieAlgebra n L₀ b G hG) :=
  let c := gramCore b G hG
  let instN : NormedAddCommGroup L₀ := c.toNormedAddCommGroup
  let instL : LieRing L₀ := inferInstance
  { toNormedAddCommGroup := instN
    bracket := instL.bracket
    add_lie := instL.add_lie
    lie_add := instL.lie_add
    lie_self := instL.lie_self
    leibniz_lie := instL.leibniz_lie }

instance instInnerProductLieAlgebra :
    LieAlgebra.InnerProductLieAlgebra ℝ (GramLieAlgebra n L₀ b G hG) :=
  let c := gramCore b G hG
  let _ : NormedAddCommGroup L₀ := c.toNormedAddCommGroup
  let instIPS : InnerProductSpace ℝ L₀ := InnerProductSpace.ofCore c.toCore
  { toNormedSpace := instIPS.toNormedSpace
    toInner := instIPS.toInner
    norm_sq_eq_re_inner := instIPS.norm_sq_eq_re_inner
    conj_inner_symm := instIPS.conj_inner_symm
    add_left := instIPS.add_left
    smul_left := instIPS.smul_left
    lie_smul := fun r x y ↦ @LieAlgebra.lie_smul ℝ L₀ _ _ _ r x y }

/-- Lie algebra equivalence with `L₀`. -/
def lieEquiv : GramLieAlgebra n L₀ b G hG ≃ₗ⁅ℝ⁆ L₀ where
  toFun := toLie
  invFun := ofLie
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (GramLieAlgebra n L₀ b G hG) :=
  have : Module.Finite ℝ L₀ := Module.Finite.of_basis b
  lieEquiv.symm.toLinearEquiv.finiteDimensional

/-- Canonical basis of `GramLieAlgebra n L₀ b G hG` transported from `b`. -/
def basis : Module.Basis (Fin n) ℝ (GramLieAlgebra n L₀ b G hG) :=
  b.map lieEquiv.symm.toLinearEquiv

@[simp]
theorem toLie_basis (i : Fin n) : (basis (b := b) (G := G) (hG := hG) i).toLie = b i := rfl

/-- Dimension of `GramLieAlgebra n L₀ b G hG`. -/
@[simp]
theorem finrank : Module.finrank ℝ (GramLieAlgebra n L₀ b G hG) = n := by
  rw [Module.finrank_eq_card_basis (basis (b := b) (G := G) (hG := hG)), Fintype.card_fin]

/-- Evaluation of the inner product on `GramLieAlgebra` in terms of coordinates in `b`. -/
theorem inner_eq_dotProduct (x y : GramLieAlgebra n L₀ b G hG) :
    ⟪x, y⟫ = b.equivFun x.toLie ⬝ᵥ (G *ᵥ b.equivFun y.toLie) := rfl

/-- The Gram matrix of `basis` is `G`. -/
@[simp]
theorem inner_basis (i j : Fin n) :
    ⟪(basis (b := b) (G := G) (hG := hG) i), basis j⟫ = G i j := by
  rw [inner_eq_dotProduct, toLie_basis, toLie_basis]
  have hbi : b.equivFun (b i) = Pi.single i 1 := by
    ext k; simp [Pi.single_apply, eq_comm]
  have hbj : b.equivFun (b j) = Pi.single j 1 := by
    ext k; simp [Pi.single_apply, eq_comm]
  rw [hbi, hbj, Matrix.mulVec_single_one, single_dotProduct, one_mul]; rfl

/-- Lie bracket of `basis` elements agrees with the Lie bracket in `L₀`. -/
@[simp]
theorem lie_basis (i j : Fin n) :
    ⁅(basis (b := b) (G := G) (hG := hG) i), basis j⁆ =
      (ofLie ⁅b i, b j⁆ : GramLieAlgebra n L₀ b G hG) := rfl

/-- Coordinate dual `1`-forms `eⁱ` associated to `basis`, satisfying `eⁱ(eⱼ) = δᵢⱼ`. -/
def coordOneFormBasis (i : Fin n) : (GramLieAlgebra n L₀ b G hG) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (GramLieAlgebra n L₀ b G hG) ℝ (0 : Fin 1)
    ((basis (b := b) (G := G) (hG := hG)).coord i).toContinuousLinearMap

@[simp]
theorem coordOneFormBasis_apply_basis (i j : Fin n) :
    coordOneFormBasis (b := b) (G := G) (hG := hG) i ![basis j] = if i = j then 1 else 0 := by
  simp only [coordOneFormBasis, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

end GramLieAlgebra

end GramLieAlgebra

/-! ### 2. Left-Invariant $p$-Forms, Differential Operators, and CKY Equations -/

section PForms

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- The metric dual `1`-form `x*` of `x ∈ L`, given by `x*(y) = ⟪x, y⟫`. -/
def dualOneForm (x : L) : L [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ L ℝ (0 : Fin 1)
    (InnerProductSpace.toDual ℝ L x)

@[simp, grind =]
theorem dualOneForm_apply (x : L) (v : Fin 1 → L) : dualOneForm x v = ⟪x, v 0⟫ := rfl

/-- Metric dual `1`-form matches `alternatingFormEquiv L 1 (exteriorPower.ιMulti ℝ 1 ![x])`. -/
theorem dualOneForm_eq_alternatingFormEquiv (x : L) :
    dualOneForm x = TauCeti.alternatingFormEquiv L 1 (exteriorPower.ιMulti ℝ 1 ![x]) := by
  ext v
  rw [dualOneForm_apply, TauCeti.alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_one]
  rfl

/-- Left exterior multiplication `x* ∧ α` sending a `p`-form `α` to a `(p + 1)`-form. -/
def wedgeLeftForm (x : L) {p : ℕ} (α : L [⋀^Fin p]→L[ℝ] ℝ) : L [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
  TauCeti.alternatingFormEquiv L (p + 1)
    (ExteriorAlgebra.wedgeLeft x p ((TauCeti.alternatingFormEquiv L p).symm α))

/-- Definitional unfolding of `wedgeLeftForm`. -/
theorem wedgeLeftForm_def (x : L) {p : ℕ} (α : L [⋀^Fin p]→L[ℝ] ℝ) :
    wedgeLeftForm x α = TauCeti.alternatingFormEquiv L (p + 1)
      (ExteriorAlgebra.wedgeLeft x p ((TauCeti.alternatingFormEquiv L p).symm α)) := rfl

/-- Explicit alternating expansion of `x* ∧ α`. -/
theorem wedgeLeftForm_apply (x : L) {p : ℕ} (α : L [⋀^Fin p]→L[ℝ] ℝ) (v : Fin (p + 1) → L) :
    wedgeLeftForm x α v =
      ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) * ⟪x, v i⟫ * α (i.removeNth v) := by
  rw [wedgeLeftForm, TauCeti.alternatingFormEquiv_apply,
    TauCeti.inner_wedgeLeft_eq_inner_koszulDifferential, TauCeti.koszulDifferential_ιMulti,
    inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, TauCeti.inner_alternatingFormEquiv_symm_ιMulti]
  change ((-1 : ℝ) ^ (i : ℕ) * ⟪x, v i⟫) * α (i.removeNth v) = _
  ring

@[simp]
theorem wedgeLeftForm_add_right (x : L) {p : ℕ} (α β : L [⋀^Fin p]→L[ℝ] ℝ) :
    wedgeLeftForm x (α + β) = wedgeLeftForm x α + wedgeLeftForm x β := by
  simp only [wedgeLeftForm, map_add]

@[simp]
theorem wedgeLeftForm_smul_right (x : L) {p : ℕ} (c : ℝ) (α : L [⋀^Fin p]→L[ℝ] ℝ) :
    wedgeLeftForm x (c • α) = c • wedgeLeftForm x α := by
  simp only [wedgeLeftForm, map_smul]

@[simp]
theorem wedgeLeftForm_zero_right (x : L) {p : ℕ} :
    wedgeLeftForm x (0 : L [⋀^Fin p]→L[ℝ] ℝ) = 0 := by
  simp only [wedgeLeftForm, map_zero]

/-- On `1`-forms, `wedgeLeftForm x α` equals `⟪x, y⟫ α(z) - ⟪x, z⟫ α(y)`. -/
theorem wedgeLeftForm_one_apply (x : L) (α : L [⋀^Fin 1]→L[ℝ] ℝ) (y z : L) :
    wedgeLeftForm x α ![y, z] = ⟪x, y⟫ * α ![z] - ⟪x, z⟫ * α ![y] := by
  rw [wedgeLeftForm_apply, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth ![y, z] = ![z] := by ext i; fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth ![y, z] = ![y] := by ext i; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, h0, Fin.val_one, pow_one,
    neg_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1]
  ring

/-- The Levi-Civita operator `∇_x : L →ₗ[ℝ] L` as an explicit linear endomorphism. -/
def metricLeviCivitaEnd (x : L) : L →ₗ[ℝ] L where
  toFun y := LieAlgebra.metricLeviCivita x y
  map_add' := LieAlgebra.metricLeviCivita_add_right x
  map_smul' c y := LieAlgebra.metricLeviCivita_smul_right c x y

@[simp, grind =]
theorem metricLeviCivitaEnd_apply (x y : L) :
    metricLeviCivitaEnd x y = LieAlgebra.metricLeviCivita x y := rfl

theorem metricLeviCivitaEnd_add (x y : L) :
    metricLeviCivitaEnd (x + y) = metricLeviCivitaEnd x + metricLeviCivitaEnd y := by
  ext z; exact LieAlgebra.metricLeviCivita_add_left x y z

theorem metricLeviCivitaEnd_smul (c : ℝ) (x : L) :
    metricLeviCivitaEnd (c • x) = c • metricLeviCivitaEnd x := by
  ext z; exact LieAlgebra.metricLeviCivita_smul_left c x z

theorem inner_metricLeviCivitaEnd_skew (x y z : L) :
    ⟪metricLeviCivitaEnd x y, z⟫ = -⟪y, metricLeviCivitaEnd x z⟫ := by
  rw [metricLeviCivitaEnd_apply, metricLeviCivitaEnd_apply]
  linarith [LieAlgebra.inner_metricLeviCivita_add x y z]

/-- Every skew-symmetric endomorphism induces a skew-symmetric derivation `lieMap p A`
on `⋀^p V`. -/
private theorem inner_lieMap_skew {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {p : ℕ} {A : V →ₗ[ℝ] V} (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫)
    (a b : ⋀[ℝ]^p V) :
    ⟪exteriorPower.lieMap p A a, b⟫ = -⟪a, exteriorPower.lieMap p A b⟫ := by
  by_cases hp : p ≤ Module.finrank ℝ V
  · let n := Module.finrank ℝ V
    have : Fact (Module.finrank ℝ V = n) := ⟨rfl⟩
    let o : Orientation ℝ V (Fin n) := (stdOrthonormalBasis ℝ V).toBasis.orientation
    let l := n - p
    have hpl : p + l = Module.finrank ℝ V := by omega
    have htr : LinearMap.trace ℝ V A = 0 := by
      let eb := stdOrthonormalBasis ℝ V
      rw [LinearMap.trace_eq_matrix_trace ℝ eb.toBasis A, Matrix.trace]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, eb.coe_toBasis_repr_apply,
        eb.repr_apply_apply, eb.coe_toBasis]
      have hself := hA (eb i) (eb i)
      rw [real_inner_comm] at hself; linarith
    have hsum := exteriorPower.wedgePairing_lieMap_add_wedgePairing_lieMap o.volumeEquiv hpl A
      a (o.hodgeStar hpl b)
    rw [htr, zero_mul, ← o.hodgeStar_lieMap hpl hA b,
      o.wedgePairing_hodgeStar hpl (exteriorPower.lieMap p A a) b,
      o.wedgePairing_hodgeStar hpl a (exteriorPower.lieMap p A b)] at hsum
    linarith
  · have hlt : Module.finrank ℝ V < p := Nat.lt_of_not_ge hp
    have hsub : ∀ x : ⋀[ℝ]^p V, x = 0 := fun x ↦ by
      have hzero : (LinearMap.id : ⋀[ℝ]^p V →ₗ[ℝ] ⋀[ℝ]^p V) = 0 := by
        refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
        change exteriorPower.ιMulti ℝ p v = 0
        have hdep : ¬LinearIndependent ℝ v := fun hli ↦ by
          have hle := hli.fintype_card_le_finrank
          rw [Fintype.card_fin] at hle; omega
        exact (exteriorPower.ιMulti ℝ p).map_linearDependent v hdep
      exact LinearMap.congr_fun hzero x
    rw [hsub a, map_zero, inner_zero_left, inner_zero_left, neg_zero]

/-- Algebraic Levi-Civita covariant derivative `∇_x η` of a left-invariant `p`-form `η`, defined
via `exteriorPower.lieMap p (metricLeviCivitaEnd x)` along `TauCeti.alternatingFormEquiv`. -/
def covariantDerivForm {p : ℕ} (x : L) (η : L [⋀^Fin p]→L[ℝ] ℝ) : L [⋀^Fin p]→L[ℝ] ℝ :=
  TauCeti.alternatingFormEquiv L p
    (exteriorPower.lieMap p (metricLeviCivitaEnd x) ((TauCeti.alternatingFormEquiv L p).symm η))

/-- Definitional unfolding of `covariantDerivForm`. -/
theorem covariantDerivForm_def {p : ℕ} (x : L) (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    covariantDerivForm x η = TauCeti.alternatingFormEquiv L p
      (exteriorPower.lieMap p (metricLeviCivitaEnd x)
        ((TauCeti.alternatingFormEquiv L p).symm η)) := rfl

/-- Evaluation formula `(∇_x η)(v) = -∑ i, η(update v i (∇_x (v i)))`. -/
@[simp, grind =]
theorem covariantDerivForm_apply {p : ℕ} (x : L) (η : L [⋀^Fin p]→L[ℝ] ℝ) (v : Fin p → L) :
    covariantDerivForm x η v =
      -∑ i : Fin p, η (Function.update v i (LieAlgebra.metricLeviCivita x (v i))) := by
  rw [covariantDerivForm, TauCeti.alternatingFormEquiv_apply,
    inner_lieMap_skew (inner_metricLeviCivitaEnd_skew x),
    exteriorPower.lieMap_apply_ιMulti, inner_sum]
  simp only [TauCeti.inner_alternatingFormEquiv_symm_ιMulti, metricLeviCivitaEnd_apply]

theorem covariantDerivForm_add_left {p : ℕ} (x y : L) (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    covariantDerivForm (x + y) η = covariantDerivForm x η + covariantDerivForm y η := by
  simp only [covariantDerivForm, metricLeviCivitaEnd_add, map_add, LinearMap.add_apply]

theorem covariantDerivForm_smul_left {p : ℕ} (c : ℝ) (x : L) (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    covariantDerivForm (c • x) η = c • covariantDerivForm x η := by
  simp only [covariantDerivForm, metricLeviCivitaEnd_smul, map_smul, LinearMap.smul_apply]

@[simp]
theorem covariantDerivForm_zero_left {p : ℕ} (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    covariantDerivForm (0 : L) η = 0 := by
  simpa only [zero_smul] using covariantDerivForm_smul_left (0 : ℝ) (0 : L) η

@[simp]
theorem covariantDerivForm_add_right {p : ℕ} (x : L) (η₁ η₂ : L [⋀^Fin p]→L[ℝ] ℝ) :
    covariantDerivForm x (η₁ + η₂) = covariantDerivForm x η₁ + covariantDerivForm x η₂ := by
  simp only [covariantDerivForm, map_add]

@[simp]
theorem covariantDerivForm_smul_right {p : ℕ} (x : L) (c : ℝ) (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    covariantDerivForm x (c • η) = c • covariantDerivForm x η := by
  simp only [covariantDerivForm, map_smul]

@[simp]
theorem covariantDerivForm_zero_right {p : ℕ} (x : L) :
    covariantDerivForm x (0 : L [⋀^Fin p]→L[ℝ] ℝ) = 0 := by
  simp only [covariantDerivForm, map_zero]

/-- Evaluation of `covariantDerivForm` on a `2`-form. -/
theorem covariantDerivForm_two_apply (x : L) (ω : L [⋀^Fin 2]→L[ℝ] ℝ) (y z : L) :
    covariantDerivForm x ω ![y, z] =
      -ω ![LieAlgebra.metricLeviCivita x y, z] - ω ![y, LieAlgebra.metricLeviCivita x z] := by
  rw [covariantDerivForm_apply, Fin.sum_univ_two]
  have h0 : Function.update ![y, z] (0 : Fin 2) (LieAlgebra.metricLeviCivita x y) =
      ![LieAlgebra.metricLeviCivita x y, z] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![y, z] (1 : Fin 2) (LieAlgebra.metricLeviCivita x z) =
      ![y, LieAlgebra.metricLeviCivita x z] := by ext i; fin_cases i <;> rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1]
  ring

/-- Left-invariant exterior derivative `dη` of a `p`-form: `∑ i, (e_i)* ∧ ∇_{e_i} η`. -/
def extDerivForm (p : ℕ) (η : L [⋀^Fin p]→L[ℝ] ℝ) : L [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
  let b := stdOrthonormalBasis ℝ L
  ∑ i, wedgeLeftForm (b i) (covariantDerivForm (b i) η)

private lemma covariantDerivForm_sum_left {ι : Type*} {p : ℕ} (s : Finset ι)
    (f : ι → L) (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    covariantDerivForm (∑ k ∈ s, f k) η = ∑ k ∈ s, covariantDerivForm (f k) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, covariantDerivForm_add_left, ih, Finset.sum_insert ha]

/-- Basis-independent formula `(dη)(v) = ∑ i, (-1)^i (∇_{v i} η)(i.removeNth v)`. -/
theorem extDerivForm_apply (p : ℕ) (η : L [⋀^Fin p]→L[ℝ] ℝ) (v : Fin (p + 1) → L) :
    extDerivForm p η v =
      ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) * covariantDerivForm (v i) η (i.removeNth v) := by
  let b := stdOrthonormalBasis ℝ L
  simp only [extDerivForm, ContinuousAlternatingMap.sum_apply, wedgeLeftForm_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrep : v j = ∑ k, ⟪b k, v j⟫ • b k := (b.sum_repr' (v j)).symm
  conv_rhs => rw [hrep, covariantDerivForm_sum_left]
  simp only [ContinuousAlternatingMap.sum_apply, covariantDerivForm_smul_left,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Expression of `extDerivForm` in any orthonormal basis `e`. -/
theorem extDerivForm_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ L) (p : ℕ)
    (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    extDerivForm p η = ∑ i, wedgeLeftForm (e i) (covariantDerivForm (e i) η) := by
  ext v
  rw [extDerivForm_apply]
  simp only [ContinuousAlternatingMap.sum_apply, wedgeLeftForm_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrep : v j = ∑ k, ⟪e k, v j⟫ • e k := (e.sum_repr' (v j)).symm
  conv_lhs => rw [hrep, covariantDerivForm_sum_left]
  simp only [ContinuousAlternatingMap.sum_apply, covariantDerivForm_smul_left,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

@[simp]
theorem extDerivForm_add (p : ℕ) (η₁ η₂ : L [⋀^Fin p]→L[ℝ] ℝ) :
    extDerivForm p (η₁ + η₂) = extDerivForm p η₁ + extDerivForm p η₂ := by
  ext v; simp only [extDerivForm_apply, covariantDerivForm_add_right,
    ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem extDerivForm_smul (p : ℕ) (c : ℝ) (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    extDerivForm p (c • η) = c • extDerivForm p η := by
  ext v
  simp only [extDerivForm_apply, covariantDerivForm_smul_right,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem extDerivForm_zero (p : ℕ) : extDerivForm p (0 : L [⋀^Fin p]→L[ℝ] ℝ) = 0 := by
  ext v; simp [extDerivForm_apply]

/-- Chevalley-Eilenberg formula for the exterior derivative of a left-invariant `2`-form:
`(dω)(x, y, z) = -ω([x, y], z) - ω([y, z], x) - ω([z, x], y)`. -/
theorem extDerivForm_two_apply (ω : L [⋀^Fin 2]→L[ℝ] ℝ) (x y z : L) :
    extDerivForm 2 ω ![x, y, z] = -ω ![⁅x, y⁆, z] - ω ![⁅y, z⁆, x] - ω ![⁅z, x⁆, y] := by
  rw [extDerivForm_apply, Fin.sum_univ_three]
  have h0 : (0 : Fin 3).removeNth ![x, y, z] = ![y, z] := by ext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth ![x, y, z] = ![x, z] := by ext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth ![x, y, z] = ![x, y] := by ext i; fin_cases i <;> rfl
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h0, h1, h2,
    covariantDerivForm_two_apply]
  have hskew : ∀ a b : L, ω ![a, b] = -ω ![b, a] := fun a b ↦ by
    have h := ω.map_perm ![b, a] (Equiv.swap (0 : Fin 2) 1)
    have hsw : ![b, a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b] := by
      ext i; fin_cases i <;> rfl
    rw [hsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h
    simpa using h
  have hlin1 : ∀ a b c : L, ω ![a - b, c] = ω ![a, c] - ω ![b, c] := fun a b c ↦ by
    have h := ω.map_update_sub ![a, c] (0 : Fin 2) a b
    have hu1 : Function.update ![a, c] 0 (a - b) = ![a - b, c] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![a, c] 0 a = ![a, c] := by ext i; fin_cases i <;> rfl
    have hu3 : Function.update ![a, c] 0 b = ![b, c] := by ext i; fin_cases i <;> rfl
    rw [hu1, hu2, hu3] at h; exact h
  rw [← LieAlgebra.metricLeviCivita_sub_swap x y, ← LieAlgebra.metricLeviCivita_sub_swap y z,
    ← LieAlgebra.metricLeviCivita_sub_swap z x, hlin1, hlin1, hlin1]
  rw [hskew y (LieAlgebra.metricLeviCivita x z), hskew x (LieAlgebra.metricLeviCivita y z),
    hskew x (LieAlgebra.metricLeviCivita z y)]
  ring

/-- Left-invariant codifferential `d*η` of a `(p + 1)`-form:
`(d*η)(v) = -∑ i, (∇_{e_i} η)(e_i, v)`. -/
def codiffSucc (p : ℕ) (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) : L [⋀^Fin p]→L[ℝ] ℝ :=
  -∑ i, (covariantDerivForm (stdOrthonormalBasis ℝ L i) η).curryLeft (stdOrthonormalBasis ℝ L i)

/-- Definitional unfolding of `codiffSucc`. -/
theorem codiffSucc_def (p : ℕ) (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    codiffSucc p η = -∑ i,
      (covariantDerivForm (stdOrthonormalBasis ℝ L i) η).curryLeft
        (stdOrthonormalBasis ℝ L i) := rfl

/-- Basis-independence of `codiffSucc`: `d*η = -∑ i, ι_{e_i} (∇_{e_i} η)` for any orthonormal
basis `e`. -/
theorem codiffSucc_eq_neg_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ L) (p : ℕ)
    (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    codiffSucc p η = -∑ i, (covariantDerivForm (e i) η).curryLeft (e i) := by
  let b := stdOrthonormalBasis ℝ L
  ext v
  simp only [codiffSucc, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  have hstep : ∀ (u : L),
      covariantDerivForm u η (Matrix.vecCons u v) =
        ∑ j, ∑ k, ⟪e j, u⟫ * ⟪e k, u⟫ * covariantDerivForm (e j) η (Matrix.vecCons (e k) v) := by
    intro u
    have hu : u = ∑ j, ⟪e j, u⟫ • e j := (e.sum_repr' u).symm
    conv_lhs => rw [hu, covariantDerivForm_sum_left]
    simp only [ContinuousAlternatingMap.sum_apply, covariantDerivForm_smul_left,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcons : Matrix.vecCons (∑ k, ⟪e k, u⟫ • e k) v =
        Function.update (Matrix.vecCons (0 : L) v) 0 (∑ k, ⟪e k, u⟫ • e k) := by
      ext m; refine Fin.cases ?_ ?_ m <;> simp
    rw [hcons]
    change ⟪e j, u⟫ * ((covariantDerivForm (e j) η).toAlternatingMap.toMultilinearMap
      (Function.update (Matrix.vecCons (0 : L) v) 0 (∑ k ∈ Finset.univ, ⟪e k, u⟫ • e k))) = _
    rw [MultilinearMap.map_update_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ⟪e j, u⟫ * covariantDerivForm (e j) η
      (Function.update (Matrix.vecCons (0 : L) v) 0 (⟪e k, u⟫ • e k)) = _
    rw [ContinuousAlternatingMap.map_update_smul, smul_eq_mul]
    have hcons' : Function.update (Matrix.vecCons (0 : L) v) 0 (e k) = Matrix.vecCons (e k) v := by
      ext m; refine Fin.cases ?_ ?_ m <;> simp
    rw [hcons']; ring
  change ∑ i, covariantDerivForm (b i) η (Matrix.vecCons (b i) v) = _
  simp_rw [hstep]
  rw [Finset.sum_comm]
  trans ∑ j, ∑ k, (∑ i, ⟪e j, b i⟫ * ⟪e k, b i⟫) *
      covariantDerivForm (e j) η (Matrix.vecCons (e k) v)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
  · classical
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hparseval : ∀ k, ∑ i, ⟪e j, b i⟫ * ⟪e k, b i⟫ = ⟪e j, e k⟫ := fun k ↦ by
      have h := b.sum_inner_mul_inner (e j) (e k)
      simpa only [real_inner_comm (b _)] using h
    simp_rw [hparseval, orthonormal_iff_ite.mp e.orthonormal]
    simp

@[simp]
theorem codiffSucc_add (p : ℕ) (η₁ η₂ : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    codiffSucc p (η₁ + η₂) = codiffSucc p η₁ + codiffSucc p η₂ := by
  ext v
  simp only [codiffSucc, covariantDerivForm_add_right, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.add_apply, Finset.sum_add_distrib, neg_add]

@[simp]
theorem codiffSucc_smul (p : ℕ) (c : ℝ) (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    codiffSucc p (c • η) = c • codiffSucc p η := by
  ext v
  simp only [codiffSucc, covariantDerivForm_smul_right, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg]

@[simp]
theorem codiffSucc_zero (p : ℕ) : codiffSucc p (0 : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) = 0 := by
  ext v; simp [codiffSucc]

/-- A left-invariant `p`-form is *closed* if `dη = 0`. -/
def IsClosedForm {p : ℕ} (η : L [⋀^Fin p]→L[ℝ] ℝ) : Prop :=
  extDerivForm p η = 0

@[simp, grind =]
theorem isClosedForm_iff {p : ℕ} (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    IsClosedForm η ↔ extDerivForm p η = 0 := Iff.rfl

/-- A left-invariant `(p + 1)`-form is *co-closed* if `d*η = 0`. -/
def IsCoclosedForm {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) : Prop :=
  codiffSucc p η = 0

@[simp, grind =]
theorem isCoclosedForm_iff {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    IsCoclosedForm η ↔ codiffSucc p η = 0 := Iff.rfl

/-- A left-invariant `(p + 1)`-form `η` on a finite-dimensional metric Lie algebra `L` is a
*conformal Killing-Yano* (CKY) form if for every `x ∈ L`,
`∇_x η = (1 / (p + 2)) ι_x(dη) - (1 / (dim L - p)) x* ∧ d*η` (equation `\label{ckyManifolds}`). -/
def IsCKYForm {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) : Prop :=
  ∀ x : L, covariantDerivForm x η =
    ((p + 2 : ℝ)⁻¹) • (extDerivForm (p + 1) η).curryLeft x -
      (((Module.finrank ℝ L : ℝ) - (p : ℝ))⁻¹) • wedgeLeftForm x (codiffSucc p η)

theorem isCKYForm_def {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    IsCKYForm η ↔ ∀ x : L, covariantDerivForm x η =
      ((p + 2 : ℝ)⁻¹) • (extDerivForm (p + 1) η).curryLeft x -
        (((Module.finrank ℝ L : ℝ) - (p : ℝ))⁻¹) • wedgeLeftForm x (codiffSucc p η) := Iff.rfl

/-- A *Killing-Yano* (KY) `(p + 1)`-form is a co-closed CKY `(p + 1)`-form. -/
def IsKYForm {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) : Prop :=
  IsCKYForm η ∧ IsCoclosedForm η

@[simp, grind =]
theorem isKYForm_iff {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    IsKYForm η ↔ IsCKYForm η ∧ IsCoclosedForm η := Iff.rfl

/-- A *$*$-Killing-Yano* (`*-KY`) `(p + 1)`-form is a closed CKY `(p + 1)`-form. -/
def IsStarKYForm {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) : Prop :=
  IsCKYForm η ∧ IsClosedForm η

@[simp, grind =]
theorem isStarKYForm_iff {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    IsStarKYForm η ↔ IsCKYForm η ∧ IsClosedForm η := Iff.rfl

end PForms

/-- Vector space `𝒞𝒦𝒴^{p+1}(L)` of left-invariant CKY `(p + 1)`-forms on `L`. -/
def ckyFormSubmodule (L : Type*) [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L] (p : ℕ) :
    Submodule ℝ (L [⋀^Fin (p + 1)]→L[ℝ] ℝ) where
  carrier := {η | IsCKYForm η}
  zero_mem' := fun x ↦ by simp [covariantDerivForm_zero_right, extDerivForm_zero, codiffSucc_zero]
  add_mem' := fun {η₁ η₂} h₁ h₂ x ↦ by
    rw [covariantDerivForm_add_right, h₁ x, h₂ x, extDerivForm_add, codiffSucc_add,
      wedgeLeftForm_add_right]
    ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      smul_eq_mul]
    ring
  smul_mem' := fun c {η} h x ↦ by
    rw [covariantDerivForm_smul_right, h x, extDerivForm_smul, codiffSucc_smul,
      wedgeLeftForm_smul_right]
    ext v; simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]
    ring

/-- Vector space `𝒦𝒴^{p+1}(L)` of left-invariant KY `(p + 1)`-forms on `L`. -/
def kyFormSubmodule (L : Type*) [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L] (p : ℕ) :
    Submodule ℝ (L [⋀^Fin (p + 1)]→L[ℝ] ℝ) where
  carrier := {η | IsKYForm η}
  zero_mem' := ⟨(ckyFormSubmodule L p).zero_mem, by simp⟩
  add_mem' := fun {η₁ η₂} h₁ h₂ ↦
    ⟨(ckyFormSubmodule L p).add_mem h₁.1 h₂.1, by
      rw [isCoclosedForm_iff, codiffSucc_add, (isCoclosedForm_iff η₁).mp h₁.2,
        (isCoclosedForm_iff η₂).mp h₂.2, add_zero]⟩
  smul_mem' := fun c {η} h ↦
    ⟨(ckyFormSubmodule L p).smul_mem c h.1, by
      rw [isCoclosedForm_iff, codiffSucc_smul, (isCoclosedForm_iff η).mp h.2, smul_zero]⟩

/-- Vector space `*𝒦𝒴^{p+1}(L)` of left-invariant `*-KY` `(p + 1)`-forms on `L`. -/
def starKyFormSubmodule (L : Type*) [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L] (p : ℕ) :
    Submodule ℝ (L [⋀^Fin (p + 1)]→L[ℝ] ℝ) where
  carrier := {η | IsStarKYForm η}
  zero_mem' := ⟨(ckyFormSubmodule L p).zero_mem, by simp⟩
  add_mem' := fun {η₁ η₂} h₁ h₂ ↦
    ⟨(ckyFormSubmodule L p).add_mem h₁.1 h₂.1, by
      rw [isClosedForm_iff, extDerivForm_add, (isClosedForm_iff η₁).mp h₁.2,
        (isClosedForm_iff η₂).mp h₂.2, add_zero]⟩
  smul_mem' := fun c {η} h ↦
    ⟨(ckyFormSubmodule L p).smul_mem c h.1, by
      rw [isClosedForm_iff, extDerivForm_smul, (isClosedForm_iff η).mp h.2, smul_zero]⟩

section PFormSubmoduleLemmas

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

@[simp, grind =]
theorem mem_ckyFormSubmodule_iff {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    η ∈ ckyFormSubmodule L p ↔ IsCKYForm η := Iff.rfl

@[simp, grind =]
theorem mem_kyFormSubmodule_iff {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    η ∈ kyFormSubmodule L p ↔ IsKYForm η := Iff.rfl

@[simp, grind =]
theorem mem_starKyFormSubmodule_iff {p : ℕ} (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    η ∈ starKyFormSubmodule L p ↔ IsStarKYForm η := Iff.rfl

theorem kyFormSubmodule_le_ckyFormSubmodule (p : ℕ) :
    kyFormSubmodule L p ≤ ckyFormSubmodule L p := fun _ h ↦ h.1

theorem starKyFormSubmodule_le_ckyFormSubmodule (p : ℕ) :
    starKyFormSubmodule L p ≤ ckyFormSubmodule L p := fun _ h ↦ h.1

end PFormSubmoduleLemmas

end Papers.arxiv_2012_11054
