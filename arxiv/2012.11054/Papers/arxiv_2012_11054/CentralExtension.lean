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

public import Papers.arxiv_2012_11054.GeneralStructure

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Central Extensions and the Andrada--Dotti Characterization

Formalizes the central-extension characterization of metric Lie algebras admitting a strict
conformal Killing-Yano (CKY) $2$-tensor with central associated vector $\xi \in \mathfrak{z}$
(Theorem `\label{teorema dotti-andrada}`), the Sasakian case when the parallel skew-symmetric
endomorphism is a complex structure (Remark 3.1), the parallelism of KY $2$-tensors in dimension
$4$ (`[ABM, Lemma 3.7]`), and endomorphism equivalence.

## Main declarations

* `Papers.arxiv_2012_11054.CentralExtLieAlgebra`: metric central extension
  $\mathfrak{h} \oplus_\mu \mathbb{R}\xi$ by a closed $2$-form $\mu$ with $\|\xi\| = r > 0$.
* `Papers.arxiv_2012_11054.centralExtEnd`,
  `Papers.arxiv_2012_11054.centralExtEnd_isCKYWith`,
  `Papers.arxiv_2012_11054.centralExtEnd_isSasakianStructure`,
  `Papers.arxiv_2012_11054.center_centralExtLieAlgebra_eq_span_xi`: forward direction, Sasakian
  bridge, and center uniqueness of Theorem 3.1.
* `Papers.arxiv_2012_11054.OrthoLieAlgebra`,
  `Papers.arxiv_2012_11054.orthoEnd_isKY`,
  `Papers.arxiv_2012_11054.centralExtEquivOfCenter`,
  `Papers.arxiv_2012_11054.center_eq_span_of_isCKYWith`: converse direction and center
  characterization of Theorem 3.1.
* `Papers.arxiv_2012_11054.IsKY.isParallelEnd_of_finrank_eq_four`: every KY $2$-tensor on a
  $4$-dimensional metric Lie algebra is parallel (`[ABM, Lemma 3.7]`).
* `Papers.arxiv_2012_11054.AreEquivalentEnds`,
  `Papers.arxiv_2012_11054.centralExt_isIsometricLieIsomorphic_iff_areEquivalentEnds`:
  equivalence of endomorphisms up to isometric Lie isomorphism.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 3:
  `CentralExtLieAlgebra`, `centralExtEnd_isCKYWith`, `centralExtEnd_isSasakianStructure`,
  `center_centralExtLieAlgebra_eq_span_xi`, `OrthoLieAlgebra`, `orthoEnd_isKY`,
  `centralExtEquivOfCenter`, `center_eq_span_of_isCKYWith`.
* Section 3 (`[ABM, Lemma 3.7]`): `IsKY.isParallelEnd_of_finrank_eq_four`.
* Section 3: `AreEquivalentEnds`, `centralExtEquiv_iff_areEquivalentEnds`,
  `centralExt_isIsometricLieIsomorphic_iff_areEquivalentEnds`.

## Formalization Notes

None.
-/

@[expose] public section

open Module TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 1. Metric Central Extensions by Closed $2$-Forms -/

section TwoFormHelpers

private lemma upd_fin2_0 {α : Type*} (a b c : α) : Function.update ![a, b] 0 c = ![c, b] := by
  ext i; fin_cases i <;> rfl

private lemma upd_fin2_1 {α : Type*} (a b c : α) : Function.update ![a, b] 1 c = ![a, c] := by
  ext i; fin_cases i <;> rfl

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]

theorem twoForm_swap (ω : H [⋀^Fin 2]→L[ℝ] ℝ) (x y : H) : ω ![x, y] = -ω ![y, x] := by
  have h := ω.map_perm ![y, x] (Equiv.swap (0 : Fin 2) 1)
  have hsw : ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x, y] := by ext i; fin_cases i <;> rfl
  rw [hsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h; simpa using h

theorem twoForm_add_left (ω : H [⋀^Fin 2]→L[ℝ] ℝ) (x₁ x₂ y : H) :
    ω ![x₁ + x₂, y] = ω ![x₁, y] + ω ![x₂, y] := by
  simpa only [upd_fin2_0] using ω.map_update_add ![x₁, y] 0 x₁ x₂

theorem twoForm_add_right (ω : H [⋀^Fin 2]→L[ℝ] ℝ) (x y₁ y₂ : H) :
    ω ![x, y₁ + y₂] = ω ![x, y₁] + ω ![x, y₂] := by
  simpa only [upd_fin2_1] using ω.map_update_add ![x, y₁] 1 y₁ y₂

theorem twoForm_smul_right (ω : H [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (x y : H) :
    ω ![x, c • y] = c * ω ![x, y] := by
  simpa only [upd_fin2_1, smul_eq_mul] using ω.map_update_smul ![x, y] 1 c y

theorem twoForm_self (ω : H [⋀^Fin 2]→L[ℝ] ℝ) (x : H) : ω ![x, x] = 0 :=
  ω.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

theorem twoForm_cocycle [FiniteDimensional ℝ H] {μ : H [⋀^Fin 2]→L[ℝ] ℝ} (hμ : IsClosedForm μ)
    (x y z : H) : μ ![x, ⁅y, z⁆] = μ ![⁅x, y⁆, z] + μ ![y, ⁅x, z⁆] := by
  have hc := DFunLike.congr_fun ((isClosedForm_iff μ).mp hμ) ![x, y, z]
  rw [extDerivForm_two_apply] at hc
  change -μ ![⁅x, y⁆, z] - μ ![⁅y, z⁆, x] - μ ![⁅z, x⁆, y] = 0 at hc
  have h1 : μ ![⁅y, z⁆, x] = -μ ![x, ⁅y, z⁆] := twoForm_swap μ _ _
  have h2 : μ ![⁅z, x⁆, y] = μ ![y, ⁅x, z⁆] := by
    rw [← lie_skew z x, twoForm_swap μ (-⁅x, z⁆) y]
    have hs := twoForm_smul_right μ (-1 : ℝ) y ⁅x, z⁆
    simp only [neg_smul, one_smul] at hs; linarith
  linarith

/-- The inverse of a bijective skew-symmetric endomorphism is skew-symmetric. -/
theorem IsSkewSymmetric.symm_linearEquiv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {S : V →ₗ[ℝ] V} (hS : IsSkewSymmetric S)
    (hbij : Function.Bijective S) :
    IsSkewSymmetric (LinearEquiv.ofBijective S hbij).symm.toLinearMap := fun x y ↦ by
  let eS := LinearEquiv.ofBijective S hbij; have h := hS (eS.symm x) (eS.symm y)
  have hx : S (eS.symm x) = x := eS.apply_symm_apply x
  have hy : S (eS.symm y) = y := eS.apply_symm_apply y
  rw [hx, hy] at h; change ⟪eS.symm x, y⟫ = -⟪x, eS.symm y⟫; linarith

end TwoFormHelpers

/-- The metric central extension `H ⊕_μ ℝξ` of a finite-dimensional real metric Lie algebra `H` by
a closed `2`-form `μ`, with `ξ = (0, 1)` orthogonal to `H` and `‖ξ‖ = r > 0`
(equation `\label{extensioncon mu}`). -/
def CentralExtLieAlgebra (H : Type*) [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    (_μ : H [⋀^Fin 2]→L[ℝ] ℝ) (_hμ : IsClosedForm _μ) (_r : ℝ) (_hr : 0 < _r) : Type _ :=
  H × ℝ

namespace CentralExtLieAlgebra

/-- `InnerProductSpace.Core` on `H × ℝ` with `⟪(x, a), (y, b)⟫ = ⟪x, y⟫ + r² a b`. -/
@[instance_reducible]
def extCore (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (hr : 0 < r) : InnerProductSpace.Core ℝ (H × ℝ) where
  inner u v := ⟪u.1, v.1⟫ + r ^ 2 * (u.2 * v.2)
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, real_inner_comm v.1 u.1, mul_comm v.2 u.2]
  re_inner_nonneg u :=
    add_nonneg real_inner_self_nonneg (mul_nonneg (sq_nonneg r) (mul_self_nonneg u.2))
  add_left u v w := by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring
  smul_left u v c := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, starRingEnd_apply, star_trivial,
      real_inner_smul_left]; ring
  definite u hu := by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg real_inner_self_nonneg
      (mul_nonneg (sq_nonneg r) (mul_self_nonneg u.2))).mp hu
    exact Prod.ext (inner_self_eq_zero.mp h1)
      (mul_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hr.ne')))

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
  [FiniteDimensional ℝ H] {μ : H [⋀^Fin 2]→L[ℝ] ℝ} {hμ : IsClosedForm μ} {r : ℝ} {hr : 0 < r}

/-- Underlying pair `(x, a) ∈ H × ℝ`. -/
def toProd (u : CentralExtLieAlgebra H μ hμ r hr) : H × ℝ := u

/-- Package `(x, a) ∈ H × ℝ` into `CentralExtLieAlgebra H μ hμ r hr`. -/
def ofProd (p : H × ℝ) : CentralExtLieAlgebra H μ hμ r hr := p

@[ext] theorem ext {u v : CentralExtLieAlgebra H μ hμ r hr}
    (h1 : u.toProd.1 = v.toProd.1) (h2 : u.toProd.2 = v.toProd.2) : u = v := Prod.ext h1 h2

@[simp] theorem toProd_ofProd (p : H × ℝ) :
    (ofProd p : CentralExtLieAlgebra H μ hμ r hr).toProd = p := rfl
@[simp] theorem ofProd_toProd (u : CentralExtLieAlgebra H μ hμ r hr) : ofProd u.toProd = u := rfl

instance instNormedLieRing : TauCeti.NormedLieRing (CentralExtLieAlgebra H μ hμ r hr) where
  toNormedAddCommGroup := (extCore H r hr).toNormedAddCommGroup
  bracket u v := (⁅u.1, v.1⁆, μ ![u.1, v.1])
  add_lie u v w := Prod.ext (add_lie u.1 v.1 w.1) (twoForm_add_left μ u.1 v.1 w.1)
  lie_add u v w := Prod.ext (lie_add u.1 v.1 w.1) (twoForm_add_right μ u.1 v.1 w.1)
  lie_self u := Prod.ext (lie_self u.1) (twoForm_self μ u.1)
  leibniz_lie u v w := Prod.ext (leibniz_lie u.1 v.1 w.1) (twoForm_cocycle hμ u.1 v.1 w.1)

instance instInnerProductLieAlgebra :
    LieAlgebra.InnerProductLieAlgebra ℝ (CentralExtLieAlgebra H μ hμ r hr) where
  toNormedSpace := (InnerProductSpace.ofCore (extCore H r hr).toCore).toNormedSpace
  toInner := (extCore H r hr).toInner
  norm_sq_eq_re_inner := (InnerProductSpace.ofCore (extCore H r hr).toCore).norm_sq_eq_re_inner
  conj_inner_symm := (extCore H r hr).conj_inner_symm
  add_left := (extCore H r hr).add_left
  smul_left := (extCore H r hr).smul_left
  lie_smul c u v := Prod.ext (lie_smul c u.1 v.1) (twoForm_smul_right μ c u.1 v.1)

@[simp] theorem zero_fst : (0 : CentralExtLieAlgebra H μ hμ r hr).toProd.1 = 0 := rfl
@[simp] theorem zero_snd : (0 : CentralExtLieAlgebra H μ hμ r hr).toProd.2 = 0 := rfl
@[simp] theorem neg_fst (u : CentralExtLieAlgebra H μ hμ r hr) :
    (-u).toProd.1 = -u.toProd.1 := rfl
@[simp] theorem neg_snd (u : CentralExtLieAlgebra H μ hμ r hr) :
    (-u).toProd.2 = -u.toProd.2 := rfl
@[simp] theorem add_fst (u v : CentralExtLieAlgebra H μ hμ r hr) :
    (u + v).toProd.1 = u.toProd.1 + v.toProd.1 := rfl
@[simp] theorem add_snd (u v : CentralExtLieAlgebra H μ hμ r hr) :
    (u + v).toProd.2 = u.toProd.2 + v.toProd.2 := rfl
@[simp] theorem sub_fst (u v : CentralExtLieAlgebra H μ hμ r hr) :
    (u - v).toProd.1 = u.toProd.1 - v.toProd.1 := rfl
@[simp] theorem sub_snd (u v : CentralExtLieAlgebra H μ hμ r hr) :
    (u - v).toProd.2 = u.toProd.2 - v.toProd.2 := rfl
@[simp] theorem smul_fst (c : ℝ) (u : CentralExtLieAlgebra H μ hμ r hr) :
    (c • u).toProd.1 = c • u.toProd.1 := rfl
@[simp] theorem smul_snd (c : ℝ) (u : CentralExtLieAlgebra H μ hμ r hr) :
    (c • u).toProd.2 = c * u.toProd.2 := rfl
@[simp] theorem bracket_fst (u v : CentralExtLieAlgebra H μ hμ r hr) :
    ⁅u, v⁆.toProd.1 = ⁅u.toProd.1, v.toProd.1⁆ := rfl
@[simp] theorem bracket_snd (u v : CentralExtLieAlgebra H μ hμ r hr) :
    ⁅u, v⁆.toProd.2 = μ ![u.toProd.1, v.toProd.1] := rfl
@[simp] theorem inner_eq (u v : CentralExtLieAlgebra H μ hμ r hr) :
    ⟪u, v⟫ = ⟪u.toProd.1, v.toProd.1⟫ + r ^ 2 * (u.toProd.2 * v.toProd.2) := rfl

/-- Linear equivalence `CentralExtLieAlgebra H μ hμ r hr ≃ₗ[ℝ] H × ℝ`. -/
def toProdEquiv : CentralExtLieAlgebra H μ hμ r hr ≃ₗ[ℝ] H × ℝ where
  toFun := toProd; invFun := ofProd; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (CentralExtLieAlgebra H μ hμ r hr) :=
  toProdEquiv.symm.finiteDimensional

@[simp] theorem finrank :
    Module.finrank ℝ (CentralExtLieAlgebra H μ hμ r hr) = Module.finrank ℝ H + 1 := by
  rw [toProdEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The central generator `ξ = (0, 1)` of `CentralExtLieAlgebra H μ hμ r hr`. -/
def xi : CentralExtLieAlgebra H μ hμ r hr := ofProd (0, 1)

/-- Canonical isometric inclusion `H → CentralExtLieAlgebra H μ hμ r hr`. -/
def incl (x : H) : CentralExtLieAlgebra H μ hμ r hr := ofProd (x, 0)

@[simp] theorem xi_fst : (xi (H := H) (μ := μ) (hμ := hμ) (r := r) (hr := hr)).toProd.1 = 0 := rfl
@[simp] theorem xi_snd : (xi (H := H) (μ := μ) (hμ := hμ) (r := r) (hr := hr)).toProd.2 = 1 := rfl
@[simp] theorem incl_fst (x : H) :
    (incl (μ := μ) (hμ := hμ) (r := r) (hr := hr) x).toProd.1 = x := rfl
@[simp] theorem incl_snd (x : H) :
    (incl (μ := μ) (hμ := hμ) (r := r) (hr := hr) x).toProd.2 = 0 := rfl
@[simp] theorem incl_add (x y : H) :
    (incl (μ := μ) (hμ := hμ) (r := r) (hr := hr) (x + y)) = incl x + incl y := by ext <;> simp
@[simp] theorem incl_smul (c : ℝ) (x : H) :
    (incl (μ := μ) (hμ := hμ) (r := r) (hr := hr) (c • x)) = c • incl x := by ext <;> simp

theorem xi_ne_zero : (xi (H := H) (μ := μ) (hμ := hμ) (r := r) (hr := hr)) ≠ 0 := fun h ↦ by
  have := congrArg (fun u ↦ u.toProd.2) h; norm_num at this

theorem norm_xi : ‖(xi (H := H) (μ := μ) (hμ := hμ) (r := r) (hr := hr))‖ = r := by
  have hsq : ‖(xi (H := H) (μ := μ) (hμ := hμ) (r := r) (hr := hr))‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]; simp
  nlinarith [norm_nonneg (xi (H := H) (μ := μ) (hμ := hμ) (r := r) (hr := hr)), hr]

theorem xi_mem_center :
    (xi (H := H) (μ := μ) (hμ := hμ) (r := r) (hr := hr)) ∈
      LieAlgebra.center ℝ (CentralExtLieAlgebra H μ hμ r hr) := by
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]; intro u; ext
  · simp [lie_zero]
  · change μ ![u.toProd.1, 0] = 0; simpa using twoForm_smul_right μ 0 u.toProd.1 0

/-- Explicit Levi-Civita connection formula on a metric central extension `H ⊕_μ ℝξ`. -/
theorem metricLeviCivita_eq (u v : CentralExtLieAlgebra H μ hμ r hr) :
    LieAlgebra.metricLeviCivita u v =
      ofProd (LieAlgebra.metricLeviCivita u.toProd.1 v.toProd.1 -
          (r ^ 2 / 2) • (u.toProd.2 • endOfTwoForm μ v.toProd.1 +
            v.toProd.2 • endOfTwoForm μ u.toProd.1),
        (1 / 2 : ℝ) * μ ![u.toProd.1, v.toProd.1]) := by
  symm; rw [LieAlgebra.eq_metricLeviCivita_iff]; intro w
  simp only [inner_eq, toProd_ofProd, bracket_fst, bracket_snd, inner_sub_left,
    real_inner_smul_left, inner_add_left, inner_endOfTwoForm]
  have hH := LieAlgebra.two_mul_inner_metricLeviCivita u.toProd.1 v.toProd.1 w.toProd.1
  rw [twoForm_swap μ w.toProd.1 u.toProd.1]; linarith

end CentralExtLieAlgebra

/-! ### 2. Andrada--Dotti Characterization (Theorem 3.1) -/

section AndradaDottiForward

open CentralExtLieAlgebra (ofProd toProd incl xi)

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
  [FiniteDimensional ℝ H]

/-- The endomorphism `T` of `CentralExtLieAlgebra H μ hμ r hr` extending `S : H →ₗ[ℝ] H` by
`T ξ = 0`. -/
def centralExtEnd {μ : H [⋀^Fin 2]→L[ℝ] ℝ} {hμ : IsClosedForm μ} {r : ℝ} {hr : 0 < r}
    (S : H →ₗ[ℝ] H) :
    CentralExtLieAlgebra H μ hμ r hr →ₗ[ℝ] CentralExtLieAlgebra H μ hμ r hr where
  toFun u := ofProd (S u.toProd.1, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem centralExtEnd_fst {μ : H [⋀^Fin 2]→L[ℝ] ℝ} {hμ : IsClosedForm μ} {r : ℝ}
    {hr : 0 < r} (S : H →ₗ[ℝ] H) (u : CentralExtLieAlgebra H μ hμ r hr) :
    (centralExtEnd (μ := μ) (hμ := hμ) (r := r) (hr := hr) S u).toProd.1 = S u.toProd.1 := rfl
@[simp] theorem centralExtEnd_snd {μ : H [⋀^Fin 2]→L[ℝ] ℝ} {hμ : IsClosedForm μ} {r : ℝ}
    {hr : 0 < r} (S : H →ₗ[ℝ] H) (u : CentralExtLieAlgebra H μ hμ r hr) :
    (centralExtEnd (μ := μ) (hμ := hμ) (r := r) (hr := hr) S u).toProd.2 = 0 := rfl

/-- The `2`-form `μ_S(x, y) = -2⟪S⁻¹ x, y⟫` associated to an invertible skew-symmetric endomorphism
`S` on `H`. -/
def centralExtTwoForm (S : H →ₗ[ℝ] H) (hS : IsSkewSymmetric S) (hbij : Function.Bijective S) :
    H [⋀^Fin 2]→L[ℝ] ℝ :=
  twoFormOfEnd ((-2 : ℝ) • (LinearEquiv.ofBijective S hbij).symm.toLinearMap)
    ((hS.symm_linearEquiv hbij).smul (-2))

@[simp] theorem centralExtTwoForm_apply (S : H →ₗ[ℝ] H) (hS : IsSkewSymmetric S)
    (hbij : Function.Bijective S) (x y : H) :
    centralExtTwoForm S hS hbij ![x, y] = -2 * ⟪(LinearEquiv.ofBijective S hbij).symm x, y⟫ := by
  simp [centralExtTwoForm, real_inner_smul_left]

/-- **Theorem 3.1 (forward direction)**: if `S` is an invertible
KY tensor on `H` such that `μ(x, y) = -2⟪S⁻¹ x, y⟫` is closed, then the extension `T` with
`T|_H = S` and `T ξ = 0` is a strict CKY tensor on `H ⊕_μ ℝξ` with associated vector `ξ`. -/
theorem centralExtEnd_isCKYWith {S : H →ₗ[ℝ] H} (hSK : IsKY S) (hbij : Function.Bijective S)
    (hμ : IsClosedForm (centralExtTwoForm S hSK.1 hbij)) {r : ℝ} (hr : 0 < r) :
    IsCKYWith
      (centralExtEnd (μ := centralExtTwoForm S hSK.1 hbij) (hμ := hμ) (r := r) (hr := hr) S)
      (xi (H := H) (μ := centralExtTwoForm S hSK.1 hbij) (hμ := hμ) (r := r) (hr := hr)) := by
  let eS := LinearEquiv.ofBijective S hbij; let μ := centralExtTwoForm S hSK.1 hbij
  have hend : endOfTwoForm μ = (-2 : ℝ) • eS.symm.toLinearMap := endOfTwoForm_twoFormOfEnd _ _
  have h1 : ∀ x : H, eS.symm (S x) = x := eS.symm_apply_apply
  have h2 : ∀ x : H, S (eS.symm x) = x := eS.apply_symm_apply
  have hcov : ∀ u v : CentralExtLieAlgebra H μ hμ r hr,
      covariantDerivEnd u (centralExtEnd (μ := μ) (hμ := hμ) (r := r) (hr := hr) S) v =
        ofProd (covariantDerivEnd u.toProd.1 S v.toProd.1 - (r ^ 2 * v.toProd.2) • u.toProd.1,
          ⟪u.toProd.1, v.toProd.1⟫) := fun u v ↦ by
    ext
    · simp only [covariantDerivEnd_apply, CentralExtLieAlgebra.sub_fst,
        CentralExtLieAlgebra.metricLeviCivita_eq, CentralExtLieAlgebra.toProd_ofProd,
        centralExtEnd_fst, centralExtEnd_snd, hend, LinearMap.smul_apply,
        LinearEquiv.coe_toLinearMap, zero_smul, add_zero, map_sub, map_smul, map_add, h1, h2]
      module
    · simp only [covariantDerivEnd_apply, CentralExtLieAlgebra.sub_snd,
        CentralExtLieAlgebra.metricLeviCivita_eq, CentralExtLieAlgebra.toProd_ofProd,
        centralExtEnd_fst, centralExtEnd_snd, sub_zero, μ, centralExtTwoForm_apply]
      have hsk := hSK.1 (eS.symm u.toProd.1) v.toProd.1; rw [h2] at hsk
      change 1 / 2 * (-2 * ⟪eS.symm u.toProd.1, S v.toProd.1⟫) = ⟪u.toProd.1, v.toProd.1⟫; linarith
  refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · simp only [CentralExtLieAlgebra.inner_eq, centralExtEnd_fst, centralExtEnd_snd]
    have := hSK.1 u.toProd.1 v.toProd.1; ring_nf; linarith
  · rw [hcov u v, hcov v u]
    simp only [CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.toProd_ofProd,
      CentralExtLieAlgebra.xi_fst, CentralExtLieAlgebra.xi_snd, inner_sub_left,
      real_inner_smul_left, inner_zero_left, zero_add, one_mul]
    have hky := hSK.2 u.toProd.1 v.toProd.1 w.toProd.1
    simp only [inner_zero_left, mul_zero, sub_self] at hky
    rw [real_inner_comm v.toProd.1 u.toProd.1]; linarith

/-- **Theorem 3.1 (center uniqueness)**: for `μ = -2⟪S⁻¹·, ·⟫`
with `S` bijective skew-symmetric, the center of `H ⊕_μ ℝξ` is precisely `ℝ ∙ ξ`. -/
theorem center_centralExtLieAlgebra_eq_span_xi {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S)
    (hbij : Function.Bijective S)
    (hμ : IsClosedForm (centralExtTwoForm S hS hbij)) {r : ℝ} (hr : 0 < r) :
    (LieAlgebra.center ℝ
      (CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr)).toSubmodule = ℝ ∙ xi := by
  let eS := LinearEquiv.ofBijective S hbij
  refine le_antisymm (fun u hu ↦ ?_) ?_
  · rw [LieSubmodule.mem_toSubmodule, LieAlgebra.center, LieModule.mem_maxTrivSubmodule] at hu
    have h0 : u.toProd.1 = 0 := by
      have hinv0 : eS.symm u.toProd.1 = 0 := ext_inner_right ℝ fun y ↦ by
        rw [inner_zero_left]
        have hbr := congrArg (fun z ↦ z.toProd.2) (hu (incl y))
        simp only [CentralExtLieAlgebra.bracket_snd, CentralExtLieAlgebra.incl_fst,
          CentralExtLieAlgebra.zero_snd, centralExtTwoForm_apply] at hbr
        have hsk := (hS.symm_linearEquiv hbij) y u.toProd.1
        change ⟪eS.symm y, u.toProd.1⟫ = -⟪y, eS.symm u.toProd.1⟫ at hsk
        rw [real_inner_comm] at *; linarith
      exact eS.symm.injective (hinv0.trans (map_zero _).symm)
    rw [show u = u.toProd.2 • xi by ext <;> simp [h0]]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule]
    exact CentralExtLieAlgebra.xi_mem_center

end AndradaDottiForward

/-! ### 3. Theorem 3.1 (Converse): Orthogonal Complement Metric Lie Algebra `OrthoLieAlgebra` -/

/-- Orthogonal complement `(ℝ ∙ ξ)ᗮ` viewed as a metric Lie algebra with bracket
`⁅x, y⁆_H = pr_{ξᗮ} ⁅x, y⁆` and the induced subspace inner product, when `ξ` is central and
nonzero. -/
def OrthoLieAlgebra (L : Type*) [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L]
    (ξ : L) (_hξ : ξ ≠ 0) (_hz : ξ ∈ LieAlgebra.center ℝ L) : Type _ :=
  (ℝ ∙ ξ)ᗮ

namespace OrthoLieAlgebra

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  {ξ : L} {hξ : ξ ≠ 0} {hz : ξ ∈ LieAlgebra.center ℝ L}

/-- Underlying subtype element in `(ℝ ∙ ξ)ᗮ`. -/
def toSub (x : OrthoLieAlgebra L ξ hξ hz) : (ℝ ∙ ξ)ᗮ := x

/-- Package an element of `(ℝ ∙ ξ)ᗮ` into `OrthoLieAlgebra L ξ hξ hz`. -/
def ofSub (x : (ℝ ∙ ξ)ᗮ) : OrthoLieAlgebra L ξ hξ hz := x

@[ext] theorem ext {x y : OrthoLieAlgebra L ξ hξ hz} (h : (x.toSub : L) = y.toSub) : x = y :=
  Subtype.ext h

@[simp] theorem toSub_ofSub (x : (ℝ ∙ ξ)ᗮ) : (ofSub x : OrthoLieAlgebra L ξ hξ hz).toSub = x := rfl
@[simp] theorem ofSub_toSub (x : OrthoLieAlgebra L ξ hξ hz) : ofSub x.toSub = x := rfl

private lemma starProjection_lie_eq (ξ x y : L) :
    (ℝ ∙ ξ)ᗮ.starProjection ⁅x, y⁆ = ⁅x, y⁆ - (⟪⁅x, y⁆, ξ⟫ / ‖ξ‖ ^ 2) • ξ := by
  simp [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    real_inner_comm ξ]

private lemma lie_starProjection_left (hz : ξ ∈ LieAlgebra.center ℝ L) (x y : L) :
    ⁅(ℝ ∙ ξ)ᗮ.starProjection x, y⁆ = ⁅x, y⁆ := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.starProjection_apply_mem (ℝ ∙ ξ) x)
  have hcx : ⁅(ℝ ∙ ξ).starProjection x, y⁆ = 0 := by
    rw [← hc, smul_lie, ← lie_skew ξ y,
      (LieModule.mem_maxTrivSubmodule ℝ L L ξ).mp hz y, neg_zero, smul_zero]
  rw [Submodule.starProjection_orthogonal_val, sub_lie, hcx, sub_zero]

private lemma lie_starProjection_right (hz : ξ ∈ LieAlgebra.center ℝ L) (x y : L) :
    ⁅x, (ℝ ∙ ξ)ᗮ.starProjection y⁆ = ⁅x, y⁆ := by
  rw [← lie_skew, lie_starProjection_left hz, lie_skew]

theorem ortho_split (ξ w : L) :
    w = (ℝ ∙ ξ)ᗮ.starProjection w + (⟪w, ξ⟫ / ‖ξ‖ ^ 2) • ξ := by
  conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ ξ) w]
  rw [Submodule.starProjection_singleton, real_inner_comm ξ w, add_comm]; rfl

instance instNormedLieRing : TauCeti.NormedLieRing (OrthoLieAlgebra L ξ hξ hz) where
  toNormedAddCommGroup := inferInstanceAs (NormedAddCommGroup (ℝ ∙ ξ)ᗮ)
  bracket x y := ofSub ((ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto ⁅(x.toSub : L), (y.toSub : L)⁆)
  add_lie x y z := ext <| by
    change (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L) + (y.toSub : L), (z.toSub : L)⁆ =
      (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), (z.toSub : L)⁆ +
      (ℝ ∙ ξ)ᗮ.starProjection ⁅(y.toSub : L), (z.toSub : L)⁆; rw [add_lie, map_add]
  lie_add x y z := ext <| by
    change (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), (y.toSub : L) + (z.toSub : L)⁆ =
      (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), (y.toSub : L)⁆ +
      (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), (z.toSub : L)⁆; rw [lie_add, map_add]
  lie_self x := ext <| by
    change (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), (x.toSub : L)⁆ = 0; rw [lie_self, map_zero]
  leibniz_lie x y z := ext <| by
    change (ℝ ∙ ξ)ᗮ.starProjection
        ⁅(x.toSub : L), (ℝ ∙ ξ)ᗮ.starProjection ⁅(y.toSub : L), (z.toSub : L)⁆⁆ =
      (ℝ ∙ ξ)ᗮ.starProjection
        ⁅(ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), (y.toSub : L)⁆, (z.toSub : L)⁆ +
      (ℝ ∙ ξ)ᗮ.starProjection
        ⁅(y.toSub : L), (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), (z.toSub : L)⁆⁆
    rw [lie_starProjection_right hz, lie_starProjection_left hz,
      lie_starProjection_right hz, ← map_add, leibniz_lie]

instance instInnerProductLieAlgebra :
    LieAlgebra.InnerProductLieAlgebra ℝ (OrthoLieAlgebra L ξ hξ hz) where
  toNormedSpace := inferInstanceAs (NormedSpace ℝ (ℝ ∙ ξ)ᗮ)
  toInner := inferInstanceAs (Inner ℝ (ℝ ∙ ξ)ᗮ)
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner x.toSub
  conj_inner_symm x y := inner_conj_symm x.toSub y.toSub
  add_left x y z := inner_add_left x.toSub y.toSub z.toSub
  smul_left x y c := inner_smul_left x.toSub y.toSub c
  lie_smul c x y := ext <| by
    change (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), c • (y.toSub : L)⁆ =
      c • (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), (y.toSub : L)⁆; rw [lie_smul, map_smul]

/-- Linear equivalence with `(ℝ ∙ ξ)ᗮ`. -/
def toSubEquiv : OrthoLieAlgebra L ξ hξ hz ≃ₗ[ℝ] (ℝ ∙ ξ)ᗮ := LinearEquiv.refl ℝ (ℝ ∙ ξ)ᗮ

instance instFiniteDimensional [FiniteDimensional ℝ L] :
    FiniteDimensional ℝ (OrthoLieAlgebra L ξ hξ hz) :=
  inferInstanceAs (FiniteDimensional ℝ (ℝ ∙ ξ)ᗮ)

@[simp] theorem coe_zero : ((0 : OrthoLieAlgebra L ξ hξ hz).toSub : L) = 0 := rfl
@[simp] theorem coe_add (x y : OrthoLieAlgebra L ξ hξ hz) :
    ((x + y).toSub : L) = (x.toSub : L) + (y.toSub : L) := rfl
@[simp] theorem coe_sub (x y : OrthoLieAlgebra L ξ hξ hz) :
    ((x - y).toSub : L) = (x.toSub : L) - (y.toSub : L) := rfl
@[simp] theorem coe_neg (x : OrthoLieAlgebra L ξ hξ hz) : ((-x).toSub : L) = -(x.toSub : L) := rfl
@[simp] theorem coe_smul (c : ℝ) (x : OrthoLieAlgebra L ξ hξ hz) :
    ((c • x).toSub : L) = c • (x.toSub : L) := rfl
@[simp] theorem inner_eq (x y : OrthoLieAlgebra L ξ hξ hz) :
    ⟪x, y⟫ = ⟪(x.toSub : L), (y.toSub : L)⟫ := rfl
@[simp] theorem coe_bracket (x y : OrthoLieAlgebra L ξ hξ hz) :
    ((⁅x, y⁆ : OrthoLieAlgebra L ξ hξ hz).toSub : L) =
      (ℝ ∙ ξ)ᗮ.starProjection ⁅(x.toSub : L), (y.toSub : L)⁆ := rfl

theorem coe_mem_orthogonal (x : OrthoLieAlgebra L ξ hξ hz) : (x.toSub : L) ∈ (ℝ ∙ ξ)ᗮ := x.toSub.2

theorem inner_xi (x : OrthoLieAlgebra L ξ hξ hz) : ⟪(x.toSub : L), ξ⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.toSub.2

theorem bracket_eq_add_smul (x y : OrthoLieAlgebra L ξ hξ hz) :
    ⁅(x.toSub : L), (y.toSub : L)⁆ =
      ((⁅x, y⁆ : OrthoLieAlgebra L ξ hξ hz).toSub : L) +
        (⟪⁅(x.toSub : L), (y.toSub : L)⁆, ξ⟫ / ‖ξ‖ ^ 2) • ξ := by
  rw [coe_bracket, starProjection_lie_eq]; abel

theorem inner_bracket_eq (x y z : OrthoLieAlgebra L ξ hξ hz) :
    ⟪((⁅x, y⁆ : OrthoLieAlgebra L ξ hξ hz).toSub : L), (z.toSub : L)⟫ =
      ⟪⁅(x.toSub : L), (y.toSub : L)⁆, (z.toSub : L)⟫ := by
  have hz' : ⟪ξ, (z.toSub : L)⟫ = 0 := by rw [real_inner_comm]; exact z.inner_xi
  rw [coe_bracket, starProjection_lie_eq, inner_sub_left, real_inner_smul_left, hz',
    mul_zero, sub_zero]

variable [FiniteDimensional ℝ L] in
theorem finrank_succ : Module.finrank ℝ (OrthoLieAlgebra L ξ hξ hz) + 1 = Module.finrank ℝ L := by
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
  rwa [finrank_span_singleton hξ, add_comm] at hadd

/-- Levi-Civita connection in `OrthoLieAlgebra L ξ hξ hz` is the orthogonal projection of the
Levi-Civita connection in `L`. -/
theorem coe_metricLeviCivita [FiniteDimensional ℝ L] (x y : OrthoLieAlgebra L ξ hξ hz) :
    ((LieAlgebra.metricLeviCivita x y).toSub : L) =
      (ℝ ∙ ξ)ᗮ.starProjection (LieAlgebra.metricLeviCivita (x.toSub : L) (y.toSub : L)) := by
  have hm := Submodule.starProjection_apply_mem (ℝ ∙ ξ)ᗮ
    (LieAlgebra.metricLeviCivita (x.toSub : L) (y.toSub : L))
  let w : OrthoLieAlgebra L ξ hξ hz := ofSub ⟨_, hm⟩
  have hw : w = LieAlgebra.metricLeviCivita x y := by
    rw [LieAlgebra.eq_metricLeviCivita_iff]; intro z; simp only [inner_eq]
    have hproj : ⟪(w.toSub : L), (z.toSub : L)⟫ =
        ⟪LieAlgebra.metricLeviCivita (x.toSub : L) (y.toSub : L), (z.toSub : L)⟫ := by
      change ⟪(ℝ ∙ ξ)ᗮ.starProjection
          (LieAlgebra.metricLeviCivita (x.toSub : L) (y.toSub : L)), (z.toSub : L)⟫ = _
      rw [Submodule.starProjection_apply]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z.toSub _
    rw [hproj, LieAlgebra.two_mul_inner_metricLeviCivita, inner_bracket_eq,
      inner_bracket_eq, inner_bracket_eq]
  exact congrArg (fun u : OrthoLieAlgebra L ξ hξ hz ↦ (u.toSub : L)) hw.symm

end OrthoLieAlgebra

section AndradaDottiConverse

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- Restriction `S = T|_H` of a CKY tensor `(T, ξ)` to `OrthoLieAlgebra L ξ hξ hz`. -/
def orthoEnd {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) :
    OrthoLieAlgebra L ξ hξ hz →ₗ[ℝ] OrthoLieAlgebra L ξ hξ hz :=
  T.restrict hT.mapsTo_orthogonal

@[simp] theorem coe_orthoEnd {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) (x : OrthoLieAlgebra L ξ hξ hz) :
    ((orthoEnd hT hξ hz x).toSub : L) = T (x.toSub : L) := rfl

theorem orthoEnd_isSkewSymmetric {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) : IsSkewSymmetric (orthoEnd hT hξ hz) := fun x y ↦ by
  simp only [OrthoLieAlgebra.inner_eq, coe_orthoEnd]; exact hT.1 (x.toSub : L) (y.toSub : L)

theorem orthoEnd_bijective {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) : Function.Bijective (orthoEnd hT hξ hz) :=
  (hT.restrictOrthogonalEquiv hξ).bijective

theorem orthoEnd_isKY {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) : IsKY (orthoEnd hT hξ hz) := by
  refine ⟨orthoEnd_isSkewSymmetric hT hξ hz, fun x y z ↦ ?_⟩
  simp only [inner_zero_left, mul_zero, sub_self]
  have hcov : ∀ u v : OrthoLieAlgebra L ξ hξ hz,
      ⟪covariantDerivEnd u (orthoEnd hT hξ hz) v, z⟫ =
        ⟪covariantDerivEnd (u.toSub : L) T (v.toSub : L), (z.toSub : L)⟫ := fun u v ↦ by
    rw [covariantDerivEnd_apply, OrthoLieAlgebra.inner_eq, OrthoLieAlgebra.coe_sub,
      OrthoLieAlgebra.coe_metricLeviCivita, coe_orthoEnd, coe_orthoEnd,
      OrthoLieAlgebra.coe_metricLeviCivita]
    have h1 : ⟪(ℝ ∙ ξ)ᗮ.starProjection
          (LieAlgebra.metricLeviCivita (u.toSub : L) (T (v.toSub : L))), (z.toSub : L)⟫ =
        ⟪LieAlgebra.metricLeviCivita (u.toSub : L) (T (v.toSub : L)), (z.toSub : L)⟫ := by
      rw [Submodule.starProjection_apply]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z.toSub _
    have h2 : ⟪T ((ℝ ∙ ξ)ᗮ.starProjection
          (LieAlgebra.metricLeviCivita (u.toSub : L) (v.toSub : L))), (z.toSub : L)⟫ =
        ⟪T (LieAlgebra.metricLeviCivita (u.toSub : L) (v.toSub : L)), (z.toSub : L)⟫ := by
      rw [hT.1 _ (z.toSub : L), hT.1 _ (z.toSub : L), Submodule.starProjection_apply]
      congr 1; exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
        ⟨T (z.toSub : L), hT.mapsTo_orthogonal _ z.coe_mem_orthogonal⟩ _
    rw [inner_sub_left, h1, h2, covariantDerivEnd_apply, inner_sub_left]
  rw [hcov x y, hcov y x]
  have hxy := hT.2 (x.toSub : L) (y.toSub : L) (z.toSub : L)
  have hx0 : ⟪ξ, (x.toSub : L)⟫ = 0 := by rw [real_inner_comm]; exact x.inner_xi
  have hy0 : ⟪ξ, (y.toSub : L)⟫ = 0 := by rw [real_inner_comm]; exact y.inner_xi
  have hz0 : ⟪ξ, (z.toSub : L)⟫ = 0 := by rw [real_inner_comm]; exact z.inner_xi
  rw [hx0, hy0, hz0] at hxy; simpa only [mul_zero, sub_self] using hxy

/-- The `2`-form `μ = -2⟪S⁻¹·, ·⟫` on `OrthoLieAlgebra L ξ hξ hz` agrees with
`‖ξ‖⁻² * ⟪⁅x, y⁆, ξ⟫`. -/
theorem orthoEnd_twoForm_eq_bracket_inner {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ)
    (hξ : ξ ≠ 0) (hz : ξ ∈ LieAlgebra.center ℝ L) (x y : OrthoLieAlgebra L ξ hξ hz) :
    centralExtTwoForm (orthoEnd hT hξ hz) (orthoEnd_isSkewSymmetric hT hξ hz)
        (orthoEnd_bijective hT hξ hz) ![x, y] =
      ⟪⁅(x.toSub : L), (y.toSub : L)⁆, ξ⟫ / ‖ξ‖ ^ 2 := by
  let S := orthoEnd hT hξ hz; let eS := LinearEquiv.ofBijective S (orthoEnd_bijective hT hξ hz)
  rw [centralExtTwoForm_apply]
  have h0 : ∀ w : L, ⟪T w, ξ⟫ = 0 := fun w ↦ by
    rw [hT.1 w ξ, hT.apply_eq_zero, inner_zero_right, neg_zero]
  have hzl : ∀ w : L, ⁅w, ξ⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℝ L L ξ).mp hz
  have hzr : ∀ w : L, ⁅ξ, w⁆ = 0 := fun w ↦ by rw [← lie_skew ξ w, hzl w, neg_zero]
  have hnabla_sym : ∀ u : OrthoLieAlgebra L ξ hξ hz,
      LieAlgebra.metricLeviCivita (u.toSub : L) ξ =
        LieAlgebra.metricLeviCivita ξ (u.toSub : L) := fun u ↦
    sub_eq_zero.mp (by rw [LieAlgebra.metricLeviCivita_sub_swap, hzl])
  have hkoszul : ∀ a b : L, 2 * ⟪LieAlgebra.metricLeviCivita a b, ξ⟫ = ⟪⁅a, b⁆, ξ⟫ := fun a b ↦ by
    have hk := LieAlgebra.two_mul_inner_metricLeviCivita a b ξ
    rw [hzl b, hzr a] at hk; simpa [inner_zero_left] using hk
  let x' := eS.symm x
  have hTx' : T (x'.toSub : L) = (x.toSub : L) := by rw [← eS.apply_symm_apply x]; rfl
  have hT1 : ⟪T (LieAlgebra.metricLeviCivita (x'.toSub : L) ξ), (y.toSub : L)⟫ =
      ⟪LieAlgebra.metricLeviCivita (x'.toSub : L) (T (y.toSub : L)), ξ⟫ := by
    rw [hT.1 _ _]
    linarith [LieAlgebra.inner_metricLeviCivita_add (x'.toSub : L) ξ (T (y.toSub : L)),
      real_inner_comm ξ (LieAlgebra.metricLeviCivita (x'.toSub : L) (T (y.toSub : L)))]
  have hT2 : ⟪LieAlgebra.metricLeviCivita ξ (x.toSub : L), (y.toSub : L)⟫ =
      ⟪LieAlgebra.metricLeviCivita (y.toSub : L) (x.toSub : L), ξ⟫ := by
    rw [← hnabla_sym x]
    have hm1 := LieAlgebra.inner_metricLeviCivita_add (x.toSub : L) ξ (y.toSub : L)
    have htor := congrArg (fun w ↦ ⟪w, ξ⟫)
      (LieAlgebra.metricLeviCivita_sub_swap (x.toSub : L) (y.toSub : L))
    rw [inner_sub_left] at htor
    have hk := hkoszul (x.toSub : L) (y.toSub : L); have hk' := hkoszul (y.toSub : L) (x.toSub : L)
    have hsk : ⟪⁅(y.toSub : L), (x.toSub : L)⁆, ξ⟫ = -⟪⁅(x.toSub : L), (y.toSub : L)⁆, ξ⟫ := by
      rw [← lie_skew (y.toSub : L) (x.toSub : L), inner_neg_left]
    linarith [real_inner_comm ξ (LieAlgebra.metricLeviCivita (x.toSub : L) (y.toSub : L))]
  have hcovA := hT.2 (x'.toSub : L) ξ (y.toSub : L)
  have hx'0 : ⟪ξ, (x'.toSub : L)⟫ = 0 := by rw [real_inner_comm]; exact x'.inner_xi
  have hy0 : ⟪ξ, (y.toSub : L)⟫ = 0 := by rw [real_inner_comm]; exact y.inner_xi
  rw [hx'0, hy0, covariantDerivEnd_apply, covariantDerivEnd_apply, hT.apply_eq_zero,
    LieAlgebra.metricLeviCivita_zero_right, zero_sub, inner_neg_left, inner_sub_left,
    ← hnabla_sym x', hTx', hT1, hT2, real_inner_self_eq_norm_sq] at hcovA
  have hcovB := hT.2 (x'.toSub : L) (y.toSub : L) ξ
  rw [hx'0, hy0, covariantDerivEnd_apply, covariantDerivEnd_apply, inner_sub_left, inner_sub_left,
    h0, h0, sub_zero, sub_zero, hTx', real_inner_self_eq_norm_sq] at hcovB
  have hnabla_yx : ⟪LieAlgebra.metricLeviCivita (y.toSub : L) (x.toSub : L), ξ⟫ =
      ⟪(x'.toSub : L), (y.toSub : L)⟫ * ‖ξ‖ ^ 2 := by
    have htor := congrArg (fun w ↦ ⟪w, ξ⟫)
      (LieAlgebra.metricLeviCivita_sub_swap (x'.toSub : L) (T (y.toSub : L)))
    rw [inner_sub_left] at htor; have hk_xy := hkoszul (x'.toSub : L) (T (y.toSub : L)); linarith
  have hbr_xy : ⟪⁅(x.toSub : L), (y.toSub : L)⁆, ξ⟫ =
      -2 * ⟪(x'.toSub : L), (y.toSub : L)⟫ * ‖ξ‖ ^ 2 := by
    have h1 := hkoszul (y.toSub : L) (x.toSub : L)
    have hsk : ⟪⁅(y.toSub : L), (x.toSub : L)⁆, ξ⟫ = -⟪⁅(x.toSub : L), (y.toSub : L)⁆, ξ⟫ := by
      rw [← lie_skew (y.toSub : L) (x.toSub : L), inner_neg_left]
    linarith
  have hnorm_ne : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  change -2 * ⟪(x'.toSub : L), (y.toSub : L)⟫ = _; rw [hbr_xy]; field_simp [hnorm_ne]

theorem orthoEnd_twoForm_isClosed {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) :
    IsClosedForm (centralExtTwoForm (orthoEnd hT hξ hz)
      (orthoEnd_isSkewSymmetric hT hξ hz) (orthoEnd_bijective hT hξ hz)) := by
  rw [isClosedForm_iff]; ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, extDerivForm_two_apply]
  let μ := centralExtTwoForm (orthoEnd hT hξ hz)
    (orthoEnd_isSkewSymmetric hT hξ hz) (orthoEnd_bijective hT hξ hz)
  change -μ ![⁅v 0, v 1⁆, v 2] - μ ![⁅v 1, v 2⁆, v 0] - μ ![⁅v 2, v 0⁆, v 1] = 0
  have hμ := fun a b ↦ orthoEnd_twoForm_eq_bracket_inner hT hξ hz a b
  rw [hμ, hμ, hμ]; have hnorm_ne : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have hbr_eq : ∀ a b c : OrthoLieAlgebra L ξ hξ hz,
      ⟪⁅((⁅a, b⁆ : OrthoLieAlgebra L ξ hξ hz).toSub : L), (c.toSub : L)⁆, ξ⟫ =
        ⟪⁅⁅(a.toSub : L), (b.toSub : L)⁆, (c.toSub : L)⁆, ξ⟫ := fun a b c ↦ by
    rw [OrthoLieAlgebra.bracket_eq_add_smul a b, add_lie, smul_lie,
      (by rw [← lie_skew ξ (c.toSub : L),
        (LieModule.mem_maxTrivSubmodule ℝ L L ξ).mp hz _, neg_zero] : ⁅ξ, (c.toSub : L)⁆ = 0),
      smul_zero, add_zero]
  rw [hbr_eq, hbr_eq, hbr_eq]
  have hj := lie_jacobi (v 0).toSub.1 (v 1).toSub.1 (v 2).toSub.1
  rw [← lie_skew (v 0).toSub.1 ⁅(v 1).toSub.1, (v 2).toSub.1⁆,
    ← lie_skew (v 1).toSub.1 ⁅(v 2).toSub.1, (v 0).toSub.1⁆,
    ← lie_skew (v 2).toSub.1 ⁅(v 0).toSub.1, (v 1).toSub.1⁆] at hj
  have hjac := congrArg (fun q ↦ ⟪q, ξ⟫) (neg_eq_zero.mp (by
    rw [← hj]; abel : -(
      ⁅⁅(v 0).toSub.1, (v 1).toSub.1⁆, (v 2).toSub.1⁆ +
      ⁅⁅(v 1).toSub.1, (v 2).toSub.1⁆, (v 0).toSub.1⁆ +
      ⁅⁅(v 2).toSub.1, (v 0).toSub.1⁆, (v 1).toSub.1⁆) = 0))
  simp only [inner_add_left, inner_zero_left] at hjac; field_simp [hnorm_ne]; linarith

/-- **Theorem 3.1 (converse equivalence)**: any metric Lie
algebra `L` admitting a strict CKY tensor `(T, ξ)` with `ξ ∈ center ℝ L` is isometrically Lie
equivalent to `CentralExtLieAlgebra (OrthoLieAlgebra L ξ hξ hz) μ hμ ‖ξ‖ _`. -/
def centralExtEquivOfCenter {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) :
    L ≃ₗᵢ[ℝ] CentralExtLieAlgebra (OrthoLieAlgebra L ξ hξ hz)
      (centralExtTwoForm (orthoEnd hT hξ hz)
        (orthoEnd_isSkewSymmetric hT hξ hz) (orthoEnd_bijective hT hξ hz))
      (orthoEnd_twoForm_isClosed hT hξ hz)
      ‖ξ‖ (norm_pos_iff.mpr hξ) :=
  let pr : L →ₗ[ℝ] OrthoLieAlgebra L ξ hξ hz :=
    { toFun := fun u ↦ OrthoLieAlgebra.ofSub ((ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto u)
      map_add' := fun _ _ ↦ OrthoLieAlgebra.ext <| by simp [map_add]
      map_smul' := fun _ _ ↦ OrthoLieAlgebra.ext <| by simp [map_smul] }
  let coeff : L →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ⟪u, ξ⟫ / ‖ξ‖ ^ 2
      map_add' := fun _ _ ↦ by simp only [inner_add_left, add_div]
      map_smul' := fun _ _ ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, smul_eq_mul, mul_div_assoc] }
  let eLin : L ≃ₗ[ℝ] CentralExtLieAlgebra (OrthoLieAlgebra L ξ hξ hz)
      (centralExtTwoForm (orthoEnd hT hξ hz)
        (orthoEnd_isSkewSymmetric hT hξ hz) (orthoEnd_bijective hT hξ hz))
      (orthoEnd_twoForm_isClosed hT hξ hz)
      ‖ξ‖ (norm_pos_iff.mpr hξ) :=
    { toFun := fun u ↦ CentralExtLieAlgebra.ofProd (pr u, coeff u)
      invFun := fun p ↦ (p.toProd.1.toSub : L) + p.toProd.2 • ξ
      map_add' := fun _ _ ↦ by ext <;> simp [pr, coeff, inner_add_left, add_div]
      map_smul' := fun _ _ ↦ by ext <;> simp [pr, coeff]
      left_inv := fun u ↦ (OrthoLieAlgebra.ortho_split ξ u).symm
      right_inv := fun p ↦ by
        have hnorm : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ); ext
        · change (ℝ ∙ ξ)ᗮ.starProjection ((p.toProd.1.toSub : L) + p.toProd.2 • ξ) =
            (p.toProd.1.toSub : L)
          rw [map_add, Submodule.starProjection_eq_self_iff.mpr p.toProd.1.coe_mem_orthogonal,
            map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero,
            smul_zero, add_zero]
        · change ⟪(p.toProd.1.toSub : L) + p.toProd.2 • ξ, ξ⟫ / ‖ξ‖ ^ 2 = p.toProd.2
          rw [inner_add_left, real_inner_smul_left, p.toProd.1.inner_xi, zero_add,
            real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hnorm] }
  LinearIsometryEquiv.mk eLin fun u ↦ by
    have hsq : ‖eLin u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, CentralExtLieAlgebra.inner_eq]
      change ⟪(ℝ ∙ ξ)ᗮ.starProjection u, (ℝ ∙ ξ)ᗮ.starProjection u⟫ +
          ‖ξ‖ ^ 2 * ((⟪u, ξ⟫ / ‖ξ‖ ^ 2) * (⟪u, ξ⟫ / ‖ξ‖ ^ 2)) = ⟪u, u⟫
      have h1 : ⟪(ℝ ∙ ξ)ᗮ.starProjection u, ξ⟫ = 0 := (pr u).inner_xi
      have h3 : ⟪ξ, (ℝ ∙ ξ)ᗮ.starProjection u⟫ = 0 := by rw [real_inner_comm]; exact h1
      have hnorm : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
      conv_rhs => rw [OrthoLieAlgebra.ortho_split ξ u]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h1, h3, real_inner_self_eq_norm_sq ξ, mul_zero, zero_add, add_zero]; field_simp [hnorm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem centralExtEquivOfCenter_fst {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ)
    (hξ : ξ ≠ 0) (hz : ξ ∈ LieAlgebra.center ℝ L) (u : L) :
    ((centralExtEquivOfCenter hT hξ hz u).toProd.1.toSub : L) = (ℝ ∙ ξ)ᗮ.starProjection u := rfl

@[simp] theorem centralExtEquivOfCenter_snd {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ)
    (hξ : ξ ≠ 0) (hz : ξ ∈ LieAlgebra.center ℝ L) (u : L) :
    (centralExtEquivOfCenter hT hξ hz u).toProd.2 = ⟪u, ξ⟫ / ‖ξ‖ ^ 2 := rfl

@[simp] theorem centralExtEquivOfCenter_apply_xi {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ)
    (hξ : ξ ≠ 0) (hz : ξ ∈ LieAlgebra.center ℝ L) :
    centralExtEquivOfCenter hT hξ hz ξ = CentralExtLieAlgebra.xi := by
  have hnorm : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  apply CentralExtLieAlgebra.ext
  · apply OrthoLieAlgebra.ext; rw [centralExtEquivOfCenter_fst]
    exact Submodule.starProjection_orthogonalComplement_singleton_eq_zero ξ
  · rw [centralExtEquivOfCenter_snd, CentralExtLieAlgebra.xi_snd, real_inner_self_eq_norm_sq,
      div_self hnorm]

theorem centralExtEquivOfCenter_isIsometricLieEquiv {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ)
    (hξ : ξ ≠ 0) (hz : ξ ∈ LieAlgebra.center ℝ L) :
    IsIsometricLieEquiv (centralExtEquivOfCenter hT hξ hz) := fun u v ↦ by
  let pr : L → OrthoLieAlgebra L ξ hξ hz := fun w ↦
    OrthoLieAlgebra.ofSub ((ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto w)
  have hlie : ⁅u, v⁆ = ⁅((pr u).toSub : L), ((pr v).toSub : L)⁆ := by
    conv_lhs => rw [OrthoLieAlgebra.ortho_split ξ u, OrthoLieAlgebra.ortho_split ξ v]
    have hzx : ∀ a : L, ⁅ξ, a⁆ = 0 := fun a ↦ by
      rw [← lie_skew ξ a, (LieModule.mem_maxTrivSubmodule ℝ L L ξ).mp hz a, neg_zero]
    simp only [add_lie, lie_add, smul_lie, lie_smul,
      (LieModule.mem_maxTrivSubmodule ℝ L L ξ).mp hz _, hzx, smul_zero, add_zero]; rfl
  apply CentralExtLieAlgebra.ext
  · apply OrthoLieAlgebra.ext
    rw [centralExtEquivOfCenter_fst, CentralExtLieAlgebra.bracket_fst,
      OrthoLieAlgebra.coe_bracket, hlie]; rfl
  · rw [centralExtEquivOfCenter_snd, CentralExtLieAlgebra.bracket_snd]
    have h1 : ((centralExtEquivOfCenter hT hξ hz u).toProd.1) = pr u := rfl
    have h2 : ((centralExtEquivOfCenter hT hξ hz v).toProd.1) = pr v := rfl
    rw [h1, h2, orthoEnd_twoForm_eq_bracket_inner hT hξ hz (pr u) (pr v), hlie]

theorem centralExtEquivOfCenter_map_end {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ)
    (hξ : ξ ≠ 0) (hz : ξ ∈ LieAlgebra.center ℝ L) (u : L) :
    centralExtEquivOfCenter hT hξ hz (T u) =
      centralExtEnd (orthoEnd hT hξ hz) (centralExtEquivOfCenter hT hξ hz u) := by
  let pr : L → OrthoLieAlgebra L ξ hξ hz := fun w ↦
    OrthoLieAlgebra.ofSub ((ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto w)
  have hTu : T u = ((orthoEnd hT hξ hz (pr u)).toSub : L) := by
    conv_lhs => rw [OrthoLieAlgebra.ortho_split ξ u]
    rw [map_add, map_smul, hT.apply_eq_zero, smul_zero, add_zero]; rfl
  apply CentralExtLieAlgebra.ext
  · apply OrthoLieAlgebra.ext
    rw [centralExtEquivOfCenter_fst, centralExtEnd_fst, hTu,
      Submodule.starProjection_eq_self_iff.mpr (orthoEnd hT hξ hz (pr u)).coe_mem_orthogonal]; rfl
  · rw [centralExtEquivOfCenter_snd, centralExtEnd_snd, hT.1 u ξ, hT.apply_eq_zero,
      inner_zero_right, neg_zero, zero_div]

/-- **Theorem 3.1 (converse center uniqueness)**: if `L`
admits a strict CKY tensor `(T, ξ)` with `ξ ∈ center ℝ L`, then `center ℝ L = ℝ ∙ ξ`. -/
theorem center_eq_span_of_isCKYWith {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) : (LieAlgebra.center ℝ L).toSubmodule = ℝ ∙ ξ := by
  let e := centralExtEquivOfCenter hT hξ hz
  have hmap := (centralExtEquivOfCenter_isIsometricLieEquiv hT hξ hz).map_center
  rw [center_centralExtLieAlgebra_eq_span_xi] at hmap; ext x; constructor
  · intro hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [← hmap]; exact ⟨x, hx, rfl⟩)
    rw [← centralExtEquivOfCenter_apply_xi hT hξ hz, ← map_smul] at hc
    rw [e.injective hc.symm]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; exact Submodule.smul_mem _ _ hz

theorem finrank_center_eq_one_of_isCKYWith {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ)
    (hξ : ξ ≠ 0) (hz : ξ ∈ LieAlgebra.center ℝ L) :
    Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 := by
  change Module.finrank ℝ (LieAlgebra.center ℝ L).toSubmodule = 1
  rw [center_eq_span_of_isCKYWith hT hξ hz, finrank_span_singleton hξ]

end AndradaDottiConverse

/-! ### 4. `[ABM, Lemma 3.7]`: Parallelism of KY $2$-Tensors in Dimension $4$ -/

section DimFourParallel

private lemma skew4_commutator_identities (a s : Fin 4 → Fin 4 → ℝ)
    (ha : ∀ i j, a i j = -a j i) (hs : ∀ i j, s i j = -s j i) :
    let d := fun i j ↦ ∑ m : Fin 4, (a m j * s i m - a m i * s j m)
    (s 0 1 * d 0 1 + s 0 2 * d 0 2 + s 0 3 * d 0 3 +
     s 1 2 * d 1 2 + s 1 3 * d 1 3 + s 2 3 * d 2 3 = 0) ∧
    (s 0 1 * d 2 3 + s 2 3 * d 0 1 - s 0 2 * d 1 3 - s 1 3 * d 0 2 +
     s 0 3 * d 1 2 + s 1 2 * d 0 3 = 0) := by
  have ha_self : ∀ i, a i i = 0 := fun i ↦ by linarith [ha i i]
  have hs_self : ∀ i, s i i = 0 := fun i ↦ by linarith [hs i i]
  dsimp only
  simp only [Fin.sum_univ_four, ha_self, hs_self, ha 1 0, ha 2 0, ha 3 0, ha 2 1, ha 3 1, ha 3 2,
    hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  constructor <;> ring

private lemma skew4_pfaff_factor (c0 c1 c2 c3 s01 s02 s03 s12 s13 s23 : ℝ) :
    (s12 * (-c3) + s13 * c2 + s23 * (-c1)) ^ 2 + (s02 * c3 + s03 * (-c2) + s23 * c0) ^ 2 +
    (s01 * (-c3) + s03 * c1 + s13 * (-c0)) ^ 2 + (s01 * c2 + s02 * (-c1) + s12 * c0) ^ 2 +
    (s01 * (-c1) - s02 * c2 + s03 * (-c3)) ^ 2 + (s01 * c0 - s13 * c3 + s12 * (-c2)) ^ 2 +
    (s23 * (-c3) - s02 * (-c0) + s12 * c1) ^ 2 + (s23 * c2 - s13 * (-c1) + s03 * c0) ^ 2 =
    (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) *
      (s01 ^ 2 + s02 ^ 2 + s03 ^ 2 + s12 ^ 2 + s13 ^ 2 + s23 ^ 2) := by ring

private lemma sq_sum8_eq_zero {x1 x2 x3 x4 x5 x6 x7 x8 : ℝ}
    (h1 : x1 = 0) (h2 : x2 = 0) (h3 : x3 = 0) (h4 : x4 = 0)
    (h5 : x5 = 0) (h6 : x6 = 0) (h7 : x7 = 0) (h8 : x8 = 0) :
    x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2 + x8 ^ 2 = 0 := by
  simp [h1, h2, h3, h4, h5, h6, h7, h8]

private lemma skew4_alt_vanish (s : Fin 4 → Fin 4 → ℝ) (d : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hs_skew : ∀ i j, s i j = -s j i) (hs_self : ∀ i, s i i = 0)
    (hd_skew01 : ∀ k i j, d k i j = -d i k j) (hd_skew12 : ∀ k i j, d k i j = -d k j i)
    (htr_pf : ∀ k : Fin 4,
      (s 0 1 * d k 0 1 + s 0 2 * d k 0 2 + s 0 3 * d k 0 3 +
       s 1 2 * d k 1 2 + s 1 3 * d k 1 3 + s 2 3 * d k 2 3 = 0) ∧
      (s 0 1 * d k 2 3 + s 2 3 * d k 0 1 - s 0 2 * d k 1 3 - s 1 3 * d k 0 2 +
       s 0 3 * d k 1 2 + s 1 2 * d k 0 3 = 0)) :
    (∀ k i j, d k i j = 0) ∨ (∀ i j, s i j = 0) := by
  have hd_s01 : ∀ k j, d k k j = 0 := fun k j ↦ by linarith [hd_skew01 k k j]
  have hd_s12 : ∀ k i, d k i i = 0 := fun k i ↦ by linarith [hd_skew12 k i i]
  have hd_s02 : ∀ k i, d k i k = 0 := fun k i ↦ by rw [hd_skew12, hd_s01, neg_zero]
  let c0 := d 1 2 3; let c1 := -d 0 2 3; let c2 := d 0 1 3; let c3 := -d 0 1 2
  have hd012 : d 0 1 2 = -c3 := by dsimp [c3]; ring
  have hd013 : d 0 1 3 = c2 := rfl
  have hd023 : d 0 2 3 = -c1 := by dsimp [c1]; ring
  have hd102 : d 1 0 2 = c3 := by rw [hd_skew01 1 0 2, hd012, neg_neg]
  have hd103 : d 1 0 3 = -c2 := hd_skew01 1 0 3
  have hd123 : d 1 2 3 = c0 := rfl
  have hd201 : d 2 0 1 = -c3 := by rw [hd_skew01 2 0 1, hd_skew12 0 2 1, neg_neg, hd012]
  have hd203 : d 2 0 3 = c1 := by rw [hd_skew01 2 0 3, hd023, neg_neg]
  have hd213 : d 2 1 3 = -c0 := hd_skew01 2 1 3
  have hd301 : d 3 0 1 = c2 := by rw [hd_skew01 3 0 1, hd_skew12 0 3 1, neg_neg, hd013]
  have hd302 : d 3 0 2 = -c1 := by rw [hd_skew01 3 0 2, hd_skew12 0 3 2, neg_neg, hd023]
  have hd312 : d 3 1 2 = c0 := by rw [hd_skew01 3 1 2, hd_skew12 1 3 2, neg_neg, hd123]
  have h01 := (htr_pf 0).1; have h11 := (htr_pf 1).1
  have h21 := (htr_pf 2).1; have h31 := (htr_pf 3).1
  have h02 := (htr_pf 0).2; have h12 := (htr_pf 1).2
  have h22 := (htr_pf 2).2; have h32 := (htr_pf 3).2
  rw [hd_s01, hd_s01, hd_s01, hd012, hd013, hd023] at h01
  rw [hd_s02, hd102, hd103, hd_s01, hd_s01, hd123] at h11
  rw [hd201, hd_s02, hd203, hd_s02, hd213, hd_s01] at h21
  rw [hd301, hd302, hd_s02, hd312, hd_s02, hd_s02] at h31
  rw [hd023, hd_s01, hd013, hd_s01, hd012, hd_s01] at h02
  rw [hd123, hd_s02, hd_s01, hd103, hd_s01, hd102] at h12
  rw [hd_s01, hd201, hd213, hd_s02, hd_s02, hd203] at h22
  rw [hd_s02, hd301, hd_s02, hd302, hd312, hd_s02] at h32
  have hprod0 : (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) *
      (s 0 1 ^ 2 + s 0 2 ^ 2 + s 0 3 ^ 2 + s 1 2 ^ 2 + s 1 3 ^ 2 + s 2 3 ^ 2) = 0 := by
    rw [← skew4_pfaff_factor c0 c1 c2 c3 (s 0 1) (s 0 2) (s 0 3) (s 1 2) (s 1 3) (s 2 3)]
    exact sq_sum8_eq_zero (by linear_combination h01) (by linear_combination h11)
      (by linear_combination h21) (by linear_combination h31) (by linear_combination h02)
      (by linear_combination h12) (by linear_combination h22) (by linear_combination h32)
  have hsq0 : ∀ x y : ℝ, 0 ≤ y → x ^ 2 + y ≤ 0 → x = 0 := fun x y hy hxy ↦
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg x))
  rcases mul_eq_zero.mp hprod0 with hc_zero | hs_zero
  · left
    have hc0 : c0 = 0 := hsq0 c0 (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) (by positivity) (by linarith)
    have hc1 : c1 = 0 := hsq0 c1 (c0 ^ 2 + c2 ^ 2 + c3 ^ 2) (by positivity) (by linarith)
    have hc2 : c2 = 0 := hsq0 c2 (c0 ^ 2 + c1 ^ 2 + c3 ^ 2) (by positivity) (by linarith)
    have hc3 : c3 = 0 := hsq0 c3 (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) (by positivity) (by linarith)
    intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | exact hd_s01 _ _ | exact hd_s12 _ _ | exact hd_s02 _ _
      | simp only [hd012, hd013, hd023, hd102, hd103, hd123, hd201, hd203, hd213, hd301, hd302,
          hd312, hc0, hc1, hc2, hc3, neg_zero]
      | (rw [hd_skew12]; simp only [hd012, hd013, hd023, hd102, hd103, hd123, hd201, hd203,
          hd213, hd301, hd302, hd312, hc0, hc1, hc2, hc3, neg_zero])
  · right
    have hs01 : s 0 1 = 0 := hsq0 (s 0 1) (s 0 2 ^ 2 + s 0 3 ^ 2 + s 1 2 ^ 2 +
      s 1 3 ^ 2 + s 2 3 ^ 2) (by positivity) (by linarith)
    have hs02 : s 0 2 = 0 := hsq0 (s 0 2) (s 0 1 ^ 2 + s 0 3 ^ 2 + s 1 2 ^ 2 +
      s 1 3 ^ 2 + s 2 3 ^ 2) (by positivity) (by linarith)
    have hs03 : s 0 3 = 0 := hsq0 (s 0 3) (s 0 1 ^ 2 + s 0 2 ^ 2 + s 1 2 ^ 2 +
      s 1 3 ^ 2 + s 2 3 ^ 2) (by positivity) (by linarith)
    have hs12 : s 1 2 = 0 := hsq0 (s 1 2) (s 0 1 ^ 2 + s 0 2 ^ 2 + s 0 3 ^ 2 +
      s 1 3 ^ 2 + s 2 3 ^ 2) (by positivity) (by linarith)
    have hs13 : s 1 3 = 0 := hsq0 (s 1 3) (s 0 1 ^ 2 + s 0 2 ^ 2 + s 0 3 ^ 2 +
      s 1 2 ^ 2 + s 2 3 ^ 2) (by positivity) (by linarith)
    have hs23 : s 2 3 = 0 := hsq0 (s 2 3) (s 0 1 ^ 2 + s 0 2 ^ 2 + s 0 3 ^ 2 +
      s 1 2 ^ 2 + s 1 3 ^ 2) (by positivity) (by linarith)
    intro i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | exact hs_self _
      | simp only [hs01, hs02, hs03, hs12, hs13, hs23]
      | (rw [hs_skew]; simp only [hs01, hs02, hs03, hs12, hs13, hs23, neg_zero])

private lemma fin4_matrix_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : OrthonormalBasis (Fin 4) ℝ H) (M : H →ₗ[ℝ] H)
    (hM : ∀ i j : Fin 4, ⟪M (e i), e j⟫ = 0) : M = 0 := by
  ext y; refine ext_inner_right ℝ fun z ↦ ?_
  rw [LinearMap.zero_apply, inner_zero_left, ← e.sum_repr' y, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, real_inner_smul_left, ← e.sum_repr' z, inner_sum]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ by
    rw [real_inner_smul_right, hM i j, mul_zero])

/-- **`[ABM, Lemma 3.7]`**: every KY `2`-tensor on a `4`-dimensional metric Lie algebra is
parallel. -/
theorem IsKY.isParallelEnd_of_finrank_eq_four {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    (h4 : Module.finrank ℝ H = 4) {S : H →ₗ[ℝ] H} (hS : IsKY S) : IsParallelEnd S := by
  let e : OrthonormalBasis (Fin 4) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr h4)
  let ω : H [⋀^Fin 2]→L[ℝ] ℝ := twoFormOfEnd S hS.1
  have hω_ky : ω ∈ kyFormSubmodule H 1 := (isKY_iff_mem_kyFormSubmodule (by omega) S hS.1).mp hS
  rw [mem_kyFormSubmodule_iff, isKYForm_iff] at hω_ky
  have hcod : codiffSucc 1 ω = 0 := (isCoclosedForm_iff _).mp hω_ky.2
  let d : Fin 4 → Fin 4 → Fin 4 → ℝ := fun k i j ↦ ⟪covariantDerivEnd (e k) S (e i), e j⟫
  let s : Fin 4 → Fin 4 → ℝ := fun i j ↦ ⟪S (e i), e j⟫
  have hd_alt : ∀ k i j : Fin 4, d k i j = (1 / 3 : ℝ) * extDerivForm 2 ω ![e k, e i, e j] :=
    fun k i j ↦ by
      have hc := DFunLike.congr_fun (hω_ky.1 (e k)) ![e i, e j]
      have hcons : Matrix.vecCons (e k) ![e i, e j] = ![e k, e i, e j] := by
        ext m; fin_cases m <;> rfl
      rw [covariantDerivForm_twoFormOfEnd, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.curryLeft_apply_apply, hcod, wedgeLeftForm_zero_right,
        hcons] at hc
      simp only [Nat.cast_one, smul_eq_mul, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
        mul_zero, sub_zero] at hc; dsimp only [d]; rw [hc]; ring
  have hs_skew : ∀ i j : Fin 4, s i j = -s j i := fun i j ↦ by
    simp only [s, real_inner_comm (S (e j)) (e i), hS.1 (e i) (e j)]
  have hs_self : ∀ i : Fin 4, s i i = 0 := fun i ↦ hS.1.inner_self (e i)
  have hd_swap : ∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → H),
      Equiv.Perm.sign σ = -1 → extDerivForm 2 ω (v ∘ σ) = -extDerivForm 2 ω v := fun σ v hσ ↦ by
    have hsw := (extDerivForm 2 ω).map_perm v σ
    rwa [hσ, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hsw
  have hd_skew01 : ∀ k i j : Fin 4, d k i j = -d i k j := fun k i j ↦ by
    rw [hd_alt, hd_alt]
    have hfeq : ![e k, e i, e j] ∘ Equiv.swap (0 : Fin 3) 1 = ![e i, e k, e j] := by
      ext m; fin_cases m <;> rfl
    have hsw := hd_swap (Equiv.swap (0 : Fin 3) 1) ![e k, e i, e j] (by decide)
    rw [hfeq] at hsw; linarith
  have hd_skew12 : ∀ k i j : Fin 4, d k i j = -d k j i := fun k i j ↦ by
    rw [hd_alt, hd_alt]
    have hfeq : ![e k, e i, e j] ∘ Equiv.swap (1 : Fin 3) 2 = ![e k, e j, e i] := by
      ext m; fin_cases m <;> rfl
    have hsw := hd_swap (Equiv.swap (1 : Fin 3) 2) ![e k, e i, e j] (by decide)
    rw [hfeq] at hsw; linarith
  have hd_comm : ∀ k i j : Fin 4,
      d k i j = ∑ m : Fin 4, (⟪metricLeviCivitaEnd (e k) (e m), e j⟫ * s i m -
        ⟪metricLeviCivitaEnd (e k) (e m), e i⟫ * s j m) := fun k i j ↦ by
    have h1 : ⟪metricLeviCivitaEnd (e k) (S (e i)), e j⟫ =
        ∑ m : Fin 4, s i m * ⟪metricLeviCivitaEnd (e k) (e m), e j⟫ := by
      rw [← e.sum_repr' (S (e i)), map_sum, sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, real_inner_smul_left, real_inner_comm (S (e i)) (e m)]
    have h2 : ⟪S (metricLeviCivitaEnd (e k) (e i)), e j⟫ =
        ∑ m : Fin 4, ⟪metricLeviCivitaEnd (e k) (e m), e i⟫ * s j m := by
      rw [hS.1 (metricLeviCivitaEnd (e k) (e i)) (e j)]
      conv_lhs => rw [← e.sum_repr' (S (e j)), inner_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm (S (e j)) (e m), inner_metricLeviCivitaEnd_skew,
        real_inner_comm (e i)]
      dsimp only [s]; ring
    have hd_eq : d k i j = ⟪metricLeviCivitaEnd (e k) (S (e i)), e j⟫ -
        ⟪S (metricLeviCivitaEnd (e k) (e i)), e j⟫ := by
      dsimp only [d]; rw [covariantDerivEnd_apply, inner_sub_left]; rfl
    rw [hd_eq, h1, h2, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have htr_pf : ∀ k : Fin 4,
      (s 0 1 * d k 0 1 + s 0 2 * d k 0 2 + s 0 3 * d k 0 3 +
       s 1 2 * d k 1 2 + s 1 3 * d k 1 3 + s 2 3 * d k 2 3 = 0) ∧
      (s 0 1 * d k 2 3 + s 2 3 * d k 0 1 - s 0 2 * d k 1 3 - s 1 3 * d k 0 2 +
       s 0 3 * d k 1 2 + s 1 2 * d k 0 3 = 0) := fun k ↦ by
    let a : Fin 4 → Fin 4 → ℝ := fun i j ↦ ⟪metricLeviCivitaEnd (e k) (e i), e j⟫
    have ha_skew : ∀ i j, a i j = -a j i := fun i j ↦ by
      dsimp only [a]; rw [inner_metricLeviCivitaEnd_skew, real_inner_comm (e i)]
    have hd_eq : ∀ i j, d k i j = ∑ m : Fin 4, (a m j * s i m - a m i * s j m) := hd_comm k
    simpa only [← hd_eq] using skew4_commutator_identities a s ha_skew hs_skew
  rcases skew4_alt_vanish s d hs_skew hs_self hd_skew01 hd_skew12 htr_pf with hd_zero | hs_zero
  · intro x; rw [← e.sum_repr' x]
    have hcov_lin : ∀ u v : H, covariantDerivEnd (u + v) S =
        covariantDerivEnd u S + covariantDerivEnd v S := fun u v ↦ by
      ext w; simp only [covariantDerivEnd_apply, LinearMap.add_apply,
        LieAlgebra.metricLeviCivita_add_left, map_add]; abel
    have hcov_smul : ∀ (c : ℝ) (u : H), covariantDerivEnd (c • u) S =
        c • covariantDerivEnd u S := fun c u ↦ by
      ext w; simp only [covariantDerivEnd_apply, LinearMap.smul_apply,
        LieAlgebra.metricLeviCivita_smul_left, map_smul, smul_sub]
    rw [Fin.sum_univ_four, hcov_lin, hcov_lin, hcov_lin]
    simp only [hcov_smul, fin4_matrix_zero e (covariantDerivEnd (e _) S) (hd_zero _), smul_zero,
      add_zero]
  · have hS0 : S = 0 := fin4_matrix_zero e S hs_zero; intro x; ext y; simp [hS0]

/-- The inverse of a parallel bijective endomorphism is parallel. -/
theorem IsParallelEnd.symm_linearEquiv {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hp : IsParallelEnd S) (hbij : Function.Bijective S) :
    IsParallelEnd (LinearEquiv.ofBijective S hbij).symm.toLinearMap := by
  let eS := LinearEquiv.ofBijective S hbij
  intro x; ext y; apply eS.injective
  rw [LinearMap.zero_apply, map_zero, covariantDerivEnd_apply]
  change S (LieAlgebra.metricLeviCivita x (eS.symm y) -
    eS.symm (LieAlgebra.metricLeviCivita x y)) = 0
  rw [map_sub, show S (eS.symm (LieAlgebra.metricLeviCivita x y)) =
    LieAlgebra.metricLeviCivita x y from eS.apply_symm_apply _]
  have hp0 := LinearMap.congr_fun (hp x) (eS.symm y)
  rw [covariantDerivEnd_apply, show S (eS.symm y) = y from eS.apply_symm_apply y,
    LinearMap.zero_apply, sub_eq_zero] at hp0; rw [← hp0, sub_self]

/-- The `2`-form `centralExtTwoForm S hS hbij` is automatically closed when `S` is parallel. -/
theorem IsParallelEnd.centralExtTwoForm_isClosed {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S) (hbij : Function.Bijective S)
    (hp : IsParallelEnd S) :
    IsClosedForm (centralExtTwoForm S hS hbij) := by
  have hp_inv : IsParallelEnd ((-2 : ℝ) • (LinearEquiv.ofBijective S hbij).symm.toLinearMap) := by
    intro x; ext y
    have h1 := LinearMap.congr_fun (hp.symm_linearEquiv hbij x) y
    simp only [covariantDerivEnd_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      LieAlgebra.metricLeviCivita_smul_right] at h1 ⊢; rw [← smul_sub, h1, smul_zero]
  exact hp_inv.isClosedForm ((hS.symm_linearEquiv hbij).smul (-2))

end DimFourParallel

/-! ### 5. Equivalence of Endomorphisms -/

section EndEquiv

/-- Two endomorphisms `H₁ : L₁ →ₗ[ℝ] L₁` and `H₂ : L₂ →ₗ[ℝ] L₂` are *equivalent* if there exists
an isometric Lie equivalence `φ : L₁ ≃ₗᵢ[ℝ] L₂` such that
`φ ∘ H₁ = H₂ ∘ φ`. -/
def AreEquivalentEnds {L₁ L₂ : Type*} [TauCeti.NormedLieRing L₁]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [TauCeti.NormedLieRing L₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₂] (H₁ : L₁ →ₗ[ℝ] L₁) (H₂ : L₂ →ₗ[ℝ] L₂) : Prop :=
  ∃ e : L₁ ≃ₗᵢ[ℝ] L₂, IsIsometricLieEquiv e ∧ ∀ x : L₁, e (H₁ x) = H₂ (e x)

@[simp, grind =]
theorem areEquivalentEnds_iff {L₁ L₂ : Type*} [TauCeti.NormedLieRing L₁]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [TauCeti.NormedLieRing L₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₂] (H₁ : L₁ →ₗ[ℝ] L₁) (H₂ : L₂ →ₗ[ℝ] L₂) :
    AreEquivalentEnds H₁ H₂ ↔
      ∃ e : L₁ ≃ₗᵢ[ℝ] L₂, IsIsometricLieEquiv e ∧ ∀ x : L₁, e (H₁ x) = H₂ (e x) := Iff.rfl

namespace AreEquivalentEnds

theorem refl {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    (H : L →ₗ[ℝ] L) : AreEquivalentEnds H H :=
  ⟨LinearIsometryEquiv.refl ℝ L, IsIsometricLieEquiv.refl, fun _ ↦ rfl⟩

theorem symm {L₁ L₂ : Type*} [TauCeti.NormedLieRing L₁]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [TauCeti.NormedLieRing L₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₂] {H₁ : L₁ →ₗ[ℝ] L₁} {H₂ : L₂ →ₗ[ℝ] L₂}
    (h : AreEquivalentEnds H₁ H₂) : AreEquivalentEnds H₂ H₁ := by
  obtain ⟨e, he, hconj⟩ := h
  refine ⟨e.symm, he.symm, fun x ↦ e.injective ?_⟩
  rw [e.apply_symm_apply, hconj, e.apply_symm_apply]

theorem trans {L₁ L₂ L₃ : Type*} [TauCeti.NormedLieRing L₁]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [TauCeti.NormedLieRing L₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [TauCeti.NormedLieRing L₃]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₃] {H₁ : L₁ →ₗ[ℝ] L₁} {H₂ : L₂ →ₗ[ℝ] L₂}
    {H₃ : L₃ →ₗ[ℝ] L₃} (h₁ : AreEquivalentEnds H₁ H₂)
    (h₂ : AreEquivalentEnds H₂ H₃) : AreEquivalentEnds H₁ H₃ := by
  obtain ⟨e₁, he₁, hc₁⟩ := h₁; obtain ⟨e₂, he₂, hc₂⟩ := h₂
  refine ⟨e₁.trans e₂, he₁.trans he₂, fun x ↦ ?_⟩
  simp only [LinearIsometryEquiv.trans_apply, hc₁, hc₂]

end AreEquivalentEnds

private lemma centralExtEquiv_to_equivEnds {H₁ H₂ : Type*}
    [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁] [FiniteDimensional ℝ H₁]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂] [FiniteDimensional ℝ H₂]
    {S₁ : H₁ →ₗ[ℝ] H₁} (hS₁ : IsSkewSymmetric S₁) (hbij₁ : Function.Bijective S₁)
    (hμ₁ : IsClosedForm (centralExtTwoForm S₁ hS₁ hbij₁))
    {S₂ : H₂ →ₗ[ℝ] H₂} (hS₂ : IsSkewSymmetric S₂) (hbij₂ : Function.Bijective S₂)
    (hμ₂ : IsClosedForm (centralExtTwoForm S₂ hS₂ hbij₂)) {r : ℝ} (hr : 0 < r)
    (Φ : CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ r hr ≃ₗᵢ[ℝ]
      CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ r hr)
    (hΦ : IsIsometricLieEquiv Φ)
    (hxi : Φ CentralExtLieAlgebra.xi = CentralExtLieAlgebra.xi ∨
      Φ CentralExtLieAlgebra.xi = -CentralExtLieAlgebra.xi) :
    AreEquivalentEnds S₁ S₂ ∨ AreEquivalentEnds S₁ (-S₂) := by
  let eS₁ := LinearEquiv.ofBijective S₁ hbij₁; let eS₂ := LinearEquiv.ofBijective S₂ hbij₂
  let incl₁ : H₁ → CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ r hr :=
    CentralExtLieAlgebra.incl
  let incl₂ : H₂ → CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ r hr :=
    CentralExtLieAlgebra.incl
  have hne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  obtain ⟨ε, hε, hΦxi⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Φ CentralExtLieAlgebra.xi = ε • CentralExtLieAlgebra.xi := by
    rcases hxi with hpos | hneg
    · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hneg⟩
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hmap_H : ∀ x : H₁, (Φ (incl₁ x)).toProd.2 = 0 := fun x ↦ by
    have h1 : ⟪Φ (incl₁ x), ε • CentralExtLieAlgebra.xi⟫ = 0 := by
      rw [← hΦxi, Φ.inner_map_map]; simp [incl₁, CentralExtLieAlgebra.inner_eq]
    have hperp := (mul_eq_zero.mp (by rwa [real_inner_smul_right] at h1)).resolve_left hε0
    dsimp only [incl₁] at hperp
    rw [CentralExtLieAlgebra.inner_eq] at hperp
    simp only [CentralExtLieAlgebra.xi_fst, CentralExtLieAlgebra.xi_snd,
      inner_zero_right, mul_one, zero_add] at hperp
    exact (mul_eq_zero.mp hperp).resolve_left hne
  have hmap_symm_H : ∀ y : H₂, (Φ.symm (incl₂ y)).toProd.2 = 0 := fun y ↦ by
    have h1 : ⟪incl₂ y, Φ CentralExtLieAlgebra.xi⟫ = 0 := by
      rw [hΦxi, real_inner_smul_right]; simp [incl₂, CentralExtLieAlgebra.inner_eq]
    rw [← Φ.symm.inner_map_map, Φ.symm_apply_apply] at h1
    dsimp only [incl₂] at h1; rw [CentralExtLieAlgebra.inner_eq] at h1
    simp only [CentralExtLieAlgebra.xi_fst, CentralExtLieAlgebra.xi_snd,
      inner_zero_right, mul_one, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hne
  let φFun : H₁ →ₗ[ℝ] H₂ :=
    { toFun := fun x ↦ (Φ (incl₁ x)).toProd.1
      map_add' := fun x y ↦ by
        change (Φ (CentralExtLieAlgebra.incl (x + y))).toProd.1 = _
        rw [CentralExtLieAlgebra.incl_add, map_add]; rfl
      map_smul' := fun c x ↦ by
        change (Φ (CentralExtLieAlgebra.incl (c • x))).toProd.1 = _
        rw [CentralExtLieAlgebra.incl_smul, map_smul]; rfl }
  let ψFun : H₂ →ₗ[ℝ] H₁ :=
    { toFun := fun y ↦ (Φ.symm (incl₂ y)).toProd.1
      map_add' := fun x y ↦ by
        change (Φ.symm (CentralExtLieAlgebra.incl (x + y))).toProd.1 = _
        rw [CentralExtLieAlgebra.incl_add, map_add]; rfl
      map_smul' := fun c x ↦ by
        change (Φ.symm (CentralExtLieAlgebra.incl (c • x))).toProd.1 = _
        rw [CentralExtLieAlgebra.incl_smul, map_smul]; rfl }
  have hΦ_incl : ∀ x : H₁, Φ (incl₁ x) = incl₂ (φFun x) := fun x ↦ by
    ext
    · rfl
    · exact hmap_H x
  have hΦs_incl : ∀ y : H₂, Φ.symm (incl₂ y) = incl₁ (ψFun y) := fun y ↦ by
    ext
    · rfl
    · exact hmap_symm_H y
  let eLin : H₁ ≃ₗ[ℝ] H₂ :=
    { toFun := φFun, invFun := ψFun, map_add' := φFun.map_add', map_smul' := φFun.map_smul'
      left_inv := fun x ↦ by
        have h := congrArg (fun u ↦ u.toProd.1) (Φ.symm_apply_apply (incl₁ x))
        rwa [hΦ_incl, hΦs_incl] at h
      right_inv := fun y ↦ by
        have h := congrArg (fun u ↦ u.toProd.1) (Φ.apply_symm_apply (incl₂ y))
        rwa [hΦs_incl, hΦ_incl] at h }
  let eH : H₁ ≃ₗᵢ[ℝ] H₂ := LinearIsometryEquiv.mk eLin fun x ↦ by
    have hsq : ‖incl₂ (φFun x)‖ ^ 2 = ‖incl₁ x‖ ^ 2 := by rw [← hΦ_incl, Φ.norm_map]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.inner_eq] at hsq
    simp only [incl₁, incl₂, CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd,
      mul_zero, add_zero, real_inner_self_eq_norm_sq] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have heH_apply : ∀ x : H₁, eH x = φFun x := fun _ ↦ rfl
  have heH_lie : IsIsometricLieEquiv eH := fun x y ↦ by
    have hbr := congrArg (fun u ↦ u.toProd.1) (hΦ (incl₁ x) (incl₁ y))
    have hdecomp : ⁅incl₁ x, incl₁ y⁆ =
        incl₁ ⁅x, y⁆ + centralExtTwoForm S₁ hS₁ hbij₁ ![x, y] • CentralExtLieAlgebra.xi := by
      ext <;> simp [incl₁]
    rw [hdecomp, map_add, map_smul, hΦ_incl, hΦ_incl, hΦxi] at hbr
    simp only [incl₂, CentralExtLieAlgebra.add_fst, CentralExtLieAlgebra.smul_fst,
      CentralExtLieAlgebra.xi_fst, smul_zero, add_zero, CentralExtLieAlgebra.bracket_fst,
      CentralExtLieAlgebra.incl_fst, heH_apply, φFun, LinearMap.coe_mk, AddHom.coe_mk] at hbr ⊢
    exact hbr
  have hμ_pull : ∀ x y : H₁,
      centralExtTwoForm S₂ hS₂ hbij₂ ![eH x, eH y] =
        ε * centralExtTwoForm S₁ hS₁ hbij₁ ![x, y] := fun x y ↦ by
    have hbr := congrArg (fun u ↦ u.toProd.2) (hΦ (incl₁ x) (incl₁ y))
    have hdecomp : ⁅incl₁ x, incl₁ y⁆ =
        incl₁ ⁅x, y⁆ + centralExtTwoForm S₁ hS₁ hbij₁ ![x, y] • CentralExtLieAlgebra.xi := by
      ext <;> simp [incl₁]
    rw [hdecomp, map_add, map_smul, hΦ_incl, hΦ_incl, hΦ_incl, hΦxi] at hbr
    dsimp only [incl₂] at hbr
    simp only [CentralExtLieAlgebra.add_snd, CentralExtLieAlgebra.incl_snd,
      CentralExtLieAlgebra.smul_snd, CentralExtLieAlgebra.xi_snd, mul_one, zero_add,
      CentralExtLieAlgebra.bracket_snd, CentralExtLieAlgebra.incl_fst, heH_apply, φFun,
      LinearMap.coe_mk, AddHom.coe_mk] at hbr ⊢
    linarith
  have hinv_conj : ∀ x : H₁, eS₂.symm (eH x) = ε • eH (eS₁.symm x) := fun x ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    obtain ⟨y, rfl⟩ := eH.surjective w; have hp := hμ_pull x y
    rw [centralExtTwoForm_apply, centralExtTwoForm_apply] at hp
    rw [real_inner_smul_left, eH.inner_map_map]; linarith
  have hconj_ε : ∀ x : H₁, eH (S₁ x) = (ε • S₂) (eH x) := fun x ↦ by
    have hS := congrArg S₂ (hinv_conj (S₁ x))
    rw [show eS₁.symm (S₁ x) = x from eS₁.symm_apply_apply x,
      show S₂ (eS₂.symm (eH (S₁ x))) = eH (S₁ x) from eS₂.apply_symm_apply _, map_smul] at hS
    exact hS
  rcases hε with rfl | rfl
  · left; exact ⟨eH, heH_lie, fun x ↦ by simpa using hconj_ε x⟩
  · right; exact ⟨eH, heH_lie, fun x ↦ by simpa using hconj_ε x⟩

private lemma centralExtEquiv_of_equivEnds {H₁ H₂ : Type*}
    [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁] [FiniteDimensional ℝ H₁]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂] [FiniteDimensional ℝ H₂]
    {S₁ : H₁ →ₗ[ℝ] H₁} (hS₁ : IsSkewSymmetric S₁) (hbij₁ : Function.Bijective S₁)
    (hμ₁ : IsClosedForm (centralExtTwoForm S₁ hS₁ hbij₁))
    {S₂ : H₂ →ₗ[ℝ] H₂} (hS₂ : IsSkewSymmetric S₂) (hbij₂ : Function.Bijective S₂)
    (hμ₂ : IsClosedForm (centralExtTwoForm S₂ hS₂ hbij₂)) {r : ℝ} (hr : 0 < r)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (eH : H₁ ≃ₗᵢ[ℝ] H₂) (heH : IsIsometricLieEquiv eH)
    (hconj : ∀ x : H₁, eH (S₁ x) = (ε • S₂) (eH x)) :
    ∃ (Φ : CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ r hr ≃ₗᵢ[ℝ]
      CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ r hr),
      IsIsometricLieEquiv Φ ∧
      (Φ CentralExtLieAlgebra.xi = CentralExtLieAlgebra.xi ∨
        Φ CentralExtLieAlgebra.xi = -CentralExtLieAlgebra.xi) := by
  let eS₁ := LinearEquiv.ofBijective S₁ hbij₁; let eS₂ := LinearEquiv.ofBijective S₂ hbij₂
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hinv : ∀ x : H₁, eS₂.symm (eH x) = ε • eH (eS₁.symm x) := fun x ↦ by
    apply eS₂.injective
    rw [show eS₂ (eS₂.symm (eH x)) = eH x from eS₂.apply_symm_apply _, map_smul]
    have hc := hconj (eS₁.symm x)
    rw [show S₁ (eS₁.symm x) = x from eS₁.apply_symm_apply x] at hc
    dsimp only [eS₂, LinearEquiv.ofBijective_apply]; rw [hc, LinearMap.smul_apply]
  let ΦLin : CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ r hr ≃ₗ[ℝ]
      CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ r hr :=
    { toFun := fun u ↦ CentralExtLieAlgebra.ofProd (eH u.toProd.1, ε * u.toProd.2)
      invFun := fun v ↦ CentralExtLieAlgebra.ofProd (eH.symm v.toProd.1, ε * v.toProd.2)
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm]
      left_inv := fun _ ↦ by ext <;> simp [← mul_assoc, hε2]
      right_inv := fun _ ↦ by ext <;> simp [← mul_assoc, hε2] }
  let Φ : CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ r hr ≃ₗᵢ[ℝ]
      CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ r hr :=
    LinearIsometryEquiv.mk ΦLin fun u ↦ by
      have hsq : ‖ΦLin u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.inner_eq]
        change ⟪eH u.toProd.1, eH u.toProd.1⟫ + r ^ 2 * (ε * u.toProd.2 * (ε * u.toProd.2)) =
          ⟪u.toProd.1, u.toProd.1⟫ + r ^ 2 * (u.toProd.2 * u.toProd.2)
        rw [eH.inner_map_map, show ε * u.toProd.2 * (ε * u.toProd.2) =
          (ε * ε) * (u.toProd.2 * u.toProd.2) by ring, hε2, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨Φ, fun u v ↦ ?_, ?_⟩
  · ext
    · exact heH u.toProd.1 v.toProd.1
    · change ε * centralExtTwoForm S₁ hS₁ hbij₁ ![u.toProd.1, v.toProd.1] =
        centralExtTwoForm S₂ hS₂ hbij₂ ![eH u.toProd.1, eH v.toProd.1]
      rw [centralExtTwoForm_apply, centralExtTwoForm_apply, hinv, real_inner_smul_left,
        eH.inner_map_map]; ring
  · rcases hε with rfl | rfl
    · left; ext <;> simp [Φ, ΦLin]
    · right; ext <;> simp [Φ, ΦLin]

/-- Equivalence of `centralExtTwoForm S₁` and `centralExtTwoForm S₂` up to sign under an
isometric Lie equivalence `e : H₁ ≃ₗᵢ[ℝ] H₂` intertwining `S₁` and `±S₂`. -/
theorem centralExtEquiv_iff_areEquivalentEnds {H₁ H₂ : Type*}
    [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁] [FiniteDimensional ℝ H₁]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂] [FiniteDimensional ℝ H₂]
    {S₁ : H₁ →ₗ[ℝ] H₁} (hS₁ : IsSkewSymmetric S₁) (hbij₁ : Function.Bijective S₁)
    (hμ₁ : IsClosedForm (centralExtTwoForm S₁ hS₁ hbij₁))
    {S₂ : H₂ →ₗ[ℝ] H₂} (hS₂ : IsSkewSymmetric S₂) (hbij₂ : Function.Bijective S₂)
    (hμ₂ : IsClosedForm (centralExtTwoForm S₂ hS₂ hbij₂)) {r : ℝ} (hr : 0 < r) :
    (∃ (Φ : CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ r hr ≃ₗᵢ[ℝ]
        CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ r hr),
        IsIsometricLieEquiv Φ ∧
        (Φ CentralExtLieAlgebra.xi = CentralExtLieAlgebra.xi ∨
          Φ CentralExtLieAlgebra.xi = -CentralExtLieAlgebra.xi)) ↔
      AreEquivalentEnds S₁ S₂ ∨ AreEquivalentEnds S₁ (-S₂) := by
  refine ⟨fun ⟨Φ, hΦ, hxi⟩ ↦ centralExtEquiv_to_equivEnds hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂ hr Φ hΦ hxi,
    fun h ↦ ?_⟩
  rcases h with ⟨eH, heH, hc⟩ | ⟨eH, heH, hc⟩
  · exact centralExtEquiv_of_equivEnds hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂ hr 1 (Or.inl rfl) eH heH
      (fun x ↦ by simpa using hc x)
  · exact centralExtEquiv_of_equivEnds hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂ hr (-1) (Or.inr rfl) eH heH
      (fun x ↦ by simpa using hc x)

/-- Full isometric-isomorphism characterization for central extensions `H ⊕_μ ℝξ` associated to
invertible skew-symmetric endomorphisms: any isometric Lie equivalence automatically preserves `ξ`
up to sign, so isometric Lie isomorphism is equivalent to `AreEquivalentEnds S₁ (±S₂)`. -/
theorem centralExt_isIsometricLieIsomorphic_iff_areEquivalentEnds {H₁ H₂ : Type*}
    [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁] [FiniteDimensional ℝ H₁]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂] [FiniteDimensional ℝ H₂]
    {S₁ : H₁ →ₗ[ℝ] H₁} (hS₁ : IsSkewSymmetric S₁) (hbij₁ : Function.Bijective S₁)
    (hμ₁ : IsClosedForm (centralExtTwoForm S₁ hS₁ hbij₁))
    {S₂ : H₂ →ₗ[ℝ] H₂} (hS₂ : IsSkewSymmetric S₂) (hbij₂ : Function.Bijective S₂)
    (hμ₂ : IsClosedForm (centralExtTwoForm S₂ hS₂ hbij₂)) {r : ℝ} (hr : 0 < r) :
    IsIsometricLieIsomorphic
      (CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ r hr)
      (CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ r hr) ↔
      AreEquivalentEnds S₁ S₂ ∨ AreEquivalentEnds S₁ (-S₂) := by
  rw [← centralExtEquiv_iff_areEquivalentEnds hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂ hr]
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨Φ, hΦ, ?_⟩, fun ⟨Φ, hΦ, _⟩ ↦ ⟨Φ, hΦ⟩⟩
  have hmem : Φ CentralExtLieAlgebra.xi ∈ (LieAlgebra.center ℝ
      (CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ r hr)).toSubmodule := by
    rw [← hΦ.map_center]; exact ⟨CentralExtLieAlgebra.xi, CentralExtLieAlgebra.xi_mem_center, rfl⟩
  rw [center_centralExtLieAlgebra_eq_span_xi hS₂ hbij₂ hμ₂ hr, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hnorm : |c| = 1 := by
    have hn : ‖Φ CentralExtLieAlgebra.xi‖ = ‖(CentralExtLieAlgebra.xi :
        CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ r hr)‖ := Φ.norm_map _
    rw [← hc, norm_smul, Real.norm_eq_abs, CentralExtLieAlgebra.norm_xi,
      CentralExtLieAlgebra.norm_xi] at hn
    exact mul_right_cancel₀ hr.ne' (by linarith)
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with rfl | rfl
  · left; simpa using hc.symm
  · right; simpa using hc.symm

/-- **Remark 3.1 (Sasakian bridge)**: if `S` is a parallel skew-symmetric complex structure
(`S (S x) = -x`) on a real metric Lie algebra `H`, then `(centralExtEnd S, xi)` is a Sasakian
structure on the unit-`ξ` central extension `CentralExtLieAlgebra H μ hμ 1 zero_lt_one`. -/
theorem centralExtEnd_isSasakianStructure {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S) (hbij : Function.Bijective S)
    (hpar : IsParallelEnd S) (hJ : ∀ x : H, S (S x) = -x)
    (hμ : IsClosedForm (centralExtTwoForm S hS hbij)) :
    IsSasakianStructure
      (centralExtEnd (μ := centralExtTwoForm S hS hbij) (hμ := hμ) (r := 1) (hr := zero_lt_one) S)
      (CentralExtLieAlgebra.xi (H := H) (μ := centralExtTwoForm S hS hbij)
        (hμ := hμ) (r := 1) (hr := zero_lt_one)) := by
  let eS := LinearEquiv.ofBijective S hbij
  have hend : ∀ w : H, endOfTwoForm (centralExtTwoForm S hS hbij) w = (-2 : ℝ) • eS.symm w :=
    fun w ↦ by rw [centralExtTwoForm, endOfTwoForm_twoFormOfEnd]; rfl
  have h1 : ∀ x : H, eS.symm (S x) = x := eS.symm_apply_apply
  have h2 : ∀ x : H, S (eS.symm x) = x := eS.apply_symm_apply
  refine ⟨CentralExtLieAlgebra.norm_xi, ?_, ?_, ?_, ?_⟩
  · intro u v; simp only [CentralExtLieAlgebra.inner_eq, centralExtEnd_fst, centralExtEnd_snd]
    have := hS u.toProd.1 v.toProd.1; ring_nf; linarith
  · ext <;> simp
  · intro u; ext
    · simp [hJ u.toProd.1]
    · simp [CentralExtLieAlgebra.inner_eq]
  · intro u v; ext
    · have hp0 := LinearMap.congr_fun (hpar u.toProd.1) v.toProd.1
      rw [covariantDerivEnd_apply, LinearMap.zero_apply, sub_eq_zero] at hp0
      simp only [covariantDerivEnd_apply, CentralExtLieAlgebra.sub_fst,
        CentralExtLieAlgebra.metricLeviCivita_eq, CentralExtLieAlgebra.toProd_ofProd,
        centralExtEnd_fst, centralExtEnd_snd, hend, zero_smul, add_zero, map_sub, map_smul,
        map_add, h1, h2, CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.xi_fst,
        CentralExtLieAlgebra.xi_snd, CentralExtLieAlgebra.smul_fst, inner_zero_left,
        one_pow, one_mul, zero_add, hp0]
      module
    · simp only [covariantDerivEnd_apply, CentralExtLieAlgebra.sub_snd,
        CentralExtLieAlgebra.metricLeviCivita_eq, CentralExtLieAlgebra.toProd_ofProd,
        centralExtEnd_fst, centralExtEnd_snd, sub_zero, centralExtTwoForm_apply,
        CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.xi_fst, CentralExtLieAlgebra.xi_snd,
        CentralExtLieAlgebra.smul_snd, inner_zero_left, one_pow, one_mul, zero_add, mul_one]
      have hsk := hS (eS.symm u.toProd.1) v.toProd.1; rw [h2] at hsk
      change 1 / 2 * (-2 * ⟪eS.symm u.toProd.1, S v.toProd.1⟫) = _; linarith

end EndEquiv

end Papers.arxiv_2012_11054

end
