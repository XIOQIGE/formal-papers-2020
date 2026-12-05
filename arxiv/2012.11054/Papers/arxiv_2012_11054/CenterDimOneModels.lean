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

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2012_11054.CentralExtension
public import Papers.arxiv_2012_11054.CentralExtensionRigidity
public import Papers.arxiv_2012_11054.FourDimParallel

/-!
# Concrete $4$-Dimensional Base Models, Table 1 Central Extensions, and Example 1

Formalizes `wedgeOneForms`, concrete $4$-dimensional `GramLieAlgebra 4` models and parallel
skew-symmetric endomorphisms for all eight families of Table 1 in
`arXiv:2012.11054`, their $5$-dimensional unit-$\xi$ central extensions `Table1Row1` through
`Table1Row8` (Theorem 3.1), strict CKY tensors, $1$-dimensional
centers, CKY rigidity (Theorem 6.2), Sasakian specializations (`a₁ = a₂ = 1` / `c = 1`, Remark 3.1),
Table 1 $2$-forms, and Example 1 with its printed-coefficient counterexample.

## Main declarations

* `Papers.arxiv_2012_11054.wedgeOneForms`, `basisOneForm`, `centralExtBasis`, `twoForm_ext_basis`.
* `Papers.arxiv_2012_11054.FinLieData`, `FinLieCarrier`, `MetricFinLie`.
* `Papers.arxiv_2012_11054.re2Lie`..`abelian4Lie`, `re2End`..`abelian4End`.
* `Papers.arxiv_2012_11054.Table1Row1`..`Table1Row8` and `table1Row1End`..`table1Row8End`.
* `Papers.arxiv_2012_11054.example1_brackets`, `example1_twoForm`,
  `example1_printed_coeff_counterexample`.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 3, Example 1, Table 1, and Remark 3.1.

## Formalization Notes

* Example 1 (`\label{Re2}`, line 425): `$Se_1=f_1$, $Se_2=a_2f_2$` omits the factor `a_1` in
  `S e_1 = a_1 f_1` needed for `[e_1, f_1]_μ = 2 t a_1^{-1} ξ`, refuted at `(t, a₁, a₂) = (1, 2, 1)`
  in `example1_printed_coeff_counterexample`.
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 1. Wedge Product of $1$-Forms and Coordinate Dual Coframes -/

section WedgeOneForms

section
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- Exterior wedge product `α ∧ β` of continuous `1`-forms:
`(α ∧ β)(x, y) = α(x) β(y) - α(y) β(x)`. -/
def wedgeOneForms (α β : L [⋀^Fin 1]→L[ℝ] ℝ) : L [⋀^Fin 2]→L[ℝ] ℝ := α.wedge β

@[simp, grind =] theorem wedgeOneForms_apply (α β : L [⋀^Fin 1]→L[ℝ] ℝ) (x y : L) :
    wedgeOneForms α β ![x, y] = α ![x] * β ![y] - α ![y] * β ![x] :=
  ContinuousAlternatingMap.wedge_apply_one_one α β x y
@[simp] theorem wedgeOneForms_add_left (α₁ α₂ β : L [⋀^Fin 1]→L[ℝ] ℝ) :
    wedgeOneForms (α₁ + α₂) β = wedgeOneForms α₁ β + wedgeOneForms α₂ β :=
  ContinuousAlternatingMap.wedge_add_left α₁ α₂ β
@[simp] theorem wedgeOneForms_add_right (α β₁ β₂ : L [⋀^Fin 1]→L[ℝ] ℝ) :
    wedgeOneForms α (β₁ + β₂) = wedgeOneForms α β₁ + wedgeOneForms α β₂ :=
  ContinuousAlternatingMap.wedge_add_right α β₁ β₂
@[simp] theorem wedgeOneForms_smul_left (c : ℝ) (α β : L [⋀^Fin 1]→L[ℝ] ℝ) :
    wedgeOneForms (c • α) β = c • wedgeOneForms α β :=
  ContinuousAlternatingMap.wedge_smul_left c α β
@[simp] theorem wedgeOneForms_smul_right (c : ℝ) (α β : L [⋀^Fin 1]→L[ℝ] ℝ) :
    wedgeOneForms α (c • β) = c • wedgeOneForms α β :=
  ContinuousAlternatingMap.wedge_smul_right c α β

end

theorem pullbackFormEquiv_wedgeOneForms {L₁ L₂ : Type*}
    [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (e : L₁ ≃ₗᵢ[ℝ] L₂) (α β : L₂ [⋀^Fin 1]→L[ℝ] ℝ) :
    pullbackFormEquiv e 2 (wedgeOneForms α β) =
      wedgeOneForms (pullbackFormEquiv e 1 α) (pullbackFormEquiv e 1 β) :=
  (ContinuousAlternatingMap.wedge_compContinuousLinearMap e.toContinuousLinearMap α β).symm

/-- Coordinate dual `1`-form `eⁱ` associated to a basis `b`, satisfying `eⁱ(bⱼ) = δᵢⱼ`. -/
def basisOneForm {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {ι : Type*} (b : Module.Basis ι ℝ L) (i : ι) : L [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ L ℝ (0 : Fin 1) (b.coord i).toContinuousLinearMap

@[simp] theorem basisOneForm_apply {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {ι : Type*} (b : Module.Basis ι ℝ L) (i : ι) (x : L) :
    basisOneForm b i ![x] = b.repr x i := by
  simp only [basisOneForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]

theorem basisOneForm_apply_basis {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℝ L) (i j : ι) :
    basisOneForm b i ![b j] = if i = j then 1 else 0 := by
  simp only [basisOneForm_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

theorem coordOneFormBasis_eq_basisOneForm {n : ℕ} {L₀ : Type*} [LieRing L₀] [LieAlgebra ℝ L₀]
    {b : Module.Basis (Fin n) ℝ L₀} {G : Matrix (Fin n) (Fin n) ℝ} {hG : G.PosDef}
    (i : Fin n) :
    GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) i =
      basisOneForm GramLieAlgebra.basis i := by
  ext v; have hv : v = ![v 0] := by ext k; fin_cases k; rfl
  have u0 : ∀ x y : GramLieAlgebra n L₀ b G hG, Function.update ![x] 0 y = ![y] := fun _ _ ↦ by
    ext k; fin_cases k; rfl
  have hlin : ∀ (ω : (GramLieAlgebra n L₀ b G hG) [⋀^Fin 1]→L[ℝ] ℝ) z, ω ![z] =
      ∑ j : Fin n, GramLieAlgebra.basis.repr z j * ω ![GramLieAlgebra.basis j] := fun ω z ↦ by
    let g : GramLieAlgebra n L₀ b G hG →ₗ[ℝ] ℝ :=
      ⟨⟨fun x ↦ ω ![x], fun x y ↦ by simpa only [u0] using ω.map_update_add ![x] 0 x y⟩,
        fun c x ↦ by
          simpa only [u0, smul_eq_mul, RingHom.id_apply] using ω.map_update_smul ![x] 0 c x⟩
    change g z = _; conv_lhs => rw [← GramLieAlgebra.basis.sum_repr z]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [g.map_smul]; rfl
  rw [hv, hlin, hlin]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.single_apply, eq_comm]

theorem wedgeOneForms_basisOneForm_apply {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] [FiniteDimensional ℝ L] {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι ℝ L) (p q i j : ι) :
    wedgeOneForms (basisOneForm b p) (basisOneForm b q) ![b i, b j] =
      (if p = i then 1 else 0) * (if q = j then 1 else 0) -
        (if p = j then 1 else 0) * (if q = i then 1 else 0) := by
  simp only [wedgeOneForms_apply, basisOneForm_apply_basis]

theorem wedgeOneForms_coordOneFormBasis_apply {n : ℕ} {L₀ : Type*} [LieRing L₀]
    [LieAlgebra ℝ L₀] {b : Module.Basis (Fin n) ℝ L₀} {G : Matrix (Fin n) (Fin n) ℝ}
    {hG : G.PosDef} (p q i j : Fin n) :
    wedgeOneForms (GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) p)
        (GramLieAlgebra.coordOneFormBasis q) ![GramLieAlgebra.basis i, GramLieAlgebra.basis j] =
      (if p = i then 1 else 0) * (if q = j then 1 else 0) -
        (if p = j then 1 else 0) * (if q = i then 1 else 0) := by
  simp only [wedgeOneForms_apply, GramLieAlgebra.coordOneFormBasis_apply_basis]

private lemma twoForm_apply_sum_basis {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ω : L [⋀^Fin 2]→L[ℝ] ℝ) (x y : L) :
    ω ![x, y] = ∑ i : Fin n, ∑ j : Fin n, b.repr x i * b.repr y j * ω ![b i, b j] := by
  have u0 : ∀ a c d : L, Function.update ![a, d] 0 c = ![c, d] := fun _ _ _ ↦ by
    ext k; fin_cases k <;> rfl
  have u1 : ∀ a c d : L, Function.update ![a, c] 1 d = ![a, d] := fun _ _ _ ↦ by
    ext k; fin_cases k <;> rfl
  have hlin : ∀ (F : L → ℝ), (∀ u v, F (u + v) = F u + F v) →
      (∀ (c : ℝ) u, F (c • u) = c * F u) → ∀ z, F z = ∑ i : Fin n, b.repr z i * F (b i) :=
    fun F ha hs z ↦ by
      let g : L →ₗ[ℝ] ℝ := ⟨⟨F, ha⟩, hs⟩
      change g z = _; conv_lhs => rw [← b.sum_repr z]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [g.map_smul]; rfl
  rw [hlin (fun u ↦ ω ![u, y]) (fun u v ↦ by simpa only [u0] using ω.map_update_add ![u, y] 0 u v)
    (fun c u ↦ by simpa only [u0, smul_eq_mul] using ω.map_update_smul ![u, y] 0 c u) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hlin (fun v ↦ ω ![b i, v])
    (fun v w ↦ by simpa only [u1] using ω.map_update_add ![b i, v] 1 v w)
    (fun c v ↦ by simpa only [u1, smul_eq_mul] using ω.map_update_smul ![b i, v] 1 c v) y,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Extensionality for alternating `2`-forms on a finite basis `b`: equality on `![b i, b j]`
for `i < j` implies equality of forms. -/
theorem twoForm_ext_basis {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ω₁ ω₂ : L [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ i j : Fin n, i < j → ω₁ ![b i, b j] = ω₂ ![b i, b j]) : ω₁ = ω₂ := by
  have hsw : ∀ (ω : L [⋀^Fin 2]→L[ℝ] ℝ) (u v : L), ω ![u, v] = -ω ![v, u] := fun ω u v ↦ by
    have hm := ω.map_perm ![v, u] (Equiv.swap (0 : Fin 2) 1)
    have hc : ![v, u] ∘ Equiv.swap (0 : Fin 2) 1 = ![u, v] := by ext k; fin_cases k <;> rfl
    rw [hc, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hm; simpa using hm
  have hall : ∀ i j : Fin n, ω₁ ![b i, b j] = ω₂ ![b i, b j] := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h i j hij
    · simp only [ω₁.map_eq_zero_of_eq ![b i, b i] (i := 0) (j := 1) rfl (by decide),
        ω₂.map_eq_zero_of_eq ![b i, b i] (i := 0) (j := 1) rfl (by decide)]
    · rw [hsw ω₁, hsw ω₂, h j i hji]
  ext v; have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  rw [hv, twoForm_apply_sum_basis b ω₁, twoForm_apply_sum_basis b ω₂]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hall i j]

section
variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
  [FiniteDimensional ℝ H] {μ : H [⋀^Fin 2]→L[ℝ] ℝ} {hμ : IsClosedForm μ}

/-- Canonical `5`-element basis `{e₁, f₁, e₂, f₂, ξ}` of `CentralExtLieAlgebra H μ hμ 1 zero_lt_one`
induced by a `4`-element basis `b` of `H`. -/
def centralExtBasis (b : Module.Basis (Fin 4) ℝ H) :
    Module.Basis (Fin 5) ℝ (CentralExtLieAlgebra H μ hμ 1 zero_lt_one) :=
  let e : CentralExtLieAlgebra H μ hμ 1 zero_lt_one ≃ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun u ↦ ![b.repr u.toProd.1 0, b.repr u.toProd.1 1,
        b.repr u.toProd.1 2, b.repr u.toProd.1 3, u.toProd.2]
      invFun := fun v ↦ CentralExtLieAlgebra.ofProd
        (v 0 • b 0 + v 1 • b 1 + v 2 • b 2 + v 3 • b 3, v 4)
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp
      left_inv := fun u ↦ CentralExtLieAlgebra.ext (by
        have hs := b.sum_repr u.toProd.1; rw [Fin.sum_univ_four] at hs
        rw [CentralExtLieAlgebra.toProd_ofProd]
        simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, add_assoc] using hs) rfl
      right_inv := fun _ ↦ by ext k; fin_cases k <;> simp [CentralExtLieAlgebra.toProd_ofProd] }
  (Pi.basisFun ℝ (Fin 5)).map e.symm

@[simp] theorem centralExtBasis_castSucc (b : Module.Basis (Fin 4) ℝ H) (i : Fin 4) :
    centralExtBasis (hμ := hμ) b i.castSucc = CentralExtLieAlgebra.incl (b i) := by
  fin_cases i <;> apply CentralExtLieAlgebra.ext <;> simp [centralExtBasis]
@[simp] theorem centralExtBasis_four (b : Module.Basis (Fin 4) ℝ H) :
    centralExtBasis (hμ := hμ) b 4 = CentralExtLieAlgebra.xi := by
  apply CentralExtLieAlgebra.ext <;> simp [centralExtBasis]
@[simp] theorem centralExtBasis_zero (b : Module.Basis (Fin 4) ℝ H) :
    centralExtBasis (hμ := hμ) b 0 = CentralExtLieAlgebra.incl (b 0) := centralExtBasis_castSucc b 0
@[simp] theorem centralExtBasis_one (b : Module.Basis (Fin 4) ℝ H) :
    centralExtBasis (hμ := hμ) b 1 = CentralExtLieAlgebra.incl (b 1) := centralExtBasis_castSucc b 1
@[simp] theorem centralExtBasis_two (b : Module.Basis (Fin 4) ℝ H) :
    centralExtBasis (hμ := hμ) b 2 = CentralExtLieAlgebra.incl (b 2) := centralExtBasis_castSucc b 2
@[simp] theorem centralExtBasis_three (b : Module.Basis (Fin 4) ℝ H) :
    centralExtBasis (hμ := hμ) b 3 = CentralExtLieAlgebra.incl (b 3) := centralExtBasis_castSucc b 3

end

end WedgeOneForms

/-! ### 2. Coordinate-Basis Metric Lie Algebra Builder `MetricFinLie` -/

section MetricFinLieBuilder

/-- Raw coordinate data for an `n`-dimensional real Lie algebra on `Fin n → ℝ`. -/
structure FinLieData (n : ℕ) where
  /-- Coordinate Lie bracket `(u, v) ↦ [u, v]` on `Fin n → ℝ`. -/
  br : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
  add_left : ∀ u₁ u₂ v k, br (u₁ + u₂) v k = br u₁ v k + br u₂ v k
  smul_left : ∀ c u v k, br (c • u) v k = c * br u v k
  add_right : ∀ u v₁ v₂ k, br u (v₁ + v₂) k = br u v₁ k + br u v₂ k
  smul_right : ∀ c u v k, br u (c • v) k = c * br u v k
  self : ∀ u k, br u u k = 0
  jacobi : ∀ u v w k, br u (br v w) k + br v (br w u) k + br w (br u v) k = 0

/-- Construct `FinLieData n` from a single bundled bilinearity/alternation/Jacobi identity. -/
def FinLieData.mkFin {n : ℕ} (br : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ∀ u₁ u₂ v w c k,
      br (u₁ + u₂) v k = br u₁ v k + br u₂ v k ∧
      br (c • u₁) v k = c * br u₁ v k ∧
      br u₁ (u₂ + v) k = br u₁ u₂ k + br u₁ v k ∧
      br u₁ (c • v) k = c * br u₁ v k ∧ br u₁ u₁ k = 0 ∧
      br u₁ (br v w) k + br v (br w u₁) k + br w (br u₁ v) k = 0) : FinLieData n where
  br := br
  add_left u₁ u₂ v k := (h u₁ u₂ v v 0 k).1
  smul_left c u v k := (h u u v v c k).2.1
  add_right u v₁ v₂ k := (h u v₁ v₂ v₂ 0 k).2.2.1
  smul_right c u v k := (h u u v v c k).2.2.2.1
  self u k := (h u u u u 0 k).2.2.2.2.1
  jacobi u v w k := (h u u v w 0 k).2.2.2.2.2

@[simp] theorem FinLieData.mkFin_br {n : ℕ} (br : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ∀ u₁ u₂ v w c k,
      br (u₁ + u₂) v k = br u₁ v k + br u₂ v k ∧
      br (c • u₁) v k = c * br u₁ v k ∧
      br u₁ (u₂ + v) k = br u₁ u₂ k + br u₁ v k ∧
      br u₁ (c • v) k = c * br u₁ v k ∧ br u₁ u₁ k = 0 ∧
      br u₁ (br v w) k + br v (br w u₁) k + br w (br u₁ v) k = 0) :
    (FinLieData.mkFin br h).br = br := by unfold FinLieData.mkFin; rfl

/-- Underlying `n`-dimensional real Lie algebra on `Fin n → ℝ` associated to `d : FinLieData n`. -/
@[ext]
structure FinLieCarrier {n : ℕ} (_d : FinLieData n) : Type where
  /-- Coordinate vector in `Fin n → ℝ`. -/
  toFun : Fin n → ℝ

namespace FinLieCarrier

variable {n : ℕ} {d : FinLieData n}

instance instAdd : Add (FinLieCarrier d) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
instance instZero : Zero (FinLieCarrier d) := ⟨⟨0⟩⟩
instance instNeg : Neg (FinLieCarrier d) := ⟨fun u ↦ ⟨-u.toFun⟩⟩
instance instSMul : SMul ℝ (FinLieCarrier d) := ⟨fun c u ↦ ⟨c • u.toFun⟩⟩

@[simp] theorem add_toFun (u v : FinLieCarrier d) (k : Fin n) :
    (u + v).toFun k = u.toFun k + v.toFun k := rfl
@[simp] theorem zero_toFun (k : Fin n) : (0 : FinLieCarrier d).toFun k = 0 := rfl
@[simp] theorem neg_toFun (u : FinLieCarrier d) (k : Fin n) : (-u).toFun k = -u.toFun k := rfl
@[simp] theorem smul_toFun (c : ℝ) (u : FinLieCarrier d) (k : Fin n) :
    (c • u).toFun k = c * u.toFun k := rfl

instance instAddCommGroup : AddCommGroup (FinLieCarrier d) where
  add_assoc _ _ _ := by ext k; exact add_assoc _ _ _
  zero_add _ := by ext k; exact zero_add _
  add_zero _ := by ext k; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext k; exact neg_add_cancel _
  add_comm _ _ := by ext k; exact add_comm _ _

instance instModule : Module ℝ (FinLieCarrier d) where
  one_smul _ := by ext k; exact one_mul _
  mul_smul _ _ _ := by ext k; exact mul_assoc _ _ _
  smul_zero _ := by ext k; exact mul_zero _
  smul_add _ _ _ := by ext k; exact mul_add _ _ _
  add_smul _ _ _ := by ext k; exact add_mul _ _ _
  zero_smul _ := by ext k; exact zero_mul _

private lemma br_skew (d : FinLieData n) (u v : Fin n → ℝ) (k : Fin n) :
    d.br v u k = -d.br u v k := by
  have h := d.self (u + v) k
  rw [d.add_left, d.add_right, d.add_right, d.self, d.self, zero_add, add_zero] at h; linarith

instance instLieRing : LieRing (FinLieCarrier d) where
  bracket u v := ⟨d.br u.toFun v.toFun⟩
  add_lie u v w := by ext k; exact d.add_left u.toFun v.toFun w.toFun k
  lie_add u v w := by ext k; exact d.add_right u.toFun v.toFun w.toFun k
  lie_self u := by ext k; exact d.self u.toFun k
  leibniz_lie u v w := by
    ext k; have hj := d.jacobi u.toFun v.toFun w.toFun k
    have h1 := br_skew d (d.br u.toFun v.toFun) w.toFun k
    have hw : d.br w.toFun u.toFun = -d.br u.toFun w.toFun := funext (br_skew d u.toFun w.toFun)
    have h2 : d.br v.toFun (d.br w.toFun u.toFun) k = -d.br v.toFun (d.br u.toFun w.toFun) k := by
      rw [hw]; simpa using d.smul_right (-1 : ℝ) v.toFun (d.br u.toFun w.toFun) k
    change d.br u.toFun (d.br v.toFun w.toFun) k =
      d.br (d.br u.toFun v.toFun) w.toFun k + d.br v.toFun (d.br u.toFun w.toFun) k; linarith

instance instLieAlgebra : LieAlgebra ℝ (FinLieCarrier d) where
  lie_smul c u v := by ext k; exact d.smul_right c u.toFun v.toFun k

@[simp] theorem bracket_toFun (u v : FinLieCarrier d) (k : Fin n) :
    ⁅u, v⁆.toFun k = d.br u.toFun v.toFun k := rfl

/-- Coordinate linear equivalence `FinLieCarrier d ≃ₗ[ℝ] (Fin n → ℝ)`. -/
def linearEquivFun (d : FinLieData n) : FinLieCarrier d ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := toFun; invFun := mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Standard coordinate basis of `FinLieCarrier d`. -/
def basis (d : FinLieData n) : Module.Basis (Fin n) ℝ (FinLieCarrier d) :=
  (Pi.basisFun ℝ (Fin n)).map (linearEquivFun d).symm

@[simp] theorem basis_toFun (d : FinLieData n) (i : Fin n) :
    (basis d i).toFun = Pi.single i (1 : ℝ) := by simp [basis, linearEquivFun]

end FinLieCarrier

/-- Concrete `n`-dimensional real metric Lie algebra built from `d : FinLieData n` and a
positive-definite `n × n` Gram matrix `G`. -/
abbrev MetricFinLie {n : ℕ} (d : FinLieData n) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) : Type :=
  GramLieAlgebra n (FinLieCarrier d) (FinLieCarrier.basis d) G hG

namespace MetricFinLie

variable {n : ℕ} {d : FinLieData n} {G : Matrix (Fin n) (Fin n) ℝ} {hG : G.PosDef}

/-- Canonical coordinate basis of `MetricFinLie d G hG`. -/
def basis : Module.Basis (Fin n) ℝ (MetricFinLie d G hG) := GramLieAlgebra.basis
theorem basis_def : (basis (d := d) (G := G) (hG := hG)) = GramLieAlgebra.basis := by
  unfold basis; rfl

@[simp] theorem inner_basis (i j : Fin n) :
    ⟪(basis (d := d) (G := G) (hG := hG) i), basis j⟫ = G i j := GramLieAlgebra.inner_basis i j

@[simp] theorem toFun_basis (i : Fin n) :
    ((basis (d := d) (G := G) (hG := hG) i).toLie).toFun = Pi.single i (1 : ℝ) := by
  simp [basis_def, FinLieCarrier.basis_toFun]

@[simp] theorem toFun_basis_apply (i k : Fin n) :
    ((basis (d := d) (G := G) (hG := hG) i).toLie).toFun k = if k = i then 1 else 0 := by
  simp [toFun_basis, Pi.single_apply]

theorem bracket_toFun (u v : MetricFinLie d G hG) (k : Fin n) :
    ⁅u, v⁆.toLie.toFun k = d.br u.toLie.toFun v.toLie.toFun k := rfl

theorem ext_coords {u v : MetricFinLie d G hG} (h : ∀ k, u.toLie.toFun k = v.toLie.toFun k) :
    u = v := FinLieCarrier.ext (funext h)

@[simp] theorem toFun_add (u v : MetricFinLie d G hG) (k : Fin n) :
    (u + v).toLie.toFun k = u.toLie.toFun k + v.toLie.toFun k := rfl
@[simp] theorem toFun_sub (u v : MetricFinLie d G hG) (k : Fin n) :
    (u - v).toLie.toFun k = u.toLie.toFun k - v.toLie.toFun k := rfl
@[simp] theorem toFun_neg (u : MetricFinLie d G hG) (k : Fin n) :
    (-u).toLie.toFun k = -u.toLie.toFun k := rfl
@[simp] theorem toFun_smul (c : ℝ) (u : MetricFinLie d G hG) (k : Fin n) :
    (c • u).toLie.toFun k = c * u.toLie.toFun k := rfl
@[simp] theorem toFun_zero (k : Fin n) : (0 : MetricFinLie d G hG).toLie.toFun k = 0 := rfl
@[simp] theorem toFun_ofLie (v : Fin n → ℝ) (k : Fin n) :
    (GramLieAlgebra.ofLie (b := FinLieCarrier.basis d) (G := G) (hG := hG) ⟨v⟩).toLie.toFun k =
      v k := rfl

@[simp] theorem bracket_basis (i j : Fin n) :
    ⁅(basis (d := d) (G := G) (hG := hG) i), (basis (d := d) (G := G) (hG := hG) j)⁆ =
      GramLieAlgebra.ofLie ⟨d.br (Pi.single i 1) (Pi.single j 1)⟩ := by
  apply ext_coords; intro k; rw [bracket_toFun, toFun_basis, toFun_basis, toFun_ofLie]

@[simp] theorem basis_repr_apply (u : MetricFinLie d G hG) (k : Fin n) :
    (basis (d := d) (G := G) (hG := hG)).repr u k = u.toLie.toFun k := by
  rw [basis_def]
  have hb : ∀ i : Fin n, GramLieAlgebra.lieEquiv.toLinearEquiv
      (GramLieAlgebra.basis (b := FinLieCarrier.basis d) (G := G) (hG := hG) i) =
      FinLieCarrier.basis d i := GramLieAlgebra.toLie_basis
  have hu : u = ∑ i : Fin n, u.toLie.toFun i • GramLieAlgebra.basis i := by
    apply GramLieAlgebra.lieEquiv.toLinearEquiv.injective
    rw [map_sum]; simp only [map_smul, hb]; change u.toLie = _
    simpa [FinLieCarrier.basis, FinLieCarrier.linearEquivFun] using
      ((FinLieCarrier.basis d).sum_repr u.toLie).symm
  conv_lhs => rw [hu]
  simp [Finsupp.single_apply]

theorem basisOneForm_basis_apply (p i : Fin n) :
    basisOneForm (basis (d := d) (G := G) (hG := hG)) p ![basis i] = if p = i then 1 else 0 :=
  basisOneForm_apply_basis basis p i

theorem inner_eq (u v : MetricFinLie d G hG) :
    ⟪u, v⟫ = u.toLie.toFun ⬝ᵥ (G *ᵥ v.toLie.toFun) := by
  rw [GramLieAlgebra.inner_eq_dotProduct]
  have heq : ∀ w : MetricFinLie d G hG, (FinLieCarrier.basis d).equivFun w.toLie = w.toLie.toFun :=
    fun w ↦ by ext k; simp [FinLieCarrier.basis, FinLieCarrier.linearEquivFun]
  rw [heq u, heq v]

/-- Canonical block-skew endomorphism `S(e₁) = a₁ f₁, S(f₁) = -a₁ e₁, S(e₂) = a₂ f₂,
S(f₂) = -a₂ e₂` on a `4`-dimensional `MetricFinLie`. -/
def adaptedEnd {d : FinLieData 4} {G : Matrix (Fin 4) (Fin 4) ℝ} {hG : G.PosDef}
    (a₁ a₂ : ℝ) : MetricFinLie d G hG →ₗ[ℝ] MetricFinLie d G hG where
  toFun u :=
    let c := u.toLie.toFun
    GramLieAlgebra.ofLie ⟨![-a₁ * c 1, a₁ * c 0, -a₂ * c 3, a₂ * c 2]⟩
  map_add' u v := by apply ext_coords; intro k; fin_cases k <;> simp <;> ring
  map_smul' r u := by apply ext_coords; intro k; fin_cases k <;> simp <;> ring

@[simp] theorem adaptedEnd_toFun {d : FinLieData 4} {G : Matrix (Fin 4) (Fin 4) ℝ} {hG : G.PosDef}
    (a₁ a₂ : ℝ) (u : MetricFinLie d G hG) :
    (adaptedEnd (d := d) (G := G) (hG := hG) a₁ a₂ u).toLie.toFun =
      ![-a₁ * u.toLie.toFun 1, a₁ * u.toLie.toFun 0,
        -a₂ * u.toLie.toFun 3, a₂ * u.toLie.toFun 2] := by
  unfold adaptedEnd; rfl

theorem adaptedEnd_sq_neg_id {d : FinLieData 4} {G : Matrix (Fin 4) (Fin 4) ℝ} {hG : G.PosDef}
    (x : MetricFinLie d G hG) : adaptedEnd 1 1 (adaptedEnd 1 1 x) = -x := by
  apply ext_coords; intro k; fin_cases k <;> simp

/-- Construct a `FourDimAdaptedBasis` for `adaptedEnd a₁ a₂` on a diagonal `4`-dimensional
`MetricFinLie` with metric `diag(t₁, t₁, t₂, t₂)`. -/
def fourDimAdaptedBasis {d : FinLieData 4} {t₁ t₂ a₁ a₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef} :
    FourDimAdaptedBasis (MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG)
      (adaptedEnd a₁ a₂) t₁ t₂ a₁ a₂ where
  basis := basis
  pairwise_inner_zero i j hij := by rw [inner_basis, Matrix.diagonal_apply]; simp [hij]
  norm_sq_zero := by rw [← real_inner_self_eq_norm_sq, inner_basis]; simp
  norm_sq_one := by rw [← real_inner_self_eq_norm_sq, inner_basis]; simp
  norm_sq_two := by rw [← real_inner_self_eq_norm_sq, inner_basis]; simp
  norm_sq_three := by rw [← real_inner_self_eq_norm_sq, inner_basis]; simp
  map_zero := by apply ext_coords; intro k; fin_cases k <;> simp
  map_one := by apply ext_coords; intro k; fin_cases k <;> simp
  map_two := by apply ext_coords; intro k; fin_cases k <;> simp
  map_three := by apply ext_coords; intro k; fin_cases k <;> simp

@[simp] theorem fourDimAdaptedBasis_basis {d : FinLieData 4} {t₁ t₂ a₁ a₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef} :
    (fourDimAdaptedBasis (d := d) (t₁ := t₁) (t₂ := t₂) (a₁ := a₁) (a₂ := a₂)
      (hG := hG)).basis = basis := by unfold fourDimAdaptedBasis; rfl

theorem basis_bracket_eq {n : ℕ} {d : FinLieData n} {G : Matrix (Fin n) (Fin n) ℝ}
    {hG : G.PosDef} {i j : Fin n} {v : MetricFinLie d G hG}
    (h : ∀ k, d.br (Pi.single i 1) (Pi.single j 1) k = v.toLie.toFun k) :
    ⁅(basis (d := d) (G := G) (hG := hG) i), basis j⁆ = v := by
  apply ext_coords; intro k; rw [bracket_toFun, toFun_basis, toFun_basis, h k]

private def diag4IsometryEquiv {d : FinLieData 4} {t₁ t₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    (f : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (hinv : ∀ u, f (f u) = u)
    (hadd : ∀ u v, f (u + v) = f u + f v) (hsmul : ∀ (c : ℝ) u, f (c • u) = c • f u)
    (hnorm : ∀ u, f u ⬝ᵥ (Matrix.diagonal ![t₁, t₁, t₂, t₂] *ᵥ f u) =
      u ⬝ᵥ (Matrix.diagonal ![t₁, t₁, t₂, t₂] *ᵥ u)) :
    MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG ≃ₗᵢ[ℝ]
      MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG :=
  let eLin : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG ≃ₗ[ℝ]
      MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG :=
    { toFun := fun u ↦ GramLieAlgebra.ofLie ⟨f u.toLie.toFun⟩
      invFun := fun u ↦ GramLieAlgebra.ofLie ⟨f u.toLie.toFun⟩
      map_add' := fun u v ↦ ext_coords fun k ↦ by
        have h : (u + v).toLie.toFun = u.toLie.toFun + v.toLie.toFun :=
          funext fun m ↦ by rw [toFun_add, Pi.add_apply]
        simpa only [toFun_ofLie, toFun_add, h, Pi.add_apply] using congrFun (hadd _ _) k
      map_smul' := fun c u ↦ ext_coords fun k ↦ by
        have h : (c • u).toLie.toFun = c • u.toLie.toFun :=
          funext fun m ↦ by rw [toFun_smul, Pi.smul_apply, smul_eq_mul]
        simpa only [toFun_ofLie, toFun_smul, h, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] using congrFun (hsmul c _) k
      left_inv := fun u ↦ ext_coords fun k ↦ congrFun (hinv u.toLie.toFun) k
      right_inv := fun u ↦ ext_coords fun k ↦ congrFun (hinv u.toLie.toFun) k }
  LinearIsometryEquiv.mk eLin fun u ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq, inner_eq]
    exact hnorm u.toLie.toFun

@[simp] private theorem diag4IsometryEquiv_toFun {d : FinLieData 4} {t₁ t₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef} {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {hinv hadd hsmul hnorm} (u : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG) :
    (diag4IsometryEquiv f hinv hadd hsmul hnorm u).toLie.toFun = f u.toLie.toFun := rfl

end MetricFinLie

end MetricFinLieBuilder

/-! ### 3. General Central-Extension Formulas for `FourDimAdaptedBasis` -/

section AdaptedCentralExt

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
  [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma adaptedBasis_inner_eq {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) (p q : Fin 4) :
    ⟪b.basis p, b.basis q⟫ = if p = q then ![t₁, t₁, t₂, t₂] p else 0 := by
  fin_cases p <;> fin_cases q <;> first
    | exact b.inner_zero_self | exact b.inner_one_self
    | exact b.inner_two_self | exact b.inner_three_self
    | exact b.pairwise_inner_zero _ _ (by decide)

/-- Evaluation of `centralExtTwoForm S hS hbij` on `b.basis i, b.basis j` for a
`FourDimAdaptedBasis H S t₁ t₂ a₁ a₂`. -/
theorem adapted_centralExtTwoForm_basis {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S)
    (hbij : Function.Bijective S) {t₁ t₂ a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) (i j : Fin 4) :
    centralExtTwoForm S hS hbij ![b.basis i, b.basis j] =
      if i = 0 ∧ j = 1 then 2 * t₁ / a₁ else if i = 1 ∧ j = 0 then -(2 * t₁ / a₁)
      else if i = 2 ∧ j = 3 then 2 * t₂ / a₂ else if i = 3 ∧ j = 2 then -(2 * t₂ / a₂)
      else 0 := by
  let eS := LinearEquiv.ofBijective S hbij
  have hinv : ∀ p : Fin 4,
      eS.symm (b.basis p) = (![-a₁⁻¹, a₁⁻¹, -a₂⁻¹, a₂⁻¹] p) • b.basis (![1, 0, 3, 2] p) := by
    intro p; apply eS.injective
    rw [eS.apply_symm_apply, map_smul]; dsimp only [eS, LinearEquiv.ofBijective_apply]
    fin_cases p <;> simp [b.map_zero, b.map_one, b.map_two, b.map_three, smul_smul, ha₁, ha₂]
  rw [centralExtTwoForm_apply]; change -2 * ⟪eS.symm (b.basis i), b.basis j⟫ = _
  rw [hinv i, real_inner_smul_left, adaptedBasis_inner_eq b]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      false_and, and_self, and_false] <;> ring

/-- Exact Table 1 `2`-form expansion of `twoFormOfEnd (centralExtEnd S) _` in the coordinate dual
coframe `{e¹, f¹, e², f²}` of `centralExtBasis b.basis`. -/
theorem adapted_centralExtEnd_twoForm {S : H →ₗ[ℝ] H} {hS : IsSkewSymmetric S}
    {hbij : Function.Bijective S} {hμ : IsClosedForm (centralExtTwoForm S hS hbij)}
    {t₁ t₂ a₁ a₂ : ℝ} (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂)
    (hT_sk : IsSkewSymmetric (centralExtEnd (μ := centralExtTwoForm S hS hbij) (hμ := hμ)
      (r := 1) (hr := zero_lt_one) S)) :
    let B := centralExtBasis (hμ := hμ) b.basis
    twoFormOfEnd (centralExtEnd (μ := centralExtTwoForm S hS hbij) (hμ := hμ)
      (r := 1) (hr := zero_lt_one) S) hT_sk =
      (t₁ * a₁) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        (t₂ * a₂) • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) := by
  intro B; refine twoForm_ext_basis B _ _ fun i j hij ↦ ?_
  rw [twoFormOfEnd_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    wedgeOneForms_basisOneForm_apply, wedgeOneForms_basisOneForm_apply, smul_eq_mul, smul_eq_mul,
    mul_comm t₁ a₁, mul_comm t₂ a₂]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | simp only [B, centralExtBasis_zero, centralExtBasis_one, centralExtBasis_two,
        centralExtBasis_three, centralExtBasis_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        CentralExtLieAlgebra.inner_eq, centralExtEnd_fst, centralExtEnd_snd,
        CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, CentralExtLieAlgebra.xi_fst,
        CentralExtLieAlgebra.xi_snd, b.map_zero, b.map_one, b.map_two, b.map_three, neg_smul,
        real_inner_smul_left, inner_neg_left, adaptedBasis_inner_eq b, inner_zero_right,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val, mul_zero, add_zero, zero_add, mul_one, sub_zero, sub_self,
        neg_zero]

private lemma table1_twoForm_eq {S : H →ₗ[ℝ] H} {hS : IsSkewSymmetric S}
    {hbij : Function.Bijective S} {hμ : IsClosedForm (centralExtTwoForm S hS hbij)}
    {t₁ t₂ a₁ a₂ : ℝ} (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂)
    {T : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ 1 zero_lt_one →ₗ[ℝ]
      CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ 1 zero_lt_one}
    (hTeq : T = centralExtEnd S) (hT : IsSkewSymmetric T)
    {b₀ : Module.Basis (Fin 4) ℝ H} (hb : b₀ = b.basis) :
    let B := centralExtBasis (hμ := hμ) b₀
    twoFormOfEnd T hT = (t₁ * a₁) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
      (t₂ * a₂) • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) := by
  subst hb
  have hT' : IsSkewSymmetric (centralExtEnd (μ := centralExtTwoForm S hS hbij) (hμ := hμ)
      (r := 1) (hr := zero_lt_one) S) := by simpa only [← hTeq] using hT
  have hcongr : twoFormOfEnd T hT = twoFormOfEnd (centralExtEnd S) hT' := by
    ext v; simp [twoFormOfEnd_apply, hTeq]
  rw [hcongr]; exact adapted_centralExtEnd_twoForm b hT'

private lemma centralExt_ckySpace_of_props {S : H →ₗ[ℝ] H} (h4 : Module.finrank ℝ H = 4)
    (hp : IsSkewSymmetric S ∧ Function.Bijective S ∧ IsParallelEnd S)
    (hμ : IsClosedForm (centralExtTwoForm S hp.1 hp.2.1)) :
    let L := CentralExtLieAlgebra H (centralExtTwoForm S hp.1 hp.2.1) hμ 1 zero_lt_one
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) :=
  ckySpace_dim_five_of_isCKYWith_center (by simp [h4])
    (centralExtEnd_isCKYWith (hp.2.2.isKY hp.1) hp.2.1 hμ zero_lt_one)
    CentralExtLieAlgebra.xi_ne_zero CentralExtLieAlgebra.xi_mem_center

end AdaptedCentralExt

/-! ### 4. Concrete $4$-Dimensional Families and Table 1 Central Extensions -/

section Table1Models

/-- Diagonal `4 × 4` positive-definite matrix helper. -/
theorem diag4_posDef {d₀ d₁ d₂ d₃ : ℝ} (h₀ : 0 < d₀) (h₁ : 0 < d₁)
    (h₂ : 0 < d₂) (h₃ : 0 < d₃) : (Matrix.diagonal ![d₀, d₁, d₂, d₃]).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> assumption

/-! #### Row 1: $\mathbb{R} \times \mathfrak{e}(2)$ -/

/-- Coordinate Lie bracket data for `ℝ × e(2)`. -/
def re2Data : FinLieData 4 := FinLieData.mkFin
  (fun u v ↦ ![0, 0, u 0 * v 3 - u 3 * v 0, -(u 0 * v 2 - u 2 * v 0)])
  fun _ _ _ _ _ k ↦ by fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
@[simp] theorem re2Data_br (u v : Fin 4 → ℝ) :
    re2Data.br u v = ![0, 0, u 0 * v 3 - u 3 * v 0, -(u 0 * v 2 - u 2 * v 0)] := by simp [re2Data]

/-- Concrete `4`-dimensional metric Lie algebra `ℝ × e(2)` with metric `diag(t, t, t, t)`. -/
abbrev re2Lie (t : ℝ) (ht : 0 < t) : Type :=
  MetricFinLie re2Data (Matrix.diagonal ![t, t, t, t]) (diag4_posDef ht ht ht ht)
/-- Canonical basis `{e₁, f₁, e₂, f₂}` of `re2Lie t ht`. -/
def re2Basis (t : ℝ) (ht : 0 < t) : Module.Basis (Fin 4) ℝ (re2Lie t ht) := MetricFinLie.basis
theorem re2Basis_def (t : ℝ) (ht : 0 < t) : re2Basis t ht = MetricFinLie.basis := by
  unfold re2Basis; rfl
/-- Parallel skew-symmetric endomorphism `S(e₁) = a₁ f₁, S(e₂) = a₂ f₂` on `re2Lie t ht`. -/
def re2End (t : ℝ) (ht : 0 < t) (a₁ a₂ : ℝ) : re2Lie t ht →ₗ[ℝ] re2Lie t ht :=
  MetricFinLie.adaptedEnd a₁ a₂
@[simp] theorem re2End_apply (t : ℝ) (ht : 0 < t) (a₁ a₂ : ℝ) (u : re2Lie t ht) :
    re2End t ht a₁ a₂ u = MetricFinLie.adaptedEnd a₁ a₂ u := by unfold re2End; rfl

theorem re2End_isCaseRe2 {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsCaseRe2 (re2Lie t ht) (re2End t ht a₁ a₂) := by
  refine ⟨t, a₁, a₂, ht, ha₁, ha₂, MetricFinLie.fourDimAdaptedBasis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [MetricFinLie.fourDimAdaptedBasis_basis]; apply MetricFinLie.basis_bracket_eq
  all_goals intro k; simp only [MetricFinLie.toFun_zero, MetricFinLie.toFun_neg,
    MetricFinLie.toFun_basis_apply]; fin_cases k <;> simp [re2Data]

theorem re2End_props {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsSkewSymmetric (re2End t ht a₁ a₂) ∧ Function.Bijective (re2End t ht a₁ a₂) ∧
      IsParallelEnd (re2End t ht a₁ a₂) :=
  IsFourDimParallelClass.isSkewSymmetric_bijective_parallel <| Or.inl <| re2End_isCaseRe2 ht ha₁ ha₂

theorem re2End_centralExtTwoForm_isClosed {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) : IsClosedForm (centralExtTwoForm (re2End t ht a₁ a₂)
      (re2End_props ht ha₁ ha₂).1 (re2End_props ht ha₁ ha₂).2.1) :=
  (re2End_props ht ha₁ ha₂).2.2.centralExtTwoForm_isClosed _ _

/-- **Table 1, Row 1**: `(ℝ × e(2) ⊕_μ ℝξ, ⟨·,·⟩_t)` with `‖ξ‖ = 1` and `t, a₁, a₂ > 0`. -/
abbrev Table1Row1 (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) : Type :=
  CentralExtLieAlgebra (re2Lie t ht) (centralExtTwoForm (re2End t ht a₁ a₂)
      (re2End_props ht ha₁ ha₂).1 (re2End_props ht ha₁ ha₂).2.1)
    (re2End_centralExtTwoForm_isClosed ht ha₁ ha₂) 1 zero_lt_one

/-- Canonical strict CKY endomorphism `T` on `Table1Row1 t a₁ a₂`. -/
def table1Row1End {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Table1Row1 t a₁ a₂ ht ha₁ ha₂ →ₗ[ℝ] Table1Row1 t a₁ a₂ ht ha₁ ha₂ :=
  centralExtEnd (re2End t ht a₁ a₂)
@[simp] theorem table1Row1End_def {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    table1Row1End ht ha₁ ha₂ = centralExtEnd (re2End t ht a₁ a₂) := by unfold table1Row1End; rfl
theorem table1Row1End_isCKYWith {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsCKYWith (table1Row1End ht ha₁ ha₂) CentralExtLieAlgebra.xi :=
  centralExtEnd_isCKYWith ((re2End_props ht ha₁ ha₂).2.2.isKY (re2End_props ht ha₁ ha₂).1) _ _
    zero_lt_one
theorem table1Row1_center {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (LieAlgebra.center ℝ (Table1Row1 t a₁ a₂ ht ha₁ ha₂)).toSubmodule =
      ℝ ∙ CentralExtLieAlgebra.xi :=
  center_centralExtLieAlgebra_eq_span_xi (re2End_props ht ha₁ ha₂).1 _ _ zero_lt_one
theorem table1Row1_ckySpace {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let L := Table1Row1 t a₁ a₂ ht ha₁ ha₂
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) :=
  centralExt_ckySpace_of_props GramLieAlgebra.finrank (re2End_props ht ha₁ ha₂) _
theorem table1Row1_twoForm {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let B := centralExtBasis (hμ := re2End_centralExtTwoForm_isClosed ht ha₁ ha₂) (re2Basis t ht)
    twoFormOfEnd (table1Row1End ht ha₁ ha₂) (table1Row1End_isCKYWith ht ha₁ ha₂).1 =
      (t * a₁) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        (t * a₂) • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) :=
  table1_twoForm_eq MetricFinLie.fourDimAdaptedBasis (table1Row1End_def ht ha₁ ha₂)
    (table1Row1End_isCKYWith ht ha₁ ha₂).1 (re2Basis_def t ht)

/-! #### Row 2: $\mathbb{R}^2 \times \mathfrak{aff}(\mathbb{R})$ -/

/-- Coordinate Lie bracket data for `ℝ² × aff(ℝ)`. -/
def r2AffData : FinLieData 4 := FinLieData.mkFin
  (fun u v ↦ ![0, 0, 0, u 2 * v 3 - u 3 * v 2])
  fun _ _ _ _ _ k ↦ by fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
@[simp] theorem r2AffData_br (u v : Fin 4 → ℝ) :
    r2AffData.br u v = ![0, 0, 0, u 2 * v 3 - u 3 * v 2] := by simp [r2AffData]

/-- Concrete `4`-dimensional metric Lie algebra `ℝ² × aff(ℝ)` with metric `diag(t, t, t, t)`. -/
abbrev r2AffLie (t : ℝ) (ht : 0 < t) : Type :=
  MetricFinLie r2AffData (Matrix.diagonal ![t, t, t, t]) (diag4_posDef ht ht ht ht)
/-- Canonical basis `{e₁, f₁, e₂, f₂}` of `r2AffLie t ht`. -/
def r2AffBasis (t : ℝ) (ht : 0 < t) : Module.Basis (Fin 4) ℝ (r2AffLie t ht) := MetricFinLie.basis
theorem r2AffBasis_def (t : ℝ) (ht : 0 < t) : r2AffBasis t ht = MetricFinLie.basis := by
  unfold r2AffBasis; rfl
/-- Parallel skew-symmetric endomorphism `S(e₁) = a₁ f₁, S(e₂) = a₂ f₂` on `r2AffLie t ht`. -/
def r2AffEnd (t : ℝ) (ht : 0 < t) (a₁ a₂ : ℝ) : r2AffLie t ht →ₗ[ℝ] r2AffLie t ht :=
  MetricFinLie.adaptedEnd a₁ a₂
@[simp] theorem r2AffEnd_apply (t : ℝ) (ht : 0 < t) (a₁ a₂ : ℝ) (u : r2AffLie t ht) :
    r2AffEnd t ht a₁ a₂ u = MetricFinLie.adaptedEnd a₁ a₂ u := by unfold r2AffEnd; rfl

theorem r2AffEnd_isCaseR2Aff {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsCaseR2Aff (r2AffLie t ht) (r2AffEnd t ht a₁ a₂) := by
  refine ⟨t, a₁, a₂, ht, ha₁, ha₂, MetricFinLie.fourDimAdaptedBasis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [MetricFinLie.fourDimAdaptedBasis_basis]; apply MetricFinLie.basis_bracket_eq
  all_goals intro k; simp only [MetricFinLie.toFun_zero, MetricFinLie.toFun_basis_apply]
  all_goals fin_cases k <;> simp [r2AffData]

theorem r2AffEnd_props {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsSkewSymmetric (r2AffEnd t ht a₁ a₂) ∧ Function.Bijective (r2AffEnd t ht a₁ a₂) ∧
      IsParallelEnd (r2AffEnd t ht a₁ a₂) :=
  IsFourDimParallelClass.isSkewSymmetric_bijective_parallel <| Or.inr <| Or.inl <|
    r2AffEnd_isCaseR2Aff ht ha₁ ha₂

theorem r2AffEnd_centralExtTwoForm_isClosed {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) : IsClosedForm (centralExtTwoForm (r2AffEnd t ht a₁ a₂)
      (r2AffEnd_props ht ha₁ ha₂).1 (r2AffEnd_props ht ha₁ ha₂).2.1) :=
  (r2AffEnd_props ht ha₁ ha₂).2.2.centralExtTwoForm_isClosed _ _

/-- **Table 1, Row 2**: `(ℝ² × aff(ℝ) ⊕_μ ℝξ, ⟨·,·⟩_t)` with `‖ξ‖ = 1` and `t, a₁, a₂ > 0`. -/
abbrev Table1Row2 (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) : Type :=
  CentralExtLieAlgebra (r2AffLie t ht) (centralExtTwoForm (r2AffEnd t ht a₁ a₂)
      (r2AffEnd_props ht ha₁ ha₂).1 (r2AffEnd_props ht ha₁ ha₂).2.1)
    (r2AffEnd_centralExtTwoForm_isClosed ht ha₁ ha₂) 1 zero_lt_one

/-- Canonical strict CKY endomorphism `T` on `Table1Row2 t a₁ a₂`. -/
def table1Row2End {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Table1Row2 t a₁ a₂ ht ha₁ ha₂ →ₗ[ℝ] Table1Row2 t a₁ a₂ ht ha₁ ha₂ :=
  centralExtEnd (r2AffEnd t ht a₁ a₂)
@[simp] theorem table1Row2End_def {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    table1Row2End ht ha₁ ha₂ = centralExtEnd (r2AffEnd t ht a₁ a₂) := by unfold table1Row2End; rfl
theorem table1Row2End_isCKYWith {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsCKYWith (table1Row2End ht ha₁ ha₂) CentralExtLieAlgebra.xi :=
  centralExtEnd_isCKYWith ((r2AffEnd_props ht ha₁ ha₂).2.2.isKY (r2AffEnd_props ht ha₁ ha₂).1) _
    _ zero_lt_one
theorem table1Row2_center {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (LieAlgebra.center ℝ (Table1Row2 t a₁ a₂ ht ha₁ ha₂)).toSubmodule =
      ℝ ∙ CentralExtLieAlgebra.xi :=
  center_centralExtLieAlgebra_eq_span_xi (r2AffEnd_props ht ha₁ ha₂).1 _ _ zero_lt_one
theorem table1Row2_ckySpace {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let L := Table1Row2 t a₁ a₂ ht ha₁ ha₂
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) :=
  centralExt_ckySpace_of_props GramLieAlgebra.finrank (r2AffEnd_props ht ha₁ ha₂) _
theorem table1Row2_twoForm {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let B := centralExtBasis (hμ := r2AffEnd_centralExtTwoForm_isClosed ht ha₁ ha₂)
      (r2AffBasis t ht)
    twoFormOfEnd (table1Row2End ht ha₁ ha₂) (table1Row2End_isCKYWith ht ha₁ ha₂).1 =
      (t * a₁) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        (t * a₂) • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) :=
  table1_twoForm_eq MetricFinLie.fourDimAdaptedBasis (table1Row2End_def ht ha₁ ha₂)
    (table1Row2End_isCKYWith ht ha₁ ha₂).1 (r2AffBasis_def t ht)

/-! #### Row 3: $\mathfrak{r}'_{4,\lambda,0}$ -/

/-- Coordinate Lie bracket data for `r'_{4,λ,0}`. -/
def r4LamData (lam : ℝ) : FinLieData 4 := FinLieData.mkFin
  (fun u v ↦ ![0, lam * (u 0 * v 1 - u 1 * v 0), -(u 0 * v 3 - u 3 * v 0), u 0 * v 2 - u 2 * v 0])
  fun _ _ _ _ _ k ↦ by
    fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
@[simp] theorem r4LamData_br (lam : ℝ) (u v : Fin 4 → ℝ) :
    (r4LamData lam).br u v =
      ![0, lam * (u 0 * v 1 - u 1 * v 0), -(u 0 * v 3 - u 3 * v 0), u 0 * v 2 - u 2 * v 0] := by
  simp [r4LamData]

/-- Concrete `4`-dimensional metric Lie algebra `r'_{4,λ,0}` with metric `diag(t, t, t, t)`. -/
abbrev r4LamLie (lam t : ℝ) (ht : 0 < t) : Type :=
  MetricFinLie (r4LamData lam) (Matrix.diagonal ![t, t, t, t]) (diag4_posDef ht ht ht ht)
/-- Canonical basis `{e₁, f₁, e₂, f₂}` of `r4LamLie lam t ht`. -/
def r4LamBasis (lam t : ℝ) (ht : 0 < t) : Module.Basis (Fin 4) ℝ (r4LamLie lam t ht) :=
  MetricFinLie.basis
theorem r4LamBasis_def (lam t : ℝ) (ht : 0 < t) : r4LamBasis lam t ht = MetricFinLie.basis := by
  unfold r4LamBasis; rfl
/-- Parallel skew-symmetric endomorphism `S(e₁) = a₁ f₁, S(e₂) = a₂ f₂` on `r4LamLie lam t ht`. -/
def r4LamEnd (lam t : ℝ) (ht : 0 < t) (a₁ a₂ : ℝ) :
    r4LamLie lam t ht →ₗ[ℝ] r4LamLie lam t ht := MetricFinLie.adaptedEnd a₁ a₂
@[simp] theorem r4LamEnd_apply (lam t : ℝ) (ht : 0 < t) (a₁ a₂ : ℝ) (u : r4LamLie lam t ht) :
    r4LamEnd lam t ht a₁ a₂ u = MetricFinLie.adaptedEnd a₁ a₂ u := by unfold r4LamEnd; rfl

theorem r4LamEnd_isCaseR4Lam {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) : IsCaseR4Lam (r4LamLie lam t ht) (r4LamEnd lam t ht a₁ a₂) := by
  refine ⟨lam, t, a₁, a₂, hlam, ht, ha₁, ha₂, MetricFinLie.fourDimAdaptedBasis,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [MetricFinLie.fourDimAdaptedBasis_basis]; apply MetricFinLie.basis_bracket_eq
  all_goals intro k; simp only [MetricFinLie.toFun_zero, MetricFinLie.toFun_neg,
    MetricFinLie.toFun_smul, MetricFinLie.toFun_basis_apply]; fin_cases k <;> simp [r4LamData]

theorem r4LamEnd_props {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) :
    IsSkewSymmetric (r4LamEnd lam t ht a₁ a₂) ∧ Function.Bijective (r4LamEnd lam t ht a₁ a₂) ∧
      IsParallelEnd (r4LamEnd lam t ht a₁ a₂) :=
  IsFourDimParallelClass.isSkewSymmetric_bijective_parallel <| Or.inr <| Or.inr <| Or.inl <|
    r4LamEnd_isCaseR4Lam hlam ht ha₁ ha₂

theorem r4LamEnd_centralExtTwoForm_isClosed {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) : IsClosedForm (centralExtTwoForm (r4LamEnd lam t ht a₁ a₂)
      (r4LamEnd_props hlam ht ha₁ ha₂).1 (r4LamEnd_props hlam ht ha₁ ha₂).2.1) :=
  (r4LamEnd_props hlam ht ha₁ ha₂).2.2.centralExtTwoForm_isClosed _ _

/-- **Table 1, Row 3**: `(r'_{4,λ,0} ⊕_μ ℝξ, ⟨·,·⟩_t)` with `‖ξ‖ = 1`, `λ, t, a₁ > 0`, `a₂ ≠ 0`. -/
abbrev Table1Row3 (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) : Type :=
  CentralExtLieAlgebra (r4LamLie lam t ht) (centralExtTwoForm (r4LamEnd lam t ht a₁ a₂)
      (r4LamEnd_props hlam ht ha₁ ha₂).1 (r4LamEnd_props hlam ht ha₁ ha₂).2.1)
    (r4LamEnd_centralExtTwoForm_isClosed hlam ht ha₁ ha₂) 1 zero_lt_one

/-- Canonical strict CKY endomorphism `T` on `Table1Row3 lam t a₁ a₂`. -/
def table1Row3End {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) :
    Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂ →ₗ[ℝ] Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂ :=
  centralExtEnd (r4LamEnd lam t ht a₁ a₂)
@[simp] theorem table1Row3End_def {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) :
    table1Row3End hlam ht ha₁ ha₂ = centralExtEnd (r4LamEnd lam t ht a₁ a₂) := by
  unfold table1Row3End; rfl
theorem table1Row3End_isCKYWith {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) : IsCKYWith (table1Row3End hlam ht ha₁ ha₂) CentralExtLieAlgebra.xi :=
  centralExtEnd_isCKYWith
    ((r4LamEnd_props hlam ht ha₁ ha₂).2.2.isKY (r4LamEnd_props hlam ht ha₁ ha₂).1) _ _
    zero_lt_one
theorem table1Row3_center {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) : (LieAlgebra.center ℝ (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂)).toSubmodule =
      ℝ ∙ CentralExtLieAlgebra.xi :=
  center_centralExtLieAlgebra_eq_span_xi (r4LamEnd_props hlam ht ha₁ ha₂).1 _ _ zero_lt_one
theorem table1Row3_ckySpace {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) :
    let L := Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) :=
  centralExt_ckySpace_of_props GramLieAlgebra.finrank (r4LamEnd_props hlam ht ha₁ ha₂) _
theorem table1Row3_twoForm {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) :
    let B := centralExtBasis (hμ := r4LamEnd_centralExtTwoForm_isClosed hlam ht ha₁ ha₂)
      (r4LamBasis lam t ht)
    twoFormOfEnd (table1Row3End hlam ht ha₁ ha₂) (table1Row3End_isCKYWith hlam ht ha₁ ha₂).1 =
      (t * a₁) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        (t * a₂) • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) :=
  table1_twoForm_eq MetricFinLie.fourDimAdaptedBasis (table1Row3End_def hlam ht ha₁ ha₂)
    (table1Row3End_isCKYWith hlam ht ha₁ ha₂).1 (r4LamBasis_def lam t ht)

theorem table1Row3_isIsometricLieIsomorphic_neg_a2 {lam t a₁ a₂ : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) :
    IsIsometricLieIsomorphic (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂)
      (Table1Row3 lam t a₁ (-a₂) hlam ht ha₁ (neg_ne_zero.mpr ha₂)) := by
  let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun u ↦ ![u 0, -u 1, u 2, u 3]
  let flip := MetricFinLie.diag4IsometryEquiv (d := r4LamData lam)
    (hG := diag4_posDef ht ht ht ht) f (fun u ↦ by ext k; fin_cases k <;> simp [f])
    (fun u v ↦ by ext k; fin_cases k <;> simp [f, add_comm])
    (fun c u ↦ by ext k; fin_cases k <;> simp [f]) fun u ↦ by
      simp only [f, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_four,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]; ring
  refine (centralExt_isIsometricLieIsomorphic_iff_areEquivalentEnds
    (r4LamEnd_props hlam ht ha₁ ha₂).1 (r4LamEnd_props hlam ht ha₁ ha₂).2.1
    (r4LamEnd_centralExtTwoForm_isClosed hlam ht ha₁ ha₂)
    (r4LamEnd_props hlam ht ha₁ (neg_ne_zero.mpr ha₂)).1
    (r4LamEnd_props hlam ht ha₁ (neg_ne_zero.mpr ha₂)).2.1
    (r4LamEnd_centralExtTwoForm_isClosed hlam ht ha₁ (neg_ne_zero.mpr ha₂)) zero_lt_one).mpr
    (Or.inr ⟨flip, fun u v ↦ MetricFinLie.ext_coords fun k ↦ ?_,
      fun u ↦ MetricFinLie.ext_coords fun k ↦ ?_⟩)
  · fin_cases k <;> simp [flip, f, MetricFinLie.bracket_toFun]; ring
  · simp only [flip, MetricFinLie.diag4IsometryEquiv_toFun, r4LamEnd_apply,
      MetricFinLie.adaptedEnd_toFun]
    fin_cases k <;> simp [f]

/-! #### Row 4: $\mathfrak{aff}(\mathbb{R}) \times \mathfrak{aff}(\mathbb{R})$ -/

/-- Coordinate Lie bracket data for `aff(ℝ) × aff(ℝ)`. -/
def affAffData : FinLieData 4 := FinLieData.mkFin
  (fun u v ↦ ![0, u 0 * v 1 - u 1 * v 0, 0, u 2 * v 3 - u 3 * v 2])
  fun _ _ _ _ _ k ↦ by fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
@[simp] theorem affAffData_br (u v : Fin 4 → ℝ) :
    affAffData.br u v = ![0, u 0 * v 1 - u 1 * v 0, 0, u 2 * v 3 - u 3 * v 2] := by
  simp [affAffData]

/-- Concrete `4`-dimensional metric Lie algebra `aff(ℝ) × aff(ℝ)` with metric
`diag(t, t, t * s, t * s)`. -/
abbrev affAffLie (t s : ℝ) (ht : 0 < t) (hs : 0 < s) : Type :=
  MetricFinLie affAffData (Matrix.diagonal ![t, t, t * s, t * s])
    (diag4_posDef ht ht (mul_pos ht hs) (mul_pos ht hs))
/-- Canonical basis `{e₁, f₁, e₂, f₂}` of `affAffLie t s ht hs`. -/
def affAffBasis (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    Module.Basis (Fin 4) ℝ (affAffLie t s ht hs) := MetricFinLie.basis
theorem affAffBasis_def (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    affAffBasis t s ht hs = MetricFinLie.basis := by unfold affAffBasis; rfl
/-- Parallel skew-symmetric endomorphism `S(e₁) = a₁ f₁, S(e₂) = a₂ f₂` on `affAffLie t s ht hs`. -/
def affAffEnd (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (a₁ a₂ : ℝ) :
    affAffLie t s ht hs →ₗ[ℝ] affAffLie t s ht hs := MetricFinLie.adaptedEnd a₁ a₂
@[simp] theorem affAffEnd_apply (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (a₁ a₂ : ℝ)
    (u : affAffLie t s ht hs) :
    affAffEnd t s ht hs a₁ a₂ u = MetricFinLie.adaptedEnd a₁ a₂ u := by unfold affAffEnd; rfl

theorem affAffEnd_isCaseAffAff {t s a₁ a₂ : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) :
    IsCaseAffAff (affAffLie t s ht hs) (affAffEnd t s ht hs a₁ a₂) := by
  refine ⟨t, s, a₁, a₂, ht, hs, hs1, ha₁, ha₂, htie, MetricFinLie.fourDimAdaptedBasis,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [MetricFinLie.fourDimAdaptedBasis_basis]; apply MetricFinLie.basis_bracket_eq
  all_goals intro k; simp only [MetricFinLie.toFun_zero, MetricFinLie.toFun_basis_apply]
  all_goals fin_cases k <;> simp [affAffData]

theorem affAffEnd_props {t s a₁ a₂ : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) :
    IsSkewSymmetric (affAffEnd t s ht hs a₁ a₂) ∧
      Function.Bijective (affAffEnd t s ht hs a₁ a₂) ∧
      IsParallelEnd (affAffEnd t s ht hs a₁ a₂) :=
  IsFourDimParallelClass.isSkewSymmetric_bijective_parallel <|
    Or.inr <| Or.inr <| Or.inr <| Or.inl <| affAffEnd_isCaseAffAff ht hs hs1 ha₁ ha₂ htie

theorem affAffEnd_centralExtTwoForm_isClosed {t s a₁ a₂ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) :
    IsClosedForm (centralExtTwoForm (affAffEnd t s ht hs a₁ a₂)
      (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).1
      (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).2.1) :=
  (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).2.2.centralExtTwoForm_isClosed _ _

/-- **Table 1, Row 4**: `(aff(ℝ) × aff(ℝ) ⊕_μ ℝξ, ⟨·,·⟩_{t,s})` with `‖ξ‖ = 1`. -/
abbrev Table1Row4 (t s a₁ a₂ : ℝ) (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) : Type :=
  CentralExtLieAlgebra (affAffLie t s ht hs)
    (centralExtTwoForm (affAffEnd t s ht hs a₁ a₂)
      (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).1
      (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).2.1)
    (affAffEnd_centralExtTwoForm_isClosed ht hs hs1 ha₁ ha₂ htie) 1 zero_lt_one

/-- Canonical strict CKY endomorphism `T` on `Table1Row4 t s a₁ a₂`. -/
def table1Row4End {t s a₁ a₂ : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) :
    Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie →ₗ[ℝ]
      Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie :=
  centralExtEnd (affAffEnd t s ht hs a₁ a₂)
@[simp] theorem table1Row4End_def {t s a₁ a₂ : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) :
    table1Row4End ht hs hs1 ha₁ ha₂ htie = centralExtEnd (affAffEnd t s ht hs a₁ a₂) := by
  unfold table1Row4End; rfl
theorem table1Row4End_isCKYWith {t s a₁ a₂ : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) :
    IsCKYWith (table1Row4End ht hs hs1 ha₁ ha₂ htie) CentralExtLieAlgebra.xi :=
  centralExtEnd_isCKYWith ((affAffEnd_props ht hs hs1 ha₁ ha₂ htie).2.2.isKY
    (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).1) _ _ zero_lt_one
theorem table1Row4_center {t s a₁ a₂ : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) :
    (LieAlgebra.center ℝ (Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie)).toSubmodule =
      ℝ ∙ CentralExtLieAlgebra.xi :=
  center_centralExtLieAlgebra_eq_span_xi (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).1 _ _ zero_lt_one
theorem table1Row4_ckySpace {t s a₁ a₂ : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) :
    let L := Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) :=
  centralExt_ckySpace_of_props GramLieAlgebra.finrank
    (affAffEnd_props ht hs hs1 ha₁ ha₂ htie) _
theorem table1Row4_twoForm {t s a₁ a₂ : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (htie : s = 1 → a₂ ≤ a₁) :
    let B := centralExtBasis (hμ := affAffEnd_centralExtTwoForm_isClosed ht hs hs1 ha₁ ha₂ htie)
      (affAffBasis t s ht hs)
    twoFormOfEnd (table1Row4End ht hs hs1 ha₁ ha₂ htie)
        (table1Row4End_isCKYWith ht hs hs1 ha₁ ha₂ htie).1 =
      (t * a₁) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        (s * t * a₂) • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) := by
  intro B
  rw [table1_twoForm_eq (S := affAffEnd t s ht hs a₁ a₂) (t₁ := t) (t₂ := t * s)
    (a₁ := a₁) (a₂ := a₂) MetricFinLie.fourDimAdaptedBasis
    (table1Row4End_def ht hs hs1 ha₁ ha₂ htie)
    (table1Row4End_isCKYWith ht hs hs1 ha₁ ha₂ htie).1 (affAffBasis_def t s ht hs),
    show t * s * a₂ = s * t * a₂ by ring]

/-! #### Row 5: $\mathfrak{d}_{4,1/2}$ -/

/-- Coordinate Lie bracket data for `d_{4,1/2}`. -/
def d4HalfData : FinLieData 4 := FinLieData.mkFin
  (fun u v ↦ ![0, (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2),
    (1 / 2 : ℝ) * (u 0 * v 2 - u 2 * v 0), (1 / 2 : ℝ) * (u 0 * v 3 - u 3 * v 0)])
  fun _ _ _ _ _ k ↦ by fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
@[simp] theorem d4HalfData_br (u v : Fin 4 → ℝ) :
    d4HalfData.br u v = ![0, (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2),
      (1 / 2 : ℝ) * (u 0 * v 2 - u 2 * v 0), (1 / 2 : ℝ) * (u 0 * v 3 - u 3 * v 0)] := by
  simp [d4HalfData]

/-- Concrete `4`-dimensional metric Lie algebra `d_{4,1/2}` with metric `diag(t, t, t, t)`. -/
abbrev d4HalfLie (t : ℝ) (ht : 0 < t) : Type :=
  MetricFinLie d4HalfData (Matrix.diagonal ![t, t, t, t]) (diag4_posDef ht ht ht ht)
/-- Canonical basis `{e₁, f₁, e₂, f₂}` of `d4HalfLie t ht`. -/
def d4HalfBasis (t : ℝ) (ht : 0 < t) : Module.Basis (Fin 4) ℝ (d4HalfLie t ht) :=
  MetricFinLie.basis
theorem d4HalfBasis_def (t : ℝ) (ht : 0 < t) : d4HalfBasis t ht = MetricFinLie.basis := by
  unfold d4HalfBasis; rfl
/-- Parallel skew-symmetric endomorphism `S(e₁) = c f₁, S(e₂) = c f₂` on `d4HalfLie t ht`. -/
def d4HalfEnd (t : ℝ) (ht : 0 < t) (c : ℝ) : d4HalfLie t ht →ₗ[ℝ] d4HalfLie t ht :=
  MetricFinLie.adaptedEnd c c
@[simp] theorem d4HalfEnd_apply (t : ℝ) (ht : 0 < t) (c : ℝ) (u : d4HalfLie t ht) :
    d4HalfEnd t ht c u = MetricFinLie.adaptedEnd c c u := by unfold d4HalfEnd; rfl

theorem d4HalfEnd_isCaseD4Half {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsCaseD4Half (d4HalfLie t ht) (d4HalfEnd t ht c) := by
  refine ⟨t, c, ht, hc, MetricFinLie.fourDimAdaptedBasis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [MetricFinLie.fourDimAdaptedBasis_basis]; apply MetricFinLie.basis_bracket_eq
  all_goals intro k; simp only [MetricFinLie.toFun_zero, MetricFinLie.toFun_smul,
    MetricFinLie.toFun_basis_apply]; fin_cases k <;> simp [d4HalfData]

theorem d4HalfEnd_props {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsSkewSymmetric (d4HalfEnd t ht c) ∧ Function.Bijective (d4HalfEnd t ht c) ∧
      IsParallelEnd (d4HalfEnd t ht c) :=
  IsFourDimParallelClass.isSkewSymmetric_bijective_parallel <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| d4HalfEnd_isCaseD4Half ht hc

theorem d4HalfEnd_centralExtTwoForm_isClosed {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsClosedForm (centralExtTwoForm (d4HalfEnd t ht c)
      (d4HalfEnd_props ht hc).1 (d4HalfEnd_props ht hc).2.1) :=
  (d4HalfEnd_props ht hc).2.2.centralExtTwoForm_isClosed _ _

/-- **Table 1, Row 5**: `(d_{4,1/2} ⊕_μ ℝξ, ⟨·,·⟩_t)` with `‖ξ‖ = 1` and `t, c > 0`. -/
abbrev Table1Row5 (t c : ℝ) (ht : 0 < t) (hc : 0 < c) : Type :=
  CentralExtLieAlgebra (d4HalfLie t ht) (centralExtTwoForm (d4HalfEnd t ht c)
      (d4HalfEnd_props ht hc).1 (d4HalfEnd_props ht hc).2.1)
    (d4HalfEnd_centralExtTwoForm_isClosed ht hc) 1 zero_lt_one

/-- Canonical strict CKY endomorphism `T` on `Table1Row5 t c`. -/
def table1Row5End {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    Table1Row5 t c ht hc →ₗ[ℝ] Table1Row5 t c ht hc := centralExtEnd (d4HalfEnd t ht c)
@[simp] theorem table1Row5End_def {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    table1Row5End ht hc = centralExtEnd (d4HalfEnd t ht c) := by unfold table1Row5End; rfl
theorem table1Row5End_isCKYWith {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsCKYWith (table1Row5End ht hc) CentralExtLieAlgebra.xi :=
  centralExtEnd_isCKYWith ((d4HalfEnd_props ht hc).2.2.isKY (d4HalfEnd_props ht hc).1) _ _
    zero_lt_one
theorem table1Row5_center {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    (LieAlgebra.center ℝ (Table1Row5 t c ht hc)).toSubmodule = ℝ ∙ CentralExtLieAlgebra.xi :=
  center_centralExtLieAlgebra_eq_span_xi (d4HalfEnd_props ht hc).1 _ _ zero_lt_one
theorem table1Row5_ckySpace {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    let L := Table1Row5 t c ht hc
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) :=
  centralExt_ckySpace_of_props GramLieAlgebra.finrank (d4HalfEnd_props ht hc) _
theorem table1Row5_twoForm {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    let B := centralExtBasis (hμ := d4HalfEnd_centralExtTwoForm_isClosed ht hc) (d4HalfBasis t ht)
    twoFormOfEnd (table1Row5End ht hc) (table1Row5End_isCKYWith ht hc).1 =
      (t * c) • (wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        wedgeOneForms (basisOneForm B 2) (basisOneForm B 3)) := by
  intro B
  rw [table1_twoForm_eq (S := d4HalfEnd t ht c) (t₁ := t) (t₂ := t) (a₁ := c) (a₂ := c)
    MetricFinLie.fourDimAdaptedBasis (table1Row5End_def ht hc)
    (table1Row5End_isCKYWith ht hc).1 (d4HalfBasis_def t ht), smul_add]

/-! #### Row 6: $\mathfrak{d}_{4,2}$ -/

/-- Coordinate Lie bracket data for `d_{4,2}`. -/
def d4TwoData : FinLieData 4 := FinLieData.mkFin
  (fun u v ↦ ![-(u 0 * v 1 - u 1 * v 0), 0, -(1 / 2 : ℝ) * (u 1 * v 2 - u 2 * v 1),
    (u 0 * v 2 - u 2 * v 0) + (1 / 2 : ℝ) * (u 1 * v 3 - u 3 * v 1)])
  fun _ _ _ _ _ k ↦ by fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
@[simp] theorem d4TwoData_br (u v : Fin 4 → ℝ) :
    d4TwoData.br u v = ![-(u 0 * v 1 - u 1 * v 0), 0, -(1 / 2 : ℝ) * (u 1 * v 2 - u 2 * v 1),
      (u 0 * v 2 - u 2 * v 0) + (1 / 2 : ℝ) * (u 1 * v 3 - u 3 * v 1)] := by
  simp [d4TwoData]

/-- Concrete `4`-dimensional metric Lie algebra `d_{4,2}` with metric `diag(t, t, t, t)`. -/
abbrev d4TwoLie (t : ℝ) (ht : 0 < t) : Type :=
  MetricFinLie d4TwoData (Matrix.diagonal ![t, t, t, t]) (diag4_posDef ht ht ht ht)
/-- Canonical basis `{e₁, f₁, e₂, f₂}` of `d4TwoLie t ht`. -/
def d4TwoBasis (t : ℝ) (ht : 0 < t) : Module.Basis (Fin 4) ℝ (d4TwoLie t ht) := MetricFinLie.basis
theorem d4TwoBasis_def (t : ℝ) (ht : 0 < t) :
    d4TwoBasis t ht = MetricFinLie.basis := by unfold d4TwoBasis; rfl
/-- Parallel skew-symmetric endomorphism `S(e₁) = c f₁, S(e₂) = c f₂` on `d4TwoLie t ht`. -/
def d4TwoEnd (t : ℝ) (ht : 0 < t) (c : ℝ) : d4TwoLie t ht →ₗ[ℝ] d4TwoLie t ht :=
  MetricFinLie.adaptedEnd c c
@[simp] theorem d4TwoEnd_apply (t : ℝ) (ht : 0 < t) (c : ℝ) (u : d4TwoLie t ht) :
    d4TwoEnd t ht c u = MetricFinLie.adaptedEnd c c u := by unfold d4TwoEnd; rfl

theorem d4TwoEnd_isCaseD4Two {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsCaseD4Two (d4TwoLie t ht) (d4TwoEnd t ht c) := by
  refine ⟨t, c, ht, hc, MetricFinLie.fourDimAdaptedBasis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [MetricFinLie.fourDimAdaptedBasis_basis]; apply MetricFinLie.basis_bracket_eq
  all_goals intro k; simp only [MetricFinLie.toFun_zero, MetricFinLie.toFun_neg,
    MetricFinLie.toFun_smul, MetricFinLie.toFun_basis_apply]; fin_cases k <;> simp [d4TwoData]

theorem d4TwoEnd_props {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsSkewSymmetric (d4TwoEnd t ht c) ∧ Function.Bijective (d4TwoEnd t ht c) ∧
      IsParallelEnd (d4TwoEnd t ht c) :=
  IsFourDimParallelClass.isSkewSymmetric_bijective_parallel <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| d4TwoEnd_isCaseD4Two ht hc

theorem d4TwoEnd_centralExtTwoForm_isClosed {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsClosedForm (centralExtTwoForm (d4TwoEnd t ht c)
      (d4TwoEnd_props ht hc).1 (d4TwoEnd_props ht hc).2.1) :=
  (d4TwoEnd_props ht hc).2.2.centralExtTwoForm_isClosed _ _

/-- **Table 1, Row 6**: `(d_{4,2} ⊕_μ ℝξ, ⟨·,·⟩_t)` with `‖ξ‖ = 1` and `t, c > 0`. -/
abbrev Table1Row6 (t c : ℝ) (ht : 0 < t) (hc : 0 < c) : Type :=
  CentralExtLieAlgebra (d4TwoLie t ht) (centralExtTwoForm (d4TwoEnd t ht c)
      (d4TwoEnd_props ht hc).1 (d4TwoEnd_props ht hc).2.1)
    (d4TwoEnd_centralExtTwoForm_isClosed ht hc) 1 zero_lt_one

/-- Canonical strict CKY endomorphism `T` on `Table1Row6 t c`. -/
def table1Row6End {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    Table1Row6 t c ht hc →ₗ[ℝ] Table1Row6 t c ht hc := centralExtEnd (d4TwoEnd t ht c)
@[simp] theorem table1Row6End_def {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    table1Row6End ht hc = centralExtEnd (d4TwoEnd t ht c) := by unfold table1Row6End; rfl
theorem table1Row6End_isCKYWith {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsCKYWith (table1Row6End ht hc) CentralExtLieAlgebra.xi :=
  centralExtEnd_isCKYWith ((d4TwoEnd_props ht hc).2.2.isKY (d4TwoEnd_props ht hc).1) _ _
    zero_lt_one
theorem table1Row6_center {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    (LieAlgebra.center ℝ (Table1Row6 t c ht hc)).toSubmodule = ℝ ∙ CentralExtLieAlgebra.xi :=
  center_centralExtLieAlgebra_eq_span_xi (d4TwoEnd_props ht hc).1 _ _ zero_lt_one
theorem table1Row6_ckySpace {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    let L := Table1Row6 t c ht hc
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) :=
  centralExt_ckySpace_of_props GramLieAlgebra.finrank (d4TwoEnd_props ht hc) _
theorem table1Row6_twoForm {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    let B := centralExtBasis (hμ := d4TwoEnd_centralExtTwoForm_isClosed ht hc) (d4TwoBasis t ht)
    twoFormOfEnd (table1Row6End ht hc) (table1Row6End_isCKYWith ht hc).1 =
      (t * c) • (wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        wedgeOneForms (basisOneForm B 2) (basisOneForm B 3)) := by
  intro B
  rw [table1_twoForm_eq (S := d4TwoEnd t ht c) (t₁ := t) (t₂ := t) (a₁ := c) (a₂ := c)
    MetricFinLie.fourDimAdaptedBasis (table1Row6End_def ht hc)
    (table1Row6End_isCKYWith ht hc).1 (d4TwoBasis_def t ht), smul_add]

/-! #### Row 7: $\mathfrak{d}'_{4,\delta/2}$ -/

/-- Coordinate Lie bracket data for `d'_{4,δ/2}`. -/
def d4PrimeData (delta : ℝ) : FinLieData 4 := FinLieData.mkFin
  (fun u v ↦ ![0, (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2),
    (1 / 2 : ℝ) * (u 0 * v 2 - u 2 * v 0) + delta⁻¹ * (u 0 * v 3 - u 3 * v 0),
    -delta⁻¹ * (u 0 * v 2 - u 2 * v 0) + (1 / 2 : ℝ) * (u 0 * v 3 - u 3 * v 0)])
  fun _ _ _ _ _ k ↦ by fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
@[simp] theorem d4PrimeData_br (delta : ℝ) (u v : Fin 4 → ℝ) :
    (d4PrimeData delta).br u v =
      ![0, (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2),
        (1 / 2 : ℝ) * (u 0 * v 2 - u 2 * v 0) + delta⁻¹ * (u 0 * v 3 - u 3 * v 0),
        -delta⁻¹ * (u 0 * v 2 - u 2 * v 0) + (1 / 2 : ℝ) * (u 0 * v 3 - u 3 * v 0)] := by
  simp [d4PrimeData]

/-- Concrete `4`-dimensional metric Lie algebra `d'_{4,δ/2}` with metric `diag(t, t, t, t)`. -/
abbrev d4PrimeLie (delta t : ℝ) (_hdelta : 0 < delta) (ht : 0 < t) : Type :=
  MetricFinLie (d4PrimeData delta) (Matrix.diagonal ![t, t, t, t]) (diag4_posDef ht ht ht ht)
/-- Canonical basis `{e₁, f₁, e₂, f₂}` of `d4PrimeLie delta t hdelta ht`. -/
def d4PrimeBasis (delta t : ℝ) (hdelta : 0 < delta) (ht : 0 < t) :
    Module.Basis (Fin 4) ℝ (d4PrimeLie delta t hdelta ht) := MetricFinLie.basis
theorem d4PrimeBasis_def (delta t : ℝ) (hdelta : 0 < delta) (ht : 0 < t) :
    d4PrimeBasis delta t hdelta ht = MetricFinLie.basis := by unfold d4PrimeBasis; rfl
/-- Parallel skew-symmetric endomorphism `S(e₁) = c f₁, S(e₂) = c f₂` on
`d4PrimeLie delta t hdelta ht`. -/
def d4PrimeEnd (delta t : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (c : ℝ) :
    d4PrimeLie delta t hdelta ht →ₗ[ℝ] d4PrimeLie delta t hdelta ht :=
  MetricFinLie.adaptedEnd c c
@[simp] theorem d4PrimeEnd_apply (delta t : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (c : ℝ)
    (u : d4PrimeLie delta t hdelta ht) :
    d4PrimeEnd delta t hdelta ht c u = MetricFinLie.adaptedEnd c c u := by unfold d4PrimeEnd; rfl

theorem d4PrimeEnd_isCaseD4Prime {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    IsCaseD4Prime (d4PrimeLie delta t hdelta ht) (d4PrimeEnd delta t hdelta ht c) := by
  refine ⟨delta, t, c, hdelta, ht, hc, MetricFinLie.fourDimAdaptedBasis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [MetricFinLie.fourDimAdaptedBasis_basis]; apply MetricFinLie.basis_bracket_eq
  all_goals intro k; simp only [MetricFinLie.toFun_zero, MetricFinLie.toFun_add,
    MetricFinLie.toFun_sub, MetricFinLie.toFun_smul, MetricFinLie.toFun_basis_apply]
  all_goals fin_cases k <;> simp [d4PrimeData]

theorem d4PrimeEnd_props {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    IsSkewSymmetric (d4PrimeEnd delta t hdelta ht c) ∧
      Function.Bijective (d4PrimeEnd delta t hdelta ht c) ∧
      IsParallelEnd (d4PrimeEnd delta t hdelta ht c) :=
  IsFourDimParallelClass.isSkewSymmetric_bijective_parallel <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      d4PrimeEnd_isCaseD4Prime hdelta ht hc

theorem d4PrimeEnd_centralExtTwoForm_isClosed {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t)
    (hc : c ≠ 0) : IsClosedForm (centralExtTwoForm (d4PrimeEnd delta t hdelta ht c)
      (d4PrimeEnd_props hdelta ht hc).1 (d4PrimeEnd_props hdelta ht hc).2.1) :=
  (d4PrimeEnd_props hdelta ht hc).2.2.centralExtTwoForm_isClosed _ _

/-- **Table 1, Row 7**: `(d'_{4,δ/2} ⊕_μ ℝξ, ⟨·,·⟩_t)` with `‖ξ‖ = 1`, `δ, t > 0`, `c ≠ 0`. -/
abbrev Table1Row7 (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) : Type :=
  CentralExtLieAlgebra (d4PrimeLie delta t hdelta ht)
    (centralExtTwoForm (d4PrimeEnd delta t hdelta ht c)
      (d4PrimeEnd_props hdelta ht hc).1 (d4PrimeEnd_props hdelta ht hc).2.1)
    (d4PrimeEnd_centralExtTwoForm_isClosed hdelta ht hc) 1 zero_lt_one

/-- Canonical strict CKY endomorphism `T` on `Table1Row7 delta t c`. -/
def table1Row7End {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    Table1Row7 delta t c hdelta ht hc →ₗ[ℝ] Table1Row7 delta t c hdelta ht hc :=
  centralExtEnd (d4PrimeEnd delta t hdelta ht c)
@[simp] theorem table1Row7End_def {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    table1Row7End hdelta ht hc = centralExtEnd (d4PrimeEnd delta t hdelta ht c) := by
  unfold table1Row7End; rfl
theorem table1Row7End_isCKYWith {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    IsCKYWith (table1Row7End hdelta ht hc) CentralExtLieAlgebra.xi :=
  centralExtEnd_isCKYWith
    ((d4PrimeEnd_props hdelta ht hc).2.2.isKY (d4PrimeEnd_props hdelta ht hc).1) _ _ zero_lt_one
theorem table1Row7_center {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    (LieAlgebra.center ℝ (Table1Row7 delta t c hdelta ht hc)).toSubmodule =
      ℝ ∙ CentralExtLieAlgebra.xi :=
  center_centralExtLieAlgebra_eq_span_xi (d4PrimeEnd_props hdelta ht hc).1 _ _ zero_lt_one
theorem table1Row7_ckySpace {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    let L := Table1Row7 delta t c hdelta ht hc
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) :=
  centralExt_ckySpace_of_props GramLieAlgebra.finrank (d4PrimeEnd_props hdelta ht hc) _
theorem table1Row7_twoForm {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    let B := centralExtBasis (hμ := d4PrimeEnd_centralExtTwoForm_isClosed hdelta ht hc)
      (d4PrimeBasis delta t hdelta ht)
    twoFormOfEnd (table1Row7End hdelta ht hc) (table1Row7End_isCKYWith hdelta ht hc).1 =
      (t * c) • (wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        wedgeOneForms (basisOneForm B 2) (basisOneForm B 3)) := by
  intro B
  rw [table1_twoForm_eq (S := d4PrimeEnd delta t hdelta ht c) (t₁ := t) (t₂ := t) (a₁ := c)
    (a₂ := c) MetricFinLie.fourDimAdaptedBasis (table1Row7End_def hdelta ht hc)
    (table1Row7End_isCKYWith hdelta ht hc).1 (d4PrimeBasis_def delta t hdelta ht), smul_add]
theorem table1Row7_twoForm_pos {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : 0 < c) :
    let B := centralExtBasis (hμ := d4PrimeEnd_centralExtTwoForm_isClosed hdelta ht hc.ne')
      (d4PrimeBasis delta t hdelta ht)
    twoFormOfEnd (table1Row7End hdelta ht hc.ne') (table1Row7End_isCKYWith hdelta ht hc.ne').1 =
      (t * c) • (wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        wedgeOneForms (basisOneForm B 2) (basisOneForm B 3)) :=
  table1Row7_twoForm hdelta ht hc.ne'

theorem table1Row7_isIsometricLieIsomorphic_neg_c {delta t c : ℝ} (hdelta : 0 < delta)
    (ht : 0 < t) (hc : c ≠ 0) :
    IsIsometricLieIsomorphic (Table1Row7 delta t c hdelta ht hc)
      (Table1Row7 delta t (-c) hdelta ht (neg_ne_zero.mpr hc)) := by
  refine (centralExt_isIsometricLieIsomorphic_iff_areEquivalentEnds
    (d4PrimeEnd_props hdelta ht hc).1 (d4PrimeEnd_props hdelta ht hc).2.1
    (d4PrimeEnd_centralExtTwoForm_isClosed hdelta ht hc)
    (d4PrimeEnd_props hdelta ht (neg_ne_zero.mpr hc)).1
    (d4PrimeEnd_props hdelta ht (neg_ne_zero.mpr hc)).2.1
    (d4PrimeEnd_centralExtTwoForm_isClosed hdelta ht (neg_ne_zero.mpr hc)) zero_lt_one).mpr
    (Or.inr ⟨LinearIsometryEquiv.refl ℝ _, IsIsometricLieEquiv.refl, fun u ↦ ?_⟩)
  apply MetricFinLie.ext_coords; intro k; fin_cases k <;> simp

/-! #### Row 8: Abelian $\mathbb{R}^4$ -/

/-- Coordinate Lie bracket data for abelian `ℝ⁴`. -/
def abelian4Data : FinLieData 4 := FinLieData.mkFin (fun _ _ ↦ ![0, 0, 0, 0])
  fun _ _ _ _ _ k ↦ by fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
@[simp] theorem abelian4Data_br (u v : Fin 4 → ℝ) :
    abelian4Data.br u v = ![0, 0, 0, 0] := by simp [abelian4Data]

/-- Concrete `4`-dimensional abelian metric Lie algebra `ℝ⁴` with orthonormal basis. -/
abbrev abelian4Lie : Type :=
  MetricFinLie abelian4Data (Matrix.diagonal ![1, 1, 1, 1])
    (diag4_posDef zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
/-- Canonical orthonormal basis `{e₁, f₁, e₂, f₂}` of `abelian4Lie`. -/
def abelian4Basis : Module.Basis (Fin 4) ℝ abelian4Lie := MetricFinLie.basis
theorem abelian4Basis_def :
    abelian4Basis = MetricFinLie.basis := by unfold abelian4Basis; rfl
/-- Parallel skew-symmetric endomorphism `S(e₁) = a₁ f₁, S(e₂) = a₂ f₂` on `abelian4Lie`. -/
def abelian4End (a₁ a₂ : ℝ) : abelian4Lie →ₗ[ℝ] abelian4Lie := MetricFinLie.adaptedEnd a₁ a₂
@[simp] theorem abelian4End_apply (a₁ a₂ : ℝ) (u : abelian4Lie) :
    abelian4End a₁ a₂ u = MetricFinLie.adaptedEnd a₁ a₂ u := by unfold abelian4End; rfl

theorem abelian4End_isCaseAbelian4 {a₁ a₂ : ℝ} (ha₂ : 0 < a₂) (hle : a₂ ≤ a₁) :
    IsCaseAbelian4 abelian4Lie (abelian4End a₁ a₂) := by
  refine ⟨a₁, a₂, ha₂, hle, MetricFinLie.fourDimAdaptedBasis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [MetricFinLie.fourDimAdaptedBasis_basis]; apply MetricFinLie.basis_bracket_eq
  all_goals intro k; simp only [MetricFinLie.toFun_zero]; fin_cases k <;> simp [abelian4Data]

theorem abelian4End_props {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsSkewSymmetric (abelian4End a₁ a₂) ∧ Function.Bijective (abelian4End a₁ a₂) ∧
      IsParallelEnd (abelian4End a₁ a₂) := by
  have hsk : IsSkewSymmetric (abelian4End a₁ a₂) := fun x y ↦ by
    simp only [abelian4End_apply, MetricFinLie.inner_eq, MetricFinLie.adaptedEnd_toFun,
      dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte]; ring
  have hbij : Function.Bijective (abelian4End a₁ a₂) := by
    refine ⟨fun x y h ↦ MetricFinLie.ext_coords fun k ↦ ?_, fun y ↦ ⟨GramLieAlgebra.ofLie
      ⟨![a₁⁻¹ * y.toLie.toFun 1, -a₁⁻¹ * y.toLie.toFun 0,
        a₂⁻¹ * y.toLie.toFun 3, -a₂⁻¹ * y.toLie.toFun 2]⟩, MetricFinLie.ext_coords fun k ↦ ?_⟩⟩
    · have hk := congrArg (fun z : abelian4Lie ↦ z.toLie.toFun) h
      simp only [abelian4End_apply, MetricFinLie.adaptedEnd_toFun] at hk
      have h0 := congrFun hk 0; have h1 := congrFun hk 1
      have h2 := congrFun hk 2; have h3 := congrFun hk 3
      fin_cases k <;> simp [ha₁.ne', ha₂.ne'] at h0 h1 h2 h3 <;> assumption
    · fin_cases k <;> simp [ha₁.ne', ha₂.ne']
  have hlc : ∀ u v : abelian4Lie, LieAlgebra.metricLeviCivita u v = 0 := fun u v ↦ by
    symm; rw [LieAlgebra.eq_metricLeviCivita_iff]; intro w
    have hbr : ∀ a b : abelian4Lie, ⁅a, b⁆ = 0 := fun a b ↦ MetricFinLie.ext_coords fun k ↦ by
      rw [MetricFinLie.bracket_toFun, MetricFinLie.toFun_zero]; fin_cases k <;> simp [abelian4Data]
    simp [hbr]
  refine ⟨hsk, hbij, fun x ↦ by ext y; simp [covariantDerivEnd_apply, hlc]⟩

theorem abelian4End_centralExtTwoForm_isClosed {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsClosedForm (centralExtTwoForm (abelian4End a₁ a₂)
      (abelian4End_props ha₁ ha₂).1 (abelian4End_props ha₁ ha₂).2.1) :=
  (abelian4End_props ha₁ ha₂).2.2.centralExtTwoForm_isClosed _ _

/-- **Table 1, Row 8**: `(ℝ⁴ ⊕_μ ℝξ, ⟨·,·⟩)` with orthonormal `{e₁, f₁, e₂, f₂, ξ}` and
`a₁, a₂ > 0`. -/
abbrev Table1Row8 (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) : Type :=
  CentralExtLieAlgebra abelian4Lie (centralExtTwoForm (abelian4End a₁ a₂)
      (abelian4End_props ha₁ ha₂).1 (abelian4End_props ha₁ ha₂).2.1)
    (abelian4End_centralExtTwoForm_isClosed ha₁ ha₂) 1 zero_lt_one

/-- Canonical strict CKY endomorphism `T` on `Table1Row8 a₁ a₂`. -/
def table1Row8End {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Table1Row8 a₁ a₂ ha₁ ha₂ →ₗ[ℝ] Table1Row8 a₁ a₂ ha₁ ha₂ :=
  centralExtEnd (abelian4End a₁ a₂)
@[simp] theorem table1Row8End_def {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    table1Row8End ha₁ ha₂ = centralExtEnd (abelian4End a₁ a₂) := by unfold table1Row8End; rfl
theorem table1Row8End_isCKYWith {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsCKYWith (table1Row8End ha₁ ha₂) CentralExtLieAlgebra.xi :=
  centralExtEnd_isCKYWith
    ((abelian4End_props ha₁ ha₂).2.2.isKY (abelian4End_props ha₁ ha₂).1) _ _ zero_lt_one
theorem table1Row8_center {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (LieAlgebra.center ℝ (Table1Row8 a₁ a₂ ha₁ ha₂)).toSubmodule = ℝ ∙ CentralExtLieAlgebra.xi :=
  center_centralExtLieAlgebra_eq_span_xi (abelian4End_props ha₁ ha₂).1 _ _ zero_lt_one
theorem table1Row8_ckySpace {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let L := Table1Row8 a₁ a₂ ha₁ ha₂
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) :=
  centralExt_ckySpace_of_props GramLieAlgebra.finrank (abelian4End_props ha₁ ha₂) _
theorem table1Row8_twoForm {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let B := centralExtBasis (hμ := abelian4End_centralExtTwoForm_isClosed ha₁ ha₂) abelian4Basis
    twoFormOfEnd (table1Row8End ha₁ ha₂) (table1Row8End_isCKYWith ha₁ ha₂).1 =
      a₁ • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        a₂ • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) := by
  rw [table1_twoForm_eq (S := abelian4End a₁ a₂) (t₁ := 1) (t₂ := 1) (a₁ := a₁) (a₂ := a₂)
    MetricFinLie.fourDimAdaptedBasis (table1Row8End_def ha₁ ha₂)
    (table1Row8End_isCKYWith ha₁ ha₂).1 abelian4Basis_def, one_mul, one_mul]

theorem table1Row8_isIsometricLieIsomorphic_swap {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsIsometricLieIsomorphic (Table1Row8 a₁ a₂ ha₁ ha₂) (Table1Row8 a₂ a₁ ha₂ ha₁) := by
  let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun u ↦ ![u 2, u 3, u 0, u 1]
  let sw := MetricFinLie.diag4IsometryEquiv (d := abelian4Data)
    (hG := diag4_posDef zero_lt_one zero_lt_one zero_lt_one zero_lt_one) f
    (fun u ↦ by ext k; fin_cases k <;> rfl) (fun u v ↦ by ext k; fin_cases k <;> rfl)
    (fun c u ↦ by ext k; fin_cases k <;> rfl) fun u ↦ by
      simp only [f, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_four,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]; ring
  refine (centralExt_isIsometricLieIsomorphic_iff_areEquivalentEnds
    (abelian4End_props ha₁ ha₂).1 (abelian4End_props ha₁ ha₂).2.1
    (abelian4End_centralExtTwoForm_isClosed ha₁ ha₂)
    (abelian4End_props ha₂ ha₁).1 (abelian4End_props ha₂ ha₁).2.1
    (abelian4End_centralExtTwoForm_isClosed ha₂ ha₁) zero_lt_one).mpr
    (Or.inl ⟨sw, fun u v ↦ MetricFinLie.ext_coords fun k ↦ ?_,
      fun u ↦ MetricFinLie.ext_coords fun k ↦ ?_⟩)
  · fin_cases k <;> simp [sw, f, MetricFinLie.bracket_toFun]
  · simp only [sw, MetricFinLie.diag4IsometryEquiv_toFun, abelian4End_apply,
      MetricFinLie.adaptedEnd_toFun]
    fin_cases k <;> simp [f]

/-! #### Remark 3.1: Sasakian Structures at $a_1 = a_2 = 1$ / $c = 1$ -/

private lemma centralExt_sasakian {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hp : IsSkewSymmetric S ∧ Function.Bijective S ∧ IsParallelEnd S)
    (hμ : IsClosedForm (centralExtTwoForm S hp.1 hp.2.1)) (hsq : ∀ x, S (S x) = -x) :
    IsSasakianMetricLieAlgebra
      (CentralExtLieAlgebra H (centralExtTwoForm S hp.1 hp.2.1) hμ 1 zero_lt_one) :=
  ⟨_, _, centralExtEnd_isSasakianStructure hp.1 hp.2.1 hp.2.2 hsq hμ⟩

theorem table1Row1_isSasakianStructure {t : ℝ} (ht : 0 < t) :
    IsSasakianStructure (table1Row1End ht zero_lt_one zero_lt_one) CentralExtLieAlgebra.xi := by
  unfold table1Row1End; exact centralExtEnd_isSasakianStructure
    (re2End_props ht zero_lt_one zero_lt_one).1 (re2End_props ht zero_lt_one zero_lt_one).2.1
    (re2End_props ht zero_lt_one zero_lt_one).2.2 MetricFinLie.adaptedEnd_sq_neg_id _
theorem table1Row1_isSasakianMetricLieAlgebra {t : ℝ} (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (Table1Row1 t 1 1 ht zero_lt_one zero_lt_one) :=
  ⟨_, _, table1Row1_isSasakianStructure ht⟩
theorem table1Row2_isSasakianMetricLieAlgebra {t : ℝ} (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (Table1Row2 t 1 1 ht zero_lt_one zero_lt_one) :=
  centralExt_sasakian (r2AffEnd_props ht zero_lt_one zero_lt_one) _
    MetricFinLie.adaptedEnd_sq_neg_id
theorem table1Row3_isSasakianMetricLieAlgebra {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (Table1Row3 lam t 1 1 hlam ht zero_lt_one one_ne_zero) :=
  centralExt_sasakian (r4LamEnd_props hlam ht zero_lt_one one_ne_zero) _
    MetricFinLie.adaptedEnd_sq_neg_id
theorem table1Row4_isSasakianMetricLieAlgebra {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) :
    IsSasakianMetricLieAlgebra
      (Table1Row4 t s 1 1 ht hs hs1 zero_lt_one zero_lt_one (fun _ ↦ le_rfl)) :=
  centralExt_sasakian (affAffEnd_props ht hs hs1 zero_lt_one zero_lt_one (fun _ ↦ le_rfl)) _
    MetricFinLie.adaptedEnd_sq_neg_id
theorem table1Row5_isSasakianMetricLieAlgebra {t : ℝ} (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (Table1Row5 t 1 ht zero_lt_one) :=
  centralExt_sasakian (d4HalfEnd_props ht zero_lt_one) _ MetricFinLie.adaptedEnd_sq_neg_id
theorem table1Row6_isSasakianMetricLieAlgebra {t : ℝ} (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (Table1Row6 t 1 ht zero_lt_one) :=
  centralExt_sasakian (d4TwoEnd_props ht zero_lt_one) _ MetricFinLie.adaptedEnd_sq_neg_id
theorem table1Row7_isSasakianMetricLieAlgebra {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (Table1Row7 delta t 1 hdelta ht one_ne_zero) :=
  centralExt_sasakian (d4PrimeEnd_props hdelta ht one_ne_zero) _ MetricFinLie.adaptedEnd_sq_neg_id
theorem table1Row8_isSasakianMetricLieAlgebra :
    IsSasakianMetricLieAlgebra (Table1Row8 1 1 zero_lt_one zero_lt_one) :=
  centralExt_sasakian (abelian4End_props zero_lt_one zero_lt_one) _
    MetricFinLie.adaptedEnd_sq_neg_id

end Table1Models

/-! ### 5. Example 1 and Printed-Formula Counterexample -/

section Example1

/-- **Example 1, Lie brackets**: in `Table1Row1 t a₁ a₂` (`g_{a₁,a₂,t}`), the
non-trivial brackets on `{e₁, f₁, e₂, f₂}` are `[e₁, e₂]_μ = -f₂`, `[e₁, f₂]_μ = e₂`,
`[e₁, f₁]_μ = (2 t / a₁) ξ`, and `[e₂, f₂]_μ = (2 t / a₂) ξ`. -/
theorem example1_brackets {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let e₁ : Table1Row1 t a₁ a₂ ht ha₁ ha₂ := CentralExtLieAlgebra.incl (re2Basis t ht 0)
    let f₁ : Table1Row1 t a₁ a₂ ht ha₁ ha₂ := CentralExtLieAlgebra.incl (re2Basis t ht 1)
    let e₂ : Table1Row1 t a₁ a₂ ht ha₁ ha₂ := CentralExtLieAlgebra.incl (re2Basis t ht 2)
    let f₂ : Table1Row1 t a₁ a₂ ht ha₁ ha₂ := CentralExtLieAlgebra.incl (re2Basis t ht 3)
    ⁅e₁, e₂⁆ = -f₂ ∧ ⁅e₁, f₂⁆ = e₂ ∧
      ⁅e₁, f₁⁆ = (2 * t / a₁) • CentralExtLieAlgebra.xi ∧
      ⁅e₂, f₂⁆ = (2 * t / a₂) • CentralExtLieAlgebra.xi := by
  dsimp only
  have hμ := adapted_centralExtTwoForm_basis (re2End_props ht ha₁ ha₂).1
    (re2End_props ht ha₁ ha₂).2.1 ha₁.ne' ha₂.ne'
    (MetricFinLie.fourDimAdaptedBasis (d := re2Data) (t₁ := t) (t₂ := t) (a₁ := a₁) (a₂ := a₂))
  have hfst : ∀ (i j : Fin 4) (v : re2Lie t ht),
      (∀ k, re2Data.br (Pi.single i 1) (Pi.single j 1) k = v.toLie.toFun k) →
      (⁅CentralExtLieAlgebra.incl (re2Basis t ht i), CentralExtLieAlgebra.incl (re2Basis t ht j)⁆ :
        Table1Row1 t a₁ a₂ ht ha₁ ha₂).toProd.1 = v := fun i j v hv ↦ by
    rw [CentralExtLieAlgebra.bracket_fst, CentralExtLieAlgebra.incl_fst,
      CentralExtLieAlgebra.incl_fst, re2Basis_def]; exact MetricFinLie.basis_bracket_eq hv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply CentralExtLieAlgebra.ext
  · exact hfst 0 2 (-re2Basis t ht 3) fun k ↦ by
      simp only [re2Basis_def, MetricFinLie.toFun_neg, MetricFinLie.toFun_basis_apply]
      fin_cases k <;> simp [re2Data]
  · rw [CentralExtLieAlgebra.bracket_snd]; simpa [re2Basis_def] using hμ 0 2
  · exact hfst 0 3 (re2Basis t ht 2) fun k ↦ by
      simp only [re2Basis_def, MetricFinLie.toFun_basis_apply]; fin_cases k <;> simp [re2Data]
  · rw [CentralExtLieAlgebra.bracket_snd]; simpa [re2Basis_def] using hμ 0 3
  · rw [CentralExtLieAlgebra.smul_fst, CentralExtLieAlgebra.xi_fst, smul_zero]
    exact hfst 0 1 0 fun k ↦ by simp only [MetricFinLie.toFun_zero]; fin_cases k <;> simp [re2Data]
  · rw [CentralExtLieAlgebra.bracket_snd]; simpa [re2Basis_def] using hμ 0 1
  · rw [CentralExtLieAlgebra.smul_fst, CentralExtLieAlgebra.xi_fst, smul_zero]
    exact hfst 2 3 0 fun k ↦ by simp only [MetricFinLie.toFun_zero]; fin_cases k <;> simp [re2Data]
  · rw [CentralExtLieAlgebra.bracket_snd]; simpa [re2Basis_def] using hμ 2 3

/-- **Example 1, `2`-form formula**: the strict CKY `2`-form associated to
`table1Row1End ht ha₁ ha₂` equals `a₁ t e¹ ∧ f¹ + a₂ t e² ∧ f²`. -/
theorem example1_twoForm {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let B := centralExtBasis (hμ := re2End_centralExtTwoForm_isClosed ht ha₁ ha₂) (re2Basis t ht)
    twoFormOfEnd (table1Row1End ht ha₁ ha₂) (table1Row1End_isCKYWith ht ha₁ ha₂).1 =
      (a₁ * t) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        (a₂ * t) • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) := by
  rw [table1Row1_twoForm ht ha₁ ha₂, mul_comm t a₁, mul_comm t a₂]

/-- **Counterexample to printed Example 1 (`\label{Re2}`, line 425)**: the printed formula
`S e₁ = f₁, S e₂ = a₂ f₂` omits the factor `a₁` on `S e₁`. On `re2Lie 1` (`t = 1`) at
`(a₁, a₂) = (2, 1)`, `S = re2End 1 1 1` is skew-symmetric, bijective, parallel, and satisfies
`S e₁ = f₁` and `S e₂ = a₂ • f₂`, yet `[e₁, f₁]_μ = 2 • ξ ≠ (2 * t * a₁⁻¹) • ξ = 1 • ξ`. -/
theorem example1_printed_coeff_counterexample :
    ∃ (S : re2Lie 1 zero_lt_one →ₗ[ℝ] re2Lie 1 zero_lt_one)
      (hS : IsSkewSymmetric S) (hbij : Function.Bijective S)
      (hμ : IsClosedForm (centralExtTwoForm S hS hbij)),
      IsParallelEnd S ∧ S (re2Basis 1 zero_lt_one 0) = re2Basis 1 zero_lt_one 1 ∧
      S (re2Basis 1 zero_lt_one 2) = (1 : ℝ) • re2Basis 1 zero_lt_one 3 ∧
      (⁅CentralExtLieAlgebra.incl (μ := centralExtTwoForm S hS hbij) (hμ := hμ)
          (r := 1) (hr := zero_lt_one) (re2Basis 1 zero_lt_one 0),
        CentralExtLieAlgebra.incl (re2Basis 1 zero_lt_one 1)⁆ :
          CentralExtLieAlgebra (re2Lie 1 zero_lt_one) (centralExtTwoForm S hS hbij) hμ 1
            zero_lt_one) = (2 : ℝ) • CentralExtLieAlgebra.xi ∧
      (⁅CentralExtLieAlgebra.incl (μ := centralExtTwoForm S hS hbij) (hμ := hμ)
          (r := 1) (hr := zero_lt_one) (re2Basis 1 zero_lt_one 0),
        CentralExtLieAlgebra.incl (re2Basis 1 zero_lt_one 1)⁆ :
          CentralExtLieAlgebra (re2Lie 1 zero_lt_one) (centralExtTwoForm S hS hbij) hμ 1
            zero_lt_one) ≠ (2 * (1 : ℝ) * (2 : ℝ)⁻¹) • CentralExtLieAlgebra.xi := by
  let S := re2End 1 zero_lt_one 1 1
  obtain ⟨hS, hbij, hpar⟩ := re2End_props zero_lt_one zero_lt_one zero_lt_one
  have hμ := re2End_centralExtTwoForm_isClosed zero_lt_one zero_lt_one zero_lt_one
  have hbr := by simpa only [div_one, mul_one] using
    (example1_brackets zero_lt_one zero_lt_one zero_lt_one).2.2.1
  refine ⟨S, hS, hbij, hμ, hpar, ?_, ?_, hbr, fun heq ↦ ?_⟩
  · rw [re2Basis_def]; apply MetricFinLie.ext_coords; intro k; fin_cases k <;> simp [S]
  · rw [re2Basis_def]; apply MetricFinLie.ext_coords; intro k; fin_cases k <;> simp [S]
  · have hsnd := congrArg (fun u ↦ u.toProd.2) (hbr ▸ heq); norm_num at hsnd

end Example1

end Papers.arxiv_2012_11054

end
