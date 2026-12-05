module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.UniformSpace.DiscreteUniformity
public import Mathlib.Topology.UniformSpace.Pi

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-!
# Linear Shifts of Finite Type and Linear Cellular Automata

Foundational definitions and preliminary results for linear symbolic dynamics over a group `G` and
a vector space alphabet `A` over a field `K`, with the prodiscrete uniform structure on `G → A`.

## Main declarations

* `Papers.arxiv_2011_14191.shiftAct`, `shiftActLinearEquiv`: left shift action on `G → A`,
  uniform continuity, linearity, and bridge to `SymbolicDynamics.FullShift.mulShift`.
* `Papers.arxiv_2011_14191.patternSet`, `sftSet`, `IsSubshift`, `IsSFT`: pattern sets, SFTs,
  and equivalence with `SymbolicDynamics.FullShift.MulSubshift`.
* `Papers.arxiv_2011_14191.LinearSubshift`: closed shift-invariant `K`-subspaces of `G → A`
  with `SetLike`, `CompleteLattice`, `MulAction G`, `ContinuousConstSMul G`, `patternSubmodule`,
  and `sftLinearSubshift`.
* `Papers.arxiv_2011_14191.sftSet_eq_sftSet_patternSet`, `exists_submodule_sftSet_eq`,
  `isSFT_of_fg_of_finiteDimensional`, `isSFT_constLinearSubshift_iff_fg`: Section 2.3 results.
* `Papers.arxiv_2011_14191.HasMemorySet`, `IsCellularAutomaton`, `HasLinearMemorySet`,
  `IsLinearCA`, `LinearCA`, `IsLinearCAOn`: cellular automata, linear cellular automata, the
  `K`-algebra `LinearCA K G A`, and restricted linear CAs.
* `Papers.arxiv_2011_14191.IsLinearSofic`, `HasLinearSoficMemorySet`, `IsPreInjectiveOn`,
  `IsStronglyIrreducible`: linear-sofic subshifts, pre-injectivity, and strong irreducibility.
* `Papers.arxiv_2011_14191.linearCAAlgEquivMatrix`, `isNilpotent_iff_matrix_isNilpotent`:
  canonical `K`-algebra isomorphism `LinearCA K G A ≃ₐ[K] Matrix ι ι (MonoidAlgebra K G)` and
  nilpotency characterization.

## Source correspondence

* Ceccherini-Silberstein, Coornaert, Phung, *On linear shifts of finite type and their
  endomorphisms*, `arXiv:2011.14191`: Section 1 (Equations (1.1)–(1.2)), Section 2.1,
  Section 2.3 (Lemma 2.2, Lemma 2.3, Proposition 2.4, Corollary 2.5), Section 2.4, and
  Section 2.5 (Proposition 2.8).
-/

open scoped Pointwise

namespace Papers.arxiv_2011_14191

@[expose] public section

/-! ### Left shift action and prodiscrete uniformity -/

section ShiftAct
variable {G A : Type*} [Group G]

/-- The left shift action of `G` on `G → A`, given by `(shiftAct g x) h = x (g⁻¹ * h)`. -/
def shiftAct (g : G) (x : G → A) : G → A := fun h ↦ x (g⁻¹ * h)
theorem shiftAct_def (g : G) (x : G → A) : shiftAct g x = fun h ↦ x (g⁻¹ * h) := rfl
@[simp, grind =] theorem shiftAct_apply (g : G) (x : G → A) (h : G) :
    shiftAct g x h = x (g⁻¹ * h) := rfl
/-- Compatibility between `shiftAct` and `SymbolicDynamics.FullShift.mulShift`. -/
theorem shiftAct_eq_mulShift (g : G) (x : G → A) :
    shiftAct g x = SymbolicDynamics.FullShift.mulShift g⁻¹ x := rfl
@[simp, grind =] theorem shiftAct_one (x : G → A) : shiftAct (1 : G) x = x := by
  ext h; simp [shiftAct_apply]
@[simp, grind =] theorem shiftAct_mul (g₁ g₂ : G) (x : G → A) :
    shiftAct (g₁ * g₂) x = shiftAct g₁ (shiftAct g₂ x) := by ext h; simp [shiftAct_apply, mul_assoc]
@[simp, grind =] theorem shiftAct_inv_shiftAct (g : G) (x : G → A) :
    shiftAct g⁻¹ (shiftAct g x) = x := by rw [← shiftAct_mul, inv_mul_cancel, shiftAct_one]
@[simp, grind =] theorem shiftAct_shiftAct_inv (g : G) (x : G → A) :
    shiftAct g (shiftAct g⁻¹ x) = x := by rw [← shiftAct_mul, mul_inv_cancel, shiftAct_one]
/-- Every shift map is uniformly continuous for the product uniformity on `G → A`. -/
theorem uniformContinuous_shiftAct [UniformSpace A] (g : G) :
    UniformContinuous (shiftAct (A := A) g) :=
  uniformContinuous_pi.mpr fun h ↦ Pi.uniformContinuous_proj (fun _ : G ↦ A) (g⁻¹ * h)
/-- Every shift map is continuous for the product topology on `G → A`. -/
@[fun_prop] theorem continuous_shiftAct [TopologicalSpace A] (g : G) :
    Continuous (shiftAct (A := A) g) := continuous_pi fun h ↦ continuous_apply (g⁻¹ * h)
@[simp, grind =] theorem shiftAct_zero [Zero A] (g : G) : shiftAct g (0 : G → A) = 0 := rfl
@[simp, grind =] theorem shiftAct_add [Add A] (g : G) (x y : G → A) :
    shiftAct g (x + y) = shiftAct g x + shiftAct g y := rfl
@[simp, grind =] theorem shiftAct_smul {R : Type*} [SMul R A] (g : G) (c : R) (x : G → A) :
    shiftAct g (c • x) = c • shiftAct g x := rfl

/-- The left shift action by `g : G` as a `K`-linear equivalence of `G → A`. -/
def shiftActLinearEquiv (K : Type*) [Semiring K] [AddCommMonoid A] [Module K A] (g : G) :
    (G → A) ≃ₗ[K] (G → A) where
  toFun := shiftAct g; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := shiftAct g⁻¹; left_inv := shiftAct_inv_shiftAct g; right_inv := shiftAct_shiftAct_inv g
@[simp, grind =] theorem shiftActLinearEquiv_apply {K : Type*} [Semiring K] [AddCommMonoid A]
    [Module K A] (g : G) (x : G → A) : shiftActLinearEquiv K g x = shiftAct g x := rfl
@[simp, grind =] theorem shiftActLinearEquiv_symm_apply {K : Type*} [Semiring K] [AddCommMonoid A]
    [Module K A] (g : G) (x : G → A) : (shiftActLinearEquiv K g).symm x = shiftAct g⁻¹ x := rfl
end ShiftAct
/-- A finite product of spaces with discrete uniformity carries the discrete uniformity. -/
theorem discreteUniformity_pi_of_finite {ι A : Type*} [Finite ι]
    [UniformSpace A] [DiscreteUniformity A] : DiscreteUniformity (ι → A) := by
  rw [discreteUniformity_iff_setRelId_mem_uniformity, Pi.uniformity,
    show (SetRel.id : SetRel (ι → A) (ι → A)) =
      ⋂ i : ι, (fun p : (ι → A) × (ι → A) ↦ (p.1 i, p.2 i)) ⁻¹' SetRel.id by
      ext ⟨x, y⟩; simp [SetRel.id, funext_iff]]
  exact Filter.iInter_mem.mpr fun i ↦ Filter.mem_iInf_of_mem i
    (Filter.preimage_mem_comap (DiscreteUniformity.relId_mem_uniformity A))
/-- The `K`-linear restriction map `(G → A) →ₗ[K] (D → A)` onto a subset `D ⊆ G`. -/
def restrictLinearMap (K A : Type*) {G : Type*} [Semiring K] [AddCommMonoid A] [Module K A]
    (D : Set G) : (G → A) →ₗ[K] (D → A) where
  toFun := D.domRestrict; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem restrictLinearMap_apply {K G A : Type*} [Semiring K] [AddCommMonoid A]
    [Module K A] (D : Set G) (x : G → A) : restrictLinearMap K A D x = D.domRestrict x := rfl

/-! ### Pattern sets, subshifts, and subshifts of finite type -/

section PatternsAndSFT
variable {G A : Type*}

/-- The set of patterns `X_D ⊆ A^D` obtained by restricting configurations in `X` to `D ⊆ G`. -/
def patternSet (X : Set (G → A)) (D : Set G) : Set (D → A) := D.domRestrict '' X
theorem patternSet_def (X : Set (G → A)) (D : Set G) : patternSet X D = D.domRestrict '' X := rfl
@[simp, grind =] theorem mem_patternSet {X : Set (G → A)} {D : Set G} {p : D → A} :
    p ∈ patternSet X D ↔ ∃ x ∈ X, D.domRestrict x = p := Iff.rfl
variable [Group G]
/-- The configuration set `Σ(D, P) = {x : G → A | ∀ g, (g⁻¹ • x)|_D ∈ P}`. -/
def sftSet (D : Set G) (P : Set (D → A)) : Set (G → A) :=
  {x | ∀ g : G, D.domRestrict (shiftAct g⁻¹ x) ∈ P}
theorem sftSet_def (D : Set G) (P : Set (D → A)) :
    sftSet D P = {x | ∀ g : G, D.domRestrict (shiftAct g⁻¹ x) ∈ P} := rfl
@[simp, grind =] theorem mem_sftSet {D : Set G} {P : Set (D → A)} {x : G → A} :
    x ∈ sftSet D P ↔ ∀ g : G, D.domRestrict (shiftAct g⁻¹ x) ∈ P := Iff.rfl
@[grind =] theorem domRestrict_shiftAct_inv_apply (D : Set G) (g : G) (x : G → A) (d : D) :
    D.domRestrict (shiftAct g⁻¹ x) d = x (g * d.1) := by
  simp [Set.domRestrict_apply, shiftAct_apply]
/-- Every `sftSet D P` is invariant under the left shift action. -/
theorem mapsTo_shiftAct_sftSet (D : Set G) (P : Set (D → A)) (g : G) :
    Set.MapsTo (shiftAct g) (sftSet D P) (sftSet D P) := fun x hx h ↦
  (show shiftAct h⁻¹ (shiftAct g x) = shiftAct (g⁻¹ * h)⁻¹ x by
    rw [← shiftAct_mul, mul_inv_rev, inv_inv]).symm ▸ hx (g⁻¹ * h)
/-- When `D` is finite and `A` is discrete, `sftSet D P` is closed in the product topology. -/
theorem isClosed_sftSet [TopologicalSpace A] [DiscreteTopology A]
    (D : Finset G) (P : Set (↥(D : Set G) → A)) : IsClosed (sftSet (D : Set G) P) := by
  rw [show sftSet (D : Set G) P =
      ⋂ g : G, (fun x : G → A ↦ (D : Set G).domRestrict (shiftAct g⁻¹ x)) ⁻¹' P by
    ext x; simp [mem_sftSet]]
  exact isClosed_iInter fun g ↦ (isClosed_discrete P).preimage
    ((continuous_pi fun d : ↥(D : Set G) ↦ continuous_apply d.1).comp (continuous_shiftAct g⁻¹))
/-- A subset `X ⊆ A^G` is a subshift if it is closed and invariant under `shiftAct`. -/
def IsSubshift [TopologicalSpace A] (X : Set (G → A)) : Prop :=
  IsClosed X ∧ ∀ g : G, Set.MapsTo (shiftAct g) X X
theorem isSubshift_def [TopologicalSpace A] (X : Set (G → A)) :
    IsSubshift X ↔ IsClosed X ∧ ∀ g : G, Set.MapsTo (shiftAct g) X X := Iff.rfl
/-- Bridge between `IsSubshift` and Mathlib's `SymbolicDynamics.FullShift.MulSubshift`. -/
theorem isSubshift_iff_mulSubshift [TopologicalSpace A] {X : Set (G → A)} :
    IsSubshift X ↔ ∃ S : SymbolicDynamics.FullShift.MulSubshift A G, S.carrier = X :=
  ⟨fun ⟨hc, hs⟩ ↦ ⟨⟨X, hc, fun g x hx ↦
      (show SymbolicDynamics.FullShift.mulShift g x = shiftAct g⁻¹ x by
        rw [shiftAct_eq_mulShift, inv_inv]) ▸ hs g⁻¹ hx⟩, rfl⟩,
    fun ⟨S, hS⟩ ↦ hS ▸ ⟨S.isClosed, fun g x hx ↦ S.mapsTo g⁻¹ hx⟩⟩
/-- For a finite window `D` over a discrete alphabet `A`, `sftSet D P` is a subshift. -/
theorem isSubshift_sftSet [TopologicalSpace A] [DiscreteTopology A]
    (D : Finset G) (P : Set (↥(D : Set G) → A)) : IsSubshift (sftSet (D : Set G) P) :=
  ⟨isClosed_sftSet D P, mapsTo_shiftAct_sftSet (D : Set G) P⟩
/-- A subset `X ⊆ A^G` is an SFT if `X = sftSet D P` for a finite window `D` and `P ⊆ A^D`. -/
def IsSFT (X : Set (G → A)) : Prop :=
  ∃ (D : Finset G) (P : Set (↥(D : Set G) → A)), X = sftSet (D : Set G) P
theorem isSFT_def (X : Set (G → A)) :
    IsSFT X ↔ ∃ (D : Finset G) (P : Set (↥(D : Set G) → A)), X = sftSet (D : Set G) P := Iff.rfl
/-- Every SFT over a discrete alphabet is a subshift. -/
theorem IsSFT.isSubshift [TopologicalSpace A] [DiscreteTopology A] {X : Set (G → A)}
    (hX : IsSFT X) : IsSubshift X := let ⟨D, P, h⟩ := hX; h ▸ isSubshift_sftSet D P
/-- Base change for SFT windows: `D ⊆ E` implies `sftSet D P = sftSet E (patternSet _ E)`. -/
theorem sftSet_eq_sftSet_patternSet {D E : Set G} {P : Set (D → A)} (hDE : D ⊆ E) :
    sftSet D P = sftSet E (patternSet (sftSet D P) E) := by
  ext x; refine ⟨fun hx g ↦ ⟨shiftAct g⁻¹ x, mapsTo_shiftAct_sftSet D P g⁻¹ hx, rfl⟩, fun hx g ↦ ?_⟩
  rcases hx g with ⟨y, hy, hEq⟩
  exact (show D.domRestrict (shiftAct g⁻¹ x) = D.domRestrict (shiftAct 1⁻¹ y) by
    ext ⟨d, hd⟩; simpa [Set.domRestrict_apply, shiftAct_apply] using
      (congr_fun hEq ⟨d, hDE hd⟩).symm) ▸ hy 1
/-- Specialization of `sftSet_eq_sftSet_patternSet` to `E = D`. -/
theorem sftSet_eq_sftSet_patternSet_self (D : Set G) (P : Set (D → A)) :
    sftSet D P = sftSet D (patternSet (sftSet D P) D) := sftSet_eq_sftSet_patternSet Set.Subset.rfl
end PatternsAndSFT

/-! ### Linear subshifts -/

/-- A closed, shift-invariant `K`-vector subspace of `G → A`. -/
structure LinearSubshift (K G A : Type*) [Field K] [Group G] [AddCommGroup A] [Module K A]
    [UniformSpace A] extends Submodule K (G → A) where
  /-- Closedness in the prodiscrete topology. -/
  isClosed' : IsClosed (carrier : Set (G → A))
  /-- Invariance under the left shift action. -/
  shift_mem' : ∀ g : G, ∀ x ∈ carrier, shiftAct g x ∈ carrier

section LinearSubshiftAPI
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]
namespace LinearSubshift
/-- The `SetLike` instance viewing a `LinearSubshift` as a set of configurations. -/
instance instSetLike : SetLike (LinearSubshift K G A) (G → A) where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr; exact SetLike.coe_injective h
/-- Inclusion partial order on `LinearSubshift K G A`. -/
instance instPartialOrder : PartialOrder (LinearSubshift K G A) := .ofSetLike _
/-- Membership closure under addition and negation on `LinearSubshift`. -/
instance instAddSubgroupClass : AddSubgroupClass (LinearSubshift K G A) (G → A) where
  add_mem {L} := L.add_mem'; zero_mem {L} := L.zero_mem'
  neg_mem {L} {_} hx := L.toSubmodule.neg_mem hx
/-- Membership closure under scalar multiplication by `K` on `LinearSubshift`. -/
instance instSMulMemClass : SMulMemClass (LinearSubshift K G A) K (G → A) where
  smul_mem {L} := L.smul_mem'
@[ext] theorem ext {L₁ L₂ : LinearSubshift K G A} (h : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ :=
  SetLike.ext h
@[simp, grind =] theorem coe_toSubmodule (L : LinearSubshift K G A) :
    (L.toSubmodule : Set (G → A)) = (L : Set (G → A)) := rfl
@[simp, grind =] theorem mem_toSubmodule {L : LinearSubshift K G A} {x : G → A} :
    x ∈ L.toSubmodule ↔ x ∈ L := Iff.rfl
theorem isClosed (L : LinearSubshift K G A) : IsClosed (L : Set (G → A)) := L.isClosed'
theorem shift_mem (L : LinearSubshift K G A) (g : G) {x : G → A} (hx : x ∈ L) :
    shiftAct g x ∈ L := L.shift_mem' g x hx
theorem isSubshift (L : LinearSubshift K G A) : IsSubshift (L : Set (G → A)) :=
  ⟨L.isClosed, fun g _ hx ↦ L.shift_mem g hx⟩
/-- Arbitrary intersections of linear subshifts are linear subshifts. -/
instance instInfSet : InfSet (LinearSubshift K G A) where
  sInf S :=
    { carrier := ⋂ L ∈ S, (L : Set (G → A))
      add_mem' := fun hx hy ↦ Set.mem_biInter fun L hL ↦
        L.add_mem' (Set.mem_iInter₂.mp hx L hL) (Set.mem_iInter₂.mp hy L hL)
      zero_mem' := Set.mem_biInter fun L _ ↦ L.zero_mem'
      smul_mem' := fun c _ hx ↦ Set.mem_biInter fun L hL ↦
        L.smul_mem' c (Set.mem_iInter₂.mp hx L hL)
      isClosed' := isClosed_biInter fun L _ ↦ L.isClosed'
      shift_mem' := fun g x hx ↦ Set.mem_biInter fun L hL ↦
        L.shift_mem' g x (Set.mem_iInter₂.mp hx L hL) }
/-- The full shift `A^G` as a linear subshift. -/
instance instTop : Top (LinearSubshift K G A) where
  top := { toSubmodule := ⊤, isClosed' := isClosed_univ, shift_mem' := fun _ _ _ ↦ trivial }
/-- Binary intersection of linear subshifts. -/
instance instMin : Min (LinearSubshift K G A) where
  min L₁ L₂ :=
    { toSubmodule := L₁.toSubmodule ⊓ L₂.toSubmodule, isClosed' := L₁.isClosed'.inter L₂.isClosed'
      shift_mem' := fun g x hx ↦ ⟨L₁.shift_mem' g x hx.1, L₂.shift_mem' g x hx.2⟩ }
/-- Complete lattice structure on `LinearSubshift K G A`, with `sInf` given by intersection. -/
instance instCompleteLattice : CompleteLattice (LinearSubshift K G A) :=
  { completeLatticeOfInf (LinearSubshift K G A) (fun _ ↦
      ⟨fun L hL _ hx ↦ Set.mem_iInter₂.mp hx L hL,
        fun _ hT _ hx ↦ Set.mem_biInter fun _ hL ↦ hT hL hx⟩) with
    top := ⊤, le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·), inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩ }
@[simp, grind =] theorem coe_top : ((⊤ : LinearSubshift K G A) : Set (G → A)) = Set.univ := rfl
@[simp] theorem mem_top (x : G → A) : x ∈ (⊤ : LinearSubshift K G A) := trivial
@[simp, grind =] theorem coe_inf (L₁ L₂ : LinearSubshift K G A) :
    ((L₁ ⊓ L₂ : LinearSubshift K G A) : Set (G → A)) = (L₁ : Set (G → A)) ∩ L₂ := rfl
@[simp, grind =] theorem mem_inf {L₁ L₂ : LinearSubshift K G A} {x : G → A} :
    x ∈ L₁ ⊓ L₂ ↔ x ∈ L₁ ∧ x ∈ L₂ := Iff.rfl
@[simp, grind =] theorem coe_sInf (S : Set (LinearSubshift K G A)) :
    ((sInf S : LinearSubshift K G A) : Set (G → A)) = ⋂ L ∈ S, (L : Set (G → A)) := rfl
@[simp, grind =] theorem mem_sInf {S : Set (LinearSubshift K G A)} {x : G → A} :
    x ∈ sInf S ↔ ∀ L ∈ S, x ∈ L := Set.mem_iInter₂
@[simp, grind =] theorem coe_iInf {ι : Sort*} (f : ι → LinearSubshift K G A) :
    ((⨅ i, f i : LinearSubshift K G A) : Set (G → A)) = ⋂ i, (f i : Set (G → A)) := by
  simp [iInf, coe_sInf]
@[simp, grind =] theorem mem_iInf {ι : Sort*} {f : ι → LinearSubshift K G A} {x : G → A} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl
/-- Over a `T1Space` alphabet, the bottom linear subshift consists solely of `0`. -/
@[simp, grind =] theorem mem_bot [T1Space A] {x : G → A} :
    x ∈ (⊥ : LinearSubshift K G A) ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem _⟩
  let zeroShift : LinearSubshift K G A :=
    { toSubmodule := ⊥, isClosed' := isClosed_singleton
      shift_mem' := fun g y hy ↦ by
        have hy0 : y = 0 := hy; change shiftAct g y ∈ (⊥ : Submodule K (G → A))
        rw [hy0, shiftAct_zero]; exact Submodule.zero_mem _ }
  exact (bot_le : (⊥ : LinearSubshift K G A) ≤ zeroShift) hx
/-- The left shift action of `G` restricted to a linear subshift `L`. -/
instance instMulAction (L : LinearSubshift K G A) : MulAction G L where
  smul g x := ⟨shiftAct g x.1, L.shift_mem g x.2⟩
  one_smul x := Subtype.ext (shiftAct_one x.1)
  mul_smul g₁ g₂ x := Subtype.ext (shiftAct_mul g₁ g₂ x.1)
@[simp, grind =] theorem coe_smul_group (L : LinearSubshift K G A) (g : G) (x : L) :
    ((g • x : L) : G → A) = shiftAct g x.1 := rfl
/-- The shift action on a linear subshift is uniformly continuous for each `g : G`. -/
theorem uniformContinuous_const_smul (L : LinearSubshift K G A) (g : G) :
    UniformContinuous (fun x : L ↦ g • x) :=
  ((uniformContinuous_shiftAct g).comp uniformContinuous_subtype_val).subtype_mk _
/-- Continuity of the left shift action on a linear subshift. -/
instance instContinuousConstSMul (L : LinearSubshift K G A) : ContinuousConstSMul G L where
  continuous_const_smul g := (L.uniformContinuous_const_smul g).continuous
/-- The vector subspace of admissible patterns of a linear subshift `L` on `D ⊆ G`. -/
def patternSubmodule (L : LinearSubshift K G A) (D : Set G) : Submodule K (D → A) :=
  L.toSubmodule.map (restrictLinearMap K A D)
@[simp, grind =] theorem coe_patternSubmodule (L : LinearSubshift K G A) (D : Set G) :
    (L.patternSubmodule D : Set (D → A)) = patternSet (L : Set (G → A)) D := rfl
@[simp, grind =] theorem mem_patternSubmodule (L : LinearSubshift K G A) (D : Set G) {p : D → A} :
    p ∈ L.patternSubmodule D ↔ p ∈ patternSet (L : Set (G → A)) D := Iff.rfl
end LinearSubshift
/-- The linear SFT associated with a finite window `D` and a vector subspace `W ≤ A^D`. -/
def sftLinearSubshift [DiscreteTopology A] (D : Finset G)
    (W : Submodule K (↥(D : Set G) → A)) : LinearSubshift K G A where
  carrier := sftSet (D : Set G) (W : Set (↥(D : Set G) → A))
  add_mem' hx hy g := W.add_mem (hx g) (hy g); zero_mem' _ := W.zero_mem
  smul_mem' c _ hx g := W.smul_mem c (hx g)
  isClosed' := isClosed_sftSet D (W : Set (↥(D : Set G) → A))
  shift_mem' g _ hx := mapsTo_shiftAct_sftSet (D : Set G) (W : Set (↥(D : Set G) → A)) g hx
@[simp, grind =] theorem coe_sftLinearSubshift [DiscreteTopology A] (D : Finset G)
    (W : Submodule K (↥(D : Set G) → A)) :
    (sftLinearSubshift D W : Set (G → A)) = sftSet (D : Set G) (W : Set (↥(D : Set G) → A)) := rfl
@[simp, grind =] theorem mem_sftLinearSubshift [DiscreteTopology A] (D : Finset G)
    (W : Submodule K (↥(D : Set G) → A)) {x : G → A} :
    x ∈ sftLinearSubshift D W ↔ x ∈ sftSet (D : Set G) (W : Set (↥(D : Set G) → A)) := Iff.rfl
end LinearSubshiftAPI

/-! ### Section 2.3: Linear subshifts of finite type -/

section LinearSFTResults
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]

/-- A linear SFT with defining memory set `D` is defined by `L.patternSubmodule D`. -/
theorem sftSet_patternSubmodule_eq (L : LinearSubshift K G A) (D : Finset G)
    (hD : ∃ P : Set (↥(D : Set G) → A), (L : Set (G → A)) = sftSet (D : Set G) P) :
    (L : Set (G → A)) = sftSet (D : Set G) (L.patternSubmodule (D : Set G) : Set _) := by
  rcases hD with ⟨P, hP⟩; rw [LinearSubshift.coe_patternSubmodule, hP]
  exact sftSet_eq_sftSet_patternSet_self (D : Set G) P
/-- Every linear SFT with memory set `D` admits a defining subspace `W ≤ A^D`. -/
theorem exists_submodule_sftSet_eq (L : LinearSubshift K G A) (D : Finset G)
    (hD : ∃ P : Set (↥(D : Set G) → A), (L : Set (G → A)) = sftSet (D : Set G) P) :
    ∃ W : Submodule K (↥(D : Set G) → A),
      (L : Set (G → A)) = sftSet (D : Set G) (W : Set (↥(D : Set G) → A)) :=
  ⟨L.patternSubmodule (D : Set G), sftSet_patternSubmodule_eq L D hD⟩
/-- Every finite-dimensional linear subshift over a finitely generated group is of finite type. -/
theorem isSFT_of_fg_of_finiteDimensional [Group.FG G] (L : LinearSubshift K G A)
    [FiniteDimensional K L] : IsSFT (L : Set (G → A)) := by
  classical
  obtain ⟨_, S₀, _, hS₀⟩ := Group.fg_iff'.mp ‹Group.FG G›
  let S : Finset G := S₀ ∪ S₀.image (·⁻¹) ∪ {1}
  have h1S : (1 : G) ∈ S := by simp [S]
  have hinvS : ∀ s ∈ S, s⁻¹ ∈ S := fun s hs ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs ⊢
    rcases hs with (hs | ⟨t, ht, rfl⟩) | rfl
    · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
    · exact Or.inl (Or.inl (by simpa using ht))
    · exact Or.inr inv_one
  have hgenS : Subgroup.closure (S : Set G) = ⊤ :=
    eq_top_iff.mpr (hS₀ ▸ Subgroup.closure_mono fun s hs ↦ by simp [S, hs])
  have hBmono : ∀ {m n : ℕ}, m ≤ n → S ^ m ⊆ S ^ n := fun hmn ↦ by
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => intro g hg; simpa only [pow_succ, mul_one] using Finset.mul_mem_mul (ih hg) h1S
  have hBcov : ∀ g : G, ∃ n : ℕ, g ∈ S ^ n := fun g ↦ by
    have hinvPow : ∀ n, ∀ x ∈ S ^ n, x⁻¹ ∈ S ^ n := fun n ↦ by
      induction n with
      | zero => intro x hx; rw [pow_zero, Finset.mem_one] at hx; simp [hx]
      | succ n ih =>
        intro x hx; rw [pow_succ, Finset.mem_mul] at hx; rcases hx with ⟨y, hy, s, hs, rfl⟩
        rw [mul_inv_rev, pow_succ']; exact Finset.mul_mem_mul (hinvS s hs) (ih y hy)
    let H : Subgroup G :=
      { carrier := {x | ∃ n, x ∈ S ^ n}, one_mem' := ⟨0, by simp⟩
        mul_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨n + m, by rw [pow_add]; exact Finset.mul_mem_mul hn hm⟩
        inv_mem' := fun ⟨n, hn⟩ ↦ ⟨n, hinvPow n _ hn⟩ }
    have htop : H = ⊤ := eq_top_iff.mpr (hgenS ▸ (Subgroup.closure_le H).mpr fun s hs ↦
      ⟨1, by simpa using hs⟩)
    exact show g ∈ H by rw [htop]; trivial
  let kerN : ℕ → Submodule K L := fun n ↦
    LinearMap.ker ((restrictLinearMap K A ((S ^ n : Finset G) : Set G)).comp L.toSubmodule.subtype)
  have hker_anti : ∀ {m n}, m ≤ n → kerN n ≤ kerN m := fun hmn x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢; ext ⟨g, hg⟩; exact congr_fun hx ⟨g, hBmono hmn hg⟩
  have hne : ∃ k, ∃ n, Module.finrank K (kerN n) = k := ⟨Module.finrank K (kerN 0), 0, rfl⟩
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec hne
  have hker_bot : kerN n₀ = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    ext g; obtain ⟨m, hm⟩ := hBcov g
    have hle : kerN (max n₀ m) ≤ kerN n₀ := hker_anti (le_max_left n₀ m)
    have hfr : Module.finrank K (kerN (max n₀ m)) = Module.finrank K (kerN n₀) :=
      le_antisymm (Submodule.finrank_mono hle) (hn₀ ▸ Nat.find_min' hne ⟨max n₀ m, rfl⟩)
    have hxm : x ∈ kerN (max n₀ m) := (Submodule.eq_of_le_of_finrank_eq hle hfr) ▸ hx
    exact congr_fun (LinearMap.mem_ker.mp hxm) ⟨g, hBmono (le_max_right n₀ m) hm⟩
  let Δ : Finset G := S ^ n₀; let D : Finset G := S * Δ
  have hΔD : Δ ⊆ D := fun d hd ↦ by simpa only [D, one_mul] using Finset.mul_mem_mul h1S hd
  have h1D : (1 : G) ∈ D := hΔD (hBmono (Nat.zero_le n₀) (by simp))
  refine ⟨D, patternSet (L : Set (G → A)) (D : Set G), ?_⟩
  ext x; refine ⟨fun hx g ↦ ⟨shiftAct g⁻¹ x, L.shift_mem g⁻¹ hx, rfl⟩, fun hx ↦ ?_⟩
  have huniq : ∀ y z : L, (∀ d ∈ Δ, y.1 d = z.1 d) → y = z := fun y z hyz ↦ by
    have hsub : y - z ∈ kerN n₀ := by
      rw [LinearMap.mem_ker]; ext ⟨d, hd⟩; exact sub_eq_zero.mpr (hyz d hd)
    rw [hker_bot, Submodule.mem_bot, sub_eq_zero] at hsub; exact hsub
  choose xg hxg_mem hxg_eq using hx
  have hxg_val : ∀ g d, d ∈ D → xg g d = x (g * d) := fun g d hd ↦ by
    simpa [Set.domRestrict_apply, shiftAct_apply] using congr_fun (hxg_eq g) ⟨d, hd⟩
  have hind : ∀ n g, g ∈ S ^ n → xg g = shiftAct g⁻¹ (xg 1) := fun n ↦ by
    induction n with
    | zero => intro g hg; rw [pow_zero, Finset.mem_one] at hg; subst hg; simp
    | succ n ih =>
      rintro _ hh; rw [pow_succ, Finset.mem_mul] at hh; rcases hh with ⟨g, hg, s, hs, rfl⟩
      exact congr_arg Subtype.val (huniq ⟨xg (g * s), hxg_mem (g * s)⟩
        ⟨shiftAct (g * s)⁻¹ (xg 1), L.shift_mem (g * s)⁻¹ (hxg_mem 1)⟩ fun d hd ↦ by
          calc xg (g * s) d = x (g * s * d) := hxg_val (g * s) d (hΔD hd)
            _ = xg g (s * d) := by rw [mul_assoc, ← hxg_val g (s * d) (Finset.mul_mem_mul hs hd)]
            _ = shiftAct (g * s)⁻¹ (xg 1) d := by rw [ih g hg]; simp [shiftAct_apply, mul_assoc])
  have hxEq : x = xg 1 := funext fun g ↦ by
    obtain ⟨n, hn⟩ := hBcov g
    calc x g = x (g * 1) := by rw [mul_one]
      _ = xg g 1 := (hxg_val g 1 h1D).symm
      _ = xg 1 g := by rw [hind n g hn]; simp [shiftAct_apply]
  exact hxEq ▸ hxg_mem 1
end LinearSFTResults

section ConstLinearSubshift
variable (K G A : Type*) [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]
  [T2Space A]
/-- The linear subshift consisting of all constant configurations in `G → A`. -/
def constLinearSubshift : LinearSubshift K G A where
  carrier := {x | ∀ g h : G, x g = x h}; zero_mem' _ _ := rfl
  add_mem' hx hy g h := by simp [hx g h, hy g h]
  smul_mem' c _ hx g h := by simp [hx g h]
  isClosed' := by
    rw [show {x : G → A | ∀ g h : G, x g = x h} = ⋂ g : G, ⋂ h : G, {x | x g = x h} by ext x; simp]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun h ↦
      isClosed_eq (continuous_apply g) (continuous_apply h)
  shift_mem' k _ hx g h := hx (k⁻¹ * g) (k⁻¹ * h)
/-- The canonical `K`-linear equivalence between `constLinearSubshift K G A` and `A`. -/
def constLinearSubshiftEquiv : constLinearSubshift K G A ≃ₗ[K] A where
  toFun x := x.1 1; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun a := ⟨Function.const G a, fun _ _ ↦ rfl⟩
  left_inv x := Subtype.ext (funext fun g ↦ x.2 1 g); right_inv _ := rfl
variable {K G A}
@[simp, grind =] theorem mem_constLinearSubshift {x : G → A} :
    x ∈ constLinearSubshift K G A ↔ ∀ g h : G, x g = x h := Iff.rfl
@[simp, grind =] theorem constLinearSubshiftEquiv_apply (x : constLinearSubshift K G A) :
    constLinearSubshiftEquiv K G A x = x.1 1 := rfl
@[simp, grind =] theorem constLinearSubshiftEquiv_symm_apply (a : A) :
    ((constLinearSubshiftEquiv K G A).symm a : G → A) = Function.const G a := rfl
/-- For nontrivial finite-dimensional `A`, `constLinearSubshift K G A` is SFT iff `Group.FG G`. -/
theorem isSFT_constLinearSubshift_iff_fg [Nontrivial A] [FiniteDimensional K A] :
    IsSFT (constLinearSubshift K G A : Set (G → A)) ↔ Group.FG G := by
  refine ⟨fun ⟨D, P, hDP⟩ ↦ ?_, fun _ ↦ ?_⟩
  · classical
    let H : Subgroup G := Subgroup.closure (D : Set G); obtain ⟨a, ha⟩ := exists_ne (0 : A)
    let x : G → A := fun g ↦ if g ∈ H then 0 else a
    have hconst : ∀ b : A, Function.const G b ∈ sftSet (D : Set G) P := fun b ↦ hDP ▸ fun _ _ ↦ rfl
    have hxSFT : x ∈ sftSet (D : Set G) P := fun g ↦ by
      by_cases hg : g ∈ H
      · convert hconst 0 1 using 1; ext ⟨d, hd⟩; simp [x, H.mul_mem hg (Subgroup.subset_closure hd)]
      · convert hconst a 1 using 1; ext ⟨d, hd⟩
        have hgd : g * d ∉ H := fun hm ↦
          hg (by simpa using H.mul_mem hm (H.inv_mem (Subgroup.subset_closure hd)))
        simp [x, hgd]
    rw [← hDP] at hxSFT
    have hHtop : H = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      by_contra hgH; have hgx : x g = x 1 := hxSFT g 1
      simp only [x, hgH, ↓reduceIte, H.one_mem] at hgx; exact ha hgx
    exact Group.fg_iff.mpr ⟨(D : Set G), hHtop, D.finite_toSet⟩
  · have : FiniteDimensional K (constLinearSubshift K G A) :=
      (constLinearSubshiftEquiv K G A).symm.finiteDimensional
    exact isSFT_of_fg_of_finiteDimensional (constLinearSubshift K G A)
end ConstLinearSubshift

/-! ### Cellular automata and linear cellular automata -/

section CellularAutomata
variable {G B A C : Type*} [Group G]

/-- A map `τ : (G → B) → (G → A)` has finite memory set `M` if `τ x g` depends on `(g⁻¹ • x)|_M`. -/
def HasMemorySet (τ : (G → B) → (G → A)) (M : Finset G) : Prop :=
  ∃ μ : (↥(M : Set G) → B) → A, ∀ (x : G → B) (g : G), τ x g = μ (fun m ↦ x (g * m.1))
theorem hasMemorySet_def (τ : (G → B) → (G → A)) (M : Finset G) :
    HasMemorySet τ M ↔ ∃ μ : (↥(M : Set G) → B) → A, ∀ x g, τ x g = μ (fun m ↦ x (g * m.1)) :=
  Iff.rfl
/-- A map `τ : (G → B) → (G → A)` is a cellular automaton if it admits a finite memory set. -/
def IsCellularAutomaton (τ : (G → B) → (G → A)) : Prop := ∃ M : Finset G, HasMemorySet τ M
theorem isCellularAutomaton_def (τ : (G → B) → (G → A)) :
    IsCellularAutomaton τ ↔
      ∃ (M : Finset G) (μ : (↥(M : Set G) → B) → A), ∀ x g, τ x g = μ (fun m ↦ x (g * m.1)) :=
  Iff.rfl
theorem HasMemorySet.mono {τ : (G → B) → (G → A)} {M₁ M₂ : Finset G}
    (h : HasMemorySet τ M₁) (hsub : M₁ ⊆ M₂) : HasMemorySet τ M₂ :=
  let ⟨μ, hμ⟩ := h; ⟨fun p ↦ μ (fun m ↦ p ⟨m.1, hsub m.2⟩), fun x g ↦ hμ x g⟩
theorem HasMemorySet.comp {τ₁ : (G → B) → (G → A)} {τ₂ : (G → C) → (G → B)}
    {M₁ M₂ : Finset G} (h₁ : HasMemorySet τ₁ M₁) (h₂ : HasMemorySet τ₂ M₂) :
    HasMemorySet (τ₁ ∘ τ₂) (by classical exact M₁ * M₂) := by
  classical
  rcases h₁ with ⟨μ₁, hμ₁⟩; rcases h₂ with ⟨μ₂, hμ₂⟩
  exact ⟨fun p ↦ μ₁ (fun m₁ ↦ μ₂ (fun m₂ ↦ p ⟨m₁.1 * m₂.1, Finset.mul_mem_mul m₁.2 m₂.2⟩)),
    fun x g ↦ by simp only [Function.comp_apply, hμ₁, hμ₂, mul_assoc]⟩
theorem IsCellularAutomaton.comp {τ₁ : (G → B) → (G → A)} {τ₂ : (G → C) → (G → B)}
    (h₁ : IsCellularAutomaton τ₁) (h₂ : IsCellularAutomaton τ₂) :
    IsCellularAutomaton (τ₁ ∘ τ₂) := by
  classical
  rcases h₁ with ⟨M₁, hM₁⟩; rcases h₂ with ⟨M₂, hM₂⟩; exact ⟨M₁ * M₂, hM₁.comp hM₂⟩
/-- Every cellular automaton is `G`-equivariant with respect to the left shift action. -/
theorem IsCellularAutomaton.shift_equivariant {τ : (G → B) → (G → A)}
    (hτ : IsCellularAutomaton τ) (g : G) (x : G → B) : τ (shiftAct g x) = shiftAct g (τ x) := by
  rcases hτ with ⟨_, μ, hμ⟩; ext h; simp only [shiftAct_apply, hμ, mul_assoc]
/-- Every cellular automaton is uniformly continuous for the prodiscrete uniform structure. -/
theorem IsCellularAutomaton.uniformContinuous [UniformSpace B] [DiscreteUniformity B]
    [UniformSpace A] {τ : (G → B) → (G → A)} (hτ : IsCellularAutomaton τ) :
    UniformContinuous τ := by
  rcases hτ with ⟨M, μ, hμ⟩
  have : DiscreteUniformity (↥(M : Set G) → B) := discreteUniformity_pi_of_finite
  refine uniformContinuous_pi.mpr fun g ↦ ?_
  rw [show (fun x : G → B ↦ τ x g) = μ ∘ fun x : G → B ↦ fun m : ↥(M : Set G) ↦ x (g * m.1) from
    funext fun x ↦ hμ x g]
  exact (DiscreteUniformity.uniformContinuous (X := ↥(M : Set G) → B) μ).comp
    (uniformContinuous_pi.mpr fun m ↦ Pi.uniformContinuous_proj (fun _ : G ↦ B) (g * m.1))
/-- Every cellular automaton is continuous for the prodiscrete topology. -/
theorem IsCellularAutomaton.continuous [UniformSpace B] [DiscreteUniformity B]
    [UniformSpace A] {τ : (G → B) → (G → A)} (hτ : IsCellularAutomaton τ) : Continuous τ :=
  hτ.uniformContinuous.continuous
end CellularAutomata

/-- `τ` has linear memory set `M` if it is given by a `K`-linear local defining map on `M`. -/
def HasLinearMemorySet (K : Type*) [Field K] {G B A : Type*} [Group G]
    [AddCommGroup B] [Module K B] [AddCommGroup A] [Module K A]
    (τ : (G → B) → (G → A)) (M : Finset G) : Prop :=
  ∃ μ : (↥(M : Set G) → B) →ₗ[K] A, ∀ (x : G → B) (g : G), τ x g = μ (fun m ↦ x (g * m.1))
/-- A `K`-linear cellular automaton admits a finite linear memory set. -/
def IsLinearCA (K : Type*) [Field K] {G B A : Type*} [Group G]
    [AddCommGroup B] [Module K B] [AddCommGroup A] [Module K A]
    (τ : (G → B) → (G → A)) : Prop := ∃ M : Finset G, HasLinearMemorySet K τ M

section LinearCA
variable {K G B A C : Type*} [Field K] [Group G]
  [AddCommGroup B] [Module K B] [AddCommGroup A] [Module K A] [AddCommGroup C] [Module K C]
theorem hasLinearMemorySet_def (τ : (G → B) → (G → A)) (M : Finset G) :
    HasLinearMemorySet K τ M ↔
      ∃ μ : (↥(M : Set G) → B) →ₗ[K] A, ∀ x g, τ x g = μ (fun m ↦ x (g * m.1)) := Iff.rfl
theorem isLinearCA_def (τ : (G → B) → (G → A)) :
    IsLinearCA K τ ↔ ∃ (M : Finset G) (μ : (↥(M : Set G) → B) →ₗ[K] A),
      ∀ x g, τ x g = μ (fun m ↦ x (g * m.1)) := Iff.rfl
theorem IsLinearCA.isCellularAutomaton {τ : (G → B) → (G → A)} (h : IsLinearCA K τ) :
    IsCellularAutomaton τ := let ⟨M, μ, hμ⟩ := h; ⟨M, μ, hμ⟩
theorem HasLinearMemorySet.mono {τ : (G → B) → (G → A)} {M₁ M₂ : Finset G}
    (h : HasLinearMemorySet K τ M₁) (hsub : M₁ ⊆ M₂) : HasLinearMemorySet K τ M₂ :=
  let ⟨μ, hμ⟩ := h
  ⟨{ toFun := fun p ↦ μ (fun m ↦ p ⟨m.1, hsub m.2⟩)
     map_add' := fun _ _ ↦ μ.map_add _ _, map_smul' := fun c _ ↦ μ.map_smul c _ }, hμ⟩
/-- A map with finite memory set `M` is `K`-linear iff its local defining map on `M` is linear. -/
theorem hasLinearMemorySet_iff_hasMemorySet_and_linear {τ : (G → B) → (G → A)} {M : Finset G} :
    HasLinearMemorySet K τ M ↔
      HasMemorySet τ M ∧ (∀ x y, τ (x + y) = τ x + τ y) ∧ (∀ (c : K) x, τ (c • x) = c • τ x) := by
  refine ⟨fun ⟨μ, hμ⟩ ↦ ⟨⟨μ, hμ⟩, fun x y ↦ funext fun g ↦ ?_, fun c x ↦ funext fun g ↦ ?_⟩,
    fun ⟨⟨μ, hμ⟩, hadd, hsmul⟩ ↦ ?_⟩
  · rw [Pi.add_apply, hμ, hμ, hμ]; exact μ.map_add (fun m ↦ x (g * m.1)) (fun m ↦ y (g * m.1))
  · rw [Pi.smul_apply, hμ, hμ]; exact μ.map_smul c (fun m ↦ x (g * m.1))
  · classical
    let extP : (↥(M : Set G) → B) → (G → B) := fun p g ↦ if hg : g ∈ M then p ⟨g, hg⟩ else 0
    have hext : ∀ p, (fun m : ↥(M : Set G) ↦ extP p (1 * m.1)) = p := fun p ↦ by
      ext ⟨m, hm⟩; have hm' : m ∈ M := hm; simp [extP, hm']
    refine ⟨⟨⟨μ, fun p q ↦ ?_⟩, fun c p ↦ ?_⟩, hμ⟩
    · rw [← hext (p + q), ← hμ, show extP (p + q) = extP p + extP q from funext fun g ↦ by
        by_cases hg : g ∈ M <;> simp [extP, hg], hadd]
      change τ (extP p) 1 + τ (extP q) 1 = _; rw [hμ, hext, hμ, hext]
    · change μ (c • p) = c • μ p
      rw [← hext (c • p), ← hμ, show extP (c • p) = c • extP p from funext fun g ↦ by
        by_cases hg : g ∈ M <;> simp [extP, hg], hsmul]
      change c • τ (extP p) 1 = _; rw [hμ, hext]
/-- A map `τ : (G → B) → (G → A)` is a linear CA iff it is a cellular automaton and `K`-linear. -/
theorem isLinearCA_iff_isCellularAutomaton_and_linear {τ : (G → B) → (G → A)} :
    IsLinearCA K τ ↔ IsCellularAutomaton τ ∧
      (∀ x y, τ (x + y) = τ x + τ y) ∧ (∀ (c : K) x, τ (c • x) = c • τ x) :=
  ⟨fun ⟨M, hM⟩ ↦ let h := (hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hM
    ⟨⟨M, h.1⟩, h.2⟩,
    fun ⟨⟨M, hM⟩, hlin⟩ ↦ ⟨M, (hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mpr
      ⟨hM, hlin⟩⟩⟩
theorem HasLinearMemorySet.add {τ₁ τ₂ : (G → B) → (G → A)} {M₁ M₂ : Finset G}
    (h₁ : HasLinearMemorySet K τ₁ M₁) (h₂ : HasLinearMemorySet K τ₂ M₂) :
    HasLinearMemorySet K (τ₁ + τ₂) (by classical exact M₁ ∪ M₂) := by
  classical
  rcases h₁.mono Finset.subset_union_left with ⟨μ₁, hμ₁⟩
  rcases h₂.mono Finset.subset_union_right with ⟨μ₂, hμ₂⟩
  exact ⟨μ₁ + μ₂, fun x g ↦ by simp [hμ₁, hμ₂]⟩
theorem HasLinearMemorySet.smul {τ : (G → B) → (G → A)} {M : Finset G} (c : K)
    (h : HasLinearMemorySet K τ M) : HasLinearMemorySet K (c • τ) M :=
  let ⟨μ, hμ⟩ := h; ⟨c • μ, fun x g ↦ by simp [hμ]⟩
theorem HasLinearMemorySet.comp {τ₁ : (G → B) → (G → A)} {τ₂ : (G → C) → (G → B)}
    {M₁ M₂ : Finset G} (h₁ : HasLinearMemorySet K τ₁ M₁) (h₂ : HasLinearMemorySet K τ₂ M₂) :
    HasLinearMemorySet K (τ₁ ∘ τ₂) (by classical exact M₁ * M₂) := by
  classical
  have h1 := (hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp h₁
  have h2 := (hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp h₂
  exact (hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mpr
    ⟨h1.1.comp h2.1, fun x y ↦ by simp only [Function.comp_apply, h2.2.1, h1.2.1],
      fun c x ↦ by simp only [Function.comp_apply, h2.2.2, h1.2.2]⟩
theorem isLinearCA_id : IsLinearCA K (id : (G → A) → (G → A)) :=
  ⟨{1}, (hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mpr
    ⟨⟨fun p ↦ p ⟨1, by simp⟩, fun _ _ ↦ by simp⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
theorem IsLinearCA.comp {τ₁ : (G → B) → (G → A)} {τ₂ : (G → C) → (G → B)}
    (h₁ : IsLinearCA K τ₁) (h₂ : IsLinearCA K τ₂) : IsLinearCA K (τ₁ ∘ τ₂) := by
  classical
  rcases h₁ with ⟨M₁, hM₁⟩; rcases h₂ with ⟨M₂, hM₂⟩; exact ⟨M₁ * M₂, hM₁.comp hM₂⟩
theorem IsLinearCA.shift_equivariant {τ : (G → B) → (G → A)} (h : IsLinearCA K τ)
    (g : G) (x : G → B) : τ (shiftAct g x) = shiftAct g (τ x) :=
  h.isCellularAutomaton.shift_equivariant g x
theorem IsLinearCA.uniformContinuous [UniformSpace B] [DiscreteUniformity B] [UniformSpace A]
    {τ : (G → B) → (G → A)} (h : IsLinearCA K τ) : UniformContinuous τ :=
  h.isCellularAutomaton.uniformContinuous
theorem IsLinearCA.continuous [UniformSpace B] [DiscreteUniformity B] [UniformSpace A]
    {τ : (G → B) → (G → A)} (h : IsLinearCA K τ) : Continuous τ :=
  h.isCellularAutomaton.continuous
end LinearCA

/-- The `K`-subalgebra `LCA(G, A)` of `Module.End K (G → A)` of all linear cellular automata. -/
def LinearCA (K G A : Type*) [Field K] [Group G] [AddCommGroup A] [Module K A] :
    Subalgebra K (Module.End K (G → A)) where
  carrier := {τ | IsLinearCA K ⇑τ}
  mul_mem' {a b} h₁ h₂ := by change IsLinearCA K (⇑a ∘ ⇑b); exact IsLinearCA.comp h₁ h₂
  one_mem' := isLinearCA_id
  add_mem' := fun ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ ↦ by classical exact ⟨M₁ ∪ M₂, HasLinearMemorySet.add h₁ h₂⟩
  zero_mem' := ⟨∅, 0, fun _ _ ↦ rfl⟩
  algebraMap_mem' c := let ⟨M, hM⟩ := isLinearCA_id (K := K) (G := G) (A := A)
    ⟨M, HasLinearMemorySet.smul c hM⟩
@[simp, grind =] theorem mem_linearCA {K G A : Type*} [Field K] [Group G] [AddCommGroup A]
    [Module K A] {τ : Module.End K (G → A)} : τ ∈ LinearCA K G A ↔ IsLinearCA K ⇑τ := Iff.rfl

/-! ### Linear cellular automata between linear subshifts -/

section RestrictedCA
variable {K G B A C : Type*} [Field K] [Group G]
  [AddCommGroup B] [Module K B] [UniformSpace B]
  [AddCommGroup A] [Module K A] [UniformSpace A] [AddCommGroup C] [Module K C] [UniformSpace C]
/-- `τ : L₁ → L₂` is a linear CA if it is the restriction of a linear CA `(G → B) → (G → A)`. -/
def IsLinearCAOn (L₁ : LinearSubshift K G B) (L₂ : LinearSubshift K G A) (τ : L₁ → L₂) : Prop :=
  ∃ τ' : (G → B) → (G → A), IsLinearCA K τ' ∧ ∀ x : L₁, (τ x : G → A) = τ' x.1
theorem isLinearCAOn_def (L₁ : LinearSubshift K G B) (L₂ : LinearSubshift K G A) (τ : L₁ → L₂) :
    IsLinearCAOn L₁ L₂ τ ↔
      ∃ τ' : (G → B) → (G → A), IsLinearCA K τ' ∧ ∀ x : L₁, (τ x : G → A) = τ' x.1 := Iff.rfl
section Single
variable {L₁ : LinearSubshift K G B} {L₂ : LinearSubshift K G A} {τ : L₁ → L₂}
/-- Bundle a restricted linear cellular automaton `τ : L₁ → L₂` as a `K`-linear map. -/
def IsLinearCAOn.toLinearMap (hτ : IsLinearCAOn L₁ L₂ τ) : L₁ →ₗ[K] L₂ where
  toFun := τ
  map_add' x y := by
    rcases hτ with ⟨τ', hτ', heq⟩
    have hlin := (isLinearCA_iff_isCellularAutomaton_and_linear (K := K)).mp hτ'
    apply Subtype.ext; change (τ (x + y) : G → A) = (τ x : G → A) + (τ y : G → A)
    rw [heq, heq, heq]; exact hlin.2.1 x.1 y.1
  map_smul' c x := by
    rcases hτ with ⟨τ', hτ', heq⟩
    have hlin := (isLinearCA_iff_isCellularAutomaton_and_linear (K := K)).mp hτ'
    apply Subtype.ext; change (τ (c • x) : G → A) = c • (τ x : G → A)
    rw [heq, heq]; exact hlin.2.2 c x.1
@[simp, grind =] theorem IsLinearCAOn.toLinearMap_apply (hτ : IsLinearCAOn L₁ L₂ τ) (x : L₁) :
    hτ.toLinearMap x = τ x := rfl
theorem IsLinearCAOn.shift_equivariant (hτ : IsLinearCAOn L₁ L₂ τ) (g : G) (x : L₁) :
    τ (g • x) = g • τ x := by
  rcases hτ with ⟨τ', hτ', heq⟩
  exact Subtype.ext (by
    rw [heq, LinearSubshift.coe_smul_group, LinearSubshift.coe_smul_group, heq,
      hτ'.shift_equivariant])
theorem IsLinearCAOn.uniformContinuous [DiscreteUniformity B] (hτ : IsLinearCAOn L₁ L₂ τ) :
    UniformContinuous τ := by
  rcases hτ with ⟨τ', hτ', heq⟩
  rw [show τ = fun x : L₁ ↦ ⟨τ' x.1, heq x ▸ (τ x).2⟩ from funext fun x ↦ Subtype.ext (heq x)]
  exact (hτ'.uniformContinuous.comp uniformContinuous_subtype_val).subtype_mk _
theorem IsLinearCAOn.continuous [DiscreteUniformity B] (hτ : IsLinearCAOn L₁ L₂ τ) :
    Continuous τ := hτ.uniformContinuous.continuous
end Single
theorem IsLinearCAOn.id (L : LinearSubshift K G A) : IsLinearCAOn L L _root_.id :=
  ⟨_root_.id, isLinearCA_id, fun _ ↦ rfl⟩
theorem IsLinearCAOn.comp {L₁ : LinearSubshift K G C} {L₂ : LinearSubshift K G B}
    {L₃ : LinearSubshift K G A} {τ₁ : L₂ → L₃} {τ₂ : L₁ → L₂}
    (h₁ : IsLinearCAOn L₂ L₃ τ₁) (h₂ : IsLinearCAOn L₁ L₂ τ₂) : IsLinearCAOn L₁ L₃ (τ₁ ∘ τ₂) := by
  rcases h₁ with ⟨τ₁', hτ₁', heq₁⟩; rcases h₂ with ⟨τ₂', hτ₂', heq₂⟩
  exact ⟨τ₁' ∘ τ₂', hτ₁'.comp hτ₂', fun x ↦ by simp [heq₁, heq₂]⟩
theorem IsLinearCAOn.iterate {L : LinearSubshift K G A} {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    ∀ n : ℕ, IsLinearCAOn L L (τ^[n])
  | 0 => IsLinearCAOn.id L
  | n + 1 => by rw [Function.iterate_succ']; exact hτ.comp (hτ.iterate n)
end RestrictedCA

/-! ### Linear-sofic subshifts, pre-injectivity, and strong irreducibility -/

section SoficPreInjIrred
universe uA
variable {K G : Type*} {A : Type uA} [Field K] [Group G]
  [AddCommGroup A] [Module K A] [UniformSpace A]
/-- `L ⊆ A^G` is linear-sofic if it is the image of a linear SFT `L' ⊆ B^G` under a linear CA. -/
def IsLinearSofic (L : LinearSubshift K G A) : Prop :=
  ∃ (B : Type uA) (_ : AddCommGroup B) (_ : Module K B) (_ : UniformSpace B)
    (_ : DiscreteUniformity B) (L' : LinearSubshift K G B) (τ : (G → B) → (G → A)),
    IsSFT (L' : Set (G → B)) ∧ IsLinearCA K τ ∧ τ '' (L' : Set (G → B)) = (L : Set (G → A))
theorem isLinearSofic_def (L : LinearSubshift K G A) :
    IsLinearSofic L ↔ ∃ (B : Type uA) (_ : AddCommGroup B) (_ : Module K B) (_ : UniformSpace B)
      (_ : DiscreteUniformity B) (L' : LinearSubshift K G B) (τ : (G → B) → (G → A)),
      IsSFT (L' : Set (G → B)) ∧ IsLinearCA K τ ∧ τ '' (L' : Set (G → B)) = (L : Set (G → A)) :=
  Iff.rfl
/-- `M` is a memory set for linear-sofic `L = τ(L')` if it contains memory sets for `L'` and `τ`. -/
def HasLinearSoficMemorySet (L : LinearSubshift K G A) (M : Finset G) : Prop :=
  ∃ (B : Type uA) (_ : AddCommGroup B) (_ : Module K B) (_ : UniformSpace B)
    (_ : DiscreteUniformity B) (L' : LinearSubshift K G B) (τ : (G → B) → (G → A))
    (D Mτ : Finset G) (P : Set (↥(D : Set G) → B)),
    (L' : Set (G → B)) = sftSet (D : Set G) P ∧ HasLinearMemorySet K τ Mτ ∧
    D ⊆ M ∧ Mτ ⊆ M ∧ τ '' (L' : Set (G → B)) = (L : Set (G → A))
theorem hasLinearSoficMemorySet_def (L : LinearSubshift K G A) (M : Finset G) :
    HasLinearSoficMemorySet L M ↔ ∃ (B : Type uA) (_ : AddCommGroup B) (_ : Module K B)
      (_ : UniformSpace B) (_ : DiscreteUniformity B) (L' : LinearSubshift K G B)
      (τ : (G → B) → (G → A)) (D Mτ : Finset G) (P : Set (↥(D : Set G) → B)),
      (L' : Set (G → B)) = sftSet (D : Set G) P ∧ HasLinearMemorySet K τ Mτ ∧
      D ⊆ M ∧ Mτ ⊆ M ∧ τ '' (L' : Set (G → B)) = (L : Set (G → A)) := Iff.rfl
theorem isLinearSofic_iff_exists_hasLinearSoficMemorySet {L : LinearSubshift K G A} :
    IsLinearSofic L ↔ ∃ M : Finset G, HasLinearSoficMemorySet L M :=
  ⟨fun ⟨B, _, _, _, _, L', τ, ⟨D, P, hSFT⟩, ⟨Mτ, hMτ⟩, himg⟩ ↦ by
      classical
      exact ⟨D ∪ Mτ, B, inferInstance, inferInstance, inferInstance, inferInstance, L', τ, D, Mτ,
        P, hSFT, hMτ, Finset.subset_union_left, Finset.subset_union_right, himg⟩,
    fun ⟨_, B, _, _, _, _, L', τ, D, Mτ, P, hSFT, hMτ, _, _, himg⟩ ↦
      ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, L', τ,
        ⟨D, P, hSFT⟩, ⟨Mτ, hMτ⟩, himg⟩⟩
/-- Every linear SFT is linear-sofic. -/
theorem IsSFT.isLinearSofic [DiscreteUniformity A] {L : LinearSubshift K G A}
    (h : IsSFT (L : Set (G → A))) : IsLinearSofic L :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, L, id, h, isLinearCA_id,
    Set.image_id _⟩
/-- `τ : L₁ → L₂` is pre-injective if finitely differing configurations have distinct images. -/
def IsPreInjectiveOn {B : Type*} [AddCommGroup B] [Module K B] [UniformSpace B]
    (L₁ : LinearSubshift K G B) (L₂ : LinearSubshift K G A) (τ : L₁ → L₂) : Prop :=
  ∀ x y : L₁, {g : G | x.1 g ≠ y.1 g}.Finite → τ x = τ y → x = y
theorem isPreInjectiveOn_def {B : Type*} [AddCommGroup B] [Module K B] [UniformSpace B]
    (L₁ : LinearSubshift K G B) (L₂ : LinearSubshift K G A) (τ : L₁ → L₂) :
    IsPreInjectiveOn L₁ L₂ τ ↔
      ∀ x y : L₁, {g : G | x.1 g ≠ y.1 g}.Finite → τ x = τ y → x = y := Iff.rfl
/-- A linear CA `τ : L₁ → L₂` is pre-injective iff it is injective on finitely supported configs. -/
theorem isPreInjectiveOn_iff_injective_finite_support {B : Type*}
    [AddCommGroup B] [Module K B] [UniformSpace B]
    {L₁ : LinearSubshift K G B} {L₂ : LinearSubshift K G A} {τ : L₁ → L₂}
    (hτ : IsLinearCAOn L₁ L₂ τ) :
    IsPreInjectiveOn L₁ L₂ τ ↔ ∀ x : L₁, (Function.support x.1).Finite → τ x = 0 → x = 0 := by
  refine ⟨fun hpre x hfin hx0 ↦ hpre x 0 hfin (hx0.trans hτ.toLinearMap.map_zero.symm),
    fun hinj x y hfin hxy ↦ ?_⟩
  have hsupp : (Function.support (x - y).1).Finite := by
    convert hfin using 1; ext g; simp [sub_eq_zero]
  exact sub_eq_zero.mp (hinj (x - y) hsupp (by
    simpa only [IsLinearCAOn.toLinearMap_apply, hxy, sub_self] using hτ.toLinearMap.map_sub x y))
end SoficPreInjIrred

section StronglyIrreducible
variable {G B A : Type*} [Group G]
/-- `X ⊆ A^G` is strongly irreducible if patterns on `Δ`-separated finite sets glue inside `X`. -/
def IsStronglyIrreducible (X : Set (G → A)) : Prop :=
  ∃ Δ : Finset G, ∀ (x y : G → A), x ∈ X → y ∈ X → ∀ (E F : Finset G),
    Disjoint (E : Set G) ((F : Set G) * (Δ : Set G)) →
    ∃ z ∈ X, (∀ e ∈ E, z e = x e) ∧ (∀ f ∈ F, z f = y f)
theorem isStronglyIrreducible_def (X : Set (G → A)) :
    IsStronglyIrreducible X ↔
      ∃ Δ : Finset G, ∀ (x y : G → A), x ∈ X → y ∈ X → ∀ (E F : Finset G),
        Disjoint (E : Set G) ((F : Set G) * (Δ : Set G)) →
        ∃ z ∈ X, (∀ e ∈ E, z e = x e) ∧ (∀ f ∈ F, z f = y f) := Iff.rfl
/-- The image of a strongly irreducible configuration set under a CA is strongly irreducible. -/
theorem IsStronglyIrreducible.image_of_isCellularAutomaton {X : Set (G → B)}
    {τ : (G → B) → (G → A)} (hX : IsStronglyIrreducible X) (hτ : IsCellularAutomaton τ) :
    IsStronglyIrreducible (τ '' X) := by
  classical
  rcases hX with ⟨Δ, hΔ⟩; rcases hτ with ⟨M, μ, hμ⟩
  refine ⟨M * Δ * M.image (·⁻¹), ?_⟩
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ E F hdisj
  have hdisj' : Disjoint ((E * M : Finset G) : Set G)
      (((F * M : Finset G) : Set G) * (Δ : Set G)) := by
    rw [Set.disjoint_left]; intro g hgEM hgFMΔ
    rw [Finset.coe_mul, Set.mem_mul] at hgEM; rcases hgEM with ⟨e, he, m₁, hm₁, rfl⟩
    rw [Set.mem_mul] at hgFMΔ; rcases hgFMΔ with ⟨fm, hfm, δ, hδ, hEq⟩
    rw [Finset.coe_mul, Set.mem_mul] at hfm; rcases hfm with ⟨f, hf, m₂, hm₂, rfl⟩
    have heEq : e = f * (m₂ * δ * m₁⁻¹) := by
      simpa [mul_assoc] using (congr_arg (· * m₁⁻¹) hEq).symm
    exact Set.disjoint_left.mp hdisj he ⟨f, hf, m₂ * δ * m₁⁻¹,
      Finset.mem_coe.mpr (Finset.mul_mem_mul (Finset.mul_mem_mul hm₂ hδ)
        (Finset.mem_image_of_mem _ hm₁)), heEq.symm⟩
  obtain ⟨z, hzX, hzE, hzF⟩ := hΔ x y hx hy (E * M) (F * M) hdisj'
  refine ⟨τ z, ⟨z, hzX, rfl⟩, fun e he ↦ ?_, fun f hf ↦ ?_⟩
  · rw [hμ z e, hμ x e]; congr 1; ext ⟨m, hm⟩; exact hzE (e * m) (Finset.mul_mem_mul he hm)
  · rw [hμ z f, hμ y f]; congr 1; ext ⟨m, hm⟩; exact hzF (f * m) (Finset.mul_mem_mul hf hm)
end StronglyIrreducible
end

/-! ### Section 2.5: Matrix representation of `LinearCA K G A` and nilpotency -/
public section

/-- Nilpotency of a linear cellular automaton is equivalent to `∃ n ≥ 1, τ ^ n = 0`. -/
theorem isNilpotent_iff_exists_pos_pow_eq_zero {K G A : Type*} [Field K] [Group G]
    [AddCommGroup A] [Module K A] (τ : LinearCA K G A) :
    IsNilpotent τ ↔ ∃ n ≥ 1, τ ^ n = 0 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rcases n with _ | n
  · rw [pow_zero] at hn; exact ⟨1, le_rfl, by simpa [hn] using (mul_one τ).symm⟩
  · exact ⟨n + 1, Nat.succ_pos _, hn⟩

section MatrixRepresentation
variable {K G A ι : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [Fintype ι]
variable (ℬ : Module.Basis ι K A)

/-- Action of `M : Matrix ι ι (MonoidAlgebra K G)` on `G → A` relative to a finite basis `ℬ`. -/
noncomputable def matrixAction (M : Matrix ι ι (MonoidAlgebra K G)) (x : G → A) (g : G) : A :=
  ∑ i : ι, (∑ j : ι, (M i j).coeff.sum fun h a ↦ a * ℬ.repr (x (g * h)) j) • ℬ i
theorem matrixAction_def (M : Matrix ι ι (MonoidAlgebra K G)) (x : G → A) (g : G) :
    matrixAction ℬ M x g =
      ∑ i : ι, (∑ j : ι, (M i j).coeff.sum fun h a ↦ a * ℬ.repr (x (g * h)) j) • ℬ i := by rfl
@[simp, grind =] theorem repr_matrixAction (M : Matrix ι ι (MonoidAlgebra K G))
    (x : G → A) (g : G) (i : ι) :
    ℬ.repr (matrixAction ℬ M x g) i =
      ∑ j : ι, (M i j).coeff.sum fun h a ↦ a * ℬ.repr (x (g * h)) j := by
  classical
  simp [matrixAction, map_sum, map_smul, Finsupp.single_apply]
private lemma matrixAction_add (M : Matrix ι ι (MonoidAlgebra K G)) (x y : G → A) :
    matrixAction ℬ M (x + y) = matrixAction ℬ M x + matrixAction ℬ M y := by
  ext g; apply ℬ.repr.injective; ext i
  simp [repr_matrixAction, mul_add, Finsupp.sum_add, Finset.sum_add_distrib]
private lemma matrixAction_smul (M : Matrix ι ι (MonoidAlgebra K G)) (c : K) (x : G → A) :
    matrixAction ℬ M (c • x) = c • matrixAction ℬ M x := by
  ext g; apply ℬ.repr.injective; ext i
  simp only [Pi.smul_apply, map_smul, Finsupp.coe_smul, smul_eq_mul, repr_matrixAction,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma isLinearCA_matrixAction (M : Matrix ι ι (MonoidAlgebra K G)) :
    IsLinearCA K (matrixAction ℬ M) := by
  classical
  let S : Finset G :=
    Finset.univ.biUnion fun i : ι ↦ Finset.univ.biUnion fun j : ι ↦ (M i j).coeff.support
  have hsub : ∀ i j, (M i j).coeff.support ⊆ S := fun i j ↦ Finset.Subset.trans
    (Finset.subset_biUnion_of_mem (fun j ↦ (M i j).coeff.support) (Finset.mem_univ j))
    (Finset.subset_biUnion_of_mem
      (fun i ↦ Finset.univ.biUnion fun j ↦ (M i j).coeff.support) (Finset.mem_univ i))
  refine (isLinearCA_iff_isCellularAutomaton_and_linear (K := K)).mpr
    ⟨⟨S, fun p ↦ ∑ i : ι, (∑ j : ι, ∑ h ∈ S.attach, (M i j).coeff h.1 * ℬ.repr (p ⟨h.1, h.2⟩) j) •
      ℬ i, fun x g ↦ ?_⟩, matrixAction_add ℬ M, matrixAction_smul ℬ M⟩
  apply ℬ.repr.injective; ext i
  rw [repr_matrixAction, show ℬ.repr (∑ k : ι,
      (∑ j : ι, ∑ h ∈ S.attach, (M k j).coeff h.1 * ℬ.repr (x (g * h.1)) j) • ℬ k) i =
      ∑ j : ι, ∑ h ∈ S.attach, (M i j).coeff h.1 * ℬ.repr (x (g * h.1)) j by
    simp [map_sum, map_smul, Finsupp.single_apply]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.sum, Finset.sum_attach S fun h ↦ (M i j).coeff h * ℬ.repr (x (g * h)) j]
  exact Finset.sum_subset (hsub i j) fun h _ hn ↦ by rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
/-- Map a matrix over `MonoidAlgebra K G` to the corresponding linear CA in `LinearCA K G A`. -/
noncomputable def matrixToLinearCA (M : Matrix ι ι (MonoidAlgebra K G)) : LinearCA K G A :=
  ⟨{ toFun := matrixAction ℬ M, map_add' := matrixAction_add ℬ M
     map_smul' := matrixAction_smul ℬ M }, isLinearCA_matrixAction ℬ M⟩
@[simp, grind =] theorem matrixToLinearCA_apply (M : Matrix ι ι (MonoidAlgebra K G))
    (x : G → A) (g : G) : (matrixToLinearCA ℬ M).1 x g = matrixAction ℬ M x g := by rfl
private noncomputable def basisImpulse [DecidableEq G] (h : G) (j : ι) : G → A :=
  fun g ↦ if g = h then ℬ j else 0
omit [Fintype ι] in
private lemma apply_basisImpulse_eq_zero [DecidableEq G] {τ : LinearCA K G A} {S : Finset G}
    {μ : (↥(S : Set G) → A) →ₗ[K] A} (hμ : ∀ x g, τ.1 x g = μ fun m ↦ x (g * m.1))
    {h : G} (hnot : h ∉ S) (j : ι) : τ.1 (basisImpulse ℬ h j) 1 = 0 := by
  have hzero : (fun m : ↥(S : Set G) ↦ basisImpulse ℬ h j (1 * m.1)) = 0 := by
    ext ⟨m, hm⟩; have hne : m ≠ h := fun hEq ↦ hnot (hEq ▸ hm); simp [basisImpulse, hne]
  rw [hμ, hzero, map_zero]
/-- Extract the canonical matrix in `Matrix ι ι (MonoidAlgebra K G)` of `τ : LinearCA K G A`. -/
noncomputable def linearCAToMatrix (τ : LinearCA K G A) : Matrix ι ι (MonoidAlgebra K G) := by
  classical
  exact Matrix.of fun i j ↦ MonoidAlgebra.ofCoeff <|
    Finsupp.ofSupportFinite (fun h : G ↦ ℬ.repr (τ.1 (basisImpulse ℬ h j) 1) i) <| by
      rcases τ.2 with ⟨S, μ, hμ⟩
      exact S.finite_toSet.subset fun h hh ↦ by
        by_contra hnot; exact hh (by simp [apply_basisImpulse_eq_zero ℬ hμ hnot j])
/-- Canonical `K`-algebra isomorphism `LinearCA K G A ≃ₐ[K] Matrix ι ι (MonoidAlgebra K G)`. -/
noncomputable def linearCAAlgEquivMatrix [DecidableEq ι] :
    LinearCA K G A ≃ₐ[K] Matrix ι ι (MonoidAlgebra K G) :=
  AlgEquiv.symm
    { toFun := matrixToLinearCA ℬ, invFun := linearCAToMatrix ℬ
      left_inv := fun M ↦ by
        classical
        ext i j h
        simp only [linearCAToMatrix, Matrix.of_apply, MonoidAlgebra.coeff_ofCoeff,
          Finsupp.ofSupportFinite_coe, matrixToLinearCA_apply, repr_matrixAction, basisImpulse,
          one_mul]
        have hterm : ∀ j' : ι,
            ((M i j').coeff.sum fun h' a ↦ a * ℬ.repr (if h' = h then ℬ j else 0) j') =
              if j' = j then (M i j).coeff h else 0 := fun j' ↦ by
          by_cases hjj : j' = j
          · subst hjj; simp only [↓reduceIte, Finsupp.sum]
            by_cases hm : h ∈ (M i j').coeff.support
            · rw [Finset.sum_eq_single h]
              · simp
              · intro _ _ hne; simp [hne]
              · intro hn; exact (hn hm).elim
            · rw [Finsupp.notMem_support_iff.mp hm]
              exact Finset.sum_eq_zero fun h' hh' ↦ by
                have hne : h' ≠ h := fun hEq ↦ hm (hEq ▸ hh'); simp [hne]
          · simp only [hjj, ↓reduceIte, Finsupp.sum]
            exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp [Ne.symm hjj]
        simp [hterm]
      right_inv := fun τ ↦ by
        classical
        rcases τ.2 with ⟨S, μ, hμ⟩
        apply Subtype.ext; ext x g; apply ℬ.repr.injective; ext i
        simp only [matrixToLinearCA_apply, repr_matrixAction]
        have hsupp : ∀ j : ι, (linearCAToMatrix ℬ τ i j).coeff.support ⊆ S := fun j h hh ↦ by
          rw [Finsupp.mem_support_iff] at hh; by_contra hnot
          exact hh (by simp [linearCAToMatrix, apply_basisImpulse_eq_zero ℬ hμ hnot j])
        let y : G → A := ∑ h ∈ S, ∑ j : ι, (ℬ.repr (x (g * h)) j) • basisImpulse ℬ h j
        have hy_eq : (fun m : ↥(S : Set G) ↦ y (1 * m.1)) = fun m ↦ x (g * m.1) := by
          ext ⟨m, hm⟩; simp only [one_mul, y, Finset.sum_apply, Pi.smul_apply, basisImpulse]
          rw [Finset.sum_eq_single m]
          · simp
          · intro _ _ hne; simp [Ne.symm hne]
          · intro hn; exact (hn hm).elim
        rw [show τ.1 x g = τ.1 y 1 from by rw [hμ x g, hμ y 1, hy_eq]]
        have hy_repr : ℬ.repr (τ.1 y 1) i =
            ∑ h ∈ S, ∑ j : ι, ℬ.repr (x (g * h)) j * ℬ.repr (τ.1 (basisImpulse ℬ h j) 1) i := by
          have h1 := congr_arg (ℬ.coord i) (show τ.1 y 1 =
            ∑ h ∈ S, ∑ j : ι, (ℬ.repr (x (g * h)) j) • τ.1 (basisImpulse ℬ h j) 1 by
              simp [y, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply])
          simpa [Module.Basis.coord_apply, map_sum, map_smul, smul_eq_mul] using h1
        rw [hy_repr, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finsupp.sum, Finset.sum_subset (hsupp j) fun h _ hn ↦ by
          rw [Finsupp.notMem_support_iff.mp hn, zero_mul]]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        simp only [linearCAToMatrix, Matrix.of_apply, MonoidAlgebra.coeff_ofCoeff,
          Finsupp.ofSupportFinite_coe, mul_comm]
      map_mul' := fun M₁ M₂ ↦ by
        apply Subtype.ext; ext x g; apply ℬ.repr.injective; ext i
        simp only [Subalgebra.coe_mul, mul_apply_eq_comp, matrixToLinearCA_apply, repr_matrixAction]
        have hfs : ∀ (s : Finset ι) (f : ι → G →₀ K) (φ : G → K → K),
            (∀ g, φ g 0 = 0) → (∀ g a b, φ g (a + b) = φ g a + φ g b) →
            (∑ a ∈ s, f a).sum φ = ∑ a ∈ s, (f a).sum φ := fun s f φ h0 ha ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s hns ih =>
            rw [Finset.sum_insert hns, Finset.sum_insert hns, Finsupp.sum_add_index' h0 ha, ih]
        calc ∑ k : ι, (∑ j : ι, M₁ i j * M₂ j k).coeff.sum (fun h a ↦ a * ℬ.repr (x (g * h)) k)
            = ∑ k : ι, ∑ j : ι, (M₁ i j * M₂ j k).coeff.sum (fun h a ↦ a * ℬ.repr (x (g * h)) k) :=
                Finset.sum_congr rfl fun k _ ↦ by
                  rw [MonoidAlgebra.coeff_sum]
                  exact hfs _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
          _ = ∑ j : ι, ∑ k : ι, (M₁ i j).coeff.sum (fun h₁ a₁ ↦ (M₂ j k).coeff.sum fun h₂ a₂ ↦
                a₁ * a₂ * ℬ.repr (x (g * (h₁ * h₂))) k) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                rw [MonoidAlgebra.mul_def, MonoidAlgebra.coeff_finsuppSum,
                  Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
                refine Finsupp.sum_congr fun h₁ _ ↦ ?_
                rw [MonoidAlgebra.coeff_finsuppSum,
                  Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
                exact Finsupp.sum_congr fun h₂ _ ↦ by
                  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]
          _ = ∑ j : ι, (M₁ i j).coeff.sum (fun h₁ a₁ ↦
                a₁ * ∑ k : ι, (M₂ j k).coeff.sum fun h₂ a₂ ↦ a₂ * ℬ.repr (x (g * h₁ * h₂)) k) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  simp only [Finsupp.sum, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
      map_add' := fun M₁ M₂ ↦ by
        apply Subtype.ext; ext x g; apply ℬ.repr.injective; ext i
        simp only [Subalgebra.coe_add, LinearMap.add_apply, Pi.add_apply, map_add, Finsupp.coe_add,
          matrixToLinearCA_apply, repr_matrixAction, Matrix.add_apply, MonoidAlgebra.coeff_add,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦
          Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      commutes' := fun c ↦ by
        apply Subtype.ext; ext x g; apply ℬ.repr.injective; ext i
        have halg : algebraMap K (Matrix ι ι (MonoidAlgebra K G)) c =
            Matrix.diagonal fun _ : ι ↦ MonoidAlgebra.single (1 : G) c := by
          ext a b; by_cases hab : a = b <;>
            simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, hab]
        simp only [matrixToLinearCA_apply, repr_matrixAction, halg]
        trans ∑ j : ι, if i = j then c * ℬ.repr (x g) j else 0
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp only [hij, Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single, ↓reduceIte]
            rw [Finsupp.sum_single_index (zero_mul _), mul_one]
          · simp [hij]
        · simp [Algebra.algebraMap_eq_smul_one] }
@[simp, grind =] theorem linearCAAlgEquivMatrix_apply [DecidableEq ι] (τ : LinearCA K G A) :
    linearCAAlgEquivMatrix ℬ τ = linearCAToMatrix ℬ τ := by rfl
@[simp, grind =] theorem linearCAAlgEquivMatrix_symm_apply [DecidableEq ι]
    (M : Matrix ι ι (MonoidAlgebra K G)) :
    (linearCAAlgEquivMatrix ℬ).symm M = matrixToLinearCA ℬ M := by rfl
/-- A linear CA `τ` is nilpotent iff its matrix `linearCAAlgEquivMatrix ℬ τ` is nilpotent. -/
theorem isNilpotent_iff_matrix_isNilpotent [DecidableEq ι] (τ : LinearCA K G A) :
    IsNilpotent τ ↔ IsNilpotent (linearCAAlgEquivMatrix ℬ τ) :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [← map_pow, hn, map_zero]⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, (linearCAAlgEquivMatrix ℬ).injective (by rw [map_pow, map_zero, hn])⟩⟩
end MatrixRepresentation
end
end Papers.arxiv_2011_14191
