module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Grigor'yan, Yong Lin, Shing-Tung
   Yau, "Torsion of digraphs and path complexes", arXiv:2012.07302 (v1),
   https://arxiv.org/abs/2012.07302. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import TauCeti.Algebra.Homology.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Hodge Decomposition of Finite Chain Complexes

This module formalizes Hodge theory for bounded `ℤ`-graded finite-dimensional real chain complexes
`C : ChainComplex (ModuleCat ℝ) ℤ` equipped with an inner product structure
`ι : ∀ i : ℤ, InnerProductSpace.Core ℝ (C.X i)`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_07302.HasBoundedSupport`,
  `Papers.arxiv_2012_07302.eulerChar_eq_homologyEulerChar`
* `Papers.arxiv_2012_07302.InnerStructure`, `Papers.arxiv_2012_07302.EquippedTerm`,
  `Papers.arxiv_2012_07302.boundaryMap`, `Papers.arxiv_2012_07302.boundaryAdjoint`,
  `Papers.arxiv_2012_07302.coboundaryMap`, `Papers.arxiv_2012_07302.hodgeLaplacian`
* `Papers.arxiv_2012_07302.mem_harmonicSubspace_iff`,
  `Papers.arxiv_2012_07302.cyclesSubspace_eq_sup`,
  `Papers.arxiv_2012_07302.hodge_decomposition_sup`,
  `Papers.arxiv_2012_07302.hodge_decomposition`
* `Papers.arxiv_2012_07302.harmonicHomologyEquiv`,
  `Papers.arxiv_2012_07302.finrank_harmonicSubspace`,
  `Papers.arxiv_2012_07302.norm_harmonic_le_of_homologyπ_eq`,
  `Papers.arxiv_2012_07302.norm_harmonic_eq_iff_of_homologyπ_eq`

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 3.1: Definition 3.1, Lemma 3.2, Lemma 3.3,
  Corollary 3.4,
  Remark 3.5.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_07302

open CategoryTheory Module
open scoped InnerProductSpace

universe u

section BoundedComplex

/-- A real chain complex has bounded support when only finitely many chain spaces have nonzero
finite rank over `ℝ`. -/
def HasBoundedSupport (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) : Prop :=
  (GradedObject.finrankSupport C.X).Finite

@[simp]
theorem hasBoundedSupport_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} :
    HasBoundedSupport C ↔ {i : ℤ | Module.finrank ℝ (C.X i) ≠ 0}.Finite := by
  rfl

/-- If `C.X i` has zero `ℝ`-finrank outside `[a, b]`, then `C` has bounded support. -/
theorem HasBoundedSupport.of_finrank_eq_zero_outside {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (a b : ℤ) (h : ∀ i : ℤ, i < a ∨ b < i → Module.finrank ℝ (C.X i) = 0) :
    HasBoundedSupport C :=
  (Finset.Icc a b).finite_toSet.subset <| (GradedObject.finrankSupport_subset_iff C.X _).mpr
    fun i hi ↦ h i (by simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hi; exact hi)

/-- Every bounded real chain complex vanishes in `ℝ`-finrank outside some nonempty closed integer
interval `[a, b]` with `a ≤ b`. -/
theorem HasBoundedSupport.exists_Icc_subset {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (hC : HasBoundedSupport C) :
    ∃ a b : ℤ, a ≤ b ∧ ∀ i : ℤ, i < a ∨ b < i → Module.finrank ℝ (C.X i) = 0 := by
  classical
  let S : Finset ℤ := hC.toFinset
  by_cases hne : S.Nonempty
  · refine ⟨S.min' hne, S.max' hne, S.min'_le _ (S.max'_mem hne), fun i hi ↦ ?_⟩
    by_contra h0
    have hiS : i ∈ S := hC.mem_toFinset.mpr h0
    exact hi.elim (fun h ↦ not_le_of_gt h (S.min'_le i hiS))
      (fun h ↦ not_le_of_gt h (S.le_max' i hiS))
  · exact ⟨0, 0, le_rfl, fun i _ ↦ by by_contra h0; exact hne ⟨i, hC.mem_toFinset.mpr h0⟩⟩

/-- The boundary operator `∂_i : C_i →ₗ[ℝ] C_{i-1}` in degree `i`. -/
def boundaryMap (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) : C.X i →ₗ[ℝ] C.X (i - 1) :=
  (C.d i (i - 1)).hom

theorem boundaryMap_def (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) :
    boundaryMap C i = (C.d i (i - 1)).hom := by
  rfl

@[simp]
theorem boundaryMap_apply (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) (u : C.X i) :
    boundaryMap C i u = (C.d i (i - 1)).hom u := by
  rfl

/-- Vanishing of `∂_i` on incoming boundaries `(C.d (i + 1) i).hom v`. -/
theorem boundaryMap_incoming_apply (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ)
    (v : C.X (i + 1)) :
    boundaryMap C i ((C.d (i + 1) i).hom v) = 0 := by
  rw [boundaryMap_apply]
  exact C.d_comp_d_apply (i + 1) i (i - 1) v

/-- Vanishing of two consecutive boundary operators `∂_{i-1} ∘ ∂_i = 0`. -/
theorem boundaryMap_boundaryMap_apply (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ)
    (u : C.X i) :
    boundaryMap C (i - 1) (boundaryMap C i u) = 0 := by
  rw [boundaryMap_apply, boundaryMap_apply]
  exact C.d_comp_d_apply i (i - 1) (i - 1 - 1) u

/-- The subspace `B_i = im(d_{i+1, i}) ⊆ C_i` of boundaries in degree `i`. -/
def boundariesSubspace (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) : Submodule ℝ (C.X i) :=
  LinearMap.range (C.d (i + 1) i).hom

theorem boundariesSubspace_def (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) :
    boundariesSubspace C i = LinearMap.range (C.d (i + 1) i).hom := by
  rfl

@[simp]
theorem mem_boundariesSubspace_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} {i : ℤ} {u : C.X i} :
    u ∈ boundariesSubspace C i ↔ ∃ v : C.X (i + 1), (C.d (i + 1) i).hom v = u := by
  rw [boundariesSubspace_def]
  exact LinearMap.mem_range

/-- Identification of `B_{i-1}` with `LinearMap.range (boundaryMap C i)`. -/
theorem boundariesSubspace_prev_eq_range_boundaryMap (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    (i : ℤ) :
    boundariesSubspace C (i - 1) = LinearMap.range (boundaryMap C i) := by
  rw [boundariesSubspace_def, boundaryMap_def]
  let imD : ℤ → Submodule ℝ (C.X (i - 1)) := fun p ↦ LinearMap.range (C.d p (i - 1)).hom
  change imD (i - 1 + 1) = imD i
  rw [sub_add_cancel]

/-- The subspace `Z_i = ker(∂_i) ⊆ C_i` of cycles in degree `i`. -/
def cyclesSubspace (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) : Submodule ℝ (C.X i) :=
  LinearMap.ker (boundaryMap C i)

theorem cyclesSubspace_def (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) :
    cyclesSubspace C i = LinearMap.ker (boundaryMap C i) := by
  rfl

@[simp]
theorem mem_cyclesSubspace_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} {i : ℤ} {u : C.X i} :
    u ∈ cyclesSubspace C i ↔ boundaryMap C i u = 0 := by
  rw [cyclesSubspace_def]
  exact LinearMap.mem_ker

/-- Every boundary in degree `i` is a cycle (`∂_i ∘ d_{i+1, i} = 0`). -/
theorem boundariesSubspace_le_cyclesSubspace (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ) :
    boundariesSubspace C i ≤ cyclesSubspace C i := by
  rw [boundariesSubspace_def, cyclesSubspace_def, boundaryMap_def]
  exact C.range_d_le_ker_d i (i + 1) (i - 1)

/-- Rank-nullity and homology dimension decomposition in degree `i`:
`dim C_i = dim B_i + dim H_i(C) + dim B_{i-1}`. -/
theorem finrank_X_eq_boundaries_add_homology_add_prev (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (i : ℤ) :
    Module.finrank ℝ (C.X i) =
      Module.finrank ℝ (boundariesSubspace C i) + Module.finrank ℝ (C.homology i) +
        Module.finrank ℝ (boundariesSubspace C (i - 1)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (C.d i (i - 1)).hom
  let π : LinearMap.ker (C.d i (i - 1)).hom →ₗ[ℝ] C.homology i :=
    C.moduleCatKerHomologyClass (ChainComplex.next ℤ i)
  have hrange : Module.finrank ℝ (LinearMap.range π) = Module.finrank ℝ (C.homology i) := by
    rw [LinearMap.range_eq_top.mpr (C.moduleCatKerHomologyClass_surjective _), finrank_top]
  have hker : Module.finrank ℝ (LinearMap.ker π) = Module.finrank ℝ (boundariesSubspace C i) := by
    rw [LinearMap.exact_iff.mp (C.exact_inclusion_moduleCatKerHomologyClass
      (ChainComplex.next ℤ i) (ChainComplex.prev ℤ i)),
      LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _), boundariesSubspace_def]
  have h2 := LinearMap.finrank_range_add_finrank_ker π
  have hprev : Module.finrank ℝ (LinearMap.range (C.d i (i - 1)).hom) =
      Module.finrank ℝ (boundariesSubspace C (i - 1)) := by
    rw [boundariesSubspace_prev_eq_range_boundaryMap, boundaryMap_def]
  omega

/-- For a bounded finite-dimensional real chain complex, the alternating sum of chain dimensions
equals the alternating sum of homology dimensions (`χ(C) = χ_H(C)`). -/
theorem eulerChar_eq_homologyEulerChar (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (hC : HasBoundedSupport C) :
    C.eulerChar = C.homologyEulerChar := by
  classical
  let f : ℤ → ℤ := fun i ↦ (i.negOnePow : ℤ) * (Module.finrank ℝ (boundariesSubspace C i) : ℤ)
  let g : ℤ → ℤ := fun i ↦ (i.negOnePow : ℤ) * (Module.finrank ℝ (C.homology i) : ℤ)
  have hf : Function.HasFiniteSupport f := hC.subset fun i hi ↦ by
    contrapose hi
    have hX0 : Module.finrank ℝ (C.X i) = 0 := by simpa [GradedObject.finrankSupport] using hi
    have hB0 : Module.finrank ℝ (boundariesSubspace C i) = 0 :=
      Nat.eq_zero_of_le_zero (hX0 ▸ Submodule.finrank_le _)
    simp [f, hB0]
  have hf_prev : Function.HasFiniteSupport (fun i : ℤ ↦ f (i - 1)) :=
    hf.preimage (Equiv.subRight (1 : ℤ)).injective.injOn
  have hg : Function.HasFiniteSupport g := hC.subset fun i hi ↦ by
    contrapose hi
    have hX0 : Module.finrank ℝ (C.X i) = 0 := by simpa [GradedObject.finrankSupport] using hi
    have hH0 : Module.finrank ℝ (C.homology i) = 0 :=
      Nat.eq_zero_of_le_zero (hX0 ▸ C.finrank_homology_le_finrank_X i)
    simp [g, hH0]
  have hgf : Function.HasFiniteSupport (fun i : ℤ ↦ g i + f i) :=
    (hg.union hf).subset (Function.support_add g f)
  change (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank ℝ (C.X i) : ℤ)) = ∑ᶠ i : ℤ, g i
  have hterm (i : ℤ) : (i.negOnePow : ℤ) * (Module.finrank ℝ (C.X i) : ℤ) =
      (g i + f i) - f (i - 1) := by
    have hdim := finrank_X_eq_boundaries_add_homology_add_prev C i
    have hsign : (i.negOnePow : ℤ) = -((i - 1).negOnePow : ℤ) := by
      have hs := Int.negOnePow_succ (i - 1)
      rw [sub_add_cancel] at hs
      rw [hs, Units.val_neg]
    dsimp only [f, g]
    rw [show (Module.finrank ℝ (C.X i) : ℤ) =
      (Module.finrank ℝ (boundariesSubspace C i) : ℤ) + (Module.finrank ℝ (C.homology i) : ℤ) +
        (Module.finrank ℝ (boundariesSubspace C (i - 1)) : ℤ) by omega]
    rw [mul_add, mul_add, hsign]
    ring
  simp_rw [hterm]
  rw [finsum_sub_distrib hgf hf_prev, finsum_add_distrib hg hf,
    show (∑ᶠ i : ℤ, f (i - 1)) = ∑ᶠ i : ℤ, f i from finsum_comp_equiv (Equiv.subRight 1)]
  omega

end BoundedComplex

section InnerProductAndLaplacian

/-- An inner product structure on a real chain complex `C`, assigning a real inner product core to
each degree `i : ℤ`. -/
abbrev InnerStructure (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) : Type u :=
  ∀ i : ℤ, InnerProductSpace.Core ℝ (C.X i)

/-- The degree-`i` chain space `C.X i` equipped with the Hilbert space structure induced by
`ι i`. -/
@[ext]
structure EquippedTerm {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} (ι : InnerStructure C) (i : ℤ) where
  /-- Equips a chain `toChain : C.X i` with the inner product `ι i`. -/
  ofChain ::
  /-- Underlying chain in `C.X i`. -/
  toChain : C.X i

section EquippedTermAPI

variable {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} (ι : InnerStructure C) (i : ℤ)

@[simp]
theorem toChain_ofChain {ι : InnerStructure C} {i : ℤ} (u : C.X i) :
    (EquippedTerm.ofChain u : EquippedTerm ι i).toChain = u :=
  rfl

@[simp]
theorem ofChain_toChain {ι : InnerStructure C} {i : ℤ} (x : EquippedTerm ι i) :
    EquippedTerm.ofChain x.toChain = x :=
  rfl

/-- Componentwise additive group structure on `EquippedTerm ι i`. -/
instance instAddCommGroupEquippedTerm : AddCommGroup (EquippedTerm ι i) where
  zero := ⟨0⟩
  add x y := ⟨x.toChain + y.toChain⟩
  neg x := ⟨-x.toChain⟩
  sub x y := ⟨x.toChain - y.toChain⟩
  nsmul n x := ⟨n • x.toChain⟩
  zsmul n x := ⟨n • x.toChain⟩
  add_assoc _ _ _ := EquippedTerm.ext (add_assoc _ _ _)
  zero_add _ := EquippedTerm.ext (zero_add _)
  add_zero _ := EquippedTerm.ext (add_zero _)
  neg_add_cancel _ := EquippedTerm.ext (neg_add_cancel _)
  add_comm _ _ := EquippedTerm.ext (add_comm _ _)
  sub_eq_add_neg _ _ := EquippedTerm.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := EquippedTerm.ext (zero_nsmul _)
  nsmul_succ _ _ := EquippedTerm.ext (succ_nsmul _ _)
  zsmul_zero' _ := EquippedTerm.ext (zero_zsmul _)
  zsmul_succ' _ _ := EquippedTerm.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := EquippedTerm.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Real vector space structure on `EquippedTerm ι i`. -/
instance instModuleEquippedTerm : Module ℝ (EquippedTerm ι i) where
  smul r x := ⟨r • x.toChain⟩
  one_smul _ := EquippedTerm.ext (one_smul _ _)
  mul_smul _ _ _ := EquippedTerm.ext (mul_smul _ _ _)
  smul_zero _ := EquippedTerm.ext (smul_zero _)
  smul_add _ _ _ := EquippedTerm.ext (smul_add _ _ _)
  add_smul _ _ _ := EquippedTerm.ext (add_smul _ _ _)
  zero_smul _ := EquippedTerm.ext (zero_smul _ _)

@[simp] theorem toChain_zero : (0 : EquippedTerm ι i).toChain = 0 := rfl
@[simp] theorem toChain_add (x y : EquippedTerm ι i) :
    (x + y).toChain = x.toChain + y.toChain := rfl
@[simp] theorem toChain_sub (x y : EquippedTerm ι i) :
    (x - y).toChain = x.toChain - y.toChain := rfl
@[simp] theorem toChain_neg (x : EquippedTerm ι i) : (-x).toChain = -x.toChain := rfl
@[simp] theorem toChain_smul (r : ℝ) (x : EquippedTerm ι i) :
    (r • x).toChain = r • x.toChain := rfl

/-- Canonical linear equivalence `C.X i ≃ₗ[ℝ] EquippedTerm ι i`. -/
@[expose]
def toEquippedLinearEquiv : C.X i ≃ₗ[ℝ] EquippedTerm ι i :=
  { toFun := EquippedTerm.ofChain, invFun := EquippedTerm.toChain,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem toEquippedLinearEquiv_apply (u : C.X i) :
    toEquippedLinearEquiv ι i u = EquippedTerm.ofChain u :=
  rfl

@[simp]
theorem toEquippedLinearEquiv_symm_apply (x : EquippedTerm ι i) :
    (toEquippedLinearEquiv ι i).symm x = x.toChain :=
  rfl

/-- Transported `InnerProductSpace.Core` instance on `EquippedTerm ι i`. -/
instance instInnerProductCoreEquippedTerm : InnerProductSpace.Core ℝ (EquippedTerm ι i) where
  inner x y := (ι i).inner x.toChain y.toChain
  conj_inner_symm x y := (ι i).conj_inner_symm x.toChain y.toChain
  re_inner_nonneg x := (ι i).re_inner_nonneg x.toChain
  add_left x y z := (ι i).add_left x.toChain y.toChain z.toChain
  smul_left x y r := (ι i).smul_left x.toChain y.toChain r
  definite x hx := EquippedTerm.ext ((ι i).definite x.toChain hx)

/-- Normed additive group structure on `EquippedTerm ι i` induced by `ι i`. -/
instance instNormedAddCommGroupEquippedTerm : NormedAddCommGroup (EquippedTerm ι i) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on `EquippedTerm ι i` induced by `ι i`. -/
instance instInnerProductSpaceEquippedTerm : InnerProductSpace ℝ (EquippedTerm ι i) :=
  InnerProductSpace.ofCore (instInnerProductCoreEquippedTerm ι i).toCore

/-- Finite-dimensionality of `EquippedTerm ι i` inherited from `C.X i`. -/
instance instFiniteDimensionalEquippedTerm [FiniteDimensional ℝ (C.X i)] :
    FiniteDimensional ℝ (EquippedTerm ι i) :=
  Module.Finite.equiv (toEquippedLinearEquiv ι i)

/-- Completeness of `EquippedTerm ι i` when `C.X i` is finite-dimensional. -/
instance instCompleteSpaceEquippedTerm [FiniteDimensional ℝ (C.X i)] :
    CompleteSpace (EquippedTerm ι i) :=
  FiniteDimensional.completeSpace ℝ (EquippedTerm ι i)

@[simp] theorem inner_ofChain (u v : C.X i) :
    ⟪(EquippedTerm.ofChain u : EquippedTerm ι i), EquippedTerm.ofChain v⟫_ℝ =
      (ι i).inner u v := rfl

@[simp] theorem ofChain_zero : (EquippedTerm.ofChain 0 : EquippedTerm ι i) = 0 := rfl
@[simp] theorem ofChain_add (u v : C.X i) :
    (EquippedTerm.ofChain (u + v) : EquippedTerm ι i) =
      EquippedTerm.ofChain u + EquippedTerm.ofChain v := rfl
@[simp] theorem ofChain_sub (u v : C.X i) :
    (EquippedTerm.ofChain (u - v) : EquippedTerm ι i) =
      EquippedTerm.ofChain u - EquippedTerm.ofChain v := rfl
@[simp] theorem ofChain_neg (u : C.X i) :
    (EquippedTerm.ofChain (-u) : EquippedTerm ι i) = -EquippedTerm.ofChain u := rfl
@[simp] theorem ofChain_smul (r : ℝ) (u : C.X i) :
    (EquippedTerm.ofChain (r • u) : EquippedTerm ι i) = r • EquippedTerm.ofChain u := rfl

theorem norm_ofChain_sq (u : C.X i) :
    ‖(EquippedTerm.ofChain u : EquippedTerm ι i)‖ ^ 2 = (ι i).inner u u := by
  rw [← real_inner_self_eq_norm_sq, inner_ofChain]

/-- Symmetry of `(ι i).inner`. -/
theorem inner_comm_core (u v : C.X i) : (ι i).inner u v = (ι i).inner v u := by
  rw [← inner_ofChain ι i, real_inner_comm, inner_ofChain]

/-- Nonnegativity of `(ι i).inner u u`. -/
theorem inner_self_nonneg_core (u : C.X i) : 0 ≤ (ι i).inner u u := by
  rw [← inner_ofChain ι i]; exact real_inner_self_nonneg

/-- Definiteness of `(ι i).inner u u = 0 ↔ u = 0`. -/
theorem inner_self_eq_zero_core (u : C.X i) : (ι i).inner u u = 0 ↔ u = 0 := by
  rw [← inner_ofChain ι i, inner_self_eq_zero]
  exact ⟨congrArg EquippedTerm.toChain, fun h ↦ EquippedTerm.ext h⟩

/-- Vanishing of `(ι i).inner 0 v`. -/
theorem inner_zero_left_core (v : C.X i) : (ι i).inner 0 v = 0 := by
  rw [← inner_ofChain ι i, ofChain_zero, inner_zero_left]

/-- Vanishing of `(ι i).inner u 0`. -/
theorem inner_zero_right_core (u : C.X i) : (ι i).inner u 0 = 0 := by
  rw [← inner_ofChain ι i, ofChain_zero, inner_zero_right]

/-- Left scalar linearity of `(ι i).inner`. -/
theorem inner_smul_left_core (r : ℝ) (u v : C.X i) :
    (ι i).inner (r • u) v = r * (ι i).inner u v := by
  rw [← inner_ofChain ι i, ofChain_smul, real_inner_smul_left, inner_ofChain]

/-- Right scalar linearity of `(ι i).inner`. -/
theorem inner_smul_right_core (r : ℝ) (u v : C.X i) :
    (ι i).inner u (r • v) = r * (ι i).inner u v := by
  rw [← inner_ofChain ι i, ofChain_smul, real_inner_smul_right, inner_ofChain]

end EquippedTermAPI

/-- Two submodules of `C.X i` are orthogonal with respect to `ι` when every pair of vectors from
them has zero `ι i`-inner product. -/
def AreOrthogonal {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} (ι : InnerStructure C) {i : ℤ}
    (U V : Submodule ℝ (C.X i)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, (ι i).inner u v = 0

theorem areOrthogonal_def {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} (ι : InnerStructure C) {i : ℤ}
    (U V : Submodule ℝ (C.X i)) :
    AreOrthogonal ι U V ↔ ∀ u ∈ U, ∀ v ∈ V, (ι i).inner u v = 0 := by
  rfl

/-- Symmetry of `AreOrthogonal`. -/
theorem AreOrthogonal.symm {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} {ι : InnerStructure C} {i : ℤ}
    {U V : Submodule ℝ (C.X i)} (h : AreOrthogonal ι U V) : AreOrthogonal ι V U :=
  fun v hv u hu ↦ by rw [inner_comm_core ι i, h u hu v hv]

/-- Orthogonal submodules intersect trivially (`U ⊓ V = ⊥`). -/
theorem AreOrthogonal.disjoint {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} {ι : InnerStructure C}
    {i : ℤ} {U V : Submodule ℝ (C.X i)} (h : AreOrthogonal ι U V) : Disjoint U V := by
  rw [areOrthogonal_def] at h
  exact Submodule.disjoint_def.mpr fun u huU huV ↦
    (inner_self_eq_zero_core ι i u).mp (h u huU u huV)

section HodgeOperators

variable (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
  (ι : InnerStructure C)

/-- The differential `(C.d p q).hom` transported to a continuous linear map between the Hilbert
spaces `EquippedTerm ι p` and `EquippedTerm ι q`. -/
def equippedD (p q : ℤ) : EquippedTerm ι p →L[ℝ] EquippedTerm ι q :=
  LinearMap.toContinuousLinearMap
    ((toEquippedLinearEquiv ι q).toLinearMap ∘ₗ (C.d p q).hom ∘ₗ
      (toEquippedLinearEquiv ι p).symm.toLinearMap)

@[simp]
theorem equippedD_ofChain (p q : ℤ) (u : C.X p) :
    equippedD C ι p q (EquippedTerm.ofChain u) = EquippedTerm.ofChain ((C.d p q).hom u) := by
  rfl

private theorem equippedD_comp_equippedD (p q r : ℤ) :
    (equippedD C ι q r).comp (equippedD C ι p q) = 0 := by
  ext ⟨u⟩; simp [C.d_comp_d_apply p q r u]

/-- The `ι`-adjoint linear map `d_{p, q}* : C.X q →ₗ[ℝ] C.X p` of `(C.d p q).hom`. -/
def dAdjoint (p q : ℤ) : C.X q →ₗ[ℝ] C.X p :=
  (toEquippedLinearEquiv ι p).symm.toLinearMap ∘ₗ
    (ContinuousLinearMap.adjoint (equippedD C ι p q)).toLinearMap ∘ₗ
      (toEquippedLinearEquiv ι q).toLinearMap

@[simp]
theorem ofChain_dAdjoint (p q : ℤ) (v : C.X q) :
    (EquippedTerm.ofChain (dAdjoint C ι p q v) : EquippedTerm ι p) =
      ContinuousLinearMap.adjoint (equippedD C ι p q) (EquippedTerm.ofChain v) := by
  rfl

/-- Defining adjunction identity `⟪d_{p, q} u, v⟫_{ι_q} = ⟪u, d_{p, q}* v⟫_{ι_p}`. -/
theorem inner_d_left (p q : ℤ) (u : C.X p) (v : C.X q) :
    (ι q).inner ((C.d p q).hom u) v = (ι p).inner u (dAdjoint C ι p q v) := by
  rw [← inner_ofChain ι q, ← equippedD_ofChain, ← ContinuousLinearMap.adjoint_inner_right,
    ← ofChain_dAdjoint, inner_ofChain]

/-- Symmetric adjunction identity `⟪d_{p, q}* v, u⟫_{ι_p} = ⟪v, d_{p, q} u⟫_{ι_q}`. -/
theorem inner_dAdjoint_left (p q : ℤ) (v : C.X q) (u : C.X p) :
    (ι p).inner (dAdjoint C ι p q v) u = (ι q).inner v ((C.d p q).hom u) := by
  rw [inner_comm_core ι p, ← inner_d_left, inner_comm_core ι q]

/-- Composition of consecutive adjoint differentials vanishes (`d* ∘ d* = 0`). -/
theorem dAdjoint_comp_dAdjoint (p q r : ℤ) :
    (dAdjoint C ι p q).comp (dAdjoint C ι q r) = 0 := by
  ext w
  apply (toEquippedLinearEquiv ι p).injective
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, toEquippedLinearEquiv_apply,
    ofChain_dAdjoint]
  have hadj : (ContinuousLinearMap.adjoint (equippedD C ι p q)).comp
      (ContinuousLinearMap.adjoint (equippedD C ι q r)) = 0 := by
    rw [← ContinuousLinearMap.adjoint_comp, equippedD_comp_equippedD, map_zero]
  exact DFunLike.congr_fun hadj (EquippedTerm.ofChain w)

@[simp]
theorem dAdjoint_dAdjoint_apply (p q r : ℤ) (w : C.X r) :
    dAdjoint C ι p q (dAdjoint C ι q r w) = 0 :=
  DFunLike.congr_fun (dAdjoint_comp_dAdjoint C ι p q r) w

/-- The `ι`-adjoint `∂_i* : C.X (i - 1) →ₗ[ℝ] C.X i` of `boundaryMap C i`. -/
def boundaryAdjoint (i : ℤ) : C.X (i - 1) →ₗ[ℝ] C.X i :=
  dAdjoint C ι i (i - 1)

theorem boundaryAdjoint_def (i : ℤ) : boundaryAdjoint C ι i = dAdjoint C ι i (i - 1) := by
  rfl

/-- Adjunction identity `⟪∂_i u, v⟫_{ι_{i-1}} = ⟪u, ∂_i* v⟫_{ι_i}` for `boundaryMap C i`. -/
theorem inner_boundaryMap_left (i : ℤ) (u : C.X i) (v : C.X (i - 1)) :
    (ι (i - 1)).inner (boundaryMap C i u) v = (ι i).inner u (boundaryAdjoint C ι i v) := by
  rw [boundaryMap_def, boundaryAdjoint_def]
  exact inner_d_left C ι i (i - 1) u v

/-- Symmetric adjunction identity `⟪∂_i* v, u⟫_{ι_i} = ⟪v, ∂_i u⟫_{ι_{i-1}}`. -/
theorem inner_boundaryAdjoint_left (i : ℤ) (v : C.X (i - 1)) (u : C.X i) :
    (ι i).inner (boundaryAdjoint C ι i v) u = (ι (i - 1)).inner v (boundaryMap C i u) := by
  rw [boundaryMap_def, boundaryAdjoint_def]
  exact inner_dAdjoint_left C ι i (i - 1) v u

/-- The outgoing coboundary operator `∂_{i+1}* : C.X i →ₗ[ℝ] C.X (i + 1)`, adjoint to
`(C.d (i + 1) i).hom`. -/
def coboundaryMap (i : ℤ) : C.X i →ₗ[ℝ] C.X (i + 1) :=
  dAdjoint C ι (i + 1) i

theorem coboundaryMap_def (i : ℤ) : coboundaryMap C ι i = dAdjoint C ι (i + 1) i := by
  rfl

/-- Adjunction identity `⟪d_{i+1, i} w, u⟫_{ι_i} = ⟪w, ∂_{i+1}* u⟫_{ι_{i+1}}`. -/
theorem inner_incoming_left (i : ℤ) (w : C.X (i + 1)) (u : C.X i) :
    (ι i).inner ((C.d (i + 1) i).hom w) u = (ι (i + 1)).inner w (coboundaryMap C ι i u) := by
  rw [coboundaryMap_def]
  exact inner_d_left C ι (i + 1) i w u

/-- Symmetric adjunction identity `⟪∂_{i+1}* u, w⟫_{ι_{i+1}} = ⟪u, d_{i+1, i} w⟫_{ι_i}`. -/
theorem inner_coboundaryMap_left (i : ℤ) (u : C.X i) (w : C.X (i + 1)) :
    (ι (i + 1)).inner (coboundaryMap C ι i u) w = (ι i).inner u ((C.d (i + 1) i).hom w) := by
  rw [coboundaryMap_def]
  exact inner_dAdjoint_left C ι (i + 1) i u w

/-- Vanishing of two consecutive adjoint boundary maps `∂_{i+1}* ∘ ∂_i* = 0`. -/
theorem coboundaryMap_comp_boundaryAdjoint (i : ℤ) :
    (coboundaryMap C ι i).comp (boundaryAdjoint C ι i) = 0 := by
  rw [coboundaryMap_def, boundaryAdjoint_def]
  exact dAdjoint_comp_dAdjoint C ι (i + 1) i (i - 1)

@[simp]
theorem coboundaryMap_boundaryAdjoint_apply (i : ℤ) (v : C.X (i - 1)) :
    coboundaryMap C ι i (boundaryAdjoint C ι i v) = 0 :=
  DFunLike.congr_fun (coboundaryMap_comp_boundaryAdjoint C ι i) v

/-- Vanishing of two consecutive coboundary maps `∂_{i+2}* ∘ ∂_{i+1}* = 0`. -/
@[simp]
theorem coboundaryMap_coboundaryMap_apply (i : ℤ) (u : C.X i) :
    coboundaryMap C ι (i + 1) (coboundaryMap C ι i u) = 0 := by
  rw [coboundaryMap_def, coboundaryMap_def]
  exact dAdjoint_dAdjoint_apply C ι (i + 1 + 1) (i + 1) i u

/-- Vanishing of two consecutive `boundaryAdjoint` maps `∂_i* ∘ ∂_{i-1}* = 0`. -/
@[simp]
theorem boundaryAdjoint_boundaryAdjoint_apply (i : ℤ) (v : C.X (i - 1 - 1)) :
    boundaryAdjoint C ι i (boundaryAdjoint C ι (i - 1) v) = 0 := by
  rw [boundaryAdjoint_def, boundaryAdjoint_def]
  exact dAdjoint_dAdjoint_apply C ι i (i - 1) (i - 1 - 1) v

/-- Index-bridge identity identifying `(C.d (i - 1 + 1) (i - 1)).hom (coboundaryMap C ι (i - 1) v)`
with `boundaryMap C i (boundaryAdjoint C ι i v)` on `C.X (i - 1)`. -/
theorem incoming_coboundaryMap_prev (i : ℤ) (v : C.X (i - 1)) :
    (C.d (i - 1 + 1) (i - 1)).hom (coboundaryMap C ι (i - 1) v) =
      boundaryMap C i (boundaryAdjoint C ι i v) := by
  rw [coboundaryMap_def, boundaryMap_def, boundaryAdjoint_def]
  let f : ℤ → C.X (i - 1) := fun p ↦ (C.d p (i - 1)).hom (dAdjoint C ι p (i - 1) v)
  change f (i - 1 + 1) = f i
  rw [sub_add_cancel]

/-- Index-bridge identity identifying `boundaryAdjoint C ι (i + 1) (boundaryMap C (i + 1) w)`
with `coboundaryMap C ι i ((C.d (i + 1) i).hom w)` on `C.X (i + 1)`. -/
theorem boundaryAdjoint_boundaryMap_succ (i : ℤ) (w : C.X (i + 1)) :
    boundaryAdjoint C ι (i + 1) (boundaryMap C (i + 1) w) =
      coboundaryMap C ι i ((C.d (i + 1) i).hom w) := by
  rw [boundaryAdjoint_def, boundaryMap_def, coboundaryMap_def]
  let f : ℤ → C.X (i + 1) := fun q ↦ dAdjoint C ι (i + 1) q ((C.d (i + 1) q).hom w)
  change f (i + 1 - 1) = f i
  rw [add_sub_cancel_right]

/-- The subspace `∂* Ω_{i-1} = im(∂_i*) ⊆ C_i` of coboundaries in degree `i`. -/
def coboundariesSubspace (i : ℤ) : Submodule ℝ (C.X i) :=
  LinearMap.range (boundaryAdjoint C ι i)

theorem coboundariesSubspace_def (i : ℤ) :
    coboundariesSubspace C ι i = LinearMap.range (boundaryAdjoint C ι i) := by
  rfl

@[simp]
theorem mem_coboundariesSubspace_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] {ι : InnerStructure C} {i : ℤ} {u : C.X i} :
    u ∈ coboundariesSubspace C ι i ↔ ∃ v : C.X (i - 1), boundaryAdjoint C ι i v = u := by
  rw [coboundariesSubspace_def]
  exact LinearMap.mem_range

/-- Identification of `coboundariesSubspace C ι (i + 1)` with
`LinearMap.range (coboundaryMap C ι i)`. -/
theorem coboundariesSubspace_succ_eq_range_coboundaryMap (i : ℤ) :
    coboundariesSubspace C ι (i + 1) = LinearMap.range (coboundaryMap C ι i) := by
  rw [coboundariesSubspace_def, boundaryAdjoint_def, coboundaryMap_def]
  let imAdj : ℤ → Submodule ℝ (C.X (i + 1)) := fun q ↦ LinearMap.range (dAdjoint C ι (i + 1) q)
  change imAdj (i + 1 - 1) = imAdj i
  rw [add_sub_cancel_right]

/-- Continuous Hodge Laplacian on `EquippedTerm ι i`, built from
`ContinuousLinearMap.hodgeLaplacian` on `equippedD C ι (i + 1) i` and `equippedD C ι i (i - 1)`. -/
def equippedHodgeLaplacian (i : ℤ) : EquippedTerm ι i →L[ℝ] EquippedTerm ι i :=
  (equippedD C ι (i + 1) i).hodgeLaplacian (equippedD C ι i (i - 1))

theorem equippedHodgeLaplacian_def (i : ℤ) :
    equippedHodgeLaplacian C ι i =
      (equippedD C ι (i + 1) i).hodgeLaplacian (equippedD C ι i (i - 1)) := by
  rfl

/-- The Hodge-Laplace operator `Δ_i = ∂_i* ∂_i + ∂_{i+1} ∂_{i+1}* : C.X i →ₗ[ℝ] C.X i`. -/
def hodgeLaplacian (i : ℤ) : C.X i →ₗ[ℝ] C.X i :=
  (toEquippedLinearEquiv ι i).symm.toLinearMap ∘ₗ
    (equippedHodgeLaplacian C ι i).toLinearMap ∘ₗ
      (toEquippedLinearEquiv ι i).toLinearMap

@[simp]
theorem ofChain_hodgeLaplacian (i : ℤ) (u : C.X i) :
    (EquippedTerm.ofChain (hodgeLaplacian C ι i u) : EquippedTerm ι i) =
      equippedHodgeLaplacian C ι i (EquippedTerm.ofChain u) := by
  rfl

@[simp]
theorem toChain_equippedHodgeLaplacian (i : ℤ) (x : EquippedTerm ι i) :
    (equippedHodgeLaplacian C ι i x).toChain = hodgeLaplacian C ι i x.toChain := by
  rfl

/-- Explicit formula `Δ_i u = ∂_i* (∂_i u) + d_{i+1, i} (∂_{i+1}* u)`. -/
theorem hodgeLaplacian_apply (i : ℤ) (u : C.X i) :
    hodgeLaplacian C ι i u =
      boundaryAdjoint C ι i (boundaryMap C i u) + (C.d (i + 1) i).hom (coboundaryMap C ι i u) := by
  apply (toEquippedLinearEquiv ι i).injective
  simp only [toEquippedLinearEquiv_apply, ofChain_hodgeLaplacian, equippedHodgeLaplacian_def,
    ContinuousLinearMap.hodgeLaplacian_apply, ofChain_add, boundaryAdjoint_def, coboundaryMap_def,
    ofChain_dAdjoint, boundaryMap_apply, equippedD_ofChain]
  exact add_comm _ _

/-- Quadratic form identity `⟪Δ_i u, u⟫_{ι_i} = ⟪∂_i u, ∂_i u⟫ + ⟪∂_{i+1}* u, ∂_{i+1}* u⟫`. -/
theorem inner_hodgeLaplacian_self (i : ℤ) (u : C.X i) :
    (ι i).inner (hodgeLaplacian C ι i u) u =
      (ι (i - 1)).inner (boundaryMap C i u) (boundaryMap C i u) +
        (ι (i + 1)).inner (coboundaryMap C ι i u) (coboundaryMap C ι i u) := by
  rw [hodgeLaplacian_apply, (ι i).add_left, inner_boundaryAdjoint_left, inner_incoming_left]

/-- Self-adjointness of `hodgeLaplacian C ι i` with respect to `ι i`. -/
theorem inner_hodgeLaplacian_left (i : ℤ) (u v : C.X i) :
    (ι i).inner (hodgeLaplacian C ι i u) v = (ι i).inner u (hodgeLaplacian C ι i v) := by
  rw [← inner_ofChain ι i, ← inner_ofChain ι i, ofChain_hodgeLaplacian, ofChain_hodgeLaplacian,
    equippedHodgeLaplacian_def]
  exact ((equippedD C ι (i + 1) i).isSelfAdjoint_hodgeLaplacian
    (equippedD C ι i (i - 1))).isSymmetric _ _

/-- Positivity of `equippedHodgeLaplacian C ι i` on `EquippedTerm ι i`. -/
theorem isPositive_equippedHodgeLaplacian (i : ℤ) :
    (equippedHodgeLaplacian C ι i).IsPositive := by
  rw [equippedHodgeLaplacian_def]
  exact (equippedD C ι (i + 1) i).isPositive_hodgeLaplacian (equippedD C ι i (i - 1))

/-- Symmetry of `(equippedHodgeLaplacian C ι i).toLinearMap` on `EquippedTerm ι i`. -/
theorem isSymmetric_equippedHodgeLaplacian (i : ℤ) :
    (equippedHodgeLaplacian C ι i).toLinearMap.IsSymmetric := by
  rw [equippedHodgeLaplacian_def]
  exact ((equippedD C ι (i + 1) i).isSelfAdjoint_hodgeLaplacian
    (equippedD C ι i (i - 1))).isSymmetric

/-- The harmonic subspace `ℋ_i = ker Δ_i ⊆ C.X i` in degree `i`. -/
def harmonicSubspace (i : ℤ) : Submodule ℝ (C.X i) :=
  LinearMap.ker (hodgeLaplacian C ι i)

theorem harmonicSubspace_def (i : ℤ) :
    harmonicSubspace C ι i = LinearMap.ker (hodgeLaplacian C ι i) := by
  rfl

/-- A chain `u ∈ C.X i` is harmonic (`Δ_i u = 0`) iff `∂_i u = 0` and `∂_{i+1}* u = 0`. -/
theorem mem_harmonicSubspace_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] {ι : InnerStructure C} {i : ℤ} {u : C.X i} :
    u ∈ harmonicSubspace C ι i ↔ boundaryMap C i u = 0 ∧ coboundaryMap C ι i u = 0 := by
  rw [harmonicSubspace_def, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    rw [hodgeLaplacian_apply, h1, h2, map_zero, map_zero, add_zero]⟩
  have h0 := inner_hodgeLaplacian_self C ι i u
  rw [h, inner_zero_left_core] at h0
  have hnn1 := inner_self_nonneg_core ι (i - 1) (boundaryMap C i u)
  have hnn2 := inner_self_nonneg_core ι (i + 1) (coboundaryMap C ι i u)
  exact ⟨(inner_self_eq_zero_core ι (i - 1) _).mp (by linarith),
    (inner_self_eq_zero_core ι (i + 1) _).mp (by linarith)⟩

/-- Every harmonic chain is a cycle (`ℋ_i ⊆ Z_i`). -/
theorem harmonicSubspace_le_cyclesSubspace (i : ℤ) :
    harmonicSubspace C ι i ≤ cyclesSubspace C i :=
  fun _ hu ↦ mem_cyclesSubspace_iff.mpr (mem_harmonicSubspace_iff.mp hu).1

/-- Orthogonality of boundaries `∂ Ω_{i+1}` and coboundaries `∂* Ω_{i-1}` in `C.X i`. -/
theorem areOrthogonal_boundaries_coboundaries (i : ℤ) :
    AreOrthogonal ι (boundariesSubspace C i) (coboundariesSubspace C ι i) := by
  rw [areOrthogonal_def]
  intro _ hb _ hc
  obtain ⟨u, rfl⟩ := mem_boundariesSubspace_iff.mp hb
  obtain ⟨v, rfl⟩ := mem_coboundariesSubspace_iff.mp hc
  rw [← inner_boundaryMap_left, boundaryMap_incoming_apply, inner_zero_left_core]

/-- Orthogonality of boundaries `∂ Ω_{i+1}` and harmonic chains `ℋ_i` in `C.X i`. -/
theorem areOrthogonal_boundaries_harmonic (i : ℤ) :
    AreOrthogonal ι (boundariesSubspace C i) (harmonicSubspace C ι i) := by
  rw [areOrthogonal_def]
  intro _ hb u hu
  obtain ⟨w, rfl⟩ := mem_boundariesSubspace_iff.mp hb
  rw [inner_incoming_left, (mem_harmonicSubspace_iff.mp hu).2, inner_zero_right_core]

/-- Orthogonality of coboundaries `∂* Ω_{i-1}` and harmonic chains `ℋ_i` in `C.X i`. -/
theorem areOrthogonal_coboundaries_harmonic (i : ℤ) :
    AreOrthogonal ι (coboundariesSubspace C ι i) (harmonicSubspace C ι i) := by
  rw [areOrthogonal_def]
  intro _ hc u hu
  obtain ⟨v, rfl⟩ := mem_coboundariesSubspace_iff.mp hc
  rw [inner_boundaryAdjoint_left, (mem_harmonicSubspace_iff.mp hu).1, inner_zero_right_core]

/-- A chain `u ∈ C.X i` is harmonic iff it is a cycle (`u ∈ Z_i`) orthogonal to all boundaries. -/
theorem mem_harmonicSubspace_iff_mem_cycles_and_ortho {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] {ι : InnerStructure C} {i : ℤ} {u : C.X i} :
    u ∈ harmonicSubspace C ι i ↔
      u ∈ cyclesSubspace C i ∧ ∀ b ∈ boundariesSubspace C i, (ι i).inner u b = 0 := by
  rw [mem_harmonicSubspace_iff, mem_cyclesSubspace_iff]
  refine and_congr_right fun _ ↦ ⟨fun hc b hb ↦ ?_, fun horth ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := mem_boundariesSubspace_iff.mp hb
    rw [inner_comm_core ι i, inner_incoming_left, hc, inner_zero_right_core]
  · refine (inner_self_eq_zero_core ι (i + 1) _).mp ?_
    rw [← inner_incoming_left, inner_comm_core ι i]
    exact horth _ (mem_boundariesSubspace_iff.mpr ⟨coboundaryMap C ι i u, rfl⟩)

/-- Orthogonal Hodge decomposition of the cycle space: `Z_i = B_i ⊔ ℋ_i`. -/
theorem cyclesSubspace_eq_sup (i : ℤ) :
    cyclesSubspace C i = boundariesSubspace C i ⊔ harmonicSubspace C ι i := by
  refine le_antisymm (fun z hz ↦ ?_) (sup_le (boundariesSubspace_le_cyclesSubspace C i)
    (harmonicSubspace_le_cyclesSubspace C ι i))
  let B' : Submodule ℝ (EquippedTerm ι i) :=
    (boundariesSubspace C i).map (toEquippedLinearEquiv ι i).toLinearMap
  have : CompleteSpace B' := FiniteDimensional.completeSpace ℝ B'
  let z' : EquippedTerm ι i := EquippedTerm.ofChain z
  let b' : EquippedTerm ι i := B'.starProjection z'
  have hb_mem : b'.toChain ∈ boundariesSubspace C i := by
    obtain ⟨b, hb, hbeq⟩ := B'.starProjection_apply_mem z'
    simpa [b', ← hbeq] using hb
  have hh_mem : z - b'.toChain ∈ harmonicSubspace C ι i := by
    rw [mem_harmonicSubspace_iff_mem_cycles_and_ortho]
    refine ⟨sub_mem hz (boundariesSubspace_le_cyclesSubspace C i hb_mem), fun w hw ↦ ?_⟩
    have hw' : EquippedTerm.ofChain w ∈ B' := Submodule.mem_map.mpr ⟨w, hw, rfl⟩
    have h0 : ⟪EquippedTerm.ofChain w, z' - b'⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal B' (z' - b')).mp (B'.sub_starProjection_mem_orthogonal z') _ hw'
    rw [inner_comm_core ι i]
    exact h0
  simpa only [add_sub_cancel] using Submodule.add_mem_sup hb_mem hh_mem

/-- Orthogonal Hodge decomposition of the full chain space: `C.X i = B_i ⊔ ∂* Ω_{i-1} ⊔ ℋ_i`. -/
theorem hodge_decomposition_sup (i : ℤ) :
    boundariesSubspace C i ⊔ coboundariesSubspace C ι i ⊔ harmonicSubspace C ι i = ⊤ := by
  rw [eq_top_iff]
  intro u _
  let C' : Submodule ℝ (EquippedTerm ι i) :=
    (coboundariesSubspace C ι i).map (toEquippedLinearEquiv ι i).toLinearMap
  have : CompleteSpace C' := FiniteDimensional.completeSpace ℝ C'
  let u' : EquippedTerm ι i := EquippedTerm.ofChain u
  let c' : EquippedTerm ι i := C'.starProjection u'
  have hc_mem : c'.toChain ∈ coboundariesSubspace C ι i := by
    obtain ⟨c, hc, hceq⟩ := C'.starProjection_apply_mem u'
    simpa [c', ← hceq] using hc
  have hz_mem : u - c'.toChain ∈ cyclesSubspace C i := by
    rw [mem_cyclesSubspace_iff]
    apply (inner_self_eq_zero_core ι (i - 1) _).mp
    rw [inner_boundaryMap_left, inner_comm_core ι i]
    have hmem : EquippedTerm.ofChain (boundaryAdjoint C ι i (boundaryMap C i (u - c'.toChain))) ∈
        C' := Submodule.mem_map.mpr ⟨_, mem_coboundariesSubspace_iff.mpr ⟨_, rfl⟩, rfl⟩
    exact (Submodule.mem_orthogonal C' (u' - c')).mp
      (C'.sub_starProjection_mem_orthogonal u') _ hmem
  rw [cyclesSubspace_eq_sup C ι i] at hz_mem
  obtain ⟨b, hb, h, hh, hbh⟩ := Submodule.mem_sup.mp hz_mem
  have hu_eq : u = b + c'.toChain + h := by
    calc u = (u - c'.toChain) + c'.toChain := (sub_add_cancel _ _).symm
      _ = b + h + c'.toChain := by rw [← hbh]
      _ = b + c'.toChain + h := by abel
  rw [hu_eq]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup hb hc_mem) hh

/-- Unique three-summand Hodge decomposition of every chain `u ∈ C.X i` into a boundary, a
coboundary, and a harmonic chain. -/
theorem hodge_decomposition (i : ℤ) (u : C.X i) :
    ∃! bch : boundariesSubspace C i × coboundariesSubspace C ι i × harmonicSubspace C ι i,
      u = bch.1.1 + bch.2.1.1 + bch.2.2.1 := by
  have htop : u ∈ boundariesSubspace C i ⊔ coboundariesSubspace C ι i ⊔ harmonicSubspace C ι i := by
    rw [hodge_decomposition_sup]; trivial
  obtain ⟨bc, hbc, h, hh, rfl⟩ := Submodule.mem_sup.mp htop
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hbc
  refine ⟨⟨⟨b, hb⟩, ⟨c, hc⟩, ⟨h, hh⟩⟩, rfl, ?_⟩
  rintro ⟨⟨b', hb'⟩, ⟨c', hc'⟩, ⟨h', hh'⟩⟩ heq
  have hsub : (b - b') + (c - c') + (h - h') = 0 := by
    calc (b - b') + (c - c') + (h - h') = (b + c + h) - (b' + c' + h') := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hb_diff := sub_mem hb hb'
  have hc_diff := sub_mem hc hc'
  have hh_diff := sub_mem hh hh'
  have hb0 : b - b' = 0 := (inner_self_eq_zero_core ι i _).mp <| by
    have h0 : ⟪(EquippedTerm.ofChain (b - b') : EquippedTerm ι i),
        EquippedTerm.ofChain ((b - b') + (c - c') + (h - h'))⟫_ℝ = 0 := by
      rw [hsub, ofChain_zero, inner_zero_right]
    simp only [ofChain_add, inner_add_right, inner_ofChain,
      areOrthogonal_boundaries_coboundaries C ι i _ hb_diff _ hc_diff,
      areOrthogonal_boundaries_harmonic C ι i _ hb_diff _ hh_diff, add_zero] at h0
    exact h0
  have hc0 : c - c' = 0 := (inner_self_eq_zero_core ι i _).mp <| by
    have h0 : ⟪(EquippedTerm.ofChain (c - c') : EquippedTerm ι i),
        EquippedTerm.ofChain ((b - b') + (c - c') + (h - h'))⟫_ℝ = 0 := by
      rw [hsub, ofChain_zero, inner_zero_right]
    rw [hb0, zero_add] at h0
    simp only [ofChain_add, inner_add_right, inner_ofChain,
      areOrthogonal_coboundaries_harmonic C ι i _ hc_diff _ hh_diff, add_zero] at h0
    exact h0
  have hh0 : h - h' = 0 := by rwa [hb0, hc0, zero_add, zero_add] at hsub
  ext <;> [exact (sub_eq_zero.mp hb0).symm; exact (sub_eq_zero.mp hc0).symm;
    exact (sub_eq_zero.mp hh0).symm]

/-- Canonical embedding of a harmonic chain `x : harmonicSubspace C ι i` into `C.cycles i`. -/
def harmonicToCycles (i : ℤ) (x : harmonicSubspace C ι i) : C.cycles i :=
  C.moduleCatCyclesMk x.1 (i - 1) (ChainComplex.next ℤ i)
    (by simpa [mem_cyclesSubspace_iff] using harmonicSubspace_le_cyclesSubspace C ι i x.2)

@[simp]
theorem iCycles_harmonicToCycles (i : ℤ) (x : harmonicSubspace C ι i) :
    C.iCycles i (harmonicToCycles C ι i x) = x.1 := by
  exact C.iCycles_moduleCatCyclesMk i x.1 (i - 1) (ChainComplex.next ℤ i) _

private theorem harmonicSubspace_le_ker_d (i : ℤ) :
    harmonicSubspace C ι i ≤ LinearMap.ker (C.d i (i - 1)).hom := by
  rw [← boundaryMap_def, ← cyclesSubspace_def]
  exact harmonicSubspace_le_cyclesSubspace C ι i

private theorem harmonicToHomology_bijective (i : ℤ) :
    Function.Bijective
      ((C.moduleCatKerHomologyClass (ChainComplex.next ℤ i)).comp
        (Submodule.inclusion (harmonicSubspace_le_ker_d C ι i))) := by
  let hle := harmonicSubspace_le_ker_d C ι i
  let f : harmonicSubspace C ι i →ₗ[ℝ] C.homology i :=
    (C.moduleCatKerHomologyClass (ChainComplex.next ℤ i)).comp (Submodule.inclusion hle)
  refine ⟨fun x y hxy ↦ ?_, fun ω ↦ ?_⟩
  · have hmem_ker : Submodule.inclusion hle (x - y) ∈
        LinearMap.ker (C.moduleCatKerHomologyClass (ChainComplex.next ℤ i)) := by
      change f (x - y) = 0; rw [map_sub, hxy, sub_self]
    rw [LinearMap.exact_iff.mp (C.exact_inclusion_moduleCatKerHomologyClass
      (ChainComplex.next ℤ i) (ChainComplex.prev ℤ i))] at hmem_ker
    obtain ⟨b, hb⟩ := hmem_ker
    have hxb : (x - y).1 ∈ boundariesSubspace C i := by
      rw [boundariesSubspace_def]; exact (congrArg Subtype.val hb) ▸ b.2
    exact sub_eq_zero.mp (Subtype.ext (Submodule.disjoint_def.mp
      (areOrthogonal_boundaries_harmonic C ι i).disjoint _ hxb (x - y).2))
  · obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next ℤ i) ω
    have hz : z.1 ∈ cyclesSubspace C i := by
      rw [cyclesSubspace_def, boundaryMap_def]; exact z.2
    rw [cyclesSubspace_eq_sup C ι i] at hz
    obtain ⟨b, hb, h, hh, hbh⟩ := Submodule.mem_sup.mp hz
    refine ⟨⟨h, hh⟩, ?_⟩
    rw [boundariesSubspace_def] at hb
    have hzeq : z = Submodule.inclusion (C.range_d_le_ker_d i (i + 1) (i - 1)) ⟨b, hb⟩ +
        Submodule.inclusion hle ⟨h, hh⟩ := Subtype.ext hbh.symm
    have hb0 := (C.exact_inclusion_moduleCatKerHomologyClass (ChainComplex.next ℤ i)
      (ChainComplex.prev ℤ i)).apply_apply_eq_zero ⟨b, hb⟩
    change f ⟨h, hh⟩ = _
    rw [hzeq, map_add, hb0, zero_add]
    rfl

/-- Canonical linear isomorphism `ℋ_i ≃ₗ[ℝ] H_i(C)` identifying harmonic chains with homology
classes via `C.homologyπ i`. -/
def harmonicHomologyEquiv (i : ℤ) : harmonicSubspace C ι i ≃ₗ[ℝ] C.homology i :=
  LinearEquiv.ofBijective
    ((C.moduleCatKerHomologyClass (ChainComplex.next ℤ i)).comp
      (Submodule.inclusion (harmonicSubspace_le_ker_d C ι i)))
    (harmonicToHomology_bijective C ι i)

@[simp]
theorem harmonicHomologyEquiv_apply (i : ℤ) (x : harmonicSubspace C ι i) :
    harmonicHomologyEquiv C ι i x = C.homologyπ i (harmonicToCycles C ι i x) := by
  let xk : LinearMap.ker (C.d i (i - 1)).hom :=
    Submodule.inclusion (harmonicSubspace_le_ker_d C ι i) x
  change C.moduleCatKerHomologyClass (ChainComplex.next ℤ i) xk = _
  have hsub : xk = C.moduleCatCyclesToKer i (i - 1) (harmonicToCycles C ι i x) :=
    Subtype.ext (by simp [xk, HomologicalComplex.coe_moduleCatCyclesToKer])
  rw [hsub, HomologicalComplex.moduleCatKerHomologyClass_moduleCatCyclesToKer]

/-- Dimension equality `dim ℋ_i = dim H_i(C)` between harmonic chains and homology. -/
theorem finrank_harmonicSubspace (i : ℤ) :
    Module.finrank ℝ (harmonicSubspace C ι i) = Module.finrank ℝ (C.homology i) :=
  (harmonicHomologyEquiv C ι i).finrank_eq

private theorem norm_cycle_sq_eq_harmonic_add_sub (i : ℤ) {ω : C.homology i} {z : C.cycles i}
    (hz : C.homologyπ i z = ω) :
    ‖(EquippedTerm.ofChain (C.iCycles i z) : EquippedTerm ι i)‖ ^ 2 =
      ‖(EquippedTerm.ofChain ((harmonicHomologyEquiv C ι i).symm ω).1 : EquippedTerm ι i)‖ ^ 2 +
        ‖(EquippedTerm.ofChain (C.iCycles i z - ((harmonicHomologyEquiv C ι i).symm ω).1) :
          EquippedTerm ι i)‖ ^ 2 := by
  let h : harmonicSubspace C ι i := (harmonicHomologyEquiv C ι i).symm ω
  have hπ : C.homologyπ i z = C.homologyπ i (harmonicToCycles C ι i h) := by
    rw [hz, ← harmonicHomologyEquiv_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨y, hy⟩ := (C.moduleCat_homologyπ_eq_iff (ChainComplex.prev ℤ i) z
    (harmonicToCycles C ι i h)).mp hπ
  have hdiff : C.iCycles i z - h.1 ∈ boundariesSubspace C i :=
    mem_boundariesSubspace_iff.mpr ⟨y, by simpa using hy⟩
  have horth : ⟪(EquippedTerm.ofChain h.1 : EquippedTerm ι i),
      EquippedTerm.ofChain (C.iCycles i z - h.1)⟫_ℝ = 0 :=
    (areOrthogonal_boundaries_harmonic C ι i).symm _ h.2 _ hdiff
  have hsplit : (EquippedTerm.ofChain (C.iCycles i z) : EquippedTerm ι i) =
      EquippedTerm.ofChain h.1 + EquippedTerm.ofChain (C.iCycles i z - h.1) :=
    EquippedTerm.ext (add_sub_cancel h.1 (C.iCycles i z)).symm
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Among all cycles `z : C.cycles i` representing a homology class `ω = C.homologyπ i z`, the
harmonic representative `(harmonicHomologyEquiv C ι i).symm ω` minimizes the `ι i`-norm. -/
theorem norm_harmonic_le_of_homologyπ_eq (i : ℤ) {ω : C.homology i} {z : C.cycles i}
    (hz : C.homologyπ i z = ω) :
    ‖(EquippedTerm.ofChain ((harmonicHomologyEquiv C ι i).symm ω).1 : EquippedTerm ι i)‖ ≤
      ‖(EquippedTerm.ofChain (C.iCycles i z) : EquippedTerm ι i)‖ := by
  have hsq := norm_cycle_sq_eq_harmonic_add_sub C ι i hz
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
  nlinarith [sq_nonneg ‖(EquippedTerm.ofChain
    (C.iCycles i z - ((harmonicHomologyEquiv C ι i).symm ω).1) : EquippedTerm ι i)‖]

/-- Equality of `ι i`-norms with the harmonic representative holds iff the cycle equals the
harmonic representative. -/
theorem norm_harmonic_eq_iff_of_homologyπ_eq (i : ℤ) {ω : C.homology i} {z : C.cycles i}
    (hz : C.homologyπ i z = ω) :
    ‖(EquippedTerm.ofChain (C.iCycles i z) : EquippedTerm ι i)‖ =
        ‖(EquippedTerm.ofChain ((harmonicHomologyEquiv C ι i).symm ω).1 : EquippedTerm ι i)‖ ↔
      C.iCycles i z = ((harmonicHomologyEquiv C ι i).symm ω).1 := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hsq := norm_cycle_sq_eq_harmonic_add_sub C ι i hz
  rw [heq] at hsq
  have h0 : ‖(EquippedTerm.ofChain (C.iCycles i z - ((harmonicHomologyEquiv C ι i).symm ω).1) :
      EquippedTerm ι i)‖ = 0 := sq_eq_zero_iff.mp (by linarith)
  exact sub_eq_zero.mp (congrArg EquippedTerm.toChain (norm_eq_zero.mp h0))

end HodgeOperators

end InnerProductAndLaplacian

end Papers.arxiv_2012_07302

end
end
