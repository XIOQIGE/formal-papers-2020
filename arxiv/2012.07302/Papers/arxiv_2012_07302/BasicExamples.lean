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

public import Papers.arxiv_2012_07302.PathTorsion

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Basic Digraph Torsion Examples

Computes `∂`-invariant chain spaces, path homology dimensions, Euler characteristics, and standard
and normalized Reidemeister and analytic torsions for the digraph families of Section 3.3 and
Section 5.4: edgeless digraphs (`pointDigraph` `O`, `twoPointDigraph` `D`), line digraphs
(`lineDigraph`, `intervalDigraph`), the transitive triangle (`triangleDigraph`), the square
(`squareDigraph` and its covering map `squareToLine3`), and non-degenerate cyclic digraphs
(`cyclicDigraph`), under standard Lean axioms.

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 3.3: Example 3.9,
  Example 3.10, Example 3.11, covering-map remark (L1180–L1187), and Example 3.12.
* `arXiv:2012.07302v1` (`Torsione.tex`), Section 5.4: point digraph `O` and two-point edgeless
  digraph `D` (Examples 5.10 and 5.11).
-/

public section

namespace Papers.arxiv_2012_07302

open CategoryTheory Module PathHomology
open scoped InnerProductSpace

section ExampleHelpers

private theorem finsupp_finset_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

theorem subsingleton_invariantSubmodule_of_eq_bot {V : Type*} {P : PathComplex V} {p : ℕ}
    (h : P.invariantSubmodule ℝ p = ⊥) : Subsingleton (P.invariantSubmodule ℝ p) :=
  ⟨fun x y ↦ Subtype.ext (by
    rw [show x.1 = 0 by simpa [h] using x.2, show y.1 = 0 by simpa [h] using y.2])⟩

theorem finrank_pathHomology_eq_zero_of_subsingleton {V : Type*} [Finite V]
    {P : PathComplex V} {p : ℕ} (h : Subsingleton (P.invariantSubmodule ℝ p)) :
    Module.finrank ℝ (P.pathHomology ℝ p) = 0 := by
  have hX : Module.finrank ℝ ((P.chainComplex ℝ).X (p : ℤ)) = 0 := by
    rw [finrank_chainComplex_X_ofNat]; exact Module.finrank_zero_of_subsingleton
  rw [← finrank_chainComplex_homology_ofNat]
  exact Nat.eq_zero_of_le_zero (hX ▸ (P.chainComplex ℝ).finrank_homology_le_finrank_X (p : ℤ))

theorem eulerChar_pathComplex_eq_sum {V : Type*} (P : PathComplex V) (N : ℕ)
    (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    (P.chainComplex ℝ).eulerChar =
      ∑ p ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ p * (Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℤ) := by
  let S : Finset ℤ := (Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hS : GradedObject.finrankSupport (P.chainComplex ℝ).X ⊆ S := fun i hi ↦ by
    rw [Finset.mem_coe, Finset.mem_map]
    cases i with
    | negSucc k =>
      have := P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k)
      exact absurd Module.finrank_zero_of_subsingleton hi
    | ofNat p =>
      refine ⟨p, Finset.mem_range.mpr ?_, rfl⟩; by_contra hgt
      have := (P.chainComplexXEquiv ℝ p).toEquiv.subsingleton_congr.mpr (hN p (by omega))
      exact hi Module.finrank_zero_of_subsingleton
  rw [(P.chainComplex ℝ).eulerChar_eq_sum_finSet_of_finrankSupport_subset S hS, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ by
    simp only [Function.Embedding.coeFn_mk, ComplexShape.eulerCharSignsDownInt_χ,
      finrank_chainComplex_X_ofNat, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]

/-- Empty `Fin 0` basis of a subsingleton real vector space. -/
noncomputable def basisEmptyOfSubsingleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : Subsingleton E) : Module.Basis (Fin 0) ℝ E :=
  Module.Basis.mk (v := Fin.elim0) linearIndependent_empty_type fun x _ ↦ by
    rw [Subsingleton.elim x 0]; exact zero_mem _

/-- Single-element basis of a `1`-dimensional real vector space spanned by a nonzero vector. -/
noncomputable def unitBasisOfFinrankOne {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h1 : Module.finrank ℝ E = 1) (v : E) (hv : v ≠ 0) :
    Module.Basis (Fin 1) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank (b := fun _ : Fin 1 ↦ v)
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Fin.eq_zero i]; rw [Fin.sum_univ_one] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv) (by simp [h1])

theorem unitBasisOfFinrankOne_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h1 : Module.finrank ℝ E = 1) (v : E) (hv : v ≠ 0) (k : Fin 1) :
    unitBasisOfFinrankOne h1 v hv k = v := by
  rw [unitBasisOfFinrankOne, coe_basisOfLinearIndependentOfCardEqFinrank]

theorem linearIndependent_of_basis_det_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (b : Module.Basis (Fin m) ℝ E) (v : Fin m → E) (hdet : b.det v ≠ 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hmul : (b.toMatrix v).mulVec g = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Module.Basis.toMatrix_apply]
    have h0 : b.repr (∑ j : Fin m, g j • v j) i = 0 := by rw [hg, map_zero, Finsupp.zero_apply]
    rw [map_sum, finsupp_finset_sum_apply] at h0
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm] using h0
  have hunit : IsUnit (b.toMatrix v).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← Module.Basis.det_apply])
  have hg0 : g = 0 := by
    have h := congrArg ((b.toMatrix v)⁻¹.mulVec) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
  exact fun i ↦ congrFun hg0 i

theorem regularBoundary_regBasisElem_one {V : Type*} {u w z : V}
    (huw : u ≠ w) (hwz : w ≠ z) (huz : u ≠ z)
    (γ : RegularPath V 2) (h0 : γ.1 0 = u) (h1 : γ.1 1 = w) (h2 : γ.1 2 = z) :
    regularBoundary ℝ V 1 (regBasisElem ℝ γ) =
      regBasisElem ℝ (RegularPath.pair hwz) - regBasisElem ℝ (RegularPath.pair huz) +
        regBasisElem ℝ (RegularPath.pair huw) := by
  classical
  have hd0 : γ.1.deleteAt (0 : Fin 3) = (RegularPath.pair hwz).1 := funext fun k ↦ by
    fin_cases k <;> simp [Fin.succAbove, h1, h2]
  have hd1 : γ.1.deleteAt (1 : Fin 3) = (RegularPath.pair huz).1 := funext fun k ↦ by
    fin_cases k <;> simp [Fin.succAbove, h0, h2]
  have hd2 : γ.1.deleteAt (2 : Fin 3) = (RegularPath.pair huw).1 := funext fun k ↦ by
    fin_cases k <;> simp [Fin.succAbove, h0, h1]
  rw [regularBoundary_regBasisElem, Fin.sum_univ_three]
  have hr0 : (γ.1.deleteAt (0 : Fin 3)).IsRegular := hd0 ▸ (RegularPath.pair hwz).2
  have hr1 : (γ.1.deleteAt (1 : Fin 3)).IsRegular := hd1 ▸ (RegularPath.pair huz).2
  have hr2 : (γ.1.deleteAt (2 : Fin 3)).IsRegular := hd2 ▸ (RegularPath.pair huw).2
  rw [dite_eq_left_of_eq_true (eq_true hr0), dite_eq_left_of_eq_true (eq_true hr1),
    dite_eq_left_of_eq_true (eq_true hr2),
    show (⟨γ.1.deleteAt 0, hr0⟩ : RegularPath V 1) = RegularPath.pair hwz from Subtype.ext hd0,
    show (⟨γ.1.deleteAt 1, hr1⟩ : RegularPath V 1) = RegularPath.pair huz from Subtype.ext hd1,
    show (⟨γ.1.deleteAt 2, hr2⟩ : RegularPath V 1) = RegularPath.pair huw from Subtype.ext hd2]
  simp [sub_eq_add_neg]

/-- Elementary vertex `0`-chain `e_v` in `Ω_0(G)`. -/
noncomputable def invZeroElem {V : Type*} [Nonempty V] {G : Digraph V}
    (hG : G.IsLoopless) (v : V) : (G.pathComplex hG).invariantSubmodule ℝ 0 :=
  ⟨regBasisElem ℝ (RegularPath.singleton v), by
    rw [PathComplex.invariantSubmodule_zero]
    exact PathComplex.regBasisElem_mem_allowedSubmodule _
      (by simp [Digraph.pathComplex_allowed_zero])⟩

theorem invZeroElem_coe {V : Type*} [Nonempty V] {G : Digraph V}
    (hG : G.IsLoopless) (v : V) :
    (invZeroElem hG v : RegularPathSpace ℝ V 0) = regBasisElem ℝ (RegularPath.singleton v) := by
  rfl

/-- Elementary edge `1`-chain `e_{uv}` in `Ω_1(G)`. -/
noncomputable def invOneElem {V : Type*} [Nonempty V] {G : Digraph V}
    (hG : G.IsLoopless) {u v : V} (h : G.Adj u v) : (G.pathComplex hG).invariantSubmodule ℝ 1 :=
  ⟨regBasisElem ℝ (RegularPath.pair (hG.ne_of_adj h)), by
    rw [PathComplex.invariantSubmodule_one]
    refine PathComplex.regBasisElem_mem_allowedSubmodule _ ?_
    rw [Digraph.mem_pathComplex_allowed_iff]; intro k; fin_cases k
    simpa [RegularPath.pair_coe] using h⟩

theorem invOneElem_coe {V : Type*} [Nonempty V] {G : Digraph V}
    (hG : G.IsLoopless) {u v : V} (h : G.Adj u v) :
    (invOneElem hG h : RegularPathSpace ℝ V 1) =
      regBasisElem ℝ (RegularPath.pair (hG.ne_of_adj h)) := by rfl

theorem invariantBoundary_invOneElem {V : Type*} [Nonempty V] {G : Digraph V}
    (hG : G.IsLoopless) {u v : V} (h : G.Adj u v) :
    (G.pathComplex hG).invariantBoundary ℝ 0 (invOneElem hG h) =
      invZeroElem hG v - invZeroElem hG u := by
  apply Subtype.ext
  rw [PathComplex.invariantBoundary_coe, Submodule.coe_sub, invOneElem_coe, invZeroElem_coe,
    invZeroElem_coe, regularBoundary_regBasisElem_zero]
  congr 1 <;> congr 1 <;> exact RegularPath.ext fun k ↦ by fin_cases k; simp

theorem stdInner_invZeroElem {V : Type*} [DecidableEq V] [Nonempty V] {G : Digraph V}
    (hG : G.IsLoopless) (u v : V) :
    ((G.pathComplex hG).stdInnerStructure 0).inner (invZeroElem hG u) (invZeroElem hG v) =
      if u = v then 1 else 0 := by
  rw [PathComplex.stdInnerStructure_ofNat_inner, invZeroElem_coe, invZeroElem_coe]
  split_ifs with h
  · subst h; exact regStdPairing_regBasisElem_self _
  · exact regStdPairing_regBasisElem_of_ne fun heq ↦ h (RegularPath.singleton_injective heq)

theorem stdInner_invOneElem {V : Type*} [DecidableEq V] [Nonempty V] {G : Digraph V}
    (hG : G.IsLoopless) {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    ((G.pathComplex hG).stdInnerStructure 1).inner (invOneElem hG h₁) (invOneElem hG h₂) =
      if u₁ = u₂ ∧ v₁ = v₂ then 1 else 0 := by
  rw [PathComplex.stdInnerStructure_ofNat_inner, invOneElem_coe, invOneElem_coe]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact regStdPairing_regBasisElem_self _
  · exact regStdPairing_regBasisElem_of_ne fun heq ↦ h
      ⟨by simpa using congrArg (fun γ : RegularPath V 1 ↦ γ.1 0) heq,
       by simpa using congrArg (fun γ : RegularPath V 1 ↦ γ.1 1) heq⟩

/-- Standard orthonormal vertex basis of `Ω_0(G)` on `Fin m`. -/
noncomputable def invZeroBasis {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) : Module.Basis (Fin m) ℝ (((G.pathComplex hG).chainComplex ℝ).X 0) :=
  Module.Basis.mk
    (v := fun v : Fin m ↦ (invZeroElem hG v : ((G.pathComplex hG).chainComplex ℝ).X 0))
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have hg' : (∑ j : Fin m, g j • invZeroElem hG j :
          (G.pathComplex hG).invariantSubmodule ℝ 0) = 0 := hg
      have h0 := congrArg (fun x : (G.pathComplex hG).invariantSubmodule ℝ 0 ↦
        x.1 (RegularPath.singleton i)) hg'
      rw [Submodule.coe_sum, finsupp_finset_sum_apply, Submodule.coe_zero, Finsupp.zero_apply,
        Finset.sum_eq_single i] at h0
      · simpa [invZeroElem_coe] using h0
      · intro j _ hji
        simp [invZeroElem_coe, regBasisElem_of_ne (RegularPath.singleton_injective.ne hji)]
      · exact fun h ↦ absurd (Finset.mem_univ i) h)
    (fun x _ ↦ by
      have hx : (x : (G.pathComplex hG).invariantSubmodule ℝ 0) =
          ∑ v : Fin m, (x : (G.pathComplex hG).invariantSubmodule ℝ 0).1
            (RegularPath.singleton v) • invZeroElem hG v := by
        apply Subtype.ext; ext γ
        rw [Submodule.coe_sum, finsupp_finset_sum_apply, RegularPath.eq_singleton γ,
          Finset.sum_eq_single (γ.1 0)]
        · simp [invZeroElem_coe]
        · intro v _ hv
          simp [invZeroElem_coe, regBasisElem_of_ne (RegularPath.singleton_injective.ne hv)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      change (x : (G.pathComplex hG).invariantSubmodule ℝ 0) ∈ _
      rw [hx]
      exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩))

theorem invZeroBasis_apply {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) (v : Fin m) : invZeroBasis hG v = invZeroElem hG v :=
  Module.Basis.mk_apply _ _ v

theorem orthonormal_invZeroBasis {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) :
    Orthonormal ℝ (fun k : Fin m ↦
      (EquippedTerm.ofChain (invZeroBasis hG k) :
        EquippedTerm (G.pathComplex hG).stdInnerStructure 0)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [inner_ofChain, invZeroBasis_apply, invZeroBasis_apply]; exact stdInner_invZeroElem hG i j

/-- Orthonormal basis of `Ω_1(G)` indexed by an explicit enumeration of the edges of `G`. -/
noncomputable def invOneBasisOfArrows {V : Type*} [Nonempty V]
    {G : Digraph V} (hG : G.IsLoopless) {k : ℕ} (u v : Fin k → V)
    (hadj : ∀ i, G.Adj (u i) (v i)) (hinj : Function.Injective fun i ↦ (u i, v i))
    (hsurj : ∀ a b, G.Adj a b → ∃ i, u i = a ∧ v i = b) :
    Module.Basis (Fin k) ℝ (((G.pathComplex hG).chainComplex ℝ).X 1) :=
  Module.Basis.mk
    (v := fun i : Fin k ↦ (invOneElem hG (hadj i) : ((G.pathComplex hG).chainComplex ℝ).X 1))
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have hg' : (∑ j : Fin k, g j • invOneElem hG (hadj j) :
          (G.pathComplex hG).invariantSubmodule ℝ 1) = 0 := hg
      have h0 := congrArg (fun x : (G.pathComplex hG).invariantSubmodule ℝ 1 ↦
        x.1 (RegularPath.pair (hG.ne_of_adj (hadj i)))) hg'
      rw [Submodule.coe_sum, finsupp_finset_sum_apply, Submodule.coe_zero, Finsupp.zero_apply,
        Finset.sum_eq_single i] at h0
      · simpa [invOneElem_coe] using h0
      · intro j _ hji
        have hne : RegularPath.pair (hG.ne_of_adj (hadj j)) ≠
            RegularPath.pair (hG.ne_of_adj (hadj i)) := fun heq ↦ hji <| hinj <| Prod.ext
          (by simpa using congrArg (fun γ : RegularPath V 1 ↦ γ.1 0) heq)
          (by simpa using congrArg (fun γ : RegularPath V 1 ↦ γ.1 1) heq)
        simp [invOneElem_coe, regBasisElem_of_ne hne]
      · exact fun h ↦ absurd (Finset.mem_univ i) h)
    (fun x _ ↦ by
      have hx : (x : (G.pathComplex hG).invariantSubmodule ℝ 1) =
          ∑ i : Fin k, (x : (G.pathComplex hG).invariantSubmodule ℝ 1).1
            (RegularPath.pair (hG.ne_of_adj (hadj i))) • invOneElem hG (hadj i) := by
        apply Subtype.ext; ext γ; rw [Submodule.coe_sum, finsupp_finset_sum_apply]
        by_cases hγ : γ ∈ (G.pathComplex hG).allowed 1
        · obtain ⟨i, hui, hvi⟩ := hsurj (γ.1 0) (γ.1 1)
            (by simpa using (Digraph.mem_pathComplex_allowed_iff (G := G) (hG := hG)).mp hγ 0)
          have hγi : RegularPath.pair (hG.ne_of_adj (hadj i)) = γ :=
            RegularPath.ext fun t ↦ by fin_cases t <;> simp [hui, hvi]
          rw [Finset.sum_eq_single i]
          · simp [invOneElem_coe, hγi]
          · intro j _ hji
            have hne : RegularPath.pair (hG.ne_of_adj (hadj j)) ≠ γ := fun heq ↦ hji <| hinj <| by
              have h0 : u j = γ.1 0 := by simpa using congrArg (fun α : RegularPath V 1 ↦ α.1 0) heq
              have h1 : v j = γ.1 1 := by simpa using congrArg (fun α : RegularPath V 1 ↦ α.1 1) heq
              exact Prod.ext (h0.trans hui.symm) (h1.trans hvi.symm)
            simp [invOneElem_coe, regBasisElem_of_ne hne]
          · exact fun h ↦ absurd (Finset.mem_univ i) h
        · rw [(PathComplex.mem_allowedSubmodule_iff _).mp
            (((G.pathComplex hG).invariantSubmodule_one ℝ) ▸
              (x : (G.pathComplex hG).invariantSubmodule ℝ 1).2) γ hγ]
          symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : RegularPath.pair (hG.ne_of_adj (hadj j)) ≠ γ := fun heq ↦ hγ <| heq ▸ by
            rw [Digraph.mem_pathComplex_allowed_iff]; intro t; fin_cases t; simpa using hadj j
          simp [invOneElem_coe, regBasisElem_of_ne hne]
      change (x : (G.pathComplex hG).invariantSubmodule ℝ 1) ∈ _
      rw [hx]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem invOneBasisOfArrows_apply {V : Type*} [Nonempty V]
    {G : Digraph V} (hG : G.IsLoopless) {k : ℕ} {u v : Fin k → V}
    (hadj : ∀ i, G.Adj (u i) (v i)) (hinj : Function.Injective fun i ↦ (u i, v i))
    (hsurj : ∀ a b, G.Adj a b → ∃ i, u i = a ∧ v i = b) (i : Fin k) :
    invOneBasisOfArrows hG u v hadj hinj hsurj i = invOneElem hG (hadj i) :=
  Module.Basis.mk_apply _ _ i

theorem orthonormal_invOneBasisOfArrows {V : Type*} [Nonempty V]
    {G : Digraph V} (hG : G.IsLoopless) {k : ℕ} {u v : Fin k → V}
    (hadj : ∀ i, G.Adj (u i) (v i)) (hinj : Function.Injective fun i ↦ (u i, v i))
    (hsurj : ∀ a b, G.Adj a b → ∃ i, u i = a ∧ v i = b) :
    Orthonormal ℝ (fun i : Fin k ↦
      (EquippedTerm.ofChain (invOneBasisOfArrows hG u v hadj hinj hsurj i) :
        EquippedTerm (G.pathComplex hG).stdInnerStructure 1)) := by
  classical
  rw [orthonormal_iff_ite]; intro i j
  rw [inner_ofChain, invOneBasisOfArrows_apply, invOneBasisOfArrows_apply, stdInner_invOneElem]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_right_iff.mpr fun h ↦ absurd (hinj (Prod.ext h.1 h.2)) hij]

theorem boundary_invOneBasisOfArrows {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) {k : ℕ} {u v : Fin k → Fin m}
    (hadj : ∀ i, G.Adj (u i) (v i)) (hinj : Function.Injective fun i ↦ (u i, v i))
    (hsurj : ∀ a b, G.Adj a b → ∃ i, u i = a ∧ v i = b) (i : Fin k) :
    (((G.pathComplex hG).chainComplex ℝ).d 1 0).hom
        (invOneBasisOfArrows hG u v hadj hinj hsurj i) =
      invZeroBasis hG (v i) - invZeroBasis hG (u i) := by
  have hd : (((G.pathComplex hG).chainComplex ℝ).d 1 0).hom
      (invOneBasisOfArrows hG u v hadj hinj hsurj i) =
      (G.pathComplex hG).invariantBoundary ℝ 0 (invOneBasisOfArrows hG u v hadj hinj hsurj i) :=
    congrArg (fun f ↦ f.hom (invOneBasisOfArrows hG u v hadj hinj hsurj i))
      ((G.pathComplex hG).chainComplex_d_succ ℝ 0)
  rw [hd, invOneBasisOfArrows_apply, invariantBoundary_invOneElem, invZeroBasis_apply,
    invZeroBasis_apply]; rfl

/-- Normalized constant `0`-chain `(1 / √m) ∑_v e_v` on an `m`-vertex digraph. -/
noncomputable def constZeroChain {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) : ((G.pathComplex hG).chainComplex ℝ).X 0 :=
  (Real.sqrt m)⁻¹ • ∑ v : Fin m, invZeroBasis hG v

theorem constZeroChain_inner_self {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) :
    ((G.pathComplex hG).stdInnerStructure 0).inner (constZeroChain hG) (constZeroChain hG) = 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [← inner_ofChain]
  have h1 : (EquippedTerm.ofChain (constZeroChain hG) :
      EquippedTerm (G.pathComplex hG).stdInnerStructure 0) =
      (Real.sqrt m)⁻¹ • ∑ v : Fin m, EquippedTerm.ofChain (invZeroBasis hG v) := by
    rw [constZeroChain, ofChain_smul]; congr 1
    exact map_sum (toEquippedLinearEquiv (G.pathComplex hG).stdInnerStructure 0) _ _
  rw [h1, real_inner_smul_left, real_inner_smul_right, sum_inner]
  have hsum : (∑ x : Fin m, ⟪(EquippedTerm.ofChain (invZeroBasis hG x) :
      EquippedTerm (G.pathComplex hG).stdInnerStructure 0),
      ∑ y : Fin m, EquippedTerm.ofChain (invZeroBasis hG y)⟫_ℝ) = (m : ℝ) := by
    trans ∑ _x : Fin m, (1 : ℝ)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single x]
      · rw [inner_ofChain, invZeroBasis_apply, stdInner_invZeroElem]; simp
      · intro y _ hyx
        rw [inner_ofChain, invZeroBasis_apply, invZeroBasis_apply, stdInner_invZeroElem,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hyx]
      · exact fun h ↦ absurd (Finset.mem_univ x) h
    · simp
  rw [hsum]; have hsq := Real.mul_self_sqrt hm.le
  field_simp [(Real.sqrt_pos.mpr hm).ne']; linarith

theorem constZeroChain_mem_harmonicSubspace {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) :
    constZeroChain hG ∈ harmonicSubspace ((G.pathComplex hG).chainComplex ℝ)
      (G.pathComplex hG).stdInnerStructure 0 := by
  rw [mem_harmonicSubspace_iff_mem_cycles_and_ortho]
  refine ⟨by
    rw [mem_cyclesSubspace_iff, boundaryMap_apply]
    exact @Subsingleton.elim _
      ((G.pathComplex hG).subsingleton_chainComplex_X_of_lt_zero ℝ (by decide)) _ _, ?_⟩
  intro b hb; obtain ⟨w, rfl⟩ := mem_boundariesSubspace_iff.mp hb
  let w' : (G.pathComplex hG).invariantSubmodule ℝ 1 := w
  let cz : (G.pathComplex hG).invariantSubmodule ℝ 0 := constZeroChain hG
  have hd : (((G.pathComplex hG).chainComplex ℝ).d (0 + 1) 0).hom w =
      ((G.pathComplex hG).invariantBoundary ℝ 0 w' : ((G.pathComplex hG).chainComplex ℝ).X 0) :=
    congrArg (fun f ↦ f.hom w) ((G.pathComplex hG).chainComplex_d_succ ℝ 0)
  rw [hd]
  change ((G.pathComplex hG).stdInnerStructure ((0 : ℕ) : ℤ)).inner
    (cz : ((G.pathComplex hG).chainComplex ℝ).X (0 : ℕ))
    ((G.pathComplex hG).invariantBoundary ℝ 0 w' :
      ((G.pathComplex hG).chainComplex ℝ).X (0 : ℕ)) = 0
  rw [PathComplex.stdInnerStructure_ofNat_inner, PathComplex.invariantBoundary_coe]
  have hcz : (cz : RegularPathSpace ℝ (Fin m) 0) =
      (Real.sqrt m)⁻¹ • ∑ v : Fin m, regBasisElem ℝ (RegularPath.singleton v) := by
    have hsum : (cz : (G.pathComplex hG).invariantSubmodule ℝ 0) =
        (Real.sqrt m)⁻¹ • ∑ v : Fin m, invZeroElem hG v := by
      simp only [cz, constZeroChain, invZeroBasis_apply]; rfl
    rw [hsum, Submodule.coe_smul_of_tower, Submodule.coe_sum]; rfl
  rw [hcz, map_smul, LinearMap.smul_apply, smul_eq_mul]
  suffices h0 : regStdPairing ℝ (Fin m) 0
      (∑ v : Fin m, regBasisElem ℝ (RegularPath.singleton v))
      (regularBoundary ℝ (Fin m) 0 w'.1) = 0 by rw [h0, mul_zero]
  induction w'.1 using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single γ c =>
    have hs : Finsupp.single γ c = c • regBasisElem ℝ γ := by ext; simp [regBasisElem_def]
    rw [hs, map_smul, map_smul, smul_eq_mul, regularBoundary_regBasisElem_zero, map_sub]
    have heval : ∀ δ : RegularPath (Fin m) 0, regStdPairing ℝ (Fin m) 0
        (∑ v : Fin m, regBasisElem ℝ (RegularPath.singleton v)) (regBasisElem ℝ δ) = 1 :=
      fun δ ↦ by
        rw [map_sum, LinearMap.sum_apply, RegularPath.eq_singleton δ,
          Finset.sum_eq_single (δ.1 0)]
        · exact regStdPairing_regBasisElem_self _
        · intro v _ hv
          exact regStdPairing_regBasisElem_of_ne (RegularPath.singleton_injective.ne hv)
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [heval, heval, sub_self, mul_zero]

theorem invariantSubmodule_eq_bot_of_unique_midpoint {V : Type*} [Finite V]
    [Nonempty V] {G : Digraph V} (hG : G.IsLoopless)
    (hmid : ∀ u w z : V, G.Adj u w → G.Adj w z →
      u ≠ z ∧ ¬ G.Adj u z ∧ ∀ x : V, G.Adj u x → G.Adj x z → x = w)
    {p : ℕ} (hp : 2 ≤ p) : (G.pathComplex hG).invariantSubmodule ℝ p = ⊥ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 2 := ⟨p - 2, by omega⟩
  let P := G.pathComplex hG
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
  rcases (PathComplex.mem_invariantSubmodule_succ P).mp hv with ⟨hv_all, hdv_all⟩
  ext γ; simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hγ : γ ∈ P.allowed (q + 2)
  swap; · exact (PathComplex.mem_allowedSubmodule_iff P).mp hv_all γ hγ
  have hγ_adj := (Digraph.mem_pathComplex_allowed_iff (G := G) (hG := hG)).mp hγ
  obtain ⟨h02_ne, h02_nadj, huniq⟩ := hmid (γ.1 0) (γ.1 1) (γ.1 2)
    (by simpa using hγ_adj (0 : Fin (q + 2))) (by simpa using hγ_adj (1 : Fin (q + 2)))
  let α : ElementaryPath V (q + 1) := γ.1.deleteAt (1 : Fin (q + 3))
  have hα0 : α 0 = γ.1 0 := by simp [α]
  have hα1 : α 1 = γ.1 2 := by simp only [α, ElementaryPath.deleteAt_apply]; congr 1
  have hα_reg : α.IsRegular := by
    rw [ElementaryPath.isRegular_iff]; intro k
    by_cases hk0 : k.1 = 0
    · have hk : k = 0 := Fin.ext hk0; subst hk; simpa [hα0, hα1] using h02_ne
    · have h1 : (1 : Fin (q + 3)).succAbove k.castSucc = k.succ.castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega)), Fin.succ_castSucc]
      have h2 : (1 : Fin (q + 3)).succAbove k.succ = k.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))
      simp only [α, ElementaryPath.deleteAt_apply, h1, h2]
      exact (ElementaryPath.isRegular_iff.mp γ.2) k.succ
  let αr : RegularPath V (q + 1) := ⟨α, hα_reg⟩
  have hα_not : αr ∉ P.allowed (q + 1) := by
    rw [Digraph.mem_pathComplex_allowed_iff]; intro h
    have h0 : G.Adj (α 0) (α 1) := h (0 : Fin (q + 1)); rw [hα0, hα1] at h0; exact h02_nadj h0
  have hdv0 : regularBoundary ℝ V (q + 1) v αr = 0 :=
    (PathComplex.mem_allowedSubmodule_iff P).mp hdv_all αr hα_not
  rw [regularBoundary_apply_fintype] at hdv0
  have hterm0 : ∀ (x : V) (k : Fin (q + 3)), (x ≠ γ.1 1 ∨ k ≠ 1) →
      (if h : (α.insertAt k x).IsRegular then
        (-1 : ℝ) ^ (k : ℕ) * v ⟨α.insertAt k x, h⟩ else 0) = 0 := fun x k hxk ↦ by
    split_ifs with hreg
    · suffices hna : (⟨α.insertAt k x, hreg⟩ : RegularPath V (q + 2)) ∉ P.allowed (q + 2) by
        rw [(PathComplex.mem_allowedSubmodule_iff P).mp hv_all _ hna, mul_zero]
      intro hall; have hall_adj := (Digraph.mem_pathComplex_allowed_iff (G := G) (hG := hG)).mp hall
      by_cases hk0 : k.1 = 0
      · have hk : k = 0 := Fin.ext hk0; subst hk
        have h1 : G.Adj (α.insertAt 0 x (1 : Fin (q + 2)).castSucc)
            (α.insertAt 0 x (1 : Fin (q + 2)).succ) := hall_adj (1 : Fin (q + 2))
        rw [show (1 : Fin (q + 2)).castSucc = (0 : Fin (q + 3)).succAbove 0 from by
              ext; simp [Fin.succAbove],
            show (1 : Fin (q + 2)).succ = (0 : Fin (q + 3)).succAbove 1 from by
              ext; simp [Fin.succAbove],
            ElementaryPath.insertAt_succAbove, ElementaryPath.insertAt_succAbove, hα0, hα1] at h1
        exact h02_nadj h1
      · by_cases hk1 : k.1 = 1
        · have hk : k = 1 := Fin.ext hk1; subst hk
          have ha0 : G.Adj (α.insertAt 1 x (0 : Fin (q + 2)).castSucc)
              (α.insertAt 1 x (0 : Fin (q + 2)).succ) := hall_adj (0 : Fin (q + 2))
          have ha1 : G.Adj (α.insertAt 1 x (1 : Fin (q + 2)).castSucc)
              (α.insertAt 1 x (1 : Fin (q + 2)).succ) := hall_adj (1 : Fin (q + 2))
          rw [show (0 : Fin (q + 2)).castSucc = (1 : Fin (q + 3)).succAbove 0 from by
                ext; simp [Fin.succAbove],
              show (0 : Fin (q + 2)).succ = (1 : Fin (q + 3)) from by ext; simp,
              ElementaryPath.insertAt_succAbove, ElementaryPath.insertAt_self, hα0] at ha0
          rw [show (1 : Fin (q + 2)).castSucc = (1 : Fin (q + 3)) from by ext; simp,
              show (1 : Fin (q + 2)).succ = (1 : Fin (q + 3)).succAbove 1 from by
                ext; simp [Fin.succAbove],
              ElementaryPath.insertAt_self, ElementaryPath.insertAt_succAbove, hα1] at ha1
          exact (hxk.resolve_right (not_not.mpr rfl)) (huniq x ha0 ha1)
        · have ha0 : G.Adj (α.insertAt k x (0 : Fin (q + 2)).castSucc)
              (α.insertAt k x (0 : Fin (q + 2)).succ) := hall_adj (0 : Fin (q + 2))
          have hs0 : (0 : Fin (q + 2)).castSucc = k.succAbove 0 :=
            (Fin.succAbove_of_castSucc_lt k 0
              (Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_zero]; omega))).symm
          have hs1 : (0 : Fin (q + 2)).succ = k.succAbove 1 :=
            (Fin.succAbove_of_castSucc_lt k 1
              (Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_one]; omega))).symm
          rw [hs0, hs1, ElementaryPath.insertAt_succAbove, ElementaryPath.insertAt_succAbove,
            hα0, hα1] at ha0; exact h02_nadj ha0
    · rfl
  rw [Finset.sum_eq_single (γ.1 1)] at hdv0
  · rw [Finset.sum_eq_single (1 : Fin (q + 3))] at hdv0
    · have hins := ElementaryPath.insertAt_deleteAt_self (1 : Fin (q + 3)) γ.1
      have hreg1 : (α.insertAt (1 : Fin (q + 3)) (γ.1 1)).IsRegular := hins.symm ▸ γ.2
      rw [dite_eq_left_of_eq_true (eq_true hreg1),
        show (⟨α.insertAt (1 : Fin (q + 3)) (γ.1 1), hreg1⟩ : RegularPath V (q + 2)) = γ from
          Subtype.ext hins] at hdv0
      simpa using hdv0
    · exact fun k _ hk ↦ hterm0 (γ.1 1) k (Or.inr hk)
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun x _ hx ↦ Finset.sum_eq_zero fun k _ ↦ hterm0 x k (Or.inl hx)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem pathStdReidemeisterTorsion_of_le_two {V : Type*} [Finite V] (P : PathComplex V)
    (h3 : ∀ p ≥ 3, Subsingleton (P.invariantSubmodule ℝ p))
    (hH2 : Module.finrank ℝ (P.pathHomology ℝ 2) = 0) {n₀ n₁ n₂ m₀ m₁ r₀ r₁ : ℕ}
    (h0 : n₀ = r₀ + m₀) (h1 : n₁ = r₁ + m₁ + r₀) (h2 : n₂ = r₁)
    (ω₀ : Module.Basis (Fin n₀) ℝ ((P.chainComplex ℝ).X 0))
    (ω₁ : Module.Basis (Fin n₁) ℝ ((P.chainComplex ℝ).X 1))
    (ω₂ : Module.Basis (Fin n₂) ℝ ((P.chainComplex ℝ).X 2))
    (hω₀ : Orthonormal ℝ fun k ↦ (EquippedTerm.ofChain (ω₀ k) : EquippedTerm P.stdInnerStructure 0))
    (hω₁ : Orthonormal ℝ fun k ↦ (EquippedTerm.ofChain (ω₁ k) : EquippedTerm P.stdInnerStructure 1))
    (hω₂ : Orthonormal ℝ fun k ↦ (EquippedTerm.ofChain (ω₂ k) : EquippedTerm P.stdInnerStructure 2))
    (harm₀ : Module.Basis (Fin m₀) ℝ (harmonicSubspace (P.chainComplex ℝ) P.stdInnerStructure 0))
    (harm₁ : Module.Basis (Fin m₁) ℝ (harmonicSubspace (P.chainComplex ℝ) P.stdInnerStructure 1))
    (hharm₀ : Orthonormal ℝ fun k ↦ (EquippedTerm.ofChain (harm₀ k).1 :
      EquippedTerm P.stdInnerStructure 0))
    (hharm₁ : Orthonormal ℝ fun k ↦ (EquippedTerm.ofChain (harm₁ k).1 :
      EquippedTerm P.stdInnerStructure 1))
    (b₀ : Module.Basis (Fin r₀) ℝ (LinearMap.range ((P.chainComplex ℝ).d 1 0).hom))
    (b₁ : Module.Basis (Fin r₁) ℝ (LinearMap.range ((P.chainComplex ℝ).d 2 1).hom))
    (s₀ : Fin r₀ → (P.chainComplex ℝ).X 1) (hs₀ : ∀ k, ((P.chainComplex ℝ).d 1 0).hom (s₀ k) = b₀ k)
    (s₁ : Fin r₁ → (P.chainComplex ℝ).X 2)
    (hs₁ : ∀ k, ((P.chainComplex ℝ).d 2 1).hom (s₁ k) = b₁ k) :
    pathStdReidemeisterTorsion P =
      |ω₀.det (Fin.append (fun k ↦ (b₀ k : (P.chainComplex ℝ).X 0)) (fun k ↦ (harm₀ k).1) ∘
          Fin.cast h0)| *
      |ω₁.det (Fin.append (Fin.append (fun k ↦ (b₁ k : (P.chainComplex ℝ).X 1))
          (fun k ↦ (harm₁ k).1)) s₀ ∘ Fin.cast h1)|⁻¹ *
      |ω₂.det (s₁ ∘ Fin.cast h2)| := by
  let C := P.chainComplex ℝ; let ι := P.stdInnerStructure
  have hP : P.HasBoundedInvariant ℝ := (P.hasBoundedInvariant_iff ℝ).mpr ⟨2, fun p hp ↦ h3 p hp⟩
  have hsubX : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → i ≠ 2 → Subsingleton (C.X i) := fun i hi0 hi1 hi2 ↦ by
    cases i with
    | negSucc k => exact P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k)
    | ofNat p => rw [Int.ofNat_eq_natCast] at hi0 hi1 hi2 ⊢; exact h3 p (by omega)
  have hsubH : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → Subsingleton (harmonicSubspace C ι i) := fun i hi0 hi1 ↦
    finrank_zero_iff.mp <| by
      rw [finrank_harmonicSubspace]
      cases i with
      | negSucc k =>
        have := P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k)
        exact Nat.eq_zero_of_le_zero ((Module.finrank_zero_of_subsingleton :
          Module.finrank ℝ (C.X (Int.negSucc k)) = 0) ▸ C.finrank_homology_le_finrank_X _)
      | ofNat p =>
        rw [Int.ofNat_eq_natCast] at hi0 hi1 ⊢; rw [finrank_chainComplex_homology_ofNat]
        by_cases hp2 : p = 2
        · subst hp2; exact hH2
        · exact finrank_pathHomology_eq_zero_of_subsingleton (h3 p (by omega))
  have hsubB : ∀ j : ℤ, j ≠ 0 → j ≠ 1 → Subsingleton (LinearMap.range (C.d (j + 1) j).hom) :=
      fun j hj0 hj1 ↦ ⟨fun x y ↦ Subtype.ext <| by
    obtain ⟨u, hu⟩ := x.2; obtain ⟨v, hv⟩ := y.2
    by_cases hj : j < 0
    · exact @Subsingleton.elim _ (P.subsingleton_chainComplex_X_of_lt_zero ℝ hj) x.1 y.1
    · have := hsubX (j + 1) (by omega) (by omega) (by omega)
      rw [← hu, ← hv, Subsingleton.elim u v]⟩
  let n : ℤ → ℕ | (0 : ℤ) => n₀ | (1 : ℤ) => n₁ | (2 : ℤ) => n₂ | _ => 0
  let m : ℤ → ℕ | (0 : ℤ) => m₀ | (1 : ℤ) => m₁ | _ => 0
  let r : ℤ → ℕ | (0 : ℤ) => r₀ | (1 : ℤ) => r₁ | _ => 0
  let ω : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i)
    | (0 : ℤ) => ω₀ | (1 : ℤ) => ω₁ | (2 : ℤ) => ω₂
    | Int.ofNat (k + 3) => basisEmptyOfSubsingleton (h3 (k + 3) (by omega))
    | Int.negSucc k => basisEmptyOfSubsingleton
        (P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k))
  let harm : ∀ i, Module.Basis (Fin (m i)) ℝ (harmonicSubspace C ι i)
    | (0 : ℤ) => harm₀ | (1 : ℤ) => harm₁
    | Int.ofNat (k + 2) => basisEmptyOfSubsingleton (hsubH ((k + 2 : ℕ) : ℤ) (by omega) (by omega))
    | Int.negSucc k => basisEmptyOfSubsingleton (hsubH (Int.negSucc k) (by omega) (by omega))
  let b : ∀ j, Module.Basis (Fin (r j)) ℝ (LinearMap.range (C.d (j + 1) j).hom)
    | (0 : ℤ) => b₀ | (1 : ℤ) => b₁
    | Int.ofNat (k + 2) => basisEmptyOfSubsingleton (hsubB ((k + 2 : ℕ) : ℤ) (by omega) (by omega))
    | Int.negSucc k => basisEmptyOfSubsingleton (hsubB (Int.negSucc k) (by omega) (by omega))
  let s : ∀ j, Fin (r j) → C.X (j + 1)
    | (0 : ℤ) => s₀ | (1 : ℤ) => s₁ | Int.ofNat (_ + 2) => Fin.elim0 | Int.negSucc _ => Fin.elim0
  have hs : ∀ j k, (C.d (j + 1) j).hom (s j k) = b j k := fun j ↦ match j with
    | (0 : ℤ) => hs₀ | (1 : ℤ) => hs₁
    | Int.ofNat (_ + 2) => fun k ↦ Fin.elim0 k | Int.negSucc _ => fun k ↦ Fin.elim0 k
  have hω : IsOrthonormalChainBasis C ι ω := by
    rw [isOrthonormalChainBasis_iff]; intro i
    match i with
    | (0 : ℤ) => exact hω₀ | (1 : ℤ) => exact hω₁ | (2 : ℤ) => exact hω₂
    | Int.ofNat (_ + 3) => rw [orthonormal_iff_ite]; exact fun a ↦ Fin.elim0 a
    | Int.negSucc _ => rw [orthonormal_iff_ite]; exact fun a ↦ Fin.elim0 a
  have hharm : ∀ i, Orthonormal ℝ
      (fun k ↦ (EquippedTerm.ofChain (harm i k).1 : EquippedTerm ι i)) := fun i ↦ match i with
    | (0 : ℤ) => hharm₀ | (1 : ℤ) => hharm₁
    | Int.ofNat (_ + 2) => by rw [orthonormal_iff_ite]; exact fun a ↦ Fin.elim0 a
    | Int.negSucc _ => by rw [orthonormal_iff_ite]; exact fun a ↦ Fin.elim0 a
  let h : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i) :=
    fun i ↦ (harm i).map (harmonicHomologyEquiv C ι i)
  have hh : IsOrthonormalHomologyBasis C ι h := by
    rw [isOrthonormalHomologyBasis_iff]; intro i
    convert hharm i using 1
    ext k; simp only [h, Module.Basis.map_apply, LinearEquiv.symm_apply_apply]
  let y : ∀ i, Fin (m i) → C.cycles i := fun i k ↦ harmonicToCycles C ι i (harm i k)
  have hy : ∀ i k, C.homologyπ i (y i k) = h i k := fun i k ↦ by
    simp [y, h, Module.Basis.map_apply, harmonicHomologyEquiv_apply]
  have hS : ∀ j : ℤ, j ∉ ({-1, 0, 1} : Finset ℤ) → n (j + 1) = 0 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    cases h1' : j + 1 with
    | negSucc _ => rfl
    | ofNat p => rw [Int.ofNat_eq_natCast] at h1'; match p with | 0 | 1 | 2 => omega | _ + 3 => rfl
  let B : ℤ → ℝ := fun j ↦
    C.torsionBracketWithHomology ω (b (j + 1)) (h (j + 1)) (y (j + 1)) (hy (j + 1))
      (b j) (s j) (hs j)
  have hBne : ∀ j : ℤ, |B j| ≠ 0 := fun j ↦
    abs_ne_zero.mpr (C.torsionBracketWithHomology_ne_zero ω (b (j + 1)) (h (j + 1))
      (y (j + 1)) (hy (j + 1)) (b j) (s j) (hs j))
  have hBdet : ∀ (j : ℤ) (hn : n (j + 1) = r (j + 1) + m (j + 1) + r j),
      B j = (ω (j + 1)).det (Fin.append (Fin.append (fun k ↦ (b (j + 1) k : C.X (j + 1)))
        (fun k ↦ C.iCycles (j + 1) (y (j + 1) k))) (s j) ∘ Fin.cast hn) := fun j hn ↦
    HomologicalComplex.torsionBracketWithHomology_eq_det_append ω (b (j + 1)) (h (j + 1))
      (y (j + 1)) (hy (j + 1)) (b j) (s j) (hs j) hn
  have hlog : Real.log (pathStdReidemeisterTorsion P) =
      ∑ j ∈ ({-1, 0, 1} : Finset ℤ), (-1 : ℝ) ^ (j + 1) * Real.log |B j| := by
    rw [pathStdReidemeisterTorsion_def, ← metricReidemeisterTorsion_eq_of_orthonormal C ι ω h hω hh]
    exact log_reidemeisterTorsion_eq_sum C ω h {-1, 0, 1} hS b y hy s hs
  have hbr0 : B (-1) =
      ω₀.det (Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ (harm₀ k).1) ∘ Fin.cast h0) := by
    rw [hBdet (-1) (by change n₀ = r₀ + m₀ + 0; omega)]; refine congrArg ω₀.det (funext fun k ↦ ?_)
    change Fin.append (Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ C.iCycles 0 (y 0 k)))
      Fin.elim0 (Fin.cast (by omega : n₀ = r₀ + m₀ + 0) k) = _
    rw [show Fin.cast (by omega : n₀ = r₀ + m₀ + 0) k = Fin.castAdd 0 (Fin.cast h0 k) from
      Fin.ext rfl, Fin.append_left]
    simp only [Function.comp_apply, y, iCycles_harmonicToCycles]; rfl
  have hbr1 : B 0 =
      ω₁.det (Fin.append (Fin.append (fun k ↦ (b₁ k : C.X 1)) (fun k ↦ (harm₁ k).1)) s₀ ∘
        Fin.cast h1) := by
    rw [hBdet 0 h1]; refine congrArg ω₁.det (funext fun k ↦ ?_)
    change Fin.append (Fin.append (fun k ↦ (b₁ k : C.X 1)) (fun k ↦ C.iCycles 1 (y 1 k)))
      s₀ (Fin.cast h1 k) = _
    simp only [Function.comp_apply, y, iCycles_harmonicToCycles]; rfl
  have hbr2 : B 1 = ω₂.det (s₁ ∘ Fin.cast h2) := by
    rw [hBdet 1 (by change n₂ = 0 + 0 + r₁; omega)]; refine congrArg ω₂.det (funext fun k ↦ ?_)
    change Fin.append (Fin.append (fun k ↦ (b 2 k : C.X 2)) (fun k ↦ C.iCycles 2 (y 2 k)))
      s₁ (Fin.cast (by omega : n₂ = 0 + 0 + r₁) k) = s₁ (Fin.cast h2 k)
    rw [show Fin.cast (by omega : n₂ = 0 + 0 + r₁) k = Fin.natAdd (0 + 0) (Fin.cast h2 k) from by
      ext; simp]
    exact Fin.append_right _ s₁ (Fin.cast h2 k)
  have hne0 := hBne (-1); have hne1 := hBne 0; have hne2 := hBne 1
  have hrhs_pos : 0 < |B (-1)| * |B 0|⁻¹ * |B 1| :=
    mul_pos (mul_pos (lt_of_le_of_ne (abs_nonneg _) hne0.symm)
      (inv_pos.mpr (lt_of_le_of_ne (abs_nonneg _) hne1.symm)))
      (lt_of_le_of_ne (abs_nonneg _) hne2.symm)
  rw [← hbr0, ← hbr1, ← hbr2, ← Real.exp_log (pathStdReidemeisterTorsion_pos hP),
    ← Real.exp_log hrhs_pos]
  congr 1
  rw [hlog, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Real.log_mul (mul_ne_zero hne0 (inv_ne_zero hne1)) hne2,
    Real.log_mul hne0 (inv_ne_zero hne1), Real.log_inv]
  norm_num; ring

private theorem abs_det_lineMatrix {m : ℕ} [NeZero m] (σ : Fin (m - 1) → ℝ)
    (hσ : ∀ j, |σ j| = 1) :
    |(Matrix.of fun i j : Fin m ↦
        if h : j.1 < m - 1 then
          if i.1 = j.1 then -σ ⟨j.1, h⟩ else if i.1 = j.1 + 1 then σ ⟨j.1, h⟩ else 0
        else (Real.sqrt m)⁻¹).det| = Real.sqrt m := by
  have hm_pos : 0 < m := NeZero.pos m; have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    if h : j.1 < m - 1 then
      if i.1 = j.1 then -σ ⟨j.1, h⟩ else if i.1 = j.1 + 1 then σ ⟨j.1, h⟩ else 0
    else (Real.sqrt m)⁻¹
  let L : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ if j.1 ≤ i.1 then 1 else 0
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun i j (hij : i.1 < j.1) ↦ by
      simp only [L, Matrix.of_apply, ite_eq_right_iff]; omega]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  have hLM_apply : ∀ i j : Fin m, (L * M) i j =
      if h : j.1 < m - 1 then if i.1 = j.1 then -σ ⟨j.1, h⟩ else 0
      else ((i.1 + 1 : ℕ) : ℝ) * (Real.sqrt m)⁻¹ := fun i j ↦ by
    rw [Matrix.mul_apply]; by_cases hj : j.1 < m - 1
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      let j1 : Fin m := ⟨j.1 + 1, by omega⟩
      have hne : j ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega
      have hsum : (∑ k : Fin m, L i k * M k j) = L i j * M j j + L i j1 * M j1 j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({j, j1} : Finset (Fin m))),
          Finset.sum_pair hne]
        intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : k.1 ≠ j.1 := fun h ↦ hk.1 (Fin.ext h)
        have h2 : k.1 ≠ j.1 + 1 := fun h ↦ hk.2 (Fin.ext h); simp [M, hj, h1, h2]
      rw [hsum, show M j j = -σ ⟨j.1, hj⟩ by simp [M, hj],
        show M j1 j = σ ⟨j.1, hj⟩ by simp [M, hj, j1]]
      split_ifs with hij
      · rw [show L i j = 1 by simp only [L, Matrix.of_apply, ite_eq_left_iff]; omega,
          show L i j1 = 0 by simp only [L, Matrix.of_apply, j1, ite_eq_right_iff]; omega]; ring
      · by_cases hlt : j.1 < i.1
        · rw [show L i j = 1 by simp only [L, Matrix.of_apply, ite_eq_left_iff]; omega,
            show L i j1 = 1 by simp only [L, Matrix.of_apply, j1, ite_eq_left_iff]; omega]; ring
        · rw [show L i j = 0 by simp only [L, Matrix.of_apply, ite_eq_right_iff]; omega,
            show L i j1 = 0 by simp only [L, Matrix.of_apply, j1, ite_eq_right_iff]; omega]; ring
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      simp_rw [show ∀ k : Fin m, M k j = (Real.sqrt m)⁻¹ from fun k ↦ by simp [M, hj],
        L, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      rw [show Finset.univ.filter (fun k : Fin m ↦ k.1 ≤ i.1) = Finset.Iic i by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
          Fin.le_def], Fin.card_Iic]
  have hLM_tri : (L * M).BlockTriangular id := fun i j (hlt : j.1 < i.1) ↦ by
    rw [hLM_apply, dite_eq_left_of_eq_true (eq_true (by omega)), ite_eq_right_iff.mpr (by omega)]
  rw [show M.det = (L * M).det by rw [Matrix.det_mul, hL_det, one_mul],
    Matrix.det_of_isUpperTriangular hLM_tri, Finset.abs_prod]
  let last : Fin m := ⟨m - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast : |(L * M) last last| = Real.sqrt m := by
    rw [hLM_apply, dite_eq_right_of_eq_false (eq_false (by dsimp [last]; omega)),
      show last.1 + 1 = m by dsimp [last]; omega,
      abs_of_pos (mul_pos hm_rpos (inv_pos.mpr (Real.sqrt_pos.mpr hm_rpos)))]
    have hsq := Real.mul_self_sqrt hm_rpos.le
    field_simp [(Real.sqrt_pos.mpr hm_rpos).ne']; linarith
  have herase : ∏ i ∈ Finset.univ.erase last, |(L * M) i i| = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hi_lt : i.1 < m - 1 := by
        have hne : i.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); omega
      rw [hLM_apply, dite_eq_left_of_eq_true (eq_true hi_lt),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), abs_neg, hσ ⟨i.1, hi_lt⟩]
  rw [hlast, herase, mul_one]

theorem abs_det_cycleOneMatrix {m : ℕ} [NeZero m] (σ : Fin m → ℝ) (hσ : ∀ j, |σ j| = 1) :
    |(Matrix.of fun i j : Fin m ↦
        if j.1 = 0 then (Real.sqrt m)⁻¹ * σ i else if i.1 + 1 = j.1 then 1 else 0).det| =
      (Real.sqrt m)⁻¹ := by
  have hm_pos : 0 < m := NeZero.pos m; have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    if j.1 = 0 then (Real.sqrt m)⁻¹ * σ i else if i.1 + 1 = j.1 then 1 else 0
  let rot : Equiv.Perm (Fin m) :=
    { toFun := fun j ↦ ⟨(j.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
      invFun := fun j ↦ ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ hm_pos⟩
      left_inv := fun j ↦ Fin.ext <| by
        change ((j.1 + 1) % m + (m - 1)) % m = j.1
        rw [Nat.mod_add_mod, show j.1 + 1 + (m - 1) = j.1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.2]
      right_inv := fun j ↦ Fin.ext <| by
        change ((j.1 + (m - 1)) % m + 1) % m = j.1
        rw [Nat.mod_add_mod, show j.1 + (m - 1) + 1 = j.1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.2] }
  let M' : Matrix (Fin m) (Fin m) ℝ := M.submatrix id rot
  have hM'_det : |M'.det| = |M.det| := by
    change |(M.submatrix id rot).det| = |M.det|
    rw [Matrix.det_permute' rot M, abs_mul,
      show |((Equiv.Perm.sign rot : ℤ) : ℝ)| = 1 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign rot) with h | h <;> simp [h], one_mul]
  have hM'_tri : M'.BlockTriangular id := fun i j (hlt : j.1 < i.1) ↦ by
    have hrot : (rot j).1 = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
    change M i (rot j) = 0; simp only [M, Matrix.of_apply, hrot]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  rw [← hM'_det, Matrix.det_of_isUpperTriangular hM'_tri, Finset.abs_prod]
  let last : Fin m := ⟨m - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast : |M' last last| = (Real.sqrt m)⁻¹ := by
    have hrot : (rot last).1 = 0 := by
      change (m - 1 + 1) % m = 0; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    change |M last (rot last)| = (Real.sqrt m)⁻¹
    simp only [M, Matrix.of_apply, hrot, ↓reduceIte, abs_mul, hσ last, mul_one,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hm_rpos))]
  have herase : ∏ i ∈ Finset.univ.erase last, |M' i i| = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hi_lt : i.1 + 1 < m := by
        have hne : i.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); omega
      have hrot : (rot i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi_lt
      change |M i (rot i)| = 1; simp only [M, Matrix.of_apply, hrot]
      rw [ite_eq_right_iff.mpr (by omega)]; simp
  rw [hlast, herase, mul_one]

theorem degreeZero_line_det_and_li {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) (σ : Fin (m - 1) → ℝ) (hσ : ∀ j, |σ j| = 1)
    (bvec : Fin (m - 1) → ((G.pathComplex hG).chainComplex ℝ).X 0)
    (hbvec : ∀ j : Fin (m - 1), bvec j =
      σ j • (invZeroBasis hG ⟨j.1 + 1, by have := NeZero.pos m; omega⟩ -
        invZeroBasis hG ⟨j.1, by omega⟩)) :
    let v : Fin m → ((G.pathComplex hG).chainComplex ℝ).X 0 :=
      Fin.append bvec (fun _ : Fin 1 ↦ constZeroChain hG) ∘
        Fin.cast (by have := NeZero.pos m; omega : m = (m - 1) + 1)
    |(invZeroBasis hG).det v| = Real.sqrt m ∧ LinearIndependent ℝ bvec := by
  have hm_pos : 0 < m := NeZero.pos m; have hcast : m = (m - 1) + 1 := by omega
  let ω₀ := invZeroBasis hG
  let v : Fin m → ((G.pathComplex hG).chainComplex ℝ).X 0 :=
    Fin.append bvec (fun _ : Fin 1 ↦ constZeroChain hG) ∘ Fin.cast hcast
  have hmat : ω₀.toMatrix v = Matrix.of fun i j : Fin m ↦
      if h : j.1 < m - 1 then
        if i.1 = j.1 then -σ ⟨j.1, h⟩ else if i.1 = j.1 + 1 then σ ⟨j.1, h⟩ else 0
      else (Real.sqrt m)⁻¹ := by
    ext i j; rw [Module.Basis.toMatrix_apply, Matrix.of_apply]; by_cases hj : j.1 < m - 1
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      have hvj : v j = bvec ⟨j.1, hj⟩ := by
        change Fin.append bvec (fun _ : Fin 1 ↦ constZeroChain hG) (Fin.cast hcast j) = _
        rw [show Fin.cast hcast j = Fin.castAdd 1 ⟨j.1, hj⟩ from Fin.ext rfl, Fin.append_left]
      rw [hvj, hbvec, map_smul, map_sub, Finsupp.smul_apply, Finsupp.sub_apply,
        Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply,
        smul_eq_mul]
      by_cases h1 : i.1 = j.1
      · have hne1 : (⟨j.1 + 1, by omega⟩ : Fin m) ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, hne1, Fin.ext h1.symm]
      · by_cases h2 : i.1 = j.1 + 1
        · have hne0 : (⟨j.1, by omega⟩ : Fin m) ≠ i := fun h ↦ h1 (congrArg Fin.val h).symm
          have heq1 : (⟨j.1 + 1, by omega⟩ : Fin m) = i := Fin.ext h2.symm
          simp [h2, heq1, hne0]
        · have hne1 : (⟨j.1 + 1, by omega⟩ : Fin m) ≠ i := fun h ↦ h2 (congrArg Fin.val h).symm
          have hne0 : (⟨j.1, by omega⟩ : Fin m) ≠ i := fun h ↦ h1 (congrArg Fin.val h).symm
          simp [h1, h2, hne1, hne0]
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      have hvj : v j = constZeroChain hG := by
        change Fin.append bvec (fun _ : Fin 1 ↦ constZeroChain hG) (Fin.cast hcast j) = _
        rw [show Fin.cast hcast j = Fin.natAdd (m - 1) (0 : Fin 1) from by ext; simp; omega,
          Fin.append_right]
      rw [hvj, constZeroChain, map_smul, map_sum, Finsupp.smul_apply, finsupp_finset_sum_apply,
        smul_eq_mul, Finset.sum_eq_single i]
      · rw [show ω₀.repr (invZeroBasis hG i) i = 1 from by
          rw [Module.Basis.repr_self, Finsupp.single_eq_same], mul_one]
      · exact fun k _ hki ↦ show ω₀.repr (invZeroBasis hG k) i = 0 from by
          rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hki.symm]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hdet : |ω₀.det v| = Real.sqrt m := by
    rw [Module.Basis.det_apply, hmat]; exact abs_det_lineMatrix σ hσ
  refine ⟨hdet, ?_⟩
  have hli_v := linearIndependent_of_basis_det_ne_zero ω₀ v fun h0 ↦ by
    rw [h0, abs_zero] at hdet; exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)).ne hdet
  let emb : Fin (m - 1) → Fin m := fun j ↦ ⟨j.1, by omega⟩
  have hcomp : v ∘ emb = bvec := funext fun j ↦ by
    change Fin.append bvec (fun _ : Fin 1 ↦ constZeroChain hG) (Fin.cast hcast (emb j)) = bvec j
    rw [show Fin.cast hcast (emb j) = Fin.castAdd 1 j from Fin.ext rfl, Fin.append_left]
  rw [← hcomp]
  exact hli_v.comp emb fun a b h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)

/-- Orthonormal basis of `H_0 ≅ ℋ_0` spanned by `constZeroChain` when `dim H_0 = 1`. -/
noncomputable def constZeroHarmonicBasis {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) (hH0 : Module.finrank ℝ ((G.pathComplex hG).pathHomology ℝ 0) = 1) :
    Module.Basis (Fin 1) ℝ
      (harmonicSubspace ((G.pathComplex hG).chainComplex ℝ)
        (G.pathComplex hG).stdInnerStructure 0) :=
  let P := G.pathComplex hG
  have hdim : Module.finrank ℝ (harmonicSubspace (P.chainComplex ℝ) P.stdInnerStructure 0) = 1 := by
    rw [finrank_harmonicSubspace]
    change Module.finrank ℝ ((P.chainComplex ℝ).homology ((0 : ℕ) : ℤ)) = 1
    rw [finrank_chainComplex_homology_ofNat]; exact hH0
  unitBasisOfFinrankOne hdim ⟨constZeroChain hG, constZeroChain_mem_harmonicSubspace hG⟩ fun h0 ↦ by
    have h1 := constZeroChain_inner_self hG
    rw [show constZeroChain hG = 0 from congrArg Subtype.val h0, inner_zero_left_core] at h1
    norm_num at h1

theorem constZeroHarmonicBasis_apply {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) (hH0 : Module.finrank ℝ ((G.pathComplex hG).pathHomology ℝ 0) = 1)
    (k : Fin 1) : (constZeroHarmonicBasis hG hH0 k).1 = constZeroChain hG := by
  rw [constZeroHarmonicBasis, unitBasisOfFinrankOne_apply]

theorem orthonormal_constZeroHarmonicBasis {m : ℕ} [NeZero m] {G : Digraph (Fin m)}
    (hG : G.IsLoopless) (hH0 : Module.finrank ℝ ((G.pathComplex hG).pathHomology ℝ 0) = 1) :
    Orthonormal ℝ (fun k : Fin 1 ↦ (EquippedTerm.ofChain (constZeroHarmonicBasis hG hH0 k).1 :
      EquippedTerm (G.pathComplex hG).stdInnerStructure 0)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    inner_ofChain, constZeroHarmonicBasis_apply]; exact constZeroChain_inner_self hG

theorem finrank_pathHomology_zero_add_b0 {V : Type*} [Finite V] (P : PathComplex V) :
    Module.finrank ℝ (P.invariantSubmodule ℝ 0) =
      Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 0) +
        Module.finrank ℝ (P.pathHomology ℝ 0) := by
  have hBm1 : Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) (-1)) = 0 := by
    have : Subsingleton ((P.chainComplex ℝ).X (-1)) :=
      P.subsingleton_chainComplex_X_of_lt_zero ℝ (by decide)
    exact Module.finrank_zero_of_subsingleton
  have hd := finrank_X_eq_boundaries_add_homology_add_prev (P.chainComplex ℝ) 0
  have hX0 : Module.finrank ℝ ((P.chainComplex ℝ).X 0) =
      Module.finrank ℝ (P.invariantSubmodule ℝ 0) := finrank_chainComplex_X_ofNat P 0
  have hH0 : Module.finrank ℝ ((P.chainComplex ℝ).homology 0) =
      Module.finrank ℝ (P.pathHomology ℝ 0) := finrank_chainComplex_homology_ofNat P 0
  rw [hX0, hH0, show (0 : ℤ) - 1 = -1 by decide, hBm1, add_zero] at hd; exact hd

theorem finrank_pathHomology_succ_add {V : Type*} [Finite V] (P : PathComplex V) (p : ℕ) :
    Module.finrank ℝ (P.invariantSubmodule ℝ (p + 1)) =
      Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) (p + 1 : ℕ)) +
        Module.finrank ℝ (P.pathHomology ℝ (p + 1)) +
        Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) (p : ℕ)) := by
  have hd := finrank_X_eq_boundaries_add_homology_add_prev (P.chainComplex ℝ) (p + 1 : ℕ)
  rw [finrank_chainComplex_X_ofNat, finrank_chainComplex_homology_ofNat,
    show ((p + 1 : ℕ) : ℤ) - 1 = (p : ℕ) by omega] at hd; exact hd

theorem pathNorm_eq_std_mul_inv_sqrt2 {V : Type*} [Finite V] (P : PathComplex V)
    (h3 : ∀ p ≥ 3, Subsingleton (P.invariantSubmodule ℝ p))
    (hO2 : Module.finrank ℝ (P.invariantSubmodule ℝ 2) = 1)
    (hH2 : Module.finrank ℝ (P.pathHomology ℝ 2) = 0) :
    pathNormReidemeisterTorsion P = pathStdReidemeisterTorsion P * (Real.sqrt 2)⁻¹ := by
  rw [pathNormReidemeisterTorsion_eq_std_mul_prod P 2 fun p hp ↦ h3 p hp,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    Real.one_rpow, one_mul, hO2, hH2, Nat.cast_zero, sub_zero]
  congr 1; norm_num [Real.rpow_neg, Real.sqrt_eq_rpow]

end ExampleHelpers

section EdgelessDigraphs

/-- In an edgeless digraph `(⊥ : Digraph V)`, every allowed `p`-path set for `p ≥ 1` is empty. -/
theorem allowed_edgelessDigraph_of_one_le {V : Type*} [Nonempty V] {p : ℕ} (hp : 1 ≤ p) :
    ((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot).allowed p = ∅ := by
  ext γ; simp only [Set.mem_empty_iff_false, iff_false, Digraph.mem_pathComplex_allowed_iff]
  exact fun h ↦ h ⟨0, hp⟩

/-- In an edgeless digraph, `Ω_p = ⊥` for all `p ≥ 1`. -/
theorem invariantSubmodule_edgelessDigraph_eq_bot {V : Type*} [Nonempty V] {p : ℕ} (hp : 1 ≤ p) :
    ((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot).invariantSubmodule ℝ p = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]; ext γ
  exact (PathComplex.mem_allowedSubmodule_iff _).mp
    (PathComplex.invariantSubmodule_le_allowedSubmodule _ ℝ p hv) γ
    (by simp [allowed_edgelessDigraph_of_one_le hp])

/-- An edgeless digraph has bounded `∂`-invariant chains over `ℝ`. -/
theorem hasBoundedInvariant_edgelessDigraph (V : Type*) [Nonempty V] :
    ((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot).HasBoundedInvariant ℝ :=
  PathComplex.hasBoundedInvariant_of_allowed_empty_above ℝ 0 fun _ hp ↦
    allowed_edgelessDigraph_of_one_le hp

/-- `dim Ω_0(⊥) = |V|` for a finite nonempty vertex type `V`. -/
theorem finrank_invariantSubmodule_edgelessDigraph_zero (V : Type*) [Fintype V] [Nonempty V] :
    Module.finrank ℝ
      (((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot).invariantSubmodule ℝ 0) =
      Fintype.card V := by
  let P := (⊥ : Digraph V).pathComplex Digraph.isLoopless_bot
  rw [P.invariantSubmodule_zero, P.finrank_allowedSubmodule]
  have heq : P.allowed 0 ≃ V :=
    { toFun := fun γ ↦ γ.1.1 0
      invFun := fun v ↦ ⟨RegularPath.singleton v, by simp [P, Digraph.pathComplex_allowed_zero]⟩
      left_inv := fun γ ↦ Subtype.ext (RegularPath.eq_singleton γ.1).symm
      right_inv := fun _ ↦ by simp }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]

/-- `dim Ω_p(⊥) = 0` for all `p ≥ 1`. -/
theorem finrank_invariantSubmodule_edgelessDigraph_of_one_le (V : Type*) [Nonempty V] {p : ℕ}
    (hp : 1 ≤ p) :
    Module.finrank ℝ
      (((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot).invariantSubmodule ℝ p) = 0 :=
  have := subsingleton_invariantSubmodule_of_eq_bot
    (invariantSubmodule_edgelessDigraph_eq_bot (V := V) hp)
  Module.finrank_zero_of_subsingleton

/-- `dim H_0(⊥) = |V|` for a finite nonempty vertex type `V`. -/
theorem finrank_homology_edgelessDigraph_zero (V : Type*) [Fintype V] [Nonempty V] :
    Module.finrank ℝ
      (((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot).pathHomology ℝ 0) =
      Fintype.card V := by
  let P := (⊥ : Digraph V).pathComplex Digraph.isLoopless_bot
  have h1 := subsingleton_invariantSubmodule_of_eq_bot
    (invariantSubmodule_edgelessDigraph_eq_bot (V := V) le_rfl)
  have hB0 : Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 0) = 0 := by
    have : Subsingleton (boundariesSubspace (P.chainComplex ℝ) 0) := ⟨fun a b ↦ by
      obtain ⟨x, hx⟩ := mem_boundariesSubspace_iff.mp a.2
      obtain ⟨y, hy⟩ := mem_boundariesSubspace_iff.mp b.2
      exact Subtype.ext (by rw [← hx, ← hy, @Subsingleton.elim _ h1 x y])⟩
    exact Module.finrank_zero_of_subsingleton
  have hd := finrank_pathHomology_zero_add_b0 P
  rw [finrank_invariantSubmodule_edgelessDigraph_zero, hB0, zero_add] at hd; exact hd.symm

/-- `dim H_p(⊥) = 0` for all `p ≥ 1`. -/
theorem finrank_homology_edgelessDigraph_of_one_le (V : Type*) [Finite V] [Nonempty V] {p : ℕ}
    (hp : 1 ≤ p) :
    Module.finrank ℝ
      (((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot).pathHomology ℝ p) = 0 :=
  finrank_pathHomology_eq_zero_of_subsingleton
    (subsingleton_invariantSubmodule_of_eq_bot (invariantSubmodule_edgelessDigraph_eq_bot hp))

/-- Euler characteristic of an edgeless digraph equals `|V|`. -/
theorem eulerChar_edgelessDigraph (V : Type*) [Fintype V] [Nonempty V] :
    (((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot).chainComplex ℝ).eulerChar =
      Fintype.card V := by
  rw [eulerChar_pathComplex_eq_sum _ 0 fun p hp ↦
    subsingleton_invariantSubmodule_of_eq_bot (invariantSubmodule_edgelessDigraph_eq_bot hp)]
  simp [finrank_invariantSubmodule_edgelessDigraph_zero]

private theorem edgeless_finrank_zero_above (V : Type*) [Nonempty V] (i : ℤ)
    (hi : i ∉ ({0} : Finset ℤ)) :
    Module.finrank ℝ
      ((((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot).chainComplex ℝ).X i) = 0 := by
  cases i with
  | negSucc k =>
    let P := (⊥ : Digraph V).pathComplex Digraph.isLoopless_bot
    have := P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k)
    exact Module.finrank_zero_of_subsingleton
  | ofNat p =>
    rw [Int.ofNat_eq_natCast] at hi ⊢; rw [finrank_chainComplex_X_ofNat]
    exact finrank_invariantSubmodule_edgelessDigraph_of_one_le V (by simp at hi; omega)

/-- Standard analytic torsion of any finite edgeless digraph equals `1`. -/
theorem pathStdAnalyticTorsion_edgelessDigraph (V : Type*) [Finite V] [Nonempty V] :
    pathStdAnalyticTorsion ((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot) = 1 := by
  rw [pathStdAnalyticTorsion_def, analyticTorsion_def,
    logAnalyticTorsion_eq_sum_range _ _ 0 fun i hi ↦
      edgeless_finrank_zero_above V i (by simpa using hi)]
  simp

/-- Normalized analytic torsion of any finite edgeless digraph equals `1`. -/
theorem pathNormAnalyticTorsion_edgelessDigraph (V : Type*) [Finite V] [Nonempty V] :
    pathNormAnalyticTorsion ((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot) = 1 := by
  rw [pathNormAnalyticTorsion_def, analyticTorsion_def,
    logAnalyticTorsion_eq_sum_range _ _ 0 fun i hi ↦
      edgeless_finrank_zero_above V i (by simpa using hi)]
  simp

/-- Standard Reidemeister torsion of any finite edgeless digraph equals `1`. -/
theorem pathStdReidemeisterTorsion_edgelessDigraph (V : Type*) [Finite V] [Nonempty V] :
    pathStdReidemeisterTorsion ((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot) = 1 := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_edgelessDigraph V),
    pathStdAnalyticTorsion_edgelessDigraph]

/-- Normalized Reidemeister torsion of any finite edgeless digraph equals `1`. -/
theorem pathNormReidemeisterTorsion_edgelessDigraph (V : Type*) [Finite V] [Nonempty V] :
    pathNormReidemeisterTorsion ((⊥ : Digraph V).pathComplex Digraph.isLoopless_bot) = 1 := by
  rw [pathNormReidemeisterTorsion_eq_analytic (hasBoundedInvariant_edgelessDigraph V),
    pathNormAnalyticTorsion_edgelessDigraph]

/-- Trivial one-vertex digraph `O` on `Fin 1` (Section 5.4, Example 5.10). -/
def pointDigraph : Digraph (Fin 1) := ⊥
theorem pointDigraph_def : pointDigraph = (⊥ : Digraph (Fin 1)) := by rfl
@[simp] theorem pointDigraph_adj (u v : Fin 1) : pointDigraph.Adj u v ↔ False := Iff.rfl
/-- `pointDigraph` is loopless. -/
theorem isLoopless_pointDigraph : pointDigraph.IsLoopless := Digraph.isLoopless_bot
/-- `dim Ω_p(O) = 1` if `p = 0` and `0` if `p ≥ 1`. -/
theorem finrank_invariantSubmodule_pointDigraph (p : ℕ) :
    Module.finrank ℝ ((pointDigraph.pathComplex isLoopless_pointDigraph).invariantSubmodule ℝ p) =
      if p = 0 then 1 else 0 := by
  cases p with
  | zero => exact finrank_invariantSubmodule_edgelessDigraph_zero (Fin 1)
  | succ k => exact finrank_invariantSubmodule_edgelessDigraph_of_one_le (Fin 1) (Nat.succ_pos k)
/-- `dim H_p(O) = 1` if `p = 0` and `0` if `p ≥ 1`. -/
theorem finrank_homology_pointDigraph (p : ℕ) :
    Module.finrank ℝ ((pointDigraph.pathComplex isLoopless_pointDigraph).pathHomology ℝ p) =
      if p = 0 then 1 else 0 := by
  cases p with
  | zero => exact finrank_homology_edgelessDigraph_zero (Fin 1)
  | succ k => exact finrank_homology_edgelessDigraph_of_one_le (Fin 1) (Nat.succ_pos k)
/-- Euler characteristic `χ(O) = 1`. -/
theorem eulerChar_pointDigraph :
    ((pointDigraph.pathComplex isLoopless_pointDigraph).chainComplex ℝ).eulerChar = 1 :=
  eulerChar_edgelessDigraph (Fin 1)
/-- Standard analytic torsion `T(O) = 1`. -/
theorem pathStdAnalyticTorsion_pointDigraph :
    pathStdAnalyticTorsion (pointDigraph.pathComplex isLoopless_pointDigraph) = 1 :=
  pathStdAnalyticTorsion_edgelessDigraph (Fin 1)
/-- Normalized analytic torsion `T'(O) = 1`. -/
theorem pathNormAnalyticTorsion_pointDigraph :
    pathNormAnalyticTorsion (pointDigraph.pathComplex isLoopless_pointDigraph) = 1 :=
  pathNormAnalyticTorsion_edgelessDigraph (Fin 1)
/-- Standard Reidemeister torsion `τ(O) = 1`. -/
theorem pathStdReidemeisterTorsion_pointDigraph :
    pathStdReidemeisterTorsion (pointDigraph.pathComplex isLoopless_pointDigraph) = 1 :=
  pathStdReidemeisterTorsion_edgelessDigraph (Fin 1)
/-- Normalized Reidemeister torsion `τ'(O) = 1`. -/
theorem pathNormReidemeisterTorsion_pointDigraph :
    pathNormReidemeisterTorsion (pointDigraph.pathComplex isLoopless_pointDigraph) = 1 :=
  pathNormReidemeisterTorsion_edgelessDigraph (Fin 1)

/-- Two-vertex edgeless digraph `D` on `Fin 2` (Section 5.4, Example 5.11). -/
def twoPointDigraph : Digraph (Fin 2) := ⊥
theorem twoPointDigraph_def : twoPointDigraph = (⊥ : Digraph (Fin 2)) := by rfl
@[simp] theorem twoPointDigraph_adj (u v : Fin 2) : twoPointDigraph.Adj u v ↔ False := Iff.rfl
/-- `twoPointDigraph` is loopless. -/
theorem isLoopless_twoPointDigraph : twoPointDigraph.IsLoopless := Digraph.isLoopless_bot
/-- `dim Ω_p(D) = 2` if `p = 0` and `0` if `p ≥ 1`. -/
theorem finrank_invariantSubmodule_twoPointDigraph (p : ℕ) :
    Module.finrank ℝ
      ((twoPointDigraph.pathComplex isLoopless_twoPointDigraph).invariantSubmodule ℝ p) =
      if p = 0 then 2 else 0 := by
  cases p with
  | zero => exact finrank_invariantSubmodule_edgelessDigraph_zero (Fin 2)
  | succ k => exact finrank_invariantSubmodule_edgelessDigraph_of_one_le (Fin 2) (Nat.succ_pos k)
/-- `dim H_p(D) = 2` if `p = 0` and `0` if `p ≥ 1`. -/
theorem finrank_homology_twoPointDigraph (p : ℕ) :
    Module.finrank ℝ
      ((twoPointDigraph.pathComplex isLoopless_twoPointDigraph).pathHomology ℝ p) =
      if p = 0 then 2 else 0 := by
  cases p with
  | zero => exact finrank_homology_edgelessDigraph_zero (Fin 2)
  | succ k => exact finrank_homology_edgelessDigraph_of_one_le (Fin 2) (Nat.succ_pos k)
/-- Euler characteristic `χ(D) = 2`. -/
theorem eulerChar_twoPointDigraph :
    ((twoPointDigraph.pathComplex isLoopless_twoPointDigraph).chainComplex ℝ).eulerChar = 2 :=
  eulerChar_edgelessDigraph (Fin 2)
/-- Standard analytic torsion `T(D) = 1`. -/
theorem pathStdAnalyticTorsion_twoPointDigraph :
    pathStdAnalyticTorsion (twoPointDigraph.pathComplex isLoopless_twoPointDigraph) = 1 :=
  pathStdAnalyticTorsion_edgelessDigraph (Fin 2)
/-- Normalized analytic torsion `T'(D) = 1`. -/
theorem pathNormAnalyticTorsion_twoPointDigraph :
    pathNormAnalyticTorsion (twoPointDigraph.pathComplex isLoopless_twoPointDigraph) = 1 :=
  pathNormAnalyticTorsion_edgelessDigraph (Fin 2)
/-- Standard Reidemeister torsion `τ(D) = 1`. -/
theorem pathStdReidemeisterTorsion_twoPointDigraph :
    pathStdReidemeisterTorsion (twoPointDigraph.pathComplex isLoopless_twoPointDigraph) = 1 :=
  pathStdReidemeisterTorsion_edgelessDigraph (Fin 2)
/-- Normalized Reidemeister torsion `τ'(D) = 1`. -/
theorem pathNormReidemeisterTorsion_twoPointDigraph :
    pathNormReidemeisterTorsion (twoPointDigraph.pathComplex isLoopless_twoPointDigraph) = 1 :=
  pathNormReidemeisterTorsion_edgelessDigraph (Fin 2)

end EdgelessDigraphs

section LineDigraph

/-- Line digraph on `m` vertices `0, ..., m - 1` with edge orientations given by
`dir : Fin (m - 1) → Bool` (`true` for `i → i + 1`, `false` for `i + 1 → i`). -/
def lineDigraph (m : ℕ) (dir : Fin (m - 1) → Bool) : Digraph (Fin m) where
  Adj u v :=
    ∃ i : Fin (m - 1),
      (dir i = true ∧ u.1 = i.1 ∧ v.1 = i.1 + 1) ∨
      (dir i = false ∧ u.1 = i.1 + 1 ∧ v.1 = i.1)

theorem lineDigraph_def (m : ℕ) (dir : Fin (m - 1) → Bool) :
    lineDigraph m dir =
      ⟨fun u v ↦ ∃ i : Fin (m - 1),
        (dir i = true ∧ u.1 = i.1 ∧ v.1 = i.1 + 1) ∨
        (dir i = false ∧ u.1 = i.1 + 1 ∧ v.1 = i.1)⟩ := by rfl

@[simp] theorem lineDigraph_adj (m : ℕ) (dir : Fin (m - 1) → Bool) (u v : Fin m) :
    (lineDigraph m dir).Adj u v ↔
      ∃ i : Fin (m - 1),
        (dir i = true ∧ u.1 = i.1 ∧ v.1 = i.1 + 1) ∨
        (dir i = false ∧ u.1 = i.1 + 1 ∧ v.1 = i.1) := Iff.rfl

/-- Every line digraph is loopless. -/
theorem isLoopless_lineDigraph (m : ℕ) (dir : Fin (m - 1) → Bool) :
    (lineDigraph m dir).IsLoopless := by
  rw [Digraph.isLoopless_iff]; rintro v ⟨i, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩ <;> omega

/-- Directed interval digraph `0 → 1` on `Fin 2`. -/
def intervalDigraph : Digraph (Fin 2) := lineDigraph 2 (fun _ ↦ true)
theorem intervalDigraph_def : intervalDigraph = lineDigraph 2 (fun _ ↦ true) := by rfl
@[simp] theorem intervalDigraph_adj (u v : Fin 2) :
    intervalDigraph.Adj u v ↔ u = 0 ∧ v = 1 := by
  rw [intervalDigraph_def, lineDigraph_adj]
  refine ⟨?_, fun ⟨hu, hv⟩ ↦ ⟨0, Or.inl ⟨rfl, by simp [hu], by simp [hv]⟩⟩⟩
  rintro ⟨i, ⟨_, hu, hv⟩ | ⟨hf, _, _⟩⟩
  · fin_cases i; exact ⟨Fin.ext hu, Fin.ext hv⟩
  · simp at hf
/-- `intervalDigraph` is loopless. -/
theorem isLoopless_intervalDigraph : intervalDigraph.IsLoopless :=
  isLoopless_lineDigraph 2 (fun _ ↦ true)

/-- For any line digraph, `Ω_p = ⊥` for all `p ≥ 2`. -/
theorem invariantSubmodule_lineDigraph_eq_bot_of_two_le {m : ℕ} [NeZero m]
    (dir : Fin (m - 1) → Bool) {p : ℕ} (hp : 2 ≤ p) :
    ((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).invariantSubmodule ℝ p =
      ⊥ := by
  refine invariantSubmodule_eq_bot_of_unique_midpoint (isLoopless_lineDigraph m dir) ?_ hp
  intro u w z huw hwz
  rcases huw with ⟨i, ⟨hi, hui, hwi⟩ | ⟨hi, hui, hwi⟩⟩ <;>
  rcases hwz with ⟨j, ⟨hj, hwj, hzj⟩ | ⟨hj, hwj, hzj⟩⟩
  · refine ⟨fun h ↦ by have := congrArg Fin.val h; omega,
      fun ⟨k, h⟩ ↦ by rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega,
      fun x ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rcases ha with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
        rcases hb with ⟨_, h3, h4⟩ | ⟨_, h3, h4⟩ <;> exact Fin.ext (by omega)⟩
  · exfalso; have hij : i = j := Fin.ext (by omega); subst hij; simp [hi] at hj
  · exfalso; have hij : i = j := Fin.ext (by omega); subst hij; simp [hi] at hj
  · refine ⟨fun h ↦ by have := congrArg Fin.val h; omega,
      fun ⟨k, h⟩ ↦ by rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega,
      fun x ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rcases ha with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
        rcases hb with ⟨_, h3, h4⟩ | ⟨_, h3, h4⟩ <;> exact Fin.ext (by omega)⟩

/-- `lineDigraph m dir` has bounded `∂`-invariant chains over `ℝ`. -/
theorem hasBoundedInvariant_lineDigraph {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    ((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).HasBoundedInvariant ℝ :=
  (PathComplex.hasBoundedInvariant_iff _ ℝ).mpr ⟨1, fun _ hp ↦
    subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_lineDigraph_eq_bot_of_two_le dir hp)⟩

private def lineSrc {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) (i : Fin (m - 1)) : Fin m :=
  if dir i then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by have := NeZero.pos m; omega⟩

private def lineDst {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) (i : Fin (m - 1)) : Fin m :=
  if dir i then ⟨i.1 + 1, by have := NeZero.pos m; omega⟩ else ⟨i.1, by omega⟩

private theorem lineArrows_inj {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    Function.Injective fun i : Fin (m - 1) ↦ (lineSrc dir i, lineDst dir i) := fun a b h ↦ by
  have h1 := congrArg (fun p : Fin m × Fin m ↦ p.1.1) h
  have h2 := congrArg (fun p : Fin m × Fin m ↦ p.2.1) h
  dsimp only [lineSrc, lineDst] at h1 h2
  cases ha : dir a <;> cases hb : dir b <;> simp [ha, hb] at h1 h2 <;> exact Fin.ext (by omega)

private noncomputable def lineEdgeBasis {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :=
  invOneBasisOfArrows (isLoopless_lineDigraph m dir) (lineSrc dir) (lineDst dir)
    (fun i ↦ by
      cases hd : dir i
      · exact ⟨i, Or.inr ⟨hd, by simp [lineSrc, hd], by simp [lineDst, hd]⟩⟩
      · exact ⟨i, Or.inl ⟨hd, by simp [lineSrc, hd], by simp [lineDst, hd]⟩⟩)
    (lineArrows_inj dir)
    (fun a b h ↦ by
      rcases h with ⟨i, ⟨ht, h1, h2⟩ | ⟨hf, h1, h2⟩⟩
      · exact ⟨i, Fin.ext (by simp [lineSrc, ht, h1]), Fin.ext (by simp [lineDst, ht, h2])⟩
      · exact ⟨i, Fin.ext (by simp [lineSrc, hf, h1]), Fin.ext (by simp [lineDst, hf, h2])⟩)

private theorem lineEdgeBasis_boundary {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool)
    (i : Fin (m - 1)) :
    (((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).chainComplex ℝ |>.d 1 0).hom
        (lineEdgeBasis dir i) =
      (if dir i then (1 : ℝ) else -1) •
        (invZeroBasis (isLoopless_lineDigraph m dir) ⟨i.1 + 1, by have := NeZero.pos m; omega⟩ -
          invZeroBasis (isLoopless_lineDigraph m dir) ⟨i.1, by omega⟩) := by
  rw [lineEdgeBasis, boundary_invOneBasisOfArrows]
  cases hd : dir i <;> simp [lineSrc, lineDst, hd]

/-- `dim Ω_0(lineDigraph m dir) = m`. -/
theorem finrank_invariantSubmodule_lineDigraph_zero {m : ℕ} [NeZero m]
    (dir : Fin (m - 1) → Bool) :
    Module.finrank ℝ
      (((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).invariantSubmodule ℝ 0) =
      m := by
  rw [← finrank_chainComplex_X_ofNat _ 0]
  simpa using finrank_eq_card_basis (invZeroBasis (isLoopless_lineDigraph m dir))

/-- `dim Ω_1(lineDigraph m dir) = m - 1`. -/
theorem finrank_invariantSubmodule_lineDigraph_one {m : ℕ} [NeZero m]
    (dir : Fin (m - 1) → Bool) :
    Module.finrank ℝ
      (((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).invariantSubmodule ℝ 1) =
      m - 1 := by
  rw [← finrank_chainComplex_X_ofNat _ 1]
  simpa using finrank_eq_card_basis (lineEdgeBasis dir)

/-- `dim Ω_p(lineDigraph m dir) = 0` for all `p ≥ 2`. -/
theorem finrank_invariantSubmodule_lineDigraph_of_two_le {m : ℕ} [NeZero m]
    (dir : Fin (m - 1) → Bool) {p : ℕ} (hp : 2 ≤ p) :
    Module.finrank ℝ
      (((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).invariantSubmodule ℝ p) =
      0 :=
  have := subsingleton_invariantSubmodule_of_eq_bot
    (invariantSubmodule_lineDigraph_eq_bot_of_two_le dir hp)
  Module.finrank_zero_of_subsingleton

/-- Euler characteristic `χ(lineDigraph m dir) = 1`. -/
theorem eulerChar_lineDigraph {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    (((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).chainComplex ℝ).eulerChar =
      1 := by
  have hm := NeZero.pos m
  rw [eulerChar_pathComplex_eq_sum _ 1 fun p hp ↦
    subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_lineDigraph_eq_bot_of_two_le dir hp),
    Finset.sum_range_succ, Finset.sum_range_one,
    finrank_invariantSubmodule_lineDigraph_zero, finrank_invariantSubmodule_lineDigraph_one]
  simp only [pow_zero, one_mul, pow_one, neg_one_mul]; omega

private theorem lineDigraph_d1_injective {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    Function.Injective
      ((((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).chainComplex ℝ).d 1 0).hom
    := by
  let hG := isLoopless_lineDigraph m dir
  let C := ((lineDigraph m dir).pathComplex hG).chainComplex ℝ
  let σ : Fin (m - 1) → ℝ := fun i ↦ if dir i then 1 else -1
  have hli := (degreeZero_line_det_and_li hG σ
    (fun i ↦ by dsimp [σ]; split_ifs <;> norm_num)
    (fun i ↦ (C.d 1 0).hom (lineEdgeBasis dir i)) (fun i ↦ lineEdgeBasis_boundary dir i)).2
  rw [injective_iff_map_eq_zero]; intro x hx
  rw [← (lineEdgeBasis dir).sum_repr x] at hx ⊢
  rw [map_sum] at hx; simp_rw [map_smul] at hx
  have hc := Fintype.linearIndependent_iff.mp hli (fun i ↦ (lineEdgeBasis dir).repr x i) hx
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hc i, zero_smul]

private theorem finrank_boundaries_lineDigraph_zero {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    Module.finrank ℝ
      (boundariesSubspace
        (((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).chainComplex ℝ) 0) =
      m - 1 := by
  let P := (lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)
  rw [boundariesSubspace_def, show (0 : ℤ) + 1 = 1 from rfl,
    LinearMap.finrank_range_of_inj (lineDigraph_d1_injective dir)]
  change Module.finrank ℝ ((P.chainComplex ℝ).X (1 : ℕ)) = m - 1
  rw [finrank_chainComplex_X_ofNat, finrank_invariantSubmodule_lineDigraph_one]

/-- `dim H_0(lineDigraph m dir) = 1`. -/
theorem finrank_homology_lineDigraph_zero {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    Module.finrank ℝ
      (((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).pathHomology ℝ 0) = 1 := by
  have hm := NeZero.pos m
  have hd := finrank_pathHomology_zero_add_b0
    ((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir))
  rw [finrank_invariantSubmodule_lineDigraph_zero, finrank_boundaries_lineDigraph_zero] at hd
  omega

/-- `dim H_p(lineDigraph m dir) = 0` for all `p ≥ 1`. -/
theorem finrank_homology_lineDigraph_of_one_le {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool)
    {p : ℕ} (hp : 1 ≤ p) :
    Module.finrank ℝ
      (((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)).pathHomology ℝ p) = 0 := by
  by_cases hp1 : p = 1
  · subst hp1
    let P := (lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)
    have hd := finrank_pathHomology_succ_add P 0
    have h1 : Module.finrank ℝ (P.invariantSubmodule ℝ 1) = m - 1 :=
      finrank_invariantSubmodule_lineDigraph_one dir
    have hb0 : Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 0) = m - 1 :=
      finrank_boundaries_lineDigraph_zero dir
    change Module.finrank ℝ (P.invariantSubmodule ℝ 1) =
      _ + Module.finrank ℝ (P.pathHomology ℝ 1) +
        Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 0) at hd
    rw [h1, hb0] at hd; change Module.finrank ℝ (P.pathHomology ℝ 1) = 0; omega
  · exact finrank_pathHomology_eq_zero_of_subsingleton
      (subsingleton_invariantSubmodule_of_eq_bot
        (invariantSubmodule_lineDigraph_eq_bot_of_two_le dir (by omega)))

/-- Standard Reidemeister torsion of any `m`-vertex line digraph (`Torsione.tex`, Example 3.9,
eq. `\label{rootm}`): `τ(G) = √m`. -/
theorem pathStdReidemeisterTorsion_lineDigraph {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    pathStdReidemeisterTorsion
      ((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)) = Real.sqrt m := by
  have hm_pos : 0 < m := NeZero.pos m
  let hG := isLoopless_lineDigraph m dir
  let P := (lineDigraph m dir).pathComplex hG; let C := P.chainComplex ℝ
  let ι := P.stdInnerStructure
  have hsub2 : Subsingleton (C.X 2) := subsingleton_invariantSubmodule_of_eq_bot
    (invariantSubmodule_lineDigraph_eq_bot_of_two_le dir le_rfl)
  have hsubH1 : Subsingleton (harmonicSubspace C ι 1) := finrank_zero_iff.mp <| by
    rw [finrank_harmonicSubspace]
    change Module.finrank ℝ ((P.chainComplex ℝ).homology ((1 : ℕ) : ℤ)) = 0
    rw [finrank_chainComplex_homology_ofNat]
    exact finrank_homology_lineDigraph_of_one_le dir le_rfl
  have hsubB1 : Subsingleton (LinearMap.range (C.d 2 1).hom) := ⟨fun x y ↦ Subtype.ext <| by
    obtain ⟨u, hu⟩ := x.2; obtain ⟨v, hv⟩ := y.2; rw [← hu, ← hv, Subsingleton.elim u v]⟩
  let harm₀ := constZeroHarmonicBasis hG (finrank_homology_lineDigraph_zero dir)
  let b₀ : Module.Basis (Fin (m - 1)) ℝ (LinearMap.range (C.d 1 0).hom) :=
    (lineEdgeBasis dir).map (LinearEquiv.ofInjective (C.d 1 0).hom (lineDigraph_d1_injective dir))
  have hs₀ : ∀ k, (C.d 1 0).hom (lineEdgeBasis dir k) = b₀ k := fun k ↦ by
    simp [b₀, Module.Basis.map_apply]
  change pathStdReidemeisterTorsion P = Real.sqrt m
  rw [pathStdReidemeisterTorsion_of_le_two P
    (fun p hp ↦ subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_lineDigraph_eq_bot_of_two_le dir (by omega)))
    (finrank_homology_lineDigraph_of_one_le dir (by omega))
    (by omega : m = (m - 1) + 1) (by omega : m - 1 = 0 + 0 + (m - 1)) (rfl : 0 = 0)
    (invZeroBasis hG) (lineEdgeBasis dir) (basisEmptyOfSubsingleton hsub2)
    (orthonormal_invZeroBasis hG) (orthonormal_invOneBasisOfArrows hG _ _ _)
    (by rw [orthonormal_iff_ite]; intro a; exact Fin.elim0 a)
    harm₀ (basisEmptyOfSubsingleton hsubH1)
    (orthonormal_constZeroHarmonicBasis hG (finrank_homology_lineDigraph_zero dir))
    (by rw [orthonormal_iff_ite]; intro a; exact Fin.elim0 a)
    b₀ (basisEmptyOfSubsingleton hsubB1)
    (lineEdgeBasis dir) hs₀ Fin.elim0 (fun k ↦ Fin.elim0 k)]
  let σ : Fin (m - 1) → ℝ := fun i ↦ if dir i then 1 else -1
  have hdet0 : |(invZeroBasis hG).det
      (Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ (harm₀ k).1) ∘
        Fin.cast (by omega : m = (m - 1) + 1))| = Real.sqrt m := by
    have h1 := (degreeZero_line_det_and_li hG σ
      (fun i ↦ by dsimp [σ]; split_ifs <;> norm_num) (fun k ↦ (b₀ k : C.X 0))
      (fun k ↦ by rw [← hs₀ k]; exact lineEdgeBasis_boundary dir k)).1
    have hfun : (Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ (harm₀ k).1) ∘
        Fin.cast (by omega : m = (m - 1) + 1)) =
        (Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun _ : Fin 1 ↦ constZeroChain hG) ∘
          Fin.cast (by omega : m = (m - 1) + 1)) := funext fun k ↦ by
      simp only [Function.comp_apply]
      by_cases hk : (k : ℕ) < m - 1
      · rw [show Fin.cast (by omega : m = (m - 1) + 1) k = Fin.castAdd 1 ⟨k.1, hk⟩ from
          Fin.ext rfl, Fin.append_left, Fin.append_left]
      · rw [show Fin.cast (by omega : m = (m - 1) + 1) k = Fin.natAdd (m - 1) 0 from by
          ext; simp; omega, Fin.append_right, Fin.append_right, constZeroHarmonicBasis_apply]
    rw [hfun]; exact h1
  have hdet1 : |(lineEdgeBasis dir).det
      (Fin.append (Fin.append (fun k ↦ (basisEmptyOfSubsingleton hsubB1 k : C.X 1))
        (fun k ↦ (basisEmptyOfSubsingleton hsubH1 k).1)) (lineEdgeBasis dir) ∘
        Fin.cast (by omega : m - 1 = 0 + 0 + (m - 1)))| = 1 := by
    have heq : (Fin.append (Fin.append (fun k ↦ (basisEmptyOfSubsingleton hsubB1 k : C.X 1))
        (fun k ↦ (basisEmptyOfSubsingleton hsubH1 k).1)) (lineEdgeBasis dir) ∘
        Fin.cast (by omega : m - 1 = 0 + 0 + (m - 1))) = lineEdgeBasis dir := funext fun k ↦ by
      change Fin.append _ (lineEdgeBasis dir) (Fin.cast _ k) = lineEdgeBasis dir k
      rw [show Fin.cast (by omega : m - 1 = 0 + 0 + (m - 1)) k = Fin.natAdd (0 + 0) k from by
        ext; simp, Fin.append_right]
    rw [heq, Module.Basis.det_self, abs_one]
  rw [hdet0, hdet1]; simp

/-- Standard analytic torsion of any `m`-vertex line digraph: `T(G) = √m`. -/
theorem pathStdAnalyticTorsion_lineDigraph {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    pathStdAnalyticTorsion
      ((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)) = Real.sqrt m := by
  rw [← pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_lineDigraph dir),
    pathStdReidemeisterTorsion_lineDigraph]

/-- Normalized Reidemeister torsion of any `m`-vertex line digraph: `τ'(G) = √m`. -/
theorem pathNormReidemeisterTorsion_lineDigraph {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    pathNormReidemeisterTorsion
      ((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)) = Real.sqrt m := by
  rw [pathNormReidemeisterTorsion_eq_std_mul_prod _ 1 fun _ hp ↦
    subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_lineDigraph_eq_bot_of_two_le dir hp),
    pathStdReidemeisterTorsion_lineDigraph, Finset.prod_range_succ, Finset.prod_range_one]
  simp

/-- Normalized analytic torsion of any `m`-vertex line digraph: `T'(G) = √m`. -/
theorem pathNormAnalyticTorsion_lineDigraph {m : ℕ} [NeZero m] (dir : Fin (m - 1) → Bool) :
    pathNormAnalyticTorsion
      ((lineDigraph m dir).pathComplex (isLoopless_lineDigraph m dir)) = Real.sqrt m := by
  rw [← pathNormReidemeisterTorsion_eq_analytic (hasBoundedInvariant_lineDigraph dir),
    pathNormReidemeisterTorsion_lineDigraph]

/-- `dim Ω_0(intervalDigraph) = 2`. -/
theorem finrank_invariantSubmodule_intervalDigraph_zero :
    Module.finrank ℝ
      ((intervalDigraph.pathComplex isLoopless_intervalDigraph).invariantSubmodule ℝ 0) = 2 :=
  finrank_invariantSubmodule_lineDigraph_zero (m := 2) (fun _ ↦ true)
/-- `dim Ω_1(intervalDigraph) = 1`. -/
theorem finrank_invariantSubmodule_intervalDigraph_one :
    Module.finrank ℝ
      ((intervalDigraph.pathComplex isLoopless_intervalDigraph).invariantSubmodule ℝ 1) = 1 :=
  finrank_invariantSubmodule_lineDigraph_one (m := 2) (fun _ ↦ true)
/-- `dim Ω_p(intervalDigraph) = 0` for all `p ≥ 2`. -/
theorem finrank_invariantSubmodule_intervalDigraph_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    Module.finrank ℝ
      ((intervalDigraph.pathComplex isLoopless_intervalDigraph).invariantSubmodule ℝ p) = 0 :=
  finrank_invariantSubmodule_lineDigraph_of_two_le (m := 2) (fun _ ↦ true) hp
/-- `dim H_0(intervalDigraph) = 1`. -/
theorem finrank_homology_intervalDigraph_zero :
    Module.finrank ℝ
      ((intervalDigraph.pathComplex isLoopless_intervalDigraph).pathHomology ℝ 0) = 1 :=
  finrank_homology_lineDigraph_zero (m := 2) (fun _ ↦ true)
/-- `dim H_p(intervalDigraph) = 0` for all `p ≥ 1`. -/
theorem finrank_homology_intervalDigraph_of_one_le {p : ℕ} (hp : 1 ≤ p) :
    Module.finrank ℝ
      ((intervalDigraph.pathComplex isLoopless_intervalDigraph).pathHomology ℝ p) = 0 :=
  finrank_homology_lineDigraph_of_one_le (m := 2) (fun _ ↦ true) hp
/-- Euler characteristic `χ(intervalDigraph) = 1`. -/
theorem eulerChar_intervalDigraph :
    ((intervalDigraph.pathComplex isLoopless_intervalDigraph).chainComplex ℝ).eulerChar = 1 :=
  eulerChar_lineDigraph (m := 2) (fun _ ↦ true)
/-- Standard Reidemeister torsion `τ(intervalDigraph) = √2`. -/
theorem pathStdReidemeisterTorsion_intervalDigraph :
    pathStdReidemeisterTorsion (intervalDigraph.pathComplex isLoopless_intervalDigraph) =
      Real.sqrt 2 := by
  simpa [intervalDigraph] using pathStdReidemeisterTorsion_lineDigraph (m := 2) (fun _ ↦ true)
/-- Standard analytic torsion `T(intervalDigraph) = √2`. -/
theorem pathStdAnalyticTorsion_intervalDigraph :
    pathStdAnalyticTorsion (intervalDigraph.pathComplex isLoopless_intervalDigraph) =
      Real.sqrt 2 := by
  simpa [intervalDigraph] using pathStdAnalyticTorsion_lineDigraph (m := 2) (fun _ ↦ true)
/-- Normalized Reidemeister torsion `τ'(intervalDigraph) = √2`. -/
theorem pathNormReidemeisterTorsion_intervalDigraph :
    pathNormReidemeisterTorsion (intervalDigraph.pathComplex isLoopless_intervalDigraph) =
      Real.sqrt 2 := by
  simpa [intervalDigraph] using pathNormReidemeisterTorsion_lineDigraph (m := 2) (fun _ ↦ true)
/-- Normalized analytic torsion `T'(intervalDigraph) = √2`. -/
theorem pathNormAnalyticTorsion_intervalDigraph :
    pathNormAnalyticTorsion (intervalDigraph.pathComplex isLoopless_intervalDigraph) =
      Real.sqrt 2 := by
  simpa [intervalDigraph] using pathNormAnalyticTorsion_lineDigraph (m := 2) (fun _ ↦ true)

end LineDigraph

end Papers.arxiv_2012_07302

end
