module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Grigor'yan, Yong Lin, Shing-Tung
   Yau, "Torsion of digraphs and path complexes", arXiv:2012.07302,
   https://arxiv.org/abs/2012.07302. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07302.BasicExamples

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Triangle, Square, and Covering-Map Digraph Torsion Examples

Computes `∂`-invariant chain spaces, path homology dimensions, Euler characteristics, and standard
and normalized Reidemeister and analytic torsions for the transitive triangle digraph
(`Example 3.10`), the square digraph (`Example 3.11`), and the covering map from the square onto
the 3-vertex directed line digraph (Section 3.3 remark), under standard Lean axioms.

## Main declarations

* Triangle digraph (`Example 3.10`): `triangleDigraph`, `isLoopless_triangleDigraph`,
  `hasBoundedInvariant_triangleDigraph`, `finrank_invariantSubmodule_triangleDigraph_zero`,
  `finrank_invariantSubmodule_triangleDigraph_one`,
  `finrank_invariantSubmodule_triangleDigraph_two`,
  `finrank_invariantSubmodule_triangleDigraph_of_three_le`,
  `finrank_homology_triangleDigraph_zero`, `finrank_homology_triangleDigraph_of_one_le`,
  `eulerChar_triangleDigraph`, `pathStdReidemeisterTorsion_triangleDigraph`,
  `pathStdAnalyticTorsion_triangleDigraph`, `pathNormReidemeisterTorsion_triangleDigraph`,
  `pathNormAnalyticTorsion_triangleDigraph`.
* Square digraph (`Example 3.11`): `squareDigraph`, `isLoopless_squareDigraph`,
  `squareIsoIntervalBoxSq`, `hasBoundedInvariant_squareDigraph`,
  `finrank_invariantSubmodule_squareDigraph_zero`, `finrank_invariantSubmodule_squareDigraph_one`,
  `finrank_invariantSubmodule_squareDigraph_two`,
  `finrank_invariantSubmodule_squareDigraph_of_three_le`, `finrank_homology_squareDigraph_zero`,
  `finrank_homology_squareDigraph_of_one_le`, `eulerChar_squareDigraph`,
  `pathStdReidemeisterTorsion_squareDigraph`, `pathStdAnalyticTorsion_squareDigraph`,
  `pathNormReidemeisterTorsion_squareDigraph`, `pathNormAnalyticTorsion_squareDigraph`.
* Covering-map remark: `squareToLine3`, `squareToLine3_surjective`, `squareToLine3_map_adj`,
  `finrank_homology_triangleDigraph_eq_squareDigraph`,
  `pathStdReidemeisterTorsion_squareDigraph_ne_line3`,
  `pathStdReidemeisterTorsion_triangleDigraph_ne_squareDigraph`.

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 3.3: Example 3.10 (`\label{Ex1}`, Fig. `pic7`),
  Example 3.11 (`\label{Ex2}`,
  Fig. `pic10`), and the covering-map remark (L1178–L1187).
-/

public section

namespace Papers.arxiv_2012_07302

open CategoryTheory Module PathHomology
open scoped InnerProductSpace

private theorem finsupp_finset_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

section TriangleDigraph

/-- The transitive triangle digraph on `Fin 3` with directed edges `0 → 1`, `1 → 2`, and `0 → 2`
(`Torsione.tex`, Example 3.10). -/
def triangleDigraph : Digraph (Fin 3) where
  Adj u v := u.1 < v.1

theorem triangleDigraph_def : triangleDigraph = ⟨fun u v : Fin 3 ↦ u.1 < v.1⟩ := by rfl

@[simp] theorem triangleDigraph_adj (u v : Fin 3) : triangleDigraph.Adj u v ↔ u.1 < v.1 :=
  Iff.rfl

/-- `triangleDigraph` is loopless. -/
theorem isLoopless_triangleDigraph : triangleDigraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro v; simp

private theorem allowed_triangleDigraph_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    (triangleDigraph.pathComplex isLoopless_triangleDigraph).allowed p = ∅ := by
  ext γ; simp only [Set.mem_empty_iff_false, iff_false, Digraph.mem_pathComplex_allowed_iff]
  intro h
  have h0 : (γ.1 ⟨0, by omega⟩).1 < (γ.1 ⟨1, by omega⟩).1 := h ⟨0, by omega⟩
  have h1 : (γ.1 ⟨1, by omega⟩).1 < (γ.1 ⟨2, by omega⟩).1 := h ⟨1, by omega⟩
  have h2 : (γ.1 ⟨2, by omega⟩).1 < (γ.1 ⟨3, by omega⟩).1 := h ⟨2, by omega⟩
  have h3 := (γ.1 ⟨3, by omega⟩).2
  omega

/-- For `triangleDigraph`, `Ω_p = ⊥` for all `p ≥ 3`. -/
theorem invariantSubmodule_triangleDigraph_eq_bot_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    (triangleDigraph.pathComplex isLoopless_triangleDigraph).invariantSubmodule ℝ p = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]; ext γ
  exact (PathComplex.mem_allowedSubmodule_iff _).mp
    (PathComplex.invariantSubmodule_le_allowedSubmodule _ ℝ p hv) γ
    (by simp [allowed_triangleDigraph_of_three_le hp])

/-- `triangleDigraph` has bounded `∂`-invariant chains over `ℝ`. -/
theorem hasBoundedInvariant_triangleDigraph :
    (triangleDigraph.pathComplex isLoopless_triangleDigraph).HasBoundedInvariant ℝ :=
  PathComplex.hasBoundedInvariant_of_allowed_empty_above ℝ 2 fun _ hp ↦
    allowed_triangleDigraph_of_three_le hp

private def triSrc : Fin 3 → Fin 3 := ![0, 1, 0]
private def triDst : Fin 3 → Fin 3 := ![1, 2, 2]

private theorem triSrcDst_adj (i : Fin 3) : triangleDigraph.Adj (triSrc i) (triDst i) := by
  fin_cases i <;> simp [triSrc, triDst, triangleDigraph_adj]

private theorem triArrows_inj : Function.Injective fun i : Fin 3 ↦ (triSrc i, triDst i) :=
  fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [triSrc, triDst] at h ⊢

private theorem triArrows_surj (a b : Fin 3) (h : triangleDigraph.Adj a b) :
    ∃ i : Fin 3, triSrc i = a ∧ triDst i = b := by
  fin_cases a <;> fin_cases b <;> simp [triangleDigraph_adj] at h
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩

private noncomputable def triEdgeBasis :=
  invOneBasisOfArrows isLoopless_triangleDigraph triSrc triDst
    triSrcDst_adj triArrows_inj triArrows_surj

private theorem triEdgeBasis_apply (i : Fin 3) :
    triEdgeBasis i = invOneElem isLoopless_triangleDigraph (triSrcDst_adj i) :=
  invOneBasisOfArrows_apply isLoopless_triangleDigraph triSrcDst_adj triArrows_inj
    triArrows_surj i

private def triPath012 : RegularPath (Fin 3) 2 :=
  ⟨![0, 1, 2], ElementaryPath.isRegular_iff.mpr fun k ↦ by fin_cases k <;> decide⟩

private theorem triPath012_eq_of_allowed {γ : RegularPath (Fin 3) 2}
    (hγ : γ ∈ (triangleDigraph.pathComplex isLoopless_triangleDigraph).allowed 2) :
    γ = triPath012 := by
  have hadj := (Digraph.mem_pathComplex_allowed_iff (G := triangleDigraph)
    (hG := isLoopless_triangleDigraph)).mp hγ
  have h0 : (γ.1 0).1 < (γ.1 1).1 := hadj 0
  have h1 : (γ.1 1).1 < (γ.1 2).1 := hadj 1
  have h2 := (γ.1 2).2
  exact RegularPath.ext fun k ↦ by
    fin_cases k <;> exact Fin.ext (by simp [triPath012]; omega)

private theorem triPath012_mem_allowed :
    triPath012 ∈ (triangleDigraph.pathComplex isLoopless_triangleDigraph).allowed 2 := by
  rw [Digraph.mem_pathComplex_allowed_iff]
  intro k; fin_cases k <;> simp [triPath012, triangleDigraph_adj]

private noncomputable def triTwoElem :
    (triangleDigraph.pathComplex isLoopless_triangleDigraph).invariantSubmodule ℝ 2 :=
  ⟨regBasisElem ℝ triPath012, by
    rw [PathComplex.mem_invariantSubmodule_succ]
    refine ⟨PathComplex.regBasisElem_mem_allowedSubmodule _ triPath012_mem_allowed, ?_⟩
    rw [regularBoundary_regBasisElem_one (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) triPath012 rfl rfl rfl]
    refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_ <;>
      exact PathComplex.regBasisElem_mem_allowedSubmodule _
        ((Digraph.mem_pathComplex_allowed_iff (G := triangleDigraph)
          (hG := isLoopless_triangleDigraph)).mpr fun k ↦ by
            fin_cases k; simp [triangleDigraph_adj])⟩

private theorem triTwoElem_coe :
    (triTwoElem : RegularPathSpace ℝ (Fin 3) 2) = regBasisElem ℝ triPath012 := rfl

private theorem triTwoElem_boundary :
    (((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).d 2 1).hom
        triTwoElem =
      triEdgeBasis 1 - triEdgeBasis 2 + triEdgeBasis 0 := by
  let hG := isLoopless_triangleDigraph
  let P := triangleDigraph.pathComplex hG
  have hd : ((P.chainComplex ℝ).d ((1 : ℕ) + 1 : ℤ) (1 : ℕ)).hom triTwoElem =
      P.invariantBoundary ℝ 1 triTwoElem :=
    congrArg (fun f ↦ f.hom triTwoElem) (P.chainComplex_d_succ ℝ 1)
  change ((P.chainComplex ℝ).d ((1 : ℕ) + 1 : ℤ) (1 : ℕ)).hom triTwoElem = _
  have hinv : P.invariantBoundary ℝ 1 triTwoElem =
      invOneElem hG (triSrcDst_adj 1) - invOneElem hG (triSrcDst_adj 2) +
        invOneElem hG (triSrcDst_adj 0) := by
    apply Subtype.ext
    rw [PathComplex.invariantBoundary_coe, Submodule.coe_add, Submodule.coe_sub,
      triTwoElem_coe, invOneElem_coe, invOneElem_coe, invOneElem_coe]
    exact regularBoundary_regBasisElem_one (by decide) (by decide) (by decide)
      triPath012 rfl rfl rfl
  rw [hd, hinv, triEdgeBasis_apply, triEdgeBasis_apply, triEdgeBasis_apply]
  rfl

private noncomputable def triTwoBasis :
    Module.Basis (Fin 1) ℝ
      (((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).X 2) :=
  Module.Basis.mk
    (v := fun _ : Fin 1 ↦
      (triTwoElem :
        ((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).X 2))
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Fin.eq_zero i]; rw [Fin.sum_univ_one] at hg
      have hg' : g 0 • triTwoElem = 0 := hg
      have h0 := congrArg (fun x :
          (triangleDigraph.pathComplex isLoopless_triangleDigraph).invariantSubmodule ℝ 2 ↦
        x.1 triPath012) hg'
      rw [Submodule.coe_smul_of_tower, Finsupp.smul_apply, triTwoElem_coe,
        regBasisElem_self, smul_eq_mul, mul_one, Submodule.coe_zero, Finsupp.zero_apply] at h0
      exact h0)
    (fun x _ ↦ by
      let P := triangleDigraph.pathComplex isLoopless_triangleDigraph
      let x' : P.invariantSubmodule ℝ 2 := x
      have hx : x' = x'.1 triPath012 • triTwoElem := by
        apply Subtype.ext; ext γ
        by_cases hγ : γ ∈ P.allowed 2
        · have htri := triPath012_eq_of_allowed hγ
          subst htri
          rw [Submodule.coe_smul_of_tower, Finsupp.smul_apply, triTwoElem_coe,
            regBasisElem_self, smul_eq_mul, mul_one]
        · have hne : triPath012 ≠ γ := fun h ↦ hγ (h ▸ triPath012_mem_allowed)
          have hz := (PathComplex.mem_allowedSubmodule_iff P).mp
            (PathComplex.invariantSubmodule_le_allowedSubmodule P ℝ 2 x'.2) γ hγ
          rw [hz, Submodule.coe_smul_of_tower, Finsupp.smul_apply, triTwoElem_coe,
            regBasisElem_of_ne hne, smul_zero]
      have hx' : x = x'.1 triPath012 • (triTwoElem :
          ((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).X 2) := hx
      rw [hx']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

private theorem triTwoBasis_apply (k : Fin 1) :
    triTwoBasis k =
      (triTwoElem :
        ((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).X 2) :=
  Module.Basis.mk_apply _ _ k

private theorem orthonormal_triTwoBasis :
    Orthonormal ℝ (fun k : Fin 1 ↦
      (EquippedTerm.ofChain (triTwoBasis k) :
        EquippedTerm
          (triangleDigraph.pathComplex isLoopless_triangleDigraph).stdInnerStructure 2)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    inner_ofChain, triTwoBasis_apply, PathComplex.stdInnerStructure_ofNat_inner, triTwoElem_coe]
  exact regStdPairing_regBasisElem_self _

/-- `dim Ω_0(triangleDigraph) = 3`. -/
theorem finrank_invariantSubmodule_triangleDigraph_zero :
    Module.finrank ℝ
      ((triangleDigraph.pathComplex isLoopless_triangleDigraph).invariantSubmodule ℝ 0) = 3 := by
  rw [← finrank_chainComplex_X_ofNat _ 0]
  simpa using finrank_eq_card_basis (invZeroBasis isLoopless_triangleDigraph)

/-- `dim Ω_1(triangleDigraph) = 3`. -/
theorem finrank_invariantSubmodule_triangleDigraph_one :
    Module.finrank ℝ
      ((triangleDigraph.pathComplex isLoopless_triangleDigraph).invariantSubmodule ℝ 1) = 3 := by
  rw [← finrank_chainComplex_X_ofNat _ 1]
  simpa using finrank_eq_card_basis triEdgeBasis

/-- `dim Ω_2(triangleDigraph) = 1`. -/
theorem finrank_invariantSubmodule_triangleDigraph_two :
    Module.finrank ℝ
      ((triangleDigraph.pathComplex isLoopless_triangleDigraph).invariantSubmodule ℝ 2) = 1 := by
  rw [← finrank_chainComplex_X_ofNat _ 2]
  simpa using finrank_eq_card_basis triTwoBasis

/-- `dim Ω_p(triangleDigraph) = 0` for all `p ≥ 3`. -/
theorem finrank_invariantSubmodule_triangleDigraph_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    Module.finrank ℝ
      ((triangleDigraph.pathComplex isLoopless_triangleDigraph).invariantSubmodule ℝ p) = 0 :=
  have := subsingleton_invariantSubmodule_of_eq_bot
    (invariantSubmodule_triangleDigraph_eq_bot_of_three_le hp)
  Module.finrank_zero_of_subsingleton

private theorem triangleDigraph_d2_injective :
    Function.Injective
      (((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).d 2 1).hom := by
  rw [injective_iff_map_eq_zero]; intro x hx
  rw [← triTwoBasis.sum_repr x, Fin.sum_univ_one] at hx ⊢
  rw [map_smul, triTwoBasis_apply 0, triTwoElem_boundary] at hx
  have h2 := congrArg (fun v ↦ triEdgeBasis.repr v 2) hx
  simp only [map_smul, map_add, map_sub, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h2
  have hc : triTwoBasis.repr x 0 = 0 := by norm_num at h2; linarith
  rw [hc, zero_smul]

private theorem finrank_boundaries_triangleDigraph_one :
    Module.finrank ℝ
      (boundariesSubspace
        ((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ) 1) = 1 := by
  let P := triangleDigraph.pathComplex isLoopless_triangleDigraph
  rw [boundariesSubspace_def, show (1 : ℤ) + 1 = 2 from rfl,
    LinearMap.finrank_range_of_inj triangleDigraph_d2_injective]
  change Module.finrank ℝ ((P.chainComplex ℝ).X ((2 : ℕ) : ℤ)) = 1
  rw [finrank_chainComplex_X_ofNat, finrank_invariantSubmodule_triangleDigraph_two]

private noncomputable def triB0Vec (k : Fin 2) :
    ((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).X 0 :=
  (((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).d 1 0).hom
    (triEdgeBasis ⟨k.1, by omega⟩)

private theorem triB0Vec_apply (k : Fin 2) :
    triB0Vec k = (1 : ℝ) •
      (invZeroBasis isLoopless_triangleDigraph ⟨k.1 + 1, by omega⟩ -
        invZeroBasis isLoopless_triangleDigraph ⟨k.1, by omega⟩) := by
  change (((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).d 1 0).hom
    (invOneBasisOfArrows isLoopless_triangleDigraph triSrc triDst triSrcDst_adj
      triArrows_inj triArrows_surj ⟨k.1, by omega⟩) = _
  rw [boundary_invOneBasisOfArrows]
  fin_cases k <;> simp [triSrc, triDst]

private theorem triB0_span :
    Submodule.span ℝ (Set.range triB0Vec) =
      LinearMap.range
        (((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).d 1 0).hom := by
  let C := (triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩; exact ⟨triEdgeBasis ⟨k.1, by omega⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    rw [← triEdgeBasis.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · change (C.d 1 0).hom (triEdgeBasis 2) ∈ _
      have h2 : (C.d 1 0).hom (triEdgeBasis 2) = triB0Vec 0 + triB0Vec 1 := by
        rw [triB0Vec_apply 0, triB0Vec_apply 1]
        change (C.d 1 0).hom
          (invOneBasisOfArrows isLoopless_triangleDigraph triSrc triDst triSrcDst_adj
            triArrows_inj triArrows_surj 2) = _
        rw [boundary_invOneBasisOfArrows]
        simp [triSrc, triDst]
      rw [h2]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)

private theorem finrank_boundaries_triangleDigraph_zero :
    Module.finrank ℝ
      (boundariesSubspace
        ((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ) 0) = 2 := by
  have hli := (degreeZero_line_det_and_li isLoopless_triangleDigraph (fun _ ↦ 1)
    (fun _ ↦ by norm_num) triB0Vec triB0Vec_apply).2
  rw [boundariesSubspace_def, show (0 : ℤ) + 1 = 1 from rfl, ← triB0_span,
    finrank_span_eq_card hli, Fintype.card_fin]

/-- `dim H_0(triangleDigraph) = 1`. -/
theorem finrank_homology_triangleDigraph_zero :
    Module.finrank ℝ
      ((triangleDigraph.pathComplex isLoopless_triangleDigraph).pathHomology ℝ 0) = 1 := by
  have hd := finrank_pathHomology_zero_add_b0
    (triangleDigraph.pathComplex isLoopless_triangleDigraph)
  rw [finrank_invariantSubmodule_triangleDigraph_zero,
    finrank_boundaries_triangleDigraph_zero] at hd
  omega

/-- `dim H_p(triangleDigraph) = 0` for all `p ≥ 1`. -/
theorem finrank_homology_triangleDigraph_of_one_le {p : ℕ} (hp : 1 ≤ p) :
    Module.finrank ℝ
      ((triangleDigraph.pathComplex isLoopless_triangleDigraph).pathHomology ℝ p) = 0 := by
  let P := triangleDigraph.pathComplex isLoopless_triangleDigraph
  by_cases hp1 : p = 1
  · subst hp1
    have hd := finrank_pathHomology_succ_add P 0
    change Module.finrank ℝ (P.invariantSubmodule ℝ 1) =
      Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 1) +
        Module.finrank ℝ (P.pathHomology ℝ 1) +
        Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 0) at hd
    rw [finrank_invariantSubmodule_triangleDigraph_one, finrank_boundaries_triangleDigraph_one,
      finrank_boundaries_triangleDigraph_zero] at hd
    change Module.finrank ℝ (P.pathHomology ℝ 1) = 0; omega
  · by_cases hp2 : p = 2
    · subst hp2
      have hd := finrank_pathHomology_succ_add P 1
      change Module.finrank ℝ (P.invariantSubmodule ℝ 2) =
        Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 2) +
          Module.finrank ℝ (P.pathHomology ℝ 2) +
          Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 1) at hd
      rw [finrank_invariantSubmodule_triangleDigraph_two,
        finrank_boundaries_triangleDigraph_one] at hd
      change Module.finrank ℝ (P.pathHomology ℝ 2) = 0; omega
    · exact finrank_pathHomology_eq_zero_of_subsingleton
        (subsingleton_invariantSubmodule_of_eq_bot
          (invariantSubmodule_triangleDigraph_eq_bot_of_three_le (by omega)))

/-- Euler characteristic `χ(triangleDigraph) = 1`. -/
theorem eulerChar_triangleDigraph :
    ((triangleDigraph.pathComplex isLoopless_triangleDigraph).chainComplex ℝ).eulerChar = 1 := by
  rw [eulerChar_pathComplex_eq_sum _ 2 fun p hp ↦
    subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_triangleDigraph_eq_bot_of_three_le hp),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    finrank_invariantSubmodule_triangleDigraph_zero,
    finrank_invariantSubmodule_triangleDigraph_one,
    finrank_invariantSubmodule_triangleDigraph_two]
  norm_num

/-- Standard Reidemeister torsion of `triangleDigraph`: `τ = √3` (`Torsione.tex`, Example 3.10). -/
theorem pathStdReidemeisterTorsion_triangleDigraph :
    pathStdReidemeisterTorsion (triangleDigraph.pathComplex isLoopless_triangleDigraph) =
      Real.sqrt 3 := by
  let hG := isLoopless_triangleDigraph
  let P := triangleDigraph.pathComplex hG; let C := P.chainComplex ℝ
  let ι := P.stdInnerStructure
  have hsubH1 : Subsingleton (harmonicSubspace C ι 1) := finrank_zero_iff.mp <| by
    rw [finrank_harmonicSubspace]
    change Module.finrank ℝ (C.homology ((1 : ℕ) : ℤ)) = 0
    rw [finrank_chainComplex_homology_ofNat]
    exact finrank_homology_triangleDigraph_of_one_le le_rfl
  have hdeg0 := degreeZero_line_det_and_li hG (fun _ ↦ 1) (fun _ ↦ by norm_num)
    triB0Vec triB0Vec_apply
  let b₀ : Module.Basis (Fin 2) ℝ (LinearMap.range (C.d 1 0).hom) :=
    (Module.Basis.span hdeg0.2).map (LinearEquiv.ofEq _ _ triB0_span)
  have hb₀ : ∀ k : Fin 2, (b₀ k : C.X 0) = triB0Vec k := fun k ↦ by
    simp [b₀, Module.Basis.map_apply, Module.Basis.span_apply]
  let b₁ : Module.Basis (Fin 1) ℝ (LinearMap.range (C.d 2 1).hom) :=
    triTwoBasis.map (LinearEquiv.ofInjective (C.d 2 1).hom triangleDigraph_d2_injective)
  have hb₁ : ∀ k : Fin 1, (b₁ k : C.X 1) = (C.d 2 1).hom triTwoElem := fun k ↦ by
    rw [Fin.eq_zero k]
    simp only [b₁, Module.Basis.map_apply, triTwoBasis_apply 0]
    rfl
  let s₀ : Fin 2 → C.X 1 := fun k ↦ triEdgeBasis ⟨k.1, by omega⟩
  have hs₀ : ∀ k : Fin 2, (C.d 1 0).hom (s₀ k) = b₀ k := fun k ↦
    (hb₀ k).symm
  let s₁ : Fin 1 → C.X 2 := fun k ↦ triTwoBasis k
  have hs₁ : ∀ k : Fin 1, (C.d 2 1).hom (s₁ k) = b₁ k := fun k ↦ by
    rw [hb₁ k]
    exact congrArg (C.d 2 1).hom (triTwoBasis_apply k)
  let harm₀ := constZeroHarmonicBasis hG finrank_homology_triangleDigraph_zero
  change pathStdReidemeisterTorsion P = Real.sqrt 3
  rw [pathStdReidemeisterTorsion_of_le_two P
    (fun p hp ↦ subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_triangleDigraph_eq_bot_of_three_le hp))
    (finrank_homology_triangleDigraph_of_one_le (by decide))
    (rfl : 3 = 2 + 1) (rfl : 3 = 1 + 0 + 2) (rfl : 1 = 1)
    (invZeroBasis hG) triEdgeBasis triTwoBasis
    (orthonormal_invZeroBasis hG) (orthonormal_invOneBasisOfArrows hG _ _ _)
    orthonormal_triTwoBasis
    harm₀ (basisEmptyOfSubsingleton hsubH1)
    (orthonormal_constZeroHarmonicBasis hG finrank_homology_triangleDigraph_zero)
    (by rw [orthonormal_iff_ite]; intro a; exact Fin.elim0 a)
    b₀ b₁ s₀ hs₀ s₁ hs₁]
  have hdet0 : |(invZeroBasis hG).det
      (Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ (harm₀ k).1) ∘ Fin.cast rfl)| =
      Real.sqrt 3 := by
    have hfun : Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ (harm₀ k).1) =
        Fin.append triB0Vec (fun _ : Fin 1 ↦ constZeroChain hG) := by
      funext k
      refine Fin.addCases (m := 2) (n := 1) (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [hb₀]
      · simp [harm₀, constZeroHarmonicBasis_apply]
    rw [hfun]
    exact hdeg0.1
  have hdet1 : |triEdgeBasis.det
      (Fin.append (Fin.append (fun k ↦ (b₁ k : C.X 1))
        (fun k ↦ (basisEmptyOfSubsingleton hsubH1 k).1)) s₀ ∘ Fin.cast rfl)| = 1 := by
    rw [Module.Basis.det_apply]
    have hmat : triEdgeBasis.toMatrix
        (Fin.append (Fin.append (fun k ↦ (b₁ k : C.X 1))
          (fun k ↦ (basisEmptyOfSubsingleton hsubH1 k).1)) s₀ ∘ Fin.cast rfl) =
        !![1, 1, 0; 1, 0, 1; -1, 0, 0] := by
      ext i j; rw [Module.Basis.toMatrix_apply]
      fin_cases j
      · change triEdgeBasis.repr (b₁ 0 : C.X 1) i = _
        rw [hb₁ 0, triTwoElem_boundary]
        fin_cases i <;> simp
      · change triEdgeBasis.repr (s₀ 0) i = _
        fin_cases i <;> simp [s₀]
      · change triEdgeBasis.repr (s₀ 1) i = _
        fin_cases i <;> simp [s₀]
    rw [hmat, Matrix.det_fin_three]; norm_num
  have hdet2 : |triTwoBasis.det (s₁ ∘ Fin.cast rfl)| = 1 := by
    change |triTwoBasis.det triTwoBasis| = 1; rw [Module.Basis.det_self, abs_one]
  rw [hdet0, hdet1, hdet2]; norm_num

/-- Standard analytic torsion of `triangleDigraph`: `T = √3`. -/
theorem pathStdAnalyticTorsion_triangleDigraph :
    pathStdAnalyticTorsion (triangleDigraph.pathComplex isLoopless_triangleDigraph) =
      Real.sqrt 3 := by
  rw [← pathStdReidemeisterTorsion_eq_analytic hasBoundedInvariant_triangleDigraph,
    pathStdReidemeisterTorsion_triangleDigraph]

/-- Normalized Reidemeister torsion of `triangleDigraph`: `τ' = √(3 / 2)`
(`Torsione.tex`, Example 3.10). -/
theorem pathNormReidemeisterTorsion_triangleDigraph :
    pathNormReidemeisterTorsion (triangleDigraph.pathComplex isLoopless_triangleDigraph) =
      Real.sqrt (3 / 2) := by
  rw [pathNorm_eq_std_mul_inv_sqrt2 _
      (fun _ hp ↦ subsingleton_invariantSubmodule_of_eq_bot
        (invariantSubmodule_triangleDigraph_eq_bot_of_three_le hp))
      finrank_invariantSubmodule_triangleDigraph_two
      (finrank_homology_triangleDigraph_of_one_le (by decide)),
    pathStdReidemeisterTorsion_triangleDigraph, Real.sqrt_div (by norm_num), div_eq_mul_inv]

/-- Normalized analytic torsion of `triangleDigraph`: `T' = √(3 / 2)`. -/
theorem pathNormAnalyticTorsion_triangleDigraph :
    pathNormAnalyticTorsion (triangleDigraph.pathComplex isLoopless_triangleDigraph) =
      Real.sqrt (3 / 2) := by
  rw [← pathNormReidemeisterTorsion_eq_analytic hasBoundedInvariant_triangleDigraph,
    pathNormReidemeisterTorsion_triangleDigraph]

end TriangleDigraph

section SquareDigraph

/-- The square digraph on `Fin 4` with directed edges `0 → 1`, `0 → 2`, `1 → 3`, and `2 → 3`
(`Torsione.tex`, Example 3.11). -/
def squareDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

theorem squareDigraph_def :
    squareDigraph =
      ⟨fun u v : Fin 4 ↦
        (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩ := by rfl

@[simp] theorem squareDigraph_adj (u v : Fin 4) :
    squareDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := Iff.rfl

/-- `squareDigraph` is loopless. -/
theorem isLoopless_squareDigraph : squareDigraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro v; fin_cases v <;> simp

/-- Explicit isomorphism between `squareDigraph` and the Cartesian box square `I □ I`. -/
def squareIsoIntervalBoxSq :
    squareDigraph.Iso (intervalDigraph.boxProd intervalDigraph) where
  toFun
    | 0 => (0, 0)
    | 1 => (1, 0)
    | 2 => (0, 1)
    | 3 => (1, 1)
  invFun
    | (0, 0) => 0
    | (1, 0) => 1
    | (0, 1) => 2
    | (1, 1) => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> simp [Digraph.boxProd_adj]

/-- `squareDigraph` is isomorphic to `intervalDigraph.boxProd intervalDigraph`. -/
theorem squareDigraph_iso_intervalBoxSq :
    Nonempty (squareDigraph.Iso (intervalDigraph.boxProd intervalDigraph)) :=
  ⟨squareIsoIntervalBoxSq⟩

private def sqLevel : Fin 4 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

private theorem sqLevel_lt_of_adj {u v : Fin 4} (h : squareDigraph.Adj u v) :
    sqLevel u < sqLevel v := by
  fin_cases u <;> fin_cases v <;> simp [squareDigraph_adj] at h <;> decide

private theorem allowed_squareDigraph_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    (squareDigraph.pathComplex isLoopless_squareDigraph).allowed p = ∅ := by
  ext γ; simp only [Set.mem_empty_iff_false, iff_false, Digraph.mem_pathComplex_allowed_iff]
  intro h
  have h0 : sqLevel (γ.1 ⟨0, by omega⟩) < sqLevel (γ.1 ⟨1, by omega⟩) :=
    sqLevel_lt_of_adj (h ⟨0, by omega⟩)
  have h1 : sqLevel (γ.1 ⟨1, by omega⟩) < sqLevel (γ.1 ⟨2, by omega⟩) :=
    sqLevel_lt_of_adj (h ⟨1, by omega⟩)
  have h2 : sqLevel (γ.1 ⟨2, by omega⟩) < sqLevel (γ.1 ⟨3, by omega⟩) :=
    sqLevel_lt_of_adj (h ⟨2, by omega⟩)
  have hle : sqLevel (γ.1 ⟨3, by omega⟩) ≤ 2 := by
    generalize γ.1 ⟨3, by omega⟩ = w; fin_cases w <;> decide
  omega

/-- For `squareDigraph`, `Ω_p = ⊥` for all `p ≥ 3`. -/
theorem invariantSubmodule_squareDigraph_eq_bot_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    (squareDigraph.pathComplex isLoopless_squareDigraph).invariantSubmodule ℝ p = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]; ext γ
  exact (PathComplex.mem_allowedSubmodule_iff _).mp
    (PathComplex.invariantSubmodule_le_allowedSubmodule _ ℝ p hv) γ
    (by simp [allowed_squareDigraph_of_three_le hp])

/-- `squareDigraph` has bounded `∂`-invariant chains over `ℝ`. -/
theorem hasBoundedInvariant_squareDigraph :
    (squareDigraph.pathComplex isLoopless_squareDigraph).HasBoundedInvariant ℝ :=
  PathComplex.hasBoundedInvariant_of_allowed_empty_above ℝ 2 fun _ hp ↦
    allowed_squareDigraph_of_three_le hp

private def sqSrc : Fin 4 → Fin 4 := ![0, 0, 1, 2]
private def sqDst : Fin 4 → Fin 4 := ![1, 2, 3, 3]

private theorem sqSrcDst_adj (i : Fin 4) : squareDigraph.Adj (sqSrc i) (sqDst i) := by
  fin_cases i <;> simp [sqSrc, sqDst, squareDigraph_adj]

private theorem sqArrows_inj : Function.Injective fun i : Fin 4 ↦ (sqSrc i, sqDst i) :=
  fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [sqSrc, sqDst] at h ⊢

private theorem sqArrows_surj (a b : Fin 4) (h : squareDigraph.Adj a b) :
    ∃ i : Fin 4, sqSrc i = a ∧ sqDst i = b := by
  fin_cases a <;> fin_cases b <;> simp [squareDigraph_adj] at h
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩
  · exact ⟨3, rfl, rfl⟩

private noncomputable def sqEdgeBasis :=
  invOneBasisOfArrows isLoopless_squareDigraph sqSrc sqDst
    sqSrcDst_adj sqArrows_inj sqArrows_surj

private theorem sqEdgeBasis_apply (i : Fin 4) :
    sqEdgeBasis i = invOneElem isLoopless_squareDigraph (sqSrcDst_adj i) :=
  invOneBasisOfArrows_apply isLoopless_squareDigraph sqSrcDst_adj sqArrows_inj sqArrows_surj i

private def sqPath013 : RegularPath (Fin 4) 2 :=
  ⟨![0, 1, 3], ElementaryPath.isRegular_iff.mpr fun k ↦ by fin_cases k <;> decide⟩

private def sqPath023 : RegularPath (Fin 4) 2 :=
  ⟨![0, 2, 3], ElementaryPath.isRegular_iff.mpr fun k ↦ by fin_cases k <;> decide⟩

private theorem sqPath013_ne_023 : sqPath013 ≠ sqPath023 := fun h ↦ by
  have := congrArg (fun γ : RegularPath (Fin 4) 2 ↦ γ.1 1) h; simp [sqPath013, sqPath023] at this

private theorem sqPath013_mem_allowed :
    sqPath013 ∈ (squareDigraph.pathComplex isLoopless_squareDigraph).allowed 2 :=
  (Digraph.mem_pathComplex_allowed_iff (G := squareDigraph)
    (hG := isLoopless_squareDigraph)).mpr fun k ↦ by
      fin_cases k <;> simp [sqPath013, squareDigraph_adj]

private theorem sqPath023_mem_allowed :
    sqPath023 ∈ (squareDigraph.pathComplex isLoopless_squareDigraph).allowed 2 :=
  (Digraph.mem_pathComplex_allowed_iff (G := squareDigraph)
    (hG := isLoopless_squareDigraph)).mpr fun k ↦ by
      fin_cases k <;> simp [sqPath023, squareDigraph_adj]

private theorem sqAllowed_two_cases {γ : RegularPath (Fin 4) 2}
    (hγ : γ ∈ (squareDigraph.pathComplex isLoopless_squareDigraph).allowed 2) :
    γ = sqPath013 ∨ γ = sqPath023 := by
  have hadj := (Digraph.mem_pathComplex_allowed_iff (G := squareDigraph)
    (hG := isLoopless_squareDigraph)).mp hγ
  have h0 : squareDigraph.Adj (γ.1 0) (γ.1 1) := hadj 0
  have h1 : squareDigraph.Adj (γ.1 1) (γ.1 2) := hadj 1
  rcases h0 with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
  rcases h1 with ⟨hc', hd⟩ | ⟨hc', hd⟩ | ⟨hc', hd⟩ | ⟨hc', hd⟩
  all_goals
    try exact absurd (hc.symm.trans hc') (by decide)
  · left; exact RegularPath.ext fun k ↦ by fin_cases k <;> simp [sqPath013, ha, hc, hd]
  · right; exact RegularPath.ext fun k ↦ by fin_cases k <;> simp [sqPath023, ha, hc, hd]

private noncomputable def sqTwoElem :
    (squareDigraph.pathComplex isLoopless_squareDigraph).invariantSubmodule ℝ 2 :=
  ⟨regBasisElem ℝ sqPath013 - regBasisElem ℝ sqPath023, by
    rw [PathComplex.mem_invariantSubmodule_succ]
    refine ⟨Submodule.sub_mem _
      (PathComplex.regBasisElem_mem_allowedSubmodule _ sqPath013_mem_allowed)
      (PathComplex.regBasisElem_mem_allowedSubmodule _ sqPath023_mem_allowed), ?_⟩
    rw [map_sub,
      regularBoundary_regBasisElem_one (by decide : (0 : Fin 4) ≠ 1) (by decide : (1 : Fin 4) ≠ 3)
        (by decide : (0 : Fin 4) ≠ 3) sqPath013 rfl rfl rfl,
      regularBoundary_regBasisElem_one (by decide : (0 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 3)
        (by decide : (0 : Fin 4) ≠ 3) sqPath023 rfl rfl rfl]
    have hsimp : (regBasisElem ℝ (RegularPath.pair (by decide : (1 : Fin 4) ≠ 3)) -
          regBasisElem ℝ (RegularPath.pair (by decide : (0 : Fin 4) ≠ 3)) +
          regBasisElem ℝ (RegularPath.pair (by decide : (0 : Fin 4) ≠ 1))) -
        (regBasisElem ℝ (RegularPath.pair (by decide : (2 : Fin 4) ≠ 3)) -
          regBasisElem ℝ (RegularPath.pair (by decide : (0 : Fin 4) ≠ 3)) +
          regBasisElem ℝ (RegularPath.pair (by decide : (0 : Fin 4) ≠ 2))) =
        regBasisElem ℝ (RegularPath.pair (by decide : (0 : Fin 4) ≠ 1)) -
          regBasisElem ℝ (RegularPath.pair (by decide : (0 : Fin 4) ≠ 2)) +
          regBasisElem ℝ (RegularPath.pair (by decide : (1 : Fin 4) ≠ 3)) -
          regBasisElem ℝ (RegularPath.pair (by decide : (2 : Fin 4) ≠ 3)) := by abel
    rw [hsimp]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
      exact PathComplex.regBasisElem_mem_allowedSubmodule _
        ((Digraph.mem_pathComplex_allowed_iff (G := squareDigraph)
          (hG := isLoopless_squareDigraph)).mpr fun k ↦ by
            fin_cases k; simp [squareDigraph_adj])⟩

private theorem sqTwoElem_coe :
    (sqTwoElem : RegularPathSpace ℝ (Fin 4) 2) =
      regBasisElem ℝ sqPath013 - regBasisElem ℝ sqPath023 := rfl

private theorem sqTwoElem_boundary :
    (((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).d 2 1).hom sqTwoElem =
      sqEdgeBasis 0 - sqEdgeBasis 1 + sqEdgeBasis 2 - sqEdgeBasis 3 := by
  let hG := isLoopless_squareDigraph
  let P := squareDigraph.pathComplex hG
  have hd : ((P.chainComplex ℝ).d ((1 : ℕ) + 1 : ℤ) (1 : ℕ)).hom sqTwoElem =
      P.invariantBoundary ℝ 1 sqTwoElem :=
    congrArg (fun f ↦ f.hom sqTwoElem) (P.chainComplex_d_succ ℝ 1)
  change ((P.chainComplex ℝ).d ((1 : ℕ) + 1 : ℤ) (1 : ℕ)).hom sqTwoElem = _
  have hinv : P.invariantBoundary ℝ 1 sqTwoElem =
      invOneElem hG (sqSrcDst_adj 0) - invOneElem hG (sqSrcDst_adj 1) +
        invOneElem hG (sqSrcDst_adj 2) - invOneElem hG (sqSrcDst_adj 3) := by
    apply Subtype.ext
    rw [PathComplex.invariantBoundary_coe, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_sub, sqTwoElem_coe, invOneElem_coe, invOneElem_coe, invOneElem_coe,
      invOneElem_coe, map_sub,
      regularBoundary_regBasisElem_one (by decide : (0 : Fin 4) ≠ 1) (by decide : (1 : Fin 4) ≠ 3)
        (by decide : (0 : Fin 4) ≠ 3) sqPath013 rfl rfl rfl,
      regularBoundary_regBasisElem_one (by decide : (0 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 3)
        (by decide : (0 : Fin 4) ≠ 3) sqPath023 rfl rfl rfl]
    have hp0 : RegularPath.pair (hG.ne_of_adj (sqSrcDst_adj 0)) =
        RegularPath.pair (by decide : (0 : Fin 4) ≠ 1) := rfl
    have hp1 : RegularPath.pair (hG.ne_of_adj (sqSrcDst_adj 1)) =
        RegularPath.pair (by decide : (0 : Fin 4) ≠ 2) := rfl
    have hp2 : RegularPath.pair (hG.ne_of_adj (sqSrcDst_adj 2)) =
        RegularPath.pair (by decide : (1 : Fin 4) ≠ 3) := rfl
    have hp3 : RegularPath.pair (hG.ne_of_adj (sqSrcDst_adj 3)) =
        RegularPath.pair (by decide : (2 : Fin 4) ≠ 3) := rfl
    rw [hp0, hp1, hp2, hp3]
    abel_nf
  rw [hd, hinv, sqEdgeBasis_apply, sqEdgeBasis_apply, sqEdgeBasis_apply, sqEdgeBasis_apply]
  rfl

private noncomputable def sqTwoUnit :
    (squareDigraph.pathComplex isLoopless_squareDigraph).invariantSubmodule ℝ 2 :=
  (Real.sqrt 2)⁻¹ • sqTwoElem

private theorem sqTwoElem_inner_self :
    ((squareDigraph.pathComplex isLoopless_squareDigraph).stdInnerStructure 2).inner
      sqTwoElem sqTwoElem = 2 := by
  rw [PathComplex.stdInnerStructure_ofNat_inner, sqTwoElem_coe]
  simp only [map_sub, LinearMap.sub_apply, regStdPairing_regBasisElem_self,
    regStdPairing_regBasisElem_of_ne sqPath013_ne_023,
    regStdPairing_regBasisElem_of_ne sqPath013_ne_023.symm]
  norm_num

private theorem sqTwoUnit_inner_self :
    ((squareDigraph.pathComplex isLoopless_squareDigraph).stdInnerStructure 2).inner
      sqTwoUnit sqTwoUnit = 1 := by
  have hu : (sqTwoUnit : RegularPathSpace ℝ (Fin 4) 2) =
      (Real.sqrt 2)⁻¹ • (sqTwoElem : RegularPathSpace ℝ (Fin 4) 2) := rfl
  rw [PathComplex.stdInnerStructure_ofNat_inner, hu, map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, ← PathComplex.stdInnerStructure_ofNat_inner, sqTwoElem_inner_self]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]; linarith

private noncomputable def sqTwoBasis :
    Module.Basis (Fin 1) ℝ
      (((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).X 2) :=
  Module.Basis.mk
    (v := fun _ : Fin 1 ↦
      (sqTwoUnit :
        ((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).X 2))
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Fin.eq_zero i]; rw [Fin.sum_univ_one] at hg
      have hg' : g 0 • sqTwoUnit = 0 := hg
      have h0 := congrArg (fun x :
          (squareDigraph.pathComplex isLoopless_squareDigraph).invariantSubmodule ℝ 2 ↦
        x.1 sqPath013) hg'
      rw [Submodule.coe_smul_of_tower, Finsupp.smul_apply, smul_eq_mul, Submodule.coe_zero,
        Finsupp.zero_apply] at h0
      have hu : sqTwoUnit.1 sqPath013 = (Real.sqrt 2)⁻¹ := by
        change ((Real.sqrt 2)⁻¹ • sqTwoElem).1 sqPath013 = _
        rw [Submodule.coe_smul_of_tower, Finsupp.smul_apply, sqTwoElem_coe, Finsupp.sub_apply,
          regBasisElem_self, regBasisElem_of_ne sqPath013_ne_023.symm, sub_zero, smul_eq_mul,
          mul_one]
      rw [hu] at h0
      exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (by positivity)))
    (fun x _ ↦ by
      let P := squareDigraph.pathComplex isLoopless_squareDigraph
      let x' : P.invariantSubmodule ℝ 2 := x
      rcases (PathComplex.mem_invariantSubmodule_succ P).mp x'.2 with ⟨hx_all, hdx_all⟩
      have hx_eq : x'.1 = x'.1 sqPath013 • regBasisElem ℝ sqPath013 +
          x'.1 sqPath023 • regBasisElem ℝ sqPath023 := by
        ext γ
        by_cases hγ : γ ∈ P.allowed 2
        · rcases sqAllowed_two_cases hγ with rfl | rfl
          · simp [regBasisElem_of_ne sqPath013_ne_023.symm]
          · simp [regBasisElem_of_ne sqPath013_ne_023]
        · have h1 : sqPath013 ≠ γ := fun h ↦ hγ (h ▸ sqPath013_mem_allowed)
          have h2 : sqPath023 ≠ γ := fun h ↦ hγ (h ▸ sqPath023_mem_allowed)
          simp [(PathComplex.mem_allowedSubmodule_iff P).mp hx_all γ hγ,
            regBasisElem_of_ne h1, regBasisElem_of_ne h2]
      let p03 : RegularPath (Fin 4) 1 := RegularPath.pair (by decide : (0 : Fin 4) ≠ 3)
      have hp03_not : p03 ∉ P.allowed 1 := by
        rw [Digraph.mem_pathComplex_allowed_iff]; intro h
        have h0 := h 0; simp [p03, squareDigraph_adj] at h0
      have hdx0 : regularBoundary ℝ (Fin 4) 1 x'.1 p03 = 0 :=
        (PathComplex.mem_allowedSubmodule_iff P).mp hdx_all p03 hp03_not
      rw [hx_eq, map_add, map_smul, map_smul,
        regularBoundary_regBasisElem_one (by decide : (0 : Fin 4) ≠ 1)
          (by decide : (1 : Fin 4) ≠ 3) (by decide : (0 : Fin 4) ≠ 3) sqPath013 rfl rfl rfl,
        regularBoundary_regBasisElem_one (by decide : (0 : Fin 4) ≠ 2)
          (by decide : (2 : Fin 4) ≠ 3) (by decide : (0 : Fin 4) ≠ 3) sqPath023 rfl rfl rfl]
        at hdx0
      have hne13 : RegularPath.pair (by decide : (1 : Fin 4) ≠ 3) ≠ p03 := fun h ↦ by
        have := congrArg (fun γ : RegularPath (Fin 4) 1 ↦ γ.1 0) h; simp [p03] at this
      have hne01 : RegularPath.pair (by decide : (0 : Fin 4) ≠ 1) ≠ p03 := fun h ↦ by
        have := congrArg (fun γ : RegularPath (Fin 4) 1 ↦ γ.1 1) h; simp [p03] at this
      have hne23 : RegularPath.pair (by decide : (2 : Fin 4) ≠ 3) ≠ p03 := fun h ↦ by
        have := congrArg (fun γ : RegularPath (Fin 4) 1 ↦ γ.1 0) h; simp [p03] at this
      have hne02 : RegularPath.pair (by decide : (0 : Fin 4) ≠ 2) ≠ p03 := fun h ↦ by
        have := congrArg (fun γ : RegularPath (Fin 4) 1 ↦ γ.1 1) h; simp [p03] at this
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
        regBasisElem_of_ne hne13, regBasisElem_of_ne hne01, regBasisElem_of_ne hne23,
        regBasisElem_of_ne hne02,
        show RegularPath.pair (by decide : (0 : Fin 4) ≠ 3) = p03 from rfl,
        regBasisElem_self] at hdx0
      have hcoeff : x'.1 sqPath023 = -x'.1 sqPath013 := by linarith
      have hxeq : x' = (x'.1 sqPath013 * Real.sqrt 2) • sqTwoUnit :=
        Subtype.ext <| by
          have hrhs : ((x'.1 sqPath013 * Real.sqrt 2) • sqTwoUnit :
              RegularPathSpace ℝ (Fin 4) 2) =
              x'.1 sqPath013 • regBasisElem ℝ sqPath013 +
                (-x'.1 sqPath013) • regBasisElem ℝ sqPath023 := by
            change (x'.1 sqPath013 * Real.sqrt 2) • ((Real.sqrt 2)⁻¹ • sqTwoElem).1 = _
            rw [Submodule.coe_smul_of_tower, sqTwoElem_coe, smul_smul, mul_assoc,
              mul_inv_cancel₀ (by positivity), mul_one, smul_sub, neg_smul, sub_eq_add_neg]
          rw [Submodule.coe_smul_of_tower]
          exact (hx_eq.trans (by rw [hcoeff])).trans hrhs.symm
      have hxeq' : x = (x'.1 sqPath013 * Real.sqrt 2) • (sqTwoUnit :
          ((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).X 2) := hxeq
      rw [hxeq']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

private theorem sqTwoBasis_apply (k : Fin 1) :
    sqTwoBasis k =
      (sqTwoUnit :
        ((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).X 2) :=
  Module.Basis.mk_apply _ _ k

private theorem orthonormal_sqTwoBasis :
    Orthonormal ℝ (fun k : Fin 1 ↦
      (EquippedTerm.ofChain (sqTwoBasis k) :
        EquippedTerm
          (squareDigraph.pathComplex isLoopless_squareDigraph).stdInnerStructure 2)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    inner_ofChain, sqTwoBasis_apply]
  exact sqTwoUnit_inner_self

/-- `dim Ω_0(squareDigraph) = 4`. -/
theorem finrank_invariantSubmodule_squareDigraph_zero :
    Module.finrank ℝ
      ((squareDigraph.pathComplex isLoopless_squareDigraph).invariantSubmodule ℝ 0) = 4 := by
  rw [← finrank_chainComplex_X_ofNat _ 0]
  simpa using finrank_eq_card_basis (invZeroBasis isLoopless_squareDigraph)

/-- `dim Ω_1(squareDigraph) = 4`. -/
theorem finrank_invariantSubmodule_squareDigraph_one :
    Module.finrank ℝ
      ((squareDigraph.pathComplex isLoopless_squareDigraph).invariantSubmodule ℝ 1) = 4 := by
  rw [← finrank_chainComplex_X_ofNat _ 1]
  simpa using finrank_eq_card_basis sqEdgeBasis

/-- `dim Ω_2(squareDigraph) = 1`. -/
theorem finrank_invariantSubmodule_squareDigraph_two :
    Module.finrank ℝ
      ((squareDigraph.pathComplex isLoopless_squareDigraph).invariantSubmodule ℝ 2) = 1 := by
  rw [← finrank_chainComplex_X_ofNat _ 2]
  simpa using finrank_eq_card_basis sqTwoBasis

/-- `dim Ω_p(squareDigraph) = 0` for all `p ≥ 3`. -/
theorem finrank_invariantSubmodule_squareDigraph_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    Module.finrank ℝ
      ((squareDigraph.pathComplex isLoopless_squareDigraph).invariantSubmodule ℝ p) = 0 :=
  have := subsingleton_invariantSubmodule_of_eq_bot
    (invariantSubmodule_squareDigraph_eq_bot_of_three_le hp)
  Module.finrank_zero_of_subsingleton

private theorem squareDigraph_d2_injective :
    Function.Injective
      (((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).d 2 1).hom := by
  rw [injective_iff_map_eq_zero]; intro x hx
  rw [← sqTwoBasis.sum_repr x, Fin.sum_univ_one] at hx ⊢
  rw [map_smul, sqTwoBasis_apply 0] at hx
  have hunit : (((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).d 2 1).hom
      sqTwoUnit = (Real.sqrt 2)⁻¹ • (((squareDigraph.pathComplex
        isLoopless_squareDigraph).chainComplex ℝ).d 2 1).hom sqTwoElem :=
    map_smul _ (Real.sqrt 2)⁻¹ sqTwoElem
  rw [hunit, sqTwoElem_boundary] at hx
  have h1 := congrArg (fun v ↦ sqEdgeBasis.repr v 0) hx
  simp only [map_smul, map_add, map_sub, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h1
  norm_num at h1
  have hc : sqTwoBasis.repr x 0 = 0 := h1
  rw [hc, zero_smul]

private theorem finrank_boundaries_squareDigraph_one :
    Module.finrank ℝ
      (boundariesSubspace
        ((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ) 1) = 1 := by
  let P := squareDigraph.pathComplex isLoopless_squareDigraph
  rw [boundariesSubspace_def, show (1 : ℤ) + 1 = 2 from rfl,
    LinearMap.finrank_range_of_inj squareDigraph_d2_injective]
  change Module.finrank ℝ ((P.chainComplex ℝ).X ((2 : ℕ) : ℤ)) = 1
  rw [finrank_chainComplex_X_ofNat, finrank_invariantSubmodule_squareDigraph_two]

private noncomputable def sqB0Vec (k : Fin 3) :
    ((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).X 0 :=
  (((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).d 1 0).hom
    (sqEdgeBasis ⟨k.1, by omega⟩)

private theorem sqB0_det_and_li :
    |(invZeroBasis isLoopless_squareDigraph).det
        (Fin.append sqB0Vec (fun _ : Fin 1 ↦ constZeroChain isLoopless_squareDigraph) ∘
          Fin.cast rfl)| = 2 ∧
      LinearIndependent ℝ sqB0Vec := by
  let hG := isLoopless_squareDigraph
  let ω₀ := invZeroBasis hG
  let lineB0 : Fin 3 → ((squareDigraph.pathComplex hG).chainComplex ℝ).X 0 := fun k ↦
    (1 : ℝ) • (ω₀ ⟨k.1 + 1, by omega⟩ - ω₀ ⟨k.1, by omega⟩)
  have hline := (degreeZero_line_det_and_li hG (fun _ ↦ 1) (fun _ ↦ by norm_num)
    lineB0 (fun _ ↦ rfl)).1
  let u : Fin 4 → ((squareDigraph.pathComplex hG).chainComplex ℝ).X 0 :=
    Fin.append lineB0 (fun _ : Fin 1 ↦ constZeroChain hG) ∘ Fin.cast rfl
  let v : Fin 4 → ((squareDigraph.pathComplex hG).chainComplex ℝ).X 0 :=
    Fin.append sqB0Vec (fun _ : Fin 1 ↦ constZeroChain hG) ∘ Fin.cast rfl
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hsq0 : sqB0Vec 0 = ω₀ 1 - ω₀ 0 := by
    change (((squareDigraph.pathComplex hG).chainComplex ℝ).d 1 0).hom
      (invOneBasisOfArrows hG sqSrc sqDst sqSrcDst_adj sqArrows_inj sqArrows_surj 0) = _
    rw [boundary_invOneBasisOfArrows]; rfl
  have hsq1 : sqB0Vec 1 = ω₀ 2 - ω₀ 0 := by
    change (((squareDigraph.pathComplex hG).chainComplex ℝ).d 1 0).hom
      (invOneBasisOfArrows hG sqSrc sqDst sqSrcDst_adj sqArrows_inj sqArrows_surj 1) = _
    rw [boundary_invOneBasisOfArrows]; rfl
  have hsq2 : sqB0Vec 2 = ω₀ 3 - ω₀ 1 := by
    change (((squareDigraph.pathComplex hG).chainComplex ℝ).d 1 0).hom
      (invOneBasisOfArrows hG sqSrc sqDst sqSrcDst_adj sqArrows_inj sqArrows_surj 2) = _
    rw [boundary_invOneBasisOfArrows]; rfl
  have hv_eq : ∀ j : Fin 4, v j = ∑ i : Fin 4, A i j • u i := fun j ↦ by
    rw [Fin.sum_univ_four]
    have hu0 : u 0 = ω₀ 1 - ω₀ 0 := by
      change (Fin.append lineB0 (fun _ : Fin 1 ↦ constZeroChain hG)) (Fin.castAdd 1 0) = _
      rw [Fin.append_left]; simp [lineB0]
    have hu1 : u 1 = ω₀ 2 - ω₀ 1 := by
      change (Fin.append lineB0 (fun _ : Fin 1 ↦ constZeroChain hG)) (Fin.castAdd 1 1) = _
      rw [Fin.append_left]; simp [lineB0]
    have hu2 : u 2 = ω₀ 3 - ω₀ 2 := by
      change (Fin.append lineB0 (fun _ : Fin 1 ↦ constZeroChain hG)) (Fin.castAdd 1 2) = _
      rw [Fin.append_left]; simp [lineB0]
    have hu3 : u 3 = constZeroChain hG := rfl
    have hv0 : v 0 = ω₀ 1 - ω₀ 0 := hsq0
    have hv1 : v 1 = ω₀ 2 - ω₀ 0 := hsq1
    have hv2 : v 2 = ω₀ 3 - ω₀ 1 := hsq2
    have hv3 : v 3 = constZeroChain hG := rfl
    fin_cases j
    · change v 0 = (1 : ℝ) • u 0 + (0 : ℝ) • u 1 + (0 : ℝ) • u 2 + (0 : ℝ) • u 3
      rw [hv0, hu0]; simp
    · change v 1 = (1 : ℝ) • u 0 + (1 : ℝ) • u 1 + (0 : ℝ) • u 2 + (0 : ℝ) • u 3
      rw [hv1, hu0, hu1]; simp
    · change v 2 = (0 : ℝ) • u 0 + (1 : ℝ) • u 1 + (1 : ℝ) • u 2 + (0 : ℝ) • u 3
      rw [hv2, hu1, hu2]; simp
    · change v 3 = (0 : ℝ) • u 0 + (0 : ℝ) • u 1 + (0 : ℝ) • u 2 + (1 : ℝ) • u 3
      rw [hv3, hu3]; simp
  have hmat : ω₀.toMatrix v = ω₀.toMatrix u * A := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Matrix.mul_apply, hv_eq j, map_sum, finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, Module.Basis.toMatrix_apply, smul_eq_mul, mul_comm]
  have hAdet : A.det = 1 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
      Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two, A]
    norm_num
  have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdet : |ω₀.det v| = 2 := by
    rw [Module.Basis.det_apply, hmat, Matrix.det_mul, hAdet, mul_one, ← Module.Basis.det_apply]
    exact hline.trans hsqrt4
  refine ⟨hdet, ?_⟩
  have hli_v := linearIndependent_of_basis_det_ne_zero ω₀ v fun h0 ↦ by
    rw [h0, abs_zero] at hdet; norm_num at hdet
  let emb : Fin 3 → Fin 4 := fun j ↦ ⟨j.1, by omega⟩
  have hcomp : v ∘ emb = sqB0Vec := funext fun j ↦ by fin_cases j <;> rfl
  rw [← hcomp]
  exact hli_v.comp emb fun a b h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)

private theorem sqB0_span :
    Submodule.span ℝ (Set.range sqB0Vec) =
      LinearMap.range
        (((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).d 1 0).hom := by
  let hG := isLoopless_squareDigraph
  let C := (squareDigraph.pathComplex hG).chainComplex ℝ
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩; exact ⟨sqEdgeBasis ⟨k.1, by omega⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    rw [← sqEdgeBasis.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · change (C.d 1 0).hom (sqEdgeBasis 3) ∈ _
      have h3 : (C.d 1 0).hom (sqEdgeBasis 3) = sqB0Vec 0 - sqB0Vec 1 + sqB0Vec 2 := by
        change (C.d 1 0).hom
            (invOneBasisOfArrows hG sqSrc sqDst sqSrcDst_adj sqArrows_inj sqArrows_surj 3) =
          (C.d 1 0).hom
            (invOneBasisOfArrows hG sqSrc sqDst sqSrcDst_adj sqArrows_inj sqArrows_surj 0) -
          (C.d 1 0).hom
            (invOneBasisOfArrows hG sqSrc sqDst sqSrcDst_adj sqArrows_inj sqArrows_surj 1) +
          (C.d 1 0).hom
            (invOneBasisOfArrows hG sqSrc sqDst sqSrcDst_adj sqArrows_inj sqArrows_surj 2)
        rw [boundary_invOneBasisOfArrows, boundary_invOneBasisOfArrows,
          boundary_invOneBasisOfArrows, boundary_invOneBasisOfArrows]
        simp [sqSrc, sqDst]
      rw [h3]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.subset_span ⟨2, rfl⟩)

private theorem finrank_boundaries_squareDigraph_zero :
    Module.finrank ℝ
      (boundariesSubspace
        ((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ) 0) = 3 := by
  rw [boundariesSubspace_def, show (0 : ℤ) + 1 = 1 from rfl, ← sqB0_span,
    finrank_span_eq_card sqB0_det_and_li.2, Fintype.card_fin]

/-- `dim H_0(squareDigraph) = 1`. -/
theorem finrank_homology_squareDigraph_zero :
    Module.finrank ℝ
      ((squareDigraph.pathComplex isLoopless_squareDigraph).pathHomology ℝ 0) = 1 := by
  have hd := finrank_pathHomology_zero_add_b0
    (squareDigraph.pathComplex isLoopless_squareDigraph)
  rw [finrank_invariantSubmodule_squareDigraph_zero, finrank_boundaries_squareDigraph_zero] at hd
  omega

/-- `dim H_p(squareDigraph) = 0` for all `p ≥ 1`. -/
theorem finrank_homology_squareDigraph_of_one_le {p : ℕ} (hp : 1 ≤ p) :
    Module.finrank ℝ
      ((squareDigraph.pathComplex isLoopless_squareDigraph).pathHomology ℝ p) = 0 := by
  let P := squareDigraph.pathComplex isLoopless_squareDigraph
  by_cases hp1 : p = 1
  · subst hp1
    have hd := finrank_pathHomology_succ_add P 0
    change Module.finrank ℝ (P.invariantSubmodule ℝ 1) =
      Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 1) +
        Module.finrank ℝ (P.pathHomology ℝ 1) +
        Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 0) at hd
    rw [finrank_invariantSubmodule_squareDigraph_one, finrank_boundaries_squareDigraph_one,
      finrank_boundaries_squareDigraph_zero] at hd
    change Module.finrank ℝ (P.pathHomology ℝ 1) = 0; omega
  · by_cases hp2 : p = 2
    · subst hp2
      have hd := finrank_pathHomology_succ_add P 1
      change Module.finrank ℝ (P.invariantSubmodule ℝ 2) =
        Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 2) +
          Module.finrank ℝ (P.pathHomology ℝ 2) +
          Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 1) at hd
      rw [finrank_invariantSubmodule_squareDigraph_two,
        finrank_boundaries_squareDigraph_one] at hd
      change Module.finrank ℝ (P.pathHomology ℝ 2) = 0; omega
    · exact finrank_pathHomology_eq_zero_of_subsingleton
        (subsingleton_invariantSubmodule_of_eq_bot
          (invariantSubmodule_squareDigraph_eq_bot_of_three_le (by omega)))

/-- Euler characteristic `χ(squareDigraph) = 1`. -/
theorem eulerChar_squareDigraph :
    ((squareDigraph.pathComplex isLoopless_squareDigraph).chainComplex ℝ).eulerChar = 1 := by
  rw [eulerChar_pathComplex_eq_sum _ 2 fun p hp ↦
    subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_squareDigraph_eq_bot_of_three_le hp),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    finrank_invariantSubmodule_squareDigraph_zero,
    finrank_invariantSubmodule_squareDigraph_one,
    finrank_invariantSubmodule_squareDigraph_two]
  norm_num

/-- Standard Reidemeister torsion of `squareDigraph`: `τ = 2√2` (`Torsione.tex`, Example 3.11). -/
theorem pathStdReidemeisterTorsion_squareDigraph :
    pathStdReidemeisterTorsion (squareDigraph.pathComplex isLoopless_squareDigraph) =
      2 * Real.sqrt 2 := by
  let hG := isLoopless_squareDigraph
  let P := squareDigraph.pathComplex hG; let C := P.chainComplex ℝ
  let ι := P.stdInnerStructure
  have hsubH1 : Subsingleton (harmonicSubspace C ι 1) := finrank_zero_iff.mp <| by
    rw [finrank_harmonicSubspace]
    change Module.finrank ℝ (C.homology ((1 : ℕ) : ℤ)) = 0
    rw [finrank_chainComplex_homology_ofNat]
    exact finrank_homology_squareDigraph_of_one_le le_rfl
  let b₀ : Module.Basis (Fin 3) ℝ (LinearMap.range (C.d 1 0).hom) :=
    (Module.Basis.span sqB0_det_and_li.2).map (LinearEquiv.ofEq _ _ sqB0_span)
  have hb₀ : ∀ k : Fin 3, (b₀ k : C.X 0) = sqB0Vec k := fun k ↦ by
    simp [b₀, Module.Basis.map_apply, Module.Basis.span_apply]
  have hdimB1 : Module.finrank ℝ (LinearMap.range (C.d 2 1).hom) = 1 := by
    have h1 := finrank_boundaries_squareDigraph_one
    rw [boundariesSubspace_def] at h1; exact h1
  let b₁ : Module.Basis (Fin 1) ℝ (LinearMap.range (C.d 2 1).hom) :=
    unitBasisOfFinrankOne hdimB1 ⟨(C.d 2 1).hom sqTwoElem, ⟨sqTwoElem, rfl⟩⟩ fun h0 ↦ by
      have hval := congrArg Subtype.val h0
      change (C.d 2 1).hom sqTwoElem = 0 at hval
      rw [sqTwoElem_boundary] at hval
      have hc := congrArg (fun v ↦ sqEdgeBasis.repr v 0) hval
      simp at hc
  have hb₁ : ∀ k : Fin 1, (b₁ k : C.X 1) = (C.d 2 1).hom sqTwoElem := fun k ↦ by
    simp [b₁, unitBasisOfFinrankOne_apply]
  let s₀ : Fin 3 → C.X 1 := fun k ↦ sqEdgeBasis ⟨k.1, by omega⟩
  have hs₀ : ∀ k : Fin 3, (C.d 1 0).hom (s₀ k) = b₀ k := fun k ↦
    (hb₀ k).symm
  let s₁ : Fin 1 → C.X 2 := fun _ ↦ sqTwoElem
  have hs₁ : ∀ k : Fin 1, (C.d 2 1).hom (s₁ k) = b₁ k := fun k ↦
    (hb₁ k).symm
  let harm₀ := constZeroHarmonicBasis hG finrank_homology_squareDigraph_zero
  change pathStdReidemeisterTorsion P = 2 * Real.sqrt 2
  rw [pathStdReidemeisterTorsion_of_le_two P
    (fun p hp ↦ subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_squareDigraph_eq_bot_of_three_le hp))
    (finrank_homology_squareDigraph_of_one_le (by decide))
    (rfl : 4 = 3 + 1) (rfl : 4 = 1 + 0 + 3) (rfl : 1 = 1)
    (invZeroBasis hG) sqEdgeBasis sqTwoBasis
    (orthonormal_invZeroBasis hG) (orthonormal_invOneBasisOfArrows hG _ _ _)
    orthonormal_sqTwoBasis
    harm₀ (basisEmptyOfSubsingleton hsubH1)
    (orthonormal_constZeroHarmonicBasis hG finrank_homology_squareDigraph_zero)
    (by rw [orthonormal_iff_ite]; intro a; exact Fin.elim0 a)
    b₀ b₁ s₀ hs₀ s₁ hs₁]
  have hdet0 : |(invZeroBasis hG).det
      (Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ (harm₀ k).1) ∘ Fin.cast rfl)| = 2 := by
    have hfun : Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ (harm₀ k).1) =
        Fin.append sqB0Vec (fun _ : Fin 1 ↦ constZeroChain hG) := by
      funext k
      refine Fin.addCases (m := 3) (n := 1) (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [hb₀]
      · simp [harm₀, constZeroHarmonicBasis_apply]
    rw [hfun]
    exact sqB0_det_and_li.1
  have hdet1 : |sqEdgeBasis.det
      (Fin.append (Fin.append (fun k ↦ (b₁ k : C.X 1))
        (fun k ↦ (basisEmptyOfSubsingleton hsubH1 k).1)) s₀ ∘ Fin.cast rfl)| = 1 := by
    rw [Module.Basis.det_apply]
    have hmat : sqEdgeBasis.toMatrix
        (Fin.append (Fin.append (fun k ↦ (b₁ k : C.X 1))
          (fun k ↦ (basisEmptyOfSubsingleton hsubH1 k).1)) s₀ ∘ Fin.cast rfl) =
        !![1, 1, 0, 0; -1, 0, 1, 0; 1, 0, 0, 1; -1, 0, 0, 0] := by
      ext i j; rw [Module.Basis.toMatrix_apply]
      fin_cases j
      · change sqEdgeBasis.repr (b₁ 0 : C.X 1) i = _
        rw [hb₁ 0, sqTwoElem_boundary]
        fin_cases i <;> simp
      · change sqEdgeBasis.repr (s₀ 0) i = _
        fin_cases i <;> simp [s₀]
      · change sqEdgeBasis.repr (s₀ 1) i = _
        fin_cases i <;> simp [s₀]
      · change sqEdgeBasis.repr (s₀ 2) i = _
        fin_cases i <;> simp [s₀]
    rw [hmat, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
      Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hdet2 : |sqTwoBasis.det (s₁ ∘ Fin.cast rfl)| = Real.sqrt 2 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply]
    have hsq : (sqTwoElem : C.X 2) = Real.sqrt 2 • sqTwoBasis 0 := by
      rw [sqTwoBasis_apply 0]
      change (sqTwoElem : C.X 2) = Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • (sqTwoElem : C.X 2))
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    change |sqTwoBasis.repr (sqTwoElem : C.X 2) 0| = Real.sqrt 2
    rw [hsq, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, abs_of_pos (by positivity)]
  rw [hdet0, hdet1, hdet2]; norm_num

/-- Standard analytic torsion of `squareDigraph`: `T = 2√2`. -/
theorem pathStdAnalyticTorsion_squareDigraph :
    pathStdAnalyticTorsion (squareDigraph.pathComplex isLoopless_squareDigraph) =
      2 * Real.sqrt 2 := by
  rw [← pathStdReidemeisterTorsion_eq_analytic hasBoundedInvariant_squareDigraph,
    pathStdReidemeisterTorsion_squareDigraph]

/-- Normalized Reidemeister torsion of `squareDigraph`: `τ' = 2` (`Torsione.tex`, Example 3.11). -/
theorem pathNormReidemeisterTorsion_squareDigraph :
    pathNormReidemeisterTorsion (squareDigraph.pathComplex isLoopless_squareDigraph) = 2 := by
  rw [pathNorm_eq_std_mul_inv_sqrt2 _
      (fun _ hp ↦ subsingleton_invariantSubmodule_of_eq_bot
        (invariantSubmodule_squareDigraph_eq_bot_of_three_le hp))
      finrank_invariantSubmodule_squareDigraph_two
      (finrank_homology_squareDigraph_of_one_le (by decide)),
    pathStdReidemeisterTorsion_squareDigraph, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- Normalized analytic torsion of `squareDigraph`: `T' = 2`. -/
theorem pathNormAnalyticTorsion_squareDigraph :
    pathNormAnalyticTorsion (squareDigraph.pathComplex isLoopless_squareDigraph) = 2 := by
  rw [← pathNormReidemeisterTorsion_eq_analytic hasBoundedInvariant_squareDigraph,
    pathNormReidemeisterTorsion_squareDigraph]

end SquareDigraph

section CoveringRemark

/-- Surjective arrow-preserving covering map `Φ : squareDigraph → lineDigraph 3 (fun _ ↦ true)`
sending `0 ↦ 0`, `1, 2 ↦ 1`, `3 ↦ 2` (`Torsione.tex`, Section 3.3 covering-map remark). -/
def squareToLine3 : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

theorem squareToLine3_def :
    squareToLine3 = ![0, 1, 1, 2] := funext fun x ↦ by fin_cases x <;> rfl

/-- `squareToLine3` is surjective onto `Fin 3`. -/
theorem squareToLine3_surjective : Function.Surjective squareToLine3 := fun y ↦ by
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩

/-- `squareToLine3` preserves all directed edges into `lineDigraph 3 (fun _ ↦ true)`. -/
theorem squareToLine3_map_adj (u v : Fin 4) (h : squareDigraph.Adj u v) :
    (lineDigraph 3 (fun _ ↦ true)).Adj (squareToLine3 u) (squareToLine3 v) := by
  rw [lineDigraph_adj]
  fin_cases u <;> fin_cases v <;> simp [squareDigraph_adj] at h
  · exact ⟨0, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨0, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨1, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨1, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- `triangleDigraph` and `squareDigraph` have identical path homology dimensions in every
degree `p`. -/
theorem finrank_homology_triangleDigraph_eq_squareDigraph (p : ℕ) :
    Module.finrank ℝ
        ((triangleDigraph.pathComplex isLoopless_triangleDigraph).pathHomology ℝ p) =
      Module.finrank ℝ
        ((squareDigraph.pathComplex isLoopless_squareDigraph).pathHomology ℝ p) := by
  cases p with
  | zero =>
    rw [finrank_homology_triangleDigraph_zero, finrank_homology_squareDigraph_zero]
  | succ k =>
    rw [finrank_homology_triangleDigraph_of_one_le (Nat.succ_pos k),
      finrank_homology_squareDigraph_of_one_le (Nat.succ_pos k)]

/-- Standard Reidemeister torsion is not preserved by the covering map `squareToLine3`:
`τ(squareDigraph) = 2√2 ≠ √3 = τ(lineDigraph 3 (fun _ ↦ true))`. -/
theorem pathStdReidemeisterTorsion_squareDigraph_ne_line3 :
    pathStdReidemeisterTorsion (squareDigraph.pathComplex isLoopless_squareDigraph) ≠
      pathStdReidemeisterTorsion
        ((lineDigraph 3 (fun _ ↦ true)).pathComplex (isLoopless_lineDigraph 3 (fun _ ↦ true)))
    := by
  rw [pathStdReidemeisterTorsion_squareDigraph, pathStdReidemeisterTorsion_lineDigraph]
  intro h
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
  norm_num [mul_pow, Real.sq_sqrt] at hsq

/-- `triangleDigraph` and `squareDigraph` have the same homology but different torsions
(`√3 ≠ 2√2`). -/
theorem pathStdReidemeisterTorsion_triangleDigraph_ne_squareDigraph :
    pathStdReidemeisterTorsion (triangleDigraph.pathComplex isLoopless_triangleDigraph) ≠
      pathStdReidemeisterTorsion (squareDigraph.pathComplex isLoopless_squareDigraph) := by
  rw [pathStdReidemeisterTorsion_triangleDigraph, pathStdReidemeisterTorsion_squareDigraph]
  intro h
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
  norm_num [mul_pow, Real.sq_sqrt] at hsq

end CoveringRemark

end Papers.arxiv_2012_07302

end
