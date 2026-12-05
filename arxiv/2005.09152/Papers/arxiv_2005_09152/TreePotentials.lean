module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09152.TreePseudoinverse

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rooted Tree Distances, Descendant Subtrees, and Away-from-Root Signs

This module formalizes the rooted tree distance `treeDist`, descendant vertex subtrees `R_e`
(`treeSubtree`), away-from-root edge sign orientation (`treeAwaySign`), and path-matrix potential
identities used to simplify LARS joining and crossing times in Dong, Taghvaei, and Georgiou
(*Lasso formulation of the shortest path problem*, `arXiv:2005.09152v1`, Section 5 and Appendices
A–B), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.treeDist`, `treeSubtree`, `treeAwaySign`: tree path distance to the
  root, descendant subtree `R_e`, and away-from-root sign vector.
* `Papers.arxiv_2005_09152.activeEdgeGraph_isAcyclic_of_singleTree`,
  `activeIncidence_mulVec_injective_of_singleTree`: acyclicity and full column rank for a tree
  supported on `S`.
* `Papers.arxiv_2005_09152.subsetPathMatrix_mul_activeIncidence`,
  `subsetPathMatrix_src_sub_dst`, `abs_subsetPathMatrix_eq`,
  `subsetPathMatrix_endpoints_dichotomy`, `subsetPathMatrix_eq_ite_treeSubtree`: path-matrix
  orthogonality and indicator characterization on `R_e`.
* `Papers.arxiv_2005_09152.sum_subsetPathMatrix_mul_weight_awaySign`,
  `sum_centered_mul_treePot`, `sum_singleTreePinvRow_mul_weight_awaySign`: exact tree-potential
  identities `(Pᵀ W sgn)_v = -l_v` and centered pseudoinverse inner products.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

/-! ### Rooted tree subtrees, away-from-root signs, and tree distances -/

section RootedTreeDefs

variable {V : Type*} {G : SimpleGraph V} (o : EdgeOrientation G)
variable (S : Finset V) (A : Finset G.edgeSet)
  (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (r : V) (hr : r ∈ S)

/-- Distance from `v ∈ S` to root `r ∈ S` along the unique path in the active tree on `S`. -/
noncomputable def treeDist (w : V → V → ℝ) (v : V) : ℝ := by
  classical exact if hv : v ∈ S then
    ((treeUniquePath hTS ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)).weight w else 0

/-- Definitional formula for `treeDist`. -/
lemma treeDist_def [DecidableEq V] (w : V → V → ℝ) (v : V) :
    treeDist S A hTS r hr w v = if hv : v ∈ S then
      ((treeUniquePath hTS ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)).weight w else 0 := by
  unfold treeDist; split_ifs <;> rfl

/-- Evaluation of `treeDist` at a vertex `v ∈ S`. -/
lemma treeDist_mem (w : V → V → ℝ) {v : V} (hv : v ∈ S) :
    treeDist S A hTS r hr w v =
      ((treeUniquePath hTS ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)).weight w := by
  classical rw [treeDist_def]; simp only [hv, ↓reduceDIte]

/-- Evaluation of `treeDist` outside `S` vanishes. -/
lemma treeDist_not_mem (w : V → V → ℝ) {v : V} (hv : v ∉ S) :
    treeDist S A hTS r hr w v = 0 := by classical rw [treeDist_def]; simp [hv]

/-- The tree distance from the root `r` to itself is `0`. -/
@[simp]
lemma treeDist_root (w : V → V → ℝ) : treeDist S A hTS r hr w r = 0 := by
  rw [treeDist_mem S A hTS r hr w hr, treeUniquePath_self, Walk.map_nil, Walk.weight_nil]

/-- Descendant subtree `R_e ⊆ S` of vertices whose path to `r` traverses `e ∈ A`. -/
noncomputable def treeSubtree (e : A) : Finset V :=
  S.filter fun v ↦ subsetPathMatrix o S A hTS r hr e v ≠ 0

/-- Definitional formula for `treeSubtree`. -/
lemma treeSubtree_def (e : A) :
    treeSubtree o S A hTS r hr e = S.filter fun v ↦ subsetPathMatrix o S A hTS r hr e v ≠ 0 := by
  unfold treeSubtree; rfl

/-- Membership characterization for `treeSubtree`. -/
@[simp]
lemma mem_treeSubtree_iff (e : A) {v : V} :
    v ∈ treeSubtree o S A hTS r hr e ↔ v ∈ S ∧ subsetPathMatrix o S A hTS r hr e v ≠ 0 := by
  rw [treeSubtree_def, Finset.mem_filter]

/-- Every vertex in `treeSubtree` lies in `S`. -/
lemma treeSubtree_subset (e : A) : treeSubtree o S A hTS r hr e ⊆ S := by
  rw [treeSubtree_def]; exact Finset.filter_subset _ _

/-- The root `r` never belongs to `treeSubtree`. -/
theorem root_notMem_treeSubtree (e : A) : r ∉ treeSubtree o S A hTS r hr e := by
  simp [mem_treeSubtree_iff]

/-- Away-from-root sign of active tree edge `e ∈ A`: `+1` if `o` points away from `r`, `-1` else. -/
noncomputable def treeAwaySign (e : A) : ℝ :=
  if subsetPathMatrix o S A hTS r hr e (o.dst e.1) ≠ 0 then
    -subsetPathMatrix o S A hTS r hr e (o.dst e.1)
  else -subsetPathMatrix o S A hTS r hr e (o.src e.1)

/-- Definitional formula for `treeAwaySign`. -/
lemma treeAwaySign_def (e : A) :
    treeAwaySign o S A hTS r hr e =
      if subsetPathMatrix o S A hTS r hr e (o.dst e.1) ≠ 0 then
        -subsetPathMatrix o S A hTS r hr e (o.dst e.1)
      else -subsetPathMatrix o S A hTS r hr e (o.src e.1) := by unfold treeAwaySign; rfl

end RootedTreeDefs

section RootedTreeFormulas

variable {V : Type*} {G : SimpleGraph V}
variable (o : EdgeOrientation G) (S : Finset V) (A : Finset G.edgeSet)
  (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
  (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)

private lemma mem_of_activeEdgeGraph_adj {o : EdgeOrientation G} {S : Finset V}
    {A : Finset G.edgeSet} (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S) {u v : V}
    (hadj : (activeEdgeGraph G A).Adj u v) : u ∈ S ∧ v ∈ S := by
  obtain ⟨e, he, hEq⟩ := (activeEdgeGraph_adj G A).mp hadj
  rcases (eq_endpoints_iff o e).mp hEq with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact ⟨ht ▸ (hA e he).1, hh ▸ (hA e he).2⟩
  · exact ⟨hh ▸ (hA e he).2, ht ▸ (hA e he).1⟩

private lemma support_subset_of_activeEdgeGraph_walk {o : EdgeOrientation G} {S : Finset V}
    {A : Finset G.edgeSet} (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    {u v : V} (p : (activeEdgeGraph G A).Walk u v) (hp : p.length ≠ 0) :
    ∀ x ∈ p.support, x ∈ S := by
  induction p with
  | nil => exact absurd rfl hp
  | cons hadj q ih =>
    intro x hx; rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (mem_of_activeEdgeGraph_adj hA hadj).1
    · cases q with
      | nil => simp only [Walk.support_nil, List.mem_singleton] at hx
               exact hx ▸ (mem_of_activeEdgeGraph_adj hA hadj).2
      | cons _ _ => exact ih (Nat.succ_ne_zero _) x hx

private lemma activeIncidence_pinv_mul_self' [Fintype V] [DecidableEq A]
    (hD : Function.Injective (activeIncidence o A).mulVec) :
    (activeIncidence o A).pinv * activeIncidence o A = 1 := by
  have hu := (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hD
  rw [Matrix.pinv_eq_of_mulVec_injective hD, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]

include o hA hTS

/-- If all edges of `A` lie in `S` and induce a tree on `S`, `activeEdgeGraph G A` is acyclic. -/
theorem activeEdgeGraph_isAcyclic_of_singleTree : (activeEdgeGraph G A).IsAcyclic := by
  intro v c hc
  have hlen : c.length ≠ 0 := by
    cases c with | nil => exact absurd rfl hc.ne_nil | cons _ _ => exact Nat.succ_ne_zero _
  have hsupp : ∀ x ∈ c.support, x ∈ (S : Set V) :=
    support_subset_of_activeEdgeGraph_walk hA c hlen
  let cS := c.induce (S : Set V) hsupp
  let emb := (Embedding.induce (G := activeEdgeGraph G A) (S : Set V)).toHom
  have hmap : cS.map emb = c := Walk.map_induce c hsupp
  have hcS_edges : cS.edges.Nodup :=
    List.Nodup.of_map _ ((Walk.edges_map emb cS).symm ▸ hmap ▸ hc.edges_nodup)
  have hcS_ne : cS ≠ SimpleGraph.Walk.nil := fun h0 ↦ hc.ne_nil (by rw [← hmap, h0]; rfl)
  have hcS_supp : cS.support.tail.Nodup := by
    have h1 : (cS.map emb).support.tail = cS.support.tail.map Subtype.val := by
      rw [Walk.support_map, List.map_tail]; rfl
    exact List.Nodup.of_map _ (h1 ▸ hmap ▸ hc.support_nodup)
  exact hTS.isAcyclic cS ⟨⟨⟨hcS_edges⟩, hcS_ne⟩, hcS_supp⟩

/-- If `A` lies in `S` and induces a tree on `S`, `activeIncidence o A` has injective `mulVec`. -/
theorem activeIncidence_mulVec_injective_of_singleTree [Finite V] :
    Function.Injective (activeIncidence o A).mulVec :=
  activeIncidence_mulVec_injective_of_isAcyclic o A
    (activeEdgeGraph_isAcyclic_of_singleTree o S A hA hTS)

/-- Left inverse identity `subsetPathMatrix * activeIncidence = 1` when `A` induces a tree. -/
theorem subsetPathMatrix_mul_activeIncidence [Fintype V] [DecidableEq G.edgeSet]
    (r : V) (hr : r ∈ S) : subsetPathMatrix o S A hTS r hr * activeIncidence o A = 1 := by
  classical
  have hpinv := activeIncidence_pinv_mul_self' o A
    (activeIncidence_mulVec_injective_of_singleTree o S A hA hTS)
  ext e₁ e₂; rw [← congrFun (congrFun hpinv e₁) e₂]; simp only [Matrix.mul_apply]
  have hnotS : ∀ v ∉ S, activeIncidence o A v e₂ = 0 := fun v hv ↦ by
    rw [activeIncidence_apply]
    exact incidenceMatrix_apply_of_ne o (fun h ↦ hv (h ▸ (hA e₂.1 e₂.2).1))
      (fun h ↦ hv (h ▸ (hA e₂.1 e₂.2).2))
  have hcolS : ∑ v ∈ S, activeIncidence o A v e₂ = 0 := by
    have hfull : ∑ v ∈ Finset.univ, activeIncidence o A v e₂ = 0 := by
      simp only [activeIncidence_apply]; exact sum_incidenceMatrix_col o e₂.1
    rwa [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ hnotS v hv)] at hfull
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ by rw [hnotS v hv, mul_zero]),
    ← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ by rw [hnotS v hv, mul_zero])]
  have hexp : ∀ v ∈ S,
      (activeIncidence o A).pinv e₁ v * activeIncidence o A v e₂ =
        subsetPathMatrix o S A hTS r hr e₁ v * activeIncidence o A v e₂ -
          ((S.card : ℝ)⁻¹ * ∑ u ∈ S, subsetPathMatrix o S A hTS r hr e₁ u) *
            activeIncidence o A v e₂ := fun v hv ↦ by
    rw [activeIncidence_pinv_of_singleTree o S A hA hTS r hr e₁ v,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hv hnot), sub_mul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hcolS, mul_zero,
    sub_zero]

/-- Difference of `subsetPathMatrix` entries along active tree edge `e'` is `1` if `e = e'`,
`0` else. -/
theorem subsetPathMatrix_src_sub_dst [Finite V] [DecidableEq G.edgeSet]
    (r : V) (hr : r ∈ S) (e e' : A) :
    subsetPathMatrix o S A hTS r hr e (o.src e'.1) -
        subsetPathMatrix o S A hTS r hr e (o.dst e'.1) = if e = e' then 1 else 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h := congrFun (congrFun (subsetPathMatrix_mul_activeIncidence o S A hA hTS r hr) e) e'
  rw [Matrix.mul_apply, Matrix.one_apply] at h; rw [← h]
  rw [← Finset.sum_subset (Finset.subset_univ {o.src e'.1, o.dst e'.1}) (fun v _ hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [activeIncidence_apply, incidenceMatrix_apply_of_ne o (Ne.symm hv.1) (Ne.symm hv.2),
      mul_zero]),
    Finset.sum_pair (o.src_ne_dst e'.1), activeIncidence_apply, activeIncidence_apply,
    incidenceMatrix_apply_src, incidenceMatrix_apply_dst]; ring

/-- Right-multiplication identity `activeIncidence *ᵥ (subsetPathMatrix · v) = demandVec v r`. -/
theorem activeIncidence_mulVec_subsetPathMatrix_col [Finite V]
    (r : V) (hr : r ∈ S) {v : V} (hv : v ∈ S) :
    activeIncidence o A *ᵥ (fun e ↦ subsetPathMatrix o S A hTS r hr e v) = demandVec v r := by
  classical
  have : Fintype V := Fintype.ofFinite V
  ext u
  have hdiff : ((activeIncidence o A * (activeIncidence o A).pinv) u v) -
      ((activeIncidence o A * (activeIncidence o A).pinv) u r) = demandVec v r u := by
    rw [activeIncidence_mul_pinv_of_singleTree o S A hA hTS u v,
      activeIncidence_mul_pinv_of_singleTree o S A hA hTS u r]
    by_cases hu : u ∈ S
    · simp only [hu, hv, hr, and_self, ↓reduceIte, demandVec_apply]
      have hur : (u = r) ↔ (r = u) := eq_comm
      have huv : (u = v) ↔ (v = u) := eq_comm
      split_ifs <;> linarith
    · simp [hu, demandVec_apply, show u ≠ v from fun h ↦ hu (h ▸ hv),
        show u ≠ r from fun h ↦ hu (h ▸ hr)]
  rw [← hdiff, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [activeIncidence_pinv_of_singleTree o S A hA hTS r hr e v,
    activeIncidence_pinv_of_singleTree o S A hA hTS r hr e r,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hv hnot),
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hr hnot), subsetPathMatrix_apply_root]; ring

private lemma walkIncidence_map_inducedActiveHom_not_mem [Finite V] [Finite G.edgeSet] :
    ∀ {x y : (S : Set V)} (p : ((activeEdgeGraph G A).induce (S : Set V)).Walk x y),
      (∀ e ∉ A, walkIncidence o (p.map (inducedActiveHom G S A)) e = 0) ∧
      (p.length ≠ 0 → inducedActiveHom G S A x = x.1 ∧ inducedActiveHom G S A y = y.1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hstep : ∀ {a b : (S : Set V)} (hadj : ((activeEdgeGraph G A).induce (S : Set V)).Adj a b),
      (∀ e ∉ A, stepIndicator o (inducedActiveHom G S A a) (inducedActiveHom G S A b) e = 0) ∧
      inducedActiveHom G S A a = a.1 ∧ inducedActiveHom G S A b = b.1 := by
    intro a b hadj
    let stepS := SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.nil (u := b))
    have heq_path : treeUniquePath hTS a b = stepS :=
      treeUniquePath_eq_of_isPath hTS (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]))
    have hD1 := activeIncidence_mulVec_subsetPathMatrix_col o S A hA hTS b.1 b.2 a.2
    have hD2 := incidenceMatrix_mulVec_walkIncidence o (stepS.map (inducedActiveHom G S A))
    have hstep_walk : walkIncidence o (stepS.map (inducedActiveHom G S A)) =
        stepIndicator o (inducedActiveHom G S A a) (inducedActiveHom G S A b) := by simp [stepS]
    have hsub_col : ∀ e : A, subsetPathMatrix o S A hTS b.1 b.2 e a.1 =
        stepIndicator o (inducedActiveHom G S A a) (inducedActiveHom G S A b) e.1 := fun e ↦ by
      rw [subsetPathMatrix_apply_mem o S A hTS b.1 b.2 e a.2]
      have hpa : (⟨a.1, a.2⟩ : (S : Set V)) = a := Subtype.ext rfl
      have hpb : (⟨b.1, b.2⟩ : (S : Set V)) = b := Subtype.ext rfl
      rw [hpa, hpb, heq_path, hstep_walk]
    let e_ind := inducedActiveHom G S A
    let e0 : G.edgeSet := ⟨s(e_ind a, e_ind b), G.mem_edgeSet.mpr (e_ind.map_rel hadj)⟩
    have hsupp_e0 : ∀ e : G.edgeSet, e ≠ e0 → stepIndicator o (e_ind a) (e_ind b) e = 0 :=
      fun e he ↦ stepIndicator_apply_of_ne o (fun hEq ↦ he (Subtype.ext hEq))
    have hab_ne : a.1 ≠ b.1 := fun h ↦ hadj.ne (Subtype.ext h)
    have he0_in_A : e0 ∈ A := by
      by_contra hnotA
      have hall0 : (fun e : A ↦ subsetPathMatrix o S A hTS b.1 b.2 e a.1) = 0 := by
        ext e; rw [hsub_col e]; exact hsupp_e0 e.1 (fun hEq ↦ hnotA (hEq ▸ e.2))
      rw [hall0, Matrix.mulVec_zero] at hD1
      have hval := congrFun hD1.symm a.1
      rw [demandVec_apply_left hab_ne, Pi.zero_apply] at hval; exact one_ne_zero hval
    have hnotA_zero : ∀ e ∉ A, stepIndicator o (e_ind a) (e_ind b) e = 0 := fun e he ↦
      hsupp_e0 e (fun hEq ↦ he (hEq ▸ he0_in_A))
    have hmul_eq : incidenceMatrix o *ᵥ walkIncidence o (stepS.map (inducedActiveHom G S A)) =
        activeIncidence o A *ᵥ (fun e : A ↦ subsetPathMatrix o S A hTS b.1 b.2 e a.1) := by
      rw [hstep_walk]; ext v; simp only [Matrix.mulVec, dotProduct, activeIncidence_apply, hsub_col]
      rw [← Finset.sum_subset (Finset.subset_univ A)
        (fun e _ he ↦ by rw [hnotA_zero e he, mul_zero])]
      exact (Finset.sum_coe_sort A
        (fun e ↦ incidenceMatrix o v e * stepIndicator o (e_ind a) (e_ind b) e)).symm
    have hdem_eq : demandVec (e_ind a) (e_ind b) = demandVec a.1 b.1 := by rw [← hD2, hmul_eq, hD1]
    have hea : e_ind a = a.1 := by
      have hval := congrFun hdem_eq a.1; rw [demandVec_apply_left hab_ne, demandVec_apply] at hval
      by_contra hne; have h1 : a.1 ≠ e_ind a := Ne.symm hne
      simp only [h1, ↓reduceIte, zero_sub] at hval; split_ifs at hval <;> linarith
    have heb : e_ind b = b.1 := by
      have hval := congrFun hdem_eq b.1; rw [demandVec_apply_right hab_ne, demandVec_apply] at hval
      by_contra hne; have h1 : b.1 ≠ e_ind b := Ne.symm hne
      simp only [h1, ↓reduceIte, sub_zero] at hval; split_ifs at hval <;> linarith
    exact ⟨hnotA_zero, hea, heb⟩
  intro x y p; induction p with
  | nil => exact ⟨fun e _ ↦ by simp, fun h ↦ absurd rfl h⟩
  | cons hadj q ih =>
    cases q with
    | nil => exact ⟨fun e he ↦ by simp [(hstep hadj).1 e he],
        fun _ ↦ ⟨(hstep hadj).2.1, (hstep hadj).2.2⟩⟩
    | cons _ _ =>
      refine ⟨fun e he ↦ ?_, fun _ ↦ ⟨(hstep hadj).2.1, (ih.2 (Nat.succ_ne_zero _)).2⟩⟩
      rw [Walk.map_cons, walkIncidence_cons, Pi.add_apply,
        (hstep hadj).1 e he, ih.1 e he, add_zero]

private lemma inducedActiveHom_apply_of_nonempty_edges [Finite V] [Finite G.edgeSet]
    (e : A) (x : (S : Set V)) : inducedActiveHom G S A x = x.1 := by
  have hadjS : ((activeEdgeGraph G A).induce (S : Set V)).Adj
      ⟨o.src e.1, (hA e.1 e.2).1⟩ ⟨o.dst e.1, (hA e.1 e.2).2⟩ :=
    (activeEdgeGraph_adj G A).mpr ⟨e.1, e.2, (o.mk_eq e.1).symm⟩
  let u0 : (S : Set V) := ⟨o.src e.1, (hA e.1 e.2).1⟩
  by_cases hxu : x = u0
  · subst hxu
    exact ((walkIncidence_map_inducedActiveHom_not_mem o S A hA hTS
      (SimpleGraph.Walk.cons hadjS SimpleGraph.Walk.nil)).2 (Nat.succ_ne_zero _)).1
  · exact ((walkIncidence_map_inducedActiveHom_not_mem o S A hA hTS
      (treeUniquePath hTS x u0)).2 (fun h0 ↦ hxu (Walk.eq_of_length_eq_zero h0))).1

/-- Mapping a path in the induced tree on `S` via `inducedActiveHom` preserves `IsPath` when
`A` is nonempty. -/
lemma map_inducedActiveHom_isPath [Finite V] [Finite G.edgeSet] (e0 : A)
    {x y : (S : Set V)} {p : ((activeEdgeGraph G A).induce (S : Set V)).Walk x y}
    (hp : p.IsPath) :
    (p.map (inducedActiveHom G S A)).IsPath ∧
      (p.map (inducedActiveHom G S A)).edges = p.edges.map (Sym2.map Subtype.val) := by
  have hf : ⇑(inducedActiveHom G S A) = Subtype.val :=
    funext (inducedActiveHom_apply_of_nonempty_edges o S A hA hTS e0)
  have hsupp : (p.map (inducedActiveHom G S A)).support = p.support.map Subtype.val := by
    rw [Walk.support_map, hf]
  refine ⟨Walk.IsPath.mk' (by rw [hsupp]; exact hp.support_nodup.map Subtype.val_injective), ?_⟩
  rw [Walk.edges_map, hf]

variable (r : V) (hr : r ∈ S)

/-- `|subsetPathMatrix ... e v|` equals `1` if `v ∈ treeSubtree` and `0` otherwise. -/
theorem abs_subsetPathMatrix_eq [Finite V] [DecidableEq V] [Finite G.edgeSet] (e : A) (v : V) :
    |subsetPathMatrix o S A hTS r hr e v| =
      if v ∈ treeSubtree o S A hTS r hr e then 1 else 0 := by
  classical
  by_cases hv : v ∈ S
  · have hpath := map_inducedActiveHom_isPath o S A hA hTS e
      (treeUniquePath_isPath hTS ⟨v, hv⟩ ⟨r, hr⟩)
    have habs := abs_walkIncidence_of_isTrail o hpath.1.isTrail e.1
    rw [subsetPathMatrix_apply_mem o S A hTS r hr e hv] at *
    by_cases hmem :
        e.1.1 ∈ ((treeUniquePath hTS ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)).edges
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hmem hnot)] at habs
      have hvR : v ∈ treeSubtree o S A hTS r hr e := (mem_treeSubtree_iff o S A hTS r hr e).mpr
        ⟨hv, by rw [subsetPathMatrix_apply_mem o S A hTS r hr e hv]
                intro h0; rw [h0, abs_zero] at habs; exact zero_ne_one habs⟩
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hvR hnot)]; exact habs
    · have h0 := walkIncidence_apply_of_not_mem_edges o _ hmem
      have hvR : v ∉ treeSubtree o S A hTS r hr e := by
        rw [mem_treeSubtree_iff, subsetPathMatrix_apply_mem o S A hTS r hr e hv]
        exact fun h ↦ h.2 h0
      rw [h0, abs_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hvR)]
  · have hvR : v ∉ treeSubtree o S A hTS r hr e :=
      fun h ↦ hv (treeSubtree_subset o S A hTS r hr e h)
    rw [subsetPathMatrix_apply_not_mem o S A hTS r hr e hv, abs_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvR)]

/-- Endpoint dichotomy for `e ∈ A`: one endpoint has `subsetPathMatrix = 0` and the other has
`-1` (if `dst e` is farther) or `+1` (if `src e` is farther). -/
theorem subsetPathMatrix_endpoints_dichotomy [Finite V] [Finite G.edgeSet] (e : A) :
    (subsetPathMatrix o S A hTS r hr e (o.src e.1) = 0 ∧
      subsetPathMatrix o S A hTS r hr e (o.dst e.1) = -1) ∨
    (subsetPathMatrix o S A hTS r hr e (o.src e.1) = 1 ∧
      subsetPathMatrix o S A hTS r hr e (o.dst e.1) = 0) := by
  classical
  have hdiff := subsetPathMatrix_src_sub_dst o S A hA hTS r hr e e
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hdiff
  have hvals : ∀ v : V, subsetPathMatrix o S A hTS r hr e v = 0 ∨
      subsetPathMatrix o S A hTS r hr e v = 1 ∨
      subsetPathMatrix o S A hTS r hr e v = -1 := fun v ↦ by
    have habs := abs_subsetPathMatrix_eq o S A hA hTS r hr e v
    by_cases hmem : v ∈ treeSubtree o S A hTS r hr e
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hmem hnot)] at habs
      exact Or.inr ((abs_eq (by norm_num)).mp habs)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)] at habs
      exact Or.inl (abs_eq_zero.mp habs)
  rcases hvals (o.src e.1) with ht0 | ht1 | htn1 <;>
    rcases hvals (o.dst e.1) with hh0 | hh1 | hhn1 <;>
    first | linarith | exact Or.inl ⟨ht0, hhn1⟩ | exact Or.inr ⟨ht1, hh0⟩

/-- Every active tree edge's away-from-root sign `treeAwaySign` is either `1` or `-1`. -/
theorem treeAwaySign_eq_one_or_neg_one [Finite V] [Finite G.edgeSet] (e : A) :
    treeAwaySign o S A hTS r hr e = 1 ∨ treeAwaySign o S A hTS r hr e = -1 := by
  rw [treeAwaySign_def]
  rcases subsetPathMatrix_endpoints_dichotomy o S A hA hTS r hr e with ⟨_, hh⟩ | ⟨ht, hh⟩
  · left; rw [hh]; norm_num
  · right; rw [hh, ht]; norm_num

/-- Squaring `treeAwaySign` gives `1`. -/
@[simp]
theorem treeAwaySign_sq [Finite V] [Finite G.edgeSet] (e : A) :
    (treeAwaySign o S A hTS r hr e) ^ 2 = 1 := by
  rcases treeAwaySign_eq_one_or_neg_one o S A hA hTS r hr e with h | h <;> simp [h]

/-- Multiplying `treeAwaySign` by itself gives `1`. -/
@[simp]
theorem treeAwaySign_mul_self [Finite V] [Finite G.edgeSet] (e : A) :
    treeAwaySign o S A hTS r hr e * treeAwaySign o S A hTS r hr e = 1 := by
  rcases treeAwaySign_eq_one_or_neg_one o S A hA hTS r hr e with h | h <;> simp [h]

/-- `treeAwaySign` is nonzero. -/
theorem treeAwaySign_ne_zero [Finite V] [Finite G.edgeSet] (e : A) :
    treeAwaySign o S A hTS r hr e ≠ 0 := by
  rcases treeAwaySign_eq_one_or_neg_one o S A hA hTS r hr e with h | h <;> linarith

/-- Every active tree edge has a nonempty descendant subtree `R_e`. -/
theorem treeSubtree_nonempty [Finite V] [Finite G.edgeSet] (e : A) :
    (treeSubtree o S A hTS r hr e).Nonempty := by
  rcases subsetPathMatrix_endpoints_dichotomy o S A hA hTS r hr e with ⟨_, hh⟩ | ⟨ht, _⟩
  · exact ⟨o.dst e.1, (mem_treeSubtree_iff o S A hTS r hr e).mpr ⟨(hA e.1 e.2).2, by linarith⟩⟩
  · exact ⟨o.src e.1, (mem_treeSubtree_iff o S A hTS r hr e).mpr ⟨(hA e.1 e.2).1, by linarith⟩⟩

/-- `subsetPathMatrix ... e v = -treeAwaySign ... e` on `R_e` and `0` elsewhere. -/
theorem subsetPathMatrix_eq_ite_treeSubtree [Finite V] [DecidableEq V] [Finite G.edgeSet]
    (e : A) (v : V) :
    subsetPathMatrix o S A hTS r hr e v =
      if v ∈ treeSubtree o S A hTS r hr e then -treeAwaySign o S A hTS r hr e else 0 := by
  classical
  by_cases hvR : v ∈ treeSubtree o S A hTS r hr e
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hvR hnot)]
    obtain ⟨hvS, hne⟩ := (mem_treeSubtree_iff o S A hTS r hr e).mp hvR
    let TS := (activeEdgeGraph G A).induce (S : Set V)
    let pS := treeUniquePath hTS ⟨v, hvS⟩ ⟨r, hr⟩
    have hpG := map_inducedActiveHom_isPath o S A hA hTS e
      (treeUniquePath_isPath hTS ⟨v, hvS⟩ ⟨r, hr⟩)
    let ut : (S : Set V) := ⟨o.src e.1, (hA e.1 e.2).1⟩
    let uh : (S : Set V) := ⟨o.dst e.1, (hA e.1 e.2).2⟩
    have hadj_th : TS.Adj ut uh := (activeEdgeGraph_adj G A).mpr ⟨e.1, e.2, (o.mk_eq e.1).symm⟩
    have hmap_utuh : Sym2.map Subtype.val s(ut, uh) = e.1.1 := o.mk_eq e.1
    have he_edgesS : s(ut, uh) ∈ pS.edges := by
      have heG : e.1.1 ∈ (pS.map (inducedActiveHom G S A)).edges := by
        by_contra hnot; apply hne
        rw [subsetPathMatrix_apply_mem o S A hTS r hr e hvS]
        exact walkIncidence_apply_of_not_mem_edges o _ hnot
      rw [hpG.2, List.mem_map] at heG; obtain ⟨es, hes, hes_eq⟩ := heG
      rwa [Sym2.map.injective Subtype.val_injective (hes_eq.trans hmap_utuh.symm)] at hes
    have hdir : ∀ {w₁ w₂ : (S : Set V)} (q : TS.Walk w₁ w₂), s(ut, uh) ∈ q.edges →
        (∃ (q₁ : TS.Walk w₁ ut) (q₂ : TS.Walk uh w₂),
          q = q₁.append (SimpleGraph.Walk.cons hadj_th q₂)) ∨
        (∃ (q₁ : TS.Walk w₁ uh) (q₂ : TS.Walk ut w₂),
          q = q₁.append (SimpleGraph.Walk.cons hadj_th.symm q₂)) := by
      intro w₁ w₂ q hmem; induction q with
      | nil => simp at hmem
      | cons hadj_step q_rest ih =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with hhead | htail
        · rw [Sym2.eq_iff] at hhead
          rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨SimpleGraph.Walk.nil, q_rest, rfl⟩
          · exact Or.inr ⟨SimpleGraph.Walk.nil, q_rest, rfl⟩
        · rcases ih htail with ⟨q₁, q₂, rfl⟩ | ⟨q₁, q₂, rfl⟩
          · exact Or.inl ⟨SimpleGraph.Walk.cons hadj_step q₁, q₂, rfl⟩
          · exact Or.inr ⟨SimpleGraph.Walk.cons hadj_step q₁, q₂, rfl⟩
    have hf : ⇑(inducedActiveHom G S A) = Subtype.val :=
      funext (inducedActiveHom_apply_of_nonempty_edges o S A hA hTS e)
    have hwalk_zero : ∀ {w₁ w₂ : (S : Set V)} (q : TS.Walk w₁ w₂), s(ut, uh) ∉ q.edges →
        walkIncidence o (q.map (inducedActiveHom G S A)) e.1 = 0 := fun q hnot ↦ by
      apply walkIncidence_apply_of_not_mem_edges; rw [Walk.edges_map, hf, List.mem_map]
      rintro ⟨es, hes, hes_eq⟩
      exact hnot (Sym2.map.injective Subtype.val_injective (hes_eq.trans hmap_utuh.symm) ▸ hes)
    have hut_eq := inducedActiveHom_apply_of_nonempty_edges o S A hA hTS e ut
    have huh_eq := inducedActiveHom_apply_of_nonempty_edges o S A hA hTS e uh
    rcases hdir pS he_edgesS with ⟨q₁, q₂, hp_split⟩ | ⟨q₁, q₂, hp_split⟩
    · have hpS' : (q₁.append (SimpleGraph.Walk.cons hadj_th q₂)).IsPath :=
        hp_split ▸ treeUniquePath_isPath hTS ⟨v, hvS⟩ ⟨r, hr⟩
      have htail_p : (SimpleGraph.Walk.cons hadj_th q₂).IsPath := hpS'.of_append_right
      have hnot_q₁ : s(ut, uh) ∉ q₁.edges := fun hm ↦
        ((Walk.isTrail_append _ _).mp hpS'.isTrail).2.2 hm (by simp)
      have hnot_q₂ : s(ut, uh) ∉ q₂.edges := ((Walk.isTrail_cons _ _).mp htail_p.isTrail).2
      have hval_v : subsetPathMatrix o S A hTS r hr e v = 1 := by
        rw [subsetPathMatrix_apply_mem o S A hTS r hr e hvS]
        change walkIncidence o (pS.map (inducedActiveHom G S A)) e.1 = 1
        rw [hp_split, Walk.map_append, Walk.map_cons, walkIncidence_append, walkIncidence_cons,
          Pi.add_apply, Pi.add_apply, hwalk_zero q₁ hnot_q₁, hwalk_zero q₂ hnot_q₂,
          hut_eq, huh_eq, stepIndicator_apply_src]; ring
      have hval_uh : subsetPathMatrix o S A hTS r hr e (o.dst e.1) = 0 := by
        rw [subsetPathMatrix_apply_mem o S A hTS r hr e (hA e.1 e.2).2]
        change walkIncidence o ((treeUniquePath hTS uh ⟨r, hr⟩).map _) e.1 = 0
        rw [treeUniquePath_eq_of_isPath hTS (Walk.IsPath.of_cons htail_p)]
        exact hwalk_zero q₂ hnot_q₂
      have hd := subsetPathMatrix_src_sub_dst o S A hA hTS r hr e e
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hval_uh, sub_zero] at hd
      rw [hval_v, treeAwaySign_def, hval_uh, hd]; norm_num
    · have hpS' : (q₁.append (SimpleGraph.Walk.cons hadj_th.symm q₂)).IsPath :=
        hp_split ▸ treeUniquePath_isPath hTS ⟨v, hvS⟩ ⟨r, hr⟩
      have htail_p : (SimpleGraph.Walk.cons hadj_th.symm q₂).IsPath := hpS'.of_append_right
      have hnot_q₁ : s(ut, uh) ∉ q₁.edges := fun hm ↦
        ((Walk.isTrail_append _ _).mp hpS'.isTrail).2.2 hm (by simp [Sym2.eq_swap])
      have hnot_q₂ : s(ut, uh) ∉ q₂.edges := fun hm ↦
        ((Walk.isTrail_cons _ _).mp htail_p.isTrail).2 (by rwa [Sym2.eq_swap])
      have hval_v : subsetPathMatrix o S A hTS r hr e v = -1 := by
        rw [subsetPathMatrix_apply_mem o S A hTS r hr e hvS]
        change walkIncidence o (pS.map (inducedActiveHom G S A)) e.1 = -1
        rw [hp_split, Walk.map_append, Walk.map_cons, walkIncidence_append, walkIncidence_cons,
          Pi.add_apply, Pi.add_apply, hwalk_zero q₁ hnot_q₁, hwalk_zero q₂ hnot_q₂,
          hut_eq, huh_eq, stepIndicator_apply_dst]; ring
      have hval_ut : subsetPathMatrix o S A hTS r hr e (o.src e.1) = 0 := by
        rw [subsetPathMatrix_apply_mem o S A hTS r hr e (hA e.1 e.2).1]
        change walkIncidence o ((treeUniquePath hTS ut ⟨r, hr⟩).map _) e.1 = 0
        rw [treeUniquePath_eq_of_isPath hTS (Walk.IsPath.of_cons htail_p)]
        exact hwalk_zero q₂ hnot_q₂
      have hd := subsetPathMatrix_src_sub_dst o S A hA hTS r hr e e
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hval_ut, zero_sub] at hd
      have hval_uh : subsetPathMatrix o S A hTS r hr e (o.dst e.1) = -1 := by linarith
      rw [hval_v, treeAwaySign_def, hval_uh]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvR)]
    by_cases hvS : v ∈ S
    · by_contra hne; exact hvR ((mem_treeSubtree_iff o S A hTS r hr e).mpr ⟨hvS, hne⟩)
    · exact subsetPathMatrix_apply_not_mem o S A hTS r hr e hvS

/-- Row sum of `subsetPathMatrix` over `S` equals `-treeAwaySign ... e * |R_e|`. -/
theorem sum_subsetPathMatrix_eq [Finite V] [Finite G.edgeSet] (e : A) :
    ∑ v ∈ S, subsetPathMatrix o S A hTS r hr e v =
      -treeAwaySign o S A hTS r hr e * ((treeSubtree o S A hTS r hr e).card : ℝ) := by
  classical
  have hfilt : S.filter (fun v ↦ v ∈ treeSubtree o S A hTS r hr e) =
      treeSubtree o S A hTS r hr e :=
    Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr (treeSubtree_subset o S A hTS r hr e))
  rw [Finset.sum_congr rfl (fun v _ ↦ subsetPathMatrix_eq_ite_treeSubtree o S A hA hTS r hr e v),
    ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Centered path-matrix inner product with any signed potential `c - f v` on `S`. -/
lemma sum_centered_mul_treePot [Finite V] [Finite G.edgeSet] (e : A) (c : ℝ) (f : V → ℝ) :
    ∑ v ∈ S,
      (subsetPathMatrix o S A hTS r hr e v -
        (S.card : ℝ)⁻¹ * ∑ u ∈ S, subsetPathMatrix o S A hTS r hr e u) * (c - f v) =
      treeAwaySign o S A hTS r hr e *
        (∑ v ∈ treeSubtree o S A hTS r hr e, f v -
          ((treeSubtree o S A hTS r hr e).card : ℝ) / (S.card : ℝ) * ∑ v ∈ S, f v) := by
  classical
  set mP := (S.card : ℝ)⁻¹ * ∑ u ∈ S, subsetPathMatrix o S A hTS r hr e u
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨r, hr⟩).ne'
  have hsum_zero : ∑ v ∈ S, (subsetPathMatrix o S A hTS r hr e v - mP) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [mP]; rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]
  have hsplit : ∑ v ∈ S, (subsetPathMatrix o S A hTS r hr e v - mP) * (c - f v) =
      -(∑ v ∈ S, subsetPathMatrix o S A hTS r hr e v * f v) +
        mP * (∑ v ∈ S, f v) + (∑ v ∈ S, (subsetPathMatrix o S A hTS r hr e v - mP)) * c := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ by ring : ∀ v ∈ S,
        (subsetPathMatrix o S A hTS r hr e v - mP) * (c - f v) =
          -(subsetPathMatrix o S A hTS r hr e v * f v) + mP * f v +
            (subsetPathMatrix o S A hTS r hr e v - mP) * c),
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
  have hfilt : S.filter (fun v ↦ v ∈ treeSubtree o S A hTS r hr e) =
      treeSubtree o S A hTS r hr e :=
    Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr (treeSubtree_subset o S A hTS r hr e))
  have hsumR : ∑ v ∈ S, subsetPathMatrix o S A hTS r hr e v * f v =
      -treeAwaySign o S A hTS r hr e * ∑ v ∈ treeSubtree o S A hTS r hr e, f v := by
    rw [Finset.sum_congr rfl (fun v _ ↦ by
        rw [subsetPathMatrix_eq_ite_treeSubtree o S A hA hTS r hr e v]; split_ifs <;> ring :
        ∀ v ∈ S, subsetPathMatrix o S A hTS r hr e v * f v =
          if v ∈ treeSubtree o S A hTS r hr e then -treeAwaySign o S A hTS r hr e * f v else 0),
      ← Finset.sum_filter, hfilt, ← Finset.mul_sum]
  rw [hsplit, hsum_zero, zero_mul, add_zero, hsumR]
  dsimp only [mP]; rw [sum_subsetPathMatrix_eq o S A hA hTS r hr e]; ring

/-- Weighted path-length identity `(Pᵀ W sgn)_v = -treeDist v` for away-from-root signs
(`main-ArXiv.tex:2186`). -/
theorem sum_subsetPathMatrix_mul_weight_awaySign [Finite V] [Finite G.edgeSet]
    {w : V → V → ℝ} (hsymm : ∀ x y, w x y = w y x) {v : V} (hv : v ∈ S) :
    ∑ e : A, subsetPathMatrix o S A hTS r hr e v *
        (edgeWeight o w e.1 * treeAwaySign o S A hTS r hr e) =
      -treeDist S A hTS r hr w v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  by_cases hAne : A.Nonempty
  · obtain ⟨e0, he0⟩ := hAne
    let pS := treeUniquePath hTS ⟨v, hv⟩ ⟨r, hr⟩
    have hpG := map_inducedActiveHom_isPath o S A hA hTS ⟨e0, he0⟩
      (treeUniquePath_isPath hTS ⟨v, hv⟩ ⟨r, hr⟩)
    rw [treeDist_mem S A hTS r hr w hv,
      ← sum_edgeWeight_mul_abs_walkIncidence o hsymm hpG.1.isTrail]
    have hnotA := (walkIncidence_map_inducedActiveHom_not_mem o S A hA hTS pS).1
    have hsumG : ∑ e : G.edgeSet, edgeWeight o w e *
          |walkIncidence o (pS.map (inducedActiveHom G S A)) e| =
        ∑ e : A, edgeWeight o w e.1 * |subsetPathMatrix o S A hTS r hr e v| := by
      rw [← Finset.sum_subset (Finset.subset_univ A)
        (fun e _ he ↦ by rw [hnotA e he, abs_zero, mul_zero]), ← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [subsetPathMatrix_apply_mem o S A hTS r hr e hv]
    rw [hsumG, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [subsetPathMatrix_eq_ite_treeSubtree o S A hA hTS r hr e v]
    by_cases hvR : v ∈ treeSubtree o S A hTS r hr e
    · simp only [hvR, ↓reduceIte]
      have habs : |-treeAwaySign o S A hTS r hr e| = 1 := by
        rcases treeAwaySign_eq_one_or_neg_one o S A hA hTS r hr e with h | h <;> simp [h]
      have hsq := treeAwaySign_mul_self o S A hA hTS r hr e
      rw [habs, mul_one]
      calc -treeAwaySign o S A hTS r hr e * (edgeWeight o w e.1 * treeAwaySign o S A hTS r hr e)
          = -(edgeWeight o w e.1 *
              (treeAwaySign o S A hTS r hr e * treeAwaySign o S A hTS r hr e)) := by ring
        _ = -edgeWeight o w e.1 := by rw [hsq, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvR), abs_zero, zero_mul, mul_zero, neg_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne; subst hAne
    have hvr : v = r := by
      cases hp : treeUniquePath hTS ⟨v, hv⟩ ⟨r, hr⟩ with
      | nil => rfl
      | cons hadj _ =>
        obtain ⟨e, he, _⟩ := (activeEdgeGraph_adj G ∅).mp hadj
        exact absurd he (Finset.notMem_empty e)
    subst hvr; simp

/-- Centered pseudoinverse column pairing with `W · treeAwaySign` equals `-l_v + |S|⁻¹ ∑ l_u`. -/
lemma sum_singleTreePinvRow_mul_weight_awaySign [Finite V] [Finite G.edgeSet]
    {w : V → V → ℝ} (hsymm : ∀ x y, w x y = w y x) {v : V} (hv : v ∈ S) :
    ∑ e : A, (subsetPathMatrix o S A hTS r hr e v -
        (S.card : ℝ)⁻¹ * ∑ u ∈ S, subsetPathMatrix o S A hTS r hr e u) *
      (edgeWeight o w e.1 * treeAwaySign o S A hTS r hr e) =
    -treeDist S A hTS r hr w v + (S.card : ℝ)⁻¹ * ∑ u ∈ S, treeDist S A hTS r hr w u := by
  have hterm : ∀ e ∈ (Finset.univ : Finset A),
      (subsetPathMatrix o S A hTS r hr e v -
        (S.card : ℝ)⁻¹ * ∑ u ∈ S, subsetPathMatrix o S A hTS r hr e u) *
      (edgeWeight o w e.1 * treeAwaySign o S A hTS r hr e) =
      subsetPathMatrix o S A hTS r hr e v * (edgeWeight o w e.1 * treeAwaySign o S A hTS r hr e) -
      (S.card : ℝ)⁻¹ * ∑ u ∈ S, subsetPathMatrix o S A hTS r hr e u *
        (edgeWeight o w e.1 * treeAwaySign o S A hTS r hr e) := fun _ _ ↦ by
    rw [sub_mul, mul_assoc, Finset.sum_mul]
  have hsumU : ∑ u ∈ S, ∑ e : A, subsetPathMatrix o S A hTS r hr e u *
        (edgeWeight o w e.1 * treeAwaySign o S A hTS r hr e) =
      ∑ u ∈ S, -treeDist S A hTS r hr w u :=
    Finset.sum_congr rfl fun u hu ↦
      sum_subsetPathMatrix_mul_weight_awaySign o S A hA hTS r hr hsymm hu
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm,
    sum_subsetPathMatrix_mul_weight_awaySign o S A hA hTS r hr hsymm hv, hsumU,
    Finset.sum_neg_distrib]; ring

end RootedTreeFormulas

end Papers.arxiv_2005_09152
