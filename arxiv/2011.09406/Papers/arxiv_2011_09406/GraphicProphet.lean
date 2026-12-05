module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchi Chawla, Kira Goldner, Anna R.
   Karlin, J. Benjamin Miller, "Non-Adaptive Matroid Prophet Inequalities", arXiv:2011.09406,
   https://arxiv.org/abs/2011.09406. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Simple
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Papers.arxiv_2011_09406.ExAnteReduction
public import TauCeti.Combinatorics.Graph.Orientation.Basic

import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Factor Non-Adaptive Prophet Inequality for Graphic Matroids (Section 5)

This module formalizes Section 5 (`sec:graphic`, `main.tex:734-898`) of Chawla–Goldner–Karlin–
Miller, *Non-Adaptive Matroid Prophet Inequalities* (`arXiv:2011.09406`), establishing the
`1/32`-approximation non-adaptive prophet inequality for graphic matroids (`Graph.cycleMatroid`
and `SimpleGraph` via `Graph.ofSimpleGraph`).

## Main definitions

* `graphEdgeFinset`, `inEdges`, `outEdges`, `inMass`, `cutEdges`: edge finset, incoming edges,
  outgoing edges, incoming probability mass, and directed cut edges of a `Graph.Orientation`.

## Main results

* `exists_orientation_inMass_le_half` (Lemma 2, `main.tex:803-813`):
  for `p ∈ (1/4) • 𝒫_G`, there exists an orientation `o : G.Orientation` such that every vertex
  has total incoming probability mass at most `1/2`.
* `blockingProb_sdiff_outEdges_le_half` (Corollary 1,
  `main.tex:815-830`): for any non-loop edge `i` directed into `v` and any `S ⊆ E`,
  `b_i(S \ out(v)) ≤ 1/2`.
* `expected_randomCut_ge_one_eighth` (Claim 1, `main.tex:837-857`):
  averaging over a uniformly random vertex cut `(A, V \ A)` yields
  `E_A[∑_{i ∈ Ŝ} p_i t_i (1 - b_i(Ŝ))] ≥ (1/8) ∑_{i ∈ E(G)} p_i t_i`.
* `exists_cut_ge_one_eighth` (`main.tex:877`): derandomization of the random cut.
* `graphic_matroid_prophet_inequality` (Theorem 1, `main.tex:880-895`): for any finite graph `G`
  with independent nonnegative integrable edge weights `X`, there exists a deterministic
  order-oblivious non-adaptive threshold vector `τ : E → ThresholdRule` such that
  `32 · ALG(G, X, τ) ≥ OPT(G, X)` for every arrival order.
* `graphic_matroid_prophet_inequality_randomized`: randomized Algorithm 1 formulation averaging
  over uniform cuts and independent quantile tie-breaking.
* `graphic_matroid_prophet_inequality_continuous`: pure `WithTop ℝ` threshold formulation for
  atomless edge-weight distributions.
* `simpleGraph_prophet_inequality`: direct specialization to `SimpleGraph V`.
-/

public section

namespace Papers.arxiv_2011_09406

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Pointwise

section OrientationHelpers

variable {V E : Type*}

/-- The finset of actual edges of `G` (`G.edgeSet`). -/
noncomputable def graphEdgeFinset [Fintype E] (G : Graph V E) : Finset E := by
  classical
  exact Finset.univ.filter (· ∈ G.edgeSet)

/-- Membership characterization for `graphEdgeFinset`. -/
lemma mem_graphEdgeFinset_iff [Fintype E] {G : Graph V E} {e : E} :
    e ∈ graphEdgeFinset G ↔ e ∈ G.edgeSet := by
  classical
  simp [graphEdgeFinset]

/-- The finset of edges directed into `v` under orientation `o` (`in(v)`, `main.tex:817`). -/
noncomputable def inEdges [Fintype E] (G : Graph V E) (o : G.Orientation) (v : G.vertexSet) :
    Finset E := by
  classical
  exact Finset.univ.filter (fun e : E ↦ ∃ he : e ∈ G.edgeSet, o.head ⟨e, he⟩ = v)

/-- Membership characterization for `inEdges`. -/
lemma mem_inEdges_iff [Fintype E] {G : Graph V E} {o : G.Orientation} {v : G.vertexSet} {e : E} :
    e ∈ inEdges G o v ↔ ∃ he : e ∈ G.edgeSet, o.head ⟨e, he⟩ = v := by
  classical
  simp [inEdges]

/-- The finset of edges directed out of `v` under orientation `o` (`out(v)`, `main.tex:818`). -/
noncomputable def outEdges [Fintype E] (G : Graph V E) (o : G.Orientation) (v : G.vertexSet) :
    Finset E := by
  classical
  exact Finset.univ.filter (fun e : E ↦ ∃ he : e ∈ G.edgeSet, o.tail ⟨e, he⟩ = v)

/-- Membership characterization for `outEdges`. -/
lemma mem_outEdges_iff [Fintype E] {G : Graph V E} {o : G.Orientation} {v : G.vertexSet} {e : E} :
    e ∈ outEdges G o v ↔ ∃ he : e ∈ G.edgeSet, o.tail ⟨e, he⟩ = v := by
  classical
  simp [outEdges]

/-- Total probability mass of incoming edges to vertex `v` (`in-deg(v)`, `main.tex:812`). -/
noncomputable def inMass [Fintype E] (G : Graph V E) (o : G.Orientation) (p : E → ℝ)
    (v : G.vertexSet) : ℝ :=
  ∑ e ∈ inEdges G o v, p e

/-- Evaluation formula for `inMass`. -/
lemma inMass_eq_sum [Fintype E] (G : Graph V E) (o : G.Orientation) (p : E → ℝ)
    (v : G.vertexSet) : inMass G o p v = ∑ e ∈ inEdges G o v, p e := by
  rfl

/-- The finset of edges directed across the cut `(A, V \ A)` from `A` to `V \ A`
(`Ŝ`, `main.tex:836`). -/
noncomputable def cutEdges [Fintype E] (G : Graph V E) (o : G.Orientation)
    (A : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter
    (fun e : E ↦ ∃ he : e ∈ G.edgeSet, (o.tail ⟨e, he⟩).1 ∈ A ∧ (o.head ⟨e, he⟩).1 ∉ A)

/-- Membership characterization for `cutEdges`. -/
lemma mem_cutEdges_iff [Fintype E] {G : Graph V E} {o : G.Orientation} {A : Finset V} {e : E} :
    e ∈ cutEdges G o A ↔
      ∃ he : e ∈ G.edgeSet, (o.tail ⟨e, he⟩).1 ∈ A ∧ (o.head ⟨e, he⟩).1 ∉ A := by
  classical
  simp [cutEdges]

/-- Every edge in `cutEdges G o A` belongs to the edge set `G.edgeSet = G.cycleMatroid.E`. -/
lemma cutEdges_subset_ground [Fintype E] (G : Graph V E) (o : G.Orientation)
    (A : Finset V) : (cutEdges G o A : Set E) ⊆ G.cycleMatroid.E := by
  intro e he
  rw [Graph.cycleMatroid_ground]
  exact (mem_cutEdges_iff.mp he).1

/-- For any edge `e ∈ cutEdges G o A` with head `v`, no edge leaving `v` lies in `cutEdges G o A`,
so `cutEdges G o A \ outEdges G o v = cutEdges G o A`. -/
lemma cutEdges_sdiff_outEdges_eq [Fintype E] [DecidableEq E] (G : Graph V E) (o : G.Orientation)
    {A : Finset V} {e : E} (he : e ∈ cutEdges G o A) (heE : e ∈ G.edgeSet) :
    cutEdges G o A \ outEdges G o (o.head ⟨e, heE⟩) = cutEdges G o A := by
  have hv_notA : (o.head ⟨e, heE⟩).1 ∉ A := by
    obtain ⟨_, _, hnot⟩ := mem_cutEdges_iff.mp he
    exact hnot
  ext f
  simp only [Finset.mem_sdiff, mem_cutEdges_iff, mem_outEdges_iff]
  constructor
  · exact fun h ↦ h.1
  · rintro ⟨hfE, htail, hhead⟩
    refine ⟨⟨hfE, htail, hhead⟩, ?_⟩
    rintro ⟨_, htail_eq⟩
    exact hv_notA (congrArg Subtype.val htail_eq ▸ htail)

end OrientationHelpers

section DirectingTheGraph

variable {V E : Type*}

/-- For any finite subset `U ⊆ V`, the cycle-matroid rank of the set of edges of `G` with all
incident vertices in `U` is at most `U.card`. -/
private lemma cycleMatroid_rk_induced_le_card [Fintype E] (G : Graph V E)
    (U : Finset V) :
    let E_U : Finset E := by
      classical
      exact Finset.univ.filter (fun e : E ↦ e ∈ G.edgeSet ∧ ∀ x, G.Inc e x → x ∈ U)
    G.cycleMatroid.rk (E_U : Set E) ≤ U.card := by
  classical
  intro E_U
  obtain ⟨I, hI⟩ := G.cycleMatroid.exists_isBasis' (E_U : Set E)
  have hI_indep : G.cycleMatroid.Indep I := hI.indep
  have hI_sub : I ⊆ (E_U : Set E) := hI.subset
  have hI_fin : I.Finite := E_U.finite_toSet.subset hI_sub
  rw [hI.rk_eq_ncard]
  obtain ⟨hIE, hGforest⟩ := G.cycleMatroid_indep_iff.mp hI_indep
  let H : Graph V E := (G.induce ((U : Set V) ∩ G.vertexSet)).restrict I
  have hH_le : H ≤ G.restrict I := by
    have hind_le : G.induce ((U : Set V) ∩ G.vertexSet) ≤ G := G.induce_le Set.inter_subset_right
    exact Graph.restrict_mono_left hind_le I
  have hH_forest : H.IsForest := hGforest.anti hH_le
  have hH_verts : H.vertexSet = (U : Set V) ∩ G.vertexSet := by
    simp [H]
  have hH_edges : H.edgeSet = I := by
    ext e
    simp only [H, Graph.edgeSet_restrict, Set.mem_inter_iff, Graph.edgeSet_induce,
      Set.mem_ofPred_eq]
    constructor
    · exact fun h ↦ h.2
    · intro heI
      refine ⟨?_, heI⟩
      have heU : e ∈ E_U := hI_sub heI
      have ⟨heG, hall⟩ := (Finset.mem_filter.mp heU).2
      obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
      exact ⟨x, y, hlink, ⟨hall x hlink.inc_left, hlink.left_mem⟩,
        ⟨hall y hlink.inc_right, hlink.right_mem⟩⟩
  have : Finite H.vertexSet := Set.Finite.to_subtype (U.finite_toSet.subset (by
    rw [hH_verts]; exact Set.inter_subset_left))
  have hforest_card := hH_forest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rw [hH_verts, hH_edges] at hforest_card
  have hV_le : ((U : Set V) ∩ G.vertexSet).ncard ≤ U.card := by
    rw [← Set.ncard_coe_finset U]
    exact Set.ncard_le_ncard Set.inter_subset_left U.finite_toSet
  omega

/-- Inductive core of Lemma 2: for every `U : Finset V`, there exists a head assignment
`head : E → V` orienting every edge with all endpoints in `U` toward a vertex in `U` so that
every vertex `w ∈ U` receives total incoming `p`-mass at most `1/2`. -/
private lemma exists_head_on_finset [Nonempty V] [Finite E]
    (G : Graph V E) {p : E → ℝ} (hp : p ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid) :
    ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      ∃ head : E → V,
        (∀ e : E, e ∈ G.edgeSet → (∀ x, G.Inc e x → x ∈ U) → head e ∈ U ∧ G.Inc e (head e)) ∧
        ∀ w ∈ U, ∀ F : Finset E,
          (∀ e ∈ F, e ∈ G.edgeSet ∧ (∀ x, G.Inc e x → x ∈ U) ∧ head e = w) →
          ∑ e ∈ F, p e ≤ 1 / 2 := by
  classical
  have := Fintype.ofFinite E
  have ⟨hp0, _, hprk⟩ := mem_smul_matroidPolytope_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) hp
  intro n
  induction n with
  | zero =>
    intro U hU
    have hUempty : U = ∅ := Finset.card_eq_zero.mp hU
    subst hUempty
    refine ⟨fun _ ↦ Classical.arbitrary V, ?_, ?_⟩
    · intro e heG hall
      obtain ⟨x, _, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
      exact absurd (hall x hlink.inc_left) (Finset.notMem_empty x)
    · intro w hw
      exact absurd hw (Finset.notMem_empty w)
  | succ m ih =>
    intro U hU
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    let E_U : Finset E := Finset.univ.filter (fun e : E ↦ e ∈ G.edgeSet ∧ ∀ x, G.Inc e x → x ∈ U)
    -- Step 1: Double-count fractional degrees in `U` to find a low-degree vertex `v ∈ U`.
    have hsum_deg :
        ∑ v ∈ U, ∑ e ∈ E_U, (if G.Inc e v then p e else 0) ≤ (1 / 2 : ℝ) * (U.card : ℝ) := by
      rw [Finset.sum_comm]
      have hedge_le : ∀ e ∈ E_U,
          ∑ v ∈ U, (if G.Inc e v then p e else 0) ≤ 2 * p e := by
        intro e heU
        have ⟨heG, _⟩ := (Finset.mem_filter.mp heU).2
        obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
        have hinc_sub : U.filter (fun v ↦ G.Inc e v) ⊆ ({x, y} : Finset V) := by
          intro v hv
          obtain ⟨w, hvw⟩ := (Finset.mem_filter.mp hv).2
          rcases Graph.IsLink.left_eq_or_eq hvw hlink with rfl | rfl
          · exact Finset.mem_insert_self v {y}
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have hcard_le : (U.filter (fun v ↦ G.Inc e v)).card ≤ 2 :=
          (Finset.card_le_card hinc_sub).trans Finset.card_le_two
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcast : ((U.filter (fun v ↦ G.Inc e v)).card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
        exact mul_le_mul_of_nonneg_right hcast (hp0 e)
      have h1 : ∑ e ∈ E_U, ∑ v ∈ U, (if G.Inc e v then p e else 0) ≤ 2 * ∑ e ∈ E_U, p e := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hedge_le
      have hrk_le : G.cycleMatroid.rk (E_U : Set E) ≤ U.card :=
        cycleMatroid_rk_induced_le_card G U
      have h2 : ∑ e ∈ E_U, p e ≤ (1 / 4 : ℝ) * (U.card : ℝ) := by
        calc ∑ e ∈ E_U, p e ≤ (1 / 4 : ℝ) * (G.cycleMatroid.rk (E_U : Set E) : ℝ) := hprk E_U
          _ ≤ (1 / 4 : ℝ) * (U.card : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hrk_le) (by norm_num)
      linarith
    have hex_v : ∃ v ∈ U, ∑ e ∈ E_U, (if G.Inc e v then p e else 0) ≤ 1 / 2 := by
      by_contra hno
      push Not at hno
      have hgt : (1 / 2 : ℝ) * (U.card : ℝ) <
          ∑ v ∈ U, ∑ e ∈ E_U, (if G.Inc e v then p e else 0) := by
        calc (1 / 2 : ℝ) * (U.card : ℝ)
            = ∑ _v ∈ U, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ < ∑ v ∈ U, ∑ e ∈ E_U, (if G.Inc e v then p e else 0) :=
              Finset.sum_lt_sum_of_nonempty hUne hno
      linarith
    obtain ⟨v, hvU, hvdeg⟩ := hex_v
    -- Step 2: Recurse on `U' = U.erase v`.
    have hU'card : (U.erase v).card = m := by
      rw [Finset.card_erase_of_mem hvU, hU]
      omega
    obtain ⟨head', hhead'_inc, hhead'_mass⟩ := ih (U.erase v) hU'card
    -- Step 3: Orient all edges in `E_U` incident to `v` into `v`, and keep `head'` elsewhere.
    let head : E → V := fun e ↦ if G.Inc e v then v else head' e
    refine ⟨head, ?_, ?_⟩
    · intro e heG hall
      unfold head
      split_ifs with hincv
      · exact ⟨hvU, hincv⟩
      · have hall' : ∀ x, G.Inc e x → x ∈ U.erase v := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxv ↦ hincv (hxv ▸ hx), hall x hx⟩
        obtain ⟨hm, hi⟩ := hhead'_inc e heG hall'
        exact ⟨Finset.mem_of_mem_erase hm, hi⟩
    · intro w hwU F hF
      by_cases hwv : w = v
      · subst hwv
        have hsub : F ⊆ E_U.filter (fun e : E ↦ G.Inc e w) := by
          intro e he
          rcases hF e he with ⟨heG, hall, hhead⟩
          have hincw : G.Inc e w := by
            by_contra hnot
            have hall' : ∀ x, G.Inc e x → x ∈ U.erase w := fun x hx ↦
              Finset.mem_erase.mpr ⟨fun hxw ↦ hnot (hxw ▸ hx), hall x hx⟩
            have hmem' := (hhead'_inc e heG hall').1
            simp only [head, hnot, ↓reduceIte] at hhead
            exact (Finset.mem_erase.mp (hhead ▸ hmem')).1 rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, heG, hall⟩, hincw⟩
        calc ∑ e ∈ F, p e
            ≤ ∑ e ∈ E_U.filter (fun e : E ↦ G.Inc e w), p e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hp0 e
          _ = ∑ e ∈ E_U, (if G.Inc e w then p e else 0) := Finset.sum_filter ..
          _ ≤ 1 / 2 := hvdeg
      · have hwU' : w ∈ U.erase v := Finset.mem_erase.mpr ⟨hwv, hwU⟩
        refine hhead'_mass w hwU' F fun e he ↦ ?_
        rcases hF e he with ⟨heG, hall, hhead⟩
        have hnotv : ¬ G.Inc e v := by
          intro hincv
          simp only [head, hincv, ↓reduceIte] at hhead
          exact hwv hhead.symm
        have hall' : ∀ x, G.Inc e x → x ∈ U.erase v := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxv ↦ hnotv (hxv ▸ hx), hall x hx⟩
        have hhead' : head' e = w := by simpa [head, hnotv] using hhead
        exact ⟨heG, hall', hhead'⟩

/-- Lemma 2 (`\label{lem:direction}`, `main.tex:803-813`): for any finite graph `G` and
`p ∈ (1/4) • matroidPolytope G.cycleMatroid`, there exists an orientation `o : G.Orientation`
such that every vertex `v : G.vertexSet` has incoming probability mass `inMass G o p v ≤ 1/2`. -/
theorem exists_orientation_inMass_le_half [Finite V] [Fintype E] (G : Graph V E)
    {p : E → ℝ} (hp : p ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid) :
    ∃ o : G.Orientation, ∀ v : G.vertexSet, inMass G o p v ≤ 1 / 2 := by
  classical
  have := Fintype.ofFinite V
  by_cases hV : Nonempty V
  · have : Nonempty V := hV
    obtain ⟨head, hhead_inc, hhead_mass⟩ :=
      exists_head_on_finset G hp (Fintype.card V) Finset.univ rfl
    let headSub : G.edgeSet → G.vertexSet := fun e ↦
      ⟨head e.1, (hhead_inc e.1 e.2 (fun x _ ↦ Finset.mem_univ x)).2.vertex_mem⟩
    have hincSub : ∀ e : G.edgeSet, G.Inc e.1 (headSub e).1 := fun e ↦
      (hhead_inc e.1 e.2 (fun x _ ↦ Finset.mem_univ x)).2
    refine ⟨Graph.Orientation.ofHead headSub hincSub, fun v ↦ ?_⟩
    unfold inMass
    refine hhead_mass v.1 (Finset.mem_univ v.1)
      (inEdges G (Graph.Orientation.ofHead headSub hincSub) v) fun e he ↦ ?_
    obtain ⟨heG, hhead⟩ := mem_inEdges_iff.mp he
    rw [Graph.Orientation.ofHead_head] at hhead
    exact ⟨heG, fun _ _ ↦ Finset.mem_univ _, congrArg Subtype.val hhead⟩
  · have hnoE : ∀ e : G.edgeSet, False := fun e ↦ by
      obtain ⟨x, _, _⟩ := G.exists_isLink_of_mem_edgeSet e.2
      exact hV ⟨x⟩
    refine ⟨Graph.Orientation.ofHead (fun e ↦ (hnoE e).elim) (fun e ↦ (hnoE e).elim), fun v ↦ ?_⟩
    exact (hV ⟨v.1⟩).elim

end DirectingTheGraph

section IncomingBlockage

variable {V E : Type*}

/-- Key graphic-matroid spanning lemma (`main.tex:826`): if `i` is a non-loop edge linking `u ≠ v`
and `A` contains no edge incident to `v`, then `i` is not spanned by `A` in `G.cycleMatroid`. -/
lemma notMem_cycleMatroid_closure_of_no_inc (G : Graph V E)
    {i : E} {u v : V} (hi : G.IsLink i u v) (huv : u ≠ v)
    {A : Set E} (hiA : i ∉ A) (hno : ∀ e ∈ A, ¬ G.Inc e v) :
    i ∉ G.cycleMatroid.closure A := by
  intro hcl
  obtain ⟨B, hB⟩ := G.cycleMatroid.exists_isBasis' A
  have hBA : B ⊆ A := hB.subset
  have hB_indep : G.cycleMatroid.Indep B := hB.indep
  obtain ⟨hBE, hBforest⟩ := G.cycleMatroid_indep_iff.mp hB_indep
  have hiB : i ∉ B := fun h ↦ hiA (hBA h)
  have hclB : i ∈ G.cycleMatroid.closure B := by
    rwa [hB.closure_eq_closure]
  have hnot_indep : ¬ G.cycleMatroid.Indep (insert i B) := fun hind ↦
    ((hB_indep.insert_indep_iff_of_notMem hiB).mp hind).2 hclB
  have hnot_forest : ¬ (G.restrict (insert i B)).IsForest := by
    intro hf
    exact hnot_indep (G.cycleMatroid_indep_iff.mpr ⟨Set.insert_subset hi.edge_mem hBE, hf⟩)
  have hreach : (G.restrict B).Reachable u v :=
    hBforest.reachable_restrict_of_not_isForest_insert hi hiB hnot_forest
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach.symm
  cases p with
  | nil => exact huv rfl
  | cons e he _ =>
    exact hno e (hBA he.1) he.2.inc_left

/-- Corollary 1 (`\label{cor:inBlockage}`, `main.tex:815-830`): given an orientation `o` with
`∀ v, inMass G o p v ≤ 1/2`, for any non-loop edge `i : G.edgeSet` (`o.tail i ≠ o.head i`) with
head `v = o.head i` and any `S : Finset E`,
`blockingProb G.cycleMatroid p (S \ outEdges G o v) i.1 ≤ 1/2`. -/
theorem blockingProb_sdiff_outEdges_le_half [Fintype E] [DecidableEq E] (G : Graph V E)
    {p : E → ℝ} (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (o : G.Orientation) (ho : ∀ v : G.vertexSet, inMass G o p v ≤ 1 / 2)
    (i : G.edgeSet) (hnonloop : o.tail i ≠ o.head i) (S : Finset E) :
    blockingProb G.cycleMatroid p (S \ outEdges G o (o.head i)) i.1 ≤ 1 / 2 := by
  classical
  set v := o.head i
  set S' := S \ outEdges G o v
  let K : Finset E := (S'.erase i.1) ∩ inEdges G o v
  have hKS' : K ⊆ S' := Finset.inter_subset_left.trans (Finset.erase_subset i.1 S')
  have hiK : i.1 ∉ K := fun h ↦ (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
  have himp : ∀ A : Finset E, A ⊆ S' → i.1 ∉ A → i.1 ∈ G.cycleMatroid.closure (A : Set E) →
      ∃ j ∈ K, j ∈ A := by
    intro A hAS' hiA hcl
    have hne_val : (o.tail i).1 ≠ v.1 := fun h ↦ hnonloop (Subtype.ext h)
    by_contra hnoK
    push Not at hnoK
    have hno_inc : ∀ e ∈ (A : Set E), ¬ G.Inc e v.1 := by
      intro e heA hinc
      have heS' : e ∈ S' := hAS' heA
      have heG : e ∈ G.edgeSet := hinc.edge_mem
      have hnot_out : e ∉ outEdges G o v := (Finset.mem_sdiff.mp heS').2
      have htail_ne : o.tail ⟨e, heG⟩ ≠ v := fun ht ↦
        hnot_out (mem_outEdges_iff.mpr ⟨heG, ht⟩)
      have hhead_eq : o.head ⟨e, heG⟩ = v := by
        obtain ⟨w, hvw⟩ := hinc
        rcases Graph.IsLink.left_eq_or_eq hvw (o.isLink ⟨e, heG⟩) with h1 | h2
        · exact absurd (Subtype.ext h1.symm) htail_ne
        · exact Subtype.ext h2.symm
      have he_in : e ∈ inEdges G o v := mem_inEdges_iff.mpr ⟨heG, hhead_eq⟩
      have he_ne_i : e ≠ i.1 := fun h ↦ hiA (h ▸ heA)
      have heK : e ∈ K := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨he_ne_i, heS'⟩, he_in⟩
      exact hnoK e heK heA
    exact notMem_cycleMatroid_closure_of_no_inc G (o.isLink i) hne_val hiA hno_inc hcl
  calc blockingProb G.cycleMatroid p S' i.1
      ≤ ∑ j ∈ K, p j :=
        blockingProb_le_sum_of_closure_imp_inter G.cycleMatroid hKS' hiK
          (fun j _ _ ↦ hp0 j) (fun j _ _ ↦ hp1 j) himp
    _ ≤ ∑ j ∈ inEdges G o v, p j :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ ↦ hp0 j
    _ = inMass G o p v := rfl
    _ ≤ 1 / 2 := ho v

end IncomingBlockage

section RandomCut

variable {V E : Type*}

/-- Counting identity for a uniformly random vertex subset: for any two distinct vertices `u ≠ v`
in a finite type `α`, exactly one quarter of all subsets `A : Finset α` satisfy `u ∈ A ∧ v ∉ A`. -/
private lemma four_mul_card_cut_filter {α : Type*} [Fintype α] [DecidableEq α]
    {u v : α} (huv : u ≠ v) :
    4 * (Finset.univ.filter (fun A : Finset α ↦ u ∈ A ∧ v ∉ A)).card = 2 ^ Fintype.card α := by
  let S00 := Finset.univ.filter (fun A : Finset α ↦ u ∉ A ∧ v ∉ A)
  let S10 := Finset.univ.filter (fun A : Finset α ↦ u ∈ A ∧ v ∉ A)
  let S01 := Finset.univ.filter (fun A : Finset α ↦ u ∉ A ∧ v ∈ A)
  let S11 := Finset.univ.filter (fun A : Finset α ↦ u ∈ A ∧ v ∈ A)
  have h10_00 : S10.card = S00.card := by
    refine Finset.card_bij (fun A _ ↦ A.erase u) ?_ ?_ ?_
    · intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨_, hv⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase u A,
        fun h ↦ hv (Finset.mem_of_mem_erase h)⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2.1,
        ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2.1, heq]
    · intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨hu, hv⟩
      refine ⟨insert u B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self u B,
        fun h ↦ (Finset.mem_insert.mp h).elim (fun hvu ↦ huv hvu.symm) hv⟩,
        Finset.erase_insert hu⟩
  have h01_00 : S01.card = S00.card := by
    refine Finset.card_bij (fun A _ ↦ A.erase v) ?_ ?_ ?_
    · intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hu, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hu (Finset.mem_of_mem_erase h),
        Finset.notMem_erase v A⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2.2,
        ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2.2, heq]
    · intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨hu, hv⟩
      refine ⟨insert v B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h ↦ (Finset.mem_insert.mp h).elim (fun huv' ↦ huv huv') hu,
        Finset.mem_insert_self v B⟩, Finset.erase_insert hv⟩
  have h11_10 : S11.card = S10.card := by
    refine Finset.card_bij (fun A _ ↦ A.erase v) ?_ ?_ ?_
    · intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hu, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨huv, hu⟩,
        Finset.notMem_erase v A⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2.2,
        ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2.2, heq]
    · intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨hu, hv⟩
      refine ⟨insert v B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hu,
        Finset.mem_insert_self v B⟩, Finset.erase_insert hv⟩
  have hpart : (Finset.univ : Finset (Finset α)).card =
      S00.card + S10.card + S01.card + S11.card := by
    have hunion : (Finset.univ : Finset (Finset α)) = ((S00 ∪ S10) ∪ S01) ∪ S11 := by
      ext A
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S00, S10, S01,
        S11, true_iff]
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> tauto
    have hd1 : Disjoint S00 S10 := Finset.disjoint_left.mpr fun A h1 h2 ↦
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hd2 : Disjoint (S00 ∪ S10) S01 := Finset.disjoint_left.mpr fun A h1 h2 ↦ by
      have hv2 := (Finset.mem_filter.mp h2).2.2
      rcases Finset.mem_union.mp h1 with h | h
      · exact (Finset.mem_filter.mp h).2.2 hv2
      · exact (Finset.mem_filter.mp h).2.2 hv2
    have hd3 : Disjoint ((S00 ∪ S10) ∪ S01) S11 := Finset.disjoint_left.mpr fun A h1 h2 ↦ by
      have ⟨hu2, hv2⟩ := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h | h
        · exact (Finset.mem_filter.mp h).2.1 hu2
        · exact (Finset.mem_filter.mp h).2.2 hv2
      · exact (Finset.mem_filter.mp h3).2.1 hu2
    rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
  have huniv : (Finset.univ : Finset (Finset α)).card = 2 ^ Fintype.card α := by
    rw [Finset.card_univ, Fintype.card_finset]
  change 4 * S10.card = 2 ^ Fintype.card α
  omega

/-- Claim 1 (`\label{claim:randomS}`, `main.tex:837-857`): averaging over a uniformly random cut
`A ⊆ V` yields expected unblocked Bernoulli weight at least `(1/8) ∑_{i ∈ E(G)} p_i t_i`. -/
theorem expected_randomCut_ge_one_eighth [Fintype V] [Fintype E] (G : Graph V E)
    {p t : E → ℝ} (hp : p ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid)
    (ht : ∀ e, 0 ≤ t e) (o : G.Orientation) (ho : ∀ v : G.vertexSet, inMass G o p v ≤ 1 / 2) :
    (1 / 8 : ℝ) * ∑ e ∈ graphEdgeFinset G, p e * t e ≤
      (1 / (2 : ℝ) ^ (Fintype.card V)) *
        ∑ A : Finset V,
          ∑ e ∈ cutEdges G o A,
            p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e) := by
  classical
  have ⟨hp0, hp_le, _⟩ := mem_smul_matroidPolytope_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) hp
  have hp1 : ∀ e, p e ≤ 1 := fun e ↦ (hp_le e).trans (by norm_num)
  have hswap :
      ∑ A : Finset V,
          ∑ e ∈ cutEdges G o A,
            p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e) =
        ∑ e ∈ graphEdgeFinset G,
          ∑ A : Finset V,
            if e ∈ cutEdges G o A then
              p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e)
            else 0 := by
    have hinner : ∀ A : Finset V,
        ∑ e ∈ cutEdges G o A,
            p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e) =
          ∑ e ∈ graphEdgeFinset G,
            if e ∈ cutEdges G o A then
              p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e)
            else 0 := by
      intro A
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext e
      simp only [Finset.mem_filter, mem_graphEdgeFinset_iff, mem_cutEdges_iff]
      exact ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl fun A _ ↦ hinner A, Finset.sum_comm]
  rw [hswap, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e heG_fin ↦ ?_
  have heG : e ∈ G.edgeSet := mem_graphEdgeFinset_iff.mp heG_fin
  let i : G.edgeSet := ⟨e, heG⟩
  by_cases hloop : o.tail i = o.head i
  · -- Self-loop: `p e = 0`, so both sides are `0`.
    have hisLoop : G.cycleMatroid.IsLoop e := by
      rw [G.cycleMatroid_isLoop_iff_exists_isLoopAt]
      exact ⟨(o.tail i).1, (o.tail_eq_head_iff_isLoopAt i).mp hloop⟩
    have hpe0 : p e = 0 := mem_smul_matroidPolytope_eq_zero_of_isLoop hp hisLoop
    simp [hpe0]
  · -- Non-loop edge `i` with `o.tail i ≠ o.head i`.
    have hne_val : (o.tail i).1 ≠ (o.head i).1 := fun h ↦ hloop (Subtype.ext h)
    have hterm_ge : ∀ A : Finset V,
        (if e ∈ cutEdges G o A then p e * t e * (1 / 2 : ℝ) else 0) ≤
          if e ∈ cutEdges G o A then
            p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e)
          else 0 := by
      intro A
      split_ifs with heA
      · have hsdiff := cutEdges_sdiff_outEdges_eq G o heA heG
        have hblk : blockingProb G.cycleMatroid p (cutEdges G o A) e ≤ 1 / 2 := by
          rw [← hsdiff]
          exact blockingProb_sdiff_outEdges_le_half G hp0 hp1 o ho i hloop (cutEdges G o A)
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hp0 e) (ht e))
      · exact le_rfl
    have hcut_eq : (Finset.univ.filter (fun A : Finset V ↦ e ∈ cutEdges G o A)).card =
        (Finset.univ.filter (fun A : Finset V ↦ (o.tail i).1 ∈ A ∧ (o.head i).1 ∉ A)).card := by
      congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cutEdges_iff]
      exact ⟨fun ⟨_, htA, hhA⟩ ↦ ⟨htA, hhA⟩, fun ⟨htA, hhA⟩ ↦ ⟨heG, htA, hhA⟩⟩
    have hcard4 : 4 * (Finset.univ.filter (fun A : Finset V ↦
        (o.tail i).1 ∈ A ∧ (o.head i).1 ∉ A)).card = 2 ^ Fintype.card V :=
      four_mul_card_cut_filter hne_val
    have hsum_ge :
        ((Finset.univ.filter (fun A : Finset V ↦
            (o.tail i).1 ∈ A ∧ (o.head i).1 ∉ A)).card : ℝ) * (p e * t e * (1 / 2 : ℝ)) ≤
          ∑ A : Finset V,
            if e ∈ cutEdges G o A then
              p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e)
            else 0 := by
      calc ((Finset.univ.filter (fun A : Finset V ↦
              (o.tail i).1 ∈ A ∧ (o.head i).1 ∉ A)).card : ℝ) * (p e * t e * (1 / 2 : ℝ))
          = ((Finset.univ.filter (fun A : Finset V ↦ e ∈ cutEdges G o A)).card : ℝ) *
              (p e * t e * (1 / 2 : ℝ)) := by rw [hcut_eq]
        _ = ∑ A : Finset V,
              if e ∈ cutEdges G o A then p e * t e * (1 / 2 : ℝ) else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ A : Finset V,
              if e ∈ cutEdges G o A then
                p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e)
              else 0 := Finset.sum_le_sum fun A _ ↦ hterm_ge A
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card V) := by positivity
    have hcard_real :
        (1 / (2 : ℝ) ^ (Fintype.card V)) *
            (((Finset.univ.filter (fun A : Finset V ↦
              (o.tail i).1 ∈ A ∧ (o.head i).1 ∉ A)).card : ℝ) * (p e * t e * (1 / 2 : ℝ))) =
          (1 / 8 : ℝ) * (p e * t e) := by
      have h4r : (4 : ℝ) * ((Finset.univ.filter (fun A : Finset V ↦
          (o.tail i).1 ∈ A ∧ (o.head i).1 ∉ A)).card : ℝ) = (2 : ℝ) ^ (Fintype.card V) := by
        exact_mod_cast hcard4
      have hne : (2 : ℝ) ^ (Fintype.card V) ≠ 0 := ne_of_gt h2pow_pos
      field_simp [hne]
      rw [← h4r]
      ring
    rw [← hcard_real]
    exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Derandomization of Step 3 (`main.tex:877`): there exists a single deterministic cut
`A : Finset V` whose directed cut edges `Ŝ = cutEdges G o A` achieve unblocked
Bernoulli weight at least `(1/8) ∑_{i ∈ E(G)} p_i t_i`. -/
theorem exists_cut_ge_one_eighth [Finite V] [Fintype E] (G : Graph V E)
    {p t : E → ℝ} (hp : p ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid)
    (ht : ∀ e, 0 ≤ t e) (o : G.Orientation) (ho : ∀ v : G.vertexSet, inMass G o p v ≤ 1 / 2) :
    ∃ A : Finset V,
      (1 / 8 : ℝ) * ∑ e ∈ graphEdgeFinset G, p e * t e ≤
        ∑ e ∈ cutEdges G o A,
          p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e) := by
  classical
  have := Fintype.ofFinite V
  let f : Finset V → ℝ := fun A ↦
    ∑ e ∈ cutEdges G o A,
      p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e)
  have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
  obtain ⟨Astar, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨Astar, ?_⟩
  have havg := expected_randomCut_ge_one_eighth G hp ht o ho
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card V) := by positivity
  have hle : (1 / (2 : ℝ) ^ (Fintype.card V)) * ∑ A : Finset V, f A ≤ f Astar := by
    calc (1 / (2 : ℝ) ^ (Fintype.card V)) * ∑ A : Finset V, f A
        ≤ (1 / (2 : ℝ) ^ (Fintype.card V)) * ∑ _A : Finset V, f Astar :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun A _ ↦ hmax A (Finset.mem_univ A)) (by positivity)
      _ = (1 / (2 : ℝ) ^ (Fintype.card V)) *
            (((Finset.univ : Finset (Finset V)).card : ℝ) * f Astar) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = f Astar := by
          have hcard : ((Finset.univ : Finset (Finset V)).card : ℝ) =
              (2 : ℝ) ^ (Fintype.card V) := by
            rw [Finset.card_univ, Fintype.card_finset]
            norm_cast
          rw [hcard]
          field_simp [ne_of_gt h2pow_pos]
  exact havg.trans hle

end RandomCut

section MainTheorem

variable {V E : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- For `p ∈ matroidPolytope G.cycleMatroid`, summing `((1/4) • p) e * t e` over `graphEdgeFinset G`
equals `(1/4) * ∑ e : E, p e * t e` because coordinates outside `G.edgeSet` vanish. -/
private lemma sum_scaled_graphEdgeFinset_eq [Fintype E] (G : Graph V E) {p t : E → ℝ}
    (hp_poly : p ∈ matroidPolytope G.cycleMatroid) :
    ∑ e ∈ graphEdgeFinset G, ((1 / 4 : ℝ) • p) e * t e = (1 / 4 : ℝ) * ∑ e : E, p e * t e := by
  have hsum_ground : ∑ e : E, p e * t e = ∑ e ∈ graphEdgeFinset G, p e * t e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ henot ↦ ?_
    have henotG : e ∉ G.cycleMatroid.E := by
      rw [G.cycleMatroid_ground]
      exact fun h ↦ henot (mem_graphEdgeFinset_iff.mpr h)
    rw [mem_matroidPolytope_eq_zero_of_notMem hp_poly henotG, zero_mul]
  rw [hsum_ground, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Theorem 1 (`main.tex:880-895`): Non-adaptive `1/32`-approximation prophet inequality for
graphic matroids. For any finite graph `G : Graph V E` with independent nonnegative integrable
edge weights `X : E → Ω → ℝ`, there exists a single deterministic order-oblivious non-adaptive
threshold vector `τ : E → ThresholdRule` such that for EVERY arrival order `order` listing `E`
without duplicates,
`32 · alg G.cycleMatroid μ X τ order ≥ opt G.cycleMatroid μ X`. -/
theorem graphic_matroid_prophet_inequality [Finite V] [Fintype E] (G : Graph V E)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ) :
    ∃ τ : E → ThresholdRule,
      ∀ {order : List E}, order.Nodup → (∀ e : E, e ∈ order) →
        opt G.cycleMatroid μ X ≤ 32 * alg G.cycleMatroid μ X τ order := by
  classical
  obtain ⟨p, t, hp_poly, ht0, hopt_le, hscale⟩ :=
    exAnte_bernoulli_reduction G.cycleMatroid hX_meas hX_nonneg hX_int hX_indep
  obtain ⟨_, _, _, _, _, _, hdet⟩ := hscale (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let p' : E → ℝ := (1 / 4 : ℝ) • p
  have hp'_mem : p' ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid :=
    ⟨p, hp_poly, rfl⟩
  obtain ⟨o, ho⟩ := exists_orientation_inMass_le_half G hp'_mem
  obtain ⟨Astar, hcut⟩ := exists_cut_ge_one_eighth G hp'_mem ht0 o ho
  obtain ⟨τ, _, hτ_bound⟩ := hdet (cutEdges_subset_ground G o Astar)
  refine ⟨τ, fun {order} hnodup hmem ↦ ?_⟩
  have halg_ge := hτ_bound hnodup (fun e _ ↦ hmem e)
  have hsum_scaled := sum_scaled_graphEdgeFinset_eq G (t := t) hp_poly
  have hcut_eq :
      ∑ e ∈ cutEdges G o Astar,
          p' e * t e * (1 - blockingProb G.cycleMatroid p' (cutEdges G o Astar) e) =
        ∑ e ∈ cutEdges G o Astar,
          ((1 / 4 : ℝ) * p e) * t e *
            (1 - blockingProb G.cycleMatroid ((1 / 4 : ℝ) • p) (cutEdges G o Astar) e) := rfl
  rw [hcut_eq] at hcut
  linarith [hopt_le, hsum_scaled, hcut, halg_ge]

/-- Randomized Algorithm 1 formulation (`main.tex:866-895`): there exist an orientation `o` and a
scaled quantile-threshold family `qt` such that averaging the algorithm's value over a uniformly
random cut `A ⊆ V` and independent quantile tie-breaking `C ⊆ cutEdges G o A` achieves
`32 · E[ALG] ≥ OPT` for every arrival order. -/
theorem graphic_matroid_prophet_inequality_randomized [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ) :
    ∃ (o : G.Orientation) (qt : E → QuantileThreshold),
      ∀ {order : List E}, order.Nodup → (∀ e : E, e ∈ order) →
        opt G.cycleMatroid μ X ≤
          32 * ((1 / (2 : ℝ) ^ (Fintype.card V)) *
            ∑ A : Finset V,
              ∑ C ∈ (cutEdges G o A).powerset,
                bernoulliSubsetWeight (fun j ↦ (qt j).prob) (cutEdges G o A) C *
                  alg G.cycleMatroid μ X (realizedRule qt (cutEdges G o A) C) order) := by
  classical
  obtain ⟨p, t, hp_poly, ht0, hopt_le, hscale⟩ :=
    exAnte_bernoulli_reduction G.cycleMatroid hX_meas hX_nonneg hX_int hX_indep
  obtain ⟨qt, _, hqt_acc, hqt_val, _, _, _⟩ := hscale (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let p' : E → ℝ := (1 / 4 : ℝ) • p
  have hp'_mem : p' ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid := ⟨p, hp_poly, rfl⟩
  have ⟨hp'0, hp'_le, _⟩ := mem_smul_matroidPolytope_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) hp'_mem
  have hp'1 : ∀ e, p' e ≤ 1 := fun e ↦ (hp'_le e).trans (by norm_num)
  obtain ⟨o, ho⟩ := exists_orientation_inMass_le_half G hp'_mem
  refine ⟨o, qt, fun {order} hnodup hmem ↦ ?_⟩
  have hcut_avg := expected_randomCut_ge_one_eighth G hp'_mem ht0 o ho
  have hper_cut : ∀ A : Finset V,
      ∑ e ∈ cutEdges G o A,
          p' e * t e * (1 - blockingProb G.cycleMatroid p' (cutEdges G o A) e) ≤
        ∑ C ∈ (cutEdges G o A).powerset,
          bernoulliSubsetWeight (fun j ↦ (qt j).prob) (cutEdges G o A) C *
            alg G.cycleMatroid μ X (realizedRule qt (cutEdges G o A) C) order := by
    intro A
    set S := cutEdges G o A
    have havg := avg_realizedRule_lowerBound_eq G.cycleMatroid (μ := μ) (X := X) qt S
    have hacc_eq : (fun j ↦ (qt j).acceptProb μ (X j)) = p' := by
      funext j; exact hqt_acc j
    rw [hacc_eq] at havg
    have h1 : ∑ e ∈ S, p' e * t e * (1 - blockingProb G.cycleMatroid p' S e) ≤
        ∑ e ∈ S, (qt e).expectedVal μ (X e) * (1 - blockingProb G.cycleMatroid p' S e) := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have h1sub : 0 ≤ 1 - blockingProb G.cycleMatroid p' S e :=
        sub_nonneg.mpr (blockingProb_le_one G.cycleMatroid (fun j _ _ ↦ hp'0 j)
          (fun j _ _ ↦ hp'1 j))
      exact mul_le_mul_of_nonneg_right (hqt_val e) h1sub
    rw [← havg] at h1
    refine h1.trans (Finset.sum_le_sum fun C hC ↦ ?_)
    have hw0 : 0 ≤ bernoulliSubsetWeight (fun j ↦ (qt j).prob) S C :=
      bernoulliSubsetWeight_nonneg (Finset.mem_powerset.mp hC)
        (fun j _ ↦ (qt j).prob_nonneg) (fun j _ ↦ (qt j).prob_le_one)
    refine mul_le_mul_of_nonneg_left ?_ hw0
    have hblock_eq : ∀ e ∈ S,
        blockingProb G.cycleMatroid
          (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) Finset.univ e =
        blockingProb G.cycleMatroid
          (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) S e := by
      intro e _
      refine blockingProb_eq_of_zero_outside G.cycleMatroid (Finset.subset_univ S)
        fun j _ hjS ↦ ?_
      rw [realizedRule_of_notMem qt hjS]
      simp
    have halg := alg_ge_sum_expected_unblocked G.cycleMatroid hX_meas hX_nonneg hX_int hX_indep
      (realizedRule qt S C) (cutEdges_subset_ground G o A) hnodup (fun e _ ↦ hmem e)
    have hrew : ∑ e ∈ S,
          (∫ ω, Set.indicator {ω' | (realizedRule qt S C e).accepts (X e ω')} (X e) ω ∂μ) *
            (1 - blockingProb G.cycleMatroid
              (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) S e) =
        ∑ e ∈ S,
          (∫ ω, Set.indicator {ω' | (realizedRule qt S C e).accepts (X e ω')} (X e) ω ∂μ) *
            (1 - blockingProb G.cycleMatroid
              (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) Finset.univ e) := by
      refine Finset.sum_congr rfl fun e heS ↦ ?_
      rw [hblock_eq e heS]
    exact hrew ▸ halg
  have havg_le :
      (1 / (2 : ℝ) ^ (Fintype.card V)) *
          ∑ A : Finset V,
            ∑ e ∈ cutEdges G o A,
              p' e * t e * (1 - blockingProb G.cycleMatroid p' (cutEdges G o A) e) ≤
        (1 / (2 : ℝ) ^ (Fintype.card V)) *
          ∑ A : Finset V,
            ∑ C ∈ (cutEdges G o A).powerset,
              bernoulliSubsetWeight (fun j ↦ (qt j).prob) (cutEdges G o A) C *
                alg G.cycleMatroid μ X (realizedRule qt (cutEdges G o A) C) order :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ ↦ hper_cut A) (by positivity)
  have hsum_scaled := sum_scaled_graphEdgeFinset_eq G (t := t) hp_poly
  linarith [hopt_le, hsum_scaled, hcut_avg, havg_le]

/-- Theorem 1 for atomless (continuous) edge-weight distributions (`main.tex:880-895`): there
exists a single deterministic extended threshold vector `T : E → WithTop ℝ` (accepting
`X_e ≥ T_e`, with `T_e = ⊤` for ignored edges) achieving `32 · ALG ≥ OPT` for every arrival
order. -/
theorem graphic_matroid_prophet_inequality_continuous [Finite V] [Fintype E] (G : Graph V E)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ)
    (hatom : ∀ e c, μ {ω | X e ω = c} = 0) :
    ∃ T : E → WithTop ℝ,
      ∀ {order : List E}, order.Nodup → (∀ e : E, e ∈ order) →
        opt G.cycleMatroid μ X ≤
          32 * alg G.cycleMatroid μ X (fun e ↦ ThresholdRule.ofWithTop (T e)) order := by
  classical
  obtain ⟨p, t, hp_poly, ht0, hopt_le, hscale⟩ :=
    exAnte_bernoulli_reduction G.cycleMatroid hX_meas hX_nonneg hX_int hX_indep
  obtain ⟨_, _, _, _, _, hcont, _⟩ := hscale (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let p' : E → ℝ := (1 / 4 : ℝ) • p
  have hp'_mem : p' ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid := ⟨p, hp_poly, rfl⟩
  obtain ⟨o, ho⟩ := exists_orientation_inMass_le_half G hp'_mem
  obtain ⟨Astar, hcut⟩ := exists_cut_ge_one_eighth G hp'_mem ht0 o ho
  obtain ⟨T_S, _, _, hT_bound⟩ := hcont hatom (cutEdges_subset_ground G o Astar)
  refine ⟨T_S, fun {order} hnodup hmem ↦ ?_⟩
  have halg_ge := hT_bound hnodup (fun e _ ↦ hmem e)
  have hsum_scaled := sum_scaled_graphEdgeFinset_eq G (t := t) hp_poly
  have hcut_eq :
      ∑ e ∈ cutEdges G o Astar,
          p' e * t e * (1 - blockingProb G.cycleMatroid p' (cutEdges G o Astar) e) =
        ∑ e ∈ cutEdges G o Astar,
          ((1 / 4 : ℝ) * p e) * t e *
            (1 - blockingProb G.cycleMatroid ((1 / 4 : ℝ) • p) (cutEdges G o Astar) e) := rfl
  rw [hcut_eq] at hcut
  linarith [hopt_le, hsum_scaled, hcut, halg_ge]

/-- Direct specialization of Theorem 1 to a `SimpleGraph V` via `Graph.ofSimpleGraph G`. -/
theorem simpleGraph_prophet_inequality [Fintype V] (G : SimpleGraph V)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Sym2 V → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ) :
    ∃ τ : Sym2 V → ThresholdRule,
      ∀ {order : List (Sym2 V)}, order.Nodup → (∀ e : Sym2 V, e ∈ order) →
        opt (Graph.ofSimpleGraph G).cycleMatroid μ X ≤
          32 * alg (Graph.ofSimpleGraph G).cycleMatroid μ X τ order :=
  graphic_matroid_prophet_inequality (Graph.ofSimpleGraph G) hX_meas hX_nonneg hX_int hX_indep

end MainTheorem

end Papers.arxiv_2011_09406
