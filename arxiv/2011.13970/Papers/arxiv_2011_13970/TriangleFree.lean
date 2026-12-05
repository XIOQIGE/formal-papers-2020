module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Alex Alochukwu, "Wiener
   index in graphs with given minimum degree and maximum degree", arXiv:2011.13970,
   https://arxiv.org/abs/2011.13970, DOI: https://doi.org/10.46298/dmtcs.6956. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WeightedDistance
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wiener Index and Average Distance of Triangle-Free Graphs

This module formalizes the upper bound on the mean distance and Wiener index of triangle-free
graphs from Section 5 of Dankelmann and Alochukwu,
"Wiener index in graphs with given minimum degree and maximum degree", `arXiv:2011.13970`, under
standard Lean axioms. The sharpness construction is formalized in
`Papers.arxiv_2011_13970.TriangleFreeSharpness`.

## Main declarations

* `Papers.arxiv_2011_13970.theo2_triangleFree_meanDist_le`: upper bound on `G.meanDist` for
  connected triangle-free graphs with `3 ≤ G.minDegree`.
* `Papers.arxiv_2011_13970.theo2_triangleFree_wienerIndex_le`: equivalent upper bound on
  `G.weightedWienerIndex (fun _ ↦ 1)`.

## Source correspondence

*  (upper bound, lines 654–823):
  `theo2_triangleFree_meanDist_le`, `theo2_triangleFree_wienerIndex_le`.
-/

@[expose] public section

namespace Papers.arxiv_2011_13970

open SimpleGraph

/-! ### 1. Triangle-Free Neighborhood Helpers and Double-Star Packings -/

section PackingTree

private lemma not_adj_of_triangleFree {V : Type*} {G : SimpleGraph V} (htf : G.CliqueFree 3)
    {u a b : V} (hua : G.Adj u a) (hub : G.Adj u b) : ¬ G.Adj a b := fun hab ↦
  isIndepSet_neighborSet_of_triangleFree G htf u
    ((mem_neighborSet G u a).mpr hua) ((mem_neighborSet G u b).mpr hub) hab.ne hab

private lemma card_add_card_le_of_triangleFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ Fintype.card V := by
  classical
  simp_rw [← card_neighborFinset_eq_degree]; rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun z hzu hzv ↦ not_adj_of_triangleFree htf huv
      ((mem_neighborFinset G u z).mp hzu) ((mem_neighborFinset G v z).mp hzv))]
  exact Finset.card_le_univ _

private def doubleStar {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ e ∨ y ∈ e)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩; loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

private lemma doubleStar_support_eq {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : (doubleStar G e).support = { x | ∃ a ∈ e, x = a ∨ G.Adj a x } := by
  ext x; constructor
  · rintro ⟨y, hy, hx | hy'⟩; exacts [⟨x, hx, Or.inl rfl⟩, ⟨y, hy', Or.inr hy.symm⟩]
  · rintro ⟨a, ha, rfl | hax⟩
    · obtain ⟨u, v⟩ := e; have huv : G.Adj u v := he
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      exacts [⟨v, huv, Or.inl ha⟩, ⟨u, huv.symm, Or.inl ha⟩]
    · exact ⟨a, hax.symm, Or.inr ha⟩

private lemma doubleStar_isAcyclic {V : Type*} {G : SimpleGraph V} (htf : G.CliqueFree 3)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : (doubleStar G e).IsAcyclic := by
  classical
  obtain ⟨u, v⟩ := e; have he' : G.Adj u v := he; intro x₀ c hc
  have hex : ∃ z ∈ c.support, z ∉ s(u, v) := by
    by_contra hsub; push Not at hsub
    have hle : c.support.tail.length ≤ ({u, v} : Finset V).card := by
      rw [← List.toFinset_card_of_nodup hc.support_nodup]; exact Finset.card_le_card fun z hz ↦ by
        simpa [Sym2.mem_iff] using hsub z (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
    have : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    have : c.support.tail.length = c.length := by
      rw [List.length_tail, c.length_support]; have := hc.three_le_length; omega
    have := hc.three_le_length; omega
  obtain ⟨z, hz_supp, hz_nmem⟩ := hex
  let c' := c.rotate z hz_supp; have hc' : c'.IsCycle := hc.rotate hz_supp
  have h1 := c'.adj_snd hc'.not_nil; have h2 := (c'.adj_penultimate hc'.not_nil).symm
  rcases Sym2.mem_iff.mp (h1.2.resolve_left hz_nmem) with r1 | r1 <;>
    rcases Sym2.mem_iff.mp (h2.2.resolve_left hz_nmem) with r2 | r2
  exacts [hc'.snd_ne_penultimate (r1.trans r2.symm),
    not_adj_of_triangleFree htf h1.1 h2.1 (by rw [r1, r2]; exact he'),
    not_adj_of_triangleFree htf h2.1 h1.1 (by rw [r2, r1]; exact he'),
    hc'.snd_ne_penultimate (r1.trans r2.symm)]

private lemma doubleStar_reachable_on_support {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) {x y : V}
    (hx : x ∈ (doubleStar G e).support) (hy : y ∈ (doubleStar G e).support) :
    (doubleStar G e).Reachable x y := by
  obtain ⟨u, v⟩ := e; have he' : G.Adj u v := he
  have huv : (doubleStar G s(u, v)).Adj u v := ⟨he', Or.inl (Sym2.mem_mk_left u v)⟩
  have hto : ∀ z ∈ (doubleStar G s(u, v)).support,
      (doubleStar G s(u, v)).Reachable z u := fun z hz ↦ by
    rw [doubleStar_support_eq he] at hz; obtain ⟨a, ha, rfl | haz⟩ := hz
    · rcases Sym2.mem_iff.mp ha with rfl | rfl; exacts [Reachable.refl _, huv.symm.reachable]
    · have hza : (doubleStar G s(u, v)).Adj z a := ⟨haz.symm, Or.inr ha⟩
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      exacts [hza.reachable, hza.reachable.trans huv.symm.reachable]
  exact (hto x hx).trans (hto y hy).symm

private lemma lineGraph_edist_le_one_of_mem {V : Type*} {G : SimpleGraph V}
    {a b : G.edgeSet} {v : V} (ha : v ∈ a.1) (hb : v ∈ b.1) : G.lineGraph.edist a b ≤ 1 := by
  by_cases hab : a = b; · subst hab; simp
  · exact (G.lineGraph.edist_eq_one_iff_adj.mpr ⟨hab, ⟨v, ha, hb⟩⟩).le

private lemma lineGraph_edist_le_of_le {V : Type*} {T₁ T₂ : SimpleGraph V} (hle : T₁ ≤ T₂)
    {a b : Sym2 V} (ha₁ : a ∈ T₁.edgeSet) (hb₁ : b ∈ T₁.edgeSet) :
    T₂.lineGraph.edist ⟨a, edgeSet_mono hle ha₁⟩ ⟨b, edgeSet_mono hle hb₁⟩ ≤
      T₁.lineGraph.edist ⟨a, ha₁⟩ ⟨b, hb₁⟩ :=
  SimpleGraph.Hom.edist_le
    ({ toFun := fun e ↦ ⟨e.1, edgeSet_mono hle e.2⟩,
       map_rel' := fun {_ _} ⟨hne, ⟨v, hvx, hvy⟩⟩ ↦ ⟨fun h ↦ hne (Subtype.ext
         (congrArg (fun z : T₂.edgeSet ↦ z.1) h)), ⟨v, hvx, hvy⟩⟩ } :
       T₁.lineGraph →g T₂.lineGraph) ⟨a, ha₁⟩ ⟨b, hb₁⟩

private lemma exists_adj_of_walk_length_ge_one {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (hp : 1 ≤ p.length) :
    ∃ x₁ : V, ∃ (hadj : G.Adj x x₁) (q : G.Walk x₁ y), p = .cons hadj q ∧ q.length + 1 = p.length :=
  match p with | .nil => by simp at hp | .cons hadj q => ⟨_, hadj, q, rfl, rfl⟩

private lemma isAcyclic_sup_disjoint_support {V : Type*} {T₁ T₂ : SimpleGraph V}
    (h1 : T₁.IsAcyclic) (h2 : T₂.IsAcyclic)
    (hdisj : Disjoint T₁.support T₂.support) : (T₁ ⊔ T₂).IsAcyclic := by
  have hhalf : ∀ {A B : SimpleGraph V}, A.IsAcyclic → Disjoint A.support B.support → ∀ {x₀ : V},
      x₀ ∈ A.support → ∀ (c : (A ⊔ B).Walk x₀ x₀), ¬ c.IsCycle := fun {A B} hA hd x₀ hx₀ c hc ↦ by
    have htr : ∀ {u v : V} (p : (A ⊔ B).Walk u v), u ∈ A.support →
        ∀ e ∈ p.edges, e ∈ A.edgeSet := fun p hu ↦ by
      induction p with
      | nil => simp
      | @cons a b w hab q ih =>
        have ⟨hAab, hbA⟩ : A.Adj a b ∧ b ∈ A.support := by
          rcases hab with h | h; exacts [⟨h, ⟨a, h.symm⟩⟩, (Set.disjoint_left.mp hd hu ⟨b, h⟩).elim]
        intro e he; rcases List.mem_cons.mp he with rfl | heq; exacts [hAab, ih hbA e heq]
    exact hA (c.transfer A (htr c hx₀)) (hc.transfer (htr c hx₀))
  intro x₀ c hc; by_cases hx₀ : x₀ ∈ T₁.support
  · exact hhalf h1 hdisj hx₀ c hc
  · have hx₀2 : x₀ ∈ T₂.support := by
      rcases c.adj_snd hc.not_nil with h | h; exacts [(hx₀ ⟨_, h⟩).elim, ⟨_, h⟩]
    have htr' : ∀ e ∈ c.edges, e ∈ (T₂ ⊔ T₁).edgeSet := fun e he ↦ by
      induction e using Sym2.ind with | _ a b => exact Or.symm (c.edges_subset_edgeSet he)
    exact hhalf h2 hdisj.symm hx₀2 (c.transfer (T₂ ⊔ T₁) htr') (hc.transfer htr')

private lemma not_reachable_sup_of_disjoint_support {V : Type*} {T₁ T₂ : SimpleGraph V}
    (hdisj : Disjoint T₁.support T₂.support) {u v : V}
    (hu : u ∈ T₁.support) (hv : v ∈ T₂.support) : ¬ (T₁ ⊔ T₂).Reachable u v := by
  rintro ⟨p⟩
  have hstay : ∀ {a b : V} (q : (T₁ ⊔ T₂).Walk a b), a ∈ T₁.support → b ∈ T₁.support :=
    fun q ha ↦ by
    induction q with
    | nil => exact ha
    | @cons x y z hxy r ih =>
      apply ih; rcases hxy with h1 | h2
      exacts [⟨x, h1.symm⟩, (Set.disjoint_left.mp hdisj ha ⟨y, h2⟩).elim]
  exact Set.disjoint_left.mp hdisj (hstay p hu) hv

private structure PartialTree {V : Type*} (G : SimpleGraph V) (e₁ : Sym2 V)
    (M : Finset (Sym2 V)) (T₂ : SimpleGraph V) : Prop where
  mem_e₁ : e₁ ∈ M
  subset_edges : ∀ e ∈ M, e ∈ G.edgeSet
  pairwise_dist : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, 3 ≤ G.dist x y
  le_G : T₂ ≤ G
  acyclic : T₂.IsAcyclic
  doubleStars_le : ∀ e ∈ M, doubleStar G e ≤ T₂
  support_eq : T₂.support = { x | ∃ e ∈ M, ∃ a ∈ e, x = a ∨ G.Adj a x }
  reach_support : ∀ x ∈ T₂.support, ∀ y ∈ T₂.support, T₂.Reachable x y
  lineConn : ∀ e ∈ M, ∀ f ∈ M, Relation.ReflTransGen
    (fun a b : Sym2 V ↦ a ∈ M ∧ b ∈ M ∧
      ∃ (ha : a ∈ T₂.edgeSet) (hb : b ∈ T₂.edgeSet), T₂.lineGraph.edist ⟨a, ha⟩ ⟨b, hb⟩ ≤ 4) e f

private lemma partialTree_singleton {V : Type*} {G : SimpleGraph V} (htf : G.CliqueFree 3)
    {e₁ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) : PartialTree G e₁ {e₁} (doubleStar G e₁) := by
  refine ⟨Finset.mem_singleton_self e₁, fun e he ↦ (Finset.mem_singleton.mp he) ▸ he₁,
    fun e he f hf hne ↦ by rw [Finset.mem_singleton] at he hf; exact absurd (he.trans hf.symm) hne,
    fun _ _ h ↦ h.1, doubleStar_isAcyclic htf he₁, fun e he ↦ (Finset.mem_singleton.mp he) ▸ le_rfl,
    by rw [doubleStar_support_eq he₁]; simp,
    fun _ hx _ hy ↦ doubleStar_reachable_on_support he₁ hx hy,
    fun e he f hf ↦ by rw [Finset.mem_singleton] at he hf; subst he hf; exact .refl⟩

private lemma exists_dist_eq_three_of_far {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {M : Finset (Sym2 V)} (VM : Finset V)
    (hVM_mem : ∀ y, y ∈ VM ↔ ∃ f ∈ M, y ∈ f) (hVM_ne : VM.Nonempty)
    (hex : ∃ e ∈ G.edgeSet, ∀ f ∈ M, ∀ x ∈ e, ∀ y ∈ f, 3 ≤ G.dist x y) :
    ∃ e ∈ G.edgeSet, ∃ x ∈ e, ∃ y ∈ VM,
      (∀ f ∈ M, ∀ a ∈ e, ∀ b ∈ f, 3 ≤ G.dist a b) ∧ G.dist x y = 3 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let cand : Finset (Sym2 V × V × V) := (G.edgeFinset ×ˢ (Finset.univ ×ˢ VM)).filter fun t ↦
    (∀ f ∈ M, ∀ a ∈ t.1, ∀ b ∈ f, 3 ≤ G.dist a b) ∧ t.2.1 ∈ t.1
  have hcand_ne : cand.Nonempty := by
    obtain ⟨e₀, he₀, he₀_far⟩ := hex; obtain ⟨a₀, b₀⟩ := e₀; obtain ⟨y₀, hy₀⟩ := hVM_ne
    exact ⟨(s(a₀, b₀), a₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨G.mem_edgeFinset.mpr he₀, Finset.mem_product.mpr ⟨Finset.mem_univ _, hy₀⟩⟩,
      he₀_far, Sym2.mem_mk_left a₀ b₀⟩⟩
  obtain ⟨⟨e, x, y⟩, hmin_mem, hmin⟩ :=
    Finset.exists_min_image cand (fun t ↦ G.dist t.2.1 t.2.2) hcand_ne
  obtain ⟨hprod, he_far, hx_e⟩ := Finset.mem_filter.mp hmin_mem
  have he_edge := (Finset.mem_product.mp hprod).1
  have hy_VM := (Finset.mem_product.mp (Finset.mem_product.mp hprod).2).2
  have hge3 : 3 ≤ G.dist x y := by
    obtain ⟨f, hfM, hyf⟩ := (hVM_mem y).mp hy_VM; exact he_far f hfM x hx_e y hyf
  have hle3 : G.dist x y ≤ 3 := by
    by_contra hgt; push Not at hgt; obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    obtain ⟨x₁, hadj_xx1, q, _, hq_len⟩ := exists_adj_of_walk_length_ge_one p (by omega)
    have he'_far : ∀ f ∈ M, ∀ a ∈ s(x, x₁), ∀ b ∈ f, 3 ≤ G.dist a b := fun f hfM a ha b hb ↦ by
      rcases Sym2.mem_iff.mp ha with rfl | hax1
      · exact he_far f hfM _ hx_e b hb
      · rw [hax1]; have hle_xb := hmin (e, x, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨he_edge, Finset.mem_product.mpr ⟨Finset.mem_univ _, (hVM_mem b).mpr ⟨f, hfM, hb⟩⟩⟩,
          he_far, hx_e⟩)
        have := hG.dist_triangle (u := x) (v := x₁) (w := b)
        have : G.dist x x₁ = 1 := dist_eq_one_iff_adj.mpr hadj_xx1; dsimp only at hle_xb; omega
    have hle_min := hmin (s(x, x₁), x₁, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨G.mem_edgeFinset.mpr hadj_xx1, Finset.mem_product.mpr ⟨Finset.mem_univ _, hy_VM⟩⟩,
      he'_far, Sym2.mem_mk_right x x₁⟩)
    have hqx1 : G.dist x₁ y ≤ q.length := dist_le q; dsimp only at hle_min; omega
  exact ⟨e, G.mem_edgeFinset.mp he_edge, x, hx_e, y, hy_VM, he_far, by omega⟩

private lemma partialTree_step {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (htf : G.CliqueFree 3) {e₁ : Sym2 V}
    {M : Finset (Sym2 V)} {T₂ : SimpleGraph V} (hP : PartialTree G e₁ M T₂)
    (hex : ∃ e ∈ G.edgeSet, ∀ f ∈ M, ∀ x ∈ e, ∀ y ∈ f, 3 ≤ G.dist x y) :
    ∃ e ∈ G.edgeSet, e ∉ M ∧ ∃ T₂' : SimpleGraph V, PartialTree G e₁ (insert e M) T₂' := by
  classical
  let VM : Finset V := M.biUnion Sym2.toFinset
  have hVM_mem : ∀ y, y ∈ VM ↔ ∃ f ∈ M, y ∈ f := fun y ↦ by simp [VM]
  have hVM_ne : VM.Nonempty := by
    obtain ⟨u, v⟩ := e₁; exact ⟨u, (hVM_mem u).mpr ⟨s(u, v), hP.mem_e₁, Sym2.mem_mk_left u v⟩⟩
  obtain ⟨e, he_edgeSet, x, hx_e, y, hy_VM, he_far, hdist_eq3⟩ :=
    exists_dist_eq_three_of_far hG VM hVM_mem hVM_ne hex
  obtain ⟨py, hpy⟩ := hG.exists_walk_length_eq_dist y x
  have hpy3 : py.length = 3 := by rw [hpy, G.dist_comm, hdist_eq3]
  obtain ⟨y₁, hadj01, q1, _, hq1⟩ := exists_adj_of_walk_length_ge_one py (by omega)
  obtain ⟨y₂, hadj12, q2, _, hq2⟩ := exists_adj_of_walk_length_ge_one q1 (by omega)
  obtain ⟨x', hadj23, q3, _, hq3⟩ := exists_adj_of_walk_length_ge_one q2 (by omega)
  have hx'_eq : x' = x := by cases q3 with | nil => rfl | cons _ _ => simp at hq3; omega
  subst x'; obtain ⟨f₀, hf₀M, hyf₀⟩ := (hVM_mem y).mp hy_VM
  have he_nmem : e ∉ M := fun heM ↦ by have := he_far e heM x hx_e x hx_e; simp at this
  have hy1_supp2 : y₁ ∈ T₂.support := ⟨y, (hP.doubleStars_le f₀ hf₀M ⟨hadj01, Or.inl hyf₀⟩).symm⟩
  have hy2_supp_e : y₂ ∈ (doubleStar G e).support := ⟨x, ⟨hadj23, Or.inr hx_e⟩⟩
  have hdisj_supp : Disjoint T₂.support (doubleStar G e).support := by
    rw [Set.disjoint_left]; intro z hz2 hze
    rw [hP.support_eq] at hz2; rw [doubleStar_support_eq he_edgeSet] at hze
    obtain ⟨g, hgM, b, hbg, hzb⟩ := hz2; obtain ⟨a, hae, hza⟩ := hze
    have hdaz : G.dist a z ≤ 1 := by rcases hza with rfl | haz <;> simp [dist_eq_one_iff_adj.mpr, *]
    rcases hzb with rfl | hbz
    · have := he_far g hgM a hae z hbg; omega
    · have := (dist_eq_one_iff_adj.mpr hbz.symm).le
      have := hG.dist_triangle (u := a) (v := z) (w := b); have := he_far g hgM a hae b hbg; omega
  let T₂' : SimpleGraph V := T₂ ⊔ doubleStar G e ⊔ SimpleGraph.edge y₁ y₂
  have hle_G' : T₂' ≤ G := sup_le (sup_le hP.le_G fun _ _ h ↦ h.1) fun a b hab ↦ by
    rw [edge_adj] at hab; rcases hab with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩; exacts [hadj12, hadj12.symm]
  have hacyc' : T₂'.IsAcyclic := (isAcyclic_sup_disjoint_support hP.acyclic
    (doubleStar_isAcyclic htf he_edgeSet) hdisj_supp).sup_edge_of_not_reachable
    (not_reachable_sup_of_disjoint_support hdisj_supp hy1_supp2 hy2_supp_e)
  have hds_le' : ∀ g ∈ insert e M, doubleStar G g ≤ T₂' := fun g hg ↦ by
    rcases Finset.mem_insert.mp hg with rfl | hgM
    exacts [le_sup_right.trans le_sup_left,
      (hP.doubleStars_le g hgM).trans (le_sup_left.trans le_sup_left)]
  have hedg12 : (SimpleGraph.edge y₁ y₂).Adj y₁ y₂ := by
    rw [edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hadj12.ne⟩
  have hsupp_split : T₂'.support = T₂.support ∪ (doubleStar G e).support := by
    ext z; constructor
    · rintro ⟨w, (hw | hw) | hw⟩; exacts [Or.inl ⟨w, hw⟩, Or.inr ⟨w, hw⟩, by
        rw [edge_adj] at hw; rcases hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl hy1_supp2, Or.inr hy2_supp_e]]
    · rintro (hz | hz); exacts [support_mono (le_sup_left.trans le_sup_left) hz,
        support_mono (le_sup_right.trans le_sup_left) hz]
  have hsupp_eq' : T₂'.support = { z | ∃ g ∈ insert e M, ∃ a ∈ g, z = a ∨ G.Adj a z } := by
    rw [hsupp_split, hP.support_eq, doubleStar_support_eq he_edgeSet]
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert]; constructor
    · rintro (⟨g, hg, ha⟩ | ⟨a, ha⟩); exacts [⟨g, Or.inr hg, ha⟩, ⟨e, Or.inl rfl, a, ha⟩]
    · rintro ⟨g, rfl | hg, ha⟩; exacts [Or.inr ha, Or.inl ⟨g, hg, ha⟩]
  have hreach' : ∀ z₁ ∈ T₂'.support, ∀ z₂ ∈ T₂'.support, T₂'.Reachable z₁ z₂ := by
    have hto_y1 : ∀ z ∈ T₂'.support, T₂'.Reachable z y₁ := fun z hz ↦ by
      rcases hsupp_split ▸ hz with hz2 | hze
      · exact (hP.reach_support z hz2 y₁ hy1_supp2).mono (le_sup_left.trans le_sup_left)
      · exact ((doubleStar_reachable_on_support he_edgeSet hze hy2_supp_e).mono
          (le_sup_right.trans le_sup_left)).trans
          ((le_sup_right : SimpleGraph.edge y₁ y₂ ≤ T₂') hedg12.symm).reachable
    exact fun z₁ hz₁ z₂ hz₂ ↦ (hto_y1 z₁ hz₁).trans (hto_y1 z₂ hz₂).symm
  have h_f0 : f₀ ∈ T₂'.edgeSet := by
    obtain ⟨u, v⟩ := f₀; exact hds_le' s(u, v) (Finset.mem_insert_of_mem hf₀M)
      ⟨hP.subset_edges _ hf₀M, Or.inl (Sym2.mem_mk_left u v)⟩
  have h_e : e ∈ T₂'.edgeSet := by
    obtain ⟨u, v⟩ := e; exact hds_le' s(u, v) (Finset.mem_insert_self _ M)
      ⟨he_edgeSet, Or.inl (Sym2.mem_mk_left u v)⟩
  have hed_f0_e : T₂'.lineGraph.edist ⟨f₀, h_f0⟩ ⟨e, h_e⟩ ≤ 4 := by
    have h1 : s(y, y₁) ∈ T₂'.edgeSet :=
      hds_le' _ (Finset.mem_insert_of_mem hf₀M) ⟨hadj01, Or.inl hyf₀⟩
    have h2 : s(y₁, y₂) ∈ T₂'.edgeSet := (le_sup_right : SimpleGraph.edge y₁ y₂ ≤ T₂') hedg12
    have h3 : s(y₂, x) ∈ T₂'.edgeSet := hds_le' _ (Finset.mem_insert_self e M) ⟨hadj23, Or.inr hx_e⟩
    exact (T₂'.lineGraph.edist_triangle (v := ⟨s(y, y₁), h1⟩)).trans ((add_le_add
      (lineGraph_edist_le_one_of_mem hyf₀ (Sym2.mem_mk_left y y₁))
      ((T₂'.lineGraph.edist_triangle (v := ⟨s(y₁, y₂), h2⟩)).trans (add_le_add
        (lineGraph_edist_le_one_of_mem (Sym2.mem_mk_right y y₁) (Sym2.mem_mk_left y₁ y₂))
        ((T₂'.lineGraph.edist_triangle (v := ⟨s(y₂, x), h3⟩)).trans (add_le_add
          (lineGraph_edist_le_one_of_mem (Sym2.mem_mk_right y₁ y₂) (Sym2.mem_mk_left y₂ x))
          (lineGraph_edist_le_one_of_mem (Sym2.mem_mk_right y₂ x) hx_e)))))).trans (by norm_num))
  let R := fun x y : Sym2 V ↦ x ∈ insert e M ∧ y ∈ insert e M ∧
    ∃ (hx : x ∈ T₂'.edgeSet) (hy : y ∈ T₂'.edgeSet), T₂'.lineGraph.edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ 4
  have hlift : ∀ a ∈ M, ∀ b ∈ M, Relation.ReflTransGen R a b := fun a ha b hb ↦ by
    induction hP.lineConn a ha b hb with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      rcases huv with ⟨huM, hvM, hu2, hv2, hed⟩
      exact (ih huM).tail ⟨Finset.mem_insert_of_mem huM, Finset.mem_insert_of_mem hvM,
        edgeSet_mono (le_sup_left.trans le_sup_left) hu2,
        edgeSet_mono (le_sup_left.trans le_sup_left) hv2,
        (lineGraph_edist_le_of_le (le_sup_left.trans le_sup_left) hu2 hv2).trans hed⟩
  refine ⟨e, he_edgeSet, he_nmem, T₂', Finset.mem_insert_of_mem hP.mem_e₁, fun g hg ↦ ?_,
    fun a ha b hb hab x' hx' y' hy' ↦ ?_, hle_G', hacyc', hds_le', hsupp_eq', hreach',
    fun a ha b hb ↦ ?_⟩
  · rcases Finset.mem_insert.mp hg with rfl | hgM; exacts [he_edgeSet, hP.subset_edges g hgM]
  · rcases Finset.mem_insert.mp ha with rfl | haM <;> rcases Finset.mem_insert.mp hb with rfl | hbM
    exacts [(hab rfl).elim, he_far b hbM x' hx' y' hy',
      by rw [G.dist_comm]; exact he_far a haM y' hy' x' hx',
      hP.pairwise_dist a haM b hbM hab x' hx' y' hy']
  · rcases Finset.mem_insert.mp ha with rfl | haM <;> rcases Finset.mem_insert.mp hb with rfl | hbM
    exacts [.refl, .head ⟨Finset.mem_insert_self _ M, Finset.mem_insert_of_mem hf₀M, h_e, h_f0,
      (T₂'.lineGraph.edist_comm (u := ⟨_, h_e⟩) (v := ⟨f₀, h_f0⟩)).trans_le hed_f0_e⟩
      (hlift f₀ hf₀M b hbM), (hlift a haM f₀ hf₀M).tail ⟨Finset.mem_insert_of_mem hf₀M,
        Finset.mem_insert_self _ M, h_f0, h_e, hed_f0_e⟩, hlift a haM b hbM]

private lemma exists_maximal_partialTree_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htf : G.CliqueFree 3)
    {e₁ : Sym2 V} : ∀ k : ℕ, ∀ (M : Finset (Sym2 V)) (T₂ : SimpleGraph V),
      (G.edgeFinset \ M).card ≤ k → PartialTree G e₁ M T₂ →
      ∃ M' : Finset (Sym2 V), ∃ T₂' : SimpleGraph V, PartialTree G e₁ M' T₂' ∧
        ∀ e ∈ G.edgeFinset, ∃ f ∈ M', ∃ x ∈ e, ∃ y ∈ f, G.dist x y ≤ 2 := by
  intro k; induction k with
  | zero =>
    intro M T₂ hcard hP; refine ⟨M, T₂, hP, fun e he ↦ ?_⟩
    have heM : e ∈ M := by
      by_contra hn; have := Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he, hn⟩⟩; omega
    obtain ⟨x, y⟩ := e
    exact ⟨_, heM, x, Sym2.mem_mk_left x y, x, Sym2.mem_mk_left x y, by simp⟩
  | succ k ih =>
    intro M T₂ hcard hP
    by_cases hex : ∃ e ∈ G.edgeSet, ∀ f ∈ M, ∀ x ∈ e, ∀ y ∈ f, 3 ≤ G.dist x y
    · obtain ⟨e, he_edgeSet, he_nmem, T₂', hP'⟩ := partialTree_step hG htf hP hex
      have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert e M))).mpr
        ⟨e, Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr he_edgeSet, he_nmem⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self e M)⟩)
      exact ih (insert e M) T₂' (by omega) hP'
    · push Not at hex; refine ⟨M, T₂, hP, fun e he ↦ ?_⟩
      obtain ⟨f, hf, x, hx, y, hy, _⟩ := hex e (G.mem_edgeFinset.mp he)
      exact ⟨f, hf, x, hx, y, hy, by omega⟩

private def attachLeaves {V : Type*} (T₀ : SimpleGraph V) (S L : Set V)
    (hdisj : Disjoint L S) (π : (u : V) → u ∈ L → V) (hπ : ∀ u (hu : u ∈ L), π u hu ∈ S) :
    SimpleGraph V where
  Adj a b := T₀.Adj a b ∨ (∃ ha : a ∈ L, b = π a ha) ∨ (∃ hb : b ∈ L, a = π b hb)
  symm := ⟨by
    rintro a b (h | ⟨ha, rfl⟩ | ⟨hb, rfl⟩)
    exacts [Or.inl h.symm, Or.inr (Or.inr ⟨ha, rfl⟩), Or.inr (Or.inl ⟨hb, rfl⟩)]⟩
  loopless := ⟨fun a h ↦ by
    rcases h with h | ⟨ha, h⟩ | ⟨hb, h⟩
    exacts [h.ne rfl, Set.disjoint_left.mp hdisj ha (h ▸ hπ a ha),
      Set.disjoint_left.mp hdisj hb (h.symm ▸ hπ a hb)]⟩

private lemma isAcyclic_attachLeaves {V : Type*} (T₀ : SimpleGraph V) (S L : Set V)
    (hacyc : T₀.IsAcyclic) (hsupp : T₀.support ⊆ S) (hdisj : Disjoint L S)
    (π : (u : V) → u ∈ L → V) (hπ : ∀ u (hu : u ∈ L), π u hu ∈ S) :
    (attachLeaves T₀ S L hdisj π hπ).IsAcyclic := by
  classical
  intro x₀ c hc
  have huniq : ∀ {w : V} (hw : w ∈ L) {y : V}, (attachLeaves T₀ S L hdisj π hπ).Adj w y →
      y = π w hw := by
    rintro w hw y (h0 | ⟨_, rfl⟩ | ⟨hy, rfl⟩)
    exacts [(Set.disjoint_left.mp hdisj hw (hsupp ⟨y, h0⟩)).elim, rfl,
      (Set.disjoint_left.mp hdisj hw (hπ y hy)).elim]
  have hcn : ∀ z ∈ c.support, z ∉ L := fun z hz hLz ↦ by
    have hc' := hc.rotate hz
    exact hc'.snd_ne_penultimate ((huniq hLz ((c.rotate z hz).adj_snd hc'.not_nil)).trans
      (huniq hLz ((c.rotate z hz).adj_penultimate hc'.not_nil).symm).symm)
  have htr : ∀ e ∈ c.edges, e ∈ T₀.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
      rcases (c.edges_subset_edgeSet he : (attachLeaves T₀ S L hdisj π hπ).Adj a b) with
        h0 | ⟨ha, _⟩ | ⟨hb, _⟩
      exacts [h0, (hcn a (c.fst_mem_support_of_mem_edges he) ha).elim,
        (hcn b (c.snd_mem_support_of_mem_edges he) hb).elim]
  exact hacyc (c.transfer T₀ htr) (hc.transfer htr)

private lemma extend_partialTree_to_tree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 1 ≤ G.minDegree)
    {e₁ : Sym2 V} {M : Finset (Sym2 V)} {T₂ : SimpleGraph V} (hP : PartialTree G e₁ M T₂)
    (hmax : ∀ e ∈ G.edgeFinset, ∃ f ∈ M, ∃ x ∈ e, ∃ y ∈ f, G.dist x y ≤ 2) :
    ∃ T : SimpleGraph V, T₂ ≤ T ∧ T ≤ G ∧ T.IsTree ∧ ∀ u : V, ∃ f ∈ M, ∃ y ∈ f, T.dist u y ≤ 3 := by
  classical
  let VM : Set V := { y | ∃ f ∈ M, y ∈ f }; let S₂ : Set V := T₂.support
  have hS₂_iff : ∀ u, u ∈ S₂ ↔ ∃ y ∈ VM, u = y ∨ G.Adj y u := fun u ↦ by
    change u ∈ T₂.support ↔ _; rw [hP.support_eq]
    exact ⟨fun ⟨f, hf, y, hy, h⟩ ↦ ⟨y, ⟨f, hf, hy⟩, h⟩, fun ⟨y, ⟨f, hf, hy⟩, h⟩ ↦ ⟨f, hf, y, hy, h⟩⟩
  have hdist_VM_le3 : ∀ u : V, ∃ y ∈ VM, G.dist u y ≤ 3 := fun u ↦ by
    obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp
      (lt_of_lt_of_le hδ (G.minDegree_le_degree u))
    obtain ⟨f, hfM, x, hx, y, hy, hd⟩ := hmax s(u, v) (G.mem_edgeFinset.mpr huv)
    refine ⟨y, ⟨f, hfM, hy⟩, ?_⟩
    rcases Sym2.mem_iff.mp hx with hxu | hxv
    · have : G.dist u y ≤ 2 := hxu ▸ hd; omega
    · have := hxv ▸ hd; have := hG.dist_triangle (u := u) (v := v) (w := y)
      have : G.dist u v = 1 := dist_eq_one_iff_adj.mpr huv; omega
  let L₂ : Set V := { u | u ∉ S₂ ∧ ∃ y ∈ VM, G.dist u y ≤ 2 }
  let L₃ : Set V := { u | u ∉ S₂ ∧ u ∉ L₂ }
  have hL₂_parent : ∀ u ∈ L₂, ∃ p ∈ S₂, G.Adj u p := fun u ⟨huS, y, hyVM, hdy⟩ ↦ by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist y u; have hdy_ge2 : 2 ≤ G.dist y u := by
      by_contra hlt; push Not at hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : G.dist y u ≤ 1) with h0 | h1
      exacts [huS ((hS₂_iff u).mpr ⟨y, hyVM, Or.inl (hG.dist_eq_zero_iff.mp h0).symm⟩),
        huS ((hS₂_iff u).mpr ⟨y, hyVM, Or.inr (dist_eq_one_iff_adj.mp h1)⟩)]
    obtain ⟨p₁, hadj_yp1, q1, _, hq1⟩ := exists_adj_of_walk_length_ge_one p (by rw [hp]; omega)
    have hq1_le : q1.length ≤ 1 := by rw [hp, G.dist_comm] at hq1; omega
    refine ⟨p₁, (hS₂_iff p₁).mpr ⟨y, hyVM, Or.inr hadj_yp1⟩, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq1_le with h0 | h1
    · have : p₁ = u := by cases q1 with | nil => rfl | cons _ _ => simp at h0
      subst this; exact (huS ((hS₂_iff p₁).mpr ⟨y, hyVM, Or.inr hadj_yp1⟩)).elim
    · obtain ⟨p₂, hadj_p1p2, q2, _, hq2⟩ := exists_adj_of_walk_length_ge_one q1 (by omega)
      cases q2 with | nil => exact hadj_p1p2.symm | cons _ _ => simp at hq2; omega
  have hL₃_parent : ∀ u ∈ L₃, ∃ p ∈ L₂, G.Adj u p := fun u ⟨huS, huL2⟩ ↦ by
    obtain ⟨y, hyVM, hdy⟩ := hdist_VM_le3 u; have hdy_eq3 : G.dist y u = 3 := by
      have : ¬ G.dist u y ≤ 2 := fun h ↦ huL2 ⟨huS, y, hyVM, h⟩; rw [G.dist_comm]; omega
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist y u
    obtain ⟨p₁, h01, q1, _, hq1⟩ := exists_adj_of_walk_length_ge_one p (by rw [hp]; omega)
    obtain ⟨p₂, h12, q2, _, hq2⟩ := exists_adj_of_walk_length_ge_one q1 (by rw [hp] at hq1; omega)
    obtain ⟨p₃, h23, q3, _, hq3⟩ := exists_adj_of_walk_length_ge_one q2 (by rw [hp] at hq1; omega)
    have hp3_eq : p₃ = u := by
      cases q3 with | nil => rfl | cons _ _ => rw [hp] at hq1; simp at hq3; omega
    subst hp3_eq; have hp2_nmem : p₂ ∉ S₂ := fun hp2S ↦ by
      obtain ⟨y', hy'VM, hp2y'⟩ := (hS₂_iff p₂).mp hp2S
      have := hG.dist_triangle (u := p₃) (v := p₂) (w := y')
      have : G.dist p₃ p₂ = 1 := dist_eq_one_iff_adj.mpr h23.symm; have : G.dist p₂ y' ≤ 1 := by
        rcases hp2y' with rfl | hy'p2 <;> [simp; exact (dist_eq_one_iff_adj.mpr hy'p2.symm).le]
      exact huL2 ⟨huS, y', hy'VM, by omega⟩
    have hp2_dist : G.dist p₂ y ≤ 2 := by
      have := hG.dist_triangle (u := p₂) (v := p₁) (w := y)
      have : G.dist p₂ p₁ = 1 := dist_eq_one_iff_adj.mpr h12.symm
      have : G.dist p₁ y = 1 := dist_eq_one_iff_adj.mpr h01.symm; omega
    exact ⟨p₂, ⟨hp2_nmem, y, hyVM, hp2_dist⟩, h23.symm⟩
  choose π₂ hπ₂_mem hπ₂_adj using hL₂_parent; choose π₃ hπ₃_mem hπ₃_adj using hL₃_parent
  have hdisj2 : Disjoint L₂ S₂ := Set.disjoint_left.mpr fun _ h ↦ h.1
  have hdisj3 : Disjoint L₃ (S₂ ∪ L₂) := Set.disjoint_left.mpr fun _ h hSL ↦ by
    rcases hSL with hS | hL; exacts [h.1 hS, h.2 hL]
  let T₁₂ := attachLeaves T₂ S₂ L₂ hdisj2 π₂ hπ₂_mem
  let T := attachLeaves T₁₂ (S₂ ∪ L₂) L₃ hdisj3 π₃ (fun u hu ↦ Or.inr (hπ₃_mem u hu))
  have hT2_T12 : T₂ ≤ T₁₂ := fun _ _ h ↦ Or.inl h; have hT12_T : T₁₂ ≤ T := fun _ _ h ↦ Or.inl h
  have hT_G : T ≤ G := fun a b h ↦ by
    rcases h with (h | ⟨ha, rfl⟩ | ⟨hb, rfl⟩) | ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    exacts [hP.le_G h, hπ₂_adj a ha, (hπ₂_adj b hb).symm, hπ₃_adj a ha, (hπ₃_adj b hb).symm]
  have hT12_supp : T₁₂.support ⊆ S₂ ∪ L₂ := fun a ⟨b, h⟩ ↦ by
    rcases h with h | ⟨h, rfl⟩ | ⟨h, rfl⟩; exacts [Or.inl ⟨b, h⟩, Or.inr h, Or.inl (hπ₂_mem b h)]
  have hT_acyc := isAcyclic_attachLeaves T₁₂ (S₂ ∪ L₂) L₃
    (isAcyclic_attachLeaves T₂ S₂ L₂ hP.acyclic Set.Subset.rfl hdisj2 π₂ hπ₂_mem) hT12_supp hdisj3
    π₃ (fun u hu ↦ Or.inr (hπ₃_mem u hu))
  have hto_S2 : ∀ u : V, ∃ w ∈ S₂, T.Reachable u w ∧ T.dist u w ≤ 2 := fun u ↦ by
    by_cases huS : u ∈ S₂
    · exact ⟨u, huS, Reachable.refl u, by simp⟩
    · by_cases huL2 : ∃ y ∈ VM, G.dist u y ≤ 2
      · have h1 : T.Adj u (π₂ u ⟨huS, huL2⟩) := hT12_T (Or.inr (Or.inl ⟨⟨huS, huL2⟩, rfl⟩))
        exact ⟨_, hπ₂_mem u ⟨huS, huL2⟩, h1.reachable,
          (dist_eq_one_iff_adj.mpr h1).le.trans (by omega)⟩
      · have hL3u : u ∈ L₃ := ⟨huS, fun h ↦ huL2 h.2⟩; have hL2p := hπ₃_mem u hL3u
        have hadj1 : T.Adj u (π₃ u hL3u) := Or.inr (Or.inl ⟨hL3u, rfl⟩)
        have hadj2 : T.Adj (π₃ u hL3u) (π₂ _ hL2p) := hT12_T (Or.inr (Or.inl ⟨hL2p, rfl⟩))
        have := hadj1.reachable.dist_triangle_left (π₂ _ hL2p)
        have : T.dist u (π₃ u hL3u) = 1 := dist_eq_one_iff_adj.mpr hadj1
        have : T.dist (π₃ u hL3u) (π₂ _ hL2p) = 1 := dist_eq_one_iff_adj.mpr hadj2
        exact ⟨_, hπ₂_mem _ hL2p, hadj1.reachable.trans hadj2.reachable, by omega⟩
  obtain ⟨u₀, v₀⟩ := e₁
  have hu₀_S2 : u₀ ∈ S₂ :=
    (hS₂_iff u₀).mpr ⟨u₀, ⟨s(u₀, v₀), hP.mem_e₁, Sym2.mem_mk_left u₀ v₀⟩, Or.inl rfl⟩
  have hT_conn : T.Connected := by
    have : Nonempty V := ⟨u₀⟩; exact ⟨fun u v ↦ by
      have hto : ∀ a : V, T.Reachable a u₀ := fun a ↦ by
        obtain ⟨w, hw, hraw, _⟩ := hto_S2 a
        exact hraw.trans ((hP.reach_support w hw u₀ hu₀_S2).mono (hT2_T12.trans hT12_T))
      exact (hto u).trans (hto v).symm⟩
  have hT_dist : ∀ u : V, ∃ f ∈ M, ∃ y ∈ f, T.dist u y ≤ 3 := fun u ↦ by
    obtain ⟨w, hw, _, _⟩ := hto_S2 u; have hw' : w ∈ T₂.support := hw; rw [hP.support_eq] at hw'
    obtain ⟨f, hfM, y, hyf, rfl | hyw⟩ := hw'
    · exact ⟨f, hfM, w, hyf, by omega⟩
    · have hadj : T.Adj w y := hT12_T (hT2_T12 (hP.doubleStars_le f hfM ⟨hyw, Or.inl hyf⟩).symm)
      have := hT_conn.dist_triangle (u := u) (v := w) (w := y)
      have : T.dist w y = 1 := dist_eq_one_iff_adj.mpr hadj; exact ⟨f, hfM, y, hyf, by omega⟩
  exact ⟨T, hT2_T12.trans hT12_T, hT_G, ⟨hT_conn, hT_acyc⟩, hT_dist⟩

end PackingTree

/-! ### 2. Weight Concentration and Line Graph Transfer -/

section WeightTransfer

private lemma dist_le_lineGraph_dist_add_one {V : Type*} {T : SimpleGraph V}
    {e₁ e₂ : T.edgeSet} (hreach : T.lineGraph.Reachable e₁ e₂) {u v : V}
    (hu : u ∈ e₁.1) (hv : v ∈ e₂.1) : T.dist u v ≤ T.lineGraph.dist e₁ e₂ + 1 := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist; rw [← hp]; clear hp hreach
  have hmem : ∀ {e : T.edgeSet} {a b : V}, a ∈ e.1 → b ∈ e.1 →
      T.dist a b ≤ 1 ∧ T.Reachable a b := fun {e a b} ha hb ↦ by
    by_cases hab : a = b; · subst hab; exact ⟨by simp, Reachable.refl _⟩
    · rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
      exacts [(hab rfl).elim, ⟨(dist_eq_one_iff_adj.mpr he').le, he'.reachable⟩,
        ⟨(dist_eq_one_iff_adj.mpr he'.symm).le, he'.symm.reachable⟩, (hab rfl).elim]
  induction p generalizing u with
  | nil => exact (hmem hu hv).1
  | @cons a b c hab q ih =>
    obtain ⟨z, hza, hzb⟩ := hab.2; obtain ⟨_, hruz⟩ := hmem hu hza
    have := ih hzb hv; have := hruz.dist_triangle_left v; simp only [Walk.length_cons]; omega

private lemma sum_fiberwise_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (g : β → ℝ) :
    ∑ x : α, g (f x) = ∑ b : β, ((Finset.univ.filter fun x : α ↦ f x = b).card : ℝ) * g b := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f) (f := fun x ↦ g (f x))]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_congr rfl fun x hx ↦ by
    rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]

private lemma meanDist_le_weightedMeanDist_add_six {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.Connected) (uM : V → V)
    (hdist : ∀ x : V, T.dist x (uM x) ≤ 3) (hcard : 2 ≤ Fintype.card V) :
    let c : V → ℝ := fun a ↦ ((Finset.univ.filter fun x : V ↦ uM x = a).card : ℝ)
    T.meanDist ≤ T.weightedMeanDist c + 6 := by
  intro c
  have hc_sum : ∑ a : V, c a = (Fintype.card V : ℝ) := by
    simpa using (sum_fiberwise_univ uM (fun _ ↦ (1 : ℝ))).symm
  have hfib : ∑ x : V, ∑ y : V, (T.dist (uM x) (uM y) : ℝ) =
      ∑ a : V, ∑ b : V, c a * c b * (T.dist a b : ℝ) := by
    calc ∑ x : V, ∑ y : V, (T.dist (uM x) (uM y) : ℝ)
        = ∑ x : V, ∑ b : V, c b * (T.dist (uM x) b : ℝ) :=
          Finset.sum_congr rfl fun x _ ↦ sum_fiberwise_univ uM (fun b ↦ (T.dist (uM x) b : ℝ))
      _ = ∑ b : V, ∑ a : V, c a * (c b * (T.dist a b : ℝ)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦
            sum_fiberwise_univ uM (fun a ↦ c b * (T.dist a b : ℝ))
      _ = ∑ a : V, ∑ b : V, c a * c b * (T.dist a b : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow : ∀ x : V, ∑ y : V, (T.dist x y : ℝ) ≤
      (∑ y : V, (T.dist (uM x) (uM y) : ℝ)) + 6 * ((Fintype.card V : ℝ) - 1) := fun x ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), T.dist_self, Nat.cast_zero,
      zero_add]
    refine (Finset.sum_le_sum fun y _ ↦ show (T.dist x y : ℝ) ≤
        (T.dist (uM x) (uM y) : ℝ) + 6 by
      have := hT.dist_triangle (u := x) (v := uM x) (w := y)
      have := hT.dist_triangle (u := uM x) (v := uM y) (w := y)
      have : T.dist (uM y) y = T.dist y (uM y) := T.dist_comm
      exact_mod_cast (by have := hdist x; have := hdist y; omega :
        T.dist x y ≤ T.dist (uM x) (uM y) + 6)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
    push_cast; exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x _)
      fun _ _ _ ↦ Nat.cast_nonneg _) (le_of_eq (by ring))
  have hn_r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := (by exact_mod_cast hcard)
  have hden_pos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := (by nlinarith)
  rw [meanDist_eq_sum_univ_div, weightedMeanDist_eq_sum_univ_div, hc_sum, ← hfib,
    div_le_iff₀ hden_pos, add_mul, div_mul_cancel₀ _ hden_pos.ne']
  exact (Finset.sum_le_sum fun x _ ↦ hrow x).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)

private lemma sum_edgeSet_eq_sum_M_sub {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (M : Finset (Sym2 V)) (g : T.edgeSet → ℝ)
    (hg0 : ∀ e : T.edgeSet, e.1 ∉ M → g e = 0) :
    ∑ e : T.edgeSet, g e = ∑ e : { e : T.edgeSet // e.1 ∈ M }, g e.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : T.edgeSet ↦ e.1 ∈ M),
    Finset.sum_eq_zero fun e he ↦ hg0 e (Finset.mem_filter.mp he).2, add_zero]
  exact (Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

private lemma sum_cBar_eq {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (M : Finset (Sym2 V)) (VM_fin : Finset V)
    (hVM_mem : ∀ y, y ∈ VM_fin ↔ ∃ f ∈ M, y ∈ f) (hM_sub_T : ∀ e ∈ M, e ∈ T.edgeSet)
    (hdisj_M : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e.toFinset f.toFinset)
    (c : V → ℝ) (hc_zero : ∀ w, w ∉ VM_fin → c w = 0)
    (hc_sum : ∑ w : V, c w = (Fintype.card V : ℝ)) :
    let cBar : T.edgeSet → ℝ := fun e ↦ if e.1 ∈ M then ∑ x ∈ e.1.toFinset, c x else 0
    ∑ e : T.edgeSet, cBar e = (Fintype.card V : ℝ) := by
  intro cBar; rw [sum_edgeSet_eq_sum_M_sub M cBar (fun e he ↦ by simp [cBar, he])]
  have h1 : ∑ e : { e : T.edgeSet // e.1 ∈ M }, cBar e.1 =
      ∑ e : { e : T.edgeSet // e.1 ∈ M }, ∑ x ∈ e.1.1.toFinset, c x :=
    Finset.sum_congr rfl fun e _ ↦ by simp [cBar, e.2]
  have hbij : ∑ e : { e : T.edgeSet // e.1 ∈ M }, ∑ x ∈ e.1.1.toFinset, c x =
      ∑ e ∈ M, ∑ x ∈ e.toFinset, c x := Finset.sum_bij (fun e _ ↦ e.1.1) (fun e _ ↦ e.2)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
    (fun e he ↦ ⟨⟨⟨e, hM_sub_T e he⟩, he⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [h1, hbij, ← Finset.sum_biUnion hdisj_M,
    show M.biUnion Sym2.toFinset = VM_fin by ext y; simp [hVM_mem], ← hc_sum,
    Finset.sum_subset (Finset.subset_univ VM_fin) (fun w _ hw ↦ hc_zero w hw)]

private lemma weightedMeanDist_le_lineGraph_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (M : Finset (Sym2 V)) (VM_fin : Finset V) (e₁ : Sym2 V)
    (he₁M : e₁ ∈ M) (hVM_mem : ∀ y, y ∈ VM_fin ↔ ∃ f ∈ M, y ∈ f)
    (hM_sub_T : ∀ e ∈ M, e ∈ T.edgeSet)
    (hdisj_M : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e.toFinset f.toFinset)
    (hL_reach : ∀ a b : T.edgeSet, a.1 ∈ M → b.1 ∈ M → T.lineGraph.Reachable a b)
    (c : V → ℝ) (hc_nn : ∀ w, 0 ≤ c w) (hc_zero : ∀ w, w ∉ VM_fin → c w = 0)
    (hc_sq : ∀ w, c w ≤ c w * c w) (hc_sum : ∑ w : V, c w = (Fintype.card V : ℝ))
    (hn_ge4 : 4 ≤ Fintype.card V) :
    let cBar : T.edgeSet → ℝ := fun e ↦ if e.1 ∈ M then ∑ x ∈ e.1.toFinset, c x else 0
    T.weightedMeanDist c ≤ T.lineGraph.weightedMeanDist cBar + 1 := by
  intro cBar; let L := T.lineGraph
  have hcBar_sum := sum_cBar_eq M VM_fin hVM_mem hM_sub_T hdisj_M c hc_zero hc_sum
  let e_of : V → T.edgeSet := fun w ↦
    if hw : ∃ f ∈ M, w ∈ f then ⟨hw.choose, hM_sub_T _ hw.choose_spec.1⟩ else ⟨e₁, hM_sub_T e₁ he₁M⟩
  have he_of_mem : ∀ w ∈ VM_fin, w ∈ (e_of w).1 ∧ (e_of w).1 ∈ M := fun w hw ↦ by
    have hex' : ∃ f ∈ M, w ∈ f := (hVM_mem w).mp hw
    simp only [e_of, hex', ↓reduceDIte]; exact ⟨hex'.choose_spec.2, hex'.choose_spec.1⟩
  have he_of_uniq : ∀ {w : V} {e : T.edgeSet}, e.1 ∈ M → w ∈ e.1 → e = e_of w := fun heM hwe ↦ by
    obtain ⟨hwe', he'M⟩ := he_of_mem _ ((hVM_mem _).mpr ⟨_, heM, hwe⟩)
    apply Subtype.ext; by_contra hne; exact Finset.disjoint_left.mp (hdisj_M _ heM _ he'M hne)
      (Sym2.mem_toFinset.mpr hwe) (Sym2.mem_toFinset.mpr hwe')
  have hpart : ∀ F : T.edgeSet → ℝ,
      ∑ u : V, c u * F (e_of u) = ∑ e : T.edgeSet, cBar e * F e := fun F ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ VM_fin) (fun w _ hw ↦ by simp [hc_zero w hw]),
      ← show M.biUnion Sym2.toFinset = VM_fin by ext y; simp [hVM_mem], Finset.sum_biUnion hdisj_M]
    have hbij : ∑ e ∈ M, ∑ u ∈ e.toFinset, c u * F (e_of u) =
        ∑ e : { e : T.edgeSet // e.1 ∈ M }, ∑ u ∈ e.1.1.toFinset, c u * F (e_of u) :=
      (Finset.sum_bij (fun e _ ↦ e.1.1) (fun e _ ↦ e.2)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        (fun e he ↦ ⟨⟨⟨e, hM_sub_T e he⟩, he⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm
    have h23 : ∑ e : { e : T.edgeSet // e.1 ∈ M }, ∑ u ∈ e.1.1.toFinset, c u * F (e_of u) =
        ∑ e : { e : T.edgeSet // e.1 ∈ M }, cBar e.1 * F e.1 := Finset.sum_congr rfl fun e _ ↦ by
      rw [Finset.sum_congr rfl fun u hu' ↦ by rw [← he_of_uniq e.2 (Sym2.mem_toFinset.mp hu')],
        ← Finset.sum_mul]; simp [e.2, cBar]
    rw [hbij, h23, ← sum_edgeSet_eq_sum_M_sub M (fun e ↦ cBar e * F e)
      (fun e he ↦ by simp [cBar, he])]
  have hL_sum_eq : ∑ u : V, ∑ v : V, c u * c v * (L.dist (e_of u) (e_of v) : ℝ) =
      ∑ a : T.edgeSet, ∑ b : T.edgeSet, cBar a * cBar b * (L.dist a b : ℝ) := by
    calc ∑ u : V, ∑ v : V, c u * c v * (L.dist (e_of u) (e_of v) : ℝ)
        = ∑ u : V, c u * ∑ v : V, c v * (L.dist (e_of u) (e_of v) : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; congr 1; ext; ring
      _ = ∑ b : T.edgeSet, cBar b * ∑ u : V, c u * (L.dist (e_of u) b : ℝ) := by
          rw [Finset.sum_congr rfl fun u _ ↦ by rw [hpart (fun b ↦ (L.dist (e_of u) b : ℝ))]]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ a : T.edgeSet, ∑ b : T.edgeSet, cBar a * cBar b * (L.dist a b : ℝ) := by
          rw [Finset.sum_congr rfl fun b _ ↦ by rw [hpart (fun a ↦ (L.dist a b : ℝ))]]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow : ∀ u : V, ∑ v : V, c u * c v * (T.dist u v : ℝ) ≤
      (∑ v : V, c u * c v * (L.dist (e_of u) (e_of v) : ℝ)) + ((∑ v : V, c u * c v) - c u * c u) :=
    fun u ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun v ↦ c u * c v * (T.dist u v : ℝ))
        (Finset.mem_univ u), T.dist_self, Nat.cast_zero, mul_zero, zero_add,
      show (∑ v : V, c u * c v) - c u * c u = ∑ v ∈ Finset.univ.erase u, c u * c v by
        linarith [Finset.add_sum_erase Finset.univ (fun v ↦ c u * c v) (Finset.mem_univ u)]]
    refine (Finset.sum_le_sum fun v _ ↦ show c u * c v * (T.dist u v : ℝ) ≤
        c u * c v * (L.dist (e_of u) (e_of v) : ℝ) + c u * c v by
      by_cases huVM : u ∈ VM_fin <;> by_cases hvVM : v ∈ VM_fin
      · obtain ⟨hu_e, huM⟩ := he_of_mem u huVM; obtain ⟨hv_e, hvM⟩ := he_of_mem v hvVM
        have : (T.dist u v : ℝ) ≤ (L.dist (e_of u) (e_of v) : ℝ) + 1 := by
          exact_mod_cast dist_le_lineGraph_dist_add_one (hL_reach _ _ huM hvM) hu_e hv_e
        nlinarith [mul_nonneg (hc_nn u) (hc_nn v)]
      · rw [hc_zero v hvVM]; simp only [mul_zero, zero_mul, add_zero]; exact le_rfl
      · rw [hc_zero u huVM]; simp only [zero_mul, add_zero]; exact le_rfl
      · rw [hc_zero u huVM]; simp only [zero_mul, add_zero]; exact le_rfl).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u _)
      fun _ _ _ ↦ mul_nonneg (mul_nonneg (hc_nn _) (hc_nn _)) (Nat.cast_nonneg _)) le_rfl
  have hn_r : (4 : ℝ) ≤ (Fintype.card V : ℝ) := (by exact_mod_cast hn_ge4)
  have hden_pos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := (by nlinarith)
  rw [weightedMeanDist_eq_sum_univ_div, weightedMeanDist_eq_sum_univ_div, hc_sum, hcBar_sum,
    div_le_iff₀ hden_pos, add_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne', ← hL_sum_eq]
  refine (Finset.sum_le_sum fun u _ ↦ hrow u).trans ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hc_sum]; linarith [hc_sum ▸ Finset.sum_le_sum fun u _ ↦ hc_sq u]

private lemma lineGraph_weightedMeanDist_le_four_mul {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (M : Finset (Sym2 V))
    (H : SimpleGraph { e : T.edgeSet // e.1 ∈ M }) (hH_conn : H.Connected)
    (hH_adj : ∀ a b, H.Adj a b → T.lineGraph.edist a.1 b.1 ≤ 4)
    (cBar : T.edgeSet → ℝ) (hcBar_nn : ∀ e, 0 ≤ cBar e)
    (hcBar_zero : ∀ e : T.edgeSet, e.1 ∉ M → cBar e = 0)
    (hcBar_sum : ∑ e : T.edgeSet, cBar e = (Fintype.card V : ℝ)) (hn_ge4 : 4 ≤ Fintype.card V) :
    let M_V := { e : T.edgeSet // e.1 ∈ M }; let cBarM : M_V → ℝ := fun e ↦ cBar e.1
    T.lineGraph.weightedMeanDist cBar ≤ 4 * H.weightedMeanDist cBarM := by
  intro M_V cBarM; let L := T.lineGraph
  have hcBarM_sum : ∑ e : M_V, cBarM e = (Fintype.card V : ℝ) :=
    hcBar_sum ▸ (sum_edgeSet_eq_sum_M_sub M cBar hcBar_zero).symm
  have hdist_4 : ∀ a b : M_V, L.dist a.1 b.1 ≤ 4 * H.dist a b := fun a b ↦ by
    obtain ⟨p, hp⟩ := hH_conn.exists_walk_length_eq_dist a b
    have hed : L.edist a.1 b.1 ≤ (4 * p.length : ℕ) := by
      clear hp; induction p with
      | nil => simp
      | @cons x y z hxy q ih =>
        exact (L.edist_triangle (u := x.1) (v := y.1) (w := z.1)).trans ((add_le_add
          (hH_adj x y hxy) ih).trans_eq
          (by push_cast; ring : (4 : ℕ∞) + (4 * q.length : ℕ) = (4 * (q.length + 1) : ℕ)))
    rw [hp] at hed; have hne_top : L.edist a.1 b.1 ≠ ⊤ := fun htop ↦ by
      rw [htop, top_le_iff] at hed; exact ENat.natCast_ne_top _ hed
    exact_mod_cast (ENat.natCast_toNat hne_top).symm ▸ hed
  have hsum_le : ∑ a : T.edgeSet, ∑ b : T.edgeSet, cBar a * cBar b * (L.dist a b : ℝ) ≤
      4 * ∑ a : M_V, ∑ b : M_V, cBarM a * cBarM b * (H.dist a b : ℝ) := by
    rw [show ∑ a : T.edgeSet, ∑ b : T.edgeSet, cBar a * cBar b * (L.dist a b : ℝ) =
        ∑ a : M_V, ∑ b : M_V, cBarM a * cBarM b * (L.dist a.1 b.1 : ℝ) by
      simp_rw [fun a ↦ sum_edgeSet_eq_sum_M_sub M (fun b ↦ cBar a * cBar b * (L.dist a b : ℝ))
        fun b hb ↦ by simp [hcBar_zero b hb]]
      exact sum_edgeSet_eq_sum_M_sub M (fun a ↦ ∑ b : M_V, cBar a * cBarM b * (L.dist a b.1 : ℝ))
        fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hcBar_zero a ha], Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have : (L.dist a.1 b.1 : ℝ) ≤ 4 * (H.dist a b : ℝ) := (by exact_mod_cast hdist_4 a b)
    nlinarith [mul_nonneg (hcBar_nn a.1) (hcBar_nn b.1)]
  have hn_r : (4 : ℝ) ≤ (Fintype.card V : ℝ) := (by exact_mod_cast hn_ge4)
  rw [weightedMeanDist_eq_sum_univ_div, weightedMeanDist_eq_sum_univ_div, hcBar_sum, hcBarM_sum,
    mul_div_assoc']; exact div_le_div_of_nonneg_right hsum_le (by nlinarith)

end WeightTransfer

/-! ### 3. Upper Bound on Mean Distance and Wiener Index -/

section UpperBound

private lemma distPow_weightedMeanDist_split {M_V : Type*} [Fintype M_V] [DecidableEq M_V]
    (H : SimpleGraph M_V) (e₁_H : M_V) (n_r N_r D : ℝ) (hn4 : 4 ≤ n_r) (hN6 : 6 ≤ N_r)
    (cBarM : M_V → ℝ) (hcBarM_sum : ∑ e : M_V, cBarM e = n_r) :
    let c' : M_V → ℝ := fun e ↦ if e = e₁_H then cBarM e - D else cBarM e
    ∑ e : M_V, c' e = N_r → H.weightedMeanDist cBarM =
      (N_r * (N_r - 1) / (n_r * (n_r - 1))) * H.weightedMeanDist c' +
        (2 * D / (n_r * (n_r - 1))) *
          ∑ e ∈ Finset.univ.erase e₁_H, cBarM e * (H.dist e₁_H e : ℝ) := by
  intro c' hc'_sum; let S := Finset.univ.erase e₁_H
  have hdec : ∀ w : M_V → ℝ, ∑ a : M_V, ∑ b : M_V, w a * w b * (H.dist a b : ℝ) =
      (∑ b ∈ S, w e₁_H * w b * (H.dist e₁_H b : ℝ)) +
        (∑ a ∈ S, w a * w e₁_H * (H.dist a e₁_H : ℝ)) +
        ∑ a ∈ S, ∑ b ∈ S, w a * w b * (H.dist a b : ℝ) := fun w ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun a ↦ ∑ b : M_V, w a * w b * (H.dist a b : ℝ))
      (Finset.mem_univ e₁_H), ← Finset.add_sum_erase Finset.univ (fun b ↦ w e₁_H * w b *
      (H.dist e₁_H b : ℝ)) (Finset.mem_univ e₁_H), H.dist_self, Nat.cast_zero, mul_zero, zero_add,
      Finset.sum_congr rfl fun a _ ↦ (Finset.add_sum_erase Finset.univ (fun b ↦ w a * w b *
        (H.dist a b : ℝ)) (Finset.mem_univ e₁_H)).symm, Finset.sum_add_distrib]; ring
  have hW_eq : ∑ a : M_V, ∑ b : M_V, cBarM a * cBarM b * (H.dist a b : ℝ) =
      (∑ a : M_V, ∑ b : M_V, c' a * c' b * (H.dist a b : ℝ)) +
        2 * D * ∑ e ∈ S, cBarM e * (H.dist e₁_H e : ℝ) := by
    rw [hdec cBarM, hdec c',
      show ∑ b ∈ S, cBarM e₁_H * cBarM b * (H.dist e₁_H b : ℝ) =
        (∑ b ∈ S, c' e₁_H * c' b * (H.dist e₁_H b : ℝ)) + D * ∑ b ∈ S, cBarM b * (H.dist e₁_H b : ℝ)
        by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun b hb ↦ by simp [c', (Finset.mem_erase.mp hb).1]; ring,
      show ∑ a ∈ S, cBarM a * cBarM e₁_H * (H.dist a e₁_H : ℝ) =
        (∑ a ∈ S, c' a * c' e₁_H * (H.dist a e₁_H : ℝ)) + D * ∑ a ∈ S, cBarM a * (H.dist e₁_H a : ℝ)
        by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun a ha ↦ by
             simp [c', (Finset.mem_erase.mp ha).1, H.dist_comm]; ring,
      show ∑ a ∈ S, ∑ b ∈ S, cBarM a * cBarM b * (H.dist a b : ℝ) = ∑ a ∈ S, ∑ b ∈ S,
        c' a * c' b * (H.dist a b : ℝ) from Finset.sum_congr rfl fun a ha ↦
        Finset.sum_congr rfl fun b hb ↦ by
          simp [c', (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1]]; ring
  have hn0 : n_r ≠ 0 := (by linarith); have hn1 : n_r - 1 ≠ 0 := (by linarith)
  have hN0 : N_r ≠ 0 := (by linarith); have hN1 : N_r - 1 ≠ 0 := (by linarith)
  rw [weightedMeanDist_eq_sum_univ_div, weightedMeanDist_eq_sum_univ_div, hcBarM_sum, hc'_sum,
    hW_eq, add_div]; field_simp; ring

private lemma distPow_modified_weightedMeanDist_le {M_V : Type*} [Fintype M_V]
    {H : SimpleGraph M_V} (hH : H.Connected) (δ N_nat : ℕ) (hδ : 3 ≤ δ)
    (hN_ge : 2 * δ ≤ N_nat) {c' : M_V → ℝ}
    (hc'_ge : ∀ e : M_V, ((2 * δ : ℕ) : ℝ) ≤ c' e) (hc'_sum : ∑ e : M_V, c' e = (N_nat : ℝ)) :
    H.weightedMeanDist c' ≤ ((N_nat : ℝ) + 2 * (δ : ℝ)) / (6 * (δ : ℝ)) := by
  let k_nat : ℕ := 2 * δ; let q := (N_nat + k_nat - 1) / k_nat; let C_nat : ℕ := q * k_nat
  have hk_pos : 0 < k_nat := (by omega)
  have hC_ge_N : N_nat ≤ C_nat := by
    have := Nat.div_add_mod (N_nat + k_nat - 1) k_nat; have := Nat.mod_lt (N_nat + k_nat - 1) hk_pos
    have : q * k_nat = k_nat * ((N_nat + k_nat - 1) / k_nat) := Nat.mul_comm _ _; omega
  have hC_le : C_nat ≤ N_nat + k_nat - 1 := Nat.div_mul_le_self (N_nat + k_nat - 1) k_nat
  have hW_C := hH.weightedMeanDist_le hk_pos (by omega) (dvd_mul_left k_nat q) hc'_ge
    (by rw [hc'_sum]; exact_mod_cast hC_ge_N)
  have hC_ge6 : (6 : ℝ) ≤ (C_nat : ℝ) := (by exact_mod_cast (by omega : 6 ≤ C_nat))
  have hk_ge6 : (6 : ℝ) ≤ (k_nat : ℝ) := (by exact_mod_cast (by omega : 6 ≤ k_nat))
  have halg : ((C_nat : ℝ) - (k_nat : ℝ)) / ((C_nat : ℝ) - 1) *
      (((C_nat : ℝ) + (k_nat : ℝ)) / (3 * (k_nat : ℝ))) ≤
      ((C_nat : ℝ) + 1) / (3 * (k_nat : ℝ)) := by
    have h1 : (C_nat : ℝ) - 1 ≠ 0 := (by linarith); have h2 : (k_nat : ℝ) ≠ 0 := (by linarith)
    have hnn : 0 ≤ ((k_nat : ℝ) ^ 2 - 1) / (3 * (k_nat : ℝ) * ((C_nat : ℝ) - 1)) := by
      have : 0 ≤ (k_nat : ℝ) ^ 2 - 1 := (by nlinarith); have : 0 < (C_nat : ℝ) - 1 := (by linarith)
      positivity
    rw [← show ((C_nat : ℝ) + 1) / (3 * (k_nat : ℝ)) - ((C_nat : ℝ) - (k_nat : ℝ)) /
        ((C_nat : ℝ) - 1) * (((C_nat : ℝ) + (k_nat : ℝ)) / (3 * (k_nat : ℝ))) =
        ((k_nat : ℝ) ^ 2 - 1) / (3 * (k_nat : ℝ) * ((C_nat : ℝ) - 1)) by field_simp; ring] at hnn
    linarith
  have hC1_le : (C_nat : ℝ) + 1 ≤ (N_nat : ℝ) + 2 * (δ : ℝ) := by
    rw [show (2 * (δ : ℝ)) = (k_nat : ℝ) by push_cast [k_nat]; rfl]
    exact_mod_cast (by omega : C_nat + 1 ≤ N_nat + k_nat)
  have hδ0 : (0 : ℝ) < (δ : ℝ) := (by exact_mod_cast (by omega : 0 < δ))
  exact hW_C.trans (halg.trans (by
    rw [show 3 * (k_nat : ℝ) = 6 * (δ : ℝ) by push_cast [k_nat]; ring]
    exact div_le_div_of_nonneg_right hC1_le (by positivity)))

/-- **Upper bound on average distance of triangle-free graphs**: for any finite connected
triangle-free graph `G` of order `n`, minimum degree `δ ≥ 3`, and maximum degree `Δ`, setting
`N = n - Δ + δ`, we have
`G.meanDist ≤ (2 / 3) * (N * (N - 1) / (n * (n - 1))) * ((n + 2 * Δ) / δ) + 7`. -/
theorem theo2_triangleFree_meanDist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (htf : G.CliqueFree 3) (hδ : 3 ≤ G.minDegree) :
    let n : ℝ := Fintype.card V; let δ : ℝ := G.minDegree; let Δ : ℝ := G.maxDegree
    let N : ℝ := n - Δ + δ
    G.meanDist ≤ (2 / 3) * (N * (N - 1) / (n * (n - 1))) * ((n + 2 * Δ) / δ) + 7 := by
  classical
  have : Nonempty V := hG.nonempty; obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
  have hδ_le_Δ : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  obtain ⟨w₁, hw₁⟩ := (G.degree_pos_iff_exists_adj v₁).mp (by omega : 0 < G.degree v₁)
  let e₁ : Sym2 V := s(v₁, w₁); have hΔ_δ_le_n : G.maxDegree + G.minDegree ≤ Fintype.card V := by
    have := card_add_card_le_of_triangleFree htf hw₁; have := G.minDegree_le_degree w₁; omega
  have hn_ge4 : 4 ≤ Fintype.card V := by have := G.minDegree_lt_card; omega
  obtain ⟨M, T₂, hP, hmax⟩ := exists_maximal_partialTree_aux hG htf
    (G.edgeFinset \ {e₁}).card {e₁} (doubleStar G e₁) le_rfl (partialTree_singleton htf hw₁)
  obtain ⟨T, hT2_T, hT_G, hT_tree, hT_dist⟩ := extend_partialTree_to_tree hG (by omega) hP hmax
  have hG_le_T : G.meanDist ≤ T.meanDist := by
    rw [← weightedMeanDist_const_one, ← weightedMeanDist_const_one]
    exact weightedMeanDist_le_of_le hT_G hT_tree.connected (fun _ ↦ by norm_num)
      (Or.inr (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.one_le_cast]; omega))
  let VM_fin : Finset V := M.biUnion Sym2.toFinset
  have hVM_mem : ∀ y, y ∈ VM_fin ↔ ∃ f ∈ M, y ∈ f := fun y ↦ by simp [VM_fin]
  have hVM_ne : VM_fin.Nonempty := ⟨v₁, (hVM_mem v₁).mpr ⟨e₁, hP.mem_e₁, Sym2.mem_mk_left v₁ w₁⟩⟩
  let uM : V → V := fun x ↦ (Finset.exists_min_image VM_fin (T.dist x) hVM_ne).choose
  have huM_spec : ∀ x, uM x ∈ VM_fin ∧ ∀ y ∈ VM_fin, T.dist x (uM x) ≤ T.dist x y := fun x ↦
    (Finset.exists_min_image VM_fin (T.dist x) hVM_ne).choose_spec
  let c : V → ℝ := fun a ↦ ((Finset.univ.filter fun x : V ↦ uM x = a).card : ℝ)
  have hT_mu_c := meanDist_le_weightedMeanDist_add_six T hT_tree.connected uM (fun x ↦ by
    obtain ⟨f, hfM, y, hyf, hdy⟩ := hT_dist x
    exact ((huM_spec x).2 y ((hVM_mem y).mpr ⟨f, hfM, hyf⟩)).trans hdy) (by omega)
  have huM_eq_of_nbr : ∀ {e : Sym2 V} (heM : e ∈ M) {u v x : V},
      e = s(u, v) → x ∈ insert u (G.neighborFinset u) \ {v} → uM x = u := by
    intro e heM u v x he_eq hx
    rw [Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset, Finset.mem_singleton] at hx
    rcases hx with ⟨hx_eq | hux, hxv⟩
    · rw [hx_eq]; have hd0 : T.dist u (uM u) ≤ 0 := by
        simpa [T.dist_self] using
          (huM_spec u).2 u ((hVM_mem u).mpr ⟨e, heM, he_eq ▸ Sym2.mem_mk_left u v⟩)
      exact (hT_tree.connected.dist_eq_zero_iff.mp (by omega)).symm
    · have hu_e : u ∈ e := he_eq ▸ Sym2.mem_mk_left u v
      have huv_G : G.Adj u v := by
        change s(u, v) ∈ G.edgeSet; rw [← he_eq]; exact hP.subset_edges e heM
      have hdx : T.dist x (uM x) ≤ 1 := ((huM_spec x).2 u ((hVM_mem u).mpr ⟨e, heM, hu_e⟩)).trans
        (dist_eq_one_iff_adj.mpr (hT2_T (hP.doubleStars_le e heM ⟨hux, Or.inl hu_e⟩)).symm).le
      by_contra hne; obtain ⟨f, hfM, hyf⟩ := (hVM_mem (uM x)).mp (huM_spec x).1
      by_cases hfe : f = e
      · rcases (Sym2.mem_iff.mp (he_eq ▸ (hfe ▸ hyf : uM x ∈ e))) with heq | hxv'
        · exact hne heq
        · have := hT_tree.connected.one_lt_dist_of_ne_of_not_adj hxv fun hTxv ↦
            not_adj_of_triangleFree htf hux huv_G (hT_G hTxv)
          rw [hxv'] at hdx; omega
      · have := hP.pairwise_dist e heM f hfM (Ne.symm hfe) u hu_e (uM x) hyf
        have := hG.dist_triangle (u := u) (v := x) (w := uM x)
        have : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hux
        have := (hT_tree.connected x (uM x)).dist_anti hT_G; omega
  have hc_ge_deg : ∀ {e : Sym2 V} (heM : e ∈ M) {u v : V},
      e = s(u, v) → (G.degree u : ℝ) ≤ c u := fun {e} heM {u v} he_eq ↦ by
    have huv_G : G.Adj u v := by
      change s(u, v) ∈ G.edgeSet; rw [← he_eq]; exact hP.subset_edges e heM
    have hcard_sdiff : (insert u (G.neighborFinset u) \ {v}).card = G.degree u := by
      rw [← Finset.erase_eq, Finset.card_erase_of_mem (Finset.mem_insert_of_mem
        ((mem_neighborFinset G u v).mpr huv_G)), Finset.card_insert_of_notMem
        (G.notMem_neighborFinset_self u), card_neighborFinset_eq_degree]; omega
    dsimp only [c]; exact_mod_cast (hcard_sdiff ▸ Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, huM_eq_of_nbr heM he_eq hx⟩)
  have hc_zero : ∀ w, w ∉ VM_fin → c w = 0 := fun w hw ↦ by
    dsimp [c]; norm_cast; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ hxw ↦ hw (hxw ▸ (huM_spec x).1)
  have hc_sum : ∑ w : V, c w = (Fintype.card V : ℝ) := by
    simpa using (sum_fiberwise_univ uM (fun _ ↦ (1 : ℝ))).symm
  have hc_sq : ∀ w : V, c w ≤ c w * c w := fun w ↦ by dsimp [c]; exact_mod_cast Nat.le_mul_self _
  have hM_sub_T : ∀ e ∈ M, e ∈ T.edgeSet := fun e heM ↦ by
    obtain ⟨u, v⟩ := e; exact hT2_T
      (hP.doubleStars_le _ heM ⟨hP.subset_edges _ heM, Or.inl (Sym2.mem_mk_left u v)⟩)
  have hdisj_M : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e.toFinset f.toFinset := fun e he f hf hne ↦
    Finset.disjoint_left.mpr fun x hxe hxf ↦ by
      simpa using hP.pairwise_dist e he f hf hne x (Sym2.mem_toFinset.mp hxe) x
        (Sym2.mem_toFinset.mp hxf)
  have hL_reach : ∀ a b : T.edgeSet, a.1 ∈ M → b.1 ∈ M → T.lineGraph.Reachable a b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ haM hbM; induction hP.lineConn a haM b hbM with
    | refl => exact Reachable.refl _
    | @tail c d _ hcd ih =>
      rcases hcd with ⟨hcM, _, hc2, hd2, hed2⟩
      have hedT := (lineGraph_edist_le_of_le hT2_T hc2 hd2).trans hed2
      exact (ih (hM_sub_T c hcM) hcM).trans (reachable_of_edist_ne_top fun htop ↦ by
        rw [htop] at hedT; simp at hedT)
  let L := T.lineGraph
  let cBar : T.edgeSet → ℝ := fun e ↦ if e.1 ∈ M then ∑ x ∈ e.1.toFinset, c x else 0
  have hT_c_le_L := weightedMeanDist_le_lineGraph_add_one M VM_fin e₁ hP.mem_e₁ hVM_mem hM_sub_T
    hdisj_M hL_reach c (fun _ ↦ Nat.cast_nonneg _) hc_zero hc_sq hc_sum hn_ge4
  have hcBar_sum := sum_cBar_eq M VM_fin hVM_mem hM_sub_T hdisj_M c hc_zero hc_sum
  let M_V := { e : T.edgeSet // e.1 ∈ M }; let H : SimpleGraph M_V :=
    { Adj := fun a b ↦ a ≠ b ∧ L.edist a.1 b.1 ≤ 4
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (L.edist_comm).symm ▸ h.2⟩⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hH_conn : H.Connected := by
    have : Nonempty M_V := ⟨⟨⟨e₁, hM_sub_T e₁ hP.mem_e₁⟩, hP.mem_e₁⟩⟩
    refine ⟨fun ⟨⟨a, ha⟩, haM⟩ ⟨⟨b, hb⟩, hbM⟩ ↦ ?_⟩; induction hP.lineConn a haM b hbM with
    | refl => exact Reachable.refl _
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨hxM, _, hx2, hy2, hed2⟩
      by_cases hxy' : x = y; · subst hxy'; exact ih (hM_sub_T x hxM) hxM
      · exact (ih (hM_sub_T x hxM) hxM).trans (Adj.reachable ⟨fun h ↦ hxy'
          (congrArg (fun z : M_V ↦ z.1.1) h), (lineGraph_edist_le_of_le hT2_T hx2 hy2).trans hed2⟩)
  have hL_le_4H := lineGraph_weightedMeanDist_le_four_mul M H hH_conn (fun _ _ h ↦ h.2) cBar
    (fun e ↦ by dsimp only [cBar]; split_ifs <;>
      [exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _; exact le_rfl])
    (fun e he ↦ by simp [cBar, he]) hcBar_sum hn_ge4
  let cBarM := fun e : M_V ↦ cBar e.1; let e₁_H : M_V := ⟨⟨e₁, hM_sub_T e₁ hP.mem_e₁⟩, hP.mem_e₁⟩
  have hcBarM_sum : ∑ e : M_V, cBarM e = (Fintype.card V : ℝ) :=
    hcBar_sum ▸ (sum_edgeSet_eq_sum_M_sub M cBar fun e he ↦ by simp [cBar, he]).symm
  have hcBarM_ge : ∀ e : M_V, ((2 * G.minDegree : ℕ) : ℝ) ≤ cBarM e := fun ⟨⟨e', he'⟩, heM⟩ ↦ by
    have heG := hP.subset_edges e' heM; induction e' using Sym2.ind with | _ u v =>
      have := (Nat.cast_le.mpr (G.minDegree_le_degree u)).trans (hc_ge_deg heM rfl)
      have := (Nat.cast_le.mpr (G.minDegree_le_degree v)).trans
        (hc_ge_deg heM (u := v) Sym2.eq_swap)
      rw [show cBarM ⟨⟨s(u, v), he'⟩, heM⟩ = c u + c v by
        simp [cBarM, cBar, heM, show s(u, v).toFinset = {u, v} by ext z; simp [Sym2.mem_iff],
          Finset.sum_pair (heG : G.Adj u v).ne]]; push_cast; linarith
  have hcBarM_e1 : (G.maxDegree : ℝ) + (G.minDegree : ℝ) ≤ cBarM e₁_H := by
    have : (G.maxDegree : ℝ) ≤ c v₁ := by simpa [hv₁] using hc_ge_deg hP.mem_e₁ (u := v₁) rfl
    have := (Nat.cast_le.mpr (G.minDegree_le_degree w₁)).trans
      (hc_ge_deg hP.mem_e₁ (u := w₁) Sym2.eq_swap)
    rw [show cBarM e₁_H = c v₁ + c w₁ by simp only [cBarM, cBar, e₁_H, hP.mem_e₁, ↓reduceIte,
      show e₁.toFinset = {v₁, w₁} by ext z; simp [e₁, Sym2.mem_iff], Finset.sum_pair hw₁.ne]]
    linarith
  let n_r : ℝ := Fintype.card V; let δ_r : ℝ := G.minDegree; let Δ_r : ℝ := G.maxDegree
  let N_nat : ℕ := Fintype.card V - G.maxDegree + G.minDegree; let N_r : ℝ := n_r - Δ_r + δ_r
  have hN_cast : (N_nat : ℝ) = N_r := by
    simp only [N_nat, N_r, n_r, Δ_r, δ_r]; rw [Nat.cast_add, Nat.cast_sub (by omega)]
  have hn_r4 : (4 : ℝ) ≤ n_r := (by dsimp [n_r]; exact_mod_cast hn_ge4)
  have hN_ge6 : (6 : ℝ) ≤ N_r := by rw [← hN_cast]; exact_mod_cast (by omega : 6 ≤ N_nat)
  let c' : M_V → ℝ := fun e ↦ if e = e₁_H then cBarM e - (Δ_r - δ_r) else cBarM e
  have hc'_ge : ∀ e : M_V, ((2 * G.minDegree : ℕ) : ℝ) ≤ c' e := fun e ↦ by
    dsimp only [c']; split_ifs with he <;> [(subst he; push_cast; linarith); exact hcBarM_ge e]
  have hc'_sum : ∑ e : M_V, c' e = N_r := by
    rw [← Finset.add_sum_erase Finset.univ c' (Finset.mem_univ e₁_H),
      Finset.sum_congr rfl (fun e he ↦ by simp [c', (Finset.mem_erase.mp he).1] :
        ∀ e ∈ Finset.univ.erase e₁_H, c' e = cBarM e)]
    have := Finset.add_sum_erase Finset.univ cBarM (Finset.mem_univ e₁_H)
    simp only [c', ↓reduceIte]; linarith [hcBarM_sum]
  have hH_split := distPow_weightedMeanDist_split H e₁_H n_r N_r (Δ_r - δ_r) hn_r4 hN_ge6
    cBarM hcBarM_sum hc'_sum
  have hδ3 : (3 : ℝ) ≤ δ_r := (by dsimp [δ_r]; exact_mod_cast hδ)
  have hsum_rem : ∑ e ∈ Finset.univ.erase e₁_H, cBarM e * (H.dist e₁_H e : ℝ) ≤
      N_r * (N_r - 1) / (4 * δ_r) := by
    have hm_pos : 0 < 2 * δ_r := (by linarith)
    let w' : M_V → ℝ := fun e ↦ if e = e₁_H then 2 * δ_r else cBarM e
    have hw'_ge : ∀ e : M_V, 2 * δ_r ≤ w' e := fun e ↦ by
      dsimp only [w']; split_ifs <;>
        [exact le_rfl; (have := hcBarM_ge e; push_cast at this; exact this)]
    have hw'_sum_le : ∑ e : M_V, w' e ≤ N_r := by
      rw [← Finset.add_sum_erase Finset.univ w' (Finset.mem_univ e₁_H),
        Finset.sum_congr rfl (fun e he ↦ by simp [w', (Finset.mem_erase.mp he).1] :
          ∀ e ∈ Finset.univ.erase e₁_H, w' e = cBarM e)]
      have := Finset.add_sum_erase Finset.univ cBarM (Finset.mem_univ e₁_H)
      simp only [w', ↓reduceIte]; simp [N_r, n_r, Δ_r, δ_r] at hcBarM_e1 ⊢; linarith [hcBarM_sum]
    have hw'_sum_ge : 2 * δ_r ≤ ∑ e : M_V, w' e := (hw'_ge e₁_H).trans
      (Finset.single_le_sum (fun e _ ↦ hm_pos.le.trans (hw'_ge e)) (Finset.mem_univ e₁_H))
    obtain ⟨T_H, hTH, hT_H⟩ := hH_conn.exists_isTree_le
    have htr := (weightedTransmission_le_of_le hTH hT_H.connected
      (fun e ↦ hm_pos.le.trans (hw'_ge e)) e₁_H).trans
      (hT_H.weightedTransmission_le hm_pos hw'_ge e₁_H)
    rw [show ∑ e ∈ Finset.univ.erase e₁_H, cBarM e * (H.dist e₁_H e : ℝ) =
        H.weightedTransmission w' e₁_H by
      rw [weightedTransmission_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₁_H),
        H.dist_self, Nat.cast_zero, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun e he ↦ by simp [w', (Finset.mem_erase.mp he).1]]
    refine htr.trans ?_; rw [show 2 * (2 * δ_r) = 4 * δ_r by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hw'_sum_le (by linarith) (by linarith) (by linarith)) (by linarith)
  have hc'_bound : H.weightedMeanDist c' ≤ (N_r + 2 * δ_r) / (6 * δ_r) := by
    rw [← hN_cast]; exact distPow_modified_weightedMeanDist_le hH_conn G.minDegree N_nat hδ
      (by omega) hc'_ge (hN_cast.symm ▸ hc'_sum)
  have hH_cBarM_bound : H.weightedMeanDist cBarM ≤
      (N_r * (N_r - 1) / (n_r * (n_r - 1))) * ((n_r + 2 * Δ_r) / (6 * δ_r)) := by
    have : 0 < n_r * (n_r - 1) := (by nlinarith); have : 0 ≤ N_r * (N_r - 1) := (by nlinarith)
    have : δ_r ≤ Δ_r := (by dsimp only [δ_r, Δ_r]; exact_mod_cast hδ_le_Δ)
    have h1 : 0 ≤ N_r * (N_r - 1) / (n_r * (n_r - 1)) := by positivity
    have h2 : 0 ≤ 2 * (Δ_r - δ_r) / (n_r * (n_r - 1)) := by positivity
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hc'_bound h1)
      (mul_le_mul_of_nonneg_left hsum_rem h2)
    rw [← hH_split] at hcomb; refine hcomb.trans_eq ?_
    have hδ0 : δ_r ≠ 0 := (by linarith); have hn0 : n_r * (n_r - 1) ≠ 0 := (by nlinarith)
    simp only [N_r]; field_simp; ring
  have hδ0 : δ_r ≠ 0 := (by linarith); have hn0 : n_r ≠ 0 := (by linarith)
  have hn1 : n_r - 1 ≠ 0 := (by linarith)
  calc G.meanDist ≤ T.meanDist := hG_le_T
    _ ≤ L.weightedMeanDist cBar + 7 := (by linarith [hT_mu_c, hT_c_le_L])
    _ ≤ 4 * ((N_r * (N_r - 1) / (n_r * (n_r - 1))) * ((n_r + 2 * Δ_r) / (6 * δ_r))) + 7 :=
        (by linarith [hL_le_4H, hH_cBarM_bound])
    _ = _ := by dsimp only [n_r, δ_r, Δ_r, N_r] at hδ0 hn0 hn1 ⊢; field_simp; ring

/-- **Upper bound on Wiener index of triangle-free graphs**: for any finite connected
triangle-free graph `G` of order `n`, minimum degree `δ ≥ 3`, and maximum degree `Δ`, setting
`N = n - Δ + δ`, the weighted Wiener index with unit weights satisfies
`G.weightedWienerIndex (fun _ ↦ 1) ≤`
`(1 / 3) * N * (N - 1) * ((n + 2 * Δ) / δ) + (7 / 2) * n * (n - 1)`. -/
theorem theo2_triangleFree_wienerIndex_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (htf : G.CliqueFree 3) (hδ : 3 ≤ G.minDegree) :
    let n : ℝ := Fintype.card V; let δ : ℝ := G.minDegree; let Δ : ℝ := G.maxDegree
    let N : ℝ := n - Δ + δ
    G.weightedWienerIndex (fun _ ↦ 1) ≤
      (1 / 3) * N * (N - 1) * ((n + 2 * Δ) / δ) + (7 / 2) * n * (n - 1) := by
  have : Nonempty V := hG.nonempty; have hn_r : (4 : ℝ) ≤ (Fintype.card V : ℝ) := (by
    exact_mod_cast (by have := G.minDegree_lt_card; omega : 4 ≤ Fintype.card V))
  have hmean := theo2_triangleFree_meanDist_le hG htf hδ
  rw [← weightedMeanDist_const_one, weightedMeanDist_def] at hmean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hmean
  rw [div_le_iff₀ (by nlinarith)] at hmean; exact hmean.trans_eq (by
    have : (Fintype.card V : ℝ) ≠ 0 := (by linarith)
    have : (Fintype.card V : ℝ) - 1 ≠ 0 := (by linarith); field_simp)

end UpperBound

end Papers.arxiv_2011_13970
