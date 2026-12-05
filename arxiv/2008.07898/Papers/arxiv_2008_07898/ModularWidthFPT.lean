module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2008_07898.Complexity
public import Papers.arxiv_2008_07898.ModularWidth

import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# FPT Algorithm for MESP Parameterized by Modular Width (Section 3.1 of arXiv:2008.07898)

This module proves that `MESP` is decidable in time `2 ^ w * poly(|G|)` and hence belongs to
`Cslib.Complexity.FPT` parameterized by `SimpleGraph.modularWidth` (`main.tex:411–423`), under
standard Lean axioms. It computes the top-level Gallai maximal-module partition in polynomial time
via splitter closure (`smallModList`, `maxModReps`) and searches over subsets of the `≤ max w 2`
maximal modules using `DecidableInExpTime.of_exhaustiveSearch`.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

attribute [local fun_prop] encMESPInstance_graph_polyTime encMESPInstance_target_polyTime

/-! ### 1. Polynomial-Time Maximal-Module Partition and Complement Graph -/

/-- Executable splitter-closure step for `smallestModule`: adds every vertex outside `S` that
separates two vertices in `S`. -/
def splitterStep (G : Cslib.Complexity.Graph) (vs S : List ℕ) : List ℕ :=
  vs.filter fun x =>
    decide (x ∈ S) ||
      (S.any (fun a => G.adjBool x a) && S.any (fun b => decide (x ≠ b) && !G.adjBool x b))

/-- Executable computation of `smallestModule G.induced u v` in `n` splitter-closure rounds. -/
def smallModList (G : Cslib.Complexity.Graph) (u v : ℕ) : List ℕ :=
  (splitterStep G G.distinctVertices)^[G.distinctVertices.length]
    (G.distinctVertices.filter fun x => decide (x = u ∨ x = v))

/-- Executable test for `SameMaxModule G.induced u v`. -/
def sameMaxModBool (G : Cslib.Complexity.Graph) (u v : ℕ) : Bool :=
  decide ((smallModList G u v).length < G.distinctVertices.length)

private lemma splitterStep_sublist (G : Cslib.Complexity.Graph) (vs S : List ℕ) :
    (splitterStep G vs S).Sublist vs :=
  List.filter_sublist

/-- Exact correctness of `smallModList`. -/
theorem mem_smallModList_iff {G : Cslib.Complexity.Graph} {u v x : ℕ}
    (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) (hx : x ∈ G.vertices) :
    x ∈ smallModList G u v ↔
      (⟨x, hx⟩ : {z // z ∈ G.vertices}) ∈ smallestModule G.induced ⟨u, hu⟩ ⟨v, hv⟩ := by
  set vs := G.distinctVertices
  set init := vs.filter fun z => decide (z = u ∨ z = v)
  have hsub : ∀ r, ((splitterStep G vs)^[r] init).Sublist vs := fun r => by
    cases r with
    | zero => exact List.filter_sublist
    | succ r => rw [Function.iterate_succ_apply']; exact splitterStep_sublist G vs _
  have hmono : ∀ r z, z ∈ (splitterStep G vs)^[r] init → z ∈ (splitterStep G vs)^[r + 1] init := by
    intro r z hz
    rw [Function.iterate_succ_apply', splitterStep, List.mem_filter]
    exact ⟨(hsub r).subset hz, by simp [hz]⟩
  have hsubset_sm : ∀ r z (hz : z ∈ G.vertices), z ∈ (splitterStep G vs)^[r] init →
      (⟨z, hz⟩ : {w // w ∈ G.vertices}) ∈ smallestModule G.induced ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro r
    induction r with
    | zero =>
      intro z hz hzm
      simp only [Function.iterate_zero, id_eq, init, List.mem_filter, decide_eq_true_eq] at hzm
      rcases hzm.2 with rfl | rfl
      · exact mem_smallestModule_left _ _ _
      · exact mem_smallestModule_right _ _ _
    | succ r ih =>
      intro z hz hzm
      rw [Function.iterate_succ_apply', splitterStep, List.mem_filter, Bool.or_eq_true,
        decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hzm
      rcases hzm.2 with h1 | ⟨⟨a, ha, hadj⟩, ⟨b, hb, hnb⟩⟩
      · exact ih z hz h1
      · have haV : a ∈ G.vertices := Graph.mem_distinctVertices.mp ((hsub r).subset ha)
        have hbV : b ∈ G.vertices := Graph.mem_distinctVertices.mp ((hsub r).subset hb)
        have haM := ih a haV ha
        have hbM := ih b hbV hb
        by_contra hzM
        have hM := smallestModule_isModule G.induced ⟨u, hu⟩ ⟨v, hv⟩
        simp only [Graph.adjBool_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', Graph.adjBool_eq_false_iff] at hadj hnb
        exact hnb.2 ((hM hzM haM hbM).mp hadj)
  have hfix : ∀ z, z ∈ (splitterStep G vs)^[vs.length + 1] init ↔
      z ∈ (splitterStep G vs)^[vs.length] init := by
    have hnd : ∀ r, ((splitterStep G vs)^[r] init).Nodup := fun r =>
      (hsub r).nodup G.nodup_distinctVertices
    have hu_in : u ∈ init := List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr hu, by simp⟩
    have hpos0 : 1 ≤ init.length := List.length_pos_of_mem hu_in
    have hex_eq : ∃ r ≤ vs.length,
        ((splitterStep G vs)^[r + 1] init).length = ((splitterStep G vs)^[r] init).length := by
      by_contra hall; push Not at hall
      have hgrow : ∀ r ≤ vs.length + 1, r + 1 ≤ ((splitterStep G vs)^[r] init).length := by
        intro r
        induction r with
        | zero => intro _; exact hpos0
        | succ r ih =>
          intro hr
          have h1 := ih (by omega)
          have hsub_len : ((splitterStep G vs)^[r] init).length ≤
              ((splitterStep G vs)^[r + 1] init).length :=
            List.Subperm.length_le ((hnd r).subperm (fun z hz => hmono r z hz))
          have hne := hall r (by omega); omega
      have := hgrow (vs.length + 1) le_rfl
      have := (hsub (vs.length + 1)).length_le; omega
    obtain ⟨r, hr, heq⟩ := hex_eq
    have hstep_eq : ∀ S₁ S₂ : List ℕ, (∀ z, z ∈ S₁ ↔ z ∈ S₂) →
        splitterStep G vs S₁ = splitterStep G vs S₂ := fun S₁ S₂ hiff => by
      have hany : ∀ p : ℕ → Bool, S₁.any p = S₂.any p := fun p =>
        Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, hiff])
      unfold splitterStep; congr 1; funext z
      rw [hany, hany]; simp only [hiff]
    have hset_eq : ∀ z, z ∈ (splitterStep G vs)^[r + 1] init ↔
      z ∈ (splitterStep G vs)^[r] init := by
      intro z
      refine ⟨fun hz => ?_, hmono r z⟩
      have htf : ((splitterStep G vs)^[r] init).toFinset =
          ((splitterStep G vs)^[r + 1] init).toFinset :=
        Finset.eq_of_subset_of_card_le
          (fun w hw => List.mem_toFinset.mpr (hmono r w (List.mem_toFinset.mp hw)))
          (by rw [List.toFinset_card_of_nodup (hnd r), List.toFinset_card_of_nodup (hnd (r +
            1)), heq])
      exact List.mem_toFinset.mp (htf ▸ List.mem_toFinset.mpr hz)
    have hstay : ∀ m, (splitterStep G vs)^[r + 1 + m] init = (splitterStep G vs)^[r + 1] init := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [show r + 1 + (m + 1) = (r + 1 + m) + 1 by omega, Function.iterate_succ_apply', ih,
          hstep_eq _ _ hset_eq]
        exact (Function.iterate_succ_apply' (splitterStep G vs) r init).symm
    intro z
    by_cases hrl : r = vs.length
    · subst hrl; exact hset_eq z
    · have h1 := hstay (vs.length - r)
      have h2 := hstay (vs.length - r - 1)
      rw [show r + 1 + (vs.length - r) = vs.length + 1 by omega] at h1
      rw [show r + 1 + (vs.length - r - 1) = vs.length by omega] at h2
      rw [h1, h2]
  have hmod : G.induced.IsModule {z : {w // w ∈ G.vertices} | z.1 ∈ smallModList G u v} := by
    intro z hz a b ha hb
    change z.1 ∉ smallModList G u v at hz
    change a.1 ∈ smallModList G u v at ha
    change b.1 ∈ smallModList G u v at hb
    change G.toSimpleGraph.Adj z.1 a.1 ↔ G.toSimpleGraph.Adj z.1 b.1
    constructor
    · intro hza
      by_contra hzb
      have hmem : z.1 ∈ (splitterStep G vs)^[vs.length + 1] init := by
        rw [Function.iterate_succ_apply', splitterStep, List.mem_filter]
        refine ⟨Graph.mem_distinctVertices.mpr z.2, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, Graph.adjBool_eq_true_iff,
          decide_eq_true_eq, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
        exact Or.inr ⟨⟨a.1, ha, hza⟩, ⟨b.1, hb, (fun he => hz (he ▸ hb)), hzb⟩⟩
      exact hz ((hfix z.1).mp hmem)
    · intro hzb
      by_contra hza
      have hmem : z.1 ∈ (splitterStep G vs)^[vs.length + 1] init := by
        rw [Function.iterate_succ_apply', splitterStep, List.mem_filter]
        refine ⟨Graph.mem_distinctVertices.mpr z.2, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, Graph.adjBool_eq_true_iff,
          decide_eq_true_eq, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
        exact Or.inr ⟨⟨b.1, hb, hzb⟩, ⟨a.1, ha, (fun he => hz (he ▸ ha)), hza⟩⟩
      exact hz ((hfix z.1).mp hmem)
  have hmem_iter : ∀ w, w ∈ init → w ∈ smallModList G u v := by
    intro w hw
    have : ∀ r, w ∈ (splitterStep G vs)^[r] init := fun r => by
      induction r with | zero => exact hw | succ r ih => exact hmono r w ih
    exact this vs.length
  have hu_sm := hmem_iter u (List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr hu, by simp⟩)
  have hv_sm := hmem_iter v (List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr hv, by simp⟩)
  exact ⟨hsubset_sm vs.length x hx, fun h => smallestModule_subset hmod hu_sm hv_sm h⟩

/-- Correctness of `sameMaxModBool`. -/
theorem sameMaxModBool_eq_true_iff {G : Cslib.Complexity.Graph} {u v : ℕ}
    (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    sameMaxModBool G u v = true ↔ SameMaxModule G.induced ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [sameMaxModule_iff]; unfold sameMaxModBool
  rw [decide_eq_true_eq]
  have hsub : (smallModList G u v).Sublist G.distinctVertices := by
    unfold smallModList
    cases h : G.distinctVertices.length with
    | zero => exact List.filter_sublist
    | succ r => rw [Function.iterate_succ_apply']; exact splitterStep_sublist G _ _
  have hnd : (smallModList G u v).Nodup := hsub.nodup G.nodup_distinctVertices
  constructor
  · intro hlt huniv
    have hcard : (smallModList G u v).toFinset.card = G.distinctVertices.length := by
      have hall : ∀ z ∈ G.distinctVertices, z ∈ smallModList G u v := fun z hz =>
        (mem_smallModList_iff hu hv (Graph.mem_distinctVertices.mp hz)).mpr (huniv ▸ Set.mem_univ _)
      have heq : (smallModList G u v).toFinset = G.distinctVertices.toFinset :=
        Finset.Subset.antisymm
          (fun z hz => List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hz)))
          (fun z hz => List.mem_toFinset.mpr (hall z (List.mem_toFinset.mp hz)))
      rw [heq, List.toFinset_card_of_nodup G.nodup_distinctVertices]
    rw [List.toFinset_card_of_nodup hnd] at hcard; omega
  · intro hne
    by_contra hge
    have heq_len : (smallModList G u v).length = G.distinctVertices.length :=
      le_antisymm hsub.length_le (by omega)
    have hset : (smallModList G u v).toFinset = G.distinctVertices.toFinset :=
      Finset.eq_of_subset_of_card_le
        (fun z hz => List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hz)))
        (by rw [List.toFinset_card_of_nodup hnd,
          List.toFinset_card_of_nodup G.nodup_distinctVertices,
          heq_len])
    apply hne; ext ⟨z, hz⟩; simp only [Set.mem_univ, iff_true]
    exact (mem_smallModList_iff hu hv hz).mp
      (List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hz)))

/-- Executable list of representative vertices of the maximal proper modules of `G`. -/
def maxModReps (G : Cslib.Complexity.Graph) : List ℕ :=
  G.distinctVertices.foldl
    (fun reps u => if reps.any (fun r => sameMaxModBool G r u) then reps else reps ++ [u]) []

private lemma maxModReps_spec (G : Cslib.Complexity.Graph)
    (hConn : G.induced.Connected) (hCompl : G.inducedᶜ.Connected)
    (h2 : 2 ≤ G.distinctVertices.length) :
    (∀ r ∈ maxModReps G, r ∈ G.vertices) ∧
    (∀ u ∈ G.vertices, ∃ r ∈ maxModReps G, sameMaxModBool G r u = true) ∧
    (maxModReps G).Pairwise (fun a b => sameMaxModBool G a b = false) ∧
    (maxModReps G).length ≤ max G.induced.modularWidth 2 := by
  have : Nontrivial {v // v ∈ G.vertices} := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Graph.card_vertexSubtype,
      ← Graph.length_distinctVertices]
    omega
  have hEq := sameMaxModule_equivalence hConn hCompl
  have hfold : ∀ (l acc : List ℕ), (∀ z ∈ l, z ∈ G.vertices) → (∀ r ∈ acc, r ∈ G.vertices) →
      acc.Pairwise (fun a b => sameMaxModBool G a b = false) →
      let res := l.foldl
        (fun reps u => if reps.any (fun r => sameMaxModBool G r u) then reps else reps ++ [u]) acc
      (∀ r ∈ res, r ∈ G.vertices) ∧ (∀ u ∈ l, ∃ r ∈ res, sameMaxModBool G r u = true) ∧
      (∀ r ∈ acc, r ∈ res) ∧ res.Pairwise (fun a b => sameMaxModBool G a b = false) := by
    intro l
    induction l with
    | nil => intro acc _ hacc hpw; exact ⟨hacc, fun _ h => (List.not_mem_nil h).elim, fun _ h => h,
      hpw⟩
    | cons u l ih =>
      intro acc hl hacc hpw
      have hu : u ∈ G.vertices := hl u List.mem_cons_self
      by_cases hany : acc.any (fun r => sameMaxModBool G r u) = true
      · simp only [List.foldl_cons, hany, ↓reduceIte]
        obtain ⟨h1, h2', h3, h4⟩ := ih acc (fun z hz => hl z (List.mem_cons_of_mem u hz)) hacc hpw
        refine ⟨h1, fun x hx => ?_, h3, h4⟩
        rcases List.mem_cons.mp hx with rfl | hxl
        · obtain ⟨r, hr, hru⟩ := List.any_eq_true.mp hany; exact ⟨r, h3 r hr, hru⟩
        · exact h2' x hxl
      · simp only [List.foldl_cons, hany, Bool.false_eq_true, ↓reduceIte]
        have hacc' : ∀ r ∈ acc ++ [u], r ∈ G.vertices := fun r hr => by
          rcases List.mem_append.mp hr with h | h
          · exact hacc r h
          · simp only [List.mem_singleton] at h; exact h ▸ hu
        have hpw' : (acc ++ [u]).Pairwise (fun a b => sameMaxModBool G a b = false) := by
          rw [List.pairwise_append]
          refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          exact Bool.eq_false_iff.mpr fun htr => hany (List.any_eq_true.mpr ⟨a, ha, htr⟩)
        obtain ⟨h1, h2', h3, h4⟩ := ih (acc ++ [u])
          (fun z hz => hl z (List.mem_cons_of_mem u hz)) hacc' hpw'
        refine ⟨h1, fun x hx => ?_, fun r hr => h3 r (List.mem_append_left _ hr), h4⟩
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact ⟨x, h3 x (by simp), (sameMaxModBool_eq_true_iff hu hu).mpr (hEq.1 ⟨x, hu⟩)⟩
        · exact h2' x hxl
  obtain ⟨h1, h2', _, h4⟩ := hfold G.distinctVertices []
    (fun z hz => Graph.mem_distinctVertices.mp hz) (fun _ h => (List.not_mem_nil h).elim)
    List.Pairwise.nil
  refine ⟨h1, fun u hu => h2' u (Graph.mem_distinctVertices.mpr hu), h4, ?_⟩
  have hcardV : 2 ≤ Nat.card {v // v ∈ G.vertices} := by
    rw [Graph.natCard_vertexSubtype, ← Graph.length_distinctVertices]; exact h2
  obtain ⟨p, P, hp2, hpm, hP⟩ :=
    (G.induced.hasModularWidth_modularWidth).exists_isModularPartition_of_connected hcardV hConn
  have hlen_le_p : (maxModReps G).length ≤ p := by
    let idx : Fin (maxModReps G).length → Fin p := fun j =>
      (hP.exists_unique_mem ⟨(maxModReps G)[j.1], h1 _ (List.getElem_mem j.2)⟩).choose
    have hinj : Function.Injective idx := by
      intro j₁ j₂ heq
      by_contra hne
      have hlt_or : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 := by omega
      have hv1 := h1 _ (List.getElem_mem j₁.2)
      have hv2 := h1 _ (List.getElem_mem j₂.2)
      have hfalse : sameMaxModBool G (maxModReps G)[j₁.1] (maxModReps G)[j₂.1] = false := by
        rcases hlt_or with hlt | hlt
        · exact List.pairwise_iff_getElem.mp h4 j₁.1 j₂.1 j₁.2 j₂.2 hlt
        · have hf := List.pairwise_iff_getElem.mp h4 j₂.1 j₁.1 j₂.2 j₁.2 hlt
          exact Bool.eq_false_iff.mpr fun htr =>
            Bool.eq_false_iff.mp hf ((sameMaxModBool_eq_true_iff hv2 hv1).mpr
              (hEq.2 ((sameMaxModBool_eq_true_iff hv1 hv2).mp htr)))
      have hmem1 : (⟨(maxModReps G)[j₁.1], hv1⟩ : {v // v ∈ G.vertices}) ∈ P (idx j₁) :=
        (hP.exists_unique_mem _).choose_spec.1
      have hmem2 : (⟨(maxModReps G)[j₂.1], hv2⟩ : {v // v ∈ G.vertices}) ∈ P (idx j₁) :=
        heq ▸ (hP.exists_unique_mem _).choose_spec.1
      have hproper : P (idx j₁) ≠ Set.univ := by
        have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp2
        obtain ⟨j', hj'⟩ := exists_ne (idx j₁)
        obtain ⟨w, hw⟩ := hP.nonempty j'
        intro hu; exact Set.disjoint_left.mp (hP.disjoint hj') hw (hu ▸ Set.mem_univ w)
      have hsame : SameMaxModule G.induced ⟨_, hv1⟩ ⟨_, hv2⟩ := by
        rw [sameMaxModule_iff]
        intro huniv
        exact hproper (Set.eq_univ_of_univ_subset (huniv ▸ smallestModule_subset
          (hP.isModule _) hmem1 hmem2))
      rw [(sameMaxModBool_eq_true_iff hv1 hv2).mpr hsame] at hfalse
      exact Bool.noConfusion hfalse
    simpa using Fintype.card_le_of_injective idx hinj
  exact hlen_le_p.trans hpm

/-- Executable complement graph of `G` on its distinct declared vertices. -/
def complGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph where
  vertices := G.distinctVertices
  edges := G.distinctVertices.flatMap fun u =>
    (G.distinctVertices.filter fun v => decide (u ≠ v) && !G.adjBool u v).map fun v => (u, v)

/-- Adjacency in `(complGraph G).induced` matches `G.inducedᶜ`. -/
theorem complGraph_adj_iff {G : Cslib.Complexity.Graph} {u v : ℕ}
    (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    (complGraph G).toSimpleGraph.Adj u v ↔ G.inducedᶜ.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [Graph.toSimpleGraph_adj, SimpleGraph.compl_adj, Graph.induced_adj]
  have hu' : u ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hu
  have hv' : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
  simp only [complGraph, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Graph.adjBool_eq_false_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, (⟨a, -, b, ⟨-, hnb⟩, rfl, rfl⟩ | ⟨a, -, b, ⟨-, hnb⟩, rfl, rfl⟩)⟩
    · exact ⟨fun h => hne (congrArg Subtype.val h), hnb.2⟩
    · exact ⟨fun h => hne (congrArg Subtype.val h), fun h => hnb.2 h.symm⟩
  · rintro ⟨hne, hna⟩
    exact ⟨fun h => hne (Subtype.ext h), Or.inl ⟨u, hu', v, ⟨hv', fun h => hne (Subtype.ext h),
      hna⟩, rfl, rfl⟩⟩

/-- `(complGraph G).induced` is isomorphic to `G.inducedᶜ`. -/
theorem complGraph_connected_iff (G : Cslib.Complexity.Graph) :
    (complGraph G).induced.Connected ↔ G.inducedᶜ.Connected := by
  let iso : (complGraph G).induced ≃g G.inducedᶜ :=
    { toFun := fun x => ⟨x.1, Graph.mem_distinctVertices.mp x.2⟩
      invFun := fun x => ⟨x.1, Graph.mem_distinctVertices.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} =>
        (complGraph_adj_iff (Graph.mem_distinctVertices.mp a.2)
          (Graph.mem_distinctVertices.mp b.2)).symm }
  exact iso.connected_iff

/-! ### 2. Executable Modular-Width MESP Algorithm and Correctness -/

/-- Reconstruct a candidate shortest path from a start vertex `s` and vertex subset `S` by grouping
vertices of `S` by distance from `s`. -/
def pathFromSubset (G : Cslib.Complexity.Graph) (s : ℕ) (S : List ℕ) : List ℕ :=
  (List.range G.distinctVertices.length).flatMap fun d =>
    (S.filter fun v => decide (distNat G s v = d)).take 1

/-- Equation lemma for `pathFromSubset`. -/
theorem pathFromSubset_eq (G : Cslib.Complexity.Graph) (s : ℕ) (S : List ℕ) :
    pathFromSubset G s S =
      (List.range G.distinctVertices.length).flatMap fun d =>
        (S.filter fun v => decide (distNat G s v = d)).take 1 := by
  rfl

private lemma mem_zipIdx_zero_iff_mw {α : Type*} {xs : List α} {x : α} {i : ℕ} :
    (x, i) ∈ xs.zipIdx ↔ ∃ hi : i < xs.length, xs[i] = x := by
  constructor
  · intro h
    obtain ⟨_, hi, hget⟩ := List.mem_zipIdx h
    simp only [zero_add, Nat.sub_zero] at hi hget
    exact ⟨hi, hget.symm⟩
  · rintro ⟨hi, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩

private lemma pathFromSubset_eq_support {G : Cslib.Complexity.Graph}
    (hConn : G.induced.Connected) {u v : {x // x ∈ G.vertices}} (p : G.induced.Walk u v)
    (hp : IsShortestPath G.induced p) {S : List ℕ}
    (hS : ∀ x : ℕ, x ∈ S ↔ ∃ z ∈ p.support, z.1 = x) :
    pathFromSubset G u.1 S = p.support.map Subtype.val := by
  set n := G.distinctVertices.length
  have hplen_lt : p.length < n := by
    have hcard := hp.isPath.length_lt
    rwa [Graph.card_vertexSubtype, ← Graph.length_distinctVertices] at hcard
  have hflat : ∀ m ≤ n,
      ((List.range m).flatMap fun d => (S.filter fun x => decide (distNat G u.1 x = d)).take 1) =
        (List.range (min m (p.length + 1))).map fun d => (p.getVert d).1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append, ih (Nat.le_of_succ_le hm), List.flatMap_singleton]
      by_cases hmp : m ≤ p.length
      · have hfilt : (S.filter fun x => decide (distNat G u.1 x = m)).take 1 =
        [(p.getVert m).1] := by
          have hmem : (p.getVert m).1 ∈ S.filter fun x => decide (distNat G u.1 x = m) := by
            rw [List.mem_filter, decide_eq_true_eq]
            refine ⟨(hS _).mpr ⟨p.getVert m, Walk.getVert_mem_support p m, rfl⟩, ?_⟩
            rw [distNat_eq_dist u.2 (p.getVert m).2 (hConn u _)]
            exact hp.dist_getVert hmp
          have huniq : ∀ x ∈ S.filter fun x => decide (distNat G u.1 x = m), x =
            (p.getVert m).1 := by
            intro x hx
            rw [List.mem_filter, decide_eq_true_eq] at hx
            obtain ⟨z, hz, rfl⟩ := (hS x).mp hx.1
            obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
            rw [distNat_eq_dist u.2 (p.getVert j).2 (hConn u _), hp.dist_getVert hj] at hx
            rw [hx.2]
          cases hf : S.filter fun x => decide (distNat G u.1 x = m) with
          | nil => rw [hf] at hmem; exact (List.not_mem_nil hmem).elim
          | cons a _ =>
            simp only [List.take_succ_cons, List.take_zero]
            exact congrArg (· :: []) (huniq a (hf ▸ List.mem_cons_self))
        rw [hfilt, show min (m + 1) (p.length + 1) = m + 1 by omega,
          show min m (p.length + 1) =
            m by omega, List.range_succ, List.map_append, List.map_singleton]
      · have hempty : S.filter (fun x => decide (distNat G u.1 x = m)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          obtain ⟨z, hz, rfl⟩ := (hS x).mp hx
          obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
          rw [decide_eq_true_eq, distNat_eq_dist u.2 (p.getVert j).2 (hConn u _),
            hp.dist_getVert hj]
          omega
        rw [hempty, List.take_nil, List.append_nil,
          show min (m + 1) (p.length + 1) = min m (p.length + 1) by omega]
  unfold pathFromSubset
  rw [hflat n le_rfl, min_eq_right (by omega : p.length + 1 ≤ n)]
  apply List.ext_getElem
  · simp [Walk.length_support]
  · intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    exact congrArg Subtype.val (Walk.getVert_eq_support_getElem p (by simp at hi1; omega))

/-- Given `x = ⟨G, k⟩` and a subset bitmask `r` of `maxModReps G`, check whether selecting those
maximal modules yields a shortest path of eccentricity at most `k`. -/
def modularWidthCandBool (x : MESPInstance) (r : ℕ) : Bool :=
  let G := x.graph
  let k := x.target
  let n := G.distinctVertices.length
  if !connectedBool G then false
  else if decide (n ≤ 1) then true
  else if decide (k = 0) then
    G.distinctVertices.any fun s =>
      G.distinctVertices.any fun t => decide (distNat G s t = n - 1)
  else if !connectedBool (complGraph G) then true
  else
    let reps := maxModReps G
    let chosen := (reps.zipIdx).filter (fun p => r.testBit p.2) |>.map Prod.fst
    G.distinctVertices.any fun s =>
      G.distinctVertices.any fun t =>
        let S := chosen.map fun rep =>
          if sameMaxModBool G rep s then s else if sameMaxModBool G rep t then t else rep
        isMESPPathBool G k (pathFromSubset G s S)

private lemma nat_add_eq_or_of_and_eq_zero_mw (a b : ℕ) (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have h0 : ¬(a % 2 = 1 ∧ b % 2 = 1) := by
        rintro ⟨ha1, hb1⟩
        have ht := congrArg (fun n => n.testBit 0) h
        simp [Nat.testBit_zero, ha1, hb1] at ht
      have hdiv : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have ht := congrArg (fun n => n.testBit (i + 1)) h
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at ht
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact ht
      have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) (b / 2) hdiv
      have hsum : a + b = 2 * (a / 2 + b / 2) + (a % 2 + b % 2) := by omega
      have hor : a ||| b = 2 * (a / 2 ||| b / 2) + (a % 2 + b % 2) := by
        have hmod : (a ||| b) % 2 = a % 2 + b % 2 := by
          have ht := Nat.testBit_or a b 0
          simp only [Nat.testBit_zero] at ht
          rcases Nat.mod_two_eq_zero_or_one a with ha' | ha' <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb' | hb' <;>
            rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hab | hab <;>
            first | omega | simp [ha', hb', hab] at ht
        have hdv : (a ||| b) / 2 = a / 2 ||| b / 2 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ,
            Nat.testBit_or]
        rw [← Nat.div_add_mod (a ||| b) 2, hdv, hmod]
      rw [hsum, hor, hrec]

private lemma sum_two_pow_fin_testBit {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (∑ i ∈ A, 2 ^ i.1).testBit j = decide (∃ i ∈ A, i.1 = j) := by
  induction A using Finset.induction generalizing j with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : (2 ^ a.1) &&& (∑ i ∈ A, 2 ^ i.1) = 0 := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_and, Nat.testBit_two_pow, ih t, Nat.zero_testBit]
      by_cases hta : a.1 = t
      · have : ¬∃ i ∈ A, i.1 = t := fun ⟨i, hi, hit⟩ => ha (Fin.ext (hta.trans hit.symm) ▸ hi)
        simp [hta, this]
      · simp [hta]
    rw [nat_add_eq_or_of_and_eq_zero_mw _ _ hdisj, Nat.testBit_or, Nat.testBit_two_pow, ih j]
    by_cases hja : a.1 = j
    · simp [hja]
    · simp [hja]

private lemma sum_two_pow_fin_lt {n : ℕ} (A : Finset (Fin n)) : ∑ i ∈ A, 2 ^ i.1 < 2 ^ n := by
  calc ∑ i ∈ A, 2 ^ i.1
      ≤ ∑ i : Fin n, 2 ^ i.1 := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2 ^ n - 1 := by
        clear A
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [pow_succ]; omega
    _ < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

/-- Correctness of `modularWidthCandBool`. -/
theorem modularWidthCandBool_correct (x : MESPInstance) :
    x ∈ MESP ↔ ∃ r < 2 ^ (maxModReps x.graph).length, modularWidthCandBool x r = true := by
  classical
  set G := x.graph
  set k := x.target
  set n := G.distinctVertices.length
  rw [mem_MESP_iff]
  unfold modularWidthCandBool
  dsimp only
  by_cases hConn : G.induced.Connected
  · have hct : connectedBool x.graph = true := (connectedBool_eq_true_iff G).mpr hConn
    rw [hct]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hn1 : n ≤ 1
    · have hsub : Subsingleton {v // v ∈ G.vertices} := by
        rw [← Fintype.card_le_one_iff_subsingleton, Graph.card_vertexSubtype,
          ← Graph.length_distinctVertices]; exact hn1
      have hdn1 : decide (x.graph.distinctVertices.length ≤ 1) = true := decide_eq_true hn1
      rw [hdn1]
      simp only [↓reduceIte]
      refine ⟨fun _ => ⟨0, Nat.two_pow_pos _, trivial⟩, fun _ => ⟨hConn, ?_⟩⟩
      obtain ⟨v₀⟩ := hConn.nonempty
      exact hasMESP_iff.mpr ⟨v₀, v₀, Walk.nil, by simp [isShortestPath_iff],
        hasEccentricityLe_iff.mpr fun z => ⟨v₀, by simp, by rw [Subsingleton.elim z v₀]; simp⟩⟩
    · have hdn1 : decide (x.graph.distinctVertices.length ≤ 1) = false := decide_eq_false hn1
      rw [hdn1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hn2 : 2 ≤ n := by omega
      have : Nontrivial {v // v ∈ G.vertices} := by
        rw [← Fintype.one_lt_card_iff_nontrivial, Graph.card_vertexSubtype,
          ← Graph.length_distinctVertices]; omega
      by_cases hk0 : k = 0
      · rw [show x.target = 0 from hk0]
        simp only [↓reduceIte, List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨_, hM⟩
          obtain ⟨u, v, hd⟩ := (hasMESP_zero_iff_exists_dist_eq_card_sub_one hConn).mp hM
          refine ⟨0, Nat.two_pow_pos _, u.1, Graph.mem_distinctVertices.mpr u.2,
            v.1, Graph.mem_distinctVertices.mpr v.2, ?_⟩
          rw [distNat_eq_dist u.2 v.2 (hConn u v), hd, Graph.card_vertexSubtype,
            ← Graph.length_distinctVertices]
        · rintro ⟨_, _, s, hs, t, ht, hd⟩
          have hsV := Graph.mem_distinctVertices.mp hs
          have htV := Graph.mem_distinctVertices.mp ht
          rw [distNat_eq_dist hsV htV (hConn ⟨s, hsV⟩ ⟨t, htV⟩)] at hd
          exact ⟨hConn, (hasMESP_zero_iff_exists_dist_eq_card_sub_one hConn).mpr
            ⟨⟨s, hsV⟩, ⟨t, htV⟩, by
              rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]; exact hd⟩⟩
      · have hdk0 : decide (x.target = 0) = false := decide_eq_false hk0
        rw [hdk0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hk1 : 1 ≤ k := by omega
        by_cases hCompl : G.inducedᶜ.Connected
        · have hcb : connectedBool (complGraph x.graph) = true :=
            (connectedBool_eq_true_iff _).mpr ((complGraph_connected_iff G).mpr hCompl)
          rw [hcb]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro ⟨_, hM⟩
            obtain ⟨hrepV, hcov, hpw, _⟩ := maxModReps_spec G hConn hCompl hn2
            have hEq := sameMaxModule_equivalence hConn hCompl
            let reps := maxModReps G
            let P : Fin reps.length → Set {v // v ∈ G.vertices} := fun i =>
              {z | SameMaxModule G.induced ⟨reps[i.1], hrepV _ (List.getElem_mem i.2)⟩ z}
            have hP : G.induced.IsModularPartition P := by
              refine ⟨fun i => ⟨⟨reps[i.1], hrepV _ (List.getElem_mem i.2)⟩, hEq.1 _⟩,
                fun i j hij => Set.disjoint_left.mpr fun z hzi hzj => ?_,
                Set.eq_univ_iff_forall.mpr fun z => ?_,
                fun i => isModule_sameMaxModule_class hConn hCompl _⟩
              · have hsame := hEq.3 hzi (hEq.2 hzj)
                rcases (show i.1 < j.1 ∨ j.1 < i.1 by omega) with hlt | hlt
                · have hf := List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt
                  rw [(sameMaxModBool_eq_true_iff (hrepV _ (List.getElem_mem i.2))
                    (hrepV _ (List.getElem_mem j.2))).mpr hsame] at hf; exact Bool.noConfusion hf
                · have hf := List.pairwise_iff_getElem.mp hpw j.1 i.1 j.2 i.2 hlt
                  rw [(sameMaxModBool_eq_true_iff (hrepV _ (List.getElem_mem j.2))
                    (hrepV _ (List.getElem_mem i.2))).mpr (hEq.2 hsame)] at hf
                  exact Bool.noConfusion hf
              · obtain ⟨r, hr, hrz⟩ := hcov z.1 z.2
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
                exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩,
                  (sameMaxModBool_eq_true_iff (hrepV _ hr) z.2).mp hrz⟩
            have hI2 : 2 ≤ Fintype.card (Fin reps.length) := by
              rw [Fintype.card_fin]
              by_contra hlt; push Not at hlt
              obtain ⟨⟨v₀, hv₀⟩⟩ := hConn.nonempty
              have hlen1 : reps.length = 1 := by
                obtain ⟨r, hr, _⟩ := hcov v₀ hv₀
                have hpos : 0 < reps.length := List.length_pos_of_mem hr
                omega
              have huniv : P ⟨0, by omega⟩ = Set.univ := by
                ext z; simp only [Set.mem_univ, iff_true]
                obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ ▸ Set.mem_univ z)
                exact (Fin.ext (by omega) : i = ⟨0, by omega⟩) ▸ hi
              exact sameMaxModule_class_ne_univ hConn hCompl _ huniv
            obtain ⟨u, v, p, hplen, hp_sp, hp_ecc, hp_uniq⟩ :=
              exists_mesp_at_most_one_per_module hConn hP hI2 hk1 hM
            let bad (q_sup : List {v // v ∈ G.vertices}) (u' v' : {v // v ∈ G.vertices}) :
                Finset (Fin reps.length) :=
              Finset.univ.filter fun i =>
                ∃ x ∈ q_sup, x ∈ P i ∧ x ≠ u' ∧ x ≠ v' ∧ x.1 ≠ reps[i.1]
            suffices ∀ (m : ℕ) (u' v' : {v // v ∈ G.vertices}) (q : G.induced.Walk u' v'),
                1 ≤ q.length → IsShortestPath G.induced q →
                HasEccentricityLe G.induced {z | z ∈ q.support} k →
                (∀ i : Fin reps.length, ∀ x ∈ q.support, ∀ y ∈ q.support, x ∈ P i → y ∈ P i →
                  x = y) →
                (bad q.support u' v').card = m →
                ∃ (r : ℕ), r < 2 ^ reps.length ∧
                  (G.distinctVertices.any fun s => G.distinctVertices.any fun t =>
                    let S := (((reps.zipIdx).filter (fun p =>
                        r.testBit p.2)).map Prod.fst).map fun rep =>
                      if sameMaxModBool G rep s then s
                      else if sameMaxModBool G rep t then t else rep
                    isMESPPathBool G k (pathFromSubset G s S)) = true by
              exact this (bad p.support u v).card u v p hplen hp_sp hp_ecc hp_uniq rfl
            intro m
            induction m with
            | zero =>
              intro u' v' q _ hq_sp hq_ecc hq_uniq hbad0
              have hbad_empty : ∀ i : Fin reps.length, ∀ x ∈ q.support, x ∈ P i →
                  x = u' ∨ x = v' ∨ x.1 = reps[i.1] := by
                intro i x hx hxi
                by_contra hnot; push Not at hnot
                have hmem : i ∈ bad q.support u' v' :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hxi, hnot.1, hnot.2.1, hnot.2.2⟩
                rw [Finset.card_eq_zero.mp hbad0] at hmem; exact Finset.notMem_empty _ hmem
              let J : Finset (Fin reps.length) :=
                Finset.univ.filter fun i => ∃ x ∈ q.support, x ∈ P i
              let r : ℕ := ∑ i ∈ J, 2 ^ i.1
              have hr_bit : ∀ j : Fin reps.length, r.testBit j.1 = decide (j ∈ J) := fun j => by
                rw [sum_two_pow_fin_testBit]
                simp only [decide_eq_decide]
                exact ⟨fun ⟨i, hi, hij⟩ => Fin.ext hij ▸ hi, fun hj => ⟨j, hj, rfl⟩⟩
              have hS_eq : ∀ z : ℕ,
                  z ∈ ((((reps.zipIdx).filter (fun p => r.testBit p.2)).map Prod.fst).map fun rep =>
                    if sameMaxModBool G rep u'.1 then u'.1
                    else if sameMaxModBool G rep v'.1 then v'.1 else rep) ↔
                  ∃ w ∈ q.support, w.1 = z := by
                intro z
                simp only [List.mem_map]
                constructor
                · rintro ⟨rep, ⟨⟨rep', idx⟩, hp, rfl⟩, rfl⟩
                  simp only [List.mem_filter] at hp
                  obtain ⟨hmem_z, hbit⟩ := hp
                  obtain ⟨hidx_lt, hget⟩ := mem_zipIdx_zero_iff_mw.mp hmem_z
                  have hget' : reps[idx]'hidx_lt = rep' := hget
                  have hmemJ : (⟨idx, hidx_lt⟩ : Fin reps.length) ∈ J := by
                    have hb := hr_bit ⟨idx, hidx_lt⟩
                    rw [hbit] at hb; exact of_decide_eq_true hb.symm
                  obtain ⟨x, hx, hxi⟩ := (Finset.mem_filter.mp hmemJ).2
                  have hrepV' := hrepV rep' (hget' ▸ List.getElem_mem hidx_lt)
                  have hxi' : SameMaxModule G.induced ⟨rep', hrepV'⟩ x := by
                    simpa [P, hget'] using hxi
                  by_cases hsu : sameMaxModBool G rep' u'.1 = true
                  · rw [ite_eq_left hsu]; exact ⟨u', Walk.start_mem_support q, rfl⟩
                  · rw [ite_eq_right hsu]
                    by_cases hsv : sameMaxModBool G rep' v'.1 = true
                    · rw [ite_eq_left hsv]; exact ⟨v', Walk.end_mem_support q, rfl⟩
                    · rw [ite_eq_right hsv]
                      rcases hbad_empty ⟨idx, hidx_lt⟩ x hx hxi with rfl | rfl | hxrep
                      · exact (hsu ((sameMaxModBool_eq_true_iff hrepV' x.2).mpr hxi')).elim
                      · exact (hsv ((sameMaxModBool_eq_true_iff hrepV' x.2).mpr hxi')).elim
                      · exact ⟨x, hx, hxrep.trans hget'⟩
                · rintro ⟨w, hw, rfl⟩
                  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ ▸ Set.mem_univ w)
                  have hmemJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hi⟩
                  have hbit : r.testBit i.1 = true := by rw [hr_bit i]; exact decide_eq_true hmemJ
                  have hrepV' := hrepV reps[i.1] (List.getElem_mem i.2)
                  refine ⟨reps[i.1], ⟨(reps[i.1], i.1), ?_, rfl⟩, ?_⟩
                  · rw [List.mem_filter, mem_zipIdx_zero_iff_mw]
                    exact ⟨⟨i.2, rfl⟩, hbit⟩
                  · by_cases hwu : w = u'
                    · subst hwu; rw [ite_eq_left ((sameMaxModBool_eq_true_iff hrepV' w.2).mpr hi)]
                    · by_cases hwv : w = v'
                      · subst hwv
                        have hsu : sameMaxModBool G reps[i.1] u'.1 = false :=
                          Bool.eq_false_iff.mpr fun htr =>
                            hwu (hq_uniq i w hw u' (Walk.start_mem_support q) hi
                              ((sameMaxModBool_eq_true_iff hrepV' u'.2).mp htr))
                        rw [ite_eq_right (by simp [hsu]),
                          ite_eq_left ((sameMaxModBool_eq_true_iff hrepV' w.2).mpr hi)]
                      · have hsu : sameMaxModBool G reps[i.1] u'.1 = false :=
                          Bool.eq_false_iff.mpr fun htr =>
                            hwu (hq_uniq i w hw u' (Walk.start_mem_support q) hi
                              ((sameMaxModBool_eq_true_iff hrepV' u'.2).mp htr))
                        have hsv : sameMaxModBool G reps[i.1] v'.1 = false :=
                          Bool.eq_false_iff.mpr fun htr =>
                            hwv (hq_uniq i w hw v' (Walk.end_mem_support q) hi
                              ((sameMaxModBool_eq_true_iff hrepV' v'.2).mp htr))
                        rw [ite_eq_right (by simp [hsu]), ite_eq_right (by simp [hsv])]
                        rcases hbad_empty i w hw hi with h | h | h
                        · exact (hwu h).elim
                        · exact (hwv h).elim
                        · exact h.symm
              refine ⟨r, sum_two_pow_fin_lt J, List.any_eq_true.mpr
                ⟨u'.1, Graph.mem_distinctVertices.mpr u'.2, List.any_eq_true.mpr
                  ⟨v'.1, Graph.mem_distinctVertices.mpr v'.2, ?_⟩⟩⟩
              dsimp only
              rw [pathFromSubset_eq_support hConn q hq_sp hS_eq]
              exact isMESPPathBool_eq_true_iff.mpr ⟨hConn, u', v', q, hq_sp, rfl, hq_ecc⟩
            | succ m ih =>
              intro u' v' q hqlen hq_sp hq_ecc hq_uniq hbad_succ
              obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (bad q.support u' v').card)
              obtain ⟨_, x, hx, hxi, hxu, hxv, hxrep⟩ := Finset.mem_filter.mp hi
              let x' : {v // v ∈ G.vertices} := ⟨reps[i.1], hrepV _ (List.getElem_mem i.2)⟩
              have hx'i : x' ∈ P i := hEq.1 _
              obtain ⟨q', hq'_sp, hq'_len, hq'_sup, hq'_ecc⟩ :=
                substitute_module_vertex_ecc_eq (hP.isModule i) q hq_sp hqlen hx hxi hx'i
                  (fun y hy hyi => hq_uniq i y hy x hx hyi hxi)
              have hu_ne : u' ≠ x := hxu.symm
              have hv_ne : v' ≠ x := hxv.symm
              let q'' : G.induced.Walk u' v' := q'.copy (ite_eq_right hu_ne) (ite_eq_right hv_ne)
              have hq''_sp : IsShortestPath G.induced q'' := by
                rw [isShortestPath_iff, Walk.length_copy]
                simpa [hu_ne, hv_ne] using isShortestPath_iff.mp hq'_sp
              have hq''_len : q''.length = q.length := by rw [Walk.length_copy]; exact hq'_len
              have hq''_sup : ∀ z, z ∈ q''.support ↔ (z ∈ q.support ∧ z ≠ x) ∨ z = x' := by
                intro z; rw [Walk.support_copy]; exact hq'_sup z
              have hq''_ecc : ∀ k', HasEccentricityLe G.induced {z | z ∈ q''.support} k' ↔
                  HasEccentricityLe G.induced {z | z ∈ q.support} k' := by
                intro k'; rw [Walk.support_copy]; exact hq'_ecc k'
              have hq''_uniq : ∀ j : Fin reps.length, ∀ a ∈ q''.support, ∀ b ∈ q''.support,
                  a ∈ P j → b ∈ P j → a = b := by
                intro j a ha b hb haj hbj
                rcases (hq''_sup a).mp ha with ⟨haq, _⟩ | rfl <;>
                  rcases (hq''_sup b).mp hb with ⟨hbq, _⟩ | rfl
                · exact hq_uniq j a haq b hbq haj hbj
                · have hij : j = i := hP.eq_of_mem hbj hx'i
                  subst hij
                  have hax := hq_uniq j a haq x hx haj hxi
                  exact ((hq''_sup a).mp ha).elim (fun h => (h.2 hax).elim) id
                · have hij : j = i := hP.eq_of_mem haj hx'i
                  subst hij
                  have hbx := hq_uniq j b hbq x hx hbj hxi
                  exact (((hq''_sup b).mp hb).elim (fun h => (h.2 hbx).elim) id).symm
                · rfl
              have hbad_eq : bad q''.support u' v' = (bad q.support u' v').erase i := by
                ext j; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase]
                constructor
                · rintro ⟨y, hy, hyj, hyu, hyv, hyrep⟩
                  rcases (hq''_sup y).mp hy with ⟨hyq, _⟩ | rfl
                  · refine ⟨fun hji => ?_, y, hyq, hyj, hyu, hyv, hyrep⟩
                    subst hji; exact ((hq''_sup y).mp hy).elim (fun h =>
                        h.2 (hq_uniq j y hyq x hx hyj hxi))
                      (fun h => hyrep (congrArg Subtype.val h))
                  · have hji : j = i := hP.eq_of_mem hyj hx'i
                    exact (hyrep (hji ▸ rfl)).elim
                · rintro ⟨hji, y, hyq, hyj, hyu, hyv, hyrep⟩
                  have hyx : y ≠ x := fun h => hji (hP.eq_of_mem (h ▸ hyj) hxi)
                  exact ⟨y, (hq''_sup y).mpr (Or.inl ⟨hyq, hyx⟩), hyj, hyu, hyv, hyrep⟩
              have hcard' : (bad q''.support u' v').card = m := by
                rw [hbad_eq, Finset.card_erase_of_mem hi, hbad_succ]; omega
              exact ih u' v' q'' (hq''_len.symm ▸ hqlen) hq''_sp ((hq''_ecc k).mpr
                hq_ecc) hq''_uniq hcard'
          · rintro ⟨r, _, htrue⟩
            simp only [List.any_eq_true] at htrue
            obtain ⟨s, _, t, _, hmesp⟩ := htrue
            obtain ⟨_, a, b, w, hw, _, hecc⟩ := isMESPPathBool_eq_true_iff.mp hmesp
            exact ⟨hConn, hasMESP_iff.mpr ⟨a, b, w, hw, hecc⟩⟩
        · have hcb : connectedBool (complGraph x.graph) = false :=
            Bool.eq_false_iff.mpr fun h => hCompl ((complGraph_connected_iff G).mp
              ((connectedBool_eq_true_iff _).mp h))
          rw [hcb]
          simp only [Bool.not_false, ↓reduceIte]
          refine ⟨fun _ => ⟨0, Nat.two_pow_pos _, trivial⟩, fun _ => ⟨hConn, ?_⟩⟩
          have hnot_c : ¬G.inducedᶜ.Preconnected := fun hp => hCompl ⟨hp⟩
          dsimp only [SimpleGraph.Preconnected] at hnot_c
          push Not at hnot_c
          obtain ⟨u₀, v₀, hnr⟩ := hnot_c
          let C : Set {v // v ∈ G.vertices} := (G.inducedᶜ.connectedComponentMk u₀).supp
          have hjoin : ∀ a ∈ C, ∀ b ∈ Cᶜ, G.induced.Adj a b := fun a ha b hb => by
            by_contra hna
            have hne : a ≠ b := fun h => hb (h ▸ ha)
            exact hb ((ConnectedComponent.sound
              (SimpleGraph.Adj.reachable (G := G.inducedᶜ) ⟨hne, hna⟩)).symm.trans ha)
          have hv0 : v₀ ∈ Cᶜ := fun hv => hnr (ConnectedComponent.exact hv.symm)
          let e : G.induced.Walk u₀ v₀ := Walk.cons (hjoin u₀ rfl v₀ hv0) Walk.nil
          have hsp : IsShortestPath G.induced e := by
            rw [isShortestPath_iff]
            have h1 : G.induced.dist u₀ v₀ ≤ 1 := G.induced.dist_le e
            have h2 : 1 ≤ G.induced.dist u₀ v₀ := by
              by_contra h0; have hd0 : G.induced.dist u₀ v₀ = 0 := by omega
              exact hnr (((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
                (not_not.mpr e.reachable)) ▸ Reachable.rfl)
            change 1 = _; omega
          have hecc1 : HasEccentricityLe G.induced {z | z ∈ e.support} 1 :=
            hasEccentricityLe_iff.mpr fun z => by
            by_cases hz : z ∈ C
            · exact ⟨v₀, by simp [e],
              (SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl (hjoin z hz v₀ hv0))⟩
            · exact ⟨u₀, by simp [e],
              (SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl (hjoin u₀ rfl z hz).symm)⟩
          exact HasMESP.mono (hasMESP_iff.mpr ⟨u₀, v₀, e, hsp, hecc1⟩) hk1
  · have hcf : connectedBool x.graph = false :=
      Bool.eq_false_iff.mpr fun h => hConn ((connectedBool_eq_true_iff G).mp h)
    rw [hcf]
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact ⟨fun h => (hConn h.1).elim, fun ⟨_, _, hf⟩ => hf.elim⟩

/-! ### 3. Polynomial-Time Certificates and Multi-Tape TM FPT Theorem -/

private lemma computableInPolyTime_splitterStep :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => splitterStep q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold splitterStep
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  have h1 : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => decide (r.2 ∈ r.1.2))
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.2.any fun a => r.1.1.1.adjBool r.2 a)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_; fun_prop
  have h3 : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.2.any fun b => decide (r.2 ≠ b) && !r.1.1.1.adjBool r.2 b)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    have hne : ComputableInPolyTime
        (fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ => decide (s.1.2 ≠ s.2))
        (encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat)
          encNat) encBool := by fun_prop
    have hna : ComputableInPolyTime
        (fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          !s.1.1.1.1.adjBool s.1.2 s.2)
        (encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat)
          encNat) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and' hne hna
  exact ComputableInPolyTime.bool_or' h1 (ComputableInPolyTime.bool_and' h2 h3)

private lemma computableInPolyTime_smallModList :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => smallModList p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) := by
  unfold smallModList
  have hG : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1)
      (encPair (encPair encGraph encNat) encNat) encGraph :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hdv : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.distinctVertices)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hpar : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => (p.1.1, p.1.1.distinctVertices))
      (encPair (encPair encGraph encNat) encNat) (encPair encGraph (encList encNat)) :=
    hG.prod hdv
  have hsteps : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.distinctVertices.length)
      (encPair (encPair encGraph encNat) encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hdv
  have hinit : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        p.1.1.distinctVertices.filter fun x => decide (x = p.1.2 ∨ x = p.2))
      (encPair (encPair encGraph encNat) encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hdv ?_; fun_prop
  refine ComputableInPolyTime.iterateWith (encPar := encPair encGraph (encList encNat))
    (encState := encList encNat) (step := fun par S => splitterStep par.1 par.2 S)
    hpar hsteps hinit computableInPolyTime_splitterStep
    (bound := fun p => (encList encNat p.1.1.distinctVertices).length) hdv.polyBounded_length ?_
  intro p i _
  cases i with
  | zero => exact length_encList_sublist encNat List.filter_sublist
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact length_encList_sublist encNat (splitterStep_sublist _ _ _)

private lemma computableInPolyTime_sameMaxModBool :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => sameMaxModBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold sameMaxModBool
  have h1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => (smallModList p.1.1 p.1.2 p.2).length)
      (encPair (encPair encGraph encNat) encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp computableInPolyTime_smallModList
  have h2 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.distinctVertices.length)
      (encPair (encPair encGraph encNat) encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  exact ComputableInPolyTime.unary_lt.comp (h1.prod h2)

private lemma computableInPolyTime_sameMaxModBool_comp {α : Type} {encA : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fu fv : α → ℕ}
    (hG : ComputableInPolyTime fG encA encGraph)
    (hu : ComputableInPolyTime fu encA encNat)
    (hv : ComputableInPolyTime fv encA encNat) :
    ComputableInPolyTime (fun a => sameMaxModBool (fG a) (fu a) (fv a)) encA encBool :=
  (computableInPolyTime_sameMaxModBool.comp ((hG.prod hu).prod hv)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_maxModReps :
    ComputableInPolyTime maxModReps encGraph (encList encNat) := by
  unfold maxModReps
  have hstep : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        if q.1.2.any (fun r => sameMaxModBool q.1.1 r q.2) then q.1.2 else q.1.2 ++ [q.2])
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
    have hq12 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hq2 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.2)
        (encPair (encPair encGraph (encList encNat)) encNat) encNat :=
      ComputableInPolyTime.snd _ _
    have hcond : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
          q.1.2.any fun r => sameMaxModBool q.1.1 r q.2)
        (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput hq12 ?_
      have hG : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.1.1.1)
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encGraph :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hr2 : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.2)
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat :=
        ComputableInPolyTime.snd _ _
      have hu : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.1.2)
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      exact computableInPolyTime_sameMaxModBool_comp hG hr2 hu
    have happ : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2 ++ [q.2])
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
      (ComputableInPolyTime.listAppend encNat).comp
        (hq12.prod ((ComputableInPolyTime.cons encNat).comp
          (hq2.prod (ComputableInPolyTime.const []))))
    exact hcond.ite' hq12 happ
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encList encNat) (encP := encGraph)
    (par := id) (list := Graph.distinctVertices) (init := fun _ => [])
    (step := fun G reps u => if reps.any (fun r => sameMaxModBool G r u) then reps else reps ++ [u])
    ComputableInPolyTime.id' Graph.computableInPolyTime_distinctVertices
    (ComputableInPolyTime.const []) hstep
    (growth := fun G => 2 * (encGraph G).length + 1)
    ((PolyBounded.const 2).mul PolyBounded.self |>.add (.const 1)) ?_
  intro G reps u hu
  split_ifs
  · omega
  · rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
      length_frame]
    have huV : u ∈ G.vertices := Graph.mem_distinctVertices.mp hu
    have h1' : (encNat u).length ≤ (encList encNat G.vertices).length :=
      length_le_encList_of_mem encNat huV
    have h2' : (encList encNat G.vertices).length ≤ (encGraph G).length := by
      rw [encGraph_apply, length_encPair]; dsimp only; omega
    omega

private lemma computableInPolyTime_complGraph :
    ComputableInPolyTime complGraph encGraph encGraph := by
  unfold complGraph
  have hdv : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  refine encGraph_mk_polyTime hdv ?_
  refine ComputableInPolyTime.flatMapWithInput hdv ?_
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        p.1.distinctVertices.filter fun v => decide (p.2 ≠ v) && !p.1.adjBool p.2 v)
      (encPair encGraph encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (hdv.comp (ComputableInPolyTime.fst _ _)) ?_
    have h1 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (q.1.2 ≠ q.2))
        (encPair (encPair encGraph encNat) encNat) encBool := by fun_prop
    have h2 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => !q.1.1.adjBool q.1.2 q.2)
        (encPair (encPair encGraph encNat) encNat) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and' h1 h2
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _)

/-- `pathFromSubset` is computable in polynomial time. -/
theorem computableInPolyTime_pathFromSubset :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List ℕ => pathFromSubset q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encNat) (encList encNat)) (encList encNat) := by
  unfold pathFromSubset
  refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.listTakeWithInput ?_ (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  have hd : ComputableInPolyTime
      (fun r : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ) × ℕ =>
        distNat r.1.1.1.1 r.1.1.1.2 r.2)
      (encPair (encPair (encPair (encPair encGraph encNat) (encList encNat)) encUnary) encNat)
      encUnary :=
    computableInPolyTime_distNat_comp (by fun_prop) (by fun_prop) (by fun_prop)
  have htarget : ComputableInPolyTime
      (fun r : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ) × ℕ => r.1.2)
      (encPair (encPair (encPair (encPair encGraph encNat) (encList encNat)) encUnary) encNat)
      encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  exact (ComputableInPolyTime.unary_beq hd htarget).of_enc_eq fun _ => by simp [beq_eq_decide]

private lemma computableInPolyTime_modularWidthCandBool :
    ComputableInPolyTime (fun p : MESPInstance × ℕ => modularWidthCandBool p.1 p.2)
      (encPair encMESPInstance encNat) encBool := by
  unfold modularWidthCandBool
  dsimp only
  have hG : ComputableInPolyTime (fun p : MESPInstance × ℕ => p.1.graph)
      (encPair encMESPInstance encNat) encGraph := by fun_prop
  have hConn : ComputableInPolyTime (fun p : MESPInstance × ℕ => !connectedBool p.1.graph)
      (encPair encMESPInstance encNat) encBool :=
    ComputableInPolyTime.bool_not.comp (computableInPolyTime_connectedBool.comp hG)
  have hn1 : ComputableInPolyTime
      (fun p : MESPInstance × ℕ => decide (p.1.graph.distinctVertices.length ≤ 1))
      (encPair encMESPInstance encNat) encBool :=
    ComputableInPolyTime.unary_le.comp
      (((ComputableInPolyTime.length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp hG)).prod (ComputableInPolyTime.const 1))
  have hk0 : ComputableInPolyTime
      (fun p : MESPInstance × ℕ => decide (p.1.target = 0))
      (encPair encMESPInstance encNat) encBool := by fun_prop
  have hk0_branch : ComputableInPolyTime
      (fun p : MESPInstance × ℕ => p.1.graph.distinctVertices.any fun s =>
        p.1.graph.distinctVertices.any fun t =>
          decide (distNat p.1.graph s t = p.1.graph.distinctVertices.length - 1))
      (encPair encMESPInstance encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    have hd : ComputableInPolyTime
        (fun r : ((MESPInstance × ℕ) × ℕ) × ℕ => distNat r.1.1.1.graph r.1.2 r.2)
        (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encUnary :=
      computableInPolyTime_distNat_comp (by fun_prop) (by fun_prop) (by fun_prop)
    have hlen : ComputableInPolyTime
        (fun r : ((MESPInstance × ℕ) × ℕ) × ℕ => r.1.1.1.graph.distinctVertices.length - 1)
        (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encUnary := by fun_prop
    exact (ComputableInPolyTime.unary_beq hd hlen).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hCompl : ComputableInPolyTime
      (fun p : MESPInstance × ℕ => !connectedBool (complGraph p.1.graph))
      (encPair encMESPInstance encNat) encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_connectedBool.comp (computableInPolyTime_complGraph.comp hG))
  have hMain : ComputableInPolyTime
      (fun p : MESPInstance × ℕ =>
        p.1.graph.distinctVertices.any fun s =>
          p.1.graph.distinctVertices.any fun t =>
            isMESPPathBool p.1.graph p.1.target
              (pathFromSubset p.1.graph s
                (((((maxModReps p.1.graph).zipIdx).filter fun q => p.2.testBit q.2).map
                  Prod.fst).map fun rep =>
                    if sameMaxModBool p.1.graph rep s then s
                    else if sameMaxModBool p.1.graph rep t then t else rep)))
      (encPair encMESPInstance encNat) encBool := by
    have hchosen : ComputableInPolyTime
        (fun p : MESPInstance × ℕ =>
          (((maxModReps p.1.graph).zipIdx).filter fun q => p.2.testBit q.2).map Prod.fst)
        (encPair encMESPInstance encNat) (encList encNat) := by
      have hzip : ComputableInPolyTime
          (fun p : MESPInstance × ℕ => (maxModReps p.1.graph).zipIdx)
          (encPair encMESPInstance encNat) (encList (encPair encNat encUnary)) :=
        (ComputableInPolyTime.zipIdx encNat).comp (computableInPolyTime_maxModReps.comp hG)
      have hfilt : ComputableInPolyTime
          (fun p : MESPInstance × ℕ => ((maxModReps p.1.graph).zipIdx).filter fun q =>
              p.2.testBit q.2)
          (encPair encMESPInstance encNat) (encList (encPair encNat encUnary)) := by
        refine ComputableInPolyTime.filterWithInput hzip ?_
        exact ComputableInPolyTime.binary_testBit
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.mapWithInput hfilt
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    have hdv1 : ComputableInPolyTime
        (fun p : MESPInstance × ℕ => p.1.graph.distinctVertices)
        (encPair encMESPInstance encNat) (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices.comp hG
    refine ComputableInPolyTime.anyWithInput hdv1 ?_
    refine ComputableInPolyTime.anyWithInput (hdv1.comp (ComputableInPolyTime.fst _ _)) ?_
    have hr11 : ComputableInPolyTime
        (fun r : ((MESPInstance × ℕ) × ℕ) × ℕ => r.1.1)
        (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat)
        (encPair encMESPInstance encNat) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hrG : ComputableInPolyTime
        (fun r : ((MESPInstance × ℕ) × ℕ) × ℕ => r.1.1.1.graph)
        (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encGraph :=
      hG.comp hr11
    have hrk : ComputableInPolyTime
        (fun r : ((MESPInstance × ℕ) × ℕ) × ℕ => r.1.1.1.target)
        (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encNat :=
      encMESPInstance_target_polyTime ((ComputableInPolyTime.fst _ _).comp hr11)
    have hrs : ComputableInPolyTime
        (fun r : ((MESPInstance × ℕ) × ℕ) × ℕ => r.1.2)
        (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hS : ComputableInPolyTime
        (fun r : ((MESPInstance × ℕ) × ℕ) × ℕ =>
          ((((maxModReps r.1.1.1.graph).zipIdx).filter fun q =>
              r.1.1.2.testBit q.2).map Prod.fst).map
            fun rep => if sameMaxModBool r.1.1.1.graph rep r.1.2 then r.1.2
              else if sameMaxModBool r.1.1.1.graph rep r.2 then r.2 else rep)
        (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (hchosen.comp hr11) ?_
      have hu1 : ComputableInPolyTime
          (fun u : (((MESPInstance × ℕ) × ℕ) × ℕ) × ℕ => u.1)
          (encPair (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encNat)
          (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) :=
        ComputableInPolyTime.fst _ _
      have huG : ComputableInPolyTime
          (fun u : (((MESPInstance × ℕ) × ℕ) × ℕ) × ℕ => u.1.1.1.1.graph)
          (encPair (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encNat)
          encGraph := hrG.comp hu1
      have hus : ComputableInPolyTime
          (fun u : (((MESPInstance × ℕ) × ℕ) × ℕ) × ℕ => u.1.1.2)
          (encPair (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encNat)
          encNat := hrs.comp hu1
      have hut : ComputableInPolyTime
          (fun u : (((MESPInstance × ℕ) × ℕ) × ℕ) × ℕ => u.1.2)
          (encPair (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encNat)
          encNat := (ComputableInPolyTime.snd _ _).comp hu1
      have hurep : ComputableInPolyTime
          (fun u : (((MESPInstance × ℕ) × ℕ) × ℕ) × ℕ => u.2)
          (encPair (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encNat)
          encNat := ComputableInPolyTime.snd _ _
      have hcs : ComputableInPolyTime
          (fun u : (((MESPInstance × ℕ) × ℕ) × ℕ) × ℕ =>
            sameMaxModBool u.1.1.1.1.graph u.2 u.1.1.2)
          (encPair (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encNat)
          encBool :=
        computableInPolyTime_sameMaxModBool_comp huG hurep hus
      have hct : ComputableInPolyTime
          (fun u : (((MESPInstance × ℕ) × ℕ) × ℕ) × ℕ =>
            sameMaxModBool u.1.1.1.1.graph u.2 u.1.2)
          (encPair (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) encNat)
          encBool :=
        computableInPolyTime_sameMaxModBool_comp huG hurep hut
      exact hcs.ite' hus (hct.ite' hut hurep)
    have hP : ComputableInPolyTime
        (fun r : ((MESPInstance × ℕ) × ℕ) × ℕ =>
          pathFromSubset r.1.1.1.graph r.1.2
            (((((maxModReps r.1.1.1.graph).zipIdx).filter fun q =>
                r.1.1.2.testBit q.2).map Prod.fst).map
              fun rep => if sameMaxModBool r.1.1.1.graph rep r.1.2 then r.1.2
                else if sameMaxModBool r.1.1.1.graph rep r.2 then r.2 else rep))
        (encPair (encPair (encPair encMESPInstance encNat) encNat) encNat) (encList encNat) :=
      (computableInPolyTime_pathFromSubset.comp ((hrG.prod hrs).prod hS)).of_enc_eq fun _ => rfl
    exact (computableInPolyTime_isMESPPathBool.comp ((hrG.prod hrk).prod hP)).of_enc_eq
      fun _ => rfl
  exact hConn.ite' (ComputableInPolyTime.const false)
    (hn1.ite' (ComputableInPolyTime.const true)
      (hk0.ite' hk0_branch (hCompl.ite' (ComputableInPolyTime.const true) hMain)))

/-- **Theorem (`main.tex:421–423`) — Multi-Tape TM Exponential Bound for Modular Width**:
`MESP` is decidable in time `2 ^ (modularWidth G) * poly(|G, k|)` on multi-tape Turing machines
under standard Lean axioms. -/
theorem MESP_decidableInExpTime_modularWidth :
    DecidableInExpTime MESP encMESPInstance (fun x => x.graph.induced.modularWidth) 1 := by
  let ν : MESPInstance → ℕ := fun x =>
    if connectedBool x.graph && !decide (x.graph.distinctVertices.length ≤ 1) &&
        connectedBool (complGraph x.graph) then
      (maxModReps x.graph).length
    else 0
  have hν_poly : ComputableInPolyTime ν encMESPInstance encUnary := by
    have hG : ComputableInPolyTime (fun x : MESPInstance => x.graph) encMESPInstance encGraph := by
      fun_prop
    have hc1 : ComputableInPolyTime (fun x : MESPInstance => connectedBool x.graph)
        encMESPInstance encBool := computableInPolyTime_connectedBool.comp hG
    have hc2 : ComputableInPolyTime
        (fun x : MESPInstance => !decide (x.graph.distinctVertices.length ≤ 1))
        encMESPInstance encBool :=
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_le.comp
        (((ComputableInPolyTime.length_list encNat).comp
          (Graph.computableInPolyTime_distinctVertices.comp hG)).prod
            (ComputableInPolyTime.const 1)))
    have hc3 : ComputableInPolyTime (fun x : MESPInstance => connectedBool (complGraph x.graph))
        encMESPInstance encBool :=
      computableInPolyTime_connectedBool.comp (computableInPolyTime_complGraph.comp hG)
    have hcond : ComputableInPolyTime
        (fun x : MESPInstance => connectedBool x.graph &&
          !decide (x.graph.distinctVertices.length ≤ 1) && connectedBool (complGraph x.graph))
        encMESPInstance encBool :=
      ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3
    have hlen : ComputableInPolyTime (fun x : MESPInstance => (maxModReps x.graph).length)
        encMESPInstance encUnary :=
      (ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_maxModReps.comp hG)
    exact hcond.ite' hlen (ComputableInPolyTime.const 0)
  have hν_le : ∀ x : MESPInstance, ν x ≤ x.graph.induced.modularWidth / 1 + 2 := by
    intro x
    dsimp only [ν]
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le,
        connectedBool_eq_true_iff, complGraph_connected_iff] at h
      have hle := (maxModReps_spec x.graph h.1.1 h.2 h.1.2).2.2.2
      omega
    · omega
  have hB : DecidableInExpTime {p : MESPInstance × ℕ | modularWidthCandBool p.1 p.2 = true}
      (encPair encMESPInstance encNat) (fun _ => 0) 0 :=
    .of_computableInPolyTime computableInPolyTime_modularWidthCandBool (fun _ => Iff.rfl)
  have hfA : ∀ x : MESPInstance, x ∈ MESP ↔
      ∃ r < 2 ^ ν x, (x, r) ∈ {p : MESPInstance × ℕ | modularWidthCandBool p.1 p.2 = true} := by
    intro x
    change x ∈ MESP ↔ ∃ r < 2 ^ ν x, modularWidthCandBool x r = true
    dsimp only [ν]
    split_ifs with h
    · exact modularWidthCandBool_correct x
    · rw [modularWidthCandBool_correct x]
      constructor
      · rintro ⟨r, _, hr⟩
        refine ⟨0, by decide, ?_⟩
        unfold modularWidthCandBool at hr ⊢
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h
        by_cases hc : connectedBool x.graph = true
        · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          by_cases hn1 : x.graph.distinctVertices.length ≤ 1
          · simp [hn1]
          · simp only [decide_eq_false hn1, Bool.false_eq_true, ↓reduceIte] at hr ⊢
            by_cases hk0 : x.target = 0
            · simpa [hk0] using hr
            · simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte] at hr ⊢
              have hnc : connectedBool (complGraph x.graph) = false :=
                Bool.eq_false_iff.mpr fun hc2 => h ⟨⟨hc, by omega⟩, hc2⟩
              simp [hnc]
        · simp [hc] at hr
      · rintro ⟨r, hr0, htr⟩
        exact ⟨r, lt_of_lt_of_le hr0 (Nat.one_le_two_pow), htr⟩
  simpa using hB.of_exhaustiveSearch ComputableInPolyTime.id' hν_poly hfA
    (c := 0) (fun _ _ => Nat.zero_le _) (M := 1) (K := 2) hν_le le_rfl

/-- **Theorem (`main.tex:421–423`) — Modular-Width FPT**: `MESP` is fixed-parameter tractable
parameterized by `SimpleGraph.modularWidth` (`Cslib.Complexity.FPT`). -/
theorem MESP_modularWidth_mem_FPT :
    MESP ∈ FPT encMESPInstance (fun x => x.graph.induced.modularWidth) :=
  MESP_decidableInExpTime_modularWidth.mem_FPT

end Papers.arxiv_2008_07898
