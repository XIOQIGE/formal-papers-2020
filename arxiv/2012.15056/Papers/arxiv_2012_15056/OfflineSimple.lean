module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarsho Sannyasi, "Improved Approximation
   Algorithms for Weighted Edge Coloring of Graphs", arXiv:2012.15056,
   https://arxiv.org/abs/2012.15056. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15056.CycleBounds
public import Papers.arxiv_2012_15056.OfflineSimpleForest

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# Offline Weighted Edge Coloring of Simple Graphs with Bounded Cycle Multiplicity (Section 4.1)

This module formalizes the cycle-graph results of Section 4.1 (*Simple graph with edge disjoint
cycles*, `main.tex:319-333`) of Debarsho Sannyasi, *"Improved Approximation Algorithms for Weighted
Edge Coloring of Graphs"* (`arXiv:2012.15056`):

- **Bounded cycle multiplicity per edge** (`theorem_offline_simple_cycles_per_edge`,
  `main.tex:332`): any finite simple graph in which every edge belongs to at most `y` simple cycles
  and every vertex packs into `m` unit bins admits a proper weighted coloring using at most `m + y`
  colors.
- **Theorem 2 — Edge-disjoint cycles** (`theorem_offline_simple_edgeDisjointCycles`,
  `main.tex:320-322`): specializing `y = 1`, any finite simple graph with edge-disjoint cycles
  admits a proper weighted coloring using at most `m + 1` colors.
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

universe u

private abbrev CycleExtendHyp (m y n : ℕ) : Prop :=
  ∀ k < n, ∀ {V : Type u} [Fintype V], Fintype.card V = k →
    ∀ {G : SimpleGraph V} [DecidableRel G.Adj], G.Connected → HasMaxCyclesPerEdge G y →
    ∀ {w : Sym2 V → ℝ}, (∀ e ∈ G.edgeSet, IsUnitWeight (w e)) →
    HasSimpleVertexBinBound G w m →
    ∀ (r : V) (pre : Sym2 V → ℕ),
      (∀ e ∈ G.incidenceFinset r, pre e < m + y) →
      (∀ c : ℕ, ∑ e ∈ (G.incidenceFinset r).filter (fun e ↦ pre e = c), w e ≤ 1) →
      ∃ col : Sym2 V → ℕ,
        (∀ e ∈ G.incidenceFinset r, col e = pre e) ∧
        IsProperSimpleWeightedColoring G w col ∧
        ∀ e ∈ G.edgeSet, col e < m + y

private theorem pre_lt_induce {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    {r : S} {pre : Sym2 V → ℕ} {K : ℕ}
    (hpre_lt : ∀ e ∈ G.incidenceFinset r.1, pre e < K) :
    ∀ e ∈ (G.induce S).incidenceFinset r, pre (Sym2.map Subtype.val e) < K := by
  intro e he
  rcases (G.induce S).mem_incidenceFinset.1 he with ⟨heE, hre⟩
  apply hpre_lt
  refine G.mem_incidenceFinset.2 ⟨?_, Sym2.mem_map.2 ⟨r, hre, rfl⟩⟩
  induction e using Sym2.ind with | _ a b => exact heE

private theorem pre_prop_induce {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, IsUnitWeight (w e))
    {r : S} {pre : Sym2 V → ℕ}
    (hpre_prop : ∀ c : ℕ, ∑ e ∈ (G.incidenceFinset r.1).filter (fun e ↦ pre e = c), w e ≤ 1) :
    ∀ c : ℕ, ∑ e ∈ ((G.induce S).incidenceFinset r).filter
      (fun e ↦ pre (Sym2.map Subtype.val e) = c), w (Sym2.map Subtype.val e) ≤ 1 := by
  classical
  intro c
  have hsub : (((G.induce S).incidenceFinset r).filter
        (fun e ↦ pre (Sym2.map Subtype.val e) = c)).image (Sym2.map Subtype.val) ⊆
      (G.incidenceFinset r.1).filter (fun e ↦ pre e = c) := by
    intro e' he'
    rcases Finset.mem_image.1 he' with ⟨e, he, rfl⟩
    rcases Finset.mem_filter.1 he with ⟨heI, hpe⟩
    rcases (G.induce S).mem_incidenceFinset.1 heI with ⟨heE, hre⟩
    refine Finset.mem_filter.2 ⟨G.mem_incidenceFinset.2 ⟨?_,
      Sym2.mem_map.2 ⟨r, hre, rfl⟩⟩, hpe⟩
    induction e using Sym2.ind with | _ a b => exact heE
  rw [← Finset.sum_image (fun a _ b _ hab ↦ Sym2.map.injective Subtype.val_injective hab)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' he' _ ↦
    (hw e' (G.mem_incidenceFinset.1 (Finset.mem_filter.1 he').1).1).nonneg).trans (hpre_prop c)

private theorem card_subtype_lt_of_exists_notMem {V : Type u} [Fintype V]
    {S : Set V} [Fintype S] {x : V} (hx : x ∉ S) :
    Fintype.card S < Fintype.card V := by
  have : DecidableEq V := Classical.decEq V
  have hsub : Finset.univ.image (Subtype.val : S → V) ⊆ Finset.univ.erase x := by
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨⟨v', hv'⟩, _, rfl⟩
    exact Finset.mem_erase.2 ⟨fun h ↦ hx (h ▸ hv'), Finset.mem_univ _⟩
  have h1 : Fintype.card S ≤ Fintype.card V - 1 := by
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem (Finset.mem_univ x)] at hcard_le
    simpa [Finset.card_univ] using hcard_le
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  omega

private lemma sum_filter_le_of_agree {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {col pre : Sym2 V → ℕ} {v : V} {c : ℕ}
    (hagree : ∀ e ∈ G.incidenceFinset v, col e = pre e)
    (hpre : ∑ e ∈ (G.incidenceFinset v).filter (fun e ↦ pre e = c), w e ≤ 1) :
    ∑ e ∈ (G.incidenceFinset v).filter (fun e ↦ col e = c), w e ≤ 1 := by
  have hfilt : (G.incidenceFinset v).filter (fun e ↦ col e = c) =
      (G.incidenceFinset v).filter (fun e ↦ pre e = c) := by
    ext e; simp only [Finset.mem_filter]
    exact and_congr_right fun he ↦ by rw [hagree e he]
  rw [hfilt]; exact hpre

/-- **Case A**: root `r` is a cut vertex; decompose `G - r` into components `C` and glue
`C ∪ {r}`. -/
private theorem cycles_extend_cutVertex {m y n : ℕ} (ih : CycleExtendHyp.{u} m y n)
    {V : Type u} [Fintype V] (hcard : Fintype.card V = n)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hy_G : HasMaxCyclesPerEdge G y)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, IsUnitWeight (w e))
    (hm : HasSimpleVertexBinBound G w m) {r : V} (hcut : G.IsCutVertex r)
    {pre : Sym2 V → ℕ}
    (hpre_lt : ∀ e ∈ G.incidenceFinset r, pre e < m + y)
    (hpre_prop : ∀ c : ℕ, ∑ e ∈ (G.incidenceFinset r).filter (fun e ↦ pre e = c), w e ≤ 1) :
    ∃ col : Sym2 V → ℕ,
      (∀ e ∈ G.incidenceFinset r, col e = pre e) ∧
      IsProperSimpleWeightedColoring G w col ∧
      ∀ e ∈ G.edgeSet, col e < m + y := by
  classical
  let V' : Set V := {v : V | v ≠ r}
  let G' : SimpleGraph V' := G.induce V'
  rcases SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.1 hcut with
    ⟨a, b, har, hbr, _, hsep⟩
  have hne_comp : G'.connectedComponentMk ⟨a, har⟩ ≠ G'.connectedComponentMk ⟨b, hbr⟩ := by
    intro heq
    rcases SimpleGraph.ConnectedComponent.exact heq with ⟨p⟩
    have hr_mem : r ∈ (p.map (SimpleGraph.Embedding.induce V').toHom).support :=
      hsep (p.map (SimpleGraph.Embedding.induce V').toHom)
    have hr_map : r ∈ p.support.map Subtype.val := by
      have hmap := SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce V').toHom p
      exact hmap ▸ hr_mem
    rcases List.mem_map.1 hr_map with ⟨⟨z, hz⟩, _, hzr⟩
    exact hz hzr
  have hcomp_col : ∀ C : G'.ConnectedComponent,
      let SC : Set V := Subtype.val '' C.supp ∪ {r}
      ∃ col : Sym2 V → ℕ,
        (∀ e ∈ (G.induce SC).edgeSet, (⟨r, Or.inr rfl⟩ : SC) ∈ e →
          col (Sym2.map Subtype.val e) = pre (Sym2.map Subtype.val e)) ∧
        IsProperSimpleWeightedColoring (G.induce SC)
          (fun e ↦ w (Sym2.map Subtype.val e)) (fun e ↦ col (Sym2.map Subtype.val e)) ∧
        ∀ e ∈ (G.induce SC).edgeSet, col (Sym2.map Subtype.val e) < m + y := by
    intro C SC
    have hex_out : ∃ x : V, x ∉ SC := by
      by_cases haC : G'.connectedComponentMk ⟨a, har⟩ = C
      · refine ⟨b, ?_⟩
        rintro (⟨⟨z, hzr⟩, hzC, rfl⟩ | hbr')
        · exact hne_comp (haC.trans hzC.symm)
        · exact hbr hbr'
      · refine ⟨a, ?_⟩
        rintro (⟨⟨z, hzr⟩, hzC, rfl⟩ | har')
        · exact haC hzC
        · exact har har'
    rcases hex_out with ⟨x_out, hx_out⟩
    have hcard_lt : Fintype.card SC < n := hcard ▸ card_subtype_lt_of_exists_notMem hx_out
    have hSC_conn : (G.induce SC).Connected := by
      have : Nonempty SC := ⟨⟨r, Or.inr rfl⟩⟩
      have hto_r : ∀ x : SC, (G.induce SC).Reachable x ⟨r, Or.inr rfl⟩ := by
        intro x
        rcases x with ⟨v, hv⟩
        rcases hv with ⟨⟨v', hv'r⟩, hv'C, rfl⟩ | rfl
        · rcases (hconn v' r).exists_isPath with ⟨p, hp⟩
          have hp_SC : ∀ z ∈ p.support, z ∈ SC := by
            intro z hz
            by_cases hzr : z = r
            · exact Or.inr hzr
            · left
              refine ⟨⟨z, hzr⟩, ?_, rfl⟩
              have hnot_r : ∀ t ∈ (p.takeUntil z hz).support, t ≠ r := by
                intro t ht htr
                subst htr
                have hspec := SimpleGraph.Walk.take_spec p hz
                have hdrop_ne : (p.dropUntil z hz).length ≠ 0 := fun h0 ↦
                  hzr (SimpleGraph.Walk.eq_of_length_eq_zero h0)
                have hlast_in_drop : t ∈ (p.dropUntil z hz).support.tail := by
                  cases hd : p.dropUntil z hz with
                  | nil => exact absurd (congrArg SimpleGraph.Walk.length hd) hdrop_ne
                  | cons _ tl =>
                    rw [SimpleGraph.Walk.support_cons, List.tail_cons]
                    exact SimpleGraph.Walk.end_mem_support tl
                have hsup_eq : p.support =
                    (p.takeUntil z hz).support ++ (p.dropUntil z hz).support.tail := by
                  have h1 := congrArg SimpleGraph.Walk.support hspec
                  rw [SimpleGraph.Walk.support_append] at h1
                  exact h1.symm
                have hnod := hp.support_nodup
                rw [hsup_eq, List.nodup_append] at hnod
                exact hnod.2.2 t ht t hlast_in_drop rfl
              have hreach : G'.Reachable ⟨v', hv'r⟩ ⟨z, hzr⟩ :=
                ⟨(p.takeUntil z hz).induce V' hnot_r⟩
              change G'.connectedComponentMk ⟨z, hzr⟩ = C
              rw [← SimpleGraph.ConnectedComponent.sound hreach]
              exact hv'C
          exact ⟨p.induce SC hp_SC⟩
        · exact SimpleGraph.Reachable.refl _
      exact ⟨fun a b ↦ (hto_r a).trans (hto_r b).symm⟩
    have hSC_w : ∀ e ∈ (G.induce SC).edgeSet, IsUnitWeight (w (Sym2.map Subtype.val e)) := by
      intro e he; induction e using Sym2.ind with | _ x y => exact hw _ he
    rcases ih (Fintype.card SC) hcard_lt rfl hSC_conn (hy_G.induce SC) hSC_w
        (hasSimpleVertexBinBound_induce hw hm SC)
        ⟨r, Or.inr rfl⟩ (fun e ↦ pre (Sym2.map Subtype.val e))
        (pre_lt_induce hpre_lt) (pre_prop_induce hw hpre_prop) with
      ⟨col₀, hcol₀_r, hcol₀_prop, hcol₀_lt⟩
    let lift : Sym2 V → ℕ := fun e ↦
      if h : ∃ e' : Sym2 SC, Sym2.map Subtype.val e' = e then col₀ h.choose else 0
    have hlift : ∀ e' : Sym2 SC, lift (Sym2.map Subtype.val e') = col₀ e' := fun e' ↦ by
      have hex : ∃ e₁ : Sym2 SC, Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e' := ⟨e', rfl⟩
      simp only [lift, dite_eq_left hex]
      rw [Sym2.map.injective Subtype.val_injective hex.choose_spec]
    refine ⟨lift, fun e he hre ↦ by
        rw [hlift e]
        exact hcol₀_r e ((G.induce SC).mem_incidenceFinset.2 ⟨he, hre⟩), ?_,
      fun e he ↦ by rw [hlift e]; exact hcol₀_lt e he⟩
    have hfun : (fun e : Sym2 SC ↦ lift (Sym2.map Subtype.val e)) = col₀ := funext hlift
    rw [hfun]
    exact hcol₀_prop
  choose colC hcolC_r hcolC_prop hcolC_lt using hcomp_col
  let col : Sym2 V → ℕ := fun e ↦
    if r ∈ e then pre e
    else if h : ∃ x : V', x.1 ∈ e then colC (G'.connectedComponentMk h.choose) e else 0
  have hcol_r : ∀ e ∈ G.incidenceFinset r, col e = pre e := fun e he ↦ by
    simp [col, (G.mem_incidenceFinset.1 he).2]
  have hcol_SC : ∀ (C : G'.ConnectedComponent)
      (e' : Sym2 (Subtype.val '' C.supp ∪ {r} : Set V)),
      e' ∈ (G.induce (Subtype.val '' C.supp ∪ {r} : Set V)).edgeSet →
      col (Sym2.map Subtype.val e') = colC C (Sym2.map Subtype.val e') := by
    intro C e' he'
    by_cases hr_e : r ∈ Sym2.map Subtype.val e'
    · simp only [col, hr_e, ↓reduceIte]
      have hre' : (⟨r, Or.inr rfl⟩ : (Subtype.val '' C.supp ∪ {r} : Set V)) ∈ e' := by
        rcases Sym2.mem_map.1 hr_e with ⟨z, hz, hzr⟩
        have : z = ⟨r, Or.inr rfl⟩ := Subtype.ext hzr
        exact this ▸ hz
      exact (hcolC_r C e' he' hre').symm
    · induction e' using Sym2.ind with
      | _ a b =>
        have har : a.1 ≠ r := fun h ↦ hr_e (by simp [h])
        have hbr : b.1 ≠ r := fun h ↦ hr_e (by simp [h])
        have haC : G'.connectedComponentMk ⟨a.1, har⟩ = C := by
          rcases a.2 with ⟨⟨z, hzr⟩, hzC, hza⟩ | hbad
          · exact (Subtype.ext hza : (⟨z, hzr⟩ : V') = ⟨a.1, har⟩) ▸ hzC
          · exact absurd hbad har
        have hbC : G'.connectedComponentMk ⟨b.1, hbr⟩ = C := by
          rcases b.2 with ⟨⟨z, hzr⟩, hzC, hzb⟩ | hbad
          · exact (Subtype.ext hzb : (⟨z, hzr⟩ : V') = ⟨b.1, hbr⟩) ▸ hzC
          · exact absurd hbad hbr
        have hex : ∃ z : V', z.1 ∈ Sym2.map Subtype.val s(a, b) :=
          ⟨⟨a.1, har⟩, Sym2.mem_mk_left a.1 b.1⟩
        simp only [col, hr_e, ↓reduceIte, dite_eq_left hex]
        have hmem : hex.choose.1 ∈ s(a.1, b.1) := hex.choose_spec
        rw [Sym2.mem_iff] at hmem
        have hCeq : G'.connectedComponentMk hex.choose = C := by
          rcases hmem with h | h
          · rw [show hex.choose = ⟨a.1, har⟩ from Subtype.ext h]; exact haC
          · rw [show hex.choose = ⟨b.1, hbr⟩ from Subtype.ext h]; exact hbC
        rw [hCeq]
  refine ⟨col, hcol_r, ?_, ?_⟩
  · rw [isProperSimpleWeightedColoring_iff]
    intro v c
    by_cases hvr : v = r
    · subst hvr
      exact sum_filter_le_of_agree hcol_r (hpre_prop c)
    · let C : G'.ConnectedComponent := G'.connectedComponentMk ⟨v, hvr⟩
      let SC : Set V := Subtype.val '' C.supp ∪ {r}
      have hvSC : v ∈ SC := Or.inl ⟨⟨v, hvr⟩, rfl, rfl⟩
      have hfilt : (G.incidenceFinset v).filter (fun e ↦ col e = c) =
          (((G.induce SC).incidenceFinset ⟨v, hvSC⟩).filter
            (fun e' ↦ colC C (Sym2.map Subtype.val e') = c)).image (Sym2.map Subtype.val) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, G.mem_incidenceFinset,
          (G.induce SC).mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨heG, hve⟩, hce⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hadj_ab : G.Adj a b := G.mem_edgeSet.1 heG
            have haSC : a ∈ SC := by
              by_cases har : a = r
              · exact Or.inr har
              · left
                rw [Sym2.mem_iff] at hve
                rcases hve with hva | hvb
                · refine ⟨⟨a, har⟩, ?_, rfl⟩
                  change G'.connectedComponentMk ⟨a, har⟩ = G'.connectedComponentMk ⟨v, hvr⟩
                  rw [show (⟨a, har⟩ : V') = ⟨v, hvr⟩ from Subtype.ext hva.symm]
                · have hadj' : G'.Adj ⟨a, har⟩ ⟨v, hvr⟩ := hvb ▸ hadj_ab
                  exact ⟨⟨a, har⟩, SimpleGraph.ConnectedComponent.sound hadj'.reachable, rfl⟩
            have hbSC : b ∈ SC := by
              by_cases hbr : b = r
              · exact Or.inr hbr
              · left
                rw [Sym2.mem_iff] at hve
                rcases hve with hva | hvb
                · have hadj' : G'.Adj ⟨b, hbr⟩ ⟨v, hvr⟩ := hva ▸ hadj_ab.symm
                  exact ⟨⟨b, hbr⟩, SimpleGraph.ConnectedComponent.sound hadj'.reachable, rfl⟩
                · refine ⟨⟨b, hbr⟩, ?_, rfl⟩
                  change G'.connectedComponentMk ⟨b, hbr⟩ = G'.connectedComponentMk ⟨v, hvr⟩
                  rw [show (⟨b, hbr⟩ : V') = ⟨v, hvr⟩ from Subtype.ext hvb.symm]
            refine ⟨s(⟨a, haSC⟩, ⟨b, hbSC⟩), ⟨⟨hadj_ab, ?_⟩, ?_⟩, rfl⟩
            · rw [Sym2.mem_iff] at hve ⊢
              rcases hve with hva | hvb
              · exact Or.inl (Subtype.ext hva)
              · exact Or.inr (Subtype.ext hvb)
            · rw [← hcol_SC C s(⟨a, haSC⟩, ⟨b, hbSC⟩) hadj_ab]
              exact hce
        · rintro ⟨e', ⟨⟨he', hve'⟩, hce'⟩, rfl⟩
          refine ⟨⟨?_, Sym2.mem_map.2 ⟨⟨v, hvSC⟩, hve', rfl⟩⟩,
            by rw [hcol_SC C e' he']; exact hce'⟩
          induction e' using Sym2.ind with | _ x y => exact he'
      rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ Sym2.map.injective Subtype.val_injective hab)]
      exact (isProperSimpleWeightedColoring_iff _ _ _).1 (hcolC_prop C) ⟨v, hvSC⟩ c
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hxr : x = r
      · subst hxr
        have hinc : s(x, y) ∈ G.incidenceFinset x :=
          G.mem_incidenceFinset.2 ⟨he, Sym2.mem_mk_left x y⟩
        rw [hcol_r _ hinc]
        exact hpre_lt _ hinc
      · let C := G'.connectedComponentMk ⟨x, hxr⟩
        let SC : Set V := Subtype.val '' C.supp ∪ {r}
        have hxSC : x ∈ SC := Or.inl ⟨⟨x, hxr⟩, rfl, rfl⟩
        have hySC : y ∈ SC := by
          by_cases hyr : y = r
          · exact Or.inr hyr
          · have hadj' : G'.Adj ⟨y, hyr⟩ ⟨x, hxr⟩ := he.symm
            exact Or.inl ⟨⟨y, hyr⟩, SimpleGraph.ConnectedComponent.sound hadj'.reachable, rfl⟩
        have h := hcolC_lt C s(⟨x, hxSC⟩, ⟨y, hySC⟩) he
        rw [← hcol_SC C s(⟨x, hxSC⟩, ⟨y, hySC⟩) he] at h
        exact h

/-- **Subcase B1**: root `r` is not a cut vertex and has unique neighbor `u`
(bridge block `{r, u}`). -/
private theorem cycles_extend_bridgeBlock {m y n : ℕ} (ih : CycleExtendHyp.{u} m y n)
    {V : Type u} [Fintype V] (hcard : Fintype.card V = n)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hy_G : HasMaxCyclesPerEdge G y)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, IsUnitWeight (w e))
    (hm : HasSimpleVertexBinBound G w m) {r u : V}
    (hcut : ¬ G.IsCutVertex r) (hru : G.Adj r u)
    (hr_uniq_nbr : ∀ x : V, G.Adj r x → x = u)
    {pre : Sym2 V → ℕ}
    (hpre_lt : ∀ e ∈ G.incidenceFinset r, pre e < m + y)
    (hpre_prop : ∀ c : ℕ, ∑ e ∈ (G.incidenceFinset r).filter (fun e ↦ pre e = c), w e ≤ 1) :
    ∃ col : Sym2 V → ℕ,
      (∀ e ∈ G.incidenceFinset r, col e = pre e) ∧
      IsProperSimpleWeightedColoring G w col ∧
      ∀ e ∈ G.edgeSet, col e < m + y := by
  classical
  let V' : Set V := {v : V | v ≠ r}
  let G' : SimpleGraph V' := G.induce V'
  have hG'_conn : G'.Connected := by
    have : Nonempty V' := ⟨⟨u, hru.ne'⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    rcases (hconn a.1 b.1).exists_walk_notMem_support_of_not_isCutVertex hcut a.2 b.2 with ⟨p, hp⟩
    exact ⟨p.induce V' fun z hz hzr ↦ hp (hzr ▸ hz)⟩
  have hcard_lt : Fintype.card V' < n :=
    hcard ▸ card_subtype_lt_of_exists_notMem (show r ∉ V' from fun h ↦ h rfl)
  have hru_inc_r : s(r, u) ∈ G.incidenceFinset r :=
    G.mem_incidenceFinset.2 ⟨hru, Sym2.mem_mk_left r u⟩
  have hru_inc_u : s(r, u) ∈ G.incidenceFinset u :=
    G.mem_incidenceFinset.2 ⟨hru, Sym2.mem_mk_right r u⟩
  rcases extend_vertex_packing (S := {s(r, u)})
      (Finset.singleton_subset_iff.2 hru_inc_u)
      (fun e he ↦ hw e (G.mem_incidenceFinset.1 he).1)
      ((hasSimpleVertexBinBound_iff G w).1 hm u)
      (pre := pre) (fun e he ↦ by rw [Finset.mem_singleton.1 he]; exact hpre_lt _ hru_inc_r)
      (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _)
      (by simp) (by intro _; simp) with
    ⟨col_u, hcol_u_s, hcol_u_lt, hcol_u_prop⟩
  have hcol_u_ru : col_u s(r, u) = pre s(r, u) := hcol_u_s _ (Finset.mem_singleton_self _)
  have hG'_w : ∀ e ∈ G'.edgeSet, IsUnitWeight (w (Sym2.map Subtype.val e)) := by
    intro e he; induction e using Sym2.ind with | _ a b => exact hw _ he
  rcases ih (Fintype.card V') hcard_lt rfl hG'_conn (hy_G.induce V') hG'_w
      (hasSimpleVertexBinBound_induce hw hm V') ⟨u, hru.ne'⟩
      (fun e ↦ col_u (Sym2.map Subtype.val e))
      (pre_lt_induce hcol_u_lt) (pre_prop_induce hw hcol_u_prop) with
    ⟨col', hcol'_u, hcol'_prop, hcol'_lt⟩
  let col : Sym2 V → ℕ := fun e ↦
    if r ∈ e then pre e
    else if h : ∃ e' : Sym2 V', Sym2.map Subtype.val e' = e then col' h.choose else 0
  have hcol_r : ∀ e ∈ G.incidenceFinset r, col e = pre e := fun e he ↦ by
    simp [col, (G.mem_incidenceFinset.1 he).2]
  have hcol_V' : ∀ e' : Sym2 V', col (Sym2.map Subtype.val e') = col' e' := fun e' ↦ by
    have hr_not : r ∉ Sym2.map Subtype.val e' := by
      induction e' using Sym2.ind with
      | _ a b =>
        change r ∉ s(a.1, b.1)
        rw [Sym2.mem_iff]
        rintro (h | h)
        · exact a.2 h.symm
        · exact b.2 h.symm
    have hex : ∃ e₁ : Sym2 V', Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e' := ⟨e', rfl⟩
    simp only [col, hr_not, ↓reduceIte, dite_eq_left hex]
    rw [Sym2.map.injective Subtype.val_injective hex.choose_spec]
  refine ⟨col, hcol_r, ?_, ?_⟩
  · rw [isProperSimpleWeightedColoring_iff]
    intro v c
    by_cases hvr : v = r
    · subst hvr
      exact sum_filter_le_of_agree hcol_r (hpre_prop c)
    · by_cases hvu : v = u
      · subst hvu
        have hagree : ∀ e ∈ G.incidenceFinset v, col e = col_u e := by
          intro e he
          by_cases hre : r ∈ e
          · have hru_e : e = s(r, v) := by
              rcases G.mem_incidenceFinset.1 he with ⟨_, hve⟩
              induction e using Sym2.ind with
              | _ x y =>
                rw [Sym2.mem_iff] at hre hve
                rcases hre with rfl | rfl <;> rcases hve with rfl | rfl
                · exact absurd rfl hvr
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl hvr
            rw [hru_e, hcol_r _ hru_inc_r, hcol_u_ru]
          · rcases G.mem_incidenceFinset.1 he with ⟨heG, hve⟩
            induction e using Sym2.ind with
            | _ x y =>
              have hxr : x ≠ r := fun h ↦ hre (h ▸ Sym2.mem_mk_left x y)
              have hyr : y ≠ r := fun h ↦ hre (h ▸ Sym2.mem_mk_right x y)
              have hinc' : s(⟨x, hxr⟩, ⟨y, hyr⟩) ∈ G'.incidenceFinset ⟨v, hvr⟩ := by
                refine G'.mem_incidenceFinset.2 ⟨G.mem_edgeSet.1 heG, ?_⟩
                rw [Sym2.mem_iff] at hve ⊢
                rcases hve with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
              exact (hcol_V' s(⟨x, hxr⟩, ⟨y, hyr⟩)).trans (hcol'_u _ hinc')
        exact sum_filter_le_of_agree hagree (hcol_u_prop c)
      · have hnot_rv : ¬ G.Adj r v := fun hrv ↦ hvu (hr_uniq_nbr v hrv)
        have hfilt : (G.incidenceFinset v).filter (fun e ↦ col e = c) =
            ((G'.incidenceFinset ⟨v, hvr⟩).filter (fun e' ↦ col' e' = c)).image
              (Sym2.map Subtype.val) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_image, G.mem_incidenceFinset,
            G'.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨heG, hve⟩, hce⟩
            induction e using Sym2.ind with
            | _ x y =>
              have hadj_xy : G.Adj x y := G.mem_edgeSet.1 heG
              have hxr : x ≠ r := by
                intro h; subst h
                rw [Sym2.mem_iff] at hve
                rcases hve with rfl | rfl
                · exact hvr rfl
                · exact hnot_rv hadj_xy
              have hyr : y ≠ r := by
                intro h; subst h
                rw [Sym2.mem_iff] at hve
                rcases hve with rfl | rfl
                · exact hnot_rv hadj_xy.symm
                · exact hvr rfl
              refine ⟨s(⟨x, hxr⟩, ⟨y, hyr⟩), ⟨⟨hadj_xy, ?_⟩, ?_⟩, rfl⟩
              · rw [Sym2.mem_iff] at hve ⊢
                rcases hve with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rw [← hcol_V' s(⟨x, hxr⟩, ⟨y, hyr⟩)]
                exact hce
          · rintro ⟨e', ⟨⟨he', hve'⟩, hce'⟩, rfl⟩
            refine ⟨⟨?_, Sym2.mem_map.2 ⟨⟨v, hvr⟩, hve', rfl⟩⟩,
              by rw [hcol_V' e']; exact hce'⟩
            induction e' using Sym2.ind with | _ a b => exact he'
        rw [hfilt, Finset.sum_image
          (fun a _ b _ hab ↦ Sym2.map.injective Subtype.val_injective hab)]
        exact (isProperSimpleWeightedColoring_iff _ _ _).1 hcol'_prop ⟨v, hvr⟩ c
  · intro e he
    by_cases hre : r ∈ e
    · have hinc : e ∈ G.incidenceFinset r := G.mem_incidenceFinset.2 ⟨he, hre⟩
      rw [hcol_r e hinc]
      exact hpre_lt e hinc
    · induction e using Sym2.ind with
      | _ x y =>
        have hxr : x ≠ r := fun h ↦ hre (h ▸ Sym2.mem_mk_left x y)
        have hyr : y ≠ r := fun h ↦ hre (h ▸ Sym2.mem_mk_right x y)
        have h := hcol'_lt s((⟨x, hxr⟩ : V'), (⟨y, hyr⟩ : V')) he
        rw [show s(x, y) = Sym2.map Subtype.val s((⟨x, hxr⟩ : V'), (⟨y, hyr⟩ : V')) from rfl,
          hcol_V']
        exact h

/-- **Subcase B2**: root `r` lies in a unique block `B` with `|B| ≥ 3` (2-vertex-connected). -/
private theorem cycles_extend_twoConnBlock {m y n : ℕ} (hm2 : 2 ≤ m)
    (ih : CycleExtendHyp.{u} m y n)
    {V : Type u} [Fintype V] (hcard : Fintype.card V = n)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hy_G : HasMaxCyclesPerEdge G y)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, IsUnitWeight (w e))
    (hm : HasSimpleVertexBinBound G w m) {r : V} {B : Set V}
    (hB : G.IsBlock B) (hrB : r ∈ B) (hB3 : 3 ≤ B.encard)
    (hB_contains_r_nbrs : ∀ u : V, G.Adj r u → u ∈ B)
    {pre : Sym2 V → ℕ}
    (hpre_lt : ∀ e ∈ G.incidenceFinset r, pre e < m + y)
    (hpre_prop : ∀ c : ℕ, ∑ e ∈ (G.incidenceFinset r).filter (fun e ↦ pre e = c), w e ≤ 1) :
    ∃ col : Sym2 V → ℕ,
      (∀ e ∈ G.incidenceFinset r, col e = pre e) ∧
      IsProperSimpleWeightedColoring G w col ∧
      ∀ e ∈ G.edgeSet, col e < m + y := by
  classical
  have hB2conn : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two hB3
  have hB_hy : HasMaxCyclesPerEdge (G.induce B) y := hy_G.induce B
  rcases block_extend_coloring hB2conn hB_hy (by omega : y + 2 ≤ m + y) ⟨r, hrB⟩
      (fun e ↦ pre (Sym2.map Subtype.val e)) (pre_lt_induce hpre_lt) with
    ⟨colB, hcolB_r, hcolB_lt, hcolB_inj⟩
  let Gdel : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ ¬ (x ∈ B ∧ y ∈ B)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hy, hx⟩ ↦ h.2 ⟨hx, hy⟩⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  have hGdel_le : Gdel ≤ G := fun _ _ h ↦ h.1
  have hGdel_uniqB : ∀ {u₁ u₂ : V}, u₁ ∈ B → u₂ ∈ B → Gdel.Reachable u₁ u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ hreach
    by_contra hne
    rcases hreach.exists_isPath with ⟨p, hp⟩
    let pG : G.Walk u₁ u₂ := p.map (SimpleGraph.Hom.ofLE hGdel_le)
    have hpG : pG.IsPath := hp.map Function.injective_id
    have hconn_U : (G.induce (B ∪ {z : V | z ∈ pG.support})).Connected := by
      have : Nonempty (B ∪ {z : V | z ∈ pG.support} : Set V) := ⟨⟨u₁, Or.inl hu₁⟩⟩
      have hto_u₁ : ∀ z : (B ∪ {z : V | z ∈ pG.support} : Set V),
          (G.induce (B ∪ {z : V | z ∈ pG.support})).Reachable z ⟨u₁, Or.inl hu₁⟩ := by
        intro z
        rcases z with ⟨v, hvB | hvp⟩
        · rcases hB.connected ⟨v, hvB⟩ ⟨u₁, hu₁⟩ with ⟨q⟩
          exact ⟨(q.map (SimpleGraph.Embedding.induce B).toHom).induce _
            fun x hx ↦ Or.inl (by
              have hmap := SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce B).toHom q
              rw [hmap, List.mem_map] at hx
              rcases hx with ⟨⟨x', hx'⟩, _, hxx⟩
              exact hxx ▸ hx')⟩
        · exact ⟨(pG.takeUntil v hvp).reverse.induce _ fun x hx ↦
            Or.inr (SimpleGraph.Walk.support_takeUntil_subset_support pG hvp
              (by simpa [SimpleGraph.Walk.support_reverse] using hx))⟩
      exact ⟨fun a b ↦ (hto_u₁ a).trans (hto_u₁ b).symm⟩
    have hnocut_U := hpG.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex
      hu₁ hu₂
    have hBeq := hB.eq_of_subset hconn_U hnocut_U Set.subset_union_left
    cases p with
    | nil => exact hne rfl
    | @cons _ w _ hadj _ =>
      have hw_notB : w ∉ B := fun hwB ↦ hadj.2 ⟨hu₁, hwB⟩
      have hw_in : w ∈ B ∪ {z : V | z ∈ pG.support} := Or.inr (by
        change w ∈ (SimpleGraph.Walk.cons hadj _ |>.map _).support
        simp [SimpleGraph.Walk.support_cons])
      rw [← hBeq] at hw_in
      exact hw_notB hw_in
  have hGdel_hitsB : ∀ v : V, ∃ u : B, Gdel.Reachable v u.1 := by
    intro v
    rcases (hconn v r).exists_isPath with ⟨p, _⟩
    have hstep : ∀ {x z : V} (q : G.Walk x z), z = r → ∃ u : B, Gdel.Reachable x u.1 := by
      intro x z q
      induction q with
      | @nil x' =>
        intro hz
        exact ⟨⟨r, hrB⟩, hz ▸ SimpleGraph.Reachable.refl x'⟩
      | @cons x₁ x₂ _ hadj _ ih_w =>
        intro hz
        by_cases hx₁B : x₁ ∈ B
        · exact ⟨⟨x₁, hx₁B⟩, SimpleGraph.Reachable.refl x₁⟩
        · rcases ih_w hz with ⟨u, hreach⟩
          have hadj_del : Gdel.Adj x₁ x₂ := ⟨hadj, fun h ↦ hx₁B h.1⟩
          exact ⟨u, hadj_del.reachable.trans hreach⟩
    exact hstep p rfl
  have hbranch : ∀ u : B, u.1 ≠ r →
      let Cu : Set V := {v : V | Gdel.Reachable v u.1}
      ∃ col : Sym2 V → ℕ,
        (∀ c : ℕ, ∑ e ∈ (G.incidenceFinset u.1).filter
          (fun e ↦ (if hB' : ∃ e' : Sym2 B, Sym2.map Subtype.val e' = e then
            colB hB'.choose else col e) = c), w e ≤ 1) ∧
        IsProperSimpleWeightedColoring (G.induce Cu)
          (fun e ↦ w (Sym2.map Subtype.val e)) (fun e ↦ col (Sym2.map Subtype.val e)) ∧
        ∀ e ∈ (G.induce Cu).edgeSet, col (Sym2.map Subtype.val e) < m + y := by
    intro u hur Cu
    have hr_not_Cu : r ∉ Cu := fun hreach ↦ hur (hGdel_uniqB hrB u.2 hreach).symm
    have hcard_lt : Fintype.card Cu < n := hcard ▸ card_subtype_lt_of_exists_notMem hr_not_Cu
    have hCu_conn : (G.induce Cu).Connected := by
      have : Nonempty Cu := ⟨⟨u.1, SimpleGraph.Reachable.refl u.1⟩⟩
      have hto_u : ∀ x : Cu,
          (G.induce Cu).Reachable x ⟨u.1, SimpleGraph.Reachable.refl u.1⟩ := fun x ↦ by
        rcases x.2 with ⟨p⟩
        have hp_Cu : ∀ z ∈ p.support, z ∈ Cu := fun z hz ↦ ⟨p.dropUntil z hz⟩
        exact ⟨(p.map (SimpleGraph.Hom.ofLE hGdel_le)).induce Cu (by
          intro z hz
          have hmap := SimpleGraph.Walk.support_map (SimpleGraph.Hom.ofLE hGdel_le) p
          rw [hmap, List.mem_map] at hz
          rcases hz with ⟨z', hz', rfl⟩
          exact hp_Cu z' hz')⟩
      exact ⟨fun a b ↦ (hto_u a).trans (hto_u b).symm⟩
    let S : Finset (Sym2 V) := ((G.induce B).incidenceFinset u).image (Sym2.map Subtype.val)
    have hS_sub : S ⊆ G.incidenceFinset u.1 := by
      intro e he
      rcases Finset.mem_image.1 he with ⟨e', he', rfl⟩
      rcases (G.induce B).mem_incidenceFinset.1 he' with ⟨heE, hue⟩
      refine G.mem_incidenceFinset.2 ⟨?_, Sym2.mem_map.2 ⟨u, hue, rfl⟩⟩
      induction e' using Sym2.ind with | _ a b => exact heE
    let pre_u : Sym2 V → ℕ := fun e ↦
      if h : ∃ e' : Sym2 B, Sym2.map Subtype.val e' = e then colB h.choose else 0
    have hpre_u_eq : ∀ e' : Sym2 B, pre_u (Sym2.map Subtype.val e') = colB e' := fun e' ↦ by
      have hex : ∃ e₁ : Sym2 B, Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e' := ⟨e', rfl⟩
      simp only [pre_u, dite_eq_left hex]
      rw [Sym2.map.injective Subtype.val_injective hex.choose_spec]
    have hpre_u_lt : ∀ e ∈ S, pre_u e < m + y := fun e he ↦ by
      rcases Finset.mem_image.1 he with ⟨e', he', rfl⟩
      rw [hpre_u_eq e']
      exact hcolB_lt e' ((G.induce B).mem_incidenceFinset.1 he').1
    have hpre_u_inj : Set.InjOn pre_u (S : Set (Sym2 V)) := by
      intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_image.1 he₁ with ⟨e₁', he₁', rfl⟩
      rcases Finset.mem_image.1 he₂ with ⟨e₂', he₂', rfl⟩
      rw [hpre_u_eq e₁', hpre_u_eq e₂'] at heq
      have hne_ur : u ≠ ⟨r, hrB⟩ := fun h ↦ hur (congrArg Subtype.val h)
      exact congrArg (Sym2.map Subtype.val) (hcolB_inj u hne_ur he₁' he₂' heq)
    have hS_card : S.card ≤ y + 1 := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        SimpleGraph.card_incidenceFinset_eq_degree]
      exact degree_le_add_one_of_isVertexConnected_two hB2conn hB_hy u
    rcases extend_vertex_packing hS_sub
        (fun e he ↦ hw e (G.mem_incidenceFinset.1 he).1)
        ((hasSimpleVertexBinBound_iff G w).1 hm u.1)
        hpre_u_lt hpre_u_inj (by intro _; omega) (by intro _; omega) with
      ⟨col_u, hcol_u_S, hcol_u_lt, hcol_u_prop⟩
    have hCu_w : ∀ e ∈ (G.induce Cu).edgeSet,
        IsUnitWeight (w (Sym2.map Subtype.val e)) := by
      intro e he; induction e using Sym2.ind with | _ a b => exact hw _ he
    rcases ih (Fintype.card Cu) hcard_lt rfl hCu_conn (hy_G.induce Cu) hCu_w
        (hasSimpleVertexBinBound_induce hw hm Cu) ⟨u.1, SimpleGraph.Reachable.refl u.1⟩
        (fun e ↦ col_u (Sym2.map Subtype.val e))
        (pre_lt_induce hcol_u_lt) (pre_prop_induce hw hcol_u_prop) with
      ⟨colCu₀, hcolCu_u, hcolCu_prop, hcolCu_lt⟩
    let lift : Sym2 V → ℕ := fun e ↦
      if h : ∃ e' : Sym2 Cu, Sym2.map Subtype.val e' = e then colCu₀ h.choose else 0
    have hlift : ∀ e' : Sym2 Cu, lift (Sym2.map Subtype.val e') = colCu₀ e' := fun e' ↦ by
      have hex : ∃ e₁ : Sym2 Cu, Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e' := ⟨e', rfl⟩
      simp only [lift, dite_eq_left hex]
      rw [Sym2.map.injective Subtype.val_injective hex.choose_spec]
    refine ⟨lift, fun c ↦ ?_, ?_, fun e he ↦ by rw [hlift e]; exact hcolCu_lt e he⟩
    · have hagree : ∀ e ∈ G.incidenceFinset u.1,
          (if hB' : ∃ e' : Sym2 B, Sym2.map Subtype.val e' = e then colB hB'.choose
           else lift e) = col_u e := by
        intro e he
        rcases G.mem_incidenceFinset.1 he with ⟨heG, hue⟩
        by_cases hB' : ∃ e' : Sym2 B, Sym2.map Subtype.val e' = e
        · rw [dite_eq_left hB']
          have he'S : e ∈ S := by
            refine Finset.mem_image.2 ⟨hB'.choose, ?_, hB'.choose_spec⟩
            refine (G.induce B).mem_incidenceFinset.2 ⟨?_, ?_⟩
            · have hspec := hB'.choose_spec
              revert hspec
              induction hB'.choose using Sym2.ind with
              | _ a b =>
                intro hspec
                change G.Adj a.1 b.1
                rw [← hspec] at heG
                exact G.mem_edgeSet.1 heG
            · rcases Sym2.mem_map.1 (hB'.choose_spec.symm ▸ hue) with ⟨z, hz, hzu⟩
              exact (Subtype.ext hzu : z = u) ▸ hz
          rw [hcol_u_S e he'S]
          simp only [pre_u, dite_eq_left hB']
        · rw [dite_eq_right hB']
          induction e using Sym2.ind with
          | _ a b =>
            have hnot_both : ¬ (a ∈ B ∧ b ∈ B) := fun ⟨haB, hbB⟩ ↦
              hB' ⟨s(⟨a, haB⟩, ⟨b, hbB⟩), rfl⟩
            have hadj_del : Gdel.Adj a b := ⟨G.mem_edgeSet.1 heG, hnot_both⟩
            have haCu : a ∈ Cu := by
              rw [Sym2.mem_iff] at hue
              rcases hue with hau | hbu
              · change Gdel.Reachable a u.1
                rw [hau]
              · change Gdel.Reachable a u.1
                rw [hbu]
                exact hadj_del.reachable
            have hbCu : b ∈ Cu := by
              rw [Sym2.mem_iff] at hue
              rcases hue with hau | hbu
              · change Gdel.Reachable b u.1
                rw [hau]
                exact hadj_del.symm.reachable
              · change Gdel.Reachable b u.1
                rw [hbu]
            rw [show s(a, b) = Sym2.map Subtype.val s(⟨a, haCu⟩, ⟨b, hbCu⟩) from rfl, hlift]
            have hinc' : s(⟨a, haCu⟩, ⟨b, hbCu⟩) ∈ (G.induce Cu).incidenceFinset
                ⟨u.1, SimpleGraph.Reachable.refl u.1⟩ := by
              refine (G.induce Cu).mem_incidenceFinset.2 ⟨G.mem_edgeSet.1 heG, ?_⟩
              rw [Sym2.mem_iff] at hue ⊢
              rcases hue with hau | hbu
              · exact Or.inl (Subtype.ext hau)
              · exact Or.inr (Subtype.ext hbu)
            exact hcolCu_u _ hinc'
      have hfilt :
          (G.incidenceFinset u.1).filter
            (fun e ↦ (if hB' : ∃ e' : Sym2 B, Sym2.map Subtype.val e' = e then
                colB hB'.choose else lift e) = c) =
          (G.incidenceFinset u.1).filter (fun e ↦ col_u e = c) := by
        ext e; simp only [Finset.mem_filter]
        exact and_congr_right fun he ↦ by rw [hagree e he]
      rw [hfilt]
      exact hcol_u_prop c
    · have hfun : (fun e : Sym2 Cu ↦ lift (Sym2.map Subtype.val e)) = colCu₀ := funext hlift
      rw [hfun]
      exact hcolCu_prop
  have hbranch_opt : ∀ u : B,
      ∃ col : Sym2 V → ℕ,
        u.1 ≠ r →
          (∀ c : ℕ, ∑ e ∈ (G.incidenceFinset u.1).filter
            (fun e ↦ (if hB' : ∃ e' : Sym2 B, Sym2.map Subtype.val e' = e then
                colB hB'.choose else col e) = c), w e ≤ 1) ∧
          IsProperSimpleWeightedColoring (G.induce {v : V | Gdel.Reachable v u.1})
            (fun e ↦ w (Sym2.map Subtype.val e)) (fun e ↦ col (Sym2.map Subtype.val e)) ∧
          ∀ e ∈ (G.induce {v : V | Gdel.Reachable v u.1}).edgeSet,
            col (Sym2.map Subtype.val e) < m + y := by
    intro u
    by_cases hur : u.1 = r
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd hur h⟩
    · rcases hbranch u hur with ⟨col, h1, h2, h3⟩
      exact ⟨col, fun _ ↦ ⟨h1, h2, h3⟩⟩
  choose colU hcolU_spec using hbranch_opt
  let col : Sym2 V → ℕ := fun e ↦
    if hB' : ∃ e' : Sym2 B, Sym2.map Subtype.val e' = e then colB hB'.choose
    else if hU : ∃ x : V, x ∈ e then colU (hGdel_hitsB hU.choose).choose e else 0
  have hcol_B : ∀ e' : Sym2 B, col (Sym2.map Subtype.val e') = colB e' := fun e' ↦ by
    have hex : ∃ e₁ : Sym2 B, Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e' := ⟨e', rfl⟩
    simp only [col, dite_eq_left hex]
    rw [Sym2.map.injective Subtype.val_injective hex.choose_spec]
  have hcol_U : ∀ (u : B) (e' : Sym2 {v : V | Gdel.Reachable v u.1}),
      (¬ ∃ eB : Sym2 B, Sym2.map Subtype.val eB = Sym2.map Subtype.val e') →
      col (Sym2.map Subtype.val e') = colU u (Sym2.map Subtype.val e') := by
    intro u e' hnotB
    induction e' using Sym2.ind with
    | _ a b =>
      have hex : ∃ x : V, x ∈ Sym2.map Subtype.val s(a, b) := ⟨a.1, Sym2.mem_mk_left a.1 b.1⟩
      simp only [col, dite_eq_right hnotB, dite_eq_left hex]
      have hmem : hex.choose ∈ s(a.1, b.1) := hex.choose_spec
      rw [Sym2.mem_iff] at hmem
      have hreach : Gdel.Reachable (hGdel_hitsB hex.choose).choose.1 u.1 := by
        rcases hmem with h | h
        · exact (hGdel_hitsB hex.choose).choose_spec.symm.trans (h ▸ a.2)
        · exact (hGdel_hitsB hex.choose).choose_spec.symm.trans (h ▸ b.2)
      have hu_eq : (hGdel_hitsB hex.choose).choose = u :=
        Subtype.ext (hGdel_uniqB (hGdel_hitsB hex.choose).choose.2 u.2 hreach)
      rw [hu_eq]
  have hcol_r : ∀ e ∈ G.incidenceFinset r, col e = pre e := fun e he ↦ by
    rcases G.mem_incidenceFinset.1 he with ⟨heG, hre⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxB : x ∈ B := by
        rw [Sym2.mem_iff] at hre
        rcases hre with rfl | rfl
        · exact hrB
        · exact hB_contains_r_nbrs x (G.mem_edgeSet.1 heG).symm
      have hyB : y ∈ B := by
        rw [Sym2.mem_iff] at hre
        rcases hre with rfl | rfl
        · exact hB_contains_r_nbrs y (G.mem_edgeSet.1 heG)
        · exact hrB
      rw [show s(x, y) = Sym2.map Subtype.val s(⟨x, hxB⟩, ⟨y, hyB⟩) from rfl, hcol_B]
      have hinc' : s(⟨x, hxB⟩, ⟨y, hyB⟩) ∈ (G.induce B).incidenceFinset ⟨r, hrB⟩ := by
        refine (G.induce B).mem_incidenceFinset.2 ⟨G.mem_edgeSet.1 heG, ?_⟩
        rw [Sym2.mem_iff] at hre ⊢
        rcases hre with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hcolB_r _ hinc'
  have hCu_notB : ∀ (u : B) (e' : Sym2 {v : V | Gdel.Reachable v u.1}),
      e' ∈ (G.induce {v : V | Gdel.Reachable v u.1}).edgeSet →
      ¬ ∃ eB : Sym2 B, Sym2.map Subtype.val eB = Sym2.map Subtype.val e' := by
    intro u e' he' ⟨eB, hspec⟩
    induction e' using Sym2.ind with
    | _ a b =>
      have ha_mem : a.1 ∈ Sym2.map Subtype.val eB := by
        rw [hspec]; exact Sym2.mem_mk_left a.1 b.1
      have hb_mem : b.1 ∈ Sym2.map Subtype.val eB := by
        rw [hspec]; exact Sym2.mem_mk_right a.1 b.1
      have haB : a.1 ∈ B := by
        rcases Sym2.mem_map.1 ha_mem with ⟨x, _, hx⟩
        exact hx ▸ x.2
      have hbB : b.1 ∈ B := by
        rcases Sym2.mem_map.1 hb_mem with ⟨x, _, hx⟩
        exact hx ▸ x.2
      have hab : a.1 = b.1 :=
        (hGdel_uniqB haB u.2 a.2).trans (hGdel_uniqB hbB u.2 b.2).symm
      exact G.ne_of_adj he' hab
  refine ⟨col, hcol_r, ?_, ?_⟩
  · rw [isProperSimpleWeightedColoring_iff]
    intro v c
    by_cases hvr : v = r
    · subst hvr
      exact sum_filter_le_of_agree hcol_r (hpre_prop c)
    · by_cases hvB : v ∈ B
      · let u : B := ⟨v, hvB⟩
        have hfilt : (G.incidenceFinset v).filter (fun e ↦ col e = c) =
            (G.incidenceFinset v).filter
              (fun e ↦ (if hB' : ∃ e' : Sym2 B, Sym2.map Subtype.val e' = e then
                  colB hB'.choose else colU u e) = c) := by
          ext e
          simp only [Finset.mem_filter]
          refine and_congr_right fun he ↦ ?_
          rcases G.mem_incidenceFinset.1 he with ⟨heG, hve⟩
          by_cases hB' : ∃ e' : Sym2 B, Sym2.map Subtype.val e' = e
          · simp only [col, dite_eq_left hB']
          · simp only [dite_eq_right hB']
            induction e using Sym2.ind with
            | _ a b =>
              have hnot_both : ¬ (a ∈ B ∧ b ∈ B) := fun ⟨haB, hbB⟩ ↦
                hB' ⟨s(⟨a, haB⟩, ⟨b, hbB⟩), rfl⟩
              have hadj_del : Gdel.Adj a b := ⟨G.mem_edgeSet.1 heG, hnot_both⟩
              let Cu : Set V := {z : V | Gdel.Reachable z u.1}
              have haC : a ∈ Cu := by
                rw [Sym2.mem_iff] at hve
                rcases hve with hva | hvb
                · change Gdel.Reachable a u.1
                  rw [← hva]
                · change Gdel.Reachable a u.1
                  rw [← hvb] at hadj_del
                  exact hadj_del.reachable
              have hbC : b ∈ Cu := by
                rw [Sym2.mem_iff] at hve
                rcases hve with hva | hvb
                · change Gdel.Reachable b u.1
                  rw [← hva] at hadj_del
                  exact hadj_del.symm.reachable
                · change Gdel.Reachable b u.1
                  rw [← hvb]
              have h := hcol_U u s((⟨a, haC⟩ : Cu), (⟨b, hbC⟩ : Cu)) hB'
              change col (Sym2.map Subtype.val s((⟨a, haC⟩ : Cu), (⟨b, hbC⟩ : Cu))) = c ↔
                colU u (Sym2.map Subtype.val s((⟨a, haC⟩ : Cu), (⟨b, hbC⟩ : Cu))) = c
              rw [h]
        rw [hfilt]
        exact (hcolU_spec u hvr).1 c
      · rcases hGdel_hitsB v with ⟨u, hv_reach⟩
        have hur : u.1 ≠ r := by
          intro h
          have hrv : Gdel.Reachable r v := h ▸ hv_reach.symm
          rcases hrv with ⟨p⟩
          cases p with
          | nil => exact hvB hrB
          | cons hadj _ => exact hadj.2 ⟨hrB, hB_contains_r_nbrs _ hadj.1⟩
        let Cu : Set V := {z : V | Gdel.Reachable z u.1}
        have hfilt : (G.incidenceFinset v).filter (fun e ↦ col e = c) =
            (((G.induce Cu).incidenceFinset ⟨v, hv_reach⟩).filter
              (fun e' ↦ colU u (Sym2.map Subtype.val e') = c)).image (Sym2.map Subtype.val) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_image, G.mem_incidenceFinset,
            (G.induce Cu).mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨heG, hve⟩, hce⟩
            induction e using Sym2.ind with
            | _ x y =>
              have hnot_both : ¬ (x ∈ B ∧ y ∈ B) := by
                rintro ⟨hxB, hyB⟩
                rw [Sym2.mem_iff] at hve
                rcases hve with rfl | rfl
                · exact hvB hxB
                · exact hvB hyB
              have hadj_del : Gdel.Adj x y := ⟨G.mem_edgeSet.1 heG, hnot_both⟩
              have hxC : x ∈ Cu := by
                rw [Sym2.mem_iff] at hve
                rcases hve with rfl | rfl
                · exact hv_reach
                · exact hadj_del.reachable.trans hv_reach
              have hyC : y ∈ Cu := by
                rw [Sym2.mem_iff] at hve
                rcases hve with rfl | rfl
                · exact hadj_del.symm.reachable.trans hv_reach
                · exact hv_reach
              refine ⟨s(⟨x, hxC⟩, ⟨y, hyC⟩), ⟨⟨G.mem_edgeSet.1 heG, ?_⟩, ?_⟩, rfl⟩
              · rw [Sym2.mem_iff] at hve ⊢
                rcases hve with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rw [← hcol_U u s(⟨x, hxC⟩, ⟨y, hyC⟩)
                  (hCu_notB u s(⟨x, hxC⟩, ⟨y, hyC⟩) (G.mem_edgeSet.1 heG))]
                exact hce
          · rintro ⟨e', ⟨⟨he', hve'⟩, hce'⟩, rfl⟩
            refine ⟨⟨?_, Sym2.mem_map.2 ⟨⟨v, hv_reach⟩, hve', rfl⟩⟩,
              by rw [hcol_U u e' (hCu_notB u e' he')]; exact hce'⟩
            induction e' using Sym2.ind with | _ a b => exact he'
        rw [hfilt, Finset.sum_image
          (fun a _ b _ hab ↦ Sym2.map.injective Subtype.val_injective hab)]
        exact (isProperSimpleWeightedColoring_iff _ _ _).1 (hcolU_spec u hur).2.1 ⟨v, hv_reach⟩ c
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hxyB : x ∈ B ∧ y ∈ B
      · rw [show s(x, y) = Sym2.map Subtype.val s(⟨x, hxyB.1⟩, ⟨y, hxyB.2⟩) from rfl, hcol_B]
        exact hcolB_lt _ he
      · have hadj_del : Gdel.Adj x y := ⟨he, hxyB⟩
        rcases hGdel_hitsB x with ⟨u, hx_reach⟩
        have hy_reach : Gdel.Reachable y u.1 := hadj_del.symm.reachable.trans hx_reach
        have hur : u.1 ≠ r := by
          intro h
          have hrx : Gdel.Reachable r x := h ▸ hx_reach.symm
          rcases hrx with ⟨p⟩
          cases p with
          | nil => exact hxyB ⟨hrB, hB_contains_r_nbrs y he⟩
          | cons hadj _ => exact hadj.2 ⟨hrB, hB_contains_r_nbrs _ hadj.1⟩
        let e' : Sym2 {z : V | Gdel.Reachable z u.1} := s(⟨x, hx_reach⟩, ⟨y, hy_reach⟩)
        have h := (hcolU_spec u hur).2.2 e' he
        rw [← hcol_U u e' (hCu_notB u e' he)] at h
        exact h

private theorem cycles_connected_extend {m y : ℕ} (hm2 : 2 ≤ m) :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V], Fintype.card V = n →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], G.Connected → HasMaxCyclesPerEdge G y →
      ∀ {w : Sym2 V → ℝ}, (∀ e ∈ G.edgeSet, IsUnitWeight (w e)) →
      HasSimpleVertexBinBound G w m →
      ∀ (r : V) (pre : Sym2 V → ℕ),
        (∀ e ∈ G.incidenceFinset r, pre e < m + y) →
        (∀ c : ℕ, ∑ e ∈ (G.incidenceFinset r).filter (fun e ↦ pre e = c), w e ≤ 1) →
        ∃ col : Sym2 V → ℕ,
          (∀ e ∈ G.incidenceFinset r, col e = pre e) ∧
          IsProperSimpleWeightedColoring G w col ∧
          ∀ e ∈ G.edgeSet, col e < m + y := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    intro V _ hcard G _ hconn hy_G w hw hm r pre hpre_lt hpre_prop
    by_cases hcut : G.IsCutVertex r
    · exact cycles_extend_cutVertex ih hcard hconn hy_G hw hm hcut hpre_lt hpre_prop
    · by_cases hV1 : Fintype.card V ≤ 1
      · refine ⟨pre, fun _ _ ↦ rfl, ?_, fun e he ↦ ?_⟩
        · rw [isProperSimpleWeightedColoring_iff]
          intro v c
          have hvr : v = r := Fintype.card_le_one_iff.1 hV1 v r
          subst hvr
          exact hpre_prop c
        · induction e using Sym2.ind with
          | _ x y =>
            have : x = y := Fintype.card_le_one_iff.1 hV1 x y
            exact absurd this (G.ne_of_adj he)
      · rcases SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem.1 hcut with
          ⟨B, ⟨hB, hrB⟩, hB_uniq⟩
        have hr_not_iso : ¬ G.IsIsolated r := by
          intro hiso
          rcases Fintype.exists_ne_of_one_lt_card (by omega) r with ⟨v, hvr⟩
          rcases hconn r v with ⟨p⟩
          cases p with
          | nil => exact hvr rfl
          | cons hadj _ => exact hiso _ hadj
        have hB_nontriv : B.Nontrivial := hB.nontrivial_of_not_isIsolated hrB hr_not_iso
        have hB_contains_r_nbrs : ∀ u : V, G.Adj r u → u ∈ B := fun u hru ↦ by
          rcases hru.exists_isBlock_superset_pair with ⟨B', hB', hpair⟩
          have hEq : B' = B := hB_uniq B' ⟨hB', hpair (Or.inl rfl)⟩
          exact hEq ▸ hpair (Or.inr rfl)
        have hB_ge2 : 2 ≤ B.ncard := by
          rcases hB_nontriv with ⟨x, hx, y, hy, hxy⟩
          have hsub : ({x, y} : Set V) ⊆ B := by rintro z (rfl | rfl) <;> assumption
          have h2 : ({x, y} : Set V).ncard = 2 := Set.ncard_pair hxy
          exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite B)
        by_cases hB2 : B.ncard = 2
        · rcases hB.exists_adj_of_not_isIsolated_mem hr_not_iso hrB with ⟨u, huB, hru⟩
          have hB_eq : B = {r, u} := by
            have hsub : ({r, u} : Set V) ⊆ B := by rintro z (rfl | rfl) <;> assumption
            have hcard_eq : ({r, u} : Set V).ncard = B.ncard := by
              rw [Set.ncard_pair hru.ne, hB2]
            exact (Set.eq_of_subset_of_ncard_le hsub hcard_eq.ge (Set.toFinite B)).symm
          have hr_uniq_nbr : ∀ x : V, G.Adj r x → x = u := fun x hrx ↦ by
            have hxB : x ∈ ({r, u} : Set V) := hB_eq ▸ hB_contains_r_nbrs x hrx
            rcases hxB with rfl | rfl
            · exact absurd hrx (G.loopless.irrefl _)
            · rfl
          exact cycles_extend_bridgeBlock ih hcard hconn hy_G hw hm hcut hru hr_uniq_nbr
            hpre_lt hpre_prop
        · have hB3 : 3 ≤ B.encard := by
            have h3 : 3 ≤ B.ncard := by omega
            have hfin : B.Finite := Set.toFinite B
            rw [← hfin.cast_ncard_eq]
            exact_mod_cast h3
          exact cycles_extend_twoConnBlock hm2 ih hcard hconn hy_G hw hm hB hrB hB3
            hB_contains_r_nbrs hpre_lt hpre_prop

/-- **Section 4.1 Generalization (`main.tex:332`)**: if `G` is a finite simple graph with unit
edge weights, vertex bin bound `m`, and every edge of `G` belongs to at most `y` distinct
undirected simple cycles, then `G` admits a proper weighted edge coloring using at most `m + y`
colors (`col e < m + y` on every edge of `G`). -/
theorem theorem_offline_simple_cycles_per_edge {V : Type u} [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, IsUnitWeight (w e))
    {m y : ℕ} (hm : HasSimpleVertexBinBound G w m)
    (hy : HasMaxCyclesPerEdge G y) :
    ∃ col : Sym2 V → ℕ,
      IsProperSimpleWeightedColoring G w col ∧
      ∀ e ∈ G.edgeSet, col e < m + y := by
  classical
  by_cases hy0 : y = 0
  · subst hy0
    have hacyc : G.IsAcyclic := (hasMaxCyclesPerEdge_zero_iff_isAcyclic G).1 hy
    simpa using theorem_offline_simple_forest hacyc hw hm
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨fun _ ↦ 0, ?_, fun e he ↦ ?_⟩
    · rw [isProperSimpleWeightedColoring_iff]
      intro v c
      have hv := (hasSimpleVertexBinBound_iff G w).1 hm v
      rw [canPackInBins_iff] at hv
      rcases hv with ⟨b, hlt, _⟩
      have hemp : (G.incidenceFinset v).filter (fun _ ↦ (0 : ℕ) = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he _
        exact absurd (hlt e he) (Nat.not_lt_zero _)
      rw [hemp, Finset.sum_empty]
      norm_num
    · induction e using Sym2.ind with
      | _ u v =>
        have hv := (hasSimpleVertexBinBound_iff G w).1 hm u
        rw [canPackInBins_iff] at hv
        rcases hv with ⟨b, hlt, _⟩
        exact absurd (hlt s(u, v) (G.mem_incidenceFinset.2 ⟨he, Sym2.mem_mk_left u v⟩))
          (Nat.not_lt_zero _)
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨fun _ ↦ 0, ?_, fun _ _ ↦ by dsimp only; omega⟩
    rw [isProperSimpleWeightedColoring_iff]
    intro v c
    by_cases hc : c = 0
    · subst hc
      have hsum := ((hasSimpleVertexBinBound_iff G w).1 hm v).sum_le
      simpa using hsum
    · have hemp : (G.incidenceFinset v).filter (fun _ ↦ (0 : ℕ) = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _ h; exact hc h.symm
      rw [hemp, Finset.sum_empty]
      norm_num
  have hm2 : 2 ≤ m := by omega
  refine offline_coloring_of_components fun C _ ↦ ?_
  rcases C.exists_rep with ⟨r₀, hr₀⟩
  let r : C.supp := ⟨r₀, hr₀⟩
  have hGC_conn : (G.induce C.supp).Connected := by
    have : Nonempty C.supp := ⟨r⟩
    refine ⟨fun a b ↦ ?_⟩
    have hr : G.Reachable a.1 b.1 := SimpleGraph.ConnectedComponent.exact (a.2.trans b.2.symm)
    rcases hr with ⟨p⟩
    have hpC : ∀ x ∈ p.support, x ∈ C.supp := fun x hx ↦ by
      change G.connectedComponentMk x = C
      rw [← SimpleGraph.ConnectedComponent.sound ⟨p.takeUntil x hx⟩]
      exact a.2
    exact ⟨p.induce C.supp hpC⟩
  have hGC_w : ∀ e ∈ (G.induce C.supp).edgeSet, IsUnitWeight (w (Sym2.map Subtype.val e)) := by
    intro e he; induction e using Sym2.ind with | _ a b => exact hw _ he
  have hGC_hm := hasSimpleVertexBinBound_induce hw hm C.supp
  have hpack_r := (hasSimpleVertexBinBound_iff _ _).1 hGC_hm r
  rw [canPackInBins_iff] at hpack_r
  rcases hpack_r with ⟨pre, hpre_lt, hpre_sum⟩
  have hpre_prop : ∀ c : ℕ,
      ∑ e ∈ ((G.induce C.supp).incidenceFinset r).filter (fun e ↦ pre e = c),
        w (Sym2.map Subtype.val e) ≤ 1 := fun c ↦ by
    by_cases hcm : c < m
    · exact hpre_sum c hcm
    · have hemp : ((G.induce C.supp).incidenceFinset r).filter (fun e ↦ pre e = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hpc
        have := hpre_lt e he
        omega
      rw [hemp, Finset.sum_empty]
      norm_num
  rcases cycles_connected_extend hm2 (Fintype.card C.supp) rfl hGC_conn (hy.induce C.supp)
      hGC_w hGC_hm r pre (fun e he ↦ lt_of_lt_of_le (hpre_lt e he) (Nat.le_add_right m y))
      hpre_prop with ⟨col, _, hprop, hlt⟩
  exact ⟨col, hprop, hlt⟩

/-- **Theorem 2** (`main.tex:320-322`): every finite simple graph with edge-disjoint cycles, unit
edge weights, and vertex bin bound `m` admits a proper weighted edge coloring using at most `m + 1`
colors (`col e < m + 1` on every edge of `G`). -/
theorem theorem_offline_simple_edgeDisjointCycles {V : Type u} [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, IsUnitWeight (w e))
    {m : ℕ} (hm : HasSimpleVertexBinBound G w m)
    (hedc : HasEdgeDisjointCycles G) :
    ∃ col : Sym2 V → ℕ,
      IsProperSimpleWeightedColoring G w col ∧
      ∀ e ∈ G.edgeSet, col e < m + 1 :=
  theorem_offline_simple_cycles_per_edge hw hm hedc.hasMaxCyclesPerEdge

end Papers.arxiv_2012_15056
