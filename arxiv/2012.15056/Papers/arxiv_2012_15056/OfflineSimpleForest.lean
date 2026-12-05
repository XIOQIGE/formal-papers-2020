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

public import Papers.arxiv_2012_15056.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Offline Weighted Edge Coloring of Simple Forests and Shared Helpers (Section 4.1)

This module provides the shared vertex-extension and connected-component gluing primitives for
Section 4.1 of Debarsho Sannyasi, *"Improved Approximation Algorithms for Weighted Edge Coloring
of Graphs"* (`arXiv:2012.15056`), and proves the simple-forest case (`main.tex:328`):

- **`extend_vertex_packing`**: Lemma A (vertex bin-packing extension from injectively pre-colored
  incident edges).
- **`hasSimpleVertexBinBound_induce`** & **`offline_coloring_of_components`**: induced-subgraph
  packing restriction and component-wise coloring assembly.
- **`theorem_offline_simple_forest`** (`main.tex:328`): any finite acyclic simple graph with unit
  edge weights and vertex bin bound `m` admits a proper weighted coloring using at most `m` colors.
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

universe u

/-! ### Lemma A: Vertex bin-packing extension from pairwise-distinctly pre-colored edges -/

/-- **Lemma A (Vertex Extension)**: if `E_v` packs into `m` unit bins and a subset `S ⊆ E_v` is
pre-colored injectively in `{0, ..., K - 1}` with `m + |S| - 1 ≤ K` (when `S` is nonempty) and
`m ≤ K` (when `S` is empty), then `pre` extends to a proper unit-bin coloring of all of `E_v` in
`{0, ..., K - 1}`. -/
theorem extend_vertex_packing {ι : Type*} {E_v S : Finset ι}
    (hSE : S ⊆ E_v) {w : ι → ℝ} (hw : ∀ e ∈ E_v, IsUnitWeight (w e))
    {m K : ℕ} (hpack : CanPackInBins E_v w m)
    {pre : ι → ℕ} (hpre_lt : ∀ e ∈ S, pre e < K)
    (hpre_inj : Set.InjOn pre (S : Set ι))
    (hK_empty : S = ∅ → m ≤ K) (hK_ne : S.Nonempty → m + S.card - 1 ≤ K) :
    ∃ col : ι → ℕ,
      (∀ e ∈ S, col e = pre e) ∧
      (∀ e ∈ E_v, col e < K) ∧
      (∀ c : ℕ, ∑ e ∈ E_v.filter (fun e ↦ col e = c), w e ≤ 1) := by
  classical
  rw [canPackInBins_iff] at hpack
  rcases hpack with ⟨b, hb_lt, hb_sum⟩
  by_cases hS : S = ∅
  · subst hS
    have hmK : m ≤ K := hK_empty rfl
    refine ⟨b, fun _ h ↦ by simp at h, fun e he ↦ lt_of_lt_of_le (hb_lt e he) hmK, fun c ↦ ?_⟩
    by_cases hcm : c < m
    · exact hb_sum c hcm
    · have hemp : E_v.filter (fun e ↦ b e = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hbc
        have := hb_lt e he
        omega
      rw [hemp, Finset.sum_empty]
      norm_num
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
    have hKbound : m + S.card - 1 ≤ K := hK_ne hSne
    rcases hSne with ⟨e₀, he₀⟩
    let B₀ : ℕ := b e₀
    have hB₀_lt : B₀ < m := hb_lt e₀ (hSE he₀)
    let A : Finset ℕ := (Finset.range m).erase B₀
    let B : Finset ℕ := (Finset.range K) \ (S.image pre)
    have hA_card : A.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.2 hB₀_lt), Finset.card_range]
    have hsub_img : S.image pre ⊆ Finset.range K := by
      intro c hc
      rcases Finset.mem_image.1 hc with ⟨e, he, rfl⟩
      exact Finset.mem_range.2 (hpre_lt e he)
    have hB_card : B.card = K - (S.image pre).card := by
      rw [Finset.card_sdiff_of_subset hsub_img, Finset.card_range]
    have himg_card : (S.image pre).card ≤ S.card := Finset.card_image_le
    have hcard_le : A.card ≤ B.card := by
      have : 1 ≤ S.card := Finset.card_pos.2 ⟨e₀, he₀⟩
      omega
    let eA : A ≃ Fin A.card := A.equivFin
    let eB : B ≃ Fin B.card := B.equivFin
    let φ : ℕ → ℕ := fun j ↦
      if h : j ∈ A then (eB.symm ⟨(eA ⟨j, h⟩).1, lt_of_lt_of_le (eA ⟨j, h⟩).2 hcard_le⟩).1 else 0
    have hφ_mem : ∀ j ∈ A, φ j ∈ B := fun j hj ↦ by
      simp only [φ, dite_eq_left hj]
      exact (eB.symm _).2
    have hφ_inj : ∀ j₁ ∈ A, ∀ j₂ ∈ A, φ j₁ = φ j₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [φ, dite_eq_left hj₁, dite_eq_left hj₂] at heq
      have h1 := Subtype.ext heq
      have h2 := eB.symm.injective h1
      have h3 : eA ⟨j₁, hj₁⟩ = eA ⟨j₂, hj₂⟩ := Fin.ext (congrArg (fun x : Fin B.card ↦ x.val) h2)
      exact congrArg Subtype.val (eA.injective h3)
    let col : ι → ℕ := fun e ↦
      if e ∈ S then pre e
      else if b e = B₀ then pre e₀
      else φ (b e)
    refine ⟨col, fun e he ↦ by simp [col, he], ?_, ?_⟩
    · intro e he
      simp only [col]
      split_ifs with h1 h2
      · exact hpre_lt e h1
      · exact hpre_lt e₀ he₀
      · have hmemA : b e ∈ A := Finset.mem_erase.2 ⟨h2, Finset.mem_range.2 (hb_lt e he)⟩
        exact Finset.mem_range.1 (Finset.mem_sdiff.1 (hφ_mem (b e) hmemA)).1
    · intro c
      by_cases hc_img : c ∈ S.image pre
      · rcases Finset.mem_image.1 hc_img with ⟨e₁, he₁S, rfl⟩
        by_cases he₁₀ : e₁ = e₀
        · subst he₁₀
          have hsub : E_v.filter (fun e ↦ col e = pre e₁) ⊆ E_v.filter (fun e ↦ b e = B₀) := by
            intro e he
            rcases Finset.mem_filter.1 he with ⟨heE, hce⟩
            refine Finset.mem_filter.2 ⟨heE, ?_⟩
            simp only [col] at hce
            split_ifs at hce with h1 h2
            · have : e = e₁ := hpre_inj h1 he₀ hce
              subst this; rfl
            · exact h2
            · have hmemA : b e ∈ A := Finset.mem_erase.2 ⟨h2, Finset.mem_range.2 (hb_lt e heE)⟩
              have hnot := (Finset.mem_sdiff.1 (hφ_mem (b e) hmemA)).2
              exact absurd (hce ▸ Finset.mem_image_of_mem pre he₀) hnot
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦
            (hw e (Finset.mem_filter.1 he).1).nonneg
          exact hle.trans (hb_sum B₀ hB₀_lt)
        · have hsub : E_v.filter (fun e ↦ col e = pre e₁) ⊆ {e₁} := by
            intro e he
            rcases Finset.mem_filter.1 he with ⟨heE, hce⟩
            simp only [Finset.mem_singleton]
            simp only [col] at hce
            split_ifs at hce with h1 h2
            · exact hpre_inj h1 he₁S hce
            · exact absurd (hpre_inj he₀ he₁S hce) (Ne.symm he₁₀)
            · have hmemA : b e ∈ A := Finset.mem_erase.2 ⟨h2, Finset.mem_range.2 (hb_lt e heE)⟩
              have hnot := (Finset.mem_sdiff.1 (hφ_mem (b e) hmemA)).2
              exact absurd (hce ▸ Finset.mem_image_of_mem pre he₁S) hnot
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ by
            rw [Finset.mem_singleton.1 he]
            exact (hw e₁ (hSE he₁S)).nonneg
          rw [Finset.sum_singleton] at hle
          exact hle.trans (hw e₁ (hSE he₁S)).le_one
      · by_cases hex : ∃ j ∈ A, φ j = c
        · rcases hex with ⟨j, hjA, rfl⟩
          have hj_lt : j < m := Finset.mem_range.1 (Finset.mem_erase.1 hjA).2
          have hsub : E_v.filter (fun e ↦ col e = φ j) ⊆ E_v.filter (fun e ↦ b e = j) := by
            intro e he
            rcases Finset.mem_filter.1 he with ⟨heE, hce⟩
            refine Finset.mem_filter.2 ⟨heE, ?_⟩
            simp only [col] at hce
            split_ifs at hce with h1 h2
            · exact absurd (hce ▸ Finset.mem_image_of_mem pre h1) hc_img
            · exact absurd (hce ▸ Finset.mem_image_of_mem pre he₀) hc_img
            · have hmemA : b e ∈ A := Finset.mem_erase.2 ⟨h2, Finset.mem_range.2 (hb_lt e heE)⟩
              exact hφ_inj (b e) hmemA j hjA hce
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦
            (hw e (Finset.mem_filter.1 he).1).nonneg
          exact hle.trans (hb_sum j hj_lt)
        · have hemp : E_v.filter (fun e ↦ col e = c) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e heE hce
            simp only [col] at hce
            split_ifs at hce with h1 h2
            · exact hc_img (hce ▸ Finset.mem_image_of_mem pre h1)
            · exact hc_img (hce ▸ Finset.mem_image_of_mem pre he₀)
            · have hmemA : b e ∈ A := Finset.mem_erase.2 ⟨h2, Finset.mem_range.2 (hb_lt e heE)⟩
              exact hex ⟨b e, hmemA, hce⟩
          rw [hemp, Finset.sum_empty]
          norm_num

/-! ### Induced-subgraph packing & connected-component gluing helpers -/

/-- Passing to an induced subgraph preserves the vertex bin bound `m`. -/
theorem hasSimpleVertexBinBound_induce {V : Type u} [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, IsUnitWeight (w e)) {m : ℕ}
    (hm : HasSimpleVertexBinBound G w m) (s : Set V) [Fintype s] :
    HasSimpleVertexBinBound (G.induce s) (fun e ↦ w (Sym2.map Subtype.val e)) m := by
  classical
  rw [hasSimpleVertexBinBound_iff] at hm ⊢
  intro v
  have hv := hm v.1
  rw [canPackInBins_iff] at hv ⊢
  rcases hv with ⟨b, hlt, hsum⟩
  let ι : Sym2 s → Sym2 V := Sym2.map Subtype.val
  have hι_inj : Function.Injective ι := Sym2.map.injective Subtype.val_injective
  have hsub_inc : ∀ e ∈ (G.induce s).incidenceFinset v, ι e ∈ G.incidenceFinset v.1 := by
    intro e he
    rcases (G.induce s).mem_incidenceFinset.1 he with ⟨heE, hve⟩
    refine G.mem_incidenceFinset.2 ⟨?_, ?_⟩
    · induction e using Sym2.ind with
      | _ x y => exact heE
    · exact Sym2.mem_map.2 ⟨v, hve, rfl⟩
  refine ⟨fun e ↦ b (ι e), fun e he ↦ hlt (ι e) (hsub_inc e he), fun c hc ↦ ?_⟩
  have himg_sub : (((G.induce s).incidenceFinset v).filter (fun e ↦ b (ι e) = c)).image ι ⊆
      (G.incidenceFinset v.1).filter (fun e ↦ b e = c) := by
    intro e' he'
    rcases Finset.mem_image.1 he' with ⟨e, he, rfl⟩
    rcases Finset.mem_filter.1 he with ⟨heI, hbe⟩
    exact Finset.mem_filter.2 ⟨hsub_inc e heI, hbe⟩
  have hsum_eq :
      ∑ e ∈ ((G.induce s).incidenceFinset v).filter (fun e ↦ b (ι e) = c), w (ι e) =
      ∑ e' ∈ (((G.induce s).incidenceFinset v).filter (fun e ↦ b (ι e) = c)).image ι, w e' :=
    (Finset.sum_image (fun a _ c _ hac ↦ hι_inj hac)).symm
  rw [hsum_eq]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e' he' _ ↦
    (hw e' (G.mem_incidenceFinset.1 (Finset.mem_filter.1 he').1).1).nonneg
  exact hle.trans (hsum c hc)

/-- A proper weighted coloring on each connected component of `G` with palette `K` assembles into
a proper weighted coloring of `G` with palette `K`. -/
theorem offline_coloring_of_components {V : Type u} [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ}
    (hcomp : ∀ (C : G.ConnectedComponent) [Fintype C.supp],
      ∃ col : Sym2 C.supp → ℕ,
        IsProperSimpleWeightedColoring (G.induce C.supp)
          (fun e ↦ w (Sym2.map Subtype.val e)) col ∧
        ∀ e ∈ (G.induce C.supp).edgeSet, col e < K) :
    ∃ col : Sym2 V → ℕ,
      IsProperSimpleWeightedColoring G w col ∧
      ∀ e ∈ G.edgeSet, col e < K := by
  classical
  have hcomp' : ∀ C : G.ConnectedComponent,
      ∃ col : Sym2 V → ℕ,
        IsProperSimpleWeightedColoring (G.induce C.supp)
          (fun e ↦ w (Sym2.map Subtype.val e)) (fun e ↦ col (Sym2.map Subtype.val e)) ∧
        ∀ e ∈ (G.induce C.supp).edgeSet, col (Sym2.map Subtype.val e) < K := by
    intro C
    rcases hcomp C with ⟨col₀, hprop₀, hlt₀⟩
    let lift : Sym2 V → ℕ := fun e ↦
      if h : ∃ e' : Sym2 C.supp, Sym2.map Subtype.val e' = e then col₀ h.choose else 0
    have hlift : ∀ e' : Sym2 C.supp, lift (Sym2.map Subtype.val e') = col₀ e' := fun e' ↦ by
      have hex : ∃ e₁ : Sym2 C.supp, Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e' := ⟨e', rfl⟩
      simp only [lift, dite_eq_left hex]
      rw [Sym2.map.injective Subtype.val_injective hex.choose_spec]
    refine ⟨lift, ?_, fun e he ↦ by rw [hlift e]; exact hlt₀ e he⟩
    have hfun : (fun e : Sym2 C.supp ↦ lift (Sym2.map Subtype.val e)) = col₀ := funext hlift
    rw [hfun]
    exact hprop₀
  choose colC hcolC_prop hcolC_lt using hcomp'
  let col : Sym2 V → ℕ := fun e ↦
    if h : ∃ x : V, x ∈ e then colC (G.connectedComponentMk h.choose) e else 0
  have hcol_eq : ∀ (C : G.ConnectedComponent) (e' : Sym2 C.supp),
      col (Sym2.map Subtype.val e') = colC C (Sym2.map Subtype.val e') := by
    intro C e'
    induction e' using Sym2.ind with
    | _ a b =>
      have hex : ∃ x : V, x ∈ Sym2.map Subtype.val s(a, b) := ⟨a.1, Sym2.mem_mk_left a.1 b.1⟩
      simp only [col, dite_eq_left hex]
      have hmem : hex.choose ∈ s(a.1, b.1) := hex.choose_spec
      rw [Sym2.mem_iff] at hmem
      have hCeq : G.connectedComponentMk hex.choose = C := by
        rcases hmem with h | h
        · rw [h]; exact a.2
        · rw [h]; exact b.2
      rw [hCeq]
  refine ⟨col, ?_, ?_⟩
  · rw [isProperSimpleWeightedColoring_iff]
    intro v c
    let C : G.ConnectedComponent := G.connectedComponentMk v
    have hvC : v ∈ C.supp := rfl
    let ι : Sym2 C.supp → Sym2 V := Sym2.map Subtype.val
    have hι_inj : Function.Injective ι := Sym2.map.injective Subtype.val_injective
    have hfilt : (G.incidenceFinset v).filter (fun e ↦ col e = c) =
        (((G.induce C.supp).incidenceFinset ⟨v, hvC⟩).filter
          (fun e' ↦ colC C (ι e') = c)).image ι := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, G.mem_incidenceFinset,
        (G.induce C.supp).mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨heG, hve⟩, hce⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [Sym2.mem_iff] at hve
          have hxC : x ∈ C.supp := by
            rcases hve with rfl | rfl
            · exact hvC
            · exact SimpleGraph.ConnectedComponent.sound (G.mem_edgeSet.1 heG).reachable
          have hyC : y ∈ C.supp := by
            rcases hve with rfl | rfl
            · exact SimpleGraph.ConnectedComponent.sound (G.mem_edgeSet.1 heG).symm.reachable
            · exact hvC
          refine ⟨s(⟨x, hxC⟩, ⟨y, hyC⟩), ⟨⟨heG, ?_⟩, ?_⟩, rfl⟩
          · rw [Sym2.mem_iff]
            rcases hve with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rw [← hcol_eq C s(⟨x, hxC⟩, ⟨y, hyC⟩)]
            exact hce
      · rintro ⟨e', ⟨⟨he', hve'⟩, hce'⟩, rfl⟩
        refine ⟨⟨?_, Sym2.mem_map.2 ⟨⟨v, hvC⟩, hve', rfl⟩⟩, by rw [hcol_eq C e']; exact hce'⟩
        induction e' using Sym2.ind with
        | _ a b => exact he'
    rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ hι_inj hab)]
    exact (isProperSimpleWeightedColoring_iff _ _ _).1 (hcolC_prop C) ⟨v, hvC⟩ c
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      let C := G.connectedComponentMk u
      have huC : u ∈ C.supp := rfl
      have hvC : v ∈ C.supp :=
        SimpleGraph.ConnectedComponent.sound (G.mem_edgeSet.1 he).symm.reachable
      have h := hcolC_lt C s(⟨u, huC⟩, ⟨v, hvC⟩) he
      rw [show s(u, v) = Sym2.map Subtype.val s(⟨u, huC⟩, ⟨v, hvC⟩) from rfl, hcol_eq]
      exact h

/-! ### Simple forests / trees (`main.tex:328`): `m` colors -/

private theorem forest_connected_extend :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V], Fintype.card V = n →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], G.Connected → G.IsAcyclic →
      ∀ {w : Sym2 V → ℝ}, (∀ e ∈ G.edgeSet, IsUnitWeight (w e)) →
      ∀ {m : ℕ}, HasSimpleVertexBinBound G w m →
      ∀ (r : V) (pre : Sym2 V → ℕ),
        (∀ e ∈ G.incidenceFinset r, pre e < m) →
        (∀ c : ℕ, ∑ e ∈ (G.incidenceFinset r).filter (fun e ↦ pre e = c), w e ≤ 1) →
        ∃ col : Sym2 V → ℕ,
          (∀ e ∈ G.incidenceFinset r, col e = pre e) ∧
          IsProperSimpleWeightedColoring G w col ∧
          ∀ e ∈ G.edgeSet, col e < m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    intro V _ hcard G _ hconn hacyc w hw m hm r pre hpre_lt hpre_prop
    let V' : Set V := {v : V | v ≠ r}
    let G' : SimpleGraph V' := G.induce V'
    -- Every connected component `C` of `G - r` has a unique vertex `u_C` adjacent to `r` in `G`.
    have hex_adj : ∀ C : G'.ConnectedComponent,
        ∃ u : C.supp, G.Adj r u.1.1 ∧ ∀ v : C.supp, G.Adj r v.1.1 → v = u := by
      intro C
      rcases C.exists_rep with ⟨⟨x₀, hx₀_ne⟩, hx₀⟩
      rcases (hconn r x₀).exists_isPath with ⟨p, hp⟩
      cases p with
      | nil => exact absurd rfl hx₀_ne
      | @cons _ u₁ _ hru₁ tl =>
        have hr_not_tl : r ∉ tl.support := by
          have hnod := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
          exact hnod.1
        have hu₁_ne : u₁ ≠ r := fun h ↦ hr_not_tl (h ▸ SimpleGraph.Walk.start_mem_support tl)
        have htl_V' : ∀ v ∈ tl.support, v ∈ V' := fun v hv hvr ↦ hr_not_tl (hvr ▸ hv)
        have hreach : G'.Reachable ⟨u₁, hu₁_ne⟩ ⟨x₀, hx₀_ne⟩ := ⟨tl.induce V' htl_V'⟩
        have hu₁C : (⟨u₁, hu₁_ne⟩ : V') ∈ C.supp := by
          change G'.connectedComponentMk ⟨u₁, hu₁_ne⟩ = C
          rw [SimpleGraph.ConnectedComponent.sound hreach]
          exact hx₀
        refine ⟨⟨⟨u₁, hu₁_ne⟩, hu₁C⟩, hru₁, fun v hrv ↦ ?_⟩
        by_contra hne
        have hv_ne_u : v.1 ≠ ⟨u₁, hu₁_ne⟩ := fun h ↦ hne (Subtype.ext h)
        have hreach_vu : G'.Reachable ⟨u₁, hu₁_ne⟩ v.1 :=
          SimpleGraph.ConnectedComponent.exact (hu₁C.trans v.2.symm)
        rcases hreach_vu.exists_isPath with ⟨q, hq⟩
        let qG : G.Walk u₁ v.1.1 := q.map (SimpleGraph.Embedding.induce V').toHom
        have hqG_path : qG.IsPath := hq.map Subtype.val_injective
        have hr_not_q : r ∉ qG.support := by
          intro hmem
          have hmap : qG.support = q.support.map Subtype.val := SimpleGraph.Walk.support_map _ q
          rw [hmap, List.mem_map] at hmem
          rcases hmem with ⟨⟨z, hz⟩, _, hzr⟩
          exact hz hzr
        let cyc : G.Walk r r := SimpleGraph.Walk.cons hru₁ (qG.concat hrv.symm)
        have hcyc : cyc.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨?_, by simp [cyc], ?_⟩
          · have hedges : cyc.edges = s(r, u₁) :: (qG.edges ++ [s(v.1.1, r)]) := by
              have hcat : (qG.concat hrv.symm).edges = qG.edges ++ [s(v.1.1, r)] := by
                simp [List.concat_eq_append]
              exact (SimpleGraph.Walk.edges_cons hru₁ _).trans (congrArg (s(r, u₁) :: ·) hcat)
            rw [SimpleGraph.Walk.isTrail_def, hedges, List.nodup_cons, List.nodup_append]
            have hr_not_qe : ∀ e ∈ qG.edges, r ∉ e := fun e he hr ↦ by
              induction e using Sym2.ind with
              | _ a b =>
                rw [Sym2.mem_iff] at hr
                rcases hr with rfl | rfl
                · exact hr_not_q (SimpleGraph.Walk.fst_mem_support_of_mem_edges qG he)
                · exact hr_not_q (SimpleGraph.Walk.snd_mem_support_of_mem_edges qG he)
            refine ⟨?_, hqG_path.isTrail.edges_nodup, List.nodup_singleton _, ?_⟩
            · intro hmem
              rcases List.mem_append.1 hmem with hm | hm
              · exact hr_not_qe _ hm (Sym2.mem_mk_left r u₁)
              · simp only [List.mem_singleton, Sym2.eq_iff] at hm
                rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hrv.ne h1
                · exact hv_ne_u (Subtype.ext h2.symm)
            · intro e₁ he₁ e₂ he₂ heq
              subst heq
              simp only [List.mem_singleton] at he₂
              subst he₂
              exact hr_not_qe _ he₁ (Sym2.mem_mk_right v.1.1 r)
          · have hsup : cyc.support.tail = qG.support ++ [r] :=
              (congrArg List.tail (SimpleGraph.Walk.support_cons hru₁ (qG.concat hrv.symm))).trans
                (SimpleGraph.Walk.support_concat qG hrv.symm)
            rw [hsup, List.nodup_append]
            refine ⟨hqG_path.support_nodup, List.nodup_singleton r, fun x hx _ hm heq ↦ ?_⟩
            subst heq
            rw [List.mem_singleton] at hm
            subst hm
            exact hr_not_q hx
        exact hacyc cyc hcyc
    choose uC huC_adj huC_uniq using hex_adj
    -- For each component `C` of `G - r`, extend `pre s(r, uC C)` at `uC C` via Lemma A,
    -- then apply IH to `G'.induce C.supp` (strictly smaller than `n`), lifting `colC` to `Sym2 V`.
    have hcomp_col : ∀ C : G'.ConnectedComponent,
        ∃ col : Sym2 V → ℕ,
          (∀ c : ℕ, ∑ e ∈ (G.incidenceFinset (uC C).1.1).filter
            (fun e ↦ (if e = s(r, (uC C).1.1) then pre s(r, (uC C).1.1) else col e) = c),
            w e ≤ 1) ∧
          IsProperSimpleWeightedColoring (G'.induce C.supp)
            (fun e ↦ w (Sym2.map (fun x : C.supp ↦ x.1.1) e))
            (fun e ↦ col (Sym2.map (fun x : C.supp ↦ x.1.1) e)) ∧
          ∀ e ∈ (G'.induce C.supp).edgeSet,
            col (Sym2.map (fun x : C.supp ↦ x.1.1) e) < m := by
      intro C
      let u : V := (uC C).1.1
      have hru : G.Adj r u := huC_adj C
      have hru_inc_r : s(r, u) ∈ G.incidenceFinset r :=
        G.mem_incidenceFinset.2 ⟨hru, Sym2.mem_mk_left r u⟩
      have hru_inc_u : s(r, u) ∈ G.incidenceFinset u :=
        G.mem_incidenceFinset.2 ⟨hru, Sym2.mem_mk_right r u⟩
      have hpack_u : CanPackInBins (G.incidenceFinset u) w m :=
        (hasSimpleVertexBinBound_iff G w).1 hm u
      have hw_u : ∀ e ∈ G.incidenceFinset u, IsUnitWeight (w e) := fun e he ↦
        hw e (G.mem_incidenceFinset.1 he).1
      rcases extend_vertex_packing (S := {s(r, u)})
          (Finset.singleton_subset_iff.2 hru_inc_u) hw_u hpack_u
          (pre := pre) (fun e he ↦ by rw [Finset.mem_singleton.1 he]; exact hpre_lt _ hru_inc_r)
          (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _)
          (by simp) (by intro _; simp) with
        ⟨col_u, hcol_u_s, hcol_u_lt, hcol_u_prop⟩
      have hcol_u_ru : col_u s(r, u) = pre s(r, u) := hcol_u_s _ (Finset.mem_singleton_self _)
      let GC : SimpleGraph C.supp := G'.induce C.supp
      let ιC : C.supp → V := fun x ↦ x.1.1
      have hιC_inj : Function.Injective ιC := fun a b h ↦ Subtype.ext (Subtype.ext h)
      have hcard_lt : Fintype.card C.supp < n := by
        rw [← hcard]
        have hsub : Finset.univ.image ιC ⊆ Finset.univ.erase r := by
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨y, _, rfl⟩
          exact Finset.mem_erase.2 ⟨y.1.2, Finset.mem_univ _⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hιC_inj, Finset.card_univ,
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at h1
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
        omega
      have hGC_conn : GC.Connected := by
        have : Nonempty C.supp := ⟨uC C⟩
        refine ⟨fun a b ↦ ?_⟩
        have hr : G'.Reachable a.1 b.1 := SimpleGraph.ConnectedComponent.exact (a.2.trans b.2.symm)
        rcases hr with ⟨p⟩
        have hpC : ∀ x ∈ p.support, x ∈ C.supp := fun x hx ↦ by
          change G'.connectedComponentMk x = C
          rw [← SimpleGraph.ConnectedComponent.sound ⟨p.takeUntil x hx⟩]
          exact a.2
        exact ⟨p.induce C.supp hpC⟩
      have hGC_acyc : GC.IsAcyclic := by
        intro v c hc
        let f : GC →g G := ⟨ιC, fun h ↦ h⟩
        exact hacyc (c.map f) (hc.map hιC_inj)
      have hGC_w : ∀ e ∈ GC.edgeSet, IsUnitWeight (w (Sym2.map ιC e)) := fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b => exact hw s(ιC a, ιC b) he
      have hGC_hm : HasSimpleVertexBinBound GC (fun e ↦ w (Sym2.map ιC e)) m := by
        have h1 := hasSimpleVertexBinBound_induce hw hm V'
        have h2 := hasSimpleVertexBinBound_induce
          (G := G') (w := fun e ↦ w (Sym2.map Subtype.val e))
          (fun e he ↦ by induction e using Sym2.ind with | _ a b => exact hw _ he) h1 C.supp
        simpa [ιC, Sym2.map_map, Function.comp_def] using h2
      have hpreC_lt : ∀ e ∈ GC.incidenceFinset (uC C), col_u (Sym2.map ιC e) < m := fun e he ↦ by
        rcases GC.mem_incidenceFinset.1 he with ⟨heE, hu_e⟩
        apply hcol_u_lt
        refine G.mem_incidenceFinset.2 ⟨?_, Sym2.mem_map.2 ⟨uC C, hu_e, rfl⟩⟩
        induction e using Sym2.ind with
        | _ a b => exact heE
      have hpreC_prop : ∀ c : ℕ,
          ∑ e ∈ (GC.incidenceFinset (uC C)).filter (fun e ↦ col_u (Sym2.map ιC e) = c),
            w (Sym2.map ιC e) ≤ 1 := fun c ↦ by
        have hsub : ((GC.incidenceFinset (uC C)).filter (fun e ↦ col_u (Sym2.map ιC e) = c)).image
              (Sym2.map ιC) ⊆ (G.incidenceFinset u).filter (fun e ↦ col_u e = c) := by
          intro e' he'
          rcases Finset.mem_image.1 he' with ⟨e, he, rfl⟩
          rcases Finset.mem_filter.1 he with ⟨heI, hce⟩
          rcases GC.mem_incidenceFinset.1 heI with ⟨heE, hu_e⟩
          refine Finset.mem_filter.2
            ⟨G.mem_incidenceFinset.2 ⟨?_, Sym2.mem_map.2 ⟨uC C, hu_e, rfl⟩⟩, hce⟩
          induction e using Sym2.ind with
          | _ a b => exact heE
        rw [← Finset.sum_image (fun a _ b _ hab ↦ Sym2.map.injective hιC_inj hab)]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' he' _ ↦
          (hw_u e' (Finset.mem_filter.1 he').1).nonneg).trans (hcol_u_prop c)
      rcases ih (Fintype.card C.supp) hcard_lt rfl hGC_conn hGC_acyc hGC_w hGC_hm (uC C)
          (fun e ↦ col_u (Sym2.map ιC e)) hpreC_lt hpreC_prop with
        ⟨colC₀, hcolC_u, hcolC_prop, hcolC_lt⟩
      let lift : Sym2 V → ℕ := fun e ↦
        if h : ∃ e' : Sym2 C.supp, Sym2.map ιC e' = e then colC₀ h.choose else 0
      have hlift : ∀ e' : Sym2 C.supp, lift (Sym2.map ιC e') = colC₀ e' := fun e' ↦ by
        have hex : ∃ e₁ : Sym2 C.supp, Sym2.map ιC e₁ = Sym2.map ιC e' := ⟨e', rfl⟩
        simp only [lift, dite_eq_left hex]
        rw [Sym2.map.injective hιC_inj hex.choose_spec]
      refine ⟨lift, fun c ↦ ?_, ?_, fun e he ↦ by rw [hlift e]; exact hcolC_lt e he⟩
      · have hagree : ∀ e ∈ G.incidenceFinset u,
            (if e = s(r, u) then pre s(r, u) else lift e) = col_u e := by
          intro e he
          by_cases hru_e : e = s(r, u)
          · subst hru_e; simp [hcol_u_ru]
          · simp only [hru_e, ↓reduceIte]
            rcases G.mem_incidenceFinset.1 he with ⟨heG, hu_e⟩
            induction e using Sym2.ind with
            | _ x y =>
              have hmem : (x = u ∧ y ≠ r) ∨ (y = u ∧ x ≠ r) := by
                rw [Sym2.mem_iff] at hu_e
                rcases hu_e with rfl | rfl
                · exact Or.inl ⟨rfl, fun h ↦ hru_e (by rw [h, Sym2.eq_swap])⟩
                · exact Or.inr ⟨rfl, fun h ↦ hru_e (by rw [h])⟩
              have hxy_C : ∃ (x' y' : C.supp), ιC x' = x ∧ ιC y' = y ∧ GC.Adj x' y' := by
                rcases hmem with ⟨rfl, hyr⟩ | ⟨rfl, hxr⟩
                · have hadj' : G'.Adj (uC C).1 ⟨y, hyr⟩ := G.mem_edgeSet.1 heG
                  have hyC : (⟨y, hyr⟩ : V') ∈ C.supp := by
                    change G'.connectedComponentMk ⟨y, hyr⟩ = C
                    rw [← SimpleGraph.ConnectedComponent.sound hadj'.reachable]
                    exact (uC C).2
                  exact ⟨uC C, ⟨⟨y, hyr⟩, hyC⟩, rfl, rfl, hadj'⟩
                · have hadj' : G'.Adj (uC C).1 ⟨x, hxr⟩ := (G.mem_edgeSet.1 heG).symm
                  have hxC : (⟨x, hxr⟩ : V') ∈ C.supp := by
                    change G'.connectedComponentMk ⟨x, hxr⟩ = C
                    rw [← SimpleGraph.ConnectedComponent.sound hadj'.reachable]
                    exact (uC C).2
                  exact ⟨⟨⟨x, hxr⟩, hxC⟩, uC C, rfl, rfl, hadj'.symm⟩
              rcases hxy_C with ⟨x', y', rfl, rfl, hadj'⟩
              rw [show s(ιC x', ιC y') = Sym2.map ιC s(x', y') from rfl, hlift]
              have hinc' : s(x', y') ∈ GC.incidenceFinset (uC C) := by
                refine GC.mem_incidenceFinset.2 ⟨hadj', ?_⟩
                rw [Sym2.mem_iff] at hu_e ⊢
                rcases hu_e with h | h
                · exact Or.inl (hιC_inj h)
                · exact Or.inr (hιC_inj h)
              exact hcolC_u _ hinc'
        have hfilt_eq :
            (G.incidenceFinset u).filter
              (fun e ↦ (if e = s(r, u) then pre s(r, u) else lift e) = c) =
            (G.incidenceFinset u).filter (fun e ↦ col_u e = c) := by
          ext e; simp only [Finset.mem_filter]
          exact and_congr_right fun he ↦ by rw [hagree e he]
        rw [hfilt_eq]
        exact hcol_u_prop c
      · have hfun : (fun e : Sym2 C.supp ↦ lift (Sym2.map ιC e)) = colC₀ := funext hlift
        rw [hfun]
        exact hcolC_prop
    choose colC hcolC_u hcolC_prop hcolC_lt using hcomp_col
    -- Glue `pre` on `G.incidenceFinset r` and `colC C` on every component `C` of `G - r`.
    let col : Sym2 V → ℕ := fun e ↦
      if r ∈ e then pre e
      else if h : ∃ x : V', x.1 ∈ e then colC (G'.connectedComponentMk h.choose) e else 0
    have hcol_r : ∀ e ∈ G.incidenceFinset r, col e = pre e := fun e he ↦ by
      simp [col, (G.mem_incidenceFinset.1 he).2]
    have hcol_C : ∀ (C : G'.ConnectedComponent) (e' : Sym2 C.supp),
        col (Sym2.map (fun x : C.supp ↦ x.1.1) e') =
        colC C (Sym2.map (fun x : C.supp ↦ x.1.1) e') := by
      intro C e'
      induction e' using Sym2.ind with
      | _ a b =>
        have hr_not : r ∉ Sym2.map (fun x : C.supp ↦ x.1.1) s(a, b) := by
          change r ∉ s(a.1.1, b.1.1)
          rw [Sym2.mem_iff]
          rintro (h | h)
          · exact a.1.2 h.symm
          · exact b.1.2 h.symm
        have hex : ∃ x : V', x.1 ∈ Sym2.map (fun z : C.supp ↦ z.1.1) s(a, b) :=
          ⟨a.1, Sym2.mem_mk_left a.1.1 b.1.1⟩
        simp only [col, hr_not, ↓reduceIte, dite_eq_left hex]
        have hmem : hex.choose.1 ∈ s(a.1.1, b.1.1) := hex.choose_spec
        rw [Sym2.mem_iff] at hmem
        have hCeq : G'.connectedComponentMk hex.choose = C := by
          rcases hmem with h | h
          · rw [Subtype.ext h]; exact a.2
          · rw [Subtype.ext h]; exact b.2
        rw [hCeq]
    refine ⟨col, hcol_r, ?_, ?_⟩
    · rw [isProperSimpleWeightedColoring_iff]
      intro v c
      by_cases hvr : v = r
      · subst hvr
        have hfilt : (G.incidenceFinset v).filter (fun e ↦ col e = c) =
            (G.incidenceFinset v).filter (fun e ↦ pre e = c) := by
          ext e; simp only [Finset.mem_filter]
          exact and_congr_right fun he ↦ by rw [hcol_r e he]
        rw [hfilt]
        exact hpre_prop c
      · let C : G'.ConnectedComponent := G'.connectedComponentMk ⟨v, hvr⟩
        have hvC : (⟨v, hvr⟩ : V') ∈ C.supp := rfl
        by_cases hvu : (⟨⟨v, hvr⟩, hvC⟩ : C.supp) = uC C
        · have hv_eq : v = (uC C).1.1 := congrArg (fun x : C.supp ↦ x.1.1) hvu
          rw [hv_eq]
          have hfilt : (G.incidenceFinset (uC C).1.1).filter (fun e ↦ col e = c) =
              (G.incidenceFinset (uC C).1.1).filter (fun e ↦
                (if e = s(r, (uC C).1.1) then pre s(r, (uC C).1.1) else colC C e) = c) := by
            ext e
            simp only [Finset.mem_filter]
            refine and_congr_right fun he ↦ ?_
            have he_eq : col e =
                if e = s(r, (uC C).1.1) then pre s(r, (uC C).1.1) else colC C e := by
              by_cases hru_e : e = s(r, (uC C).1.1)
              · subst hru_e; simp [col]
              · simp only [hru_e, ↓reduceIte]
                rcases G.mem_incidenceFinset.1 he with ⟨heG, hu_e⟩
                induction e using Sym2.ind with
                | _ x y =>
                  have hmem : (x = (uC C).1.1 ∧ y ≠ r) ∨ (y = (uC C).1.1 ∧ x ≠ r) := by
                    rw [Sym2.mem_iff] at hu_e
                    rcases hu_e with rfl | rfl
                    · exact Or.inl ⟨rfl, fun h ↦ hru_e (by rw [h, Sym2.eq_swap])⟩
                    · exact Or.inr ⟨rfl, fun h ↦ hru_e (by rw [h])⟩
                  rcases hmem with ⟨rfl, hyr⟩ | ⟨rfl, hxr⟩
                  · have hadj' : G'.Adj (uC C).1 ⟨y, hyr⟩ := G.mem_edgeSet.1 heG
                    have hyC : (⟨y, hyr⟩ : V') ∈ C.supp := by
                      change G'.connectedComponentMk ⟨y, hyr⟩ = C
                      rw [← SimpleGraph.ConnectedComponent.sound hadj'.reachable]
                      exact (uC C).2
                    exact hcol_C C s(uC C, ⟨⟨y, hyr⟩, hyC⟩)
                  · have hadj' : G'.Adj (uC C).1 ⟨x, hxr⟩ := (G.mem_edgeSet.1 heG).symm
                    have hxC : (⟨x, hxr⟩ : V') ∈ C.supp := by
                      change G'.connectedComponentMk ⟨x, hxr⟩ = C
                      rw [← SimpleGraph.ConnectedComponent.sound hadj'.reachable]
                      exact (uC C).2
                    exact hcol_C C s(⟨⟨x, hxr⟩, hxC⟩, uC C)
            rw [he_eq]
          rw [hfilt]
          exact hcolC_u C c
        · have hnot_adj_r : ¬ G.Adj r v := fun hrv ↦
            hvu (huC_uniq C ⟨⟨v, hvr⟩, hvC⟩ hrv)
          let ιC : C.supp → V := fun x ↦ x.1.1
          have hιC_inj : Function.Injective ιC := fun a b h ↦ Subtype.ext (Subtype.ext h)
          have hfilt : (G.incidenceFinset v).filter (fun e ↦ col e = c) =
              (((G'.induce C.supp).incidenceFinset ⟨⟨v, hvr⟩, hvC⟩).filter
                (fun e' ↦ colC C (Sym2.map ιC e') = c)).image (Sym2.map ιC) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_image, G.mem_incidenceFinset,
              (G'.induce C.supp).mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨⟨heG, hve⟩, hce⟩
              induction e using Sym2.ind with
              | _ x y =>
                have hadj_xy : G.Adj x y := G.mem_edgeSet.1 heG
                rw [Sym2.mem_iff] at hve
                rcases hve with rfl | rfl
                · have hyr : y ≠ r := fun h ↦ hnot_adj_r (h ▸ hadj_xy.symm)
                  have hadj' : G'.Adj ⟨v, hvr⟩ ⟨y, hyr⟩ := hadj_xy
                  have hyC : (⟨y, hyr⟩ : V') ∈ C.supp := by
                    change G'.connectedComponentMk ⟨y, hyr⟩ = C
                    rw [← SimpleGraph.ConnectedComponent.sound hadj'.reachable]
                  refine ⟨s(⟨⟨v, hvr⟩, hvC⟩, ⟨⟨y, hyr⟩, hyC⟩),
                    ⟨⟨hadj_xy, Sym2.mem_mk_left _ _⟩, ?_⟩, rfl⟩
                  rwa [← hcol_C C s(⟨⟨v, hvr⟩, hvC⟩, ⟨⟨y, hyr⟩, hyC⟩)]
                · have hxr : x ≠ r := fun h ↦ hnot_adj_r (h ▸ hadj_xy)
                  have hadj' : G'.Adj ⟨v, hvr⟩ ⟨x, hxr⟩ := hadj_xy.symm
                  have hxC : (⟨x, hxr⟩ : V') ∈ C.supp := by
                    change G'.connectedComponentMk ⟨x, hxr⟩ = C
                    rw [← SimpleGraph.ConnectedComponent.sound hadj'.reachable]
                  refine ⟨s(⟨⟨x, hxr⟩, hxC⟩, ⟨⟨v, hvr⟩, hvC⟩),
                    ⟨⟨hadj_xy, Sym2.mem_mk_right _ _⟩, ?_⟩, rfl⟩
                  rwa [← hcol_C C s(⟨⟨x, hxr⟩, hxC⟩, ⟨⟨v, hvr⟩, hvC⟩)]
            · rintro ⟨e', ⟨⟨he', hve'⟩, hce'⟩, rfl⟩
              refine ⟨⟨?_, Sym2.mem_map.2 ⟨⟨⟨v, hvr⟩, hvC⟩, hve', rfl⟩⟩,
                by rw [hcol_C C e']; exact hce'⟩
              induction e' using Sym2.ind with
              | _ a b => exact he'
          rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ Sym2.map.injective hιC_inj hab)]
          exact (isProperSimpleWeightedColoring_iff _ _ _).1 (hcolC_prop C) ⟨⟨v, hvr⟩, hvC⟩ c
    · intro e he
      by_cases hre : r ∈ e
      · have hinc : e ∈ G.incidenceFinset r := G.mem_incidenceFinset.2 ⟨he, hre⟩
        rw [hcol_r e hinc]
        exact hpre_lt e hinc
      · induction e using Sym2.ind with
        | _ x y =>
          have hxr : x ≠ r := fun h ↦ hre (h ▸ Sym2.mem_mk_left x y)
          have hyr : y ≠ r := fun h ↦ hre (h ▸ Sym2.mem_mk_right x y)
          let C := G'.connectedComponentMk ⟨x, hxr⟩
          have hxC : (⟨x, hxr⟩ : V') ∈ C.supp := rfl
          have hyC : (⟨y, hyr⟩ : V') ∈ C.supp :=
            SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := G') he.symm)
          have h := hcolC_lt C s(⟨⟨x, hxr⟩, hxC⟩, ⟨⟨y, hyr⟩, hyC⟩) he
          rw [← hcol_C C s(⟨⟨x, hxr⟩, hxC⟩, ⟨⟨y, hyr⟩, hyC⟩)] at h
          exact h

/-- **Section 4.1 (Simple Forest / Tree Theorem, `main.tex:328`)**: every finite acyclic simple
graph `G` with unit edge weights and vertex bin bound `m` admits a proper weighted edge coloring
using at most `m` colors (`col e < m` on every edge of `G`). -/
theorem theorem_offline_simple_forest {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, IsUnitWeight (w e))
    {m : ℕ} (hm : HasSimpleVertexBinBound G w m) :
    ∃ col : Sym2 V → ℕ,
      IsProperSimpleWeightedColoring G w col ∧
      ∀ e ∈ G.edgeSet, col e < m := by
  classical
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
  have hGC_acyc : (G.induce C.supp).IsAcyclic := fun v c hc ↦
    hacyc (c.map (SimpleGraph.Embedding.induce C.supp).toHom) (hc.map Subtype.val_injective)
  have hGC_w : ∀ e ∈ (G.induce C.supp).edgeSet, IsUnitWeight (w (Sym2.map Subtype.val e)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact hw _ he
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
  rcases forest_connected_extend (Fintype.card C.supp) rfl hGC_conn hGC_acyc hGC_w hGC_hm r pre
      hpre_lt hpre_prop with ⟨col, _, hprop, hlt⟩
  exact ⟨col, hprop, hlt⟩

end Papers.arxiv_2012_15056
