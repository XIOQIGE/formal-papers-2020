module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SymplecticQuadrangle
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Papers.arxiv_2012_03933.StronglyRegularModels

import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Papers.arxiv_2012_03933.GeneralizedQuadrangles

/-!
# Uniqueness of `srg(9, 4, 1, 2)` and `srg(15, 8, 4, 4)`

Formalization of the uniqueness theorems for the smaller strongly regular graphs in Theorem 2.2
of Nasmith (arXiv:2012.03933):

1. `srg_9_4_1_2_unique`: every strongly regular graph with parameters `(9, 4, 1, 2)` is
   isomorphic to `grid3x3Graph`.
2. `srg_15_8_4_4_unique`: every strongly regular graph with parameters `(15, 8, 4, 4)` is
   isomorphic to `srg15Graph` (the complement of the collinearity graph of `W(2)` / `GQ(2, 2)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open SimpleGraph BlockIncidence

/-! ### Uniqueness of `srg(9, 4, 1, 2)` and `srg(15, 8, 4, 4)` -/

section UniquenessSmall

/-- Graph isomorphism between complements `Gᶜ ≃g Hᶜ` induced by `e : G ≃g H`. -/
def srgCompl_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ :=
  ⟨e.toEquiv, by simp [SimpleGraph.compl_adj, e.injective.eq_iff, e.map_rel_iff]⟩

private lemma fin3_enum {α : Type*} {s : Finset α} (hs : s.card = 3) :
    ∃ f : Fin 3 ↪ α, ∀ x, x ∈ s ↔ ∃ i, f i = x := by
  classical
  let e : Fin 3 ≃ s := (Fintype.equivFinOfCardEq (by simp [hs])).symm
  exact ⟨⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩,
    fun x ↦ ⟨fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ (e i).2⟩⟩

/-- Uniqueness of `srg(9, 4, 1, 2)`: every strongly regular graph with parameters `(9, 4, 1, 2)`
is isomorphic to `grid3x3Graph`. -/
theorem srg_9_4_1_2_unique {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSRGWith 9 4 1 2) : Nonempty (G ≃g grid3x3Graph) := by
  classical
  obtain ⟨hQ, hcol, _⟩ := isGeneralizedQuadrangle_triangles_of_isSRGWith (t := 1) hG
  let blocks : {T : Finset V // G.IsNClique 3 T} → Finset V := Subtype.val
  have _ : IsGeneralizedQuadrangle blocks 2 1 := hQ
  have hsec : ∀ {p L₀}, p ∈ blocks L₀ → ∃! L₁, L₁ ≠ L₀ ∧ p ∈ blocks L₁ := fun {p L₀} hp ↦ by
    obtain ⟨L₁, hL⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr hp), hQ.card_pointPencil p])
    have hm := Finset.mem_erase.mp (hL ▸ Finset.mem_singleton_self L₁)
    exact ⟨L₁, ⟨hm.1, (mem_pointPencil blocks).mp hm.2⟩, fun L₂ ⟨hne, hp₂⟩ ↦
      Finset.mem_singleton.mp
        (hL ▸ Finset.mem_erase.mpr ⟨hne, (mem_pointPencil blocks).mpr hp₂⟩)⟩
  have hdisj : ∀ {L₀} {f : Fin 3 ↪ V} (hf : ∀ i, f i ∈ blocks L₀), ∀ i₁ i₂, i₁ ≠ i₂ →
      Disjoint (blocks (hsec (hf i₁)).choose) (blocks (hsec (hf i₂)).choose) := by
    intro L₀ f hf i₁ i₂ hne; rw [Finset.disjoint_left]; intro z hz₁ hz₂
    let M := fun i ↦ (hsec (hf i)).choose
    have hM : ∀ i, M i ≠ L₀ ∧ f i ∈ blocks (M i) := fun i ↦ (hsec (hf i)).choose_spec.1
    have hzf : z ≠ f i₁ := fun he ↦ (hM i₂).1 <| IsGeneralizedQuadrangle.line_eq_of_mem
      (blocks := blocks) (s := 2) (t := 1) (f.injective.ne hne) (he ▸ hz₂) (hM i₂).2
      (hf i₁) (hf i₂)
    have hzL : z ∉ blocks L₀ :=
      fun h ↦ hzf (hQ.inter_lines_subsingleton (hM i₁).1 ⟨(hM i₁).2, hf i₁⟩ ⟨hz₁, h⟩).symm
    exact hne <| f.injective <| (hQ.existsUnique_collinear_on_line z L₀ hzL).unique
      ⟨hf i₁, M i₁, hz₁, (hM i₁).2⟩ ⟨hf i₂, M i₂, hz₂, (hM i₂).2⟩
  obtain ⟨R₀, _⟩ := hQ.lines_nonempty; obtain ⟨r, hr⟩ := fin3_enum (hQ.card_lines R₀)
  have hrm : ∀ j, r j ∈ blocks R₀ := fun j ↦ (hr (r j)).mpr ⟨j, rfl⟩
  let C := fun j ↦ (hsec (hrm j)).choose
  have hCd : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (blocks (C j₁)) (blocks (C j₂)) := hdisj hrm
  obtain ⟨c, hc⟩ := fin3_enum (hQ.card_lines (C 0))
  have hcm : ∀ i, c i ∈ blocks (C 0) := fun i ↦ (hc (c i)).mpr ⟨i, rfl⟩
  let R := fun i ↦ (hsec (hcm i)).choose
  have hR : ∀ i, R i ≠ C 0 ∧ c i ∈ blocks (R i) := fun i ↦ (hsec (hcm i)).choose_spec.1
  have hRd : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (blocks (R i₁)) (blocks (R i₂)) := hdisj hcm
  have hRC : ∀ i j, R i ≠ C j := fun i j he ↦ if hj : j = 0 then (hR i).1 (hj ▸ he) else
    Finset.disjoint_left.mp (hCd 0 j (Ne.symm hj)) (hcm i) (by rw [← he]; exact (hR i).2)
  have hinter : ∀ i j, ∃! z, z ∈ blocks (R i) ∧ z ∈ blocks (C j) := fun i j ↦ by
    have hex : ∃ z, z ∈ blocks (R i) ∧ z ∈ blocks (C j) := by
      by_cases hj : j = 0; · exact ⟨c i, (hR i).2, hj ▸ hcm i⟩
      obtain ⟨z, ⟨hzC, L, hcL, hzL⟩, _⟩ := hQ.existsUnique_collinear_on_line (c i) (C j)
        (fun h ↦ Finset.disjoint_left.mp (hCd 0 j (Ne.symm hj)) (hcm i) h)
      have hLC : L ≠ C 0 := fun he ↦
        Finset.disjoint_left.mp (hCd 0 j (Ne.symm hj)) (by rw [← he]; exact hzL) hzC
      have hLR : L = R i := (hsec (hcm i)).choose_spec.2 L ⟨hLC, hcL⟩
      exact ⟨z, hLR ▸ hzL, hzC⟩
    exact ⟨hex.choose, hex.choose_spec,
      fun _ hw ↦ hQ.inter_lines_subsingleton (hRC i j) hw hex.choose_spec⟩
  let g : Fin 3 × Fin 3 → V := fun p ↦ (hinter p.1 p.2).choose
  have hg (p) : g p ∈ blocks (R p.1) ∧ g p ∈ blocks (C p.2) := (hinter p.1 p.2).choose_spec.1
  have hgi : Function.Injective g := fun p q hpq ↦ Prod.ext
    (by_contra fun h ↦ Finset.disjoint_left.mp (hRd p.1 q.1 h) (hg p).1 (hpq ▸ (hg q).1))
    (by_contra fun h ↦ Finset.disjoint_left.mp (hCd p.2 q.2 h) (hg p).2 (hpq ▸ (hg q).2))
  let eV : Fin 3 × Fin 3 ≃ V := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi, by rw [hG.card]; decide⟩)
  refine ⟨({ toEquiv := eV, map_rel_iff' := fun {p q} ↦ ?_ } : grid3x3Graph ≃g G).symm⟩
  rw [← hcol, collinearityGraph_adj, grid3x3Graph_adj]
  refine ⟨fun ⟨hne, L, hpL, hqL⟩ ↦ ⟨fun h ↦ hne (congrArg eV h), ?_⟩,
    fun ⟨hne, hrc⟩ ↦ ⟨eV.injective.ne hne, hrc.elim
      (fun h ↦ ⟨R p.1, (hg p).1, h ▸ (hg q).1⟩) (fun h ↦ ⟨C p.2, (hg p).2, h ▸ (hg q).2⟩)⟩⟩
  by_cases hLR : L = R p.1
  · exact Or.inl (by_contra fun h ↦
      Finset.disjoint_left.mp (hRd p.1 q.1 h) (by rw [← hLR]; exact hqL) (hg q).1)
  · have hLC := (hsec (hg p).1).unique ⟨hLR, hpL⟩ ⟨(hRC p.1 p.2).symm, (hg p).2⟩
    exact Or.inr (by_contra fun h ↦
      Finset.disjoint_left.mp (hCd p.2 q.2 h) (by rw [← hLC]; exact hqL) (hg q).2)

private def gq22ModelGraph : SimpleGraph ((Fin 3 × Fin 3) ⊕ Equiv.Perm (Fin 3)) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inl q => p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
    | Sum.inl p, Sum.inr σ | Sum.inr σ, Sum.inl p => σ p.1 = p.2
    | Sum.inr σ, Sum.inr τ => σ ≠ τ ∧ ∃ i, σ i = τ i
  symm := ⟨fun u v ↦ by rcases u with p | σ <;> rcases v with q | τ <;> simp only; exacts
    [fun h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩, id, id, fun ⟨h, i, e⟩ ↦ ⟨h.symm, i, e.symm⟩]⟩
  loopless := ⟨fun u ↦ by rcases u with p | σ <;> simp⟩

private lemma iso_gq22ModelGraph_of_isSRGWith {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.IsSRGWith 15 6 1 3) : Nonempty (H ≃g gq22ModelGraph) := by
  classical
  obtain ⟨hQ, hcol, hcardL⟩ := isGeneralizedQuadrangle_triangles_of_isSRGWith (t := 2) hH
  let blocks : {T : Finset V // H.IsNClique 3 T} → Finset V := Subtype.val
  have _ : IsGeneralizedQuadrangle blocks 2 2 := hQ
  have huniq : ∀ {x L a b}, x ∉ blocks L → a ∈ blocks L → b ∈ blocks L →
      Collinear blocks x a → Collinear blocks x b → a = b := fun {x L _ _} hx ha hb h1 h2 ↦
    (hQ.existsUnique_collinear_on_line x L hx).unique ⟨ha, h1⟩ ⟨hb, h2⟩
  obtain ⟨R₀, _⟩ := hQ.lines_nonempty; obtain ⟨r, hr⟩ := fin3_enum (hQ.card_lines R₀)
  have hrm : ∀ j, r j ∈ blocks R₀ := fun j ↦ (hr (r j)).mpr ⟨j, rfl⟩
  obtain ⟨R₁, hR₀₁⟩ : ∃ R₁, Disjoint (blocks R₀) (blocks R₁) := by
    by_contra hno; push Not at hno
    have hsub : Finset.univ ⊆ (blocks R₀).biUnion (pointPencil blocks) := fun L _ ↦ by
      obtain ⟨x, hx₀, hxL⟩ := Finset.not_disjoint_iff.mp (hno L)
      exact Finset.mem_biUnion.mpr ⟨x, hx₀, (mem_pointPencil blocks).mpr hxL⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum : ∑ x ∈ blocks R₀, (pointPencil blocks x).card = 9 := by
      rw [Finset.sum_congr rfl fun x _ ↦ hQ.card_pointPencil x, Finset.sum_const,
        hQ.card_lines R₀]; rfl
    rw [Finset.card_univ, hcardL, hsum] at hle; omega
  have hrn₁ : ∀ j, r j ∉ blocks R₁ := fun j h ↦ Finset.disjoint_left.mp hR₀₁ (hrm j) h
  let c := fun j ↦ (hQ.existsUnique_collinear_on_line (r j) R₁ (hrn₁ j)).choose
  have hcs : ∀ j, c j ∈ blocks R₁ ∧ Collinear blocks (r j) (c j) :=
    fun j ↦ (hQ.existsUnique_collinear_on_line (r j) R₁ (hrn₁ j)).choose_spec.1
  let C := fun j ↦ (hcs j).2.choose
  have hC : ∀ j, r j ∈ blocks (C j) ∧ c j ∈ blocks (C j) := fun j ↦ (hcs j).2.choose_spec
  have hCR₀ : ∀ j, C j ≠ R₀ := fun j he ↦ Finset.disjoint_left.mp hR₀₁ (he ▸ (hC j).2) (hcs j).1
  have hCR₁ : ∀ j, C j ≠ R₁ := fun j he ↦ hrn₁ j (he ▸ (hC j).1)
  have hc_inj : Function.Injective c := fun j₁ j₂ he ↦ by_contra fun hne ↦ hne <| r.injective <|
    huniq (fun h ↦ Finset.disjoint_right.mp hR₀₁ (hcs j₁).1 h) (hrm j₁) (hrm j₂)
      ⟨C j₁, (hC j₁).2, (hC j₁).1⟩ ⟨C j₂, he ▸ (hC j₂).2, (hC j₂).1⟩
  have hc_surj : ∀ y ∈ blocks R₁, ∃ j, c j = y := fun y hy ↦ by
    obtain ⟨x, ⟨hxR₀, hcyx⟩, _⟩ :=
      hQ.existsUnique_collinear_on_line y R₀ (fun h ↦ Finset.disjoint_right.mp hR₀₁ hy h)
    obtain ⟨j, rfl⟩ := (hr x).mp hxR₀
    exact ⟨j, (huniq (hrn₁ j) hy (hcs j).1 hcyx.symm (hcs j).2).symm⟩
  have hCd : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (blocks (C j₁)) (blocks (C j₂)) := by
    intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro z hz₁ hz₂
    have hzr : z ∉ blocks R₀ := fun hzR ↦ hne <| r.injective <|
      (hQ.inter_lines_subsingleton (hCR₀ j₁) ⟨hz₁, hzR⟩ ⟨(hC j₁).1, hrm j₁⟩).symm.trans
        (hQ.inter_lines_subsingleton (hCR₀ j₂) ⟨hz₂, hzR⟩ ⟨(hC j₂).1, hrm j₂⟩)
    exact hne <| r.injective <| huniq hzr (hrm j₁) (hrm j₂)
      ⟨C j₁, hz₁, (hC j₁).1⟩ ⟨C j₂, hz₂, (hC j₂).1⟩
  have hmex : ∀ j, ∃! m : V, m ∈ blocks (C j) ∧ m ≠ r j ∧ m ≠ c j := fun j ↦
    existsUnique_third (hQ.card_lines (C j)) (hC j).1 (hC j).2 fun h ↦ hrn₁ j (h ▸ (hcs j).1)
  let m := fun j ↦ (hmex j).choose
  have hm : ∀ j, m j ∈ blocks (C j) ∧ m j ≠ r j ∧ m j ≠ c j := fun j ↦ (hmex j).choose_spec.1
  have hmn₀ : ∀ j, m j ∉ blocks R₀ :=
    fun j h ↦ (hm j).2.1 <| hQ.inter_lines_subsingleton (hCR₀ j) ⟨(hm j).1, h⟩ ⟨(hC j).1, hrm j⟩
  have hmn₁ : ∀ j, m j ∉ blocks R₁ := fun j h ↦
    (hm j).2.2 <| hQ.inter_lines_subsingleton (hCR₁ j) ⟨(hm j).1, h⟩ ⟨(hC j).2, (hcs j).1⟩
  have hcm01 : Collinear blocks (m 0) (m 1) := by
    obtain ⟨z, ⟨hzC1, h0z⟩, _⟩ := hQ.existsUnique_collinear_on_line (m 0) (C 1)
      (fun h ↦ Finset.disjoint_left.mp (hCd 0 1 (by decide)) (hm 0).1 h)
    have hz1 : z = m 1 := (hmex 1).choose_spec.2 z ⟨hzC1,
      fun h ↦ (by decide : (1 : Fin 3) ≠ 0) <| r.injective <|
        huniq (hmn₀ 0) (hrm 1) (hrm 0) (h ▸ h0z) ⟨C 0, (hm 0).1, (hC 0).1⟩,
      fun h ↦ (by decide : (1 : Fin 3) ≠ 0) <| hc_inj <|
        huniq (hmn₁ 0) (hcs 1).1 (hcs 0).1 (h ▸ h0z) ⟨C 0, (hm 0).1, (hC 0).2⟩⟩
    exact hz1 ▸ h0z
  let R₂ := hcm01.choose; have hR₂01 : m 0 ∈ blocks R₂ ∧ m 1 ∈ blocks R₂ := hcm01.choose_spec
  have hR₂m2 : m 2 ∈ blocks R₂ := by
    obtain ⟨z, ⟨hzR, hz0, hz1⟩, _⟩ := existsUnique_third (hQ.card_lines R₂) hR₂01.1 hR₂01.2
      fun h ↦ Finset.disjoint_left.mp (hCd 0 1 (by decide)) (hm 0).1 (h ▸ (hm 1).1)
    have hstep : ∀ {L} {f : Fin 3 → V}, (∀ j, f j ∈ blocks L) → Function.Injective f →
        (∀ j, f j ∈ blocks (C j)) → (∀ j, m j ∉ blocks L) → (∀ w ∈ blocks L, ∃ j, f j = w) →
        Disjoint (blocks R₂) (blocks L) ∧ Collinear blocks z (f 2) :=
      fun {L f} hfL hfi hfC hmnL hfs ↦ by
        have hdisj : Disjoint (blocks R₂) (blocks L) := by
          rw [Finset.disjoint_left]; intro w hw2 hwL; obtain ⟨j, rfl⟩ := hfs w hwL
          have h0 : j = 0 :=
            hfi <| huniq (hmnL 0) hwL (hfL 0) ⟨R₂, hR₂01.1, hw2⟩ ⟨C 0, (hm 0).1, hfC 0⟩
          have h1 : j = 1 :=
            hfi <| huniq (hmnL 1) hwL (hfL 1) ⟨R₂, hR₂01.2, hw2⟩ ⟨C 1, (hm 1).1, hfC 1⟩
          exact absurd (h0.symm.trans h1) (by decide)
        obtain ⟨x, ⟨hxL, hzx⟩, _⟩ :=
          hQ.existsUnique_collinear_on_line z L (fun h ↦ Finset.disjoint_left.mp hdisj hzR h)
        obtain ⟨j, rfl⟩ := hfs x hxL
        have hj0 : j ≠ 0 := fun h ↦ hz0 <| huniq (fun h' ↦ Finset.disjoint_left.mp hdisj h'
          (hfL 0)) hzR hR₂01.1 (h ▸ hzx.symm) ⟨C 0, hfC 0, (hm 0).1⟩
        have hj1 : j ≠ 1 := fun h ↦ hz1 <| huniq (fun h' ↦ Finset.disjoint_left.mp hdisj h'
          (hfL 1)) hzR hR₂01.2 (h ▸ hzx.symm) ⟨C 1, hfC 1, (hm 1).1⟩
        exact ⟨hdisj, (by fin_cases j <;> [exact absurd rfl hj0; exact absurd rfl hj1; rfl] :
          j = 2) ▸ hzx⟩
    obtain ⟨hd0, hzr2⟩ := hstep hrm r.injective (fun j ↦ (hC j).1) hmn₀ (fun w hw ↦ (hr w).mp hw)
    obtain ⟨hd1, hzc2⟩ := hstep (fun j ↦ (hcs j).1) hc_inj (fun j ↦ (hC j).2) hmn₁ hc_surj
    have hzC2 : z ∈ blocks (C 2) := IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear
      (blocks := blocks) (s := 2) (t := 2) (fun h : r 2 = c 2 ↦ hrn₁ 2 (h ▸ (hcs 2).1))
      (hC 2).1 (hC 2).2 hzr2 hzc2
    have hzm2 : z = m 2 := (hmex 2).choose_spec.2 z ⟨hzC2,
      fun h ↦ Finset.disjoint_left.mp hd0 hzR (h ▸ hrm 2),
      fun h ↦ Finset.disjoint_left.mp hd1 hzR (h ▸ (hcs 2).1)⟩
    exact hzm2 ▸ hzR
  let R : Fin 3 → {T : Finset V // H.IsNClique 3 T} := ![R₀, R₁, R₂]
  let g : Fin 3 × Fin 3 → V := fun p ↦ match p.1 with | 0 => r p.2 | 1 => c p.2 | 2 => m p.2
  have hgR : ∀ p, g p ∈ blocks (R p.1) := fun ⟨i, j⟩ ↦ by
    fin_cases i; exacts [hrm j, (hcs j).1, by fin_cases j <;> [exact hR₂01.1;
      exact hR₂01.2; exact hR₂m2]]
  have hgC : ∀ p, g p ∈ blocks (C p.2) := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> [exact (hC j).1; exact (hC j).2; exact (hm j).1]
  have hrc : ∀ j, r j ≠ c j := fun j h ↦ hrn₁ j (h ▸ (hcs j).1)
  have hgi : Function.Injective g := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ he ↦ by
    have hj : j₁ = j₂ := by_contra fun h ↦
      Finset.disjoint_left.mp (hCd j₁ j₂ h) (hgC (i₁, j₁)) (he ▸ hgC (i₂, j₂))
    subst hj; refine Prod.ext ?_ rfl; fin_cases i₁ <;> fin_cases i₂ <;> dsimp [g] at he ⊢
    exacts [absurd he (hrc j₁), absurd he.symm (hm j₁).2.1, absurd he.symm (hrc j₁),
      absurd he.symm (hm j₁).2.2, absurd he (hm j₁).2.1, absurd he (hm j₁).2.2]
  have hR_cov : ∀ i, blocks (R i) = Finset.univ.image (fun j : Fin 3 ↦ g (i, j)) := fun i ↦
    (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact hgR (i, j))
      (by rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.snd (hgi h)),
        Finset.card_univ, Fintype.card_fin, hQ.card_lines (R i)])).symm
  have hRd : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (blocks (R i₁)) (blocks (R i₂)) := by
    intro i₁ i₂ hne; rw [Finset.disjoint_left]; intro z hz₁ hz₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (hR_cov i₁ ▸ hz₁)
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp (hR_cov i₂ ▸ hz₂)
    exact hne (congrArg Prod.fst (hgi heq.symm))
  let offGrid := {v : V // v ∉ Finset.univ.image g}
  have hoff_nR : ∀ (u : offGrid) i, u.1 ∉ blocks (R i) := fun u i h ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hR_cov i ▸ h)
    exact u.2 (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hj⟩)
  have hoff_nC : ∀ (u : offGrid) j, u.1 ∉ blocks (C j) := fun u j h ↦ by
    have hcov : blocks (C j) = Finset.univ.image (fun i : Fin 3 ↦ g (i, j)) :=
      (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hgC (i, j))
        (by rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst (hgi h)),
          Finset.card_univ, Fintype.card_fin, hQ.card_lines (C j)])).symm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hcov ▸ h)
    exact u.2 (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hi⟩)
  have hproj : ∀ (u : offGrid) i, ∃! j : Fin 3, Collinear blocks u.1 (g (i, j)) := fun u i ↦ by
    obtain ⟨y, ⟨hyR, huy⟩, hyu⟩ := hQ.existsUnique_collinear_on_line u.1 (R i) (hoff_nR u i)
    change y ∈ blocks (R i) at hyR; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hR_cov i ▸ hyR)
    exact ⟨j, huy, fun j' hj' ↦ congrArg Prod.snd (hgi (hyu (g (i, j')) ⟨hgR (i, j'), hj'⟩))⟩
  let σ_fn : offGrid → Fin 3 → Fin 3 := fun u i ↦ (hproj u i).choose
  have hσc (u : offGrid) (i : Fin 3) : Collinear blocks u.1 (g (i, σ_fn u i)) :=
    (hproj u i).choose_spec.1
  let σ : offGrid → Equiv.Perm (Fin 3) := fun u ↦ Equiv.ofBijective (σ_fn u)
    (Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦ by_contra fun hne ↦
      hoff_nC u (σ_fn u i₁) <| IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear
        (blocks := blocks) (s := 2) (t := 2) (fun h ↦ hne (congrArg Prod.fst (hgi h)))
        (hgC (i₁, σ_fn u i₁)) (hgC (i₂, σ_fn u i₁)) (hσc u i₁) (heq ▸ hσc u i₂))
  have hRC : ∀ i j, R i ≠ C j := fun i j he ↦
    Finset.disjoint_left.mp (hCd (j + 1) j ((by decide : ∀ k : Fin 3, k + 1 ≠ k) j))
      (hgC (i, j + 1)) (he ▸ hgR (i, j + 1))
  have hthird : ∀ p, ∃! L, L ∈ pointPencil blocks (g p) ∧ L ≠ R p.1 ∧ L ≠ C p.2 :=
    fun p ↦ existsUnique_third (hQ.card_pointPencil (g p))
      ((mem_pointPencil blocks).mpr (hgR p)) ((mem_pointPencil blocks).mpr (hgC p)) (hRC p.1 p.2)
  let T3 := fun p ↦ (hthird p).choose
  have hT3 (p) : g p ∈ blocks (T3 p) := (mem_pointPencil blocks).mp (hthird p).choose_spec.1.1
  have hT3_ne : ∀ {i₁ i₂ j₁ j₂}, i₁ ≠ i₂ → j₁ ≠ j₂ → T3 (i₁, j₁) ≠ T3 (i₂, j₂) :=
    fun {i₁ i₂ j₁ j₂} hi hj heq ↦ hj <| congrArg Prod.snd <| hgi <| huniq
      (fun h ↦ Finset.disjoint_left.mp (hRd i₁ i₂ hi) (hgR (i₁, j₁)) h)
      (hgR (i₂, j₁)) (hgR (i₂, j₂)) ⟨C j₁, hgC (i₁, j₁), hgC (i₂, j₁)⟩
      ⟨T3 (i₁, j₁), hT3 (i₁, j₁), heq ▸ hT3 (i₂, j₂)⟩
  have hmem_T3 : ∀ (u : offGrid) i, u.1 ∈ blocks (T3 (i, σ u i)) := fun u i ↦ by
    obtain ⟨L, huL, hgL⟩ := hσc u i
    have hL : L = T3 (i, σ u i) := (hthird (i, σ u i)).choose_spec.2 L
      ⟨(mem_pointPencil blocks).mpr hgL,
        fun h ↦ hoff_nR u i (h ▸ huL), fun h ↦ hoff_nC u (σ u i) (h ▸ huL)⟩
    exact hL ▸ huL
  have hσi : Function.Injective σ := fun u v huv ↦ Subtype.ext <| by_contra fun hne ↦
    hne <| hQ.inter_lines_subsingleton
      (hT3_ne (by decide : (0 : Fin 3) ≠ 1) ((σ u).injective.ne (by decide)))
      ⟨hmem_T3 u 0, hmem_T3 u 1⟩ ⟨huv ▸ hmem_T3 v 0, huv ▸ hmem_T3 v 1⟩
  let eOff : offGrid ≃ Equiv.Perm (Fin 3) := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσi, by
      change Fintype.card {v : V // v ∉ Finset.univ.image g} = Fintype.card (Equiv.Perm (Fin 3))
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_of_injective _ hgi,
        hH.card]; decide⟩)
  let phi : (Fin 3 × Fin 3) ⊕ Equiv.Perm (Fin 3) → V := Sum.elim g (fun τ ↦ (eOff.symm τ).1)
  have hphi_inj : Function.Injective phi := fun a b hab ↦ by
    rcases a with p | τ <;> rcases b with q | ρ
    · exact congrArg Sum.inl (hgi hab)
    · exact absurd (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hab⟩) (eOff.symm ρ).2
    · exact absurd (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hab.symm⟩) (eOff.symm τ).2
    · exact congrArg Sum.inr (eOff.symm.injective (Subtype.ext hab))
  let eAll : (Fin 3 × Fin 3) ⊕ Equiv.Perm (Fin 3) ≃ V := Equiv.ofBijective phi
    ((Fintype.bijective_iff_injective_and_card phi).mpr ⟨hphi_inj, by rw [hH.card]; decide⟩)
  have hgo : ∀ p τ, Collinear blocks (eOff.symm τ).1 (g p) ↔ τ p.1 = p.2 := fun p τ ↦ by
    have hfn : σ_fn (eOff.symm τ) p.1 = τ p.1 :=
      congrFun (congrArg DFunLike.coe (eOff.apply_symm_apply τ)) p.1
    exact ⟨fun hc ↦ hfn.symm.trans ((hproj (eOff.symm τ) p.1).choose_spec.2 p.2 hc).symm,
      fun h ↦ by have := hσc (eOff.symm τ) p.1; rwa [hfn, h] at this⟩
  have h_in_off (p) (ρ) :
      H.Adj (g p) (eOff.symm ρ).1 ↔ gq22ModelGraph.Adj (Sum.inl p) (Sum.inr ρ) := by
    rw [← hcol, collinearityGraph_adj]
    have hne : g p ≠ (eOff.symm ρ).1 :=
      fun h ↦ (eOff.symm ρ).2 (h ▸ Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    exact ⟨fun ⟨_, hc⟩ ↦ (hgo p ρ).mp hc.symm, fun h ↦ ⟨hne, ((hgo p ρ).mpr h).symm⟩⟩
  refine ⟨({ toEquiv := eAll, map_rel_iff' := fun {a b} ↦ ?_ } : gq22ModelGraph ≃g H).symm⟩
  rcases a with p | τ <;> rcases b with q | ρ <;>
    simp only [eAll, Equiv.ofBijective_apply, phi, Sum.elim_inl, Sum.elim_inr]
  · rw [← hcol, collinearityGraph_adj]
    refine ⟨fun ⟨hne, L, hpL, hqL⟩ ↦ ⟨fun h ↦ hne (congrArg g h), ?_⟩,
      fun ⟨hne, hrc⟩ ↦ ⟨hgi.ne hne, hrc.elim
        (fun h ↦ ⟨R p.1, hgR p, h ▸ hgR q⟩) (fun h ↦ ⟨C p.2, hgC p, h ▸ hgC q⟩)⟩⟩
    by_cases hLR : L = R p.1
    · exact Or.inl (by_contra fun h ↦ Finset.disjoint_left.mp (hRd p.1 q.1 h) (hLR ▸ hqL) (hgR q))
    · by_cases hLC : L = C p.2
      · exact Or.inr (by_contra fun h ↦
          Finset.disjoint_left.mp (hCd p.2 q.2 h) (hLC ▸ hqL) (hgC q))
      · have hqR : q.1 ≠ p.1 := fun h ↦ hLR <| IsGeneralizedQuadrangle.line_eq_of_mem
          (blocks := blocks) (s := 2) (t := 2) hne hpL hqL (hgR p) (h ▸ hgR q)
        have hqC : q.2 ≠ p.2 := fun h ↦ hLC <| IsGeneralizedQuadrangle.line_eq_of_mem
          (blocks := blocks) (s := 2) (t := 2) hne hpL hqL (hgC p) (h ▸ hgC q)
        exact absurd (congrArg (·.2) (hgi <| huniq (fun h ↦ Finset.disjoint_left.mp
          (hRd p.1 q.1 hqR.symm) (hgR p) h) (hgR q) (hgR (q.1, p.2)) ⟨L, hpL, hqL⟩
          ⟨C p.2, hgC p, hgC (q.1, p.2)⟩)) hqC
  · exact h_in_off p ρ
  · rw [H.adj_comm, gq22ModelGraph.adj_comm]; exact h_in_off q τ
  · rw [← hcol, collinearityGraph_adj]
    let u := eOff.symm τ; let v := eOff.symm ρ
    have hτ : σ u = τ := eOff.apply_symm_apply τ; have hρ : σ v = ρ := eOff.apply_symm_apply ρ
    have hu_T3 : ∀ i, u.1 ∈ blocks (T3 (i, τ i)) := fun i ↦ by rw [← hτ]; exact hmem_T3 u i
    have hv_T3 : ∀ i, v.1 ∈ blocks (T3 (i, ρ i)) := fun i ↦ by rw [← hρ]; exact hmem_T3 v i
    refine ⟨fun ⟨hne, L, huL, hvL⟩ ↦ ⟨fun h ↦ hne (congrArg (fun x ↦ (eOff.symm x).1) h), ?_⟩,
      fun ⟨hne, i, hi⟩ ↦ ⟨fun h ↦ hne (by
          have huv : u = v := Subtype.ext h
          rw [← hτ, ← hρ, huv]),
        T3 (i, τ i), hu_T3 i, hi ▸ hv_T3 i⟩⟩
    have hT_sub : (Finset.univ.image fun i : Fin 3 ↦ T3 (i, τ i)) = pointPencil blocks u.1 :=
      Finset.eq_of_subset_of_card_le (fun M hM ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM
        exact (mem_pointPencil blocks).mpr (hu_T3 i))
        (by rw [hQ.card_pointPencil u.1, Finset.card_image_of_injective _ fun i₁ i₂ heq ↦
          by_contra fun h ↦ hT3_ne h (τ.injective.ne h) heq, Finset.card_univ, Fintype.card_fin])
    obtain ⟨i, _, hLi⟩ := Finset.mem_image.mp (hT_sub.symm ▸ (mem_pointPencil blocks).mpr huL)
    exact ⟨i, ((hgo (i, τ i) ρ).mp ⟨L, hvL, hLi ▸ hT3 (i, τ i)⟩).symm⟩

/-- Uniqueness of `srg(15, 8, 4, 4)`: every strongly regular graph with parameters `(15, 8, 4, 4)`
is isomorphic to `srg15Graph`. -/
theorem srg_15_8_4_4_unique {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSRGWith 15 8 4 4) : Nonempty (G ≃g srg15Graph) := by
  classical
  obtain ⟨e₁⟩ := iso_gq22ModelGraph_of_isSRGWith (by simpa using hG.compl : Gᶜ.IsSRGWith 15 6 1 3)
  obtain ⟨e₂⟩ := iso_gq22ModelGraph_of_isSRGWith
    (by simpa using isSRGWith_collinearityGraph_symplecticW2)
  have eG : Gᶜᶜ ≃g (collinearityGraph symplecticW2Lines)ᶜ := srgCompl_iso (e₁.trans e₂.symm)
  rw [compl_compl, ← srg15Graph_def] at eG; exact ⟨eG⟩

end UniquenessSmall

end Papers.arxiv_2012_03933
