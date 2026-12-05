module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08390.QuadraticFormSeeds

import Mathlib.Tactic.Ring

/-!
# Ramsey Subgraph-Freeness Properties of `VO^-(6, 2)`

Algebraic proofs that `VO^-(6, 2)` (`SRG(64, 27, 10, 12)`) contains no `(K_5 - e)` subgraph and
that its complement contains no `(K_7 - e)` subgraph, witnessing `R(K_5 - e, K_7 - e) ≥ 65` in
Section 3.5 of Ferdinand Ihringer, *Switching for Small Strongly Regular Graphs*
(`arXiv:2012.08390`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2012.08390».voMinusSixTwoGraph_k5_sub_edge_free`: every `5`-subset of vertices in
  `VO^-(6, 2)` spans strictly fewer than `9` edges (`18` ordered adjacent pairs).
- `Papers.«arxiv-2012.08390».voMinusSixTwoGraph_compl_k7_sub_edge_free`: every `7`-subset of
  vertices in `VO^-(6, 2)` spans at least `2` edges (`3 ≤` ordered adjacent pairs), so its
  complement is `(K_7 - e)`-free.
-/

public section

namespace Papers.arxiv_2012_08390

open Finset SimpleGraph

section VORamsey

private def inducedEdgePairs {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).card

private lemma inducedEdgePairs_eq_sum {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgePairs G S = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  rw [inducedEdgePairs, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm

private lemma exists_high_deg_of_lt_inducedEdgePairs {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (d : ℕ)
    (h : S.card * d < inducedEdgePairs G S) :
    ∃ u ∈ S, d + 1 ≤ (S.filter (G.Adj u)).card := by
  by_contra! hall
  have hsum : ∑ u ∈ S, (S.filter (G.Adj u)).card ≤ ∑ _ ∈ S, d :=
    Finset.sum_le_sum fun u hu ↦ Nat.lt_succ_iff.mp (hall u hu)
  rw [← inducedEdgePairs_eq_sum, Finset.sum_const, smul_eq_mul] at hsum; omega

private lemma exists_low_deg_of_inducedEdgePairs_lt {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (d : ℕ)
    (h : inducedEdgePairs G S < S.card * (d + 1)) :
    ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ d := by
  by_contra! hall
  have hsum : ∑ _ ∈ S, (d + 1) ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card :=
    Finset.sum_le_sum fun u hu ↦ hall u hu
  rw [← inducedEdgePairs_eq_sum, Finset.sum_const, smul_eq_mul] at hsum; omega

private lemma inducedEdgePairs_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {u : V} (hu : u ∈ S) :
    inducedEdgePairs G (S.erase u) + 2 * (S.filter (G.Adj u)).card = inducedEdgePairs G S := by
  have hsplit : (S ×ˢ S).filter (fun p ↦ G.Adj p.1 p.2) =
      (((S.erase u) ×ˢ (S.erase u)).filter (fun p ↦ G.Adj p.1 p.2)) ∪
      (((S.filter (G.Adj u)).image (fun v ↦ (u, v))) ∪
       ((S.filter (G.Adj u)).image (fun v ↦ (v, u)))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨haS, hbS⟩, hab⟩
      by_cases hau : a = u
      · subst hau; exact Or.inr (Or.inl ⟨b, ⟨hbS, hab⟩, rfl, rfl⟩)
      · by_cases hbu : b = u
        · subst hbu; exact Or.inr (Or.inr ⟨a, ⟨haS, G.symm.symm _ _ hab⟩, rfl, rfl⟩)
        · exact Or.inl ⟨⟨⟨hau, haS⟩, ⟨hbu, hbS⟩⟩, hab⟩
    · rintro (⟨⟨⟨_, haS⟩, ⟨_, hbS⟩⟩, hab⟩ | ⟨v, ⟨hvS, huv⟩, rfl, rfl⟩ |
        ⟨v, ⟨hvS, huv⟩, rfl, rfl⟩)
      · exact ⟨⟨haS, hbS⟩, hab⟩
      · exact ⟨⟨hu, hvS⟩, huv⟩
      · exact ⟨⟨hvS, hu⟩, G.symm.symm _ _ huv⟩
  have hdisj1 : Disjoint (((S.erase u) ×ˢ (S.erase u)).filter (fun p ↦ G.Adj p.1 p.2))
      (((S.filter (G.Adj u)).image (fun v ↦ (u, v))) ∪
       ((S.filter (G.Adj u)).image (fun v ↦ (v, u)))) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h1
    simp only [Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at h2
    rcases h2 with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
    · exact h1.1.1.1 rfl
    · exact h1.1.2.1 rfl
  have hdisj2 : Disjoint ((S.filter (G.Adj u)).image (fun v ↦ (u, v)))
      ((S.filter (G.Adj u)).image (fun v ↦ (v, u))) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨v₁, hv₁, h1'⟩
    rcases Finset.mem_image.mp h2 with ⟨v₂, _, h2'⟩
    cases h1'; cases h2'; exact G.loopless.irrefl u (Finset.mem_filter.mp hv₁).2
  rw [inducedEdgePairs, inducedEdgePairs, hsplit, Finset.card_union_of_disjoint hdisj1,
    Finset.card_union_of_disjoint hdisj2,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]; omega

private lemma inducedEdgePairs_image_sub (a : Fin 6 → ZMod 2) (S : Finset (Fin 6 → ZMod 2))
    [DecidableRel voMinusSixTwoGraph.Adj] :
    inducedEdgePairs voMinusSixTwoGraph (S.image (· - a)) =
      inducedEdgePairs voMinusSixTwoGraph S := by
  rw [inducedEdgePairs, inducedEdgePairs]
  refine Finset.card_bij (fun p _ ↦ (p.1 + a, p.2 + a))
    (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (add_right_cancel (Prod.mk.inj h).1)
      (add_right_cancel (Prod.mk.inj h).2))
    (fun q hq ↦ ?_)
  · rcases p with ⟨p1, p2⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    rcases hp with ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hadj⟩
    refine ⟨⟨by simpa using hx, by simpa using hy⟩, ?_⟩
    simpa [voMinusSixTwoGraph_adj_iff, sub_add_cancel, sub_sub_sub_cancel_right] using hadj
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
    rcases hq with ⟨⟨hx, hy⟩, hadj⟩
    refine ⟨(q.1 - a, q.2 - a), ⟨⟨⟨q.1, hx, rfl⟩, ⟨q.2, hy, rfl⟩⟩, ?_⟩,
      Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)⟩
    simpa [voMinusSixTwoGraph_adj_iff, sub_sub_sub_cancel_right] using hadj

private lemma forall_adj_of_filter_card {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) {u : V} (hu : u ∈ A)
    (hcard : A.card - 1 ≤ (A.filter (G.Adj u)).card) :
    ∀ v ∈ A.erase u, G.Adj u v := by
  have hsub : A.filter (G.Adj u) = A.erase u := by
    refine Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ G.loopless.irrefl u (h ▸ (Finset.mem_filter.mp hx).2),
          (Finset.mem_filter.mp hx).1⟩) ?_
    rw [Finset.card_erase_of_mem hu]; exact hcard
  intro v hv; rw [← hsub] at hv; exact (Finset.mem_filter.mp hv).2

private lemma card_filter_adj_le {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) {u : V} (hu : u ∈ A) :
    (A.filter (G.Adj u)).card ≤ A.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem hu]
  exact Finset.card_le_card fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ G.loopless.irrefl u (h ▸ (Finset.mem_filter.mp hx).2),
      (Finset.mem_filter.mp hx).1⟩

private def qMinusVal (x : Fin 6 → ZMod 2) : ZMod 2 :=
  x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5

private lemma qMinusVal_zero : qMinusVal 0 = 0 := by simp [qMinusVal]

private def bMinusForm (x y : Fin 6 → ZMod 2) : ZMod 2 :=
  x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 5 + x 5 * y 4

private lemma vec6_add_self (x : Fin 6 → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

private lemma vec6_neg_eq (x : Fin 6 → ZMod 2) : -x = x := by
  ext i; exact CharTwo.neg_eq _

private lemma qMinusVal_add (x y : Fin 6 → ZMod 2) :
    qMinusVal (x + y) = qMinusVal x + qMinusVal y + bMinusForm x y := by
  simp only [qMinusVal, bMinusForm, Pi.add_apply]
  have hchar : ∀ u : ZMod 2, u + u = 0 := CharTwo.add_self_eq_zero
  have hsq : ∀ u v : ZMod 2, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
    calc (u + v) ^ 2 = u ^ 2 + v ^ 2 + (u * v + u * v) := by ring
      _ = u ^ 2 + v ^ 2 := by rw [hchar, add_zero]
  rw [hsq, hsq]; ring

private lemma qMinusVal_sub (x y : Fin 6 → ZMod 2) :
    qMinusVal (x - y) = qMinusVal x + qMinusVal y + bMinusForm x y := by
  rw [sub_eq_add_neg, vec6_neg_eq, qMinusVal_add]

private lemma bMinusForm_add_left (x y z : Fin 6 → ZMod 2) :
    bMinusForm (x + y) z = bMinusForm x z + bMinusForm y z := by
  simp only [bMinusForm, Pi.add_apply]; ring

private lemma bMinusForm_add_right (x y z : Fin 6 → ZMod 2) :
    bMinusForm x (y + z) = bMinusForm x y + bMinusForm x z := by
  simp only [bMinusForm, Pi.add_apply]; ring

private lemma bMinusForm_symm (x y : Fin 6 → ZMod 2) : bMinusForm x y = bMinusForm y x := by
  simp only [bMinusForm]; ring

private lemma bMinusForm_self (x : Fin 6 → ZMod 2) : bMinusForm x x = 0 := by
  simp only [bMinusForm]
  have hchar : ∀ u : ZMod 2, u + u = 0 := CharTwo.add_self_eq_zero
  calc x 0 * x 1 + x 1 * x 0 + x 2 * x 3 + x 3 * x 2 + x 4 * x 5 + x 5 * x 4 =
      (x 0 * x 1 + x 0 * x 1) + (x 2 * x 3 + x 2 * x 3) + (x 4 * x 5 + x 4 * x 5) := by ring
    _ = 0 := by simp only [hchar]

private lemma bMinusForm_zero_left (y : Fin 6 → ZMod 2) : bMinusForm 0 y = 0 := by
  simp [bMinusForm]

private lemma bMinusForm_zero_right (x : Fin 6 → ZMod 2) : bMinusForm x 0 = 0 := by
  simp [bMinusForm]

private lemma bMinusForm_sum_left {ι : Type*} (S : Finset ι) (g : ι → Fin 6 → ZMod 2)
    (w : Fin 6 → ZMod 2) :
    bMinusForm (∑ i ∈ S, g i) w = ∑ i ∈ S, bMinusForm (g i) w := by
  classical
  induction S using Finset.induction with
  | empty => simp [bMinusForm_zero_left]
  | insert i S hi ih => rw [Finset.sum_insert hi, bMinusForm_add_left, ih, Finset.sum_insert hi]

private lemma bMinusForm_sum_right {ι : Type*} (x : Fin 6 → ZMod 2) (S : Finset ι)
    (g : ι → Fin 6 → ZMod 2) :
    bMinusForm x (∑ i ∈ S, g i) = ∑ i ∈ S, bMinusForm x (g i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [bMinusForm_zero_right]
  | insert i S hi ih => rw [Finset.sum_insert hi, bMinusForm_add_right, ih, Finset.sum_insert hi]

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact False.elim (ha rfl)
  · rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma exists_bMinusForm_ne_zero {w : Fin 6 → ZMod 2} (hw : w ≠ 0) :
    ∃ y : Fin 6 → ZMod 2, bMinusForm y w ≠ 0 := by
  have hi : ∃ i : Fin 6, w i ≠ 0 := by by_contra! hall; exact hw (funext hall)
  rcases hi with ⟨i, hi⟩
  fin_cases i
  · exact ⟨Pi.single 1 1, by simpa [bMinusForm] using hi⟩
  · exact ⟨Pi.single 0 1, by simpa [bMinusForm] using hi⟩
  · exact ⟨Pi.single 3 1, by simpa [bMinusForm] using hi⟩
  · exact ⟨Pi.single 2 1, by simpa [bMinusForm] using hi⟩
  · exact ⟨Pi.single 5 1, by simpa [bMinusForm] using hi⟩
  · exact ⟨Pi.single 4 1, by simpa [bMinusForm] using hi⟩

private lemma voMinus_adj_iff_qMinusVal {x y : Fin 6 → ZMod 2} :
    voMinusSixTwoGraph.Adj x y ↔ x ≠ y ∧ qMinusVal (x - y) = 0 :=
  voMinusSixTwoGraph_adj_iff x y

private lemma voMinus_adj_zero_sub_iff {u v : Fin 6 → ZMod 2} :
    voMinusSixTwoGraph.Adj 0 (v - u) ↔ voMinusSixTwoGraph.Adj u v := by
  rw [voMinus_adj_iff_qMinusVal, voMinus_adj_iff_qMinusVal, zero_sub, neg_sub]
  exact ⟨fun ⟨hne, hq⟩ ↦ ⟨fun h ↦ hne (by rw [h, sub_self]), hq⟩,
    fun ⟨hne, hq⟩ ↦ ⟨fun h ↦ hne (sub_eq_zero.mp h.symm).symm, hq⟩⟩

private lemma voMinus_adj_zero_iff_qMinus {x : Fin 6 → ZMod 2} :
    voMinusSixTwoGraph.Adj 0 x ↔ x ≠ 0 ∧ qMinusVal x = 0 := by
  have hy : (0 : Fin 6 → ZMod 2) - x = x := by
    ext i; rw [zero_sub]; exact CharTwo.neg_eq _
  rw [voMinus_adj_iff_qMinusVal, hy, ne_comm]

private lemma voMinus_adj_of_adj0 {a x : Fin 6 → ZMod 2}
    (ha : voMinusSixTwoGraph.Adj 0 a) (hx : voMinusSixTwoGraph.Adj 0 x) :
    voMinusSixTwoGraph.Adj a x ↔ a ≠ x ∧ bMinusForm a x = 0 := by
  rcases voMinus_adj_zero_iff_qMinus.mp ha with ⟨_, hqa⟩
  rcases voMinus_adj_zero_iff_qMinus.mp hx with ⟨_, hqx⟩
  rw [voMinus_adj_iff_qMinusVal, qMinusVal_sub, hqa, hqx, zero_add, zero_add]

private lemma voMinus_nonadj_of_not_adj0 {x y : Fin 6 → ZMod 2}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : ¬voMinusSixTwoGraph.Adj 0 x)
    (hy : ¬voMinusSixTwoGraph.Adj 0 y) (hxy : x ≠ y) :
    ¬voMinusSixTwoGraph.Adj x y ↔ bMinusForm x y = 1 := by
  have hqx : qMinusVal x = 1 := zmod2_eq_one_of_ne_zero fun h ↦
    hx (voMinus_adj_zero_iff_qMinus.mpr ⟨hx0, h⟩)
  have hqy : qMinusVal y = 1 := zmod2_eq_one_of_ne_zero fun h ↦
    hy (voMinus_adj_zero_iff_qMinus.mpr ⟨hy0, h⟩)
  rw [voMinus_adj_iff_qMinusVal, qMinusVal_sub, hqx, hqy, not_and]
  have hchar : (1 : ZMod 2) + 1 = 0 := rfl
  rw [hchar, zero_add]
  refine ⟨fun h ↦ zmod2_eq_one_of_ne_zero (h hxy), fun h _ ↦ ?_⟩
  rw [h]; decide

private lemma card_qMinusVal_eq_zero :
    #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ qMinusVal x = 0) = 28 :=
  card_voMinus_isotropic

private lemma card_bMinusForm_orth_mul {W : Finset (Fin 6 → ZMod 2)}
    (h0 : (0 : Fin 6 → ZMod 2) ∈ W)
    (hadd : ∀ u ∈ W, ∀ v ∈ W, u + v ∈ W) :
    W.card * #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ ∀ w ∈ W, bMinusForm x w = 0) = 64 := by
  classical
  let Wperp := Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ ∀ w ∈ W, bMinusForm x w = 0
  have heven_x : ∀ x : Fin 6 → ZMod 2,
      2 * #(W.filter fun w ↦ bMinusForm x w = 0) =
        if x ∈ Wperp then 2 * W.card else W.card := by
    intro x
    split_ifs with hx
    · rw [Finset.filter_eq_self.mpr fun w hw ↦ (Finset.mem_filter.mp hx).2 w hw]
    · simp only [Wperp, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hx
      rcases hx with ⟨w₀, hw₀, hxw₀⟩
      have h1 : bMinusForm x w₀ = 1 := zmod2_eq_one_of_ne_zero hxw₀
      have hbij : #(W.filter fun w ↦ bMinusForm x w = 0) =
          #(W.filter fun w ↦ ¬bMinusForm x w = 0) := by
        refine Finset.card_bij (fun w _ ↦ w + w₀) (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ add_right_cancel h) (fun w hw ↦ ?_)
        · rcases Finset.mem_filter.mp hw with ⟨hwW, hxw⟩
          refine Finset.mem_filter.mpr ⟨hadd w hwW w₀ hw₀, ?_⟩
          rw [bMinusForm_add_right, hxw, h1, zero_add]; decide
        · rcases Finset.mem_filter.mp hw with ⟨hwW, hxw⟩
          refine ⟨w + w₀, Finset.mem_filter.mpr ⟨hadd w hwW w₀ hw₀, ?_⟩, by
            rw [add_assoc, vec6_add_self, add_zero]⟩
          rw [bMinusForm_add_right, zmod2_eq_one_of_ne_zero hxw, h1]; rfl
      have hpart :=
        Finset.card_filter_add_card_filter_not (s := W) (p := fun w ↦ bMinusForm x w = 0)
      omega
  have heven_w : ∀ w : Fin 6 → ZMod 2,
      #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ bMinusForm x w = 0) =
        if w = 0 then 64 else 32 := by
    intro w
    split_ifs with hw0
    · subst hw0
      rw [Finset.filter_eq_self.mpr fun x _ ↦ bMinusForm_zero_right x, Finset.card_univ]; decide
    · obtain ⟨y, hy⟩ := exists_bMinusForm_ne_zero hw0
      have hy1 : bMinusForm y w = 1 := zmod2_eq_one_of_ne_zero hy
      have hbij : #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ bMinusForm x w = 0) =
          #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ ¬bMinusForm x w = 0) := by
        refine Finset.card_bij (fun x _ ↦ x + y) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ add_right_cancel h) (fun x hx ↦ ?_)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [bMinusForm_add_left, (Finset.mem_filter.mp hx).2, zero_add]; exact hy
        · refine ⟨x + y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by
            rw [add_assoc, vec6_add_self, add_zero]⟩
          rw [bMinusForm_add_left, zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hx).2, hy1]; rfl
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 6 → ZMod 2))) (p := fun x ↦ bMinusForm x w = 0)
      have huniv : (Finset.univ : Finset (Fin 6 → ZMod 2)).card = 64 := by decide
      omega
  have hlhs : 2 * ∑ x : Fin 6 → ZMod 2, #(W.filter fun w ↦ bMinusForm x w = 0) =
      W.card * (64 + Wperp.card) := by
    rw [Finset.mul_sum]; simp_rw [heven_x]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hcard_split : (Finset.univ : Finset (Fin 6 → ZMod 2)).card = 64 := by decide
    have h1 : #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ x ∈ Wperp) = Wperp.card := by simp
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 6 → ZMod 2))) (p := fun x ↦ x ∈ Wperp)
    rw [h1, hcard_split] at h2
    have hnot : #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ x ∉ Wperp) = 64 - Wperp.card := by
      omega
    rw [h1, hnot]
    calc Wperp.card * (2 * W.card) + (64 - Wperp.card) * W.card =
          W.card * (2 * Wperp.card + (64 - Wperp.card)) := by ring
      _ = W.card * (64 + Wperp.card) := by congr 1; omega
  have hrhs : 2 * ∑ w ∈ W, #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ bMinusForm x w = 0) =
      64 + 64 * W.card := by
    have hsplit : W = insert 0 (W.erase 0) := (Finset.insert_erase h0).symm
    conv_lhs => rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _)]
    have h0' := heven_w 0; simp only [↓reduceIte] at h0'; rw [h0']
    have hrest : ∑ w ∈ W.erase 0,
        #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ bMinusForm x w = 0) = (W.card - 1) * 32 := by
      have hconst : ∑ w ∈ W.erase 0,
          #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ bMinusForm x w = 0) =
          ∑ _w ∈ W.erase 0, 32 :=
        Finset.sum_congr rfl fun w hw ↦ by
          have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
          rw [heven_w w, ite_eq_right_iff.mpr fun h ↦ False.elim (hw0 h)]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem h0, smul_eq_mul]
    rw [hrest]; have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨0, h0⟩; omega
  have hswap : ∑ x : Fin 6 → ZMod 2, #(W.filter fun w ↦ bMinusForm x w = 0) =
      ∑ w ∈ W, #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ bMinusForm x w = 0) := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap, hrhs] at hlhs
  change W.card * Wperp.card = 64
  rw [mul_add, mul_comm W.card 64] at hlhs
  omega

/-! #### Generic `Fin m` Linear-Span Quadratic/Bilinear Algebra Helpers -/

private lemma vec6_span_add {m : ℕ} (v : Fin m → Fin 6 → ZMod 2) (s t : Fin m → ZMod 2) :
    (∑ i : Fin m, (s + t) i • v i) = (∑ i : Fin m, s i • v i) + (∑ i : Fin m, t i • v i) := by
  simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma bMinusForm_vec6_span_of_all_one {m : ℕ} {v : Fin m → Fin 6 → ZMod 2}
    (hv_b : ∀ i j : Fin m, i ≠ j → bMinusForm (v i) (v j) = 1)
    (t : Fin m → ZMod 2) (j : Fin m) :
    bMinusForm (∑ i : Fin m, t i • v i) (v j) = (∑ i : Fin m, t i) - t j := by
  rw [bMinusForm_sum_left]
  have hterm : ∀ i : Fin m, bMinusForm (t i • v i) (v j) = if i = j then 0 else t i := fun i ↦ by
    split_ifs with hij
    · subst hij
      rcases zmod2_eq_zero_or_one (t i) with h | h <;>
        simp [h, bMinusForm_zero_left, bMinusForm_self]
    · rcases zmod2_eq_zero_or_one (t i) with h | h
      · simp [h, bMinusForm_zero_left]
      · simpa [h] using hv_b i j hij
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  have hsub : (Finset.univ.filter fun i : Fin m ↦ i ≠ j) = Finset.univ.erase j := by ext i; simp
  rw [hsub, Finset.sum_erase_eq_sub (Finset.mem_univ j)]

private lemma qMinusVal_vec6_span_of_all_one {m : ℕ} {v : Fin m → Fin 6 → ZMod 2}
    (hv_q : ∀ i : Fin m, qMinusVal (v i) = 1)
    (hv_b : ∀ i j : Fin m, i ≠ j → bMinusForm (v i) (v j) = 1) (t : Fin m → ZMod 2) :
    qMinusVal (∑ i : Fin m, t i • v i) =
      (∑ i : Fin m, t i) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), t i * t j := by
  have hpair : ∀ (S : Finset (Fin m)),
      qMinusVal (∑ i ∈ S, t i • v i) =
        (∑ i ∈ S, t i) + ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), t i * t j := by
    intro S
    classical
    induction S using Finset.induction with
    | empty => simp [qMinusVal_zero]
    | insert a S ha ih =>
      have hqa : qMinusVal (t a • v a) = t a := by
        rcases zmod2_eq_zero_or_one (t a) with h | h
        · simp [h, qMinusVal_zero]
        · simpa [h] using hv_q a
      have hBS' : ∑ j ∈ S, bMinusForm (t a • v a) (t j • v j) = ∑ j ∈ S, t a * t j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hij : a ≠ j := fun heq ↦ ha (heq ▸ hj)
          rcases zmod2_eq_zero_or_one (t a) with ha' | ha'
          · simp [ha', bMinusForm_zero_left]
          · rcases zmod2_eq_zero_or_one (t j) with hj' | hj'
            · simp [hj', bMinusForm_zero_right]
            · simpa [ha', hj'] using hv_b a j hij
      rw [Finset.sum_insert ha, qMinusVal_add, hqa, ih, bMinusForm_sum_right, hBS',
        Finset.sum_insert ha]
      have hlt_a : (insert a S).filter (fun j ↦ a < j) = S.filter (fun j ↦ a < j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj.resolve_left (ne_of_gt hlt), hlt⟩,
          fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩
      have hlt_i : ∀ i ∈ S, (insert a S).filter (fun j ↦ i < j) =
          if i < a then insert a (S.filter (fun j ↦ i < j))
          else S.filter (fun j ↦ i < j) := by
        intro i hi
        split_ifs with hia <;> ext j <;> simp only [Finset.mem_filter, Finset.mem_insert]
        · exact ⟨by rintro ⟨rfl | hj, hij⟩; exacts [Or.inl rfl, Or.inr ⟨hj, hij⟩],
            by rintro (rfl | ⟨hj, hij⟩); exacts [⟨Or.inl rfl, hia⟩, ⟨Or.inr hj, hij⟩]⟩
        · exact ⟨by rintro ⟨rfl | hj, hij⟩; exacts [False.elim (hia hij), ⟨hj, hij⟩],
            by rintro ⟨hj, hij⟩; exact ⟨Or.inr hj, hij⟩⟩
      have hsplitS : ∑ j ∈ S, t a * t j =
          (∑ j ∈ S.filter (fun j ↦ a < j), t a * t j) +
          ∑ j ∈ S.filter (fun j ↦ j < a), t a * t j := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := S) (p := fun j ↦ a < j)]
        congr 1; apply Finset.sum_congr
        · ext j; simp only [Finset.mem_filter, and_congr_right_iff]
          intro hj; exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (fun heq ↦ ha (heq ▸ hj)),
            fun h ↦ not_lt.mpr (le_of_lt h)⟩
        · intro _ _; rfl
      have hsum_rest : ∑ i ∈ S, ∑ j ∈ (insert a S).filter (fun j ↦ i < j), t i * t j =
          (∑ i ∈ S.filter (fun i ↦ i < a), t a * t i) +
          ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), t i * t j := by
        have hite : ∀ i ∈ S,
            ∑ j ∈ (insert a S).filter (fun j ↦ i < j), t i * t j =
              (if i < a then t i * t a else 0) + ∑ j ∈ S.filter (fun j ↦ i < j), t i * t j := by
          intro i hi; rw [hlt_i i hi]; split_ifs with hia
          · rw [Finset.sum_insert (fun h ↦ ha (Finset.mem_filter.mp h).1)]
          · rw [zero_add]
        rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib]
        congr 1; rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [Finset.sum_insert ha, hlt_a, hsum_rest, hsplitS]; ring
  exact hpair Finset.univ

private lemma inj_vec6_span_of_const_eq_zero {m : ℕ} {v : Fin m → Fin 6 → ZMod 2}
    (hv_b : ∀ i j : Fin m, i ≠ j → bMinusForm (v i) (v j) = 1)
    (hconst_zero : (∑ i : Fin m, v i) = 0 → False) :
    Function.Injective (fun t : Fin m → ZMod 2 ↦ ∑ i : Fin m, t i • v i) := by
  intro s t hst
  let f : (Fin m → ZMod 2) → (Fin 6 → ZMod 2) := fun r ↦ ∑ i : Fin m, r i • v i
  have hd : f (s - t) = 0 := by
    have hst' : f s + f t = 0 := by rw [show f s = f t from hst, vec6_add_self]
    have hd0 : s - t = s + t := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg]; rw [CharTwo.neg_eq]
    dsimp only [f] at hst' ⊢
    rw [hd0, vec6_span_add, hst']
  let u := s - t
  have hu : f u = 0 := hd
  have hconst : ∀ j : Fin m, u j = ∑ i : Fin m, u i := fun j ↦ by
    have hbu : (∑ i : Fin m, u i) - u j = 0 := by
      rw [← bMinusForm_vec6_span_of_all_one hv_b u j]
      change bMinusForm (f u) (v j) = 0
      rw [hu, bMinusForm_zero_left]
    exact (sub_eq_zero.mp hbu).symm
  have hsum0 : (∑ i : Fin m, u i) = 0 := by
    by_contra hne
    have h1 : (∑ i : Fin m, u i) = 1 := zmod2_eq_one_of_ne_zero hne
    have hu1 : u = fun _ ↦ 1 := by ext j; rw [hconst j, h1]
    have hsum_v : (∑ i : Fin m, v i) = 0 := by
      simpa [f, hu1] using hu
    exact hconst_zero hsum_v
  have hu0 : u = 0 := by ext j; rw [hconst j, hsum0]; rfl
  exact sub_eq_zero.mp hu0

private lemma two_mul_sum_lt_eq_sum_mul_pred {m : ℕ} (a : Fin m → ℕ)
    (ha : ∀ i : Fin m, a i ≤ 1) :
    2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), a i * a j =
      (∑ i : Fin m, a i) * ((∑ i : Fin m, a i) - 1) := by
  have hsq_id : ∀ i : Fin m, a i * a i = a i := fun i ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (ha i) with h | h <;> simp [h]
  have hsq : (∑ i : Fin m, a i) * (∑ j : Fin m, a j) =
      ∑ i : Fin m, ∑ j : Fin m, a i * a j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hsplit_inner : ∀ i : Fin m,
      ∑ j : Fin m, a i * a j =
        a i * a i +
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), a i * a j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), a i * a j) := by
    intro i
    have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j ↦ j = i) (fun j ↦ a i * a j)
    have heq_i : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j = i), a i * a j = a i * a i := by
      rw [Finset.filter_eq' _ i]; simp
    have h2 := Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun j : Fin m ↦ j ≠ i))
      (p := fun j ↦ i < j) (fun j ↦ a i * a j)
    have hf1 : (Finset.univ.filter (fun j : Fin m ↦ j ≠ i)).filter (fun j ↦ i < j) =
        Finset.univ.filter (fun j : Fin m ↦ i < j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
    have hf2 : (Finset.univ.filter (fun j : Fin m ↦ j ≠ i)).filter (fun j ↦ ¬ i < j) =
        Finset.univ.filter (fun j : Fin m ↦ j < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne (not_lt.mp hle) hne,
        fun h ↦ ⟨ne_of_lt h, not_lt.mpr (le_of_lt h)⟩⟩
    rw [heq_i] at h1
    rw [hf1, hf2] at h2
    change a i * a i + ∑ x ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ i), a i * a x =
      ∑ x, a i * a x at h1
    rw [← h2] at h1
    omega
  have hsymm :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), a i * a j =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), a i * a j := by
    have hbi := Finset.sum_sigma (Finset.univ : Finset (Fin m))
      (fun i ↦ Finset.univ.filter (fun j : Fin m ↦ j < i)) (fun p ↦ a p.1 * a p.2)
    have hbi' := Finset.sum_sigma (Finset.univ : Finset (Fin m))
      (fun i ↦ Finset.univ.filter (fun j : Fin m ↦ i < j)) (fun p ↦ a p.1 * a p.2)
    rw [← hbi, ← hbi']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h)))
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩)
      (fun p _ ↦ mul_comm _ _)
  have htot : (∑ i : Fin m, a i) * (∑ j : Fin m, a j) =
      (∑ i : Fin m, a i) +
        2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), a i * a j := by
    rw [hsq]
    simp_rw [hsplit_inner, Finset.sum_add_distrib, hsq_id]
    rw [hsymm]
    omega
  cases hsum : ∑ i : Fin m, a i with
  | zero => rw [hsum] at htot; omega
  | succ s =>
    rw [hsum] at htot
    simp only [Nat.succ_sub_one]
    have hmul : (s + 1) * (s + 1) = (s + 1) + (s + 1) * s := by ring
    omega

/-! #### Proofs of `(K_5 - e)`-Freeness and Complement `(K_7 - e)`-Freeness -/

private lemma qMinus_three_subspace_sum {a b c : Fin 6 → ZMod 2}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (hqa : qMinusVal a = 0) (hqb : qMinusVal b = 0) (hqc : qMinusVal c = 0)
    (hbab : bMinusForm a b = 0) (hbac : bMinusForm a c = 0) (hbbc : bMinusForm b c = 0) :
    c = a + b := by
  by_contra hcab
  let f : (Fin 3 → ZMod 2) → (Fin 6 → ZMod 2) := fun t ↦ t 0 • a + t 1 • b + t 2 • c
  have hf_add : ∀ s t : Fin 3 → ZMod 2, f (s + t) = f s + f t := fun s t ↦ by
    ext i; dsimp only [f]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hf_inj : Function.Injective f := by
    intro s t hst
    have hd : f (s - t) = 0 := by
      have hst' : f s + f t = 0 := by rw [hst, vec6_add_self]
      have hd0 : s - t = s + t := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg]; rw [CharTwo.neg_eq]
      rw [hd0, hf_add, hst']
    let u := s - t
    have hu : f u = 0 := hd
    rcases zmod2_eq_zero_or_one (u 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (u 1) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (u 2) with h2 | h2
    · exact sub_eq_zero.mp (by ext i; change u i = 0; fin_cases i <;> assumption)
    · exfalso; apply hc0; simpa [f, h0, h1, h2] using hu
    · exfalso; apply hb0; simpa [f, h0, h1, h2] using hu
    · exfalso; apply hbc_ne
      have hsum : b + c = 0 := by simpa [f, h0, h1, h2] using hu
      have := congrArg (· + c) hsum; simpa [add_assoc, vec6_add_self] using this
    · exfalso; apply ha0; simpa [f, h0, h1, h2] using hu
    · exfalso; apply hac_ne
      have hsum : a + c = 0 := by simpa [f, h0, h1, h2] using hu
      have := congrArg (· + c) hsum; simpa [add_assoc, vec6_add_self] using this
    · exfalso; apply hab_ne
      have hsum : a + b = 0 := by simpa [f, h0, h1, h2] using hu
      have := congrArg (· + b) hsum; simpa [add_assoc, vec6_add_self] using this
    · exfalso; apply hcab
      have hsum : a + b + c = 0 := by simpa [f, h0, h1, h2] using hu
      have := congrArg (· + c) hsum; simpa [add_assoc, vec6_add_self] using this.symm
  let W : Finset (Fin 6 → ZMod 2) := Finset.univ.image f
  have hW_card : W.card = 8 := by rw [Finset.card_image_of_injective _ hf_inj]; decide
  have h0W : (0 : Fin 6 → ZMod 2) ∈ W := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
  have hW_add : ∀ u ∈ W, ∀ v ∈ W, u + v ∈ W := fun u hu v hv ↦ by
    rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
    exact Finset.mem_image.mpr ⟨s + t, Finset.mem_univ _, hf_add s t⟩
  have hqW : ∀ w ∈ W, qMinusVal w = 0 := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
    have h01 : ∀ (k : ZMod 2) (v : Fin 6 → ZMod 2), qMinusVal v = 0 → qMinusVal (k • v) = 0 :=
      fun k v hv ↦ by
        rcases zmod2_eq_zero_or_one k with rfl | rfl
        · rw [zero_smul, qMinusVal_zero]
        · rw [one_smul, hv]
    have hb01 : ∀ (k₁ k₂ : ZMod 2) (v₁ v₂ : Fin 6 → ZMod 2),
        bMinusForm v₁ v₂ = 0 → bMinusForm (k₁ • v₁) (k₂ • v₂) = 0 :=
      fun k₁ k₂ v₁ v₂ hv ↦ by
        rcases zmod2_eq_zero_or_one k₁ with rfl | rfl
        · rw [zero_smul, bMinusForm_zero_left]
        · rcases zmod2_eq_zero_or_one k₂ with rfl | rfl
          · rw [zero_smul, bMinusForm_zero_right]
          · rw [one_smul, one_smul, hv]
    dsimp only [f]
    rw [qMinusVal_add, qMinusVal_add, h01 (t 0) a hqa, h01 (t 1) b hqb, h01 (t 2) c hqc,
      hb01 (t 0) (t 1) a b hbab, bMinusForm_add_left,
      hb01 (t 0) (t 2) a c hbac, hb01 (t 1) (t 2) b c hbbc]; simp
  have hBW : ∀ u ∈ W, ∀ v ∈ W, bMinusForm u v = 0 := fun u hu v hv ↦ by
    have h1 := hqW (u + v) (hW_add u hu v hv)
    rwa [qMinusVal_add, hqW u hu, hqW v hv, zero_add, zero_add] at h1
  let Wperp := Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ ∀ w ∈ W, bMinusForm x w = 0
  have hWperp_card : Wperp.card = 8 := by
    have hm := card_bMinusForm_orth_mul h0W hW_add
    change W.card * Wperp.card = 64 at hm
    rw [hW_card] at hm; omega
  have hW_eq_perp : W = Wperp := Finset.eq_of_subset_of_card_le
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ hBW u hu v hv⟩) (by omega)
  have hcount : 8 * #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ qMinusVal x = 0) =
      ∑ x : Fin 6 → ZMod 2, #(W.filter fun w ↦ qMinusVal (x + w) = 0) := by
    have hswap : ∑ w ∈ W, #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ qMinusVal (x + w) = 0) =
        ∑ x : Fin 6 → ZMod 2, #(W.filter fun w ↦ qMinusVal (x + w) = 0) := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [← hW_card, ← hswap, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [Finset.card_filter]
    exact (Fintype.sum_bijective (· + w) ⟨fun _ _ h ↦ add_right_cancel h,
      fun y ↦ ⟨y + w, by dsimp only; rw [add_assoc, vec6_add_self, add_zero]⟩⟩
      _ _ fun _ ↦ rfl).symm
  have hsum_val : ∀ x : Fin 6 → ZMod 2,
      #(W.filter fun w ↦ qMinusVal (x + w) = 0) = if x ∈ W then 8 else 4 := fun x ↦ by
    split_ifs with hx
    · rw [Finset.filter_eq_self.mpr fun w hw ↦ hqW (x + w) (hW_add x hx w hw), hW_card]
    · have hxperp : x ∉ Wperp := by rwa [← hW_eq_perp]
      simp only [Wperp, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hxperp
      rcases hxperp with ⟨w₀, hw₀, hxw₀⟩
      have h1 : bMinusForm x w₀ = 1 := zmod2_eq_one_of_ne_zero hxw₀
      have hbij : #(W.filter fun w ↦ qMinusVal (x + w) = 0) =
          #(W.filter fun w ↦ ¬qMinusVal (x + w) = 0) := by
        refine Finset.card_bij (fun w _ ↦ w + w₀) (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ add_right_cancel h) (fun w hw ↦ ?_)
        · rcases Finset.mem_filter.mp hw with ⟨hwW, hqxw⟩
          refine Finset.mem_filter.mpr ⟨hW_add w hwW w₀ hw₀, ?_⟩
          rw [← add_assoc, qMinusVal_add, hqxw, hqW w₀ hw₀, zero_add, zero_add,
            bMinusForm_add_left, h1, hBW w hwW w₀ hw₀, add_zero]; decide
        · rcases Finset.mem_filter.mp hw with ⟨hwW, hqxw⟩
          refine ⟨w + w₀, Finset.mem_filter.mpr ⟨hW_add w hwW w₀ hw₀, ?_⟩, by
            rw [add_assoc, vec6_add_self, add_zero]⟩
          rw [← add_assoc, qMinusVal_add, zmod2_eq_one_of_ne_zero hqxw, hqW w₀ hw₀, add_zero,
            bMinusForm_add_left, h1, hBW w hwW w₀ hw₀, add_zero]; rfl
      have hpart := Finset.card_filter_add_card_filter_not (s := W)
        (p := fun w ↦ qMinusVal (x + w) = 0)
      omega
  simp_rw [hsum_val] at hcount
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hcount
  have h1 : #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ x ∈ W) = W.card := by simp
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 6 → ZMod 2))) (p := fun x ↦ x ∈ W)
  have huniv : (Finset.univ : Finset (Fin 6 → ZMod 2)).card = 64 := by decide
  rw [h1, hW_card] at hcount h2
  rw [huniv] at h2
  rw [card_qMinusVal_eq_zero] at hcount
  omega

/-- `VO^-(6, 2)` contains no `5`-vertex subgraph with at least `9` edges (`(K_5 - e)`-free,
Section 3.5). -/
theorem voMinusSixTwoGraph_k5_sub_edge_free [DecidableRel voMinusSixTwoGraph.Adj]
    (S : Finset (Fin 6 → ZMod 2)) (hS : S.card = 5) :
    ((S ×ˢ S).filter fun p ↦ voMinusSixTwoGraph.Adj p.1 p.2).card < 18 := by
  change inducedEdgePairs voMinusSixTwoGraph S < 18
  by_contra! hge
  obtain ⟨u₀, hu₀, hdeg₀⟩ :=
    exists_high_deg_of_lt_inducedEdgePairs voMinusSixTwoGraph S 3 (by omega)
  let S' := S.image (· - u₀)
  have hS'_card : S'.card = 5 := by rw [Finset.card_image_of_injective _ sub_left_injective, hS]
  have h0S' : (0 : Fin 6 → ZMod 2) ∈ S' := Finset.mem_image.mpr ⟨u₀, hu₀, sub_self u₀⟩
  have hS'_edges : 18 ≤ inducedEdgePairs voMinusSixTwoGraph S' := by
    rwa [inducedEdgePairs_image_sub]
  let T := S'.erase 0
  have hT_card : T.card = 4 := by rw [Finset.card_erase_of_mem h0S', hS'_card]
  have hdeg0' : 4 ≤ (S'.filter (voMinusSixTwoGraph.Adj 0)).card := by
    have hbij : (S.filter (voMinusSixTwoGraph.Adj u₀)).card ≤
        (S'.filter (voMinusSixTwoGraph.Adj 0)).card := by
      refine Finset.card_le_card_of_injOn (· - u₀) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ sub_left_injective h)
      rcases Finset.mem_filter.mp hv with ⟨hvS, hadj⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨v, hvS, rfl⟩, voMinus_adj_zero_sub_iff.mpr hadj⟩
    omega
  have hT_edges : 10 ≤ inducedEdgePairs voMinusSixTwoGraph T := by
    have her := inducedEdgePairs_erase voMinusSixTwoGraph S' h0S'
    have hle := card_filter_adj_le voMinusSixTwoGraph S' h0S'
    dsimp only [T]; omega
  have hT_adj0 : ∀ v ∈ T, voMinusSixTwoGraph.Adj 0 v :=
    forall_adj_of_filter_card voMinusSixTwoGraph S' h0S' (by omega)
  obtain ⟨a, haT, hdega⟩ :=
    exists_high_deg_of_lt_inducedEdgePairs voMinusSixTwoGraph T 2 (by omega)
  let U := T.erase a
  have hU_card : U.card = 3 := by rw [Finset.card_erase_of_mem haT, hT_card]
  have hU_edges : 4 ≤ inducedEdgePairs voMinusSixTwoGraph U := by
    have her := inducedEdgePairs_erase voMinusSixTwoGraph T haT
    have hle := card_filter_adj_le voMinusSixTwoGraph T haT
    dsimp only [U]; omega
  obtain ⟨b, hbU, hdegb⟩ :=
    exists_high_deg_of_lt_inducedEdgePairs voMinusSixTwoGraph U 1 (by omega)
  have hU_adj_a : ∀ v ∈ U, voMinusSixTwoGraph.Adj a v :=
    forall_adj_of_filter_card voMinusSixTwoGraph T haT (by omega)
  let W := U.erase b
  have hW_card : W.card = 2 := by rw [Finset.card_erase_of_mem hbU, hU_card]
  have hW_adj_b : ∀ v ∈ W, voMinusSixTwoGraph.Adj b v :=
    forall_adj_of_filter_card voMinusSixTwoGraph U hbU (by omega)
  obtain ⟨c, d, hcd, hW_eq⟩ := Finset.card_eq_two.mp hW_card
  have hcW : c ∈ W := hW_eq ▸ Finset.mem_insert_self c {d}
  have hdW : d ∈ W := hW_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
  have ha0 := voMinus_adj_zero_iff_qMinus.mp (hT_adj0 a haT)
  have hbT : b ∈ T := Finset.mem_of_mem_erase hbU
  have hb0 := voMinus_adj_zero_iff_qMinus.mp (hT_adj0 b hbT)
  have hcU : c ∈ U := Finset.mem_of_mem_erase hcW
  have hcT : c ∈ T := Finset.mem_of_mem_erase hcU
  have hc0 := voMinus_adj_zero_iff_qMinus.mp (hT_adj0 c hcT)
  have hdU : d ∈ U := Finset.mem_of_mem_erase hdW
  have hdT : d ∈ T := Finset.mem_of_mem_erase hdU
  have hd0 := voMinus_adj_zero_iff_qMinus.mp (hT_adj0 d hdT)
  have hab := (voMinus_adj_of_adj0 (hT_adj0 a haT) (hT_adj0 b hbT)).mp (hU_adj_a b hbU)
  have hac := (voMinus_adj_of_adj0 (hT_adj0 a haT) (hT_adj0 c hcT)).mp (hU_adj_a c hcU)
  have had := (voMinus_adj_of_adj0 (hT_adj0 a haT) (hT_adj0 d hdT)).mp (hU_adj_a d hdU)
  have hbc := (voMinus_adj_of_adj0 (hT_adj0 b hbT) (hT_adj0 c hcT)).mp (hW_adj_b c hcW)
  have hbd := (voMinus_adj_of_adj0 (hT_adj0 b hbT) (hT_adj0 d hdT)).mp (hW_adj_b d hdW)
  have hcab := qMinus_three_subspace_sum ha0.1 hb0.1 hc0.1 hab.1 hac.1 hbc.1
    ha0.2 hb0.2 hc0.2 hab.2 hac.2 hbc.2
  have hdab := qMinus_three_subspace_sum ha0.1 hb0.1 hd0.1 hab.1 had.1 hbd.1
    ha0.2 hb0.2 hd0.2 hab.2 had.2 hbd.2
  exact hcd (hcab.trans hdab.symm)

private lemma card_filter_fin_eq_countP {n : ℕ} (P : Fin n → Bool) :
    #(Finset.univ.filter fun u : Fin n ↦ P u = true) = (List.finRange n).countP P := by
  change (Multiset.filter (fun u ↦ P u = true) (Multiset.ofList (List.finRange n))).card = _
  rw [Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  congr 1

private def fin64ToVec6 (n : Fin 64) (i : Fin 6) : ZMod 2 :=
  (((n.1 / 2 ^ i.1) % 2 : ℕ) : ZMod 2)

private def vec6ToFin64 (x : Fin 6 → ZMod 2) : Fin 64 :=
  ⟨(x 0).val + 2 * (x 1).val + 4 * (x 2).val + 8 * (x 3).val + 16 * (x 4).val + 32 * (x 5).val,
    by have := ZMod.val_lt (x 0); have := ZMod.val_lt (x 1); have := ZMod.val_lt (x 2)
       have := ZMod.val_lt (x 3); have := ZMod.val_lt (x 4); have := ZMod.val_lt (x 5); omega⟩

private lemma fin64ToVec6_left_inv (n : Fin 64) : vec6ToFin64 (fin64ToVec6 n) = n := by
  ext
  simp only [vec6ToFin64, fin64ToVec6, ZMod.val_natCast]
  have hn : n.1 < 64 := n.2
  norm_num
  omega

private lemma fin64ToVec6_right_inv (x : Fin 6 → ZMod 2) : fin64ToVec6 (vec6ToFin64 x) = x := by
  funext i
  apply ZMod.val_injective
  simp only [fin64ToVec6, vec6ToFin64, ZMod.val_natCast]
  have h0 := ZMod.val_lt (x 0); have h1 := ZMod.val_lt (x 1); have h2 := ZMod.val_lt (x 2)
  have h3 := ZMod.val_lt (x 3); have h4 := ZMod.val_lt (x 4); have h5 := ZMod.val_lt (x 5)
  fin_cases i <;> dsimp <;> omega

private lemma six_coclique_nonZero_impossible {v : Fin 6 → Fin 6 → ZMod 2}
    (hv_q : ∀ i : Fin 6, qMinusVal (v i) = 1)
    (hv_b : ∀ i j : Fin 6, i ≠ j → bMinusForm (v i) (v j) = 1) : False := by
  let f : (Fin 6 → ZMod 2) → (Fin 6 → ZMod 2) := fun t ↦ ∑ i : Fin 6, t i • v i
  have hf_inj : Function.Injective f := by
    refine inj_vec6_span_of_const_eq_zero hv_b fun hsum ↦ ?_
    have h5 : bMinusForm (∑ i : Fin 6, v i) (v 0) = 0 := by rw [hsum, bMinusForm_zero_left]
    have hb_all := bMinusForm_vec6_span_of_all_one hv_b (fun _ ↦ 1) 0
    simp only [one_smul] at hb_all
    rw [hb_all] at h5
    have hval : ((∑ _ : Fin 6, (1 : ZMod 2)) - 1) = 1 := by decide
    rw [hval] at h5
    cases h5
  let qBase (t : Fin 6 → ZMod 2) : ZMod 2 :=
    (∑ i : Fin 6, t i) +
      ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ i < j), t i * t j
  have hbij_card : #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ qMinusVal x = 0) =
      #(Finset.univ.filter fun t : Fin 6 → ZMod 2 ↦ qBase t = 0) := by
    have hsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩).2
    refine Finset.card_bij (fun x _ ↦ Function.invFun f x) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ by
        have := congrArg f h
        rwa [Function.rightInverse_invFun hsurj x₁, Function.rightInverse_invFun hsurj x₂] at this)
      (fun t ht ↦ ⟨f t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [qMinusVal_vec6_span_of_all_one hv_q hv_b]; exact (Finset.mem_filter.mp ht).2⟩,
        Function.leftInverse_invFun hf_inj t⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [qBase]
    rw [← qMinusVal_vec6_span_of_all_one hv_q hv_b,
      show (∑ i : Fin 6, Function.invFun f x i • v i) = f (Function.invFun f x) from rfl,
      Function.rightInverse_invFun hsurj x]
    exact (Finset.mem_filter.mp hx).2
  have h36 : #(Finset.univ.filter fun t : Fin 6 → ZMod 2 ↦ qBase t = 0) = 36 := by
    have hnat : ∀ t : Fin 6 → ZMod 2,
        qBase t = 0 ↔
          ((∑ i : Fin 6, (t i).val) +
            ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ i < j),
              (t i).val * (t j).val) % 2 = 0 := fun t ↦ by
      let k : ℕ := (∑ i : Fin 6, (t i).val) +
        ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ i < j), (t i).val * (t j).val
      have hcast : qBase t = (k : ZMod 2) := by
        dsimp only [qBase, k]; push_cast; simp_rw [ZMod.natCast_zmod_val]
      change qBase t = 0 ↔ k % 2 = 0
      rw [hcast, ← ZMod.natCast_mod k 2]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
    let pNat (n : ℕ) : Bool :=
      let s := (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) +
        ((n / 16) % 2) + ((n / 32) % 2)
      decide ((s + s * (s - 1) / 2) % 2 = 0)
    have hmatch : ∀ n : Fin 64, (qBase (fin64ToVec6 n) = 0) ↔ pNat n.1 = true := by
      intro n
      rw [hnat]
      have hsum_val : (∑ i : Fin 6, (fin64ToVec6 n i).val) =
          (n.1 % 2) + ((n.1 / 2) % 2) + ((n.1 / 4) % 2) + ((n.1 / 8) % 2) +
          ((n.1 / 16) % 2) + ((n.1 / 32) % 2) := by
        simp only [Fin.sum_univ_six, fin64ToVec6, ZMod.val_natCast]
        norm_num
      have hsum_pairs := two_mul_sum_lt_eq_sum_mul_pred (fun i ↦ (fin64ToVec6 n i).val)
        (fun i ↦ Nat.le_of_lt_succ (ZMod.val_lt (fin64ToVec6 n i)))
      have hdiv : ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ i < j),
          (fin64ToVec6 n i).val * (fin64ToVec6 n j).val =
          ((∑ i : Fin 6, (fin64ToVec6 n i).val) *
            ((∑ i : Fin 6, (fin64ToVec6 n i).val) - 1)) / 2 := by
        omega
      rw [hdiv, hsum_val]
      simp [pNat]
    have heq_fin : #(Finset.univ.filter fun t : Fin 6 → ZMod 2 ↦ qBase t = 0) =
        #(Finset.univ.filter fun n : Fin 64 ↦ pNat n.1 = true) :=
      Finset.card_bij (fun t _ ↦ vec6ToFin64 t)
        (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmatch (vec6ToFin64 t)).mp (by
          rw [fin64ToVec6_right_inv]; exact (Finset.mem_filter.mp ht).2)⟩)
        (fun _ _ _ _ h ↦ Function.LeftInverse.injective fin64ToVec6_right_inv h)
        (fun n hn ↦ ⟨fin64ToVec6 n, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmatch n).mpr (Finset.mem_filter.mp hn).2⟩, fin64ToVec6_left_inv n⟩)
    rw [heq_fin, card_filter_fin_eq_countP]; decide
  rw [card_qMinusVal_eq_zero, h36] at hbij_card
  omega

private lemma five_coclique_nonZero_sixth_not_at_most_one_adj
    {w : Fin 5 → Fin 6 → ZMod 2}
    (hw_q : ∀ i : Fin 5, qMinusVal (w i) = 1)
    (hw_b : ∀ i j : Fin 5, i ≠ j → bMinusForm (w i) (w j) = 1)
    {x : Fin 6 → ZMod 2} (hx_q : qMinusVal x = 1) (hx_notin : ∀ i : Fin 5, x ≠ w i)
    (hx_b : ∃ i₀ : Fin 5, bMinusForm x (w i₀) = 0 ∧
      ∀ j : Fin 5, j ≠ i₀ → bMinusForm x (w j) = 1) : False := by
  rcases hx_b with ⟨i₀, hbi₀, hbj⟩
  let f : (Fin 5 → ZMod 2) → (Fin 6 → ZMod 2) := fun t ↦ ∑ i : Fin 5, t i • w i
  have hf_add : ∀ s t : Fin 5 → ZMod 2, f (s + t) = f s + f t := vec6_span_add w
  have hqu_all : qMinusVal (f (fun _ ↦ 1)) = 1 := by
    dsimp only [f]
    rw [qMinusVal_vec6_span_of_all_one hw_q hw_b]
    have h5 : (∑ _ : Fin 5, (1 : ZMod 2)) = 1 := by decide
    have h10 : (∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ i < j), (1 : ZMod 2) * 1) =
        0 := by decide
    rw [h5, h10, add_zero]
  have hf_inj : Function.Injective f := by
    refine inj_vec6_span_of_const_eq_zero hw_b fun hsum ↦ ?_
    have hq0 := qMinusVal_zero
    have hq1 := hqu_all
    simp only [f, one_smul] at hq1
    rw [hsum, hq0] at hq1
    cases hq1
  let W : Finset (Fin 6 → ZMod 2) := Finset.univ.image f
  have hW_card : W.card = 32 := by rw [Finset.card_image_of_injective _ hf_inj]; decide
  have h0W : (0 : Fin 6 → ZMod 2) ∈ W := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
  have hW_add : ∀ u ∈ W, ∀ v ∈ W, u + v ∈ W := fun u hu v hv ↦ by
    rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
    exact Finset.mem_image.mpr ⟨s + t, Finset.mem_univ _, hf_add s t⟩
  let u := f (fun _ ↦ 1)
  have hu_ne0 : u ≠ 0 := fun h ↦ by
    have hq := hqu_all; rw [show f (fun _ ↦ 1) = u from rfl, h, qMinusVal_zero] at hq; cases hq
  let Wperp := Finset.univ.filter fun z : Fin 6 → ZMod 2 ↦ ∀ v ∈ W, bMinusForm z v = 0
  have hWperp_card : Wperp.card = 2 := by
    have hm := card_bMinusForm_orth_mul h0W hW_add
    change W.card * Wperp.card = 64 at hm
    rw [hW_card] at hm; omega
  have h0_perp : (0 : Fin 6 → ZMod 2) ∈ Wperp := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun v _ ↦ bMinusForm_zero_left v⟩
  have hu_perp : u ∈ Wperp := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
    rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
    dsimp only [f]
    rw [bMinusForm_sum_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases zmod2_eq_zero_or_one (t j) with h | h
    · simp [h, bMinusForm_zero_right]
    · simp only [h, one_smul]
      dsimp only [u, f]
      rw [bMinusForm_vec6_span_of_all_one hw_b (fun _ ↦ 1) j]
      decide
  have hWperp_eq : Wperp = {0, u} :=
    (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact h0_perp
        · rw [Finset.mem_singleton.mp hz']; exact hu_perp)
      (by rw [Finset.card_pair hu_ne0.symm, hWperp_card])).symm
  have hxw_perp : x + w i₀ ∈ Wperp := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
    rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
    dsimp only [f]
    rw [bMinusForm_sum_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases zmod2_eq_zero_or_one (t j) with h | h
    · simp [h, bMinusForm_zero_right]
    · simp only [h, one_smul, bMinusForm_add_left]
      by_cases hji : j = i₀
      · subst hji; rw [hbi₀, bMinusForm_self, add_zero]
      · rw [hbj j hji, bMinusForm_symm (w i₀) (w j), hw_b j i₀ hji]; rfl
  rw [hWperp_eq, Finset.mem_insert, Finset.mem_singleton] at hxw_perp
  rcases hxw_perp with h0 | hu_eq
  · apply hx_notin i₀
    have := congrArg (· + w i₀) h0; simpa [add_assoc, vec6_add_self] using this
  · have hx_eq : x = u + w i₀ := by
      have := congrArg (· + w i₀) hu_eq; simpa [add_assoc, vec6_add_self] using this
    have hbuw : bMinusForm u (w i₀) = 0 :=
      (Finset.mem_filter.mp hu_perp).2 (w i₀) (Finset.mem_image.mpr
        ⟨Pi.single i₀ 1, Finset.mem_univ _, by
          dsimp only [f]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact False.elim (h (Finset.mem_univ _))⟩)
    have hqx0 : qMinusVal x = 0 := by
      rw [hx_eq, qMinusVal_add, hqu_all, hw_q i₀, hbuw]; rfl
    rw [hx_q] at hqx0
    cases hqx0

/-- The complement of `VO^-(6, 2)` contains no `7`-vertex subgraph missing at most `1` edge
(`(K_7 - e)`-free, witnessing `R(K_5 - e, K_7 - e) ≥ 65`, Section 3.5). -/
theorem voMinusSixTwoGraph_compl_k7_sub_edge_free [DecidableRel voMinusSixTwoGraph.Adj]
    (S : Finset (Fin 6 → ZMod 2)) (hS : S.card = 7) :
    2 < ((S ×ˢ S).filter fun p ↦ voMinusSixTwoGraph.Adj p.1 p.2).card := by
  change 2 < inducedEdgePairs voMinusSixTwoGraph S
  by_contra! hle
  obtain ⟨v₀, hv₀, hdeg₀⟩ :=
    exists_low_deg_of_inducedEdgePairs_lt voMinusSixTwoGraph S 0 (by omega)
  let S' := S.image (· - v₀)
  have hS'_card : S'.card = 7 := by rw [Finset.card_image_of_injective _ sub_left_injective, hS]
  have h0S' : (0 : Fin 6 → ZMod 2) ∈ S' := Finset.mem_image.mpr ⟨v₀, hv₀, sub_self v₀⟩
  have hS'_edges : inducedEdgePairs voMinusSixTwoGraph S' ≤ 2 := by rwa [inducedEdgePairs_image_sub]
  have hdeg0' : (S'.filter (voMinusSixTwoGraph.Adj 0)).card = 0 := by
    have hbij : (S'.filter (voMinusSixTwoGraph.Adj 0)).card ≤
        (S.filter (voMinusSixTwoGraph.Adj v₀)).card := by
      refine Finset.card_le_card_of_injOn (· + v₀) (fun y hy ↦ ?_)
        (fun _ _ _ _ h ↦ add_right_cancel h)
      rcases Finset.mem_filter.mp hy with ⟨hyS', hadj⟩
      rcases Finset.mem_image.mp hyS' with ⟨w, hwS, rfl⟩
      dsimp only
      rw [sub_add_cancel]
      exact Finset.mem_filter.mpr ⟨hwS, voMinus_adj_zero_sub_iff.mp hadj⟩
    omega
  let S₁ := S'.erase 0
  have hS₁_card : S₁.card = 6 := by rw [Finset.card_erase_of_mem h0S', hS'_card]
  have hS₁_edges : inducedEdgePairs voMinusSixTwoGraph S₁ ≤ 2 := by
    have her := inducedEdgePairs_erase voMinusSixTwoGraph S' h0S'
    dsimp only [S₁]; omega
  have hS₁_non0 : ∀ y ∈ S₁, y ≠ 0 ∧ ¬voMinusSixTwoGraph.Adj 0 y := fun y hy ↦ by
    rcases Finset.mem_erase.mp hy with ⟨hy0, hyS'⟩
    refine ⟨hy0, fun hadj ↦ ?_⟩
    have hc := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS', hadj⟩⟩; omega
  have hS₁_q : ∀ y ∈ S₁, qMinusVal y = 1 := fun y hy ↦
    zmod2_eq_one_of_ne_zero fun h ↦
      (hS₁_non0 y hy).2 (voMinus_adj_zero_iff_qMinus.mpr ⟨(hS₁_non0 y hy).1, h⟩)
  by_cases hzero : inducedEdgePairs voMinusSixTwoGraph S₁ = 0
  · let e : Fin 6 ≃ S₁ := (Fintype.equivFinOfCardEq (by simp [hS₁_card])).symm
    refine six_coclique_nonZero_impossible (v := fun i ↦ (e i).1)
      (fun i ↦ hS₁_q _ (e i).2) (fun i j hij ↦ ?_)
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    have hnadj : ¬voMinusSixTwoGraph.Adj (e i).1 (e j).1 := fun hadj ↦ by
      have hpos : 0 < inducedEdgePairs voMinusSixTwoGraph S₁ := Finset.card_pos.mpr
        ⟨((e i).1, (e j).1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(e i).2, (e j).2⟩,
          hadj⟩⟩
      omega
    exact (voMinus_nonadj_of_not_adj0 (hS₁_non0 _ (e i).2).1 (hS₁_non0 _ (e j).2).1
      (hS₁_non0 _ (e i).2).2 (hS₁_non0 _ (e j).2).2 hne).mp hnadj
  · have hpos : 0 < inducedEdgePairs voMinusSixTwoGraph S₁ := Nat.pos_of_ne_zero hzero
    obtain ⟨⟨z₀, z₁⟩, hz01⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_filter.mp hz01 with ⟨hz_prod, hz_adj⟩
    rcases Finset.mem_product.mp hz_prod with ⟨hz₀S₁, hz₁S₁⟩
    dsimp only at hz₀S₁ hz₁S₁ hz_adj
    have hz_deg_pos : 1 ≤ (S₁.filter (voMinusSixTwoGraph.Adj z₀)).card :=
      Finset.card_pos.mpr ⟨z₁, Finset.mem_filter.mpr ⟨hz₁S₁, hz_adj⟩⟩
    have her := inducedEdgePairs_erase voMinusSixTwoGraph S₁ hz₀S₁
    have hdeg_z₀ : (S₁.filter (voMinusSixTwoGraph.Adj z₀)).card = 1 := by omega
    have hI_edges : inducedEdgePairs voMinusSixTwoGraph (S₁.erase z₀) = 0 := by omega
    let I := S₁.erase z₀
    have hI_card : I.card = 5 := by rw [Finset.card_erase_of_mem hz₀S₁, hS₁_card]
    let e : Fin 5 ≃ I := (Fintype.equivFinOfCardEq (by simp [hI_card])).symm
    have hz₁_ne_z₀ : z₁ ≠ z₀ := fun h ↦ voMinusSixTwoGraph.loopless.irrefl z₀ (h ▸ hz_adj)
    have hz₁I : z₁ ∈ I := Finset.mem_erase.mpr ⟨hz₁_ne_z₀, hz₁S₁⟩
    let i₀ : Fin 5 := e.symm ⟨z₁, hz₁I⟩
    have hi₀_eq : (e i₀).1 = z₁ := congrArg Subtype.val (e.apply_symm_apply ⟨z₁, hz₁I⟩)
    have hI_nadj : ∀ ⦃x y : Fin 6 → ZMod 2⦄, x ∈ I → y ∈ I → ¬voMinusSixTwoGraph.Adj x y :=
      fun x y hx hy hadj ↦ by
        have hpos' : 0 < inducedEdgePairs voMinusSixTwoGraph I := Finset.card_pos.mpr
          ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hadj⟩⟩
        dsimp only [I] at hpos'
        omega
    refine five_coclique_nonZero_sixth_not_at_most_one_adj
      (w := fun i ↦ (e i).1)
      (fun i ↦ hS₁_q _ (Finset.mem_of_mem_erase (e i).2))
      (fun i j hij ↦ ?_)
      (hS₁_q z₀ hz₀S₁)
      (fun i h ↦ (Finset.mem_erase.mp (e i).2).1 h.symm)
      ⟨i₀, ?_, ?_⟩
    · have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
      exact (voMinus_nonadj_of_not_adj0
        (hS₁_non0 _ (Finset.mem_of_mem_erase (e i).2)).1
        (hS₁_non0 _ (Finset.mem_of_mem_erase (e j).2)).1
        (hS₁_non0 _ (Finset.mem_of_mem_erase (e i).2)).2
        (hS₁_non0 _ (Finset.mem_of_mem_erase (e j).2)).2 hne).mp
          (hI_nadj (e i).2 (e j).2)
    · rw [hi₀_eq]
      exact ((voMinus_adj_iff_qMinusVal.mp hz_adj).2 |> fun h ↦ by
        rwa [qMinusVal_sub, hS₁_q z₀ hz₀S₁, hS₁_q z₁ hz₁S₁,
          show (1 : ZMod 2) + 1 + bMinusForm z₀ z₁ = bMinusForm z₀ z₁ by
            have : (1 : ZMod 2) + 1 = 0 := rfl; rw [this, zero_add]] at h)
    · intro j hji₀
      have hne_z₁ : (e j).1 ≠ z₁ := fun h ↦ hji₀ (e.injective (Subtype.ext (h.trans hi₀_eq.symm)))
      have hz₀_nadj : ¬voMinusSixTwoGraph.Adj z₀ (e j).1 := fun hadj ↦ by
        have hsub_eq : {z₁} = S₁.filter (voMinusSixTwoGraph.Adj z₀) :=
          Finset.eq_of_subset_of_card_le
            (fun y hy ↦ by
              rw [Finset.mem_singleton.mp hy]
              exact Finset.mem_filter.mpr ⟨hz₁S₁, hz_adj⟩)
            (by rw [Finset.card_singleton, hdeg_z₀])
        have hmem : (e j).1 ∈ S₁.filter (voMinusSixTwoGraph.Adj z₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (e j).2, hadj⟩
        rw [← hsub_eq, Finset.mem_singleton] at hmem
        exact hne_z₁ hmem
      have hne_z₀ : z₀ ≠ (e j).1 := fun h ↦ (Finset.mem_erase.mp (e j).2).1 h.symm
      exact (voMinus_nonadj_of_not_adj0
        (hS₁_non0 z₀ hz₀S₁).1
        (hS₁_non0 _ (Finset.mem_of_mem_erase (e j).2)).1
        (hS₁_non0 z₀ hz₀S₁).2
        (hS₁_non0 _ (Finset.mem_of_mem_erase (e j).2)).2 hne_z₀).mp hz₀_nadj

end VORamsey

end Papers.arxiv_2012_08390
