module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aires, "Saturation Numbers for Minors",
   arXiv:2012.03155v1, https://arxiv.org/abs/2012.03155v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03155.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Upper Bound (Theorem 2.2)

This module proves the general minor-saturation upper bound for connected graphs of minimum degree
at least `3` and its linear consequence `sat(n, M(H)) ≤ δ(H) n + O(1)` under standard Lean axioms.

## Main declarations
- `upperBoundBase`: `K^{s-1}` with one vertex attached to every `(d - 1)`-subset except `S₀`.
- `theorem_2_2`: Theorem 2.2 of the source paper (`main.tex:53-67`).
- `corollary_2_2_linear`: the linear corollary `sat(n, M(H)) ≤ δ(H) n + O(1)` (`main.tex:69`).
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

variable {W V : Type*}

private lemma connected_singleton {G : SimpleGraph V} (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  exact ⟨fun a b ↦ by rw [show a = b from Subtype.ext (a.2.trans b.2.symm)]⟩

private lemma connected_pair {G : SimpleGraph V} {p q : V} (hpq : p = q ∨ G.Adj p q) :
    (G.induce ({p, q} : Set V)).Connected := by
  have : Nonempty ({p, q} : Set V) := ⟨⟨p, Or.inl rfl⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
  · rw [show x = y from Subtype.ext (hx.trans hy.symm)]
  · rcases hpq with rfl | hadj
    · rw [show x = y from Subtype.ext (hx.trans hy.symm)]
    · exact (show (G.induce ({p, q} : Set V)).Adj x y by
        change G.Adj x.1 y.1; rw [hx, show y.1 = q from hy]; exact hadj).reachable
  · rcases hpq with rfl | hadj
    · rw [show x = y from Subtype.ext (hx.trans hy.symm)]
    · exact (show (G.induce ({p, q} : Set V)).Adj x y by
        change G.Adj x.1 y.1; rw [show x.1 = q from hx, hy]; exact hadj.symm).reachable
  · rw [show x = y from Subtype.ext (hx.trans hy.symm)]

private lemma twice_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

private lemma sup_edge_adj_self {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    (G ⊔ SimpleGraph.edge u v).Adj u v :=
  Or.inr (by simp [SimpleGraph.edge_adj, hne])

private lemma edge_comm (u v : V) : SimpleGraph.edge u v = SimpleGraph.edge v u := by
  ext x y; simp only [SimpleGraph.edge_adj]
  exact ⟨fun ⟨h, hne⟩ ↦ ⟨h.symm, hne⟩, fun ⟨h, hne⟩ ↦ ⟨h.symm, hne⟩⟩

private lemma pairwise_disjoint_of_owner {B : W → Set V} (owner : V → Option W)
    (howner : ∀ w z, z ∈ B w → owner z = some w) :
    Pairwise fun u v ↦ Disjoint (B u) (B v) := by
  intro u v huv; rw [Set.disjoint_left]; intro z hzu hzv
  exact huv (Option.some.inj ((howner u z hzu).symm.trans (howner v z hzv)))

private def copyEmb [DecidableEq V] (G : SimpleGraph V) (K : Finset V) {t : ℕ} (i : Fin t) :
    G ↪g gluedCopies G K t where
  toFun v := if h : v ∈ K then Sum.inl ⟨v, h⟩ else Sum.inr (i, ⟨v, h⟩)
  inj' := by
    intro u v h
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> simp only [hu, hv, ↓reduceDIte] at h
    · exact congrArg Subtype.val (Sum.inl.inj h)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg (fun p : Fin t × {v : V // v ∉ K} ↦ p.2.1) (Sum.inr.inj h)
  map_rel_iff' := by
    intro u v
    change (gluedCopies G K t).Adj
      (if h : u ∈ K then Sum.inl ⟨u, h⟩ else Sum.inr (i, ⟨u, h⟩))
      (if h : v ∈ K then Sum.inl ⟨v, h⟩ else Sum.inr (i, ⟨v, h⟩)) ↔ G.Adj u v
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> simp [hu, hv]

private lemma copyEmb_apply [DecidableEq V] (G : SimpleGraph V) (K : Finset V) {t : ℕ}
    (i : Fin t) (v : V) :
    copyEmb G K i v = if h : v ∈ K then Sum.inl ⟨v, h⟩ else Sum.inr (i, ⟨v, h⟩) := rfl

/-! ### 1. Base Graph Construction for Theorem 2.2 -/

/-- Vertex type for `upperBoundBase s d S₀`: a clique `Fin (s - 1)` together with one vertex for
each `(d - 1)`-element subset of `Fin (s - 1)` other than `S₀`. -/
abbrev UpperBoundVertex (s d : ℕ) (S₀ : Finset (Fin (s - 1))) :=
  Fin (s - 1) ⊕ {S : Finset (Fin (s - 1)) // S.card = d - 1 ∧ S ≠ S₀}

/-- The base graph for Theorem 2.2: `K^{s-1}` on `Fin (s - 1)` with a new vertex attached to every
`(d - 1)`-subset of `Fin (s - 1)` except `S₀`. -/
def upperBoundBase (s d : ℕ) (S₀ : Finset (Fin (s - 1))) :
    SimpleGraph (UpperBoundVertex s d S₀) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr S => i ∈ S.1
    | Sum.inr S, Sum.inl j => j ∈ S.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (i | S) (j | T) h; exacts [h.symm, h, h, h]⟩
  loopless := ⟨by rintro (i | S) h; exacts [h rfl, h]⟩

/-- Adjacency between two clique vertices in `upperBoundBase`. -/
@[simp] theorem upperBoundBase_adj_inl_inl {s d : ℕ} {S₀ : Finset (Fin (s - 1))}
    (i j : Fin (s - 1)) :
    (upperBoundBase s d S₀).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by rfl

/-- Adjacency between a clique vertex and a subset vertex in `upperBoundBase`. -/
@[simp] theorem upperBoundBase_adj_inl_inr {s d : ℕ} {S₀ : Finset (Fin (s - 1))}
    (i : Fin (s - 1)) (S : {S : Finset (Fin (s - 1)) // S.card = d - 1 ∧ S ≠ S₀}) :
    (upperBoundBase s d S₀).Adj (Sum.inl i) (Sum.inr S) ↔ i ∈ S.1 := by rfl

/-- Adjacency between a subset vertex and a clique vertex in `upperBoundBase`. -/
@[simp] theorem upperBoundBase_adj_inr_inl {s d : ℕ} {S₀ : Finset (Fin (s - 1))}
    (S : {S : Finset (Fin (s - 1)) // S.card = d - 1 ∧ S ≠ S₀}) (j : Fin (s - 1)) :
    (upperBoundBase s d S₀).Adj (Sum.inr S) (Sum.inl j) ↔ j ∈ S.1 := by rfl

/-- No edges join two subset vertices in `upperBoundBase`. -/
@[simp] theorem upperBoundBase_adj_inr_inr {s d : ℕ} {S₀ : Finset (Fin (s - 1))}
    (S T : {S : Finset (Fin (s - 1)) // S.card = d - 1 ∧ S ≠ S₀}) :
    (upperBoundBase s d S₀).Adj (Sum.inr S) (Sum.inr T) ↔ False := by rfl

private lemma card_subsetVerts {s d : ℕ} {S₀ : Finset (Fin (s - 1))} (hS₀ : S₀.card = d - 1) :
    Fintype.card {S : Finset (Fin (s - 1)) // S.card = d - 1 ∧ S ≠ S₀} =
      (s - 1).choose (d - 1) - 1 := by
  classical
  let P := (Finset.powersetCard (d - 1) (Finset.univ : Finset (Fin (s - 1)))).erase S₀
  have hmem : S₀ ∈ Finset.powersetCard (d - 1) (Finset.univ : Finset (Fin (s - 1))) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀⟩
  have hbij : Fintype.card {S : Finset (Fin (s - 1)) // S.card = d - 1 ∧ S ≠ S₀} = P.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr
          ⟨x.2.2, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2.1⟩⟩⟩,
       fun x ↦ ⟨x.1, (Finset.mem_powersetCard.mp (Finset.mem_erase.mp x.2).2).2,
          (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hbij, Finset.card_erase_of_mem hmem, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Exact vertex count of `upperBoundBase s d S₀` when `S₀.card = d - 1`. -/
theorem card_upperBoundVertex {s d : ℕ} {S₀ : Finset (Fin (s - 1))} (hS₀ : S₀.card = d - 1) :
    Fintype.card (UpperBoundVertex s d S₀) = (s - 1) + ((s - 1).choose (d - 1) - 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, card_subsetVerts hS₀]

/-- Exact edge count of `upperBoundBase s d S₀` when `S₀.card = d - 1`. -/
theorem ncard_edgeSet_upperBoundBase {s d : ℕ} {S₀ : Finset (Fin (s - 1))}
    (hS₀ : S₀.card = d - 1) :
    (upperBoundBase s d S₀).edgeSet.ncard =
      (s - 1).choose 2 + (d - 1) * ((s - 1).choose (d - 1) - 1) := by
  classical
  let SubT := {S : Finset (Fin (s - 1)) // S.card = d - 1 ∧ S ≠ S₀}
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (upperBoundBase s d S₀)
  rw [Fintype.sum_sum_type] at hsum
  have hdeg_inl : ∀ i : Fin (s - 1),
      (upperBoundBase s d S₀).degree (Sum.inl i) =
        ((s - 1) - 1) + (Finset.univ.filter fun S : SubT ↦ i ∈ S.1).card := fun i ↦ by
    change ((upperBoundBase s d S₀).neighborFinset (Sum.inl i)).card = _
    have hsplit : (upperBoundBase s d S₀).neighborFinset (Sum.inl i) =
        ((Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          ((Finset.univ.filter fun S : SubT ↦ i ∈ S.1).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext (j | S) <;> simp [mem_neighborFinset, eq_comm]
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.disjoint_left]; intro _ hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
    exact Sum.inr_ne_inl h
  have hdeg_inr : ∀ S : SubT, (upperBoundBase s d S₀).degree (Sum.inr S) = d - 1 := fun S ↦ by
    change ((upperBoundBase s d S₀).neighborFinset (Sum.inr S)).card = d - 1
    have hset : (upperBoundBase s d S₀).neighborFinset (Sum.inr S) =
        S.1.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext (j | T) <;> simp [mem_neighborFinset]
    rw [hset, Finset.card_map, S.2.1]
  have hdc : ∑ i : Fin (s - 1), (Finset.univ.filter fun S : SubT ↦ i ∈ S.1).card =
      (d - 1) * ((s - 1).choose (d - 1) - 1) := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    have hinner : ∀ S : SubT, ∑ i : Fin (s - 1), (if i ∈ S.1 then 1 else 0) = d - 1 := fun S ↦ by
      rw [← Finset.card_filter,
        show Finset.univ.filter (fun i : Fin (s - 1) ↦ i ∈ S.1) = S.1 by ext i; simp, S.2.1]
    rw [Finset.sum_congr rfl fun S _ ↦ hinner S, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_subsetVerts hS₀, mul_comm]
  have hsum_inl : ∑ i : Fin (s - 1), (upperBoundBase s d S₀).degree (Sum.inl i) =
      2 * (s - 1).choose 2 + (d - 1) * ((s - 1).choose (d - 1) - 1) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hdeg_inl i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← twice_choose_two (s - 1), hdc]
  have hsum_inr : ∑ S : SubT, (upperBoundBase s d S₀).degree (Sum.inr S) =
      (d - 1) * ((s - 1).choose (d - 1) - 1) := by
    rw [Finset.sum_congr rfl fun S _ ↦ hdeg_inr S, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_subsetVerts hS₀, mul_comm]
  rw [hsum_inl, hsum_inr] at hsum; rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; omega

/-! ### 2. Minor-Freeness and Saturation of `upperBoundBase` -/

/-- `upperBoundBase (Fintype.card W) H.minDegree S₀` contains no `H`-minor when `3 ≤ H.minDegree`.
-/
theorem not_isMinor_upperBoundBase [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hd : 3 ≤ H.minDegree)
    (S₀ : Finset (Fin (Fintype.card W - 1))) :
    ¬ IsMinor H (upperBoundBase (Fintype.card W) H.minDegree S₀) := by
  classical
  intro hmin
  obtain ⟨w_ex⟩ := hconn.nonempty
  have hds : H.minDegree + 1 ≤ Fintype.card W := by
    have := H.minDegree_le_degree w_ex; have := H.degree_lt_card_verts w_ex; omega
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  have hnot_all : ¬ ∀ w : W, ∃ i : Fin (Fintype.card W - 1), Sum.inl i ∈ B w := by
    intro hall
    let f : W → Fin (Fintype.card W - 1) := fun w ↦ (hall w).choose
    have hf : Function.Injective f := by
      intro w₁ w₂ heq; by_contra hne
      have h1 : Sum.inl (f w₁) ∈ B w₁ := (hall w₁).choose_spec
      have h2 : Sum.inl (f w₂) ∈ B w₂ := (hall w₂).choose_spec
      rw [heq] at h1; exact Set.disjoint_left.mp (hB.disjoint hne) h1 h2
    have hle := Fintype.card_le_of_injective f hf; rw [Fintype.card_fin] at hle; omega
  push Not at hnot_all
  obtain ⟨w₀, hw₀⟩ := hnot_all
  obtain ⟨x₀, hx₀⟩ := hB.nonempty w₀
  cases x₀ with
  | inl i => exact hw₀ i hx₀
  | inr S =>
    have hBw₀_eq : ∀ y ∈ B w₀, y = Sum.inr S := by
      intro y hy
      obtain ⟨p⟩ := hB.connected w₀ ⟨Sum.inr S, hx₀⟩ ⟨y, hy⟩
      cases p with
      | nil => rfl
      | @cons _ z _ hz _ =>
        cases hz1 : z.1 with
        | inl i => exact (hw₀ i (hz1 ▸ z.2)).elim
        | inr T =>
          change (upperBoundBase (Fintype.card W) H.minDegree S₀).Adj (Sum.inr S) z.1 at hz
          rw [hz1] at hz; simp at hz
    have hex_in : ∀ w ∈ H.neighborFinset w₀, ∃ i : S.1, Sum.inl i.1 ∈ B w := by
      intro w hw
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj ((mem_neighborFinset H w₀ w).mp hw)
      rw [hBw₀_eq x hx] at hxy
      cases y with
      | inr T => simp at hxy
      | inl i => exact ⟨⟨i, hxy⟩, hy⟩
    let g : H.neighborFinset w₀ → S.1 := fun w ↦ (hex_in w.1 w.2).choose
    have hg : Function.Injective g := by
      intro w₁ w₂ heq; apply Subtype.ext; by_contra hne
      have h1 : Sum.inl (g w₁).1 ∈ B w₁.1 := (hex_in w₁.1 w₁.2).choose_spec
      have h2 : Sum.inl (g w₂).1 ∈ B w₂.1 := (hex_in w₂.1 w₂.2).choose_spec
      rw [heq] at h1; exact Set.disjoint_left.mp (hB.disjoint hne) h1 h2
    have hcard := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe, Fintype.card_coe, ← SimpleGraph.degree, S.2.1] at hcard
    have := H.minDegree_le_degree w₀; omega

private lemma isMinor_of_clique_plus_branch [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) {G : SimpleGraph V}
    (f : Fin (Fintype.card W - 1) → V) (hf : Function.Injective f)
    (hclique : ∀ ⦃i j : Fin (Fintype.card W - 1)⦄, i ≠ j → G.Adj (f i) (f j))
    (U : Set V) (hU_ne : U.Nonempty) (hU_conn : (G.induce U).Connected)
    (hU_disj : Disjoint U (Set.range f))
    (N : Finset (Fin (Fintype.card W - 1))) (hN_card : H.minDegree ≤ N.card)
    (hN_adj : ∀ i ∈ N, ∃ u ∈ U, G.Adj u (f i)) :
    IsMinor H G := by
  classical
  have : Nonempty W := hconn.nonempty
  obtain ⟨w₀, hw₀⟩ := H.exists_minimal_degree_vertex
  let NH := H.neighborFinset w₀
  have hNH_card : NH.card = H.minDegree := by rw [← SimpleGraph.degree, ← hw₀]
  obtain ⟨N', hN'sub, hN'card⟩ := Finset.exists_subset_card_eq hN_card
  let e₁ : NH ≃ N' := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hNH_card, hN'card])
  have hNH_sub : NH ⊆ Finset.univ.erase w₀ := fun x hx ↦
    Finset.mem_erase.mpr ⟨((mem_neighborFinset H w₀ x).mp hx).ne.symm, Finset.mem_univ x⟩
  let e₂ : ((Finset.univ.erase w₀) \ NH : Finset W) ≃
      (Finset.univ \ N' : Finset (Fin (Fintype.card W - 1))) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hNH_sub,
        Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ,
        Finset.card_sdiff_of_subset (Finset.subset_univ N'), Finset.card_univ, Fintype.card_fin,
        hNH_card, hN'card])
  let idx : {w : W // w ≠ w₀} → Fin (Fintype.card W - 1) := fun w ↦
    if h : w.1 ∈ NH then (e₁ ⟨w.1, h⟩).1
    else (e₂ ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, h⟩⟩).1
  have hidx_inj : Function.Injective idx := by
    intro w₁ w₂ heq; apply Subtype.ext
    by_cases h1 : w₁.1 ∈ NH <;> by_cases h2 : w₂.1 ∈ NH <;>
      simp only [idx, h1, h2, ↓reduceDIte] at heq
    · have := e₁.injective (Subtype.ext heq); exact Subtype.mk.inj this
    · exact ((Finset.mem_sdiff.mp (e₂ _).2).2 (heq ▸ (e₁ ⟨w₁.1, h1⟩).2)).elim
    · exact ((Finset.mem_sdiff.mp (e₂ _).2).2 (heq.symm ▸ (e₁ ⟨w₂.1, h2⟩).2)).elim
    · have := e₂.injective (Subtype.ext heq); exact Subtype.mk.inj this
  let B : W → Set V := fun w ↦ if h : w = w₀ then U else {f (idx ⟨w, h⟩)}
  refine (isMinor_iff H G).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w; by_cases h : w = w₀ <;> simp [B, h, hU_ne]
  · intro w; dsimp only [B]; by_cases h : w = w₀
    · rw [dite_eq_left_of_eq_true (eq_true h)]; exact hU_conn
    · rw [dite_eq_right_of_eq_false (eq_false h)]; exact connected_singleton _
  · intro u v huv; rw [Set.disjoint_left]; intro z hzu hzv
    by_cases hu : u = w₀ <;> by_cases hv : v = w₀ <;>
      simp only [B, hu, hv, ↓reduceDIte, Set.mem_singleton_iff] at hzu hzv
    · exact huv (hu.trans hv.symm)
    · exact Set.disjoint_left.mp hU_disj hzu ⟨idx ⟨v, hv⟩, hzv.symm⟩
    · exact Set.disjoint_left.mp hU_disj hzv ⟨idx ⟨u, hu⟩, hzu.symm⟩
    · exact huv (congrArg Subtype.val (hidx_inj (hf (hzu.symm.trans hzv))))
  · intro u v huv
    by_cases hu : u = w₀
    · subst hu; have hv : v ≠ u := huv.ne.symm
      have hvNH : v ∈ NH := (mem_neighborFinset H u v).mpr huv
      have hiN : idx ⟨v, hv⟩ ∈ N := hN'sub (by simp only [idx, hvNH, ↓reduceDIte]; exact (e₁ _).2)
      obtain ⟨x, hxU, hxadj⟩ := hN_adj (idx ⟨v, hv⟩) hiN
      exact ⟨x, by simp [B, hxU], f (idx ⟨v, hv⟩), by simp [B, hv], hxadj⟩
    · by_cases hv : v = w₀
      · subst hv; have huNH : u ∈ NH := (mem_neighborFinset H v u).mpr huv.symm
        have hiN : idx ⟨u, hu⟩ ∈ N := hN'sub (by simp only [idx, huNH, ↓reduceDIte]; exact (e₁ _).2)
        obtain ⟨x, hxU, hxadj⟩ := hN_adj (idx ⟨u, hu⟩) hiN
        exact ⟨f (idx ⟨u, hu⟩), by simp [B, hu], x, by simp [B, hxU], hxadj.symm⟩
      · exact ⟨f (idx ⟨u, hu⟩), by simp [B, hu], f (idx ⟨v, hv⟩), by simp [B, hv],
          hclique fun h ↦ huv.ne (congrArg Subtype.val (hidx_inj h))⟩

/-- `upperBoundBase (Fintype.card W) H.minDegree S₀` is $\mathcal{M}(H)$-saturated. -/
theorem isMinorSaturated_upperBoundBase [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hd : 3 ≤ H.minDegree)
    (S₀ : Finset (Fin (Fintype.card W - 1))) :
    IsMinorSaturated H (upperBoundBase (Fintype.card W) H.minDegree S₀) := by
  classical
  let G := upperBoundBase (Fintype.card W) H.minDegree S₀
  refine isMinorSaturated_iff.mpr ⟨not_isMinor_upperBoundBase hconn hd S₀, fun u v hne hnadj ↦ ?_⟩
  have hcl : ∀ ⦃i j : Fin (Fintype.card W - 1)⦄, i ≠ j →
      (G ⊔ SimpleGraph.edge u v).Adj (Sum.inl i) (Sum.inl j) := fun _ _ hij ↦ Or.inl hij
  have hinl_inr : ∀ (i : Fin (Fintype.card W - 1))
      (T : {S : Finset (Fin (Fintype.card W - 1)) // S.card = H.minDegree - 1 ∧ S ≠ S₀}),
      i ∉ T.1 → IsMinor H (G ⊔ SimpleGraph.edge (Sum.inl i) (Sum.inr T)) := by
    intro i T hiT
    refine isMinor_of_clique_plus_branch hconn Sum.inl Sum.inl_injective
      (fun _ _ hij ↦ Or.inl hij) {Sum.inr T} (Set.singleton_nonempty _) (connected_singleton _)
      (Set.disjoint_left.mpr (by rintro _ rfl ⟨_, h⟩; exact Sum.inl_ne_inr h))
      (insert i T.1) (by rw [Finset.card_insert_of_notMem hiT, T.2.1]; omega) fun k hk ↦ ?_
    refine ⟨Sum.inr T, rfl, ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hkT
    · exact (sup_edge_adj_self Sum.inl_ne_inr).symm
    · exact Or.inl hkT
  rcases u with i | S <;> rcases v with j | T
  · exact (hnadj (fun h ↦ hne (congrArg Sum.inl h))).elim
  · exact hinl_inr i T hnadj
  · rw [edge_comm]; exact hinl_inr j S hnadj
  · have hST : S.1 ≠ T.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
    refine isMinor_of_clique_plus_branch hconn Sum.inl Sum.inl_injective hcl
      {Sum.inr S, Sum.inr T} ⟨Sum.inr S, Or.inl rfl⟩
      (connected_pair (Or.inr (sup_edge_adj_self hne)))
      (Set.disjoint_left.mpr (by rintro _ (rfl | rfl) ⟨_, h⟩ <;> exact Sum.inl_ne_inr h))
      (S.1 ∪ T.1) ?_ fun k hk ↦ ?_
    · have hss : S.1 ⊂ S.1 ∪ T.1 := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun heq ↦ hST
          (Finset.eq_of_subset_of_card_le (heq ▸ Finset.subset_union_right)
            (by rw [S.2.1, T.2.1])).symm⟩
      have hlt := Finset.card_lt_card hss; rw [S.2.1] at hlt; omega
    · rcases Finset.mem_union.mp hk with hkS | hkT
      · exact ⟨Sum.inr S, Or.inl rfl, Or.inl hkS⟩
      · exact ⟨Sum.inr T, Or.inr rfl, Or.inl hkT⟩

/-! ### 3. Gluing `upperBoundBase` Along a Clique of Size `κ(H) - 1` -/

private lemma vertexConnectivity_le_minDegree [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) :
    H.vertexConnectivity.toNat ≤ H.minDegree := by
  classical
  have : Nonempty W := hconn.nonempty
  obtain ⟨w₀, hw₀⟩ := H.exists_minimal_degree_vertex
  let d := H.minDegree
  let κ := H.vertexConnectivity.toNat
  have hκ_eq : (κ : ℕ∞) = H.vertexConnectivity := ENat.natCast_toNat H.vertexConnectivity_ne_top
  have hκ_conn : H.IsVertexConnected κ :=
    (H.isVertexConnected_iff_le_vertexConnectivity κ).mpr (le_of_eq hκ_eq)
  have hκ_card : κ + 1 ≤ Fintype.card W := by
    have := hκ_conn.add_one_le_natCard; rwa [Nat.card_eq_fintype_card] at this
  by_cases htop : d + 1 = Fintype.card W
  · omega
  · have hdlts : d + 1 < Fintype.card W := by have := H.degree_lt_card_verts w₀; omega
    have hnot : ¬ H.IsVertexConnected (d + 1) := by
      intro hc
      have hcardN : (H.neighborSet w₀).encard < (d + 1 : ℕ) := by
        rw [← SimpleGraph.coe_neighborFinset, Set.encard_coe_eq_coe_finsetCard,
          ← SimpleGraph.degree, ← hw₀]
        exact_mod_cast Nat.lt_succ_self d
      have hlt : (insert w₀ (H.neighborFinset w₀)).card < (Finset.univ : Finset W).card := by
        rw [Finset.card_univ]; have := Finset.card_insert_le w₀ (H.neighborFinset w₀)
        rw [← SimpleGraph.degree, ← hw₀] at this; omega
      obtain ⟨w₁, _, hw₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, not_or] at hw₁
      obtain ⟨p⟩ := (isVertexConnected_iff.mp hc).2 hcardN
        ⟨w₀, fun h ↦ H.loopless.irrefl w₀ h⟩
        ⟨w₁, fun h ↦ hw₁.2 ((mem_neighborFinset H w₀ w₁).mpr h)⟩
      cases p with
      | nil => exact hw₁.1 rfl
      | @cons _ z _ hz _ => exact z.2 hz
    have hlt_vc : H.vertexConnectivity < (d + 1 : ℕ) := by
      by_contra hge; push Not at hge
      exact hnot ((H.isVertexConnected_iff_le_vertexConnectivity (d + 1)).mpr hge)
    rw [← hκ_eq] at hlt_vc; have : κ < d + 1 := (by exact_mod_cast hlt_vc); omega

private lemma exists_clique_neighbor_outside {s d : ℕ} {S₀ K₀ : Finset (Fin (s - 1))}
    (hS₀ : S₀.card = d - 1) (hK₀sub : K₀ ⊆ S₀) {x : UpperBoundVertex s d S₀}
    (hx : x ∉ K₀.map ⟨Sum.inl, Sum.inl_injective⟩) :
    ∃ c : Fin (s - 1), c ∉ K₀ ∧
      (x = Sum.inl c ∨ (x.isRight ∧ (upperBoundBase s d S₀).Adj x (Sum.inl c))) := by
  cases x with
  | inl c => exact ⟨c, fun hc ↦ hx (Finset.mem_map.mpr ⟨c, hc, rfl⟩), Or.inl rfl⟩
  | inr S =>
    have hnot_sub : ¬ S.1 ⊆ K₀ := fun hsub ↦ by
      have hKeq : K₀ = S₀ := Finset.eq_of_subset_of_card_le hK₀sub
        (by rw [hS₀, ← S.2.1]; exact Finset.card_le_card hsub)
      exact S.2.2 (Finset.eq_of_subset_of_card_le (hKeq ▸ hsub) (by rw [hS₀, S.2.1]))
    obtain ⟨c, hcS, hcK⟩ := Finset.not_subset.mp hnot_sub
    exact ⟨c, hcK, Or.inr ⟨rfl, hcS⟩⟩

private lemma exists_min_cut_partition [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (hconn : H.Connected) (hHtop : H ≠ ⊤) :
    ∃ W₀ A B : Finset W,
      W₀.card = H.vertexConnectivity.toNat ∧ 1 ≤ A.card ∧ 1 ≤ B.card ∧
      Disjoint A W₀ ∧ Disjoint B W₀ ∧ Disjoint A B ∧
      W₀ ∪ (A ∪ B) = Finset.univ ∧
      ∀ ⦃x y : W⦄, x ∈ A → y ∈ B → ¬ H.Adj x y := by
  classical
  have : Nonempty W := hconn.nonempty
  let s := Fintype.card W
  let κ := H.vertexConnectivity.toNat
  have hκ_eq : (κ : ℕ∞) = H.vertexConnectivity := ENat.natCast_toNat H.vertexConnectivity_ne_top
  have hκ_conn : H.IsVertexConnected κ :=
    (H.isVertexConnected_iff_le_vertexConnectivity κ).mpr (le_of_eq hκ_eq)
  obtain ⟨w₁, w₂, hw12, hnw12⟩ : ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ ¬ H.Adj w₁ w₂ := by
    by_contra hall; push Not at hall; apply hHtop
    ext w₁ w₂; simp only [top_adj]; exact ⟨fun h ↦ h.ne, fun hne ↦ hall w₁ w₂ hne⟩
  have hκ_le : κ + 1 ≤ s - 1 := by
    have hnot_sm1 : ¬ H.IsVertexConnected (s - 1) := by
      intro hc
      let S : Set W := {w₁, w₂}ᶜ
      have hfin : S = (((Finset.univ.erase w₁).erase w₂ : Finset W) : Set W) := by
        ext x; simp [S]
      have hScard : S.encard < ((s - 1 : ℕ) : ℕ∞) := by
        rw [hfin, Set.encard_coe_eq_coe_finsetCard,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        have hs2 : 2 ≤ s := Fintype.one_lt_card_iff.mpr ⟨w₁, w₂, hw12⟩
        exact_mod_cast (show s - 1 - 1 < s - 1 by omega)
      obtain ⟨p⟩ := (isVertexConnected_iff.mp hc).2 hScard ⟨w₁, by simp [S]⟩ ⟨w₂, by simp [S]⟩
      cases p with
      | nil => exact hw12 rfl
      | @cons _ z _ hz _ =>
        change H.Adj w₁ z.1 at hz
        rcases (by simpa [S] using z.2 : z.1 = w₁ ∨ z.1 = w₂) with h1 | h2
        · rw [h1] at hz; exact H.loopless.irrefl w₁ hz
        · rw [h2] at hz; exact hnw12 hz
    have hlt : H.vertexConnectivity < ((s - 1 : ℕ) : ℕ∞) := by
      by_contra hge; push Not at hge
      exact hnot_sm1 ((H.isVertexConnected_iff_le_vertexConnectivity (s - 1)).mpr hge)
    rw [← hκ_eq] at hlt; have : κ < s - 1 := (by exact_mod_cast hlt); omega
  have hnot_succ : ¬ H.IsVertexConnected (κ + 1) := by
    intro hc; have hle := (H.isVertexConnected_iff_le_vertexConnectivity (κ + 1)).mp hc
    rw [← hκ_eq] at hle; have : κ + 1 ≤ κ := (by exact_mod_cast hle); omega
  rw [isVertexConnected_iff] at hnot_succ; push Not at hnot_succ
  obtain ⟨S, hScard, hSnot⟩ := hnot_succ (by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (show κ + 1 + 1 ≤ s by omega))
  let W₀ : Finset W := S.toFinset
  have hW₀coe : (W₀ : Set W) = S := Set.coe_toFinset S
  have hW₀card : W₀.card = κ := by
    have hle : W₀.card ≤ κ := by
      rw [← hW₀coe, Set.encard_coe_eq_coe_finsetCard] at hScard
      have : W₀.card < κ + 1 := (by exact_mod_cast hScard); omega
    have hge : κ ≤ W₀.card := by
      by_contra hlt; push Not at hlt
      exact hSnot ((isVertexConnected_iff.mp hκ_conn).2
        (by rw [← hW₀coe, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt))
    omega
  obtain ⟨a₀, b₀, hab₀⟩ :
      ∃ a₀ b₀ : ↥((W₀ : Set W)ᶜ), ¬ (H.induce (W₀ : Set W)ᶜ).Reachable a₀ b₀ := by
    by_contra hall; push Not at hall; exact hSnot (hW₀coe ▸ hall)
  let A : Finset W := Finset.univ.filter fun w ↦
    ∃ hw : w ∈ (W₀ : Set W)ᶜ, (H.induce (W₀ : Set W)ᶜ).Reachable a₀ ⟨w, hw⟩
  let Bset : Finset W := (Finset.univ \ W₀) \ A
  refine ⟨W₀, A, Bset, hW₀card,
    Finset.card_pos.mpr ⟨a₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀.2, .refl _⟩⟩,
    Finset.card_pos.mpr ⟨b₀.1, Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, b₀.2⟩, fun h ↦ hab₀ (Finset.mem_filter.mp h).2.2⟩⟩,
    Finset.disjoint_left.mpr fun _ hA hW ↦ (Finset.mem_filter.mp hA).2.1 hW,
    Finset.disjoint_left.mpr fun _ hB hW ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hB).1).2 hW,
    Finset.disjoint_left.mpr fun _ hA hB ↦ (Finset.mem_sdiff.mp hB).2 hA, ?_, ?_⟩
  · ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Bset, Finset.mem_sdiff]
    by_cases h1 : w ∈ W₀
    · exact Or.inl h1
    · by_cases h2 : w ∈ A
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨⟨trivial, h1⟩, h2⟩)
  · intro x y hx hy hadj
    obtain ⟨hxW, hrx⟩ := (Finset.mem_filter.mp hx).2
    have hyW : y ∈ (W₀ : Set W)ᶜ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyW,
      hrx.trans (show (H.induce (W₀ : Set W)ᶜ).Adj ⟨x, hxW⟩ ⟨y, hyW⟩ from hadj).reachable⟩)

private lemma sideIdx_injective [DecidableEq W] {m : ℕ}
    {W₀ Side : Finset W} {w_cut : W} (hw_cut : w_cut ∈ W₀) (hdisj : Disjoint Side W₀)
    {K₀ R : Finset (Fin m)} {c : Fin m} (hcK : c ∉ K₀) (hR : R ⊆ Finset.univ \ insert c K₀)
    (eK : (W₀.erase w_cut) ≃ K₀) (eS : Side ≃ R) :
    let idx : W → Fin m := fun w ↦
      if w = w_cut then c
      else if hw : w ∈ W₀.erase w_cut then (eK ⟨w, hw⟩).1
      else if hwS : w ∈ Side then (eS ⟨w, hwS⟩).1 else c
    ∀ ⦃u₁ u₂ : W⦄, u₁ ∈ W₀ ∪ Side → u₂ ∈ W₀ ∪ Side → idx u₁ = idx u₂ → u₁ = u₂ := by
  intro idx u₁ u₂ hu1 hu2 heq
  let inv : Fin m → Option W := fun x ↦
    if h1 : x = c then some w_cut
    else if h2 : x ∈ K₀ then some (eK.symm ⟨x, h2⟩).1
    else if h3 : x ∈ R then some (eS.symm ⟨x, h3⟩).1 else none
  have hinv : ∀ w ∈ W₀ ∪ Side, inv (idx w) = some w := fun w hw ↦ by
    by_cases hwc : w = w_cut
    · subst hwc; simp [idx, inv]
    · rcases Finset.mem_union.mp hw with hW | hS
      · have hw' : w ∈ W₀.erase w_cut := Finset.mem_erase.mpr ⟨hwc, hW⟩
        have hne : (eK ⟨w, hw'⟩).1 ≠ c := fun h ↦ hcK (h ▸ (eK ⟨w, hw'⟩).2)
        have hidx : idx w = (eK ⟨w, hw'⟩).1 := by simp only [idx, hwc, hw', ↓reduceIte, ↓reduceDIte]
        rw [hidx]; simp [inv, hne, (eK ⟨w, hw'⟩).2]
      · have hnW : w ∉ W₀.erase w_cut := fun h ↦
          Finset.disjoint_left.mp hdisj hS (Finset.mem_of_mem_erase h)
        have hnot := (Finset.mem_sdiff.mp (hR (eS ⟨w, hS⟩).2)).2
        have hne : (eS ⟨w, hS⟩).1 ≠ c := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h))
        have hnK : (eS ⟨w, hS⟩).1 ∉ K₀ := fun h ↦ hnot (Finset.mem_insert_of_mem h)
        have hidx : idx w = (eS ⟨w, hS⟩).1 := by
          simp only [idx, hwc, hnW, hS, ↓reduceIte, ↓reduceDIte]
        rw [hidx]; simp [inv, hne, hnK, (eS ⟨w, hS⟩).2]
  exact Option.some.inj ((hinv u₁ hu1).symm.trans (heq ▸ hinv u₂ hu2))

private lemma isMinorSaturated_gluedCopies_upperBoundBase [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hconn : H.Connected) (hd : 3 ≤ H.minDegree)
    {S₀ K₀ : Finset (Fin (Fintype.card W - 1))}
    (hS₀ : S₀.card = H.minDegree - 1)
    (hK₀sub : K₀ ⊆ S₀) (hK₀card : K₀.card = H.vertexConnectivity.toNat - 1) (t : ℕ) :
    IsMinorSaturated H
      (gluedCopies (upperBoundBase (Fintype.card W) H.minDegree S₀)
        (K₀.map ⟨Sum.inl, Sum.inl_injective⟩) t) := by
  classical
  have : Nonempty W := hconn.nonempty
  let G := upperBoundBase (Fintype.card W) H.minDegree S₀
  let K : Finset (UpperBoundVertex (Fintype.card W) H.minDegree S₀) :=
    K₀.map ⟨Sum.inl, Sum.inl_injective⟩
  let κ := H.vertexConnectivity.toNat
  have hds : H.minDegree + 1 ≤ Fintype.card W := by
    obtain ⟨w⟩ := hconn.nonempty
    have := H.minDegree_le_degree w; have := H.degree_lt_card_verts w; omega
  have hκ_eq : (κ : ℕ∞) = H.vertexConnectivity := ENat.natCast_toNat H.vertexConnectivity_ne_top
  have hκ_conn : H.IsVertexConnected κ :=
    (H.isVertexConnected_iff_le_vertexConnectivity κ).mpr (le_of_eq hκ_eq)
  have hκ_pos : 1 ≤ κ := by
    have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hle := (H.isVertexConnected_iff_le_vertexConnectivity 1).mp
      (isVertexConnected_one.mpr ⟨hconn, hnt⟩)
    rw [← hκ_eq] at hle; exact_mod_cast hle
  have hKcl : ∀ ⦃x y : UpperBoundVertex (Fintype.card W) H.minDegree S₀⦄,
      x ∈ K → y ∈ K → x ≠ y → G.Adj x y := fun x y hx hy hne ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact fun h ↦ hne (congrArg Sum.inl h)
  have hKcard : K.card < κ := by rw [Finset.card_map, hK₀card]; omega
  refine isMinorSaturated_iff.mpr ⟨not_isMinor_gluedCopies hκ_conn hKcard hKcl
    (not_isMinor_upperBoundBase hconn hd S₀) t, fun u v hne hnadj ↦ ?_⟩
  have hsame : ∀ (i : Fin t) (u₀ v₀ : UpperBoundVertex (Fintype.card W) H.minDegree S₀),
      u = copyEmb G K i u₀ → v = copyEmb G K i v₀ →
      IsMinor H (gluedCopies G K t ⊔ SimpleGraph.edge u v) := by
    intro i u₀ v₀ hu hv
    have hne₀ : u₀ ≠ v₀ := fun h ↦ hne (hu.trans (h ▸ hv.symm))
    have hnadj₀ : ¬ G.Adj u₀ v₀ := fun h ↦
      hnadj (by rw [hu, hv]; exact (copyEmb G K i).map_rel_iff.mpr h)
    have hmin := (isMinorSaturated_iff.mp (isMinorSaturated_upperBoundBase hconn hd S₀)).2
      hne₀ hnadj₀
    refine hmin.trans (IsMinor.of_injective_of_adj (copyEmb G K i).injective fun x y hxy ↦ ?_)
    have hxy' : G.Adj x y ∨ ((x = u₀ ∧ y = v₀ ∨ x = v₀ ∧ y = u₀) ∧ x ≠ y) := by
      simpa [sup_adj, SimpleGraph.edge_adj] using hxy
    rcases hxy' with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact Or.inl ((copyEmb G K i).map_rel_iff.mpr hG)
    · rw [← hu, ← hv]; exact sup_edge_adj_self hne
    · rw [← hu, ← hv]; exact (sup_edge_adj_self hne).symm
  rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
  · exact (hnadj ((gluedCopies_adj_inl_inl _ _).mpr
      (hKcl a.2 b.2 fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))))).elim
  · exact hsame j a.1 b.1
      (by rw [copyEmb_apply, dite_eq_left_of_eq_true (eq_true a.2)])
      (by rw [copyEmb_apply, dite_eq_right_of_eq_false (eq_false b.2)])
  · exact hsame i a.1 b.1
      (by rw [copyEmb_apply, dite_eq_right_of_eq_false (eq_false a.2)])
      (by rw [copyEmb_apply, dite_eq_left_of_eq_true (eq_true b.2)])
  · by_cases hij : i = j
    · subst hij
      exact hsame i a.1 b.1
        (by rw [copyEmb_apply, dite_eq_right_of_eq_false (eq_false a.2)])
        (by rw [copyEmb_apply, dite_eq_right_of_eq_false (eq_false b.2)])
    · obtain ⟨c₁, hc₁K₀, hc₁⟩ := exists_clique_neighbor_outside hS₀ hK₀sub a.2
      obtain ⟨c₂, hc₂K₀, hc₂⟩ := exists_clique_neighbor_outside hS₀ hK₀sub b.2
      have hmemK : ∀ x : K₀,
          (Sum.inl x.1 : UpperBoundVertex (Fintype.card W) H.minDegree S₀) ∈ K := fun x ↦
        Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩
      have hnotK : ∀ {c : Fin (Fintype.card W - 1)}, c ∉ K₀ →
          (Sum.inl c : UpperBoundVertex (Fintype.card W) H.minDegree S₀) ∉ K := fun hc h ↦ by
        obtain ⟨x, hx, hEq⟩ := Finset.mem_map.mp h; exact hc (Sum.inl.inj hEq ▸ hx)
      let c₁' : GluedVertex (UpperBoundVertex (Fintype.card W) H.minDegree S₀) K t :=
        Sum.inr (i, ⟨Sum.inl c₁, hnotK hc₁K₀⟩)
      let c₂' : GluedVertex (UpperBoundVertex (Fintype.card W) H.minDegree S₀) K t :=
        Sum.inr (j, ⟨Sum.inl c₂, hnotK hc₂K₀⟩)
      let GG := gluedCopies G K t ⊔ SimpleGraph.edge (Sum.inr (i, a)) (Sum.inr (j, b))
      have hclique_copy : ∀ (r : Fin t) (x y : Fin (Fintype.card W - 1)), x ≠ y →
          GG.Adj (copyEmb G K r (Sum.inl x)) (copyEmb G K r (Sum.inl y)) :=
        fun r x y hxy ↦ Or.inl ((copyEmb G K r).map_rel_iff.mpr hxy)
      by_cases hHtop : H = ⊤
      · have hκ_top : H.vertexConnectivity.toNat = Fintype.card W - 1 := by
          have hvc : H.vertexConnectivity = ENat.card W - 1 := by rw [hHtop, vertexConnectivity_top]
          rw [← hκ_eq, ENat.card_eq_coe_fintype_card] at hvc
          have : (κ : ℕ∞) = ((Fintype.card W - 1 : ℕ) : ℕ∞) := by
            rw [hvc, ENat.natCast_sub, Nat.cast_one]
          exact_mod_cast this
        let e : W ≃ K₀ ⊕ Bool := Fintype.equivOfCardEq (by
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool, hK₀card, hκ_top]; omega)
        let B : W → Set (GluedVertex (UpperBoundVertex (Fintype.card W) H.minDegree S₀) K t) :=
          fun w ↦ match e w with
            | Sum.inl x => {Sum.inl ⟨Sum.inl x.1, hmemK x⟩}
            | Sum.inr false => {c₁', Sum.inr (i, a)}
            | Sum.inr true => {c₂', Sum.inr (j, b)}
        let owner : GluedVertex (UpperBoundVertex (Fintype.card W) H.minDegree S₀) K t → Option W :=
          fun z ↦ match z with
            | Sum.inl ⟨Sum.inl x, _⟩ => if h : x ∈ K₀ then some (e.symm (Sum.inl ⟨x, h⟩)) else none
            | Sum.inl ⟨Sum.inr _, _⟩ => none
            | Sum.inr (r, _) =>
                if r = i then some (e.symm (Sum.inr false))
                else if r = j then some (e.symm (Sum.inr true)) else none
        refine (isMinor_iff H GG).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
        · intro w; dsimp only [B]; cases e w with
          | inl x => exact ⟨_, rfl⟩
          | inr f => cases f <;> exact ⟨_, Or.inl rfl⟩
        · intro w; dsimp only [B]; cases e w with
          | inl _ => exact connected_singleton _
          | inr f =>
            cases f
            · refine connected_pair ?_
              rcases hc₁ with hEq | ⟨_, hadj⟩
              · exact Or.inl (congrArg Sum.inr (Prod.ext rfl (Subtype.ext hEq.symm)))
              · exact Or.inr (Or.inl ((gluedCopies_adj_inr_inr _ _ _ _).mpr ⟨rfl, hadj.symm⟩))
            · refine connected_pair ?_
              rcases hc₂ with hEq | ⟨_, hadj⟩
              · exact Or.inl (congrArg Sum.inr (Prod.ext rfl (Subtype.ext hEq.symm)))
              · exact Or.inr (Or.inl ((gluedCopies_adj_inr_inr _ _ _ _).mpr ⟨rfl, hadj.symm⟩))
        · refine pairwise_disjoint_of_owner owner fun w z hz ↦ ?_
          dsimp only [B] at hz
          cases hew : e w with
          | inl x =>
            rw [hew] at hz; rw [Set.mem_singleton_iff.mp hz]
            simp [owner, x.2, ← hew]
          | inr f =>
            rw [hew] at hz
            cases f
            · rcases hz with rfl | rfl <;> simp [owner, c₁', ← hew]
            · rcases hz with rfl | rfl <;> simp [owner, c₂', Ne.symm hij, ← hew]
        · intro w₁ w₂ hadj
          have hene : e w₁ ≠ e w₂ := fun h ↦ hadj.ne (e.injective h)
          cases he1 : e w₁ <;> cases he2 : e w₂
          · rename_i x₁ x₂
            refine ⟨Sum.inl ⟨Sum.inl x₁.1, hmemK x₁⟩, by dsimp only [B]; rw [he1]; rfl,
              Sum.inl ⟨Sum.inl x₂.1, hmemK x₂⟩, by dsimp only [B]; rw [he2]; rfl, Or.inl ?_⟩
            exact (gluedCopies_adj_inl_inl _ _).mpr fun h ↦ hene (by rw [he1, he2, Subtype.ext h])
          · rename_i x₁ f₂; cases f₂
            · exact ⟨Sum.inl ⟨Sum.inl x₁.1, hmemK x₁⟩, by dsimp only [B]; rw [he1]; rfl, c₁',
                by dsimp only [B]; rw [he2]; exact Or.inl rfl,
                Or.inl ((gluedCopies_adj_inl_inr _ _ _).mpr fun h ↦ hc₁K₀ (h ▸ x₁.2))⟩
            · exact ⟨Sum.inl ⟨Sum.inl x₁.1, hmemK x₁⟩, by dsimp only [B]; rw [he1]; rfl, c₂',
                by dsimp only [B]; rw [he2]; exact Or.inl rfl,
                Or.inl ((gluedCopies_adj_inl_inr _ _ _).mpr fun h ↦ hc₂K₀ (h ▸ x₁.2))⟩
          · rename_i f₁ x₂; cases f₁
            · exact ⟨c₁', by dsimp only [B]; rw [he1]; exact Or.inl rfl,
                Sum.inl ⟨Sum.inl x₂.1, hmemK x₂⟩, by dsimp only [B]; rw [he2]; rfl,
                Or.inl ((gluedCopies_adj_inr_inl _ _ _).mpr fun h ↦ hc₁K₀ (h.symm ▸ x₂.2))⟩
            · exact ⟨c₂', by dsimp only [B]; rw [he1]; exact Or.inl rfl,
                Sum.inl ⟨Sum.inl x₂.1, hmemK x₂⟩, by dsimp only [B]; rw [he2]; rfl,
                Or.inl ((gluedCopies_adj_inr_inl _ _ _).mpr fun h ↦ hc₂K₀ (h.symm ▸ x₂.2))⟩
          · rename_i f₁ f₂; cases f₁ <;> cases f₂
            · exact (hene (by rw [he1, he2])).elim
            · exact ⟨Sum.inr (i, a), by dsimp only [B]; rw [he1]; exact Or.inr rfl,
                Sum.inr (j, b), by dsimp only [B]; rw [he2]; exact Or.inr rfl,
                sup_edge_adj_self hne⟩
            · exact ⟨Sum.inr (j, b), by dsimp only [B]; rw [he1]; exact Or.inr rfl,
                Sum.inr (i, a), by dsimp only [B]; rw [he2]; exact Or.inr rfl,
                (sup_edge_adj_self hne).symm⟩
            · exact (hene (by rw [he1, he2])).elim
      · obtain ⟨W₀, A, Bset, hW₀card, hApos, hBpos, hAW₀, hBW₀, hAB, hcov, hno_AB⟩ :=
          exists_min_cut_partition hconn hHtop
        have hsum_card : W₀.card + A.card + Bset.card = Fintype.card W := by
          have h1 := congrArg Finset.card hcov
          rw [Finset.card_univ, Finset.card_union_of_disjoint
            (Finset.disjoint_union_right.mpr ⟨hAW₀.symm, hBW₀.symm⟩),
            Finset.card_union_of_disjoint hAB] at h1
          omega
        obtain ⟨w_cut, hw_cut⟩ := Finset.card_pos.mp (by omega : 0 < W₀.card)
        let W₀' := W₀.erase w_cut
        let eK : W₀' ≃ K₀ := Fintype.equivOfCardEq (by
          rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hw_cut, hW₀card,
            hK₀card])
        obtain ⟨RA', hRA'sub, hRA'card⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ \ insert c₁ K₀ : Finset (Fin (Fintype.card W - 1)))) (n := A.card)
          (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_insert_of_notMem hc₁K₀, hK₀card]; omega)
        obtain ⟨RB', hRB'sub, hRB'card⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ \ insert c₂ K₀ : Finset (Fin (Fintype.card W - 1)))) (n := Bset.card)
          (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_insert_of_notMem hc₂K₀, hK₀card]; omega)
        let eA : A ≃ RA' :=
          Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hRA'card])
        let eB : Bset ≃ RB' :=
          Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hRB'card])
        let U_cut : Set (GluedVertex (UpperBoundVertex (Fintype.card W) H.minDegree S₀) K t) :=
          {c₁', Sum.inr (i, a), Sum.inr (j, b), c₂'}
        let idxI : W → Fin (Fintype.card W - 1) := fun w ↦
          if w = w_cut then c₁
          else if hw : w ∈ W₀' then (eK ⟨w, hw⟩).1
          else if hwA : w ∈ A then (eA ⟨w, hwA⟩).1 else c₁
        let idxJ : W → Fin (Fintype.card W - 1) := fun w ↦
          if w = w_cut then c₂
          else if hw : w ∈ W₀' then (eK ⟨w, hw⟩).1
          else if hwB : w ∈ Bset then (eB ⟨w, hwB⟩).1 else c₂
        let M : W → Set (GluedVertex (UpperBoundVertex (Fintype.card W) H.minDegree S₀) K t) :=
          fun w ↦
            if w = w_cut then U_cut
            else if w ∈ W₀' then {copyEmb G K i (Sum.inl (idxI w))}
            else if w ∈ A then {copyEmb G K i (Sum.inl (idxI w))}
            else {copyEmb G K j (Sum.inl (idxJ w))}
        have hM_cases : ∀ w : W, w = w_cut ∨ w ∈ W₀' ∨ w ∈ A ∨ w ∈ Bset := fun w ↦ by
          have hw : w ∈ W₀ ∪ (A ∪ Bset) := by rw [hcov]; exact Finset.mem_univ w
          rcases Finset.mem_union.mp hw with hW | hAB'
          · by_cases hwc : w = w_cut
            · exact Or.inl hwc
            · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hwc, hW⟩))
          · rcases Finset.mem_union.mp hAB' with hA | hB
            · exact Or.inr (Or.inr (Or.inl hA))
            · exact Or.inr (Or.inr (Or.inr hB))
        have hidxI_inj := sideIdx_injective hw_cut hAW₀ hc₁K₀ hRA'sub eK eA
        have hidxJ_inj := sideIdx_injective hw_cut hBW₀ hc₂K₀ hRB'sub eK eB
        have hidxI_mem : ∀ w ∈ W₀ ∪ A, copyEmb G K i (Sum.inl (idxI w)) ∈ M w := fun w hw ↦ by
          by_cases hwc : w = w_cut
          · subst hwc; simp only [M, idxI, ↓reduceIte, U_cut]
            have : copyEmb G K i (Sum.inl c₁) = c₁' := by simp [copyEmb_apply, hnotK hc₁K₀, c₁']
            rw [this]; exact Or.inl rfl
          · rcases Finset.mem_union.mp hw with hW | hA
            · have hw' : w ∈ W₀' := Finset.mem_erase.mpr ⟨hwc, hW⟩
              simp [M, hwc, hw']
            · have hnW : w ∉ W₀' := fun h ↦
                Finset.disjoint_left.mp hAW₀ hA (Finset.mem_of_mem_erase h)
              simp [M, hwc, hnW, hA]
        have hidxJ_mem : ∀ w ∈ W₀ ∪ Bset, copyEmb G K j (Sum.inl (idxJ w)) ∈ M w := fun w hw ↦ by
          by_cases hwc : w = w_cut
          · subst hwc; simp only [M, idxJ, ↓reduceIte, U_cut]
            have : copyEmb G K j (Sum.inl c₂) = c₂' := by simp [copyEmb_apply, hnotK hc₂K₀, c₂']
            rw [this]; exact Or.inr (Or.inr (Or.inr rfl))
          · rcases Finset.mem_union.mp hw with hW | hB
            · have hw' : w ∈ W₀' := Finset.mem_erase.mpr ⟨hwc, hW⟩
              have hEq : copyEmb G K j (Sum.inl (idxJ w)) = copyEmb G K i (Sum.inl (idxI w)) := by
                have hm := hmemK (eK ⟨w, hw'⟩)
                simp [idxI, idxJ, hwc, hw', copyEmb_apply, hm]
              simp [M, hwc, hw', hEq]
            · have hnW : w ∉ W₀' := fun h ↦
                Finset.disjoint_left.mp hBW₀ hB (Finset.mem_of_mem_erase h)
              have hnA : w ∉ A := fun h ↦ Finset.disjoint_left.mp hAB h hB
              simp [M, hwc, hnW, hnA]
        have hU_conn : (GG.induce U_cut).Connected := by
          have : Nonempty U_cut := ⟨⟨c₁', Or.inl rfl⟩⟩
          have hr1 : (GG.induce U_cut).Reachable
              ⟨c₁', Or.inl rfl⟩ ⟨Sum.inr (i, a), Or.inr (Or.inl rfl)⟩ := by
            rcases hc₁ with hEq | ⟨_, hadj⟩
            · rw [show (⟨c₁', Or.inl rfl⟩ : U_cut) = ⟨Sum.inr (i, a), Or.inr (Or.inl rfl)⟩ from
                Subtype.ext (congrArg Sum.inr (Prod.ext rfl (Subtype.ext hEq.symm)))]
            · exact (show (GG.induce U_cut).Adj _ _ from
                Or.inl ((gluedCopies_adj_inr_inr _ _ _ _).mpr ⟨rfl, hadj.symm⟩)).reachable
          have hr2 : (GG.induce U_cut).Reachable ⟨Sum.inr (i, a), Or.inr (Or.inl rfl)⟩
              ⟨Sum.inr (j, b), Or.inr (Or.inr (Or.inl rfl))⟩ :=
            (show (GG.induce U_cut).Adj _ _ from sup_edge_adj_self hne).reachable
          have hr3 : (GG.induce U_cut).Reachable
              ⟨Sum.inr (j, b), Or.inr (Or.inr (Or.inl rfl))⟩
              ⟨c₂', Or.inr (Or.inr (Or.inr rfl))⟩ := by
            rcases hc₂ with hEq | ⟨_, hadj⟩
            · rw [show (⟨Sum.inr (j, b), Or.inr (Or.inr (Or.inl rfl))⟩ : U_cut) =
                  ⟨c₂', Or.inr (Or.inr (Or.inr rfl))⟩ from
                Subtype.ext (congrArg Sum.inr (Prod.ext rfl (Subtype.ext hEq)))]
            · exact (show (GG.induce U_cut).Adj _ _ from
                Or.inl ((gluedCopies_adj_inr_inr _ _ _ _).mpr ⟨rfl, hadj⟩)).reachable
          have hto : ∀ z : U_cut, (GG.induce U_cut).Reachable ⟨c₁', Or.inl rfl⟩ z := by
            rintro ⟨z, rfl | rfl | rfl | rfl⟩
            exacts [.refl _, hr1, hr1.trans hr2, hr1.trans (hr2.trans hr3)]
          exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩
        let owner : GluedVertex (UpperBoundVertex (Fintype.card W) H.minDegree S₀) K t → Option W :=
          fun z ↦ match z with
            | Sum.inl ⟨Sum.inl x, _⟩ => if h : x ∈ K₀ then some (eK.symm ⟨x, h⟩).1 else none
            | Sum.inl ⟨Sum.inr _, _⟩ => none
            | Sum.inr (r, ⟨Sum.inl x, _⟩) =>
                if r = i then (if h : x ∈ RA' then some (eA.symm ⟨x, h⟩).1 else some w_cut)
                else if r = j then (if h : x ∈ RB' then some (eB.symm ⟨x, h⟩).1 else some w_cut)
                else none
            | Sum.inr (_, ⟨Sum.inr _, _⟩) => some w_cut
        refine (isMinor_iff H GG).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
        · intro w; rcases hM_cases w with rfl | hw' | hwA | hwB
          · exact ⟨c₁', by simp [M, U_cut]⟩
          · exact ⟨_, hidxI_mem w (Finset.mem_union_left _ (Finset.mem_of_mem_erase hw'))⟩
          · exact ⟨_, hidxI_mem w (Finset.mem_union_right _ hwA)⟩
          · exact ⟨_, hidxJ_mem w (Finset.mem_union_right _ hwB)⟩
        · intro w; dsimp only [M]
          by_cases hwc : w = w_cut
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hwc)]; exact hU_conn
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hwc)]
            by_cases hw' : w ∈ W₀'
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hw')]; exact connected_singleton _
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hw')]
              by_cases hwA : w ∈ A
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hwA)]; exact connected_singleton _
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hwA)]; exact connected_singleton _
        · refine pairwise_disjoint_of_owner owner fun w z hz ↦ ?_
          rcases hM_cases w with rfl | hw' | hwA | hwB
          · simp only [M, ↓reduceIte, U_cut, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · have hc1n : c₁ ∉ RA' := fun h ↦
                (Finset.mem_sdiff.mp (hRA'sub h)).2 (Finset.mem_insert_self _ _)
              simp [owner, c₁', hc1n]
            · rcases hc₁ with haEq | ⟨haR, _⟩
              · rcases a with ⟨x | S, haK⟩
                · have hx : x = c₁ := Sum.inl.inj haEq
                  have hxn : x ∉ RA' := fun h ↦
                    (Finset.mem_sdiff.mp (hRA'sub h)).2 (hx ▸ Finset.mem_insert_self _ _)
                  simp [owner, hxn]
                · simp [owner]
              · rcases a with ⟨_ | _, _⟩ <;> simp [owner] at haR ⊢
            · rcases hc₂ with hbEq | ⟨hbR, _⟩
              · rcases b with ⟨x | S, hbK⟩
                · have hx : x = c₂ := Sum.inl.inj hbEq
                  have hxn : x ∉ RB' := fun h ↦
                    (Finset.mem_sdiff.mp (hRB'sub h)).2 (hx ▸ Finset.mem_insert_self _ _)
                  simp [owner, Ne.symm hij, hxn]
                · simp [owner]
              · rcases b with ⟨_ | _, _⟩ <;> simp [owner] at hbR ⊢
            · have hc2n : c₂ ∉ RB' := fun h ↦
                (Finset.mem_sdiff.mp (hRB'sub h)).2 (Finset.mem_insert_self _ _)
              simp [owner, c₂', Ne.symm hij, hc2n]
          · have hwc := (Finset.mem_erase.mp hw').1
            simp only [M, hwc, hw', ↓reduceIte, Set.mem_singleton_iff] at hz; subst hz
            have hm := hmemK (eK ⟨w, hw'⟩)
            simp [owner, idxI, hwc, hw', copyEmb_apply, hm, (eK ⟨w, hw'⟩).2]
          · have hwc : w ≠ w_cut := fun h ↦ Finset.disjoint_left.mp hAW₀ hwA (h ▸ hw_cut)
            have hnW : w ∉ W₀' := fun h ↦
              Finset.disjoint_left.mp hAW₀ hwA (Finset.mem_of_mem_erase h)
            simp only [M, hwc, hnW, hwA, ↓reduceIte, Set.mem_singleton_iff] at hz; subst hz
            have hnK := hnotK fun h ↦
              (Finset.mem_sdiff.mp (hRA'sub (eA ⟨w, hwA⟩).2)).2 (Finset.mem_insert_of_mem h)
            simp [owner, idxI, hwc, hnW, hwA, copyEmb_apply, hnK, (eA ⟨w, hwA⟩).2]
          · have hwc : w ≠ w_cut := fun h ↦ Finset.disjoint_left.mp hBW₀ hwB (h ▸ hw_cut)
            have hnW : w ∉ W₀' := fun h ↦
              Finset.disjoint_left.mp hBW₀ hwB (Finset.mem_of_mem_erase h)
            have hnA : w ∉ A := fun h ↦ Finset.disjoint_left.mp hAB h hwB
            simp only [M, hwc, hnW, hnA, ↓reduceIte, Set.mem_singleton_iff] at hz; subst hz
            have hnK := hnotK fun h ↦
              (Finset.mem_sdiff.mp (hRB'sub (eB ⟨w, hwB⟩).2)).2 (Finset.mem_insert_of_mem h)
            simp [owner, idxJ, hwc, hnW, hwB, copyEmb_apply, hnK, Ne.symm hij, (eB ⟨w, hwB⟩).2]
        · intro u₁ u₂ hadj
          by_cases hside : u₁ ∈ W₀ ∪ A ∧ u₂ ∈ W₀ ∪ A
          · exact ⟨_, hidxI_mem u₁ hside.1, _, hidxI_mem u₂ hside.2,
              hclique_copy i _ _ fun h ↦ hadj.ne (hidxI_inj hside.1 hside.2 h)⟩
          · have hsideB : u₁ ∈ W₀ ∪ Bset ∧ u₂ ∈ W₀ ∪ Bset := by
              have hmem : ∀ w : W, w ∈ W₀ ∪ A ∨ w ∈ Bset := fun w ↦ by
                rcases hM_cases w with rfl | h | h | h
                · exact Or.inl (Finset.mem_union_left _ hw_cut)
                · exact Or.inl (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
                · exact Or.inl (Finset.mem_union_right _ h)
                · exact Or.inr h
              rcases hmem u₁ with h1 | h1 <;> rcases hmem u₂ with h2 | h2
              · exact (hside ⟨h1, h2⟩).elim
              · rcases Finset.mem_union.mp h1 with hW | hA
                · exact ⟨Finset.mem_union_left _ hW, Finset.mem_union_right _ h2⟩
                · exact (hno_AB hA h2 hadj).elim
              · rcases Finset.mem_union.mp h2 with hW | hA
                · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ hW⟩
                · exact (hno_AB hA h1 hadj.symm).elim
              · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩
            exact ⟨_, hidxJ_mem u₁ hsideB.1, _, hidxJ_mem u₂ hsideB.2,
              hclique_copy j _ _ fun h ↦ hadj.ne (hidxJ_inj hsideB.1 hsideB.2 h)⟩

/-! ### 4. Algebraic Inequalities and Theorem 2.2 -/

private lemma cast_choose_two (m : ℕ) :
    ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h := twice_choose_two m
  cases m with
  | zero => simp
  | succ k =>
    have h' : (2 : ℝ) * (((k + 1).choose 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢; linarith

private lemma choose_two_le_choose {m k : ℕ} (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ m) :
    m.choose 2 ≤ m.choose k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases h2 : k = 2
    · subst h2; exact le_rfl
    · by_cases htop : k + 2 = m + 1
      · have hsym := Nat.choose_symm (show k ≤ m + 1 by omega)
        rw [show m + 1 - k = 2 by omega] at hsym; omega
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.choose_succ_succ m 1, Nat.choose_succ_succ m k']
        change m.choose 1 + m.choose 2 ≤ m.choose k' + m.choose (k' + 1)
        rw [Nat.choose_one_right]
        have h1 : m.choose 2 ≤ m.choose k' := ih (by omega) (by omega)
        have h2' : m.choose 2 ≤ m.choose (k' + 1) := ih (by omega) (by omega)
        have hm : m ≤ m.choose 2 := by
          have htw := twice_choose_two m
          have hmul : m * 2 ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
          omega
        omega

private lemma slope_le_theorem_2_2 {s d k : ℕ} (hd : 3 ≤ d) (hds : d + 1 ≤ s) (hk : k ≤ d - 1) :
    (((s - 1).choose 2 + (d - 1) * ((s - 1).choose (d - 1) - 1) - k.choose 2 : ℕ) : ℝ) /
      (((s - 1) + ((s - 1).choose (d - 1) - 1) - k : ℕ) : ℝ) ≤
      (((d : ℝ) - 1) +
        ((((s - 1).choose 2 : ℕ) : ℝ) + ((d.choose 2 : ℕ) : ℝ) -
          ((d : ℝ) - 1) * ((s - 1 : ℕ) : ℝ)) /
        ((((s - 1).choose (d - 1) : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) - (d : ℝ))) := by
  let m := s - 1
  let B := m.choose (d - 1)
  let V := m + (B - 1)
  let E := m.choose 2 + (d - 1) * (B - 1)
  change (((E - k.choose 2 : ℕ) : ℝ) / ((V - k : ℕ) : ℝ)) ≤
    (((d : ℝ) - 1) + (((m.choose 2 : ℕ) : ℝ) + ((d.choose 2 : ℕ) : ℝ) - ((d : ℝ) - 1) * (m : ℝ)) /
      (((B : ℕ) : ℝ) + (m : ℝ) - (d : ℝ)))
  have hm_ge : d ≤ m := by omega
  have hB_ge : d ≤ B := by
    have h1 := Nat.choose_le_choose (d - 1) hm_ge
    have h2 := Nat.choose_symm (show d - 1 ≤ d by omega)
    rw [show d - (d - 1) = 1 by omega, Nat.choose_one_right] at h2; omega
  have hk_le_E : k.choose 2 ≤ E :=
    le_trans (Nat.choose_le_choose 2 (by omega : k ≤ m)) (Nat.le_add_right _ _)
  have hc_le_E : (d - 1).choose 2 ≤ E :=
    le_trans (Nat.choose_le_choose 2 (by omega : d - 1 ≤ m)) (Nat.le_add_right _ _)
  have hk_lt_V : k < V := by omega
  have hc_lt_V : d - 1 < V := by omega
  have hden_k : (0 : ℝ) < ((V - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < V - k by omega)
  have hden_c : (0 : ℝ) < ((V - (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < V - (d - 1) by omega)
  have hden_eq : ((V - (d - 1) : ℕ) : ℝ) = (B : ℝ) + (m : ℝ) - (d : ℝ) := by
    have hr : ((V - (d - 1) : ℕ) : ℝ) + (d : ℝ) = (B : ℝ) + (m : ℝ) := by
      exact_mod_cast (show V - (d - 1) + d = B + m by omega)
    linarith
  have hstep1 : (((E - k.choose 2 : ℕ) : ℝ) / ((V - k : ℕ) : ℝ)) ≤
      (((E - (d - 1).choose 2 : ℕ) : ℝ) / ((V - (d - 1) : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ hden_k hden_c, Nat.cast_sub hk_le_E, Nat.cast_sub hc_le_E,
      Nat.cast_sub (le_of_lt hk_lt_V), Nat.cast_sub (le_of_lt hc_lt_V),
      cast_choose_two k, cast_choose_two (d - 1)]
    have hVval : (V : ℝ) = (m : ℝ) + ((B - 1 : ℕ) : ℝ) := by
      change ((m + (B - 1) : ℕ) : ℝ) = _; push_cast; rfl
    have hEval : (E : ℝ) =
        (m : ℝ) * ((m : ℝ) - 1) / 2 + ((d - 1 : ℕ) : ℝ) * ((B - 1 : ℕ) : ℝ) := by
      change ((m.choose 2 + (d - 1) * (B - 1) : ℕ) : ℝ) = _
      push_cast; rw [cast_choose_two m]
    by_cases hkeq : k = d - 1
    · subst hkeq; linarith
    · let c : ℝ := ((d - 1 : ℕ) : ℝ)
      have hck : (0 : ℝ) ≤ c - (k : ℝ) := by
        have : (k : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk; linarith
      have hck1 : (0 : ℝ) ≤ c - 1 - (k : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at this; linarith
      have hmc : (0 : ℝ) ≤ (m : ℝ) - c := by
        have : ((d - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith
      have hVc_nn : (0 : ℝ) ≤ (V : ℝ) - c := by
        have : ((d - 1 : ℕ) : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr (le_of_lt hc_lt_V); linarith
      have hB1_nn : (0 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hid : 2 * (((E : ℝ) - c * (c - 1) / 2) * ((V : ℝ) - (k : ℝ)) -
          ((E : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2) * ((V : ℝ) - c)) =
          (c - (k : ℝ)) * (((m : ℝ) - c) ^ 2 + ((m : ℝ) - c) +
            2 * ((B - 1 : ℕ) : ℝ) + ((V : ℝ) - c) * (c - 1 - (k : ℝ))) := by
        rw [hEval, hVval]; ring
      have hrhs_nn : 0 ≤ (c - (k : ℝ)) * (((m : ℝ) - c) ^ 2 + ((m : ℝ) - c) +
          2 * ((B - 1 : ℕ) : ℝ) + ((V : ℝ) - c) * (c - 1 - (k : ℝ))) :=
        mul_nonneg hck (by nlinarith [sq_nonneg ((m : ℝ) - c), mul_nonneg hVc_nn hck1])
      linarith
  have hstep2 : (((E - (d - 1).choose 2 : ℕ) : ℝ) / ((V - (d - 1) : ℕ) : ℝ)) =
      ((d : ℝ) - 1) +
        (((m.choose 2 : ℕ) : ℝ) + ((d.choose 2 : ℕ) : ℝ) - ((d : ℝ) - 1) * (m : ℝ)) /
        ((B : ℝ) + (m : ℝ) - (d : ℝ)) := by
    rw [hden_eq] at hden_c ⊢
    have hne : (B : ℝ) + (m : ℝ) - (d : ℝ) ≠ 0 := ne_of_gt hden_c
    have hEc : ((E - (d - 1).choose 2 : ℕ) : ℝ) = (E : ℝ) - (((d - 1).choose 2 : ℕ) : ℝ) :=
      Nat.cast_sub hc_le_E
    have hB1 : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ B)]; simp
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    have hEval : (E : ℝ) = ((m.choose 2 : ℕ) : ℝ) + ((d : ℝ) - 1) * ((B : ℝ) - 1) := by
      change ((m.choose 2 + (d - 1) * (B - 1) : ℕ) : ℝ) = _; push_cast; rw [hd1, hB1]
    rw [hEc, hEval, cast_choose_two (d - 1), cast_choose_two d, hd1]; field_simp [hne]; ring
  linarith

/-- **Theorem 2.2** (`main.tex:53-67`): For any connected graph `H` on `s` vertices with minimum
degree `d ≥ 3`,
`sat(n, M(H)) ≤ ((d - 1) + (choose (s - 1) 2 + choose d 2 - (d - 1)(s - 1)) /
  (choose (s - 1) (d - 1) + (s - 1) - d)) * n + O(1)`. -/
theorem theorem_2_2 [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hd : 3 ≤ H.minDegree) :
    ∃ C : ℝ, ∀ n : ℕ,
      (minorSat n H : ℝ) ≤
        (((H.minDegree : ℝ) - 1) +
          ((((Fintype.card W - 1).choose 2 : ℕ) : ℝ) +
            ((H.minDegree.choose 2 : ℕ) : ℝ) -
            ((H.minDegree : ℝ) - 1) * ((Fintype.card W : ℝ) - 1)) /
          ((((Fintype.card W - 1).choose (H.minDegree - 1) : ℕ) : ℝ) +
            ((Fintype.card W : ℝ) - 1) - (H.minDegree : ℝ))) * (n : ℝ) + C := by
  classical
  have : Nonempty W := hconn.nonempty
  have hds : H.minDegree + 1 ≤ Fintype.card W := by
    obtain ⟨w⟩ := hconn.nonempty
    have := H.minDegree_le_degree w; have := H.degree_lt_card_verts w; omega
  have hκ_le_d : H.vertexConnectivity.toNat ≤ H.minDegree := vertexConnectivity_le_minDegree hconn
  have hnoiso : ∀ w : W, ∃ w' : W, H.Adj w w' := fun w ↦ by
    have hdeg : 3 ≤ (H.neighborFinset w).card := by
      have := H.minDegree_le_degree w; rw [SimpleGraph.degree] at this; omega
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w).card)
    exact ⟨w', (mem_neighborFinset H w w').mp hw'⟩
  obtain ⟨S₀, _, hS₀card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (Fintype.card W - 1)))) (n := H.minDegree - 1)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨K₀, hK₀sub, hK₀card⟩ := Finset.exists_subset_card_eq
    (s := S₀) (n := H.vertexConnectivity.toNat - 1) (by rw [hS₀card]; omega)
  let G := upperBoundBase (Fintype.card W) H.minDegree S₀
  let K : Finset (UpperBoundVertex (Fintype.card W) H.minDegree S₀) :=
    K₀.map ⟨Sum.inl, Sum.inl_injective⟩
  have hKcard : K.card = H.vertexConnectivity.toNat - 1 := by rw [Finset.card_map, hK₀card]
  have hKcl : ∀ ⦃x y : UpperBoundVertex (Fintype.card W) H.minDegree S₀⦄,
      x ∈ K → y ∈ K → x ≠ y → G.Adj x y := fun x y hx hy hne ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact fun h ↦ hne (congrArg Sum.inl h)
  have hKlt : K.card < Fintype.card (UpperBoundVertex (Fintype.card W) H.minDegree S₀) := by
    rw [hKcard, card_upperBoundVertex hS₀card]; omega
  obtain ⟨C, hC⟩ := exists_minorSat_le_linear_of_glued hnoiso hKlt hKcl
    (fun t _ ↦ isMinorSaturated_gluedCopies_upperBoundBase hconn hd hS₀card hK₀sub hK₀card t)
  refine ⟨C, fun n ↦ ?_⟩
  have hslope := slope_le_theorem_2_2 hd hds
    (show H.vertexConnectivity.toNat - 1 ≤ H.minDegree - 1 by omega)
  have hs1 : ((Fintype.card W - 1 : ℕ) : ℝ) = (Fintype.card W : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card W)]; simp
  have hCn := hC n
  rw [ncard_edgeSet_upperBoundBase hS₀card, card_upperBoundVertex hS₀card, hKcard] at hCn
  rw [hs1] at hslope
  linarith [mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg n)]

/-- **Linear Corollary of Theorem 2.2** (`main.tex:69`): If `H` is connected with minimum degree
`d ≥ 3`, then `sat(n, M(H)) ≤ δ(H) * n + O(1)`. -/
theorem corollary_2_2_linear [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hd : 3 ≤ H.minDegree) :
    ∃ C : ℝ, ∀ n : ℕ, (minorSat n H : ℝ) ≤ (H.minDegree : ℝ) * (n : ℝ) + C := by
  obtain ⟨C, hC⟩ := theorem_2_2 hconn hd
  refine ⟨C, fun n ↦ ?_⟩
  set s := Fintype.card W
  set d := H.minDegree
  set m := s - 1
  have hds : d + 1 ≤ s := by
    obtain ⟨w⟩ := hconn.nonempty
    have := H.minDegree_le_degree w; have := H.degree_lt_card_verts w; omega
  have hm_ge : d ≤ m := by omega
  have hB_ge : d ≤ m.choose (d - 1) := by
    have h1 := Nat.choose_le_choose (d - 1) hm_ge
    have h2 := Nat.choose_symm (show d - 1 ≤ d by omega)
    rw [show d - (d - 1) = 1 by omega, Nat.choose_one_right] at h2; omega
  have hs1 : ((s : ℝ) - 1) = (m : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
  have hden_pos : (0 : ℝ) < ((m.choose (d - 1) : ℕ) : ℝ) + (m : ℝ) - (d : ℝ) := by
    have : (d : ℝ) ≤ ((m.choose (d - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hB_ge
    have : (d : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have hfrac_le_one :
      (((m.choose 2 : ℕ) : ℝ) + ((d.choose 2 : ℕ) : ℝ) - ((d : ℝ) - 1) * (m : ℝ)) /
        (((m.choose (d - 1) : ℕ) : ℝ) + (m : ℝ) - (d : ℝ)) ≤ 1 := by
    rw [div_le_one hden_pos]
    by_cases hmd : m = d
    · have h3 : (3 : ℝ) ≤ ((m.choose (d - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans hd hB_ge)
      rw [hmd] at h3 ⊢; rw [cast_choose_two d]; linarith
    · have hch_r : ((m.choose 2 : ℕ) : ℝ) ≤ ((m.choose (d - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (choose_two_le_choose (by omega) (by omega))
      have hdm : ((d.choose 2 : ℕ) : ℝ) + (d : ℝ) ≤ (d : ℝ) * (m : ℝ) := by
        rw [cast_choose_two d]
        have hm1 : (d : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show d + 1 ≤ m by omega)
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
        nlinarith
      linarith
  have hCn := hC n
  rw [hs1] at hCn
  have hmul := mul_le_mul_of_nonneg_right (show (((d : ℝ) - 1) +
      (((m.choose 2 : ℕ) : ℝ) + ((d.choose 2 : ℕ) : ℝ) - ((d : ℝ) - 1) * (m : ℝ)) /
        (((m.choose (d - 1) : ℕ) : ℝ) + (m : ℝ) - (d : ℝ))) ≤ (d : ℝ) by linarith)
    (Nat.cast_nonneg n)
  linarith


end

end Papers.arxiv_2012_03155
