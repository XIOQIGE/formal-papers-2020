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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Star-Minor Upper Bound (Proposition 2.3)

This module proves Proposition 2.3 of Max Aires, *Saturation Numbers for Minors*
(`arXiv:2012.03155`), establishing `sat(n, M(K_{1,r})) ≤ n + O_r(1)` under standard Lean axioms.

## Main declarations
- `starSatGraph`: `K^r` with one edge subdivided into a `k`-vertex path (`main.tex:75-83`).
- `not_isMinor_starSatGraph`: `starSatGraph r k` is `K_{1,r}`-minor-free for `r ≥ 3`, `k ≥ 1`.
- `isMinorSaturated_starSatGraph`: `starSatGraph r k` is `M(K_{1,r})`-saturated.
- `proposition_2_3` and `proposition_2_3_real`: Proposition 2.3 (`main.tex:75-83`).
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

variable {W V : Type*}

private lemma connected_singleton {G : SimpleGraph V} (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  exact ⟨fun a b ↦ by rw [show a = b from Subtype.ext (a.2.trans b.2.symm)]⟩

private lemma twice_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

private lemma sup_edge_adj_self {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    (G ⊔ SimpleGraph.edge u v).Adj u v :=
  Or.inr (by simp [SimpleGraph.edge_adj, hne])

private lemma pairwise_disjoint_of_owner {B : W → Set V} (owner : V → Option W)
    (howner : ∀ w z, z ∈ B w → owner z = some w) :
    Pairwise fun u v ↦ Disjoint (B u) (B v) := by
  intro u v huv; rw [Set.disjoint_left]; intro z hzu hzv
  exact huv (Option.some.inj ((howner u z hzu).symm.trans (howner v z hzv)))

/-! ### 5. Star-Minor Upper Bound (Proposition 2.3) -/

/-- The graph for Proposition 2.3 (`r ≥ 3`, `k ≥ 1`): `K^r` on `Fin r` with the edge `{0, 1}`
replaced by an internal path of `k` vertices `inr 0 — inr 1 — ... — inr (k - 1)`. -/
def starSatGraph (r k : ℕ) : SimpleGraph (Fin r ⊕ Fin k) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j =>
        i ≠ j ∧ ¬ (i.val = 0 ∧ j.val = 1) ∧ ¬ (i.val = 1 ∧ j.val = 0)
    | Sum.inl i, Sum.inr a => (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = k)
    | Sum.inr a, Sum.inl i => (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = k)
    | Sum.inr a, Sum.inr b => a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨by
    rintro (i | a) (j | b) h
    · exact ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by rintro (i | a) h; exacts [h.1 rfl, by omega]⟩

/-- Adjacency between two clique vertices in `starSatGraph`. -/
@[simp] theorem starSatGraph_adj_inl_inl {r k : ℕ} (i j : Fin r) :
    (starSatGraph r k).Adj (Sum.inl i) (Sum.inl j) ↔
      i ≠ j ∧ ¬ (i.val = 0 ∧ j.val = 1) ∧ ¬ (i.val = 1 ∧ j.val = 0) := by rfl

/-- Adjacency between a clique vertex and a path vertex in `starSatGraph`. -/
@[simp] theorem starSatGraph_adj_inl_inr {r k : ℕ} (i : Fin r) (a : Fin k) :
    (starSatGraph r k).Adj (Sum.inl i) (Sum.inr a) ↔
      (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = k) := by rfl

/-- Adjacency between a path vertex and a clique vertex in `starSatGraph`. -/
@[simp] theorem starSatGraph_adj_inr_inl {r k : ℕ} (a : Fin k) (i : Fin r) :
    (starSatGraph r k).Adj (Sum.inr a) (Sum.inl i) ↔
      (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = k) := by rfl

/-- Adjacency between two path vertices in `starSatGraph`. -/
@[simp] theorem starSatGraph_adj_inr_inr {r k : ℕ} (a b : Fin k) :
    (starSatGraph r k).Adj (Sum.inr a) (Sum.inr b) ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val := by rfl

private lemma degree_starSatGraph_inl {r k : ℕ} [DecidableRel (starSatGraph r k).Adj]
    (hr : 3 ≤ r) (hk : 1 ≤ k) (i : Fin r) :
    (starSatGraph r k).degree (Sum.inl i) = r - 1 := by
  change ((starSatGraph r k).neighborFinset (Sum.inl i)).card = r - 1
  by_cases hi0 : i.val = 0
  · let S : Finset (Fin r ⊕ Fin k) :=
      ((Finset.univ.erase i).erase ⟨1, by omega⟩).map ⟨Sum.inl, Sum.inl_injective⟩
    have hset : (starSatGraph r k).neighborFinset (Sum.inl i) =
        insert (Sum.inr ⟨0, by omega⟩) S := by
      ext (j | a) <;> simp [S, mem_neighborFinset, hi0, Fin.ext_iff]; omega
    rw [hset, Finset.card_insert_of_notMem (by simp [S]), Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  · by_cases hi1 : i.val = 1
    · let S : Finset (Fin r ⊕ Fin k) :=
        ((Finset.univ.erase i).erase ⟨0, by omega⟩).map ⟨Sum.inl, Sum.inl_injective⟩
      have hset : (starSatGraph r k).neighborFinset (Sum.inl i) =
          insert (Sum.inr ⟨k - 1, by omega⟩) S := by
        ext (j | a) <;> simp [S, mem_neighborFinset, hi1, Fin.ext_iff] <;> omega
      rw [hset, Finset.card_insert_of_notMem (by simp [S]), Finset.card_map,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    · have hset : (starSatGraph r k).neighborFinset (Sum.inl i) =
          (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (j | a) <;> simp [mem_neighborFinset, hi0, hi1, eq_comm]
      rw [hset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]

private lemma degree_starSatGraph_inr {r k : ℕ} [DecidableRel (starSatGraph r k).Adj]
    (hr : 3 ≤ r) (hk : 1 ≤ k) (a : Fin k) :
    (starSatGraph r k).degree (Sum.inr a) = 2 := by
  change ((starSatGraph r k).neighborFinset (Sum.inr a)).card = 2
  let leftN : Fin r ⊕ Fin k :=
    if h : a.val = 0 then Sum.inl ⟨0, by omega⟩ else Sum.inr ⟨a.val - 1, by omega⟩
  let rightN : Fin r ⊕ Fin k :=
    if h : a.val + 1 = k then Sum.inl ⟨1, by omega⟩ else Sum.inr ⟨a.val + 1, by omega⟩
  have hne : leftN ≠ rightN := by
    simp only [leftN, rightN]
    split_ifs <;> simp [Fin.ext_iff]
  have hset : (starSatGraph r k).neighborFinset (Sum.inr a) = {leftN, rightN} := by
    ext (i | b) <;> rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] <;>
      simp only [leftN, rightN] <;> split_ifs <;> simp [Fin.ext_iff] <;> omega
  rw [hset, Finset.card_pair hne]

/-- Exact edge count of `starSatGraph r k` for `r ≥ 3` and `k ≥ 1`. -/
theorem ncard_edgeSet_starSatGraph {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    (starSatGraph r k).edgeSet.ncard = r.choose 2 + k := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (starSatGraph r k)
  rw [Fintype.sum_sum_type] at hsum
  have h1 : ∑ i : Fin r, (starSatGraph r k).degree (Sum.inl i) = r * (r - 1) := by
    rw [Finset.sum_congr rfl fun i _ ↦ degree_starSatGraph_inl hr hk i]; simp
  have h2 : ∑ a : Fin k, (starSatGraph r k).degree (Sum.inr a) = 2 * k := by
    rw [Finset.sum_congr rfl fun a _ ↦ degree_starSatGraph_inr hr hk a]; simp [mul_comm]
  rw [h1, h2, ← twice_choose_two r] at hsum
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; omega

private lemma walk_inr_hits_between {r k : ℕ} {U : Set (Fin r ⊕ Fin k)}
    {x y : U} (p : ((starSatGraph r k).induce U).Walk x y) :
    (∀ z ∈ p.support, z.1.isRight) →
    ∀ {a b : Fin k}, x.1 = Sum.inr a → y.1 = Sum.inr b →
    ∀ c : Fin k, (a.val ≤ c.val ∧ c.val ≤ b.val) ∨ (b.val ≤ c.val ∧ c.val ≤ a.val) →
    Sum.inr c ∈ U := by
  induction p with
  | @nil u =>
    intro _ a b ha hb c hc
    have := Sum.inr.inj (ha.symm.trans hb)
    rw [show c = a from Fin.ext (by omega), ← ha]; exact u.2
  | @cons u v w huv q ih =>
    intro hright a b ha hb c hc
    have hv_right := hright v (by simp)
    cases hv : v.1 with
    | inl _ => simp [hv] at hv_right
    | inr a' =>
      have hadj : a.val + 1 = a'.val ∨ a'.val + 1 = a.val := by
        change (starSatGraph r k).Adj u.1 v.1 at huv; rw [ha, hv] at huv; exact huv
      by_cases hca : c.val = a.val
      · rw [show c = a from Fin.ext hca, ← ha]; exact u.2
      · exact ih (fun z hz ↦ hright z (by simp [hz])) hv hb c (by omega)

private lemma walk_inr_to_inl_interval {r k : ℕ} {U : Set (Fin r ⊕ Fin k)}
    {x y : U} (p : ((starSatGraph r k).induce U).Walk x y) :
    ∀ {a : Fin k} {i : Fin r}, x.1 = Sum.inr a → y.1 = Sum.inl i →
      (Sum.inl ⟨0, by have := i.isLt; exact Nat.pos_of_ne_zero (by omega)⟩ ∈ U ∧
        ∀ c : Fin k, c.val ≤ a.val → Sum.inr c ∈ U) ∨
      (∃ h1 : 1 < r, Sum.inl ⟨1, h1⟩ ∈ U ∧
        ∀ c : Fin k, a.val ≤ c.val → Sum.inr c ∈ U) := by
  induction p with
  | nil => intro _ _ ha hi; exact (Sum.inr_ne_inl (ha.symm.trans hi)).elim
  | @cons u v w huv q ih =>
    intro a i ha hi
    cases hv : v.1 with
    | inl j =>
      have hadj : (j.val = 0 ∧ a.val = 0) ∨ (j.val = 1 ∧ a.val + 1 = k) := by
        change (starSatGraph r k).Adj u.1 v.1 at huv; rw [ha, hv] at huv; exact huv
      rcases hadj with ⟨hj0, ha0⟩ | ⟨hj1, hak⟩
      · left; refine ⟨by rw [← show j = ⟨0, _⟩ from Fin.ext hj0, ← hv]; exact v.2, fun c hc ↦ ?_⟩
        rw [show c = a from Fin.ext (by omega), ← ha]; exact u.2
      · right; have h1r : 1 < r := by have := j.isLt; omega
        refine ⟨h1r, by rw [← show j = ⟨1, h1r⟩ from Fin.ext hj1, ← hv]; exact v.2, fun c hc ↦ ?_⟩
        rw [show c = a from Fin.ext (by have := c.isLt; omega), ← ha]; exact u.2
    | inr a' =>
      have hadj : a.val + 1 = a'.val ∨ a'.val + 1 = a.val := by
        change (starSatGraph r k).Adj u.1 v.1 at huv; rw [ha, hv] at huv; exact huv
      rcases ih hv hi with ⟨h0, hdown⟩ | ⟨h1r, h1, hup⟩
      · left; refine ⟨h0, fun c hc ↦ ?_⟩
        by_cases hca : c.val = a.val
        · rw [show c = a from Fin.ext hca, ← ha]; exact u.2
        · exact hdown c (by omega)
      · right; refine ⟨h1r, h1, fun c hc ↦ ?_⟩
        by_cases hca : c.val = a.val
        · rw [show c = a from Fin.ext hca, ← ha]; exact u.2
        · exact hup c (by omega)

/-- Single-pass induction: if `U ∩ C = {u₀, u₁}` then any walk in `U` from `u₀` to `u₁` forces
every path vertex `Sum.inr c` into `U`. -/
private lemma walk_u0_to_u1_fills_path {r k : ℕ} (hr : 3 ≤ r) {U : Set (Fin r ⊕ Fin k)}
    (hUC : ∀ i : Fin r, Sum.inl i ∈ U → i.val = 0 ∨ i.val = 1)
    {x y : U} (p : ((starSatGraph r k).induce U).Walk x y) :
    y.1 = Sum.inl ⟨1, by omega⟩ →
    x.1 = Sum.inl ⟨1, by omega⟩ ∨
      (∃ b : Fin k, x.1 = Sum.inr b ∧ ∀ t : Fin k, b.val ≤ t.val → Sum.inr t ∈ U) ∨
      (∀ t : Fin k, Sum.inr t ∈ U) := by
  induction p with
  | nil => intro hy; exact Or.inl hy
  | @cons u v w huv q ih =>
    intro hy
    rcases ih hy with hv1 | ⟨b', hvb', hup⟩ | hall
    · cases hu : u.1 with
      | inl i =>
        change (starSatGraph r k).Adj u.1 v.1 at huv; rw [hu, hv1] at huv
        rcases hUC i (hu ▸ u.2) with hi0 | hi1
        · exact (huv.2.1 ⟨hi0, rfl⟩).elim
        · exact (huv.1 (Fin.ext hi1)).elim
      | inr b =>
        change (starSatGraph r k).Adj u.1 v.1 at huv; rw [hu, hv1] at huv
        rcases huv with ⟨h10, _⟩ | ⟨_, hbk⟩
        · simp at h10
        · refine Or.inr (Or.inl ⟨b, rfl, fun t ht ↦ ?_⟩)
          rw [show t = b from Fin.ext (by have := t.isLt; omega), ← hu]; exact u.2
    · cases hu : u.1 with
      | inl i =>
        change (starSatGraph r k).Adj u.1 v.1 at huv; rw [hu, hvb'] at huv
        rcases huv with ⟨_, hb0⟩ | ⟨hi1, _⟩
        · exact Or.inr (Or.inr fun t ↦ hup t (by omega))
        · exact Or.inl (congrArg Sum.inl (Fin.ext hi1))
      | inr b =>
        change (starSatGraph r k).Adj u.1 v.1 at huv
        rw [hu, hvb', starSatGraph_adj_inr_inr] at huv
        refine Or.inr (Or.inl ⟨b, rfl, fun t ht ↦ ?_⟩)
        by_cases htb : t.val = b.val
        · rw [show t = b from Fin.ext htb, ← hu]; exact u.2
        · exact hup t (by omega)
    · exact Or.inr (Or.inr hall)

/-- `starSatGraph r k` contains no `K_{1,r}`-minor when `r ≥ 3` and `k ≥ 1`. -/
theorem not_isMinor_starSatGraph {r k : ℕ} (hr : 3 ≤ r) (_hk : 1 ≤ k) :
    ¬ IsMinor (completeBipartiteGraph (Fin 1) (Fin r)) (starSatGraph r k) := by
  classical
  intro hmin
  let G := starSatGraph r k
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  let U := B (Sum.inl 0)
  let Vm : Fin r → Set (Fin r ⊕ Fin k) := fun m ↦ B (Sum.inr m)
  have hUV_adj : ∀ m : Fin r, ∃ u ∈ U, ∃ v ∈ Vm m, G.Adj u v := fun m ↦
    hB.exists_adj (show (completeBipartiteGraph (Fin 1) (Fin r)).Adj (Sum.inl 0) (Sum.inr m)
      from Or.inl ⟨rfl, rfl⟩)
  have hUV_disj : ∀ m : Fin r, Disjoint U (Vm m) := fun _ ↦ hB.disjoint Sum.inl_ne_inr
  have hVV_disj : ∀ {m₁ m₂ : Fin r}, m₁ ≠ m₂ → Disjoint (Vm m₁) (Vm m₂) := fun h ↦
    hB.disjoint fun heq ↦ h (Sum.inr.inj heq)
  let u₀ : Fin r := ⟨0, by omega⟩
  let u₁ : Fin r := ⟨1, by omega⟩
  have hu₀_val : u₀.val = 0 := rfl
  have hu₁_val : u₁.val = 1 := rfl
  have hu01 : u₀ ≠ u₁ := fun h ↦ by have := congrArg Fin.val h; omega
  let Pbd : Finset (Fin k) := Finset.univ.filter fun a ↦
    Sum.inr a ∉ U ∧ ∃ u ∈ U, G.Adj u (Sum.inr a)
  by_cases hUC_empty : ∀ i : Fin r, Sum.inl i ∉ U
  · let U_idx : Finset (Fin k) := Finset.univ.filter fun a ↦ Sum.inr a ∈ U
    have hU_ne : U_idx.Nonempty := by
      obtain ⟨x, hx⟩ := hB.nonempty (Sum.inl 0)
      cases x with
      | inl i => exact (hUC_empty i hx).elim
      | inr a => exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    let aMin := U_idx.min' hU_ne
    let aMax := U_idx.max' hU_ne
    have hU_ivl : ∀ c : Fin k, aMin.val ≤ c.val → c.val ≤ aMax.val → Sum.inr c ∈ U :=
      fun c h1 h2 ↦ by
      obtain ⟨p⟩ := hB.connected (Sum.inl 0)
        ⟨Sum.inr aMin, (Finset.mem_filter.mp (Finset.min'_mem U_idx hU_ne)).2⟩
        ⟨Sum.inr aMax, (Finset.mem_filter.mp (Finset.max'_mem U_idx hU_ne)).2⟩
      exact walk_inr_hits_between p (fun z _ ↦ by
        cases hz : z.1 with | inl i => exact (hUC_empty i (hz ▸ z.2)).elim | inr _ => rfl)
        rfl rfl c (Or.inl ⟨h1, h2⟩)
    let leftExt : Fin r ⊕ Fin k :=
      if h : aMin.val = 0 then Sum.inl u₀ else Sum.inr ⟨aMin.val - 1, by omega⟩
    let rightExt : Fin r ⊕ Fin k :=
      if h : aMax.val + 1 = k then Sum.inl u₁ else Sum.inr ⟨aMax.val + 1, by omega⟩
    have hbd_sub : ∀ v : Fin r ⊕ Fin k, v ∉ U → (∃ u ∈ U, G.Adj u v) →
        v = leftExt ∨ v = rightExt := by
      intro v hvU ⟨u, huU, huv⟩
      cases u with
      | inl i => exact (hUC_empty i huU).elim
      | inr a =>
        have ha_mem : a ∈ U_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU⟩
        have ha_min : aMin.val ≤ a.val := Finset.min'_le U_idx a ha_mem
        have ha_max : a.val ≤ aMax.val := Finset.le_max' U_idx a ha_mem
        cases v with
        | inl i =>
          rcases huv with ⟨hi0, ha0⟩ | ⟨hi1, hak⟩
          · left; have hmin0 : aMin.val = 0 := by omega
            simp only [leftExt, hmin0, ↓reduceDIte]; exact congrArg Sum.inl (Fin.ext hi0)
          · right; have hmax1 : aMax.val + 1 = k := by have := aMax.isLt; omega
            simp only [rightExt, hmax1, ↓reduceDIte]; exact congrArg Sum.inl (Fin.ext hi1)
        | inr b =>
          rcases huv with h1 | h2
          · right; have hba : aMax.val < b.val := by_contra fun hle ↦ by
              push Not at hle; exact hvU (hU_ivl b (by omega) hle)
            have hmax_lt : ¬ aMax.val + 1 = k := by have := b.isLt; omega
            simp only [rightExt, hmax_lt, ↓reduceDIte]
            exact congrArg Sum.inr (Fin.ext (show b.val = aMax.val + 1 by omega))
          · left; have hba : b.val < aMin.val := by_contra fun hle ↦ by
              push Not at hle; exact hvU (hU_ivl b hle (by omega))
            have hmin_ne : ¬ aMin.val = 0 := by omega
            simp only [leftExt, hmin_ne, ↓reduceDIte]
            exact congrArg Sum.inr (Fin.ext (show b.val = aMin.val - 1 by omega))
    have hex_ext :
        ∀ m : Fin r, ∃ v ∈ ({leftExt, rightExt} : Finset (Fin r ⊕ Fin k)), v ∈ Vm m := fun m ↦ by
      obtain ⟨u, huU, v, hvV, huv⟩ := hUV_adj m
      rcases hbd_sub v (fun hv ↦ Set.disjoint_left.mp (hUV_disj m) hv hvV) ⟨u, huU, huv⟩ with
        rfl | rfl
      · exact ⟨leftExt, Finset.mem_insert_self _ _, hvV⟩
      · exact ⟨rightExt, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hvV⟩
    let f : Fin r → ({leftExt, rightExt} : Finset (Fin r ⊕ Fin k)) := fun m ↦
      ⟨(hex_ext m).choose, (hex_ext m).choose_spec.1⟩
    have hf : Function.Injective f := fun m₁ m₂ heq ↦ by_contra fun hne ↦ by
      have h1 : (f m₁).1 ∈ Vm m₁ := (hex_ext m₁).choose_spec.2
      have h2 : (f m₂).1 ∈ Vm m₂ := (hex_ext m₂).choose_spec.2
      rw [congrArg Subtype.val heq] at h1; exact Set.disjoint_left.mp (hVV_disj hne) h1 h2
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    have : ({leftExt, rightExt} : Finset (Fin r ⊕ Fin k)).card ≤ 2 := Finset.card_le_two; omega
  · push Not at hUC_empty
    obtain ⟨i₀, hi₀U⟩ := hUC_empty
    have hU_path_side : ∀ a : Fin k, Sum.inr a ∈ U →
        (Sum.inl u₀ ∈ U ∧ ∀ c : Fin k, c.val ≤ a.val → Sum.inr c ∈ U) ∨
        (Sum.inl u₁ ∈ U ∧ ∀ c : Fin k, a.val ≤ c.val → Sum.inr c ∈ U) := fun a haU ↦ by
      obtain ⟨p⟩ := hB.connected (Sum.inl 0) ⟨Sum.inr a, haU⟩ ⟨Sum.inl i₀, hi₀U⟩
      rcases walk_inr_to_inl_interval p rfl rfl with ⟨h0, hd⟩ | ⟨_, h1, hu⟩
      · exact Or.inl ⟨h0, hd⟩
      · exact Or.inr ⟨h1, hu⟩
    have hPbd_side : ∀ a ∈ Pbd,
        (Sum.inl u₀ ∈ U ∧ ∀ c : Fin k, c.val < a.val → Sum.inr c ∈ U) ∨
        (Sum.inl u₁ ∈ U ∧ ∀ c : Fin k, a.val < c.val → Sum.inr c ∈ U) := fun a ha ↦ by
      obtain ⟨haU, u, huU, hua⟩ := (Finset.mem_filter.mp ha).2
      cases u with
      | inl i =>
        rcases hua with ⟨hi0, ha0⟩ | ⟨hi1, hak⟩
        · exact Or.inl ⟨by rw [show u₀ = i from Fin.ext hi0.symm]; exact huU, fun _ _ ↦ by omega⟩
        · exact Or.inr ⟨by rw [show u₁ = i from Fin.ext hi1.symm]; exact huU,
            fun c _ ↦ by have := c.isLt; omega⟩
      | inr b =>
        rcases hua with hba | hab
        · rcases hU_path_side b huU with ⟨h0, hdown⟩ | ⟨_, hup⟩
          · exact Or.inl ⟨h0, fun c hc ↦ hdown c (by omega)⟩
          · exact (haU (hup a (by omega))).elim
        · rcases hU_path_side b huU with ⟨_, hdown⟩ | ⟨h1, hup⟩
          · exact (haU (hdown a (by omega))).elim
          · exact Or.inr ⟨h1, fun c hc ↦ hup c (by omega)⟩
    have hPbd_card : Pbd.card ≤
        (if Sum.inl u₀ ∈ U then 1 else 0) + (if Sum.inl u₁ ∈ U then 1 else 0) := by
      let PL := Pbd.filter fun a ↦ Sum.inl u₀ ∈ U ∧ ∀ c : Fin k, c.val < a.val → Sum.inr c ∈ U
      let PR := Pbd.filter fun a ↦ Sum.inl u₁ ∈ U ∧ ∀ c : Fin k, a.val < c.val → Sum.inr c ∈ U
      have hsub : Pbd ⊆ PL ∪ PR := fun a ha ↦ by
        rw [Finset.mem_union]; rcases hPbd_side a ha with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨ha, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨ha, h⟩)
      have hPL : PL.card ≤ if Sum.inl u₀ ∈ U then 1 else 0 := by
        by_cases h0 : Sum.inl u₀ ∈ U
        · simp only [h0, ↓reduceIte]
          refine Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hne ↦ ?_
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
              ((Finset.mem_filter.mp hb).2.2 a hlt)
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
              ((Finset.mem_filter.mp ha).2.2 b hgt)
        · simp only [h0, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          exact fun a ha ↦ h0 (Finset.mem_filter.mp ha).2.1
      have hPR : PR.card ≤ if Sum.inl u₁ ∈ U then 1 else 0 := by
        by_cases h1 : Sum.inl u₁ ∈ U
        · simp only [h1, ↓reduceIte]
          refine Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hne ↦ ?_
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
              ((Finset.mem_filter.mp ha).2.2 b hlt)
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
              ((Finset.mem_filter.mp hb).2.2 a hgt)
        · simp only [h1, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          exact fun a ha ↦ h1 (Finset.mem_filter.mp ha).2.1
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add hPL hPR))
    let UC : Finset (Fin r) := Finset.univ.filter fun i ↦ Sum.inl i ∈ U
    let IC : Finset (Fin r) := Finset.univ.filter fun m ↦ ∃ i : Fin r, Sum.inl i ∈ Vm m
    let IP : Finset (Fin r) := Finset.univ \ IC
    have hIC_IP : IC.card + IP.card = r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have : IC.card ≤ r := by simpa [Fintype.card_fin] using Finset.card_le_univ IC
      omega
    have hUC_IC : UC.card + IC.card ≤ r := by
      let f : UC ⊕ IC → Fin r := fun x ↦ match x with
        | Sum.inl i => i.1 | Sum.inr m => (Finset.mem_filter.mp m.2).2.choose
      have hf : Function.Injective f := by
        rintro (i₁ | m₁) (i₂ | m₂) heq
        · exact congrArg Sum.inl (Subtype.ext heq)
        · exfalso; have h2 : Sum.inl (f (Sum.inr m₂)) ∈ Vm m₂.1 :=
            (Finset.mem_filter.mp m₂.2).2.choose_spec
          have heq' : i₁.1 = f (Sum.inr m₂) := heq
          exact Set.disjoint_left.mp (hUV_disj m₂.1) (Finset.mem_filter.mp i₁.2).2 (heq' ▸ h2)
        · exfalso; have h1 : Sum.inl (f (Sum.inr m₁)) ∈ Vm m₁.1 :=
            (Finset.mem_filter.mp m₁.2).2.choose_spec
          have heq' : f (Sum.inr m₁) = i₂.1 := heq
          exact Set.disjoint_left.mp (hUV_disj m₁.1) (Finset.mem_filter.mp i₂.2).2 (heq' ▸ h1)
        · apply congrArg Sum.inr; apply Subtype.ext; by_contra hne
          have h1 : Sum.inl (f (Sum.inr m₁)) ∈ Vm m₁.1 := (Finset.mem_filter.mp m₁.2).2.choose_spec
          have h2 : Sum.inl (f (Sum.inr m₂)) ∈ Vm m₂.1 := (Finset.mem_filter.mp m₂.2).2.choose_spec
          exact Set.disjoint_left.mp (hVV_disj hne) h1 (heq ▸ h2)
      have hle := Fintype.card_le_of_injective f hf
      rwa [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin] at hle
    have hIP_le_Pbd : IP.card ≤ Pbd.card := by
      have hex_p : ∀ m : IP, ∃ a : Pbd, Sum.inr a.1 ∈ Vm m.1 := fun m ↦ by
        obtain ⟨u, huU, v, hvV, huv⟩ := hUV_adj m.1
        cases v with
        | inl i => exact ((Finset.mem_sdiff.mp m.2).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hvV⟩)).elim
        | inr a => exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h ↦ Set.disjoint_left.mp (hUV_disj m.1) h hvV, u, huU, huv⟩⟩, hvV⟩
      let g : IP → Pbd := fun m ↦ (hex_p m).choose
      have hg : Function.Injective g := fun m₁ m₂ heq ↦ Subtype.ext (by_contra fun hne ↦ by
        have h1 : Sum.inr (g m₁).1 ∈ Vm m₁.1 := (hex_p m₁).choose_spec
        have h2 : Sum.inr (g m₂).1 ∈ Vm m₂.1 := (hex_p m₂).choose_spec
        rw [heq] at h1; exact Set.disjoint_left.mp (hVV_disj hne) h1 h2)
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hg
    have hm01_le_UC : (if Sum.inl u₀ ∈ U then 1 else 0) + (if Sum.inl u₁ ∈ U then 1 else 0) ≤
        UC.card := by
      by_cases h0 : Sum.inl u₀ ∈ U <;> by_cases h1 : Sum.inl u₁ ∈ U <;>
        simp only [h0, h1, ↓reduceIte]
      · have hsub : ({u₀, u₁} : Finset (Fin r)) ⊆ UC := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hu01] at this
      · exact Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      · exact Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
      · exact Nat.zero_le _
    have hUC_pos : 1 ≤ UC.card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀U⟩⟩
    have hUC_12 : UC.card = 1 ∨ UC.card = 2 := by
      by_cases h0 : Sum.inl u₀ ∈ U <;> by_cases h1 : Sum.inl u₁ ∈ U <;>
        simp only [h0, h1, ↓reduceIte] at hPbd_card hm01_le_UC <;> omega
    rcases hUC_12 with hUC1 | hUC2
    · have hIC_eq : IC.card = r - 1 := by omega
      have hIP_eq : IP.card = 1 := by omega
      have hPbd_eq : Pbd.card = 1 := by omega
      have hex_m_only : ∀ j : Fin r, Sum.inl j ∉ U →
          ∃ m ∈ IC, Sum.inl j ∈ Vm m ∧ ∀ j' : Fin r, Sum.inl j' ∈ Vm m → j' = j := fun j hjU ↦ by
        let fC : IC → (Finset.univ \ UC : Finset (Fin r)) := fun m ↦
          ⟨(Finset.mem_filter.mp m.2).2.choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hU ↦
            Set.disjoint_left.mp (hUV_disj m.1) (Finset.mem_filter.mp hU).2
              (Finset.mem_filter.mp m.2).2.choose_spec⟩⟩
        have hfC_inj : Function.Injective fC := fun m₁ m₂ heq ↦ Subtype.ext (by_contra fun hne ↦ by
          have h1 : Sum.inl (fC m₁).1 ∈ Vm m₁.1 := (Finset.mem_filter.mp m₁.2).2.choose_spec
          have h2 : Sum.inl (fC m₂).1 ∈ Vm m₂.1 := (Finset.mem_filter.mp m₂.2).2.choose_spec
          rw [congrArg Subtype.val heq] at h1; exact Set.disjoint_left.mp (hVV_disj hne) h1 h2)
        have hfC_surj : Function.Surjective fC :=
          ((Fintype.bijective_iff_injective_and_card fC).mpr
            ⟨hfC_inj, by
              rw [Fintype.card_coe, Fintype.card_coe,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin]
              omega⟩).2
        obtain ⟨m, hm⟩ := hfC_surj ⟨j, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun h ↦ hjU (Finset.mem_filter.mp h).2⟩⟩
        have hmj : (fC m).1 = j := congrArg Subtype.val hm
        have hjV : Sum.inl j ∈ Vm m.1 := by
          rw [← hmj]; exact (Finset.mem_filter.mp m.2).2.choose_spec
        refine ⟨m.1, m.2, hjV, fun j' hj'V ↦ by_contra fun hne ↦ ?_⟩
        obtain ⟨m', hm'⟩ := hfC_surj ⟨j', Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun h ↦ Set.disjoint_left.mp (hUV_disj m.1)
            (Finset.mem_filter.mp h).2 hj'V⟩⟩
        have hmj' : (fC m').1 = j' := congrArg Subtype.val hm'
        have hj'V' : Sum.inl j' ∈ Vm m'.1 := by
          rw [← hmj']; exact (Finset.mem_filter.mp m'.2).2.choose_spec
        have hmeq : m = m' := by_contra fun hmn ↦
          Set.disjoint_left.mp (hVV_disj fun h ↦ hmn (Subtype.ext h)) hj'V hj'V'
        exact hne (congrArg Subtype.val (hm'.symm.trans (hmeq ▸ hm)))
      obtain ⟨mP, hmP⟩ := Finset.card_pos.mp (by omega : 0 < IP.card)
      obtain ⟨uP, huPU, vP, hvPV, huvP⟩ := hUV_adj mP
      obtain ⟨aP, rfl, haP_Pbd⟩ : ∃ aP : Fin k, vP = Sum.inr aP ∧ aP ∈ Pbd := by
        cases vP with
        | inl j => exact ((Finset.mem_sdiff.mp hmP).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hvPV⟩)).elim
        | inr a => exact ⟨a, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h ↦ Set.disjoint_left.mp (hUV_disj mP) h hvPV, uP, huPU, huvP⟩⟩
      have hcontra_opp : ∀ (cIn cOut : Fin r), Sum.inl cIn ∈ U → Sum.inl cOut ∉ U →
          ¬ G.Adj (Sum.inl cIn) (Sum.inl cOut) →
          (∀ a : Fin k, Sum.inr a ∈ U → G.Adj (Sum.inr a) (Sum.inl cOut) → Sum.inr aP ∈ U) →
          False := fun cIn cOut hIn hOut hnoEdge hpathFull ↦ by
        obtain ⟨m₁, hm₁IC, hOutV, hOut_only⟩ := hex_m_only cOut hOut
        obtain ⟨u, huU, v, hvV, huv⟩ := hUV_adj m₁
        obtain ⟨a₁, rfl, ha₁_Pbd⟩ : ∃ a₁ : Fin k, v = Sum.inr a₁ ∧ a₁ ∈ Pbd := by
          cases v with
          | inl j =>
            have hj : j = cOut := hOut_only j hvV; subst hj
            cases u with
            | inl i =>
              have hi : i = cIn := Finset.card_le_one.mp (le_of_eq hUC1)
                i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU⟩)
                cIn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩)
              subst hi; exact (hnoEdge huv).elim
            | inr a => exact (Set.disjoint_left.mp (hUV_disj mP) (hpathFull a huU huv) hvPV).elim
          | inr a => exact ⟨a, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h ↦ Set.disjoint_left.mp (hUV_disj m₁) h hvV, u, huU, huv⟩⟩
        have ha_eq : a₁ = aP := Finset.card_le_one.mp (le_of_eq hPbd_eq) a₁ ha₁_Pbd aP haP_Pbd
        exact Set.disjoint_left.mp
          (hVV_disj (m₁ := m₁) (m₂ := mP) fun h ↦ (Finset.mem_sdiff.mp hmP).2 (h ▸ hm₁IC))
          hvV (ha_eq ▸ hvPV)
      by_cases h0 : Sum.inl u₀ ∈ U <;> by_cases h1 : Sum.inl u₁ ∈ U <;>
        simp only [h0, h1, ↓reduceIte] at hPbd_card hm01_le_UC
      · omega
      · exact hcontra_opp u₀ u₁ h0 h1 (fun h ↦ h.2.1 ⟨rfl, rfl⟩) fun a haU huv ↦ by
          rcases huv with ⟨h10, _⟩ | ⟨_, hak⟩
          · exact absurd h10 (by omega)
          · rcases hU_path_side a haU with ⟨_, hdown⟩ | ⟨h1', _⟩
            · exact hdown aP (by have := aP.isLt; omega)
            · exact (h1 h1').elim
      · exact hcontra_opp u₁ u₀ h1 h0 (fun h ↦ h.2.2 ⟨rfl, rfl⟩) fun a haU huv ↦ by
          rcases huv with ⟨_, ha0⟩ | ⟨h01, _⟩
          · rcases hU_path_side a haU with ⟨h0', _⟩ | ⟨_, hup⟩
            · exact (h0 h0').elim
            · exact hup aP (by omega)
          · exact absurd h01 (by omega)
      · omega
    · have h01 : Sum.inl u₀ ∈ U ∧ Sum.inl u₁ ∈ U := by
        by_cases h0 : Sum.inl u₀ ∈ U <;> by_cases h1 : Sum.inl u₁ ∈ U
        · exact ⟨h0, h1⟩
        all_goals simp only [h0, h1, ↓reduceIte] at hPbd_card; omega
      have hUC_eq : ∀ i : Fin r, Sum.inl i ∈ U → i.val = 0 ∨ i.val = 1 := fun i hiU ↦ by
        have hsub : ({u₀, u₁} : Finset (Fin r)) ⊆ UC := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01.1⟩
          · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01.2⟩
        have heq : ({u₀, u₁} : Finset (Fin r)) = UC :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hu01, hUC2])
        rcases (by simpa using (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiU⟩ :
            i ∈ ({u₀, u₁} : Finset (Fin r))) : i = u₀ ∨ i = u₁) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      obtain ⟨p⟩ := hB.connected (Sum.inl 0) ⟨Sum.inl u₀, h01.1⟩ ⟨Sum.inl u₁, h01.2⟩
      have hall_inr : ∀ t : Fin k, Sum.inr t ∈ U := by
        rcases walk_u0_to_u1_fills_path hr hUC_eq p rfl with h1 | ⟨_, h2, _⟩ | hall
        · exact (hu01 (Sum.inl.inj h1)).elim
        · exact (Sum.inl_ne_inr h2).elim
        · exact hall
      have hPbd0 : Pbd.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        exact fun a ha ↦ (Finset.mem_filter.mp ha).2.1 (hall_inr a)
      omega

private lemma isMinor_star_of_degree_ge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {v : V} (hdeg : r ≤ G.degree v) :
    IsMinor (completeBipartiteGraph (Fin 1) (Fin r)) G := by
  classical
  obtain ⟨N, hNsub, hNcard⟩ := Finset.exists_subset_card_eq
    (s := G.neighborFinset v) (n := r) (by rwa [← SimpleGraph.degree])
  let e : Fin r ≃ N := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hNcard])
  let f : Fin 1 ⊕ Fin r → V := fun x ↦ match x with | Sum.inl _ => v | Sum.inr m => (e m).1
  have hf : Function.Injective f := by
    rintro (x₁ | m₁) (x₂ | m₂) heq
    · exact congrArg Sum.inl (Subsingleton.elim x₁ x₂)
    · exfalso; have hv : v = (e m₂).1 := heq
      exact G.loopless.irrefl v (hv ▸ (mem_neighborFinset G v _).mp (hNsub (e m₂).2))
    · exfalso; have hv : (e m₁).1 = v := heq
      exact G.loopless.irrefl v (hv ▸ (mem_neighborFinset G v _).mp (hNsub (e m₁).2))
    · exact congrArg Sum.inr (e.injective (Subtype.ext heq))
  refine IsMinor.of_injective_of_adj hf fun x y hxy ↦ ?_
  rcases x with _ | m <;> rcases y with _ | m'
  · simp at hxy
  · exact (mem_neighborFinset G v _).mp (hNsub (e m').2)
  · exact ((mem_neighborFinset G v _).mp (hNsub (e m).2)).symm
  · simp at hxy

/-- `starSatGraph r k` is $\mathcal{M}(K_{1,r})$-saturated when `r ≥ 3` and `k ≥ 1`. -/
theorem isMinorSaturated_starSatGraph {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    IsMinorSaturated (completeBipartiteGraph (Fin 1) (Fin r)) (starSatGraph r k) := by
  classical
  let G := starSatGraph r k
  refine isMinorSaturated_iff.mpr ⟨not_isMinor_starSatGraph hr hk, fun u v hne hnadj ↦ ?_⟩
  have hdeg_inc : ∀ (i : Fin r) (w : Fin r ⊕ Fin k), Sum.inl i ≠ w → ¬ G.Adj (Sum.inl i) w →
      IsMinor (completeBipartiteGraph (Fin 1) (Fin r)) (G ⊔ SimpleGraph.edge (Sum.inl i) w) := by
    intro i w hne' hnadj'
    refine isMinor_star_of_degree_ge (v := Sum.inl i) ?_
    have hsub : insert w (G.neighborFinset (Sum.inl i)) ⊆
        (G ⊔ SimpleGraph.edge (Sum.inl i) w).neighborFinset (Sum.inl i) := fun z hz ↦ by
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hzG
      · exact sup_edge_adj_self hne'
      · exact Or.inl ((mem_neighborFinset G _ _).mp hzG)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (fun h ↦ hnadj' ((mem_neighborFinset G _ _).mp h)),
      ← SimpleGraph.degree, ← SimpleGraph.degree, degree_starSatGraph_inl hr hk i] at hcard
    omega
  rcases u with i | a <;> rcases v with j | b
  · exact hdeg_inc i (Sum.inl j) hne hnadj
  · exact hdeg_inc i (Sum.inr b) hne hnadj
  · rw [edge_comm]; exact hdeg_inc j (Sum.inr a) hne.symm (fun h ↦ hnadj h.symm)
  · have hpath_case : ∀ (x y : Fin k), x.val + 1 < y.val →
        IsMinor (completeBipartiteGraph (Fin 1) (Fin r))
          (G ⊔ SimpleGraph.edge (Sum.inr x) (Sum.inr y)) := fun x y hxy ↦ by
      let G' := G ⊔ SimpleGraph.edge (Sum.inr x) (Sum.inr y)
      let u₀ : Fin r := ⟨0, by omega⟩
      let u₁ : Fin r := ⟨1, by omega⟩
      let S0 : Set (Fin r ⊕ Fin k) :=
        {Sum.inl u₀} ∪ {z | ∃ t : Fin k, z = Sum.inr t ∧ t.val ≤ x.val}
      let S1 : Set (Fin r ⊕ Fin k) :=
        {Sum.inl u₁} ∪ {z | ∃ t : Fin k, z = Sum.inr t ∧ y.val ≤ t.val}
      let B : Fin 1 ⊕ Fin r → Set (Fin r ⊕ Fin k) := fun w ↦ match w with
        | Sum.inl _ => S0
        | Sum.inr m =>
            if m.val = 0 then {Sum.inr ⟨x.val + 1, by omega⟩}
            else if m.val = 1 then S1 else {Sum.inl m}
      let owner : Fin r ⊕ Fin k → Option (Fin 1 ⊕ Fin r) := fun z ↦ match z with
        | Sum.inl i => some (if i.val = 0 then Sum.inl 0 else Sum.inr i)
        | Sum.inr t =>
            some (if t.val ≤ x.val then Sum.inl 0
              else if t.val = x.val + 1 then Sum.inr u₀ else Sum.inr u₁)
      have hxy_ne : (Sum.inr x : Fin r ⊕ Fin k) ≠ Sum.inr y := fun h ↦ by
        have := congrArg Fin.val (Sum.inr.inj h); omega
      refine (isMinor_iff _ G').mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · rintro (_ | m)
        · exact ⟨Sum.inl u₀, Or.inl rfl⟩
        · by_cases h0 : m.val = 0
          · exact ⟨Sum.inr ⟨x.val + 1, by omega⟩, by simp [B, h0]⟩
          · by_cases h1 : m.val = 1
            · exact ⟨Sum.inl u₁, by simp [B, h1, S1]⟩
            · exact ⟨Sum.inl m, by simp [B, h0, h1]⟩
      · rintro (_ | m)
        · have : Nonempty S0 := ⟨⟨Sum.inl u₀, Or.inl rfl⟩⟩
          have hreach : ∀ (n : ℕ) (hn : n < k) (hnx : n ≤ x.val),
              (G'.induce S0).Reachable ⟨Sum.inl u₀, Or.inl rfl⟩
                ⟨Sum.inr ⟨n, hn⟩, Or.inr ⟨⟨n, hn⟩, rfl, hnx⟩⟩ := by
            intro n; induction n with
            | zero =>
              intro _ _
              exact (show (G'.induce S0).Adj _ _ by simp [G', G, u₀]).reachable
            | succ n ih =>
              intro hn hnx
              have hstep : (G'.induce S0).Adj
                  ⟨Sum.inr ⟨n, by omega⟩, Or.inr ⟨⟨n, by omega⟩, rfl, show n ≤ x.val by omega⟩⟩
                  ⟨Sum.inr ⟨n + 1, hn⟩, Or.inr ⟨⟨n + 1, hn⟩, rfl, hnx⟩⟩ := Or.inl (Or.inl rfl)
              exact (ih (by omega) (by omega)).trans hstep.reachable
          have hto : ∀ z : S0, (G'.induce S0).Reachable ⟨Sum.inl u₀, Or.inl rfl⟩ z := by
            rintro ⟨z, rfl | ⟨t, rfl, ht⟩⟩; exacts [.refl _, hreach t.val t.isLt ht]
          exact ⟨fun p q ↦ (hto p).symm.trans (hto q)⟩
        · dsimp only [B]
          by_cases h0 : m.val = 0
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; exact connected_singleton _
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
            by_cases h1 : m.val = 1
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
              have : Nonempty S1 := ⟨⟨Sum.inl u₁, Or.inl rfl⟩⟩
              have hreach : ∀ (d : ℕ) (hd1 : d < k) (hdy : y.val ≤ k - 1 - d),
                  (G'.induce S1).Reachable ⟨Sum.inl u₁, Or.inl rfl⟩
                    ⟨Sum.inr ⟨k - 1 - d, by omega⟩, Or.inr ⟨⟨k - 1 - d, by omega⟩, rfl, hdy⟩⟩ := by
                intro d; induction d with
                | zero =>
                  intro _ _
                  exact (show (G'.induce S1).Adj _ _ by simp [G', G, u₁]; omega).reachable
                | succ d ih =>
                  intro hd1 hdy
                  have hstep : (G'.induce S1).Adj
                      ⟨Sum.inr ⟨k - 1 - d, by omega⟩,
                        Or.inr ⟨⟨k - 1 - d, by omega⟩, rfl, show y.val ≤ k - 1 - d by omega⟩⟩
                      ⟨Sum.inr ⟨k - 1 - (d + 1), by omega⟩,
                        Or.inr ⟨⟨k - 1 - (d + 1), by omega⟩, rfl, hdy⟩⟩ :=
                    Or.inl (Or.inr (show k - 1 - (d + 1) + 1 = k - 1 - d by omega))
                  exact (ih (by omega) (by omega)).trans hstep.reachable
              have hto : ∀ z : S1, (G'.induce S1).Reachable ⟨Sum.inl u₁, Or.inl rfl⟩ z := by
                rintro ⟨z, rfl | ⟨t, rfl, ht⟩⟩
                · exact .refl _
                · have h := hreach (k - 1 - t.val) (by omega) (by have := t.isLt; omega)
                  have ht_eq : (⟨k - 1 - (k - 1 - t.val), by omega⟩ : Fin k) = t :=
                    Fin.ext (show k - 1 - (k - 1 - t.val) = t.val by have := t.isLt; omega)
                  simpa [ht_eq] using h
              exact ⟨fun p q ↦ (hto p).symm.trans (hto q)⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; exact connected_singleton _
      · refine pairwise_disjoint_of_owner owner fun w z hz ↦ ?_
        rcases w with p | m
        · rw [Subsingleton.elim p 0]
          rcases hz with rfl | ⟨t, rfl, ht⟩
          · simp [owner, u₀]
          · simp [owner, show t ≤ x from ht]
        · dsimp only [B] at hz
          by_cases h0 : m.val = 0
          · simp only [h0, ↓reduceIte] at hz; rw [Set.mem_singleton_iff.mp hz]
            have hlt : x < ⟨x.val + 1, by omega⟩ := Nat.lt_succ_self x.val
            simp [owner, hlt, show u₀ = m from Fin.ext h0.symm]
          · simp only [h0, ↓reduceIte] at hz
            by_cases h1 : m.val = 1
            · simp only [h1, ↓reduceIte] at hz
              rcases hz with rfl | ⟨t, rfl, ht⟩
              · simp [owner, h0, show u₁ = m from Fin.ext h1.symm]
              · have hlt : x < t := show x.val < t.val by omega
                have h2' : ¬ (t.val = x.val + 1) := by omega
                simp [owner, hlt, h2', show u₁ = m from Fin.ext h1.symm]
            · simp only [h1, ↓reduceIte] at hz; rw [Set.mem_singleton_iff.mp hz]; simp [owner, h0]
      · have hadj_leaf : ∀ m : Fin r, ∃ u ∈ S0, ∃ v ∈ B (Sum.inr m), G'.Adj u v := fun m ↦ by
          by_cases h0 : m.val = 0
          · exact ⟨Sum.inr x, Or.inr ⟨x, rfl, le_rfl⟩, Sum.inr ⟨x.val + 1, by omega⟩,
              by simp [B, h0], Or.inl (Or.inl rfl)⟩
          · by_cases h1 : m.val = 1
            · exact ⟨Sum.inr x, Or.inr ⟨x, rfl, le_rfl⟩, Sum.inr y,
                by dsimp only [B]; simp only [h1, ↓reduceIte]; exact Or.inr ⟨y, rfl, le_rfl⟩,
                sup_edge_adj_self hxy_ne⟩
            · exact ⟨Sum.inl u₀, Or.inl rfl, Sum.inl m, by simp [B, h0, h1],
                Or.inl ⟨fun h ↦ h0 (congrArg Fin.val h).symm, fun h ↦ h1 h.2, fun h ↦ by omega⟩⟩
        rintro (_ | m₁) (_ | m₂) hadj
        · simp at hadj
        · exact hadj_leaf m₂
        · obtain ⟨u, hu, v, hv, huv⟩ := hadj_leaf m₁; exact ⟨v, hv, u, hu, huv.symm⟩
        · simp at hadj
    have hab_ne : a.val ≠ b.val := fun h ↦ hne (congrArg Sum.inr (Fin.ext h))
    have hab_nadj : ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := hnadj
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact hpath_case a b (by omega)
    · rw [edge_comm]; exact hpath_case b a (by omega)

/-- **Proposition 2.3** (`main.tex:75-83`): For every `r ≥ 1`, there exists `C : ℕ` (depending on
`r`) such that `sat(n, M(K_{1,r})) ≤ n + C` for all `n : ℕ`. -/
theorem proposition_2_3 {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℕ, ∀ n : ℕ, minorSat n (completeBipartiteGraph (Fin 1) (Fin r)) ≤ n + C := by
  classical
  by_cases hr1 : r = 1
  · subst hr1; refine ⟨0, fun n ↦ ?_⟩
    have hsat : IsMinorSaturated (completeBipartiteGraph (Fin 1) (Fin 1))
        (⊥ : SimpleGraph (Fin n)) := by
      refine isMinorSaturated_iff.mpr ⟨fun hmin ↦ ?_, fun u v hne _ ↦ ?_⟩
      · obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
        obtain ⟨_, _, _, _, hadj⟩ := hB.exists_adj
          (show (completeBipartiteGraph (Fin 1) (Fin 1)).Adj (Sum.inl 0) (Sum.inr 0)
            from Or.inl ⟨rfl, rfl⟩)
        exact hadj
      · refine IsMinor.of_injective_of_adj
          (f := fun x : Fin 1 ⊕ Fin 1 ↦ match x with | Sum.inl _ => u | Sum.inr _ => v) ?_ ?_
        · rintro (a | a) (b | b) h
          · exact congrArg Sum.inl (Subsingleton.elim a b)
          · exact (hne h).elim
          · exact (hne h.symm).elim
          · exact congrArg Sum.inr (Subsingleton.elim a b)
        · rintro (_ | _) (_ | _) h <;> simp at h ⊢
          · simp [SimpleGraph.edge_adj, hne]
          · simp [SimpleGraph.edge_adj, hne.symm]
    have hle := minorSat_le_of_isMinorSaturated (Fintype.card_fin n) hsat
    have h0 : (⊥ : SimpleGraph (Fin n)).edgeSet.ncard = 0 := by simp
    omega
  · by_cases hr2 : r = 2
    · subst hr2; refine ⟨0, fun n ↦ ?_⟩
      have hfree : ¬ IsMinor (completeBipartiteGraph (Fin 1) (Fin 2))
          (⊥ : SimpleGraph (Fin n)) := fun hmin ↦ by
        obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
        obtain ⟨_, _, _, _, hadj⟩ := hB.exists_adj
          (show (completeBipartiteGraph (Fin 1) (Fin 2)).Adj (Sum.inl 0) (Sum.inr 0)
            from Or.inl ⟨rfl, rfl⟩)
        exact hadj
      obtain ⟨G, _, hsat⟩ := exists_isMinorSaturated_ge hfree
      have hdeg : ∀ v : Fin n, G.degree v ≤ 1 := fun v ↦ by
        by_contra h2; push Not at h2
        exact (isMinorSaturated_iff.mp hsat).1 (isMinor_star_of_degree_ge h2)
      have hle := minorSat_le_of_isMinorSaturated (Fintype.card_fin n) hsat
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
      have hbound : ∑ v : Fin n, G.degree v ≤ n :=
        le_trans (Finset.sum_le_sum fun v _ ↦ hdeg v) (by simp)
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hle; omega
    · have hr3 : 3 ≤ r := by omega
      refine ⟨r.choose 2, fun n ↦ ?_⟩
      by_cases hnr : n ≤ r
      · have hlt : Fintype.card (Fin n) < Fintype.card (Fin 1 ⊕ Fin r) := by
          rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
        have hle := minorSat_le_of_isMinorSaturated (Fintype.card_fin n)
          (isMinorSaturated_top_of_card_lt (H := completeBipartiteGraph (Fin 1) (Fin r)) hlt)
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hle
        have := Nat.choose_le_choose 2 hnr; omega
      · set k := n - r
        have hk : 1 ≤ k := by omega
        have hcard : Fintype.card (Fin r ⊕ Fin k) = n := by
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
        have hle := minorSat_le_of_isMinorSaturated hcard (isMinorSaturated_starSatGraph hr3 hk)
        rw [ncard_edgeSet_starSatGraph hr3 hk] at hle; omega

/-- Real-valued version of **Proposition 2.3** (`main.tex:75-83`):
`sat(n, M(K_{1,r})) ≤ n + C` for all `n : ℕ`. -/
theorem proposition_2_3_real {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℝ, ∀ n : ℕ, (minorSat n (completeBipartiteGraph (Fin 1) (Fin r)) : ℝ) ≤ (n : ℝ) + C := by
  obtain ⟨C, hC⟩ := proposition_2_3 hr
  exact ⟨(C : ℝ), fun n ↦ by exact_mod_cast hC n⟩

end

end Papers.arxiv_2012_03155
