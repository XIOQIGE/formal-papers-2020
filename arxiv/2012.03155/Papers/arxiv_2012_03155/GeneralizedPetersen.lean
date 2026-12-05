module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aires, "Saturation Numbers for Minors",
   arXiv:2012.03155v1, https://arxiv.org/abs/2012.03155v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2012_03155.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Petersen Minor-Saturated Graphs and Complete-Minor Upper Bounds

This module formalizes Theorem 2.4 and the exact small-`n` upper bounds of Max Aires's
*Saturation Numbers for Minors* (`arXiv:2012.03155`) under standard Lean axioms, using the
canonical `SimpleGraph.generalizedPetersenGraph` carrier: cubic non-minor bounds, triangle-free
edge-gluing of `2`-vertex-connected saturated graphs, structural properties of `GP(n, k)`,
dihedral-orbit partition verification for `GP(8, 3)`, `GP(13, 5)`, and `GP(19, 7)`, and the
resulting asymptotic and small-`n` bounds for `K^6`, `K^7`, and `K^8`.
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

variable {W V : Type*}

/-! ### 1. Cubic Non-Minor Bound -/

private lemma isMinorModel_induce_supp {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) :
    IsMinorModel H (G.induce (minorModelSupp B))
      (fun w ↦ {x : minorModelSupp B | x.1 ∈ B w}) := by
  refine (isMinorModel_iff _ _ _).mpr ⟨fun w ↦ ?_, fun w ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hB.nonempty w; exact ⟨⟨v, mem_minorModelSupp_iff.mpr ⟨w, hv⟩⟩, hv⟩
  · obtain ⟨v, hv⟩ := hB.nonempty w
    have : Nonempty {x : minorModelSupp B | x.1 ∈ B w} :=
      ⟨⟨⟨v, mem_minorModelSupp_iff.mpr ⟨w, hv⟩⟩, hv⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := hB.connected w ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
    have hlift : ∀ {x y : B w}, (G.induce (B w)).Walk x y →
        ((G.induce (minorModelSupp B)).induce {z : minorModelSupp B | z.1 ∈ B w}).Reachable
          ⟨⟨x.1, mem_minorModelSupp_iff.mpr ⟨w, x.2⟩⟩, x.2⟩
          ⟨⟨y.1, mem_minorModelSupp_iff.mpr ⟨w, y.2⟩⟩, y.2⟩ := by
      intro x y q; induction q with
      | nil => exact .refl _
      | @cons p₁ p₂ _ h12 _ ih =>
        have hadj : ((G.induce (minorModelSupp B)).induce
            {z : minorModelSupp B | z.1 ∈ B w}).Adj
            ⟨⟨p₁.1, mem_minorModelSupp_iff.mpr ⟨w, p₁.2⟩⟩, p₁.2⟩
            ⟨⟨p₂.1, mem_minorModelSupp_iff.mpr ⟨w, p₂.2⟩⟩, p₂.2⟩ := h12
        exact hadj.reachable.trans ih
    exact hlift p
  · dsimp only; rw [Set.disjoint_left]
    exact fun x hxu hxv ↦ Set.disjoint_left.mp (hB.disjoint huv) hxu hxv
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
    exact ⟨⟨x, mem_minorModelSupp_iff.mpr ⟨u, hx⟩⟩, hx,
      ⟨y, mem_minorModelSupp_iff.mpr ⟨v, hy⟩⟩, hy, hxy⟩

/-- Any `3`-regular finite graph on fewer than `r * (r - 3)` vertices (`3 ≤ r`) contains no
`K^r`-minor. -/
theorem not_isMinor_completeGraph_of_isRegularOfDegree_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {r : ℕ} (hr : 3 ≤ r)
    (hcard : Fintype.card V < r * (r - 3)) :
    ¬ IsMinor (completeGraph (Fin r)) G := by
  classical
  intro hmin
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  set S : Set V := minorModelSupp B
  let _ : Fintype S := Fintype.ofFinite S
  let B' : Fin r → Set S := fun w ↦ {x : S | x.1 ∈ B w}
  have hB' : IsMinorModel (completeGraph (Fin r)) (G.induce S) B' := isMinorModel_induce_supp hB
  have hedge_le := hB'.ncard_edgeSet_add_sum_branch_excess_le
  have hK_edges : (completeGraph (Fin r)).edgeSet.ncard = r.choose 2 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hdeg_le : ∀ x : S, (G.induce S).degree x ≤ 3 := fun x ↦ by
    have hmap : ((G.induce S).neighborFinset x).card ≤ (G.neighborFinset x.1).card := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      refine Finset.card_le_card fun v hv ↦ ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact (mem_neighborFinset G x.1 y.1).mpr ((mem_neighborFinset _ x y).mp hy)
    exact hmap.trans_eq (hreg x.1)
  have htwice_edges : 2 * (G.induce S).edgeSet.ncard ≤ 3 * Fintype.card S := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc ∑ x : S, (G.induce S).degree x ≤ ∑ _ : S, 3 := Finset.sum_le_sum fun x _ ↦ hdeg_le x
      _ = 3 * Fintype.card S := by simp [mul_comm]
  have hsum_card : ∑ w : Fin r, (B' w).ncard = Fintype.card S := by
    have hpart : (Finset.univ : Finset S) =
        Finset.univ.biUnion fun w : Fin r ↦ (B' w).toFinset := by
      ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_and, true_iff,
        B']; exact (mem_minorModelSupp_iff (B := B)).mp x.2
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r))
        (fun w : Fin r ↦ (B' w).toFinset) := fun u _ v _ huv ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      exact fun x hxu hxv ↦ Set.disjoint_left.mp (hB'.disjoint huv)
        (Set.mem_toFinset.mp hxu) (Set.mem_toFinset.mp hxv)
    rw [show Fintype.card S = ∑ w : Fin r, ((B' w).toFinset).card by
      rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]]
    exact Finset.sum_congr rfl fun w _ ↦ Set.ncard_eq_toFinset_card' _
  have hsum_excess : ∑ w : Fin r, ((B' w).ncard - 1) + r = Fintype.card S := by
    have h1 : ∑ w : Fin r, ((B' w).ncard - 1) + ∑ _ : Fin r, 1 = ∑ w : Fin r, (B' w).ncard := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel
        (Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite (B' w))).mpr (hB'.nonempty w)))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hS_le : Fintype.card S ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hchoose : 2 * r.choose 2 = r * (r - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]
  have hmul : r * (r - 1) = r * (r - 3) + 2 * r := by
    rw [show r - 1 = (r - 3) + 2 by omega, mul_add]; ring
  rw [hK_edges] at hedge_le; omega

/-- `GP(8, 3)` has no `K^6`-minor. -/
theorem not_isMinor_k6_gp_8_3 :
    ¬ IsMinor (completeGraph (Fin 6)) (generalizedPetersenGraph 8 3) :=
  not_isMinor_completeGraph_of_isRegularOfDegree_three
    (isRegularOfDegree_generalizedPetersenGraph (by omega) (by omega) (by omega)) (by omega)
    (by simp [Fintype.card_sum, ZMod.card])

/-- `GP(13, 5)` has no `K^7`-minor. -/
theorem not_isMinor_k7_gp_13_5 :
    ¬ IsMinor (completeGraph (Fin 7)) (generalizedPetersenGraph 13 5) :=
  not_isMinor_completeGraph_of_isRegularOfDegree_three
    (isRegularOfDegree_generalizedPetersenGraph (by omega) (by omega) (by omega)) (by omega)
    (by simp [Fintype.card_sum, ZMod.card])

/-- `GP(19, 7)` has no `K^8`-minor. -/
theorem not_isMinor_k8_gp_19_7 :
    ¬ IsMinor (completeGraph (Fin 8)) (generalizedPetersenGraph 19 7) :=
  not_isMinor_completeGraph_of_isRegularOfDegree_three
    (isRegularOfDegree_generalizedPetersenGraph (by omega) (by omega) (by omega)) (by omega)
    (by simp [Fintype.card_sum, ZMod.card])

/-! ### 2. General Edge-Gluing Lemma for Triangle-Free `2`-Connected Saturated Graphs -/

private def copyEmb [DecidableEq V] (G : SimpleGraph V) (K : Finset V) {t : ℕ} (i : Fin t) :
    G ↪g gluedCopies G K t where
  toFun v := if h : v ∈ K then Sum.inl ⟨v, h⟩ else Sum.inr (i, ⟨v, h⟩)
  inj' u v h := by
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> simp only [hu, hv, ↓reduceDIte] at h
    · exact congrArg Subtype.val (Sum.inl.inj h)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg (fun p : Fin t × {w : V // w ∉ K} ↦ p.2.1) (Sum.inr.inj h)
  map_rel_iff' {u v} := by
    change (gluedCopies G K t).Adj
      (if h : u ∈ K then Sum.inl ⟨u, h⟩ else Sum.inr (i, ⟨u, h⟩))
      (if h : v ∈ K then Sum.inl ⟨v, h⟩ else Sum.inr (i, ⟨v, h⟩)) ↔ G.Adj u v
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> simp [hu, hv]

private lemma copyEmb_mem [DecidableEq V] {G : SimpleGraph V} {K : Finset V}
    {t : ℕ} (i : Fin t) {v : V} (hv : v ∈ K) :
    copyEmb G K i v = Sum.inl ⟨v, hv⟩ := by
  change (if h : v ∈ K then (Sum.inl ⟨v, h⟩ : GluedVertex V K t) else Sum.inr (i, ⟨v, h⟩)) = _
  simp [hv]

private lemma copyEmb_not_mem [DecidableEq V] {G : SimpleGraph V} {K : Finset V}
    {t : ℕ} (i : Fin t) {v : V} (hv : v ∉ K) :
    copyEmb G K i v = Sum.inr (i, ⟨v, hv⟩) := by
  change (if h : v ∈ K then (Sum.inl ⟨v, h⟩ : GluedVertex V K t) else Sum.inr (i, ⟨v, h⟩)) = _
  simp [hv]

private lemma isMinor_glued_cross_edge_aux [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hsat : IsMinorSaturated (completeGraph (Fin r)) G)
    (hconn2 : G.IsVertexConnected 2) {c d : V} (hcd : c ≠ d)
    {K : Finset V} (hKeq : K = {c, d}) {t : ℕ} {i j : Fin t} (hij : i ≠ j)
    {u v : {w : V // w ∉ K}} (hnadj : ¬ G.Adj u.1 d) :
    IsMinor (completeGraph (Fin r))
      (gluedCopies G K t ⊔ SimpleGraph.edge (Sum.inr (i, u)) (Sum.inr (j, v))) := by
  have hdK : d ∈ K := by simp [hKeq]
  have hmin_G := (isMinorSaturated_iff.mp hsat).2 (show u.1 ≠ d from fun h ↦ u.2 (h ▸ hdK)) hnadj
  let G' := gluedCopies G K t ⊔ SimpleGraph.edge (Sum.inr (i, u)) (Sum.inr (j, v))
  let D : Set (GluedVertex V K t) := copyEmb G K j '' ({c}ᶜ : Set V)
  have hD_mem_d : Sum.inl ⟨d, hdK⟩ ∈ D := ⟨d, hcd.symm, copyEmb_mem j hdK⟩
  have hD_mem_v : Sum.inr (j, v) ∈ D :=
    ⟨v.1, fun h ↦ v.2 (h ▸ hKeq ▸ Finset.mem_insert_self c {d}), copyEmb_not_mem j v.2⟩
  have hD_conn : (G'.induce D).Connected := by
    have hpre := (SimpleGraph.isVertexConnected_iff.mp hconn2).2 (s := {c}) (by simp)
    have : Nonempty D := ⟨⟨Sum.inl ⟨d, hdK⟩, hD_mem_d⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, ha, hax⟩ := x.2; obtain ⟨b, hb, hby⟩ := y.2; obtain ⟨p⟩ := hpre ⟨a, ha⟩ ⟨b, hb⟩
    have hmap : ∀ {p₁ p₂ : ({c}ᶜ : Set V)}, (G.induce ({c}ᶜ : Set V)).Walk p₁ p₂ →
        (G'.induce D).Reachable ⟨copyEmb G K j p₁.1, ⟨p₁.1, p₁.2, rfl⟩⟩
          ⟨copyEmb G K j p₂.1, ⟨p₂.1, p₂.2, rfl⟩⟩ := fun q ↦ by
      induction q with
      | nil => exact .refl _
      | @cons _ _ _ h12 _ ih =>
        exact (show (G'.induce D).Adj _ _ from
          Or.inl ((copyEmb G K j).map_rel_iff.mpr h12)).reachable.trans ih
    rw [show x = ⟨copyEmb G K j a, ⟨a, ha, rfl⟩⟩ from Subtype.ext hax.symm,
      show y = ⟨copyEmb G K j b, ⟨b, hb, rfl⟩⟩ from Subtype.ext hby.symm]
    exact hmap p
  let B : V → Set (GluedVertex V K t) := fun w ↦ if w = d then D else {copyEmb G K i w}
  have hmem_emb : ∀ w : V, copyEmb G K i w ∈ B w := fun w ↦ by
    dsimp only [B]; split_ifs with hw
    · subst hw; rw [copyEmb_mem i hdK]; exact hD_mem_d
    · rfl
  have hnot_mem_D : ∀ w : V, w ≠ d → copyEmb G K i w ∉ D := fun w hwd ⟨a, hac, haeq⟩ ↦ by
    by_cases haK : a ∈ K <;> by_cases hwK : w ∈ K
    · rw [copyEmb_mem j haK, copyEmb_mem i hwK] at haeq
      have haw : a = w := congrArg Subtype.val (Sum.inl.inj haeq)
      rcases (by simpa [hKeq] using haK : a = c ∨ a = d) with rfl | rfl
      · exact hac rfl
      · exact hwd haw.symm
    · rw [copyEmb_mem j haK, copyEmb_not_mem i hwK] at haeq; exact Sum.inl_ne_inr haeq
    · rw [copyEmb_not_mem j haK, copyEmb_mem i hwK] at haeq; exact Sum.inr_ne_inl haeq
    · rw [copyEmb_not_mem j haK, copyEmb_not_mem i hwK] at haeq
      exact hij (congrArg Prod.fst (Sum.inr.inj haeq)).symm
  refine hmin_G.trans ((isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩)
  · exact fun w ↦ ⟨copyEmb G K i w, hmem_emb w⟩
  · intro w; by_cases hw : w = d
    · rw [show B w = D by simp [B, hw]]; exact hD_conn
    · rw [show B w = {copyEmb G K i w} by simp [B, hw]]
      have : Nonempty ({copyEmb G K i w} : Set (GluedVertex V K t)) := ⟨⟨copyEmb G K i w, rfl⟩⟩
      exact ⟨fun a b ↦ by rw [Subtype.ext (a.2.trans b.2.symm)]⟩
  · intro w₁ w₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    dsimp only [B] at hz₁ hz₂; split_ifs at hz₁ hz₂ with h1 h2
    · exact hne (h1.trans h2.symm)
    · exact hnot_mem_D w₂ h2 (Set.mem_singleton_iff.mp hz₂ ▸ hz₁)
    · exact hnot_mem_D w₁ h1 (Set.mem_singleton_iff.mp hz₁ ▸ hz₂)
    · exact hne ((copyEmb G K i).injective
        ((Set.mem_singleton_iff.mp hz₁).symm.trans (Set.mem_singleton_iff.mp hz₂)))
  · intro w₁ w₂ hadj
    have hadj' : G.Adj w₁ w₂ ∨ ((w₁ = u.1 ∧ w₂ = d ∨ w₁ = d ∧ w₂ = u.1) ∧ w₁ ≠ w₂) := by
      simpa [sup_adj, SimpleGraph.edge_adj] using hadj
    have hne_xy : (Sum.inr (i, u) : GluedVertex V K t) ≠ Sum.inr (j, v) := fun h ↦
      hij (congrArg Prod.fst (Sum.inr.inj h))
    rcases hadj' with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact ⟨copyEmb G K i w₁, hmem_emb w₁, copyEmb G K i w₂, hmem_emb w₂,
        Or.inl ((copyEmb G K i).map_rel_iff.mpr hG)⟩
    · exact ⟨Sum.inr (i, u), copyEmb_not_mem i u.2 ▸ hmem_emb u.1,
        Sum.inr (j, v), by simp [B, hD_mem_v],
        Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne_xy⟩)⟩
    · exact ⟨Sum.inr (j, v), by simp [B, hD_mem_v],
        Sum.inr (i, u), copyEmb_not_mem i u.2 ▸ hmem_emb u.1,
        Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inr ⟨rfl, rfl⟩, hne_xy.symm⟩)⟩

/-- Gluing `t ≥ 1` copies of a triangle-free, `2`-vertex-connected, $\mathcal{M}(K^r)$-saturated
graph (`4 ≤ r`) along a common edge `{a, b}` yields an $\mathcal{M}(K^r)$-saturated graph. -/
theorem isMinorSaturated_gluedCopies_edge [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hr : 4 ≤ r)
    (hsat : IsMinorSaturated (completeGraph (Fin r)) G)
    (htri : G.CliqueFree 3) (hconn2 : G.IsVertexConnected 2)
    {a b : V} (hab : G.Adj a b) :
    ∀ t : ℕ, 1 ≤ t → IsMinorSaturated (completeGraph (Fin r)) (gluedCopies G {a, b} t) := by
  intro t _
  set K : Finset V := {a, b}
  have hKclique : ∀ ⦃x y : V⦄, x ∈ K → y ∈ K → x ≠ y → G.Adj x y := fun x y hx hy hne ↦ by
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (hne rfl).elim | exact hab | exact hab.symm
  have hfree : ¬ IsMinor (completeGraph (Fin r)) (gluedCopies G K t) := by
    refine not_isMinor_gluedCopies (k := 3) ?_ (by rw [Finset.card_pair hab.ne]; omega)
      hKclique (isMinorSaturated_iff.mp hsat).1 t
    rw [SimpleGraph.isVertexConnected_top_iff]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact_mod_cast hr
  refine isMinorSaturated_iff.mpr ⟨hfree, fun x y hne hnadj ↦ ?_⟩
  have hsame : ∀ (i : Fin t) (u₀ v₀ : V), copyEmb G K i u₀ = x → copyEmb G K i v₀ = y →
      IsMinor (completeGraph (Fin r)) (gluedCopies G K t ⊔ SimpleGraph.edge x y) := by
    intro i u₀ v₀ hx hy
    refine ((isMinorSaturated_iff.mp hsat).2 (fun h ↦ hne (hx ▸ hy ▸ congrArg _ h))
      (fun h ↦ hnadj (hx ▸ hy ▸ (copyEmb G K i).map_rel_iff.mpr h))).trans
      (IsMinor.of_injective_of_adj (copyEmb G K i).injective fun p q hpq ↦ ?_)
    have hpq' : G.Adj p q ∨ ((p = u₀ ∧ q = v₀ ∨ p = v₀ ∧ q = u₀) ∧ p ≠ q) := by
      simpa [sup_adj, SimpleGraph.edge_adj] using hpq
    rcases hpq' with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact Or.inl ((copyEmb G K i).map_rel_iff.mpr hG)
    · rw [hx, hy]; exact Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    · rw [hx, hy]; exact Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩)
  rcases x with u | ⟨i, u⟩ <;> rcases y with v | ⟨j, v⟩
  · exact (hnadj ((gluedCopies_adj_inl_inl u v).mpr
      (hKclique u.2 v.2 fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))))).elim
  · exact hsame j u.1 v.1 (copyEmb_mem j u.2) (copyEmb_not_mem j v.2)
  · exact hsame i u.1 v.1 (copyEmb_not_mem i u.2) (copyEmb_mem i v.2)
  · by_cases hij : i = j
    · subst hij; exact hsame i u.1 v.1 (copyEmb_not_mem i u.2) (copyEmb_not_mem i v.2)
    · by_cases hub : G.Adj u.1 b
      · have hua : ¬ G.Adj u.1 a := fun hua ↦ htri {u.1, a, b} ⟨by
            intro p hp q hq hpq
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hp hq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
              first | exact (hpq rfl).elim | exact hua | exact hub | exact hab |
                exact hua.symm | exact hub.symm | exact hab.symm, by
          rw [Finset.card_insert_of_notMem (by simp [hua.ne, hub.ne]), Finset.card_pair hab.ne]⟩
        exact isMinor_glued_cross_edge_aux hsat hconn2 hab.ne.symm (Finset.pair_comm a b) hij hua
      · exact isMinor_glued_cross_edge_aux hsat hconn2 hab.ne rfl hij hub

/-! ### 3. Structural Properties of Generalized Petersen Graphs -/

/-- Exact edge count of `GP(n, k)` for `3 ≤ n`, `1 ≤ k`, `2 * k < n`. -/
theorem ncard_edgeSet_generalizedPetersenGraph {n k : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (generalizedPetersenGraph n k).edgeSet.ncard = 3 * n := by
  have hreg := isRegularOfDegree_generalizedPetersenGraph hn hk hnk
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (generalizedPetersenGraph n k)
  have hdeg_sum : ∑ v : ZMod n ⊕ ZMod n, (generalizedPetersenGraph n k).degree v = 6 * n := by
    calc ∑ v : ZMod n ⊕ ZMod n, (generalizedPetersenGraph n k).degree v
        = ∑ _ : ZMod n ⊕ ZMod n, 3 := Finset.sum_congr rfl fun v _ ↦ hreg v
      _ = 3 * (n + n) := by simp [Fintype.card_sum, ZMod.card, mul_comm]
      _ = 6 * n := by ring
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; omega

private lemma no_step_triangle {n : ℕ} {a b c s : ZMod n}
    (hbc : b ≠ c) (hs : s ≠ 0) (h3s : (3 : ZMod n) * s ≠ 0)
    (h1 : b = a + s ∨ a = b + s) (h2 : c = a + s ∨ a = c + s)
    (h3 : c = b + s ∨ b = c + s) : False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hbc (h1.trans h2.symm)
  · rcases h3 with h3 | h3
    · exact h3s (by linear_combination -(h1 + h2 + h3))
    · exact hs (by linear_combination -(h1 + h2 - h3))
  · rcases h3 with h3 | h3
    · exact hs (by linear_combination -(h1 + h2 - h3))
    · exact h3s (by linear_combination -(h1 + h2 + h3))
  · exact hbc (add_right_cancel (h1.symm.trans h2))

/-- Triangle-freeness of `GP(n, k)` when `4 ≤ n`, `1 ≤ k`, `2 * k < n`, and `3 * k ≠ 0` in
`ZMod n`. -/
theorem cliqueFree_three_generalizedPetersenGraph {n k : ℕ}
    (hn : 4 ≤ n) (hk : 1 ≤ k) (hnk : 2 * k < n) (h3k : (3 : ZMod n) * (k : ZMod n) ≠ 0) :
    (generalizedPetersenGraph n k).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hadj_uv := hs.1 (by simp) (by simp) huv
  have hadj_uw := hs.1 (by simp) (by simp) huw
  have hadj_vw := hs.1 (by simp) (by simp) hvw
  have h3ne0 : (3 : ZMod n) * 1 ≠ 0 := fun h0 ↦ by
    rw [mul_one] at h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_zero, ← Nat.cast_ofNat, ZMod.val_natCast_of_lt (by omega)] at hval; omega
  rcases u with a | a <;> rcases v with b | b <;> rcases w with c | c
  · exact no_step_triangle hadj_vw.1 (zmod_one_ne_zero (by omega)) h3ne0
      hadj_uv.2 hadj_uw.2 hadj_vw.2
  · exact hadj_uv.1 (hadj_uw.trans hadj_vw.symm)
  · exact hadj_uw.1 (hadj_uv.trans hadj_vw)
  · exact hadj_vw.1 (hadj_uv.symm.trans hadj_uw)
  · exact hadj_vw.1 (hadj_uv.symm.trans hadj_uw)
  · exact hadj_uw.1 (hadj_uv.trans hadj_vw)
  · exact hadj_uv.1 (hadj_uw.trans hadj_vw.symm)
  · exact no_step_triangle hadj_vw.1 (zmod_natCast_ne_zero hk hnk) h3k
      hadj_uv.2 hadj_uw.2 hadj_vw.2

/-- `GP(n, k)` is `2`-vertex-connected whenever `3 ≤ n`, `1 ≤ k`, and `2 * k < n`. -/
theorem isVertexConnected_two_generalizedPetersenGraph {n k : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (generalizedPetersenGraph n k).IsVertexConnected 2 := by
  let G := generalizedPetersenGraph n k
  have hwalk_ind : ∀ {T : Set (ZMod n ⊕ ZMod n)} {u v : ZMod n ⊕ ZMod n}
      (hu : u ∈ T) (hv : v ∈ T) (p : G.Walk u v),
      (∀ z ∈ p.support, z ∈ T) → (G.induce T).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro T u v hu hv p hp
    induction p with
    | nil => exact .refl _
    | @cons x y _ hxy q ih =>
      have hy : y ∈ T := hp y (List.mem_cons_of_mem x q.start_mem_support)
      have hstep : (G.induce T).Adj ⟨x, hu⟩ ⟨y, hy⟩ := hxy
      exact hstep.reachable.trans (ih hy hv fun z hz ↦ hp z (List.mem_cons_of_mem x hz))
  have hstep : ∀ (a : ZMod n) (m : ℕ),
      ∃ p : G.Walk (.inl (a + 1)) (.inl (a + ((m + 1 : ℕ) : ZMod n))),
        ∀ z ∈ p.support, ∃ j ≤ m, z = .inl (a + ((j + 1 : ℕ) : ZMod n)) := by
    intro a m; induction m with
    | zero =>
      rw [show a + ((0 + 1 : ℕ) : ZMod n) = a + 1 by simp]
      exact ⟨Walk.nil, fun z hz ↦ ⟨0, le_rfl, by simpa using hz⟩⟩
    | succ m ih =>
      obtain ⟨p, hp⟩ := ih
      have hadj : G.Adj (.inl (a + ((m + 1 : ℕ) : ZMod n)))
          (.inl (a + ((m + 2 : ℕ) : ZMod n))) := by
        rw [show a + ((m + 2 : ℕ) : ZMod n) = a + ((m + 1 : ℕ) : ZMod n) + 1 by push_cast; ring]
        exact generalizedPetersenGraph_adj_outer_add hn _
      refine ⟨p.concat hadj, fun z hz ↦ ?_⟩
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz' | rfl
      · obtain ⟨j, hj, rfl⟩ := hp z hz'; exact ⟨j, by omega, rfl⟩
      · exact ⟨m + 1, le_rfl, rfl⟩
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; simp only [Fintype.card_sum, ZMod.card]
             exact_mod_cast (by omega : 3 ≤ n + n), fun s hs ↦ ?_⟩
  rcases Set.encard_le_one_iff_eq.mp (Order.le_of_lt_add_one hs) with rfl | ⟨x, rfl⟩
  · intro u v; obtain ⟨p⟩ := connected_generalizedPetersenGraph (n := n) (k := k) (by omega) u.1 v.1
    exact hwalk_ind u.2 v.2 p (fun _ _ ↦ by simp)
  · rcases x with a | a
    · set T : Set (ZMod n ⊕ ZMod n) := ({Sum.inl a} : Set (ZMod n ⊕ ZMod n))ᶜ
      have hbase : (Sum.inl (a + 1) : ZMod n ⊕ ZMod n) ∈ T := by simp [T, zmod_add_one_ne_self hn a]
      have hreach_inl : ∀ (i : ZMod n) (hi : (Sum.inl i : ZMod n ⊕ ZMod n) ∈ T),
          (G.induce T).Reachable ⟨.inl (a + 1), hbase⟩ ⟨.inl i, hi⟩ := by
        intro i hi
        have hia : i - a ≠ 0 := fun h ↦ hi (by simp [sub_eq_zero.mp h])
        have hpos : 0 < (i - a).val :=
          Nat.pos_of_ne_zero fun h0 ↦ hia ((ZMod.val_eq_zero (i - a)).mp h0)
        have hlt := ZMod.val_lt (i - a)
        obtain ⟨p, hp⟩ := hstep a ((i - a).val - 1)
        have heq : (Sum.inl (a + ((((i - a).val - 1) + 1 : ℕ) : ZMod n)) : ZMod n ⊕ ZMod n) =
            .inl i := congrArg Sum.inl (by rw [Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val,
              add_sub_cancel])
        refine hwalk_ind hbase hi (p.copy rfl heq) fun z hz ↦ ?_
        rw [Walk.support_copy] at hz
        obtain ⟨j, hj, rfl⟩ := hp z hz
        intro h; simp only [Set.mem_singleton_iff, Sum.inl.injEq] at h
        have hv := congrArg ZMod.val (add_left_cancel (h.trans (add_zero a).symm))
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hall : ∀ v : T, (G.induce T).Reachable ⟨.inl (a + 1), hbase⟩ v := by
        rintro ⟨i | i, hv⟩
        · exact hreach_inl i hv
        · by_cases hia : i = a
          · subst hia
            have hak : (Sum.inl (i + (k : ZMod n)) : ZMod n ⊕ ZMod n) ∈ T := by
              simp [T, zmod_add_natCast_ne_self hk hnk i]
            exact (hreach_inl _ hak).trans
              ((show (G.induce T).Adj ⟨.inl _, hak⟩ ⟨.inr _, by simp [T]⟩ from rfl).reachable.trans
                (show (G.induce T).Adj ⟨.inr _, by simp [T]⟩ ⟨.inr i, hv⟩ from
                  (generalizedPetersenGraph_adj_inner_add hk hnk i).symm).reachable)
          · have hi : (Sum.inl i : ZMod n ⊕ ZMod n) ∈ T := by simp [T, hia]
            exact (hreach_inl i hi).trans
              (show (G.induce T).Adj ⟨.inl i, hi⟩ ⟨.inr i, hv⟩ from rfl).reachable
      exact fun u v ↦ (hall u).symm.trans (hall v)
    · set T : Set (ZMod n ⊕ ZMod n) := ({Sum.inr a} : Set (ZMod n ⊕ ZMod n))ᶜ
      have hreach_inl : ∀ i : ZMod n,
          (G.induce T).Reachable ⟨.inl 1, by simp [T]⟩ ⟨.inl i, by simp [T]⟩ := fun i ↦ by
        obtain ⟨p, hp⟩ := hstep 0 (i - 1).val
        have h0 : (Sum.inl ((0 : ZMod n) + 1) : ZMod n ⊕ ZMod n) = .inl 1 := by simp
        have heq : (Sum.inl ((0 : ZMod n) + (((i - 1).val + 1 : ℕ) : ZMod n)) : ZMod n ⊕ ZMod n) =
            .inl i := congrArg Sum.inl (by push_cast; rw [ZMod.natCast_zmod_val]; ring)
        refine hwalk_ind (by simp [T]) (by simp [T]) (p.copy h0 heq) fun z hz ↦ ?_
        rw [Walk.support_copy] at hz
        obtain ⟨j, _, rfl⟩ := hp z hz; simp [T]
      have hall : ∀ v : T, (G.induce T).Reachable ⟨.inl 1, by simp [T]⟩ v := by
        rintro ⟨i | i, hv⟩
        · exact hreach_inl i
        · exact (hreach_inl i).trans
            (show (G.induce T).Adj ⟨.inl i, by simp [T]⟩ ⟨.inr i, hv⟩ from rfl).reachable
      exact fun u v ↦ (hall u).symm.trans (hall v)

/-! ### 4. Almost-`K^r`-Minor Partition Checker and Dihedral Symmetry -/

private def isConnectedListGo (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → List V → Bool
  | _, [] => true
  | seen, y :: ys => seen.any (fun z ↦ decide (G.Adj z y)) && isConnectedListGo G (y :: seen) ys

private def isConnectedList (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Bool
  | [] => false
  | x :: xs => isConnectedListGo G [x] xs

private lemma reachable_of_isConnectedListGo {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} {r : V} (hr : r ∈ S) :
    ∀ (seen ys : List V) (hseenS : ∀ z ∈ seen, z ∈ S) (hysS : ∀ y ∈ ys, y ∈ S),
      (∀ (z : V) (hz : z ∈ seen), (G.induce S).Reachable ⟨r, hr⟩ ⟨z, hseenS z hz⟩) →
      isConnectedListGo G seen ys = true →
      ∀ (y : V) (hy : y ∈ ys), (G.induce S).Reachable ⟨r, hr⟩ ⟨y, hysS y hy⟩
  | _, [], _, _, _, _, _, hy => by simp at hy
  | seen, y :: ys, hseenS, hysS, hreach, hgo, w, hw => by
    simp only [isConnectedListGo, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hgo
    obtain ⟨⟨z, hzseen, hzy⟩, hgo'⟩ := hgo
    have hyS : y ∈ S := hysS y List.mem_cons_self
    have hreach_y : (G.induce S).Reachable ⟨r, hr⟩ ⟨y, hyS⟩ := (hreach z hzseen).trans
      (show (G.induce S).Adj ⟨z, hseenS z hzseen⟩ ⟨y, hyS⟩ from hzy).reachable
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hreach_y
    · exact reachable_of_isConnectedListGo hr (y :: seen) ys
        (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hyS) (hseenS a))
        (fun a ha ↦ hysS a (List.mem_cons_of_mem y ha))
        (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ by subst h; exact hreach_y) (hreach a))
        hgo' w hw'

private lemma connected_of_isConnectedList {G : SimpleGraph V} [DecidableRel G.Adj]
    {xs : List V} (h : isConnectedList G xs = true) :
    (xs ≠ []) ∧ (G.induce {v : V | v ∈ xs}).Connected := by
  cases xs with
  | nil => simp [isConnectedList] at h
  | cons x xs' =>
    have hx : x ∈ ({v : V | v ∈ x :: xs'} : Set V) := List.mem_cons_self
    have : Nonempty ({v : V | v ∈ x :: xs'} : Set V) := ⟨⟨x, hx⟩⟩
    have hall : ∀ v : ({v : V | v ∈ x :: xs'} : Set V),
        (G.induce {v : V | v ∈ x :: xs'}).Reachable ⟨x, hx⟩ v := fun ⟨v, hv⟩ ↦
      (List.mem_cons.mp hv).elim (fun h' ↦ by subst h'; exact .refl _)
        (reachable_of_isConnectedListGo (G := G) hx [x] xs'
          (fun z hz ↦ by simp only [List.mem_singleton] at hz; subst hz; exact hx)
          (fun y hy ↦ List.mem_cons_of_mem x hy)
          (fun z hz ↦ by simp only [List.mem_singleton] at hz; subst hz; exact .refl _) h v)
    exact ⟨List.cons_ne_nil x xs', ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩⟩

private def checkAlmostMinor {r : ℕ} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (groups : Fin r → List V) (p₁ p₂ : Fin r) : Bool :=
  (List.finRange r).all (fun i ↦ isConnectedList G (groups i)) &&
  (List.finRange r).all (fun i ↦ (List.finRange r).all (fun j ↦
    if i.val < j.val then
      (groups i).all (fun u ↦ !decide (u ∈ groups j)) &&
      (decide ((i = p₁ ∧ j = p₂) ∨ (i = p₂ ∧ j = p₁)) ||
        (groups i).any (fun u ↦ (groups j).any (fun v ↦ decide (G.Adj u v))))
    else true))

private lemma isMinor_sup_edge_of_checkAlmostMinor {r : ℕ} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {groups : Fin r → List V} {p₁ p₂ : Fin r}
    (hcheck : checkAlmostMinor G groups p₁ p₂ = true)
    {u v : V} (hu : u ∈ groups p₁) (hv : v ∈ groups p₂) (hp : p₁ ≠ p₂) :
    IsMinor (completeGraph (Fin r)) (G ⊔ SimpleGraph.edge u v) := by
  simp only [checkAlmostMinor, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at hcheck
  obtain ⟨hconn_all, hpair_all⟩ := hcheck
  have hpair : ∀ i j : Fin r, i.val < j.val →
      (∀ a ∈ groups i, a ∉ groups j) ∧
      (((i = p₁ ∧ j = p₂) ∨ (i = p₂ ∧ j = p₁)) ∨
        ∃ a ∈ groups i, ∃ b ∈ groups j, G.Adj a b) := fun i j hij ↦ by
    have h := hpair_all i j
    simp only [hij, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
    exact ⟨h.1, h.2⟩
  have hdisj : ∀ i j : Fin r, i ≠ j → Disjoint {x : V | x ∈ groups i} {x : V | x ∈ groups j} := by
    intro i j hij; rw [Set.disjoint_left]; intro a hai haj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (hpair i j hlt).1 a hai haj
    · exact (hpair j i hgt).1 a haj hai
  have huv : (G ⊔ SimpleGraph.edge u v).Adj u v := Or.inr ((SimpleGraph.edge_adj ..).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, fun h ↦ Set.disjoint_left.mp (hdisj p₁ p₂ hp) hu (h ▸ hv)⟩)
  refine (isMinor_iff _ _).mpr ⟨fun i ↦ {x : V | x ∈ groups i},
    (isMinorModel_iff _ _ _).mpr ⟨fun i ↦ ?_,
      fun i ↦ (connected_of_isConnectedList (hconn_all i)).2.mono fun _ _ h ↦ Or.inl h,
      hdisj, fun i j hij ↦ ?_⟩⟩
  · obtain ⟨x, _, hEq⟩ := List.exists_cons_of_ne_nil (connected_of_isConnectedList (hconn_all i)).1
    exact ⟨x, by rw [hEq]; exact List.mem_cons_self⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rcases (hpair i j hlt).2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨a, ha, b, hb, hab⟩
      · exact ⟨u, hu, v, hv, huv⟩
      · exact ⟨v, hv, u, hu, huv.symm⟩
      · exact ⟨a, ha, b, hb, Or.inl hab⟩
    · rcases (hpair j i hgt).2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨a, ha, b, hb, hab⟩
      · exact ⟨v, hv, u, hu, huv.symm⟩
      · exact ⟨u, hu, v, hv, huv⟩
      · exact ⟨b, hb, a, ha, Or.inl hab.symm⟩

private def isoSupEdgeGP {G : SimpleGraph V} (e : G ≃g G) (u v : V) :
    (G ⊔ SimpleGraph.edge u v) ≃g (G ⊔ SimpleGraph.edge (e u) (e v)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    simp only [sup_adj, SimpleGraph.edge_adj, e.map_rel_iff, RelIso.coe_fn_toEquiv,
      e.injective.eq_iff, e.injective.ne_iff, implies_true]

private lemma isMinor_sup_edge_of_iso {H : SimpleGraph W} {G : SimpleGraph V}
    (e : G ≃g G) {u v x y : V} (hxy : (e x = u ∧ e y = v) ∨ (e x = v ∧ e y = u))
    (hmin : IsMinor H (G ⊔ SimpleGraph.edge x y)) :
    IsMinor H (G ⊔ SimpleGraph.edge u v) := by
  have h1 := ((isoSupEdgeGP e x y).isMinor_congr_right).mp hmin
  rcases hxy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · rwa [h1', h2'] at h1
  · rw [h1', h2', show SimpleGraph.edge v u = SimpleGraph.edge u v by
      ext a b; simp only [SimpleGraph.edge_adj]; tauto] at h1; exact h1

private def gpSameOrbit (n : ℕ) (u v x y : ZMod n ⊕ ZMod n) : Bool :=
  match u, v, x, y with
  | .inl i, .inl j, .inl a, .inl b => decide (j - i = b - a ∨ j - i = a - b)
  | .inl i, .inr j, .inl a, .inr b => decide (j - i = b - a ∨ j - i = a - b)
  | .inl i, .inr j, .inr a, .inl b => decide (j - i = a - b ∨ j - i = b - a)
  | .inr i, .inr j, .inr a, .inr b => decide (j - i = b - a ∨ j - i = a - b)
  | _, _, _, _ => false

private lemma isMinor_sup_edge_of_gpSameOrbit {n k : ℕ} {H : SimpleGraph W}
    {u v x y : ZMod n ⊕ ZMod n} (horb : gpSameOrbit n u v x y = true)
    (hmin : IsMinor H (generalizedPetersenGraph n k ⊔ SimpleGraph.edge x y)) :
    IsMinor H (generalizedPetersenGraph n k ⊔ SimpleGraph.edge u v) := by
  rcases u with i | i <;> rcases v with j | j <;> rcases x with a | a <;> rcases y with b | b <;>
    simp only [gpSameOrbit, Bool.false_eq_true, decide_eq_true_eq] at horb
  · rcases horb with h | h
    · exact isMinor_sup_edge_of_iso (gpShift n k (i - a))
        (Or.inl ⟨by simp, by simp [show b + (i - a) = j by linear_combination -h]⟩) hmin
    · exact isMinor_sup_edge_of_iso (gpDihedralSwap n k (i + a))
        (Or.inl ⟨by simp, by simp [show i + a - b = j by linear_combination -h]⟩) hmin
  · rcases horb with h | h
    · exact isMinor_sup_edge_of_iso (gpShift n k (i - a))
        (Or.inl ⟨by simp, by simp [show b + (i - a) = j by linear_combination -h]⟩) hmin
    · exact isMinor_sup_edge_of_iso (gpDihedralSwap n k (i + a))
        (Or.inl ⟨by simp, by simp [show i + a - b = j by linear_combination -h]⟩) hmin
  · rcases horb with h | h
    · exact isMinor_sup_edge_of_iso (gpShift n k (i - b))
        (Or.inr ⟨by simp [show a + (i - b) = j by linear_combination -h], by simp⟩) hmin
    · exact isMinor_sup_edge_of_iso (gpDihedralSwap n k (i + b))
        (Or.inr ⟨by simp [show i + b - a = j by linear_combination -h], by simp⟩) hmin
  · rcases horb with h | h
    · exact isMinor_sup_edge_of_iso (gpShift n k (i - a))
        (Or.inl ⟨by simp, by simp [show b + (i - a) = j by linear_combination -h]⟩) hmin
    · exact isMinor_sup_edge_of_iso (gpDihedralSwap n k (i + a))
        (Or.inl ⟨by simp, by simp [show i + a - b = j by linear_combination -h]⟩) hmin

private def checkOrbitCoverage (n k : ℕ)
    (pairs : List (List (ZMod n ⊕ ZMod n) × List (ZMod n ⊕ ZMod n))) : Bool :=
  let covered (u v : ZMod n ⊕ ZMod n) : Bool :=
    u == v || decide ((generalizedPetersenGraph n k).Adj u v) ||
      pairs.any (fun p ↦ p.1.any (fun x ↦ p.2.any (fun y ↦ gpSameOrbit n u v x y)))
  (List.finRange n).all fun d ↦
    let dz : ZMod n := (d.val : ZMod n)
    covered (.inl 0) (.inl dz) && covered (.inl 0) (.inr dz) && covered (.inr 0) (.inr dz)

private def checkAllPartitions (n k r : ℕ)
    (parts : List ((Fin r → List (ZMod n ⊕ ZMod n)) × Fin r × Fin r)) : Bool :=
  parts.all (fun t ↦ decide (t.2.1 ≠ t.2.2) &&
      checkAlmostMinor (generalizedPetersenGraph n k) t.1 t.2.1 t.2.2) &&
    checkOrbitCoverage n k (parts.map fun t ↦ (t.1 t.2.1, t.1 t.2.2))

private lemma isMinorSaturated_gp_of_checkAll {n k r : ℕ} [NeZero n]
    (hfree : ¬ IsMinor (completeGraph (Fin r)) (generalizedPetersenGraph n k))
    (parts : List ((Fin r → List (ZMod n ⊕ ZMod n)) × Fin r × Fin r))
    (hcheck : checkAllPartitions n k r parts = true) :
    IsMinorSaturated (completeGraph (Fin r)) (generalizedPetersenGraph n k) := by
  simp only [checkAllPartitions, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hparts, hcov⟩ := hcheck
  simp only [checkOrbitCoverage, List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, forall_const] at hcov
  have hreduce : ∀ {u v u₀ v₀ : ZMod n ⊕ ZMod n} (s d : ZMod n),
      ((gpShift n k s u₀ = u ∧ gpShift n k s v₀ = v) ∨
        (gpShift n k s u₀ = v ∧ gpShift n k s v₀ = u)) →
      ((u₀ = .inl 0 ∧ v₀ = .inl d) ∨ (u₀ = .inl 0 ∧ v₀ = .inr d) ∨
        (u₀ = .inr 0 ∧ v₀ = .inr d)) →
      u ≠ v → ¬ (generalizedPetersenGraph n k).Adj u v →
      IsMinor (completeGraph (Fin r)) (generalizedPetersenGraph n k ⊔ SimpleGraph.edge u v) := by
    intro u v u₀ v₀ s d hmap hcase hne hnadj
    have hne' : u₀ ≠ v₀ := fun h ↦ by
      rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (by rw [← h1, ← h2, h])
    have hnadj' : ¬ (generalizedPetersenGraph n k).Adj u₀ v₀ := fun h ↦ by
      have h' := ((gpShift n k s).map_rel_iff).mpr h
      rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at h'; exact hnadj h'
      · rw [h1, h2] at h'; exact hnadj h'.symm
    have hd_all := hcov ⟨d.val, ZMod.val_lt d⟩
    rw [ZMod.natCast_zmod_val d] at hd_all
    have hex : ∃ p ∈ parts.map (fun t ↦ (t.1 t.2.1, t.1 t.2.2)),
        ∃ x ∈ p.1, ∃ y ∈ p.2, gpSameOrbit n u₀ v₀ x y = true := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd_all.1.1.resolve_left (by simp [hne', hnadj'])
      · exact hd_all.1.2.resolve_left (by simp [hne', hnadj'])
      · exact hd_all.2.resolve_left (by simp [hne', hnadj'])
    obtain ⟨p, hp, x, hx, y, hy, horb⟩ := hex
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact isMinor_sup_edge_of_iso (gpShift n k s) hmap
      (isMinor_sup_edge_of_gpSameOrbit horb
        (isMinor_sup_edge_of_checkAlmostMinor (hparts t ht).2 hx hy (hparts t ht).1))
  refine isMinorSaturated_iff.mpr ⟨hfree, fun u v hne hnadj ↦ ?_⟩
  rcases u with i | i <;> rcases v with j | j
  · exact hreduce i (j - i) (Or.inl ⟨by simp, by simp⟩) (Or.inl ⟨rfl, rfl⟩) hne hnadj
  · exact hreduce i (j - i) (Or.inl ⟨by simp, by simp⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hne hnadj
  · exact hreduce j (i - j) (Or.inr ⟨by simp, by simp⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hne hnadj
  · exact hreduce i (j - i) (Or.inl ⟨by simp, by simp⟩) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hne hnadj

private def moveVertex {r : ℕ} [DecidableEq V] (groups : Fin r → List V) (v : V)
    (src dst : Fin r) : Fin r → List V := fun i ↦
  if i = src then (groups i).erase v
  else if i = dst then groups i ++ [v]
  else groups i

/-! ### 5. Explicit Partitions and Minor-Saturation of `GP(8, 3)`, `GP(13, 5)`, `GP(19, 7)` -/

private def gp8Groups : Fin 6 → List (ZMod 8 ⊕ ZMod 8)
  | 0 => [.inl 3, .inl 4, .inl 5]
  | 1 => [.inr 1, .inr 6, .inr 3]
  | 2 => [.inr 4, .inr 7, .inr 2]
  | 3 => [.inl 6, .inl 7, .inl 0]
  | 4 => [.inl 1, .inl 2]
  | 5 => [.inr 0, .inr 5]

/-- `GP(8, 3)` is $\mathcal{M}(K^6)$-saturated. -/
theorem isMinorSaturated_gp_8_3 :
    IsMinorSaturated (completeGraph (Fin 6)) (generalizedPetersenGraph 8 3) :=
  isMinorSaturated_gp_of_checkAll not_isMinor_k6_gp_8_3
    [(gp8Groups, 4, 5), (moveVertex gp8Groups (.inl 0) 3 5, 3, 4),
     (moveVertex gp8Groups (.inr 2) 2 4, 2, 5)] (by decide)

private def gp13Groups : Fin 7 → List (ZMod 13 ⊕ ZMod 13)
  | 0 => [.inl 8, .inr 8, .inr 3, .inr 0]
  | 1 => [.inl 9, .inr 9, .inr 1, .inr 4]
  | 2 => [.inl 10, .inr 10, .inr 5, .inr 2]
  | 3 => [.inl 12, .inl 0, .inl 1, .inl 2]
  | 4 => [.inl 11, .inr 11, .inr 6, .inl 6]
  | 5 => [.inl 3, .inl 4, .inl 5]
  | 6 => [.inl 7, .inr 7, .inr 12]

/-- `GP(13, 5)` is $\mathcal{M}(K^7)$-saturated. -/
theorem isMinorSaturated_gp_13_5 :
    IsMinorSaturated (completeGraph (Fin 7)) (generalizedPetersenGraph 13 5) :=
  isMinorSaturated_gp_of_checkAll not_isMinor_k7_gp_13_5
    [(gp13Groups, 5, 6), (moveVertex gp13Groups (.inl 6) 4 5, 4, 6),
     (moveVertex gp13Groups (.inl 6) 4 6, 4, 5), (moveVertex gp13Groups (.inr 4) 1 5, 1, 6)]
    (by decide)

private def gp19Groups : Fin 8 → List (ZMod 19 ⊕ ZMod 19)
  | 0 => [.inl 18, .inl 0, .inl 1, .inr 1, .inr 8]
  | 1 => [.inl 2, .inl 3, .inl 4, .inr 2, .inr 3]
  | 2 => [.inl 5, .inl 6, .inr 6, .inr 13, .inl 13]
  | 3 => [.inl 17, .inr 17, .inr 5, .inr 10, .inl 10]
  | 4 => [.inl 12, .inr 12, .inr 0, .inr 7, .inr 14]
  | 5 => [.inl 14, .inl 15, .inl 16, .inr 15, .inr 16]
  | 6 => [.inl 7, .inl 8, .inl 9, .inr 9]
  | 7 => [.inl 11, .inr 11, .inr 4, .inr 18]

/-- `GP(19, 7)` is $\mathcal{M}(K^8)$-saturated. -/
theorem isMinorSaturated_gp_19_7 :
    IsMinorSaturated (completeGraph (Fin 8)) (generalizedPetersenGraph 19 7) :=
  isMinorSaturated_gp_of_checkAll not_isMinor_k8_gp_19_7
    [(gp19Groups, 6, 7), (moveVertex gp19Groups (.inr 16) 5 6, 5, 7),
     (moveVertex gp19Groups (.inr 16) 5 7, 5, 6), (moveVertex gp19Groups (.inl 10) 3 6, 3, 7)]
    (by decide)

/-! ### 6. Main Asymptotic Bounds and Exact Small-`n` Upper Bounds -/

private lemma exists_linear_bound_of_gp {m k r : ℕ} [NeZero m]
    (hm : 4 ≤ m) (hk : 1 ≤ k) (hmk : 2 * k < m)
    (h3k : (3 : ZMod m) * (k : ZMod m) ≠ 0) (hr : 4 ≤ r)
    (hsat : IsMinorSaturated (completeGraph (Fin r)) (generalizedPetersenGraph m k)) :
    ∃ C : ℝ, ∀ n : ℕ,
      (minorSat n (completeGraph (Fin r)) : ℝ) ≤
        (((3 * m - 1 : ℕ) : ℝ) / ((2 * m - 2 : ℕ) : ℝ)) * (n : ℝ) + C := by
  have hab : (generalizedPetersenGraph m k).Adj (.inl 0) (.inr 0) :=
    generalizedPetersenGraph_adj_spoke 0
  have hglued := isMinorSaturated_gluedCopies_edge hr hsat
    (cliqueFree_three_generalizedPetersenGraph hm hk hmk h3k)
    (isVertexConnected_two_generalizedPetersenGraph (by omega) hk hmk) hab
  set K : Finset (ZMod m ⊕ ZMod m) := {Sum.inl 0, Sum.inr 0}
  have hKcard : K.card = 2 := Finset.card_pair Sum.inl_ne_inr
  have hKclique : ∀ ⦃x y : ZMod m ⊕ ZMod m⦄, x ∈ K → y ∈ K → x ≠ y →
      (generalizedPetersenGraph m k).Adj x y := by
    intro x y hx hy hne
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (hne rfl).elim | exact hab
  have hVcard : Fintype.card (ZMod m ⊕ ZMod m) = 2 * m := by
    simp [Fintype.card_sum, ZMod.card, two_mul]
  have hEcard := ncard_edgeSet_generalizedPetersenGraph (n := m) (k := k) (by omega) hk hmk
  have hnoiso : ∀ w : Fin r, ∃ w' : Fin r, (completeGraph (Fin r)).Adj w w' := fun w ↦ by
    by_cases h0 : w = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by subst h0; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨C, hC⟩ := exists_minorSat_le_linear_of_glued (K := K) hnoiso
    (by rw [hKcard, hVcard]; omega) hKclique hglued
  exact ⟨C, fun n ↦ by have h := hC n; rw [hEcard, hVcard, hKcard] at h; simpa using h⟩

/-- Linear upper bound `sat(n, M(K^6)) ≤ (23 / 14) * n + C`. -/
theorem theorem_2_4_k6 :
    ∃ C : ℝ, ∀ n : ℕ, (minorSat n (completeGraph (Fin 6)) : ℝ) ≤ (23 / 14 : ℝ) * n + C := by
  obtain ⟨C, hC⟩ := exists_linear_bound_of_gp (m := 8) (k := 3) (r := 6)
    (by omega) (by omega) (by omega) (by decide) (by omega) isMinorSaturated_gp_8_3
  exact ⟨C, fun n ↦ by have h := hC n; norm_num at h ⊢; linarith⟩

/-- Linear upper bound `sat(n, M(K^7)) ≤ (19 / 12) * n + C`. -/
theorem theorem_2_4_k7 :
    ∃ C : ℝ, ∀ n : ℕ, (minorSat n (completeGraph (Fin 7)) : ℝ) ≤ (19 / 12 : ℝ) * n + C := by
  obtain ⟨C, hC⟩ := exists_linear_bound_of_gp (m := 13) (k := 5) (r := 7)
    (by omega) (by omega) (by omega) (by decide) (by omega) isMinorSaturated_gp_13_5
  exact ⟨C, fun n ↦ by have h := hC n; norm_num at h ⊢; linarith⟩

/-- Linear upper bound `sat(n, M(K^8)) ≤ (14 / 9) * n + C`. -/
theorem theorem_2_4_k8 :
    ∃ C : ℝ, ∀ n : ℕ, (minorSat n (completeGraph (Fin 8)) : ℝ) ≤ (14 / 9 : ℝ) * n + C := by
  obtain ⟨C, hC⟩ := exists_linear_bound_of_gp (m := 19) (k := 7) (r := 8)
    (by omega) (by omega) (by omega) (by decide) (by omega) isMinorSaturated_gp_19_7
  exact ⟨C, fun n ↦ by have h := hC n; norm_num at h ⊢; linarith⟩

/-- Small-`n` upper bound `sat(16, M(K^6)) ≤ 24` witnessed by `GP(8, 3)`. -/
theorem minorSat_16_k6_le : minorSat 16 (completeGraph (Fin 6)) ≤ 24 := by
  have h := minorSat_le_of_isMinorSaturated
    (show Fintype.card (ZMod 8 ⊕ ZMod 8) = 16 by simp [Fintype.card_sum, ZMod.card])
    isMinorSaturated_gp_8_3
  rwa [ncard_edgeSet_generalizedPetersenGraph (by omega) (by omega) (by omega)] at h

/-- Small-`n` upper bound `sat(26, M(K^7)) ≤ 39` witnessed by `GP(13, 5)`. -/
theorem minorSat_26_k7_le : minorSat 26 (completeGraph (Fin 7)) ≤ 39 := by
  have h := minorSat_le_of_isMinorSaturated
    (show Fintype.card (ZMod 13 ⊕ ZMod 13) = 26 by simp [Fintype.card_sum, ZMod.card])
    isMinorSaturated_gp_13_5
  rwa [ncard_edgeSet_generalizedPetersenGraph (by omega) (by omega) (by omega)] at h

/-- Small-`n` upper bound `sat(38, M(K^8)) ≤ 57` witnessed by `GP(19, 7)`. -/
theorem minorSat_38_k8_le : minorSat 38 (completeGraph (Fin 8)) ≤ 57 := by
  have h := minorSat_le_of_isMinorSaturated
    (show Fintype.card (ZMod 19 ⊕ ZMod 19) = 38 by simp [Fintype.card_sum, ZMod.card])
    isMinorSaturated_gp_19_7
  rwa [ncard_edgeSet_generalizedPetersenGraph (by omega) (by omega) (by omega)] at h

end

end Papers.arxiv_2012_03155
