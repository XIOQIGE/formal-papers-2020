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
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on the Mean Distance and Wiener Index of $C_4$-Free Graphs

This module formalizes the $C_4$-free second-neighborhood lower bound and the upper bounds on the
mean distance and Wiener index in terms of order, minimum degree, and maximum degree from
`arXiv:2011.13970`, under standard Lean axioms:

1. **Second-neighborhood bound (`epsDeg`, `lemma2_card_closedBallTwo_ge`)**: proves
   $\varepsilon_d = d\delta - 2\lfloor d/2\rfloor + 1 \le |N_{\le 2}(v)|$ when $\deg_G(v) \ge d$.
2. **Upper bounds (`theo3_c4Free_meanDist_le`, `theo3_c4Free_wienerIndex_le`)**: proves the upper
   bound on $\mu(G)$ and $W(G)$ for connected $C_4$-free graphs with $\delta \ge 3$.

## Main declarations

* `Papers.arxiv_2011_13970.epsDeg`, `epsDeg_def`, `epsDeg_mono_right`, `epsDeg_cast_real`,
  `eight_le_epsDeg_self`, `lemma2_card_closedBallTwo_ge`.
* `Papers.arxiv_2011_13970.theo3_c4Free_meanDist_le`,
  `Papers.arxiv_2011_13970.theo3_c4Free_wienerIndex_le`.

## Source correspondence

Corresponds to `7375_Final_updated.tex`, Section
:  (`epsDeg`),
 (`lemma2_card_closedBallTwo_ge`), and
 (`theo3_c4Free_meanDist_le`, `theo3_c4Free_wienerIndex_le`).
-/

@[expose] public section

namespace Papers.arxiv_2011_13970

open SimpleGraph Finset

/-! ### 1. Second-Neighborhood Lower Bound for $C_4$-Free Graphs -/

section SecondNeighborhood

/-- The lower-bound quantity $\varepsilon_d = d\delta - 2\lfloor d/2\rfloor + 1$ for a $C_4$-free
graph of minimum degree $\delta$ and a vertex of degree at least $d$. -/
def epsDeg (δ d : ℕ) : ℕ := d * δ - 2 * (d / 2) + 1

/-- Definitional expansion of `epsDeg`. -/
theorem epsDeg_def (δ d : ℕ) : epsDeg δ d = d * δ - 2 * (d / 2) + 1 := rfl

/-- When `2 ≤ δ`, `epsDeg δ d` is monotone nondecreasing in `d`. -/
theorem epsDeg_mono_right {δ d₁ d₂ : ℕ} (hδ : 2 ≤ δ) (hd : d₁ ≤ d₂) :
    epsDeg δ d₁ ≤ epsDeg δ d₂ := by
  rw [epsDeg_def, epsDeg_def]
  have h1 : 2 * (d₁ / 2) ≤ d₁ * δ := by nlinarith [Nat.mul_div_le d₁ 2]
  have h2 : 2 * (d₂ / 2) ≤ d₂ * δ := by nlinarith [Nat.mul_div_le d₂ 2]
  rcases eq_or_lt_of_le hd with rfl | _
  · exact le_rfl
  · have hstep : 2 * (d₂ / 2) - 2 * (d₁ / 2) ≤ 2 * (d₂ - d₁) := by omega
    have hmul : 2 * (d₂ - d₁) ≤ (d₂ - d₁) * δ :=
      (mul_comm 2 (d₂ - d₁)).trans_le (Nat.mul_le_mul_left (d₂ - d₁) hδ)
    have hsub : d₁ * δ + (d₂ - d₁) * δ = d₂ * δ := by rw [← Nat.add_mul, Nat.add_sub_cancel' hd]
    omega

/-- Real-valued formula for `epsDeg δ d` when `1 ≤ δ`. -/
theorem epsDeg_cast_real {δ : ℕ} (hδ : 1 ≤ δ) (d : ℕ) :
    (epsDeg δ d : ℝ) = (d : ℝ) * (δ : ℝ) - 2 * ((d / 2 : ℕ) : ℝ) + 1 := by
  have hle : 2 * (d / 2) ≤ d * δ :=
    (Nat.mul_div_le d 2).trans ((mul_one d).symm.trans_le (Nat.mul_le_mul_left d hδ))
  rw [epsDeg_def, Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul]; norm_num

/-- When `3 ≤ δ`, `8 ≤ epsDeg δ δ`. -/
theorem eight_le_epsDeg_self {δ : ℕ} (hδ : 3 ≤ δ) : 8 ≤ epsDeg δ δ := by
  rw [epsDeg_def]; have hle : 2 * (δ / 2) ≤ δ := Nat.mul_div_le δ 2
  rcases eq_or_lt_of_le hδ with rfl | h4
  · decide
  · have : 4 * δ ≤ δ * δ := Nat.mul_le_mul_right δ h4; omega

private lemma commonNeighbors_subsingleton_of_free_c4 {V : Type*} {G : SimpleGraph V}
    (hfree : (cycleGraph 4).Free G) {u v : V} (huv : u ≠ v) :
    (G.commonNeighbors u v).Subsingleton := by
  intro x hx y hy; by_contra hxy; rw [mem_commonNeighbors] at hx hy
  let φ : Fin 4 → V | 0 => u | 1 => x | 2 => v | 3 => y
  have hinj : Function.Injective φ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [φ] at hab
    all_goals first | rfl | exact absurd hab hx.1.ne | exact absurd hab huv |
      exact absurd hab hy.1.ne | exact absurd hab.symm hx.1.ne | exact absurd hab.symm hx.2.ne |
      exact absurd hab hxy | exact absurd hab.symm huv | exact absurd hab hx.2.ne |
      exact absurd hab hy.2.ne | exact absurd hab.symm hy.1.ne | exact absurd hab.symm hxy |
      exact absurd hab.symm hy.2.ne
  refine hfree ⟨⟨⟨φ, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd hab (by decide)
    | exact hx.1 | exact hx.1.symm | exact hx.2 | exact hx.2.symm
    | exact hy.1 | exact hy.1.symm | exact hy.2 | exact hy.2.symm

/-- **Second-neighborhood lower bound for $C_4$-free graphs**: in a finite $C_4$-free graph `G`
of minimum degree `δ = G.minDegree`, any vertex `v` of degree at least `d` has at least
`epsDeg G.minDegree d` vertices within distance `2`. -/
theorem lemma2_card_closedBallTwo_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G) {v : V} {d : ℕ}
    (hd : d ≤ G.degree v) : epsDeg G.minDegree d ≤ (G.closedBallFinset v 2).card := by
  classical
  set δ := G.minDegree
  by_cases hδ0 : δ = 0
  · simp [hδ0, epsDeg_def, G.one_le_card_closedBallFinset v 2]
  · by_cases hδ1 : δ = 1
    · rw [hδ1, epsDeg_def, mul_one]
      by_cases hd0 : d = 0
      · subst hd0; simpa using G.one_le_card_closedBallFinset v 2
      · obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp
          (lt_of_lt_of_le (Nat.pos_of_ne_zero hd0) hd)
        have hpair : ({v, w} : Finset V) ⊆ G.closedBallFinset v 2 := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with hx | hx
          · rw [hx]; exact G.self_mem_closedBallFinset v 2
          · rw [Finset.mem_singleton.mp hx, mem_closedBallFinset]
            exact (edist_eq_one_iff_adj.mpr hw).le.trans (by norm_num)
        have h2 : 2 ≤ (G.closedBallFinset v 2).card := by
          simpa [Finset.card_pair hw.ne] using Finset.card_le_card hpair
        exact (show d - 2 * (d / 2) + 1 ≤ 2 by omega).trans h2
    · refine (epsDeg_mono_right (by omega : 2 ≤ δ) hd).trans ?_
      let N₁ := G.neighborFinset v
      have hN₁_card : N₁.card = G.degree v := G.card_neighborFinset_eq_degree v
      let U : V → Finset V := fun w ↦ G.neighborFinset w \ insert v N₁
      have hU_sub : ∀ w ∈ N₁, U w ⊆ G.closedBallFinset v 2 \ insert v N₁ := fun w hw u hu ↦ by
        simp only [U, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, N₁] at hw hu ⊢
        exact ⟨mem_closedBallFinset.mpr (G.edist_triangle.trans (add_le_add
          (edist_eq_one_iff_adj.mpr hw).le (edist_eq_one_iff_adj.mpr hu.1).le |>.trans
          (by norm_num))), hu.2⟩
      have hU_disj : Set.PairwiseDisjoint (N₁ : Set V) U := fun w₁ hw₁ w₂ hw₂ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
        simp only [U, Finset.mem_coe, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
          N₁] at hw₁ hw₂ hu₁ hu₂
        exact (fun h ↦ hu₁.2 (Or.inl h))
          (commonNeighbors_subsingleton_of_free_c4 hfree hne ⟨hu₁.1, hu₂.1⟩ ⟨hw₁.symm, hw₂.symm⟩)
      have hB1_sub : insert v N₁ ⊆ G.closedBallFinset v 2 := by
        rw [← G.closedBallFinset_one_eq_insert_neighborFinset v]
        exact closedBallFinset_mono (by norm_num)
      have hcard_ball : 1 + N₁.card + ∑ w ∈ N₁, (U w).card ≤ (G.closedBallFinset v 2).card := by
        have h1 : (insert v N₁).card = 1 + N₁.card := by
          rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)]; ring
        have h2 : (N₁.biUnion U).card = ∑ w ∈ N₁, (U w).card := Finset.card_biUnion hU_disj
        have h3 := Finset.card_le_card (Finset.biUnion_subset.mpr hU_sub)
        rw [Finset.card_sdiff_of_subset hB1_sub] at h3
        have := Finset.card_le_card hB1_sub; omega
      let d₁ : V → ℕ := fun w ↦ (N₁ ∩ G.neighborFinset w).card
      have hd₁_le_one : ∀ w ∈ N₁, d₁ w ≤ 1 := fun w hw ↦ Finset.card_le_one.mpr fun x hx y hy ↦ by
        simp only [Finset.mem_inter, mem_neighborFinset, N₁] at hw hx hy
        exact commonNeighbors_subsingleton_of_free_c4 hfree hw.ne ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩
      have hdeg_split : ∀ w ∈ N₁, G.degree w = 1 + d₁ w + (U w).card := fun w hw ↦ by
        have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw
        have hdisj1 : Disjoint {v} (N₁ ∩ G.neighborFinset w) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_inter]
          exact fun ⟨hvn, _⟩ ↦ G.notMem_neighborFinset_self v hvn
        have hdisj2 : Disjoint (insert v (N₁ ∩ G.neighborFinset w)) (U w) := by
          rw [Finset.disjoint_left]; intro x hx hxu
          simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter] at hx hxu
          rcases hx with rfl | ⟨hxN, _⟩ <;> [exact hxu.2 (Or.inl rfl); exact hxu.2 (Or.inr hxN)]
        have hunion : G.neighborFinset w = insert v (N₁ ∩ G.neighborFinset w) ∪ U w := by
          ext x; simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_inter,
            Finset.mem_sdiff, mem_neighborFinset]
          refine ⟨fun hwx ↦ ?_, ?_⟩
          · by_cases hxv : x = v
            · exact .inl (.inl hxv)
            · by_cases hxN : x ∈ N₁
              · exact .inl (.inr ⟨hxN, hwx⟩)
              · exact .inr ⟨hwx, not_or.mpr ⟨hxv, hxN⟩⟩
          · rintro ((rfl | ⟨_, h⟩) | ⟨h, _⟩) <;> [exact hvw.symm; exact h; exact h]
        have hcard_eq := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj2,
          Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp hdisj1),
          G.card_neighborFinset_eq_degree] at hcard_eq; dsimp only [d₁]; omega
      let H₁ := G.induce (N₁ : Set V)
      have hH₁_sum : ∑ w : N₁, H₁.degree w = ∑ w ∈ N₁, d₁ w := by
        have hdeg_H₁ : ∀ w : N₁, H₁.degree w = d₁ w.1 := fun w ↦ by
          rw [← H₁.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ ↦ y.1)
            (fun y hy ↦ Finset.mem_inter.mpr ⟨y.2, (mem_neighborFinset G w.1 y.1).mpr
              (induce_adj.mp ((mem_neighborFinset H₁ w y).mp hy))⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
          simp only [Finset.mem_inter, mem_neighborFinset] at hx
          exact ⟨⟨x, hx.1⟩, (mem_neighborFinset H₁ w ⟨x, hx.1⟩).mpr hx.2, rfl⟩
        calc ∑ w : N₁, H₁.degree w
            = ∑ w ∈ N₁.attach, d₁ w.1 := Finset.sum_congr rfl fun w _ ↦ hdeg_H₁ w
          _ = ∑ w ∈ N₁, d₁ w := Finset.sum_attach N₁ d₁
      have hsum_even : Even (∑ w ∈ N₁, d₁ w) := by
        have hds : ∑ w : N₁, H₁.degree w = 2 * #H₁.edgeFinset := by
          simpa using H₁.sum_degrees_eq_twice_card_edges
        rw [← hH₁_sum, hds]; exact even_two_mul _
      have hsum_le : ∑ w ∈ N₁, d₁ w ≤ N₁.card :=
        (Finset.sum_le_sum fun w hw ↦ hd₁_le_one w hw).trans (by simp)
      have hsum_d₁_bound : ∑ w ∈ N₁, d₁ w ≤ 2 * (N₁.card / 2) := by
        rcases hsum_even with ⟨e, he⟩; omega
      have hsum_deg_lb : N₁.card * δ ≤ ∑ w ∈ N₁, G.degree w :=
        (by simp : N₁.card * δ = ∑ _w ∈ N₁, δ).trans_le
          (Finset.sum_le_sum fun w _ ↦ G.minDegree_le_degree w)
      have hsum_split : ∑ w ∈ N₁, G.degree w =
          N₁.card + (∑ w ∈ N₁, d₁ w) + ∑ w ∈ N₁, (U w).card := by
        rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [add_assoc]
      rw [epsDeg_def, ← hN₁_card]
      have hle2 : 2 * (N₁.card / 2) ≤ N₁.card * δ := by
        have : 2 ≤ δ := by omega
        nlinarith [Nat.mul_div_le N₁.card 2]
      omega

end SecondNeighborhood

/-! ### 2. Upper Bounds on Mean Distance and Wiener Index -/

section UpperBound

private def distPower {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, (G.dist_comm).symm ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma dist_getVert_le_sub {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba; simp
    · have h1 := ih (by omega) (by omega)
      have h2 : G.dist (p.getVert b) (p.getVert (b + 1)) = 1 :=
        dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
      have htri := hG.dist_triangle (u := p.getVert a) (v := p.getVert b) (w := p.getVert (b + 1))
      omega

private lemma dist_getVert_eq_sub_of_length_eq_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (p : G.Walk u v) (hlen : p.length = G.dist u v)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  have h1 : G.dist u (p.getVert a) ≤ a := by
    simpa using dist_getVert_le_sub hG p (Nat.zero_le a) (hab.trans hb)
  have h2 := dist_getVert_le_sub hG p hab hb
  have h3 : G.dist (p.getVert b) v ≤ p.length - b := by
    simpa [Walk.getVert_length] using dist_getVert_le_sub hG p hb le_rfl
  have htri₁ := hG.dist_triangle (u := u) (v := p.getVert b) (w := v)
  have htri₂ := hG.dist_triangle (u := u) (v := p.getVert a) (w := p.getVert b)
  omega

private lemma isAcyclic_of_unique_adj {V : Type*} {H₀ H₁ : SimpleGraph V} (hH₀ : H₀.IsAcyclic)
    (huniq : ∀ u v : V, H₁.Adj u v → ¬ H₀.Adj u v →
      (∃ z : V, ∀ w : V, H₁.Adj u w → w = z) ∨ (∃ z : V, ∀ w : V, H₁.Adj v w → w = z)) :
    H₁.IsAcyclic := by
  classical
  intro a c hc; by_cases hall : ∀ e ∈ c.edges, e ∈ H₀.edgeSet
  · exact hH₀ (c.transfer H₀ hall) (hc.transfer hall)
  · push Not at hall; obtain ⟨e, he_mem, he_nmem⟩ := hall
    induction e using Sym2.ind with
    | _ u v =>
      have hadj1 : H₁.Adj u v := c.edges_subset_edgeSet he_mem
      have hadj0 : ¬ H₀.Adj u v := fun h ↦ he_nmem h
      have hkill : ∀ x ∈ c.support, (∃ z : V, ∀ w : V, H₁.Adj x w → w = z) → False := by
        intro x hx ⟨z, hz⟩; let c' := c.rotate x hx; have hc' : c'.IsCycle := hc.rotate hx
        exact hc'.snd_ne_penultimate
          ((hz _ (c'.adj_snd hc'.not_nil)).trans (hz _ (c'.adj_penultimate hc'.not_nil).symm).symm)
      rcases huniq u v hadj1 hadj0 with hu | hv
      · exact hkill u (c.fst_mem_support_of_mem_edges he_mem) hu
      · exact hkill v (c.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ he_mem)) hv

private lemma isAcyclic_sup_of_disjoint_support {V : Type*} {F₁ F₂ : SimpleGraph V}
    (h₁ : F₁.IsAcyclic) (h₂ : F₂.IsAcyclic) {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (hsupp₁ : ∀ u v, F₁.Adj u v → u ∈ S₁ ∧ v ∈ S₁)
    (hsupp₂ : ∀ u v, F₂.Adj u v → u ∈ S₂ ∧ v ∈ S₂) :
    (F₁ ⊔ F₂).IsAcyclic ∧ (∀ u ∈ S₁, ∀ v : V, (F₁ ⊔ F₂).Reachable u v → v ∈ S₁) := by
  have hstay₁ : ∀ {u v : V} (p : (F₁ ⊔ F₂).Walk u v), u ∈ S₁ →
      v ∈ S₁ ∧ ∀ e ∈ p.edges, e ∈ F₁.edgeSet := fun p hu ↦ by
    induction p with
    | nil => exact ⟨hu, fun _ h ↦ by simp at h⟩
    | @cons x y z hxy q ih =>
      have hxy₁ : F₁.Adj x y := hxy.elim id fun h ↦
        absurd (hsupp₂ x y h).1 (Set.disjoint_left.mp hdisj hu)
      obtain ⟨hz, hq⟩ := ih (hsupp₁ x y hxy₁).2
      refine ⟨hz, fun e he ↦ ?_⟩
      rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ he) with rfl | heq <;>
        [exact hxy₁; exact hq e heq]
  have hstay₂ : ∀ {u v : V} (p : (F₁ ⊔ F₂).Walk u v), u ∈ S₂ →
      v ∈ S₂ ∧ ∀ e ∈ p.edges, e ∈ F₂.edgeSet := fun p hu ↦ by
    induction p with
    | nil => exact ⟨hu, fun _ h ↦ by simp at h⟩
    | @cons x y z hxy q ih =>
      have hxy₂ : F₂.Adj x y := hxy.elim
        (fun h ↦ absurd (hsupp₁ x y h).1 (Set.disjoint_right.mp hdisj hu)) id
      obtain ⟨hz, hq⟩ := ih (hsupp₂ x y hxy₂).2
      refine ⟨hz, fun e he ↦ ?_⟩
      rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ he) with rfl | heq <;>
        [exact hxy₂; exact hq e heq]
  refine ⟨fun a c hc ↦ ?_, fun u hu v ⟨p⟩ ↦ (hstay₁ p hu).1⟩
  rcases c.adj_snd hc.not_nil with h | h
  · have ha := (hsupp₁ a c.snd h).1
    exact h₁ (c.transfer F₁ (hstay₁ c ha).2) (hc.transfer (hstay₁ c ha).2)
  · have ha := (hsupp₂ a c.snd h).1
    exact h₂ (c.transfer F₂ (hstay₂ c ha).2) (hc.transfer (hstay₂ c ha).2)

private noncomputable def starOne {V : Type*} (G : SimpleGraph V) (a : V) : SimpleGraph V where
  Adj x y := (G.Adj a x ∧ y = a) ∨ (G.Adj a y ∧ x = a)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨hadj, rfl⟩ | ⟨hadj, rfl⟩ <;> exact hadj.ne rfl⟩

private lemma edist_eq_two_of_mem_closedBallTwo {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a u : V} (hu : u ∈ G.closedBallFinset a 2) (hne : u ≠ a) (hnadj : ¬ G.Adj a u) :
    G.edist a u = 2 := by
  have hed : G.edist a u ≤ 2 := mem_closedBallFinset.mp hu
  have h0 : G.edist a u ≠ 0 := fun h0 ↦ hne (edist_eq_zero_iff.mp h0).symm
  have h1 : G.edist a u ≠ 1 := fun h1 ↦ hnadj (edist_eq_one_iff_adj.mp h1)
  rcases eq_or_lt_of_le hed with heq | hlt
  · exact heq
  · have hlt' : G.edist a u ≤ 1 :=
      Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using hlt)
    rcases eq_or_lt_of_le hlt' with heq1 | hlt0 <;>
      [exact absurd heq1 h1; exact absurd (Order.lt_one_iff.mp hlt0) h0]

private noncomputable def parentTwo {V : Type*} [Fintype V] (G : SimpleGraph V) (a u : V) : V := by
  classical
  exact if h : u ∈ G.closedBallFinset a 2 ∧ u ≠ a ∧ ¬ G.Adj a u then
    Classical.choose (edist_eq_two_iff.mp (edist_eq_two_of_mem_closedBallTwo h.1 h.2.1 h.2.2)).2.2
  else a

private lemma parentTwo_spec {V : Type*} [Fintype V] {G : SimpleGraph V} {a u : V}
    (hu : u ∈ G.closedBallFinset a 2) (hne : u ≠ a) (hnadj : ¬ G.Adj a u) :
    G.Adj a (parentTwo G a u) ∧ G.Adj u (parentTwo G a u) := by
  classical
  have hcond : u ∈ G.closedBallFinset a 2 ∧ u ≠ a ∧ ¬ G.Adj a u := ⟨hu, hne, hnadj⟩
  have hspec := Classical.choose_spec
    (edist_eq_two_iff.mp (edist_eq_two_of_mem_closedBallTwo hu hne hnadj)).2.2
  have hEq : parentTwo G a u = Classical.choose (edist_eq_two_iff.mp
      (edist_eq_two_of_mem_closedBallTwo hu hne hnadj)).2.2 := by simp [parentTwo, hcond]
  rw [hEq]; exact (mem_commonNeighbors G).mp hspec

private noncomputable def starTwo {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V) :
    SimpleGraph V where
  Adj x y := (starOne G a).Adj x y ∨
    (x ∈ G.closedBallFinset a 2 ∧ x ≠ a ∧ ¬ G.Adj a x ∧ y = parentTwo G a x) ∨
    (y ∈ G.closedBallFinset a 2 ∧ y ≠ a ∧ ¬ G.Adj a y ∧ x = parentTwo G a y)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h1 | h2 | h3 <;>
      [exact Or.inl h1.symm; exact Or.inr (Or.inr h2); exact Or.inr (Or.inl h3)]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h1 | ⟨hx, hne, hnadj, hEq⟩ | ⟨hx, hne, hnadj, hEq⟩ <;>
      first | exact (starOne G a).ne_of_adj h1 rfl | exact (parentTwo_spec hx hne hnadj).2.ne hEq⟩

private lemma starTwo_spec {V : Type*} [Fintype V] {G : SimpleGraph V} (a : V) :
    starTwo G a ≤ G ∧ (starTwo G a).IsAcyclic ∧
      (∀ u v : V, (starTwo G a).Adj u v →
        u ∈ G.closedBallFinset a 2 ∧ v ∈ G.closedBallFinset a 2) ∧
      (∀ u ∈ G.closedBallFinset a 2,
        (starTwo G a).Reachable a u ∧ (starTwo G a).dist a u ≤ 2) := by
  have h1_le : starOne G a ≤ G := fun _ _ h ↦ h.elim (fun h ↦ h.2 ▸ h.1.symm) fun h ↦ h.2 ▸ h.1
  have h1_acyc : (starOne G a).IsAcyclic := by
    refine isAcyclic_of_unique_adj isAcyclic_bot fun u v huv _ ↦ ?_
    rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · left; refine ⟨v, fun w hw ↦ ?_⟩
      rcases hw with ⟨_, rfl⟩ | ⟨_, hua⟩ <;> [rfl; exact absurd (hua ▸ hu) (G.loopless.irrefl _)]
    · right; refine ⟨u, fun w hw ↦ ?_⟩
      rcases hw with ⟨_, rfl⟩ | ⟨_, hva⟩ <;> [rfl; exact absurd (hva ▸ hv) (G.loopless.irrefl _)]
  have h2_le : starTwo G a ≤ G := fun _ _ h ↦ by
    rcases h with h1 | ⟨hx, hne, hnadj, rfl⟩ | ⟨hy, hne, hnadj, rfl⟩ <;>
      [exact h1_le h1; exact (parentTwo_spec hx hne hnadj).2;
        exact (parentTwo_spec hy hne hnadj).2.symm]
  have h2_acyc : (starTwo G a).IsAcyclic := by
    refine isAcyclic_of_unique_adj h1_acyc fun u v huv hnot ↦ ?_
    rcases huv with h1 | ⟨hu, hne, hnadj, _⟩ | ⟨hv, hne, hnadj, _⟩
    · exact absurd h1 hnot
    · left; refine ⟨parentTwo G a u, fun w hw ↦ ?_⟩
      rcases hw with (⟨h1, _⟩ | ⟨_, rfl⟩) | ⟨_, _, _, hwEq⟩ | ⟨hw, hwne, hwnadj, hwEq⟩ <;>
        first | exact absurd h1 hnadj | exact absurd rfl hne | exact hwEq |
          exact absurd (hwEq ▸ (parentTwo_spec hw hwne hwnadj).1) hnadj
    · right; refine ⟨parentTwo G a v, fun w hw ↦ ?_⟩
      rcases hw with (⟨h1, _⟩ | ⟨_, rfl⟩) | ⟨_, _, _, hwEq⟩ | ⟨hw, hwne, hwnadj, hwEq⟩ <;>
        first | exact absurd h1 hnadj | exact absurd rfl hne | exact hwEq |
          exact absurd (hwEq ▸ (parentTwo_spec hw hwne hwnadj).1) hnadj
  have h2_supp : ∀ u v : V, (starTwo G a).Adj u v →
      u ∈ G.closedBallFinset a 2 ∧ v ∈ G.closedBallFinset a 2 := fun u v huv ↦ by
    rcases huv with (⟨hu, hy⟩ | ⟨hv, hx⟩) | ⟨hu, hne, hnadj, rfl⟩ | ⟨hv, hne, hnadj, rfl⟩
    · exact ⟨mem_closedBallFinset.mpr ((edist_eq_one_iff_adj.mpr hu).le.trans (by norm_num)),
        hy ▸ G.self_mem_closedBallFinset a 2⟩
    · exact ⟨hx ▸ G.self_mem_closedBallFinset a 2,
        mem_closedBallFinset.mpr ((edist_eq_one_iff_adj.mpr hv).le.trans (by norm_num))⟩
    · exact ⟨hu, mem_closedBallFinset.mpr
        ((edist_eq_one_iff_adj.mpr (parentTwo_spec hu hne hnadj).1).le.trans (by norm_num))⟩
    · exact ⟨mem_closedBallFinset.mpr
        ((edist_eq_one_iff_adj.mpr (parentTwo_spec hv hne hnadj).1).le.trans (by norm_num)), hv⟩
  have h2_ball : ∀ u ∈ G.closedBallFinset a 2,
      (starTwo G a).Reachable a u ∧ (starTwo G a).dist a u ≤ 2 := fun u hu ↦ by
    by_cases hua : u = a
    · subst hua; exact ⟨.rfl, by simp⟩
    · by_cases hadj : G.Adj a u
      · have hst : (starTwo G a).Adj a u := Or.inl (Or.inr ⟨hadj, rfl⟩)
        exact ⟨hst.reachable, (dist_le hst.toWalk).trans (by simp)⟩
      · have hspec := parentTwo_spec hu hua hadj
        let w : (starTwo G a).Walk a u := Walk.cons (Or.inl (Or.inr ⟨hspec.1, rfl⟩))
          (Walk.cons (Or.inr (Or.inr ⟨hu, hua, hadj, rfl⟩)) .nil)
        exact ⟨w.reachable, (dist_le w).trans_eq rfl⟩
  exact ⟨h2_le, h2_acyc, h2_supp, h2_ball⟩

private structure PackingState {V : Type*} [Fintype V] (G : SimpleGraph V) (v₁ : V) where
  A : Finset V
  T₂ : SimpleGraph V
  hv₁ : v₁ ∈ A
  hpack : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 5 ≤ G.dist a b
  hT₂_le : T₂ ≤ G
  hT₂_acyc : T₂.IsAcyclic
  hT₂_supp : ∀ x y, T₂.Adj x y →
    (∃ a ∈ A, x ∈ G.closedBallFinset a 2) ∧ (∃ b ∈ A, y ∈ G.closedBallFinset b 2)
  hT₂_ball : ∀ a ∈ A, ∀ u ∈ G.closedBallFinset a 2, T₂.Reachable a u ∧ T₂.dist a u ≤ 2
  hT₂_connA : ∀ a ∈ A, T₂.Reachable v₁ a
  hH_conn : ((distPower T₂ 5).induce (A : Set V)).Connected

private lemma packingState_step {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {v₁ : V} (s : PackingState G v₁) {w : V} (hw : ∀ a ∈ s.A, 4 < G.dist a w) :
    ∃ s' : PackingState G v₁, s'.A.card = s.A.card + 1 := by
  classical
  obtain ⟨b, hbA, hb_min⟩ := Finset.exists_min_image s.A (fun a ↦ G.dist a w) ⟨v₁, s.hv₁⟩
  have hb5 : 5 ≤ G.dist b w := hw b hbA; obtain ⟨p, _, hp_len⟩ := hG.exists_path_of_dist b w
  let x := p.getVert 5; let y₂ := p.getVert 2; let z₂ := p.getVert 3
  have hby₂ : G.dist b y₂ = 2 := by
    simpa [y₂] using dist_getVert_eq_sub_of_length_eq_dist hG p hp_len (Nat.zero_le 2) (by omega)
  have hz₂x : G.dist z₂ x = 2 := by
    simpa [z₂, x] using dist_getVert_eq_sub_of_length_eq_dist hG p hp_len (by omega) (by omega)
  have hyz_adj : G.Adj y₂ z₂ := p.adj_getVert_succ (by omega)
  have hx_dist : ∀ a ∈ s.A, 5 ≤ G.dist a x := fun a ha ↦ by
    by_contra! hlt
    have hxw : G.dist x w = G.dist b w - 5 := by
      have h := dist_getVert_eq_sub_of_length_eq_dist hG p hp_len (by omega : 5 ≤ p.length)
        (le_refl p.length)
      rw [p.getVert_length, hp_len] at h; exact h
    have htri := hG.dist_triangle (u := a) (v := x) (w := w); have := hb_min a ha; omega
  have hx_nmem : x ∉ s.A := fun hxA ↦ by have := hx_dist x hxA; simp at this
  let S₂ : Set V := {u : V | ∃ a ∈ s.A, u ∈ G.closedBallFinset a 2}
  have hdisj : Disjoint S₂ (G.closedBallFinset x 2 : Set V) := by
    rw [Set.disjoint_left]; rintro u ⟨a, haA, hua⟩ hux
    rw [Finset.mem_coe, hG.mem_closedBallFinset_iff] at hux
    rw [hG.mem_closedBallFinset_iff] at hua
    have htri := hG.dist_triangle (u := a) (v := u) (w := x)
    rw [SimpleGraph.dist_comm (u := u) (v := x)] at htri; have := hx_dist a haA; omega
  obtain ⟨hst_le, hst_acyc, hst_supp, hst_ball⟩ := starTwo_spec (G := G) x
  have hsup := isAcyclic_sup_of_disjoint_support s.hT₂_acyc hst_acyc hdisj s.hT₂_supp hst_supp
  have hy₂_S₂ : y₂ ∈ S₂ := ⟨b, hbA, hG.mem_closedBallFinset_iff.mpr hby₂.le⟩
  have hz₂_Bx : z₂ ∈ G.closedBallFinset x 2 :=
    hG.mem_closedBallFinset_iff.mpr (by rw [SimpleGraph.dist_comm]; exact hz₂x.le)
  have hnreach : ¬ (s.T₂ ⊔ starTwo G x).Reachable y₂ z₂ := fun hr ↦
    Set.disjoint_left.mp hdisj (hsup.2 y₂ hy₂_S₂ z₂ hr) hz₂_Bx
  let T₂' := (s.T₂ ⊔ starTwo G x) ⊔ edge y₂ z₂
  have hedge_le : edge y₂ z₂ ≤ G := fun u v huv ↦ by
    rw [edge_adj] at huv
    rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hyz_adj; exact hyz_adj.symm]
  have hT₂'_ball : ∀ a ∈ insert x s.A, ∀ u ∈ G.closedBallFinset a 2,
      T₂'.Reachable a u ∧ T₂'.dist a u ≤ 2 := fun a ha u hu ↦ by
    rcases Finset.mem_insert.mp ha with rfl | haA
    · obtain ⟨hr, hd⟩ := hst_ball u hu
      exact ⟨hr.mono (le_sup_right.trans le_sup_left),
        (hr.dist_anti (le_sup_right.trans le_sup_left)).trans hd⟩
    · obtain ⟨hr, hd⟩ := s.hT₂_ball a haA u hu
      exact ⟨hr.mono (le_sup_left.trans le_sup_left),
        (hr.dist_anti (le_sup_left.trans le_sup_left)).trans hd⟩
  have hbx_T₂' : T₂'.Reachable b x ∧ T₂'.dist b x ≤ 5 := by
    have h1 := hT₂'_ball b (Finset.mem_insert_of_mem hbA) y₂
      (hG.mem_closedBallFinset_iff.mpr hby₂.le)
    have h2 : T₂'.Adj y₂ z₂ := Or.inr ((edge_adj y₂ z₂ y₂ z₂).mpr ⟨Or.inl ⟨rfl, rfl⟩, hyz_adj.ne⟩)
    have h3 := hT₂'_ball x (Finset.mem_insert_self _ _) z₂ hz₂_Bx
    obtain ⟨w1, hw1⟩ := h1.1.exists_walk_length_eq_dist
    obtain ⟨w3, hw3⟩ := h3.1.symm.exists_walk_length_eq_dist
    have hd : T₂'.dist b x ≤ (w1.append (.cons h2 w3)).length := dist_le _
    rw [Walk.length_append, Walk.length_cons, hw1, hw3,
      SimpleGraph.dist_comm (u := z₂) (v := x)] at hd
    exact ⟨h1.1.trans (h2.reachable.trans h3.1.symm), by omega⟩
  refine ⟨{
    A := insert x s.A, T₂ := T₂', hv₁ := Finset.mem_insert_of_mem s.hv₁
    hpack := fun a₁ ha₁ a₂ ha₂ hne ↦ by
      rcases Finset.mem_insert.mp ha₁ with rfl | ha₁' <;>
        rcases Finset.mem_insert.mp ha₂ with rfl | ha₂' <;>
        first | exact absurd rfl hne | (rw [SimpleGraph.dist_comm]; exact hx_dist _ ha₂') |
          exact hx_dist _ ha₁' | exact s.hpack _ ha₁' _ ha₂' hne
    hT₂_le := sup_le (sup_le s.hT₂_le hst_le) hedge_le
    hT₂_acyc := hsup.1.sup_edge_of_not_reachable hnreach
    hT₂_supp := fun u v huv ↦ by
      rcases huv with (h | h) | h
      · obtain ⟨⟨a, ha, hua⟩, ⟨c, hc, hvc⟩⟩ := s.hT₂_supp u v h
        exact ⟨⟨a, Finset.mem_insert_of_mem ha, hua⟩, ⟨c, Finset.mem_insert_of_mem hc, hvc⟩⟩
      · obtain ⟨hux, hvx⟩ := hst_supp u v h
        exact ⟨⟨x, Finset.mem_insert_self _ _, hux⟩, ⟨x, Finset.mem_insert_self _ _, hvx⟩⟩
      · rw [edge_adj] at h; rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨b, Finset.mem_insert_of_mem hbA, hG.mem_closedBallFinset_iff.mpr hby₂.le⟩,
            ⟨x, Finset.mem_insert_self _ _, hz₂_Bx⟩⟩
        · exact ⟨⟨x, Finset.mem_insert_self _ _, hz₂_Bx⟩,
            ⟨b, Finset.mem_insert_of_mem hbA, hG.mem_closedBallFinset_iff.mpr hby₂.le⟩⟩
    hT₂_ball := hT₂'_ball
    hT₂_connA := fun a ha ↦ by
      rcases Finset.mem_insert.mp ha with haeq | haA
      · rw [haeq]; exact (s.hT₂_connA b hbA).mono (le_sup_left.trans le_sup_left) |>.trans hbx_T₂'.1
      · exact (s.hT₂_connA a haA).mono (le_sup_left.trans le_sup_left)
    hH_conn := (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨v₁, Finset.mem_coe.mpr (Finset.mem_insert_of_mem s.hv₁)⟩, fun ⟨a, ha⟩ ↦ by
        let f : (distPower s.T₂ 5).induce (s.A : Set V) →g
            (distPower T₂' 5).induce ((insert x s.A : Finset V) : Set V) :=
          { toFun := fun z ↦ ⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem z.2)⟩
            map_rel' := fun {u₁ u₂} hu ↦ ⟨hu.1, hu.2.1.mono (le_sup_left.trans le_sup_left),
              (hu.2.1.dist_anti (le_sup_left.trans le_sup_left)).trans hu.2.2⟩ }
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with haeq | haA
        · refine (s.hH_conn ⟨v₁, s.hv₁⟩ ⟨b, hbA⟩).map f |>.trans (Adj.reachable ?_)
          exact ⟨fun h ↦ hx_nmem (haeq ▸ (by simpa [f] using h : b = a) ▸ hbA),
            haeq ▸ hbx_T₂'.1, haeq ▸ hbx_T₂'.2⟩
        · exact (s.hH_conn ⟨v₁, s.hv₁⟩ ⟨a, haA⟩).map f⟩ },
    Finset.card_insert_of_notMem hx_nmem⟩

private lemma exists_maximal_packingState {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (v₁ : V) :
    ∃ s : PackingState G v₁, ∀ w : V, ∃ a ∈ s.A, G.dist a w ≤ 4 := by
  classical
  have hrec : ∀ m : ℕ, ∀ s : PackingState G v₁, Fintype.card V - s.A.card = m →
      ∃ s' : PackingState G v₁, ∀ w : V, ∃ a ∈ s'.A, G.dist a w ≤ 4 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro s hm; by_cases hcov : ∀ w : V, ∃ a ∈ s.A, G.dist a w ≤ 4
      · exact ⟨s, hcov⟩
      · push Not at hcov; obtain ⟨w, hw⟩ := hcov
        obtain ⟨s', hcard⟩ := packingState_step hG s hw
        have hle := Finset.card_le_univ s'.A
        exact ih (Fintype.card V - s'.A.card) (by omega) s' rfl
  obtain ⟨hst_le, hst_acyc, hst_supp, hst_ball⟩ := starTwo_spec (G := G) v₁
  let s₀ : PackingState G v₁ :=
    { A := {v₁}, T₂ := starTwo G v₁, hv₁ := Finset.mem_singleton_self v₁
      hpack := fun a ha b hb hab ↦ by
        simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
      hT₂_le := hst_le, hT₂_acyc := hst_acyc
      hT₂_supp := fun x y h ↦ let ⟨hx, hy⟩ := hst_supp x y h
        ⟨⟨v₁, Finset.mem_singleton_self _, hx⟩, ⟨v₁, Finset.mem_singleton_self _, hy⟩⟩
      hT₂_ball := fun a ha u hu ↦ by rw [Finset.mem_singleton] at ha; subst ha; exact hst_ball u hu
      hT₂_connA := fun a ha ↦ by rw [Finset.mem_singleton] at ha; subst ha; exact .rfl
      hH_conn := (connected_iff_exists_forall_reachable _).mpr
        ⟨⟨v₁, Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩, fun ⟨a, ha⟩ ↦ by
          have heq : a = v₁ := Finset.mem_singleton.mp (Finset.mem_coe.mp ha)
          subst heq; exact .rfl⟩ }
  exact hrec (Fintype.card V - s₀.A.card) s₀ rfl

private lemma exists_order_dist_le_index {A : Type*} [Fintype A] {H : SimpleGraph A}
    (hH : H.Connected) (v₁ : A) :
    ∃ e : Fin (Fintype.card A) ≃ A,
      e ⟨0, Fintype.card_pos_iff.mpr ⟨v₁⟩⟩ = v₁ ∧
      ∀ i : Fin (Fintype.card A), H.dist v₁ (e i) ≤ i.val := by
  classical
  have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨v₁⟩
  let idx := Fintype.equivFin A
  let key : A → ℕ ×ₗ ℕ := fun a ↦ toLex (H.dist v₁ a, if a = v₁ then 0 else (idx a).val + 1)
  have hkey_inj : Function.Injective key := fun a b hab ↦ by
    have h2 : (if a = v₁ then 0 else (idx a).val + 1) =
        if b = v₁ then 0 else (idx b).val + 1 := congrArg (fun p ↦ (ofLex p).2) hab
    by_cases ha : a = v₁ <;> by_cases hb : b = v₁
    · exact ha.trans hb.symm
    · simp [ha, hb] at h2
    · simp [ha, hb] at h2
    · simp only [ha, hb, ↓reduceIte] at h2; exact idx.injective (Fin.ext (by omega))
  let _ : LinearOrder A := LinearOrder.lift' key hkey_inj
  let e₀ := (Finset.univ : Finset A).orderIsoOfFin Finset.card_univ
  let e : Fin (Fintype.card A) ≃o A :=
    { toFun := fun i ↦ (e₀ i).1, invFun := fun a ↦ e₀.symm ⟨a, Finset.mem_univ a⟩
      left_inv := fun i ↦ by simp, right_inv := fun a ↦ by simp
      map_rel_iff' := fun {i j} ↦ e₀.map_rel_iff }
  have hv₁_min : ∀ a : A, v₁ ≤ a := fun a ↦ by
    change key v₁ ≤ key a
    rcases Nat.eq_zero_or_pos (H.dist v₁ a) with ha0 | hapos
    · by_cases hav : a = v₁
      · subst hav; exact le_rfl
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨by simp [ha0], by simp [hav]⟩)
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by simp [hapos]))
  have he0 : e ⟨0, hpos⟩ = v₁ := by
    have hle1 : v₁ ≤ e ⟨0, hpos⟩ := hv₁_min _
    have hle2 : e ⟨0, hpos⟩ ≤ v₁ := by
      rw [← e.apply_symm_apply v₁]
      exact e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    exact le_antisymm hle2 hle1
  refine ⟨e.toEquiv, he0, fun i ↦ ?_⟩
  set d := H.dist v₁ (e i)
  by_cases hd0 : d = 0
  · change d ≤ i.val; rw [hd0]; exact Nat.zero_le _
  · obtain ⟨p, _, hp_len⟩ := hH.exists_path_of_dist v₁ (e i)
    have hlt_map : ∀ r : Fin d, e.symm (p.getVert r.val) < i := fun r ↦ by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      have hdr : H.dist v₁ (p.getVert r.val) = r.val := by
        simpa using dist_getVert_eq_sub_of_length_eq_dist hH p hp_len (Nat.zero_le r.val)
          (by dsimp only [d] at *; omega)
      change key (p.getVert r.val) < key (e i)
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by dsimp only [d] at *; omega))
    let f : Fin d → Fin i.val := fun r ↦ ⟨(e.symm (p.getVert r.val)).val, hlt_map r⟩
    have hf_inj : Function.Injective f := fun r₁ r₂ hr ↦ by
      have hp_eq := e.symm.injective (Fin.ext (Fin.mk.inj hr))
      have hd1 : H.dist v₁ (p.getVert r₁.val) = r₁.val := by
        simpa using dist_getVert_eq_sub_of_length_eq_dist hH p hp_len (Nat.zero_le r₁.val)
          (by dsimp only [d] at *; omega)
      have hd2 : H.dist v₁ (p.getVert r₂.val) = r₂.val := by
        simpa using dist_getVert_eq_sub_of_length_eq_dist hH p hp_len (Nat.zero_le r₂.val)
          (by dsimp only [d] at *; omega)
      rw [hp_eq] at hd1; exact Fin.ext (by omega)
    simpa [d] using Fintype.card_le_of_injective f hf_inj

private lemma sum_weighted_dist_v₁_le {A : Type*} [Fintype A] {H : SimpleGraph A}
    (hH : H.Connected) (v₁ : A) {cA : A → ℝ} (hc_nonneg : ∀ a : A, 0 ≤ cA a)
    {mNat NNat εΔNat nNat : ℕ} (hm8 : 8 ≤ mNat) (hN_cast : (NNat : ℝ) = nNat - εΔNat + mNat)
    (hcA_sum : ∑ a : A, cA a = nNat) (hc_v₁ : (εΔNat : ℝ) ≤ cA v₁)
    (hc_ge_min : ∀ a : A, (mNat : ℝ) ≤ cA a) :
    ∑ b : A, cA b * (H.dist v₁ b : ℝ) ≤ (NNat : ℝ) * ((NNat : ℝ) - 1) / (2 * (mNat : ℝ)) := by
  classical
  set k := Fintype.card A; have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨v₁⟩
  have hm_pos : (0 : ℝ) < (mNat : ℝ) := by exact_mod_cast (by omega : 0 < mNat)
  by_cases hk_eq1 : k = 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hk_eq1.le
    have h0 : ∑ b : A, cA b * (H.dist v₁ b : ℝ) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by obtain rfl := Subsingleton.elim b v₁; simp
    rw [h0]
    have htot : cA v₁ = (nNat : ℝ) := by
      rw [← hcA_sum]
      exact (Finset.sum_eq_single v₁ (fun b _ hb ↦ absurd (Subsingleton.elim b v₁) hb)
        (fun h ↦ absurd (Finset.mem_univ v₁) h)).symm
    have hNm : (mNat : ℝ) ≤ (NNat : ℝ) := by linarith [hc_ge_min v₁, hc_v₁]
    have hm8r : (8 : ℝ) ≤ (mNat : ℝ) := by exact_mod_cast hm8
    have hN1 : (0 : ℝ) ≤ (NNat : ℝ) - 1 := by linarith
    positivity
  · have hk2 : 2 ≤ k := by omega
    let z0 : Fin k := ⟨0, hk1⟩; obtain ⟨e, he0, he_dist⟩ := exists_order_dist_le_index hH v₁
    have he0_zero : H.dist v₁ (e z0) = 0 := by rw [he0, SimpleGraph.dist_self]
    have hsum_erase : ∑ b : A, cA b * (H.dist v₁ b : ℝ) =
        ∑ i ∈ Finset.univ.erase z0, cA (e i) * (H.dist v₁ (e i) : ℝ) := by
      rw [← Fintype.sum_equiv e (fun i ↦ cA (e i) * (H.dist v₁ (e i) : ℝ))
        (fun b ↦ cA b * (H.dist v₁ b : ℝ)) (fun _ ↦ rfl),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ cA (e i) * (H.dist v₁ (e i) : ℝ))
        (Finset.mem_univ z0), he0_zero, Nat.cast_zero, mul_zero, zero_add]
    have hbound_idx : ∑ b : A, cA b * (H.dist v₁ b : ℝ) ≤
        ∑ i ∈ Finset.univ.erase z0, cA (e i) * (i.val : ℝ) := by
      rw [hsum_erase]; exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (he_dist i)) (hc_nonneg (e i))
    have hsum_i : ∑ i ∈ Finset.univ.erase z0, (i.val : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have heq1 : ∑ i ∈ Finset.univ.erase z0, (i.val : ℝ) = ∑ i : Fin k, (i.val : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ (i.val : ℝ)) (Finset.mem_univ z0)]
        simp [z0]
      have hcast : ((2 * ∑ i ∈ Finset.range k, i : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two k)
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at hcast
      simp only [Nat.cast_ofNat] at hcast
      rw [heq1, Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ)) k]; linarith
    have hsum_rest_ub : ∑ i ∈ Finset.univ.erase z0, cA (e i) ≤ (NNat : ℝ) - (mNat : ℝ) := by
      have htot : ∑ i ∈ Finset.univ.erase z0, cA (e i) = (nNat : ℝ) - cA v₁ := by
        have h1 : ∑ i : Fin k, cA (e i) = (nNat : ℝ) := by
          rw [Fintype.sum_equiv e (fun i ↦ cA (e i)) cA (fun _ ↦ rfl), hcA_sum]
        rw [← Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ cA (e i)) (Finset.mem_univ z0),
          he0] at h1
        linarith
      rw [htot, hN_cast]; linarith
    have hcard_erase : ((Finset.univ.erase z0).card : ℝ) = (k : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hk1, Nat.cast_one]
    have hmk_le_N : (mNat : ℝ) * (k : ℝ) ≤ (NNat : ℝ) := by
      have hlb : ((k : ℝ) - 1) * (mNat : ℝ) ≤ ∑ i ∈ Finset.univ.erase z0, cA (e i) := by
        calc ((k : ℝ) - 1) * (mNat : ℝ)
            = ∑ _i ∈ Finset.univ.erase z0, (mNat : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
          _ ≤ ∑ i ∈ Finset.univ.erase z0, cA (e i) := Finset.sum_le_sum fun i _ ↦ hc_ge_min (e i)
      linarith
    have hstep_excess : ∑ i ∈ Finset.univ.erase z0, (cA (e i) - (mNat : ℝ)) * (i.val : ℝ) ≤
        ((k : ℝ) - 1) * ((NNat : ℝ) - (k : ℝ) * (mNat : ℝ)) := by
      have h1 : ∑ i ∈ Finset.univ.erase z0, (cA (e i) - (mNat : ℝ)) * (i.val : ℝ) ≤
          ∑ i ∈ Finset.univ.erase z0, (cA (e i) - (mNat : ℝ)) * ((k : ℝ) - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle_k1 : (i.val : ℝ) ≤ (k : ℝ) - 1 := by
          have hcast : (i.val : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_sub_one_of_lt i.isLt
          rwa [Nat.cast_sub hk1, Nat.cast_one] at hcast
        exact mul_le_mul_of_nonneg_left hle_k1 (sub_nonneg.mpr (hc_ge_min (e i)))
      have h2 : ∑ i ∈ Finset.univ.erase z0, (cA (e i) - (mNat : ℝ)) * ((k : ℝ) - 1) =
          ((k : ℝ) - 1) * ∑ i ∈ Finset.univ.erase z0, (cA (e i) - (mNat : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h3 : ∑ i ∈ Finset.univ.erase z0, (cA (e i) - (mNat : ℝ)) ≤
          (NNat : ℝ) - (k : ℝ) * (mNat : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase]; linarith
      have hk1_nonneg : 0 ≤ (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left h3 hk1_nonneg))
    have hsplit_main : ∑ i ∈ Finset.univ.erase z0, cA (e i) * (i.val : ℝ) =
        (mNat : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) / 2) +
        ∑ i ∈ Finset.univ.erase z0, (cA (e i) - (mNat : ℝ)) * (i.val : ℝ) := by
      have hcongr : ∀ i ∈ Finset.univ.erase z0, cA (e i) * (i.val : ℝ) =
          (mNat : ℝ) * (i.val : ℝ) + (cA (e i) - (mNat : ℝ)) * (i.val : ℝ) := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_i]
    have hquad : (mNat : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) / 2) +
        ((k : ℝ) - 1) * ((NNat : ℝ) - (k : ℝ) * (mNat : ℝ)) ≤
        (NNat : ℝ) * ((NNat : ℝ) - (mNat : ℝ)) / (2 * (mNat : ℝ)) := by
      have hgap : (NNat : ℝ) * ((NNat : ℝ) - (mNat : ℝ)) / (2 * (mNat : ℝ)) -
          ((mNat : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) / 2) +
            ((k : ℝ) - 1) * ((NNat : ℝ) - (k : ℝ) * (mNat : ℝ))) =
          ((NNat : ℝ) - (mNat : ℝ) * (k : ℝ)) * ((NNat : ℝ) - (mNat : ℝ) * (k : ℝ) + (mNat : ℝ)) /
            (2 * (mNat : ℝ)) := by field_simp [hm_pos.ne']; ring
      have h1 : 0 ≤ (NNat : ℝ) - (mNat : ℝ) * (k : ℝ) := sub_nonneg.mpr hmk_le_N
      have h2 : 0 ≤ (NNat : ℝ) - (mNat : ℝ) * (k : ℝ) + (mNat : ℝ) := by linarith
      linarith [show 0 ≤ ((NNat : ℝ) - (mNat : ℝ) * (k : ℝ)) *
        ((NNat : ℝ) - (mNat : ℝ) * (k : ℝ) + (mNat : ℝ)) / (2 * (mNat : ℝ)) by positivity]
    have hm1 : (1 : ℝ) ≤ (mNat : ℝ) := by exact_mod_cast (by omega : 1 ≤ mNat)
    have hfinal : (NNat : ℝ) * ((NNat : ℝ) - (mNat : ℝ)) / (2 * (mNat : ℝ)) ≤
        (NNat : ℝ) * ((NNat : ℝ) - 1) / (2 * (mNat : ℝ)) := by gcongr
    linarith

private lemma weightedMeanDist_ceil_le {A : Type*} [Fintype A] {H : SimpleGraph A}
    (hH : H.Connected) {c' : A → ℝ} {mNat NNat : ℕ} (hm8 : 8 ≤ mNat) (hmN : mNat ≤ NNat)
    (hc'_ge : ∀ a : A, (mNat : ℝ) ≤ c' a) (hc'_sum : ∑ a : A, c' a = NNat) :
    H.weightedMeanDist c' ≤ ((NNat : ℝ) + (mNat : ℝ)) / (3 * (mNat : ℝ)) := by
  set CNat : ℕ := ((NNat + mNat - 1) / mNat) * mNat
  have hN_le_C : NNat ≤ CNat := by
    have hdiv := Nat.div_add_mod (NNat + mNat - 1) mNat
    have hmod : (NNat + mNat - 1) % mNat ≤ mNat - 1 :=
      Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
    have hmul : mNat * ((NNat + mNat - 1) / mNat) = CNat := Nat.mul_comm _ _
    omega
  have hC_le_Nm : CNat ≤ NNat + mNat - 1 := Nat.div_mul_le_self (NNat + mNat - 1) mNat
  have hm_pos : (0 : ℝ) < (mNat : ℝ) := by exact_mod_cast (by omega : 0 < mNat)
  refine (hH.weightedMeanDist_le (k := mNat) (N := CNat) (by omega)
    (lt_of_lt_of_le (by omega) hN_le_C) (dvd_mul_left mNat _) hc'_ge
    (by rw [hc'_sum]; exact_mod_cast hN_le_C)).trans ?_
  rcases eq_or_lt_of_le (hmN.trans hN_le_C) with hEq | hlt
  · rw [← hEq, sub_self, zero_div, zero_mul]; positivity
  · have hC1_pos : (0 : ℝ) < (CNat : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (CNat : ℝ) := by exact_mod_cast (by omega : 2 ≤ CNat)
      linarith
    have hC_r_le : (CNat : ℝ) + 1 ≤ (NNat : ℝ) + (mNat : ℝ) := by
      exact_mod_cast (by omega : CNat + 1 ≤ NNat + mNat)
    have hm1 : (1 : ℝ) ≤ (mNat : ℝ) := by exact_mod_cast (by omega : 1 ≤ mNat)
    have hsq : ((CNat : ℝ) - (mNat : ℝ)) * ((CNat : ℝ) + (mNat : ℝ)) ≤
        ((CNat : ℝ) - 1) * ((CNat : ℝ) + 1) := by nlinarith
    have hstep1 : ((CNat : ℝ) - (mNat : ℝ)) / ((CNat : ℝ) - 1) *
        (((CNat : ℝ) + (mNat : ℝ)) / (3 * (mNat : ℝ))) ≤
        ((CNat : ℝ) + 1) / (3 * (mNat : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hC1_pos (by positivity)) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 3 * (mNat : ℝ))]
    exact hstep1.trans (by gcongr)

/-- **Upper bound on mean distance for $C_4$-free graphs**: any connected $C_4$-free finite
simple graph `G` on `n` vertices with minimum degree `δ ≥ 3` and maximum degree `Δ` satisfies
`G.meanDist ≤ (5 / 3) * (N * (N - 1) / (n * (n - 1))) * ((n + 2 * ε_Δ) / ε_δ) + 8`, where
`ε_d = epsDeg δ d` and `N = n - ε_Δ + ε_δ`. -/
theorem theo3_c4Free_meanDist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hfree : (cycleGraph 4).Free G)
    (hδ : 3 ≤ G.minDegree) :
    let n : ℝ := Fintype.card V
    let εδ : ℝ := epsDeg G.minDegree G.minDegree
    let εΔ : ℝ := epsDeg G.minDegree G.maxDegree
    let N : ℝ := n - εΔ + εδ
    G.meanDist ≤
      (5 / 3 : ℝ) * (N * (N - 1) / (n * (n - 1))) * ((n + 2 * εΔ) / εδ) + 8 := by
  classical
  have := hG.nonempty
  obtain ⟨v₁, hv₁_deg⟩ := G.exists_maximal_degree_vertex
  obtain ⟨s, hcov⟩ := exists_maximal_packingState hG v₁
  let S₂ : Set V := {u : V | ∃ a ∈ s.A, u ∈ G.closedBallFinset a 2}
  let L₃ : Set V := {u : V | u ∉ S₂ ∧ ∃ a ∈ s.A, G.dist a u = 3}
  let L₄ : Set V := {u : V | u ∉ S₂ ∧ u ∉ L₃}
  have hp₃_ex : ∀ u ∈ L₃, ∃ w ∈ S₂, G.Adj u w := fun u ⟨_, a, haA, hau⟩ ↦ by
    obtain ⟨q, _, hq_len⟩ := hG.exists_path_of_dist a u
    have hdw : G.dist a (q.getVert 2) = 2 := by
      simpa using dist_getVert_eq_sub_of_length_eq_dist hG q hq_len (Nat.zero_le 2) (by omega)
    have hadj : G.Adj (q.getVert 2) u := by
      have h := q.adj_getVert_succ (by omega : 2 < q.length)
      rwa [show 2 + 1 = q.length by omega, q.getVert_length] at h
    exact ⟨q.getVert 2, ⟨a, haA, hG.mem_closedBallFinset_iff.mpr hdw.le⟩, hadj.symm⟩
  have hp₄_ex : ∀ u ∈ L₄, ∃ w ∈ L₃, G.Adj u w := fun u ⟨huS₂, huL₃⟩ ↦ by
    obtain ⟨a, haA, hau4⟩ := hcov u
    have hau_gt2 : 2 < G.dist a u := by
      by_contra! hle; exact huS₂ ⟨a, haA, hG.mem_closedBallFinset_iff.mpr hle⟩
    have hau_ne3 : G.dist a u ≠ 3 := fun h3 ↦ huL₃ ⟨huS₂, a, haA, h3⟩
    have hau4_eq : G.dist a u = 4 := by omega
    obtain ⟨q, _, hq_len⟩ := hG.exists_path_of_dist a u
    have hdw : G.dist a (q.getVert 3) = 3 := by
      simpa using dist_getVert_eq_sub_of_length_eq_dist hG q hq_len (Nat.zero_le 3) (by omega)
    have hadj : G.Adj (q.getVert 3) u := by
      have h := q.adj_getVert_succ (by omega : 3 < q.length)
      rwa [show 3 + 1 = q.length by omega, q.getVert_length] at h
    have hw_nS₂ : q.getVert 3 ∉ S₂ := by
      rintro ⟨a', ha'A, hwa'⟩; rw [hG.mem_closedBallFinset_iff] at hwa'
      have htri := hG.dist_triangle (u := a') (v := q.getVert 3) (w := u)
      have hwu : G.dist (q.getVert 3) u = 1 := dist_eq_one_iff_adj.mpr hadj
      by_cases hle2 : G.dist a' u ≤ 2
      · exact huS₂ ⟨a', ha'A, hG.mem_closedBallFinset_iff.mpr hle2⟩
      · exact huL₃ ⟨huS₂, a', ha'A, by omega⟩
    exact ⟨q.getVert 3, ⟨hw_nS₂, a, haA, hdw⟩, hadj.symm⟩
  let p₃ : V → V := fun u ↦ if h : u ∈ L₃ then Classical.choose (hp₃_ex u h) else u
  let p₄ : V → V := fun u ↦ if h : u ∈ L₄ then Classical.choose (hp₄_ex u h) else u
  have hp₃_spec : ∀ {u}, u ∈ L₃ → p₃ u ∈ S₂ ∧ G.Adj u (p₃ u) := fun {u} h ↦ by
    simpa [p₃, h] using Classical.choose_spec (hp₃_ex u h)
  have hp₄_spec : ∀ {u}, u ∈ L₄ → p₄ u ∈ L₃ ∧ G.Adj u (p₄ u) := fun {u} h ↦ by
    simpa [p₄, h] using Classical.choose_spec (hp₄_ex u h)
  let T₃ : SimpleGraph V :=
    { Adj := fun x y ↦ s.T₂.Adj x y ∨ (x ∈ L₃ ∧ y = p₃ x) ∨ (y ∈ L₃ ∧ x = p₃ y)
      symm := ⟨fun _ _ h ↦ by
        rcases h with h1 | h2 | h3 <;>
          [exact Or.inl h1.symm; exact Or.inr (Or.inr h2); exact Or.inr (Or.inl h3)]⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with h1 | ⟨hx, hEq⟩ | ⟨hx, hEq⟩ <;>
          first | exact (s.hT₂_le h1).ne rfl | exact (hp₃_spec hx).2.ne hEq⟩ }
  let T : SimpleGraph V :=
    { Adj := fun x y ↦ T₃.Adj x y ∨ (x ∈ L₄ ∧ y = p₄ x) ∨ (y ∈ L₄ ∧ x = p₄ y)
      symm := ⟨fun _ _ h ↦ by
        rcases h with h1 | h2 | h3 <;>
          [exact Or.inl h1.symm; exact Or.inr (Or.inr h2); exact Or.inr (Or.inl h3)]⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with h1 | ⟨hx, hEq⟩ | ⟨hx, hEq⟩ <;>
          first | exact T₃.ne_of_adj h1 rfl | exact (hp₄_spec hx).2.ne hEq⟩ }
  have hT₃_le : T₃ ≤ G := fun _ _ h ↦ h.elim (fun h ↦ s.hT₂_le h)
    (fun h ↦ h.elim (fun ⟨hx, heq⟩ ↦ heq ▸ (hp₃_spec hx).2)
      fun ⟨hy, heq⟩ ↦ heq ▸ (hp₃_spec hy).2.symm)
  have hT_le : T ≤ G := fun _ _ h ↦ h.elim (fun h ↦ hT₃_le h)
    (fun h ↦ h.elim (fun ⟨hx, heq⟩ ↦ heq ▸ (hp₄_spec hx).2)
      fun ⟨hy, heq⟩ ↦ heq ▸ (hp₄_spec hy).2.symm)
  have hT₂_le_T : s.T₂ ≤ T := fun _ _ h ↦ Or.inl (Or.inl h)
  have hT₃_acyc : T₃.IsAcyclic := by
    refine isAcyclic_of_unique_adj s.hT₂_acyc fun u v huv hnot ↦ ?_
    rcases huv with h1 | ⟨hu, _⟩ | ⟨hv, _⟩
    · exact absurd h1 hnot
    · left; refine ⟨p₃ u, fun w hw ↦ ?_⟩
      rcases hw with h2 | ⟨_, rfl⟩ | ⟨hw, hup⟩ <;>
        first | exact absurd (s.hT₂_supp u w h2).1 hu.1 | rfl |
          exact absurd (hup ▸ (hp₃_spec hw).1) hu.1
    · right; refine ⟨p₃ v, fun w hw ↦ ?_⟩
      rcases hw with h2 | ⟨_, rfl⟩ | ⟨hw, hvp⟩ <;>
        first | exact absurd (s.hT₂_supp v w h2).1 hv.1 | rfl |
          exact absurd (hvp ▸ (hp₃_spec hw).1) hv.1
  have hT_acyc : T.IsAcyclic := by
    refine isAcyclic_of_unique_adj hT₃_acyc fun u v huv hnot ↦ ?_
    rcases huv with h1 | ⟨hu, _⟩ | ⟨hv, _⟩
    · exact absurd h1 hnot
    · left; refine ⟨p₄ u, fun w hw ↦ ?_⟩
      rcases hw with (h2' | ⟨hu3, _⟩ | ⟨hw3, rfl⟩) | ⟨_, rfl⟩ | ⟨hw, hup⟩ <;>
        first | exact absurd (s.hT₂_supp u w h2').1 hu.1 | exact absurd hu3 hu.2 |
          exact absurd (hp₃_spec hw3).1 hu.1 | rfl | exact absurd (hup ▸ (hp₄_spec hw).1) hu.2
    · right; refine ⟨p₄ v, fun w hw ↦ ?_⟩
      rcases hw with (h2' | ⟨hv3, _⟩ | ⟨hw3, rfl⟩) | ⟨_, rfl⟩ | ⟨hw, hvp⟩ <;>
        first | exact absurd (s.hT₂_supp v w h2').1 hv.1 | exact absurd hv3 hv.2 |
          exact absurd (hp₃_spec hw3).1 hv.1 | rfl | exact absurd (hvp ▸ (hp₄_spec hw).1) hv.2
  have hT_dist4 : ∀ u : V, ∃ a ∈ s.A, T.Reachable a u ∧ T.dist a u ≤ 4 := fun u ↦ by
    by_cases huS₂ : u ∈ S₂
    · obtain ⟨a, haA, hua⟩ := huS₂; obtain ⟨hr, hd⟩ := s.hT₂_ball a haA u hua
      exact ⟨a, haA, hr.mono hT₂_le_T, (hr.dist_anti hT₂_le_T).trans (hd.trans (by norm_num))⟩
    · by_cases huL₃ : u ∈ L₃
      · obtain ⟨⟨a, haA, hwa⟩, _⟩ := hp₃_spec huL₃
        obtain ⟨hr, hd⟩ := s.hT₂_ball a haA (p₃ u) hwa
        have hadj : T.Adj (p₃ u) u := Or.inl (Or.inr (Or.inr ⟨huL₃, rfl⟩))
        have htri := (hr.mono hT₂_le_T).dist_triangle_left u
        rw [dist_eq_one_iff_adj.mpr hadj] at htri
        have hdw := (hr.dist_anti hT₂_le_T).trans hd
        exact ⟨a, haA, (hr.mono hT₂_le_T).trans hadj.reachable, by omega⟩
      · have huL₄ : u ∈ L₄ := ⟨huS₂, huL₃⟩
        obtain ⟨hwL₃, _⟩ := hp₄_spec huL₄; obtain ⟨⟨a, haA, hya⟩, _⟩ := hp₃_spec hwL₃
        obtain ⟨hr, hd⟩ := s.hT₂_ball a haA (p₃ (p₄ u)) hya
        have hadj1 : T.Adj (p₃ (p₄ u)) (p₄ u) := Or.inl (Or.inr (Or.inr ⟨hwL₃, rfl⟩))
        have hadj2 : T.Adj (p₄ u) u := Or.inr (Or.inr ⟨huL₄, rfl⟩)
        have hray := hr.mono hT₂_le_T; have hraw := hray.trans hadj1.reachable
        have htri1 := hray.dist_triangle_left (p₄ u); have htri2 := hraw.dist_triangle_left u
        rw [dist_eq_one_iff_adj.mpr hadj1] at htri1; rw [dist_eq_one_iff_adj.mpr hadj2] at htri2
        have hdy := (hr.dist_anti hT₂_le_T).trans hd
        exact ⟨a, haA, hraw.trans hadj2.reachable, by omega⟩
  have hT_conn : T.Connected := (connected_iff_exists_forall_reachable _).mpr
    ⟨v₁, fun u ↦ let ⟨a, haA, hrau, _⟩ := hT_dist4 u
      ((s.hT₂_connA a haA).mono hT₂_le_T).trans hrau⟩
  have hAne : s.A.Nonempty := ⟨v₁, s.hv₁⟩
  let uA : V → V := fun u ↦ (Finset.exists_min_image s.A (fun a ↦ T.dist u a) hAne).choose
  have huA_mem : ∀ u : V, uA u ∈ s.A := fun u ↦
    (Finset.exists_min_image s.A (fun a ↦ T.dist u a) hAne).choose_spec.1
  have huA_min : ∀ u : V, ∀ a ∈ s.A, T.dist u (uA u) ≤ T.dist u a := fun u a ha ↦
    (Finset.exists_min_image s.A (fun a ↦ T.dist u a) hAne).choose_spec.2 a ha
  have huA_le4 : ∀ u : V, T.dist u (uA u) ≤ 4 := fun u ↦ by
    obtain ⟨a, haA, _, hd⟩ := hT_dist4 u; rw [SimpleGraph.dist_comm] at hd
    exact (huA_min u a haA).trans hd
  have huA_ball : ∀ a ∈ s.A, ∀ u ∈ G.closedBallFinset a 2, uA u = a := fun a haA u hua ↦ by
    by_contra hne
    have h1 : T.dist u a ≤ 2 := by
      rw [SimpleGraph.dist_comm]
      exact ((s.hT₂_ball a haA u hua).1.dist_anti hT₂_le_T).trans (s.hT₂_ball a haA u hua).2
    have h5 : 5 ≤ G.dist a (uA u) := s.hpack a haA (uA u) (huA_mem u) (Ne.symm hne)
    have htriG := hG.dist_triangle (u := a) (v := u) (w := uA u)
    have hau2 : G.dist a u ≤ 2 := hG.mem_closedBallFinset_iff.mp hua
    have h3T : 3 ≤ T.dist u (uA u) :=
      (by omega : 3 ≤ G.dist u (uA u)).trans ((hT_conn u (uA u)).dist_anti hT_le)
    have hmin := huA_min u a haA; omega
  let c : V → ℝ := fun a ↦ ((Finset.univ.filter fun u : V ↦ uA u = a).card : ℝ)
  have hc_nonneg : ∀ a : V, 0 ≤ c a := fun _ ↦ Nat.cast_nonneg _
  have hc_sum : ∑ a : V, c a = (Fintype.card V : ℝ) := by
    have hnat : ∑ a : V, (Finset.univ.filter fun u : V ↦ uA u = a).card = Fintype.card V := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := uA) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _).symm
    have hcast : (∑ a : V, c a) =
        ((∑ a : V, (Finset.univ.filter fun u : V ↦ uA u = a).card : ℕ) : ℝ) := by simp [c]
    rw [hcast, hnat]
  have hc_zero_outside : ∀ a : V, a ∉ s.A → c a = 0 := fun a ha ↦ by
    have hempty : (Finset.univ.filter fun u : V ↦ uA u = a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun u _ heq ↦ ha (heq ▸ huA_mem u)
    simp [c, hempty]
  have hc_ge_ball : ∀ a ∈ s.A, ((G.closedBallFinset a 2).card : ℝ) ≤ c a := fun a ha ↦ by
    dsimp only [c]; exact_mod_cast Finset.card_le_card (fun u hu ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, huA_ball a ha u hu⟩ :
      G.closedBallFinset a 2 ⊆ Finset.univ.filter fun u : V ↦ uA u = a)
  have hc_v₁ : (epsDeg G.minDegree G.maxDegree : ℝ) ≤ c v₁ :=
    (Nat.cast_le.mpr (lemma2_card_closedBallTwo_ge hfree (le_of_eq hv₁_deg))).trans
      (hc_ge_ball v₁ s.hv₁)
  have hc_ge_min : ∀ a ∈ s.A, (epsDeg G.minDegree G.minDegree : ℝ) ≤ c a := fun a ha ↦
    (Nat.cast_le.mpr (lemma2_card_closedBallTwo_ge hfree (G.minDegree_le_degree a))).trans
      (hc_ge_ball a ha)
  set mNat := epsDeg G.minDegree G.minDegree; set εΔNat := epsDeg G.minDegree G.maxDegree
  set nNat := Fintype.card V
  have hm8 : 8 ≤ mNat := eight_le_epsDeg_self hδ
  have hm_le_εΔ : mNat ≤ εΔNat := epsDeg_mono_right (by omega) G.minDegree_le_maxDegree
  have hεΔ_le_n : εΔNat ≤ nNat :=
    (lemma2_card_closedBallTwo_ge hfree (le_of_eq hv₁_deg)).trans (Finset.card_le_univ _)
  have hn8 : 8 ≤ nNat := hm8.trans (hm_le_εΔ.trans hεΔ_le_n)
  set NNat := nNat - εΔNat + mNat
  have hN_ge_m : mNat ≤ NNat := Nat.le_add_left mNat _; have hN8 : 8 ≤ NNat := hm8.trans hN_ge_m
  have hN_cast : (NNat : ℝ) = (nNat : ℝ) - (εΔNat : ℝ) + (mNat : ℝ) := by
    simp only [NNat]; rw [Nat.cast_add, Nat.cast_sub hεΔ_le_n]
  have hn_pos : (0 : ℝ) < (nNat : ℝ) := by exact_mod_cast (by omega : 0 < nNat)
  have hn1_pos : (0 : ℝ) < (nNat : ℝ) - 1 := by
    have : (8 : ℝ) ≤ (nNat : ℝ) := by exact_mod_cast hn8
    linarith
  have hN_pos : (0 : ℝ) < (NNat : ℝ) := by exact_mod_cast (by omega : 0 < NNat)
  have hN1_pos : (0 : ℝ) < (NNat : ℝ) - 1 := by
    have : (8 : ℝ) ≤ (NNat : ℝ) := by exact_mod_cast hN8
    linarith
  have hm_pos : (0 : ℝ) < (mNat : ℝ) := by exact_mod_cast (by omega : 0 < mNat)
  have hG_le_T : G.meanDist ≤ T.meanDist := by
    rw [← weightedMeanDist_const_one G, ← weightedMeanDist_const_one T]
    exact weightedMeanDist_le_of_le hT_le hT_conn (fun _ ↦ zero_le_one)
      (Or.inr (by simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.one_le_cast]; omega))
  have hT_le_c : T.meanDist ≤ T.weightedMeanDist c + 8 := by
    have hden_pos : 0 < (nNat : ℝ) * ((nNat : ℝ) - 1) := mul_pos hn_pos hn1_pos
    have hsum_tri : ∑ p ∈ (Finset.univ : Finset V).offDiag, (T.dist p.1 p.2 : ℝ) ≤
        ∑ p ∈ (Finset.univ : Finset V).offDiag, ((T.dist (uA p.1) (uA p.2) : ℝ) + 8) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have h1 := huA_le4 p.1; have h2 := huA_le4 p.2
      have htri1 := hT_conn.dist_triangle (u := p.1) (v := uA p.1) (w := p.2)
      have htri2 := hT_conn.dist_triangle (u := uA p.1) (v := uA p.2) (w := p.2)
      rw [SimpleGraph.dist_comm (u := uA p.2) (v := p.2)] at htri2
      exact_mod_cast (by omega : T.dist p.1 p.2 ≤ T.dist (uA p.1) (uA p.2) + 8)
    have hfib_gen : ∀ F : V → ℝ, ∑ u : V, F (uA u) = ∑ a : V, c a * F a := fun F ↦ by
      calc ∑ u : V, F (uA u)
          = ∑ u : V, ∑ a : V, (if uA u = a then F a else 0) :=
              Finset.sum_congr rfl fun u _ ↦ by simp
        _ = ∑ a : V, ∑ u : V, (if uA u = a then F a else 0) := Finset.sum_comm
        _ = ∑ a : V, c a * F a := Finset.sum_congr rfl fun a _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfib : ∑ u : V, ∑ v : V, (T.dist (uA u) (uA v) : ℝ) =
        ∑ a : V, ∑ b : V, c a * c b * (T.dist a b : ℝ) := by
      calc ∑ u : V, ∑ v : V, (T.dist (uA u) (uA v) : ℝ)
          = ∑ u : V, ∑ b : V, c b * (T.dist (uA u) b : ℝ) :=
              Finset.sum_congr rfl fun u _ ↦ hfib_gen fun b ↦ (T.dist (uA u) b : ℝ)
        _ = ∑ b : V, c b * ∑ u : V, (T.dist (uA u) b : ℝ) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ b : V, ∑ a : V, c a * c b * (T.dist a b : ℝ) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [hfib_gen fun a ↦ (T.dist a b : ℝ), Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a : V, ∑ b : V, c a * c b * (T.dist a b : ℝ) := Finset.sum_comm
    have hdiag_zero : ∑ p ∈ (Finset.univ : Finset V).offDiag, (T.dist (uA p.1) (uA p.2) : ℝ) =
        ∑ u : V, ∑ v : V, (T.dist (uA u) (uA v) : ℝ) := by
      have hoff : (Finset.univ : Finset V).offDiag =
          ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter (fun p ↦ p.1 ≠ p.2) := by
        ext p; simp
      rw [hoff, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        by_cases huv : u = v <;> simp [huv]
    have hcard_off : ((Finset.univ : Finset V).offDiag.card : ℝ) =
        (nNat : ℝ) * ((nNat : ℝ) - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
      ring
    rw [meanDist_def, weightedMeanDist_eq_sum_univ_div, hc_sum, div_le_iff₀ hden_pos]
    calc ∑ p ∈ (Finset.univ : Finset V).offDiag, (T.dist p.1 p.2 : ℝ)
        ≤ (∑ p ∈ (Finset.univ : Finset V).offDiag, (T.dist (uA p.1) (uA p.2) : ℝ)) +
            ∑ _p ∈ (Finset.univ : Finset V).offDiag, (8 : ℝ) := by
          rw [← Finset.sum_add_distrib]; exact hsum_tri
      _ = (∑ a : V, ∑ b : V, c a * c b * (T.dist a b : ℝ)) +
            ((Finset.univ : Finset V).offDiag.card : ℝ) * 8 := by
          rw [hdiag_zero, hfib, Finset.sum_const, nsmul_eq_mul]
      _ = ((∑ a : V, ∑ b : V, c a * c b * (T.dist a b : ℝ)) /
            ((nNat : ℝ) * ((nNat : ℝ) - 1)) + 8) * ((nNat : ℝ) * ((nNat : ℝ) - 1)) := by
          rw [hcard_off]; field_simp [hden_pos.ne']
  let H : SimpleGraph s.A := (distPower T 5).induce (s.A : Set V)
  have hH_conn : H.Connected := s.hH_conn.mono fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    ⟨h.1, h.2.1.mono hT₂_le_T, (h.2.1.dist_anti hT₂_le_T).trans h.2.2⟩
  let cA : s.A → ℝ := fun a ↦ c a.1
  have hcA_sum : ∑ a : s.A, cA a = (nNat : ℝ) := by
    have hsplit := Finset.sum_sdiff (f := c) (Finset.subset_univ s.A)
    have hrest : ∑ a ∈ Finset.univ \ s.A, c a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ hc_zero_outside a (Finset.mem_sdiff.mp ha).2
    have hA : ∑ a : s.A, cA a = ∑ a ∈ s.A, c a := Finset.sum_attach s.A c
    rw [hA]; linarith [hc_sum]
  have hc_le_H : T.weightedMeanDist c ≤ 5 * H.weightedMeanDist cA := by
    have hT_dist_le : ∀ a b : s.A, T.dist a.1 b.1 ≤ 5 * H.dist a b := fun a b ↦ by
      obtain ⟨w, hw⟩ := hH_conn.exists_walk_length_eq_dist a b
      have hwalk : ∀ {x y : s.A} (q : H.Walk x y), T.dist x.1 y.1 ≤ 5 * q.length := by
        intro x y q; induction q with
        | nil => simp
        | @cons u v z huv q ih =>
          have huv5 : T.dist u.1 v.1 ≤ 5 := huv.2.2
          have htri := hT_conn.dist_triangle (u := u.1) (v := v.1) (w := z.1)
          rw [Walk.length_cons]; omega
      simpa [hw] using hwalk w
    have hsum_A : ∑ a : V, ∑ b : V, c a * c b * (T.dist a b : ℝ) =
        ∑ a : s.A, ∑ b : s.A, cA a * cA b * (T.dist a.1 b.1 : ℝ) := by
      have hres : ∀ f : V → ℝ, (∀ a ∉ s.A, f a = 0) → ∑ a : V, f a = ∑ a : s.A, f a.1 := by
        intro f hf
        rw [← Finset.sum_sdiff (Finset.subset_univ s.A),
          Finset.sum_eq_zero (fun a ha ↦ hf a (Finset.mem_sdiff.mp ha).2), zero_add]
        exact (Finset.sum_attach s.A f).symm
      rw [hres _ (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        rw [hc_zero_outside a ha, zero_mul, zero_mul])]
      exact Finset.sum_congr rfl fun a _ ↦ hres _ fun b hb ↦ by
        rw [hc_zero_outside b hb, mul_zero, zero_mul]
    rw [weightedMeanDist_eq_sum_univ_div, weightedMeanDist_eq_sum_univ_div, hc_sum, hcA_sum,
      hsum_A, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (mul_pos hn_pos hn1_pos).le
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
    have hmul : cA a * cA b * (T.dist a.1 b.1 : ℝ) ≤ cA a * cA b * (5 * (H.dist a b : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hT_dist_le a b)
        (mul_nonneg (hc_nonneg a.1) (hc_nonneg b.1))
    linarith
  let v₁' : s.A := ⟨v₁, s.hv₁⟩
  let c' : s.A → ℝ := fun a ↦ if a = v₁' then cA a - (εΔNat : ℝ) + (mNat : ℝ) else cA a
  have hc'_ge : ∀ a : s.A, (mNat : ℝ) ≤ c' a := fun a ↦ by
    dsimp only [c']; split_ifs with ha
    · subst ha; dsimp only [cA, v₁']; linarith [hc_v₁]
    · exact hc_ge_min a.1 a.2
  have hc'_sum : ∑ a : s.A, c' a = (NNat : ℝ) := by
    have hdiff : ∀ a : s.A, c' a = cA a - (if a = v₁' then (εΔNat : ℝ) - (mNat : ℝ) else 0) :=
      fun a ↦ by dsimp only [c']; split_ifs <;> ring
    simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hcA_sum, hN_cast]; ring
  have hH_transfer : H.weightedMeanDist cA =
      ((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) * H.weightedMeanDist c' +
      2 * ((εΔNat : ℝ) - (mNat : ℝ)) / ((nNat : ℝ) * ((nNat : ℝ) - 1)) *
        ∑ b : s.A, cA b * (H.dist v₁' b : ℝ) := by
    set D : ℝ := (εΔNat : ℝ) - (mNat : ℝ)
    have hsum_id : ∑ a : s.A, ∑ b : s.A, cA a * cA b * (H.dist a b : ℝ) =
        (∑ a : s.A, ∑ b : s.A, c' a * c' b * (H.dist a b : ℝ)) +
        2 * D * ∑ b : s.A, cA b * (H.dist v₁' b : ℝ) := by
      have hterm : ∀ a b : s.A, cA a * cA b * (H.dist a b : ℝ) =
          c' a * c' b * (H.dist a b : ℝ) +
          (if a = v₁' then D * cA b * (H.dist v₁' b : ℝ) else 0) +
          (if b = v₁' then D * cA a * (H.dist v₁' a : ℝ) else 0) := fun a b ↦ by
        by_cases ha : a = v₁' <;> by_cases hb : b = v₁'
        · subst ha; subst hb; simp [SimpleGraph.dist_self]
        · subst ha; simp [c', D, hb]; ring
        · subst hb; simp [c', D, ha, SimpleGraph.dist_comm]; ring
        · simp [c', ha, hb]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ a : s.A, ∑ b : s.A, if a = v₁' then D * cA b * (H.dist v₁' b : ℝ) else 0) =
          D * ∑ b : s.A, cA b * (H.dist v₁' b : ℝ) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
      have h2 : (∑ a : s.A, ∑ b : s.A, if b = v₁' then D * cA a * (H.dist v₁' a : ℝ) else 0) =
          D * ∑ b : s.A, cA b * (H.dist v₁' b : ℝ) := by
        simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
      rw [h1, h2]; ring
    rw [weightedMeanDist_eq_sum_univ_div, weightedMeanDist_eq_sum_univ_div, hcA_sum, hc'_sum,
      hsum_id]
    have hn_ne : (nNat : ℝ) * ((nNat : ℝ) - 1) ≠ 0 := (mul_pos hn_pos hn1_pos).ne'
    have hN_ne : (NNat : ℝ) * ((NNat : ℝ) - 1) ≠ 0 := (mul_pos hN_pos hN1_pos).ne'
    field_simp [hn_ne, hN_ne]
  have hsum_v₁_le := sum_weighted_dist_v₁_le hH_conn v₁' (fun a ↦ hc_nonneg a.1) hm8 hN_cast
    hcA_sum hc_v₁ fun a ↦ hc_ge_min a.1 a.2
  have hH_c'_le := weightedMeanDist_ceil_le hH_conn hm8 hN_ge_m hc'_ge hc'_sum
  have hH_cA_le : H.weightedMeanDist cA ≤
      ((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) *
        (((nNat : ℝ) + 2 * (εΔNat : ℝ)) / (3 * (mNat : ℝ))) := by
    have hcoeff1_nn : 0 ≤ (NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1)) := by
      positivity
    have hcoeff2_nn : 0 ≤ 2 * ((εΔNat : ℝ) - (mNat : ℝ)) / ((nNat : ℝ) * ((nNat : ℝ) - 1)) := by
      have : (mNat : ℝ) ≤ (εΔNat : ℝ) := by exact_mod_cast hm_le_εΔ
      positivity
    have hcomb : H.weightedMeanDist cA ≤
        ((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) *
          (((NNat : ℝ) + (mNat : ℝ)) / (3 * (mNat : ℝ))) +
        2 * ((εΔNat : ℝ) - (mNat : ℝ)) / ((nNat : ℝ) * ((nNat : ℝ) - 1)) *
          ((NNat : ℝ) * ((NNat : ℝ) - 1) / (2 * (mNat : ℝ))) := by
      rw [hH_transfer]
      exact add_le_add (mul_le_mul_of_nonneg_left hH_c'_le hcoeff1_nn)
        (mul_le_mul_of_nonneg_left hsum_v₁_le hcoeff2_nn)
    have hid : ((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) *
          (((NNat : ℝ) + (mNat : ℝ)) / (3 * (mNat : ℝ))) +
        2 * ((εΔNat : ℝ) - (mNat : ℝ)) / ((nNat : ℝ) * ((nNat : ℝ) - 1)) *
          ((NNat : ℝ) * ((NNat : ℝ) - 1) / (2 * (mNat : ℝ))) =
        ((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) *
          (((nNat : ℝ) + 2 * (εΔNat : ℝ) - (mNat : ℝ)) / (3 * (mNat : ℝ))) := by
      have hm_ne : (mNat : ℝ) ≠ 0 := hm_pos.ne'
      have hn_ne : (nNat : ℝ) * ((nNat : ℝ) - 1) ≠ 0 := (mul_pos hn_pos hn1_pos).ne'
      rw [hN_cast]; field_simp [hm_ne, hn_ne]; ring
    have hdrop : ((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) *
          (((nNat : ℝ) + 2 * (εΔNat : ℝ) - (mNat : ℝ)) / (3 * (mNat : ℝ))) ≤
        ((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) *
          (((nNat : ℝ) + 2 * (εΔNat : ℝ)) / (3 * (mNat : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hcoeff1_nn; gcongr; linarith
    exact hcomb.trans (hid.symm ▸ hdrop)
  dsimp only; rw [← hN_cast]
  have h5 : 5 * H.weightedMeanDist cA + 8 ≤
      (5 / 3 : ℝ) * ((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) *
        (((nNat : ℝ) + 2 * (εΔNat : ℝ)) / (mNat : ℝ)) + 8 := by
    have hmul5 := mul_le_mul_of_nonneg_left hH_cA_le (by norm_num : (0 : ℝ) ≤ 5)
    have heq5 : 5 * (((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) *
          (((nNat : ℝ) + 2 * (εΔNat : ℝ)) / (3 * (mNat : ℝ)))) =
        (5 / 3 : ℝ) * ((NNat : ℝ) * ((NNat : ℝ) - 1) / ((nNat : ℝ) * ((nNat : ℝ) - 1))) *
          (((nNat : ℝ) + 2 * (εΔNat : ℝ)) / (mNat : ℝ)) := by ring
    linarith
  linarith [hG_le_T, hT_le_c, hc_le_H]

/-- **Upper bound on Wiener index for $C_4$-free graphs**: any connected $C_4$-free finite simple
graph `G` on `n` vertices with minimum degree `δ ≥ 3` and maximum degree `Δ` satisfies
`G.weightedWienerIndex (fun _ ↦ 1) ≤`
`(5 / 3) * (N * (N - 1) / 2) * ((n + 2 * ε_Δ) / ε_δ) + 4 * n * (n - 1)`,
where `ε_d = epsDeg δ d` and `N = n - ε_Δ + ε_δ`. -/
theorem theo3_c4Free_wienerIndex_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hfree : (cycleGraph 4).Free G)
    (hδ : 3 ≤ G.minDegree) :
    let n : ℝ := Fintype.card V
    let εδ : ℝ := epsDeg G.minDegree G.minDegree
    let εΔ : ℝ := epsDeg G.minDegree G.maxDegree
    let N : ℝ := n - εΔ + εδ
    G.weightedWienerIndex (fun _ ↦ 1) ≤
      (5 / 3 : ℝ) * (N * (N - 1) / 2) * ((n + 2 * εΔ) / εδ) + 4 * n * (n - 1) := by
  have hmean := theo3_c4Free_meanDist_le hG hfree hδ
  obtain ⟨v₀⟩ := hG.nonempty
  have hdeg3 : 3 ≤ G.degree v₀ := hδ.trans (G.minDegree_le_degree v₀)
  have hcard4 : 4 ≤ Fintype.card V := by have := G.degree_lt_card_verts v₀; omega
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard4
    linarith
  have hden_pos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by positivity
  have hw_eq : G.meanDist = G.weightedWienerIndex (fun _ ↦ 1) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) := by
    rw [← weightedMeanDist_const_one, weightedMeanDist_def]; simp
  dsimp only at hmean ⊢; rw [hw_eq, div_le_iff₀ hden_pos] at hmean
  refine hmean.trans_eq ?_
  have hne : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≠ 0 := (mul_pos hn_pos hn1_pos).ne'
  field_simp [hne]; ring

end UpperBound

end Papers.arxiv_2011_13970
