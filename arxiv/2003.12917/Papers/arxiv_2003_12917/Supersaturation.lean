module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Felix Christian Clemen, "On
   stability of the Erd\H{o}s-Rademacher Problem", arXiv:2003.12917,
   https://arxiv.org/abs/2003.12917. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12917.Defs
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Clique Supersaturation Lemma (`Katona.tex:220-227`)

This file proves the clique supersaturation theorem of Balogh, Bushaw, Collares, Liu, Morris, and
Sharifzadeh (, `Katona.tex:220-227`) completely under standard Lean
axioms, by induction on `r ≥ 1` via neighborhood induction, edge/degree double counting,
Chebyshev-type pairing over non-adjacent vertex pairs, the convexity tangent bound for `x^(r-2)`
at `1 - 2/r`, and `(1 - 2/r)^(r-2) ≥ exp(-2)`.

## Main declarations

- `Papers.arxiv_2003_12917.partiteDist_le_induce_neighbor_add_edgeFinset_compl`
- `Papers.arxiv_2003_12917.card_edgeFinset_eq_induce_neighbor_add_sum_degree_sub`
- `Papers.arxiv_2003_12917.mul_card_cliqueFinset_eq_sum_induce_neighbor`
- `Papers.arxiv_2003_12917.nonneg_sum_nonadj_degree_pow_sub`
- `Papers.arxiv_2003_12917.pow_tangent_lower_bound`
- `Papers.arxiv_2003_12917.exp_neg_two_le_one_sub_two_div_pow`
- `Papers.arxiv_2003_12917.cliquesupersat_multipartite`
- `Papers.arxiv_2003_12917.cliquesupersat`
-/

public section

namespace Papers.arxiv_2003_12917

open Finset SimpleGraph

/-! ### Neighborhood Colorings, Edge/Clique Counting, and Non-Edge Degree Sums -/

theorem partiteDist_le_induce_neighbor_add_edgeFinset_compl
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) (v : V) :
    G.partiteDist (r + 1) ≤
      (G.induce (G.neighborFinset v : Set V)).partiteDist r +
        #(G.induce ((Finset.univ \ G.neighborFinset v : Finset V) : Set V)).edgeFinset := by
  classical
  let N := G.neighborFinset v
  let M := Finset.univ \ N
  obtain ⟨c0, hc0⟩ :=
    (G.induce (N : Set V)).exists_card_monoEdges_eq_partiteDist (r := r) hr
  let c : V → Fin (r + 1) := fun w ↦
    if hw : w ∈ N then (c0 ⟨w, hw⟩).castSucc else Fin.last r
  let E1 : Finset (Sym2 V) :=
    ((G.induce (N : Set V)).monoEdges c0).image (Sym2.map Subtype.val)
  let E2 : Finset (Sym2 V) :=
    (G.induce (M : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  have hsub : G.monoEdges c ⊆ E1 ∪ E2 := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_monoEdges] at he
    by_cases hx : x ∈ N <;> by_cases hy : y ∈ N
    · have hceq : c0 ⟨x, hx⟩ = c0 ⟨y, hy⟩ := by
        apply Fin.castSucc_injective r
        simpa [c, hx, hy] using he.2
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
      exact SimpleGraph.mem_monoEdges.mpr ⟨he.1, hceq⟩
    · have hc_eq : (c0 ⟨x, hx⟩).castSucc = Fin.last r := by
        simpa [c, hx, hy] using he.2
      exact False.elim (Fin.castSucc_ne_last (c0 ⟨x, hx⟩) hc_eq)
    · have hc_eq : Fin.last r = (c0 ⟨y, hy⟩).castSucc := by
        simpa [c, hx, hy] using he.2
      exact False.elim (Fin.castSucc_ne_last (c0 ⟨y, hy⟩) hc_eq.symm)
    · have hxM : x ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      have hyM : y ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
      refine ⟨s(⟨x, hxM⟩, ⟨y, hyM⟩), ?_, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr he.1
  have hcard1 : #E1 ≤ #((G.induce (N : Set V)).monoEdges c0) := Finset.card_image_le
  have hcard2 : #E2 ≤ #(G.induce (M : Set V)).edgeFinset := Finset.card_image_le
  have hle : #(G.monoEdges c) ≤
      (G.induce (N : Set V)).partiteDist r + #(G.induce (M : Set V)).edgeFinset := by
    calc #(G.monoEdges c) ≤ #(E1 ∪ E2) := Finset.card_le_card hsub
      _ ≤ #E1 + #E2 := Finset.card_union_le E1 E2
      _ ≤ #((G.induce (N : Set V)).monoEdges c0) + #(G.induce (M : Set V)).edgeFinset :=
          Nat.add_le_add hcard1 hcard2
      _ = (G.induce (N : Set V)).partiteDist r + #(G.induce (M : Set V)).edgeFinset := by
          rw [hc0]
  exact (G.partiteDist_le_card_monoEdges c).trans hle

private lemma two_mul_card_edgeFinset_induce {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * #(G.induce (S : Set V)).edgeFinset =
      ∑ u ∈ S, ∑ w ∈ S, if G.Adj u w then 1 else 0 := by
  classical
  let H := G.induce (S : Set V)
  have hsum : ∑ u : ↥(S : Set V), H.degree u = 2 * #H.edgeFinset :=
    H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : ↥(S : Set V),
      H.degree u = ∑ w ∈ S, if G.Adj u.1 w then 1 else 0 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hfilt : H.neighborFinset u =
        Finset.univ.filter (fun w : ↥(S : Set V) ↦ G.Adj u.1 w.1) := by
      ext w
      simp [H, SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.card_filter, ← Finset.attach_eq_univ]
    exact Finset.sum_attach S (fun w ↦ if G.Adj u.1 w then 1 else 0)
  rw [← hsum]
  simp_rw [hdeg]
  exact Finset.sum_attach S (fun u ↦ ∑ w ∈ S, if G.Adj u w then 1 else 0)

theorem card_edgeFinset_eq_induce_neighbor_add_sum_degree_sub
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    #G.edgeFinset +
        #(G.induce ((Finset.univ \ G.neighborFinset v : Finset V) : Set V)).edgeFinset =
      #(G.induce (G.neighborFinset v : Set V)).edgeFinset +
        ∑ u ∈ Finset.univ \ G.neighborFinset v, G.degree u := by
  classical
  let N := G.neighborFinset v
  let M := Finset.univ \ N
  have hdisj : Disjoint N M := Finset.disjoint_sdiff
  have hunion : N ∪ M = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ N)
  have hdeg_split : ∀ u : V,
      G.degree u =
        (∑ w ∈ N, if G.Adj u w then 1 else 0) +
          (∑ w ∈ M, if G.Adj u w then 1 else 0) := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hfilt : G.neighborFinset u = Finset.univ.filter (fun w ↦ G.Adj u w) := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.card_filter, ← hunion, Finset.sum_union hdisj]
  have h2e : 2 * #G.edgeFinset =
      (∑ u ∈ N, ∑ w ∈ N, if G.Adj u w then 1 else 0) +
        (∑ u ∈ N, ∑ w ∈ M, if G.Adj u w then 1 else 0) +
        (∑ u ∈ M, ∑ w ∈ N, if G.Adj u w then 1 else 0) +
        (∑ u ∈ M, ∑ w ∈ M, if G.Adj u w then 1 else 0) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp_rw [hdeg_split]
    change ∑ u ∈ Finset.univ, _ = _
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
    omega
  have hcross : (∑ u ∈ N, ∑ w ∈ M, if G.Adj u w then 1 else 0) =
      ∑ u ∈ M, ∑ w ∈ N, if G.Adj u w then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp [G.adj_comm]
  have hsum_deg : ∑ u ∈ M, G.degree u =
      (∑ u ∈ M, ∑ w ∈ N, if G.Adj u w then 1 else 0) +
        (∑ u ∈ M, ∑ w ∈ M, if G.Adj u w then 1 else 0) := by
    simp_rw [hdeg_split, Finset.sum_add_distrib]
  have hN := two_mul_card_edgeFinset_induce G N
  have hM := two_mul_card_edgeFinset_induce G M
  change #G.edgeFinset + #(G.induce (M : Set V)).edgeFinset =
    #(G.induce (N : Set V)).edgeFinset + ∑ u ∈ M, G.degree u
  omega

theorem mul_card_cliqueFinset_eq_sum_induce_neighbor
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) :
    (r + 1) * #(G.cliqueFinset (r + 1)) =
      ∑ v : V, #((G.induce (G.neighborFinset v : Set V)).cliqueFinset r) := by
  classical
  have hdouble : (r + 1) * #(G.cliqueFinset (r + 1)) =
      ∑ v : V, #((G.cliqueFinset (r + 1)).filter (v ∈ ·)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ C ∈ G.cliqueFinset (r + 1), (∑ v : V, if v ∈ C then 1 else 0) = r + 1 := by
      intro C hC
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (SimpleGraph.mem_cliqueFinset_iff.mp hC).card_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hdouble]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  symm
  let N := G.neighborFinset v
  refine Finset.card_bij
    (fun s _ ↦ insert v (s.map (.subtype (· ∈ (N : Set V))))) ?_ ?_ ?_
  · intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    have hnot : v ∉ s.map (.subtype (· ∈ (N : Set V))) := by
      intro hv
      rcases Finset.mem_map.mp hv with ⟨w, _, hw⟩
      have hvw : G.Adj v w.1 := (SimpleGraph.mem_neighborFinset G v w.1).mp w.2
      exact G.loopless.irrefl v (hw ▸ hvw)
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩,
      Finset.mem_insert_self v _⟩
    · rw [SimpleGraph.isClique_iff]
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
        Function.Embedding.coe_subtype] at ha hb
      rcases ha with ha_eq | ⟨a', ha', rfl⟩ <;> rcases hb with hb_eq | ⟨b', hb', rfl⟩
      · exact (hab (ha_eq.trans hb_eq.symm)).elim
      · rw [ha_eq]
        exact (SimpleGraph.mem_neighborFinset G v b'.1).mp b'.2
      · rw [hb_eq]
        exact ((SimpleGraph.mem_neighborFinset G v a'.1).mp a'.2).symm
      · exact hs.isClique ha' hb' (fun h ↦ hab (congrArg Subtype.val h))
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hs.card_eq]
  · intro s₁ _ s₂ _ h
    have hnot : ∀ s : Finset ↥(N : Set V),
        v ∉ s.map (.subtype (· ∈ (N : Set V))) := by
      intro s hv
      rcases Finset.mem_map.mp hv with ⟨w, _, hw⟩
      exact G.loopless.irrefl v (hw ▸ (SimpleGraph.mem_neighborFinset G v w.1).mp w.2)
    have her := congrArg (fun t ↦ Finset.erase t v) h
    rw [Finset.erase_insert (hnot s₁), Finset.erase_insert (hnot s₂)] at her
    exact Finset.map_injective (.subtype (· ∈ (N : Set V))) her
  · intro C hC
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at hC
    let t : Finset ↥(N : Set V) := (C.erase v).subtype (· ∈ (N : Set V))
    have hsub : ∀ w ∈ C.erase v, w ∈ (N : Set V) := by
      intro w hw
      rw [Finset.mem_erase] at hw
      exact (SimpleGraph.mem_neighborFinset G v w).mpr (hC.1.isClique hC.2 hw.2 hw.1.symm)
    have hmap : t.map (.subtype (· ∈ (N : Set V))) = C.erase v := by
      ext w
      simp only [t, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hsub w hw, hw⟩⟩
    refine ⟨t, SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [SimpleGraph.isClique_iff]
      intro a ha b hb hab
      simp only [t, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at ha hb
      exact hC.1.isClique ha.2 hb.2 (fun h ↦ hab (Subtype.ext h))
    · rw [← Finset.card_map (.subtype (· ∈ (N : Set V))), hmap,
        Finset.card_erase_of_mem hC.2, hC.1.card_eq]
      omega
    · rw [hmap, Finset.insert_erase hC.2]

theorem nonneg_sum_nonadj_degree_pow_sub
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) :
    0 ≤ ∑ v : V, (G.degree v : ℝ) ^ (r - 2) *
      ((G.degree v : ℝ) * ((Fintype.card V : ℝ) - (G.degree v : ℝ)) -
        ∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ)) := by
  classical
  have hcard_sdiff : ∀ v : V,
      ((#(Finset.univ \ G.neighborFinset v) : ℕ) : ℝ) =
        (Fintype.card V : ℝ) - (G.degree v : ℝ) := by
    intro v
    have hle : G.degree v ≤ Fintype.card V := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_univ _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      SimpleGraph.card_neighborFinset_eq_degree, Nat.cast_sub hle]
  let f : V → V → ℝ := fun v u ↦
    if ¬ G.Adj v u then (G.degree v : ℝ) ^ (r - 2) * ((G.degree v : ℝ) - (G.degree u : ℝ)) else 0
  have hrew : ∀ v : V,
      (G.degree v : ℝ) ^ (r - 2) *
          ((G.degree v : ℝ) * ((Fintype.card V : ℝ) - (G.degree v : ℝ)) -
            ∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ)) =
        ∑ u : V, f v u := by
    intro v
    rw [← hcard_sdiff v, mul_comm (G.degree v : ℝ), ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hfilt : Finset.univ \ G.neighborFinset v = Finset.univ.filter (fun u ↦ ¬ G.Adj v u) := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.sum_filter]
  simp_rw [hrew]
  have hpair : 2 * ∑ v : V, ∑ u : V, f v u = ∑ v : V, ∑ u : V, (f v u + f u v) := by
    have hcomm : (∑ v : V, ∑ u : V, f v u) = ∑ v : V, ∑ u : V, f u v := Finset.sum_comm
    calc 2 * ∑ v : V, ∑ u : V, f v u
        = (∑ v : V, ∑ u : V, f v u) + (∑ v : V, ∑ u : V, f v u) := by ring
      _ = (∑ v : V, ∑ u : V, f v u) + (∑ v : V, ∑ u : V, f u v) := by nth_rw 2 [hcomm]
      _ = ∑ v : V, ∑ u : V, (f v u + f u v) := by simp_rw [← Finset.sum_add_distrib]
  have hnonneg : ∀ v u : V, 0 ≤ f v u + f u v := by
    intro v u
    dsimp [f]
    by_cases hadj : G.Adj v u
    · have hadj' : G.Adj u v := hadj.symm
      simp [hadj, hadj']
    · have hadj' : ¬ G.Adj u v := fun h ↦ hadj h.symm
      simp only [hadj, hadj', not_false_eq_true, ↓reduceIte]
      have hfac : (G.degree v : ℝ) ^ (r - 2) * ((G.degree v : ℝ) - (G.degree u : ℝ)) +
            (G.degree u : ℝ) ^ (r - 2) * ((G.degree u : ℝ) - (G.degree v : ℝ)) =
          ((G.degree v : ℝ) ^ (r - 2) - (G.degree u : ℝ) ^ (r - 2)) *
            ((G.degree v : ℝ) - (G.degree u : ℝ)) := by ring
      rw [hfac]
      rcases le_total (G.degree v : ℝ) (G.degree u : ℝ) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _)) (sub_nonpos.mpr hle)
      · exact mul_nonneg
          (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _)) (sub_nonneg.mpr hle)
  have h2nonneg : 0 ≤ 2 * ∑ v : V, ∑ u : V, f v u := by
    rw [hpair]
    exact Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun u _ ↦ hnonneg v u
  linarith

/-! ### Analytic Convexity Tangent and Exponential Bounds -/

theorem pow_tangent_lower_bound {r : ℕ} (hr : 3 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    (1 - 2 / (r : ℝ)) ^ (r - 2) * (r : ℝ) * (x - ((r : ℝ) - 3) / (r : ℝ)) ≤ x ^ (r - 2) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2_pos : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hbase_pos : 0 < 1 - 2 / (r : ℝ) := by
    rw [sub_pos, div_lt_one hr_pos]
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  let a : ℝ := (r : ℝ) * x / ((r : ℝ) - 2) - 1
  have ha : -2 ≤ a := by
    have hnonneg : 0 ≤ (r : ℝ) * x / ((r : ℝ) - 2) := by positivity
    dsimp [a]
    linarith
  have hbern := one_add_mul_le_pow ha (r - 2)
  have hlhs : 1 + ((r - 2 : ℕ) : ℝ) * a = (r : ℝ) * (x - ((r : ℝ) - 3) / (r : ℝ)) := by
    have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hcast]
    dsimp [a]
    field_simp
    ring
  have h1a : 1 + a = x / (1 - 2 / (r : ℝ)) := by
    dsimp [a]
    field_simp
    ring
  rw [hlhs, h1a, div_pow] at hbern
  have hpow_pos : 0 < (1 - 2 / (r : ℝ)) ^ (r - 2) := pow_pos hbase_pos _
  have hmul := mul_le_mul_of_nonneg_left hbern hpow_pos.le
  rwa [mul_div_cancel₀ _ hpow_pos.ne', ← mul_assoc] at hmul

theorem exp_neg_two_le_one_sub_two_div_pow {r : ℕ} (hr : 3 ≤ r) :
    Real.exp (-2 : ℝ) ≤ (1 - 2 / (r : ℝ)) ^ (r - 2) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2_pos : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hbase_pos : 0 < 1 - 2 / (r : ℝ) := by
    rw [sub_pos, div_lt_one hr_pos]
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hadd : 2 / ((r : ℝ) - 2) + 1 = (1 - 2 / (r : ℝ))⁻¹ := by
    field_simp
    ring
  have hexp1 : (1 - 2 / (r : ℝ))⁻¹ ≤ Real.exp (2 / ((r : ℝ) - 2)) := by
    rw [← hadd]
    exact Real.add_one_le_exp _
  have hpow : ((1 - 2 / (r : ℝ))⁻¹) ^ (r - 2) ≤ (Real.exp (2 / ((r : ℝ) - 2))) ^ (r - 2) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hbase_pos.le) hexp1 (r - 2)
  have hexp_pow : (Real.exp (2 / ((r : ℝ) - 2))) ^ (r - 2) = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hcast]
    field_simp
  rw [hexp_pow, inv_pow] at hpow
  have hpow_pos : 0 < (1 - 2 / (r : ℝ)) ^ (r - 2) := pow_pos hbase_pos _
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ hpow_pos hpow

/-! ### Main Supersaturation Theorems -/

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h : Real.exp (-1 : ℝ) < 1 / 2 := Real.exp_neg_one_lt_half
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)] at h
  linarith

private lemma card_cliqueFinset_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 2) = #G.edgeFinset := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hto : s(u, v).toFinset = {u, v} := by ext x; simp [Sym2.mem_iff]
    rw [hto, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      Finset.card_pair huv.ne]
    refine ⟨?_, rfl⟩
    rw [SimpleGraph.isClique_iff]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hab rfl).elim
  · intro e₁ he₁ e₂ _ h
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have hne : u₁ ≠ v₁ := (SimpleGraph.mem_edgeFinset.mp he₁).ne
    have hto₁ : s(u₁, v₁).toFinset = {u₁, v₁} := by ext x; simp [Sym2.mem_iff]
    have hto₂ : s(u₂, v₂).toFinset = {u₂, v₂} := by ext x; simp [Sym2.mem_iff]
    rw [hto₁, hto₂] at h
    have hu : u₁ = u₂ ∨ u₁ = v₂ := by
      have hmem : u₁ ∈ ({u₂, v₂} : Finset V) := h ▸ Finset.mem_insert_self u₁ {v₁}
      simpa using hmem
    have hv : v₁ = u₂ ∨ v₁ = v₂ := by
      have hmem : v₁ ∈ ({u₂, v₂} : Finset V) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      simpa using hmem
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne rfl).elim
  · intro C hC
    rw [SimpleGraph.mem_cliqueFinset_iff] at hC
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hC.card_eq
    have hadj : G.Adj u v := hC.isClique (by simp) (by simp) huv
    refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
    ext x; simp [Sym2.mem_iff]

private lemma partiteDist_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.partiteDist 1 = #G.edgeFinset := by
  refine le_antisymm ?_ ?_
  · exact (G.partiteDist_le_card_monoEdges (fun _ ↦ 0)).trans
      (Finset.card_le_card (G.monoEdges_subset_edgeFinset _))
  · obtain ⟨c, hc⟩ := G.exists_card_monoEdges_eq_partiteDist Nat.zero_lt_one
    have hceq : G.monoEdges c = G.edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp [SimpleGraph.mem_monoEdges, Subsingleton.elim (c u) (c v), SimpleGraph.mem_edgeFinset]
    rw [← hc, hceq]

private lemma cliquesupersat_multipartite_aux.{u} (r : ℕ) (hr : 1 ≤ r) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ((Fintype.card V : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))) *
        ((#G.edgeFinset : ℝ) + (G.partiteDist r : ℝ) -
          (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2) ≤
        (#(G.cliqueFinset (r + 1)) : ℝ) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro V _ _ G _
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [partiteDist_one G, card_cliqueFinset_two G]
      norm_num
      have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by
        have h1 := two_lt_exp_one
        have hmul : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have hdiv : (2 : ℝ) / Real.exp 2 ≤ 1 := (div_le_one (Real.exp_pos 2)).mpr hexp2
      have he_nonneg : (0 : ℝ) ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
      calc (Real.exp 2)⁻¹ * ((#G.edgeFinset : ℝ) + (#G.edgeFinset : ℝ))
          = (2 / Real.exp 2) * (#G.edgeFinset : ℝ) := by ring
        _ ≤ 1 * (#G.edgeFinset : ℝ) := mul_le_mul_of_nonneg_right hdiv he_nonneg
        _ = (#G.edgeFinset : ℝ) := one_mul _
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr2) with rfl | hr3
      · set n : ℕ := Fintype.card V
        by_cases hV : Nonempty V
        · let k : ℤ := ((n ^ 2 / 4 : ℕ) : ℤ) - (#G.edgeFinset : ℤ)
          have he : (#G.edgeFinset : ℤ) = ((n ^ 2 / 4 : ℕ) : ℤ) - k := by dsimp [k]; ring
          obtain ⟨s, _, hs_bip, hs_le⟩ :=
            SimpleGraph.exists_deleteEdges_isBipartite_of_triangles G k he
          have hs_col : (G.deleteEdges (s : Set (Sym2 V))).Colorable 2 := hs_bip
          have hD_le : G.partiteDist 2 ≤ s.card :=
            G.partiteDist_le_card_of_deleteEdges hs_col
          have hD_real : (G.partiteDist 2 : ℝ) ≤
              (k : ℝ) + 6 * (#(G.cliqueFinset 3) : ℝ) / (n : ℝ) :=
            le_trans (Nat.cast_le.mpr hD_le) hs_le
          have hn2_floor : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
            have hnat : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
            have hreal : (4 : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
              exact_mod_cast hnat
            linarith
          have hk_real : (k : ℝ) ≤ (n : ℝ) ^ 2 / 4 - (#G.edgeFinset : ℝ) := by
            have hk_int : k + (#G.edgeFinset : ℤ) = ((n ^ 2 / 4 : ℕ) : ℤ) := by dsimp [k]; ring
            have hk_eq : (k : ℝ) + (#G.edgeFinset : ℝ) = ((n ^ 2 / 4 : ℕ) : ℝ) := calc
              (k : ℝ) + (#G.edgeFinset : ℝ)
                  = (k : ℝ) + (((#G.edgeFinset : ℕ) : ℤ) : ℝ) := by rw [Int.cast_natCast]
              _ = ((k + (#G.edgeFinset : ℤ) : ℤ) : ℝ) := (Int.cast_add _ _).symm
              _ = (((n ^ 2 / 4 : ℕ) : ℤ) : ℝ) := by rw [hk_int]
              _ = ((n ^ 2 / 4 : ℕ) : ℝ) := Int.cast_natCast _
            linarith
          have hdelta_le : (#G.edgeFinset : ℝ) + (G.partiteDist 2 : ℝ) -
              (1 - 1 / (2 : ℝ)) * (n : ℝ) ^ 2 / 2 ≤
              6 * (#(G.cliqueFinset 3) : ℝ) / (n : ℝ) := by
            have hhalf : (1 - 1 / (2 : ℝ)) * (n : ℝ) ^ 2 / 2 = (n : ℝ) ^ 2 / 4 := by ring
            linarith
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          have h6_bound : ((n : ℝ) / 6) *
              ((#G.edgeFinset : ℝ) + (G.partiteDist 2 : ℝ) -
                (1 - 1 / (2 : ℝ)) * (n : ℝ) ^ 2 / 2) ≤
              (#(G.cliqueFinset 3) : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hdelta_le (by positivity : 0 ≤ (n : ℝ) / 6)
            have hrhs : (n : ℝ) / 6 * (6 * (#(G.cliqueFinset 3) : ℝ) / (n : ℝ)) =
                (#(G.cliqueFinset 3) : ℝ) := by
              calc (n : ℝ) / 6 * (6 * (#(G.cliqueFinset 3) : ℝ) / (n : ℝ))
                  = ((n : ℝ) / (n : ℝ)) * (#(G.cliqueFinset 3) : ℝ) := by ring
                _ = (#(G.cliqueFinset 3) : ℝ) := by rw [div_self hn_pos.ne', one_mul]
            linarith
          have hexp4 : (3 : ℝ) ≤ Real.exp (2 * (2 : ℝ)) := by
            have h1 := two_lt_exp_one
            have h2 : Real.exp (2 * (2 : ℝ)) = (Real.exp 1) ^ 4 := by
              have h4 : (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) * 1 := by norm_num
              rw [h4, Real.exp_nat_mul]
            rw [h2]
            have h2pow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
            linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
          have hcoeff : (n : ℝ) ^ (2 - 1) / (Real.exp (2 * (2 : ℝ)) * ((2).factorial : ℝ)) ≤
              (n : ℝ) / 6 := by
            have hfac : ((2).factorial : ℝ) = 2 := by norm_num
            rw [hfac]
            simp only [Nat.reduceSub, pow_one]
            rw [div_le_div_iff_of_pos_left hn_pos (by positivity) (by positivity)]
            linarith
          set Δ : ℝ :=
            (#G.edgeFinset : ℝ) + (G.partiteDist 2 : ℝ) -
              (1 - 1 / (2 : ℝ)) * (n : ℝ) ^ 2 / 2
          by_cases hΔ : 0 ≤ Δ
          · calc (n : ℝ) ^ (2 - 1) / (Real.exp (2 * (2 : ℝ)) * ((2).factorial : ℝ)) * Δ
                ≤ ((n : ℝ) / 6) * Δ := mul_le_mul_of_nonneg_right hcoeff hΔ
              _ ≤ (#(G.cliqueFinset 3) : ℝ) := h6_bound
          · push Not at hΔ
            have hnonneg :
                0 ≤ (n : ℝ) ^ (2 - 1) / (Real.exp (2 * (2 : ℝ)) * ((2).factorial : ℝ)) := by
              positivity
            have hle0 :
                (n : ℝ) ^ (2 - 1) / (Real.exp (2 * (2 : ℝ)) * ((2).factorial : ℝ)) * Δ ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hnonneg hΔ.le
            exact hle0.trans (Nat.cast_nonneg _)
        · rw [not_nonempty_iff] at hV
          have hn0 : Fintype.card V = 0 := Fintype.card_eq_zero
          have he0 : #G.edgeFinset = 0 := by
            have h := G.card_edgeFinset_le_card_choose_two
            rw [hn0] at h
            simpa using h
          have hD0 : G.partiteDist 2 = 0 := by
            have h1 := G.partiteDist_le_card_monoEdges (fun _ : V ↦ (0 : Fin 2))
            have h2 : #(G.monoEdges (fun _ : V ↦ (0 : Fin 2))) ≤ #G.edgeFinset :=
              Finset.card_le_card (G.monoEdges_subset_edgeFinset _)
            omega
          simp [n, he0, hD0]
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
        have hr'_ge2 : 2 ≤ r' := by omega
        have hr'_ge1 : 1 ≤ r' := by omega
        set n : ℝ := (Fintype.card V : ℝ)
        set e : ℝ := (#G.edgeFinset : ℝ)
        set D : ℝ := (G.partiteDist (r' + 1) : ℝ)
        set Δ : ℝ := e + D - (1 - 1 / ((r' + 1 : ℕ) : ℝ)) * n ^ 2 / 2
        by_cases hΔ : Δ ≤ 0
        · have hpre : 0 ≤ n ^ ((r' + 1) - 1) /
              (Real.exp (2 * ((r' + 1 : ℕ) : ℝ)) * ((r' + 1).factorial : ℝ)) := by
            positivity
          exact (mul_nonpos_of_nonneg_of_nonpos hpre hΔ).trans (Nat.cast_nonneg _)
        · push Not at hΔ
          have hn_pos_nat : 0 < Fintype.card V := by
            by_contra h0
            have hn0 : Fintype.card V = 0 := by omega
            have he0 : #G.edgeFinset = 0 := by
              have h := G.card_edgeFinset_le_card_choose_two
              rw [hn0] at h
              simpa using h
            have hD0 : G.partiteDist (r' + 1) = 0 := by
              have h1 := G.partiteDist_le_card_monoEdges (fun _ : V ↦ (0 : Fin (r' + 1)))
              have h2 : #(G.monoEdges (fun _ : V ↦ (0 : Fin (r' + 1)))) ≤ #G.edgeFinset :=
                Finset.card_le_card (G.monoEdges_subset_edgeFinset _)
              omega
            have hΔ0 : Δ = 0 := by
              dsimp [Δ, e, D, n]
              rw [hn0, he0, hD0]
              simp
            linarith
          have hn_pos : 0 < n := Nat.cast_pos.mpr hn_pos_nat
          have hr1_pos : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) := by positivity
          have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'_ge1
          have hmul_D : ((r' + 1 : ℕ) : ℝ) * D ≤ e := by
            dsimp [D, e]
            exact_mod_cast mul_partiteDist_le_card_edgeFinset G (by omega : 1 ≤ r' + 1)
          have hsum_deg_ge : ((r' : ℝ) / ((r' : ℝ) + 2)) * n ^ 2 ≤
              ∑ v : V, (G.degree v : ℝ) := by
            have hsum2e : ∑ v : V, (G.degree v : ℝ) = 2 * e := by
              dsimp [e]
              exact_mod_cast G.sum_degrees_eq_twice_card_edges
            rw [hsum2e]
            have heD_lt : (1 - 1 / ((r' + 1 : ℕ) : ℝ)) * n ^ 2 / 2 < e + D := by
              dsimp [Δ] at hΔ
              linarith
            have hD_le : D ≤ e / ((r' + 1 : ℕ) : ℝ) := by
              rw [le_div_iff₀ hr1_pos]; linarith
            have he_gt : (1 - 1 / ((r' + 1 : ℕ) : ℝ)) * n ^ 2 / 2 <
                e * (1 + 1 / ((r' + 1 : ℕ) : ℝ)) := by
              linarith [show e * (1 + 1 / ((r' + 1 : ℕ) : ℝ)) =
                e + e / ((r' + 1 : ℕ) : ℝ) by ring]
            have hcast1 : ((r' + 1 : ℕ) : ℝ) = (r' : ℝ) + 1 := by push_cast; ring
            rw [hcast1] at he_gt
            have h_id1 : (1 - 1 / ((r' : ℝ) + 1)) * n ^ 2 / 2 =
                ((r' : ℝ) / (2 * ((r' : ℝ) + 1))) * n ^ 2 := by
              field_simp; ring
            have h_id2 : e * (1 + 1 / ((r' : ℝ) + 1)) =
                (((r' : ℝ) + 2) / ((r' : ℝ) + 1)) * e := by
              field_simp; ring
            rw [h_id1, h_id2] at he_gt
            have hmul_pos : 0 < 2 * ((r' : ℝ) + 1) / ((r' : ℝ) + 2) := by positivity
            have hmul := mul_lt_mul_of_pos_left he_gt hmul_pos
            have hL : 2 * ((r' : ℝ) + 1) / ((r' : ℝ) + 2) *
                ((r' : ℝ) / (2 * ((r' : ℝ) + 1)) * n ^ 2) =
                ((r' : ℝ) / ((r' : ℝ) + 2)) * n ^ 2 := by field_simp
            have hR : 2 * ((r' : ℝ) + 1) / ((r' : ℝ) + 2) *
                ((((r' : ℝ) + 2) / ((r' : ℝ) + 1)) * e) = 2 * e := by field_simp
            linarith
          let C' : ℝ := (Real.exp (2 * (r' : ℝ)) * (r'.factorial : ℝ))⁻¹
          have hC'_pos : 0 < C' := by positivity
          have hvert_bound : ∀ v : V,
              C' * (G.degree v : ℝ) ^ (r' - 1) *
                (e + D - (∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ)) -
                  (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2) ≤
                (#((G.induce (G.neighborFinset v : Set V)).cliqueFinset (r' + 1)) : ℝ) := by
            intro v
            have hIH :=
              ih r' (Nat.lt_succ_self r') hr'_ge1 (G.induce (G.neighborFinset v : Set V))
            have hcard_N : Fintype.card ↥(G.neighborFinset v : Set V) = G.degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Fintype.card_coe (G.neighborFinset v)
            rw [hcard_N] at hIH
            have hdist := partiteDist_le_induce_neighbor_add_edgeFinset_compl G hr'_ge1 v
            have hedge := card_edgeFinset_eq_induce_neighbor_add_sum_degree_sub G v
            have hcomb_nat : #G.edgeFinset + G.partiteDist (r' + 1) ≤
                #(G.induce (G.neighborFinset v : Set V)).edgeFinset +
                  (G.induce (G.neighborFinset v : Set V)).partiteDist r' +
                  ∑ u ∈ Finset.univ \ G.neighborFinset v, G.degree u := by
              omega
            have hcomb : e + D - ∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ) ≤
                (#(G.induce (G.neighborFinset v : Set V)).edgeFinset : ℝ) +
                  ((G.induce (G.neighborFinset v : Set V)).partiteDist r' : ℝ) := by
              have hcast : e + D ≤
                  (#(G.induce (G.neighborFinset v : Set V)).edgeFinset : ℝ) +
                  ((G.induce (G.neighborFinset v : Set V)).partiteDist r' : ℝ) +
                    ∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ) := by
                dsimp [e, D]
                exact_mod_cast hcomb_nat
              linarith
            have hpre_nonneg : 0 ≤ C' * (G.degree v : ℝ) ^ (r' - 1) := by positivity
            have hstep := mul_le_mul_of_nonneg_left (sub_le_sub_right hcomb
              ((1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2)) hpre_nonneg
            have hIH' : C' * (G.degree v : ℝ) ^ (r' - 1) *
                ((#(G.induce (G.neighborFinset v : Set V)).edgeFinset : ℝ) +
                  ((G.induce (G.neighborFinset v : Set V)).partiteDist r' : ℝ) -
                  (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2) ≤
                (#((G.induce (G.neighborFinset v : Set V)).cliqueFinset (r' + 1)) : ℝ) := by
              simpa [C', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hIH
            exact hstep.trans hIH'
          have hsum_cliques : ((r' + 2 : ℕ) : ℝ) * (#(G.cliqueFinset (r' + 2)) : ℝ) =
              ∑ v : V,
                (#((G.induce (G.neighborFinset v : Set V)).cliqueFinset (r' + 1)) : ℝ) := by
            exact_mod_cast mul_card_cliqueFinset_eq_sum_induce_neighbor G (r' + 1)
          have hcheb : 0 ≤ ∑ v : V, (G.degree v : ℝ) ^ (r' - 1) *
              ((G.degree v : ℝ) * (n - (G.degree v : ℝ)) -
                ∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ)) := by
            have := nonneg_sum_nonadj_degree_pow_sub G (r' + 1)
            simpa [Nat.add_sub_cancel] using this
          have hquad : ∀ v : V, 0 ≤ (G.degree v : ℝ) ^ (r' - 1) *
              ((1 - 1 / ((r' + 1 : ℕ) : ℝ)) * n ^ 2 / 2 -
                (G.degree v : ℝ) * (n - (G.degree v : ℝ)) -
                (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2) := by
            intro v
            refine mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ?_
            have hcast1 : ((r' + 1 : ℕ) : ℝ) = (r' : ℝ) + 1 := by push_cast; ring
            rw [hcast1]
            have hid : (1 - 1 / ((r' : ℝ) + 1)) * n ^ 2 / 2 -
                  (G.degree v : ℝ) * (n - (G.degree v : ℝ)) -
                  (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2 =
                (((r' : ℝ) + 1) / (2 * (r' : ℝ))) *
                  ((G.degree v : ℝ) - (r' : ℝ) / ((r' : ℝ) + 1) * n) ^ 2 := by
              field_simp; ring
            rw [hid]
            positivity
          have hsum_quad : 0 ≤ ∑ v : V, (G.degree v : ℝ) ^ (r' - 1) *
              ((1 - 1 / ((r' + 1 : ℕ) : ℝ)) * n ^ 2 / 2 -
                (G.degree v : ℝ) * (n - (G.degree v : ℝ)) -
                (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2) :=
            Finset.sum_nonneg fun v _ ↦ hquad v
          have hsum_vert : C' * Δ * (∑ v : V, (G.degree v : ℝ) ^ (r' - 1)) ≤
              ((r' + 2 : ℕ) : ℝ) * (#(G.cliqueFinset (r' + 2)) : ℝ) := by
            have h1 : ∑ v : V, C' * (G.degree v : ℝ) ^ (r' - 1) *
                  (e + D - (∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ)) -
                    (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2) ≤
                ((r' + 2 : ℕ) : ℝ) * (#(G.cliqueFinset (r' + 2)) : ℝ) := by
              rw [hsum_cliques]
              exact Finset.sum_le_sum fun v _ ↦ hvert_bound v
            have hsplit : ∑ v : V, (G.degree v : ℝ) ^ (r' - 1) *
                  (e + D - (∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ)) -
                    (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2) =
                Δ * (∑ v : V, (G.degree v : ℝ) ^ (r' - 1)) +
                  (∑ v : V, (G.degree v : ℝ) ^ (r' - 1) *
                    ((G.degree v : ℝ) * (n - (G.degree v : ℝ)) -
                      ∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ))) +
                  (∑ v : V, (G.degree v : ℝ) ^ (r' - 1) *
                    ((1 - 1 / ((r' + 1 : ℕ) : ℝ)) * n ^ 2 / 2 -
                      (G.degree v : ℝ) * (n - (G.degree v : ℝ)) -
                      (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              dsimp [Δ]
              ring
            have h2 : Δ * (∑ v : V, (G.degree v : ℝ) ^ (r' - 1)) ≤
                ∑ v : V, (G.degree v : ℝ) ^ (r' - 1) *
                  (e + D - (∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ)) -
                    (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2) := by
              linarith
            have h3 := mul_le_mul_of_nonneg_left h2 hC'_pos.le
            have hfactor : C' * (∑ v : V, (G.degree v : ℝ) ^ (r' - 1) *
                  (e + D - (∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ)) -
                    (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2)) =
                ∑ v : V, C' * (G.degree v : ℝ) ^ (r' - 1) *
                  (e + D - (∑ u ∈ Finset.univ \ G.neighborFinset v, (G.degree u : ℝ)) -
                    (1 - 1 / (r' : ℝ)) * (G.degree v : ℝ) ^ 2 / 2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              ring
            linarith
          have hr_ge3 : 3 ≤ r' + 1 := by omega
          have htang : ∀ v : V,
              (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) * ((r' + 1 : ℕ) : ℝ) * n ^ (r' - 2) *
                  ((G.degree v : ℝ) - (((r' + 1 : ℕ) : ℝ) - 3) / ((r' + 1 : ℕ) : ℝ) * n) ≤
                (G.degree v : ℝ) ^ (r' - 1) := by
            intro v
            have hpt := pow_tangent_lower_bound hr_ge3
              (by positivity : 0 ≤ (G.degree v : ℝ) / n)
            rw [show (r' + 1) - 2 = r' - 1 by omega] at hpt
            have hmul := mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ n ^ (r' - 1))
            have hrhs : n ^ (r' - 1) * ((G.degree v : ℝ) / n) ^ (r' - 1) =
                (G.degree v : ℝ) ^ (r' - 1) := by
              rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hn_pos.ne')]
            have hn_pow : n ^ (r' - 1) = n ^ (r' - 2) * n := by
              rw [show r' - 1 = (r' - 2) + 1 by omega, pow_succ]
            have hlhs : n ^ (r' - 1) * ((1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) *
                  ((r' + 1 : ℕ) : ℝ) * ((G.degree v : ℝ) / n -
                    (((r' + 1 : ℕ) : ℝ) - 3) / ((r' + 1 : ℕ) : ℝ))) =
                (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) * ((r' + 1 : ℕ) : ℝ) * n ^ (r' - 2) *
                  ((G.degree v : ℝ) - (((r' + 1 : ℕ) : ℝ) - 3) / ((r' + 1 : ℕ) : ℝ) * n) := by
              rw [hn_pow]
              field_simp
            linarith
          have hsum_tang :
              (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) * ((r' + 1 : ℕ) : ℝ) * n ^ (r' - 2) *
                  ((∑ v : V, (G.degree v : ℝ)) -
                    n * ((((r' + 1 : ℕ) : ℝ) - 3) / ((r' + 1 : ℕ) : ℝ) * n)) ≤
                ∑ v : V, (G.degree v : ℝ) ^ (r' - 1) := by
            have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ htang v
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul] at h1
            exact h1
          have hdeg_diff :
              ((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ) * n ^ 2 ≤
                ((r' + 1 : ℕ) : ℝ) *
                  ((∑ v : V, (G.degree v : ℝ)) -
                    n * ((((r' + 1 : ℕ) : ℝ) - 3) / ((r' + 1 : ℕ) : ℝ) * n)) := by
            have h1 : ((r' + 1 : ℕ) : ℝ) * ((r' : ℝ) / ((r' : ℝ) + 2) * n ^ 2 -
                  n * ((((r' + 1 : ℕ) : ℝ) - 3) / ((r' + 1 : ℕ) : ℝ) * n)) -
                ((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ) * n ^ 2 =
                ((r' : ℝ) / (((r' : ℝ) + 1) * ((r' : ℝ) + 2))) * n ^ 2 := by
              have hc1 : ((r' + 1 : ℕ) : ℝ) = (r' : ℝ) + 1 := by push_cast; ring
              have hc2 : ((r' + 2 : ℕ) : ℝ) = (r' : ℝ) + 2 := by push_cast; ring
              rw [hc1, hc2]
              field_simp
              ring
            have h2 : 0 ≤ ((r' : ℝ) / (((r' : ℝ) + 1) * ((r' : ℝ) + 2))) * n ^ 2 := by positivity
            nlinarith
          have hbase_nonneg : 0 ≤ 1 - 2 / ((r' + 1 : ℕ) : ℝ) := by
            have h3 : (3 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by exact_mod_cast hr_ge3
            rw [sub_nonneg, div_le_one hr1_pos]
            linarith
          have hexp_bound := exp_neg_two_le_one_sub_two_div_pow hr_ge3
          rw [show (r' + 1) - 2 = r' - 1 by omega] at hexp_bound
          have hn_pow2 : n ^ (r' - 2) * n ^ 2 = n ^ r' := by
            rw [← pow_add, show r' - 2 + 2 = r' by omega]
          have hpow_deg :
              Real.exp (-2 : ℝ) * (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) * n ^ r' ≤
                ∑ v : V, (G.degree v : ℝ) ^ (r' - 1) := by
            have hstep1 :
                (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) *
                    (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) * n ^ r' ≤
                  (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) * ((r' + 1 : ℕ) : ℝ) * n ^ (r' - 2) *
                    ((∑ v : V, (G.degree v : ℝ)) -
                      n * ((((r' + 1 : ℕ) : ℝ) - 3) / ((r' + 1 : ℕ) : ℝ) * n)) := by
              have hm := mul_le_mul_of_nonneg_left hdeg_diff
                (by positivity : 0 ≤ (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) * n ^ (r' - 2))
              have hl : (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) * n ^ (r' - 2) *
                    (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ) * n ^ 2) =
                  (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) *
                    (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) * n ^ r' := by
                calc _ = (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) *
                        (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) * (n ^ (r' - 2) * n ^ 2) := by
                      ring
                  _ = _ := by rw [hn_pow2]
              linarith [show (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) * n ^ (r' - 2) *
                    (((r' + 1 : ℕ) : ℝ) * ((∑ v : V, (G.degree v : ℝ)) -
                      n * ((((r' + 1 : ℕ) : ℝ) - 3) / ((r' + 1 : ℕ) : ℝ) * n))) =
                  (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) * ((r' + 1 : ℕ) : ℝ) * n ^ (r' - 2) *
                    ((∑ v : V, (G.degree v : ℝ)) -
                      n * ((((r' + 1 : ℕ) : ℝ) - 3) / ((r' + 1 : ℕ) : ℝ) * n)) by ring]
            have hstep2 :
                Real.exp (-2 : ℝ) * (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) * n ^ r' ≤
                  (1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1) *
                    (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) * n ^ r' := by
              have hfac_nonneg :
                  0 ≤ (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) * n ^ r' := by positivity
              have hm := mul_le_mul_of_nonneg_right hexp_bound hfac_nonneg
              linarith [mul_assoc (Real.exp (-2 : ℝ))
                  (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) (n ^ r'),
                mul_assoc ((1 - 2 / ((r' + 1 : ℕ) : ℝ)) ^ (r' - 1))
                  (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) (n ^ r')]
            exact hstep2.trans (hstep1.trans hsum_tang)
          have hmul_CΔ := mul_le_mul_of_nonneg_left hpow_deg
            (by positivity : 0 ≤ C' * Δ)
          have hfin_eq :
              C' * Δ * (Real.exp (-2 : ℝ) * (((r' + 2 : ℕ) : ℝ) / ((r' + 1 : ℕ) : ℝ)) *
                  n ^ r') =
                ((r' + 2 : ℕ) : ℝ) *
                  ((n ^ ((r' + 1) - 1) /
                    (Real.exp (2 * ((r' + 1 : ℕ) : ℝ)) * ((r' + 1).factorial : ℝ))) * Δ) := by
            have hfac_succ : ((r' + 1).factorial : ℝ) =
                ((r' + 1 : ℕ) : ℝ) * (r'.factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            have hexp_succ : Real.exp (2 * ((r' + 1 : ℕ) : ℝ)) =
                Real.exp (2 * (r' : ℝ)) * Real.exp 2 := by
              have hcast : 2 * ((r' + 1 : ℕ) : ℝ) = 2 * (r' : ℝ) + 2 := by push_cast; ring
              rw [hcast, Real.exp_add]
            rw [Nat.add_sub_cancel, hfac_succ, hexp_succ, Real.exp_neg]
            dsimp [C']
            field_simp
          have hr2_pos : (0 : ℝ) < ((r' + 2 : ℕ) : ℝ) := by positivity
          have hcomb_final : ((r' + 2 : ℕ) : ℝ) *
              ((n ^ ((r' + 1) - 1) /
                (Real.exp (2 * ((r' + 1 : ℕ) : ℝ)) * ((r' + 1).factorial : ℝ))) * Δ) ≤
              ((r' + 2 : ℕ) : ℝ) * (#(G.cliqueFinset (r' + 2)) : ℝ) :=
            hfin_eq ▸ hmul_CΔ.trans hsum_vert
          exact le_of_mul_le_mul_left hcomb_final hr2_pos

theorem cliquesupersat_multipartite (r : ℕ) (hr : 1 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Fintype.card V : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))) *
        ((#G.edgeFinset : ℝ) + (G.partiteDist r : ℝ) -
          (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2) ≤
      (#(G.cliqueFinset (r + 1)) : ℝ) :=
  cliquesupersat_multipartite_aux r hr G

theorem cliquesupersat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (x : ℝ)
    (hfar : IsFarFromPartite G r x) :
    ((Fintype.card V : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))) *
        ((#G.edgeFinset : ℝ) + x - (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2) ≤
      (#(G.cliqueFinset (r + 1)) : ℝ) := by
  have hx : x ≤ (G.partiteDist r : ℝ) :=
    (isFarFromPartite_iff_le_partiteDist G hr x).mp hfar
  have hpre : 0 ≤ (Fintype.card V : ℝ) ^ (r - 1) /
      (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)) := by positivity
  have hmono :
      ((Fintype.card V : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))) *
          ((#G.edgeFinset : ℝ) + x - (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2) ≤
        ((Fintype.card V : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))) *
          ((#G.edgeFinset : ℝ) + (G.partiteDist r : ℝ) -
            (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hpre
  exact hmono.trans (cliquesupersat_multipartite r hr G)

end Papers.arxiv_2003_12917
