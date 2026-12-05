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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.StructuralDecomposition.ModularWidth
public import Papers.arxiv_2008_07898.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# MESP Structural Theory for Modular Width (Section 3.1 of arXiv:2008.07898)

This module formalizes the structural lemmas of Subsection 3.1 of Kučera–Suchý (`arXiv:2008.07898`,
`main.tex:365–423`); the executable algorithm and multi-tape Turing-machine FPT proof live in
`Papers/arxiv_2008_07898/ModularWidthFPT.lean`:
- Complete join (operation `(O3)`) MESP characterization (`hasMESP_of_join_pos`,
  `hasMESP_zero_iff_exists_dist_eq_card_sub_one`).
- Lemma `th:single_vertex` (`exists_mesp_at_most_one_per_module`).
- Lemma `th:modular-width--substitute-p`:
  - Disproof (`modular_width_substitute_length_zero_counterexample`) showing the literal statement
    fails for length-`0` paths (recorded in `README.md` `## Formalization Notes`).
  - Sharp repair (`substitute_module_vertex_ecc_eq`) for shortest paths of positive length
    containing a unique vertex from the module, plus length-`0` to length-`1` extension
    (`exists_mesp_pos_length_of_nontrivial`).
- Shortest-path uniqueness and `≤ 2 ^ w` bound (`shortest_path_eq_of_support_toFinset_eq`,
  `card_shortest_path_vertex_sets_le`), and Gallai maximal-module equivalence (`SameMaxModule`).
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph

/-! ### 1. Zero-Eccentricity and Complete Join (`(O3)`) Cases -/

section JoinAndZero

variable {V W : Type*}

/-- A connected finite graph has a shortest path of eccentricity `0` iff there exist vertices at
distance `Fintype.card V - 1` (i.e., `G` is a path graph). -/
theorem hasMESP_zero_iff_exists_dist_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) :
    HasMESP G 0 ↔ ∃ u v : V, G.dist u v = Fintype.card V - 1 := by
  classical
  rw [hasMESP_iff]
  constructor
  · rintro ⟨u, v, p, hp, hecc⟩
    have hall : ∀ x : V, x ∈ p.support := fun x => by
      obtain ⟨s, hs, hle⟩ := hasEccentricityLe_iff.mp hecc x
      have h0 : G.edist x s = 0 := le_antisymm hle zero_le
      exact (SimpleGraph.edist_eq_zero_iff.mp h0) ▸ hs
    have hcard : p.support.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hp.isPath.support_nodup]
      have : p.support.toFinset = Finset.univ := by ext x; simp [hall x]
      rw [this, Finset.card_univ]
    have hlen := Walk.length_support p
    refine ⟨u, v, ?_⟩
    rw [← isShortestPath_iff.mp hp]; omega
  · rintro ⟨u, v, hdist⟩
    obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn u v)
    have hsp : IsShortestPath G p := isShortestPath_iff.mpr hp
    have hcard : p.support.toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup hsp.isPath.support_nodup, Walk.length_support, hp, hdist]
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hConn.nonempty
      omega
    have huniv : p.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    refine ⟨u, v, p, hsp, hasEccentricityLe_iff.mpr fun x => ⟨x, ?_, by simp⟩⟩
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)

/-- In any complete join `G₁.join G₂` of nonempty graphs, every cross-edge `(.inl u, .inr v)` is a
shortest path of eccentricity at most `1` (`main.tex:374–375`). -/
theorem hasEccentricityLe_one_of_join {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (u : V) (v : W) :
    let e : (G₁.join G₂).Walk (.inl u) (.inr v) :=
      Walk.cons (SimpleGraph.join_adj_inl_inr u v) Walk.nil
    IsShortestPath (G₁.join G₂) e ∧ HasEccentricityLe (G₁.join G₂) {x | x ∈ e.support} 1 := by
  intro e
  have hsp : IsShortestPath (G₁.join G₂) e := by
    rw [isShortestPath_iff]
    have hle : (G₁.join G₂).dist (.inl u) (.inr v) ≤ 1 := (G₁.join G₂).dist_le e
    have hpos : 1 ≤ (G₁.join G₂).dist (.inl u) (.inr v) := by
      by_contra h0
      have hd0 : (G₁.join G₂).dist (.inl u) (.inr v) = 0 := by omega
      have hne : (Sum.inl u : V ⊕ W) ≠ Sum.inr v := by simp
      exact hne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
        (not_not.mpr e.reachable))
    change 1 = _; omega
  refine ⟨hsp, hasEccentricityLe_iff.mpr fun x => ?_⟩
  cases x with
  | inl a =>
    refine ⟨.inr v, by simp [e], ?_⟩
    rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
    exact Or.inl (SimpleGraph.join_adj_inl_inr a v)
  | inr b =>
    refine ⟨.inl u, by simp [e], ?_⟩
    rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
    exact Or.inl (SimpleGraph.join_adj_inl_inr u b).symm

/-- For `k ≥ 1`, every complete join of nonempty graphs satisfies `HasMESP (G₁.join G₂) k`. -/
theorem hasMESP_of_join_pos [Nonempty V] [Nonempty W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {k : ℕ} (hk : 1 ≤ k) : HasMESP (G₁.join G₂) k := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v⟩ := ‹Nonempty W›
  obtain ⟨hsp, hecc⟩ := hasEccentricityLe_one_of_join (G₁ := G₁) (G₂ := G₂) u v
  exact HasMESP.mono (hasMESP_iff.mpr ⟨.inl u, .inr v, _, hsp, hecc⟩) hk

/-- In any connected graph on at least `2` vertices, any shortest path of length `0` with
eccentricity at most `k` (`k ≥ 1`) extends to a shortest path of length `1` with
eccentricity at most `k`. -/
theorem exists_mesp_pos_length_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    (hConn : G.Connected) {k : ℕ} (hM : HasMESP G k) :
    ∃ (u v : V) (p : G.Walk u v),
      1 ≤ p.length ∧ IsShortestPath G p ∧ HasEccentricityLe G {x | x ∈ p.support} k := by
  obtain ⟨u, v, p, hp, hecc⟩ := hasMESP_iff.mp hM
  by_cases hlen : 1 ≤ p.length
  · exact ⟨u, v, p, hlen, hp, hecc⟩
  · have hp0 : p.length = 0 := by omega
    obtain ⟨w, hw⟩ := exists_ne u
    obtain ⟨q⟩ := hConn u w
    have hq_ne : ¬q.Nil := Walk.not_nil_of_ne hw.symm
    let e : G.Walk u q.snd := Walk.cons (q.adj_snd hq_ne) Walk.nil
    have he_sp : IsShortestPath G e := by
      rw [isShortestPath_iff]
      have h1 : G.dist u q.snd ≤ 1 := G.dist_le e
      have h2 : 1 ≤ G.dist u q.snd := by
        by_contra h0
        have hd0 : G.dist u q.snd = 0 := by omega
        have := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
          (not_not.mpr e.reachable)
        exact (q.adj_snd hq_ne).ne this
      change 1 = _; omega
    refine ⟨u, q.snd, e, le_rfl, he_sp, hasEccentricityLe_iff.mpr fun z => ?_⟩
    obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hecc z
    have hsu : s = u := by
      cases p with
      | nil => simpa using hs
      | cons _ _ => simp at hp0
    exact ⟨u, by simp [e], hsu ▸ hd⟩

end JoinAndZero

/-! ### 2. Distance Invariance Across Modules, Lemma `th:single_vertex`, and Substitution -/

section ModularLemmas

variable {V : Type*}

/-- Any vertex `z ∉ M` outside a module `M` has identical extended distance to all vertices of `M`.
-/
theorem IsModule.edist_eq {G : SimpleGraph V} {M : Set V} (hM : G.IsModule M)
    {z a b : V} (hz : z ∉ M) (ha : a ∈ M) (hb : b ∈ M) :
    G.edist z a = G.edist z b := by
  have hle : ∀ {x y : V}, x ∈ M → y ∈ M → G.edist z x ≤ G.edist z y := by
    intro x y hx hy
    by_cases hreach : G.Reachable z y
    · obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
      rw [← SimpleGraph.Reachable.coe_dist_eq_edist hreach, ← hp]
      -- Replace the suffix of `p` starting at the first vertex in `M` by a direct edge to `x`!
      have haux : ∀ {u v : V} (q : G.Walk u v), u ∉ M → v ∈ M → G.edist u x ≤ q.length := by
        intro u v q
        induction q with
        | nil => intro hu hv; exact (hu hv).elim
        | @cons u w v huw q' ih =>
          intro hu hv
          by_cases hw : w ∈ M
          · have hux : G.Adj u x := (hM.adj_iff hu hw hx).mp huw
            exact (SimpleGraph.edist_le (Walk.cons hux Walk.nil)).trans (by simp)
          · calc G.edist u x ≤ G.edist u w + G.edist w x := SimpleGraph.edist_triangle
              _ ≤ 1 + q'.length :=
                add_le_add ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl huw)) (ih hw hv)
              _ = ((Walk.cons huw q').length : ℕ∞) := by simp [add_comm]
      exact haux p hz hy
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hreach]; exact le_top
  exact le_antisymm (hle ha hb) (hle hb ha)

/-- **Lemma `th:single_vertex` (`main.tex:379–392`)**: for any connected graph `G` and modular
partition `P : I → Set V` into at least `2` parts, if `HasMESP G k` (`1 ≤ k`), then there exists a
shortest path of positive length and eccentricity at most `k` containing at most one vertex from
each
module `P i`. -/
theorem exists_mesp_at_most_one_per_module {I : Type*} [Fintype I] {G : SimpleGraph V}
    {P : I → Set V} (hConn : G.Connected) (hP : G.IsModularPartition P) (hI : 2 ≤ Fintype.card I)
    {k : ℕ} (hk : 1 ≤ k) (hM : HasMESP G k) :
    ∃ (u v : V) (p : G.Walk u v),
      1 ≤ p.length ∧ IsShortestPath G p ∧ HasEccentricityLe G {x | x ∈ p.support} k ∧
      ∀ i : I, ∀ x ∈ p.support, ∀ y ∈ p.support, x ∈ P i → y ∈ P i → x = y := by
  have : Nontrivial V := by
    have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i, j, hij⟩ := exists_pair_ne I
    obtain ⟨a, ha⟩ := hP.nonempty i
    obtain ⟨b, hb⟩ := hP.nonempty j
    exact ⟨⟨a, b, fun heq => Set.disjoint_left.mp (hP.disjoint hij) ha (heq ▸ hb)⟩⟩
  obtain ⟨u, v, p, hlen, hp, hecc⟩ := exists_mesp_pos_length_of_nontrivial hConn hM
  -- Helper: any proper module `M` (`∃ w ∉ M`) of a connected graph `G` has an external neighbor.
  have hex_nb : ∀ i : I, ∃ c : V, c ∉ P i ∧ ∀ x ∈ P i, G.Adj x c := by
    intro i
    have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j, hji⟩ := exists_ne i
    obtain ⟨a, ha⟩ := hP.nonempty i
    obtain ⟨b, hb⟩ := hP.nonempty j
    have hb_not : b ∉ P i := fun hm => Set.disjoint_left.mp (hP.disjoint hji) hb hm
    obtain ⟨q⟩ := hConn a b
    obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart (P i) ha hb_not
    exact ⟨d.snd, hd2, fun x hx => ((hP.isModule i).adj_iff_left hd2 hd1 hx).mp d.adj⟩
  -- Case 1: `p.length ≥ 3` cannot contain two distinct vertices from the same module `P i`.
  by_cases h3 : 3 ≤ p.length
  · classical
    refine ⟨u, v, p, hlen, hp, hecc, fun i x hx y hy hxi hyi => ?_⟩
    by_contra hxy
    have hnot_all : ¬∀ z ∈ p.support, z ∈ P i := by
      intro hall
      obtain ⟨c, hc_not, hc_adj⟩ := hex_nb i
      let q : G.Walk u v := Walk.cons (hc_adj u (hall u (Walk.start_mem_support p)))
        (Walk.cons (hc_adj v (hall v (Walk.end_mem_support p))).symm Walk.nil)
      have := hp.length_le q; simp [q] at this; omega
    obtain ⟨a, hpa, ha⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    obtain ⟨b, hpb, hb⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    have hab_ne : a ≠ b := fun heq => hxy (hpa.symm.trans (heq ▸ hpb))
    wlog hlt : a < b generalizing a b x y
    · exact this y hy x hx hyi hxi (Ne.symm hxy) b hpb hb a hpa ha hab_ne.symm (by omega)
    subst hpa; subst hpb
    push Not at hnot_all
    obtain ⟨z, hz, hz_not⟩ := hnot_all
    obtain ⟨r, hpr, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    subst hpr
    -- Find `t ≤ p.length` with `p.getVert t ∉ P i` adjacent to some vertex of `P i` on `p`:
    have hex_adj : ∃ t ≤ p.length, p.getVert t ∉ P i ∧
        ∃ s ≤ p.length, p.getVert s ∈ P i ∧ G.Adj (p.getVert s) (p.getVert t) := by
      by_cases hra : r < a
      · let S : Finset ℕ := (Finset.Ico r a).filter fun m => p.getVert m ∉ P i
        have hSne : S.Nonempty :=
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hra⟩, hz_not⟩⟩
        let m := S.max' hSne
        have hm := Finset.mem_filter.mp (Finset.max'_mem S hSne)
        have hma : m < a := (Finset.mem_Ico.mp hm.1).2
        have hm1 : p.getVert (m + 1) ∈ P i := by
          by_contra hnot
          by_cases heq : m + 1 = a
          · exact hnot (heq ▸ hxi)
          · have := Finset.le_max' S (m + 1) (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm.1).1; omega, by omega⟩, hnot⟩)
            omega
        exact ⟨m, by omega, hm.2, m + 1, by omega, hm1, (p.adj_getVert_succ (by omega)).symm⟩
      · have har : a < r := by
          have : r ≠ a := fun he => hz_not (he ▸ hxi)
          omega
        let S : Finset ℕ := (Finset.Ioc a r).filter fun m => p.getVert m ∉ P i
        have hSne : S.Nonempty :=
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨har, le_rfl⟩, hz_not⟩⟩
        let m := S.min' hSne
        have hm := Finset.mem_filter.mp (Finset.min'_mem S hSne)
        have ham : a < m := (Finset.mem_Ioc.mp hm.1).1
        have hmr : m ≤ r := (Finset.mem_Ioc.mp hm.1).2
        have hm1 : p.getVert (m - 1) ∈ P i := by
          by_contra hnot
          by_cases heq : m - 1 = a
          · exact hnot (heq ▸ hxi)
          · have := Finset.min'_le S (m - 1) (Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hnot⟩)
            omega
        have hadj : G.Adj (p.getVert (m - 1)) (p.getVert m) := by
          have h1 := p.adj_getVert_succ (show m - 1 < p.length by omega)
          rwa [show m - 1 + 1 = m by omega] at h1
        exact ⟨m, by omega, hm.2, m - 1, by omega, hm1, hadj⟩
    obtain ⟨t, ht_le, ht_not, s, _, hs_in, hst⟩ := hex_adj
    -- Any two vertices `x₁, x₂` on `p` with `G.Adj x₁ x₂` satisfy `|idx₁ - idx₂| ≤ 1`:
    have hstep : ∀ i₁ i₂, i₁ ≤ p.length → i₂ ≤ p.length →
        G.Adj (p.getVert i₁) (p.getVert i₂) → i₂ ≤ i₁ + 1 := fun i₁ i₂ h1 h2 hadj => by
      have htri := SimpleGraph.Reachable.dist_triangle_left
        (p.takeUntil (p.getVert i₁) (Walk.getVert_mem_support p i₁)).reachable (p.getVert i₂)
      rw [hp.dist_getVert h1, hp.dist_getVert h2] at htri
      have := G.dist_le (Walk.cons hadj Walk.nil); simp at this; omega
    have hta : G.Adj (p.getVert a) (p.getVert t) :=
      ((hP.isModule i).adj_iff_left ht_not hs_in hxi).mp hst
    have htb : G.Adj (p.getVert b) (p.getVert t) :=
      ((hP.isModule i).adj_iff_left ht_not hs_in hyi).mp hst
    have h1 := hstep a t ha ht_le hta
    have h2 := hstep t b ht_le hb htb.symm
    have h3' := hstep t a ht_le ha hta.symm
    have hne_ta : t ≠ a := fun h => ht_not (h ▸ hxi)
    have hne_tb : t ≠ b := fun h => ht_not (h ▸ hyi)
    -- Therefore `t = a + 1` and `b = a + 2`!
    by_cases ha0 : 0 < a
    · by_cases hm : p.getVert (a - 1) ∈ P i
      · have := hstep (a - 1) t (by omega) ht_le
          (((hP.isModule i).adj_iff_left ht_not hs_in hm).mp hst)
        omega
      · have hadj : G.Adj (p.getVert (a - 1)) (p.getVert a) := by
          have h := p.adj_getVert_succ (show a - 1 < p.length by omega)
          rwa [show a - 1 + 1 = a by omega] at h
        have := hstep (a - 1) b (by omega) hb (((hP.isModule i).adj_iff hm hxi hyi).mp hadj)
        omega
    · have hblt : b < p.length := by omega
      by_cases hm : p.getVert (b + 1) ∈ P i
      · have := hstep t (b + 1) ht_le (by omega)
          (((hP.isModule i).adj_iff ht_not hs_in hm).mp hst.symm)
        omega
      · have hadj : G.Adj (p.getVert b) (p.getVert (b + 1)) := p.adj_getVert_succ hblt
        have := hstep a (b + 1) ha (by omega)
          (((hP.isModule i).adj_iff_left hm hyi hxi).mp hadj)
        omega
  · -- Case 2: `1 ≤ p.length ≤ 2`.
    classical
    by_cases huniq : ∀ i : I, ∀ x ∈ p.support, ∀ y ∈ p.support, x ∈ P i → y ∈ P i → x = y
    · exact ⟨u, v, p, hlen, hp, hecc, huniq⟩
    · push Not at huniq
      obtain ⟨i, a, ha, b, hb, hai, hbi, hab⟩ := huniq
      -- Pick `c ∉ P i` adjacent to `P i`: prefer a vertex on `p` outside `P i` if one exists!
      have hc_ex : ∃ c : V, c ∉ P i ∧ G.Adj b c ∧
          ∀ z : V, z ∉ P i → ∀ s ∈ p.support,
            G.edist z b ≤ G.edist z s ∨ G.edist z c ≤ G.edist z s := by
        by_cases hex_p : ∃ x ∈ p.support, x ∉ P i
        · obtain ⟨x, hx, hxi⟩ := hex_p
          have hsup3 : ∀ s ∈ p.support, s = a ∨ s = b ∨ s = x := by
            have h3sub : ({a, b, x} : Finset V) ⊆ p.support.toFinset := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [List.mem_toFinset]; rcases hz with rfl | rfl | rfl <;> assumption
            have hne_ax : a ≠ x := fun h => hxi (h ▸ hai)
            have hne_bx : b ≠ x := fun h => hxi (h ▸ hbi)
            have hcard3 : ({a, b, x} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, hne_ax]), Finset.card_pair hne_bx]
            have hlen3 : p.support.toFinset.card ≤ 3 := by
              rw [List.toFinset_card_of_nodup hp.isPath.support_nodup, Walk.length_support]; omega
            have heq_set : p.support.toFinset = {a, b, x} :=
              (Finset.eq_of_subset_of_card_le h3sub (by omega)).symm
            intro s hs
            have : s ∈ ({a, b, x} : Finset V) := heq_set ▸ List.mem_toFinset.mpr hs
            simpa using this
          have hbx : G.Adj b x := by
            obtain ⟨k, hkx, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
            have hnb : ∃ y ∈ p.support, G.Adj y x := by
              by_cases hk0 : k = 0
              · exact ⟨p.getVert 1, Walk.getVert_mem_support p 1,
                  (hk0 ▸ hkx) ▸ (p.adj_getVert_succ (by omega)).symm⟩
              · have h1 := p.adj_getVert_succ (show k - 1 < p.length by omega)
                rw [show k - 1 + 1 = k by omega, hkx] at h1
                exact ⟨p.getVert (k - 1), Walk.getVert_mem_support p (k - 1), h1⟩
            obtain ⟨y, hy_mem, hyx⟩ := hnb
            rcases hsup3 y hy_mem with rfl | rfl | rfl
            · exact ((hP.isModule i).adj_iff_left hxi hai hbi).mp hyx
            · exact hyx
            · exact (G.loopless.irrefl _ hyx).elim
          refine ⟨x, hxi, hbx, fun z hz s hs => ?_⟩
          rcases hsup3 s hs with rfl | rfl | rfl
          · exact Or.inl (le_of_eq (IsModule.edist_eq (hP.isModule i) hz hbi hai))
          · exact Or.inl le_rfl
          · exact Or.inr le_rfl
        · push Not at hex_p
          obtain ⟨c, hc_not, hc_adj⟩ := hex_nb i
          exact ⟨c, hc_not, hc_adj b hbi, fun z hz s hs =>
            Or.inl (le_of_eq (IsModule.edist_eq (hP.isModule i) hz hbi (hex_p s hs)))⟩
      obtain ⟨c, hc_not, hbc, hc_dom⟩ := hc_ex
      let p' : G.Walk b c := Walk.cons hbc Walk.nil
      have hp'_sp : IsShortestPath G p' := by
        rw [isShortestPath_iff]
        have h1 : G.dist b c ≤ 1 := G.dist_le p'
        have h2 : 1 ≤ G.dist b c := by
          by_contra h0; have hd0 : G.dist b c = 0 := by omega
          exact hbc.ne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
            (not_not.mpr p'.reachable))
        change 1 = _; omega
      refine ⟨b, c, p', le_rfl, hp'_sp, hasEccentricityLe_iff.mpr fun z => ?_,
        fun j x hx y hy hxj hyj => ?_⟩
      · by_cases hz : z ∈ P i
        · refine ⟨c, by simp [p'], ?_⟩
          have hzc : G.Adj z c := ((hP.isModule i).adj_iff_left hc_not hbi hz).mp hbc
          exact ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl hzc)).trans
            (by exact_mod_cast hk)
        · obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hecc z
          rcases hc_dom z hz s hs with hle | hle
          · exact ⟨b, by simp [p'], hle.trans hd⟩
          · exact ⟨c, by simp [p'], hle.trans hd⟩
      · simp only [p', Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · have hij : i = j := hP.eq_of_mem hbi hxj
          exact (hc_not (hij ▸ hyj)).elim
        · have hij : i = j := hP.eq_of_mem hbi hyj
          exact (hc_not (hij ▸ hxj)).elim
        · rfl

/-- **Disproof of literal Lemma `th:modular-width--substitute-p` (`main.tex:397–409`)**:
for a length-`0` shortest path `P = (p)`, substituting `p ∈ G_i` by another vertex `p' ∈ G_i` can
strictly increase the eccentricity (here `G` is `P_3` with its middle vertex blown up to `K_{1,2}`:
the center `1` has eccentricity `1`, while a leaf `2` in the same module has eccentricity `2`). -/
theorem modular_width_substitute_length_zero_counterexample :
    ∃ (G : SimpleGraph (Fin 5)) (P : Fin 3 → Set (Fin 5)) (p p' : Fin 5),
      G.Connected ∧ G.IsModularPartition P ∧ p ∈ P 1 ∧ p' ∈ P 1 ∧
      IsShortestPath G (Walk.nil : G.Walk p p) ∧
      HasEccentricityLe G {x | x ∈ (Walk.nil : G.Walk p p).support} 1 ∧
      ¬HasEccentricityLe G {x | x ∈ (Walk.nil : G.Walk p' p').support} 1 := by
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b =>
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
    (a = 4 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 3))
  let P : Fin 3 → Set (Fin 5) := fun
    | 0 => {0}
    | 1 => {1, 2, 3}
    | 2 => {4}
  have h10 : G.Adj 1 0 := by simp [G, SimpleGraph.fromRel_adj]
  have h12 : G.Adj 1 2 := by simp [G, SimpleGraph.fromRel_adj]
  have h13 : G.Adj 1 3 := by simp [G, SimpleGraph.fromRel_adj]
  have h14 : G.Adj 1 4 := by simp [G, SimpleGraph.fromRel_adj]
  have h23 : ¬G.Adj 2 3 := by simp [G, SimpleGraph.fromRel_adj]
  have h20 : G.Adj 2 0 := by simp [G, SimpleGraph.fromRel_adj]
  have h24 : G.Adj 2 4 := by simp [G, SimpleGraph.fromRel_adj]
  have h30 : G.Adj 3 0 := by simp [G, SimpleGraph.fromRel_adj]
  have h34 : G.Adj 3 4 := by simp [G, SimpleGraph.fromRel_adj]
  refine ⟨G, P, 1, 2, ?_, ?_, by simp [P], by simp [P], ?_, ?_, ?_⟩
  · refine ⟨fun x y => ?_⟩
    have hr : ∀ z : Fin 5, G.Reachable 1 z := fun z => by
      fin_cases z
      · exact h10.reachable
      · exact Reachable.rfl
      · exact h12.reachable
      · exact h13.reachable
      · exact h14.reachable
    exact (hr x).symm.trans (hr y)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [P]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [P, Set.disjoint_left] at hij ⊢
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases x
      · exact ⟨0, rfl⟩
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl)⟩
      · exact ⟨1, Or.inr (Or.inr rfl)⟩
      · exact ⟨2, rfl⟩
    · intro i x hx u v hu hv
      fin_cases i
      · simp only [P, Set.mem_singleton_iff] at hu hv; subst hu; subst hv; rfl
      · simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hu hv
        have hx' : x = 0 ∨ x = 4 := by fin_cases x <;> simp_all
        rcases hx' with rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl <;>
          simp [G, SimpleGraph.fromRel_adj]
      · simp only [P, Set.mem_singleton_iff] at hu hv; subst hu; subst hv; rfl
  · rw [isShortestPath_iff]; simp
  · rw [hasEccentricityLe_iff]; intro z
    refine ⟨1, by simp, ?_⟩
    rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
    fin_cases z
    · exact Or.inl h10.symm
    · exact Or.inr rfl
    · exact Or.inl h12.symm
    · exact Or.inl h13.symm
    · exact Or.inl h14.symm
  · intro hecc
    obtain ⟨s, hs, hle⟩ := hasEccentricityLe_iff.mp hecc 3
    simp only [Walk.support_nil, List.mem_singleton] at hs
    subst hs
    rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hle
    rcases hle with h | h
    · exact h23 h.symm
    · exact absurd h (by decide)

/-- **Sharp repair of Lemma `th:modular-width--substitute-p` (`main.tex:397–409`)**:
if `M` is a module of `G`, `p` is a shortest path of positive length (`1 ≤ p.length`) intersecting
`M` at a single vertex `x`, and `x' ∈ M`, then replacing `x` by `x'` yields a shortest path `p'` of
equal length and identical eccentricity. -/
theorem substitute_module_vertex_ecc_eq {G : SimpleGraph V} {M : Set V} (hM : G.IsModule M)
    {u v : V} (p : G.Walk u v) (hp : IsShortestPath G p) (hlen : 1 ≤ p.length)
    {x x' : V} (hx : x ∈ p.support) (hxM : x ∈ M) (hx'M : x' ∈ M)
    (huniq : ∀ y ∈ p.support, y ∈ M → y = x) :
    ∃ p' : G.Walk (@ite V (u = x) (Classical.propDecidable _) x' u)
        (@ite V (v = x) (Classical.propDecidable _) x' v),
      IsShortestPath G p' ∧ p'.length = p.length ∧
      (∀ z : V, z ∈ p'.support ↔ (z ∈ p.support ∧ z ≠ x) ∨ z = x') ∧
      ∀ k : ℕ, HasEccentricityLe G {z | z ∈ p'.support} k ↔
        HasEccentricityLe G {z | z ∈ p.support} k := by
  classical
  -- Construct `p'` by replacing `x` with `x'` on every step of `p`!
  let sub : V → V := fun z => if z = x then x' else z
  have hsub_adj : ∀ {a b : V}, a ∈ p.support → b ∈ p.support → G.Adj a b →
    G.Adj (sub a) (sub b) := by
    intro a b ha hb hab
    dsimp only [sub]
    by_cases hax : a = x <;> by_cases hbx : b = x
    · subst hax; subst hbx; exact (G.loopless.irrefl _ hab).elim
    · subst hax; rw [ite_eq_left rfl, ite_eq_right hbx]
      have hb_not : b ∉ M := fun hm => hbx (huniq b hb hm)
      exact (hM.adj_iff_left hb_not hxM hx'M).mp hab
    · subst hbx; rw [ite_eq_right hax, ite_eq_left rfl]
      have ha_not : a ∉ M := fun hm => hax (huniq a ha hm)
      exact (hM.adj_iff ha_not hxM hx'M).mp hab
    · rw [ite_eq_right hax, ite_eq_right hbx]; exact hab
  have hwalk : ∀ {a b : V} (q : G.Walk a b),
      (∀ z ∈ q.support, z ∈ p.support) →
      ∃ q' : G.Walk (sub a) (sub b), q'.length = q.length ∧ q'.support = q.support.map sub := by
    intro a b q
    induction q with
    | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
    | @cons a c b hac q' ih =>
      intro hsub
      obtain ⟨r, hrlen, hrsup⟩ := ih (fun z hz => hsub z (by simp [hz]))
      have ha_mem : a ∈ p.support := hsub a (by simp)
      have hc_mem : c ∈ p.support := hsub c (by simp)
      refine ⟨Walk.cons (hsub_adj ha_mem hc_mem hac) r, by simp [hrlen], by simp [hrsup]⟩
  obtain ⟨p', hp'len, hp'sup⟩ := hwalk p (fun _ h => h)
  -- `p'` is shortest because `G.dist (sub u) (sub v) = G.dist u v`!
  have hdist_eq : G.dist (sub u) (sub v) = G.dist u v := by
    have huv_ne : u ≠ v := by
      intro heq; subst heq
      have hnil : p = Walk.nil := by
        cases p with
        | nil => rfl
        | cons _ _ =>
          exact ((List.nodup_cons.mp hp.isPath.support_nodup).1 (Walk.end_mem_support _)).elim
      rw [hnil] at hlen; simp at hlen
    by_cases hux : u = x
    · subst hux
      have hv_not : v ∉ M := fun hm => huv_ne.symm (huniq v (Walk.end_mem_support p) hm)
      have hsu : sub u = x' := ite_eq_left rfl
      have hsv : sub v = v := ite_eq_right huv_ne.symm
      rw [hsu, hsv]
      have hed := IsModule.edist_eq hM hv_not hx'M hxM
      rw [SimpleGraph.edist_comm (u := v) (v := x'),
        SimpleGraph.edist_comm (u := v) (v := u)] at hed
      have hpr : G.Reachable x' v := by rw [← hsu, ← hsv]; exact p'.reachable
      rw [← SimpleGraph.Reachable.coe_dist_eq_edist hpr,
        ← SimpleGraph.Reachable.coe_dist_eq_edist p.reachable] at hed
      exact Nat.cast_injective hed
    · by_cases hvx : v = x
      · subst hvx
        have hu_not : u ∉ M := fun hm => huv_ne (huniq u (Walk.start_mem_support p) hm)
        have hsu : sub u = u := ite_eq_right hux
        have hsv : sub v = x' := ite_eq_left rfl
        rw [hsu, hsv]
        have hed := IsModule.edist_eq hM hu_not hx'M hxM
        have hpr : G.Reachable u x' := by rw [← hsu, ← hsv]; exact p'.reachable
        rw [← SimpleGraph.Reachable.coe_dist_eq_edist hpr,
          ← SimpleGraph.Reachable.coe_dist_eq_edist p.reachable] at hed
        exact Nat.cast_injective hed
      · rw [show sub u = u from ite_eq_right hux, show sub v = v from ite_eq_right hvx]
  have hp'_sp : IsShortestPath G p' := by
    rw [isShortestPath_iff, hp'len, hdist_eq, ← isShortestPath_iff.mp hp]
  have hsup_iff : ∀ z : V, z ∈ p'.support ↔ (z ∈ p.support ∧ z ≠ x) ∨ z = x' := by
    intro z
    rw [hp'sup, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hwx : w = x
      · exact Or.inr (ite_eq_left hwx)
      · have hsw : sub w = w := ite_eq_right hwx
        rw [hsw]; exact Or.inl ⟨hw, hwx⟩
    · rintro (⟨hz, hzx⟩ | rfl)
      · exact ⟨z, hz, ite_eq_right hzx⟩
      · exact ⟨x, hx, ite_eq_left rfl⟩
  -- Since `1 ≤ p.length`, `p` contains a neighbor `w ∉ M` of `x`, which is also adjacent to `x'`!
  have hex_w : ∃ w ∈ p.support, w ∉ M ∧ G.Adj x w ∧ G.Adj x' w := by
    obtain ⟨i, hxi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hi0 : i = 0
    · subst hi0
      have hadj : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      rw [hxi] at hadj
      have hw_mem : p.getVert 1 ∈ p.support := Walk.getVert_mem_support p 1
      have hw_ne : p.getVert 1 ≠ x := hadj.ne.symm
      have hw_not : p.getVert 1 ∉ M := fun hm => hw_ne (huniq _ hw_mem hm)
      exact ⟨p.getVert 1, hw_mem, hw_not, hadj, (hM.adj_iff_left hw_not hxM hx'M).mp hadj⟩
    · have hadj : G.Adj (p.getVert (i - 1)) (p.getVert i) := by
        have := p.adj_getVert_succ (show i - 1 < p.length by omega)
        rwa [show i - 1 + 1 = i by omega] at this
      rw [hxi] at hadj
      have hw_mem : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p (i - 1)
      have hw_ne : p.getVert (i - 1) ≠ x := hadj.ne
      have hw_not : p.getVert (i - 1) ∉ M := fun hm => hw_ne (huniq _ hw_mem hm)
      exact ⟨p.getVert (i - 1), hw_mem, hw_not, hadj.symm,
        (hM.adj_iff_left hw_not hxM hx'M).mp hadj.symm⟩
  obtain ⟨w, hw_mem, hw_not, hxw, hx'w⟩ := hex_w
  have hw_ne : w ≠ x := fun h => hw_not (h ▸ hxM)
  have hw_mem' : w ∈ p'.support := (hsup_iff w).mpr (Or.inl ⟨hw_mem, hw_ne⟩)
  -- Check `HasEccentricityLe` equivalence for every `k : ℕ`:
  refine ⟨p', hp'_sp, hp'len, hsup_iff, fun k => ?_⟩
  have h1 : ∀ {z : V}, HasEccentricityLe G {s | s ∈ p.support} k →
      ∃ s ∈ p'.support, G.edist z s ≤ k := by
    intro z hecc
    by_cases hzM : z ∈ M
    · by_cases hzx' : z = x'
      · exact ⟨x', (hsup_iff x').mpr (Or.inr rfl), by simp [hzx']⟩
      · have hzw : G.Adj z w := (hM.adj_iff_left hw_not hxM hzM).mp hxw
        have hle1 : G.edist z w ≤ 1 := (SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl hzw)
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨s, hs, h0⟩ := hasEccentricityLe_iff.mp hecc x'
          have hsx' : s = x' := (SimpleGraph.edist_eq_zero_iff.mp (le_antisymm h0 zero_le)).symm
          have hx'x : x' = x := huniq x' (hsx' ▸ hs) hx'M
          subst hx'x
          obtain ⟨s', hs', h0'⟩ := hasEccentricityLe_iff.mp hecc z
          have hsz : s' = z := (SimpleGraph.edist_eq_zero_iff.mp (le_antisymm h0' zero_le)).symm
          exact absurd (huniq z (hsz ▸ hs') hzM) hzx'
        · exact ⟨w, hw_mem', hle1.trans (by exact_mod_cast (show 1 ≤ k by omega))⟩
    · obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hecc z
      by_cases hsx : s = x
      · subst hsx
        refine ⟨x', (hsup_iff x').mpr (Or.inr rfl), ?_⟩
        rwa [IsModule.edist_eq hM hzM hx'M hxM]
      · exact ⟨s, (hsup_iff s).mpr (Or.inl ⟨hs, hsx⟩), hd⟩
  have h2 : ∀ {z : V}, HasEccentricityLe G {s | s ∈ p'.support} k →
      ∃ s ∈ p.support, G.edist z s ≤ k := by
    intro z hecc
    by_cases hzM : z ∈ M
    · by_cases hzx : z = x
      · exact ⟨x, hx, by simp [hzx]⟩
      · have hzw : G.Adj z w := (hM.adj_iff_left hw_not hxM hzM).mp hxw
        have hle1 : G.edist z w ≤ 1 := (SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl hzw)
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨s, hs, h0⟩ := hasEccentricityLe_iff.mp hecc x
          have hsx : s = x := (SimpleGraph.edist_eq_zero_iff.mp (le_antisymm h0 zero_le)).symm
          have hxx' : x = x' := by
            rcases (hsup_iff x).mp (hsx ▸ hs) with ⟨_, hne⟩ | heq
            · exact (hne rfl).elim
            · exact heq
          subst hxx'
          obtain ⟨s', hs', h0'⟩ := hasEccentricityLe_iff.mp hecc z
          have hsz : s' = z := (SimpleGraph.edist_eq_zero_iff.mp (le_antisymm h0' zero_le)).symm
          rcases (hsup_iff z).mp (hsz ▸ hs') with ⟨hzp, _⟩ | heq
          · exact absurd (huniq z hzp hzM) hzx
          · exact absurd heq hzx
        · exact ⟨w, hw_mem, hle1.trans (by exact_mod_cast (show 1 ≤ k by omega))⟩
    · obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hecc z
      rcases (hsup_iff s).mp hs with ⟨hsp, _⟩ | rfl
      · exact ⟨s, hsp, hd⟩
      · refine ⟨x, hx, ?_⟩
        rwa [IsModule.edist_eq hM hzM hxM hx'M]
  exact ⟨fun hecc => hasEccentricityLe_iff.mpr fun z => h2 hecc,
    fun hecc => hasEccentricityLe_iff.mpr fun z => h1 hecc⟩

/-! ### 3. Number of Undirected Shortest Paths (`≤ 2 ^ w`) -/

/-- Every shortest path `p` from `u` to `v` is uniquely determined by its start vertex `u` and its
vertex set `p.support.toFinset` (direct consequence of `IsShortestPath.dist_getVert`). -/
theorem shortest_path_eq_of_support_toFinset_eq [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (hp : IsShortestPath G p) (hq : IsShortestPath G q)
    (hset : p.support.toFinset = q.support.toFinset) : p = q := by
  have hlen : p.length = q.length := by
    rw [isShortestPath_iff.mp hp, isShortestPath_iff.mp hq]
  have hget : ∀ i ≤ p.length, p.getVert i = q.getVert i := by
    intro i hi
    have hmem : p.getVert i ∈ q.support :=
      List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr (Walk.getVert_mem_support p i))
    obtain ⟨j, hqj, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    have h1 := hp.dist_getVert hi
    have h2 := hq.dist_getVert hj
    rw [hqj, h1] at h2
    rw [← hqj, h2]
  exact Walk.ext_getVert_le_length hlen hget

/-- The number of vertex sets of shortest paths in a finite graph on `I` is at most
`2 ^ Fintype.card I` (used in `main.tex:419–423`). -/
theorem card_shortest_path_vertex_sets_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ({S : Finset V | ∃ (u v : V) (p : G.Walk u v), IsShortestPath G p ∧ p.support.toFinset = S} :
      Set (Finset V)).ncard ≤ 2 ^ Fintype.card V := by
  classical
  have hle : ({S : Finset V | ∃ (u v : V) (p : G.Walk u v),
      IsShortestPath G p ∧ p.support.toFinset = S} : Set (Finset V)).ncard ≤
      (Finset.univ : Finset (Finset V)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  simpa [Finset.card_univ, Fintype.card_finset] using hle

end ModularLemmas

/-! ### 4. Gallai Maximal-Module Equivalence and Poly-Time Modular Quotient -/

section MaximalModules

variable {V : Type*}

/-- The smallest module of `G` containing `{u, v}`: the intersection of all modules containing
both `u` and `v`. -/
def smallestModule (G : SimpleGraph V) (u v : V) : Set V :=
  ⋂ (M : Set V) (_ : G.IsModule M) (_ : u ∈ M) (_ : v ∈ M), M

/-- `smallestModule G u v` is a module containing `u` and `v`. -/
theorem smallestModule_isModule (G : SimpleGraph V) (u v : V) :
    G.IsModule (smallestModule G u v) := by
  intro x hx a b ha hb
  simp only [smallestModule, Set.mem_iInter] at hx ha hb
  push Not at hx
  obtain ⟨M, hM, hu, hv, hxM⟩ := hx
  exact hM hxM (ha M hM hu hv) (hb M hM hu hv)

theorem mem_smallestModule_left (G : SimpleGraph V) (u v : V) : u ∈ smallestModule G u v := by
  simp only [smallestModule, Set.mem_iInter]; intro M _ hu _; exact hu

theorem mem_smallestModule_right (G : SimpleGraph V) (u v : V) : v ∈ smallestModule G u v := by
  simp only [smallestModule, Set.mem_iInter]; intro M _ _ hv; exact hv

theorem smallestModule_subset {G : SimpleGraph V} {M : Set V} (hM : G.IsModule M)
    {u v : V} (hu : u ∈ M) (hv : v ∈ M) : smallestModule G u v ⊆ M :=
  fun _ hz => (Set.mem_iInter.mp hz M) |> fun h => Set.mem_iInter.mp h hM |>
    fun h => Set.mem_iInter.mp h hu |> fun h => Set.mem_iInter.mp h hv

/-- Equivalence relation of lying in a common proper module: `smallestModule G u v ≠ Set.univ`. -/
def SameMaxModule (G : SimpleGraph V) (u v : V) : Prop :=
  smallestModule G u v ≠ Set.univ

/-- Characterization of `SameMaxModule`. -/
theorem sameMaxModule_iff {G : SimpleGraph V} {u v : V} :
    SameMaxModule G u v ↔ smallestModule G u v ≠ Set.univ := by rfl

/-- When both `G` and `Gᶜ` are connected, the union of two overlapping proper modules is proper. -/
private lemma union_proper_modules_ne_univ {G : SimpleGraph V}
    (hConn : G.Connected) (hCompl : Gᶜ.Connected) {M₁ M₂ : Set V}
    (hM₁ : G.IsModule M₁) (hM₂ : G.IsModule M₂) (h1 : M₁ ≠ Set.univ) (h2 : M₂ ≠ Set.univ)
    (hinter : (M₁ ∩ M₂).Nonempty) : M₁ ∪ M₂ ≠ Set.univ := by
  intro hU_univ
  obtain ⟨v, hv1, hv2⟩ := hinter
  have hA_ne : (M₁ \ M₂).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact h2 (Set.eq_univ_of_univ_subset (hU_univ ▸ Set.union_subset h Set.Subset.rfl))
  have hC_ne : (M₂ \ M₁).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact h1 (Set.eq_univ_of_univ_subset (hU_univ ▸ Set.union_subset Set.Subset.rfl h))
  obtain ⟨a₀, ha₀1, ha₀2⟩ := hA_ne
  obtain ⟨c₀, hc₀2, hc₀1⟩ := hC_ne
  have hcross : ∀ a ∈ M₁ \ M₂, ∀ b ∈ M₁ ∩ M₂, ∀ c ∈ M₂ \ M₁,
      (G.Adj a b ↔ G.Adj a₀ v) ∧ (G.Adj c b ↔ G.Adj a₀ v) := by
    intro a ha b hb c hc
    have h1' : G.Adj a b ↔ G.Adj a v := hM₂.adj_iff ha.2 hb.2 hv2
    have h2' : G.Adj a v ↔ G.Adj a₀ v := by
      have h_ac0 : G.Adj c₀ a ↔ G.Adj c₀ v := hM₁.adj_iff hc₀1 ha.1 hv1
      have h_a0c0 : G.Adj c₀ a₀ ↔ G.Adj c₀ v := hM₁.adj_iff hc₀1 ha₀1 hv1
      have h_c0a : G.Adj a c₀ ↔ G.Adj a v := hM₂.adj_iff ha.2 hc₀2 hv2
      have h_c0a0 : G.Adj a₀ c₀ ↔ G.Adj a₀ v := hM₂.adj_iff ha₀2 hc₀2 hv2
      rw [← h_c0a, ← h_c0a0, G.adj_comm a c₀, G.adj_comm a₀ c₀, h_ac0, h_a0c0]
    have h3' : G.Adj c b ↔ G.Adj c v := hM₁.adj_iff hc.2 hb.1 hv1
    have h4' : G.Adj c v ↔ G.Adj a₀ v := by
      have h_a0c : G.Adj a₀ c ↔ G.Adj a₀ v := hM₂.adj_iff ha₀2 hc.1 hv2
      have h_ca0 : G.Adj c a₀ ↔ G.Adj c v := hM₁.adj_iff hc.2 ha₀1 hv1
      rw [← h_ca0, G.adj_comm c a₀, h_a0c]
    exact ⟨h1'.trans h2', h3'.trans h4'⟩
  by_cases hadj0 : G.Adj a₀ v
  · obtain ⟨q⟩ := hCompl v a₀
    obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart (M₁ ∩ M₂) ⟨hv1, hv2⟩ (fun h => ha₀2 h.2)
    have hdx : d.snd ∈ M₁ ∪ M₂ := hU_univ ▸ Set.mem_univ d.snd
    rcases hdx with hx1 | hx2
    · exact d.adj.2 ((hcross d.snd ⟨hx1, fun h => hd2 ⟨hx1, h⟩⟩ d.fst hd1 c₀ ⟨hc₀2,
      hc₀1⟩).1.mpr hadj0).symm
    · exact d.adj.2 ((hcross a₀ ⟨ha₀1, ha₀2⟩ d.fst hd1 d.snd ⟨hx2, fun h => hd2 ⟨h,
      hx2⟩⟩).2.mpr hadj0).symm
  · obtain ⟨q⟩ := hConn v a₀
    obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart (M₁ ∩ M₂) ⟨hv1, hv2⟩ (fun h => ha₀2 h.2)
    have hdx : d.snd ∈ M₁ ∪ M₂ := hU_univ ▸ Set.mem_univ d.snd
    rcases hdx with hx1 | hx2
    · exact hadj0 ((hcross d.snd ⟨hx1, fun h => hd2 ⟨hx1, h⟩⟩ d.fst hd1 c₀ ⟨hc₀2,
      hc₀1⟩).1.mp d.adj.symm)
    · exact hadj0 ((hcross a₀ ⟨ha₀1, ha₀2⟩ d.fst hd1 d.snd ⟨hx2, fun h => hd2 ⟨h,
      hx2⟩⟩).2.mp d.adj.symm)

/-- When both `G` and `Gᶜ` are connected on a nontrivial vertex type, `SameMaxModule G` is an
equivalence relation. -/
theorem sameMaxModule_equivalence [Nontrivial V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCompl : Gᶜ.Connected) :
    Equivalence (SameMaxModule G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u huniv
    have hsub : smallestModule G u u ⊆ ({u} : Set V) :=
      smallestModule_subset (isTrivialModule_singleton u).isModule rfl rfl
    obtain ⟨v, hv⟩ := exists_ne u
    exact hv (hsub (huniv ▸ Set.mem_univ v))
  · intro u v h
    have heq : smallestModule G u v = smallestModule G v u := by
      ext z; simp only [smallestModule, Set.mem_iInter]
      exact ⟨fun hz M hM hv hu => hz M hM hu hv, fun hz M hM hu hv => hz M hM hv hu⟩
    rw [sameMaxModule_iff] at h ⊢
    rwa [← heq]
  · intro u v w huv hvw huniv
    have hU := union_proper_modules_ne_univ hConn hCompl
      (smallestModule_isModule G u v) (smallestModule_isModule G v w) huv hvw
      ⟨v, mem_smallestModule_right G u v, mem_smallestModule_left G v w⟩
    have hmod := (smallestModule_isModule G u v).union_of_nonempty_inter
      (smallestModule_isModule G v w)
      ⟨v, mem_smallestModule_right G u v, mem_smallestModule_left G v w⟩
    exact hU (Set.eq_univ_of_univ_subset
      (huniv ▸ smallestModule_subset hmod (Or.inl (mem_smallestModule_left G u v))
        (Or.inr (mem_smallestModule_right G v w))))

/-- Every `SameMaxModule` equivalence class of a finite graph (with `G` and `Gᶜ` connected) is
a proper module of `G`. -/
theorem sameMaxModule_class_ne_univ [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCompl : Gᶜ.Connected) (u : V) :
    {v : V | SameMaxModule G u v} ≠ Set.univ := by
  classical
  have := Fintype.ofFinite V
  let PropMods : Finset (Finset V) :=
    Finset.univ.filter fun M => G.IsModule (M : Set V) ∧ u ∈ M ∧ (M : Set V) ≠ Set.univ
  have hne : PropMods.Nonempty := by
    refine ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp, ?_⟩⟩
    · rw [Finset.coe_singleton]; exact (isTrivialModule_singleton u).isModule
    · obtain ⟨v, hv⟩ := exists_ne u
      intro hu
      have hvu : v ∈ ({u} : Set V) := by rw [← Finset.coe_singleton, hu]; exact Set.mem_univ v
      exact hv hvu
  obtain ⟨M, hM, hMmax⟩ := PropMods.exists_max_image Finset.card hne
  obtain ⟨_, hMmod, huM, hMproper⟩ := Finset.mem_filter.mp hM
  intro huniv
  have hsub : ∀ v : V, v ∈ M := fun v => by
    have hv : SameMaxModule G u v := by
      have : v ∈ {w : V | SameMaxModule G u w} := by rw [huniv]; exact Set.mem_univ v
      exact this
    set N := smallestModule G u v
    have hUN_ne : (M : Set V) ∪ N ≠ Set.univ :=
      union_proper_modules_ne_univ hConn hCompl hMmod (smallestModule_isModule G u v) hMproper hv
        ⟨u, huM, mem_smallestModule_left G u v⟩
    have hUN_mod : G.IsModule ((M : Set V) ∪ N) :=
      hMmod.union_of_nonempty_inter (smallestModule_isModule G u v)
        ⟨u, huM, mem_smallestModule_left G u v⟩
    let M' : Finset V := Finset.univ.filter fun z => z ∈ (M : Set V) ∪ N
    have hM'coe : (M' : Set V) = (M : Set V) ∪ N := by ext z; simp [M']
    have hM'mem : M' ∈ PropMods := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hM'coe ▸ hUN_mod, by simp [M', huM], hM'coe ▸ hUN_ne⟩
    have hsub_MM' : M ⊆ M' := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hz⟩
    have hcard_eq : M.card = M'.card := le_antisymm (Finset.card_le_card hsub_MM') (hMmax M' hM'mem)
    have hEq_MM' : M = M' := Finset.eq_of_subset_of_card_le hsub_MM' hcard_eq.ge
    rw [hEq_MM']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Or.inr (mem_smallestModule_right G u v)⟩
  apply hMproper
  ext v; simp [hsub v]

/-- Every `SameMaxModule` equivalence class of a finite graph (with `G` and `Gᶜ` connected) is
itself a module of `G`. -/
theorem isModule_sameMaxModule_class [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCompl : Gᶜ.Connected) (u : V) :
    G.IsModule {v : V | SameMaxModule G u v} := by
  classical
  have := Fintype.ofFinite V
  have hEq := sameMaxModule_equivalence hConn hCompl
  let S : Finset V := Finset.univ.filter fun v => SameMaxModule G u v
  have hS : (S : Set V) = {v : V | SameMaxModule G u v} := by ext v; simp [S]
  rw [← hS]
  -- Represent `S` as a finite union of `smallestModule G u v` (`v ∈ S`), all containing `u`!
  have hU_eq : (S : Set V) = ⋃ v ∈ S, smallestModule G u v := by
    ext z; simp only [Set.mem_iUnion, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hz; exact ⟨z, hz, mem_smallestModule_right G u z⟩
    · rintro ⟨v, hv, hzv⟩
      have hsub : smallestModule G u z ⊆ smallestModule G u v :=
        smallestModule_subset (smallestModule_isModule G u v)
          (mem_smallestModule_left G u v) hzv
      intro huniv
      exact hv (Set.eq_univ_of_univ_subset (huniv ▸ hsub))
  rw [hU_eq]
  -- Induction on any nonempty finset `T ⊆ S`!
  suffices ∀ T : Finset V, (∀ v ∈ T, SameMaxModule G u v) → T.Nonempty →
      G.IsModule (⋃ v ∈ T, smallestModule G u v) by
    exact this S (fun v hv => (Finset.mem_filter.mp hv).2) ⟨u,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.1 u⟩⟩
  intro T
  induction T using Finset.induction with
  | empty => intro _ hne; exact (Finset.not_nonempty_empty hne).elim
  | @insert a T ha ih =>
    intro hT _
    by_cases hTe : T.Nonempty
    · have hM1 : G.IsModule (smallestModule G u a) := smallestModule_isModule G u a
      have hM2 : G.IsModule (⋃ v ∈ T, smallestModule G u v) :=
        ih (fun v hv => hT v (Finset.mem_insert_of_mem hv)) hTe
      have hinter : (smallestModule G u a ∩ ⋃ v ∈ T, smallestModule G u v).Nonempty := by
        obtain ⟨v₀, hv₀⟩ := hTe
        exact ⟨u, mem_smallestModule_left G u a, Set.mem_iUnion₂.mpr ⟨v₀, hv₀,
          mem_smallestModule_left G u v₀⟩⟩
      simpa only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left] using
        hM1.union_of_nonempty_inter hM2 hinter
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTe]
      simpa using smallestModule_isModule G u a

end MaximalModules

end Papers.arxiv_2008_07898
