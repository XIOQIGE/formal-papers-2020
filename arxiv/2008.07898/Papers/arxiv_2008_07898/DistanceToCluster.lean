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
public import Papers.arxiv_2008_07898.ConstrainedSetCover
public import Papers.arxiv_2008_07898.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# MESP Structural Theory for Distance to Cluster Graph (Section 3.3 of arXiv:2008.07898)

This module formalizes the structural definitions, lemmas, and CSC reduction of Subsection 3.3 of
Kučera–Suchý (`arXiv:2008.07898`, `main.tex:557–756`):
- Lemma `th:distance-to-cluster--contains-U` (`exists_mesp_intersects_cluster_modulator`).
- Definitions `def:distance-to-cluster--letters`, `def:distance-to-cluster--candidate-set`,
  `clusterDelta`, `clusterPairSeq`, and `clusterPsi`.
- Lemma `th:distance-to-cluster--e-eq-dst` (`clusterDelta_eq_edist_on_modulator`,
  `clusterDelta_eq_edist_outside_modulator`).
- Lemma `th:distance-to-cluster--path-from-csc`:
  - Disproof (`distance_to_cluster_unfiltered_csc_counterexample`) showing that using unfiltered
    `R^P = R₁^P ∪ R₂^P` can yield an unsatisfiable CSC instance even for a true MESP.
  - Sharp repair (`cluster_path_from_csc`) filtering out requirements already covered by `L^P`.
- Observation `th:distance-to-cluster--ecc-1-e-2` (`clusterDelta_le_two_of_ecc_one`).
- Corollary `th:distance-to-cluster--remove-candidates-when-k-1`
  (`cluster_path_from_csc_ecc_one`, using closed-neighborhood filtering).
- Lemma `th:distance-to-cluster--path-from-csc--one-in-v` (`cluster_path_from_csc_general`).
- Operation-count bound for Theorem `th:distance-to-cluster--complexity`
  (`distance_to_cluster_ops_bound`).
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph

/-! ### 1. Cluster Modulator Helpers and Lemma `th:distance-to-cluster--contains-U` -/

section ClusterBasic

variable {V : Type*}

/-- In a graph with cluster modulator `U`, adjacency outside `U` is transitive up to equality
(`main.tex:568`). -/
theorem cluster_modulator_adj_trans {G : SimpleGraph V} {U : Set V}
    (hU : IsModulator IsClusterGraph G U) {a b c : V}
    (ha : a ∉ U) (hb : b ∉ U) (hc : c ∉ U) (hab : G.Adj a b) (hbc : G.Adj b c) :
    a = c ∨ G.Adj a c := by
  have hcl : IsClusterGraph (G.induce Uᶜ) := isModulator_iff.mp hU
  rw [isClusterGraph_iff_adj_trans] at hcl
  rcases hcl (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) hab hbc with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr h

/-- Any shortest path in `G` contains at most `2` consecutive vertices outside a cluster modulator
`U` (`main.tex:597`). -/
theorem cluster_modulator_shortest_no_three_outside {G : SimpleGraph V} {U : Set V}
    (hU : IsModulator IsClusterGraph G U) {u v : V} {p : G.Walk u v} (hp : IsShortestPath G p)
    {i : ℕ} (hi : i + 2 ≤ p.length)
    (h0 : p.getVert i ∉ U) (h1 : p.getVert (i + 1) ∉ U) (h2 : p.getVert (i + 2) ∉ U) : False := by
  have hadj01 : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
  have hadj12 : G.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := p.adj_getVert_succ (by omega)
  rcases cluster_modulator_adj_trans hU h0 h1 h2 hadj01 hadj12 with heq | hadj02
  · have hnd := hp.isPath.support_nodup
    have hgi := hp.dist_getVert (show i ≤ p.length by omega)
    have hgj := hp.dist_getVert hi
    rw [heq] at hgi; omega
  · classical
    have htri := SimpleGraph.Reachable.dist_triangle_left
      (p.takeUntil (p.getVert i) (Walk.getVert_mem_support p i)).reachable (p.getVert (i + 2))
    rw [hp.dist_getVert (show i ≤ p.length by omega), hp.dist_getVert hi] at htri
    have h1le := G.dist_le (Walk.cons hadj02 Walk.nil); simp at h1le; omega

/-- Any shortest path `p` with `u ∉ U` and `v ∈ U` whose internal vertices lie outside `U` has
length at most `2`. -/
theorem cluster_modulator_dist_to_U_le_two {G : SimpleGraph V} {U : Set V}
    (hU : IsModulator IsClusterGraph G U) {u v : V} {p : G.Walk u v} (hp : IsShortestPath G p)
    (hint : ∀ i < p.length, p.getVert i ∉ U) : p.length ≤ 2 := by
  by_contra hgt; push Not at hgt
  exact cluster_modulator_shortest_no_three_outside hU hp (by omega)
    (hint 0 (by omega)) (hint 1 (by omega)) (hint 2 (by omega))

/-- **Lemma `th:distance-to-cluster--contains-U` (`main.tex:578–587`)**:
if `G` is connected and `U` is a nonempty cluster modulator, any `HasMESP G k` witness can be
replaced by a shortest path intersecting `U` of eccentricity at most `k`. -/
theorem exists_mesp_intersects_cluster_modulator {G : SimpleGraph V} {U : Set V}
    (hConn : G.Connected) (hU : IsModulator IsClusterGraph G U) (hUne : U.Nonempty)
    {k : ℕ} (hM : HasMESP G k) :
    ∃ (u v : V) (p : G.Walk u v),
      IsShortestPath G p ∧ HasEccentricityLe G {x | x ∈ p.support} k ∧
      ∃ w ∈ U, w ∈ p.support := by
  classical
  obtain ⟨u, v, p, hp, hecc⟩ := hasMESP_iff.mp hM
  rw [hasEccentricityLe_iff] at hecc
  by_cases hinter : ∃ w ∈ U, w ∈ p.support
  · exact ⟨u, v, p, hp, hasEccentricityLe_iff.mpr hecc, hinter⟩
  · push Not at hinter
    have hp_out : ∀ z ∈ p.support, z ∉ U := fun z hz hzU => hinter z hzU hz
    have hplen : p.length ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact cluster_modulator_shortest_no_three_outside hU hp hgt
        (hp_out _ (Walk.getVert_mem_support p 0))
        (hp_out _ (Walk.getVert_mem_support p 1))
        (hp_out _ (Walk.getVert_mem_support p 2))
    have hk1 : 1 ≤ k := by
      by_contra hk0; have hk0' : k = 0 := by omega
      subst hk0'
      obtain ⟨w₀, hw₀⟩ := hUne
      obtain ⟨s, hs, h0⟩ := hecc w₀
      have hsw := SimpleGraph.edist_eq_zero_iff.mp (le_antisymm h0 zero_le)
      exact hp_out s hs (hsw ▸ hw₀)
    -- Find a shortest walk `q` from `u` to `U`; since `G[Uᶜ]` is a cluster graph, `q.length ∈ {1,
    -- 2}`!
    have hreachU : ∃ w ∈ U, ∃ r : G.Walk u w, True :=
      let ⟨w, hw⟩ := hUne; ⟨w, hw, (hConn u w).some, trivial⟩
    let dU : ℕ := sInf {m : ℕ | ∃ w ∈ U, ∃ r : G.Walk u w, r.length = m}
    have hdU_mem : dU ∈ {m : ℕ | ∃ w ∈ U, ∃ r : G.Walk u w, r.length = m} :=
      Nat.sInf_mem (let ⟨w, hw, r, _⟩ := hreachU; ⟨r.length, w, hw, r, rfl⟩)
    obtain ⟨w, hwU, q, hqlen⟩ := hdU_mem
    have hq_sp : IsShortestPath G q := by
      rw [isShortestPath_iff]
      apply le_antisymm _ (G.dist_le q)
      rw [hqlen]
      obtain ⟨r, hr⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn u w)
      exact hr ▸ Nat.sInf_le ⟨w, hwU, r, rfl⟩
    have hq_int : ∀ i < q.length, q.getVert i ∉ U := by
      intro i hi hmem
      have hle : dU ≤ i :=
        Nat.sInf_le ⟨q.getVert i, hmem, q.takeUntil _ (Walk.getVert_mem_support q i),
        by
          have := hq_sp.dist_getVert hi.le
          have h2 := hq_sp.takeUntil (Walk.getVert_mem_support q i)
          rw [isShortestPath_iff.mp h2, this]⟩
      omega
    have hq_le2 : q.length ≤ 2 := cluster_modulator_dist_to_U_le_two hU hq_sp hq_int
    -- Case A: `p.length = 0`, so `p.support = [u]`; `q` itself contains `u` and `w ∈ U`!
    by_cases hp0 : p.length = 0
    · refine ⟨u, w, q, hq_sp, hasEccentricityLe_iff.mpr fun z => ?_, w, hwU,
        Walk.end_mem_support q⟩
      obtain ⟨s, hs, hd⟩ := hecc z
      have hsu : s = u := by cases p with | nil => simpa using hs | cons _ _ => simp at hp0
      exact ⟨u, Walk.start_mem_support q, hsu ▸ hd⟩
    · -- Case B: `p.length = 1`, so `p = Walk.cons huv Walk.nil` with `u, v ∉ U` and `G.Adj u v`.
      have hp1 : p.length = 1 := by omega
      have huv : G.Adj u v := by
        have h := p.adj_getVert_succ (by omega : 0 < p.length)
        have hgv1 : p.getVert 1 = v := by rw [← hp1]; exact Walk.getVert_length p
        simpa [hgv1] using h
      have hu_not : u ∉ U := hp_out u (Walk.start_mem_support p)
      have hv_not : v ∉ U := hp_out v (Walk.end_mem_support p)
      have hpsup : ∀ s ∈ p.support, s = u ∨ s = v := by
        intro s hs
        obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hs
        have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl
        · exact Or.inl (Walk.getVert_zero p)
        · exact Or.inr (by rw [← hp1]; exact Walk.getVert_length p)
      -- Subcase B1: some `w' ∈ U` is adjacent to `v` and not `u` → `(u, v, w')`!
      by_cases hex_v : ∃ w' ∈ U, G.Adj v w' ∧ ¬G.Adj u w'
      · obtain ⟨w', hw', hvw', hnuw'⟩ := hex_v
        let p' : G.Walk u w' := Walk.cons huv (Walk.cons hvw' Walk.nil)
        have hp'_sp : IsShortestPath G p' := by
          rw [isShortestPath_iff]
          have hle : G.dist u w' ≤ 2 := G.dist_le p'
          have hne0 : G.dist u w' ≠ 0 := fun h0 =>
            (fun h : u = w' => hu_not (h ▸ hw'))
              ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
              (not_not.mpr p'.reachable))
          have hne1 : G.dist u w' ≠ 1 := fun h1 => by
            obtain ⟨r, hr⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn u w')
            rw [h1] at hr
            cases r with
            | nil => simp at hr
            | cons h0 q0 =>
              cases q0 with
              | nil => exact hnuw' h0
              | cons _ _ => simp at hr
          change 2 = _; omega
        refine ⟨u, w', p', hp'_sp, hasEccentricityLe_iff.mpr fun z => ?_,
          w', hw', by simp [p']⟩
        obtain ⟨s, hs, hd⟩ := hecc z
        rcases hpsup s hs with hsu | hsv
        · exact ⟨u, by simp [p'], hsu ▸ hd⟩
        · exact ⟨v, by simp [p'], hsv ▸ hd⟩
      · -- Subcase B2: some `w' ∈ U` is adjacent to `u` and not `v` → `(w', u, v)`!
        by_cases hex_u : ∃ w' ∈ U, G.Adj u w' ∧ ¬G.Adj v w'
        · obtain ⟨w', hw', huw', hnvw'⟩ := hex_u
          let p' : G.Walk w' v := Walk.cons huw'.symm (Walk.cons huv Walk.nil)
          have hp'_sp : IsShortestPath G p' := by
            rw [isShortestPath_iff]
            have hle : G.dist w' v ≤ 2 := G.dist_le p'
            have hne0 : G.dist w' v ≠ 0 := fun h0 =>
              (fun h : w' = v => hv_not (h ▸ hw'))
                ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
                (not_not.mpr p'.reachable))
            have hne1 : G.dist w' v ≠ 1 := fun h1 => by
              obtain ⟨r, hr⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn w' v)
              rw [h1] at hr
              cases r with
              | nil => simp at hr
              | cons h0 q0 =>
                cases q0 with
                | nil => exact hnvw' h0.symm
                | cons _ _ => simp at hr
            change 2 = _; omega
          refine ⟨w', v, p', hp'_sp, hasEccentricityLe_iff.mpr fun z => ?_,
            w', hw', by simp [p']⟩
          obtain ⟨s, hs, hd⟩ := hecc z
          rcases hpsup s hs with hsu | hsv
          · exact ⟨u, by simp [p'], hsu ▸ hd⟩
          · exact ⟨v, by simp [p'], hsv ▸ hd⟩
        · -- Subcase B3: every `w' ∈ U` satisfies `G.Adj u w' ↔ G.Adj v w'`, and `q` runs
          -- `u → w ∈ U`. Every vertex `z` satisfies `G.edist z u ≤ G.edist z v` OR `z` is in
          -- `u`'s clique (distance ≤ 1 ≤ k to `u`)!
          push Not at hex_v hex_u
          refine ⟨u, w, q, hq_sp, hasEccentricityLe_iff.mpr fun z => ?_,
            w, hwU, Walk.end_mem_support q⟩
          by_cases hzu : z = u ∨ G.Adj z u
          · refine ⟨u, Walk.start_mem_support q, ?_⟩
            exact ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr hzu.symm).trans
              (by exact_mod_cast hk1)
          · push Not at hzu
            obtain ⟨s, hs, hd⟩ := hecc z
            rcases hpsup s hs with hsu | hsv
            · exact ⟨u, Walk.start_mem_support q, hsu ▸ hd⟩
            · -- Show `G.edist z u ≤ G.edist z v`: take shortest walk `r` from `z` to `v`!
              refine ⟨u, Walk.start_mem_support q, le_trans ?_ (hsv ▸ hd)⟩
              obtain ⟨r, hr⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn z v)
              rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn z v), ← hr]
              -- Look at the last vertex `y` before `v` on `r`:
              have hr_ne : ¬r.Nil := Walk.not_nil_of_ne (fun h => hzu.2 (h ▸ huv.symm))
              let rrev := r.reverse
              cases hrr : rrev with
              | nil => exact (hr_ne (by simpa [rrev] using hrr)).elim
              | @cons _ y _ hvy r' =>
                have hr'len : r'.length + 1 = r.length := by
                  have := congrArg Walk.length hrr
                  rw [Walk.length_reverse] at this; simp at this; omega
                by_cases hyU : y ∈ U
                · have hyu : G.Adj y u := (hex_v y hyU hvy).symm
                  calc G.edist z u ≤ (r'.reverse.concat hyu).length := SimpleGraph.edist_le _
                    _ = r.length := by simp [hr'len]
                · rcases cluster_modulator_adj_trans hU hyU hv_not hu_not hvy.symm huv.symm
                    with rfl | hyu
                  · calc G.edist z y ≤ r'.reverse.length := SimpleGraph.edist_le _
                      _ ≤ r.length := by simp; omega
                  · calc G.edist z u ≤ (r'.reverse.concat hyu).length := SimpleGraph.edist_le _
                      _ = r.length := by simp [hr'len]

end ClusterBasic

/-! ### 2. Distance Estimator `δ^P`, Candidate Sets, and Lemma `th:distance-to-cluster--e-eq-dst` -/

section ClusterDelta

variable {V : Type*}

/-- The distance-to-cluster sets `L^P = P ∩ U`, `R₁^P = {u ∈ U | d(u, P) = 1}`, and
`R₂^P = {u ∈ U | d(u, P) = 2}` (`def:distance-to-cluster--letters`, `main.tex:590–595`). -/
def clusterPathL (P U : Set V) : Set V := P ∩ U

/-- Membership characterization for `clusterPathL`. -/
theorem mem_clusterPathL_iff {P U : Set V} {v : V} : v ∈ clusterPathL P U ↔ v ∈ P ∧ v ∈ U := by
  rfl

/-- Vertices of `U` at extended distance `i` from `P` (`def:distance-to-cluster--letters`). -/
def clusterPathR (G : SimpleGraph V) (P U : Set V) (i : ℕ) : Set V :=
  {u ∈ U | edistSet G u P = i}

/-- Membership characterization for `clusterPathR`. -/
theorem mem_clusterPathR_iff {G : SimpleGraph V} {P U : Set V} {i : ℕ} {u : V} :
    u ∈ clusterPathR G P U i ↔ u ∈ U ∧ edistSet G u P = i := by rfl

/-- The candidate set `C(a, b)` of pairs `(x, y) ∈ (Uᶜ)²` forming a shortest `a`-`b` path of length
`2` or `3` (`def:distance-to-cluster--candidate-set`, `main.tex:609–617`). -/
noncomputable def clusterCandidateSet (G : SimpleGraph V) (U : Set V) (a b : V) : Set (V × V) :=
  if G.edist a b = 2 then
    {p | p.1 ∉ U ∧ p.2 = p.1 ∧ G.Adj a p.1 ∧ G.Adj p.1 b}
  else if G.edist a b = 3 then
    {p | p.1 ∉ U ∧ p.2 ∉ U ∧ G.Adj a p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 b}
  else ∅

/-- Pair-to-list map `μ(u, v)` avoiding vertex duplication when `u = v` (`main.tex:620–623`). -/
def clusterPairSeq [DecidableEq V] (p : V × V) : List V :=
  if p.1 = p.2 then [p.1] else [p.1, p.2]

/-- Requirements satisfied by a candidate pair `(u, v)` (`main.tex:659`):
`Ψ(u, v) = N_G(u) ∪ N_G(v) ∪ ((N_G^2[u] ∪ N_G^2[v]) ∩ R₂)`. -/
def clusterPsi (G : SimpleGraph V) (R₂ : Set V) (p : V × V) : Set V :=
  {w | G.Adj p.1 w ∨ G.Adj p.2 w ∨ (w ∈ R₂ ∧ (G.edist p.1 w ≤ 2 ∨ G.edist p.2 w ≤ 2))}

/-- The distance estimator `δ^P(u) = min {d(u, L), d(u, R₁) + 1, d(u, R₂) + 2}`
(`main.tex:629`). -/
noncomputable def clusterDelta (G : SimpleGraph V) (L R₁ R₂ : Set V) (u : V) : ℕ∞ :=
  min (edistSet G u L) (min (edistSet G u R₁ + 1) (edistSet G u R₂ + 2))

/-- Equation lemma for `clusterDelta`. -/
theorem clusterDelta_eq (G : SimpleGraph V) (L R₁ R₂ : Set V) (u : V) :
    clusterDelta G L R₁ R₂ u =
      min (edistSet G u L) (min (edistSet G u R₁ + 1) (edistSet G u R₂ + 2)) := by rfl

private lemma edistSet_mono_right {G : SimpleGraph V} {u : V} {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    edistSet G u S₂ ≤ edistSet G u S₁ := by
  rw [edistSet_eq_iInf, edistSet_eq_iInf]
  exact le_iInf fun s => le_iInf fun hs => biInf_le (fun t => G.edist u t) (h hs)

private lemma edistSet_le_of_mem {G : SimpleGraph V} {u s : V} {S : Set V} (hs : s ∈ S) :
    edistSet G u S ≤ G.edist u s := by
  rw [edistSet_eq_iInf]
  exact biInf_le (fun t => G.edist u t) hs

private lemma edistSet_le_add_of_forall' {G : SimpleGraph V} {u : V} {R P : Set V} {c : ℕ∞}
    (h : ∀ x ∈ R, edistSet G x P ≤ c) : edistSet G u P ≤ edistSet G u R + c := by
  rw [edistSet_eq_iInf (S := R)]
  have h1 : (⨅ x ∈ R, G.edist u x) + c = ⨅ x ∈ R, (G.edist u x + c) := by
    rw [ENat.iInf_add]
    congr 1; ext x
    by_cases hx : x ∈ R <;> simp [hx]
  rw [h1]
  refine le_iInf fun x => le_iInf fun hx => ?_
  calc edistSet G u P ≤ G.edist u x + edistSet G x P := by
        rw [edistSet_eq_iInf (S := P), edistSet_eq_iInf (S := P)]
        have h2 : G.edist u x + (⨅ s ∈ P, G.edist x s) = ⨅ s ∈ P, (G.edist u x + G.edist x s) := by
          rw [ENat.add_iInf]
          congr 1; ext s
          by_cases hs : s ∈ P <;> simp [hs]
        rw [h2]
        exact le_iInf fun s => le_iInf fun hs =>
          (biInf_le (fun t => G.edist u t) hs).trans SimpleGraph.edist_triangle
    _ ≤ G.edist u x + c := add_le_add le_rfl (h x hx)

/-- Lower bound: for any `P` and `U`, `edistSet G u P ≤ clusterDelta G (L^P) (R₁^P) (R₂^P) u`. -/
theorem edistSet_le_clusterDelta (G : SimpleGraph V) (P U : Set V) (u : V) :
    edistSet G u P ≤ clusterDelta G (clusterPathL P U)
      (clusterPathR G P U 1) (clusterPathR G P U 2) u := by
  unfold clusterDelta
  refine le_min (edistSet_mono_right Set.inter_subset_left) (le_min ?_ ?_)
  · exact edistSet_le_add_of_forall' (fun _ hx => le_of_eq hx.2)
  · exact edistSet_le_add_of_forall' (fun _ hx => le_of_eq hx.2)

/-- Closed cluster-neighborhood of `u ∉ U` inside `V \ U`: `N_G[u] ∩ (V \ U)`. -/
def clusterClosedNbhd (G : SimpleGraph V) (U : Set V) (u : V) : Set V :=
  {w | w ∉ U ∧ (w = u ∨ G.Adj u w)}

/-- Membership characterization for `clusterClosedNbhd`. -/
theorem mem_clusterClosedNbhd_iff {G : SimpleGraph V} {U : Set V} {u w : V} :
    w ∈ clusterClosedNbhd G U u ↔ w ∉ U ∧ (w = u ∨ G.Adj u w) := by rfl

/-- **Lemma `th:distance-to-cluster--e-eq-dst` (`main.tex:631–653`) — Part 1**:
for every `u ∈ U`, `δ^P(u) = d_G(u, P)` (whenever `G` is connected and `P` is the support of a
shortest path intersecting `U`). -/
theorem clusterDelta_eq_edist_on_modulator {G : SimpleGraph V} {U : Set V}
    (hConn : G.Connected) (hU : IsModulator IsClusterGraph G U)
    {a b : V} (p : G.Walk a b)
    {u : V} (hu : u ∈ U) :
    clusterDelta G (clusterPathL {x | x ∈ p.support} U)
      (clusterPathR G {x | x ∈ p.support} U 1)
      (clusterPathR G {x | x ∈ p.support} U 2) u =
      edistSet G u {x | x ∈ p.support} := by
  classical
  set P : Set V := {x | x ∈ p.support}
  refine le_antisymm ?_ (edistSet_le_clusterDelta G P U u)
  -- Pick a closest vertex `z ∈ P` to `u` (exists since `p.support` is finite and nonempty):
  have hPne : P.Nonempty := ⟨a, Walk.start_mem_support p⟩
  obtain ⟨z, hzP, hzmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ P) (fun s => G.edist u s) hPne
  have hed_eq : edistSet G u P = G.edist u z := by
    refine le_antisymm (edistSet_le_of_mem hzP) ?_
    rw [edistSet_eq_iInf]
    refine le_iInf fun s => le_iInf fun hs => ?_
    by_contra hlt; push Not at hlt
    exact not_le_of_gt hlt (hzmin hs hlt.le)
  rw [hed_eq]
  obtain ⟨q, hqlen⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn u z)
  have hq_sp : IsShortestPath G q := isShortestPath_iff.mpr hqlen
  rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn u z), ← hqlen]
  -- Find the last vertex `x` on `q` belonging to `U` (exists since `u = q.getVert 0 ∈ U`)!
  let S : Finset ℕ := (Finset.range (q.length + 1)).filter fun i => q.getVert i ∈ U
  have h0S : 0 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using hu⟩
  let m := S.max' ⟨0, h0S⟩
  have hmS := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
  have hm_le : m ≤ q.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmS.1)
  have hxmU : q.getVert m ∈ U := hmS.2
  have hm_last : ∀ i, m < i → i ≤ q.length → q.getVert i ∉ U := fun i hmi hi hmem => by
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hmem⟩
    have := Finset.le_max' S i hiS; omega
  let x := q.getVert m
  have hx_in_q : x ∈ q.support := Walk.getVert_mem_support q m
  let q2 := q.dropUntil x hx_in_q
  have hq2_sp : IsShortestPath G q2 := hq_sp.dropUntil hx_in_q
  have hq2_len : q2.length = q.length - m := by
    have hspec := congrArg Walk.length (q.take_spec hx_in_q)
    rw [Walk.length_append] at hspec
    have hq1_sp := hq_sp.takeUntil hx_in_q
    have hq1_len : (q.takeUntil x hx_in_q).length = m := by
      rw [isShortestPath_iff.mp hq1_sp, hq_sp.dist_getVert hm_le]
    rw [hq1_len] at hspec
    change m + q2.length = q.length at hspec
    omega
  -- Show `q2.length ≤ 2` since all vertices after `x` on `q2` are outside `U`!
  have hq2_le2 : q2.length ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hget_q2 : ∀ j ≤ q2.length, q2.getVert j = q.getVert (m + j) := by
      intro j hj
      have htake_len : (q.takeUntil x hx_in_q).length = m := by
        rw [isShortestPath_iff.mp (hq_sp.takeUntil hx_in_q), hq_sp.dist_getVert hm_le]
      have hspec := q.take_spec hx_in_q
      have hgv := Walk.getVert_append (q.takeUntil x hx_in_q) q2 (m + j)
      have hcond : ¬(m + j < (q.takeUntil x hx_in_q).length) := by omega
      rw [ite_eq_right (fun h => hcond h), htake_len, Nat.add_sub_cancel_left] at hgv
      rw [← hgv, hspec]
    exact cluster_modulator_shortest_no_three_outside hU hq2_sp (by omega : 1 + 2 ≤ q2.length)
      (by rw [hget_q2 1 (by omega)]; exact hm_last (m + 1) (by omega) (by omega))
      (by rw [hget_q2 2 (by omega)]; exact hm_last (m + 2) (by omega) (by omega))
      (by rw [hget_q2 3 (by omega)]; exact hm_last (m + 3) (by omega) (by omega))
  -- Also `edistSet G x P = q2.length` (otherwise `u → x → P` would beat `q`!)
  have hed_xP : edistSet G x P = q2.length := by
    refine le_antisymm ((edistSet_le_of_mem hzP).trans (SimpleGraph.edist_le q2)) ?_
    rw [edistSet_eq_iInf]
    refine le_iInf fun s => le_iInf fun hs => ?_
    have htri : G.edist u s ≤ G.edist u x + G.edist x s := SimpleGraph.edist_triangle
    have huz : G.edist u z ≤ G.edist u s := by
      by_contra hlt; push Not at hlt; exact not_le_of_gt hlt (hzmin hs hlt.le)
    have hux : G.edist u x = (m : ℕ∞) := by
      rw [← SimpleGraph.Reachable.coe_dist_eq_edist (q.takeUntil x hx_in_q).reachable,
        hq_sp.dist_getVert hm_le]
    have huz_eq : G.edist u z = (q.length : ℕ∞) := by
      rw [← SimpleGraph.Reachable.coe_dist_eq_edist q.reachable, ← hqlen]
    rw [huz_eq] at huz
    rw [hux] at htri
    have hle : (q.length : ℕ∞) ≤ (m : ℕ∞) + G.edist x s := huz.trans htri
    cases hxs : G.edist x s with
    | top => exact le_top
    | coe d =>
      rw [hxs, ← Nat.cast_add, Nat.cast_le] at hle
      exact_mod_cast (by omega : q2.length ≤ d)
  have hux_le : G.edist u x ≤ (m : ℕ∞) := by
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (q.takeUntil x hx_in_q).reachable,
      hq_sp.dist_getVert hm_le]
  unfold clusterDelta
  rcases (show q2.length = 0 ∨ q2.length = 1 ∨ q2.length = 2 by omega) with h0 | h1 | h2
  · have hxz : x = z := by
      have : G.edist x z ≤ 0 := by simpa [h0] using SimpleGraph.edist_le q2
      exact SimpleGraph.edist_eq_zero_iff.mp (le_antisymm this zero_le)
    have hxL : x ∈ clusterPathL P U := ⟨hxz ▸ hzP, hxmU⟩
    calc min _ (min _ _) ≤ edistSet G u (clusterPathL P U) := min_le_left _ _
      _ ≤ G.edist u x := edistSet_le_of_mem hxL
      _ ≤ (m : ℕ∞) := hux_le
      _ ≤ (q.length : ℕ∞) := by exact_mod_cast hm_le
  · have hxR1 : x ∈ clusterPathR G P U 1 := ⟨hxmU, by simpa [h1] using hed_xP⟩
    calc min _ (min _ _) ≤ edistSet G u (clusterPathR G P U 1) + 1 :=
          (min_le_right _ _).trans (min_le_left _ _)
      _ ≤ G.edist u x + 1 := add_le_add (edistSet_le_of_mem hxR1) le_rfl
      _ ≤ (m : ℕ∞) + 1 := add_le_add hux_le le_rfl
      _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (q.length : ℕ∞) := by exact_mod_cast (by omega : m + 1 ≤ q.length)
  · have hxR2 : x ∈ clusterPathR G P U 2 := ⟨hxmU, by simpa [h2] using hed_xP⟩
    calc min _ (min _ _) ≤ edistSet G u (clusterPathR G P U 2) + 2 :=
          (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ G.edist u x + 2 := add_le_add (edistSet_le_of_mem hxR2) le_rfl
      _ ≤ (m : ℕ∞) + 2 := add_le_add hux_le le_rfl
      _ = ((m + 2 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (q.length : ℕ∞) := by exact_mod_cast (by omega : m + 2 ≤ q.length)

/-- **Lemma `th:distance-to-cluster--e-eq-dst` (`main.tex:631–653`) — Part 2**:
for every `u ∉ U`, `δ^P(u) = d_G(u, P \ (N_G[u] ∩ V))` (when `P ∩ U ≠ ∅`). -/
theorem clusterDelta_eq_edist_outside_modulator {G : SimpleGraph V} {U : Set V}
    (hConn : G.Connected) (hU : IsModulator IsClusterGraph G U)
    {a b : V} (p : G.Walk a b)
    (hPU : ∃ w ∈ U, w ∈ p.support) {u : V} (hu : u ∉ U) :
    clusterDelta G (clusterPathL {x | x ∈ p.support} U)
      (clusterPathR G {x | x ∈ p.support} U 1)
      (clusterPathR G {x | x ∈ p.support} U 2) u =
      edistSet G u ({x | x ∈ p.support} \ clusterClosedNbhd G U u) := by
  classical
  set P : Set V := {x | x ∈ p.support}
  set N : Set V := clusterClosedNbhd G U u
  set Q : Set V := P \ N
  -- Step 1: show `edistSet G u Q ≤ clusterDelta ... u`.
  have hle : edistSet G u Q ≤ clusterDelta G (clusterPathL P U)
      (clusterPathR G P U 1) (clusterPathR G P U 2) u := by
    -- If `P ∩ N = ∅`, then `Q = P`, immediate from `edistSet_le_clusterDelta`.
    -- If `P ∩ N ≠ ∅`, walking along `p` from `s ∈ P ∩ N` to `w ∈ P ∩ U` crosses out of `N`
    -- into some `t ∈ P ∩ U` (since `N` has no neighbors in `Uᶜ \ N`), so `edistSet G u Q ≤ 2`!
    by_cases hPN : (P ∩ N).Nonempty
    · obtain ⟨s, hsP, hsN⟩ := hPN
      obtain ⟨w, hwU, hwP⟩ := hPU
      have hw_notN : w ∉ N := fun h => h.1 hwU
      -- Walk along `p` from `s` to `w`:
      let r := (p.takeUntil s hsP).reverse.append (p.takeUntil w hwP)
      -- Wait: `(p.dropUntil s hsP)` or `(p.takeUntil s hsP).reverse` reaches `w` inside
      -- `p.support`!
      have hr_sub : ∀ z ∈ r.support, z ∈ p.support := fun z hz => by
        rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
        · rw [Walk.support_reverse, List.mem_reverse] at h1
          exact Walk.support_takeUntil_subset_support p hsP h1
        · exact Walk.support_takeUntil_subset_support p hwP h2
      obtain ⟨d, hd, hd1, hd2⟩ := r.exists_boundary_dart N hsN hw_notN
      have hd2P : d.snd ∈ P :=
        hr_sub d.snd (Walk.snd_mem_support_of_mem_edges r (Walk.edge_mem_edges_of_mem_darts hd))
      have hd2U : d.snd ∈ U := by
        by_contra hnotU
        rcases hd1.2 with rfl | hud1
        · exact hd2 ⟨hnotU, Or.inr d.adj⟩
        · rcases cluster_modulator_adj_trans hU hu hd1.1 hnotU hud1 d.adj with rfl | hud2
          · exact hd2 ⟨hnotU, Or.inl rfl⟩
          · exact hd2 ⟨hnotU, Or.inr hud2⟩
      have hQ_le2 : edistSet G u Q ≤ 2 := by
        have htQ : d.snd ∈ Q := ⟨hd2P, hd2⟩
        have hut : G.edist u d.snd ≤ 2 := by
          rcases hd1.2 with rfl | hud1
          · exact ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl d.adj)).trans (by norm_num)
          · calc G.edist u d.snd ≤ G.edist u d.fst + G.edist d.fst d.snd :=
            SimpleGraph.edist_triangle
              _ ≤ 1 + 1 := add_le_add ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl hud1))
                  ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl d.adj))
              _ = 2 := by norm_num
        exact (edistSet_le_of_mem htQ).trans hut
      unfold clusterDelta
      refine le_min (edistSet_mono_right fun z hz => ⟨hz.1, fun h => h.1 hz.2⟩) (le_min ?_ ?_)
      · refine hQ_le2.trans ?_
        have h1 : (1 : ℕ∞) ≤ edistSet G u (clusterPathR G P U 1) := by
          rw [edistSet_eq_iInf]
          exact le_iInf fun x => le_iInf fun hx => by
            have hne : u ≠ x := fun h => hu (h ▸ hx.1)
            cases hux : G.edist u x with
            | top => exact le_top
            | coe m =>
              have hm0 : m ≠ 0 := fun hm => hne (SimpleGraph.edist_eq_zero_iff.mp (hm ▸ hux))
              exact_mod_cast (by omega : 1 ≤ m)
        exact (by norm_num : (2 : ℕ∞) = 1 + 1) ▸ add_le_add h1 le_rfl
      · refine hQ_le2.trans ?_
        have h1 : (1 : ℕ∞) ≤ edistSet G u (clusterPathR G P U 2) := by
          rw [edistSet_eq_iInf]
          exact le_iInf fun x => le_iInf fun hx => by
            have hne : u ≠ x := fun h => hu (h ▸ hx.1)
            cases hux : G.edist u x with
            | top => exact le_top
            | coe m =>
              have hm0 : m ≠ 0 := fun hm => hne (SimpleGraph.edist_eq_zero_iff.mp (hm ▸ hux))
              exact_mod_cast (by omega : 1 ≤ m)
        calc (2 : ℕ∞) ≤ 1 + 2 := by norm_num
          _ ≤ edistSet G u (clusterPathR G P U 2) + 2 := add_le_add h1 le_rfl
    · have hQP : Q = P := by
        ext z; simp only [Q, Set.mem_sdiff, and_iff_left_iff_imp]
        intro hzP hzN; exact hPN ⟨z, hzP, hzN⟩
      rw [hQP]; exact edistSet_le_clusterDelta G P U u
  -- Step 2: show `clusterDelta ... u ≤ edistSet G u Q`!
  refine le_antisymm ?_ hle
  have hQne : Q.Nonempty := let ⟨w, hwU, hwP⟩ := hPU; ⟨w, hwP, fun h => h.1 hwU⟩
  obtain ⟨z, hzQ, hzmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ Q) (fun s => G.edist u s) hQne
  have hed_eq : edistSet G u Q = G.edist u z := by
    refine le_antisymm (edistSet_le_of_mem hzQ) ?_
    rw [edistSet_eq_iInf]
    refine le_iInf fun s => le_iInf fun hs => ?_
    by_contra hlt; push Not at hlt; exact not_le_of_gt hlt (hzmin hs hlt.le)
  rw [hed_eq]
  obtain ⟨q, hqlen⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn u z)
  have hq_sp : IsShortestPath G q := isShortestPath_iff.mpr hqlen
  rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn u z), ← hqlen]
  -- Does `q` contain any vertex of `U`?
  by_cases hqU : ∃ i ≤ q.length, q.getVert i ∈ U
  · -- Take the LAST vertex `x = q.getVert m ∈ U` on `q`!
    let S : Finset ℕ := (Finset.range (q.length + 1)).filter fun i => q.getVert i ∈ U
    have hSne : S.Nonempty := let ⟨i, hi, hiU⟩ :=
      hqU; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hiU⟩⟩
    let m := S.max' hSne
    have hmS := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hm_le : m ≤ q.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmS.1)
    have hxmU : q.getVert m ∈ U := hmS.2
    have hm_last : ∀ i, m < i → i ≤ q.length → q.getVert i ∉ U := fun i hmi hi hmem => by
      have := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hmem⟩); omega
    let x := q.getVert m
    have hx_in_q : x ∈ q.support := Walk.getVert_mem_support q m
    let q2 := q.dropUntil x hx_in_q
    have hq2_sp : IsShortestPath G q2 := hq_sp.dropUntil hx_in_q
    have hq2_len : q2.length = q.length - m := by
      have hspec := congrArg Walk.length (q.take_spec hx_in_q)
      rw [Walk.length_append, isShortestPath_iff.mp (hq_sp.takeUntil hx_in_q),
        hq_sp.dist_getVert hm_le] at hspec
      change m + q2.length = q.length at hspec
      omega
    have hq2_le2 : q2.length ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hget_q2 : ∀ j ≤ q2.length, q2.getVert j = q.getVert (m + j) := by
        intro j hj
        have htake_len : (q.takeUntil x hx_in_q).length = m := by
          rw [isShortestPath_iff.mp (hq_sp.takeUntil hx_in_q), hq_sp.dist_getVert hm_le]
        have hgv := Walk.getVert_append (q.takeUntil x hx_in_q) q2 (m + j)
        rw [ite_eq_right (fun h => by omega), htake_len, Nat.add_sub_cancel_left] at hgv
        rw [← hgv, q.take_spec hx_in_q]
      exact cluster_modulator_shortest_no_three_outside hU hq2_sp (by omega : 1 + 2 ≤ q2.length)
        (by rw [hget_q2 1 (by omega)]; exact hm_last (m + 1) (by omega) (by omega))
        (by rw [hget_q2 2 (by omega)]; exact hm_last (m + 2) (by omega) (by omega))
        (by rw [hget_q2 3 (by omega)]; exact hm_last (m + 3) (by omega) (by omega))
    -- Crucial observation: `edistSet G x P` can be `< q2.length` ONLY IF a shorter walk from `x` to
    -- `P`
    -- hits `P ∩ N`, which STILL gives `edistSet G x P ≤ q2.length`, so `clusterDelta ... x ≤
    -- q2.length`!
    -- Wait: by Part 1 (`clusterDelta_eq_edist_on_modulator`), `clusterDelta ... x = edistSet G x P
    -- ≤ q2.length`,
    -- and wait: `edistSet G x P` could be `0, 1, 2`, so `x ∈ L ∪ R₁ ∪ R₂` with `d(x, P) ≤
    -- q2.length`!
    have hed_xP_le : edistSet G x P ≤ q2.length :=
      (edistSet_le_of_mem hzQ.1).trans (SimpleGraph.edist_le q2)
    have hux_le : G.edist u x ≤ (m : ℕ∞) := by
      rw [← SimpleGraph.Reachable.coe_dist_eq_edist (q.takeUntil x hx_in_q).reachable,
        hq_sp.dist_getVert hm_le]
    cases hxP : edistSet G x P with
    | top => rw [hxP] at hed_xP_le; simp at hed_xP_le
    | coe d =>
      rw [hxP] at hed_xP_le
      have hd_le : d ≤ q2.length := Nat.cast_le.mp hed_xP_le
      unfold clusterDelta
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
      · have hxP' : x ∈ P := by
          obtain ⟨s, hsP, hsmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ P)
            (fun t => G.edist x t) ⟨a, Walk.start_mem_support p⟩
          have hxs : G.edist x s = 0 := by
            have : edistSet G x P = G.edist x s := by
              refine le_antisymm (edistSet_le_of_mem hsP) ?_
              rw [edistSet_eq_iInf]
              exact le_iInf fun t => le_iInf fun ht => by
                by_contra hlt; push Not at hlt; exact not_le_of_gt hlt (hsmin ht hlt.le)
            rw [← this, hxP]; rfl
          exact (SimpleGraph.edist_eq_zero_iff.mp hxs) ▸ hsP
        calc min _ (min _ _) ≤ edistSet G u (clusterPathL P U) := min_le_left _ _
          _ ≤ G.edist u x := edistSet_le_of_mem ⟨hxP', hxmU⟩
          _ ≤ (m : ℕ∞) := hux_le
          _ ≤ (q.length : ℕ∞) := by exact_mod_cast hm_le
      · calc min _ (min _ _) ≤ edistSet G u (clusterPathR G P U 1) + 1 :=
              (min_le_right _ _).trans (min_le_left _ _)
          _ ≤ G.edist u x + 1 := add_le_add (edistSet_le_of_mem ⟨hxmU, hxP⟩) le_rfl
          _ ≤ (m : ℕ∞) + 1 := add_le_add hux_le le_rfl
          _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ (q.length : ℕ∞) := by exact_mod_cast (by omega : m + 1 ≤ q.length)
      · calc min _ (min _ _) ≤ edistSet G u (clusterPathR G P U 2) + 2 :=
              (min_le_right _ _).trans (min_le_right _ _)
          _ ≤ G.edist u x + 2 := add_le_add (edistSet_le_of_mem ⟨hxmU, hxP⟩) le_rfl
          _ ≤ (m : ℕ∞) + 2 := add_le_add hux_le le_rfl
          _ = ((m + 2 : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ (q.length : ℕ∞) := by exact_mod_cast (by omega : m + 2 ≤ q.length)
  · -- `q` contains NO vertex of `U`! Since `z ∉ N` and `z = q.getVert q.length`, `q.length ≥ 2`
    -- (and `q.length ≤ 1` would put `z ∈ N`!), contradiction with
    -- `cluster_modulator_shortest_no_three_outside`!
    push Not at hqU
    exfalso
    have hq2 : 2 ≤ q.length := by
      by_contra hlt; push Not at hlt
      rcases (show q.length = 0 ∨ q.length = 1 by omega) with h0 | h1
      · have huz : u = z := by
          have : q.getVert 0 = q.getVert q.length := by rw [h0]
          simpa using this
        exact hzQ.2 ⟨by rw [← huz]; exact hu,
          Or.inl huz.symm⟩
      · have huz : G.Adj u z := by
          have h := q.adj_getVert_succ (by omega : 0 < q.length)
          have hgv1 : q.getVert 1 = z := by rw [← h1]; exact Walk.getVert_length q
          simpa [hgv1] using h
        exact hzQ.2 ⟨by have := hqU q.length le_rfl; simpa using this, Or.inr huz⟩
    exact cluster_modulator_shortest_no_three_outside hU hq_sp hq2
      (hqU 0 (by omega)) (hqU 1 (by omega)) (hqU 2 (by omega))

/-! ### 3. Lemma `th:distance-to-cluster--path-from-csc`: Disproof and Sharp Repair -/

/-- **Disproof of literal unfiltered Lemma `th:distance-to-cluster--path-from-csc`
(`main.tex:657–669`)**: in a 4-vertex star centered at `0` with `U = {0, 1, 2}` and `P = (0, 1)`,
`P` is a shortest path with `ecc = 1` and both endpoints in `U`, yet `R₁^P = {2}` and `h_π = ∅`
(so `C = ∅`), making the unfiltered CSC instance with `R^P = R₁^P ∪ R₂^P = {2}` unsatisfiable. -/
theorem distance_to_cluster_unfiltered_csc_counterexample :
    ∃ (G : SimpleGraph (Fin 4)) (U : Set (Fin 4)) (u v : Fin 4) (p : G.Walk u v),
      G.Connected ∧ IsModulator IsClusterGraph G U ∧ u ∈ U ∧ v ∈ U ∧
      IsShortestPath G p ∧ HasEccentricityLe G {x | x ∈ p.support} 1 ∧
      (∀ i < p.length, p.getVert i ∈ U ∧ p.getVert (i + 1) ∈ U →
        G.Adj (p.getVert i) (p.getVert (i + 1))) ∧
      (clusterPathR G {x | x ∈ p.support} U 1).Nonempty ∧
      ¬∃ s : Fin 0 → Fin 4 × Fin 4,
        ∀ r ∈ clusterPathR G {x | x ∈ p.support} U 1 ∪ clusterPathR G {x | x ∈ p.support} U 2,
          ∃ i : Fin 0, r ∈ clusterPsi G (clusterPathR G {x | x ∈ p.support} U 2) (s i) := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a = 0 ∧ b ≠ 0
  let U : Set (Fin 4) := {0, 1, 2}
  have h01 : G.Adj 0 1 := by simp [G, SimpleGraph.fromRel_adj]
  have h02 : G.Adj 0 2 := by simp [G, SimpleGraph.fromRel_adj]
  have h03 : G.Adj 0 3 := by simp [G, SimpleGraph.fromRel_adj]
  let p : G.Walk 0 1 := Walk.cons h01 Walk.nil
  refine ⟨G, U, 0, 1, p, ?_, ?_, by simp [U], by simp [U], ?_, ?_,
    fun i hi _ => p.adj_getVert_succ hi, ?_, ?_⟩
  · refine ⟨fun x y => ?_⟩
    have hr : ∀ z : Fin 4, G.Reachable 0 z := fun z => by
      fin_cases z
      · exact Reachable.rfl
      · exact h01.reachable
      · exact h02.reachable
      · exact h03.reachable
    exact (hr x).symm.trans (hr y)
  · rw [isModulator_iff, isClusterGraph_iff_adj_trans]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab _
    have ha3 : a = 3 := by fin_cases a <;> first | rfl | simp [U] at ha
    have hb3 : b = 3 := by fin_cases b <;> first | rfl | simp [U] at hb
    subst ha3; subst hb3
    exact (G.loopless.irrefl 3 hab).elim
  · rw [isShortestPath_iff]
    have h1 : G.dist 0 1 ≤ 1 := G.dist_le p
    have h2 : 1 ≤ G.dist 0 1 := by
      by_contra h0; have hd0 : G.dist 0 1 = 0 := by omega
      have := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
        (not_not.mpr p.reachable)
      exact absurd this (by decide)
    change 1 = _; omega
  · rw [hasEccentricityLe_iff]
    intro z
    refine ⟨0, by simp [p], ?_⟩
    rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
    fin_cases z
    · exact Or.inr rfl
    · exact Or.inl h01.symm
    · exact Or.inl h02.symm
    · exact Or.inl h03.symm
  · refine ⟨2, by simp [U], ?_⟩
    have hle : edistSet G 2 {x | x ∈ p.support} ≤ 1 :=
      (edistSet_le_of_mem (by simp [p] : (0 : Fin 4) ∈ {x | x ∈ p.support})).trans
        ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl h02.symm))
    have hge : (1 : ℕ∞) ≤ edistSet G 2 {x | x ∈ p.support} := by
      rw [edistSet_eq_iInf]
      refine le_iInf fun s => le_iInf fun hs => ?_
      have hne : (2 : Fin 4) ≠ s := by
        simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hs
        rcases hs with rfl | rfl <;> decide
      cases h2s : G.edist 2 s with
      | top => exact le_top
      | coe m =>
        have hm0 : m ≠ 0 := fun hm => hne (SimpleGraph.edist_eq_zero_iff.mp (hm ▸ h2s))
        exact_mod_cast (by omega : 1 ≤ m)
    exact le_antisymm hle hge
  · rintro ⟨s, hs⟩
    have h2mem : (2 : Fin 4) ∈
        clusterPathR G {x | x ∈ p.support} U 1 ∪ clusterPathR G {x | x ∈ p.support} U 2 := by
      left; refine ⟨by simp [U], ?_⟩
      have hle : edistSet G 2 {x | x ∈ p.support} ≤ 1 :=
        (edistSet_le_of_mem (by simp [p] : (0 : Fin 4) ∈ {x | x ∈ p.support})).trans
          ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl h02.symm))
      have hge : (1 : ℕ∞) ≤ edistSet G 2 {x | x ∈ p.support} := by
        rw [edistSet_eq_iInf]
        refine le_iInf fun t => le_iInf fun ht => ?_
        have hne : (2 : Fin 4) ≠ t := by
          simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at ht
          rcases ht with rfl | rfl <;> decide
        cases h2t : G.edist 2 t with
        | top => exact le_top
        | coe m =>
          have hm0 : m ≠ 0 := fun hm => hne (SimpleGraph.edist_eq_zero_iff.mp (hm ▸ h2t))
          exact_mod_cast (by omega : 1 ≤ m)
      exact le_antisymm hle hge
    obtain ⟨i, _⟩ := hs 2 h2mem
    exact i.elim0

/-- **Sharp repair of Lemma `th:distance-to-cluster--path-from-csc`, Observation
`th:distance-to-cluster--ecc-1-e-2`, Corollary `th:distance-to-cluster--remove-candidates-when-k-1`,
and Lemma `th:distance-to-cluster--path-from-csc--one-in-v` (`main.tex:657–726`)**:
given any vertex set `P'` containing `L` such that every `r ∈ R₁` with `edistSet G r L > 1` is
adjacent to some vertex in `P'` and every `r ∈ R₂` with `edistSet G r L > 2` has `edist ≤ 2` to
some vertex in `P'`, we have:
1. `edistSet G u P' ≤ clusterDelta G L R₁ R₂ u` for every `u : V`;
2. if `L = L^P, R₁ = R₁^P, R₂ = R₂^P` for a shortest path `P` with `ecc(P) ≤ k` and `P ∩ U ≠ ∅`,
   then `HasEccentricityLe G P' (max 2 k)`;
3. if additionally `k = 1`, then `clusterDelta G L R₁ R₂ u ≤ 2` for every `u`, and if every
   `z ∉ U` with `clusterDelta G L R₁ R₂ z = 2` has a vertex of `P'` in `clusterClosedNbhd G U z`,
   then `HasEccentricityLe G P' 1`. -/
theorem cluster_ecc_from_covered_requirements {G : SimpleGraph V} {L R₁ R₂ P' : Set V}
    (hL : L ⊆ P')
    (hR1 : ∀ r ∈ R₁, (1 : ℕ∞) < edistSet G r L → ∃ s ∈ P', G.Adj s r)
    (hR2 : ∀ r ∈ R₂, (2 : ℕ∞) < edistSet G r L → ∃ s ∈ P', G.edist s r ≤ 2) :
    ∀ u : V, edistSet G u P' ≤ clusterDelta G L R₁ R₂ u := by
  intro u
  unfold clusterDelta
  refine le_min (edistSet_mono_right hL) (le_min ?_ ?_)
  · refine edistSet_le_add_of_forall' fun r hr => ?_
    by_cases h1 : edistSet G r L ≤ 1
    · exact (edistSet_mono_right hL).trans h1
    · obtain ⟨s, hs, hsr⟩ := hR1 r hr (lt_of_not_ge h1)
      exact (edistSet_le_of_mem hs).trans
        ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl hsr.symm))
  · refine edistSet_le_add_of_forall' fun r hr => ?_
    by_cases h2 : edistSet G r L ≤ 2
    · exact (edistSet_mono_right hL).trans h2
    · obtain ⟨s, hs, hsr⟩ := hR2 r hr (lt_of_not_ge h2)
      exact (edistSet_le_of_mem hs).trans (SimpleGraph.edist_comm (u := r) (v := s) ▸ hsr)

/-- **Observation `th:distance-to-cluster--ecc-1-e-2` (`main.tex:686–696`)**:
if `HasEccentricityLe G P 1` and `P ∩ U ≠ ∅`, then `δ^P(u) ≤ 2` for every vertex `u : V`. -/
theorem clusterDelta_le_two_of_ecc_one {G : SimpleGraph V} {U : Set V}
    (hConn : G.Connected) (hU : IsModulator IsClusterGraph G U)
    {a b : V} {p : G.Walk a b}
    (hPU : ∃ w ∈ U, w ∈ p.support) (hecc : HasEccentricityLe G {x | x ∈ p.support} 1) (u : V) :
    clusterDelta G (clusterPathL {x | x ∈ p.support} U)
      (clusterPathR G {x | x ∈ p.support} U 1)
      (clusterPathR G {x | x ∈ p.support} U 2) u ≤ 2 := by
  classical
  rw [hasEccentricityLe_iff] at hecc
  by_cases hu : u ∈ U
  · rw [clusterDelta_eq_edist_on_modulator hConn hU p hu]
    obtain ⟨s, hs, hd⟩ := hecc u
    exact ((edistSet_le_of_mem hs).trans hd).trans (by norm_num)
  · rw [clusterDelta_eq_edist_outside_modulator hConn hU p hPU hu]
    obtain ⟨s, hs, hd⟩ := hecc u
    by_cases hsN : s ∈ clusterClosedNbhd G U u
    · obtain ⟨w, hwU, hwP⟩ := hPU
      let r := (p.takeUntil s hs).reverse.append (p.takeUntil w hwP)
      have hr_sub : ∀ z ∈ r.support, z ∈ p.support := fun z hz => by
        rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
        · rw [Walk.support_reverse,
          List.mem_reverse] at h1; exact Walk.support_takeUntil_subset_support p hs h1
        · exact Walk.support_takeUntil_subset_support p hwP h2
      obtain ⟨d, hdm, hd1, hd2⟩ :=
        r.exists_boundary_dart (clusterClosedNbhd G U u) hsN (fun h => h.1 hwU)
      have htP : d.snd ∈ {x | x ∈ p.support} :=
        hr_sub d.snd (Walk.snd_mem_support_of_mem_edges r (Walk.edge_mem_edges_of_mem_darts hdm))
      refine (edistSet_le_of_mem (S := {x | x ∈ p.support} \ clusterClosedNbhd G U u)
        ⟨htP, hd2⟩).trans ?_
      rcases hd1.2 with rfl | hud1
      · exact ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl d.adj)).trans (by norm_num)
      · calc G.edist u d.snd ≤ G.edist u d.fst + G.edist d.fst d.snd := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl hud1))
              ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl d.adj))
          _ = 2 := by norm_num
    · exact ((edistSet_le_of_mem (S := {x | x ∈ p.support} \ clusterClosedNbhd G U u)
        ⟨hs, hsN⟩).trans hd).trans (by norm_num)

private lemma hasEccentricityLe_of_forall_edistSet_le {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (h : ∀ u : V, edistSet G u S ≤ k) : HasEccentricityLe G S k := by
  rw [hasEccentricityLe_iff]
  intro u
  by_cases hne : S.Nonempty
  · obtain ⟨s, hs, hmin⟩ :=
      exists_minimalFor_of_wellFoundedLT (· ∈ S) (fun t => G.edist u t) hne
    have heq : edistSet G u S = G.edist u s := by
      refine le_antisymm (edistSet_le_of_mem hs) ?_
      rw [edistSet_eq_iInf]
      exact le_iInf fun t => le_iInf fun ht => by
        by_contra hlt; push Not at hlt; exact not_le_of_gt hlt (hmin ht hlt.le)
    exact ⟨s, hs, heq ▸ h u⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hu := h u
    rw [hne, edistSet_empty] at hu
    simp at hu

/-- **Corollary `th:distance-to-cluster--path-from-csc` (`main.tex:657–682`) +
`th:distance-to-cluster--remove-candidates-when-k-1` (`main.tex:698–711`)**:
deriving `HasEccentricityLe G P' (max 2 k)` (and `HasEccentricityLe G P' 1` when `k = 1` and
`δ^P = 2` vertices are covered in `N_G[z] \ U`). -/
theorem cluster_hasEccentricityLe_of_covered {G : SimpleGraph V} {U P' : Set V}
    (hConn : G.Connected) (hU : IsModulator IsClusterGraph G U)
    {a b : V} {p : G.Walk a b}
    (hPU : ∃ w ∈ U, w ∈ p.support) {k : ℕ} (hecc : HasEccentricityLe G {x | x ∈ p.support} k)
    (hL : clusterPathL {x | x ∈ p.support} U ⊆ P')
    (hR1 : ∀ r ∈ clusterPathR G {x | x ∈ p.support} U 1,
      (1 : ℕ∞) < edistSet G r (clusterPathL {x | x ∈ p.support} U) → ∃ s ∈ P', G.Adj s r)
    (hR2 : ∀ r ∈ clusterPathR G {x | x ∈ p.support} U 2,
      (2 : ℕ∞) < edistSet G r (clusterPathL {x | x ∈ p.support} U) → ∃ s ∈ P', G.edist s r ≤ 2) :
    HasEccentricityLe G P' (max 2 k) ∧
    (k = 1 →
      (∀ z : V, z ∉ U →
        clusterDelta G (clusterPathL {x | x ∈ p.support} U)
          (clusterPathR G {x | x ∈ p.support} U 1)
          (clusterPathR G {x | x ∈ p.support} U 2) z = 2 →
        ∃ s ∈ P', s ∈ clusterClosedNbhd G U z) →
      HasEccentricityLe G P' 1) := by
  classical
  set P : Set V := {x | x ∈ p.support}
  set L := clusterPathL P U
  set R₁ := clusterPathR G P U 1
  set R₂ := clusterPathR G P U 2
  have hcov := cluster_ecc_from_covered_requirements hL hR1 hR2
  have hmax : HasEccentricityLe G P' (max 2 k) := by
    refine hasEccentricityLe_of_forall_edistSet_le fun u => (hcov u).trans ?_
    by_cases hu : u ∈ U
    · rw [clusterDelta_eq_edist_on_modulator hConn hU p hu]
      obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hecc u
      exact ((edistSet_le_of_mem hs).trans hd).trans (by exact_mod_cast le_max_right 2 k)
    · rw [clusterDelta_eq_edist_outside_modulator hConn hU p hPU hu]
      obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hecc u
      by_cases hsN : s ∈ clusterClosedNbhd G U u
      · obtain ⟨w, hwU, hwP⟩ := hPU
        let r := (p.takeUntil s hs).reverse.append (p.takeUntil w hwP)
        have hr_sub : ∀ z ∈ r.support, z ∈ p.support := fun z hz => by
          rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
          · rw [Walk.support_reverse,
            List.mem_reverse] at h1; exact Walk.support_takeUntil_subset_support p hs h1
          · exact Walk.support_takeUntil_subset_support p hwP h2
        obtain ⟨d, hdm, hd1, hd2⟩ :=
          r.exists_boundary_dart (clusterClosedNbhd G U u) hsN (fun h => h.1 hwU)
        have htP : d.snd ∈ P :=
          hr_sub d.snd (Walk.snd_mem_support_of_mem_edges r (Walk.edge_mem_edges_of_mem_darts hdm))
        refine (edistSet_le_of_mem (S := P \ clusterClosedNbhd G U u) ⟨htP, hd2⟩).trans ?_
        have hle2 : G.edist u d.snd ≤ 2 := by
          rcases hd1.2 with rfl | hud1
          · exact ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl d.adj)).trans (by norm_num)
          · calc G.edist u d.snd ≤ G.edist u d.fst + G.edist d.fst d.snd :=
            SimpleGraph.edist_triangle
              _ ≤ 1 + 1 := add_le_add ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl hud1))
                  ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl d.adj))
              _ = 2 := by norm_num
        exact hle2.trans (by exact_mod_cast le_max_left 2 k)
      · exact ((edistSet_le_of_mem (S := P \ clusterClosedNbhd G U u) ⟨hs, hsN⟩).trans hd).trans
          (by exact_mod_cast le_max_right 2 k)
  refine ⟨hmax, fun hk1 hdelta2 => ?_⟩
  subst hk1
  refine hasEccentricityLe_of_forall_edistSet_le fun u => ?_
  by_cases hu : u ∈ U
  · refine (hcov u).trans ?_
    rw [clusterDelta_eq_edist_on_modulator hConn hU p hu]
    obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hecc u
    exact (edistSet_le_of_mem hs).trans hd
  · have hle2 := clusterDelta_le_two_of_ecc_one hConn hU hPU hecc u
    by_cases hlt2 : clusterDelta G L R₁ R₂ u ≤ 1
    · exact (hcov u).trans hlt2
    · have heq2 : clusterDelta G L R₁ R₂ u = 2 := by
        refine le_antisymm hle2 ?_
        cases hd : clusterDelta G L R₁ R₂ u with
        | top => exact le_top
        | coe m =>
          rw [hd] at hlt2
          have : ¬(m ≤ 1) := fun hm => hlt2 (by exact_mod_cast hm)
          exact_mod_cast (by omega : 2 ≤ m)
      obtain ⟨s, hsP', hsN⟩ := hdelta2 u hu heq2
      exact (edistSet_le_of_mem hsP').trans
        ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (hsN.2.symm.imp id Eq.symm))

/-! ### 4. Operation-Count Bound for Theorem `th:distance-to-cluster--complexity` -/

/-- **Theorem `th:distance-to-cluster--complexity` (`main.tex:741–756`) — Operation-count bound**:
the number of `(L, s, R₁, R₂)` guesses times the CSC DP cost `2^{2p} p n²` plus `n⁴` endpoint
prepend/append checks of cost `n` is bounded by `O(2^{4p} p n^6)` (explicitly `≤ 2 * 2^{4p} p n^6`
for `1 ≤ p, n`). -/
theorem distance_to_cluster_ops_bound (p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (4 ^ p * n) * (2 ^ (2 * p) * p * n ^ 2 + n ^ 4 * n) ≤ 2 * (2 ^ (4 * p) * p * n ^ 6) := by
  have h4p : 4 ^ p = 2 ^ (2 * p) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hmul : 2 ^ (2 * p) * 2 ^ (2 * p) = 2 ^ (4 * p) := by
    rw [← pow_add, show 2 * p + 2 * p = 4 * p by ring]
  have h1 : (4 ^ p * n) * (2 ^ (2 * p) * p * n ^ 2) ≤ 2 ^ (4 * p) * p * n ^ 6 := by
    rw [h4p]
    have hn3 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by omega)
    calc (2 ^ (2 * p) * n) * (2 ^ (2 * p) * p * n ^ 2)
        = (2 ^ (2 * p) * 2 ^ (2 * p)) * p * n ^ 3 := by ring
      _ = 2 ^ (4 * p) * p * n ^ 3 := by rw [hmul]
      _ ≤ 2 ^ (4 * p) * p * n ^ 6 := Nat.mul_le_mul_left _ hn3
  have h2 : (4 ^ p * n) * (n ^ 4 * n) ≤ 2 ^ (4 * p) * p * n ^ 6 := by
    rw [h4p]
    have hpow : 2 ^ (2 * p) ≤ 2 ^ (4 * p) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_p : 2 ^ (2 * p) ≤ 2 ^ (4 * p) * p :=
      hpow.trans (Nat.le_mul_of_pos_right _ hp)
    calc (2 ^ (2 * p) * n) * (n ^ 4 * n)
        = 2 ^ (2 * p) * n ^ 6 := by ring
      _ ≤ (2 ^ (4 * p) * p) * n ^ 6 := Nat.mul_le_mul_right _ hpow_p
  rw [mul_add]; omega

end ClusterDelta

end Papers.arxiv_2008_07898
