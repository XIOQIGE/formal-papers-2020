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
public import Papers.arxiv_2008_07898.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# MESP Structural Theory for Distance to Disjoint Paths (Section 3.4 of arXiv:2008.07898)

This module formalizes the structural definitions, lemmas, counterexample, and sharp repairs of
Subsection 3.4 of Kučera–Suchý (`arXiv:2008.07898`, `main.tex:759–1005`):
- Definitions of `cHat`, `pathLetters`, `deltaOfPath`, `estDist` (`d_G^δ`), `IsCandidateSegment`,
  and `segmentSatisfies`.
- Observation `th:distance-to-disjoint-paths--d-le-de` (`edistSet_le_estDist`).
- Lemma `th:disjoint-paths--sat-size-outside-P`:
  - Disproof (`disjoint_paths_candidate_segment_sat_counterexample`) on a 13-vertex graph with
    `k = 2` showing that an arbitrary candidate segment `σ̄ ∉ P` can satisfy `3 > 2` vertices
    outside `P` when a shortest path from `v` to `σ̄` traverses a modulator vertex `c ∈ C` with
    `δ^P(c) > d_G(c, σ̄)`.
  - Sharp repair (`disjoint_paths_true_segment_sat_le_two`) proving `|D| ≤ 2` for every true
    segment `σ ⊆ P`.
- Corollary `th:disjoint-paths--u-size` (`disjoint_paths_u_size_le`).
- Lemma `th:disjoint-paths--distance-to-mesp` (`disjoint_paths_distance_to_mesp`).
- Observation `th:distance-to-disjoint-paths--est-plus-1-sat-same-pi-i`
  (`disjoint_paths_est_plus_one_sat_same_segment`).
- Lemma `th:distance-to-disjoint-paths--two-est-plus-one-implies-true-segment`
  (`disjoint_paths_two_est_plus_one_eq_true_segment`).
- Lemma `th:distance-to-disjoint-paths--est-big-implies-plus-one`
  (`disjoint_paths_est_big_implies_two_plus_one`).
- Arithmetic requirement-size and operation-count bounds for Theorem
  `th:distance-to-disjoint-paths--complexity` (`disjoint_paths_req_card_le`,
  `distance_to_disjoint_paths_ops_bound`).
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph

/-! ### 1. Definitions and Observation `th:distance-to-disjoint-paths--d-le-de` -/

section DisjointPathsDefs

variable {V : Type*}

/-- Augmented modulator `Ĉ^P = C ∪ {s, t}` for a path with endpoints `s, t` (`main.tex:774`). -/
def cHat (C : Set V) (s t : V) : Set V :=
  C ∪ {s, t}

/-- Membership in `cHat C s t`. -/
theorem mem_cHat_iff {C : Set V} {s t v : V} :
    v ∈ cHat C s t ↔ v ∈ C ∨ v = s ∨ v = t := by
  simp only [cHat, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Letters `L^P = P ∩ Ĉ^P` along a walk `p : G.Walk s t` (`main.tex:775`). -/
def pathLetters {G : SimpleGraph V} {s t : V} (p : G.Walk s t) (C : Set V) : Set V :=
  {x | x ∈ p.support} ∩ cHat C s t

/-- Path distance profile `δ^P(v) = d_G(v, P)` (`main.tex:777`). -/
noncomputable def deltaOfPath (G : SimpleGraph V) {s t : V} (p : G.Walk s t) (v : V) : ℕ∞ :=
  edistSet G v {x | x ∈ p.support}

/-- Unfolding characterization of `deltaOfPath` in terms of `edistSet`. -/
theorem deltaOfPath_eq_edistSet {G : SimpleGraph V} {s t : V} {p : G.Walk s t} {v : V} :
    deltaOfPath G p v = edistSet G v {x | x ∈ p.support} := by rfl

/-- Any vertex on `p` has `deltaOfPath G p u = 0`. -/
theorem deltaOfPath_eq_zero_of_mem {G : SimpleGraph V} {s t : V} {p : G.Walk s t} {u : V}
    (hu : u ∈ p.support) : deltaOfPath G p u = 0 := by
  rw [deltaOfPath, edistSet_eq_iInf]
  have hm : u ∈ {x | x ∈ p.support} := hu
  exact le_antisymm (by simpa using biInf_le (fun z => G.edist u z) hm) zero_le

/-- Estimated distance `d_G^δ(v, S) = min_{x ∈ S} (d_G(v, x) + δ(x))` (`main.tex:791–794`). -/
noncomputable def estDist (G : SimpleGraph V) (δ : V → ℕ∞) (v : V) (S : Set V) : ℕ∞ :=
  ⨅ x ∈ S, G.edist v x + δ x

/-- Characterization of `estDist` as an infimum. -/
theorem estDist_eq_iInf {G : SimpleGraph V} {δ : V → ℕ∞} {v : V} {S : Set V} :
    estDist G δ v S = ⨅ x ∈ S, G.edist v x + δ x := by rfl

/-- A candidate segment `σ ⊆ V` between `a, b` with respect to `CHat` is the set of internal
vertices of a shortest `a`-`b` path whose internal vertices avoid `CHat` (`main.tex:783`). -/
def IsCandidateSegment (G : SimpleGraph V) (CHat : Set V) (a b : V) (σ : Set V) : Prop :=
  ∃ q : G.Walk a b, IsShortestPath G q ∧
    (∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ CHat) ∧
    σ = {w | w ∈ q.support ∧ w ≠ a ∧ w ≠ b}

/-- A candidate segment `σ` *satisfies* `v` with respect to `(CHat, δ, k)` if
`d_G(v, σ) ≤ k < d_G^δ(v, CHat)` (`main.tex:809`). -/
def segmentSatisfies (G : SimpleGraph V) (CHat : Set V) (δ : V → ℕ∞) (k : ℕ)
    (σ : Set V) (v : V) : Prop :=
  edistSet G v σ ≤ k ∧ (k : ℕ∞) < estDist G δ v CHat

/-- **Observation `th:distance-to-disjoint-paths--d-le-de` (`main.tex:796–805`)**:
for any walk `p` and `v : V`, `d_G(v, P) ≤ d_G^{δ^P}(v, S)`. -/
theorem edistSet_le_estDist {G : SimpleGraph V} {s t : V} (p : G.Walk s t) (S : Set V) (v : V) :
    edistSet G v {x | x ∈ p.support} ≤ estDist G (deltaOfPath G p) v S := by
  classical
  rw [edistSet_eq_iInf]
  refine le_iInf fun x => le_iInf fun _ => ?_
  have hne : p.support.toFinset.Nonempty := ⟨s, by simp⟩
  obtain ⟨y, hy, hmin⟩ := p.support.toFinset.exists_min_image (fun z => G.edist x z) hne
  have hyP : y ∈ {z | z ∈ p.support} := List.mem_toFinset.mp hy
  have hδ : deltaOfPath G p x = G.edist x y := by
    rw [deltaOfPath, edistSet_eq_iInf]
    exact le_antisymm (biInf_le (fun z => G.edist x z) hyP)
      (le_iInf fun z => le_iInf fun hz => hmin z (List.mem_toFinset.mpr hz))
  rw [hδ]
  exact (biInf_le (fun z => G.edist v z) hyP).trans G.edist_triangle

/-- For any `x ∈ S`, `estDist G δ v S ≤ G.edist v x + δ x`. -/
theorem estDist_le_of_mem {G : SimpleGraph V} {δ : V → ℕ∞} {v x : V} {S : Set V} (hx : x ∈ S) :
    estDist G δ v S ≤ G.edist v x + δ x :=
  biInf_le (fun z => G.edist v z + δ z) hx

/-- `estDist G δ · S` is `1`-Lipschitz along edges of `G`. -/
theorem estDist_le_add_one_of_adj {G : SimpleGraph V} {δ : V → ℕ∞} {u v : V} {S : Set V}
    (huv : G.Adj u v) : estDist G δ u S ≤ estDist G δ v S + 1 := by
  by_cases htop : estDist G δ v S = ⊤
  · rw [htop]; exact le_top
  · suffices ∀ m : ℕ, estDist G δ v S ≤ m → estDist G δ u S ≤ (m : ℕ∞) + 1 by
      have hcoe := ENat.natCast_toNat htop
      exact (this _ (le_of_eq hcoe.symm)).trans_eq (by rw [hcoe])
    intro m hm
    by_cases hSne : S.Nonempty
    · have hex : ∃ x ∈ S, G.edist v x + δ x = estDist G δ v S := by
        obtain ⟨d, ⟨x, hx, hdx⟩, hmin⟩ :=
          @WellFounded.has_min ℕ∞ (· < ·) inferInstance
            {d | ∃ x ∈ S, G.edist v x + δ x = d} ⟨_, hSne.some, hSne.some_mem, rfl⟩
        refine ⟨x, hx, le_antisymm ?_ (estDist_le_of_mem hx)⟩
        rw [hdx]
        refine le_iInf fun y => le_iInf fun hy => ?_
        by_contra hlt; push Not at hlt
        exact hmin _ ⟨y, hy, rfl⟩ hlt
      obtain ⟨x, hx, hdx⟩ := hex
      have h1 : G.edist u v ≤ 1 := by simpa using G.edist_le (Walk.cons huv Walk.nil)
      calc estDist G δ u S
          ≤ G.edist u x + δ x := estDist_le_of_mem hx
        _ ≤ (G.edist u v + G.edist v x) + δ x := add_le_add G.edist_triangle le_rfl
        _ ≤ (1 + G.edist v x) + δ x := add_le_add (add_le_add h1 le_rfl) le_rfl
        _ = (G.edist v x + δ x) + 1 := by rw [add_assoc, add_comm (1 : ℕ∞)]
        _ = estDist G δ v S + 1 := by rw [hdx]
        _ ≤ (m : ℕ∞) + 1 := add_le_add hm le_rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      simp [estDist, hSne] at hm

/-- If a shortest walk `r : G.Walk v u` to a vertex `u ∈ P` satisfies
`r.length ≤ k < d_G^{δ^P}(v, Ĉ)`, then `r` contains no vertex of `Ĉ`. -/
theorem walk_to_path_avoids_cHat {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {CHat : Set V} {k : ℕ} {v u : V} (hu : u ∈ p.support) (r : G.Walk v u)
    (hr : r.length ≤ k) (hest : (k : ℕ∞) < estDist G (deltaOfPath G p) v CHat) :
    ∀ w ∈ r.support, w ∉ CHat := by
  classical
  intro w hw hwC
  have h1 : estDist G (deltaOfPath G p) v CHat ≤ G.edist v w + deltaOfPath G p w :=
    estDist_le_of_mem hwC
  have h2 : G.edist v w ≤ (r.takeUntil w hw).length := G.edist_le (r.takeUntil w hw)
  have h3 : deltaOfPath G p w ≤ (r.dropUntil w hw).length := by
    rw [deltaOfPath, edistSet_eq_iInf]
    exact (biInf_le (fun z => G.edist w z) hu).trans (G.edist_le (r.dropUntil w hw))
  have hlen : (r.takeUntil w hw).length + (r.dropUntil w hw).length = r.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have hle : estDist G (deltaOfPath G p) v CHat ≤ (k : ℕ∞) := by
    calc estDist G (deltaOfPath G p) v CHat
        ≤ G.edist v w + deltaOfPath G p w := h1
      _ ≤ ((r.takeUntil w hw).length : ℕ∞) + ((r.dropUntil w hw).length : ℕ∞) := add_le_add h2 h3
      _ = (r.length : ℕ∞) := by rw [← Nat.cast_add, hlen]
      _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hr
  exact not_lt_of_ge hle hest

end DisjointPathsDefs

/-! ### 2. Disproof of Unrepaired Lemma `th:disjoint-paths--sat-size-outside-P`
  (`main.tex:813–844`) -/

section Counterexample

private def ceAdjBool (a b : Fin 13) : Bool :=
  let pair (x y : Fin 13) : Bool :=
    (x == 0 && y == 1) || (x == 1 && y == 2) || (x == 2 && y == 3) || (x == 3 && y == 4) ||
    (x == 0 && y == 5) || (x == 5 && y == 2) || (x == 5 && y == 6) ||
    (x == 6 && y == 7) || (x == 6 && y == 8) || (x == 6 && y == 9) ||
    (x == 7 && y == 10) || (x == 10 && y == 1) ||
    (x == 8 && y == 11) || (x == 11 && y == 1) ||
    (x == 9 && y == 12) || (x == 12 && y == 3)
  pair a b || pair b a

private def ceGraph : SimpleGraph (Fin 13) where
  Adj a b := ceAdjBool a b = true
  symm := ⟨fun a b h => by revert a b; decide⟩
  loopless := ⟨fun a h => by revert a; decide⟩

private instance : DecidableRel ceGraph.Adj :=
    fun a b => inferInstanceAs (Decidable (ceAdjBool a b = true))

private lemma ceGraph_connected : ceGraph.Connected := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ v : Fin 13, ceGraph.Reachable 0 v := fun v => by
    have e01 : ceGraph.Adj 0 1 := by decide
    have e12 : ceGraph.Adj 1 2 := by decide
    have e23 : ceGraph.Adj 2 3 := by decide
    have e34 : ceGraph.Adj 3 4 := by decide
    have e05 : ceGraph.Adj 0 5 := by decide
    have e56 : ceGraph.Adj 5 6 := by decide
    have e67 : ceGraph.Adj 6 7 := by decide
    have e68 : ceGraph.Adj 6 8 := by decide
    have e69 : ceGraph.Adj 6 9 := by decide
    have e710 : ceGraph.Adj 7 10 := by decide
    have e811 : ceGraph.Adj 8 11 := by decide
    have e912 : ceGraph.Adj 9 12 := by decide
    fin_cases v
    · exact Reachable.rfl
    · exact e01.reachable
    · exact e01.reachable.trans e12.reachable
    · exact e01.reachable.trans (e12.reachable.trans e23.reachable)
    · exact e01.reachable.trans (e12.reachable.trans (e23.reachable.trans e34.reachable))
    · exact e05.reachable
    · exact e05.reachable.trans e56.reachable
    · exact e05.reachable.trans (e56.reachable.trans e67.reachable)
    · exact e05.reachable.trans (e56.reachable.trans e68.reachable)
    · exact e05.reachable.trans (e56.reachable.trans e69.reachable)
    · exact e05.reachable.trans (e56.reachable.trans (e67.reachable.trans e710.reachable))
    · exact e05.reachable.trans (e56.reachable.trans (e68.reachable.trans e811.reachable))
    · exact e05.reachable.trans (e56.reachable.trans (e69.reachable.trans e912.reachable))
  exact (h0 a).symm.trans (h0 b)

/-- Any `1`-Lipschitz potential `φ : Fin 13 → ℕ` on `ceGraph` lower-bounds `ceGraph.dist`. -/
private lemma ce_dist_ge_of_pot (φ : Fin 13 → ℕ)
    (hlip : ∀ x y : Fin 13, ceGraph.Adj x y → φ y ≤ φ x + 1) {a b : Fin 13} :
    φ b ≤ φ a + ceGraph.dist a b := by
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (ceGraph_connected a b)
  rw [← hq]
  clear hq
  induction q with
  | nil => simp
  | @cons x y z hxy q' ih =>
    have h1 := hlip x y hxy
    simp only [Walk.length_cons]
    omega

/-- **Disproof of literal Lemma `th:disjoint-paths--sat-size-outside-P` (`main.tex:813–844`)**:
there exists a connected 13-vertex graph `G`, a modulator `C` to disjoint paths, a shortest path
`p` of eccentricity `k = 2`, and a candidate segment `σ̄ ∈ S(π₁, π₂)` (`σ̄ ∉ P`) that satisfies
`3 > 2` vertices outside `P`. -/
theorem disjoint_paths_candidate_segment_sat_counterexample :
    ∃ (G : SimpleGraph (Fin 13)) (C : Set (Fin 13)) (s t : Fin 13) (p : G.Walk s t)
      (σ : Set (Fin 13)),
      G.Connected ∧ IsModulator IsDisjointPaths G C ∧
      IsShortestPath G p ∧ HasEccentricityLe G {x | x ∈ p.support} 2 ∧
      IsCandidateSegment G (cHat C s t) 0 2 σ ∧
      ∃ D : Finset (Fin 13), 2 < D.card ∧
        ∀ v ∈ D, v ∉ p.support ∧ segmentSatisfies G (cHat C s t) (deltaOfPath G p) 2 σ v := by
  let C : Set (Fin 13) := {0, 2, 4, 6}
  have e01 : ceGraph.Adj 0 1 := by decide
  have e12 : ceGraph.Adj 1 2 := by decide
  have e23 : ceGraph.Adj 2 3 := by decide
  have e34 : ceGraph.Adj 3 4 := by decide
  have e05 : ceGraph.Adj 0 5 := by decide
  have e52 : ceGraph.Adj 5 2 := by decide
  have e56 : ceGraph.Adj 5 6 := by decide
  have e67 : ceGraph.Adj 6 7 := by decide
  have e68 : ceGraph.Adj 6 8 := by decide
  have e69 : ceGraph.Adj 6 9 := by decide
  have e710 : ceGraph.Adj 7 10 := by decide
  have e101 : ceGraph.Adj 10 1 := by decide
  have e811 : ceGraph.Adj 8 11 := by decide
  have e111 : ceGraph.Adj 11 1 := by decide
  have e912 : ceGraph.Adj 9 12 := by decide
  have e123 : ceGraph.Adj 12 3 := by decide
  let p : ceGraph.Walk 0 4 := Walk.cons e01 (Walk.cons e12 (Walk.cons e23 (Walk.cons e34 Walk.nil)))
  let q : ceGraph.Walk 0 2 := Walk.cons e05 (Walk.cons e52 Walk.nil)
  -- `1`-Lipschitz distance potentials from `0`, `2`, `4`, and `P`:
  let φ0 : Fin 13 → ℕ := ![0, 1, 2, 3, 4, 1, 2, 3, 3, 3, 2, 2, 4]
  let φ2 : Fin 13 → ℕ := ![2, 1, 0, 1, 2, 1, 2, 3, 3, 3, 2, 2, 2]
  let φ4 : Fin 13 → ℕ := ![4, 3, 2, 1, 0, 3, 4, 5, 5, 3, 4, 4, 2]
  let φP : Fin 13 → ℕ := ![0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 1, 1, 1]
  have hlip0 : ∀ x y : Fin 13, ceGraph.Adj x y → φ0 y ≤ φ0 x + 1 := by decide
  have hlip2 : ∀ x y : Fin 13, ceGraph.Adj x y → φ2 y ≤ φ2 x + 1 := by decide
  have hlip4 : ∀ x y : Fin 13, ceGraph.Adj x y → φ4 y ≤ φ4 x + 1 := by decide
  have hlipP : ∀ x y : Fin 13, ceGraph.Adj x y → φP y ≤ φP x + 1 := by decide
  have hchat : cHat C 0 4 = C := by
    ext x; simp only [cHat, C, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, Or.inl⟩
    rintro (h | rfl | rfl) <;> simp_all
  refine ⟨ceGraph, C, 0, 4, p, {5}, ceGraph_connected, ?_, ?_, ?_, ?_,
    {7, 8, 9}, by decide, ?_⟩
  · -- `IsModulator IsDisjointPaths ceGraph C`: embed `ceGraph.induce Cᶜ` into a path on `Fin 9`!
    rw [isModulator_iff, isDisjointPaths_iff_finite]
    let Cfin : Finset (Fin 13) := {0, 2, 4, 6}
    have hCfin : ∀ x : Fin 13, x ∈ C ↔ x ∈ Cfin := fun x => by
      simp [C, Cfin]
    let ordFin : Fin 13 → ℕ := ![0, 2, 0, 8, 0, 5, 0, 0, 4, 6, 1, 3, 7]
    have hord_inj_aux : ∀ a b : Fin 13, a ∉ Cfin → b ∉ Cfin → ordFin a = ordFin b → a = b := by
      decide
    have hord_edge_aux : ∀ a b : Fin 13, a ∉ Cfin → b ∉ Cfin → ceGraph.Adj a b →
        ordFin a + 1 = ordFin b ∨ ordFin b + 1 = ordFin a := by
      decide
    have hord_inj : Function.Injective (fun x : ↥Cᶜ => ordFin x.1) := fun ⟨a, ha⟩ ⟨b, hb⟩ h =>
      Subtype.ext (hord_inj_aux a b (fun hm => ha ((hCfin a).mpr hm))
        (fun hm => hb ((hCfin b).mpr hm)) h)
    have hord_edge : ∀ x y : ↥Cᶜ, (ceGraph.induce Cᶜ).Adj x y →
        ordFin x.1 + 1 = ordFin y.1 ∨ ordFin y.1 + 1 = ordFin x.1 := fun ⟨a, ha⟩ ⟨b, hb⟩ h =>
      hord_edge_aux a b (fun hm => ha ((hCfin a).mpr hm)) (fun hm => hb ((hCfin b).mpr hm)) h
    refine ⟨?_, ?_⟩
    · -- Acyclicity: the maximum-`ord` vertex of any cycle would have two distinct neighbors
      -- with `ord = max - 1`, contradicting injectivity of `ord`!
      intro v c hc
      let ord : ↥Cᶜ → ℕ := fun x => ordFin x.1
      have hne : c.support.toFinset.Nonempty := ⟨v, by simp⟩
      obtain ⟨m, hm, hmax⟩ := c.support.toFinset.exists_max_image ord hne
      have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm
      let c' := c.rotate m hm_supp
      have hc' : c'.IsCycle := (Walk.isCycle_rotate hm_supp).mpr hc
      have hlen3 : 3 ≤ c'.length := hc'.three_le_length
      have h1 : (ceGraph.induce Cᶜ).Adj m (c'.getVert 1) := by
        simpa using c'.adj_getVert_succ (show 0 < c'.length by omega)
      have h2 : (ceGraph.induce Cᶜ).Adj m (c'.getVert (c'.length - 1)) := by
        have := c'.adj_getVert_succ (show c'.length - 1 < c'.length by omega)
        rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length] at this
        exact this.symm
      have hmem1 : c'.getVert 1 ∈ c.support :=
        (Walk.mem_support_rotate_iff c m hm_supp).mp (Walk.getVert_mem_support c' 1)
      have hmem2 : c'.getVert (c'.length - 1) ∈ c.support :=
        (Walk.mem_support_rotate_iff c m hm_supp).mp (Walk.getVert_mem_support c' (c'.length - 1))
      have hle1 : ord (c'.getVert 1) ≤ ord m := hmax _ (List.mem_toFinset.mpr hmem1)
      have hle2 : ord (c'.getVert (c'.length - 1)) ≤ ord m := hmax _ (List.mem_toFinset.mpr hmem2)
      have heq1 : ord (c'.getVert 1) + 1 = ord m :=
        (hord_edge _ _ h1).resolve_left (by dsimp only [ord] at hle1 ⊢; omega)
      have heq2 : ord (c'.getVert (c'.length - 1)) + 1 = ord m :=
        (hord_edge _ _ h2).resolve_left (by dsimp only [ord] at hle2 ⊢; omega)
      have hv_eq : c'.getVert 1 = c'.getVert (c'.length - 1) :=
        hord_inj (by dsimp only [ord] at heq1 heq2 ⊢; omega)
      have htail_nd : c'.support.tail.Nodup := hc'.support_nodup
      have hg1 : c'.getVert 1 =
          c'.support.tail[0]'(by rw [List.length_tail, Walk.length_support]; omega) := by
        rw [Walk.getVert_eq_support_getElem c' (show 1 ≤ c'.length by omega), List.getElem_tail]
      have hg2 : c'.getVert (c'.length - 1) =
          c'.support.tail[c'.length - 2]'(by
            rw [List.length_tail, Walk.length_support]; omega) := by
        rw [Walk.getVert_eq_support_getElem c' (show c'.length - 1 ≤ c'.length by omega),
          List.getElem_tail]
        congr 1; omega
      rw [hg1, hg2] at hv_eq
      have := (List.Nodup.getElem_inj_iff htail_nd).mp hv_eq
      omega
    · intro ⟨a, ha⟩
      have hdeg : ((ceGraph.induce Cᶜ).neighborFinset ⟨a, ha⟩).card ≤ 2 := by
        have hle : ((ceGraph.induce Cᶜ).neighborFinset ⟨a, ha⟩).card ≤
            ((Finset.univ.filter fun b : Fin 13 => ceAdjBool a b = true ∧ b ∉ C)).card := by
          refine Finset.card_le_card_of_injOn Subtype.val (fun b hb => ?_)
            (fun _ _ _ _ h => Subtype.ext h)
          have hadj := (mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp hb)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, b.2⟩)
        have hdeg_aux : ∀ a : Fin 13, a ∉ Cfin →
            (Finset.univ.filter fun b : Fin 13 => ceAdjBool a b = true ∧ b ∉ Cfin).card ≤ 2 := by
          decide
        exact hle.trans ((Finset.card_le_card fun b hb => by
            simpa [hCfin] using hb).trans (hdeg_aux a (fun hm => ha ((hCfin a).mpr hm))))
      rwa [card_neighborFinset_eq_degree] at hdeg
  · -- `IsShortestPath ceGraph p`: `p.length = 4 = ceGraph.dist 0 4`!
    rw [isShortestPath_iff]
    have hle : ceGraph.dist 0 4 ≤ 4 := ceGraph.dist_le p
    have hge : 4 ≤ ceGraph.dist 0 4 := by
      have := ce_dist_ge_of_pot φ0 hlip0 (a := 0) (b := 4); simp [φ0] at this; omega
    simp only [p, Walk.length_cons, Walk.length_nil]; omega
  · -- `HasEccentricityLe ceGraph {x | x ∈ p.support} 2`:
    rw [hasEccentricityLe_iff]; intro x
    fin_cases x
    · exact ⟨0, by simp [p], by simp⟩
    · exact ⟨1, by simp [p], by simp⟩
    · exact ⟨2, by simp [p], by simp⟩
    · exact ⟨3, by simp [p], by simp⟩
    · exact ⟨4, by simp [p], by simp⟩
    · exact ⟨0, by simp [p],
        ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl e05.symm)).trans (by norm_num)⟩
    · exact ⟨0, by simp [p],
      by simpa using ceGraph.edist_le (Walk.cons e56.symm (Walk.cons e05.symm Walk.nil))⟩
    · exact ⟨1, by simp [p],
      by simpa using ceGraph.edist_le (Walk.cons e710 (Walk.cons e101 Walk.nil))⟩
    · exact ⟨1, by simp [p],
      by simpa using ceGraph.edist_le (Walk.cons e811 (Walk.cons e111 Walk.nil))⟩
    · exact ⟨3, by simp [p],
      by simpa using ceGraph.edist_le (Walk.cons e912 (Walk.cons e123 Walk.nil))⟩
    · exact ⟨1, by simp [p],
        ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl e101)).trans (by norm_num)⟩
    · exact ⟨1, by simp [p],
        ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl e111)).trans (by norm_num)⟩
    · exact ⟨3, by simp [p],
        ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl e123)).trans (by norm_num)⟩
  · -- `IsCandidateSegment ceGraph (cHat C 0 4) 0 2 {5}`:
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [isShortestPath_iff]
      have hle : ceGraph.dist 0 2 ≤ 2 := ceGraph.dist_le q
      have hge : 2 ≤ ceGraph.dist 0 2 := by
        have := ce_dist_ge_of_pot φ0 hlip0 (a := 0) (b := 2); simp [φ0] at this; omega
      simp only [q, Walk.length_cons, Walk.length_nil]; omega
    · intro w hw h0 h2
      simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (h0 rfl).elim
      · rw [hchat]; simp [C]
      · exact (h2 rfl).elim
    · ext w
      simp only [q, Set.mem_singleton_iff, Set.mem_ofPred_eq, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl; decide
      · rintro ⟨rfl | rfl | rfl, h0, h2⟩ <;> simp_all
  · -- Every `v ∈ {7, 8, 9}` is outside `p.support` and satisfied by `{5}`!
    intro v hv
    have hv789 : v = 7 ∨ v = 8 ∨ v = 9 := by simpa using hv
    refine ⟨?_, ?_, ?_⟩
    · rcases hv789 with rfl | rfl | rfl <;> simp [p]
    · have h5 : ceGraph.edist v 5 ≤ 2 := by
        rcases hv789 with rfl | rfl | rfl
        · simpa using ceGraph.edist_le (Walk.cons e67.symm (Walk.cons e56.symm Walk.nil))
        · simpa using ceGraph.edist_le (Walk.cons e68.symm (Walk.cons e56.symm Walk.nil))
        · simpa using ceGraph.edist_le (Walk.cons e69.symm (Walk.cons e56.symm Walk.nil))
      rw [edistSet_eq_iInf]
      exact (biInf_le (fun z => ceGraph.edist v z) (Set.mem_singleton (5 : Fin 13))).trans h5
    · -- Show `(2 : ℕ∞) < estDist ceGraph (deltaOfPath ceGraph p) v (cHat C 0 4)`:
      rw [hchat]
      have hge3 : ∀ x ∈ C, (3 : ℕ∞) ≤ ceGraph.edist v x + deltaOfPath ceGraph p x := by
        intro x hx
        have hxC : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by simpa [C] using hx
        rcases hxC with rfl | rfl | rfl | rfl
        · have hd : 3 ≤ ceGraph.dist 0 v := by
            have := ce_dist_ge_of_pot φ0 hlip0 (a := 0) (b := v)
            rcases hv789 with rfl | rfl | rfl <;> simp [φ0] at this <;> omega
          rw [← SimpleGraph.Reachable.coe_dist_eq_edist (ceGraph_connected v 0),
            SimpleGraph.dist_comm]
          exact le_trans (Nat.cast_le.mpr hd) le_self_add
        · have hd : 3 ≤ ceGraph.dist 2 v := by
            have := ce_dist_ge_of_pot φ2 hlip2 (a := 2) (b := v)
            rcases hv789 with rfl | rfl | rfl <;> simp [φ2] at this <;> omega
          rw [← SimpleGraph.Reachable.coe_dist_eq_edist (ceGraph_connected v 2),
            SimpleGraph.dist_comm]
          exact le_trans (Nat.cast_le.mpr hd) le_self_add
        · have hd : 3 ≤ ceGraph.dist 4 v := by
            have := ce_dist_ge_of_pot φ4 hlip4 (a := 4) (b := v)
            rcases hv789 with rfl | rfl | rfl <;> simp [φ4] at this <;> omega
          rw [← SimpleGraph.Reachable.coe_dist_eq_edist (ceGraph_connected v 4),
            SimpleGraph.dist_comm]
          exact le_trans (Nat.cast_le.mpr hd) le_self_add
        · have hv6 : 1 ≤ ceGraph.dist v 6 := by
            have hne : v ≠ 6 := by rcases hv789 with rfl | rfl | rfl <;> decide
            exact dist_pos_of_reachable_ne (ceGraph_connected v 6) hne
          have h6P : (2 : ℕ∞) ≤ deltaOfPath ceGraph p 6 := by
            rw [deltaOfPath, edistSet_eq_iInf]
            refine le_iInf fun y => le_iInf fun hy => ?_
            have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by simpa [p] using hy
            have hd : 2 ≤ ceGraph.dist y 6 := by
              have := ce_dist_ge_of_pot φP hlipP (a := y) (b := 6)
              rcases hy' with rfl | rfl | rfl | rfl | rfl <;> simp [φP] at this <;> omega
            rw [← SimpleGraph.Reachable.coe_dist_eq_edist (ceGraph_connected 6 y),
              SimpleGraph.dist_comm]
            exact Nat.cast_le.mpr hd
          rw [← SimpleGraph.Reachable.coe_dist_eq_edist (ceGraph_connected v 6)]
          calc (3 : ℕ∞) = (1 : ℕ∞) + (2 : ℕ∞) := by norm_num
            _ ≤ (ceGraph.dist v 6 : ℕ∞) + deltaOfPath ceGraph p 6 :=
              add_le_add (Nat.cast_le.mpr hv6) h6P
      have hle_est : (3 : ℕ∞) ≤ estDist ceGraph (deltaOfPath ceGraph p) v C :=
        le_iInf fun x => le_iInf fun hx => hge3 x hx
      exact lt_of_lt_of_le (by norm_num) hle_est

end Counterexample

/-! ### 3. Degree-`≤ 2` Acyclic Graph Helpers and Repaired Structural Lemmas -/

section StructuralLemmas

variable {V : Type*}

/-- In any graph `H` with maximum degree at most `2`, starting from `x` with forbidden neighbor
`prev`, a simple path of fixed length `d` has a unique endpoint. -/
private lemma unique_end_of_deg_le_two [Fintype V] {H : SimpleGraph V}
    (hdeg : ∀ x : V, have := Classical.decRel H.Adj; H.degree x ≤ 2) :
    ∀ (d : ℕ) (x prev v₁ v₂ : V) (p₁ : H.Walk x v₁) (p₂ : H.Walk x v₂),
      H.Adj prev x → p₁.IsPath → p₂.IsPath →
      p₁.length = d → p₂.length = d →
      prev ∉ p₁.support → prev ∉ p₂.support → v₁ = v₂ := by
  classical
  intro d; induction d with
  | zero =>
    intro x prev v₁ v₂ p₁ p₂ _ _ _ h1 h2 _ _
    cases p₁ with
    | nil => cases p₂ with | nil => rfl | cons _ _ => simp at h2
    | cons _ _ => simp at h1
  | succ d ih =>
    intro x prev v₁ v₂ p₁ p₂ hpx hp₁ hp₂ h1 h2 hnp₁ hnp₂
    cases p₁ with
    | nil => simp at h1
    | @cons _ y₁ _ hxy₁ q₁ =>
      cases p₂ with
      | nil => simp at h2
      | @cons _ y₂ _ hxy₂ q₂ =>
        have hy₁_ne : y₁ ≠ prev := fun h => hnp₁ (by
          rw [Walk.support_cons, List.mem_cons]; exact Or.inr (h ▸ Walk.start_mem_support q₁))
        have hy₂_ne : y₂ ≠ prev := fun h => hnp₂ (by
          rw [Walk.support_cons, List.mem_cons]; exact Or.inr (h ▸ Walk.start_mem_support q₂))
        have hy_eq : y₁ = y₂ := by
          by_contra hne
          have hsub : ({prev, y₁, y₂} : Finset V) ⊆ H.neighborFinset x := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_neighborFinset]
            rcases hz with rfl | rfl | rfl
            · exact hpx.symm
            · exact hxy₁
            · exact hxy₂
          have hcard : ({prev, y₁, y₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hy₁_ne.symm, hy₂_ne.symm]),
              Finset.card_pair hne]
          have h3 : 3 ≤ H.degree x := by
            rw [← card_neighborFinset_eq_degree, ← hcard]; exact Finset.card_le_card hsub
          have := hdeg x; omega
        subst hy_eq
        have hq1 : q₁.IsPath := Walk.IsPath.of_cons hp₁
        have hq2 : q₂.IsPath := Walk.IsPath.of_cons hp₂
        have hx1 : x ∉ q₁.support := (List.nodup_cons.mp hp₁.support_nodup).1
        have hx2 : x ∉ q₂.support := (List.nodup_cons.mp hp₂.support_nodup).1
        exact ih y₁ x v₁ v₂ q₁ q₂ hxy₁ hq1 hq2 (by simpa using h1) (by simpa using h2) hx1 hx2

/-- **Lemma `th:disjoint-paths--distance-to-mesp` (`main.tex:855–868`)**:
for a shortest path `p` with `ecc_G(P) ≤ k` and a modulator `C` to disjoint paths, if `v : V`
satisfies `d_G^{δ^P}(v, Ĉ^P) ≥ k + 1` and `u ∈ P` is a nearest vertex to `v` on `P`, then either
`u = v`, or `d_G(u, v) = k` and `d_G(u, Ĉ^P) = 1`. -/
theorem disjoint_paths_distance_to_mesp [Finite V]
    {G : SimpleGraph V} {C : Set V}
    (hC : IsModulator IsDisjointPaths G C) {s t : V} {p : G.Walk s t}
    (hp : IsShortestPath G p) {k : ℕ} (hecc : HasEccentricityLe G {x | x ∈ p.support} k)
    {v u : V} (hu : u ∈ p.support)
    (hmin : G.edist v u = edistSet G v {x | x ∈ p.support})
    (hest : (k + 1 : ℕ∞) ≤ estDist G (deltaOfPath G p) v (cHat C s t)) :
    u = v ∨
      (G.dist u v = k ∧ edistSet G u (cHat C s t) = 1 ∧
        estDist G (deltaOfPath G p) v (cHat C s t) = (k + 1 : ℕ∞)) := by
  classical
  have := Fintype.ofFinite V
  by_cases huv : u = v
  · exact Or.inl huv
  · right
    have hlt : (k : ℕ∞) < estDist G (deltaOfPath G p) v (cHat C s t) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hest
    obtain ⟨x, hx, hdx⟩ := hasEccentricityLe_iff.mp hecc v
    have hle_k : G.edist v u ≤ k := hmin.trans_le (by
      rw [edistSet_eq_iInf]; exact (biInf_le (fun z => G.edist v z) hx).trans hdx)
    have hreach : G.Reachable v u :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hle_k)
    obtain ⟨r, hr_len⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
    have hr_le : r.length ≤ k := by
      have := (SimpleGraph.Reachable.coe_dist_eq_edist hreach).symm
      rw [this, ← hr_len] at hle_k; exact Nat.cast_le.mp hle_k
    have hr_avoid : ∀ w ∈ r.support, w ∉ cHat C s t := walk_to_path_avoids_cHat hu r hr_le hlt
    have hu_not_cHat : u ∉ cHat C s t := hr_avoid u (Walk.end_mem_support r)
    have hu_ne_s : u ≠ s := fun h => hu_not_cHat (Or.inr (Or.inl h))
    have hu_ne_t : u ≠ t := fun h => hu_not_cHat (Or.inr (Or.inr h))
    let htake := p.takeUntil u hu
    let hdrop := p.dropUntil u hu
    cases htr : htake.reverse with
    | nil =>
      exact (hu_ne_s (walk_eq_of_length_zero (by rw [← Walk.length_reverse, htr]; rfl)).symm).elim
    | @cons _ a _ hua _ =>
      cases hdr : hdrop with
      | nil => exact (hu_ne_t (walk_eq_of_length_zero (p := hdrop) (by rw [hdr]; rfl))).elim
      | @cons _ b _ hub _ =>
        have ha_in : a ∈ p.support := Walk.support_takeUntil_subset_support p hu
          (by have : a ∈ htake.reverse.support := by rw [htr]; simp
              simpa [Walk.support_reverse] using this)
        have hb_in : b ∈ p.support :=
          Walk.support_dropUntil_subset_support p hu (show b ∈ hdrop.support by rw [hdr]; simp)
        have hab : a ≠ b := by
          intro heq; subst heq
          have hnd := hp.isPath.support_nodup
          have hsp := congrArg Walk.support (Walk.take_spec p hu)
          rw [Walk.support_append] at hsp; rw [← hsp] at hnd
          exact (List.nodup_append.mp hnd).2.2 a
            (by have : a ∈ htake.reverse.support := by rw [htr]; simp
                simpa [Walk.support_reverse] using this)
            a (show a ∈ hdrop.support.tail by rw [hdr]; simp) rfl
        cases hrr : r.reverse with
        | nil =>
          exact (huv (walk_eq_of_length_zero (by rw [← Walk.length_reverse, hrr]; rfl))).elim
        | @cons _ c _ huc r_tail =>
          have hc_supp : c ∈ r.support := by
            have : c ∈ r.reverse.support := by rw [hrr]; simp
            simpa [Walk.support_reverse] using this
          have hc_not_cHat : c ∉ cHat C s t := hr_avoid c hc_supp
          have hc_not_p : c ∉ p.support := by
            intro hcP
            have hd_c : G.edist v c ≤ ((r.length - 1 : ℕ) : ℕ∞) := by
              have hlen_t : r_tail.length + 1 = r.length := by
                have := Walk.length_reverse r; rw [hrr] at this; simpa using this
              have : G.edist v c ≤ (r_tail.reverse.length : ℕ∞) := G.edist_le r_tail.reverse
              rw [Walk.length_reverse] at this
              exact this.trans (Nat.cast_le.mpr (by omega))
            have hle_u : G.edist v u ≤ G.edist v c := by
              rw [hmin, edistSet_eq_iInf]; exact biInf_le (fun z => G.edist v z) hcP
            have hu_eq : G.edist v u = (r.length : ℕ∞) := by
              rw [← SimpleGraph.Reachable.coe_dist_eq_edist hreach, hr_len]
            have hpos_r : 1 ≤ r.length := by
              have := Walk.length_reverse r; rw [hrr] at this; simp at this; omega
            have hlt_c : G.edist v c < G.edist v u := by
              rw [hu_eq]; exact lt_of_le_of_lt hd_c (Nat.cast_lt.mpr (by omega))
            exact not_lt_of_ge hle_u hlt_c
          have hca : c ≠ a := fun h => hc_not_p (h ▸ ha_in)
          have hcb : c ≠ b := fun h => hc_not_p (h ▸ hb_in)
          have hab_C : a ∈ cHat C s t ∨ b ∈ cHat C s t := by
            by_contra hnone; push Not at hnone
            have hdeg := (isDisjointPaths_iff_finite.mp (isModulator_iff.mp hC)).2
              ⟨u, fun h => hu_not_cHat (Or.inl h)⟩
            have hsub : ({⟨a, fun h => hnone.1 (Or.inl h)⟩, ⟨b, fun h => hnone.2 (Or.inl h)⟩,
                ⟨c, fun h => hc_not_cHat (Or.inl h)⟩} : Finset ↥Cᶜ) ⊆
                (G.induce Cᶜ).neighborFinset ⟨u, fun h => hu_not_cHat (Or.inl h)⟩ := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [mem_neighborFinset]
              rcases hz with rfl | rfl | rfl <;> assumption
            have hcard3 : ({⟨a, fun h => hnone.1 (Or.inl h)⟩, ⟨b, fun h => hnone.2 (Or.inl h)⟩,
                ⟨c, fun h => hc_not_cHat (Or.inl h)⟩} : Finset ↥Cᶜ).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hab, hca.symm]),
                Finset.card_pair (by simp [Subtype.ext_iff, hcb.symm])]
            have h3 : 3 ≤ (G.induce Cᶜ).degree ⟨u, fun h => hu_not_cHat (Or.inl h)⟩ := by
              rw [← card_neighborFinset_eq_degree, ← hcard3]; exact Finset.card_le_card hsub
            omega
          have hu_cHat_le1 : edistSet G u (cHat C s t) ≤ 1 := by
            rw [edistSet_eq_iInf]
            rcases hab_C with haC | hbC
            · exact (biInf_le (fun z => G.edist u z) haC).trans
                (by simpa using G.edist_le (Walk.cons hua Walk.nil))
            · exact (biInf_le (fun z => G.edist u z) hbC).trans
                (by simpa using G.edist_le (Walk.cons hub Walk.nil))
          have hu_cHat_eq1 : edistSet G u (cHat C s t) = 1 := by
            rw [edistSet_eq_iInf] at hu_cHat_le1 ⊢
            refine le_antisymm hu_cHat_le1 (le_iInf fun z => le_iInf fun hz => ?_)
            have hne : u ≠ z := fun h => hu_not_cHat (h ▸ hz)
            by_cases hrz : G.Reachable u z
            · rw [← SimpleGraph.Reachable.coe_dist_eq_edist hrz]
              exact Nat.cast_le.mpr (dist_pos_of_reachable_ne hrz hne)
            · rw [SimpleGraph.edist_eq_top_of_not_reachable hrz]; exact le_top
          have hest_le : estDist G (deltaOfPath G p) v (cHat C s t) ≤ G.edist v u + 1 := by
            rcases hab_C with haC | hbC
            · have hda : deltaOfPath G p a = 0 := by
                rw [deltaOfPath, edistSet_eq_iInf]
                have hm : a ∈ {x | x ∈ p.support} := ha_in
                exact le_antisymm (by simpa using biInf_le (fun z => G.edist a z) hm) zero_le
              calc estDist G (deltaOfPath G p) v (cHat C s t)
                  ≤ G.edist v a + deltaOfPath G p a := estDist_le_of_mem haC
                _ = G.edist v a := by rw [hda, add_zero]
                _ ≤ G.edist v u + G.edist u a := G.edist_triangle
                _ ≤ G.edist v u + 1 :=
                  add_le_add le_rfl (by simpa using G.edist_le (Walk.cons hua Walk.nil))
            · have hdb : deltaOfPath G p b = 0 := by
                rw [deltaOfPath, edistSet_eq_iInf]
                have hm : b ∈ {x | x ∈ p.support} := hb_in
                exact le_antisymm (by simpa using biInf_le (fun z => G.edist b z) hm) zero_le
              calc estDist G (deltaOfPath G p) v (cHat C s t)
                  ≤ G.edist v b + deltaOfPath G p b := estDist_le_of_mem hbC
                _ = G.edist v b := by rw [hdb, add_zero]
                _ ≤ G.edist v u + G.edist u b := G.edist_triangle
                _ ≤ G.edist v u + 1 :=
                  add_le_add le_rfl (by simpa using G.edist_le (Walk.cons hub Walk.nil))
          have hvu_ge : (k : ℕ∞) ≤ G.edist v u := by
            have h1 : (k : ℕ∞) + 1 ≤ G.edist v u + 1 :=
              (by exact_mod_cast hest : (k : ℕ∞) + 1 ≤ _).trans hest_le
            rw [← SimpleGraph.Reachable.coe_dist_eq_edist hreach] at h1 ⊢
            exact_mod_cast (by
              have : k + 1 ≤ G.dist v u + 1 := by exact_mod_cast h1
              omega : k ≤ G.dist v u)
          have hvu_eq : G.dist u v = k := by
            rw [SimpleGraph.dist_comm]
            have h1 : G.dist v u ≤ k := by
              rw [← SimpleGraph.Reachable.coe_dist_eq_edist hreach] at hle_k; exact_mod_cast hle_k
            have h2 : k ≤ G.dist v u := by
              rw [← SimpleGraph.Reachable.coe_dist_eq_edist hreach] at hvu_ge; exact_mod_cast hvu_ge
            omega
          have hest_eq : estDist G (deltaOfPath G p) v (cHat C s t) = (k + 1 : ℕ∞) := by
            refine le_antisymm ?_ hest
            calc estDist G (deltaOfPath G p) v (cHat C s t)
                ≤ G.edist v u + 1 := hest_le
              _ ≤ (k : ℕ∞) + 1 := add_le_add hle_k le_rfl
              _ = (k + 1 : ℕ∞) := by norm_cast
          exact ⟨hvu_eq, hu_cHat_eq1, hest_eq⟩

/-- **Sharp Repair of Lemma `th:disjoint-paths--sat-size-outside-P` (`main.tex:813–844`)**:
for any *true* segment `σ` of a shortest path `p` (with `ecc_G(P) ≤ k` and modulator `C` to
disjoint paths), the set `D = {v ∈ V \ P | σ satisfies v}` has cardinality at most `2`. -/
theorem disjoint_paths_true_segment_sat_le_two [Fintype V]
    {G : SimpleGraph V} {C : Set V}
    (hC : IsModulator IsDisjointPaths G C) {s t : V} {p : G.Walk s t}
    (hp : IsShortestPath G p) {k : ℕ} (hecc : HasEccentricityLe G {x | x ∈ p.support} k)
    {a b : V} (q : G.Walk a b) (hq_path : q.IsPath)
    (hq_sub : ∀ w ∈ q.support, w ∈ p.support)
    (hq_int : ∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ cHat C s t) :
    (@Finset.filter V (fun v : V =>
      v ∉ p.support ∧
      segmentSatisfies G (cHat C s t) (deltaOfPath G p) k
        {w | w ∈ q.support ∧ w ≠ a ∧ w ≠ b} v) (Classical.decPred _) Finset.univ).card ≤ 2 := by
  classical
  let σ : Set V := {w | w ∈ q.support ∧ w ≠ a ∧ w ≠ b}
  let D : Finset V := Finset.univ.filter fun v : V =>
    v ∉ p.support ∧ segmentSatisfies G (cHat C s t) (deltaOfPath G p) k σ v
  suffices hD : D.card ≤ 2 by
    have hEq : (@Finset.filter V (fun v : V =>
        v ∉ p.support ∧
        segmentSatisfies G (cHat C s t) (deltaOfPath G p) k
          {w | w ∈ q.support ∧ w ≠ a ∧ w ≠ b} v) (Classical.decPred _) Finset.univ).card =
        D.card := by
      congr 1; ext v; simp [D, σ]
    exact hEq.trans_le hD
  by_cases hσ_empty : ∀ w, w ∉ σ
  · have hD0 : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
      obtain ⟨_, hd, _⟩ := (Finset.mem_filter.mp hv).2
      have htop : edistSet G v σ = ⊤ := by
        rw [show σ = ∅ from Set.eq_empty_iff_forall_notMem.mpr hσ_empty, edistSet_empty]
      rw [htop] at hd; exact absurd (top_le_iff.mp hd) (ENat.natCast_ne_top k)
    simp [hD0]
  push Not at hσ_empty
  obtain ⟨w₀, hw₀⟩ := hσ_empty
  have hq_len2 : 2 ≤ q.length := by
    cases hq0 : q with
    | nil =>
      dsimp only [σ] at hw₀; rw [hq0] at hw₀; simp at hw₀
    | @cons _ x _ hax q' =>
      cases q' with
      | nil =>
        dsimp only [σ] at hw₀; rw [hq0] at hw₀
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false, Set.mem_ofPred_eq] at hw₀
        rcases hw₀ with ⟨rfl | rfl, h1, h2⟩ <;> contradiction
      | cons _ _ => simp
  cases hq0 : q with
  | nil => simp [hq0] at hq_len2
  | @cons _ a₁ _ haa1 q1 =>
    cases hq1r : q1.reverse with
    | nil =>
      have hlen1 : q1.length = 0 := by
        have := Walk.length_reverse q1; rw [hq1r] at this; exact this.symm
      simp [hq0, hlen1] at hq_len2
    | @cons _ b₁ _ hbb1 q_int_rev =>
      let q_int : G.Walk a₁ b₁ := q_int_rev.reverse
      have hq_int_supp : ∀ w, w ∈ q_int.support ↔ w ∈ σ := fun w => by
        have hq1_eq : q1 = q_int.append (Walk.cons hbb1.symm Walk.nil) := by
          have := congrArg Walk.reverse hq1r
          simpa [q_int, Walk.reverse_cons] using this
        have hnd := hq_path.support_nodup
        rw [hq0, hq1_eq, Walk.support_cons, Walk.support_append] at hnd
        simp only [σ, hq0, hq1_eq, Walk.support_cons, Walk.support_append, Walk.support_nil,
          List.tail_cons, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        change _ ↔ (_ ∧ _ ∧ _)
        constructor
        · intro hw
          refine ⟨Or.inr (Or.inl hw), ?_, ?_⟩
          · intro heq; subst heq
            exact (List.nodup_cons.mp hnd).1 (List.mem_append_left _ hw)
          · intro heq; subst heq
            have hnd2 := (List.nodup_cons.mp hnd).2
            have hdisj := (List.nodup_append.mp hnd2).2.2
            exact hdisj w hw w (List.mem_singleton_self w) rfl
        · rintro ⟨rfl | hw | rfl, ha, hb⟩
          · exact (ha rfl).elim
          · exact hw
          · exact (hb rfl).elim
      have hq_int_C : ∀ w ∈ q_int.support, w ∉ C := fun w hw =>
        let h := (hq_int_supp w).mp hw; hq_int w h.1 h.2.1 h.2.2 |> fun hn => fun hC' =>
            hn (Or.inl hC')
      have hq_int_path : q_int.IsPath := by
        have hq1_eq : q1 = q_int.append (Walk.cons hbb1.symm Walk.nil) := by
          have := congrArg Walk.reverse hq1r
          simpa [q_int, Walk.reverse_cons] using this
        have hp1 := Walk.IsPath.of_cons (hq0 ▸ hq_path)
        rw [hq1_eq] at hp1
        exact Walk.IsPath.of_append_left hp1
      let H := G.induce Cᶜ
      have hH_deg : ∀ x : ↥Cᶜ, H.degree x ≤ 2 :=
        (isDisjointPaths_iff_finite.mp (isModulator_iff.mp hC)).2
      let outPairs : Finset (↥Cᶜ × ↥Cᶜ) :=
        Finset.univ.filter fun pr => pr.1.1 ∈ q_int.support ∧ pr.2.1 ∉ q_int.support ∧
          H.Adj pr.1 pr.2
      have hout_le : outPairs.card ≤ 2 := by
        by_cases ha1b1 : a₁ = b₁
        · subst ha1b1
          have hsub : outPairs.image Prod.snd ⊆ H.neighborFinset ⟨a₁,
            hq_int_C a₁ (Walk.start_mem_support _)⟩ := by
            intro e he
            obtain ⟨⟨u, e'⟩, hmem, rfl⟩ := Finset.mem_image.mp he
            obtain ⟨hu, _, hadj⟩ := (Finset.mem_filter.mp hmem).2
            have hqnil : q_int = Walk.nil := by
              cases hq : q_int with
              | nil => rfl
              | cons _ _ =>
                have hnd := hq_int_path.support_nodup; rw [hq] at hnd
                exact ((List.nodup_cons.mp hnd).1 (Walk.end_mem_support _)).elim
            have hua1 : u = ⟨a₁, hq_int_C a₁ (Walk.start_mem_support _)⟩ := by
              apply Subtype.ext; rw [hqnil] at hu; simpa using hu
            rw [mem_neighborFinset]; exact hua1 ▸ hadj
          have hinj : Set.InjOn Prod.snd (outPairs : Set (↥Cᶜ × ↥Cᶜ)) := by
            intro ⟨u₁, e₁⟩ h1 ⟨u₂, e₂⟩ h2 heq
            dsimp only at heq; subst heq
            have hqnil : q_int = Walk.nil := by
              cases hq : q_int with
              | nil => rfl
              | cons _ _ =>
                have hnd := hq_int_path.support_nodup; rw [hq] at hnd
                exact ((List.nodup_cons.mp hnd).1 (Walk.end_mem_support _)).elim
            have hu1 : u₁.1 = a₁ := by
              have := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.1
              rw [hqnil] at this; simpa using this
            have hu2 : u₂.1 = a₁ := by
              have := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.1
              rw [hqnil] at this; simpa using this
            exact Prod.ext (Subtype.ext (hu1.trans hu2.symm)) rfl
          calc outPairs.card = (outPairs.image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj).symm
            _ ≤ (H.neighborFinset ⟨a₁, hq_int_C a₁ (Walk.start_mem_support _)⟩).card :=
              Finset.card_le_card hsub
            _ = H.degree ⟨a₁, hq_int_C a₁ (Walk.start_mem_support _)⟩ :=
              card_neighborFinset_eq_degree _ _
            _ ≤ 2 := hH_deg _
        · let S_a := outPairs.filter fun pr => pr.1.1 = a₁
          let S_b := outPairs.filter fun pr => pr.1.1 = b₁
          have hcov : outPairs ⊆ S_a ∪ S_b := by
            intro ⟨u, e⟩ hmem
            obtain ⟨hu, he, hadj⟩ := (Finset.mem_filter.mp hmem).2
            rw [Finset.mem_union]
            by_cases hua : u.1 = a₁
            · exact Or.inl (Finset.mem_filter.mpr ⟨hmem, hua⟩)
            · by_cases hub : u.1 = b₁
              · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hub⟩)
              · exfalso
                let htk := q_int.takeUntil u.1 hu
                let hdr := q_int.dropUntil u.1 hu
                cases htr : htk.reverse with
                | nil =>
                  exact hua (walk_eq_of_length_zero (by rw [← Walk.length_reverse, htr]; rfl)).symm
                | @cons _ x _ hux _ =>
                  cases hdp : hdr with
                  | nil => exact hub (walk_eq_of_length_zero (p := hdr) (by rw [hdp]; rfl))
                  | @cons _ y _ huy _ =>
                    have hx_in : x ∈ q_int.support := Walk.support_takeUntil_subset_support q_int hu
                      (by have : x ∈ htk.reverse.support := by rw [htr]; simp
                          simpa [Walk.support_reverse] using this)
                    have hy_in : y ∈ q_int.support := Walk.support_dropUntil_subset_support q_int hu
                      (show y ∈ hdr.support by rw [hdp]; simp)
                    have hxy : x ≠ y := by
                      intro heq; subst heq
                      have hnd := hq_int_path.support_nodup
                      have hsp := congrArg Walk.support (Walk.take_spec q_int hu)
                      rw [Walk.support_append] at hsp; rw [← hsp] at hnd
                      exact (List.nodup_append.mp hnd).2.2 x
                        (by have : x ∈ htk.reverse.support := by rw [htr]; simp
                            simpa [Walk.support_reverse] using this)
                        x (show x ∈ hdr.support.tail by rw [hdp]; simp) rfl
                    have hex : e.1 ≠ x := fun h => he (h ▸ hx_in)
                    have hey : e.1 ≠ y := fun h => he (h ▸ hy_in)
                    have hsub : ({⟨x, hq_int_C x hx_in⟩, ⟨y, hq_int_C y hy_in⟩, e} : Finset ↥Cᶜ) ⊆
                        H.neighborFinset u := fun z hz => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rw [mem_neighborFinset]
                      rcases hz with rfl | rfl | rfl <;> assumption
                    have hc3 : ({⟨x, hq_int_C x hx_in⟩, ⟨y, hq_int_C y hy_in⟩,
                      e} : Finset ↥Cᶜ).card = 3 := by
                      rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hxy, hex.symm]),
                        Finset.card_pair (by simp [Subtype.ext_iff, hey.symm])]
                    have h3 : 3 ≤ H.degree u := by
                      rw [← card_neighborFinset_eq_degree, ← hc3]; exact Finset.card_le_card hsub
                    have := hH_deg u; omega
          have hSa_le1 : S_a.card ≤ 1 := by
            cases hqi : q_int with
            | nil => exact (ha1b1 rfl).elim
            | @cons _ x _ hax _ =>
              have hx_in : x ∈ q_int.support := by simp [hqi]
              let a_sub : ↥Cᶜ := ⟨a₁, hq_int_C a₁ (Walk.start_mem_support _)⟩
              let x_sub : ↥Cᶜ := ⟨x, hq_int_C x hx_in⟩
              have hsub : insert x_sub (S_a.image Prod.snd) ⊆ H.neighborFinset a_sub :=
                fun z hz => by
                rw [mem_neighborFinset]
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hax
                · obtain ⟨⟨u, e⟩, hm, rfl⟩ := Finset.mem_image.mp hz'
                  obtain ⟨hmo, hua⟩ := Finset.mem_filter.mp hm
                  have hu_eq : u = a_sub := Subtype.ext hua
                  exact hu_eq ▸ (Finset.mem_filter.mp hmo).2.2.2
              have hx_not : x_sub ∉ S_a.image Prod.snd := fun hm => by
                obtain ⟨⟨u, e⟩, hm', heq⟩ := Finset.mem_image.mp hm
                have he_not := (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).2.2.1
                exact he_not (by rw [heq]; exact hx_in)
              have hinj : Set.InjOn Prod.snd (S_a : Set (↥Cᶜ × ↥Cᶜ)) := by
                intro ⟨u₁, e₁⟩ h1 ⟨u₂, e₂⟩ h2 heq
                dsimp only at heq; subst heq
                exact Prod.ext (Subtype.ext ((Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.trans
                  (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.symm)) rfl
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hx_not, Finset.card_image_of_injOn hinj,
                card_neighborFinset_eq_degree] at hc
              have := hH_deg a_sub; omega
          have hSb_le1 : S_b.card ≤ 1 := by
            cases hqi : q_int.reverse with
            | nil =>
              exact (ha1b1
                (walk_eq_of_length_zero (by rw [← Walk.length_reverse, hqi]; rfl)).symm).elim
            | @cons _ y _ hby _ =>
              have hy_in : y ∈ q_int.support := by
                have : y ∈ q_int.reverse.support := by rw [hqi]; simp
                simpa [Walk.support_reverse] using this
              let b_sub : ↥Cᶜ := ⟨b₁, hq_int_C b₁ (Walk.end_mem_support _)⟩
              let y_sub : ↥Cᶜ := ⟨y, hq_int_C y hy_in⟩
              have hsub : insert y_sub (S_b.image Prod.snd) ⊆ H.neighborFinset b_sub :=
                fun z hz => by
                rw [mem_neighborFinset]
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hby
                · obtain ⟨⟨u, e⟩, hm, rfl⟩ := Finset.mem_image.mp hz'
                  obtain ⟨hmo, hub⟩ := Finset.mem_filter.mp hm
                  have hu_eq : u = b_sub := Subtype.ext hub
                  exact hu_eq ▸ (Finset.mem_filter.mp hmo).2.2.2
              have hy_not : y_sub ∉ S_b.image Prod.snd := fun hm => by
                obtain ⟨⟨u, e⟩, hm', heq⟩ := Finset.mem_image.mp hm
                have he_not := (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).2.2.1
                exact he_not (by rw [heq]; exact hy_in)
              have hinj : Set.InjOn Prod.snd (S_b : Set (↥Cᶜ × ↥Cᶜ)) := by
                intro ⟨u₁, e₁⟩ h1 ⟨u₂, e₂⟩ h2 heq
                dsimp only at heq; subst heq
                exact Prod.ext (Subtype.ext ((Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.trans
                  (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.symm)) rfl
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hy_not, Finset.card_image_of_injOn hinj,
                card_neighborFinset_eq_degree] at hc
              have := hH_deg b_sub; omega
          exact (Finset.card_le_card hcov).trans ((Finset.card_union_le S_a S_b).trans (by omega))
      -- Now show `D.card ≤ outPairs.card` by assigning to each `v ∈ D` a pair `(u, e) ∈ outPairs`
      -- reached by a shortest path of length `k` from `v` to `q_int`!
      have hpair_of_D : ∀ (v : V) (hvD : v ∈ D), ∃ pr ∈ outPairs, ∃ r : H.Walk pr.2 ⟨v, by
          obtain ⟨hvP, _, hlt⟩ := (Finset.mem_filter.mp hvD).2
          intro hC'; exact not_lt_of_ge (by
            have h0 : G.edist v v = 0 := by simp
            exact (estDist_le_of_mem (Or.inl hC')).trans (by
              rw [h0, zero_add, deltaOfPath, edistSet_eq_iInf]
              obtain ⟨x, hx, hdx⟩ := hasEccentricityLe_iff.mp hecc v
              exact (biInf_le (fun z => G.edist v z) hx).trans hdx)) hlt⟩,
          r.IsPath ∧ r.length = k - 1 ∧ pr.1 ∉ r.support := by
        intro v hvD
        obtain ⟨hvP, hd_sig, hlt⟩ := (Finset.mem_filter.mp hvD).2
        have hσ_fin : (q_int.support.toFinset).Nonempty := ⟨a₁, by simp⟩
        obtain ⟨u, hu_fin, hu_min⟩ :=
          q_int.support.toFinset.exists_min_image (fun z => G.edist v z) hσ_fin
        have hu_qi : u ∈ q_int.support := List.mem_toFinset.mp hu_fin
        have hu_σ : u ∈ σ := (hq_int_supp u).mp hu_qi
        have hdu_eq : G.edist v u = edistSet G v σ := by
          rw [edistSet_eq_iInf]
          exact le_antisymm (le_iInf fun z => le_iInf fun hz =>
              hu_min z (List.mem_toFinset.mpr ((hq_int_supp z).mpr hz)))
            (biInf_le (fun z => G.edist v z) hu_σ)
        have hdu_le : G.edist v u ≤ k := hdu_eq.trans_le hd_sig
        have hreach : G.Reachable v u :=
          SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hdu_le)
        obtain ⟨r, hr_len⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
        have hr_le : r.length ≤ k := by
          have := (SimpleGraph.Reachable.coe_dist_eq_edist hreach).symm
          rw [this, ← hr_len] at hdu_le; exact Nat.cast_le.mp hdu_le
        have huP : u ∈ p.support := hq_sub u hu_σ.1
        have hr_avoid : ∀ w ∈ r.support, w ∉ cHat C s t := walk_to_path_avoids_cHat huP r hr_le hlt
        have hdu_eq_k : r.length = k := by
          obtain ⟨u₀, hu₀_fin, hu₀_min⟩ :=
            p.support.toFinset.exists_min_image (fun z => G.edist v z) ⟨s, by simp⟩
          have hu₀_P : u₀ ∈ p.support := List.mem_toFinset.mp hu₀_fin
          have hdu₀ : G.edist v u₀ = edistSet G v {x | x ∈ p.support} := by
            rw [edistSet_eq_iInf]
            exact le_antisymm
              (le_iInf fun z => le_iInf fun hz => hu₀_min z (List.mem_toFinset.mpr hz))
              (biInf_le (fun z => G.edist v z) hu₀_P)
          have hest_ge : (k + 1 : ℕ∞) ≤ estDist G (deltaOfPath G p) v (cHat C s t) := by
            cases he : estDist G (deltaOfPath G p) v (cHat C s t) with
            | top => exact le_top
            | coe m =>
              rw [he] at hlt
              have : k < m := Nat.cast_lt.mp hlt
              exact_mod_cast (by omega : k + 1 ≤ m)
          rcases disjoint_paths_distance_to_mesp hC hp hecc hu₀_P hdu₀ hest_ge with rfl | ⟨hd_eq, _⟩
          · exact (hvP hu₀_P).elim
          · have hge_u0 : G.edist v u₀ ≤ G.edist v u := by
              rw [hdu₀, edistSet_eq_iInf]; exact biInf_le (fun z => G.edist v z) huP
            have h1 : k ≤ r.length := by
              rw [← SimpleGraph.Reachable.coe_dist_eq_edist hreach, ← hr_len,
                ← SimpleGraph.Reachable.coe_dist_eq_edist (by
                  have hle : G.edist v u₀ ≤ k := hdu₀.trans_le (by
                    obtain ⟨x, hx, hdx⟩ := hasEccentricityLe_iff.mp hecc v
                    rw [edistSet_eq_iInf]; exact (biInf_le (fun z => G.edist v z) hx).trans hdx)
                  exact SimpleGraph.edist_ne_top_iff_reachable.mp
                    (ne_top_of_le_ne_top (by simp) hle)),
                SimpleGraph.dist_comm, hd_eq] at hge_u0
              exact_mod_cast hge_u0
            omega
        have hk_pos : 1 ≤ k := by
          by_contra hk0; have : k = 0 := by omega
          subst this; have : r.length = 0 := hdu_eq_k
          cases r with
          | nil => exact hvP huP
          | cons _ _ => simp at this
        have hr_path : r.IsPath := (isShortestPath_iff.mpr hr_len).isPath
        cases hrr : r.reverse with
        | nil =>
          have := Walk.length_reverse r; rw [hrr] at this; simp at this; omega
        | @cons _ e _ hue r_tail =>
          have he_supp : e ∈ r.support := by
            have : e ∈ r.reverse.support := by rw [hrr]; simp
            simpa [Walk.support_reverse] using this
          have he_not_qi : e ∉ q_int.support := by
            intro heqi
            have htail_len : r_tail.length = k - 1 := by
              have := Walk.length_reverse r; rw [hrr] at this; simp at this; omega
            have hde : G.edist v e ≤ (r_tail.length : ℕ∞) := by
              have := G.edist_le r_tail.reverse; rwa [Walk.length_reverse] at this
            have hle_u : G.edist v u ≤ G.edist v e := by
              rw [hdu_eq, edistSet_eq_iInf]
              exact biInf_le (fun z => G.edist v z) ((hq_int_supp e).mp heqi)
            rw [← SimpleGraph.Reachable.coe_dist_eq_edist hreach, ← hr_len, hdu_eq_k] at hle_u
            have : k ≤ r_tail.length := Nat.cast_le.mp (hle_u.trans hde)
            omega
          have hr_tail_path : r_tail.IsPath := Walk.IsPath.of_cons (hrr ▸ hr_path.reverse)
          have hu_not_tail : u ∉ r_tail.support := by
            have hnd := hr_path.reverse.support_nodup
            rw [hrr, Walk.support_cons] at hnd
            exact (List.nodup_cons.mp hnd).1
          have htail_C : ∀ w ∈ r_tail.support, w ∉ C := fun w hw => by
            have hw_r : w ∈ r.support := by
              have : w ∈ r.reverse.support := by rw [hrr]; exact List.mem_cons_of_mem _ hw
              simpa [Walk.support_reverse] using this
            exact fun hC' => hr_avoid w hw_r (Or.inl hC')
          have hv_C : v ∉ C := fun hC' => hr_avoid v (Walk.start_mem_support r) (Or.inl hC')
          let rH : H.Walk ⟨e, htail_C e (Walk.start_mem_support _)⟩ ⟨v, hv_C⟩ :=
            r_tail.induce Cᶜ (fun w hw => htail_C w hw)
          have hrH_path : rH.IsPath := by
            rw [Walk.isPath_def]
            have hmap : rH.support.map Subtype.val = r_tail.support := by simp [rH]
            exact List.Nodup.of_map Subtype.val (hmap ▸ hr_tail_path.support_nodup)
          have hrH_len : rH.length = k - 1 := by
            have := Walk.length_reverse r; rw [hrr] at this; simp [rH] at this ⊢; omega
          have hu_not_rH : (⟨u,
            fun hC' => hr_avoid u (Walk.end_mem_support r) (Or.inl hC')⟩ : ↥Cᶜ) ∉ rH.support := by
            intro hm
            have : u ∈ rH.support.map Subtype.val := List.mem_map_of_mem (f := Subtype.val) hm
            exact hu_not_tail (by simpa [rH] using this)
          refine ⟨(⟨u, fun hC' => hr_avoid u (Walk.end_mem_support r) (Or.inl hC')⟩,
            ⟨e, htail_C e (Walk.start_mem_support _)⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_qi, he_not_qi, hue⟩,
            rH, hrH_path, hrH_len, hu_not_rH⟩
      -- Choose `f : V → ↥Cᶜ × ↥Cᶜ` for `v ∈ D` and prove `f` is injective on `D`!
      let f : V → ↥Cᶜ × ↥Cᶜ := fun v =>
        if h : v ∈ D then (hpair_of_D v h).choose else (⟨a₁,
          hq_int_C a₁ (Walk.start_mem_support _)⟩, ⟨a₁, hq_int_C a₁ (Walk.start_mem_support _)⟩)
      have hf_mem : ∀ v ∈ D, f v ∈ outPairs := fun v hv => by
        simp only [f, dite_eq_left hv]; exact (hpair_of_D v hv).choose_spec.1
      have hf_inj : Set.InjOn f (D : Set V) := by
        intro v₁ hv₁ v₂ hv₂ heq
        have hv₁D : v₁ ∈ D := Finset.mem_coe.mp hv₁
        have hv₂D : v₂ ∈ D := Finset.mem_coe.mp hv₂
        simp only [f, dite_eq_left hv₁D, dite_eq_left hv₂D] at heq
        set pr := (hpair_of_D v₁ hv₁D).choose
        obtain ⟨hpr_mem, r₁, hr₁_p, hr₁_l, hr₁_nu⟩ := (hpair_of_D v₁ hv₁D).choose_spec
        obtain ⟨_, r₂, hr₂_p, hr₂_l, hr₂_nu⟩ := (hpair_of_D v₂ hv₂D).choose_spec
        have hpr_adj : H.Adj pr.1 pr.2 := (Finset.mem_filter.mp hpr_mem).2.2.2
        let r₂' : H.Walk pr.2 ⟨v₂, _⟩ := r₂.copy (congrArg Prod.snd heq.symm) rfl
        have hr₂'_p : r₂'.IsPath := by simpa [r₂'] using hr₂_p
        have hr₂'_l : r₂'.length = k - 1 := by simp [r₂', hr₂_l]
        have hr₂'_nu : pr.1 ∉ r₂'.support := by
          rw [Walk.support_copy, congrArg Prod.fst heq]; exact hr₂_nu
        have hv₁_eq : (⟨v₁, _⟩ : ↥Cᶜ) = (⟨v₂, _⟩ : ↥Cᶜ) :=
          unique_end_of_deg_le_two hH_deg (k - 1) pr.2 pr.1 _ _ r₁ r₂' hpr_adj hr₁_p
            hr₂'_p hr₁_l hr₂'_l hr₁_nu hr₂'_nu
        exact congrArg Subtype.val hv₁_eq
      exact (Finset.card_le_card_of_injOn f (fun v hv =>
          Finset.mem_coe.mpr (hf_mem v (Finset.mem_coe.mp hv))) hf_inj).trans hout_le

/-- **Corollary `th:disjoint-paths--u-size` (`main.tex:846–850`)**:
for a shortest path `p` with `ecc_G(P) ≤ k` and a modulator `C` to disjoint paths, given the
consecutive letter sequence `π = [π₁, ..., π_m]` of `L^P = P ∩ Ĉ^P` along `p` (with `1 ≤ m`),
the set `U = {v ∈ V \ P | d_G^{δ^P}(v, Ĉ^P) > k}` has cardinality at most `2 * (m - 1)`. -/
theorem disjoint_paths_u_size_le [Fintype V]
    {G : SimpleGraph V} {C : Set V}
    (hC : IsModulator IsDisjointPaths G C) {s t : V} {p : G.Walk s t}
    (hp : IsShortestPath G p) {k : ℕ} (hecc : HasEccentricityLe G {x | x ∈ p.support} k)
    {π : List V} (hπ_sub : π.Sublist p.support)
    (hπ_mem : ∀ x, x ∈ π ↔ x ∈ p.support ∧ x ∈ cHat C s t) :
    (@Finset.filter V (fun v : V =>
      v ∉ p.support ∧ (k : ℕ∞) < estDist G (deltaOfPath G p) v (cHat C s t))
      (Classical.decPred _) Finset.univ).card ≤
      2 * (π.length - 1) := by
  classical
  have hidx_eq : ∀ {l : List V} {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by rintro _ _ _ _ _ rfl; rfl
  have hπ_nd : π.Nodup := hp.isPath.support_nodup.sublist hπ_sub
  have hs_π : s ∈ π := (hπ_mem s).mpr ⟨Walk.start_mem_support p, Or.inr (Or.inl rfl)⟩
  have ht_π : t ∈ π := (hπ_mem t).mpr ⟨Walk.end_mem_support p, Or.inr (Or.inr rfl)⟩
  let segOf : Fin (π.length - 1) → Set V := fun i =>
    let a := π[i.1]'(by omega)
    let b := π[i.1 + 1]'(by omega)
    let ha : a ∈ p.support := ((hπ_mem a).mp (List.getElem_mem _)).1
    let hb : b ∈ p.support := ((hπ_mem b).mp (List.getElem_mem _)).1
    let q := (p.dropUntil a ha).takeUntil b (by
      have hpw := (hp.support_pairwise_dist_lt G).sublist hπ_sub
      have hlt : G.dist s a < G.dist s b :=
        (List.pairwise_iff_getElem.mp hpw) i.1 (i.1 + 1) (by omega) (by omega) (by omega)
      by_contra hnb
      have hsp := congrArg Walk.support (Walk.take_spec p ha)
      rw [Walk.support_append] at hsp
      have hb_take : b ∈ (p.takeUntil a ha).support := by
        rw [← hsp, List.mem_append] at hb
        exact hb.resolve_right (fun h => hnb (List.mem_of_mem_tail h))
      have hd_le : G.dist s b ≤ G.dist s a := by
        have hlen_t := isShortestPath_iff.mp (hp.takeUntil ha)
        have hlen_b := isShortestPath_iff.mp ((hp.takeUntil ha).takeUntil hb_take)
        have h2 := Walk.length_takeUntil_le_length (p.takeUntil a ha) hb_take
        omega
      omega)
    {w | w ∈ q.support ∧ w ≠ a ∧ w ≠ b}
  have hcover_P : ∀ u ∈ p.support, u ∉ cHat C s t → ∃ i : Fin (π.length - 1), u ∈ segOf i := by
    intro u hu huC
    have hidx_ex : ∃ j : Fin π.length, G.dist s (π[j.1]) < G.dist s u := by
      have hs_idx : 0 < π.length := List.length_pos_of_mem hs_π
      have h0 : π[0] = s := by
        have hpw := (hp.support_pairwise_dist_lt G).sublist hπ_sub
        have hs0 : G.dist s s = 0 := by simp
        by_contra hne
        have h0_mem : 0 < π.idxOf s := by
          have hlt_s := List.idxOf_lt_length_of_mem hs_π
          by_contra h; have h0i : π.idxOf s = 0 := by omega
          have hge : π[π.idxOf s]'hlt_s = s := List.getElem_idxOf hlt_s
          exact hne ((hidx_eq hs_idx hlt_s h0i.symm).trans hge)
        have hlt := (List.pairwise_iff_getElem.mp hpw) 0 (π.idxOf s) (by omega)
          (List.idxOf_lt_length_of_mem hs_π) h0_mem
        rw [List.getElem_idxOf, hs0] at hlt; omega
      have hsu : 0 < G.dist s u :=
        dist_pos_of_reachable_ne (p.takeUntil u hu).reachable
          (fun h => huC (Or.inr (Or.inl h.symm)))
      exact ⟨⟨0, hs_idx⟩, by simpa [h0] using hsu⟩
    let S_lt := Finset.univ.filter fun j : Fin π.length => G.dist s (π[j.1]) < G.dist s u
    have hS_ne : S_lt.Nonempty := let ⟨j, hj⟩ :=
      hidx_ex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨j, hj_mem, hj_max⟩ := S_lt.exists_max_image (fun x : Fin π.length => x.1) hS_ne
    have hlt_j : G.dist s (π[j.1]) < G.dist s u := (Finset.mem_filter.mp hj_mem).2
    have hpw := (hp.support_pairwise_dist_lt G).sublist hπ_sub
    have hlast_t : π[π.length - 1]'(by have := List.length_pos_of_mem hs_π; omega) = t := by
      by_contra hne
      have hlt_idx : π.idxOf t < π.length - 1 := by
        have hlt1 := List.idxOf_lt_length_of_mem ht_π
        by_contra hge; have heq : π.idxOf t = π.length - 1 := by omega
        exact hne ((hidx_eq _ hlt1 heq.symm).trans (List.getElem_idxOf hlt1))
      have hlt := (List.pairwise_iff_getElem.mp hpw) (π.idxOf t) (π.length - 1)
        (List.idxOf_lt_length_of_mem ht_π) (by omega) hlt_idx
      rw [List.getElem_idxOf] at hlt
      have hle : G.dist s (π[π.length - 1]) ≤ G.dist s t := by
        have hmem := ((hπ_mem _).mp (List.getElem_mem (by omega : π.length - 1 < π.length))).1
        have := Walk.length_takeUntil_le_length p hmem
        rw [isShortestPath_iff.mp (hp.takeUntil hmem), isShortestPath_iff.mp hp] at this; exact this
      omega
    have hj_lt_last : j.1 < π.length - 1 := by
      by_contra hge
      have hjeq : j.1 = π.length - 1 := by omega
      have hdu_le : G.dist s u ≤ G.dist s t := by
        have := Walk.length_takeUntil_le_length p hu
        rw [isShortestPath_iff.mp (hp.takeUntil hu), isShortestPath_iff.mp hp] at this; exact this
      have hjt : π[j.1] = t := (hidx_eq _ _ hjeq).trans hlast_t
      rw [hjt] at hlt_j; omega
    let i : Fin (π.length - 1) := ⟨j.1, hj_lt_last⟩
    have hgt_next : G.dist s u < G.dist s (π[i.1 + 1]'(by omega)) := by
      have hne_u : π[i.1 + 1]'(by omega) ≠ u :=
        fun h => huC (h ▸ ((hπ_mem _).mp (List.getElem_mem _)).2)
      have hnot_lt : ¬(G.dist s (π[i.1 + 1]'(by omega)) < G.dist s u) := fun hlt => by
        have hle := hj_max ⟨i.1 + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        dsimp only [i] at hle; omega
      have hne_d : G.dist s (π[i.1 + 1]'(by omega)) ≠ G.dist s u := fun h =>
        hne_u (eq_of_mem_support_shortest_of_dist_eq hp (((hπ_mem _).mp
          (List.getElem_mem _)).1) hu h)
      omega
    refine ⟨i, ?_⟩
    set a := π[i.1]'(by omega)
    set b := π[i.1 + 1]'(by omega)
    have ha : a ∈ p.support := ((hπ_mem a).mp (List.getElem_mem _)).1
    have hb : b ∈ p.support := ((hπ_mem b).mp (List.getElem_mem _)).1
    have hu_drop : u ∈ (p.dropUntil a ha).support := by
      by_contra hnd_u
      have hsp := congrArg Walk.support (Walk.take_spec p ha)
      rw [Walk.support_append] at hsp
      have hu_tk : u ∈ (p.takeUntil a ha).support := by
        rw [← hsp, List.mem_append] at hu
        exact hu.resolve_right (fun h => hnd_u (List.mem_of_mem_tail h))
      have := Walk.length_takeUntil_le_length (p.takeUntil a ha) hu_tk
      rw [isShortestPath_iff.mp ((hp.takeUntil ha).takeUntil hu_tk),
        isShortestPath_iff.mp (hp.takeUntil ha)] at this
      omega
    have hb_drop : b ∈ (p.dropUntil a ha).support := by
      by_contra hnd_b
      have hsp := congrArg Walk.support (Walk.take_spec p ha)
      rw [Walk.support_append] at hsp
      have hb_tk : b ∈ (p.takeUntil a ha).support := by
        rw [← hsp, List.mem_append] at hb
        exact hb.resolve_right (fun h => hnd_b (List.mem_of_mem_tail h))
      have := Walk.length_takeUntil_le_length (p.takeUntil a ha) hb_tk
      rw [isShortestPath_iff.mp ((hp.takeUntil ha).takeUntil hb_tk),
        isShortestPath_iff.mp (hp.takeUntil ha)] at this
      omega
    have hu_seg : u ∈ ((p.dropUntil a ha).takeUntil b hb_drop).support := by
      by_contra hnu_seg
      have hsp := congrArg Walk.support (Walk.take_spec (p.dropUntil a ha) hb_drop)
      rw [Walk.support_append] at hsp
      have hu_after : u ∈ ((p.dropUntil a ha).dropUntil b hb_drop).support := by
        rw [← hsp, List.mem_append] at hu_drop
        exact List.mem_of_mem_tail (hu_drop.resolve_left hnu_seg)
      have hlen_p : (p.takeUntil a ha).length + ((p.dropUntil a ha).takeUntil b hb_drop).length +
          ((p.dropUntil a ha).dropUntil b hb_drop).length = p.length := by
        have h1 := congrArg Walk.length (Walk.take_spec p ha)
        have h2 := congrArg Walk.length (Walk.take_spec (p.dropUntil a ha) hb_drop)
        simp only [Walk.length_append] at h1 h2; omega
      have hb_le : G.dist s b ≤
          (p.takeUntil a ha).length + ((p.dropUntil a ha).takeUntil b hb_drop).length := by
        have h := G.dist_le ((p.takeUntil a ha).append ((p.dropUntil a ha).takeUntil b hb_drop))
        rwa [Walk.length_append] at h
      have hdu_ge : (p.takeUntil a ha).length + ((p.dropUntil a ha).takeUntil b hb_drop).length ≤
          G.dist s u := by
        have hrest : G.dist u t ≤ ((p.dropUntil a ha).dropUntil b hb_drop).length := by
          have := G.dist_le (((p.dropUntil a ha).dropUntil b hb_drop).dropUntil u hu_after)
          exact this.trans (Walk.length_dropUntil_le_length _ _)
        have htri := SimpleGraph.Reachable.dist_triangle_left (p.takeUntil u hu).reachable t
        rw [isShortestPath_iff.mp hp] at hlen_p
        omega
      omega
    exact ⟨hu_seg, fun h => huC (h ▸ ((hπ_mem a).mp (List.getElem_mem _)).2),
      fun h => huC (h ▸ ((hπ_mem b).mp (List.getElem_mem _)).2)⟩
  let U := Finset.univ.filter fun v : V =>
    v ∉ p.support ∧ (k : ℕ∞) < estDist G (deltaOfPath G p) v (cHat C s t)
  let D_i (i : Fin (π.length - 1)) : Finset V := Finset.univ.filter fun v : V =>
    v ∉ p.support ∧ segmentSatisfies G (cHat C s t) (deltaOfPath G p) k (segOf i) v
  have hU_sub : U ⊆ Finset.univ.biUnion D_i := by
    intro v hv
    obtain ⟨hvP, hlt⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨u, hu_fin, hu_min⟩ :=
      p.support.toFinset.exists_min_image (fun z => G.edist v z) ⟨s, by simp⟩
    have huP : u ∈ p.support := List.mem_toFinset.mp hu_fin
    have hdu : G.edist v u = edistSet G v {x | x ∈ p.support} := by
      rw [edistSet_eq_iInf]
      exact le_antisymm (le_iInf fun z => le_iInf fun hz => hu_min z (List.mem_toFinset.mpr hz))
        (biInf_le (fun z => G.edist v z) huP)
    have hdu_le : G.edist v u ≤ k := hdu.trans_le (by
      obtain ⟨x, hx, hdx⟩ := hasEccentricityLe_iff.mp hecc v
      rw [edistSet_eq_iInf]; exact (biInf_le (fun z => G.edist v z) hx).trans hdx)
    have hu_notC : u ∉ cHat C s t := by
      intro huC
      have h0 : deltaOfPath G p u = 0 := by
        rw [deltaOfPath, edistSet_eq_iInf]
        have hm : u ∈ {x | x ∈ p.support} := huP
        exact le_antisymm (by simpa using biInf_le (fun z => G.edist u z) hm) zero_le
      have : estDist G (deltaOfPath G p) v (cHat C s t) ≤ k := by
        calc estDist G (deltaOfPath G p) v (cHat C s t)
            ≤ G.edist v u + deltaOfPath G p u := estDist_le_of_mem huC
          _ = G.edist v u := by rw [h0, add_zero]
          _ ≤ k := hdu_le
      exact not_lt_of_ge this hlt
    obtain ⟨i, hui⟩ := hcover_P u huP hu_notC
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, hvP, ?_, hlt⟩⟩
    rw [edistSet_eq_iInf]
    exact (biInf_le (fun z => G.edist v z) hui).trans hdu_le
  have hDi_le2 : ∀ i : Fin (π.length - 1), (D_i i).card ≤ 2 := fun i => by
    set a := π[i.1]'(by omega)
    set b := π[i.1 + 1]'(by omega)
    have ha : a ∈ p.support := ((hπ_mem a).mp (List.getElem_mem _)).1
    have hb : b ∈ p.support := ((hπ_mem b).mp (List.getElem_mem _)).1
    have hb_drop : b ∈ (p.dropUntil a ha).support := by
      have hpw := (hp.support_pairwise_dist_lt G).sublist hπ_sub
      have hlt := (List.pairwise_iff_getElem.mp hpw) i.1 (i.1 + 1) (by omega) (by omega) (by omega)
      change G.dist s a < G.dist s b at hlt
      by_contra hnb
      have hsp := congrArg Walk.support (Walk.take_spec p ha)
      rw [Walk.support_append] at hsp
      have hb_tk : b ∈ (p.takeUntil a ha).support := by
        rw [← hsp, List.mem_append] at hb
        exact hb.resolve_right (fun h => hnb (List.mem_of_mem_tail h))
      have := Walk.length_takeUntil_le_length (p.takeUntil a ha) hb_tk
      rw [isShortestPath_iff.mp ((hp.takeUntil ha).takeUntil hb_tk),
        isShortestPath_iff.mp (hp.takeUntil ha)] at this
      omega
    let q := (p.dropUntil a ha).takeUntil b hb_drop
    have hq_path : q.IsPath := (hp.isPath.dropUntil ha).takeUntil hb_drop
    have hq_sub : ∀ w ∈ q.support, w ∈ p.support := fun w hw =>
      Walk.support_dropUntil_subset_support p ha
        (Walk.support_takeUntil_subset_support _ hb_drop hw)
    have hq_int : ∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ cHat C s t := by
      intro w hw hwa hwb hwC
      have hw_π : w ∈ π := (hπ_mem w).mpr ⟨hq_sub w hw, hwC⟩
      have hpw := (hp.support_pairwise_dist_lt G).sublist hπ_sub
      have hdp : (p.dropUntil a ha).support.Sublist p.support := by
        have hsp := congrArg Walk.support (Walk.take_spec p ha)
        rw [← hsp, Walk.support_append, walk_support_eq_cons (p.dropUntil a ha),
          ← List.singleton_append]
        exact (List.singleton_sublist.mpr (Walk.end_mem_support _)).append (List.Sublist.refl _)
      have hqd : q.support.Sublist (p.dropUntil a ha).support := by
        have hsp2 := congrArg Walk.support (Walk.take_spec (p.dropUntil a ha) hb_drop)
        rw [← hsp2, Walk.support_append]; exact List.sublist_append_left _ _
      have hdw_a : G.dist s a < G.dist s w := by
        have hqw : [a, w].Sublist q.support := by
          rw [walk_support_eq_cons q]
          exact List.Sublist.cons_cons a (List.singleton_sublist.mpr (by
            rw [walk_support_eq_cons q] at hw; exact (List.mem_cons.mp hw).resolve_left hwa))
        have h2 := hp.dist_add_dist_of_sublist_pair (hqw.trans (hqd.trans hdp))
        have hpos : 0 < G.dist a w := dist_pos_of_reachable_ne (q.takeUntil w hw).reachable hwa.symm
        omega
      have hdw_b : G.dist s w < G.dist s b := by
        have hqw : [w, b].Sublist q.support := by
          have hsp3 := congrArg Walk.support (Walk.take_spec q hw)
          have h1 : [w].Sublist (q.takeUntil w hw).support :=
            List.singleton_sublist.mpr (Walk.end_mem_support _)
          have h2 : [b].Sublist (q.dropUntil w hw).support.tail := List.singleton_sublist.mpr (by
            have hm := Walk.end_mem_support (q.dropUntil w hw)
            rw [walk_support_eq_cons] at hm; exact (List.mem_cons.mp hm).resolve_left hwb.symm)
          rw [← hsp3, Walk.support_append]; simpa using h1.append h2
        have h2 := hp.dist_add_dist_of_sublist_pair (hqw.trans (hqd.trans hdp))
        have hpos : 0 < G.dist w b := dist_pos_of_reachable_ne (q.dropUntil w hw).reachable hwb
        omega
      have hidx := List.idxOf_lt_length_of_mem hw_π
      have hgw : π[π.idxOf w] = w := List.getElem_idxOf hidx
      have hlt1 : i.1 < π.idxOf w := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hwa (by rw [← hgw]; exact hidx_eq hidx _ heq)
        · have := (List.pairwise_iff_getElem.mp hpw) (π.idxOf w) i.1 hidx (by omega) hlt
          rw [hgw] at this; exact absurd this (not_lt.mpr (le_of_lt hdw_a))
      have hlt2 : π.idxOf w < i.1 + 1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hwb (by rw [← hgw]; exact hidx_eq hidx _ heq.symm)
        · have := (List.pairwise_iff_getElem.mp hpw) (i.1 + 1) (π.idxOf w) (by omega) hidx hlt
          rw [hgw] at this; exact absurd this (not_lt.mpr (le_of_lt hdw_b))
      omega
    simpa [D_i, segOf, a, b, ha, hb, q] using
      disjoint_paths_true_segment_sat_le_two hC hp hecc q hq_path hq_sub hq_int
  have hU_eq : (@Finset.filter V (fun v : V =>
      v ∉ p.support ∧ (k : ℕ∞) < estDist G (deltaOfPath G p) v (cHat C s t))
      (Classical.decPred _) Finset.univ).card = U.card := by
    congr 1; ext v; simp [U]
  rw [hU_eq]
  calc U.card ≤ (Finset.univ.biUnion D_i).card := Finset.card_le_card hU_sub
    _ ≤ ∑ i : Fin (π.length - 1), (D_i i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (π.length - 1), 2 := Finset.sum_le_sum fun i _ => hDi_le2 i
    _ = 2 * (π.length - 1) := by simp [mul_comm]


end StructuralLemmas

end Papers.arxiv_2008_07898
