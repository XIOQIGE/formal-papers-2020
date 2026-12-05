module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09152.Dijkstra
public import Papers.arxiv_2005_09152.LPAndKKT
public import Papers.arxiv_2005_09152.TwoTreesLars

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LARS Two-Tree Inductive State, Residuals, and Step 0 (Section 5)

This module defines the pre-connection inductive invariant `TwoTreeInv` and post-connection
invariant `PostConnInv`, closed-form joining denominators `tsFrontDen` and `bridgeDen`, edge
joining values `twoTreesJoinVal`, aggregate joining threshold `twoTreesNextJoin`, vertex residual
potential `twoTreesRes`, and the Step 0 (`A = ∅`, `λ ≥ λ₁`) analysis for Dong, Taghvaei, and
Georgiou (*Lasso formulation of the shortest path problem*, `arXiv:2005.09152v1`, Section 5) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.TwoTreeInv`, `PostConnInv`: pre-connection and post-connection
  inductive two-tree invariants.
* `Papers.arxiv_2005_09152.tsFrontDen`, `bridgeDen`, `twoTreesJoinVal`, `twoTreesNextJoin`:
  closed-form pre-connection denominators and edge joining times.
* `Papers.arxiv_2005_09152.twoTreesRes`: vertex residual `r_v(λ)` for two disjoint trees.
* `Papers.arxiv_2005_09152.stepZeroFirstBreak`, `stepZero_isLassoKKT`,
  `stepZero_unique_of_gt`, `stepZero_twoTreeInv`: Step 0 (`A = ∅`) optimality, uniqueness for
  `λ > λ₁`, and lifting of `{s}, {t}` into strict `TwoTreeInv`.
* `Papers.arxiv_2005_09152.tsFrontDen_pos`, `ttFrontDen_pos`, `bridgeDen_pos`,
  `twoTreesJoinVal_lt_lamMax`, `twoTreesNextJoin_pos`, `twoTreesNextJoin_lt_lamMax`: positivity
  and strict upper bounds below `lamMax`.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

section StepStates

variable {V : Type*}

/-- Pre-connection inductive state for two disjoint shortest-path trees `(Ts, As)` rooted at `s`
and `(Tt, At)` rooted at `t`, with strict inactive-edge correlation slack below `lamMax > 0`. -/
structure TwoTreeInv [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ) (s t : V)
    (Ts Tt : Finset V) (As At : Finset G.edgeSet) (lamMax : ℝ) : Prop where
  /-- `(Ts, As)` is a shortest-path tree rooted at `s`. -/
  hsSPT : IsShortestPathTree G w s Ts As
  /-- `(Tt, At)` is a shortest-path tree rooted at `t`. -/
  htSPT : IsShortestPathTree G w t Tt At
  /-- `Ts` and `Tt` are vertex-disjoint. -/
  hdisj : Disjoint Ts Tt
  /-- Upper breakpoint `lamMax` is strictly positive. -/
  hlam_pos : 0 < lamMax
  /-- Every vertex in `Ts` is at least as close to `s` as every vertex outside `Ts ∪ Tt`. -/
  hpref_s : ∀ a ∈ Ts, ∀ z ∉ Ts ∪ Tt, G.weightedDist w s a ≤ G.weightedDist w s z
  /-- Every vertex in `Tt` is at least as close to `t` as every vertex outside `Ts ∪ Tt`. -/
  hpref_t : ∀ b ∈ Tt, ∀ z ∉ Ts ∪ Tt, G.weightedDist w t b ≤ G.weightedDist w t z
  /-- Nonnegativity bound keeping every coefficient in `As` nonnegative up to `lamMax`. -/
  hbound_s : ∀ a ∈ Ts,
    lamMax * ((Ts.card : ℝ) * G.weightedDist w s a - ∑ v ∈ Ts, G.weightedDist w s v) ≤ 1
  /-- Nonnegativity bound keeping every coefficient in `At` properly signed up to `lamMax`. -/
  hbound_t : ∀ b ∈ Tt,
    lamMax * ((Tt.card : ℝ) * G.weightedDist w t b - ∑ v ∈ Tt, G.weightedDist w t v) ≤ 1
  /-- Strict correlation slack below `lamMax` on edges leaving `Ts` into `(Ts ∪ Tt)ᶜ`. -/
  hfront_s : ∀ u ∈ Ts, ∀ z ∉ Ts ∪ Tt, G.Adj u z →
    1 < lamMax * ((Ts.card : ℝ) * (G.weightedDist w s u + w u z) -
      ∑ v ∈ Ts, G.weightedDist w s v)
  /-- Strict correlation slack below `lamMax` on edges leaving `Tt` into `(Ts ∪ Tt)ᶜ`. -/
  hfront_t : ∀ u ∈ Tt, ∀ z ∉ Ts ∪ Tt, G.Adj u z →
    1 < lamMax * ((Tt.card : ℝ) * (G.weightedDist w t u + w u z) -
      ∑ v ∈ Tt, G.weightedDist w t v)
  /-- Strict correlation slack below `lamMax` on bridge edges between `Ts` and `Tt`. -/
  hbridge : ∀ u ∈ Ts, ∀ v ∈ Tt, G.Adj u v →
    (Ts.card : ℝ) + (Tt.card : ℝ) <
      lamMax * ((Ts.card : ℝ) * (Tt.card : ℝ) *
          (G.weightedDist w s u + w u v + G.weightedDist w t v) -
        (Tt.card : ℝ) * ∑ x ∈ Ts, G.weightedDist w s x -
        (Ts.card : ℝ) * ∑ y ∈ Tt, G.weightedDist w t y)

/-- Post-connection state after the `s`- and `t`-shortest-path trees join across `eStar` at
`lamConn > 0`, with frontier distance thresholds `Ms` and `Mt` satisfying `Ms + Mt = d(s, t)`. -/
structure PostConnInv [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ) (s t : V)
    (Ts Tt : Finset V) (As At : Finset G.edgeSet) (eStar : G.edgeSet)
    (uStar vStar : V) (lamConn Ms Mt : ℝ) : Prop where
  /-- `(Ts, As)` is a shortest-path tree rooted at `s`. -/
  hsSPT : IsShortestPathTree G w s Ts As
  /-- `(Tt, At)` is a shortest-path tree rooted at `t`. -/
  htSPT : IsShortestPathTree G w t Tt At
  /-- `Ts` and `Tt` are vertex-disjoint. -/
  hdisj : Disjoint Ts Tt
  /-- Endpoint `uStar` belongs to `Ts`. -/
  huStar : uStar ∈ Ts
  /-- Endpoint `vStar` belongs to `Tt`. -/
  hvStar : vStar ∈ Tt
  /-- Connecting edge `eStar` joins `uStar` and `vStar`. -/
  heStar : eStar.1 = s(uStar, vStar)
  /-- Connection parameter `lamConn` is strictly positive. -/
  hlam_pos : 0 < lamConn
  /-- Every vertex in `Ts` has `s`-distance at most `Ms`. -/
  hMs_ge : ∀ x ∈ Ts, G.weightedDist w s x ≤ Ms
  /-- Every vertex in `Tt` has `t`-distance at most `Mt`. -/
  hMt_ge : ∀ y ∈ Tt, G.weightedDist w t y ≤ Mt
  /-- Sum of slacks in `Ts` below `Ms` equals `lamConn⁻¹`. -/
  hsum_s : ∑ x ∈ Ts, (Ms - G.weightedDist w s x) = lamConn⁻¹
  /-- Sum of slacks in `Tt` below `Mt` equals `lamConn⁻¹`. -/
  hsum_t : ∑ y ∈ Tt, (Mt - G.weightedDist w t y) = lamConn⁻¹
  /-- Sum of thresholds equals shortest-path length `d(s, t)`. -/
  hsum_M : Ms + Mt = G.weightedDist w s t
  /-- Bridge `eStar` achieves the exact shortest-path distance between `s` and `t`. -/
  hopt : G.weightedDist w s uStar + w uStar vStar + G.weightedDist w t vStar =
    G.weightedDist w s t
  /-- Every edge from `Ts` to outside `Ts ∪ Tt` strictly exceeds `Ms`. -/
  hout_s : ∀ x ∈ Ts, ∀ z ∉ Ts ∪ Tt, G.Adj x z → Ms < G.weightedDist w s x + w x z
  /-- Every edge from `Tt` to outside `Ts ∪ Tt` strictly exceeds `Mt`. -/
  hout_t : ∀ y ∈ Tt, ∀ z ∉ Ts ∪ Tt, G.Adj y z → Mt < G.weightedDist w t y + w y z

end StepStates

section JoinDenomDefs

variable {V : Type*} {G : SimpleGraph V}

/-- Denominator `|S| (d_r u + w u z) - ∑_{x ∈ S} d_r x` for a frontier edge `(u, z) ∈ S × Ω`. -/
noncomputable def tsFrontDen (G : SimpleGraph V) (w : V → V → ℝ) (r : V) (S : Finset V)
    (u z : V) : ℝ :=
  (S.card : ℝ) * (G.weightedDist w r u + w u z) - ∑ x ∈ S, G.weightedDist w r x

lemma tsFrontDen_def (G : SimpleGraph V) (w : V → V → ℝ) (r : V) (S : Finset V) (u z : V) :
    tsFrontDen G w r S u z =
      (S.card : ℝ) * (G.weightedDist w r u + w u z) - ∑ x ∈ S, G.weightedDist w r x := by
  rfl

/-- Denominator `|Ts||Tt|(d_s u + w u v + d_t v) - |Tt|∑_{Ts} d_s - |Ts|∑_{Tt} d_t` for a
bridge edge `(u, v) ∈ Ts × Tt`. -/
noncomputable def bridgeDen (G : SimpleGraph V) (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V)
    (u v : V) : ℝ :=
  (Ts.card : ℝ) * (Tt.card : ℝ) *
      (G.weightedDist w s u + w u v + G.weightedDist w t v) -
    (Tt.card : ℝ) * ∑ x ∈ Ts, G.weightedDist w s x -
    (Ts.card : ℝ) * ∑ y ∈ Tt, G.weightedDist w t y

lemma bridgeDen_def (G : SimpleGraph V) (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V)
    (u v : V) :
    bridgeDen G w s t Ts Tt u v =
      (Ts.card : ℝ) * (Tt.card : ℝ) *
          (G.weightedDist w s u + w u v + G.weightedDist w t v) -
        (Tt.card : ℝ) * ∑ x ∈ Ts, G.weightedDist w s x -
        (Ts.card : ℝ) * ∑ y ∈ Tt, G.weightedDist w t y := by
  rfl

/-- Closed-form two-tree joining value for edge `e` (independent of edge orientation). -/
noncomputable def twoTreesJoinVal [DecidableEq V] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (Ts Tt : Finset V) (e : G.edgeSet) : ℝ :=
  if o.src e ∈ Ts ∧ o.dst e ∉ Ts ∪ Tt then 1 / tsFrontDen G w s Ts (o.src e) (o.dst e)
  else if o.dst e ∈ Ts ∧ o.src e ∉ Ts ∪ Tt then 1 / tsFrontDen G w s Ts (o.dst e) (o.src e)
  else if o.src e ∈ Tt ∧ o.dst e ∉ Ts ∪ Tt then 1 / tsFrontDen G w t Tt (o.src e) (o.dst e)
  else if o.dst e ∈ Tt ∧ o.src e ∉ Ts ∪ Tt then 1 / tsFrontDen G w t Tt (o.dst e) (o.src e)
  else if o.src e ∈ Ts ∧ o.dst e ∈ Tt then
    ((Ts.card : ℝ) + (Tt.card : ℝ)) / bridgeDen G w s t Ts Tt (o.src e) (o.dst e)
  else if o.dst e ∈ Ts ∧ o.src e ∈ Tt then
    ((Ts.card : ℝ) + (Tt.card : ℝ)) / bridgeDen G w s t Ts Tt (o.dst e) (o.src e)
  else 0

lemma twoTreesJoinVal_ts_omega [DecidableEq V] (o : EdgeOrientation G) (w : V → V → ℝ)
    {s t : V} {Ts Tt : Finset V} {e : G.edgeSet} {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Ts) (hv_s : v ∉ Ts) (hv_t : v ∉ Tt) :
    twoTreesJoinVal o w s t Ts Tt e = 1 / tsFrontDen G w s Ts u v := by
  unfold twoTreesJoinVal
  have hnot_v : v ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hv_s, hv_t⟩
  rcases (eq_endpoints_iff o e).mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have h1 : o.src e ∈ Ts ∧ o.dst e ∉ Ts ∪ Tt := ⟨ht.symm ▸ hu, hh.symm ▸ hnot_v⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ht, hh]
  · have h1 : ¬ (o.src e ∈ Ts ∧ o.dst e ∉ Ts ∪ Tt) := fun h ↦ hv_s (ht ▸ h.1)
    have h2 : o.dst e ∈ Ts ∧ o.src e ∉ Ts ∪ Tt := ⟨hh.symm ▸ hu, ht.symm ▸ hnot_v⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
      ht, hh]

lemma twoTreesJoinVal_tt_omega [DecidableEq V] (o : EdgeOrientation G) (w : V → V → ℝ)
    {s t : V} {Ts Tt : Finset V} (hdisj : Disjoint Ts Tt)
    {e : G.edgeSet} {u v : V} (he : e.1 = s(u, v)) (hu : u ∈ Tt) (hv_s : v ∉ Ts)
    (hv_t : v ∉ Tt) :
    twoTreesJoinVal o w s t Ts Tt e = 1 / tsFrontDen G w t Tt u v := by
  unfold twoTreesJoinVal
  have hus : u ∉ Ts := Finset.disjoint_right.mp hdisj hu
  have hnot_v : v ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hv_s, hv_t⟩
  rcases (eq_endpoints_iff o e).mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have h1 : ¬ (o.src e ∈ Ts ∧ o.dst e ∉ Ts ∪ Tt) := fun h ↦ hus (ht ▸ h.1)
    have h2 : ¬ (o.dst e ∈ Ts ∧ o.src e ∉ Ts ∪ Tt) := fun h ↦ hv_s (hh ▸ h.1)
    have h3 : o.src e ∈ Tt ∧ o.dst e ∉ Ts ∪ Tt := ⟨ht.symm ▸ hu, hh.symm ▸ hnot_v⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_left_iff.mpr fun h ↦ absurd h3 h, ht, hh]
  · have h1 : ¬ (o.src e ∈ Ts ∧ o.dst e ∉ Ts ∪ Tt) := fun h ↦ hv_s (ht ▸ h.1)
    have h2 : ¬ (o.dst e ∈ Ts ∧ o.src e ∉ Ts ∪ Tt) := fun h ↦ hus (hh ▸ h.1)
    have h3 : ¬ (o.src e ∈ Tt ∧ o.dst e ∉ Ts ∪ Tt) := fun h ↦ hv_t (ht ▸ h.1)
    have h4 : o.dst e ∈ Tt ∧ o.src e ∉ Ts ∪ Tt := ⟨hh.symm ▸ hu, ht.symm ▸ hnot_v⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h3, ite_eq_left_iff.mpr fun h ↦ absurd h4 h,
      ht, hh]

lemma twoTreesJoinVal_ts_tt [DecidableEq V] (o : EdgeOrientation G) (w : V → V → ℝ)
    {s t : V} {Ts Tt : Finset V} (hdisj : Disjoint Ts Tt) {e : G.edgeSet} {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Ts) (hv : v ∈ Tt) :
    twoTreesJoinVal o w s t Ts Tt e =
      ((Ts.card : ℝ) + (Tt.card : ℝ)) / bridgeDen G w s t Ts Tt u v := by
  unfold twoTreesJoinVal
  have hv_s : v ∉ Ts := Finset.disjoint_right.mp hdisj hv
  have hu_t : u ∉ Tt := Finset.disjoint_left.mp hdisj hu
  have hv_in : v ∈ Ts ∪ Tt := Finset.mem_union_right Ts hv
  have hu_in : u ∈ Ts ∪ Tt := Finset.mem_union_left Tt hu
  rcases (eq_endpoints_iff o e).mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have h1 : ¬ (o.src e ∈ Ts ∧ o.dst e ∉ Ts ∪ Tt) := fun h ↦ h.2 (hh ▸ hv_in)
    have h2 : ¬ (o.dst e ∈ Ts ∧ o.src e ∉ Ts ∪ Tt) := fun h ↦ hv_s (hh ▸ h.1)
    have h3 : ¬ (o.src e ∈ Tt ∧ o.dst e ∉ Ts ∪ Tt) := fun h ↦ hu_t (ht ▸ h.1)
    have h4 : ¬ (o.dst e ∈ Tt ∧ o.src e ∉ Ts ∪ Tt) := fun h ↦ h.2 (ht ▸ hu_in)
    have h5 : o.src e ∈ Ts ∧ o.dst e ∈ Tt := ⟨ht.symm ▸ hu, hh.symm ▸ hv⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h3, ite_eq_right_iff.mpr fun h ↦ absurd h h4,
      ite_eq_left_iff.mpr fun h ↦ absurd h5 h, ht, hh]
  · have h1 : ¬ (o.src e ∈ Ts ∧ o.dst e ∉ Ts ∪ Tt) := fun h ↦ hv_s (ht ▸ h.1)
    have h2 : ¬ (o.dst e ∈ Ts ∧ o.src e ∉ Ts ∪ Tt) := fun h ↦ h.2 (ht ▸ hv_in)
    have h3 : ¬ (o.src e ∈ Tt ∧ o.dst e ∉ Ts ∪ Tt) := fun h ↦ h.2 (hh ▸ hu_in)
    have h4 : ¬ (o.dst e ∈ Tt ∧ o.src e ∉ Ts ∪ Tt) := fun h ↦ hu_t (hh ▸ h.1)
    have h5 : ¬ (o.src e ∈ Ts ∧ o.dst e ∈ Tt) := fun h ↦ hv_s (ht ▸ h.1)
    have h6 : o.dst e ∈ Ts ∧ o.src e ∈ Tt := ⟨hh.symm ▸ hu, ht.symm ▸ hv⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h3, ite_eq_right_iff.mpr fun h ↦ absurd h h4,
      ite_eq_right_iff.mpr fun h ↦ absurd h h5, ite_eq_left_iff.mpr fun h ↦ absurd h6 h,
      ht, hh]

lemma twoTreesJoinVal_eq_zero_of_same_or_omega [DecidableEq V] (o : EdgeOrientation G)
    (w : V → V → ℝ) {s t : V} {Ts Tt : Finset V} (hdisj : Disjoint Ts Tt) {e : G.edgeSet}
    (h : (o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
      (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)) :
    twoTreesJoinVal o w s t Ts Tt e = 0 := by
  unfold twoTreesJoinVal
  rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have ht_t : o.src e ∉ Tt := Finset.disjoint_left.mp hdisj ht
    have hh_t : o.dst e ∉ Tt := Finset.disjoint_left.mp hdisj hh
    have ht_in : o.src e ∈ Ts ∪ Tt := Finset.mem_union_left Tt ht
    have hh_in : o.dst e ∈ Ts ∪ Tt := Finset.mem_union_left Tt hh
    simp [ht_in, hh_in, ht_t, hh_t]
  · have ht_s : o.src e ∉ Ts := Finset.disjoint_right.mp hdisj ht
    have hh_s : o.dst e ∉ Ts := Finset.disjoint_right.mp hdisj hh
    have ht_in : o.src e ∈ Ts ∪ Tt := Finset.mem_union_right Ts ht
    have hh_in : o.dst e ∈ Ts ∪ Tt := Finset.mem_union_right Ts hh
    simp [ht_in, hh_in, ht_s, hh_s]
  · simp only [Finset.mem_union, not_or] at ht hh
    simp [ht.1, ht.2, hh.1, hh.2]

/-- Maximum of `twoTreesJoinVal` over all inactive edges `e ∉ A`. -/
noncomputable def twoTreesNextJoin [DecidableEq V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V) (A : Finset G.edgeSet) : ℝ := by
  classical exact ((Finset.univ : Finset G.edgeSet).fold max (0 : ℝ)
    fun e ↦ if e ∉ A then twoTreesJoinVal o w s t Ts Tt e else 0)

lemma twoTreesNextJoin_def [DecidableEq V] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V)
    (A : Finset G.edgeSet) :
    twoTreesNextJoin o w s t Ts Tt A = (Finset.univ : Finset G.edgeSet).fold max (0 : ℝ)
      fun e ↦ if e ∉ A then twoTreesJoinVal o w s t Ts Tt e else 0 := by
  unfold twoTreesNextJoin; congr 1; ext e; split_ifs <;> rfl

lemma twoTreesNextJoin_le_iff [DecidableEq V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V) (A : Finset G.edgeSet) {c : ℝ} :
    twoTreesNextJoin o w s t Ts Tt A ≤ c ↔
      0 ≤ c ∧ ∀ e : G.edgeSet, e ∉ A → twoTreesJoinVal o w s t Ts Tt e ≤ c := by
  classical rw [twoTreesNextJoin_def, Finset.fold_max_le]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun e he ↦ by simpa [he] using h e (Finset.mem_univ e)⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun e _ ↦ by by_cases he : e ∉ A <;> simp [he, hc, h]⟩⟩

lemma twoTreesNextJoin_nonneg [DecidableEq V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V) (A : Finset G.edgeSet) :
    0 ≤ twoTreesNextJoin o w s t Ts Tt A :=
  ((twoTreesNextJoin_le_iff o w s t Ts Tt A).mp le_rfl).1

lemma le_twoTreesNextJoin [DecidableEq V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V) {A : Finset G.edgeSet}
    {e : G.edgeSet} (he : e ∉ A) :
    twoTreesJoinVal o w s t Ts Tt e ≤ twoTreesNextJoin o w s t Ts Tt A :=
  ((twoTreesNextJoin_le_iff o w s t Ts Tt A).mp le_rfl).2 e he

end JoinDenomDefs

section ResidualAndStepZero

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- Vertex potential `r_v(λ) = -(Q_A a - y)_v + λ (Q_A b)_v` for two disjoint shortest-path
trees `Ts` and `Tt`. -/
noncomputable def twoTreesRes (G : SimpleGraph V) (w : V → V → ℝ) (s t : V)
    (Ts Tt : Finset V) (lam : ℝ) (v : V) : ℝ :=
  if v ∈ Ts then
    (Ts.card : ℝ)⁻¹ -
      lam * (G.weightedDist w s v - (Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, G.weightedDist w s u)
  else if v ∈ Tt then
    -(Tt.card : ℝ)⁻¹ +
      lam * (G.weightedDist w t v - (Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, G.weightedDist w t u)
  else 0

lemma twoTreesRes_of_mem_left {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V} {lam : ℝ} {v : V}
    (hv : v ∈ Ts) :
    twoTreesRes G w s t Ts Tt lam v =
      (Ts.card : ℝ)⁻¹ - lam *
        (G.weightedDist w s v - (Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, G.weightedDist w s u) := by
  unfold twoTreesRes; simp [hv]

lemma twoTreesRes_of_mem_right {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    (hdisj : Disjoint Ts Tt) {lam : ℝ} {v : V} (hv : v ∈ Tt) :
    twoTreesRes G w s t Ts Tt lam v =
      -(Tt.card : ℝ)⁻¹ + lam *
        (G.weightedDist w t v - (Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, G.weightedDist w t u) := by
  unfold twoTreesRes; simp [hv, Finset.disjoint_right.mp hdisj hv]

lemma twoTreesRes_of_not_mem {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V} {lam : ℝ} {v : V}
    (hvs : v ∉ Ts) (hvt : v ∉ Tt) : twoTreesRes G w s t Ts Tt lam v = 0 := by
  unfold twoTreesRes; simp [hvs, hvt]

lemma twoTreesRes_nonneg_of_mem_left {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : lam ≤ lamMax) {v : V} (hv : v ∈ Ts) :
    0 ≤ twoTreesRes G w s t Ts Tt lam v := by
  rw [twoTreesRes_of_mem_left hv]
  have hTs_pos : (0 : ℝ) < (Ts.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hstate.hsSPT.root_mem⟩)
  have hbnd := hstate.hbound_s v hv
  set diff := (Ts.card : ℝ) * G.weightedDist w s v - ∑ u ∈ Ts, G.weightedDist w s u
  have h1 : lam * diff ≤ 1 := by
    by_cases hd : 0 ≤ diff
    · exact le_trans (mul_le_mul_of_nonneg_right hlam hd) hbnd
    · push Not at hd; exact le_trans (mul_nonpos_of_nonneg_of_nonpos h0 hd.le) zero_le_one
  have heq : (Ts.card : ℝ)⁻¹ - lam *
      (G.weightedDist w s v - (Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, G.weightedDist w s u) =
      (1 - lam * diff) / (Ts.card : ℝ) := by
    dsimp only [diff]; field_simp [hTs_pos.ne']
  rw [heq]; exact div_nonneg (sub_nonneg.mpr h1) hTs_pos.le

lemma twoTreesRes_nonpos_of_mem_right {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : lam ≤ lamMax) {v : V} (hv : v ∈ Tt) :
    twoTreesRes G w s t Ts Tt lam v ≤ 0 := by
  rw [twoTreesRes_of_mem_right hstate.hdisj hv]
  have hTt_pos : (0 : ℝ) < (Tt.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, hstate.htSPT.root_mem⟩)
  have hbnd := hstate.hbound_t v hv
  set diff := (Tt.card : ℝ) * G.weightedDist w t v - ∑ u ∈ Tt, G.weightedDist w t u
  have h1 : lam * diff ≤ 1 := by
    by_cases hd : 0 ≤ diff
    · exact le_trans (mul_le_mul_of_nonneg_right hlam hd) hbnd
    · push Not at hd; exact le_trans (mul_nonpos_of_nonneg_of_nonpos h0 hd.le) zero_le_one
  have heq : -(Tt.card : ℝ)⁻¹ + lam *
      (G.weightedDist w t v - (Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, G.weightedDist w t u) =
      -(1 - lam * diff) / (Tt.card : ℝ) := by
    dsimp only [diff]; field_simp [hTt_pos.ne']; ring
  rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr h1)) hTt_pos.le

section StepZero

variable [Fintype V]

/-- Initial LARS breakpoint `λ₁ = max_{e ∈ E} |(Qᵀ y^{(s,t)})_e|` at Step 0 (`A = ∅`). -/
noncomputable def stepZeroFirstBreak [Fintype G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) : ℝ :=
  larsNextJoin o w s t ∅ (fun _ ↦ 0) ⊤

omit [DecidableEq V] in
lemma stepZeroFirstBreak_eq_nextBreak [Fintype G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) :
    stepZeroFirstBreak o w s t = larsNextBreak o w s t ∅ (fun _ ↦ 0) ⊤ := by
  rw [larsNextBreak_def, larsNextCross_empty, max_eq_left (larsNextJoin_nonneg o w s t ∅ _ ⊤)]; rfl

lemma stepZeroFirstBreak_eq_joinVal [Fintype G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} (hst : s ≠ t) :
    stepZeroFirstBreak o w s t = twoTreesNextJoin o w s t {s} {t} ∅ := by
  classical
  have hcon : ∀ e : G.edgeSet,
      |((scaledIncidence o w)ᵀ *ᵥ demandVec s t) e| = twoTreesJoinVal o w s t {s} {t} e := by
    intro e
    rw [transpose_scaledIncidence_mulVec o, abs_mul,
      abs_of_pos (inv_pos.mpr (edgeWeight_pos o hw e))]
    have h0s : G.weightedDist w s s = 0 := G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) s
    have h0t : G.weightedDist w t t = 0 := G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) t
    have hne := o.src_ne_dst e
    have hdisj : Disjoint ({s} : Finset V) {t} := Finset.disjoint_singleton.mpr hst
    by_cases hts : o.src e = s
    · have hhs : o.dst e ≠ s := by rw [← hts]; exact hne.symm
      by_cases hht : o.dst e = t
      · have hmk : e.1 = s(s, t) := by rw [← o.mk_eq e, hts, hht]
        have hnum : |demandVec s t (o.src e) - demandVec s t (o.dst e)| = 2 := by
          rw [hts, hht, demandVec_apply_left hst, demandVec_apply_right hst]; norm_num
        rw [hnum, twoTreesJoinVal_ts_tt o w hdisj hmk (Finset.mem_singleton_self s)
            (Finset.mem_singleton_self t), bridgeDen_def, edgeWeight_eq_of_eq_mk o hw.symm hmk]
        simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, h0s, h0t]
        ring
      · have hmk : e.1 = s(s, o.dst e) := by rw [← o.mk_eq e, hts]
        have hnum : |demandVec s t (o.src e) - demandVec s t (o.dst e)| = 1 := by
          rw [hts, demandVec_apply_left hst, demandVec_apply]
          simp only [hhs, hht, ↓reduceIte]; norm_num
        rw [hnum, one_mul, twoTreesJoinVal_ts_omega o w hmk (Finset.mem_singleton_self s)
            (Finset.notMem_singleton.mpr hhs) (Finset.notMem_singleton.mpr hht),
          tsFrontDen_def, edgeWeight_eq_of_eq_mk o hw.symm hmk]
        simp [h0s, one_div]
    · by_cases hhs : o.dst e = s
      · have hts' : o.src e ≠ s := hts
        by_cases htt : o.src e = t
        · have hmk : e.1 = s(s, t) := by rw [← o.mk_eq e, Sym2.eq_swap, hhs, htt]
          have hnum : |demandVec s t (o.src e) - demandVec s t (o.dst e)| = 2 := by
            rw [hhs, htt, demandVec_apply_left hst, demandVec_apply_right hst]; norm_num
          rw [hnum, twoTreesJoinVal_ts_tt o w hdisj hmk (Finset.mem_singleton_self s)
              (Finset.mem_singleton_self t), bridgeDen_def, edgeWeight_eq_of_eq_mk o hw.symm hmk]
          simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, h0s, h0t]
          ring
        · have hmk : e.1 = s(s, o.src e) := by rw [← o.mk_eq e, Sym2.eq_swap, hhs]
          have hnum : |demandVec s t (o.src e) - demandVec s t (o.dst e)| = 1 := by
            rw [hhs, demandVec_apply_left hst, demandVec_apply]
            simp only [hts', htt, ↓reduceIte]; norm_num
          rw [hnum, one_mul, twoTreesJoinVal_ts_omega o w hmk (Finset.mem_singleton_self s)
              (Finset.notMem_singleton.mpr hts') (Finset.notMem_singleton.mpr htt),
            tsFrontDen_def, edgeWeight_eq_of_eq_mk o hw.symm hmk]
          simp [h0s, one_div]
      · by_cases htt : o.src e = t
        · have hht : o.dst e ≠ t := by rw [← htt]; exact hne.symm
          have hmk : e.1 = s(t, o.dst e) := by rw [← o.mk_eq e, htt]
          have hnum : |demandVec s t (o.src e) - demandVec s t (o.dst e)| = 1 := by
            rw [htt, demandVec_apply_right hst, demandVec_apply]
            simp only [hhs, hht, ↓reduceIte]; norm_num
          rw [hnum, one_mul, twoTreesJoinVal_tt_omega o w hdisj hmk (Finset.mem_singleton_self t)
              (Finset.notMem_singleton.mpr hhs) (Finset.notMem_singleton.mpr hht),
            tsFrontDen_def, edgeWeight_eq_of_eq_mk o hw.symm hmk]
          simp [h0t, one_div]
        · by_cases hht : o.dst e = t
          · have hmk : e.1 = s(t, o.src e) := by rw [← o.mk_eq e, Sym2.eq_swap, hht]
            have hnum : |demandVec s t (o.src e) - demandVec s t (o.dst e)| = 1 := by
              rw [hht, demandVec_apply_right hst, demandVec_apply]
              simp only [hts, htt, ↓reduceIte]; norm_num
            rw [hnum, one_mul, twoTreesJoinVal_tt_omega o w hdisj hmk (Finset.mem_singleton_self t)
                (Finset.notMem_singleton.mpr hts) (Finset.notMem_singleton.mpr htt),
              tsFrontDen_def, edgeWeight_eq_of_eq_mk o hw.symm hmk]
            simp [h0t, one_div]
          · have htu : o.src e ∉ ({s} ∪ {t} : Finset V) := by
              rw [Finset.mem_union, not_or]
              exact ⟨Finset.notMem_singleton.mpr hts, Finset.notMem_singleton.mpr htt⟩
            have hhu : o.dst e ∉ ({s} ∪ {t} : Finset V) := by
              rw [Finset.mem_union, not_or]
              exact ⟨Finset.notMem_singleton.mpr hhs, Finset.notMem_singleton.mpr hht⟩
            have hnum : |demandVec s t (o.src e) - demandVec s t (o.dst e)| = 0 := by
              rw [demandVec_apply, demandVec_apply]
              simp only [hts, htt, hhs, hht, ↓reduceIte]; norm_num
            rw [hnum, zero_mul,
              twoTreesJoinVal_eq_zero_of_same_or_omega o w hdisj (Or.inr (Or.inr ⟨htu, hhu⟩))]
  rw [stepZeroFirstBreak, larsNextJoin_def, twoTreesNextJoin_def]
  congr 1; ext e
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.notMem_empty e) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.notMem_empty e) h, larsJoinTime_empty]
  have hlt : WithTop.some |((scaledIncidence o w)ᵀ *ᵥ demandVec s t) e| < (⊤ : WithTop ℝ) :=
    WithTop.coe_lt_top _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hcon]

omit [DecidableEq V] in
private lemma abs_transpose_scaledIncidence_le_stepZeroFirstBreak [Fintype G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (e : G.edgeSet) :
    |((scaledIncidence o w)ᵀ *ᵥ demandVec s t) e| ≤ stepZeroFirstBreak o w s t := by
  have hlj := le_larsNextJoin o w s t (∅ : Finset G.edgeSet) (fun _ ↦ 0) ⊤
    (Finset.notMem_empty e)
  have hlt : WithTop.some |((scaledIncidence o w)ᵀ *ᵥ demandVec s t) e| < (⊤ : WithTop ℝ) :=
    WithTop.coe_lt_top _
  rw [larsJoinTime_empty, ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hlj
  exact hlj

omit [DecidableEq V] in
lemma stepZeroFirstBreak_pos [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (hst : s ≠ t) :
    0 < stepZeroFirstBreak o w s t := by
  classical
  obtain ⟨p⟩ := hG s t
  cases p with
  | nil => exact absurd rfl hst
  | cons hadj q =>
    rename_i v
    let e : G.edgeSet := ⟨s(s, v), G.mem_edgeSet.mpr hadj⟩
    have h1 : 0 < |((scaledIncidence o w)ᵀ *ᵥ demandVec s t) e| := by
      rw [transpose_scaledIncidence_mulVec o]
      have hinv : 0 < (edgeWeight o w e)⁻¹ := inv_pos.mpr (edgeWeight_pos o hw e)
      have hdiff : demandVec s t (o.src e) - demandVec s t (o.dst e) ≠ 0 := by
        rcases (eq_endpoints_iff o e).mp rfl with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [ht, hh, demandVec_apply_left hst, demandVec_apply]
          by_cases hvt : v = t <;> simp [hvt, hst.symm, hadj.ne.symm]
        · rw [ht, hh, demandVec_apply_left hst, demandVec_apply]
          by_cases hvt : v = t <;> simp [hvt, hst.symm, hadj.ne.symm]; norm_num
      rw [abs_mul, abs_of_pos hinv]
      exact mul_pos (abs_pos.mpr hdiff) hinv
    exact lt_of_lt_of_le h1 (abs_transpose_scaledIncidence_le_stepZeroFirstBreak o w s t e)

omit [DecidableEq V] in
/-- For `λ ≥ λ₁`, `β = 0` satisfies the Lasso KKT optimality conditions. -/
theorem stepZero_isLassoKKT [Fintype G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) {lam : ℝ} (hlam : stepZeroFirstBreak o w s t ≤ lam) :
    IsLassoKKT (scaledIncidence o w) (demandVec s t) lam 0 := by
  have hnonneg : 0 ≤ stepZeroFirstBreak o w s t := by
    rw [stepZeroFirstBreak]; exact larsNextJoin_nonneg o w s t ∅ _ ⊤
  rw [isLassoKKT_iff_pointwise (le_trans hnonneg hlam)]
  intro e
  refine ⟨fun h ↦ absurd h (not_lt_of_ge le_rfl),
    fun h ↦ absurd h (not_lt_of_ge le_rfl), fun _ ↦ ?_⟩
  rw [Matrix.mulVec_zero, sub_zero]
  exact le_trans (abs_transpose_scaledIncidence_le_stepZeroFirstBreak o w s t e) hlam

omit [DecidableEq V] in
/-- For `λ > λ₁`, `β = 0` is the unique global minimizer of the shortest-path Lasso problem. -/
theorem stepZero_unique_of_gt [Fintype G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) {lam : ℝ} (hlam : stepZeroFirstBreak o w s t < lam) :
    ∀ β' : G.edgeSet → ℝ, IsLassoMinimizer o w s t lam β' → β' = 0 := by
  have hnonneg : 0 ≤ stepZeroFirstBreak o w s t := by
    rw [stepZeroFirstBreak]; exact larsNextJoin_nonneg o w s t ∅ _ ⊤
  have hlam_pos : 0 < lam := lt_of_le_of_lt hnonneg hlam
  have hmin : IsLassoMinimizer o w s t lam 0 :=
    (isLassoMinimizer_iff_isLassoKKT hlam_pos.le).mpr (stepZero_isLassoKKT o w s t hlam.le)
  have heq_empty : equicorrSet (scaledIncidence o w) (demandVec s t) lam 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_equicorrSet, Matrix.mulVec_zero, sub_zero] at he
    linarith [abs_transpose_scaledIncidence_le_stepZeroFirstBreak o w s t e]
  have hinj : Function.Injective ((scaledIncidence o w).submatrix id
      (Subtype.val : equicorrSet (scaledIncidence o w) (demandVec s t) lam 0 →
        G.edgeSet)).mulVec :=
    fun _ _ _ ↦ funext fun e ↦ absurd (heq_empty ▸ e.2) (Finset.notMem_empty e.1)
  intro β' hβ'
  exact lasso_unique_of_equicorr_injective hlam_pos
    (Eq.mp (isLassoMinimizer_def o w s t lam 0) hmin) hinj β'
    (Eq.mp (isLassoMinimizer_def o w s t lam β') hβ')

/-- Lifting the initial trivial two-tree pair `({s}, {t})` at `λ₁ + 1` satisfies `TwoTreeInv`. -/
theorem stepZero_twoTreeInv [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (hst : s ≠ t) :
    TwoTreeInv G w s t {s} {t} ∅ ∅ (stepZeroFirstBreak o w s t + 1) := by
  classical
  have hlam1_pos : 0 < stepZeroFirstBreak o w s t := stepZeroFirstBreak_pos hG o hw hst
  have hfold : ∀ e : G.edgeSet, twoTreesJoinVal o w s t {s} {t} e ≤ stepZeroFirstBreak o w s t := by
    intro e
    rw [stepZeroFirstBreak_eq_joinVal o hw hst]
    exact le_twoTreesNextJoin o w s t {s} {t} (Finset.notMem_empty e)
  have h0s : G.weightedDist w s s = 0 := G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) s
  have h0t : G.weightedDist w t t = 0 := G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) t
  refine ⟨isShortestPathTree_singleton hw s, isShortestPathTree_singleton hw t,
    Finset.disjoint_singleton.mpr hst, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha z _; rw [Finset.mem_singleton.mp ha, h0s]
    exact G.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) s z
  · intro b hb z _; rw [Finset.mem_singleton.mp hb, h0t]
    exact G.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) t z
  · intro a ha; rw [Finset.mem_singleton.mp ha]; simp [h0s]
  · intro b hb; rw [Finset.mem_singleton.mp hb]; simp [h0t]
  · intro u hu z hz hadj
    rw [Finset.mem_singleton.mp hu] at hadj ⊢
    have hzs : z ∉ ({s} : Finset V) := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzt : z ∉ ({t} : Finset V) := fun h ↦ hz (Finset.mem_union_right _ h)
    let e : G.edgeSet := ⟨s(s, z), G.mem_edgeSet.mpr hadj⟩
    have hv := twoTreesJoinVal_ts_omega (s := s) (t := t) o w (rfl : e.1 = s(s, z))
      (Finset.mem_singleton_self s) hzs hzt
    have hden : tsFrontDen G w s {s} s z = w s z := by simp [tsFrontDen_def, h0s]
    have hle := hfold e; rw [hv, hden, one_div] at hle
    have hpos_w := hw.pos hadj
    have hlt : (w s z)⁻¹ < stepZeroFirstBreak o w s t + 1 := by linarith
    calc (1 : ℝ) = w s z * (w s z)⁻¹ := (mul_inv_cancel₀ hpos_w.ne').symm
      _ < w s z * (stepZeroFirstBreak o w s t + 1) := mul_lt_mul_of_pos_left hlt hpos_w
      _ = (stepZeroFirstBreak o w s t + 1) *
          ((({s} : Finset V).card : ℝ) * (G.weightedDist w s s + w s z) -
            ∑ v ∈ ({s} : Finset V), G.weightedDist w s v) := by
          simp [h0s]; ring
  · intro u hu z hz hadj
    rw [Finset.mem_singleton.mp hu] at hadj ⊢
    have hzs : z ∉ ({s} : Finset V) := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzt : z ∉ ({t} : Finset V) := fun h ↦ hz (Finset.mem_union_right _ h)
    let e : G.edgeSet := ⟨s(t, z), G.mem_edgeSet.mpr hadj⟩
    have hv := twoTreesJoinVal_tt_omega (s := s) (t := t) o w
      (Finset.disjoint_singleton.mpr hst) (rfl : e.1 = s(t, z))
      (Finset.mem_singleton_self t) hzs hzt
    have hden : tsFrontDen G w t {t} t z = w t z := by simp [tsFrontDen_def, h0t]
    have hle := hfold e; rw [hv, hden, one_div] at hle
    have hpos_w := hw.pos hadj
    have hlt : (w t z)⁻¹ < stepZeroFirstBreak o w s t + 1 := by linarith
    calc (1 : ℝ) = w t z * (w t z)⁻¹ := (mul_inv_cancel₀ hpos_w.ne').symm
      _ < w t z * (stepZeroFirstBreak o w s t + 1) := mul_lt_mul_of_pos_left hlt hpos_w
      _ = (stepZeroFirstBreak o w s t + 1) *
          ((({t} : Finset V).card : ℝ) * (G.weightedDist w t t + w t z) -
            ∑ v ∈ ({t} : Finset V), G.weightedDist w t v) := by
          simp [h0t]; ring
  · intro u hu v hv hadj
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj ⊢
    let e : G.edgeSet := ⟨s(s, t), G.mem_edgeSet.mpr hadj⟩
    have hval := twoTreesJoinVal_ts_tt (s := s) (t := t) o w (Finset.disjoint_singleton.mpr hst)
      (rfl : e.1 = s(s, t)) (Finset.mem_singleton_self s) (Finset.mem_singleton_self t)
    have hden : bridgeDen G w s t {s} {t} s t = w s t := by simp [bridgeDen_def, h0s, h0t]
    have hle := hfold e; rw [hval, hden] at hle
    have hpos_w := hw.pos hadj
    have h2 : 2 / w s t < stepZeroFirstBreak o w s t + 1 := by simp at hle; linarith
    have hmul := mul_lt_mul_of_pos_right h2 hpos_w
    rw [div_mul_cancel₀ _ hpos_w.ne'] at hmul
    simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, h0s, h0t]
    linarith

end StepZero

end ResidualAndStepZero

section StatePositivity

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

lemma tsFrontDen_pos {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {u z : V} (hu : u ∈ Ts) (hz : z ∉ Ts ∪ Tt) (hadj : G.Adj u z) :
    0 < tsFrontDen G w s Ts u z := by
  have h1 := hstate.hfront_s u hu z hz hadj
  rw [← tsFrontDen_def] at h1
  by_contra hle; push Not at hle
  have hmul := mul_nonpos_of_nonneg_of_nonpos hstate.hlam_pos.le hle
  linarith

lemma ttFrontDen_pos {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {u z : V} (hu : u ∈ Tt) (hz : z ∉ Ts ∪ Tt) (hadj : G.Adj u z) :
    0 < tsFrontDen G w t Tt u z := by
  have h1 := hstate.hfront_t u hu z hz hadj
  rw [← tsFrontDen_def] at h1
  by_contra hle; push Not at hle
  have hmul := mul_nonpos_of_nonneg_of_nonpos hstate.hlam_pos.le hle
  linarith

lemma bridgeDen_pos {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {u v : V} (hu : u ∈ Ts) (hv : v ∈ Tt) (hadj : G.Adj u v) :
    0 < bridgeDen G w s t Ts Tt u v := by
  have h1 := hstate.hbridge u hu v hv hadj
  rw [← bridgeDen_def] at h1
  have hTs_pos : (0 : ℝ) < (Ts.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hstate.hsSPT.root_mem⟩)
  have hTt_pos : (0 : ℝ) < (Tt.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, hstate.htSPT.root_mem⟩)
  have hpos_sum : (0 : ℝ) < (Ts.card : ℝ) + (Tt.card : ℝ) := add_pos hTs_pos hTt_pos
  by_contra hle; push Not at hle
  have hmul := mul_nonpos_of_nonneg_of_nonpos hstate.hlam_pos.le hle
  linarith

lemma twoTreesJoinVal_lt_lamMax (o : EdgeOrientation G) {w : V → V → ℝ}
    {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) (e : G.edgeSet) :
    twoTreesJoinVal o w s t Ts Tt e < lamMax := by
  unfold twoTreesJoinVal
  split_ifs with h1 h2 h3 h4 h5 h6
  · have hden := hstate.hfront_s _ h1.1 _ h1.2 (o.adj_src_dst e)
    have hd_pos := tsFrontDen_pos hstate h1.1 h1.2 (o.adj_src_dst e)
    rw [← tsFrontDen_def] at hden
    rw [one_div]; exact (inv_lt_iff_one_lt_mul₀ hd_pos).mpr (by linarith)
  · have hden := hstate.hfront_s _ h2.1 _ h2.2 (o.adj_src_dst e).symm
    have hd_pos := tsFrontDen_pos hstate h2.1 h2.2 (o.adj_src_dst e).symm
    rw [← tsFrontDen_def] at hden
    rw [one_div]; exact (inv_lt_iff_one_lt_mul₀ hd_pos).mpr (by linarith)
  · have hden := hstate.hfront_t _ h3.1 _ h3.2 (o.adj_src_dst e)
    have hd_pos := ttFrontDen_pos hstate h3.1 h3.2 (o.adj_src_dst e)
    rw [← tsFrontDen_def] at hden
    rw [one_div]; exact (inv_lt_iff_one_lt_mul₀ hd_pos).mpr (by linarith)
  · have hden := hstate.hfront_t _ h4.1 _ h4.2 (o.adj_src_dst e).symm
    have hd_pos := ttFrontDen_pos hstate h4.1 h4.2 (o.adj_src_dst e).symm
    rw [← tsFrontDen_def] at hden
    rw [one_div]; exact (inv_lt_iff_one_lt_mul₀ hd_pos).mpr (by linarith)
  · have hden := hstate.hbridge _ h5.1 _ h5.2 (o.adj_src_dst e)
    have hd_pos := bridgeDen_pos hstate h5.1 h5.2 (o.adj_src_dst e)
    rw [← bridgeDen_def] at hden
    exact (div_lt_iff₀ hd_pos).mpr (by linarith)
  · have hden := hstate.hbridge _ h6.1 _ h6.2 (o.adj_src_dst e).symm
    have hd_pos := bridgeDen_pos hstate h6.1 h6.2 (o.adj_src_dst e).symm
    rw [← bridgeDen_def] at hden
    exact (div_lt_iff₀ hd_pos).mpr (by linarith)
  · exact hstate.hlam_pos

omit [DecidableEq V] in
private lemma walk_exists_frontier_cut {S : Finset V} {a b : V} (p : G.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction p with
  | nil => exact absurd ha hb
  | cons hadj q ih =>
    rename_i x c y
    by_cases hc : c ∈ S
    · exact ih hc hb
    · exact ⟨x, ha, c, hc, hadj⟩

lemma twoTreesNextJoin_pos [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    0 < twoTreesNextJoin o w s t Ts Tt (As ∪ At) := by
  have ht_not : t ∉ Ts := Finset.disjoint_right.mp hstate.hdisj hstate.htSPT.root_mem
  obtain ⟨p⟩ := hG s t
  obtain ⟨u, hu, v, hv_not, hadj⟩ := walk_exists_frontier_cut p hstate.hsSPT.root_mem ht_not
  let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
  have he_notA : e ∉ As ∪ At := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hes | het
    · exact hv_not (hstate.hsSPT.endpoints_mem e hes v (Sym2.mem_mk_right _ _))
    · exact Finset.disjoint_left.mp hstate.hdisj hu
        (hstate.htSPT.endpoints_mem e het u (Sym2.mem_mk_left _ _))
  have hval_pos : 0 < twoTreesJoinVal o w s t Ts Tt e := by
    by_cases hv_t : v ∈ Tt
    · rw [twoTreesJoinVal_ts_tt o w hstate.hdisj (rfl : e.1 = s(u, v)) hu hv_t]
      have hTs_pos : (0 : ℝ) < (Ts.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hstate.hsSPT.root_mem⟩)
      have hTt_pos : (0 : ℝ) < (Tt.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, hstate.htSPT.root_mem⟩)
      exact div_pos (add_pos hTs_pos hTt_pos) (bridgeDen_pos hstate hu hv_t hadj)
    · rw [twoTreesJoinVal_ts_omega o w (rfl : e.1 = s(u, v)) hu hv_not hv_t]
      have hz : v ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hv_not, hv_t⟩
      exact one_div_pos.mpr (tsFrontDen_pos hstate hu hz hadj)
  exact lt_of_lt_of_le hval_pos (le_twoTreesNextJoin o w s t Ts Tt he_notA)

lemma twoTreesNextJoin_lt_lamMax [Fintype G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ}
    {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    twoTreesNextJoin o w s t Ts Tt (As ∪ At) < lamMax := by
  classical
  rw [twoTreesNextJoin_def, Finset.fold_max_lt]
  refine ⟨hstate.hlam_pos, fun e _ ↦ ?_⟩
  by_cases he : e ∉ As ∪ At
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    exact twoTreesJoinVal_lt_lamMax o hstate e
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
    exact hstate.hlam_pos

end StatePositivity

end Papers.arxiv_2005_09152
