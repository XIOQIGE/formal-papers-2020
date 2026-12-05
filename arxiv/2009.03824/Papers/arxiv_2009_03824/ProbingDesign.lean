/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn Tyloo, Robin Delabays, "System Size
   Identification from Sinusoidal Probing in Diffusive Complex Networks", arXiv:2009.03824 (v1),
   https://arxiv.org/abs/2009.03824, DOI: https://doi.org/10.1088/2632-072X/abebd3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_03824.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases

/-!
# Probing Design, Weak-Bridge Spectral Gap Collapse, and Formalization-Note Witnesses

Formalization of Section 3.2 and Figure 1 (`probing_scheme_2.pdf`), together with three
genuine-carrier counterexamples documenting the compiled-source formula notes recorded in
`README.md` (`## Formalization Notes`).

## Main declarations

- **Feasible probing window (Section 3.2, Figure 1 left)**:
  `FeasibleProbingWindow.nonempty_iff` characterizes existence of a feasible probing pair
  `(b₀, ω₀)` by `W.ampMin < W.ampMax ∧ W.freqMin < W.freqMax`.
- **Two-cluster weak-bridge graph (Section 3.2, Figure 1 right)**:
  `twoClusterBridgeGraph`, `twoClusterBridgeGraph_connected`,
  `algebraicConnectivity_twoClusterBridgeGraph_pos`,
  `algebraicConnectivity_twoClusterBridgeGraph_le`, and `exists_weak_coupling_infeasible`,
  showing that on two 5-vertex unit-weight complete clusters linked by two bridge edges of
  weight `k > 0`, the graph is connected with `0 < λ₂(k) ≤ (4 / 5) k`, so for any fixed
  technical lower frequency bound `Ω⁻ > 0` and proportionality constant `c > 0`, weak bridge
  coupling `k < k₀` forces `c λ₂(k) < Ω⁻` and collapses the feasible probing window.
- **Compiled-source counterexamples (`README.md` `## Formalization Notes`)**:
  - `erratum_unweightedDiagJacobian_ne`: on the 3-node linear diffusive path network `P₃`,
    `N.jacobianMatrix (fun _ ↦ 0) 0 0 = 1` whereas `N.unweightedDiagJacobian (fun _ ↦ 0) 0 = 2`.
  - `erratum_unbalancedDirected_zeroMode_ne`: on a 2-node strongly connected non-weight-balanced
    directed network, normalized left/right zero modes give weight `2 / 3 ≠ 1 / 2`.
  - `erratum_negativePinv_phase_ne`: on the 3-node path graph `P₃`, the exact Moore–Penrose
    pseudoinverse has `P₃.laplacian.pinv 0 2 = -4 / 9 < 0`, causing the single-argument arctan
    phase rewrite at `t = 0` to evaluate to `2 / 3 ≠ 0`, whereas `responsePhaseGeneral` matches.

## Source correspondence

Corresponds to `N_inference.tex` (`arXiv:2009.03824v1`): Section 3.2, Figure 1, and compiled
Equations (3), (8), and (11)–(12) under standard Lean axioms.
-/

public section

open scoped Matrix BigOperators
open PaperLib

namespace Papers.arxiv_2009_03824

/-! ### 1. Feasible Sinusoidal Probing Window (Section 3.2, Figure 1 Left) -/

/-- A probing window `W : FeasibleProbingWindow` admits at least one feasible pair `(b₀, ω₀)`
if and only if both open intervals `(W.ampMin, W.ampMax)` and `(W.freqMin, W.freqMax)` are
nonempty (`B⁻ < B⁺` and `Ω⁻ < Ω⁺`). -/
theorem FeasibleProbingWindow.nonempty_iff (W : FeasibleProbingWindow) :
    (∃ b₀ ω₀, W.Contains b₀ ω₀) ↔ W.ampMin < W.ampMax ∧ W.freqMin < W.freqMax := by
  simp_rw [W.contains_def]
  constructor
  · rintro ⟨b₀, ω₀, hb₁, hb₂, hω₁, hω₂⟩
    exact ⟨lt_trans hb₁ hb₂, lt_trans hω₁ hω₂⟩
  · rintro ⟨hb, hω⟩
    exact ⟨(W.ampMin + W.ampMax) / 2, (W.freqMin + W.freqMax) / 2,
      by linarith, by linarith, by linarith, by linarith⟩

/-- When the slowest relaxation bound `freqMax` drops at or below the technical lower bound
`freqMin` (`Ω⁺ ≤ Ω⁻`), no probing pair `(b₀, ω₀)` is feasible regardless of amplitude room. -/
theorem FeasibleProbingWindow.not_contains_of_freqMax_le_freqMin (W : FeasibleProbingWindow)
    (hω : W.freqMax ≤ W.freqMin) (b₀ ω₀ : ℝ) : ¬ W.Contains b₀ ω₀ := by
  rw [W.contains_def]; rintro ⟨_, _, h₁, h₂⟩; linarith

/-! ### 2. Two-Cluster Weak-Bridge Spectral Gap Collapse (Section 3.2, Figure 1 Right) -/

/-- Predicate identifying the two unordered inter-cluster bridge edges `{0, 5}` and `{1, 6}`
in the 10-vertex network from the right panel of Figure 1 (`probing_scheme_2.pdf`). -/
private def isTwoClusterBridgeEdge (i j : Fin 10) : Bool :=
  (i == 0 && j == 5) || (i == 5 && j == 0) || (i == 1 && j == 6) || (i == 6 && j == 1)

/-- Predicate identifying intra-cluster edges within the two 5-vertex complete clusters
`{0, 1, 2, 3, 4}` and `{5, 6, 7, 8, 9}` on `Fin 10`. -/
private def isTwoClusterIntraEdge (i j : Fin 10) : Bool :=
  decide (i ≠ j) && decide ((i.val < 5 ↔ j.val < 5))

private lemma isTwoClusterBridgeEdge_symm (i j : Fin 10) :
    isTwoClusterBridgeEdge i j = isTwoClusterBridgeEdge j i := by revert i j; decide

private lemma isTwoClusterIntraEdge_symm (i j : Fin 10) :
    isTwoClusterIntraEdge i j = isTwoClusterIntraEdge j i := by revert i j; decide

private lemma isTwoClusterBridgeEdge_self (i : Fin 10) :
    isTwoClusterBridgeEdge i i = false := by revert i; decide

private lemma isTwoClusterIntraEdge_self (i : Fin 10) :
    isTwoClusterIntraEdge i i = false := by revert i; decide

private lemma not_bridge_and_intra (i j : Fin 10) :
    ¬ (isTwoClusterBridgeEdge i j = true ∧ isTwoClusterIntraEdge i j = true) := by
  revert i j; decide

/-- Underlying 10-vertex simple graph of the two-cluster weak-bridge network: two disjoint `K₅`
cliques `{0..4}` and `{5..9}` joined by the two bridge edges `{0, 5}` and `{1, 6}`. -/
def twoClusterBridgeSimpleGraph : SimpleGraph (Fin 10) where
  Adj i j := isTwoClusterIntraEdge i j = true ∨ isTwoClusterBridgeEdge i j = true
  symm := ⟨fun i j h ↦ by
    rwa [isTwoClusterIntraEdge_symm, isTwoClusterBridgeEdge_symm] at h⟩
  loopless := ⟨fun i h ↦ by
    rw [isTwoClusterIntraEdge_self, isTwoClusterBridgeEdge_self] at h; simp at h⟩

private lemma twoClusterBridgeSimpleGraph_adj_iff (i j : Fin 10) :
    twoClusterBridgeSimpleGraph.Adj i j ↔
      isTwoClusterIntraEdge i j = true ∨ isTwoClusterBridgeEdge i j = true := by
  unfold twoClusterBridgeSimpleGraph; rfl

/-- Edge-weight function for the two-cluster weak-bridge graph: weight `1` on all intra-cluster
edges within `{0..4}` and `{5..9}`, weight `k` on the two bridge edges `{0, 5}` and `{1, 6}`,
and weight `0` otherwise. -/
def twoClusterBridgeWeight (k : ℝ) (i j : Fin 10) : ℝ :=
  if isTwoClusterIntraEdge i j then 1
  else if isTwoClusterBridgeEdge i j then k
  else 0

private lemma twoClusterBridgeWeight_eq (k : ℝ) (i j : Fin 10) :
    twoClusterBridgeWeight k i j =
      if isTwoClusterIntraEdge i j then 1
      else if isTwoClusterBridgeEdge i j then k
      else 0 := by
  unfold twoClusterBridgeWeight; rfl

/-- Explicit entrywise formula for `twoClusterBridgeWeight`. -/
theorem twoClusterBridgeWeight_apply (k : ℝ) (i j : Fin 10) :
    twoClusterBridgeWeight k i j =
      if i ≠ j ∧ (i.val < 5 ↔ j.val < 5) then 1
      else if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨ (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) then k
      else 0 := by
  rw [twoClusterBridgeWeight_eq]
  have h1 : (isTwoClusterIntraEdge i j = true) ↔ (i ≠ j ∧ (i.val < 5 ↔ j.val < 5)) := by
    revert i j; decide
  have h2 : (isTwoClusterBridgeEdge i j = true) ↔
      ((i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨ (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1)) := by
    revert i j; decide
  simp only [h1, h2]

/-- The 10-vertex weighted graph consisting of two 5-vertex complete clusters (`0..4` and `5..9`)
with unit intra-cluster edge weights `1` and two inter-cluster bridge edges `(0, 5)` and `(1, 6)`
of positive coupling weight `k > 0`. -/
def twoClusterBridgeGraph (k : ℝ) (hk : 0 < k) : SimpleGraph.WeightedGraph (Fin 10) where
  graph := twoClusterBridgeSimpleGraph
  weight := twoClusterBridgeWeight k
  weight_symm i j := by
    simp only [twoClusterBridgeWeight_eq, isTwoClusterIntraEdge_symm i j,
      isTwoClusterBridgeEdge_symm i j]
  weight_pos_of_adj {i j} hadj := by
    rw [twoClusterBridgeSimpleGraph_adj_iff] at hadj
    simp only [twoClusterBridgeWeight_eq]
    rcases hadj with hintra | hbridge
    · simp [hintra]
    · have hni : ¬ isTwoClusterIntraEdge i j = true := fun hi ↦
        not_bridge_and_intra i j ⟨hbridge, hi⟩
      simp [hni, hbridge, hk]
  weight_eq_zero_of_not_adj {i j} hna := by
    rw [twoClusterBridgeSimpleGraph_adj_iff, not_or] at hna
    simp [twoClusterBridgeWeight_eq, hna.1, hna.2]

/-- Underlying simple graph of `twoClusterBridgeGraph k hk`. -/
@[simp] theorem twoClusterBridgeGraph_graph (k : ℝ) (hk : 0 < k) :
    (twoClusterBridgeGraph k hk).graph = twoClusterBridgeSimpleGraph := by
  unfold twoClusterBridgeGraph; rfl

/-- Edge-weight evaluation on `twoClusterBridgeGraph k hk`. -/
@[simp] theorem twoClusterBridgeGraph_weight (k : ℝ) (hk : 0 < k) (i j : Fin 10) :
    (twoClusterBridgeGraph k hk).weight i j = twoClusterBridgeWeight k i j := by
  unfold twoClusterBridgeGraph; rfl

/-- Every vertex in `{0..4}` is reachable from `0` in `twoClusterBridgeSimpleGraph`, and every
vertex in `{5..9}` is reachable from `0` via the bridge `(0, 5)`. -/
private lemma reachable_zero_twoClusterBridgeSimpleGraph (j : Fin 10) :
    twoClusterBridgeSimpleGraph.Reachable 0 j := by
  have h05 : twoClusterBridgeSimpleGraph.Adj 0 5 := by
    rw [twoClusterBridgeSimpleGraph_adj_iff]; decide
  fin_cases j
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by rw [twoClusterBridgeSimpleGraph_adj_iff]; decide)
  · exact SimpleGraph.Adj.reachable (by rw [twoClusterBridgeSimpleGraph_adj_iff]; decide)
  · exact SimpleGraph.Adj.reachable (by rw [twoClusterBridgeSimpleGraph_adj_iff]; decide)
  · exact SimpleGraph.Adj.reachable (by rw [twoClusterBridgeSimpleGraph_adj_iff]; decide)
  · exact h05.reachable
  · exact h05.reachable.trans
      (SimpleGraph.Adj.reachable (by rw [twoClusterBridgeSimpleGraph_adj_iff]; decide))
  · exact h05.reachable.trans
      (SimpleGraph.Adj.reachable (by rw [twoClusterBridgeSimpleGraph_adj_iff]; decide))
  · exact h05.reachable.trans
      (SimpleGraph.Adj.reachable (by rw [twoClusterBridgeSimpleGraph_adj_iff]; decide))
  · exact h05.reachable.trans
      (SimpleGraph.Adj.reachable (by rw [twoClusterBridgeSimpleGraph_adj_iff]; decide))

/-- For every `k > 0`, `twoClusterBridgeGraph k hk` is connected. -/
theorem twoClusterBridgeGraph_connected (k : ℝ) (hk : 0 < k) :
    (twoClusterBridgeGraph k hk).graph.Connected := by
  rw [twoClusterBridgeGraph_graph]
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨0, reachable_zero_twoClusterBridgeSimpleGraph⟩

/-- For every `k > 0`, the algebraic connectivity (Fiedler eigenvalue `λ₂(k)`) of
`twoClusterBridgeGraph k hk` is strictly positive. -/
theorem algebraicConnectivity_twoClusterBridgeGraph_pos (k : ℝ) (hk : 0 < k) :
    0 < (twoClusterBridgeGraph k hk).algebraicConnectivity :=
  (twoClusterBridgeGraph k hk).algebraicConnectivity_pos
    (twoClusterBridgeGraph_connected k hk) (by simp)

/-- Balanced cluster-indicator vector `u : Fin 10 → ℝ` taking `+1` on `{0..4}` and `-1` on
`{5..9}`. -/
private def clusterSignVec (i : Fin 10) : ℝ :=
  if i.val < 5 then 1 else -1

private lemma sum_clusterSignVec : ∑ i : Fin 10, clusterSignVec i = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, clusterSignVec]; norm_num

private lemma dotProduct_clusterSignVec_self :
    clusterSignVec ⬝ᵥ clusterSignVec = 10 := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, clusterSignVec]; norm_num

private lemma dirichlet_clusterSignVec (k : ℝ) (hk : 0 < k) :
    clusterSignVec ⬝ᵥ ((twoClusterBridgeGraph k hk).laplacian *ᵥ clusterSignVec) = 8 * k := by
  rw [(twoClusterBridgeGraph k hk).dotProduct_laplacian_mulVec_eq_dirichlet]
  have hterm : ∀ i j : Fin 10,
      (twoClusterBridgeGraph k hk).weight i j * (clusterSignVec i - clusterSignVec j) ^ 2 =
        if isTwoClusterBridgeEdge i j then 4 * k else 0 := by
    intro i j
    rw [twoClusterBridgeGraph_weight, twoClusterBridgeWeight_eq]
    by_cases hintra : isTwoClusterIntraEdge i j = true
    · have hnb : isTwoClusterBridgeEdge i j = false := by revert i j hintra; decide
      have heq : clusterSignVec i = clusterSignVec j := by
        have hlt : i.val < 5 ↔ j.val < 5 := by revert i j hintra; decide
        simp only [clusterSignVec, hlt]
      simp [hintra, hnb, heq]
    · by_cases hbridge : isTwoClusterBridgeEdge i j = true
      · have hsq : (clusterSignVec i - clusterSignVec j) ^ 2 = 4 := by
          have hcases : (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨
              (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) := by revert i j hbridge; decide
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            norm_num [clusterSignVec]
        simp [hintra, hbridge, hsq, mul_comm]
      · simp [hintra, hbridge]
  simp_rw [hterm]
  have hsum : (∑ i : Fin 10, ∑ j : Fin 10,
      if isTwoClusterBridgeEdge i j = true then (4 * k : ℝ) else 0) = 16 * k := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, isTwoClusterBridgeEdge]; norm_num; ring
  rw [hsum]; ring

/-- Rayleigh-quotient upper bound on the Fiedler eigenvalue of the two-cluster weak-bridge
network: `(twoClusterBridgeGraph k hk).algebraicConnectivity ≤ (4 / 5) * k`, so `λ₂(k) → 0`
linearly as the inter-cluster bridge coupling `k → 0⁺`. -/
theorem algebraicConnectivity_twoClusterBridgeGraph_le (k : ℝ) (hk : 0 < k) :
    (twoClusterBridgeGraph k hk).algebraicConnectivity ≤ (4 / 5 : ℝ) * k := by
  have hray :=
    (twoClusterBridgeGraph k hk).algebraicConnectivity_mul_dotProduct_le sum_clusterSignVec
  rw [dotProduct_clusterSignVec_self, dirichlet_clusterSignVec k hk] at hray
  linarith

/-- Weak-bridge infeasibility theorem: for any technical lower frequency limit `Ω_min > 0` and
any spectral-gap proportionality factor `c > 0`, there exists `k₀ > 0` such that every bridge
coupling `0 < k < k₀` keeps `twoClusterBridgeGraph k hk` connected yet forces
`c * λ₂(k) < Ω_min`, leaving no feasible probing frequency `ω₀ ∈ (Ω_min, c * λ₂(k))`. -/
theorem exists_weak_coupling_infeasible (Ω_min c : ℝ) (hΩ : 0 < Ω_min) (hc : 0 < c) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (k : ℝ) (hk : 0 < k), k < k₀ →
      c * (twoClusterBridgeGraph k hk).algebraicConnectivity < Ω_min ∧
      ∀ B_min B_max b₀ ω₀ : ℝ,
        ¬ (FeasibleProbingWindow.mk B_min B_max Ω_min
            (c * (twoClusterBridgeGraph k hk).algebraicConnectivity)).Contains b₀ ω₀ := by
  refine ⟨(5 / 4 : ℝ) * (Ω_min / c), by positivity, fun k hk hk₀ ↦ ?_⟩
  have hle := algebraicConnectivity_twoClusterBridgeGraph_le k hk
  have hmul : c * (twoClusterBridgeGraph k hk).algebraicConnectivity ≤ c * ((4 / 5 : ℝ) * k) :=
    mul_le_mul_of_nonneg_left hle hc.le
  have hlt : c * ((4 / 5 : ℝ) * k) < Ω_min := by
    have hk₀' : k < ((5 / 4 : ℝ) * Ω_min) / c := by convert hk₀ using 1; ring
    have hck : k * c < (5 / 4 : ℝ) * Ω_min := (lt_div_iff₀ hc).mp hk₀'
    linarith
  have hgap : c * (twoClusterBridgeGraph k hk).algebraicConnectivity < Ω_min :=
    lt_of_le_of_lt hmul hlt
  exact ⟨hgap, fun B_min B_max b₀ ω₀ ↦
    FeasibleProbingWindow.not_contains_of_freqMax_le_freqMin _ hgap.le b₀ ω₀⟩

/-! ### 3. Genuine-Carrier Counterexamples for `## Formalization Notes` -/

/-! #### Note 1: Unweighted diagonal Jacobian sum vs. adjacency-weighted diagonal (Equation (3)) -/

/-- Linear diffusive network on the 3-node path graph `P₃` (`0 — 1 — 2`) with zero natural
frequencies and linear coupling `f_{ij}(z) = z`, where `a_{0,1} = 1` and `a_{0,2} = 0`. -/
noncomputable def path3DiffusiveNetwork : DiffusiveNetwork (Fin 3) :=
  DiffusiveNetwork.ofWeightedGraph
    (SimpleGraph.WeightedGraph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0

/-- Definitional equation for `path3DiffusiveNetwork`. -/
theorem path3DiffusiveNetwork_def :
    path3DiffusiveNetwork =
      DiffusiveNetwork.ofWeightedGraph
        (SimpleGraph.WeightedGraph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 := by
  unfold path3DiffusiveNetwork; rfl

/-- Counterexample for the unweighted diagonal Jacobian sum: on `path3DiffusiveNetwork` at the
equilibrium `x^* = 0` (a genuine fixed point with connected underlying graph `P₃`), node `0` has
true Jacobian diagonal entry `jacobianMatrix 0 0 0 = 1`, whereas the unweighted sum
`∑_{k ≠ 0} f'_{0,k}(0)` evaluates to `unweightedDiagJacobian 0 0 = 2`. -/
theorem erratum_unweightedDiagJacobian_ne :
    path3DiffusiveNetwork.IsFixedPoint (fun _ ↦ 0) ∧
    (SimpleGraph.pathGraph 3).Connected ∧
    path3DiffusiveNetwork.jacobianMatrix (fun _ ↦ 0) 0 0 = 1 ∧
    path3DiffusiveNetwork.unweightedDiagJacobian (fun _ ↦ 0) 0 = 2 ∧
    path3DiffusiveNetwork.jacobianMatrix (fun _ ↦ 0) 0 0 ≠
      path3DiffusiveNetwork.unweightedDiagJacobian (fun _ ↦ 0) 0 := by
  have hfp : path3DiffusiveNetwork.IsFixedPoint (fun _ ↦ 0) := by
    rw [DiffusiveNetwork.isFixedPoint_def]; intro i; simp [path3DiffusiveNetwork_def]
  have hconn : (SimpleGraph.pathGraph 3).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨0, fun j ↦ ?_⟩
    have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by rw [SimpleGraph.pathGraph_adj]; left; rfl
    have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by rw [SimpleGraph.pathGraph_adj]; left; rfl
    fin_cases j
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by rw [SimpleGraph.pathGraph_adj]; left; rfl
  have h02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by rw [SimpleGraph.pathGraph_adj]; decide
  have herase : (Finset.univ.erase (0 : Fin 3)) = ({1, 2} : Finset (Fin 3)) := by decide
  have hd : ∀ k : Fin 3, deriv (path3DiffusiveNetwork.coupling 0 k) 0 = 1 := by
    intro k
    have hc : path3DiffusiveNetwork.coupling 0 k = id := by
      ext z; simp [path3DiffusiveNetwork_def]
    rw [hc, deriv_id]
  have hjac : path3DiffusiveNetwork.jacobianMatrix (fun _ ↦ 0) 0 0 = 1 := by
    rw [DiffusiveNetwork.jacobianMatrix_diag, herase,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [sub_self, hd, mul_one]
    simp [path3DiffusiveNetwork_def,
      SimpleGraph.WeightedGraph.ofSimpleGraph_weight_of_adj h01,
      SimpleGraph.WeightedGraph.ofSimpleGraph_weight_of_not_adj h02]
  have hunw : path3DiffusiveNetwork.unweightedDiagJacobian (fun _ ↦ 0) 0 = 2 := by
    rw [DiffusiveNetwork.unweightedDiagJacobian_def, herase,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [sub_self, hd]; norm_num
  exact ⟨hfp, hconn, hjac, hunw, by rw [hjac, hunw]; norm_num⟩

/-! #### Note 2: Non-weight-balanced strongly connected directed zero-mode weight (Equation (8)) -/

/-- Asymmetric 2-node strongly connected weight matrix `W = ![![0, 1], ![2, 0]]` whose out-degrees
(`1` and `2`) differ from its in-degrees (`2` and `1`). -/
def unbalancedDigraphWeight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![2, 0]]

/-- Definitional equation for `unbalancedDigraphWeight`. -/
theorem unbalancedDigraphWeight_def :
    unbalancedDigraphWeight = Matrix.of ![![0, 1], ![2, 0]] := by
  unfold unbalancedDigraphWeight; rfl

/-- Counterexample for non-weight-balanced directed zero-mode normalization: for the 2-node
strongly connected directed weight matrix `W = ![![0, 1], ![2, 0]]` and its directed out-Laplacian
`L = W.outLaplacian`, the right zero eigenvector `u₁ = ![1, 1]` and normalized left zero
eigenvector `v₁ = ![2/3, 1/3]` satisfy `L *ᵥ u₁ = 0`, `v₁ ᵥ* L = 0`, and `v₁ ⬝ᵥ u₁ = 1`, yet
the zero-mode weight at node `0` is `v₁ 0 * u₁ 0 = 2 / 3 ≠ 1 / 2 = 1 / card (Fin 2)`. -/
theorem erratum_unbalancedDirected_zeroMode_ne :
    unbalancedDigraphWeight.IsStronglyConnected ∧
    ¬ unbalancedDigraphWeight.IsWeightBalanced ∧
    unbalancedDigraphWeight.outLaplacian *ᵥ ![(1 : ℝ), 1] = 0 ∧
    ![(2 / 3 : ℝ), 1 / 3] ᵥ* unbalancedDigraphWeight.outLaplacian = 0 ∧
    ![(2 / 3 : ℝ), 1 / 3] ⬝ᵥ ![(1 : ℝ), 1] = 1 ∧
    ((![(2 / 3 : ℝ), 1 / 3] : Fin 2 → ℝ) 0 * (![(1 : ℝ), 1] : Fin 2 → ℝ) 0) ≠
      1 / (Fintype.card (Fin 2) : ℝ) := by
  have hsc : unbalancedDigraphWeight.IsStronglyConnected := by
    rw [Matrix.isStronglyConnected_iff]; intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [unbalancedDigraphWeight_def])
    · exact Relation.ReflTransGen.single (by simp [unbalancedDigraphWeight_def])
    · exact Relation.ReflTransGen.refl
  have hnbal : ¬ unbalancedDigraphWeight.IsWeightBalanced := by
    rw [Matrix.isWeightBalanced_iff]; intro h; have h0 := h 0
    simp [Matrix.outWeight_def, Matrix.inWeight_def, Fin.sum_univ_two,
      unbalancedDigraphWeight_def] at h0
  have hright : unbalancedDigraphWeight.outLaplacian *ᵥ ![(1 : ℝ), 1] = 0 := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.outLaplacian_apply,
        Matrix.outWeight_def, unbalancedDigraphWeight_def]
  have hleft : ![(2 / 3 : ℝ), 1 / 3] ᵥ* unbalancedDigraphWeight.outLaplacian = 0 := by
    ext j; fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.outLaplacian_apply,
        Matrix.outWeight_def, unbalancedDigraphWeight_def] <;> ring
  have hnorm : ![(2 / 3 : ℝ), 1 / 3] ⬝ᵥ ![(1 : ℝ), 1] = 1 := by
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨hsc, hnbal, hright, hleft, hnorm, by norm_num⟩

/-! #### Note 3: Negative off-diagonal pseudoinverse entry & arctan phase (Equations (11)–(12)) -/

/-- Explicit Moore–Penrose pseudoinverse candidate `(1 / 9) • ![![5, -1, -4], ![-1, 2, -1],
![-4, -1, 5]]` for the Laplacian of the 3-node unweighted path graph `P₃`. -/
noncomputable def path3LaplacianPinvMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 9 : ℝ) • Matrix.of ![![5, -1, -4], ![-1, 2, -1], ![-4, -1, 5]]

/-- Definitional equation for `path3LaplacianPinvMatrix`. -/
theorem path3LaplacianPinvMatrix_def :
    path3LaplacianPinvMatrix =
      (1 / 9 : ℝ) • Matrix.of ![![5, -1, -4], ![-1, 2, -1], ![-4, -1, 5]] := by
  unfold path3LaplacianPinvMatrix; rfl

private lemma path3_laplacian_eq :
    (SimpleGraph.WeightedGraph.ofSimpleGraph (SimpleGraph.pathGraph 3)).laplacian =
      Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]] := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by rw [SimpleGraph.pathGraph_adj]; left; rfl
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by rw [SimpleGraph.pathGraph_adj]; left; rfl
  have h02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by rw [SimpleGraph.pathGraph_adj]; decide
  have h20 : ¬ (SimpleGraph.pathGraph 3).Adj 2 0 := by rw [SimpleGraph.pathGraph_adj]; decide
  let P3 := SimpleGraph.WeightedGraph.ofSimpleGraph (SimpleGraph.pathGraph 3)
  have w01 : P3.weight 0 1 = 1 := SimpleGraph.WeightedGraph.ofSimpleGraph_weight_of_adj h01
  have w10 : P3.weight 1 0 = 1 := SimpleGraph.WeightedGraph.ofSimpleGraph_weight_of_adj h01.symm
  have w12 : P3.weight 1 2 = 1 := SimpleGraph.WeightedGraph.ofSimpleGraph_weight_of_adj h12
  have w21 : P3.weight 2 1 = 1 := SimpleGraph.WeightedGraph.ofSimpleGraph_weight_of_adj h12.symm
  have w02 : P3.weight 0 2 = 0 := SimpleGraph.WeightedGraph.ofSimpleGraph_weight_of_not_adj h02
  have w20 : P3.weight 2 0 = 0 := SimpleGraph.WeightedGraph.ofSimpleGraph_weight_of_not_adj h20
  ext i j; change P3.laplacian i j = _
  rw [SimpleGraph.WeightedGraph.laplacian_def, Matrix.outLaplacian_apply, Matrix.outWeight_def]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three, SimpleGraph.WeightedGraph.weightMatrix_apply,
      SimpleGraph.WeightedGraph.weight_self, w01, w10, w12, w21, w02, w20]

/-- Exact Moore–Penrose pseudoinverse of the unweighted 3-node path graph Laplacian `P₃.laplacian`
certified via the four Penrose equations (`Matrix.pinv_eq_iff_isMoorePenroseInverse`). -/
theorem path3_laplacian_pinv :
    (SimpleGraph.WeightedGraph.ofSimpleGraph (SimpleGraph.pathGraph 3)).laplacian.pinv =
      path3LaplacianPinvMatrix := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff,
    path3_laplacian_eq, path3LaplacianPinvMatrix_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Off-diagonal entry `(0, 2)` of `P₃.laplacian.pinv` is strictly negative (`-4 / 9 < 0`). -/
theorem path3_laplacian_pinv_zero_two :
    (SimpleGraph.WeightedGraph.ofSimpleGraph (SimpleGraph.pathGraph 3)).laplacian.pinv 0 2 =
      -(4 / 9 : ℝ) := by
  rw [path3_laplacian_pinv, path3LaplacianPinvMatrix_def]; simp; norm_num

/-- Counterexample for negative off-diagonal pseudoinverse entries in the single-argument arctan
phase rewrite: on the connected unweighted 3-node path graph `P₃` with `b₀ = 1`, `ω₀ = 1`, probed
node `i = 0`, measured node `j = 2`, and `t = 0`:
1. `P₃.laplacian.pinv 0 2 = -4 / 9 < 0`;
2. the true post-transient response `asymptoticResponse P₃.laplacian 1 1 0 2 0` equals `0`
   (matching the sign-unrestricted `responsePhaseGeneral` formula);
3. the single-argument arctan phase formula `responsePhase` evaluates to `2 / 3 ≠ 0`. -/
theorem erratum_negativePinv_phase_ne :
    let P3 := SimpleGraph.WeightedGraph.ofSimpleGraph (SimpleGraph.pathGraph 3)
    P3.laplacian.pinv 0 2 = -(4 / 9 : ℝ) ∧
    P3.laplacian.pinv 0 2 < 0 ∧
    asymptoticResponse P3.laplacian 1 1 0 2 0 = 0 ∧
    1 / ((Fintype.card (Fin 3) : ℝ) * 1) +
        responseAmplitude P3.laplacian 1 1 0 2 *
          Real.sin (1 * 0 - responsePhaseGeneral P3.laplacian 1 0 2) = 0 ∧
    1 / ((Fintype.card (Fin 3) : ℝ) * 1) +
        responseAmplitude P3.laplacian 1 1 0 2 *
          Real.sin (1 * 0 - responsePhase P3.laplacian 1 0 2) = (2 / 3 : ℝ) ∧
    1 / ((Fintype.card (Fin 3) : ℝ) * 1) +
        responseAmplitude P3.laplacian 1 1 0 2 *
          Real.sin (1 * 0 - responsePhase P3.laplacian 1 0 2) ≠
      asymptoticResponse P3.laplacian 1 1 0 2 0 := by
  dsimp only
  let P3 := SimpleGraph.WeightedGraph.ofSimpleGraph (SimpleGraph.pathGraph 3)
  have hpinv : P3.laplacian.pinv 0 2 = -(4 / 9 : ℝ) := path3_laplacian_pinv_zero_two
  have hneg : P3.laplacian.pinv 0 2 < 0 := by rw [hpinv]; norm_num
  have hasymp : asymptoticResponse P3.laplacian 1 1 0 2 0 = 0 := by simp [asymptoticResponse_def]
  have hsqrt25_9 : Real.sqrt (25 / 9 : ℝ) = 5 / 3 := by
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3) using 2; norm_num
  have hsqrt25_16 : Real.sqrt (25 / 16 : ℝ) = 5 / 4 := by
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4) using 2; norm_num
  have hamp : responseAmplitude P3.laplacian 1 1 0 2 = 5 / 9 := by
    rw [responseAmplitude_def, hpinv]; simp only [Fintype.card_fin, Nat.cast_ofNat]
    have h1 : (-(4 / 9 : ℝ) * 3 * 1) ^ 2 + 1 = 25 / 9 := by norm_num
    rw [h1, hsqrt25_9]; norm_num
  have hgen : 1 / ((Fintype.card (Fin 3) : ℝ) * 1) +
      responseAmplitude P3.laplacian 1 1 0 2 *
        Real.sin (1 * 0 - responsePhaseGeneral P3.laplacian 1 0 2) = 0 := by
    rw [hamp, responsePhaseGeneral_def, hpinv]
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_zero, zero_sub]
    have harg : -(Real.pi / 2 - Real.arctan (-(4 / 9 : ℝ) * 3 * 1)) =
        Real.arctan (-(4 / 3 : ℝ)) - Real.pi / 2 := by ring_nf
    rw [harg, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_arctan]
    have h1 : 1 + (-(4 / 3 : ℝ)) ^ 2 = 25 / 9 := by norm_num
    rw [h1, hsqrt25_9]; norm_num
  have hbad : 1 / ((Fintype.card (Fin 3) : ℝ) * 1) +
      responseAmplitude P3.laplacian 1 1 0 2 *
        Real.sin (1 * 0 - responsePhase P3.laplacian 1 0 2) = (2 / 3 : ℝ) := by
    rw [hamp, responsePhase_def, hpinv]
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_zero, zero_sub, Real.sin_neg]
    have hinv : (-(4 / 9 : ℝ) * 3 * 1)⁻¹ = -(3 / 4 : ℝ) := by norm_num
    rw [hinv, Real.sin_arctan]
    have h1 : 1 + (-(3 / 4 : ℝ)) ^ 2 = 25 / 16 := by norm_num
    rw [h1, hsqrt25_16]; norm_num
  refine ⟨hpinv, hneg, hasymp, hgen, hbad, ?_⟩
  rw [hbad, hasymp]; norm_num

end Papers.arxiv_2009_03824
