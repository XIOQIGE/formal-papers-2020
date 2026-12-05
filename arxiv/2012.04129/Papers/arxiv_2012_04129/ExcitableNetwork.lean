/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin and Claire M. Postlethwaite, "Excitable Networks for Finite State Computation with
Continuous Time Recurrent Neural Networks", arXiv:2012.04129v1, https://arxiv.org/abs/2012.04129.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Dynamics.Flow.Stable

import Mathlib.Topology.MetricSpace.Basic

/-!
# Excitable Networks and Graph Realizations for Continuous-Time Flows

This module formalizes the graph-theoretic admissibility conditions from Section 2 and the
dynamical definitions of excitable connections, connection thresholds, excitable networks,
graph realizations, and almost complete realizations from Appendix A and Section 4 of
Peter Ashwin and Claire M. Postlethwaite (`arXiv:2012.04129`).

We build directly on canonical `Mathlib` and `PaperLib` digraph primitives (`Digraph`,
`Digraph.IsLoopless`, `Digraph.IsOriented`, `Digraph.adjMatrix`) and `Mathlib`/`TauCeti` flow
primitives (`Flow`, `IsForwardInvariant`, `Flow.stableSet`).

## Main declarations

- **Admissible directed graphs (Section 2 & Section 3.4)**:
  `Papers.«arxiv-2012.04129».HasNoDeltaCliques`,
  `Papers.«arxiv-2012.04129».IsAdmissibleGraph`, `Papers.«arxiv-2012.04129».IsSinkFree`,
  and adjacency-matrix equivalences `isLoopless_iff_adjMatrix`,
  `isOriented_iff_adjMatrix`, `hasNoDeltaCliques_iff_adjMatrix`.
- **Stability and excitable networks (`app:networks`, `sec:method`, `sec:discuss`)**:
  `Papers.«arxiv-2012.04129».IsStableEquilibrium`,
  `Papers.«arxiv-2012.04129».HasExcitableConnection`,
  `Papers.«arxiv-2012.04129».connectionThreshold`,
  `Papers.«arxiv-2012.04129».connectionThreshold_le`,
  `Papers.«arxiv-2012.04129».connectionThreshold_nonneg`,
  `Papers.«arxiv-2012.04129».excitableNetwork`,
  `Papers.«arxiv-2012.04129».IsRealisingNetwork`,
  `Papers.«arxiv-2012.04129».IsBidirectionalRealisingNetwork`,
  `Papers.«arxiv-2012.04129».not_isBidirectionalRealisingNetwork_of_nonedge_connection`,
  `Papers.«arxiv-2012.04129».IsAlmostCompleteRealisation`,
  `Papers.«arxiv-2012.04129».exists_hasExcitableConnection_of_isSinkFree`.
- **Invariance and equilibrium structure**:
  `Papers.«arxiv-2012.04129».isForwardInvariant_excitableNetwork`,
  `Papers.«arxiv-2012.04129».mem_excitableNetwork_self`,
  `Papers.«arxiv-2012.04129».eq_of_mem_excitableNetwork_of_fixed`,
  `Papers.«arxiv-2012.04129».isRealisingNetwork_excitableNetwork`.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`:
- Section 2: graph assumptions (`Digraph.IsLoopless`, `Digraph.IsOriented`, `HasNoDeltaCliques`)
  and realization definition.
- Section 3.4: sink-free digraph condition (`IsSinkFree`).
- Appendix A: excitable connection, threshold $\delta_{\mathrm{th}}$,
  excitable network $\Sigma_E$, and graph realization.
- Section 4 (Conjecture 1): almost complete realization.

## Formalization notes

See `README.md#formalization-notes` regarding the directional vs. bidirectional ("if only if")
phrasing of graph realization between Section 2 and Appendix A (`IsBidirectionalRealisingNetwork`).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2012_04129

/-! ### Graph admissibility conditions (Section 2) -/

section GraphAssumptions

variable {V : Type*}

/-- A directed graph has no $\Delta$-cliques if there do not exist vertices `i, j, k` with
directed edges `i → j`, `i → k`, and `j → k` (`a_{ij} a_{ik} a_{jk} = 0`). -/
def HasNoDeltaCliques (G : Digraph V) : Prop :=
  ∀ i j k : V, ¬ (G.Adj i j ∧ G.Adj i k ∧ G.Adj j k)

/-- Definitional equality for `HasNoDeltaCliques`. -/
lemma hasNoDeltaCliques_def (G : Digraph V) :
    HasNoDeltaCliques G = (∀ i j k : V, ¬ (G.Adj i j ∧ G.Adj i k ∧ G.Adj j k)) :=
  rfl

/-- Characterization of `HasNoDeltaCliques`. -/
@[simp, grind =]
lemma hasNoDeltaCliques_iff {G : Digraph V} :
    HasNoDeltaCliques G ↔ ∀ i j k : V, ¬ (G.Adj i j ∧ G.Adj i k ∧ G.Adj j k) :=
  Iff.rfl

/-- Combined graph hypothesis of Theorem 1: `G` has no loops of order one (`G.IsLoopless`), no
loops of order two (`G.IsOriented`), and no $\Delta$-cliques (`HasNoDeltaCliques G`). -/
structure IsAdmissibleGraph (G : Digraph V) : Prop where
  /-- No loops of order one (`a_{ii} = 0`). -/
  isLoopless : G.IsLoopless
  /-- No loops of order two (`a_{ij} a_{ji} = 0`). -/
  isOriented : G.IsOriented
  /-- No $\Delta$-cliques (`a_{ij} a_{ik} a_{jk} = 0`). -/
  noDeltaCliques : HasNoDeltaCliques G

/-- Characterization of `IsAdmissibleGraph`. -/
@[simp, grind =]
lemma isAdmissibleGraph_iff {G : Digraph V} :
    IsAdmissibleGraph G ↔ G.IsLoopless ∧ G.IsOriented ∧ HasNoDeltaCliques G :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Construct `IsAdmissibleGraph` directly from `G.IsOriented` and `HasNoDeltaCliques G`
(since every oriented digraph is automatically loopless). -/
lemma isAdmissibleGraph_of_isOriented {G : Digraph V} (hor : G.IsOriented)
    (hdelta : HasNoDeltaCliques G) : IsAdmissibleGraph G where
  isLoopless := hor.isLoopless
  isOriented := hor
  noDeltaCliques := hdelta

/-- A directed graph is sink-free (has no feed-forward dead ends, Section 3.4) if every vertex has
at least one outgoing directed edge (`∀ i, ∃ j, G.Adj i j`). -/
def IsSinkFree (G : Digraph V) : Prop :=
  ∀ i : V, ∃ j : V, G.Adj i j

/-- Definitional equality for `IsSinkFree`. -/
lemma isSinkFree_def (G : Digraph V) :
    IsSinkFree G = (∀ i : V, ∃ j : V, G.Adj i j) :=
  rfl

/-- Characterization of `IsSinkFree`. -/
@[simp, grind =]
lemma isSinkFree_iff {G : Digraph V} :
    IsSinkFree G ↔ ∀ i : V, ∃ j : V, G.Adj i j :=
  Iff.rfl

/-- Equivalence between `G.IsLoopless` and `G.adjMatrix ℝ i i = 0` for all `i`. -/
lemma isLoopless_iff_adjMatrix {G : Digraph V} :
    G.IsLoopless ↔ ∀ i : V, G.adjMatrix ℝ i i = 0 := by
  classical
  simp [Digraph.isLoopless_iff, Digraph.adjMatrix_apply]

/-- Equivalence between `G.IsOriented` and `G.adjMatrix ℝ i j * G.adjMatrix ℝ j i = 0` for all
`i, j`. -/
lemma isOriented_iff_adjMatrix {G : Digraph V} :
    G.IsOriented ↔ ∀ i j : V, G.adjMatrix ℝ i j * G.adjMatrix ℝ j i = 0 := by
  classical
  constructor
  · intro h i j
    by_cases hij : G.Adj i j
    · have hji : ¬ G.Adj j i := h hij
      simp [Digraph.adjMatrix_apply, hij, hji]
    · simp [Digraph.adjMatrix_apply, hij]
  · intro h i j hij hji
    have := h i j
    simp [Digraph.adjMatrix_apply, hij, hji] at this

/-- Equivalence between `HasNoDeltaCliques G` and
`G.adjMatrix ℝ i j * G.adjMatrix ℝ i k * G.adjMatrix ℝ j k = 0` for all `i, j, k`. -/
lemma hasNoDeltaCliques_iff_adjMatrix {G : Digraph V} :
    HasNoDeltaCliques G ↔
      ∀ i j k : V, G.adjMatrix ℝ i j * G.adjMatrix ℝ i k * G.adjMatrix ℝ j k = 0 := by
  classical
  constructor
  · intro h i j k
    by_cases hij : G.Adj i j
    · by_cases hik : G.Adj i k
      · have hjk : ¬ G.Adj j k := fun hjk ↦ h i j k ⟨hij, hik, hjk⟩
        simp [Digraph.adjMatrix_apply, hij, hik, hjk]
      · simp [Digraph.adjMatrix_apply, hik]
    · simp [Digraph.adjMatrix_apply, hij]
  · intro h i j k ⟨hij, hik, hjk⟩
    have := h i j k
    simp [Digraph.adjMatrix_apply, hij, hik, hjk] at this

end GraphAssumptions

/-! ### Excitable connections, thresholds, and network realizations (Appendix A & Section 4) -/

section ExcitableNetworks

variable {X : Type*} [PseudoMetricSpace X]

/-- An equilibrium `ξ` of a real flow `Φ` is (Lyapunov and asymptotically) stable if it is fixed
by `Φ` at all times, every open ball around `ξ` contains a positively invariant neighborhood of `ξ`,
and trajectories starting near `ξ` converge to `ξ` in forward time. -/
def IsStableEquilibrium (Φ : Flow ℝ X) (ξ : X) : Prop :=
  (∀ t : ℝ, Φ t ξ = ξ) ∧
    ∀ ε > 0, ∃ η > 0, ∀ x ∈ ball ξ η, (∀ t : ℝ, 0 ≤ t → Φ t x ∈ ball ξ ε) ∧ x ∈ Φ.stableSet ξ

/-- Definitional equality for `IsStableEquilibrium`. -/
lemma isStableEquilibrium_def (Φ : Flow ℝ X) (ξ : X) :
    IsStableEquilibrium Φ ξ =
      ((∀ t : ℝ, Φ t ξ = ξ) ∧
        ∀ ε > 0, ∃ η > 0, ∀ x ∈ ball ξ η,
          (∀ t : ℝ, 0 ≤ t → Φ t x ∈ ball ξ ε) ∧ x ∈ Φ.stableSet ξ) :=
  rfl

/-- An excitable connection of amplitude `δ > 0` from `ξᵢ` to `ξⱼ` means that the open `δ`-ball
around `ξᵢ` meets the stable set `W^s(ξⱼ)` (`B_δ(ξᵢ) ∩ W^s(ξⱼ) ≠ ∅`). -/
def HasExcitableConnection (Φ : Flow ℝ X) (ξᵢ ξⱼ : X) (δ : ℝ) : Prop :=
  (ball ξᵢ δ ∩ Φ.stableSet ξⱼ).Nonempty

/-- Definitional equality for `HasExcitableConnection`. -/
lemma hasExcitableConnection_def (Φ : Flow ℝ X) (ξᵢ ξⱼ : X) (δ : ℝ) :
    HasExcitableConnection Φ ξᵢ ξⱼ δ = (ball ξᵢ δ ∩ Φ.stableSet ξⱼ).Nonempty :=
  rfl

/-- Characterization of `HasExcitableConnection`. -/
@[simp, grind =]
lemma hasExcitableConnection_iff {Φ : Flow ℝ X} {ξᵢ ξⱼ : X} {δ : ℝ} :
    HasExcitableConnection Φ ξᵢ ξⱼ δ ↔ ∃ x ∈ ball ξᵢ δ, x ∈ Φ.stableSet ξⱼ :=
  Iff.rfl

/-- Monotonicity of `HasExcitableConnection` in the amplitude `δ`. -/
lemma HasExcitableConnection.mono {Φ : Flow ℝ X} {ξᵢ ξⱼ : X} {δ δ' : ℝ}
    (h : HasExcitableConnection Φ ξᵢ ξⱼ δ) (hδ : δ ≤ δ') :
    HasExcitableConnection Φ ξᵢ ξⱼ δ' := by
  rcases h with ⟨x, hx₁, hx₂⟩
  exact ⟨x, ball_subset_ball hδ hx₁, hx₂⟩

/-- Threshold amplitude `δ_th = inf {δ > 0 | B_δ(ξᵢ) ∩ W^s(ξⱼ) ≠ ∅}` of an excitable
connection from `ξᵢ` to `ξⱼ`. -/
noncomputable def connectionThreshold (Φ : Flow ℝ X) (ξᵢ ξⱼ : X) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ HasExcitableConnection Φ ξᵢ ξⱼ δ}

/-- Definitional equality for `connectionThreshold`. -/
lemma connectionThreshold_def (Φ : Flow ℝ X) (ξᵢ ξⱼ : X) :
    connectionThreshold Φ ξᵢ ξⱼ = sInf {δ : ℝ | 0 < δ ∧ HasExcitableConnection Φ ξᵢ ξⱼ δ} :=
  rfl

/-- If an excitable connection exists at amplitude `δ > 0`, then `connectionThreshold ≤ δ`. -/
lemma connectionThreshold_le {Φ : Flow ℝ X} {ξᵢ ξⱼ : X} {δ : ℝ}
    (hpos : 0 < δ) (hconn : HasExcitableConnection Φ ξᵢ ξⱼ δ) :
    connectionThreshold Φ ξᵢ ξⱼ ≤ δ :=
  csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨hpos, hconn⟩

/-- `connectionThreshold` is nonnegative. -/
lemma connectionThreshold_nonneg {Φ : Flow ℝ X} {ξᵢ ξⱼ : X} :
    0 ≤ connectionThreshold Φ ξᵢ ξⱼ :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- The excitable network `Σ_E` of amplitude `δ > 0` associated to a set of equilibria `E`:
`Σ_E = ⋃ ξᵢ, ξⱼ ∈ E, {Φ_t(x) | x ∈ B_δ(ξᵢ), t > 0} ∩ W^s(ξⱼ)` (Appendix A). -/
def excitableNetwork (Φ : Flow ℝ X) (E : Set X) (δ : ℝ) : Set X :=
  ⋃ ξᵢ ∈ E, ⋃ ξⱼ ∈ E, {y : X | ∃ x ∈ ball ξᵢ δ, ∃ t > 0, Φ t x = y} ∩ Φ.stableSet ξⱼ

/-- Definitional equality for `excitableNetwork`. -/
lemma excitableNetwork_def (Φ : Flow ℝ X) (E : Set X) (δ : ℝ) :
    excitableNetwork Φ E δ =
      ⋃ ξᵢ ∈ E, ⋃ ξⱼ ∈ E, {y : X | ∃ x ∈ ball ξᵢ δ, ∃ t > 0, Φ t x = y} ∩ Φ.stableSet ξⱼ :=
  rfl

/-- Characterization of membership in `excitableNetwork`. -/
@[simp, grind =]
lemma mem_excitableNetwork_iff {Φ : Flow ℝ X} {E : Set X} {δ : ℝ} {y : X} :
    y ∈ excitableNetwork Φ E δ ↔
      ∃ ξᵢ ∈ E, ∃ ξⱼ ∈ E,
        (∃ x ∈ ball ξᵢ δ, ∃ t > 0, Φ t x = y) ∧ y ∈ Φ.stableSet ξⱼ := by
  simp only [excitableNetwork, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨ξᵢ, hξᵢ, ξⱼ, hξⱼ, hy1, hy2⟩
    exact ⟨ξᵢ, hξᵢ, ξⱼ, hξⱼ, hy1, hy2⟩
  · rintro ⟨ξᵢ, hξᵢ, ξⱼ, hξⱼ, hy1, hy2⟩
    exact ⟨ξᵢ, hξᵢ, ξⱼ, hξⱼ, hy1, hy2⟩

/-- `excitableNetwork Φ E δ` is forward invariant (`IsForwardInvariant Φ`) under `Φ`. -/
lemma isForwardInvariant_excitableNetwork (Φ : Flow ℝ X) (E : Set X) (δ : ℝ) :
    IsForwardInvariant Φ (excitableNetwork Φ E δ) := by
  intro s hs y hy
  rw [mem_excitableNetwork_iff] at hy ⊢
  rcases hy with ⟨ξᵢ, hξᵢ, ξⱼ, hξⱼ, ⟨x, hx, t, ht, rfl⟩, hys⟩
  refine ⟨ξᵢ, hξᵢ, ξⱼ, hξⱼ, ⟨x, hx, t + s, by linarith, by rw [← Φ.map_add, add_comm]⟩, ?_⟩
  exact Flow.isInvariant_stableSet Φ ξⱼ s hys

/-- Any equilibrium `ξ ∈ E` lies in `excitableNetwork Φ E δ` for `δ > 0`. -/
lemma mem_excitableNetwork_self {Φ : Flow ℝ X} {E : Set X} {δ : ℝ} {ξ : X}
    (hδ : 0 < δ) (hξ : ξ ∈ E) (hfix : ∀ t : ℝ, Φ t ξ = ξ) :
    ξ ∈ excitableNetwork Φ E δ := by
  rw [mem_excitableNetwork_iff]
  refine ⟨ξ, hξ, ξ, hξ, ⟨ξ, mem_ball_self hδ, 1, zero_lt_one, hfix 1⟩, ?_⟩
  rw [Flow.mem_stableSet]
  simpa [hfix] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ξ) atTop (𝓝 ξ))

/-- In a Hausdorff space, any fixed point lying in `excitableNetwork Φ E δ` belongs to `E`. -/
lemma eq_of_mem_excitableNetwork_of_fixed [T2Space X] {Φ : Flow ℝ X} {E : Set X} {δ : ℝ} {y : X}
    (hy : y ∈ excitableNetwork Φ E δ) (hfix : ∀ t : ℝ, Φ t y = y) : y ∈ E := by
  rw [mem_excitableNetwork_iff] at hy
  rcases hy with ⟨_, _, ξⱼ, hξⱼ, _, hys⟩
  have h1 : Tendsto (fun t ↦ Φ t y) atTop (𝓝 y) := by
    simp [hfix]
  have h2 : Tendsto (fun t ↦ Φ t y) atTop (𝓝 ξⱼ) := Flow.mem_stableSet.1 hys
  exact (tendsto_nhds_unique h1 h2) ▸ hξⱼ

/-- Realization of a directed graph `G` by a forward-invariant set `S` of amplitude `δ > 0`
(Section 2): there is an injective assignment `ξ : V → X` of stable equilibria in `S`
exhausting the equilibria in `S`, and every directed edge `i → j` in `G` has an excitable
connection of amplitude `δ` in `S` from `ξ i` to `ξ j`. -/
structure IsRealisingNetwork {V : Type*} (Φ : Flow ℝ X) (S : Set X) (G : Digraph V) (δ : ℝ)
    (ξ : V → X) : Prop where
  /-- Positive amplitude `δ > 0`. -/
  delta_pos : 0 < δ
  /-- `S` is forward invariant under `Φ`. -/
  forwardInvariant : IsForwardInvariant Φ S
  /-- Distinct vertices correspond to distinct equilibria. -/
  inj : Function.Injective ξ
  /-- Every vertex corresponds to a stable equilibrium in `S`. -/
  stableEq : ∀ i : V, ξ i ∈ S ∧ IsStableEquilibrium Φ (ξ i)
  /-- Every equilibrium in `S` corresponds to a vertex of `G`. -/
  uniqueEq : ∀ x ∈ S, (∀ t : ℝ, Φ t x = x) → ∃ i : V, x = ξ i
  /-- Every edge of `G` is realized by an excitable connection of amplitude `δ` inside `S`. -/
  edgeConn : ∀ i j : V, G.Adj i j →
    ∃ x ∈ ball (ξ i) δ, (∀ t : ℝ, 0 < t → Φ t x ∈ S) ∧ x ∈ Φ.stableSet (ξ j)

/-- Bidirectional ("if only if", Appendix A line 841) graph realization, additionally requiring
that no distinct non-edge pair `i ≠ j` has an excitable connection of amplitude `δ`. -/
structure IsBidirectionalRealisingNetwork {V : Type*} (Φ : Flow ℝ X) (S : Set X) (G : Digraph V)
    (δ : ℝ) (ξ : V → X) : Prop extends IsRealisingNetwork Φ S G δ ξ where
  /-- Absence of connections for distinct non-edges. -/
  noExtraConn : ∀ i j : V, i ≠ j → HasExcitableConnection Φ (ξ i) (ξ j) δ → G.Adj i j

/-- Any excitable connection of amplitude `δ` between distinct equilibria `ξ i` and `ξ j` with
`¬ G.Adj i j` refutes `IsBidirectionalRealisingNetwork` on any invariant set `S`. -/
lemma not_isBidirectionalRealisingNetwork_of_nonedge_connection {V : Type*} {Φ : Flow ℝ X}
    {S : Set X} {G : Digraph V} {δ : ℝ} {ξ : V → X} {i j : V} (hne : i ≠ j)
    (hnoadj : ¬ G.Adj i j) (hconn : HasExcitableConnection Φ (ξ i) (ξ j) δ) :
    ¬ IsBidirectionalRealisingNetwork Φ S G δ ξ :=
  fun hbi ↦ hnoadj (hbi.noExtraConn i j hne hconn)

/-- Almost complete realization (Section 2.1 & Section 4, Conjecture 1): the excitable network
`excitableNetwork Φ (range ξ) δ` realizes `G` at amplitude `δ` and the union of `δ`-balls around
the equilibria minus `excitableNetwork Φ (range ξ) δ` has measure zero. -/
structure IsAlmostCompleteRealisation {V : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Φ : Flow ℝ X) (G : Digraph V) (δ : ℝ)
    (ξ : V → X) : Prop extends IsRealisingNetwork Φ (excitableNetwork Φ (range ξ) δ) G δ ξ where
  /-- Almost every point in `⋃ i, B_δ(ξᵢ)` lies in `excitableNetwork Φ (range ξ) δ`. -/
  ae_mem : μ ((⋃ i : V, ball (ξ i) δ) \ excitableNetwork Φ (range ξ) δ) = 0

/-- In a realizing network of a sink-free graph, every vertex equilibrium admits at least one
outgoing excitable connection inside `S` to another vertex equilibrium. -/
lemma exists_hasExcitableConnection_of_isSinkFree {V : Type*} {Φ : Flow ℝ X} {S : Set X}
    {G : Digraph V} {δ : ℝ} {ξ : V → X} (hreal : IsRealisingNetwork Φ S G δ ξ)
    (hsf : IsSinkFree G) (i : V) :
    ∃ j : V, G.Adj i j ∧ HasExcitableConnection Φ (ξ i) (ξ j) δ := by
  obtain ⟨j, hij⟩ := hsf i
  obtain ⟨x, hxball, _, hxs⟩ := hreal.edgeConn i j hij
  exact ⟨j, hij, x, hxball, hxs⟩

/-- Canonical realization theorem for `excitableNetwork Φ (range ξ) δ`: whenever `ξ` is an
injective family of stable equilibria and every edge `i → j` satisfies
`HasExcitableConnection Φ (ξ i) (ξ j) δ`, `excitableNetwork Φ (range ξ) δ` is a forward-invariant
excitable network realizing `G`. -/
lemma isRealisingNetwork_excitableNetwork [T2Space X] {V : Type*} {Φ : Flow ℝ X}
    {G : Digraph V} {δ : ℝ} {ξ : V → X} (hδ : 0 < δ) (hinj : Function.Injective ξ)
    (hstab : ∀ i : V, IsStableEquilibrium Φ (ξ i))
    (hconn : ∀ i j : V, G.Adj i j → HasExcitableConnection Φ (ξ i) (ξ j) δ) :
    IsRealisingNetwork Φ (excitableNetwork Φ (range ξ) δ) G δ ξ where
  delta_pos := hδ
  forwardInvariant := isForwardInvariant_excitableNetwork Φ (range ξ) δ
  inj := hinj
  stableEq i := ⟨mem_excitableNetwork_self hδ (mem_range_self i) (hstab i).1, hstab i⟩
  uniqueEq x hx hfix := by
    have hmem := eq_of_mem_excitableNetwork_of_fixed hx hfix
    rcases hmem with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  edgeConn i j hij := by
    rcases hconn i j hij with ⟨x, hxball, hxs⟩
    refine ⟨x, hxball, fun t ht ↦ ?_, hxs⟩
    rw [mem_excitableNetwork_iff]
    refine ⟨ξ i, mem_range_self i, ξ j, mem_range_self j, ⟨x, hxball, t, ht, rfl⟩, ?_⟩
    exact Flow.isInvariant_stableSet Φ (ξ j) t hxs

end ExcitableNetworks

end Papers.arxiv_2012_04129
