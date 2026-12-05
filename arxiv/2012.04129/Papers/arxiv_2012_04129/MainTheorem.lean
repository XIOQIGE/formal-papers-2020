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

public import Papers.arxiv_2012_04129.CTRNN

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Realization of Admissible Directed Graphs by Piecewise-Affine CTRNNs (Theorem 1 & Appendix B.1)

This module formalizes Theorem 1 and Appendix B.1 of
Peter Ashwin and Claire M. Postlethwaite (`arXiv:2012.04129`).

For any directed graph `G` on `Fin N` with no loops of order one, no loops of order two, and no
$\Delta$-cliques, and any `0 < δ < 1/2`, we construct an explicit nonempty open parameter set
`excitableParamOpen δ ⊆ EuclideanSpace ℝ (Fin 6)` containing the canonical parameter vector
`defaultParams δ` (`ε = δ / 8, θ = 1 / 2, w_s = 1, w_t = 0, w_p = 1 / 2 - δ / 2,
w_m = -1 / 2 - δ / 2`) such that for every `w ∈ excitableParamOpen δ`, the input-free CTRNN flow
with piecewise-affine activation `phiP` and weight matrix `ctrnnWeight G w_s w_m w_t w_p` contains a
forward-invariant excitable network realizing `G` at threshold `δ`.

## Main declarations

- `Papers.«arxiv-2012.04129».CTRNNParams`, `Papers.«arxiv-2012.04129».defaultParams`,
  `Papers.«arxiv-2012.04129».smoothDefaultParams`, `Papers.«arxiv-2012.04129».paramsToVec`,
  `Papers.«arxiv-2012.04129».vecToParams`: parameter records and six-dimensional Euclidean
  parameter vectors $(\epsilon, \theta, w_s, w_m, w_t, w_p)$.
- `Papers.«arxiv-2012.04129».equilibriumVec`, `Papers.«arxiv-2012.04129».sinkRegion`,
  `Papers.«arxiv-2012.04129».transitionRegion`: explicit stable equilibria $\xi_k(p)$, linear
  sink regions $\mathcal{R}_k$, and transition corridor
  $\mathcal{T}_{kl} = \mathcal{R}_{kl} \cup \mathcal{S}_{kl} \cup \mathcal{R}_l$.
- `Papers.«arxiv-2012.04129».excitableParamOpen`,
  `Papers.«arxiv-2012.04129».isOpen_excitableParamOpen`,
  `Papers.«arxiv-2012.04129».defaultParams_mem_excitableParamOpen`: explicit open parameter set
  $W_{\mathrm{ex}}$.
- `Papers.«arxiv-2012.04129».isStableEquilibrium_equilibriumVec`,
  `Papers.«arxiv-2012.04129».hasFDerivAt_ctrnnField_equilibriumVec`,
  `Papers.«arxiv-2012.04129».theorem_main`: full constructive proof of Theorem 1.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`:
- Section 2.1 (Theorem 1): construction of $\xi_k$, $W_{\mathrm{ex}}$, and Theorem 1.
- Section 2.2: default smooth parameter set.
- Appendix B.1: sink stability, transition corridor $\mathcal{T}_{kl}$, and finite-time entry into
  $\mathcal{R}_l$.

## Formalization notes

See `README.md#formalization-notes` regarding (i) the Appendix B.1 line 1053 inequality
direction on $\dot{y}_l$ along $y_l = \theta + \delta / 4$, and (ii) the Appendix A bidirectional
realization wording (concrete CTRNN counterexample at $\delta = 1 / 5$ in
`DiamondCounterexample.lean`).
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2012_04129

/-! ### 1. Parameters, Linear Sink Equilibria, and Open Parameter Set $W_{\mathrm{ex}}$ -/

section ParametersAndEquilibria

/-- Parameter sextuple `(ε, θ, ws, wm, wt, wp)` for a CTRNN weight matrix and activation. -/
@[ext]
structure CTRNNParams where
  /-- Steepness parameter `ε`. -/
  eps : ℝ
  /-- Activation threshold `θ`. -/
  theta : ℝ
  /-- Self-coupling weight `w_s`. -/
  ws : ℝ
  /-- Outgoing-edge backward weight `w_m`. -/
  wm : ℝ
  /-- Transverse (non-edge) weight `w_t`. -/
  wt : ℝ
  /-- Incoming-edge forward weight `w_p`. -/
  wp : ℝ

/-- Map a six-dimensional Euclidean vector `(ε, θ, w_s, w_m, w_t, w_p)` to `CTRNNParams`. -/
def vecToParams (v : EuclideanSpace ℝ (Fin 6)) : CTRNNParams where
  eps := v 0
  theta := v 1
  ws := v 2
  wm := v 3
  wt := v 4
  wp := v 5

/-- Embed `CTRNNParams` into `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def paramsToVec (p : CTRNNParams) : EuclideanSpace ℝ (Fin 6) :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![p.eps, p.theta, p.ws, p.wm, p.wt, p.wp]

@[simp]
lemma vecToParams_paramsToVec (p : CTRNNParams) : vecToParams (paramsToVec p) = p := by
  ext <;> rfl

@[simp]
lemma vecToParams_apply (v : EuclideanSpace ℝ (Fin 6)) :
    (vecToParams v).eps = v 0 ∧ (vecToParams v).theta = v 1 ∧ (vecToParams v).ws = v 2 ∧
      (vecToParams v).wm = v 3 ∧ (vecToParams v).wt = v 4 ∧ (vecToParams v).wp = v 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit Theorem 1 parameter choice (Section 2.1):
`ε = δ/8`, `θ = 1/2`, `w_s = 1`, `w_t = 0`, `w_p = 1/2 - δ/2`, `w_m = -1/2 - δ/2`. -/
noncomputable def defaultParams (δ : ℝ) : CTRNNParams where
  eps := δ / 8
  theta := 1 / 2
  ws := 1
  wm := -1 / 2 - δ / 2
  wt := 0
  wp := 1 / 2 - δ / 2

/-- Definitional equality for `defaultParams`. -/
lemma defaultParams_def (δ : ℝ) :
    defaultParams δ =
      { eps := δ / 8, theta := 1 / 2, ws := 1, wm := -1 / 2 - δ / 2, wt := 0,
        wp := 1 / 2 - δ / 2 } :=
  rfl

/-- Default parameter set from Section 2.2, obtained from `defaultParams`
at `δ = 0.4 = 2 / 5`: `ε = 0.05`, `θ = 0.5`, `w_s = 1`, `w_m = -0.7`, `w_p = 0.3`, `w_t = 0`. -/
noncomputable def smoothDefaultParams : CTRNNParams :=
  defaultParams (2 / 5)

/-- Explicit coordinate values of `smoothDefaultParams` matching Section 2.2. -/
lemma smoothDefaultParams_values :
    smoothDefaultParams.eps = (0.05 : ℝ) ∧ smoothDefaultParams.theta = (0.5 : ℝ) ∧
      smoothDefaultParams.ws = 1 ∧ smoothDefaultParams.wm = (-0.7 : ℝ) ∧
      smoothDefaultParams.wt = 0 ∧ smoothDefaultParams.wp = (0.3 : ℝ) := by
  simp only [smoothDefaultParams, defaultParams_def]
  norm_num

/-- Explicit `N`-cell equilibrium point `ξ_k` (Appendix B.1) associated to vertex `k` and
parameters `p`: `ξ_k j = ctrnnWeight G p.ws p.wm p.wt p.wp j k`. -/
noncomputable def equilibriumVec {N : ℕ} (G : Digraph (Fin N)) (p : CTRNNParams) (k : Fin N) :
    EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun j ↦ ctrnnWeight G p.ws p.wm p.wt p.wp j k

/-- Coordinate evaluation of `equilibriumVec`. -/
@[simp]
lemma equilibriumVec_apply {N : ℕ} (G : Digraph (Fin N)) (p : CTRNNParams) (k j : Fin N) :
    equilibriumVec G p k j = ctrnnWeight G p.ws p.wm p.wt p.wp j k :=
  rfl

/-- Under `G.IsLoopless` and `G.IsOriented`, `equilibriumVec G p k` matches the Active, Leading,
Trailing, and Disconnected values (Appendix B.1). -/
lemma equilibriumVec_cases {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) (p : CTRNNParams) (k j : Fin N) :
    (j = k → equilibriumVec G p k j = p.ws) ∧
    (G.Adj k j → equilibriumVec G p k j = p.wp) ∧
    (G.Adj j k → equilibriumVec G p k j = p.wm) ∧
    (j ≠ k → ¬ G.Adj k j → ¬ G.Adj j k → equilibriumVec G p k j = p.wt) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hjk; rw [hjk]; exact ctrnnWeight_diag h1 p.ws p.wm p.wt p.wp k
  · intro hkj; exact ctrnnWeight_incoming h1 h2 p.ws p.wm p.wt p.wp hkj
  · intro hjk; exact ctrnnWeight_outgoing h1 h2 p.ws p.wm p.wt p.wp hjk
  · intro hne hkj hjk; exact ctrnnWeight_disjoint p.ws p.wm p.wt p.wp hne hjk hkj

/-- Linear sink region `\mathcal{R}_k` around `ξ_k`: coordinate `k` lies strictly above `θ + 2ε`
and every other coordinate `j ≠ k` lies strictly below `θ - 2ε`. -/
def sinkRegion {N : ℕ} (ε θ : ℝ) (k : Fin N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | θ + 2 * ε < y k ∧ ∀ j : Fin N, j ≠ k → y j < θ - 2 * ε}

/-- Definitional equality for `sinkRegion`. -/
lemma sinkRegion_def {N : ℕ} (ε θ : ℝ) (k : Fin N) :
    sinkRegion ε θ k = {y | θ + 2 * ε < y k ∧ ∀ j : Fin N, j ≠ k → y j < θ - 2 * ε} :=
  rfl

/-- `sinkRegion ε θ k` is open in `EuclideanSpace ℝ (Fin N)`. -/
lemma isOpen_sinkRegion {N : ℕ} (ε θ : ℝ) (k : Fin N) : IsOpen (sinkRegion ε θ k) := by
  have hc : ∀ j : Fin N, Continuous fun y : EuclideanSpace ℝ (Fin N) ↦ y j := fun j ↦
    PiLp.continuous_apply 2 _ j
  have ha : IsOpen {y : EuclideanSpace ℝ (Fin N) | θ + 2 * ε < y k} :=
    isOpen_lt continuous_const (hc k)
  have hb : IsOpen {y : EuclideanSpace ℝ (Fin N) | ∀ j : Fin N, j ≠ k → y j < θ - 2 * ε} := by
    have : {y : EuclideanSpace ℝ (Fin N) | ∀ j : Fin N, j ≠ k → y j < θ - 2 * ε} =
        ⋂ j : {j : Fin N // j ≠ k}, {y : EuclideanSpace ℝ (Fin N) | y j.1 < θ - 2 * ε} := by
      ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (hc j.1) continuous_const
  rw [show sinkRegion ε θ k = {y : EuclideanSpace ℝ (Fin N) | θ + 2 * ε < y k} ∩
    {y : EuclideanSpace ℝ (Fin N) | ∀ j : Fin N, j ≠ k → y j < θ - 2 * ε} from by ext y; rfl]
  exact ha.inter hb

/-- Transition corridor `\mathcal{T}_{kl} = \mathcal{R}_{kl} ∪ \mathcal{S}_{kl} ∪ \mathcal{R}_l`
for an edge `k → l` (Appendix B.1): coordinate `l` stays strictly above `θ + 2ε` while all
coordinates `j ∉ {k, l}` stay strictly below `θ - 2ε`. -/
def transitionRegion {N : ℕ} (ε θ : ℝ) (k l : Fin N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | θ + 2 * ε < y l ∧ ∀ j : Fin N, j ≠ k → j ≠ l → y j < θ - 2 * ε}

/-- Definitional equality for `transitionRegion`. -/
lemma transitionRegion_def {N : ℕ} (ε θ : ℝ) (k l : Fin N) :
    transitionRegion ε θ k l =
      {y | θ + 2 * ε < y l ∧ ∀ j : Fin N, j ≠ k → j ≠ l → y j < θ - 2 * ε} :=
  rfl

/-- `transitionRegion ε θ k l` is open in `EuclideanSpace ℝ (Fin N)`. -/
lemma isOpen_transitionRegion {N : ℕ} (ε θ : ℝ) (k l : Fin N) :
    IsOpen (transitionRegion ε θ k l) := by
  have hc : ∀ j : Fin N, Continuous fun y : EuclideanSpace ℝ (Fin N) ↦ y j := fun j ↦
    PiLp.continuous_apply 2 _ j
  have ha : IsOpen {y : EuclideanSpace ℝ (Fin N) | θ + 2 * ε < y l} :=
    isOpen_lt continuous_const (hc l)
  have hb : IsOpen {y : EuclideanSpace ℝ (Fin N) |
      ∀ j : Fin N, j ≠ k → j ≠ l → y j < θ - 2 * ε} := by
    have : {y : EuclideanSpace ℝ (Fin N) |
          ∀ j : Fin N, j ≠ k → j ≠ l → y j < θ - 2 * ε} =
        ⋂ j : {j : Fin N // j ≠ k ∧ j ≠ l},
          {y : EuclideanSpace ℝ (Fin N) | y j.1 < θ - 2 * ε} := by
      ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (hc j.1) continuous_const
  rw [show transitionRegion ε θ k l = {y : EuclideanSpace ℝ (Fin N) | θ + 2 * ε < y l} ∩
    {y : EuclideanSpace ℝ (Fin N) | ∀ j : Fin N, j ≠ k → j ≠ l → y j < θ - 2 * ε} from by
    ext y; rfl]
  exact ha.inter hb

/-- Open parameter condition (`W_{ex}`) for Theorem 1, consisting of finitely
many strict linear inequalities in `(ε, θ, w_s, w_m, w_t, w_p)` containing `defaultParams δ`. -/
def IsExcitableParam (δ : ℝ) (p : CTRNNParams) : Prop :=
  0 < p.eps ∧
  0 < p.ws ∧
  p.theta + 2 * p.eps < p.ws ∧
  p.wp < p.theta - 2 * p.eps ∧
  p.wm < p.theta - 2 * p.eps ∧
  p.wt < p.theta - 2 * p.eps ∧
  p.theta + 2 * p.eps < p.wp + (7 / 8 : ℝ) * δ ∧
  p.ws + p.wm < p.theta - 2 * p.eps ∧
  p.theta + 2 * p.eps < p.ws + p.wp ∧
  p.wm + p.wp < p.theta - 2 * p.eps ∧
  p.wp + p.wt < p.theta - 2 * p.eps ∧
  p.wm + p.wt < p.theta - 2 * p.eps ∧
  2 * p.wt < p.theta - 2 * p.eps

/-- Definitional equality for `IsExcitableParam`. -/
lemma isExcitableParam_def (δ : ℝ) (p : CTRNNParams) :
    IsExcitableParam δ p =
      (0 < p.eps ∧ 0 < p.ws ∧ p.theta + 2 * p.eps < p.ws ∧ p.wp < p.theta - 2 * p.eps ∧
        p.wm < p.theta - 2 * p.eps ∧ p.wt < p.theta - 2 * p.eps ∧
        p.theta + 2 * p.eps < p.wp + (7 / 8 : ℝ) * δ ∧ p.ws + p.wm < p.theta - 2 * p.eps ∧
        p.theta + 2 * p.eps < p.ws + p.wp ∧ p.wm + p.wp < p.theta - 2 * p.eps ∧
        p.wp + p.wt < p.theta - 2 * p.eps ∧ p.wm + p.wt < p.theta - 2 * p.eps ∧
        2 * p.wt < p.theta - 2 * p.eps) :=
  rfl

/-- Explicit open subset `W_{\mathrm{ex}} ⊆ EuclideanSpace ℝ (Fin 6)` for Theorem 1. -/
def excitableParamOpen (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 6)) :=
  {v | IsExcitableParam δ (vecToParams v)}

/-- Definitional equality for `excitableParamOpen`. -/
lemma excitableParamOpen_def (δ : ℝ) :
    excitableParamOpen δ = {v | IsExcitableParam δ (vecToParams v)} :=
  rfl

/-- `excitableParamOpen δ` is an open subset of `EuclideanSpace ℝ (Fin 6)`. -/
theorem isOpen_excitableParamOpen (δ : ℝ) : IsOpen (excitableParamOpen δ) := by
  have hc : ∀ i : Fin 6, Continuous fun v : EuclideanSpace ℝ (Fin 6) ↦ v i := fun i ↦
    PiLp.continuous_apply 2 _ i
  have h1 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | 0 < v 0} := isOpen_lt continuous_const (hc 0)
  have h2 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | 0 < v 2} := isOpen_lt continuous_const (hc 2)
  have h3 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 1 + 2 * v 0 < v 2} :=
    isOpen_lt ((hc 1).add (continuous_const.mul (hc 0))) (hc 2)
  have h4 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 5 < v 1 - 2 * v 0} :=
    isOpen_lt (hc 5) ((hc 1).sub (continuous_const.mul (hc 0)))
  have h5 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 3 < v 1 - 2 * v 0} :=
    isOpen_lt (hc 3) ((hc 1).sub (continuous_const.mul (hc 0)))
  have h6 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 4 < v 1 - 2 * v 0} :=
    isOpen_lt (hc 4) ((hc 1).sub (continuous_const.mul (hc 0)))
  have h7 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 1 + 2 * v 0 < v 5 + (7 / 8 : ℝ) * δ} :=
    isOpen_lt ((hc 1).add (continuous_const.mul (hc 0))) ((hc 5).add continuous_const)
  have h8 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 2 + v 3 < v 1 - 2 * v 0} :=
    isOpen_lt ((hc 2).add (hc 3)) ((hc 1).sub (continuous_const.mul (hc 0)))
  have h9 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 1 + 2 * v 0 < v 2 + v 5} :=
    isOpen_lt ((hc 1).add (continuous_const.mul (hc 0))) ((hc 2).add (hc 5))
  have h10 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 3 + v 5 < v 1 - 2 * v 0} :=
    isOpen_lt ((hc 3).add (hc 5)) ((hc 1).sub (continuous_const.mul (hc 0)))
  have h11 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 5 + v 4 < v 1 - 2 * v 0} :=
    isOpen_lt ((hc 5).add (hc 4)) ((hc 1).sub (continuous_const.mul (hc 0)))
  have h12 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | v 3 + v 4 < v 1 - 2 * v 0} :=
    isOpen_lt ((hc 3).add (hc 4)) ((hc 1).sub (continuous_const.mul (hc 0)))
  have h13 : IsOpen {v : EuclideanSpace ℝ (Fin 6) | 2 * v 4 < v 1 - 2 * v 0} :=
    isOpen_lt (continuous_const.mul (hc 4)) ((hc 1).sub (continuous_const.mul (hc 0)))
  have hinter : IsOpen (
      {v : EuclideanSpace ℝ (Fin 6) | 0 < v 0} ∩
      {v | 0 < v 2} ∩
      {v | v 1 + 2 * v 0 < v 2} ∩
      {v | v 5 < v 1 - 2 * v 0} ∩
      {v | v 3 < v 1 - 2 * v 0} ∩
      {v | v 4 < v 1 - 2 * v 0} ∩
      {v | v 1 + 2 * v 0 < v 5 + (7 / 8 : ℝ) * δ} ∩
      {v | v 2 + v 3 < v 1 - 2 * v 0} ∩
      {v | v 1 + 2 * v 0 < v 2 + v 5} ∩
      {v | v 3 + v 5 < v 1 - 2 * v 0} ∩
      {v | v 5 + v 4 < v 1 - 2 * v 0} ∩
      {v | v 3 + v 4 < v 1 - 2 * v 0} ∩
      {v | 2 * v 4 < v 1 - 2 * v 0}) :=
    ((((((((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter h8).inter
      h9).inter h10).inter h11).inter h12).inter h13)
  convert hinter using 1
  ext v
  simp only [excitableParamOpen, IsExcitableParam, vecToParams, mem_ofPred_eq, mem_inter_iff]
  tauto

/-- For every `0 < δ < 1 / 2`, `defaultParams δ` belongs to `excitableParamOpen δ`, so
`excitableParamOpen δ` is nonempty. -/
theorem defaultParams_mem_excitableParamOpen {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    paramsToVec (defaultParams δ) ∈ excitableParamOpen δ := by
  simp only [excitableParamOpen, mem_ofPred_eq, vecToParams_paramsToVec, IsExcitableParam,
    defaultParams]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ParametersAndEquilibria

/-! ### 2. Sink Region Invariance and Stability of $\xi_k$ -/

section SinkDynamics

/-- Evaluation of `ctrnnField` inside the linear sink region `sinkRegion p.eps p.theta k`:
`ctrnnField (phiP p.eps p.theta) W 0 y j = equilibriumVec G p k j - y j`. -/
lemma ctrnnField_eq_equilibriumVec_sub_of_mem_sinkRegion {N : ℕ} (G : Digraph (Fin N))
    (p : CTRNNParams) (hp_eps : 0 ≤ p.eps) {k : Fin N} {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ sinkRegion p.eps p.theta k) (j : Fin N) :
    ctrnnField (phiP p.eps p.theta) (ctrnnWeight G p.ws p.wm p.wt p.wp) 0 y j =
      equilibriumVec G p k j - y j := by
  have hk_one : phiP p.eps p.theta (y k) = 1 := phiP_eq_one_of_gt hp_eps hy.1
  have hj_zero : ∀ m : Fin N, m ≠ k → phiP p.eps p.theta (y m) = 0 := fun m hm ↦
    phiP_eq_zero_of_lt (hy.2 m hm)
  rw [ctrnnField_apply, PiLp.zero_apply, add_zero, equilibriumVec_apply]
  have hsum : ∑ m : Fin N, ctrnnWeight G p.ws p.wm p.wt p.wp j m * phiP p.eps p.theta (y m) =
      ctrnnWeight G p.ws p.wm p.wt p.wp j k := by
    rw [Finset.sum_eq_single k]
    · rw [hk_one, mul_one]
    · intro m _ hm
      rw [hj_zero m hm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  rw [hsum]
  ring

/-- `equilibriumVec G p k` belongs to `sinkRegion p.eps p.theta k` whenever
`IsExcitableParam δ p`. -/
lemma equilibriumVec_mem_sinkRegion {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) {δ : ℝ} {p : CTRNNParams} (hp : IsExcitableParam δ p) (k : Fin N) :
    equilibriumVec G p k ∈ sinkRegion p.eps p.theta k := by
  have hcases := equilibriumVec_cases h1 h2 p k
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [(hcases k).1 rfl]
    exact hp.2.2.1
  · by_cases hkj : G.Adj k j
    · rw [(hcases j).2.1 hkj]
      exact hp.2.2.2.1
    · by_cases hjk : G.Adj j k
      · rw [(hcases j).2.2.1 hjk]
        exact hp.2.2.2.2.1
      · rw [(hcases j).2.2.2 hj hkj hjk]
        exact hp.2.2.2.2.2.1

/-- Distinctness of equilibria `equilibriumVec G p` under `IsExcitableParam δ p`. -/
lemma injective_equilibriumVec {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) {δ : ℝ} {p : CTRNNParams} (hp : IsExcitableParam δ p) :
    Function.Injective (equilibriumVec G p) := by
  intro i j hij
  by_contra hne
  have hi := (equilibriumVec_mem_sinkRegion h1 h2 hp i).1
  have hj := (equilibriumVec_mem_sinkRegion h1 h2 hp j).2 i hne
  rw [hij] at hi
  linarith [hp.1]

/-- Along any time interval `[0, t]` on which the CTRNN flow stays in `sinkRegion p.eps p.theta k`,
each coordinate satisfies `y_j(t) - ξ_{k,j} = e^{-t} (y_{0,j} - ξ_{k,j})`. -/
lemma ctrnnFlow_eq_affine_of_sinkRegion {N : ℕ} (G : Digraph (Fin N)) (p : CTRNNParams)
    (hp_eps : 0 < p.eps) (k : Fin N) (y₀ : EuclideanSpace ℝ (Fin N)) {t : ℝ} (ht : 0 ≤ t)
    (hstay : ∀ s ∈ Icc (0 : ℝ) t,
      ctrnnFlow (lipschitzWith_phiP hp_eps p.theta)
        (ctrnnWeight G p.ws p.wm p.wt p.wp) 0 s y₀ ∈ sinkRegion p.eps p.theta k) :
    ∀ j : Fin N,
      ctrnnFlow (lipschitzWith_phiP hp_eps p.theta)
        (ctrnnWeight G p.ws p.wm p.wt p.wp) 0 t y₀ j =
        equilibriumVec G p k j + Real.exp (-t) * (y₀ j - equilibriumVec G p k j) := by
  let hφ := lipschitzWith_phiP hp_eps p.theta
  let W := ctrnnWeight G p.ws p.wm p.wt p.wp
  let Φ := ctrnnFlow hφ W 0
  intro j
  let P : ℝ → ℝ := fun s ↦ Φ s y₀ j - equilibriumVec G p k j
  have hP : ∀ u ∈ Icc (0 : ℝ) t, HasDerivWithinAt P ((-1 : ℝ) • P u) (Icc 0 t) u := by
    intro u hu
    have hγ := hasDerivAt_ctrnnFlow_coord hφ W 0 y₀ j u
    have hf := ctrnnField_eq_equilibriumVec_sub_of_mem_sinkRegion G p hp_eps.le (hstay u hu) j
    rw [ctrnnField_apply, PiLp.zero_apply, add_zero] at hf
    have hsub : HasDerivAt P ((-1 : ℝ) • P u) u := by
      refine (hγ.sub_const _).congr_deriv ?_
      change -(Φ u y₀ j) + ∑ m : Fin N, W j m * phiP p.eps p.theta (Φ u y₀ m) + 0 =
        (-1 : ℝ) • P u
      dsimp only [P]
      rw [smul_eq_mul]
      linarith [hf]
    exact hsub.hasDerivWithinAt
  have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc
    (g := fun _ : ℝ ↦ (-1 : ℝ)) continuousOn_const hP (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_neg, mul_one, P,
    Flow.map_zero_apply] at heq
  linarith

private lemma sinkRegion_forwardInvariant_aux {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) {δ : ℝ} {p : CTRNNParams} (hp : IsExcitableParam δ p)
    (k : Fin N) (y₀ : EuclideanSpace ℝ (Fin N)) (hy₀ : y₀ ∈ sinkRegion p.eps p.theta k) :
    ∀ t : ℝ, 0 ≤ t →
      ctrnnFlow (lipschitzWith_phiP hp.1 p.theta)
        (ctrnnWeight G p.ws p.wm p.wt p.wp) 0 t y₀ ∈ sinkRegion p.eps p.theta k := by
  let hφ := lipschitzWith_phiP hp.1 p.theta
  let W := ctrnnWeight G p.ws p.wm p.wt p.wp
  let Φ := ctrnnFlow hφ W 0
  have hopen : IsOpen (sinkRegion p.eps p.theta k) := isOpen_sinkRegion p.eps p.theta k
  intro t ht
  by_contra hnot
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) t | Φ s y₀ ∉ sinkRegion p.eps p.theta k}
  have hcont : Continuous fun s : ℝ ↦ Φ s y₀ := Φ.continuous continuous_id continuous_const
  have hS_closed : IsClosed S := isClosed_Icc.inter (hopen.isClosed_compl.preimage hcont)
  have hS_nonempty : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let tstar := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 (by
    rintro h0
    have := htstar_mem.2
    rw [← h0, Flow.map_zero_apply] at this
    exact this hy₀)
  have hbefore : ∀ s ∈ Ico (0 : ℝ) tstar, Φ s y₀ ∈ sinkRegion p.eps p.theta k := fun s hs ↦ by
    by_contra hbad
    exact absurd (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, hbad⟩) (not_le.mpr hs.2)
  have hlim : Tendsto (fun s ↦ Φ s y₀) (𝓝[<] tstar) (𝓝 (Φ tstar y₀)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmem_Icc : ∀ s ∈ Icc (0 : ℝ) tstar, s < tstar →
      Φ s y₀ = (WithLp.equiv 2 (Fin N → ℝ)).symm fun j ↦
        equilibriumVec G p k j +
          Real.exp (-s) * (y₀ j - equilibriumVec G p k j) := by
    intro s hs hlt
    ext j
    exact ctrnnFlow_eq_affine_of_sinkRegion G p hp.1 k y₀ hs.1
      (fun r hr ↦ hbefore r ⟨hr.1, hr.2.trans_lt hlt⟩) j
  have hcoord_tstar : ∀ j : Fin N,
      Φ tstar y₀ j = equilibriumVec G p k j +
        Real.exp (-tstar) * (y₀ j - equilibriumVec G p k j) := by
    intro j
    have h1 : Tendsto (fun s ↦ Φ s y₀ j) (𝓝[<] tstar) (𝓝 (Φ tstar y₀ j)) :=
      (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun s ↦ equilibriumVec G p k j +
        Real.exp (-s) * (y₀ j - equilibriumVec G p k j)) (𝓝[<] tstar)
        (𝓝 (equilibriumVec G p k j + Real.exp (-tstar) * (y₀ j - equilibriumVec G p k j))) :=
      (continuous_const.add ((Real.continuous_exp.comp continuous_neg).mul
        continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun s ↦ Φ s y₀ j) =ᶠ[𝓝[<] tstar]
        (fun s ↦ equilibriumVec G p k j + Real.exp (-s) * (y₀ j - equilibriumVec G p k j)) := by
      filter_upwards [Ioo_mem_nhdsLT htstar_pos] with s hs
      have haff := hmem_Icc s ⟨hs.1.le, hs.2.le⟩ hs.2
      exact congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v j) haff
    exact tendsto_nhds_unique (h1.congr' hev) h2
  have hxi := equilibriumVec_mem_sinkRegion h1 h2 hp k
  have he0 : 0 < Real.exp (-tstar) := Real.exp_pos (-tstar)
  have he1 : Real.exp (-tstar) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htstar_in_sink : Φ tstar y₀ ∈ sinkRegion p.eps p.theta k := by
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hcoord_tstar k]
      nlinarith [hxi.1, hy₀.1]
    · rw [hcoord_tstar j]
      nlinarith [hxi.2 j hj, hy₀.2 j hj]
  exact htstar_mem.2 htstar_in_sink

/-- Forward invariance of `sinkRegion p.eps p.theta k` under the CTRNN flow, together with the
exact affine exponential formula `Φ_t(y₀) = ξ_k + e^{-t}(y₀ - ξ_k)` for all `t ≥ 0`. -/
lemma ctrnnFlow_mem_sinkRegion_and_eq_affine {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) {δ : ℝ} {p : CTRNNParams} (hp : IsExcitableParam δ p)
    (k : Fin N) {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ sinkRegion p.eps p.theta k)
    {t : ℝ} (ht : 0 ≤ t) :
    ctrnnFlow (lipschitzWith_phiP hp.1 p.theta)
        (ctrnnWeight G p.ws p.wm p.wt p.wp) 0 t y₀ ∈ sinkRegion p.eps p.theta k ∧
      ∀ j : Fin N,
        ctrnnFlow (lipschitzWith_phiP hp.1 p.theta)
          (ctrnnWeight G p.ws p.wm p.wt p.wp) 0 t y₀ j =
          equilibriumVec G p k j + Real.exp (-t) * (y₀ j - equilibriumVec G p k j) :=
  ⟨sinkRegion_forwardInvariant_aux h1 h2 hp k y₀ hy₀ t ht,
    ctrnnFlow_eq_affine_of_sinkRegion G p hp.1 k y₀ ht
      (fun s hs ↦ sinkRegion_forwardInvariant_aux h1 h2 hp k y₀ hy₀ s hs.1)⟩

/-- Every trajectory starting in `sinkRegion p.eps p.theta k` converges exponentially to
`equilibriumVec G p k`, and stays within distance `‖y₀ - ξ_k‖` for all `t ≥ 0`. -/
lemma tendsto_equilibriumVec_of_mem_sinkRegion {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) {δ : ℝ} {p : CTRNNParams} (hp : IsExcitableParam δ p)
    (k : Fin N) {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ sinkRegion p.eps p.theta k) :
    (∀ t : ℝ, 0 ≤ t →
      dist (ctrnnFlow (lipschitzWith_phiP hp.1 p.theta)
        (ctrnnWeight G p.ws p.wm p.wt p.wp) 0 t y₀) (equilibriumVec G p k) ≤
        dist y₀ (equilibriumVec G p k)) ∧
    y₀ ∈ (ctrnnFlow (lipschitzWith_phiP hp.1 p.theta)
      (ctrnnWeight G p.ws p.wm p.wt p.wp) 0).stableSet (equilibriumVec G p k) := by
  let hφ := lipschitzWith_phiP hp.1 p.theta
  let W := ctrnnWeight G p.ws p.wm p.wt p.wp
  let Φ := ctrnnFlow hφ W 0
  have hnorm : ∀ t : ℝ, 0 ≤ t →
      Φ t y₀ - equilibriumVec G p k = Real.exp (-t) • (y₀ - equilibriumVec G p k) := fun t ht ↦ by
    ext j
    have haff := (ctrnnFlow_mem_sinkRegion_and_eq_affine h1 h2 hp k hy₀ ht).2 j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hdist : ∀ t : ℝ, 0 ≤ t →
      dist (Φ t y₀) (equilibriumVec G p k) = Real.exp (-t) * dist y₀ (equilibriumVec G p k) :=
    fun t ht ↦ by
    rw [dist_eq_norm, hnorm t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      dist_eq_norm]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [hdist t ht]
    exact mul_le_of_le_one_left dist_nonneg (Real.exp_le_one_iff.mpr (by linarith))
  · rw [Flow.mem_stableSet, tendsto_iff_dist_tendsto_zero]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t) * dist y₀ (equilibriumVec G p k))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using h0.mul tendsto_const_nhds
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdist t ht).symm

/-- Each `equilibriumVec G p k` is fixed by the CTRNN flow and is a Lyapunov and asymptotically
stable equilibrium (`IsStableEquilibrium`). -/
theorem isStableEquilibrium_equilibriumVec {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) {δ : ℝ} {p : CTRNNParams} (hp : IsExcitableParam δ p) (k : Fin N) :
    IsStableEquilibrium
      (ctrnnFlow (lipschitzWith_phiP hp.1 p.theta) (ctrnnWeight G p.ws p.wm p.wt p.wp) 0)
      (equilibriumVec G p k) := by
  let hφ := lipschitzWith_phiP hp.1 p.theta
  let W := ctrnnWeight G p.ws p.wm p.wt p.wp
  let Φ := ctrnnFlow hφ W 0
  have hsink := equilibriumVec_mem_sinkRegion h1 h2 hp k
  have hzero : ctrnnField (phiP p.eps p.theta) W 0 (equilibriumVec G p k) = 0 := by
    ext j
    rw [ctrnnField_eq_equilibriumVec_sub_of_mem_sinkRegion G p hp.1.le hsink j, sub_self,
      PiLp.zero_apply]
  have hfix : ∀ t : ℝ, Φ t (equilibriumVec G p k) = equilibriumVec G p k :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff
      (exists_lipschitzWith_ctrnnField hφ W 0).choose_spec (equilibriumVec G p k)).2 hzero
  refine ⟨hfix, fun ε hε ↦ ?_⟩
  have hopen : IsOpen (sinkRegion p.eps p.theta k) := isOpen_sinkRegion p.eps p.theta k
  obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp hopen (equilibriumVec G p k) hsink
  refine ⟨min ε r, lt_min hε hr0, fun y hy ↦ ?_⟩
  have hy_ball_r : y ∈ ball (equilibriumVec G p k) r := ball_subset_ball (min_le_right _ _) hy
  have hy_ball_eps : y ∈ ball (equilibriumVec G p k) ε := ball_subset_ball (min_le_left _ _) hy
  have hy_sink : y ∈ sinkRegion p.eps p.theta k := hrsub hy_ball_r
  have hstab := tendsto_equilibriumVec_of_mem_sinkRegion h1 h2 hp k hy_sink
  refine ⟨fun t ht ↦ ?_, hstab.2⟩
  rw [mem_ball]
  exact (hstab.1 t ht).trans_lt (mem_ball.mp hy_ball_eps)

/-- At `equilibriumVec G p k`, the input-free piecewise-affine CTRNN vector field has Fréchet
derivative `-id` (`N` eigenvalues equal to `-1`, Appendix B.1 line 878). -/
theorem hasFDerivAt_ctrnnField_equilibriumVec {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) {δ : ℝ} {p : CTRNNParams} (hp : IsExcitableParam δ p) (k : Fin N) :
    HasFDerivAt (ctrnnField (phiP p.eps p.theta) (ctrnnWeight G p.ws p.wm p.wt p.wp) 0)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) (equilibriumVec G p k) := by
  have hsink : equilibriumVec G p k ∈ sinkRegion p.eps p.theta k :=
    equilibriumVec_mem_sinkRegion h1 h2 hp k
  have hev : ctrnnField (phiP p.eps p.theta) (ctrnnWeight G p.ws p.wm p.wt p.wp) 0 =ᶠ[
      𝓝 (equilibriumVec G p k)]
      fun y : EuclideanSpace ℝ (Fin N) ↦ equilibriumVec G p k - y := by
    filter_upwards [(isOpen_sinkRegion p.eps p.theta k).mem_nhds hsink] with y hy
    ext j
    exact ctrnnField_eq_equilibriumVec_sub_of_mem_sinkRegion G p hp.1.le hy j
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ equilibriumVec G p k - y)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) (equilibriumVec G p k) := by
    refine ⟨?_⟩
    convert Asymptotics.IsLittleOTVS.zero (𝕜 := ℝ) _ _
    simp [sub_sub_sub_cancel_left]
  exact hd.congr_of_eventuallyEq hev

end SinkDynamics

/-! ### 3. Transition Corridor $\mathcal{T}_{kl}$ and Theorem 1 -/

section TransitionAndMain

/-- Six-case classification bound (Appendix B.1) in
`transitionRegion p.eps p.theta k l`: for every vertex `j ∉ {k, l}` and `u ∈ [0, 1]`, the
driving sum `W_{jk} u + W_{jl}` is strictly bounded above by `θ - 2ε`. -/
lemma transition_non_kl_target_lt {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) (h3 : HasNoDeltaCliques G) {δ : ℝ} {p : CTRNNParams}
    (hp : IsExcitableParam δ p) {k l j : Fin N} (hkl : G.Adj k l) (hjk : j ≠ k)
    (hjl : j ≠ l) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ctrnnWeight G p.ws p.wm p.wt p.wp j k * u + ctrnnWeight G p.ws p.wm p.wt p.wp j l <
      p.theta - 2 * p.eps := by
  have hcase_k :
      (G.Adj k j → ctrnnWeight G p.ws p.wm p.wt p.wp j k = p.wp) ∧
      (G.Adj j k → ctrnnWeight G p.ws p.wm p.wt p.wp j k = p.wm) ∧
      (¬ G.Adj k j → ¬ G.Adj j k → ctrnnWeight G p.ws p.wm p.wt p.wp j k = p.wt) :=
    ⟨fun h ↦ ctrnnWeight_incoming h1 h2 p.ws p.wm p.wt p.wp h,
     fun h ↦ ctrnnWeight_outgoing h1 h2 p.ws p.wm p.wt p.wp h,
     fun h₁ h₂ ↦ ctrnnWeight_disjoint p.ws p.wm p.wt p.wp hjk h₂ h₁⟩
  have hcase_l :
      (G.Adj l j → ctrnnWeight G p.ws p.wm p.wt p.wp j l = p.wp) ∧
      (G.Adj j l → ctrnnWeight G p.ws p.wm p.wt p.wp j l = p.wm) ∧
      (¬ G.Adj l j → ¬ G.Adj j l → ctrnnWeight G p.ws p.wm p.wt p.wp j l = p.wt) :=
    ⟨fun h ↦ ctrnnWeight_incoming h1 h2 p.ws p.wm p.wt p.wp h,
     fun h ↦ ctrnnWeight_outgoing h1 h2 p.ws p.wm p.wt p.wp h,
     fun h₁ h₂ ↦ ctrnnWeight_disjoint p.ws p.wm p.wt p.wp hjl h₂ h₁⟩
  have hmono : ∀ a b : ℝ, a + b < p.theta - 2 * p.eps → b < p.theta - 2 * p.eps →
      a * u + b < p.theta - 2 * p.eps := fun a b hab hb ↦ by
    rcases le_total a 0 with ha | ha
    · have : a * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hu0
      linarith
    · have : a * u ≤ a := mul_le_of_le_one_right ha hu1
      linarith
  by_cases hkj : G.Adj k j
  · have hnlj : ¬ G.Adj l j := fun h ↦ h3 k l j ⟨hkl, hkj, h⟩
    have hnjl : ¬ G.Adj j l := fun h ↦ h3 k j l ⟨hkj, hkl, h⟩
    rw [hcase_k.1 hkj, hcase_l.2.2 hnlj hnjl]
    exact hmono p.wp p.wt hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.1
  · by_cases hjk_adj : G.Adj j k
    · have hnjl : ¬ G.Adj j l := fun h ↦ h3 j k l ⟨hjk_adj, h, hkl⟩
      by_cases hlj : G.Adj l j
      · rw [hcase_k.2.1 hjk_adj, hcase_l.1 hlj]
        exact hmono p.wm p.wp hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.1
      · rw [hcase_k.2.1 hjk_adj, hcase_l.2.2 hlj hnjl]
        exact hmono p.wm p.wt hp.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.1
    · by_cases hlj : G.Adj l j
      · rw [hcase_k.2.2 hkj hjk_adj, hcase_l.1 hlj]
        exact hmono p.wt p.wp (by linarith [hp.2.2.2.2.2.2.2.2.2.2.1]) hp.2.2.2.1
      · by_cases hjl_adj : G.Adj j l
        · rw [hcase_k.2.2 hkj hjk_adj, hcase_l.2.1 hjl_adj]
          exact hmono p.wt p.wm (by linarith [hp.2.2.2.2.2.2.2.2.2.2.2.1]) hp.2.2.2.2.1
        · rw [hcase_k.2.2 hkj hjk_adj, hcase_l.2.2 hlj hjl_adj]
          exact hmono p.wt p.wt (by linarith [hp.2.2.2.2.2.2.2.2.2.2.2.2]) hp.2.2.2.2.2.1

/-- Lower bound for the `l`-coordinate driving term inside `transitionRegion p.eps p.theta k l`:
`p.theta + 2 * p.eps < p.ws + p.wp * u` for all `u ∈ [0, 1]`. -/
lemma transition_l_target_gt {δ : ℝ} {p : CTRNNParams} (hp : IsExcitableParam δ p)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    p.theta + 2 * p.eps < p.ws + p.wp * u := by
  rcases le_total p.wp 0 with hwp | hwp
  · have : p.wp ≤ p.wp * u := by nlinarith
    linarith [hp.2.2.2.2.2.2.2.2.1]
  · have : 0 ≤ p.wp * u := mul_nonneg hwp hu0
    linarith [hp.2.2.1]

/-- Perturbed initial condition `ζ'_{k,l} = ξ_k + (7/8) * δ e_l` (Appendix B.1, shifted
strictly inside the open ball `B_δ(ξ_k)`). -/
noncomputable def perturbedState {N : ℕ} (G : Digraph (Fin N)) (p : CTRNNParams) (δ : ℝ)
    (k l : Fin N) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun j ↦
    equilibriumVec G p k j + if j = l then (7 / 8 : ℝ) * δ else 0

@[simp]
lemma perturbedState_apply {N : ℕ} (G : Digraph (Fin N)) (p : CTRNNParams) (δ : ℝ)
    (k l j : Fin N) :
    perturbedState G p δ k l j =
      equilibriumVec G p k j + if j = l then (7 / 8 : ℝ) * δ else 0 :=
  rfl

/-- `perturbedState G p δ k l` lies in `ball (equilibriumVec G p k) δ` for `δ > 0`. -/
lemma perturbedState_mem_ball {N : ℕ} (G : Digraph (Fin N)) (p : CTRNNParams) {δ : ℝ} (hδ : 0 < δ)
    (k l : Fin N) :
    perturbedState G p δ k l ∈ ball (equilibriumVec G p k) δ := by
  rw [mem_ball, dist_eq_norm]
  have hsq : ‖perturbedState G p δ k l - equilibriumVec G p k‖ ^ 2 = ((7 / 8 : ℝ) * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single l]
    · simp only [PiLp.sub_apply, perturbedState_apply, ↓reduceIte, add_sub_cancel_left,
        Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
      norm_num
    · intro j _ hj
      simp [hj]
    · intro hnot
      exact absurd (Finset.mem_univ l) hnot
  have hnorm : ‖perturbedState G p δ k l - equilibriumVec G p k‖ = (7 / 8 : ℝ) * δ := by
    have hnonneg : 0 ≤ ‖perturbedState G p δ k l - equilibriumVec G p k‖ := norm_nonneg _
    have hpos : 0 ≤ (7 / 8 : ℝ) * δ := by linarith
    nlinarith
  rw [hnorm]
  linarith

/-- If `G.Adj k l` and `IsExcitableParam δ p`, then `perturbedState G p δ k l` lies in
`transitionRegion p.eps p.theta k l`. -/
lemma perturbedState_mem_transitionRegion {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) {δ : ℝ} {p : CTRNNParams} (hp : IsExcitableParam δ p)
    {k l : Fin N} (hkl : G.Adj k l) :
    perturbedState G p δ k l ∈ transitionRegion p.eps p.theta k l := by
  have hcases := equilibriumVec_cases h1 h2 p k
  have hsink := equilibriumVec_mem_sinkRegion h1 h2 hp k
  refine ⟨?_, fun j hjk hjl ↦ ?_⟩
  · simp only [perturbedState_apply, ↓reduceIte]
    rw [(hcases l).2.1 hkl]
    exact hp.2.2.2.2.2.2.1
  · simp only [perturbedState_apply]
    split_ifs with h
    · exact absurd h hjl
    · rw [add_zero]
      exact hsink.2 j hjk

/-- Forward invariance of the open transition corridor `transitionRegion p.eps p.theta k l`
along `[0, ∞)` for any starting point `y₀ ∈ transitionRegion p.eps p.theta k l`. -/
lemma ctrnnFlow_mem_transitionRegion {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) (h3 : HasNoDeltaCliques G) {δ : ℝ} {p : CTRNNParams}
    (hp : IsExcitableParam δ p) {k l : Fin N} (hkl : G.Adj k l)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ transitionRegion p.eps p.theta k l)
    {t : ℝ} (ht : 0 ≤ t) :
    ctrnnFlow (lipschitzWith_phiP hp.1 p.theta)
      (ctrnnWeight G p.ws p.wm p.wt p.wp) 0 t y₀ ∈ transitionRegion p.eps p.theta k l := by
  have hne_kl : k ≠ l := h1.ne_of_adj hkl
  let hφ := lipschitzWith_phiP hp.1 p.theta
  let W := ctrnnWeight G p.ws p.wm p.wt p.wp
  let Φ := ctrnnFlow hφ W 0
  have hopen : IsOpen (transitionRegion p.eps p.theta k l) :=
    isOpen_transitionRegion p.eps p.theta k l
  by_contra hnot
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) t | Φ s y₀ ∉ transitionRegion p.eps p.theta k l}
  have hcont : Continuous fun s : ℝ ↦ Φ s y₀ := Φ.continuous continuous_id continuous_const
  have hS_closed : IsClosed S := isClosed_Icc.inter (hopen.isClosed_compl.preimage hcont)
  have hS_nonempty : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let tstar := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 (by
    rintro h0
    have := htstar_mem.2
    rw [← h0, Flow.map_zero_apply] at this
    exact this hy₀)
  have hbefore : ∀ s ∈ Ico (0 : ℝ) tstar, Φ s y₀ ∈ transitionRegion p.eps p.theta k l :=
    fun s hs ↦ by
    by_contra hbad
    exact absurd (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, hbad⟩) (not_le.mpr hs.2)
  have hactive_l : ∀ s ∈ Ioo (0 : ℝ) tstar, phiP p.eps p.theta (Φ s y₀ l) = 1 := fun s hs ↦
    phiP_eq_one_of_gt hp.1.le (hbefore s ⟨hs.1.le, hs.2⟩).1
  have hzero_other : ∀ s ∈ Ioo (0 : ℝ) tstar, ∀ m : Fin N, m ≠ k → m ≠ l →
      phiP p.eps p.theta (Φ s y₀ m) = 0 := fun s hs m hmk hml ↦
    phiP_eq_zero_of_lt ((hbefore s ⟨hs.1.le, hs.2⟩).2 m hmk hml)
  have hcont_coord : ∀ j : Fin N, ContinuousOn (fun s : ℝ ↦ Φ s y₀ j) (Icc 0 tstar) := fun j ↦
    ((PiLp.continuous_apply 2 _ j).comp hcont).continuousOn
  have hl_gt : p.theta + 2 * p.eps < Φ tstar y₀ l := by
    let B : ℝ := p.theta + 2 * p.eps
    have hle := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg htstar_pos.le
      (f := fun s ↦ Φ s y₀ l - B)
      (f' := fun s ↦ -(Φ s y₀ l) + (p.ws + p.wp * phiP p.eps p.theta (Φ s y₀ k)))
      (q := fun _ ↦ (1 : ℝ))
      ((hcont_coord l).sub continuousOn_const) continuousOn_const intervalIntegrable_const
      (fun s hs ↦ by
        have hd := hasDerivAt_ctrnnFlow_coord hφ W 0 y₀ l s
        refine (hd.sub_const B).congr_deriv ?_
        have hsum : ∑ m : Fin N, W l m * phiP p.eps p.theta (Φ s y₀ m) =
            W l l * 1 + W l k * phiP p.eps p.theta (Φ s y₀ k) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l), hactive_l s hs, mul_one]
          have hmemk : k ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hne_kl, Finset.mem_univ k⟩
          rw [← Finset.sum_erase_add _ _ hmemk]
          have hzero : ∑ m ∈ (Finset.univ.erase l).erase k,
              W l m * phiP p.eps p.theta (Φ s y₀ m) = 0 := by
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm1 := Finset.mem_erase.mp hm
            have hm2 := Finset.mem_erase.mp hm1.2
            rw [hzero_other s hs m hm1.1 hm2.1, mul_zero]
          rw [hzero, zero_add, add_comm]
        have hwll : W l l = p.ws := ctrnnWeight_diag h1 p.ws p.wm p.wt p.wp l
        have hwlk : W l k = p.wp := ctrnnWeight_incoming h1 h2 p.ws p.wm p.wt p.wp hkl
        change -(Φ s y₀ l) + ∑ m : Fin N, W l m * phiP p.eps p.theta (Φ s y₀ m) + 0 = _
        rw [hsum, hwll, hwlk]
        ring)
      (fun s hs ↦ by
        have hmem := phiP_mem_Icc hp.1 p.theta (Φ s y₀ k)
        have hgt := transition_l_target_gt hp hmem.1 hmem.2
        change 0 ≤ -(Φ s y₀ l) + (p.ws + p.wp * phiP p.eps p.theta (Φ s y₀ k)) + 1 * (Φ s y₀ l - B)
        linarith)
    simp only [Flow.map_zero_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_one] at hle
    have hpos0 : 0 < (y₀ l - B) * Real.exp (-tstar) := mul_pos (sub_pos.mpr hy₀.1) (Real.exp_pos _)
    linarith
  have hj_lt : ∀ j : Fin N, j ≠ k → j ≠ l → Φ tstar y₀ j < p.theta - 2 * p.eps := fun j hjk hjl ↦ by
    let C : ℝ := p.theta - 2 * p.eps
    have hle := TauCeti.le_mul_exp_integral_of_deriv_le_mul htstar_pos.le
      (f := fun s ↦ Φ s y₀ j - C)
      (f' := fun s ↦ -(Φ s y₀ j) +
        (W j k * phiP p.eps p.theta (Φ s y₀ k) + W j l))
      (q := fun _ ↦ (-1 : ℝ))
      ((hcont_coord j).sub continuousOn_const) continuousOn_const intervalIntegrable_const
      (fun s hs ↦ by
        have hd := hasDerivAt_ctrnnFlow_coord hφ W 0 y₀ j s
        refine (hd.sub_const C).congr_deriv ?_
        have hsum : ∑ m : Fin N, W j m * phiP p.eps p.theta (Φ s y₀ m) =
            W j k * phiP p.eps p.theta (Φ s y₀ k) + W j l := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l), hactive_l s hs, mul_one]
          have hmemk : k ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hne_kl, Finset.mem_univ k⟩
          rw [← Finset.sum_erase_add _ _ hmemk]
          have hzero : ∑ m ∈ (Finset.univ.erase l).erase k,
              W j m * phiP p.eps p.theta (Φ s y₀ m) = 0 := by
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm1 := Finset.mem_erase.mp hm
            have hm2 := Finset.mem_erase.mp hm1.2
            rw [hzero_other s hs m hm1.1 hm2.1, mul_zero]
          rw [hzero, zero_add]
        change -(Φ s y₀ j) + ∑ m : Fin N, W j m * phiP p.eps p.theta (Φ s y₀ m) + 0 = _
        rw [hsum]
        ring)
      (fun s hs ↦ by
        have hmem := phiP_mem_Icc hp.1 p.theta (Φ s y₀ k)
        have hlt := transition_non_kl_target_lt h1 h2 h3 hp hkl hjk hjl _ hmem.1 hmem.2
        change -(Φ s y₀ j) + (W j k * phiP p.eps p.theta (Φ s y₀ k) + W j l) ≤
          (-1 : ℝ) * (Φ s y₀ j - C)
        linarith)
    simp only [Flow.map_zero_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_neg, mul_one] at hle
    have hneg0 : (y₀ j - C) * Real.exp (-tstar) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (hy₀.2 j hjk hjl)) (Real.exp_pos _)
    linarith
  exact htstar_mem.2 ⟨hl_gt, hj_lt⟩

/-- Along `transitionRegion p.eps p.theta k l`, the `k`-coordinate decreases linearly until entering
`sinkRegion p.eps p.theta l` in finite time, hence `y₀ ∈ Φ.stableSet (equilibriumVec G p l)`. -/
lemma mem_stableSet_of_mem_transitionRegion {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) (h3 : HasNoDeltaCliques G) {δ : ℝ} {p : CTRNNParams}
    (hp : IsExcitableParam δ p) {k l : Fin N} (hkl : G.Adj k l)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ transitionRegion p.eps p.theta k l) :
    y₀ ∈ (ctrnnFlow (lipschitzWith_phiP hp.1 p.theta)
      (ctrnnWeight G p.ws p.wm p.wt p.wp) 0).stableSet (equilibriumVec G p l) := by
  have hne_kl : k ≠ l := h1.ne_of_adj hkl
  let hφ := lipschitzWith_phiP hp.1 p.theta
  let W := ctrnnWeight G p.ws p.wm p.wt p.wp
  let Φ := ctrnnFlow hφ W 0
  let B : ℝ := p.theta - 2 * p.eps
  set η : ℝ := B - (p.ws + p.wm)
  have hη : 0 < η := sub_pos.mpr hp.2.2.2.2.2.2.2.1
  have hhit : ∃ T : ℝ, 0 ≤ T ∧ Φ T y₀ k < B := by
    by_cases hy₀k : y₀ k < B
    · exact ⟨0, le_rfl, by simpa only [Flow.map_zero_apply] using hy₀k⟩
    · push Not at hy₀k
      let T : ℝ := (y₀ k - B) / η + 1
      have hT0 : 0 ≤ T := by positivity
      by_contra hnot
      push Not at hnot
      have hT_le : Φ T y₀ k - y₀ k ≤ -η * T := by
        have hderiv : ∀ s ∈ Icc (0 : ℝ) T,
            HasDerivAt (fun r : ℝ ↦ Φ r y₀ k)
              (-Φ s y₀ k + (p.ws * phiP p.eps p.theta (Φ s y₀ k) + p.wm)) s := fun s hs ↦ by
          have hs_mem := ctrnnFlow_mem_transitionRegion h1 h2 h3 hp hkl hy₀ hs.1
          have hd := hasDerivAt_ctrnnFlow_coord hφ W 0 y₀ k s
          refine hd.congr_deriv ?_
          have hsum : ∑ m : Fin N, W k m * phiP p.eps p.theta (Φ s y₀ m) =
              W k k * phiP p.eps p.theta (Φ s y₀ k) + W k l * 1 := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l),
              phiP_eq_one_of_gt hp.1.le hs_mem.1, mul_one]
            have hmemk : k ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hne_kl, Finset.mem_univ k⟩
            rw [← Finset.sum_erase_add _ _ hmemk]
            have hzero : ∑ m ∈ (Finset.univ.erase l).erase k,
                W k m * phiP p.eps p.theta (Φ s y₀ m) = 0 := by
              refine Finset.sum_eq_zero fun m hm ↦ ?_
              have hm1 := Finset.mem_erase.mp hm
              have hm2 := Finset.mem_erase.mp hm1.2
              rw [phiP_eq_zero_of_lt (hs_mem.2 m hm1.1 hm2.1), mul_zero]
            rw [hzero, zero_add, add_comm]
          have hwkk : W k k = p.ws := ctrnnWeight_diag h1 p.ws p.wm p.wt p.wp k
          have hwkl : W k l = p.wm := ctrnnWeight_outgoing h1 h2 p.ws p.wm p.wt p.wp hkl
          change -(Φ s y₀ k) + ∑ m : Fin N, W k m * phiP p.eps p.theta (Φ s y₀ m) + 0 = _
          rw [hsum, hwkk, hwkl, mul_one]
          ring
        have hineq : ∀ s ∈ Ico (0 : ℝ) T,
            deriv (fun r : ℝ ↦ Φ r y₀ k + η * r) s ≤ 0 := fun s hs ↦ by
          have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
          have hd_k := hderiv s hs_mem
          have hd_eta : HasDerivAt (fun r : ℝ ↦ η * r) η s := by
            simpa using (hasDerivAt_id s).const_mul η
          have hd_sum : HasDerivAt (fun r : ℝ ↦ Φ r y₀ k + η * r)
              ((-Φ s y₀ k + (p.ws * phiP p.eps p.theta (Φ s y₀ k) + p.wm)) + η) s :=
            hd_k.add hd_eta
          rw [hd_sum.deriv]
          have hge_B : B ≤ Φ s y₀ k := hnot s hs.1
          have hphi_le : p.ws * phiP p.eps p.theta (Φ s y₀ k) ≤ p.ws :=
            mul_le_of_le_one_right hp.2.1.le (phiP_le_one hp.1 _ _)
          dsimp only [η]
          linarith
        have hanti : AntitoneOn (fun r : ℝ ↦ Φ r y₀ k + η * r) (Icc 0 T) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
          · have hcont : Continuous fun r : ℝ ↦ Φ r y₀ k :=
              (PiLp.continuous_apply 2 _ k).comp (Φ.continuous continuous_id continuous_const)
            exact (hcont.add (continuous_const.mul continuous_id)).continuousOn
          · intro r hr
            have hd := hderiv r (interior_subset hr)
            have hd_eta : HasDerivAt (fun s : ℝ ↦ η * s) η r := by
              simpa using (hasDerivAt_id r).const_mul η
            exact (hd.add hd_eta).differentiableAt.differentiableWithinAt
          · intro r hr
            have hmem : r ∈ Ico (0 : ℝ) T := by
              rw [interior_Icc] at hr
              exact ⟨hr.1.le, hr.2⟩
            exact hineq r hmem
        have hle := hanti ⟨le_rfl, hT0⟩ ⟨hT0, le_rfl⟩ hT0
        simp only [Flow.map_zero_apply, mul_zero, add_zero] at hle
        linarith
      have hge_T : B ≤ Φ T y₀ k := hnot T hT0
      have hval : -η * T = -(y₀ k - B) - η := by
        dsimp only [T]
        field_simp [hη.ne']
        ring
      linarith
  rcases hhit with ⟨T, hT0, hTk⟩
  have htr : Φ T y₀ ∈ transitionRegion p.eps p.theta k l :=
    ctrnnFlow_mem_transitionRegion h1 h2 h3 hp hkl hy₀ hT0
  have hsink_T : Φ T y₀ ∈ sinkRegion p.eps p.theta l := by
    refine ⟨htr.1, fun j hj ↦ ?_⟩
    by_cases hjk : j = k
    · exact hjk ▸ hTk
    · exact htr.2 j hjk hj
  have hstable_T := (tendsto_equilibriumVec_of_mem_sinkRegion h1 h2 hp l hsink_T).2
  exact (Flow.apply_mem_stableSet_iff Φ T).mp hstable_T

/-- Forward-invariant excitable realization for any valid parameter vector `p` with
`IsExcitableParam δ p`. -/
lemma isRealisingNetwork_of_isExcitableParam {N : ℕ} {G : Digraph (Fin N)}
    (h1 : G.IsLoopless) (h2 : G.IsOriented) (h3 : HasNoDeltaCliques G) {δ : ℝ} (hδ : 0 < δ)
    {p : CTRNNParams} (hp : IsExcitableParam δ p) :
    let hφ := lipschitzWith_phiP hp.1 p.theta
    let Φ := ctrnnFlow hφ (ctrnnWeight G p.ws p.wm p.wt p.wp) 0
    let E := range (equilibriumVec G p)
    IsRealisingNetwork Φ (excitableNetwork Φ E δ) G δ (equilibriumVec G p) := by
  intro hφ Φ E
  refine isRealisingNetwork_excitableNetwork hδ (injective_equilibriumVec h1 h2 hp)
    (fun i ↦ isStableEquilibrium_equilibriumVec h1 h2 hp i) fun i j hij ↦ ?_
  refine ⟨perturbedState G p δ i j, perturbedState_mem_ball G p hδ i j, ?_⟩
  exact mem_stableSet_of_mem_transitionRegion h1 h2 h3 hp hij
    (perturbedState_mem_transitionRegion h1 h2 hp hij)

/-- **Theorem 1 (Ashwin–Postlethwaite `arXiv:2012.04129v1`)**:
For any directed graph `G` on `Fin N` with no loops of order one, no loops of order two, and no
$\Delta$-cliques, and any `0 < δ < 1 / 2`, there exists a nonempty open set
`W_ex ⊆ EuclideanSpace ℝ (Fin 6)` (namely `excitableParamOpen δ`) such that for every
parameter vector `w ∈ W_ex`, writing `(ε, θ, w_s, w_m, w_t, w_p) = vecToParams w`, the
input-free CTRNN flow `Φ` with piecewise affine activation `phiP ε θ` and weight matrix
`ctrnnWeight G w_s w_m w_t w_p` admits a forward-invariant excitable network
`excitableNetwork Φ (range ξ) δ` realizing `G` at threshold `δ`. -/
theorem theorem_main {N : ℕ} (G : Digraph (Fin N)) (hvalid : IsAdmissibleGraph G)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ W_ex : Set (EuclideanSpace ℝ (Fin 6)), IsOpen W_ex ∧ W_ex.Nonempty ∧
      ∀ w ∈ W_ex,
        let p := vecToParams w
        ∃ (hp_eps : 0 < p.eps) (ξ : Fin N → EuclideanSpace ℝ (Fin N)),
          let Φ := ctrnnFlow (lipschitzWith_phiP hp_eps p.theta)
            (ctrnnWeight G p.ws p.wm p.wt p.wp) 0
          IsRealisingNetwork Φ (excitableNetwork Φ (range ξ) δ) G δ ξ := by
  refine ⟨excitableParamOpen δ, isOpen_excitableParamOpen δ,
    ⟨paramsToVec (defaultParams δ), defaultParams_mem_excitableParamOpen hδ0 hδ1⟩, ?_⟩
  intro w hw
  have hp : IsExcitableParam δ (vecToParams w) := hw
  refine ⟨hp.1, equilibriumVec G (vecToParams w), ?_⟩
  exact isRealisingNetwork_of_isExcitableParam hvalid.isLoopless hvalid.isOriented
    hvalid.noDeltaCliques hδ0 hp

end TransitionAndMain

end Papers.arxiv_2012_04129
