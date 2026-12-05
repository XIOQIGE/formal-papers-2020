module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Richard Yim, Rohith
   Kodukula, Joshua Vendrow, Cherlin Zhu, Hanbaek Lyu, "Learning to predict synchronization of
   coupled oscillators on randomly generated graphs", arXiv:2012.14048 (arXiv:2012.14048v1),
   https://arxiv.org/abs/2012.14048. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
public import PaperLib.Dynamics.Flow.CoupledOscillator.Firefly
public import PaperLib.Dynamics.Flow.CoupledOscillator.Kuramoto
public import PaperLib.Dynamics.Flow.CoupledOscillator.PhaseConfig
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2012_14048.GreenbergHastingsExtinction
public import Papers.arxiv_2012_14048.PredictionAndRandomGraphs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Principles, Baseline Instantiations, and Illustrative 30-Node Topologies

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) connecting
the shared coupled-oscillator theories (`Kuramoto`, `Firefly`, `PhaseConfig`), the
Greenberg–Hastings model (`GreenbergHastings`, `GreenbergHastingsExtinction`), and the
baseline/ensemble predictors (`PredictionAndRandomGraphs`) to the concentration-principle and
illustrative-topology results in Bassi, Yim, Kodukula, Vendrow, Zhu, and Lyu, *Learning to predict
synchronization of coupled oscillators on randomly generated graphs* (`arXiv:2012.14048v1`):

1. **Concentration Principles & Concrete Baseline Instantiations (`arxiv.tex`, lines 232–244)**:
   - Continuous-time Kuramoto ($K > 0$, `concentrationPrinciple_kuramotoFlow`), discrete
     forward-Euler Kuramoto under $h K \Delta(G) < 1$ from any iteration $k_0$
     (`concentrationPrinciple_kuramotoEuler`), $\kappa$-color FCA (`concentrationPrinciple_fca`,
     `concentrationPrinciple_fca_lt_half_consecutive`), and GHM adjusted concentration
     (`concentrationPrinciple_ghm`).
   - Direct instantiations of `baselineExpectedAccuracy_eq` on concrete datasets of connected
     graphs for FCA (`baselineExpectedAccuracy_fca_dataset`), GHM
     (`baselineExpectedAccuracy_ghm_dataset`), and forward-Euler Kuramoto
     (`baselineExpectedAccuracy_kuramotoEuler_dataset`), plus a balanced 30-node sanity witness
     (`baseline_balanced_thirty_node_ghm_witness`).
2. **Complete-Graph Kuramoto Gradient Flow, Illustrative 30-Node Topologies, and Sharpness
   (`arxiv.tex`, lines 215, 259–293)**:
   - Order-parameter potential `kuramotoOrderPotential` on $K_n$: exact identities
     `two_mul_kuramotoOrderPotential` and `kuramotoOrderPotential_eq_orderParam_sq` (linking
     to `Dynamics.kuramotoOrderParam`), upper bound and synchronization equality characterization
     `kuramotoOrderPotential_eq_half_card_sq_iff`, gradient-flow derivative
     `hasDerivAt_kuramotoOrderPotential`, monotonicity `kuramotoOrderPotential_mono`, and vanishing
     at splay states `kuramotoOrderPotential_kuramotoTwistedCycle`.
   - Complete-graph splay equilibrium counterexample (`kuramoto_top_nonSync_counterexample`,
     `kuramoto_top_thirty_nonSync_counterexample`), ring twisted equilibrium
     (`kuramoto_cycleGraph_thirty_nonSync`), and 5-color FCA ring wave
     (`fca_cycleGraph_thirty_five_nonSync`).
   - Canonical `SimpleGraph.starGraph` $K_{1,\kappa}$ tree-degree sharpness witness for
     $\kappa$-color FCA (`fca_starGraph_nonSync`, `fca_starGraph_five_nonSync`).
   - Exact five-statistic separation (edges, min degree, max degree, diameter, node count) among
     $K_{30}$, $C_{30}$, and $P_{30}$ (`illustrative_thirty_node_graph_features`).
-/

public section

namespace Papers.arxiv_2012_14048

open PaperLib.Dynamics Dynamics SimpleGraph

/-! ### Section 1: Concentration Principles and Concrete Baseline Instantiations -/

section ConcentrationAndBaseline

/-- Default forward-Euler step size $h = 0.05$ used for Kuramoto simulations in
`arXiv:2012.14048`. -/
noncomputable def paperKuramotoStep : ℝ := 1 / 20

/-- Default discrete color count $\kappa = 5$ used for FCA and GHM experiments. -/
def paperDiscreteColors : ℕ := 5

/-- Semigroup additivity of `Dynamics.kuramotoEulerTrajectoryCircle`. -/
theorem kuramotoEulerTrajectoryCircle_add {V : Type*} [Fintype V] (G : SimpleGraph V) (K h : ℝ)
    (X₀ : V → AddCircle (2 * Real.pi)) (m k : ℕ) :
    kuramotoEulerTrajectoryCircle G K h X₀ (m + k) =
      kuramotoEulerTrajectoryCircle G K h (kuramotoEulerTrajectoryCircle G K h X₀ m) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, kuramotoEulerTrajectoryCircle_succ, ih,
      kuramotoEulerTrajectoryCircle_succ]

/-- Asymptotic torus synchronization predicate for discrete-time trajectories on
`AddCircle (2 * Real.pi)`: pairwise circular distances vanish as $k \to \infty$. -/
def IsAsymptoticallySynchronizedCircle {V : Type*} (X : ℕ → V → AddCircle (2 * Real.pi)) : Prop :=
  ∀ u v : V, Filter.Tendsto (fun k ↦ ‖X k u - X k v‖) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAsymptoticallySynchronizedCircle`. -/
theorem isAsymptoticallySynchronizedCircle_def {V : Type*}
    (X : ℕ → V → AddCircle (2 * Real.pi)) :
    IsAsymptoticallySynchronizedCircle X ↔
      ∀ u v : V, Filter.Tendsto (fun k ↦ ‖X k u - X k v‖) Filter.atTop (nhds 0) := by
  rfl

/-- Concentration Principle for continuous-time Kuramoto dynamics on any finite connected graph
with identical intrinsic frequency $\omega_0$ and coupling $K > 0$: half-circle concentration at
any time $t_0$ persists for all $t \ge t_0$ and forces asymptotic phase synchronization. -/
theorem concentrationPrinciple_kuramotoFlow {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {K : ℝ} (hK : 0 < K) (ω₀ t₀ : ℝ)
    {X₀ : V → AddCircle (2 * Real.pi)}
    (hhc : IsHalfCircleConcentrated (2 * Real.pi)
      (kuramotoFlowCircle G K (fun _ ↦ ω₀) t₀ X₀)) :
    (∀ t ≥ t₀, IsHalfCircleConcentrated (2 * Real.pi)
      (kuramotoFlowCircle G K (fun _ ↦ ω₀) t X₀)) ∧
    ∀ u v : V, Filter.Tendsto (fun t ↦
      ‖kuramotoFlowCircle G K (fun _ ↦ ω₀) t X₀ u -
        kuramotoFlowCircle G K (fun _ ↦ ω₀) t X₀ v‖) Filter.atTop (nhds 0) :=
  kuramotoFlowCircle_halfCircle_sync hconn hK hhc

/-- Concentration Principle for forward-Euler Kuramoto dynamics on any finite connected graph
with $K > 0$, $h > 0$, and $h K \Delta(G) < 1$: half-circle concentration at any iteration $k_0$
persists for all $k \ge k_0$ and forces asymptotic torus synchronization. -/
theorem concentrationPrinciple_kuramotoEuler {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {K h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hstep : h * K * (G.maxDegree : ℝ) < 1) {X₀ : V → AddCircle (2 * Real.pi)} {k₀ : ℕ}
    (hhc : IsHalfCircleConcentrated (2 * Real.pi)
      (kuramotoEulerTrajectoryCircle G K h X₀ k₀)) :
    (∀ k ≥ k₀, IsHalfCircleConcentrated (2 * Real.pi)
      (kuramotoEulerTrajectoryCircle G K h X₀ k)) ∧
    IsAsymptoticallySynchronizedCircle (kuramotoEulerTrajectoryCircle G K h X₀) := by
  have hsync := kuramotoEulerTrajectoryCircle_halfCircle_sync hconn hK hh hstep hhc
  refine ⟨fun k hk ↦ ?_, fun u v ↦ ?_⟩
  · rw [← Nat.add_sub_of_le hk, kuramotoEulerTrajectoryCircle_add]
    exact hsync.1 (k - k₀)
  · rw [← Filter.tendsto_add_atTop_iff_nat k₀]
    simpa [kuramotoEulerTrajectoryCircle_add, add_comm] using hsync.2 u v

/-- Concentration Principle for $\kappa$-color Firefly Cellular Automata ($\kappa \ge 3$) on any
finite connected graph: discrete open half-circle concentration at any time $t_0$ persists for
all $t \ge t_0$ and yields finite-time synchronization by $t_0 + \kappa (|V| - 1) b(\kappa)$. -/
theorem concentrationPrinciple_fca {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {κ : ℕ} (hκ : 3 ≤ κ) {X₀ : V → ZMod κ} {t₀ : ℕ}
    (hhc : IsDiscreteHalfCircle (fcaTrajectory G κ X₀ t₀)) :
    (∀ t ≥ t₀, IsDiscreteHalfCircle (fcaTrajectory G κ X₀ t)) ∧
    (∀ t ≥ t₀ + κ * (Fintype.card V - 1) * fcaBlinkColor κ,
      IsSynchronized (fcaTrajectory G κ X₀ t)) ∧
    IsEventuallySynchronized (fcaTrajectory G κ X₀) :=
  ⟨fun _ ht ↦ hhc.fcaTrajectory ht,
   fun _ ht ↦ isSynchronized_fcaTrajectory_of_isDiscreteHalfCircle hconn hκ hhc ht,
   isEventuallySynchronized_fcaTrajectory_of_isDiscreteHalfCircle hconn hκ hhc⟩

/-- Concentration Principle for $\kappa$-color FCA stated directly in terms of confinement to
strictly fewer than $\kappa / 2$ consecutive colors modulo $\kappa$ at any time $t_0$. -/
theorem concentrationPrinciple_fca_lt_half_consecutive {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {κ m : ℕ} (hκ : 3 ≤ κ) (hm : 0 < m) (h2m : 2 * m < κ)
    {X₀ : V → ZMod κ} {t₀ : ℕ} (a : ZMod κ)
    (hconf : ∀ v : V, ∃ k < m, fcaTrajectory G κ X₀ t₀ v = a + (k : ZMod κ)) :
    IsEventuallySynchronized (fcaTrajectory G κ X₀) :=
  isEventuallySynchronized_fcaTrajectory_of_isDiscreteHalfCircle hconn hκ
    (isDiscreteHalfCircle_of_lt_half_consecutive hm h2m a hconf)

/-- Adjusted Concentration Principle for $\kappa$-color GHM ($\kappa \ge 2$): synchronization at
any time $t_0$ is absorbing, yields all-zero extinction for all $t \ge t_0 + \kappa - 1$, and
implies eventual synchronization (whereas discrete half-circle concentration does not suffice,
see `ghm_halfCircle_failure_five`). -/
theorem concentrationPrinciple_ghm {V : Type*} {G : SimpleGraph V} {κ : ℕ} (hκ : 2 ≤ κ)
    {X₀ : V → ZMod κ} {t₀ : ℕ} (hs : IsSynchronized (ghmTrajectory G κ X₀ t₀)) :
    (∀ t ≥ t₀, IsSynchronized (ghmTrajectory G κ X₀ t)) ∧
    (∀ t ≥ t₀ + κ - 1, ghmTrajectory G κ X₀ t = 0) ∧
    IsEventuallySynchronized (ghmTrajectory G κ X₀) :=
  ⟨fun _ ht ↦ IsSynchronized.ghmTrajectory hs ht,
   fun _ ht ↦ ghmTrajectory_eq_zero_of_isSynchronized hκ hs ht,
   ⟨t₀, fun _ ht ↦ IsSynchronized.ghmTrajectory hs ht⟩⟩

/-- Baseline predictor accuracy formula instantiated on any nonempty finite dataset of finite
connected graphs with $\kappa$-color FCA trajectories ($\kappa \ge 3$): expected accuracy over
horizon $r$ equals $\frac{1}{2} + \frac{x \alpha}{2}$ and is nondecreasing in $r$. -/
theorem baselineExpectedAccuracy_fca_dataset {ι V : Type*} [Finite V] {S : Finset ι}
    (hS : S.Nonempty) (G : ι → SimpleGraph V) (hconn : ∀ i ∈ S, (G i).Connected)
    {κ : ℕ} (hκ : 3 ≤ κ) (X₀ : ι → V → ZMod κ) (r : ℕ) :
    let traj := fun i ↦ fcaTrajectory (G i) κ (X₀ i)
    let isSync := fun i ↦ IsEventuallySynchronized (traj i)
    let isConc := fun i ↦ concentratedBy IsDiscreteHalfCircle r (traj i)
    baselineExpectedAccuracy S isSync isConc =
      1 / 2 + concAmongSyncProportion S isSync isConc * syncProportion S isSync / 2 :=
  baselineExpectedAccuracy_eq hS fun i hi h ↦
    let ⟨_, _, hc⟩ := (concentratedBy_def _ _ _).mp h
    isEventuallySynchronized_fcaTrajectory_of_isDiscreteHalfCircle (hconn i hi) hκ hc

/-- Baseline predictor accuracy formula instantiated on any nonempty finite dataset of graphs with
$\kappa$-color GHM trajectories ($\kappa \ge 2$), using the paper's adjusted GHM concentration
predicate (`IsSynchronized`). -/
theorem baselineExpectedAccuracy_ghm_dataset {ι V : Type*} {S : Finset ι} (hS : S.Nonempty)
    (G : ι → SimpleGraph V) {κ : ℕ} (hκ : 2 ≤ κ) (X₀ : ι → V → ZMod κ) (r : ℕ) :
    let traj := fun i ↦ ghmTrajectory (G i) κ (X₀ i)
    let isSync := fun i ↦ IsEventuallySynchronized (traj i)
    let isConc := fun i ↦ concentratedBy IsSynchronized r (traj i)
    baselineExpectedAccuracy S isSync isConc =
      1 / 2 + concAmongSyncProportion S isSync isConc * syncProportion S isSync / 2 :=
  baselineExpectedAccuracy_eq hS fun _ _ h ↦
    let ⟨_, _, hc⟩ := (concentratedBy_def _ _ _).mp h
    (concentrationPrinciple_ghm hκ hc).2.2

/-- Baseline predictor accuracy formula instantiated on any nonempty finite dataset of finite
connected graphs with forward-Euler Kuramoto circle trajectories under the stability step condition
$h K \Delta(G_i) < 1$. -/
theorem baselineExpectedAccuracy_kuramotoEuler_dataset {ι V : Type*} [Fintype V] {S : Finset ι}
    (hS : S.Nonempty) (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hconn : ∀ i ∈ S, (G i).Connected) {K h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hstep : ∀ i ∈ S, h * K * ((G i).maxDegree : ℝ) < 1)
    (X₀ : ι → V → AddCircle (2 * Real.pi)) (r : ℕ) :
    let traj := fun i ↦ kuramotoEulerTrajectoryCircle (G i) K h (X₀ i)
    let isSync := fun i ↦ IsAsymptoticallySynchronizedCircle (traj i)
    let isConc := fun i ↦ concentratedBy (IsHalfCircleConcentrated (2 * Real.pi)) r (traj i)
    baselineExpectedAccuracy S isSync isConc =
      1 / 2 + concAmongSyncProportion S isSync isConc * syncProportion S isSync / 2 :=
  baselineExpectedAccuracy_eq hS fun i hi h ↦
    let ⟨_, _, hc⟩ := (concentratedBy_def _ _ _).mp h
    (concentrationPrinciple_kuramotoEuler (hconn i hi) hK hh (hstep i hi) hc).2

/-- Concrete intended-domain non-vacuity witness for the balanced ($\alpha = 1/2$) baseline
accuracy formula on 30-node 5-color GHM graphs: pairing `pathGraph 30` (starting from the endpoint
impulse, synchronizing at $t = 33 > 25$) with `⊤ : SimpleGraph (Fin 30)` (starting from the
5-periodic non-synchronizing wave $i \mapsto i \bmod 5$) gives exact balance $\alpha = 1/2$,
zero concentration by $r = 25$ ($x = 0$), and baseline accuracy $1/2$. -/
theorem baseline_balanced_thirty_node_ghm_witness :
    let G : Fin 2 → SimpleGraph (Fin 30) := ![pathGraph 30, ⊤]
    let X₀ : Fin 2 → Fin 30 → ZMod 5 :=
      ![ghmPathImpulseInit 5 30, fun i : Fin 30 ↦ (i.val : ZMod 5)]
    let traj := fun i ↦ ghmTrajectory (G i) 5 (X₀ i)
    let isSync := fun i ↦ IsEventuallySynchronized (traj i)
    let isConc := fun i ↦ concentratedBy IsSynchronized 25 (traj i)
    (∀ i : Fin 2, (G i).Connected) ∧
    syncProportion Finset.univ isSync = 1 / 2 ∧
    concAmongSyncProportion Finset.univ isSync isConc = 0 ∧
    baselineExpectedAccuracy Finset.univ isSync isConc = 1 / 2 := by
  classical
  intro G X₀ traj isSync isConc
  have hsync0 : isSync 0 := (ghm_pathGraph_thirty_five_extinguishes (X₀ 0)).2
  have hnsync1 : ¬ isSync 1 := ghm_top_thirty_five_nonSync.2.2
  have hnconc0 : ¬ isConc 0 := by
    intro hconc
    obtain ⟨t, ht, hst⟩ := (concentratedBy_def _ _ _).mp hconc
    rw [Finset.mem_Icc] at ht
    have h0 : ghmTrajectory (pathGraph 30) 5 (ghmPathImpulseInit 5 30) t ⟨t, by omega⟩ =
        ghmTrajectory (pathGraph 30) 5 (ghmPathImpulseInit 5 30) t ⟨t + 1, by omega⟩ :=
      hst ⟨t, by omega⟩ ⟨t + 1, by omega⟩
    rw [ghmTrajectory_pathImpulseInit (κ := 5) (n := 30) (by omega),
      ghmPathImpulseState_def, ghmPathImpulseState_def] at h0
    simp only [le_refl, true_and, show t ≤ t + 5 - 2 by omega, ↓reduceIte,
      Nat.sub_self, zero_add, Nat.cast_one, show ¬ t + 1 ≤ t by omega, false_and] at h0
    exact absurd h0 (by decide)
  have hfilter : Finset.univ.filter isSync = ({0} : Finset (Fin 2)) := by
    ext i; fin_cases i
    · simp [hsync0]
    · simp [hnsync1]
  have hfilter2 : (Finset.univ.filter fun i ↦ isSync i ∧ isConc i) = ∅ := by
    ext i; fin_cases i
    · simp [hnconc0]
    · simp [hnsync1]
  have hα : syncProportion Finset.univ isSync = 1 / 2 := by
    rw [syncProportion_def, hfilter]; norm_num
  have hx : concAmongSyncProportion Finset.univ isSync isConc = 0 := by
    rw [concAmongSyncProportion_def, hfilter2]; simp
  refine ⟨fun i ↦ by
      fin_cases i
      · exact connected_pathGraph_add_one 29
      · exact connected_top,
    hα, hx, ?_⟩
  have hacc : baselineExpectedAccuracy Finset.univ isSync isConc =
      1 / 2 + concAmongSyncProportion Finset.univ isSync isConc *
        syncProportion Finset.univ isSync / 2 :=
    baselineExpectedAccuracy_ghm_dataset (Finset.univ_nonempty (α := Fin 2)) G
      (by omega : 2 ≤ 5) X₀ 25
  rw [hα, hx] at hacc; linarith

end ConcentrationAndBaseline

/-! ### Section 2: Complete-Graph Kuramoto Order Potential, Illustrative Topologies & Sharpness -/

section IllustrativeTopologies

/-- Squared Kuramoto order-parameter potential
$P(\theta) = \frac{1}{2}\left((\sum_v \cos \theta_v)^2 + (\sum_v \sin \theta_v)^2\right)$
for complete-graph Kuramoto dynamics. -/
noncomputable def kuramotoOrderPotential {V : Type*} [Fintype V] (θ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ v : V, Real.cos (θ v)) ^ 2 + (∑ v : V, Real.sin (θ v)) ^ 2)

/-- Definitional unfolding of `kuramotoOrderPotential`. -/
theorem kuramotoOrderPotential_def {V : Type*} [Fintype V] (θ : V → ℝ) :
    kuramotoOrderPotential θ =
      (1 / 2 : ℝ) * ((∑ v : V, Real.cos (θ v)) ^ 2 + (∑ v : V, Real.sin (θ v)) ^ 2) := by
  rfl

/-- Cosine-difference expansion $2 P(\theta) = \sum_{u, v} \cos(\theta_u - \theta_v)$. -/
theorem two_mul_kuramotoOrderPotential {V : Type*} [Fintype V] (θ : V → ℝ) :
    2 * kuramotoOrderPotential θ = ∑ u : V, ∑ v : V, Real.cos (θ u - θ v) := by
  rw [kuramotoOrderPotential_def, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ (Real.cos_sub (θ u) (θ v)).symm

/-- The order-parameter potential satisfies $0 \le P(\theta) \le \frac{1}{2}|V|^2$. -/
theorem kuramotoOrderPotential_bounds {V : Type*} [Fintype V] (θ : V → ℝ) :
    0 ≤ kuramotoOrderPotential θ ∧ kuramotoOrderPotential θ ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  refine ⟨by rw [kuramotoOrderPotential_def]; positivity, ?_⟩
  have h2 : 2 * kuramotoOrderPotential θ ≤ (Fintype.card V : ℝ) ^ 2 := by
    rw [two_mul_kuramotoOrderPotential]
    calc ∑ u : V, ∑ v : V, Real.cos (θ u - θ v)
        ≤ ∑ _u : V, ∑ _v : V, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Real.cos_le_one _
      _ = (Fintype.card V : ℝ) ^ 2 := by simp [sq]
  linarith

/-- Relation to `Dynamics.kuramotoOrderParam`: for `θ : Fin n → ℝ`,
$P(\theta) = \frac{1}{2} n^2 R(\theta)^2$. -/
theorem kuramotoOrderPotential_eq_orderParam_sq {n : ℕ} (θ : Fin n → ℝ) :
    kuramotoOrderPotential θ = (1 / 2 : ℝ) * (n : ℝ) ^ 2 * kuramotoOrderParam n θ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [kuramotoOrderPotential_def, kuramotoOrderParam_zero]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [kuramotoOrderParam_def, kuramotoMeanField_def, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_natCast, mul_pow, inv_pow, ← mul_assoc,
      show (1 / 2 : ℝ) * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ = 1 / 2 by field_simp [hn0],
      kuramotoOrderPotential_def]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
      sq, sq]
    have hre : ∀ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))).re = Real.cos (θ j) := fun j ↦ by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : ∀ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))).im = Real.sin (θ j) := fun j ↦ by
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    simp_rw [hre, him]

/-- The order-parameter potential attains its maximum $\frac{1}{2}|V|^2$ if and only if the
circle phase configuration $v \mapsto (\theta_v : \mathrm{AddCircle}(2\pi))$ is synchronized. -/
theorem kuramotoOrderPotential_eq_half_card_sq_iff {V : Type*} [Fintype V] (θ : V → ℝ) :
    kuramotoOrderPotential θ = (Fintype.card V : ℝ) ^ 2 / 2 ↔
      IsSynchronized (fun v : V ↦ (θ v : AddCircle (2 * Real.pi))) := by
  constructor
  · intro heq u v
    have hsum : ∑ a : V, ∑ b : V, (1 - Real.cos (θ a - θ b)) = 0 := by
      have h2 := two_mul_kuramotoOrderPotential θ
      have h1 : ∑ a : V, ∑ b : V, (1 : ℝ) = (Fintype.card V : ℝ) ^ 2 := by simp [sq]
      simp_rw [Finset.sum_sub_distrib, h1, ← h2]
      linarith
    have hnonneg : ∀ a ∈ (Finset.univ : Finset V), 0 ≤ ∑ b : V, (1 - Real.cos (θ a - θ b)) :=
      fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
    have hu0 : ∑ b : V, (1 - Real.cos (θ u - θ b)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum u (Finset.mem_univ u)
    have huv0 : 1 - Real.cos (θ u - θ v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sub_nonneg.mpr (Real.cos_le_one _)).mp
        hu0 v (Finset.mem_univ v)
    have hcos : Real.cos (θ u - θ v) = 1 := by linarith
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (θ u - θ v)).mp hcos
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by rw [zsmul_eq_mul]; linarith⟩
  · intro hsync
    have hcos : ∀ u v : V, Real.cos (θ u - θ v) = 1 := fun u v ↦ by
      have huv : (θ u : AddCircle (2 * Real.pi)) = (θ v : AddCircle (2 * Real.pi)) := hsync u v
      have hsub : ((θ u - θ v : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
        rw [AddCircle.coe_sub, huv, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hsub
      rw [zsmul_eq_mul] at hk
      rw [← hk, show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℤ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    have h2 : 2 * kuramotoOrderPotential θ = (Fintype.card V : ℝ) ^ 2 := by
      rw [two_mul_kuramotoOrderPotential]
      simp [hcos, sq]
    linarith

/-- Gradient-flow dissipation identity on the complete graph $K_n$: along any zero-frequency
Kuramoto ODE solution on `(⊤ : SimpleGraph V)`,
$\frac{d}{dt} P(\theta(t)) = K \sum_v (\sum_{u \ne v} \sin(\theta_u(t) - \theta_v(t)))^2$. -/
theorem hasDerivAt_kuramotoOrderPotential {V : Type*} [Fintype V] {K : ℝ} {θ : ℝ → V → ℝ}
    (hθ : IsKuramotoSolution (⊤ : SimpleGraph V) K 0 θ) (t : ℝ) :
    HasDerivAt (fun s ↦ kuramotoOrderPotential (θ s))
      (K * ∑ v : V, (∑ u : V, Real.sin (θ t u - θ t v)) ^ 2) t := by
  classical
  have hF : ∀ v : V, kuramotoVectorField (⊤ : SimpleGraph V) K 0 (θ t) v =
      K * ∑ u : V, Real.sin (θ t u - θ t v) := fun v ↦ by
    rw [kuramotoVectorField_apply, Pi.zero_apply, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [SimpleGraph.top_adj]; split_ifs with h
    · rfl
    · rw [not_ne_iff.mp h, sub_self, Real.sin_zero, mul_zero]
  have hdC : HasDerivAt (fun s ↦ ∑ v : V, Real.cos (θ s v))
      (∑ v : V, -Real.sin (θ t v) * kuramotoVectorField (⊤ : SimpleGraph V) K 0 (θ t) v) t :=
    HasDerivAt.fun_sum fun v _ ↦ by
      simpa [neg_mul] using (hθ t v).cos
  have hdS : HasDerivAt (fun s ↦ ∑ v : V, Real.sin (θ s v))
      (∑ v : V, Real.cos (θ t v) * kuramotoVectorField (⊤ : SimpleGraph V) K 0 (θ t) v) t :=
    HasDerivAt.fun_sum fun v _ ↦ by
      simpa using (hθ t v).sin
  have hdP : HasDerivAt (fun s ↦ kuramotoOrderPotential (θ s))
      ((1 / 2 : ℝ) * (2 * (∑ v : V, Real.cos (θ t v)) ^ (2 - 1) *
          (∑ v : V, -Real.sin (θ t v) * kuramotoVectorField (⊤ : SimpleGraph V) K 0 (θ t) v) +
        2 * (∑ v : V, Real.sin (θ t v)) ^ (2 - 1) *
          (∑ v : V, Real.cos (θ t v) * kuramotoVectorField (⊤ : SimpleGraph V) K 0 (θ t) v))) t :=
    ((hdC.pow 2).add (hdS.pow 2)).const_mul (1 / 2 : ℝ)
  convert hdP using 1
  simp only [Nat.reduceSub, pow_one]
  have h1 : 2 * (∑ u : V, Real.cos (θ t u)) *
      (∑ v : V, -Real.sin (θ t v) * kuramotoVectorField (⊤ : SimpleGraph V) K 0 (θ t) v) =
      ∑ v : V, -2 * (∑ u : V, Real.cos (θ t u)) * Real.sin (θ t v) *
        kuramotoVectorField (⊤ : SimpleGraph V) K 0 (θ t) v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
  have h2 : 2 * (∑ u : V, Real.sin (θ t u)) *
      (∑ v : V, Real.cos (θ t v) * kuramotoVectorField (⊤ : SimpleGraph V) K 0 (θ t) v) =
      ∑ v : V, 2 * (∑ u : V, Real.sin (θ t u)) * Real.cos (θ t v) *
        kuramotoVectorField (⊤ : SimpleGraph V) K 0 (θ t) v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have htrig : (∑ u : V, Real.sin (θ t u)) * Real.cos (θ t v) -
      (∑ u : V, Real.cos (θ t u)) * Real.sin (θ t v) =
      ∑ u : V, Real.sin (θ t u - θ t v) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (Real.sin_sub (θ t u) (θ t v)).symm
  rw [hF v, ← htrig]; ring

/-- For $K \ge 0$, the squared order-parameter potential is monotonically nondecreasing along
every zero-frequency Kuramoto ODE solution on the complete graph $K_n$. -/
theorem kuramotoOrderPotential_mono {V : Type*} [Fintype V] {K : ℝ} (hK : 0 ≤ K)
    {θ : ℝ → V → ℝ} (hθ : IsKuramotoSolution (⊤ : SimpleGraph V) K 0 θ) :
    Monotone fun t ↦ kuramotoOrderPotential (θ t) := by
  refine monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_kuramotoOrderPotential hθ t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_kuramotoOrderPotential hθ t).deriv]
  exact mul_nonneg hK (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The uniformly spaced splay state `kuramotoTwistedCycle n` ($n \ge 2$) has identically zero
order-parameter potential. -/
theorem kuramotoOrderPotential_kuramotoTwistedCycle {n : ℕ} (hn : 2 ≤ n) :
    kuramotoOrderPotential (kuramotoTwistedCycle n) = 0 := by
  have h2 : 2 * kuramotoOrderPotential (kuramotoTwistedCycle n) = 0 := by
    rw [two_mul_kuramotoOrderPotential]
    have hinner : ∀ u : Fin n,
        ∑ v : Fin n, Real.cos (kuramotoTwistedCycle n u - kuramotoTwistedCycle n v) = 0 := by
      intro u
      set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hkn : (k : ℂ) * (n : ℂ) = 1 := mul_right_cancel₀ h2piI <| by
          have hm := congrArg (· * (n : ℂ)) hk; rw [div_mul_cancel₀ _ hn_ne] at hm
          linear_combination -hm
        have hkn_int : k * (n : ℤ) = 1 := by exact_mod_cast hkn
        have := Int.le_of_dvd zero_lt_one ⟨k, by rw [mul_comm, hkn_int]⟩; omega
      have hgeom : ∑ v : Fin n, Complex.exp (Complex.I * (kuramotoTwistedCycle n v : ℂ)) = 0 := by
        simp_rw [show ∀ v : Fin n, Complex.exp (Complex.I * (kuramotoTwistedCycle n v : ℂ)) =
            ζ ^ (v : ℕ) from fun v ↦ by
          rw [← Complex.exp_nat_mul]; congr 1
          simp only [kuramotoTwistedCycle_apply, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_natCast]; ring]
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ζ ^ j), geom_sum_eq hζ_ne,
          ← Complex.exp_nat_mul, show (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
            2 * Real.pi * Complex.I by field_simp [hn_ne],
          Complex.exp_two_pi_mul_I, sub_self, zero_div]
      rw [show ∑ v : Fin n, Real.cos (kuramotoTwistedCycle n u - kuramotoTwistedCycle n v) =
          (Complex.exp (-(Complex.I * (kuramotoTwistedCycle n u : ℂ))) *
            ∑ v : Fin n, Complex.exp (Complex.I * (kuramotoTwistedCycle n v : ℂ))).re by
        rw [Finset.mul_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Complex.exp_add, show -(Complex.I * (kuramotoTwistedCycle n u : ℂ)) +
            Complex.I * (kuramotoTwistedCycle n v : ℂ) =
            ((kuramotoTwistedCycle n v - kuramotoTwistedCycle n u : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re,
          show kuramotoTwistedCycle n v - kuramotoTwistedCycle n u =
            -(kuramotoTwistedCycle n u - kuramotoTwistedCycle n v) by ring, Real.cos_neg],
        hgeom, mul_zero, Complex.zero_re]
    simp_rw [hinner, Finset.sum_const_zero]
  linarith

/-- Non-synchronizing stationary splay equilibrium on any complete graph $K_n$ ($n \ge 2$):
for every coupling strength $K$ and step size $h$, `kuramotoTwistedCycle n` is fixed by both
the continuous Kuramoto flow and the forward-Euler iteration on `AddCircle (2 * Real.pi)`,
showing that "always synchronize" on $K_n$ requires excluding unstable equilibria. -/
theorem kuramoto_top_nonSync_counterexample {n : ℕ} (hn : 2 ≤ n) (K h : ℝ) :
    let X₀ : Fin n → AddCircle (2 * Real.pi) :=
      fun j ↦ (kuramotoTwistedCycle n j : AddCircle (2 * Real.pi))
    (⊤ : SimpleGraph (Fin n)).Connected ∧
    (∀ t : ℝ, kuramotoFlowCircle (⊤ : SimpleGraph (Fin n)) K 0 t X₀ = X₀) ∧
    (∀ k : ℕ, kuramotoEulerTrajectoryCircle (⊤ : SimpleGraph (Fin n)) K h X₀ k = X₀) ∧
    ¬ IsSynchronized X₀ ∧
    ¬ IsEventuallySynchronized
      (kuramotoEulerTrajectoryCircle (⊤ : SimpleGraph (Fin n)) K h X₀) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro X₀
  have hflow : ∀ t : ℝ, kuramotoFlowCircle (⊤ : SimpleGraph (Fin n)) K 0 t X₀ = X₀ := fun t ↦ by
    ext j; rw [kuramotoFlowCircle_coe, kuramotoFlow_top_kuramotoTwistedCycle hn K t]
  have heuler_real : ∀ k : ℕ,
      kuramotoEulerTrajectory (⊤ : SimpleGraph (Fin n)) K h (kuramotoTwistedCycle n) k =
        kuramotoTwistedCycle n := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [kuramotoEulerTrajectory_succ, ih, kuramotoEulerStep_top_kuramotoTwistedCycle hn K h]
  have heuler : ∀ k : ℕ, kuramotoEulerTrajectoryCircle (⊤ : SimpleGraph (Fin n)) K h X₀ k = X₀ :=
    fun k ↦ by ext j; rw [kuramotoEulerTrajectoryCircle_coe, heuler_real k]
  have hnsync : ¬ IsSynchronized X₀ := not_isSynchronized_kuramotoTwistedCycle_circle_of_two_le hn
  exact ⟨connected_top, hflow, heuler, hnsync, fun ⟨S, hS⟩ ↦ hnsync (heuler S ▸ hS S le_rfl)⟩

/-- Concrete 30-node complete-graph counterexample ($K_{30}$, $K = 2$, $h = 0.05$) matching the
paper's 30-node illustrative dataset parameters. -/
theorem kuramoto_top_thirty_nonSync_counterexample :
    let X₀ : Fin 30 → AddCircle (2 * Real.pi) :=
      fun j ↦ (kuramotoTwistedCycle 30 j : AddCircle (2 * Real.pi))
    (⊤ : SimpleGraph (Fin 30)).Connected ∧
    (∀ t : ℝ, kuramotoFlowCircle (⊤ : SimpleGraph (Fin 30)) 2 0 t X₀ = X₀) ∧
    (∀ k : ℕ, kuramotoEulerTrajectoryCircle (⊤ : SimpleGraph (Fin 30)) 2 paperKuramotoStep X₀ k =
      X₀) ∧
    ¬ IsSynchronized X₀ ∧
    ¬ IsEventuallySynchronized
      (kuramotoEulerTrajectoryCircle (⊤ : SimpleGraph (Fin 30)) 2 paperKuramotoStep X₀) :=
  kuramoto_top_nonSync_counterexample (by omega) 2 paperKuramotoStep

/-- Concrete 30-node ring non-synchronizing twisted equilibrium for Kuramoto ($C_{30}$), matching
the paper's illustrative complete-vs-ring contrast. -/
theorem kuramoto_cycleGraph_thirty_nonSync (K h : ℝ) :
    let X₀ : Fin 30 → AddCircle (2 * Real.pi) :=
      fun j ↦ (kuramotoTwistedCycle 30 j : AddCircle (2 * Real.pi))
    (cycleGraph 30).Connected ∧
    (∀ t : ℝ, kuramotoFlowCircle (cycleGraph 30) K 0 t X₀ = X₀) ∧
    (∀ k : ℕ, kuramotoEulerTrajectoryCircle (cycleGraph 30) K h X₀ k = X₀) ∧
    ¬ IsSynchronized X₀ ∧
    ¬ IsEventuallySynchronized (kuramotoEulerTrajectoryCircle (cycleGraph 30) K h X₀) := by
  intro X₀
  have hflow : ∀ t : ℝ, kuramotoFlowCircle (cycleGraph 30) K 0 t X₀ = X₀ := fun t ↦ by
    ext j; rw [kuramotoFlowCircle_coe, kuramotoFlow_kuramotoTwistedCycle (by omega) K t]
  have heuler : ∀ k : ℕ, kuramotoEulerTrajectoryCircle (cycleGraph 30) K h X₀ k = X₀ := fun k ↦ by
    ext j; rw [kuramotoEulerTrajectoryCircle_coe,
      kuramotoEulerTrajectory_kuramotoTwistedCycle (by omega) K h k]
  have hnsync : ¬ IsSynchronized X₀ := not_isSynchronized_kuramotoTwistedCycle_circle (by omega)
  exact ⟨connected_cycleGraph_add_one, hflow, heuler, hnsync,
    fun ⟨S, hS⟩ ↦ hnsync (heuler S ▸ hS S le_rfl)⟩

/-- Initial $\kappa$-coloring on `SimpleGraph.starGraph (none : Option (Fin κ))`: center at
$b(\kappa) + 1$ and leaves spanning all $\kappa$ colors in `ZMod κ`. -/
def fcaStarInit (κ : ℕ) : Option (Fin κ) → ZMod κ
  | none => ((fcaBlinkColor κ + 1 : ℕ) : ZMod κ)
  | some i => (i.val : ZMod κ)

/-- Sharpness of the maximum-degree condition $\Delta(T) < \kappa$ for FCA on trees: on the
canonical Mathlib star tree `SimpleGraph.starGraph (none : Option (Fin κ))` (maximum degree
$\kappa \ge 3$), `fcaStarInit κ` holds the center pinned at $b(\kappa) + 1$ while leaves advance
freely, giving a $\kappa$-periodic non-synchronizing orbit. -/
theorem fca_starGraph_nonSync {κ : ℕ} (hκ : 3 ≤ κ) :
    let T : SimpleGraph (Option (Fin κ)) := SimpleGraph.starGraph none
    T.IsTree ∧
    T.degree none = κ ∧
    (∀ t : ℕ, fcaTrajectory T κ (fcaStarInit κ) t none =
        ((fcaBlinkColor κ + 1 : ℕ) : ZMod κ)) ∧
    (∀ t : ℕ, ∀ i : Fin κ, fcaTrajectory T κ (fcaStarInit κ) t (some i) =
        (i.val : ZMod κ) + (t : ZMod κ)) ∧
    (∀ t : ℕ, fcaTrajectory T κ (fcaStarInit κ) (t + κ) =
        fcaTrajectory T κ (fcaStarInit κ) t) ∧
    ¬ IsEventuallySynchronized (fcaTrajectory T κ (fcaStarInit κ)) := by
  intro T
  have : NeZero κ := ⟨by omega⟩
  have hdeg : T.degree none = κ := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_option, Fintype.card_fin]; omega
  have htraj : ∀ t : ℕ,
      fcaTrajectory T κ (fcaStarInit κ) t none =
        ((fcaBlinkColor κ + 1 : ℕ) : ZMod κ) ∧
      ∀ i : Fin κ, fcaTrajectory T κ (fcaStarInit κ) t (some i) =
        (i.val : ZMod κ) + (t : ZMod κ) := by
    intro t; induction t with
    | zero => exact ⟨rfl, fun i ↦ by simp [fcaStarInit]⟩
    | succ t ih =>
      rcases ih with ⟨hc, hl⟩
      have hinh_none : fcaIsInhibited T κ (fcaTrajectory T κ (fcaStarInit κ) t) none := by
        rw [fcaIsInhibited_def, hc]
        refine ⟨?_, ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (fcaBlinkColor_add_one_lt hκ)]; omega
        · let z : ZMod κ := (fcaBlinkColor κ : ZMod κ) - (t : ZMod κ)
          refine ⟨some ⟨z.val, ZMod.val_lt z⟩, SimpleGraph.starGraph_center_adj (by simp), ?_⟩
          rw [hl, ZMod.natCast_zmod_val]; simp [z]
      have hnot_leaf : ∀ i : Fin κ,
          ¬ fcaIsInhibited T κ (fcaTrajectory T κ (fcaStarInit κ) t) (some i) := by
        intro i hinh
        rw [fcaIsInhibited_def] at hinh
        obtain ⟨_, u, hadj, hu⟩ := hinh
        have hu_none : u = none := by
          rcases (SimpleGraph.starGraph_adj.mp hadj).2 with h | h
          · simp at h
          · exact h
        subst hu_none; rw [hc] at hu
        have hval := congrArg ZMod.val hu
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (fcaBlinkColor_add_one_lt hκ),
          val_natCast_fcaBlinkColor κ] at hval
        omega
      refine ⟨by rw [fcaTrajectory_succ, fcaStep_of_inhibited hinh_none, hc], fun i ↦ ?_⟩
      rw [fcaTrajectory_succ, fcaStep_of_not_inhibited (hnot_leaf i), hl i]; push_cast; ring
  refine ⟨SimpleGraph.isTree_starGraph none, hdeg, fun t ↦ (htraj t).1, fun t ↦ (htraj t).2,
    fun t ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · ext u; cases u with
    | none => rw [(htraj (t + κ)).1, (htraj t).1]
    | some i => rw [(htraj (t + κ)).2 i, (htraj t).2 i, Nat.cast_add, ZMod.natCast_self, add_zero]
  · have heq := hS S le_rfl (some ⟨0, by omega⟩) (some ⟨1, by omega⟩)
    rw [(htraj S).2 ⟨0, by omega⟩, (htraj S).2 ⟨1, by omega⟩] at heq
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at heq
    have h01 : (0 : ZMod κ) = (1 : ZMod κ) := by
      have := congrArg (fun z ↦ z - (S : ZMod κ)) heq
      simpa using this
    have : Fact (1 < κ) := ⟨by omega⟩
    exact zero_ne_one h01

/-- Concrete 5-color tree-degree sharpness witness on $K_{1, 5}$ (maximum degree $5$). -/
theorem fca_starGraph_five_nonSync :
    let T : SimpleGraph (Option (Fin 5)) := SimpleGraph.starGraph none
    T.IsTree ∧ T.degree none = 5 ∧
    ¬ IsEventuallySynchronized (fcaTrajectory T 5 (fcaStarInit 5)) :=
  let h := fca_starGraph_nonSync (κ := 5) (by omega)
  ⟨h.1, h.2.1, h.2.2.2.2.2⟩

/-- Concrete 30-node ring non-synchronizing 5-color FCA traveling wave (`cycleGraph 30`,
$\kappa = 5$), matching the paper's illustrative tree-vs-ring FCA contrast (`arxiv.tex`,
line 276). -/
theorem fca_cycleGraph_thirty_five_nonSync :
    (cycleGraph 30).Connected ∧
    (∀ t : ℕ, fcaTrajectory (cycleGraph 30) 5 (fcaCycleWaveInit 5 30) (t + 6) =
      fcaTrajectory (cycleGraph 30) 5 (fcaCycleWaveInit 5 30) t) ∧
    ¬ IsDiscreteHalfCircle (fcaCycleWaveInit 5 30) ∧
    ¬ IsEventuallySynchronized (fcaTrajectory (cycleGraph 30) 5 (fcaCycleWaveInit 5 30)) :=
  ⟨connected_cycleGraph_add_one,
   fcaTrajectory_fcaCycleWaveInit_five_thirty_periodic,
   not_isDiscreteHalfCircle_fcaCycleWaveInit_five_thirty,
   not_isEventuallySynchronized_fcaCycleWaveInit_five_thirty⟩

/-- Exact five-statistic separation (number of edges, min degree, max degree, diameter, and node
count) across the three 30-node illustrative graph topologies in `arXiv:2012.14048` (`arxiv.tex`,
lines 261, 280–281): $K_{30}$ has $(435, 29, 29, 1, 30)$, $C_{30}$ has $(30, 2, 2, 15, 30)$, and
$P_{30}$ has $(29, 1, 2, 29, 30)$. -/
theorem illustrative_thirty_node_graph_features :
    Fintype.card (Fin 30) = 30 ∧
    ((⊤ : SimpleGraph (Fin 30)).edgeFinset.card = 435 ∧
      (⊤ : SimpleGraph (Fin 30)).minDegree = 29 ∧
      (⊤ : SimpleGraph (Fin 30)).maxDegree = 29 ∧
      (⊤ : SimpleGraph (Fin 30)).diam = 1) ∧
    ((cycleGraph 30).edgeFinset.card = 30 ∧
      (cycleGraph 30).minDegree = 2 ∧
      (cycleGraph 30).maxDegree = 2 ∧
      (cycleGraph 30).diam = 15) ∧
    ((pathGraph 30).edgeFinset.card = 29 ∧
      (pathGraph 30).minDegree = 1 ∧
      (pathGraph 30).maxDegree = 2 ∧
      (pathGraph 30).diam = 29) := by
  have htop_e : (⊤ : SimpleGraph (Fin 30)).edgeFinset.card = 435 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hcyc_reg : (cycleGraph 30).IsRegularOfDegree 2 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.cycleGraph_neighborFinset]
    rw [Finset.card_pair]
    intro h; have := congrArg (fun x : Fin 30 ↦ x - v) h
    simp only [add_sub_cancel_left, sub_sub_cancel_left] at this
    exact absurd this (by decide)
  have hcyc_e : (cycleGraph 30).edgeFinset.card = 30 := by
    have hhs := (cycleGraph 30).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin 30, (cycleGraph 30).degree v = 2 := hcyc_reg
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhs
    omega
  have hpath_deg : ∀ v : Fin 30,
      (pathGraph 30).degree v = if v.val = 0 ∨ v.val = 29 then 1 else 2 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases h0 : v.val = 0
    · have hnb : (pathGraph 30).neighborFinset v = {⟨1, by omega⟩} := by
        ext u; simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Finset.mem_singleton,
          Fin.ext_iff]; omega
      simp [h0, hnb]
    · by_cases h29 : v.val = 29
      · have hnb : (pathGraph 30).neighborFinset v = {⟨28, by omega⟩} := by
          ext u; simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Finset.mem_singleton,
            Fin.ext_iff]; omega
        simp [h29, hnb]
      · have hnb : (pathGraph 30).neighborFinset v =
            {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
          ext u; simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hnb, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        simp [h0, h29]
  have hpath_e : (pathGraph 30).edgeFinset.card = 29 := by
    have hhs := (pathGraph 30).sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin 30, (pathGraph 30).degree v = 58 := by simp_rw [hpath_deg]; decide
    omega
  have hpath_min : (pathGraph 30).minDegree = 1 := by
    refine le_antisymm ?_ ?_
    · calc (pathGraph 30).minDegree ≤ (pathGraph 30).degree ⟨0, by omega⟩ :=
          (pathGraph 30).minDegree_le_degree _
        _ = 1 := by simp [hpath_deg]
    · obtain ⟨v, hv⟩ := (pathGraph 30).exists_minimal_degree_vertex
      rw [hv, hpath_deg v]; split_ifs <;> omega
  have hpath_max : (pathGraph 30).maxDegree = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv⟩ := (pathGraph 30).exists_maximal_degree_vertex
      rw [hv, hpath_deg v]; split_ifs <;> omega
    · calc 2 = (pathGraph 30).degree ⟨1, by omega⟩ := by simp [hpath_deg]
        _ ≤ (pathGraph 30).maxDegree := (pathGraph 30).degree_le_maxDegree _
  exact ⟨Fintype.card_fin 30,
    ⟨htop_e, by simp [SimpleGraph.minDegree_top], by simp [SimpleGraph.maxDegree_top],
      SimpleGraph.diam_top⟩,
    ⟨hcyc_e, hcyc_reg.minDegree_eq, hcyc_reg.maxDegree_eq, SimpleGraph.diam_cycleGraph 30⟩,
    ⟨hpath_e, hpath_min, hpath_max, SimpleGraph.diam_pathGraph 30⟩⟩

end IllustrativeTopologies

end Papers.arxiv_2012_14048
