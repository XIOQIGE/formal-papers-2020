module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Samitha Samaranayake,
   "Shareability Network Based Decomposition Approach for Solving Large-scale Single School
   Routing Problems", arXiv:2009.13468v2, https://arxiv.org/abs/2009.13468, DOI:
   https://doi.org/10.1016/j.trc.2022.103691. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_13468.SampleNetwork
public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 3 Multi-Modal Single School Routing ILP Formulation

Formalization of the baseline integer linear programming (ILP) formulation (eqs. (1)–(13)) for
the Single School Routing Problem (SSRP) with alternate modes:

1. **Problem instance and derived vertex sets**: `SbrpInstance` bundling the road network, student
   residence locations, candidate bus stops, depot, school, bus capacity, maximum travel time,
   nonnegative stop pickup delays (`t^{delay}_i`), per-student walking bounds, and
   bus/alternate-mode cost coefficients, together with `pickupLocs` (`D`), `reachableStops`
   (`N_s`), and `activeNodes` (`N`).
2. **Decision variables, objective, and ILP constraints**: `SbrpIlpDecision`, `sbrpIlpObj`
   (eq. (1)), literal `IsSbrpIlpFeasibleLiteral` (eqs. (2)–(13) verbatim from `arXiv:2009.13468v2`,
   including `t^{delay}_i` in eq. (5) and `N \ {v_0, v_d}` outer summations in eqs. (5)–(6)),
   repaired `IsSbrpIlpFeasible` (restricting subtour elimination eq. (4) to nonempty subsets
   `Q.Nonempty`), and `IsSbrpIlpOptimal`.
3. **Note 1 (eq. (4) empty-subset infeasibility)**: `not_isSbrpIlpFeasibleLiteral` proves
   that for every instance with `[Nonempty Bus]`, no decision vector satisfies the literal
   constraints (2)–(13) because instantiating `Q = ∅` in eq. (4) forces `0 ≤ -1`.
4. **Concrete non-degenerate `Fin 5` witness**: `sampleSbrpInstance` (with positive stop pickup
   delay `stopDelay 3 = 1`) and `sampleSbrpDecision` demonstrating feasibility under repaired
   `IsSbrpIlpFeasible`, evaluating `sbrpIlpObj` (`114`), and verifying literal infeasibility
   directly.

## Main declarations

- `SbrpInstance`, `pickupLocs`, `reachableStops`, `activeNodes`,
  `reachableStops_union_loc_subset_activeNodes`.
- `SbrpIlpDecision`, `sbrpIlpObj`, `IsSbrpIlpFeasibleLiteral`, `IsSbrpIlpFeasible`,
  `IsSbrpIlpOptimal`.
- `not_isSbrpIlpFeasibleLiteral`, `IsSbrpIlpFeasible.kBuses_nonneg`, `sbrpIlpObj_nonneg`.
- `sampleSbrpInstance`, `sampleSbrpDecision`, `isSbrpIlpFeasible_sampleSbrpDecision`,
  `not_isSbrpIlpFeasibleLiteral_sampleSbrpDecision`, `sbrpIlpObj_sampleSbrpDecision`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 3, `\label{sec:problem}`,
  Table 1, eqs. (1)–(13), lines 334–449).

## Formalization notes

- **Note 1 (`main.tex:423`, eq. (4))**: The subtour elimination constraint
  `\sum_{i,j \in Q} x_{ijk} \leq |Q| - 1` is quantified over all `Q \subseteq N` without
  requiring `Q \neq \emptyset`. Taking `Q = \emptyset` yields `0 \leq -1`, making every nonempty
  fleet instance literally infeasible (`not_isSbrpIlpFeasibleLiteral`). Restricting eq. (4) to
  nonempty `Q \subseteq N` (`IsSbrpIlpFeasible`) eliminates the spurious empty-set contradiction
  while preserving single-vertex loop exclusion (`|Q| = 1`) and subtour elimination (`|Q| \geq 2`).
- **Note 5 (`main.tex:421–432`, eqs. (2)–(13))**: Eqs. (2)–(13) do not explicitly impose
  depot/school boundary arc constraints (`x_{i,v_0,k} = 0`, `x_{v_d,j,k} = 0`, `x_{v_0,v_d,k} = 0`),
  which are stated as explicit hypotheses in `PathExtraction.lean` and `DecompositionBridge.lean`
  (see `README.md`, `## Formalization Notes`, Note 5).
-/

@[expose] public section

namespace Papers.arxiv_2009_13468

/-! ### SBRP instance and derived node sets -/

/-- Problem instance for the single-school multi-modal school bus routing problem. -/
@[ext]
structure SbrpInstance (V Student Bus AltMode : Type*) [Quiver V] where
  /-- Underlying road network with nonnegative arc distances and travel times. -/
  road : RoadNetwork V
  /-- Residence location `v_s` of each student `s`. -/
  studentLoc : Student → V
  /-- Set `M` of candidate bus stops. -/
  stops : Finset V
  /-- Bus depot vertex `v_0`. -/
  depot : V
  /-- Destination school vertex `v_d`. -/
  school : V
  /-- Homogeneous school-bus passenger capacity `C`. -/
  capacity : ℕ
  /-- Maximum allowed in-vehicle student travel time `t^{\max}`. -/
  maxTravelTime : ℝ
  /-- Delay time `t^{delay}_i` for picking up students at vertex `i`. -/
  stopDelay : V → ℝ
  /-- Stop pickup delays are nonnegative. -/
  stopDelay_nonneg : ∀ v : V, 0 ≤ stopDelay v
  /-- Maximum walking distance `d_s^{\max}` for student `s`. -/
  maxWalkDist : Student → ℝ
  /-- Daily fixed leasing/operating and driver labor cost `\alpha_{C_1}^b` per bus. -/
  busFixedCost : ℝ
  /-- Distance-based operating cost `\alpha_{C_2}^b` per bus mile. -/
  busPerMileCost : ℝ
  /-- Distance-based cost `\alpha_C^a` per mile for alternate mode `a`. -/
  altPerMileCost : AltMode → ℝ

section VertexSets

variable {V Student Bus AltMode : Type*} [Quiver V] [Fintype Student]

/-- Set `D` of student residence pickup locations. -/
noncomputable def pickupLocs (inst : SbrpInstance V Student Bus AltMode) : Finset V := by
  classical
  exact Finset.univ.image inst.studentLoc

lemma pickupLocs_def (inst : SbrpInstance V Student Bus AltMode) :
    pickupLocs inst = (by classical exact Finset.univ.image inst.studentLoc) := rfl

@[simp, grind =]
theorem mem_pickupLocs (inst : SbrpInstance V Student Bus AltMode) {v : V} :
    v ∈ pickupLocs inst ↔ ∃ s : Student, inst.studentLoc s = v := by
  classical
  rw [pickupLocs_def, Finset.mem_image]
  simp

/-- Every student's residence belongs to `pickupLocs inst`. -/
theorem studentLoc_mem_pickupLocs (inst : SbrpInstance V Student Bus AltMode) (s : Student) :
    inst.studentLoc s ∈ pickupLocs inst :=
  (mem_pickupLocs inst).mpr ⟨s, rfl⟩

/-- Combined set `N = D ∪ M ∪ {v_0, v_d}` of active SBRP vertices. -/
noncomputable def activeNodes (inst : SbrpInstance V Student Bus AltMode) : Finset V := by
  classical
  exact pickupLocs inst ∪ inst.stops ∪ {inst.depot, inst.school}

lemma activeNodes_def (inst : SbrpInstance V Student Bus AltMode) :
    activeNodes inst =
      (by classical exact pickupLocs inst ∪ inst.stops ∪ {inst.depot, inst.school}) := rfl

@[simp, grind =]
theorem mem_activeNodes (inst : SbrpInstance V Student Bus AltMode) {v : V} :
    v ∈ activeNodes inst ↔
      v ∈ pickupLocs inst ∨ v ∈ inst.stops ∨ v = inst.depot ∨ v = inst.school := by
  classical
  rw [activeNodes_def]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Student pickup locations are contained in `activeNodes inst`. -/
theorem pickupLocs_subset_activeNodes (inst : SbrpInstance V Student Bus AltMode) :
    pickupLocs inst ⊆ activeNodes inst := by
  intro v hv
  exact (mem_activeNodes inst).mpr (Or.inl hv)

/-- Candidate bus stops are contained in `activeNodes inst`. -/
theorem stops_subset_activeNodes (inst : SbrpInstance V Student Bus AltMode) :
    inst.stops ⊆ activeNodes inst := by
  intro v hv
  exact (mem_activeNodes inst).mpr (Or.inr (Or.inl hv))

/-- The depot vertex belongs to `activeNodes inst`. -/
theorem depot_mem_activeNodes (inst : SbrpInstance V Student Bus AltMode) :
    inst.depot ∈ activeNodes inst :=
  (mem_activeNodes inst).mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- The school vertex belongs to `activeNodes inst`. -/
theorem school_mem_activeNodes (inst : SbrpInstance V Student Bus AltMode) :
    inst.school ∈ activeNodes inst :=
  (mem_activeNodes inst).mpr (Or.inr (Or.inr (Or.inr rfl)))

/-- Every student residence belongs to `activeNodes inst`. -/
theorem studentLoc_mem_activeNodes (inst : SbrpInstance V Student Bus AltMode) (s : Student) :
    inst.studentLoc s ∈ activeNodes inst :=
  pickupLocs_subset_activeNodes inst (studentLoc_mem_pickupLocs inst s)

/-- `activeNodes inst` is always nonempty because it contains `inst.depot`. -/
theorem activeNodes_nonempty (inst : SbrpInstance V Student Bus AltMode) :
    (activeNodes inst).Nonempty :=
  ⟨inst.depot, depot_mem_activeNodes inst⟩

end VertexSets

section ReachableStops

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]

/-- Set `N_s = {m ∈ M | d_{v_s m} ≤ d_s^{\max}}` of candidate bus stops reachable by walking
from student `s`'s residence. -/
noncomputable def reachableStops (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (s : Student) : Finset V := by
  classical
  exact inst.stops.filter fun m ↦
    inst.road.roadDist hconn (inst.studentLoc s) m ≤ inst.maxWalkDist s

lemma reachableStops_def (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (s : Student) :
    reachableStops inst hconn s =
      (by classical exact inst.stops.filter fun m ↦
        inst.road.roadDist hconn (inst.studentLoc s) m ≤ inst.maxWalkDist s) := rfl

@[simp, grind =]
theorem mem_reachableStops (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (s : Student) {m : V} :
    m ∈ reachableStops inst hconn s ↔
      m ∈ inst.stops ∧ inst.road.roadDist hconn (inst.studentLoc s) m ≤ inst.maxWalkDist s := by
  classical
  rw [reachableStops_def, Finset.mem_filter]

/-- Every reachable stop belongs to `inst.stops`. -/
theorem reachableStops_subset_stops (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (s : Student) :
    reachableStops inst hconn s ⊆ inst.stops := by
  intro m hm
  exact ((mem_reachableStops inst hconn s).mp hm).1

/-- Every reachable stop belongs to `activeNodes inst`. -/
theorem reachableStops_subset_activeNodes [Fintype Student]
    (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (s : Student) :
    reachableStops inst hconn s ⊆ activeNodes inst :=
  (reachableStops_subset_stops inst hconn s).trans (stops_subset_activeNodes inst)

/-- Every vertex in `N_s ∪ {v_s}` belongs to the active node set `N`. -/
theorem reachableStops_union_loc_subset_activeNodes [Fintype Student]
    (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (s : Student) [DecidableEq V] :
    reachableStops inst hconn s ∪ {inst.studentLoc s} ⊆ activeNodes inst := by
  intro v hv
  rcases Finset.mem_union.mp hv with hm | hloc
  · exact reachableStops_subset_activeNodes inst hconn s hm
  · rw [Finset.mem_singleton] at hloc
    rw [hloc]
    exact studentLoc_mem_activeNodes inst s

end ReachableStops

/-! ### ILP decision variables, objective, and feasibility predicates -/

/-- Decision variables `(x, y, z, u, K)` for the Section 3 multi-modal SBRP ILP formulation. -/
@[ext]
structure SbrpIlpDecision (V Student Bus AltMode : Type*) where
  /-- Binary arc flow variable `x_{ijk}` indicating bus `k` travels from `i` to `j`. -/
  x : V → V → Bus → ℝ
  /-- Binary visit variable `y_{ik}` indicating bus `k` visits vertex `i`. -/
  y : V → Bus → ℝ
  /-- Binary pickup variable `z_{isk}` indicating bus `k` picks up student `s` at vertex `i`. -/
  z : V → Student → Bus → ℝ
  /-- Binary alternate-mode variable `u_{sa}` indicating student `s` uses mode `a`. -/
  u : Student → AltMode → ℝ
  /-- Total number `K` of active buses dispatched. -/
  kBuses : ℝ

section ILPFormulation

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable [Fintype Student] [Fintype Bus] [Fintype AltMode]

/-- Objective function (1) of the Section 3 SBRP ILP: fixed bus fleet cost, vehicle-miles
traveled cost, and alternate-mode cost. -/
noncomputable def sbrpIlpObj (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (dv : SbrpIlpDecision V Student Bus AltMode) : ℝ :=
  inst.busFixedCost * dv.kBuses +
    inst.busPerMileCost *
      ∑ i ∈ activeNodes inst, ∑ j ∈ activeNodes inst,
        inst.road.roadDist hconn i j * ∑ k : Bus, dv.x i j k +
    ∑ a : AltMode, inst.altPerMileCost a *
      ∑ s : Student, dv.u s a * inst.road.roadDist hconn (inst.studentLoc s) inst.school

lemma sbrpIlpObj_def (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (dv : SbrpIlpDecision V Student Bus AltMode) :
    sbrpIlpObj inst hconn dv =
      inst.busFixedCost * dv.kBuses +
        inst.busPerMileCost *
          ∑ i ∈ activeNodes inst, ∑ j ∈ activeNodes inst,
            inst.road.roadDist hconn i j * ∑ k : Bus, dv.x i j k +
        ∑ a : AltMode, inst.altPerMileCost a *
          ∑ s : Student, dv.u s a *
            inst.road.roadDist hconn (inst.studentLoc s) inst.school := rfl

/-- Literal verbatim constraints (2)–(13) of the Section 3 SBRP ILP, including the unguarded
empty-subset subtour constraint `∀ Q ⊆ N` in eq. (4). -/
def IsSbrpIlpFeasibleLiteral (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (dv : SbrpIlpDecision V Student Bus AltMode) : Prop := by
  classical
  exact
    (∀ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∀ k : Bus,
      ∑ j ∈ activeNodes inst, dv.x i j k = dv.y i k ∧
        ∑ j ∈ activeNodes inst, dv.x j i k = dv.y i k) ∧
    (∀ k : Bus,
      ∑ j ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x inst.depot j k =
        ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x i inst.school k) ∧
    (∀ Q ⊆ activeNodes inst, ∀ k : Bus,
      ∑ i ∈ Q, ∑ j ∈ Q, dv.x i j k ≤ (Q.card : ℝ) - 1) ∧
    (∀ k : Bus,
      ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∑ j ∈ activeNodes inst \ {inst.depot},
        (inst.road.roadTime hconn i j + inst.stopDelay i) * dv.x i j k ≤ inst.maxTravelTime) ∧
    (∀ k : Bus,
      ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∑ s : Student,
        dv.z i s k ≤ (inst.capacity : ℝ)) ∧
    (∀ i ∈ activeNodes inst, ∀ s : Student, ∀ k : Bus, dv.z i s k ≤ dv.y i k) ∧
    (∀ s : Student,
      (∑ a : AltMode, dv.u s a) +
        ∑ i ∈ reachableStops inst hconn s ∪ {inst.studentLoc s}, ∑ k : Bus, dv.z i s k = 1) ∧
    ((∑ k : Bus, ∑ i ∈ activeNodes inst \ {inst.school}, dv.x i inst.school k = dv.kBuses) ∧
      dv.kBuses ≤ (Fintype.card Bus : ℝ)) ∧
    (∀ i ∈ activeNodes inst, ∀ j ∈ activeNodes inst, ∀ k : Bus,
      Optimization.IsBinary (dv.x i j k)) ∧
    (∀ i ∈ activeNodes inst, ∀ k : Bus, Optimization.IsBinary (dv.y i k)) ∧
    (∀ i ∈ activeNodes inst, ∀ s : Student, ∀ k : Bus, Optimization.IsBinary (dv.z i s k)) ∧
    (∀ s : Student, ∀ a : AltMode, Optimization.IsBinary (dv.u s a))

@[simp, grind =]
lemma isSbrpIlpFeasibleLiteral_iff (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (dv : SbrpIlpDecision V Student Bus AltMode) :
    IsSbrpIlpFeasibleLiteral inst hconn dv ↔
      (by
        classical
        exact
          (∀ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∀ k : Bus,
            ∑ j ∈ activeNodes inst, dv.x i j k = dv.y i k ∧
              ∑ j ∈ activeNodes inst, dv.x j i k = dv.y i k) ∧
          (∀ k : Bus,
            ∑ j ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x inst.depot j k =
              ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x i inst.school k) ∧
          (∀ Q ⊆ activeNodes inst, ∀ k : Bus,
            ∑ i ∈ Q, ∑ j ∈ Q, dv.x i j k ≤ (Q.card : ℝ) - 1) ∧
          (∀ k : Bus,
            ∑ i ∈ activeNodes inst \ {inst.depot, inst.school},
              ∑ j ∈ activeNodes inst \ {inst.depot},
                (inst.road.roadTime hconn i j + inst.stopDelay i) * dv.x i j k ≤
                  inst.maxTravelTime) ∧
          (∀ k : Bus,
            ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∑ s : Student,
              dv.z i s k ≤ (inst.capacity : ℝ)) ∧
          (∀ i ∈ activeNodes inst, ∀ s : Student, ∀ k : Bus, dv.z i s k ≤ dv.y i k) ∧
          (∀ s : Student,
            (∑ a : AltMode, dv.u s a) +
              ∑ i ∈ reachableStops inst hconn s ∪ {inst.studentLoc s},
                ∑ k : Bus, dv.z i s k = 1) ∧
          ((∑ k : Bus, ∑ i ∈ activeNodes inst \ {inst.school},
            dv.x i inst.school k = dv.kBuses) ∧ dv.kBuses ≤ (Fintype.card Bus : ℝ)) ∧
          (∀ i ∈ activeNodes inst, ∀ j ∈ activeNodes inst, ∀ k : Bus,
            Optimization.IsBinary (dv.x i j k)) ∧
          (∀ i ∈ activeNodes inst, ∀ k : Bus, Optimization.IsBinary (dv.y i k)) ∧
          (∀ i ∈ activeNodes inst, ∀ s : Student, ∀ k : Bus,
            Optimization.IsBinary (dv.z i s k)) ∧
          (∀ s : Student, ∀ a : AltMode, Optimization.IsBinary (dv.u s a))) := Iff.rfl

/-- Repaired feasibility predicate for the Section 3 SBRP ILP (eqs. (2)–(13)), restricting the
subtour elimination constraint (4) to nonempty subsets `Q.Nonempty`. -/
def IsSbrpIlpFeasible (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (dv : SbrpIlpDecision V Student Bus AltMode) : Prop := by
  classical
  exact
    (∀ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∀ k : Bus,
      ∑ j ∈ activeNodes inst, dv.x i j k = dv.y i k ∧
        ∑ j ∈ activeNodes inst, dv.x j i k = dv.y i k) ∧
    (∀ k : Bus,
      ∑ j ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x inst.depot j k =
        ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x i inst.school k) ∧
    (∀ Q ⊆ activeNodes inst, Q.Nonempty → ∀ k : Bus,
      ∑ i ∈ Q, ∑ j ∈ Q, dv.x i j k ≤ (Q.card : ℝ) - 1) ∧
    (∀ k : Bus,
      ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∑ j ∈ activeNodes inst \ {inst.depot},
        (inst.road.roadTime hconn i j + inst.stopDelay i) * dv.x i j k ≤ inst.maxTravelTime) ∧
    (∀ k : Bus,
      ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∑ s : Student,
        dv.z i s k ≤ (inst.capacity : ℝ)) ∧
    (∀ i ∈ activeNodes inst, ∀ s : Student, ∀ k : Bus, dv.z i s k ≤ dv.y i k) ∧
    (∀ s : Student,
      (∑ a : AltMode, dv.u s a) +
        ∑ i ∈ reachableStops inst hconn s ∪ {inst.studentLoc s}, ∑ k : Bus, dv.z i s k = 1) ∧
    ((∑ k : Bus, ∑ i ∈ activeNodes inst \ {inst.school}, dv.x i inst.school k = dv.kBuses) ∧
      dv.kBuses ≤ (Fintype.card Bus : ℝ)) ∧
    (∀ i ∈ activeNodes inst, ∀ j ∈ activeNodes inst, ∀ k : Bus,
      Optimization.IsBinary (dv.x i j k)) ∧
    (∀ i ∈ activeNodes inst, ∀ k : Bus, Optimization.IsBinary (dv.y i k)) ∧
    (∀ i ∈ activeNodes inst, ∀ s : Student, ∀ k : Bus, Optimization.IsBinary (dv.z i s k)) ∧
    (∀ s : Student, ∀ a : AltMode, Optimization.IsBinary (dv.u s a))

@[simp, grind =]
lemma isSbrpIlpFeasible_iff (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (dv : SbrpIlpDecision V Student Bus AltMode) :
    IsSbrpIlpFeasible inst hconn dv ↔
      (by
        classical
        exact
          (∀ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∀ k : Bus,
            ∑ j ∈ activeNodes inst, dv.x i j k = dv.y i k ∧
              ∑ j ∈ activeNodes inst, dv.x j i k = dv.y i k) ∧
          (∀ k : Bus,
            ∑ j ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x inst.depot j k =
              ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x i inst.school k) ∧
          (∀ Q ⊆ activeNodes inst, Q.Nonempty → ∀ k : Bus,
            ∑ i ∈ Q, ∑ j ∈ Q, dv.x i j k ≤ (Q.card : ℝ) - 1) ∧
          (∀ k : Bus,
            ∑ i ∈ activeNodes inst \ {inst.depot, inst.school},
              ∑ j ∈ activeNodes inst \ {inst.depot},
                (inst.road.roadTime hconn i j + inst.stopDelay i) * dv.x i j k ≤
                  inst.maxTravelTime) ∧
          (∀ k : Bus,
            ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∑ s : Student,
              dv.z i s k ≤ (inst.capacity : ℝ)) ∧
          (∀ i ∈ activeNodes inst, ∀ s : Student, ∀ k : Bus, dv.z i s k ≤ dv.y i k) ∧
          (∀ s : Student,
            (∑ a : AltMode, dv.u s a) +
              ∑ i ∈ reachableStops inst hconn s ∪ {inst.studentLoc s},
                ∑ k : Bus, dv.z i s k = 1) ∧
          ((∑ k : Bus, ∑ i ∈ activeNodes inst \ {inst.school},
            dv.x i inst.school k = dv.kBuses) ∧ dv.kBuses ≤ (Fintype.card Bus : ℝ)) ∧
          (∀ i ∈ activeNodes inst, ∀ j ∈ activeNodes inst, ∀ k : Bus,
            Optimization.IsBinary (dv.x i j k)) ∧
          (∀ i ∈ activeNodes inst, ∀ k : Bus, Optimization.IsBinary (dv.y i k)) ∧
          (∀ i ∈ activeNodes inst, ∀ s : Student, ∀ k : Bus,
            Optimization.IsBinary (dv.z i s k)) ∧
          (∀ s : Student, ∀ a : AltMode, Optimization.IsBinary (dv.u s a))) := Iff.rfl

/-- Optimality predicate for the repaired Section 3 SBRP ILP formulation. -/
def IsSbrpIlpOptimal (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (dv : SbrpIlpDecision V Student Bus AltMode) : Prop :=
  IsSbrpIlpFeasible inst hconn dv ∧
    ∀ dv' : SbrpIlpDecision V Student Bus AltMode,
      IsSbrpIlpFeasible inst hconn dv' → sbrpIlpObj inst hconn dv ≤ sbrpIlpObj inst hconn dv'

@[simp, grind =]
lemma isSbrpIlpOptimal_iff (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (dv : SbrpIlpDecision V Student Bus AltMode) :
    IsSbrpIlpOptimal inst hconn dv ↔
      IsSbrpIlpFeasible inst hconn dv ∧
        ∀ dv' : SbrpIlpDecision V Student Bus AltMode,
          IsSbrpIlpFeasible inst hconn dv' →
            sbrpIlpObj inst hconn dv ≤ sbrpIlpObj inst hconn dv' := Iff.rfl

/-- An optimal decision vector is feasible. -/
theorem IsSbrpIlpOptimal.isFeasible {inst : SbrpInstance V Student Bus AltMode}
    {hconn : Quiver.IsStronglyConnected V} {dv : SbrpIlpDecision V Student Bus AltMode}
    (h : IsSbrpIlpOptimal inst hconn dv) : IsSbrpIlpFeasible inst hconn dv := h.1

/-- An optimal decision vector achieves objective value at most that of any feasible vector. -/
theorem IsSbrpIlpOptimal.le_obj {inst : SbrpInstance V Student Bus AltMode}
    {hconn : Quiver.IsStronglyConnected V} {dv dv' : SbrpIlpDecision V Student Bus AltMode}
    (h : IsSbrpIlpOptimal inst hconn dv) (hdv' : IsSbrpIlpFeasible inst hconn dv') :
    sbrpIlpObj inst hconn dv ≤ sbrpIlpObj inst hconn dv' := h.2 dv' hdv'

/-- Literal feasibility implies repaired feasibility. -/
theorem IsSbrpIlpFeasibleLiteral.isSbrpIlpFeasible {inst : SbrpInstance V Student Bus AltMode}
    {hconn : Quiver.IsStronglyConnected V} {dv : SbrpIlpDecision V Student Bus AltMode}
    (h : IsSbrpIlpFeasibleLiteral inst hconn dv) : IsSbrpIlpFeasible inst hconn dv := by
  classical
  refine ⟨h.1, h.2.1, fun Q hQ _ k ↦ h.2.2.1 Q hQ k, h.2.2.2⟩

/-- **Note 1 (eq. (4) empty-subset infeasibility)**: whenever the bus fleet `Bus` is nonempty,
no decision vector satisfies the literal Section 3 ILP formulation (`IsSbrpIlpFeasibleLiteral`),
because instantiating `Q = ∅` in eq. (4) forces `0 ≤ -1`. -/
theorem not_isSbrpIlpFeasibleLiteral [Nonempty Bus]
    (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)
    (dv : SbrpIlpDecision V Student Bus AltMode) :
    ¬ IsSbrpIlpFeasibleLiteral inst hconn dv := by
  intro h
  rw [isSbrpIlpFeasibleLiteral_iff] at h
  obtain ⟨k⟩ := ‹Nonempty Bus›
  have hq := h.2.2.1 ∅ (Finset.empty_subset _) k
  simp at hq
  linarith

section FeasibleProjections

variable {inst : SbrpInstance V Student Bus AltMode} {hconn : Quiver.IsStronglyConnected V}
variable {dv : SbrpIlpDecision V Student Bus AltMode}

/-- Flow conservation (2) at intermediate vertices `i ∈ N \ {v_0, v_d}`. -/
theorem IsSbrpIlpFeasible.flow_conservation (h : IsSbrpIlpFeasible inst hconn dv)
    {i : V} (hi : i ∈ activeNodes inst) (hi0 : i ≠ inst.depot) (hid : i ≠ inst.school)
    (k : Bus) :
    ∑ j ∈ activeNodes inst, dv.x i j k = dv.y i k ∧
      ∑ j ∈ activeNodes inst, dv.x j i k = dv.y i k := by
  classical
  exact h.1 i (Finset.mem_sdiff.mpr ⟨hi, by simp [hi0, hid]⟩) k

/-- Depot-to-school route balance (3) for each bus `k`. -/
theorem IsSbrpIlpFeasible.depot_school_balance [DecidableEq V]
    (h : IsSbrpIlpFeasible inst hconn dv) (k : Bus) :
    ∑ j ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x inst.depot j k =
      ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, dv.x i inst.school k :=
  (Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl).trans <|
    (h.2.1 k).trans (Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl)

/-- Subtour elimination (4) for nonempty subsets `Q ⊆ N` under `IsSbrpIlpFeasible`. -/
theorem IsSbrpIlpFeasible.subtour_elim (h : IsSbrpIlpFeasible inst hconn dv)
    {Q : Finset V} (hQ : Q ⊆ activeNodes inst) (hQne : Q.Nonempty) (k : Bus) :
    ∑ i ∈ Q, ∑ j ∈ Q, dv.x i j k ≤ (Q.card : ℝ) - 1 :=
  h.2.2.1 Q hQ hQne k

/-- Maximum route travel-time constraint (5) for each bus `k` (`main.tex:424`), including
stop pickup delays `t^{delay}_i` over `i ∈ N \ {v_0, v_d}` and `j ∈ N \ {v_0}`. -/
theorem IsSbrpIlpFeasible.max_travel_time [DecidableEq V]
    (h : IsSbrpIlpFeasible inst hconn dv) (k : Bus) :
    ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∑ j ∈ activeNodes inst \ {inst.depot},
      (inst.road.roadTime hconn i j + inst.stopDelay i) * dv.x i j k ≤ inst.maxTravelTime := by
  refine le_of_eq_of_le (Finset.sum_congr (by ext x; simp) fun _ _ ↦
    Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl) (h.2.2.2.1 k)

/-- Bus capacity constraint (6) for each bus `k` (`main.tex:425`) over `i ∈ N \ {v_0, v_d}`. -/
theorem IsSbrpIlpFeasible.capacity_le [DecidableEq V] (h : IsSbrpIlpFeasible inst hconn dv)
    (k : Bus) :
    ∑ i ∈ activeNodes inst \ {inst.depot, inst.school}, ∑ s : Student,
      dv.z i s k ≤ (inst.capacity : ℝ) := by
  refine le_of_eq_of_le (Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl) (h.2.2.2.2.1 k)

/-- Pickup-requires-visit linking constraint (7). -/
theorem IsSbrpIlpFeasible.pickup_requires_visit (h : IsSbrpIlpFeasible inst hconn dv)
    {i : V} (hi : i ∈ activeNodes inst) (s : Student) (k : Bus) :
    dv.z i s k ≤ dv.y i k :=
  h.2.2.2.2.2.1 i hi s k

/-- Multi-modal student assignment constraint (8) for each student `s`. -/
theorem IsSbrpIlpFeasible.student_assigned [DecidableEq V]
    (h : IsSbrpIlpFeasible inst hconn dv) (s : Student) :
    (∑ a : AltMode, dv.u s a) +
      ∑ i ∈ reachableStops inst hconn s ∪ {inst.studentLoc s}, ∑ k : Bus, dv.z i s k = 1 := by
  refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl))
    (h.2.2.2.2.2.2.1 s)

/-- Active bus count equality `∑ k, ∑ i ∈ N \ {v_d}, x_{i v_d k} = K` from eq. (9). -/
theorem IsSbrpIlpFeasible.bus_count_eq (h : IsSbrpIlpFeasible inst hconn dv) :
    (by classical exact
      ∑ k : Bus, ∑ i ∈ activeNodes inst \ {inst.school}, dv.x i inst.school k) = dv.kBuses :=
  h.2.2.2.2.2.2.2.1.1

/-- Fleet size bound `K ≤ |B|` from eq. (9). -/
theorem IsSbrpIlpFeasible.bus_count_le (h : IsSbrpIlpFeasible inst hconn dv) :
    dv.kBuses ≤ (Fintype.card Bus : ℝ) :=
  h.2.2.2.2.2.2.2.1.2

/-- Integrality/binary constraint (10) on `x_{ijk}` for `i, j ∈ N`. -/
theorem IsSbrpIlpFeasible.x_binary (h : IsSbrpIlpFeasible inst hconn dv)
    {i j : V} (hi : i ∈ activeNodes inst) (hj : j ∈ activeNodes inst) (k : Bus) :
    Optimization.IsBinary (dv.x i j k) :=
  h.2.2.2.2.2.2.2.2.1 i hi j hj k

/-- Integrality/binary constraint (11) on `y_{ik}` for `i ∈ N`. -/
theorem IsSbrpIlpFeasible.y_binary (h : IsSbrpIlpFeasible inst hconn dv)
    {i : V} (hi : i ∈ activeNodes inst) (k : Bus) :
    Optimization.IsBinary (dv.y i k) :=
  h.2.2.2.2.2.2.2.2.2.1 i hi k

/-- Integrality/binary constraint (12) on `z_{isk}` for `i ∈ N`. -/
theorem IsSbrpIlpFeasible.z_binary (h : IsSbrpIlpFeasible inst hconn dv)
    {i : V} (hi : i ∈ activeNodes inst) (s : Student) (k : Bus) :
    Optimization.IsBinary (dv.z i s k) :=
  h.2.2.2.2.2.2.2.2.2.2.1 i hi s k

/-- Integrality/binary constraint (13) on `u_{sa}`. -/
theorem IsSbrpIlpFeasible.u_binary (h : IsSbrpIlpFeasible inst hconn dv)
    (s : Student) (a : AltMode) :
    Optimization.IsBinary (dv.u s a) :=
  h.2.2.2.2.2.2.2.2.2.2.2 s a

/-- Nonnegativity `0 ≤ K` of the active bus count for every feasible decision vector. -/
theorem IsSbrpIlpFeasible.kBuses_nonneg (h : IsSbrpIlpFeasible inst hconn dv) : 0 ≤ dv.kBuses := by
  classical
  rw [← h.bus_count_eq]
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i hi ↦ ?_
  have hiN : i ∈ activeNodes inst := (Finset.mem_sdiff.mp hi).1
  exact (h.x_binary hiN (school_mem_activeNodes inst) k).nonneg

/-- Under nonnegative bus and alternate-mode cost coefficients, every feasible decision vector
has nonnegative ILP objective value. -/
theorem sbrpIlpObj_nonneg (h : IsSbrpIlpFeasible inst hconn dv)
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a : AltMode, 0 ≤ inst.altPerMileCost a) :
    0 ≤ sbrpIlpObj inst hconn dv := by
  rw [sbrpIlpObj_def]
  refine add_nonneg (add_nonneg (mul_nonneg hfix h.kBuses_nonneg) ?_) ?_
  · refine mul_nonneg hper (Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_)
    refine mul_nonneg (inst.road.roadDist_nonneg hconn i j) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact (h.x_binary hi hj k).nonneg
  · refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (halt a) (Finset.sum_nonneg fun s _ ↦ ?_)
    exact mul_nonneg (h.u_binary s a).nonneg
      (inst.road.roadDist_nonneg hconn (inst.studentLoc s) inst.school)

end FeasibleProjections

end ILPFormulation

/-! ### Concrete non-degenerate `Fin 5` SBRP witness -/

section SampleWitness

attribute [local instance] sampleRoadQuiver

/-- Concrete non-degenerate SBRP instance on `sampleRoadNetwork`: `5` vertices (`0` depot,
`1, 2` student homes, `3` candidate stop, `4` school), `2` students, `1` bus of capacity `3`,
`1` alternate mode, positive costs, and walking bound `2` (reachable for student `0`, unreachable
for student `1`). -/
def sampleSbrpInstance : SbrpInstance (Fin 5) (Fin 2) (Fin 1) (Fin 1) where
  road := sampleRoadNetwork
  studentLoc s := if s = 0 then 1 else 2
  stops := {3}
  depot := 0
  school := 4
  capacity := 3
  maxTravelTime := 8
  stopDelay v := if v = 3 then 1 else 0
  stopDelay_nonneg v := by split_ifs <;> norm_num
  maxWalkDist _ := 2
  busFixedCost := 100
  busPerMileCost := 2
  altPerMileCost _ := 20

@[simp] lemma sampleSbrpInstance_road : sampleSbrpInstance.road = sampleRoadNetwork := rfl
@[simp] lemma sampleSbrpInstance_studentLoc (s : Fin 2) :
    sampleSbrpInstance.studentLoc s = if s = 0 then 1 else 2 := rfl
@[simp] lemma sampleSbrpInstance_stops : sampleSbrpInstance.stops = {3} := rfl
@[simp] lemma sampleSbrpInstance_depot : sampleSbrpInstance.depot = 0 := rfl
@[simp] lemma sampleSbrpInstance_school : sampleSbrpInstance.school = 4 := rfl
@[simp] lemma sampleSbrpInstance_capacity : sampleSbrpInstance.capacity = 3 := rfl
@[simp] lemma sampleSbrpInstance_maxTravelTime : sampleSbrpInstance.maxTravelTime = 8 := rfl
@[simp] lemma sampleSbrpInstance_stopDelay (v : Fin 5) :
    sampleSbrpInstance.stopDelay v = if v = 3 then 1 else 0 := rfl
@[simp] lemma sampleSbrpInstance_busFixedCost : sampleSbrpInstance.busFixedCost = 100 := rfl
@[simp] lemma sampleSbrpInstance_busPerMileCost : sampleSbrpInstance.busPerMileCost = 2 := rfl
@[simp] lemma sampleSbrpInstance_altPerMileCost (a : Fin 1) :
    sampleSbrpInstance.altPerMileCost a = 20 := rfl

/-- Pickup locations of `sampleSbrpInstance` are `{1, 2}`. -/
lemma pickupLocs_sampleSbrpInstance :
    pickupLocs sampleSbrpInstance = ({1, 2} : Finset (Fin 5)) := by
  ext v
  rw [mem_pickupLocs]
  fin_cases v <;> simp [sampleSbrpInstance, Fin.exists_fin_two]

/-- Candidate stop `3` is within walking range `2` for student `0` at vertex `1`. -/
lemma reachableStops_sampleSbrpInstance_zero :
    reachableStops sampleSbrpInstance isStronglyConnected_sampleRoadQuiver 0 =
      ({3} : Finset (Fin 5)) := by
  ext m
  rw [mem_reachableStops]
  fin_cases m <;> simp [sampleSbrpInstance, sampleRoadNetwork_roadDist]

/-- Candidate stop `3` is beyond walking range `2` for student `1` at vertex `2`. -/
lemma reachableStops_sampleSbrpInstance_one :
    reachableStops sampleSbrpInstance isStronglyConnected_sampleRoadQuiver 1 =
      (∅ : Finset (Fin 5)) := by
  ext m
  rw [mem_reachableStops]
  fin_cases m <;> simp [sampleSbrpInstance, sampleRoadNetwork_roadDist]; norm_num

/-- All five vertices of `sampleRoadQuiver` are active nodes in `sampleSbrpInstance`. -/
lemma activeNodes_sampleSbrpInstance :
    activeNodes sampleSbrpInstance = (Finset.univ : Finset (Fin 5)) := by
  rw [Finset.eq_univ_iff_forall]
  intro v
  rw [mem_activeNodes, pickupLocs_sampleSbrpInstance]
  fin_cases v <;> simp [sampleSbrpInstance]

/-- Concrete feasible routing decision for `sampleSbrpInstance`: the single bus traverses
`0 → 3 → 2 → 4`, picking up student `0` at stop `3` (who walks distance `1 ≤ 2`) and student `1`
door-to-door at residence `2`. -/
def sampleSbrpDecision : SbrpIlpDecision (Fin 5) (Fin 2) (Fin 1) (Fin 1) where
  x i j _ := if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 4) then 1 else 0
  y i _ := if i = 2 ∨ i = 3 then 1 else 0
  z i s _ := if (i = 3 ∧ s = 0) ∨ (i = 2 ∧ s = 1) then 1 else 0
  u _ _ := 0
  kBuses := 1

private lemma sampleSbrpDecision_subtour (Q : Finset (Fin 5)) (hQne : Q.Nonempty) :
    ∑ i ∈ Q, ∑ j ∈ Q, sampleSbrpDecision.x i j 0 ≤ (Q.card : ℝ) - 1 := by
  have hsum : ∑ i ∈ Q, ∑ j ∈ Q, sampleSbrpDecision.x i j 0 =
      (if (0 : Fin 5) ∈ Q then if (3 : Fin 5) ∈ Q then (1 : ℝ) else 0 else 0) +
      (if (3 : Fin 5) ∈ Q then if (2 : Fin 5) ∈ Q then (1 : ℝ) else 0 else 0) +
      (if (2 : Fin 5) ∈ Q then if (4 : Fin 5) ∈ Q then (1 : ℝ) else 0 else 0) := by
    have hsplit : ∀ i ∈ Q, ∑ j ∈ Q, sampleSbrpDecision.x i j 0 =
        (if i = 0 then if (3 : Fin 5) ∈ Q then (1 : ℝ) else 0 else 0) +
        (if i = 3 then if (2 : Fin 5) ∈ Q then (1 : ℝ) else 0 else 0) +
        (if i = 2 then if (4 : Fin 5) ∈ Q then (1 : ℝ) else 0 else 0) := by
      intro i _
      have hx : ∀ j : Fin 5, sampleSbrpDecision.x i j 0 =
          (if i = 0 then if j = 3 then (1 : ℝ) else 0 else 0) +
          (if i = 3 then if j = 2 then (1 : ℝ) else 0 else 0) +
          (if i = 2 then if j = 4 then (1 : ℝ) else 0 else 0) := by
        intro j
        fin_cases i <;> fin_cases j <;> simp [sampleSbrpDecision]
      simp only [hx, Finset.sum_add_distrib]
      fin_cases i <;> simp
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hcard : (Q.card : ℝ) =
      (if (0 : Fin 5) ∈ Q then (1 : ℝ) else 0) +
      (if (1 : Fin 5) ∈ Q then (1 : ℝ) else 0) +
      (if (2 : Fin 5) ∈ Q then (1 : ℝ) else 0) +
      (if (3 : Fin 5) ∈ Q then (1 : ℝ) else 0) +
      (if (4 : Fin 5) ∈ Q then (1 : ℝ) else 0) := by
    have hsum1 : (Q.card : ℝ) = ∑ v : Fin 5, if v ∈ Q then (1 : ℝ) else 0 := by
      simp [Finset.sum_ite_mem]
    rw [hsum1, Fin.sum_univ_five]
  have hq1 : (1 : ℝ) ≤ (Q.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hQne
  have h1nn : (0 : ℝ) ≤ if (1 : Fin 5) ∈ Q then 1 else 0 := by
    split_ifs <;> norm_num
  rw [hsum]
  by_cases h0 : (0 : Fin 5) ∈ Q <;>
    by_cases h2 : (2 : Fin 5) ∈ Q <;>
    by_cases h3 : (3 : Fin 5) ∈ Q <;>
    by_cases h4 : (4 : Fin 5) ∈ Q <;>
    simp only [h0, h2, h3, h4, ↓reduceIte]
  all_goals first
    | linarith
    | (rw [hcard]; simp only [h0, h2, h3, h4, ↓reduceIte]; linarith)

/-- Non-vacuity check: `sampleSbrpDecision` satisfies every constraint (2)–(13) of the repaired
Section 3 SBRP ILP (`IsSbrpIlpFeasible`). -/
theorem isSbrpIlpFeasible_sampleSbrpDecision :
    IsSbrpIlpFeasible sampleSbrpInstance isStronglyConnected_sampleRoadQuiver
      sampleSbrpDecision := by
  classical
  rw [isSbrpIlpFeasible_iff]
  have hN : activeNodes sampleSbrpInstance = Finset.univ := activeNodes_sampleSbrpInstance
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi k
    fin_cases k; dsimp
    rw [hN]
    fin_cases i <;> simp [sampleSbrpInstance, sampleSbrpDecision] at hi ⊢
  · intro k
    fin_cases k; dsimp
    refine (Finset.sum_congr (s₂ := ({1, 2, 3} : Finset (Fin 5)))
      (by ext x; fin_cases x <;> simp [sampleSbrpInstance]) fun _ _ ↦ rfl).trans ?_
    refine Eq.trans ?_ (Finset.sum_congr (s₂ := ({1, 2, 3} : Finset (Fin 5)))
      (by ext x; fin_cases x <;> simp [sampleSbrpInstance]) fun _ _ ↦ rfl).symm
    simp [sampleSbrpDecision]
  · intro Q _ hQne k
    fin_cases k; dsimp
    exact sampleSbrpDecision_subtour Q hQne
  · intro k
    fin_cases k; dsimp
    refine le_trans (le_of_eq (Finset.sum_congr (s₂ := ({1, 2, 3} : Finset (Fin 5)))
      (by ext x; fin_cases x <;> simp [sampleSbrpInstance])
      fun _ _ ↦ Finset.sum_congr (s₂ := ({1, 2, 3, 4} : Finset (Fin 5)))
        (by ext x; fin_cases x <;> simp [sampleSbrpInstance]) fun _ _ ↦ rfl)) ?_
    simp [sampleRoadNetwork_roadTime, sampleSbrpDecision]
    norm_num
  · intro k
    fin_cases k; dsimp
    refine le_trans (le_of_eq (Finset.sum_congr (s₂ := ({1, 2, 3} : Finset (Fin 5)))
      (by ext x; fin_cases x <;> simp [sampleSbrpInstance]) fun _ _ ↦ rfl)) ?_
    simp only [Fin.sum_univ_two, sampleSbrpDecision]
    norm_num
  · intro i _ s k
    fin_cases k; fin_cases i <;> fin_cases s <;> norm_num [sampleSbrpDecision]
  · intro s
    fin_cases s <;> dsimp
    · refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr
        (s₂ := ({1, 3} : Finset (Fin 5)))
        (by ext x; fin_cases x <;> simp [sampleSbrpInstance, sampleRoadNetwork_roadDist])
        fun _ _ ↦ rfl)) ?_
      simp [sampleSbrpDecision]
    · refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr
        (s₂ := ({2} : Finset (Fin 5)))
        (by ext x; fin_cases x <;> simp [sampleSbrpInstance, sampleRoadNetwork_roadDist]; norm_num)
        fun _ _ ↦ rfl)) ?_
      simp [sampleSbrpDecision]
  · rw [Fin.sum_univ_one]
    refine (Finset.sum_congr (s₂ := ({0, 1, 2, 3} : Finset (Fin 5)))
      (by ext x; fin_cases x <;> simp [sampleSbrpInstance]) fun _ _ ↦ rfl).trans ?_
    simp [sampleSbrpInstance, sampleSbrpDecision]
  · norm_num [sampleSbrpDecision]
  · intro i _ j _ k
    fin_cases k
    exact Optimization.isBinary_ite _
  · intro i _ k
    fin_cases k
    exact Optimization.isBinary_ite _
  · intro i _ s k
    fin_cases k
    exact Optimization.isBinary_ite _
  · intro s a
    exact Optimization.isBinary_zero

/-- Direct verification of Note 1 on `sampleSbrpInstance` and `sampleSbrpDecision`:
even the feasible route `0 → 3 → 2 → 4` fails the literal constraint (4) at `Q = ∅`. -/
theorem not_isSbrpIlpFeasibleLiteral_sampleSbrpDecision :
    ¬ IsSbrpIlpFeasibleLiteral sampleSbrpInstance isStronglyConnected_sampleRoadQuiver
      sampleSbrpDecision :=
  not_isSbrpIlpFeasibleLiteral sampleSbrpInstance isStronglyConnected_sampleRoadQuiver
    sampleSbrpDecision

/-- Exact ILP objective value `100 * 1 + 2 * (2 + 2 + 3) + 0 = 114` for
`sampleSbrpDecision`. -/
theorem sbrpIlpObj_sampleSbrpDecision :
    sbrpIlpObj sampleSbrpInstance isStronglyConnected_sampleRoadQuiver
      sampleSbrpDecision = 114 := by
  rw [sbrpIlpObj_def, activeNodes_sampleSbrpInstance]
  simp only [sampleSbrpInstance, sampleRoadNetwork_roadDist, Fin.sum_univ_five, Fin.sum_univ_one,
    Fin.sum_univ_two, sampleSbrpDecision]
  norm_num

end SampleWitness

end Papers.arxiv_2009_13468
