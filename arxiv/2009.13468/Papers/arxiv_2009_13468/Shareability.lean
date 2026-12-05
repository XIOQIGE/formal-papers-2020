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

public import Papers.arxiv_2009_13468.ProblemILP
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shareability Network, Student-Trip Graph, and Clique Necessity

Section 4.1 shareability decomposition of the Single School Routing Problem (SSRP):

1. **Multi-modal trips and open-route travel metrics**: `SbrpTrip`, `SbrpTrip.studentsSet`,
   `busTripDelay`, `busTripTime` (combining shortest-path open-route travel time with stop pickup
   delays `t^{delay}_i` matching Section 3 eq. (5)), `busTripDist`, `altTripDist`, and `tripDist`
   inheriting nonnegativity and subset monotonicity from `minOpenRouteCost_mono`.
2. **Feasible bus trips and trip sets**: `IsBusTripFeasible`, `IsBusTripFeasible.mono`,
   `feasibleBusTrips`, and `feasibleTrips`.
3. **Shareability network and Student-Trip bipartite graph**: `shareabilityGraph` and
   `studentTripGraph` with bipartiteness (`studentTripGraph_bipartite`).
4. **Clique necessity and non-sufficiency (Lemma 1)**:
   `IsBusTripFeasible.isClique_shareabilityGraph` and `exists_clique_not_isBusTripFeasible`
   (strongly connected `Fin 4` network, `C = 3`, 3 students).

## Main declarations

- `SbrpTrip`, `SbrpTrip.studentsSet`, `busTripDelay`, `busTripTime`, `busTripDist`,
  `altTripDist`, `tripDist`.
- `IsBusTripFeasible`, `IsBusTripFeasible.mono`, `feasibleBusTrips`, `feasibleTrips`.
- `shareabilityGraph`, `studentTripGraph`, `studentTripGraph_bipartite`.
- `IsBusTripFeasible.isClique_shareabilityGraph`, `cliqueCounterexampleQuiver`,
  `cliqueCounterexampleRoadNetwork`, `cliqueCounterexampleInstance`,
  `exists_clique_not_isBusTripFeasible`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 4.1, `\label{sec:method}`,
  `\label{lemma}`, lines 457–492; Section 4.2, Claim 1, lines 617–630).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2009_13468

/-! ### Multi-modal trip configurations and travel metrics -/

/-- A trip configuration in the student-trip graph: either a school bus trip serving a finite set
of students, or a direct alternate-mode trip for a single student. -/
inductive SbrpTrip (Student AltMode : Type*) where
  | bus (students : Finset Student)
  | alt (student : Student) (mode : AltMode)
  deriving DecidableEq

namespace SbrpTrip

/-- The set `S(τ)` of students participating in trip `τ`. -/
def studentsSet {Student AltMode : Type*} : SbrpTrip Student AltMode → Finset Student
  | .bus students => students
  | .alt student _ => {student}

lemma studentsSet_def {Student AltMode : Type*} (τ : SbrpTrip Student AltMode) :
    τ.studentsSet = match τ with | .bus students => students | .alt student _ => {student} := rfl

@[simp, grind =] lemma studentsSet_bus {Student AltMode : Type*} (students : Finset Student) :
    (SbrpTrip.bus students : SbrpTrip Student AltMode).studentsSet = students := rfl

@[simp, grind =] lemma studentsSet_alt {Student AltMode : Type*} (student : Student)
    (mode : AltMode) : (SbrpTrip.alt student mode).studentsSet = {student} := rfl

end SbrpTrip

section BusTripDelay

variable {V Student Bus AltMode : Type*} [Quiver V]
variable (inst : SbrpInstance V Student Bus AltMode)

/-- Total pickup delay `∑ v ∈ P.image inst.studentLoc, inst.stopDelay v` incurred at the distinct
pickup locations of student subset `P`. -/
noncomputable def busTripDelay (P : Finset Student) : ℝ := by
  classical
  exact ∑ v ∈ P.image inst.studentLoc, inst.stopDelay v

lemma busTripDelay_def (P : Finset Student) : busTripDelay inst P =
    (by classical exact ∑ v ∈ P.image inst.studentLoc, inst.stopDelay v) := rfl

@[simp] theorem busTripDelay_empty : busTripDelay inst ∅ = 0 := by
  classical
  simp [busTripDelay_def]

@[simp] theorem busTripDelay_singleton (s : Student) :
    busTripDelay inst {s} = inst.stopDelay (inst.studentLoc s) := by
  classical
  simp [busTripDelay_def]

/-- Every bus-trip pickup delay is nonnegative. -/
theorem busTripDelay_nonneg (P : Finset Student) : 0 ≤ busTripDelay inst P := by
  classical
  rw [busTripDelay_def]
  exact Finset.sum_nonneg fun v _ ↦ inst.stopDelay_nonneg v

/-- Subset monotonicity of bus-trip pickup delay (`Q ⊆ P → delay(Q) ≤ delay(P)`). -/
theorem busTripDelay_mono {Q P : Finset Student} (hQP : Q ⊆ P) :
    busTripDelay inst Q ≤ busTripDelay inst P := by
  classical
  rw [busTripDelay_def, busTripDelay_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image hQP)
    fun v _ _ ↦ inst.stopDelay_nonneg v

/-- If `inst.stopDelay` vanishes on every student's residence in `P`, then `busTripDelay` is `0`. -/
theorem busTripDelay_eq_zero {P : Finset Student}
    (h : ∀ s ∈ P, inst.stopDelay (inst.studentLoc s) = 0) :
    busTripDelay inst P = 0 := by
  classical
  rw [busTripDelay_def]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  rcases Finset.mem_image.mp hv with ⟨s, hs, rfl⟩
  exact h s hs

end BusTripDelay

section TripMetrics

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)

/-- Minimum open-route riding time for a bus picking up student set `P` and ending at
`inst.school`, combining shortest-path travel time with stop pickup delays `t^{delay}_i`
matching Section 3 eq. (5) (`main.tex:424`). -/
noncomputable def busTripTime (P : Finset Student) : ℝ :=
  minOpenRouteCost (inst.road.roadTime hconn) inst.studentLoc inst.school P +
    busTripDelay inst P

lemma busTripTime_def (P : Finset Student) : busTripTime inst hconn P =
    minOpenRouteCost (inst.road.roadTime hconn) inst.studentLoc inst.school P +
      busTripDelay inst P := rfl

@[simp] theorem busTripTime_empty : busTripTime inst hconn ∅ = 0 := by
  simp [busTripTime_def]

@[simp] theorem busTripTime_singleton (s : Student) :
    busTripTime inst hconn {s} =
      inst.road.roadTime hconn (inst.studentLoc s) inst.school +
        inst.stopDelay (inst.studentLoc s) := by
  simp [busTripTime_def]

/-- Every open-route bus trip riding time is nonnegative. -/
theorem busTripTime_nonneg (P : Finset Student) : 0 ≤ busTripTime inst hconn P :=
  add_nonneg (minOpenRouteCost_nonneg (inst.road.roadTime_nonneg hconn) _ _ _)
    (busTripDelay_nonneg inst P)

/-- Subset monotonicity of open-route bus riding time (`Q ⊆ P → t(Q) ≤ t(P)`). -/
theorem busTripTime_mono {Q P : Finset Student} (hQP : Q ⊆ P) :
    busTripTime inst hconn Q ≤ busTripTime inst hconn P :=
  add_le_add
    (minOpenRouteCost_mono
      (inst.road.roadTime_nonneg hconn) (inst.road.roadTime_triangle hconn) _ _ hQP)
    (busTripDelay_mono inst hQP)

/-- Minimum open-route travel distance for a bus picking up `P` ending at `inst.school`. -/
noncomputable def busTripDist (P : Finset Student) : ℝ :=
  minOpenRouteCost (inst.road.roadDist hconn) inst.studentLoc inst.school P

lemma busTripDist_def (P : Finset Student) : busTripDist inst hconn P =
    minOpenRouteCost (inst.road.roadDist hconn) inst.studentLoc inst.school P := rfl

@[simp] theorem busTripDist_empty : busTripDist inst hconn ∅ = 0 :=
  minOpenRouteCost_empty _ _ _

@[simp] theorem busTripDist_singleton (s : Student) :
    busTripDist inst hconn {s} = inst.road.roadDist hconn (inst.studentLoc s) inst.school :=
  minOpenRouteCost_singleton _ _ _ _

/-- Every open-route bus trip distance is nonnegative. -/
theorem busTripDist_nonneg (P : Finset Student) : 0 ≤ busTripDist inst hconn P :=
  minOpenRouteCost_nonneg (inst.road.roadDist_nonneg hconn) _ _ _

/-- Subset monotonicity of open-route bus trip distance (`Q ⊆ P → d(Q) ≤ d(P)`). -/
theorem busTripDist_mono {Q P : Finset Student} (hQP : Q ⊆ P) :
    busTripDist inst hconn Q ≤ busTripDist inst hconn P :=
  minOpenRouteCost_mono
    (inst.road.roadDist_nonneg hconn) (inst.road.roadDist_triangle hconn) _ _ hQP

/-- Direct shortest-path distance from student `s` to school for an alternate-mode trip. -/
noncomputable def altTripDist (s : Student) : ℝ :=
  inst.road.roadDist hconn (inst.studentLoc s) inst.school

lemma altTripDist_def (s : Student) :
    altTripDist inst hconn s = inst.road.roadDist hconn (inst.studentLoc s) inst.school := rfl

/-- Direct alternate-mode trip distance is nonnegative. -/
theorem altTripDist_nonneg (s : Student) : 0 ≤ altTripDist inst hconn s :=
  inst.road.roadDist_nonneg hconn _ _

/-- Travel distance `C_τ` associated with any trip configuration `τ : SbrpTrip Student AltMode`. -/
noncomputable def tripDist : SbrpTrip Student AltMode → ℝ
  | .bus P => busTripDist inst hconn P
  | .alt s _ => altTripDist inst hconn s

lemma tripDist_def (τ : SbrpTrip Student AltMode) : tripDist inst hconn τ = match τ with
    | .bus P => busTripDist inst hconn P | .alt s _ => altTripDist inst hconn s := rfl

@[simp, grind =] lemma tripDist_bus (P : Finset Student) :
    tripDist inst hconn (.bus P) = busTripDist inst hconn P := rfl

@[simp, grind =] lemma tripDist_alt (s : Student) (a : AltMode) :
    tripDist inst hconn (.alt s a) = altTripDist inst hconn s := rfl

/-- Every trip configuration has nonnegative travel distance. -/
theorem tripDist_nonneg (τ : SbrpTrip Student AltMode) : 0 ≤ tripDist inst hconn τ := by
  cases τ with
  | bus P => exact busTripDist_nonneg inst hconn P
  | alt s _ => exact altTripDist_nonneg inst hconn s

end TripMetrics

/-! ### Feasible bus trips and multi-modal trip sets -/

section FeasibleTrips

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]

/-- Feasibility predicate for a bus trip serving student subset `P`: nonempty, open-route travel
time at most `inst.maxTravelTime`, and student count at most `inst.capacity`. -/
def IsBusTripFeasible (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (P : Finset Student) : Prop :=
  P.Nonempty ∧ busTripTime inst hconn P ≤ inst.maxTravelTime ∧ P.card ≤ inst.capacity

lemma isBusTripFeasible_def (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (P : Finset Student) : IsBusTripFeasible inst hconn P =
    (P.Nonempty ∧ busTripTime inst hconn P ≤ inst.maxTravelTime ∧ P.card ≤ inst.capacity) := rfl

@[simp, grind =] lemma isBusTripFeasible_iff (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (P : Finset Student) : IsBusTripFeasible inst hconn P ↔
    P.Nonempty ∧ busTripTime inst hconn P ≤ inst.maxTravelTime ∧ P.card ≤ inst.capacity := Iff.rfl

section FeasibleAccessors

variable {inst : SbrpInstance V Student Bus AltMode} {hconn : Quiver.IsStronglyConnected V}
  {P : Finset Student}

/-- A feasible bus trip is nonempty. -/
theorem IsBusTripFeasible.nonempty (h : IsBusTripFeasible inst hconn P) : P.Nonempty := h.1

/-- A feasible bus trip satisfies the maximum travel-time bound. -/
theorem IsBusTripFeasible.time_le (h : IsBusTripFeasible inst hconn P) :
    busTripTime inst hconn P ≤ inst.maxTravelTime := h.2.1

/-- A feasible bus trip satisfies the bus capacity bound. -/
theorem IsBusTripFeasible.card_le (h : IsBusTripFeasible inst hconn P) :
    P.card ≤ inst.capacity := h.2.2

/-- **Downward closure of bus-trip feasibility**: any nonempty subset `Q ⊆ P` of a feasible bus
trip `P` is again a feasible bus trip. -/
theorem IsBusTripFeasible.mono {Q : Finset Student} (hQ : Q.Nonempty) (hQP : Q ⊆ P)
    (hP : IsBusTripFeasible inst hconn P) : IsBusTripFeasible inst hconn Q :=
  ⟨hQ, (busTripTime_mono inst hconn hQP).trans hP.time_le,
    (Finset.card_le_card hQP).trans hP.card_le⟩

end FeasibleAccessors

/-- Characterization of feasibility for a singleton bus trip `{s}`. -/
theorem isBusTripFeasible_singleton_iff (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (s : Student) : IsBusTripFeasible inst hconn {s} ↔
      inst.road.roadTime hconn (inst.studentLoc s) inst.school +
        inst.stopDelay (inst.studentLoc s) ≤ inst.maxTravelTime ∧
        1 ≤ inst.capacity := by simp

section FiniteTripSets

variable [Fintype Student] (inst : SbrpInstance V Student Bus AltMode)
  (hconn : Quiver.IsStronglyConnected V)

/-- Finite set `T_b` of all feasible school-bus student subsets. -/
noncomputable def feasibleBusTrips : Finset (Finset Student) := by
  classical
  exact (Finset.univ : Finset Student).powerset.filter (IsBusTripFeasible inst hconn)

lemma feasibleBusTrips_def : feasibleBusTrips inst hconn = (by
    classical
    exact (Finset.univ : Finset Student).powerset.filter (IsBusTripFeasible inst hconn)) := rfl

@[simp, grind =] theorem mem_feasibleBusTrips {P : Finset Student} :
    P ∈ feasibleBusTrips inst hconn ↔ IsBusTripFeasible inst hconn P := by
  classical
  rw [feasibleBusTrips_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.subset_univ P, h⟩⟩

/-- Finite set `T = T_b ∪ ⋃_{a ∈ A} T_a` of all feasible trip configurations. -/
noncomputable def feasibleTrips [Fintype AltMode] : Finset (SbrpTrip Student AltMode) := by
  classical
  exact (feasibleBusTrips inst hconn).image SbrpTrip.bus ∪
    Finset.univ.image fun p : Student × AltMode ↦ SbrpTrip.alt p.1 p.2

lemma feasibleTrips_def [Fintype AltMode] : feasibleTrips inst hconn = (by
    classical
    exact (feasibleBusTrips inst hconn).image SbrpTrip.bus ∪
      Finset.univ.image fun p : Student × AltMode ↦ SbrpTrip.alt p.1 p.2) := rfl

@[simp, grind =] theorem mem_feasibleTrips [Fintype AltMode] {τ : SbrpTrip Student AltMode} :
    τ ∈ feasibleTrips inst hconn ↔
      (∃ P, IsBusTripFeasible inst hconn P ∧ τ = SbrpTrip.bus P) ∨
        ∃ s a, τ = SbrpTrip.alt s a := by
  classical
  rw [feasibleTrips_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro (⟨P, hP, rfl⟩ | ⟨⟨s, a⟩, -, rfl⟩)
    · exact Or.inl ⟨P, (mem_feasibleBusTrips inst hconn).mp hP, rfl⟩
    · exact Or.inr ⟨s, a, rfl⟩
  · rintro (⟨P, hP, rfl⟩ | ⟨s, a, rfl⟩)
    · exact Or.inl ⟨P, (mem_feasibleBusTrips inst hconn).mpr hP, rfl⟩
    · exact Or.inr ⟨(s, a), Finset.mem_univ _, rfl⟩

/-- A bus trip belongs to `feasibleTrips inst hconn` iff its student set is feasible. -/
theorem bus_mem_feasibleTrips_iff [Fintype AltMode] (P : Finset Student) :
    SbrpTrip.bus P ∈ feasibleTrips inst hconn ↔ IsBusTripFeasible inst hconn P := by simp

/-- Every alternate-mode trip belongs to `feasibleTrips inst hconn`. -/
theorem alt_mem_feasibleTrips [Fintype AltMode] (s : Student) (a : AltMode) :
    SbrpTrip.alt s a ∈ feasibleTrips inst hconn := by simp

/-- Every feasible trip configuration serves at least one student. -/
theorem studentsSet_nonempty_of_mem_feasibleTrips [Fintype AltMode] {τ : SbrpTrip Student AltMode}
    (hτ : τ ∈ feasibleTrips inst hconn) : τ.studentsSet.Nonempty := by
  rcases (mem_feasibleTrips inst hconn).mp hτ with ⟨P, hP, rfl⟩ | ⟨s, a, rfl⟩
  · exact hP.nonempty
  · exact Finset.singleton_nonempty s

end FiniteTripSets

end FeasibleTrips

/-! ### Shareability graph and Student-Trip bipartite graph -/

section Graphs

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)

/-- The shareability network `G_S = (S, E_S)` on students: distinct students `i ≠ j` are
adjacent iff `{i, j}` is a feasible bus trip. -/
def shareabilityGraph [DecidableEq Student] : SimpleGraph Student where
  Adj i j := i ≠ j ∧ IsBusTripFeasible inst hconn {i, j}
  symm.symm i j h := ⟨h.1.symm, by simpa [Finset.pair_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

@[simp, grind =] lemma shareabilityGraph_adj [DecidableEq Student] (i j : Student) :
    (shareabilityGraph inst hconn).Adj i j ↔ i ≠ j ∧ IsBusTripFeasible inst hconn {i, j} :=
  Iff.rfl

/-- The student-trip bipartite graph `G_{ST}` on `Student ⊕ SbrpTrip Student AltMode`, connecting
a student `s` and a feasible trip `τ ∈ feasibleTrips inst hconn` iff `s ∈ τ.studentsSet`. -/
noncomputable def studentTripGraph [Fintype Student] [Fintype AltMode] :
    SimpleGraph (Student ⊕ SbrpTrip Student AltMode) where
  Adj u v := match u, v with
    | .inl s, .inr τ => τ ∈ feasibleTrips inst hconn ∧ s ∈ τ.studentsSet
    | .inr τ, .inl s => τ ∈ feasibleTrips inst hconn ∧ s ∈ τ.studentsSet
    | _, _ => False
  symm.symm u v h := by cases u <;> cases v <;> exact h
  loopless.irrefl u h := by cases u <;> exact h

@[simp, grind =] lemma studentTripGraph_adj_inl_inr [Fintype Student] [Fintype AltMode]
    (s : Student) (τ : SbrpTrip Student AltMode) :
    (studentTripGraph inst hconn).Adj (.inl s) (.inr τ) ↔
      τ ∈ feasibleTrips inst hconn ∧ s ∈ τ.studentsSet := Iff.rfl

@[simp, grind =] lemma studentTripGraph_adj_inr_inl [Fintype Student] [Fintype AltMode]
    (τ : SbrpTrip Student AltMode) (s : Student) :
    (studentTripGraph inst hconn).Adj (.inr τ) (.inl s) ↔
      τ ∈ feasibleTrips inst hconn ∧ s ∈ τ.studentsSet := Iff.rfl

@[simp] lemma studentTripGraph_adj_inl_inl [Fintype Student] [Fintype AltMode]
    (s₁ s₂ : Student) : ¬ (studentTripGraph inst hconn).Adj (.inl s₁) (.inl s₂) := id

@[simp] lemma studentTripGraph_adj_inr_inr [Fintype Student] [Fintype AltMode]
    (τ₁ τ₂ : SbrpTrip Student AltMode) :
    ¬ (studentTripGraph inst hconn).Adj (.inr τ₁) (.inr τ₂) := id

lemma studentTripGraph_adj [Fintype Student] [Fintype AltMode]
    (u v : Student ⊕ SbrpTrip Student AltMode) : (studentTripGraph inst hconn).Adj u v ↔
      (∃ s τ, u = .inl s ∧ v = .inr τ ∧ τ ∈ feasibleTrips inst hconn ∧ s ∈ τ.studentsSet) ∨
      (∃ τ s, u = .inr τ ∧ v = .inl s ∧ τ ∈ feasibleTrips inst hconn ∧ s ∈ τ.studentsSet) := by
  cases u <;> cases v <;> simp

/-- `studentTripGraph` is bipartite across students (`Sum.inl`) and trips (`Sum.inr`): no edges
exist between two students or between two trips. -/
theorem studentTripGraph_bipartite [Fintype Student] [Fintype AltMode] :
    (∀ s₁ s₂ : Student, ¬ (studentTripGraph inst hconn).Adj (.inl s₁) (.inl s₂)) ∧
      (∀ τ₁ τ₂ : SbrpTrip Student AltMode,
        ¬ (studentTripGraph inst hconn).Adj (.inr τ₁) (.inr τ₂)) :=
  ⟨studentTripGraph_adj_inl_inl inst hconn, studentTripGraph_adj_inr_inr inst hconn⟩

end Graphs

/-! ### Clique necessity and non-sufficiency (Lemma 1) -/

section CliqueNecessity

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]

/-- **Clique necessity**: the student set `P` of every feasible bus trip forms a clique in the
shareability network `shareabilityGraph inst hconn`. -/
theorem IsBusTripFeasible.isClique_shareabilityGraph [DecidableEq Student]
    {inst : SbrpInstance V Student Bus AltMode} {hconn : Quiver.IsStronglyConnected V}
    {P : Finset Student} (hP : IsBusTripFeasible inst hconn P) :
    (shareabilityGraph inst hconn).IsClique (P : Set Student) := by
  intro i hi j hj hij
  rw [shareabilityGraph_adj]
  refine ⟨hij, hP.mono ⟨i, Finset.mem_insert_self i _⟩ fun x hx ↦ ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hi
  · rw [Finset.mem_singleton.mp hx']; exact hj

end CliqueNecessity

section CliqueCounterexample

/-- Adjacency predicate for a symmetric 4-vertex road network (`0, 1, 2` = students,
`3` = school) with direct arcs between all distinct pairs. -/
def cliqueCounterexampleAdj (u v : Fin 4) : Bool :=
  decide (u ≠ v)

@[simp]
lemma cliqueCounterexampleAdj_eq_true (u v : Fin 4) :
    cliqueCounterexampleAdj u v = true ↔ u ≠ v := by
  simp [cliqueCounterexampleAdj]

/-- Strongly connected 4-vertex road-network quiver witness. -/
@[instance_reducible] def cliqueCounterexampleQuiver : Quiver (Fin 4) where
  Hom u v := PLift (cliqueCounterexampleAdj u v = true)

attribute [local instance] cliqueCounterexampleQuiver

/-- Every hom type in `cliqueCounterexampleQuiver` is finite. -/
scoped instance instFiniteHomCliqueCounterexampleQuiver (u v : Fin 4) : Finite (u ⟶ v) := by
  change Finite (PLift (cliqueCounterexampleAdj u v = true)); infer_instance

/-- Uniform-weight `Fin 4` road network (`arcDist = 2`, `arcTime = 2` on every directed edge). -/
def cliqueCounterexampleRoadNetwork : RoadNetwork (Fin 4) where
  arcDist _ := 2
  arcTime _ := 2
  arcDist_nonneg _ := by norm_num
  arcTime_nonneg _ := by norm_num

lemma cliqueCounterexampleRoadNetwork_arcTime {u v : Fin 4} (e : u ⟶ v) :
    cliqueCounterexampleRoadNetwork.arcTime e = 2 := rfl

lemma cliqueCounterexampleRoadNetwork_arcDist {u v : Fin 4} (e : u ⟶ v) :
    cliqueCounterexampleRoadNetwork.arcDist e = 2 := rfl

/-- `cliqueCounterexampleQuiver` is strongly connected via direct arcs between distinct nodes. -/
theorem isStronglyConnected_cliqueCounterexampleQuiver : Quiver.IsStronglyConnected (Fin 4) := by
  intro i j; by_cases hij : i = j
  · subst hij; exact ⟨Quiver.Path.nil⟩
  · exact ⟨Quiver.Hom.toPath (⟨by simp [cliqueCounterexampleAdj, hij]⟩ : i ⟶ j)⟩

/-- Exact shortest-path travel times on `cliqueCounterexampleRoadNetwork`: `0` on the diagonal and
`2` between distinct vertices. -/
theorem cliqueCounterexampleRoadNetwork_roadTime (u v : Fin 4) :
    cliqueCounterexampleRoadNetwork.roadTime isStronglyConnected_cliqueCounterexampleQuiver u v =
      if u = v then 0 else 2 := by
  by_cases huv : u = v
  · subst huv; simp [RoadNetwork.roadTime_self]
  · simp only [huv, ↓reduceIte]
    let e : u ⟶ v := ⟨by simp [cliqueCounterexampleAdj, huv]⟩
    have hupper : cliqueCounterexampleRoadNetwork.roadTime
        isStronglyConnected_cliqueCounterexampleQuiver u v ≤ 2 := by
      refine (cliqueCounterexampleRoadNetwork.roadTime_le_addWeight
        isStronglyConnected_cliqueCounterexampleQuiver e.toPath).trans_eq ?_
      simp [Quiver.Hom.toPath, cliqueCounterexampleRoadNetwork_arcTime]
    let π : Fin 4 → ℝ := fun x ↦ if x = v then 2 else 0
    have hπ : Quiver.IsFeasiblePotential cliqueCounterexampleRoadNetwork.arcTime π := by
      intro a b _; change π b - π a ≤ 2; dsimp [π]; split_ifs <;> norm_num
    have hlower : 2 ≤ cliqueCounterexampleRoadNetwork.roadTime
        isStronglyConnected_cliqueCounterexampleQuiver u v := by
      simpa [π, huv] using cliqueCounterexampleRoadNetwork.sub_le_roadTime_of_isFeasiblePotential
        isStronglyConnected_cliqueCounterexampleQuiver hπ u v
    linarith

/-- Exact shortest-path distances on `cliqueCounterexampleRoadNetwork`: `0` on the diagonal and
`2` between distinct vertices. -/
theorem cliqueCounterexampleRoadNetwork_roadDist (u v : Fin 4) :
    cliqueCounterexampleRoadNetwork.roadDist isStronglyConnected_cliqueCounterexampleQuiver u v =
      if u = v then 0 else 2 := by
  by_cases huv : u = v
  · subst huv; simp [RoadNetwork.roadDist_self]
  · simp only [huv, ↓reduceIte]
    let e : u ⟶ v := ⟨by simp [cliqueCounterexampleAdj, huv]⟩
    have hupper : cliqueCounterexampleRoadNetwork.roadDist
        isStronglyConnected_cliqueCounterexampleQuiver u v ≤ 2 := by
      refine (cliqueCounterexampleRoadNetwork.roadDist_le_addWeight
        isStronglyConnected_cliqueCounterexampleQuiver e.toPath).trans_eq ?_
      simp [Quiver.Hom.toPath, cliqueCounterexampleRoadNetwork_arcDist]
    let π : Fin 4 → ℝ := fun x ↦ if x = v then 2 else 0
    have hπ : Quiver.IsFeasiblePotential cliqueCounterexampleRoadNetwork.arcDist π := by
      intro a b _; change π b - π a ≤ 2; dsimp [π]; split_ifs <;> norm_num
    have hlower : 2 ≤ cliqueCounterexampleRoadNetwork.roadDist
        isStronglyConnected_cliqueCounterexampleQuiver u v := by
      simpa [π, huv] using cliqueCounterexampleRoadNetwork.sub_le_roadDist_of_isFeasiblePotential
        isStronglyConnected_cliqueCounterexampleQuiver hπ u v
    linarith

/-- Concrete SBRP instance on `cliqueCounterexampleRoadNetwork` with 3 students (`0, 1, 2`),
school `3`, bus capacity `3`, and `maxTravelTime = 4`. -/
def cliqueCounterexampleInstance : SbrpInstance (Fin 4) (Fin 3) (Fin 1) (Fin 1) where
  road := cliqueCounterexampleRoadNetwork
  studentLoc s := s.castSucc
  stops := ∅
  depot := 0
  school := 3
  capacity := 3
  maxTravelTime := 4
  stopDelay _ := 0
  stopDelay_nonneg _ := le_rfl
  maxWalkDist _ := 0
  busFixedCost := 100
  busPerMileCost := 1
  altPerMileCost _ := 5

private lemma busTripTime_le_pair {V Student Bus AltMode : Type*}
    [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)] [DecidableEq Student]
    (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)
    {i j : Student} (hij : i ≠ j) :
    busTripTime inst hconn {i, j} ≤
      inst.road.roadTime hconn (inst.studentLoc i) (inst.studentLoc j) +
        inst.road.roadTime hconn (inst.studentLoc j) inst.school +
        busTripDelay inst {i, j} := by
  have hperm : List.Perm [i, j] ({i, j} : Finset Student).toList :=
    perm_toList_iff.mpr ⟨by simp [hij], fun b ↦ by simp⟩
  have hmin : minOpenRouteCost (inst.road.roadTime hconn) inst.studentLoc inst.school {i, j} ≤
      inst.road.roadTime hconn (inst.studentLoc i) (inst.studentLoc j) +
        inst.road.roadTime hconn (inst.studentLoc j) inst.school :=
    (minOpenRouteCost_le_openRouteCost (inst.road.roadTime hconn) inst.studentLoc inst.school
      hperm).trans_eq (by simp)
  rw [busTripTime_def]
  exact add_le_add hmin le_rfl

private lemma cliqueCounterexample_roadTime_pair {a b : Fin 3} (hab : a ≠ b) :
    cliqueCounterexampleInstance.road.roadTime isStronglyConnected_cliqueCounterexampleQuiver
      (cliqueCounterexampleInstance.studentLoc a) (cliqueCounterexampleInstance.studentLoc b) =
      2 := by
  have hloc : cliqueCounterexampleInstance.studentLoc a ≠
      cliqueCounterexampleInstance.studentLoc b := fun h ↦ hab (Fin.castSucc_injective 3 h)
  change cliqueCounterexampleRoadNetwork.roadTime _ _ _ = 2
  rw [cliqueCounterexampleRoadNetwork_roadTime]; simp [hloc]

private lemma cliqueCounterexample_roadTime_school (a : Fin 3) :
    cliqueCounterexampleInstance.road.roadTime isStronglyConnected_cliqueCounterexampleQuiver
      (cliqueCounterexampleInstance.studentLoc a) cliqueCounterexampleInstance.school = 2 := by
  have hloc : cliqueCounterexampleInstance.studentLoc a ≠ (3 : Fin 4) := by
    change a.castSucc ≠ (3 : Fin 4); exact (Fin.castSucc_lt_last a).ne
  change cliqueCounterexampleRoadNetwork.roadTime _ _ 3 = 2
  rw [cliqueCounterexampleRoadNetwork_roadTime]; simp [hloc]

/-- In `cliqueCounterexampleInstance`, all three students form a 3-clique in `shareabilityGraph`
because every pair can share a trip of travel time `4 ≤ 4`. -/
theorem isNClique_cliqueCounterexampleInstance :
    (shareabilityGraph cliqueCounterexampleInstance
      isStronglyConnected_cliqueCounterexampleQuiver).IsNClique 3 Finset.univ := by
  refine ⟨fun i _ j _ hij ↦ ?_, by simp⟩
  rw [shareabilityGraph_adj]
  refine ⟨hij, ⟨i, by simp⟩, ?_,
    Finset.card_le_two.trans (by norm_num [cliqueCounterexampleInstance])⟩
  have hpair := busTripTime_le_pair cliqueCounterexampleInstance
    isStronglyConnected_cliqueCounterexampleQuiver hij
  rw [show cliqueCounterexampleInstance.maxTravelTime = 4 from rfl]
  refine hpair.trans_eq ?_
  rw [cliqueCounterexample_roadTime_pair hij, cliqueCounterexample_roadTime_school,
    busTripDelay_eq_zero cliqueCounterexampleInstance fun _ _ ↦ rfl]
  norm_num

private lemma busTripTime_cliqueCounterexampleInstance_univ :
    busTripTime cliqueCounterexampleInstance
      isStronglyConnected_cliqueCounterexampleQuiver Finset.univ = 6 := by
  obtain ⟨l, hlperm, hleq⟩ := exists_perm_minOpenRouteCost
    (cliqueCounterexampleInstance.road.roadTime isStronglyConnected_cliqueCounterexampleQuiver)
    cliqueCounterexampleInstance.studentLoc cliqueCounterexampleInstance.school Finset.univ
  have hlen : l.length = 3 := by
    rw [hlperm.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  rcases List.length_eq_three.mp hlen with ⟨a, b, c, rfl⟩
  have hnd : ([a, b, c] : List (Fin 3)).Nodup := (perm_toList_iff.mp hlperm).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hab, _⟩, hbc, -⟩
  rw [busTripTime_def, hleq, busTripDelay_eq_zero cliqueCounterexampleInstance fun _ _ ↦ rfl]
  simp only [List.map_cons, List.map_nil, openRouteCost_cons_cons, openRouteCost_singleton]
  rw [cliqueCounterexample_roadTime_pair hab, cliqueCounterexample_roadTime_pair hbc,
    cliqueCounterexample_roadTime_school]; norm_num

/-- In `cliqueCounterexampleInstance`, serving all three students together takes travel time
`6 > 4`, so `Finset.univ` is not a feasible bus trip. -/
theorem not_isBusTripFeasible_cliqueCounterexampleInstance :
    ¬ IsBusTripFeasible cliqueCounterexampleInstance
      isStronglyConnected_cliqueCounterexampleQuiver Finset.univ := fun hfeas ↦ by
  have htmax : cliqueCounterexampleInstance.maxTravelTime = 4 := rfl
  linarith [hfeas.time_le, busTripTime_cliqueCounterexampleInstance_univ]

/-- **Clique non-sufficiency**: there exists a strongly connected 4-vertex road-network SBRP
instance with capacity `C = 3` and `3` students in which `Finset.univ` is a 3-clique in the
shareability network (with `P.card ≤ C`) yet fails `IsBusTripFeasible` by exceeding
`maxTravelTime`. -/
theorem exists_clique_not_isBusTripFeasible :
    ∃ (inst : SbrpInstance (Fin 4) (Fin 3) (Fin 1) (Fin 1))
      (hconn : Quiver.IsStronglyConnected (Fin 4)),
      inst.capacity = 3 ∧
      (Finset.univ : Finset (Fin 3)).card ≤ inst.capacity ∧
      (shareabilityGraph inst hconn).IsNClique 3 Finset.univ ∧
      (shareabilityGraph inst hconn).IsClique ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) ∧
      inst.maxTravelTime < busTripTime inst hconn Finset.univ ∧
      ¬ IsBusTripFeasible inst hconn Finset.univ := by
  refine ⟨cliqueCounterexampleInstance, isStronglyConnected_cliqueCounterexampleQuiver,
    rfl, by simp [cliqueCounterexampleInstance], isNClique_cliqueCounterexampleInstance,
    isNClique_cliqueCounterexampleInstance.isClique, ?_,
    not_isBusTripFeasible_cliqueCounterexampleInstance⟩
  have htmax : cliqueCounterexampleInstance.maxTravelTime = 4 := rfl
  linarith [busTripTime_cliqueCounterexampleInstance_univ]

end CliqueCounterexample

end Papers.arxiv_2009_13468
