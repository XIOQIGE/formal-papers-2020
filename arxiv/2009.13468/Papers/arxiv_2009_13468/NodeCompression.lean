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
public import PaperLib.Combinatorics.SetFamily.CriticalCover

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4.3.1: Node Compression Stop-Selection ILP and Door-to-Door Detour Bounds

Formalization of Section 4.3.1 (node compression technique) for the Single School Routing
Problem (SSRP):

1. **Stop-selection ILP (eqs. (21)–(23))**: `nodeCompressionObj`, `IsNodeCompressionFeasible`,
   `stopStudentSet`, and `stopCoverFamily`.
2. **Covering-number equivalence**: `exists_isNodeCompressionFeasible_iff_isCoveredBy`,
   `IsNodeCompressionFeasible.coveringNum_le_obj`, and `min_nodeCompressionObj_eq_coveringNum`
   bridging the ILP (21)–(23) to `Finset.coveringNum`.
3. **Negative and positive `Fin 5` witnesses**: `not_isCoveredBy_sampleSbrpInstance` and
   `sampleStopCoverInstance_min_eq_two` (`coveringNum = 2 < 3`).
4. **Door-to-door round-trip penalty bounds**: `openRouteCost_detour_post_stop_le`,
   `openRouteCost_detour_pre_stop_le`, and `openRouteCost_detour_pre_stop_append_le`.

## Main declarations

- `nodeCompressionObj`, `IsNodeCompressionFeasible`, `stopStudentSet`, `stopCoverFamily`.
- `exists_isNodeCompressionFeasible_iff_isCoveredBy`,
  `IsNodeCompressionFeasible.coveringNum_le_obj`, `min_nodeCompressionObj_eq_coveringNum`.
- `IsStopAssignment`, `exists_isStopAssignment_of_isNodeCompressionFeasible`,
  `assignedStudentCount`, `card_filter_assign_mem_eq_sum`, `sum_assignedStudentCount_eq_card`,
  `stop_aggregated_capacity_iff`.
- `not_isCoveredBy_sampleSbrpInstance`, `sampleStopCoverInstance`,
  `sampleStopCoverInstance_min_eq_two`.
- `openRouteCost_detour_post_stop_le`, `openRouteCost_detour_pre_stop_le`,
  `openRouteCost_detour_pre_stop_append_le`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 4.3.1, eqs. (21)–(23),
  lines 687–757).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2009_13468

section NodeCompressionObj

/-- Objective function (21) of the node-compression stop-selection ILP: `∑ m ∈ stops, x m`. -/
def nodeCompressionObj {V : Type*} (stops : Finset V) (x : V → ℝ) : ℝ := ∑ m ∈ stops, x m

lemma nodeCompressionObj_def {V : Type*} (stops : Finset V) (x : V → ℝ) :
    nodeCompressionObj stops x = ∑ m ∈ stops, x m := rfl

end NodeCompressionObj

section NodeCompressionFeasibility

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]

/-- Feasibility predicate (22)–(23) for the node-compression stop-selection ILP. -/
def IsNodeCompressionFeasible (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (x : V → ℝ) : Prop :=
  (∀ m ∈ inst.stops, Optimization.IsBinary (x m)) ∧
  (∀ m : V, m ∉ inst.stops → x m = 0) ∧
  (∀ s : Student, 1 ≤ ∑ m ∈ reachableStops inst hconn s, x m)

lemma isNodeCompressionFeasible_def (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (x : V → ℝ) :
    IsNodeCompressionFeasible inst hconn x =
      ((∀ m ∈ inst.stops, Optimization.IsBinary (x m)) ∧
        (∀ m : V, m ∉ inst.stops → x m = 0) ∧
        (∀ s : Student, 1 ≤ ∑ m ∈ reachableStops inst hconn s, x m)) := rfl

@[simp, grind =]
lemma isNodeCompressionFeasible_iff (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (x : V → ℝ) :
    IsNodeCompressionFeasible inst hconn x ↔
      ((∀ m ∈ inst.stops, Optimization.IsBinary (x m)) ∧
        (∀ m : V, m ∉ inst.stops → x m = 0) ∧
        (∀ s : Student, 1 ≤ ∑ m ∈ reachableStops inst hconn s, x m)) := Iff.rfl

/-- Every stop indicator in a feasible node-compression vector is binary everywhere on `V`. -/
theorem IsNodeCompressionFeasible.isBinary {inst : SbrpInstance V Student Bus AltMode}
    {hconn : Quiver.IsStronglyConnected V} {x : V → ℝ}
    (hx : IsNodeCompressionFeasible inst hconn x) (m : V) : Optimization.IsBinary (x m) := by
  classical
  exact if hm : m ∈ inst.stops then hx.1 m hm else (hx.2.1 m hm).symm ▸ Optimization.isBinary_zero

/-- Nonnegativity of the node-compression objective on any feasible vector. -/
theorem IsNodeCompressionFeasible.obj_nonneg {inst : SbrpInstance V Student Bus AltMode}
    {hconn : Quiver.IsStronglyConnected V} {x : V → ℝ}
    (hx : IsNodeCompressionFeasible inst hconn x) : 0 ≤ nodeCompressionObj inst.stops x := by
  rw [nodeCompressionObj_def]; exact Finset.sum_nonneg fun m hm ↦ (hx.1 m hm).nonneg

end NodeCompressionFeasibility

section NodeCompressionCoverBridge

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable [Fintype Student]

/-- Set of students within walking range of candidate bus stop `m`. -/
noncomputable def stopStudentSet (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (m : V) : Finset Student := by
  classical exact Finset.univ.filter fun s ↦ m ∈ reachableStops inst hconn s

lemma stopStudentSet_def (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (m : V) : stopStudentSet inst hconn m =
      (by classical exact Finset.univ.filter fun s ↦ m ∈ reachableStops inst hconn s) := rfl

@[simp, grind =]
theorem mem_stopStudentSet (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (m : V) {s : Student} :
    s ∈ stopStudentSet inst hconn m ↔ m ∈ reachableStops inst hconn s := by
  classical rw [stopStudentSet_def, Finset.mem_filter]; simp

/-- Set family of student coverage sets induced by all candidate stops `m ∈ inst.stops`. -/
noncomputable def stopCoverFamily (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) : Finset (Finset Student) := by
  classical exact inst.stops.image (stopStudentSet inst hconn)

lemma stopCoverFamily_def (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) : stopCoverFamily inst hconn =
      (by classical exact inst.stops.image (stopStudentSet inst hconn)) := rfl

@[simp, grind =]
theorem mem_stopCoverFamily (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) {Q : Finset Student} :
    Q ∈ stopCoverFamily inst hconn ↔ ∃ m ∈ inst.stops, stopStudentSet inst hconn m = Q := by
  classical rw [stopCoverFamily_def, Finset.mem_image]

/-- The node-compression ILP is feasible iff `stopCoverFamily inst hconn` covers `Finset.univ`. -/
theorem exists_isNodeCompressionFeasible_iff_isCoveredBy
    (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V) :
    (∃ x : V → ℝ, IsNodeCompressionFeasible inst hconn x) ↔
      (stopCoverFamily inst hconn).IsCoveredBy Finset.univ := by
  classical
  constructor
  · rintro ⟨x, hx⟩ s _
    have hcov_s := hx.2.2 s
    have hne : (reachableStops inst hconn s).Nonempty := by
      by_contra hnone; rw [Finset.not_nonempty_iff_eq_empty] at hnone
      simp [hnone] at hcov_s; linarith
    obtain ⟨m, hm⟩ := hne
    exact ⟨stopStudentSet inst hconn m,
      (mem_stopCoverFamily inst hconn).mpr ⟨m, reachableStops_subset_stops inst hconn s hm, rfl⟩,
      (mem_stopStudentSet inst hconn m).mpr hm⟩
  · intro hcov
    refine ⟨fun m ↦ if m ∈ inst.stops then 1 else 0,
      fun m _ ↦ Optimization.isBinary_ite _, fun m hm ↦ by simp [hm], fun s ↦ ?_⟩
    obtain ⟨Q, hQ, hsQ⟩ := hcov s (Finset.mem_univ s)
    obtain ⟨m₀, hm₀_stops, rfl⟩ := (mem_stopCoverFamily inst hconn).mp hQ
    have hnonneg : ∀ m ∈ reachableStops inst hconn s,
        (0 : ℝ) ≤ if m ∈ inst.stops then 1 else 0 := fun m _ ↦ by split_ifs <;> norm_num
    simpa [hm₀_stops] using
      Finset.single_le_sum hnonneg ((mem_stopStudentSet inst hconn m₀).mp hsQ)

/-- Every feasible node-compression vector uses at least `coveringNum` stops. -/
theorem IsNodeCompressionFeasible.coveringNum_le_obj
    {inst : SbrpInstance V Student Bus AltMode} {hconn : Quiver.IsStronglyConnected V}
    {x : V → ℝ} (hx : IsNodeCompressionFeasible inst hconn x) :
    ((stopCoverFamily inst hconn).coveringNum Finset.univ : ℝ) ≤
      nodeCompressionObj inst.stops x := by
  classical
  let selectedStops : Finset V := inst.stops.filter fun m ↦ x m = 1
  have hsub_stops : selectedStops ⊆ inst.stops := Finset.filter_subset _ _
  have hfam_cov : (stopCoverFamily inst hconn).IsFamilyCover Finset.univ
      (selectedStops.image (stopStudentSet inst hconn)) := by
    refine ⟨fun Q hQ ↦ ?_, fun s _ ↦ ?_⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hQ
      exact (mem_stopCoverFamily inst hconn).mpr ⟨m, hsub_stops hm, rfl⟩
    · have hsum_s : 1 ≤ ∑ m ∈ reachableStops inst hconn s, x m := hx.2.2 s
      have hex : ∃ m ∈ reachableStops inst hconn s, x m ≠ 0 := by
        by_contra hnone; push Not at hnone
        have hzero : ∑ m ∈ reachableStops inst hconn s, x m = 0 := Finset.sum_eq_zero hnone
        linarith
      obtain ⟨m, hm_reach, hm_ne⟩ := hex
      have hm_stops := reachableStops_subset_stops inst hconn s hm_reach
      exact ⟨stopStudentSet inst hconn m, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hm_stops, (hx.1 m hm_stops).eq_one_of_ne_zero hm_ne⟩),
        (mem_stopStudentSet inst hconn m).mpr hm_reach⟩
  have hcard_le : (stopCoverFamily inst hconn).coveringNum Finset.univ ≤ selectedStops.card :=
    (Finset.coveringNum_le_card hfam_cov).trans Finset.card_image_le
  have hobj_eq : nodeCompressionObj inst.stops x = (selectedStops.card : ℝ) := by
    rw [nodeCompressionObj_def]
    have hsplit : ∀ m ∈ inst.stops, x m = if m ∈ selectedStops then 1 else 0 := fun m hm ↦ by
      by_cases hx1 : x m = 1
      · simp [selectedStops, hm, hx1]
      · simp [selectedStops, (hx.1 m hm).eq_zero_of_ne_one hx1]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub_stops]; simp
  rw [hobj_eq]; exact_mod_cast hcard_le

/-- Exact equivalence between the node-compression ILP (21)–(23) and the covering number of
`stopCoverFamily inst hconn`. -/
theorem min_nodeCompressionObj_eq_coveringNum
    (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)
    (hcov : (stopCoverFamily inst hconn).IsCoveredBy Finset.univ) :
    (∀ x : V → ℝ, IsNodeCompressionFeasible inst hconn x →
      ((stopCoverFamily inst hconn).coveringNum Finset.univ : ℝ) ≤
        nodeCompressionObj inst.stops x) ∧
    (∃ x : V → ℝ, IsNodeCompressionFeasible inst hconn x ∧
      nodeCompressionObj inst.stops x =
        ((stopCoverFamily inst hconn).coveringNum Finset.univ : ℝ)) := by
  classical
  refine ⟨fun _ hx ↦ hx.coveringNum_le_obj, ?_⟩
  obtain ⟨𝒞, h𝒞, hcard⟩ := Finset.exists_isFamilyCover_card_eq_coveringNum hcov
  let pickStop (Q : Finset Student) : V :=
    if h : ∃ m ∈ inst.stops, stopStudentSet inst hconn m = Q then h.choose else inst.depot
  have hpick : ∀ Q ∈ 𝒞, pickStop Q ∈ inst.stops ∧ stopStudentSet inst hconn (pickStop Q) = Q :=
    fun Q hQ ↦ by
      have hex := (mem_stopCoverFamily inst hconn).mp (h𝒞.1 hQ)
      simpa [pickStop, hex] using hex.choose_spec
  let chosenStops : Finset V := 𝒞.image pickStop
  have hsub_stops : chosenStops ⊆ inst.stops := fun m hm ↦ by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hm; exact (hpick Q hQ).1
  let x : V → ℝ := fun m ↦ if m ∈ chosenStops then 1 else 0
  have hx_feas : IsNodeCompressionFeasible inst hconn x := by
    refine ⟨fun m _ ↦ Optimization.isBinary_ite _,
      fun m hm ↦ by simp [x, show m ∉ chosenStops from fun h ↦ hm (hsub_stops h)], fun s ↦ ?_⟩
    obtain ⟨Q, hQ, hsQ⟩ := h𝒞.2 s (Finset.mem_univ s)
    have hm_in : pickStop Q ∈ chosenStops := Finset.mem_image_of_mem pickStop hQ
    have hm_reach : pickStop Q ∈ reachableStops inst hconn s :=
      (mem_stopStudentSet inst hconn (pickStop Q)).mp ((hpick Q hQ).2.symm ▸ hsQ)
    have hnonneg : ∀ m ∈ reachableStops inst hconn s, (0 : ℝ) ≤ x m := fun m _ ↦ by
      dsimp [x]; split_ifs <;> norm_num
    have hx1 : x (pickStop Q) = 1 := by simp [x, hm_in]
    linarith [Finset.single_le_sum hnonneg hm_reach]
  have hobj_le : nodeCompressionObj inst.stops x ≤
      ((stopCoverFamily inst hconn).coveringNum Finset.univ : ℝ) := by
    rw [nodeCompressionObj_def, show ∑ m ∈ inst.stops, x m = (chosenStops.card : ℝ) by
      simp [x, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub_stops], ← hcard]
    exact_mod_cast (Finset.card_image_le : chosenStops.card ≤ 𝒞.card)
  exact ⟨x, hx_feas, le_antisymm hobj_le hx_feas.coveringNum_le_obj⟩

end NodeCompressionCoverBridge

/-! ### Stop assignment and aggregated student counts `n(m)` (`main.tex:690–693, 753, 768`) -/

section StopAssignment

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]

/-- A valid student-to-stop assignment `assign : Student → V` into a selected subset of candidate
bus stops `selectedStops ⊆ inst.stops`, assigning every student `s` to a reachable stop
`assign s ∈ selectedStops ∩ reachableStops inst hconn s`. -/
def IsStopAssignment (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (selectedStops : Finset V)
    (assign : Student → V) : Prop :=
  selectedStops ⊆ inst.stops ∧
    ∀ s : Student, assign s ∈ selectedStops ∧ assign s ∈ reachableStops inst hconn s

@[simp, grind =]
lemma isStopAssignment_iff (inst : SbrpInstance V Student Bus AltMode)
    (hconn : Quiver.IsStronglyConnected V) (selectedStops : Finset V) (assign : Student → V) :
    IsStopAssignment inst hconn selectedStops assign ↔
      selectedStops ⊆ inst.stops ∧
        ∀ s : Student, assign s ∈ selectedStops ∧ assign s ∈ reachableStops inst hconn s := Iff.rfl

/-- Every feasible vector `x` of the stop-selection ILP (21)–(23) induces a valid student-to-stop
assignment into `selectedStops = inst.stops.filter (fun m ↦ x m = 1)` of cardinality equal to
`nodeCompressionObj inst.stops x`. -/
theorem exists_isStopAssignment_of_isNodeCompressionFeasible
    {inst : SbrpInstance V Student Bus AltMode} {hconn : Quiver.IsStronglyConnected V}
    {x : V → ℝ} (hx : IsNodeCompressionFeasible inst hconn x) :
    ∃ (selectedStops : Finset V) (assign : Student → V),
      IsStopAssignment inst hconn selectedStops assign ∧
        (selectedStops.card : ℝ) = nodeCompressionObj inst.stops x := by
  classical
  let selectedStops : Finset V := inst.stops.filter fun m ↦ x m = 1
  have hsub : selectedStops ⊆ inst.stops := Finset.filter_subset _ _
  have hex_s : ∀ s : Student,
      ∃ m, m ∈ selectedStops ∧ m ∈ reachableStops inst hconn s := fun s ↦ by
    have hsum : 1 ≤ ∑ m ∈ reachableStops inst hconn s, x m := hx.2.2 s
    have hex : ∃ m ∈ reachableStops inst hconn s, x m ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hzero : ∑ m ∈ reachableStops inst hconn s, x m = 0 := Finset.sum_eq_zero hnone
      linarith
    obtain ⟨m, hm_reach, hm_ne⟩ := hex
    have hm_stops := reachableStops_subset_stops inst hconn s hm_reach
    exact ⟨m, Finset.mem_filter.mpr ⟨hm_stops, (hx.1 m hm_stops).eq_one_of_ne_zero hm_ne⟩,
      hm_reach⟩
  have hobj : (selectedStops.card : ℝ) = nodeCompressionObj inst.stops x := by
    rw [nodeCompressionObj_def]
    have hsplit : ∀ m ∈ inst.stops, x m = if m ∈ selectedStops then 1 else 0 := fun m hm ↦ by
      by_cases hx1 : x m = 1
      · simp [selectedStops, hm, hx1]
      · simp [selectedStops, (hx.1 m hm).eq_zero_of_ne_one hx1]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]; simp
  exact ⟨selectedStops, fun s ↦ (hex_s s).choose,
    ⟨hsub, fun s ↦ (hex_s s).choose_spec⟩, hobj⟩

end StopAssignment

section StopStudentCount

variable {V Student : Type*} [Fintype Student]

/-- Number `n(m)` of students assigned to bus stop `m` under assignment `assign : Student → V`. -/
noncomputable def assignedStudentCount (assign : Student → V) (m : V) : ℕ := by
  classical exact (Finset.univ.filter fun s : Student ↦ assign s = m).card

lemma assignedStudentCount_def (assign : Student → V) (m : V) :
    assignedStudentCount assign m =
      (by classical exact (Finset.univ.filter fun s : Student ↦ assign s = m).card) := rfl

/-- Total number of students assigned across any subset of stops `Q` equals the sum of stop
occupancies `∑ m ∈ Q, n(m)`. -/
theorem card_filter_assign_mem_eq_sum (assign : Student → V) (Q : Finset V) :
    (by classical exact (Finset.univ.filter fun s : Student ↦ assign s ∈ Q).card) =
      ∑ m ∈ Q, assignedStudentCount assign m := by
  classical
  have hpart : (Finset.univ.filter fun s : Student ↦ assign s ∈ Q) =
      Q.biUnion (fun m ↦ Finset.univ.filter fun s : Student ↦ assign s = m) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hs ↦ ⟨assign s, hs, rfl⟩, fun ⟨m, hmQ, hsm⟩ ↦ hsm ▸ hmQ⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun m _ ↦ rfl
  · intro m₁ _ m₂ _ hne
    exact Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
      hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)

/-- Under any valid student-to-stop assignment into `selectedStops`, the stop occupancies `n(m)`
sum to the total student count `|Student|`. -/
theorem sum_assignedStudentCount_eq_card {Bus AltMode : Type*}
    [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    {inst : SbrpInstance V Student Bus AltMode} {hconn : Quiver.IsStronglyConnected V}
    {selectedStops : Finset V} {assign : Student → V}
    (hassign : IsStopAssignment inst hconn selectedStops assign) :
    ∑ m ∈ selectedStops, assignedStudentCount assign m = Fintype.card Student := by
  classical
  rw [← card_filter_assign_mem_eq_sum]
  have huniv : (Finset.univ.filter fun s : Student ↦ assign s ∈ selectedStops) = Finset.univ := by
    ext s; simp [(hassign.2 s).1]
  rw [huniv, Finset.card_univ]

/-- **Stop-aggregated bus capacity (`main.tex:753`)**: a stop-level route visiting `Q : Finset V`
serves at most `inst.capacity` assigned students iff `∑ m ∈ Q, assignedStudentCount assign m ≤
inst.capacity`. -/
theorem stop_aggregated_capacity_iff (assign : Student → V) (Q : Finset V) (cap : ℕ) :
    (by classical exact (Finset.univ.filter fun s : Student ↦ assign s ∈ Q).card) ≤ cap ↔
      ∑ m ∈ Q, assignedStudentCount assign m ≤ cap := by
  rw [card_filter_assign_mem_eq_sum]

end StopStudentCount

section NodeCompressionWitnesses

attribute [local instance] sampleRoadQuiver

/-- Negative witness on `sampleSbrpInstance`: student `1` has no reachable bus stop, so no
feasible vector exists for the node-compression ILP (21)–(23). -/
theorem not_isCoveredBy_sampleSbrpInstance :
    ¬ (stopCoverFamily sampleSbrpInstance isStronglyConnected_sampleRoadQuiver).IsCoveredBy
        Finset.univ ∧
      ¬ ∃ x : Fin 5 → ℝ,
        IsNodeCompressionFeasible sampleSbrpInstance isStronglyConnected_sampleRoadQuiver x := by
  have hnot : ¬ ∃ x : Fin 5 → ℝ,
      IsNodeCompressionFeasible sampleSbrpInstance isStronglyConnected_sampleRoadQuiver x := by
    rintro ⟨x, hx⟩; have h1 := hx.2.2 1
    rw [reachableStops_sampleSbrpInstance_one] at h1; simp at h1; linarith
  exact ⟨fun hcov ↦ hnot ((exists_isNodeCompressionFeasible_iff_isCoveredBy sampleSbrpInstance
    isStronglyConnected_sampleRoadQuiver).mpr hcov), hnot⟩

/-- Concrete non-degenerate SSRP instance on `sampleRoadNetwork` with `4` students at
`{0, 1, 2, 3}`, `3` candidate stops `{1, 2, 3}`, and walking radius `3`. -/
def sampleStopCoverInstance : SbrpInstance (Fin 5) (Fin 4) (Fin 1) (Fin 1) where
  road := sampleRoadNetwork; studentLoc s := s.castSucc; stops := {1, 2, 3}
  depot := 0; school := 4; capacity := 4; maxTravelTime := 15
  stopDelay _ := 1; stopDelay_nonneg _ := by norm_num
  maxWalkDist _ := 3; busFixedCost := 100; busPerMileCost := 2; altPerMileCost _ := 20

private lemma reachableStops_sampleStopCoverInstance (s : Fin 4) :
    reachableStops sampleStopCoverInstance isStronglyConnected_sampleRoadQuiver s =
      match s.1 with | 0 => {1, 3} | 1 => {1, 2, 3} | 2 => {2} | _ => {2, 3} := by
  ext m; rw [mem_reachableStops]
  fin_cases s <;> fin_cases m <;>
    simp [sampleStopCoverInstance, sampleRoadNetwork_roadDist] <;> norm_num

private lemma stopStudentSet_sampleStopCoverInstance (m : Fin 5) :
    stopStudentSet sampleStopCoverInstance isStronglyConnected_sampleRoadQuiver m =
      match m.1 with | 1 => {0, 1} | 2 => {1, 2, 3} | 3 => {0, 1, 3} | _ => ∅ := by
  ext s; rw [mem_stopStudentSet, reachableStops_sampleStopCoverInstance]
  fin_cases m <;> fin_cases s <;> simp

/-- Positive nontrivial witness on `sampleStopCoverInstance`: `coveringNum = 2 < 3`, attained by
selecting stops `{2, 3}`. -/
theorem sampleStopCoverInstance_min_eq_two :
    (stopCoverFamily sampleStopCoverInstance isStronglyConnected_sampleRoadQuiver).IsCoveredBy
        Finset.univ ∧
      (stopCoverFamily sampleStopCoverInstance isStronglyConnected_sampleRoadQuiver).coveringNum
          Finset.univ = 2 ∧
      IsNodeCompressionFeasible sampleStopCoverInstance isStronglyConnected_sampleRoadQuiver
        (fun m ↦ if m = 2 ∨ m = 3 then 1 else 0) ∧
      nodeCompressionObj sampleStopCoverInstance.stops
        (fun m ↦ if m = 2 ∨ m = 3 then 1 else 0) = 2 := by
  have h2 : ({1, 2, 3} : Finset (Fin 4)) ∈
      stopCoverFamily sampleStopCoverInstance isStronglyConnected_sampleRoadQuiver :=
    (mem_stopCoverFamily _ _).mpr
      ⟨2, by simp [sampleStopCoverInstance], stopStudentSet_sampleStopCoverInstance 2⟩
  have h3 : ({0, 1, 3} : Finset (Fin 4)) ∈
      stopCoverFamily sampleStopCoverInstance isStronglyConnected_sampleRoadQuiver :=
    (mem_stopCoverFamily _ _).mpr
      ⟨3, by simp [sampleStopCoverInstance], stopStudentSet_sampleStopCoverInstance 3⟩
  have hcov : (stopCoverFamily sampleStopCoverInstance
      isStronglyConnected_sampleRoadQuiver).IsCoveredBy Finset.univ := fun s _ ↦ by
    fin_cases s
    · exact ⟨{0, 1, 3}, h3, by simp⟩
    all_goals exact ⟨{1, 2, 3}, h2, by simp⟩
  have hle2 : (stopCoverFamily sampleStopCoverInstance
      isStronglyConnected_sampleRoadQuiver).coveringNum Finset.univ ≤ 2 :=
    (Finset.coveringNum_le_card ⟨fun Q hQ ↦ by
        rcases Finset.mem_insert.mp hQ with rfl | hQ'
        · exact h2
        · rw [Finset.mem_singleton.mp hQ']; exact h3,
      fun s _ ↦ by fin_cases s <;> simp⟩).trans (by decide)
  have hge2 : 2 ≤ (stopCoverFamily sampleStopCoverInstance
      isStronglyConnected_sampleRoadQuiver).coveringNum Finset.univ := by
    rw [Finset.le_coveringNum_iff hcov]; intro 𝒞 h𝒞; by_contra hlt
    obtain ⟨Q₀, hQ₀, h0Q⟩ := h𝒞.2 0 (Finset.mem_univ 0)
    obtain ⟨Q₂, hQ₂, h2Q⟩ := h𝒞.2 2 (Finset.mem_univ 2)
    have hne : Q₀ ≠ Q₂ := fun heq ↦ by
      subst heq; obtain ⟨m, hm_stops, hm_eq⟩ := (mem_stopCoverFamily _ _).mp (h𝒞.1 hQ₀)
      rw [stopStudentSet_sampleStopCoverInstance] at hm_eq; subst hm_eq
      fin_cases m <;> simp [sampleStopCoverInstance] at hm_stops h0Q h2Q
    have h2card : 2 ≤ 𝒞.card := (Finset.card_pair hne).symm ▸
      Finset.card_le_card (Finset.insert_subset hQ₀ (Finset.singleton_subset_iff.mpr hQ₂))
    omega
  have hfeas : IsNodeCompressionFeasible sampleStopCoverInstance
      isStronglyConnected_sampleRoadQuiver (fun m ↦ if m = 2 ∨ m = 3 then 1 else 0) := by
    refine ⟨fun m _ ↦ Optimization.isBinary_ite _,
      fun m hm ↦ by fin_cases m <;> simp [sampleStopCoverInstance] at hm ⊢, fun s ↦ ?_⟩
    rw [reachableStops_sampleStopCoverInstance]
    fin_cases s <;> simp only [Fin.isValue, Finset.sum_boole, Nat.one_le_cast,
      Finset.one_le_card] <;> decide
  have hobj : nodeCompressionObj sampleStopCoverInstance.stops
      (fun m ↦ if m = 2 ∨ m = 3 then 1 else 0) = 2 := by
    rw [nodeCompressionObj_def, show sampleStopCoverInstance.stops = ({1, 2, 3} : Finset (Fin 5))
      from rfl]
    simp only [Fin.isValue, Finset.sum_boole]; norm_cast
  exact ⟨hcov, le_antisymm hle2 hge2, hfeas, hobj⟩

/-- Concrete stop-assignment and occupancy witness on `sampleStopCoverInstance`: from the optimal
stop-selection vector `x = 1_{{2, 3}}`, `exists_isStopAssignment_of_isNodeCompressionFeasible`
extracts `selectedStops = {2, 3}` of size `2` and an assignment `assign` whose stop occupancies
`assignedStudentCount assign m` sum to `4`. -/
theorem sampleStopCoverInstance_stopAssignment_witness :
    ∃ (selectedStops : Finset (Fin 5)) (assign : Fin 4 → Fin 5),
      IsStopAssignment sampleStopCoverInstance isStronglyConnected_sampleRoadQuiver
        selectedStops assign ∧
      selectedStops.card = 2 ∧
      ∑ m ∈ selectedStops, assignedStudentCount assign m = 4 := by
  obtain ⟨selectedStops, assign, hassign, hcard⟩ :=
    exists_isStopAssignment_of_isNodeCompressionFeasible
      sampleStopCoverInstance_min_eq_two.2.2.1
  rw [sampleStopCoverInstance_min_eq_two.2.2.2] at hcard
  have hcard2 : selectedStops.card = 2 := by exact_mod_cast hcard
  refine ⟨selectedStops, assign, hassign, hcard2, ?_⟩
  simpa using sum_assignedStudentCount_eq_card hassign

end NodeCompressionWitnesses

section DoorToDoorDetour

private theorem openRouteCost_detour_post_head_le {V : Type*} {w : V → V → ℝ}
    (hw_tri : ∀ i k j, w i j ≤ w i k + w k j) (dest m v : V) :
    ∀ r₂ : List V, openRouteCost w dest (m :: v :: r₂) ≤
      openRouteCost w dest (m :: r₂) + (w m v + w v m)
  | [] => by rw [openRouteCost_cons_cons, openRouteCost_singleton, openRouteCost_singleton]
             linarith [hw_tri v m dest]
  | a :: _ => by rw [openRouteCost_cons_cons, openRouteCost_cons_cons, openRouteCost_cons_cons]
                 linarith [hw_tri v m a]

/-- **Door-to-door round-trip penalty bound (post-stop insertion)**: under the triangle inequality,
inserting `v` immediately after stop `m` adds at most `w m v + w v m`. -/
theorem openRouteCost_detour_post_stop_le {V : Type*} {w : V → V → ℝ}
    (hw_tri : ∀ i k j, w i j ≤ w i k + w k j) (dest m v : V) (r₁ r₂ : List V) :
    openRouteCost w dest (r₁ ++ [m, v] ++ r₂) ≤
      openRouteCost w dest (r₁ ++ [m] ++ r₂) + (w m v + w v m) := by
  induction r₁ with
  | nil => simpa using openRouteCost_detour_post_head_le hw_tri dest m v r₂
  | cons a r₁ ih =>
    cases r₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      conv_lhs => rw [openRouteCost_cons_cons]
      conv_rhs => rw [openRouteCost_cons_cons]
      linarith [openRouteCost_detour_post_head_le hw_tri dest m v r₂]
    | cons _ _ =>
      simp only [List.cons_append] at ih ⊢
      rw [openRouteCost_cons_cons, openRouteCost_cons_cons]; linarith

/-- **Door-to-door round-trip penalty bound (pre-stop insertion at route start)**. -/
theorem openRouteCost_detour_pre_stop_le {V : Type*} {w : V → V → ℝ}
    (hw_nonneg : ∀ i j, 0 ≤ w i j) (dest m v : V) (r₂ : List V) :
    openRouteCost w dest (v :: m :: r₂) ≤ openRouteCost w dest (m :: r₂) + (w m v + w v m) := by
  rw [openRouteCost_cons_cons]; linarith [hw_nonneg m v]

/-- **Door-to-door round-trip penalty bound (general pre-stop insertion)**. -/
theorem openRouteCost_detour_pre_stop_append_le {V : Type*} {w : V → V → ℝ}
    (hw_nonneg : ∀ i j, 0 ≤ w i j) (hw_tri : ∀ i k j, w i j ≤ w i k + w k j)
    (dest m v : V) (r₁ r₂ : List V) :
    openRouteCost w dest (r₁ ++ [v, m] ++ r₂) ≤
      openRouteCost w dest (r₁ ++ [m] ++ r₂) + (w m v + w v m) := by
  induction r₁ with
  | nil => simpa using openRouteCost_detour_pre_stop_le hw_nonneg dest m v r₂
  | cons a r₁ ih =>
    cases r₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      rw [openRouteCost_cons_cons, openRouteCost_cons_cons, openRouteCost_cons_cons]
      linarith [hw_tri a m v]
    | cons _ _ =>
      simp only [List.cons_append] at ih ⊢
      rw [openRouteCost_cons_cons, openRouteCost_cons_cons]; linarith

end DoorToDoorDetour

end Papers.arxiv_2009_13468
