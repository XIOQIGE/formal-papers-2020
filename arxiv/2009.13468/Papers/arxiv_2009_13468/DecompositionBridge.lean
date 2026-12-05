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

public import Papers.arxiv_2009_13468.DecompositionForward
public import Papers.arxiv_2009_13468.PathExtraction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 3 ↔ Section 4.2 SSRP Decomposition Equivalence Bridge

Converse extraction and full equivalence theorem bridging the Section 3 Single School Routing
Problem (SSRP) ILP (eqs. (1)–(13), including stop pickup delays `t^{delay}_i` in eq. (5) and
`N \ {v_0, v_d}` outer summations in eqs. (5)–(6)) and the Section 4.2 weighted set-covering /
set-partitioning decomposition (eqs. (18)–(20)):

1. **Converse extraction bridge (Section 3 ILP → fleet-capped partition)**:
   `exists_fleetCappedPartition_le_sbrpIlpObj` and `optFleetCappedCoverCost_le_sbrpIlpObj`
   extracting a feasible fleet-capped multi-modal partition whose cost lower-bounds every
   depot-to-school feasible door-to-door Section 3 ILP objective (for arbitrary nonnegative
   `stopDelay`).
2. **Exact equivalence in the proportional-speed free-depot door-to-door regime**:
   `optFleetCappedCoverCost_eq_sbrpIlp_min_of_freeDepot` combining `DecompositionForward` and
   converse extraction to identify `optFleetCappedCoverCost` with the exact Section 3 ILP minimum.
3. **Concrete non-vacuity and boundary-constraint witnesses**: `sampleDoorToDoorInstance`,
   `sampleDoorToDoorInstance_bridge_witness` exercising both bridge directions on the five-vertex
   road network (`sampleRoadNetwork`), and
   `exists_reversePath_sbrpIlpFeasible_lt_optFleetCappedCoverCost` witnessing the necessity of
   explicit depot/school boundary arc constraints (Note 5).

## Main declarations

- `exists_fleetCappedPartition_le_sbrpIlpObj`, `optFleetCappedCoverCost_le_sbrpIlpObj`,
  `optFleetCappedCoverCost_eq_sbrpIlp_min_of_freeDepot`.
- `sampleDoorToDoorInstance`, `sampleDoorToDoorInstance_bridge_witness`,
  `sampleReverseDecision`, `exists_reversePath_sbrpIlpFeasible_lt_optFleetCappedCoverCost`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 3 eqs. (1)–(13),
  lines 417–433; Section 4.2 Corollary 1 eqs. (18)–(20), lines 656–671; Section 5.1, line 854).

## Formalization notes

- See `README.md` (`## Formalization Notes`, Notes 1, 3b, and 5).
  Exact equivalence holds in the door-to-door (`stops = ∅`), proportional-speed
  (`roadTime = α * roadDist`), free-depot (`roadDist depot (studentLoc s) = 0`) regime with
  explicit depot/school boundary arc constraints (`hno_in0`, `hno_outd`, `hno_dir`).
-/

public section

namespace Papers.arxiv_2009_13468

open Optimization

section ConverseBridge

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable [Fintype Student] [Fintype Bus] [Fintype AltMode]
variable (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)

/-- **Converse extraction bridge**: under door-to-door service (`inst.stops = ∅`), distinct depot
and school disjoint from student residences, depot-to-school boundary conditions, and nonnegative
bus costs, every feasible Section 3 ILP decision `dv` extracts a fleet-capped multi-modal
partition `D` with `multiModalTripCost inst hconn D ≤ sbrpIlpObj inst hconn dv`. -/
theorem exists_fleetCappedPartition_le_sbrpIlpObj
    (hstops : inst.stops = ∅) (h0d : inst.depot ≠ inst.school)
    (hs0 : ∀ s : Student, inst.studentLoc s ≠ inst.depot)
    (hsd : ∀ s : Student, inst.studentLoc s ≠ inst.school)
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    {dv : SbrpIlpDecision V Student Bus AltMode} (hfeas : IsSbrpIlpFeasible inst hconn dv)
    (hno_in0 : ∀ i ∈ activeNodes inst, ∀ k : Bus, dv.x i inst.depot k = 0)
    (hno_outd : ∀ j ∈ activeNodes inst, ∀ k : Bus, dv.x inst.school j k = 0)
    (hno_dir : ∀ k : Bus, dv.x inst.depot inst.school k = 0) :
    ∃ D : Finset (SbrpTrip Student AltMode),
      IsFleetCappedMultiModalPartition inst hconn D ∧
      multiModalTripCost inst hconn D ≤ sbrpIlpObj inst hconn dv := by
  classical
  let N := activeNodes inst
  have hassign : ∀ s : Student,
      (∑ a : AltMode, dv.u s a) + (∑ k : Bus, dv.z (inst.studentLoc s) s k) = 1 := fun s ↦ by
    have h := hfeas.student_assigned s
    rw [show reachableStops inst hconn s = ∅ by ext m; simp [mem_reachableStops, hstops],
      Finset.empty_union, Finset.sum_singleton] at h; exact h
  let busStudents : Bus → Finset Student := fun k ↦
    Finset.univ.filter fun s ↦ dv.z (inst.studentLoc s) s k = 1
  let activeBuses : Finset Bus := Finset.univ.filter fun k ↦ (busStudents k).Nonempty
  have hbus_props : ∀ k ∈ activeBuses, IsBusTripFeasible inst hconn (busStudents k) ∧
      (∑ i ∈ N \ {inst.school}, dv.x i inst.school k = 1) ∧
      busTripDist inst hconn (busStudents k) ≤
        ∑ i ∈ N, ∑ j ∈ N, inst.road.roadDist hconn i j * dv.x i j k := fun k hk ↦ by
    obtain ⟨s₀, hs₀⟩ := (Finset.mem_filter.mp hk).2
    have hv₀N := studentLoc_mem_activeNodes inst s₀
    have hy₀ : dv.y (inst.studentLoc s₀) k = 1 := (hfeas.y_binary hv₀N k).resolve_left fun h0 ↦ by
      have hz₀ := (Finset.mem_filter.mp hs₀).2; linarith [hfeas.pickup_requires_visit hv₀N s₀ k]
    obtain ⟨u, _, hu_nd, _, hu_all, hsch_in, htime_le, hdist_le⟩ :=
      extract_bus_simple_path inst hconn h0d hfeas hno_in0 hno_outd hno_dir
        hv₀N (hs0 s₀) (hsd s₀) hy₀
    have hsub_u : ∀ s ∈ busStudents k, inst.studentLoc s ∈ u := fun s hs ↦ by
      have hzs := (Finset.mem_filter.mp hs).2; have hvsN := studentLoc_mem_activeNodes inst s
      exact hu_all _ hvsN (hs0 s) (hsd s) ((hfeas.y_binary hvsN k).resolve_left fun h0 ↦ by
        linarith [hfeas.pickup_requires_visit hvsN s k])
    have hcap_trip : (busStudents k).card ≤ inst.capacity := by
      have hge : ((busStudents k).card : ℝ) ≤
          ∑ i ∈ N \ {inst.depot, inst.school}, ∑ s : Student, dv.z i s k := by
        rw [Finset.sum_comm]
        calc ((busStudents k).card : ℝ) = ∑ _s ∈ busStudents k, (1 : ℝ) := by simp
          _ ≤ ∑ s ∈ busStudents k, ∑ i ∈ N \ {inst.depot, inst.school}, dv.z i s k :=
              Finset.sum_le_sum fun s hs ↦
                (Finset.mem_filter.mp hs).2 ▸ Finset.single_le_sum
                  (fun i hi ↦ (hfeas.z_binary (Finset.mem_sdiff.mp hi).1 s k).nonneg)
                  (Finset.mem_sdiff.mpr
                    ⟨studentLoc_mem_activeNodes inst s, by simp [hs0 s, hsd s]⟩)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ ↦
              Finset.sum_nonneg fun i hi ↦
                (hfeas.z_binary (Finset.mem_sdiff.mp hi).1 s k).nonneg
      exact_mod_cast hge.trans (hfeas.capacity_le k)
    have hdel_le : busTripDelay inst (busStudents k) ≤ (u.map inst.stopDelay).sum := by
      rw [busTripDelay_def, ← List.sum_toFinset _ hu_nd]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_)
        fun v _ _ ↦ inst.stopDelay_nonneg v
      rcases Finset.mem_image.mp hv with ⟨s, hs, rfl⟩
      exact List.mem_toFinset.mpr (hsub_u s hs)
    have hbus_time : busTripTime inst hconn (busStudents k) ≤ inst.maxTravelTime := by
      rw [busTripTime_def]
      exact (add_le_add (openRouteCost_map_le_of_subset (inst.road.roadTime_nonneg hconn)
        (inst.road.roadTime_triangle hconn) (inst.road.roadTime_self hconn)
        inst.studentLoc inst.school hsub_u) hdel_le).trans htime_le
    exact ⟨⟨⟨s₀, hs₀⟩, hbus_time, hcap_trip⟩, hsch_in,
      (openRouteCost_map_le_of_subset (inst.road.roadDist_nonneg hconn)
        (inst.road.roadDist_triangle hconn) (inst.road.roadDist_self hconn)
        inst.studentLoc inst.school hsub_u).trans hdist_le⟩
  have huniq_assign : ∀ s : Student,
      (∃ a : AltMode, dv.u s a = 1 ∧ (∀ a', dv.u s a' = 1 → a' = a) ∧
        ∀ k : Bus, dv.z (inst.studentLoc s) s k = 0) ∨
      (∃ k : Bus, dv.z (inst.studentLoc s) s k = 1 ∧
        (∀ k', dv.z (inst.studentLoc s) s k' = 1 → k' = k) ∧
        ∀ a : AltMode, dv.u s a = 0) := fun s ↦ by
    have hsum := hassign s
    have hz_nn : 0 ≤ ∑ k : Bus, dv.z (inst.studentLoc s) s k :=
      Finset.sum_nonneg fun k _ ↦ (hfeas.z_binary (studentLoc_mem_activeNodes inst s) s k).nonneg
    by_cases hu0 : ∀ a : AltMode, dv.u s a = 0
    · right; have hsu : ∑ a : AltMode, dv.u s a = 0 := Finset.sum_eq_zero fun a _ ↦ hu0 a
      obtain ⟨k, _, hzk, hku⟩ := exists_unique_one_of_sum_binary_eq_one
        (fun k _ ↦ hfeas.z_binary (studentLoc_mem_activeNodes inst s) s k) (by linarith)
      exact ⟨k, hzk, fun k' h' ↦ hku k' (Finset.mem_univ k') h', hu0⟩
    · left; push Not at hu0; obtain ⟨a₀, ha₀⟩ := hu0
      have hsu_ge : 1 ≤ ∑ a : AltMode, dv.u s a := ((hfeas.u_binary s a₀).resolve_left ha₀) ▸
        Finset.single_le_sum (fun a _ ↦ (hfeas.u_binary s a).nonneg) (Finset.mem_univ a₀)
      obtain ⟨a, _, hua, hau⟩ := exists_unique_one_of_sum_binary_eq_one
        (fun a _ ↦ hfeas.u_binary s a) (by linarith)
      refine ⟨a, hua, fun a' h' ↦ hau a' (Finset.mem_univ a') h', fun k ↦
        (hfeas.z_binary (studentLoc_mem_activeNodes inst s) s k).resolve_right fun h1 ↦ ?_⟩
      have hge : 1 ≤ ∑ k' : Bus, dv.z (inst.studentLoc s) s k' := h1 ▸ Finset.single_le_sum
        (fun k' _ ↦ (hfeas.z_binary (studentLoc_mem_activeNodes inst s) s k').nonneg)
        (Finset.mem_univ k)
      linarith
  let busTrips : Finset (SbrpTrip Student AltMode) :=
    activeBuses.image fun k ↦ .bus (busStudents k)
  let altTrips : Finset (SbrpTrip Student AltMode) :=
    (Finset.univ.filter fun p : Student × AltMode ↦ dv.u p.1 p.2 = 1).image fun p ↦ .alt p.1 p.2
  let D : Finset (SbrpTrip Student AltMode) := busTrips ∪ altTrips
  have hbus_inj : ∀ k₁ ∈ activeBuses, ∀ k₂ ∈ activeBuses,
      busStudents k₁ = busStudents k₂ → k₁ = k₂ := fun k₁ hk₁ k₂ _ heq ↦ by
    obtain ⟨s, hs₁⟩ := (Finset.mem_filter.mp hk₁).2
    have hz₁ := (Finset.mem_filter.mp hs₁).2; have hz₂ := (Finset.mem_filter.mp (heq ▸ hs₁)).2
    rcases huniq_assign s with ⟨_, _, _, hz0⟩ | ⟨_, _, hku, _⟩
    exacts [by linarith [hz0 k₁], (hku k₁ hz₁).trans (hku k₂ hz₂).symm]
  have hD_part : IsFleetCappedMultiModalPartition inst hconn D := by
    refine ⟨⟨(isMultiModalCover_iff inst hconn D).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro τ hτ; rcases Finset.mem_union.mp hτ with hb | ha
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
        exact (bus_mem_feasibleTrips_iff inst hconn _).mpr (hbus_props k hk).1
      · obtain ⟨⟨s, a⟩, _, rfl⟩ := Finset.mem_image.mp ha
        exact alt_mem_feasibleTrips inst hconn s a
    · intro s; rcases huniq_assign s with ⟨a, hua, _, _⟩ | ⟨k, hzk, _, _⟩
      · exact ⟨.alt s a, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(s, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩, rfl⟩),
          Finset.mem_singleton_self s⟩
      · have hs : s ∈ busStudents k := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hzk⟩
        exact ⟨.bus (busStudents k), Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨s, hs⟩⟩, rfl⟩), hs⟩
    · intro τ₁ h₁ τ₂ h₂ hne; refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne ?_
      have hmemD : ∀ {τ}, τ ∈ D → s ∈ τ.studentsSet →
          (∃ a, τ = .alt s a ∧ dv.u s a = 1) ∨
          (∃ k, τ = .bus (busStudents k) ∧ dv.z (inst.studentLoc s) s k = 1) := by
        intro τ hτ hsτ; rcases Finset.mem_union.mp hτ with hb | ha
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
          exact .inr ⟨k, rfl, (Finset.mem_filter.mp hsτ).2⟩
        · obtain ⟨⟨s', a⟩, hp, rfl⟩ := Finset.mem_image.mp ha
          obtain rfl := Finset.mem_singleton.mp hsτ
          exact .inl ⟨a, rfl, (Finset.mem_filter.mp hp).2⟩
      rcases hmemD h₁ hs₁ with ⟨a₁, rfl, hu₁⟩ | ⟨k₁, rfl, hz₁⟩ <;>
        rcases hmemD h₂ hs₂ with ⟨a₂, rfl, hu₂⟩ | ⟨k₂, rfl, hz₂⟩ <;>
        rcases huniq_assign s with ⟨_, _, hau, hz0⟩ | ⟨_, _, hku, hu0⟩
      · rw [(hau a₁ hu₁).trans (hau a₂ hu₂).symm]
      · linarith [hu0 a₁]
      · linarith [hz0 k₂]
      · linarith [hu0 a₁]
      · linarith [hz0 k₁]
      · linarith [hu0 a₂]
      · linarith [hz0 k₁]
      · rw [(hku k₁ hz₁).trans (hku k₂ hz₂).symm]
    · have hbus_cnt : busTripCount D = activeBuses.card := by
        rw [busTripCount_apply, ← Finset.card_image_of_injOn (s := activeBuses)
          (f := (fun k ↦ SbrpTrip.bus (busStudents k) : Bus → SbrpTrip Student AltMode))
          fun k₁ hk₁ k₂ hk₂ h ↦ hbus_inj k₁ hk₁ k₂ hk₂ (SbrpTrip.bus.inj h)]
        congr 1; ext τ; simp only [D, Finset.mem_filter, Finset.mem_union]; refine ⟨?_, fun hb ↦ ?_⟩
        · rintro ⟨hb | ha, ht⟩
          · exact hb
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha; simp at ht
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
          exact ⟨.inl (Finset.mem_image.mpr ⟨k, hk, rfl⟩), rfl⟩
      rw [hbus_cnt]; exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
  have hdisj_ba : Disjoint busTrips altTrips := Finset.disjoint_left.mpr fun _ hb ha ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp ha; cases h
  have hcost_bus : ∑ τ ∈ busTrips, tripCost inst hconn τ ≤ inst.busFixedCost * dv.kBuses +
      inst.busPerMileCost * ∑ i ∈ N, ∑ j ∈ N,
        inst.road.roadDist hconn i j * ∑ k : Bus, dv.x i j k := by
    rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h ↦ hbus_inj k₁ hk₁ k₂ hk₂ (SbrpTrip.bus.inj h))]
    simp_rw [tripCost_bus, busTripCost_apply, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hact_le : (activeBuses.card : ℝ) ≤ dv.kBuses := by
      rw [← hfeas.bus_count_eq]
      calc (activeBuses.card : ℝ) =
            ∑ k ∈ activeBuses, ∑ i ∈ N \ {inst.school}, dv.x i inst.school k := by
            rw [Finset.sum_congr rfl fun k hk ↦ (hbus_props k hk).2.1]; simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
            Finset.sum_nonneg fun i hi ↦ (hfeas.x_binary (Finset.mem_sdiff.mp hi).1
              (school_mem_activeNodes inst) k).nonneg
    have hdist_le : ∑ k ∈ activeBuses, busTripDist inst hconn (busStudents k) ≤
        ∑ i ∈ N, ∑ j ∈ N, inst.road.roadDist hconn i j * ∑ k : Bus, dv.x i j k := by
      have hswap : ∑ i ∈ N, ∑ j ∈ N, inst.road.roadDist hconn i j * ∑ k : Bus, dv.x i j k =
          ∑ k : Bus, ∑ i ∈ N, ∑ j ∈ N, inst.road.roadDist hconn i j * dv.x i j k := by
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      rw [hswap]
      exact (Finset.sum_le_sum fun k hk ↦ (hbus_props k hk).2.2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
          Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
            mul_nonneg (inst.road.roadDist_nonneg hconn i j) (hfeas.x_binary hi hj k).nonneg)
    linarith [mul_le_mul_of_nonneg_left hact_le hfix, mul_le_mul_of_nonneg_left hdist_le hper]
  have hcost_alt : ∑ τ ∈ altTrips, tripCost inst hconn τ =
      ∑ a : AltMode, inst.altPerMileCost a *
        ∑ s : Student, dv.u s a * inst.road.roadDist hconn (inst.studentLoc s) inst.school := by
    rw [Finset.sum_image (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦
      Prod.ext (SbrpTrip.alt.inj h).1 (SbrpTrip.alt.inj h).2)]
    simp_rw [tripCost_alt, altTripCost_apply, altTripDist_def]
    rw [Finset.sum_filter, show ∑ p : Student × AltMode, (if dv.u p.1 p.2 = 1 then
        inst.altPerMileCost p.2 *
          inst.road.roadDist hconn (inst.studentLoc p.1) inst.school else 0) =
        ∑ p : Student × AltMode, inst.altPerMileCost p.2 *
          (dv.u p.1 p.2 * inst.road.roadDist hconn (inst.studentLoc p.1) inst.school) from
        Finset.sum_congr rfl fun ⟨s, a⟩ _ ↦ by rcases hfeas.u_binary s a with h | h <;> simp [h],
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp; rw [Finset.mul_sum]
  refine ⟨D, hD_part, ?_⟩
  rw [multiModalTripCost_apply, Finset.sum_union hdisj_ba, sbrpIlpObj_def, hcost_alt]; linarith

/-- **Lower bound on the Section 3 ILP**: the fleet-capped multi-modal cover optimum (equivalently
the fleet-capped WSCP/WSPP ILP optimum) lower-bounds every depot-to-school feasible door-to-door
Section 3 ILP objective value. -/
theorem optFleetCappedCoverCost_le_sbrpIlpObj
    (hstops : inst.stops = ∅) (h0d : inst.depot ≠ inst.school)
    (hs0 : ∀ s : Student, inst.studentLoc s ≠ inst.depot)
    (hsd : ∀ s : Student, inst.studentLoc s ≠ inst.school)
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    {dv : SbrpIlpDecision V Student Bus AltMode} (hfeas : IsSbrpIlpFeasible inst hconn dv)
    (hno_in0 : ∀ i ∈ activeNodes inst, ∀ k : Bus, dv.x i inst.depot k = 0)
    (hno_outd : ∀ j ∈ activeNodes inst, ∀ k : Bus, dv.x inst.school j k = 0)
    (hno_dir : ∀ k : Bus, dv.x inst.depot inst.school k = 0) :
    optFleetCappedCoverCost inst hconn ≤ (sbrpIlpObj inst hconn dv : WithTop ℝ) := by
  obtain ⟨D, hD, hcost⟩ := exists_fleetCappedPartition_le_sbrpIlpObj inst hconn hstops h0d hs0 hsd
    hfix hper hfeas hno_in0 hno_outd hno_dir
  exact (optTripCost_le inst hconn ((isMultiModalCover_iff inst hconn D).mp hD.1.1).1
    ⟨hD.1.1, hD.2⟩).trans (WithTop.coe_le_coe.mpr hcost)

/-- **Exact equivalence in the proportional-speed zero-depot-cost door-to-door regime**: under
proportional travel speed and zero depot-to-pickup distance, `optFleetCappedCoverCost` equals the
exact minimum of `sbrpIlpObj` over all depot-to-school feasible Section 3 ILP decisions. -/
theorem optFleetCappedCoverCost_eq_sbrpIlp_min_of_freeDepot
    (hstops : inst.stops = ∅) (h0d : inst.depot ≠ inst.school)
    (hs0 : ∀ s : Student, inst.studentLoc s ≠ inst.depot)
    (hsd : ∀ s : Student, inst.studentLoc s ≠ inst.school)
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a) (htmax : 0 ≤ inst.maxTravelTime)
    {α : ℝ} (hα : 0 < α)
    (hprop : ∀ u v : V, inst.road.roadTime hconn u v = α * inst.road.roadDist hconn u v)
    (hfree : ∀ s : Student, inst.road.roadDist hconn inst.depot (inst.studentLoc s) = 0)
    (hex : ∃ D, IsFleetCappedMultiModalPartition inst hconn D) :
    ∃ dvStar : SbrpIlpDecision V Student Bus AltMode, IsSbrpIlpFeasible inst hconn dvStar ∧
      (∀ i k, dvStar.x i inst.depot k = 0) ∧ (∀ j k, dvStar.x inst.school j k = 0) ∧
      (∀ k, dvStar.x inst.depot inst.school k = 0) ∧
      optFleetCappedCoverCost inst hconn = (sbrpIlpObj inst hconn dvStar : WithTop ℝ) ∧
      ∀ dv, IsSbrpIlpFeasible inst hconn dv →
        (∀ i ∈ activeNodes inst, ∀ k : Bus, dv.x i inst.depot k = 0) →
        (∀ j ∈ activeNodes inst, ∀ k : Bus, dv.x inst.school j k = 0) →
        (∀ k : Bus, dv.x inst.depot inst.school k = 0) →
        sbrpIlpObj inst hconn dvStar ≤ sbrpIlpObj inst hconn dv := by
  classical
  let S_part := (feasibleTrips inst hconn).powerset.filter
    (IsFleetCappedMultiModalPartition inst hconn)
  have hSne : S_part.Nonempty := by
    obtain ⟨D₀, hD₀⟩ := hex
    exact ⟨D₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((isMultiModalCover_iff inst hconn D₀).mp hD₀.1.1).1, hD₀⟩⟩
  obtain ⟨Dstar, hDstar_mem, hDstar_min⟩ :=
    Finset.exists_mem_eq_inf' hSne (multiModalTripCost inst hconn)
  have hDstar := (Finset.mem_filter.mp hDstar_mem).2
  have hDstar_opt : optFleetCappedCoverCost inst hconn =
      (multiModalTripCost inst hconn Dstar : WithTop ℝ) := by
    rw [← optFleetCappedPartitionCost_eq_optFleetCappedCoverCost inst hconn hfix hper halt]
    refine le_antisymm
      (optTripCost_le inst hconn ((isMultiModalCover_iff inst hconn Dstar).mp hDstar.1.1).1 hDstar)
      ((le_optTripCost_iff inst hconn
        (fun D hD ↦ ((isMultiModalCover_iff inst hconn D).mp hD.1.1).1) _).mpr fun D hD ↦
        WithTop.coe_le_coe.mpr (hDstar_min.symm ▸ Finset.inf'_le _ (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((isMultiModalCover_iff inst hconn D).mp hD.1.1).1, hD⟩)))
  obtain ⟨dvStar, hfeas, h1, h2, h3, _, hobj_le⟩ :=
    exists_sbrpIlpDecision_of_partition_proportional inst hconn h0d hs0 hsd hper htmax hα hprop
      (depotBound := 0) (fun s ↦ (hfree s).le) hDstar
  simp only [mul_zero, add_zero] at hobj_le
  have hge := optFleetCappedCoverCost_le_sbrpIlpObj inst hconn hstops h0d hs0 hsd hfix hper
    hfeas (fun i _ k ↦ h1 i k) (fun j _ k ↦ h2 j k) h3
  have hobj_eq : sbrpIlpObj inst hconn dvStar = multiModalTripCost inst hconn Dstar :=
    le_antisymm hobj_le (WithTop.coe_le_coe.mp (hDstar_opt ▸ hge))
  refine ⟨dvStar, hfeas, h1, h2, h3, hDstar_opt.trans (congrArg _ hobj_eq.symm),
    fun dv hdv h1' h2' h3' ↦ WithTop.coe_le_coe.mp (hobj_eq ▸ hDstar_opt ▸
      optFleetCappedCoverCost_le_sbrpIlpObj inst hconn hstops h0d hs0 hsd hfix hper
        hdv h1' h2' h3')⟩

end ConverseBridge

/-! ### Concrete non-vacuity witness on `sampleRoadNetwork` -/

section ConcreteBridgeWitness

attribute [local instance] sampleRoadQuiver

/-- Concrete five-vertex door-to-door SBRP instance built on `sampleRoadNetwork`
(`stops = ∅`, depot `0`, students at `1, 2`, school `4`, `capacity = 3`, `maxTravelTime = 8`). -/
def sampleDoorToDoorInstance : SbrpInstance (Fin 5) (Fin 2) (Fin 1) (Fin 1) :=
  { sampleSbrpInstance with stops := ∅ }

/-- Non-vacuity witness exercising both directions of the Section 3 ↔ Section 4.2 bridge on
`sampleDoorToDoorInstance`: the partition `{.bus Finset.univ}` of cost `112` lifts via route
`0 → 1 → 2 → 4` to a depot-to-school feasible Section 3 ILP decision of cost `≤ 118`
(`100 + 2 * (3 + 3 + 3)`), and conversely the converse bridge lower-bounds its objective by the
exact fleet-capped cover optimum `112`. -/
theorem sampleDoorToDoorInstance_bridge_witness :
    let I := sampleDoorToDoorInstance; let hc := isStronglyConnected_sampleRoadQuiver
    let D : Finset (SbrpTrip (Fin 2) (Fin 1)) := {.bus Finset.univ}
    IsFleetCappedMultiModalPartition I hc D ∧ multiModalTripCost I hc D = 112 ∧
      ∃ dv : SbrpIlpDecision (Fin 5) (Fin 2) (Fin 1) (Fin 1), IsSbrpIlpFeasible I hc dv ∧
        (∀ i k, dv.x i I.depot k = 0) ∧ (∀ j k, dv.x I.school j k = 0) ∧
        (∀ k, dv.x I.depot I.school k = 0) ∧ dv.kBuses = 1 ∧ sbrpIlpObj I hc dv ≤ 118 ∧
        optFleetCappedCoverCost I hc ≤ (sbrpIlpObj I hc dv : WithTop ℝ) ∧
        ∃ D' : Finset (SbrpTrip (Fin 2) (Fin 1)),
          IsFleetCappedMultiModalPartition I hc D' ∧
          multiModalTripCost I hc D' ≤ sbrpIlpObj I hc dv := by
  intro I hc D
  have hpart : IsFleetCappedMultiModalPartition I hc D :=
    (sampleSbrpInstance_setCoverReduction_witness).2.2.1
  have hcost : multiModalTripCost I hc D = 112 :=
    (sampleSbrpInstance_setCoverReduction_witness).2.2.2.1
  have hperm : List.Perm [(0 : Fin 2), 1] (Finset.univ : Finset (Fin 2)).toList :=
    perm_toList_iff.mpr ⟨by decide, fun s ↦ by fin_cases s <;> simp⟩
  let r : Finset (Fin 2) → List (Fin 2) := fun _ ↦ [0, 1]
  have hsubD : busTripSubsets D = {Finset.univ} := by ext P; rw [mem_busTripSubsets]; simp [D]
  have hr_perm : ∀ P ∈ busTripSubsets D, List.Perm (r P) P.toList := fun P hP ↦ by
    rw [hsubD, Finset.mem_singleton] at hP; subst hP; exact hperm
  have hr_time : ∀ P ∈ busTripSubsets D,
      openRouteCost (I.road.roadTime hc) I.school ((r P).map I.studentLoc) +
        busTripDelay I P ≤ I.maxTravelTime := by
    intro P hP; rw [hsubD, Finset.mem_singleton] at hP; subst hP
    have hdel : busTripDelay I Finset.univ = 0 :=
      busTripDelay_eq_zero I fun s _ ↦ by
        fin_cases s <;> simp [I, sampleDoorToDoorInstance]
    rw [hdel, add_zero]
    change sampleRoadNetwork.roadTime hc 1 2 + sampleRoadNetwork.roadTime hc 2 4 ≤ 8
    simp only [sampleRoadNetwork_roadTime]; norm_num
  obtain ⟨dv, hfeas, h1, h2, h3, hkb, hobj⟩ :=
    exists_sbrpIlpDecision_of_partition_routes I hc (by decide)
      (fun s ↦ by fin_cases s <;> decide) (fun s ↦ by fin_cases s <;> decide)
      (by change (0 : ℝ) ≤ 2; norm_num) (by change (0 : ℝ) ≤ 8; norm_num) hpart r hr_perm hr_time
  have hcnt : busTripCount D = 1 := by
    change busTripCount ({.bus Finset.univ} : Finset (SbrpTrip (Fin 2) (Fin 1))) = 1; decide
  have hobj118 : sbrpIlpObj I hc dv ≤ 118 := by
    refine hobj.trans_eq ?_
    rw [hsubD, hcnt, Finset.sum_singleton, Finset.sum_singleton]
    have hmap : List.map I.studentLoc (r Finset.univ) = [1, 2] := rfl
    have d01 : I.road.roadDist hc I.depot 1 = 3 := by
      change sampleRoadNetwork.roadDist hc 0 1 = 3; simp [sampleRoadNetwork_roadDist]
    have hor : openRouteCost (I.road.roadDist hc) I.school [1, 2] = 6 := by
      change sampleRoadNetwork.roadDist hc 1 2 + sampleRoadNetwork.roadDist hc 2 4 = 6
      simp [sampleRoadNetwork_roadDist]; norm_num
    have hfix_val : I.busFixedCost = 100 := rfl; have hper_val : I.busPerMileCost = 2 := rfl
    rw [hmap, hor, depotEntryDist_cons, d01, hfix_val, hper_val]; norm_num
  have hfix : 0 ≤ I.busFixedCost := by change (0 : ℝ) ≤ 100; norm_num
  have hper : 0 ≤ I.busPerMileCost := by change (0 : ℝ) ≤ 2; norm_num
  obtain ⟨D', hD', hcostD'⟩ := exists_fleetCappedPartition_le_sbrpIlpObj I hc rfl (by decide)
    (fun s ↦ by fin_cases s <;> decide) (fun s ↦ by fin_cases s <;> decide) hfix hper hfeas
    (fun i _ k ↦ h1 i k) (fun j _ k ↦ h2 j k) h3
  have hopt_le := optFleetCappedCoverCost_le_sbrpIlpObj I hc rfl (by decide)
    (fun s ↦ by fin_cases s <;> decide) (fun s ↦ by fin_cases s <;> decide) hfix hper hfeas
    (fun i _ k ↦ h1 i k) (fun j _ k ↦ h2 j k) h3
  exact ⟨hpart, hcost, dv, hfeas, h1, h2, h3, by rw [hkb, hcnt]; norm_num, hobj118, hopt_le,
    D', hD', hcostD'⟩

/-- Reverse `school → student 0 → student 1 → depot` path (`4 → 1 → 2 → 0`) on
`sampleDoorToDoorInstance` with `kBuses = 0`, witnessing that Section 3 eqs. (2)–(13) without
explicit depot/school boundary arc constraints allow dodging fixed bus costs (Note 5). -/
noncomputable def sampleReverseDecision : SbrpIlpDecision (Fin 5) (Fin 2) (Fin 1) (Fin 1) where
  x i j _ := pathArcInd ([4, 1, 2, 0] : List (Fin 5)) i j
  y i _ := if i = 1 ∨ i = 2 then 1 else 0
  z i s _ := if (i = 1 ∧ s = 0) ∨ (i = 2 ∧ s = 1) then 1 else 0
  u _ _ := 0
  kBuses := 0

/-- **Note 5 witness (necessity of depot/school boundary arc constraints)**: without `hno_in0` and
`hno_outd`, `sampleReverseDecision` satisfies every constraint of `IsSbrpIlpFeasible` on
`sampleDoorToDoorInstance` with `kBuses = 0` and achieves objective `38 < 112`, strictly below
`optFleetCappedCoverCost`. -/
theorem exists_reversePath_sbrpIlpFeasible_lt_optFleetCappedCoverCost :
    let I := sampleDoorToDoorInstance; let hc := isStronglyConnected_sampleRoadQuiver
    IsSbrpIlpFeasible I hc sampleReverseDecision ∧
      sampleReverseDecision.kBuses = 0 ∧
      sbrpIlpObj I hc sampleReverseDecision = 38 ∧
      (sbrpIlpObj I hc sampleReverseDecision : WithTop ℝ) < optFleetCappedCoverCost I hc := by
  intro I hc
  have hN : activeNodes I = ({0, 1, 2, 4} : Finset (Fin 5)) := by
    ext v; rw [mem_activeNodes, mem_pickupLocs]
    fin_cases v <;> simp [I, sampleDoorToDoorInstance, Fin.exists_fin_two]
  have hnd : ([4, 1, 2, 0] : List (Fin 5)).Nodup := by decide
  have hfeas : IsSbrpIlpFeasible I hc sampleReverseDecision := by
    classical
    rw [isSbrpIlpFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi k; fin_cases k; dsimp
      have hi' : i ∈ ({1, 2} : Finset (Fin 5)) := by
        rw [hN] at hi
        fin_cases i <;> simp [I, sampleDoorToDoorInstance] at hi ⊢
      rw [hN]; fin_cases i <;> simp [sampleReverseDecision] at hi' ⊢
    · intro k; fin_cases k; dsimp
      refine (Finset.sum_congr (s₂ := ({1, 2} : Finset (Fin 5)))
        (by ext x; fin_cases x <;> simp [I, sampleDoorToDoorInstance])
        fun _ _ ↦ rfl).trans ?_
      refine Eq.trans ?_ (Finset.sum_congr (s₂ := ({1, 2} : Finset (Fin 5)))
        (by ext x; fin_cases x <;> simp [I, sampleDoorToDoorInstance])
        fun _ _ ↦ rfl).symm
      simp [I, sampleDoorToDoorInstance, sampleReverseDecision]
    · intro Q _ hQne k; fin_cases k; exact sum_pathArcInd_subtour hnd hQne
    · intro k; fin_cases k; dsimp
      refine le_trans (le_of_eq (Finset.sum_congr (s₂ := ({1, 2} : Finset (Fin 5)))
        (by ext x; fin_cases x <;> simp [I, sampleDoorToDoorInstance])
        fun _ _ ↦ Finset.sum_congr (s₂ := ({1, 2, 4} : Finset (Fin 5)))
          (by ext x; fin_cases x <;> simp [I, sampleDoorToDoorInstance])
          fun _ _ ↦ rfl)) ?_
      simp [I, sampleDoorToDoorInstance, sampleRoadNetwork_roadTime,
        sampleReverseDecision]
      norm_num
    · intro k; fin_cases k; dsimp
      refine le_trans (le_of_eq (Finset.sum_congr (s₂ := ({1, 2} : Finset (Fin 5)))
        (by ext x; fin_cases x <;> simp [I, sampleDoorToDoorInstance])
        fun _ _ ↦ rfl)) ?_
      simp only [Fin.sum_univ_two, I, sampleDoorToDoorInstance,
        sampleReverseDecision]
      norm_num
    · intro i _ s k; fin_cases k; fin_cases i <;> fin_cases s <;> norm_num [sampleReverseDecision]
    · intro s
      have hrs : reachableStops I hc s = ∅ := by
        ext m; simp [mem_reachableStops, I, sampleDoorToDoorInstance]
      refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr
        (s₂ := ({I.studentLoc s} : Finset (Fin 5)))
        (by ext x; simp [hrs]) fun _ _ ↦ rfl)) ?_
      fin_cases s <;> simp [I, sampleDoorToDoorInstance, sampleReverseDecision]
    · rw [Fin.sum_univ_one]
      refine (Finset.sum_congr (s₂ := ({0, 1, 2} : Finset (Fin 5)))
        (by ext x; fin_cases x <;> simp [I, sampleDoorToDoorInstance])
        fun _ _ ↦ rfl).trans ?_
      simp [I, sampleDoorToDoorInstance, sampleReverseDecision]
    · norm_num [sampleReverseDecision]
    · intro i _ j _ k; fin_cases k; exact isBinary_pathArcInd _ i j
    · intro i _ k; fin_cases k; exact isBinary_ite _
    · intro i _ s k; fin_cases k; exact isBinary_ite _
    · intro _ _; exact isBinary_zero
  have hobj : sbrpIlpObj I hc sampleReverseDecision = 38 := by
    rw [sbrpIlpObj_def, hN]
    simp [I, sampleDoorToDoorInstance, sampleRoadNetwork_roadDist,
      sampleReverseDecision]
    norm_num
  have hcov : optFleetCappedCoverCost I hc = (112 : ℝ) := by
    have hfix : 0 ≤ I.busFixedCost := by change (0 : ℝ) ≤ 100; norm_num
    have hper : 0 ≤ I.busPerMileCost := by change (0 : ℝ) ≤ 2; norm_num
    have halt : ∀ a, 0 ≤ I.altPerMileCost a := fun _ ↦ by change (0 : ℝ) ≤ 20; norm_num
    rw [← optFleetCappedPartitionCost_eq_optFleetCappedCoverCost I hc hfix hper halt]
    exact sampleSbrpInstance_setCoverReduction_witness.2.2.2.2.2.2
  exact ⟨hfeas, rfl, hobj, by rw [hobj, hcov]; exact WithTop.coe_lt_coe.mpr (by norm_num)⟩

end ConcreteBridgeWitness

end Papers.arxiv_2009_13468
