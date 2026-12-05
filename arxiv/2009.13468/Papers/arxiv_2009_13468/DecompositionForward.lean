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

public import Papers.arxiv_2009_13468.PathArcIndicators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Forward Constructive Bridge (Multi-Modal Partition → Section 3 SSRP ILP)

Constructive lifting of fleet-capped multi-modal partitions from Section 4.2 into feasible
depot-to-school decisions for the Section 3 Single School Routing Problem (SSRP) ILP
(eqs. (1)–(13), including stop pickup delays `t^{delay}_i` in eq. (5) and `N \ {v_0, v_d}` outer
summations in eqs. (5)–(6)):

1. **Depot entry distance**: `depotEntryDist` giving the shortest-path distance from `inst.depot`
   to the first pickup vertex of a route (`0` if empty).
2. **Route-realized forward bridge**: `exists_sbrpIlpDecision_of_partition_routes` constructing an
   explicit `SbrpIlpDecision` satisfying all repaired constraints (2)–(13), depot/school boundary
   conditions, exact bus count `dv.kBuses = busTripCount D`, and objective bounded by fixed bus
   cost, realized route distances (including depot legs), and alternate-mode cost.
3. **Proportional-speed forward bridge**: `exists_sbrpIlpDecision_of_partition_proportional`
   specializing to `roadTime = α * roadDist` (`α > 0`, for arbitrary nonnegative `stopDelay`) and
   bounding the Section 3 ILP objective by
   `multiModalTripCost D + busPerMileCost * busTripCount D * depotBound`.

## Main declarations

- `depotEntryDist`, `depotEntryDist_nil`, `depotEntryDist_cons`.
- `exists_sbrpIlpDecision_of_partition_routes`.
- `exists_sbrpIlpDecision_of_partition_proportional`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 3 eqs. (1)–(13),
  lines 417–433; Section 4.2 Corollary 1 eqs. (18)–(20), lines 656–671; Section 5.1, line 854).

## Formalization notes

- See `README.md` (`## Formalization Notes`, Notes 1, 3b, and 5).
  Exact Section 3 ↔ 4.2 cost equivalence is scoped to the door-to-door (`stops = ∅`),
  proportional-speed (`roadTime = α * roadDist`), free-depot (`roadDist depot (studentLoc s) = 0`)
  regime with explicit depot/school boundary arc constraints.
-/

public section

namespace Papers.arxiv_2009_13468

open Optimization

section ForwardBridge

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)

/-- Shortest-path distance from `inst.depot` to the first stop of route `l`, or `0` if empty. -/
noncomputable def depotEntryDist (l : List V) : ℝ :=
  match l with
  | [] => 0
  | v :: _ => inst.road.roadDist hconn inst.depot v

lemma depotEntryDist_def (l : List V) : depotEntryDist inst hconn l =
    match l with | [] => 0 | v :: _ => inst.road.roadDist hconn inst.depot v := by rfl

@[simp, grind =] lemma depotEntryDist_nil : depotEntryDist inst hconn [] = 0 := by rfl

@[simp, grind =] lemma depotEntryDist_cons (v : V) (l : List V) :
    depotEntryDist inst hconn (v :: l) = inst.road.roadDist hconn inst.depot v := by rfl

variable [Fintype Student] [Fintype Bus] [Fintype AltMode]

/-- **Forward constructive bridge (route-realized)**: lifts any fleet-capped multi-modal partition
`D` with time-feasible pickup orderings `r P` to a depot-to-school feasible Section 3 ILP decision
`dv` with `dv.kBuses = busTripCount D` and objective bounded by fixed bus cost, realized route
distances (including depot legs), and alternate-mode cost. -/
theorem exists_sbrpIlpDecision_of_partition_routes
    (h0d : inst.depot ≠ inst.school) (hs0 : ∀ s : Student, inst.studentLoc s ≠ inst.depot)
    (hsd : ∀ s : Student, inst.studentLoc s ≠ inst.school)
    (hper : 0 ≤ inst.busPerMileCost) (htmax : 0 ≤ inst.maxTravelTime)
    {D : Finset (SbrpTrip Student AltMode)} (hD : IsFleetCappedMultiModalPartition inst hconn D)
    (r : Finset Student → List Student) (hr_perm : ∀ P ∈ busTripSubsets D, List.Perm (r P) P.toList)
    (hr_time : ∀ P ∈ busTripSubsets D,
      openRouteCost (inst.road.roadTime hconn) inst.school ((r P).map inst.studentLoc) +
        busTripDelay inst P ≤ inst.maxTravelTime) :
    ∃ dv : SbrpIlpDecision V Student Bus AltMode, IsSbrpIlpFeasible inst hconn dv ∧
      (∀ i k, dv.x i inst.depot k = 0) ∧ (∀ j k, dv.x inst.school j k = 0) ∧
      (∀ k, dv.x inst.depot inst.school k = 0) ∧ dv.kBuses = (busTripCount D : ℝ) ∧
      sbrpIlpObj inst hconn dv ≤ inst.busFixedCost * (busTripCount D : ℝ) +
        inst.busPerMileCost * ∑ P ∈ busTripSubsets D,
          (depotEntryDist inst hconn ((r P).map inst.studentLoc) +
            openRouteCost (inst.road.roadDist hconn) inst.school ((r P).map inst.studentLoc)) +
        ∑ τ ∈ D, match τ with | .bus _ => 0 | .alt s a => altTripCost inst hconn s a := by
  classical
  have hDsub := ((isMultiModalCover_iff inst hconn D).mp hD.1.1).1
  have hDcov := ((isMultiModalCover_iff inst hconn D).mp hD.1.1).2; have hDdisj := hD.1.2
  obtain ⟨φ, hφ_inj⟩ := Function.Embedding.nonempty_of_card_le (α := busTripSubsets D) (β := Bus)
    (by rw [Fintype.card_coe, card_busTripSubsets]; exact hD.2)
  let busAssign : Bus → Option (Finset Student) := fun k ↦
    if h : ∃ P : busTripSubsets D, φ P = k then some (Classical.choose h).1 else none
  have hba_app : ∀ P (hP : P ∈ busTripSubsets D), busAssign (φ ⟨P, hP⟩) = some P := fun P hP ↦ by
    have hex : ∃ Q : busTripSubsets D, φ Q = φ ⟨P, hP⟩ := ⟨⟨P, hP⟩, rfl⟩
    simp only [busAssign, dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg some (congrArg Subtype.val (hφ_inj (Classical.choose_spec hex)))
  have hba_some : ∀ k P, busAssign k = some P →
      ∃ hP : P ∈ busTripSubsets D, φ ⟨P, hP⟩ = k := fun k P hk ↦ by
    by_cases hex : ∃ Q : busTripSubsets D, φ Q = k
    · simp only [busAssign, dite_eq_left_of_eq_true (eq_true hex), Option.some.injEq] at hk
      subst hk; exact ⟨(Classical.choose hex).2, Classical.choose_spec hex⟩
    · simp only [busAssign, dite_eq_right_iff.mpr fun h ↦ absurd h hex] at hk; cases hk
  let uPath : Finset Student → List V := fun P ↦ dedupLeft ((r P).map inst.studentLoc)
  let fullPath : Finset Student → List V := fun P ↦ inst.depot :: (uPath P ++ [inst.school])
  have huProps : ∀ P ∈ busTripSubsets D, uPath P ≠ [] ∧ (fullPath P).Nodup ∧
      (∀ v ∈ fullPath P, v ∈ activeNodes inst) ∧ (∀ s ∈ P, inst.studentLoc s ∈ uPath P) := by
    intro P hP
    have hPf := (bus_mem_feasibleTrips_iff inst hconn P).mp (hDsub (mem_busTripSubsets.mp hP))
    have hmem_r := (perm_toList_iff.mp (hr_perm P hP)).2; obtain ⟨s₀, hs₀⟩ := hPf.nonempty
    have hu_ne : uPath P ≠ [] := fun hem ↦ by
      have : inst.studentLoc s₀ ∈ uPath P :=
        (mem_dedupLeft _ _).mpr (List.mem_map_of_mem ((hmem_r s₀).mpr hs₀))
      simp [hem] at this
    have hu_node : ∀ v ∈ uPath P, v ∈ activeNodes inst ∧ v ≠ inst.depot ∧ v ≠ inst.school :=
      fun v hv ↦ by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp ((mem_dedupLeft _ v).mp hv)
        exact ⟨studentLoc_mem_activeNodes inst s, hs0 s, hsd s⟩
    have hnd : (fullPath P).Nodup := List.nodup_cons.mpr ⟨fun h0 ↦ by
        rcases List.mem_append.mp h0 with h | h
        exacts [(hu_node _ h).2.1 rfl, h0d (List.mem_singleton.mp h)],
      List.nodup_append.mpr ⟨dedupLeft_nodup _, List.nodup_singleton _, fun x hx y hy hxy ↦
        (hu_node _ hx).2.2 (List.mem_singleton.mp hy ▸ hxy)⟩⟩
    refine ⟨hu_ne, hnd, fun v hv ↦ ?_,
      fun s hs ↦ (mem_dedupLeft _ _).mpr (List.mem_map_of_mem ((hmem_r s).mpr hs))⟩
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact depot_mem_activeNodes inst
    · rcases List.mem_append.mp hv' with h | h
      exacts [(hu_node v h).1, by rw [List.mem_singleton.mp h]; exact school_mem_activeNodes inst]
  let dv : SbrpIlpDecision V Student Bus AltMode :=
    { x := fun i j k ↦ match busAssign k with | some P => pathArcInd (fullPath P) i j | none => 0
      y := fun i k ↦ match busAssign k with | some P => if i ∈ uPath P then 1 else 0 | none => 0
      z := fun i s k ↦ match busAssign k with
        | some P => if s ∈ P ∧ i = inst.studentLoc s then 1 else 0 | none => 0
      u := fun s a ↦ if SbrpTrip.alt s a ∈ D then 1 else 0
      kBuses := (busTripCount D : ℝ) }
  have hbdry : (∀ i k, dv.x i inst.depot k = 0) ∧ (∀ j k, dv.x inst.school j k = 0) ∧
      (∀ k, dv.x inst.depot inst.school k = 0) := by
    refine ⟨fun i k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_⟩ <;>
    · dsimp [dv]; cases hk : busAssign k with
      | none => rfl
      | some P =>
        obtain ⟨hne, hnd, _, _⟩ := huProps P (hba_some k P hk).1
        have hb := pathArcInd_depot_boundary hne hnd
        first | exact hb.1 i | exact hb.2.1 j | exact hb.2.2
  have hnone_of_notMem : ∀ k, k ∉ Finset.univ.image φ → busAssign k = none := fun k hk ↦ by
    cases hbk : busAssign k with
    | none => rfl
    | some P =>
      obtain ⟨hP, hφeq⟩ := hba_some k P hbk
      exact absurd (Finset.mem_image.mpr ⟨⟨P, hP⟩, Finset.mem_univ _, hφeq⟩) hk
  have hfeas : IsSbrpIlpFeasible inst hconn dv := by
    rw [isSbrpIlpFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi k
      have hi0 : i ≠ inst.depot := fun h ↦ (Finset.mem_sdiff.mp hi).2 (by simp [h])
      have hid : i ≠ inst.school := fun h ↦ (Finset.mem_sdiff.mp hi).2 (by simp [h])
      dsimp [dv]; cases hk : busAssign k with
      | none => simp
      | some P =>
        obtain ⟨_, hnd, hsub, _⟩ := huProps P (hba_some k P hk).1
        rw [sum_pathArcInd_out hnd hsub, sum_pathArcInd_in hnd hsub]
        simp [fullPath, dropLast_cons_append_singleton, hi0, hid]
    · intro k; dsimp [dv]; cases hk : busAssign k with
      | none => simp
      | some P =>
        obtain ⟨hne, hnd, hsub, _⟩ := huProps P (hba_some k P hk).1
        have hb := pathArcInd_depot_boundary hne hnd
        have hout : ∑ j ∈ activeNodes inst \ {inst.depot, inst.school},
            pathArcInd (fullPath P) inst.depot j =
            ∑ j ∈ activeNodes inst, pathArcInd (fullPath P) inst.depot j :=
          Finset.sum_subset Finset.sdiff_subset fun j hj hj' ↦ by
            by_cases h1 : j = inst.depot
            · rw [h1]; exact hb.1 inst.depot
            · by_cases h2 : j = inst.school
              · rw [h2]; exact hb.2.2
              · exact absurd (Finset.mem_sdiff.mpr ⟨hj, by simp [h1, h2]⟩) hj'
        have hin : ∑ i ∈ activeNodes inst \ {inst.depot, inst.school},
            pathArcInd (fullPath P) i inst.school =
            ∑ i ∈ activeNodes inst, pathArcInd (fullPath P) i inst.school :=
          Finset.sum_subset Finset.sdiff_subset fun i hi hi' ↦ by
            by_cases h1 : i = inst.depot
            · rw [h1]; exact hb.2.2
            · by_cases h2 : i = inst.school
              · rw [h2]; exact hb.2.1 inst.school
              · exact absurd (Finset.mem_sdiff.mpr ⟨hi, by simp [h1, h2]⟩) hi'
        rw [hout, hin, sum_pathArcInd_out hnd hsub, sum_pathArcInd_in hnd hsub,
          dropLast_cons_append_singleton]; simp [fullPath]
    · intro Q _ hQne k; dsimp [dv]; cases hk : busAssign k with
      | none =>
        simp only [Finset.sum_const_zero]
        have : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQne.card_pos
        linarith
      | some P => exact sum_pathArcInd_subtour (huProps P (hba_some k P hk).1).2.1 hQne
    · intro k; dsimp [dv]; cases hk : busAssign k with
      | none => simp only [mul_zero, Finset.sum_const_zero]; exact htmax
      | some P =>
        obtain ⟨hP, _⟩ := hba_some k P hk; obtain ⟨_, hnd, hsub, _⟩ := huProps P hP
        rw [sum_weight_pathArcInd_sdiff_depot_dest
          (fun i j ↦ inst.road.roadTime hconn i j + inst.stopDelay i) inst.depot inst.school
          hnd fun v hv ↦ hsub v (List.mem_cons_of_mem _ hv), openRouteCost_add_left]
        have htoFinset : (uPath P).toFinset = P.image inst.studentLoc := by
          ext v
          simp only [List.mem_toFinset, uPath, mem_dedupLeft, List.mem_map, Finset.mem_image]
          constructor
          · rintro ⟨s, hs, rfl⟩
            exact ⟨s, ((perm_toList_iff.mp (hr_perm P hP)).2 s).mp hs, rfl⟩
          · rintro ⟨s, hs, rfl⟩
            exact ⟨s, ((perm_toList_iff.mp (hr_perm P hP)).2 s).mpr hs, rfl⟩
        have hdel_eq : ((uPath P).map inst.stopDelay).sum = busTripDelay inst P := by
          rw [busTripDelay_def, ← htoFinset,
            ← List.sum_toFinset _ (dedupLeft_nodup ((r P).map inst.studentLoc))]
        rw [hdel_eq]
        exact (add_le_add (openRouteCost_sublist_le (inst.road.roadTime_nonneg hconn)
          (inst.road.roadTime_triangle hconn) inst.school (dedupLeft_sublist _)) le_rfl).trans
          (hr_time P hP)
    · intro k; dsimp [dv]; cases hk : busAssign k with
      | none => simp only [Finset.sum_const_zero]; exact Nat.cast_nonneg _
      | some P =>
        have hPf := (bus_mem_feasibleTrips_iff inst hconn P).mp
          (hDsub (mem_busTripSubsets.mp (hba_some k P hk).1))
        rw [Finset.sum_comm, Finset.sum_congr rfl fun s _ ↦ show
            ∑ i ∈ activeNodes inst \ {inst.depot, inst.school},
              (if s ∈ P ∧ i = inst.studentLoc s then (1 : ℝ) else 0) =
                if s ∈ P then 1 else 0 from by
                  have hmem_s :
                      inst.studentLoc s ∈ activeNodes inst \ {inst.depot, inst.school} :=
                    Finset.mem_sdiff.mpr ⟨studentLoc_mem_activeNodes inst s, by simp [hs0 s, hsd s]⟩
                  by_cases hs : s ∈ P <;> simp [hs, hmem_s],
          Finset.sum_boole, show Finset.univ.filter (· ∈ P) = P by ext s; simp]
        exact_mod_cast hPf.card_le
    · intro i _ s k; dsimp [dv]; cases hk : busAssign k with
      | none => exact le_rfl
      | some P =>
        have hsm := (huProps P (hba_some k P hk).1).2.2.2
        by_cases h : s ∈ P ∧ i = inst.studentLoc s
        · rcases h with ⟨hsP, rfl⟩; simp [hsP, hsm s hsP]
        · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
    · intro s; obtain ⟨τ₀, hτ₀D, hsτ₀⟩ := hDcov s
      have huniq : ∀ τ ∈ D, s ∈ τ.studentsSet → τ = τ₀ := fun τ hτ hsτ ↦ by_contra fun hne ↦
        Finset.disjoint_left.mp (hDdisj τ hτ τ₀ hτ₀D hne) hsτ hsτ₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun k _ ↦ by
          have hne := (Finset.mem_erase.mp hi).1; dsimp [dv]; cases busAssign k <;> simp [hne],
        add_zero]
      cases hτ₀c : τ₀ with
      | alt s' a₀ =>
        subst hτ₀c; cases Finset.mem_singleton.mp hsτ₀
        have halt1 : ∑ a : AltMode, dv.u s a = 1 := by
          simp [show ∀ a, dv.u s a = if a = a₀ then 1 else 0 from fun a ↦ by
            dsimp [dv]; by_cases ha : a = a₀
            · subst ha; simp [hτ₀D]
            · simp [ha, show SbrpTrip.alt s a ∉ D from fun hm ↦
                ha (SbrpTrip.alt.inj (huniq _ hm (Finset.mem_singleton_self s))).2]]
        have hbus0 : ∑ k : Bus, dv.z (inst.studentLoc s) s k = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            dsimp [dv]; cases hk : busAssign k with
            | none => rfl
            | some P => simp [show s ∉ P from fun hsP ↦ by
                have := huniq (.bus P) (mem_busTripSubsets.mp (hba_some k P hk).1) hsP
                cases this]
        rw [halt1, hbus0, add_zero]
      | bus P₀ =>
        subst hτ₀c; have hsP₀ : s ∈ P₀ := hsτ₀; have hP₀ := mem_busTripSubsets.mpr hτ₀D
        have halt0 : ∑ a : AltMode, dv.u s a = 0 := Finset.sum_eq_zero fun a _ ↦ by
          dsimp [dv]; simp [show SbrpTrip.alt s a ∉ D from fun hm ↦ by
            have := huniq (.alt s a) hm (Finset.mem_singleton_self s); cases this]
        let k₀ : Bus := φ ⟨P₀, hP₀⟩
        have hbus1 : ∑ k : Bus, dv.z (inst.studentLoc s) s k = 1 := by
          simp [show ∀ k, dv.z (inst.studentLoc s) s k = if k = k₀ then 1 else 0 from fun k ↦ by
            dsimp [dv]; by_cases hkk : k = k₀
            · subst hkk; rw [hba_app P₀ hP₀]; simp [hsP₀]
            · cases hk : busAssign k with
              | none => simp [hkk]
              | some P =>
                obtain ⟨hP, hkφ⟩ := hba_some k P hk
                simp [hkk, show s ∉ P from fun hsP ↦ by
                  have hPe := SbrpTrip.bus.inj (huniq (.bus P) (mem_busTripSubsets.mp hP) hsP)
                  subst hPe; exact hkk hkφ.symm]]
        rw [halt0, hbus1, zero_add]
    · have hschool_in : ∀ k : Bus, ∑ i ∈ activeNodes inst \ {inst.school}, dv.x i inst.school k =
          if k ∈ Finset.univ.image φ then (1 : ℝ) else 0 := fun k ↦ by
        by_cases hk : k ∈ Finset.univ.image φ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
          obtain ⟨⟨P, hP⟩, _, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hne, hnd, hsub, _⟩ := huProps P hP; dsimp [dv]
          rw [hba_app P hP, Finset.sum_subset Finset.sdiff_subset (fun i hi hi' ↦ by
            have : i = inst.school := by
              by_contra h; exact hi' (Finset.mem_sdiff.mpr ⟨hi, Finset.notMem_singleton.mpr h⟩)
            rw [this]; exact (pathArcInd_depot_boundary hne hnd).2.1 _),
            sum_pathArcInd_in hnd hsub]; simp [fullPath]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
          dsimp [dv]; rw [hnone_of_notMem k hk]; simp
      simp_rw [hschool_in, Finset.sum_boole]
      rw [show Finset.univ.filter (· ∈ Finset.univ.image φ) = Finset.univ.image φ by ext k; simp,
        Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe,
        card_busTripSubsets]
    · change (busTripCount D : ℝ) ≤ (Fintype.card Bus : ℝ); exact_mod_cast hD.2
    · intro i _ j _ k; dsimp [dv]; cases busAssign k with
      | none => exact isBinary_zero | some _ => exact isBinary_pathArcInd _ i j
    · intro i _ k; dsimp [dv]; cases busAssign k with
      | none => exact isBinary_zero | some _ => exact isBinary_ite _
    · intro i _ s k; dsimp [dv]; cases busAssign k with
      | none => exact isBinary_zero | some _ => exact isBinary_ite _
    · intro s a; dsimp [dv]; exact isBinary_ite _
  have hobj_le : sbrpIlpObj inst hconn dv ≤
      inst.busFixedCost * (busTripCount D : ℝ) +
        inst.busPerMileCost * ∑ P ∈ busTripSubsets D,
          (depotEntryDist inst hconn ((r P).map inst.studentLoc) +
            openRouteCost (inst.road.roadDist hconn) inst.school ((r P).map inst.studentLoc)) +
        ∑ τ ∈ D, match τ with | .bus _ => 0 | .alt s a => altTripCost inst hconn s a := by
    rw [sbrpIlpObj_def]
    have hdist_swap : ∑ i ∈ activeNodes inst, ∑ j ∈ activeNodes inst,
        inst.road.roadDist hconn i j * ∑ k : Bus, dv.x i j k =
        ∑ P ∈ busTripSubsets D, ∑ i ∈ activeNodes inst, ∑ j ∈ activeNodes inst,
          inst.road.roadDist hconn i j * pathArcInd (fullPath P) i j := by
      simp_rw [Finset.mul_sum]
      calc _ = ∑ i ∈ activeNodes inst, ∑ k : Bus, ∑ j ∈ activeNodes inst,
              inst.road.roadDist hconn i j * dv.x i j k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Bus, ∑ i ∈ activeNodes inst, ∑ j ∈ activeNodes inst,
              inst.road.roadDist hconn i j * dv.x i j k := Finset.sum_comm
        _ = ∑ k ∈ Finset.univ.image φ, ∑ i ∈ activeNodes inst, ∑ j ∈ activeNodes inst,
              inst.road.roadDist hconn i j * dv.x i j k := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro k _ hk; simp [dv, hnone_of_notMem k hk]
        _ = _ := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h), Finset.univ_eq_attach,
              ← Finset.sum_attach (busTripSubsets D)]
            exact Finset.sum_congr rfl fun P _ ↦ by simp [dv, hba_app P.1 P.2]
    have hdist_le : ∑ P ∈ busTripSubsets D, ∑ i ∈ activeNodes inst, ∑ j ∈ activeNodes inst,
        inst.road.roadDist hconn i j * pathArcInd (fullPath P) i j ≤
        ∑ P ∈ busTripSubsets D, (depotEntryDist inst hconn ((r P).map inst.studentLoc) +
          openRouteCost (inst.road.roadDist hconn) inst.school ((r P).map inst.studentLoc)) := by
      refine Finset.sum_le_sum fun P hP ↦ ?_; obtain ⟨hne, hnd, hsub, _⟩ := huProps P hP
      rw [sum_weight_pathArcInd_depot (inst.road.roadDist hconn) inst.depot inst.school
        hne hnd hsub]
      have hhd : inst.road.roadDist hconn inst.depot ((uPath P).head hne) =
          depotEntryDist inst hconn ((r P).map inst.studentLoc) := by
        cases hrm : (r P).map inst.studentLoc with
        | nil => simp [uPath, hrm] at hne
        | cons v _ =>
          rw [depotEntryDist_cons, show (uPath P).head hne = v by simp [uPath, hrm]]
      rw [hhd]; exact add_le_add_right (openRouteCost_sublist_le (inst.road.roadDist_nonneg hconn)
        (inst.road.roadDist_triangle hconn) inst.school (dedupLeft_sublist _)) _
    have halt_eq : (∑ a : AltMode, inst.altPerMileCost a *
        ∑ s : Student, dv.u s a * inst.road.roadDist hconn (inst.studentLoc s) inst.school) =
        ∑ τ ∈ D, match τ with | .bus _ => 0 | .alt s a => altTripCost inst hconn s a := by
      let g : Student × AltMode → SbrpTrip Student AltMode := fun p ↦ .alt p.1 p.2
      have h1 : (∑ a : AltMode, inst.altPerMileCost a *
          ∑ s : Student, dv.u s a * inst.road.roadDist hconn (inst.studentLoc s) inst.school) =
          ∑ p : Student × AltMode, if g p ∈ D then altTripCost inst hconn p.1 p.2 else 0 := by
        rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp [dv, g]; by_cases h : SbrpTrip.alt s a ∈ D <;> simp [h, altTripDist_def]
      let f : SbrpTrip Student AltMode → ℝ := fun τ ↦
        if τ ∈ D then (match τ with | .bus _ => 0 | .alt s a => altTripCost inst hconn s a) else 0
      have h2 : ∑ p : Student × AltMode, (if g p ∈ D then altTripCost inst hconn p.1 p.2 else 0) =
          ∑ τ ∈ Finset.univ.image g, f τ := by
        rw [Finset.sum_image fun p₁ _ p₂ _ h ↦
          Prod.ext (SbrpTrip.alt.inj h).1 (SbrpTrip.alt.inj h).2]
      rw [h1, h2, ← Finset.sum_filter, show (Finset.univ.image g).filter (· ∈ D) =
          D.filter fun τ ↦ match τ with | .bus _ => false | .alt _ _ => true by
            ext τ; cases τ <;> simp [g], Finset.sum_filter]
      exact Finset.sum_congr rfl fun τ _ ↦ by cases τ <;> simp
    rw [hdist_swap, halt_eq]
    exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hdist_le hper) _) _
  exact ⟨dv, hfeas, hbdry.1, hbdry.2.1, hbdry.2.2, rfl, hobj_le⟩

private lemma openRouteCost_scale {α : Type*} (w : α → α → ℝ) (dest : α) (c : ℝ) :
    ∀ l : List α, openRouteCost (fun u v ↦ c * w u v) dest l = c * openRouteCost w dest l
  | [] => by simp | [_] => by simp
  | _ :: b :: r => by
    rw [openRouteCost_cons_cons, openRouteCost_cons_cons, openRouteCost_scale w dest c (b :: r),
      mul_add]

/-- **Forward constructive bridge (proportional speed)**: if `roadTime = α * roadDist` (`α > 0`),
every fleet-capped partition `D` lifts to a depot-to-school feasible Section 3 ILP decision whose
obj exceeds `multiModalTripCost D` by at most `busPerMileCost * busTripCount D * depotBound`. -/
theorem exists_sbrpIlpDecision_of_partition_proportional
    (h0d : inst.depot ≠ inst.school) (hs0 : ∀ s : Student, inst.studentLoc s ≠ inst.depot)
    (hsd : ∀ s : Student, inst.studentLoc s ≠ inst.school)
    (hper : 0 ≤ inst.busPerMileCost) (htmax : 0 ≤ inst.maxTravelTime)
    {α : ℝ} (hα : 0 < α)
    (hprop : ∀ u v : V, inst.road.roadTime hconn u v = α * inst.road.roadDist hconn u v)
    {depotBound : ℝ}
    (hdepot : ∀ s : Student, inst.road.roadDist hconn inst.depot (inst.studentLoc s) ≤ depotBound)
    {D : Finset (SbrpTrip Student AltMode)} (hD : IsFleetCappedMultiModalPartition inst hconn D) :
    ∃ dv : SbrpIlpDecision V Student Bus AltMode, IsSbrpIlpFeasible inst hconn dv ∧
      (∀ i k, dv.x i inst.depot k = 0) ∧ (∀ j k, dv.x inst.school j k = 0) ∧
      (∀ k, dv.x inst.depot inst.school k = 0) ∧ dv.kBuses = (busTripCount D : ℝ) ∧
      sbrpIlpObj inst hconn dv ≤ multiModalTripCost inst hconn D +
        inst.busPerMileCost * (busTripCount D : ℝ) * depotBound := by
  classical
  have hDsub := ((isMultiModalCover_iff inst hconn D).mp hD.1.1).1
  have hfn : inst.road.roadTime hconn = fun u v ↦ α * inst.road.roadDist hconn u v :=
    funext fun u ↦ funext fun v ↦ hprop u v
  let r : Finset Student → List Student := fun P ↦ Classical.choose
    (exists_perm_minOpenRouteCost (inst.road.roadDist hconn) inst.studentLoc inst.school P)
  have hr_spec : ∀ P, List.Perm (r P) P.toList ∧ busTripDist inst hconn P =
      openRouteCost (inst.road.roadDist hconn) inst.school ((r P).map inst.studentLoc) :=
    fun P ↦ Classical.choose_spec
      (exists_perm_minOpenRouteCost (inst.road.roadDist hconn) inst.studentLoc inst.school P)
  have hr_time : ∀ P ∈ busTripSubsets D,
      openRouteCost (inst.road.roadTime hconn) inst.school ((r P).map inst.studentLoc) +
        busTripDelay inst P ≤ inst.maxTravelTime := fun P hP ↦ by
    have hPf := (bus_mem_feasibleTrips_iff inst hconn P).mp (hDsub (mem_busTripSubsets.mp hP))
    obtain ⟨l, hl_perm, hl_eq⟩ :=
      exists_perm_minOpenRouteCost (inst.road.roadTime hconn) inst.studentLoc inst.school P
    have hle : α * busTripDist inst hconn P ≤
        minOpenRouteCost (inst.road.roadTime hconn) inst.studentLoc inst.school P := by
      rw [hl_eq, hfn, openRouteCost_scale]
      exact mul_le_mul_of_nonneg_left (minOpenRouteCost_le_openRouteCost _ _ _ hl_perm) hα.le
    rw [hfn, openRouteCost_scale, ← (hr_spec P).2]
    exact (add_le_add hle le_rfl).trans (by rw [← busTripTime_def]; exact hPf.time_le)
  obtain ⟨dv, hfeas, h1, h2, h3, hkb, hobj⟩ :=
    exists_sbrpIlpDecision_of_partition_routes inst hconn h0d hs0 hsd hper htmax hD r
      (fun P _ ↦ (hr_spec P).1) hr_time
  refine ⟨dv, hfeas, h1, h2, h3, hkb, hobj.trans ?_⟩
  have hsum_le : ∑ P ∈ busTripSubsets D,
      (depotEntryDist inst hconn ((r P).map inst.studentLoc) +
        openRouteCost (inst.road.roadDist hconn) inst.school ((r P).map inst.studentLoc)) ≤
      (busTripCount D : ℝ) * depotBound + ∑ P ∈ busTripSubsets D, busTripDist inst hconn P := by
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun P _ ↦ (hr_spec P).2.symm]
    refine add_le_add_left ((Finset.sum_le_sum fun P hP ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, card_busTripSubsets])) _
    cases hrm : (r P).map inst.studentLoc with
    | nil =>
      obtain ⟨s₀, hs₀⟩ :=
        ((bus_mem_feasibleTrips_iff inst hconn P).mp (hDsub (mem_busTripSubsets.mp hP))).nonempty
      have := List.mem_map_of_mem (f := inst.studentLoc)
        (((perm_toList_iff.mp (hr_spec P).1).2 s₀).mpr hs₀)
      simp [hrm] at this
    | cons v _ =>
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp (show v ∈ (r P).map inst.studentLoc by simp [hrm])
      rw [depotEntryDist_cons]; exact hdepot s
  have hcost_decomp : multiModalTripCost inst hconn D =
      inst.busFixedCost * (busTripCount D : ℝ) +
        inst.busPerMileCost * ∑ P ∈ busTripSubsets D, busTripDist inst hconn P +
        ∑ τ ∈ D, match τ with | .bus _ => 0 | .alt s a => altTripCost inst hconn s a := by
    let bfun : SbrpTrip Student AltMode → ℝ :=
      fun τ ↦ match τ with | .bus P => busTripCost inst hconn P | .alt _ _ => 0
    let afun : SbrpTrip Student AltMode → ℝ :=
      fun τ ↦ match τ with | .bus _ => 0 | .alt s a => altTripCost inst hconn s a
    rw [multiModalTripCost_apply,
      Finset.sum_congr rfl fun τ _ ↦ show tripCost inst hconn τ = bfun τ + afun τ by
        cases τ <;> simp [bfun, afun], Finset.sum_add_distrib]
    congr 1
    have hbp : ∑ τ ∈ D, bfun τ = ∑ P ∈ busTripSubsets D, busTripCost inst hconn P := by
      rw [← Finset.sum_image (f := bfun) (g := SbrpTrip.bus) (s := busTripSubsets D)
        (fun _ _ _ _ h ↦ SbrpTrip.bus.inj h)]
      symm; rw [Finset.sum_subset fun τ hτ ↦ by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hτ; exact mem_busTripSubsets.mp hP]
      intro τ hτ hnot; cases τ with
      | bus P => exact absurd (Finset.mem_image.mpr ⟨P, mem_busTripSubsets.mpr hτ, rfl⟩) hnot
      | alt _ _ => rfl
    rw [hbp]; simp_rw [busTripCost_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      card_busTripSubsets, ← Finset.mul_sum]; ring
  rw [hcost_decomp]
  have hmul := mul_le_mul_of_nonneg_left hsum_le hper
  rw [mul_add, ← mul_assoc] at hmul; linarith

end ForwardBridge

end Papers.arxiv_2009_13468
