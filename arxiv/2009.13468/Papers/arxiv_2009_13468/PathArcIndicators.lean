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

public import Papers.arxiv_2009_13468.SetCoverReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary ILP Refinement and Simple-Path Arc Indicators

Supporting combinatorial infrastructure for the Section 3 ↔ Section 4.2 SSRP decomposition bridge:

1. **Direct Corollary 1 binary ILP (18)–(20) refinement**: `selectedTrips_tripIndicator`,
   `tripIndicator_selectedTrips`, `sbrpWscpIlpObj_eq_multiModalTripCost_selectedTrips`,
   `sbrpWscpIlp_solves_sbrpWsppIlp`, and
   `fleetCappedSbrpWscpIlp_solves_fleetCappedSbrpWsppIlp`.
2. **Simple-path arc indicators (`pathArcInd`)**: binary arc indicators along duplicate-free walks,
   in-degree and out-degree sums (`sum_pathArcInd_out`, `sum_pathArcInd_in`), subtour-elimination
   bound (`sum_pathArcInd_subtour`), weighted arc-sum identities
   (`sum_weight_pathArcInd_append_singleton`, `sum_weight_pathArcInd_append_singleton_rect`,
   `sum_weight_pathArcInd_depot`, `sum_weight_pathArcInd_sdiff_depot`,
   `sum_weight_pathArcInd_sdiff_depot_dest`), left-deduplication (`dedupLeft`), depot/school
   boundary identities (`pathArcInd_depot_boundary`), and route-cost covering lower bound
   (`openRouteCost_map_le_of_subset`).
3. **Bus-trip subset projection**: `busTripSubsets`, `mem_busTripSubsets`, and
   `card_busTripSubsets`.

## Main declarations

- `selectedTrips_tripIndicator`, `tripIndicator_selectedTrips`,
  `sbrpWscpIlpObj_eq_multiModalTripCost_selectedTrips`, `sbrpWscpIlp_solves_sbrpWsppIlp`,
  `fleetCappedSbrpWscpIlp_solves_fleetCappedSbrpWsppIlp`.
- `pathArcInd`, `isBinary_pathArcInd`, `sum_pathArcInd_out`, `sum_pathArcInd_in`,
  `sum_pathArcInd_subtour`, `sum_weight_pathArcInd_append_singleton`,
  `sum_weight_pathArcInd_append_singleton_rect`, `sum_weight_pathArcInd_depot`,
  `sum_weight_pathArcInd_sdiff_depot`, `sum_weight_pathArcInd_sdiff_depot_dest`, `dedupLeft`,
  `dedupLeft_nodup`, `dedupLeft_sublist`, `mem_dedupLeft`, `dropLast_cons_append_singleton`,
  `pathArcInd_depot_boundary`, `openRouteCost_map_le_of_subset`.
- `busTripSubsets`, `mem_busTripSubsets`, `card_busTripSubsets`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 3 eqs. (1)–(13),
  lines 417–433; Section 4.2 Corollary 1 eqs. (18)–(20), lines 656–671).

## Formalization notes

- See `README.md` (`## Formalization Notes`, Notes 1, 3b, and 5).
-/

public section

namespace Papers.arxiv_2009_13468

open Optimization

/-! ### 1. Direct Corollary 1 binary ILP (18)–(20) refinement -/

section BinaryIlpRefinement

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable [Fintype Student] [Fintype AltMode]
variable (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)

/-- Selecting active trips from the indicator of a feasible trip subfamily recovers it. -/
theorem selectedTrips_tripIndicator {𝒞 : Finset (SbrpTrip Student AltMode)}
    (h𝒞 : 𝒞 ⊆ feasibleTrips inst hconn) : selectedTrips inst hconn (tripIndicator 𝒞) = 𝒞 := by
  ext τ; rw [mem_selectedTrips]; by_cases hτ : τ ∈ 𝒞 <;> simp [hτ, fun h ↦ h𝒞 h]

/-- The indicator of `selectedTrips` recovers any binary vector supported on `feasibleTrips`. -/
theorem tripIndicator_selectedTrips {y : SbrpTrip Student AltMode → ℝ}
    (hbin : ∀ τ, IsBinary (y τ)) (hsupp : ∀ τ, τ ∉ feasibleTrips inst hconn → y τ = 0) :
    tripIndicator (selectedTrips inst hconn y) = y := by
  funext τ; by_cases hτ : τ ∈ feasibleTrips inst hconn
  · rcases hbin τ with h0 | h1
    · rw [tripIndicator_of_notMem (by simp [h0]), h0]
    · rw [tripIndicator_of_mem (by simp [hτ, h1]), h1]
  · rw [tripIndicator_of_notMem (by simp [hτ]), hsupp τ hτ]

/-- On a binary vector supported on `feasibleTrips`, `sbrpWscpIlpObj` equals `multiModalTripCost`
of `selectedTrips`. -/
theorem sbrpWscpIlpObj_eq_multiModalTripCost_selectedTrips {y : SbrpTrip Student AltMode → ℝ}
    (hbin : ∀ τ, IsBinary (y τ)) (hsupp : ∀ τ, τ ∉ feasibleTrips inst hconn → y τ = 0) :
    sbrpWscpIlpObj inst hconn y = multiModalTripCost inst hconn (selectedTrips inst hconn y) := by
  rw [← sbrpWscpIlpObj_tripIndicator inst hconn (fun _ h ↦ ((mem_selectedTrips inst hconn).mp h).1),
    tripIndicator_selectedTrips inst hconn hbin hsupp]

private lemma sum_busTrips_eq_count {y : SbrpTrip Student AltMode → ℝ}
    (hbin : ∀ τ, IsBinary (y τ)) (hsupp : ∀ τ, τ ∉ feasibleTrips inst hconn → y τ = 0) :
    ∑ P ∈ feasibleBusTrips inst hconn, y (.bus P) =
      (busTripCount (selectedTrips inst hconn y) : ℝ) := by
  classical
  let 𝒞 := selectedTrips inst hconn y
  have hsub : 𝒞 ⊆ feasibleTrips inst hconn := fun _ h ↦ ((mem_selectedTrips inst hconn).mp h).1
  rw [Finset.sum_congr rfl fun P _ ↦ show y (.bus P) = if SbrpTrip.bus P ∈ 𝒞 then 1 else 0 from by
      rw [← tripIndicator_selectedTrips inst hconn hbin hsupp]; by_cases h : SbrpTrip.bus P ∈ 𝒞
      · rw [tripIndicator_of_mem h, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      · rw [tripIndicator_of_notMem h, ite_eq_right_iff.mpr fun hy ↦ absurd hy h],
    Finset.sum_boole, busTripCount_apply, ← Finset.card_image_of_injective
      (f := (SbrpTrip.bus : Finset Student → SbrpTrip Student AltMode)) _
      fun _ _ h ↦ SbrpTrip.bus.inj h]
  congr 2; ext τ; cases τ with
  | bus P =>
    simp only [Finset.mem_image, Finset.mem_filter, SbrpTrip.bus.injEq, exists_eq_right, and_true]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(mem_feasibleBusTrips inst hconn).mpr
      ((bus_mem_feasibleTrips_iff inst hconn P).mp (hsub h)), h⟩⟩
  | alt _ _ => simp

/-- **Corollary 1 unconstrained ILP refinement**: any optimal WSCP binary ILP vector refines to an
optimal WSPP binary ILP vector of equal cost and no greater bus-trip count. -/
theorem sbrpWscpIlp_solves_sbrpWsppIlp [DecidableEq Student]
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a) {y : SbrpTrip Student AltMode → ℝ}
    (hy : IsSbrpWscpIlpFeasible inst hconn y)
    (hopt : ∀ y', IsSbrpWscpIlpFeasible inst hconn y' →
      sbrpWscpIlpObj inst hconn y ≤ sbrpWscpIlpObj inst hconn y') :
    ∃ y' : SbrpTrip Student AltMode → ℝ, IsSbrpWsppIlpFeasible inst hconn y' ∧
      (∀ y'', IsSbrpWsppIlpFeasible inst hconn y'' →
        sbrpWscpIlpObj inst hconn y' ≤ sbrpWscpIlpObj inst hconn y'') ∧
      sbrpWscpIlpObj inst hconn y' = sbrpWscpIlpObj inst hconn y ∧
      ∑ P ∈ feasibleBusTrips inst hconn, y' (.bus P) ≤
        ∑ P ∈ feasibleBusTrips inst hconn, y (.bus P) := by
  have hcov := (isSbrpWscpIlpFeasible_tripIndicator_iff inst hconn _).mp
    (tripIndicator_selectedTrips inst hconn hy.1 hy.2.1 |>.symm ▸ hy)
  obtain ⟨D, hD, hcD, hbD⟩ :=
    exists_isMultiModalPartition_le_of_cover inst hconn hfix hper halt hcov
  have hy'p := (isSbrpWsppIlpFeasible_tripIndicator_iff inst hconn D).mpr hD
  have hDsub := ((isMultiModalCover_iff inst hconn D).mp hD.1).1
  have heq : sbrpWscpIlpObj inst hconn (tripIndicator D) = sbrpWscpIlpObj inst hconn y :=
    le_antisymm (by rw [sbrpWscpIlpObj_tripIndicator inst hconn hDsub,
      sbrpWscpIlpObj_eq_multiModalTripCost_selectedTrips inst hconn hy.1 hy.2.1]; exact hcD)
      (hopt _ ⟨hy'p.1, hy'p.2.1, fun s ↦ (hy'p.2.2 s).ge⟩)
  refine ⟨tripIndicator D, hy'p, fun y'' h ↦ heq.trans_le (hopt y'' ⟨h.1, h.2.1, fun s ↦
    (h.2.2 s).ge⟩), heq, ?_⟩
  rw [sum_busTrips_eq_count inst hconn hy'p.1 hy'p.2.1,
    sum_busTrips_eq_count inst hconn hy.1 hy.2.1, selectedTrips_tripIndicator inst hconn hDsub]
  exact_mod_cast hbD

/-- **Corollary 1 fleet-capped ILP refinement**: any optimal fleet-capped WSCP binary ILP vector
refines to an optimal fleet-capped WSPP binary ILP vector of equal cost and ≤ bus count. -/
theorem fleetCappedSbrpWscpIlp_solves_fleetCappedSbrpWsppIlp [DecidableEq Student] [Fintype Bus]
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a) {y : SbrpTrip Student AltMode → ℝ}
    (hy : IsFleetCappedSbrpWscpIlpFeasible inst hconn y)
    (hopt : ∀ y', IsFleetCappedSbrpWscpIlpFeasible inst hconn y' →
      sbrpWscpIlpObj inst hconn y ≤ sbrpWscpIlpObj inst hconn y') :
    ∃ y' : SbrpTrip Student AltMode → ℝ, IsFleetCappedSbrpWsppIlpFeasible inst hconn y' ∧
      (∀ y'', IsFleetCappedSbrpWsppIlpFeasible inst hconn y'' →
        sbrpWscpIlpObj inst hconn y' ≤ sbrpWscpIlpObj inst hconn y'') ∧
      sbrpWscpIlpObj inst hconn y' = sbrpWscpIlpObj inst hconn y ∧
      ∑ P ∈ feasibleBusTrips inst hconn, y' (.bus P) ≤
        ∑ P ∈ feasibleBusTrips inst hconn, y (.bus P) := by
  have hcov := (isFleetCappedSbrpWscpIlpFeasible_tripIndicator_iff inst hconn _).mp
    (tripIndicator_selectedTrips inst hconn hy.1.1 hy.1.2.1 |>.symm ▸ hy)
  obtain ⟨D, hD, hcD, hbD⟩ :=
    exists_isMultiModalPartition_le_of_cover inst hconn hfix hper halt hcov.1
  have hy'p :=
    (isFleetCappedSbrpWsppIlpFeasible_tripIndicator_iff inst hconn D).mpr ⟨hD, hbD.trans hcov.2⟩
  have hDsub := ((isMultiModalCover_iff inst hconn D).mp hD.1).1
  have heq : sbrpWscpIlpObj inst hconn (tripIndicator D) = sbrpWscpIlpObj inst hconn y :=
    le_antisymm (by rw [sbrpWscpIlpObj_tripIndicator inst hconn hDsub,
      sbrpWscpIlpObj_eq_multiModalTripCost_selectedTrips inst hconn hy.1.1 hy.1.2.1]; exact hcD)
      (hopt _ ⟨⟨hy'p.1.1, hy'p.1.2.1, fun s ↦ (hy'p.1.2.2 s).ge⟩, hy'p.2⟩)
  refine ⟨tripIndicator D, hy'p, fun y'' h ↦ heq.trans_le (hopt y''
    ⟨⟨h.1.1, h.1.2.1, fun s ↦ (h.1.2.2 s).ge⟩, h.2⟩), heq, ?_⟩
  rw [sum_busTrips_eq_count inst hconn hy'p.1.1 hy'p.1.2.1,
    sum_busTrips_eq_count inst hconn hy.1.1 hy.1.2.1, selectedTrips_tripIndicator inst hconn hDsub]
  exact_mod_cast hbD

end BinaryIlpRefinement

/-! ### 2. Simple-path arc indicators and route-cost covering bounds -/

section PathArcIndicators

variable {V : Type*}

/-- Binary indicator `1` if `(i, j)` appears as a consecutive pair in `L`, else `0`. -/
noncomputable def pathArcInd (L : List V) (i j : V) : ℝ := by
  classical exact if (i, j) ∈ L.zip L.tail then 1 else 0

lemma pathArcInd_def (L : List V) : pathArcInd L =
    fun i j ↦ (by classical exact if (i, j) ∈ L.zip L.tail then 1 else 0) := by rfl

@[simp, grind =] lemma pathArcInd_apply (L : List V) (i j : V) : pathArcInd L i j =
    (by classical exact if (i, j) ∈ L.zip L.tail then 1 else 0) := by rfl

lemma pathArcInd_nil (i j : V) : pathArcInd ([] : List V) i j = 0 := by
  classical simp [pathArcInd_apply]

lemma pathArcInd_singleton (a i j : V) : pathArcInd [a] i j = 0 := by
  classical simp [pathArcInd_apply]

/-- Every simple-path arc indicator is `{0, 1}`-valued. -/
theorem isBinary_pathArcInd (L : List V) (i j : V) : IsBinary (pathArcInd L i j) := by
  classical rw [pathArcInd_apply]; exact isBinary_ite _

private lemma pathArcInd_cons_cons {a b : V} {r : List V} (hnd : (a :: b :: r).Nodup) (i j : V) :
    pathArcInd (a :: b :: r) i j =
      (by classical exact if i = a ∧ j = b then 1 else 0) + pathArcInd (b :: r) i j := by
  classical
  have ha : a ∉ b :: r := (List.nodup_cons.mp hnd).1
  rw [pathArcInd_apply, pathArcInd_apply]
  change (if (i, j) ∈ (a, b) :: (b :: r).zip r then (1 : ℝ) else 0) = _
  by_cases hab : i = a ∧ j = b
  · rcases hab with ⟨rfl, rfl⟩
    simp [show (i, j) ∉ (j :: r).zip r from fun hm ↦ ha (List.of_mem_zip hm).1]
  · have hne : (i, j) ≠ (a, b) := fun h ↦ hab (Prod.mk.inj h)
    by_cases hm : (i, j) ∈ (b :: r).zip r <;> simp [hab, hne, hm]

/-- Out-degree along a duplicate-free walk `L` inside `S`: `1` on `L.dropLast`, `0` elsewhere. -/
theorem sum_pathArcInd_out {L : List V} {S : Finset V} (hnd : L.Nodup) (hsub : ∀ v ∈ L, v ∈ S)
    (i : V) : ∑ j ∈ S, pathArcInd L i j = (by classical exact if i ∈ L.dropLast then 1 else 0) := by
  classical
  induction L with
  | nil => simp
  | cons a t ih => cases t with
    | nil => simp
    | cons b r =>
      have hnd' := (List.nodup_cons.mp hnd).2
      have ha_drop : a ∉ (b :: r).dropLast :=
        fun h ↦ (List.nodup_cons.mp hnd).1 (List.dropLast_subset _ h)
      simp only [pathArcInd_cons_cons hnd, Finset.sum_add_distrib,
        ih hnd' fun v hv ↦ hsub v (List.mem_cons_of_mem a hv)]
      have ht : ∑ j ∈ S, (if i = a ∧ j = b then (1 : ℝ) else 0) = if i = a then 1 else 0 := by
        by_cases h : i = a <;> simp [h, hsub b (by simp)]
      rw [ht]; change _ = if i ∈ a :: (b :: r).dropLast then 1 else 0
      by_cases hia : i = a
      · subst hia; simp [ha_drop]
      · by_cases hi : i ∈ (b :: r).dropLast <;> simp [hia, hi]

/-- In-degree along a duplicate-free walk `L` inside `S`: `1` on `L.tail`, `0` elsewhere. -/
theorem sum_pathArcInd_in {L : List V} {S : Finset V} (hnd : L.Nodup) (hsub : ∀ v ∈ L, v ∈ S)
    (j : V) : ∑ i ∈ S, pathArcInd L i j = (by classical exact if j ∈ L.tail then 1 else 0) := by
  classical
  induction L with
  | nil => simp
  | cons a t ih => cases t with
    | nil => simp
    | cons b r =>
      have hnd' := (List.nodup_cons.mp hnd).2
      simp only [pathArcInd_cons_cons hnd, Finset.sum_add_distrib,
        ih hnd' fun v hv ↦ hsub v (List.mem_cons_of_mem a hv), List.tail_cons]
      have ht : ∑ i ∈ S, (if i = a ∧ j = b then (1 : ℝ) else 0) = if j = b then 1 else 0 := by
        by_cases h : j = b <;> simp [h, hsub a (by simp)]
      rw [ht]; by_cases hjb : j = b
      · subst hjb; simp [(List.nodup_cons.mp hnd').1]
      · by_cases hj : j ∈ r <;> simp [hjb, hj]

/-- **Subtour elimination (4)** for a duplicate-free walk `L` and nonempty subset `Q`. -/
theorem sum_pathArcInd_subtour {L : List V} (hnd : L.Nodup) {Q : Finset V} (hQ : Q.Nonempty) :
    ∑ i ∈ Q, ∑ j ∈ Q, pathArcInd L i j ≤ (Q.card : ℝ) - 1 := by
  classical
  have hinv : ∀ M : List V, M.Nodup → ∑ i ∈ Q, ∑ j ∈ Q, pathArcInd M i j +
      (if ∃ v ∈ M, v ∈ Q then (1 : ℝ) else 0) ≤ ((Q.filter (· ∈ M)).card : ℝ) := by
    intro M; induction M with
    | nil => intro _; simp
    | cons a t ih => cases t with
      | nil =>
        intro _; simp only [pathArcInd_singleton, Finset.sum_const_zero, zero_add]
        by_cases ha : a ∈ Q
        · have hf : Q.filter (· ∈ [a]) = {a} := by
            ext v; simp only [Finset.mem_filter, List.mem_singleton, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha, h⟩⟩
          rw [hf]; simp [ha]
        · have hf : Q.filter (· ∈ [a]) = ∅ := by
            ext v; simp only [Finset.mem_filter, List.mem_singleton, Finset.notMem_empty, iff_false]
            exact fun ⟨hv, h⟩ ↦ ha (h ▸ hv)
          rw [hf]; simp [ha]
      | cons b r =>
        intro hMnd; have ha := (List.nodup_cons.mp hMnd).1
        have hih := ih (List.nodup_cons.mp hMnd).2
        have hsplit : ∑ i ∈ Q, ∑ j ∈ Q, pathArcInd (a :: b :: r) i j =
            (if a ∈ Q ∧ b ∈ Q then (1 : ℝ) else 0) +
              ∑ i ∈ Q, ∑ j ∈ Q, pathArcInd (b :: r) i j := by
          simp only [pathArcInd_cons_cons hMnd, Finset.sum_add_distrib]; congr 1
          rw [Finset.sum_congr rfl fun i _ ↦ show ∑ j ∈ Q,
              (if i = a ∧ j = b then (1 : ℝ) else 0) = if i = a ∧ b ∈ Q then 1 else 0 from by
                by_cases hia : i = a <;> by_cases hbQ : b ∈ Q <;> simp [hia, hbQ]]
          by_cases haQ : a ∈ Q <;> by_cases hbQ : b ∈ Q <;> simp [haQ, hbQ]
        rw [hsplit]; by_cases haQ : a ∈ Q
        · have hf : Q.filter (· ∈ a :: b :: r) = insert a (Q.filter (· ∈ b :: r)) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]
            exact ⟨by rintro ⟨h, rfl | hv⟩; exacts [.inl rfl, .inr ⟨h, hv⟩],
              by rintro (rfl | ⟨h, hv⟩); exacts [⟨haQ, .inl rfl⟩, ⟨h, .inr hv⟩]⟩
          rw [hf, Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_filter.mp h).2]
          have hex : ∃ v ∈ a :: b :: r, v ∈ Q := ⟨a, List.mem_cons_self .., haQ⟩
          simp only [hex, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          by_cases hbQ : b ∈ Q
          · have hex' : ∃ v ∈ b :: r, v ∈ Q := ⟨b, List.mem_cons_self .., hbQ⟩
            simp only [haQ, hbQ, and_self, ↓reduceIte]
            simp only [hex', ↓reduceIte] at hih; linarith
          · have hnn : (0 : ℝ) ≤ if ∃ v ∈ b :: r, v ∈ Q then 1 else 0 := by
              split_ifs <;> norm_num
            simp only [haQ, hbQ, and_false, ↓reduceIte, zero_add]; linarith
        · have hf : Q.filter (· ∈ a :: b :: r) = Q.filter (· ∈ b :: r) := by
            ext v; simp only [Finset.mem_filter, List.mem_cons]
            exact ⟨by rintro ⟨h, rfl | hv⟩; exacts [absurd h haQ, ⟨h, hv⟩],
              fun ⟨h, hv⟩ ↦ ⟨h, .inr hv⟩⟩
          have hex_iff : (∃ v ∈ a :: b :: r, v ∈ Q) ↔ ∃ v ∈ b :: r, v ∈ Q :=
            ⟨fun ⟨v, hv, hvQ⟩ ↦ (List.mem_cons.mp hv).elim (fun h ↦ absurd (h ▸ hvQ) haQ)
              fun h ↦ ⟨v, h, hvQ⟩,
             fun ⟨v, hv, hvQ⟩ ↦ ⟨v, List.mem_cons_of_mem a hv, hvQ⟩⟩
          rw [hf, if_congr hex_iff rfl rfl]; simp only [haQ, false_and, ↓reduceIte, zero_add]
          exact hih
  have hle : ((Q.filter (· ∈ L)).card : ℝ) ≤ Q.card := by
    exact_mod_cast Finset.card_filter_le Q (· ∈ L)
  by_cases hm : ∃ v ∈ L, v ∈ Q
  · have hi := hinv L hnd; simp only [hm, ↓reduceIte] at hi; linarith
  · push Not at hm
    have h0 : ∑ i ∈ Q, ∑ j ∈ Q, pathArcInd L i j = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [pathArcInd_apply]; split_ifs with h
        · exact absurd hi (hm i (List.of_mem_zip h).1)
        · rfl
    have hq1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ.card_pos
    linarith

private lemma sum_weight_pathArcInd_cons_cons (w : V → V → ℝ) {S : Finset V} {a b : V}
    {r : List V} (hnd : (a :: b :: r).Nodup) (haS : a ∈ S) (hbS : b ∈ S) :
    ∑ i ∈ S, ∑ j ∈ S, w i j * pathArcInd (a :: b :: r) i j =
      w a b + ∑ i ∈ S, ∑ j ∈ S, w i j * pathArcInd (b :: r) i j := by
  classical
  have hstep : ∀ i j, w i j * pathArcInd (a :: b :: r) i j =
      (if i = a ∧ j = b then w a b else 0) + w i j * pathArcInd (b :: r) i j := fun i j ↦ by
    rw [pathArcInd_cons_cons hnd, mul_add]; congr 1
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  simp only [hstep, Finset.sum_add_distrib]; congr 1
  rw [Finset.sum_congr rfl fun i _ ↦ show ∑ j ∈ S, (if i = a ∧ j = b then w a b else 0) =
      if i = a then w a b else 0 from by by_cases hia : i = a <;> simp [hia, hbS]]
  simp [haS]

/-- Weighted arc sum along a duplicate-free open path `u ++ [dest]` equals `openRouteCost`. -/
theorem sum_weight_pathArcInd_append_singleton (w : V → V → ℝ) (dest : V) {S : Finset V}
    {u : List V} (hnd : (u ++ [dest]).Nodup) (hsub : ∀ v ∈ u ++ [dest], v ∈ S) :
    ∑ i ∈ S, ∑ j ∈ S, w i j * pathArcInd (u ++ [dest]) i j = openRouteCost w dest u := by
  induction u with
  | nil => simp
  | cons a t ih => cases t with
    | nil =>
      rw [List.cons_append, List.nil_append,
        sum_weight_pathArcInd_cons_cons w hnd (hsub a (by simp)) (hsub dest (by simp))]; simp
    | cons b r =>
      rw [List.cons_append, List.cons_append, sum_weight_pathArcInd_cons_cons w (by simpa using hnd)
          (hsub a (by simp)) (hsub b (by simp)), ← List.cons_append,
        ih (List.nodup_cons.mp hnd).2 fun v hv ↦ hsub v (List.mem_cons_of_mem a hv),
        openRouteCost_cons_cons]

private lemma sum_weight_pathArcInd_cons_cons_rect (w : V → V → ℝ) {S₁ S₂ : Finset V} {a b : V}
    {r : List V} (hnd : (a :: b :: r).Nodup) (haS : a ∈ S₁) (hbS : b ∈ S₂) :
    ∑ i ∈ S₁, ∑ j ∈ S₂, w i j * pathArcInd (a :: b :: r) i j =
      w a b + ∑ i ∈ S₁, ∑ j ∈ S₂, w i j * pathArcInd (b :: r) i j := by
  classical
  have hstep : ∀ i j, w i j * pathArcInd (a :: b :: r) i j =
      (if i = a ∧ j = b then w a b else 0) + w i j * pathArcInd (b :: r) i j := fun i j ↦ by
    rw [pathArcInd_cons_cons hnd, mul_add]; congr 1
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  simp only [hstep, Finset.sum_add_distrib]; congr 1
  rw [Finset.sum_congr rfl fun i _ ↦ show ∑ j ∈ S₂, (if i = a ∧ j = b then w a b else 0) =
      if i = a then w a b else 0 from by by_cases hia : i = a <;> simp [hia, hbS]]
  simp [haS]

/-- Weighted arc sum over `S₁ × S₂` along a duplicate-free open path `u ++ [dest]` (with
`u ⊆ S₁` and `u ++ [dest] ⊆ S₂`) equals `openRouteCost`. -/
theorem sum_weight_pathArcInd_append_singleton_rect (w : V → V → ℝ) (dest : V)
    {S₁ S₂ : Finset V} {u : List V} (hnd : (u ++ [dest]).Nodup)
    (hsub₁ : ∀ v ∈ u, v ∈ S₁) (hsub₂ : ∀ v ∈ u ++ [dest], v ∈ S₂) :
    ∑ i ∈ S₁, ∑ j ∈ S₂, w i j * pathArcInd (u ++ [dest]) i j = openRouteCost w dest u := by
  induction u with
  | nil => simp
  | cons a t ih => cases t with
    | nil =>
      rw [List.cons_append, List.nil_append,
        sum_weight_pathArcInd_cons_cons_rect w hnd (hsub₁ a (by simp)) (hsub₂ dest (by simp))]
      simp
    | cons b r =>
      rw [List.cons_append, List.cons_append,
        sum_weight_pathArcInd_cons_cons_rect w (by simpa using hnd)
          (hsub₁ a (by simp)) (hsub₂ b (by simp)),
        ← List.cons_append,
        ih (List.nodup_cons.mp hnd).2 (fun v hv ↦ hsub₁ v (List.mem_cons_of_mem a hv))
          (fun v hv ↦ hsub₂ v (List.mem_cons_of_mem a hv)),
        openRouteCost_cons_cons]

/-- Weighted arc sum on `S` along `depot :: (u ++ [dest])` equals depot leg + `openRouteCost`. -/
theorem sum_weight_pathArcInd_depot (w : V → V → ℝ) (depot dest : V) {S : Finset V}
    {u : List V} (hu : u ≠ []) (hnd : (depot :: (u ++ [dest])).Nodup)
    (hsub : ∀ v ∈ depot :: (u ++ [dest]), v ∈ S) :
    ∑ i ∈ S, ∑ j ∈ S, w i j * pathArcInd (depot :: (u ++ [dest])) i j =
      w depot (u.head hu) + openRouteCost w dest u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a r =>
    rw [List.cons_append, sum_weight_pathArcInd_cons_cons w (by simpa using hnd)
        (hsub depot (by simp)) (hsub a (by simp)), ← List.cons_append,
      sum_weight_pathArcInd_append_singleton w dest (List.nodup_cons.mp hnd).2
        fun v hv ↦ hsub v (List.mem_cons_of_mem depot hv), List.head_cons]

/-- Weighted arc sum excluding `depot` along `depot :: (u ++ [dest])` equals `openRouteCost`. -/
theorem sum_weight_pathArcInd_sdiff_depot [DecidableEq V] (w : V → V → ℝ) (depot dest : V)
    {S : Finset V} {u : List V} (hnd : (depot :: (u ++ [dest])).Nodup)
    (hsub : ∀ v ∈ u ++ [dest], v ∈ S) :
    ∑ i ∈ S \ {depot}, ∑ j ∈ S \ {depot}, w i j * pathArcInd (depot :: (u ++ [dest])) i j =
      openRouteCost w dest u := by
  classical
  have h0_not := (List.nodup_cons.mp hnd).1
  have hsub' : ∀ v ∈ u ++ [dest], v ∈ S \ {depot} := fun v hv ↦
    Finset.mem_sdiff.mpr ⟨hsub v hv, Finset.notMem_singleton.mpr fun h ↦ h0_not (h ▸ hv)⟩
  rw [← sum_weight_pathArcInd_append_singleton w dest (List.nodup_cons.mp hnd).2 hsub']
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hi0 : i ≠ depot := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi).2
  cases u with
  | nil =>
    rw [List.nil_append, pathArcInd_cons_cons hnd, pathArcInd_singleton, add_zero]; simp [hi0]
  | cons a r => rw [List.cons_append, pathArcInd_cons_cons (by simpa using hnd)]; simp [hi0]

/-- Weighted arc sum over `(S \ {depot, dest}) × (S \ {depot})` along `depot :: (u ++ [dest])`
equals `openRouteCost`, matching the Section 3 eq. (5) summation domain (`main.tex:424`). -/
theorem sum_weight_pathArcInd_sdiff_depot_dest [DecidableEq V] (w : V → V → ℝ) (depot dest : V)
    {S : Finset V} {u : List V} (hnd : (depot :: (u ++ [dest])).Nodup)
    (hsub : ∀ v ∈ u ++ [dest], v ∈ S) :
    ∑ i ∈ S \ {depot, dest}, ∑ j ∈ S \ {depot},
      w i j * pathArcInd (depot :: (u ++ [dest])) i j =
      openRouteCost w dest u := by
  classical
  have h0_not := (List.nodup_cons.mp hnd).1
  have hnd_us := (List.nodup_cons.mp hnd).2
  have hd_not : dest ∉ u := fun h ↦
    (List.nodup_append.mp hnd_us).2.2 dest h dest (List.mem_singleton_self _) rfl
  have hsub₁ : ∀ v ∈ u, v ∈ S \ {depot, dest} := fun v hv ↦
    Finset.mem_sdiff.mpr ⟨hsub v (List.mem_append_left _ hv), by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ h0_not (List.mem_append_left _ (h ▸ hv)), fun h ↦ hd_not (h ▸ hv)⟩⟩
  have hsub₂ : ∀ v ∈ u ++ [dest], v ∈ S \ {depot} := fun v hv ↦
    Finset.mem_sdiff.mpr ⟨hsub v hv, Finset.notMem_singleton.mpr fun h ↦ h0_not (h ▸ hv)⟩
  rw [← sum_weight_pathArcInd_append_singleton_rect w dest hnd_us hsub₁ hsub₂]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hi0 : i ≠ depot := fun h ↦ (Finset.mem_sdiff.mp hi).2 (by simp [h])
  cases u with
  | nil =>
    rw [List.nil_append, pathArcInd_cons_cons hnd, pathArcInd_singleton, add_zero]; simp [hi0]
  | cons a r => rw [List.cons_append, pathArcInd_cons_cons (by simpa using hnd)]; simp [hi0]

/-- Keep only the first (leftmost) occurrence of each vertex in a list `l`. -/
def dedupLeft [DecidableEq V] : List V → List V
  | [] => []
  | a :: l => a :: (dedupLeft l).filter (· ≠ a)

@[simp] lemma dedupLeft_nil [DecidableEq V] : dedupLeft ([] : List V) = [] := by rfl

@[simp] lemma dedupLeft_cons [DecidableEq V] (a : V) (l : List V) :
    dedupLeft (a :: l) = a :: (dedupLeft l).filter (· ≠ a) := by rfl

/-- `dedupLeft l` has no duplicate vertices. -/
theorem dedupLeft_nodup [DecidableEq V] : ∀ l : List V, (dedupLeft l).Nodup
  | [] => .nil
  | a :: l => List.nodup_cons.mpr ⟨by simp, (dedupLeft_nodup l).filter _⟩

/-- `dedupLeft l` is a sublist of `l`. -/
theorem dedupLeft_sublist [DecidableEq V] : ∀ l : List V, (dedupLeft l).Sublist l
  | [] => .slnil
  | a :: l => ((List.filter_sublist).trans (dedupLeft_sublist l)).cons_cons a

/-- Membership in `dedupLeft l` coincides with membership in `l`. -/
@[simp, grind =] theorem mem_dedupLeft [DecidableEq V] :
    ∀ (l : List V) (x : V), x ∈ dedupLeft l ↔ x ∈ l
  | [], _ => Iff.rfl
  | a :: l, x => by
    simp only [dedupLeft_cons, List.mem_cons, List.mem_filter, ne_eq, mem_dedupLeft l x]
    by_cases h : x = a <;> simp [h]

private lemma fst_mem_dropLast_zip {L : List V} {i j : V} (h : (i, j) ∈ L.zip L.tail) :
    i ∈ L.dropLast := by
  induction L with
  | nil => simp at h
  | cons a t ih => cases t with
    | nil => simp at h
    | cons b r =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      change i ∈ a :: (b :: r).dropLast
      rcases h with ⟨rfl, rfl⟩ | h'; exacts [List.mem_cons_self .., List.mem_cons_of_mem a (ih h')]

/-- Dropping the final destination vertex from `depot :: (u ++ [dest])` yields `depot :: u`. -/
theorem dropLast_cons_append_singleton {depot dest : V} {u : List V} :
    (depot :: (u ++ [dest])).dropLast = depot :: u := by
  induction u generalizing depot with
  | nil => rfl
  | cons a r ih => change depot :: (a :: (r ++ [dest])).dropLast = depot :: a :: r; rw [ih]

/-- Boundary arcs vanish along a duplicate-free depot-to-school path `depot :: (u ++ [dest])`:
no arc enters `depot`, no arc leaves `dest`, and no direct arc connects `depot` to `dest`. -/
theorem pathArcInd_depot_boundary {depot dest : V} {u : List V}
    (hu : u ≠ []) (hnd : (depot :: (u ++ [dest])).Nodup) :
    (∀ i, pathArcInd (depot :: (u ++ [dest])) i depot = 0) ∧
    (∀ j, pathArcInd (depot :: (u ++ [dest])) dest j = 0) ∧
    pathArcInd (depot :: (u ++ [dest])) depot dest = 0 := by
  classical
  have h0_not := (List.nodup_cons.mp hnd).1
  have hd_not : dest ∉ u := fun h ↦ (List.nodup_append.mp
    (List.nodup_cons.mp hnd).2).2.2 dest h dest (List.mem_singleton_self _) rfl
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [pathArcInd_apply]; simp [show (i, depot) ∉ (depot :: (u ++ [dest])).zip (u ++ [dest])
      from fun hm ↦ h0_not (List.of_mem_zip hm).2]
  · rw [pathArcInd_apply]; simp [show (dest, j) ∉ (depot :: (u ++ [dest])).zip (u ++ [dest])
      from fun hm ↦ by
        have hdl := fst_mem_dropLast_zip (L := depot :: (u ++ [dest])) hm
        rw [dropLast_cons_append_singleton] at hdl
        rcases List.mem_cons.mp hdl with h0d | hdu; exacts [h0_not (by simp [h0d]), hd_not hdu]]
  · cases u with
    | nil => exact absurd rfl hu
    | cons a r =>
      rw [List.cons_append, pathArcInd_cons_cons (by simpa using hnd), pathArcInd_apply]
      have h0 : (depot, dest) ∉ (a :: (r ++ [dest])).zip (r ++ [dest]) :=
        fun hm ↦ (by simpa using h0_not : depot ∉ a :: (r ++ [dest])) (List.of_mem_zip hm).1
      simp [h0, show dest ≠ a from fun h ↦ hd_not (by simp [h])]

/-- Any vertex list `u` covering all student locations `loc '' P` upper-bounds `minOpenRouteCost`
for `P` under nonnegativity, triangle inequality, and zero self-cost. -/
theorem openRouteCost_map_le_of_subset {β : Type*}
    {w : V → V → ℝ} (hw0 : ∀ i j, 0 ≤ w i j) (hwt : ∀ i m j, w i j ≤ w i m + w m j)
    (hw_self : ∀ i, w i i = 0) (loc : β → V) (dest : V)
    {P : Finset β} {u : List V} (hsub : ∀ s ∈ P, loc s ∈ u) :
    minOpenRouteCost w loc dest P ≤ openRouteCost w dest u := by
  classical
  let u' := dedupLeft u; let bucket : V → List β := fun v ↦ (P.filter fun s ↦ loc s = v).toList
  let l : List β := u'.flatMap bucket
  have hl_perm : List.Perm l P.toList := perm_toList_iff.mpr
    ⟨List.nodup_flatMap.mpr ⟨fun _ _ ↦ Finset.nodup_toList _, (dedupLeft_nodup u).imp_of_mem
      fun _ _ hne _ hs₁ hs₂ ↦ hne ((Finset.mem_filter.mp (Finset.mem_toList.mp hs₁)).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_toList.mp hs₂)).2)⟩,
     fun s ↦ by
       simp only [l, List.mem_flatMap, bucket, Finset.mem_toList, Finset.mem_filter]
       exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨loc s, (mem_dedupLeft u _).mpr (hsub s h), h, rfl⟩⟩⟩
  have hrep : ∀ (v : V) (xs tail : List V), xs ≠ [] → (∀ x ∈ xs, x = v) →
      openRouteCost w dest (xs ++ tail) = openRouteCost w dest (v :: tail) ∧
      ∀ a, openRouteCost w dest (a :: (xs ++ tail)) = openRouteCost w dest (a :: v :: tail) := by
    intro v xs tail hne hall; induction xs with
    | nil => exact absurd rfl hne
    | cons x rest ih =>
      obtain rfl := hall x (List.mem_cons_self ..); cases rest with
      | nil => exact ⟨rfl, fun _ ↦ rfl⟩
      | cons y _ =>
        obtain rfl := hall y (by simp)
        obtain ⟨ih1, _⟩ := ih (by simp) fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)
        exact ⟨by rw [List.cons_append, List.cons_append, openRouteCost_cons_cons, hw_self,
            zero_add, ← List.cons_append, ih1],
          fun a ↦ by rw [List.cons_append, List.cons_append, openRouteCost_cons_cons,
            openRouteCost_cons_cons, hw_self, zero_add, ← List.cons_append, ih1,
            openRouteCost_cons_cons]⟩
  have hcollapse : ∀ L : List V, ∃ t : List V, t.Sublist L ∧
      openRouteCost w dest (L.flatMap fun v ↦ (bucket v).map loc) = openRouteCost w dest t ∧
      ∀ a, openRouteCost w dest (a :: (L.flatMap fun v ↦ (bucket v).map loc)) =
        openRouteCost w dest (a :: t) := by
    intro L; induction L with
    | nil => exact ⟨[], .slnil, rfl, fun _ ↦ rfl⟩
    | cons v r ih =>
      obtain ⟨t, htsub, hteq, hta⟩ := ih; cases hbv : (bucket v).map loc with
      | nil => exact ⟨t, htsub.cons v, by simp [hbv, hteq], fun a ↦ by simp [hbv, hta a]⟩
      | cons x xs =>
        have hall : ∀ y ∈ x :: xs, y = v := fun y hy ↦ by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hbv ▸ hy)
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hs)).2
        obtain ⟨hr1, hr2⟩ := hrep v (x :: xs) (r.flatMap fun v ↦ (bucket v).map loc) (by simp) hall
        exact ⟨v :: t, htsub.cons_cons v, by simp only [List.flatMap_cons, hbv]; rw [hr1, hta v],
          fun a ↦ by simp only [List.flatMap_cons, hbv]; rw [hr2 a, openRouteCost_cons_cons,
            openRouteCost_cons_cons, hta v]⟩
  obtain ⟨t, htsub, hteq, _⟩ := hcollapse u'
  calc minOpenRouteCost w loc dest P ≤ openRouteCost w dest (l.map loc) :=
        minOpenRouteCost_le_openRouteCost w loc dest hl_perm
    _ = openRouteCost w dest t := by simp only [l, List.map_flatMap, hteq]
    _ ≤ openRouteCost w dest u' := openRouteCost_sublist_le hw0 hwt dest htsub
    _ ≤ openRouteCost w dest u := openRouteCost_sublist_le hw0 hwt dest (dedupLeft_sublist u)

end PathArcIndicators

/-! ### 3. Bus-trip subset projection -/

section BusTripSubsets

variable {Student AltMode : Type*}

/-- Bus-trip student subsets appearing in a multi-modal trip collection `D`. -/
noncomputable def busTripSubsets (D : Finset (SbrpTrip Student AltMode)) :
    Finset (Finset Student) := by
  classical
  exact D.filterMap (fun τ ↦ match τ with | .bus P => some P | .alt _ _ => none)
    (fun τ₁ τ₂ _ _ _ ↦ by cases τ₁ <;> cases τ₂ <;> simp_all)

@[simp, grind =] lemma mem_busTripSubsets {D : Finset (SbrpTrip Student AltMode)}
    {P : Finset Student} : P ∈ busTripSubsets D ↔ SbrpTrip.bus P ∈ D := by
  classical
  change P ∈ D.filterMap (fun τ ↦ match τ with | .bus P => some P | .alt _ _ => none) _ ↔ _
  rw [Finset.mem_filterMap]
  exact ⟨by rintro ⟨τ, hτ, hP⟩; cases τ <;> simp_all, fun h ↦ ⟨.bus P, h, rfl⟩⟩

/-- The cardinality of `busTripSubsets D` equals `busTripCount D`. -/
lemma card_busTripSubsets (D : Finset (SbrpTrip Student AltMode)) :
    (busTripSubsets D).card = busTripCount D := by
  classical
  rw [busTripCount_apply, ← Finset.card_image_of_injective
    (f := (SbrpTrip.bus : Finset Student → SbrpTrip Student AltMode))
    (busTripSubsets D) fun _ _ h ↦ SbrpTrip.bus.inj h]
  congr 1; ext τ; cases τ <;> simp

end BusTripSubsets

end Papers.arxiv_2009_13468
