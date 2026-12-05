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

public import Papers.arxiv_2009_13468.Shareability
public import PaperLib.Optimization.Combinatorial.WeightedSetCover

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4.2: Weighted Set Cover Reduction of the Multi-Modal SSRP

Formalization of Section 4.2 (`main.tex`, `arXiv:2009.13468v2`, lines 578–678):
trip costs and bus-trip counts; Claim 1 downward closure and monotonicity on `feasibleBusTrips`
and `effectiveTripFamily`/`effectiveTripCost`; Claim 2 WSCP–WSPP equivalence via
`WeightedSetCover`; Corollary 1 unconstrained, restricted, and fleet-capped reductions,
fleet-preserving uncrossing, and verbatim binary ILP (18)–(20) bijections; plus Note 3a,
Note 3b (`29 < 316`), and the joint intended-domain witness on `sampleSbrpInstance` (`112`).

## Main declarations

- `busTripCost`, `altTripCost`, `tripCost`, `multiModalTripCost`, `optTripCost`, `busTripCount`.
- `isNonemptyDownwardClosed_feasibleBusTrips`, `isSetCostMonotone_busTripCost`,
  `isNonemptyDownwardClosed_effectiveTripFamily`, `isSetCostMonotone_effectiveTripCost`.
- `wspp_optVal_eq_wscp_optVal`, `wscp_binaryIlp_solves_wspp`,
  `wscp_optimal_binaryIlp_isPartition_of_strictMono`.
- `IsMultiModalCover`, `IsMultiModalPartition`, `IsFleetCappedMultiModalCover`,
  `IsFleetCappedMultiModalPartition`, `exists_isMultiModalPartition_le_of_cover`,
  `optMultiModalPartitionCost_eq_optMultiModalCoverCost`,
  `optFleetCappedPartitionCost_eq_optFleetCappedCoverCost`,
  `optFleetCappedCoverCost_eq_optMultiModalCoverCost_of_card_le`.
- `IsSbrpWscpIlpFeasible`, `IsSbrpWsppIlpFeasible`, `IsFleetCappedSbrpWscpIlpFeasible`,
  `IsFleetCappedSbrpWsppIlpFeasible`, `isSbrpWscpIlpFeasible_tripIndicator_iff`,
  `isSbrpWsppIlpFeasible_tripIndicator_iff`.
- `yJunctionRoadNetwork`, `yJunctionSbrpInstance`,
  `exists_optimal_sbrpCover_not_partition_of_weakMono`, `sampleSbrpFleetCapInstance`,
  `exists_corollary1_violates_fleet_cap`, `sampleSbrpInstance_setCoverReduction_witness`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 4.2, Definition 1,
  Claim 1, Claim 2, Corollary 1, eqs. (14)–(20), lines 578–678).

## Formalization notes

- **Note 3a (`main.tex:634–652`, Claim 2 proof strictness)**: Under weak monotonicity, an
  optimal WSCP cover need not be pairwise disjoint even when all cost coefficients and road-network
  distances are strictly positive (`exists_optimal_sbrpCover_not_partition_of_weakMono`).
- **Note 3b (`main.tex:656–667`, Corollary 1 fleet cap)**: Omitting the fleet limit
  `∑ y_{τ_b} ≤ |B|` from ILP (18)–(20) yields a strictly smaller infeasible optimum
  (`exists_corollary1_violates_fleet_cap`, `29 < 316`), repaired by fleet-preserving uncrossing.
-/

@[expose] public section

namespace Papers.arxiv_2009_13468

open Optimization

section TripCosts

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)

/-- Total cost of a school-bus trip serving student subset `P`. -/
noncomputable def busTripCost (P : Finset Student) : ℝ :=
  inst.busFixedCost + inst.busPerMileCost * busTripDist inst hconn P
lemma busTripCost_def : busTripCost inst hconn =
    fun P ↦ inst.busFixedCost + inst.busPerMileCost * busTripDist inst hconn P := rfl
@[simp, grind =] lemma busTripCost_apply (P : Finset Student) : busTripCost inst hconn P =
    inst.busFixedCost + inst.busPerMileCost * busTripDist inst hconn P := rfl
theorem busTripCost_mono (hper : 0 ≤ inst.busPerMileCost) {Q P : Finset Student} (hQP : Q ⊆ P) :
    busTripCost inst hconn Q ≤ busTripCost inst hconn P :=
  add_le_add_right (mul_le_mul_of_nonneg_left (busTripDist_mono inst hconn hQP) hper) _
theorem busTripCost_nonneg (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (P : Finset Student) : 0 ≤ busTripCost inst hconn P :=
  add_nonneg hfix (mul_nonneg hper (busTripDist_nonneg inst hconn P))

/-- Total cost of a direct alternate-mode trip for student `s` using mode `a`. -/
noncomputable def altTripCost (s : Student) (a : AltMode) : ℝ :=
  inst.altPerMileCost a * altTripDist inst hconn s
lemma altTripCost_def : altTripCost inst hconn =
    fun s a ↦ inst.altPerMileCost a * altTripDist inst hconn s := rfl
@[simp, grind =] lemma altTripCost_apply (s : Student) (a : AltMode) :
    altTripCost inst hconn s a = inst.altPerMileCost a * altTripDist inst hconn s := rfl
theorem altTripCost_nonneg {a : AltMode} (halt : 0 ≤ inst.altPerMileCost a) (s : Student) :
    0 ≤ altTripCost inst hconn s a := mul_nonneg halt (altTripDist_nonneg inst hconn s)

/-- Total cost of any multi-modal trip configuration `τ : SbrpTrip Student AltMode`. -/
noncomputable def tripCost : SbrpTrip Student AltMode → ℝ
  | .bus P => busTripCost inst hconn P | .alt s a => altTripCost inst hconn s a
lemma tripCost_def : tripCost inst hconn = fun τ ↦ match τ with
    | .bus P => busTripCost inst hconn P | .alt s a => altTripCost inst hconn s a := rfl
@[simp, grind =] lemma tripCost_bus (P : Finset Student) :
    tripCost inst hconn (.bus P) = busTripCost inst hconn P := rfl
@[simp, grind =] lemma tripCost_alt (s : Student) (a : AltMode) :
    tripCost inst hconn (.alt s a) = altTripCost inst hconn s a := rfl
theorem tripCost_nonneg (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a) (τ : SbrpTrip Student AltMode) :
    0 ≤ tripCost inst hconn τ := by
  cases τ <;> [exact busTripCost_nonneg inst hconn hfix hper _;
    exact altTripCost_nonneg inst hconn (halt _) _]

/-- Total additive cost `∑ τ ∈ 𝒞, tripCost inst hconn τ` of a finite trip collection `𝒞`. -/
noncomputable def multiModalTripCost (𝒞 : Finset (SbrpTrip Student AltMode)) : ℝ :=
  ∑ τ ∈ 𝒞, tripCost inst hconn τ
lemma multiModalTripCost_def :
    multiModalTripCost inst hconn = fun 𝒞 ↦ ∑ τ ∈ 𝒞, tripCost inst hconn τ := rfl
@[simp, grind =] lemma multiModalTripCost_apply (𝒞 : Finset (SbrpTrip Student AltMode)) :
    multiModalTripCost inst hconn 𝒞 = ∑ τ ∈ 𝒞, tripCost inst hconn τ := rfl
theorem multiModalTripCost_nonneg (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a) (𝒞 : Finset (SbrpTrip Student AltMode)) :
    0 ≤ multiModalTripCost inst hconn 𝒞 :=
  Finset.sum_nonneg fun τ _ ↦ tripCost_nonneg inst hconn hfix hper halt τ

/-- Extended optimal trip cost in `WithTop ℝ` over subfamilies of `U` satisfying `P`. -/
noncomputable def optTripCost (U : Finset (SbrpTrip Student AltMode))
    (P : Finset (SbrpTrip Student AltMode) → Prop) : WithTop ℝ := by
  classical exact (U.powerset.filter P).inf fun 𝒞 ↦ (multiModalTripCost inst hconn 𝒞 : WithTop ℝ)
theorem optTripCost_le {U 𝒞 : Finset (SbrpTrip Student AltMode)}
    {P : Finset (SbrpTrip Student AltMode) → Prop} (hsub : 𝒞 ⊆ U) (hP : P 𝒞) :
    optTripCost inst hconn U P ≤ (multiModalTripCost inst hconn 𝒞 : WithTop ℝ) := by
  classical exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hP⟩)
theorem le_optTripCost_iff {U : Finset (SbrpTrip Student AltMode)}
    {P : Finset (SbrpTrip Student AltMode) → Prop} (himp : ∀ 𝒞, P 𝒞 → 𝒞 ⊆ U) (a : WithTop ℝ) :
    a ≤ optTripCost inst hconn U P ↔
      ∀ 𝒞, P 𝒞 → a ≤ (multiModalTripCost inst hconn 𝒞 : WithTop ℝ) := by
  classical rw [optTripCost, Finset.le_inf_iff]; simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h 𝒞 hP ↦ h 𝒞 ⟨himp 𝒞 hP, hP⟩, fun h 𝒞 ⟨_, hP⟩ ↦ h 𝒞 hP⟩

end TripCosts

section BusTripCount

variable {Student AltMode : Type*}

/-- Number of school-bus trips in a finite collection `𝒞` of multi-modal trips. -/
def busTripCount (𝒞 : Finset (SbrpTrip Student AltMode)) : ℕ :=
  (𝒞.filter fun τ ↦ (match τ with | .bus _ => true | .alt _ _ => false) = true).card
lemma busTripCount_def : (busTripCount (Student := Student) (AltMode := AltMode)) = fun 𝒞 ↦
    (𝒞.filter fun τ ↦ (match τ with | .bus _ => true | .alt _ _ => false) = true).card := rfl
@[simp, grind =] lemma busTripCount_apply (𝒞 : Finset (SbrpTrip Student AltMode)) :
    busTripCount 𝒞 =
      (𝒞.filter fun τ ↦ (match τ with | .bus _ => true | .alt _ _ => false) = true).card := rfl
theorem busTripCount_le_card (𝒞 : Finset (SbrpTrip Student AltMode)) : busTripCount 𝒞 ≤ 𝒞.card :=
  Finset.card_filter_le _ _
theorem busTripCount_mono {𝒞₁ 𝒞₂ : Finset (SbrpTrip Student AltMode)} (h : 𝒞₁ ⊆ 𝒞₂) :
    busTripCount 𝒞₁ ≤ busTripCount 𝒞₂ := Finset.card_le_card (Finset.filter_subset_filter _ h)

private lemma busTripCount_insert_bus_erase_bus_le [DecidableEq Student] [DecidableEq AltMode]
    (𝒞 : Finset (SbrpTrip Student AltMode)) {P P' : Finset Student} (hP : SbrpTrip.bus P ∈ 𝒞) :
    busTripCount (insert (SbrpTrip.bus P') (𝒞.erase (.bus P))) ≤ busTripCount 𝒞 := by
  let p : SbrpTrip Student AltMode → Prop :=
    fun τ ↦ (match τ with | .bus _ => true | .alt _ _ => false) = true
  have hfilt : (insert (SbrpTrip.bus P') (𝒞.erase (.bus P))).filter p =
      insert (SbrpTrip.bus P') ((𝒞.filter p).erase (.bus P)) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨by rintro ⟨rfl | ⟨h, h'⟩, hp⟩; exacts [Or.inl rfl, Or.inr ⟨h, h', hp⟩],
      by rintro (rfl | ⟨h, h', hp⟩); exacts [⟨Or.inl rfl, rfl⟩, ⟨Or.inr ⟨h, h'⟩, hp⟩]⟩
  change (_ : Finset _).card ≤ (𝒞.filter p).card; rw [hfilt]
  exact (Finset.card_insert_le _ _).trans_eq
    (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hP, rfl⟩))

private lemma sum_insert_le {α β : Type*} [DecidableEq α] [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {f : α → β} {a : α} {s : Finset α} (ha : 0 ≤ f a) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; exact le_add_of_nonneg_left ha
  · rw [Finset.sum_insert h]

private lemma eq_singleton_of_nonempty_subset {α : Type*} {B : Finset α} {s : α}
    (hB : B.Nonempty) (hsub : B ⊆ {s}) : B = {s} :=
  let ⟨_, hx⟩ := hB; Finset.Subset.antisymm hsub
    (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hsub hx) ▸ hx))

end BusTripCount

/-! ### Claim 1, Claim 2, and Corollary 1 multi-modal reduction -/

section ClaimsAndReduction

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable [Fintype Student] (inst : SbrpInstance V Student Bus AltMode)
  (hconn : Quiver.IsStronglyConnected V)

/-- Feasible school-bus trips form a nonempty downward-closed family. -/
theorem isNonemptyDownwardClosed_feasibleBusTrips :
    IsNonemptyDownwardClosed (feasibleBusTrips inst hconn) := fun _ _ hA hB hBA ↦
  (mem_feasibleBusTrips inst hconn).mpr (((mem_feasibleBusTrips inst hconn).mp hA).mono hB hBA)

/-- Under nonnegative per-mile bus cost, `busTripCost` is set-monotone on `feasibleBusTrips`. -/
theorem isSetCostMonotone_busTripCost (hper : 0 ≤ inst.busPerMileCost) :
    IsSetCostMonotone (busTripCost inst hconn) (feasibleBusTrips inst hconn) :=
  fun _ _ _ _ hBA ↦ busTripCost_mono inst hconn hper hBA

/-- Optimal-value equality between WSPP and WSCP on a nonempty downward-closed family. -/
theorem wspp_optVal_eq_wscp_optVal {α K : Type*}
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] {ℋ : Finset (Finset α)} (V : Finset α)
    {c : Finset α → K} (hdown : IsNonemptyDownwardClosed ℋ) (hc_mono : IsSetCostMonotone c ℋ)
    (hc_nonneg : ∀ Q ∈ ℋ, 0 ≤ c Q) : optSetPartitionCost ℋ V c = optSetCoverCost ℋ V c :=
  optSetPartitionCost_eq_optSetCoverCost_of_monotone V hdown hc_mono hc_nonneg

/-- Any optimal WSCP binary ILP vector refines to an optimal WSPP binary ILP vector of equal cost
and at most as many selected sets, yielding an optimal weighted set partition. -/
theorem wscp_binaryIlp_solves_wspp {α : Type*} [DecidableEq α] {ℋ : Finset (Finset α)}
    {V : Finset α} {c x : Finset α → ℝ} (hdown : IsNonemptyDownwardClosed ℋ)
    (hc_mono : IsSetCostMonotone c ℋ) (hc_nonneg : ∀ Q ∈ ℋ, 0 ≤ c Q)
    (hsub : ∀ S ∈ ℋ, S ⊆ V ∧ S.Nonempty) (hx : IsBinaryCoverVector ℋ V x)
    (hopt : ∀ x', IsBinaryCoverVector ℋ V x' → binaryCoverCost ℋ c x ≤ binaryCoverCost ℋ c x') :
    ∃ y : Finset α → ℝ, IsBinaryPartitionVector ℋ V y ∧
      (∀ y', IsBinaryPartitionVector ℋ V y' → binaryCoverCost ℋ c y ≤ binaryCoverCost ℋ c y') ∧
      IsOptimalSetPartition ℋ V c (selectedSubfamily ℋ y) ∧
      binaryCoverCost ℋ c y = binaryCoverCost ℋ c x ∧
      (selectedSubfamily ℋ y).card ≤ (selectedSubfamily ℋ x).card := by
  obtain ⟨P, hP, hcP, hcardP⟩ := exists_isWeightedSetPartition_cost_le_of_cover
    hdown hc_mono hc_nonneg hx.isFamilyCover_selectedSubfamily
  let y := subfamilyIndicator P; have hy := isBinaryPartitionVector_of_isWeightedSetPartition hP
  have hce := le_antisymm (by rw [binaryCoverCost_subfamilyIndicator c hP.subset,
    ← hx.setCoverCost_selectedSubfamily c]; exact hcP) (hopt y hy.isBinaryCoverVector)
  have hopt' : ∀ y', IsBinaryPartitionVector ℋ V y' →
      binaryCoverCost ℋ c y ≤ binaryCoverCost ℋ c y' :=
    fun y' hy' ↦ hce.trans_le (hopt y' hy'.isBinaryCoverVector)
  exact ⟨y, hy, hopt', isOptimalSetPartition_selectedSubfamily_of_binary hsub hy hopt', hce,
    by rw [selectedSubfamily_subfamilyIndicator hP.subset]; exact hcardP⟩

/-- Under strict set-cost monotonicity and positivity, every optimal WSCP binary ILP vector is
already an optimal WSPP binary ILP vector. -/
theorem wscp_optimal_binaryIlp_isPartition_of_strictMono {α : Type*} [DecidableEq α]
    {ℋ : Finset (Finset α)} {V : Finset α} {c x : Finset α → ℝ}
    (hdown : IsNonemptyDownwardClosed ℋ) (hc_strict : IsStrictSetCostMonotone c ℋ)
    (hc_pos : ∀ Q ∈ ℋ, 0 < c Q) (hx : IsBinaryCoverVector ℋ V x)
    (hopt : ∀ x', IsBinaryCoverVector ℋ V x' → binaryCoverCost ℋ c x ≤ binaryCoverCost ℋ c x') :
    IsBinaryPartitionVector ℋ V x ∧
      (∀ y', IsBinaryPartitionVector ℋ V y' → binaryCoverCost ℋ c x ≤ binaryCoverCost ℋ c y') ∧
      IsOptimalSetPartition ℋ V c (selectedSubfamily ℋ x) := by
  obtain ⟨hpart, hoptP⟩ := (isOptimalSetCover_selectedSubfamily_of_binary hx hopt)
    |>.isWeightedSetPartition_of_strictMono hdown hc_strict hc_pos
  exact ⟨subfamilyIndicator_selectedSubfamily hx.1 hx.2.1 ▸
      isBinaryPartitionVector_of_isWeightedSetPartition hpart,
    fun y' hy' ↦ hopt y' hy'.isBinaryCoverVector, hoptP⟩

variable [Fintype AltMode]

/-- Effective student-subset family `{S(τ) | τ ∈ feasibleTrips}` induced by feasible trips. -/
noncomputable def effectiveTripFamily : Finset (Finset Student) := by
  classical exact (feasibleTrips inst hconn).image SbrpTrip.studentsSet
lemma effectiveTripFamily_def : effectiveTripFamily inst hconn =
    (by classical exact (feasibleTrips inst hconn).image SbrpTrip.studentsSet) := rfl
@[simp, grind =] theorem mem_effectiveTripFamily {P : Finset Student} :
    P ∈ effectiveTripFamily inst hconn ↔ ∃ τ ∈ feasibleTrips inst hconn, τ.studentsSet = P := by
  classical rw [effectiveTripFamily_def, Finset.mem_image]

/-- Minimum cost among feasible multi-modal trips serving student subset `P` (`0` if empty). -/
noncomputable def effectiveTripCost (P : Finset Student) : ℝ := by
  classical exact if h : ((feasibleTrips inst hconn).filter (·.studentsSet = P)).Nonempty
    then ((feasibleTrips inst hconn).filter (·.studentsSet = P)).inf' h (tripCost inst hconn)
    else 0
lemma effectiveTripCost_def (P : Finset Student) : effectiveTripCost inst hconn P = (by
    classical exact if h : ((feasibleTrips inst hconn).filter (·.studentsSet = P)).Nonempty
      then ((feasibleTrips inst hconn).filter (·.studentsSet = P)).inf' h (tripCost inst hconn)
      else 0) := rfl
theorem effectiveTripCost_le_tripCost {τ : SbrpTrip Student AltMode}
    (hτ : τ ∈ feasibleTrips inst hconn) {P : Finset Student} (hP : τ.studentsSet = P) :
    effectiveTripCost inst hconn P ≤ tripCost inst hconn τ := by
  classical
  have hm : τ ∈ (feasibleTrips inst hconn).filter (·.studentsSet = P) :=
    Finset.mem_filter.mpr ⟨hτ, hP⟩
  rw [effectiveTripCost_def, dite_eq_left_of_eq_true (eq_true ⟨τ, hm⟩)]
  exact Finset.inf'_le (tripCost inst hconn) hm
theorem exists_feasibleTrip_eq_effectiveTripCost {P : Finset Student}
    (hP : P ∈ effectiveTripFamily inst hconn) : ∃ τ ∈ feasibleTrips inst hconn,
      τ.studentsSet = P ∧ tripCost inst hconn τ = effectiveTripCost inst hconn P := by
  classical
  obtain ⟨τ₀, hτ₀, hτ₀P⟩ := (mem_effectiveTripFamily inst hconn).mp hP
  have hne : ((feasibleTrips inst hconn).filter (·.studentsSet = P)).Nonempty :=
    ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀, hτ₀P⟩⟩
  obtain ⟨τ, hm, hτeq⟩ := Finset.exists_mem_eq_inf' hne (tripCost inst hconn)
  rw [Finset.mem_filter] at hm
  exact ⟨τ, hm.1, hm.2, by rw [effectiveTripCost_def, dite_eq_left_of_eq_true (eq_true hne), hτeq]⟩
/-- The induced multi-modal subset family `effectiveTripFamily` is nonempty downward-closed. -/
theorem isNonemptyDownwardClosed_effectiveTripFamily :
    IsNonemptyDownwardClosed (effectiveTripFamily inst hconn) := fun _ B hA hBne hBA ↦ by
  obtain ⟨τ, hτ, rfl⟩ := (mem_effectiveTripFamily inst hconn).mp hA
  rcases (mem_feasibleTrips inst hconn).mp hτ with ⟨_, hQ, rfl⟩ | ⟨s, a, rfl⟩
  · exact (mem_effectiveTripFamily inst hconn).mpr
      ⟨.bus B, (bus_mem_feasibleTrips_iff inst hconn B).mpr (hQ.mono hBne hBA), rfl⟩
  · exact (eq_singleton_of_nonempty_subset hBne hBA) ▸ (mem_effectiveTripFamily inst hconn).mpr
      ⟨.alt s a, alt_mem_feasibleTrips inst hconn s a, rfl⟩
/-- Under nonnegative per-mile bus cost, `effectiveTripCost` is set-monotone. -/
theorem isSetCostMonotone_effectiveTripCost (hper : 0 ≤ inst.busPerMileCost) :
    IsSetCostMonotone (effectiveTripCost inst hconn) (effectiveTripFamily inst hconn) :=
  fun _ _ hA hB hBA ↦ by
    obtain ⟨τA, hτA, hτAeq, hτAcost⟩ := exists_feasibleTrip_eq_effectiveTripCost inst hconn hA
    obtain ⟨τB, hτB, rfl⟩ := (mem_effectiveTripFamily inst hconn).mp hB
    have hBne := studentsSet_nonempty_of_mem_feasibleTrips inst hconn hτB; rw [← hτAcost]
    rcases (mem_feasibleTrips inst hconn).mp hτA with ⟨_, hQ, rfl⟩ | ⟨_, _, rfl⟩
    · cases hτAeq; exact (effectiveTripCost_le_tripCost inst hconn
          ((bus_mem_feasibleTrips_iff inst hconn _).mpr (hQ.mono hBne hBA)) rfl).trans
        (busTripCost_mono inst hconn hper hBA)
    · cases hτAeq; rw [eq_singleton_of_nonempty_subset hBne hBA, hτAcost]; rfl
/-- Under nonnegative cost parameters, `effectiveTripCost` is nonnegative everywhere. -/
theorem effectiveTripCost_nonneg (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a) (P : Finset Student) :
    0 ≤ effectiveTripCost inst hconn P := by
  classical rw [effectiveTripCost_def]; split_ifs with hne
  · exact (Finset.le_inf'_iff hne _).mpr fun τ _ ↦ tripCost_nonneg inst hconn hfix hper halt τ
  · exact le_rfl

/-- Multi-modal trip universe formed from candidate bus trips `Tb` and all alternate-mode trips. -/
noncomputable def restrictedTrips (Tb : Finset (Finset Student)) :
    Finset (SbrpTrip Student AltMode) := by
  classical exact Tb.image SbrpTrip.bus ∪
    (Finset.univ.image fun p : Student × AltMode ↦ SbrpTrip.alt p.1 p.2)
lemma restrictedTrips_def (Tb : Finset (Finset Student)) :
    restrictedTrips (AltMode := AltMode) Tb = (by classical exact Tb.image SbrpTrip.bus ∪
      (Finset.univ.image fun p : Student × AltMode ↦ SbrpTrip.alt p.1 p.2)) := rfl
@[simp, grind =] theorem mem_restrictedTrips {Tb : Finset (Finset Student)}
    {τ : SbrpTrip Student AltMode} :
    τ ∈ restrictedTrips Tb ↔ (∃ P ∈ Tb, τ = SbrpTrip.bus P) ∨ ∃ s a, τ = SbrpTrip.alt s a := by
  classical simp [restrictedTrips_def, Prod.exists, eq_comm]
theorem restrictedTrips_mono {Tb₁ Tb₂ : Finset (Finset Student)} (h : Tb₁ ⊆ Tb₂) :
    restrictedTrips (AltMode := AltMode) Tb₁ ⊆ restrictedTrips Tb₂ := by
  classical
  rw [restrictedTrips_def, restrictedTrips_def]
  exact Finset.union_subset_union_left (Finset.image_subset_image h)
@[simp] theorem restrictedTrips_feasibleBusTrips :
    restrictedTrips (AltMode := AltMode) (feasibleBusTrips inst hconn) =
      feasibleTrips inst hconn := by ext τ; simp

/-- Multi-modal cover using candidate bus trips `Tb` and all alternate-mode trips. -/
def IsMultiModalCoverWith (Tb : Finset (Finset Student))
    (𝒞 : Finset (SbrpTrip Student AltMode)) : Prop :=
  𝒞 ⊆ restrictedTrips Tb ∧ ∀ s : Student, ∃ τ ∈ 𝒞, s ∈ τ.studentsSet
@[simp, grind =] lemma isMultiModalCoverWith_iff (Tb : Finset (Finset Student))
    (𝒞 : Finset (SbrpTrip Student AltMode)) : IsMultiModalCoverWith Tb 𝒞 ↔
      𝒞 ⊆ restrictedTrips Tb ∧ ∀ s : Student, ∃ τ ∈ 𝒞, s ∈ τ.studentsSet := Iff.rfl
theorem IsMultiModalCoverWith.mono_left {Tb₁ Tb₂ : Finset (Finset Student)}
    {𝒞 : Finset (SbrpTrip Student AltMode)} (h : Tb₁ ⊆ Tb₂) (hcov : IsMultiModalCoverWith Tb₁ 𝒞) :
    IsMultiModalCoverWith Tb₂ 𝒞 := ⟨hcov.1.trans (restrictedTrips_mono h), hcov.2⟩
/-- A feasible multi-modal cover uses feasible trips and covers every student. -/
def IsMultiModalCover (𝒞 : Finset (SbrpTrip Student AltMode)) : Prop :=
  IsMultiModalCoverWith (feasibleBusTrips inst hconn) 𝒞
@[simp, grind =] lemma isMultiModalCover_iff (𝒞 : Finset (SbrpTrip Student AltMode)) :
    IsMultiModalCover inst hconn 𝒞 ↔
      𝒞 ⊆ feasibleTrips inst hconn ∧ ∀ s : Student, ∃ τ ∈ 𝒞, s ∈ τ.studentsSet := by
  rw [IsMultiModalCover, isMultiModalCoverWith_iff, restrictedTrips_feasibleBusTrips]
/-- A feasible multi-modal partition is a feasible cover with pairwise disjoint student sets. -/
def IsMultiModalPartition (𝒞 : Finset (SbrpTrip Student AltMode)) : Prop :=
  IsMultiModalCover inst hconn 𝒞 ∧
    ∀ τ₁ ∈ 𝒞, ∀ τ₂ ∈ 𝒞, τ₁ ≠ τ₂ → Disjoint τ₁.studentsSet τ₂.studentsSet
@[simp, grind =] lemma isMultiModalPartition_iff (𝒞 : Finset (SbrpTrip Student AltMode)) :
    IsMultiModalPartition inst hconn 𝒞 ↔ IsMultiModalCover inst hconn 𝒞 ∧
      ∀ τ₁ ∈ 𝒞, ∀ τ₂ ∈ 𝒞, τ₁ ≠ τ₂ → Disjoint τ₁.studentsSet τ₂.studentsSet := Iff.rfl
/-- A fleet-capped multi-modal cover additionally satisfies `busTripCount 𝒞 ≤ |Bus|`. -/
def IsFleetCappedMultiModalCover [Fintype Bus] (𝒞 : Finset (SbrpTrip Student AltMode)) : Prop :=
  IsMultiModalCover inst hconn 𝒞 ∧ busTripCount 𝒞 ≤ Fintype.card Bus
@[simp, grind =] lemma isFleetCappedMultiModalCover_iff [Fintype Bus]
    (𝒞 : Finset (SbrpTrip Student AltMode)) : IsFleetCappedMultiModalCover inst hconn 𝒞 ↔
      IsMultiModalCover inst hconn 𝒞 ∧ busTripCount 𝒞 ≤ Fintype.card Bus := Iff.rfl
/-- A fleet-capped multi-modal partition additionally satisfies `busTripCount 𝒞 ≤ |Bus|`. -/
def IsFleetCappedMultiModalPartition [Fintype Bus]
    (𝒞 : Finset (SbrpTrip Student AltMode)) : Prop :=
  IsMultiModalPartition inst hconn 𝒞 ∧ busTripCount 𝒞 ≤ Fintype.card Bus
@[simp, grind =] lemma isFleetCappedMultiModalPartition_iff [Fintype Bus]
    (𝒞 : Finset (SbrpTrip Student AltMode)) : IsFleetCappedMultiModalPartition inst hconn 𝒞 ↔
      IsMultiModalPartition inst hconn 𝒞 ∧ busTripCount 𝒞 ≤ Fintype.card Bus := Iff.rfl

/-- Extended optimal multi-modal cover cost restricted to candidate bus trips `Tb`. -/
noncomputable def optRestrictedCoverCost (Tb : Finset (Finset Student)) : WithTop ℝ :=
  optTripCost inst hconn (restrictedTrips Tb) (IsMultiModalCoverWith Tb)
theorem optRestrictedCoverCost_anti {Tb₁ Tb₂ : Finset (Finset Student)} (h : Tb₁ ⊆ Tb₂) :
    optRestrictedCoverCost inst hconn Tb₂ ≤ optRestrictedCoverCost inst hconn Tb₁ :=
  (le_optTripCost_iff inst hconn (fun _ hcov ↦ hcov.1) _).mpr fun _ hcov ↦
    optTripCost_le inst hconn (hcov.mono_left h).1 (hcov.mono_left h)
/-- Extended optimal unconstrained multi-modal cover cost in `WithTop ℝ`. -/
noncomputable def optMultiModalCoverCost : WithTop ℝ :=
  optRestrictedCoverCost inst hconn (feasibleBusTrips inst hconn)
/-- Extended optimal unconstrained multi-modal partition cost in `WithTop ℝ`. -/
noncomputable def optMultiModalPartitionCost : WithTop ℝ :=
  optTripCost inst hconn (feasibleTrips inst hconn) (IsMultiModalPartition inst hconn)
/-- Extended optimal fleet-capped multi-modal cover cost in `WithTop ℝ`. -/
noncomputable def optFleetCappedCoverCost [Fintype Bus] : WithTop ℝ :=
  optTripCost inst hconn (feasibleTrips inst hconn) (IsFleetCappedMultiModalCover inst hconn)
/-- Extended optimal fleet-capped multi-modal partition cost in `WithTop ℝ`. -/
noncomputable def optFleetCappedPartitionCost [Fintype Bus] : WithTop ℝ :=
  optTripCost inst hconn (feasibleTrips inst hconn) (IsFleetCappedMultiModalPartition inst hconn)

private lemma le_optMultiModalCoverCost_iff (a : WithTop ℝ) :
    a ≤ optMultiModalCoverCost inst hconn ↔
      ∀ 𝒞, IsMultiModalCover inst hconn 𝒞 → a ≤ (multiModalTripCost inst hconn 𝒞 : WithTop ℝ) :=
  le_optTripCost_iff inst hconn (fun _ h ↦ h.1) a
private lemma le_optMultiModalPartitionCost_iff (a : WithTop ℝ) :
    a ≤ optMultiModalPartitionCost inst hconn ↔ ∀ D, IsMultiModalPartition inst hconn D →
      a ≤ (multiModalTripCost inst hconn D : WithTop ℝ) :=
  le_optTripCost_iff inst hconn (fun D h ↦ ((isMultiModalCover_iff inst hconn D).mp h.1).1) a
private lemma le_optFleetCappedPartitionCost_iff [Fintype Bus] (a : WithTop ℝ) :
    a ≤ optFleetCappedPartitionCost inst hconn ↔
      ∀ D, IsFleetCappedMultiModalPartition inst hconn D →
        a ≤ (multiModalTripCost inst hconn D : WithTop ℝ) :=
  le_optTripCost_iff inst hconn (fun D h ↦ ((isMultiModalCover_iff inst hconn D).mp h.1.1).1) a

/-- **Fleet-preserving multi-modal uncrossing**: under nonnegative cost parameters, any feasible
multi-modal cover `𝒞` refines to a feasible multi-modal partition `D` without increasing total
cost or bus-trip count. -/
theorem exists_isMultiModalPartition_le_of_cover
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a)
    {𝒞 : Finset (SbrpTrip Student AltMode)} (hcov : IsMultiModalCover inst hconn 𝒞) :
    ∃ D, IsMultiModalPartition inst hconn D ∧
      multiModalTripCost inst hconn D ≤ multiModalTripCost inst hconn 𝒞 ∧
      busTripCount D ≤ busTripCount 𝒞 := by
  classical
  induction hn : ∑ τ ∈ 𝒞, (τ.studentsSet.card + 1) using Nat.strong_induction_on generalizing 𝒞 with
  | ind n ih =>
    by_cases hdisj : ∀ τ₁ ∈ 𝒞, ∀ τ₂ ∈ 𝒞, τ₁ ≠ τ₂ → Disjoint τ₁.studentsSet τ₂.studentsSet
    · exact ⟨𝒞, ⟨hcov, hdisj⟩, le_rfl, le_rfl⟩
    · push Not at hdisj; obtain ⟨τ₁, hτ₁, τ₂, hτ₂, hne, hnd⟩ := hdisj
      obtain ⟨s, hs₁, hs₂⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨h𝒞sub, hcov_all⟩ := (isMultiModalCover_iff inst hconn 𝒞).mp hcov
      by_cases hsub : τ₂.studentsSet ⊆ τ₁.studentsSet
      · have hlt : ∑ τ ∈ 𝒞.erase τ₂, (τ.studentsSet.card + 1) < n := by
          have := Finset.add_sum_erase 𝒞 (fun τ ↦ τ.studentsSet.card + 1) hτ₂; omega
        obtain ⟨D, hD, hcD, hbD⟩ := ih _ hlt ((isMultiModalCover_iff inst hconn _).mpr
          ⟨(Finset.erase_subset _ _).trans h𝒞sub, fun x ↦ let ⟨τ, hτ, hxτ⟩ := hcov_all x
            if h : τ = τ₂ then ⟨τ₁, Finset.mem_erase.mpr ⟨hne, hτ₁⟩, hsub (h ▸ hxτ)⟩
            else ⟨τ, Finset.mem_erase.mpr ⟨h, hτ⟩, hxτ⟩⟩) rfl
        exact ⟨D, hD, hcD.trans <| by
            rw [multiModalTripCost_apply, multiModalTripCost_apply,
              ← Finset.add_sum_erase 𝒞 (tripCost inst hconn) hτ₂]
            exact le_add_of_nonneg_left (tripCost_nonneg inst hconn hfix hper halt τ₂),
          hbD.trans (busTripCount_mono (Finset.erase_subset _ _))⟩
      · cases hτ₂c : τ₂ with
        | alt _ _ =>
          subst hτ₂c; exact False.elim
            (hsub (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp hs₂ ▸ hs₁)))
        | bus P =>
          subst hτ₂c; have hPf := (bus_mem_feasibleTrips_iff inst hconn P).mp (h𝒞sub hτ₂)
          obtain ⟨y, hyP, hy₁⟩ := Finset.not_subset.mp hsub
          let P' := P \ τ₁.studentsSet; let 𝒞' := insert (SbrpTrip.bus P') (𝒞.erase (.bus P))
          have hlt : ∑ τ ∈ 𝒞', (τ.studentsSet.card + 1) < n := by
            have hcard : P'.card < P.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ hs₂)).2 hs₁⟩)
            have ho := Finset.add_sum_erase 𝒞 (fun τ ↦ τ.studentsSet.card + 1) hτ₂
            have hi := sum_insert_le (f := fun τ ↦ τ.studentsSet.card + 1)
              (a := SbrpTrip.bus P') (s := 𝒞.erase (.bus P)) (Nat.zero_le _)
            change ∑ τ ∈ insert (SbrpTrip.bus P') (𝒞.erase (.bus P)), _ < n
            simp only [SbrpTrip.studentsSet_bus] at ho hi; omega
          obtain ⟨D, hD, hcD, hbD⟩ := ih _ hlt ((isMultiModalCover_iff inst hconn _).mpr
            ⟨Finset.insert_subset_iff.mpr ⟨(bus_mem_feasibleTrips_iff inst hconn P').mpr
              (hPf.mono ⟨y, Finset.mem_sdiff.mpr ⟨hyP, hy₁⟩⟩ Finset.sdiff_subset),
              (Finset.erase_subset _ _).trans h𝒞sub⟩, fun x ↦ by
                obtain ⟨τ, hτ, hxτ⟩ := hcov_all x
                by_cases h : τ = SbrpTrip.bus P
                · subst h; by_cases hx₁ : x ∈ τ₁.studentsSet
                  · exact ⟨τ₁, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hτ₁⟩), hx₁⟩
                  · exact ⟨.bus P', Finset.mem_insert_self _ _, Finset.mem_sdiff.mpr ⟨hxτ, hx₁⟩⟩
                · exact ⟨τ, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hτ⟩), hxτ⟩⟩) rfl
          exact ⟨D, hD, hcD.trans <|
              (sum_insert_le (tripCost_nonneg inst hconn hfix hper halt (.bus P'))).trans <| by
                rw [multiModalTripCost_apply, ← Finset.add_sum_erase 𝒞 (tripCost inst hconn) hτ₂]
                exact add_le_add_left (busTripCost_mono inst hconn hper Finset.sdiff_subset) _,
            hbD.trans (busTripCount_insert_bus_erase_bus_le 𝒞 hτ₂)⟩

/-- Unconstrained multi-modal optimal partition cost equals optimal cover cost. -/
theorem optMultiModalPartitionCost_eq_optMultiModalCoverCost
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a) :
    optMultiModalPartitionCost inst hconn = optMultiModalCoverCost inst hconn :=
  le_antisymm
    ((le_optMultiModalCoverCost_iff inst hconn _).mpr fun _ hcov ↦
      let ⟨_, hD, hcost, _⟩ :=
        exists_isMultiModalPartition_le_of_cover inst hconn hfix hper halt hcov
      (optTripCost_le inst hconn ((isMultiModalCover_iff inst hconn _).mp hD.1).1 hD).trans
        (WithTop.coe_le_coe.mpr hcost))
    ((le_optMultiModalPartitionCost_iff inst hconn _).mpr fun _ hpart ↦
      optTripCost_le inst hconn hpart.1.1 hpart.1)

/-- Exact equality between `optMultiModalPartitionCost` and `optSetPartitionCost` on the
effective student-subset family. -/
theorem optMultiModalPartitionCost_eq_optSetPartitionCost_effective :
    optMultiModalPartitionCost inst hconn = optSetPartitionCost
      (effectiveTripFamily inst hconn) Finset.univ (effectiveTripCost inst hconn) := by
  classical
  refine le_antisymm ((le_optSetPartitionCost_iff _ _ _ _).mpr fun 𝒬 h𝒬 ↦ ?_)
    ((le_optMultiModalPartitionCost_iff inst hconn _).mpr fun D hD ↦ ?_)
  · have hex := fun P (hP : P ∈ 𝒬) ↦ exists_feasibleTrip_eq_effectiveTripCost inst hconn
      (h𝒬.subset hP)
    let f P := if h : P ∈ 𝒬 then Classical.choose (hex P h) else SbrpTrip.bus ∅
    have hf : ∀ P (hP : P ∈ 𝒬), f P ∈ feasibleTrips inst hconn ∧ (f P).studentsSet = P ∧
        tripCost inst hconn (f P) = effectiveTripCost inst hconn P := fun P hP ↦ by
      simp only [f, dite_eq_left_of_eq_true (eq_true hP)]; exact Classical.choose_spec (hex P hP)
    have hD : IsMultiModalPartition inst hconn (𝒬.image f) :=
      ⟨(isMultiModalCover_iff inst hconn _).mpr
        ⟨fun _ h ↦ by obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp h; exact (hf P hP).1,
         fun s ↦ by
           obtain ⟨P, hP, hs⟩ := ((Finset.isFamilyCover_def _ _ _).mp
             h𝒬.isFamilyCover).2 s (Finset.mem_univ s)
           exact ⟨f P, Finset.mem_image_of_mem f hP, (hf P hP).2.1.symm ▸ hs⟩⟩,
        fun _ h₁ _ h₂ hne ↦ by
          obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp h₂
          rw [(hf P₁ hP₁).2.1, (hf P₂ hP₂).2.1]
          exact h𝒬.pairwiseDisjoint hP₁ hP₂ fun h ↦ hne (congrArg f h)⟩
    refine (optTripCost_le inst hconn ((isMultiModalCover_iff inst hconn _).mp hD.1).1 hD).trans_eq
      (congrArg _ ?_)
    rw [multiModalTripCost_apply, setCoverCost_apply,
      Finset.sum_image fun P₁ h₁ P₂ h₂ e ↦ by rw [← (hf P₁ h₁).2.1, ← (hf P₂ h₂).2.1, e]]
    exact Finset.sum_congr rfl fun P hP ↦ (hf P hP).2.2
  · have hDsub := ((isMultiModalCover_iff inst hconn D).mp hD.1).1
    have h𝒬 : IsWeightedSetPartition (effectiveTripFamily inst hconn) Finset.univ
        (D.image SbrpTrip.studentsSet) :=
      ⟨(Finset.isFamilyCover_def _ _ _).mpr
        ⟨fun _ h ↦ by obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h
                      exact (mem_effectiveTripFamily inst hconn).mpr ⟨τ, hDsub hτ, rfl⟩,
         fun s _ ↦ by obtain ⟨τ, hτ, hs⟩ := ((isMultiModalCover_iff inst hconn D).mp hD.1).2 s
                      exact ⟨τ.studentsSet, Finset.mem_image_of_mem _ hτ, hs⟩⟩,
        fun _ h ↦ by obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h
                     exact studentsSet_nonempty_of_mem_feasibleTrips inst hconn (hDsub hτ),
        fun _ h₁ _ h₂ hne ↦ by
          obtain ⟨τ₁, hτ₁, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.mp h₂
          exact hD.2 τ₁ hτ₁ τ₂ hτ₂ fun h ↦ hne (congrArg SbrpTrip.studentsSet h)⟩
    refine (optSetPartitionCost_le_of_isWeightedSetPartition _ h𝒬).trans (WithTop.coe_le_coe.mpr ?_)
    rw [setCoverCost_apply, multiModalTripCost_apply,
      Finset.sum_image (g := SbrpTrip.studentsSet) fun τ₁ h₁ τ₂ h₂ e ↦ by_contra fun hne ↦
        (studentsSet_nonempty_of_mem_feasibleTrips inst hconn (hDsub h₁)).ne_empty
          (disjoint_self.mp (e ▸ hD.2 τ₁ h₁ τ₂ h₂ hne))]
    exact Finset.sum_le_sum fun τ hτ ↦ effectiveTripCost_le_tripCost inst hconn (hDsub hτ) rfl

/-- Exact equality between `optMultiModalCoverCost` and `optSetCoverCost` on the effective
student-subset family. -/
theorem optMultiModalCoverCost_eq_optSetCoverCost_effective
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a) :
    optMultiModalCoverCost inst hconn = optSetCoverCost
      (effectiveTripFamily inst hconn) Finset.univ (effectiveTripCost inst hconn) := by
  rw [← optMultiModalPartitionCost_eq_optMultiModalCoverCost inst hconn hfix hper halt,
    optMultiModalPartitionCost_eq_optSetPartitionCost_effective inst hconn]
  exact wspp_optVal_eq_wscp_optVal Finset.univ
    (isNonemptyDownwardClosed_effectiveTripFamily inst hconn)
    (isSetCostMonotone_effectiveTripCost inst hconn hper)
    (fun P _ ↦ effectiveTripCost_nonneg inst hconn hfix hper halt P)

/-- Fleet-capped optimal partition cost equals fleet-capped optimal cover cost. -/
theorem optFleetCappedPartitionCost_eq_optFleetCappedCoverCost [Fintype Bus]
    (hfix : 0 ≤ inst.busFixedCost) (hper : 0 ≤ inst.busPerMileCost)
    (halt : ∀ a, 0 ≤ inst.altPerMileCost a) :
    optFleetCappedPartitionCost inst hconn = optFleetCappedCoverCost inst hconn :=
  le_antisymm
    ((le_optTripCost_iff inst hconn (fun _ h ↦ ((isMultiModalCover_iff inst hconn _).mp h.1).1)
      _).mpr fun _ hcov ↦
      let ⟨_, hD, hcost, hbus⟩ :=
        exists_isMultiModalPartition_le_of_cover inst hconn hfix hper halt hcov.1
      (optTripCost_le inst hconn ((isMultiModalCover_iff inst hconn _).mp hD.1).1
        ⟨hD, hbus.trans hcov.2⟩).trans (WithTop.coe_le_coe.mpr hcost))
    ((le_optFleetCappedPartitionCost_iff inst hconn _).mpr fun _ hpart ↦
      optTripCost_le inst hconn ((isMultiModalCover_iff inst hconn _).mp hpart.1.1).1
        ⟨hpart.1.1, hpart.2⟩)

/-- When `|Student| ≤ |Bus|` and costs are nonnegative, the fleet-size cap does not bind. -/
theorem optFleetCappedCoverCost_eq_optMultiModalCoverCost_of_card_le [Fintype Bus]
    (hcard : Fintype.card Student ≤ Fintype.card Bus) (hfix : 0 ≤ inst.busFixedCost)
    (hper : 0 ≤ inst.busPerMileCost) (halt : ∀ a, 0 ≤ inst.altPerMileCost a) :
    optFleetCappedPartitionCost inst hconn = optMultiModalCoverCost inst hconn ∧
      optFleetCappedCoverCost inst hconn = optMultiModalCoverCost inst hconn := by
  have hp : optFleetCappedPartitionCost inst hconn = optMultiModalPartitionCost inst hconn :=
    le_antisymm ((le_optMultiModalPartitionCost_iff inst hconn _).mpr fun D hD ↦ by
        classical
        have hDsub := ((isMultiModalCover_iff inst hconn D).mp hD.1).1
        have hbus : busTripCount D ≤ Fintype.card Student := (busTripCount_le_card D).trans <|
          calc D.card = ∑ _τ ∈ D, 1 := by simp
            _ ≤ ∑ τ ∈ D, τ.studentsSet.card := Finset.sum_le_sum fun τ hτ ↦
                (studentsSet_nonempty_of_mem_feasibleTrips inst hconn (hDsub hτ)).card_pos
            _ = (D.biUnion SbrpTrip.studentsSet).card := (Finset.card_biUnion hD.2).symm
            _ ≤ Fintype.card Student :=
                (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
        exact optTripCost_le inst hconn hDsub ⟨hD, hbus.trans hcard⟩)
      ((le_optFleetCappedPartitionCost_iff inst hconn _).mpr fun _ hD ↦
        optTripCost_le inst hconn ((isMultiModalCover_iff inst hconn _).mp hD.1.1).1 hD.1)
  have h1 := hp.trans
    (optMultiModalPartitionCost_eq_optMultiModalCoverCost inst hconn hfix hper halt)
  exact ⟨h1, (optFleetCappedPartitionCost_eq_optFleetCappedCoverCost inst hconn hfix hper
    halt).symm.trans h1⟩

/-! ### Verbatim binary ILP formulation and indicator bijections -/

/-- Objective function of the simplified multi-modal WSCP binary ILP. -/
noncomputable def sbrpWscpIlpObj (y : SbrpTrip Student AltMode → ℝ) : ℝ :=
  ∑ P ∈ feasibleBusTrips inst hconn,
    (inst.busFixedCost + inst.busPerMileCost * busTripDist inst hconn P) * y (.bus P) +
  ∑ a : AltMode, ∑ s : Student, inst.altPerMileCost a * altTripDist inst hconn s * y (.alt s a)
lemma sbrpWscpIlpObj_def : sbrpWscpIlpObj inst hconn = fun y ↦
    ∑ P ∈ feasibleBusTrips inst hconn,
      (inst.busFixedCost + inst.busPerMileCost * busTripDist inst hconn P) * y (.bus P) +
    ∑ a : AltMode, ∑ s : Student,
      inst.altPerMileCost a * altTripDist inst hconn s * y (.alt s a) := rfl
@[simp, grind =] lemma sbrpWscpIlpObj_apply (y : SbrpTrip Student AltMode → ℝ) :
    sbrpWscpIlpObj inst hconn y = ∑ P ∈ feasibleBusTrips inst hconn,
      (inst.busFixedCost + inst.busPerMileCost * busTripDist inst hconn P) * y (.bus P) +
    ∑ a : AltMode, ∑ s : Student,
      inst.altPerMileCost a * altTripDist inst hconn s * y (.alt s a) := rfl
theorem sbrpWscpIlpObj_eq_sum_feasibleTrips (y : SbrpTrip Student AltMode → ℝ) :
    sbrpWscpIlpObj inst hconn y = ∑ τ ∈ feasibleTrips inst hconn, tripCost inst hconn τ * y τ := by
  classical
  have hdisj : Disjoint ((feasibleBusTrips inst hconn).image SbrpTrip.bus)
      (Finset.univ.image fun p : Student × AltMode ↦ SbrpTrip.alt p.1 p.2) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨_, _⟩, -, heq⟩ := Finset.mem_image.mp h2; cases heq
  rw [feasibleTrips_def, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ SbrpTrip.bus.inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ Prod.ext (SbrpTrip.alt.inj h).1 (SbrpTrip.alt.inj h).2),
    Fintype.sum_prod_type_right]; rfl

/-- `{0, 1}` indicator vector of a trip collection `𝒞`. -/
noncomputable def tripIndicator {Student AltMode : Type*}
    (𝒞 : Finset (SbrpTrip Student AltMode)) (τ : SbrpTrip Student AltMode) : ℝ := by
  classical exact if τ ∈ 𝒞 then 1 else 0
lemma tripIndicator_def {Student AltMode : Type*} (𝒞 : Finset (SbrpTrip Student AltMode))
    (τ : SbrpTrip Student AltMode) :
    tripIndicator 𝒞 τ = (by classical exact if τ ∈ 𝒞 then 1 else 0) := rfl
@[simp, grind =] lemma tripIndicator_of_mem {Student AltMode : Type*}
    {𝒞 : Finset (SbrpTrip Student AltMode)} {τ : SbrpTrip Student AltMode} (hτ : τ ∈ 𝒞) :
    tripIndicator 𝒞 τ = 1 := by classical simp [tripIndicator_def, hτ]
@[simp, grind =] lemma tripIndicator_of_notMem {Student AltMode : Type*}
    {𝒞 : Finset (SbrpTrip Student AltMode)} {τ : SbrpTrip Student AltMode} (hτ : τ ∉ 𝒞) :
    tripIndicator 𝒞 τ = 0 := by classical simp [tripIndicator_def, hτ]

/-- Subfamily `{τ ∈ feasibleTrips | y τ = 1}` selected by a trip vector `y`. -/
noncomputable def selectedTrips (y : SbrpTrip Student AltMode → ℝ) :
    Finset (SbrpTrip Student AltMode) := by
  classical exact (feasibleTrips inst hconn).filter fun τ ↦ y τ = 1
lemma selectedTrips_def (y : SbrpTrip Student AltMode → ℝ) : selectedTrips inst hconn y =
    (by classical exact (feasibleTrips inst hconn).filter fun τ ↦ y τ = 1) := rfl
@[simp, grind =] lemma mem_selectedTrips {y : SbrpTrip Student AltMode → ℝ}
    {τ : SbrpTrip Student AltMode} :
    τ ∈ selectedTrips inst hconn y ↔ τ ∈ feasibleTrips inst hconn ∧ y τ = 1 := by
  classical simp [selectedTrips_def]
theorem sbrpWscpIlpObj_tripIndicator {𝒞 : Finset (SbrpTrip Student AltMode)}
    (h𝒞 : 𝒞 ⊆ feasibleTrips inst hconn) :
    sbrpWscpIlpObj inst hconn (tripIndicator 𝒞) = multiModalTripCost inst hconn 𝒞 := by
  rw [sbrpWscpIlpObj_eq_sum_feasibleTrips, multiModalTripCost_apply,
    ← Finset.sum_subset h𝒞 fun τ _ hτ ↦ by simp [hτ]]
  exact Finset.sum_congr rfl fun τ hτ ↦ by simp [hτ]

private lemma sum_feasibleBusTrips_tripIndicator {𝒞 : Finset (SbrpTrip Student AltMode)}
    (h𝒞 : 𝒞 ⊆ feasibleTrips inst hconn) :
    ∑ P ∈ feasibleBusTrips inst hconn, tripIndicator 𝒞 (.bus P) = (busTripCount 𝒞 : ℝ) := by
  classical
  rw [Finset.sum_congr rfl fun P _ ↦ show tripIndicator 𝒞 (.bus P) =
      if SbrpTrip.bus P ∈ 𝒞 then (1 : ℝ) else 0 from by
        by_cases h : SbrpTrip.bus P ∈ 𝒞 <;> simp [h], Finset.sum_boole, busTripCount_apply]
  congr 1
  rw [← Finset.card_image_of_injective
    (f := (SbrpTrip.bus : Finset Student → SbrpTrip Student AltMode))
    _ fun _ _ h ↦ SbrpTrip.bus.inj h]
  congr 1; ext τ; cases τ with
  | bus P =>
    simp only [Finset.mem_image, Finset.mem_filter, SbrpTrip.bus.injEq, exists_eq_right, and_true]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(mem_feasibleBusTrips inst hconn).mpr
      ((bus_mem_feasibleTrips_iff inst hconn P).mp (h𝒞 h)), h⟩⟩
  | alt _ _ => simp

variable [DecidableEq Student]

/-- Feasibility predicate for the unconstrained multi-modal WSCP binary ILP. -/
def IsSbrpWscpIlpFeasible (y : SbrpTrip Student AltMode → ℝ) : Prop :=
  (∀ τ, IsBinary (y τ)) ∧ (∀ τ, τ ∉ feasibleTrips inst hconn → y τ = 0) ∧
    ∀ s : Student, 1 ≤ ∑ τ ∈ feasibleTrips inst hconn with s ∈ τ.studentsSet, y τ
@[simp, grind =] lemma isSbrpWscpIlpFeasible_iff (y : SbrpTrip Student AltMode → ℝ) :
    IsSbrpWscpIlpFeasible inst hconn y ↔ (∀ τ, IsBinary (y τ)) ∧
      (∀ τ, τ ∉ feasibleTrips inst hconn → y τ = 0) ∧
      ∀ s : Student, 1 ≤ ∑ τ ∈ feasibleTrips inst hconn with s ∈ τ.studentsSet, y τ := Iff.rfl
/-- Feasibility predicate for the unconstrained multi-modal WSPP binary ILP. -/
def IsSbrpWsppIlpFeasible (y : SbrpTrip Student AltMode → ℝ) : Prop :=
  (∀ τ, IsBinary (y τ)) ∧ (∀ τ, τ ∉ feasibleTrips inst hconn → y τ = 0) ∧
    ∀ s : Student, ∑ τ ∈ feasibleTrips inst hconn with s ∈ τ.studentsSet, y τ = 1
@[simp, grind =] lemma isSbrpWsppIlpFeasible_iff (y : SbrpTrip Student AltMode → ℝ) :
    IsSbrpWsppIlpFeasible inst hconn y ↔ (∀ τ, IsBinary (y τ)) ∧
      (∀ τ, τ ∉ feasibleTrips inst hconn → y τ = 0) ∧
      ∀ s : Student, ∑ τ ∈ feasibleTrips inst hconn with s ∈ τ.studentsSet, y τ = 1 := Iff.rfl
/-- Feasibility predicate for the fleet-capped multi-modal WSCP binary ILP. -/
def IsFleetCappedSbrpWscpIlpFeasible [Fintype Bus] (y : SbrpTrip Student AltMode → ℝ) : Prop :=
  IsSbrpWscpIlpFeasible inst hconn y ∧
    ∑ P ∈ feasibleBusTrips inst hconn, y (.bus P) ≤ (Fintype.card Bus : ℝ)
@[simp, grind =] lemma isFleetCappedSbrpWscpIlpFeasible_iff [Fintype Bus]
    (y : SbrpTrip Student AltMode → ℝ) : IsFleetCappedSbrpWscpIlpFeasible inst hconn y ↔
      IsSbrpWscpIlpFeasible inst hconn y ∧
        ∑ P ∈ feasibleBusTrips inst hconn, y (.bus P) ≤ (Fintype.card Bus : ℝ) := Iff.rfl
/-- Feasibility predicate for the fleet-capped multi-modal WSPP binary ILP. -/
def IsFleetCappedSbrpWsppIlpFeasible [Fintype Bus] (y : SbrpTrip Student AltMode → ℝ) : Prop :=
  IsSbrpWsppIlpFeasible inst hconn y ∧
    ∑ P ∈ feasibleBusTrips inst hconn, y (.bus P) ≤ (Fintype.card Bus : ℝ)
@[simp, grind =] lemma isFleetCappedSbrpWsppIlpFeasible_iff [Fintype Bus]
    (y : SbrpTrip Student AltMode → ℝ) : IsFleetCappedSbrpWsppIlpFeasible inst hconn y ↔
      IsSbrpWsppIlpFeasible inst hconn y ∧
        ∑ P ∈ feasibleBusTrips inst hconn, y (.bus P) ≤ (Fintype.card Bus : ℝ) := Iff.rfl

private lemma sum_filter_tripIndicator {𝒞 : Finset (SbrpTrip Student AltMode)}
    (h𝒞 : 𝒞 ⊆ feasibleTrips inst hconn) (s : Student) :
    ∑ τ ∈ feasibleTrips inst hconn with s ∈ τ.studentsSet, tripIndicator 𝒞 τ =
      ((𝒞.filter fun τ ↦ s ∈ τ.studentsSet).card : ℝ) := by
  classical
  rw [Finset.sum_congr rfl fun τ _ ↦ show tripIndicator 𝒞 τ = if τ ∈ 𝒞 then (1 : ℝ) else 0 from by
      by_cases h : τ ∈ 𝒞 <;> simp [h], Finset.sum_boole]
  congr 2; ext τ; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨_, hs⟩, hτ⟩ ↦ ⟨hτ, hs⟩, fun ⟨hτ, hs⟩ ↦ ⟨⟨h𝒞 hτ, hs⟩, hτ⟩⟩

theorem isSbrpWscpIlpFeasible_tripIndicator_iff (𝒞 : Finset (SbrpTrip Student AltMode)) :
    IsSbrpWscpIlpFeasible inst hconn (tripIndicator 𝒞) ↔ IsMultiModalCover inst hconn 𝒞 := by
  rw [isSbrpWscpIlpFeasible_iff, isMultiModalCover_iff]
  refine ⟨fun ⟨_, hsupp, hcov⟩ ↦ ?_, fun ⟨h𝒞, hcov⟩ ↦ ?_⟩
  · have h𝒞 : 𝒞 ⊆ feasibleTrips inst hconn := fun τ hτ ↦ by_contra fun hn ↦ by
      have h0 := hsupp τ hn; rw [tripIndicator_of_mem hτ] at h0; norm_num at h0
    refine ⟨h𝒞, fun s ↦ ?_⟩
    have h1 := hcov s; rw [sum_filter_tripIndicator inst hconn h𝒞 s] at h1
    obtain ⟨τ, hτ⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (by exact_mod_cast h1))
    exact ⟨τ, (Finset.mem_filter.mp hτ).1, (Finset.mem_filter.mp hτ).2⟩
  · refine ⟨fun τ ↦ by classical exact if h : τ ∈ 𝒞 then tripIndicator_of_mem h ▸ isBinary_one
        else tripIndicator_of_notMem h ▸ isBinary_zero,
      fun τ hτ ↦ tripIndicator_of_notMem fun h ↦ hτ (h𝒞 h), fun s ↦ ?_⟩
    rw [sum_filter_tripIndicator inst hconn h𝒞 s]; obtain ⟨τ, hτ, hsτ⟩ := hcov s
    exact_mod_cast (Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hsτ⟩⟩ :
      1 ≤ (𝒞.filter fun τ' ↦ s ∈ τ'.studentsSet).card)

theorem isSbrpWsppIlpFeasible_tripIndicator_iff (𝒞 : Finset (SbrpTrip Student AltMode)) :
    IsSbrpWsppIlpFeasible inst hconn (tripIndicator 𝒞) ↔ IsMultiModalPartition inst hconn 𝒞 := by
  refine ⟨fun h ↦ ?_, fun hpart ↦ ?_⟩
  · have hcov := (isSbrpWscpIlpFeasible_tripIndicator_iff inst hconn 𝒞).mp
      ⟨h.1, h.2.1, fun s ↦ (h.2.2 s).ge⟩
    have h𝒞 := ((isMultiModalCover_iff inst hconn 𝒞).mp hcov).1
    refine ⟨hcov, fun τ₁ h₁ τ₂ h₂ hne ↦ Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_⟩
    have heq := h.2.2 s; rw [sum_filter_tripIndicator inst hconn h𝒞 s] at heq
    have hc1 : (𝒞.filter fun τ ↦ s ∈ τ.studentsSet).card = 1 := by exact_mod_cast heq
    classical
    have h2 : 2 ≤ (𝒞.filter fun τ ↦ s ∈ τ.studentsSet).card := (Finset.card_pair hne).symm.trans_le
      (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨h₁, hs₁⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨h₂, hs₂⟩)⟩))
    omega
  · have hw := (isSbrpWscpIlpFeasible_tripIndicator_iff inst hconn 𝒞).mpr hpart.1
    obtain ⟨h𝒞, hcov⟩ := (isMultiModalCover_iff inst hconn 𝒞).mp hpart.1
    refine ⟨hw.1, hw.2.1, fun s ↦ ?_⟩
    rw [sum_filter_tripIndicator inst hconn h𝒞 s]; obtain ⟨τ₀, hτ₀, hsτ₀⟩ := hcov s
    have hfilt : 𝒞.filter (fun τ ↦ s ∈ τ.studentsSet) = {τ₀} := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hτ, hsτ⟩ ↦ by_contra fun hne ↦
          Finset.disjoint_left.mp (hpart.2 τ hτ τ₀ hτ₀ hne) hsτ hsτ₀,
        fun heq ↦ heq ▸ ⟨hτ₀, hsτ₀⟩⟩
    rw [hfilt, Finset.card_singleton]; norm_num

theorem isFleetCappedSbrpWscpIlpFeasible_tripIndicator_iff [Fintype Bus]
    (𝒞 : Finset (SbrpTrip Student AltMode)) :
    IsFleetCappedSbrpWscpIlpFeasible inst hconn (tripIndicator 𝒞) ↔
      IsFleetCappedMultiModalCover inst hconn 𝒞 := by
  rw [isFleetCappedSbrpWscpIlpFeasible_iff, isFleetCappedMultiModalCover_iff,
    isSbrpWscpIlpFeasible_tripIndicator_iff]
  exact and_congr_right fun h ↦ by
    rw [sum_feasibleBusTrips_tripIndicator inst hconn ((isMultiModalCover_iff inst hconn 𝒞).mp h).1]
    exact Nat.cast_le

theorem isFleetCappedSbrpWsppIlpFeasible_tripIndicator_iff [Fintype Bus]
    (𝒞 : Finset (SbrpTrip Student AltMode)) :
    IsFleetCappedSbrpWsppIlpFeasible inst hconn (tripIndicator 𝒞) ↔
      IsFleetCappedMultiModalPartition inst hconn 𝒞 := by
  rw [isFleetCappedSbrpWsppIlpFeasible_iff, isFleetCappedMultiModalPartition_iff,
    isSbrpWsppIlpFeasible_tripIndicator_iff]
  exact and_congr_right fun h ↦ by
    rw [sum_feasibleBusTrips_tripIndicator inst hconn
      ((isMultiModalCover_iff inst hconn 𝒞).mp h.1).1]
    exact Nat.cast_le

end ClaimsAndReduction

/-! ### Sharpness and intended-domain non-vacuity witnesses -/

section WeakMonoWitness

attribute [local instance] cliqueCounterexampleQuiver

/-- Shortest-path distance/time table of a strongly connected `Fin 4` Y-junction road network
(`0 → 1 → 3`, `2 → 1 → 3`, `3 → 0`, `3 → 2`, unit arc weights). Student `1` lies on shortest
paths from both `0` and `2` to school `3` with zero detour. -/
def yJunctionDist (u v : Fin 4) : ℝ :=
  match u.1, v.1 with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 1
  | 2, 0 => 3 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 1 | _, _ => 0

private lemma yJunctionDist_triangle (u v w : Fin 4) :
    yJunctionDist u w ≤ yJunctionDist u v + yJunctionDist v w := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> norm_num [yJunctionDist]

/-- Strongly connected `Fin 4` Y-junction road network with strictly positive off-diagonal
distances and travel times. -/
def yJunctionRoadNetwork : RoadNetwork (Fin 4) where
  arcDist {u v} _ := yJunctionDist u v
  arcTime {u v} _ := yJunctionDist u v
  arcDist_nonneg {u v} _ := by fin_cases u <;> fin_cases v <;> norm_num [yJunctionDist]
  arcTime_nonneg {u v} _ := by fin_cases u <;> fin_cases v <;> norm_num [yJunctionDist]

private lemma yJunctionRoadNetwork_roadDist (u v : Fin 4) :
    yJunctionRoadNetwork.roadDist isStronglyConnected_cliqueCounterexampleQuiver u v =
      yJunctionDist u v := by
  by_cases huv : u = v
  · subst huv; rw [RoadNetwork.roadDist_self]; fin_cases u <;> norm_num [yJunctionDist]
  · let e : u ⟶ v := ⟨(cliqueCounterexampleAdj_eq_true u v).mpr huv⟩
    have hupper : yJunctionRoadNetwork.roadDist
        isStronglyConnected_cliqueCounterexampleQuiver u v ≤ yJunctionDist u v :=
      (yJunctionRoadNetwork.roadDist_le_addWeight
        isStronglyConnected_cliqueCounterexampleQuiver e.toPath).trans_eq (by
          simp [Quiver.Hom.toPath, yJunctionRoadNetwork])
    have hπ : Quiver.IsFeasiblePotential yJunctionRoadNetwork.arcDist (yJunctionDist u) := by
      intro a b _
      have htri := yJunctionDist_triangle u a b
      change yJunctionDist u b - yJunctionDist u a ≤ yJunctionDist a b
      linarith
    have hlower : yJunctionDist u v ≤ yJunctionRoadNetwork.roadDist
        isStronglyConnected_cliqueCounterexampleQuiver u v := by
      have h0 : yJunctionDist u u = 0 := by fin_cases u <;> norm_num [yJunctionDist]
      simpa [h0] using yJunctionRoadNetwork.sub_le_roadDist_of_isFeasiblePotential
        isStronglyConnected_cliqueCounterexampleQuiver hπ u v
    linarith

private lemma yJunctionRoadNetwork_roadTime (u v : Fin 4) :
    yJunctionRoadNetwork.roadTime isStronglyConnected_cliqueCounterexampleQuiver u v =
      yJunctionDist u v := by
  by_cases huv : u = v
  · subst huv; rw [RoadNetwork.roadTime_self]; fin_cases u <;> norm_num [yJunctionDist]
  · let e : u ⟶ v := ⟨(cliqueCounterexampleAdj_eq_true u v).mpr huv⟩
    have hupper : yJunctionRoadNetwork.roadTime
        isStronglyConnected_cliqueCounterexampleQuiver u v ≤ yJunctionDist u v :=
      (yJunctionRoadNetwork.roadTime_le_addWeight
        isStronglyConnected_cliqueCounterexampleQuiver e.toPath).trans_eq (by
          simp [Quiver.Hom.toPath, yJunctionRoadNetwork])
    have hπ : Quiver.IsFeasiblePotential yJunctionRoadNetwork.arcTime (yJunctionDist u) := by
      intro a b _
      have htri := yJunctionDist_triangle u a b
      change yJunctionDist u b - yJunctionDist u a ≤ yJunctionDist a b
      linarith
    have hlower : yJunctionDist u v ≤ yJunctionRoadNetwork.roadTime
        isStronglyConnected_cliqueCounterexampleQuiver u v := by
      have h0 : yJunctionDist u u = 0 := by fin_cases u <;> norm_num [yJunctionDist]
      simpa [h0] using yJunctionRoadNetwork.sub_le_roadTime_of_isFeasiblePotential
        isStronglyConnected_cliqueCounterexampleQuiver hπ u v
    linarith

/-- Strictly-positive-cost SSRP instance on `yJunctionRoadNetwork` with distinct student
residences `0, 1, 2`, school `3`, `capacity = 3`, `maxTravelTime = 2`, `busFixedCost = 10`,
`busPerMileCost = 1`, and `altPerMileCost = 100`. -/
def yJunctionSbrpInstance : SbrpInstance (Fin 4) (Fin 3) (Fin 1) (Fin 1) where
  road := yJunctionRoadNetwork
  studentLoc s := s.castSucc
  stops := ∅
  depot := 0
  school := 3
  capacity := 3
  maxTravelTime := 2
  stopDelay _ := 0
  stopDelay_nonneg _ := le_rfl
  maxWalkDist _ := 0
  busFixedCost := 10
  busPerMileCost := 1
  altPerMileCost _ := 100

/-- Separating witness for Note 3a: even when all cost coefficients (`10, 1, 100`) and
off-diagonal road distances/times are strictly positive and student residences are distinct,
`{.bus {0, 1}, .bus {1, 2}}` attains the optimal multi-modal cover cost `24` while overlapping at
student `1` (because student `1` lies on shortest paths `0 → 1 → 3` and `2 → 1 → 3`). -/
theorem exists_optimal_sbrpCover_not_partition_of_weakMono :
    let inst := yJunctionSbrpInstance
    let 𝒞 : Finset (SbrpTrip (Fin 3) (Fin 1)) := {.bus {0, 1}, .bus {1, 2}}
    let hc := isStronglyConnected_cliqueCounterexampleQuiver
    0 < inst.busFixedCost ∧ 0 < inst.busPerMileCost ∧ (∀ a, 0 < inst.altPerMileCost a) ∧
      Function.Injective inst.studentLoc ∧
      IsSetCostMonotone (busTripCost inst hc) (feasibleBusTrips inst hc) ∧
      IsMultiModalCover inst hc 𝒞 ∧ optMultiModalCoverCost inst hc = (24 : ℝ) ∧
      multiModalTripCost inst hc 𝒞 = 24 ∧ ¬ IsMultiModalPartition inst hc 𝒞 := by
  intro inst 𝒞 hc
  have rd := @yJunctionRoadNetwork_roadDist
  have rt := @yJunctionRoadNetwork_roadTime
  have hperm01 : List.Perm [(0 : Fin 3), 1] ({0, 1} : Finset (Fin 3)).toList :=
    perm_toList_iff.mpr ⟨by decide, fun s ↦ by fin_cases s <;> simp⟩
  have hperm21 : List.Perm [(2 : Fin 3), 1] ({1, 2} : Finset (Fin 3)).toList :=
    perm_toList_iff.mpr ⟨by decide, fun s ↦ by fin_cases s <;> simp⟩
  have hdel : ∀ P : Finset (Fin 3), busTripDelay inst P = 0 :=
    fun P ↦ busTripDelay_eq_zero inst fun _ _ ↦ rfl
  have htime01 : busTripTime inst hc {0, 1} ≤ 2 := by
    rw [busTripTime_def, hdel, add_zero]
    refine (minOpenRouteCost_le_openRouteCost _ _ _ hperm01).trans_eq ?_
    change yJunctionRoadNetwork.roadTime hc 0 1 + yJunctionRoadNetwork.roadTime hc 1 3 = 2
    rw [rt, rt]; norm_num [yJunctionDist]
  have htime12 : busTripTime inst hc {1, 2} ≤ 2 := by
    rw [busTripTime_def, hdel, add_zero]
    refine (minOpenRouteCost_le_openRouteCost _ _ _ hperm21).trans_eq ?_
    change yJunctionRoadNetwork.roadTime hc 2 1 + yJunctionRoadNetwork.roadTime hc 1 3 = 2
    rw [rt, rt]; norm_num [yJunctionDist]
  have hfeas01 : IsBusTripFeasible inst hc {0, 1} :=
    ⟨⟨0, by decide⟩, htime01, by change ({0, 1} : Finset (Fin 3)).card ≤ 3; decide⟩
  have hfeas12 : IsBusTripFeasible inst hc {1, 2} :=
    ⟨⟨1, by decide⟩, htime12, by change ({1, 2} : Finset (Fin 3)).card ≤ 3; decide⟩
  have hdist01 : busTripDist inst hc {0, 1} = 2 := le_antisymm
    (by
      rw [busTripDist_def]
      refine (minOpenRouteCost_le_openRouteCost _ _ _ hperm01).trans_eq ?_
      change yJunctionRoadNetwork.roadDist hc 0 1 + yJunctionRoadNetwork.roadDist hc 1 3 = 2
      rw [rd, rd]; norm_num [yJunctionDist])
    (by
      have h0 := busTripDist_mono inst hc (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1})
      rw [busTripDist_singleton] at h0
      change yJunctionRoadNetwork.roadDist hc 0 3 ≤ _ at h0
      rw [rd] at h0; simpa [yJunctionDist] using h0)
  have hdist12 : busTripDist inst hc {1, 2} = 2 := le_antisymm
    (by
      rw [busTripDist_def]
      refine (minOpenRouteCost_le_openRouteCost _ _ _ hperm21).trans_eq ?_
      change yJunctionRoadNetwork.roadDist hc 2 1 + yJunctionRoadNetwork.roadDist hc 1 3 = 2
      rw [rd, rd]; norm_num [yJunctionDist])
    (by
      have h2 := busTripDist_mono inst hc (by decide : ({2} : Finset (Fin 3)) ⊆ {1, 2})
      rw [busTripDist_singleton] at h2
      change yJunctionRoadNetwork.roadDist hc 2 3 ≤ _ at h2
      rw [rd] at h2; simpa [yJunctionDist] using h2)
  have hcov𝒞 : IsMultiModalCover inst hc 𝒞 := by
    simp only [isMultiModalCover_iff, 𝒞, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      bus_mem_feasibleTrips_iff]
    exact ⟨⟨hfeas01, hfeas12⟩, fun s ↦ by fin_cases s <;>
      [exact ⟨.bus {0, 1}, by simp, by decide⟩; exact ⟨.bus {0, 1}, by simp, by decide⟩;
       exact ⟨.bus {1, 2}, by simp, by decide⟩]⟩
  have hcost𝒞 : multiModalTripCost inst hc 𝒞 = 24 := by
    rw [multiModalTripCost_apply, Finset.sum_pair (by decide), tripCost_bus, tripCost_bus,
      busTripCost_apply, busTripCost_apply, hdist01, hdist12]
    change (10 : ℝ) + 1 * 2 + (10 + 1 * 2) = 24; norm_num
  have htime02 : (5 : ℝ) ≤ busTripTime inst hc {0, 2} := by
    obtain ⟨l, hlperm, hleq⟩ := exists_perm_minOpenRouteCost
      (inst.road.roadTime hc) inst.studentLoc inst.school ({0, 2} : Finset (Fin 3))
    rw [busTripTime_def, hleq, hdel, add_zero]
    have hlen : l.length = 2 := by
      rw [hlperm.length_eq, Finset.length_toList]; decide
    rcases List.length_eq_two.mp hlen with ⟨a, b, rfl⟩
    have hmem := (perm_toList_iff.mp hlperm).2
    have hnd := (perm_toList_iff.mp hlperm).1
    have ha : a = 0 ∨ a = 2 := by
      have := (hmem a).mp (by simp); simpa using this
    have hb : b = 0 ∨ b = 2 := by
      have := (hmem b).mp (by simp); simpa using this
    have hab : a ≠ b := by simpa using hnd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · change 5 ≤ yJunctionRoadNetwork.roadTime hc 0 2 + yJunctionRoadNetwork.roadTime hc 2 3
      rw [rt, rt]; norm_num [yJunctionDist]
    · change 5 ≤ yJunctionRoadNetwork.roadTime hc 2 0 + yJunctionRoadNetwork.roadTime hc 0 3
      rw [rt, rt]; norm_num [yJunctionDist]
    · exact absurd rfl hab
  have hfix0 : (0 : ℝ) ≤ inst.busFixedCost := by change (0 : ℝ) ≤ 10; norm_num
  have hper0 : (0 : ℝ) ≤ inst.busPerMileCost := by change (0 : ℝ) ≤ 1; norm_num
  have halt0 : ∀ a, (0 : ℝ) ≤ inst.altPerMileCost a := fun _ ↦ by change (0 : ℝ) ≤ 100; norm_num
  have hlow : ((24 : ℝ) : WithTop ℝ) ≤ optMultiModalCoverCost inst hc :=
    (le_optMultiModalCoverCost_iff inst hc _).mpr fun 𝒞' h𝒞' ↦ by
      obtain ⟨h𝒞'sub, h𝒞'cov⟩ := (isMultiModalCover_iff inst hc 𝒞').mp h𝒞'
      obtain ⟨τ₀, hτ₀, h0⟩ := h𝒞'cov 0
      obtain ⟨τ₂, hτ₂, h2⟩ := h𝒞'cov 2
      have hne : τ₀ ≠ τ₂ := fun heq ↦ by
        subst heq
        rcases (mem_feasibleTrips inst hc).mp (h𝒞'sub hτ₀) with ⟨P, hP, rfl⟩ | ⟨s, _, rfl⟩
        · have hsub02 : ({0, 2} : Finset (Fin 3)) ⊆ P :=
            Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h2⟩
          have h5 : (5 : ℝ) ≤ busTripTime inst hc P :=
            htime02.trans (busTripTime_mono inst hc hsub02)
          have hle2 : busTripTime inst hc P ≤ 2 := hP.time_le
          linarith
        · have hs0 : s = 0 := (Finset.mem_singleton.mp h0).symm
          have hs2 : s = 2 := (Finset.mem_singleton.mp h2).symm
          exact absurd (hs0.symm.trans hs2) (by decide)
      have hcost0 : (12 : ℝ) ≤ tripCost inst hc τ₀ := by
        cases τ₀ with
        | bus P =>
          change (0 : Fin 3) ∈ P at h0
          have hle := busTripCost_mono inst hc hper0 (Finset.singleton_subset_iff.mpr h0)
          have h0c : busTripCost inst hc {0} = 12 := by
            rw [busTripCost_apply, busTripDist_singleton]
            change (10 : ℝ) + 1 * yJunctionRoadNetwork.roadDist hc 0 3 = 12
            rw [rd]; norm_num [yJunctionDist]
          linarith [tripCost_bus inst hc P]
        | alt s _ =>
          have hs0 : s = 0 := (Finset.mem_singleton.mp h0).symm; subst hs0
          change (12 : ℝ) ≤ 100 * yJunctionRoadNetwork.roadDist hc 0 3
          rw [rd]; norm_num [yJunctionDist]
      have hcost2 : (12 : ℝ) ≤ tripCost inst hc τ₂ := by
        cases τ₂ with
        | bus P =>
          change (2 : Fin 3) ∈ P at h2
          have hle := busTripCost_mono inst hc hper0 (Finset.singleton_subset_iff.mpr h2)
          have h2c : busTripCost inst hc {2} = 12 := by
            rw [busTripCost_apply, busTripDist_singleton]
            change (10 : ℝ) + 1 * yJunctionRoadNetwork.roadDist hc 2 3 = 12
            rw [rd]; norm_num [yJunctionDist]
          linarith [tripCost_bus inst hc P]
        | alt s _ =>
          have hs2 : s = 2 := (Finset.mem_singleton.mp h2).symm; subst hs2
          change (12 : ℝ) ≤ 100 * yJunctionRoadNetwork.roadDist hc 2 3
          rw [rd]; norm_num [yJunctionDist]
      have hpair_le :
          tripCost inst hc τ₀ + tripCost inst hc τ₂ ≤ multiModalTripCost inst hc 𝒞' := by
        rw [multiModalTripCost_apply, ← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset_iff.mpr ⟨hτ₀, Finset.singleton_subset_iff.mpr hτ₂⟩)
          fun τ _ _ ↦ tripCost_nonneg inst hc hfix0 hper0 halt0 τ
      exact WithTop.coe_le_coe.mpr (by linarith)
  refine ⟨by change (0 : ℝ) < 10; norm_num, by change (0 : ℝ) < 1; norm_num,
    fun _ ↦ by change (0 : ℝ) < 100; norm_num, Fin.castSucc_injective 3,
    isSetCostMonotone_busTripCost inst hc hper0, hcov𝒞,
    le_antisymm ((optTripCost_le inst hc hcov𝒞.1 hcov𝒞).trans_eq (by rw [hcost𝒞])) hlow,
    hcost𝒞, fun hpart ↦ Finset.disjoint_left.mp
      (hpart.2 (.bus {0, 1}) (by simp [𝒞]) (.bus {1, 2}) (by simp [𝒞]) (by decide))
      (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
      (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))⟩

end WeakMonoWitness

section SampleNetworkWitnesses

attribute [local instance] sampleRoadQuiver

/-- Concrete five-vertex SSRP instance with unit capacity and single-bus fleet, separating
unconstrained multi-modal covering from fleet-capped routing. -/
def sampleSbrpFleetCapInstance : SbrpInstance (Fin 5) (Fin 2) (Fin 1) (Fin 1) :=
  { sampleSbrpInstance with
    capacity := 1, busFixedCost := 10, busPerMileCost := 1, altPerMileCost := fun _ ↦ 100 }

/-- Separating witness: unconstrained optimum `29` (using `2` buses) violates `|Bus| = 1` and
strictly beats the fleet-capped optimum `316`. -/
theorem exists_corollary1_violates_fleet_cap :
    let I := sampleSbrpFleetCapInstance; let hc := isStronglyConnected_sampleRoadQuiver
    optMultiModalCoverCost I hc = (29 : ℝ) ∧ optFleetCappedPartitionCost I hc = (316 : ℝ) ∧
      optMultiModalCoverCost I hc < optFleetCappedPartitionCost I hc := by
  intro I hc; have rd := @sampleRoadNetwork_roadDist; have rt := @sampleRoadNetwork_roadTime
  have hcosts : tripCost I hc (.bus {0}) = 16 ∧ tripCost I hc (.bus {1}) = 13 ∧
      tripCost I hc (.alt 0 0) = 600 ∧ tripCost I hc (.alt 1 0) = 300 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [tripCost_bus, tripCost_alt, busTripCost_apply,
      altTripCost_apply, busTripDist_singleton, altTripDist_def]
    · change 10 + 1 * sampleRoadNetwork.roadDist hc 1 4 = 16; rw [rd]; norm_num
    · change 10 + 1 * sampleRoadNetwork.roadDist hc 2 4 = 13; rw [rd]; norm_num
    · change 100 * sampleRoadNetwork.roadDist hc 1 4 = 600; rw [rd]; norm_num
    · change 100 * sampleRoadNetwork.roadDist hc 2 4 = 300; rw [rd]; norm_num
  have hfeas : IsBusTripFeasible I hc {0} ∧ IsBusTripFeasible I hc {1} := by
    refine ⟨?_, ?_⟩ <;> rw [isBusTripFeasible_singleton_iff]
    · have hdel0 : I.stopDelay (I.studentLoc 0) = 0 := by
        simp [I, sampleSbrpFleetCapInstance]
      rw [hdel0, add_zero]
      change sampleRoadNetwork.roadTime hc 1 4 ≤ 8 ∧ 1 ≤ 1; rw [rt]; norm_num
    · have hdel1 : I.stopDelay (I.studentLoc 1) = 0 := by
        simp [I, sampleSbrpFleetCapInstance]
      rw [hdel1, add_zero]
      change sampleRoadNetwork.roadTime hc 2 4 ≤ 8 ∧ 1 ≤ 1; rw [rt]; norm_num
  have hnn := tripCost_nonneg I hc (by change (0 : ℝ) ≤ 10; norm_num)
    (by change (0 : ℝ) ≤ 1; norm_num) (fun _ ↦ by change (0 : ℝ) ≤ 100; norm_num)
  have hbound : ∀ 𝒞, IsMultiModalCover I hc 𝒞 → (29 : ℝ) ≤ multiModalTripCost I hc 𝒞 ∧
      (busTripCount 𝒞 ≤ 1 → (316 : ℝ) ≤ multiModalTripCost I hc 𝒞) := fun 𝒞 h𝒞 ↦ by
    obtain ⟨h𝒞sub, h𝒞cov⟩ := (isMultiModalCover_iff I hc 𝒞).mp h𝒞
    have htrip : ∀ {τ : SbrpTrip (Fin 2) (Fin 1)}, τ ∈ feasibleTrips I hc →
        ((0 : Fin 2) ∈ τ.studentsSet → τ = .bus {0} ∨ τ = .alt 0 0) ∧
        ((1 : Fin 2) ∈ τ.studentsSet → τ = .bus {1} ∨ τ = .alt 1 0) := fun hτ ↦ by
      rcases (mem_feasibleTrips I hc).mp hτ with ⟨P, hP, rfl⟩ | ⟨s, a, rfl⟩
      · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hP.card_le hP.nonempty.card_pos)
        fin_cases s <;> exact ⟨by simp, by simp⟩
      · fin_cases a; fin_cases s <;> exact ⟨by simp, by simp⟩
    obtain ⟨τ₀, hτ₀, h0⟩ := h𝒞cov 0; obtain ⟨τ₁, hτ₁, h1⟩ := h𝒞cov 1
    have hp : τ₀ ≠ τ₁ → tripCost I hc τ₀ + tripCost I hc τ₁ ≤ multiModalTripCost I hc 𝒞 :=
      fun hne ↦ by
        rw [multiModalTripCost_apply, ← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset_iff.mpr ⟨hτ₀, Finset.singleton_subset_iff.mpr hτ₁⟩)
          fun τ _ _ ↦ hnn τ
    rcases (htrip (h𝒞sub hτ₀)).1 h0 with rfl | rfl <;>
      rcases (htrip (h𝒞sub hτ₁)).2 h1 with rfl | rfl
    · refine ⟨by linarith [hp (by decide), hcosts.1, hcosts.2.1], fun hle1 ↦ ?_⟩
      have h2 : 2 ≤ busTripCount 𝒞 :=
        (by decide : busTripCount ({.bus {0}, .bus {1}} :
          Finset (SbrpTrip (Fin 2) (Fin 1))) = 2).symm.trans_le (busTripCount_mono
            (Finset.insert_subset_iff.mpr ⟨hτ₀, Finset.singleton_subset_iff.mpr hτ₁⟩))
      omega
    all_goals exact ⟨by linarith [hp (by decide), hcosts.1, hcosts.2.1, hcosts.2.2.1, hcosts.2.2.2],
      fun _ ↦ by linarith [hp (by decide), hcosts.1, hcosts.2.1, hcosts.2.2.1, hcosts.2.2.2]⟩
  let 𝒞₂ : Finset (SbrpTrip (Fin 2) (Fin 1)) := {.bus {0}, .bus {1}}
  let D₁ : Finset (SbrpTrip (Fin 2) (Fin 1)) := {.bus {0}, .alt 1 0}
  have hcov₂ : IsMultiModalCover I hc 𝒞₂ := by
    simp only [isMultiModalCover_iff, 𝒞₂, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      bus_mem_feasibleTrips_iff]
    exact ⟨hfeas, fun s ↦ by fin_cases s <;> [exact ⟨.bus {0}, by simp, by decide⟩;
      exact ⟨.bus {1}, by simp, by decide⟩]⟩
  have hpart₁ : IsFleetCappedMultiModalPartition I hc D₁ := by
    simp only [isFleetCappedMultiModalPartition_iff, isMultiModalPartition_iff,
      isMultiModalCover_iff, D₁, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      bus_mem_feasibleTrips_iff]
    refine ⟨⟨⟨⟨hfeas.1, alt_mem_feasibleTrips I hc 1 0⟩, fun s ↦ by fin_cases s <;>
        [exact ⟨.bus {0}, by simp, by decide⟩; exact ⟨.alt 1 0, by simp, by decide⟩]⟩,
      fun τ₁ h₁ τ₂ h₂ hne ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
          first | exact absurd rfl hne | decide⟩,
      by change busTripCount ({.bus {0}, .alt 1 0} : Finset (SbrpTrip (Fin 2) (Fin 1))) ≤ 1; decide⟩
  have hunc : optMultiModalCoverCost I hc = (29 : ℝ) := le_antisymm
    ((optTripCost_le I hc hcov₂.1 hcov₂).trans_eq <| congrArg _ <| by
      rw [multiModalTripCost_apply, Finset.sum_pair (by decide), hcosts.1, hcosts.2.1]; norm_num)
    ((le_optMultiModalCoverCost_iff I hc _).mpr fun 𝒞 h𝒞 ↦
      WithTop.coe_le_coe.mpr (hbound 𝒞 h𝒞).1)
  have hcap : optFleetCappedPartitionCost I hc = (316 : ℝ) := le_antisymm
    ((optTripCost_le I hc ((isMultiModalCover_iff I hc D₁).mp hpart₁.1.1).1 hpart₁).trans_eq <|
      congrArg _ <| by
        rw [multiModalTripCost_apply, Finset.sum_pair (by decide), hcosts.1, hcosts.2.2.2]
        norm_num)
    ((le_optFleetCappedPartitionCost_iff I hc _).mpr fun D hD ↦
      WithTop.coe_le_coe.mpr ((hbound D hD.1.1).2 (by simpa [Fintype.card_fin] using hD.2)))
  exact ⟨hunc, hcap, by rw [hunc, hcap]; exact WithTop.coe_lt_coe.mpr (by norm_num)⟩

/-- Joint intended-domain non-vacuity witness on `sampleSbrpInstance` with common optimal cost
`112` attained by `{.bus Finset.univ}`. -/
theorem sampleSbrpInstance_setCoverReduction_witness :
    let I := sampleSbrpInstance; let hc := isStronglyConnected_sampleRoadQuiver
    let D : Finset (SbrpTrip (Fin 2) (Fin 1)) := {.bus Finset.univ}
    IsNonemptyDownwardClosed (feasibleBusTrips I hc) ∧
      IsSetCostMonotone (busTripCost I hc) (feasibleBusTrips I hc) ∧
      IsFleetCappedMultiModalPartition I hc D ∧ multiModalTripCost I hc D = 112 ∧
      optMultiModalPartitionCost I hc = (112 : ℝ) ∧ optMultiModalCoverCost I hc = (112 : ℝ) ∧
      optFleetCappedPartitionCost I hc = (112 : ℝ) := by
  intro I hc D; have rd := @sampleRoadNetwork_roadDist; have rt := @sampleRoadNetwork_roadTime
  have hfix : 0 ≤ I.busFixedCost := by change (0 : ℝ) ≤ 100; norm_num
  have hper : 0 ≤ I.busPerMileCost := by change (0 : ℝ) ≤ 2; norm_num
  have halt : ∀ a, 0 ≤ I.altPerMileCost a := fun _ ↦ by change (0 : ℝ) ≤ 20; norm_num
  have hperm : List.Perm [(0 : Fin 2), 1] (Finset.univ : Finset (Fin 2)).toList :=
    perm_toList_iff.mpr ⟨by decide, fun s ↦ by fin_cases s <;> simp⟩
  have hfeas : IsBusTripFeasible I hc Finset.univ :=
    ⟨⟨0, Finset.mem_univ 0⟩, by
      have hdel : busTripDelay I Finset.univ = 0 :=
        busTripDelay_eq_zero I fun s _ ↦ by fin_cases s <;> simp [I]
      rw [busTripTime_def, hdel, add_zero]
      refine (minOpenRouteCost_le_openRouteCost _ _ _ hperm).trans_eq ?_
      change sampleRoadNetwork.roadTime hc 1 2 + sampleRoadNetwork.roadTime hc 2 4 = 8
      rw [rt, rt]; norm_num, by change (Finset.univ : Finset (Fin 2)).card ≤ 3; decide⟩
  have hdist : busTripDist I hc Finset.univ = 6 := le_antisymm
    (by rw [busTripDist_def]; refine (minOpenRouteCost_le_openRouteCost _ _ _ hperm).trans_eq ?_
        change sampleRoadNetwork.roadDist hc 1 2 + sampleRoadNetwork.roadDist hc 2 4 = 6
        rw [rd, rd]; norm_num)
    (by have h0 := busTripDist_mono I hc (Finset.singleton_subset_iff.mpr (Finset.mem_univ 0))
        rw [busTripDist_singleton] at h0; change sampleRoadNetwork.roadDist hc 1 4 ≤ _ at h0
        rw [rd] at h0; exact h0)
  have hpart : IsFleetCappedMultiModalPartition I hc D := by
    simp only [isFleetCappedMultiModalPartition_iff, isMultiModalPartition_iff,
      isMultiModalCover_iff, D, Finset.singleton_subset_iff, bus_mem_feasibleTrips_iff]
    exact ⟨⟨⟨hfeas, fun s ↦ ⟨.bus Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ s⟩⟩,
      fun _ h₁ _ h₂ hne ↦ absurd ((Finset.mem_singleton.mp h₁).trans
        (Finset.mem_singleton.mp h₂).symm) hne⟩,
      by change busTripCount ({.bus Finset.univ} : Finset (SbrpTrip (Fin 2) (Fin 1))) ≤ 1; decide⟩
  have hcostD : multiModalTripCost I hc D = 112 := by
    simp only [D, multiModalTripCost_apply, Finset.sum_singleton, tripCost_bus, busTripCost_apply,
      hdist]; change (100 : ℝ) + 2 * 6 = 112; norm_num
  have hlow : ((112 : ℝ) : WithTop ℝ) ≤ optMultiModalCoverCost I hc :=
    (le_optMultiModalCoverCost_iff I hc _).mpr fun 𝒞 h𝒞 ↦ by
      obtain ⟨τ₀, hτ₀, h0⟩ := ((isMultiModalCover_iff I hc 𝒞).mp h𝒞).2 0
      have hτ₀_ge : (112 : ℝ) ≤ tripCost I hc τ₀ := by
        cases τ₀ with
        | bus P =>
          change (0 : Fin 2) ∈ P at h0
          have hle := busTripCost_mono I hc hper (Finset.singleton_subset_iff.mpr h0)
          have h0c : busTripCost I hc {0} = 112 := by
            rw [busTripCost_apply, busTripDist_singleton]
            change (100 : ℝ) + 2 * sampleRoadNetwork.roadDist hc 1 4 = 112; rw [rd]; norm_num
          linarith [tripCost_bus I hc P]
        | alt s _ =>
          have hs0 : s = 0 := (Finset.mem_singleton.mp h0).symm; subst hs0
          change (112 : ℝ) ≤ 20 * sampleRoadNetwork.roadDist hc 1 4; rw [rd]; norm_num
      exact WithTop.coe_le_coe.mpr
        (hτ₀_ge.trans (Finset.single_le_sum (fun τ _ ↦ tripCost_nonneg I hc hfix hper halt τ) hτ₀))
  have heq_cp := optMultiModalPartitionCost_eq_optMultiModalCoverCost I hc hfix hper halt
  have hpart_le_cap : optMultiModalPartitionCost I hc ≤ optFleetCappedPartitionCost I hc :=
    (le_optFleetCappedPartitionCost_iff I hc _).mpr fun _ h ↦
      optTripCost_le I hc ((isMultiModalCover_iff I hc _).mp h.1.1).1 h.1
  have hcap_le : optFleetCappedPartitionCost I hc ≤ (112 : ℝ) :=
    (optTripCost_le I hc ((isMultiModalCover_iff I hc D).mp hpart.1.1).1 hpart).trans_eq
      (by rw [hcostD])
  have hcov_eq := le_antisymm (heq_cp.symm.trans_le (hpart_le_cap.trans hcap_le)) hlow
  have hpart_eq := heq_cp.trans hcov_eq
  exact ⟨isNonemptyDownwardClosed_feasibleBusTrips I hc, isSetCostMonotone_busTripCost I hc hper,
    hpart, hcostD, hpart_eq, hcov_eq, le_antisymm hcap_le (hpart_eq ▸ hpart_le_cap)⟩

end SampleNetworkWitnesses

end Papers.arxiv_2009_13468
