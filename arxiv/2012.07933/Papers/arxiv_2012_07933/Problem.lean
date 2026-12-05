module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933v2,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Online Resource Allocation with Stochastic Resource Consumption: Problem Formulation

This file formalizes the problem formulation, linear-programming prophet upper bound, sub-LPs,
and structural assumptions from Sections 2–4 of Jiang and Zhang (`arXiv:2012.07933v2`).

## Main declarations

* `Request`, `SamplePath`, `arrivalMeasure`: request pairs `(r, d)` and i.i.d. arrival law.
* `IsOfflineFeasible`, `binaryAssignMatrix`, `offlineOptVal`, `optAssign`, `offlineOptSol`,
  `expectedOfflineVal`: the hindsight offline integer program (3) and a measurable
  optimal selector.
* `OnlinePolicy`, `prefixPath`, `OnlinePolicy.IsFeasible`, `policyReward`,
  `expectedPolicyReward`, `regret`: non-anticipating online policies (1)–(2)
  and regret (4), together with `policyReward_le_offlineOptVal` and `regret_nonneg`.
* `FiniteRewardModel`, `FiniteRewardModel.arrivalMeasure`,
  `FiniteRewardModel.integral_arrivalMeasure`: finite-support reward model (Assumption 1) and
  its request law.
* `IsResourceIndep`: resource-independent reward and unit-weight sizes (Assumption 3).
* `IsLPUBFeasible`, `lpUBObj`, `lpUBVal`: LP prophet upper bound (5).
* `IsSubLPFeasible`, `subLPObj`, `subLPVal`: single-reward sub-LPs (9).

## Source correspondence

* Section 2, equations (1)–(4) (`arXiv:2012.07933v2`).
* Section 3, Assumption 1, equation (5), and equation (9).
* Section 4, Assumption 3.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2012_07933

/-! ### Requests, sample paths, and arrival measures -/

/-- A request arrival `(r, d)` consisting of an `m`-dimensional reward vector `r` and an
`m`-dimensional resource consumption (size) vector `d`. -/
abbrev Request (m : ℕ) : Type := (Fin m → ℝ) × (Fin m → ℝ)

/-- A sample path of `T` sequential requests over `m` resources. -/
abbrev SamplePath (m T : ℕ) : Type := Fin T → Request m

/-- The i.i.d. product arrival measure on `SamplePath m T` induced by a single-request law `ν`. -/
noncomputable def arrivalMeasure {m : ℕ} (ν : Measure (Request m)) (T : ℕ) :
    Measure (SamplePath m T) :=
  Measure.pi (fun _ : Fin T ↦ ν)

/-- Unfolding lemma for `arrivalMeasure`. -/
theorem arrivalMeasure_def {m : ℕ} (ν : Measure (Request m)) (T : ℕ) :
    arrivalMeasure ν T = Measure.pi (fun _ : Fin T ↦ ν) := (rfl)

/-- The product arrival measure `arrivalMeasure ν T` is a probability measure whenever `ν` is. -/
instance instIsProbabilityMeasureArrivalMeasure {m : ℕ} (ν : Measure (Request m))
    [IsProbabilityMeasure ν] (T : ℕ) : IsProbabilityMeasure (arrivalMeasure ν T) := by
  rw [arrivalMeasure_def]
  infer_instance

/-! ### Offline benchmark problem -/

/-- Feasibility predicate for a hindsight decision matrix `x : Fin T → Fin m → ℝ` in the offline
integer program with capacity vector `c` and sample path `I`. -/
def IsOfflineFeasible {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T)
    (x : Fin T → Fin m → ℝ) : Prop :=
  (∀ t j, x t j = 0 ∨ x t j = 1) ∧
    (∀ t, ∑ j, x t j ≤ 1) ∧
    (∀ j, ∑ t, (I t).2 j * x t j ≤ c j)

/-- Characterization of `IsOfflineFeasible`. -/
theorem isOfflineFeasible_iff {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T)
    (x : Fin T → Fin m → ℝ) :
    IsOfflineFeasible c I x ↔
      (∀ t j, x t j = 0 ∨ x t j = 1) ∧
        (∀ t, ∑ j, x t j ≤ 1) ∧
        (∀ j, ∑ t, (I t).2 j * x t j ≤ c j) :=
  (Iff.rfl)

/-- Indicator matrix associated with a resource choice map `a : Fin T → Option (Fin m)`, where
`none` rejects the request and `some j` assigns it to resource `j`. -/
def binaryAssignMatrix {m T : ℕ} (a : Fin T → Option (Fin m)) : Fin T → Fin m → ℝ :=
  fun t j ↦ if a t = some j then 1 else 0

/-- Unfolding lemma for `binaryAssignMatrix`. -/
theorem binaryAssignMatrix_def {m T : ℕ} (a : Fin T → Option (Fin m)) :
    binaryAssignMatrix a = fun t j ↦ if a t = some j then 1 else 0 := (rfl)

/-- Coordinate evaluation of `binaryAssignMatrix`. -/
@[simp, grind =]
theorem binaryAssignMatrix_apply {m T : ℕ} (a : Fin T → Option (Fin m)) (t : Fin T)
    (j : Fin m) :
    binaryAssignMatrix a t j = if a t = some j then 1 else 0 := (rfl)

/-- Every entry of `binaryAssignMatrix a` is `0` or `1`. -/
theorem binaryAssignMatrix_zero_or_one {m T : ℕ} (a : Fin T → Option (Fin m))
    (t : Fin T) (j : Fin m) :
    binaryAssignMatrix a t j = 0 ∨ binaryAssignMatrix a t j = 1 := by
  by_cases h : a t = some j <;> simp [h]

/-- Every entry of `binaryAssignMatrix a` is nonnegative. -/
theorem binaryAssignMatrix_nonneg {m T : ℕ} (a : Fin T → Option (Fin m))
    (t : Fin T) (j : Fin m) :
    0 ≤ binaryAssignMatrix a t j := by
  rcases binaryAssignMatrix_zero_or_one a t j with h | h <;> linarith

/-- Every entry of `binaryAssignMatrix a` is at most `1`. -/
theorem binaryAssignMatrix_le_one {m T : ℕ} (a : Fin T → Option (Fin m))
    (t : Fin T) (j : Fin m) :
    binaryAssignMatrix a t j ≤ 1 := by
  rcases binaryAssignMatrix_zero_or_one a t j with h | h <;> linarith

/-- Each period in `binaryAssignMatrix a` assigns at most one resource. -/
theorem binaryAssignMatrix_sum_le_one {m T : ℕ} (a : Fin T → Option (Fin m)) (t : Fin T) :
    ∑ j, binaryAssignMatrix a t j ≤ 1 := by
  cases h : a t with
  | none => simp [h]
  | some j₀ =>
    rw [Finset.sum_eq_single j₀]
    · simp [h]
    · intro j _ hj
      simp [h, hj.symm]
    · intro hj₀
      exact (hj₀ (Finset.mem_univ j₀)).elim

/-- Distinct resource choice maps induce distinct assignment matrices. -/
theorem binaryAssignMatrix_injective {m T : ℕ} :
    Function.Injective (binaryAssignMatrix (m := m) (T := T)) := by
  intro a b hab
  ext t
  cases ha : a t with
  | none =>
    cases hb : b t with
    | none => rfl
    | some j =>
      have h01 := congr_fun (congr_fun hab t) j
      simp [ha, hb] at h01
  | some j =>
    have h1 := congr_fun (congr_fun hab t) j
    simp only [binaryAssignMatrix_apply, ha, ↓reduceIte] at h1
    cases hb : b t with
    | none => simp [hb] at h1
    | some k =>
      have hk : k = j := by
        by_contra hkj
        simp [hb, hkj] at h1
      rw [hk]

private theorem exists_binaryAssignMatrix_aux {m T : ℕ} {x : Fin T → Fin m → ℝ}
    (hx01 : ∀ t j, x t j = 0 ∨ x t j = 1) (hxsum : ∀ t, ∑ j, x t j ≤ 1) :
    ∃ a : Fin T → Option (Fin m), binaryAssignMatrix a = x := by
  classical
  refine ⟨fun t ↦ if h : ∃ j, x t j = 1 then some h.choose else none, ?_⟩
  ext t j
  simp only [binaryAssignMatrix_apply]
  by_cases h : ∃ k, x t k = 1
  · simp only [h, ↓reduceDIte, Option.some.injEq]
    by_cases hkj : h.choose = j
    · simp only [hkj, ↓reduceIte]
      rw [← hkj, h.choose_spec]
    · simp only [hkj, ↓reduceIte]
      have hj_nonneg : ∀ k : Fin m, 0 ≤ x t k := fun k ↦ by
        rcases hx01 t k with hk | hk <;> linarith
      rcases hx01 t j with hj0 | hj1
      · exact hj0.symm
      · exfalso
        have hsum2 : x t h.choose + x t j ≤ ∑ k, x t k :=
          Finset.add_le_sum (fun k _ ↦ hj_nonneg k)
            (Finset.mem_univ h.choose) (Finset.mem_univ j) hkj
        linarith [h.choose_spec, hxsum t]
  · simp only [h, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
    rcases hx01 t j with hj0 | hj1
    · exact hj0.symm
    · exact (h ⟨j, hj1⟩).elim

/-- Every `{0, 1}` matrix with row sums at most `1` arises from a unique choice map
`Fin T → Option (Fin m)`. -/
theorem existsUnique_binaryAssignMatrix {m T : ℕ} {x : Fin T → Fin m → ℝ}
    (hx01 : ∀ t j, x t j = 0 ∨ x t j = 1) (hxsum : ∀ t, ∑ j, x t j ≤ 1) :
    ∃! a : Fin T → Option (Fin m), binaryAssignMatrix a = x := by
  obtain ⟨a, ha⟩ := exists_binaryAssignMatrix_aux hx01 hxsum
  exact ⟨a, ha, fun b hb ↦ binaryAssignMatrix_injective (hb.trans ha.symm)⟩

/-- Capacity-feasibility of a choice map `a : Fin T → Option (Fin m)` for capacities `c` and
sample path `I`. -/
def IsAssignFeasible {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T)
    (a : Fin T → Option (Fin m)) : Prop :=
  ∀ j, ∑ t, (I t).2 j * binaryAssignMatrix a t j ≤ c j

/-- Characterization of `IsAssignFeasible`. -/
theorem isAssignFeasible_iff {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T)
    (a : Fin T → Option (Fin m)) :
    IsAssignFeasible c I a ↔ ∀ j, ∑ t, (I t).2 j * binaryAssignMatrix a t j ≤ c j :=
  (Iff.rfl)

/-- `binaryAssignMatrix a` is offline feasible if and only if `a` satisfies the capacity
constraints. -/
theorem isOfflineFeasible_binaryAssignMatrix_iff {m T : ℕ} (c : Fin m → ℝ)
    (I : SamplePath m T) (a : Fin T → Option (Fin m)) :
    IsOfflineFeasible c I (binaryAssignMatrix a) ↔ IsAssignFeasible c I a :=
  ⟨fun h ↦ h.2.2, fun h ↦
    ⟨binaryAssignMatrix_zero_or_one a, binaryAssignMatrix_sum_le_one a, h⟩⟩

/-- Total reward earned on sample path `I` by the choice map `a`. -/
def assignReward {m T : ℕ} (I : SamplePath m T) (a : Fin T → Option (Fin m)) : ℝ :=
  ∑ t, ∑ j, (I t).1 j * binaryAssignMatrix a t j

/-- Unfolding lemma for `assignReward`. -/
theorem assignReward_def {m T : ℕ} (I : SamplePath m T) (a : Fin T → Option (Fin m)) :
    assignReward I a = ∑ t, ∑ j, (I t).1 j * binaryAssignMatrix a t j := (rfl)

/-- Rejecting every request (`fun _ ↦ none`) is capacity-feasible whenever all capacities are
nonnegative. -/
theorem isAssignFeasible_none_of_nonneg {m T : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (I : SamplePath m T) :
    IsAssignFeasible c I (fun _ ↦ none) := by
  intro j
  simpa [binaryAssignMatrix_apply] using hc j

/-- Rejecting every request yields an offline feasible matrix when capacities are nonnegative. -/
theorem isOfflineFeasible_zero_of_nonneg {m T : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (I : SamplePath m T) :
    IsOfflineFeasible c I (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun j ↦ by simpa using hc j⟩

private noncomputable def feasOptValAux {m T : ℕ} (c : Fin m → ℝ)
    (s : Finset (Fin T → Option (Fin m))) (I : SamplePath m T) : ℝ := by
  classical
  exact if h : (s.filter fun a ↦ IsAssignFeasible c I a).Nonempty then
    (s.filter fun a ↦ IsAssignFeasible c I a).sup' h (assignReward I)
  else 0

/-- Optimal objective value `V^{off}(I)` of the offline integer program on sample path `I`,
computed as the maximum over feasible choice maps (or `0` when infeasible). -/
noncomputable def offlineOptVal {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) : ℝ :=
  feasOptValAux c Finset.univ I

/-- Unfolding lemma expressing `offlineOptVal` in terms of `IsAssignFeasible` and `assignReward`. -/
theorem offlineOptVal_def {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) :
    offlineOptVal c I = by
      classical
      exact
        let feas := (Finset.univ : Finset (Fin T → Option (Fin m))).filter
          (IsAssignFeasible c I)
        if h : feas.Nonempty then feas.sup' h (assignReward I) else 0 := by
  rw [offlineOptVal, feasOptValAux]

/-- Any offline feasible decision matrix achieves reward at most `offlineOptVal c I`. -/
theorem le_offlineOptVal_of_feasible {m T : ℕ} {c : Fin m → ℝ} {I : SamplePath m T}
    {x : Fin T → Fin m → ℝ} (hx : IsOfflineFeasible c I x) :
    ∑ t, ∑ j, (I t).1 j * x t j ≤ offlineOptVal c I := by
  classical
  rcases (existsUnique_binaryAssignMatrix hx.1 hx.2.1).exists with ⟨a, rfl⟩
  have ha : IsAssignFeasible c I a := (isOfflineFeasible_binaryAssignMatrix_iff c I a).mp hx
  have hmem : a ∈ (Finset.univ : Finset (Fin T → Option (Fin m))).filter
      (IsAssignFeasible c I) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
  have hne : ((Finset.univ : Finset (Fin T → Option (Fin m))).filter
      (IsAssignFeasible c I)).Nonempty := ⟨a, hmem⟩
  rw [offlineOptVal, feasOptValAux]
  split_ifs with h
  · exact Finset.le_sup' (assignReward I) hmem
  · exact (h hne).elim

/-- `offlineOptVal` equals the `sSup` of the objective over all `IsOfflineFeasible` matrices. -/
theorem offlineOptVal_eq_sSup {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) :
    offlineOptVal c I =
      sSup ((fun x ↦ ∑ t, ∑ j, (I t).1 j * x t j) '' {x | IsOfflineFeasible c I x}) := by
  classical
  let S : Set ℝ :=
    (fun x ↦ ∑ t, ∑ j, (I t).1 j * x t j) '' {x | IsOfflineFeasible c I x}
  let feas := (Finset.univ : Finset (Fin T → Option (Fin m))).filter (IsAssignFeasible c I)
  by_cases hne : feas.Nonempty
  · obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_sup' hne (assignReward I)
    have ha_feas : IsAssignFeasible c I a := (Finset.mem_filter.mp ha_mem).2
    have hmem_S : offlineOptVal c I ∈ S := by
      refine ⟨binaryAssignMatrix a,
        (isOfflineFeasible_binaryAssignMatrix_iff c I a).mpr ha_feas, ?_⟩
      rw [offlineOptVal, feasOptValAux]
      split_ifs with h
      · rw [ha_eq, assignReward_def]
      · exact (h hne).elim
    refine (IsGreatest.csSup_eq ⟨hmem_S, ?_⟩).symm
    rintro v ⟨x, hx, rfl⟩
    exact le_offlineOptVal_of_feasible hx
  · have hS_empty : S = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨x, hx, rfl⟩
      rcases (existsUnique_binaryAssignMatrix hx.1 hx.2.1).exists with ⟨a, rfl⟩
      have ha : IsAssignFeasible c I a :=
        (isOfflineFeasible_binaryAssignMatrix_iff c I a).mp hx
      exact hne ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    change offlineOptVal c I = sSup S
    rw [hS_empty, Real.sSup_empty, offlineOptVal, feasOptValAux]
    split_ifs with h
    · exact (hne h).elim
    · rfl

/-- `offlineOptVal` is nonnegative whenever all request rewards are nonnegative. -/
theorem offlineOptVal_nonneg {m T : ℕ} (c : Fin m → ℝ) {I : SamplePath m T}
    (hI : ∀ t j, 0 ≤ (I t).1 j) :
    0 ≤ offlineOptVal c I := by
  classical
  rw [offlineOptVal, feasOptValAux]
  split_ifs with hne
  · obtain ⟨a, ha_mem⟩ := hne
    have h0 : 0 ≤ assignReward I a :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hI t j) (binaryAssignMatrix_nonneg a t j)
    exact h0.trans (Finset.le_sup' (assignReward I) ha_mem)
  · rfl

/-- `offlineOptVal` is nonnegative whenever all capacities are nonnegative. -/
theorem offlineOptVal_nonneg_of_cap_nonneg {m T : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (I : SamplePath m T) :
    0 ≤ offlineOptVal c I := by
  have hzero := le_offlineOptVal_of_feasible (isOfflineFeasible_zero_of_nonneg hc I)
  simpa using hzero

private theorem sum_mul_le_of_nonneg_sum_le_one {m : ℕ} {r x : Fin m → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hr : ∀ j, r j ≤ M) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∑ j, x j ≤ 1) :
    ∑ j, r j * x j ≤ M :=
  calc
    ∑ j, r j * x j ≤ ∑ j, M * x j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hr j) (hx0 j)
    _ = M * ∑ j, x j := (Finset.mul_sum Finset.univ x M).symm
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hx1 hM
    _ = M := mul_one M

/-- Upper bound `offlineOptVal c I ≤ T * rMax` when rewards are uniformly bounded by `rMax ≥ 0`. -/
theorem offlineOptVal_le_mul_of_le {m T : ℕ} (c : Fin m → ℝ) {I : SamplePath m T}
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hI : ∀ t j, (I t).1 j ≤ rMax) :
    offlineOptVal c I ≤ (T : ℝ) * rMax := by
  classical
  rw [offlineOptVal, feasOptValAux]
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro a _
    calc
      assignReward I a ≤ ∑ _t : Fin T, rMax :=
        Finset.sum_le_sum fun t _ ↦
          sum_mul_le_of_nonneg_sum_le_one hrMax (hI t)
            (binaryAssignMatrix_nonneg a t) (binaryAssignMatrix_sum_le_one a t)
      _ = (T : ℝ) * rMax := by simp
  · exact mul_nonneg (Nat.cast_nonneg T) hrMax

/-- Upper bound on `offlineOptVal` by summing the periodwise positive-part reward maxima. -/
theorem offlineOptVal_le_sum_sup' {m T : ℕ} [NeZero m] (c : Fin m → ℝ) (I : SamplePath m T) :
    offlineOptVal c I ≤
      ∑ t : Fin T, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ max ((I t).1 j) 0) := by
  classical
  have hsup_nonneg : ∀ t : Fin T,
      0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ max ((I t).1 j) 0) := fun t ↦
    (le_max_right ((I t).1 0) 0).trans
      (Finset.le_sup' (fun j ↦ max ((I t).1 j) 0) (Finset.mem_univ (0 : Fin m)))
  rw [offlineOptVal, feasOptValAux]
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro a _
    refine Finset.sum_le_sum fun t _ ↦ ?_
    refine sum_mul_le_of_nonneg_sum_le_one (hsup_nonneg t) (fun j ↦ ?_)
      (binaryAssignMatrix_nonneg a t) (binaryAssignMatrix_sum_le_one a t)
    exact (le_max_left _ _).trans
      (Finset.le_sup' (fun k ↦ max ((I t).1 k) 0) (Finset.mem_univ j))
  · exact Finset.sum_nonneg fun t _ ↦ hsup_nonneg t

/-- Absolute value bound `|offlineOptVal c I| ≤ ∑ t, ∑ j, |(I t).1 j|`. -/
theorem abs_offlineOptVal_le {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) :
    |offlineOptVal c I| ≤ ∑ t, ∑ j, |(I t).1 j| := by
  classical
  have hsum_nonneg : 0 ≤ ∑ t : Fin T, ∑ j : Fin m, |(I t).1 j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [offlineOptVal, feasOptValAux]
  split_ifs with hne
  · obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_sup' hne (assignReward I)
    rw [ha_eq, assignReward_def]
    calc
      |∑ t, ∑ j, (I t).1 j * binaryAssignMatrix a t j|
        ≤ ∑ t, |∑ j, (I t).1 j * binaryAssignMatrix a t j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, ∑ j, |(I t).1 j * binaryAssignMatrix a t j| :=
          Finset.sum_le_sum fun t _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, ∑ j, |(I t).1 j| := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (binaryAssignMatrix_nonneg a t j)]
          exact mul_le_of_le_one_right (abs_nonneg _) (binaryAssignMatrix_le_one a t j)
  · simpa [abs_zero] using hsum_nonneg

private theorem measurable_assignReward {m T : ℕ} (a : Fin T → Option (Fin m)) :
    Measurable (fun I : SamplePath m T ↦ assignReward I a) := by
  refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hpi : Measurable (fun I : SamplePath m T ↦ I t) := measurable_pi_apply t
  have hI : Measurable (fun I : SamplePath m T ↦ (I t).1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp hpi)
  exact hI.mul measurable_const

private theorem measurableSet_isAssignFeasible {m T : ℕ} (c : Fin m → ℝ)
    (a : Fin T → Option (Fin m)) :
    MeasurableSet {I : SamplePath m T | IsAssignFeasible c I a} := by
  have hset : {I : SamplePath m T | IsAssignFeasible c I a} =
      ⋂ j : Fin m, {I : SamplePath m T | ∑ t, (I t).2 j * binaryAssignMatrix a t j ≤ c j} := by
    ext I
    simp [IsAssignFeasible]
  rw [hset]
  refine MeasurableSet.iInter fun j ↦ ?_
  refine measurableSet_le ?_ measurable_const
  refine Finset.measurable_sum _ fun t _ ↦ ?_
  have hpi : Measurable (fun I : SamplePath m T ↦ I t) := measurable_pi_apply t
  have hI : Measurable (fun I : SamplePath m T ↦ (I t).2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp hpi)
  exact hI.mul measurable_const

private theorem measurable_feasOptValAux {m T : ℕ} (c : Fin m → ℝ)
    (s : Finset (Fin T → Option (Fin m))) :
    Measurable (feasOptValAux c s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (feasOptValAux (T := T) c ∅ : SamplePath m T → ℝ) = fun _ ↦ 0 := by
      ext I
      simp [feasOptValAux]
    rw [h0]
    exact measurable_const
  | @insert a s ha ih =>
    let P : Set (SamplePath m T) := {I | IsAssignFeasible c I a}
    let Q : Set (SamplePath m T) := {I | (s.filter (IsAssignFeasible c I)).Nonempty}
    have hP : MeasurableSet P := measurableSet_isAssignFeasible c a
    have hQ : MeasurableSet Q := by
      have hQeq : Q = ⋃ b ∈ s, {I : SamplePath m T | IsAssignFeasible c I b} := by
        ext I
        simp only [Q, Set.mem_ofPred_eq, Finset.Nonempty, Finset.mem_filter, Set.mem_iUnion,
          exists_prop]
      rw [hQeq]
      exact Finset.measurableSet_biUnion s fun b _ ↦ measurableSet_isAssignFeasible c b
    have heq : feasOptValAux c (insert a s) =
        Set.piecewise P
          (Set.piecewise Q (fun I ↦ max (assignReward I a) (feasOptValAux c s I))
            (fun I ↦ assignReward I a))
          (feasOptValAux c s) := by
      ext I
      by_cases hIa : IsAssignFeasible c I a
      · have hfilt : (insert a s).filter (IsAssignFeasible c I) =
            insert a (s.filter (IsAssignFeasible c I)) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hb, hfb⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hb, hfb⟩
          · rintro (rfl | ⟨hb, hfb⟩)
            · exact ⟨Or.inl rfl, hIa⟩
            · exact ⟨Or.inr hb, hfb⟩
        have hmem : a ∈ (insert a s).filter (IsAssignFeasible c I) :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_self a s, hIa⟩
        have hne_ins : ((insert a s).filter (IsAssignFeasible c I)).Nonempty := ⟨a, hmem⟩
        by_cases hIs : (s.filter (IsAssignFeasible c I)).Nonempty
        · have hp1 : I ∈ P := hIa
          have hq1 : I ∈ Q := hIs
          simp only [Set.piecewise_eq_of_mem _ _ _ hp1, Set.piecewise_eq_of_mem _ _ _ hq1]
          rw [feasOptValAux]
          split_ifs with h1
          · rw [feasOptValAux]
            split_ifs with h2
            · refine le_antisymm ?_ (max_le (Finset.le_sup' _ hmem) ?_)
              · rw [Finset.sup'_le_iff]
                intro b hb
                rcases Finset.mem_insert.mp (hfilt ▸ hb) with rfl | hb'
                · exact le_max_left _ _
                · exact le_max_of_le_right (Finset.le_sup' (assignReward I) hb')
              · rw [Finset.sup'_le_iff]
                intro b hb
                exact Finset.le_sup' (assignReward I) (hfilt ▸ Finset.mem_insert_of_mem hb)
            · exact (h2 hIs).elim
          · exact (h1 hne_ins).elim
        · have hp1 : I ∈ P := hIa
          have hq0 : I ∉ Q := hIs
          have h_empty : s.filter (IsAssignFeasible c I) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hIs
          simp only [Set.piecewise_eq_of_mem _ _ _ hp1, Set.piecewise_eq_of_notMem _ _ _ hq0]
          rw [feasOptValAux]
          split_ifs with h1
          · refine le_antisymm ?_ (Finset.le_sup' _ hmem)
            rw [Finset.sup'_le_iff]
            intro b hb
            rcases Finset.mem_insert.mp (hfilt ▸ hb) with rfl | hb'
            · exact le_rfl
            · exact absurd (h_empty ▸ hb') (Finset.notMem_empty b)
          · exact (h1 hne_ins).elim
      · have hp0 : I ∉ P := hIa
        have hfilt : (insert a s).filter (IsAssignFeasible c I) =
            s.filter (IsAssignFeasible c I) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hb, hfb⟩
            · exact (hIa hfb).elim
            · exact ⟨hb, hfb⟩
          · rintro ⟨hb, hfb⟩
            exact ⟨Or.inr hb, hfb⟩
        simp only [Set.piecewise_eq_of_notMem _ _ _ hp0]
        rw [feasOptValAux]
        split_ifs with h1
        · rw [feasOptValAux]
          split_ifs with h2
          · refine le_antisymm ?_ ?_
            · rw [Finset.sup'_le_iff]
              intro b hb
              exact Finset.le_sup' (assignReward I) (hfilt ▸ hb)
            · rw [Finset.sup'_le_iff]
              intro b hb
              exact Finset.le_sup' (assignReward I) (hfilt.symm ▸ hb)
          · rw [hfilt] at h1
            exact (h2 h1).elim
        · rw [feasOptValAux]
          split_ifs with h2
          · rw [← hfilt] at h2
            exact (h1 h2).elim
          · rfl
    rw [heq]
    exact Measurable.piecewise hP
      (Measurable.piecewise hQ ((measurable_assignReward a).max ih) (measurable_assignReward a)) ih

/-- `offlineOptVal c` is Borel measurable on `SamplePath m T`. -/
theorem measurable_offlineOptVal {m T : ℕ} (c : Fin m → ℝ) :
    Measurable (offlineOptVal (m := m) (T := T) c) :=
  measurable_feasOptValAux c Finset.univ

/-- Deterministic measurable choice of an optimal offline assignment map `Fin T → Option (Fin m)`,
selecting the least feasible maximizer under the finite enumeration `Fintype.equivFin` (and
defaulting to `fun _ ↦ none` if no feasible assignment exists). -/
noncomputable def optAssign {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) :
    Fin T → Option (Fin m) := by
  classical
  exact
    let e := Fintype.equivFin (Fin T → Option (Fin m))
    let cand : Finset (Fin (Fintype.card (Fin T → Option (Fin m)))) :=
      Finset.univ.filter fun k ↦
        IsAssignFeasible c I (e.symm k) ∧ assignReward I (e.symm k) = offlineOptVal c I
    if h : cand.Nonempty then e.symm (cand.min' h) else fun _ ↦ none

/-- Deterministic measurable optimal offline decision matrix `x^*(I)` for the offline integer
program. When capacities are nonnegative, `offlineOptSol c I` is offline feasible and achieves
`offlineOptVal c I`. -/
noncomputable def offlineOptSol {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) :
    Fin T → Fin m → ℝ :=
  binaryAssignMatrix (optAssign c I)

/-- Unfolding lemma for `offlineOptSol`. -/
theorem offlineOptSol_def {m T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) :
    offlineOptSol c I = binaryAssignMatrix (optAssign c I) := (rfl)

private theorem isAssignFeasible_optAssign_of_exists {m T : ℕ} {c : Fin m → ℝ}
    {I : SamplePath m T} (hex : ∃ a, IsAssignFeasible c I a) :
    IsAssignFeasible c I (optAssign c I) ∧
      assignReward I (optAssign c I) = offlineOptVal c I := by
  classical
  let e := Fintype.equivFin (Fin T → Option (Fin m))
  let feas := (Finset.univ : Finset (Fin T → Option (Fin m))).filter (IsAssignFeasible c I)
  rcases hex with ⟨a₀, ha₀⟩
  have hfeas_ne : feas.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_sup' hfeas_ne (assignReward I)
  have ha_feas : IsAssignFeasible c I a := (Finset.mem_filter.mp ha_mem).2
  have ha_val : assignReward I a = offlineOptVal c I := by
    rw [offlineOptVal, feasOptValAux]
    split_ifs with h
    · exact ha_eq.symm
    · exact (h hfeas_ne).elim
  let cand : Finset (Fin (Fintype.card (Fin T → Option (Fin m)))) :=
    Finset.univ.filter fun k ↦
      IsAssignFeasible c I (e.symm k) ∧ assignReward I (e.symm k) = offlineOptVal c I
  have hcand_ne : cand.Nonempty := by
    refine ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa using ⟨ha_feas, ha_val⟩
  have hmin_mem : cand.min' hcand_ne ∈ cand := Finset.min'_mem cand hcand_ne
  have hspec := (Finset.mem_filter.mp hmin_mem).2
  have hopt : optAssign c I = e.symm (cand.min' hcand_ne) := by
    rw [optAssign]
    split_ifs with h
    · rfl
    · exact (h hcand_ne).elim
  rwa [hopt]

/-- When all capacities are nonnegative, `offlineOptSol c I` is offline feasible. -/
theorem isOfflineFeasible_offlineOptSol {m T : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (I : SamplePath m T) :
    IsOfflineFeasible c I (offlineOptSol c I) := by
  have h := (isAssignFeasible_optAssign_of_exists
    ⟨fun _ ↦ none, isAssignFeasible_none_of_nonneg hc I⟩).1
  exact (isOfflineFeasible_binaryAssignMatrix_iff c I (optAssign c I)).mpr h

/-- When all capacities are nonnegative, `offlineOptSol c I` achieves `offlineOptVal c I`. -/
theorem offlineOptSol_reward_eq {m T : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (I : SamplePath m T) :
    ∑ t, ∑ j, (I t).1 j * offlineOptSol c I t j = offlineOptVal c I :=
  (isAssignFeasible_optAssign_of_exists
    ⟨fun _ ↦ none, isAssignFeasible_none_of_nonneg hc I⟩).2

/-- `offlineOptSol c` is Borel measurable on `SamplePath m T`. -/
theorem measurable_offlineOptSol {m T : ℕ} (c : Fin m → ℝ) :
    Measurable (offlineOptSol (m := m) (T := T) c) := by
  classical
  let e := Fintype.equivFin (Fin T → Option (Fin m))
  let A : Fin (Fintype.card (Fin T → Option (Fin m))) → Set (SamplePath m T) := fun k ↦
    {I | IsAssignFeasible c I (e.symm k) ∧ assignReward I (e.symm k) = offlineOptVal c I}
  have hA : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_isAssignFeasible c (e.symm k)).inter
      (measurableSet_eq_fun (measurable_assignReward (e.symm k)) (measurable_offlineOptVal c))
  let B : Set (SamplePath m T) := ⋃ k, A k
  have hB : MeasurableSet B := MeasurableSet.iUnion hA
  let E : Fin (Fintype.card (Fin T → Option (Fin m))) → Set (SamplePath m T) := fun k ↦
    B ∩ A k ∩ ⋂ k' < k, (A k')ᶜ
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦
    (hB.inter (hA k)).inter
      (MeasurableSet.iInter fun k' ↦ MeasurableSet.iInter fun _ ↦ (hA k').compl)
  refine Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦ ?_
  have heq : (fun I ↦ offlineOptSol c I t j) =
      fun I ↦ ∑ k, if I ∈ E k then binaryAssignMatrix (e.symm k) t j else 0 := by
    ext I
    let cand : Finset (Fin (Fintype.card (Fin T → Option (Fin m)))) :=
      Finset.univ.filter fun k ↦ I ∈ A k
    by_cases hne : cand.Nonempty
    · have hIB : I ∈ B := by
        rcases hne with ⟨k, hk⟩
        exact Set.mem_iUnion.mpr ⟨k, (Finset.mem_filter.mp hk).2⟩
      let kstar := cand.min' hne
      have hkstar_mem : kstar ∈ cand := Finset.min'_mem cand hne
      have hIE : I ∈ E kstar := by
        refine ⟨⟨hIB, (Finset.mem_filter.mp hkstar_mem).2⟩, ?_⟩
        refine Set.mem_iInter.mpr fun k' ↦ Set.mem_iInter.mpr fun hk' ↦ ?_
        intro hAk'
        have hk'_cand : k' ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAk'⟩
        exact absurd (Finset.min'_le cand k' hk'_cand) (not_le_of_gt hk')
      have hopt : optAssign c I = e.symm kstar := by
        rw [optAssign]
        split_ifs with h
        · rfl
        · exact (h hne).elim
      rw [offlineOptSol_def, hopt, Finset.sum_eq_single kstar]
      · simp [hIE]
      · intro k _ hkk
        have hnot : I ∉ E k := by
          intro hEk
          rcases lt_or_gt_of_ne hkk with hlt | hgt
          · have hAk : k ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEk.1.2⟩
            exact (not_le_of_gt hlt) (Finset.min'_le cand k hAk)
          · have hnotAkstar := Set.mem_iInter.mp (Set.mem_iInter.mp hEk.2 kstar) hgt
            exact hnotAkstar (Finset.mem_filter.mp hkstar_mem).2
        simp [hnot]
      · intro hkstar_univ
        exact (hkstar_univ (Finset.mem_univ kstar)).elim
    · have hnotB : I ∉ B := by
        intro hIB
        rcases Set.mem_iUnion.mp hIB with ⟨k, hk⟩
        exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      have hopt : optAssign c I = fun _ ↦ none := by
        rw [optAssign]
        split_ifs with h
        · exact (hne h).elim
        · rfl
      rw [offlineOptSol_def, hopt, binaryAssignMatrix_apply]
      simp only [reduceCtorEq, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnotE : I ∉ E k := fun hEk ↦ hnotB hEk.1.1
      simp [hnotE]
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦ Measurable.ite (hE k) measurable_const measurable_const

/-- Expected optimal offline reward `𝔼[V^{off}(I)]`. -/
noncomputable def expectedOfflineVal {m : ℕ} (ν : Measure (Request m)) (c : Fin m → ℝ)
    (T : ℕ) : ℝ :=
  ∫ I, offlineOptVal c I ∂(arrivalMeasure ν T)

/-- Unfolding lemma for `expectedOfflineVal`. -/
theorem expectedOfflineVal_def {m : ℕ} (ν : Measure (Request m)) (c : Fin m → ℝ) (T : ℕ) :
    expectedOfflineVal ν c T = ∫ I, offlineOptVal c I ∂(arrivalMeasure ν T) := (rfl)

private theorem integrable_sum_abs_reward {m T : ℕ} {ν : Measure (Request m)}
    [IsProbabilityMeasure ν] (hr : ∀ j, Integrable (fun req : Request m ↦ req.1 j) ν) :
    Integrable (fun I : SamplePath m T ↦ ∑ t, ∑ j, |(I t).1 j|) (arrivalMeasure ν T) := by
  rw [arrivalMeasure_def]
  refine integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin T ↦ ν) (i := t)
    (f := fun req : Request m ↦ |req.1 j|) (hr j).abs

/-- If every coordinate reward is `ν`-integrable, then `offlineOptVal c` is integrable under
`arrivalMeasure ν T`. -/
theorem integrable_offlineOptVal_of_integrable {m T : ℕ} (c : Fin m → ℝ)
    {ν : Measure (Request m)} [IsProbabilityMeasure ν]
    (hr : ∀ j, Integrable (fun req : Request m ↦ req.1 j) ν) :
    Integrable (offlineOptVal c) (arrivalMeasure ν T) := by
  refine (integrable_sum_abs_reward hr).mono'
    (measurable_offlineOptVal c).aestronglyMeasurable ?_
  filter_upwards with I
  simpa [Real.norm_eq_abs] using abs_offlineOptVal_le c I

/-! ### Online policies and regret -/

/-- A non-anticipating online allocation policy over `T` periods and `m` resources. At period
`t : Fin T`, the decision `assign t h` depends measurably only on the prefix of requests up to
time `t`, takes values in `{0, 1}`, and serves at most one resource per period. -/
@[ext]
structure OnlinePolicy (m T : ℕ) where
  /-- Assignment rule at period `t` given the arrival prefix `Fin (t.1 + 1) → Request m`. -/
  assign : ∀ t : Fin T, (Fin (t.1 + 1) → Request m) → Fin m → ℝ
  /-- Measurability of the assignment rule at each period `t`. -/
  measurable_assign : ∀ t, Measurable (assign t)
  /-- Binary `{0, 1}` integrality of each decision coordinate. -/
  zero_or_one : ∀ t h j, assign t h j = 0 ∨ assign t h j = 1
  /-- At most one resource is assigned at each period `t`. -/
  sum_le_one : ∀ t h, ∑ j, assign t h j ≤ 1

/-- Prefix of a sample path `I : SamplePath m T` observed up to and including period `t`. -/
def prefixPath {m T : ℕ} (I : SamplePath m T) (t : Fin T) : Fin (t.1 + 1) → Request m :=
  fun s ↦ I (Fin.castLE t.isLt s)

/-- Unfolding lemma for `prefixPath`. -/
theorem prefixPath_def {m T : ℕ} (I : SamplePath m T) (t : Fin T) :
    prefixPath I t = fun s ↦ I (Fin.castLE t.isLt s) := (rfl)

/-- Coordinate evaluation of `prefixPath`. -/
@[simp, grind =]
theorem prefixPath_apply {m T : ℕ} (I : SamplePath m T) (t : Fin T) (s : Fin (t.1 + 1)) :
    prefixPath I t s = I (Fin.castLE t.isLt s) := (rfl)

/-- `fun I ↦ prefixPath I t` is Borel measurable for every period `t`. -/
theorem measurable_prefixPath {m T : ℕ} (t : Fin T) :
    Measurable (fun I : SamplePath m T ↦ prefixPath I t) :=
  Measurable.of_eval fun s ↦ measurable_pi_apply (Fin.castLE t.isLt s)

/-- Capacity feasibility of an online policy `π` for capacity vector `c` on all sample paths with
nonnegative request sizes. -/
def OnlinePolicy.IsFeasible {m T : ℕ} (π : OnlinePolicy m T) (c : Fin m → ℝ) : Prop :=
  ∀ (I : SamplePath m T), (∀ t j, 0 ≤ (I t).2 j) →
    ∀ j, ∑ t : Fin T, (I t).2 j * π.assign t (prefixPath I t) j ≤ c j

/-- Characterization of `OnlinePolicy.IsFeasible`. -/
theorem OnlinePolicy.isFeasible_iff {m T : ℕ} (π : OnlinePolicy m T) (c : Fin m → ℝ) :
    π.IsFeasible c ↔
      ∀ (I : SamplePath m T), (∀ t j, 0 ≤ (I t).2 j) →
        ∀ j, ∑ t : Fin T, (I t).2 j * π.assign t (prefixPath I t) j ≤ c j :=
  (Iff.rfl)

/-- Total reward `V^π(I)` collected by an online policy `π` on sample path `I`. -/
def policyReward {m T : ℕ} (π : OnlinePolicy m T) (I : SamplePath m T) : ℝ :=
  ∑ t, ∑ j, (I t).1 j * π.assign t (prefixPath I t) j

/-- Unfolding lemma for `policyReward`. -/
theorem policyReward_def {m T : ℕ} (π : OnlinePolicy m T) (I : SamplePath m T) :
    policyReward π I = ∑ t, ∑ j, (I t).1 j * π.assign t (prefixPath I t) j := (rfl)

/-- `policyReward π` is Borel measurable on `SamplePath m T`. -/
theorem measurable_policyReward {m T : ℕ} (π : OnlinePolicy m T) :
    Measurable (policyReward π) := by
  refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hpi : Measurable (fun I : SamplePath m T ↦ I t) := measurable_pi_apply t
  have hr : Measurable (fun I : SamplePath m T ↦ (I t).1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp hpi)
  have hx : Measurable (fun I : SamplePath m T ↦ π.assign t (prefixPath I t) j) :=
    (measurable_pi_apply j).comp ((π.measurable_assign t).comp (measurable_prefixPath t))
  exact hr.mul hx

/-- Absolute value bound `|policyReward π I| ≤ ∑ t, ∑ j, |(I t).1 j|`. -/
theorem abs_policyReward_le {m T : ℕ} (π : OnlinePolicy m T) (I : SamplePath m T) :
    |policyReward π I| ≤ ∑ t, ∑ j, |(I t).1 j| := by
  rw [policyReward_def]
  calc
    |∑ t, ∑ j, (I t).1 j * π.assign t (prefixPath I t) j|
      ≤ ∑ t, |∑ j, (I t).1 j * π.assign t (prefixPath I t) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, ∑ j, |(I t).1 j * π.assign t (prefixPath I t) j| :=
        Finset.sum_le_sum fun t _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, ∑ j, |(I t).1 j| := by
        refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rcases π.zero_or_one t (prefixPath I t) j with h0 | h1
        · simp [h0]
        · simp [h1]

/-- If every coordinate reward is `ν`-integrable, then `policyReward π` is integrable under
`arrivalMeasure ν T`. -/
theorem integrable_policyReward_of_integrable {m T : ℕ} (π : OnlinePolicy m T)
    {ν : Measure (Request m)} [IsProbabilityMeasure ν]
    (hr : ∀ j, Integrable (fun req : Request m ↦ req.1 j) ν) :
    Integrable (policyReward π) (arrivalMeasure ν T) := by
  refine (integrable_sum_abs_reward hr).mono'
    (measurable_policyReward π).aestronglyMeasurable ?_
  filter_upwards with I
  simpa [Real.norm_eq_abs] using abs_policyReward_le π I

/-- On every nonnegative-size sample path, the reward of a feasible online policy is at most
the hindsight offline optimum `offlineOptVal c I`. -/
theorem policyReward_le_offlineOptVal {m T : ℕ} {π : OnlinePolicy m T} {c : Fin m → ℝ}
    {I : SamplePath m T} (hfeas : π.IsFeasible c) (hd : ∀ t j, 0 ≤ (I t).2 j) :
    policyReward π I ≤ offlineOptVal c I := by
  refine le_offlineOptVal_of_feasible ?_
  exact ⟨fun t j ↦ π.zero_or_one t (prefixPath I t) j,
    fun t ↦ π.sum_le_one t (prefixPath I t), hfeas I hd⟩

/-- Expected total reward `𝔼[V^π(I)]` of policy `π` under request law `ν`. -/
noncomputable def expectedPolicyReward {m T : ℕ} (ν : Measure (Request m))
    (π : OnlinePolicy m T) : ℝ :=
  ∫ I, policyReward π I ∂(arrivalMeasure ν T)

/-- Unfolding lemma for `expectedPolicyReward`. -/
theorem expectedPolicyReward_def {m T : ℕ} (ν : Measure (Request m))
    (π : OnlinePolicy m T) :
    expectedPolicyReward ν π = ∫ I, policyReward π I ∂(arrivalMeasure ν T) := (rfl)

/-- Regret `Regret(π) = 𝔼[V^{off}(I)] - 𝔼[V^π(I)]` of online policy `π` under request law `ν`
and capacity vector `c`. -/
noncomputable def regret {m T : ℕ} (ν : Measure (Request m)) (c : Fin m → ℝ)
    (π : OnlinePolicy m T) : ℝ :=
  expectedOfflineVal ν c T - expectedPolicyReward ν π

/-- Unfolding lemma for `regret`. -/
theorem regret_def {m T : ℕ} (ν : Measure (Request m)) (c : Fin m → ℝ)
    (π : OnlinePolicy m T) :
    regret ν c π = expectedOfflineVal ν c T - expectedPolicyReward ν π := (rfl)

/-- Any feasible online policy has nonnegative regret whenever `ν` assigns probability `1` to
nonnegative request sizes and both `offlineOptVal c` and `policyReward π` are integrable. -/
theorem regret_nonneg {m T : ℕ} {ν : Measure (Request m)} {c : Fin m → ℝ}
    {π : OnlinePolicy m T} (hfeas : π.IsFeasible c) [IsProbabilityMeasure ν]
    (hd : ∀ᵐ req ∂ν, ∀ j, 0 ≤ req.2 j)
    (hIntOff : Integrable (offlineOptVal c) (arrivalMeasure ν T))
    (hIntPol : Integrable (policyReward π) (arrivalMeasure ν T)) :
    0 ≤ regret ν c π := by
  rw [regret_def, sub_nonneg, expectedPolicyReward_def, expectedOfflineVal_def]
  refine integral_mono_ae hIntPol hIntOff ?_
  have hae : ∀ᵐ I ∂(arrivalMeasure ν T), ∀ t j, 0 ≤ (I t).2 j := by
    rw [arrivalMeasure_def, Filter.eventually_all]
    intro t
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin T ↦ ν)).eventually hd
  filter_upwards [hae] with I hId
  exact policyReward_le_offlineOptVal hfeas hId

/-- Nonnegativity of regret under coordinatewise `ν`-integrable rewards. -/
theorem regret_nonneg_of_integrable {m T : ℕ} {ν : Measure (Request m)} {c : Fin m → ℝ}
    {π : OnlinePolicy m T} (hfeas : π.IsFeasible c) [IsProbabilityMeasure ν]
    (hd : ∀ᵐ req ∂ν, ∀ j, 0 ≤ req.2 j)
    (hr : ∀ j, Integrable (fun req : Request m ↦ req.1 j) ν) :
    0 ≤ regret ν c π :=
  regret_nonneg hfeas hd (integrable_offlineOptVal_of_integrable c hr)
    (integrable_policyReward_of_integrable π hr)

/-! ### Finite-support reward model (Assumption 1), Assumption 3, LP^UB, and Sub-LP G_i -/

/-- Finite-support reward model: there are `n` distinct nonnegative reward vectors `r i`, realized
with probabilities `p i` summing to `1`, and given reward `r i`, the size vector equals `b i * u`
where `b i j > 0` and `u` is drawn from a positive continuous-CDF probability law `sizeLaw i`. -/
@[ext]
structure FiniteRewardModel (m n : ℕ) where
  /-- Probability weights `{p_1, ..., p_n}` of the reward realizations. -/
  p : Fin n → ℝ
  /-- Distinct reward vectors `{r_1, ..., r_n}` in `ℝ^m`. -/
  r : Fin n → Fin m → ℝ
  /-- Positive deterministic resource weight vectors `b_i` in `ℝ^m`. -/
  b : Fin n → Fin m → ℝ
  /-- Single-dimensional size distributions `F_i` on `ℝ`. -/
  sizeLaw : Fin n → Measure ℝ
  /-- Nonnegativity of probability weights `p_i`. -/
  p_nonneg : ∀ i, 0 ≤ p i
  /-- Probability weights sum to `1`. -/
  p_sum_eq_one : ∑ i, p i = 1
  /-- Nonnegativity of reward coordinates `r_{ij}`. -/
  r_nonneg : ∀ i j, 0 ≤ r i j
  /-- Distinctness of the reward vectors `r_1, ..., r_n`. -/
  r_inj : Function.Injective r
  /-- Strict positivity of deterministic size weights `b_{ij}`. -/
  b_pos : ∀ i j, 0 < b i j
  /-- Each `sizeLaw i` is a probability measure on `ℝ`. -/
  sizeLaw_prob : ∀ i, IsProbabilityMeasure (sizeLaw i)
  /-- Each `sizeLaw i` gives zero mass to `(-∞, 0]`, i.e., `u_i > 0` a.s. -/
  sizeLaw_pos : ∀ i, sizeLaw i (Set.Iic 0) = 0
  /-- Each `sizeLaw i` has a continuous cumulative distribution function. -/
  cdf_continuous : ∀ i, Continuous (ProbabilityTheory.cdf (sizeLaw i))

/-- Each component distribution `M.sizeLaw i` is a probability measure. -/
instance instIsProbabilityMeasureSizeLaw {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    IsProbabilityMeasure (M.sizeLaw i) :=
  M.sizeLaw_prob i

/-- Request arrival distribution on `Request m` induced by a `FiniteRewardModel m n`. -/
noncomputable def FiniteRewardModel.arrivalMeasure {m n : ℕ} (M : FiniteRewardModel m n) :
    Measure (Request m) :=
  ∑ i : Fin n,
    ENNReal.ofReal (M.p i) • ((M.sizeLaw i).map fun u ↦ (M.r i, fun j ↦ M.b i j * u))

/-- Unfolding lemma for `FiniteRewardModel.arrivalMeasure`. -/
theorem FiniteRewardModel.arrivalMeasure_def {m n : ℕ} (M : FiniteRewardModel m n) :
    M.arrivalMeasure = ∑ i : Fin n,
      ENNReal.ofReal (M.p i) • ((M.sizeLaw i).map fun u ↦ (M.r i, fun j ↦ M.b i j * u)) :=
  (rfl)

private theorem measurable_requestEmbed {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    Measurable (fun u : ℝ ↦ ((M.r i, fun j ↦ M.b i j * u) : Request m)) :=
  measurable_const.prodMk
    (Measurable.of_eval fun j ↦ (measurable_const (a := M.b i j)).mul measurable_id)

/-- `M.arrivalMeasure` is a probability measure on `Request m`. -/
instance instIsProbabilityMeasureModelArrivalMeasure {m n : ℕ} (M : FiniteRewardModel m n) :
    IsProbabilityMeasure M.arrivalMeasure := by
  constructor
  rw [FiniteRewardModel.arrivalMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin n,
      (ENNReal.ofReal (M.p i) •
        ((M.sizeLaw i).map fun u ↦ (M.r i, fun j ↦ M.b i j * u))) Set.univ =
        ENNReal.ofReal (M.p i) := by
    intro i
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_requestEmbed M i)
      MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ M.p_nonneg i), M.p_sum_eq_one, ENNReal.ofReal_one]

/-- Under `M.sizeLaw i`, the scalar size variable `u` is almost surely strictly positive. -/
theorem FiniteRewardModel.ae_size_pos {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    ∀ᵐ u ∂(M.sizeLaw i), 0 < u := by
  rw [ae_iff]
  have hsub : {u : ℝ | ¬ 0 < u} = Set.Iic 0 := by ext u; simp
  rw [hsub]
  exact M.sizeLaw_pos i

/-- Under `M.arrivalMeasure`, every resource size coordinate is almost surely strictly positive. -/
theorem FiniteRewardModel.ae_arrivalMeasure_size_pos {m n : ℕ} (M : FiniteRewardModel m n) :
    ∀ᵐ req ∂M.arrivalMeasure, ∀ j, 0 < req.2 j := by
  rw [FiniteRewardModel.arrivalMeasure_def, ae_iff]
  have hsnd : Measurable (fun req : Request m ↦ req.2) := measurable_snd
  have hset : {req : Request m | ¬ ∀ j, 0 < req.2 j} =
      (⋂ j : Fin m, {req : Request m | (0 : ℝ) < req.2 j})ᶜ := by
    ext req
    simp
  have hmeas : MeasurableSet {req : Request m | ¬ ∀ j, 0 < req.2 j} := by
    rw [hset]
    exact (MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const ((measurable_pi_apply j).comp hsnd)).compl
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_requestEmbed M i) hmeas]
  have hzero : (M.sizeLaw i) ((fun u : ℝ ↦ (M.r i, fun j ↦ M.b i j * u)) ⁻¹'
      {req : Request m | ¬ ∀ j, 0 < req.2 j}) = 0 := by
    refine measure_mono_null (fun u hu ↦ ?_) (M.sizeLaw_pos i)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_forall, not_lt] at hu
    rcases hu with ⟨j, hj⟩
    rw [Set.mem_Iic]
    exact nonpos_of_mul_nonpos_right hj (M.b_pos i j)
  rw [hzero, mul_zero]

/-- Under `M.arrivalMeasure`, every resource size coordinate is almost surely nonnegative. -/
theorem FiniteRewardModel.ae_arrivalMeasure_size_nonneg {m n : ℕ} (M : FiniteRewardModel m n) :
    ∀ᵐ req ∂M.arrivalMeasure, ∀ j, 0 ≤ req.2 j :=
  M.ae_arrivalMeasure_size_pos.mono fun _ h j ↦ (h j).le

/-- Integral formula for bounded measurable functions under `M.arrivalMeasure`. -/
theorem FiniteRewardModel.integral_arrivalMeasure {m n : ℕ} (M : FiniteRewardModel m n)
    {g : Request m → ℝ} (hg : Measurable g) (C : ℝ) (hbd : ∀ req, |g req| ≤ C) :
    ∫ req, g req ∂M.arrivalMeasure =
      ∑ i : Fin n, M.p i * ∫ u, g (M.r i, fun j ↦ M.b i j * u) ∂(M.sizeLaw i) := by
  let φ : Fin n → ℝ → Request m := fun i u ↦ (M.r i, fun j ↦ M.b i j * u)
  let μ : Fin n → Measure ℝ := M.sizeLaw
  have hint_map : ∀ i, Integrable g ((μ i).map (φ i)) := fun i ↦
    Integrable.of_bound hg.aestronglyMeasurable C
      (ae_of_all _ fun req ↦ by simpa [Real.norm_eq_abs] using hbd req)
  have hint_smul : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable g (ENNReal.ofReal (M.p i) • ((μ i).map (φ i))) := fun i _ ↦
    (hint_map i).smul_measure ENNReal.ofReal_lt_top.ne
  rw [FiniteRewardModel.arrivalMeasure_def, integral_finsetSum_measure hint_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (M.p_nonneg i), smul_eq_mul,
    integral_map (measurable_requestEmbed M i).aemeasurable hg.aestronglyMeasurable]

/-- Integral formula for `M.arrivalMeasure`-integrable functions. -/
theorem FiniteRewardModel.integral_arrivalMeasure_of_integrable {m n : ℕ}
    (M : FiniteRewardModel m n) {g : Request m → ℝ}
    (hg : Integrable g M.arrivalMeasure) :
    ∫ req, g req ∂M.arrivalMeasure =
      ∑ i : Fin n, M.p i * ∫ u, g (M.r i, fun j ↦ M.b i j * u) ∂(M.sizeLaw i) := by
  let φ : Fin n → ℝ → Request m := fun i u ↦ (M.r i, fun j ↦ M.b i j * u)
  have hint_all : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable g (ENNReal.ofReal (M.p i) • ((M.sizeLaw i).map (φ i))) := by
    rw [FiniteRewardModel.arrivalMeasure_def, integrable_finsetSum_measure] at hg
    exact hg
  rw [FiniteRewardModel.arrivalMeasure_def, integral_finsetSum_measure hint_all]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases eq_or_lt_of_le (M.p_nonneg i) with hp0 | hppos
  · simp [← hp0]
  · have hne0 : ENNReal.ofReal (M.p i) ≠ 0 := (ENNReal.ofReal_pos.mpr hppos).ne'
    have hmap_int : Integrable g ((M.sizeLaw i).map (φ i)) :=
      (integrable_smul_measure hne0 ENNReal.ofReal_lt_top.ne).mp (hint_all i hi)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (M.p_nonneg i), smul_eq_mul,
      integral_map (measurable_requestEmbed M i).aemeasurable hmap_int.aestronglyMeasurable]

/-- Every reward coordinate `req ↦ req.1 j` is `M.arrivalMeasure`-integrable. -/
theorem FiniteRewardModel.integrable_reward_arrivalMeasure {m n : ℕ}
    (M : FiniteRewardModel m n) (j : Fin m) :
    Integrable (fun req : Request m ↦ req.1 j) M.arrivalMeasure := by
  have hfst : Measurable (fun req : Request m ↦ req.1) := measurable_fst
  have hmeas : Measurable (fun req : Request m ↦ req.1 j) :=
    (measurable_pi_apply j).comp hfst
  have hae : ∀ᵐ req ∂M.arrivalMeasure, ‖req.1 j‖ ≤ ∑ i, M.r i j := by
    rw [FiniteRewardModel.arrivalMeasure_def, ae_iff]
    have hmset : MeasurableSet {req : Request m | ¬ ‖req.1 j‖ ≤ ∑ i, M.r i j} :=
      (measurableSet_le hmeas.norm measurable_const).compl
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_requestEmbed M i) hmset]
    have hpre : (fun u : ℝ ↦ (M.r i, fun k ↦ M.b i k * u)) ⁻¹'
        {req : Request m | ¬ ‖req.1 j‖ ≤ ∑ k, M.r k j} = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.norm_eq_abs, not_le,
        Set.mem_empty_iff_false, iff_false, not_lt]
      rw [abs_of_nonneg (M.r_nonneg i j)]
      exact Finset.single_le_sum (fun k _ ↦ M.r_nonneg k j) (Finset.mem_univ i)
    rw [hpre, measure_empty, mul_zero]
  exact Integrable.of_bound hmeas.aestronglyMeasurable (∑ i, M.r i j) hae

/-- Any feasible online policy has nonnegative regret under a `FiniteRewardModel`. -/
theorem FiniteRewardModel.regret_nonneg {m n T : ℕ} (M : FiniteRewardModel m n)
    {c : Fin m → ℝ} {π : OnlinePolicy m T} (hfeas : π.IsFeasible c) :
    0 ≤ regret M.arrivalMeasure c π :=
  regret_nonneg_of_integrable hfeas M.ae_arrivalMeasure_size_nonneg
    M.integrable_reward_arrivalMeasure

/-- Resource-independence condition: rewards depend only on the request type (`M.r i j = rVal i`)
and all size weights equal `1` (`M.b i j = 1`). -/
def IsResourceIndep {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ) : Prop :=
  (∀ i j, M.r i j = rVal i) ∧ (∀ i j, M.b i j = 1)

/-- Characterization of `IsResourceIndep`. -/
theorem isResourceIndep_iff {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ) :
    IsResourceIndep M rVal ↔ (∀ i j, M.r i j = rVal i) ∧ (∀ i j, M.b i j = 1) :=
  (Iff.rfl)

/-- Feasibility predicate for `x : Fin n → Fin m → ℝ → ℝ` in the prophet LP upper bound with
capacity vector `c` and horizon `T`. -/
def IsLPUBFeasible {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ) (T : ℕ)
    (x : Fin n → Fin m → ℝ → ℝ) : Prop :=
  (∀ i j, Measurable (x i j)) ∧
    (∀ i j, M.p i ≠ 0 → T ≠ 0 → Integrable (fun u ↦ u * x i j u) (M.sizeLaw i)) ∧
    (∀ i u j, 0 ≤ x i j u ∧ x i j u ≤ 1) ∧
    (∀ i u, ∑ j, x i j u ≤ 1) ∧
    (∀ j, (T : ℝ) * ∑ i, M.p i * M.b i j * ∫ u, u * x i j u ∂(M.sizeLaw i) ≤ c j)

/-- Characterization of `IsLPUBFeasible`. -/
theorem isLPUBFeasible_iff {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ) (T : ℕ)
    (x : Fin n → Fin m → ℝ → ℝ) :
    IsLPUBFeasible M c T x ↔
      (∀ i j, Measurable (x i j)) ∧
        (∀ i j, M.p i ≠ 0 → T ≠ 0 → Integrable (fun u ↦ u * x i j u) (M.sizeLaw i)) ∧
        (∀ i u j, 0 ≤ x i j u ∧ x i j u ≤ 1) ∧
        (∀ i u, ∑ j, x i j u ≤ 1) ∧
        (∀ j, (T : ℝ) * ∑ i, M.p i * M.b i j * ∫ u, u * x i j u ∂(M.sizeLaw i) ≤ c j) :=
  (Iff.rfl)

/-- Objective value of `x` in the prophet LP upper bound over horizon `T`. -/
noncomputable def lpUBObj {m n : ℕ} (M : FiniteRewardModel m n) (T : ℕ)
    (x : Fin n → Fin m → ℝ → ℝ) : ℝ :=
  (T : ℝ) * ∑ i : Fin n, M.p i * ∫ u, (∑ j : Fin m, M.r i j * x i j u) ∂(M.sizeLaw i)

/-- Unfolding lemma for `lpUBObj`. -/
theorem lpUBObj_def {m n : ℕ} (M : FiniteRewardModel m n) (T : ℕ)
    (x : Fin n → Fin m → ℝ → ℝ) :
    lpUBObj M T x =
      (T : ℝ) * ∑ i : Fin n, M.p i * ∫ u, (∑ j : Fin m, M.r i j * x i j u) ∂(M.sizeLaw i) :=
  (rfl)

/-- Optimal value `LP^{UB}` of the prophet LP upper bound with capacity vector `c` and horizon `T`.
-/
noncomputable def lpUBVal {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ) (T : ℕ) : ℝ :=
  sSup ((lpUBObj M T) '' {x | IsLPUBFeasible M c T x})

/-- Unfolding lemma for `lpUBVal`. -/
theorem lpUBVal_def {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ) (T : ℕ) :
    lpUBVal M c T = sSup ((lpUBObj M T) '' {x | IsLPUBFeasible M c T x}) := (rfl)

/-- The zero policy is feasible for `LP^{UB}` whenever all capacities are nonnegative. -/
theorem isLPUBFeasible_zero {m n : ℕ} (M : FiniteRewardModel m n) {c : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ c j) (T : ℕ) :
    IsLPUBFeasible M c T (fun _ _ _ ↦ 0) :=
  ⟨fun _ _ ↦ measurable_const, fun _ _ _ _ ↦ by simp,
    fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ by simp, fun j ↦ by simp [hc j]⟩

/-- The image of `lpUBObj` over feasible solutions is bounded above. -/
theorem bddAbove_lpUBObj_image {m n : ℕ} (M : FiniteRewardModel m n) (c : Fin m → ℝ) (T : ℕ) :
    BddAbove ((lpUBObj M T) '' {x | IsLPUBFeasible M c T x}) := by
  refine ⟨(T : ℝ) * ∑ i : Fin n, M.p i * ∑ j : Fin m, M.r i j, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [lpUBObj_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg T)
  refine mul_le_mul_of_nonneg_left ?_ (M.p_nonneg i)
  have hbd : ∀ u, ∑ j : Fin m, M.r i j * x i j u ≤ ∑ j : Fin m, M.r i j := fun u ↦
    Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (M.r_nonneg i j) (hx.2.2.1 i u j).2
  have hint : Integrable (fun u ↦ ∑ j : Fin m, M.r i j * x i j u) (M.sizeLaw i) := by
    refine Integrable.of_bound ?_ (∑ j : Fin m, M.r i j) ?_
    · exact (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (hx.1 i j)).aestronglyMeasurable
    · refine ae_of_all _ fun u ↦ ?_
      have h0 : 0 ≤ ∑ j : Fin m, M.r i j * x i j u :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.r_nonneg i j) (hx.2.2.1 i u j).1
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hbd u
  calc
    ∫ u, (∑ j : Fin m, M.r i j * x i j u) ∂(M.sizeLaw i)
      ≤ ∫ _u, (∑ j : Fin m, M.r i j) ∂(M.sizeLaw i) :=
        integral_mono hint (integrable_const _) hbd
    _ = ∑ j : Fin m, M.r i j := by simp

/-- Any `IsLPUBFeasible` solution has objective value at most `lpUBVal`. -/
theorem lpUBObj_le_lpUBVal {m n : ℕ} (M : FiniteRewardModel m n) {c : Fin m → ℝ} {T : ℕ}
    {x : Fin n → Fin m → ℝ → ℝ} (hx : IsLPUBFeasible M c T x) :
    lpUBObj M T x ≤ lpUBVal M c T :=
  le_csSup (bddAbove_lpUBObj_image M c T) ⟨x, hx, rfl⟩

/-- `lpUBVal` is nonnegative whenever all capacities are nonnegative. -/
theorem lpUBVal_nonneg {m n : ℕ} (M : FiniteRewardModel m n) {c : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ c j) (T : ℕ) :
    0 ≤ lpUBVal M c T := by
  have h0 := lpUBObj_le_lpUBVal M (isLPUBFeasible_zero M hc T)
  simpa [lpUBObj_def] using h0

/-- Feasibility predicate for `x : Fin m → ℝ → ℝ` in the `i`-th type sub-LP with allocated
capacity vector `cTilde` and `rem` remaining time periods. -/
def IsSubLPFeasible {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (cTilde : Fin m → ℝ)
    (rem : ℕ) (x : Fin m → ℝ → ℝ) : Prop :=
  (∀ j, Measurable (x j)) ∧
    (∀ j, M.p i ≠ 0 → rem ≠ 0 → Integrable (fun u ↦ u * x j u) (M.sizeLaw i)) ∧
    (∀ u j, 0 ≤ x j u ∧ x j u ≤ 1) ∧
    (∀ u, ∑ j, x j u ≤ 1) ∧
    (∀ j, (rem : ℝ) * M.p i * M.b i j * ∫ u, u * x j u ∂(M.sizeLaw i) ≤ cTilde j)

/-- Characterization of `IsSubLPFeasible`. -/
theorem isSubLPFeasible_iff {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cTilde : Fin m → ℝ) (rem : ℕ) (x : Fin m → ℝ → ℝ) :
    IsSubLPFeasible M i cTilde rem x ↔
      (∀ j, Measurable (x j)) ∧
        (∀ j, M.p i ≠ 0 → rem ≠ 0 → Integrable (fun u ↦ u * x j u) (M.sizeLaw i)) ∧
        (∀ u j, 0 ≤ x j u ∧ x j u ≤ 1) ∧
        (∀ u, ∑ j, x j u ≤ 1) ∧
        (∀ j, (rem : ℝ) * M.p i * M.b i j * ∫ u, u * x j u ∂(M.sizeLaw i) ≤ cTilde j) :=
  (Iff.rfl)

/-- Objective value of `x` in the `i`-th type sub-LP with `rem` remaining periods. -/
noncomputable def subLPObj {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (x : Fin m → ℝ → ℝ) : ℝ :=
  (rem : ℝ) * M.p i * ∫ u, (∑ j : Fin m, M.r i j * x j u) ∂(M.sizeLaw i)

/-- Unfolding lemma for `subLPObj`. -/
theorem subLPObj_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (x : Fin m → ℝ → ℝ) :
    subLPObj M i rem x =
      (rem : ℝ) * M.p i * ∫ u, (∑ j : Fin m, M.r i j * x j u) ∂(M.sizeLaw i) :=
  (rfl)

/-- Optimal value `G_i(cTilde, rem)` of the `i`-th type sub-LP with `rem` remaining periods and
allocated capacity `cTilde`. -/
noncomputable def subLPVal {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cTilde : Fin m → ℝ) (rem : ℕ) : ℝ :=
  sSup ((subLPObj M i rem) '' {x | IsSubLPFeasible M i cTilde rem x})

/-- Unfolding lemma for `subLPVal`. -/
theorem subLPVal_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cTilde : Fin m → ℝ) (rem : ℕ) :
    subLPVal M i cTilde rem =
      sSup ((subLPObj M i rem) '' {x | IsSubLPFeasible M i cTilde rem x}) :=
  (rfl)

/-- The zero policy is feasible for the `i`-th sub-LP whenever `cTilde` is nonnegative. -/
theorem isSubLPFeasible_zero {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) (rem : ℕ) :
    IsSubLPFeasible M i cTilde rem (fun _ _ ↦ 0) :=
  ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ by simp,
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp, fun j ↦ by simp [hc j]⟩

/-- The image of `subLPObj` over feasible sub-LP solutions is bounded above. -/
theorem bddAbove_subLPObj_image {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cTilde : Fin m → ℝ) (rem : ℕ) :
    BddAbove ((subLPObj M i rem) '' {x | IsSubLPFeasible M i cTilde rem x}) := by
  refine ⟨(rem : ℝ) * M.p i * ∑ j : Fin m, M.r i j, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [subLPObj_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg rem) (M.p_nonneg i))
  have hbd : ∀ u, ∑ j : Fin m, M.r i j * x j u ≤ ∑ j : Fin m, M.r i j := fun u ↦
    Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (M.r_nonneg i j) (hx.2.2.1 u j).2
  have hint : Integrable (fun u ↦ ∑ j : Fin m, M.r i j * x j u) (M.sizeLaw i) := by
    refine Integrable.of_bound ?_ (∑ j : Fin m, M.r i j) ?_
    · exact (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (hx.1 j)).aestronglyMeasurable
    · refine ae_of_all _ fun u ↦ ?_
      have h0 : 0 ≤ ∑ j : Fin m, M.r i j * x j u :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.r_nonneg i j) (hx.2.2.1 u j).1
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hbd u
  calc
    ∫ u, (∑ j : Fin m, M.r i j * x j u) ∂(M.sizeLaw i)
      ≤ ∫ _u, (∑ j : Fin m, M.r i j) ∂(M.sizeLaw i) :=
        integral_mono hint (integrable_const _) hbd
    _ = ∑ j : Fin m, M.r i j := by simp

/-- Any `IsSubLPFeasible` solution has objective value at most `subLPVal`. -/
theorem subLPObj_le_subLPVal {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    {cTilde : Fin m → ℝ} {rem : ℕ} {x : Fin m → ℝ → ℝ} (hx : IsSubLPFeasible M i cTilde rem x) :
    subLPObj M i rem x ≤ subLPVal M i cTilde rem :=
  le_csSup (bddAbove_subLPObj_image M i cTilde rem) ⟨x, hx, rfl⟩

/-- `subLPVal` is nonnegative whenever `cTilde` is nonnegative. -/
theorem subLPVal_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    {cTilde : Fin m → ℝ} (hc : ∀ j, 0 ≤ cTilde j) (rem : ℕ) :
    0 ≤ subLPVal M i cTilde rem := by
  have h0 := subLPObj_le_subLPVal M (isSubLPFeasible_zero M i hc rem)
  simpa [subLPObj_def] using h0

end Papers.arxiv_2012_07933

end
