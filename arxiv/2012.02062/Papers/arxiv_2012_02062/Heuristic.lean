module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Ricardo Gázquez, Marina
   Leal, "Reallocating and Sharing Health Equipments in Sanitary Emergency Situations: The
   COVID-19 Case in Spain", arXiv:2012.02062, https://arxiv.org/abs/2012.02062, DOI:
   https://doi.org/10.1007/s11750-022-00643-3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02062.Objectives

import Mathlib.Tactic.Linarith

/-!
# Rolling-Horizon Math-Heuristic Procedure

Formalizes the Section 4 rolling-horizon decomposition (`Algorithm 1`, its repaired global
feasibility theorems, and sequential optimal solvability) for Blanco, Gázquez, and Leal,
*Reallocating and Sharing Health Equipments in Sanitary Emergency Situations: The COVID-19 Case in
Spain*.

## Main declarations

* `Papers.arxiv_2012_02062.IsHorizonBreaks`, `subEnd`, `subperiod`, `lookaheadEnd`,
  `lookaheadSubperiod`, `literalSubEnd`, `literalLookaheadEnd`, `subperiodIndex`: horizon
  breakpoints `1 = t₀ < t₁ < ⋯ < t_K = q`, repaired disjoint covering subperiods `T_k`,
  lookahead subperiods `T_k^+`, literal source subperiods, and unique period-to-subperiod indexing.
* `Papers.arxiv_2012_02062.gluePlans`, `receivedFromInterval`, `inTransitArrivals`,
  `historyCarryOver`, `markovInitStock`: glued multi-subperiod allocation plans, history-aware and
  Markovian carry-over inventories, cross-boundary in-transit arrivals, and exact trajectory
  decomposition theorems (`preDemandStock_gluePlans`, `nonCoveredDemand_gluePlans`,
  `historyCarryOver_succ`).
* `Papers.arxiv_2012_02062.isGloballyFeasible_gluePlans_of_noCrossArrivals`,
  `isGloballyFeasible_gluePlans_of_delay_le_one`, `isGloballyFeasible_gluePlans_of_pipeline`,
  `isGloballyFeasible_gluePlans_of_uncapacitated`, `exists_markovHeuristic_feasible`: repaired
  rolling-horizon global feasibility and sequential attainment under uncapacitated storage.

## Source correspondence

* `Redistribution_Arxiv.tex`, Section 4 (lines 349–426, Algorithm 1): rolling-horizon
  decomposition into `T_k`, `T_k^+`, carry-over stock `s_i^0(k)`, Algorithm 1, repaired
  feasibility theorems, and sequential attainment.
* Compiling counterexamples for the four Section 4 statement/proof discrepancies (Algorithm 1 and
  lines 359–424) are provided in `Counterexamples.lean` and documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2012_02062

/-! ### Horizon Breakpoints, Literal vs. Repaired Subperiods, and Indexing -/

section HorizonPartitions

/-- Strictly increasing horizon breakpoints `1 = breaks 0 < breaks 1 < ⋯ < breaks K = q` with
`1 ≤ K` subperiods. -/
def IsHorizonBreaks (q K : ℕ) (breaks : ℕ → ℕ) : Prop :=
  1 ≤ K ∧ breaks 0 = 1 ∧ (∀ k, k < K → breaks k < breaks (k + 1)) ∧ breaks K = q

/-- Definitional characterization of `IsHorizonBreaks`. -/
lemma isHorizonBreaks_def (q K : ℕ) (breaks : ℕ → ℕ) :
    IsHorizonBreaks q K breaks =
      (1 ≤ K ∧ breaks 0 = 1 ∧ (∀ k, k < K → breaks k < breaks (k + 1)) ∧ breaks K = q) := rfl

namespace IsHorizonBreaks

variable {q K : ℕ} {breaks : ℕ → ℕ}

/-- Every valid horizon partition has at least one subperiod (`1 ≤ K`). -/
theorem one_le_K (h : IsHorizonBreaks q K breaks) : 1 ≤ K := h.1

/-- The initial breakpoint equals period `1` (`breaks 0 = 1`). -/
theorem breaks_zero (h : IsHorizonBreaks q K breaks) : breaks 0 = 1 := h.2.1

/-- Breakpoints strictly increase at each step `k < K`. -/
theorem step_lt (h : IsHorizonBreaks q K breaks) {k : ℕ} (hk : k < K) :
    breaks k < breaks (k + 1) := h.2.2.1 k hk

/-- The terminal breakpoint equals the horizon length `q` (`breaks K = q`). -/
theorem breaks_K (h : IsHorizonBreaks q K breaks) : breaks K = q := h.2.2.2

/-- Breakpoints are monotone for indices `k₁ ≤ k₂ ≤ K`. -/
theorem le_of_le (h : IsHorizonBreaks q K breaks) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ K) :
    breaks k₁ ≤ breaks k₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  clear hk₁₂
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : breaks (k₁ + m) < breaks (k₁ + m + 1) := h.step_lt (by omega)
    have hle : breaks k₁ ≤ breaks (k₁ + m) := ih (by omega)
    rw [← Nat.add_assoc]
    exact hle.trans hlt.le

/-- Breakpoints are strictly increasing for indices `k₁ < k₂ ≤ K`. -/
theorem lt_of_lt (h : IsHorizonBreaks q K breaks) {k₁ k₂ : ℕ} (hk₁₂ : k₁ < k₂) (hk₂ : k₂ ≤ K) :
    breaks k₁ < breaks k₂ :=
  lt_of_lt_of_le (h.step_lt (by omega)) (h.le_of_le hk₁₂ hk₂)

/-- Every breakpoint up to `K` is at least `1`. -/
theorem one_le_breaks (h : IsHorizonBreaks q K breaks) {k : ℕ} (hk : k ≤ K) :
    1 ≤ breaks k := by
  have := h.le_of_le (Nat.zero_le k) hk
  rwa [h.breaks_zero] at this

/-- Every breakpoint up to `K` is at most the horizon length `q`. -/
theorem breaks_le_q (h : IsHorizonBreaks q K breaks) {k : ℕ} (hk : k ≤ K) : breaks k ≤ q := by
  have := h.le_of_le hk le_rfl
  rwa [h.breaks_K] at this

/-- Any horizon admitting a valid partition into `K ≥ 1` subperiods satisfies `2 ≤ q`. -/
theorem two_le_q (h : IsHorizonBreaks q K breaks) : 2 ≤ q := by
  have h1 := h.one_le_breaks (Nat.zero_le K)
  have hlt := h.lt_of_lt h.one_le_K le_rfl
  rw [h.breaks_zero, h.breaks_K] at hlt
  omega

end IsHorizonBreaks

/-- Literal subperiod upper endpoint `breaks (k + 1) - 1` appearing in the compiled paper for
every `k < K` (omitting `q = breaks K` when `k = K - 1`). -/
def literalSubEnd (breaks : ℕ → ℕ) (k : ℕ) : ℕ :=
  breaks (k + 1) - 1

/-- Definitional formula for `literalSubEnd`. -/
lemma literalSubEnd_def (breaks : ℕ → ℕ) (k : ℕ) :
    literalSubEnd breaks k = breaks (k + 1) - 1 := rfl

/-- Literal lookahead subperiod upper endpoint `if k + 1 < K then breaks (k + 1) else breaks K - 1`.
-/
def literalLookaheadEnd (breaks : ℕ → ℕ) (K k : ℕ) : ℕ :=
  if k + 1 < K then breaks (k + 1) else breaks K - 1

/-- Definitional formula for `literalLookaheadEnd`. -/
lemma literalLookaheadEnd_def (breaks : ℕ → ℕ) (K k : ℕ) :
    literalLookaheadEnd breaks K k =
      if k + 1 < K then breaks (k + 1) else breaks K - 1 := rfl

/-- Under the literal subperiod endpoints `T_k = [t_{k-1}, t_k - 1]` (`k = 1..K`) and `T_K^+ = T_K`,
the terminal period `q` belongs to none of the literal intervals `T_k` and not to `T_K^+`. -/
theorem literalSubperiod_not_mem_q {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) :
    (∀ k < K, q ∉ Finset.Icc (breaks k) (literalSubEnd breaks k)) ∧
      q ∉ Finset.Icc (breaks (K - 1)) (literalLookaheadEnd breaks K (K - 1)) := by
  have hq : 2 ≤ q := h.two_le_q
  refine ⟨fun k hk hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have hle := (Finset.mem_Icc.mp hmem).2
    have hbk : breaks (k + 1) ≤ q := h.breaks_le_q hk
    rw [literalSubEnd_def] at hle
    omega
  · have hle := (Finset.mem_Icc.mp hmem).2
    have hnot : ¬ ((K - 1) + 1 < K) := by have := h.one_le_K; omega
    have hlook : literalLookaheadEnd breaks K (K - 1) = breaks K - 1 := by
      rw [literalLookaheadEnd_def, ite_eq_right_iff]
      intro hc
      exact False.elim (hnot hc)
    rw [hlook, h.breaks_K] at hle
    omega

/-- Repaired disjoint covering subperiod upper endpoint: `breaks (k + 1) - 1` for `k + 1 < K`,
and `breaks K = q` for the terminal interval `k = K - 1`. -/
def subEnd (breaks : ℕ → ℕ) (K k : ℕ) : ℕ :=
  if k + 1 < K then breaks (k + 1) - 1 else breaks K

/-- Definitional formula for `subEnd`. -/
lemma subEnd_def (breaks : ℕ → ℕ) (K k : ℕ) :
    subEnd breaks K k = if k + 1 < K then breaks (k + 1) - 1 else breaks K := rfl

@[simp]
theorem subEnd_of_lt {breaks : ℕ → ℕ} {K k : ℕ} (hk : k + 1 < K) :
    subEnd breaks K k = breaks (k + 1) - 1 := by
  rw [subEnd_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk)

@[simp]
theorem subEnd_last {breaks : ℕ → ℕ} {K : ℕ} (hK : 1 ≤ K) :
    subEnd breaks K (K - 1) = breaks K := by
  rw [subEnd_def]
  exact ite_eq_right_iff.mpr fun hlt ↦ by omega

/-- Repaired disjoint covering subperiod `T_{k+1} = [breaks k, subEnd breaks K k]` (`k < K`). -/
def subperiod (breaks : ℕ → ℕ) (K k : ℕ) : Finset ℕ :=
  Finset.Icc (breaks k) (subEnd breaks K k)

/-- Definitional formula for `subperiod`. -/
lemma subperiod_def (breaks : ℕ → ℕ) (K k : ℕ) :
    subperiod breaks K k = Finset.Icc (breaks k) (subEnd breaks K k) := rfl

/-- Repaired lookahead subperiod upper endpoint: `breaks (k + 1)` for all `k < K`. -/
def lookaheadEnd (breaks : ℕ → ℕ) (K k : ℕ) : ℕ :=
  if k + 1 < K then breaks (k + 1) else breaks K

/-- Definitional formula for `lookaheadEnd`. -/
lemma lookaheadEnd_def (breaks : ℕ → ℕ) (K k : ℕ) :
    lookaheadEnd breaks K k = if k + 1 < K then breaks (k + 1) else breaks K := rfl

/-- For every `k < K`, `lookaheadEnd breaks K k` equals `breaks (k + 1)`. -/
theorem lookaheadEnd_eq_breaks_succ {breaks : ℕ → ℕ} {K k : ℕ} (hk : k < K) :
    lookaheadEnd breaks K k = breaks (k + 1) := by
  rw [lookaheadEnd_def]; split_ifs with hlt
  · rfl
  · rw [show k + 1 = K by omega]

/-- The committed subperiod endpoint never exceeds the lookahead endpoint. -/
theorem subEnd_le_lookaheadEnd (breaks : ℕ → ℕ) (K k : ℕ) :
    subEnd breaks K k ≤ lookaheadEnd breaks K k := by
  rw [subEnd_def, lookaheadEnd_def]
  split_ifs
  · exact Nat.sub_le _ 1
  · exact le_rfl

/-- Repaired lookahead subperiod `T_{k+1}^+ = [breaks k, lookaheadEnd breaks K k]`. -/
def lookaheadSubperiod (breaks : ℕ → ℕ) (K k : ℕ) : Finset ℕ :=
  Finset.Icc (breaks k) (lookaheadEnd breaks K k)

/-- Definitional formula for `lookaheadSubperiod`. -/
lemma lookaheadSubperiod_def (breaks : ℕ → ℕ) (K k : ℕ) :
    lookaheadSubperiod breaks K k = Finset.Icc (breaks k) (lookaheadEnd breaks K k) := rfl

/-- Every covering subperiod `subperiod breaks K k` is contained in `lookaheadSubperiod`. -/
theorem subperiod_subset_lookahead (breaks : ℕ → ℕ) (K k : ℕ) :
    subperiod breaks K k ⊆ lookaheadSubperiod breaks K k := by
  rw [subperiod_def, lookaheadSubperiod_def]
  exact Finset.Icc_subset_Icc_right (subEnd_le_lookaheadEnd breaks K k)

/-- Every covering subperiod `subperiod breaks K k` (`k < K`) is nonempty. -/
theorem subperiod_nonempty {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks)
    {k : ℕ} (hk : k < K) : (subperiod breaks K k).Nonempty := by
  rw [subperiod_def, Finset.nonempty_Icc, subEnd_def]
  split_ifs with hlt
  · have := h.step_lt hk; omega
  · have := h.step_lt hk; rw [show k + 1 = K by omega] at this; omega

/-- Every covering subperiod `subperiod breaks K k` (`k < K`) lies inside `Finset.Icc 1 q`. -/
theorem subperiod_subset_Icc {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks)
    {k : ℕ} (hk : k < K) : subperiod breaks K k ⊆ Finset.Icc 1 q := by
  rw [subperiod_def]
  refine Finset.Icc_subset_Icc (h.one_le_breaks hk.le) ?_
  rw [subEnd_def]; split_ifs with hlt
  · exact (Nat.sub_le _ 1).trans (h.breaks_le_q hk)
  · rw [h.breaks_K]

/-- The covering subperiods `subperiod breaks K k` (`k < K`) are pairwise disjoint. -/
theorem subperiod_pairwise_disjoint {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) :
    Set.PairwiseDisjoint ↑(Finset.range K) (subperiod breaks K) := by
  intro k₁ hk₁ k₂ hk₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [subperiod_def, Finset.mem_Icc] at ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : k₁ + 1 < K := by omega
    have ht1 : t ≤ breaks (k₁ + 1) - 1 := by
      have hh := ht₁.2
      rwa [subEnd_of_lt hlt'] at hh
    have h1 : 1 ≤ breaks (k₁ + 1) := h.one_le_breaks hlt'.le
    have hle : breaks (k₁ + 1) ≤ breaks k₂ := h.le_of_le hlt hk₂.le
    omega
  · have hlt' : k₂ + 1 < K := by omega
    have ht2 : t ≤ breaks (k₂ + 1) - 1 := by
      have hh := ht₂.2
      rwa [subEnd_of_lt hlt'] at hh
    have h1 : 1 ≤ breaks (k₂ + 1) := h.one_le_breaks hlt'.le
    have hle : breaks (k₂ + 1) ≤ breaks k₁ := h.le_of_le hgt hk₁.le
    omega

/-- **Exact horizon partition theorem**: the repaired subperiods `subperiod breaks K k`
(`k < K`) partition `Finset.Icc 1 q` pairwise disjointly. -/
theorem biUnion_subperiod_eq_Icc {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) :
    (Finset.range K).biUnion (subperiod breaks K) = Finset.Icc 1 q := by
  ext t
  rw [Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, ht⟩
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.mp (subperiod_subset_Icc h hk ht)
  · rintro ⟨ht1, htq⟩
    have hK := h.one_le_K
    have hne : ((Finset.range K).filter fun m ↦ breaks m ≤ t).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK, by rw [h.breaks_zero]; exact ht1⟩⟩
    let k := ((Finset.range K).filter fun m ↦ breaks m ≤ t).max' hne
    have hk_mem := Finset.max'_mem _ hne
    rw [Finset.mem_filter, Finset.mem_range] at hk_mem
    refine ⟨k, Finset.mem_range.mpr hk_mem.1, Finset.mem_Icc.mpr ⟨hk_mem.2, ?_⟩⟩
    rw [subEnd_def]; split_ifs with hlt
    · have hnot : t < breaks (k + 1) := by
        by_contra hle
        push Not at hle
        have hmem_succ : k + 1 ∈ (Finset.range K).filter fun m ↦ breaks m ≤ t :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩
        have hle' := Finset.le_max' ((Finset.range K).filter fun m ↦ breaks m ≤ t)
          (k + 1) hmem_succ
        omega
      omega
    · rw [h.breaks_K]; exact htq

/-- For every period `t ∈ [1, q]`, there is a unique index `k < K` with `t ∈ subperiod breaks K k`.
-/
theorem exists_unique_subperiod_mem {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 q) : ∃! k, k < K ∧ t ∈ subperiod breaks K k := by
  rw [← biUnion_subperiod_eq_Icc h, Finset.mem_biUnion] at ht
  rcases ht with ⟨k, hk, hmem⟩
  rw [Finset.mem_range] at hk
  refine ⟨k, ⟨hk, hmem⟩, fun m ⟨hm, hmem'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp
    (subperiod_pairwise_disjoint h (Finset.mem_range.mpr hm) (Finset.mem_range.mpr hk) hne)
    hmem' hmem

/-- Canonical index `k < K` assigning each period `t` to its covering subperiod. -/
def subperiodIndex (breaks : ℕ → ℕ) (K t : ℕ) : ℕ :=
  (Finset.range K).sup fun k ↦ if breaks k ≤ t then k else 0

/-- Definitional formula for `subperiodIndex`. -/
lemma subperiodIndex_def (breaks : ℕ → ℕ) (K t : ℕ) :
    subperiodIndex breaks K t = (Finset.range K).sup fun k ↦ if breaks k ≤ t then k else 0 := rfl

/-- The canonical subperiod index `subperiodIndex breaks K t` is strictly less than `K`. -/
theorem subperiodIndex_lt (breaks : ℕ → ℕ) {K : ℕ} (hK : 1 ≤ K) (t : ℕ) :
    subperiodIndex breaks K t < K := by
  rw [subperiodIndex_def]
  rw [Finset.sup_lt_iff hK]
  intro m hm
  rw [Finset.mem_range] at hm
  split_ifs <;> omega

/-- If `t ∈ subperiod breaks K k` (`k < K`), then `subperiodIndex breaks K t = k`. -/
theorem subperiodIndex_eq_of_mem {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks)
    {k t : ℕ} (hk : k < K) (ht : t ∈ subperiod breaks K k) :
    subperiodIndex breaks K t = k := by
  rw [subperiod_def, Finset.mem_Icc] at ht
  rw [subperiodIndex_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    split_ifs with hbm
    · by_contra hgt
      push Not at hgt
      have hlt : k + 1 < K := by omega
      have hbt : t ≤ breaks (k + 1) - 1 := by
        have hht := ht.2
        rwa [subEnd_of_lt hlt] at hht
      have h1 : 1 ≤ breaks (k + 1) := h.one_le_breaks hlt.le
      have hle := h.le_of_le (by omega : k + 1 ≤ m) hm.le
      omega
    · exact Nat.zero_le k
  · have hle := Finset.le_sup (f := fun m ↦ if breaks m ≤ t then m else 0) (Finset.mem_range.mpr hk)
    simpa [ht.1] using hle

/-- Every period `t ∈ [1, q]` belongs to `subperiod breaks K (subperiodIndex breaks K t)`. -/
theorem mem_subperiod_subperiodIndex {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 q) :
    t ∈ subperiod breaks K (subperiodIndex breaks K t) := by
  obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
  rwa [subperiodIndex_eq_of_mem h hk hmem]

end HorizonPartitions

/-! ### Gluing Subperiod Plans and Trajectory Decomposition -/

section Gluing

variable {V P Ω : Type*}

/-- Glues a family `subPlan : ℕ → AllocationPlan V P` across the horizon partition determined by
`breaks` and `K`. -/
def gluePlans (breaks : ℕ → ℕ) (K : ℕ) (subPlan : ℕ → AllocationPlan V P) :
    AllocationPlan V P where
  share i l t := (subPlan (subperiodIndex breaks K t)).share i l t
  ship i j t := (subPlan (subperiodIndex breaks K t)).ship i j t
  load i j t := (subPlan (subperiodIndex breaks K t)).load i j t

/-- Definitional formula for `gluePlans`. -/
lemma gluePlans_def (breaks : ℕ → ℕ) (K : ℕ) (subPlan : ℕ → AllocationPlan V P) :
    gluePlans breaks K subPlan =
      { share := fun i l t ↦ (subPlan (subperiodIndex breaks K t)).share i l t
        ship := fun i j t ↦ (subPlan (subperiodIndex breaks K t)).ship i j t
        load := fun i j t ↦ (subPlan (subperiodIndex breaks K t)).load i j t } := rfl

@[simp, grind =]
theorem gluePlans_share_apply (breaks : ℕ → ℕ) (K : ℕ) (subPlan : ℕ → AllocationPlan V P)
    (i : V) (l : P) (t : ℕ) :
    (gluePlans breaks K subPlan).share i l t =
      (subPlan (subperiodIndex breaks K t)).share i l t := rfl

@[simp, grind =]
theorem gluePlans_ship_apply (breaks : ℕ → ℕ) (K : ℕ) (subPlan : ℕ → AllocationPlan V P)
    (i j : V) (t : ℕ) :
    (gluePlans breaks K subPlan).ship i j t =
      (subPlan (subperiodIndex breaks K t)).ship i j t := rfl

@[simp, grind =]
theorem gluePlans_load_apply (breaks : ℕ → ℕ) (K : ℕ) (subPlan : ℕ → AllocationPlan V P)
    (i j : V) (t : ℕ) :
    (gluePlans breaks K subPlan).load i j t =
      (subPlan (subperiodIndex breaks K t)).load i j t := rfl

section GlueEval
variable {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks)
  (subPlan : ℕ → AllocationPlan V P)

include h in
/-- On subperiod `T_{k+1}` (`t ∈ subperiod breaks K k`), `gluePlans` takes `share` from
`subPlan k`. -/
theorem gluePlans_share_of_mem {k t : ℕ} (hk : k < K) (ht : t ∈ subperiod breaks K k)
    (i : V) (l : P) :
    (gluePlans breaks K subPlan).share i l t = (subPlan k).share i l t := by
  simp [subperiodIndex_eq_of_mem h hk ht]

include h in
/-- On subperiod `T_{k+1}` (`t ∈ subperiod breaks K k`), `gluePlans` takes `ship` from
`subPlan k`. -/
theorem gluePlans_ship_of_mem {k t : ℕ} (hk : k < K) (ht : t ∈ subperiod breaks K k)
    (i j : V) :
    (gluePlans breaks K subPlan).ship i j t = (subPlan k).ship i j t := by
  simp [subperiodIndex_eq_of_mem h hk ht]

include h in
/-- On subperiod `T_{k+1}` (`t ∈ subperiod breaks K k`), `gluePlans` takes `load` from
`subPlan k`. -/
theorem gluePlans_load_of_mem {k t : ℕ} (hk : k < K) (ht : t ∈ subperiod breaks K k)
    (i j : V) :
    (gluePlans breaks K subPlan).load i j t = (subPlan k).load i j t := by
  simp [subperiodIndex_eq_of_mem h hk ht]

include h in
/-- Gluing preserves `IsBinaryLoad` across `[1, q]` from subperiod `T_{k+1}` bounds. -/
theorem isBinaryLoad_gluePlans {net : SupplyNetwork V P}
    (hbin : ∀ k < K, IsBinaryLoad net (breaks k) (subEnd breaks K k) (subPlan k)) :
    IsBinaryLoad net 1 q (gluePlans breaks K subPlan) := by
  rw [isBinaryLoad_def]
  intro i j hij t ht
  obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
  rw [gluePlans_load_of_mem h subPlan hk hmem]
  exact hbin k hk i j hij t hmem

include h in
/-- Gluing preserves `(C₂)` across `[1, q]` from subperiod `T_{k+1}` constraints. -/
theorem constraintC2_gluePlans {net : SupplyNetwork V P}
    (hc2 : ∀ k < K, ConstraintC2 net (breaks k) (subEnd breaks K k) (subPlan k)) :
    ConstraintC2 net 1 q (gluePlans breaks K subPlan) := by
  rw [constraintC2_def]
  intro i j hij t ht
  obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
  rw [gluePlans_load_of_mem h subPlan hk hmem, gluePlans_ship_of_mem h subPlan hk hmem]
  exact hc2 k hk i j hij t hmem

include h in
/-- Gluing preserves `(C₃)` across `[1, q]` from subperiod `T_{k+1}` constraints. -/
theorem constraintC3_gluePlans [Fintype V] {net : SupplyNetwork V P}
    (hc3 : ∀ k < K, ConstraintC3 net (breaks k) (subEnd breaks K k) (subPlan k)) :
    ConstraintC3 net 1 q (gluePlans breaks K subPlan) := by
  rw [constraintC3_def]
  intro i t ht
  obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
  have hsum : (∑ j ∈ net.outReachable i, ((gluePlans breaks K subPlan).load i j t : ℝ)) =
      ∑ j ∈ net.outReachable i, ((subPlan k).load i j t : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [gluePlans_load_of_mem h subPlan hk hmem]
  rw [hsum]
  exact hc3 k hk i t hmem

include h in
/-- Gluing preserves `(C₄)` across `[1, q]` from subperiod `T_{k+1}` constraints. -/
theorem constraintC4_gluePlans {net : SupplyNetwork V P}
    (hc4 : ∀ k < K, ConstraintC4 net (breaks k) (subEnd breaks K k) (subPlan k)) :
    ConstraintC4 net 1 q (gluePlans breaks K subPlan) := by
  rw [constraintC4_def]
  intro l t ht
  obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
  have hsum : (∑ i ∈ net.groupNodes l, (gluePlans breaks K subPlan).share i l t) =
      ∑ i ∈ net.groupNodes l, (subPlan k).share i l t :=
    Finset.sum_congr rfl fun i _ ↦ gluePlans_share_of_mem h subPlan hk hmem i l
  rw [hsum]
  exact hc4 k hk l t hmem

include h in
/-- Gluing preserves `(C₅)` across `[1, q]` from subperiod `T_{k+1}` constraints. -/
theorem constraintC5_gluePlans {net : SupplyNetwork V P}
    (hc5 : ∀ k < K, ConstraintC5 net (breaks k) (subEnd breaks K k) (subPlan k)) :
    ConstraintC5 net 1 q (gluePlans breaks K subPlan) := by
  rw [constraintC5_def]
  intro i j r hij hjr t ht
  obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
  rw [gluePlans_load_of_mem h subPlan hk hmem, gluePlans_load_of_mem h subPlan hk hmem]
  exact hc5 k hk i j r hij hjr t hmem

end GlueEval

section PipelineAndCarryOver

private lemma withInitStock_eq_of_eq (net : SupplyNetwork V P) {s₁ s₂ : V → ℝ}
    (hs₁ : ∀ i, 0 ≤ s₁ i) (hs₂ : ∀ i, 0 ≤ s₂ i) (h : s₁ = s₂) :
    net.withInitStock s₁ hs₁ = net.withInitStock s₂ hs₂ := by
  subst h
  rfl

private lemma restrict_withInitStock (net : SupplyNetwork V P) (s₀ : V → ℝ) (hs₀ : ∀ i, 0 ≤ s₀ i)
    (a b : ℕ) (plan : AllocationPlan V P) :
    plan.restrict (net.withInitStock s₀ hs₀) a b = plan.restrict net a b := by
  have hreach_eq : ∀ i k : V, (net.withInitStock s₀ hs₀).Reachable i k = net.Reachable i k :=
    fun i k ↦ congrArg (fun G : WeightedDigraph V ↦ G.Reachable i k)
      (net.withInitStock_toWeightedDigraph s₀ hs₀)
  ext i k t
  · by_cases hmem : i ∈ net.groupNodes k ∧ t ∈ Finset.Icc a b
    · rw [AllocationPlan.restrict_share_of_mem (by simpa using hmem.1) hmem.2,
        AllocationPlan.restrict_share_of_mem hmem.1 hmem.2]
    · rw [AllocationPlan.restrict_share_of_not_mem (by simpa using hmem),
        AllocationPlan.restrict_share_of_not_mem hmem]
  · by_cases hmem : net.Reachable i k ∧ t ∈ Finset.Icc a b
    · rw [AllocationPlan.restrict_ship_of_mem ((hreach_eq i k).mpr hmem.1) hmem.2,
        AllocationPlan.restrict_ship_of_mem hmem.1 hmem.2]
    · rw [AllocationPlan.restrict_ship_of_not_mem (by simpa [hreach_eq i k] using hmem),
        AllocationPlan.restrict_ship_of_not_mem hmem]
  · by_cases hmem : net.Reachable i k ∧ t ∈ Finset.Icc a b
    · rw [AllocationPlan.restrict_load_of_mem ((hreach_eq i k).mpr hmem.1) hmem.2,
        AllocationPlan.restrict_load_of_mem hmem.1 hmem.2]
    · rw [AllocationPlan.restrict_load_of_not_mem (by simpa [hreach_eq i k] using hmem),
        AllocationPlan.restrict_load_of_not_mem hmem]

private lemma sum_icc_split_right {a m b : ℕ} (hm : 1 ≤ m) (ham : a ≤ m) (hmb : m ≤ b)
    (f : ℕ → ℝ) :
    ∑ t' ∈ Finset.Icc a b, f t' =
      ∑ t' ∈ Finset.Icc a (m - 1), f t' + ∑ t' ∈ Finset.Icc m b, f t' := by
  have hdisj : Disjoint (Finset.Icc a (m - 1)) (Finset.Icc m b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc a (m - 1) ∪ Finset.Icc m b = Finset.Icc a b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma sum_filter_icc_split_right {a m b : ℕ} (hm : 1 ≤ m) (ham : a ≤ m) (hmb : m ≤ b)
    (Ppred : ℕ → Prop) (f : ℕ → ℝ) :
    (∑ t' ∈ @Finset.filter ℕ Ppred (fun _ ↦ Classical.propDecidable _) (Finset.Icc a b),
        f t') =
      (∑ t' ∈ @Finset.filter ℕ Ppred (fun _ ↦ Classical.propDecidable _)
          (Finset.Icc a (m - 1)), f t') +
      (∑ t' ∈ @Finset.filter ℕ Ppred (fun _ ↦ Classical.propDecidable _) (Finset.Icc m b),
        f t') := by
  let s₁ := @Finset.filter ℕ Ppred (fun _ ↦ Classical.propDecidable _) (Finset.Icc a (m - 1))
  let s₂ := @Finset.filter ℕ Ppred (fun _ ↦ Classical.propDecidable _) (Finset.Icc m b)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _] at hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : s₁ ∪ s₂ =
      @Finset.filter ℕ Ppred (fun _ ↦ Classical.propDecidable _) (Finset.Icc a b) := by
    ext x
    simp only [s₁, s₂, Finset.mem_union,
      @Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _, Finset.mem_Icc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hP⟩ | ⟨⟨h1, h2⟩, hP⟩) <;> exact ⟨⟨by omega, by omega⟩, hP⟩
    · rintro ⟨⟨h1, h2⟩, hP⟩
      rcases le_or_gt x (m - 1) with hle | hgt
      · exact Or.inl ⟨⟨h1, hle⟩, hP⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hP⟩
  rw [← hunion, Finset.sum_union hdisj]

/-- Equipment delivered during `[a, b]` arriving at unit `i` by period `t`. -/
noncomputable def receivedFromInterval [Fintype V] (net : SupplyNetwork V P) (a b : ℕ)
    (plan : AllocationPlan V P) (i : V) (t : ℕ) : ℝ :=
  ∑ j ∈ net.inReachable i, ∑ t' ∈ @Finset.filter ℕ
    (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
    (fun _ ↦ Classical.propDecidable _) (Finset.Icc a b), (plan.ship j i t' : ℝ)

/-- Definitional formula for `receivedFromInterval`. -/
lemma receivedFromInterval_def [Fintype V] (net : SupplyNetwork V P) (a b : ℕ)
    (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    receivedFromInterval net a b plan i t =
      ∑ j ∈ net.inReachable i, ∑ t' ∈ @Finset.filter ℕ
        (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc a b), (plan.ship j i t' : ℝ) := rfl

/-- Shipments received over any dispatch window `[a, b]` are nonnegative. -/
theorem receivedFromInterval_nonneg [Fintype V] (net : SupplyNetwork V P) (a b : ℕ)
    (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    0 ≤ receivedFromInterval net a b plan i t :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Expresses `cumReceived` as `receivedFromInterval` over `[a, t]`. -/
theorem cumReceived_eq_receivedFromInterval [Fintype V] (net : SupplyNetwork V P) (a : ℕ)
    (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    cumReceived net a plan i t = receivedFromInterval net a t plan i t := rfl

/-- Splits `receivedFromInterval` over `[a, t]` at an intermediate breakpoint `m`. -/
theorem receivedFromInterval_split [Fintype V] (net : SupplyNetwork V P)
    {a m t : ℕ} (hm : 1 ≤ m) (ham : a ≤ m) (hmt : m ≤ t) (plan : AllocationPlan V P) (i : V) :
    receivedFromInterval net a t plan i t =
      receivedFromInterval net a (m - 1) plan i t + receivedFromInterval net m t plan i t := by
  rw [receivedFromInterval_def, receivedFromInterval_def, receivedFromInterval_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact sum_filter_icc_split_right hm ham hmt
    (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
    (fun t' ↦ (plan.ship j i t' : ℝ))

/-- Cumulative receipts at `b + 1` of a plan restricted to `[a, b]` equal dispatches from `[a, b]`
arriving by `b + 1`. -/
theorem receivedFromInterval_eq_cumReceived_restrict [Fintype V] (net : SupplyNetwork V P)
    {a b : ℕ} (hab : a ≤ b) (plan : AllocationPlan V P) (i : V) :
    cumReceived net a (plan.restrict net a b) i (b + 1) =
      receivedFromInterval net a b plan i (b + 1) := by
  rw [cumReceived_def, receivedFromInterval_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_reach := (WeightedDigraph.mem_inReachable _).mp hj
  have hsplit := sum_filter_icc_split_right (by omega : 1 ≤ b + 1)
    (show a ≤ b + 1 by omega) le_rfl
    (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ ((b + 1 : ℕ) : ℝ))
    (fun t' ↦ ((plan.restrict net a b).ship j i t' : ℝ))
  rw [hsplit]
  have h1 : (∑ t' ∈ @Finset.filter ℕ
      (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ ((b + 1 : ℕ) : ℝ))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc a ((b + 1) - 1)),
      ((plan.restrict net a b).ship j i t' : ℝ)) =
      ∑ t' ∈ @Finset.filter ℕ
        (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ ((b + 1 : ℕ) : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc a b), (plan.ship j i t' : ℝ) := by
    rw [show (b + 1) - 1 = b by rfl]
    refine Finset.sum_congr rfl fun t' ht' ↦ ?_
    have ht'_mem := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
    rw [AllocationPlan.restrict_ship_of_mem hj_reach ht'_mem.1]
  have h2 : (∑ t' ∈ @Finset.filter ℕ
      (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ ((b + 1 : ℕ) : ℝ))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc (b + 1) (b + 1)),
      ((plan.restrict net a b).ship j i t' : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun t' ht' ↦ ?_
    have ht'_mem := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
    have hmem : t' = b + 1 := by
      have hbt := Finset.mem_Icc.mp ht'_mem.1
      omega
    have hnot : ¬ (net.Reachable j i ∧ t' ∈ Finset.Icc a b) := fun h ↦ by
      have hbt := Finset.mem_Icc.mp h.2
      omega
    rw [AllocationPlan.restrict_ship_of_not_mem hnot, Nat.cast_zero]
  rw [h1, h2, add_zero]

/-- Cross-boundary in-transit shipments departed before `breaks k` whose arrival time satisfies
`breaks k < t' + ℓ_{ji} ≤ t`. -/
noncomputable def inTransitArrivals [Fintype V] (net : SupplyNetwork V P) (breaks : ℕ → ℕ)
    (k : ℕ) (plan : AllocationPlan V P) (i : V) (t : ℕ) : ℝ :=
  ∑ j ∈ net.inReachable i, ∑ t' ∈ @Finset.filter ℕ
    (fun t' ↦ (breaks k : ℝ) < (t' : ℝ) + net.shortestPathLength j i ∧
      (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
    (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 (breaks k - 1)), (plan.ship j i t' : ℝ)

/-- Definitional formula for `inTransitArrivals`. -/
lemma inTransitArrivals_def [Fintype V] (net : SupplyNetwork V P) (breaks : ℕ → ℕ) (k : ℕ)
    (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    inTransitArrivals net breaks k plan i t =
      ∑ j ∈ net.inReachable i, ∑ t' ∈ @Finset.filter ℕ
        (fun t' ↦ (breaks k : ℝ) < (t' : ℝ) + net.shortestPathLength j i ∧
          (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 (breaks k - 1)),
        (plan.ship j i t' : ℝ) := rfl

/-- Cross-boundary in-transit arrivals `inTransitArrivals` are nonnegative. -/
theorem inTransitArrivals_nonneg [Fintype V] (net : SupplyNetwork V P) (breaks : ℕ → ℕ) (k : ℕ)
    (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    0 ≤ inTransitArrivals net breaks k plan i t :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

@[simp]
theorem inTransitArrivals_zero [Fintype V] (net : SupplyNetwork V P) (breaks : ℕ → ℕ)
    (hb0 : breaks 0 = 1) (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    inTransitArrivals net breaks 0 plan i t = 0 := by
  rw [inTransitArrivals_def, hb0]
  have hEmpty : Finset.Icc 1 (1 - 1) = ∅ := by decide
  rw [hEmpty]
  simp

/-- Cross-boundary in-transit arrivals vanish whenever every incoming shortest-path time is
`≤ 1`. -/
theorem inTransitArrivals_eq_zero_of_delay_le_one [Fintype V] (net : SupplyNetwork V P)
    (breaks : ℕ → ℕ) (k : ℕ) (hb : 1 ≤ breaks k) (i : V)
    (hdel : ∀ j : V, net.Reachable j i → net.shortestPathLength j i ≤ 1)
    (plan : AllocationPlan V P) (t : ℕ) :
    inTransitArrivals net breaks k plan i t = 0 := by
  rw [inTransitArrivals_def]
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun t' ht' ↦ ?_
  exfalso
  have hjr := (WeightedDigraph.mem_inReachable _).mp hj
  have hmem := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
  have hle : t' ≤ breaks k - 1 := (Finset.mem_Icc.mp hmem.1).2
  have hcast : (t' : ℝ) ≤ ((breaks k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
  have hsub : ((breaks k - 1 : ℕ) : ℝ) = (breaks k : ℝ) - 1 := by
    rw [Nat.cast_sub hb, Nat.cast_one]
  linarith [hmem.2.1, hdel j hjr]

/-- Splits pre-boundary shipments arriving by `t ≥ breaks k` into those arriving by `breaks k`
and cross-boundary `inTransitArrivals`. -/
theorem receivedFromInterval_prev_eq_break_add_inTransit [Fintype V] (net : SupplyNetwork V P)
    (breaks : ℕ → ℕ) (k : ℕ) (plan : AllocationPlan V P) (i : V) {t : ℕ}
    (ht : breaks k ≤ t) :
    receivedFromInterval net 1 (breaks k - 1) plan i t =
      receivedFromInterval net 1 (breaks k - 1) plan i (breaks k) +
        inTransitArrivals net breaks k plan i t := by
  rw [receivedFromInterval_def, receivedFromInterval_def, inTransitArrivals_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbt : (breaks k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  let s₁ := @Finset.filter ℕ
    (fun t' : ℕ ↦ (t' : ℝ) + net.shortestPathLength j i ≤ (breaks k : ℝ))
    (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 (breaks k - 1))
  let s₂ := @Finset.filter ℕ
    (fun t' : ℕ ↦ (breaks k : ℝ) < (t' : ℝ) + net.shortestPathLength j i ∧
      (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
    (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 (breaks k - 1))
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _] at hx1 hx2
    linarith [hx1.2, hx2.2.1]
  have hunion : s₁ ∪ s₂ =
      @Finset.filter ℕ (fun t' : ℕ ↦ (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 (breaks k - 1)) := by
    ext x
    simp only [s₁, s₂, Finset.mem_union,
      @Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _]
    constructor
    · rintro (⟨hx, h1⟩ | ⟨hx, _, h2⟩)
      · exact ⟨hx, h1.trans hbt⟩
      · exact ⟨hx, h2⟩
    · rintro ⟨hx, hxt⟩
      rcases le_or_gt ((x : ℝ) + net.shortestPathLength j i) (breaks k : ℝ) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2, hxt⟩
  rw [← hunion, Finset.sum_union hdisj]

/-- History-aware carry-over stock entering subperiod `k` (`T_{k+1}` starting at `breaks k`),
equal to accumulated stock up to `breaks k - 1` plus prior-subperiod shipments arriving by
`breaks k` minus prior deliveries up to `breaks k - 1`. -/
noncomputable def historyCarryOver [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    (breaks : ℕ → ℕ) (k : ℕ) (plan : AllocationPlan V P) (i : V) : ℝ :=
  cumStock net 1 plan i (breaks k - 1) +
    receivedFromInterval net 1 (breaks k - 1) plan i (breaks k) -
    cumDelivered net 1 plan i (breaks k - 1)

/-- Definitional formula for `historyCarryOver`. -/
lemma historyCarryOver_def [Fintype V] [Fintype P] (net : SupplyNetwork V P) (breaks : ℕ → ℕ)
    (k : ℕ) (plan : AllocationPlan V P) (i : V) :
    historyCarryOver net breaks k plan i =
      cumStock net 1 plan i (breaks k - 1) +
        receivedFromInterval net 1 (breaks k - 1) plan i (breaks k) -
        cumDelivered net 1 plan i (breaks k - 1) := rfl

@[simp]
theorem historyCarryOver_zero [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    {breaks : ℕ → ℕ} (hb0 : breaks 0 = 1) (plan : AllocationPlan V P) (i : V) :
    historyCarryOver net breaks 0 plan i = net.initStock i := by
  rw [historyCarryOver_def, hb0]
  have hEmpty : Finset.Icc 1 (1 - 1) = ∅ := by decide
  rw [cumStock_def, receivedFromInterval_def, cumDelivered_def, hEmpty]
  simp

/-- Recursive Markovian carry-over stock `s_i^0(k)` determined strictly from step-by-step subproblem
outcomes on `T_m = [breaks m, breaks (m + 1) - 1]`. -/
noncomputable def markovInitStock [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    (breaks : ℕ → ℕ) (subPlan : ℕ → AllocationPlan V P) : ℕ → V → ℝ
  | 0, i => net.initStock i
  | k + 1, i =>
      markovInitStock net breaks subPlan k i +
        (cumStock net (breaks k) (subPlan k) i (breaks (k + 1) - 1) - net.initStock i) +
        receivedFromInterval net (breaks k) (breaks (k + 1) - 1) (subPlan k) i (breaks (k + 1)) -
        cumDelivered net (breaks k) (subPlan k) i (breaks (k + 1) - 1)

@[simp]
theorem markovInitStock_zero [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    (breaks : ℕ → ℕ) (subPlan : ℕ → AllocationPlan V P) (i : V) :
    markovInitStock net breaks subPlan 0 i = net.initStock i := rfl

/-- One-step unfolding of recursive Markovian carry-over `markovInitStock` at `k + 1`. -/
theorem markovInitStock_succ [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    (breaks : ℕ → ℕ) (subPlan : ℕ → AllocationPlan V P) (k : ℕ) (i : V) :
    markovInitStock net breaks subPlan (k + 1) i =
      markovInitStock net breaks subPlan k i +
        (cumStock net (breaks k) (subPlan k) i (breaks (k + 1) - 1) - net.initStock i) +
        receivedFromInterval net (breaks k) (breaks (k + 1) - 1) (subPlan k) i (breaks (k + 1)) -
        cumDelivered net (breaks k) (subPlan k) i (breaks (k + 1) - 1) := rfl

private lemma receivedFromInterval_withInitStock [Fintype V] (net : SupplyNetwork V P)
    (s₀ : V → ℝ) (hs₀ : ∀ i, 0 ≤ s₀ i) (a b : ℕ) (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    receivedFromInterval (net.withInitStock s₀ hs₀) a b plan i t =
      receivedFromInterval net a b plan i t := rfl

/-- Evaluates `markovInitStock` at step `k + 1` in terms of `carryOverStock` of
`(subPlan k).restrict` on `net.withInitStock`. -/
theorem markovInitStock_succ_eq_carryOver [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (subPlan : ℕ → AllocationPlan V P)
    {k : ℕ} (hk : k < K) (s0 : V → ℝ) (hs0 : ∀ i, 0 ≤ s0 i)
    (hcur : s0 = markovInitStock net breaks subPlan k) (i : V) :
    markovInitStock net breaks subPlan (k + 1) i =
      cumStock (net.withInitStock s0 hs0) (breaks k)
          ((subPlan k).restrict (net.withInitStock s0 hs0) (breaks k) (breaks (k + 1) - 1)) i
          (breaks (k + 1) - 1) +
        cumReceived (net.withInitStock s0 hs0) (breaks k)
          ((subPlan k).restrict (net.withInitStock s0 hs0) (breaks k) (breaks (k + 1) - 1)) i
          (breaks (k + 1)) -
        cumDelivered (net.withInitStock s0 hs0) (breaks k)
          ((subPlan k).restrict (net.withInitStock s0 hs0) (breaks k) (breaks (k + 1) - 1)) i
          (breaks (k + 1) - 1) := by
  have hle : breaks k ≤ breaks (k + 1) - 1 := by have := h.step_lt hk; omega
  have hsucc : (breaks (k + 1) - 1) + 1 = breaks (k + 1) := by have := h.step_lt hk; omega
  have hR :=
    receivedFromInterval_eq_cumReceived_restrict (net.withInitStock s0 hs0) hle (subPlan k) i
  rw [hsucc, receivedFromInterval_withInitStock] at hR
  rw [cumStock_restrict (net.withInitStock s0 hs0) (breaks k) (breaks (k + 1) - 1) (subPlan k) i
      le_rfl,
    cumStock_withInitStock,
    cumDelivered_restrict (net.withInitStock s0 hs0) (breaks k) (breaks (k + 1) - 1) (subPlan k) i
      le_rfl,
    cumDelivered_withInitStock, hR, markovInitStock_succ, hcur]
  ring

private lemma cumStock_gluePlans_eq [Fintype P] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (subPlan : ℕ → AllocationPlan V P)
    (s0 : V → ℝ) (hs0 : ∀ i, 0 ≤ s0 i) {k : ℕ} (hk : k < K) (i : V) {t : ℕ}
    (ht : t ∈ subperiod breaks K k) :
    cumStock net 1 (gluePlans breaks K subPlan) i t =
      cumStock (net.withInitStock s0 hs0) (breaks k) (subPlan k) i t - s0 i +
        cumStock net 1 (gluePlans breaks K subPlan) i (breaks k - 1) := by
  have hbt : breaks k ≤ t := (Finset.mem_Icc.mp ht).1
  have h1b : 1 ≤ breaks k := h.one_le_breaks hk.le
  rw [cumStock_withInitStock, cumStock_def, cumStock_def, cumStock_def]
  have hsum : (∑ l ∈ @Finset.filter P (fun l ↦ i ∈ net.groupNodes l)
        (fun _ ↦ Classical.propDecidable _) Finset.univ,
        ∑ t' ∈ Finset.Icc 1 t, ((gluePlans breaks K subPlan).share i l t' : ℝ)) =
      (∑ l ∈ @Finset.filter P (fun l ↦ i ∈ net.groupNodes l)
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
          ∑ t' ∈ Finset.Icc 1 (breaks k - 1), ((gluePlans breaks K subPlan).share i l t' : ℝ)) +
        (∑ l ∈ @Finset.filter P (fun l ↦ i ∈ net.groupNodes l)
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
          ∑ t' ∈ Finset.Icc (breaks k) t, ((subPlan k).share i l t' : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sum_icc_split_right h1b h1b hbt]
    congr 1
    refine Finset.sum_congr rfl fun t' ht' ↦ ?_
    have hmem : t' ∈ subperiod breaks K k := by
      rw [Finset.mem_Icc] at ht'
      exact Finset.mem_Icc.mpr ⟨ht'.1, ht'.2.trans (Finset.mem_Icc.mp ht).2⟩
    rw [gluePlans_share_of_mem h subPlan hk hmem]
  rw [hsum]; ring

private lemma prevDelivered_gluePlans_eq [Fintype V] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (subPlan : ℕ → AllocationPlan V P)
    {k : ℕ} (hk : k < K) (i : V) {t : ℕ} (ht : t ∈ subperiod breaks K k) :
    prevDelivered net 1 (gluePlans breaks K subPlan) i t =
      cumDelivered net 1 (gluePlans breaks K subPlan) i (breaks k - 1) +
        prevDelivered net (breaks k) (subPlan k) i t := by
  have hbt : breaks k ≤ t := (Finset.mem_Icc.mp ht).1
  have h1b : 1 ≤ breaks k := h.one_le_breaks hk.le
  rw [prevDelivered_def, cumDelivered_def, prevDelivered_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hteq : t = breaks k
  · subst hteq
    have h1 : Finset.Icc (breaks k) (breaks k - 1) = ∅ :=
      Finset.Icc_eq_empty_of_lt (by omega)
    simp [h1]
  · have hlt : breaks k ≤ t - 1 := by omega
    rw [sum_icc_split_right h1b h1b hlt]
    congr 1
    refine Finset.sum_congr rfl fun t' ht' ↦ ?_
    have hmem : t' ∈ subperiod breaks K k := by
      rw [Finset.mem_Icc] at ht'
      exact Finset.mem_Icc.mpr ⟨ht'.1, (by omega : t' ≤ t).trans (Finset.mem_Icc.mp ht).2⟩
    rw [gluePlans_ship_of_mem h subPlan hk hmem]

private lemma cumDelivered_gluePlans_eq [Fintype V] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (subPlan : ℕ → AllocationPlan V P)
    {k : ℕ} (hk : k < K) (i : V) {t : ℕ} (ht : t ∈ subperiod breaks K k) :
    cumDelivered net 1 (gluePlans breaks K subPlan) i t =
      cumDelivered net 1 (gluePlans breaks K subPlan) i (breaks k - 1) +
        cumDelivered net (breaks k) (subPlan k) i t := by
  have hbt : breaks k ≤ t := (Finset.mem_Icc.mp ht).1
  have h1b : 1 ≤ breaks k := h.one_le_breaks hk.le
  rw [cumDelivered_def, cumDelivered_def, cumDelivered_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_icc_split_right h1b h1b hbt]
  congr 1
  refine Finset.sum_congr rfl fun t' ht' ↦ ?_
  have hmem : t' ∈ subperiod breaks K k := by
    rw [Finset.mem_Icc] at ht'
    exact Finset.mem_Icc.mpr ⟨ht'.1, ht'.2.trans (Finset.mem_Icc.mp ht).2⟩
  rw [gluePlans_ship_of_mem h subPlan hk hmem]

private lemma cumReceived_gluePlans_eq [Fintype V] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (subPlan : ℕ → AllocationPlan V P)
    {k : ℕ} (hk : k < K) (i : V) {t : ℕ} (ht : t ∈ subperiod breaks K k) :
    cumReceived net 1 (gluePlans breaks K subPlan) i t =
      receivedFromInterval net 1 (breaks k - 1) (gluePlans breaks K subPlan) i (breaks k) +
        inTransitArrivals net breaks k (gluePlans breaks K subPlan) i t +
        cumReceived net (breaks k) (subPlan k) i t := by
  have hbt : breaks k ≤ t := (Finset.mem_Icc.mp ht).1
  have h1b : 1 ≤ breaks k := h.one_le_breaks hk.le
  rw [cumReceived_eq_receivedFromInterval,
    receivedFromInterval_split net h1b h1b hbt,
    receivedFromInterval_prev_eq_break_add_inTransit net breaks k _ i hbt]
  congr 1
  rw [receivedFromInterval_def, cumReceived_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t' ht' ↦ ?_
  have ht'_mem := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
  have hmem : t' ∈ subperiod breaks K k := by
    rw [Finset.mem_Icc] at ht'_mem
    exact Finset.mem_Icc.mpr ⟨ht'_mem.1.1, ht'_mem.1.2.trans (Finset.mem_Icc.mp ht).2⟩
  rw [gluePlans_ship_of_mem h subPlan hk hmem]

/-- **Exact rolling-horizon pre-demand stock identity**: on every subperiod `k < K` and `t ∈ T_k`,
global `preDemandStock` equals the subproblem `preDemandStock` relative to arbitrary nonnegative
initial stock `s₀`, shifted by the carry-over discrepancy `(historyCarryOver - s₀)` plus
in-transit arrivals crossing `breaks k`. -/
theorem preDemandStock_gluePlans [Fintype V] [Fintype P] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (subPlan : ℕ → AllocationPlan V P)
    (s₀ : V → ℝ) (hs₀ : ∀ i, 0 ≤ s₀ i) {k : ℕ} (hk : k < K) (i : V) {t : ℕ}
    (ht : t ∈ subperiod breaks K k) :
    preDemandStock net 1 (gluePlans breaks K subPlan) i t =
      preDemandStock (net.withInitStock s₀ hs₀) (breaks k) (subPlan k) i t +
        (historyCarryOver net breaks k (gluePlans breaks K subPlan) i - s₀ i) +
        inTransitArrivals net breaks k (gluePlans breaks K subPlan) i t := by
  rw [preDemandStock_def, preDemandStock_def,
    cumStock_gluePlans_eq h net subPlan s₀ hs₀ hk i ht,
    cumReceived_gluePlans_eq h net subPlan hk i ht,
    prevDelivered_gluePlans_eq h net subPlan hk i ht,
    cumReceived_withInitStock, prevDelivered_withInitStock, historyCarryOver_def]
  ring

/-- **Exact rolling-horizon non-covered demand identity**: on `t ∈ T_k`, global signed
`nonCoveredDemand` equals the subproblem `nonCoveredDemand` minus the carry-over excess and
cross-boundary in-transit arrivals. -/
theorem nonCoveredDemand_gluePlans [Fintype V] [Fintype P] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (d : V → ℕ → Ω → ℝ)
    (subPlan : ℕ → AllocationPlan V P) (s₀ : V → ℝ) (hs₀ : ∀ i, 0 ≤ s₀ i) {k : ℕ} (hk : k < K)
    (i : V) {t : ℕ} (ht : t ∈ subperiod breaks K k) (ω : Ω) :
    nonCoveredDemand net d 1 (gluePlans breaks K subPlan) i t ω =
      nonCoveredDemand (net.withInitStock s₀ hs₀) d (breaks k) (subPlan k) i t ω -
        (historyCarryOver net breaks k (gluePlans breaks K subPlan) i - s₀ i) -
        inTransitArrivals net breaks k (gluePlans breaks K subPlan) i t := by
  rw [nonCoveredDemand_def, nonCoveredDemand_def,
    cumStock_gluePlans_eq h net subPlan s₀ hs₀ hk i ht,
    cumReceived_gluePlans_eq h net subPlan hk i ht,
    cumDelivered_gluePlans_eq h net subPlan hk i ht,
    cumReceived_withInitStock, cumDelivered_withInitStock, historyCarryOver_def]
  ring

/-- Evaluates global pre-demand stock of `gluePlans` on `subperiod breaks K k` using initial
stock `historyCarryOver`, yielding subproblem pre-demand stock plus `inTransitArrivals`. -/
theorem preDemandStock_gluePlans_history [Fintype V] [Fintype P] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (subPlan : ℕ → AllocationPlan V P)
    {k : ℕ} (hk : k < K)
    (hs0 : ∀ i, 0 ≤ historyCarryOver net breaks k (gluePlans breaks K subPlan) i)
    (i : V) {t : ℕ} (ht : t ∈ subperiod breaks K k) :
    preDemandStock net 1 (gluePlans breaks K subPlan) i t =
      preDemandStock (net.withInitStock _ hs0) (breaks k) (subPlan k) i t +
        inTransitArrivals net breaks k (gluePlans breaks K subPlan) i t := by
  rw [preDemandStock_gluePlans h net subPlan _ hs0 hk i ht, sub_self, add_zero]

/-- Exact one-step recurrence for history-aware carry-over stock across subperiod `k < K`. -/
theorem historyCarryOver_succ [Fintype V] [Fintype P] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (subPlan : ℕ → AllocationPlan V P)
    {k : ℕ} (hk : k < K) (i : V) :
    historyCarryOver net breaks (k + 1) (gluePlans breaks K subPlan) i =
      historyCarryOver net breaks k (gluePlans breaks K subPlan) i +
        inTransitArrivals net breaks k (gluePlans breaks K subPlan) i (breaks (k + 1)) +
        (cumStock net (breaks k) (subPlan k) i (breaks (k + 1) - 1) - net.initStock i) +
        receivedFromInterval net (breaks k) (breaks (k + 1) - 1) (subPlan k) i (breaks (k + 1)) -
        cumDelivered net (breaks k) (subPlan k) i (breaks (k + 1) - 1) := by
  let glued := gluePlans breaks K subPlan
  have hbt : breaks k ≤ breaks (k + 1) - 1 := by have := h.step_lt hk; omega
  have h1b : 1 ≤ breaks k := h.one_le_breaks hk.le
  have hsub_end : breaks (k + 1) - 1 ∈ subperiod breaks K k := by
    rw [subperiod_def, Finset.mem_Icc]
    refine ⟨hbt, ?_⟩
    rw [subEnd_def]; split_ifs
    · exact le_rfl
    · rw [show k + 1 = K by omega]; exact Nat.sub_le _ 1
  have hS : cumStock net 1 glued i (breaks (k + 1) - 1) =
      (cumStock net (breaks k) (subPlan k) i (breaks (k + 1) - 1) - net.initStock i) +
        cumStock net 1 glued i (breaks k - 1) := by
    have hEq := cumStock_gluePlans_eq h net subPlan net.initStock net.initStock_nonneg hk i hsub_end
    simpa [withInitStock_eq_of_eq net net.initStock_nonneg net.initStock_nonneg rfl] using hEq
  have hD : cumDelivered net 1 glued i (breaks (k + 1) - 1) =
      cumDelivered net 1 glued i (breaks k - 1) +
        cumDelivered net (breaks k) (subPlan k) i (breaks (k + 1) - 1) :=
    cumDelivered_gluePlans_eq h net subPlan hk i hsub_end
  have hR_split :
      receivedFromInterval net 1 (breaks (k + 1) - 1) glued i (breaks (k + 1)) =
        receivedFromInterval net 1 (breaks k - 1) glued i (breaks (k + 1)) +
          receivedFromInterval net (breaks k) (breaks (k + 1) - 1) (subPlan k) i
            (breaks (k + 1)) := by
    rw [receivedFromInterval_def, receivedFromInterval_def, receivedFromInterval_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_filter_icc_split_right h1b h1b hbt]
    congr 1
    refine Finset.sum_congr rfl fun t' ht' ↦ ?_
    have ht'_mem := ((@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht').1
    have hmem : t' ∈ subperiod breaks K k := by
      rw [Finset.mem_Icc] at ht'_mem
      exact Finset.mem_Icc.mpr ⟨ht'_mem.1, ht'_mem.2.trans (Finset.mem_Icc.mp hsub_end).2⟩
    rw [gluePlans_ship_of_mem h subPlan hk hmem]
  have hR_prev :=
    receivedFromInterval_prev_eq_break_add_inTransit net breaks k glued i (h.step_lt hk).le
  rw [historyCarryOver_def, historyCarryOver_def, hS, hD, hR_split, hR_prev]
  ring

/-- Comparison between `markovInitStock` and `historyCarryOver`: `markovInitStock k i` never
exceeds `historyCarryOver k i`. -/
theorem markovInitStock_le_historyCarryOver [Fintype V] [Fintype P] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (subPlan : ℕ → AllocationPlan V P) :
    ∀ k ≤ K, ∀ i,
      markovInitStock net breaks subPlan k i ≤
        historyCarryOver net breaks k (gluePlans breaks K subPlan) i
  | 0, _, i => by rw [markovInitStock_zero, historyCarryOver_zero net h.breaks_zero]
  | k + 1, hk, i => by
    have ih := markovInitStock_le_historyCarryOver h net subPlan k (Nat.le_of_succ_le hk) i
    have hIT :=
      inTransitArrivals_nonneg net breaks k (gluePlans breaks K subPlan) i (breaks (k + 1))
    rw [markovInitStock_succ, historyCarryOver_succ h net subPlan hk i]
    linarith

/-- When every reachable shortest-path transfer time is at most `1`, `markovInitStock` coincides
identically with `historyCarryOver`. -/
theorem markovInitStock_eq_historyCarryOver_of_delay_le_one [Fintype V] [Fintype P] {q K : ℕ}
    {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P)
    (subPlan : ℕ → AllocationPlan V P)
    (hdel : ∀ j i : V, net.Reachable j i → net.shortestPathLength j i ≤ 1) :
    ∀ k ≤ K, ∀ i,
      markovInitStock net breaks subPlan k i =
        historyCarryOver net breaks k (gluePlans breaks K subPlan) i
  | 0, _, i => by rw [markovInitStock_zero, historyCarryOver_zero net h.breaks_zero]
  | k + 1, hk, i => by
    have ih := markovInitStock_eq_historyCarryOver_of_delay_le_one h net subPlan hdel k
      (Nat.le_of_succ_le hk) i
    have hIT0 := inTransitArrivals_eq_zero_of_delay_le_one net breaks k
      (h.one_le_breaks (Nat.le_of_succ_le hk)) i (fun j hj ↦ hdel j i hj)
      (gluePlans breaks K subPlan) (breaks (k + 1))
    rw [markovInitStock_succ, historyCarryOver_succ h net subPlan hk i, hIT0, ih]
    ring

end PipelineAndCarryOver

end Gluing

/-! ### Repaired Rolling-Horizon Global Feasibility, Existence, Dominance, and Upper Bounds -/

section MainTheorems

variable {V P Ω : Type*}

private lemma isFeasiblePlan_mono_end [Fintype V] [Fintype P]
    {net : SupplyNetwork V P} {d : V → ℕ → Ω → ℝ} {Ωset : Finset Ω}
    {a b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) {plan : AllocationPlan V P}
    (hf : IsFeasiblePlan net d Ωset a b₂ plan) :
    IsFeasiblePlan net d Ωset a b₁ plan := by
  have hIcc : Finset.Icc a b₁ ⊆ Finset.Icc a b₂ := Finset.Icc_subset_Icc_right hb
  exact ⟨fun i j hij t ht ↦ hf.binaryLoad i j hij t (hIcc ht),
    fun ω hω i t ht ↦ hf.c1 ω hω i t (hIcc ht),
    fun i j hij t ht ↦ hf.c2 i j hij t (hIcc ht),
    fun i t ht ↦ hf.c3 i t (hIcc ht),
    fun l t ht ↦ hf.c4 l t (hIcc ht),
    fun i j r hij hjr t ht ↦ hf.c5 i j r hij hjr t (hIcc ht),
    fun ω hω i t ht ↦ hf.c6 ω hω i t (hIcc ht)⟩

/-- **Rolling-Horizon Feasibility Theorem (No Cross-Boundary Arrivals)**: if the horizon `1..q`
is partitioned via `breaks`, every subproblem `(StochP(T_k^+))` starting from the
non-double-counting history carry-over stock `historyCarryOver` is feasible via `subPlan k`, and no
earlier-subperiod shipments arrive inside `(breaks k, subEnd breaks K k]`, then
`gluePlans breaks K subPlan` is globally feasible for `(StochP)`. -/
theorem isGloballyFeasible_gluePlans_of_noCrossArrivals [Fintype V] [Fintype P] [Fintype Ω]
    {net : SupplyNetwork V P} {scen : ScenarioDistribution V Ω} {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (subPlan : ℕ → AllocationPlan V P)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ historyCarryOver net breaks k (gluePlans breaks K subPlan) i)
    (hsub : ∀ (k : ℕ) (hk : k < K),
      IsFeasiblePlan (net.withInitStock _ (hs0 k hk)) scen.demand Finset.univ
        (breaks k) (lookaheadEnd breaks K k) (subPlan k))
    (hnoCross : ∀ k < K, ∀ i : V, ∀ t ∈ subperiod breaks K k,
      inTransitArrivals net breaks k (gluePlans breaks K subPlan) i t = 0) :
    IsGloballyFeasible net scen q (gluePlans breaks K subPlan) := by
  let glued := gluePlans breaks K subPlan
  have hsub_on : ∀ (k : ℕ) (hk : k < K),
      IsFeasiblePlan (net.withInitStock _ (hs0 k hk)) scen.demand Finset.univ
        (breaks k) (subEnd breaks K k) (subPlan k) :=
    fun k hk ↦ isFeasiblePlan_mono_end (subEnd_le_lookaheadEnd breaks K k) (hsub k hk)
  have hEx_eq : ∀ (k : ℕ) (hk : k < K), ∀ ω : Ω, ∀ i : V, ∀ t ∈ subperiod breaks K k,
      excess net scen.demand 1 glued i t ω =
        excess (net.withInitStock _ (hs0 k hk)) scen.demand (breaks k) (subPlan k) i t ω := by
    intro k hk ω i t hmem
    rw [excess_def, excess_def,
      preDemandStock_gluePlans_history h net subPlan hk (hs0 k hk) i hmem,
      hnoCross k hk i t hmem, add_zero]
  rw [isGloballyFeasible_def, isFeasiblePlan_def]
  refine ⟨isBinaryLoad_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).binaryLoad), ?_,
    constraintC2_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).c2),
    constraintC3_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).c3),
    constraintC4_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).c4),
    constraintC5_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).c5), ?_⟩
  · rw [constraintC1_def]
    intro ω hω i t ht
    obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
    have hsum : (∑ j ∈ net.outReachable i, (glued.ship i j t : ℝ)) =
        ∑ j ∈ net.outReachable i, ((subPlan k).ship i j t : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [gluePlans_ship_of_mem h subPlan hk hmem]
    rw [hsum, hEx_eq k hk ω i t hmem]
    exact (hsub_on k hk).c1 ω hω i t hmem
  · rw [constraintC6_def]
    intro ω hω i t ht
    obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
    rw [hEx_eq k hk ω i t hmem]
    exact (hsub_on k hk).c6 ω hω i t hmem

/-- **Rolling-Horizon Feasibility Theorem (Markovian Carry-Over for Transfer Times `≤ 1`)**:
when every reachable delivery time satisfies `ℓ_{ji} ≤ 1`, feasible solutions of `(StochP(T_k^+))`
under recursive Markovian initial stocks `markovInitStock` glue into a globally feasible plan for
`(StochP)`. -/
theorem isGloballyFeasible_gluePlans_of_delay_le_one [Fintype V] [Fintype P] [Fintype Ω]
    {net : SupplyNetwork V P} {scen : ScenarioDistribution V Ω} {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (subPlan : ℕ → AllocationPlan V P)
    (hdel : ∀ j i : V, net.Reachable j i → net.shortestPathLength j i ≤ 1)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i)
    (hsub : ∀ (k : ℕ) (hk : k < K),
      IsFeasiblePlan (net.withInitStock _ (hs0 k hk)) scen.demand Finset.univ
        (breaks k) (lookaheadEnd breaks K k) (subPlan k)) :
    IsGloballyFeasible net scen q (gluePlans breaks K subPlan) := by
  have heq : ∀ (k : ℕ) (hk : k < K),
      historyCarryOver net breaks k (gluePlans breaks K subPlan) =
        markovInitStock net breaks subPlan k := fun k hk ↦ by
    ext i
    exact (markovInitStock_eq_historyCarryOver_of_delay_le_one h net subPlan hdel k hk.le i).symm
  have hs0' : ∀ k < K, ∀ i, 0 ≤ historyCarryOver net breaks k (gluePlans breaks K subPlan) i :=
    fun k hk i ↦ by rw [heq k hk]; exact hs0 k hk i
  have hsub' : ∀ (k : ℕ) (hk : k < K),
      IsFeasiblePlan (net.withInitStock _ (hs0' k hk)) scen.demand Finset.univ
        (breaks k) (lookaheadEnd breaks K k) (subPlan k) := fun k hk ↦ by
    rw [withInitStock_eq_of_eq net (hs0' k hk) (hs0 k hk) (heq k hk)]
    exact hsub k hk
  refine isGloballyFeasible_gluePlans_of_noCrossArrivals h subPlan hs0' hsub' fun k hk i t _ ↦
    inTransitArrivals_eq_zero_of_delay_le_one net breaks k (h.one_le_breaks hk.le) i
      (fun j hj ↦ hdel j i hj) _ t

/-- **Rolling-Horizon Feasibility Theorem (General Delays and Finite Capacities with
Pipeline Tracking)**: for arbitrary delivery delays `ℓ_{ji} ≥ 0` and finite storage capacities
`a_i`, if every subperiod plan `subPlan k` satisfies `(C₁)` and `(C₆)` relative to the
pipeline-adjusted pre-demand stock incorporating committed earlier-subperiod arrivals, plus
`C₂`–`C₅` and `IsBinaryLoad`, then `gluePlans breaks K subPlan` is globally feasible for
`(StochP)`. -/
theorem isGloballyFeasible_gluePlans_of_pipeline [Fintype V] [Fintype P] [Fintype Ω]
    {net : SupplyNetwork V P} {scen : ScenarioDistribution V Ω} {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (subPlan : ℕ → AllocationPlan V P)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ historyCarryOver net breaks k (gluePlans breaks K subPlan) i)
    (hbin : ∀ k < K, IsBinaryLoad net (breaks k) (subEnd breaks K k) (subPlan k))
    (hc2 : ∀ k < K, ConstraintC2 net (breaks k) (subEnd breaks K k) (subPlan k))
    (hc3 : ∀ k < K, ConstraintC3 net (breaks k) (subEnd breaks K k) (subPlan k))
    (hc4 : ∀ k < K, ConstraintC4 net (breaks k) (subEnd breaks K k) (subPlan k))
    (hc5 : ∀ k < K, ConstraintC5 net (breaks k) (subEnd breaks K k) (subPlan k))
    (hc1p : ∀ (k : ℕ) (hk : k < K), ∀ ω : Ω, ∀ i : V, ∀ t ∈ subperiod breaks K k,
      (∑ j ∈ net.outReachable i, ((subPlan k).ship i j t : ℝ)) ≤ net.shareProp i * max 0
        (preDemandStock (net.withInitStock _ (hs0 k hk)) (breaks k) (subPlan k) i t +
          inTransitArrivals net breaks k (gluePlans breaks K subPlan) i t -
          scen.demand i t ω))
    (hc6p : ∀ (k : ℕ) (hk : k < K), ∀ ω : Ω, ∀ i : V, ∀ t ∈ subperiod breaks K k,
      (max 0 (preDemandStock (net.withInitStock _ (hs0 k hk)) (breaks k) (subPlan k) i t +
        inTransitArrivals net breaks k (gluePlans breaks K subPlan) i t -
        scen.demand i t ω) : WithTop ℝ) ≤ net.storageCap i) :
    IsGloballyFeasible net scen q (gluePlans breaks K subPlan) := by
  let glued := gluePlans breaks K subPlan
  rw [isGloballyFeasible_def, isFeasiblePlan_def]
  refine ⟨isBinaryLoad_gluePlans h subPlan hbin, ?_, constraintC2_gluePlans h subPlan hc2,
    constraintC3_gluePlans h subPlan hc3, constraintC4_gluePlans h subPlan hc4,
    constraintC5_gluePlans h subPlan hc5, ?_⟩
  · rw [constraintC1_def]
    intro ω _ i t ht
    obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
    have hsum : (∑ j ∈ net.outReachable i, (glued.ship i j t : ℝ)) =
        ∑ j ∈ net.outReachable i, ((subPlan k).ship i j t : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [gluePlans_ship_of_mem h subPlan hk hmem]
    rw [hsum, excess_def, preDemandStock_gluePlans_history h net subPlan hk (hs0 k hk) i hmem]
    exact hc1p k hk ω i t hmem
  · rw [constraintC6_def]
    intro ω _ i t ht
    obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
    rw [excess_def, preDemandStock_gluePlans_history h net subPlan hk (hs0 k hk) i hmem]
    exact hc6p k hk ω i t hmem

/-- **Rolling-Horizon Feasibility Theorem (Arbitrary Delays with Uncapacitated Storage)**:
when storage capacities are `⊤` (`a_i = ∞`), sequential feasible solutions of `(StochP(T_k^+))`
under Markovian initial stocks `markovInitStock` unconditionally produce a globally feasible plan
`gluePlans breaks K subPlan` for arbitrary nonnegative transfer times `ℓ_{ji} ≥ 0`. -/
theorem isGloballyFeasible_gluePlans_of_uncapacitated [Fintype V] [Fintype P] [Fintype Ω]
    {net : SupplyNetwork V P} {scen : ScenarioDistribution V Ω} {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (hcap : ∀ i, net.storageCap i = ⊤)
    (subPlan : ℕ → AllocationPlan V P)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i)
    (hsub : ∀ (k : ℕ) (hk : k < K),
      IsFeasiblePlan (net.withInitStock _ (hs0 k hk)) scen.demand Finset.univ
        (breaks k) (lookaheadEnd breaks K k) (subPlan k)) :
    IsGloballyFeasible net scen q (gluePlans breaks K subPlan) := by
  let glued := gluePlans breaks K subPlan
  have hsub_on : ∀ (k : ℕ) (hk : k < K),
      IsFeasiblePlan (net.withInitStock _ (hs0 k hk)) scen.demand Finset.univ
        (breaks k) (subEnd breaks K k) (subPlan k) :=
    fun k hk ↦ isFeasiblePlan_mono_end (subEnd_le_lookaheadEnd breaks K k) (hsub k hk)
  rw [isGloballyFeasible_def, isFeasiblePlan_def]
  refine ⟨isBinaryLoad_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).binaryLoad), ?_,
    constraintC2_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).c2),
    constraintC3_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).c3),
    constraintC4_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).c4),
    constraintC5_gluePlans h subPlan (fun k hk ↦ (hsub_on k hk).c5),
    fun _ _ i _ _ ↦ by rw [hcap i]; exact le_top⟩
  rw [constraintC1_def]
  intro ω hω i t ht
  obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
  have hc1 := (hsub_on k hk).c1 ω hω i t hmem
  have hdiff : 0 ≤ historyCarryOver net breaks k glued i - markovInitStock net breaks subPlan k i :=
    sub_nonneg.mpr (markovInitStock_le_historyCarryOver h net subPlan k hk.le i)
  have hit := inTransitArrivals_nonneg net breaks k glued i t
  have hpre_le :
      preDemandStock (net.withInitStock _ (hs0 k hk)) (breaks k) (subPlan k) i t ≤
        preDemandStock net 1 glued i t := by
    rw [preDemandStock_gluePlans h net subPlan _ (hs0 k hk) hk i hmem]
    linarith
  have hEx_le :
      excess (net.withInitStock _ (hs0 k hk)) scen.demand (breaks k) (subPlan k) i t ω ≤
        excess net scen.demand 1 glued i t ω := by
    rw [excess_def, excess_def]
    exact max_le_max_left 0 (sub_le_sub_right hpre_le _)
  have hsum : (∑ j ∈ net.outReachable i, (glued.ship i j t : ℝ)) =
      ∑ j ∈ net.outReachable i, ((subPlan k).ship i j t : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [gluePlans_ship_of_mem h subPlan hk hmem]
  rw [hsum]
  exact hc1.trans (mul_le_mul_of_nonneg_left hEx_le (net.shareProp_nonneg i))

/-- **Existence of sequential optimal rolling-horizon execution**: when `storageCap = ⊤`,
`0 ≤ maxLoads i`, and every group with positive extra stock is nonempty, the rolling-horizon
math-heuristic sequentially attains optimal subproblem plans `subPlan k` on `(StochP(T_k^+))`
(coherent with Markovian carry-over `markovInitStock`) whose glued plan `gluePlans breaks K subPlan`
is globally feasible for `(StochP)`. -/
theorem exists_markovHeuristic_feasible [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (hQ : ∀ i, (0 : WithTop ℝ) ≤ net.maxLoads i)
    (hcap : ∀ i, net.storageCap i = ⊤)
    (hgrp : ∀ l : P, ∀ t ∈ Finset.Icc 1 q, 0 < net.extraStock l t → (net.groupNodes l).Nonempty)
    (F : ℕ → (s₀ : V → ℝ) → AllocationPlan V P → ℝ)
    (hF : ∀ k s₀ p,
      F k s₀ (p.restrict net (breaks k) (lookaheadEnd breaks K k)) = F k s₀ p) :
    ∃ subPlan : ℕ → AllocationPlan V P,
      (∀ k ≤ K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i) ∧
      (∀ k < K, ∀ (hs0 : ∀ i, 0 ≤ markovInitStock net breaks subPlan k i),
        IsFeasiblePlan (net.withInitStock _ hs0) scen.demand Finset.univ
          (breaks k) (lookaheadEnd breaks K k) (subPlan k) ∧
        IsLeast {y : ℝ | ∃ p, IsFeasiblePlan (net.withInitStock _ hs0) scen.demand Finset.univ
          (breaks k) (lookaheadEnd breaks K k) p ∧
          F k (markovInitStock net breaks subPlan k) p = y}
          (F k (markovInitStock net breaks subPlan k) (subPlan k))) ∧
      IsGloballyFeasible net scen q (gluePlans breaks K subPlan) := by
  classical
  have stepAux : ∀ (k : ℕ) (hk : k < K) (s₀ : V → ℝ) (hs₀ : ∀ i, 0 ≤ s₀ i),
      ∃ p : AllocationPlan V P,
        IsFeasiblePlan (net.withInitStock s₀ hs₀) scen.demand Finset.univ
          (breaks k) (lookaheadEnd breaks K k) p ∧
        IsLeast {y : ℝ | ∃ p', IsFeasiblePlan (net.withInitStock s₀ hs₀) scen.demand Finset.univ
          (breaks k) (lookaheadEnd breaks K k) p' ∧ F k s₀ p' = y} (F k s₀ p) := by
    intro k hk s₀ hs₀
    have hIcc : Finset.Icc (breaks k) (lookaheadEnd breaks K k) ⊆ Finset.Icc 1 q := by
      rw [lookaheadEnd_eq_breaks_succ hk]
      exact Finset.Icc_subset_Icc (h.one_le_breaks hk.le) (h.breaks_le_q hk)
    have hne : ∃ p, IsFeasiblePlan (net.withInitStock s₀ hs₀) scen.demand Finset.univ
        (breaks k) (lookaheadEnd breaks K k) p := by
      obtain ⟨p, _, hp⟩ := exists_noRedistribution_feasible (net.withInitStock s₀ hs₀)
        scen.demand Finset.univ (breaks k) (lookaheadEnd breaks K k) hQ hcap
        fun l t ht hpos ↦ hgrp l t (hIcc ht) hpos
      exact ⟨p, hp⟩
    exact exists_isLeast_of_feasible (net.withInitStock s₀ hs₀)
      scen.demand Finset.univ (breaks k) (lookaheadEnd breaks K k) (F k s₀)
      (fun p ↦ by rw [restrict_withInitStock, hF k s₀ p]) hne
  let pickPlan : ∀ (k : ℕ) (s : {s : V → ℝ // ∀ i, 0 ≤ s i}), AllocationPlan V P :=
    fun k s ↦ if hk : k < K then Classical.choose (stepAux k hk s.1 s.2) else AllocationPlan.zero
  let stateSeq : ℕ → {s : V → ℝ // ∀ i, 0 ≤ s i} := Nat.rec
    ⟨net.initStock, net.initStock_nonneg⟩
    fun k sk ↦
      if hk : k < K then
        let net' := net.withInitStock sk.1 sk.2
        let p := pickPlan k sk
        let pres := p.restrict net' (breaks k) (breaks (k + 1) - 1)
        ⟨fun i ↦ cumStock net' (breaks k) pres i (breaks (k + 1) - 1) +
            cumReceived net' (breaks k) pres i (breaks (k + 1)) -
            cumDelivered net' (breaks k) pres i (breaks (k + 1) - 1), by
          intro i
          have hp_spec : IsFeasiblePlan net' scen.demand Finset.univ
              (breaks k) (lookaheadEnd breaks K k) p := by
            have heq : p = Classical.choose (stepAux k hk sk.1 sk.2) := by
              dsimp [p, pickPlan]
              split_ifs
              rfl
            rw [heq]
            exact (Classical.choose_spec (stepAux k hk sk.1 sk.2)).1
          have hle : breaks (k + 1) - 1 ≤ lookaheadEnd breaks K k := by
            rw [lookaheadEnd_eq_breaks_succ hk]; exact Nat.sub_le _ 1
          have hres := (isFeasiblePlan_restrict_iff net' scen.demand Finset.univ
            (breaks k) (breaks (k + 1) - 1) p).mpr (isFeasiblePlan_mono_end hle hp_spec)
          let ⟨ω₀⟩ := scen.nonempty
          have hsucc : (breaks (k + 1) - 1) + 1 = breaks (k + 1) := by
            have := h.step_lt hk; omega
          have hco := carryOverStock_nonneg_of_feasible (h.one_le_breaks hk.le)
            ⟨ω₀, Finset.mem_univ ω₀⟩ (fun _ _ i t ↦ scen.demand_nonneg i t _) hres i
          rwa [hsucc] at hco⟩
      else ⟨net.initStock, net.initStock_nonneg⟩
  let subPlan : ℕ → AllocationPlan V P := fun k ↦ pickPlan k (stateSeq k)
  have hstate : ∀ k ≤ K, (stateSeq k).1 = markovInitStock net breaks subPlan k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : k < K := hk
      have hprev := ih (Nat.le_of_succ_le hk)
      ext i
      have hdpos : (stateSeq (k + 1)).1 i =
          cumStock (net.withInitStock (stateSeq k).1 (stateSeq k).2) (breaks k)
            ((subPlan k).restrict (net.withInitStock (stateSeq k).1 (stateSeq k).2)
              (breaks k) (breaks (k + 1) - 1)) i (breaks (k + 1) - 1) +
          cumReceived (net.withInitStock (stateSeq k).1 (stateSeq k).2) (breaks k)
            ((subPlan k).restrict (net.withInitStock (stateSeq k).1 (stateSeq k).2)
              (breaks k) (breaks (k + 1) - 1)) i (breaks (k + 1)) -
          cumDelivered (net.withInitStock (stateSeq k).1 (stateSeq k).2) (breaks k)
            ((subPlan k).restrict (net.withInitStock (stateSeq k).1 (stateSeq k).2)
              (breaks k) (breaks (k + 1) - 1)) i (breaks (k + 1) - 1) := by
        dsimp only [stateSeq]
        split_ifs
        rfl
      rw [hdpos, markovInitStock_succ_eq_carryOver net h subPlan hlt
        (stateSeq k).1 (stateSeq k).2 hprev i]
  have hnonneg : ∀ k ≤ K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i := by
    intro k hk i
    rw [← hstate k hk]
    exact (stateSeq k).2 i
  have hsub : ∀ (k : ℕ) (hk : k < K) (hs0 : ∀ i, 0 ≤ markovInitStock net breaks subPlan k i),
      IsFeasiblePlan (net.withInitStock _ hs0) scen.demand Finset.univ
        (breaks k) (lookaheadEnd breaks K k) (subPlan k) ∧
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan (net.withInitStock _ hs0) scen.demand Finset.univ
        (breaks k) (lookaheadEnd breaks K k) p ∧
        F k (markovInitStock net breaks subPlan k) p = y}
        (F k (markovInitStock net breaks subPlan k) (subPlan k)) := by
    intro k hk hs0
    have hnet := withInitStock_eq_of_eq net hs0 (stateSeq k).2 (hstate k hk.le).symm
    have hspec := Classical.choose_spec (stepAux k hk (stateSeq k).1 (stateSeq k).2)
    have hsubp : subPlan k = Classical.choose (stepAux k hk (stateSeq k).1 (stateSeq k).2) := by
      dsimp [subPlan, pickPlan]
      split_ifs
      rfl
    rw [hnet, ← hstate k hk.le, hsubp]
    exact hspec
  refine ⟨subPlan, hnonneg, hsub, ?_⟩
  exact isGloballyFeasible_gluePlans_of_uncapacitated h hcap subPlan
    (fun k hk ↦ hnonneg k hk.le) (fun k hk ↦ (hsub k hk (fun i ↦ hnonneg k hk.le i)).1)

end MainTheorems

end Papers.arxiv_2012_02062

