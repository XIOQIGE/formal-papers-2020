module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Fomin, Boris Goldengorin, "An
   efficient model for the preemptive single machine scheduling of equal-length jobs",
   arXiv:2012.08152, https://arxiv.org/abs/2012.08152. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08152.BLP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 6 Model Flexibility for Equal-Length Single-Machine Scheduling

Formalization of Section 6 (`main.tex` lines 499–510) of Fomin and Goldengorin, *"An efficient
model for the preemptive single machine scheduling of equal-length jobs"* (`arXiv:2012.08152`),
under standard Lean axioms:

- `generalBLPObjective` and `separableScheduleCost`: exact correspondence for arbitrary
  job-separable nondecreasing completion-time objectives (`scheduleToBLP_generalObjective`,
  `blpToSchedule_generalObjective`).
- `totalWeightedTardiness` and `weightedTardyJobs`: monotonicity and BLP objective reductions for
  Total Weighted Tardiness $\sum w_j \max(0, C_j - d_j)$ and Weighted Number of Tardy Jobs
  $\sum w_j \mathbf{1}_{C_j > d_j}$ (`main.tex` line 505).
- `totalWeightedEarliness` and `maxLateness`: negative counterexamples demonstrating why Total
  Weighted Earliness violates monotonicity and Maximum Lateness violates additive separability
  (`main.tex` lines 502–503).
- `RespectsDeadlines` and `IsDeadlineValidPartSlot`: exact characterization of hard job deadlines
  $C_j \le D_j$ via restricted part-slot windows (`scheduleToBLP_deadline_valid_iff`,
  `blpToSchedule_respectsDeadlines`, `main.tex` line 506).
- `compressedRelease`, `compressedInstance`, `IsWallClockAvailableSchedule`, `wallClockTWCT`, and
  `wallClock_blp_exact_correspondence`: exact column compression and weight adjustment for
  maintenance and unavailability periods (`main.tex` lines 507–508).
-/

namespace Papers.arxiv_2012_08152

open scoped BigOperators

@[expose] public section

/-- Generalized linear BLP objective $\sum_{j,k,t} w_{jkt} x_{jkt}$ with $w_{jpt} = f_j(t)$ and
$w_{jkt} = 0$ for $k < p$, for any separable completion-time cost `cost : Fin n → ℕ → ℝ`
(`main.tex` Section 6, lines 502–505). -/
def generalBLPObjective (inst : EqualLengthInstance) (cost : Fin inst.n → ℕ → ℝ)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) : ℝ :=
  ∑ j : Fin inst.n, ∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
    (if k.val + 1 = inst.p then cost j (t.val + 1) else 0) * x j k t

lemma generalBLPObjective_def (inst : EqualLengthInstance) (cost : Fin inst.n → ℕ → ℝ)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    generalBLPObjective inst cost x =
      ∑ j : Fin inst.n, ∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
        (if k.val + 1 = inst.p then cost j (t.val + 1) else 0) * x j k t :=
  rfl

/-- Separable completion-time objective $\sum_{j=1}^n f_j(C_j)$ on a no-idle schedule. -/
noncomputable def separableScheduleCost (inst : EqualLengthInstance)
    (cost : Fin inst.n → ℕ → ℝ) (f : Fin inst.horizon → Fin inst.n) : ℝ :=
  ∑ j : Fin inst.n, cost j (noIdleCompletionSlot f j)

lemma separableScheduleCost_def (inst : EqualLengthInstance)
    (cost : Fin inst.n → ℕ → ℝ) (f : Fin inst.horizon → Fin inst.n) :
    separableScheduleCost inst cost f = ∑ j : Fin inst.n, cost j (noIdleCompletionSlot f j) :=
  rfl

/-- Encoding a structured schedule preserves any separable completion-time objective
(`main.tex` Section 6, item 1). -/
theorem scheduleToBLP_generalObjective {inst : EqualLengthInstance}
    (cost : Fin inst.n → ℕ → ℝ) {f : Fin inst.horizon → Fin inst.n}
    (hf : IsStructuredEqualLengthSchedule inst f) :
    generalBLPObjective inst cost (fun j k t ↦ (scheduleToBLP inst f j k t : ℝ)) =
      separableScheduleCost inst cost f := by
  simp only [generalBLPObjective, separableScheduleCost]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
  have hkLast : kLast.val + 1 = inst.p := Nat.sub_add_cancel inst.hp
  have hcomp : noIdleCompletionSlot f j = (jobPartSlot inst f hf j kLast).val + 1 := by
    refine noIdleCompletionSlot_eq_of_isGreatest (jobPartSlot_mem hf j kLast) fun t' hft' ↦ ?_
    obtain ⟨k', rfl, _⟩ := exists_unique_part_of_eq hf hft'
    exact (jobPartSlot_strictMono hf j).monotone (Nat.le_sub_one_of_lt k'.isLt)
  rw [Finset.sum_eq_single kLast]
  · simp only [hkLast, ↓reduceIte, scheduleToBLP_eq_ite hf, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, hcomp]
  · intro k _ hkne
    have hne : k.val + 1 ≠ inst.p := by
      intro heq
      apply hkne
      ext
      omega
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ kLast) hmem

/-- Decoding a BLP-feasible vector preserves any separable completion-time objective. -/
theorem blpToSchedule_generalObjective {inst : EqualLengthInstance}
    (cost : Fin inst.n → ℕ → ℝ) {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (hx : BLPFeasible inst x) :
    separableScheduleCost inst cost (blpToSchedule inst x) =
      generalBLPObjective inst cost (fun j k t ↦ (x j k t : ℝ)) := by
  have hstruct := blpToSchedule_structured hx
  rw [← scheduleToBLP_generalObjective cost hstruct, scheduleToBLP_blpToSchedule hx]

/-- Total Weighted Tardiness $\sum_{j=1}^n w_j \max(0, C_j - d_j)$ (`main.tex` line 505). -/
noncomputable def totalWeightedTardiness (inst : EqualLengthInstance) (d : Fin inst.n → ℕ)
    (f : Fin inst.horizon → Fin inst.n) : ℝ :=
  separableScheduleCost inst
    (fun j c ↦ (inst.w j : ℝ) * max 0 ((c : ℝ) - (d j : ℝ))) f

/-- Total Weighted Tardiness per-job cost is monotone nondecreasing in completion time. -/
lemma totalWeightedTardiness_mono (inst : EqualLengthInstance) (d : Fin inst.n → ℕ)
    (j : Fin inst.n) :
    Monotone (fun c : ℕ ↦ (inst.w j : ℝ) * max 0 ((c : ℝ) - (d j : ℝ))) := by
  intro c₁ c₂ hle
  dsimp only
  have hc : (c₁ : ℝ) ≤ (c₂ : ℝ) := Nat.cast_le.mpr hle
  exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_right hc _)) (Nat.cast_nonneg _)

/-- Total Weighted Tardiness equals the generalized BLP objective (`main.tex` line 505). -/
theorem blpToSchedule_tardiness {inst : EqualLengthInstance} (d : Fin inst.n → ℕ)
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x) :
    totalWeightedTardiness inst d (blpToSchedule inst x) =
      generalBLPObjective inst (fun j c ↦ (inst.w j : ℝ) * max 0 ((c : ℝ) - (d j : ℝ)))
        (fun j k t ↦ (x j k t : ℝ)) :=
  blpToSchedule_generalObjective _ hx

/-- Weighted Number of Tardy Jobs $\sum_{j=1}^n w_j \mathbf{1}_{C_j > d_j}$
(`main.tex` line 505). -/
noncomputable def weightedTardyJobs (inst : EqualLengthInstance) (d : Fin inst.n → ℕ)
    (f : Fin inst.horizon → Fin inst.n) : ℝ :=
  separableScheduleCost inst (fun j c ↦ if d j < c then (inst.w j : ℝ) else 0) f

/-- Weighted Number of Tardy Jobs per-job cost is monotone nondecreasing in completion time. -/
lemma weightedTardyJobs_mono (inst : EqualLengthInstance) (d : Fin inst.n → ℕ) (j : Fin inst.n) :
    Monotone (fun c : ℕ ↦ if d j < c then (inst.w j : ℝ) else 0) := by
  intro c₁ c₂ hle
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · positivity
  · exact le_rfl

/-- Weighted Number of Tardy Jobs equals the generalized BLP objective (`main.tex` line 505). -/
theorem blpToSchedule_tardyJobs {inst : EqualLengthInstance} (d : Fin inst.n → ℕ)
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x) :
    weightedTardyJobs inst d (blpToSchedule inst x) =
      generalBLPObjective inst (fun j c ↦ if d j < c then (inst.w j : ℝ) else 0)
        (fun j k t ↦ (x j k t : ℝ)) :=
  blpToSchedule_generalObjective _ hx

/-- Total Weighted Earliness $\sum_{j=1}^n w_j \max(0, d_j - C_j)$ (`main.tex` line 502). -/
noncomputable def totalWeightedEarliness (inst : EqualLengthInstance) (d : Fin inst.n → ℕ)
    (f : Fin inst.horizon → Fin inst.n) : ℝ :=
  separableScheduleCost inst
    (fun j c ↦ (inst.w j : ℝ) * max 0 ((d j : ℝ) - (c : ℝ))) f

/-- **Section 6 Negative Example 1 (`main.tex` line 502)**: Total Weighted Earliness violates
monotonicity in completion times (`Monotone`), even on a 1-job unit-length instance. -/
theorem totalWeightedEarliness_not_monotone :
    ∃ (inst : EqualLengthInstance) (d : Fin inst.n → ℕ) (j : Fin inst.n),
      ¬ Monotone (fun c : ℕ ↦ (inst.w j : ℝ) * max 0 ((d j : ℝ) - (c : ℝ))) := by
  refine ⟨⟨1, 1, by norm_num, by norm_num, ![1], fun _ ↦ by norm_num, ![1]⟩, ![3],
    ⟨0, by norm_num⟩, fun hmono ↦ ?_⟩
  have h12 := hmono (by norm_num : (1 : ℕ) ≤ 2)
  norm_num at h12

/-- Maximum Lateness $L_{\max} = \max_{1 \le j \le n} (C_j - d_j)$ (`main.tex` line 503). -/
noncomputable def maxLateness (inst : EqualLengthInstance) (d : Fin inst.n → ℕ)
    (f : Fin inst.horizon → Fin inst.n) : ℝ :=
  (Finset.univ.image fun j : Fin inst.n ↦
      (noIdleCompletionSlot f j : ℝ) - (d j : ℝ)).max'
    ⟨(noIdleCompletionSlot f ⟨0, inst.hn⟩ : ℝ) - (d ⟨0, inst.hn⟩ : ℝ),
      Finset.mem_image.mpr ⟨⟨0, inst.hn⟩, Finset.mem_univ _, rfl⟩⟩

private lemma maxLateness_eq_max3 {inst : EqualLengthInstance} (hn : inst.n = 3)
    (d : Fin inst.n → ℕ) (f : Fin inst.horizon → Fin inst.n)
    {j0 j1 j2 : Fin inst.n} (hj0 : j0.val = 0) (hj1 : j1.val = 1) (hj2 : j2.val = 2) :
    maxLateness inst d f =
      max ((noIdleCompletionSlot f j0 : ℝ) - (d j0 : ℝ))
        (max ((noIdleCompletionSlot f j1 : ℝ) - (d j1 : ℝ))
          ((noIdleCompletionSlot f j2 : ℝ) - (d j2 : ℝ))) := by
  dsimp only [maxLateness]
  set S := Finset.univ.image fun j : Fin inst.n ↦ (noIdleCompletionSlot f j : ℝ) - (d j : ℝ)
  set hne : S.Nonempty := ⟨(noIdleCompletionSlot f ⟨0, inst.hn⟩ : ℝ) - (d ⟨0, inst.hn⟩ : ℝ),
    Finset.mem_image.mpr ⟨⟨0, inst.hn⟩, Finset.mem_univ _, rfl⟩⟩
  let v0 := (noIdleCompletionSlot f j0 : ℝ) - (d j0 : ℝ)
  let v1 := (noIdleCompletionSlot f j1 : ℝ) - (d j1 : ℝ)
  let v2 := (noIdleCompletionSlot f j2 : ℝ) - (d j2 : ℝ)
  refine (Finset.max'_eq_iff S hne _).mpr ⟨?_, fun y hy ↦ ?_⟩
  · have hm : v0 ∈ S := Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩
    have hm1 : v1 ∈ S := Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, rfl⟩
    have hm2 : v2 ∈ S := Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, rfl⟩
    rcases le_total v0 (max v1 v2) with h | h
    · rw [max_eq_right h]
      rcases le_total v1 v2 with h12 | h12
      · rw [max_eq_right h12]; exact hm2
      · rw [max_eq_left h12]; exact hm1
    · rw [max_eq_left h]; exact hm
  · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj with h0 | h1 | h2
    · have : j = j0 := Fin.ext (h0.trans hj0.symm); rw [this]; exact le_max_left _ _
    · have : j = j1 := Fin.ext (h1.trans hj1.symm)
      rw [this]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · have : j = j2 := Fin.ext (h2.trans hj2.symm)
      rw [this]; exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- **Section 6 Negative Example 2 (`main.tex` line 503)**: Maximum Lateness cannot be
represented as an additively separable completion-time objective `separableScheduleCost` over the
structured schedules of a 3-job unit-length instance (`n = 3, p = 1, d = (0, 1, 2)`). -/
theorem maxLateness_not_separable :
    ∃ (inst : EqualLengthInstance) (d : Fin inst.n → ℕ),
      ¬ ∃ cost : Fin inst.n → ℕ → ℝ,
        ∀ f : Fin inst.horizon → Fin inst.n, IsStructuredEqualLengthSchedule inst f →
          maxLateness inst d f = separableScheduleCost inst cost f := by
  let inst : EqualLengthInstance :=
    ⟨3, 1, by norm_num, by norm_num, ![1, 1, 1], fun i ↦ by fin_cases i <;> decide, ![1, 1, 1]⟩
  let d : Fin inst.n → ℕ := ![0, 1, 2]
  refine ⟨inst, d, ?_⟩
  rintro ⟨cost, hcost⟩
  let mkSched : (Fin 3 → Fin 3) → Fin inst.horizon → Fin inst.n := fun g t ↦ g t
  have hstruct_of_bij : ∀ g : Fin 3 → Fin 3, Function.Bijective g →
      IsStructuredEqualLengthSchedule inst (mkSched g) := by
    intro g hbij
    rw [isStructuredEqualLengthSchedule_iff]
    refine ⟨fun j ↦ ?_, fun t ↦ ?_, fun j t₁ t₂ _ h1 h2 _ ↦ ?_⟩
    · obtain ⟨t₀, ht₀⟩ := hbij.2 j
      let t₀' : Fin inst.horizon := t₀
      have hset : (Finset.univ.filter fun t : Fin inst.horizon ↦ mkSched g t = j) = {t₀'} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ht ↦ hbij.1 (ht.trans ht₀.symm), fun ht ↦ ht ▸ ht₀⟩
      rw [hset, Finset.card_singleton]
    · have hr1 : ∀ i : Fin 3, inst.r i = 1 := fun i ↦ by fin_cases i <;> rfl
      rw [hr1 (mkSched g t)]
      omega
    · exact dvd_trans (by change inst.p ∣ 1; norm_num [inst]) (one_dvd _)
  let f123 := mkSched ![0, 1, 2]
  let f231 := mkSched ![2, 0, 1]
  let f312 := mkSched ![1, 2, 0]
  let f132 := mkSched ![0, 2, 1]
  let f213 := mkSched ![1, 0, 2]
  let f321 := mkSched ![2, 1, 0]
  have hf123 : IsStructuredEqualLengthSchedule inst f123 := by
    refine hstruct_of_bij ![0, 1, 2] ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩ <;>
      [fin_cases a <;> fin_cases b <;> simp_all;
       fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]]
  have hf231 : IsStructuredEqualLengthSchedule inst f231 := by
    refine hstruct_of_bij ![2, 0, 1] ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩ <;>
      [fin_cases a <;> fin_cases b <;> simp_all;
       fin_cases b <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨0, rfl⟩]]
  have hf312 : IsStructuredEqualLengthSchedule inst f312 := by
    refine hstruct_of_bij ![1, 2, 0] ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩ <;>
      [fin_cases a <;> fin_cases b <;> simp_all;
       fin_cases b <;> [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]]
  have hf132 : IsStructuredEqualLengthSchedule inst f132 := by
    refine hstruct_of_bij ![0, 2, 1] ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩ <;>
      [fin_cases a <;> fin_cases b <;> simp_all;
       fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]]
  have hf213 : IsStructuredEqualLengthSchedule inst f213 := by
    refine hstruct_of_bij ![1, 0, 2] ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩ <;>
      [fin_cases a <;> fin_cases b <;> simp_all;
       fin_cases b <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]]
  have hf321 : IsStructuredEqualLengthSchedule inst f321 := by
    refine hstruct_of_bij ![2, 1, 0] ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩ <;>
      [fin_cases a <;> fin_cases b <;> simp_all;
       fin_cases b <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]]
  have hcomp_eq : ∀ (g : Fin 3 → Fin 3) (j : Fin 3) (t : Fin 3),
      g t = j → (∀ t' : Fin 3, g t' = j → t' ≤ t) →
      noIdleCompletionSlot (mkSched g) j = t.val + 1 := fun g j t ht hmax ↦
    noIdleCompletionSlot_eq_of_isGreatest (t := t) ht fun t' ht' ↦ hmax t' ht'
  have hc123_0 : noIdleCompletionSlot f123 0 = 1 :=
    hcomp_eq ![0, 1, 2] 0 0 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc123_1 : noIdleCompletionSlot f123 1 = 2 :=
    hcomp_eq ![0, 1, 2] 1 1 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc123_2 : noIdleCompletionSlot f123 2 = 3 :=
    hcomp_eq ![0, 1, 2] 2 2 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc231_0 : noIdleCompletionSlot f231 0 = 2 :=
    hcomp_eq ![2, 0, 1] 0 1 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc231_1 : noIdleCompletionSlot f231 1 = 3 :=
    hcomp_eq ![2, 0, 1] 1 2 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc231_2 : noIdleCompletionSlot f231 2 = 1 :=
    hcomp_eq ![2, 0, 1] 2 0 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc312_0 : noIdleCompletionSlot f312 0 = 3 :=
    hcomp_eq ![1, 2, 0] 0 2 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc312_1 : noIdleCompletionSlot f312 1 = 1 :=
    hcomp_eq ![1, 2, 0] 1 0 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc312_2 : noIdleCompletionSlot f312 2 = 2 :=
    hcomp_eq ![1, 2, 0] 2 1 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc132_0 : noIdleCompletionSlot f132 0 = 1 :=
    hcomp_eq ![0, 2, 1] 0 0 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc132_1 : noIdleCompletionSlot f132 1 = 3 :=
    hcomp_eq ![0, 2, 1] 1 2 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc132_2 : noIdleCompletionSlot f132 2 = 2 :=
    hcomp_eq ![0, 2, 1] 2 1 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc213_0 : noIdleCompletionSlot f213 0 = 2 :=
    hcomp_eq ![1, 0, 2] 0 1 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc213_1 : noIdleCompletionSlot f213 1 = 1 :=
    hcomp_eq ![1, 0, 2] 1 0 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc213_2 : noIdleCompletionSlot f213 2 = 3 :=
    hcomp_eq ![1, 0, 2] 2 2 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc321_0 : noIdleCompletionSlot f321 0 = 3 :=
    hcomp_eq ![2, 1, 0] 0 2 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc321_1 : noIdleCompletionSlot f321 1 = 2 :=
    hcomp_eq ![2, 1, 0] 1 1 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hc321_2 : noIdleCompletionSlot f321 2 = 1 :=
    hcomp_eq ![2, 1, 0] 2 0 rfl fun t' ht' ↦ by fin_cases t' <;> simp_all
  have hmax_eq : ∀ f : Fin inst.horizon → Fin inst.n,
      maxLateness inst d f =
        max ((noIdleCompletionSlot f (0 : Fin 3) : ℝ) - (d (0 : Fin 3) : ℝ))
          (max ((noIdleCompletionSlot f (1 : Fin 3) : ℝ) - (d (1 : Fin 3) : ℝ))
            ((noIdleCompletionSlot f (2 : Fin 3) : ℝ) - (d (2 : Fin 3) : ℝ))) :=
    fun f ↦ maxLateness_eq_max3 rfl d f rfl rfl rfl
  have he1 := hcost f123 hf123
  have he2 := hcost f231 hf231
  have he3 := hcost f312 hf312
  have ho1 := hcost f132 hf132
  have ho2 := hcost f213 hf213
  have ho3 := hcost f321 hf321
  rw [hmax_eq, hc123_0, hc123_1, hc123_2,
    separableScheduleCost_def, Fin.sum_univ_three, hc123_0, hc123_1, hc123_2] at he1
  rw [hmax_eq, hc231_0, hc231_1, hc231_2,
    separableScheduleCost_def, Fin.sum_univ_three, hc231_0, hc231_1, hc231_2] at he2
  rw [hmax_eq, hc312_0, hc312_1, hc312_2,
    separableScheduleCost_def, Fin.sum_univ_three, hc312_0, hc312_1, hc312_2] at he3
  rw [hmax_eq, hc132_0, hc132_1, hc132_2,
    separableScheduleCost_def, Fin.sum_univ_three, hc132_0, hc132_1, hc132_2] at ho1
  rw [hmax_eq, hc213_0, hc213_1, hc213_2,
    separableScheduleCost_def, Fin.sum_univ_three, hc213_0, hc213_1, hc213_2] at ho2
  rw [hmax_eq, hc321_0, hc321_1, hc321_2,
    separableScheduleCost_def, Fin.sum_univ_three, hc321_0, hc321_1, hc321_2] at ho3
  dsimp only [d] at he1 he2 he3 ho1 ho2 ho3
  norm_num at he1 he2 he3 ho1 ho2 ho3
  linarith

/-- Hard deadline feasibility: every job $j$ completes by deadline $D_j$ (`main.tex` line 506). -/
def RespectsDeadlines (inst : EqualLengthInstance) (D : Fin inst.n → ℕ)
    (f : Fin inst.horizon → Fin inst.n) : Prop :=
  ∀ j : Fin inst.n, noIdleCompletionSlot f j ≤ D j

/-- Deadline-restricted valid part-slot window $r_j + k \le t + 1 \le D_j - (p - (k + 1))$
(`main.tex` line 506). -/
def IsDeadlineValidPartSlot (inst : EqualLengthInstance) (D : Fin inst.n → ℕ)
    (j : Fin inst.n) (k : Fin inst.p) (t : Fin inst.horizon) : Prop :=
  IsValidPartSlot inst j k t ∧ t.val + 1 ≤ D j - (inst.p - (k.val + 1))

/-- A structured schedule satisfies hard deadlines $C_j \le D_j$ iff its BLP encoding uses only
deadline-valid part slots (`main.tex` line 506). -/
theorem scheduleToBLP_deadline_valid_iff {inst : EqualLengthInstance} (D : Fin inst.n → ℕ)
    {f : Fin inst.horizon → Fin inst.n} (hf : IsStructuredEqualLengthSchedule inst f) :
    RespectsDeadlines inst D f ↔
      ∀ j k t, scheduleToBLP inst f j k t = 1 → IsDeadlineValidPartSlot inst D j k t := by
  let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
  have hcomp : ∀ j : Fin inst.n,
      noIdleCompletionSlot f j = (jobPartSlot inst f hf j kLast).val + 1 := by
    intro j
    refine noIdleCompletionSlot_eq_of_isGreatest (jobPartSlot_mem hf j kLast) fun t' hft' ↦ ?_
    obtain ⟨k', rfl, _⟩ := exists_unique_part_of_eq hf hft'
    exact (jobPartSlot_strictMono hf j).monotone (Nat.le_sub_one_of_lt k'.isLt)
  refine ⟨fun hD j k t hx1 ↦ ?_, fun hval j ↦ ?_⟩
  · rw [scheduleToBLP_eq_ite hf] at hx1
    have ht : t = jobPartSlot inst f hf j k := by
      by_contra hne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hx1
      omega
    subst ht
    refine ⟨(scheduleToBLP_feasible hf).1.2.2.2.2 j k _ (by
      dsimp only
      rw [scheduleToBLP_eq_ite hf, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      norm_num), ?_⟩
    have hstep : ∀ (k₁ k₂ : Fin inst.p), k₁ ≤ k₂ →
        (jobPartSlot inst f hf j k₁).val + (k₂.val - k₁.val) ≤
          (jobPartSlot inst f hf j k₂).val := by
      intro k₁ k₂ hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      revert k₂
      induction d with
      | zero =>
        intro k₂ _ hd
        have heq : k₂ = k₁ := Fin.ext (by omega)
        subst heq
        simp
      | succ d ih =>
        intro k₂ _ hd
        have hk_lt : k₁.val + d < inst.p := by omega
        let kPrev : Fin inst.p := ⟨k₁.val + d, hk_lt⟩
        have hlt := jobPartSlot_strictMono hf j
          (show kPrev < k₂ from by change k₁.val + d < k₂.val; omega)
        have hih := ih kPrev (Nat.le_add_right k₁.val d) rfl
        dsimp only [kPrev] at hlt hih
        omega
    have hle_last := hstep k kLast (Nat.le_sub_one_of_lt k.isLt)
    have hDj := hD j
    rw [hcomp j] at hDj
    dsimp only [kLast] at hle_last hDj
    omega
  · have hlast := hval j kLast (jobPartSlot inst f hf j kLast) (by
      rw [scheduleToBLP_eq_ite hf, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)])
    rw [hcomp j]
    have hsub : inst.p - (kLast.val + 1) = 0 := by dsimp only [kLast]; omega
    have h2 := hlast.2
    rw [hsub, Nat.sub_zero] at h2
    exact h2

/-- Any BLP solution supported on `IsDeadlineValidPartSlot` decodes to a deadline-respecting
schedule (`main.tex` line 506). -/
theorem blpToSchedule_respectsDeadlines {inst : EqualLengthInstance} (D : Fin inst.n → ℕ)
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x)
    (hval : ∀ j k t, x j k t = 1 → IsDeadlineValidPartSlot inst D j k t) :
    RespectsDeadlines inst D (blpToSchedule inst x) := by
  have hstruct := blpToSchedule_structured hx
  rw [scheduleToBLP_deadline_valid_iff D hstruct, scheduleToBLP_blpToSchedule hx]
  exact hval

/-- Compressed 1-indexed release slot for job `j` after omitting unavailable/maintenance periods:
the smallest compressed column index `u.val + 1` whose wall-clock interval `availMap u` is at or
after `inst.r j` (`main.tex` line 507). -/
def compressedRelease (inst : EqualLengthInstance) (availMap : Fin inst.horizon → ℕ)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u)
    (j : Fin inst.n) : ℕ :=
  ((Finset.univ.filter fun u : Fin inst.horizon ↦ inst.r j ≤ availMap u).min'
    (by
      obtain ⟨u, hu⟩ := hcov j
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)).val + 1

lemma compressedRelease_pos (inst : EqualLengthInstance) (availMap : Fin inst.horizon → ℕ)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u)
    (j : Fin inst.n) :
    1 ≤ compressedRelease inst availMap hcov j :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Under a strictly increasing wall-clock map `availMap`, a compressed column `u` satisfies
`compressedRelease j ≤ u.val + 1` iff its wall-clock time satisfies `inst.r j ≤ availMap u`. -/
lemma compressedRelease_le_iff {inst : EqualLengthInstance} {availMap : Fin inst.horizon → ℕ}
    (hmono : StrictMono availMap)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u)
    (j : Fin inst.n) (u : Fin inst.horizon) :
    compressedRelease inst availMap hcov j ≤ u.val + 1 ↔ inst.r j ≤ availMap u := by
  dsimp only [compressedRelease]
  set S := Finset.univ.filter fun u' : Fin inst.horizon ↦ inst.r j ≤ availMap u'
  have hne : S.Nonempty := by
    obtain ⟨u', hu'⟩ := hcov j
    exact ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩⟩
  refine ⟨fun hle ↦ ?_, fun hr ↦ ?_⟩
  · have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
    have hmin_r : inst.r j ≤ availMap (S.min' hne) := (Finset.mem_filter.mp hmin_mem).2
    have hmin_le_u : S.min' hne ≤ u := Fin.le_def.mpr (Nat.le_of_succ_le_succ hle)
    exact le_trans hmin_r (hmono.monotone hmin_le_u)
  · have hu_mem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hr⟩
    have hmin_le : S.min' hne ≤ u := Finset.min'_le S u hu_mem
    exact Nat.succ_le_succ (Fin.le_def.mp hmin_le)

/-- Compressed equal-length BLP instance obtained by omitting unavailable/maintenance periods
(`main.tex` line 507). -/
def compressedInstance (inst : EqualLengthInstance) (availMap : Fin inst.horizon → ℕ)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u) :
    EqualLengthInstance where
  n := inst.n
  p := inst.p
  hn := inst.hn
  hp := inst.hp
  r := compressedRelease inst availMap hcov
  hr := compressedRelease_pos inst availMap hcov
  w := inst.w

@[simp]
lemma compressedInstance_n (inst : EqualLengthInstance) (availMap : Fin inst.horizon → ℕ)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u) :
    (compressedInstance inst availMap hcov).n = inst.n := rfl

@[simp]
lemma compressedInstance_p (inst : EqualLengthInstance) (availMap : Fin inst.horizon → ℕ)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u) :
    (compressedInstance inst availMap hcov).p = inst.p := rfl

@[simp]
lemma compressedInstance_r (inst : EqualLengthInstance) (availMap : Fin inst.horizon → ℕ)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u) :
    (compressedInstance inst availMap hcov).r = compressedRelease inst availMap hcov := rfl

@[simp]
lemma compressedInstance_w (inst : EqualLengthInstance) (availMap : Fin inst.horizon → ℕ)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u) :
    (compressedInstance inst availMap hcov).w = inst.w := rfl

@[simp]
lemma compressedInstance_horizon (inst : EqualLengthInstance) (availMap : Fin inst.horizon → ℕ)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u) :
    (compressedInstance inst availMap hcov).horizon = inst.horizon := rfl

/-- Feasibility of a structured no-idle schedule `f : Fin inst.horizon → Fin inst.n` indexed over
the `T = np` available wall-clock intervals `availMap u` (`main.tex` line 507): each job `j`
receives `p` available slots, every slot `u` assigned to `j` satisfies `inst.r j ≤ availMap u`,
and consecutive executions of `j` are separated by a multiple of `p` available slots. -/
def IsWallClockAvailableSchedule (inst : EqualLengthInstance)
    (availMap : Fin inst.horizon → ℕ) (f : Fin inst.horizon → Fin inst.n) : Prop :=
  (∀ j : Fin inst.n, (Finset.univ.filter fun u : Fin inst.horizon ↦ f u = j).card = inst.p) ∧
  (∀ u : Fin inst.horizon, inst.r (f u) ≤ availMap u) ∧
  (∀ (j : Fin inst.n) (u₁ u₂ : Fin inst.horizon),
    u₁ < u₂ → f u₁ = j → f u₂ = j → (∀ u : Fin inst.horizon, u₁ < u → u < u₂ → f u ≠ j) →
      inst.p ∣ (u₂.val - u₁.val - 1))

lemma isWallClockAvailableSchedule_iff (inst : EqualLengthInstance)
    (availMap : Fin inst.horizon → ℕ) (f : Fin inst.horizon → Fin inst.n) :
    IsWallClockAvailableSchedule inst availMap f ↔
      (∀ j : Fin inst.n, (Finset.univ.filter fun u : Fin inst.horizon ↦ f u = j).card = inst.p) ∧
      (∀ u : Fin inst.horizon, inst.r (f u) ≤ availMap u) ∧
      (∀ (j : Fin inst.n) (u₁ u₂ : Fin inst.horizon),
        u₁ < u₂ → f u₁ = j → f u₂ = j → (∀ u : Fin inst.horizon, u₁ < u → u < u₂ → f u ≠ j) →
          inst.p ∣ (u₂.val - u₁.val - 1)) :=
  Iff.rfl

/-- Wall-clock schedule feasibility on available columns is equivalent to structured feasibility
on `compressedInstance inst availMap hcov` (`main.tex` line 507). -/
theorem isWallClockAvailableSchedule_iff_structured_compressed {inst : EqualLengthInstance}
    {availMap : Fin inst.horizon → ℕ} (hmono : StrictMono availMap)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u)
    (f : Fin inst.horizon → Fin inst.n) :
    IsWallClockAvailableSchedule inst availMap f ↔
      IsStructuredEqualLengthSchedule (compressedInstance inst availMap hcov) f := by
  have hiff := isStructuredEqualLengthSchedule_iff (compressedInstance inst availMap hcov) f
  rw [isWallClockAvailableSchedule_iff, hiff]
  simp only [compressedInstance_n, compressedInstance_p, compressedInstance_horizon,
    compressedInstance_r]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun u ↦ ?_, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun u ↦ ?_, h3⟩⟩
  · exact (compressedRelease_le_iff hmono hcov (f u) u).mpr (h2 u)
  · exact (compressedRelease_le_iff hmono hcov (f u) u).mp (h2 u)

/-- Wall-clock Total Weighted Completion Time $\sum_{j=1}^n w_j \tau(C^{\mathrm{avail}}_j)$ when
unavailable periods are omitted and the $(u + 1)$-th available unit interval finishes at actual
wall-clock time `availMap u` (`main.tex` line 507). -/
noncomputable def wallClockTWCT (inst : EqualLengthInstance)
    (availMap : Fin inst.horizon → ℕ) (f : Fin inst.horizon → Fin inst.n) : ℝ :=
  separableScheduleCost inst
    (fun j c ↦ if h : 0 < c ∧ c - 1 < inst.horizon then
      (inst.w j : ℝ) * (availMap ⟨c - 1, h.2⟩ : ℝ) else 0) f

lemma wallClockTWCT_def (inst : EqualLengthInstance)
    (availMap : Fin inst.horizon → ℕ) (f : Fin inst.horizon → Fin inst.n) :
    wallClockTWCT inst availMap f =
      separableScheduleCost inst
        (fun j c ↦ if h : 0 < c ∧ c - 1 < inst.horizon then
          (inst.w j : ℝ) * (availMap ⟨c - 1, h.2⟩ : ℝ) else 0) f :=
  rfl

/-- **Exact Maintenance / Unavailability Correspondence (`main.tex` line 507)**: omitting
unavailable columns produces a compressed `np`-column BLP (`compressedInstance`) whose feasible
Boolean vectors correspond bijectively to `IsWallClockAvailableSchedule` schedules, and substituting
wall-clock completion weights $w_{jpt} = w_j \tau(t)$ recovers the exact `wallClockTWCT`. -/
theorem wallClock_blp_exact_correspondence {inst : EqualLengthInstance}
    {availMap : Fin inst.horizon → ℕ} (hmono : StrictMono availMap)
    (hcov : ∀ j : Fin inst.n, ∃ u : Fin inst.horizon, inst.r j ≤ availMap u) :
    let cInst := compressedInstance inst availMap hcov
    let wCost : Fin inst.n → ℕ → ℝ := fun j c ↦
      if h : 0 < c ∧ c - 1 < inst.horizon then
        (inst.w j : ℝ) * (availMap ⟨c - 1, h.2⟩ : ℝ)
      else 0
    (∀ f : Fin inst.horizon → Fin inst.n, IsWallClockAvailableSchedule inst availMap f →
      BLPFeasible cInst (scheduleToBLP cInst f) ∧
      generalBLPObjective cInst wCost (fun j k u ↦ (scheduleToBLP cInst f j k u : ℝ)) =
        wallClockTWCT inst availMap f) ∧
    (∀ x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ, BLPFeasible cInst x →
      IsWallClockAvailableSchedule inst availMap (blpToSchedule cInst x) ∧
      wallClockTWCT inst availMap (blpToSchedule cInst x) =
        generalBLPObjective cInst wCost (fun j k u ↦ (x j k u : ℝ))) := by
  intro cInst wCost
  refine ⟨fun f hf ↦ ?_, fun x hx ↦ ?_⟩
  · have hstruct : IsStructuredEqualLengthSchedule cInst f :=
      (isWallClockAvailableSchedule_iff_structured_compressed hmono hcov f).mp hf
    refine ⟨scheduleToBLP_feasible hstruct, ?_⟩
    exact scheduleToBLP_generalObjective (inst := cInst) wCost hstruct
  · have hstruct : IsStructuredEqualLengthSchedule cInst (blpToSchedule cInst x) :=
      blpToSchedule_structured hx
    refine ⟨(isWallClockAvailableSchedule_iff_structured_compressed hmono hcov _).mpr hstruct, ?_⟩
    exact blpToSchedule_generalObjective (inst := cInst) wCost hx

end

end Papers.arxiv_2012_08152
