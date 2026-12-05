module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Eshragh, "Surprise Maximization: A
   Dynamic Programming Approach", arXiv:2012.14933, https://arxiv.org/abs/2012.14933. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2012_14933.Defs

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surprise Maximization: Dynamic Programming Optimality Proofs

Complete formalization of the dynamic programming theorem, optimal policy characterization,
global simplex optimality corollary, and source-errata counterexamples from Ali Eshragh,
*Surprise Maximization: A Dynamic Programming Approach* (`arXiv:2012.14933`).

## Main declarations

- `Papers.arxiv_2012_14933.stageObjective_ge_opt`: Exact univariate minimization bound
  `x \log x - x \log r - (r - x) c \ge -r c - r e^{-(c + 1)}` on `[0, r]` with unique attainment
  at `x^* = r e^{-(c + 1)}`.
- `Papers.arxiv_2012_14933.bellmanValue_penultimate`: Base step `j = m - 1` yielding
  `p_{m-1}^*(r) = r e^{-1}` and `V_{m-1}(r) = -p_{m-1}^*(r)`.
- `Papers.arxiv_2012_14933.bellmanValue_eq_closedForm`: Main dynamic programming theorem
  `V_j(r) = -\sum_{i=j}^{m-1} p_i^*(r)` for all stages `j` and remaining budgets `r \ge 0`.
- `Papers.arxiv_2012_14933.optStagePolicy_attains_bellman`: Attainment and uniqueness of the
  optimal stage policy `p_j^*(r) = r e^{-\gamma_j}` in the Bellman optimality equation.
- `Papers.arxiv_2012_14933.optAllocationSimplex_minimizes_SM2`,
  `Papers.arxiv_2012_14933.optAllocationSimplex_unique_minimizer_SM2`: Global optimality and
  uniqueness of `p^*` for model `SM2` over `Convexity.StdSimplex ℝ (Fin m)`.
- `Papers.arxiv_2012_14933.optAllocationSimplex_minimizes_SM1`,
  `Papers.arxiv_2012_14933.optAllocationSimplex_maximizes_neg_SM1`: Global optimality of `p^*`
  for model `SM1` and for the negated Borwein–Borwein–Maréchal surprise objective.
- `Papers.arxiv_2012_14933.erratum_max_bellman_counterexample`,
  `Papers.arxiv_2012_14933.erratum_gamma_index_range_counterexample`: Formal counterexamples
  for the `\max` vs `\min` convention and the `\gamma_j` recurrence index range.

## Source correspondence

- `MaxSur_3.tex:64-73`:
  Base step `j = m` and `j = m - 1`.
- `MaxSur_3.tex:76-103`: Main Theorem and induction.
- `MaxSur_3.tex:105-113`: Corollary on global optimality of `p^*` for `SM2` and `SM1`.

## Formalization Notes

- In `MaxSur_3.tex`, `SM1`, `SM2`, and `\eqref{EquBOE}` are stated with `\max`, whereas
  `x \log x - x \log r` is convex and minimized at `p_j^*(r)`.
- In `\eqref{EquGam}` (`MaxSur_3.tex:84`), the recurrence index range is printed as
  `j = 1, \ldots, m - 1` rather than `j = 2, \ldots, m`.
-/

public section

namespace Papers.arxiv_2012_14933

open Finset Real

/-! ### Univariate stage minimization bound (`MaxSur_3.tex:69, 102`) -/

/-- For `r > 0` and `c : ℝ`, the convex stage objective
`x \mapsto x \log x - x \log r - (r - x) c` on `[0, r]` attains its unique global minimum
`-r c - r e^{-(c + 1)}` at `x^* = r e^{-(c + 1)}`. -/
theorem stageObjective_ge_opt {r c x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc 0 r) :
    -r * c - r * Real.exp (-(c + 1)) ≤ x * Real.log x - x * Real.log r - (r - x) * c ∧
      (x * Real.log x - x * Real.log r - (r - x) * c = -r * c - r * Real.exp (-(c + 1)) ↔
        x = r * Real.exp (-(c + 1))) := by
  set xStar := r * Real.exp (-(c + 1))
  have hxStar_pos : 0 < xStar := by positivity
  have hxStar_log : Real.log xStar = Real.log r - (c + 1) := by
    rw [Real.log_mul hr.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hdiff :
      x * Real.log x - x * Real.log r - (r - x) * c - (-r * c - xStar) =
        x * (Real.log x - Real.log xStar - 1) + xStar := by
    rw [hxStar_log]
    ring
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp only [zero_mul, sub_zero, zero_sub]
    refine ⟨by linarith, ⟨fun heq ↦ by linarith, fun heq ↦ by linarith⟩⟩
  · set t := x / xStar
    have ht_pos : 0 < t := div_pos hx_pos hxStar_pos
    have hx_eq : x = xStar * t := (mul_div_cancel₀ x hxStar_pos.ne').symm
    have hlog_t : Real.log t = Real.log x - Real.log xStar :=
      Real.log_div hx_pos.ne' hxStar_pos.ne'
    have hrewrite :
        x * (Real.log x - Real.log xStar - 1) + xStar =
          xStar * (1 - t - Real.negMulLog t) := by
      rw [Real.negMulLog_def, ← hlog_t, hx_eq]
      ring
    have hbound : 0 ≤ 1 - t - Real.negMulLog t := by
      linarith [Real.negMulLog_le_one_sub_self (le_of_lt ht_pos)]
    refine ⟨?_, ?_⟩
    · have hnonneg : 0 ≤ xStar * (1 - t - Real.negMulLog t) := mul_nonneg hxStar_pos.le hbound
      linarith
    · constructor
      · intro heq
        have hzero : xStar * (1 - t - Real.negMulLog t) = 0 := by linarith
        have ht1 : t = 1 := by
          by_contra hne
          have hlt := Real.negMulLog_lt_one_sub_self (le_of_lt ht_pos) hne
          have hpos : 0 < xStar * (1 - t - Real.negMulLog t) :=
            mul_pos hxStar_pos (by linarith)
          linarith
        rw [hx_eq, ht1, mul_one]
      · rintro rfl
        have ht_one : t = 1 := div_self hxStar_pos.ne'
        have hzero : xStar * (1 - t - Real.negMulLog t) = 0 := by
          rw [ht_one, Real.negMulLog_one]
          ring
        linarith

/-! ### Private stage-decomposition helpers -/

private lemma optStagePolicy_mem_Icc (m : ℕ) (j : Fin m) {r : ℝ} (hr : 0 ≤ r) :
    optStagePolicy m j r ∈ Set.Icc 0 r := by
  rw [optStagePolicy_def]
  have hexp_pos : 0 ≤ Real.exp (-gammaSeq m j) := Real.exp_nonneg _
  have hexp_le : Real.exp (-gammaSeq m j) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (gammaSeq_nonneg m j))
  exact ⟨mul_nonneg hr hexp_pos, mul_le_of_le_one_right hr hexp_le⟩

/-- Closed-form value identity `-\sum_{i=k}^{m-1} p_i^*(r) = -r (\gamma_{k-1} - 1)` for
`1 ≤ k < m` (`MaxSur_3.tex:99-100`). -/
lemma closedFormValue_eq_sub_one (m : ℕ) (k : ℕ) (hk : 1 ≤ k) (hkm : k < m) (r : ℝ) :
    closedFormValue m ⟨k, hkm⟩ r = -r * (gammaSeq m ⟨k - 1, by omega⟩ - 1) := by
  rw [closedFormValue_def]
  have hfilter :
      univ.filter (fun i : Fin m ↦ (⟨k, hkm⟩ : Fin m) ≤ i ∧ i.val + 1 < m) =
        univ.filter (fun i : Fin m ↦ k ≤ i.val ∧ i.val + 1 < m) := by
    ext i
    simp [Fin.le_def]
  rw [hfilter]
  simp_rw [optStagePolicy_def, ← mul_sum]
  rw [sum_exp_neg_gammaSeq m k hk hkm]
  ring

private lemma closedFormValue_succ (m : ℕ) (jval : ℕ) (hj1 : jval + 1 < m) (r : ℝ) :
    closedFormValue m ⟨jval, Nat.lt_of_succ_lt hj1⟩ r =
      -r * (gammaSeq m ⟨jval, Nat.lt_of_succ_lt hj1⟩ - 1) -
        r * Real.exp (-((gammaSeq m ⟨jval, Nat.lt_of_succ_lt hj1⟩ - 1) + 1)) := by
  have hjlt : jval < m := Nat.lt_of_succ_lt hj1
  rw [closedFormValue_def]
  have hdisj : Disjoint ({⟨jval, hjlt⟩} : Finset (Fin m))
      (univ.filter (fun i : Fin m ↦ (⟨jval + 1, hj1⟩ : Fin m) ≤ i ∧ i.val + 1 < m)) := by
    rw [disjoint_singleton_left]
    simp [Fin.le_def]
  have hunion :
      univ.filter (fun i : Fin m ↦ (⟨jval, hjlt⟩ : Fin m) ≤ i ∧ i.val + 1 < m) =
        insert ⟨jval, hjlt⟩
          (univ.filter (fun i : Fin m ↦ (⟨jval + 1, hj1⟩ : Fin m) ≤ i ∧ i.val + 1 < m)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  have hrest :
      -∑ i ∈ univ.filter (fun i : Fin m ↦ (⟨jval + 1, hj1⟩ : Fin m) ≤ i ∧ i.val + 1 < m),
          optStagePolicy m i r =
        closedFormValue m ⟨jval + 1, hj1⟩ r :=
    (closedFormValue_def m ⟨jval + 1, hj1⟩ r).symm
  rw [hunion, sum_insert (disjoint_singleton_left.mp hdisj), neg_add, hrest,
    closedFormValue_eq_sub_one m (jval + 1) (by omega) hj1 r]
  have hidx : (⟨jval + 1 - 1, by omega⟩ : Fin m) = ⟨jval, hjlt⟩ := Fin.ext (by dsimp)
  rw [hidx, optStagePolicy_def]
  ring_nf

private lemma bellmanStageCost_closedForm (m : ℕ) (jval : ℕ) (hj1 : jval + 1 < m) (r x : ℝ) :
    bellmanStageCost r x (closedFormValue m ⟨jval + 1, hj1⟩ (r - x)) =
      x * Real.log x - x * Real.log r -
        (r - x) * (gammaSeq m ⟨jval, Nat.lt_of_succ_lt hj1⟩ - 1) := by
  have hjlt : jval < m := Nat.lt_of_succ_lt hj1
  rw [bellmanStageCost_def, closedFormValue_eq_sub_one m (jval + 1) (by omega) hj1 (r - x)]
  have hidx : (⟨jval + 1 - 1, by omega⟩ : Fin m) = ⟨jval, hjlt⟩ := Fin.ext (by dsimp)
  rw [hidx]
  ring

private lemma closedFormValue_le_stageCost (m : ℕ) (jval : ℕ) (hj1 : jval + 1 < m)
    {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Set.Icc 0 r) :
    closedFormValue m ⟨jval, Nat.lt_of_succ_lt hj1⟩ r ≤
      bellmanStageCost r x (closedFormValue m ⟨jval + 1, hj1⟩ (r - x)) := by
  rw [closedFormValue_succ m jval hj1 r, bellmanStageCost_closedForm m jval hj1 r x]
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · have hx0 : x = 0 := by linarith [hx.1, hx.2]
    rw [← hr0, hx0]
    simp
  · exact (stageObjective_ge_opt hrpos hx).1

/-! ### Closed-form Bellman theorem (`MaxSur_3.tex:64-103`) -/

/-- At the final stage `j = m - 1` (1-based `j = m`), `p_m^*(r) = r` (`MaxSur_3.tex:64`). -/
theorem optStagePolicy_last (m : ℕ) (hm : 0 < m) (r : ℝ) :
    optStagePolicy m ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ r = r := by
  rw [optStagePolicy_def, gammaSeq_last m hm]
  simp

/-- Main dynamic programming theorem (`MaxSur_3.tex:76-103`,
): for every stage `j` and every remaining budget `r ≥ 0`,
the Bellman value `V_j(r)` equals `-\sum_{i=j}^{m-1} p_i^*(r)`. -/
theorem bellmanValue_eq_closedForm (m : ℕ) (j : Fin m) {r : ℝ} (hr : 0 ≤ r) :
    bellmanValue m j r = closedFormValue m j r := by
  have haux : ∀ d : ℕ, ∀ (j : Fin m) {r : ℝ} (hr : 0 ≤ r), m - 1 - j.val = d →
      bellmanValue m j r = closedFormValue m j r := by
    intro d
    induction d with
    | zero =>
      intro j r hr hd
      have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq, bellmanValue_last m (by omega), closedFormValue_def]
      have hempty :
          univ.filter (fun i : Fin m ↦
            (⟨m - 1, by omega⟩ : Fin m) ≤ i ∧ i.val + 1 < m) = ∅ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.le_def]
        omega
      rw [hempty, sum_empty, neg_zero]
    | succ d ih =>
      intro j r hr hd
      obtain ⟨jval, hjlt⟩ := j
      dsimp at hd
      have hj1 : jval + 1 < m := by omega
      rw [bellmanValue_step m jval hj1 r]
      have h_eval : ∀ x ∈ Set.Icc 0 r,
          bellmanStageCost r x (bellmanValue m ⟨jval + 1, hj1⟩ (r - x)) =
            bellmanStageCost r x (closedFormValue m ⟨jval + 1, hj1⟩ (r - x)) := by
        intro x hx
        rw [ih ⟨jval + 1, hj1⟩ (by linarith [hx.2]) (by dsimp; omega)]
      refine le_antisymm ?_ ?_
      · have hxStar_mem : optStagePolicy m ⟨jval, hjlt⟩ r ∈ Set.Icc 0 r :=
          optStagePolicy_mem_Icc m ⟨jval, hjlt⟩ hr
        refine csInf_le ⟨closedFormValue m ⟨jval, hjlt⟩ r, ?_⟩
          ⟨optStagePolicy m ⟨jval, hjlt⟩ r, hxStar_mem, ?_⟩
        · rintro y ⟨x, hx, rfl⟩
          dsimp only
          rw [h_eval x hx]
          exact closedFormValue_le_stageCost m jval hj1 hr hx
        · dsimp only
          rw [h_eval _ hxStar_mem, bellmanStageCost_closedForm m jval hj1,
            closedFormValue_succ m jval hj1, optStagePolicy_def]
          rcases eq_or_lt_of_le hr with hr0 | hrpos
          · rw [← hr0]; simp
          · have hexp : -((gammaSeq m ⟨jval, hjlt⟩ - 1) + 1) = -gammaSeq m ⟨jval, hjlt⟩ := by ring
            rw [Real.log_mul hrpos.ne' (Real.exp_ne_zero _), Real.log_exp, hexp]
            ring
      · refine le_csInf ⟨bellmanStageCost r 0 (bellmanValue m ⟨jval + 1, hj1⟩ (r - 0)),
            ⟨0, ⟨le_rfl, hr⟩, rfl⟩⟩ ?_
        rintro y ⟨x, hx, rfl⟩
        dsimp only
        rw [h_eval x hx]
        exact closedFormValue_le_stageCost m jval hj1 hr hx
  exact haux (m - 1 - j.val) j hr rfl

private lemma bellmanStep_le_stageCost (m : ℕ) (jval : ℕ) (hj1 : jval + 1 < m)
    {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Set.Icc 0 r) :
    bellmanValue m ⟨jval, Nat.lt_of_succ_lt hj1⟩ r ≤
      bellmanStageCost r x (bellmanValue m ⟨jval + 1, hj1⟩ (r - x)) := by
  have hjlt : jval < m := Nat.lt_of_succ_lt hj1
  rw [bellmanValue_step m jval hj1]
  refine csInf_le ⟨closedFormValue m ⟨jval, hjlt⟩ r, ?_⟩ ⟨x, hx, rfl⟩
  rintro y ⟨u, hu, rfl⟩
  dsimp only
  rw [bellmanValue_eq_closedForm m ⟨jval + 1, hj1⟩ (by linarith [hu.2])]
  exact closedFormValue_le_stageCost m jval hj1 hr hu

/-- The stage policy `p_j^*(r) = r e^{-\gamma_j}` attains the Bellman minimum in
`\eqref{EquBOE}` for all `r ≥ 0`, and is the unique minimizer on `[0, r]` whenever `r > 0`. -/
theorem optStagePolicy_attains_bellman (m : ℕ) (j : ℕ) (hj : j + 1 < m) {r : ℝ} (hr : 0 ≤ r) :
    bellmanValue m ⟨j, Nat.lt_of_succ_lt hj⟩ r =
      bellmanStageCost r (optStagePolicy m ⟨j, Nat.lt_of_succ_lt hj⟩ r)
        (bellmanValue m ⟨j + 1, hj⟩ (r - optStagePolicy m ⟨j, Nat.lt_of_succ_lt hj⟩ r)) ∧
      (0 < r → ∀ x ∈ Set.Icc 0 r,
        bellmanValue m ⟨j, Nat.lt_of_succ_lt hj⟩ r =
          bellmanStageCost r x (bellmanValue m ⟨j + 1, hj⟩ (r - x)) →
        x = optStagePolicy m ⟨j, Nat.lt_of_succ_lt hj⟩ r) := by
  have hjlt : j < m := Nat.lt_of_succ_lt hj
  have hxStar_mem : optStagePolicy m ⟨j, hjlt⟩ r ∈ Set.Icc 0 r :=
    optStagePolicy_mem_Icc m ⟨j, hjlt⟩ hr
  rw [bellmanValue_eq_closedForm m ⟨j, hjlt⟩ hr]
  refine ⟨?_, ?_⟩
  · rw [bellmanValue_eq_closedForm m ⟨j + 1, hj⟩ (by linarith [hxStar_mem.2]),
      bellmanStageCost_closedForm m j hj, closedFormValue_succ m j hj, optStagePolicy_def]
    rcases eq_or_lt_of_le hr with hr0 | hrpos
    · rw [← hr0]; simp
    · have hexp : -((gammaSeq m ⟨j, hjlt⟩ - 1) + 1) = -gammaSeq m ⟨j, hjlt⟩ := by ring
      rw [Real.log_mul hrpos.ne' (Real.exp_ne_zero _), Real.log_exp, hexp]
      ring
  · intro hr_pos x hx hEq
    rw [bellmanValue_eq_closedForm m ⟨j + 1, hj⟩ (by linarith [hx.2]),
      bellmanStageCost_closedForm m j hj, closedFormValue_succ m j hj] at hEq
    have hopt := ((stageObjective_ge_opt hr_pos hx).2).mp hEq.symm
    rw [optStagePolicy_def]
    convert hopt using 3
    ring

/-- Base induction step (`MaxSur_3.tex:70-73`, ,
): for `m ≥ 2` and `r ≥ 0`, `p_{m-1}^*(r) = r e^{-1}` and
`V_{m-1}(r) = -p_{m-1}^*(r) = -r e^{-1}`. -/
theorem bellmanValue_penultimate (m : ℕ) (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    optStagePolicy m ⟨m - 2, by omega⟩ r = r * Real.exp (-1) ∧
      bellmanValue m ⟨m - 2, by omega⟩ r = -optStagePolicy m ⟨m - 2, by omega⟩ r := by
  refine ⟨?_, ?_⟩
  · rw [optStagePolicy_def, gammaSeq_penultimate m hm]
  · rw [bellmanValue_eq_closedForm m ⟨m - 2, by omega⟩ hr, closedFormValue_def]
    have hfilter :
        univ.filter (fun i : Fin m ↦ (⟨m - 2, by omega⟩ : Fin m) ≤ i ∧ i.val + 1 < m) =
          {⟨m - 2, by omega⟩} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    rw [hfilter, sum_singleton]

/-! ### Global optimality and uniqueness corollary (`MaxSur_3.tex:105-113`) -/

private lemma sum_filter_lt_eq_sum_range (m : ℕ) (f : Fin m → ℝ) (g : ℕ → ℝ)
    (k : ℕ) (hk : k ≤ m) (hfg : ∀ (i : ℕ) (hi : i < k), f ⟨i, Nat.lt_of_lt_of_le hi hk⟩ = g i) :
    (∑ i ∈ univ.filter (fun i : Fin m ↦ i.val < k), f i) = ∑ i ∈ range k, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := by omega
    have hdisj : Disjoint ({⟨k, hk_lt⟩} : Finset (Fin m))
        (univ.filter (fun i : Fin m ↦ i.val < k)) := by
      rw [disjoint_singleton_left]
      simp
    have hunion :
        univ.filter (fun i : Fin m ↦ i.val < k + 1) =
          insert ⟨k, hk_lt⟩ (univ.filter (fun i : Fin m ↦ i.val < k)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [hunion, sum_insert (disjoint_singleton_left.mp hdisj), sum_range_succ,
      ih (by omega) (fun i hi ↦ hfg i (Nat.lt_succ_of_lt hi)), hfg k (Nat.lt_succ_self k),
      add_comm]

private lemma tailSum_simplex_eq_one_sub_range (m : ℕ) (w : Convexity.StdSimplex ℝ (Fin m))
    (g : ℕ → ℝ) (j : Fin m)
    (hwg : ∀ (i : ℕ) (hi : i < j.val), w.weights ⟨i, Nat.lt_trans hi j.isLt⟩ = g i) :
    tailSum m w.weights j = 1 - ∑ i ∈ range j.val, g i := by
  obtain ⟨jv, hjv⟩ := j
  have hsplit :
      (∑ i : Fin m, w.weights i) =
        (∑ i ∈ univ.filter (fun i : Fin m ↦ i.val < jv), w.weights i) +
          tailSum m w.weights ⟨jv, hjv⟩ := by
    rw [tailSum_def, ← sum_union]
    · congr 1
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, Fin.le_def]
      exact ⟨fun _ ↦ lt_or_ge i.val jv, fun _ ↦ trivial⟩
    · rw [disjoint_filter]
      intro i _ hlt hge
      simp only [Fin.le_def] at hge
      exact not_lt_of_ge hge hlt
  rw [w.total_of_fintype,
    sum_filter_lt_eq_sum_range m w.weights g jv (le_of_lt hjv) hwg] at hsplit
  linarith

/-- For the recursive optimal allocation `p^*`, the remaining budget `tailSum m p^* j`
at stage `j` equals `1 - \sum_{i < j} p_i^*`. -/
lemma tailSum_optAllocationSimplex_eq_remaining (m : ℕ) (hm : 0 < m) (j : Fin m) :
    tailSum m (optAllocationSimplex m hm).weights j =
      1 - ∑ i ∈ range j.val, optAllocation m i :=
  tailSum_simplex_eq_one_sub_range m (optAllocationSimplex m hm) (optAllocation m) j
    (fun i hi ↦ optAllocationSimplex_apply m hm ⟨i, Nat.lt_trans hi j.isLt⟩)

/-- Every coordinate of `p^*` is strictly positive (`0 < p_j^*` for all `j`). -/
theorem optAllocationSimplex_pos (m : ℕ) (hm : 0 < m) (j : Fin m) :
    0 < (optAllocationSimplex m hm).weights j := by
  obtain ⟨jv, hjv⟩ := j
  rw [optAllocationSimplex_apply]
  rcases eq_or_ne jv 0 with rfl | hjpos
  · rw [optAllocation_zero m hm, optStagePolicy_def]
    positivity
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos
    rw [optAllocation_succ m k hjv, optStagePolicy_def,
      one_sub_sum_optAllocation m (k + 1) (le_of_lt hjv)]
    refine mul_pos (prod_pos fun i hi ↦ ?_) (Real.exp_pos _)
    simp only [mem_filter, mem_univ, true_and] at hi
    have hγ : 1 ≤ gammaSeq m i := one_le_gammaSeq_of_lt_last m i (by omega)
    have hexp_lt : Real.exp (-gammaSeq m i) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith

/-- At `p^*`, the reduced objective `\widetilde{S_m}(p^*)` equals the Bellman value `V_1(1)`. -/
theorem surpriseObjSM2_optAllocationSimplex (m : ℕ) (hm : 0 < m) :
    surpriseObjSM2 m (optAllocationSimplex m hm).weights = bellmanValue m ⟨0, hm⟩ 1 := by
  have haux : ∀ d : ℕ, ∀ (j : Fin m), m - 1 - j.val = d →
      bellmanValue m j (tailSum m (optAllocationSimplex m hm).weights j) =
        ∑ i ∈ univ.filter (fun i : Fin m ↦ j ≤ i),
          (optAllocationSimplex m hm).weights i *
            (Real.log ((optAllocationSimplex m hm).weights i) -
              Real.log (tailSum m (optAllocationSimplex m hm).weights i)) := by
    intro d
    induction d with
    | zero =>
      intro j hd
      have hj_eq : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq]
      have hfilter :
          univ.filter (fun i : Fin m ↦ (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) ≤ i) =
            {⟨m - 1, Nat.sub_lt hm zero_lt_one⟩} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.ext_iff]
        omega
      rw [bellmanValue_last m hm, hfilter, sum_singleton, tailSum_last m hm, sub_self, mul_zero]
    | succ d ih =>
      intro j hd
      obtain ⟨jval, hjlt⟩ := j
      dsimp at hd
      have hj1 : jval + 1 < m := by omega
      have htail_succ := tailSum_succ m (optAllocationSimplex m hm).weights jval hj1
      have hrem_eq :
          tailSum m (optAllocationSimplex m hm).weights ⟨jval, hjlt⟩ -
            (optAllocationSimplex m hm).weights ⟨jval, hjlt⟩ =
              tailSum m (optAllocationSimplex m hm).weights ⟨jval + 1, hj1⟩ := by
        linarith
      have hp_eq :
          (optAllocationSimplex m hm).weights ⟨jval, hjlt⟩ =
            optStagePolicy m ⟨jval, hjlt⟩
              (tailSum m (optAllocationSimplex m hm).weights ⟨jval, hjlt⟩) := by
        rw [optAllocationSimplex_apply,
          tailSum_optAllocationSimplex_eq_remaining m hm ⟨jval, hjlt⟩]
        rcases eq_or_ne jval 0 with rfl | hjpos
        · rw [optAllocation_zero m hm]
          simp
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos
          rw [optAllocation_succ m k hjlt]
      have hattain :=
        (optStagePolicy_attains_bellman m jval hj1
          (tailSum_nonneg (optAllocationSimplex m hm).weights_nonneg ⟨jval, hjlt⟩)).1
      rw [← hp_eq, hrem_eq, bellmanStageCost_def] at hattain
      have hdisj : Disjoint ({⟨jval, hjlt⟩} : Finset (Fin m))
          (univ.filter (fun i : Fin m ↦ (⟨jval + 1, hj1⟩ : Fin m) ≤ i)) := by
        rw [disjoint_singleton_left]
        simp [Fin.le_def]
      have hunion :
          univ.filter (fun i : Fin m ↦ (⟨jval, hjlt⟩ : Fin m) ≤ i) =
            insert ⟨jval, hjlt⟩ (univ.filter (fun i : Fin m ↦ (⟨jval + 1, hj1⟩ : Fin m) ≤ i)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
        omega
      rw [hunion, sum_insert (disjoint_singleton_left.mp hdisj),
        ← ih ⟨jval + 1, hj1⟩ (by dsimp; omega), hattain]
      ring
  have h0 := haux (m - 1) ⟨0, hm⟩ (by simp)
  rw [tailSum_zero m hm, (optAllocationSimplex m hm).total_of_fintype] at h0
  rw [surpriseObjSM2_def]
  have huniv : univ.filter (fun i : Fin m ↦ (⟨0, hm⟩ : Fin m) ≤ i) = univ := by
    ext i
    simp [Fin.le_def]
  rw [huniv] at h0
  exact h0.symm

private lemma bellmanValue_le_tail_surprise (m : ℕ) (w : Convexity.StdSimplex ℝ (Fin m))
    (j : Fin m) :
    bellmanValue m j (tailSum m w.weights j) ≤
      ∑ i ∈ univ.filter (fun i : Fin m ↦ j ≤ i),
        w.weights i * (Real.log (w.weights i) - Real.log (tailSum m w.weights i)) := by
  have hm : 0 < m := by simpa using Fintype.card_pos_iff.mpr w.nonempty
  have haux : ∀ d : ℕ, ∀ (j : Fin m), m - 1 - j.val = d →
      bellmanValue m j (tailSum m w.weights j) ≤
        ∑ i ∈ univ.filter (fun i : Fin m ↦ j ≤ i),
          w.weights i * (Real.log (w.weights i) - Real.log (tailSum m w.weights i)) := by
    intro d
    induction d with
    | zero =>
      intro j hd
      have hj_eq : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq]
      have hfilter :
          univ.filter (fun i : Fin m ↦ (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) ≤ i) =
            {⟨m - 1, Nat.sub_lt hm zero_lt_one⟩} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.ext_iff]
        omega
      rw [bellmanValue_last m hm, hfilter, sum_singleton, tailSum_last m hm, sub_self, mul_zero]
    | succ d ih =>
      intro j hd
      obtain ⟨jval, hjlt⟩ := j
      dsimp at hd
      have hj1 : jval + 1 < m := by omega
      have htail_succ := tailSum_succ m w.weights jval hj1
      have hrem_eq :
          tailSum m w.weights ⟨jval, hjlt⟩ - w.weights ⟨jval, hjlt⟩ =
            tailSum m w.weights ⟨jval + 1, hj1⟩ := by
        linarith
      have hstep_le :=
        bellmanStep_le_stageCost m jval hj1
          (tailSum_nonneg w.weights_nonneg ⟨jval, hjlt⟩)
          ⟨w.weights_nonneg ⟨jval, hjlt⟩, le_tailSum w.weights_nonneg ⟨jval, hjlt⟩⟩
      rw [hrem_eq, bellmanStageCost_def] at hstep_le
      have hdisj : Disjoint ({⟨jval, hjlt⟩} : Finset (Fin m))
          (univ.filter (fun i : Fin m ↦ (⟨jval + 1, hj1⟩ : Fin m) ≤ i)) := by
        rw [disjoint_singleton_left]
        simp [Fin.le_def]
      have hunion :
          univ.filter (fun i : Fin m ↦ (⟨jval, hjlt⟩ : Fin m) ≤ i) =
            insert ⟨jval, hjlt⟩ (univ.filter (fun i : Fin m ↦ (⟨jval + 1, hj1⟩ : Fin m) ≤ i)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
        omega
      rw [hunion, sum_insert (disjoint_singleton_left.mp hdisj)]
      have hrec := ih ⟨jval + 1, hj1⟩ (by dsimp; omega)
      linarith
  exact haux (m - 1 - j.val) j rfl

/-- Bellman dynamic programming lower bound: for any feasible simplex point `w`,
`V_1(1) \le \widetilde{S_m}(w)`. -/
theorem bellmanValue_le_surpriseObjSM2 (m : ℕ) (w : Convexity.StdSimplex ℝ (Fin m)) :
    bellmanValue m ⟨0, by simpa using Fintype.card_pos_iff.mpr w.nonempty⟩ 1 ≤
      surpriseObjSM2 m w.weights := by
  have hm : 0 < m := by simpa using Fintype.card_pos_iff.mpr w.nonempty
  have h0 := bellmanValue_le_tail_surprise m w ⟨0, hm⟩
  rw [tailSum_zero m hm, w.total_of_fintype] at h0
  rw [surpriseObjSM2_def]
  have huniv : univ.filter (fun i : Fin m ↦ (⟨0, hm⟩ : Fin m) ≤ i) = univ := by
    ext i
    simp [Fin.le_def]
  rwa [huniv] at h0

/-- Corollary (`MaxSur_3.tex:105-113`): the dynamic programming allocation `p^*` is a global
minimizer of `\widetilde{S_m}` over `Convexity.StdSimplex ℝ (Fin m)`. -/
theorem optAllocationSimplex_minimizes_SM2 (m : ℕ) (hm : 0 < m)
    (w : Convexity.StdSimplex ℝ (Fin m)) :
    surpriseObjSM2 m (optAllocationSimplex m hm).weights ≤ surpriseObjSM2 m w.weights := by
  rw [surpriseObjSM2_optAllocationSimplex m hm]
  exact bellmanValue_le_surpriseObjSM2 m w

/-- `p^*` is a global minimizer of the original objective `S_m` of model `SM1` over
`Convexity.StdSimplex ℝ (Fin m)`. -/
theorem optAllocationSimplex_minimizes_SM1 (m : ℕ) (hm : 0 < m)
    (w : Convexity.StdSimplex ℝ (Fin m)) :
    surpriseObjSM1 m (optAllocationSimplex m hm).weights ≤ surpriseObjSM1 m w.weights :=
  (isMinOn_surpriseObjSM1_iff m (optAllocationSimplex m hm)).mpr
    (optAllocationSimplex_minimizes_SM2 m hm) w

/-- Equivalently, `p^*` globally maximizes the negated Borwein–Borwein–Maréchal surprise
`-S_m` over `Convexity.StdSimplex ℝ (Fin m)`. -/
theorem optAllocationSimplex_maximizes_neg_SM1 (m : ℕ) (hm : 0 < m)
    (w : Convexity.StdSimplex ℝ (Fin m)) :
    -surpriseObjSM1 m w.weights ≤ -surpriseObjSM1 m (optAllocationSimplex m hm).weights :=
  neg_le_neg (optAllocationSimplex_minimizes_SM1 m hm w)

/-- Uniqueness of the global minimizer `p^*` over `Convexity.StdSimplex ℝ (Fin m)`:
any simplex point achieving `\widetilde{S_m}(w) = \widetilde{S_m}(p^*)` equals `p^*`. -/
theorem optAllocationSimplex_unique_minimizer_SM2 (m : ℕ) (hm : 0 < m)
    (w : Convexity.StdSimplex ℝ (Fin m))
    (heq : surpriseObjSM2 m w.weights = surpriseObjSM2 m (optAllocationSimplex m hm).weights) :
    w = optAllocationSimplex m hm := by
  have hval : surpriseObjSM2 m w.weights = bellmanValue m ⟨0, hm⟩ 1 := by
    rw [heq, surpriseObjSM2_optAllocationSimplex m hm]
  have hstage : ∀ k : ℕ, (hk : k < m) →
      0 < tailSum m w.weights ⟨k, hk⟩ ∧
        bellmanValue m ⟨k, hk⟩ (tailSum m w.weights ⟨k, hk⟩) =
          ∑ i ∈ univ.filter (fun i : Fin m ↦ (⟨k, hk⟩ : Fin m) ≤ i),
            w.weights i * (Real.log (w.weights i) - Real.log (tailSum m w.weights i)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have htail0 : tailSum m w.weights ⟨0, hk⟩ = 1 := by
        rw [tailSum_zero m hm, w.total_of_fintype]
      refine ⟨by linarith, ?_⟩
      rw [htail0, ← hval, surpriseObjSM2_def]
      congr 1
      ext i
      simp [Fin.le_def]
    | succ k ih =>
      intro hk1
      obtain ⟨htailk_pos, hbelk⟩ := ih (by omega)
      have htail_succ := tailSum_succ m w.weights k hk1
      have hrem_eq :
          tailSum m w.weights ⟨k, by omega⟩ - w.weights ⟨k, by omega⟩ =
            tailSum m w.weights ⟨k + 1, hk1⟩ := by
        linarith
      have hdisj : Disjoint ({⟨k, by omega⟩} : Finset (Fin m))
          (univ.filter (fun i : Fin m ↦ (⟨k + 1, hk1⟩ : Fin m) ≤ i)) := by
        rw [disjoint_singleton_left]
        simp [Fin.le_def]
      have hunion :
          univ.filter (fun i : Fin m ↦ (⟨k, by omega⟩ : Fin m) ≤ i) =
            insert ⟨k, by omega⟩ (univ.filter (fun i : Fin m ↦ (⟨k + 1, hk1⟩ : Fin m) ≤ i)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
        omega
      rw [hunion, sum_insert (disjoint_singleton_left.mp hdisj)] at hbelk
      have hstep_le :=
        bellmanStep_le_stageCost m k hk1 htailk_pos.le
          ⟨w.weights_nonneg _, le_tailSum w.weights_nonneg _⟩
      have hlower := bellmanValue_le_tail_surprise m w ⟨k + 1, hk1⟩
      rw [hrem_eq, bellmanStageCost_def] at hstep_le
      have hbelk1 :
          bellmanValue m ⟨k + 1, hk1⟩ (tailSum m w.weights ⟨k + 1, hk1⟩) =
            ∑ i ∈ univ.filter (fun i : Fin m ↦ (⟨k + 1, hk1⟩ : Fin m) ≤ i),
              w.weights i * (Real.log (w.weights i) - Real.log (tailSum m w.weights i)) := by
        linarith
      have hcost_eq :
          bellmanValue m ⟨k, by omega⟩ (tailSum m w.weights ⟨k, by omega⟩) =
            bellmanStageCost (tailSum m w.weights ⟨k, by omega⟩) (w.weights ⟨k, by omega⟩)
              (bellmanValue m ⟨k + 1, hk1⟩
                (tailSum m w.weights ⟨k, by omega⟩ - w.weights ⟨k, by omega⟩)) := by
        rw [hrem_eq, bellmanStageCost_def]
        linarith
      have hwk_eq :=
        (optStagePolicy_attains_bellman m k hk1 htailk_pos.le).2 htailk_pos
          (w.weights ⟨k, by omega⟩) ⟨w.weights_nonneg _, le_tailSum w.weights_nonneg _⟩ hcost_eq
      have htailk1_pos : 0 < tailSum m w.weights ⟨k + 1, hk1⟩ := by
        rw [← hrem_eq, hwk_eq, optStagePolicy_def]
        have hγ : 1 ≤ gammaSeq m ⟨k, by omega⟩ :=
          one_le_gammaSeq_of_lt_last m ⟨k, by omega⟩ hk1
        have hexp_lt : Real.exp (-gammaSeq m ⟨k, by omega⟩) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith
      exact ⟨htailk1_pos, hbelk1⟩
  have hcoord : ∀ k : ℕ, (hk : k < m) → w.weights ⟨k, hk⟩ = optAllocation m k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases eq_or_ne k 0 with rfl | hkpos
      · rcases eq_or_lt_of_le (Nat.one_le_of_lt hk) with hm1 | hm2
        · have hm_eq : m = 1 := by omega
          subst hm_eq
          have hw0 : w.weights ⟨0, hk⟩ = 1 := by
            simp
          have h0_last : (⟨0, hk⟩ : Fin 1) = ⟨1 - 1, Nat.sub_lt hk zero_lt_one⟩ := rfl
          rw [hw0, optAllocation_zero 1 hk, optStagePolicy_def, h0_last, gammaSeq_last 1 hk]
          simp
        · obtain ⟨htail0_pos, hbel0⟩ := hstage 0 hk
          obtain ⟨_, hbel1⟩ := hstage 1 hm2
          have hdisj : Disjoint ({⟨0, hk⟩} : Finset (Fin m))
              (univ.filter (fun i : Fin m ↦ (⟨1, hm2⟩ : Fin m) ≤ i)) := by
            rw [disjoint_singleton_left]
            simp [Fin.le_def]
          have hunion :
              univ.filter (fun i : Fin m ↦ (⟨0, hk⟩ : Fin m) ≤ i) =
                insert ⟨0, hk⟩ (univ.filter (fun i : Fin m ↦ (⟨1, hm2⟩ : Fin m) ≤ i)) := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
            omega
          have htail_succ := tailSum_succ m w.weights 0 hm2
          have hrem_eq :
              tailSum m w.weights ⟨0, hk⟩ - w.weights ⟨0, hk⟩ =
                tailSum m w.weights ⟨1, hm2⟩ := by
            linarith
          rw [hunion, sum_insert (disjoint_singleton_left.mp hdisj)] at hbel0
          have hcost_eq :
              bellmanValue m ⟨0, hk⟩ (tailSum m w.weights ⟨0, hk⟩) =
                bellmanStageCost (tailSum m w.weights ⟨0, hk⟩) (w.weights ⟨0, hk⟩)
                  (bellmanValue m ⟨1, hm2⟩
                    (tailSum m w.weights ⟨0, hk⟩ - w.weights ⟨0, hk⟩)) := by
            rw [hrem_eq, bellmanStageCost_def]
            linarith
          have hw0_eq :=
            (optStagePolicy_attains_bellman m 0 hm2 htail0_pos.le).2 htail0_pos
              (w.weights ⟨0, hk⟩) ⟨w.weights_nonneg _, le_tailSum w.weights_nonneg _⟩ hcost_eq
          rw [tailSum_zero m hm, w.total_of_fintype] at hw0_eq
          rw [hw0_eq, optAllocation_zero m hm]
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
        have hrem_k1 :
            tailSum m w.weights ⟨k' + 1, hk⟩ = 1 - ∑ i ∈ range (k' + 1), optAllocation m i :=
          tailSum_simplex_eq_one_sub_range m w (optAllocation m) ⟨k' + 1, hk⟩
            (fun i hi ↦ ih i hi (Nat.lt_trans hi hk))
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1_last | hk2
        · have hlast : (⟨k' + 1, hk⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
            Fin.ext (by dsimp; omega)
          have hw_last :
              w.weights ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ =
                tailSum m w.weights ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
            (tailSum_last m hm w.weights).symm
          rw [hlast, hw_last, ← hlast, hrem_k1, optAllocation_succ m k' hk,
            optStagePolicy_def, hlast, gammaSeq_last m hm]
          simp
        · obtain ⟨htailk1_pos, hbelk1⟩ := hstage (k' + 1) hk
          obtain ⟨_, hbelk2⟩ := hstage (k' + 2) hk2
          have hdisj : Disjoint ({⟨k' + 1, hk⟩} : Finset (Fin m))
              (univ.filter (fun i : Fin m ↦ (⟨k' + 2, hk2⟩ : Fin m) ≤ i)) := by
            rw [disjoint_singleton_left]
            simp [Fin.le_def]
          have hunion :
              univ.filter (fun i : Fin m ↦ (⟨k' + 1, hk⟩ : Fin m) ≤ i) =
                insert ⟨k' + 1, hk⟩
                  (univ.filter (fun i : Fin m ↦ (⟨k' + 2, hk2⟩ : Fin m) ≤ i)) := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
            omega
          have htail_succ := tailSum_succ m w.weights (k' + 1) hk2
          have hrem_eq :
              tailSum m w.weights ⟨k' + 1, hk⟩ - w.weights ⟨k' + 1, hk⟩ =
                tailSum m w.weights ⟨k' + 2, hk2⟩ := by
            linarith
          rw [hunion, sum_insert (disjoint_singleton_left.mp hdisj)] at hbelk1
          have hcost_eq :
              bellmanValue m ⟨k' + 1, hk⟩ (tailSum m w.weights ⟨k' + 1, hk⟩) =
                bellmanStageCost (tailSum m w.weights ⟨k' + 1, hk⟩) (w.weights ⟨k' + 1, hk⟩)
                  (bellmanValue m ⟨k' + 2, hk2⟩
                    (tailSum m w.weights ⟨k' + 1, hk⟩ - w.weights ⟨k' + 1, hk⟩)) := by
            rw [hrem_eq, bellmanStageCost_def]
            linarith
          have hwk1_eq :=
            (optStagePolicy_attains_bellman m (k' + 1) hk2 htailk1_pos.le).2 htailk1_pos
              (w.weights ⟨k' + 1, hk⟩) ⟨w.weights_nonneg _, le_tailSum w.weights_nonneg _⟩ hcost_eq
          rw [hwk1_eq, hrem_k1, optAllocation_succ m k' hk]
  ext j
  rw [optAllocationSimplex_apply]
  exact hcoord j.val j.isLt

/-! ### Source-errata counterexamples (`README.md#formalization-notes`) -/

/-- Counterexample for `MaxSur_3.tex:32-48, 58-73` (`README.md#formalization-notes` Item 1): for
`m = 2`,
the endpoint allocation `(1, 0)` achieves strictly larger `S_2` and `\widetilde{S_2}` (and
stage cost `h(1) = 0 > -e^{-1} = h(e^{-1})`) than `p^* = (e^{-1}, 1 - e^{-1})`. -/
theorem erratum_max_bellman_counterexample :
    ∃ wEnd : Convexity.StdSimplex ℝ (Fin 2),
      bellmanStageCost 1 (optStagePolicy 2 ⟨0, by omega⟩ 1) 0 < bellmanStageCost 1 1 0 ∧
        surpriseObjSM2 2 (optAllocationSimplex 2 (by omega)).weights <
          surpriseObjSM2 2 wEnd.weights := by
  let wEnd : Convexity.StdSimplex ℝ (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm ![1, 0]
      nonneg := fun i ↦ by fin_cases i <;> simp
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [Fin.sum_univ_two] }
  refine ⟨wEnd, ?_, ?_⟩
  · rw [bellmanStageCost_def, bellmanStageCost_def, optStagePolicy_def,
      gammaSeq_penultimate 2 (by omega)]
    simp only [Real.log_one, mul_zero, sub_zero, add_zero, one_mul, Real.log_exp]
    have hexp : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    linarith
  · have hopt := surpriseObjSM2_optAllocationSimplex 2 (by omega)
    rw [(bellmanValue_penultimate 2 (by omega) zero_le_one).2, optStagePolicy_def,
      gammaSeq_penultimate 2 (by omega)] at hopt
    have hwend : surpriseObjSM2 2 wEnd.weights = 0 := by
      rw [surpriseObjSM2_def, Fin.sum_univ_two]
      have hw0 : wEnd.weights 0 = 1 := rfl
      have hw1 : wEnd.weights 1 = 0 := rfl
      have ht0 : tailSum 2 wEnd.weights ⟨0, by omega⟩ = 1 := by
        rw [tailSum_zero 2 (by omega), Fin.sum_univ_two, hw0, hw1, add_zero]
      change wEnd.weights 0 * (Real.log (wEnd.weights 0) -
          Real.log (tailSum 2 wEnd.weights ⟨0, by omega⟩)) +
        wEnd.weights 1 * (Real.log (wEnd.weights 1) - Real.log (tailSum 2 wEnd.weights 1)) = 0
      rw [hw0, hw1, ht0]
      simp
    have hexp : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    linarith

/-- Counterexample for `MaxSur_3.tex:84` (, `README.md#formalization-notes` Item 2):
for `m = 2`
and `(\gamma_0, \gamma_1, \gamma_2) = (1, 0, 0)`, the literal recurrence
`\gamma_{j-1} = \gamma_j + e^{-\gamma_j}` holds for all `j = 1, \ldots, m - 1` and `\gamma_2 = 0`,
yet `\gamma_1 = 0 \ne 1`. -/
theorem erratum_gamma_index_range_counterexample :
    ∃ γ : Fin 3 → ℝ,
      γ 2 = 0 ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 - 1 →
          ∃ (hj0 : j - 1 < 3) (hj1 : j < 3),
            γ ⟨j - 1, hj0⟩ = γ ⟨j, hj1⟩ + Real.exp (-γ ⟨j, hj1⟩)) ∧
        γ 1 ≠ gammaSeq 2 ⟨0, by omega⟩ := by
  refine ⟨![1, 0, 0], rfl, ?_, ?_⟩
  · intro j hj1 hj2
    have hj_eq : j = 1 := by omega
    subst hj_eq
    refine ⟨by omega, by omega, ?_⟩
    simp
  · rw [gammaSeq_penultimate 2 (by omega)]
    simp

end Papers.arxiv_2012_14933
