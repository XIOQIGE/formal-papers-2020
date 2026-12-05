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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Surprise Maximization: Objectives, Bellman Equation, and Policy Definitions

Core definitions and algebraic identities for Ali Eshragh,
*Surprise Maximization: A Dynamic Programming Approach* (`arXiv:2012.14933`),
formulated on `Convexity.StdSimplex ℝ (Fin m)`.

## Main declarations

- `Papers.arxiv_2012_14933.tailSum`: Remaining probability mass `∑_{i ≥ j} p_i`.
- `Papers.arxiv_2012_14933.surpriseObjSM1`: Objective `S_m(p)` of model `SM1`.
- `Papers.arxiv_2012_14933.surpriseObjSM2`: Reduced objective `\widetilde{S_m}(p)` of `SM2`.
- `Papers.arxiv_2012_14933.surpriseObjSM1_eq_surpriseObjSM2_add`: Simplex identity
  `S_m(p) = \widetilde{S_m}(p) + \log m - 1`.
- `Papers.arxiv_2012_14933.gammaSeq`: Backward recurrence sequence `\gamma_j` with `\gamma_m = 0`
  and `\gamma_{j-1} = \gamma_j + e^{-\gamma_j}`.
- `Papers.arxiv_2012_14933.bellmanStageCost`, `Papers.arxiv_2012_14933.bellmanValue`:
  Dynamic programming Bellman optimality equation `V_j(r)`.
- `Papers.arxiv_2012_14933.optStagePolicy`: Candidate optimal stage policy
  `p_j^*(r) = r e^{-\gamma_j}`.
- `Papers.arxiv_2012_14933.closedFormValue`: Closed-form value `-\sum_{i=j}^{m-1} p_i^*(r)`.
- `Papers.arxiv_2012_14933.optAllocation`, `Papers.arxiv_2012_14933.optAllocationSimplex`:
  Recursive optimal allocation `p^* ∈ Convexity.StdSimplex ℝ (Fin m)`.

## Source correspondence

- `MaxSur_3.tex:32-48`: Models `SM1`, `SM2`, and the constant-shift equivalence `S_m` vs
  `\widetilde{S_m}`.
- `MaxSur_3.tex:58-63`: Bellman optimality equation `V_j(r)`.
- `MaxSur_3.tex:79-91`:
  Policy `p_j^*(r)`, recurrence `\gamma_j`, and value formula `V_j(r)`.
- `MaxSur_3.tex:105-113`: Recursive allocation `p_j^*` in the Corollary.

## Formalization Notes

- Models `SM1`, `SM2`, and `\eqref{EquBOE}` are stated with `\max` in the source TeX, whereas
  the convex stage cost `x \log x - x \log r` is minimized (not maximized) by `p_j^*(r)`;
  equivalently, `p^*` maximizes the negated surprise `-S_m` and `-\widetilde{S_m}`.
- In `\eqref{EquGam}` (`MaxSur_3.tex:84`), the recurrence `\gamma_{j-1} = \gamma_j + e^{-\gamma_j}`
  is indexed over `j = 1, \ldots, m - 1` rather than `j = 2, \ldots, m`.
-/

public section

namespace Papers.arxiv_2012_14933

open Finset Real

/-! ### Tail sums and objective functions `SM1` and `SM2` -/

/-- Remaining cumulative allocation `∑_{i ≥ j} p_i` from stage `j` through stage `m - 1`. -/
def tailSum (m : ℕ) (p : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin m ↦ j ≤ i), p i

lemma tailSum_def (m : ℕ) (p : Fin m → ℝ) (j : Fin m) :
    tailSum m p j = ∑ i ∈ univ.filter (fun i : Fin m ↦ j ≤ i), p i := by
  simp [tailSum]

@[simp]
lemma tailSum_zero (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ) :
    tailSum m p ⟨0, hm⟩ = ∑ i : Fin m, p i := by
  rw [tailSum_def]
  exact sum_subset (subset_univ _) (by simp [Fin.le_def])

@[simp]
lemma tailSum_last (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ) :
    tailSum m p ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = p ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
  rw [tailSum_def]
  have hfilter :
      univ.filter (fun i : Fin m ↦ (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) ≤ i) =
        {⟨m - 1, Nat.sub_lt hm zero_lt_one⟩} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.ext_iff]
    omega
  rw [hfilter, sum_singleton]

lemma tailSum_succ (m : ℕ) (p : Fin m → ℝ) (j : ℕ) (hj : j + 1 < m) :
    tailSum m p ⟨j, Nat.lt_of_succ_lt hj⟩ =
      p ⟨j, Nat.lt_of_succ_lt hj⟩ + tailSum m p ⟨j + 1, hj⟩ := by
  simp only [tailSum_def]
  have hdisj : Disjoint ({⟨j, Nat.lt_of_succ_lt hj⟩} : Finset (Fin m))
      (univ.filter (fun i : Fin m ↦ (⟨j + 1, hj⟩ : Fin m) ≤ i)) := by
    rw [disjoint_singleton_left]
    simp [Fin.le_def]
  have hunion :
      univ.filter (fun i : Fin m ↦ (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin m) ≤ i) =
        insert ⟨j, Nat.lt_of_succ_lt hj⟩
          (univ.filter (fun i : Fin m ↦ (⟨j + 1, hj⟩ : Fin m) ≤ i)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  rw [hunion, sum_insert (disjoint_singleton_left.mp hdisj)]

lemma tailSum_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (j : Fin m) :
    0 ≤ tailSum m p j :=
  sum_nonneg fun i _ ↦ hp i

lemma le_tailSum {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (j : Fin m) :
    p j ≤ tailSum m p j := by
  rw [tailSum_def]
  exact single_le_sum (fun i _ ↦ hp i) (mem_filter.mpr ⟨mem_univ j, le_rfl⟩)

/-- Objective function `S_m(p)` of model `SM1` (`MaxSur_3.tex:33`). -/
noncomputable def surpriseObjSM1 (m : ℕ) (p : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, p j * Real.log (p j / ((1 / (m : ℝ)) * tailSum m p j)) - ∑ j : Fin m, p j

lemma surpriseObjSM1_def (m : ℕ) (p : Fin m → ℝ) :
    surpriseObjSM1 m p =
      ∑ j : Fin m, p j * Real.log (p j / ((1 / (m : ℝ)) * tailSum m p j)) - ∑ j : Fin m, p j := by
  simp [surpriseObjSM1]

/-- Reduced objective function `\widetilde{S_m}(p)` of model `SM2` (`MaxSur_3.tex:45`). -/
noncomputable def surpriseObjSM2 (m : ℕ) (p : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, p j * (Real.log (p j) - Real.log (tailSum m p j))

lemma surpriseObjSM2_def (m : ℕ) (p : Fin m → ℝ) :
    surpriseObjSM2 m p = ∑ j : Fin m, p j * (Real.log (p j) - Real.log (tailSum m p j)) := by
  simp [surpriseObjSM2]

/-- On the standard probability simplex `Convexity.StdSimplex ℝ (Fin m)`, the objective `S_m`
differs from `\widetilde{S_m}` by the constant `log m - 1` (`MaxSur_3.tex:40`). -/
theorem surpriseObjSM1_eq_surpriseObjSM2_add (m : ℕ) (w : Convexity.StdSimplex ℝ (Fin m)) :
    surpriseObjSM1 m w.weights = surpriseObjSM2 m w.weights + Real.log m - 1 := by
  have hm_pos : 0 < m := by simpa using Fintype.card_pos_iff.mpr w.nonempty
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [surpriseObjSM1_def, surpriseObjSM2_def, w.total_of_fintype]
  have hterm : ∀ j : Fin m,
      w.weights j * Real.log (w.weights j / ((1 / (m : ℝ)) * tailSum m w.weights j)) =
        w.weights j * (Real.log (w.weights j) - Real.log (tailSum m w.weights j)) +
          w.weights j * Real.log m := by
    intro j
    rcases eq_or_lt_of_le (w.weights_nonneg j) with h0 | hpos
    · simp [← h0]
    · have htail_pos : 0 < tailSum m w.weights j :=
        lt_of_lt_of_le hpos (le_tailSum w.weights_nonneg j)
      have hdiv_pos : 0 < (1 / (m : ℝ)) * tailSum m w.weights j := by positivity
      rw [Real.log_div hpos.ne' hdiv_pos.ne', Real.log_mul (by positivity) htail_pos.ne',
        one_div, Real.log_inv]
      ring
  simp_rw [hterm, sum_add_distrib, ← sum_mul, w.total_of_fintype, one_mul]

/-- Minimizing `S_m` over `Convexity.StdSimplex ℝ (Fin m)` is equivalent to minimizing
`\widetilde{S_m}` over `Convexity.StdSimplex ℝ (Fin m)`. -/
theorem isMinOn_surpriseObjSM1_iff (m : ℕ) (wStar : Convexity.StdSimplex ℝ (Fin m)) :
    (∀ w : Convexity.StdSimplex ℝ (Fin m),
        surpriseObjSM1 m wStar.weights ≤ surpriseObjSM1 m w.weights) ↔
      (∀ w : Convexity.StdSimplex ℝ (Fin m),
        surpriseObjSM2 m wStar.weights ≤ surpriseObjSM2 m w.weights) := by
  constructor <;> intro h w
  · have hw := h w
    rw [surpriseObjSM1_eq_surpriseObjSM2_add, surpriseObjSM1_eq_surpriseObjSM2_add] at hw
    linarith
  · rw [surpriseObjSM1_eq_surpriseObjSM2_add, surpriseObjSM1_eq_surpriseObjSM2_add]
    linarith [h w]

/-- Maximizing the negated surprise `-S_m` over `Convexity.StdSimplex ℝ (Fin m)` is equivalent
to maximizing `-\widetilde{S_m}` over `Convexity.StdSimplex ℝ (Fin m)`. -/
theorem isMaxOn_neg_surpriseObjSM1_iff (m : ℕ) (wStar : Convexity.StdSimplex ℝ (Fin m)) :
    (∀ w : Convexity.StdSimplex ℝ (Fin m),
        -surpriseObjSM1 m w.weights ≤ -surpriseObjSM1 m wStar.weights) ↔
      (∀ w : Convexity.StdSimplex ℝ (Fin m),
        -surpriseObjSM2 m w.weights ≤ -surpriseObjSM2 m wStar.weights) := by
  simp only [neg_le_neg_iff]
  exact isMinOn_surpriseObjSM1_iff m wStar

/-! ### Backward recurrence sequence `\gamma_j` -/

/-- Auxiliary backward-indexed sequence `d \mapsto \gamma_{m - 1 - d}` starting from `\gamma_m = 0`
at `d = 0` and stepping via `\gamma_{j-1} = \gamma_j + e^{-\gamma_j}`. -/
private noncomputable def gammaAux : ℕ → ℝ
  | 0 => 0
  | d + 1 => gammaAux d + Real.exp (-gammaAux d)

private lemma gammaAux_nonneg : ∀ d : ℕ, 0 ≤ gammaAux d
  | 0 => le_rfl
  | d + 1 => add_nonneg (gammaAux_nonneg d) (Real.exp_nonneg _)

/-- The backward recurrence sequence `\gamma_j` ( in `MaxSur_3.tex:82-87`,
indexed by 0-based `j : Fin m` corresponding to 1-based stage `j + 1`, with `\gamma_m = 0` at
`j = m - 1` and `\gamma_{j-1} = \gamma_j + e^{-\gamma_j}`). -/
noncomputable def gammaSeq (m : ℕ) (j : Fin m) : ℝ :=
  gammaAux (m - 1 - j.val)

@[simp]
lemma gammaSeq_last (m : ℕ) (hm : 0 < m) :
    gammaSeq m ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = 0 := by
  simp [gammaSeq, gammaAux]

lemma gammaSeq_step (m : ℕ) (j : ℕ) (hj : j + 1 < m) :
    gammaSeq m ⟨j, Nat.lt_of_succ_lt hj⟩ =
      gammaSeq m ⟨j + 1, hj⟩ + Real.exp (-gammaSeq m ⟨j + 1, hj⟩) := by
  have hsub : m - 1 - j = (m - 1 - (j + 1)) + 1 := by omega
  simp [gammaSeq, hsub, gammaAux]

lemma gammaSeq_nonneg (m : ℕ) (j : Fin m) : 0 ≤ gammaSeq m j :=
  gammaAux_nonneg _

lemma gammaSeq_penultimate (m : ℕ) (hm : 2 ≤ m) :
    gammaSeq m ⟨m - 2, by omega⟩ = 1 := by
  have hj : (m - 2) + 1 < m := by omega
  have hstep := gammaSeq_step m (m - 2) hj
  have hidx : (⟨(m - 2) + 1, hj⟩ : Fin m) = ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
    ext; simp; omega
  rw [hidx, gammaSeq_last m (by omega)] at hstep
  simpa using hstep

lemma gammaSeq_anti (m : ℕ) {i j : Fin m} (hij : i ≤ j) :
    gammaSeq m j ≤ gammaSeq m i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [Fin.le_def] at hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : i + d < m := by omega
    have h2 : i + (d + 1) < m := hj
    have hstep := gammaSeq_step m (i + d) (by omega)
    have hexp : 0 ≤ Real.exp (-gammaSeq m ⟨i + d + 1, by omega⟩) := Real.exp_nonneg _
    have hle : gammaSeq m ⟨i + (d + 1), h2⟩ ≤ gammaSeq m ⟨i + d, h1⟩ := by
      have hidx : (⟨i + (d + 1), h2⟩ : Fin m) = ⟨i + d + 1, by omega⟩ := by ext; simp; omega
      rw [hidx]
      linarith
    exact le_trans hle (ih h1 (Nat.le_add_right i d))

lemma one_le_gammaSeq_of_lt_last (m : ℕ) (j : Fin m) (hj : j.val + 1 < m) :
    1 ≤ gammaSeq m j := by
  have hm : 2 ≤ m := by omega
  rw [← gammaSeq_penultimate m hm]
  exact gammaSeq_anti m (by simp [Fin.le_def]; omega)

/-- Telescoping identity `\sum_{i=k}^{m-1} e^{-\gamma_i} = \gamma_{k-1} - 1` (`MaxSur_3.tex:102`,
written in 0-based indices for `1 ≤ k < m`). -/
lemma sum_exp_neg_gammaSeq (m : ℕ) (k : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    ∑ i ∈ univ.filter (fun i : Fin m ↦ k ≤ i.val ∧ i.val + 1 < m),
        Real.exp (-gammaSeq m i) =
      gammaSeq m ⟨k - 1, by omega⟩ - 1 := by
  have haux : ∀ d : ℕ, ∀ (k : ℕ) (hk : 1 ≤ k) (hkm : k < m), m - 1 - k = d →
      ∑ i ∈ univ.filter (fun i : Fin m ↦ k ≤ i.val ∧ i.val + 1 < m),
          Real.exp (-gammaSeq m i) =
        gammaSeq m ⟨k - 1, by omega⟩ - 1 := by
    intro d
    induction d with
    | zero =>
      intro k hk hkm hd
      have hk_eq : k = m - 1 := by omega
      have hempty : univ.filter (fun i : Fin m ↦ k ≤ i.val ∧ i.val + 1 < m) = ∅ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      have hidx : (⟨k - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := by ext; simp; omega
      rw [hempty, sum_empty, hidx, gammaSeq_penultimate m (by omega), sub_self]
    | succ d ih =>
      intro k hk hkm hd
      have hk1 : k + 1 < m := by omega
      have hdisj : Disjoint ({⟨k, hkm⟩} : Finset (Fin m))
          (univ.filter (fun i : Fin m ↦ k + 1 ≤ i.val ∧ i.val + 1 < m)) := by
        rw [disjoint_singleton_left]
        simp
      have hunion :
          univ.filter (fun i : Fin m ↦ k ≤ i.val ∧ i.val + 1 < m) =
            insert ⟨k, hkm⟩
              (univ.filter (fun i : Fin m ↦ k + 1 ≤ i.val ∧ i.val + 1 < m)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [hunion, sum_insert (disjoint_singleton_left.mp hdisj),
        ih (k + 1) (by omega) hk1 (by omega)]
      have hidx1 : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k, hkm⟩ := Fin.ext (by dsimp)
      have hstep := gammaSeq_step m (k - 1) (by omega)
      have hidx : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, hkm⟩ := Fin.ext (by dsimp; omega)
      have hidx0 : (⟨k - 1, Nat.lt_of_succ_lt (by omega : k - 1 + 1 < m)⟩ : Fin m) =
          ⟨k - 1, by omega⟩ := rfl
      rw [hidx, hidx0] at hstep
      rw [hidx1]
      linarith
  exact haux (m - 1 - k) k hk hkm rfl

/-! ### Bellman value function, stage policy, and closed-form allocation -/

/-- One-stage dynamic programming cost `x \log x - x \log r + V_{j+1}(r - x)`
(`MaxSur_3.tex:60`, ). -/
noncomputable def bellmanStageCost (r x Vnext : ℝ) : ℝ :=
  x * Real.log x - x * Real.log r + Vnext

lemma bellmanStageCost_def (r x Vnext : ℝ) :
    bellmanStageCost r x Vnext = x * Real.log x - x * Real.log r + Vnext := by
  simp [bellmanStageCost]

/-- Auxiliary backward recursion for the Bellman value function `V_j(r)`. -/
private noncomputable def bellmanValueAux (m : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | d + 1, r =>
    sInf ((fun x ↦ bellmanStageCost r x (bellmanValueAux m d (r - x))) '' Set.Icc 0 r)

/-- Bellman value function `V_j(r)` ( in `MaxSur_3.tex:58-63`, with `\min`
over `x \in [0, r]` and terminal condition `V_m(r) = 0` at 0-based `j = m - 1`). -/
noncomputable def bellmanValue (m : ℕ) (j : Fin m) (r : ℝ) : ℝ :=
  bellmanValueAux m (m - 1 - j.val) r

@[simp]
lemma bellmanValue_last (m : ℕ) (hm : 0 < m) (r : ℝ) :
    bellmanValue m ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ r = 0 := by
  simp [bellmanValue, bellmanValueAux]

lemma bellmanValue_step (m : ℕ) (j : ℕ) (hj : j + 1 < m) (r : ℝ) :
    bellmanValue m ⟨j, Nat.lt_of_succ_lt hj⟩ r =
      sInf ((fun x ↦ bellmanStageCost r x (bellmanValue m ⟨j + 1, hj⟩ (r - x))) ''
        Set.Icc 0 r) := by
  have hsub : m - 1 - j = (m - 1 - (j + 1)) + 1 := by omega
  simp [bellmanValue, hsub, bellmanValueAux]

/-- Optimal stage investment policy `p_j^*(r) = r e^{-\gamma_j}` (`MaxSur_3.tex:79`,
). -/
noncomputable def optStagePolicy (m : ℕ) (j : Fin m) (r : ℝ) : ℝ :=
  r * Real.exp (-gammaSeq m j)

lemma optStagePolicy_def (m : ℕ) (j : Fin m) (r : ℝ) :
    optStagePolicy m j r = r * Real.exp (-gammaSeq m j) := by
  simp [optStagePolicy]

/-- Closed-form Bellman value `-\sum_{i=j}^{m-1} p_i^*(r)` (`MaxSur_3.tex:90`,
). -/
noncomputable def closedFormValue (m : ℕ) (j : Fin m) (r : ℝ) : ℝ :=
  -∑ i ∈ univ.filter (fun i : Fin m ↦ j ≤ i ∧ i.val + 1 < m), optStagePolicy m i r

lemma closedFormValue_def (m : ℕ) (j : Fin m) (r : ℝ) :
    closedFormValue m j r =
      -∑ i ∈ univ.filter (fun i : Fin m ↦ j ≤ i ∧ i.val + 1 < m), optStagePolicy m i r := by
  simp [closedFormValue]

/-- Auxiliary remaining budget `r_j = \prod_{i < j} (1 - e^{-\gamma_i})` before stage `j`. -/
private noncomputable def optRemainingAux (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
    if hj : j < m then
      optRemainingAux m j * (1 - Real.exp (-gammaSeq m ⟨j, hj⟩))
    else 0

private lemma optRemainingAux_eq_prod (m : ℕ) (j : ℕ) (hj : j ≤ m) :
    optRemainingAux m j =
      ∏ i ∈ univ.filter (fun i : Fin m ↦ i.val < j), (1 - Real.exp (-gammaSeq m i)) := by
  induction j with
  | zero => simp [optRemainingAux]
  | succ j ih =>
    have hj_lt : j < m := by omega
    have hunion :
        univ.filter (fun i : Fin m ↦ i.val < j + 1) =
          insert ⟨j, hj_lt⟩ (univ.filter (fun i : Fin m ↦ i.val < j)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨j, hj_lt⟩ : Fin m) ∉ univ.filter (fun i : Fin m ↦ i.val < j) := by
      simp
    rw [optRemainingAux]
    split_ifs
    rw [hunion, prod_insert hnotmem, ih (by omega), mul_comm]

/-- Optimal allocation `p_j^*` at stage `j` starting from initial budget `1`
(`MaxSur_3.tex:105-113`, Corollary). -/
noncomputable def optAllocation (m : ℕ) (j : ℕ) : ℝ :=
  if hj : j < m then optStagePolicy m ⟨j, hj⟩ (optRemainingAux m j) else 0

lemma optAllocation_zero (m : ℕ) (hm : 0 < m) :
    optAllocation m 0 = optStagePolicy m ⟨0, hm⟩ 1 := by
  simp [optAllocation, optRemainingAux, hm]

/-- Closed-form product expression for the remaining budget `1 - \sum_{i < j} p_i^*` before
stage `j`. -/
lemma one_sub_sum_optAllocation (m : ℕ) (j : ℕ) (hj : j ≤ m) :
    1 - ∑ i ∈ range j, optAllocation m i =
      ∏ i ∈ univ.filter (fun i : Fin m ↦ i.val < j), (1 - Real.exp (-gammaSeq m i)) := by
  rw [← optRemainingAux_eq_prod m j hj]
  induction j with
  | zero => simp [optRemainingAux]
  | succ j ih =>
    have hj_lt : j < m := by omega
    rw [sum_range_succ, optRemainingAux, optAllocation]
    split_ifs
    rw [← ih (by omega), optStagePolicy_def]
    ring

lemma optAllocation_succ (m : ℕ) (j : ℕ) (hj : j + 1 < m) :
    optAllocation m (j + 1) =
      optStagePolicy m ⟨j + 1, hj⟩ (1 - ∑ i ∈ range (j + 1), optAllocation m i) := by
  rw [one_sub_sum_optAllocation m (j + 1) (le_of_lt hj),
    ← optRemainingAux_eq_prod m (j + 1) (le_of_lt hj)]
  simp [optAllocation, hj]

lemma optAllocation_nonneg (m : ℕ) (j : ℕ) : 0 ≤ optAllocation m j := by
  rcases lt_or_ge j m with hj | hj
  · simp only [optAllocation, hj, ↓reduceDIte, optStagePolicy_def,
      optRemainingAux_eq_prod m j (le_of_lt hj)]
    refine mul_nonneg (prod_nonneg fun i _ ↦ ?_) (Real.exp_nonneg _)
    have hγ : 0 ≤ gammaSeq m i := gammaSeq_nonneg m i
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hγ)]
  · simp [optAllocation, Nat.not_lt_of_ge hj]

lemma sum_optAllocation_eq_one (m : ℕ) (hm : 0 < m) :
    ∑ j : Fin m, optAllocation m j.val = 1 := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_eq_sum_range, sum_range_succ]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [range_zero, sum_empty, zero_add, optAllocation_zero _ hm, optStagePolicy_def]
      have hlast : (⟨0, hm⟩ : Fin 1) = ⟨1 - 1, Nat.sub_lt hm zero_lt_one⟩ := rfl
      rw [hlast, gammaSeq_last 1 hm]
      simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [optAllocation_succ (k + 2) k (by omega), optStagePolicy_def]
      have hlast : (⟨k + 1, by omega⟩ : Fin (k + 2)) =
          ⟨(k + 2) - 1, Nat.sub_lt hm zero_lt_one⟩ := by
        ext; simp
      rw [hlast, gammaSeq_last (k + 2) hm]
      simp

/-- The optimal allocation `p^*` bundled as an element of `Convexity.StdSimplex ℝ (Fin m)`. -/
noncomputable def optAllocationSimplex (m : ℕ) (hm : 0 < m) : Convexity.StdSimplex ℝ (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm (fun j : Fin m ↦ optAllocation m j.val)
  nonneg j := optAllocation_nonneg m j.val
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using sum_optAllocation_eq_one m hm

@[simp]
lemma optAllocationSimplex_apply (m : ℕ) (hm : 0 < m) (j : Fin m) :
    (optAllocationSimplex m hm).weights j = optAllocation m j.val := by
  simp [optAllocationSimplex]

end Papers.arxiv_2012_14933
