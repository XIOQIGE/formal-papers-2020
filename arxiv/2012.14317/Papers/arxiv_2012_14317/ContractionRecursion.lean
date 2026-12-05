module

/- Source paper attribution (adapted work):
   Title: Local-to-Global Contraction in Simplicial Complexes
   Authors: Heng Guo and Giorgos Mousa
   Source: https://arxiv.org/abs/2012.14317 (arXiv:2012.14317v1, 28 Dec 2020)
   Copyright © 2020 Heng Guo and Giorgos Mousa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint,
   provided as-is without warranties (see Section 5 of CC BY 4.0) and without endorsement. -/

public import Papers.arxiv_2012_14317.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Contraction Recurrence and Comparison with the Alev–Lau Eigenvalue Bound

Formalizes the scalar variance-contraction recurrence `v_k` of Guo and Mousa
(`arXiv:2012.14317v1`), its explicit closed-form product-sum solution via the auxiliary sequence
`x_k = v_k / (v_k - 1)`, the comparison against the Alev–Lau spectral-profile bound for
admissible spectral profiles, and the inductive bound along Oppenheim's trickling-down profile.

## Main declarations

* `Papers.arxiv_2012_14317.contractionRecurrence`,
  `Papers.arxiv_2012_14317.spectralContractionSeq`: general scalar contraction recurrence `v_k`
  and its specialization to `s_k = 2 / (1 + a_k)`.
* `Papers.arxiv_2012_14317.spectralProdTerm`,
  `Papers.arxiv_2012_14317.spectralAuxSeq`,
  `Papers.arxiv_2012_14317.spectralContractionSeq_eq_div`,
  `Papers.arxiv_2012_14317.spectralContractionSeq_eq_one_add_inv`: closed-form solution for
  `x_k = v_k / (v_k - 1)` and `v_k`.
* `Papers.arxiv_2012_14317.ourEigenvalueBound`,
  `Papers.arxiv_2012_14317.alevLauEigenvalueBound`,
  `Papers.arxiv_2012_14317.IsAdmissibleSpectralProfile`,
  `Papers.arxiv_2012_14317.alevLauEigenvalueBound_le_ourEigenvalueBound`: comparison between
  `1 / v_{k-2}` and the Alev–Lau eigenvalue bound for admissible spectral profiles.
* `Papers.arxiv_2012_14317.tricklingDownProfile`,
  `Papers.arxiv_2012_14317.inv_spectralContractionSeq_tricklingDown_le`: inductive bound on
  `1 / v_{k-2}` under Oppenheim's trickling-down spectral profile.

## Source correspondence

* `local_contraction_simplicial.tex` (Section 3 & Section 3.1):
  - `eqn:recursion`, `eqn:recurrence`, `eqn:v_k`, `eqn:our-bound`, `eqn:AL-bound`,
    `lem:spectral-profile-property`, `prop:comparison`, and `cor:trickling-down-profile`.
-/

@[expose] public section

open Finset Real
open scoped BigOperators

namespace Papers.arxiv_2012_14317

noncomputable section

/-! ### 1. General scalar contraction recurrence and spectral specialization -/

/-- Recursive variance contraction factor `v_k` defined from step factors `s : ℕ → ℝ` by
`v_0 = s_0` and `v_{k+1} = s_{k+1} - (s_{k+1} - 1) / v_k`. -/
def contractionRecurrence (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => s 0
  | k + 1 => s (k + 1) - (s (k + 1) - 1) / contractionRecurrence s k

/-- Base case of `contractionRecurrence` at index `0`. -/
@[simp]
theorem contractionRecurrence_zero (s : ℕ → ℝ) : contractionRecurrence s 0 = s 0 := rfl

/-- Recursive step of `contractionRecurrence` at index `k + 1`. -/
theorem contractionRecurrence_succ (s : ℕ → ℝ) (k : ℕ) :
    contractionRecurrence s (k + 1) =
      s (k + 1) - (s (k + 1) - 1) / contractionRecurrence s k := rfl

/-- If `1 ≤ s i` for all `i ≤ k`, then `1 ≤ contractionRecurrence s k`. -/
theorem one_le_contractionRecurrence {s : ℕ → ℝ} {k : ℕ} (hs : ∀ i ≤ k, 1 ≤ s i) :
    1 ≤ contractionRecurrence s k := by
  induction k with
  | zero => exact hs 0 le_rfl
  | succ k ih =>
    have hv : 1 ≤ contractionRecurrence s k := ih fun i hi ↦ hs i (Nat.le_succ_of_le hi)
    have hs1 : 1 ≤ s (k + 1) := hs (k + 1) le_rfl
    have hdiv : (s (k + 1) - 1) / contractionRecurrence s k ≤ s (k + 1) - 1 :=
      div_le_self (by linarith) hv
    rw [contractionRecurrence_succ]
    linarith

/-- If `1 ≤ s i` for all `i ≤ k`, then `0 < contractionRecurrence s k`. -/
theorem contractionRecurrence_pos {s : ℕ → ℝ} {k : ℕ} (hs : ∀ i ≤ k, 1 ≤ s i) :
    0 < contractionRecurrence s k :=
  zero_lt_one.trans_le (one_le_contractionRecurrence hs)

/-- If `1 < s i` for all `i ≤ k`, then `1 < contractionRecurrence s k`. -/
theorem one_lt_contractionRecurrence {s : ℕ → ℝ} {k : ℕ} (hs : ∀ i ≤ k, 1 < s i) :
    1 < contractionRecurrence s k := by
  induction k with
  | zero => exact hs 0 le_rfl
  | succ k ih =>
    have hv : 1 < contractionRecurrence s k := ih fun i hi ↦ hs i (Nat.le_succ_of_le hi)
    have hs1 : 1 < s (k + 1) := hs (k + 1) le_rfl
    have hdiv : (s (k + 1) - 1) / contractionRecurrence s k < s (k + 1) - 1 :=
      div_lt_self (by linarith) hv
    rw [contractionRecurrence_succ]
    linarith

/-- Contraction recurrence specialized to the local-spectral step ratios `s_i = 2 / (1 + a_i)`. -/
def spectralContractionSeq (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  contractionRecurrence (fun i ↦ 2 / (1 + a i)) k

/-- Unapplied definitional equation for `spectralContractionSeq`. -/
theorem spectralContractionSeq_def (a : ℕ → ℝ) :
    spectralContractionSeq a = fun k ↦ contractionRecurrence (fun i ↦ 2 / (1 + a i)) k := rfl

/-- Base case of `spectralContractionSeq` at index `0`. -/
@[simp]
theorem spectralContractionSeq_zero (a : ℕ → ℝ) :
    spectralContractionSeq a 0 = 2 / (1 + a 0) := rfl

/-- Recursive step of `spectralContractionSeq` at index `k + 1`. -/
theorem spectralContractionSeq_succ (a : ℕ → ℝ) (k : ℕ) :
    spectralContractionSeq a (k + 1) =
      2 / (1 + a (k + 1)) - (2 / (1 + a (k + 1)) - 1) / spectralContractionSeq a k := rfl

/-- If `-1 < a i` and `a i ≤ 1` for all `i ≤ k`, then `1 ≤ spectralContractionSeq a k`. -/
theorem one_le_spectralContractionSeq {a : ℕ → ℝ} {k : ℕ}
    (ha_gt : ∀ i ≤ k, -1 < a i) (ha_le : ∀ i ≤ k, a i ≤ 1) :
    1 ≤ spectralContractionSeq a k := by
  rw [spectralContractionSeq_def]
  refine one_le_contractionRecurrence fun i hi ↦ ?_
  exact (one_le_div (by linarith [ha_gt i hi])).mpr (by linarith [ha_le i hi])

/-- If `-1 < a i` and `a i < 1` for all `i ≤ k`, then `1 < spectralContractionSeq a k`. -/
theorem one_lt_spectralContractionSeq {a : ℕ → ℝ} {k : ℕ}
    (ha_gt : ∀ i ≤ k, -1 < a i) (ha_lt : ∀ i ≤ k, a i < 1) :
    1 < spectralContractionSeq a k := by
  rw [spectralContractionSeq_def]
  refine one_lt_contractionRecurrence fun i hi ↦ ?_
  exact (one_lt_div (by linarith [ha_gt i hi])).mpr (by linarith [ha_lt i hi])

/-! ### 2. Explicit closed-form solution of the contraction recurrence -/

/-- Partial product `S_i^k = ∏_{j=i}^k (1 + a_j) / (1 - a_j)` appearing in the closed form. -/
def spectralProdTerm (a : ℕ → ℝ) (i k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc i k, (1 + a j) / (1 - a j)

private theorem spectralProdTerm_self (a : ℕ → ℝ) (k : ℕ) :
    spectralProdTerm a k k = (1 + a k) / (1 - a k) := by
  simp [spectralProdTerm]

private theorem spectralProdTerm_succ_right {a : ℕ → ℝ} {i k : ℕ} (hik : i ≤ k) :
    spectralProdTerm a i (k + 1) =
      ((1 + a (k + 1)) / (1 - a (k + 1))) * spectralProdTerm a i k := by
  have hIcc : Finset.Icc i (k + 1) = insert (k + 1) (Finset.Icc i k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  simp only [spectralProdTerm, hIcc, Finset.prod_insert (by simp : k + 1 ∉ Finset.Icc i k)]

private theorem spectralProdTerm_pos {a : ℕ → ℝ} {i k : ℕ}
    (ha_gt : ∀ j ≤ k, -1 < a j) (ha_lt : ∀ j ≤ k, a j < 1) :
    0 < spectralProdTerm a i k := by
  refine Finset.prod_pos fun j hj ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  exact div_pos (by linarith [ha_gt j hjk]) (by linarith [ha_lt j hjk])

/-- Transformed auxiliary sequence `x_k = ∑_{i=0}^k S_i^k + 1` satisfying
`x_k = ((1 + a_k) / (1 - a_k)) * x_{k-1} + 1`. -/
def spectralAuxSeq (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (k + 1), spectralProdTerm a i k) + 1

/-- Base case of `spectralAuxSeq` at index `0`. -/
theorem spectralAuxSeq_zero (a : ℕ → ℝ) :
    spectralAuxSeq a 0 = 1 + (1 + a 0) / (1 - a 0) := by
  simp [spectralAuxSeq, spectralProdTerm_self, add_comm]

/-- Linear first-order recurrence satisfied by `spectralAuxSeq`. -/
theorem spectralAuxSeq_succ (a : ℕ → ℝ) (k : ℕ) :
    spectralAuxSeq a (k + 1) =
      ((1 + a (k + 1)) / (1 - a (k + 1))) * spectralAuxSeq a k + 1 := by
  unfold spectralAuxSeq
  rw [Finset.sum_range_succ, spectralProdTerm_self]
  have hsum :
      ∑ i ∈ Finset.range (k + 1), spectralProdTerm a i (k + 1) =
        ((1 + a (k + 1)) / (1 - a (k + 1))) *
          ∑ i ∈ Finset.range (k + 1), spectralProdTerm a i k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦
      spectralProdTerm_succ_right (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [hsum]
  ring

/-- Strictly greater than `1` bound for `spectralAuxSeq` when `-1 < a i < 1` for all `i ≤ k`. -/
theorem spectralAuxSeq_gt_one {a : ℕ → ℝ} {k : ℕ}
    (ha_gt : ∀ i ≤ k, -1 < a i) (ha_lt : ∀ i ≤ k, a i < 1) :
    1 < spectralAuxSeq a k := by
  have hsum_pos : 0 < ∑ i ∈ Finset.range (k + 1), spectralProdTerm a i k :=
    Finset.sum_pos (fun i _ ↦ spectralProdTerm_pos ha_gt ha_lt) ⟨0, by simp⟩
  unfold spectralAuxSeq
  linarith

/-- Closed-form ratio `v_k = x_k / (x_k - 1)` expressing `spectralContractionSeq` via
`spectralAuxSeq`. -/
theorem spectralContractionSeq_eq_div {a : ℕ → ℝ} {k : ℕ}
    (ha_gt : ∀ i ≤ k, -1 < a i) (ha_lt : ∀ i ≤ k, a i < 1) :
    spectralContractionSeq a k = spectralAuxSeq a k / (spectralAuxSeq a k - 1) := by
  induction k with
  | zero =>
    have h1 : 1 + a 0 ≠ 0 := by linarith [ha_gt 0 le_rfl]
    have h2 : 1 - a 0 ≠ 0 := by linarith [ha_lt 0 le_rfl]
    rw [spectralContractionSeq_zero, spectralAuxSeq_zero]
    have hnum : 1 + (1 + a 0) / (1 - a 0) = 2 / (1 - a 0) := by field_simp [h2]; ring
    have hden : 2 / (1 - a 0) - 1 = (1 + a 0) / (1 - a 0) := by field_simp [h2]; ring
    rw [hnum, hden]
    field_simp [h1, h2]
  | succ k ih =>
    have ha_gt' : ∀ i ≤ k, -1 < a i := fun i hi ↦ ha_gt i (Nat.le_succ_of_le hi)
    have ha_lt' : ∀ i ≤ k, a i < 1 := fun i hi ↦ ha_lt i (Nat.le_succ_of_le hi)
    have hx_gt : 1 < spectralAuxSeq a k := spectralAuxSeq_gt_one ha_gt' ha_lt'
    have hx_ne : spectralAuxSeq a k ≠ 0 := by linarith
    have hx1_ne : spectralAuxSeq a k - 1 ≠ 0 := by linarith
    have h1 : 1 + a (k + 1) ≠ 0 := by linarith [ha_gt (k + 1) le_rfl]
    have h2 : 1 - a (k + 1) ≠ 0 := by linarith [ha_lt (k + 1) le_rfl]
    rw [spectralContractionSeq_succ, ih ha_gt' ha_lt', spectralAuxSeq_succ]
    field_simp [h1, h2, hx_ne, hx1_ne]
    ring

/-- Explicit closed form `v_k = 1 + 1 / ∑_{i=0}^k S_i^k`. -/
theorem spectralContractionSeq_eq_one_add_inv {a : ℕ → ℝ} {k : ℕ}
    (ha_gt : ∀ i ≤ k, -1 < a i) (ha_lt : ∀ i ≤ k, a i < 1) :
    spectralContractionSeq a k =
      1 + 1 / (∑ i ∈ Finset.range (k + 1), spectralProdTerm a i k) := by
  have hx_gt : 1 < spectralAuxSeq a k := spectralAuxSeq_gt_one ha_gt ha_lt
  have hsum_ne : (∑ i ∈ Finset.range (k + 1), spectralProdTerm a i k) ≠ 0 := by
    unfold spectralAuxSeq at hx_gt
    linarith
  rw [spectralContractionSeq_eq_div ha_gt ha_lt]
  unfold spectralAuxSeq
  field_simp [hsum_ne]
  ring

/-! ### 3. Comparison with the Alev–Lau eigenvalue bound -/

/-- Second-largest eigenvalue upper bound `γ_k = 1 / v_{k-2}` yielded by the variance-contraction
recurrence. -/
def ourEigenvalueBound (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 / spectralContractionSeq a (k - 2)

/-- Closed-form expression `γ_k = 1 - 1 / (∑_{i=0}^{k-2} S_i^{k-2} + 1)` for `k ≥ 2`. -/
theorem ourEigenvalueBound_eq {a : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (ha_gt : ∀ i ≤ k - 2, -1 < a i) (ha_lt : ∀ i ≤ k - 2, a i < 1) :
    ourEigenvalueBound a k =
      1 - 1 / ((∑ i ∈ Finset.range (k - 1), spectralProdTerm a i (k - 2)) + 1) := by
  have hk_idx : k - 2 + 1 = k - 1 := by omega
  have hx_gt : 1 < spectralAuxSeq a (k - 2) := spectralAuxSeq_gt_one ha_gt ha_lt
  have hx_ne : spectralAuxSeq a (k - 2) ≠ 0 := by linarith
  have hx1_ne : spectralAuxSeq a (k - 2) - 1 ≠ 0 := by linarith
  unfold ourEigenvalueBound
  rw [spectralContractionSeq_eq_div ha_gt ha_lt]
  have hrew : 1 / (spectralAuxSeq a (k - 2) / (spectralAuxSeq a (k - 2) - 1)) =
      1 - 1 / spectralAuxSeq a (k - 2) := by
    field_simp [hx_ne, hx1_ne]
  rw [hrew]
  unfold spectralAuxSeq
  rw [hk_idx]

/-- Second-largest eigenvalue upper bound `γ_{k,AL} = 1 - (1 / k) * ∏_{i=0}^{k-2} (1 - a_i)` of
Alev and Lau. -/
def alevLauEigenvalueBound (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - (1 / (k : ℝ)) * ∏ i ∈ Finset.range (k - 1), (1 - a i)

/-- Admissibility of a spectral profile `(a_0, …, a_{d-2})`: connectivity `a_i < 1` at every level
and consistency `a_{i-1} ≤ a_i / (1 - a_i)` with Oppenheim's trickling-down bound. -/
def IsAdmissibleSpectralProfile (a : ℕ → ℝ) (d : ℕ) : Prop :=
  (∀ i, i + 2 ≤ d → a i < 1) ∧ (∀ i, 1 ≤ i → i + 2 ≤ d → a (i - 1) ≤ a i / (1 - a i))

/-- Definitional equation for `IsAdmissibleSpectralProfile`. -/
theorem isAdmissibleSpectralProfile_def (a : ℕ → ℝ) (d : ℕ) :
    IsAdmissibleSpectralProfile a d =
      ((∀ i, i + 2 ≤ d → a i < 1) ∧ (∀ i, 1 ≤ i → i + 2 ≤ d → a (i - 1) ≤ a i / (1 - a i))) :=
  rfl

/-- Logical equivalence unfolding `IsAdmissibleSpectralProfile`. -/
@[simp, grind =]
theorem isAdmissibleSpectralProfile_iff {a : ℕ → ℝ} {d : ℕ} :
    IsAdmissibleSpectralProfile a d ↔
      (∀ i, i + 2 ≤ d → a i < 1) ∧ (∀ i, 1 ≤ i → i + 2 ≤ d → a (i - 1) ≤ a i / (1 - a i)) :=
  Iff.rfl

private theorem admissible_step_nonneg {a : ℕ → ℝ} {d j : ℕ}
    (hadm : IsAdmissibleSpectralProfile a d) (hj1 : 1 ≤ j) (hj2 : j + 2 ≤ d) :
    0 ≤ a j + a (j - 1) * a j - a (j - 1) := by
  have hj_lt : a j < 1 := hadm.1 j hj2
  have hmul : a (j - 1) * (1 - a j) ≤ a j := (le_div_iff₀ (by linarith)).mp (hadm.2 j hj1 hj2)
  linarith

/-- Key inequality `1 ≤ a_k (k + 1) + ∏_{i=0}^k (1 - a_i)` for admissible spectral profiles. -/
theorem admissible_spectralProfile_ineq {a : ℕ → ℝ} {d : ℕ}
    (hadm : IsAdmissibleSpectralProfile a d) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ d) :
    1 ≤ a k * ((k + 1 : ℕ) : ℝ) + ∏ i ∈ Finset.range (k + 1), (1 - a i) := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    have hstep : 0 ≤ a 1 + a 0 * a 1 - a 0 := admissible_step_nonneg hadm le_rfl hk2
    have hprod : ∏ i ∈ Finset.range 2, (1 - a i) = (1 - a 0) * (1 - a 1) := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]
    rw [show (1 + 1 : ℕ) = 2 by rfl, hprod]
    push_cast
    linarith
  | succ k hk1 ih =>
    have hih : 1 - a k * ((k + 1 : ℕ) : ℝ) ≤ ∏ i ∈ Finset.range (k + 1), (1 - a i) := by
      linarith [ih (by omega)]
    have hprod_ge :
        (1 - a k * ((k + 1 : ℕ) : ℝ)) * (1 - a (k + 1)) ≤
          ∏ i ∈ Finset.range (k + 2), (1 - a i) := by
      rw [Finset.prod_range_succ]
      exact mul_le_mul_of_nonneg_right hih (by linarith [hadm.1 (k + 1) hk2])
    have hstep : 0 ≤ a (k + 1) + a k * a (k + 1) - a k := by
      simpa using admissible_step_nonneg hadm (by omega) hk2
    have hmul_nonneg : 0 ≤ ((k : ℝ) + 1) * (a (k + 1) + a k * a (k + 1) - a k) :=
      mul_nonneg (by positivity) hstep
    push_cast at hprod_ge ⊢
    linarith

/-- Lower bound `(k + 2) / ∏_{i=0}^k (1 - a_i) ≤ x_k` for admissible spectral profiles. -/
theorem spectralAuxSeq_ge_div_prod {a : ℕ → ℝ} {d : ℕ}
    (hadm : IsAdmissibleSpectralProfile a d) (ha_gt : ∀ i, i + 2 ≤ d → -1 < a i)
    {k : ℕ} (hk : k + 2 ≤ d) :
    ((k + 2 : ℕ) : ℝ) / (∏ i ∈ Finset.range (k + 1), (1 - a i)) ≤ spectralAuxSeq a k := by
  induction k with
  | zero =>
    have hne : 1 - a 0 ≠ 0 := by linarith [hadm.1 0 hk]
    rw [spectralAuxSeq_zero, Finset.prod_range_one]
    norm_num
    field_simp [hne]
    exact (by ring : (1 - a 0 + (1 + a 0)) / (1 - a 0) = 2 / (1 - a 0)).ge
  | succ k ih =>
    have hih := ih (by omega)
    have hPk_pos : 0 < ∏ i ∈ Finset.range (k + 1), (1 - a i) := by
      refine Finset.prod_pos fun i hi ↦ ?_
      have hi_le : i + 2 ≤ d := by have := Finset.mem_range.mp hi; omega
      linarith [hadm.1 i hi_le]
    have hnext_gt : -1 < a (k + 1) := ha_gt (k + 1) hk
    have hnext_lt : a (k + 1) < 1 := hadm.1 (k + 1) hk
    have hratio_nonneg : 0 ≤ (1 + a (k + 1)) / (1 - a (k + 1)) :=
      div_nonneg (by linarith) (by linarith)
    have hPsucc : ∏ i ∈ Finset.range (k + 2), (1 - a i) =
        (∏ i ∈ Finset.range (k + 1), (1 - a i)) * (1 - a (k + 1)) :=
      Finset.prod_range_succ _ _
    have hPsucc_pos : 0 < ∏ i ∈ Finset.range (k + 2), (1 - a i) := by
      rw [hPsucc]; exact mul_pos hPk_pos (by linarith)
    have hstep_ineq := admissible_spectralProfile_ineq hadm (by omega) hk
    have hnum_le :
        ((k + 1 + 2 : ℕ) : ℝ) ≤
          (1 + a (k + 1)) * ((k + 2 : ℕ) : ℝ) + ∏ i ∈ Finset.range (k + 2), (1 - a i) := by
      push_cast at hstep_ineq ⊢; linarith
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hPsucc_pos.le
    have hmul_ih :
        ((1 + a (k + 1)) / (1 - a (k + 1))) *
          (((k + 2 : ℕ) : ℝ) / (∏ i ∈ Finset.range (k + 1), (1 - a i))) + 1 ≤
          spectralAuxSeq a (k + 1) := by
      rw [spectralAuxSeq_succ]
      linarith [mul_le_mul_of_nonneg_left hih hratio_nonneg]
    have hPk_ne : (∏ i ∈ Finset.range (k + 1), (1 - a i)) ≠ 0 := hPk_pos.ne'
    have h1_ne : 1 - a (k + 1) ≠ 0 := by linarith
    have halg :
        ((1 + a (k + 1)) * ((k + 2 : ℕ) : ℝ) + ∏ i ∈ Finset.range (k + 2), (1 - a i)) /
          (∏ i ∈ Finset.range (k + 2), (1 - a i)) =
          ((1 + a (k + 1)) / (1 - a (k + 1))) *
            (((k + 2 : ℕ) : ℝ) / (∏ i ∈ Finset.range (k + 1), (1 - a i))) + 1 := by
      rw [hPsucc]
      field_simp [hPk_ne, h1_ne]
    linarith

/-- Comparison with the Alev–Lau bound: for any admissible spectral profile `(a_0, …, a_{d-2})`
with `-1 < a_i` and any `2 ≤ k ≤ d`, `γ_{k,AL} ≤ γ_k`. -/
theorem alevLauEigenvalueBound_le_ourEigenvalueBound {a : ℕ → ℝ} {d : ℕ}
    (hadm : IsAdmissibleSpectralProfile a d) (ha_gt : ∀ i, i + 2 ≤ d → -1 < a i)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ d) :
    alevLauEigenvalueBound a k ≤ ourEigenvalueBound a k := by
  have hm_succ : (k - 2) + 1 = k - 1 := by omega
  have hm_two : ((k - 2 + 2 : ℕ) : ℝ) = (k : ℝ) := congrArg Nat.cast (by omega)
  have ha_gt' : ∀ i ≤ k - 2, -1 < a i := fun i hi ↦ ha_gt i (by omega)
  have ha_lt' : ∀ i ≤ k - 2, a i < 1 := fun i hi ↦ hadm.1 i (by omega)
  have hx_ge :
      (k : ℝ) / (∏ i ∈ Finset.range (k - 1), (1 - a i)) ≤ spectralAuxSeq a (k - 2) := by
    have h := spectralAuxSeq_ge_div_prod hadm ha_gt (show (k - 2) + 2 ≤ d by omega)
    rwa [hm_succ, hm_two] at h
  have hP_pos : 0 < ∏ i ∈ Finset.range (k - 1), (1 - a i) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi_le : i + 2 ≤ d := by have := Finset.mem_range.mp hi; omega
    linarith [hadm.1 i hi_le]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_le := one_div_le_one_div_of_le (div_pos hk_pos hP_pos) hx_ge
  have hrecip_eq :
      1 / ((k : ℝ) / (∏ i ∈ Finset.range (k - 1), (1 - a i))) =
        (1 / (k : ℝ)) * (∏ i ∈ Finset.range (k - 1), (1 - a i)) := by
    field_simp [hP_pos.ne', hk_pos.ne']
  have hx_gt : 1 < spectralAuxSeq a (k - 2) := spectralAuxSeq_gt_one ha_gt' ha_lt'
  have hour_eq : ourEigenvalueBound a k = 1 - 1 / spectralAuxSeq a (k - 2) := by
    unfold ourEigenvalueBound
    rw [spectralContractionSeq_eq_div ha_gt' ha_lt']
    field_simp [show spectralAuxSeq a (k - 2) ≠ 0 by linarith,
      show spectralAuxSeq a (k - 2) - 1 ≠ 0 by linarith]
  unfold alevLauEigenvalueBound
  rw [hour_eq]
  linarith

/-! ### 4. Inductive bound along Oppenheim's trickling-down profile -/

/-- Upper spectral-profile sequence `γ / (1 - (d - 2 - i) γ)` obtained by iterating Oppenheim's
trickling-down theorem from level `d - 2` down to level `i`. -/
def tricklingDownProfile (γ : ℝ) (d i : ℕ) : ℝ :=
  γ / (1 - ((d - 2 - i : ℕ) : ℝ) * γ)

/-- Definitional equation for `tricklingDownProfile`. -/
theorem tricklingDownProfile_def (γ : ℝ) (d i : ℕ) :
    tricklingDownProfile γ d i = γ / (1 - ((d - 2 - i : ℕ) : ℝ) * γ) := rfl

private theorem tricklingDown_denom_pos {γ : ℝ} {d m : ℕ}
    (hγ_le : γ ≤ 1 / ((d - 1 : ℕ) : ℝ)) (hm : m < d - 1) :
    0 < 1 - (m : ℝ) * γ := by
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_mul : ((d - 1 : ℕ) : ℝ) * γ ≤ 1 := by
    have := (le_div_iff₀ hd1_pos).mp hγ_le
    linarith
  rcases le_or_gt 0 γ with hγ0 | hγ0
  · rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
    · norm_num
    · have hm_lt : (m : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hm
      have hstrict : (m : ℝ) * γ < ((d - 1 : ℕ) : ℝ) * γ := mul_lt_mul_of_pos_right hm_lt hγ_pos
      linarith
  · have hmul_nonpos : (m : ℝ) * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hγ0.le
    linarith

/-- For `-1 < γ ≤ 1 / (d - 1)` and `i + 2 ≤ d`, the trickling-down profile value lies in
`(-1, 1]`. -/
theorem tricklingDownProfile_bounds {γ : ℝ} {d i : ℕ}
    (hdim : 2 ≤ d) (hγ_gt : -1 < γ) (hγ_le : γ ≤ 1 / ((d - 1 : ℕ) : ℝ)) (hi : i + 2 ≤ d) :
    -1 < tricklingDownProfile γ d i ∧ tricklingDownProfile γ d i ≤ 1 := by
  set m : ℕ := d - 2 - i
  have hdenom : 0 < 1 - (m : ℝ) * γ := tricklingDown_denom_pos hγ_le (by omega)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_mul : ((d - 1 : ℕ) : ℝ) * γ ≤ 1 := by
    have := (le_div_iff₀ hd1_pos).mp hγ_le
    linarith
  refine ⟨?_, ?_⟩
  · rw [tricklingDownProfile, lt_div_iff₀ hdenom]
    rcases eq_or_ne m 0 with hm0 | hm0
    · simp only [hm0, Nat.cast_zero]; linarith
    · have hdenom' : 0 < 1 - ((m - 1 : ℕ) : ℝ) * γ := tricklingDown_denom_pos hγ_le (by omega)
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0)]
      rw [hm_cast] at hdenom'
      linarith
  · rw [tricklingDownProfile, div_le_iff₀ hdenom]
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rcases le_or_gt 0 γ with hγ0 | hγ0
    · have hmul := mul_le_mul_of_nonneg_right hm1_le hγ0
      push_cast at hmul; linarith
    · have hmul := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (m + 1)) hγ0.le
      push_cast at hmul; linarith

/-- Inductive eigenvalue bound `1 / v_{k-2} ≤ 1 - (1 / k) * ((1 - (d - 1) γ) / (1 - (d - k) γ))`
for any spectral profile dominated by the trickling-down profile with `-1 < γ ≤ 1 / (d - 1)`. -/
theorem inv_spectralContractionSeq_tricklingDown_le {a : ℕ → ℝ} {γ : ℝ} {d : ℕ}
    (hdim : 2 ≤ d) (hγ_gt : -1 < γ) (hγ_le : γ ≤ 1 / ((d - 1 : ℕ) : ℝ))
    (ha_gt : ∀ i, i + 2 ≤ d → -1 < a i)
    (ha_le : ∀ i, i + 2 ≤ d → a i ≤ tricklingDownProfile γ d i)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ d) :
    1 / spectralContractionSeq a (k - 2) ≤
      1 - (1 / (k : ℝ)) * ((1 - ((d - 1 : ℕ) : ℝ) * γ) / (1 - ((d - k : ℕ) : ℝ) * γ)) := by
  have ha_le_one : ∀ i, i + 2 ≤ d → a i ≤ 1 := fun i hi ↦
    (ha_le i hi).trans (tricklingDownProfile_bounds hdim hγ_gt hγ_le hi).2
  induction k, hk1 using Nat.le_induction with
  | base =>
    have h0_le : a 0 ≤ tricklingDownProfile γ d 0 := ha_le 0 hdim
    have hdenom : 0 < 1 - ((d - 2 : ℕ) : ℝ) * γ := tricklingDown_denom_pos hγ_le (by omega)
    have hdenom_ne : 1 - ((d - 2 : ℕ) : ℝ) * γ ≠ 0 := hdenom.ne'
    have h1_ne : 1 + a 0 ≠ 0 := by linarith [ha_gt 0 hdim]
    have hd_sub : ((d - 1 : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) + 1 := by
      have : d - 1 = (d - 2) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    simp only [Nat.sub_self, spectralContractionSeq_zero]
    rw [tricklingDownProfile, Nat.sub_zero] at h0_le
    have h1 : 1 / (2 / (1 + a 0)) = (1 + a 0) / 2 := by field_simp [h1_ne]
    have h2 :
        (1 + γ / (1 - ((d - 2 : ℕ) : ℝ) * γ)) / 2 =
          1 - (1 / (2 : ℝ)) * ((1 - ((d - 1 : ℕ) : ℝ) * γ) / (1 - ((d - 2 : ℕ) : ℝ) * γ)) := by
      have hdenom_ne' : 1 - γ * ((d - 2 : ℕ) : ℝ) ≠ 0 := by linarith
      rw [hd_sub]
      field_simp [hdenom_ne, hdenom_ne']
      ring
    push_cast
    linarith
  | succ k hk1 ih =>
    have hih := ih (by omega)
    have hidx_succ : k + 1 - 2 = (k - 2) + 1 := by omega
    have htd_idx : d - 2 - (k - 1) = d - (k + 1) := by omega
    have hk_sub_le : k - 1 + 2 ≤ d := by omega
    set r : ℕ := d - (k + 1)
    have hr_succ : d - k = r + 1 := by omega
    have hD1_pos : 0 < 1 - ((d - k : ℕ) : ℝ) * γ := tricklingDown_denom_pos hγ_le (by omega)
    have hD2_pos : 0 < 1 - (r : ℝ) * γ := tricklingDown_denom_pos hγ_le (by omega)
    have hD0_pos : 0 < 1 - ((r : ℝ) - 1) * γ := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp only [hr0, Nat.cast_zero]; linarith
      · have h := tricklingDown_denom_pos hγ_le (show r - 1 < d - 1 by omega)
        have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hr0)]
        rwa [hcast] at h
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_nonneg : 0 ≤ 1 - ((d - 1 : ℕ) : ℝ) * γ := by
      have := (le_div_iff₀ hd1_pos).mp hγ_le; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_k1_gt : -1 < a (k - 1) := ha_gt (k - 1) hk_sub_le
    have ha_k1_le : a (k - 1) ≤ γ / (1 - (r : ℝ) * γ) := by
      have h := ha_le (k - 1) hk_sub_le
      rwa [tricklingDownProfile, htd_idx] at h
    have ha_k1_le_one : a (k - 1) ≤ 1 := ha_le_one (k - 1) hk_sub_le
    set s : ℝ := 2 / (1 + a (k - 1))
    have h1_add_a_pos : 0 < 1 + a (k - 1) := by linarith
    have hs_ge_one : 1 ≤ s := (one_le_div h1_add_a_pos).mpr (by linarith)
    have hmul_td := (le_div_iff₀ hD2_pos).mp ha_k1_le
    have h1_add_a_le : 1 + a (k - 1) ≤ (1 - ((r : ℝ) - 1) * γ) / (1 - (r : ℝ) * γ) := by
      rw [le_div_iff₀ hD2_pos]; linarith
    have h1_sub_a_ge : (1 - ((d - k : ℕ) : ℝ) * γ) / (1 - (r : ℝ) * γ) ≤ 1 - a (k - 1) := by
      rw [div_le_iff₀ hD2_pos, hr_succ, Nat.cast_add, Nat.cast_one]; linarith
    have hs1_ge :
        (1 - ((d - k : ℕ) : ℝ) * γ) / (1 - ((r : ℝ) - 1) * γ) ≤ s - 1 := by
      have h1a_ne : 1 + a (k - 1) ≠ 0 := h1_add_a_pos.ne'
      have hs1_eq : s - 1 = (1 - a (k - 1)) / (1 + a (k - 1)) := by
        dsimp [s]; field_simp [h1a_ne]; ring
      rw [hs1_eq, div_le_div_iff₀ hD0_pos h1_add_a_pos]
      have hmul1 :
          (1 - ((d - k : ℕ) : ℝ) * γ) * (1 - (r : ℝ) * γ) ≤
            (1 - a (k - 1)) * (1 - (r : ℝ) * γ) * (1 - (r : ℝ) * γ) := by
        have := (div_le_iff₀ hD2_pos).mp h1_sub_a_ge
        nlinarith [hD2_pos]
      have hmul2 :
          (1 + a (k - 1)) * (1 - (r : ℝ) * γ) ≤ 1 - ((r : ℝ) - 1) * γ :=
        (le_div_iff₀ hD2_pos).mp h1_add_a_le
      have hnonneg_rhs : 0 ≤ (1 - a (k - 1)) * (1 - (r : ℝ) * γ) :=
        mul_nonneg (by linarith) hD2_pos.le
      nlinarith [hD2_pos, hD1_pos, hnonneg_rhs]
    set v : ℝ := spectralContractionSeq a (k - 2)
    have hcoeff_nonneg :
        0 ≤ (1 / (k : ℝ)) * ((1 - ((d - 1 : ℕ) : ℝ) * γ) / (1 - ((d - k : ℕ) : ℝ) * γ)) :=
      mul_nonneg (one_div_nonneg.mpr hk_pos.le) (div_nonneg hN_nonneg hD1_pos.le)
    have hv_succ_eq : spectralContractionSeq a (k + 1 - 2) = s - (s - 1) * (1 / v) := by
      have ha_idx : a (1 + (k - 2)) = a (k - 1) := by congr 1; omega
      rw [hidx_succ, spectralContractionSeq_succ]
      dsimp [s, v]
      rw [add_comm (k - 2) 1, ha_idx]
      ring
    have hv_succ_ge2 :
        1 + ((1 - ((d - k : ℕ) : ℝ) * γ) / (1 - ((r : ℝ) - 1) * γ)) *
          ((1 / (k : ℝ)) * ((1 - ((d - 1 : ℕ) : ℝ) * γ) / (1 - ((d - k : ℕ) : ℝ) * γ))) ≤
          spectralContractionSeq a (k + 1 - 2) := by
      have hmul1 := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ s - 1)
      have hmul2 := mul_le_mul_of_nonneg_right hs1_ge hcoeff_nonneg
      linarith
    have hD1_ne : 1 - ((d - k : ℕ) : ℝ) * γ ≠ 0 := hD1_pos.ne'
    have hD0_ne : 1 - ((r : ℝ) - 1) * γ ≠ 0 := hD0_pos.ne'
    have hD0_ne' : 1 + γ - γ * (r : ℝ) ≠ 0 := by linarith
    have hD2_ne : 1 - (r : ℝ) * γ ≠ 0 := hD2_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
    have hd_rel : ((d - 1 : ℕ) : ℝ) = (k : ℝ) + (r : ℝ) := by
      have : d - 1 = k + r := by omega
      rw [this, Nat.cast_add]
    have hsimp_lb :
        1 + ((1 - ((d - k : ℕ) : ℝ) * γ) / (1 - ((r : ℝ) - 1) * γ)) *
          ((1 / (k : ℝ)) * ((1 - ((d - 1 : ℕ) : ℝ) * γ) / (1 - ((d - k : ℕ) : ℝ) * γ))) =
          (((k + 1 : ℕ) : ℝ) * (1 - (r : ℝ) * γ)) /
            ((k : ℝ) * (1 - ((r : ℝ) - 1) * γ)) := by
      have hD0_eq : 1 - ((r : ℝ) - 1) * γ = 1 + γ - γ * (r : ℝ) := by ring
      rw [hd_rel, hD0_eq]
      push_cast
      field_simp [hD1_ne, hD0_ne', hk_ne]
      ring
    rw [hsimp_lb] at hv_succ_ge2
    have hlb_pos :
        0 < (((k + 1 : ℕ) : ℝ) * (1 - (r : ℝ) * γ)) /
          ((k : ℝ) * (1 - ((r : ℝ) - 1) * γ)) :=
      div_pos (mul_pos hk1_pos hD2_pos) (mul_pos hk_pos hD0_pos)
    have hinv_ub := one_div_le_one_div_of_le hlb_pos hv_succ_ge2
    have hfinal_eq :
        1 / ((((k + 1 : ℕ) : ℝ) * (1 - (r : ℝ) * γ)) /
          ((k : ℝ) * (1 - ((r : ℝ) - 1) * γ))) =
          1 - (1 / ((k + 1 : ℕ) : ℝ)) *
            ((1 - ((d - 1 : ℕ) : ℝ) * γ) / (1 - (r : ℝ) * γ)) := by
      rw [hd_rel]
      push_cast
      field_simp [hD0_ne, hD2_ne, hk_ne, hk1_ne]
      ring
    linarith

end

end Papers.arxiv_2012_14317
