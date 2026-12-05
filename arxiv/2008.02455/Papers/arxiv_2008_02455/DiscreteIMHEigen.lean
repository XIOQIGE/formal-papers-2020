module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanyang Wang, "Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms",
arXiv:2008.02455 (v6), https://arxiv.org/abs/2008.02455. Original paper copyright (c) 2020–2021
Guanyang Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2008_02455.DiscreteIMH

import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Liu's Spectral Decomposition and Pointwise Convergence for Discrete IMH

Formalization of Section 4.2 (`\label{subsec: converge every point, discrete}`) of Guanyang Wang,
*Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms*
(`arXiv:2008.02455` v6), under standard Lean axioms.

## Main declarations

- **Liu's eigenvalues and $\pi$-orthogonal eigenvectors (Theorem 7, `\label{thm: eigen Liu1996}`)**:
  `Papers.arxiv_2008_02455.liuEigenvalue`, `Papers.arxiv_2008_02455.liuEigenvector`,
  `Papers.arxiv_2008_02455.l2Inner_liuEigenvector_one`,
  `Papers.arxiv_2008_02455.l2Inner_liuEigenvector_eq_zero`,
  `Papers.arxiv_2008_02455.linearIndependent_one_cons_liuEigenvector`,
  `Papers.arxiv_2008_02455.discreteImhMatrix_mulVec_liuEigenvector`,
  `Papers.arxiv_2008_02455.liuEigenvalue_zero`,
  `Papers.arxiv_2008_02455.liuEigenvalue_order`,
  `Papers.arxiv_2008_02455.liuEigenvalue_lt_one`,
  `Papers.arxiv_2008_02455.charpoly_discreteImhMatrix`.
- **Pointwise convergence rate at every discrete state (Theorem 6,
  `\label{thm: every point convergence, discrete}`)**:
  `Papers.arxiv_2008_02455.hasConvRate_imhKernel_count_forall`.

## Source correspondence

In `imh.tex` (`arXiv:2008.02455` v6):
- Theorem 6 (`\label{thm: every point convergence, discrete}`,
  `\label{eqn: every point convergence, discrete}`):
  `hasConvRate_imhKernel_count_forall`.
- Theorem 7 (`\label{thm: eigen Liu1996}`, `\label{eqn:IMH eigenvalues}`,
  `\label{eqn:IMH eigenvectors}`):
  `liuEigenvalue`, `liuEigenvector`, `l2Inner_liuEigenvector_one`,
  `l2Inner_liuEigenvector_eq_zero`, `linearIndependent_one_cons_liuEigenvector`,
  `discreteImhMatrix_mulVec_liuEigenvector`, `liuEigenvalue_zero`, `liuEigenvalue_order`,
  `liuEigenvalue_lt_one`, `charpoly_discreteImhMatrix`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology Matrix BigOperators

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

/-! ### 1. Liu's spectrum and pointwise convergence at every state
(Theorem 7 `\label{thm: eigen Liu1996}`,
Theorem 6 `\label{thm: every point convergence, discrete}`) -/

section LiuSpectrum

/-- Liu's $k$-th nontrivial eigenvalue $\lambda_k = \sum_{i \ge k} (p_i - \pi_i / w_k)$ on
`Fin (m + 1)` (`\label{thm: eigen Liu1996}`). -/
noncomputable def liuEigenvalue {m : ℕ} (π p : Fin (m + 1) → ℝ) (k : Fin m) : ℝ :=
  ∑ i : Fin (m + 1), if k.castSucc ≤ i then p i - π i / imhWeight π p k.castSucc else 0

/-- Definitional unfolding of `Papers.arxiv_2008_02455.liuEigenvalue`. -/
theorem liuEigenvalue_def {m : ℕ} (π p : Fin (m + 1) → ℝ) (k : Fin m) :
    liuEigenvalue π p k =
      ∑ i : Fin (m + 1), if k.castSucc ≤ i then p i - π i / imhWeight π p k.castSucc else 0 := rfl

/-- Liu's $k$-th nontrivial right eigenvector on `Fin (m + 1)` (`\label{thm: eigen Liu1996}`):
$0$ for $i < k$, $\sum_{j \ge k + 1} \pi_j$ at $i = k$, and $-\pi_k$ for $i > k$. -/
noncomputable def liuEigenvector {m : ℕ} (π : Fin (m + 1) → ℝ) (k : Fin m) : Fin (m + 1) → ℝ :=
  fun i ↦
    if i < k.castSucc then 0
    else if i = k.castSucc then ∑ j : Fin (m + 1), if k.succ ≤ j then π j else 0
    else -π k.castSucc

/-- Definitional unfolding of `Papers.arxiv_2008_02455.liuEigenvector`. -/
theorem liuEigenvector_def {m : ℕ} (π : Fin (m + 1) → ℝ) (k : Fin m) :
    liuEigenvector π k = fun i ↦
      if i < k.castSucc then 0
      else if i = k.castSucc then ∑ j : Fin (m + 1), if k.succ ≤ j then π j else 0
      else -π k.castSucc := rfl

/-- Pointwise evaluation of `Papers.arxiv_2008_02455.liuEigenvector`. -/
@[simp, grind =]
theorem liuEigenvector_apply {m : ℕ} (π : Fin (m + 1) → ℝ) (k : Fin m) (i : Fin (m + 1)) :
    liuEigenvector π k i =
      if i < k.castSucc then 0
      else if i = k.castSucc then ∑ j : Fin (m + 1), if k.succ ≤ j then π j else 0
      else -π k.castSucc := rfl

private lemma sum_mul_liuEigenvector {m : ℕ} (f π : Fin (m + 1) → ℝ) (k : Fin m) :
    ∑ j : Fin (m + 1), f j * liuEigenvector π k j =
      f k.castSucc * (∑ r : Fin (m + 1), if k.succ ≤ r then π r else 0) -
        π k.castSucc * (∑ r : Fin (m + 1), if k.succ ≤ r then f r else 0) := by
  let Sπ : ℝ := ∑ r : Fin (m + 1), if k.succ ≤ r then π r else 0
  have hterm : ∑ j : Fin (m + 1), f j * liuEigenvector π k j =
      ∑ j : Fin (m + 1),
        ((if j = k.castSucc then f k.castSucc * Sπ else 0) +
         (if k.succ ≤ j then -(π k.castSucc * f j) else 0)) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [liuEigenvector_apply]
    rcases lt_trichotomy j k.castSucc with hlt | rfl | hgt
    · have hns : ¬ k.succ ≤ j := by
        rw [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
      simp [hlt, hlt.ne, hns]
    · have hns : ¬ k.succ ≤ k.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega
      simp [Sπ, hns]
    · have hle : k.succ ≤ j := by
        rw [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
      simp [not_lt_of_gt hgt, hgt.ne', hle]; ring
  rw [hterm, sum_add_distrib, sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsum2 : ∑ j : Fin (m + 1), (if k.succ ≤ j then -(π k.castSucc * f j) else 0) =
      -(π k.castSucc * ∑ r : Fin (m + 1), if k.succ ≤ r then f r else 0) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsum2, ← sub_eq_add_neg]

/-- Every `liuEigenvector π k` is $\pi$-orthogonal to the constant function `1`. -/
theorem l2Inner_liuEigenvector_one {m : ℕ} (π : Fin (m + 1) → ℝ) (k : Fin m) :
    l2Inner π (liuEigenvector π k) (fun _ ↦ 1) = 0 := by
  rw [l2Inner_def, show ∑ i : Fin (m + 1), π i * (liuEigenvector π k i * 1) =
    ∑ i : Fin (m + 1), π i * liuEigenvector π k i by simp, sum_mul_liuEigenvector]; ring

/-- Distinct Liu eigenvectors are $\pi$-orthogonal (`\label{thm: eigen Liu1996}`). -/
theorem l2Inner_liuEigenvector_eq_zero {m : ℕ} (π : Fin (m + 1) → ℝ) {k₁ k₂ : Fin m}
    (hne : k₁ ≠ k₂) : l2Inner π (liuEigenvector π k₁) (liuEigenvector π k₂) = 0 := by
  suffices hlt : ∀ {a b : Fin m}, a < b → l2Inner π (liuEigenvector π a) (liuEigenvector π b) = 0 by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt h
    · rw [l2Inner_comm]; exact hlt h
  intro a b hab; rw [l2Inner_def]
  have hterm : ∑ i : Fin (m + 1), π i * (liuEigenvector π a i * liuEigenvector π b i) =
      (-π a.castSucc) * ∑ i : Fin (m + 1), π i * (liuEigenvector π b i * 1) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    by_cases hib : i < b.castSucc
    · simp [liuEigenvector_apply, hib]
    · have hgt := lt_of_lt_of_le (Fin.castSucc_lt_castSucc_iff.mpr hab) (not_lt.mp hib)
      simp only [liuEigenvector_apply, not_lt_of_gt hgt, hgt.ne', ↓reduceIte, mul_one]; ring
  rw [hterm, ← l2Inner_def, l2Inner_liuEigenvector_one, mul_zero]

/-- Strict positivity of `l2Inner π (liuEigenvector π k) (liuEigenvector π k)` when `π > 0`. -/
theorem l2Inner_liuEigenvector_self_pos {m : ℕ} {π : Fin (m + 1) → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (k : Fin m) :
    0 < l2Inner π (liuEigenvector π k) (liuEigenvector π k) := by
  rw [l2Inner_def]
  refine sum_pos' (fun i _ ↦ mul_nonneg (hπ_pos i).le (mul_self_nonneg _))
    ⟨k.castSucc, Finset.mem_univ _, ?_⟩
  have hS_pos : 0 < ∑ j : Fin (m + 1), if k.succ ≤ j then π j else 0 :=
    sum_pos' (fun j _ ↦ by split_ifs <;> [exact (hπ_pos j).le; exact le_rfl])
      ⟨k.succ, Finset.mem_univ _, by simp [hπ_pos k.succ]⟩
  simp only [liuEigenvector_apply, lt_irrefl, ↓reduceIte]
  exact mul_pos (hπ_pos k.castSucc) (mul_pos hS_pos hS_pos)

/-- Linear independence of the stationary right eigenvector `1` together with Liu's eigenvectors
`liuEigenvector π k` (`k : Fin m`). -/
theorem linearIndependent_one_cons_liuEigenvector {m : ℕ} {π : Fin (m + 1) → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) :
    LinearIndependent ℝ (Fin.cons (fun _ : Fin (m + 1) ↦ (1 : ℝ)) (liuEigenvector π)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hg_at (i : Fin (m + 1)) : g 0 + ∑ k : Fin m, g k.succ * liuEigenvector π k i = 0 := by
    have h0 := congrFun hg i
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h0
    exact h0
  have hg0 : g 0 = 0 := by
    have hsum : ∑ i : Fin (m + 1),
        π i * (g 0 + ∑ k : Fin m, g k.succ * liuEigenvector π k i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hg_at i, mul_zero]
    simp only [mul_add, sum_add_distrib, ← sum_mul, hπ.sum_eq_one, one_mul] at hsum
    have horth : ∑ i : Fin (m + 1), π i * ∑ k : Fin m, g k.succ * liuEigenvector π k i = 0 := by
      simp_rw [mul_sum]; rw [sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : ∑ i : Fin (m + 1), π i * (g k.succ * liuEigenvector π k i) =
          g k.succ * l2Inner π (liuEigenvector π k) (fun _ ↦ 1) := by
        rw [l2Inner_def, mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      rw [hk, l2Inner_liuEigenvector_one, mul_zero]
    linarith
  refine Fin.cases hg0 fun k ↦ ?_
  have hsum : ∑ i : Fin (m + 1),
      π i * liuEigenvector π k i * (g 0 + ∑ r : Fin m, g r.succ * liuEigenvector π r i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hg_at i, mul_zero]
  simp only [hg0, zero_add, mul_sum] at hsum
  rw [sum_comm, ← add_sum_erase univ _ (mem_univ k)] at hsum
  have hself : ∑ i : Fin (m + 1), π i * liuEigenvector π k i * (g k.succ * liuEigenvector π k i) =
      g k.succ * l2Inner π (liuEigenvector π k) (liuEigenvector π k) := by
    rw [l2Inner_def, mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  have herase : ∑ r ∈ univ.erase k, ∑ i : Fin (m + 1),
      π i * liuEigenvector π k i * (g r.succ * liuEigenvector π r i) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      have hi : ∑ i : Fin (m + 1), π i * liuEigenvector π k i * (g r.succ * liuEigenvector π r i) =
          g r.succ * l2Inner π (liuEigenvector π k) (liuEigenvector π r) := by
        rw [l2Inner_def, mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      rw [hi, l2Inner_liuEigenvector_eq_zero π (mem_erase.mp hr).1.symm, mul_zero]
  rw [hself, herase, add_zero] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right (l2Inner_liuEigenvector_self_pos hπ_pos k).ne'

/-- Eigenvalue equation for Liu's eigenvectors (`\label{thm: eigen Liu1996}`):
`discreteImhMatrix π p *ᵥ liuEigenvector π k = liuEigenvalue π p k • liuEigenvector π k`. -/
theorem discreteImhMatrix_mulVec_liuEigenvector {m : ℕ} {π p : Fin (m + 1) → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i)
    (hw_anti : Antitone (imhWeight π p)) (k : Fin m) :
    discreteImhMatrix π p *ᵥ liuEigenvector π k =
      liuEigenvalue π p k • liuEigenvector π k := by
  let w := imhWeight π p
  have hw_pos (i : Fin (m + 1)) : 0 < w i := div_pos (hπ_pos i) (hp_pos i)
  have hwi_eq (i : Fin (m + 1)) : π i / w i = p i := by
    change π i / (π i / p i) = p i; field_simp [(hp_pos i).ne', (hπ_pos i).ne']
  have hpw_eq (i r : Fin (m + 1)) : p r * (w r / w i) = π r / w i := by
    change p r * ((π r / p r) / (π i / p i)) = π r / (π i / p i)
    field_simp [(hp_pos i).ne', (hp_pos r).ne', (hπ_pos i).ne']
  have hP_entry (i j : Fin (m + 1)) :
      discreteImhMatrix π p i j =
        p j + (if i < j then π j / w i - p j else 0) +
          (if i = j then ∑ r : Fin (m + 1), if i ≤ r then p r - π r / w i else 0 else 0) := by
    rw [discreteImhMatrix_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hw_le := (div_le_one (hw_pos i)).mpr (hw_anti hij.le)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij.ne' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne), min_eq_right hw_le, hpw_eq]; ring
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, lt_irrefl, add_zero]
      congr 1; refine sum_congr rfl fun r _ ↦ ?_
      rcases le_or_gt i r with hir | hri
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hir h),
          max_eq_right (sub_nonneg.mpr ((div_le_one (hw_pos i)).mpr (hw_anti hir))),
          mul_sub, mul_one, hpw_eq]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hri)),
          max_eq_left (sub_nonpos.mpr ((one_le_div (hw_pos i)).mpr (hw_anti hri.le))), mul_zero]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij.ne h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hij)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne'),
        min_eq_left ((one_le_div (hw_pos i)).mpr (hw_anti hij.le)), mul_one, add_zero, add_zero]
  let Sπ : ℝ := ∑ r : Fin (m + 1), if k.succ ≤ r then π r else 0
  let Sp : ℝ := ∑ r : Fin (m + 1), if k.succ ≤ r then p r else 0
  have hliu_eq : liuEigenvalue π p k = Sp - Sπ / w k.castSucc := by
    rw [liuEigenvalue_def, ← add_sum_erase univ _ (Finset.mem_univ k.castSucc),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hwi_eq k.castSucc, sub_self, zero_add]
    have herase : ∑ i ∈ univ.erase k.castSucc,
        (if k.castSucc ≤ i then p i - π i / w k.castSucc else 0) =
        ∑ i : Fin (m + 1), (if k.succ ≤ i then p i - π i / w k.castSucc else 0) := by
      have h0 : (if k.succ ≤ k.castSucc then p k.castSucc - π k.castSucc / w k.castSucc else 0) =
          0 := ite_eq_right_iff.mpr (fun h ↦ by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] at h; omega)
      rw [← add_sum_erase univ _ (Finset.mem_univ k.castSucc), h0, zero_add]
      refine sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k.castSucc := (mem_erase.mp hi).1
      have hiff : k.castSucc ≤ i ↔ k.succ ≤ i := by
        rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        have : i.1 ≠ k.1 := fun h ↦ hne (Fin.ext h); omega
      by_cases h : k.castSucc ≤ i
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mp h) hn)]
      · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
          ite_eq_right_iff.mpr (fun hn ↦ absurd hn (mt hiff.mpr h))]
    rw [herase]; simp only [Sp, Sπ, sum_div]; rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hrow : ∑ j : Fin (m + 1), discreteImhMatrix π p i j * liuEigenvector π k j =
      (∑ j : Fin (m + 1), p j * liuEigenvector π k j) +
      (∑ j : Fin (m + 1), (if i < j then π j / w i - p j else 0) * liuEigenvector π k j) +
      (∑ r : Fin (m + 1), if i ≤ r then p r - π r / w i else 0) * liuEigenvector π k i := by
    simp_rw [hP_entry i, add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq univ i]; simp
  rw [hrow, sum_mul_liuEigenvector p π k]
  rcases lt_trichotomy i k.castSucc with hlt | rfl | hgt
  · have hupper := sum_mul_liuEigenvector (fun j ↦ if i < j then π j / w i - p j else 0) π k
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hupper
    have hsum_eq : (∑ r : Fin (m + 1),
        if k.succ ≤ r then (if i < r then π r / w i - p r else 0) else 0) = Sπ / w i - Sp := by
      simp only [Sπ, Sp, sum_div]; rw [← sum_sub_distrib]
      refine sum_congr rfl fun r _ ↦ ?_
      by_cases hkr : k.succ ≤ r
      · simp [hkr, lt_of_lt_of_le hlt (le_trans (Fin.castSucc_le_succ k) hkr)]
      · simp [hkr]
    rw [hupper, hsum_eq, liuEigenvector_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      mul_zero, add_zero, mul_zero]
    change (p k.castSucc * Sπ - π k.castSucc * Sp) +
      ((π k.castSucc / w i - p k.castSucc) * Sπ - π k.castSucc * (Sπ / w i - Sp)) = 0
    ring
  · have hupper := sum_mul_liuEigenvector
      (fun j ↦ if k.castSucc < j then π j / w k.castSucc - p j else 0) π k
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), zero_mul, zero_sub] at hupper
    have hsum_eq : (∑ r : Fin (m + 1),
        if k.succ ≤ r then (if k.castSucc < r then π r / w k.castSucc - p r else 0) else 0) =
        Sπ / w k.castSucc - Sp := by
      simp only [Sπ, Sp, sum_div]; rw [← sum_sub_distrib]
      refine sum_congr rfl fun r _ ↦ ?_
      by_cases hkr : k.succ ≤ r
      · simp [hkr, lt_of_lt_of_le Fin.castSucc_lt_succ hkr]
      · simp [hkr]
    have hdiag : (∑ r : Fin (m + 1), if k.castSucc ≤ r then p r - π r / w k.castSucc else 0) =
        Sp - Sπ / w k.castSucc := by rw [← hliu_eq, liuEigenvalue_def]
    rw [hupper, hsum_eq, hdiag, liuEigenvector_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hliu_eq]
    change (p k.castSucc * Sπ - π k.castSucc * Sp) +
        -(π k.castSucc * (Sπ / w k.castSucc - Sp)) +
        (Sp - Sπ / w k.castSucc) * Sπ = (Sp - Sπ / w k.castSucc) * Sπ
    rw [(hwi_eq k.castSucc).symm]; ring
  · have htail :
        (∑ j : Fin (m + 1), (if i < j then π j / w i - p j else 0) * liuEigenvector π k j) +
        (∑ r : Fin (m + 1), if i ≤ r then p r - π r / w i else 0) * liuEigenvector π k i = 0 := by
      have hterm :
          ∑ j : Fin (m + 1), (if i < j then π j / w i - p j else 0) * liuEigenvector π k j =
            (-π k.castSucc) * ∑ j : Fin (m + 1), (if i < j then π j / w i - p j else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i < j
        · have hjgt := lt_trans hgt hij
          simp only [hij, ↓reduceIte, liuEigenvector_apply, not_lt_of_gt hjgt, hjgt.ne']; ring
        · simp [hij]
      rw [hterm, liuEigenvector_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hgt)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne')]
      have hcancel : (∑ j : Fin (m + 1), (if i < j then π j / w i - p j else 0)) +
          (∑ r : Fin (m + 1), if i ≤ r then p r - π r / w i else 0) = p i - π i / w i := by
        rw [← sum_add_distrib, ← add_sum_erase univ _ (Finset.mem_univ i),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl i)),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), zero_add,
          show ∑ r ∈ univ.erase i,
              ((if i < r then π r / w i - p r else 0) +
                (if i ≤ r then p r - π r / w i else 0)) = 0 from
            Finset.sum_eq_zero fun r hr ↦ by
              have hne := (mem_erase.mp hr).1
              by_cases hir : i < r
              · simp only [hir, hir.le, ↓reduceIte]; ring
              · have hnl' : ¬ i ≤ r := fun hle ↦ hne (le_antisymm hle (not_lt.mp hir)).symm
                simp [hir, hnl'],
          add_zero]
      rw [show (-π k.castSucc) * (∑ j : Fin (m + 1), if i < j then π j / w i - p j else 0) +
          (∑ r : Fin (m + 1), if i ≤ r then p r - π r / w i else 0) * (-π k.castSucc) =
          (-π k.castSucc) * ((∑ j : Fin (m + 1), if i < j then π j / w i - p j else 0) +
            (∑ r : Fin (m + 1), if i ≤ r then p r - π r / w i else 0)) by ring,
        hcancel, hwi_eq i, sub_self, mul_zero]
    rw [add_assoc, htail, add_zero, liuEigenvector_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hgt)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), hliu_eq]
    change p k.castSucc * Sπ - π k.castSucc * Sp = (Sp - Sπ / w k.castSucc) * -π k.castSucc
    rw [(hwi_eq k.castSucc).symm]; ring

/-- Explicit formula for the leading nontrivial Liu eigenvalue (`k = 0` when `0 < m`):
`liuEigenvalue π p ⟨0, hm⟩ = 1 - 1 / imhWeight π p 0`. -/
theorem liuEigenvalue_zero {m : ℕ} (hm : 0 < m) {π p : Fin (m + 1) → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p) :
    liuEigenvalue π p ⟨0, hm⟩ = 1 - 1 / imhWeight π p 0 := by
  rw [liuEigenvalue_def]
  have hcast : (⟨0, hm⟩ : Fin m).castSucc = 0 := Fin.ext rfl
  simp only [hcast, Fin.zero_le, ↓reduceIte, sum_sub_distrib, ← sum_div, hp.sum_eq_one,
    hπ.sum_eq_one]

/-- Antitonicity and nonnegativity of Liu's eigenvalues (`\label{thm: eigen Liu1996}`):
$\lambda_0 \ge \lambda_1 \ge \cdots \ge \lambda_{m-1} \ge 0$. -/
theorem liuEigenvalue_order {m : ℕ} {π p : Fin (m + 1) → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i)
    (hw_anti : Antitone (imhWeight π p)) :
    Antitone (liuEigenvalue π p) ∧ (∀ k : Fin m, 0 ≤ liuEigenvalue π p k) := by
  let w := imhWeight π p
  have hw_pos (i : Fin (m + 1)) : 0 < w i := div_pos (hπ_pos i) (hp_pos i)
  have hle_p {a b : Fin (m + 1)} (hab : a ≤ b) : π b / w a ≤ p b :=
    (div_le_iff₀' (hw_pos a)).mpr ((div_le_iff₀ (hp_pos b)).mp (hw_anti hab))
  refine ⟨fun k₁ k₂ hle ↦ ?_, fun k ↦ ?_⟩
  · rw [liuEigenvalue_def, liuEigenvalue_def]; refine sum_le_sum fun i _ ↦ ?_
    have hc : k₁.castSucc ≤ k₂.castSucc := Fin.castSucc_le_castSucc_iff.mpr hle
    by_cases hk₂ : k₂.castSucc ≤ i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hc.trans hk₂) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk₂ h)]
      linarith [div_le_div_of_nonneg_left (hπ_pos i).le (hw_pos k₂.castSucc) (hw_anti hc)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk₂)]; split_ifs with hk₁
      · linarith [hle_p hk₁]
      · exact le_rfl
  · rw [liuEigenvalue_def]; refine sum_nonneg fun i _ ↦ ?_; split_ifs with hki
    · linarith [hle_p hki]
    · exact le_rfl

/-- Strict upper bound `liuEigenvalue π p k < 1` (`\label{thm: eigen Liu1996}`). -/
theorem liuEigenvalue_lt_one {m : ℕ} {π p : Fin (m + 1) → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p)
    (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i)
    (hw_anti : Antitone (imhWeight π p)) (k : Fin m) :
    liuEigenvalue π p k < 1 := by
  have hpos_m : 0 < m := Nat.zero_lt_of_lt k.2
  have : NeZero m := ⟨hpos_m.ne'⟩
  have hle0 : liuEigenvalue π p k ≤ liuEigenvalue π p (⟨0, hpos_m⟩ : Fin m) :=
    (liuEigenvalue_order hπ_pos hp_pos hw_anti).1 (Fin.zero_le k)
  rw [liuEigenvalue_zero hpos_m hπ hp, imhWeight_apply] at hle0
  linarith [div_pos zero_lt_one (div_pos (hπ_pos 0) (hp_pos 0))]

/-- Full characteristic polynomial of `discreteImhMatrix π p` (`\label{thm: eigen Liu1996}`):
`(discreteImhMatrix π p).charpoly = (X - C 1) * ∏ k : Fin m, (X - C (liuEigenvalue π p k))`. -/
theorem charpoly_discreteImhMatrix {m : ℕ} {π p : Fin (m + 1) → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p)
    (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i)
    (hw_anti : Antitone (imhWeight π p)) :
    (discreteImhMatrix π p).charpoly =
      (Polynomial.X - Polynomial.C 1) *
        ∏ k : Fin m, (Polynomial.X - Polynomial.C (liuEigenvalue π p k)) := by
  let u_vec : Fin (m + 1) → (Fin (m + 1) → ℝ) := Fin.cons (fun _ ↦ 1) (liuEigenvector π)
  let lam : Fin (m + 1) → ℝ := Fin.cons 1 (liuEigenvalue π p)
  have hlin := linearIndependent_one_cons_liuEigenvector hπ hπ_pos
  have heig : ∀ j : Fin (m + 1), discreteImhMatrix π p *ᵥ u_vec j = lam j • u_vec j := by
    refine Fin.cases ?_ (fun k ↦ ?_)
    · ext i; simp only [u_vec, lam, Fin.cons_zero, Matrix.mulVec, dotProduct, mul_one,
        Pi.smul_apply, smul_eq_mul]
      exact (isStochasticMatrix_discreteImhMatrix hπ hp hπ_pos hp_pos).row_sum i
    · simpa [u_vec, lam] using discreteImhMatrix_mulVec_liuEigenvector hπ_pos hp_pos hw_anti k
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range u_vec) :=
    le_of_eq (hlin.span_eq_top_of_card_eq_finrank (by simp)).symm
  let b : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ) := Module.Basis.mk hlin hsp
  have hb_apply (j : Fin (m + 1)) : b j = u_vec j := Module.Basis.mk_apply hlin hsp j
  have hmat : LinearMap.toMatrix b b (discreteImhMatrix π p).mulVecLin = Matrix.diagonal lam := by
    ext r c
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hb_apply, heig c, map_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hb_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero]
    by_cases hrc : r = c <;> simp [hrc, eq_comm]
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix _ b, hmat,
    Matrix.charpoly_diagonal, Fin.prod_univ_succ]
  dsimp only [lam]; simp only [Fin.cons_zero, Fin.cons_succ]

/-! #### Pointwise convergence at every state (`\label{thm: every point convergence, discrete}`) -/

/-- $\ell^1(\pi)$ vs. $\ell^\infty$ comparison (`\label{eqn: inequality l1 vs l_infty}`):
`tvDistVec μ π ≥ (min_y π(y) / 2) * |μ y₀ - π y₀| / π y₀` for every `y₀`. -/
theorem tvDistVec_ge_half_inf'_mul_ratio {S : Type*} [Fintype S] [Nonempty S]
    {μ π : S → ℝ} (hπ_pos : ∀ y, 0 < π y) (y₀ : S) :
    (univ.inf' univ_nonempty π / 2) * (|μ y₀ - π y₀| / π y₀) ≤ tvDistVec μ π := by
  have hm_le : univ.inf' univ_nonempty π ≤ π y₀ := inf'_le π (Finset.mem_univ y₀)
  have hsingle : |μ y₀ - π y₀| ≤ ∑ y : S, |μ y - π y| :=
    Finset.single_le_sum (f := fun y ↦ |μ y - π y|) (fun y _ ↦ abs_nonneg _) (Finset.mem_univ y₀)
  have hstep1 : (univ.inf' univ_nonempty π / 2) * (|μ y₀ - π y₀| / π y₀) ≤
      (1 / 2 : ℝ) * |μ y₀ - π y₀| := by
    rw [div_mul_div_comm, one_div_mul_eq_div,
      div_le_div_iff₀ (mul_pos two_pos (hπ_pos y₀)) two_pos]
    nlinarith [abs_nonneg (μ y₀ - π y₀)]
  rw [tvDistVec_apply]; linarith

/-- $\ell^2(\pi)$ vs. $\ell^\infty$ comparison (`\label{eqn: inequality l2 vs l_infty}`):
if `|μ y - π y| / π y ≤ M` for all `y`, then
`√(∑ y, ((μ y - π y) / π y) ^ 2 * π y) ≤ M`. -/
theorem sqrt_l2Inner_ratio_le_of_forall_le {S : Type*} [Fintype S]
    {μ π : S → ℝ} (hπ : IsProbDist π) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y : S, |μ y - π y| / π y ≤ M) :
    √(∑ y : S, ((μ y - π y) / π y) ^ 2 * π y) ≤ M := by
  refine Real.sqrt_le_iff.mpr ⟨hM, ?_⟩
  have hle : ∑ y : S, ((μ y - π y) / π y) ^ 2 * π y ≤ ∑ y : S, M ^ 2 * π y := by
    refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right ?_ (hπ.nonneg y)
    have habs : |((μ y - π y) / π y)| ≤ M := by
      rw [abs_div, abs_of_nonneg (hπ.nonneg y)]; exact hbound y
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [← mul_sum, hπ.sum_eq_one, mul_one] at hle
  exact hle

/-- Pointwise convergence rate at every initial state
(`\label{thm: every point convergence, discrete}`):
for a discrete IMH chain on `Fin (m + 1)` with `π > 0`, `p > 0`, and non-increasing weights
`w 0 ≥ w 1 ≥ ... ≥ w m`, every initial state `x : Fin (m + 1)` has exact convergence rate
`1 - 1 / w 0`. -/
theorem hasConvRate_imhKernel_count_forall {m : ℕ} {π p : Fin (m + 1) → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p)
    (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i)
    (hw_anti : Antitone (imhWeight π p)) (x : Fin (m + 1)) :
    HasConvRate (imhKernel Measure.count π p) (imhTarget Measure.count π) x
      (1 - 1 / imhWeight π p 0) := by
  have hmax0 : ∀ j : Fin (m + 1), imhWeight π p j ≤ imhWeight π p 0 := fun j ↦
    hw_anti (Fin.zero_le j)
  have hw0_ge := one_le_imhWeight_of_isMax hπ hp hp_pos hmax0
  set r : ℝ := 1 - 1 / imhWeight π p 0
  have hr_nn : 0 ≤ r := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hw0_ge)).mpr hw0_ge)
  cases m with
  | zero =>
    have hx0 : x = 0 := Fin.eq_zero x; subst hx0
    have hπ0_eq : π 0 = 1 := by simpa using hπ.sum_eq_one
    have hp0_eq : p 0 = 1 := by simpa using hp.sum_eq_one
    have hr0 : r = 0 := by dsimp only [r]; simp [imhWeight_apply, hπ0_eq, hp0_eq]
    rw [hr0]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
    dsimp only
    rw [probTvDist_imhKernel_count_pow_at_maxWeight hπ hp hp_pos hmax0 t,
      hπ0_eq, sub_self, zero_mul, Real.zero_rpow (inv_ne_zero (Nat.cast_pos.mpr ht).ne')]
  | succ m' =>
    have hm : 0 < m' + 1 := Nat.succ_pos m'
    let k0 : Fin (m' + 1) := ⟨0, hm⟩
    let v0 : Fin (m' + 1 + 1) → ℝ := liuEigenvector π k0
    let P := discreteImhMatrix π p
    have hP_stoch := isStochasticMatrix_discreteImhMatrix hπ hp hπ_pos hp_pos
    have hP_rev := isReversibleMeasure_discreteImhMatrix hπ_pos hp_pos
    have heig0 : P *ᵥ v0 = r • v0 := by
      have h := discreteImhMatrix_mulVec_liuEigenvector hπ_pos hp_pos hw_anti k0
      rwa [liuEigenvalue_zero hm hπ hp] at h
    have hv0_ne : v0 x ≠ 0 := by
      have hcast : k0.castSucc = 0 := Fin.ext rfl
      rcases eq_or_ne x 0 with rfl | hx0
      · have hsucc : k0.succ = 1 := Fin.ext rfl
        have hpos : 0 < v0 0 := by
          simp only [v0, liuEigenvector_apply, hcast, lt_irrefl, ↓reduceIte, hsucc]
          refine sum_pos' (fun j _ ↦ by split_ifs <;> [exact (hπ_pos j).le; exact le_rfl])
            ⟨1, Finset.mem_univ _, by simp [hπ_pos 1]⟩
        exact hpos.ne'
      · simp only [v0, liuEigenvector_apply, hcast, not_lt_of_gt (Fin.pos_of_ne_zero hx0), hx0,
          ↓reduceIte, neg_ne_zero]
        exact (hπ_pos 0).ne'
    have hnorm0 := l2Inner_liuEigenvector_self_pos hπ_pos k0
    let πMin : ℝ := univ.inf' univ_nonempty π
    have hπMin_pos : 0 < πMin := (lt_inf'_iff univ_nonempty).mpr fun y _ ↦ hπ_pos y
    let c : ℝ := |v0 x| * √πMin / (2 * √(l2Inner π v0 v0))
    have hc_pos : 0 < c :=
      div_pos (mul_pos (abs_pos.mpr hv0_ne) (Real.sqrt_pos.mpr hπMin_pos))
        (mul_pos two_pos (Real.sqrt_pos.mpr hnorm0))
    refine hasConvRate_of_eventually_le_of_le hc_pos zero_le_one hr_nn ?_ ?_
    · refine Eventually.of_forall fun t ↦ ?_
      rw [← discreteImhKernel_eq_imhKernel_count hπ hp hπ_pos hp_pos,
        imhTarget_count_eq_discretePiMeasure hπ,
        probTvDist_discreteImhKernel_pow_eq hπ hp hπ_pos hp_pos t x]
      let fx := Matrix.pointwiseTestFun π x
      have hpow_v0 : P ^ t *ᵥ v0 = (r ^ t) • v0 := Nat.rec (by simp)
        (fun s ih ↦ by rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig0,
          smul_smul, ← pow_succ]) t
      have hinner_id : l2Inner π (P ^ t *ᵥ fx) v0 = r ^ t * v0 x := by
        rw [l2Inner_mulVec_eq (hP_rev.pow t), hpow_v0, l2Inner_comm, l2Inner_smul_left,
          l2Inner_comm]
        congr 1
        have hfx_v0 : l2Inner π fx v0 = v0 x - l2Inner π v0 (fun _ ↦ 1) := by
          simp only [l2Inner_def, fx, Matrix.pointwiseTestFun_apply, sub_mul, one_mul, mul_sub,
            sum_sub_distrib, mul_ite, ite_mul, zero_mul, mul_zero, sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          rw [← mul_assoc, mul_inv_cancel₀ (hπ_pos x).ne', one_mul]; simp
        rw [hfx_v0, l2Inner_liuEigenvector_one, sub_zero]
      have hcs : (l2Inner π (P ^ t *ᵥ fx) v0) ^ 2 ≤
          l2Inner π (P ^ t *ᵥ fx) (P ^ t *ᵥ fx) * l2Inner π v0 v0 := by
        rw [l2Inner_def, l2Inner_def, l2Inner_def,
          show ∑ y, π y * ((P ^ t *ᵥ fx) y * v0 y) =
            ∑ y, (√(π y) * (P ^ t *ᵥ fx) y) * (√(π y) * v0 y) from
            sum_congr rfl fun y _ ↦ by
              calc π y * ((P ^ t *ᵥ fx) y * v0 y)
                _ = (√(π y) * √(π y)) * ((P ^ t *ᵥ fx) y * v0 y) := by
                    rw [Real.mul_self_sqrt (hπ_pos y).le]
                _ = (√(π y) * (P ^ t *ᵥ fx) y) * (√(π y) * v0 y) := by ring]
        have h := sum_mul_sq_le_sq_mul_sq univ
          (fun y ↦ √(π y) * (P ^ t *ᵥ fx) y) (fun y ↦ √(π y) * v0 y)
        have h1 : ∑ y, (√(π y) * (P ^ t *ᵥ fx) y) ^ 2 =
            ∑ y, π y * ((P ^ t *ᵥ fx) y * (P ^ t *ᵥ fx) y) :=
          sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hπ_pos y).le, sq]
        have h2 : ∑ y, (√(π y) * v0 y) ^ 2 = ∑ y, π y * (v0 y * v0 y) :=
          sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hπ_pos y).le, sq]
        rwa [h1, h2] at h
      have hl2_bound : l2Inner π (P ^ t *ᵥ fx) (P ^ t *ᵥ fx) ≤
          (4 / πMin) * (tvDistVec ((P ^ t) x) π) ^ 2 := by
        rw [l2Inner_def,
          show ∑ y, π y * ((P ^ t *ᵥ fx) y * (P ^ t *ᵥ fx) y) =
            ∑ y, ((P ^ t) x y - π y) ^ 2 / π y from
            sum_congr rfl fun y _ ↦ by
              rw [Matrix.pow_mulVec_pointwiseTestFun hP_stoch hP_rev hπ_pos t x y]
              have hyne : π y ≠ 0 := (hπ_pos y).ne'; dsimp only [P]; field_simp [hyne],
          tvDistVec_apply]
        have h1 : ∑ y, ((P ^ t) x y - π y) ^ 2 / π y ≤
            (1 / πMin) * ∑ y, |(P ^ t) x y - π y| ^ 2 := by
          rw [mul_sum]; refine sum_le_sum fun y _ ↦ ?_
          rw [sq_abs, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hπMin_pos (inf'_le π (Finset.mem_univ y))
        have h2 : ∑ y, |(P ^ t) x y - π y| ^ 2 ≤ (∑ y, |(P ^ t) x y - π y|) ^ 2 :=
          sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
        linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / πMin by positivity),
          show (1 / πMin) * (∑ y, |(P ^ t) x y - π y|) ^ 2 =
            (4 / πMin) * ((1 / 2 : ℝ) * ∑ y, |(P ^ t) x y - π y|) ^ 2 by ring]
      have hsq_all : (|v0 x| * r ^ t) ^ 2 ≤
          ((2 / √πMin) * √(l2Inner π v0 v0) * tvDistVec ((P ^ t) x) π) ^ 2 := by
        rw [← show (l2Inner π (P ^ t *ᵥ fx) v0) ^ 2 = (|v0 x| * r ^ t) ^ 2 by
          rw [hinner_id, mul_pow, ← sq_abs (v0 x)]; ring]
        refine hcs.trans ((mul_le_mul_of_nonneg_right hl2_bound hnorm0.le).trans_eq ?_)
        have hsq_π : √πMin ^ 2 = πMin := Real.sq_sqrt hπMin_pos.le
        have hsq_n : √(l2Inner π v0 v0) ^ 2 = l2Inner π v0 v0 := Real.sq_sqrt hnorm0.le
        calc (4 / πMin) * tvDistVec ((P ^ t) x) π ^ 2 * l2Inner π v0 v0
          _ = (4 / √πMin ^ 2) * tvDistVec ((P ^ t) x) π ^ 2 * √(l2Inner π v0 v0) ^ 2 := by
              rw [hsq_π, hsq_n]
          _ = (2 / √πMin * √(l2Inner π v0 v0) * tvDistVec ((P ^ t) x) π) ^ 2 := by ring
      have hlin_all := le_of_sq_le_sq hsq_all
        (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (tvDistVec_nonneg _ _))
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hnorm0))]
      have hmul_sqrt := mul_le_mul_of_nonneg_left hlin_all (Real.sqrt_nonneg πMin)
      have hcancel : √πMin * (2 / √πMin * √(l2Inner π v0 v0) * tvDistVec ((P ^ t) x) π) =
          tvDistVec ((P ^ t) x) π * (2 * √(l2Inner π v0 v0)) := by
        field_simp [(Real.sqrt_pos.mpr hπMin_pos).ne']
      linarith
    · exact Eventually.of_forall fun t ↦ by
        rw [one_mul]
        exact probTvDist_imhKernel_pow_le Measure.count Measurable.of_discrete
          Measurable.of_discrete (lintegral_count_ofReal_eq_one hπ)
          (lintegral_count_ofReal_eq_one hp) hπ.nonneg hp.nonneg
          (fun y hy ↦ (ne_of_gt (hp_pos y) hy).elim) hmax0 t x

end LiuSpectrum

end Papers.arxiv_2008_02455
