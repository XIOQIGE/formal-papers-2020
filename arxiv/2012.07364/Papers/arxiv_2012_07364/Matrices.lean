module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dutta, S. Singh, "On Some Fractional
   order Binomial sequence spaces with infinite Matrices", arXiv:2012.07364 (v1),
   https://arxiv.org/abs/2012.07364. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.CesaroKernel
public import PaperLib.Analysis.SequenceSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Fractional-Order Difference, Binomial, and Weighted Mean Matrices

Formalizes the infinite lower-triangular matrices $\Delta^{\tilde{\alpha}}$, $B^{r,s}$,
$\Lambda$, their product matrix $\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}}))$, their explicit
two-sided triangular inverses, and the geometric-calculus matrix display from Sections 1–2 and 4
of S. Dutta and S. Singh, *On Some Fractional order Binomial sequence spaces with infinite
Matrices* (`arXiv:2012.07364v1`).

## Main declarations

* `fracDiffMatrix`, `fracDiffInvMatrix`, `isTriangleMatrix_fracDiffMatrix`,
  `fracDiffMatrix_eq_gamma_div`, `triMatrixInv_fracDiffMatrix`: the fractional difference triangle
  $\Delta^{\tilde{\alpha}}$ defined via `DiscreteFractional.cesaroKernel (-α) (n - k)`, its Euler
  Gamma-quotient representation away from nonpositive integer poles, and its two-sided inverse
  $\Delta^{-\tilde{\alpha}}$ (Lemma 1).
* `binomialMatrix`, `binomialInvMatrix`, `isTriangleMatrix_binomialMatrix`,
  `triMatrixInv_binomialMatrix`: the binomial matrix $B^{r,s}$ ($r \ne 0$, $r + s \ne 0$) and
  its two-sided inverse $(B^{r,s})^{-1}$ (Lemma 2).
* `lamDiff`, `IsStrictlyIncreasingPosSeq`, `IsMursaleenNomanSeq`, `lambdaMatrix`,
  `lambdaInvMatrix`, `isTriangleMatrix_lambdaMatrix`, `triMatrixInv_lambdaMatrix`: the
  Mursaleen–Noman weighted mean triangle $\Lambda$ and its exact bidiagonal two-sided inverse
  $\Lambda^{-1}$ (repaired Lemma 3).
* `prodMatrix`, `prodInvMatrix`, `isTriangleMatrix_prodMatrix`, `triMatrixInv_prodMatrix`,
  `prodMatrix_apply_eq_sum`, `prodInvMatrix_apply_eq_sum`, `geomProdMatrix`: the triple product
  matrix $\Lambda B^{r,s} \Delta^{\tilde{\alpha}}$, its leading $3 \times 3$ entries matching
  display `(*)`, its two-sided inverse (repaired Theorem 4), and its geometric-calculus exponential
  image.

## Source correspondence

* `main.tex` (`arXiv:2012.07364v1`):
  - Section 1: `fracDiffMatrix`,
    `fracDiffInvMatrix`, `fracDiffMatrix_eq_gamma_div`, `binomialMatrix`, `lambdaMatrix`.
  - Section 2: `prodMatrix`, `prodMatrix_apply_eq_sum`,
    `prodMatrix_zero_zero`, `prodMatrix_one_zero`, `prodMatrix_one_one`, `prodMatrix_two_two`.
  - Section 2:
    `triMatrixInv_fracDiffMatrix`, `triMatrixInv_binomialMatrix`, `triMatrixInv_lambdaMatrix`,
    `triMatrixInv_prodMatrix`.
  - Section 4 (`\label{*}`, lines 397–407): `geomProdMatrix`.

## Formalization Notes

* Equation (2.1) and Equation (2.2) collapse the double sum of
  the matrix product $\Lambda \cdot B^{r,s} \cdot \Delta^{\tilde{\alpha}}$ into a single sum
  with $(s+r)^{-n} \binom{n}{n-i}$ and omit $(-1)^{i-k}$, conflicting with the paper's own
  explicit matrix entries in `(*)`. `prodMatrix` defines the true associative product
  $\Lambda B^{r,s} \Delta^{\tilde{\alpha}}$.
* Lemma 3 states $(\Lambda^{-1})_{nk} = (-1)^{n-k} \lambda_n / (\lambda_k -
  \lambda_{k-1})$ for all $0 \le k \le n$; the actual inverse `lambdaInvMatrix` is bidiagonal
  (supported only on $k = n$ and $k = n - 1$).
* Theorem 4 propagates the erroneous Lemma 3 inverse and omits $(-1)^{n-i}$ in
  $\Delta^{-\tilde{\alpha}}$; `prodInvMatrix` gives the exact two-sided inverse
  $(\Delta^{\tilde{\alpha}})^{-1} (B^{r,s})^{-1} \Lambda^{-1}$.
-/

public section

open Filter Topology Finset SequenceSpace DiscreteFractional

namespace Papers.arxiv_2012_07364

/-! ### Section 1: Fractional Difference Matrix $\Delta^{\tilde{\alpha}}$ and Lemma 1 -/

/-- The fractional-order difference triangle $\Delta^{\tilde{\alpha}}$, defined entrywise by
`cesaroKernel (-α) (n - k)` for `k ≤ n` and `0` for `n < k`. -/
noncomputable def fracDiffMatrix (α : ℝ) : ℕ → ℕ → ℝ :=
  fun n k ↦ if k ≤ n then cesaroKernel (-α) (n - k) else 0

theorem fracDiffMatrix_def (α : ℝ) :
    fracDiffMatrix α = fun n k ↦ if k ≤ n then cesaroKernel (-α) (n - k) else 0 := (rfl)

@[simp]
theorem fracDiffMatrix_apply_of_le (α : ℝ) {n k : ℕ} (h : k ≤ n) :
    fracDiffMatrix α n k = cesaroKernel (-α) (n - k) := by
  simp [fracDiffMatrix, h]

@[simp]
theorem fracDiffMatrix_apply_of_gt (α : ℝ) {n k : ℕ} (h : n < k) :
    fracDiffMatrix α n k = 0 := by
  simp [fracDiffMatrix, not_le.mpr h]

theorem fracDiffMatrix_diag (α : ℝ) (n : ℕ) : fracDiffMatrix α n n = 1 := by
  simp

/-- `fracDiffMatrix α` is lower-triangular. -/
theorem isLowerTriangularMatrix_fracDiffMatrix (α : ℝ) :
    IsLowerTriangularMatrix (fracDiffMatrix α) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ fracDiffMatrix_apply_of_gt α h

/-- `fracDiffMatrix α` is a triangle matrix for every real order `α : ℝ`. -/
theorem isTriangleMatrix_fracDiffMatrix (α : ℝ) : IsTriangleMatrix (fracDiffMatrix α) :=
  (isTriangleMatrix_def _).2 ⟨isLowerTriangularMatrix_fracDiffMatrix α, fun n ↦ by simp⟩

private lemma gamma_add_one_eq_prod_sub (α : ℝ) (j : ℕ)
    (hG : Real.Gamma (α - (j : ℝ) + 1) ≠ 0) :
    Real.Gamma (α + 1) = (∏ m ∈ range j, (α - (m : ℝ))) * Real.Gamma (α - (j : ℝ) + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : Real.Gamma (α - (j : ℝ) + 1) =
        (α - (j : ℝ)) * Real.Gamma (α - ((j + 1 : ℕ) : ℝ) + 1) := by
      have hne : α - ((j + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
        intro h0
        apply hG
        rw [h0, Real.Gamma_zero]
      have heq : α - ((j + 1 : ℕ) : ℝ) + 1 + 1 = α - (j : ℝ) + 1 := by push_cast; ring
      rw [← heq, Real.Gamma_add_one hne]
      push_cast; ring
    have hGj : Real.Gamma (α - (j : ℝ) + 1) ≠ 0 := by
      rw [hstep]
      exact mul_ne_zero (fun h0 ↦ hG (by
        have h1 : α - ((j + 1 : ℕ) : ℝ) + 1 = 0 := by push_cast; linarith
        rw [h1, Real.Gamma_zero])) hG
    rw [ih hGj, hstep, prod_range_succ]
    ring

/-- Euler Gamma-function representation of `(Δ^{\tilde{\alpha}})_{nk}` matching Equation (1.1)
whenever `Γ(α - (n - k) + 1) ≠ 0`. -/
theorem fracDiffMatrix_eq_gamma_div (α : ℝ) {n k : ℕ} (hkn : k ≤ n)
    (hG : Real.Gamma (α - ((n - k : ℕ) : ℝ) + 1) ≠ 0) :
    fracDiffMatrix α n k =
      (-1 : ℝ) ^ (n - k) * Real.Gamma (α + 1) /
        ((Nat.factorial (n - k) : ℝ) * Real.Gamma (α - ((n - k : ℕ) : ℝ) + 1)) := by
  set j := n - k
  rw [fracDiffMatrix_apply_of_le α hkn, cesaroKernel_eq_prod_range,
    gamma_add_one_eq_prod_sub α j hG]
  have hprod : ∏ m ∈ range j, (-α + (m : ℝ)) = (-1 : ℝ) ^ j * ∏ m ∈ range j, (α - (m : ℝ)) := by
    have hterm : ∀ m ∈ range j, (-α + (m : ℝ)) = (-1 : ℝ) * (α - (m : ℝ)) := fun m _ ↦ by ring
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_range]
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hprod]
  dsimp only [j] at hfac ⊢
  field_simp [hfac, hG]
  exact (mul_div_cancel_right₀ _ hG).symm

/-- The inverse fractional-order difference triangle $\Delta^{-\tilde{\alpha}}$ (Lemma 1). -/
noncomputable def fracDiffInvMatrix (α : ℝ) : ℕ → ℕ → ℝ :=
  fracDiffMatrix (-α)

theorem fracDiffInvMatrix_def (α : ℝ) : fracDiffInvMatrix α = fracDiffMatrix (-α) := (rfl)

@[simp]
theorem fracDiffInvMatrix_apply_of_le (α : ℝ) {n k : ℕ} (h : k ≤ n) :
    fracDiffInvMatrix α n k = cesaroKernel α (n - k) := by
  simp [fracDiffInvMatrix, h]

@[simp]
theorem fracDiffInvMatrix_apply_of_gt (α : ℝ) {n k : ℕ} (h : n < k) :
    fracDiffInvMatrix α n k = 0 :=
  fracDiffMatrix_apply_of_gt (-α) h

/-- **Lemma 1 (right inverse)**: `Δ^α * Δ^{-α} = I`. -/
theorem triMatrixMul_fracDiffMatrix_inv_right (α : ℝ) :
    triMatrixMul (fracDiffMatrix α) (fracDiffInvMatrix α) = idMatrix := by
  ext n k
  rw [triMatrixMul_apply, idMatrix_apply]
  by_cases hkn : k ≤ n
  · have hsplit : ∑ j ∈ range (n + 1), fracDiffMatrix α n j * fracDiffInvMatrix α j k =
        ∑ m ∈ range (n - k + 1), cesaroKernel (-α) ((n - k) - m) * cesaroKernel α m := by
      have hzero : ∀ j ∈ range (n + 1), j ∉ Icc k n →
          fracDiffMatrix α n j * fracDiffInvMatrix α j k = 0 := by
        intro j _ hj
        simp only [mem_Icc, not_and_or, not_le] at hj
        rcases hj with hjk | hnj
        · rw [fracDiffInvMatrix_apply_of_gt α hjk, mul_zero]
        · rw [fracDiffMatrix_apply_of_gt α hnj, zero_mul]
      rw [← sum_subset (fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)) hzero]
      refine sum_nbij (fun j ↦ j - k) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨hkj, hjn⟩ := mem_Icc.mp hj
        exact mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        change j₁ - k = j₂ - k at heq
        have h1 := (mem_Icc.mp hj₁).1
        have h2 := (mem_Icc.mp hj₂).1
        omega
      · intro m hm
        have hm' := mem_range.mp hm
        refine ⟨m + k, mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro j hj
        obtain ⟨hkj, hjn⟩ := mem_Icc.mp hj
        rw [fracDiffMatrix_apply_of_le α hjn, fracDiffInvMatrix_apply_of_le α hkj]
        congr 2
        omega
    rw [hsplit]
    have hcancel := sum_range_cesaroKernel_neg_cancel (-α) (n - k)
    rw [neg_neg] at hcancel
    rw [hcancel]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hsub : n - k ≠ 0 := by omega
      simp [hnk, hsub]
  · rw [ite_eq_right (by omega)]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hjk : j < k := by omega
    rw [fracDiffInvMatrix_apply_of_gt α hjk, mul_zero]

/-- **Lemma 1 (left inverse)**: `Δ^{-α} * Δ^α = I`. -/
theorem triMatrixMul_fracDiffMatrix_inv_left (α : ℝ) :
    triMatrixMul (fracDiffInvMatrix α) (fracDiffMatrix α) = idMatrix := by
  simpa [fracDiffInvMatrix] using triMatrixMul_fracDiffMatrix_inv_right (-α)

/-- **Lemma 1 (unique triangular inverse)**: `triMatrixInv (Δ^α) = Δ^{-α}`. -/
theorem triMatrixInv_fracDiffMatrix (α : ℝ) :
    triMatrixInv (fracDiffMatrix α) = fracDiffInvMatrix α :=
  ((isTriangleMatrix_fracDiffMatrix α).eq_triMatrixInv_of_matrixTransform_right fun x ↦ by
    rw [fracDiffInvMatrix_def,
      (isLowerTriangularMatrix_fracDiffMatrix α).matrixTransform_comp
        (isLowerTriangularMatrix_fracDiffMatrix (-α)),
      ← fracDiffInvMatrix_def, triMatrixMul_fracDiffMatrix_inv_right,
      matrixTransform_idMatrix]).symm

/-! ### Section 2: Binomial Matrix $B^{r,s}$ and Lemma 2 -/

/-- The binomial matrix $B^{r,s} = (b_{nk}^{r,s})$ for parameters `r s : ℝ`. -/
noncomputable def binomialMatrix (r s : ℝ) : ℕ → ℕ → ℝ :=
  fun n k ↦ if k ≤ n then (s + r)⁻¹ ^ n * (Nat.choose n k : ℝ) * s ^ (n - k) * r ^ k else 0

theorem binomialMatrix_def (r s : ℝ) :
    binomialMatrix r s =
      fun n k ↦ if k ≤ n then (s + r)⁻¹ ^ n * (Nat.choose n k : ℝ) * s ^ (n - k) * r ^ k else 0 :=
  (rfl)

@[simp]
theorem binomialMatrix_apply_of_le (r s : ℝ) {n k : ℕ} (h : k ≤ n) :
    binomialMatrix r s n k = (s + r)⁻¹ ^ n * (Nat.choose n k : ℝ) * s ^ (n - k) * r ^ k := by
  simp [binomialMatrix, h]

@[simp]
theorem binomialMatrix_apply_of_gt (r s : ℝ) {n k : ℕ} (h : n < k) :
    binomialMatrix r s n k = 0 := by
  simp [binomialMatrix, not_le.mpr h]

/-- `binomialMatrix r s` is lower-triangular. -/
theorem isLowerTriangularMatrix_binomialMatrix (r s : ℝ) :
    IsLowerTriangularMatrix (binomialMatrix r s) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ binomialMatrix_apply_of_gt r s h

/-- `binomialMatrix r s` is a triangle matrix whenever `r ≠ 0` and `r + s ≠ 0`. -/
theorem isTriangleMatrix_binomialMatrix {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) :
    IsTriangleMatrix (binomialMatrix r s) := by
  refine (isTriangleMatrix_def _).2 ⟨isLowerTriangularMatrix_binomialMatrix r s, fun n ↦ ?_⟩
  rw [binomialMatrix_apply_of_le r s le_rfl, Nat.choose_self, Nat.sub_self]
  simp only [Nat.cast_one, mul_one, pow_zero]
  exact mul_ne_zero (pow_ne_zero n (inv_ne_zero (by rwa [add_comm]))) (pow_ne_zero n hr)

/-- The inverse binomial matrix $(B^{r,s})^{-1}$ (Lemma 2). -/
noncomputable def binomialInvMatrix (r s : ℝ) : ℕ → ℕ → ℝ :=
  fun n k ↦
    if k ≤ n then
      (-1 : ℝ) ^ (n - k) * (s + r) ^ k * (Nat.choose n k : ℝ) * s ^ (n - k) * r⁻¹ ^ n
    else 0

theorem binomialInvMatrix_def (r s : ℝ) :
    binomialInvMatrix r s = fun n k ↦
      if k ≤ n then
        (-1 : ℝ) ^ (n - k) * (s + r) ^ k * (Nat.choose n k : ℝ) * s ^ (n - k) * r⁻¹ ^ n
      else 0 := (rfl)

@[simp]
theorem binomialInvMatrix_apply_of_le (r s : ℝ) {n k : ℕ} (h : k ≤ n) :
    binomialInvMatrix r s n k =
      (-1 : ℝ) ^ (n - k) * (s + r) ^ k * (Nat.choose n k : ℝ) * s ^ (n - k) * r⁻¹ ^ n := by
  simp [binomialInvMatrix, h]

@[simp]
theorem binomialInvMatrix_apply_of_gt (r s : ℝ) {n k : ℕ} (h : n < k) :
    binomialInvMatrix r s n k = 0 := by
  simp [binomialInvMatrix, not_le.mpr h]

/-- `binomialInvMatrix r s` is lower-triangular. -/
theorem isLowerTriangularMatrix_binomialInvMatrix (r s : ℝ) :
    IsLowerTriangularMatrix (binomialInvMatrix r s) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ binomialInvMatrix_apply_of_gt r s h

/-- **Lemma 2 (right inverse)**: `B^{r,s} * (B^{r,s})^{-1} = I` for `r ≠ 0` and `r + s ≠ 0`. -/
theorem triMatrixMul_binomialMatrix_inv_right {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) :
    triMatrixMul (binomialMatrix r s) (binomialInvMatrix r s) = idMatrix := by
  have hsr : s + r ≠ 0 := by rwa [add_comm]
  ext n k
  rw [triMatrixMul_apply, idMatrix_apply]
  by_cases hkn : k ≤ n
  · have hzero : ∀ j ∈ range (n + 1), j ∉ Icc k n →
        binomialMatrix r s n j * binomialInvMatrix r s j k = 0 := by
      intro j _ hj
      simp only [mem_Icc, not_and_or, not_le] at hj
      rcases hj with hjk | hnj
      · rw [binomialInvMatrix_apply_of_gt r s hjk, mul_zero]
      · rw [binomialMatrix_apply_of_gt r s hnj, zero_mul]
    rw [← sum_subset (fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)) hzero]
    have hterm : ∀ j ∈ Icc k n,
        binomialMatrix r s n j * binomialInvMatrix r s j k =
          ((s + r)⁻¹ ^ n * (s + r) ^ k * (Nat.choose n k : ℝ) * s ^ (n - k)) *
            ((Nat.choose (n - k) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k)) := by
      intro j hj
      obtain ⟨hkj, hjn⟩ := mem_Icc.mp hj
      rw [binomialMatrix_apply_of_le r s hjn, binomialInvMatrix_apply_of_le r s hkj]
      have hchoose : (Nat.choose n j : ℝ) * (Nat.choose j k : ℝ) =
          (Nat.choose n k : ℝ) * (Nat.choose (n - k) (j - k) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := n) (k := j) (s := k) hkj
      have hr_cancel : r ^ j * r⁻¹ ^ j = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hr, one_pow]
      have hs_pow : s ^ (n - j) * s ^ (j - k) = s ^ (n - k) := by
        rw [← pow_add, Nat.sub_add_sub_cancel hjn hkj]
      calc
        ((s + r)⁻¹ ^ n * (Nat.choose n j : ℝ) * s ^ (n - j) * r ^ j) *
            ((-1 : ℝ) ^ (j - k) * (s + r) ^ k * (Nat.choose j k : ℝ) * s ^ (j - k) * r⁻¹ ^ j)
            = ((s + r)⁻¹ ^ n * (s + r) ^ k * ((Nat.choose n j : ℝ) * (Nat.choose j k : ℝ)) *
                (s ^ (n - j) * s ^ (j - k))) * (r ^ j * r⁻¹ ^ j) * (-1 : ℝ) ^ (j - k) := by
              ring
        _ = ((s + r)⁻¹ ^ n * (s + r) ^ k * (Nat.choose n k : ℝ) * s ^ (n - k)) *
              ((Nat.choose (n - k) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k)) := by
            rw [hchoose, hs_pow, hr_cancel, mul_one]; ring
    rw [sum_congr rfl hterm, ← mul_sum]
    have hreindex : ∑ j ∈ Icc k n, (Nat.choose (n - k) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k) =
        ∑ m ∈ range (n - k + 1), (Nat.choose (n - k) m : ℝ) * (-1 : ℝ) ^ m := by
      refine sum_nbij (fun j ↦ j - k) ?_ ?_ ?_ ?_
      · intro j hj; exact mem_range.mpr (by have := mem_Icc.mp hj; omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        change j₁ - k = j₂ - k at heq
        have h1 := (mem_Icc.mp hj₁).1
        have h2 := (mem_Icc.mp hj₂).1
        omega
      · intro m hm
        have hm' := mem_range.mp hm
        refine ⟨m + k, mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro _ _; rfl
    rw [hreindex]
    have hbinom : ∑ m ∈ range (n - k + 1), (Nat.choose (n - k) m : ℝ) * (-1 : ℝ) ^ m =
        ((-1 : ℝ) + 1) ^ (n - k) := by
      simpa [mul_comm] using (add_pow (-1 : ℝ) 1 (n - k)).symm
    rw [hbinom, neg_add_cancel]
    by_cases hnk : n = k
    · subst hnk
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, ↓reduceIte]
      rw [← mul_pow, inv_mul_cancel₀ hsr, one_pow]
    · have hsub : n - k ≠ 0 := by omega
      simp [hnk, zero_pow hsub]
  · rw [ite_eq_right (by omega)]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hjk : j < k := by omega
    rw [binomialInvMatrix_apply_of_gt r s hjk, mul_zero]

/-- **Lemma 2 (unique triangular inverse)**: `triMatrixInv (B^{r,s}) = (B^{r,s})^{-1}`. -/
theorem triMatrixInv_binomialMatrix {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) :
    triMatrixInv (binomialMatrix r s) = binomialInvMatrix r s :=
  ((isTriangleMatrix_binomialMatrix hr hrs).eq_triMatrixInv_of_matrixTransform_right fun x ↦ by
    rw [(isLowerTriangularMatrix_binomialMatrix r s).matrixTransform_comp
        (isLowerTriangularMatrix_binomialInvMatrix r s),
      triMatrixMul_binomialMatrix_inv_right hr hrs, matrixTransform_idMatrix]).symm

/-- **Lemma 2 (left inverse)**: `(B^{r,s})^{-1} * B^{r,s} = I`. -/
theorem triMatrixMul_binomialMatrix_inv_left {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) :
    triMatrixMul (binomialInvMatrix r s) (binomialMatrix r s) = idMatrix := by
  rw [← triMatrixInv_binomialMatrix hr hrs]
  exact (isTriangleMatrix_binomialMatrix hr hrs).triMatrixMul_triMatrixInv_left

/-! ### Section 3: Weighted Mean Matrix $\Lambda$ and Repaired Lemma 3 -/

/-- Forward difference `λ_k - λ_{k-1}` with standard convention `λ_{-1} = 0`. -/
def lamDiff (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => lam 0
  | k + 1 => lam (k + 1) - lam k

@[simp]
theorem lamDiff_zero (lam : ℕ → ℝ) : lamDiff lam 0 = lam 0 := (rfl)

@[simp]
theorem lamDiff_succ (lam : ℕ → ℝ) (k : ℕ) : lamDiff lam (k + 1) = lam (k + 1) - lam k := (rfl)

/-- A strictly increasing sequence of positive real numbers `0 < λ_0 < λ_1 < …`. -/
def IsStrictlyIncreasingPosSeq (lam : ℕ → ℝ) : Prop :=
  0 < lam 0 ∧ StrictMono lam

theorem isStrictlyIncreasingPosSeq_def (lam : ℕ → ℝ) :
    IsStrictlyIncreasingPosSeq lam ↔ 0 < lam 0 ∧ StrictMono lam := Iff.rfl

/-- A Mursaleen–Noman sequence: strictly increasing positive reals tending to `+∞`. -/
def IsMursaleenNomanSeq (lam : ℕ → ℝ) : Prop :=
  IsStrictlyIncreasingPosSeq lam ∧ Tendsto lam atTop atTop

theorem isMursaleenNomanSeq_def (lam : ℕ → ℝ) :
    IsMursaleenNomanSeq lam ↔ IsStrictlyIncreasingPosSeq lam ∧ Tendsto lam atTop atTop := Iff.rfl

theorem IsStrictlyIncreasingPosSeq.lam_pos {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) (n : ℕ) : 0 < lam n := by
  cases n with
  | zero => exact hlam.1
  | succ n => exact hlam.1.trans (hlam.2 (Nat.succ_pos n))

theorem IsStrictlyIncreasingPosSeq.lamDiff_pos {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) (k : ℕ) : 0 < lamDiff lam k := by
  cases k with
  | zero => exact hlam.1
  | succ k => exact sub_pos.mpr (hlam.2 (Nat.lt_succ_self k))

/-- The Mursaleen–Noman weighted mean matrix $\Lambda = (\lambda_{nk})$. -/
noncomputable def lambdaMatrix (lam : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun n k ↦ if k ≤ n then lamDiff lam k / lam n else 0

theorem lambdaMatrix_def (lam : ℕ → ℝ) :
    lambdaMatrix lam = fun n k ↦ if k ≤ n then lamDiff lam k / lam n else 0 := (rfl)

@[simp]
theorem lambdaMatrix_apply_of_le (lam : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    lambdaMatrix lam n k = lamDiff lam k / lam n := by
  simp [lambdaMatrix, h]

@[simp]
theorem lambdaMatrix_apply_of_gt (lam : ℕ → ℝ) {n k : ℕ} (h : n < k) :
    lambdaMatrix lam n k = 0 := by
  simp [lambdaMatrix, not_le.mpr h]

/-- `lambdaMatrix lam` is lower-triangular. -/
theorem isLowerTriangularMatrix_lambdaMatrix (lam : ℕ → ℝ) :
    IsLowerTriangularMatrix (lambdaMatrix lam) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ lambdaMatrix_apply_of_gt lam h

/-- `lambdaMatrix lam` is a triangle matrix whenever `0 < λ_0 < λ_1 < …`. -/
theorem isTriangleMatrix_lambdaMatrix {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam) :
    IsTriangleMatrix (lambdaMatrix lam) := by
  refine (isTriangleMatrix_def _).2 ⟨isLowerTriangularMatrix_lambdaMatrix lam, fun n ↦ ?_⟩
  rw [lambdaMatrix_apply_of_le lam le_rfl]
  exact div_ne_zero (hlam.lamDiff_pos n).ne' (hlam.lam_pos n).ne'

/-- The exact bidiagonal two-sided inverse $\Lambda^{-1}$ (repaired Lemma 3). -/
noncomputable def lambdaInvMatrix (lam : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun n k ↦
    if k = n then lam n / lamDiff lam n
    else if k + 1 = n then -(lam k / lamDiff lam n)
    else 0

theorem lambdaInvMatrix_def (lam : ℕ → ℝ) :
    lambdaInvMatrix lam = fun n k ↦
      if k = n then lam n / lamDiff lam n
      else if k + 1 = n then -(lam k / lamDiff lam n)
      else 0 := (rfl)

@[simp]
theorem lambdaInvMatrix_diag (lam : ℕ → ℝ) (n : ℕ) :
    lambdaInvMatrix lam n n = lam n / lamDiff lam n := by
  simp [lambdaInvMatrix]

@[simp]
theorem lambdaInvMatrix_subdiag (lam : ℕ → ℝ) (k : ℕ) :
    lambdaInvMatrix lam (k + 1) k = -(lam k / lamDiff lam (k + 1)) := by
  simp [lambdaInvMatrix]

theorem lambdaInvMatrix_apply_of_ne (lam : ℕ → ℝ) {n k : ℕ} (h1 : k ≠ n) (h2 : k + 1 ≠ n) :
    lambdaInvMatrix lam n k = 0 := by
  simp [lambdaInvMatrix, h1, h2]

/-- `lambdaInvMatrix lam` is lower-triangular. -/
theorem isLowerTriangularMatrix_lambdaInvMatrix (lam : ℕ → ℝ) :
    IsLowerTriangularMatrix (lambdaInvMatrix lam) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦
    lambdaInvMatrix_apply_of_ne lam (by omega) (by omega)

/-- **Repaired Lemma 3 (right inverse)**: `Λ * Λ^{-1} = I`. -/
theorem triMatrixMul_lambdaMatrix_inv_right {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) :
    triMatrixMul (lambdaMatrix lam) (lambdaInvMatrix lam) = idMatrix := by
  ext n k
  rw [triMatrixMul_apply, idMatrix_apply]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [lambdaInvMatrix_apply_of_ne lam (by omega) (by omega), mul_zero]
  · rw [ite_eq_left rfl, sum_eq_single n]
    · rw [lambdaMatrix_apply_of_le lam le_rfl, lambdaInvMatrix_diag, div_mul_div_comm,
        mul_comm (lamDiff lam n),
        div_self (mul_ne_zero (hlam.lam_pos n).ne' (hlam.lamDiff_pos n).ne')]
    · intro j hj hjn
      have hjn' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [lambdaInvMatrix_apply_of_ne lam (Ne.symm hjn) (by omega), mul_zero]
    · intro hn; exact (hn (mem_range.mpr (Nat.lt_succ_self n))).elim
  · rw [ite_eq_right hgt.ne']
    have hzero : ∀ j ∈ range (n + 1), j ∉ ({k, k + 1} : Finset ℕ) →
        lambdaMatrix lam n j * lambdaInvMatrix lam j k = 0 := by
      intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      rw [lambdaInvMatrix_apply_of_ne lam (Ne.symm hj.1) (Ne.symm hj.2), mul_zero]
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ range (n + 1) := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      exact mem_range.mpr (by omega)
    rw [← sum_subset hsub hzero, sum_pair (by omega),
      lambdaMatrix_apply_of_le lam hgt.le, lambdaMatrix_apply_of_le lam (by omega),
      lambdaInvMatrix_diag, lambdaInvMatrix_subdiag]
    have hd1 : lamDiff lam k ≠ 0 := (hlam.lamDiff_pos k).ne'
    have hd2 : lamDiff lam (k + 1) ≠ 0 := (hlam.lamDiff_pos (k + 1)).ne'
    field_simp [hd1, hd2]
    ring

/-- **Repaired Lemma 3 (unique triangular inverse)**: `triMatrixInv Λ = Λ^{-1}`. -/
theorem triMatrixInv_lambdaMatrix {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam) :
    triMatrixInv (lambdaMatrix lam) = lambdaInvMatrix lam :=
  ((isTriangleMatrix_lambdaMatrix hlam).eq_triMatrixInv_of_matrixTransform_right fun x ↦ by
    rw [(isLowerTriangularMatrix_lambdaMatrix lam).matrixTransform_comp
        (isLowerTriangularMatrix_lambdaInvMatrix lam),
      triMatrixMul_lambdaMatrix_inv_right hlam, matrixTransform_idMatrix]).symm

/-- **Repaired Lemma 3 (left inverse)**: `Λ^{-1} * Λ = I`. -/
theorem triMatrixMul_lambdaMatrix_inv_left {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) :
    triMatrixMul (lambdaInvMatrix lam) (lambdaMatrix lam) = idMatrix := by
  rw [← triMatrixInv_lambdaMatrix hlam]
  exact (isTriangleMatrix_lambdaMatrix hlam).triMatrixMul_triMatrixInv_left

/-! ### Section 4: Product Matrix $\Lambda B^{r,s} \Delta^{\tilde{\alpha}}$ and Theorem 4 -/

/-- The triple product triangle matrix $\Lambda B^{r,s} \Delta^{\tilde{\alpha}}$. -/
noncomputable def prodMatrix (lam : ℕ → ℝ) (r s α : ℝ) : ℕ → ℕ → ℝ :=
  triMatrixMul (lambdaMatrix lam) (triMatrixMul (binomialMatrix r s) (fracDiffMatrix α))

theorem prodMatrix_def (lam : ℕ → ℝ) (r s α : ℝ) :
    prodMatrix lam r s α =
      triMatrixMul (lambdaMatrix lam) (triMatrixMul (binomialMatrix r s) (fracDiffMatrix α)) :=
  (rfl)

/-- `prodMatrix lam r s α` is lower-triangular. -/
theorem isLowerTriangularMatrix_prodMatrix (lam : ℕ → ℝ) (r s α : ℝ) :
    IsLowerTriangularMatrix (prodMatrix lam r s α) :=
  ((isLowerTriangularMatrix_fracDiffMatrix α).triMatrixMul
    (binomialMatrix r s)).triMatrixMul (lambdaMatrix lam)

/-- `prodMatrix lam r s α` is a triangle matrix whenever `0 < λ_0 < λ_1 < …`, `r ≠ 0`, and
`r + s ≠ 0`. -/
theorem isTriangleMatrix_prodMatrix {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    IsTriangleMatrix (prodMatrix lam r s α) :=
  (isTriangleMatrix_lambdaMatrix hlam).triMatrixMul
    ((isTriangleMatrix_binomialMatrix hr hrs).triMatrixMul (isTriangleMatrix_fracDiffMatrix α))

/-- Explicit double-sum entry formula for `(Λ B^{r,s} Δ^{\tilde{\alpha}})_{nk}`. -/
theorem prodMatrix_apply_eq_sum (lam : ℕ → ℝ) (r s α : ℝ) (n k : ℕ) :
    prodMatrix lam r s α n k =
      ∑ i ∈ Icc k n, (lamDiff lam i / lam n) *
        ∑ j ∈ Icc k i,
          ((s + r)⁻¹ ^ i * (Nat.choose i j : ℝ) * s ^ (i - j) * r ^ j) *
            cesaroKernel (-α) (j - k) := by
  rw [prodMatrix_def, triMatrixMul_apply]
  have houter : ∀ i ∈ range (n + 1), i ∉ Icc k n →
      lambdaMatrix lam n i * triMatrixMul (binomialMatrix r s) (fracDiffMatrix α) i k = 0 := by
    intro i _ hi
    simp only [mem_Icc, not_and_or, not_le] at hi
    rcases hi with hik | hni
    · rw [(isLowerTriangularMatrix_def _).1
        ((isLowerTriangularMatrix_fracDiffMatrix α).triMatrixMul (binomialMatrix r s)) i k hik,
        mul_zero]
    · rw [lambdaMatrix_apply_of_gt lam hni, zero_mul]
  rw [← sum_subset (fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)) houter]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hki, hin⟩ := mem_Icc.mp hi
  rw [lambdaMatrix_apply_of_le lam hin, triMatrixMul_apply]
  congr 1
  have hinner : ∀ j ∈ range (i + 1), j ∉ Icc k i →
      binomialMatrix r s i j * fracDiffMatrix α j k = 0 := by
    intro j _ hj
    simp only [mem_Icc, not_and_or, not_le] at hj
    rcases hj with hjk | hij
    · rw [fracDiffMatrix_apply_of_gt α hjk, mul_zero]
    · rw [binomialMatrix_apply_of_gt r s hij, zero_mul]
  rw [← sum_subset (fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)) hinner]
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hkj, hji⟩ := mem_Icc.mp hj
  rw [binomialMatrix_apply_of_le r s hji, fracDiffMatrix_apply_of_le α hkj]

/-- Leading `(0, 0)` entry of `prodMatrix` matching display `(*)`. -/
theorem prodMatrix_zero_zero (lam : ℕ → ℝ) (r s α : ℝ) :
    prodMatrix lam r s α 0 0 = lamDiff lam 0 / lam 0 := by
  rw [prodMatrix_apply_eq_sum]
  simp

/-- Leading `(1, 0)` entry of `prodMatrix` matching display `(*)`. -/
theorem prodMatrix_one_zero (lam : ℕ → ℝ) (r s α : ℝ) :
    prodMatrix lam r s α 1 0 =
      (lamDiff lam 0 / lam 1) + (lamDiff lam 1 / lam 1) * (s + r)⁻¹ * (s - α * r) := by
  rw [prodMatrix_apply_eq_sum, sum_Icc_succ_top (Nat.zero_le 1)]
  simp only [Icc_self, sum_singleton, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    mul_one, cesaroKernel_zero_right]
  rw [sum_Icc_succ_top (Nat.zero_le 1)]
  simp only [Icc_self, sum_singleton, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, Nat.sub_self, pow_zero, Nat.choose_self, cesaroKernel_zero_right]
  rw [cesaroKernel_one_right]
  ring

/-- Leading `(1, 1)` entry of `prodMatrix` matching display `(*)`. -/
theorem prodMatrix_one_one (lam : ℕ → ℝ) (r s α : ℝ) :
    prodMatrix lam r s α 1 1 = (lamDiff lam 1 / lam 1) * (s + r)⁻¹ * r := by
  rw [prodMatrix_apply_eq_sum]
  simp [mul_assoc]

/-- Leading `(2, 2)` entry of `prodMatrix` matching display `(*)`. -/
theorem prodMatrix_two_two (lam : ℕ → ℝ) (r s α : ℝ) :
    prodMatrix lam r s α 2 2 = (lamDiff lam 2 / lam 2) * (s + r)⁻¹ ^ 2 * r ^ 2 := by
  rw [prodMatrix_apply_eq_sum]
  simp [mul_assoc]

/-- The exact two-sided inverse matrix $(\Lambda B^{r,s} \Delta^{\tilde{\alpha}})^{-1} =
(\Delta^{\tilde{\alpha}})^{-1} (B^{r,s})^{-1} \Lambda^{-1}$ (repaired Theorem 4). -/
noncomputable def prodInvMatrix (lam : ℕ → ℝ) (r s α : ℝ) : ℕ → ℕ → ℝ :=
  triMatrixMul (fracDiffInvMatrix α) (triMatrixMul (binomialInvMatrix r s) (lambdaInvMatrix lam))

theorem prodInvMatrix_def (lam : ℕ → ℝ) (r s α : ℝ) :
    prodInvMatrix lam r s α =
      triMatrixMul (fracDiffInvMatrix α)
        (triMatrixMul (binomialInvMatrix r s) (lambdaInvMatrix lam)) := (rfl)

/-- `prodInvMatrix lam r s α` is lower-triangular. -/
theorem isLowerTriangularMatrix_prodInvMatrix (lam : ℕ → ℝ) (r s α : ℝ) :
    IsLowerTriangularMatrix (prodInvMatrix lam r s α) :=
  ((isLowerTriangularMatrix_lambdaInvMatrix lam).triMatrixMul
    (binomialInvMatrix r s)).triMatrixMul (fracDiffInvMatrix α)

/-- **Repaired Theorem 4 (right inverse)**:
`(\Lambda B^{r,s} \Delta^{\tilde{\alpha}}) * (\Lambda B^{r,s} \Delta^{\tilde{\alpha}})^{-1} = I`. -/
theorem triMatrixMul_prodMatrix_inv_right {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    triMatrixMul (prodMatrix lam r s α) (prodInvMatrix lam r s α) = idMatrix := by
  let L := lambdaMatrix lam
  let Li := lambdaInvMatrix lam
  let B := binomialMatrix r s
  let Bi := binomialInvMatrix r s
  let D := fracDiffMatrix α
  let Di := fracDiffInvMatrix α
  have hL : IsLowerTriangularMatrix L := isLowerTriangularMatrix_lambdaMatrix lam
  have hLi : IsLowerTriangularMatrix Li := isLowerTriangularMatrix_lambdaInvMatrix lam
  have hB : IsLowerTriangularMatrix B := isLowerTriangularMatrix_binomialMatrix r s
  have hBi : IsLowerTriangularMatrix Bi := isLowerTriangularMatrix_binomialInvMatrix r s
  have hD : IsLowerTriangularMatrix D := isLowerTriangularMatrix_fracDiffMatrix α
  have hDi : IsLowerTriangularMatrix Di := isLowerTriangularMatrix_fracDiffMatrix (-α)
  calc
    triMatrixMul (triMatrixMul L (triMatrixMul B D)) (triMatrixMul Di (triMatrixMul Bi Li))
        = triMatrixMul L (triMatrixMul (triMatrixMul B D)
            (triMatrixMul Di (triMatrixMul Bi Li))) :=
          triMatrixMul_assoc (hD.triMatrixMul B)
    _ = triMatrixMul L (triMatrixMul B (triMatrixMul D
            (triMatrixMul Di (triMatrixMul Bi Li)))) := by
          rw [triMatrixMul_assoc hD]
    _ = triMatrixMul L (triMatrixMul B (triMatrixMul (triMatrixMul D Di)
            (triMatrixMul Bi Li))) := by
          rw [← triMatrixMul_assoc hDi]
    _ = triMatrixMul L (triMatrixMul B (triMatrixMul Bi Li)) := by
          rw [triMatrixMul_fracDiffMatrix_inv_right α, triMatrixMul_id_left]
    _ = triMatrixMul L (triMatrixMul (triMatrixMul B Bi) Li) := by
          rw [← triMatrixMul_assoc hBi]
    _ = triMatrixMul L Li := by
          rw [triMatrixMul_binomialMatrix_inv_right hr hrs, triMatrixMul_id_left]
    _ = idMatrix := triMatrixMul_lambdaMatrix_inv_right hlam

/-- **Repaired Theorem 4 (unique triangular inverse)**:
`triMatrixInv (\Lambda B^{r,s} \Delta^{\tilde{\alpha}}) = (\Delta^{\tilde{\alpha}})^{-1}
(B^{r,s})^{-1} \Lambda^{-1}`. -/
theorem triMatrixInv_prodMatrix {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    triMatrixInv (prodMatrix lam r s α) = prodInvMatrix lam r s α :=
  ((isTriangleMatrix_prodMatrix hlam hr hrs α).eq_triMatrixInv_of_matrixTransform_right
    fun x ↦ by
      rw [(isLowerTriangularMatrix_prodMatrix lam r s α).matrixTransform_comp
          (isLowerTriangularMatrix_prodInvMatrix lam r s α),
        triMatrixMul_prodMatrix_inv_right hlam hr hrs α, matrixTransform_idMatrix]).symm

/-- **Repaired Theorem 4 (left inverse)**:
`(\Lambda B^{r,s} \Delta^{\tilde{\alpha}})^{-1} * (\Lambda B^{r,s} \Delta^{\tilde{\alpha}}) = I`. -/
theorem triMatrixMul_prodMatrix_inv_left {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    triMatrixMul (prodInvMatrix lam r s α) (prodMatrix lam r s α) = idMatrix := by
  rw [← triMatrixInv_prodMatrix hlam hr hrs α]
  exact (isTriangleMatrix_prodMatrix hlam hr hrs α).triMatrixMul_triMatrixInv_left

/-- Explicit double-sum entry formula for `prodInvMatrix lam r s α n k`. -/
theorem prodInvMatrix_apply_eq_sum (lam : ℕ → ℝ) (r s α : ℝ) (n k : ℕ) :
    prodInvMatrix lam r s α n k =
      ∑ j ∈ Icc k n, cesaroKernel α (n - j) *
        ∑ i ∈ Icc k j,
          ((-1 : ℝ) ^ (j - i) * (s + r) ^ i * (Nat.choose j i : ℝ) * s ^ (j - i) * r⁻¹ ^ j) *
            lambdaInvMatrix lam i k := by
  rw [prodInvMatrix_def, triMatrixMul_apply]
  have houter : ∀ j ∈ range (n + 1), j ∉ Icc k n →
      fracDiffInvMatrix α n j *
        triMatrixMul (binomialInvMatrix r s) (lambdaInvMatrix lam) j k = 0 := by
    intro j _ hj
    simp only [mem_Icc, not_and_or, not_le] at hj
    rcases hj with hjk | hnj
    · rw [(isLowerTriangularMatrix_def _).1
        ((isLowerTriangularMatrix_lambdaInvMatrix lam).triMatrixMul
          (binomialInvMatrix r s)) j k hjk,
        mul_zero]
    · rw [fracDiffInvMatrix_apply_of_gt α hnj, zero_mul]
  rw [← sum_subset (fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)) houter]
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hkj, hjn⟩ := mem_Icc.mp hj
  rw [fracDiffInvMatrix_apply_of_le α hjn, triMatrixMul_apply]
  congr 1
  have hinner : ∀ i ∈ range (j + 1), i ∉ Icc k j →
      binomialInvMatrix r s j i * lambdaInvMatrix lam i k = 0 := by
    intro i _ hi
    simp only [mem_Icc, not_and_or, not_le] at hi
    rcases hi with hik | hji
    · rw [lambdaInvMatrix_apply_of_ne lam (by omega) (by omega), mul_zero]
    · rw [binomialInvMatrix_apply_of_gt r s hji, zero_mul]
  rw [← sum_subset (fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)) hinner]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hki, hij⟩ := mem_Icc.mp hi
  rw [binomialInvMatrix_apply_of_le r s hij]

/-- Geometric-calculus matrix $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_G$ obtained by
applying the Grossman–Katz exponential map `x ↦ exp x` entrywise (Section 4, display `(*)`). -/
noncomputable def geomProdMatrix (lam : ℕ → ℝ) (r s α : ℝ) (n k : ℕ) : ℝ :=
  Real.exp (prodMatrix lam r s α n k)

theorem geomProdMatrix_def (lam : ℕ → ℝ) (r s α : ℝ) (n k : ℕ) :
    geomProdMatrix lam r s α n k = Real.exp (prodMatrix lam r s α n k) := (rfl)

@[simp]
theorem geomProdMatrix_apply_of_gt (lam : ℕ → ℝ) (r s α : ℝ) {n k : ℕ} (h : n < k) :
    geomProdMatrix lam r s α n k = 1 := by
  rw [geomProdMatrix_def,
    (isLowerTriangularMatrix_def _).1 (isLowerTriangularMatrix_prodMatrix lam r s α) n k h,
    Real.exp_zero]

end Papers.arxiv_2012_07364
