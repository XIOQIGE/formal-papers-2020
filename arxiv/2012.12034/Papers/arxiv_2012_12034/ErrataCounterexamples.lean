module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Bhunia, Kais Feki, Kallol Paul,
   "Numerical radius inequalities for products and sums of semi-Hilbertian space operators",
   arXiv:2012.12034v1, https://arxiv.org/abs/2012.12034. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12034.ProductInequalities
public import Papers.arxiv_2012_12034.SumInequalities
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexamples to Theorem 2.9 & Corollary 2.10 and Intended-Domain Non-Vacuity

This module provides explicit finite-dimensional operator witnesses on
`EuclideanSpace ℂ (Fin 2)` for `arXiv:2012.12034v1` (*Numerical radius inequalities for products
and sums of semi-Hilbertian space operators*, by Pintu Bhunia, Kais Feki, and Kallol Paul):

1. **Counterexample to Corollary 2.10** (`\label{c}`, `main.tex:493-496`,
   `counterexample_corollary_2_10`): with $T = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \ge 0$
   ($\|T\| = 2$) and $S = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ ($\omega(S) = \frac{1}{2}$),
   we have $\|T\| \omega(S) = 1 < \frac{6}{5} \le \min\{\omega(TS), \omega(ST)\}$.
2. **Counterexample to Theorem 2.9** (`\label{theo3prod}`, `main.tex:459-470`,
   `counterexample_theorem_2_9`): with $A = \mathrm{diag}(2, 1) \ge 0$ ($A \neq 0, I$),
   $T = \begin{pmatrix} 1/2 & 1/2 \\ 1 & 1 \end{pmatrix}$ ($A$-positive, $\|T\|_A \le \frac{3}{2}$),
   and $S = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ ($\omega_A(S) \le \frac{\sqrt{2}}{2}$),
   we have $\|T\|_A \omega_A(S) \le \frac{3\sqrt{2}}{4} < \frac{4 + \sqrt{2}}{5} \le \omega_A(TS)$
   and $\|T\|_A \omega_A(S) \le \frac{3\sqrt{2}}{4} < \frac{4 + 2\sqrt{2}}{5} \le \omega_A(ST)$.
3. **Counterexample to the proof step at `main.tex:481`** (`counterexample_shift_norm_step`):
   for $T = \mathrm{diag}(1, 0) \ge 0$ ($\|T\| = 1$) and $\alpha = 1$,
   $\|T - \alpha \|T\| I\| = 1 \neq (1 - \alpha)\|T\| = 0$.
4. **Intended-domain joint non-vacuity witness** (`intended_domain_nonvacuity_witness`):
   exhibits non-scalar, non-commuting, non-selfadjoint operators $A, T, S$ with $0 \le A$,
   $A \neq 0$, $A \neq I$, $T, S \in \mathcal{B}_A(\mathcal{H})$, $T^{\sharp_A} \neq T^*$, and
   $TS \neq ST$, verifying that the hypotheses of the main theorems are jointly inhabited on
   non-degenerate semi-Hilbertian operators.

## Main declarations

- `Papers.«arxiv-2012.12034».counterexample_corollary_2_10`: disproof of Corollary 2.10
  (`\label{c}`).
- `Papers.«arxiv-2012.12034».counterexample_theorem_2_9`: disproof of Theorem 2.9
  (`\label{theo3prod}`).
- `Papers.«arxiv-2012.12034».counterexample_shift_norm_step`: disproof of `main.tex:481`.
- `Papers.«arxiv-2012.12034».intended_domain_nonvacuity_witness`: non-degenerate joint witness.
-/

@[expose] public section

namespace Papers.arxiv_2012_12034

open scoped ComplexConjugate InnerProduct InnerProductSpace
open Complex ContinuousLinearMap

section FinTwoHelpers

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private noncomputable def mat2 (a b c d : ℂ) : E2 →L[ℂ] E2 :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)).toContinuousLinearMap

private theorem mat2_apply_zero (a b c d : ℂ) (x : E2) :
    mat2 a b c d x 0 = a * x 0 + b * x 1 := by
  simp [mat2, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem mat2_apply_one (a b c d : ℂ) (x : E2) :
    mat2 a b c d x 1 = c * x 0 + d * x 1 := by
  simp [mat2, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem inner_mat2_right (a b c d : ℂ) (x y : E2) :
    ⟪x, mat2 a b c d y⟫_ℂ =
      (a * y 0 + b * y 1) * conj (x 0) + (c * y 0 + d * y 1) * conj (x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, mat2_apply_zero, mat2_apply_one]

private theorem inner_mat2_left (a b c d : ℂ) (x y : E2) :
    ⟪mat2 a b c d x, y⟫_ℂ =
      y 0 * conj (a * x 0 + b * x 1) + y 1 * conj (c * x 0 + d * x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, mat2_apply_zero, mat2_apply_one]

private theorem conj_mul_self_eq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl

private theorem norm_sq_E2 (x : E2) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Pi.star_apply, Pi.star_apply, mul_comm (x 0), mul_comm (x 1)]
  simp only [RCLike.star_def, RCLike.conj_mul]
  simp [sq]

private theorem mat2_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ ∘L mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext x i
  fin_cases i
  · simp only [comp_apply, Fin.zero_eta, Fin.isValue, mat2_apply_zero, mat2_apply_one]
    ring
  · simp only [comp_apply, Fin.mk_one, Fin.isValue, mat2_apply_zero, mat2_apply_one]
    ring

private noncomputable def vec2 (z₀ z₁ : ℂ) : E2 :=
  WithLp.toLp 2 ![z₀, z₁]

@[simp]
private theorem vec2_zero (z₀ z₁ : ℂ) : vec2 z₀ z₁ 0 = z₀ := rfl

@[simp]
private theorem vec2_one (z₀ z₁ : ℂ) : vec2 z₀ z₁ 1 = z₁ := rfl

end FinTwoHelpers

section CounterexamplesAndWitnesses

/-- **Counterexample to Corollary 2.10** (`\label{c}`, `main.tex:493-496`):
There exist $T, S \in \mathcal{B}(\mathbb{C}^2)$ with $T \ge 0$ such that
$\|T\| \omega(S) < \omega(TS)$ and $\|T\| \omega(S) < \omega(ST)$. -/
theorem counterexample_corollary_2_10 :
    ∃ T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T.IsPositive ∧
        ‖T‖ * S.numericalRadius < (T ∘L S).numericalRadius ∧
        ‖T‖ * S.numericalRadius < (S ∘L T).numericalRadius := by
  let T : E2 →L[ℂ] E2 := mat2 1 1 1 1
  let S : E2 →L[ℂ] E2 := mat2 0 1 0 0
  have hT_pos : T.IsPositive := by
    rw [isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [T]
      rw [coe_coe, inner_mat2_left, inner_mat2_right]
      simp only [one_mul, map_add]
      ring
    · rw [RCLike.nonneg_iff (K := ℂ)]
      dsimp only [T]
      rw [inner_mat2_left]
      have hsq : x 0 * conj (1 * x 0 + 1 * x 1) + x 1 * conj (1 * x 0 + 1 * x 1) =
          ((‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [← conj_mul_self_eq (x 0 + x 1)]
        simp only [one_mul, map_add]
        ring
      rw [hsq]
      exact ⟨sq_nonneg _, RCLike.ofReal_im _⟩
  have hT_norm : ‖T‖ ≤ 2 := by
    refine opNorm_le_bound T zero_le_two fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_E2, mul_pow, norm_sq_E2]
    simp only [T, mat2_apply_zero, mat2_apply_one, one_mul]
    have htri : ‖x 0 + x 1‖ ^ 2 ≤ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      have h1 : ‖x 0 + x 1‖ ^ 2 ≤ (‖x 0‖ + ‖x 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
    linarith
  have hS_nr : S.numericalRadius ≤ 1 / 2 := by
    rw [numericalRadius_le_iff (by norm_num)]
    intro x hx
    have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      rw [← norm_sq_E2, hx, one_pow]
    dsimp only [S]
    rw [inner_mat2_right]
    simp only [zero_mul, one_mul, zero_add, add_zero, norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖x 1‖ - ‖x 0‖)]
  have hprod_le : ‖T‖ * S.numericalRadius ≤ 1 := by
    calc ‖T‖ * S.numericalRadius ≤ 2 * (1 / 2 : ℝ) :=
          mul_le_mul hT_norm hS_nr (numericalRadius_nonneg S) zero_le_two
      _ = 1 := by norm_num
  have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  let u₁ : E2 := vec2 (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) (((2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ))
  have hu₁ : ‖u₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_E2]
    simp only [u₁, vec2_zero, vec2_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsq5.le),
      Real.norm_of_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hsq5.le)),
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hTS_gt : 1 < (T ∘L S).numericalRadius := by
    have hTS_eq : T ∘L S = mat2 0 1 0 1 := by
      dsimp only [T, S]; rw [mat2_comp]; congr 1 <;> norm_num
    have hmem := (T ∘L S).norm_inner_apply_self_le_numericalRadius u₁
    rw [hu₁, one_pow, mul_one, hTS_eq] at hmem
    have hval : ⟪u₁, mat2 0 1 0 1 u₁⟫_ℂ = ((6 / 5 : ℝ) : ℂ) := by
      rw [inner_mat2_right]
      simp only [u₁, vec2_zero, vec2_one, zero_mul, one_mul, zero_add, Complex.conj_ofReal,
        ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1
      have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq5.ne']
      linarith
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hmem
    rw [hTS_eq]
    linarith
  let u₂ : E2 := vec2 (((2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ)) (((Real.sqrt 5)⁻¹ : ℝ) : ℂ)
  have hu₂ : ‖u₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_E2]
    simp only [u₂, vec2_zero, vec2_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsq5.le),
      Real.norm_of_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hsq5.le)),
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hST_gt : 1 < (S ∘L T).numericalRadius := by
    have hST_eq : S ∘L T = mat2 1 1 0 0 := by
      dsimp only [T, S]; rw [mat2_comp]; congr 1 <;> norm_num
    have hmem := (S ∘L T).norm_inner_apply_self_le_numericalRadius u₂
    rw [hu₂, one_pow, mul_one, hST_eq] at hmem
    have hval : ⟪u₂, mat2 1 1 0 0 u₂⟫_ℂ = ((6 / 5 : ℝ) : ℂ) := by
      rw [inner_mat2_right]
      simp only [u₂, vec2_zero, vec2_one, zero_mul, one_mul, add_zero, Complex.conj_ofReal,
        ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1
      have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq5.ne']
      linarith
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hmem
    rw [hST_eq]
    linarith
  exact ⟨T, S, hT_pos, hprod_le.trans_lt hTS_gt, hprod_le.trans_lt hST_gt⟩

private theorem isPositive_mat2_diag (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (mat2 a 0 0 b).IsPositive := by
  rw [isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [coe_coe, inner_mat2_left, inner_mat2_right]
    simp only [zero_mul, add_zero, zero_add, map_mul, Complex.conj_ofReal]
    ring
  · rw [RCLike.nonneg_iff (K := ℂ), inner_mat2_left]
    simp only [zero_mul, add_zero, zero_add, map_mul, Complex.conj_ofReal]
    have hsq : x 0 * ((a : ℂ) * conj (x 0)) + x 1 * ((b : ℂ) * conj (x 1)) =
        ((a * ‖x 0‖ ^ 2 + b * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      have h0 : x 0 * ((a : ℂ) * conj (x 0)) = (a : ℂ) * (x 0 * conj (x 0)) := by ring
      have h1 : x 1 * ((b : ℂ) * conj (x 1)) = (b : ℂ) * (x 1 * conj (x 1)) := by ring
      rw [h0, h1, conj_mul_self_eq (x 0), conj_mul_self_eq (x 1)]
      push_cast
      ring
    rw [hsq]
    exact ⟨add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)),
      RCLike.ofReal_im _⟩

/-- **Counterexample to Theorem 2.9** (`\label{theo3prod}`, `main.tex:459-470`):
With $A = \mathrm{diag}(2, 1) \ge 0$ ($A \neq 0, I$), $T$ $A$-positive, and
$S \in \mathcal{B}_{A^{1/2}}(\mathbb{C}^2)$, we have
$\|T\|_A \omega_A(S) < \omega_A(TS)$ and $\|T\|_A \omega_A(S) < \omega_A(ST)$. -/
theorem counterexample_theorem_2_9 :
    ∃ A T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ A ≠ 0 ∧ A ≠ 1 ∧
        A.IsSemiBounded T ∧ A.IsSemiBounded S ∧ A.IsSemiPositive T ∧
        A.deformedOpSeminorm T * A.semiNumericalRadius S < A.semiNumericalRadius (T ∘L S) ∧
        A.deformedOpSeminorm T * A.semiNumericalRadius S < A.semiNumericalRadius (S ∘L T) := by
  let A : E2 →L[ℂ] E2 := mat2 2 0 0 1
  let T : E2 →L[ℂ] E2 := mat2 (1 / 2) (1 / 2) 1 1
  let S : E2 →L[ℂ] E2 := mat2 0 1 0 0
  let e₀ : E2 := vec2 1 0
  let e₁ : E2 := vec2 0 1
  have hA : 0 ≤ A := by
    rw [nonneg_iff_isPositive]
    simpa [A] using isPositive_mat2_diag 2 1 zero_le_two zero_le_one
  have hA_ne_zero : A ≠ 0 := by
    intro h0
    have h := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₁ 1) h0
    simp [A, e₁, mat2_apply_one] at h
  have hA_ne_one : A ≠ 1 := by
    intro h1
    have h := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₀ 0) h1
    simp [A, e₀, mat2_apply_zero] at h
  have hA_norm_sq (x : E2) : A.deformedNorm x ^ 2 = 2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [sq_deformedNorm hA]
    dsimp only [A]
    rw [inner_mat2_right]
    have hsq : (2 * x 0 + 0 * x 1) * conj (x 0) + (0 * x 0 + 1 * x 1) * conj (x 1) =
        ((2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [zero_mul, add_zero, zero_add, one_mul]
      have h0 : 2 * x 0 * conj (x 0) = (2 : ℂ) * (x 0 * conj (x 0)) := by ring
      rw [h0, conj_mul_self_eq (x 0), conj_mul_self_eq (x 1)]
      push_cast
      ring
    rw [hsq]
    simp [sq]
  have hAT_eq : A ∘L T = mat2 1 1 1 1 := by
    dsimp only [A, T]; rw [mat2_comp]; congr 1 <;> norm_num
  have hT_pos : A.IsSemiPositive T := by
    rw [isSemiPositive_def, hAT_eq, nonneg_iff_isPositive, isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [coe_coe, inner_mat2_left, inner_mat2_right]
      simp only [one_mul, map_add]; ring
    · rw [RCLike.nonneg_iff (K := ℂ), inner_mat2_left]
      have hsq : x 0 * conj (1 * x 0 + 1 * x 1) + x 1 * conj (1 * x 0 + 1 * x 1) =
          ((‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [← conj_mul_self_eq (x 0 + x 1)]
        simp only [one_mul, map_add]; ring
      rw [hsq]
      exact ⟨sq_nonneg _, RCLike.ofReal_im _⟩
  have hTb : A.IsSemiBounded T := (isSemiPositive_hasSemiAdjoint hA hT_pos).isSemiBounded hA
  have hS_semibdd : ∀ x : E2, A.deformedNorm (S x) ≤ Real.sqrt 2 * A.deformedNorm x := by
    intro x
    rw [← sq_le_sq₀ (deformedNorm_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (deformedNorm_nonneg _ _)), hA_norm_sq, mul_pow,
      Real.sq_sqrt zero_le_two, hA_norm_sq]
    simp only [S, mat2_apply_zero, mat2_apply_one, zero_mul, one_mul, zero_add, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    nlinarith [sq_nonneg ‖x 0‖]
  have hSb : A.IsSemiBounded S := ⟨Real.sqrt 2, Real.sqrt_nonneg 2, hS_semibdd⟩
  have hT_norm : A.deformedOpSeminorm T ≤ 3 / 2 := by
    refine deformedOpSeminorm_le (by norm_num) fun x ↦ ?_
    rw [← sq_le_sq₀ (deformedNorm_nonneg _ _)
      (mul_nonneg (by norm_num) (deformedNorm_nonneg _ _)), hA_norm_sq, mul_pow, hA_norm_sq]
    simp only [T, mat2_apply_zero, mat2_apply_one, one_mul]
    have h1 : ‖(1 / 2 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1‖ ^ 2 = (1 / 4 : ℝ) * ‖x 0 + x 1‖ ^ 2 := by
      have heq : (1 / 2 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1 = ((1 / 2 : ℝ) : ℂ) * (x 0 + x 1) := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_pow]
      ring
    have h2 : ‖x 0 + x 1‖ ^ 2 ≤ (3 / 2 : ℝ) * (2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      have htri : ‖x 0 + x 1‖ ^ 2 ≤ (‖x 0‖ + ‖x 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      nlinarith [sq_nonneg (2 * ‖x 0‖ - ‖x 1‖)]
    linarith
  have hS_nr : A.semiNumericalRadius S ≤ Real.sqrt 2 / 2 := by
    rw [semiNumericalRadius_le_iff hA hSb (by positivity)]
    intro x hx
    have hx_sq : 2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      rw [← hA_norm_sq, hx, one_pow]
    have hinner : ⟪x, A (S x)⟫_ℂ = (2 : ℂ) * x 1 * conj (x 0) := by
      have hAS : A ∘L S = mat2 0 2 0 0 := by
        dsimp only [A, S]; rw [mat2_comp]; congr 1 <;> norm_num
      rw [← comp_apply, hAS, inner_mat2_right]
      simp [mul_assoc]
    rw [hinner, norm_mul, norm_mul, RCLike.norm_conj]
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2norm]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hamgm : 2 * (Real.sqrt 2 * ‖x 0‖) * ‖x 1‖ ≤
        (Real.sqrt 2 * ‖x 0‖) ^ 2 + ‖x 1‖ ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt 2 * ‖x 0‖ - ‖x 1‖)]
    have hsq_id : (Real.sqrt 2 * ‖x 0‖) ^ 2 = 2 * ‖x 0‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hmul : Real.sqrt 2 * (2 * ‖x 1‖ * ‖x 0‖) ≤
        Real.sqrt 2 * (Real.sqrt 2 / 2) := by
      calc Real.sqrt 2 * (2 * ‖x 1‖ * ‖x 0‖)
          = 2 * (Real.sqrt 2 * ‖x 0‖) * ‖x 1‖ := by ring
        _ ≤ (Real.sqrt 2 * ‖x 0‖) ^ 2 + ‖x 1‖ ^ 2 := hamgm
        _ = 2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by rw [hsq_id]
        _ = 1 := hx_sq
        _ = (Real.sqrt 2 * Real.sqrt 2) / 2 := by
            rw [Real.mul_self_sqrt zero_le_two]; norm_num
        _ = Real.sqrt 2 * (Real.sqrt 2 / 2) := by ring
    exact le_of_mul_le_mul_left hmul hsq2
  have hprod_le : A.deformedOpSeminorm T * A.semiNumericalRadius S ≤ 3 * Real.sqrt 2 / 4 := by
    calc A.deformedOpSeminorm T * A.semiNumericalRadius S
        ≤ (3 / 2 : ℝ) * (Real.sqrt 2 / 2) :=
          mul_le_mul hT_norm hS_nr (semiNumericalRadius_nonneg A S) (by norm_num)
      _ = 3 * Real.sqrt 2 / 4 := by ring
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq10_eq : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul zero_le_two 5]; norm_num
  let u₁ : E2 := vec2 (((Real.sqrt 10)⁻¹ : ℝ) : ℂ) (((2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ))
  have hu₁ : A.deformedNorm u₁ = 1 := by
    rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) zero_le_one, hA_norm_sq]
    simp only [u₁, vec2_zero, vec2_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsq10.le),
      Real.norm_of_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hsq5.le)),
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hTS_gt : 3 * Real.sqrt 2 / 4 < A.semiNumericalRadius (T ∘L S) := by
    have hATS : A ∘L (T ∘L S) = mat2 0 1 0 1 := by
      dsimp only [A, T, S]; rw [mat2_comp, mat2_comp]; congr 1 <;> norm_num
    have hmem := norm_deformedInner_self_le_semiNumericalRadius hA (hTb.comp hSb) hu₁
    rw [← comp_apply, hATS] at hmem
    have hval : ⟪u₁, mat2 0 1 0 1 u₁⟫_ℂ = (((4 + Real.sqrt 2) / 5 : ℝ) : ℂ) := by
      rw [inner_mat2_right]
      simp only [u₁, vec2_zero, vec2_one, zero_mul, one_mul, zero_add, Complex.conj_ofReal,
        ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1
      simp only [hsq10_eq, mul_inv]
      have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [hsq5.ne', hsq2.ne']
      nlinarith
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmem
    have hstrict : 3 * Real.sqrt 2 / 4 < (4 + Real.sqrt 2) / 5 := by
      nlinarith [Real.sq_sqrt zero_le_two]
    linarith
  let u₂ : E2 := vec2 (((2 * (Real.sqrt 10)⁻¹ : ℝ) : ℂ)) (((Real.sqrt 5)⁻¹ : ℝ) : ℂ)
  have hu₂ : A.deformedNorm u₂ = 1 := by
    rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) zero_le_one, hA_norm_sq]
    simp only [u₂, vec2_zero, vec2_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsq5.le),
      Real.norm_of_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hsq10.le)),
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hST_gt : 3 * Real.sqrt 2 / 4 < A.semiNumericalRadius (S ∘L T) := by
    have hAST : A ∘L (S ∘L T) = mat2 2 2 0 0 := by
      dsimp only [A, T, S]; rw [mat2_comp, mat2_comp]; congr 1 <;> norm_num
    have hmem := norm_deformedInner_self_le_semiNumericalRadius hA (hSb.comp hTb) hu₂
    rw [← comp_apply, hAST] at hmem
    have hval : ⟪u₂, mat2 2 2 0 0 u₂⟫_ℂ = (((4 + 2 * Real.sqrt 2) / 5 : ℝ) : ℂ) := by
      rw [inner_mat2_right]
      simp only [u₂, vec2_zero, vec2_one, zero_mul, add_zero, Complex.conj_ofReal,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1
      simp only [hsq10_eq, mul_inv]
      field_simp [hsq5.ne', hsq2.ne']
      rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmem
    have hstrict : 3 * Real.sqrt 2 / 4 < (4 + 2 * Real.sqrt 2) / 5 := by
      nlinarith [Real.sq_sqrt zero_le_two]
    linarith
  exact ⟨A, T, S, hA, hA_ne_zero, hA_ne_one, hTb, hSb, hT_pos,
    hprod_le.trans_lt hTS_gt, hprod_le.trans_lt hST_gt⟩

/-- **Disproof of the intermediate identity at `main.tex:481`**:
For $T = \mathrm{diag}(1, 0) \ge 0$ ($\|T\| = 1$) and $\alpha = 1 \in [0, 1]$,
$\|T - \alpha \|T\| I\| = 1 \neq (1 - \alpha)\|T\| = 0$. -/
theorem counterexample_shift_norm_step :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T.IsPositive ∧ ‖T‖ = 1 ∧
        ‖T - (1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  let T : E2 →L[ℂ] E2 := mat2 1 0 0 0
  let e₀ : E2 := vec2 1 0
  let e₁ : E2 := vec2 0 1
  have hT_pos : T.IsPositive := isPositive_mat2_diag 1 0 zero_le_one le_rfl
  have hT_norm : ‖T‖ = 1 := by
    apply le_antisymm
    · refine opNorm_le_bound T zero_le_one fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_E2, one_mul, norm_sq_E2]
      simp only [T, mat2_apply_zero, mat2_apply_one, one_mul, zero_mul, add_zero, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      linarith [sq_nonneg ‖x 1‖]
    · have hle := T.le_opNorm e₀
      have he₀ : ‖e₀‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_E2]; simp [e₀]
      have hTe₀ : ‖T e₀‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_E2]
        simp [T, e₀, mat2_apply_zero, mat2_apply_one]
      rwa [he₀, mul_one, hTe₀] at hle
  have hshift_norm : ‖T - (1 : ℂ) • (1 : E2 →L[ℂ] E2)‖ = 1 := by
    apply le_antisymm
    · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_E2, one_mul, norm_sq_E2]
      simp [T, mat2_apply_zero, mat2_apply_one]
    · have hle := (T - (1 : ℂ) • (1 : E2 →L[ℂ] E2)).le_opNorm e₁
      have he₁ : ‖e₁‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_E2]; simp [e₁]
      have hSe₁ : ‖(T - (1 : ℂ) • (1 : E2 →L[ℂ] E2)) e₁‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_E2]
        simp [T, e₁, mat2_apply_zero, mat2_apply_one]
      rwa [he₁, mul_one, hSe₁] at hle
  exact ⟨T, hT_pos, hT_norm, hshift_norm⟩

/-- **Intended-domain joint non-vacuity witness**:
Exhibits non-scalar, non-commuting, non-selfadjoint operators $A, T, S$ on
`EuclideanSpace ℂ (Fin 2)` with $0 \le A$, $A \neq 0$, $A \neq I$, $A.\mathrm{HasSemiAdjoint}\ T$,
$A.\mathrm{HasSemiAdjoint}\ S$, $T^{\sharp_A} \neq T^*$, and $TS \neq ST$, verifying that
all main theorems of `arXiv:2012.12034` apply jointly to non-degenerate semi-Hilbertian operators.
-/
theorem intended_domain_nonvacuity_witness :
    ∃ A T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ A ≠ 0 ∧ A ≠ 1 ∧
        A.HasSemiAdjoint T ∧ A.HasSemiAdjoint S ∧
        A.semiAdjoint T ≠ T† ∧ T ∘L S ≠ S ∘L T ∧
        A.semiNumericalRadius (T ∘L S) ≤
          (1 / 2 : ℝ) * A.semiNumericalRadius (S ∘L T) +
            (1 / 4 : ℝ) * (A.deformedOpSeminorm T * A.deformedOpSeminorm S +
              A.deformedOpSeminorm (T ∘L S)) := by
  let A : E2 →L[ℂ] E2 := mat2 2 0 0 1
  let T : E2 →L[ℂ] E2 := mat2 1 1 0 2
  let S : E2 →L[ℂ] E2 := mat2 0 1 1 0
  let e₀ : E2 := vec2 1 0
  let e₁ : E2 := vec2 0 1
  have hA : 0 ≤ A := by
    rw [nonneg_iff_isPositive]
    simpa [A] using isPositive_mat2_diag 2 1 zero_le_two zero_le_one
  have hA_ne_zero : A ≠ 0 := by
    intro h0
    have h := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₁ 1) h0
    simp [A, e₁, mat2_apply_one] at h
  have hA_ne_one : A ≠ 1 := by
    intro h1
    have h := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₀ 0) h1
    simp [A, e₀, mat2_apply_zero] at h
  have hT_adj : A.IsDeformedAdjoint T (mat2 1 0 2 2) := by
    intro x y
    dsimp only [A, T]
    rw [inner_mat2_left, inner_mat2_right, mat2_apply_zero, mat2_apply_one,
      mat2_apply_zero, mat2_apply_one]
    simp only [one_mul, zero_mul, add_zero, zero_add, map_add, map_mul, map_ofNat]
    ring
  have hS_adj : A.IsDeformedAdjoint S (mat2 0 (1 / 2) 2 0) := by
    intro x y
    dsimp only [A, S]
    rw [inner_mat2_left, inner_mat2_right, mat2_apply_zero, mat2_apply_one,
      mat2_apply_zero, mat2_apply_one]
    simp only [one_mul, zero_mul, add_zero, zero_add, map_mul, map_ofNat]
    have hhalf : (starRingEnd ℂ) (1 / 2) = (1 / 2 : ℂ) := by
      simp only [map_div₀, map_one, map_ofNat]
    rw [hhalf]
    ring
  have hT : A.HasSemiAdjoint T := (hasSemiAdjoint_iff_exists_isDeformedAdjoint hA).mpr ⟨_, hT_adj⟩
  have hS : A.HasSemiAdjoint S := (hasSemiAdjoint_iff_exists_isDeformedAdjoint hA).mpr ⟨_, hS_adj⟩
  have hT_ne_adj : A.semiAdjoint T ≠ T† := by
    intro heq
    have hadj := deformedInner_semiAdjoint_left hA hT e₀ e₁
    rw [heq, adjoint_inner_left] at hadj
    dsimp only [A, T] at hadj
    rw [inner_mat2_right, inner_mat2_right] at hadj
    simp [e₀, e₁, mat2_apply_zero, mat2_apply_one] at hadj
  have hTS_ne_ST : T ∘L S ≠ S ∘L T := by
    intro heq
    have h := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₀ 0) heq
    dsimp only [T, S] at h
    rw [mat2_comp, mat2_comp] at h
    simp [e₀, mat2_apply_zero] at h
  exact ⟨A, T, S, hA, hA_ne_zero, hA_ne_one, hT, hS, hT_ne_adj, hTS_ne_ST,
    theorem_2_6 hA hT hS⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2012_12034
