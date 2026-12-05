module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Philip A. Etter and Lexing Ying, "Operator shifting for noisy elliptic systems" (preprint
   title "Operator Augmentation for Noisy Elliptic Systems"), arXiv:2010.09656,
   https://arxiv.org/abs/2010.09656, DOI https://doi.org/10.1007/s40687-023-00414-x. Original
   paper copyright (c) 2023 Philip A. Etter and Lexing Ying, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2010_09656.TruncatedEnergyNorm.SoftHard
public import Papers.arxiv_2010_09656.TruncatedEnergyNorm.Windows

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Truncated Energy-Norm Shifting: Low-Order Formulas, Algorithm 9.1, and Counterexamples

Unified entry point for Section 9 (`sec:taylorApprox`) of Philip A. Etter and Lexing Ying,
*Operator Shifting for Noisy Elliptic Systems* (`arXiv:2010.09656v5`), re-exporting
`TruncatedEnergyNorm.Windows` and `TruncatedEnergyNorm.SoftHard` and formalizing:

1. **Explicit low-order formulas (`sec:explicitloworder`, lines 995–1030)**:
   - Order-2 (`N = 1`) `ES-T-S` general formula (`softTruncFac_order2_eq`, repaired minus sign on
     the linear $\mathbf{A}^{-1} \hat{\mathbf{Z}} \mathbf{A}^{-1}$ term) and mean-zero error
     formula (`softTruncFac_order2_meanZero_eq`, verbatim line 1014).
   - Order-2 (`N = 1`) `ES-T-H` general formula (`hardTruncFac_order2_eq`, repaired minus sign) and
     mean-zero error formula (`hardTruncFac_order2_meanZero_eq`, verbatim line 1027).
2. **Algorithm 9.1 (`alg:augMetaAlgorithm`, lines 1040–1091)**:
   Bootstrapped Monte Carlo estimators for `ES-T-S`, `ES-T-H`, and untruncated `ES`
   (`teagMonteCarloNum`, `teagMonteCarloAugFac`, `teagMonteCarloAugFacClamped`, `eagMonteCarloNum`,
   `eagMonteCarloDenom`, `eagMonteCarloAugFac`, `eagMonteCarloAugFacClamped`) with numerator and
   denominator unbiasedness theorems.
3. **Counterexample to omitted minus sign**:
   - `literalL792_sign_counterexample` (`Fin 1`, $\mathbf{A} = 1$, $\hat{\mathbf{A}} = 1/2$,
     $N = 1$): omitting the minus sign in Theorem 9.3 (`ex_article.tex:951`) / Order-2 `ES-T-S`
     (`ex_article.tex:1006`) gives ratio $-3/2 < 0$, violating $0 \le \beta_1 \le 1$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2010_09656

/-! ### 1. Explicit Order-2 Formulas (`\label{sec:explicitloworder}`, Lines 844–871) -/

section LowOrderFormulas

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private lemma order2_linear_integral_eq_zero {D : Measure Ω} [IsProbabilityMeasure D]
    {A L : Matrix ι ι ℝ} {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) D)
    (hE_eq : expectedMatrix D Ahat = A)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L) :
    ∫ ω, ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ ((A⁻¹ * (Ahat ω - A) * A⁻¹) *ᵥ q.ofLp) ∂Q ∂D = 0 := by
  have hZ_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω - A) i j) D := fun i j ↦
    (hAhat_int i j).sub (integrable_const _)
  have hEZ : expectedMatrix D (fun ω ↦ Ahat ω - A) = 0 := by
    ext i j
    rw [expectedMatrix_apply]
    simp only [Matrix.sub_apply, Matrix.zero_apply]
    rw [integral_sub (hAhat_int i j) (integrable_const _), integral_const, probReal_univ,
      one_smul, ← expectedMatrix_apply, hE_eq, sub_self]
  have hM1 : ∀ i j, Integrable (fun ω ↦ (A⁻¹ * (Ahat ω - A)) i j) D := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun l _ ↦ (hZ_int l j).const_mul _
  have hM2 : ∀ i j, Integrable (fun ω ↦ (A⁻¹ * (Ahat ω - A) * A⁻¹) i j) D := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun l _ ↦ (hM1 i l).mul_const _
  have hM3 : ∀ i j, Integrable (fun ω ↦ (A⁻¹ * (Ahat ω - A) * A⁻¹ * L) i j) D := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun l _ ↦ (hM2 i l).mul_const _
  have hpt : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
      q.ofLp ⬝ᵥ ((A⁻¹ * (Ahat ω - A) * A⁻¹) *ᵥ q.ofLp) ∂Q) =
      fun ω ↦ (A⁻¹ * (Ahat ω - A) * A⁻¹ * L).trace := by
    funext ω
    have hq := integral_quadForm_eq_trace_mul_autoCorMatrix hQ_mem (A⁻¹ * (Ahat ω - A) * A⁻¹)
    rw [hQ] at hq
    simpa only [quadForm_def] using hq
  rw [hpt, ← expectedMatrix_trace hM3, expectedMatrix_mul_right _ _ hM2,
    expectedMatrix_mul_right _ _ hM1, expectedMatrix_mul_left _ _ hZ_int, hEZ]
  simp

/-- **`ES-T-S`, Order 2** (repaired line 1006): exact probe-vector formula for `softTruncFac ... 1`
with repaired `-` sign on the linear $\mathbf{A}^{-1} \hat{\mathbf{Z}} \mathbf{A}^{-1}$ term. -/
theorem softTruncFac_order2_eq {D : Measure Ω} {A L : Matrix ι ι ℝ} (hA : A.PosDef)
    (hL : L.PosSemidef) {Ahat : Ω → Matrix ι ι ℝ} {Q : Measure (EuclideanSpace ℝ ι)}
    (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L) :
    let Z : Ω → Matrix ι ι ℝ := fun ω ↦ Ahat ω - A
    softTruncFac D A Ahat L 1 =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          q.ofLp ⬝ᵥ (((1 / 2 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) -
            A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q ∂D) /
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹ -
            (2 : ℝ) • (A⁻¹ * Z ω * A⁻¹) + A⁻¹) *ᵥ q.ofLp) ∂Q ∂D) := by
  intro Z
  rw [softTruncFac_eq_probe hA hL hQ_mem hQ le_rfl]
  congr 1
  · refine integral_congr_ae (.of_forall fun ω ↦ integral_congr_ae (.of_forall fun q ↦ ?_))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      softWindowNum_def, Nat.reduceMul, Nat.reduceLT, ↓reduceIte, Nat.cast_zero, zero_mul,
      pow_zero, pow_one, sq, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_neg, Matrix.neg_mulVec, Nat.cast_one, Nat.cast_ofNat, Matrix.mul_assoc]
    norm_num; ring
  · refine integral_congr_ae (.of_forall fun ω ↦ integral_congr_ae (.of_forall fun q ↦ ?_))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      softWindowDenom_def, Nat.reduceMul, Nat.reduceLT, ↓reduceIte, Nat.cast_zero, pow_zero,
      pow_one, sq, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_neg, Matrix.neg_mulVec, Nat.cast_one,
      Nat.cast_ofNat, Matrix.mul_assoc]
    norm_num; ring

/-- **`ES-T-S`, Order 2, Mean-Zero Error** (verbatim line 1014): when `expectedMatrix D Ahat = A`,
the linear error term vanishes and `softTruncFac ... 1` reduces to the exact order-2 ratio. -/
theorem softTruncFac_order2_meanZero_eq {D : Measure Ω} [IsProbabilityMeasure D]
    {A L : Matrix ι ι ℝ} (hA : A.PosDef) (hL : L.PosSemidef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_memLp : ∀ i j, MemLp (fun ω ↦ Ahat ω i j) 2 D)
    (hE_eq : expectedMatrix D Ahat = A)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L) :
    let Z : Ω → Matrix ι ι ℝ := fun ω ↦ Ahat ω - A
    softTruncFac D A Ahat L 1 =
      (1 / 2 : ℝ) *
        ((∫ ω, ∫ q : EuclideanSpace ℝ ι,
            q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q ∂D) /
         (∫ ω, ∫ q : EuclideanSpace ℝ ι,
            q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹ + A⁻¹) *ᵥ q.ofLp) ∂Q ∂D)) := by
  intro Z
  have hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) D := fun i j ↦
    (hAhat_memLp i j).integrable one_le_two
  have hZ_memLp : ∀ i j, MemLp (fun ω ↦ Z ω i j) 2 D := fun i j ↦
    (hAhat_memLp i j).sub (memLp_const _)
  have hAZ_memLp : ∀ i j, MemLp (fun ω ↦ (A⁻¹ * Z ω * A⁻¹) i j) 2 D := by
    have h1 : ∀ i j, MemLp (fun ω ↦ (A⁻¹ * Z ω) i j) 2 D := fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun l _ ↦ (hZ_memLp l j).const_mul _
    intro i j
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun l _ ↦ (h1 i l).mul_const _
  have hlin_int : Integrable (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
      q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) D := by
    have hpt : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) =
        fun ω ↦ (A⁻¹ * Z ω * A⁻¹ * L).trace := funext fun ω ↦ by
      have hq := integral_quadForm_eq_trace_mul_autoCorMatrix hQ_mem (A⁻¹ * Z ω * A⁻¹)
      rw [hQ] at hq; simpa only [quadForm_def] using hq
    rw [hpt]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
      ((hAZ_memLp i l).integrable one_le_two).mul_const _
  have hquad_int : Integrable (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
      q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) D := by
    have hpt : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) =
        fun ω ↦ ((A⁻¹ * Z ω * A⁻¹) * (Z ω * A⁻¹ * L)).trace := funext fun ω ↦ by
      have hq := integral_quadForm_eq_trace_mul_autoCorMatrix hQ_mem
        (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹)
      rw [hQ] at hq
      simpa only [quadForm_def, Matrix.mul_assoc] using hq
    have hZL_memLp : ∀ i j, MemLp (fun ω ↦ (Z ω * A⁻¹ * L) i j) 2 D := by
      have h1 : ∀ i j, MemLp (fun ω ↦ (Z ω * A⁻¹) i j) 2 D := fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact memLp_finsetSum _ fun l _ ↦ (hZ_memLp i l).mul_const _
      intro i j
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun l _ ↦ (h1 i l).mul_const _
    rw [hpt]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
      (hAZ_memLp i l).integrable_mul (hZL_memLp l i)
  have hlin0 : ∫ ω, ∫ q : EuclideanSpace ℝ ι,
      q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q ∂D = 0 :=
    order2_linear_integral_eq_zero hAhat_int hE_eq hQ_mem hQ
  have hQ_int : ∀ M : Matrix ι ι ℝ, Integrable (fun q : EuclideanSpace ℝ ι ↦
      q.ofLp ⬝ᵥ (M *ᵥ q.ofLp)) Q := fun M ↦ by
    have hpt : (fun q : EuclideanSpace ℝ ι ↦ q.ofLp ⬝ᵥ (M *ᵥ q.ofLp)) =
        fun q ↦ ∑ i : ι, ∑ j : ι, M i j * (q i * q j) := funext fun q ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hi : MemLp (fun q : EuclideanSpace ℝ ι ↦ q i) 2 Q :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).comp_memLp' hQ_mem
    have hj : MemLp (fun q : EuclideanSpace ℝ ι ↦ q j) 2 Q :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) j).comp_memLp' hQ_mem
    exact (hi.integrable_mul hj).const_mul _
  rw [softTruncFac_order2_eq hA hL hQ_mem hQ, ← mul_div_assoc]
  congr 1
  · have hsplit : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ (((1 / 2 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) -
          A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) =
        fun ω ↦ (1 / 2 : ℝ) * (∫ q : EuclideanSpace ℝ ι,
            q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) -
          ∫ q : EuclideanSpace ℝ ι, q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q := by
      funext ω
      simp_rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [integral_sub ((hQ_int _).const_mul _) (hQ_int _), integral_const_mul]
    rw [hsplit, integral_sub (hquad_int.const_mul _) hlin_int, integral_const_mul, hlin0, sub_zero]
  · have hsplit : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹ - (2 : ℝ) • (A⁻¹ * Z ω * A⁻¹) + A⁻¹) *ᵥ
          q.ofLp) ∂Q) =
        fun ω ↦ (∫ q : EuclideanSpace ℝ ι,
            q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹ + A⁻¹) *ᵥ q.ofLp) ∂Q) -
          2 * ∫ q : EuclideanSpace ℝ ι, q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q := by
      funext ω
      have hmat : A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹ - (2 : ℝ) • (A⁻¹ * Z ω * A⁻¹) + A⁻¹ =
          (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹ + A⁻¹) - (2 : ℝ) • (A⁻¹ * Z ω * A⁻¹) := by abel
      rw [hmat]
      simp_rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [integral_sub (hQ_int _) ((hQ_int _).const_mul _), integral_const_mul]
    have hqa_int : Integrable (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹ + A⁻¹) *ᵥ q.ofLp) ∂Q) D := by
      have hadd : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
          q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹ + A⁻¹) *ᵥ q.ofLp) ∂Q) =
          fun ω ↦ (∫ q : EuclideanSpace ℝ ι,
              q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) +
            ∫ q : EuclideanSpace ℝ ι, q.ofLp ⬝ᵥ (A⁻¹ *ᵥ q.ofLp) ∂Q := funext fun ω ↦ by
        simp_rw [Matrix.add_mulVec, dotProduct_add]
        exact integral_add (hQ_int _) (hQ_int _)
      rw [hadd]
      exact hquad_int.add (integrable_const _)
    rw [hsplit, integral_sub hqa_int (hlin_int.const_mul 2), integral_const_mul, hlin0, mul_zero,
      sub_zero]

/-- **`ES-T-H`, Order 2** (repaired line 1020): exact probe-vector formula for `hardTruncFac ... 1`
with repaired `-` sign on the linear $\mathbf{A}^{-1} \hat{\mathbf{Z}} \mathbf{A}^{-1}$ term. -/
theorem hardTruncFac_order2_eq {D : Measure Ω} {A L : Matrix ι ι ℝ} (hA : A.PosDef)
    (hL : L.PosSemidef) {Ahat : Ω → Matrix ι ι ℝ} {Q : Measure (EuclideanSpace ℝ ι)}
    (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L) :
    let Z : Ω → Matrix ι ι ℝ := fun ω ↦ Ahat ω - A
    hardTruncFac D A Ahat L 1 =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          q.ofLp ⬝ᵥ (((2 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) -
            A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q ∂D) /
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          q.ofLp ⬝ᵥ (((3 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) -
            (2 : ℝ) • (A⁻¹ * Z ω * A⁻¹) + A⁻¹) *ᵥ q.ofLp) ∂Q ∂D) := by
  intro Z
  rw [hardTruncFac_eq_probe hA hL hQ_mem hQ 1]
  congr 1
  · refine integral_congr_ae (.of_forall fun ω ↦ integral_congr_ae (.of_forall fun q ↦ ?_))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hardWindowNum_def, Nat.reduceMul, Nat.cast_zero, pow_zero, pow_one, sq,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.sub_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_neg,
      Matrix.neg_mulVec, Nat.cast_one, Nat.cast_ofNat, Matrix.mul_assoc]
    norm_num; ring
  · refine integral_congr_ae (.of_forall fun ω ↦ integral_congr_ae (.of_forall fun q ↦ ?_))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hardWindowDenom_def, Nat.reduceMul, Nat.cast_zero, pow_zero, pow_one, sq,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.add_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_neg, Matrix.neg_mulVec, Nat.cast_one, Nat.cast_ofNat,
      Matrix.mul_assoc]
    norm_num; ring

/-- **`ES-T-H`, Order 2, Mean-Zero Error** (verbatim line 1027): when `expectedMatrix D Ahat = A`,
the linear error term vanishes and `hardTruncFac ... 1` reduces to the exact order-2 ratio. -/
theorem hardTruncFac_order2_meanZero_eq {D : Measure Ω} [IsProbabilityMeasure D]
    {A L : Matrix ι ι ℝ} (hA : A.PosDef) (hL : L.PosSemidef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_memLp : ∀ i j, MemLp (fun ω ↦ Ahat ω i j) 2 D)
    (hE_eq : expectedMatrix D Ahat = A)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L) :
    let Z : Ω → Matrix ι ι ℝ := fun ω ↦ Ahat ω - A
    hardTruncFac D A Ahat L 1 =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          q.ofLp ⬝ᵥ (((2 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹)) *ᵥ q.ofLp) ∂Q ∂D) /
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          q.ofLp ⬝ᵥ (((3 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) + A⁻¹) *ᵥ q.ofLp) ∂Q ∂D) := by
  intro Z
  have hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) D := fun i j ↦
    (hAhat_memLp i j).integrable one_le_two
  have hZ_memLp : ∀ i j, MemLp (fun ω ↦ Z ω i j) 2 D := fun i j ↦
    (hAhat_memLp i j).sub (memLp_const _)
  have hAZ_memLp : ∀ i j, MemLp (fun ω ↦ (A⁻¹ * Z ω * A⁻¹) i j) 2 D := by
    have h1 : ∀ i j, MemLp (fun ω ↦ (A⁻¹ * Z ω) i j) 2 D := fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun l _ ↦ (hZ_memLp l j).const_mul _
    intro i j
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun l _ ↦ (h1 i l).mul_const _
  have hlin_int : Integrable (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
      q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) D := by
    have hpt : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) =
        fun ω ↦ (A⁻¹ * Z ω * A⁻¹ * L).trace := funext fun ω ↦ by
      have hq := integral_quadForm_eq_trace_mul_autoCorMatrix hQ_mem (A⁻¹ * Z ω * A⁻¹)
      rw [hQ] at hq; simpa only [quadForm_def] using hq
    rw [hpt]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
      ((hAZ_memLp i l).integrable one_le_two).mul_const _
  have hquad_int : Integrable (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
      q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) D := by
    have hpt : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) =
        fun ω ↦ ((A⁻¹ * Z ω * A⁻¹) * (Z ω * A⁻¹ * L)).trace := funext fun ω ↦ by
      have hq := integral_quadForm_eq_trace_mul_autoCorMatrix hQ_mem
        (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹)
      rw [hQ] at hq
      simpa only [quadForm_def, Matrix.mul_assoc] using hq
    have hZL_memLp : ∀ i j, MemLp (fun ω ↦ (Z ω * A⁻¹ * L) i j) 2 D := by
      have h1 : ∀ i j, MemLp (fun ω ↦ (Z ω * A⁻¹) i j) 2 D := fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact memLp_finsetSum _ fun l _ ↦ (hZ_memLp i l).mul_const _
      intro i j
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun l _ ↦ (h1 i l).mul_const _
    rw [hpt]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
      (hAZ_memLp i l).integrable_mul (hZL_memLp l i)
  have hlin0 : ∫ ω, ∫ q : EuclideanSpace ℝ ι,
      q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q ∂D = 0 :=
    order2_linear_integral_eq_zero hAhat_int hE_eq hQ_mem hQ
  have hQ_int : ∀ M : Matrix ι ι ℝ, Integrable (fun q : EuclideanSpace ℝ ι ↦
      q.ofLp ⬝ᵥ (M *ᵥ q.ofLp)) Q := fun M ↦ by
    have hpt : (fun q : EuclideanSpace ℝ ι ↦ q.ofLp ⬝ᵥ (M *ᵥ q.ofLp)) =
        fun q ↦ ∑ i : ι, ∑ j : ι, M i j * (q i * q j) := funext fun q ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hi : MemLp (fun q : EuclideanSpace ℝ ι ↦ q i) 2 Q :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).comp_memLp' hQ_mem
    have hj : MemLp (fun q : EuclideanSpace ℝ ι ↦ q j) 2 Q :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) j).comp_memLp' hQ_mem
    exact (hi.integrable_mul hj).const_mul _
  rw [hardTruncFac_order2_eq hA hL hQ_mem hQ]
  congr 1
  · have hsplit : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ (((2 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) -
          A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) =
        fun ω ↦ (∫ q : EuclideanSpace ℝ ι,
            q.ofLp ⬝ᵥ (((2 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹)) *ᵥ q.ofLp) ∂Q) -
          ∫ q : EuclideanSpace ℝ ι, q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q := funext fun ω ↦ by
      simp_rw [Matrix.sub_mulVec, dotProduct_sub]
      exact integral_sub (hQ_int _) (hQ_int _)
    have h2q : Integrable (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ (((2 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹)) *ᵥ q.ofLp) ∂Q) D := by
      have heq : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
          q.ofLp ⬝ᵥ (((2 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹)) *ᵥ q.ofLp) ∂Q) =
          fun ω ↦ 2 * ∫ q : EuclideanSpace ℝ ι,
            q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q := funext fun ω ↦ by
        simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, integral_const_mul]
      rw [heq]; exact hquad_int.const_mul 2
    rw [hsplit, integral_sub h2q hlin_int, hlin0, sub_zero]
  · have hsplit : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ (((3 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) -
          (2 : ℝ) • (A⁻¹ * Z ω * A⁻¹) + A⁻¹) *ᵥ q.ofLp) ∂Q) =
        fun ω ↦ (∫ q : EuclideanSpace ℝ ι,
            q.ofLp ⬝ᵥ (((3 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) + A⁻¹) *ᵥ q.ofLp) ∂Q) -
          2 * ∫ q : EuclideanSpace ℝ ι, q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q := by
      funext ω
      have hmat : (3 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) -
          (2 : ℝ) • (A⁻¹ * Z ω * A⁻¹) + A⁻¹ =
          ((3 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) + A⁻¹) -
            (2 : ℝ) • (A⁻¹ * Z ω * A⁻¹) := by abel
      rw [hmat]
      simp_rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [integral_sub (hQ_int _) ((hQ_int _).const_mul _), integral_const_mul]
    have h3qa : Integrable (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
        q.ofLp ⬝ᵥ (((3 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) + A⁻¹) *ᵥ q.ofLp) ∂Q) D := by
      have hadd : (fun ω ↦ ∫ q : EuclideanSpace ℝ ι,
          q.ofLp ⬝ᵥ (((3 : ℝ) • (A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) + A⁻¹) *ᵥ q.ofLp) ∂Q) =
          fun ω ↦ 3 * (∫ q : EuclideanSpace ℝ ι,
              q.ofLp ⬝ᵥ ((A⁻¹ * Z ω * A⁻¹ * Z ω * A⁻¹) *ᵥ q.ofLp) ∂Q) +
            ∫ q : EuclideanSpace ℝ ι, q.ofLp ⬝ᵥ (A⁻¹ *ᵥ q.ofLp) ∂Q := funext fun ω ↦ by
        simp_rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        rw [integral_add ((hQ_int _).const_mul _) (hQ_int _), integral_const_mul]
      rw [hadd]
      exact (hquad_int.const_mul 3).add (integrable_const _)
    rw [hsplit, integral_sub h3qa (hlin_int.const_mul 2), integral_const_mul, hlin0, mul_zero,
      sub_zero]

end LowOrderFormulas

/-! ### 2. Algorithm 2: Energy-Norm Augmentation Meta-Algorithm (`\label{alg:augMetaAlgorithm}`) -/

section Algorithm2

variable {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']

private lemma integral_indep_matrix_quadForm {ν : Measure Ω'} {D : Measure Ω}
    {Q : Measure (EuclideanSpace ℝ ι)} {X : Ω' → Ω} {q : Ω' → EuclideanSpace ℝ ι}
    {F : Ω → Matrix ι ι ℝ} (hF_int : ∀ r s, Integrable (fun ω ↦ F ω r s) D)
    (hQ_mem : MemLp id 2 Q) (hX_meas : AEMeasurable X ν) (hq_meas : AEMeasurable q ν)
    (hX_law : ν.map X = D) (hq_law : ν.map q = Q) (hIndep : X ⟂ᵢ[ν] q) :
    Integrable (fun ω' ↦ (q ω').ofLp ⬝ᵥ (F (X ω') *ᵥ (q ω').ofLp)) ν ∧
      ∫ ω', (q ω').ofLp ⬝ᵥ (F (X ω') *ᵥ (q ω').ofLp) ∂ν =
        ∫ ω, ∫ v : EuclideanSpace ℝ ι, v.ofLp ⬝ᵥ (F ω *ᵥ v.ofLp) ∂Q ∂D := by
  have hquad : ∀ (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι),
      v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ∑ r : ι, ∑ s : ι, M r s * (v r * v s) := fun M v ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hg_int : ∀ r s, Integrable (fun v : EuclideanSpace ℝ ι ↦ v r * v s) Q := fun r s ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) r).comp_memLp' hQ_mem).integrable_mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) s).comp_memLp' hQ_mem)
  have hterm : ∀ r s, Integrable (fun ω' ↦ F (X ω') r s * (q ω' r * q ω' s)) ν ∧
      ∫ ω', F (X ω') r s * (q ω' r * q ω' s) ∂ν =
        (∫ ω, F ω r s ∂D) * ∫ v : EuclideanSpace ℝ ι, v r * v s ∂Q := by
    intro r s
    let f : Ω → ℝ := fun ω ↦ F ω r s
    let g : EuclideanSpace ℝ ι → ℝ := fun v ↦ v r * v s
    have hF_map : Integrable f (ν.map X) := hX_law.symm ▸ hF_int r s
    have hg_map : Integrable g (ν.map q) := hq_law.symm ▸ hg_int r s
    have hfX : Integrable (f ∘ X) ν :=
      (integrable_map_measure hF_map.aestronglyMeasurable hX_meas).mp hF_map
    have hgq : Integrable (g ∘ q) ν :=
      (integrable_map_measure hg_map.aestronglyMeasurable hq_meas).mp hg_map
    have hind : (f ∘ X) ⟂ᵢ[ν] (g ∘ q) :=
      hIndep.comp₀ hX_meas hq_meas hF_map.aestronglyMeasurable.aemeasurable
        hg_map.aestronglyMeasurable.aemeasurable
    refine ⟨hind.integrable_mul hfX hgq, ?_⟩
    have hmul := hIndep.integral_fun_comp_mul_comp hX_meas hq_meas
      hF_map.aestronglyMeasurable hg_map.aestronglyMeasurable
    have h1 : ∫ ω', f (X ω') ∂ν = ∫ ω, f ω ∂D := by
      rw [← hX_law, integral_map hX_meas hF_map.aestronglyMeasurable]
    have h2 : ∫ ω', g (q ω') ∂ν = ∫ v, g v ∂Q := by
      rw [← hq_law, integral_map hq_meas hg_map.aestronglyMeasurable]
    exact hmul.trans (congrArg₂ (· * ·) h1 h2)
  have hint : Integrable (fun ω' ↦ (q ω').ofLp ⬝ᵥ (F (X ω') *ᵥ (q ω').ofLp)) ν := by
    simp_rw [hquad]
    exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hterm r s).1
  refine ⟨hint, ?_⟩
  simp_rw [hquad]
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hterm r s).1]
  have hrhs_in : ∀ ω, ∫ v : EuclideanSpace ℝ ι,
      ∑ r : ι, ∑ s : ι, F ω r s * (v r * v s) ∂Q =
      ∑ r : ι, ∑ s : ι, F ω r s * ∫ v : EuclideanSpace ℝ ι, v r * v s ∂Q := fun ω ↦ by
    have h1 := integral_finsetSum (μ := Q) (s := Finset.univ)
      (f := fun r (v : EuclideanSpace ℝ ι) ↦ ∑ s : ι, F ω r s * (v r * v s))
      fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hg_int r s).const_mul (F ω r s)
    rw [h1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h2 := integral_finsetSum (μ := Q) (s := Finset.univ)
      (f := fun s (v : EuclideanSpace ℝ ι) ↦ F ω r s * (v r * v s))
      fun s _ ↦ (hg_int r s).const_mul (F ω r s)
    rw [h2]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  simp_rw [hrhs_in]
  rw [integral_finsetSum _ fun r _ ↦
    integrable_finsetSum _ fun s _ ↦ (hF_int r s).mul_const _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ (hterm r s).1,
    integral_finsetSum _ fun s _ ↦ (hF_int r s).mul_const _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(hterm r s).2, integral_mul_const]

variable [DecidableEq ι]

/-- Windowed Monte Carlo sum for `ES-T-S` / `ES-T-H` (Algorithm 9.1, repaired line 1078). -/
@[expose] def teagMonteCarloSum (w : ℕ → ℝ) (N : ℕ) {M : ℕ}
    (Ahat_samples : Fin M → Matrix ι ι ℝ) (q_samples : Fin M → EuclideanSpace ℝ ι)
    (A₀ : Matrix ι ι ℝ) : ℝ :=
  ∑ i : Fin M, ∑ k ∈ Finset.range (2 * N + 1),
    w k * ((q_samples i).ofLp ⬝ᵥ ((A₀⁻¹ * (-(Ahat_samples i - A₀) * A₀⁻¹) ^ k) *ᵥ
      (q_samples i).ofLp))

lemma teagMonteCarloSum_def (w : ℕ → ℝ) (N : ℕ) {M : ℕ}
    (Ahat_samples : Fin M → Matrix ι ι ℝ) (q_samples : Fin M → EuclideanSpace ℝ ι)
    (A₀ : Matrix ι ι ℝ) :
    teagMonteCarloSum w N Ahat_samples q_samples A₀ =
      ∑ i : Fin M, ∑ k ∈ Finset.range (2 * N + 1),
        w k * ((q_samples i).ofLp ⬝ᵥ ((A₀⁻¹ * (-(Ahat_samples i - A₀) * A₀⁻¹) ^ k) *ᵥ
          (q_samples i).ofLp)) := rfl

/-- Unclamped `ES-T` Monte Carlo shift factor (Algorithm 9.1, line 1078). -/
@[expose] def teagMonteCarloAugFac (w_num w_den : ℕ → ℝ) (N : ℕ) {M : ℕ}
    (Ahat_samples : Fin M → Matrix ι ι ℝ) (q_samples : Fin M → EuclideanSpace ℝ ι)
    (A₀ : Matrix ι ι ℝ) : ℝ :=
  teagMonteCarloSum w_num N Ahat_samples q_samples A₀ /
    teagMonteCarloSum w_den N Ahat_samples q_samples A₀

/-- Clamped `ES-T` Monte Carlo shift factor `max 0 ·` (Algorithm 9.1, line 1087). -/
@[expose] def teagMonteCarloAugFacClamped (w_num w_den : ℕ → ℝ) (N : ℕ) {M : ℕ}
    (Ahat_samples : Fin M → Matrix ι ι ℝ) (q_samples : Fin M → EuclideanSpace ℝ ι)
    (A₀ : Matrix ι ι ℝ) : ℝ :=
  max 0 (teagMonteCarloAugFac w_num w_den N Ahat_samples q_samples A₀)

/-- Untruncated EAG Monte Carlo numerator (Algorithm 2, line 926). -/
@[expose] def eagMonteCarloNum {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_samples : Fin M → EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) : ℝ :=
  ∑ i : Fin M, (q_samples i).ofLp ⬝ᵥ
    (((Ahat_samples i)⁻¹ * A₀ * (Ahat_samples i)⁻¹ - (Ahat_samples i)⁻¹) *ᵥ (q_samples i).ofLp)

/-- Untruncated EAG Monte Carlo denominator (Algorithm 2, line 926). -/
@[expose] def eagMonteCarloDenom {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_samples : Fin M → EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) : ℝ :=
  ∑ i : Fin M, (q_samples i).ofLp ⬝ᵥ
    (((Ahat_samples i)⁻¹ * A₀ * (Ahat_samples i)⁻¹) *ᵥ (q_samples i).ofLp)

/-- Untruncated EAG Monte Carlo augmentation factor (Algorithm 2, line 926). -/
@[expose] def eagMonteCarloAugFac {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_samples : Fin M → EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) : ℝ :=
  eagMonteCarloNum Ahat_samples q_samples A₀ / eagMonteCarloDenom Ahat_samples q_samples A₀

/-- Clamped untruncated EAG Monte Carlo augmentation factor `max 0 ·` (Algorithm 2, line 929). -/
@[expose] def eagMonteCarloAugFacClamped {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_samples : Fin M → EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) : ℝ :=
  max 0 (eagMonteCarloAugFac Ahat_samples q_samples A₀)

/-- **Unbiasedness of `teagMonteCarloSum`** (Algorithm 2, lines 888–921): both numerator and
denominator sums of `ES-T-S` and `ES-T-H` are unbiased Monte Carlo estimators of the corresponding
bootstrapped probe-vector expectations. -/
theorem teagMonteCarloSum_expectation {ν : Measure Ω'} {D_boot : Measure Ω}
    {Ahat_boot : Ω → Matrix ι ι ℝ} (A₀ : Matrix ι ι ℝ) (w : ℕ → ℝ) (N : ℕ)
    (hF_int : ∀ r s, Integrable (fun ω ↦
      (∑ k ∈ Finset.range (2 * N + 1),
        w k • (A₀⁻¹ * (-(Ahat_boot ω - A₀) * A₀⁻¹) ^ k)) r s) D_boot)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q)
    {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω' → Ω} {q : Fin M → Ω' → EuclideanSpace ℝ ι}
    (hX_meas : ∀ i, AEMeasurable (X i) ν) (hq_meas : ∀ i, AEMeasurable (q i) ν)
    (hX_law : ∀ i, ν.map (X i) = D_boot) (hq_law : ∀ i, ν.map (q i) = Q)
    (hIndep : ∀ i, X i ⟂ᵢ[ν] q i) :
    (M : ℝ)⁻¹ * ∫ ω',
        teagMonteCarloSum w N (fun i ↦ Ahat_boot (X i ω')) (fun i ↦ q i ω') A₀ ∂ν =
      ∫ ω, ∫ v : EuclideanSpace ℝ ι,
        ∑ k ∈ Finset.range (2 * N + 1),
          w k * (v.ofLp ⬝ᵥ ((A₀⁻¹ * (-(Ahat_boot ω - A₀) * A₀⁻¹) ^ k) *ᵥ v.ofLp)) ∂Q ∂D_boot := by
  let F : Ω → Matrix ι ι ℝ := fun ω ↦
    ∑ k ∈ Finset.range (2 * N + 1), w k • (A₀⁻¹ * (-(Ahat_boot ω - A₀) * A₀⁻¹) ^ k)
  have hsum_eq : ∀ (ω : Ω) (v : EuclideanSpace ℝ ι),
      ∑ k ∈ Finset.range (2 * N + 1),
        w k * (v.ofLp ⬝ᵥ ((A₀⁻¹ * (-(Ahat_boot ω - A₀) * A₀⁻¹) ^ k) *ᵥ v.ofLp)) =
      v.ofLp ⬝ᵥ (F ω *ᵥ v.ofLp) := fun ω v ↦ by
    simp only [F, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
  have h1 := fun i : Fin M ↦
    integral_indep_matrix_quadForm hF_int hQ_mem (hX_meas i) (hq_meas i) (hX_law i) (hq_law i)
      (hIndep i)
  simp_rw [teagMonteCarloSum_def, hsum_eq]
  rw [integral_finsetSum _ fun i _ ↦ (h1 i).1]
  simp_rw [(h1 _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM0]
  rfl

/-- **Unbiasedness of `eagMonteCarloNum`** (Algorithm 2, line 926). -/
theorem eagMonteCarloNum_expectation {ν : Measure Ω'} {D_boot : Measure Ω}
    [IsFiniteMeasure D_boot] {Ahat_boot : Ω → Matrix ι ι ℝ} (A₀ : Matrix ι ι ℝ)
    (hAhat_inv_memLp : ∀ r s, MemLp (fun ω ↦ (Ahat_boot ω)⁻¹ r s) 2 D_boot)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q)
    {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω' → Ω} {q : Fin M → Ω' → EuclideanSpace ℝ ι}
    (hX_meas : ∀ i, AEMeasurable (X i) ν) (hq_meas : ∀ i, AEMeasurable (q i) ν)
    (hX_law : ∀ i, ν.map (X i) = D_boot) (hq_law : ∀ i, ν.map (q i) = Q)
    (hIndep : ∀ i, X i ⟂ᵢ[ν] q i) :
    (M : ℝ)⁻¹ * ∫ ω',
        eagMonteCarloNum (fun i ↦ Ahat_boot (X i ω')) (fun i ↦ q i ω') A₀ ∂ν =
      ∫ ω, ∫ v : EuclideanSpace ℝ ι,
        v.ofLp ⬝ᵥ (((Ahat_boot ω)⁻¹ * A₀ * (Ahat_boot ω)⁻¹ - (Ahat_boot ω)⁻¹) *ᵥ
          v.ofLp) ∂Q ∂D_boot := by
  have hF_int : ∀ r s, Integrable (fun ω ↦
      ((Ahat_boot ω)⁻¹ * A₀ * (Ahat_boot ω)⁻¹ - (Ahat_boot ω)⁻¹) r s) D_boot := by
    have h1 : ∀ r s, MemLp (fun ω ↦ ((Ahat_boot ω)⁻¹ * A₀) r s) 2 D_boot := fun r s ↦ by
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun l _ ↦ (hAhat_inv_memLp r l).mul_const _
    intro r s
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    exact (integrable_finsetSum _ fun l _ ↦ (h1 r l).integrable_mul (hAhat_inv_memLp l s)).sub
      ((hAhat_inv_memLp r s).integrable one_le_two)
  have h1 := fun i : Fin M ↦
    integral_indep_matrix_quadForm hF_int hQ_mem (hX_meas i) (hq_meas i) (hX_law i) (hq_law i)
      (hIndep i)
  simp_rw [eagMonteCarloNum]
  rw [integral_finsetSum _ fun i _ ↦ (h1 i).1]
  simp_rw [(h1 _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM0]

/-- **Unbiasedness of `eagMonteCarloDenom`** (Algorithm 2, line 926). -/
theorem eagMonteCarloDenom_expectation {ν : Measure Ω'} {D_boot : Measure Ω}
    {Ahat_boot : Ω → Matrix ι ι ℝ} (A₀ : Matrix ι ι ℝ)
    (hAhat_inv_memLp : ∀ r s, MemLp (fun ω ↦ (Ahat_boot ω)⁻¹ r s) 2 D_boot)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q)
    {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω' → Ω} {q : Fin M → Ω' → EuclideanSpace ℝ ι}
    (hX_meas : ∀ i, AEMeasurable (X i) ν) (hq_meas : ∀ i, AEMeasurable (q i) ν)
    (hX_law : ∀ i, ν.map (X i) = D_boot) (hq_law : ∀ i, ν.map (q i) = Q)
    (hIndep : ∀ i, X i ⟂ᵢ[ν] q i) :
    (M : ℝ)⁻¹ * ∫ ω',
        eagMonteCarloDenom (fun i ↦ Ahat_boot (X i ω')) (fun i ↦ q i ω') A₀ ∂ν =
      ∫ ω, ∫ v : EuclideanSpace ℝ ι,
        v.ofLp ⬝ᵥ (((Ahat_boot ω)⁻¹ * A₀ * (Ahat_boot ω)⁻¹) *ᵥ v.ofLp) ∂Q ∂D_boot := by
  have hF_int : ∀ r s, Integrable (fun ω ↦
      ((Ahat_boot ω)⁻¹ * A₀ * (Ahat_boot ω)⁻¹) r s) D_boot := by
    have h1 : ∀ r s, MemLp (fun ω ↦ ((Ahat_boot ω)⁻¹ * A₀) r s) 2 D_boot := fun r s ↦ by
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun l _ ↦ (hAhat_inv_memLp r l).mul_const _
    intro r s
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun l _ ↦ (h1 r l).integrable_mul (hAhat_inv_memLp l s)
  have h1 := fun i : Fin M ↦
    integral_indep_matrix_quadForm hF_int hQ_mem (hX_meas i) (hq_meas i) (hX_law i) (hq_law i)
      (hIndep i)
  simp_rw [eagMonteCarloDenom]
  rw [integral_finsetSum _ fun i _ ↦ (h1 i).1]
  simp_rw [(h1 _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM0]

end Algorithm2

/-! ### 3. Counterexamples to Literal Section 7 Discrepancies -/

section Counterexamples

/-- Literal L792 numerator without the `(-1)^k` sign (`Z = Ahat - A`). -/
@[expose] def literalL792Num {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ)
    (q : ι → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 * N + 1),
    softWindowNum N k * (q ⬝ᵥ ((A⁻¹ * ((Ahat - A) * A⁻¹) ^ k) *ᵥ q))

/-- Literal L792 denominator without the `(-1)^k` sign (`Z = Ahat - A`). -/
@[expose] def literalL792Denom {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ)
    (q : ι → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 * N + 1),
    softWindowDenom N k * (q ⬝ᵥ ((A⁻¹ * ((Ahat - A) * A⁻¹) ^ k) *ᵥ q))

/-- **`1 × 1` counterexample to literal L681/L792/L847 sign omission**:
under all hypotheses of Theorem `\label{thm:eag}` (`A = 1`, `Ahat = (1/2) • 1`, `N = 1`),
omitting the minus sign in `(Z A⁻¹)^k` gives numerator `-3/8`, denominator `1/4`, and ratio
`-3/2 < 0`, violating `0 ≤ β₁ ≤ 1`; the repaired formula gives ratio `5/18 ∈ [0, 1]`. -/
theorem literalL792_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let q : Fin 1 → ℝ := fun _ ↦ 1
    A.PosDef ∧ Ahat.PosDef ∧ Ahat ≤ A ∧ ((2 : ℝ) • A - Ahat).PosDef ∧
      literalL792Num A Ahat q 1 = -3 / 8 ∧
      literalL792Denom A Ahat q 1 = 1 / 4 ∧
      literalL792Num A Ahat q 1 / literalL792Denom A Ahat q 1 = -3 / 2 ∧
      (∑ k ∈ Finset.range 3,
          softWindowNum 1 k * (q ⬝ᵥ ((A⁻¹ * (-(Ahat - A) * A⁻¹) ^ k) *ᵥ q))) /
      (∑ k ∈ Finset.range 3,
          softWindowDenom 1 k * (q ⬝ᵥ ((A⁻¹ * (-(Ahat - A) * A⁻¹) ^ k) *ᵥ q))) = 5 / 18 := by
  intro A Ahat q
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.le_iff]
    have h : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    simpa only [A, Ahat, h] using Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · have h : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 2 : ℝ) • 1 = (3 / 2 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    simpa only [A, Ahat, h] using Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3 / 2)
  · dsimp only [A, Ahat]
    simp [literalL792Num, Finset.sum_range_succ, softWindowNum_def, q, dotProduct, mulVec, sq,
      Matrix.mul_apply]
    norm_num
  · dsimp only [A, Ahat]
    simp [literalL792Denom, Finset.sum_range_succ, softWindowDenom_def, q, dotProduct, mulVec, sq,
      Matrix.mul_apply]
    norm_num
  · dsimp only [A, Ahat]
    simp [literalL792Num, literalL792Denom, Finset.sum_range_succ, softWindowNum_def,
      softWindowDenom_def, q, dotProduct, mulVec, sq, Matrix.mul_apply]
    norm_num
  · dsimp only [A, Ahat]
    simp [Finset.sum_range_succ, softWindowNum_def, softWindowDenom_def, q, dotProduct, mulVec, sq,
      Matrix.mul_apply]
    norm_num

end Counterexamples

end Papers.arxiv_2010_09656
