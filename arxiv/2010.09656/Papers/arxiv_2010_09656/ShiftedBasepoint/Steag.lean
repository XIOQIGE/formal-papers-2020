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

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2010_09656.ShiftedBasepoint.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Shifted Base-Point Theorem 10.2 (`thm:steag`) and `Fin 1` Counterexamples (`arXiv:2010.09656v5`)

Formalization of Theorem 10.2 (`thm:steag`, Section 10, lines 1250–1272) and explicit `1 × 1`
counterexamples to literal discrepancies in Philip A. Etter and Lexing Ying, *Operator Shifting
for Noisy Elliptic Systems* (`arXiv:2010.09656v5`):

1. **Expectation positivity (`eq:posPoly`, line 1162)**: `posSemidef_pow_mul_sub_smul_ge`,
   `posSemidef_integral_of_ae`, `posSemidef_integral_pow_mul_sub_smul`,
   `posSemidef_integral_shiftedPrimmNum`, `shiftedPrimmNum_aeval_le_denom`.
2. **Monotonicity, bounds, and convergence (Theorem 10.2, `thm:steag`)**:
   `shiftedTruncFac`, `shiftedTruncFac_monotone`, `shiftedTruncFac_mem_Icc`,
   `shiftedTruncFac_tendsto`, `quadratic_error_antitone_on_Iic`,
   `shiftedTruncFac_quadratic_error_chain`, `shifted_trace_probe_eq`,
   `accelTruncFac_tendsto_of_alpha`.
3. **Counterexamples (`Fin 1`)**: `literalL1100_counterexample` (omitted minus sign at L1133/L1253),
   `literalAlpha_lt_one_counterexample` (literal `α < 1` at L1285), and
   `literalThm10_2_dupAlpha_counterexample` (duplicate `α⁻ᵏ` factor in Theorem 10.2 L1253).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2010_09656

section ShiftedSteag

private lemma geom_sub_eq_sum_mul (x η : ℝ) : ∀ k : ℕ,
    x ^ k - η ^ k = (∑ m ∈ Finset.range k, x ^ (k - 1 - m) * η ^ m) * (x - η)
  | 0 => by simp
  | k + 1 => by
    have ih := geom_sub_eq_sum_mul x η k
    rw [Finset.sum_range_succ, add_mul]
    have hsplit : ∑ m ∈ Finset.range k, x ^ (k + 1 - 1 - m) * η ^ m =
        x * ∑ m ∈ Finset.range k, x ^ (k - 1 - m) * η ^ m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [show k + 1 - 1 - m = (k - 1 - m) + 1 by omega, pow_succ]; ring
    rw [hsplit, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_assoc, ← ih]; ring

private lemma scalar_pow_sub_eta_pow_ge {x η : ℝ} (hx : 0 ≤ x) (hη : 0 ≤ η) (j k : ℕ) :
    (k : ℝ) * η ^ (j + k - 1) * (x - η) ≤ x ^ j * (x ^ k - η ^ k) := by
  have h1 : ∀ m : ℕ, η ^ m * (x - η) ≤ x ^ m * (x - η) := fun m ↦ by
    have hpos : 0 ≤ (x ^ m - η ^ m) * (x - η) := by
      rcases le_total x η with hle | hge
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ hx hle m)) (sub_nonpos.mpr hle)
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hη hge m)) (sub_nonneg.mpr hge)
    linarith
  cases k with
  | zero => simp
  | succ k' =>
    have hgeom : x ^ (k' + 1) - η ^ (k' + 1) =
        (∑ m ∈ Finset.range (k' + 1), x ^ (k' - m) * η ^ m) * (x - η) := by
      simpa only [Nat.add_sub_cancel] using geom_sub_eq_sum_mul x η (k' + 1)
    calc ((k' + 1 : ℕ) : ℝ) * η ^ (j + (k' + 1) - 1) * (x - η)
        = ∑ m ∈ Finset.range (k' + 1), η ^ m * (η ^ (j + (k' - m)) * (x - η)) := by
          have hexp : ∀ m ∈ Finset.range (k' + 1),
              η ^ m * (η ^ (j + (k' - m)) * (x - η)) =
                η ^ (j + (k' + 1) - 1) * (x - η) := fun m hm ↦ by
            rw [Finset.mem_range] at hm
            rw [← mul_assoc, ← pow_add, show m + (j + (k' - m)) = j + (k' + 1) - 1 by omega]
          rw [Finset.sum_congr rfl hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_assoc]
      _ ≤ ∑ m ∈ Finset.range (k' + 1), η ^ m * (x ^ (j + (k' - m)) * (x - η)) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (h1 _) (pow_nonneg hη m)
      _ = x ^ j * (x ^ (k' + 1) - η ^ (k' + 1)) := by
          rw [hgeom, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [pow_add]; ring

lemma posSemidef_pow_mul_sub_smul_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {η : ℝ} (hη : 0 ≤ η) (j k : ℕ) :
    ((k : ℝ) * η ^ (j + k - 1)) • (X - η • (1 : Matrix ι ι ℝ)) ≤
      X ^ j * (X ^ k - η ^ k • (1 : Matrix ι ι ℝ)) := by
  let p : Polynomial ℝ := Polynomial.X ^ j * (Polynomial.X ^ k - Polynomial.C (η ^ k)) -
    Polynomial.C ((k : ℝ) * η ^ (j + k - 1)) * (Polynomial.X - Polynomial.C η)
  have hdiff : X ^ j * (X ^ k - η ^ k • (1 : Matrix ι ι ℝ)) -
      ((k : ℝ) * η ^ (j + k - 1)) • (X - η • (1 : Matrix ι ι ℝ)) = Polynomial.aeval X p := by
    simp only [p, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_pow, one_pow, smul_smul]
  rw [Matrix.le_iff, hdiff, aeval_eq_spectral_diagonal hX.1 p]
  have hdiag : (diagonal fun i ↦ p.eval (hX.1.eigenvalues i)).PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i
    simp only [p, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    linarith [scalar_pow_sub_eta_pow_ge (hX.eigenvalues_nonneg i) hη j k]
  simpa only [Matrix.star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (hX.1.eigenvectorUnitary : Matrix ι ι ℝ)

lemma posSemidef_integral_of_ae {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {M : Ω → Matrix ι ι ℝ}
    (hM_psd : ∀ᵐ ω ∂μ, (M ω).PosSemidef) (hM_int : Integrable M μ) :
    (∫ ω, M ω ∂μ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · change (∫ ω, M ω ∂μ)ᵀ = ∫ ω, M ω ∂μ
    let T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := transpose_add, map_smul' := fun c A ↦ by simp }
    have htr : ∫ ω, (M ω)ᵀ ∂μ = (∫ ω, M ω ∂μ)ᵀ := ContinuousLinearMap.integral_comp_comm T hM_int
    rw [← htr]; exact integral_congr_ae (by filter_upwards [hM_psd] with ω hω; exact hω.1.eq)
  · let Q : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ x ⬝ᵥ A *ᵥ x
        map_add' := fun A B ↦ by simp [add_mulVec, dotProduct_add]
        map_smul' := fun c A ↦ by simp [smul_mulVec, dotProduct_smul] }
    have hq : ∫ ω, x ⬝ᵥ (M ω *ᵥ x) ∂μ = x ⬝ᵥ ((∫ ω, M ω ∂μ) *ᵥ x) :=
      ContinuousLinearMap.integral_comp_comm Q hM_int
    rw [star_trivial, ← hq]
    exact integral_nonneg_of_ae (by
      filter_upwards [hM_psd] with ω hω
      simpa only [Pi.zero_apply, star_trivial] using hω.dotProduct_mulVec_nonneg x)

lemma loewner_integral_mono_ae {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {M N : Ω → Matrix ι ι ℝ}
    (h_le : ∀ᵐ ω ∂μ, M ω ≤ N ω) (hM : Integrable M μ) (hN : Integrable N μ) :
    ∫ ω, M ω ∂μ ≤ ∫ ω, N ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hN hM]
  exact posSemidef_integral_of_ae (by filter_upwards [h_le] with ω hω; exact Matrix.le_iff.mp hω)
    (hN.sub hM)

lemma posSemidef_integral_pow_mul_sub_smul {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    {Xhat : Ω → Matrix ι ι ℝ} (hX_psd : ∀ᵐ ω ∂μ, (Xhat ω).PosSemidef)
    {η : ℝ} (hη : 0 ≤ η) (hmean : η • (1 : Matrix ι ι ℝ) ≤ ∫ ω, Xhat ω ∂μ) (j k : ℕ)
    (hX_int : Integrable Xhat μ)
    (hprod_int : Integrable (fun ω ↦ Xhat ω ^ j * (Xhat ω ^ k - η ^ k • (1 : Matrix ι ι ℝ))) μ) :
    (0 : Matrix ι ι ℝ) ≤ ∫ ω, Xhat ω ^ j * (Xhat ω ^ k - η ^ k • (1 : Matrix ι ι ℝ)) ∂μ := by
  have hle : ∀ᵐ ω ∂μ, ((k : ℝ) * η ^ (j + k - 1)) • (Xhat ω - η • (1 : Matrix ι ι ℝ)) ≤
      Xhat ω ^ j * (Xhat ω ^ k - η ^ k • (1 : Matrix ι ι ℝ)) := by
    filter_upwards [hX_psd] with ω hω; exact posSemidef_pow_mul_sub_smul_ge hω hη j k
  have hsub : Integrable (fun ω ↦ Xhat ω - η • (1 : Matrix ι ι ℝ)) μ :=
    hX_int.sub (integrable_const _)
  have hlin : Integrable
      (fun ω ↦ ((k : ℝ) * η ^ (j + k - 1)) • (Xhat ω - η • (1 : Matrix ι ι ℝ))) μ :=
    hsub.fun_smul_eNorm _
  have h_mono := loewner_integral_mono_ae hle hlin hprod_int
  have hlhs : ∫ ω, ((k : ℝ) * η ^ (j + k - 1)) • (Xhat ω - η • (1 : Matrix ι ι ℝ)) ∂μ =
      ((k : ℝ) * η ^ (j + k - 1)) • ((∫ ω, Xhat ω ∂μ) - η • (1 : Matrix ι ι ℝ)) := by
    rw [integral_smul, integral_sub hX_int (integrable_const _), integral_const, probReal_univ,
      one_smul]
  rw [hlhs] at h_mono
  have hpsd_diff : (0 : Matrix ι ι ℝ) ≤
      ((k : ℝ) * η ^ (j + k - 1)) • ((∫ ω, Xhat ω ∂μ) - η • (1 : Matrix ι ι ℝ)) := by
    rw [Matrix.le_iff, sub_zero]; exact (Matrix.le_iff.mp hmean).smul (by positivity)
  exact hpsd_diff.trans h_mono

lemma shiftedPrimmNum_aeval_eq_sum {R : Type*} [Ring R] [Algebra ℝ R] (α : ℝ) (k : ℕ) (X : R) :
    Polynomial.aeval X (shiftedPrimmNum α k) =
      ∑ j ∈ Finset.range (k + 1), X ^ (k - j) * (X ^ j - shiftedEta α ^ j • (1 : R)) := by
  rw [shiftedPrimmNum_def, map_sub, map_mul, aeval_X_pow, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      Polynomial.aeval X (Polynomial.C (shiftedEta α ^ j) * Polynomial.X ^ (k - j)) =
        shiftedEta α ^ j • X ^ (k - j) := fun j _ ↦ by
    rw [map_mul, aeval_X_pow, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hrhs : ∑ j ∈ Finset.range (k + 1), X ^ (k - j) * (X ^ j - shiftedEta α ^ j • (1 : R)) =
      ∑ j ∈ Finset.range (k + 1), (X ^ k - shiftedEta α ^ j • X ^ (k - j)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [mul_sub, ← pow_add, Nat.sub_add_cancel (by omega), Algebra.mul_smul_comm, mul_one]
  rw [hrhs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]

lemma posSemidef_integral_shiftedPrimmNum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    {Xhat : Ω → Matrix ι ι ℝ} (hX_psd : ∀ᵐ ω ∂μ, (Xhat ω).PosSemidef)
    {α : ℝ} (hα : 1 ≤ α) (hmean : shiftedEta α • (1 : Matrix ι ι ℝ) ≤ ∫ ω, Xhat ω ∂μ)
    (m : ℕ) (h_int : ∀ e ≤ max 1 m, Integrable (fun ω ↦ Xhat ω ^ e) μ) :
    (0 : Matrix ι ι ℝ) ≤ ∫ ω, Polynomial.aeval (Xhat ω) (shiftedPrimmNum α m) ∂μ := by
  simp_rw [shiftedPrimmNum_aeval_eq_sum]
  have h1 : Integrable Xhat μ := by simpa using h_int 1 (le_max_left 1 m)
  have hterm_int : ∀ j ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ Xhat ω ^ (m - j) * (Xhat ω ^ j - shiftedEta α ^ j • (1 : Matrix ι ι ℝ))) μ := by
    intro j hj; rw [Finset.mem_range] at hj
    have heq : (fun ω ↦ Xhat ω ^ (m - j) * (Xhat ω ^ j - shiftedEta α ^ j • (1 : Matrix ι ι ℝ))) =
        (fun ω ↦ Xhat ω ^ m - shiftedEta α ^ j • Xhat ω ^ (m - j)) := by
      ext ω; rw [mul_sub, ← pow_add, Nat.sub_add_cancel (by omega), Matrix.mul_smul, Matrix.mul_one]
    rw [heq]
    have hs : Integrable (fun ω ↦ shiftedEta α ^ j • Xhat ω ^ (m - j)) μ :=
      (h_int (m - j) (by omega)).fun_smul_eNorm _
    exact (h_int m (le_max_right 1 m)).sub hs
  rw [integral_finsetSum _ hterm_int]
  refine Finset.sum_induction _ (fun M : Matrix ι ι ℝ ↦ (0 : Matrix ι ι ℝ) ≤ M)
    (fun M N hM hN ↦ by rw [Matrix.le_iff, sub_zero] at hM hN ⊢; exact hM.add hN)
    le_rfl fun j hj ↦ posSemidef_integral_pow_mul_sub_smul μ hX_psd (shiftedEta_nonneg hα) hmean
      (m - j) j h1 (hterm_int j hj)

lemma shiftedPrimmNum_aeval_le_denom {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ}
    (hα : 1 ≤ α) {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (m : ℕ) :
    Polynomial.aeval X (shiftedPrimmNum α m) ≤ Polynomial.aeval X (shiftedPrimmDenom m) := by
  rw [Matrix.le_iff, shiftedPrimmNum_def, shiftedPrimmDenom_def, map_sub, sub_sub_cancel, map_sum]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h1 h2 ↦ h1.add h2) PosSemidef.zero
    fun j _ ↦ ?_
  rw [map_mul, aeval_X_pow, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hpow : (X ^ (m - j)).PosSemidef := by
    have h := aeval_eq_spectral_diagonal hX.1 (Polynomial.X ^ (m - j))
    simp only [map_pow, aeval_X, eval_pow, eval_X] at h
    rw [h, Matrix.star_eq_conjTranspose]
    exact ((posSemidef_diagonal_iff).2 fun i ↦
      pow_nonneg (hX.eigenvalues_nonneg i) _).mul_mul_conjTranspose_same _
  exact hpow.smul (pow_nonneg (shiftedEta_nonneg hα) j)

/-- Primitive numerator trace moment `a_m`. -/
def primmNumTrace {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (α : ℝ) (m : ℕ) : ℝ :=
  ∫ ω, (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedPrimmNum α m) * S).trace ∂μ

/-- Primitive denominator trace moment `b_m`. -/
def primmDenomTrace {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (m : ℕ) : ℝ :=
  ∫ ω, (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedPrimmDenom m) * S).trace ∂μ

/-- Shifted truncated augmentation numerator `E[tr(Sᵀ Ω_α^N(Xhat) S)]`. -/
def shiftedTruncNum {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∫ ω, (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedGenPolyNum α N) * S).trace ∂μ

lemma shiftedTruncNum_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (μ : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (α : ℝ) (N : ℕ) :
    shiftedTruncNum μ Xhat S α N =
      ∫ ω, (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedGenPolyNum α N) * S).trace ∂μ := rfl

/-- Shifted truncated augmentation denominator `E[tr(Sᵀ Ω_{α,*}^N(Xhat) S)]`. -/
def shiftedTruncDenom {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (μ : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (N : ℕ) : ℝ :=
  ∫ ω, (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedGenPolyDenom N) * S).trace ∂μ

lemma shiftedTruncDenom_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (μ : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (N : ℕ) :
    shiftedTruncDenom μ Xhat S N =
      ∫ ω, (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedGenPolyDenom N) * S).trace ∂μ := rfl

/-- Shifted truncated augmentation factor `β_N`. -/
def shiftedTruncFac {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  shiftedTruncNum μ Xhat S α N / shiftedTruncDenom μ Xhat S N

lemma shiftedTruncFac_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (μ : Measure Ω) (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ)
    (α : ℝ) (N : ℕ) :
    shiftedTruncFac μ Xhat S α N =
      shiftedTruncNum μ Xhat S α N / shiftedTruncDenom μ Xhat S N := rfl

lemma trace_sandwich_integral_comm {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype ι] [DecidableEq ι] [Fintype κ] {M : Ω → Matrix ι ι ℝ} (S : Matrix ι κ ℝ)
    (hM : Integrable M μ) :
    ∫ ω, (Sᵀ * M ω * S).trace ∂μ = (Sᵀ * (∫ ω, M ω ∂μ) * S).trace := by
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (Sᵀ * A * S).trace
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
      map_smul' := fun c A ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, RingHom.id_apply, smul_eq_mul] }
  exact ContinuousLinearMap.integral_comp_comm L hM

lemma integrable_trace_sandwich {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {M : Ω → Matrix ι ι ℝ} (S : Matrix ι κ ℝ)
    (hM : Integrable M μ) : Integrable (fun ω ↦ (Sᵀ * M ω * S).trace) μ := by
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (Sᵀ * A * S).trace
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
      map_smul' := fun c A ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, RingHom.id_apply, smul_eq_mul] }
  exact L.integrable_comp hM

lemma trace_sandwich_nonneg_of_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (S : Matrix ι κ ℝ) : 0 ≤ (Sᵀ * P * S).trace := by
  classical
  exact (hP.conjTranspose_mul_mul_same S).trace_nonneg

lemma posDef_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (e : ℕ) : (P ^ e).PosDef := by
  have h := aeval_eq_spectral_diagonal hP.1 (Polynomial.X ^ e)
  simp only [map_pow, aeval_X, eval_pow, eval_X] at h
  rw [h]
  have hdiag : (diagonal fun i ↦ hP.1.eigenvalues i ^ e).PosDef :=
    (posDef_diagonal_iff).2 fun i ↦ pow_pos (hP.eigenvalues_pos i) e
  exact (Unitary.isUnit_coe (U := hP.1.eigenvectorUnitary)).posDef_star_right_conjugate_iff.mpr
    hdiag

lemma posDef_trace_sandwich_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) {S : Matrix ι κ ℝ} (hS : S ≠ 0) :
    0 < (Sᵀ * P * S).trace := by
  classical
  have hcol : ∃ l : κ, (fun i ↦ S i l) ≠ 0 := by
    by_contra! hall; apply hS; ext i j; exact congrFun (hall j) i
  obtain ⟨l, hl⟩ := hcol
  have hsym : ∀ a b, P a b = P b a := fun a b ↦ by
    have he := congrFun (congrFun hP.1.eq b) a
    simpa only [Matrix.conjTranspose_apply, star_trivial] using he
  have hentry : ∀ j, (Sᵀ * P * S) j j = (fun i ↦ S i j) ⬝ᵥ P *ᵥ (fun i ↦ S i j) := fun j ↦ by
    simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hsym i r]; ring
  rw [trace]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨l, Finset.mem_univ l, ?_⟩
  · rw [diag_apply, hentry]; exact hP.posSemidef.dotProduct_mulVec_nonneg _
  · rw [diag_apply, hentry]; exact hP.dotProduct_mulVec_pos hl

lemma integral_pos_of_pos_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) (hf_int : Integrable f μ) :
    0 < ∫ ω, f ω ∂μ := by
  have hnn : 0 ≤ᵐ[μ] f := by filter_upwards [hf_pos] with ω hω; exact hω.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (fun heq ↦ ?_)
  have hzero : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hf_int).mp heq.symm
  obtain ⟨ω, h1, h2⟩ := (hf_pos.and hzero).exists
  exact h1.ne' h2

lemma primmDenomTrace_pos {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Xhat : Ω → Matrix ι ι ℝ} (hX_pd : ∀ᵐ ω ∂μ, (Xhat ω).PosDef)
    {S : Matrix ι κ ℝ} (hS : S ≠ 0) (m : ℕ) (h_int : Integrable (fun ω ↦ Xhat ω ^ m) μ) :
    0 < primmDenomTrace μ Xhat S m := by
  rw [primmDenomTrace]
  have heq : (fun ω ↦ (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedPrimmDenom m) * S).trace) =
      (fun ω ↦ (m + 1 : ℝ) * (Sᵀ * Xhat ω ^ m * S).trace) := by
    ext ω
    simp only [shiftedPrimmDenom_def, map_mul, aeval_C, aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.mul_smul,
      Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [heq]
  refine integral_pos_of_pos_ae ?_ ((integrable_trace_sandwich S h_int).const_mul _)
  filter_upwards [hX_pd] with ω hω
  exact mul_pos (by positivity) (posDef_trace_sandwich_pos (posDef_pow hω m) hS)

private lemma integrable_shiftedPrimmNum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {Xhat : Ω → Matrix ι ι ℝ} (α : ℝ) (m : ℕ)
    (h_int : ∀ e ≤ m, Integrable (fun ω ↦ Xhat ω ^ e) μ) :
    Integrable (fun ω ↦ Polynomial.aeval (Xhat ω) (shiftedPrimmNum α m)) μ := by
  simp_rw [shiftedPrimmNum_aeval_eq_sum]
  refine integrable_finsetSum _ fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  have heq : (fun ω ↦ Xhat ω ^ (m - j) * (Xhat ω ^ j - shiftedEta α ^ j • (1 : Matrix ι ι ℝ))) =
      (fun ω ↦ Xhat ω ^ m - shiftedEta α ^ j • Xhat ω ^ (m - j)) := by
    ext ω; rw [mul_sub, ← pow_add, Nat.sub_add_cancel (by omega), Matrix.mul_smul, Matrix.mul_one]
  rw [heq]
  have hs : Integrable (fun ω ↦ shiftedEta α ^ j • Xhat ω ^ (m - j)) μ :=
    (h_int (m - j) (by omega)).fun_smul_eNorm _
  exact (h_int m le_rfl).sub hs

private lemma integrable_shiftedPrimmDenom {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {Xhat : Ω → Matrix ι ι ℝ} (m : ℕ)
    (h_int : Integrable (fun ω ↦ Xhat ω ^ m) μ) :
    Integrable (fun ω ↦ Polynomial.aeval (Xhat ω) (shiftedPrimmDenom m)) μ := by
  have heq : (fun ω ↦ Polynomial.aeval (Xhat ω) (shiftedPrimmDenom m)) =
      (fun ω ↦ (m + 1 : ℝ) • Xhat ω ^ m) := by
    ext ω
    simp only [shiftedPrimmDenom_def, map_mul, aeval_C, aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [heq]; exact h_int.fun_smul_eNorm _

lemma shiftedPrimm_cross_ineq {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Xhat : Ω → Matrix ι ι ℝ} (hX_psd : ∀ᵐ ω ∂μ, (Xhat ω).PosSemidef)
    (S : Matrix ι κ ℝ) {α : ℝ} (hα : 1 ≤ α)
    (hmean : shiftedEta α • (1 : Matrix ι ι ℝ) ≤ ∫ ω, Xhat ω ∂μ)
    {k : ℕ} (hk : 1 ≤ k) (h_int : ∀ e ≤ k, Integrable (fun ω ↦ Xhat ω ^ e) μ) :
    primmNumTrace μ Xhat S α (k - 1) * primmDenomTrace μ Xhat S k ≤
      primmNumTrace μ Xhat S α k * primmDenomTrace μ Xhat S (k - 1) := by
  let η := shiftedEta α
  have hη : 0 ≤ η := shiftedEta_nonneg hα
  let T : ℕ → ℝ := fun e ↦ ∫ ω, (Sᵀ * Xhat ω ^ e * S).trace ∂μ
  have hT_int : ∀ e ≤ k, Integrable (fun ω ↦ (Sᵀ * Xhat ω ^ e * S).trace) μ :=
    fun e he ↦ integrable_trace_sandwich S (h_int e he)
  have hT_nn : ∀ e ≤ k, 0 ≤ T e := fun e _ ↦ integral_nonneg_of_ae (by
    filter_upwards [hX_psd] with ω hω
    simpa only [Pi.zero_apply] using trace_sandwich_nonneg_of_posSemidef (hω.pow e) S)
  have ha_eq : ∀ m ≤ k, primmNumTrace μ Xhat S α m =
      (m + 1 : ℝ) * T m - ∑ j ∈ Finset.range (m + 1), η ^ j * T (m - j) := by
    intro m hm; rw [primmNumTrace]
    have hpt : (fun ω ↦ (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedPrimmNum α m) * S).trace) =
        (fun ω ↦ (m + 1 : ℝ) * (Sᵀ * Xhat ω ^ m * S).trace -
          ∑ j ∈ Finset.range (m + 1), η ^ j * (Sᵀ * Xhat ω ^ (m - j) * S).trace) := by
      ext ω
      simp only [shiftedPrimmNum_def, η, map_sub, map_mul, aeval_X_pow, aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_sum, Matrix.mul_sub,
        Matrix.sub_mul, trace_sub, Matrix.mul_sum, Matrix.sum_mul, trace_sum,
        Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    rw [hpt, integral_sub ((hT_int m hm).const_mul _)
      (integrable_finsetSum _ fun j hj ↦ by
        rw [Finset.mem_range] at hj; exact (hT_int (m - j) (by omega)).const_mul _),
      integral_finsetSum _ fun j hj ↦ by
        rw [Finset.mem_range] at hj; exact (hT_int (m - j) (by omega)).const_mul _,
      integral_const_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hb_eq : ∀ m ≤ k, primmDenomTrace μ Xhat S m = (m + 1 : ℝ) * T m := by
    intro m _; rw [primmDenomTrace]
    have hpt : (fun ω ↦ (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedPrimmDenom m) * S).trace) =
        (fun ω ↦ (m + 1 : ℝ) * (Sᵀ * Xhat ω ^ m * S).trace) := by
      ext ω
      simp only [shiftedPrimmDenom_def, map_mul, aeval_C, aeval_X_pow,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.mul_smul,
        Matrix.smul_mul, trace_smul, smul_eq_mul]
    rw [hpt, integral_const_mul]
  rw [ha_eq k le_rfl, ha_eq (k - 1) (by omega), hb_eq k le_rfl, hb_eq (k - 1) (by omega)]
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hk]
  rw [hcast]
  have hdiff_eq :
      ((k + 1 : ℝ) * T k - ∑ j ∈ Finset.range (k + 1), η ^ j * T (k - j)) * ((k : ℝ) * T (k - 1)) -
        ((k : ℝ) * T (k - 1) - ∑ j ∈ Finset.range k, η ^ j * T (k - 1 - j)) *
          ((k + 1 : ℝ) * T k) =
      (k : ℝ) * ∑ j ∈ Finset.range k, η ^ j * (T k * T (k - 1 - j) - T (k - 1) * T (k - j)) +
        ∑ j ∈ Finset.range k,
          (T k * (η ^ j * T (k - 1 - j)) - (η * T (k - 1)) * (η ^ (k - 1) * T 0)) := by
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hsum_tail : ∑ j ∈ Finset.range k, (η * T (k - 1)) * (η ^ (k - 1) * T 0) =
        (k : ℝ) * (η ^ k * T 0 * T (k - 1)) := by
      have hexp : ∀ j ∈ Finset.range k,
          (η * T (k - 1)) * (η ^ (k - 1) * T 0) = η ^ k * T 0 * T (k - 1) := fun _ _ ↦ by
        calc (η * T (k - 1)) * (η ^ (k - 1) * T 0) = (η ^ 1 * η ^ (k - 1)) * T 0 * T (k - 1) := by
              rw [pow_one]; ring
          _ = η ^ (1 + (k - 1)) * T 0 * T (k - 1) := by rw [← pow_add]
          _ = _ := by rw [Nat.add_sub_of_le hk]
      rw [Finset.sum_congr rfl hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs1 : ∑ j ∈ Finset.range k, η ^ j * (T k * T (k - 1 - j) - T (k - 1) * T (k - j)) =
        T k * ∑ j ∈ Finset.range k, η ^ j * T (k - 1 - j) -
          T (k - 1) * ∑ j ∈ Finset.range k, η ^ j * T (k - j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : ∑ j ∈ Finset.range k,
          (T k * (η ^ j * T (k - 1 - j)) - (η * T (k - 1)) * (η ^ (k - 1) * T 0)) =
        T k * ∑ j ∈ Finset.range k, η ^ j * T (k - 1 - j) -
          (k : ℝ) * (η ^ k * T 0 * T (k - 1)) := by
      rw [Finset.sum_sub_distrib, hsum_tail, ← Finset.mul_sum]
    simp only [hs1, hs2]; ring
  have h1_nonneg : 0 ≤ (k : ℝ) * ∑ j ∈ Finset.range k,
      η ^ j * (T k * T (k - 1 - j) - T (k - 1) * T (k - j)) := by
    refine mul_nonneg (Nat.cast_nonneg k) (Finset.sum_nonneg fun j hj ↦ ?_)
    rw [Finset.mem_range] at hj
    refine mul_nonneg (pow_nonneg hη j) ?_
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
    · simp only [Nat.sub_zero]; linarith
    · have hineq := inequalitylemma μ hX_psd S (j := k - j) (k := k - 1) (r := 1)
        (by omega) (by omega) fun e he ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> exact hT_int _ (by omega)
      rw [show k - 1 + 1 = k by omega, show k - j - 1 = k - 1 - j by omega] at hineq
      linarith
  have h_pow_trace : ∀ j₁ k₁ : ℕ, j₁ + k₁ ≤ k →
      η ^ k₁ * T j₁ ≤ T (j₁ + k₁) := fun j₁ k₁ hle ↦ by
    have hprod : Integrable (fun ω ↦ Xhat ω ^ j₁ * (Xhat ω ^ k₁ - η ^ k₁ • (1 : Matrix ι ι ℝ)))
        μ := by
      have heq : (fun ω ↦ Xhat ω ^ j₁ * (Xhat ω ^ k₁ - η ^ k₁ • (1 : Matrix ι ι ℝ))) =
          (fun ω ↦ Xhat ω ^ (j₁ + k₁) - η ^ k₁ • Xhat ω ^ j₁) := by
        ext ω; rw [mul_sub, ← pow_add, Matrix.mul_smul, Matrix.mul_one]
      rw [heq]
      have hs : Integrable (fun ω ↦ η ^ k₁ • Xhat ω ^ j₁) μ :=
        (h_int j₁ (by omega)).fun_smul_eNorm _
      exact (h_int (j₁ + k₁) hle).sub hs
    have h1_int : Integrable Xhat μ := by simpa only [pow_one] using h_int 1 hk
    have hpsd := posSemidef_integral_pow_mul_sub_smul μ hX_psd hη hmean j₁ k₁ h1_int hprod
    have htr := trace_sandwich_nonneg_of_posSemidef (by
      have h0 := Matrix.le_iff.mp hpsd; rwa [sub_zero] at h0) S
    rw [← trace_sandwich_integral_comm μ S hprod] at htr
    have heq : (fun ω ↦ (Sᵀ * (Xhat ω ^ j₁ * (Xhat ω ^ k₁ - η ^ k₁ • 1)) * S).trace) =
        (fun ω ↦ (Sᵀ * Xhat ω ^ (j₁ + k₁) * S).trace -
          η ^ k₁ * (Sᵀ * Xhat ω ^ j₁ * S).trace) := by
      ext ω; simp [Matrix.mul_sub, Matrix.sub_mul, ← pow_add, smul_eq_mul]
    rw [heq, integral_sub (hT_int (j₁ + k₁) hle) ((hT_int j₁ (by omega)).const_mul _),
      integral_const_mul] at htr
    linarith
  have h2_nonneg : 0 ≤ ∑ j ∈ Finset.range k,
      (T k * (η ^ j * T (k - 1 - j)) - (η * T (k - 1)) * (η ^ (k - 1) * T 0)) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    have ha1 : η * T (k - 1) ≤ T k := by
      have h := h_pow_trace (k - 1) 1 (by omega); rwa [pow_one, Nat.sub_add_cancel hk] at h
    have ha2 : η ^ (k - 1) * T 0 ≤ η ^ j * T (k - 1 - j) := by
      have h := h_pow_trace 0 (k - 1 - j) (by omega); rw [zero_add] at h
      calc η ^ (k - 1) * T 0 = η ^ j * (η ^ (k - 1 - j) * T 0) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
        _ ≤ η ^ j * T (k - 1 - j) := mul_le_mul_of_nonneg_left h (pow_nonneg hη j)
    linarith [mul_le_mul ha1 ha2 (mul_nonneg (pow_nonneg hη _) (hT_nn 0 (Nat.zero_le k)))
      (hT_nn k le_rfl)]
  have hidx : Finset.range (k - 1 + 1) = Finset.range k := by rw [Nat.sub_add_cancel hk]
  rw [hidx] at *
  linarith

/-- Monotonicity of partial-sum ratios (`lem:monotonic`). -/
lemma monotone_ratio_of_cross_mul {a b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    (hcross : ∀ k ≥ 1, a (k - 1) * b k ≤ a k * b (k - 1)) :
    Monotone (fun N ↦ (∑ k ∈ Finset.range (N + 1), a k) /
      (∑ k ∈ Finset.range (N + 1), b k)) := by
  have hratio : ∀ j k, j ≤ k → a j / b j ≤ a k / b k := by
    intro j k hjk
    induction k with
    | zero =>
      have hj0 : j = 0 := by omega
      rw [hj0]
    | succ k ih =>
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · rfl
      · refine (ih (by omega)).trans ?_
        rw [div_le_div_iff₀ (hb k) (hb (k + 1))]
        simpa only [Nat.add_sub_cancel] using hcross (k + 1) (by omega)
  refine monotone_nat_of_le_succ fun N ↦ ?_
  have hS0 : 0 < ∑ k ∈ Finset.range (N + 1), b k :=
    Finset.sum_pos (fun k _ ↦ hb k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  have hS1 : 0 < ∑ k ∈ Finset.range (N + 2), b k :=
    Finset.sum_pos (fun k _ ↦ hb k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos (N + 1))⟩
  rw [div_le_div_iff₀ hS0 hS1, Finset.sum_range_succ (n := N + 1),
    Finset.sum_range_succ (n := N + 1)]
  have hcross_sum : (∑ k ∈ Finset.range (N + 1), a k) * b (N + 1) ≤
      a (N + 1) * ∑ k ∈ Finset.range (N + 1), b k := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hr := hratio k (N + 1) (by omega)
    rwa [div_le_div_iff₀ (hb k) (hb (N + 1))] at hr
  linarith

private lemma shiftedTruncNum_eq_sum {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype ι] [DecidableEq ι] [Fintype κ] (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ)
    (α : ℝ) (N : ℕ) (h_int : ∀ e ≤ N, Integrable (fun ω ↦ Xhat ω ^ e) μ) :
    shiftedTruncNum μ Xhat S α N = ∑ m ∈ Finset.range (N + 1), primmNumTrace μ Xhat S α m := by
  rw [shiftedTruncNum]
  have heq : (fun ω ↦ (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedGenPolyNum α N) * S).trace) =
      (fun ω ↦ ∑ m ∈ Finset.range (N + 1),
        (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedPrimmNum α m) * S).trace) := by
    ext ω; simp [shiftedGenPolyNum_def, map_sum, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  rw [heq, integral_finsetSum _ fun m hm ↦ ?_]
  · rfl
  · rw [Finset.mem_range] at hm
    exact integrable_trace_sandwich S (integrable_shiftedPrimmNum α m fun e he ↦ h_int e (by omega))

private lemma shiftedTruncDenom_eq_sum {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype ι] [DecidableEq ι] [Fintype κ] (Xhat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ)
    (N : ℕ) (h_int : ∀ e ≤ N, Integrable (fun ω ↦ Xhat ω ^ e) μ) :
    shiftedTruncDenom μ Xhat S N = ∑ m ∈ Finset.range (N + 1), primmDenomTrace μ Xhat S m := by
  rw [shiftedTruncDenom]
  have heq : (fun ω ↦ (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedGenPolyDenom N) * S).trace) =
      (fun ω ↦ ∑ m ∈ Finset.range (N + 1),
        (Sᵀ * Polynomial.aeval (Xhat ω) (shiftedPrimmDenom m) * S).trace) := by
    ext ω; simp [shiftedGenPolyDenom_def, map_sum, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  rw [heq, integral_finsetSum _ fun m hm ↦ ?_]
  · rfl
  · rw [Finset.mem_range] at hm
    exact integrable_trace_sandwich S (integrable_shiftedPrimmDenom m (h_int m (by omega)))

/-- **Monotonicity of `shiftedTruncFac`** (`thm:steag` monotonicity). -/
theorem shiftedTruncFac_monotone {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Xhat : Ω → Matrix ι ι ℝ} (hX_pd : ∀ᵐ ω ∂μ, (Xhat ω).PosDef)
    {S : Matrix ι κ ℝ} (hS : S ≠ 0) {α : ℝ} (hα : 1 ≤ α)
    (hmean : shiftedEta α • (1 : Matrix ι ι ℝ) ≤ ∫ ω, Xhat ω ∂μ)
    (h_int : ∀ e : ℕ, Integrable (fun ω ↦ Xhat ω ^ e) μ) :
    Monotone (shiftedTruncFac μ Xhat S α) := by
  have hX_psd : ∀ᵐ ω ∂μ, (Xhat ω).PosSemidef := by
    filter_upwards [hX_pd] with ω hω; exact hω.posSemidef
  have ha : ∀ m, 0 ≤ primmNumTrace μ Xhat S α m := fun m ↦ by
    rw [primmNumTrace, trace_sandwich_integral_comm μ S
      (integrable_shiftedPrimmNum α m fun e _ ↦ h_int e)]
    have hpsd := Matrix.le_iff.mp
      (posSemidef_integral_shiftedPrimmNum μ hX_psd hα hmean m fun e _ ↦ h_int e)
    rw [sub_zero] at hpsd; exact trace_sandwich_nonneg_of_posSemidef hpsd S
  have hb : ∀ m, 0 < primmDenomTrace μ Xhat S m :=
    fun m ↦ primmDenomTrace_pos μ hX_pd hS m (h_int m)
  have hmono := monotone_ratio_of_cross_mul hb fun k hk ↦
    shiftedPrimm_cross_ineq μ hX_psd S hα hmean hk fun e _ ↦ h_int e
  intro N M hNM
  simp only [shiftedTruncFac_def, shiftedTruncNum_eq_sum μ Xhat S α _ (fun e _ ↦ h_int e),
    shiftedTruncDenom_eq_sum μ Xhat S _ (fun e _ ↦ h_int e)]
  exact hmono hNM

/-- **Bounds `0 ≤ shiftedTruncFac ≤ 1`** (`thm:steag` range). -/
theorem shiftedTruncFac_mem_Icc {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Xhat : Ω → Matrix ι ι ℝ} (hX_pd : ∀ᵐ ω ∂μ, (Xhat ω).PosDef)
    {S : Matrix ι κ ℝ} (hS : S ≠ 0) {α : ℝ} (hα : 1 ≤ α)
    (hmean : shiftedEta α • (1 : Matrix ι ι ℝ) ≤ ∫ ω, Xhat ω ∂μ)
    (h_int : ∀ e : ℕ, Integrable (fun ω ↦ Xhat ω ^ e) μ) (N : ℕ) :
    0 ≤ shiftedTruncFac μ Xhat S α N ∧ shiftedTruncFac μ Xhat S α N ≤ 1 := by
  have hX_psd : ∀ᵐ ω ∂μ, (Xhat ω).PosSemidef := by
    filter_upwards [hX_pd] with ω hω; exact hω.posSemidef
  rw [shiftedTruncFac_def, shiftedTruncNum_eq_sum μ Xhat S α N (fun e _ ↦ h_int e),
    shiftedTruncDenom_eq_sum μ Xhat S N (fun e _ ↦ h_int e)]
  have ha : ∀ m, 0 ≤ primmNumTrace μ Xhat S α m := fun m ↦ by
    rw [primmNumTrace, trace_sandwich_integral_comm μ S
      (integrable_shiftedPrimmNum α m fun e _ ↦ h_int e)]
    have hpsd := Matrix.le_iff.mp
      (posSemidef_integral_shiftedPrimmNum μ hX_psd hα hmean m fun e _ ↦ h_int e)
    rw [sub_zero] at hpsd; exact trace_sandwich_nonneg_of_posSemidef hpsd S
  have hb : ∀ m, 0 < primmDenomTrace μ Xhat S m :=
    fun m ↦ primmDenomTrace_pos μ hX_pd hS m (h_int m)
  have hden : 0 < ∑ m ∈ Finset.range (N + 1), primmDenomTrace μ Xhat S m :=
    Finset.sum_pos (fun m _ ↦ hb m) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨div_nonneg (Finset.sum_nonneg fun m _ ↦ ha m) hden.le, (div_le_one hden).mpr ?_⟩
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [primmNumTrace, primmDenomTrace]
  refine integral_mono_ae (integrable_trace_sandwich S (integrable_shiftedPrimmNum α m fun e _ ↦
    h_int e)) (integrable_trace_sandwich S (integrable_shiftedPrimmDenom m (h_int m))) ?_
  filter_upwards [hX_psd] with ω hω
  have hle := Matrix.le_iff.mp (shiftedPrimmNum_aeval_le_denom hα hω m)
  have htr := trace_sandwich_nonneg_of_posSemidef hle S
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub] at htr; linarith

/-- Quadratic error reduction along any monotone sequence below `optAugFac = c₁ / c₂`. -/
theorem quadratic_error_antitone_on_Iic {E₀ c₁ c₂ : ℝ} (hc₂ : 0 < c₂) :
    AntitoneOn (fun β ↦ E₀ - 2 * c₁ * β + c₂ * β ^ 2) (Set.Iic (c₁ / c₂)) := by
  intro β₁ _ β₂ hβ₂ hle
  have hsub : (E₀ - 2 * c₁ * β₂ + c₂ * β₂ ^ 2) - (E₀ - 2 * c₁ * β₁ + c₂ * β₁ ^ 2) =
      (β₂ - β₁) * (c₂ * (β₁ + β₂) - 2 * c₁) := by ring
  have h2 : c₂ * (β₁ + β₂) - 2 * c₁ ≤ 0 := by
    have hsum : β₁ + β₂ ≤ 2 * (c₁ / c₂) := by linarith [hβ₂.out]
    calc c₂ * (β₁ + β₂) - 2 * c₁ ≤ c₂ * (2 * (c₁ / c₂)) - 2 * c₁ := by
          linarith [mul_le_mul_of_nonneg_left hsum hc₂.le]
      _ = 0 := by field_simp; ring
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) h2]

/-- Monotone energy-norm error chain along `0 ≤ β N ≤ β (N + 1) ≤ c₁ / c₂`. -/
theorem quadratic_error_chain {E₀ c₁ c₂ : ℝ} (hc₂ : 0 < c₂) {β : ℕ → ℝ}
    (h0 : ∀ N, 0 ≤ β N) (hmono : Monotone β) (hle : ∀ N, β N ≤ c₁ / c₂) (N : ℕ) :
    E₀ - 2 * c₁ * (c₁ / c₂) + c₂ * (c₁ / c₂) ^ 2 ≤ E₀ - 2 * c₁ * β (N + 1) + c₂ * β (N + 1) ^ 2 ∧
      E₀ - 2 * c₁ * β (N + 1) + c₂ * β (N + 1) ^ 2 ≤ E₀ - 2 * c₁ * β N + c₂ * β N ^ 2 ∧
      E₀ - 2 * c₁ * β N + c₂ * β N ^ 2 ≤ E₀ := by
  have hant := quadratic_error_antitone_on_Iic (E₀ := E₀) (c₁ := c₁) hc₂
  refine ⟨hant (hle (N + 1)) le_rfl (hle (N + 1)),
    hant (hle N) (hle (N + 1)) (hmono (Nat.le_succ N)), ?_⟩
  simpa using hant (show (0 : ℝ) ∈ Set.Iic (c₁ / c₂) from (h0 N).trans (hle N)) (hle N) (h0 N)

/-- Preconditioned sample matrix `B = A⁻¹/² * Ahat * A⁻¹/²`. -/
def precondSample {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹

lemma precondSample_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ) :
    precondSample A Ahat = (CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹ := rfl

/-- Shifted error matrix `X_α = 1 - α⁻¹ • (A⁻¹/² * Ahat * A⁻¹/²)`. -/
def shiftedXMat {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (Ahat : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - α⁻¹ • precondSample A Ahat

lemma shiftedXMat_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (Ahat : Matrix ι ι ℝ) : shiftedXMat A α Ahat = 1 - α⁻¹ • precondSample A Ahat := rfl

private lemma sqrt_inv_mul_sqrt_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  let _ : Invertible (CFC.sqrt A) := (hA.isStrictlyPositive.isUnit_cfcSqrt A).invertible
  let _ : Invertible A := hA.isUnit.invertible
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  symm; apply Matrix.inv_eq_right_inv
  calc A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹)
      = (CFC.sqrt A * CFC.sqrt A) * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) := by
        conv_lhs => enter [1]; rw [← hsq]
    _ = CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]

private lemma inv_sqrt_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma sqrt_mul_inv_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isStrictlyPositive.isUnit_cfcSqrt A))

/-- Exact corrected trace-probe identity relating `(-Z_α A⁻¹)^k` to `shiftedXMat^k`. -/
theorem shifted_trace_probe_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (α : ℝ) (hα : α ≠ 0) (Ahat : Matrix ι ι ℝ) (q : ι → ℝ) (k : ℕ) :
    α⁻¹ ^ k * (q ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q)) =
      ((CFC.sqrt A)⁻¹ *ᵥ q) ⬝ᵥ (shiftedXMat A α Ahat ^ k *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ q)) := by
  have h1 : shiftedXMat A α Ahat = α⁻¹ • ((CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * (CFC.sqrt A)⁻¹) := by
    rw [shiftedXMat_def, precondSample_def]
    have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    have hid : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = (1 : Matrix ι ι ℝ) := by
      calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
          = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
            conv_lhs => enter [1, 2]; rw [← hsq]
        _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [inv_sqrt_mul_sqrt hA, sqrt_mul_inv_sqrt hA, Matrix.one_mul]
    calc 1 - α⁻¹ • ((CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹)
        = α⁻¹ • (α • ((CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹)) -
            α⁻¹ • ((CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹) := by
          rw [hid, smul_smul, inv_mul_cancel₀ hα, one_smul]
      _ = α⁻¹ • ((CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * (CFC.sqrt A)⁻¹) := by
          rw [← smul_sub]; congr 1
          rw [neg_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hpow : ∀ m : ℕ, ((CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * (CFC.sqrt A)⁻¹) ^ m *
      (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc, ih]
      calc (CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * (CFC.sqrt A)⁻¹ *
            ((CFC.sqrt A)⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ m)
          = (CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) *
              (-(Ahat - α • A) * A⁻¹) ^ m := by simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt A)⁻¹ * (-(Ahat - α • A) * A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ m) := by
            rw [sqrt_inv_mul_sqrt_inv hA]; simp only [Matrix.mul_assoc]
  rw [h1, smul_pow]
  have hsqrt_h : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).1
  have htr : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := hsqrt_h.inv.eq
  have hAtr : (A⁻¹)ᵀ = A⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.inv.isHermitian.eq]
  have hvec : ((CFC.sqrt A)⁻¹ *ᵥ q) ⬝ᵥ
      ((α⁻¹ ^ k • ((CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * (CFC.sqrt A)⁻¹) ^ k) *ᵥ
        ((CFC.sqrt A)⁻¹ *ᵥ q)) =
      α⁻¹ ^ k * (q ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mulVec_mulVec, hpow k,
      ← mulVec_mulVec, dotProduct_mulVec]
    nth_rw 2 [← htr]
    rw [vecMul_transpose, mulVec_mulVec, sqrt_inv_mul_sqrt_inv hA,
      ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, hAtr]
  exact hvec.symm

lemma precondSample_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {A Ahat : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAhat : Ahat.PosDef) : (precondSample A Ahat).PosDef := by
  have hunit : IsUnit (CFC.sqrt A)⁻¹ :=
    (Matrix.isUnit_nonsing_inv_iff (A := CFC.sqrt A)).2 (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hsqrt_h : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).1
  have hstar : star (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, hsqrt_h.inv.eq]
  rw [precondSample_def]; nth_rw 1 [← hstar]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hAhat

lemma precondSample_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {A Ahat : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAhat : Ahat.PosDef) :
    (precondSample A Ahat)⁻¹ = CFC.sqrt A * Ahat⁻¹ * CFC.sqrt A := by
  let _ : Invertible (CFC.sqrt A) := (hA.isStrictlyPositive.isUnit_cfcSqrt A).invertible
  let _ : Invertible Ahat := hAhat.isUnit.invertible
  apply Matrix.inv_eq_right_inv; rw [precondSample_def]
  calc ((CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹) * (CFC.sqrt A * Ahat⁻¹ * CFC.sqrt A)
      = (CFC.sqrt A)⁻¹ * (Ahat * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * Ahat⁻¹) * CFC.sqrt A := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [inv_sqrt_mul_sqrt hA, Matrix.mul_one, Matrix.mul_inv_of_invertible, Matrix.mul_one,
          inv_sqrt_mul_sqrt hA]

lemma inv_sqrt_mul_precondSample_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef) :
    (CFC.sqrt A)⁻¹ * (precondSample A Ahat)⁻¹ * (CFC.sqrt A)⁻¹ = Ahat⁻¹ ∧
      (CFC.sqrt A)⁻¹ * ((precondSample A Ahat)⁻¹ ^ 2) * (CFC.sqrt A)⁻¹ = Ahat⁻¹ * A * Ahat⁻¹ := by
  rw [precondSample_inv hA hAhat]; refine ⟨?_, ?_⟩
  · calc _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * Ahat⁻¹ * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = Ahat⁻¹ := by
          rw [inv_sqrt_mul_sqrt hA, sqrt_mul_inv_sqrt hA, Matrix.one_mul, Matrix.mul_one]
  · have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    rw [pow_two]
    calc (CFC.sqrt A)⁻¹ * (CFC.sqrt A * Ahat⁻¹ * CFC.sqrt A *
          (CFC.sqrt A * Ahat⁻¹ * CFC.sqrt A)) * (CFC.sqrt A)⁻¹
        = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * Ahat⁻¹ * (CFC.sqrt A * CFC.sqrt A) * Ahat⁻¹ *
            (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Ahat⁻¹ * A * Ahat⁻¹ := by
          rw [inv_sqrt_mul_sqrt hA, sqrt_mul_inv_sqrt hA, hsq, Matrix.one_mul, Matrix.mul_one]

lemma shiftedXMat_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef) (α : ℝ) :
    (shiftedXMat A α Ahat).IsHermitian := by
  rw [shiftedXMat_def]
  exact isHermitian_one.sub ((precondSample_posDef hA hAhat).isHermitian.smul
    (by simp [IsSelfAdjoint]))

lemma shiftedXMat_eigenvalues_mem_Ico {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef) {α : ℝ} (hα : 1 ≤ α)
    (hle : precondSample A Ahat ≤ α • (1 : Matrix ι ι ℝ))
    (hX : (shiftedXMat A α Ahat).IsHermitian) (i : ι) :
    0 ≤ hX.eigenvalues i ∧ hX.eigenvalues i < 1 := by
  have hB := precondSample_posDef hA hAhat
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hX_psd : (shiftedXMat A α Ahat).PosSemidef := by
    rw [shiftedXMat_def]
    have h1 := (Matrix.le_iff.mp hle).smul (inv_pos.mpr hα0).le
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hα0.ne', one_smul] using h1
  have hlt1 : (1 - shiftedXMat A α Ahat).PosDef := by
    rw [shiftedXMat_def]; simpa only [sub_sub_cancel] using hB.smul (inv_pos.mpr hα0)
  refine ⟨hX_psd.eigenvalues_nonneg i, ?_⟩
  have hsub : 1 - shiftedXMat A α Ahat =
      (hX.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (fun j ↦ 1 - hX.eigenvalues j) *
        star (hX.eigenvectorUnitary : Matrix ι ι ℝ) := by
    have h := aeval_eq_spectral_diagonal hX (1 - Polynomial.X)
    simpa only [map_sub, map_one, aeval_X, eval_sub, eval_one, eval_X] using h
  rw [hsub, Matrix.star_eq_conjTranspose] at hlt1
  have hdiag := (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := hX.eigenvectorUnitary))).mp
    (by simpa only [Matrix.star_eq_conjTranspose] using hlt1)
  rw [posDef_diagonal_iff] at hdiag
  linarith [hdiag i]

lemma shiftedXMat_trace_sandwiches {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef) {α : ℝ} (hα : 1 ≤ α)
    (hle : precondSample A Ahat ≤ α • (1 : Matrix ι ι ℝ)) (S : Matrix ι κ ℝ) (N : ℕ) :
    let X := shiftedXMat A α Ahat
    let B := precondSample A Ahat
    0 ≤ α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval X (shiftedGenPolyDenom N) * S).trace ∧
      0 ≤ α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval X (shiftedSubPoly α N) * S).trace ∧
      α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval X (shiftedGenPolyDenom N) * S).trace ≤
        (Sᵀ * B⁻¹ ^ 2 * S).trace ∧
      α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval X (shiftedSubPoly α N) * S).trace ≤
        (Sᵀ * B⁻¹ * S).trace ∧
      Tendsto (fun M ↦ α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval X (shiftedGenPolyDenom M) * S).trace)
        atTop (𝓝 (Sᵀ * B⁻¹ ^ 2 * S).trace) ∧
      Tendsto (fun M ↦ α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval X (shiftedSubPoly α M) * S).trace)
        atTop (𝓝 (Sᵀ * B⁻¹ * S).trace) ∧
      Monotone (fun M ↦ α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval X (shiftedGenPolyDenom M) * S).trace) ∧
      Monotone (fun M ↦ α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval X (shiftedSubPoly α M) * S).trace) := by
  intro X B
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hB := precondSample_posDef hA hAhat
  have hX_herm : X.IsHermitian := shiftedXMat_isHermitian hA hAhat α
  let U : Matrix ι ι ℝ := hX_herm.eigenvectorUnitary
  let M_mat : Matrix ι κ ℝ := (star U) * S
  let w : ι → ℝ := fun i ↦ ∑ l : κ, M_mat i l ^ 2
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hU_star : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hconj_tr : ∀ d : ι → ℝ,
      (Sᵀ * (U * diagonal d * star U) * S).trace = ∑ i, w i * d i := fun d ↦ by
    have hM_tr : M_matᵀ = Sᵀ * U := by
      simp only [M_mat, transpose_mul, hU_star, transpose_transpose]
    have hconj : Sᵀ * (U * diagonal d * star U) * S = M_matᵀ * diagonal d * M_mat := by
      calc _ = (Sᵀ * U) * diagonal d * ((star U) * S) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hM_tr]
    rw [hconj, trace]
    simp only [diag_apply, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transpose_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  have htr_poly : ∀ p : Polynomial ℝ,
      (Sᵀ * Polynomial.aeval X p * S).trace = ∑ i, w i * p.eval (hX_herm.eigenvalues i) :=
    fun p ↦ by rw [aeval_eq_spectral_diagonal hX_herm p]; exact hconj_tr _
  have hmem := shiftedXMat_eigenvalues_mem_Ico hA hAhat hα hle hX_herm
  have h1X_inv : (1 - X)⁻¹ = U * diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹) * star U := by
    have h1X_diag : 1 - X = U * diagonal (fun i ↦ 1 - hX_herm.eigenvalues i) * star U := by
      have h := aeval_eq_spectral_diagonal hX_herm (1 - Polynomial.X)
      simpa only [map_sub, map_one, aeval_X, eval_sub, eval_one, eval_X] using h
    have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hX_herm.eigenvectorUnitary
    have hU_mul2 : U * star U = 1 := Unitary.coe_mul_star_self hX_herm.eigenvectorUnitary
    apply Matrix.inv_eq_right_inv; rw [h1X_diag]
    calc (U * diagonal (fun i ↦ 1 - hX_herm.eigenvalues i) * star U) *
          (U * diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹) * star U)
        = U * (diagonal (fun i ↦ 1 - hX_herm.eigenvalues i) *
            ((star U * U) * diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ 1 - hX_herm.eigenvalues i) *
            diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹)) * star U := by
          rw [hU_mul, Matrix.one_mul]
      _ = U * 1 * star U := by
          rw [diagonal_mul_diagonal]
          have h1 : diagonal (fun i ↦ (1 - hX_herm.eigenvalues i) *
              (1 - hX_herm.eigenvalues i)⁻¹) = 1 := by
            rw [← diagonal_one]; congr 1; ext i
            exact mul_inv_cancel₀ (sub_ne_zero.mpr (hmem i).2.ne')
          rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hU_mul2]
  have hB_inv : B⁻¹ = α⁻¹ • (1 - X)⁻¹ := by
    let _ : Invertible (1 - X) := by
      have h : 1 - X = α⁻¹ • B := by dsimp only [X, B]; rw [shiftedXMat_def, sub_sub_cancel]
      rw [h]; exact (hB.smul (inv_pos.mpr hα0)).isUnit.invertible
    have hB_eq : B = α • (1 - X) := by
      dsimp only [X, B]
      rw [shiftedXMat_def, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hα0.ne', one_smul]
    apply Matrix.inv_eq_right_inv
    rw [hB_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα0.ne',
      one_smul, Matrix.mul_inv_of_invertible]
  have htr_Binv : (Sᵀ * B⁻¹ * S).trace = ∑ i, w i * (α⁻¹ * (1 - hX_herm.eigenvalues i)⁻¹) := by
    rw [hB_inv, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, h1X_inv, hconj_tr,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htr_Binv2 : (Sᵀ * B⁻¹ ^ 2 * S).trace =
      ∑ i, w i * (α⁻¹ ^ 2 * (1 - hX_herm.eigenvalues i)⁻¹ ^ 2) := by
    have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hX_herm.eigenvectorUnitary
    have hB2 : B⁻¹ ^ 2 = α⁻¹ ^ 2 • (U * diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹ ^ 2) *
        star U) := by
      rw [hB_inv, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, h1X_inv]
      congr 1
      have hdsq : diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹ *
          (1 - hX_herm.eigenvalues i)⁻¹) =
          diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹ ^ 2) := by
        congr 1; ext i; rw [pow_two]
      calc (U * diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹) * star U) *
            (U * diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹) * star U)
          = U * (diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹) *
              ((star U * U) * diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹))) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹) *
              diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹)) * star U := by
            rw [hU_mul, Matrix.one_mul]
        _ = U * diagonal (fun i ↦ (1 - hX_herm.eigenvalues i)⁻¹ ^ 2) * star U := by
            rw [diagonal_mul_diagonal, hdsq]
    rw [hB2, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, hconj_tr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [htr_poly, Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (mul_nonneg (hw_nn i)
      (shiftedGenPolyDenom_eval_nonneg (hmem i).1 N)),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (mul_nonneg (hw_nn i)
      (shiftedSubPoly_eval_nonneg hα (hmem i).1 N)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htr_Binv2]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle_i := shiftedGenPolyDenom_eval_le (hmem i).1 (hmem i).2 N
    calc _ = w i * (α⁻¹ ^ 2 * (shiftedGenPolyDenom N).eval (hX_herm.eigenvalues i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_i (by positivity)) (hw_nn i)
  · rw [htr_Binv]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle_i := shiftedSubPoly_eval_le hα (hmem i).1 (hmem i).2 N
    calc _ = w i * (α⁻¹ ^ 2 * (shiftedSubPoly α N).eval (hX_herm.eigenvalues i)) := by ring
      _ ≤ w i * (α⁻¹ ^ 2 * (α * (1 - hX_herm.eigenvalues i)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_i (by positivity)) (hw_nn i)
      _ = _ := by field_simp [hα0.ne']
  · rw [htr_Binv2]; refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hlt_abs : |hX_herm.eigenvalues i| < 1 := by
      rw [abs_of_nonneg (hmem i).1]; exact (hmem i).2
    have hti := (tendsto_shiftedGenPolyDenom_eval hlt_abs).const_mul (w i * α⁻¹ ^ 2)
    simpa only [mul_assoc, mul_left_comm] using hti
  · rw [htr_Binv]; refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hti := (tendsto_shiftedSubPoly_eval hα (hmem i).1 (hmem i).2).const_mul (w i * α⁻¹ ^ 2)
    have heq : w i * α⁻¹ ^ 2 * (α * (1 - hX_herm.eigenvalues i)⁻¹) =
        w i * (α⁻¹ * (1 - hX_herm.eigenvalues i)⁻¹) := by field_simp [hα0.ne']
    rw [heq] at hti; simpa only [mul_assoc, mul_left_comm] using hti
  · intro N M hNM; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (shiftedGenPolyDenom_eval_mono (hmem i).1 hNM) (hw_nn i))
      (by positivity)
  · intro N M hNM; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (shiftedSubPoly_eval_mono hα (hmem i).1 hNM) (hw_nn i))
      (by positivity)

/-- Accelerated shifted base-point numerator `E[α(Ahat)⁻² tr(Sᵀ Ω_{α(Ahat)}^N(X_{α(Ahat)}) S)]`. -/
def accelTraceNum {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ)
    (α : Ω → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, (α ω)⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval (shiftedXMat A (α ω) (Ahat ω))
    (shiftedGenPolyNum (α ω) N) * S).trace ∂μ

/-- Accelerated shifted base-point denominator. -/
def accelTraceDenom {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ)
    (α : Ω → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, (α ω)⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval (shiftedXMat A (α ω) (Ahat ω))
    (shiftedGenPolyDenom N) * S).trace ∂μ

/-- Accelerated shifted truncated augmentation factor `bar{β}_N`. -/
def accelTruncFac {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ) (S : Matrix ι κ ℝ)
    (α : Ω → ℝ) (N : ℕ) : ℝ :=
  accelTraceNum μ A Ahat S α N / accelTraceDenom μ A Ahat S α N

lemma accelTruncFac_def {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι]
    [DecidableEq ι] [Fintype κ] (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (S : Matrix ι κ ℝ) (α : Ω → ℝ) (N : ℕ) :
    accelTruncFac μ A Ahat S α N =
      accelTraceNum μ A Ahat S α N / accelTraceDenom μ A Ahat S α N := rfl

/-- General dominated-convergence limit for shifted/accelerated truncated factors. -/
theorem accelTruncFac_tendsto_of_alpha {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_pd : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    {α : Ω → ℝ} (hα : ∀ᵐ ω ∂μ, 1 ≤ α ω)
    (hle : ∀ᵐ ω ∂μ, precondSample A (Ahat ω) ≤ α ω • (1 : Matrix ι ι ℝ))
    {S : Matrix ι κ ℝ} (hS : S ≠ 0)
    (h_meas : ∀ N, AEStronglyMeasurable (fun ω ↦ (α ω)⁻¹ ^ 2 * (Sᵀ *
        Polynomial.aeval (shiftedXMat A (α ω) (Ahat ω)) (shiftedGenPolyDenom N) * S).trace) μ ∧
      AEStronglyMeasurable (fun ω ↦ (α ω)⁻¹ ^ 2 * (Sᵀ *
        Polynomial.aeval (shiftedXMat A (α ω) (Ahat ω)) (shiftedSubPoly (α ω) N) * S).trace) μ)
    (hB1_int : Integrable (fun ω ↦ (Sᵀ * (precondSample A (Ahat ω))⁻¹ * S).trace) μ)
    (hB2_int : Integrable (fun ω ↦ (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace) μ) :
    Tendsto (accelTruncFac μ A Ahat S α) atTop
      (𝓝 ((∫ ω, (Sᵀ * ((precondSample A (Ahat ω))⁻¹ ^ 2 -
          (precondSample A (Ahat ω))⁻¹) * S).trace ∂μ) /
        (∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace ∂μ))) := by
  let F : ℕ → Ω → ℝ := fun N ω ↦ (α ω)⁻¹ ^ 2 * (Sᵀ *
    Polynomial.aeval (shiftedXMat A (α ω) (Ahat ω)) (shiftedGenPolyDenom N) * S).trace
  let G : ℕ → Ω → ℝ := fun N ω ↦ (α ω)⁻¹ ^ 2 * (Sᵀ *
    Polynomial.aeval (shiftedXMat A (α ω) (Ahat ω)) (shiftedSubPoly (α ω) N) * S).trace
  have hF_lim : Tendsto (fun N ↦ ∫ ω, F N ω ∂μ) atTop
      (𝓝 (∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun N ↦ (h_meas N).1) hB2_int ?_ ?_
    · intro N; filter_upwards [hAhat_pd, hα, hle] with ω hω hαω hleω
      have hs := shiftedXMat_trace_sandwiches hA hω hαω hleω S N
      rw [Real.norm_of_nonneg hs.1]; exact hs.2.2.1
    · filter_upwards [hAhat_pd, hα, hle] with ω hω hαω hleω
      exact (shiftedXMat_trace_sandwiches hA hω hαω hleω S 0).2.2.2.2.1
  have hG_lim : Tendsto (fun N ↦ ∫ ω, G N ω ∂μ) atTop
      (𝓝 (∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ * S).trace ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun N ↦ (h_meas N).2) hB1_int ?_ ?_
    · intro N; filter_upwards [hAhat_pd, hα, hle] with ω hω hαω hleω
      have hs := shiftedXMat_trace_sandwiches hA hω hαω hleω S N
      rw [Real.norm_of_nonneg hs.2.1]; exact hs.2.2.2.1
    · filter_upwards [hAhat_pd, hα, hle] with ω hω hαω hleω
      exact (shiftedXMat_trace_sandwiches hA hω hαω hleω S 0).2.2.2.2.2.1
  have hF_int : ∀ N, Integrable (F N) μ := fun N ↦ hB2_int.mono' (h_meas N).1 (by
    filter_upwards [hAhat_pd, hα, hle] with ω hω hαω hleω
    have hs := shiftedXMat_trace_sandwiches hA hω hαω hleω S N
    rw [Real.norm_of_nonneg hs.1]; exact hs.2.2.1)
  have hG_int : ∀ N, Integrable (G N) μ := fun N ↦ hB1_int.mono' (h_meas N).2 (by
    filter_upwards [hAhat_pd, hα, hle] with ω hω hαω hleω
    have hs := shiftedXMat_trace_sandwiches hA hω hαω hleω S N
    rw [Real.norm_of_nonneg hs.2.1]; exact hs.2.2.2.1)
  have hnum_eq : ∀ N, accelTraceNum μ A Ahat S α N = ∫ ω, F N ω ∂μ - ∫ ω, G N ω ∂μ := by
    intro N; rw [accelTraceNum, ← integral_sub (hF_int N) (hG_int N)]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    simp only [F, G, shiftedGenPolyNum_eq_denom_sub, map_sub, Matrix.mul_sub, Matrix.sub_mul,
      trace_sub, mul_sub]
  have hnum_lim : ∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace ∂μ -
      ∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ * S).trace ∂μ =
      ∫ ω, (Sᵀ * ((precondSample A (Ahat ω))⁻¹ ^ 2 -
        (precondSample A (Ahat ω))⁻¹) * S).trace ∂μ := by
    rw [← integral_sub hB2_int hB1_int]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    simp [Matrix.mul_sub, Matrix.sub_mul]
  have hden_pos : ∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace ∂μ ≠ 0 := by
    refine (integral_pos_of_pos_ae ?_ hB2_int).ne'
    filter_upwards [hAhat_pd] with ω hω
    exact posDef_trace_sandwich_pos (posDef_pow (precondSample_posDef hA hω).inv 2) hS
  have hfac_eq : accelTruncFac μ A Ahat S α =
      fun N ↦ (∫ ω, F N ω ∂μ - ∫ ω, G N ω ∂μ) / ∫ ω, F N ω ∂μ := by
    ext N; rw [accelTruncFac_def, hnum_eq N]; rfl
  rw [hfac_eq, ← hnum_lim]
  exact (hF_lim.sub hG_lim).div hF_lim hden_pos

/-- **Convergence of `shiftedTruncFac`** (`thm:steag` limit). -/
theorem shiftedTruncFac_tendsto {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_pd : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    {α : ℝ} (hα : 1 ≤ α) (hle : ∀ᵐ ω ∂μ, precondSample A (Ahat ω) ≤ α • (1 : Matrix ι ι ℝ))
    {S : Matrix ι κ ℝ} (hS : S ≠ 0)
    (h_meas : ∀ N, AEStronglyMeasurable (fun ω ↦
      (Sᵀ * Polynomial.aeval (shiftedXMat A α (Ahat ω)) (shiftedGenPolyDenom N) * S).trace) μ ∧
      AEStronglyMeasurable (fun ω ↦
        (Sᵀ * Polynomial.aeval (shiftedXMat A α (Ahat ω)) (shiftedSubPoly α N) * S).trace) μ)
    (hB1_int : Integrable (fun ω ↦ (Sᵀ * (precondSample A (Ahat ω))⁻¹ * S).trace) μ)
    (hB2_int : Integrable (fun ω ↦ (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace) μ) :
    Tendsto (shiftedTruncFac μ (fun ω ↦ shiftedXMat A α (Ahat ω)) S α) atTop
      (𝓝 ((∫ ω, (Sᵀ * ((precondSample A (Ahat ω))⁻¹ ^ 2 -
          (precondSample A (Ahat ω))⁻¹) * S).trace ∂μ) /
        (∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace ∂μ))) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have heq : shiftedTruncFac μ (fun ω ↦ shiftedXMat A α (Ahat ω)) S α =
      accelTruncFac μ A Ahat S (fun _ ↦ α) := by
    ext N
    rw [shiftedTruncFac_def, accelTruncFac_def, accelTraceNum, accelTraceDenom,
      shiftedTruncNum, shiftedTruncDenom, integral_const_mul, integral_const_mul,
      mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hα0.ne'))]
  rw [heq]
  exact accelTruncFac_tendsto_of_alpha μ hA hAhat_pd (ae_of_all μ fun _ ↦ hα) hle hS
    (fun N ↦ ⟨(h_meas N).1.const_mul _, (h_meas N).2.const_mul _⟩) hB1_int hB2_int

/-! #### `Fin 1` Counterexamples to Literal L1100 and Literal `α < 1` -/

/-- Literal L1100 numerator without the `(-1)^k` sign (`Z_α = Ahat - α • A`). -/
def literalL1100Num {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ)
    (q : ι → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    shiftedWindowNum α N k * α⁻¹ ^ k * (q ⬝ᵥ ((A⁻¹ * ((Ahat - α • A) * A⁻¹) ^ k) *ᵥ q))

/-- Literal L1100 denominator without the `(-1)^k` sign. -/
def literalL1100Denom {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ)
    (q : ι → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    shiftedWindowDenom N k * α⁻¹ ^ k * (q ⬝ᵥ ((A⁻¹ * ((Ahat - α • A) * A⁻¹) ^ k) *ᵥ q))

/-- **`1 × 1` counterexample to literal L1100 sign omission**:
under all hypotheses of `thm:steag` (`A = 1`, `Ahat = 1/2`, `α = 2`, `N = 1`),
omitting the minus sign in `(Z_α A⁻¹)^k` makes denominator `-1/2 < 0`, numerator `-5/4 < 0`,
and ratio `5/2 > 1`. -/
theorem literalL1100_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let q : Fin 1 → ℝ := fun _ ↦ 1
    let α : ℝ := 2
    A.PosDef ∧ Ahat.PosDef ∧ Ahat ≤ A ∧ (α • A - Ahat).PosDef ∧ 1 ≤ α ∧
      literalL1100Num A Ahat q α 1 = -5 / 4 ∧
      literalL1100Denom A Ahat q α 1 = -1 / 2 ∧
      literalL1100Num A Ahat q α 1 / literalL1100Denom A Ahat q α 1 = 5 / 2 := by
  intro A Ahat q α
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [Matrix.le_iff]
    have h : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 2 : ℝ) • 1 = (1 - 1 / 2 : ℝ) • 1 := by
      rw [sub_smul, one_smul]
    simpa only [A, Ahat, h] using Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
  · have h : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 2 : ℝ) • 1 =
        (2 - 1 / 2 : ℝ) • 1 := by rw [sub_smul]
    simpa only [A, Ahat, α, h] using Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2 - 1 / 2)
  · dsimp only [A, Ahat]
    simp [literalL1100Num, Finset.sum_range_succ, Finset.sum_Icc_succ_top, shiftedWindowNum_def,
      shiftedEta_def, q, α, dotProduct, mulVec]
    norm_num
  · dsimp only [A, Ahat]
    simp [literalL1100Denom, Finset.sum_range_succ, shiftedWindowDenom_def, q, α, dotProduct,
      mulVec]
    norm_num
  · dsimp only [A, Ahat]
    simp [literalL1100Num, literalL1100Denom, Finset.sum_range_succ, Finset.sum_Icc_succ_top,
      shiftedWindowNum_def, shiftedWindowDenom_def, shiftedEta_def, q, α, dotProduct, mulVec]
    norm_num

/-- **`1 × 1` counterexample to literal `α(Ahat) = ‖A⁻¹/² Ahat A⁻¹/²‖ < 1`**:
for `A = 1` and `Ahat = (1/3) • 1`, `α = 1/3 < 1`, `η = -2`, `∑ (-2)^j` is not summable,
L987 fails at `j = 2, x = 0`, `Δ_{1/3}^2(0) = -4 < 0`, and the literal `N = 1` ratio is
`2 > 1 > 2/3 = β^*`. -/
theorem literalAlpha_lt_one_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 3 : ℝ) • 1
    let α : ℝ := ‖precondSample A Ahat‖
    let q : Fin 1 → ℝ := fun _ ↦ 1
    A.PosDef ∧ Ahat.PosDef ∧ Ahat ≤ A ∧ α = 1 / 3 ∧ shiftedEta α = -2 ∧
      ¬ Summable (fun j : ℕ ↦ shiftedEta α ^ j) ∧
      ¬ (shiftedEta α ^ 2 * (0 - shiftedEta α) ≤ (0 : ℝ) ^ 2 * (0 - shiftedEta α)) ∧
      (shiftedPrimmNum α 2).eval 0 = -4 ∧
      (α⁻¹ ^ 2 * ∑ k ∈ Finset.range 2,
        shiftedWindowNum α 1 k * α⁻¹ ^ k *
          (q ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q))) /
      (α⁻¹ ^ 2 * ∑ k ∈ Finset.range 2,
        shiftedWindowDenom 1 k * α⁻¹ ^ k *
          (q ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q))) = 2 := by
  intro A Ahat α q
  have hα : α = 1 / 3 := by
    simp only [α, precondSample_def, A, Ahat, CFC.sqrt_one, inv_one, Matrix.one_mul,
      Matrix.mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    rw [Matrix.PosDef.one.posSemidef.l2_opNorm_eq_maxEigenvalue, IsHermitian.maxEigenvalue_one,
      mul_one]
  have hη : shiftedEta α = -2 := by rw [hα, shiftedEta_def]; norm_num
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), ?_, hα, hη, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.le_iff]
    have h : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 3 : ℝ) • 1 = (1 - 1 / 3 : ℝ) • 1 := by
      rw [sub_smul, one_smul]
    simpa only [A, Ahat, h] using Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 3)
  · rw [hη]; intro hsum
    have ht := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht 1 zero_lt_one
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_pow, abs_of_neg (by norm_num)] at hlt
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    norm_num at hlt
    linarith
  · rw [hη]; norm_num
  · simp [shiftedPrimmNum_def, Finset.sum_range_succ, hη]; norm_num
  · dsimp only [A, Ahat]; rw [hα]
    simp [Finset.sum_range_succ, Finset.sum_Icc_succ_top, shiftedWindowNum_def,
      shiftedWindowDenom_def, shiftedEta_def, q, dotProduct, mulVec]
    norm_num

/-- **`1 × 1` counterexample to the duplicate $\alpha^{-k}$ factor in Theorem 10.2**
(`ex_article.tex:1124, 1129, 1253`):
Since $\hat{\mathbf{X}}_\alpha = \alpha^{-1}(-\mathbf{A}^{-1/2}\hat{\mathbf{Z}}_\alpha
\mathbf{A}^{-1/2})$ already absorbs $\alpha^{-1}$, inserting an additional $\alpha^{-k}$ in the
first fraction of eq. (10.17) at $n = 1$, $\mathbf{A} = \hat{\mathbf{A}} = 1$, $\alpha = 2$,
$N = 1$ ($\hat{\mathbf{X}}_\alpha = \frac{1}{2}$) gives ratio $-1/6 < 0$, whereas the true
polynomial ratio $\langle P_1(\hat{\mathbf{X}}_\alpha)\rangle /
\langle Q_1(\hat{\mathbf{X}}_\alpha)\rangle$ equals $0 = \beta^*$. -/
theorem literalThm10_2_dupAlpha_counterexample :
    let α : ℝ := 2
    let x : ℝ := 1 - α⁻¹
    (∑ k ∈ Finset.range 2, shiftedWindowNum α 1 k * α⁻¹ ^ k * x ^ k) /
      (∑ k ∈ Finset.range 2, shiftedWindowDenom 1 k * α⁻¹ ^ k * x ^ k) = -1 / 6 ∧
    (∑ k ∈ Finset.range 2, shiftedWindowNum α 1 k * x ^ k) /
      (∑ k ∈ Finset.range 2, shiftedWindowDenom 1 k * x ^ k) = 0 := by
  intro α x
  constructor
  · simp [Finset.sum_range_succ, Finset.sum_Icc_succ_top, shiftedWindowNum_def,
      shiftedWindowDenom_def, shiftedEta_def, α, x]
    norm_num
  · simp [Finset.sum_range_succ, Finset.sum_Icc_succ_top, shiftedWindowNum_def,
      shiftedWindowDenom_def, shiftedEta_def, α, x]

end ShiftedSteag

end Papers.arxiv_2010_09656
