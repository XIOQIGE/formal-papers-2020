module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Mei, Zhen Gao, Yongpeng Wu, Wei Chen,
   Jun Zhang, Derrick Wing Kwan Ng, Marco Di Renzo, "Compressive Sensing Based Joint Activity
   and Data Detection for Grant-Free Massive IoT Access", arXiv:2011.07928 (v1),
   https://arxiv.org/abs/2011.07928v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_07928.ExpectationMaximization
public import Papers.arxiv_2011_07928.FactorGraph
public import Papers.arxiv_2011_07928.Initialization
public import Papers.arxiv_2011_07928.SystemModel

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OAMP-MMV-SSL and OAMP-MMV-ASL Iterative Detection Algorithms

Formalization under standard Lean axioms of OAMP linear estimation (Module A), orthogonalized
minimum mean-square-error nonlinear estimation (Module B), full iterative OAMP-MMV-SSL and
OAMP-MMV-ASL algorithms with EM parameter learning (Module C), single-slot equivalence, and
genie-aided support invariance from Mei, Gao, Wu, Chen, Zhang, Ng, and Di Renzo
(`arXiv:2011.07928v1`).

## Main declarations

- **OAMP Module A (linear estimator & exact MSE)**:
  `oampLeStep`, `oampLeVariance`, `oampLeVariance_nonneg`, `oampLeVariance_pos`,
  `trace_oampLeErrorMatrix_eq_zero`, `trace_oampLeErrorMatrix_conjTranspose_mul`,
  `trace_oampLeNoiseMatrix_mul_conjTranspose`, `oampLeStep_sub_eq`, and `oampLeStep_mse_eq`.
- **OAMP Module B (orthogonalized nonlinear estimator & divergence-free variance)**:
  `oampSlotAvgVar`, `oampNleScale`, `oampNleVariance`, `oampNleVariance_eq_div`,
  `oampNleVariance_pos`, `oampNleStep`, `oampNleStep_sub_eq`, and
  `oampNleStep_orthogonality_and_mse`.
- **OAMP-MMV-SSL & OAMP-MMV-ASL algorithms & properties**:
  `OampSslIterate`, `oampSslInit`, `oampSslStep`, `oampSslRun`, `OampAslIterate`, `oampAslInit`,
  `oampAslStep`, `oampAslRun`, `oampDetectedSet`, `oampSslRun_invariant`, `oampAslRun_invariant`,
  `oampAslStep_finOne_eq_ssl`, and `genieOampSslStep_preserves_support`.

## Source correspondence

- `massive_access_v4.tex` (`arXiv:2011.07928v1`):
  - Section III-C-1 (, Fig. 2(a)): Module A,
    Module B, and Algorithm 1.
  - Section III-C-2 (, Fig. 2(b)): Algorithm 2.
  - Section V: Genie-Aided OAMP perfect-support specialization.

## Formalization Notes

- Initial sparsity ratios in `oampSslInit` and `oampAslInit` use the repaired phase-transition
  supremum `phaseTransitionInit` (, Eq. (23)); see
  `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2011_07928

/-! ### Private Measure-Theoretic Helpers for Linear Estimator MSE -/

section PrivateHelpers

private lemma sum_mulVec_mul_star {p q r : ℕ}
    (P : Matrix (Fin p) (Fin q) ℂ) (Q : Matrix (Fin p) (Fin r) ℂ) (a : Fin q → ℂ) (b : Fin r → ℂ) :
    (∑ k, (P *ᵥ a) k * star ((Q *ᵥ b) k)) =
      ∑ i, ∑ j, (∑ k, P k i * star (Q k j)) * (a i * star (b j)) := by
  simp_rw [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hswap : ∀ k, P k i * a i * (star (Q k j) * star (b j)) =
      (P k i * star (Q k j)) * (a i * star (b j)) := fun k ↦ by ring
  simp_rw [hswap]

private lemma integrable_mulVec_inner {p q r : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix (Fin p) (Fin q) ℂ) (Q : Matrix (Fin p) (Fin r) ℂ)
    (a : Ω → Fin q → ℂ) (b : Ω → Fin r → ℂ)
    (hab : ∀ i j, Integrable (fun ω ↦ a ω i * star (b ω j)) μ) :
    Integrable (fun ω ↦ ∑ k, (P *ᵥ a ω) k * star ((Q *ᵥ b ω) k)) μ := by
  simp_rw [sum_mulVec_mul_star]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hab i j).const_mul _

private lemma integral_mulVec_inner_eq {p q r : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix (Fin p) (Fin q) ℂ) (Q : Matrix (Fin p) (Fin r) ℂ)
    (a : Ω → Fin q → ℂ) (b : Ω → Fin r → ℂ)
    (hab : ∀ i j, Integrable (fun ω ↦ a ω i * star (b ω j)) μ) :
    (∫ ω, (∑ k, (P *ᵥ a ω) k * star ((Q *ᵥ b ω) k)) ∂μ) =
      ∑ i, ∑ j, (∑ k, P k i * star (Q k j)) * (∫ ω, a ω i * star (b ω j) ∂μ) := by
  simp_rw [sum_mulVec_mul_star]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hab i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hab i j).const_mul _]; simp_rw [integral_const_mul]

private lemma complex_sum_norm_sq_add {K : ℕ} (a b : Fin K → ℂ) :
    ((∑ k, ‖a k + b k‖ ^ 2 : ℝ) : ℂ) =
      (∑ k, a k * star (a k)) + (∑ k, b k * star (b k)) +
        (∑ k, a k * star (b k)) + (∑ k, b k * star (a k)) := by
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  push_cast; simp_rw [hnorm_sq, star_add, add_mul, mul_add, Finset.sum_add_distrib]; ring

private lemma integral_add_four {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f₁ f₂ f₃ f₄ : Ω → ℂ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω ∂μ) =
      (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + (∫ ω, f₃ ω ∂μ) + (∫ ω, f₄ ω ∂μ) := by
  rw [integral_add (f := fun ω ↦ f₁ ω + f₂ ω + f₃ ω) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun ω ↦ f₁ ω + f₂ ω) (h₁.add h₂) h₃, integral_add h₁ h₂]

end PrivateHelpers

/-! ### OAMP Module A: Linear Estimator and Variance Update -/

section OampModuleA

/-- OAMP module A linear estimator (LE) update `r = u + (K / M) S̃ᴴ (y - S̃ u)`. -/
noncomputable def oampLeStep {M K : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) (u : Fin K → ℂ) : Fin K → ℂ :=
  u + ((K : ℂ) / (M : ℂ)) • (STildeᴴ *ᵥ (y - STilde *ᵥ u))

/-- Definitional equality for `oampLeStep`. -/
theorem oampLeStep_def {M K : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) (u : Fin K → ℂ) :
    oampLeStep STilde y u = u + ((K : ℂ) / (M : ℂ)) • (STildeᴴ *ᵥ (y - STilde *ᵥ u)) := rfl

@[simp, grind =] theorem oampLeStep_apply {M K : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) (u : Fin K → ℂ) (k : Fin K) :
    oampLeStep STilde y u k = u k + ((K : ℂ) / (M : ℂ)) * (STildeᴴ *ᵥ (y - STilde *ᵥ u)) k := rfl

/-- OAMP module A state-evolution variance `\tau = ((K - M) / M) v + (K / M) \sigma^2`. -/
noncomputable def oampLeVariance (M K : ℕ) (v sigmaSq : ℝ) : ℝ :=
  (((K : ℝ) - (M : ℝ)) / (M : ℝ)) * v + ((K : ℝ) / (M : ℝ)) * sigmaSq

/-- Definitional equality for `oampLeVariance`. -/
theorem oampLeVariance_def (M K : ℕ) (v sigmaSq : ℝ) : oampLeVariance M K v sigmaSq =
    (((K : ℝ) - (M : ℝ)) / (M : ℝ)) * v + ((K : ℝ) / (M : ℝ)) * sigmaSq := rfl

@[simp, grind =] theorem oampLeVariance_eq (M K : ℕ) (v sigmaSq : ℝ) :
    oampLeVariance M K v sigmaSq =
      (((K : ℝ) - (M : ℝ)) / (M : ℝ)) * v + ((K : ℝ) / (M : ℝ)) * sigmaSq := rfl

/-- Nonnegativity of `oampLeVariance` when `M ≤ K`, `0 ≤ v`, and `0 ≤ sigmaSq`. -/
theorem oampLeVariance_nonneg {M K : ℕ} (hMK : M ≤ K) {v sigmaSq : ℝ}
    (hv : 0 ≤ v) (hsigma : 0 ≤ sigmaSq) :
    0 ≤ oampLeVariance M K v sigmaSq := by
  rw [oampLeVariance_eq]
  have hsub : 0 ≤ (K : ℝ) - (M : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hMK)
  positivity

/-- Strict positivity of `oampLeVariance` when `0 < M ≤ K`, `0 ≤ v`, and `0 < sigmaSq`. -/
theorem oampLeVariance_pos {M K : ℕ} (hM : 0 < M) (hMK : M ≤ K) {v sigmaSq : ℝ}
    (hv : 0 ≤ v) (hsigma : 0 < sigmaSq) :
    0 < oampLeVariance M K v sigmaSq := by
  rw [oampLeVariance_eq]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le hM hMK)
  have hsub : 0 ≤ (K : ℝ) - (M : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hMK)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hsub hM_pos.le) hv)
    (mul_pos (div_pos hK_pos hM_pos) hsigma)

/-- Zero-trace orthogonality `tr(I_K - (K / M) Aᴴ A) = 0` of the OAMP LE error transfer matrix
for any partial unitary `A` with `M > 0`. -/
theorem trace_oampLeErrorMatrix_eq_zero {M K : ℕ} {A : Matrix (Fin M) (Fin K) ℂ}
    (hA : IsPartialUnitary A) (hM : 0 < M) :
    Matrix.trace (1 - ((K : ℂ) / (M : ℂ)) • (Aᴴ * A)) = 0 := by
  have hA' : A * Aᴴ = 1 := hA
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
    Matrix.trace_mul_comm Aᴴ A, hA', Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    div_mul_cancel₀ _ hM_ne, sub_self]

/-- Frobenius squared-norm identity `tr((I_K - (K / M) Aᴴ A)ᴴ (I_K - (K / M) Aᴴ A)) = (K - M) K / M`
for the OAMP LE error transfer matrix when `A` is partial unitary and `M > 0`. -/
theorem trace_oampLeErrorMatrix_conjTranspose_mul {M K : ℕ} {A : Matrix (Fin M) (Fin K) ℂ}
    (hA : IsPartialUnitary A) (hM : 0 < M) :
    Matrix.trace ((1 - ((K : ℂ) / (M : ℂ)) • (Aᴴ * A))ᴴ *
      (1 - ((K : ℂ) / (M : ℂ)) • (Aᴴ * A))) = ((K : ℂ) - (M : ℂ)) * (K : ℂ) / (M : ℂ) := by
  have hA' : A * Aᴴ = 1 := hA
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let c : ℂ := (K : ℂ) / (M : ℂ)
  have hherm : (1 - c • (Aᴴ * A))ᴴ = 1 - c • (Aᴴ * A) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      show star c = c by simp [c], Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hidem : (Aᴴ * A) * (Aᴴ * A) = Aᴴ * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A Aᴴ A, hA', Matrix.one_mul]
  have hmul : (1 - c • (Aᴴ * A)) * (1 - c • (Aᴴ * A)) = 1 + (c * c - 2 * c) • (Aᴴ * A) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hidem]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have htr_gram : Matrix.trace (Aᴴ * A) = (M : ℂ) := by
    rw [Matrix.trace_mul_comm Aᴴ A, hA', Matrix.trace_one, Fintype.card_fin]
  rw [hherm, hmul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
    htr_gram, smul_eq_mul]
  dsimp only [c]; field_simp; ring

/-- Frobenius squared-norm identity `tr(((K / M) Aᴴ) ((K / M) Aᴴ)ᴴ) = K^2 / M` for the OAMP LE
noise amplification matrix when `A` is partial unitary and `M > 0`. -/
theorem trace_oampLeNoiseMatrix_mul_conjTranspose {M K : ℕ} {A : Matrix (Fin M) (Fin K) ℂ}
    (hA : IsPartialUnitary A) (hM : 0 < M) :
    Matrix.trace ((((K : ℂ) / (M : ℂ)) • Aᴴ) * (((K : ℂ) / (M : ℂ)) • Aᴴ)ᴴ) =
      (K : ℂ) ^ 2 / (M : ℂ) := by
  have hA' : A * Aᴴ = 1 := hA
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Matrix.conjTranspose_smul, show star ((K : ℂ) / (M : ℂ)) = (K : ℂ) / (M : ℂ) by simp,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, Matrix.trace_mul_comm Aᴴ A, hA', Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]
  field_simp

/-- Linear error decomposition
`oampLeStep S̃ (S̃ x + w) u - x = (I_K - (K / M) S̃ᴴ S̃) (u - x) + ((K / M) S̃ᴴ) w`. -/
theorem oampLeStep_sub_eq {M K : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (x u : Fin K → ℂ) (w : Fin M → ℂ) :
    oampLeStep STilde (STilde *ᵥ x + w) u - x =
      (1 - ((K : ℂ) / (M : ℂ)) • (STildeᴴ * STilde)) *ᵥ (u - x) +
        (((K : ℂ) / (M : ℂ)) • STildeᴴ) *ᵥ w := by
  ext k
  have hvec : STilde *ᵥ x + w - STilde *ᵥ u = w - STilde *ᵥ (u - x) := by
    rw [Matrix.mulVec_sub]; abel
  simp only [oampLeStep_apply, Pi.sub_apply, Pi.add_apply, hvec, Matrix.mulVec_sub,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact MSE identity for `oampLeStep`: when `S̃` is partial unitary with `M, K > 0`, `u - x` has
covariance `v I_K`, `w` has covariance `\sigma^2 I_M`, and `u - x` is uncorrelated with `w`, the
average per-device MSE after `oampLeStep` equals `oampLeVariance M K v \sigma^2`. -/
theorem oampLeStep_mse_eq {M K : ℕ} {STilde : Matrix (Fin M) (Fin K) ℂ}
    (hS : IsPartialUnitary STilde) (hM : 0 < M) (hK : 0 < K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x u : Ω → Fin K → ℂ) (w : Ω → Fin M → ℂ) (v sigmaSq : ℝ)
    (hint_ee : ∀ k₁ k₂, Integrable (fun ω ↦ (u ω k₁ - x ω k₁) * star (u ω k₂ - x ω k₂)) μ)
    (hint_ww : ∀ m₁ m₂, Integrable (fun ω ↦ w ω m₁ * star (w ω m₂)) μ)
    (hint_ew : ∀ k m, Integrable (fun ω ↦ (u ω k - x ω k) * star (w ω m)) μ)
    (hcov_ee : ∀ k₁ k₂,
      (∫ ω, (u ω k₁ - x ω k₁) * star (u ω k₂ - x ω k₂) ∂μ) = if k₁ = k₂ then (v : ℂ) else 0)
    (hcov_ww : ∀ m₁ m₂,
      (∫ ω, w ω m₁ * star (w ω m₂) ∂μ) = if m₁ = m₂ then (sigmaSq : ℂ) else 0)
    (hcov_ew : ∀ k m, (∫ ω, (u ω k - x ω k) * star (w ω m) ∂μ) = 0) :
    (1 / (K : ℝ)) *
      ∫ ω, (∑ k, ‖oampLeStep STilde (STilde *ᵥ x ω + w ω) (u ω) k - x ω k‖ ^ 2) ∂μ =
        oampLeVariance M K v sigmaSq := by
  let B : Matrix (Fin K) (Fin K) ℂ := 1 - ((K : ℂ) / (M : ℂ)) • (STildeᴴ * STilde)
  let G : Matrix (Fin K) (Fin M) ℂ := ((K : ℂ) / (M : ℂ)) • STildeᴴ
  let e : Ω → Fin K → ℂ := fun ω k ↦ u ω k - x ω k
  have hint_we : ∀ m k, Integrable (fun ω ↦ w ω m * star (e ω k)) μ := fun m k ↦ by
    rw [show (fun ω ↦ w ω m * star (e ω k)) = fun ω ↦ star ((u ω k - x ω k) * star (w ω m)) by
      ext ω; simp [e, star_mul', mul_comm]]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hint_ew k m)
  have hcov_we : ∀ m k, (∫ ω, w ω m * star (e ω k) ∂μ) = 0 := fun m k ↦ by
    rw [show (∫ ω, w ω m * star (e ω k) ∂μ) =
        (starRingEnd ℂ) (∫ ω, e ω k * star (w ω m) ∂μ) by
      rw [← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        simp [e, RCLike.star_def, mul_comm]), hcov_ew k m, map_zero]
  have hpoint_complex : ∀ ω,
      ((∑ k, ‖oampLeStep STilde (STilde *ᵥ x ω + w ω) (u ω) k - x ω k‖ ^ 2 : ℝ) : ℂ) =
        (∑ k, (B *ᵥ e ω) k * star ((B *ᵥ e ω) k)) + (∑ k, (G *ᵥ w ω) k * star ((G *ᵥ w ω) k)) +
          (∑ k, (B *ᵥ e ω) k * star ((G *ᵥ w ω) k)) +
          (∑ k, (G *ᵥ w ω) k * star ((B *ᵥ e ω) k)) := fun ω ↦ by
    simp_rw [show ∀ k, oampLeStep STilde (STilde *ᵥ x ω + w ω) (u ω) k - x ω k =
      (B *ᵥ e ω) k + (G *ᵥ w ω) k from fun k ↦
        congrFun (oampLeStep_sub_eq STilde (x ω) (u ω) (w ω)) k, complex_sum_norm_sq_add]
  have hint_eq_complex :
      ((∫ ω, ∑ k, ‖oampLeStep STilde (STilde *ᵥ x ω + w ω) (u ω) k - x ω k‖ ^ 2 ∂μ : ℝ) : ℂ) =
        (v : ℂ) * Matrix.trace (Bᴴ * B) + (sigmaSq : ℂ) * Matrix.trace (Gᴴ * G) := by
    have hofReal :
        ((∫ ω, ∑ k, ‖oampLeStep STilde (STilde *ᵥ x ω + w ω) (u ω) k - x ω k‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ ω, ((∑ k, ‖oampLeStep STilde (STilde *ᵥ x ω + w ω) (u ω) k - x ω k‖ ^ 2 : ℝ) : ℂ) ∂μ :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hofReal]; simp_rw [hpoint_complex]
    rw [integral_add_four μ _ _ _ _ (integrable_mulVec_inner μ B B e e hint_ee)
        (integrable_mulVec_inner μ G G w w hint_ww) (integrable_mulVec_inner μ B G e w hint_ew)
        (integrable_mulVec_inner μ G B w e hint_we),
      integral_mulVec_inner_eq μ B B e e hint_ee, integral_mulVec_inner_eq μ G G w w hint_ww,
      integral_mulVec_inner_eq μ B G e w hint_ew, integral_mulVec_inner_eq μ G B w e hint_we]
    dsimp only [e] at hcov_we ⊢
    simp only [hcov_ee, hcov_ww, hcov_ew, hcov_we, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ← Finset.mul_sum, mul_comm]
  rw [trace_oampLeErrorMatrix_conjTranspose_mul hS hM, Matrix.trace_mul_comm Gᴴ G,
    trace_oampLeNoiseMatrix_mul_conjTranspose hS hM] at hint_eq_complex
  have hreal_integral :
      (∫ ω, ∑ k, ‖oampLeStep STilde (STilde *ᵥ x ω + w ω) (u ω) k - x ω k‖ ^ 2 ∂μ) =
        v * (((K : ℝ) - (M : ℝ)) * (K : ℝ) / (M : ℝ)) + sigmaSq * ((K : ℝ) ^ 2 / (M : ℝ)) :=
    Complex.ofReal_injective (by push_cast; exact hint_eq_complex)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [hreal_integral, oampLeVariance_eq]; field_simp

end OampModuleA

/-! ### OAMP Module B: Orthogonalized Nonlinear Estimator -/

section OampModuleB

/-- Per-slot average posterior variance `\bar{\gamma}_t = (1 / K) \sum_{k=1}^K \gamma_{k,t}`. -/
noncomputable def oampSlotAvgVar {K : ℕ} (gamma : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, gamma k

/-- Definitional equality for `oampSlotAvgVar`. -/
theorem oampSlotAvgVar_def {K : ℕ} (gamma : Fin K → ℝ) :
    oampSlotAvgVar gamma = (1 / (K : ℝ)) * ∑ k : Fin K, gamma k := rfl

@[simp, grind =] theorem oampSlotAvgVar_apply {K : ℕ} (gamma : Fin K → ℝ) :
    oampSlotAvgVar gamma = (1 / (K : ℝ)) * ∑ k : Fin K, gamma k := rfl

/-- Nonnegativity of `oampSlotAvgVar` when all device posterior variances are nonnegative. -/
theorem oampSlotAvgVar_nonneg {K : ℕ} {gamma : Fin K → ℝ} (hg : ∀ k, 0 ≤ gamma k) :
    0 ≤ oampSlotAvgVar gamma :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hg k)

/-- Orthogonalization scaling factor `C_t = \tau_t / (\tau_t - \bar{\gamma}_t)`. -/
noncomputable def oampNleScale (tau gammaBar : ℝ) : ℝ :=
  tau / (tau - gammaBar)

/-- Definitional equality for `oampNleScale`. -/
theorem oampNleScale_def (tau gammaBar : ℝ) :
    oampNleScale tau gammaBar = tau / (tau - gammaBar) := rfl

@[simp, grind =] theorem oampNleScale_apply (tau gammaBar : ℝ) :
    oampNleScale tau gammaBar = tau / (tau - gammaBar) := rfl

/-- OAMP Module B extrinsic error variance `v_t = (1 / \bar{\gamma}_t - 1 / \tau_t)^{-1}`. -/
noncomputable def oampNleVariance (tau gammaBar : ℝ) : ℝ :=
  (gammaBar⁻¹ - tau⁻¹)⁻¹

/-- Definitional equality for `oampNleVariance`. -/
theorem oampNleVariance_def (tau gammaBar : ℝ) :
    oampNleVariance tau gammaBar = (gammaBar⁻¹ - tau⁻¹)⁻¹ := rfl

@[simp, grind =] theorem oampNleVariance_apply (tau gammaBar : ℝ) :
    oampNleVariance tau gammaBar = (gammaBar⁻¹ - tau⁻¹)⁻¹ := rfl

/-- Rational simplification `oampNleVariance tau gammaBar = (tau * gammaBar) / (tau - gammaBar)`
whenever `tau ≠ 0` and `gammaBar ≠ 0`. -/
theorem oampNleVariance_eq_div {tau gammaBar : ℝ} (htau : tau ≠ 0) (hgamma : gammaBar ≠ 0) :
    oampNleVariance tau gammaBar = (tau * gammaBar) / (tau - gammaBar) := by
  rw [oampNleVariance_def]
  by_cases hsub : tau - gammaBar = 0
  · have heq : tau = gammaBar := sub_eq_zero.mp hsub
    subst heq; simp
  · have hdiff : gammaBar⁻¹ - tau⁻¹ = (tau - gammaBar) / (tau * gammaBar) := by
      field_simp [htau, hgamma]
    rw [hdiff, inv_div]

/-- Strict positivity of `oampNleVariance` when `0 < gammaBar < tau`. -/
theorem oampNleVariance_pos {tau gammaBar : ℝ} (hgamma : 0 < gammaBar) (hlt : gammaBar < tau) :
    0 < oampNleVariance tau gammaBar := by
  have htau : 0 < tau := lt_trans hgamma hlt
  rw [oampNleVariance_eq_div htau.ne' hgamma.ne']
  exact div_pos (mul_pos htau hgamma) (sub_pos.mpr hlt)

/-- OAMP Module B orthogonalized nonlinear estimate
`u = C_t (\mu - (\bar{\gamma}_t / \tau_t) r)` with `C_t = \tau_t / (\tau_t - \bar{\gamma}_t)`. -/
noncomputable def oampNleStep (tau gammaBar : ℝ) (mu r : ℂ) : ℂ :=
  (oampNleScale tau gammaBar : ℂ) * (mu - ((gammaBar / tau : ℝ) : ℂ) * r)

/-- Definitional equality for `oampNleStep`. -/
theorem oampNleStep_def (tau gammaBar : ℝ) (mu r : ℂ) :
    oampNleStep tau gammaBar mu r =
      (oampNleScale tau gammaBar : ℂ) * (mu - ((gammaBar / tau : ℝ) : ℂ) * r) := rfl

@[simp, grind =] theorem oampNleStep_apply (tau gammaBar : ℝ) (mu r : ℂ) :
    oampNleStep tau gammaBar mu r =
      ((tau / (tau - gammaBar) : ℝ) : ℂ) * (mu - ((gammaBar / tau : ℝ) : ℂ) * r) := rfl

/-- Pointwise error decomposition for `oampNleStep` on an AWGN observation `r = x + \sqrt{\tau} z`
whenever `0 < tau` and `tau ≠ vartheta`. -/
theorem oampNleStep_sub_eq {tau vartheta : ℝ} (htau : 0 < tau) (hne : tau ≠ vartheta)
    (mu x z : ℂ) :
    oampNleStep tau vartheta mu (x + (Real.sqrt tau : ℂ) * z) - x =
      ((tau / (tau - vartheta) : ℝ) : ℂ) *
        ((mu - x) - ((vartheta / Real.sqrt tau : ℝ) : ℂ) * z) := by
  have hsq : (Real.sqrt tau : ℂ) * (Real.sqrt tau : ℂ) = (tau : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt htau.le]
  have hsqrt_ne : (Real.sqrt tau : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr htau)
  have htau_ne : (tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htau.ne'
  have hsub_ne : (tau : ℂ) - (vartheta : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne
  rw [oampNleStep_apply]
  push_cast
  field_simp [hsqrt_ne, htau_ne, hsub_ne]
  linear_combination -(vartheta : ℂ) * z * hsq

/-- Divergence-free orthogonality and exact extrinsic variance identity for OAMP Module B:
if `M` satisfies the MMSE orthogonality conditions `E[(M - X) \overline{X + \sqrt{\tau} Z}] = 0`
and `E[(M - X) \overline{M}] = 0` with `E[\|Z\|^2] = 1`, then `U - X` is orthogonal to `Z` and
has second moment `E[\|U - X\|^2] = oampNleVariance \tau \vartheta`. -/
theorem oampNleStep_orthogonality_and_mse {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {tau vartheta : ℝ} (htau : 0 < tau) (hvpos : 0 < vartheta) (hlt : vartheta < tau)
    (X Z M : Ω → ℂ)
    (hX : MemLp X 2 P) (hZ : MemLp Z 2 P) (hM : MemLp M 2 P)
    (hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1)
    (horth_M : ∫ ω, (M ω - X ω) * star (M ω) ∂P = 0)
    (horth_R : ∫ ω, (M ω - X ω) * star (X ω + (Real.sqrt tau : ℂ) * Z ω) ∂P = 0)
    (hv_eq : ∫ ω, ‖M ω - X ω‖ ^ 2 ∂P = vartheta) :
    let U : Ω → ℂ := fun ω ↦ oampNleStep tau vartheta (M ω) (X ω + (Real.sqrt tau : ℂ) * Z ω)
    (∫ ω, (U ω - X ω) * star (Z ω) ∂P = 0) ∧
      (∫ ω, ‖U ω - X ω‖ ^ 2 ∂P = oampNleVariance tau vartheta) := by
  intro U
  set E : Ω → ℂ := fun ω ↦ M ω - X ω
  have hE : MemLp E 2 P := hM.sub hX
  have hEZ_int : Integrable (fun ω ↦ E ω * star (Z ω)) P := hE.integrable_mul hZ.star
  have hEX_int : Integrable (fun ω ↦ E ω * star (X ω)) P := hE.integrable_mul hX.star
  have hEM_int : Integrable (fun ω ↦ E ω * star (M ω)) P := hE.integrable_mul hM.star
  have hEE_int : Integrable (fun ω ↦ E ω * star (E ω)) P := hE.integrable_mul hE.star
  have hZZ_int : Integrable (fun ω ↦ Z ω * star (Z ω)) P := hZ.integrable_mul hZ.star
  have hnormC : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hEE_val : ∫ ω, E ω * star (E ω) ∂P = (vartheta : ℂ) := by
    simp_rw [hnormC]
    exact (integral_ofReal (𝕜 := ℂ) (f := fun ω ↦ ‖E ω‖ ^ 2)).trans (by rw [hv_eq])
  have hZZ_val : ∫ ω, Z ω * star (Z ω) ∂P = 1 := by
    simp_rw [hnormC]
    rw [show (∫ ω, ((‖Z ω‖ ^ 2 : ℝ) : ℂ) ∂P) = ((∫ ω, ‖Z ω‖ ^ 2 ∂P : ℝ) : ℂ) from
      integral_ofReal, hZ_var, Complex.ofReal_one]
  have hEX_val : ∫ ω, E ω * star (X ω) ∂P = -(vartheta : ℂ) := by
    have hpt : ∀ ω, E ω * star (X ω) = E ω * star (M ω) - E ω * star (E ω) := fun ω ↦ by
      have hs : star (E ω) = star (M ω) - star (X ω) := star_sub (M ω) (X ω)
      rw [hs]; ring
    simp_rw [hpt]
    rw [integral_sub hEM_int hEE_int, horth_M, hEE_val, zero_sub]
  have hsqrt_pos : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have hsqrt_ne : (Real.sqrt tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hEZ_val : ∫ ω, E ω * star (Z ω) ∂P = ((vartheta / Real.sqrt tau : ℝ) : ℂ) := by
    have hpt : ∀ ω, (M ω - X ω) * star (X ω + (Real.sqrt tau : ℂ) * Z ω) =
        E ω * star (X ω) + (Real.sqrt tau : ℂ) * (E ω * star (Z ω)) := fun ω ↦ by
      have hs : star (X ω + (Real.sqrt tau : ℂ) * Z ω) =
          star (X ω) + (Real.sqrt tau : ℂ) * star (Z ω) := by
        rw [star_add, star_mul', show star (Real.sqrt tau : ℂ) = (Real.sqrt tau : ℂ) by simp]
      change E ω * star (X ω + (Real.sqrt tau : ℂ) * Z ω) = _
      rw [hs]; ring
    have hsum := horth_R
    simp_rw [hpt] at hsum
    rw [integral_add hEX_int (hEZ_int.const_mul _), integral_const_mul, hEX_val] at hsum
    apply mul_left_cancel₀ hsqrt_ne
    push_cast
    rw [mul_div_cancel₀ _ hsqrt_ne]
    linear_combination hsum
  have hU_pt : ∀ ω, U ω - X ω = ((tau / (tau - vartheta) : ℝ) : ℂ) *
      (E ω - ((vartheta / Real.sqrt tau : ℝ) : ℂ) * Z ω) := fun ω ↦
    oampNleStep_sub_eq htau hlt.ne' (M ω) (X ω) (Z ω)
  constructor
  · have hpt : ∀ ω, (U ω - X ω) * star (Z ω) =
        ((tau / (tau - vartheta) : ℝ) : ℂ) *
          (E ω * star (Z ω) - ((vartheta / Real.sqrt tau : ℝ) : ℂ) * (Z ω * star (Z ω))) :=
      fun ω ↦ by rw [hU_pt ω]; ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_sub hEZ_int (hZZ_int.const_mul _), integral_const_mul,
      hEZ_val, hZZ_val, mul_one, sub_self, mul_zero]
  · have hnorm_pt : ∀ ω, ‖U ω - X ω‖ ^ 2 =
        (tau / (tau - vartheta)) ^ 2 *
          (‖E ω‖ ^ 2 - 2 * (vartheta / Real.sqrt tau) * (E ω * star (Z ω)).re +
            (vartheta / Real.sqrt tau) ^ 2 * ‖Z ω‖ ^ 2) := fun ω ↦ by
      rw [hU_pt ω, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      congr 1
      have hc : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (a * star b).re + ‖b‖ ^ 2 := fun a b ↦ by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply,
          Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      rw [hc (E ω) (((vartheta / Real.sqrt tau : ℝ) : ℂ) * Z ω), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hre : (E ω * star (((vartheta / Real.sqrt tau : ℝ) : ℂ) * Z ω)).re =
          (vartheta / Real.sqrt tau) * (E ω * star (Z ω)).re := by
        have : E ω * star (((vartheta / Real.sqrt tau : ℝ) : ℂ) * Z ω) =
            ((vartheta / Real.sqrt tau : ℝ) : ℂ) * (E ω * star (Z ω)) := by simp; ring
        rw [this, Complex.re_ofReal_mul]
      rw [hre]; ring
    have hre_int : Integrable (fun ω ↦ (E ω * star (Z ω)).re) P :=
      (Complex.reCLM : ℂ →L[ℝ] ℝ).integrable_comp hEZ_int
    have hE_sq_int : Integrable (fun ω ↦ ‖E ω‖ ^ 2) P := by
      have h1 : (fun ω ↦ ‖E ω‖ ^ 2) = fun ω ↦ (E ω * star (E ω)).re := by
        ext ω; rw [hnormC, Complex.ofReal_re]
      rw [h1]; exact (Complex.reCLM : ℂ →L[ℝ] ℝ).integrable_comp hEE_int
    have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
      have h1 : (fun ω ↦ ‖Z ω‖ ^ 2) = fun ω ↦ (Z ω * star (Z ω)).re := by
        ext ω; rw [hnormC, Complex.ofReal_re]
      rw [h1]; exact (Complex.reCLM : ℂ →L[ℝ] ℝ).integrable_comp hZZ_int
    have hre_val : ∫ ω, (E ω * star (Z ω)).re ∂P = vartheta / Real.sqrt tau := by
      change ∫ ω, Complex.reCLM (E ω * star (Z ω)) ∂P = _
      rw [Complex.reCLM.integral_comp_comm hEZ_int, hEZ_val]; simp
    simp_rw [hnorm_pt]
    rw [integral_const_mul,
      integral_add (f := fun ω ↦ ‖E ω‖ ^ 2 - 2 * (vartheta / Real.sqrt tau) *
        (E ω * star (Z ω)).re) (g := fun ω ↦ (vartheta / Real.sqrt tau) ^ 2 * ‖Z ω‖ ^ 2)
        (hE_sq_int.sub (hre_int.const_mul _)) (hZ_sq_int.const_mul _),
      integral_sub (f := fun ω ↦ ‖E ω‖ ^ 2)
        (g := fun ω ↦ 2 * (vartheta / Real.sqrt tau) * (E ω * star (Z ω)).re)
        hE_sq_int (hre_int.const_mul _),
      integral_const_mul, integral_const_mul]
    rw [hv_eq, hre_val, hZ_var, oampNleVariance_eq_div htau.ne' hvpos.ne']
    have hsub_ne : tau - vartheta ≠ 0 := (sub_pos.mpr hlt).ne'
    have hsq_sqrt : Real.sqrt tau ^ 2 = tau := Real.sq_sqrt htau.le
    field_simp [hsqrt_pos.ne', htau.ne', hsub_ne]
    rw [hsq_sqrt]
    ring

end OampModuleB

/-! ### Iterative OAMP-MMV-SSL and OAMP-MMV-ASL Algorithms -/

section OampIterativeAlgorithms

/-- Bayesian activity detection set `\{k \mid 1 / 2 \le \text{score}_k\}` for device posterior
sparsity scores. -/
noncomputable def oampDetectedSet {K : ℕ} (score : Fin K → ℝ) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter fun k ↦ bayesianActivityDecision (score k)

/-- Definitional equality for `oampDetectedSet`. -/
theorem oampDetectedSet_def {K : ℕ} (score : Fin K → ℝ)
    [DecidablePred fun k ↦ bayesianActivityDecision (score k)] :
    oampDetectedSet score = Finset.univ.filter fun k ↦ bayesianActivityDecision (score k) := by
  classical
  unfold oampDetectedSet
  exact Finset.filter_congr_decidable _ _ _

@[simp, grind =] theorem mem_oampDetectedSet {K : ℕ} (score : Fin K → ℝ) (k : Fin K) :
    k ∈ oampDetectedSet score ↔ 1 / 2 ≤ score k := by
  classical
  simp [oampDetectedSet_def]

/-- Per-iteration variables of the OAMP-MMV-SSL algorithm across `K` devices and `T` symbols. -/
@[ext]
structure OampSslIterate (K T : ℕ) where
  /-- Orthogonalized nonlinear symbol estimates `u_t^i` passed into Module A. -/
  u : Fin T → Fin K → ℂ
  /-- Extrinsic NLE error variances `v_t^i` passed into Module A. -/
  v : Fin T → ℝ
  /-- Device-and-slot sparsity ratios `\lambda_{k,t}^i`. -/
  lam : Fin K → Fin T → ℝ
  /-- Estimated AWGN noise variance `(\sigma^2)^i`. -/
  sigmaSq : ℝ
  /-- Posterior sparsity ratios `\pi_{k,t}^i` from Module B. -/
  pi : Fin K → Fin T → ℝ
  /-- Posterior MMSE symbol estimates `\mu_t^i` from Module B. -/
  mu : Fin T → Fin K → ℂ

/-- Initial iterate (`i = 0`) for the OAMP-MMV-SSL algorithm with `u_t^0 = 0`, `v_t^0 = 1`,
`phaseTransitionInit M K`, and `snrNoiseInit y snr0`. -/
noncomputable def oampSslInit {M K T : ℕ} (y : Fin T → Fin M → ℂ) (snr0 : ℝ) :
    OampSslIterate K T where
  u := fun _ _ ↦ 0
  v := fun _ ↦ 1
  lam := fun _ _ ↦ phaseTransitionInit M K
  sigmaSq := snrNoiseInit y snr0
  pi := fun _ _ ↦ phaseTransitionInit M K
  mu := fun _ _ ↦ 0

/-- Single iteration of the OAMP-MMV-SSL algorithm executing Module A, Module B, and Module C. -/
noncomputable def oampSslStep {L M K T : ℕ} (c : Constellation L)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ)
    (prev : OampSslIterate K T) : OampSslIterate K T :=
  let r : Fin T → Fin K → ℂ := fun t ↦ oampLeStep STilde (y t) (prev.u t)
  let tau : Fin T → ℝ := fun t ↦ oampLeVariance M K (prev.v t) prev.sigmaSq
  let pi : Fin K → Fin T → ℝ := fun k t ↦
    sslPosteriorRatio c.symbols (r t k) (tau t) (prev.lam k t)
  let mu : Fin T → Fin K → ℂ := fun t k ↦
    sslPosteriorMean c.symbols (r t k) (tau t) (prev.lam k t)
  let gamma : Fin T → Fin K → ℝ := fun t k ↦
    sslPosteriorVar c.symbols (r t k) (tau t) (prev.lam k t)
  let gammaBar : Fin T → ℝ := fun t ↦ oampSlotAvgVar (gamma t)
  let vNext : Fin T → ℝ := fun t ↦ oampNleVariance (tau t) (gammaBar t)
  let uNext : Fin T → Fin K → ℂ := fun t k ↦
    oampNleStep (tau t) (gammaBar t) (mu t k) (r t k)
  let lamNext : Fin K → Fin T → ℝ := fun k _ ↦ emSslSparsityUpdate pi k
  let sigmaNext : ℝ := emNoiseVarUpdate y STilde mu gammaBar
  ⟨uNext, vNext, lamNext, sigmaNext, pi, mu⟩

/-- `I_iter`-step execution of the OAMP-MMV-SSL algorithm from `oampSslInit y snr0`. -/
noncomputable def oampSslRun {L M K T : ℕ} (c : Constellation L)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (snr0 : ℝ) :
    ℕ → OampSslIterate K T
  | 0 => oampSslInit y snr0
  | n + 1 => oampSslStep c STilde y (oampSslRun c STilde y snr0 n)

/-- Per-iteration variables of the OAMP-MMV-ASL algorithm across `K` devices and `T` symbols. -/
@[ext]
structure OampAslIterate (K T : ℕ) where
  /-- Orthogonalized nonlinear symbol estimates `u_t^i` passed into Module A. -/
  u : Fin T → Fin K → ℂ
  /-- Extrinsic NLE error variances `v_t^i` passed into Module A. -/
  v : Fin T → ℝ
  /-- Slot-shared device sparsity ratios `\lambda_k^i`. -/
  lam : Fin K → ℝ
  /-- Estimated AWGN noise variance `(\sigma^2)^i`. -/
  sigmaSq : ℝ
  /-- Extrinsic sum-product backward messages `\xi_{k,t}^i` from Module B. -/
  xi : Fin K → Fin T → ℝ
  /-- Posterior MMSE symbol estimates `\mu_t^i` from Module B. -/
  mu : Fin T → Fin K → ℂ

/-- Initial iterate (`i = 0`) for the OAMP-MMV-ASL algorithm with `u_t^0 = 0`, `v_t^0 = 1`,
`phaseTransitionInit M K`, and `snrNoiseInit y snr0`. -/
noncomputable def oampAslInit {M K T : ℕ} (y : Fin T → Fin M → ℂ) (snr0 : ℝ) :
    OampAslIterate K T where
  u := fun _ _ ↦ 0
  v := fun _ ↦ 1
  lam := fun _ ↦ phaseTransitionInit M K
  sigmaSq := snrNoiseInit y snr0
  xi := fun _ _ ↦ phaseTransitionInit M K
  mu := fun _ _ ↦ 0

/-- Single iteration of the OAMP-MMV-ASL algorithm executing Module A, sum-product Module B, and
EM Module C. -/
noncomputable def oampAslStep {L M K T : ℕ} (c : Constellation L)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ)
    (prev : OampAslIterate K T) : OampAslIterate K T :=
  let r : Fin T → Fin K → ℂ := fun t ↦ oampLeStep STilde (y t) (prev.u t)
  let tau : Fin T → ℝ := fun t ↦ oampLeVariance M K (prev.v t) prev.sigmaSq
  let xi : Fin K → Fin T → ℝ := fun k t ↦
    aslBackwardMsg c.symbols (fun t' ↦ r t' k) tau (prev.lam k) t
  let mu : Fin T → Fin K → ℂ := fun t k ↦
    aslPosteriorMean c.symbols (fun t' ↦ r t' k) tau (prev.lam k) t
  let gamma : Fin T → Fin K → ℝ := fun t k ↦
    aslPosteriorVar c.symbols (fun t' ↦ r t' k) tau (prev.lam k) t
  let gammaBar : Fin T → ℝ := fun t ↦ oampSlotAvgVar (gamma t)
  let vNext : Fin T → ℝ := fun t ↦ oampNleVariance (tau t) (gammaBar t)
  let uNext : Fin T → Fin K → ℂ := fun t k ↦
    oampNleStep (tau t) (gammaBar t) (mu t k) (r t k)
  let lamNext : Fin K → ℝ := fun k ↦ emAslSparsityUpdate xi k
  let sigmaNext : ℝ := emNoiseVarUpdate y STilde mu gammaBar
  ⟨uNext, vNext, lamNext, sigmaNext, xi, mu⟩

/-- `I_iter`-step execution of the OAMP-MMV-ASL algorithm from `oampAslInit y snr0`. -/
noncomputable def oampAslRun {L M K T : ℕ} (c : Constellation L)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (snr0 : ℝ) :
    ℕ → OampAslIterate K T
  | 0 => oampAslInit y snr0
  | n + 1 => oampAslStep c STilde y (oampAslRun c STilde y snr0 n)

/-- Domain preservation invariant for `oampSslRun`: for `0 < M ≤ K` and `0 ≤ snr0`, every
iteration maintains `\lambda_{k,t}^n \in [0, 1]`, `\pi_{k,t}^n \in [0, 1]`, and
`0 ≤ (\sigma^2)^n`. -/
theorem oampSslRun_invariant {L M K T : ℕ} (c : Constellation L) (hM : 0 < M) (hMK : M ≤ K)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) {snr0 : ℝ} (hsnr : 0 ≤ snr0)
    (n : ℕ) :
    (∀ k t, (oampSslRun c STilde y snr0 n).lam k t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k t, (oampSslRun c STilde y snr0 n).pi k t ∈ Set.Icc (0 : ℝ) 1) ∧
      0 ≤ (oampSslRun c STilde y snr0 n).sigmaSq := by
  induction n with
  | zero =>
    have hinit := phaseTransitionInit_mem_Ioc hM hMK
    exact ⟨fun _ _ ↦ ⟨hinit.1.le, hinit.2⟩, fun _ _ ↦ ⟨hinit.1.le, hinit.2⟩,
      snrNoiseInit_nonneg y hsnr⟩
  | succ n ih =>
    let prev := oampSslRun c STilde y snr0 n
    have hpi : ∀ k t, (oampSslStep c STilde y prev).pi k t ∈ Set.Icc (0 : ℝ) 1 :=
      fun k t ↦ sslPosteriorRatio_mem_Icc c.symbols _ _ (ih.1 k t)
    have hlam : ∀ k t, (oampSslStep c STilde y prev).lam k t ∈ Set.Icc (0 : ℝ) 1 :=
      fun k _ ↦ emSslSparsityUpdate_mem_Icc fun t ↦ hpi k t
    have hsig : 0 ≤ (oampSslStep c STilde y prev).sigmaSq :=
      emNoiseVarUpdate_nonneg y STilde _ fun t ↦
        oampSlotAvgVar_nonneg fun k ↦ sslPosteriorVar_nonneg c.symbols _ _ (ih.1 k t)
    exact ⟨hlam, hpi, hsig⟩

/-- Domain preservation invariant for `oampAslRun`: for `0 < M ≤ K` and `0 ≤ snr0`, every
iteration maintains `\lambda_k^n \in [0, 1]`, `\xi_{k,t}^n \in [0, 1]`, and `0 ≤ (\sigma^2)^n`. -/
theorem oampAslRun_invariant {L M K T : ℕ} (c : Constellation L) (hM : 0 < M) (hMK : M ≤ K)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) {snr0 : ℝ} (hsnr : 0 ≤ snr0)
    (n : ℕ) :
    (∀ k, (oampAslRun c STilde y snr0 n).lam k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k t, (oampAslRun c STilde y snr0 n).xi k t ∈ Set.Icc (0 : ℝ) 1) ∧
      0 ≤ (oampAslRun c STilde y snr0 n).sigmaSq := by
  induction n with
  | zero =>
    have hinit := phaseTransitionInit_mem_Ioc hM hMK
    exact ⟨fun _ ↦ ⟨hinit.1.le, hinit.2⟩, fun _ _ ↦ ⟨hinit.1.le, hinit.2⟩,
      snrNoiseInit_nonneg y hsnr⟩
  | succ n ih =>
    let prev := oampAslRun c STilde y snr0 n
    have hxi : ∀ k t, (oampAslStep c STilde y prev).xi k t ∈ Set.Icc (0 : ℝ) 1 :=
      fun k t ↦ aslBackwardMsg_mem_Icc c.symbols _ _ t (ih.1 k)
    have hlam : ∀ k, (oampAslStep c STilde y prev).lam k ∈ Set.Icc (0 : ℝ) 1 :=
      fun k ↦ emAslSparsityUpdate_mem_Icc fun t ↦ hxi k t
    have hsig : 0 ≤ (oampAslStep c STilde y prev).sigmaSq :=
      emNoiseVarUpdate_nonneg y STilde _ fun t ↦
        oampSlotAvgVar_nonneg fun k ↦ aslPosteriorVar_nonneg c.symbols _ _ t (ih.1 k)
    exact ⟨hlam, hxi, hsig⟩

/-- In the single-measurement-vector case `T = 1`, one iteration of `oampAslStep` produces the
exact same symbol estimates `mu`, nonlinear estimates `u`, extrinsic variances `v`, and updated
noise variance `sigmaSq` as `oampSslStep`. -/
theorem oampAslStep_finOne_eq_ssl {L M K : ℕ} (c : Constellation L)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin 1 → Fin M → ℂ)
    (prevSsl : OampSslIterate K 1) (prevAsl : OampAslIterate K 1)
    (hu : prevAsl.u = prevSsl.u) (hv : prevAsl.v = prevSsl.v)
    (hlam : ∀ k t, prevSsl.lam k t = prevAsl.lam k)
    (hsig : prevAsl.sigmaSq = prevSsl.sigmaSq) :
    (oampAslStep c STilde y prevAsl).mu = (oampSslStep c STilde y prevSsl).mu ∧
      (oampAslStep c STilde y prevAsl).u = (oampSslStep c STilde y prevSsl).u ∧
      (oampAslStep c STilde y prevAsl).v = (oampSslStep c STilde y prevSsl).v ∧
      (oampAslStep c STilde y prevAsl).sigmaSq = (oampSslStep c STilde y prevSsl).sigmaSq := by
  dsimp only [oampAslStep, oampSslStep]
  rw [hu, hv, hsig]
  have hmu : ∀ (t : Fin 1) (k : Fin K),
      aslPosteriorMean c.symbols (fun t' ↦ oampLeStep STilde (y t') (prevSsl.u t') k)
        (fun t' ↦ oampLeVariance M K (prevSsl.v t') prevSsl.sigmaSq) (prevAsl.lam k) t =
      sslPosteriorMean c.symbols (oampLeStep STilde (y t) (prevSsl.u t) k)
        (oampLeVariance M K (prevSsl.v t) prevSsl.sigmaSq) (prevSsl.lam k t) := fun t k ↦ by
    rw [aslPosteriorMean_def, aslBackwardMsg_finOne, hlam k t]
  have hgam : ∀ (t : Fin 1) (k : Fin K),
      aslPosteriorVar c.symbols (fun t' ↦ oampLeStep STilde (y t') (prevSsl.u t') k)
        (fun t' ↦ oampLeVariance M K (prevSsl.v t') prevSsl.sigmaSq) (prevAsl.lam k) t =
      sslPosteriorVar c.symbols (oampLeStep STilde (y t) (prevSsl.u t) k)
        (oampLeVariance M K (prevSsl.v t) prevSsl.sigmaSq) (prevSsl.lam k t) := fun t k ↦ by
    rw [aslPosteriorVar_def, aslBackwardMsg_finOne, hlam k t]
  refine ⟨funext₂ hmu, ?_, ?_, ?_⟩
  · ext t k; simp_rw [hmu, hgam]
  · ext t; simp_rw [hgam]
  · simp_rw [hmu, hgam]

/-- Genie-Aided OAMP exact support invariance: when `0 < L`, `0 < T`, and `prev.lam` encodes exact
Boolean device activity `(if alpha k then 1 else 0)`, `oampSslStep` yields `\pi_{k,t} = 1` on
active devices, `\pi_{k,t} = 0` and `\mu_{t,k} = 0` on inactive devices, and preserves
`\lambda_{k,t} = (if alpha k then 1 else 0)`. -/
theorem genieOampSslStep_preserves_support {L M K T : ℕ} (c : Constellation L)
    (hL : 0 < L) (hT : 0 < T) (STilde : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin T → Fin M → ℂ) (alpha : Fin K → Bool) (prev : OampSslIterate K T)
    (hlam : ∀ k t, prev.lam k t = if alpha k then 1 else 0) :
    let next := oampSslStep c STilde y prev
    (∀ k t, next.pi k t = if alpha k then 1 else 0) ∧
      (∀ k t, alpha k = false → next.mu t k = 0) ∧
      (∀ k t, next.lam k t = if alpha k then 1 else 0) := by
  intro next
  have hpi : ∀ k t, next.pi k t = if alpha k then 1 else 0 := fun k t ↦ by
    dsimp [next, oampSslStep]
    rw [hlam k t]
    cases alpha k
    · simp
    · simp [sslPosteriorRatio_one _ _ _ hL]
  refine ⟨hpi, fun k t hk ↦ ?_, fun k t ↦ ?_⟩
  · dsimp [next, oampSslStep]
    rw [hlam k t, hk]
    simp
  · change emSslSparsityUpdate next.pi k = _
    rw [emSslSparsityUpdate_apply]
    simp_rw [hpi k]
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    cases alpha k
    · simp
    · simp [inv_mul_cancel₀ hT_ne]

end OampIterativeAlgorithms

end Papers.arxiv_2011_07928
