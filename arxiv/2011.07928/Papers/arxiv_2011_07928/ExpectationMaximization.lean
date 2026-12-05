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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2011_07928.PosteriorInference
public import Papers.arxiv_2011_07928.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expectation-Maximization Parameter Updates and Score Asymptotics

Formalization under standard Lean axioms of the expectation-maximization (EM) noise-variance and
sparsity-ratio update rules, posterior bias-variance decomposition, auxiliary objective global
maximization, Gaussian-mixture Dirac-limit score asymptotics, and leave-one-out ASL sparsity
robustness from Mei, Gao, Wu, Chen, Zhang, Ng, and Di Renzo (`arXiv:2011.07928v1`).

## Main declarations

- **EM update rules & ASL leave-one-out robustness**:
  `emNoiseVarUpdate`, `emSmvSparsityUpdate`, `emSslSparsityUpdate`, `emAslSparsityUpdate`,
  `emAslNaiveSparsityUpdate`, `emAslNaiveSparsityUpdate_eq_zero_of_slot_zero`, and
  `emAslLeaveOneOut_pos_of_single_slot_zero`.
- **Posterior residual variance decomposition**:
  `noiseVar_posterior_decomposition` and `expected_residual_sq_eq_emNoiseVarUpdate`.
- **EM joint log-likelihood, noise-variance optimality & literal-sign counterexamples**:
  `smoothedSpikeSlabPdf`, `emJointLogLikelihood`, `emJointLogLikelihoodRaw`,
  `emJointLogLikelihood_eq_sum_log`, `emJointLogLikelihood_lt_raw`,
  `emJointLogLikelihood_ne_raw_qpsk_partialDft`, `emNoiseAuxObj`, `hasDerivAt_emNoiseAuxObj`,
  `deriv_emNoiseAuxObj_eq_zero_iff`, `emNoiseAuxObj_le_max`, `emNoiseAuxObjRaw`,
  `deriv_emNoiseAuxObjRaw_neg`, `emNoiseAuxObjRaw_not_max`, and
  `emNoiseAuxObjRaw_not_max_witness`.
- **Dirac-limit score asymptotics & Bernoulli cross-entropy maximization**:
  `emSparsityAuxObj`, `sum_emSparsityAuxObj_eq`, `hasDerivAt_emSparsityAuxObj`,
  `deriv_emSparsityAuxObj_eq_zero_iff`, `emSparsityAuxObj_le_max`, `gaussianMixtureScore`,
  `tendsto_gaussianMixtureScore_zero`, `tendsto_gaussianMixtureDerivative_symbol`, and
  `tendsto_emSparsityScoreExpectation`.

## Source correspondence

- `massive_access_v4.tex` (`arXiv:2011.07928v1`):
  - Section III-C-1: EM E-step and M-step,
    SMV updates, and SSL slot-averaged sparsity
    update.
  - Section III-C-2: ASL leave-one-out sparsity update.
  - Appendix A: joint log-likelihood (, Eq. (46)),
    factorized posterior (, Eq. (47)), noise-variance objective and update
    (, Eq. (48); , Eq. (49); ,
    Eq. (50); , Eq. (51)), Gaussian-smoothed Dirac score limits
    (–, Eqs. (53)–(57)), and full-product vs
    leave-one-out ASL sparsity update (, Eq. (58); ,
    Eq. (59)).

## Formalization Notes

- **Appendix A, Eq. (46) and Eq. (48)**:
  Eq. (46) writes `\ln p(Y \mid X) + \ln p(X)` as `\prod_{m,t} \mathcal{CN}(y_{m,t}; e_{m,t},
  \sigma^2) + \prod_{k,t} p(x_{k,t})` instead of `\sum_{m,t} \ln \mathcal{CN}(\dots) + \sum_{k,t}
  \ln p(x_{k,t})` (`emJointLogLikelihood_lt_raw`, `emJointLogLikelihood_ne_raw_qpsk_partialDft`),
  and Eq. (48) prints `+` instead of `-` before `\sum_{m,t} \mathrm{E}[\lvert y_{m,t} -
  e_{m,t}\rvert^2] / \sigma^2`, making the printed `Q(\theta, \theta^{i-1})` strictly decreasing
  on `(0, \infty)` rather than maximized at Eq. (22) / Eq. (49) (`deriv_emNoiseAuxObjRaw_neg`,
  `emNoiseAuxObjRaw_not_max`, `emNoiseAuxObjRaw_not_max_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2011_07928

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate Matrix NNReal Topology

/-! ### EM Update Rules and Leave-One-Out Robustness -/

/-- EM update rule for the AWGN noise variance across `T` OFDM symbols and `M` subcarriers. -/
noncomputable def emNoiseVarUpdate {M K T : ℕ} (y : Fin T → Fin M → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (mu : Fin T → Fin K → ℂ)
    (gammaBar : Fin T → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T,
    ((1 / (M : ℝ)) * ∑ m : Fin M, ‖y t m - STilde.mulVec (mu t) m‖ ^ 2 + gammaBar t)

/-- Definitional equation for `emNoiseVarUpdate`. -/
theorem emNoiseVarUpdate_def {M K T : ℕ} (y : Fin T → Fin M → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (mu : Fin T → Fin K → ℂ) :
    emNoiseVarUpdate y STilde mu = fun gammaBar ↦ (1 / (T : ℝ)) * ∑ t : Fin T,
      ((1 / (M : ℝ)) * ∑ m : Fin M, ‖y t m - STilde.mulVec (mu t) m‖ ^ 2 + gammaBar t) := rfl

@[simp, grind =] theorem emNoiseVarUpdate_apply {M K T : ℕ} (y : Fin T → Fin M → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (mu : Fin T → Fin K → ℂ) (gammaBar : Fin T → ℝ) :
    emNoiseVarUpdate y STilde mu gammaBar = (1 / (T : ℝ)) * ∑ t : Fin T,
      ((1 / (M : ℝ)) * ∑ m : Fin M, ‖y t m - STilde.mulVec (mu t) m‖ ^ 2 + gammaBar t) := rfl

/-- Non-negativity of `emNoiseVarUpdate` when slot posterior variances are non-negative. -/
theorem emNoiseVarUpdate_nonneg {M K T : ℕ} (y : Fin T → Fin M → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (mu : Fin T → Fin K → ℂ)
    {gammaBar : Fin T → ℝ} (hgamma : ∀ t, 0 ≤ gammaBar t) :
    0 ≤ emNoiseVarUpdate y STilde mu gammaBar := by
  rw [emNoiseVarUpdate_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
    add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hgamma t))

/-- Single-slot EM update rule for the device sparsity ratio. -/
def emSmvSparsityUpdate {K T : ℕ} (pi : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) : ℝ := pi k t

/-- Definitional equation for `emSmvSparsityUpdate`. -/
theorem emSmvSparsityUpdate_def {K T : ℕ} (pi : Fin K → Fin T → ℝ) (k : Fin K) :
    emSmvSparsityUpdate pi k = fun t ↦ pi k t := rfl

@[simp, grind =] theorem emSmvSparsityUpdate_apply {K T : ℕ} (pi : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) : emSmvSparsityUpdate pi k t = pi k t := rfl

/-- Range preservation in `[0, 1]` for `emSmvSparsityUpdate`. -/
theorem emSmvSparsityUpdate_mem_Icc {K T : ℕ} {pi : Fin K → Fin T → ℝ} {k : Fin K} {t : Fin T}
    (hpi : pi k t ∈ Set.Icc (0 : ℝ) 1) : emSmvSparsityUpdate pi k t ∈ Set.Icc (0 : ℝ) 1 := hpi

/-- EM update rule for the structured sparsity ratio in simplified structure learning. -/
noncomputable def emSslSparsityUpdate {K T : ℕ} (pi : Fin K → Fin T → ℝ) (k : Fin K) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, pi k t

/-- Definitional equation for `emSslSparsityUpdate`. -/
theorem emSslSparsityUpdate_def {K T : ℕ} (pi : Fin K → Fin T → ℝ) :
    emSslSparsityUpdate pi = fun k ↦ (1 / (T : ℝ)) * ∑ t : Fin T, pi k t := rfl

@[simp, grind =] theorem emSslSparsityUpdate_apply {K T : ℕ} (pi : Fin K → Fin T → ℝ)
    (k : Fin K) : emSslSparsityUpdate pi k = (1 / (T : ℝ)) * ∑ t : Fin T, pi k t := rfl

/-- Non-negativity of `emSslSparsityUpdate`. -/
theorem emSslSparsityUpdate_nonneg {K T : ℕ} {pi : Fin K → Fin T → ℝ} {k : Fin K}
    (hpi : ∀ t, 0 ≤ pi k t) : 0 ≤ emSslSparsityUpdate pi k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ hpi t)

/-- Upper bound by `1` for `emSslSparsityUpdate`. -/
theorem emSslSparsityUpdate_le_one {K T : ℕ} {pi : Fin K → Fin T → ℝ} {k : Fin K}
    (hpi : ∀ t, pi k t ≤ 1) : emSslSparsityUpdate pi k ≤ 1 := by
  rw [emSslSparsityUpdate_apply]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hsum : ∑ t : Fin T, pi k t ≤ (T : ℝ) := by
      simpa using (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hpi t)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (one_div_mul_cancel (Nat.cast_ne_zero.mpr hT.ne'))

/-- Range preservation in `[0, 1]` for `emSslSparsityUpdate`. -/
theorem emSslSparsityUpdate_mem_Icc {K T : ℕ} {pi : Fin K → Fin T → ℝ} {k : Fin K}
    (hpi : ∀ t, pi k t ∈ Set.Icc (0 : ℝ) 1) : emSslSparsityUpdate pi k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨emSslSparsityUpdate_nonneg fun t ↦ (hpi t).1, emSslSparsityUpdate_le_one fun t ↦ (hpi t).2⟩

/-- EM update rule for the structured sparsity ratio in accurate structure learning. -/
noncomputable def emAslSparsityUpdate {K T : ℕ} (xi : Fin K → Fin T → ℝ) (k : Fin K) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, xi k t

/-- Definitional equation for `emAslSparsityUpdate`. -/
theorem emAslSparsityUpdate_def {K T : ℕ} (xi : Fin K → Fin T → ℝ) :
    emAslSparsityUpdate xi = fun k ↦ (1 / (T : ℝ)) * ∑ t : Fin T, xi k t := rfl

@[simp, grind =] theorem emAslSparsityUpdate_apply {K T : ℕ} (xi : Fin K → Fin T → ℝ)
    (k : Fin K) : emAslSparsityUpdate xi k = (1 / (T : ℝ)) * ∑ t : Fin T, xi k t := rfl

/-- Non-negativity of `emAslSparsityUpdate`. -/
theorem emAslSparsityUpdate_nonneg {K T : ℕ} {xi : Fin K → Fin T → ℝ} {k : Fin K}
    (hxi : ∀ t, 0 ≤ xi k t) : 0 ≤ emAslSparsityUpdate xi k := emSslSparsityUpdate_nonneg hxi

/-- Upper bound by `1` for `emAslSparsityUpdate`. -/
theorem emAslSparsityUpdate_le_one {K T : ℕ} {xi : Fin K → Fin T → ℝ} {k : Fin K}
    (hxi : ∀ t, xi k t ≤ 1) : emAslSparsityUpdate xi k ≤ 1 := emSslSparsityUpdate_le_one hxi

/-- Range preservation in `[0, 1]` for `emAslSparsityUpdate`. -/
theorem emAslSparsityUpdate_mem_Icc {K T : ℕ} {xi : Fin K → Fin T → ℝ} {k : Fin K}
    (hxi : ∀ t, xi k t ∈ Set.Icc (0 : ℝ) 1) : emAslSparsityUpdate xi k ∈ Set.Icc (0 : ℝ) 1 :=
  emSslSparsityUpdate_mem_Icc hxi

/-- Full-product (non-leave-one-out) ASL sparsity ratio formula
`(\lambda \prod_t \eta_t) / ((1 - \lambda) \prod_t (1 - \eta_t) + \lambda \prod_t \eta_t)`. -/
noncomputable def emAslNaiveSparsityUpdate {T : ℕ} (lam : ℝ) (eta : Fin T → ℝ) : ℝ :=
  let num := lam * ∏ t : Fin T, eta t
  num / ((1 - lam) * ∏ t : Fin T, (1 - eta t) + num)

/-- Definitional equation for `emAslNaiveSparsityUpdate`. -/
theorem emAslNaiveSparsityUpdate_def {T : ℕ} (lam : ℝ) (eta : Fin T → ℝ) :
    emAslNaiveSparsityUpdate lam eta =
      (lam * ∏ t : Fin T, eta t) /
        ((1 - lam) * ∏ t : Fin T, (1 - eta t) + lam * ∏ t : Fin T, eta t) := rfl

/-- If even a single slot `t₀` has `\eta_{t₀} = 0`, the full-product update
`emAslNaiveSparsityUpdate` collapses identically to `0`. -/
theorem emAslNaiveSparsityUpdate_eq_zero_of_slot_zero {T : ℕ} (lam : ℝ) (eta : Fin T → ℝ)
    (t₀ : Fin T) (ht₀ : eta t₀ = 0) :
    emAslNaiveSparsityUpdate lam eta = 0 := by
  have hprod : ∏ t : Fin T, eta t = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ t₀) ht₀
  simp [emAslNaiveSparsityUpdate_def, hprod]

/-- By contrast, when a single slot `t₀` of device `k` has `\eta_{k,t₀} = 0` while all other
slots satisfy `\eta_{k,t'} \in (0, 1)` and `lam k \in (0, 1)`, the leave-one-out update
`emAslSparsityUpdate` remains strictly positive. -/
theorem emAslLeaveOneOut_pos_of_single_slot_zero {K T : ℕ} (hT : 0 < T)
    (lam : Fin K → ℝ) (eta : Fin K → Fin T → ℝ) (k : Fin K)
    (hlam : lam k ∈ Set.Ioo (0 : ℝ) 1) (t₀ : Fin T)
    (ht₀ : eta k t₀ = 0) (hother : ∀ t' ≠ t₀, eta k t' ∈ Set.Ioo (0 : ℝ) 1) :
    0 < emAslSparsityUpdate (fun k' t ↦
      (lam k' * ∏ t' ∈ Finset.univ.erase t, eta k' t') /
        ((1 - lam k') * ∏ t' ∈ Finset.univ.erase t, (1 - eta k' t') +
          lam k' * ∏ t' ∈ Finset.univ.erase t, eta k' t')) k := by
  rw [emAslSparsityUpdate_apply]
  let term : Fin T → ℝ := fun t ↦
    (lam k * ∏ t' ∈ Finset.univ.erase t, eta k t') /
      ((1 - lam k) * ∏ t' ∈ Finset.univ.erase t, (1 - eta k t') +
        lam k * ∏ t' ∈ Finset.univ.erase t, eta k t')
  have heta_icc : ∀ t, eta k t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    by_cases ht : t = t₀
    · subst ht; simp [ht₀]
    · exact ⟨(hother t ht).1.le, (hother t ht).2.le⟩
  have hterm_nonneg : ∀ t, 0 ≤ term t := fun t ↦
    div_nonneg
      (mul_nonneg hlam.1.le (Finset.prod_nonneg fun t' _ ↦ (heta_icc t').1))
      (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hlam.2.le)
          (Finset.prod_nonneg fun t' _ ↦ sub_nonneg.mpr (heta_icc t').2))
        (mul_nonneg hlam.1.le (Finset.prod_nonneg fun t' _ ↦ (heta_icc t').1)))
  have ht₀_pos : 0 < term t₀ := by
    have hnum : 0 < lam k * ∏ t' ∈ Finset.univ.erase t₀, eta k t' :=
      mul_pos hlam.1 (Finset.prod_pos fun t' ht' ↦ (hother t' (Finset.ne_of_mem_erase ht')).1)
    have hrem : 0 < (1 - lam k) * ∏ t' ∈ Finset.univ.erase t₀, (1 - eta k t') :=
      mul_pos (sub_pos.mpr hlam.2) (Finset.prod_pos fun t' ht' ↦
        sub_pos.mpr (hother t' (Finset.ne_of_mem_erase ht')).2)
    exact div_pos hnum (add_pos hrem hnum)
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hT))
    (Finset.sum_pos' (fun t _ ↦ hterm_nonneg t) ⟨t₀, Finset.mem_univ t₀, ht₀_pos⟩)

/-! ### Noise-Variance Posterior Decomposition -/

/-- Algebraic reduction of the double sum over subcarriers and OFDM symbols in the EM
noise-variance update to `emNoiseVarUpdate` under partial-DFT column normalization. -/
theorem noiseVar_posterior_decomposition {M K T : ℕ} (hM : 0 < M)
    (y : Fin T → Fin M → ℂ) (STilde : Matrix (Fin M) (Fin K) ℂ)
    (hSTilde : ∀ m k, ‖STilde m k‖ ^ 2 = (K : ℝ)⁻¹)
    (mu : Fin T → Fin K → ℂ) (gamma : Fin T → Fin K → ℝ) :
    (1 / ((M : ℝ) * T)) * ∑ m : Fin M, ∑ t : Fin T,
      (‖y t m - STilde.mulVec (mu t) m‖ ^ 2 + ∑ k : Fin K, ‖STilde m k‖ ^ 2 * gamma t k) =
      emNoiseVarUpdate y STilde mu (fun t ↦ (1 / (K : ℝ)) * ∑ k : Fin K, gamma t k) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hinner (m : Fin M) (t : Fin T) :
      ∑ k : Fin K, ‖STilde m k‖ ^ 2 * gamma t k = (1 / (K : ℝ)) * ∑ k : Fin K, gamma t k := by
    simp_rw [hSTilde, ← Finset.mul_sum, one_div]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hrow (t : Fin T) : (∑ m : Fin M, (‖y t m - STilde.mulVec (mu t) m‖ ^ 2 +
      (1 / (K : ℝ)) * ∑ k : Fin K, gamma t k)) =
      (∑ m : Fin M, ‖y t m - STilde.mulVec (mu t) m‖ ^ 2) +
        (M : ℝ) * ((1 / (K : ℝ)) * ∑ k : Fin K, gamma t k) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hrow]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [emNoiseVarUpdate_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by field_simp [hM_ne]

private lemma memLp_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Ω → ℂ}
    (hE : MemLp E 2 P) : MemLp (fun ω ↦ (E ω).re) 2 P :=
  hE.of_le (Complex.continuous_re.comp_aestronglyMeasurable hE.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ Complex.abs_re_le_norm (E ω))

private lemma memLp_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Ω → ℂ}
    (hE : MemLp E 2 P) : MemLp (fun ω ↦ (E ω).im) 2 P :=
  hE.of_le (Complex.continuous_im.comp_aestronglyMeasurable hE.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ Complex.abs_im_le_norm (E ω))

private lemma real_integral_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) (U : Ω → ℝ) (hU : MemLp U 2 P) :
    ∫ ω, (c - U ω) ^ 2 ∂P = (c - ∫ ω, U ω ∂P) ^ 2 + ∫ ω, (U ω - ∫ ω', U ω' ∂P) ^ 2 ∂P := by
  set m : ℝ := ∫ ω, U ω ∂P
  have hU1 : Integrable U P := hU.integrable (by norm_num)
  let f1 : Ω → ℝ := fun ω ↦ (c - m) ^ 2 - 2 * (c - m) * (U ω - m)
  let f2 : Ω → ℝ := fun ω ↦ (U ω - m) ^ 2
  have h_lin : Integrable (fun ω ↦ 2 * (c - m) * (U ω - m)) P :=
    (hU1.sub (integrable_const m)).const_mul _
  have hf1 : Integrable f1 P := (integrable_const _).sub h_lin
  have hf2 : Integrable f2 P := (hU.sub (memLp_const m)).integrable_sq
  have hf1_int : ∫ ω, f1 ω ∂P = (c - m) ^ 2 := by
    simp only [f1]
    rw [integral_sub (integrable_const _) h_lin, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hU1 (integrable_const m), integral_const, probReal_univ,
      one_smul, sub_self, mul_zero, sub_zero]
  rw [(integral_congr_ae (ae_of_all P fun ω ↦ show (c - U ω) ^ 2 = f1 ω + f2 ω by
      dsimp [f1, f2]; ring)).trans (integral_add hf1 hf2), hf1_int]

private lemma integral_norm_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (y : ℂ) (E : Ω → ℂ) (hE : MemLp E 2 P) :
    ∫ ω, ‖y - E ω‖ ^ 2 ∂P =
      ‖y - ∫ ω, E ω ∂P‖ ^ 2 + ∫ ω, ‖E ω - ∫ ω', E ω' ∂P‖ ^ 2 ∂P := by
  have hE1 : Integrable E P := hE.integrable (by norm_num)
  have hre : MemLp (fun ω ↦ (E ω).re) 2 P := memLp_re hE
  have him : MemLp (fun ω ↦ (E ω).im) 2 P := memLp_im hE
  have hnorm_eq (a b : ℂ) : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; ring
  let y1 : Ω → ℝ := fun ω ↦ (y.re - (E ω).re) ^ 2
  let y2 : Ω → ℝ := fun ω ↦ (y.im - (E ω).im) ^ 2
  let e1 : Ω → ℝ := fun ω ↦ ((E ω).re - (∫ ω', E ω' ∂P).re) ^ 2
  let e2 : Ω → ℝ := fun ω ↦ ((E ω).im - (∫ ω', E ω' ∂P).im) ^ 2
  have hlhs : ∫ ω, ‖y - E ω‖ ^ 2 ∂P = (∫ ω, y1 ω ∂P) + ∫ ω, y2 ω ∂P :=
    (integral_congr_ae (ae_of_all P fun ω ↦ hnorm_eq y (E ω))).trans
      (integral_add ((memLp_const y.re).sub hre).integrable_sq
        ((memLp_const y.im).sub him).integrable_sq)
  have hrhs : ∫ ω, ‖E ω - ∫ ω', E ω' ∂P‖ ^ 2 ∂P = (∫ ω, e1 ω ∂P) + ∫ ω, e2 ω ∂P :=
    (integral_congr_ae (ae_of_all P fun ω ↦ hnorm_eq (E ω) (∫ ω', E ω' ∂P))).trans
      (integral_add (hre.sub (memLp_const _)).integrable_sq
        (him.sub (memLp_const _)).integrable_sq)
  have hre_int : ∫ ω, (E ω).re ∂P = (∫ ω, E ω ∂P).re :=
    Complex.reCLM.integral_comp_comm hE1
  have him_int : ∫ ω, (E ω).im ∂P = (∫ ω, E ω ∂P).im :=
    Complex.imCLM.integral_comp_comm hE1
  have h1 := real_integral_sub_sq_eq P y.re (fun ω ↦ (E ω).re) hre
  have h2 := real_integral_sub_sq_eq P y.im (fun ω ↦ (E ω).im) him
  rw [hre_int] at h1; rw [him_int] at h2
  rw [hlhs, hrhs, hnorm_eq y (∫ ω, E ω ∂P)]
  change (∫ ω, y1 ω ∂P) + ∫ ω, y2 ω ∂P = (y.re - (∫ ω, E ω ∂P).re) ^ 2 +
    (y.im - (∫ ω, E ω ∂P).im) ^ 2 + ((∫ ω, e1 ω ∂P) + ∫ ω, e2 ω ∂P)
  linarith

private lemma integral_centered_mul_conj_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U V : Ω → ℂ} (hUV : IndepFun U V P)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (s₁ s₂ : ℂ) :
    ∫ ω, ((s₁ * (U ω - ∫ ω', U ω' ∂P)) * star (s₂ * (V ω - ∫ ω', V ω' ∂P))).re ∂P = 0 := by
  let f : ℂ → ℂ := fun z ↦ s₁ * (z - ∫ ω', U ω' ∂P)
  let g : ℂ → ℂ := fun z ↦ s₂ * (z - ∫ ω', V ω' ∂P)
  have hfg : IndepFun (fun ω ↦ f (U ω)) (fun ω ↦ g (V ω)) P :=
    hUV.comp (measurable_const.mul (measurable_id.sub measurable_const))
      (measurable_const.mul (measurable_id.sub measurable_const))
  have hre_ind : IndepFun (fun ω ↦ (f (U ω)).re) (fun ω ↦ (g (V ω)).re) P :=
    hfg.comp Complex.continuous_re.measurable Complex.continuous_re.measurable
  have him_ind : IndepFun (fun ω ↦ (f (U ω)).im) (fun ω ↦ (g (V ω)).im) P :=
    hfg.comp Complex.continuous_im.measurable Complex.continuous_im.measurable
  have hf_mem : MemLp (fun ω ↦ f (U ω)) 2 P := (hU.sub (memLp_const _)).const_mul s₁
  have hg_mem : MemLp (fun ω ↦ g (V ω)) 2 P := (hV.sub (memLp_const _)).const_mul s₂
  have hfre : Integrable (fun ω ↦ (f (U ω)).re) P := (memLp_re hf_mem).integrable (by norm_num)
  have hfim : Integrable (fun ω ↦ (f (U ω)).im) P := (memLp_im hf_mem).integrable (by norm_num)
  have hgre : Integrable (fun ω ↦ (g (V ω)).re) P := (memLp_re hg_mem).integrable (by norm_num)
  have hgim : Integrable (fun ω ↦ (g (V ω)).im) P := (memLp_im hg_mem).integrable (by norm_num)
  have hf_int0 : ∫ ω, f (U ω) ∂P = 0 := by
    simp only [f]
    rw [integral_const_mul, integral_sub (hU.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hfre0 : ∫ ω, (f (U ω)).re ∂P = 0 := by
    change ∫ ω, Complex.reCLM (f (U ω)) ∂P = 0
    rw [Complex.reCLM.integral_comp_comm (hf_mem.integrable (by norm_num)), hf_int0, map_zero]
  have hfim0 : ∫ ω, (f (U ω)).im ∂P = 0 := by
    change ∫ ω, Complex.imCLM (f (U ω)) ∂P = 0
    rw [Complex.imCLM.integral_comp_comm (hf_mem.integrable (by norm_num)), hf_int0, map_zero]
  let p1 : Ω → ℝ := fun ω ↦ (f (U ω)).re * (g (V ω)).re
  let p2 : Ω → ℝ := fun ω ↦ (f (U ω)).im * (g (V ω)).im
  have hexp : ∀ ω, ((s₁ * (U ω - ∫ ω', U ω' ∂P)) * star (s₂ * (V ω - ∫ ω', V ω' ∂P))).re =
      p1 ω + p2 ω := fun ω ↦ by
    simp only [p1, p2, f, g, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h1 := hre_ind.integral_mul_eq_mul_integral
    hfre.aestronglyMeasurable hgre.aestronglyMeasurable
  have h2 := him_ind.integral_mul_eq_mul_integral
    hfim.aestronglyMeasurable hgim.aestronglyMeasurable
  simp only [Pi.mul_apply, hfre0, hfim0, zero_mul] at h1 h2
  rw [(integral_congr_ae (ae_of_all P hexp)).trans
    (integral_add (hre_ind.integrable_mul hfre hgre) (him_ind.integrable_mul hfim hgim))]
  simp only [p1, p2, h1, h2, add_zero]

private lemma integral_norm_sum_mul_sub_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : ℕ} (s : Fin K → ℂ) (X : Fin K → Ω → ℂ)
    (hInd : iIndepFun (fun k ω ↦ X k ω) P) (hX : ∀ k, MemLp (X k) 2 P) :
    ∫ ω, ‖(∑ k : Fin K, s k * X k ω) - ∫ ω', (∑ k : Fin K, s k * X k ω') ∂P‖ ^ 2 ∂P =
      ∑ k : Fin K, ‖s k‖ ^ 2 * ∫ ω, ‖X k ω - ∫ ω', X k ω' ∂P‖ ^ 2 ∂P := by
  have hint_sum : ∫ ω', (∑ k : Fin K, s k * X k ω') ∂P = ∑ k : Fin K, s k * ∫ ω', X k ω' ∂P := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ ((hX k).integrable (by norm_num)).const_mul (s k)]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  let Z : Fin K → Ω → ℂ := fun k ω ↦ s k * (X k ω - ∫ ω', X k ω' ∂P)
  have hZ_mem : ∀ k, MemLp (Z k) 2 P := fun k ↦ ((hX k).sub (memLp_const _)).const_mul (s k)
  have h_sub : ∀ ω, (∑ k : Fin K, s k * X k ω) - ∫ ω', (∑ k : Fin K, s k * X k ω') ∂P =
      ∑ k : Fin K, Z k ω := fun ω ↦ by
    rw [hint_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Z, mul_sub]
  have h_norm_sq (ω : Ω) :
      ‖∑ k : Fin K, Z k ω‖ ^ 2 = ∑ k : Fin K, ∑ k' : Fin K, (Z k ω * star (Z k' ω)).re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have h_int_pair (k k' : Fin K) : Integrable (fun ω ↦ (Z k ω * star (Z k' ω)).re) P := by
    refine ((hZ_mem k).integrable_mul (hZ_mem k')).norm.mono'
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((hZ_mem k).aestronglyMeasurable.mul (hZ_mem k').aestronglyMeasurable.star))
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |(Z k ω * star (Z k' ω)).re| ≤ ‖Z k ω * star (Z k' ω)‖ := Complex.abs_re_le_norm _
      _ = ‖(Z k * Z k') ω‖ := by simp
  have hint_eq : (∫ ω, ‖(∑ k : Fin K, s k * X k ω) - ∫ ω', (∑ k : Fin K, s k * X k ω') ∂P‖ ^ 2 ∂P) =
      ∫ ω, ∑ k : Fin K, ∑ k' : Fin K, (Z k ω * star (Z k' ω)).re ∂P :=
    integral_congr_ae (ae_of_all P fun ω ↦ (congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (h_sub ω)).trans
      (h_norm_sq ω))
  rw [hint_eq, integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun k' _ ↦ h_int_pair k k']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k' _ ↦ h_int_pair k k',
    Finset.sum_eq_single k (fun k' _ hk' ↦
      integral_centered_mul_conj_eq_zero P (hInd.indepFun hk'.symm) (hX k) (hX k') (s k) (s k'))
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  have h_diag (ω : Ω) : (Z k ω * star (Z k ω)).re = ‖s k‖ ^ 2 * ‖X k ω - ∫ ω', X k ω' ∂P‖ ^ 2 := by
    simp only [Z, Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [integral_congr_ae (ae_of_all P h_diag), integral_const_mul]

/-- Link between the expected squared observation residual and `emNoiseVarUpdate` under
factorized slot posterior distributions and partial-DFT column normalization. -/
theorem expected_residual_sq_eq_emNoiseVarUpdate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M K T : ℕ} (hM : 0 < M) (y : Fin T → Fin M → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (hSTilde : ∀ m k, ‖STilde m k‖ ^ 2 = (K : ℝ)⁻¹)
    (x : Fin T → Fin K → Ω → ℂ) (hInd : ∀ t, iIndepFun (fun k ω ↦ x t k ω) P)
    (hx : ∀ t k, MemLp (x t k) 2 P) :
    (1 / ((M : ℝ) * T)) * ∑ m : Fin M, ∑ t : Fin T,
      ∫ ω, ‖y t m - STilde.mulVec (fun k ↦ x t k ω) m‖ ^ 2 ∂P =
      emNoiseVarUpdate y STilde (fun t k ↦ ∫ ω, x t k ω ∂P)
        (fun t ↦ (1 / (K : ℝ)) * ∑ k : Fin K, ∫ ω, ‖x t k ω - ∫ ω', x t k ω' ∂P‖ ^ 2 ∂P) := by
  let mu : Fin T → Fin K → ℂ := fun t k ↦ ∫ ω, x t k ω ∂P
  let gamma : Fin T → Fin K → ℝ := fun t k ↦ ∫ ω, ‖x t k ω - mu t k‖ ^ 2 ∂P
  have h_term (m : Fin M) (t : Fin T) :
      ∫ ω, ‖y t m - STilde.mulVec (fun k ↦ x t k ω) m‖ ^ 2 ∂P =
        ‖y t m - STilde.mulVec (mu t) m‖ ^ 2 + ∑ k : Fin K, ‖STilde m k‖ ^ 2 * gamma t k := by
    let E : Ω → ℂ := fun ω ↦ ∑ k : Fin K, STilde m k * x t k ω
    have hE_mem : MemLp E 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ (hx t k).const_mul (STilde m k)
    have hE_mean : ∫ ω, E ω ∂P = STilde.mulVec (mu t) m := by
      simp only [E, Matrix.mulVec, dotProduct, mu]
      rw [integral_finsetSum Finset.univ fun k _ ↦
        ((hx t k).integrable (by norm_num)).const_mul (STilde m k)]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    have h_int_eq : (∫ ω, ‖y t m - STilde.mulVec (fun k ↦ x t k ω) m‖ ^ 2 ∂P) =
        ∫ ω, ‖y t m - E ω‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by simp [E, Matrix.mulVec, dotProduct])
    have hvar : ∫ ω, ‖E ω - (STilde *ᵥ mu t) m‖ ^ 2 ∂P =
        ∑ k : Fin K, ‖STilde m k‖ ^ 2 * gamma t k := by
      rw [← hE_mean]
      simpa only [E, mu, gamma] using
        integral_norm_sum_mul_sub_sq P (fun k ↦ STilde m k) (x t) (hInd t) (hx t)
    rw [h_int_eq, integral_norm_sub_sq_eq P (y t m) E hE_mem, hE_mean, hvar]
  simp_rw [h_term]
  exact noiseVar_posterior_decomposition hM y STilde hSTilde mu gamma

/-! ### EM Joint Log-Likelihood, Noise-Variance Optimality, and Counterexamples -/

/-- Gaussian-smoothed spike-and-slab prior density
`(1 - lam) * \mathcal{CN}(x; 0, eps) + (lam / L) * \sum_l \mathcal{CN}(x; a_l, eps)`. -/
noncomputable def smoothedSpikeSlabPdf {L : ℕ} (a : Fin L → ℂ) (lam eps : ℝ) (x : ℂ) : ℝ :=
  (1 - lam) * complexGaussianPdf x 0 eps +
    (lam / (L : ℝ)) * ∑ l : Fin L, complexGaussianPdf x (a l) eps

/-- Definitional equation for `smoothedSpikeSlabPdf`. -/
theorem smoothedSpikeSlabPdf_def {L : ℕ} (a : Fin L → ℂ) (lam eps : ℝ) :
    smoothedSpikeSlabPdf a lam eps = fun x ↦
      (1 - lam) * complexGaussianPdf x 0 eps +
        (lam / (L : ℝ)) * ∑ l : Fin L, complexGaussianPdf x (a l) eps := rfl

/-- Evaluation of `smoothedSpikeSlabPdf` at symbol `x`. -/
@[simp, grind =] theorem smoothedSpikeSlabPdf_apply {L : ℕ} (a : Fin L → ℂ) (lam eps : ℝ)
    (x : ℂ) : smoothedSpikeSlabPdf a lam eps x =
      (1 - lam) * complexGaussianPdf x 0 eps +
        (lam / (L : ℝ)) * ∑ l : Fin L, complexGaussianPdf x (a l) eps := rfl

/-- Strict positivity of `smoothedSpikeSlabPdf` whenever `0 < L`, `0 < eps`, and
`lam \in [0, 1]`. -/
theorem smoothedSpikeSlabPdf_pos {L : ℕ} (a : Fin L → ℂ) {lam eps : ℝ} (hL : 0 < L)
    (heps : 0 < eps) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (x : ℂ) :
    0 < smoothedSpikeSlabPdf a lam eps x := by
  rw [smoothedSpikeSlabPdf_apply]
  have h0 : 0 < complexGaussianPdf x 0 eps := complexGaussianPdf_pos x 0 heps
  have hsum : 0 < ∑ l : Fin L, complexGaussianPdf x (a l) eps :=
    Finset.sum_pos (fun l _ ↦ complexGaussianPdf_pos x (a l) heps)
      ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
  · simp [h0]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hlam.2) h0.le)
      (mul_pos (div_pos hlam_pos (Nat.cast_pos.mpr hL)) hsum)

/-- Repaired joint log-likelihood `\ln (\prod_{m,t} \mathcal{CN}(y_{t,m}; (\widetilde{S} x_t)_m,
\sigma^2) \cdot \prod_{k,t} p_\epsilon(x_{t,k}))` of the smoothed spike-and-slab MMV model. -/
noncomputable def emJointLogLikelihood {L M K T : ℕ} (a : Fin L → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (x : Fin T → Fin K → ℂ)
    (lam sigmaSq eps : ℝ) : ℝ :=
  Real.log
    ((∏ m : Fin M, ∏ t : Fin T, complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq) *
      (∏ k : Fin K, ∏ t : Fin T, smoothedSpikeSlabPdf a lam eps (x t k)))

/-- Definitional equation for `emJointLogLikelihood`. -/
theorem emJointLogLikelihood_def {L M K T : ℕ} (a : Fin L → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (x : Fin T → Fin K → ℂ)
    (lam sigmaSq eps : ℝ) :
    emJointLogLikelihood a STilde y x lam sigmaSq eps =
      Real.log
        ((∏ m : Fin M, ∏ t : Fin T, complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq) *
          (∏ k : Fin K, ∏ t : Fin T, smoothedSpikeSlabPdf a lam eps (x t k))) := rfl

/-- Evaluation of `emJointLogLikelihood`. -/
@[simp, grind =] theorem emJointLogLikelihood_apply {L M K T : ℕ} (a : Fin L → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (x : Fin T → Fin K → ℂ)
    (lam sigmaSq eps : ℝ) :
    emJointLogLikelihood a STilde y x lam sigmaSq eps =
      Real.log
        ((∏ m : Fin M, ∏ t : Fin T, complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq) *
          (∏ k : Fin K, ∏ t : Fin T, smoothedSpikeSlabPdf a lam eps (x t k))) := rfl

/-- Unadjusted sum-of-products expression `\prod_{m,t} \mathcal{CN}(y_{t,m};
(\widetilde{S} x_t)_m, \sigma^2) + \prod_{k,t} p_\epsilon(x_{t,k})`. -/
noncomputable def emJointLogLikelihoodRaw {L M K T : ℕ} (a : Fin L → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (x : Fin T → Fin K → ℂ)
    (lam sigmaSq eps : ℝ) : ℝ :=
  (∏ m : Fin M, ∏ t : Fin T, complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq) +
    (∏ k : Fin K, ∏ t : Fin T, smoothedSpikeSlabPdf a lam eps (x t k))

/-- Definitional equation for `emJointLogLikelihoodRaw`. -/
theorem emJointLogLikelihoodRaw_def {L M K T : ℕ} (a : Fin L → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (x : Fin T → Fin K → ℂ)
    (lam sigmaSq eps : ℝ) :
    emJointLogLikelihoodRaw a STilde y x lam sigmaSq eps =
      (∏ m : Fin M, ∏ t : Fin T, complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq) +
        (∏ k : Fin K, ∏ t : Fin T, smoothedSpikeSlabPdf a lam eps (x t k)) := rfl

/-- Evaluation of `emJointLogLikelihoodRaw`. -/
@[simp, grind =] theorem emJointLogLikelihoodRaw_apply {L M K T : ℕ} (a : Fin L → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (x : Fin T → Fin K → ℂ)
    (lam sigmaSq eps : ℝ) :
    emJointLogLikelihoodRaw a STilde y x lam sigmaSq eps =
      (∏ m : Fin M, ∏ t : Fin T, complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq) +
        (∏ k : Fin K, ∏ t : Fin T, smoothedSpikeSlabPdf a lam eps (x t k)) := rfl

/-- Exact log-factorization of `emJointLogLikelihood` into the sum of observation log-densities
and smoothed spike-and-slab prior log-densities. -/
theorem emJointLogLikelihood_eq_sum_log {L M K T : ℕ} (a : Fin L → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (x : Fin T → Fin K → ℂ)
    {lam sigmaSq eps : ℝ} (hL : 0 < L) (hsig : 0 < sigmaSq) (heps : 0 < eps)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    emJointLogLikelihood a STilde y x lam sigmaSq eps =
      (∑ m : Fin M, ∑ t : Fin T,
        Real.log (complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq)) +
      (∑ k : Fin K, ∑ t : Fin T, Real.log (smoothedSpikeSlabPdf a lam eps (x t k))) := by
  have hg : ∀ m t, 0 < complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq :=
    fun m t ↦ complexGaussianPdf_pos _ _ hsig
  have hp : ∀ k t, 0 < smoothedSpikeSlabPdf a lam eps (x t k) :=
    fun k t ↦ smoothedSpikeSlabPdf_pos a hL heps hlam (x t k)
  have hg_ne : (∏ m : Fin M, ∏ t : Fin T,
      complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hg m t).ne'
  have hp_ne : (∏ k : Fin K, ∏ t : Fin T, smoothedSpikeSlabPdf a lam eps (x t k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hp k t).ne'
  rw [emJointLogLikelihood_apply, Real.log_mul hg_ne hp_ne,
    Real.log_prod fun m _ ↦ Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hg m t).ne',
    Real.log_prod fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hp k t).ne']
  congr 1
  · exact Finset.sum_congr rfl fun m _ ↦ Real.log_prod fun t _ ↦ (hg m t).ne'
  · exact Finset.sum_congr rfl fun k _ ↦ Real.log_prod fun t _ ↦ (hp k t).ne'

/-- Universal strict inequality `emJointLogLikelihood < emJointLogLikelihoodRaw` across all
positive constellation sizes, noise variances, smoothing variances, and sparsity ratios in
`[0, 1]`. -/
theorem emJointLogLikelihood_lt_raw {L M K T : ℕ} (a : Fin L → ℂ)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (x : Fin T → Fin K → ℂ)
    {lam sigmaSq eps : ℝ} (hL : 0 < L) (hsig : 0 < sigmaSq) (heps : 0 < eps)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    emJointLogLikelihood a STilde y x lam sigmaSq eps <
      emJointLogLikelihoodRaw a STilde y x lam sigmaSq eps := by
  set A : ℝ := ∏ m : Fin M, ∏ t : Fin T,
    complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq
  set B : ℝ := ∏ k : Fin K, ∏ t : Fin T, smoothedSpikeSlabPdf a lam eps (x t k)
  have hA : 0 < A := Finset.prod_pos fun m _ ↦
    Finset.prod_pos fun t _ ↦ complexGaussianPdf_pos _ _ hsig
  have hB : 0 < B := Finset.prod_pos fun k _ ↦
    Finset.prod_pos fun t _ ↦ smoothedSpikeSlabPdf_pos a hL heps hlam (x t k)
  rw [emJointLogLikelihood_apply, emJointLogLikelihoodRaw_apply]
  change Real.log (A * B) < A + B
  rw [Real.log_mul hA.ne' hB.ne']
  linarith [Real.log_le_sub_one_of_pos hA, Real.log_le_sub_one_of_pos hB]

/-- Concrete non-degenerate compressed-sensing counterexample (`0 < M < K`, `M = 2, K = 4, T = 2`)
on `qpskConstellation` and `partialDftMatrix` refuting equality between `emJointLogLikelihood` and
`emJointLogLikelihoodRaw`. -/
theorem emJointLogLikelihood_ne_raw_qpsk_partialDft :
    let STilde : Matrix (Fin 2) (Fin 4) ℂ := partialDftMatrix (Fin.castLEEmb (by decide : 2 ≤ 4))
    emJointLogLikelihood (T := 2) qpskConstellation.symbols STilde 0 0 (1 / 5) 1 1 ≠
      emJointLogLikelihoodRaw (T := 2) qpskConstellation.symbols STilde 0 0 (1 / 5) 1 1 :=
  (emJointLogLikelihood_lt_raw (T := 2) qpskConstellation.symbols _ 0 0
    (by decide) zero_lt_one zero_lt_one ⟨by norm_num, by norm_num⟩).ne

/-- Repaired EM auxiliary objective for `sigmaSq` with negative residual quadratic sign. -/
noncomputable def emNoiseAuxObj (M T : ℕ) (S sigmaSq : ℝ) : ℝ :=
  -((M * T : ℕ) : ℝ) * Real.log sigmaSq - S / sigmaSq

/-- Definitional equation for `emNoiseAuxObj`. -/
theorem emNoiseAuxObj_def (M T : ℕ) (S : ℝ) :
    emNoiseAuxObj M T S = fun sigmaSq ↦ -((M * T : ℕ) : ℝ) * Real.log sigmaSq - S / sigmaSq := rfl

@[simp, grind =] theorem emNoiseAuxObj_apply (M T : ℕ) (S sigmaSq : ℝ) :
    emNoiseAuxObj M T S sigmaSq = -((M * T : ℕ) : ℝ) * Real.log sigmaSq - S / sigmaSq := rfl

/-- Exact bridge from the observation log-likelihood term to `emNoiseAuxObj`: up to the constant
`-(M * T) * log π`, the sum of complex Gaussian log-densities equals `emNoiseAuxObj` evaluated at
the total squared residual. -/
theorem sum_log_complexGaussianPdf_eq_emNoiseAuxObj {M K T : ℕ}
    (STilde : Matrix (Fin M) (Fin K) ℂ) (y : Fin T → Fin M → ℂ) (x : Fin T → Fin K → ℂ)
    {sigmaSq : ℝ} (hsig : 0 < sigmaSq) :
    (∑ m : Fin M, ∑ t : Fin T,
      Real.log (complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq)) =
      -((M * T : ℕ) : ℝ) * Real.log Real.pi +
        emNoiseAuxObj M T
          (∑ m : Fin M, ∑ t : Fin T, ‖y t m - STilde.mulVec (x t) m‖ ^ 2) sigmaSq := by
  have hterm (m : Fin M) (t : Fin T) :
      Real.log (complexGaussianPdf (y t m) (STilde.mulVec (x t) m) sigmaSq) =
        -Real.log Real.pi - Real.log sigmaSq -
          ‖y t m - STilde.mulVec (x t) m‖ ^ 2 / sigmaSq := by
    rw [complexGaussianPdf_def, one_div, Real.log_mul
      (inv_ne_zero (mul_ne_zero Real.pi_ne_zero hsig.ne')) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_mul Real.pi_ne_zero hsig.ne', Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div, emNoiseAuxObj_apply, Nat.cast_mul]
  ring

/-- Derivative of the repaired EM noise-variance auxiliary objective on `sigmaSq ≠ 0`. -/
theorem hasDerivAt_emNoiseAuxObj (M T : ℕ) (S : ℝ) {sigmaSq : ℝ} (hsigma : sigmaSq ≠ 0) :
    HasDerivAt (emNoiseAuxObj M T S)
      (-((M * T : ℕ) : ℝ) / sigmaSq + S / sigmaSq ^ 2) sigmaSq := by
  have hfun : emNoiseAuxObj M T S =
      (fun x ↦ -((M * T : ℕ) : ℝ) * Real.log x) - (fun x ↦ S * x⁻¹) :=
    funext fun x ↦ by simp only [emNoiseAuxObj, div_eq_mul_inv]; rfl
  rw [hfun]
  exact (((Real.hasDerivAt_log hsigma).const_mul (-((M * T : ℕ) : ℝ))).sub
    ((hasDerivAt_inv hsigma).const_mul S)).congr_deriv (by ring)

/-- Characterization of the unique critical point `sigmaSq = S / (M * T)` on `(0, ∞)`. -/
theorem deriv_emNoiseAuxObj_eq_zero_iff {M T : ℕ} (hM : 0 < M) (hT : 0 < T) (S : ℝ)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    deriv (emNoiseAuxObj M T S) sigmaSq = 0 ↔ sigmaSq = S / ((M * T : ℕ) : ℝ) := by
  rw [(hasDerivAt_emNoiseAuxObj M T S hsigma.ne').deriv, neg_div]
  have hMT : (0 : ℝ) < ((M * T : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hT)
  constructor
  · intro h
    have h1 : S / sigmaSq ^ 2 = ((M * T : ℕ) : ℝ) / sigmaSq := by linarith
    have h2 : S = ((M * T : ℕ) : ℝ) * sigmaSq := by
      calc S = (S / sigmaSq ^ 2) * sigmaSq ^ 2 := by field_simp [hsigma.ne']
        _ = (((M * T : ℕ) : ℝ) / sigmaSq) * sigmaSq ^ 2 := by rw [h1]
        _ = ((M * T : ℕ) : ℝ) * sigmaSq := by field_simp [hsigma.ne']
    rw [h2, mul_div_cancel_left₀ _ hMT.ne']
  · intro h; rw [h]; field_simp [hMT.ne', hsigma.ne']; ring

/-- Global maximality of `sigmaSq = S / (M * T)` for `emNoiseAuxObj` over `(0, ∞)`. -/
theorem emNoiseAuxObj_le_max {M T : ℕ} (hM : 0 < M) (hT : 0 < T) {S : ℝ} (hS : 0 < S)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    emNoiseAuxObj M T S sigmaSq ≤ emNoiseAuxObj M T S (S / ((M * T : ℕ) : ℝ)) := by
  set N : ℝ := ((M * T : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hM hT)
  set sigmaStar : ℝ := S / N
  have hstar : 0 < sigmaStar := div_pos hS hN
  have hlog : Real.log (sigmaStar / sigmaSq) ≤ sigmaStar / sigmaSq - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hstar hsigma)
  rw [Real.log_div hstar.ne' hsigma.ne'] at hlog
  have hS_eq : S = N * sigmaStar := (mul_div_cancel₀ S hN.ne').symm
  simp only [emNoiseAuxObj_apply]
  rw [hS_eq]
  have h_diff : (-N * Real.log sigmaStar - N * sigmaStar / sigmaStar) -
      (-N * Real.log sigmaSq - N * sigmaStar / sigmaSq) =
      N * ((sigmaStar / sigmaSq - 1) - (Real.log sigmaStar - Real.log sigmaSq)) := by
    field_simp [hstar.ne', hsigma.ne']; ring
  linarith [mul_nonneg hN.le (sub_nonneg.mpr hlog)]

/-- Unadjusted EM noise-variance auxiliary expression with a `+` sign before `S / sigmaSq`. -/
noncomputable def emNoiseAuxObjRaw (M T : ℕ) (S sigmaSq : ℝ) : ℝ :=
  -((M * T : ℕ) : ℝ) * Real.log sigmaSq + S / sigmaSq

/-- Definitional equation for `emNoiseAuxObjRaw`. -/
theorem emNoiseAuxObjRaw_def (M T : ℕ) (S : ℝ) :
    emNoiseAuxObjRaw M T S =
      fun sigmaSq ↦ -((M * T : ℕ) : ℝ) * Real.log sigmaSq + S / sigmaSq := rfl

@[simp, grind =] theorem emNoiseAuxObjRaw_apply (M T : ℕ) (S sigmaSq : ℝ) :
    emNoiseAuxObjRaw M T S sigmaSq = -((M * T : ℕ) : ℝ) * Real.log sigmaSq + S / sigmaSq := rfl

/-- Derivative of `emNoiseAuxObjRaw` on `sigmaSq ≠ 0`. -/
theorem hasDerivAt_emNoiseAuxObjRaw (M T : ℕ) (S : ℝ) {sigmaSq : ℝ} (hsigma : sigmaSq ≠ 0) :
    HasDerivAt (emNoiseAuxObjRaw M T S)
      (-((M * T : ℕ) : ℝ) / sigmaSq - S / sigmaSq ^ 2) sigmaSq := by
  have hfun : emNoiseAuxObjRaw M T S =
      (fun x ↦ -((M * T : ℕ) : ℝ) * Real.log x) + (fun x ↦ S * x⁻¹) :=
    funext fun x ↦ by simp only [emNoiseAuxObjRaw, div_eq_mul_inv]; rfl
  rw [hfun]
  exact (((Real.hasDerivAt_log hsigma).const_mul (-((M * T : ℕ) : ℝ))).add
    ((hasDerivAt_inv hsigma).const_mul S)).congr_deriv (by ring)

/-- Strict negativity of the derivative of `emNoiseAuxObjRaw` everywhere on `(0, ∞)`. -/
theorem deriv_emNoiseAuxObjRaw_neg {M T : ℕ} (hM : 0 < M) (hT : 0 < T) {S : ℝ} (hS : 0 ≤ S)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    deriv (emNoiseAuxObjRaw M T S) sigmaSq < 0 := by
  rw [(hasDerivAt_emNoiseAuxObjRaw M T S hsigma.ne').deriv, neg_div]
  have hMT : (0 : ℝ) < ((M * T : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hT)
  linarith [div_pos hMT hsigma, div_nonneg hS (sq_nonneg sigmaSq)]

/-- Disproof of optimality of `S / (M * T)` for `emNoiseAuxObjRaw`: halving increases it. -/
theorem emNoiseAuxObjRaw_not_max {M T : ℕ} (hM : 0 < M) (hT : 0 < T) {S : ℝ} (hS : 0 < S) :
    emNoiseAuxObjRaw M T S (S / ((M * T : ℕ) : ℝ)) <
      emNoiseAuxObjRaw M T S (S / (2 * ((M * T : ℕ) : ℝ))) := by
  set N : ℝ := ((M * T : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hM hT)
  simp only [emNoiseAuxObjRaw_apply, show S / (2 * N) = (S / N) / 2 by ring,
    Real.log_div (div_pos hS hN).ne' two_ne_zero]
  rw [show S / (S / N) = N by field_simp [hS.ne', hN.ne'],
    show S / ((S / N) / 2) = 2 * N by field_simp [hS.ne', hN.ne']]
  linarith [mul_pos hN (Real.log_pos one_lt_two)]

/-- Concrete counterexample for `emNoiseAuxObjRaw` at `M = 70`, `T = 10`, `S = 700`. -/
theorem emNoiseAuxObjRaw_not_max_witness :
    emNoiseAuxObjRaw 70 10 700 (700 / ((70 * 10 : ℕ) : ℝ)) <
      emNoiseAuxObjRaw 70 10 700 (700 / (2 * ((70 * 10 : ℕ) : ℝ))) :=
  emNoiseAuxObjRaw_not_max (by norm_num) (by norm_num) (by norm_num)

/-! ### EM Sparsity Ratio Derivation and Global Optimality -/

/-- Bernoulli cross-entropy auxiliary objective maximized in the EM sparsity ratio step. -/
noncomputable def emSparsityAuxObj (piBar lam : ℝ) : ℝ :=
  (1 - piBar) * Real.log (1 - lam) + piBar * Real.log lam

/-- Definitional equation for `emSparsityAuxObj`. -/
theorem emSparsityAuxObj_def (piBar : ℝ) :
    emSparsityAuxObj piBar = fun lam ↦ (1 - piBar) * Real.log (1 - lam) + piBar * Real.log lam :=
  rfl

@[simp, grind =] theorem emSparsityAuxObj_apply (piBar lam : ℝ) :
    emSparsityAuxObj piBar lam = (1 - piBar) * Real.log (1 - lam) + piBar * Real.log lam := rfl

/-- Averaging per-slot sparsity objectives over `T > 0` slots reduces to `emSslSparsityUpdate`. -/
theorem sum_emSparsityAuxObj_eq {K T : ℕ} (hT : 0 < T) (pi : Fin K → Fin T → ℝ)
    (k : Fin K) (lam : ℝ) :
    (1 / (T : ℝ)) * ∑ t : Fin T, emSparsityAuxObj (pi k t) lam =
      emSparsityAuxObj (emSslSparsityUpdate pi k) lam := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simp only [emSparsityAuxObj_apply, emSslSparsityUpdate_apply, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hT_ne]

/-- Derivative of the EM sparsity auxiliary objective for `lam ≠ 0` and `lam ≠ 1`. -/
theorem hasDerivAt_emSparsityAuxObj (piBar : ℝ) {lam : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    HasDerivAt (emSparsityAuxObj piBar) (-(1 - piBar) / (1 - lam) + piBar / lam) lam := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) lam := by
    simpa using (hasDerivAt_id lam).const_sub (1 : ℝ)
  convert (((Real.hasDerivAt_log (sub_ne_zero.mpr h1.symm)).comp lam hsub).const_mul
    (1 - piBar)).add ((Real.hasDerivAt_log h0).const_mul piBar) using 1
  · ext x; simp [emSparsityAuxObj]
  · ring

/-- Characterization of the unique critical point `lam = piBar` on `(0, 1)`. -/
theorem deriv_emSparsityAuxObj_eq_zero_iff (piBar : ℝ) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (emSparsityAuxObj piBar) lam = 0 ↔ lam = piBar := by
  have h0 : lam ≠ 0 := hlam.1.ne'
  have h1 : lam ≠ 1 := hlam.2.ne
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [(hasDerivAt_emSparsityAuxObj piBar h0 h1).deriv, neg_div]
  constructor
  · intro h
    have heq : piBar / lam = (1 - piBar) / (1 - lam) := by linarith
    have hmul : piBar * (1 - lam) = (1 - piBar) * lam := by
      calc piBar * (1 - lam) = (piBar / lam) * lam * (1 - lam) := by field_simp [h0]
        _ = ((1 - piBar) / (1 - lam)) * lam * (1 - lam) := by rw [heq]
        _ = (1 - piBar) * lam := by field_simp [h1m]
    linarith
  · intro h; subst h; field_simp [h0, h1m]; ring

/-- Global maximality of `lam = piBar` for `emSparsityAuxObj` on `(0, 1)` for `piBar ∈ [0, 1]`. -/
theorem emSparsityAuxObj_le_max {piBar : ℝ} (hpi : piBar ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    emSparsityAuxObj piBar lam ≤ emSparsityAuxObj piBar piBar := by
  have h0 : 0 < lam := hlam.1
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam.2
  rcases eq_or_lt_of_le hpi.1 with rfl | hpi0
  · simp only [emSparsityAuxObj_apply, sub_zero, one_mul, Real.log_one, zero_mul, add_zero]
    exact Real.log_nonpos h1.le (by linarith)
  rcases eq_or_lt_of_le hpi.2 with rfl | hpi1
  · simp only [emSparsityAuxObj_apply, sub_self, zero_mul, one_mul, Real.log_one, zero_add]
    exact Real.log_nonpos h0.le hlam.2.le
  have h1p : 0 < 1 - piBar := sub_pos.mpr hpi1
  have hlog1 : 1 - (1 - lam) / (1 - piBar) ≤ Real.log (1 - piBar) - Real.log (1 - lam) := by
    have h := Real.log_le_sub_one_of_pos (div_pos h1 h1p)
    rw [Real.log_div h1.ne' h1p.ne'] at h; linarith
  have hlog2 : 1 - lam / piBar ≤ Real.log piBar - Real.log lam := by
    have h := Real.log_le_sub_one_of_pos (div_pos h0 hpi0)
    rw [Real.log_div h0.ne' hpi0.ne'] at h; linarith
  have hm1 : lam - piBar ≤ (1 - piBar) * (Real.log (1 - piBar) - Real.log (1 - lam)) := by
    rw [← show (1 - piBar) * (1 - (1 - lam) / (1 - piBar)) = lam - piBar by
      field_simp [h1p.ne']; ring]
    exact mul_le_mul_of_nonneg_left hlog1 h1p.le
  have hm2 : piBar - lam ≤ piBar * (Real.log piBar - Real.log lam) := by
    rw [← show piBar * (1 - lam / piBar) = piBar - lam by field_simp [hpi0.ne']]
    exact mul_le_mul_of_nonneg_left hlog2 hpi0.le
  simp only [emSparsityAuxObj_apply]
  linarith

/-- Gaussian-mixture score `d(x)` arising from differentiating the log-prior smoothed by
circularly symmetric complex Gaussian kernels `complexGaussianPdf` of variance `eps`. -/
noncomputable def gaussianMixtureScore {L : ℕ} (a : Fin L → ℂ) (lam eps : ℝ) (x : ℂ) : ℝ :=
  (-complexGaussianPdf x 0 eps +
    (1 / (L : ℝ)) * ∑ l : Fin L, complexGaussianPdf x (a l) eps) /
  smoothedSpikeSlabPdf a lam eps x

/-- Definitional equation for `gaussianMixtureScore`. -/
theorem gaussianMixtureScore_def {L : ℕ} (a : Fin L → ℂ) (lam eps : ℝ) :
    gaussianMixtureScore a lam eps = fun x ↦
      (-complexGaussianPdf x 0 eps +
        (1 / (L : ℝ)) * ∑ l : Fin L, complexGaussianPdf x (a l) eps) /
      smoothedSpikeSlabPdf a lam eps x := rfl

/-- Evaluation of `gaussianMixtureScore` in terms of `complexGaussianPdf` and
`smoothedSpikeSlabPdf`. -/
@[simp, grind =] theorem gaussianMixtureScore_apply {L : ℕ} (a : Fin L → ℂ)
    (lam eps : ℝ) (x : ℂ) : gaussianMixtureScore a lam eps x =
      (-complexGaussianPdf x 0 eps +
        (1 / (L : ℝ)) * ∑ l : Fin L, complexGaussianPdf x (a l) eps) /
      smoothedSpikeSlabPdf a lam eps x := rfl

/-- Exact score identity: differentiating `log (smoothedSpikeSlabPdf a lam eps x)` with respect to
the sparsity ratio `lam` yields `gaussianMixtureScore a lam eps x`. -/
theorem hasDerivAt_log_smoothedSpikeSlabPdf {L : ℕ} (a : Fin L → ℂ) {lam eps : ℝ}
    (hL : 0 < L) (heps : 0 < eps) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (x : ℂ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (smoothedSpikeSlabPdf a t eps x))
      (gaussianMixtureScore a lam eps x) lam := by
  have hpdf_pos : 0 < smoothedSpikeSlabPdf a lam eps x :=
    smoothedSpikeSlabPdf_pos a hL heps hlam x
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * complexGaussianPdf x 0 eps)
      (-complexGaussianPdf x 0 eps) lam := by
    simpa using ((hasDerivAt_id lam).const_sub (1 : ℝ)).mul_const (complexGaussianPdf x 0 eps)
  have h2 : HasDerivAt
      (fun t : ℝ ↦ (t / (L : ℝ)) * ∑ l : Fin L, complexGaussianPdf x (a l) eps)
      ((1 / (L : ℝ)) * ∑ l : Fin L, complexGaussianPdf x (a l) eps) lam := by
    simpa using ((hasDerivAt_id lam).div_const (L : ℝ)).mul_const
      (∑ l : Fin L, complexGaussianPdf x (a l) eps)
  have hpdf : HasDerivAt (fun t : ℝ ↦ smoothedSpikeSlabPdf a t eps x)
      (-complexGaussianPdf x 0 eps +
        (1 / (L : ℝ)) * ∑ l : Fin L, complexGaussianPdf x (a l) eps) lam := by
    convert h1.add h2 using 1
    ext t; simp [smoothedSpikeSlabPdf_apply]
  simpa only [gaussianMixtureScore_apply] using hpdf.log hpdf_pos.ne'

private lemma gaussianMixtureScore_eq_exp {L : ℕ} (a : Fin L → ℂ) (lam eps : ℝ) (x : ℂ) :
    gaussianMixtureScore a lam eps x =
      (-((Real.pi * eps)⁻¹ * Real.exp (-‖x‖ ^ 2 / eps)) +
        (1 / (L : ℝ)) * ∑ l : Fin L, (Real.pi * eps)⁻¹ * Real.exp (-‖x - a l‖ ^ 2 / eps)) /
      ((1 - lam) * ((Real.pi * eps)⁻¹ * Real.exp (-‖x‖ ^ 2 / eps)) +
        (lam / (L : ℝ)) * ∑ l : Fin L, (Real.pi * eps)⁻¹ * Real.exp (-‖x - a l‖ ^ 2 / eps)) := by
  simp only [gaussianMixtureScore_apply, smoothedSpikeSlabPdf_apply, complexGaussianPdf_def,
    sub_zero, one_div]

private lemma tendsto_exp_neg_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun eps : ℝ ↦ Real.exp (-c / eps)) (𝓝[>] 0) (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  change Tendsto (fun eps : ℝ ↦ -c / eps) (𝓝[>] 0) atBot
  rw [show (fun eps : ℝ ↦ -c / eps) = fun eps ↦ -(c * eps⁻¹) from funext fun eps ↦ by ring]
  exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero)

private lemma score_factor_cancel {c lam A B : ℝ} (hc : c ≠ 0) (L : ℝ) :
    (-(c * A) + (1 / L) * (c * B)) / ((1 - lam) * (c * A) + (lam / L) * (c * B)) =
      (-A + (1 / L) * B) / ((1 - lam) * A + lam * ((1 / L) * B)) := by
  have h1 : -(c * A) + (1 / L) * (c * B) = c * (-A + (1 / L) * B) := by ring
  have h2 : (1 - lam) * (c * A) + (lam / L) * (c * B) =
      c * ((1 - lam) * A + lam * ((1 / L) * B)) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hc]

/-- Limit of `gaussianMixtureScore` at `0` as `eps → 0⁺` for nonzero constellation `a` and
`lam ≠ 1`. -/
theorem tendsto_gaussianMixtureScore_zero {L : ℕ} (a : Fin L → ℂ) (lam : ℝ)
    (ha : ∀ l, a l ≠ 0) (hlam : lam ≠ 1) :
    Tendsto (fun eps ↦ gaussianMixtureScore a lam eps 0) (𝓝[>] 0) (𝓝 (-(1 - lam)⁻¹)) := by
  let S : ℝ → ℝ := fun eps ↦ (1 / (L : ℝ)) * ∑ l : Fin L, Real.exp (-‖a l‖ ^ 2 / eps)
  have hS : Tendsto S (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun eps ↦ ∑ l : Fin L, Real.exp (-‖a l‖ ^ 2 / eps)) (𝓝[>] 0)
        (𝓝 (∑ _l : Fin L, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun l _ ↦
        tendsto_exp_neg_div_nhdsGT_zero (sq_pos_of_pos (norm_pos_iff.mpr (ha l)))
    simpa [S] using hsum.const_mul (1 / (L : ℝ))
  have hden_ne : (1 - lam) + lam * (0 : ℝ) ≠ 0 := by simpa using sub_ne_zero.mpr hlam.symm
  have hlim : Tendsto (fun eps ↦ (-1 + S eps) / ((1 - lam) + lam * S eps)) (𝓝[>] 0)
      (𝓝 (-(1 - lam)⁻¹)) := by
    convert (tendsto_const_nhds.add hS).div (tendsto_const_nhds.add (hS.const_mul lam)) hden_ne
      using 1
    congr 1
    field_simp [sub_ne_zero.mpr hlam.symm]
    ring
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  have hpi : (Real.pi * eps)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero Real.pi_ne_zero heps.ne')
  have h2 : (-1 + 1 / (L : ℝ) * ∑ l : Fin L, Real.exp (-‖a l‖ ^ 2 / eps)) /
      ((1 - lam) + lam * (1 / (L : ℝ) * ∑ l : Fin L, Real.exp (-‖a l‖ ^ 2 / eps))) =
      (-1 + 1 / (L : ℝ) * ∑ l : Fin L, Real.exp (-‖a l‖ ^ 2 / eps)) /
      ((1 - lam) * 1 + lam * (1 / (L : ℝ) * ∑ l : Fin L, Real.exp (-‖a l‖ ^ 2 / eps))) := by
    rw [mul_one]
  simp only [gaussianMixtureScore_eq_exp, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero, zero_sub, norm_neg, ← Finset.mul_sum, S]
  exact h2.trans (score_factor_cancel hpi (L : ℝ)).symm

/-- Limit of `gaussianMixtureScore` at a constellation symbol `a l₀` as `eps → 0⁺` for injective
nonzero constellation `a` and `lam ≠ 0`. -/
theorem tendsto_gaussianMixtureDerivative_symbol {L : ℕ} (a : Fin L → ℂ) (lam : ℝ)
    (ha_inj : Function.Injective a) (ha_ne : ∀ l, a l ≠ 0) (hlam : lam ≠ 0) (l₀ : Fin L) :
    Tendsto (fun eps ↦ gaussianMixtureScore a lam eps (a l₀)) (𝓝[>] 0) (𝓝 lam⁻¹) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos l₀).ne'
  let E0 : ℝ → ℝ := fun eps ↦ Real.exp (-‖a l₀‖ ^ 2 / eps)
  let EA : ℝ → ℝ := fun eps ↦
    (1 / (L : ℝ)) * (1 + ∑ l ∈ Finset.univ.erase l₀, Real.exp (-‖a l₀ - a l‖ ^ 2 / eps))
  have hE0 : Tendsto E0 (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_div_nhdsGT_zero (sq_pos_of_pos (norm_pos_iff.mpr (ha_ne l₀)))
  have hEA : Tendsto EA (𝓝[>] 0) (𝓝 (1 / (L : ℝ))) := by
    have hsum : Tendsto (fun eps ↦ ∑ l ∈ Finset.univ.erase l₀, Real.exp (-‖a l₀ - a l‖ ^ 2 / eps))
        (𝓝[>] 0) (𝓝 (∑ _l ∈ Finset.univ.erase l₀, (0 : ℝ))) :=
      tendsto_finsetSum _ fun l hl ↦ tendsto_exp_neg_div_nhdsGT_zero (sq_pos_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (ha_inj h).symm)))
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).add hsum
    simp only [Finset.sum_const_zero, add_zero] at h1
    simpa [EA] using h1.const_mul (1 / (L : ℝ))
  have hden_ne : (1 - lam) * (0 : ℝ) + lam * (1 / (L : ℝ)) ≠ 0 := by simp [hlam, hL]
  have hlim : Tendsto (fun eps ↦ (-E0 eps + EA eps) / ((1 - lam) * E0 eps + lam * EA eps))
      (𝓝[>] 0) (𝓝 lam⁻¹) := by
    convert (hE0.neg.add hEA).div ((hE0.const_mul (1 - lam)).add (hEA.const_mul lam)) hden_ne
      using 1
    congr 1
    rw [neg_zero, zero_add, mul_zero, zero_add, one_div, div_mul_cancel_right₀ (inv_ne_zero hL)]
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  have hpi : (Real.pi * eps)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero Real.pi_ne_zero heps.ne')
  simp only [gaussianMixtureScore_eq_exp, E0, EA]
  have hsplit : ∑ l : Fin L, (Real.pi * eps)⁻¹ * Real.exp (-‖a l₀ - a l‖ ^ 2 / eps) =
      (Real.pi * eps)⁻¹ *
        (1 + ∑ l ∈ Finset.univ.erase l₀, Real.exp (-‖a l₀ - a l‖ ^ 2 / eps)) := by
    rw [← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ
      (fun l ↦ Real.exp (-‖a l₀ - a l‖ ^ 2 / eps)) (Finset.mem_univ l₀)]
    simp
  rw [hsplit]
  exact (score_factor_cancel hpi (L : ℝ)).symm

/-- Convergence of the posterior expectation of `gaussianMixtureScore` as `eps → 0⁺` to the
derivative of `emSparsityAuxObj pi_kt`. -/
theorem tendsto_emSparsityScoreExpectation {L : ℕ} (a : Fin L → ℂ) (lam pi_kt : ℝ)
    (q : Fin L → ℝ) (hq : ∑ l : Fin L, q l ≠ 0) (ha_inj : Function.Injective a)
    (ha_ne : ∀ l, a l ≠ 0) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun eps ↦ (1 - pi_kt) * gaussianMixtureScore a lam eps 0 +
        pi_kt * ((∑ l : Fin L, q l * gaussianMixtureScore a lam eps (a l)) /
          ∑ l : Fin L, q l))
      (𝓝[>] 0) (𝓝 (deriv (emSparsityAuxObj pi_kt) lam)) := by
  have h0 : lam ≠ 0 := hlam.1.ne'
  have h1 : lam ≠ 1 := hlam.2.ne
  rw [(hasDerivAt_emSparsityAuxObj pi_kt h0 h1).deriv]
  have ht0 := (tendsto_gaussianMixtureScore_zero a lam ha_ne h1).const_mul (1 - pi_kt)
  have htsum : Tendsto (fun eps ↦ ∑ l : Fin L, q l * gaussianMixtureScore a lam eps (a l))
      (𝓝[>] 0) (𝓝 (∑ l : Fin L, q l * lam⁻¹)) :=
    tendsto_finsetSum Finset.univ fun l _ ↦
      (tendsto_gaussianMixtureDerivative_symbol a lam ha_inj ha_ne h0 l).const_mul (q l)
  have ht1 := (htsum.div_const (∑ l : Fin L, q l)).const_mul pi_kt
  have halg : -(1 - pi_kt) / (1 - lam) + pi_kt / lam = (1 - pi_kt) * -(1 - lam)⁻¹ +
      pi_kt * ((∑ l : Fin L, q l * lam⁻¹) / ∑ l : Fin L, q l) := by
    rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hq]; ring
  rw [halg]
  exact ht0.add ht1

end Papers.arxiv_2011_07928
