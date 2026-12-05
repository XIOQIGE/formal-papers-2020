module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13105.ErrorRepFirstOrder
public import Papers.arxiv_2012_13105.ErrorRepStdSecond
public import Papers.arxiv_2012_13105.ErrorRepGenSecond

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Operator-Norm Error Bounds for Time-Dependent Trotter Splitting Schemes

Formalization of Section 4 ( and )
of Dong An, Di Fang, and Lin Lin, *Time-dependent unbounded Hamiltonian simulation with vector norm
scaling* (`arXiv:2012.13105v1`).

## Main declarations

- **Error preconstants**:
  `alphaStd1`, `betaStd1`, `alphaGen1`, `alphaStd2`, `betaStd2`, `gammaStd2`, `alphaGen2`,
  each with `_def`, `_apply`, `_nonneg`, and `_shift_le` lemmas.
- **Local single-step operator-norm error bounds**:
  `error_trotterstep_std1`, `error_trotterstep_gen1`, `error_trotterstep_std2`,
  `error_trotterstep_gen2`, and the bundled four-part theorem `error_trotterstep`.
- **Global `L`-step operator-norm error bounds**:
  `operator_norm_bound_std1`, `operator_norm_bound_gen1`, `operator_norm_bound_std2`,
  `operator_norm_bound_gen2`, and the bundled four-part theorem `operator_norm_bound`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 4 (`main.tex:497-585`):
  - Preconstants (`main.tex:511-561`): `alphaStd1`, `betaStd1`, `alphaGen1`, `alphaStd2`,
    `betaStd2`, `gammaStd2`, `alphaGen2`.
  -  (`main.tex:502-565`): `error_trotterstep_std1`,
    `error_trotterstep_gen1`, `error_trotterstep_std2`, `error_trotterstep_gen2`,
    `error_trotterstep`.
  -  (`main.tex:575-584`): `operator_norm_bound_std1`,
    `operator_norm_bound_gen1`, `operator_norm_bound_std2`, `operator_norm_bound_gen2`,
    `operator_norm_bound`.

## Formalization Notes

None. Both  and  hold verbatim with
all printed preconstants; for the second-order standard Trotter scheme, `error_trotterstep_std2` is
proved via a symmetric midpoint decomposition around `h / 2` together with the constant-control
specialization of `error_rep_std2_expanded`.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Error Preconstants -/

section Preconstants

private lemma deriv_comp_add_left_eq (f : ℝ → ℝ) (a : ℝ) :
    deriv (fun τ ↦ f (a + τ)) = fun τ ↦ deriv f (a + τ) :=
  funext fun τ ↦ deriv_comp_const_add f a τ

private lemma iteratedDeriv_two_comp_add_left_eq (f : ℝ → ℝ) (a : ℝ) :
    iteratedDeriv 2 (fun τ ↦ f (a + τ)) = fun τ ↦ iteratedDeriv 2 f (a + τ) := by
  ext τ
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_comp_add_left_eq, deriv_comp_const_add,
    iteratedDeriv_succ, iteratedDeriv_one]

variable {B : Type*} [NormedRing B]

/-- Leading `O(h²)` preconstant `α_{s,1}` for first-order standard Trotter (`main.tex:511`). -/
noncomputable def alphaStd1 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * supNormIcc (deriv f₁) T * ‖H₁‖ +
    (1 / 2 : ℝ) * supNormIcc (deriv f₂) T * ‖H₂‖ +
    (1 / 2 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * ‖ad H₁ H₂‖

/-- Function-level unfolding of `alphaStd1`. -/
theorem alphaStd1_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    alphaStd1 f₁ f₂ H₁ H₂ = fun T ↦
      (1 / 2 : ℝ) * supNormIcc (deriv f₁) T * ‖H₁‖ +
        (1 / 2 : ℝ) * supNormIcc (deriv f₂) T * ‖H₂‖ +
        (1 / 2 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * ‖ad H₁ H₂‖ := by rfl

/-- Pointwise evaluation of `alphaStd1`. -/
@[simp, grind =]
theorem alphaStd1_apply (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    alphaStd1 f₁ f₂ H₁ H₂ T =
      (1 / 2 : ℝ) * supNormIcc (deriv f₁) T * ‖H₁‖ +
        (1 / 2 : ℝ) * supNormIcc (deriv f₂) T * ‖H₂‖ +
        (1 / 2 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * ‖ad H₁ H₂‖ := by rfl

/-- Nonnegativity of `alphaStd1`. -/
theorem alphaStd1_nonneg (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    0 ≤ alphaStd1 f₁ f₂ H₁ H₂ T := by
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg f₂ T
  have := supNormIcc_nonneg (deriv f₁) T; have := supNormIcc_nonneg (deriv f₂) T
  rw [alphaStd1_apply]; positivity

/-- Time-shift monotonicity of `alphaStd1` on `[a, a + h] ⊆ [0, T]`. -/
theorem alphaStd1_shift_le {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (H₁ H₂ : B) {a h T : ℝ} (ha : 0 ≤ a) (haT : a + h ≤ T) :
    alphaStd1 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h ≤
      alphaStd1 f₁ f₂ H₁ H₂ T := by
  simp only [alphaStd1_apply, deriv_comp_add_left_eq]
  have := supNormIcc_shift hf₁.continuous.continuousOn ha haT
  have := supNormIcc_shift hf₂.continuous.continuousOn ha haT
  have := supNormIcc_shift (hf₁.continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_shift (hf₂.continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg (fun τ ↦ f₂ (a + τ)) h
  gcongr

/-- Higher-order `O(h³)` preconstant `β_{s,1}` for first-order standard Trotter
(`main.tex:515`). -/
noncomputable def betaStd1 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) : ℝ :=
  (1 / 6 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T * ‖ad H₁ H₂‖

/-- Function-level unfolding of `betaStd1`. -/
theorem betaStd1_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    betaStd1 f₁ f₂ H₁ H₂ = fun T ↦
      (1 / 6 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T * ‖ad H₁ H₂‖ := by rfl

/-- Pointwise evaluation of `betaStd1`. -/
@[simp, grind =]
theorem betaStd1_apply (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    betaStd1 f₁ f₂ H₁ H₂ T =
      (1 / 6 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T * ‖ad H₁ H₂‖ := by rfl

/-- Nonnegativity of `betaStd1`. -/
theorem betaStd1_nonneg (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    0 ≤ betaStd1 f₁ f₂ H₁ H₂ T := by
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg (deriv f₂) T
  rw [betaStd1_apply]; positivity

/-- Time-shift monotonicity of `betaStd1` on `[a, a + h] ⊆ [0, T]`. -/
theorem betaStd1_shift_le {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (H₁ H₂ : B) {a h T : ℝ} (ha : 0 ≤ a) (haT : a + h ≤ T) :
    betaStd1 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h ≤
      betaStd1 f₁ f₂ H₁ H₂ T := by
  simp only [betaStd1_apply, deriv_comp_add_left_eq]
  have := supNormIcc_shift hf₁.continuousOn ha haT
  have := supNormIcc_shift (hf₂.continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg (fun τ ↦ deriv f₂ (a + τ)) h
  gcongr

/-- Preconstant `α_{g,1}` for first-order generalized Trotter (`main.tex:524`). -/
noncomputable def alphaGen1 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * ‖ad H₁ H₂‖

/-- Function-level unfolding of `alphaGen1`. -/
theorem alphaGen1_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    alphaGen1 f₁ f₂ H₁ H₂ = fun T ↦
      (1 / 2 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * ‖ad H₁ H₂‖ := by rfl

/-- Pointwise evaluation of `alphaGen1`. -/
@[simp, grind =]
theorem alphaGen1_apply (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    alphaGen1 f₁ f₂ H₁ H₂ T =
      (1 / 2 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * ‖ad H₁ H₂‖ := by rfl

/-- Nonnegativity of `alphaGen1`. -/
theorem alphaGen1_nonneg (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    0 ≤ alphaGen1 f₁ f₂ H₁ H₂ T := by
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg f₂ T
  rw [alphaGen1_apply]; positivity

/-- Time-shift monotonicity of `alphaGen1` on `[a, a + h] ⊆ [0, T]`. -/
theorem alphaGen1_shift_le {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (H₁ H₂ : B) {a h T : ℝ} (ha : 0 ≤ a) (haT : a + h ≤ T) :
    alphaGen1 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h ≤
      alphaGen1 f₁ f₂ H₁ H₂ T := by
  simp only [alphaGen1_apply]
  have := supNormIcc_shift hf₁.continuousOn ha haT
  have := supNormIcc_shift hf₂.continuousOn ha haT
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg (fun τ ↦ f₂ (a + τ)) h
  gcongr

/-- Leading `O(h³)` preconstant `α_{s,2}` for second-order standard Trotter
(`main.tex:534-536`). -/
noncomputable def alphaStd2 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) : ℝ :=
  (7 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) T * ‖H₁‖ +
    (1 / 12 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc f₂ T * ‖H₁‖ +
    (7 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₂) T * ‖H₂‖ +
    (1 / 6 : ℝ) * (supNormIcc (deriv f₁) T * supNormIcc f₂ T +
      supNormIcc f₁ T * supNormIcc (deriv f₂) T) * ‖ad H₁ H₂‖ +
    (1 / 24 : ℝ) * supNormIcc f₁ T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ +
    (1 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T ^ 2 * ‖ad H₂ (ad H₁ H₂)‖

/-- Function-level unfolding of `alphaStd2`. -/
theorem alphaStd2_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    alphaStd2 f₁ f₂ H₁ H₂ = fun T ↦
      (7 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) T * ‖H₁‖ +
        (1 / 12 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc f₂ T * ‖H₁‖ +
        (7 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₂) T * ‖H₂‖ +
        (1 / 6 : ℝ) * (supNormIcc (deriv f₁) T * supNormIcc f₂ T +
          supNormIcc f₁ T * supNormIcc (deriv f₂) T) * ‖ad H₁ H₂‖ +
        (1 / 24 : ℝ) * supNormIcc f₁ T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T ^ 2 * ‖ad H₂ (ad H₁ H₂)‖ := by rfl

/-- Pointwise evaluation of `alphaStd2`. -/
@[simp, grind =]
theorem alphaStd2_apply (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    alphaStd2 f₁ f₂ H₁ H₂ T =
      (7 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) T * ‖H₁‖ +
        (1 / 12 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc f₂ T * ‖H₁‖ +
        (7 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₂) T * ‖H₂‖ +
        (1 / 6 : ℝ) * (supNormIcc (deriv f₁) T * supNormIcc f₂ T +
          supNormIcc f₁ T * supNormIcc (deriv f₂) T) * ‖ad H₁ H₂‖ +
        (1 / 24 : ℝ) * supNormIcc f₁ T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T ^ 2 * ‖ad H₂ (ad H₁ H₂)‖ := by rfl

/-- Nonnegativity of `alphaStd2`. -/
theorem alphaStd2_nonneg (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    0 ≤ alphaStd2 f₁ f₂ H₁ H₂ T := by
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg f₂ T
  have := supNormIcc_nonneg (deriv f₁) T; have := supNormIcc_nonneg (deriv f₂) T
  have := supNormIcc_nonneg (iteratedDeriv 2 f₁) T
  have := supNormIcc_nonneg (iteratedDeriv 2 f₂) T
  rw [alphaStd2_apply]; positivity

/-- Time-shift monotonicity of `alphaStd2` on `[a, a + h] ⊆ [0, T]`. -/
theorem alphaStd2_shift_le {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (H₁ H₂ : B) {a h T : ℝ} (ha : 0 ≤ a) (haT : a + h ≤ T) :
    alphaStd2 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h ≤
      alphaStd2 f₁ f₂ H₁ H₂ T := by
  simp only [alphaStd2_apply, deriv_comp_add_left_eq, iteratedDeriv_two_comp_add_left_eq]
  have := supNormIcc_shift hf₁.continuous.continuousOn ha haT
  have := supNormIcc_shift hf₂.continuous.continuousOn ha haT
  have := supNormIcc_shift ((hf₁.of_le (by decide)).continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_shift ((hf₂.of_le (by decide)).continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_shift (hf₁.continuous_iteratedDeriv (m := 2) le_rfl).continuousOn ha haT
  have := supNormIcc_shift (hf₂.continuous_iteratedDeriv (m := 2) le_rfl).continuousOn ha haT
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg (deriv f₁) T
  have := supNormIcc_nonneg (fun τ ↦ f₁ (a + τ)) h; have := supNormIcc_nonneg (fun τ ↦ f₂ (a + τ)) h
  have := supNormIcc_nonneg (fun τ ↦ deriv f₂ (a + τ)) h
  gcongr

/-- Intermediate `O(h⁴)` preconstant `β_{s,2}` for second-order standard Trotter
(`main.tex:541-543`). -/
noncomputable def betaStd2 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) : ℝ :=
  (1 / 64 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc (deriv f₂) T * ‖H₁‖ +
    ((1 / 192 : ℝ) * supNormIcc f₁ T * supNormIcc (iteratedDeriv 2 f₂) T +
      (1 / 192 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) T * supNormIcc f₂ T +
      (1 / 48 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc (deriv f₂) T) * ‖ad H₁ H₂‖ +
    (1 / 96 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₁) T * supNormIcc f₂ T *
      ‖ad H₁ (ad H₁ H₂)‖ +
    (1 / 48 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * supNormIcc (deriv f₂) T *
      ‖ad H₂ (ad H₁ H₂)‖

/-- Function-level unfolding of `betaStd2`. -/
theorem betaStd2_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    betaStd2 f₁ f₂ H₁ H₂ = fun T ↦
      (1 / 64 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc (deriv f₂) T * ‖H₁‖ +
        ((1 / 192 : ℝ) * supNormIcc f₁ T * supNormIcc (iteratedDeriv 2 f₂) T +
          (1 / 192 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) T * supNormIcc f₂ T +
          (1 / 48 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc (deriv f₂) T) * ‖ad H₁ H₂‖ +
        (1 / 96 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₁) T * supNormIcc f₂ T *
          ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 48 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * supNormIcc (deriv f₂) T *
          ‖ad H₂ (ad H₁ H₂)‖ := by rfl

/-- Pointwise evaluation of `betaStd2`. -/
@[simp, grind =]
theorem betaStd2_apply (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    betaStd2 f₁ f₂ H₁ H₂ T =
      (1 / 64 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc (deriv f₂) T * ‖H₁‖ +
        ((1 / 192 : ℝ) * supNormIcc f₁ T * supNormIcc (iteratedDeriv 2 f₂) T +
          (1 / 192 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) T * supNormIcc f₂ T +
          (1 / 48 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc (deriv f₂) T) * ‖ad H₁ H₂‖ +
        (1 / 96 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₁) T * supNormIcc f₂ T *
          ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 48 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * supNormIcc (deriv f₂) T *
          ‖ad H₂ (ad H₁ H₂)‖ := by rfl

/-- Nonnegativity of `betaStd2`. -/
theorem betaStd2_nonneg (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    0 ≤ betaStd2 f₁ f₂ H₁ H₂ T := by
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg f₂ T
  have := supNormIcc_nonneg (deriv f₁) T; have := supNormIcc_nonneg (deriv f₂) T
  have := supNormIcc_nonneg (iteratedDeriv 2 f₁) T
  have := supNormIcc_nonneg (iteratedDeriv 2 f₂) T
  rw [betaStd2_apply]; positivity

/-- Time-shift monotonicity of `betaStd2` on `[a, a + h] ⊆ [0, T]`. -/
theorem betaStd2_shift_le {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (H₁ H₂ : B) {a h T : ℝ} (ha : 0 ≤ a) (haT : a + h ≤ T) :
    betaStd2 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h ≤
      betaStd2 f₁ f₂ H₁ H₂ T := by
  simp only [betaStd2_apply, deriv_comp_add_left_eq, iteratedDeriv_two_comp_add_left_eq]
  have := supNormIcc_shift hf₁.continuous.continuousOn ha haT
  have := supNormIcc_shift hf₂.continuous.continuousOn ha haT
  have := supNormIcc_shift ((hf₁.of_le (by decide)).continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_shift ((hf₂.of_le (by decide)).continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_shift (hf₁.continuous_iteratedDeriv (m := 2) le_rfl).continuousOn ha haT
  have := supNormIcc_shift (hf₂.continuous_iteratedDeriv (m := 2) le_rfl).continuousOn ha haT
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg f₂ T
  have := supNormIcc_nonneg (deriv f₁) T; have := supNormIcc_nonneg (iteratedDeriv 2 f₁) T
  have := supNormIcc_nonneg (fun τ ↦ f₂ (a + τ)) h
  have := supNormIcc_nonneg (fun τ ↦ deriv f₁ (a + τ)) h
  have := supNormIcc_nonneg (fun τ ↦ deriv f₂ (a + τ)) h
  have := supNormIcc_nonneg (fun τ ↦ iteratedDeriv 2 f₂ (a + τ)) h
  gcongr

/-- Higher-order `O(h⁵)` preconstant `γ_{s,2}` for second-order standard Trotter
(`main.tex:549`). -/
noncomputable def gammaStd2 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) : ℝ :=
  (1 / 960 : ℝ) * supNormIcc (deriv f₁) T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ +
    (1 / 480 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T ^ 2 * ‖ad H₂ (ad H₁ H₂)‖

/-- Function-level unfolding of `gammaStd2`. -/
theorem gammaStd2_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    gammaStd2 f₁ f₂ H₁ H₂ = fun T ↦
      (1 / 960 : ℝ) * supNormIcc (deriv f₁) T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 480 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T ^ 2 * ‖ad H₂ (ad H₁ H₂)‖ := by rfl

/-- Pointwise evaluation of `gammaStd2`. -/
@[simp, grind =]
theorem gammaStd2_apply (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    gammaStd2 f₁ f₂ H₁ H₂ T =
      (1 / 960 : ℝ) * supNormIcc (deriv f₁) T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 480 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T ^ 2 * ‖ad H₂ (ad H₁ H₂)‖ := by rfl

/-- Nonnegativity of `gammaStd2`. -/
theorem gammaStd2_nonneg (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    0 ≤ gammaStd2 f₁ f₂ H₁ H₂ T := by
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg f₂ T
  have := supNormIcc_nonneg (deriv f₁) T; have := supNormIcc_nonneg (deriv f₂) T
  rw [gammaStd2_apply]; positivity

/-- Time-shift monotonicity of `gammaStd2` on `[a, a + h] ⊆ [0, T]`. -/
theorem gammaStd2_shift_le {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (H₁ H₂ : B) {a h T : ℝ} (ha : 0 ≤ a) (haT : a + h ≤ T) :
    gammaStd2 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h ≤
      gammaStd2 f₁ f₂ H₁ H₂ T := by
  simp only [gammaStd2_apply, deriv_comp_add_left_eq]
  have := supNormIcc_shift hf₁.continuous.continuousOn ha haT
  have := supNormIcc_shift hf₂.continuous.continuousOn ha haT
  have := supNormIcc_shift (hf₁.continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_shift (hf₂.continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg (fun τ ↦ f₂ (a + τ)) h
  have := supNormIcc_nonneg (fun τ ↦ deriv f₁ (a + τ)) h
  have := supNormIcc_nonneg (fun τ ↦ deriv f₂ (a + τ)) h
  gcongr

/-- Preconstant `α_{g,2}` for second-order generalized Trotter (`main.tex:559-560`). -/
noncomputable def alphaGen2 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) : ℝ :=
  ((7 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T +
      (11 / 24 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc f₂ T) * ‖ad H₁ H₂‖ +
    (3 / 8 : ℝ) * supNormIcc f₁ T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ +
    (1 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T ^ 2 * ‖ad H₂ (ad H₂ H₁)‖

/-- Function-level unfolding of `alphaGen2`. -/
theorem alphaGen2_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    alphaGen2 f₁ f₂ H₁ H₂ = fun T ↦
      ((7 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T +
          (11 / 24 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc f₂ T) * ‖ad H₁ H₂‖ +
        (3 / 8 : ℝ) * supNormIcc f₁ T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T ^ 2 * ‖ad H₂ (ad H₂ H₁)‖ := by rfl

/-- Pointwise evaluation of `alphaGen2`. -/
@[simp, grind =]
theorem alphaGen2_apply (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    alphaGen2 f₁ f₂ H₁ H₂ T =
      ((7 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T +
          (11 / 24 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc f₂ T) * ‖ad H₁ H₂‖ +
        (3 / 8 : ℝ) * supNormIcc f₁ T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T ^ 2 * ‖ad H₂ (ad H₂ H₁)‖ := by rfl

/-- Nonnegativity of `alphaGen2`. -/
theorem alphaGen2_nonneg (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (T : ℝ) :
    0 ≤ alphaGen2 f₁ f₂ H₁ H₂ T := by
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg f₂ T
  have := supNormIcc_nonneg (deriv f₁) T; have := supNormIcc_nonneg (deriv f₂) T
  rw [alphaGen2_apply]; positivity

/-- Time-shift monotonicity of `alphaGen2` on `[a, a + h] ⊆ [0, T]`. -/
theorem alphaGen2_shift_le {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (H₁ H₂ : B) {a h T : ℝ} (ha : 0 ≤ a) (haT : a + h ≤ T) :
    alphaGen2 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h ≤
      alphaGen2 f₁ f₂ H₁ H₂ T := by
  simp only [alphaGen2_apply, deriv_comp_add_left_eq]
  have := supNormIcc_shift hf₁.continuous.continuousOn ha haT
  have := supNormIcc_shift hf₂.continuous.continuousOn ha haT
  have := supNormIcc_shift (hf₁.continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_shift (hf₂.continuous_deriv le_rfl).continuousOn ha haT
  have := supNormIcc_nonneg f₁ T; have := supNormIcc_nonneg (deriv f₁) T
  have := supNormIcc_nonneg (fun τ ↦ f₁ (a + τ)) h; have := supNormIcc_nonneg (fun τ ↦ f₂ (a + τ)) h
  have := supNormIcc_nonneg (fun τ ↦ deriv f₂ (a + τ)) h
  gcongr

end Preconstants

/-! ### Private Operator-Norm and Integral-Bound Helpers -/

section PrivateNormHelpers

private lemma norm_ofReal_smul_op {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (r : ℝ) (M : B) : ‖(r : ℂ) • M‖ = |r| * ‖M‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_I_mul_ofReal_smul_op {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (r : ℝ) (M : B) : ‖(Complex.I * (r : ℂ)) • M‖ = |r| * ‖M‖ := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma iteratedDeriv_two_const (c s : ℝ) : iteratedDeriv 2 (fun _ : ℝ ↦ c) s = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; simp

private lemma integral_id_zero_to (h : ℝ) : (∫ s in (0 : ℝ)..h, s) = h ^ 2 / 2 := by
  rw [integral_id]; simp

private lemma integral_sq_zero_to (h : ℝ) : (∫ s in (0 : ℝ)..h, s ^ 2) = h ^ 3 / 3 := by
  rw [integral_pow]; norm_num

private lemma integral_sub_zero_to_self (s : ℝ) : (∫ u in (0 : ℝ)..s, (s - u)) = s ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul, zero_pow two_ne_zero]; ring

private lemma norm_integral_le_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {a b C : ℝ} (hab : a ≤ b) (hb : ∀ s ∈ Set.Icc a b, ‖g s‖ ≤ C) :
    ‖∫ s in a..b, g s‖ ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := g) (C := C)
    fun s hs ↦ hb s (by rw [Set.uIoc_of_le hab] at hs; exact ⟨hs.1.le, hs.2⟩)
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h

private lemma norm_integral_le_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {h C : ℝ} (hh : 0 ≤ h) (hb : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖g s‖ ≤ C * s) :
    ‖∫ s in (0 : ℝ)..h, g s‖ ≤ C * (h ^ 2 / 2) := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ C * s) MeasureTheory.volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 h
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hh
    (Filter.Eventually.of_forall fun s hs ↦ hb s ⟨hs.1.le, hs.2⟩) hi
  rwa [intervalIntegral.integral_const_mul, integral_id_zero_to] at h1

private lemma norm_integral_le_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {h C : ℝ} (hh : 0 ≤ h) (hb : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖g s‖ ≤ C * s ^ 2) :
    ‖∫ s in (0 : ℝ)..h, g s‖ ≤ C * (h ^ 3 / 3) := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ C * s ^ 2) MeasureTheory.volume 0 h :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hh
    (Filter.Eventually.of_forall fun s hs ↦ hb s ⟨hs.1.le, hs.2⟩) hi
  rwa [intervalIntegral.integral_const_mul, integral_sq_zero_to] at h1

private lemma norm_integral_le_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {s C : ℝ} (hs : 0 ≤ s) (hb : ∀ u ∈ Set.Icc (0 : ℝ) s, ‖g u‖ ≤ C * (s - u)) :
    ‖∫ u in (0 : ℝ)..s, g u‖ ≤ C * (s ^ 2 / 2) := by
  have hi : IntervalIntegrable (fun u : ℝ ↦ C * (s - u)) MeasureTheory.volume 0 s :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 s
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hs
    (Filter.Eventually.of_forall fun u hu ↦ hb u ⟨hu.1.le, hu.2⟩) hi
  rwa [intervalIntegral.integral_const_mul, integral_sub_zero_to_self] at h1

private lemma norm_integral_le_linear_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {h C₁ C₂ : ℝ} (hh : 0 ≤ h)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖g s‖ ≤ C₁ * s + C₂ * s ^ 2) :
    ‖∫ s in (0 : ℝ)..h, g s‖ ≤ C₁ * (h ^ 2 / 2) + C₂ * (h ^ 3 / 3) := by
  have hi₁ : IntervalIntegrable (fun s : ℝ ↦ C₁ * s) MeasureTheory.volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 h
  have hi₂ : IntervalIntegrable (fun s : ℝ ↦ C₂ * s ^ 2) MeasureTheory.volume 0 h :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hh
    (Filter.Eventually.of_forall fun s hs ↦ hb s ⟨hs.1.le, hs.2⟩) (hi₁.add hi₂)
  rwa [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id_zero_to, integral_sq_zero_to] at h1

private lemma exp_neg_I_smul_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (r : ℝ) :
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) ∈ unitary (E →L[ℂ] E) := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, hA.star_eq, star_neg, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  simp only [neg_smul, mul_neg, neg_neg, mul_comm (r : ℂ) Complex.I]

private lemma norm_expConj_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (r : ℝ) (M : E →L[ℂ] E) :
    ‖expConj A r M‖ = ‖M‖ := by
  rw [expConj_def]; exact norm_exp_I_smul_conj hA M r

private lemma norm_expConj_neg_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (r : ℝ) (M : E →L[ℂ] E) :
    ‖NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) * M *
      NormedSpace.exp ((Complex.I * (r : ℂ)) • A)‖ = ‖M‖ := by
  rw [← expConj_neg]; exact norm_expConj_eq hA (-r) M

private lemma abs_sub_midpoint_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {h r : ℝ}
    (hr0 : 0 ≤ r) (hrm : r ≤ h / 2) :
    |f (h / 2 - r) - f (h / 2)| ≤ r * supNormIcc (deriv f) h := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ (hf.differentiable one_ne_zero).differentiableAt.hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable (h / 2 - r) (h / 2))
  rw [abs_sub_comm, ← hftc, ← Real.norm_eq_abs]
  have hbd : ‖∫ v in (h / 2 - r)..(h / 2), deriv f v‖ ≤
      supNormIcc (deriv f) h * (h / 2 - (h / 2 - r)) :=
    norm_integral_le_const (by linarith) fun v hv ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le_supNormIcc (hf.continuous_deriv le_rfl).continuousOn
        ⟨by linarith [hv.1], by linarith [hv.2]⟩
  linarith

private lemma abs_symm_second_diff_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {h r : ℝ}
    (hr0 : 0 ≤ r) (hrm : r ≤ h / 2) :
    |(f (h / 2 + r) - f (h / 2)) + (f (h / 2 - r) - f (h / 2))| ≤
      r ^ 2 * supNormIcc (iteratedDeriv 2 f) h := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by decide)
  have hddf_c : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv (m := 2) le_rfl
  have hdf_deriv : ∀ v : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f v) v := fun v ↦ by
    have hd : Differentiable ℝ (deriv f) := by
      simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by decide)
    exact (by rw [iteratedDeriv_succ, iteratedDeriv_one] :
      deriv (deriv f) v = iteratedDeriv 2 f v) ▸ hd.differentiableAt.hasDerivAt
  let g : ℝ → ℝ := fun u ↦ (f (h / 2 + u) - f (h / 2)) + (f (h / 2 - u) - f (h / 2))
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (deriv f (h / 2 + u) - deriv f (h / 2 - u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun τ ↦ f (h / 2 + τ) - f (h / 2)) (deriv f (h / 2 + u)) u := by
      have ha : HasDerivAt (fun τ : ℝ ↦ h / 2 + τ) 1 u := by
        simpa using (hasDerivAt_id u).const_add (h / 2)
      have hc := ((hf1.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp u ha
      simpa using hc.sub_const (f (h / 2))
    have h2 : HasDerivAt (fun τ ↦ f (h / 2 - τ) - f (h / 2)) (-deriv f (h / 2 - u)) u := by
      have hs : HasDerivAt (fun τ : ℝ ↦ h / 2 - τ) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (h / 2)
      have hc := ((hf1.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp u hs
      simpa using hc.sub_const (f (h / 2))
    exact (h1.add h2).congr_deriv (by ring)
  have hg'_c : Continuous fun u : ℝ ↦ deriv f (h / 2 + u) - deriv f (h / 2 - u) :=
    ((hf1.continuous_deriv le_rfl).comp (continuous_const.add continuous_id)).sub
      ((hf1.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id))
  have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_deriv u)
    (hg'_c.intervalIntegrable 0 r)
  have hgr : g r = ∫ u in (0 : ℝ)..r, (deriv f (h / 2 + u) - deriv f (h / 2 - u)) := by
    rw [hftc_g]; simp [g]
  change |g r| ≤ _
  rw [hgr, ← Real.norm_eq_abs]
  have hbd : ‖∫ u in (0 : ℝ)..r, (deriv f (h / 2 + u) - deriv f (h / 2 - u))‖ ≤
      (2 * supNormIcc (iteratedDeriv 2 f) h) * (r ^ 2 / 2) :=
    norm_integral_le_linear hr0 fun u hu ↦ by
      have hftc_d := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hdf_deriv v)
        (hddf_c.intervalIntegrable (h / 2 - u) (h / 2 + u))
      rw [← hftc_d]
      have hd : ‖∫ v in (h / 2 - u)..(h / 2 + u), iteratedDeriv 2 f v‖ ≤
          supNormIcc (iteratedDeriv 2 f) h * (h / 2 + u - (h / 2 - u)) :=
        norm_integral_le_const (by linarith [hu.1]) fun v hv ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le_supNormIcc hddf_c.continuousOn
            ⟨by linarith [hv.1, hu.2], by linarith [hv.2, hu.2]⟩
      linarith
  linarith

end PrivateNormHelpers

/-! ### Local Operator-Norm Error Bounds -/

section LocalBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Local operator-norm error bound for the first-order standard Trotter formula**
(, Part 1). -/
theorem error_trotterstep_std1 {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) {h : ℝ} (hh : 0 ≤ h) :
    ‖stdTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0‖ ≤
      alphaStd1 f₁ f₂ H₁ H₂ h * h ^ 2 + betaStd1 f₁ f₂ H₁ H₂ h * h ^ 3 := by
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  have hf1_c := hf₁.continuous; have hf2_c := hf₂.continuous
  have hdf1_c := hf₁.continuous_deriv le_rfl; have hdf2_c := hf₂.continuous_deriv le_rfl
  set M₁ := supNormIcc f₁ h; set M₂ := supNormIcc f₂ h
  set D₁ := supNormIcc (deriv f₁) h; set D₂ := supNormIcc (deriv f₂) h
  set C₁ := D₁ * ‖H₁‖ + D₂ * ‖H₂‖ + M₁ * M₂ * ‖ad H₁ H₂‖
  set C₂ := (1 / 2 : ℝ) * (M₁ * D₂ * ‖ad H₁ H₂‖)
  rw [error_rep_std1 hf₁ hf₂ H₁ H₂ hh]
  refine (norm_integral_le_linear_sq (C₁ := C₁) (C₂ := C₂) hh fun s hs ↦ ?_).trans_eq ?_
  · have hU : exactPropagator f₁ f₂ H₁ H₂ h s *
        NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) ∈ unitary (E →L[ℂ] E) :=
      (unitary (E →L[ℂ] E)).mul_mem (exactPropagator_mem_unitary hf1_c hf2_c hH₁ hH₂ h s)
        (exp_neg_I_smul_mem_unitary hH₂ _)
    rw [CStarRing.norm_mul_mem_unitary _ (exp_neg_I_smul_mem_unitary hH₁ _),
      CStarRing.norm_mem_unitary_mul _ hU, errorKernelStd1_apply]
    have h1 : ‖∫ u in (0 : ℝ)..s, ((f₁ s * f₂ u : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((u * f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((u * f₂ u : ℝ) : ℂ)) • H₂))‖ ≤
        M₁ * M₂ * ‖ad H₁ H₂‖ * s := by
      refine (norm_integral_le_const (C := M₁ * M₂ * ‖ad H₁ H₂‖) hs.1 fun u hu ↦ ?_).trans_eq
        (by ring)
      rw [norm_ofReal_smul_op, norm_exp_I_smul_conj hH₂ (ad H₁ H₂), abs_mul]
      have := abs_le_supNormIcc hf1_c.continuousOn hs
      have := abs_le_supNormIcc hf2_c.continuousOn ⟨hu.1, hu.2.trans hs.2⟩
      have := supNormIcc_nonneg f₁ h
      gcongr
    have h2 : ‖(Complex.I * ((s * deriv f₁ s : ℝ) : ℂ)) • H₁‖ ≤ D₁ * ‖H₁‖ * s := by
      rw [norm_I_mul_ofReal_smul_op, abs_mul, abs_of_nonneg hs.1]
      have hds := abs_le_supNormIcc hdf1_c.continuousOn hs
      calc s * |deriv f₁ s| * ‖H₁‖ ≤ s * D₁ * ‖H₁‖ := by gcongr; exact hs.1
        _ = D₁ * ‖H₁‖ * s := by ring
    have h3 : ‖(Complex.I * ((s * deriv f₂ s : ℝ) : ℂ)) • H₂‖ ≤ D₂ * ‖H₂‖ * s := by
      rw [norm_I_mul_ofReal_smul_op, abs_mul, abs_of_nonneg hs.1]
      have hds := abs_le_supNormIcc hdf2_c.continuousOn hs
      calc s * |deriv f₂ s| * ‖H₂‖ ≤ s * D₂ * ‖H₂‖ := by gcongr; exact hs.1
        _ = D₂ * ‖H₂‖ * s := by ring
    have h4 : ‖∫ u in (0 : ℝ)..s, ((u * f₁ s * deriv f₂ u : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((u * f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((u * f₂ u : ℝ) : ℂ)) • H₂))‖ ≤ C₂ * s ^ 2 := by
      refine (norm_integral_le_linear (C := M₁ * D₂ * ‖ad H₁ H₂‖) hs.1 fun u hu ↦ ?_).trans_eq
        (by simp only [C₂]; ring)
      rw [norm_ofReal_smul_op, norm_exp_I_smul_conj hH₂ (ad H₁ H₂), abs_mul, abs_mul,
        abs_of_nonneg hu.1]
      have := abs_le_supNormIcc hf1_c.continuousOn hs
      have := abs_le_supNormIcc hdf2_c.continuousOn ⟨hu.1, hu.2.trans hs.2⟩
      have := supNormIcc_nonneg f₁ h
      have hprod : |f₁ s| * |deriv f₂ u| ≤ M₁ * D₂ := by gcongr
      calc u * |f₁ s| * |deriv f₂ u| * ‖ad H₁ H₂‖
          = (|f₁ s| * |deriv f₂ u|) * (u * ‖ad H₁ H₂‖) := by ring
        _ ≤ (M₁ * D₂) * (u * ‖ad H₁ H₂‖) :=
            mul_le_mul_of_nonneg_right hprod (mul_nonneg hu.1 (norm_nonneg _))
        _ = M₁ * D₂ * ‖ad H₁ H₂‖ * u := by ring
    have htri : ∀ a b c d : E →L[ℂ] E, ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
      fun a b c d ↦ by
        linarith [norm_add_le (a - b - c) d, norm_sub_le (a - b) c, norm_sub_le a b]
    refine (htri _ _ _ _).trans ?_
    calc _ ≤ M₁ * M₂ * ‖ad H₁ H₂‖ * s + D₁ * ‖H₁‖ * s + D₂ * ‖H₂‖ * s + C₂ * s ^ 2 := by linarith
      _ = C₁ * s + C₂ * s ^ 2 := by simp only [C₁]; ring
  · simp only [C₁, C₂, M₁, M₂, D₁, D₂, alphaStd1_apply, betaStd1_apply]; ring

/-- **Local operator-norm error bound for the first-order generalized Trotter formula**
(, Part 2). -/
theorem error_trotterstep_gen1 {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) {h : ℝ} (hh : 0 ≤ h) :
    ‖genTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0‖ ≤
      alphaGen1 f₁ f₂ H₁ H₂ h * h ^ 2 := by
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  set M₁ := supNormIcc f₁ h; set M₂ := supNormIcc f₂ h
  rw [error_rep_gen1 hf₁ hf₂ H₁ H₂ hh]
  refine (norm_integral_le_linear (C := M₁ * M₂ * ‖ad H₁ H₂‖) hh fun s hs ↦ ?_).trans_eq
    (by simp only [M₁, M₂, alphaGen1_apply]; ring)
  have hU : exactPropagator f₁ f₂ H₁ H₂ h s *
      NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) ∈
      unitary (E →L[ℂ] E) :=
    (unitary (E →L[ℂ] E)).mul_mem (exactPropagator_mem_unitary hf₁ hf₂ hH₁ hH₂ h s)
      (exp_neg_I_smul_mem_unitary hH₂ _)
  rw [CStarRing.norm_mul_mem_unitary _ (exp_neg_I_smul_mem_unitary hH₁ _),
    CStarRing.norm_mem_unitary_mul _ hU, errorKernelGen1_apply]
  refine (norm_integral_le_const (C := M₁ * M₂ * ‖ad H₁ H₂‖) hs.1 fun u hu ↦ ?_).trans_eq (by ring)
  rw [norm_ofReal_smul_op, norm_exp_I_smul_conj hH₂ (ad H₁ H₂), abs_mul]
  have := abs_le_supNormIcc hf₁.continuousOn hs
  have := abs_le_supNormIcc hf₂.continuousOn ⟨hu.1, hu.2.trans hs.2⟩
  have := supNormIcc_nonneg f₁ h
  gcongr

private lemma error_trotterstep_std2_const (c₁ c₂ : ℝ) {H₁ H₂ : E →L[ℂ] E}
    (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) {h : ℝ} (hh : 0 ≤ h) :
    ‖stdTrotter2 (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ h 0 -
        exactPropagator (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ h 0‖ ≤
      ((1 / 24 : ℝ) * |c₁| ^ 2 * |c₂| * ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 12 : ℝ) * |c₁| * |c₂| ^ 2 * ‖ad H₂ (ad H₁ H₂)‖) * h ^ 3 := by
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  rw [error_rep_std2_expanded contDiff_const contDiff_const H₁ H₂ hh]
  set C := (1 / 8 : ℝ) * |c₁| ^ 2 * |c₂| * ‖ad H₁ (ad H₁ H₂)‖ +
    (1 / 4 : ℝ) * |c₁| * |c₂| ^ 2 * ‖ad H₂ (ad H₁ H₂)‖
  refine (norm_integral_le_sq (C := C) hh fun s hs ↦ ?_).trans_eq (by simp only [C]; ring)
  have hUL : exactPropagator (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ h s *
      NormedSpace.exp (-(Complex.I * ((s / 2 * c₁ : ℝ) : ℂ)) • H₁) ∈ unitary (E →L[ℂ] E) :=
    (unitary (E →L[ℂ] E)).mul_mem
      (exactPropagator_mem_unitary continuous_const continuous_const hH₁ hH₂ h s)
      (exp_neg_I_smul_mem_unitary hH₁ _)
  have hUR : NormedSpace.exp (-(Complex.I * ((s * c₂ : ℝ) : ℂ)) • H₂) *
      NormedSpace.exp (-(Complex.I * ((s / 2 * c₁ : ℝ) : ℂ)) • H₁) ∈ unitary (E →L[ℂ] E) :=
    (unitary (E →L[ℂ] E)).mul_mem (exp_neg_I_smul_mem_unitary hH₂ _)
      (exp_neg_I_smul_mem_unitary hH₁ _)
  rw [mul_assoc _ (NormedSpace.exp (-(Complex.I * ((s * c₂ : ℝ) : ℂ)) • H₂)),
    CStarRing.norm_mul_mem_unitary _ hUR, CStarRing.norm_mem_unitary_mul _ hUL,
    errorKernelStd2Expanded_apply]
  simp only [deriv_const, iteratedDeriv_two_const, zero_mul, mul_zero, add_zero,
    zero_pow two_ne_zero, Complex.ofReal_zero, zero_smul, intervalIntegral.integral_zero,
    sub_zero, zero_sub]
  have h1 : ‖∫ u in (0 : ℝ)..s,
      (Complex.I * ((1 / 2 * c₁ * c₂ ^ 2 * (s - u) : ℝ) : ℂ)) •
        (NormedSpace.exp (-(Complex.I * ((u * c₂ : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
          NormedSpace.exp ((Complex.I * ((u * c₂ : ℝ) : ℂ)) • H₂))‖ ≤
      (1 / 4 : ℝ) * |c₁| * |c₂| ^ 2 * ‖ad H₂ (ad H₁ H₂)‖ * s ^ 2 := by
    refine (norm_integral_le_sub (C := (1 / 2 : ℝ) * |c₁| * |c₂| ^ 2 * ‖ad H₂ (ad H₁ H₂)‖) hs.1
      fun u hu ↦ ?_).trans_eq (by ring)
    rw [norm_I_mul_ofReal_smul_op, norm_expConj_neg_eq hH₂, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sub_nonneg.mpr hu.2)]
    linarith
  have h2 : ‖∫ u in (0 : ℝ)..s,
      (Complex.I * ((1 / 4 * c₂ * c₁ ^ 2 * (s - u) : ℝ) : ℂ)) •
        (NormedSpace.exp ((Complex.I * ((u / 2 * c₁ : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
          NormedSpace.exp (-(Complex.I * ((u / 2 * c₁ : ℝ) : ℂ)) • H₁))‖ ≤
      (1 / 8 : ℝ) * |c₁| ^ 2 * |c₂| * ‖ad H₁ (ad H₁ H₂)‖ * s ^ 2 := by
    refine (norm_integral_le_sub (C := (1 / 4 : ℝ) * |c₁| ^ 2 * |c₂| * ‖ad H₁ (ad H₁ H₂)‖) hs.1
      fun u hu ↦ ?_).trans_eq (by ring)
    rw [norm_I_mul_ofReal_smul_op, norm_exp_I_smul_conj hH₁, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4), abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact le_of_eq (by ring)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add h1 h2).trans_eq (by simp only [C]; ring)

private lemma error_trotterstep_std2_midpoint {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂)
    {h : ℝ} (hh : 0 ≤ h) :
    ‖exactPropagator (fun _ ↦ f₁ (h / 2)) (fun _ ↦ f₂ (h / 2)) H₁ H₂ h 0 -
        exactPropagator f₁ f₂ H₁ H₂ h 0‖ ≤
      ((1 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) h * ‖H₁‖ +
        (1 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₂) h * ‖H₂‖ +
        (1 / 12 : ℝ) * (supNormIcc (deriv f₁) h * supNormIcc f₂ h +
          supNormIcc f₁ h * supNormIcc (deriv f₂) h) * ‖ad H₁ H₂‖) * h ^ 3 := by
  have hf1_1 : ContDiff ℝ 1 f₁ := hf₁.of_le (by decide)
  have hf2_1 : ContDiff ℝ 1 f₂ := hf₂.of_le (by decide)
  have hf1_c := hf₁.continuous; have hf2_c := hf₂.continuous
  set m := h / 2; set c₁ := f₁ m; set c₂ := f₂ m
  set H_m : E →L[ℂ] E := (c₁ : ℂ) • H₁ + (c₂ : ℂ) • H₂
  have hm0 : 0 ≤ m := by positivity
  have hHm : IsSelfAdjoint H_m := by
    rw [IsSelfAdjoint, star_add, star_smul, star_smul, hH₁.star_eq, hH₂.star_eq,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  let Δ : ℝ → E →L[ℂ] E := fun ρ ↦
    ((f₁ (m + ρ) - c₁ : ℝ) : ℂ) • H₁ + ((f₂ (m + ρ) - c₂ : ℝ) : ℂ) • H₂
  let Ep : ℝ → E →L[ℂ] E := fun r ↦ NormedSpace.exp ((Complex.I * (r : ℂ)) • H_m)
  let Em : ℝ → E →L[ℂ] E := fun r ↦ NormedSpace.exp (-(Complex.I * (r : ℂ)) • H_m)
  let M : ℝ → E →L[ℂ] E := fun r ↦ NormedSpace.exp (-(Complex.I * ((2 * r : ℝ) : ℂ)) • H_m)
  let Y : ℝ → E →L[ℂ] E := fun r ↦
    exactPropagator f₁ f₂ H₁ H₂ m (m + r) * M r * exactPropagator f₁ f₂ H₁ H₂ (m - r) m
  let Y' : ℝ → E →L[ℂ] E := fun r ↦
    (exactPropagator f₁ f₂ H₁ H₂ m (m + r) * Em r) *
      (Complex.I • (expConj H_m r (Δ r) + expConj H_m (-r) (Δ (-r)))) *
      (Em r * exactPropagator f₁ f₂ H₁ H₂ (m - r) m)
  have hM_eq (r : ℝ) : M r = Em r * Em r := by
    let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
    simp only [M, Em]
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
    congr 2; push_cast; ring
  have hG (ρ : ℝ) : -controlGenerator f₁ f₂ H₁ H₂ (m + ρ) =
      Complex.I • H_m + Complex.I • Δ ρ := by
    simp only [controlGenerator_apply, H_m, Δ, smul_add, smul_sub, smul_smul, Complex.ofReal_sub,
      sub_smul, neg_sub, neg_smul]
    abel
  have hY_deriv (r : ℝ) : HasDerivAt Y (Y' r) r := by
    have hA : HasDerivAt (fun τ ↦ exactPropagator f₁ f₂ H₁ H₂ m (m + τ))
        (-(exactPropagator f₁ f₂ H₁ H₂ m (m + r) * controlGenerator f₁ f₂ H₁ H₂ (m + r))) r := by
      have ha : HasDerivAt (fun τ : ℝ ↦ m + τ) 1 r := by
        simpa using (hasDerivAt_id r).const_add m
      simpa [Function.comp_def] using
        (hasDerivAt_exactPropagator_right hf1_c hf2_c H₁ H₂ m (m + r)).scomp r ha
    have hM : HasDerivAt M ((-(Complex.I * (2 : ℂ)) • H_m) * M r) r := by
      have h2 : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 r := by
        simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
      simpa [M] using hasDerivAt_exp_neg_I_smul h2 H_m
    have hC : HasDerivAt (fun τ ↦ exactPropagator f₁ f₂ H₁ H₂ (m - τ) m)
        (-(controlGenerator f₁ f₂ H₁ H₂ (m - r) * exactPropagator f₁ f₂ H₁ H₂ (m - r) m)) r := by
      have hs : HasDerivAt (fun τ : ℝ ↦ m - τ) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub m
      simpa [Function.comp_def, neg_smul, one_smul] using
        (hasDerivAt_exactPropagator_left hf1_c hf2_c H₁ H₂ (m - r) m).scomp r hs
    refine ((hA.mul hM).mul hC).congr_deriv ?_
    simp only [Pi.mul_apply]
    set A := exactPropagator f₁ f₂ H₁ H₂ m (m + r)
    set C := exactPropagator f₁ f₂ H₁ H₂ (m - r) m
    have hM2 : (-(Complex.I * (2 : ℂ)) • H_m) * M r =
        -(Complex.I • H_m) * M r - M r * (Complex.I • H_m) := by
      rw [mul_smul_comm, exp_neg_I_smul_mul_self H_m (2 * r), smul_mul_assoc, neg_mul,
        smul_mul_assoc, ← neg_smul, ← sub_smul]
      congr 1; ring
    have hG2 : -controlGenerator f₁ f₂ H₁ H₂ (m - r) = Complex.I • H_m + Complex.I • Δ (-r) := by
      simpa only [sub_eq_add_neg] using hG (-r)
    have ht1 : -(A * controlGenerator f₁ f₂ H₁ H₂ (m + r)) * M r * C =
        A * (-controlGenerator f₁ f₂ H₁ H₂ (m + r)) * M r * C := by
      simp only [mul_neg, neg_mul, mul_assoc]
    have ht2 : A * M r * -(controlGenerator f₁ f₂ H₁ H₂ (m - r) * C) =
        A * M r * (-controlGenerator f₁ f₂ H₁ H₂ (m - r)) * C := by
      simp only [mul_neg, neg_mul, mul_assoc]
    have hLHS :
        (-(A * controlGenerator f₁ f₂ H₁ H₂ (m + r)) * M r +
            A * ((-(Complex.I * (2 : ℂ)) • H_m) * M r)) * C +
          A * M r * -(controlGenerator f₁ f₂ H₁ H₂ (m - r) * C) =
        A * (Complex.I • (Δ r * M r + M r * Δ (-r))) * C := by
      rw [add_mul, ht1, ht2, hG r, hG2, hM2]
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_add, smul_mul_assoc,
        mul_smul_comm, mul_assoc]
      abel
    have hRHS : Y' r = A * (Complex.I • (Δ r * M r + M r * Δ (-r))) * C := by
      have hc1 : Em r * expConj H_m r (Δ r) * Em r = Δ r * M r := by
        rw [expConj_def, hM_eq r]
        calc Em r * (Ep r * Δ r * Em r) * Em r
            = (Em r * Ep r) * Δ r * (Em r * Em r) := by simp only [mul_assoc]
          _ = Δ r * (Em r * Em r) := by rw [exp_neg_I_smul_mul_pos H_m r, one_mul]
      have hc2 : Em r * expConj H_m (-r) (Δ (-r)) * Em r = M r * Δ (-r) := by
        rw [expConj_neg, hM_eq r]
        calc Em r * (Em r * Δ (-r) * Ep r) * Em r
            = (Em r * Em r) * Δ (-r) * (Ep r * Em r) := by simp only [mul_assoc]
          _ = Em r * Em r * Δ (-r) := by rw [exp_I_smul_mul_neg H_m r, mul_one]
      change (A * Em r) * (Complex.I • (expConj H_m r (Δ r) + expConj H_m (-r) (Δ (-r)))) *
          (Em r * C) = _
      calc (A * Em r) * (Complex.I • (expConj H_m r (Δ r) + expConj H_m (-r) (Δ (-r)))) *
            (Em r * C)
          = A * (Complex.I • (Em r * expConj H_m r (Δ r) * Em r +
              Em r * expConj H_m (-r) (Δ (-r)) * Em r)) * C := by
              simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_assoc]
        _ = A * (Complex.I • (Δ r * M r + M r * Δ (-r))) * C := by rw [hc1, hc2]
    rw [hLHS, hRHS]
  have hY'_c : Continuous Y' := by
    have hP_c : Continuous fun q : ℝ × ℝ ↦ exactPropagator f₁ f₂ H₁ H₂ q.1 q.2 := by
      let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
      simpa only [exactPropagator_def] using
        TauCeti.continuous_linearPropagator (continuous_controlGenerator hf1_c hf2_c H₁ H₂)
    have hA_c : Continuous fun r ↦ exactPropagator f₁ f₂ H₁ H₂ m (m + r) :=
      hP_c.comp (continuous_const.prodMk (continuous_const.add continuous_id))
    have hC_c : Continuous fun r ↦ exactPropagator f₁ f₂ H₁ H₂ (m - r) m :=
      hP_c.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
    have hEm_c : Continuous Em := continuous_exp_neg_I_smul continuous_id H_m
    have hEp_c : Continuous Ep := by
      simpa only [Ep, Complex.ofReal_neg, mul_neg, neg_neg] using
        continuous_exp_neg_I_smul continuous_neg H_m
    have hΔ_c : Continuous Δ :=
      ((Complex.continuous_ofReal.comp
          ((hf1_c.comp (continuous_const.add continuous_id)).sub continuous_const)).smul
        continuous_const).add
      ((Complex.continuous_ofReal.comp
          ((hf2_c.comp (continuous_const.add continuous_id)).sub continuous_const)).smul
        continuous_const)
    have hc1 : Continuous fun r ↦ expConj H_m r (Δ r) := by
      simp_rw [expConj_def]; exact (hEp_c.mul hΔ_c).mul hEm_c
    have hc2 : Continuous fun r ↦ expConj H_m (-r) (Δ (-r)) := by
      simp_rw [expConj_neg]; exact (hEm_c.mul (hΔ_c.comp continuous_neg)).mul hEp_c
    dsimp only [Y']
    exact ((hA_c.mul hEm_c).mul ((hc1.add hc2).const_smul Complex.I)).mul (hEm_c.mul hC_c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hY_deriv r)
    (hY'_c.intervalIntegrable 0 m)
  have hrel :
      exactPropagator (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
        exactPropagator f₁ f₂ H₁ H₂ h m * (Y m - Y 0) * exactPropagator f₁ f₂ H₁ H₂ m 0 := by
    have hY0 : Y 0 = 1 := by simp [Y, M, exactPropagator_self hf1_c hf2_c H₁ H₂]
    have hYm : exactPropagator f₁ f₂ H₁ H₂ h m * Y m * exactPropagator f₁ f₂ H₁ H₂ m 0 =
        exactPropagator (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ h 0 := by
      have hm2 : m + m = h := by simp [m]
      have h2m : 2 * m = h := by simp [m]; ring
      rw [exactPropagator_const c₁ c₂ H₁ H₂ h 0, sub_zero]
      simp only [Y, M, hm2, sub_self, h2m]
      calc exactPropagator f₁ f₂ H₁ H₂ h m *
            (exactPropagator f₁ f₂ H₁ H₂ m h *
              NormedSpace.exp (-(Complex.I * (h : ℂ)) • H_m) *
              exactPropagator f₁ f₂ H₁ H₂ 0 m) *
            exactPropagator f₁ f₂ H₁ H₂ m 0
          = (exactPropagator f₁ f₂ H₁ H₂ h m * exactPropagator f₁ f₂ H₁ H₂ m h) *
              NormedSpace.exp (-(Complex.I * (h : ℂ)) • H_m) *
              (exactPropagator f₁ f₂ H₁ H₂ 0 m * exactPropagator f₁ f₂ H₁ H₂ m 0) := by
                simp only [mul_assoc]
        _ = NormedSpace.exp (-(Complex.I * (h : ℂ)) • H_m) := by
              rw [exactPropagator_comp hf1_c hf2_c H₁ H₂ h m h,
                exactPropagator_comp hf1_c hf2_c H₁ H₂ 0 m 0,
                exactPropagator_self hf1_c hf2_c H₁ H₂ h,
                exactPropagator_self hf1_c hf2_c H₁ H₂ 0, one_mul, mul_one]
    rw [mul_sub, sub_mul, hYm, hY0, mul_one, exactPropagator_comp hf1_c hf2_c H₁ H₂ h m 0]
  rw [hrel, CStarRing.norm_mul_mem_unitary _ (exactPropagator_mem_unitary hf1_c hf2_c hH₁ hH₂ m 0),
    CStarRing.norm_mem_unitary_mul _ (exactPropagator_mem_unitary hf1_c hf2_c hH₁ hH₂ h m), ← hftc]
  set K := supNormIcc (iteratedDeriv 2 f₁) h * ‖H₁‖ +
    supNormIcc (iteratedDeriv 2 f₂) h * ‖H₂‖ +
    2 * (supNormIcc (deriv f₁) h * supNormIcc f₂ h +
      supNormIcc f₁ h * supNormIcc (deriv f₂) h) * ‖ad H₁ H₂‖
  refine (norm_integral_le_sq (C := K) hm0 fun r hr ↦ ?_).trans_eq (by simp only [K, m]; ring)
  have hUL : exactPropagator f₁ f₂ H₁ H₂ m (m + r) * Em r ∈ unitary (E →L[ℂ] E) :=
    (unitary (E →L[ℂ] E)).mul_mem (exactPropagator_mem_unitary hf1_c hf2_c hH₁ hH₂ m (m + r))
      (exp_neg_I_smul_mem_unitary hHm r)
  have hUR : Em r * exactPropagator f₁ f₂ H₁ H₂ (m - r) m ∈ unitary (E →L[ℂ] E) :=
    (unitary (E →L[ℂ] E)).mul_mem (exp_neg_I_smul_mem_unitary hHm r)
      (exactPropagator_mem_unitary hf1_c hf2_c hH₁ hH₂ (m - r) m)
  dsimp only [Y']
  rw [CStarRing.norm_mul_mem_unitary _ hUR, CStarRing.norm_mem_unitary_mul _ hUL,
    norm_smul, Complex.norm_I, one_mul]
  have hsplit : expConj H_m r (Δ r) + expConj H_m (-r) (Δ (-r)) =
      expConj H_m r (Δ r + Δ (-r)) + (expConj H_m (-r) (Δ (-r)) - expConj H_m r (Δ (-r))) := by
    simp only [expConj_def, mul_add, add_mul]; abel
  rw [hsplit]
  have hB1 : ‖expConj H_m r (Δ r + Δ (-r))‖ ≤
      (supNormIcc (iteratedDeriv 2 f₁) h * ‖H₁‖ +
        supNormIcc (iteratedDeriv 2 f₂) h * ‖H₂‖) * r ^ 2 := by
    rw [norm_expConj_eq hHm r]
    have hadd : Δ r + Δ (-r) =
        (((f₁ (m + r) - c₁) + (f₁ (m - r) - c₁) : ℝ) : ℂ) • H₁ +
        (((f₂ (m + r) - c₂) + (f₂ (m - r) - c₂) : ℝ) : ℂ) • H₂ := by
      simp only [Δ, ← sub_eq_add_neg, Complex.ofReal_add, add_smul]; abel
    rw [hadd]
    have hd1 := abs_symm_second_diff_le hf₁ hr.1 hr.2
    have hd2 := abs_symm_second_diff_le hf₂ hr.1 hr.2
    calc ‖_ + _‖
        ≤ ‖(((f₁ (m + r) - c₁) + (f₁ (m - r) - c₁) : ℝ) : ℂ) • H₁‖ +
            ‖(((f₂ (m + r) - c₂) + (f₂ (m - r) - c₂) : ℝ) : ℂ) • H₂‖ := norm_add_le _ _
      _ = |(f₁ (m + r) - c₁) + (f₁ (m - r) - c₁)| * ‖H₁‖ +
            |(f₂ (m + r) - c₂) + (f₂ (m - r) - c₂)| * ‖H₂‖ := by
            rw [norm_ofReal_smul_op, norm_ofReal_smul_op]
      _ ≤ (r ^ 2 * supNormIcc (iteratedDeriv 2 f₁) h) * ‖H₁‖ +
            (r ^ 2 * supNormIcc (iteratedDeriv 2 f₂) h) * ‖H₂‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hd2 (norm_nonneg _))
      _ = _ := by ring
  have hB2 : ‖expConj H_m (-r) (Δ (-r)) - expConj H_m r (Δ (-r))‖ ≤
      (2 * (supNormIcc (deriv f₁) h * supNormIcc f₂ h +
        supNormIcc f₁ h * supNormIcc (deriv f₂) h) * ‖ad H₁ H₂‖) * r ^ 2 := by
    rw [norm_sub_rev]
    have hftc_c := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ expConj H_m s (Δ (-r)))
      (f' := fun s ↦ (Complex.I * (1 : ℝ)) • expConj H_m s (ad H_m (Δ (-r))))
      (fun s _ ↦ by
        simpa only [expConj_def, id_eq] using
          hasDerivAt_exp_I_smul_conj (hasDerivAt_id s) H_m (Δ (-r)))
      (((continuous_expConj continuous_id H_m (ad H_m (Δ (-r)))).const_smul
        (Complex.I * (1 : ℝ))).intervalIntegrable (-r) r)
    rw [← hftc_c]
    have hint_c : ‖∫ s in (-r)..r, (Complex.I * (1 : ℝ)) • expConj H_m s (ad H_m (Δ (-r)))‖ ≤
        ‖ad H_m (Δ (-r))‖ * (r - -r) :=
      norm_integral_le_const (by linarith [hr.1]) fun s _ ↦ by
        simp only [Complex.ofReal_one, mul_one, norm_smul, Complex.norm_I, one_mul,
          norm_expConj_eq hHm s]; exact le_rfl
    have had_eq : ad H_m (Δ (-r)) =
        ((c₁ * (f₂ (m - r) - c₂) - c₂ * (f₁ (m - r) - c₁) : ℝ) : ℂ) • ad H₁ H₂ := by
      have hswap : ad H₂ H₁ = -ad H₁ H₂ := by simp only [ad_apply]; abel
      simp only [H_m, Δ, ← sub_eq_add_neg, ad_add_left, ad_add_right, ad_smul_left,
        ad_smul_right, ad_self, hswap, smul_zero, add_zero, zero_sub, smul_neg, smul_smul]
      rw [neg_add_eq_sub, ← sub_smul]
      congr 1
      push_cast; ring
    have had_bd : ‖ad H_m (Δ (-r))‖ ≤
        r * (supNormIcc (deriv f₁) h * supNormIcc f₂ h +
          supNormIcc f₁ h * supNormIcc (deriv f₂) h) * ‖ad H₁ H₂‖ := by
      rw [had_eq, norm_ofReal_smul_op]
      have hm_mem : m ∈ Set.Icc (0 : ℝ) h := ⟨hm0, by dsimp [m]; linarith⟩
      have hc1 := abs_le_supNormIcc hf1_c.continuousOn hm_mem
      have hc2 := abs_le_supNormIcc hf2_c.continuousOn hm_mem
      have hd1 := abs_sub_midpoint_le hf1_1 hr.1 hr.2
      have hd2 := abs_sub_midpoint_le hf2_1 hr.1 hr.2
      have hsc : |c₁ * (f₂ (m - r) - c₂) - c₂ * (f₁ (m - r) - c₁)| ≤
          r * (supNormIcc (deriv f₁) h * supNormIcc f₂ h +
            supNormIcc f₁ h * supNormIcc (deriv f₂) h) := by
        have h1 : |c₁ * (f₂ (m - r) - c₂)| ≤ supNormIcc f₁ h * (r * supNormIcc (deriv f₂) h) := by
          rw [abs_mul]; exact mul_le_mul hc1 hd2 (abs_nonneg _) (supNormIcc_nonneg f₁ h)
        have h2 : |c₂ * (f₁ (m - r) - c₁)| ≤ supNormIcc f₂ h * (r * supNormIcc (deriv f₁) h) := by
          rw [abs_mul]; exact mul_le_mul hc2 hd1 (abs_nonneg _) (supNormIcc_nonneg f₂ h)
        linarith [abs_sub (c₁ * (f₂ (m - r) - c₂)) (c₂ * (f₁ (m - r) - c₁))]
      exact mul_le_mul_of_nonneg_right hsc (norm_nonneg _)
    calc _ ≤ ‖ad H_m (Δ (-r))‖ * (2 * r) := by linarith
      _ ≤ (r * (supNormIcc (deriv f₁) h * supNormIcc f₂ h +
            supNormIcc f₁ h * supNormIcc (deriv f₂) h) * ‖ad H₁ H₂‖) * (2 * r) :=
            mul_le_mul_of_nonneg_right had_bd (by linarith [hr.1])
      _ = _ := by ring
  calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ _ := add_le_add hB1 hB2
    _ = K * r ^ 2 := by simp only [K]; ring

/-- **Local operator-norm error bound for the second-order standard Trotter formula**
(, Part 3). -/
theorem error_trotterstep_std2 {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) {h : ℝ} (hh : 0 ≤ h) :
    ‖stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0‖ ≤
      alphaStd2 f₁ f₂ H₁ H₂ h * h ^ 3 + betaStd2 f₁ f₂ H₁ H₂ h * h ^ 4 +
        gammaStd2 f₁ f₂ H₁ H₂ h * h ^ 5 := by
  set c₁ := f₁ (h / 2); set c₂ := f₂ (h / 2)
  have hstd_eq : stdTrotter2 f₁ f₂ H₁ H₂ h 0 =
      stdTrotter2 (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ h 0 := by simp [stdTrotter2_def, c₁, c₂]
  have hsplit : stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
      (stdTrotter2 (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ h 0 -
        exactPropagator (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ h 0) +
      (exactPropagator (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ h 0 -
        exactPropagator f₁ f₂ H₁ H₂ h 0) := by rw [hstd_eq]; abel
  have hA := error_trotterstep_std2_const c₁ c₂ hH₁ hH₂ hh
  have hB := error_trotterstep_std2_midpoint hf₁ hf₂ hH₁ hH₂ hh
  have hm_mem : h / 2 ∈ Set.Icc (0 : ℝ) h := ⟨by positivity, by linarith⟩
  have := abs_le_supNormIcc hf₁.continuous.continuousOn hm_mem
  have := abs_le_supNormIcc hf₂.continuous.continuousOn hm_mem
  have := supNormIcc_nonneg f₁ h; have := supNormIcc_nonneg f₂ h
  have := supNormIcc_nonneg (deriv f₁) h; have := supNormIcc_nonneg (deriv f₂) h
  have := supNormIcc_nonneg (iteratedDeriv 2 f₁) h; have := supNormIcc_nonneg (iteratedDeriv 2 f₂) h
  have hA' :
      (1 / 24 : ℝ) * |c₁| ^ 2 * |c₂| * ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 12 : ℝ) * |c₁| * |c₂| ^ 2 * ‖ad H₂ (ad H₁ H₂)‖ ≤
      (1 / 24 : ℝ) * supNormIcc f₁ h ^ 2 * supNormIcc f₂ h * ‖ad H₁ (ad H₁ H₂)‖ +
        (1 / 12 : ℝ) * supNormIcc f₁ h * supNormIcc f₂ h ^ 2 * ‖ad H₂ (ad H₁ H₂)‖ := by gcongr
  have hcomb :
      (1 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) h * ‖H₁‖ +
        (1 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₂) h * ‖H₂‖ +
        (1 / 12 : ℝ) * (supNormIcc (deriv f₁) h * supNormIcc f₂ h +
          supNormIcc f₁ h * supNormIcc (deriv f₂) h) * ‖ad H₁ H₂‖ +
        ((1 / 24 : ℝ) * supNormIcc f₁ h ^ 2 * supNormIcc f₂ h * ‖ad H₁ (ad H₁ H₂)‖ +
          (1 / 12 : ℝ) * supNormIcc f₁ h * supNormIcc f₂ h ^ 2 * ‖ad H₂ (ad H₁ H₂)‖) ≤
      alphaStd2 f₁ f₂ H₁ H₂ h := by
    rw [alphaStd2_apply]
    have : 0 ≤ supNormIcc (iteratedDeriv 2 f₁) h * ‖H₁‖ := by positivity
    have : 0 ≤ supNormIcc (deriv f₁) h * supNormIcc f₂ h * ‖H₁‖ := by positivity
    have : 0 ≤ supNormIcc (iteratedDeriv 2 f₂) h * ‖H₂‖ := by positivity
    have : 0 ≤ (supNormIcc (deriv f₁) h * supNormIcc f₂ h +
        supNormIcc f₁ h * supNormIcc (deriv f₂) h) * ‖ad H₁ H₂‖ := by positivity
    linarith
  have hb : 0 ≤ betaStd2 f₁ f₂ H₁ H₂ h * h ^ 4 :=
    mul_nonneg (betaStd2_nonneg f₁ f₂ H₁ H₂ h) (pow_nonneg hh 4)
  have hg : 0 ≤ gammaStd2 f₁ f₂ H₁ H₂ h * h ^ 5 :=
    mul_nonneg (gammaStd2_nonneg f₁ f₂ H₁ H₂ h) (pow_nonneg hh 5)
  calc ‖stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0‖
      ≤ _ + _ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ((1 / 24 : ℝ) * supNormIcc f₁ h ^ 2 * supNormIcc f₂ h * ‖ad H₁ (ad H₁ H₂)‖ +
          (1 / 12 : ℝ) * supNormIcc f₁ h * supNormIcc f₂ h ^ 2 * ‖ad H₂ (ad H₁ H₂)‖) * h ^ 3 +
          ((1 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) h * ‖H₁‖ +
            (1 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₂) h * ‖H₂‖ +
            (1 / 12 : ℝ) * (supNormIcc (deriv f₁) h * supNormIcc f₂ h +
              supNormIcc f₁ h * supNormIcc (deriv f₂) h) * ‖ad H₁ H₂‖) * h ^ 3 :=
          add_le_add (hA.trans (mul_le_mul_of_nonneg_right hA' (pow_nonneg hh 3))) hB
    _ ≤ alphaStd2 f₁ f₂ H₁ H₂ h * h ^ 3 := by
          rw [← add_mul, add_comm]; exact mul_le_mul_of_nonneg_right hcomb (pow_nonneg hh 3)
    _ ≤ _ := by linarith

/-- **Local operator-norm error bound for the second-order generalized Trotter formula**
(, Part 4). -/
theorem error_trotterstep_gen2 {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) {h : ℝ} (hh : 0 ≤ h) :
    ‖genTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0‖ ≤
      alphaGen2 f₁ f₂ H₁ H₂ h * h ^ 3 := by
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  have hf1_c := hf₁.continuous; have hf2_c := hf₂.continuous
  have hdf1_c := hf₁.continuous_deriv le_rfl; have hdf2_c := hf₂.continuous_deriv le_rfl
  set M₁ := supNormIcc f₁ h; set M₂ := supNormIcc f₂ h
  set D₁ := supNormIcc (deriv f₁) h; set D₂ := supNormIcc (deriv f₂) h
  have hM₁ := supNormIcc_nonneg f₁ h; have hM₂ := supNormIcc_nonneg f₂ h
  have hD₁ := supNormIcc_nonneg (deriv f₁) h; have hD₂ := supNormIcc_nonneg (deriv f₂) h
  set C := (3 / 4 : ℝ) * M₁ * D₂ * ‖ad H₁ H₂‖ + (7 / 8 : ℝ) * D₁ * M₂ * ‖ad H₁ H₂‖ +
    (9 / 8 : ℝ) * M₁ ^ 2 * M₂ * ‖ad H₁ (ad H₁ H₂)‖ +
    (1 / 4 : ℝ) * M₁ * M₂ ^ 2 * ‖ad H₂ (ad H₂ H₁)‖
  rw [error_rep_gen2 hf₁ hf₂ H₁ H₂ hh]
  have hint : ‖∫ s in (0 : ℝ)..h,
      exactPropagator f₁ f₂ H₁ H₂ h s *
        NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) *
        errorKernelGen2 f₁ f₂ H₁ H₂ s *
        NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
        NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..(s / 2), f₁ u : ℝ) : ℂ)) • H₁)‖ ≤
      C * (h ^ 3 / 3) := norm_integral_le_sq hh fun s hs ↦ by
    have hUL : exactPropagator f₁ f₂ H₁ H₂ h s *
        NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) ∈
        unitary (E →L[ℂ] E) :=
      (unitary (E →L[ℂ] E)).mul_mem (exactPropagator_mem_unitary hf1_c hf2_c hH₁ hH₂ h s)
        (exp_neg_I_smul_mem_unitary hH₁ _)
    have hUR : NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
        NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..(s / 2), f₁ u : ℝ) : ℂ)) • H₁) ∈
        unitary (E →L[ℂ] E) :=
      (unitary (E →L[ℂ] E)).mul_mem (exp_neg_I_smul_mem_unitary hH₂ _)
        (exp_neg_I_smul_mem_unitary hH₁ _)
    rw [mul_assoc _ (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂)),
      CStarRing.norm_mul_mem_unitary _ hUR, CStarRing.norm_mem_unitary_mul _ hUL,
      errorKernelGen2_apply]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) h := ⟨le_rfl, hh⟩
    have hs2_mem : s / 2 ∈ Set.Icc (0 : ℝ) h := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht1 : ‖-(((s / 2) * f₁ 0 * (∫ u in (0 : ℝ)..s, deriv f₂ u) : ℝ) : ℂ) • ad H₁ H₂‖ ≤
        (1 / 2 : ℝ) * M₁ * D₂ * ‖ad H₁ H₂‖ * s ^ 2 := by
      rw [neg_smul, norm_neg, norm_ofReal_smul_op, abs_mul, abs_mul,
        abs_of_nonneg (by linarith [hs.1] : 0 ≤ s / 2)]
      have hf10 : |f₁ 0| ≤ M₁ := abs_le_supNormIcc hf1_c.continuousOn h0_mem
      have hint2 : |∫ u in (0 : ℝ)..s, deriv f₂ u| ≤ D₂ * s := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_const (C := D₂) hs.1 fun u hu ↦ ?_).trans_eq (by ring)
        rw [Real.norm_eq_abs]; exact abs_le_supNormIcc hdf2_c.continuousOn ⟨hu.1, hu.2.trans hs.2⟩
      have hmul : s / 2 * |f₁ 0| * |∫ u in (0 : ℝ)..s, deriv f₂ u| ≤ s / 2 * M₁ * (D₂ * s) := by
        have hs2 : 0 ≤ s / 2 := by linarith [hs.1]
        have hpos : 0 ≤ s / 2 * M₁ := mul_nonneg hs2 hM₁
        gcongr
      calc _ ≤ (s / 2 * M₁ * (D₂ * s)) * ‖ad H₁ H₂‖ :=
            mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
        _ = _ := by ring
    have ht2 : ‖(((s / 4) * f₂ 0 * (∫ u in (0 : ℝ)..s, deriv f₁ (u / 2)) : ℝ) : ℂ) •
        ad H₁ H₂‖ ≤ (1 / 4 : ℝ) * D₁ * M₂ * ‖ad H₁ H₂‖ * s ^ 2 := by
      rw [norm_ofReal_smul_op, abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.1] : 0 ≤ s / 4)]
      have hf20 : |f₂ 0| ≤ M₂ := abs_le_supNormIcc hf2_c.continuousOn h0_mem
      have hint1 : |∫ u in (0 : ℝ)..s, deriv f₁ (u / 2)| ≤ D₁ * s := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_const (C := D₁) hs.1 fun u hu ↦ ?_).trans_eq (by ring)
        rw [Real.norm_eq_abs]
        exact abs_le_supNormIcc hdf1_c.continuousOn (t := u / 2)
          ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
      have hmul : s / 4 * |f₂ 0| * |∫ u in (0 : ℝ)..s, deriv f₁ (u / 2)| ≤
          s / 4 * M₂ * (D₁ * s) := by
        have hs4 : 0 ≤ s / 4 := by linarith [hs.1]
        have hpos : 0 ≤ s / 4 * M₂ := mul_nonneg hs4 hM₂
        gcongr
      calc _ ≤ (s / 4 * M₂ * (D₁ * s)) * ‖ad H₁ H₂‖ :=
            mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
        _ = _ := by ring
    have ht3 : ‖(f₂ s : ℂ) • (∫ u in (0 : ℝ)..s,
        (((deriv f₁ u - (1 / 4 : ℝ) * deriv f₁ (u / 2)) * (s - u) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((∫ v in (u / 2)..u, f₁ v : ℝ) : ℂ)) • H₁) *
            ad H₁ H₂ *
            NormedSpace.exp (-(Complex.I * ((∫ v in (u / 2)..u, f₁ v : ℝ) : ℂ)) • H₁)))‖ ≤
        (5 / 8 : ℝ) * D₁ * M₂ * ‖ad H₁ H₂‖ * s ^ 2 := by
      rw [norm_ofReal_smul_op]
      have hf2s := abs_le_supNormIcc hf2_c.continuousOn hs
      have hbd : ‖∫ u in (0 : ℝ)..s,
          (((deriv f₁ u - (1 / 4 : ℝ) * deriv f₁ (u / 2)) * (s - u) : ℝ) : ℂ) •
            (NormedSpace.exp ((Complex.I * ((∫ v in (u / 2)..u, f₁ v : ℝ) : ℂ)) • H₁) *
              ad H₁ H₂ *
              NormedSpace.exp (-(Complex.I * ((∫ v in (u / 2)..u, f₁ v : ℝ) : ℂ)) • H₁))‖ ≤
          ((5 / 4 : ℝ) * D₁ * ‖ad H₁ H₂‖) * (s ^ 2 / 2) :=
        norm_integral_le_sub hs.1 fun u hu ↦ by
          rw [norm_ofReal_smul_op, norm_exp_I_smul_conj hH₁, abs_mul,
            abs_of_nonneg (sub_nonneg.mpr hu.2)]
          have h1 : |deriv f₁ u| ≤ D₁ :=
            abs_le_supNormIcc hdf1_c.continuousOn ⟨hu.1, hu.2.trans hs.2⟩
          have h2 : |deriv f₁ (u / 2)| ≤ D₁ := abs_le_supNormIcc hdf1_c.continuousOn (t := u / 2)
            ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
          have hc : |deriv f₁ u - (1 / 4 : ℝ) * deriv f₁ (u / 2)| ≤ (5 / 4 : ℝ) * D₁ := by
            have := abs_sub (deriv f₁ u) ((1 / 4 : ℝ) * deriv f₁ (u / 2))
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)] at this
            linarith
          calc _ ≤ ((5 / 4 : ℝ) * D₁) * (s - u) * ‖ad H₁ H₂‖ := by gcongr; exact sub_nonneg.mpr hu.2
            _ = _ := by ring
      calc _ ≤ M₂ * ((5 / 4 : ℝ) * D₁ * ‖ad H₁ H₂‖ * (s ^ 2 / 2)) :=
            mul_le_mul hf2s hbd (norm_nonneg _) hM₂
        _ = _ := by ring
    have ht4 : ‖(((1 / 2 : ℝ) * f₁ (s / 2) : ℝ) : ℂ) • (∫ u in (0 : ℝ)..s,
        ((deriv f₂ u * (s - u) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ v in (0 : ℝ)..u, f₂ v : ℝ) : ℂ)) • H₂) *
            ad H₁ H₂ *
            NormedSpace.exp ((Complex.I * ((∫ v in (0 : ℝ)..u, f₂ v : ℝ) : ℂ)) • H₂)))‖ ≤
        (1 / 4 : ℝ) * M₁ * D₂ * ‖ad H₁ H₂‖ * s ^ 2 := by
      rw [norm_ofReal_smul_op, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have hf1s2 := abs_le_supNormIcc hf1_c.continuousOn hs2_mem
      have hbd : ‖∫ u in (0 : ℝ)..s, ((deriv f₂ u * (s - u) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ v in (0 : ℝ)..u, f₂ v : ℝ) : ℂ)) • H₂) *
            ad H₁ H₂ *
            NormedSpace.exp ((Complex.I * ((∫ v in (0 : ℝ)..u, f₂ v : ℝ) : ℂ)) • H₂))‖ ≤
          (D₂ * ‖ad H₁ H₂‖) * (s ^ 2 / 2) :=
        norm_integral_le_sub hs.1 fun u hu ↦ by
          rw [norm_ofReal_smul_op, norm_expConj_neg_eq hH₂, abs_mul,
            abs_of_nonneg (sub_nonneg.mpr hu.2)]
          have h2 := abs_le_supNormIcc hdf2_c.continuousOn ⟨hu.1, hu.2.trans hs.2⟩
          calc _ ≤ D₂ * (s - u) * ‖ad H₁ H₂‖ := by gcongr; exact sub_nonneg.mpr hu.2
            _ = _ := by ring
      calc _ ≤ ((1 / 2 : ℝ) * M₁) * (D₂ * ‖ad H₁ H₂‖ * (s ^ 2 / 2)) :=
            mul_le_mul (by linarith) hbd (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have ht5 : ‖(Complex.I * (f₂ s : ℂ)) • (∫ u in (0 : ℝ)..s,
        (((f₁ u - (1 / 2 : ℝ) * f₁ (u / 2)) ^ 2 * (s - u) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((∫ v in (u / 2)..u, f₁ v : ℝ) : ℂ)) • H₁) *
            ad H₁ (ad H₁ H₂) *
            NormedSpace.exp (-(Complex.I * ((∫ v in (u / 2)..u, f₁ v : ℝ) : ℂ)) • H₁)))‖ ≤
        (9 / 8 : ℝ) * M₁ ^ 2 * M₂ * ‖ad H₁ (ad H₁ H₂)‖ * s ^ 2 := by
      rw [norm_I_mul_ofReal_smul_op]
      have hf2s := abs_le_supNormIcc hf2_c.continuousOn hs
      have hbd : ‖∫ u in (0 : ℝ)..s,
          (((f₁ u - (1 / 2 : ℝ) * f₁ (u / 2)) ^ 2 * (s - u) : ℝ) : ℂ) •
            (NormedSpace.exp ((Complex.I * ((∫ v in (u / 2)..u, f₁ v : ℝ) : ℂ)) • H₁) *
              ad H₁ (ad H₁ H₂) *
              NormedSpace.exp (-(Complex.I * ((∫ v in (u / 2)..u, f₁ v : ℝ) : ℂ)) • H₁))‖ ≤
          ((9 / 4 : ℝ) * M₁ ^ 2 * ‖ad H₁ (ad H₁ H₂)‖) * (s ^ 2 / 2) :=
        norm_integral_le_sub hs.1 fun u hu ↦ by
          rw [norm_ofReal_smul_op, norm_exp_I_smul_conj hH₁, abs_mul,
            abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sub_nonneg.mpr hu.2)]
          have h1 : |f₁ u| ≤ M₁ := abs_le_supNormIcc hf1_c.continuousOn ⟨hu.1, hu.2.trans hs.2⟩
          have h2 : |f₁ (u / 2)| ≤ M₁ := abs_le_supNormIcc hf1_c.continuousOn (t := u / 2)
            ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
          have hc : |f₁ u - (1 / 2 : ℝ) * f₁ (u / 2)| ≤ (3 / 2 : ℝ) * M₁ := by
            have := abs_sub (f₁ u) ((1 / 2 : ℝ) * f₁ (u / 2))
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at this
            linarith
          have hsq : (f₁ u - (1 / 2 : ℝ) * f₁ (u / 2)) ^ 2 ≤ (9 / 4 : ℝ) * M₁ ^ 2 := by
            nlinarith [abs_le.mp hc]
          calc _ ≤ ((9 / 4 : ℝ) * M₁ ^ 2) * (s - u) * ‖ad H₁ (ad H₁ H₂)‖ := by
                gcongr; exact sub_nonneg.mpr hu.2
            _ = _ := by ring
      calc _ ≤ M₂ * ((9 / 4 : ℝ) * M₁ ^ 2 * ‖ad H₁ (ad H₁ H₂)‖ * (s ^ 2 / 2)) :=
            mul_le_mul hf2s hbd (norm_nonneg _) hM₂
        _ = _ := by ring
    have ht6 : ‖(Complex.I * (((1 / 2 : ℝ) * f₁ (s / 2) : ℝ) : ℂ)) • (∫ u in (0 : ℝ)..s,
        ((f₂ u ^ 2 * (s - u) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ v in (0 : ℝ)..u, f₂ v : ℝ) : ℂ)) • H₂) *
            ad H₂ (ad H₂ H₁) *
            NormedSpace.exp ((Complex.I * ((∫ v in (0 : ℝ)..u, f₂ v : ℝ) : ℂ)) • H₂)))‖ ≤
        (1 / 4 : ℝ) * M₁ * M₂ ^ 2 * ‖ad H₂ (ad H₂ H₁)‖ * s ^ 2 := by
      rw [norm_I_mul_ofReal_smul_op, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have hf1s2 := abs_le_supNormIcc hf1_c.continuousOn hs2_mem
      have hbd : ‖∫ u in (0 : ℝ)..s, ((f₂ u ^ 2 * (s - u) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ v in (0 : ℝ)..u, f₂ v : ℝ) : ℂ)) • H₂) *
            ad H₂ (ad H₂ H₁) *
            NormedSpace.exp ((Complex.I * ((∫ v in (0 : ℝ)..u, f₂ v : ℝ) : ℂ)) • H₂))‖ ≤
          (M₂ ^ 2 * ‖ad H₂ (ad H₂ H₁)‖) * (s ^ 2 / 2) :=
        norm_integral_le_sub hs.1 fun u hu ↦ by
          rw [norm_ofReal_smul_op, norm_expConj_neg_eq hH₂, abs_mul,
            abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sub_nonneg.mpr hu.2)]
          have h2 := abs_le_supNormIcc hf2_c.continuousOn ⟨hu.1, hu.2.trans hs.2⟩
          have hsq : f₂ u ^ 2 ≤ M₂ ^ 2 := by
            rwa [← sq_abs (f₂ u), sq_le_sq, abs_of_nonneg (abs_nonneg _), abs_of_nonneg hM₂]
          calc _ ≤ M₂ ^ 2 * (s - u) * ‖ad H₂ (ad H₂ H₁)‖ := by gcongr; exact sub_nonneg.mpr hu.2
            _ = _ := by ring
      calc _ ≤ ((1 / 2 : ℝ) * M₁) * (M₂ ^ 2 * ‖ad H₂ (ad H₂ H₁)‖ * (s ^ 2 / 2)) :=
            mul_le_mul (by linarith) hbd (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have htri : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : E →L[ℂ] E,
        ‖a₁ + a₂ - a₃ + a₄ - a₅ + a₆‖ ≤
          ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := fun a₁ a₂ a₃ a₄ a₅ a₆ ↦ by
      linarith [norm_add_le (a₁ + a₂ - a₃ + a₄ - a₅) a₆, norm_sub_le (a₁ + a₂ - a₃ + a₄) a₅,
        norm_add_le (a₁ + a₂ - a₃) a₄, norm_sub_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
    refine (htri _ _ _ _ _ _).trans ?_
    calc _ ≤ (1 / 2 : ℝ) * M₁ * D₂ * ‖ad H₁ H₂‖ * s ^ 2 +
          (1 / 4 : ℝ) * D₁ * M₂ * ‖ad H₁ H₂‖ * s ^ 2 +
          (5 / 8 : ℝ) * D₁ * M₂ * ‖ad H₁ H₂‖ * s ^ 2 +
          (1 / 4 : ℝ) * M₁ * D₂ * ‖ad H₁ H₂‖ * s ^ 2 +
          (9 / 8 : ℝ) * M₁ ^ 2 * M₂ * ‖ad H₁ (ad H₁ H₂)‖ * s ^ 2 +
          (1 / 4 : ℝ) * M₁ * M₂ ^ 2 * ‖ad H₂ (ad H₂ H₁)‖ * s ^ 2 := by linarith
      _ = C * s ^ 2 := by simp only [C]; ring
  have hle : C / 3 ≤ alphaGen2 f₁ f₂ H₁ H₂ h := by
    simp only [C, M₁, M₂, D₁, D₂, alphaGen2_apply]
    have : 0 ≤ supNormIcc f₁ h * supNormIcc (deriv f₂) h * ‖ad H₁ H₂‖ := by positivity
    have : 0 ≤ supNormIcc (deriv f₁) h * supNormIcc f₂ h * ‖ad H₁ H₂‖ := by positivity
    linarith
  calc _ ≤ C * (h ^ 3 / 3) := hint
    _ = (C / 3) * h ^ 3 := by ring
    _ ≤ alphaGen2 f₁ f₂ H₁ H₂ h * h ^ 3 := mul_le_mul_of_nonneg_right hle (pow_nonneg hh 3)

/-- **Local operator-norm error bounds for all four Trotter schemes**
(, `main.tex:502-565`). -/
theorem error_trotterstep {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) {h : ℝ} (hh : 0 ≤ h) :
    ‖stdTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0‖ ≤
        alphaStd1 f₁ f₂ H₁ H₂ h * h ^ 2 + betaStd1 f₁ f₂ H₁ H₂ h * h ^ 3 ∧
      ‖genTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0‖ ≤
        alphaGen1 f₁ f₂ H₁ H₂ h * h ^ 2 ∧
      ‖stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0‖ ≤
        alphaStd2 f₁ f₂ H₁ H₂ h * h ^ 3 + betaStd2 f₁ f₂ H₁ H₂ h * h ^ 4 +
          gammaStd2 f₁ f₂ H₁ H₂ h * h ^ 5 ∧
      ‖genTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0‖ ≤
        alphaGen2 f₁ f₂ H₁ H₂ h * h ^ 3 :=
  ⟨error_trotterstep_std1 (hf₁.of_le (by decide)) (hf₂.of_le (by decide)) hH₁ hH₂ hh,
    error_trotterstep_gen1 hf₁.continuous hf₂.continuous hH₁ hH₂ hh,
    error_trotterstep_std2 hf₁ hf₂ hH₁ hH₂ hh,
    error_trotterstep_gen2 (hf₁.of_le (by decide)) (hf₂.of_le (by decide)) hH₁ hH₂ hh⟩

end LocalBounds

/-! ### Global Operator-Norm Error Bounds -/

section GlobalBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma grid_step_bounds {T : ℝ} (hT : 0 ≤ T) {L l : ℕ} (hL : 0 < L) (hl : l < L) :
    0 ≤ (l : ℝ) * T / (L : ℝ) ∧
      0 ≤ T / (L : ℝ) ∧
      (l : ℝ) * T / (L : ℝ) + T / (L : ℝ) = ((l + 1 : ℕ) : ℝ) * T / (L : ℝ) ∧
      (l : ℝ) * T / (L : ℝ) + T / (L : ℝ) ≤ T := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hadd : (l : ℝ) * T / (L : ℝ) + T / (L : ℝ) = ((l + 1 : ℕ) : ℝ) * T / (L : ℝ) := by
    push_cast; ring
  have hle : ((l + 1 : ℕ) : ℝ) * T / (L : ℝ) ≤ T := by
    rw [div_le_iff₀ hLpos, mul_comm T (L : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hT
  exact ⟨by positivity, by positivity, hadd, hadd ▸ hle⟩

/-- **Global operator-norm error bound for the first-order standard Trotter formula**
(, eq. (1)). -/
theorem operator_norm_bound_std1 {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂)
    {T : ℝ} (hT : 0 ≤ T) {L : ℕ} (hL : 0 < L) :
    ‖discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
      alphaStd1 f₁ f₂ H₁ H₂ T * (T ^ 2 / (L : ℝ)) +
        betaStd1 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [← discretePropagator_exactPropagator hf₁.continuous hf₂.continuous H₁ H₂ hL.ne' T]
  set h := T / (L : ℝ)
  refine (norm_discretePropagator_sub_le_of_forall (L := L) (T := T)
    (η := alphaStd1 f₁ f₂ H₁ H₂ T * h ^ 2 + betaStd1 f₁ f₂ H₁ H₂ T * h ^ 3)
    (fun _ _ ↦ stdTrotter1_mem_unitary f₁ f₂ hH₁ hH₂ _ _)
    (fun _ _ ↦ exactPropagator_mem_unitary hf₁.continuous hf₂.continuous hH₁ hH₂ _ _)
    fun l hl ↦ ?_).trans_eq (by simp only [h]; field_simp)
  obtain ⟨ha, hh, hadd, haT⟩ := grid_step_bounds hT hL hl
  set a := (l : ℝ) * T / (L : ℝ)
  rw [← hadd, ← stdTrotter1_shift f₁ f₂ H₁ H₂ a h,
    ← exactPropagator_shift hf₁.continuous hf₂.continuous H₁ H₂ a hh]
  have hs₁ : ContDiff ℝ 1 (fun τ ↦ f₁ (a + τ)) :=
    hf₁.comp (contDiff_const (c := a) |>.add contDiff_id)
  have hs₂ : ContDiff ℝ 1 (fun τ ↦ f₂ (a + τ)) :=
    hf₂.comp (contDiff_const (c := a) |>.add contDiff_id)
  exact (error_trotterstep_std1 hs₁ hs₂ hH₁ hH₂ hh).trans
    (add_le_add (mul_le_mul_of_nonneg_right (alphaStd1_shift_le hf₁ hf₂ H₁ H₂ ha haT)
      (pow_nonneg hh 2))
      (mul_le_mul_of_nonneg_right (betaStd1_shift_le hf₁.continuous hf₂ H₁ H₂ ha haT)
        (pow_nonneg hh 3)))

/-- **Global operator-norm error bound for the first-order generalized Trotter formula**
(, eq. (2)). -/
theorem operator_norm_bound_gen1 {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂)
    {T : ℝ} (hT : 0 ≤ T) {L : ℕ} (hL : 0 < L) :
    ‖discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
      alphaGen1 f₁ f₂ H₁ H₂ T * (T ^ 2 / (L : ℝ)) := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [← discretePropagator_exactPropagator hf₁ hf₂ H₁ H₂ hL.ne' T]
  set h := T / (L : ℝ)
  refine (norm_discretePropagator_sub_le_of_forall (L := L) (T := T)
    (η := alphaGen1 f₁ f₂ H₁ H₂ T * h ^ 2)
    (fun _ _ ↦ genTrotter1_mem_unitary f₁ f₂ hH₁ hH₂ _ _)
    (fun _ _ ↦ exactPropagator_mem_unitary hf₁ hf₂ hH₁ hH₂ _ _)
    fun l hl ↦ ?_).trans_eq (by simp only [h]; field_simp)
  obtain ⟨ha, hh, hadd, haT⟩ := grid_step_bounds hT hL hl
  set a := (l : ℝ) * T / (L : ℝ)
  rw [← hadd, ← genTrotter1_shift f₁ f₂ H₁ H₂ a h,
    ← exactPropagator_shift hf₁ hf₂ H₁ H₂ a hh]
  have hs₁ : Continuous (fun τ ↦ f₁ (a + τ)) :=
    hf₁.comp ((continuous_const (y := a)).add continuous_id)
  have hs₂ : Continuous (fun τ ↦ f₂ (a + τ)) :=
    hf₂.comp ((continuous_const (y := a)).add continuous_id)
  exact (error_trotterstep_gen1 hs₁ hs₂ hH₁ hH₂ hh).trans
    (mul_le_mul_of_nonneg_right (alphaGen1_shift_le hf₁ hf₂ H₁ H₂ ha haT) (pow_nonneg hh 2))

/-- **Global operator-norm error bound for the second-order standard Trotter formula**
(, eq. (3)). -/
theorem operator_norm_bound_std2 {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂)
    {T : ℝ} (hT : 0 ≤ T) {L : ℕ} (hL : 0 < L) :
    ‖discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
      alphaStd2 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) +
        betaStd2 f₁ f₂ H₁ H₂ T * (T ^ 4 / (L : ℝ) ^ 3) +
        gammaStd2 f₁ f₂ H₁ H₂ T * (T ^ 5 / (L : ℝ) ^ 4) := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [← discretePropagator_exactPropagator hf₁.continuous hf₂.continuous H₁ H₂ hL.ne' T]
  set h := T / (L : ℝ)
  refine (norm_discretePropagator_sub_le_of_forall (L := L) (T := T)
    (η := alphaStd2 f₁ f₂ H₁ H₂ T * h ^ 3 + betaStd2 f₁ f₂ H₁ H₂ T * h ^ 4 +
      gammaStd2 f₁ f₂ H₁ H₂ T * h ^ 5)
    (fun _ _ ↦ stdTrotter2_mem_unitary f₁ f₂ hH₁ hH₂ _ _)
    (fun _ _ ↦ exactPropagator_mem_unitary hf₁.continuous hf₂.continuous hH₁ hH₂ _ _)
    fun l hl ↦ ?_).trans_eq (by simp only [h]; field_simp)
  obtain ⟨ha, hh, hadd, haT⟩ := grid_step_bounds hT hL hl
  set a := (l : ℝ) * T / (L : ℝ)
  rw [← hadd, ← stdTrotter2_shift f₁ f₂ H₁ H₂ a h,
    ← exactPropagator_shift hf₁.continuous hf₂.continuous H₁ H₂ a hh]
  have hs₁ : ContDiff ℝ 2 (fun τ ↦ f₁ (a + τ)) :=
    hf₁.comp (contDiff_const (c := a) |>.add contDiff_id)
  have hs₂ : ContDiff ℝ 2 (fun τ ↦ f₂ (a + τ)) :=
    hf₂.comp (contDiff_const (c := a) |>.add contDiff_id)
  exact (error_trotterstep_std2 hs₁ hs₂ hH₁ hH₂ hh).trans
    (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (alphaStd2_shift_le hf₁ hf₂ H₁ H₂ ha haT) (pow_nonneg hh 3))
      (mul_le_mul_of_nonneg_right (betaStd2_shift_le hf₁ hf₂ H₁ H₂ ha haT) (pow_nonneg hh 4)))
      (mul_le_mul_of_nonneg_right
        (gammaStd2_shift_le (hf₁.of_le (by decide)) (hf₂.of_le (by decide)) H₁ H₂ ha haT)
        (pow_nonneg hh 5)))

/-- **Global operator-norm error bound for the second-order generalized Trotter formula**
(, eq. (4)). -/
theorem operator_norm_bound_gen2 {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂)
    {T : ℝ} (hT : 0 ≤ T) {L : ℕ} (hL : 0 < L) :
    ‖discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
      alphaGen2 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [← discretePropagator_exactPropagator hf₁.continuous hf₂.continuous H₁ H₂ hL.ne' T]
  set h := T / (L : ℝ)
  refine (norm_discretePropagator_sub_le_of_forall (L := L) (T := T)
    (η := alphaGen2 f₁ f₂ H₁ H₂ T * h ^ 3)
    (fun _ _ ↦ genTrotter2_mem_unitary f₁ f₂ hH₁ hH₂ _ _)
    (fun _ _ ↦ exactPropagator_mem_unitary hf₁.continuous hf₂.continuous hH₁ hH₂ _ _)
    fun l hl ↦ ?_).trans_eq (by simp only [h]; field_simp)
  obtain ⟨ha, hh, hadd, haT⟩ := grid_step_bounds hT hL hl
  set a := (l : ℝ) * T / (L : ℝ)
  rw [← hadd, ← genTrotter2_shift f₁ f₂ H₁ H₂ a h,
    ← exactPropagator_shift hf₁.continuous hf₂.continuous H₁ H₂ a hh]
  have hs₁ : ContDiff ℝ 1 (fun τ ↦ f₁ (a + τ)) :=
    hf₁.comp (contDiff_const (c := a) |>.add contDiff_id)
  have hs₂ : ContDiff ℝ 1 (fun τ ↦ f₂ (a + τ)) :=
    hf₂.comp (contDiff_const (c := a) |>.add contDiff_id)
  exact (error_trotterstep_gen2 hs₁ hs₂ hH₁ hH₂ hh).trans
    (mul_le_mul_of_nonneg_right (alphaGen2_shift_le hf₁ hf₂ H₁ H₂ ha haT) (pow_nonneg hh 3))

/-- **Global operator-norm error bounds for all four Trotter schemes**
(, `main.tex:575-584`). -/
theorem operator_norm_bound {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂)
    {T : ℝ} (hT : 0 ≤ T) {L : ℕ} (hL : 0 < L) :
    ‖discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
        alphaStd1 f₁ f₂ H₁ H₂ T * (T ^ 2 / (L : ℝ)) +
          betaStd1 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) ∧
      ‖discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
        alphaGen1 f₁ f₂ H₁ H₂ T * (T ^ 2 / (L : ℝ)) ∧
      ‖discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
        alphaStd2 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) +
          betaStd2 f₁ f₂ H₁ H₂ T * (T ^ 4 / (L : ℝ) ^ 3) +
          gammaStd2 f₁ f₂ H₁ H₂ T * (T ^ 5 / (L : ℝ) ^ 4) ∧
      ‖discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
        alphaGen2 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) :=
  ⟨operator_norm_bound_std1 (hf₁.of_le (by decide)) (hf₂.of_le (by decide)) hH₁ hH₂ hT hL,
    operator_norm_bound_gen1 hf₁.continuous hf₂.continuous hH₁ hH₂ hT hL,
    operator_norm_bound_std2 hf₁ hf₂ hH₁ hH₂ hT hL,
    operator_norm_bound_gen2 (hf₁.of_le (by decide)) (hf₂.of_le (by decide)) hH₁ hH₂ hT hL⟩

end GlobalBounds

end Papers.arxiv_2012_13105
