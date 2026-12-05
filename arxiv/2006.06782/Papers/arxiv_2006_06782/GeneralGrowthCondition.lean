/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import Papers.arxiv_2006_06782.Robustness

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# General Growth Condition, Variance Bounds, and Robust Linear Convergence

Formalization of the first half of Appendix `\label{appendix:variance-reduction}`
(`lines 1544–1649`) of Chen–Kolar: the General Growth Condition (`SatisfiesGGC`),
non-tautology witnesses, weighted variance unrolling bounds, counterexamples to printed variance
and rate omissions, finite-sum component cocoercivity, and robust linear convergence under
`SatisfiesGGC`.

## Main declarations

- **General Growth Condition**: `SatisfiesGGC`, `satisfiesGGC_def`,
  `satisfiesGGC_iff`, `ggc_exists_nontrivial_satisfiesGGC`,
  `ggc_exists_nontrivial_not_satisfiesGGC`.
- **Weighted variance bounds & errata**: `ggc_weighted_lyapunov_sum_shifted_le`,
  `ggc_weighted_variance_le_of_rho`, `ggc_weighted_variance_le`,
  `ggc_weighted_variance_le_of_init_zero`,
  `SatisfiesGGC.weighted_variance_le`,
  `ggc_exists_counterexample_omitted_init_table`,
  `ggc_exists_counterexample_unshifted_step_cond`.
- **Robust convergence under GGC**: `ggc_finiteSum_grad_sub_sq_le`,
  `ggc_combined_lyapunov_step_le_of_rho`, `ggc_expected_energy_le_of_rho`,
  `ggc_combined_lyapunov_step_le`, `ggc_expected_energy_le`,
  `ggc_expected_energy_le_of_init_zero`.

## Source correspondence

Read against `main.tex`,
Section `\label{appendix:variance-reduction}`:
- `\eqref{eq:GGC-1}`, `\eqref{eq:GGC-2}` (`lines 1561–1576`): `SatisfiesGGC`,
  `ggc_exists_nontrivial_satisfiesGGC`,
  `ggc_exists_nontrivial_not_satisfiesGGC`.
- `\label{prop:var-bound}`, `\eqref{eq:variance}` (`lines 1579–1599`):
  `ggc_weighted_variance_le`, `ggc_weighted_variance_le_of_init_zero`,
  `SatisfiesGGC.weighted_variance_le`,
  `ggc_exists_counterexample_omitted_init_table`,
  `ggc_exists_counterexample_unshifted_step_cond`.
- `\label{thm:conv-ggc}`, `\eqref{eq:proof-fi}` (`lines 1603–1649`):
  `ggc_finiteSum_grad_sub_sq_le`, `ggc_combined_lyapunov_step_le`,
  `ggc_expected_energy_le`, `ggc_expected_energy_le_of_init_zero`.

## Formalization notes

1. **`main.tex` lines 1584, 1591, 1614 (`\label{prop:var-bound}`, `\label{thm:conv-ggc}`)**:
   line 1584 omits `1 / n` before `∑_{i=1}^n`, and lines 1584, 1591, and 1614 omit the initial
   auxiliary error `𝒱 0` (nonzero whenever the initial table or snapshot differs from `x_star`).
   Refuted by `ggc_exists_counterexample_omitted_init_table` and repaired in
   `ggc_weighted_variance_le` and `ggc_expected_energy_le`. In addition,
   `ggc_exists_counterexample_unshifted_step_cond` shows that the weaker condition
   `1 - r ≤ ρ * (1 - r / 2)` requires `2 * c_2 / (ρ * r)` rather than `2 * c_2 / r`, while
   `1 - r / 2 ≤ ρ` (implied by `(1 + r / 2)⁻¹ ≤ ρ`) gives the exact `2 * c_2 / r` bound.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2006_06782

/-! ### Section 1: General Growth Condition and Non-Tautology Witnesses -/

section GeneralGrowthCondition

variable {Ω E : Type*} [m0 : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- General Growth Condition (GGC) for a filtered stochastic gradient error `ε` on a finite-sum
problem with `0 < n` components `g_comp : Fin n → E → E` around a reference point `x_star` along an
adapted iterate sequence `ζ : ℕ → Ω → E`, with auxiliary Lyapunov sequence `𝒱 : ℕ → ℝ` and
constants `(c_1, c_2, r)` (`0 ≤ c_1`, `0 ≤ c_2`, `0 < r ≤ 1`): `IsFilteredZeroMeanNoise μ 𝒢 ζ ε`
holds, and at every step `k : ℕ`, component gradient squared differences are integrable,
`0 ≤ 𝒱 k`,
`∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤
  (c_1 / n) * ∑ i, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ + 𝒱 k`, and
`𝒱 (k + 1) ≤ (c_2 / n) * ∑ i, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ + (1 - r) * 𝒱 k`. -/
def SatisfiesGGC (μ : Measure Ω) (𝒢 : Filtration ℕ m0) {n : ℕ} (g_comp : Fin n → E → E)
    (x_star : E) (ζ : ℕ → Ω → E) (ε : ℕ → E → Ω → E) (𝒱 : ℕ → ℝ) (c_1 c_2 r : ℝ) : Prop :=
  0 < n ∧ 0 ≤ c_1 ∧ 0 ≤ c_2 ∧ 0 < r ∧ r ≤ 1 ∧
    IsFilteredZeroMeanNoise μ 𝒢 ζ ε ∧
    ∀ k : ℕ,
      (∀ i : Fin n, Integrable (fun s ↦ ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2) μ) ∧
      0 ≤ 𝒱 k ∧
      ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤
        (c_1 / (n : ℝ)) * (∑ i : Fin n, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ) +
          𝒱 k ∧
      𝒱 (k + 1) ≤
        (c_2 / (n : ℝ)) * (∑ i : Fin n, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ) +
          (1 - r) * 𝒱 k

/-- Defining formula for `SatisfiesGGC`. -/
theorem satisfiesGGC_def (μ : Measure Ω) (𝒢 : Filtration ℕ m0) {n : ℕ} (g_comp : Fin n → E → E)
    (x_star : E) (ζ : ℕ → Ω → E) (ε : ℕ → E → Ω → E) (𝒱 : ℕ → ℝ) (c_1 c_2 r : ℝ) :
    SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r =
      (0 < n ∧ 0 ≤ c_1 ∧ 0 ≤ c_2 ∧ 0 < r ∧ r ≤ 1 ∧
        IsFilteredZeroMeanNoise μ 𝒢 ζ ε ∧
        ∀ k : ℕ,
          (∀ i : Fin n, Integrable (fun s ↦ ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2) μ) ∧
          0 ≤ 𝒱 k ∧
          ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤
            (c_1 / (n : ℝ)) * (∑ i : Fin n, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ) +
              𝒱 k ∧
          𝒱 (k + 1) ≤
            (c_2 / (n : ℝ)) * (∑ i : Fin n, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ) +
              (1 - r) * 𝒱 k) := rfl

@[simp, grind =]
theorem satisfiesGGC_iff {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {n : ℕ} {g_comp : Fin n → E → E}
    {x_star : E} {ζ : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {𝒱 : ℕ → ℝ} {c_1 c_2 r : ℝ} :
    SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r ↔
      0 < n ∧ 0 ≤ c_1 ∧ 0 ≤ c_2 ∧ 0 < r ∧ r ≤ 1 ∧
        IsFilteredZeroMeanNoise μ 𝒢 ζ ε ∧
        ∀ k : ℕ,
          (∀ i : Fin n, Integrable (fun s ↦ ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2) μ) ∧
          0 ≤ 𝒱 k ∧
          ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤
            (c_1 / (n : ℝ)) * (∑ i : Fin n, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ) +
              𝒱 k ∧
          𝒱 (k + 1) ≤
            (c_2 / (n : ℝ)) * (∑ i : Fin n, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ) +
              (1 - r) * 𝒱 k := Iff.rfl

namespace SatisfiesGGC

variable {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {n : ℕ} {g_comp : Fin n → E → E}
  {x_star : E} {ζ : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {𝒱 : ℕ → ℝ} {c_1 c_2 r : ℝ}

/-- Strict positivity `0 < n` of the finite-sum component count. -/
theorem num_pos (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) : 0 < n := h.1
/-- Nonnegativity `0 ≤ c_1` of the direct variance constant. -/
theorem c1_nonneg (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) : 0 ≤ c_1 := h.2.1
/-- Nonnegativity `0 ≤ c_2` of the auxiliary Lyapunov growth constant. -/
theorem c2_nonneg (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) : 0 ≤ c_2 := h.2.2.1
/-- Strict positivity `0 < r` of the auxiliary Lyapunov contraction rate. -/
theorem rate_pos (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) : 0 < r := h.2.2.2.1
/-- Upper bound `r ≤ 1` on the auxiliary Lyapunov contraction rate. -/
theorem rate_le_one (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) : r ≤ 1 := h.2.2.2.2.1
/-- Filtered zero-mean square-integrable oracle property of `ε` along `ζ`. -/
theorem filteredZeroMeanNoise (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) :
    IsFilteredZeroMeanNoise μ 𝒢 ζ ε := h.2.2.2.2.2.1
/-- Integrability of `s ↦ ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2`. -/
theorem integrable_comp_sq (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r)
    (k : ℕ) (i : Fin n) :
    Integrable (fun s ↦ ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2) μ := (h.2.2.2.2.2.2 k).1 i
/-- Nonnegativity `0 ≤ 𝒱 k` of the auxiliary Lyapunov sequence. -/
theorem lyapunov_nonneg (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) (k : ℕ) :
    0 ≤ 𝒱 k := (h.2.2.2.2.2.2 k).2.1
/-- Variance upper bound at step `k`. -/
theorem variance_le (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) (k : ℕ) :
    ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤
      (c_1 / (n : ℝ)) * (∑ i : Fin n, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ) +
        𝒱 k := (h.2.2.2.2.2.2 k).2.2.1
/-- Auxiliary Lyapunov contraction inequality at step `k`. -/
theorem lyapunov_succ_le (h : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) (k : ℕ) :
    𝒱 (k + 1) ≤
      (c_2 / (n : ℝ)) * (∑ i : Fin n, ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ) +
        (1 - r) * 𝒱 k := (h.2.2.2.2.2.2 k).2.2.2

end SatisfiesGGC

end GeneralGrowthCondition
section BoolHelpers

private def rademacherBoolMeasure : @Measure Bool ⊤ :=
  (2⁻¹ : ℝ≥0∞) • (@Measure.dirac Bool ⊤ true + @Measure.dirac Bool ⊤ false)

private lemma isProbabilityMeasure_rademacherBoolMeasure :
    @IsProbabilityMeasure Bool ⊤ rademacherBoolMeasure := by
  let : MeasurableSpace Bool := ⊤
  have hμ_univ : rademacherBoolMeasure univ = 2 * 2⁻¹ := by
    simp [rademacherBoolMeasure, ← two_mul]
  exact ⟨hμ_univ.trans (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)⟩

private lemma bool_eq_indicator_add_ggc {F : Type*} [AddCommMonoid F] (h : Bool → F) :
    h = ({true} : Set Bool).indicator (fun _ ↦ h true) +
      ({false} : Set Bool).indicator (fun _ ↦ h false) := by
  ext b; cases b <;> simp

private lemma stronglyMeasurable_top_bool_ggc {F : Type*} [NormedAddCommGroup F] (h : Bool → F) :
    StronglyMeasurable[⊤] h := by
  have ht : MeasurableSet[⊤] ({true} : Set Bool) := trivial
  have hf : MeasurableSet[⊤] ({false} : Set Bool) := trivial
  exact bool_eq_indicator_add_ggc h ▸ (stronglyMeasurable_const.indicator ht).add
    (stronglyMeasurable_const.indicator hf)

private lemma memLp_two_bool_ggc {F : Type*} [NormedAddCommGroup F] (h : Bool → F) :
    MemLp h 2 rademacherBoolMeasure := by
  let : MeasurableSpace Bool := ⊤
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBoolMeasure
  have ht : MeasurableSet ({true} : Set Bool) := trivial
  have hf : MeasurableSet ({false} : Set Bool) := trivial
  exact bool_eq_indicator_add_ggc h ▸ ((memLp_const (h true)).indicator ht.nullMeasurableSet).add
    ((memLp_const (h false)).indicator hf.nullMeasurableSet)

private lemma integrable_bool_ggc {F : Type*} [NormedAddCommGroup F] (h : Bool → F) :
    Integrable h rademacherBoolMeasure := by
  let : MeasurableSpace Bool := ⊤
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBoolMeasure
  exact (memLp_two_bool_ggc h).integrable one_le_two

private lemma integral_rademacher_bool_ggc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : Bool → F) :
    ∫ b, h b ∂rademacherBoolMeasure = (2⁻¹ : ℝ) • (h true + h false) := by
  let : MeasurableSpace Bool := ⊤
  rw [rademacherBoolMeasure, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp

private def stepFiltrationZero : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq k := match k with | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i' => cases j with
      | zero => exact absurd hij (Nat.not_succ_le_zero i')
      | succ _ => exact le_rfl
  le' _ := le_top

/-- Positive non-vacuity witness for `SatisfiesGGC` on any nontrivial real Banach space `E`: on the
symmetric Rademacher probability space `(Bool, (1 / 2) • (δ_true + δ_false))`, there exist a
filtration `𝒢`, a `2`-component system `g_comp`, adapted iterates `ζ`, filtered zero-mean noise `ε`
with strictly positive variance at step `0`, and a strictly positive auxiliary sequence `𝒱`
satisfying `SatisfiesGGC` with `(c_1, c_2, r) = (1, 1 / 2, 1 / 2)`. -/
theorem ggc_exists_nontrivial_satisfiesGGC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (g_comp : Fin 2 → E → E) (ζ : ℕ → Bool → E) (ε : ℕ → E → Bool → E) (𝒱 : ℕ → ℝ),
      0 < ∫ b, ‖ε 0 (ζ 0 b) b‖ ^ 2 ∂μ ∧ 0 < 𝒱 0 ∧
      SatisfiesGGC μ 𝒢 g_comp 0 ζ ε 𝒱 1 (1 / 2) (1 / 2) := by
  let : MeasurableSpace Bool := ⊤
  have hprob : IsProbabilityMeasure rademacherBoolMeasure :=
    isProbabilityMeasure_rademacherBoolMeasure
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv₀)
  let g_comp : Fin 2 → E → E := fun _ ↦ id
  let ζ : ℕ → Bool → E := fun k _ ↦ (2⁻¹ : ℝ) ^ k • v₀
  let ε : ℕ → E → Bool → E := fun k _ b ↦ match k with | 0 => if b then v₀ else -v₀ | _ + 1 => 0
  let 𝒱 : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ k * ‖v₀‖ ^ 2
  have hε0_eq : ∫ b, ‖ε 0 (ζ 0 b) b‖ ^ 2 ∂rademacherBoolMeasure = ‖v₀‖ ^ 2 := by
    rw [integral_rademacher_bool_ggc]
    change (2⁻¹ : ℝ) * (‖v₀‖ ^ 2 + ‖-v₀‖ ^ 2) = ‖v₀‖ ^ 2
    rw [norm_neg]; ring
  have hnoise : IsFilteredZeroMeanNoise rademacherBoolMeasure stepFiltrationZero ζ ε := by
    rw [isFilteredZeroMeanNoise_iff]
    intro k
    cases k with
    | zero =>
      refine ⟨stronglyMeasurable_const, stronglyMeasurable_top_bool_ggc _,
        memLp_two_bool_ggc _, ?_⟩
      change rademacherBoolMeasure[fun b : Bool ↦ if b then v₀ else -v₀ | ⊥] =ᵐ[_] 0
      rw [condExp_bot, integral_rademacher_bool_ggc]
      simp only [ite_true, Bool.false_eq_true, ite_false, add_neg_cancel, smul_zero]; rfl
    | succ k' =>
      refine ⟨stronglyMeasurable_const, stronglyMeasurable_zero, MemLp.zero, ?_⟩
      change rademacherBoolMeasure[(0 : Bool → E) | stepFiltrationZero (k' + 1)] =ᵐ[_] 0
      rw [condExp_zero]
  refine ⟨rademacherBoolMeasure, hprob, stepFiltrationZero, g_comp, ζ, ε, 𝒱,
    hε0_eq ▸ hv_pos, by simpa [𝒱] using hv_pos,
    by decide, zero_le_one, by norm_num, by norm_num, by norm_num, hnoise, fun k ↦ ?_⟩
  have hsum_comp : ∑ i : Fin 2, ∫ b, ‖g_comp i (ζ k b) - g_comp i 0‖ ^ 2 ∂rademacherBoolMeasure =
      2 * ((4⁻¹ : ℝ) ^ k * ‖v₀‖ ^ 2) := by
    have hterm : ∀ i : Fin 2, ∫ b, ‖g_comp i (ζ k b) - g_comp i 0‖ ^ 2 ∂rademacherBoolMeasure =
        (4⁻¹ : ℝ) ^ k * ‖v₀‖ ^ 2 := fun _ ↦ by
      rw [integral_rademacher_bool_ggc]
      simp only [g_comp, ζ, id_eq, sub_zero, norm_smul, mul_pow, smul_eq_mul]
      rw [Real.norm_of_nonneg (by positivity)]
      have h24 : ((2⁻¹ : ℝ) ^ k) ^ 2 = (4⁻¹ : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h24]; ring
    simp [hterm, two_mul]
  refine ⟨fun _ ↦ integrable_bool_ggc _, by positivity, ?_, ?_⟩
  · cases k with
    | zero => rw [hε0_eq, hsum_comp]; dsimp only [𝒱]; linarith
    | succ k' =>
      have h0 : ∫ b, ‖ε (k' + 1) (ζ (k' + 1) b) b‖ ^ 2 ∂rademacherBoolMeasure = 0 := by simp [ε]
      rw [h0, hsum_comp]; positivity
  · rw [hsum_comp]; dsimp only [𝒱]; rw [pow_succ]
    linarith [show 0 ≤ (4⁻¹ : ℝ) ^ k * ‖v₀‖ ^ 2 by positivity]

/-- Negative non-tautology witness for `SatisfiesGGC` on any nontrivial real Banach space `E`:
a persistent constant-variance zero-mean error along stationary iterates `ζ k = 0` violates
`SatisfiesGGC` for all parameters `𝒱`, `c_1`, `c_2`, and `r`. -/
theorem ggc_exists_nontrivial_not_satisfiesGGC {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (g_comp : Fin 1 → E → E) (ζ : ℕ → Bool → E) (ε : ℕ → E → Bool → E),
      (∀ k, 0 < ∫ b, ‖ε k (ζ k b) b‖ ^ 2 ∂μ) ∧
      ∀ (𝒱 : ℕ → ℝ) (c_1 c_2 r : ℝ),
        ¬ SatisfiesGGC μ 𝒢 g_comp 0 ζ ε 𝒱 c_1 c_2 r := by
  let : MeasurableSpace Bool := ⊤
  have hprob : IsProbabilityMeasure rademacherBoolMeasure :=
    isProbabilityMeasure_rademacherBoolMeasure
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv₀)
  let 𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  let g_comp : Fin 1 → E → E := fun _ ↦ id
  let ζ : ℕ → Bool → E := fun _ _ ↦ 0
  let ε : ℕ → E → Bool → E := fun _ _ b ↦ if b then v₀ else -v₀
  have hvar : ∀ k, ∫ b, ‖ε k (ζ k b) b‖ ^ 2 ∂rademacherBoolMeasure = ‖v₀‖ ^ 2 := fun _ ↦ by
    rw [integral_rademacher_bool_ggc]
    change (2⁻¹ : ℝ) * (‖v₀‖ ^ 2 + ‖-v₀‖ ^ 2) = ‖v₀‖ ^ 2
    rw [norm_neg]; ring
  refine ⟨rademacherBoolMeasure, hprob, 𝒢, g_comp, ζ, ε, fun k ↦ (hvar k) ▸ hv_pos,
    fun 𝒱 c_1 c_2 r hggc ↦ ?_⟩
  have hr_pos : 0 < r := hggc.rate_pos
  have hr_le : r ≤ 1 := hggc.rate_le_one
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 hr_le
  have hlyap : ∀ k : ℕ, 𝒱 k ≤ (1 - r) ^ k * 𝒱 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hggc.lyapunov_succ_le k
      simp only [g_comp, ζ, id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero,
        zero_add] at hstep
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih h1r).trans_eq
        (by rw [pow_succ']; ring))
  have hvar_le : ∀ k : ℕ, ‖v₀‖ ^ 2 ≤ (1 - r) ^ k * 𝒱 0 := fun k ↦ by
    have hv := hggc.variance_le k
    rw [hvar k] at hv
    simp only [g_comp, ζ, id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero, zero_add] at hv
    exact hv.trans (hlyap k)
  have htend : Tendsto (fun k : ℕ ↦ (1 - r) ^ k * 𝒱 0) atTop (𝓝 (0 * 𝒱 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h1r (by linarith)).mul_const (𝒱 0)
  have hle_zero : ‖v₀‖ ^ 2 ≤ 0 * 𝒱 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hvar_le)
  linarith

end BoolHelpers

/-! ### Section 2: Weighted Variance Bounds and Source Discrepancy Counterexamples -/

section VarianceBounds

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ d ∈ Finset.range m, q ^ d ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
  exact (div_le_div_iff_of_pos_right h1q).2 (by linarith [pow_nonneg hq0 m])

private lemma ggc_lyapunov_unroll {c_2 r : ℝ} {D 𝒱 : ℕ → ℝ} (hr1 : r ≤ 1)
    (hstep : ∀ t : ℕ, 𝒱 (t + 1) ≤ c_2 * D t + (1 - r) * 𝒱 t) :
    ∀ t : ℕ, 𝒱 t ≤ (1 - r) ^ t * 𝒱 0 +
      c_2 * ∑ j ∈ Finset.range t, (1 - r) ^ (t - 1 - j) * D j
  | 0 => by simp
  | t + 1 => by
      have ih := ggc_lyapunov_unroll hr1 hstep t
      have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hr1)
      rw [mul_add, ← mul_assoc, ← pow_succ', mul_left_comm (1 - r) c_2, Finset.mul_sum] at hmul
      have hsum_eq : ∑ j ∈ Finset.range (t + 1), (1 - r) ^ (t - j) * D j =
          (∑ j ∈ Finset.range t, (1 - r) * ((1 - r) ^ (t - 1 - j) * D j)) + D t := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjt : j < t := Finset.mem_range.1 hj
        have hsub : t - j = (t - 1 - j) + 1 := by omega
        rw [hsub, pow_succ', mul_assoc]
      calc
        𝒱 (t + 1) ≤ c_2 * D t + (1 - r) * 𝒱 t := hstep t
        _ ≤ c_2 * D t + ((1 - r) ^ (t + 1) * 𝒱 0 +
              c_2 * ∑ j ∈ Finset.range t, (1 - r) * ((1 - r) ^ (t - 1 - j) * D j)) := by linarith
        _ = (1 - r) ^ (t + 1) * 𝒱 0 +
              c_2 * ∑ j ∈ Finset.range (t + 1), (1 - r) ^ (t - j) * D j := by
              simp only [hsum_eq]; ring

private lemma double_sum_shift_eq (s D : ℕ → ℝ) (r : ℝ) :
    ∀ k' : ℕ, ∑ t ∈ Finset.range (k' + 1), ∑ j ∈ Finset.range t,
        (s t * (1 - r) ^ (t - 1 - j)) * D j =
      ∑ j ∈ Finset.range k',
        (∑ d ∈ Finset.range (k' - j), s ((j + 1) + d) * (1 - r) ^ d) * D j
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, double_sum_shift_eq s D r m, Finset.sum_range_succ,
        Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.1 hj
        have hsub1 : m + 1 - j = (m - j) + 1 := by omega
        have hsub2 : m + 1 - 1 - j = m - j := by omega
        rw [hsub1, hsub2, Finset.sum_range_succ, add_mul, show j + 1 + (m - j) = m + 1 by omega]
      · simp

private lemma weight_shift_pow_le {r q : ℝ} {s : ℕ → ℝ} (hr1 : r ≤ 1) (hq : 0 ≤ q)
    (hs : ∀ t : ℕ, s (t + 1) * (1 - r) ≤ s t * q) (j : ℕ) :
    ∀ d : ℕ, s (j + d) * (1 - r) ^ d ≤ s j * q ^ d
  | 0 => by simp
  | d + 1 => by
      have ih := weight_shift_pow_le hr1 hq hs j d
      calc
        s (j + (d + 1)) * (1 - r) ^ (d + 1)
          = (s ((j + d) + 1) * (1 - r)) * (1 - r) ^ d := by rw [← add_assoc, pow_succ']; ring
        _ ≤ (s (j + d) * q) * (1 - r) ^ d :=
              mul_le_mul_of_nonneg_right (hs (j + d)) (pow_nonneg (sub_nonneg.2 hr1) d)
        _ = (s (j + d) * (1 - r) ^ d) * q := by ring
        _ ≤ (s j * q ^ d) * q := mul_le_mul_of_nonneg_right ih hq
        _ = s j * q ^ (d + 1) := by rw [pow_succ]; ring

private lemma ggc_sum_lyapunov_unroll_le {c_2 r : ℝ} {s D 𝒱 : ℕ → ℝ} (hr1 : r ≤ 1)
    (hs0 : ∀ t, 0 ≤ s t) (hstep : ∀ t, 𝒱 (t + 1) ≤ c_2 * D t + (1 - r) * 𝒱 t) (k : ℕ) :
    ∑ t ∈ Finset.range k, s t * 𝒱 t ≤
      (∑ t ∈ Finset.range k, s t * (1 - r) ^ t) * 𝒱 0 +
        c_2 * ∑ t ∈ Finset.range k, ∑ j ∈ Finset.range t,
          (s t * (1 - r) ^ (t - 1 - j)) * D j := by
  have hterm : ∀ t : ℕ, s t * 𝒱 t ≤ (s t * (1 - r) ^ t) * 𝒱 0 +
      c_2 * ∑ j ∈ Finset.range t, (s t * (1 - r) ^ (t - 1 - j)) * D j := fun t ↦ by
    refine (mul_le_mul_of_nonneg_left (ggc_lyapunov_unroll hr1 hstep t) (hs0 t)).trans_eq ?_
    rw [mul_add, ← mul_assoc, mul_left_comm (s t) c_2, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- General weighted Lyapunov sum inequality under `s (t + 1) * (1 - r) ≤ s t * (1 - r / 2)`:
because `𝒱 (t + 1)` depends on `D t` with a one-step lag, `∑_{t < k} s t * 𝒱 t` is bounded by
`(2 * s 0 / r) * 𝒱 0 + (2 * c_2 / r) * ∑_{j < k - 1} s (j + 1) * D j`. -/
theorem ggc_weighted_lyapunov_sum_shifted_le {c_2 r : ℝ} {s D 𝒱 : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hc2 : 0 ≤ c_2) (h𝒱0 : 0 ≤ 𝒱 0)
    (hD : ∀ t, 0 ≤ D t) (hs0 : ∀ t, 0 ≤ s t)
    (hs_step : ∀ t, s (t + 1) * (1 - r) ≤ s t * (1 - r / 2))
    (h𝒱_step : ∀ t, 𝒱 (t + 1) ≤ c_2 * D t + (1 - r) * 𝒱 t) (k : ℕ) :
    ∑ t ∈ Finset.range k, s t * 𝒱 t ≤
      (2 * s 0 / r) * 𝒱 0 +
        ∑ j ∈ Finset.range (k - 1), (2 * c_2 / r) * s (j + 1) * D j := by
  have hgeom_bound : ∀ m : ℕ, ∑ d ∈ Finset.range m, (1 - r / 2) ^ d ≤ 2 / r := fun m ↦ by
    have h := geom_sum_le_inv_one_sub (q := 1 - r / 2) (by linarith) (by linarith) m
    exact h.trans_eq (by field_simp [hr0.ne']; ring)
  have hsum1 := ggc_sum_lyapunov_unroll_le hr1 hs0 h𝒱_step k
  have hq0 : 0 ≤ 1 - r / 2 := by linarith
  have hinit : (∑ t ∈ Finset.range k, s t * (1 - r) ^ t) * 𝒱 0 ≤ (2 * s 0 / r) * 𝒱 0 := by
    have hs_init : ∑ t ∈ Finset.range k, s t * (1 - r) ^ t ≤
        s 0 * ∑ t ∈ Finset.range k, (1 - r / 2) ^ t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦ by simpa using weight_shift_pow_le hr1 hq0 hs_step 0 t
    exact mul_le_mul_of_nonneg_right
      (hs_init.trans ((mul_le_mul_of_nonneg_left (hgeom_bound k) (hs0 0)).trans_eq (by ring))) h𝒱0
  have hdouble : ∑ t ∈ Finset.range k, ∑ j ∈ Finset.range t,
      (s t * (1 - r) ^ (t - 1 - j)) * D j ≤
      ∑ j ∈ Finset.range (k - 1), ((2 / r) * s (j + 1)) * D j := by
    rcases k with _ | k'
    · simp
    · simp only [Nat.add_sub_cancel, double_sum_shift_eq s D r k']
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hD j)
      have hinner : ∑ d ∈ Finset.range (k' - j), s ((j + 1) + d) * (1 - r) ^ d ≤
          s (j + 1) * ∑ d ∈ Finset.range (k' - j), (1 - r / 2) ^ d := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun d _ ↦ weight_shift_pow_le hr1 hq0 hs_step (j + 1) d
      exact hinner.trans ((mul_le_mul_of_nonneg_left (hgeom_bound (k' - j)) (hs0 (j + 1))).trans_eq
        (by ring))
  calc
    ∑ t ∈ Finset.range k, s t * 𝒱 t
      ≤ (2 * s 0 / r) * 𝒱 0 + c_2 * ∑ j ∈ Finset.range (k - 1), ((2 / r) * s (j + 1)) * D j :=
          hsum1.trans (add_le_add hinit (mul_le_mul_of_nonneg_left hdouble hc2))
    _ = (2 * s 0 / r) * 𝒱 0 + ∑ j ∈ Finset.range (k - 1), (2 * c_2 / r) * s (j + 1) * D j := by
          rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Weighted variance bound under `s (t + 1) * (1 - r) ≤ s t * (1 - r / 2)` and one-step growth
control `s (t + 1) * ρ ≤ s t` (`0 < ρ`):
`∑_{t < k} s t * E_var t ≤
  (2 * s 0 / r) * 𝒱 0 + ∑_{t < k} (c_1 + 2 * c_2 / (ρ * r)) * s t * D t`. -/
theorem ggc_weighted_variance_le_of_rho {c_1 c_2 r ρ : ℝ} {s E_var D 𝒱 : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hρ : 0 < ρ) (hc2 : 0 ≤ c_2) (h𝒱0 : 0 ≤ 𝒱 0)
    (hD : ∀ t, 0 ≤ D t) (hs0 : ∀ t, 0 ≤ s t)
    (hs_step : ∀ t, s (t + 1) * (1 - r) ≤ s t * (1 - r / 2))
    (hs_rho : ∀ t, s (t + 1) * ρ ≤ s t)
    (hE : ∀ t, E_var t ≤ c_1 * D t + 𝒱 t)
    (h𝒱 : ∀ t, 𝒱 (t + 1) ≤ c_2 * D t + (1 - r) * 𝒱 t) (k : ℕ) :
    ∑ t ∈ Finset.range k, s t * E_var t ≤
      (2 * s 0 / r) * 𝒱 0 +
        ∑ t ∈ Finset.range k, (c_1 + 2 * c_2 / (ρ * r)) * s t * D t := by
  have hsumE : ∑ t ∈ Finset.range k, s t * E_var t ≤
      (∑ t ∈ Finset.range k, c_1 * s t * D t) + ∑ t ∈ Finset.range k, s t * 𝒱 t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦
      (mul_le_mul_of_nonneg_left (hE t) (hs0 t)).trans_eq (by ring)
  have hlyap := ggc_weighted_lyapunov_sum_shifted_le hr0 hr1 hc2 h𝒱0 hD hs0 hs_step h𝒱 k
  have hsub : Finset.range (k - 1) ⊆ Finset.range k := fun x hx ↦
    Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) (Nat.sub_le k 1))
  have hshift_le : ∑ j ∈ Finset.range (k - 1), (2 * c_2 / r) * s (j + 1) * D j ≤
      ∑ t ∈ Finset.range k, (2 * c_2 / (ρ * r)) * s t * D t := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hs0 t)) (hD t))
    have hsj : s (j + 1) ≤ s j / ρ := (le_div_iff₀ hρ).2 (hs_rho j)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsj (by positivity : 0 ≤ 2 * c_2 / r)) (hD j)
    exact hmul.trans_eq (by field_simp [hρ.ne', hr0.ne'])
  have hcomb : (∑ t ∈ Finset.range k, c_1 * s t * D t) +
      (∑ t ∈ Finset.range k, (2 * c_2 / (ρ * r)) * s t * D t) =
      ∑ t ∈ Finset.range k, (c_1 + 2 * c_2 / (ρ * r)) * s t * D t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

/-- Sharp repaired weighted variance bound (`\label{prop:var-bound}`, `\eqref{eq:variance}`):
for `0 < r ≤ 1`, `0 ≤ c_2`, `0 ≤ 𝒱 0`, `0 ≤ D t`, and `0 ≤ s t` satisfying
`s (t + 1) * (1 - r / 2) ≤ s t` (which holds whenever `(1 + r / 2)⁻¹ ≤ ρ` with `s t = ρ ^ (-t)`),
`∑_{t < k} s t * E_var t ≤ (2 * s 0 / r) * 𝒱 0 + ∑_{t < k} (c_1 + 2 * c_2 / r) * s t * D t`. -/
theorem ggc_weighted_variance_le {c_1 c_2 r : ℝ} {s E_var D 𝒱 : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hc2 : 0 ≤ c_2) (h𝒱0 : 0 ≤ 𝒱 0)
    (hD : ∀ t, 0 ≤ D t) (hs0 : ∀ t, 0 ≤ s t)
    (hs_step : ∀ t, s (t + 1) * (1 - r / 2) ≤ s t)
    (hE : ∀ t, E_var t ≤ c_1 * D t + 𝒱 t)
    (h𝒱 : ∀ t, 𝒱 (t + 1) ≤ c_2 * D t + (1 - r) * 𝒱 t) (k : ℕ) :
    ∑ t ∈ Finset.range k, s t * E_var t ≤
      (2 * s 0 / r) * 𝒱 0 +
        ∑ t ∈ Finset.range k, (c_1 + 2 * c_2 / r) * s t * D t := by
  have hhalf_pos : 0 < 1 - r / 2 := by linarith
  have h2r_pos : 0 < 2 - r := by linarith
  let q : ℝ := (1 - r) / (1 - r / 2)
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 hr1) hhalf_pos.le
  have hq1 : q < 1 := (div_lt_one hhalf_pos).2 (by linarith)
  have h1q_eq : 1 - q = r / (2 - r) := by
    dsimp only [q]
    rw [show 1 - r / 2 = (2 - r) / 2 by ring]
    field_simp [h2r_pos.ne']
    ring
  have h1q_inv : (1 - q)⁻¹ = (2 - r) / r := by rw [h1q_eq, inv_div]
  have hs_q : ∀ t : ℕ, s (t + 1) * (1 - r) ≤ s t * q := fun t ↦ by
    have hmul := mul_le_mul_of_nonneg_right (hs_step t) (sub_nonneg.2 hr1)
    have hdiv := (le_div_iff₀ hhalf_pos).2 (by simpa only [mul_right_comm] using hmul)
    exact hdiv.trans_eq (by dsimp only [q]; ring)
  have hsum1 := ggc_sum_lyapunov_unroll_le hr1 hs0 h𝒱 k
  have hinit : (∑ t ∈ Finset.range k, s t * (1 - r) ^ t) * 𝒱 0 ≤ (2 * s 0 / r) * 𝒱 0 := by
    have hs_init : ∑ t ∈ Finset.range k, s t * (1 - r) ^ t ≤
        s 0 * ∑ t ∈ Finset.range k, q ^ t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦ by simpa using weight_shift_pow_le hr1 hq0 hs_q 0 t
    have h2r : (2 - r) / r ≤ 2 / r := (div_le_div_iff_of_pos_right hr0).2 (by linarith)
    exact mul_le_mul_of_nonneg_right
      (hs_init.trans ((mul_le_mul_of_nonneg_left
        ((geom_sum_le_inv_one_sub hq0 hq1 k).trans (h1q_inv ▸ h2r)) (hs0 0)).trans_eq (by ring)))
      h𝒱0
  have hdouble : ∑ t ∈ Finset.range k, ∑ j ∈ Finset.range t,
      (s t * (1 - r) ^ (t - 1 - j)) * D j ≤
      ∑ j ∈ Finset.range k, ((2 / r) * s j) * D j := by
    rcases k with _ | k'
    · simp
    · rw [double_sum_shift_eq s D r k']
      have hsub : Finset.range k' ⊆ Finset.range (k' + 1) := fun x hx ↦
        Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hx))
      refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hD j)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
          mul_nonneg (mul_nonneg (by positivity) (hs0 t)) (hD t))
      have hinner : ∑ d ∈ Finset.range (k' - j), s ((j + 1) + d) * (1 - r) ^ d ≤
          s (j + 1) * ∑ d ∈ Finset.range (k' - j), q ^ d := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun d _ ↦ weight_shift_pow_le hr1 hq0 hs_q (j + 1) d
      have hsj1 : s (j + 1) ≤ s j / (1 - r / 2) := (le_div_iff₀ hhalf_pos).2 (hs_step j)
      have hsum_q : ∑ d ∈ Finset.range (k' - j), q ^ d ≤ (2 - r) / r :=
        (geom_sum_le_inv_one_sub hq0 hq1 (k' - j)).trans_eq h1q_inv
      have hprod : s (j + 1) * ∑ d ∈ Finset.range (k' - j), q ^ d ≤
          (s j / (1 - r / 2)) * ((2 - r) / r) :=
        mul_le_mul hsj1 hsum_q (Finset.sum_nonneg fun d _ ↦ pow_nonneg hq0 d)
          (div_nonneg (hs0 j) hhalf_pos.le)
      refine hinner.trans (hprod.trans_eq ?_)
      rw [show 1 - r / 2 = (2 - r) / 2 by ring]
      field_simp [h2r_pos.ne', hr0.ne']
  have hsum_lyap : ∑ t ∈ Finset.range k, s t * 𝒱 t ≤
      (2 * s 0 / r) * 𝒱 0 + ∑ j ∈ Finset.range k, (2 * c_2 / r) * s j * D j :=
    (hsum1.trans (add_le_add hinit (mul_le_mul_of_nonneg_left hdouble hc2))).trans_eq
      (by rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring)
  have hsumE : ∑ t ∈ Finset.range k, s t * E_var t ≤
      (∑ t ∈ Finset.range k, c_1 * s t * D t) + ∑ t ∈ Finset.range k, s t * 𝒱 t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦
      (mul_le_mul_of_nonneg_left (hE t) (hs0 t)).trans_eq (by ring)
  have hcomb : (∑ t ∈ Finset.range k, c_1 * s t * D t) +
      (∑ t ∈ Finset.range k, (2 * c_2 / r) * s t * D t) =
      ∑ t ∈ Finset.range k, (c_1 + 2 * c_2 / r) * s t * D t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

/-- Specialization of `ggc_weighted_variance_le` when the initial table/snapshot error vanishes
(`𝒱 0 = 0`), recovering the exact constant `(c_1 + 2 * c_2 / r)` with zero additive offset. -/
theorem ggc_weighted_variance_le_of_init_zero {c_1 c_2 r : ℝ} {s E_var D 𝒱 : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hc2 : 0 ≤ c_2) (h𝒱0 : 𝒱 0 = 0)
    (hD : ∀ t, 0 ≤ D t) (hs0 : ∀ t, 0 ≤ s t)
    (hs_step : ∀ t, s (t + 1) * (1 - r / 2) ≤ s t)
    (hE : ∀ t, E_var t ≤ c_1 * D t + 𝒱 t)
    (h𝒱 : ∀ t, 𝒱 (t + 1) ≤ c_2 * D t + (1 - r) * 𝒱 t) (k : ℕ) :
    ∑ t ∈ Finset.range k, s t * E_var t ≤
      ∑ t ∈ Finset.range k, (c_1 + 2 * c_2 / r) * s t * D t := by
  simpa [h𝒱0] using
    ggc_weighted_variance_le hr0 hr1 hc2 (le_of_eq h𝒱0.symm) hD hs0 hs_step hE h𝒱 k

/-- Integral specialization of `ggc_weighted_variance_le` directly for `SatisfiesGGC`. -/
theorem SatisfiesGGC.weighted_variance_le {Ω E : Type*} [m0 : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {n : ℕ}
    {g_comp : Fin n → E → E} {x_star : E} {ζ : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {𝒱 : ℕ → ℝ}
    {c_1 c_2 r : ℝ} (hggc : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r)
    {s : ℕ → ℝ} (hs0 : ∀ t, 0 ≤ s t) (hs_step : ∀ t, s (t + 1) * (1 - r / 2) ≤ s t) (k : ℕ) :
    ∑ t ∈ Finset.range k, s t * ∫ ω, ‖ε t (ζ t ω) ω‖ ^ 2 ∂μ ≤
      (2 * s 0 / r) * 𝒱 0 +
        ∑ t ∈ Finset.range k,
          (c_1 + 2 * c_2 / r) * s t *
            ((1 / (n : ℝ)) * ∑ i : Fin n, ∫ ω, ‖g_comp i (ζ t ω) - g_comp i x_star‖ ^ 2 ∂μ) := by
  let D : ℕ → ℝ := fun t ↦
    (1 / (n : ℝ)) * ∑ i : Fin n, ∫ ω, ‖g_comp i (ζ t ω) - g_comp i x_star‖ ^ 2 ∂μ
  have hD : ∀ t, 0 ≤ D t := fun t ↦
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hE : ∀ t, ∫ ω, ‖ε t (ζ t ω) ω‖ ^ 2 ∂μ ≤ c_1 * D t + 𝒱 t := fun t ↦ by
    simpa only [D, div_eq_mul_inv, one_mul, mul_assoc] using hggc.variance_le t
  have h𝒱 : ∀ t, 𝒱 (t + 1) ≤ c_2 * D t + (1 - r) * 𝒱 t := fun t ↦ by
    simpa only [D, div_eq_mul_inv, one_mul, mul_assoc] using hggc.lyapunov_succ_le t
  exact ggc_weighted_variance_le hggc.rate_pos hggc.rate_le_one hggc.c2_nonneg
    (hggc.lyapunov_nonneg 0) hD hs0 hs_step hE h𝒱 k

private lemma unit_quad_setup :
    (∀ _ : Fin 1, ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2)) ∧
      (∀ _ : Fin 1, TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) id) ∧
      StrongConvexOn univ 1 (TauCeti.finiteSumObj (fun (_ : Fin 1) (x : ℝ) ↦ x ^ 2 / 2)) ∧
      TauCeti.finiteSumGrad (fun (_ : Fin 1) ↦ (id : ℝ → ℝ)) 0 = 0 := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, ?_, by simp [TauCeti.finiteSumGrad_def]⟩
  · have hs := (TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) 1).mono zero_le_one
    simpa only [div_eq_inv_mul, Real.norm_eq_abs, sq_abs, mul_one] using strongConvexOn_zero.1 hs
  · simpa only [div_eq_inv_mul, mul_comm, Real.norm_eq_abs, sq_abs] using
      TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  · have heq : TauCeti.finiteSumObj (fun (_ : Fin 1) (x : ℝ) ↦ x ^ 2 / 2) =
        fun x : ℝ ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 := by
      ext x; simp [TauCeti.finiteSumObj_def, div_eq_inv_mul]
    exact heq ▸ TauCeti.strongConvexOn_half_mul_norm_sq 1

/-- Counterexample refuting both `\eqref{eq:variance}` and `\label{thm:conv-ggc}` when the initial
table/snapshot term `𝒱 0` is omitted (`𝒱 0 > 0`): on `ℝ` with `n = 1`, `f_0(x) = x ^ 2 / 2`,
`m = L_max = 1`, `x_star = 0`, `ζ_k = 0`, `V_0 = 0`, `𝒱 0 = 1`, `(c_1, c_2, r) = (2, 2, 1 / 2)`,
`ρ = 4 / 5` (satisfying `(1 + r / 2)⁻¹ ≤ ρ` and `1 - r ≤ ρ * (1 - r / 2)`), `R = 1`, and
`N = 1 / 20` (satisfying `L_max * N * (c_1 + 2 * c_2 / r) - m * R < 0`), all hypotheses hold yet
`∑_{t < 1} s_t * E_t = 1 > 0` and `𝔼 V_1 = 1 / 20 > 0 = ρ ^ 1 * 𝔼 V_0`. -/
theorem ggc_exists_counterexample_omitted_init_table :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (f_comp g_comp : Fin 1 → ℝ → ℝ) (ζ : ℕ → Bool → ℝ) (ε : ℕ → ℝ → Bool → ℝ)
      (ℰ : ℕ → Bool → ℝ) (𝒱 : ℕ → ℝ) (c_1 c_2 r ρ R N : ℝ),
      (∀ i, ConvexOn ℝ univ (f_comp i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad 1 (f_comp i) (g_comp i)) ∧
      StrongConvexOn univ 1 (TauCeti.finiteSumObj f_comp) ∧
      TauCeti.finiteSumGrad g_comp 0 = 0 ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < r ∧ r < 1 ∧
      (1 + r / 2)⁻¹ ≤ ρ ∧ 1 - r ≤ ρ * (1 - r / 2) ∧
      1 * N * (c_1 + 2 * c_2 / r) - 1 * R < 0 ∧
      SatisfiesGGC μ 𝒢 g_comp 0 ζ ε 𝒱 c_1 c_2 r ∧
      HasRobustConvergence μ 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
        (fun _ ↦ 1 - ρ) (fun _ ↦ R) (fun _ ↦ N) ∧
      ¬ (∫ b, ‖ε 0 (ζ 0 b) b‖ ^ 2 ∂μ ≤
          (c_1 + 2 * c_2 / r) * ∑ i : Fin 1, ∫ b, ‖g_comp i (ζ 0 b) - g_comp i 0‖ ^ 2 ∂μ) ∧
      ¬ (∫ b, ℰ 1 b ∂μ ≤ ρ ^ 1 * ∫ b, ℰ 0 b ∂μ) := by
  let : MeasurableSpace Bool := ⊤
  let : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBoolMeasure
  obtain ⟨hconv, hsmooth, hstrong, hstat⟩ := unit_quad_setup
  let f_comp : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
  let g_comp : Fin 1 → ℝ → ℝ := fun _ ↦ id
  let ζ : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let ε : ℕ → ℝ → Bool → ℝ := fun k _ b ↦ match k with | 0 => if b then 1 else -1 | _ + 1 => 0
  let ℰ : ℕ → Bool → ℝ := fun k _ ↦ match k with | 0 => 0 | 1 => 1 / 20 | _ + 2 => 0
  let 𝒱 : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ k
  have hnoise : IsFilteredZeroMeanNoise rademacherBoolMeasure stepFiltrationZero ζ ε := by
    rw [isFilteredZeroMeanNoise_iff]
    intro k
    cases k with
    | zero =>
      refine ⟨stronglyMeasurable_const, stronglyMeasurable_top_bool_ggc _,
        memLp_two_bool_ggc _, ?_⟩
      change rademacherBoolMeasure[fun b : Bool ↦ if b then (1 : ℝ) else -1 | ⊥] =ᵐ[_] 0
      rw [condExp_bot, integral_rademacher_bool_ggc]; norm_num; rfl
    | succ k' =>
      refine ⟨stronglyMeasurable_const, stronglyMeasurable_zero, MemLp.zero, ?_⟩
      change rademacherBoolMeasure[(0 : Bool → ℝ) | stepFiltrationZero (k' + 1)] =ᵐ[_] 0
      rw [condExp_zero]
  have hε0 : ∫ b, ‖ε 0 (ζ 0 b) b‖ ^ 2 ∂rademacherBoolMeasure = 1 := by
    rw [integral_rademacher_bool_ggc]
    change (2⁻¹ : ℝ) * (‖(1 : ℝ)‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2) = 1
    norm_num
  have hggc : SatisfiesGGC rademacherBoolMeasure stepFiltrationZero g_comp 0 ζ ε 𝒱 2 2 (1 / 2) := by
    refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, hnoise, fun k ↦ ?_⟩
    refine ⟨fun _ ↦ integrable_bool_ggc _, by positivity, ?_, ?_⟩
    · cases k with
      | zero => rw [hε0]; simp [g_comp, ζ, 𝒱]
      | succ k' =>
        have h0 : ∫ b, ‖ε (k' + 1) (ζ (k' + 1) b) b‖ ^ 2 ∂rademacherBoolMeasure = 0 := by simp [ε]
        rw [h0]; positivity
    · simp only [g_comp, ζ, id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero, zero_add, 𝒱]
      rw [pow_succ]; linarith
  have hrob : HasRobustConvergence rademacherBoolMeasure stepFiltrationZero
      (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
      (fun _ ↦ 1 - 4 / 5) (fun _ ↦ 1) (fun _ ↦ 1 / 20) := by
    rw [hasRobustConvergence_iff]
    intro k
    have hg0 : ∀ s, ‖TauCeti.finiteSumGrad g_comp (ζ k s)‖ ^ 2 = 0 := fun _ ↦ by
      simp [TauCeti.finiteSumGrad_def, g_comp, ζ]
    refine ⟨stronglyMeasurable_const, stronglyMeasurable_const, integrable_bool_ggc _,
      integrable_bool_ggc _, (hnoise k).2.2.1.integrable_norm_pow two_ne_zero, ?_,
      by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · rcases k with _ | _ | _ <;>
        (rw [integral_rademacher_bool_ggc]; simp only [ℰ, smul_eq_mul]; norm_num)
    · simp_rw [hg0, integral_zero, mul_zero, sub_zero]
      cases k with
      | zero =>
        rw [hε0, integral_rademacher_bool_ggc, integral_rademacher_bool_ggc]
        simp only [ℰ, smul_eq_mul]; norm_num
      | succ k' =>
        have h0 : ∫ b, ‖ε (k' + 1) (ζ (k' + 1) b) b‖ ^ 2 ∂rademacherBoolMeasure = 0 := by simp [ε]
        rw [h0, integral_rademacher_bool_ggc, integral_rademacher_bool_ggc]
        rcases k' with _ | _ <;> (simp only [ℰ, smul_eq_mul]; norm_num)
  refine ⟨rademacherBoolMeasure, inferInstance, stepFiltrationZero, f_comp, g_comp, ζ, ε, ℰ, 𝒱,
    2, 2, 1 / 2, 4 / 5, 1, 1 / 20, hconv, hsmooth, hstrong, hstat, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hggc, hrob, ?_, ?_⟩
  · rw [hε0]; simp [g_comp, ζ]
  · rw [integral_rademacher_bool_ggc, integral_rademacher_bool_ggc]
    simp only [ℰ, smul_eq_mul]; norm_num

/-- Counterexample showing that even when `𝒱 0 = 0`, the weaker step-ratio condition
`s (t + 1) * (1 - r) ≤ s t * (1 - r / 2)` (and `1 - r ≤ ρ * (1 - r / 2)`) is insufficient for the
unshifted `(c_1 + 2 * c_2 / r)` constant without `ρ` in `2 * c_2 / (ρ * r)`: at `r = 19 / 20`,
`c_1 = 0`, `c_2 = 1`, `ρ = 1 / 10`, `R = 1 / 20`, `N = 1 / 50`, and `𝒱 0 = 0`, both
`\eqref{eq:variance}` (`s_t = ρ ^ (-t)`) and `\label{thm:conv-ggc}` fail at `k = 2`. -/
theorem ggc_exists_counterexample_unshifted_step_cond :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (f_comp g_comp : Fin 1 → ℝ → ℝ) (ζ : ℕ → Bool → ℝ) (ε : ℕ → ℝ → Bool → ℝ)
      (ℰ : ℕ → Bool → ℝ) (𝒱 s : ℕ → ℝ) (c_1 c_2 r ρ R N : ℝ),
      𝒱 0 = 0 ∧ (∀ i, ConvexOn ℝ univ (f_comp i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad 1 (f_comp i) (g_comp i)) ∧
      StrongConvexOn univ 1 (TauCeti.finiteSumObj f_comp) ∧
      TauCeti.finiteSumGrad g_comp 0 = 0 ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < r ∧ r < 1 ∧
      (∀ t, 0 < s t) ∧ (∀ t, s (t + 1) * (1 - r) ≤ s t * (1 - r / 2)) ∧
      1 - r ≤ ρ * (1 - r / 2) ∧
      1 * N * (c_1 + 2 * c_2 / r) - 1 * R < 0 ∧
      SatisfiesGGC μ 𝒢 g_comp 0 ζ ε 𝒱 c_1 c_2 r ∧
      HasRobustConvergence μ 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
        (fun _ ↦ 1 - ρ) (fun _ ↦ R) (fun _ ↦ N) ∧
      ¬ (∑ t ∈ Finset.range 2, s t * ∫ b, ‖ε t (ζ t b) b‖ ^ 2 ∂μ ≤
          ∑ t ∈ Finset.range 2, (c_1 + 2 * c_2 / r) * s t *
            ((1 / (1 : ℝ)) * ∑ i : Fin 1, ∫ b, ‖g_comp i (ζ t b) - g_comp i 0‖ ^ 2 ∂μ)) ∧
      ¬ (∫ b, ℰ 2 b ∂μ ≤ ρ ^ 2 * ∫ b, ℰ 0 b ∂μ) := by
  let : MeasurableSpace Bool := ⊤
  let : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBoolMeasure
  obtain ⟨hconv, hsmooth, hstrong, hstat⟩ := unit_quad_setup
  let 𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun k ↦ match k with | 0 => ⊥ | 1 => ⊥ | _ + 2 => ⊤
      mono' := fun i j hij ↦ by
        rcases i with _ | _ | _
        · exact bot_le
        · exact bot_le
        · rcases j with _ | _ | _ <;> [omega; omega; exact le_rfl]
      le' := fun _ ↦ le_top }
  let f_comp : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
  let g_comp : Fin 1 → ℝ → ℝ := fun _ ↦ id
  let ζ : ℕ → Bool → ℝ := fun k _ ↦ match k with | 0 => 1 | _ + 1 => 0
  let ε : ℕ → ℝ → Bool → ℝ := fun k _ b ↦
    match k with | 0 => 0 | 1 => (if b then 1 else -1) | _ + 2 => 0
  let ℰ : ℕ → Bool → ℝ := fun k _ ↦
    match k with | 0 => 1 | 1 => 0 | 2 => 1 / 50 | _ + 3 => 0
  let 𝒱 : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | k' + 1 => (20⁻¹ : ℝ) ^ k'
  let s : ℕ → ℝ := fun t ↦ (10 : ℝ) ^ t
  have hnoise : IsFilteredZeroMeanNoise rademacherBoolMeasure 𝒢 ζ ε := by
    rw [isFilteredZeroMeanNoise_iff]
    intro k
    rcases k with _ | _ | k'
    · refine ⟨stronglyMeasurable_const, stronglyMeasurable_zero, MemLp.zero, ?_⟩
      change rademacherBoolMeasure[(0 : Bool → ℝ) | ⊥] =ᵐ[_] 0; rw [condExp_zero]
    · refine ⟨stronglyMeasurable_const, stronglyMeasurable_top_bool_ggc _,
        memLp_two_bool_ggc _, ?_⟩
      change rademacherBoolMeasure[fun b : Bool ↦ if b then (1 : ℝ) else -1 | ⊥] =ᵐ[_] 0
      rw [condExp_bot, integral_rademacher_bool_ggc]; norm_num; rfl
    · refine ⟨stronglyMeasurable_const, stronglyMeasurable_zero, MemLp.zero, ?_⟩
      change rademacherBoolMeasure[(0 : Bool → ℝ) | 𝒢 (k' + 2)] =ᵐ[_] 0; rw [condExp_zero]
  have hε1 : ∫ b, ‖ε 1 (ζ 1 b) b‖ ^ 2 ∂rademacherBoolMeasure = 1 := by
    rw [integral_rademacher_bool_ggc]
    change (2⁻¹ : ℝ) * (‖(1 : ℝ)‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2) = 1
    norm_num
  have hggc : SatisfiesGGC rademacherBoolMeasure 𝒢 g_comp 0 ζ ε 𝒱 0 1 (19 / 20) := by
    refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, hnoise, fun k ↦ ?_⟩
    refine ⟨fun _ ↦ integrable_bool_ggc _, ?_, ?_, ?_⟩
    · cases k with
      | zero => simp [𝒱]
      | succ k' => simp only [𝒱]; positivity
    · rcases k with _ | _ | k'
      · simp [ε, g_comp, ζ, 𝒱]
      · rw [hε1]; simp [g_comp, ζ, 𝒱]
      · have h0 : ∫ b, ‖ε (k' + 2) (ζ (k' + 2) b) b‖ ^ 2 ∂rademacherBoolMeasure = 0 := by simp [ε]
        rw [h0]; simp [g_comp, ζ, 𝒱]
    · rcases k with _ | k'
      · simp only [Finset.univ_unique, Finset.sum_singleton, integral_rademacher_bool_ggc,
          g_comp, ζ, id_eq, sub_zero, norm_one, one_pow, smul_eq_mul, 𝒱]
        norm_num
      · simp only [g_comp, ζ, id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero,
          zero_add, 𝒱]
        rw [pow_succ]; linarith
  have hrob : HasRobustConvergence rademacherBoolMeasure 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
      (fun _ ↦ 1 - 1 / 10) (fun _ ↦ 1 / 20) (fun _ ↦ 1 / 50) := by
    rw [hasRobustConvergence_iff]
    intro k
    refine ⟨stronglyMeasurable_const, stronglyMeasurable_const, integrable_bool_ggc _,
      integrable_bool_ggc _, (hnoise k).2.2.1.integrable_norm_pow two_ne_zero, ?_,
      by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · rcases k with _ | _ | _ | _ <;>
        (rw [integral_rademacher_bool_ggc]; simp only [ℰ, smul_eq_mul]; norm_num)
    · rcases k with _ | _ | _ | k'
      · have hg0 : ∫ b, ‖TauCeti.finiteSumGrad g_comp (ζ 0 b)‖ ^ 2 ∂rademacherBoolMeasure = 1 := by
          rw [integral_rademacher_bool_ggc]
          simp only [TauCeti.finiteSumGrad_def, Finset.univ_unique, Finset.sum_singleton,
            g_comp, ζ, id_eq, Nat.cast_one, inv_one, smul_eq_mul]
          norm_num
        rw [hg0, integral_rademacher_bool_ggc, integral_rademacher_bool_ggc]
        simp only [ℰ, ε, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          integral_zero, smul_eq_mul]
        norm_num
      · have hg1 : ∫ b, ‖TauCeti.finiteSumGrad g_comp (ζ 1 b)‖ ^ 2 ∂rademacherBoolMeasure = 0 := by
          simp [TauCeti.finiteSumGrad_def, g_comp, ζ]
        rw [hg1, hε1, integral_rademacher_bool_ggc, integral_rademacher_bool_ggc]
        simp only [ℰ, smul_eq_mul]; norm_num
      · have hg2 : ∫ b, ‖TauCeti.finiteSumGrad g_comp (ζ 2 b)‖ ^ 2 ∂rademacherBoolMeasure = 0 := by
          simp [TauCeti.finiteSumGrad_def, g_comp, ζ]
        rw [hg2, integral_rademacher_bool_ggc, integral_rademacher_bool_ggc]
        simp only [ℰ, ε, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          smul_eq_mul]
        norm_num
      · have hgk : ∫ b, ‖TauCeti.finiteSumGrad g_comp (ζ (k' + 3) b)‖ ^ 2
            ∂rademacherBoolMeasure = 0 := by
          simp [TauCeti.finiteSumGrad_def, g_comp, ζ]
        rw [hgk, integral_rademacher_bool_ggc, integral_rademacher_bool_ggc]
        simp only [ℰ, ε, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          smul_eq_mul]
        norm_num
  refine ⟨rademacherBoolMeasure, inferInstance, 𝒢, f_comp, g_comp, ζ, ε, ℰ, 𝒱, s,
    0, 1, 19 / 20, 1 / 10, 1 / 20, 1 / 50, rfl, hconv, hsmooth, hstrong, hstat,
    by norm_num, by norm_num, by norm_num, by norm_num, fun t ↦ by positivity,
    fun t ↦ by simp only [s, pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 10) t],
    by norm_num, by norm_num, hggc, hrob, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
      hε1]
    simp only [Finset.univ_unique, Finset.sum_singleton, integral_rademacher_bool_ggc,
      s, ε, g_comp, ζ, id_eq, sub_zero, sub_self, norm_one, norm_zero, one_pow, smul_eq_mul]
    norm_num
  · rw [integral_rademacher_bool_ggc, integral_rademacher_bool_ggc]
    simp [ℰ]; norm_num

end VarianceBounds

/-! ### Section 3: Finite-Sum Cocoercivity and Robust Convergence under GGC -/

section ConvergenceGGC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite-sum component cocoercivity inequality (`\eqref{eq:proof-fi}`): when `0 < n`, every
component `(f_comp i, g_comp i)` is convex and `L_i i`-smooth (`0 ≤ L_i i ≤ L_max`), and `x_star`
is a stationary point of the finite-sum average (`TauCeti.finiteSumGrad g_comp x_star = 0`),
`(1 / n) * ∑ i, ‖g_comp i ζ - g_comp i x_star‖ ^ 2 ≤
  2 * L_max * (TauCeti.finiteSumObj f_comp ζ - TauCeti.finiteSumObj f_comp x_star)`. -/
theorem ggc_finiteSum_grad_sub_sq_le {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {L_max : ℝ}
    {f_comp : Fin n → E → ℝ} {g_comp : Fin n → E → E} {x_star : E}
    (hconv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    (hL_le : ∀ i, L_i i ≤ L_max)
    (hstat : TauCeti.finiteSumGrad g_comp x_star = 0) (ζ : E) :
    (1 / (n : ℝ)) * (∑ i : Fin n, ‖g_comp i ζ - g_comp i x_star‖ ^ 2) ≤
      2 * L_max * (TauCeti.finiteSumObj f_comp ζ - TauCeti.finiteSumObj f_comp x_star) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcomp : ∀ i : Fin n, ‖g_comp i ζ - g_comp i x_star‖ ^ 2 ≤
      2 * L_max * (f_comp i ζ - f_comp i x_star - ⟪g_comp i x_star, ζ - x_star⟫_ℝ) := fun i ↦ by
    have hbreg_nn : 0 ≤ f_comp i ζ - f_comp i x_star - ⟪g_comp i x_star, ζ - x_star⟫_ℝ := by
      linarith [(hconv i).add_inner_le_of_hasFDerivAt ((hsmooth i).hasFDerivAt x_star) ζ]
    rcases (hsmooth i).nonneg.eq_or_lt with hL0 | hLi_pos
    · have hlip := (hsmooth i).lipschitz ζ x_star
      rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
      have hLmax_nn : 0 ≤ L_max := hL0 ▸ hL_le i
      rw [hlip, norm_zero, zero_pow two_ne_zero]
      positivity
    · have hbh := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLi_pos (hconv i)
        (hsmooth i).hasFDerivAt (hsmooth i).apply_le_add_inner_add_div_norm_sq x_star ζ
      have hbreg : ‖g_comp i ζ - g_comp i x_star‖ ^ 2 ≤
          2 * L_i i * (f_comp i ζ - f_comp i x_star - ⟪g_comp i x_star, ζ - x_star⟫_ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hbh (by positivity : 0 ≤ 2 * L_i i)
        have hne : 2 * L_i i ≠ 0 := by positivity
        rwa [← mul_assoc, mul_one_div_cancel hne, one_mul] at hmul
      exact hbreg.trans (by nlinarith [hL_le i])
  have hsum_breg : ∑ i : Fin n,
      (f_comp i ζ - f_comp i x_star - ⟪g_comp i x_star, ζ - x_star⟫_ℝ) =
      (n : ℝ) * (TauCeti.finiteSumObj f_comp ζ - TauCeti.finiteSumObj f_comp x_star) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_inner,
      show ∑ i : Fin n, g_comp i x_star = (n : ℝ) • TauCeti.finiteSumGrad g_comp x_star by
        rw [TauCeti.finiteSumGrad_def, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul],
      hstat, smul_zero, inner_zero_left, sub_zero, TauCeti.finiteSumObj_def,
      TauCeti.finiteSumObj_def]
    field_simp [hn_pos.ne']
  have hsum_le : ∑ i : Fin n, ‖g_comp i ζ - g_comp i x_star‖ ^ 2 ≤
      2 * L_max *
        ((n : ℝ) * (TauCeti.finiteSumObj f_comp ζ - TauCeti.finiteSumObj f_comp x_star)) :=
    (Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq (by rw [← Finset.mul_sum, hsum_breg])
  refine (mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hn_pos.le)).trans_eq ?_
  field_simp [hn_pos.ne']

section StochasticConvergenceGGC

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {n : ℕ} {L_i : Fin n → ℝ} {L_max m : ℝ} {f_comp : Fin n → E → ℝ} {g_comp : Fin n → E → E}
  {x_star : E} {ζ : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {ℰ : ℕ → Ω → ℝ} {𝒱 : ℕ → ℝ}
  {c_1 c_2 r ρ R N : ℝ}

private lemma ggc_expected_comp_sq_le_grad_sq (hm : 0 < m)
    (hconv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    (hL_le : ∀ i, L_i i ≤ L_max)
    (hstrong : StrongConvexOn univ m (TauCeti.finiteSumObj f_comp))
    (hstat : TauCeti.finiteSumGrad g_comp x_star = 0)
    (hrob : HasRobustConvergence μ 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
      (fun _ ↦ 1 - ρ) (fun _ ↦ R) (fun _ ↦ N))
    (hggc : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r) (k : ℕ) :
    (1 / (n : ℝ)) * (∑ i : Fin n, ∫ ω, ‖g_comp i (ζ k ω) - g_comp i x_star‖ ^ 2 ∂μ) ≤
      (L_max / m) * ∫ ω, ‖TauCeti.finiteSumGrad g_comp (ζ k ω)‖ ^ 2 ∂μ := by
  have hn : 0 < n := hggc.num_pos
  have hLmax_nn : 0 ≤ L_max := (hsmooth ⟨0, hn⟩).nonneg.trans (hL_le ⟨0, hn⟩)
  have hFsmooth := TauCeti.hasLipschitzGrad_finiteSumObj hn fun i ↦ (hsmooth i).mono (hL_le i)
  have hpwise : ∀ ω : Ω,
      (1 / (n : ℝ)) * (∑ i : Fin n, ‖g_comp i (ζ k ω) - g_comp i x_star‖ ^ 2) ≤
        (L_max / m) * ‖TauCeti.finiteSumGrad g_comp (ζ k ω)‖ ^ 2 := fun ω ↦
    (ggc_finiteSum_grad_sub_sq_le hn hconv hsmooth hL_le hstat (ζ k ω)).trans
      ((mul_le_mul_of_nonneg_left
        (TauCeti.sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn hm hstrong
          hFsmooth.hasFDerivAt (ζ k ω) x_star) (by positivity : 0 ≤ 2 * L_max)).trans_eq
        (by field_simp [hm.ne']))
  have hint_le := integral_mono
    ((integrable_finsetSum Finset.univ fun i _ ↦ hggc.integrable_comp_sq k i).const_mul _)
    ((hrob.integrable_grad_sq k).const_mul _) hpwise
  rwa [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hggc.integrable_comp_sq k i,
    integral_const_mul] at hint_le

private lemma ggc_combined_lyapunov_step_core {α : ℝ} (hm : 0 < m)
    (hconv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    (hL_le : ∀ i, L_i i ≤ L_max)
    (hstrong : StrongConvexOn univ m (TauCeti.finiteSumObj f_comp))
    (hstat : TauCeti.finiteSumGrad g_comp x_star = 0)
    (hrob : HasRobustConvergence μ 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
      (fun _ ↦ 1 - ρ) (fun _ ↦ R) (fun _ ↦ N))
    (hggc : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r)
    (hα_nn : 0 ≤ α) (hcoeff_V : N + α * (1 - r) ≤ ρ * α)
    (hmargin : L_max * (N * c_1 + α * c_2) - m * R ≤ 0) (k : ℕ) :
    ∫ ω, ℰ (k + 1) ω ∂μ + α * 𝒱 (k + 1) ≤ ρ * (∫ ω, ℰ k ω ∂μ + α * 𝒱 k) := by
  have hN0 : 0 < N := hrob.noise_pos k
  let Dk : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ∫ ω, ‖g_comp i (ζ k ω) - g_comp i x_star‖ ^ 2 ∂μ
  have hDk_le_grad : Dk ≤ (L_max / m) * ∫ ω, ‖TauCeti.finiteSumGrad g_comp (ζ k ω)‖ ^ 2 ∂μ :=
    ggc_expected_comp_sq_le_grad_sq hm hconv hsmooth hL_le hstrong hstat hrob hggc k
  have hrob_step := hrob.energy_step_le k
  rw [show 1 - (1 - ρ) = ρ by ring] at hrob_step
  have hvar_k : ∫ ω, ‖ε k (ζ k ω) ω‖ ^ 2 ∂μ ≤ c_1 * Dk + 𝒱 k := by
    simpa only [Dk, div_eq_mul_inv, one_mul, mul_assoc] using hggc.variance_le k
  have hlyap_k : 𝒱 (k + 1) ≤ c_2 * Dk + (1 - r) * 𝒱 k := by
    simpa only [Dk, div_eq_mul_inv, one_mul, mul_assoc] using hggc.lyapunov_succ_le k
  have hcoeff_D_nn : 0 ≤ N * c_1 + α * c_2 :=
    add_nonneg (mul_nonneg hN0.le hggc.c1_nonneg) (mul_nonneg hα_nn hggc.c2_nonneg)
  have hgrad_nn : 0 ≤ ∫ ω, ‖TauCeti.finiteSumGrad g_comp (ζ k ω)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : (N * c_1 + α * c_2) * Dk ≤
      ((N * c_1 + α * c_2) * (L_max / m)) * ∫ ω, ‖TauCeti.finiteSumGrad g_comp (ζ k ω)‖ ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_left hDk_le_grad hcoeff_D_nn).trans_eq (mul_assoc _ _ _).symm
  have h2 : (N * c_1 + α * c_2) * (L_max / m) ≤ R := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hm).2 (by
      linarith [show (N * c_1 + α * c_2) * L_max = L_max * (N * c_1 + α * c_2) by ring])
  have hD_dom : (N * c_1 + α * c_2) * Dk ≤ R * ∫ ω, ‖TauCeti.finiteSumGrad g_comp (ζ k ω)‖ ^ 2 ∂μ :=
    h1.trans (mul_le_mul_of_nonneg_right h2 hgrad_nn)
  have hV_dom : (N + α * (1 - r)) * 𝒱 k ≤ (ρ * α) * 𝒱 k :=
    mul_le_mul_of_nonneg_right hcoeff_V (hggc.lyapunov_nonneg k)
  linarith [mul_le_mul_of_nonneg_left hvar_k hN0.le,
    mul_le_mul_of_nonneg_left hlyap_k hα_nn]

/-- Single-step combined Lyapunov contraction under `1 - r ≤ ρ * (1 - r / 2)` and
`L_max * N * (c_1 + 2 * c_2 / (ρ * r)) - m * R ≤ 0`: with `α = 2 * N / (ρ * r)`,
`∫ ω, ℰ (k + 1) ω ∂μ + α * 𝒱 (k + 1) ≤ ρ * (∫ ω, ℰ k ω ∂μ + α * 𝒱 k)`. -/
theorem ggc_combined_lyapunov_step_le_of_rho (hm : 0 < m)
    (hconv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    (hL_le : ∀ i, L_i i ≤ L_max)
    (hstrong : StrongConvexOn univ m (TauCeti.finiteSumObj f_comp))
    (hstat : TauCeti.finiteSumGrad g_comp x_star = 0)
    (hrob : HasRobustConvergence μ 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
      (fun _ ↦ 1 - ρ) (fun _ ↦ R) (fun _ ↦ N))
    (hggc : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r)
    (hρ_rate : 1 - r ≤ ρ * (1 - r / 2))
    (hmargin : L_max * N * (c_1 + 2 * c_2 / (ρ * r)) - m * R ≤ 0) (k : ℕ) :
    ∫ ω, ℰ (k + 1) ω ∂μ + (2 * N / (ρ * r)) * 𝒱 (k + 1) ≤
      ρ * (∫ ω, ℰ k ω ∂μ + (2 * N / (ρ * r)) * 𝒱 k) := by
  have hr0 : 0 < r := hggc.rate_pos
  have hρ0 : 0 < ρ := by linarith [hrob.rate_lt_one k]
  have hN0 : 0 < N := hrob.noise_pos k
  have hα_nn : 0 ≤ 2 * N / (ρ * r) := by positivity
  have hcoeff_V : N + (2 * N / (ρ * r)) * (1 - r) ≤ ρ * (2 * N / (ρ * r)) := by
    have hmul := mul_le_mul_of_nonneg_left (show ρ * r / 2 ≤ ρ - (1 - r) by linarith) hα_nn
    have hcancel : (2 * N / (ρ * r)) * (ρ * r / 2) = N := by field_simp [hρ0.ne', hr0.ne']
    linarith
  exact ggc_combined_lyapunov_step_core hm hconv hsmooth hL_le hstrong hstat hrob hggc hα_nn
    hcoeff_V (by linarith [show L_max * (N * c_1 + (2 * N / (ρ * r)) * c_2) =
      L_max * N * (c_1 + 2 * c_2 / (ρ * r)) by ring]) k

/-- Multi-step expected Lyapunov bound under `1 - r ≤ ρ * (1 - r / 2)` and
`L_max * N * (c_1 + 2 * c_2 / (ρ * r)) - m * R ≤ 0`:
`∫ ω, ℰ k ω ∂μ ≤ ρ ^ k * (∫ ω, ℰ 0 ω ∂μ + (2 * N / (ρ * r)) * 𝒱 0)`. -/
theorem ggc_expected_energy_le_of_rho (hm : 0 < m)
    (hconv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    (hL_le : ∀ i, L_i i ≤ L_max)
    (hstrong : StrongConvexOn univ m (TauCeti.finiteSumObj f_comp))
    (hstat : TauCeti.finiteSumGrad g_comp x_star = 0)
    (hrob : HasRobustConvergence μ 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
      (fun _ ↦ 1 - ρ) (fun _ ↦ R) (fun _ ↦ N))
    (hggc : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r)
    (hρ_rate : 1 - r ≤ ρ * (1 - r / 2))
    (hmargin : L_max * N * (c_1 + 2 * c_2 / (ρ * r)) - m * R ≤ 0) (k : ℕ) :
    ∫ ω, ℰ k ω ∂μ ≤ ρ ^ k * (∫ ω, ℰ 0 ω ∂μ + (2 * N / (ρ * r)) * 𝒱 0) := by
  have hρ0 : 0 ≤ ρ := (by linarith [hrob.rate_lt_one 0] : 0 < ρ).le
  have hN0 : 0 < N := hrob.noise_pos 0
  have hr0 : 0 < r := hggc.rate_pos
  have hcomb : ∀ t : ℕ, ∫ ω, ℰ t ω ∂μ + (2 * N / (ρ * r)) * 𝒱 t ≤
      ρ ^ t * (∫ ω, ℰ 0 ω ∂μ + (2 * N / (ρ * r)) * 𝒱 0) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      exact (ggc_combined_lyapunov_step_le_of_rho hm hconv hsmooth hL_le hstrong hstat
        hrob hggc hρ_rate hmargin t).trans
        ((mul_le_mul_of_nonneg_left ih hρ0).trans_eq (by rw [pow_succ']; ring))
  have hαV_nn : 0 ≤ (2 * N / (ρ * r)) * 𝒱 k :=
    mul_nonneg (div_nonneg (by positivity) (mul_nonneg hρ0 hr0.le)) (hggc.lyapunov_nonneg k)
  linarith [hcomb k]

/-- Single-step combined Lyapunov contraction under `1 - r / 2 ≤ ρ` (which holds whenever
`(1 + r / 2)⁻¹ ≤ ρ`) and the margin condition `L_max * N * (c_1 + 2 * c_2 / r) - m * R ≤ 0`:
with `α = 2 * N / r`, `∫ ω, ℰ (k + 1) ω ∂μ + α * 𝒱 (k + 1) ≤ ρ * (∫ ω, ℰ k ω ∂μ + α * 𝒱 k)`. -/
theorem ggc_combined_lyapunov_step_le (hm : 0 < m)
    (hconv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    (hL_le : ∀ i, L_i i ≤ L_max)
    (hstrong : StrongConvexOn univ m (TauCeti.finiteSumObj f_comp))
    (hstat : TauCeti.finiteSumGrad g_comp x_star = 0)
    (hrob : HasRobustConvergence μ 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
      (fun _ ↦ 1 - ρ) (fun _ ↦ R) (fun _ ↦ N))
    (hggc : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r)
    (hρ_rate : 1 - r / 2 ≤ ρ)
    (hmargin : L_max * N * (c_1 + 2 * c_2 / r) - m * R ≤ 0) (k : ℕ) :
    ∫ ω, ℰ (k + 1) ω ∂μ + (2 * N / r) * 𝒱 (k + 1) ≤
      ρ * (∫ ω, ℰ k ω ∂μ + (2 * N / r) * 𝒱 k) := by
  have hr0 : 0 < r := hggc.rate_pos
  have hN0 : 0 < N := hrob.noise_pos k
  have hα_nn : 0 ≤ 2 * N / r := by positivity
  have hcoeff_V : N + (2 * N / r) * (1 - r) ≤ ρ * (2 * N / r) := by
    have heq : N + (2 * N / r) * (1 - r) = (1 - r / 2) * (2 * N / r) := by
      field_simp [hr0.ne']; ring
    exact heq ▸ mul_le_mul_of_nonneg_right hρ_rate hα_nn
  exact ggc_combined_lyapunov_step_core hm hconv hsmooth hL_le hstrong hstat hrob hggc hα_nn
    hcoeff_V (by linarith [show L_max * (N * c_1 + (2 * N / r) * c_2) =
      L_max * N * (c_1 + 2 * c_2 / r) by ring]) k

/-- Repaired expected Lyapunov bound (`\label{thm:conv-ggc}`) under `1 - r / 2 ≤ ρ` and
`L_max * N * (c_1 + 2 * c_2 / r) - m * R ≤ 0`:
`∫ ω, ℰ k ω ∂μ ≤ ρ ^ k * (∫ ω, ℰ 0 ω ∂μ + (2 * N / r) * 𝒱 0)` (and hence also bounded with
`(2 * N / (ρ * r)) * 𝒱 0`). -/
theorem ggc_expected_energy_le (hm : 0 < m)
    (hconv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    (hL_le : ∀ i, L_i i ≤ L_max)
    (hstrong : StrongConvexOn univ m (TauCeti.finiteSumObj f_comp))
    (hstat : TauCeti.finiteSumGrad g_comp x_star = 0)
    (hrob : HasRobustConvergence μ 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
      (fun _ ↦ 1 - ρ) (fun _ ↦ R) (fun _ ↦ N))
    (hggc : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r)
    (hρ_rate : 1 - r / 2 ≤ ρ)
    (hmargin : L_max * N * (c_1 + 2 * c_2 / r) - m * R ≤ 0) (k : ℕ) :
    ∫ ω, ℰ k ω ∂μ ≤ ρ ^ k * (∫ ω, ℰ 0 ω ∂μ + (2 * N / r) * 𝒱 0) ∧
      ∫ ω, ℰ k ω ∂μ ≤ ρ ^ k * (∫ ω, ℰ 0 ω ∂μ + (2 * N / (ρ * r)) * 𝒱 0) := by
  have hρ_pos : 0 < ρ := by linarith [hrob.rate_lt_one 0]
  have hρ_lt1 : ρ < 1 := by linarith [hrob.rate_pos 0]
  have hN0 : 0 < N := hrob.noise_pos 0
  have hr0 : 0 < r := hggc.rate_pos
  have hcomb : ∀ t : ℕ, ∫ ω, ℰ t ω ∂μ + (2 * N / r) * 𝒱 t ≤
      ρ ^ t * (∫ ω, ℰ 0 ω ∂μ + (2 * N / r) * 𝒱 0) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      exact (ggc_combined_lyapunov_step_le hm hconv hsmooth hL_le hstrong hstat
        hrob hggc hρ_rate hmargin t).trans
        ((mul_le_mul_of_nonneg_left ih hρ_pos.le).trans_eq (by rw [pow_succ']; ring))
  have hαV_nn : 0 ≤ (2 * N / r) * 𝒱 k :=
    mul_nonneg (by positivity) (hggc.lyapunov_nonneg k)
  have h1 : ∫ ω, ℰ k ω ∂μ ≤ ρ ^ k * (∫ ω, ℰ 0 ω ∂μ + (2 * N / r) * 𝒱 0) := by linarith [hcomb k]
  have h2_le : 2 * N / r ≤ 2 * N / (ρ * r) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hρ_pos hr0)
      (mul_le_of_le_one_left hr0.le hρ_lt1.le)
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2_le (hggc.lyapunov_nonneg 0)))
    (pow_nonneg hρ_pos.le k))⟩

/-- Exact zero-initialization specialization (`𝒱 0 = 0`) of repaired expected Lyapunov convergence:
`∫ ω, ℰ k ω ∂μ ≤ ρ ^ k * ∫ ω, ℰ 0 ω ∂μ`. -/
theorem ggc_expected_energy_le_of_init_zero (hm : 0 < m)
    (hconv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    (hL_le : ∀ i, L_i i ≤ L_max)
    (hstrong : StrongConvexOn univ m (TauCeti.finiteSumObj f_comp))
    (hstat : TauCeti.finiteSumGrad g_comp x_star = 0)
    (hrob : HasRobustConvergence μ 𝒢 (TauCeti.finiteSumGrad g_comp) ζ ε ℰ
      (fun _ ↦ 1 - ρ) (fun _ ↦ R) (fun _ ↦ N))
    (hggc : SatisfiesGGC μ 𝒢 g_comp x_star ζ ε 𝒱 c_1 c_2 r)
    (hρ_rate : 1 - r / 2 ≤ ρ)
    (hmargin : L_max * N * (c_1 + 2 * c_2 / r) - m * R ≤ 0)
    (h𝒱0 : 𝒱 0 = 0) (k : ℕ) :
    ∫ ω, ℰ k ω ∂μ ≤ ρ ^ k * ∫ ω, ℰ 0 ω ∂μ := by
  simpa [h𝒱0] using
    (ggc_expected_energy_le hm hconv hsmooth hL_le hstrong hstat hrob hggc hρ_rate hmargin k).1

end StochasticConvergenceGGC

end ConvergenceGGC

end Papers.arxiv_2006_06782
end
