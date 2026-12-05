module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schaden, Elisabeth Ullmann,
   "Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators", arXiv:2012.03658,
   https://arxiv.org/abs/2012.03658. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03658.BLUEModel
public import Papers.arxiv_2012_03658.ComplexityRates

/-!
# Asymptotic Complexity Bridge for Linear Unbiased Estimators

This module bridges the discrete Giles optimal allocation engine in
`Papers.arxiv_2012_03658.ComplexityRates` with the probability-space linear group estimator
model in `Papers.arxiv_2012_03658.BLUEModel`, formalizing the abstract multilevel complexity
engine, single-group Monte Carlo specialization, probability-space MLMC bridge, upper-threshold
sharpness counterexample, asymptotic complexity theorem for linear unbiased estimators, and
elliptic PDE rate regime witnesses under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_03658.exists_level_and_samples_complexity`,
  `Papers.arxiv_2012_03658.exists_level_and_samples_complexity_le_one`,
  `Papers.arxiv_2012_03658.exists_level_and_sample_mc_complexity`,
  `Papers.arxiv_2012_03658.exists_randomMLMCEstimator_complexity`,
  `Papers.arxiv_2012_03658.not_exists_uniform_complexity_const`
- `Papers.arxiv_2012_03658.saob_linearUnbiased_complexity_rates_of_constants`,
  `Papers.arxiv_2012_03658.saob_linearUnbiased_complexity_rates`
- `Papers.arxiv_2012_03658.exists_elliptic_complexity_cost_two`,
  `Papers.arxiv_2012_03658.exists_elliptic_complexity_cost_four`,
  `Papers.arxiv_2012_03658.exists_elliptic_complexity_cost_six`,
  `Papers.arxiv_2012_03658.exists_elliptic_mc_complexity_witness`

## Source correspondence

- `saob_asymptotic_siam_update.tex` (`arXiv:2012.03658`):
- `\label{theorem_saob_complexity_rates}` (`\label{equation_M0_saob}`--`\label{equation_M3_saob}`):
  `Papers.arxiv_2012_03658.saob_linearUnbiased_complexity_rates_of_constants`,
  `Papers.arxiv_2012_03658.saob_linearUnbiased_complexity_rates` (generalized to arbitrary real
  variance exponent $\gamma^{\mathrm{Var}} \in \mathbb{R}$ and upper tolerance threshold
  $\varepsilon \le \varepsilon_0$),
  `Papers.arxiv_2012_03658.exists_level_and_samples_complexity`,
  `Papers.arxiv_2012_03658.exists_level_and_samples_complexity_le_one`,
  `Papers.arxiv_2012_03658.exists_randomMLMCEstimator_complexity`, and
  `Papers.arxiv_2012_03658.not_exists_uniform_complexity_const`.
- `\label{corollary_mc_complexity_rate}` & `\label{equation_mc_asymptotic_cost}`:
  `Papers.arxiv_2012_03658.exists_level_and_sample_mc_complexity`.
- `\label{sec:numerics}`, &
  `\label{equation_theoretical_costs}`:
  `Papers.arxiv_2012_03658.exists_elliptic_complexity_cost_two`,
  `Papers.arxiv_2012_03658.exists_elliptic_complexity_cost_four`,
  `Papers.arxiv_2012_03658.exists_elliptic_complexity_cost_six`,
  `Papers.arxiv_2012_03658.exists_elliptic_mc_complexity_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03658

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators

/-! ### 1. Abstract Multilevel Complexity Engine -/

section MultilevelComplexityEngine

/-- Main asymptotic complexity engine for multilevel linear estimators: given geometric bias,
variance, and cost decay/growth bounds with $\gamma_{\mathrm{Bias}} > 0$,
$\gamma_{\mathrm{Var}} \in \mathbb{R}$, $\gamma_{\mathrm{Cost}} > 0$, and an upper tolerance
threshold $\varepsilon_0 > 0$, there exists $C > 0$ (independent of $\varepsilon$) such that for
every $0 < \varepsilon \le \varepsilon_0$, some level $L \ge 1$ and integer sample counts
$m : \mathrm{Fin}\,L \to \mathbb{N}$ ($m_k \ge 1$) achieve MSE $\le \varepsilon^2$ at total cost
at most $C \cdot \mathrm{multilevelComplexityRate}(\gamma_{\mathrm{Bias}},
\gamma_{\mathrm{Var}}, \gamma_{\mathrm{Cost}}, \varepsilon)$. -/
theorem exists_level_and_samples_complexity
    {γBias γVar γCost cBias cVar cCost ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost)
    (hcBias : 0 < cBias) (hcVar : 0 < cVar) (hcCost : 0 < cCost) (hε₀ : 0 < ε₀)
    {B : ℕ → ℝ} {V W : ℕ → ℕ → ℝ}
    (hB : ∀ L, 1 ≤ L → |B L| ≤ cBias * (2 : ℝ) ^ (-(L : ℝ) * γBias))
    (hV : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ V L k ∧ V L k ≤ cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar))
    (hW : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ W L k ∧ W L k ≤ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        B L ^ 2 + ∑ k : Fin L, V L k.val / (m k : ℝ) ≤ ε ^ 2 ∧
        ∑ k : Fin L, (m k : ℝ) * W L k.val ≤
          C * multilevelComplexityRate γBias γVar γCost ε := by
  obtain ⟨C, hC_pos, hC⟩ := mlmcOptimalSampleCount_optimalLevel_cost_le
    (γVar := γVar) hγBias hγCost hcBias hcVar hcCost hε₀
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  set L : ℕ := optimalLevel cBias γBias ε
  set U : ℕ → ℝ := gilesUpperVar cVar γVar
  set Wtilde : ℕ → ℝ := gilesUpperCost cCost γCost
  set mNat : ℕ → ℕ := mlmcOptimalSampleCount L (ε ^ 2) U Wtilde
  have hL : 1 ≤ L := one_le_optimalLevel cBias γBias ε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine ⟨L, hL, fun k ↦ mNat k.val, ?_, ?_, ?_⟩
  · intro k
    exact mlmcOptimalSampleCount_pos hL hε2
      (fun j _ ↦ gilesUpperVar_pos hcVar γVar j)
      (fun j _ ↦ gilesUpperCost_pos hcCost γCost j) k.isLt
  · have h_mse := mlmcOptimalSampleCount_optimalLevel_mse_le
      (γVar := γVar) (γCost := γCost)
      hcBias hγBias hcVar hcCost hε (hB L hL) (fun k hk ↦ (hV L hL k hk).2)
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ V L k / (mNat k : ℝ))]
    dsimp only [L, mNat, U, Wtilde] at h_mse ⊢
    rw [gilesUpperVar_def, gilesUpperCost_def]
    simpa only [mlmcTotalVariance_apply] using h_mse
  · have h_cost := hC ε hε hε_le (W L) (fun k hk ↦ (hW L hL k hk).2)
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (mNat k : ℝ) * W L k)]
    dsimp only [L, mNat, U, Wtilde] at h_cost ⊢
    rw [gilesUpperVar_def, gilesUpperCost_def]
    simpa only [mlmcTotalCost_apply] using h_cost

/-- Specialization of `Papers.arxiv_2012_03658.exists_level_and_samples_complexity` to the
standard asymptotic regime $0 < \varepsilon \le 1$. -/
theorem exists_level_and_samples_complexity_le_one
    {γBias γVar γCost cBias cVar cCost : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost)
    (hcBias : 0 < cBias) (hcVar : 0 < cVar) (hcCost : 0 < cCost)
    {B : ℕ → ℝ} {V W : ℕ → ℕ → ℝ}
    (hB : ∀ L, 1 ≤ L → |B L| ≤ cBias * (2 : ℝ) ^ (-(L : ℝ) * γBias))
    (hV : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ V L k ∧ V L k ≤ cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar))
    (hW : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ W L k ∧ W L k ≤ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1 →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        B L ^ 2 + ∑ k : Fin L, V L k.val / (m k : ℝ) ≤ ε ^ 2 ∧
        ∑ k : Fin L, (m k : ℝ) * W L k.val ≤
          C * multilevelComplexityRate γBias γVar γCost ε :=
  exists_level_and_samples_complexity hγBias hγCost hcBias hcVar hcCost zero_lt_one hB hV hW

/-- Single-group Monte Carlo asymptotic complexity theorem obtained by specializing
`Papers.arxiv_2012_03658.exists_level_and_samples_complexity` to $\gamma_{\mathrm{Var}} = 0$ and
a single active level group at index $L - 1$: for $0 < \varepsilon \le \varepsilon_0$, some level
$L \ge 1$ and sample count $m \ge 1$ achieve MSE $\le \varepsilon^2$ at cost
$\le C \varepsilon^{-2 - \gamma_{\mathrm{Cost}} / \gamma_{\mathrm{Bias}}}$. -/
theorem exists_level_and_sample_mc_complexity
    {γBias γCost cBias cVar cCost ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost)
    (hcBias : 0 < cBias) (hcVar : 0 < cVar) (hcCost : 0 < cCost) (hε₀ : 0 < ε₀)
    {B V W : ℕ → ℝ}
    (hB : ∀ ℓ, 1 ≤ ℓ → |B ℓ| ≤ cBias * (2 : ℝ) ^ (-(ℓ : ℝ) * γBias))
    (hV : ∀ ℓ, 1 ≤ ℓ → 0 ≤ V ℓ ∧ V ℓ ≤ cVar)
    (hW : ∀ ℓ, 1 ≤ ℓ → 0 ≤ W ℓ ∧ W ℓ ≤ cCost * (2 : ℝ) ^ ((ℓ : ℝ) * γCost)) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : ℕ, 1 ≤ m ∧
        B L ^ 2 + V L / (m : ℝ) ≤ ε ^ 2 ∧
        (m : ℝ) * W L ≤ C * ε ^ (-2 - γCost / γBias) := by
  classical
  let V' : ℕ → ℕ → ℝ := fun L k ↦ if k + 1 = L then V L else 0
  let W' : ℕ → ℕ → ℝ := fun L k ↦ if k + 1 = L then W L else 0
  have hV' : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ V' L k ∧ V' L k ≤ cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * 0) := by
    intro L hL k _
    dsimp [V']
    rw [mul_zero, Real.rpow_zero, mul_one]
    split_ifs
    · exact hV L hL
    · exact ⟨le_rfl, hcVar.le⟩
  have hW' : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ W' L k ∧ W' L k ≤ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost) := by
    intro L hL k _
    dsimp [W']
    split_ifs with hk
    · rw [hk]
      exact hW L hL
    · exact ⟨le_rfl, mul_nonneg hcCost.le (Real.rpow_nonneg zero_le_two _)⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_level_and_samples_complexity
    (γVar := 0) hγBias hγCost hcBias hcVar hcCost hε₀ hB hV' hW'
  refine ⟨C₁ * (ε₀ ^ 2 + 1), mul_pos hC₁_pos (by positivity), fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, mVec, hm_pos, hm_mse, hm_cost⟩ := hC₁ ε hε hε_le
  let i₀ : Fin L := ⟨L - 1, by omega⟩
  have hi₀_eq : i₀.val + 1 = L := by dsimp [i₀]; omega
  refine ⟨L, hL, mVec i₀, hm_pos i₀, ?_, ?_⟩
  · have h_sumV : ∑ k : Fin L, V' L k.val / (mVec k : ℝ) = V L / (mVec i₀ : ℝ) := by
      rw [sum_eq_single i₀]
      · simp [V', hi₀_eq]
      · intro k _ hk_ne
        have hk_lt : k.val + 1 ≠ L := by
          intro h_eq
          apply hk_ne
          ext
          dsimp [i₀]
          omega
        simp [V', hk_lt]
      · intro h_abs
        exact absurd (mem_univ i₀) h_abs
    linarith
  · have h_sumW : ∑ k : Fin L, (mVec k : ℝ) * W' L k.val = (mVec i₀ : ℝ) * W L := by
      rw [sum_eq_single i₀]
      · simp [W', hi₀_eq]
      · intro k _ hk_ne
        have hk_lt : k.val + 1 ≠ L := by
          intro h_eq
          apply hk_ne
          ext
          dsimp [i₀]
          omega
        simp [W', hk_lt]
      · intro h_abs
        exact absurd (mem_univ i₀) h_abs
    have h_rate_eq : multilevelComplexityRate γBias 0 γCost ε =
        ε ^ (-γCost / γBias) + ε ^ (-2 - γCost / γBias) := by
      rw [multilevelComplexityRate_of_gt hγCost ε, sub_zero]
    have h_first_term : ε ^ (-γCost / γBias) ≤ ε₀ ^ 2 * ε ^ (-2 - γCost / γBias) := by
      have h_eq : ε ^ (-γCost / γBias) = ε ^ (2 : ℝ) * ε ^ (-2 - γCost / γBias) := by
        rw [← Real.rpow_add hε]
        congr 1
        ring
      rw [h_eq, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hε_le 2) (by positivity)
    have h_rate_le : multilevelComplexityRate γBias 0 γCost ε ≤
        (ε₀ ^ 2 + 1) * ε ^ (-2 - γCost / γBias) := by
      rw [h_rate_eq]
      linarith
    calc (mVec i₀ : ℝ) * W L
        = ∑ k : Fin L, (mVec k : ℝ) * W' L k.val := h_sumW.symm
      _ ≤ C₁ * multilevelComplexityRate γBias 0 γCost ε := hm_cost
      _ ≤ C₁ * ((ε₀ ^ 2 + 1) * ε ^ (-2 - γCost / γBias)) :=
          mul_le_mul_of_nonneg_left h_rate_le hC₁_pos.le
      _ = C₁ * (ε₀ ^ 2 + 1) * ε ^ (-2 - γCost / γBias) := by ring

/-- End-to-end probability-space complexity bound for `ProbabilityTheory.randomMLMCEstimator`
with `ProbabilityTheory.mlmcOptimalSampleCount` at `Papers.arxiv_2012_03658.optimalLevel`. -/
theorem exists_randomMLMCEstimator_complexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γBias γVar γCost cBias cVar cCost ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost)
    (hcBias : 0 < cBias) (hcVar : 0 < cVar) (hcCost : 0 < cCost) (hε₀ : 0 < ε₀)
    {Q : Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Y : ℕ → ℕ → Ω → ℝ} {V W : ℕ → ℝ}
    (hQ : Integrable Q μ) (hqHat : ∀ ℓ, Integrable (qHat ℓ) μ)
    (hmem : ∀ ℓ n, MemLp (Y ℓ n) 2 μ)
    (hindep : (Set.univ : Set (ℕ × ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ n, variance (Y ℓ n) μ = V ℓ)
    (hB : ∀ L, 1 ≤ L →
      |∫ ω, (qHat (L - 1) ω - Q ω) ∂μ| ≤ cBias * (2 : ℝ) ^ (-(L : ℝ) * γBias))
    (hV : ∀ k, V k ≤ cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar))
    (hW : ∀ k, W k ≤ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ N : ℕ → ℕ,
        (∀ ℓ < L, 1 ≤ N ℓ) ∧
        meanSquaredError (randomMLMCEstimator L N Y) (∫ ω, Q ω ∂μ) μ ≤ ε ^ 2 ∧
        mlmcTotalCost L (fun ℓ ↦ (N ℓ : ℝ)) W ≤
          C * multilevelComplexityRate γBias γVar γCost ε := by
  obtain ⟨C, hC_pos, hC⟩ := mlmcOptimalSampleCount_optimalLevel_cost_le
    (γVar := γVar) hγBias hγCost hcBias hcVar hcCost hε₀
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  set L : ℕ := optimalLevel cBias γBias ε
  set U : ℕ → ℝ := gilesUpperVar cVar γVar
  set Wtilde : ℕ → ℝ := gilesUpperCost cCost γCost
  set N : ℕ → ℕ := mlmcOptimalSampleCount L (ε ^ 2) U Wtilde
  have hL : 1 ≤ L := one_le_optimalLevel cBias γBias ε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hN_pos : ∀ ℓ < L, 1 ≤ N ℓ := fun ℓ hℓ ↦
    mlmcOptimalSampleCount_pos hL hε2
      (fun j _ ↦ gilesUpperVar_pos hcVar γVar j)
      (fun j _ ↦ gilesUpperCost_pos hcCost γCost j) hℓ
  have hindep_sigma :
      (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
        (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ) := by
    intro p _ q _ hpq
    apply hindep (Set.mem_univ (p.1, p.2)) (Set.mem_univ (q.1, q.2))
    intro h_eq
    apply hpq
    cases p
    cases q
    cases h_eq
    rfl
  have h_mse_eq := meanSquaredError_randomMLMCEstimator_eq hL
    (fun ℓ hℓ ↦ Nat.succ_le_iff.mp (hN_pos ℓ hℓ))
    (fun ℓ _ ↦ hqHat ℓ) hQ
    (fun ℓ _ n _ ↦ hmem ℓ n)
    hindep_sigma
    (fun ℓ _ n _ ↦ hmean ℓ n)
    (fun ℓ _ n _ ↦ hvar ℓ n)
  have h_mse_le := mlmcOptimalSampleCount_optimalLevel_mse_le
    (γVar := γVar) (γCost := γCost)
    hcBias hγBias hcVar hcCost hε (hB L hL) (fun k _ ↦ hV k)
  rw [← mlmcTotalVariance_apply] at h_mse_eq
  refine ⟨L, hL, N, hN_pos, ?_, ?_⟩
  · dsimp only [L, N, U, Wtilde] at h_mse_eq h_mse_le ⊢
    rw [gilesUpperVar_def, gilesUpperCost_def] at h_mse_eq ⊢
    linarith
  · have h_cost := hC ε hε hε_le W (fun k _ ↦ hW k)
    dsimp only [L, N, U, Wtilde] at h_cost ⊢
    rw [gilesUpperVar_def, gilesUpperCost_def]
    exact h_cost

/-- Necessity of the upper tolerance threshold $\varepsilon \le \varepsilon_0$: for any rate
parameters $\gamma_{\mathrm{Bias}} > 0$, $\gamma_{\mathrm{Var}} \in \mathbb{R}$,
$\gamma_{\mathrm{Cost}} > 0$ and constants $c_{\mathrm{Bias}}, c_{\mathrm{Var}},
c_{\mathrm{Cost}} > 0$, no single constant $C > 0$ can bound the cost of positive-sample
estimators by $C \cdot \mathrm{multilevelComplexityRate}(\gamma_{\mathrm{Bias}},
\gamma_{\mathrm{Var}}, \gamma_{\mathrm{Cost}}, \varepsilon)$ uniformly for all $\varepsilon > 0$
when the per-sample cost is bounded below at level $0$ (witnessed by the admissible geometric
family satisfying all rate assumptions). -/
theorem not_exists_uniform_complexity_const
    {γBias γVar γCost cBias cVar cCost : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost)
    (hcBias : 0 < cBias) (hcVar : 0 < cVar) (hcCost : 0 < cCost) :
    let B : ℕ → ℝ := fun L ↦ cBias * (2 : ℝ) ^ (-(L : ℝ) * γBias)
    let V : ℕ → ℕ → ℝ := fun _ k ↦ cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar)
    let W : ℕ → ℕ → ℝ := fun _ k ↦ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)
    (∀ L, 1 ≤ L → |B L| ≤ cBias * (2 : ℝ) ^ (-(L : ℝ) * γBias)) ∧
    (∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ V L k ∧ V L k ≤ cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar)) ∧
    (∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ W L k ∧ W L k ≤ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)) ∧
    ¬ ∃ C > 0, ∀ ε > 0,
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        B L ^ 2 + ∑ k : Fin L, V L k.val / (m k : ℝ) ≤ ε ^ 2 ∧
        ∑ k : Fin L, (m k : ℝ) * W L k.val ≤
          C * multilevelComplexityRate γBias γVar γCost ε := by
  intro B V W
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _
    rw [abs_of_nonneg (mul_nonneg hcBias.le (Real.rpow_nonneg zero_le_two _))]
  · intro L _ k _
    exact ⟨mul_nonneg hcVar.le (Real.rpow_nonneg zero_le_two _), le_rfl⟩
  · intro L _ k _
    exact ⟨mul_nonneg hcCost.le (Real.rpow_nonneg zero_le_two _), le_rfl⟩
  · rintro ⟨C, hC_pos, hC⟩
    set w₀ : ℝ := cCost * (2 : ℝ) ^ γCost
    have hw₀_pos : 0 < w₀ := mul_pos hcCost (Real.rpow_pos_of_pos two_pos _)
    set δ : ℝ := min (γCost / γBias) 1
    have hδ_pos : 0 < δ := lt_min (div_pos hγCost hγBias) zero_lt_one
    set A : ℝ := 5 * C / w₀ + 1
    have hA_gt1 : 1 < A := by
      have h_pos : 0 < 5 * C / w₀ := by positivity
      linarith
    set ε : ℝ := A ^ (1 / δ)
    have hε_gt1 : 1 < ε := Real.one_lt_rpow hA_gt1 (one_div_pos.mpr hδ_pos)
    have hε_pos : 0 < ε := zero_lt_one.trans hε_gt1
    obtain ⟨L, hL, m, hm_pos, _, hm_cost⟩ := hC ε hε_pos
    have h_cost_lb : w₀ ≤ ∑ k : Fin L, (m k : ℝ) * W L k.val := by
      let k₀ : Fin L := ⟨0, hL⟩
      have hm₀ : (1 : ℝ) ≤ (m k₀ : ℝ) := Nat.one_le_cast.mpr (hm_pos k₀)
      have h_term0 : w₀ ≤ (m k₀ : ℝ) * W L k₀.val := by
        have hW₀ : W L k₀.val = w₀ := by
          dsimp [W, k₀, w₀]
          norm_num
        rw [hW₀]
        exact le_mul_of_one_le_left hw₀_pos.le hm₀
      have h_nonneg : ∀ k ∈ univ, 0 ≤ (m k : ℝ) * W L k.val := by
        intro k _
        exact mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg hcCost.le (Real.rpow_nonneg zero_le_two _))
      exact h_term0.trans (single_le_sum h_nonneg (mem_univ k₀))
    have h_rate_le := multilevelComplexityRate_le_of_one_le
      (γVar := γVar) (γCost := γCost) hγBias hε_gt1.le
    have h_pow_eq : ε ^ (-δ) = A⁻¹ := by
      dsimp [ε]
      rw [← Real.rpow_mul (zero_lt_one.trans hA_gt1).le]
      have h_exp : 1 / δ * -δ = -1 := by field_simp [hδ_pos.ne']
      rw [h_exp, Real.rpow_neg_one]
    have h_ub : C * multilevelComplexityRate γBias γVar γCost ε < w₀ := by
      have h1 : C * multilevelComplexityRate γBias γVar γCost ε ≤ 5 * C * A⁻¹ := by
        calc C * multilevelComplexityRate γBias γVar γCost ε
            ≤ C * (5 * ε ^ (-δ)) := mul_le_mul_of_nonneg_left h_rate_le hC_pos.le
          _ = 5 * C * A⁻¹ := by rw [h_pow_eq]; ring
      have h2 : 5 * C * A⁻¹ < w₀ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ (zero_lt_one.trans hA_gt1)]
        have hA_mul : w₀ * A = 5 * C + w₀ := by
          dsimp [A]
          field_simp [hw₀_pos.ne']
        linarith
      exact h1.trans_lt h2
    linarith

end MultilevelComplexityEngine

/-! ### 2. Linear Unbiased Estimator Complexity on a Probability Space -/

section LinearUnbiasedComplexity

/-- Asymptotic complexity rate theorem for linear unbiased estimators on a probability space
with separate bias, variance, and cost constants $c_{\mathrm{Bias}}, c_{\mathrm{Var}},
c_{\mathrm{Cost}} > 0$ and arbitrary real variance exponent
$\gamma_{\mathrm{Var}} \in \mathbb{R}$: under the group-support and unbiasedness, geometric bias,
geometric group-variance, and nonnegative geometric group-cost hypotheses, for every upper
tolerance threshold $\varepsilon_0 > 0$ there exists $C > 0$ such that for all
$0 < \varepsilon \le \varepsilon_0$, some level $L \ge 1$ and positive sample allocation
$m : \mathrm{Fin}\,L \to \mathbb{N}$ achieve MSE $\le \varepsilon^2$ on `SampleSpace` at total
cost at most $C \cdot \mathrm{multilevelComplexityRate}(\gamma_{\mathrm{Bias}},
\gamma_{\mathrm{Var}}, \gamma_{\mathrm{Cost}}, \varepsilon)$. -/
theorem saob_linearUnbiased_complexity_rates_of_constants
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γBias γVar γCost cBias cVar cCost ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost)
    (hcBias : 0 < cBias) (hcVar : 0 < cVar) (hcCost : 0 < cCost) (hε₀ : 0 < ε₀)
    {Z₀ : Ω → ℝ} {Z : (L : ℕ) → Fin L → Ω → ℝ} (hZ : ∀ L ℓ, MemLp (Z L ℓ) 2 μ)
    {S : (L : ℕ) → Fin L → Finset (Fin L)}
    {α : (L : ℕ) → Fin L → ℝ}
    {β : (L : ℕ) → Fin L → Fin L → ℝ}
    {w : (L : ℕ) → Fin L → ℝ}
    (hM0 : ∀ L, 1 ≤ L → (∀ k ℓ, ℓ ∉ S L k → β L k ℓ = 0) ∧ ∑ k : Fin L, β L k = α L)
    (hM1 : ∀ L, 1 ≤ L →
      |α L ⬝ᵥ modelMean (Z L) μ - ∫ ω, Z₀ ω ∂μ| ≤ cBias * (2 : ℝ) ^ (-(L : ℝ) * γBias))
    (hM2 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      β L k ⬝ᵥ (modelCovMatrix (Z L) μ *ᵥ β L k) ≤
        cVar * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * γVar))
    (hM3 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      0 ≤ ∑ ℓ ∈ S L k, w L ℓ ∧
        ∑ ℓ ∈ S L k, w L ℓ ≤ cCost * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost)) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        meanSquaredError (linearGroupEstimator (Z L) (S L) m (β L))
          (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ m) ≤ ε ^ 2 ∧
        (∑ k : Fin L, (m k : ℝ) * ∑ ℓ ∈ S L k, w L ℓ) ≤
          C * multilevelComplexityRate γBias γVar γCost ε := by
  let V : ℕ → ℕ → ℝ := fun L k ↦
    if hk : k < L then β L ⟨k, hk⟩ ⬝ᵥ (modelCovMatrix (Z L) μ *ᵥ β L ⟨k, hk⟩) else 0
  let W : ℕ → ℕ → ℝ := fun L k ↦ if hk : k < L then ∑ ℓ ∈ S L ⟨k, hk⟩, w L ℓ else 0
  have hV' : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ V L k ∧ V L k ≤ cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar) := by
    intro L hL k hk
    dsimp only [V]
    split_ifs
    refine ⟨?_, hM2 L hL ⟨k, hk⟩⟩
    simpa only [star_trivial] using
      (posSemidef_modelCovMatrix (hZ L)).dotProduct_mulVec_nonneg (β L ⟨k, hk⟩)
  have hW' : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ W L k ∧ W L k ≤ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost) := by
    intro L hL k hk
    dsimp only [W]
    split_ifs
    exact hM3 L hL ⟨k, hk⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_level_and_samples_complexity
    hγBias hγCost hcBias hcVar hcCost hε₀ hM1 hV' hW'
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hC ε hε hε_le
  refine ⟨L, hL, m, hm_pos, ?_, ?_⟩
  · have hzero : ∀ k : Fin L, m k = 0 → β L k = 0 :=
      fun k hmk ↦ absurd hmk (Nat.pos_iff_ne_zero.mp (hm_pos k))
    have hmse_eq := meanSquaredError_linearGroupEstimator (hZ L) Z₀ (hM0 L hL).1 hzero
    have hsum_var : groupVarianceSum (modelCovMatrix (Z L) μ) m (β L) =
        ∑ k : Fin L, V L k.val / (m k : ℝ) := by
      rw [groupVarianceSum_apply]
      refine sum_congr rfl fun k _ ↦ ?_
      have hmk_ne : m k ≠ 0 := Nat.pos_iff_ne_zero.mp (hm_pos k)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmk_ne), inv_mul_eq_div]
      have hk : k.val < L := k.isLt
      dsimp only [V]
      split_ifs
      rw [Fin.eta]
    rw [hmse_eq, (hM0 L hL).2, hsum_var]
    exact hm_mse
  · have hsum_cost : ∑ k : Fin L, (m k : ℝ) * ∑ ℓ ∈ S L k, w L ℓ =
        ∑ k : Fin L, (m k : ℝ) * W L k.val := by
      refine sum_congr rfl fun k _ ↦ ?_
      have hk : k.val < L := k.isLt
      dsimp only [W]
      split_ifs
      rw [Fin.eta]
    rw [hsum_cost]
    exact hm_cost

/-- Single-constant asymptotic complexity rate theorem for linear unbiased estimators on a
probability space: specializes
`Papers.arxiv_2012_03658.saob_linearUnbiased_complexity_rates_of_constants` to a single
uniform constant $c > 0$ while retaining arbitrary real variance exponent
$\gamma_{\mathrm{Var}} \in \mathbb{R}$ and upper tolerance threshold $\varepsilon_0 > 0$. -/
theorem saob_linearUnbiased_complexity_rates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γBias γVar γCost c ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost) (hc : 0 < c) (hε₀ : 0 < ε₀)
    {Z₀ : Ω → ℝ} {Z : (L : ℕ) → Fin L → Ω → ℝ} (hZ : ∀ L ℓ, MemLp (Z L ℓ) 2 μ)
    {S : (L : ℕ) → Fin L → Finset (Fin L)}
    {α : (L : ℕ) → Fin L → ℝ}
    {β : (L : ℕ) → Fin L → Fin L → ℝ}
    {w : (L : ℕ) → Fin L → ℝ}
    (hM0 : ∀ L, 1 ≤ L → (∀ k ℓ, ℓ ∉ S L k → β L k ℓ = 0) ∧ ∑ k : Fin L, β L k = α L)
    (hM1 : ∀ L, 1 ≤ L →
      |α L ⬝ᵥ modelMean (Z L) μ - ∫ ω, Z₀ ω ∂μ| ≤ c * (2 : ℝ) ^ (-(L : ℝ) * γBias))
    (hM2 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      β L k ⬝ᵥ (modelCovMatrix (Z L) μ *ᵥ β L k) ≤
        c * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * γVar))
    (hM3 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      0 ≤ ∑ ℓ ∈ S L k, w L ℓ ∧
        ∑ ℓ ∈ S L k, w L ℓ ≤ c * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost)) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        meanSquaredError (linearGroupEstimator (Z L) (S L) m (β L))
          (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ m) ≤ ε ^ 2 ∧
        (∑ k : Fin L, (m k : ℝ) * ∑ ℓ ∈ S L k, w L ℓ) ≤
          C * multilevelComplexityRate γBias γVar γCost ε :=
  saob_linearUnbiased_complexity_rates_of_constants
    hγBias hγCost hc hc hc hε₀ hZ hM0 hM1 hM2 hM3

end LinearUnbiasedComplexity

/-! ### 3. Elliptic PDE Rate Witnesses -/

section EllipticPDERateWitnesses

private lemma exists_elliptic_complexity_helper {γCost cCost ε₀ : ℝ}
    (hγCost : 0 < γCost) (hcCost : 0 < cCost) (hε₀ : 0 < ε₀) :
    let B : ℕ → ℝ := fun L ↦ (2 : ℝ) ^ (-(L : ℝ) * 2)
    let V : ℕ → ℕ → ℝ := fun _ k ↦ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * 4)
    let W : ℕ → ℕ → ℝ := fun _ k ↦ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        B L ^ 2 + ∑ k : Fin L, V L k.val / (m k : ℝ) ≤ ε ^ 2 ∧
        ∑ k : Fin L, (m k : ℝ) * W L k.val ≤ C * multilevelComplexityRate 2 4 γCost ε := by
  intro B V W
  have hB : ∀ L, 1 ≤ L → |B L| ≤ 1 * (2 : ℝ) ^ (-(L : ℝ) * 2) := by
    intro L _
    rw [one_mul, abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  have hV : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ V L k ∧ V L k ≤ 1 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * 4) := by
    intro L _ k _
    rw [one_mul]
    exact ⟨Real.rpow_nonneg zero_le_two _, le_rfl⟩
  have hW : ∀ L, 1 ≤ L → ∀ k < L,
      0 ≤ W L k ∧ W L k ≤ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost) := by
    intro L _ k _
    exact ⟨mul_nonneg hcCost.le (Real.rpow_nonneg zero_le_two _), le_rfl⟩
  exact exists_level_and_samples_complexity (γBias := 2) (γVar := 4) (γCost := γCost)
    (cBias := 1) (cVar := 1) (cCost := cCost)
    zero_lt_two hγCost zero_lt_one zero_lt_one hcCost hε₀ hB hV hW

/-- Concrete witness for the $\gamma_{\mathrm{Cost}} < \gamma_{\mathrm{Var}}$ regime
($\gamma_{\mathrm{Bias}} = 2$, $\gamma_{\mathrm{Var}} = 4$, $\gamma_{\mathrm{Cost}} = 2$,
corresponding to two-dimensional piecewise linear finite element discretization with geometric
cost rate $2$): for every tolerance bound $\varepsilon_0 > 0$, complexity is bounded by
$C (\varepsilon^{-1} + \varepsilon^{-2})$. -/
theorem exists_elliptic_complexity_cost_two {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let B : ℕ → ℝ := fun L ↦ (2 : ℝ) ^ (-(L : ℝ) * 2)
    let V : ℕ → ℕ → ℝ := fun _ k ↦ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * 4)
    let W : ℕ → ℕ → ℝ := fun _ k ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * 2)
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        B L ^ 2 + ∑ k : Fin L, V L k.val / (m k : ℝ) ≤ ε ^ 2 ∧
        ∑ k : Fin L, (m k : ℝ) * W L k.val ≤ C * (ε ^ (-1 : ℝ) + ε ^ (-2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_elliptic_complexity_helper (γCost := 2) (cCost := 1)
    zero_lt_two zero_lt_one hε₀
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hC ε hε hε_le
  have h_rate : multilevelComplexityRate 2 4 2 ε = ε ^ (-1 : ℝ) + ε ^ (-2 : ℝ) := by
    rw [multilevelComplexityRate_of_lt (by norm_num : (2 : ℝ) < 4)]
    norm_num
  have hm_cost' : ∑ k : Fin L, (m k : ℝ) * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * 2) ≤
      C * (ε ^ (-1 : ℝ) + ε ^ (-2 : ℝ)) := by
    simpa only [one_mul, h_rate] using hm_cost
  exact ⟨L, hL, m, hm_pos, hm_mse, hm_cost'⟩

/-- Concrete witness for the $\gamma_{\mathrm{Cost}} = \gamma_{\mathrm{Var}}$ transition regime
($\gamma_{\mathrm{Bias}} = 2$, $\gamma_{\mathrm{Var}} = 4$, $\gamma_{\mathrm{Cost}} = 4$):
for every tolerance bound $\varepsilon_0 > 0$, complexity is bounded by
$C (\varepsilon^{-2} + \varepsilon^{-2} (\log \varepsilon)^2)$. -/
theorem exists_elliptic_complexity_cost_four {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let B : ℕ → ℝ := fun L ↦ (2 : ℝ) ^ (-(L : ℝ) * 2)
    let V : ℕ → ℕ → ℝ := fun _ k ↦ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * 4)
    let W : ℕ → ℕ → ℝ := fun _ k ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * 4)
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        B L ^ 2 + ∑ k : Fin L, V L k.val / (m k : ℝ) ≤ ε ^ 2 ∧
        ∑ k : Fin L, (m k : ℝ) * W L k.val ≤
          C * (ε ^ (-2 : ℝ) + ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_elliptic_complexity_helper (γCost := 4) (cCost := 1)
    (by norm_num) zero_lt_one hε₀
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hC ε hε hε_le
  have h_rate : multilevelComplexityRate 2 4 4 ε =
      ε ^ (-2 : ℝ) + ε ^ (-2 : ℝ) * (Real.log ε) ^ 2 := by
    rw [multilevelComplexityRate_of_eq (rfl : (4 : ℝ) = 4)]
    norm_num
  have hm_cost' : ∑ k : Fin L, (m k : ℝ) * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * 4) ≤
      C * (ε ^ (-2 : ℝ) + ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by
    simpa only [one_mul, h_rate] using hm_cost
  exact ⟨L, hL, m, hm_pos, hm_mse, hm_cost'⟩

/-- Concrete witness for the $\gamma_{\mathrm{Cost}} > \gamma_{\mathrm{Var}}$ regime
($\gamma_{\mathrm{Bias}} = 2$, $\gamma_{\mathrm{Var}} = 4$, $\gamma_{\mathrm{Cost}} = 6$,
with artificial cost $10^{-6} \cdot 2^{6(k+1)}$ matching the elliptic PDE test
configuration): for every tolerance bound $\varepsilon_0 > 0$, complexity is bounded by
$C (2 \varepsilon^{-3})$. -/
theorem exists_elliptic_complexity_cost_six {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let B : ℕ → ℝ := fun L ↦ (2 : ℝ) ^ (-(L : ℝ) * 2)
    let V : ℕ → ℕ → ℝ := fun _ k ↦ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * 4)
    let W : ℕ → ℕ → ℝ := fun _ k ↦ (10 : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * 6)
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        B L ^ 2 + ∑ k : Fin L, V L k.val / (m k : ℝ) ≤ ε ^ 2 ∧
        ∑ k : Fin L, (m k : ℝ) * W L k.val ≤ C * (2 * ε ^ (-3 : ℝ)) := by
  have hcCost : 0 < (10 : ℝ) ^ (-6 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨C, hC_pos, hC⟩ := exists_elliptic_complexity_helper (γCost := 6)
    (cCost := (10 : ℝ) ^ (-6 : ℝ)) (by norm_num) hcCost hε₀
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hC ε hε hε_le
  have h_rate : multilevelComplexityRate 2 4 6 ε = 2 * ε ^ (-3 : ℝ) := by
    rw [multilevelComplexityRate_of_gt (by norm_num : (4 : ℝ) < 6)]
    norm_num
    ring
  exact ⟨L, hL, m, hm_pos, hm_mse, h_rate ▸ hm_cost⟩

/-- Concrete Monte Carlo witness ($\gamma_{\mathrm{Bias}} = 2$, $\gamma_{\mathrm{Cost}} = 6$,
artificial cost $10^{-6} \cdot 2^{6\ell}$): complexity is bounded by $C \varepsilon^{-5}$. -/
theorem exists_elliptic_mc_complexity_witness {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let B : ℕ → ℝ := fun ℓ ↦ (2 : ℝ) ^ (-(ℓ : ℝ) * 2)
    let V : ℕ → ℝ := fun _ ↦ 1
    let W : ℕ → ℝ := fun ℓ ↦ (10 : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ) * 6)
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : ℕ, 1 ≤ m ∧
        B L ^ 2 + V L / (m : ℝ) ≤ ε ^ 2 ∧
        (m : ℝ) * W L ≤ C * ε ^ (-5 : ℝ) := by
  intro B V W
  have hcCost : 0 < (10 : ℝ) ^ (-6 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hB : ∀ ℓ, 1 ≤ ℓ → |B ℓ| ≤ 1 * (2 : ℝ) ^ (-(ℓ : ℝ) * 2) := by
    intro ℓ _
    rw [one_mul, abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  have hV : ∀ ℓ, 1 ≤ ℓ → 0 ≤ V ℓ ∧ V ℓ ≤ 1 := by
    intro ℓ _
    exact ⟨zero_le_one, le_rfl⟩
  have hW : ∀ ℓ, 1 ≤ ℓ →
      0 ≤ W ℓ ∧ W ℓ ≤ (10 : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ) * 6) := by
    intro ℓ _
    exact ⟨mul_nonneg hcCost.le (Real.rpow_nonneg zero_le_two _), le_rfl⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_level_and_sample_mc_complexity
    (γBias := 2) (γCost := 6) (cBias := 1) (cVar := 1) (cCost := (10 : ℝ) ^ (-6 : ℝ))
    zero_lt_two (by norm_num) zero_lt_one zero_lt_one hcCost hε₀ hB hV hW
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm, hm_mse, hm_cost⟩ := hC ε hε hε_le
  have h_exp : (-2 - (6 : ℝ) / 2 : ℝ) = -5 := by norm_num
  exact ⟨L, hL, m, hm, hm_mse, h_exp ▸ hm_cost⟩

end EllipticPDERateWitnesses

end Papers.arxiv_2012_03658
