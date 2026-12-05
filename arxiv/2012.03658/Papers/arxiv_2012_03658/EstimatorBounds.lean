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

public import Papers.arxiv_2012_03658.SAOBOptimality
public import Papers.arxiv_2012_03658.RichardsonEstimates
public import Papers.arxiv_2012_03658.ComplexityBridge

/-!
# Asymptotic Cost Bounds for MC, MLMC, RE, Weighted RE, and SAOB Estimators

This module formalizes Sections 3.1--3.4 and the Table 4.2 rate derivations of Section 4 in
Daniel Schaden and Elisabeth Ullmann, *Asymptotic Analysis of Multilevel Best Linear Unbiased
Estimators* (`arXiv:2012.03658`).

## Main declarations

- Section 3.1 (Monte Carlo): `mcGroup`, `mcCoeff`, `mc_complexity_rates`, and `saob_bound_mc`.
- Section 3.2 (Multilevel Monte Carlo): `mlmcGroup`, `mlmcGroup_eq_pair`, `mlmcCoeff`,
  `mlmcCoeff_eq_single`, `mlmc_complexity_rates`,
  and `saob_bound_mlmc`.
- Section 3.3 (Richardson extrapolation): `reGroup`, `reDiffCoeff`,
  `re_complexity_rates_of_estimates`, `re_complexity_rates`, and
  `saob_bound_re`.
- Section 3.4 (Weighted Richardson extrapolation): `weightedREDiffCoeff`,
  `weighted_re_complexity_rates_of_estimates`, `weighted_re_complexity_rates`, and
  `saob_bound_weighted_re`.
- Section 4 Table 4.2: exact rate-exponent identities
  `table_elliptic_rate_mc_L`, `table_elliptic_rate_mlmc_L`, `table_elliptic_rate_saob_L_high`,
  `table_elliptic_rate_mc_re`, `table_elliptic_rate_wre2_re`, `table_elliptic_rate_re3_re`, and
  probability-space elliptic-PDE complexity instantiations `elliptic_saob_complexity_cost_two` and
  `elliptic_saob_complexity_cost_six`.

## Source correspondence

- `saob_asymptotic_siam_update.tex`: Section 3.1, Section 3.2, Section 3.3, Section 3.4,
  and Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03658

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Matrix

/-! ### 1. Section 3.1: Monte Carlo Estimator and SAOB Comparison -/

section MonteCarloBounds

/-- Single-group index family $S^1 = \{L - 1\}$ (0-based index for the finest model $Z_L$) used by
the standard Monte Carlo estimator $\widehat{\mu}^{\mathrm{MC}}_L$. -/
def mcGroup (L : ℕ) (hL : 1 ≤ L) : Fin 1 → Finset (Fin L) :=
  fun _ ↦ {⟨L - 1, by omega⟩}

lemma mcGroup_def (L : ℕ) (hL : 1 ≤ L) :
    mcGroup L hL = fun _ ↦ {⟨L - 1, by omega⟩} := by rfl

@[simp, grind =]
lemma mcGroup_apply (L : ℕ) (hL : 1 ≤ L) (k : Fin 1) :
    mcGroup L hL k = {⟨L - 1, by omega⟩} := by rfl

/-- Coefficient family $\beta^1 = e_L$ for the standard Monte Carlo estimator
$\widehat{\mu}^{\mathrm{MC}}_L$. -/
def mcCoeff (L : ℕ) (hL : 1 ≤ L) : Fin 1 → Fin L → ℝ :=
  fun _ ↦ Pi.single ⟨L - 1, by omega⟩ 1

lemma mcCoeff_def (L : ℕ) (hL : 1 ≤ L) :
    mcCoeff L hL = fun _ ↦ Pi.single ⟨L - 1, by omega⟩ 1 := by rfl

@[simp, grind =]
lemma mcCoeff_apply (L : ℕ) (hL : 1 ≤ L) (k : Fin 1) :
    mcCoeff L hL k = Pi.single ⟨L - 1, by omega⟩ 1 := by rfl

private lemma mcGroup_nonempty (L : ℕ) (hL : 1 ≤ L) (k : Fin 1) :
    (mcGroup L hL k).Nonempty :=
  ⟨⟨L - 1, by omega⟩, mem_singleton_self _⟩

private lemma mcGroup_injective (L : ℕ) (hL : 1 ≤ L) :
    Function.Injective (mcGroup L hL) := by
  intro k₁ k₂ _
  exact Subsingleton.elim k₁ k₂

private lemma mcCoeff_supp (L : ℕ) (hL : 1 ≤ L) (k : Fin 1) (ℓ : Fin L)
    (hℓ : ℓ ∉ mcGroup L hL k) : mcCoeff L hL k ℓ = 0 := by
  rw [mcGroup_apply, mem_singleton] at hℓ
  rw [mcCoeff_apply, Pi.single_eq_of_ne hℓ]

private lemma sum_mcCoeff (L : ℕ) (hL : 1 ≤ L) :
    ∑ k : Fin 1, mcCoeff L hL k = Pi.single ⟨L - 1, by omega⟩ 1 := by
  rw [Fin.sum_univ_one, mcCoeff_apply]

private lemma mc_meanSquaredError_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℕ} {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    (Z₀ : Ω → ℝ) (hL : 1 ≤ L) {m : ℕ} (hm : 1 ≤ m) :
    meanSquaredError
      (linearGroupEstimator Z (mcGroup L hL) (fun _ ↦ m) (mcCoeff L hL))
      (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ (fun _ ↦ m)) =
    (modelMean Z μ ⟨L - 1, by omega⟩ - ∫ ω, Z₀ ω ∂μ) ^ 2 +
      variance (Z ⟨L - 1, by omega⟩) μ / (m : ℝ) := by
  have hm0 : ∀ k : Fin 1, (fun _ : Fin 1 ↦ m) k = 0 → mcCoeff L hL k = 0 := by
    intro _ hmk
    dsimp only at hmk
    omega
  rw [meanSquaredError_linearGroupEstimator hZ Z₀ (mcCoeff_supp L hL) hm0, sum_mcCoeff]
  have hdot : (Pi.single ⟨L - 1, by omega⟩ (1 : ℝ)) ⬝ᵥ modelMean Z μ =
      modelMean Z μ ⟨L - 1, by omega⟩ := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot, groupVarianceSum_apply, Fin.sum_univ_one]
  have hm_ne : m ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), mcCoeff_apply, inv_mul_eq_div]
  have hquad : (Pi.single ⟨L - 1, by omega⟩ (1 : ℝ)) ⬝ᵥ
      (modelCovMatrix Z μ *ᵥ Pi.single ⟨L - 1, by omega⟩ 1) =
      variance (Z ⟨L - 1, by omega⟩) μ := by
    simp [dotProduct, mulVec, Pi.single_apply, modelCovMatrix_apply,
      covariance_self (hZ _).aemeasurable]
  rw [hquad]

private lemma mc_allocationCost_eq {L : ℕ} (w : Fin L → ℝ) (hL : 1 ≤ L) (m : ℕ) :
    allocationCost w (mcGroup L hL) (fun _ ↦ m) = (m : ℝ) * w ⟨L - 1, by omega⟩ := by
  rw [allocationCost_apply, Fin.sum_univ_one, groupCost_apply, mcGroup_apply, sum_singleton]

/-- Monte Carlo asymptotic cost bound: under `(MC, M1)`,
`(MC, M2)`, and `(MC, M3)` with $\gamma_{\mathrm{Bias}}, \gamma_{\mathrm{Cost}} > 0$ and
$0 < \varepsilon_0$, there exists $C > 0$ such that for every $0 < \varepsilon \le \varepsilon_0$,
some level $L \ge 1$ and sample count $m \ge 1$ achieve $\mathrm{MSE} \le \varepsilon^2$ on
`SampleSpace` at cost $\le C \varepsilon^{-2 - \gamma_{\mathrm{Cost}} / \gamma_{\mathrm{Bias}}}$. -/
theorem mc_complexity_rates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γBias γCost c ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost) (hc : 0 < c) (hε₀ : 0 < ε₀)
    {Z₀ : Ω → ℝ} {Z : (L : ℕ) → Fin L → Ω → ℝ} (hZ : ∀ L ℓ, MemLp (Z L ℓ) 2 μ)
    {w : (L : ℕ) → Fin L → ℝ}
    (hM1 : ∀ (L : ℕ) (hL : 1 ≤ L),
      |modelMean (Z L) μ ⟨L - 1, by omega⟩ - ∫ ω, Z₀ ω ∂μ| ≤
        c * (2 : ℝ) ^ (-(L : ℝ) * γBias))
    (hM2 : ∀ (L : ℕ) (hL : 1 ≤ L),
      variance (Z L ⟨L - 1, by omega⟩) μ ≤ c)
    (hM3 : ∀ (L : ℕ) (hL : 1 ≤ L),
      0 ≤ w L ⟨L - 1, by omega⟩ ∧
        w L ⟨L - 1, by omega⟩ ≤ c * (2 : ℝ) ^ ((L : ℝ) * γCost)) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (L : ℕ) (hL : 1 ≤ L), ∃ m : ℕ, 1 ≤ m ∧
        meanSquaredError
          (linearGroupEstimator (Z L) (mcGroup L hL) (fun _ ↦ m) (mcCoeff L hL))
          (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ (fun _ ↦ m)) ≤ ε ^ 2 ∧
        allocationCost (w L) (mcGroup L hL) (fun _ ↦ m) ≤
          C * ε ^ (-2 - γCost / γBias) := by
  let B : ℕ → ℝ := fun L ↦ if hL : 1 ≤ L then
    modelMean (Z L) μ ⟨L - 1, by omega⟩ - ∫ ω, Z₀ ω ∂μ else 0
  let V : ℕ → ℝ := fun L ↦ if hL : 1 ≤ L then variance (Z L ⟨L - 1, by omega⟩) μ else 0
  let W : ℕ → ℝ := fun L ↦ if hL : 1 ≤ L then w L ⟨L - 1, by omega⟩ else 0
  have hB : ∀ L, 1 ≤ L → |B L| ≤ c * (2 : ℝ) ^ (-(L : ℝ) * γBias) := fun L hL ↦ by
    dsimp only [B]; rw [dite_eq_left hL]; exact hM1 L hL
  have hV : ∀ L, 1 ≤ L → 0 ≤ V L ∧ V L ≤ c := fun L hL ↦ by
    dsimp only [V]; rw [dite_eq_left hL]; exact ⟨variance_nonneg _ μ, hM2 L hL⟩
  have hW : ∀ L, 1 ≤ L → 0 ≤ W L ∧ W L ≤ c * (2 : ℝ) ^ ((L : ℝ) * γCost) := fun L hL ↦ by
    dsimp only [W]; rw [dite_eq_left hL]; exact hM3 L hL
  obtain ⟨C, hC_pos, hC⟩ := exists_level_and_sample_mc_complexity
    hγBias hγCost hc hc hc hε₀ hB hV hW
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm, hm_mse, hm_cost⟩ := hC ε hε hε_le
  refine ⟨L, hL, m, hm, ?_, ?_⟩
  · rw [mc_meanSquaredError_eq (hZ L) Z₀ hL hm]
    dsimp only [B, V] at hm_mse
    rwa [dite_eq_left hL, dite_eq_left hL] at hm_mse
  · rw [mc_allocationCost_eq]
    dsimp only [W] at hm_cost
    rwa [dite_eq_left hL] at hm_cost

/-- Upper complexity bound for $\mathrm{SAOB}_L$ and $\mathrm{SAOB}, q_L$ ($q \ge 1$) via
comparison with Monte Carlo. -/
theorem saob_bound_mc
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γBias γCost c ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost) (hc : 0 < c) (hε₀ : 0 < ε₀)
    {Z₀ : Ω → ℝ} {Z : (L : ℕ) → Fin L → Ω → ℝ}
    (hZ : ∀ L ℓ, MemLp (Z L ℓ) 2 μ)
    (hC : ∀ L, (modelCovMatrix (Z L) μ).PosDef)
    {w : (L : ℕ) → Fin L → ℝ} (hw : ∀ L ℓ, 0 < w L ℓ)
    (hM1 : ∀ (L : ℕ) (hL : 1 ≤ L),
      |modelMean (Z L) μ ⟨L - 1, by omega⟩ - ∫ ω, Z₀ ω ∂μ| ≤
        c * (2 : ℝ) ^ (-(L : ℝ) * γBias))
    (hM2 : ∀ (L : ℕ) (hL : 1 ≤ L),
      variance (Z L ⟨L - 1, by omega⟩) μ ≤ c)
    (hM3 : ∀ (L : ℕ) (hL : 1 ≤ L),
      w L ⟨L - 1, by omega⟩ ≤ c * (2 : ℝ) ^ ((L : ℝ) * γCost))
    {q : ℕ∞} (hq : (1 : ℕ∞) ≤ q) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (L : ℕ) (hL : 1 ≤ L) (p : ℝ) (mStar : AllModelGroups L → ℕ),
        0 < p ∧
        IsSAOBAllocation (modelCovMatrix (Z L) μ) (w L) (allModelGroup L)
          (Pi.single ⟨L - 1, by omega⟩ 1) p q mStar ∧
        meanSquaredError
          (blueEstimator μ (Z L) (allModelGroup L) mStar (Pi.single ⟨L - 1, by omega⟩ 1))
          (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost (w L) (allModelGroup L) mStar ≤
          C * ε ^ (-2 - γCost / γBias) := by
  obtain ⟨C, hC_pos, hMC⟩ := mc_complexity_rates hγBias hγCost hc hε₀ hZ
    hM1 hM2 (fun L hL ↦ ⟨(hw L _).le, hM3 L hL⟩)
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm, hm_mse, hm_cost⟩ := hMC ε hε hε_le
  have hcouple : ∀ k : Fin 1, q < ((mcGroup L hL k).card : ℕ∞) →
      (fun _ : Fin 1 ↦ m) k = 0 := fun k hlt ↦ by
    exfalso
    have hcard : ((mcGroup L hL k).card : ℕ∞) = 1 := by simp [mcGroup_apply]
    rw [hcard] at hlt
    exact not_lt.mpr hq hlt
  have hcomp := saob_complexity_optimal_allModelGroups (hZ L) (hC L) Z₀ (hw L)
    (mcGroup_nonempty L hL) (mcGroup_injective L hL) (mcCoeff_supp L hL)
    (fun _ hmk ↦ by omega) (sum_mcCoeff L hL) hcouple hm_mse hm_cost
  rcases hcomp with ⟨⟨mStar, hmStar⟩, hall⟩
  obtain ⟨hmse_star, _, hcost_star⟩ := hall mStar hmStar
  have hp_pos : 0 < allocationCost (w L) (mcGroup L hL) (fun _ ↦ m) := by
    rw [mc_allocationCost_eq]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (hw L _)
  exact ⟨L, hL, allocationCost (w L) (mcGroup L hL) (fun _ ↦ m),
    mStar, hp_pos, hmStar, hmse_star, hcost_star⟩

end MonteCarloBounds

/-! ### 2. Section 3.2: Multilevel Monte Carlo Estimator and SAOB Comparison -/

section MLMCBounds

/-- Model groups $S^1 = \{0\}$ and $S^k = \{k - 2, k - 1\}$ ($k \ge 2$, 0-based indices) for the
Multilevel Monte Carlo estimator $\widehat{\mu}^{\mathrm{MLMC}}_L$. -/
def mlmcGroup (L : ℕ) (k : Fin L) : Finset (Fin L) :=
  reModelGroup L 2 (k.val + 1)

lemma mlmcGroup_def (L : ℕ) (k : Fin L) :
    mlmcGroup L k = reModelGroup L 2 (k.val + 1) := by rfl

@[simp, grind =]
lemma mlmcGroup_apply (L : ℕ) (k : Fin L) :
    mlmcGroup L k = reModelGroup L 2 (k.val + 1) := by rfl

/-- Evaluation of `mlmcGroup` at level $0$ ($S^1 = \{0\}$) and at $k + 1$
($S^{k+2} = \{k, k + 1\}$). -/
theorem mlmcGroup_eq_pair {L : ℕ} (k : Fin L) :
    (k.val = 0 → mlmcGroup L k = {⟨0, Nat.zero_lt_of_lt k.isLt⟩}) ∧
    (1 ≤ k.val →
      mlmcGroup L k = {⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩, k}) := by
  have hkL : k.val + 1 ≤ L := k.isLt
  have h := reModelGroup_two_eq (L := L) (k := k.val + 1) (by omega) hkL
  constructor
  · intro hk0
    have h1 := h.1 (by omega)
    rw [mlmcGroup_apply, h1]
  · intro hk1
    have h2 := h.2 (by omega)
    rw [mlmcGroup_apply, h2]
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

/-- Telescoping difference coefficients $\beta^1 = e_0$, $\beta^k = e_{k-1} - e_{k-2}$ ($k \ge 2$)
for the Multilevel Monte Carlo estimator $\widehat{\mu}^{\mathrm{MLMC}}_L$. -/
noncomputable def mlmcCoeff (L : ℕ) (k : Fin L) : Fin L → ℝ :=
  reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) (k.val + 1) 2 -
    reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) k.val 2

lemma mlmcCoeff_def (L : ℕ) (k : Fin L) :
    mlmcCoeff L k =
      reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) (k.val + 1) 2 -
        reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) k.val 2 := by rfl

@[simp, grind =]
lemma mlmcCoeff_apply (L : ℕ) (k : Fin L) :
    mlmcCoeff L k =
      reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) (k.val + 1) 2 -
        reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) k.val 2 := by rfl

/-- Explicit single-vector form of `mlmcCoeff`: $e_0$ at $k = 0$ and $e_k - e_{k-1}$ for
$k \ge 1$. -/
theorem mlmcCoeff_eq_single {L : ℕ} (k : Fin L) :
    (k.val = 0 → mlmcCoeff L k = Pi.single ⟨0, Nat.zero_lt_of_lt k.isLt⟩ 1) ∧
    (1 ≤ k.val →
      mlmcCoeff L k =
        Pi.single k 1 - Pi.single ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ 1) := by
  have hkL : k.val + 1 ≤ L := k.isLt
  constructor
  · intro hk0
    simp only [mlmcCoeff_apply, hk0, zero_add, reVector_zero, sub_zero]
    exact reVector_two_eq_single le_rfl (Nat.succ_le_of_lt (Nat.zero_lt_of_lt k.isLt))
  · intro hk1
    have hprev : k.val ≤ L := Nat.le_of_lt k.isLt
    rw [mlmcCoeff_apply, reVector_two_eq_single (by omega) hkL, reVector_two_eq_single hk1 hprev]
    rfl

private lemma mlmcGroup_nonempty (L : ℕ) (k : Fin L) : (mlmcGroup L k).Nonempty :=
  reModelGroup_nonempty (by omega) (by omega) k.isLt

private lemma mlmcGroup_injective (L : ℕ) : Function.Injective (mlmcGroup L) := by
  intro k₁ k₂ h
  have hk₁L : k₁.val + 1 ≤ L := k₁.isLt
  have hk₂L : k₂.val + 1 ≤ L := k₂.isLt
  have heq := reModelGroup_injective (by omega : 1 ≤ 2)
    (by omega : 1 ≤ k₁.val + 1) hk₁L (by omega : 1 ≤ k₂.val + 1) hk₂L h
  exact Fin.ext (by omega)

private lemma mlmcCoeff_supp (L : ℕ) (k ℓ : Fin L) (hℓ : ℓ ∉ mlmcGroup L k) :
    mlmcCoeff L k ℓ = 0 := by
  have h := reVector_sub_eq_zero_of_notMem_reModelGroup
    (γ := fun j ↦ ((j - 1 : ℕ) : ℝ)) (by omega : 2 ≤ 2) (by omega : 1 ≤ k.val + 1) ℓ hℓ
  simpa [mlmcCoeff_apply, Nat.add_sub_cancel] using h

private lemma sum_mlmcCoeff {L : ℕ} (hL : 1 ≤ L) :
    ∑ k : Fin L, mlmcCoeff L k = Pi.single ⟨L - 1, by omega⟩ 1 := by
  have hsum : ∑ k : Fin L, mlmcCoeff L k =
      reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) L 2 := by
    ext i
    rw [Finset.sum_apply]
    have hfn : ∀ c : Fin L, mlmcCoeff L c i =
        reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) (c.val + 1) 2 i -
          reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) c.val 2 i := fun _ ↦ rfl
    simp_rw [hfn]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦
      reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) (n + 1) 2 i -
        reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) n 2 i)]
    rw [Finset.sum_range_sub (fun n ↦ reVector L (fun j ↦ ((j - 1 : ℕ) : ℝ)) n 2 i)]
    simp [reVector_zero]
  rw [hsum]
  exact reVector_two_eq_single hL le_rfl

/-- Multilevel Monte Carlo asymptotic cost bound:
under `(MLMC, M1)`, `(MLMC, M2)`, and `(MLMC, M3)` with
$\gamma_{\mathrm{Bias}}, \gamma_{\mathrm{Var}}, \gamma_{\mathrm{Cost}} > 0$, there exists $C > 0$
such that for all $0 < \varepsilon \le \varepsilon_0$, some level $L \ge 1$ and sample counts
$m : \mathrm{Fin}\,L \to \mathbb{N}$ ($m_k \ge 1$) achieve $\mathrm{MSE} \le \varepsilon^2$ on
`SampleSpace` at cost
$\le C \cdot \mathrm{multilevelComplexityRate}(\gamma_{\mathrm{Bias}},
\gamma_{\mathrm{Var}}, \gamma_{\mathrm{Cost}}, \varepsilon)$. -/
theorem mlmc_complexity_rates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γBias γVar γCost c ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost) (hc : 0 < c) (hε₀ : 0 < ε₀)
    {Z₀ : Ω → ℝ} {Z : (L : ℕ) → Fin L → Ω → ℝ} (hZ : ∀ L ℓ, MemLp (Z L ℓ) 2 μ)
    {w : (L : ℕ) → Fin L → ℝ}
    (hM1 : ∀ (L : ℕ) (hL : 1 ≤ L),
      |modelMean (Z L) μ ⟨L - 1, by omega⟩ - ∫ ω, Z₀ ω ∂μ| ≤
        c * (2 : ℝ) ^ (-(L : ℝ) * γBias))
    (hM2_base : ∀ (L : ℕ) (hL : 1 ≤ L),
      variance (Z L ⟨0, by omega⟩) μ ≤ c * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * γVar))
    (hM2_diff : ∀ (L : ℕ) (k : Fin L) (hk : 1 ≤ k.val),
      variance (fun ω ↦ Z L k ω - Z L ⟨k.val - 1, by omega⟩ ω) μ ≤
        c * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * γVar))
    (hM3 : ∀ (L : ℕ) (k : Fin L),
      0 ≤ w L k ∧ w L k ≤ c * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost)) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        meanSquaredError
          (linearGroupEstimator (Z L) (mlmcGroup L) m (mlmcCoeff L))
          (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ m) ≤ ε ^ 2 ∧
        allocationCost (w L) (mlmcGroup L) m ≤
          C * multilevelComplexityRate γBias γVar γCost ε := by
  have hr_gt : (1 : ℝ) < (2 : ℝ) ^ γCost := Real.one_lt_rpow one_lt_two hγCost
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ γCost := by linarith
  have hr_sub : 0 < (2 : ℝ) ^ γCost - 1 := sub_pos.mpr hr_gt
  let cCost : ℝ := c * ((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1))
  have hcCost : 0 < cCost := mul_pos hc (div_pos hr_pos hr_sub)
  have hc_le_cCost : c ≤ cCost := by
    have hge1 : 1 ≤ (2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1) := by
      rw [one_le_div hr_sub]
      linarith
    calc c = c * 1 := (mul_one c).symm
      _ ≤ cCost := mul_le_mul_of_nonneg_left hge1 hc.le
  let α : (L : ℕ) → Fin L → ℝ := fun L ↦
    if hL : 1 ≤ L then Pi.single ⟨L - 1, by omega⟩ 1 else 0
  have hM0 : ∀ L, 1 ≤ L →
      (∀ k ℓ, ℓ ∉ mlmcGroup L k → mlmcCoeff L k ℓ = 0) ∧
      ∑ k : Fin L, mlmcCoeff L k = α L := fun L hL ↦ by
    dsimp only [α]
    rw [dite_eq_left hL]
    exact ⟨mlmcCoeff_supp L, sum_mlmcCoeff hL⟩
  have hM1' : ∀ L, 1 ≤ L →
      |α L ⬝ᵥ modelMean (Z L) μ - ∫ ω, Z₀ ω ∂μ| ≤
        c * (2 : ℝ) ^ (-(L : ℝ) * γBias) := fun L hL ↦ by
    dsimp only [α]
    rw [dite_eq_left hL]
    have hdot : (Pi.single ⟨L - 1, by omega⟩ (1 : ℝ)) ⬝ᵥ modelMean (Z L) μ =
        modelMean (Z L) μ ⟨L - 1, by omega⟩ := by simp [dotProduct, Pi.single_apply]
    rw [hdot]
    exact hM1 L hL
  have hM2' : ∀ L, 1 ≤ L → ∀ k : Fin L,
      mlmcCoeff L k ⬝ᵥ (modelCovMatrix (Z L) μ *ᵥ mlmcCoeff L k) ≤
        c * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * γVar) := by
    intro L hL k
    rw [← variance_linearComb_eq_dotProduct_mulVec (hZ L) (mlmcCoeff L k)]
    by_cases hk0 : k.val = 0
    · have hfun : (fun ω ↦ ∑ ℓ : Fin L, mlmcCoeff L k ℓ * Z L ℓ ω) =
          Z L ⟨0, Nat.zero_lt_of_lt k.isLt⟩ := by
        ext ω
        rw [(mlmcCoeff_eq_single k).1 hk0]
        simp [Pi.single_apply]
      rw [hfun]
      simp only [hk0, zero_add]
      exact hM2_base L hL
    · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
      have hkL : k.val < L := k.isLt
      have hfun : (fun ω ↦ ∑ ℓ : Fin L, mlmcCoeff L k ℓ * Z L ℓ ω) =
          fun ω ↦ Z L k ω - Z L ⟨k.val - 1, by omega⟩ ω := by
        ext ω
        rw [(mlmcCoeff_eq_single k).2 hk1]
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hfun]
      exact hM2_diff L k hk1
  have hM3' : ∀ L, 1 ≤ L → ∀ k : Fin L,
      0 ≤ ∑ ℓ ∈ mlmcGroup L k, w L ℓ ∧
        ∑ ℓ ∈ mlmcGroup L k, w L ℓ ≤ cCost * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost) := by
    intro L _ k
    refine ⟨Finset.sum_nonneg fun ℓ _ ↦ (hM3 L ℓ).1, ?_⟩
    by_cases hk0 : k.val = 0
    · rw [(mlmcGroup_eq_pair k).1 hk0, Finset.sum_singleton]
      have h0 := (hM3 L ⟨0, Nat.zero_lt_of_lt k.isLt⟩).2
      dsimp at h0
      simp only [hk0, zero_add]
      exact le_trans h0 (mul_le_mul_of_nonneg_right hc_le_cCost (by positivity))
    · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
      rw [(mlmcGroup_eq_pair k).2 hk1]
      have hne : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin L) ≠ k := by
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      rw [Finset.sum_pair hne]
      have hw1 := (hM3 L ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩).2
      have hw2 := (hM3 L k).2
      dsimp at hw1 hw2
      have hcast1 : ((k.val - 1 + 1 : ℕ) : ℝ) = (k.val : ℝ) := by
        rw [Nat.sub_add_cancel hk1]
      rw [hcast1] at hw1
      have hpow_step : (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost) =
          (2 : ℝ) ^ ((k.val : ℝ) * γCost) * (2 : ℝ) ^ γCost := by
        rw [← Real.rpow_add zero_lt_two]
        congr 1
        push_cast
        ring
      have hratio : 1 + (2 : ℝ) ^ γCost ≤
          (2 : ℝ) ^ γCost * ((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hr_sub]
        nlinarith
      calc w L ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ + w L k
          ≤ c * (2 : ℝ) ^ ((k.val : ℝ) * γCost) +
              c * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost) := add_le_add hw1 hw2
        _ = c * (1 + (2 : ℝ) ^ γCost) * (2 : ℝ) ^ ((k.val : ℝ) * γCost) := by
            rw [hpow_step]; ring
        _ ≤ c * ((2 : ℝ) ^ γCost * ((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1))) *
              (2 : ℝ) ^ ((k.val : ℝ) * γCost) := by
            gcongr
        _ = cCost * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost) := by
            dsimp only [cCost]; rw [hpow_step]; ring
  obtain ⟨C, hC_pos, hC⟩ := saob_linearUnbiased_complexity_rates_of_constants
    hγBias hγCost hc hc hcCost hε₀ hZ hM0 hM1' hM2' hM3'
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hC ε hε hε_le
  exact ⟨L, hL, m, hm_pos, hm_mse, by simpa [allocationCost_apply, groupCost_apply] using hm_cost⟩

/-- Upper complexity bound for $\mathrm{SAOB}_L$ and $\mathrm{SAOB}, q_L$ ($q \ge 2$) via
comparison with Multilevel Monte Carlo. -/
theorem saob_bound_mlmc
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γBias γVar γCost c ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost) (hc : 0 < c) (hε₀ : 0 < ε₀)
    {Z₀ : Ω → ℝ} {Z : (L : ℕ) → Fin L → Ω → ℝ}
    (hZ : ∀ L ℓ, MemLp (Z L ℓ) 2 μ)
    (hC : ∀ L, (modelCovMatrix (Z L) μ).PosDef)
    {w : (L : ℕ) → Fin L → ℝ} (hw : ∀ L ℓ, 0 < w L ℓ)
    (hM1 : ∀ (L : ℕ) (hL : 1 ≤ L),
      |modelMean (Z L) μ ⟨L - 1, by omega⟩ - ∫ ω, Z₀ ω ∂μ| ≤
        c * (2 : ℝ) ^ (-(L : ℝ) * γBias))
    (hM2_base : ∀ (L : ℕ) (hL : 1 ≤ L),
      variance (Z L ⟨0, by omega⟩) μ ≤ c * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * γVar))
    (hM2_diff : ∀ (L : ℕ) (k : Fin L) (hk : 1 ≤ k.val),
      variance (fun ω ↦ Z L k ω - Z L ⟨k.val - 1, by omega⟩ ω) μ ≤
        c * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * γVar))
    (hM3 : ∀ (L : ℕ) (k : Fin L),
      w L k ≤ c * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost))
    {q : ℕ∞} (hq : (2 : ℕ∞) ≤ q) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (L : ℕ) (hL : 1 ≤ L) (p : ℝ) (mStar : AllModelGroups L → ℕ),
        0 < p ∧
        IsSAOBAllocation (modelCovMatrix (Z L) μ) (w L) (allModelGroup L)
          (Pi.single ⟨L - 1, by omega⟩ 1) p q mStar ∧
        meanSquaredError
          (blueEstimator μ (Z L) (allModelGroup L) mStar (Pi.single ⟨L - 1, by omega⟩ 1))
          (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost (w L) (allModelGroup L) mStar ≤
          C * multilevelComplexityRate γBias γVar γCost ε := by
  obtain ⟨C, hC_pos, hMLMC⟩ := mlmc_complexity_rates hγBias hγCost hc hε₀ hZ
    hM1 hM2_base hM2_diff (fun L k ↦ ⟨(hw L k).le, hM3 L k⟩)
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hMLMC ε hε hε_le
  have hcouple : ∀ k : Fin L, q < ((mlmcGroup L k).card : ℕ∞) → m k = 0 := fun k hlt ↦ by
    exfalso
    have hcard : ((mlmcGroup L k).card : ℕ∞) ≤ 2 :=
      Nat.cast_le.mpr (card_reModelGroup_le L 2 (k.val + 1))
    exact not_lt.mpr (le_trans hcard hq) hlt
  have hcomp := saob_complexity_optimal_allModelGroups (hZ L) (hC L) Z₀ (hw L)
    (mlmcGroup_nonempty L) (mlmcGroup_injective L) (mlmcCoeff_supp L)
    (fun k hmk ↦ absurd hmk (Nat.pos_iff_ne_zero.mp (hm_pos k)))
    (sum_mlmcCoeff hL) hcouple hm_mse hm_cost
  rcases hcomp with ⟨⟨mStar, hmStar⟩, hall⟩
  obtain ⟨hmse_star, _, hcost_star⟩ := hall mStar hmStar
  have hp_pos : 0 < allocationCost (w L) (mlmcGroup L) m := by
    rw [allocationCost_apply]
    refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact mul_pos (Nat.cast_pos.mpr (hm_pos k)) (groupCost_pos (hw L) (mlmcGroup_nonempty L k))
  exact ⟨L, hL, allocationCost (w L) (mlmcGroup L) m, mStar, hp_pos, hmStar, hmse_star, hcost_star⟩

end MLMCBounds

/-! ### 3. Section 3.3: Richardson Extrapolation Estimator and SAOB Comparison -/

section REBounds

/-- Model groups $S^k = \{\max(k - q + 1, 1), \dots, k\}$ (0-based indices) for the
Richardson extrapolation estimator $\widehat{\mu}^{\mathrm{RE}, q}_{v^{L, q}}$. -/
def reGroup (L q : ℕ) (k : Fin L) : Finset (Fin L) :=
  reModelGroup L q (k.val + 1)

lemma reGroup_def (L q : ℕ) (k : Fin L) :
    reGroup L q k = reModelGroup L q (k.val + 1) := by rfl

@[simp, grind =]
lemma reGroup_apply (L q : ℕ) (k : Fin L) :
    reGroup L q k = reModelGroup L q (k.val + 1) := by rfl

/-- Telescoping difference coefficients $\beta^k = v^{k, q} - v^{k - 1, q}$ ($k = 1, \dots, L$)
for the Richardson extrapolation estimator $\widehat{\mu}^{\mathrm{RE}, q}_{v^{L, q}}$. -/
noncomputable def reDiffCoeff (L : ℕ) (γ : ℕ → ℝ) (q : ℕ) (k : Fin L) : Fin L → ℝ :=
  reVector L γ (k.val + 1) q - reVector L γ k.val q

lemma reDiffCoeff_def (L : ℕ) (γ : ℕ → ℝ) (q : ℕ) (k : Fin L) :
    reDiffCoeff L γ q k = reVector L γ (k.val + 1) q - reVector L γ k.val q := by rfl

@[simp, grind =]
lemma reDiffCoeff_apply (L : ℕ) (γ : ℕ → ℝ) (q : ℕ) (k : Fin L) :
    reDiffCoeff L γ q k = reVector L γ (k.val + 1) q - reVector L γ k.val q := by rfl

private lemma reGroup_nonempty {L q : ℕ} (hq : 1 ≤ q) (k : Fin L) :
    (reGroup L q k).Nonempty :=
  reModelGroup_nonempty hq (by omega) k.isLt

private lemma reGroup_injective {L q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (reGroup L q) := by
  intro k₁ k₂ h
  have hk₁L : k₁.val + 1 ≤ L := k₁.isLt
  have hk₂L : k₂.val + 1 ≤ L := k₂.isLt
  have heq := reModelGroup_injective hq
    (by omega : 1 ≤ k₁.val + 1) hk₁L (by omega : 1 ≤ k₂.val + 1) hk₂L h
  exact Fin.ext (by omega)

private lemma reDiffCoeff_supp {L q : ℕ} (γ : ℕ → ℝ) (hq : 2 ≤ q) (k ℓ : Fin L)
    (hℓ : ℓ ∉ reGroup L q k) : reDiffCoeff L γ q k ℓ = 0 := by
  have h := reVector_sub_eq_zero_of_notMem_reModelGroup (γ := γ) hq (by omega : 1 ≤ k.val + 1) ℓ hℓ
  simpa [reDiffCoeff_apply, Nat.add_sub_cancel] using h

private lemma sum_reDiffCoeff (L : ℕ) (γ : ℕ → ℝ) (q : ℕ) :
    ∑ k : Fin L, reDiffCoeff L γ q k = reVector L γ L q := by
  ext i
  rw [Finset.sum_apply]
  have hfn : ∀ c : Fin L, reDiffCoeff L γ q c i =
      reVector L γ (c.val + 1) q i - reVector L γ c.val q i := fun _ ↦ rfl
  simp_rw [hfn]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ reVector L γ (n + 1) q i - reVector L γ n q i)]
  rw [Finset.sum_range_sub (fun n ↦ reVector L γ n q i)]
  simp [reVector_zero]

/-- Richardson extrapolation asymptotic cost bound (`\label{corollary_re_complexity_rates}`,
estimate-based form): assuming `(RE, M1)`, `(RE, M2)`, and `(RE, M3)` with $q \ge 2$,
$\gamma(q) > 0$, and $\gamma_{\mathrm{Cost}} > 0$, there exists $C > 0$ such that for every
$0 < \varepsilon \le \varepsilon_0$, some level $L \ge 1$ and sample counts
$m : \mathrm{Fin}\,L \to \mathbb{N}$ ($m_k \ge 1$) achieve $\mathrm{MSE} \le \varepsilon^2$ on
`SampleSpace` at cost
$\le C \cdot \mathrm{multilevelComplexityRate}(\gamma(q), 2 \gamma(q), \gamma_{\mathrm{Cost}},
\varepsilon)$. -/
theorem re_complexity_rates_of_estimates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} (hq : 2 ≤ q) {γ : ℕ → ℝ} {γCost c ε₀ : ℝ}
    (hγq : 0 < γ q) (hγCost : 0 < γCost) (hc : 0 < c) (hε₀ : 0 < ε₀)
    {Z₀ : Ω → ℝ} {Z : (L : ℕ) → Fin L → Ω → ℝ} (hZ : ∀ L ℓ, MemLp (Z L ℓ) 2 μ)
    {w : (L : ℕ) → Fin L → ℝ}
    (hM1 : ∀ L, 1 ≤ L →
      |reVector L γ L q ⬝ᵥ modelMean (Z L) μ - ∫ ω, Z₀ ω ∂μ| ≤
        c * (2 : ℝ) ^ (-(L : ℝ) * γ q))
    (hM2 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      reDiffCoeff L γ q k ⬝ᵥ (modelCovMatrix (Z L) μ *ᵥ reDiffCoeff L γ q k) ≤
        c * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * (2 * γ q)))
    (hM3 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      0 ≤ ∑ ℓ ∈ reGroup L q k, w L ℓ ∧
        ∑ ℓ ∈ reGroup L q k, w L ℓ ≤ c * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost)) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        meanSquaredError
          (linearGroupEstimator (Z L) (reGroup L q) m (reDiffCoeff L γ q))
          (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ m) ≤ ε ^ 2 ∧
        allocationCost (w L) (reGroup L q) m ≤
          C * multilevelComplexityRate (γ q) (2 * γ q) γCost ε := by
  have hM0 : ∀ L, 1 ≤ L →
      (∀ k ℓ, ℓ ∉ reGroup L q k → reDiffCoeff L γ q k ℓ = 0) ∧
      ∑ k : Fin L, reDiffCoeff L γ q k = reVector L γ L q := fun L _ ↦
    ⟨reDiffCoeff_supp γ hq, sum_reDiffCoeff L γ q⟩
  obtain ⟨C, hC_pos, hC⟩ := saob_linearUnbiased_complexity_rates
    hγq hγCost hc hε₀ hZ hM0 hM1 hM2 hM3
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hC ε hε hε_le
  exact ⟨L, hL, m, hm_pos, hm_mse, by simpa [allocationCost_apply, groupCost_apply] using hm_cost⟩

/-- Richardson extrapolation asymptotic cost bound (`\label{corollary_re_complexity_rates}`,
pathwise-expansion form): under `HasPathwiseExpansion` with $q \ge 2$, the $\mathrm{RE}, q$
estimator achieves $\mathrm{MSE} \le \varepsilon^2$ at cost
$\le C \cdot \mathrm{multilevelComplexityRate}(\gamma(q), 2 \gamma(q), \gamma_{\mathrm{Cost}},
\varepsilon)$. -/
theorem re_complexity_rates
    {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} (hq : 2 ≤ q) {γ : ℕ → ℝ} {γCost ε₀ : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost) (hε₀ : 0 < ε₀) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        meanSquaredError
          (linearGroupEstimator (fun i : Fin L ↦ ZSeq (i.val + 1)) (reGroup L q) m
            (reDiffCoeff L γ q))
          (∫ ω, Z ω ∂μ) (sampleMeasure μ m) ≤ ε ^ 2 ∧
        allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (reGroup L q) m ≤
          C * multilevelComplexityRate (γ q) (2 * γ q) γCost ε := by
  have h1q : 1 ≤ q := by omega
  have hγq : 0 < γ q := by
    have hlt := hexp.gamma_strictMono (by simp [h1q] : (1 : ℕ) ∈ Set.Icc 1 q)
      (by simp [h1q] : q ∈ Set.Icc 1 q) (by omega)
    linarith [hexp.gamma_one]
  obtain ⟨_, _, hcost_b⟩ := hexp.exists_cost_bound
  obtain ⟨C1, hC1_pos, hEst⟩ := reVector_bias_variance_cost hexp
  obtain ⟨C2, hC2_pos, hQuad⟩ := reVector_sub_dotProduct_mulVec_le hexp
  let c : ℝ := max C1 C2
  have hc : 0 < c := lt_of_lt_of_le hC1_pos (le_max_left _ _)
  have hM1 : ∀ L, 1 ≤ L →
      |reVector L γ L q ⬝ᵥ modelMean (fun i : Fin L ↦ ZSeq (i.val + 1)) μ - ∫ ω, Z ω ∂μ| ≤
        c * (2 : ℝ) ^ (-(L : ℝ) * γ q) := by
    intro L hL
    have hb := (hEst L L hL le_rfl).1
    have hdot : reVector L γ L q ⬝ᵥ modelMean (fun i : Fin L ↦ ZSeq (i.val + 1)) μ =
        ∑ i : Fin L, reVector L γ L q i * (∫ ω, ZSeq (i.val + 1) ω ∂μ) := by
      simp [dotProduct, modelMean_apply]
    rw [hdot]
    exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hM2 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      reDiffCoeff L γ q k ⬝ᵥ
          (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ reDiffCoeff L γ q k) ≤
        c * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * (2 * γ q)) := by
    intro L _ k
    have hkL : k.val + 1 ≤ L := k.isLt
    have hv := hQuad L (k.val + 1) (by omega) hkL
    simp only [Nat.add_sub_cancel] at hv
    have hexp_eq : -2 * ((k.val + 1 : ℕ) : ℝ) * γ q =
        -((k.val + 1 : ℕ) : ℝ) * (2 * γ q) := by ring
    rw [reDiffCoeff_apply, ← hexp_eq]
    exact le_trans hv (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hM3 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      0 ≤ ∑ ℓ ∈ reGroup L q k, cost (ℓ.val + 1) ∧
        ∑ ℓ ∈ reGroup L q k, cost (ℓ.val + 1) ≤
          c * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost) := by
    intro L _ k
    have hkL : k.val + 1 ≤ L := k.isLt
    refine ⟨Finset.sum_nonneg fun ℓ _ ↦ (hcost_b (ℓ.val + 1) (by omega)).1.le, ?_⟩
    have hc3 := (hEst L (k.val + 1) (by omega) hkL).2.2
    exact le_trans hc3 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact re_complexity_rates_of_estimates hq hγq hexp.gammaCost_pos hc hε₀
    (fun L i ↦ hexp.memLp_ZSeq (i.val + 1) (by omega)) hM1 hM2 hM3

/-- Upper complexity bound for $\mathrm{SAOB}_{v^{L, q}}$ and $\mathrm{SAOB}, s_{v^{L, q}}$
($s \ge q$) via comparison with Richardson extrapolation. -/
theorem saob_bound_re
    {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} (hq : 2 ≤ q) {γ : ℕ → ℝ} {γCost ε₀ : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost) (hε₀ : 0 < ε₀)
    (hC : ∀ L, (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ).PosDef)
    {s : ℕ∞} (hs : (q : ℕ∞) ≤ s) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ (p : ℝ) (mStar : AllModelGroups L → ℕ),
        0 < p ∧
        IsSAOBAllocation (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ)
          (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L)
          (reVector L γ L q) p s mStar ∧
        meanSquaredError
          (blueEstimator μ (fun i : Fin L ↦ ZSeq (i.val + 1)) (allModelGroup L) mStar
            (reVector L γ L q))
          (∫ ω, Z ω ∂μ) (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L) mStar ≤
          C * multilevelComplexityRate (γ q) (2 * γ q) γCost ε := by
  obtain ⟨_, _, hcost_b⟩ := hexp.exists_cost_bound
  obtain ⟨C, hC_pos, hRE⟩ := re_complexity_rates hq hexp hε₀
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hRE ε hε hε_le
  have hw : ∀ i : Fin L, 0 < cost (i.val + 1) := fun i ↦ (hcost_b (i.val + 1) (by omega)).1
  have hcouple : ∀ k : Fin L, s < ((reGroup L q k).card : ℕ∞) → m k = 0 := fun k hlt ↦ by
    exfalso
    have hcard : ((reGroup L q k).card : ℕ∞) ≤ (q : ℕ∞) :=
      Nat.cast_le.mpr (card_reModelGroup_le L q (k.val + 1))
    exact not_lt.mpr (le_trans hcard hs) hlt
  have hcomp := saob_complexity_optimal_allModelGroups
    (fun i : Fin L ↦ hexp.memLp_ZSeq (i.val + 1) (by omega)) (hC L) Z hw
    (reGroup_nonempty (by omega : 1 ≤ q)) (reGroup_injective (by omega : 1 ≤ q))
    (reDiffCoeff_supp γ hq) (fun k hmk ↦ absurd hmk (Nat.pos_iff_ne_zero.mp (hm_pos k)))
    (sum_reDiffCoeff L γ q) hcouple hm_mse hm_cost
  rcases hcomp with ⟨⟨mStar, hmStar⟩, hall⟩
  obtain ⟨hmse_star, _, hcost_star⟩ := hall mStar hmStar
  have hp_pos : 0 < allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (reGroup L q) m := by
    rw [allocationCost_apply]
    refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact mul_pos (Nat.cast_pos.mpr (hm_pos k))
      (groupCost_pos hw (reGroup_nonempty (by omega : 1 ≤ q) k))
  exact ⟨L, hL, allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (reGroup L q) m,
    mStar, hp_pos, hmStar, hmse_star, hcost_star⟩

end REBounds

/-! ### 4. Section 3.4: Weighted Richardson Extrapolation Estimator and SAOB Comparison -/

section WeightedREBounds

/-- Weighted Richardson extrapolation difference coefficients
$\beta^k = a_k (v^{k, s} - v^{k - 1, s})$ ($k = 1, \dots, L$) decomposing $v^{L, t}$ in the
$\mathrm{RE}, s$ difference basis. -/
noncomputable def weightedREDiffCoeff (L : ℕ) (γ : ℕ → ℝ) (s t : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) (k : Fin L) : Fin L → ℝ :=
  weightedRECoeff L γ s t hγ1 hγ k • (reVector L γ (k.val + 1) s - reVector L γ k.val s)

lemma weightedREDiffCoeff_def (L : ℕ) (γ : ℕ → ℝ) (s t : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) (k : Fin L) :
    weightedREDiffCoeff L γ s t hγ1 hγ k =
      weightedRECoeff L γ s t hγ1 hγ k • (reVector L γ (k.val + 1) s - reVector L γ k.val s) := by
  rfl

@[simp, grind =]
lemma weightedREDiffCoeff_apply (L : ℕ) (γ : ℕ → ℝ) (s t : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) (k : Fin L) :
    weightedREDiffCoeff L γ s t hγ1 hγ k =
      weightedRECoeff L γ s t hγ1 hγ k • (reVector L γ (k.val + 1) s - reVector L γ k.val s) := by
  rfl

private lemma weightedREDiffCoeff_supp {L s t : ℕ} (γ : ℕ → ℝ) (hs : 2 ≤ s)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) (k ℓ : Fin L)
    (hℓ : ℓ ∉ reGroup L s k) : weightedREDiffCoeff L γ s t hγ1 hγ k ℓ = 0 := by
  rw [weightedREDiffCoeff_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have h := reVector_sub_eq_zero_of_notMem_reModelGroup (γ := γ) hs (by omega : 1 ≤ k.val + 1) ℓ hℓ
  simp only [Nat.add_sub_cancel] at h
  rw [h, mul_zero]

private lemma sum_weightedREDiffCoeff (L : ℕ) (γ : ℕ → ℝ) (s t : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) :
    ∑ k : Fin L, weightedREDiffCoeff L γ s t hγ1 hγ k = reVector L γ L t := by
  simpa [weightedREDiffCoeff_apply] using
    (reVector_eq_sum_weightedRECoeff L γ s t hγ1 hγ).symm

/-- Weighted Richardson extrapolation asymptotic cost bound
(`\label{corollary_weighted_re_complexity_rates}`, estimate-based form): assuming `(WRE, M1)`,
`(WRE, M2)`, `(WRE, M3)`, and uniform boundedness $|a_k| \le c$ with $2 \le s \le t$,
$\gamma(t) > 0$, and $\gamma_{\mathrm{Cost}} > 0$, there exists $C > 0$ such that for all
$0 < \varepsilon \le \varepsilon_0$, some level $L \ge 1$ and sample counts
$m : \mathrm{Fin}\,L \to \mathbb{N}$ ($m_k \ge 1$) achieve $\mathrm{MSE} \le \varepsilon^2$ at
cost
$\le C \cdot \mathrm{multilevelComplexityRate}(\gamma(t), 2 \gamma(s), \gamma_{\mathrm{Cost}},
\varepsilon)$. -/
theorem weighted_re_complexity_rates_of_estimates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s t : ℕ} (hs : 2 ≤ s) {γ : ℕ → ℝ}
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s))
    {γCost c ε₀ : ℝ}
    (hγt : 0 < γ t) (hγCost : 0 < γCost) (hc : 0 < c) (hε₀ : 0 < ε₀)
    {Z₀ : Ω → ℝ} {Z : (L : ℕ) → Fin L → Ω → ℝ} (hZ : ∀ L ℓ, MemLp (Z L ℓ) 2 μ)
    {w : (L : ℕ) → Fin L → ℝ}
    (hM1 : ∀ L, 1 ≤ L →
      |reVector L γ L t ⬝ᵥ modelMean (Z L) μ - ∫ ω, Z₀ ω ∂μ| ≤
        c * (2 : ℝ) ^ (-(L : ℝ) * γ t))
    (hM2 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      let a := weightedRECoeff L γ s t hγ1 hγ k
      weightedREDiffCoeff L γ s t hγ1 hγ k ⬝ᵥ
          (modelCovMatrix (Z L) μ *ᵥ weightedREDiffCoeff L γ s t hγ1 hγ k) ≤
        c * a ^ 2 * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * (2 * γ s)))
    (hM3 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      0 ≤ ∑ ℓ ∈ reGroup L s k, w L ℓ ∧
        ∑ ℓ ∈ reGroup L s k, w L ℓ ≤ c * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost))
    (ha : ∀ L, 1 ≤ L → ∀ k : Fin L,
      |weightedRECoeff L γ s t hγ1 hγ k| ≤ c) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        meanSquaredError
          (linearGroupEstimator (Z L) (reGroup L s) m (weightedREDiffCoeff L γ s t hγ1 hγ))
          (∫ ω, Z₀ ω ∂μ) (sampleMeasure μ m) ≤ ε ^ 2 ∧
        allocationCost (w L) (reGroup L s) m ≤
          C * multilevelComplexityRate (γ t) (2 * γ s) γCost ε := by
  let cVar : ℝ := c ^ 3
  have hcVar : 0 < cVar := pow_pos hc 3
  have hM0 : ∀ L, 1 ≤ L →
      (∀ k ℓ, ℓ ∉ reGroup L s k → weightedREDiffCoeff L γ s t hγ1 hγ k ℓ = 0) ∧
      ∑ k : Fin L, weightedREDiffCoeff L γ s t hγ1 hγ k = reVector L γ L t := fun L _ ↦
    ⟨weightedREDiffCoeff_supp γ hs hγ1 hγ, sum_weightedREDiffCoeff L γ s t hγ1 hγ⟩
  have hM2' : ∀ L, 1 ≤ L → ∀ k : Fin L,
      weightedREDiffCoeff L γ s t hγ1 hγ k ⬝ᵥ
          (modelCovMatrix (Z L) μ *ᵥ weightedREDiffCoeff L γ s t hγ1 hγ k) ≤
        cVar * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * (2 * γ s)) := by
    intro L hL k
    have hbase := hM2 L hL k
    dsimp only at hbase
    have ha_sq : weightedRECoeff L γ s t hγ1 hγ k ^ 2 ≤ c ^ 2 := by
      have ha_le := ha L hL k
      nlinarith [sq_abs (weightedRECoeff L γ s t hγ1 hγ k),
        abs_nonneg (weightedRECoeff L γ s t hγ1 hγ k)]
    have hc_ha : c * weightedRECoeff L γ s t hγ1 hγ k ^ 2 ≤ cVar := by
      dsimp only [cVar]
      calc c * weightedRECoeff L γ s t hγ1 hγ k ^ 2
          ≤ c * c ^ 2 := mul_le_mul_of_nonneg_left ha_sq hc.le
        _ = c ^ 3 := by ring
    exact le_trans hbase (mul_le_mul_of_nonneg_right hc_ha (by positivity))
  obtain ⟨C, hC_pos, hC⟩ := saob_linearUnbiased_complexity_rates_of_constants
    hγt hγCost hc hcVar hc hε₀ hZ hM0 hM1 hM2' hM3
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hC ε hε hε_le
  exact ⟨L, hL, m, hm_pos, hm_mse, by simpa [allocationCost_apply, groupCost_apply] using hm_cost⟩

/-- Weighted Richardson extrapolation asymptotic cost bound
(`\label{corollary_weighted_re_complexity_rates}`, pathwise-expansion form): under
`HasPathwiseExpansion` with $2 \le s \le t \le q$, the weighted RE estimator
$\widehat{\mu}^{\mathrm{RE}, s}_{v^{L, t}}$ achieves $\mathrm{MSE} \le \varepsilon^2$ at cost
$\le C \cdot \mathrm{multilevelComplexityRate}(\gamma(t), 2 \gamma(s), \gamma_{\mathrm{Cost}},
\varepsilon)$. -/
theorem weighted_re_complexity_rates
    {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) (htq : t ≤ q)
    {γ : ℕ → ℝ} {γCost ε₀ : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost) (hε₀ : 0 < ε₀) :
    let hγs : StrictMonoOn γ (Set.Icc 1 s) :=
      hexp.gamma_strictMono.mono (Set.Icc_subset_Icc_right (by omega))
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ m : Fin L → ℕ,
        (∀ k : Fin L, 1 ≤ m k) ∧
        meanSquaredError
          (linearGroupEstimator (fun i : Fin L ↦ ZSeq (i.val + 1)) (reGroup L s) m
            (weightedREDiffCoeff L γ s t hexp.gamma_one hγs))
          (∫ ω, Z ω ∂μ) (sampleMeasure μ m) ≤ ε ^ 2 ∧
        allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (reGroup L s) m ≤
          C * multilevelComplexityRate (γ t) (2 * γ s) γCost ε := by
  intro hγs
  have h1q : 1 ≤ q := by omega
  have h1t : 1 ≤ t := by omega
  have hγt : 0 < γ t := by
    have hlt := hexp.gamma_strictMono (by simp [h1q] : (1 : ℕ) ∈ Set.Icc 1 q)
      (by simp [h1t, htq] : t ∈ Set.Icc 1 q) (by omega)
    linarith [hexp.gamma_one]
  obtain ⟨_, _, hcost_b⟩ := hexp.exists_cost_bound
  obtain ⟨C1, hC1_pos, hEst⟩ := weightedRE_bias_variance_cost hexp
    (by omega : 1 ≤ s) (by omega : s ≤ q) (by omega : 1 ≤ t) htq
  obtain ⟨C2, hC2_pos, hQuad⟩ := weightedRE_sub_dotProduct_mulVec_le (t := t) hexp
    (by omega : 1 ≤ s) (by omega : s ≤ q)
  dsimp only at hEst hQuad
  let c : ℝ := max C1 C2
  have hc : 0 < c := lt_of_lt_of_le hC1_pos (le_max_left _ _)
  have hM1 : ∀ L, 1 ≤ L →
      |reVector L γ L t ⬝ᵥ modelMean (fun i : Fin L ↦ ZSeq (i.val + 1)) μ - ∫ ω, Z ω ∂μ| ≤
        c * (2 : ℝ) ^ (-(L : ℝ) * γ t) := by
    intro L hL
    have hb := hEst.1 L L hL le_rfl
    have hdot : reVector L γ L t ⬝ᵥ modelMean (fun i : Fin L ↦ ZSeq (i.val + 1)) μ =
        ∑ i : Fin L, reVector L γ L t i * (∫ ω, ZSeq (i.val + 1) ω ∂μ) := by
      simp [dotProduct, modelMean_apply]
    rw [hdot]
    exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hM2 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      let a := weightedRECoeff L γ s t hexp.gamma_one hγs k
      weightedREDiffCoeff L γ s t hexp.gamma_one hγs k ⬝ᵥ
          (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ
            weightedREDiffCoeff L γ s t hexp.gamma_one hγs k) ≤
        c * a ^ 2 * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * (2 * γ s)) := by
    intro L _ k
    dsimp only
    have hv := hQuad L k
    have hexp_eq : -2 * ((k.val + 1 : ℕ) : ℝ) * γ s =
        -((k.val + 1 : ℕ) : ℝ) * (2 * γ s) := by ring
    rw [hexp_eq] at hv
    rw [weightedREDiffCoeff_apply]
    calc (weightedRECoeff L γ s t hexp.gamma_one hγs k •
            (reVector L γ (k.val + 1) s - reVector L γ k.val s)) ⬝ᵥ
          (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ
            (weightedRECoeff L γ s t hexp.gamma_one hγs k •
              (reVector L γ (k.val + 1) s - reVector L γ k.val s)))
        ≤ C2 * weightedRECoeff L γ s t hexp.gamma_one hγs k ^ 2 *
            (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * (2 * γ s)) := hv
      _ ≤ c * weightedRECoeff L γ s t hexp.gamma_one hγs k ^ 2 *
            (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ) * (2 * γ s)) := by
          gcongr
          exact le_max_right _ _
  have hM3 : ∀ L, 1 ≤ L → ∀ k : Fin L,
      0 ≤ ∑ ℓ ∈ reGroup L s k, cost (ℓ.val + 1) ∧
        ∑ ℓ ∈ reGroup L s k, cost (ℓ.val + 1) ≤
          c * (2 : ℝ) ^ (((k.val + 1 : ℕ) : ℝ) * γCost) := by
    intro L _ k
    have hkL : k.val + 1 ≤ L := k.isLt
    refine ⟨Finset.sum_nonneg fun ℓ _ ↦ (hcost_b (ℓ.val + 1) (by omega)).1.le, ?_⟩
    have hc3 := hEst.2.2.1 L (k.val + 1) (by omega) hkL
    exact le_trans hc3 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have ha : ∀ L, 1 ≤ L → ∀ k : Fin L,
      |weightedRECoeff L γ s t hexp.gamma_one hγs k| ≤ c := fun L _ k ↦
    le_trans (hEst.2.2.2 hst L k) (le_max_left _ _)
  exact weighted_re_complexity_rates_of_estimates hs hexp.gamma_one hγs hγt
    hexp.gammaCost_pos hc hε₀ (fun L i ↦ hexp.memLp_ZSeq (i.val + 1) (by omega)) hM1 hM2 hM3 ha

/-- Upper complexity bound for $\mathrm{SAOB}_{v^{L, t}}$ and $\mathrm{SAOB}, s'_{v^{L, t}}$
($s' \ge s$) via comparison with weighted Richardson extrapolation. -/
theorem saob_bound_weighted_re
    {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) (htq : t ≤ q)
    {γ : ℕ → ℝ} {γCost ε₀ : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost) (hε₀ : 0 < ε₀)
    (hC : ∀ L, (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ).PosDef)
    {s' : ℕ∞} (hs' : (s : ℕ∞) ≤ s') :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ (p : ℝ) (mStar : AllModelGroups L → ℕ),
        0 < p ∧
        IsSAOBAllocation (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ)
          (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L)
          (reVector L γ L t) p s' mStar ∧
        meanSquaredError
          (blueEstimator μ (fun i : Fin L ↦ ZSeq (i.val + 1)) (allModelGroup L) mStar
            (reVector L γ L t))
          (∫ ω, Z ω ∂μ) (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L) mStar ≤
          C * multilevelComplexityRate (γ t) (2 * γ s) γCost ε := by
  let hγs : StrictMonoOn γ (Set.Icc 1 s) :=
    hexp.gamma_strictMono.mono (Set.Icc_subset_Icc_right (by omega))
  obtain ⟨_, _, hcost_b⟩ := hexp.exists_cost_bound
  obtain ⟨C, hC_pos, hWRE⟩ := weighted_re_complexity_rates hs hst htq hexp hε₀
  refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨L, hL, m, hm_pos, hm_mse, hm_cost⟩ := hWRE ε hε hε_le
  have hw : ∀ i : Fin L, 0 < cost (i.val + 1) := fun i ↦ (hcost_b (i.val + 1) (by omega)).1
  have hcouple : ∀ k : Fin L, s' < ((reGroup L s k).card : ℕ∞) → m k = 0 := fun k hlt ↦ by
    exfalso
    have hcard : ((reGroup L s k).card : ℕ∞) ≤ (s : ℕ∞) :=
      Nat.cast_le.mpr (card_reModelGroup_le L s (k.val + 1))
    exact not_lt.mpr (le_trans hcard hs') hlt
  have hcomp := saob_complexity_optimal_allModelGroups
    (fun i : Fin L ↦ hexp.memLp_ZSeq (i.val + 1) (by omega)) (hC L) Z hw
    (reGroup_nonempty (by omega : 1 ≤ s)) (reGroup_injective (by omega : 1 ≤ s))
    (weightedREDiffCoeff_supp γ hs hexp.gamma_one hγs)
    (fun k hmk ↦ absurd hmk (Nat.pos_iff_ne_zero.mp (hm_pos k)))
    (sum_weightedREDiffCoeff L γ s t hexp.gamma_one hγs)
    hcouple hm_mse hm_cost
  rcases hcomp with ⟨⟨mStar, hmStar⟩, hall⟩
  obtain ⟨hmse_star, _, hcost_star⟩ := hall mStar hmStar
  have hp_pos : 0 < allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (reGroup L s) m := by
    rw [allocationCost_apply]
    refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact mul_pos (Nat.cast_pos.mpr (hm_pos k))
      (groupCost_pos hw (reGroup_nonempty (by omega : 1 ≤ s) k))
  exact ⟨L, hL, allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (reGroup L s) m,
    mStar, hp_pos, hmStar, hmse_star, hcost_star⟩

end WeightedREBounds

/-! ### 5. Section 4 Table 4.2 Asymptotic Cost Exponents and Elliptic PDE Bounds -/

section TableEllipticComplexity

/-- Table 4.2, Row 1 ($\mathrm{MC}_L$, $q = 1$,
$\gamma_{\mathrm{Bias}} = 2$, $\gamma_{\mathrm{Var}} = 0$):
$\phi(\varepsilon) = \varepsilon^{-1} + \varepsilon^{-3}$ for $\gamma_{\mathrm{Cost}} = 2$ and
$\phi(\varepsilon) = \varepsilon^{-3} + \varepsilon^{-5}$ for $\gamma_{\mathrm{Cost}} = 6$. -/
theorem table_elliptic_rate_mc_L (ε : ℝ) :
    multilevelComplexityRate 2 0 2 ε = ε ^ (-1 : ℝ) + ε ^ (-3 : ℝ) ∧
    multilevelComplexityRate 2 0 6 ε = ε ^ (-3 : ℝ) + ε ^ (-5 : ℝ) := by
  constructor
  · rw [multilevelComplexityRate_of_gt (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · rw [multilevelComplexityRate_of_gt (by norm_num : (0 : ℝ) < 6)]
    norm_num

/-- Table 4.2, Rows 2--4 ($\mathrm{MLMC}_L$,
$\mathrm{MFMC}_L$, $\mathrm{SAOB},2_L$, $\gamma_{\mathrm{Bias}} = 2$,
$\gamma_{\mathrm{Var}} = 4$):
$\phi(\varepsilon) = \varepsilon^{-1} + \varepsilon^{-2}$ for $\gamma_{\mathrm{Cost}} = 2$ and
$\phi(\varepsilon) = \varepsilon^{-3} + \varepsilon^{-3}$ for $\gamma_{\mathrm{Cost}} = 6$. -/
theorem table_elliptic_rate_mlmc_L (ε : ℝ) :
    multilevelComplexityRate 2 4 2 ε = ε ^ (-1 : ℝ) + ε ^ (-2 : ℝ) ∧
    multilevelComplexityRate 2 4 6 ε = ε ^ (-3 : ℝ) + ε ^ (-3 : ℝ) := by
  constructor
  · rw [multilevelComplexityRate_of_lt (by norm_num : (2 : ℝ) < 4)]
    norm_num
  · rw [multilevelComplexityRate_of_gt (by norm_num : (4 : ℝ) < 6)]
    norm_num

/-- Table 4.2, Rows 5--6 ($\mathrm{SAOB},3_L$ and
$\mathrm{SAOB}_L$ under the conjectured $s > t$ weighted-RE rate $\gamma_{\mathrm{Bias}} = 2$,
$\gamma_{\mathrm{Var}} = 8$):
$\phi(\varepsilon) = \varepsilon^{-1} + \varepsilon^{-2}$ for $\gamma_{\mathrm{Cost}} = 2$ and
$\phi(\varepsilon) = \varepsilon^{-3} + \varepsilon^{-2}$ for $\gamma_{\mathrm{Cost}} = 6$. -/
theorem table_elliptic_rate_saob_L_high (ε : ℝ) :
    multilevelComplexityRate 2 8 2 ε = ε ^ (-1 : ℝ) + ε ^ (-2 : ℝ) ∧
    multilevelComplexityRate 2 8 6 ε = ε ^ (-3 : ℝ) + ε ^ (-2 : ℝ) := by
  constructor
  · rw [multilevelComplexityRate_of_lt (by norm_num : (2 : ℝ) < 8)]
    norm_num
  · rw [multilevelComplexityRate_of_lt (by norm_num : (6 : ℝ) < 8)]
    norm_num

/-- Table 4.2, Row 7 ($\mathrm{MC}_{v^{L, 3}}$, $q = 1$,
$\gamma_{\mathrm{Bias}} = 4$, $\gamma_{\mathrm{Var}} = 0$):
$\phi(\varepsilon) = \varepsilon^{-0.5} + \varepsilon^{-2.5}$ for $\gamma_{\mathrm{Cost}} = 2$ and
$\phi(\varepsilon) = \varepsilon^{-1.5} + \varepsilon^{-3.5}$ for $\gamma_{\mathrm{Cost}} = 6$. -/
theorem table_elliptic_rate_mc_re (ε : ℝ) :
    multilevelComplexityRate 4 0 2 ε = ε ^ (-(1 / 2 : ℝ)) + ε ^ (-(5 / 2 : ℝ)) ∧
    multilevelComplexityRate 4 0 6 ε = ε ^ (-(3 / 2 : ℝ)) + ε ^ (-(7 / 2 : ℝ)) := by
  constructor
  · rw [multilevelComplexityRate_of_gt (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · rw [multilevelComplexityRate_of_gt (by norm_num : (0 : ℝ) < 6)]
    norm_num

/-- Table 4.2, Rows 8 & 10 ($\mathrm{RE},2_{v^{L, 3}}$ and
$\mathrm{SAOB},2_{v^{L, 3}}$, $q = 2$, $\gamma_{\mathrm{Bias}} = 4$,
$\gamma_{\mathrm{Var}} = 4$):
$\phi(\varepsilon) = \varepsilon^{-0.5} + \varepsilon^{-2}$ for $\gamma_{\mathrm{Cost}} = 2$ and
$\phi(\varepsilon) = \varepsilon^{-1.5} + \varepsilon^{-2.5}$ for $\gamma_{\mathrm{Cost}} = 6$. -/
theorem table_elliptic_rate_wre2_re (ε : ℝ) :
    multilevelComplexityRate 4 4 2 ε = ε ^ (-(1 / 2 : ℝ)) + ε ^ (-2 : ℝ) ∧
    multilevelComplexityRate 4 4 6 ε = ε ^ (-(3 / 2 : ℝ)) + ε ^ (-(5 / 2 : ℝ)) := by
  constructor
  · rw [multilevelComplexityRate_of_lt (by norm_num : (2 : ℝ) < 4)]
    norm_num
  · rw [multilevelComplexityRate_of_gt (by norm_num : (4 : ℝ) < 6)]
    norm_num

/-- Table 4.2, Rows 9, 11, 12 ($\mathrm{RE},3_{v^{L, 3}}$,
$\mathrm{SAOB},3_{v^{L, 3}}$, $\mathrm{SAOB}_{v^{L, 3}}$, $\gamma_{\mathrm{Bias}} = 4$,
$\gamma_{\mathrm{Var}} = 8$):
$\phi(\varepsilon) = \varepsilon^{-0.5} + \varepsilon^{-2}$ for $\gamma_{\mathrm{Cost}} = 2$ and
$\phi(\varepsilon) = \varepsilon^{-1.5} + \varepsilon^{-2}$ for $\gamma_{\mathrm{Cost}} = 6$. -/
theorem table_elliptic_rate_re3_re (ε : ℝ) :
    multilevelComplexityRate 4 8 2 ε = ε ^ (-(1 / 2 : ℝ)) + ε ^ (-2 : ℝ) ∧
    multilevelComplexityRate 4 8 6 ε = ε ^ (-(3 / 2 : ℝ)) + ε ^ (-2 : ℝ) := by
  constructor
  · rw [multilevelComplexityRate_of_lt (by norm_num : (2 : ℝ) < 8)]
    norm_num
  · rw [multilevelComplexityRate_of_lt (by norm_num : (6 : ℝ) < 8)]
    norm_num

/-- Section 4 elliptic PDE complexity instantiation (`\label{comp_ell}`, $\gamma_{\mathrm{Cost}}
= 2$): given a pathwise expansion of
order $q = 3$ with $\gamma(1) = 0, \gamma(2) = 2, \gamma(3) = 4$ and cost growth
$\gamma_{\mathrm{Cost}} = 2$, both $\mathrm{SAOB}_{v^{L, 3}}$ and $\mathrm{SAOB}, 2_{v^{L, 3}}$
achieve $\mathrm{MSE} \le \varepsilon^2$ at optimal asymptotic cost
$O(\varepsilon^{-0.5} + \varepsilon^{-2}) = O(\varepsilon^{-2})$. -/
theorem elliptic_saob_complexity_cost_two
    {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : ℕ → ℝ} (hγ2 : γ 2 = 2) (hγ3 : γ 3 = 4) {ε₀ : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ 3 γ 2) (hε₀ : 0 < ε₀)
    (hC : ∀ L, (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ).PosDef) :
    (∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ (p : ℝ) (mStar : AllModelGroups L → ℕ),
        0 < p ∧
        IsSAOBAllocation (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ)
          (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L)
          (reVector L γ L 3) p ⊤ mStar ∧
        meanSquaredError
          (blueEstimator μ (fun i : Fin L ↦ ZSeq (i.val + 1)) (allModelGroup L) mStar
            (reVector L γ L 3))
          (∫ ω, Z ω ∂μ) (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L) mStar ≤
          C * (ε ^ (-(1 / 2 : ℝ)) + ε ^ (-2 : ℝ))) ∧
    (∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ (p : ℝ) (mStar : AllModelGroups L → ℕ),
        0 < p ∧
        IsSAOBAllocation (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ)
          (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L)
          (reVector L γ L 3) p (2 : ℕ∞) mStar ∧
        meanSquaredError
          (blueEstimator μ (fun i : Fin L ↦ ZSeq (i.val + 1)) (allModelGroup L) mStar
            (reVector L γ L 3))
          (∫ ω, Z ω ∂μ) (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L) mStar ≤
          C * (ε ^ (-(1 / 2 : ℝ)) + ε ^ (-2 : ℝ))) := by
  constructor
  · obtain ⟨C, hC_pos, hB⟩ := saob_bound_re (by omega : 2 ≤ 3) hexp hε₀ hC le_top
    refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
    obtain ⟨L, hL, p, mStar, hp, hmStar, hmse, hcost⟩ := hB ε hε hε_le
    rw [hγ3, show (2 : ℝ) * 4 = 8 by norm_num, (table_elliptic_rate_re3_re ε).1] at hcost
    exact ⟨L, hL, p, mStar, hp, hmStar, hmse, hcost⟩
  · obtain ⟨C, hC_pos, hB⟩ := saob_bound_weighted_re (by omega : 2 ≤ 2) (by omega : 2 ≤ 3)
      le_rfl hexp hε₀ hC le_rfl
    refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
    obtain ⟨L, hL, p, mStar, hp, hmStar, hmse, hcost⟩ := hB ε hε hε_le
    rw [hγ3, hγ2, show (2 : ℝ) * 2 = 4 by norm_num, (table_elliptic_rate_wre2_re ε).1] at hcost
    exact ⟨L, hL, p, mStar, hp, hmStar, hmse, hcost⟩

/-- Section 4 elliptic PDE complexity instantiation (`\label{comp_ell}`, $\gamma_{\mathrm{Cost}}
= 6$): given a pathwise expansion of
order $q = 3$ with $\gamma(1) = 0, \gamma(2) = 2, \gamma(3) = 4$ and cost growth
$\gamma_{\mathrm{Cost}} = 6$ (matching the artificial cost $10^{-6} \cdot 2^{6\ell}$ in
`\label{equation_theoretical_costs}`), $\mathrm{SAOB}_{v^{L, 3}}$ achieves
$\mathrm{MSE} \le \varepsilon^2$ at optimal asymptotic cost
$O(\varepsilon^{-1.5} + \varepsilon^{-2}) = O(\varepsilon^{-2})$, whereas
$\mathrm{SAOB}, 2_{v^{L, 3}}$ achieves
$O(\varepsilon^{-1.5} + \varepsilon^{-2.5}) = O(\varepsilon^{-2.5})$. -/
theorem elliptic_saob_complexity_cost_six
    {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : ℕ → ℝ} (hγ2 : γ 2 = 2) (hγ3 : γ 3 = 4) {ε₀ : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ 3 γ 6) (hε₀ : 0 < ε₀)
    (hC : ∀ L, (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ).PosDef) :
    (∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ (p : ℝ) (mStar : AllModelGroups L → ℕ),
        0 < p ∧
        IsSAOBAllocation (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ)
          (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L)
          (reVector L γ L 3) p ⊤ mStar ∧
        meanSquaredError
          (blueEstimator μ (fun i : Fin L ↦ ZSeq (i.val + 1)) (allModelGroup L) mStar
            (reVector L γ L 3))
          (∫ ω, Z ω ∂μ) (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L) mStar ≤
          C * (ε ^ (-(3 / 2 : ℝ)) + ε ^ (-2 : ℝ))) ∧
    (∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L ≥ 1, ∃ (p : ℝ) (mStar : AllModelGroups L → ℕ),
        0 < p ∧
        IsSAOBAllocation (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ)
          (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L)
          (reVector L γ L 3) p (2 : ℕ∞) mStar ∧
        meanSquaredError
          (blueEstimator μ (fun i : Fin L ↦ ZSeq (i.val + 1)) (allModelGroup L) mStar
            (reVector L γ L 3))
          (∫ ω, Z ω ∂μ) (sampleMeasure μ mStar) ≤ ε ^ 2 ∧
        allocationCost (fun i : Fin L ↦ cost (i.val + 1)) (allModelGroup L) mStar ≤
          C * (ε ^ (-(3 / 2 : ℝ)) + ε ^ (-(5 / 2 : ℝ)))) := by
  constructor
  · obtain ⟨C, hC_pos, hB⟩ := saob_bound_re (by omega : 2 ≤ 3) hexp hε₀ hC le_top
    refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
    obtain ⟨L, hL, p, mStar, hp, hmStar, hmse, hcost⟩ := hB ε hε hε_le
    rw [hγ3, show (2 : ℝ) * 4 = 8 by norm_num, (table_elliptic_rate_re3_re ε).2] at hcost
    exact ⟨L, hL, p, mStar, hp, hmStar, hmse, hcost⟩
  · obtain ⟨C, hC_pos, hB⟩ := saob_bound_weighted_re (by omega : 2 ≤ 2) (by omega : 2 ≤ 3)
      le_rfl hexp hε₀ hC le_rfl
    refine ⟨C, hC_pos, fun ε hε hε_le ↦ ?_⟩
    obtain ⟨L, hL, p, mStar, hp, hmStar, hmse, hcost⟩ := hB ε hε hε_le
    rw [hγ3, hγ2, show (2 : ℝ) * 2 = 4 by norm_num, (table_elliptic_rate_wre2_re ε).2] at hcost
    exact ⟨L, hL, p, mStar, hp, hmStar, hmse, hcost⟩

end TableEllipticComplexity

end Papers.arxiv_2012_03658

end
