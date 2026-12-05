module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Koroliouk, V. S. Koroliuk, "Differential
   diffusion model with two equilibrium states", arXiv:2008.03571,
   https://arxiv.org/abs/2008.03571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_03571.StochasticApproximation

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Zone Classification and Equilibrium Basins for Discrete Markov Diffusion

Formalization of Theorem 3.2 (basin of attraction of the interior equilibrium `π = π₊ - π₋`,
basin of convergence to the boundary equilibrium `-1`, boundary absorption at `±1`, and
instability of `-π`) together with an explicit probability-space non-vacuity witness for both
convergence zones from Section 5 of D. Koroliouk and V. S. Koroliuk, "Differential diffusion model
with two equilibrium states" (`arXiv:2008.03571`), formalized under standard Lean axioms.

## Main declarations
- Zone classification: `thm3_2_attractive_projected`, `thm3_2_attractive_in_measure`,
  `thm3_2_attractive_event`, `thm3_2_repulsive_projected`, `thm3_2_repulsive_in_measure`,
  `thm3_2_repulsive_event`, `thm3_2_repulsive_not_tendsto_zero`.
- Boundary absorption and equilibrium orbits: `dmdIter_neg_one_const`, `dmdIter_one_const`,
  `dmdIter_neg_pi_zero_noise`, `dmdIter_pi_zero_noise`, `dmdIter_neg_pi_zero_noise_not_tendsto`.
- Non-vacuity witness: `exists_thm3_2_witness`.

## Source correspondence
- Section 5, Eqs. (5.8)–(5.11): `thm3_2_attractive_projected`, `thm3_2_attractive_in_measure`,
  `thm3_2_attractive_event`, `thm3_2_repulsive_projected`, `thm3_2_repulsive_in_measure`,
  `thm3_2_repulsive_event`, `dmdIter_neg_one_const`, `dmdIter_neg_pi_zero_noise`,
  `exists_thm3_2_witness`.

## Formalization Notes
- Theorem 3.2, Part II, Eq. (5.9) prints limit `0` for `-1 < α_N(0) < -π`; since
  `V₀(0) = -(V / 8) π^2 < 0`, trajectories on `[-1, -π)` converge to `-1`
  (`thm3_2_repulsive_projected`, `thm3_2_repulsive_in_measure`, `thm3_2_repulsive_event`,
  `thm3_2_repulsive_not_tendsto_zero`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2008_03571

private lemma integrable_sq_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : Integrable (fun ω ↦ f ω ^ 2) μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (by norm_num)

private lemma memLp_two_bdd_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ ω, |f ω| ≤ C)
    (hg : MemLp g 2 μ) : MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  refine (hg.const_mul C).mono (hf_meas.mul hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hf_bdd ω) (abs_nonneg _)

private lemma condExp_fun_mul_of_stronglyMeasurable_left {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω * g ω | m] =ᵐ[μ] fun ω ↦ f ω * μ[g | m] ω := by
  have hpi : (fun ω ↦ f ω * g ω) =ᵐ[μ] f * g := .of_forall fun ω ↦ (Pi.mul_apply f g ω).symm
  exact (condExp_congr_ae hpi).trans ((condExp_mul_of_stronglyMeasurable_left hf
    (hfg.congr hpi) hg).trans (.of_forall fun ω ↦ Pi.mul_apply f (μ[g | m]) ω))

private lemma abs_binaryDiffCoeff_le_one (πPlus πMinus V c : ℝ) :
    |binaryDiffCoeff πPlus πMinus V c| ≤ 1 := by
  rw [binaryDiffCoeff_apply, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt
    (by rw [binaryDiffCoeffSq_apply]; linarith [sq_nonneg (binaryCondMean πPlus πMinus V c)])

section ZoneClassification

private lemma projDmdIter_eq_projRobbinsMonroIter (πPlus πMinus V a u v : ℝ) (Δμ : ℕ → ℝ)
    (c₀ : ℝ) (k : ℕ) :
    projDmdIter πPlus πMinus V a u v Δμ c₀ k =
      projRobbinsMonroIter (binaryDrift πPlus πMinus V) (saStepSize a)
        (fun j ↦ -binaryDiffCoeff πPlus πMinus V
          (projDmdIter πPlus πMinus V a u v Δμ c₀ j) * Δμ j) u v c₀ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [projDmdIter_succ, projRobbinsMonroIter_succ, ← ih]; ring_nf

private lemma stronglyAdapted_projDmdIter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (πPlus πMinus V a u v : ℝ) {Δμ : ℕ → Ω → ℝ}
    (hΔμ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δμ k)) (c₀ : ℝ) :
    StronglyAdapted ℱ (fun k ω ↦ projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k) := by
  intro k; induction k with
  | zero => exact stronglyMeasurable_const
  | succ m ih =>
    have hXm := ih.mono (ℱ.mono (Nat.le_succ m))
    change StronglyMeasurable[ℱ (m + 1)]
      (fun ω ↦ projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ (m + 1))
    simp_rw [projDmdIter_succ]
    have hdrift := ((continuous_binaryDrift (πPlus := πPlus) (πMinus := πMinus)
      (V := V)).comp_stronglyMeasurable hXm).neg
    have hdiff := ((continuous_binaryDiffCoeff (πPlus := πPlus) (πMinus := πMinus)
      (V := V)).comp_stronglyMeasurable hXm).mul (hΔμ_meas m)
    exact (continuous_projInterval u v).comp_stronglyMeasurable
      (hXm.add ((hdrift.add hdiff).const_mul (saStepSize a m)))

private lemma stronglyAdapted_dmdIter {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (πPlus πMinus V a : ℝ) {Δμ : ℕ → Ω → ℝ}
    (hΔμ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δμ k)) (c₀ : ℝ) :
    StronglyAdapted ℱ (fun k ω ↦ dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) := by
  intro k; induction k with
  | zero => exact stronglyMeasurable_const
  | succ m ih =>
    have hXm := ih.mono (ℱ.mono (Nat.le_succ m))
    change StronglyMeasurable[ℱ (m + 1)]
      (fun ω ↦ dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ (m + 1))
    simp_rw [dmdIter_succ]
    have hdrift := ((continuous_binaryDrift (πPlus := πPlus) (πMinus := πMinus)
      (V := V)).comp_stronglyMeasurable hXm).neg
    have hdiff := ((continuous_binaryDiffCoeff (πPlus := πPlus) (πMinus := πMinus)
      (V := V)).comp_stronglyMeasurable hXm).mul (hΔμ_meas m)
    exact hXm.add ((hdrift.add hdiff).const_mul (saStepSize a m))

private lemma dmdNoise_isMartingaleDifference_and_growth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {πPlus πMinus V : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {Δμ : ℕ → Ω → ℝ} (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ)
    (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ) {α : ℕ → Ω → ℝ} (hα_adp : StronglyAdapted ℱ α)
    (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ binaryDiffCoeffSq πPlus πMinus V (α k ω) / (N : ℝ)) :
    let ξ : ℕ → Ω → ℝ := fun k ω ↦ -binaryDiffCoeff πPlus πMinus V (α k ω) * Δμ k ω
    MeasureTheory.IsMartingaleDifference ξ ℱ μ ∧ (∀ k, MemLp (ξ k) 2 μ) ∧
      ∀ k, μ[fun ω ↦ ξ k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) / (N : ℝ) := by
  intro ξ; let S : ℕ → Ω → ℝ := fun k ω ↦ -binaryDiffCoeff πPlus πMinus V (α k ω)
  have hS_adp : StronglyAdapted ℱ S := fun k ↦ ((continuous_binaryDiffCoeff (πPlus := πPlus)
    (πMinus := πMinus) (V := V)).comp_stronglyMeasurable (hα_adp k)).neg
  have hS_bdd : ∀ k ω, |S k ω| ≤ 1 :=
    fun k ω ↦ (abs_neg _).trans_le (abs_binaryDiffCoeff_le_one πPlus πMinus V (α k ω))
  refine ⟨hΔμ_md.smul_adapted_of_bdd hS_adp (fun k ↦ ⟨1, hS_bdd k⟩),
    fun k ↦ memLp_two_bdd_mul ((hS_adp k).mono (ℱ.le k)).aestronglyMeasurable zero_le_one
      (hS_bdd k) (hΔμ_L2 k), fun k ↦ ?_⟩
  have hΔ2_int : Integrable (fun ω ↦ Δμ k ω ^ 2) μ := integrable_sq_of_memLp (hΔμ_L2 k)
  have hS2_meas : StronglyMeasurable[ℱ k] (fun ω ↦ S k ω ^ 2) := (hS_adp k).pow 2
  have hS2Δ2_int : Integrable (fun ω ↦ S k ω ^ 2 * Δμ k ω ^ 2) μ :=
    hΔ2_int.bdd_mul (hS2_meas.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hS_bdd k ω))
  rw [show (fun ω ↦ ξ k ω ^ 2) = fun ω ↦ S k ω ^ 2 * Δμ k ω ^ 2 from
    funext fun ω ↦ by dsimp [ξ, S]; ring]
  have hcond_nn := condExp_nonneg (m := ℱ k) (ae_of_all μ fun ω ↦ sq_nonneg (Δμ k ω))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  filter_upwards [condExp_fun_mul_of_stronglyMeasurable_left hS2_meas hS2Δ2_int hΔ2_int,
    hΔμ_sq k, hcond_nn] with ω hm hsq hnn
  simp only [Pi.zero_apply] at hnn
  have hσ_nn : 0 ≤ binaryDiffCoeffSq πPlus πMinus V (α k ω) := by
    have h := mul_nonneg (hsq ▸ hnn) hN_pos.le; rwa [div_mul_cancel₀ _ hN_pos.ne'] at h
  have hσ_le : binaryDiffCoeffSq πPlus πMinus V (α k ω) ≤ 1 := by
    rw [binaryDiffCoeffSq_apply]; linarith [sq_nonneg (binaryCondMean πPlus πMinus V (α k ω))]
  have hS2_eq : S k ω ^ 2 = binaryDiffCoeffSq πPlus πMinus V (α k ω) := by
    change (-binaryDiffCoeff πPlus πMinus V (α k ω)) ^ 2 = _; rw [neg_sq]; exact Real.sq_sqrt hσ_nn
  rw [hm, hsq, hS2_eq]
  linarith [mul_le_mul hσ_le (div_le_div_of_nonneg_right hσ_le hN_pos.le)
    (div_nonneg hσ_nn hN_pos.le) zero_le_one]

private lemma thm3_2_proj_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a u v cStar : ℝ} {N : ℕ}
    (ha : 0 < a) (hN : 1 ≤ N) (hcStar : cStar ∈ Set.Icc u v)
    (hpos : ∀ c ∈ Set.Icc u v, c ≠ cStar → 0 < (c - cStar) * binaryDrift πPlus πMinus V c)
    (c₀ : ℝ) {Δμ : ℕ → Ω → ℝ} (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ)
    (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ) (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦
      binaryDiffCoeffSq πPlus πMinus V
        (projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun k ↦ projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k) atTop (𝓝 cStar) := by
  let α : ℕ → Ω → ℝ := fun k ω ↦ projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k
  have hα_adp := stronglyAdapted_projDmdIter πPlus πMinus V a u v hΔμ_md.stronglyMeasurable_succ c₀
  obtain ⟨hξ_md, hξ_L2, hξ_growth⟩ :=
    dmdNoise_isMartingaleDifference_and_growth hN hΔμ_md hΔμ_L2 hα_adp hΔμ_sq
  have hC₂ : (0 : ℝ) ≤ 1 / (N : ℝ) := (by positivity)
  have hα_eq : ∀ ω k, α k ω = projRobbinsMonroIter (binaryDrift πPlus πMinus V) (saStepSize a)
      (fun j ↦ -binaryDiffCoeff πPlus πMinus V (α j ω) * Δμ j ω) u v c₀ k :=
    fun ω k ↦ projDmdIter_eq_projRobbinsMonroIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k
  have hξ_growth' : ∀ k, μ[fun ω ↦ (-binaryDiffCoeff πPlus πMinus V (α k ω) * Δμ k ω) ^ 2 | ℱ k]
      ≤ᵐ[μ] fun ω ↦ (1 / (N : ℝ)) * (1 +
        (projRobbinsMonroIter (binaryDrift πPlus πMinus V) (saStepSize a)
          (fun j ↦ -binaryDiffCoeff πPlus πMinus V (α j ω) * Δμ j ω) u v c₀ k - cStar) ^ 2) :=
    fun k ↦ (hξ_growth k).mono fun ω hω ↦ hω.trans (le_mul_of_one_le_right hC₂ (by
      linarith [sq_nonneg (projRobbinsMonroIter (binaryDrift πPlus πMinus V) (saStepSize a)
        (fun j ↦ -binaryDiffCoeff πPlus πMinus V (α j ω) * Δμ j ω) u v c₀ k - cStar)]))
  obtain ⟨hae, _⟩ := thm3_1_nevelson_hasminskii_projected continuous_binaryDrift hcStar hpos
    (isRobbinsMonroStepSize_saStepSize ha) stronglyMeasurable_const hξ_md hξ_L2 hC₂ hξ_growth'
  exact hae.mono fun ω hω ↦ hω.congr fun k ↦ (hα_eq ω k).symm

private lemma thm3_2_event_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a u v cStar : ℝ} {N : ℕ}
    (ha : 0 < a) (hN : 1 ≤ N) (hcStar : cStar ∈ Set.Icc u v)
    (hroot : binaryDrift πPlus πMinus V cStar = 0)
    (hpos : ∀ c ∈ Set.Icc u v, c ≠ cStar → 0 < (c - cStar) * binaryDrift πPlus πMinus V c)
    (c₀ : ℝ) {Δμ : ℕ → Ω → ℝ} (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ)
    (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ) (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦
      binaryDiffCoeffSq πPlus πMinus V
        (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) :
    let α : ℕ → Ω → ℝ := fun k ω ↦ dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k
    ∀ᵐ ω ∂μ, (∀ k, α k ω ∈ Set.Icc u v) → Tendsto (fun k ↦ α k ω) atTop (𝓝 cStar) := by
  intro α; have hα_adp := stronglyAdapted_dmdIter πPlus πMinus V a hΔμ_md.stronglyMeasurable_succ c₀
  obtain ⟨hξ_md, hξ_L2, hξ_growth⟩ :=
    dmdNoise_isMartingaleDifference_and_growth hN hΔμ_md hΔμ_L2 hα_adp hΔμ_sq
  have hC₂ : (0 : ℝ) ≤ 1 / (N : ℝ) := (by positivity)
  have hα_eq : ∀ ω k, α k ω =
      ProbabilityTheory.robbinsMonroIter (binaryDrift πPlus πMinus V) (saStepSize a)
        (fun j ↦ -binaryDiffCoeff πPlus πMinus V (α j ω) * Δμ j ω) c₀ k :=
    fun ω k ↦ congrFun (dmdIter_eq_robbinsMonroIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀) k
  have hξ_growth' : ∀ k, μ[fun ω ↦ (-binaryDiffCoeff πPlus πMinus V (α k ω) * Δμ k ω) ^ 2 | ℱ k]
      ≤ᵐ[μ] fun ω ↦ (1 / (N : ℝ)) * (1 +
        (ProbabilityTheory.robbinsMonroIter (binaryDrift πPlus πMinus V) (saStepSize a)
          (fun j ↦ -binaryDiffCoeff πPlus πMinus V (α j ω) * Δμ j ω) c₀ k - cStar) ^ 2) :=
    fun k ↦ (hξ_growth k).mono fun ω hω ↦ hω.trans (le_mul_of_one_le_right hC₂ (by
      linarith [sq_nonneg (ProbabilityTheory.robbinsMonroIter (binaryDrift πPlus πMinus V)
        (saStepSize a) (fun j ↦ -binaryDiffCoeff πPlus πMinus V (α j ω) * Δμ j ω) c₀ k - cStar)]))
  have hae := thm3_1_nevelson_hasminskii_event continuous_binaryDrift hcStar hroot hpos
    (isRobbinsMonroStepSize_saStepSize ha) stronglyMeasurable_const hξ_md hξ_L2 hC₂ hξ_growth'
  exact hae.mono fun ω hω hmem ↦ (hω fun k ↦ by
    dsimp only; rw [← hα_eq ω k]; exact hmem k).congr fun k ↦ (hα_eq ω k).symm

/-- **Theorem 3.2, Part I (Attractive equilibrium `π = π₊ - π₋`, projected a.s. form)**. -/
theorem thm3_2_attractive_projected {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a u v : ℝ} {N : ℕ}
    (hπ : πPlus + πMinus = 1) (hπMinus : 0 < πMinus) (hV0 : 0 < V)
    (ha : 0 < a) (hN : 1 ≤ N)
    (hsub : Set.Icc u v ⊆ Set.Ioo (-(πPlus - πMinus)) 1)
    (hπ_mem : πPlus - πMinus ∈ Set.Icc u v) (c₀ : ℝ) {Δμ : ℕ → Ω → ℝ}
    (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ) (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ)
    (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k)
      atTop (𝓝 (πPlus - πMinus)) :=
  thm3_2_proj_aux ha hN hπ_mem
    (fun _ hc hne ↦ sub_pi_mul_binaryDrift_pos hπ hV0 hπMinus (hsub hc) hne) c₀ hΔμ_md hΔμ_L2 hΔμ_sq

/-- **Theorem 3.2, Part I (Attractive equilibrium `π = π₊ - π₋`, convergence in probability)**. -/
theorem thm3_2_attractive_in_measure {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a u v : ℝ} {N : ℕ}
    (hπ : πPlus + πMinus = 1) (hπMinus : 0 < πMinus) (hV0 : 0 < V)
    (ha : 0 < a) (hN : 1 ≤ N)
    (hsub : Set.Icc u v ⊆ Set.Ioo (-(πPlus - πMinus)) 1)
    (hπ_mem : πPlus - πMinus ∈ Set.Icc u v) (c₀ : ℝ) {Δμ : ℕ → Ω → ℝ}
    (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ) (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ)
    (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) :
    MeasureTheory.TendstoInMeasure μ
      (fun k ω ↦ projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k)
      atTop (fun _ ↦ πPlus - πMinus) :=
  tendstoInMeasure_of_tendsto_ae (fun k ↦ (((stronglyAdapted_projDmdIter πPlus πMinus V a u v
    hΔμ_md.stronglyMeasurable_succ c₀) k).mono (ℱ.le k)).aestronglyMeasurable)
    (thm3_2_attractive_projected hπ hπMinus hV0 ha hN hsub hπ_mem c₀ hΔμ_md hΔμ_L2 hΔμ_sq)

/-- **Theorem 3.2, Part I (Attractive equilibrium `π = π₊ - π₋`, unprojected event form)**. -/
theorem thm3_2_attractive_event {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a u v : ℝ} {N : ℕ}
    (hπ : πPlus + πMinus = 1) (hπMinus : 0 < πMinus) (hV0 : 0 < V)
    (ha : 0 < a) (hN : 1 ≤ N)
    (hsub : Set.Icc u v ⊆ Set.Ioo (-(πPlus - πMinus)) 1)
    (hπ_mem : πPlus - πMinus ∈ Set.Icc u v) (c₀ : ℝ) {Δμ : ℕ → Ω → ℝ}
    (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ) (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ)
    (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) :
    let α : ℕ → Ω → ℝ := fun k ω ↦ dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k
    ∀ᵐ ω ∂μ, (∀ k, α k ω ∈ Set.Icc u v) → Tendsto (fun k ↦ α k ω) atTop (𝓝 (πPlus - πMinus)) :=
  thm3_2_event_aux ha hN hπ_mem (binaryDrift_sub hπ)
    (fun _ hc hne ↦ sub_pi_mul_binaryDrift_pos hπ hV0 hπMinus (hsub hc) hne) c₀ hΔμ_md hΔμ_L2 hΔμ_sq

/-- **Theorem 3.2, Part II (Repulsive equilibrium `-π = -(π₊ - π₋)`, projected a.s. form)**
(repairing Eq. 5.9's printed limit `0` to `-1`). -/
theorem thm3_2_repulsive_projected {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a u v : ℝ} {N : ℕ}
    (hπ : πPlus + πMinus = 1) (hπ_lt : πMinus < πPlus) (hV0 : 0 < V)
    (ha : 0 < a) (hN : 1 ≤ N)
    (hsub : Set.Icc u v ⊆ Set.Ico (-1) (-(πPlus - πMinus)))
    (hneg1_mem : (-1 : ℝ) ∈ Set.Icc u v) (c₀ : ℝ) {Δμ : ℕ → Ω → ℝ}
    (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ) (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ)
    (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k)
      atTop (𝓝 (-1)) :=
  thm3_2_proj_aux ha hN hneg1_mem (fun _ hc hne ↦ by
    have hico := hsub hc
    simpa only [sub_neg_eq_add] using
      add_one_mul_binaryDrift_pos hπ hV0 hπ_lt ⟨lt_of_le_of_ne hico.1 (Ne.symm hne), hico.2⟩)
    c₀ hΔμ_md hΔμ_L2 hΔμ_sq

/-- **Theorem 3.2, Part II (Repulsive equilibrium `-π = -(π₊ - π₋)`, convergence in probability)**.
-/
theorem thm3_2_repulsive_in_measure {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a u v : ℝ} {N : ℕ}
    (hπ : πPlus + πMinus = 1) (hπ_lt : πMinus < πPlus) (hV0 : 0 < V)
    (ha : 0 < a) (hN : 1 ≤ N)
    (hsub : Set.Icc u v ⊆ Set.Ico (-1) (-(πPlus - πMinus)))
    (hneg1_mem : (-1 : ℝ) ∈ Set.Icc u v) (c₀ : ℝ) {Δμ : ℕ → Ω → ℝ}
    (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ) (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ)
    (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) :
    MeasureTheory.TendstoInMeasure μ
      (fun k ω ↦ projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k) atTop (fun _ ↦ -1) :=
  tendstoInMeasure_of_tendsto_ae (fun k ↦ (((stronglyAdapted_projDmdIter πPlus πMinus V a u v
    hΔμ_md.stronglyMeasurable_succ c₀) k).mono (ℱ.le k)).aestronglyMeasurable)
    (thm3_2_repulsive_projected hπ hπ_lt hV0 ha hN hsub hneg1_mem c₀
      hΔμ_md hΔμ_L2 hΔμ_sq)

/-- **Theorem 3.2, Part II (Repulsive equilibrium `-π = -(π₊ - π₋)`, unprojected event form)**
(repairing Eq. 5.9's printed limit `0` to `-1`). -/
theorem thm3_2_repulsive_event {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a u v : ℝ} {N : ℕ}
    (hπ : πPlus + πMinus = 1) (hπ_lt : πMinus < πPlus) (hV0 : 0 < V)
    (ha : 0 < a) (hN : 1 ≤ N)
    (hsub : Set.Icc u v ⊆ Set.Ico (-1) (-(πPlus - πMinus)))
    (hneg1_mem : (-1 : ℝ) ∈ Set.Icc u v) (c₀ : ℝ) {Δμ : ℕ → Ω → ℝ}
    (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ) (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ)
    (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) :
    let α : ℕ → Ω → ℝ := fun k ω ↦ dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k
    ∀ᵐ ω ∂μ, (∀ k, α k ω ∈ Set.Icc u v) → Tendsto (fun k ↦ α k ω) atTop (𝓝 (-1)) :=
  thm3_2_event_aux ha hN hneg1_mem (binaryDrift_neg_one πPlus πMinus V) (fun _ hc hne ↦ by
    have hico := hsub hc
    simpa only [sub_neg_eq_add] using
      add_one_mul_binaryDrift_pos hπ hV0 hπ_lt ⟨lt_of_le_of_ne hico.1 (Ne.symm hne), hico.2⟩)
    c₀ hΔμ_md hΔμ_L2 hΔμ_sq

/-- Refutation of Eq. (5.9)'s printed limit `0` on `[-1, -(π₊ - π₋))`. -/
theorem thm3_2_repulsive_not_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a u v : ℝ} {N : ℕ}
    (hπ : πPlus + πMinus = 1) (hπ_lt : πMinus < πPlus) (hV0 : 0 < V)
    (ha : 0 < a) (hN : 1 ≤ N)
    (hsub : Set.Icc u v ⊆ Set.Ico (-1) (-(πPlus - πMinus)))
    (hneg1_mem : (-1 : ℝ) ∈ Set.Icc u v) (c₀ : ℝ) {Δμ : ℕ → Ω → ℝ}
    (hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ) (hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ)
    (hΔμ_sq : ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) :
    ¬ (∀ᵐ ω ∂μ, Tendsto (fun k ↦ projDmdIter πPlus πMinus V a u v (fun j ↦ Δμ j ω) c₀ k)
      atTop (𝓝 0)) := by
  intro hzero
  obtain ⟨ω, hω⟩ := ((thm3_2_repulsive_projected hπ hπ_lt hV0 ha hN hsub hneg1_mem c₀
    hΔμ_md hΔμ_L2 hΔμ_sq).and hzero).exists
  exact absurd (tendsto_nhds_unique hω.1 hω.2) (by norm_num)

/-- Boundary absorption at `-1`: `dmdIter` starting at `-1` stays identically equal to `-1`. -/
theorem dmdIter_neg_one_const (πPlus πMinus V a : ℝ) (Δμ : ℕ → ℝ) (k : ℕ) :
    dmdIter πPlus πMinus V a Δμ (-1) k = -1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [dmdIter_succ, ih, binaryDrift_neg_one, binaryDiffCoeff_apply, binaryDiffCoeffSq_apply,
      binaryCondMean_apply, binaryDrift_neg_one]; norm_num

/-- Boundary absorption at `1`: `dmdIter` starting at `1` stays identically equal to `1`. -/
theorem dmdIter_one_const (πPlus πMinus V a : ℝ) (Δμ : ℕ → ℝ) (k : ℕ) :
    dmdIter πPlus πMinus V a Δμ 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [dmdIter_succ, ih, binaryDrift_one, binaryDiffCoeff_apply, binaryDiffCoeffSq_apply,
      binaryCondMean_apply, binaryDrift_one]; norm_num

/-- Unstable equilibrium at `-π = -(π₊ - π₋)` under zero noise. -/
theorem dmdIter_neg_pi_zero_noise {πPlus πMinus : ℝ} (hπ : πPlus + πMinus = 1) (V a : ℝ) (k : ℕ) :
    dmdIter πPlus πMinus V a (fun _ ↦ 0) (-(πPlus - πMinus)) k = -(πPlus - πMinus) := by
  induction k with | zero => rfl | succ m ih => rw [dmdIter_succ, ih, binaryDrift_neg_sub hπ]; ring

/-- Interior equilibrium at `π = π₊ - π₋` under zero noise. -/
theorem dmdIter_pi_zero_noise {πPlus πMinus : ℝ} (hπ : πPlus + πMinus = 1) (V a : ℝ) (k : ℕ) :
    dmdIter πPlus πMinus V a (fun _ ↦ 0) (πPlus - πMinus) k = πPlus - πMinus := by
  induction k with | zero => rfl | succ m ih => rw [dmdIter_succ, ih, binaryDrift_sub hπ]; ring

/-- Instability of `-π`: under zero noise, `dmdIter` starting at `-π` stays at `-π` and
converges neither to `π`, nor to `-1`, nor to `0`. -/
theorem dmdIter_neg_pi_zero_noise_not_tendsto {πPlus πMinus : ℝ} (hπ : πPlus + πMinus = 1)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (V a : ℝ) :
    ¬ Tendsto (dmdIter πPlus πMinus V a (fun _ ↦ 0) (-(πPlus - πMinus)))
        atTop (𝓝 (πPlus - πMinus)) ∧
      ¬ Tendsto (dmdIter πPlus πMinus V a (fun _ ↦ 0) (-(πPlus - πMinus))) atTop (𝓝 (-1)) ∧
      ¬ Tendsto (dmdIter πPlus πMinus V a (fun _ ↦ 0) (-(πPlus - πMinus))) atTop (𝓝 0) := by
  rw [show dmdIter πPlus πMinus V a (fun _ ↦ 0) (-(πPlus - πMinus)) = fun _ ↦ -(πPlus - πMinus)
    from funext (dmdIter_neg_pi_zero_noise hπ V a)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have heq := tendsto_nhds_unique h tendsto_const_nhds <;> linarith

private noncomputable def witnessState (πPlus πMinus V a : ℝ) (N : ℕ) (c₀ : ℝ)
    (ω : ℕ → Bool) : ℕ → ℝ
  | 0 => c₀
  | k + 1 => let c := witnessState πPlus πMinus V a N c₀ ω k
    c + saStepSize a k * (-binaryDrift πPlus πMinus V c + binaryDiffCoeff πPlus πMinus V c *
      ((binaryDiffCoeff πPlus πMinus V c / Real.sqrt (N : ℝ)) * (if ω k then 1 else -1)))

private noncomputable def witnessNoise (πPlus πMinus V a : ℝ) (N : ℕ) (c₀ : ℝ) (ω : ℕ → Bool)
    (k : ℕ) : ℝ := (binaryDiffCoeff πPlus πMinus V (witnessState πPlus πMinus V a N c₀ ω k) /
  Real.sqrt (N : ℝ)) * (if ω k then 1 else -1)

private lemma witnessState_eq_dmdIter (πPlus πMinus V a : ℝ) (N : ℕ) (c₀ : ℝ) (ω : ℕ → Bool)
    (k : ℕ) : witnessState πPlus πMinus V a N c₀ ω k =
      dmdIter πPlus πMinus V a (witnessNoise πPlus πMinus V a N c₀ ω) c₀ k := by
  induction k with | zero => rfl | succ m ih => rw [witnessState, dmdIter_succ, ← ih]; rfl

private lemma witness_step_eq {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) (b : Bool) :
    binaryDiffCoeff (3 / 4) (1 / 4) 2 c * ((binaryDiffCoeff (3 / 4) (1 / 4) 2 c /
      Real.sqrt (16384 : ℝ)) * (if b then (1 : ℝ) else -1)) =
      (binaryDiffCoeffSq (3 / 4) (1 / 4) 2 c / 128) * (if b then (1 : ℝ) else -1) := by
  have hσ := binaryDiffCoeffSq_nonneg (πPlus := 3 / 4) (πMinus := 1 / 4) (V := 2) (c := c)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  rw [show Real.sqrt (16384 : ℝ) = 128 by
    rw [show (16384 : ℝ) = 128 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← mul_assoc, mul_div_assoc', ← sq, binaryDiffCoeff_apply, Real.sq_sqrt hσ]

private lemma witness_attractive_invariant (ω : ℕ → Bool) (k : ℕ) :
    witnessState (3 / 4) (1 / 4) 2 (1 / 2) 16384 0 ω k ∈ Set.Icc (-3 / 8 : ℝ) (7 / 8) := by
  induction k with
  | zero => dsimp [witnessState]; norm_num
  | succ m ih =>
    rw [witnessState]; set c := witnessState (3 / 4) (1 / 4) 2 (1 / 2) 16384 0 ω m
    set step := binaryDiffCoeff (3 / 4) (1 / 4) 2 c * ((binaryDiffCoeff (3 / 4) (1 / 4) 2 c /
      Real.sqrt (16384 : ℝ)) * (if ω m then (1 : ℝ) else -1))
    change c + saStepSize (1 / 2) m * (-binaryDrift (3 / 4) (1 / 4) 2 c + step) ∈
      Set.Icc (-3 / 8 : ℝ) (7 / 8)
    have hdrift_eq : binaryDrift (3 / 4) (1 / 4) 2 c =
        (1 / 4) * (1 - c ^ 2) * (c ^ 2 - 1 / 4) := by rw [binaryDrift_eq (by norm_num)]; ring
    have hc2_ub : c ^ 2 ≤ 49 / 64 := (by nlinarith [ih.1, ih.2])
    have h3 : |c ^ 2 - 1 / 4| ≤ 33 / 64 := abs_le.mpr ⟨by linarith [sq_nonneg c], by linarith⟩
    have hdrift_abs : |binaryDrift (3 / 4) (1 / 4) 2 c| ≤ 33 / 256 := by
      rw [hdrift_eq, abs_mul, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num,
        abs_of_nonneg (by linarith)]; nlinarith [show (15 : ℝ) / 64 ≤ 1 - c ^ 2 by linarith,
          show 1 - c ^ 2 ≤ 1 by linarith [sq_nonneg c]]
    have hnoise_abs : |step| ≤ 1 / 128 := by
      have hσ_le : binaryDiffCoeffSq (3 / 4) (1 / 4) 2 c ≤ 1 := by
        rw [binaryDiffCoeffSq_apply]; linarith [sq_nonneg (binaryCondMean (3 / 4) (1 / 4) 2 c)]
      have hσ_nn := binaryDiffCoeffSq_nonneg (πPlus := 3 / 4) (πMinus := 1 / 4) (V := 2) (c := c)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ⟨by linarith [ih.1], by linarith [ih.2]⟩
      rw [show step = (binaryDiffCoeffSq (3 / 4) (1 / 4) 2 c / 128) *
        (if ω m then (1 : ℝ) else -1) from
          witness_step_eq ⟨by linarith [ih.1], by linarith [ih.2]⟩ (ω m),
        abs_mul, abs_div, show |(128 : ℝ)| = 128 by norm_num, abs_of_nonneg hσ_nn]
      have heps : |if ω m then (1 : ℝ) else -1| ≤ 1 := by split_ifs <;> norm_num
      linarith [mul_le_mul (div_le_div_of_nonneg_right hσ_le (by norm_num : (0 : ℝ) ≤ 128))
        heps (abs_nonneg _) (by norm_num)]
    have hstep_le := saStepSize_le (by norm_num : (0 : ℝ) ≤ 1 / 2) m
    have hstep_nn := saStepSize_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m
    have hinc_b := abs_le.mp (show |saStepSize (1 / 2) m *
        (-binaryDrift (3 / 4) (1 / 4) 2 c + step)| ≤ 35 / 512 by
      have htri := abs_add_le (-binaryDrift (3 / 4) (1 / 4) 2 c) step; rw [abs_neg] at htri
      rw [abs_mul, abs_of_nonneg hstep_nn]
      nlinarith [abs_nonneg (-binaryDrift (3 / 4) (1 / 4) 2 c + step)])
    have hnoise_b := abs_le.mp hnoise_abs; constructor
    · rcases le_or_gt c (1 / 4) with hcm | hmc
      · have hc2_small : c ^ 2 ≤ 9 / 64 := (by nlinarith [ih.1])
        have hdrift_ub : binaryDrift (3 / 4) (1 / 4) 2 c ≤ -(385 / 16384) := by
          rw [hdrift_eq]; nlinarith [show (55 : ℝ) / 64 ≤ 1 - c ^ 2 by linarith,
            show c ^ 2 - 1 / 4 ≤ -(7 / 64) by linarith]
        linarith [ih.1, mul_nonneg hstep_nn
          (by linarith [hnoise_b.1] : 0 ≤ -binaryDrift (3 / 4) (1 / 4) 2 c + step)]
      · linarith [hinc_b.1]
    · rcases le_or_gt c (5 / 8) with hcm | hmc
      · linarith [hinc_b.2]
      · have hc2_large : 25 / 64 ≤ c ^ 2 := (by nlinarith)
        have hdrift_lb : 135 / 16384 ≤ binaryDrift (3 / 4) (1 / 4) 2 c := by
          rw [hdrift_eq]; nlinarith [show (9 : ℝ) / 64 ≤ c ^ 2 - 1 / 4 by linarith]
        linarith [ih.2, mul_nonpos_of_nonneg_of_nonpos hstep_nn
          (by linarith [hnoise_b.2] : -binaryDrift (3 / 4) (1 / 4) 2 c + step ≤ 0)]

private lemma witness_repulsive_invariant (ω : ℕ → Bool) (k : ℕ) :
    witnessState (3 / 4) (1 / 4) 2 (1 / 2) 16384 (-3 / 4) ω k ∈ Set.Icc (-1 : ℝ) (-5 / 8) := by
  induction k with
  | zero => dsimp [witnessState]; norm_num
  | succ m ih =>
    rw [witnessState]; set c := witnessState (3 / 4) (1 / 4) 2 (1 / 2) 16384 (-3 / 4) ω m
    set t := c + 1; set step := binaryDiffCoeff (3 / 4) (1 / 4) 2 c * ((binaryDiffCoeff
      (3 / 4) (1 / 4) 2 c / Real.sqrt (16384 : ℝ)) * (if ω m then (1 : ℝ) else -1))
    change c + saStepSize (1 / 2) m * (-binaryDrift (3 / 4) (1 / 4) 2 c + step) ∈
      Set.Icc (-1 : ℝ) (-5 / 8)
    have ht_nn : 0 ≤ t := by dsimp [t]; linarith [ih.1]
    have ht_ub : t ≤ 3 / 8 := by dsimp [t]; linarith [ih.2]
    have hq_nn : 0 ≤ (1 / 4 : ℝ) * t := mul_nonneg (by norm_num) ht_nn
    have hdrift_t : binaryDrift (3 / 4) (1 / 4) 2 c =
        (1 / 4) * t * (2 - t) * (1 / 2 - t) * (3 / 2 - t) := by
      rw [binaryDrift_eq (by norm_num)]; dsimp [t]; ring
    have hdrift_ub : binaryDrift (3 / 4) (1 / 4) 2 c ≤ (3 / 8) * t := by
      rw [hdrift_t]; have h1 := mul_le_mul_of_nonneg_left (by linarith : 2 - t ≤ 2) hq_nn
      have h2 := mul_le_mul h1 (by linarith : 1 / 2 - t ≤ 1 / 2) (by linarith)
        (mul_nonneg hq_nn (by norm_num))
      linarith [mul_le_mul h2 (by linarith : 3 / 2 - t ≤ 3 / 2) (by linarith)
        (mul_nonneg (mul_nonneg hq_nn (by norm_num)) (by norm_num))]
    have hdrift_lb : (117 / 2048 : ℝ) * t ≤ binaryDrift (3 / 4) (1 / 4) 2 c := by
      rw [hdrift_t]; have h1 := mul_le_mul_of_nonneg_left (by linarith : 13 / 8 ≤ 2 - t) hq_nn
      have h2 := mul_le_mul h1 (by linarith : 1 / 8 ≤ 1 / 2 - t) (by norm_num)
        (mul_nonneg hq_nn (by linarith))
      linarith [mul_le_mul h2 (by linarith : 9 / 8 ≤ 3 / 2 - t) (by norm_num)
        (mul_nonneg (mul_nonneg hq_nn (by linarith)) (by linarith))]
    have hdrift_nn : 0 ≤ binaryDrift (3 / 4) (1 / 4) 2 c :=
      (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 117 / 2048) ht_nn])
    have hσ2_eq : binaryDiffCoeffSq (3 / 4) (1 / 4) 2 c =
        (t - binaryDrift (3 / 4) (1 / 4) 2 c) * (2 - t + binaryDrift (3 / 4) (1 / 4) 2 c) := by
      rw [binaryDiffCoeffSq_apply, binaryCondMean_apply]; dsimp [t]; ring
    have hσ2_nn : 0 ≤ binaryDiffCoeffSq (3 / 4) (1 / 4) 2 c :=
      hσ2_eq ▸ mul_nonneg (by linarith) (by linarith)
    have hσ2_ub : binaryDiffCoeffSq (3 / 4) (1 / 4) 2 c ≤ 2 * t := by
      rw [hσ2_eq]; linarith [mul_le_mul (by linarith : t - binaryDrift (3 / 4) (1 / 4) 2 c ≤ t)
        (by linarith : 2 - t + binaryDrift (3 / 4) (1 / 4) 2 c ≤ 2) (by linarith) ht_nn]
    have hnoise_abs : |step| ≤ (1 / 64 : ℝ) * t := by
      rw [show step = (binaryDiffCoeffSq (3 / 4) (1 / 4) 2 c / 128) *
        (if ω m then (1 : ℝ) else -1) from
          witness_step_eq ⟨ih.1, by linarith [ih.2]⟩ (ω m),
        abs_mul, abs_div, show |(128 : ℝ)| = 128 by norm_num, abs_of_nonneg hσ2_nn]
      have heps : |if ω m then (1 : ℝ) else -1| ≤ 1 := by split_ifs <;> norm_num
      linarith [mul_le_mul (div_le_div_of_nonneg_right hσ2_ub (by norm_num : (0 : ℝ) ≤ 128))
        heps (abs_nonneg _) (div_nonneg (mul_nonneg (by norm_num) ht_nn) (by norm_num))]
    have hnoise_b := abs_le.mp hnoise_abs
    have hstep_le := saStepSize_le (by norm_num : (0 : ℝ) ≤ 1 / 2) m
    have hstep_nn := saStepSize_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m; constructor
    · have htot_lb : -((25 / 64 : ℝ) * t) ≤ -binaryDrift (3 / 4) (1 / 4) 2 c + step :=
        (by linarith [hnoise_b.1])
      have hmul_lb : -((25 / 128 : ℝ) * t) ≤
          saStepSize (1 / 2) m * (-binaryDrift (3 / 4) (1 / 4) 2 c + step) := (by nlinarith)
      linarith
    · linarith [ih.2, mul_nonpos_of_nonneg_of_nonpos hstep_nn
        (by linarith [hnoise_b.2] : -binaryDrift (3 / 4) (1 / 4) 2 c + step ≤ 0)]

private lemma comap_coord_le_restrict_bool {Ω : Type*} (W : ℕ → Ω → Bool) (s : Set ℕ) {j : ℕ}
    (hj : j ∈ s) : MeasurableSpace.comap (W j) inferInstance ≤
      MeasurableSpace.comap (fun (ω : Ω) (i : s) ↦ W i ω) MeasurableSpace.pi := by
  have hcomp : W j = (fun f : s → Bool ↦ f ⟨j, hj⟩) ∘ (fun (ω : Ω) (i : s) ↦ W i ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

private lemma witness_martingale_properties (πPlus πMinus V a : ℝ) (N : ℕ) (hN : 1 ≤ N) (c₀ : ℝ)
    (hinv : ∀ ω k, witnessState πPlus πMinus V a N c₀ ω k ∈ Set.Icc (-1 : ℝ) 1)
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hπ_lt : πMinus < πPlus) :
    let Ω := ℕ → Bool; let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let μ : Measure Ω :=
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p)
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      { seq := fun k ↦ ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
        mono' := fun _ _ hkm ↦ biSup_mono fun _ (hj : _ < _) ↦ lt_of_lt_of_le hj hkm
        le' := fun _ ↦ iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le }
    let Δμ : ℕ → Ω → ℝ := fun k ω ↦ witnessNoise πPlus πMinus V a N c₀ ω k
    MeasureTheory.IsMartingaleDifference Δμ ℱ μ ∧ (∀ k, MemLp (Δμ k) 2 μ) ∧
      ∀ k, μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
        (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ) := by
  intro Ω p μ ℱ Δμ; have : IsProbabilityMeasure μ := inferInstance
  let ε : ℕ → Ω → ℝ := fun j ω ↦ if ω j then 1 else -1
  let σ : ℝ → ℝ := binaryDiffCoeff πPlus πMinus V
  have hσ : Continuous σ := continuous_binaryDiffCoeff
  have hε_meas : ∀ j, Measurable[ℱ (j + 1)] (ε j) := fun j ↦
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_iff_comap_le.mpr (le_biSup
        (fun i ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω i) inferInstance) (Nat.lt_succ_self j)))
  have hstate_meas : ∀ k, StronglyMeasurable[ℱ k]
      (fun ω ↦ witnessState πPlus πMinus V a N c₀ ω k) := fun k ↦ by
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ m ih =>
      have hm := ih.mono (ℱ.mono (Nat.le_succ m))
      have hd := ((hσ.comp_stronglyMeasurable hm).mul_const (Real.sqrt (N : ℝ))⁻¹).mul
        (hε_meas m).stronglyMeasurable
      exact hm.add ((((continuous_binaryDrift (πPlus := πPlus) (πMinus := πMinus)
        (V := V)).comp_stronglyMeasurable hm).neg.add
        ((hσ.comp_stronglyMeasurable hm).mul hd)).const_mul (saStepSize a m))
  have hΔμ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δμ k) := fun k ↦
    ((hσ.comp_stronglyMeasurable ((hstate_meas k).mono (ℱ.mono (Nat.le_succ k)))).mul_const
      (Real.sqrt (N : ℝ))⁻¹).mul (hε_meas k).stronglyMeasurable
  have hΔμ_L2 : ∀ k, MemLp (Δμ k) 2 μ := fun k ↦ MemLp.of_bound
    ((hΔμ_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; change |σ (witnessState πPlus πMinus V a N c₀ ω k) /
        Real.sqrt (N : ℝ) * (if ω k then (1 : ℝ) else -1)| ≤ 1
      rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hN1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
      have heps : |if ω k then (1 : ℝ) else -1| ≤ 1 := by split_ifs <;> norm_num
      simpa only [mul_one] using mul_le_mul (div_le_one_of_le₀ ((abs_binaryDiffCoeff_le_one
        πPlus πMinus V (witnessState πPlus πMinus V a N c₀ ω k)).trans hN1) (Real.sqrt_nonneg _))
        heps (abs_nonneg _) zero_le_one)
  have hpi_indep := iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : Bool → Bool))
    (P := fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p) (fun _ ↦ measurable_id)
  have hε_indep : ∀ k, Indep (MeasurableSpace.comap (ε k) inferInstance) (ℱ k) μ := fun k ↦ by
    have hind := hpi_indep.indepFun_set {k} (Set.Iio k)
      (Set.disjoint_singleton_left.mpr (lt_irrefl k))
      (fun i ↦ measurable_id.comp (measurable_pi_apply i))
    rw [IndepFun_iff_Indep] at hind
    have hle1 : MeasurableSpace.comap (ε k) inferInstance ≤
        MeasurableSpace.comap (fun (ω : Ω) (i : ({k} : Set ℕ)) ↦ ω i.1) MeasurableSpace.pi := by
      rw [show ε k = (fun f : ({k} : Set ℕ) → Bool ↦ if f ⟨k, rfl⟩ then (1 : ℝ) else -1) ∘
        (fun (ω : Ω) (i : ({k} : Set ℕ)) ↦ ω i.1) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
    exact indep_of_indep_of_le hind hle1 (iSup₂_le fun j hj ↦
      comap_coord_le_restrict_bool (fun (i : ℕ) (ω : Ω) ↦ ω i) (Set.Iio k) hj)
  have hε_ce : ∀ k, μ[ε k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    let fε : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else -1
    have hmean : ∫ ω, ε k ω ∂μ = 0 := by
      have hint := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω k) (f := fε)
        (measurable_pi_apply k).aemeasurable (measurable_of_countable _).aestronglyMeasurable
      rw [Measure.infinitePi_map_eval
        (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p) k,
        ProbabilityTheory.integral_bernoulliMeasure] at hint
      norm_num [p, fε] at hint; exact hint.symm
    exact (condExp_indep_eq ((measurable_of_countable fε).comp
      (measurable_pi_apply k)).comap_le (ℱ.le k)
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable (hε_indep k)).trans
      (ae_of_all _ fun _ ↦ hmean)
  have hΔμ_md : MeasureTheory.IsMartingaleDifference Δμ ℱ μ := by
    rw [MeasureTheory.isMartingaleDifference_iff]
    refine ⟨hΔμ_meas, fun k ↦ (hΔμ_L2 k).integrable one_le_two, fun k ↦ ?_⟩
    have hW_meas : StronglyMeasurable[ℱ k]
        (fun ω ↦ σ (witnessState πPlus πMinus V a N c₀ ω k) / Real.sqrt (N : ℝ)) :=
      (hσ.comp_stronglyMeasurable (hstate_meas k)).mul_const _
    have hε_int : Integrable (ε k) μ := Integrable.of_bound
      ((hε_meas k).mono (ℱ.le (k + 1)) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp [ε]; split_ifs <;> norm_num)
    filter_upwards [condExp_fun_mul_of_stronglyMeasurable_left hW_meas
        ((hΔμ_L2 k).integrable one_le_two) hε_int, hε_ce k] with ω hm hz
    simp only [Pi.zero_apply] at hz ⊢
    change μ[fun ω ↦ (σ (witnessState πPlus πMinus V a N c₀ ω k) / Real.sqrt (N : ℝ)) *
        if ω k = true then 1 else -1 | ℱ k] ω = 0; rw [hm, hz, mul_zero]
  refine ⟨hΔμ_md, hΔμ_L2, fun k ↦ ?_⟩
  have hsq_pt : (fun ω ↦ Δμ k ω ^ 2) = fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ) := by
    ext ω; rw [← witnessState_eq_dmdIter πPlus πMinus V a N c₀ ω k]
    have hσ_nn := binaryDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt (hinv ω k)
    have heps_sq : (if ω k then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    change (σ (witnessState πPlus πMinus V a N c₀ ω k) /
      Real.sqrt (N : ℝ) * (if ω k then (1 : ℝ) else -1)) ^ 2 = _
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg N), heps_sq, mul_one]
    exact congrArg (· / (N : ℝ)) (Real.sq_sqrt hσ_nn)
  rw [hsq_pt]
  have hrhs_meas : StronglyMeasurable[ℱ k] (fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) := by
    rw [show (fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
        (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) = fun ω ↦
        binaryDiffCoeffSq πPlus πMinus V (witnessState πPlus πMinus V a N c₀ ω k) / (N : ℝ)
      from funext fun ω ↦ by rw [← witnessState_eq_dmdIter πPlus πMinus V a N c₀ ω k]]
    exact ((continuous_binaryDiffCoeffSq (πPlus := πPlus) (πMinus := πMinus)
      (V := V)).comp_stronglyMeasurable (hstate_meas k)).mul_const _
  exact (condExp_of_stronglyMeasurable (ℱ.le k) hrhs_meas ((integrable_sq_of_memLp
    (hΔμ_L2 k)).congr (ae_of_all _ fun ω ↦ congrFun hsq_pt ω))).eventuallyEq

/-- **Non-vacuity witness for Theorem 3.2**: on `Ω = ℕ → Bool` with parameters `π₊ = 3/4`,
`π₋ = 1/4`, `V = 2`, `a = 1/2`, `N = 16384`, explicit adapted martingale-difference processes
realize both Part I (`cStar = 1/2` on `[-3/8, 7/8]`) and Part II (`cStar = -1` on
`[-1, -5/8]`), for both projected and unprojected DMD trajectories. -/
theorem exists_thm3_2_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (πPlus πMinus V a : ℝ) (N : ℕ) (Δμ₁ Δμ₂ : ℕ → Ω → ℝ),
      πPlus + πMinus = 1 ∧ 0 < πMinus ∧ πMinus < πPlus ∧ 0 < V ∧ V ≤ 4 ∧ 0 < a ∧ 1 ≤ N ∧
      MeasureTheory.IsMartingaleDifference Δμ₁ ℱ μ ∧ (∀ k, MemLp (Δμ₁ k) 2 μ) ∧
      (∀ k, μ[fun ω ↦ Δμ₁ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
        (dmdIter πPlus πMinus V a (fun j ↦ Δμ₁ j ω) 0 k) / (N : ℝ)) ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun k ↦ projDmdIter πPlus πMinus V a (-3 / 8) (7 / 8) (fun j ↦ Δμ₁ j ω) 0 k)
        atTop (𝓝 (πPlus - πMinus))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ dmdIter πPlus πMinus V a (fun j ↦ Δμ₁ j ω) 0 k)
        atTop (𝓝 (πPlus - πMinus))) ∧
      MeasureTheory.IsMartingaleDifference Δμ₂ ℱ μ ∧ (∀ k, MemLp (Δμ₂ k) 2 μ) ∧
      (∀ k, μ[fun ω ↦ Δμ₂ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
        (dmdIter πPlus πMinus V a (fun j ↦ Δμ₂ j ω) (-3 / 4) k) / (N : ℝ)) ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun k ↦ projDmdIter πPlus πMinus V a (-1) (-5 / 8) (fun j ↦ Δμ₂ j ω) (-3 / 4) k)
        atTop (𝓝 (-1))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ dmdIter πPlus πMinus V a (fun j ↦ Δμ₂ j ω) (-3 / 4) k)
        atTop (𝓝 (-1))) := by
  let Ω := ℕ → Bool; let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let μ : Measure Ω :=
    Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun k ↦ ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance
      mono' := fun _ _ hkm ↦ biSup_mono fun _ (hj : _ < _) ↦ lt_of_lt_of_le hj hkm
      le' := fun _ ↦ iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le }
  let πPlus : ℝ := 3 / 4; let πMinus : ℝ := 1 / 4; let V : ℝ := 2; let a : ℝ := 1 / 2
  let N : ℕ := 16384; let Δμ₁ : ℕ → Ω → ℝ := fun k ω ↦ witnessNoise πPlus πMinus V a N 0 ω k
  let Δμ₂ : ℕ → Ω → ℝ := fun k ω ↦ witnessNoise πPlus πMinus V a N (-3 / 4) ω k
  have hπ : πPlus + πMinus = 1 := (by norm_num); have hπMinus : 0 < πMinus := (by norm_num)
  have hπ_lt : πMinus < πPlus := (by norm_num); have hV0 : 0 < V := (by norm_num)
  have hV4 : V ≤ 4 := (by norm_num); have ha : 0 < a := (by norm_num)
  have hN : 1 ≤ N := (by norm_num)
  obtain ⟨hmd₁, hL2₁, hsq₁⟩ := witness_martingale_properties πPlus πMinus V a N hN 0
    (fun ω k ↦ ⟨by linarith [(witness_attractive_invariant ω k).1],
      by linarith [(witness_attractive_invariant ω k).2]⟩) hπ hV0 hV4 hπMinus hπ_lt
  obtain ⟨hmd₂, hL2₂, hsq₂⟩ := witness_martingale_properties πPlus πMinus V a N hN (-3 / 4)
    (fun ω k ↦ ⟨(witness_repulsive_invariant ω k).1,
      by linarith [(witness_repulsive_invariant ω k).2]⟩) hπ hV0 hV4 hπMinus hπ_lt
  have hsub₁ : Set.Icc (-3 / 8 : ℝ) (7 / 8) ⊆ Set.Ioo (-(πPlus - πMinus)) 1 :=
    fun c hc ↦ ⟨by dsimp [πPlus, πMinus]; linarith [hc.1], by linarith [hc.2]⟩
  have hsub₂ : Set.Icc (-1 : ℝ) (-5 / 8) ⊆ Set.Ico (-1) (-(πPlus - πMinus)) :=
    fun c hc ↦ ⟨hc.1, by dsimp [πPlus, πMinus]; linarith [hc.2]⟩
  have hae₁ := thm3_2_attractive_event hπ hπMinus hV0 ha hN hsub₁
    ⟨by norm_num, by norm_num⟩ 0 hmd₁ hL2₁ hsq₁
  have hae₂ := thm3_2_repulsive_event hπ hπ_lt hV0 ha hN hsub₂
    ⟨by norm_num, by norm_num⟩ (-3 / 4) hmd₂ hL2₂ hsq₂
  have hinv_dmd₁ : ∀ ω k,
      dmdIter πPlus πMinus V a (fun j ↦ Δμ₁ j ω) 0 k ∈ Set.Icc (-3 / 8 : ℝ) (7 / 8) :=
    fun ω k ↦ (witnessState_eq_dmdIter πPlus πMinus V a N 0 ω k) ▸ witness_attractive_invariant ω k
  have hinv_dmd₂ : ∀ ω k,
      dmdIter πPlus πMinus V a (fun j ↦ Δμ₂ j ω) (-3 / 4) k ∈ Set.Icc (-1 : ℝ) (-5 / 8) :=
    fun ω k ↦ (witnessState_eq_dmdIter πPlus πMinus V a N (-3 / 4) ω k) ▸
      witness_repulsive_invariant ω k
  have hlim₁ := hae₁.mono fun ω hω ↦ hω (hinv_dmd₁ ω)
  have hlim_proj₁ := hlim₁.mono fun ω hω ↦
    hω.congr fun k ↦ (projDmdIter_eq_dmdIter_of_forall_mem (hinv_dmd₁ ω) k).symm
  have hlim₂ := hae₂.mono fun ω hω ↦ hω (hinv_dmd₂ ω)
  have hlim_proj₂ := hlim₂.mono fun ω hω ↦
    hω.congr fun k ↦ (projDmdIter_eq_dmdIter_of_forall_mem (hinv_dmd₂ ω) k).symm
  exact ⟨Ω, inferInstance, μ, inferInstance, ℱ, πPlus, πMinus, V, a, N, Δμ₁, Δμ₂,
    hπ, hπMinus, hπ_lt, hV0, hV4, ha, hN, hmd₁, hL2₁, hsq₁, hlim_proj₁, hlim₁,
    hmd₂, hL2₂, hsq₂, hlim_proj₂, hlim₂⟩

end ZoneClassification

end Papers.arxiv_2008_03571
