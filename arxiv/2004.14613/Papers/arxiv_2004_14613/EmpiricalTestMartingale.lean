/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_14613.LimitingEquationReduction
public import Papers.arxiv_2004_14613.ProcessConvergence

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Empirical Test-Function Martingale, Logarithmic Lyapunov Sublevel, and Limiting Equation Bridge

Develops bounded-test-function $L^2$-martingale estimates, logarithmic Lyapunov Prokhorov
compactness, and the weak-form limiting integro-differential equation bridge for high-temperature
β-Laguerre empirical measure flows under standard Lean axioms (`arXiv:2004.14613`, Equation (4),
Equation (11), and Theorem 3.6).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2004_14613

/-! ### Section 1: Bounded-Test-Function Empirical Martingale and Residual Convergence -/

private lemma measure_ge_le_ofReal_div {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {Z : X → ℝ} (hZ_int : Integrable Z μ) (hZ_nn : (0 : X → ℝ) ≤ᵐ[μ] Z) {r : ℝ} (hr : 0 < r) :
    μ {x | r ≤ Z x} ≤ ENNReal.ofReal ((∫ x, Z x ∂μ) / r) := by
  have hle := mul_le_mul' (le_refl (ENNReal.ofReal r)⁻¹)
    (mul_meas_ge_le_lintegral₀ (μ := μ) hZ_int.aemeasurable.ennreal_ofReal (ENNReal.ofReal r))
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    one_mul, ← ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nn, ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_eq_div] at hle
  exact (measure_mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx).trans hle
private lemma setIntegral_nnvolume_le {s : Set ℝ≥0} (hs : MeasurableSet s) (hfin : nnvolume s ≠ ⊤)
    {g : ℝ≥0 → ℝ} {C : ℝ} (hC : 0 ≤ C) (hle : ∀ u ∈ s, g u ≤ C) :
    ∫ u in s, g u ∂nnvolume ≤ nnvolume.real s * C := by
  by_cases hint : IntegrableOn g s nnvolume
  · exact (setIntegral_mono_on hint (integrableOn_const hfin) hs hle).trans_eq (setIntegral_const C)
  · rw [integral_undef hint]; positivity
private lemma integral_nnvolume_Iic_eq_intervalIntegral' (t : ℝ≥0) {f : ℝ≥0 → ℝ} {g : ℝ → ℝ}
    (hfg : ∀ s : ℝ≥0, g (s : ℝ) = f s) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), g s := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← Set.inter_eq_left.mpr (show Icc (0 : ℝ) t ⊆ Ici 0 from fun _ hx ↦ hx.1),
    ← Measure.restrict_restrict measurableSet_Icc, ← map_coe_nnvolume,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map,
    show (((↑) : ℝ≥0 → ℝ) ⁻¹' Icc (0 : ℝ) t) = Iic t by ext s; simp]; simp_rw [hfg]

/-- Empirical stochastic integrand `(N : ℝ)⁻¹ * √(2 Λ_i) * f'(Λ_i)` for a test function `f`. -/
def empiricalTestIntegrand (N : ℕ) {Ω : Type*} (f : ℝ → ℝ) (Λ : Fin N → ℝ≥0 → Ω → ℝ) (i : Fin N)
    (s : ℝ≥0) (ω : Ω) : ℝ := (N : ℝ)⁻¹ * Real.sqrt (2 * Λ i s ω) * deriv f (Λ i s ω)
theorem empiricalTestIntegrand_def (N : ℕ) {Ω : Type*} (f : ℝ → ℝ) (Λ : Fin N → ℝ≥0 → Ω → ℝ) :
    empiricalTestIntegrand N f Λ =
      fun i s ω ↦ (N : ℝ)⁻¹ * Real.sqrt (2 * Λ i s ω) * deriv f (Λ i s ω) := by rfl
@[simp, grind =] theorem empiricalTestIntegrand_apply (N : ℕ) {Ω : Type*} (f : ℝ → ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) (i : Fin N) (s : ℝ≥0) (ω : Ω) : empiricalTestIntegrand N f Λ i s ω =
      (N : ℝ)⁻¹ * Real.sqrt (2 * Λ i s ω) * deriv f (Λ i s ω) := by rfl
private lemma sq_sqrt_two_mul_deriv_le {f : ℝ → ℝ} {C₁ Cx₁ : ℝ}
    (hf₁ : ∀ x, 0 ≤ x → |deriv f x| ≤ C₁) (hfx₁ : ∀ x, 0 ≤ x → |x * deriv f x| ≤ Cx₁) (x : ℝ)
    (hx : 0 ≤ x) : (Real.sqrt (2 * x) * deriv f x) ^ 2 ≤ 2 * C₁ * Cx₁ := by
  have hCx₁ : 0 ≤ Cx₁ := (abs_nonneg _).trans (hfx₁ 0 le_rfl)
  have h1 : (Real.sqrt (2 * x) * deriv f x) ^ 2 = 2 * ((x * deriv f x) * deriv f x) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hx)]; ring
  linarith [(le_abs_self ((x * deriv f x) * deriv f x)).trans
    ((abs_mul _ _).le.trans (mul_le_mul (hfx₁ x hx) (hf₁ x hx) (abs_nonneg _) hCx₁))]
private lemma integrand_sq_le_of_sq_le {N : ℕ} {Ω : Type*} {f : ℝ → ℝ} {K : ℝ}
    (hsq : ∀ x, 0 ≤ x → (Real.sqrt (2 * x) * deriv f x) ^ 2 ≤ K) {Λ : Fin N → ℝ≥0 → Ω → ℝ}
    (i : Fin N) {s : ℝ≥0} {ω : Ω} (hω : (fun j ↦ Λ j s ω) ∈ weylChamberB N) :
    (empiricalTestIntegrand N f Λ i s ω) ^ 2 ≤ K / (N : ℝ) ^ 2 := by
  rw [show (empiricalTestIntegrand N f Λ i s ω) ^ 2 = ((N : ℝ)⁻¹) ^ 2 *
      (Real.sqrt (2 * Λ i s ω) * deriv f (Λ i s ω)) ^ 2 by rw [empiricalTestIntegrand_apply]; ring,
    show K / (N : ℝ) ^ 2 = ((N : ℝ)⁻¹) ^ 2 * K by rw [inv_pow, div_eq_mul_inv, mul_comm]]
  exact mul_le_mul_of_nonneg_left (hsq _ (hω.1 i)) (sq_nonneg _)

/-- Uniform square bound on `empiricalTestIntegrand` on `weylChamberB N`. -/
theorem empiricalTestIntegrand_sq_le {N : ℕ} {Ω : Type*} {f : ℝ → ℝ} {C₁ Cx₁ : ℝ}
    (hf₁ : ∀ x, 0 ≤ x → |deriv f x| ≤ C₁) (hfx₁ : ∀ x, 0 ≤ x → |x * deriv f x| ≤ Cx₁)
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (i : Fin N) {s : ℝ≥0} {ω : Ω}
    (hω : (fun j ↦ Λ j s ω) ∈ weylChamberB N) :
    (empiricalTestIntegrand N f Λ i s ω) ^ 2 ≤ 2 * C₁ * Cx₁ / (N : ℝ) ^ 2 :=
  integrand_sq_le_of_sq_le (sq_sqrt_two_mul_deriv_le hf₁ hfx₁) i hω

section SingleProcess
variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Empirical $L^2$-martingale `∑_i ∫₀^t (1 / N) √(2 Λ_i) f'(Λ_i) dB_i` associated to `f`. -/
def empiricalTestMartingale (hB : IsFilteredIndepPreBrownian ℱ B P) (f : ℝ → ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := indepMultiIto hB (empiricalTestIntegrand N f Λ)
theorem empiricalTestMartingale_def (hB : IsFilteredIndepPreBrownian ℱ B P) (f : ℝ → ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) :
    empiricalTestMartingale hB f Λ = indepMultiIto hB (empiricalTestIntegrand N f Λ) := by rfl
@[simp, grind =] theorem empiricalTestMartingale_apply (hB : IsFilteredIndepPreBrownian ℱ B P)
    (f : ℝ → ℝ) (Λ : Fin N → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : empiricalTestMartingale hB f Λ t ω =
      indepMultiIto hB (empiricalTestIntegrand N f Λ) t ω := by rfl
private lemma brownianIntegrable_empiricalTestIntegrand_of_sq_le
    {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ}
    (hΛ : IsBetaLaguerreProcess hB α β Λ) {f : ℝ → ℝ} (hdf_cont : Continuous (deriv f)) {K : ℝ}
    (hsq : ∀ x, 0 ≤ x → (Real.sqrt (2 * x) * deriv f x) ^ 2 ≤ K) (i : Fin N) :
    BrownianIntegrable ℱ P (empiricalTestIntegrand N f Λ i) := by
  have := hB.isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ (empiricalTestIntegrand N f Λ i) := by
    rw [empiricalTestIntegrand_def]; let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((Real.continuous_sqrt.stronglyMeasurable.comp_measurable
      ((hΛ.isStronglyPredictable i).const_mul 2).measurable).const_mul (N : ℝ)⁻¹).mul
        (hdf_cont.stronglyMeasurable.comp_measurable (hΛ.isStronglyPredictable i).measurable)
  refine ⟨hpred, fun T ↦ ?_⟩; rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hnull : ((nnvolume.restrict (Ioc 0 T)).prod P)
      (Set.univ ×ˢ {ω | ¬ ∀ s : ℝ≥0, (fun j ↦ Λ j s ω) ∈ weylChamberB N}) = 0 := by
    rw [Measure.prod_prod, ae_iff.mp hΛ.ae_weylChamberB, mul_zero]
  refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (Real.sqrt (K / (N : ℝ) ^ 2))
    (Filter.mem_of_superset (compl_mem_ae_iff.mpr hnull) fun p hp ↦ ?_)
  change ‖empiricalTestIntegrand N f Λ i p.1 p.2‖ ≤ _; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (integrand_sq_le_of_sq_le hsq i ((not_not.mp fun hneg ↦ hp ⟨trivial, hneg⟩) p.1))

/-- Unconditional `BrownianIntegrable` membership for `f ∈ IsBoundedC2LinearWeighted`. -/
theorem brownianIntegrable_empiricalTestIntegrand {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) (i : Fin N) :
    BrownianIntegrable ℱ P (empiricalTestIntegrand N f Λ i) := by
  rcases hf with ⟨hcd, -, ⟨C₁, hC₁⟩, -, ⟨Cx₁, hCx₁⟩, -⟩
  exact brownianIntegrable_empiricalTestIntegrand_of_sq_le hΛ (hcd.continuous_deriv (by norm_num))
    (sq_sqrt_two_mul_deriv_le (fun x _ ↦ hC₁ x) (fun x _ ↦ hCx₁ x)) i

private lemma memLp_and_integral_sq_sSup_empiricalTestMartingale_le_of_sq_le
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) {f : ℝ → ℝ}
    (hdf_cont : Continuous (deriv f)) {K : ℝ}
    (hsq : ∀ x, 0 ≤ x → (Real.sqrt (2 * x) * deriv f x) ^ 2 ≤ K) {T : ℝ} (hT : 0 ≤ T) :
    MemLp (fun ω ↦ sSup ((fun u : ℝ≥0 ↦ |empiricalTestMartingale hB f Λ u ω|) ''
      Set.Icc 0 ⟨T, hT⟩)) 2 P ∧ ∫ ω, (sSup ((fun u : ℝ≥0 ↦ |empiricalTestMartingale hB f Λ u ω|) ''
      Set.Icc 0 ⟨T, hT⟩)) ^ 2 ∂P ≤ 4 * K * T / (N : ℝ) := by
  have := hB.isProbabilityMeasure; have hK : 0 ≤ K := (sq_nonneg _).trans (hsq 0 le_rfl)
  let T₀ : ℝ≥0 := ⟨T, hT⟩
  have hbi := brownianIntegrable_empiricalTestIntegrand_of_sq_le hΛ hdf_cont hsq
  have hm := hB.martingale_indepMultiIto hc hbi; have hmc := hB.ae_continuous_indepMultiIto hc hbi
  have hmT := hB.memLp_indepMultiIto hc hbi T₀
  have hqv_le : multiItoQuadVar (empiricalTestIntegrand N f Λ) T₀ ≤ᵐ[P]
      fun _ ↦ K * T / (N : ℝ) := by
    filter_upwards [hΛ.ae_weylChamberB] with ω hWω; rw [multiItoQuadVar_apply]
    refine (Finset.sum_le_sum (g := fun _ ↦ (K / (N : ℝ) ^ 2) * T) fun i _ ↦ ?_).trans_eq ?_
    · rw [itoQuadVar_apply]; exact (setIntegral_nnvolume_le measurableSet_Ioc
        (by rw [nnvolume_Ioc, tsub_zero]; exact ENNReal.coe_ne_top) (by positivity) fun s _ ↦
          integrand_sq_le_of_sq_le hsq i (hWω s)).trans_eq
        (by rw [Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm]; rfl)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases eq_or_ne N 0 with rfl | hN0; · simp
      have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0; field_simp [hN0']
  have hMT_le :
      ∫ ω, (indepMultiIto hB (empiricalTestIntegrand N f Λ) T₀ ω) ^ 2 ∂P ≤ K * T / (N : ℝ) := by
    rw [hB.integral_sq_indepMultiIto hc hbi T₀]
    exact (integral_mono_ae (hB.integrable_multiItoQuadVar hc hbi T₀) (integrable_const _)
      hqv_le).trans_eq (by simp [integral_const, probReal_univ])
  rw [empiricalTestMartingale_def]
  exact ⟨hm.memLp_sSup_abs_Icc hmc T₀ hmT, (hm.integral_sq_sSup_abs_Icc_le hmc T₀ hmT).trans
    (by linarith [mul_le_mul_of_nonneg_left hMT_le (by norm_num : (0 : ℝ) ≤ 4),
      show 4 * (K * T / (N : ℝ)) = 4 * K * T / (N : ℝ) by ring])⟩

/-- Doob's $L^2$ maximal inequality for `empiricalTestMartingale` on `[0, T]`. -/
theorem integral_sq_sSup_empiricalTestMartingale_le (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ}
    (hΛ : IsBetaLaguerreProcess hB α β Λ) {f : ℝ → ℝ} (hf : IsBoundedC2LinearWeighted f)
    {C₁ Cx₁ : ℝ} (hf₁ : ∀ x, 0 ≤ x → |deriv f x| ≤ C₁) (hfx₁ : ∀ x, 0 ≤ x → |x * deriv f x| ≤ Cx₁)
    {T : ℝ} (hT : 0 ≤ T) : ∫ ω, (sSup ((fun u : ℝ≥0 ↦ |empiricalTestMartingale hB f Λ u ω|) ''
      Set.Icc 0 ⟨T, hT⟩)) ^ 2 ∂P ≤ 8 * C₁ * Cx₁ * T / (N : ℝ) :=
  (memLp_and_integral_sq_sSup_empiricalTestMartingale_le_of_sq_le hB hc hΛ
    (hf.1.continuous_deriv (by norm_num)) (sq_sqrt_two_mul_deriv_le hf₁ hfx₁) hT).2.trans_eq
    (by ring)
end SingleProcess

private def empDrift (N : ℕ) (α cn : ℝ) (f : ℝ → ℝ) (ν : ProbabilityMeasure ℝ) : ℝ :=
  limitingEqOperator α cn ν f -
    (cn / (N : ℝ)) * ∫ x, (x * deriv (deriv f) x + deriv f x) ∂(ν : Measure ℝ)

private lemma empDrift_props (α : ℝ) {f : ℝ → ℝ} (hf : IsBoundedC2LinearWeighted f) :
    (∀ (N : ℕ) (cn : ℝ), Continuous (empDrift N α cn f)) ∧ ∃ M₀ Mker : ℝ, 0 ≤ M₀ ∧ 0 ≤ Mker ∧
      ∀ (N : ℕ) (cn c : ℝ) (ν : ProbabilityMeasure ℝ),
        |empDrift N α cn f ν| ≤ M₀ + (|cn| + |cn / (N : ℝ)|) * Mker ∧
        |empDrift N α cn f ν - limitingEqOperator α c ν f| ≤
          (|cn - c| + |cn| / (N : ℝ)) * Mker := by
  have hf_copy := hf; obtain ⟨_, M₀, hM₀, hb₀⟩ := continuous_and_bdd_limitingEqOperator α 0 hf
  obtain ⟨_, M₁, hM₁, hb₁⟩ := continuous_and_bdd_limitingEqOperator α 1 hf
  rcases hf with ⟨hcd, -, ⟨C₁, hC₁⟩, -, -, ⟨Cx₂, hCx₂⟩⟩
  have := (abs_nonneg _).trans (hC₁ 0); have := (abs_nonneg _).trans (hCx₂ 0)
  let gBCF : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ x * deriv (deriv f) x + deriv f x) ((continuous_id.mul
      (((hcd : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv le_rfl)).add
        (hcd.continuous_deriv (by norm_num))) (Cx₂ + C₁) fun x ↦ by
      rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add (hCx₂ x) (hC₁ x))
  let Mker : ℝ := max (M₁ + M₀) (Cx₂ + C₁)
  refine ⟨fun N cn ↦ (continuous_and_bdd_limitingEqOperator α cn hf_copy).1.sub
    (continuous_const.mul (ProbabilityMeasure.continuous_integral_boundedContinuousFunction gBCF)),
    M₀, Mker, hM₀, by positivity, fun N cn c ν ↦ ?_⟩
  let K₁ := limitingEqOperator α 1 ν f - limitingEqOperator α 0 ν f
  let D₁ := ∫ x, (x * deriv (deriv f) x + deriv f x) ∂(ν : Measure ℝ)
  have hbker : |K₁| ≤ Mker :=
    ((abs_sub _ _).trans (add_le_add (hb₁ ν) (hb₀ ν))).trans (le_max_left _ _)
  have hbdiag : |D₁| ≤ Mker := (abs_integral_le_integral_abs.trans
    ((integral_mono (gBCF.integrable (ν : Measure ℝ)).abs (integrable_const (Cx₂ + C₁)) fun x ↦
      (abs_add_le _ _).trans (add_le_add (hCx₂ x) (hC₁ x))).trans_eq
      (by simp [integral_const, probReal_univ]))).trans (le_max_right _ _)
  have h0 := hb₀ ν; refine ⟨?_, ?_⟩
  · rw [show empDrift N α cn f ν = limitingEqOperator α 0 ν f + cn * K₁ - (cn / (N : ℝ)) * D₁ by
      simp only [empDrift, K₁, D₁, limitingEqOperator_def]; ring]
    exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [abs_mul]))
      (by rw [abs_mul]))).trans
        ((by gcongr : _ ≤ (M₀ + |cn| * Mker) + |cn / (N : ℝ)| * Mker).trans_eq (by ring))
  · rw [show empDrift N α cn f ν - limitingEqOperator α c ν f = (cn - c) * K₁ - (cn / (N : ℝ)) * D₁
      by simp only [empDrift, K₁, D₁, limitingEqOperator_def]; ring]
    exact ((abs_sub _ _).trans (add_le_add (by rw [abs_mul])
      (by rw [abs_mul, abs_div, Nat.abs_cast]))).trans
        ((by gcongr : _ ≤ |cn - c| * Mker + (|cn| / (N : ℝ)) * Mker).trans_eq (by ring))

/-- **Almost-sure pathwise increment decomposition** of empirical test-function integrals on
`[0, T]` into `empiricalTestMartingale` and integrated drift. -/
theorem empirical_integral_sub_eq_martingale_add_drift {N : ℕ} [NeZero N] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T),
      let μ_emp := lpPathToCurve hT (empiricalMeasureLPPath T Λ ω); let cn := β * (N : ℝ) / 2
      (∫ x, f x ∂(μ_emp t : Measure ℝ)) - (∫ x, f x ∂(μ_emp s : Measure ℝ)) =
        (empiricalTestMartingale hB f Λ ⟨t, (mem_Icc.mp ht).1⟩ ω -
          empiricalTestMartingale hB f Λ ⟨s, (mem_Icc.mp hs).1⟩ ω) +
        ∫ u in s..t, (limitingEqOperator α cn (μ_emp u) f -
          (cn / (N : ℝ)) * ∫ x, (x * deriv (deriv f) x + deriv f x) ∂(μ_emp u : Measure ℝ)) := by
  have := hB.isProbabilityMeasure; let cn : ℝ := β * (N : ℝ) / 2
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hΛc : IsBetaLaguerreProcess hB α (2 * cn / (N : ℝ)) Λ :=
    (show 2 * cn / (N : ℝ) = β by dsimp only [cn]; field_simp [hN0]).symm ▸ hΛ
  have hbi := brownianIntegrable_empiricalTestIntegrand hΛ hf
  filter_upwards [betaLaguerre_ito_formula_empirical hB hc hΛc hf.1,
    hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hbi, ae_all_iff.mpr hΛ.ae_continuous]
    with ω hitoω hMω hcontω s t hs ht
  let μ_emp := lpPathToCurve hT (empiricalMeasureLPPath T Λ ω)
  let G (u : ℝ) := empDrift N α cn f (μ_emp u)
  change (∫ x, f x ∂(μ_emp t : Measure ℝ)) - (∫ x, f x ∂(μ_emp s : Measure ℝ)) =
    (empiricalTestMartingale hB f Λ ⟨t, (mem_Icc.mp ht).1⟩ ω -
      empiricalTestMartingale hB f Λ ⟨s, (mem_Icc.mp hs).1⟩ ω) + ∫ u in s..t, G u
  have hG_cont : Continuous G := ((empDrift_props α hf).1 N cn).comp (continuous_lpPathToCurve hT _)
  have hμ_mem {u : ℝ} (hu : u ∈ Icc 0 T) :
      μ_emp u = empiricalMeasureOfFintype (fun i ↦ Λ i (Real.toNNReal u) ω) := by
    dsimp only [μ_emp]
    rw [lpPathToCurve_apply_of_mem hT _ hu, empiricalMeasureLPPath_apply_of_continuous hcontω]
    exact congrArg empiricalMeasureOfFintype
      (funext fun i ↦ congrArg (Λ i · ω) (Subtype.ext (Real.coe_toNNReal u hu.1).symm))
  have h0_eq {u : ℝ} (hu : u ∈ Icc 0 T) :
      (∫ x, f x ∂(μ_emp u : Measure ℝ)) - (∫ x, f x ∂(μ_emp 0 : Measure ℝ)) =
        empiricalTestMartingale hB f Λ ⟨u, (mem_Icc.mp hu).1⟩ ω + ∫ v in (0 : ℝ)..u, G v := by
    have hu_nn : Real.toNNReal u = ⟨u, (mem_Icc.mp hu).1⟩ := Subtype.ext (Real.coe_toNNReal u hu.1)
    rw [hμ_mem hu, hμ_mem ⟨le_rfl, hT⟩, Real.toNNReal_zero, hitoω (Real.toNNReal u),
      ← empiricalTestIntegrand_def, hMω (Real.toNNReal u), ← empiricalTestMartingale_apply, hu_nn]
    congr 1; let F_nn (v : ℝ≥0) := empDrift N α cn f (empiricalMeasureOfFintype (fun i ↦ Λ i v ω))
    change ∫ v in Iic ⟨u, (mem_Icc.mp hu).1⟩, F_nn v ∂nnvolume = ∫ v in (0 : ℝ)..u, G v
    rw [integral_nnvolume_Iic_eq_intervalIntegral' ⟨u, (mem_Icc.mp hu).1⟩
      (g := fun v ↦ F_nn (Real.toNNReal v)) (fun v ↦ by congr 1; exact Real.toNNReal_coe)]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    change v ∈ Set.uIcc 0 u at hv; rw [Set.uIcc_of_le (mem_Icc.mp hu).1] at hv
    dsimp only [F_nn, G]; rw [← hμ_mem ⟨hv.1, hv.2.trans (mem_Icc.mp hu).2⟩]
  linarith [h0_eq ht, h0_eq hs, intervalIntegral.integral_add_adjacent_intervals
    (hG_cont.intervalIntegrable (μ := volume) 0 s) (hG_cont.intervalIntegrable (μ := volume) s t)]

/-- **Uniform pathwise increment bound** on `[0, T]` for `f ∈ IsBoundedC2LinearWeighted`. -/
theorem exists_drift_bound_empirical_integral_sub (α Cβ : ℝ) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) : ∃ M_drift : ℝ, 0 ≤ M_drift ∧
      ∀ {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFilteredIndepPreBrownian ℱ B P),
        (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) → ∀ {β : ℝ}, β * (N : ℝ) / 2 ≤ Cβ →
        ∀ {Λ : Fin N → ℝ≥0 → Ω → ℝ}, IsBetaLaguerreProcess hB α β Λ → ∀ {T : ℝ} (hT : 0 ≤ T),
        ∀ᵐ ω ∂P, ∀ {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T),
          let μ_emp := lpPathToCurve hT (empiricalMeasureLPPath T Λ ω)
          |(∫ x, f x ∂(μ_emp t : Measure ℝ)) - (∫ x, f x ∂(μ_emp s : Measure ℝ))| ≤
            |empiricalTestMartingale hB f Λ ⟨t, (mem_Icc.mp ht).1⟩ ω -
              empiricalTestMartingale hB f Λ ⟨s, (mem_Icc.mp hs).1⟩ ω| + M_drift * |t - s| := by
  obtain ⟨_, M₀, Mker, hM₀, hMker, hbds⟩ := empDrift_props α hf
  let M_drift : ℝ := M₀ + 2 * max Cβ 0 * Mker
  refine ⟨M_drift, by positivity, fun {N} _ {Ω} {mΩ} {ℱ} {B} {P} hB hc {β} hβ_le {Λ} hΛ {T} hT ↦ ?_⟩
  let cn : ℝ := β * (N : ℝ) / 2
  have hcn_nn : 0 ≤ cn := div_nonneg (mul_nonneg hΛ.beta_nonneg (Nat.cast_nonneg _)) zero_le_two
  have hcn_le : |cn| ≤ max Cβ 0 := (abs_of_nonneg hcn_nn).trans_le (hβ_le.trans (le_max_left _ _))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcnN_le : |cn / (N : ℝ)| ≤ max Cβ 0 :=
    (abs_of_nonneg (div_nonneg hcn_nn (Nat.cast_nonneg _))).trans_le
      ((div_le_self hcn_nn hN1).trans (hβ_le.trans (le_max_left _ _)))
  filter_upwards [empirical_integral_sub_eq_martingale_add_drift hB hc hΛ hf hT]
    with ω hdec s t hs ht
  dsimp only; rw [hdec hs ht]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := M_drift)
    (f := fun u ↦ empDrift N α cn f (lpPathToCurve hT (empiricalMeasureLPPath T Λ ω) u))
    fun u _ ↦ by
      rw [Real.norm_eq_abs]; exact (hbds N cn 0 _).1.trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add hcn_le hcnN_le) hMker)).trans_eq
          (by dsimp only [M_drift]; ring))
  rwa [Real.norm_eq_abs] at h1

/-! ### Section 2: Logarithmic Lyapunov Estimate and Compact Prokhorov Sublevel Set -/

/-- Smooth `C²(ℝ)` extension of `x ↦ Real.log (1 + x)` from `[0, ∞)` to all of `ℝ`. -/
def smoothLogOneAdd (x : ℝ) : ℝ := Real.log (1 + x * Real.smoothTransition (2 * x + 1))
theorem smoothLogOneAdd_def :
    smoothLogOneAdd = fun x ↦ Real.log (1 + x * Real.smoothTransition (2 * x + 1)) := by rfl
@[simp, grind =] theorem smoothLogOneAdd_apply (x : ℝ) :
    smoothLogOneAdd x = Real.log (1 + x * Real.smoothTransition (2 * x + 1)) := by rfl

/-- `1 + x * Real.smoothTransition (2 * x + 1)` is bounded below by `1 / 2` everywhere on `ℝ`. -/
theorem one_half_le_one_add_mul_smoothTransition (x : ℝ) :
    1 / 2 ≤ 1 + x * Real.smoothTransition (2 * x + 1) := by
  rcases le_or_gt x (-1 / 2) with hx1 | hx1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]; norm_num
  · rcases lt_or_ge x 0 with hx2 | hx2
    · nlinarith [Real.smoothTransition.le_one (2 * x + 1), Real.smoothTransition.nonneg (2 * x + 1)]
    · linarith [mul_nonneg hx2 (Real.smoothTransition.nonneg (2 * x + 1))]

/-- `smoothLogOneAdd` is `C²` on `ℝ`. -/
theorem contDiff_smoothLogOneAdd : ContDiff ℝ 2 smoothLogOneAdd := by
  rw [smoothLogOneAdd_def]; exact ContDiff.log (contDiff_const.add (contDiff_id.mul
    ((Real.smoothTransition.contDiff (n := 2)).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))))
    fun x ↦ by linarith [one_half_le_one_add_mul_smoothTransition x]

/-- For `x ≥ 0`, `smoothLogOneAdd x = Real.log (1 + x)`. -/
theorem smoothLogOneAdd_of_nonneg {x : ℝ} (hx : 0 ≤ x) : smoothLogOneAdd x = Real.log (1 + x) := by
  rw [smoothLogOneAdd_apply, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
private lemma eq_of_nonneg_of_pos {g h : ℝ → ℝ} (hg : Continuous g) (hh : ContinuousAt h 0)
    (heq : ∀ u, 0 < u → g u = h u) {x : ℝ} (hx : 0 ≤ x) : g x = h x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      ((hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).congr'
        (eventually_nhdsWithin_of_forall fun u hu ↦ (heq u (mem_Ioi.mp hu)).symm))
  · exact heq x hpos

/-- First derivative of `smoothLogOneAdd` on `[0, ∞)`. -/
theorem deriv_smoothLogOneAdd_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    deriv smoothLogOneAdd x = (1 + x)⁻¹ :=
  eq_of_nonneg_of_pos (h := fun u ↦ (1 + u)⁻¹)
    (contDiff_smoothLogOneAdd.continuous_deriv (by norm_num))
    (by fun_prop (disch := norm_num)) (fun u hu ↦ by
      have hev : smoothLogOneAdd =ᶠ[𝓝 u] fun v ↦ Real.log (1 + v) :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) fun _ hv ↦ smoothLogOneAdd_of_nonneg hv.le
      rw [hev.deriv_eq]
      exact (((hasDerivAt_id' u).const_add 1).log (by linarith)).deriv.trans (one_div _)) hx

/-- Second derivative of `smoothLogOneAdd` on `[0, ∞)`. -/
theorem deriv_deriv_smoothLogOneAdd_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    deriv (deriv smoothLogOneAdd) x = -((1 + x) ^ 2)⁻¹ :=
  eq_of_nonneg_of_pos (h := fun u ↦ -((1 + u) ^ 2)⁻¹)
    (((contDiff_smoothLogOneAdd : ContDiff ℝ ((1 : ℕ) + 1) _).deriv').continuous_deriv le_rfl)
    (by fun_prop (disch := norm_num)) (fun u hu ↦ by
      have hev : deriv smoothLogOneAdd =ᶠ[𝓝 u] fun v ↦ (1 + v)⁻¹ :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) fun _ hv ↦
          deriv_smoothLogOneAdd_of_nonneg hv.le
      rw [hev.deriv_eq]
      exact (((hasDerivAt_id' u).const_add 1).inv (by linarith)).deriv.trans (by ring)) hx
private lemma sq_sqrt_two_mul_deriv_smoothLogOneAdd_le_one (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (2 * x) * deriv smoothLogOneAdd x) ^ 2 ≤ 1 := by
  rw [deriv_smoothLogOneAdd_of_nonneg hx, mul_pow,
    Real.sq_sqrt (mul_nonneg zero_le_two hx), inv_pow]
  exact (mul_inv_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + x))).mpr
    (by nlinarith [sq_nonneg (1 - x)])

/-- Pointwise generator, divided-difference, diagonal, and quadratic-variation bounds on `[0, ∞)`
for `smoothLogOneAdd`. -/
theorem smoothLogOneAdd_nonneg_bounds (α : ℝ) (N : ℕ) :
    (∀ x, 0 ≤ x → α * deriv smoothLogOneAdd x - x * deriv smoothLogOneAdd x +
      x * deriv (deriv smoothLogOneAdd) x ≤ |α|) ∧
    (∀ x, 0 ≤ x → 0 ≤ x * deriv (deriv smoothLogOneAdd) x + deriv smoothLogOneAdd x ∧
      |x * deriv (deriv smoothLogOneAdd) x + deriv smoothLogOneAdd x| ≤ 1) ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → |dividedDiff (fun u ↦ u * deriv smoothLogOneAdd u)
      (fun u ↦ u * deriv (deriv smoothLogOneAdd) u + deriv smoothLogOneAdd u) x y| ≤ 1) ∧
    (∀ x, 0 ≤ x → ((N : ℝ)⁻¹ * Real.sqrt (2 * x) * deriv smoothLogOneAdd x) ^ 2 ≤
      ((N : ℝ)⁻¹) ^ 2) := by
  have hdiag (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ x * deriv (deriv smoothLogOneAdd) x + deriv smoothLogOneAdd x ∧
        |x * deriv (deriv smoothLogOneAdd) x + deriv smoothLogOneAdd x| ≤ 1 := by
    have h1x : 0 < 1 + x := by linarith
    have heq : x * deriv (deriv smoothLogOneAdd) x + deriv smoothLogOneAdd x = ((1 + x) ^ 2)⁻¹ := by
      rw [deriv_smoothLogOneAdd_of_nonneg hx, deriv_deriv_smoothLogOneAdd_of_nonneg hx]
      field_simp [h1x.ne']; ring
    rw [heq]; have hnn : 0 ≤ ((1 + x) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    exact ⟨hnn, (abs_of_nonneg hnn).trans_le (inv_le_one_of_one_le₀ (by nlinarith))⟩
  refine ⟨fun x hx ↦ ?_, hdiag, fun x y hx hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [deriv_smoothLogOneAdd_of_nonneg hx, deriv_deriv_smoothLogOneAdd_of_nonneg hx]
    have hinv_nn : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr (by linarith)
    have h1 : α * (1 + x)⁻¹ ≤ |α| := (mul_le_mul_of_nonneg_right (le_abs_self α) hinv_nn).trans
      ((mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith))
        (abs_nonneg α)).trans_eq (mul_one |α|))
    linarith [mul_nonneg hx hinv_nn,
      mul_nonpos_of_nonneg_of_nonpos hx (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg (1 + x))))]
  · have hg_cd : ContDiff ℝ 1 (fun u : ℝ ↦ u * deriv smoothLogOneAdd u) :=
      contDiff_id.mul (contDiff_smoothLogOneAdd : ContDiff ℝ ((1 : ℕ) + 1) _).deriv'
    have hg_deriv : deriv (fun u : ℝ ↦ u * deriv smoothLogOneAdd u) =
        fun u : ℝ ↦ u * deriv (deriv smoothLogOneAdd) u + deriv smoothLogOneAdd u :=
      funext (deriv_mul_deriv_of_contDiff contDiff_smoothLogOneAdd)
    rw [← hg_deriv]; exact abs_dividedDiff_le_of_nonneg hg_cd
      (fun u hu ↦ by rw [hg_deriv]; exact (hdiag u hu).2) hx hy
  · rw [show ((N : ℝ)⁻¹ * Real.sqrt (2 * x) * deriv smoothLogOneAdd x) ^ 2 =
      ((N : ℝ)⁻¹) ^ 2 * (Real.sqrt (2 * x) * deriv smoothLogOneAdd x) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left (sq_sqrt_two_mul_deriv_smoothLogOneAdd_le_one x hx)
      (sq_nonneg _)).trans_eq (mul_one _)

/-- Logarithmic tightness sublevel set in `LevyProkhorov (ProbabilityMeasure ℝ)`. -/
def logTightSublevel (L : ℝ) : Set (LevyProkhorov (ProbabilityMeasure ℝ)) :=
  {μ | (μ.toMeasure : Measure ℝ) (Iio 0) = 0 ∧ ∀ m : ℕ,
    (μ.toMeasure : Measure ℝ) (Icc 0 (Real.exp ((m : ℝ) + 1) - 1))ᶜ ≤
      ENNReal.ofReal (L / ((m : ℝ) + 1))}
theorem logTightSublevel_def (L : ℝ) : logTightSublevel L =
    {μ | (μ.toMeasure : Measure ℝ) (Iio 0) = 0 ∧ ∀ m : ℕ,
      (μ.toMeasure : Measure ℝ) (Icc 0 (Real.exp ((m : ℝ) + 1) - 1))ᶜ ≤
        ENNReal.ofReal (L / ((m : ℝ) + 1))} := by rfl
@[simp, grind =] theorem mem_logTightSublevel {L : ℝ} {μ : LevyProkhorov (ProbabilityMeasure ℝ)} :
    μ ∈ logTightSublevel L ↔ (μ.toMeasure : Measure ℝ) (Iio 0) = 0 ∧ ∀ m : ℕ,
      (μ.toMeasure : Measure ℝ) (Icc 0 (Real.exp ((m : ℝ) + 1) - 1))ᶜ ≤
        ENNReal.ofReal (L / ((m : ℝ) + 1)) := by rfl

/-- Markov containment into `logTightSublevel L` from a bound on `∫ log(1 + max x 0) dν`. -/
theorem mem_logTightSublevel_of_integral_log_le {L : ℝ} {ν : ProbabilityMeasure ℝ}
    (hsupp : (ν : Measure ℝ) (Iio 0) = 0)
    (hint : Integrable (fun x ↦ Real.log (1 + max x 0)) (ν : Measure ℝ))
    (hle : ∫ x, Real.log (1 + max x 0) ∂(ν : Measure ℝ) ≤ L) :
    LevyProkhorov.ofMeasure ν ∈ logTightSublevel L := by
  refine mem_logTightSublevel.mpr ⟨hsupp, fun m ↦ ?_⟩
  let r : ℝ := (m : ℝ) + 1; have hr : 0 < r := by dsimp only [r]; positivity
  have hcompl : (Icc 0 (Real.exp r - 1))ᶜ ⊆ Iio 0 ∪ {x : ℝ | r ≤ Real.log (1 + max x 0)} :=
    fun x hx ↦ by
      rcases lt_or_ge x 0 with hneg | hnn; · exact Or.inl hneg
      refine Or.inr ?_; change r ≤ Real.log (1 + max x 0); rw [max_eq_left hnn, ← Real.log_exp r]
      exact Real.log_le_log (Real.exp_pos r) (by linarith [lt_of_not_ge fun h ↦ hx ⟨hnn, h⟩])
  have hmarkov : (ν : Measure ℝ) {x : ℝ | r ≤ Real.log (1 + max x 0)} ≤ ENNReal.ofReal (L / r) :=
    (measure_ge_le_ofReal_div hint (Filter.Eventually.of_forall fun x ↦
      Real.log_nonneg (by linarith [le_max_right x 0])) hr).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hle hr.le))
  exact (measure_mono hcompl).trans ((measure_union_le _ _).trans
    (by rw [hsupp, zero_add]; exact hmarkov))

/-- **Prokhorov compactness of `logTightSublevel L`** in `LevyProkhorov (ProbabilityMeasure ℝ)`. -/
theorem isCompact_logTightSublevel {L : ℝ} (hL : 0 ≤ L) : IsCompact (logTightSublevel L) := by
  let u : ℕ → ℝ≥0 := fun m ↦ ⟨L / ((m : ℝ) + 1), div_nonneg hL (by positivity)⟩
  let K : ℕ → Set ℝ := fun m ↦ Icc 0 (Real.exp ((m : ℝ) + 1) - 1)
  have hu : Tendsto u atTop (𝓝 0) := NNReal.tendsto_coe.mp
    (show Tendsto (fun m : ℕ ↦ L / ((m : ℝ) + 1)) atTop (𝓝 0) by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul L)
  have hcomp_tight : IsCompact {ν : ProbabilityMeasure ℝ | ∀ m, ν (K m)ᶜ ≤ u m} :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu (fun _ ↦ isCompact_Icc)
      (Or.inl inferInstance)
  let S₀ : Set (ProbabilityMeasure ℝ) := {ν | (ν : Measure ℝ) (Iio 0) = 0}
  have hclosed_supp : IsClosed S₀ := isClosed_iff_clusterPt.mpr fun μ hcl ↦ by
    have : NeBot (𝓝 μ ⊓ 𝓟 S₀) := hcl
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (L := 𝓝 μ ⊓ 𝓟 S₀) (μs := id) inf_le_left (isOpen_Iio (a := (0 : ℝ)))
    dsimp only [id] at hle
    have hev : (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) (Iio 0)) =ᶠ[𝓝 μ ⊓ 𝓟 S₀]
        fun _ ↦ (0 : ℝ≥0∞) := eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
    rwa [Filter.liminf_congr hev, liminf_const, nonpos_iff_eq_zero] at hle
  have hiff (ν : ProbabilityMeasure ℝ) (m : ℕ) :
      (ν : Measure ℝ) (K m)ᶜ ≤ ENNReal.ofReal (L / ((m : ℝ) + 1)) ↔ ν (K m)ᶜ ≤ u m := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.ofReal_eq_coe_nnreal (u m).2,
      ENNReal.coe_le_coe]; rfl
  have himage : LevyProkhorov.ofMeasure ''
      (S₀ ∩ {ν : ProbabilityMeasure ℝ | ∀ m, ν (K m)ᶜ ≤ u m}) = logTightSublevel L := by
    ext μ; simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_logTightSublevel, S₀]
    exact ⟨fun ⟨ν, ⟨hs, ht⟩, hν⟩ ↦ hν ▸ ⟨hs, fun m ↦ (hiff ν m).mpr (ht m)⟩,
      fun ⟨hs, ht⟩ ↦ ⟨μ.toMeasure, ⟨hs, fun m ↦ (hiff μ.toMeasure m).mp (ht m)⟩, rfl⟩⟩
  rw [← himage]; exact (hcomp_tight.inter_left hclosed_supp).image
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure

section SequenceTheorems
variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
  {N : ℕ → ℕ} [∀ n, NeZero (N n)] {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}

/-- **Uniform convergence in probability to `0` of `limitingEqResidual`** along high-temperature
empirical measure paths for every `f ∈ IsBoundedC2LinearWeighted`. -/
theorem tendsto_prob_sSup_limitingEqResidual_empiricalMeasureLPPath
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} {β : ℕ → ℝ}
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {f : ℝ → ℝ} (hf : IsBoundedC2LinearWeighted f) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n) {ω | ε ≤ sSup ((fun t ↦ |limitingEqResidual α c
      (lpPathToCurve hT (empiricalMeasureLPPath T (Λ n) ω)) f t|) '' Icc 0 T)}) atTop (𝓝 0) := by
  have hf_copy := hf; rcases hf with ⟨hcd, -, ⟨C₁, hC₁⟩, -, ⟨Cx₁, hCx₁⟩, -⟩
  obtain ⟨hemp_cont, _, Mker, _, hMker, hbds⟩ := empDrift_props α hf_copy
  let T₀ : ℝ≥0 := ⟨T, hT⟩; let cn : ℕ → ℝ := fun n ↦ β n * (N n : ℝ) / 2
  have hcn_lim : Tendsto cn atTop (𝓝 c) := by
    simpa [cn, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hc_lim.div_const 2
  let errN (n : ℕ) : ℝ := (|cn n - c| + |cn n| / (N n : ℝ)) * Mker * T
  have herr_small : ∀ᶠ n in atTop, errN n ≤ ε / 2 := by
    have h1 : Tendsto (fun n ↦ |cn n - c|) atTop (𝓝 0) := by
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hcn_lim
    have h0 : Tendsto errN atTop (𝓝 0) := by simpa [errN, div_eq_mul_inv] using
      ((h1.add (hcn_lim.abs.mul (tendsto_inv_atTop_zero.comp hN_top))).mul_const Mker).mul_const T
    exact (h0.eventually (gt_mem_nhds (half_pos hε))).mono fun _ h ↦ h.le
  let K_mart : ℝ := 8 * C₁ * Cx₁ * T / (ε / 2) ^ 2
  have hrhs_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K_mart / (N n : ℝ))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hN_top).const_mul K_mart)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [herr_small] with n herr; have := (hB n).isProbabilityMeasure
  let S_M (ω : Ω n) : ℝ :=
    sSup ((fun u : ℝ≥0 ↦ |empiricalTestMartingale (hB n) f (Λ n) u ω|) '' Set.Icc 0 T₀)
  let SupRes (ω : Ω n) : ℝ := sSup ((fun t ↦
    |limitingEqResidual α c (lpPathToCurve hT (empiricalMeasureLPPath T (Λ n) ω)) f t|) '' Icc 0 T)
  have hbi := brownianIntegrable_empiricalTestIntegrand (hΛ n) hf_copy
  obtain ⟨hS_lp, hdoob'⟩ := memLp_and_integral_sq_sSup_empiricalTestMartingale_le_of_sq_le (hB n)
    (hcB n) (hΛ n) (hcd.continuous_deriv (by norm_num))
    (sq_sqrt_two_mul_deriv_le (fun x _ ↦ hC₁ x) (fun x _ ↦ hCx₁ x)) hT
  have hae : ({ω | ε ≤ SupRes ω} : Set (Ω n)) ≤ᵐ[P n] {ω | ε / 2 ≤ S_M ω} := by
    filter_upwards [empirical_integral_sub_eq_martingale_add_drift (hB n) (hcB n) (hΛ n) hf_copy hT,
      (hB n).ae_continuous_indepMultiIto (hcB n) hbi,
      (hB n).indepMultiIto_zero_time_ae_eq (hcB n) hbi] with ω hdec hmc hm0 hω
    let μ_emp := lpPathToCurve hT (empiricalMeasureLPPath T (Λ n) ω)
    have hμc := continuous_lpPathToCurve hT (empiricalMeasureLPPath T (Λ n) ω)
    have hbddM := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T₀)).image hmc.abs).bddAbove
    have hle : SupRes ω ≤ S_M ω + ε / 2 := by
      refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_; rintro _ ⟨t, ht, rfl⟩
      have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩; have h0t := hdec h0mem ht; dsimp only at h0t
      have hm0' : empiricalTestMartingale (hB n) f (Λ n) ⟨0, (mem_Icc.mp h0mem).1⟩ ω = 0 := hm0
      rw [hm0', sub_zero] at h0t
      have hres_eq : limitingEqResidual α c μ_emp f t =
          empiricalTestMartingale (hB n) f (Λ n) ⟨t, (mem_Icc.mp ht).1⟩ ω + ∫ u in (0 : ℝ)..t,
            (empDrift (N n) α (cn n) f (μ_emp u) - limitingEqOperator α c (μ_emp u) f) := by
        rw [limitingEqResidual_def, h0t, add_sub_assoc]; exact congrArg _
          (intervalIntegral.integral_sub
            (((hemp_cont (N n) (cn n)).comp hμc).intervalIntegrable (μ := volume) 0 t)
            (((continuous_and_bdd_limitingEqOperator α c hf_copy).1.comp hμc).intervalIntegrable
              (μ := volume) 0 t)).symm
      have hint_bd : |∫ u in (0 : ℝ)..t, (empDrift (N n) α (cn n) f (μ_emp u) -
          limitingEqOperator α c (μ_emp u) f)| ≤ errN n := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
          (C := (|cn n - c| + |cn n| / (N n : ℝ)) * Mker)
          (f := fun u ↦ empDrift (N n) α (cn n) f (μ_emp u) - limitingEqOperator α c (μ_emp u) f)
          fun u _ ↦ by rw [Real.norm_eq_abs]; exact (hbds (N n) (cn n) c (μ_emp u)).2
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (mem_Icc.mp ht).1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (mem_Icc.mp ht).2 (by positivity))
      change |limitingEqResidual α c μ_emp f t| ≤ S_M ω + ε / 2; rw [hres_eq]
      exact (abs_add_le _ _).trans ((add_le_add (le_csSup hbddM
        ⟨⟨t, (mem_Icc.mp ht).1⟩, ⟨zero_le, NNReal.coe_le_coe.mp (mem_Icc.mp ht).2⟩, rfl⟩)
          hint_bd).trans (add_le_add le_rfl herr))
    change ε / 2 ≤ S_M ω; linarith [show ε ≤ SupRes ω from hω]
  have hε2 : 0 < ε / 2 := half_pos hε
  exact (measure_mono_ae hae).trans ((measure_mono fun _ h ↦ pow_le_pow_left₀ hε2.le h 2).trans
    ((measure_ge_le_ofReal_div hS_lp.integrable_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (sq_pos_of_pos hε2)).trans (ENNReal.ofReal_le_ofReal
        ((div_le_div_of_nonneg_right hdoob' (sq_nonneg _)).trans_eq
          (by dsimp only [K_mart]; ring)))))

/-- **Uniform probability tail bound on the supremum logarithmic moment** on `[0, T]`. -/
theorem exists_prob_bound_sSup_log_empiricalMeasure
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α : ℝ} {β : ℕ → ℝ}
    (hβ_nn : ∀ n, 0 ≤ β n) {Cβ : ℝ} (hβ_le : ∀ n, β n * (N n : ℝ) / 2 ≤ Cβ)
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    (hlog_int : ∀ n, Integrable (fun ω ↦ ∫ x, Real.log (1 + x)
      ∂(empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω) : Measure ℝ)) (P n))
    (hlog_bdd : ∃ M : ℝ, ∀ n, ∫ ω, (∫ x, Real.log (1 + x)
      ∂(empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω) : Measure ℝ)) ∂(P n) ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) : ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ,
      (P n) {ω | ¬ ∀ t : Set.Icc (0 : ℝ) T,
        (((empiricalMeasureLPPath T (Λ n) ω t).toMeasure : Measure ℝ) (Iio 0) = 0) ∧
          ∫ x, Real.log (1 + max x 0)
            ∂((empiricalMeasureLPPath T (Λ n) ω t).toMeasure : Measure ℝ) ≤ L} ≤
        ENNReal.ofReal ε := by
  obtain ⟨M₀, hM₀⟩ := hlog_bdd; have hCβ_nn : 0 ≤ Cβ :=
    (div_nonneg (mul_nonneg (hβ_nn 0) (Nat.cast_nonneg _)) zero_le_two).trans (hβ_le 0)
  let C_const : ℝ := 1 + T * (|α| + Cβ); let K_markov : ℝ := (max M₀ 0 + 4 * T + 1) / ε
  have hK_pos : 0 < K_markov := div_pos (by positivity) hε; let L : ℝ := K_markov + C_const
  refine ⟨L, add_pos hK_pos (by dsimp only [C_const]; positivity), fun n ↦ ?_⟩
  have := (hB n).isProbabilityMeasure; let T₀ : ℝ≥0 := ⟨T, hT⟩
  let cn : ℝ := β n * (N n : ℝ) / 2; let φ := smoothLogOneAdd
  let μs (u : ℝ≥0) (ω : Ω n) := empiricalMeasureOfFintype (fun i ↦ Λ n i u ω)
  have hcn_nn : 0 ≤ cn := div_nonneg (mul_nonneg (hβ_nn n) (Nat.cast_nonneg _)) zero_le_two
  have hN0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N n))
  have hN1 : (1 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast NeZero.pos (N n)
  have hΛc : IsBetaLaguerreProcess (hB n) α (2 * cn / (N n : ℝ)) (Λ n) :=
    (show 2 * cn / (N n : ℝ) = β n by dsimp only [cn]; field_simp [hN0]).symm ▸ hΛ n
  obtain ⟨hlin_bd, hdiag_bd, hker_bd, _⟩ := smoothLogOneAdd_nonneg_bounds α (N n)
  have hdf_cont : Continuous (deriv φ) := contDiff_smoothLogOneAdd.continuous_deriv (by norm_num)
  have hbi := brownianIntegrable_empiricalTestIntegrand_of_sq_le (hΛ n) hdf_cont
    sq_sqrt_two_mul_deriv_smoothLogOneAdd_le_one
  obtain ⟨hS_lp, hS_sq_le⟩ := memLp_and_integral_sq_sSup_empiricalTestMartingale_le_of_sq_le
    (hB n) (hcB n) (hΛ n) hdf_cont sq_sqrt_two_mul_deriv_smoothLogOneAdd_le_one hT
  let S_M (ω : Ω n) : ℝ :=
    sSup ((fun u : ℝ≥0 ↦ |empiricalTestMartingale (hB n) φ (Λ n) u ω|) '' Set.Icc 0 T₀)
  let X₀ (ω : Ω n) : ℝ := ∫ x, Real.log (1 + x) ∂(μs 0 ω : Measure ℝ)
  let Z (ω : Ω n) : ℝ := X₀ ω + S_M ω ^ 2
  let GoodProp (ω : Ω n) : Prop := ∀ t : Set.Icc (0 : ℝ) T,
    (((empiricalMeasureLPPath T (Λ n) ω t).toMeasure : Measure ℝ) (Iio 0) = 0) ∧
      ∫ x, Real.log (1 + max x 0) ∂((empiricalMeasureLPPath T (Λ n) ω t).toMeasure : Measure ℝ) ≤ L
  have hae : ({ω | ¬ GoodProp ω} : Set (Ω n)) ≤ᵐ[P n] {ω | K_markov ≤ Z ω} := by
    filter_upwards [ae_all_iff.mpr (hΛ n).ae_continuous, (hΛ n).ae_weylChamberB,
      (hB n).ae_continuous_indepMultiIto (hcB n) hbi,
      betaLaguerre_ito_formula_empirical (hB n) (hcB n) hΛc contDiff_smoothLogOneAdd,
      (hB n).multiLocalItoIntegral_eq_indepMultiIto_indist (hcB n) hbi]
      with ω hcω hWω hmcω hitoω hlocω hbad; by_contra hZ_not_ge; refine hbad fun t ↦ ?_
    have hZ_lt : Z ω < K_markov := lt_of_not_ge hZ_not_ge
    let tnn : ℝ≥0 := ⟨t.1, t.2.1⟩; rw [empiricalMeasureLPPath_apply_of_continuous hcω]
    change (μs tnn ω : Measure ℝ) (Iio 0) = 0 ∧
      ∫ x, Real.log (1 + max x 0) ∂(μs tnn ω : Measure ℝ) ≤ L
    refine ⟨empiricalMeasureOfFintype_apply_Iio_zero (hWω tnn).1, ?_⟩
    have hφ_int (u : ℝ≥0) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ x → g x = φ x) :
        ∫ x, g x ∂(μs u ω : Measure ℝ) = ∫ x, φ x ∂(μs u ω : Measure ℝ) := by
      dsimp only [μs]; rw [integral_empiricalMeasureOfFintype_real,
        integral_empiricalMeasureOfFintype_real]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ hg _ ((hWω u).1 i))
    have hlhs := hφ_int tnn (g := fun x ↦ Real.log (1 + max x 0)) fun x hx ↦ by
      rw [max_eq_left hx]; exact (smoothLogOneAdd_of_nonneg hx).symm
    have h0_eq := (hφ_int 0 (g := fun x ↦ Real.log (1 + x)) fun _ hx ↦
      (smoothLogOneAdd_of_nonneg hx).symm).symm
    have hM_le : empiricalTestMartingale (hB n) φ (Λ n) tnn ω ≤ 1 + S_M ω ^ 2 := by
      have h1 : empiricalTestMartingale (hB n) φ (Λ n) tnn ω ≤ S_M ω := (le_abs_self _).trans
        (le_csSup ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T₀)).image hmcω.abs).bddAbove
          ⟨tnn, ⟨zero_le, NNReal.coe_le_coe.mp t.2.2⟩, rfl⟩)
      nlinarith [sq_nonneg (S_M ω - 1 / 2)]
    let F_drift (u : ℝ≥0) : ℝ := empDrift (N n) α cn φ (μs u ω)
    have hF_pt (u : ℝ≥0) : F_drift u ≤ |α| + Cβ := by
      dsimp only [F_drift, empDrift, limitingEqOperator_def, μs, φ]
      simp_rw [integral_empiricalMeasureOfFintype_real]
      have havg_le {g : Fin (N n) → ℝ} {B : ℝ} (hg : ∀ i, g i ≤ B) :
          (N n : ℝ)⁻¹ * ∑ i : Fin (N n), g i ≤ B :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hg i)
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hN0])
      have h1 := havg_le fun i ↦ hlin_bd _ ((hWω u).1 i)
      have h2 := (mul_le_mul_of_nonneg_left (havg_le fun i ↦ havg_le fun j ↦
        (le_abs_self _).trans (hker_bd _ _ ((hWω u).1 i) ((hWω u).1 j))) hcn_nn).trans
        ((mul_one cn).le.trans (hβ_le n))
      linarith [mul_nonneg (div_nonneg hcn_nn (Nat.cast_nonneg (N n)))
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (N n)))
          (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hdiag_bd _ ((hWω u).1 i)).1))]
    have hF_int : ∫ u in Iic tnn, F_drift u ∂nnvolume ≤ T * (|α| + Cβ) :=
      (setIntegral_nnvolume_le measurableSet_Iic
        (by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top) (by positivity) fun u _ ↦ hF_pt u).trans
        (by rw [Measure.real, nnvolume_Iic, ENNReal.coe_toReal]
            exact mul_le_mul_of_nonneg_right t.2.2 (by positivity))
    have hito_t := hitoω tnn
    change (∫ x, φ x ∂(μs tnn ω : Measure ℝ)) - (∫ x, φ x ∂(μs 0 ω : Measure ℝ)) =
      multiLocalItoIntegral (hB n) (empiricalTestIntegrand (N n) φ (Λ n)) tnn ω +
        ∫ u in Iic tnn, F_drift u ∂nnvolume at hito_t
    rw [h0_eq, hlocω tnn, ← empiricalTestMartingale_apply] at hito_t
    rw [hlhs]; dsimp only [Z, X₀, L, C_const] at hZ_lt ⊢; linarith [hito_t, hM_le, hF_int]
  have hZ_nn : (0 : Ω n → ℝ) ≤ᵐ[P n] Z := by
    filter_upwards [(hΛ n).ae_weylChamberB] with ω hWω; dsimp only [Z, X₀, μs]
    rw [integral_empiricalMeasureOfFintype_real]
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by linarith [(hWω 0).1 i]))) (sq_nonneg _)
  have hZ_exp : ∫ ω, Z ω ∂(P n) ≤ max M₀ 0 + 4 * T + 1 := by
    rw [integral_add (hlog_int n) hS_lp.integrable_sq]
    linarith [(hM₀ n).trans (le_max_left M₀ 0),
      (hS_sq_le.trans_eq (show 4 * 1 * T / (N n : ℝ) = 4 * T / (N n : ℝ) by ring)).trans
        (div_le_self (by positivity) hN1)]
  have hnum_pos : 0 < max M₀ 0 + 4 * T + 1 := by positivity
  exact (measure_mono_ae hae).trans
    ((measure_ge_le_ofReal_div ((hlog_int n).add hS_lp.integrable_sq) hZ_nn hK_pos).trans
      (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hZ_exp hK_pos.le).trans_eq
        (by dsimp only [K_markov]; field_simp [hε.ne', hnum_pos.ne']))))

/-! ### Section 3: Bridge from Path-Space Convergence to `SatisfiesBetaLaguerreLimitingEq` -/

/-- **Identification of path-space limits in probability** with solutions of
`SatisfiesBetaLaguerreLimitingEq α c T μ`. -/
theorem satisfiesBetaLaguerreLimitingEq_of_tendsto_prob_empiricalMeasureLPPath
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} {β : ℕ → ℝ}
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {T : ℝ} (hT : 0 ≤ T) {μ : ℝ → ProbabilityMeasure ℝ} (hcont : ContinuousOn μ (Icc 0 T))
    (hsupp : ∀ t ∈ Icc 0 T, (μ t : Measure ℝ) (Iio 0) = 0)
    {μLP : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ))}
    (hμLP : ∀ t : Set.Icc (0 : ℝ) T, μLP t = LevyProkhorov.ofMeasure (μ t.1))
    (htend : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMeasureLPPath T (Λ n) ω) μLP}) atTop (𝓝 0)) :
    SatisfiesBetaLaguerreLimitingEq α c T μ := by
  refine satisfiesBetaLaguerreLimitingEq_of_expBasis hcont hsupp fun j t ht ↦ ?_
  have hcurve_eq {s : ℝ} (hs : s ∈ Icc 0 T) : lpPathToCurve hT μLP s = μ s := by
    rw [lpPathToCurve_apply_of_mem hT μLP hs, hμLP ⟨s, hs⟩]
  have hres_eq : limitingEqResidual α c μ (expBasis j) t =
      limitingEqResidual α c (lpPathToCurve hT μLP) (expBasis j) t := by
    rw [limitingEqResidual_def, limitingEqResidual_def, hcurve_eq ht, hcurve_eq ⟨le_rfl, hT⟩]
    exact congrArg _ (intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; rw [hcurve_eq ⟨hs.1, hs.2.trans ht.2⟩])
  rw [hres_eq]; by_contra hne
  let Φ (γ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ))) : ℝ :=
    limitingEqResidual α c (lpPathToCurve hT γ) (expBasis j) t
  let r : ℝ := |Φ μLP| / 2; have hr : 0 < r := half_pos (abs_pos.mpr hne)
  obtain ⟨δ, hδ, hδ_close⟩ := Metric.continuousAt_iff.mp
    (continuous_limitingEqResidual_path hT (isBoundedC2LinearWeighted_expBasis j) ht).continuousAt
    r hr
  let A₁ (n : ℕ) : Set (Ω n) := {ω | δ ≤ dist (empiricalMeasureLPPath T (Λ n) ω) μLP}
  let A₂ (n : ℕ) : Set (Ω n) := {ω | r ≤ sSup ((fun s ↦ |limitingEqResidual α c
    (lpPathToCurve hT (empiricalMeasureLPPath T (Λ n) ω)) (expBasis j) s|) '' Icc 0 T)}
  have hsum : Tendsto (fun n ↦ (P n) (A₁ n) + (P n) (A₂ n)) atTop (𝓝 0) := by
    simpa only [add_zero] using (htend δ hδ).add
      (tendsto_prob_sSup_limitingEqResidual_empiricalMeasureLPPath hN_top hB hcB hc_lim hΛ
        (isBoundedC2LinearWeighted_expBasis j) hT hr)
  obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds zero_lt_one)).exists
  have := (hB n).isProbabilityMeasure
  have huniv : (Set.univ : Set (Ω n)) ⊆ A₁ n ∪ A₂ n := fun ω _ ↦ by
    by_cases h1 : δ ≤ dist (empiricalMeasureLPPath T (Λ n) ω) μLP; · exact Or.inl h1
    refine Or.inr ((?_: r ≤ |Φ (empiricalMeasureLPPath T (Λ n) ω)|).trans (le_csSup
      (isCompact_Icc.image_of_continuousOn ((continuousOn_limitingEqResidual_time
        (continuous_lpPathToCurve hT _).continuousOn
        (isBoundedC2LinearWeighted_expBasis j)).abs)).bddAbove ⟨t, ht, rfl⟩))
    have hd : |Φ (empiricalMeasureLPPath T (Λ n) ω) - Φ μLP| < r := by
      simpa only [Real.dist_eq] using hδ_close (lt_of_not_ge h1)
    dsimp only [r] at hd ⊢
    linarith [abs_sub_abs_le_abs_sub (Φ μLP) (Φ (empiricalMeasureLPPath T (Λ n) ω)),
      abs_sub_comm (Φ (empiricalMeasureLPPath T (Λ n) ω)) (Φ μLP)]
  exact not_lt_of_ge (by simpa only [measure_univ] using
    (measure_mono (μ := P n) huniv).trans (measure_union_le _ _)) hn

/-- **Moment-method convergence and limiting integro-differential equation** for general schedules
`β n ≥ 0` with `β n * N n → 2 * c` under initial moment convergence and Carleman bounds. -/
theorem tendsto_prob_empiricalMeasureLPPath_and_limitingEq_of_bdd
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} (hα : 0 < α) {β : ℕ → ℝ}
    (hβ_nn : ∀ n, 0 ≤ β n) (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a)
    (hH2 : SatisfiesMomentBoundCarleman α c a) : ∃ μ : ℝ → ProbabilityMeasure ℝ,
      (∀ t ≥ 0, IsMomentDeterminateOn (Ici (0 : ℝ)) (μ t : Measure ℝ) ∧
        ∀ k : ℕ, ∫ x, x ^ k ∂(μ t : Measure ℝ) = limitMoment α c a k t) ∧
      ContinuousOn μ (Ici (0 : ℝ)) ∧ (∀ {T : ℝ}, 0 ≤ T → SatisfiesBetaLaguerreLimitingEq α c T μ) ∧
      ∀ {T : ℝ}, 0 ≤ T → ∃ μLP : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)),
        (∀ t : Set.Icc (0 : ℝ) T, μLP t = LevyProkhorov.ofMeasure (μ t.1)) ∧ ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMeasureLPPath T (Λ n) ω) μLP})
            atTop (𝓝 0) := by
  obtain ⟨μ, hspec, hcont, htend⟩ :=
    tendsto_prob_empiricalMeasureLPPath_of_bdd hN_top hB hcB hα hβ_nn hc_lim hΛ hH1 hH2
  refine ⟨μ, hspec, hcont, fun {T} hT ↦ ?_, htend⟩; obtain ⟨μLP, hμLP, hprob⟩ := htend hT
  exact satisfiesBetaLaguerreLimitingEq_of_tendsto_prob_empiricalMeasureLPPath hN_top hB hcB
    hc_lim hΛ hT (hcont.mono fun _ ht ↦ ht.1)
    (fun t ht ↦ by simpa only [compl_Ici] using (hspec t ht.1).1.measure_compl_eq_zero) hμLP hprob

/-- **Moment-method convergence and limiting integro-differential equation** under deterministic
initial moment convergence and Carleman bounds for `β = 2 * c / N`. -/
theorem tendsto_prob_empiricalMeasureLPPath_and_limitingEq_of_H1
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (2 * c / (N n : ℝ)) (Λ n))
    {x₀ : ∀ n, Fin (N n) → ℝ} {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1 N x₀ a)
    (hH2 : SatisfiesMomentBoundCarleman α c a) (hinit : ∀ n i, Λ n i 0 =ᵐ[P n] fun _ ↦ x₀ n i) :
    ∃ μ : ℝ → ProbabilityMeasure ℝ,
      (∀ t ≥ 0, IsMomentDeterminateOn (Ici (0 : ℝ)) (μ t : Measure ℝ) ∧
        ∀ k : ℕ, ∫ x, x ^ k ∂(μ t : Measure ℝ) = limitMoment α c a k t) ∧
      ContinuousOn μ (Ici (0 : ℝ)) ∧ (∀ {T : ℝ}, 0 ≤ T → SatisfiesBetaLaguerreLimitingEq α c T μ) ∧
      ∀ {T : ℝ}, 0 ≤ T → ∃ μLP : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)),
        (∀ t : Set.Icc (0 : ℝ) T, μLP t = LevyProkhorov.ofMeasure (μ t.1)) ∧ ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMeasureLPPath T (Λ n) ω) μLP})
            atTop (𝓝 0) :=
  have := fun n ↦ (hB n).isProbabilityMeasure
  tendsto_prob_empiricalMeasureLPPath_and_limitingEq_of_bdd hN_top hB hcB hα
    (fun n ↦ div_nonneg (mul_nonneg zero_le_two hc.le) (Nat.cast_nonneg _))
    (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ by
      have hNn0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N n)); field_simp [hNn0]))
    hΛ (hH1.toProcess (fun n ↦ NeZero.pos (N n)) hinit) hH2

end SequenceTheorems
end Papers.arxiv_2004_14613
end
end
