module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, "One-Bit Compressed Sensing via
   One-Shot Hard Thresholding", arXiv:2007.03641 (v1), https://arxiv.org/abs/2007.03641v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03641.Optimization
public import Papers.arxiv_2007_03641.Concentration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalExpectation

/-!
# Main Sparse Approximation, Sample Complexity, and Support Recovery Theorems

This module proves the main statistical guarantees of Jie Shen,
*One-Bit Compressed Sensing via One-Shot Hard Thresholding* (`arXiv:2007.03641v1`):

1. Theorem 3.1 (`main_sparse_approx`): high-probability $\ell_2$-error bound for the one-shot hard
   thresholding estimator under the general 1-bit observation model.
2. Remark 3.7 (`main_sparse_approx_generic`): probabilistic error decomposition for a generic unit
   constraint set $\mathcal{K}$ with restricted induced norm bound $\rho$.
3. Concrete model constructions and non-vacuity (`generalOneBitModel_noiseless`,
   `generalOneBitModel_pi_stdGaussian`, `exists_generalOneBitModel`,
   `generalOneBitModel_noisy`, and `exists_noisy_one_bit_cs`).
4. Corollaries 3.3 and 3.4 (`corollary_noiseless_one_bit_cs`, `corollary_noisy_one_bit_cs`):
   near-optimal sample complexity for noiseless and noisy 1-bit compressed sensing.
5. Theorem 4.2 (`support_recovery`, `exact_support_recovery`): support inclusion and exact support
   recovery when the minimum nonzero entry exceeds the estimation error bound.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

namespace Papers.arxiv_2007_03641

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Absolute Constant and Theorem 3.1 -/

/-- Absolute constant $c = 2\sqrt{2}\,c_\infty$ appearing in the main sparse approximation bound. -/
noncomputable def cMain : ℝ := 2 * Real.sqrt 2 * cInfNorm

lemma cMain_def : cMain = 2 * Real.sqrt 2 * cInfNorm := by rfl

lemma cMain_pos : 0 < cMain := by
  rw [cMain_def]
  have hc : 0 < cInfNorm := cInfNorm_pos
  positivity

private lemma bound_algebra {k n d : ℕ} {lam : ℝ} (hd : 1 ≤ d) :
    (2 * Real.sqrt (2 * (k : ℝ)) / lam) * (cInfNorm * Real.sqrt (Real.log d / n)) =
      (cMain / lam) * Real.sqrt ((k : ℝ) * Real.log d / n) := by
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hsqrt1 : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt (k : ℝ) :=
    Real.sqrt_mul (by norm_num) (k : ℝ)
  have hsqrt2 :
      Real.sqrt (k : ℝ) * Real.sqrt (Real.log d / n) =
        Real.sqrt ((k : ℝ) * Real.log d / n) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg k), mul_div_assoc]
  rw [hsqrt1, cMain_def]
  calc (2 * (Real.sqrt 2 * Real.sqrt (k : ℝ)) / lam) * (cInfNorm * Real.sqrt (Real.log d / n))
      = (2 * Real.sqrt 2 * cInfNorm / lam) * (Real.sqrt (k : ℝ) * Real.sqrt (Real.log d / n)) := by
        ring
    _ = (2 * Real.sqrt 2 * cInfNorm / lam) * Real.sqrt ((k : ℝ) * Real.log d / n) := by
        rw [hsqrt2]

/-- Main sparse approximation guarantee: under the general 1-bit observation model with unit
$s$-sparse signal $\bar{x}$, $s \le k$, $n \ge 1$, and $d \ge 1$, the one-shot hard thresholding
estimator satisfies
$$\|\hat{x} - \bar{x}\|_2 \le \frac{c}{\lambda} \sqrt{\frac{k \log d}{n}}$$
with probability at least $1 - d^{-10}$. -/
theorem main_sparse_approx {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    (hmodel : GeneralOneBitModel μ a y θ xbar)
    (hxbar_norm : ‖xbar‖ = 1) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k - xbar‖ ≤
        (cMain / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n)} := by
  have hxbar_ne : xbar ≠ 0 := by
    intro h
    rw [h, norm_zero] at hxbar_norm
    norm_num at hxbar_norm
  have hs_pos : 0 < s := by
    rw [← hxbar_sparse]
    exact Nat.pos_of_ne_zero (mt l0Norm_eq_zero_iff.mp hxbar_ne)
  have hk : 1 ≤ k := by omega
  have hprob := prob_lInfNorm_avg_sub_le hmodel hxbar_norm hn hd
  have ha_ind : iIndepFun a μ :=
    hmodel.indep_samples.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hae := ae_correlationVec_ne_zero hn hd hmodel.a_hasLaw ha_ind hmodel.y_mem_sign
  have hle_ae :
      ({ω | lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) -
          avgCorrParam θ • xbar) ≤ cInfNorm * Real.sqrt (Real.log d / n)} : Set Ω) ≤ᵐ[μ]
        {ω | ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k - xbar‖ ≤
          (cMain / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n)} := by
    filter_upwards [hae] with ω hv hω
    have hopt := isGlobalOpt_oneShotEstimator hk (fun i ↦ a i ω) (fun i ↦ y i ω) hv
    have hdet := norm_sub_le_of_isGlobalOpt hn hk hmodel.avgCorr_pos hxbar_norm
      (hxbar_sparse ▸ hsk) hopt
    have hcoef : 0 ≤ 2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ :=
      div_nonneg (by positivity) hmodel.avgCorr_pos.le
    calc ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k - xbar‖
        ≤ (2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ) *
            lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) -
              avgCorrParam θ • xbar) := hdet
      _ ≤ (2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ) *
            (cInfNorm * Real.sqrt (Real.log d / n)) :=
          mul_le_mul_of_nonneg_left hω hcoef
      _ = (cMain / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n) :=
          bound_algebra hd
  have hmeas_le :
      μ.real {ω | lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) -
          avgCorrParam θ • xbar) ≤ cInfNorm * Real.sqrt (Real.log d / n)} ≤
        μ.real {ω | ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k - xbar‖ ≤
          (cMain / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_ae)
  exact hprob.trans hmeas_le

/-! ### 2. Generic Constraint Set Error Decomposition -/

/-- Probabilistic error decomposition for a generic constraint set $\mathcal{K} \subseteq S^{d-1}$
with restricted induced norm bound $\rho$: any almost-surely optimal estimator $\hat{x}$ over
$\mathcal{K}$ satisfies
$$\|\hat{x} - \bar{x}\|_2 \le \frac{2 \rho c_\infty}{\lambda} \sqrt{\frac{\log d}{n}}$$
with probability at least $1 - d^{-10}$. -/
theorem main_sparse_approx_generic {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    {K : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} {xhat : Ω → EuclideanSpace ℝ (Fin d)}
    (hmodel : GeneralOneBitModel μ a y θ xbar)
    (hxbar : xbar ∈ K) (hunit : ∀ x ∈ K, ‖x‖ = 1)
    (hρ : 0 ≤ ρ) (hrho : ∀ u ∈ K, ∀ v ∈ K, l1Norm (u - v) ≤ ρ * ‖u - v‖)
    (hxhat : ∀ᵐ ω ∂μ, xhat ω ∈ K ∧ ∀ x ∈ K,
      ⟪correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω), x⟫ ≤
        ⟪correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω), xhat ω⟫)
    (hn : 1 ≤ n) (hd : 1 ≤ d) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | ‖xhat ω - xbar‖ ≤
        (2 * ρ * cInfNorm / avgCorrParam θ) * Real.sqrt (Real.log d / n)} := by
  have hxbar_norm : ‖xbar‖ = 1 := hunit xbar hxbar
  have hprob := prob_lInfNorm_avg_sub_le hmodel hxbar_norm hn hd
  have hle_ae :
      ({ω | lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) -
          avgCorrParam θ • xbar) ≤ cInfNorm * Real.sqrt (Real.log d / n)} : Set Ω) ≤ᵐ[μ]
        {ω | ‖xhat ω - xbar‖ ≤
          (2 * ρ * cInfNorm / avgCorrParam θ) * Real.sqrt (Real.log d / n)} := by
    filter_upwards [hxhat] with ω hopt hω
    have hdet := norm_sub_le_of_generic_constraint hn hmodel.avgCorr_pos hρ hxbar hopt.1 hunit
      hopt.2 hrho
    have hcoef : 0 ≤ 2 * ρ / avgCorrParam θ :=
      div_nonneg (by linarith) hmodel.avgCorr_pos.le
    calc ‖xhat ω - xbar‖
        ≤ (2 * ρ / avgCorrParam θ) *
            lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) -
              avgCorrParam θ • xbar) := hdet
      _ ≤ (2 * ρ / avgCorrParam θ) * (cInfNorm * Real.sqrt (Real.log d / n)) :=
          mul_le_mul_of_nonneg_left hω hcoef
      _ = (2 * ρ * cInfNorm / avgCorrParam θ) * Real.sqrt (Real.log d / n) := by ring
  have hmeas_le :
      μ.real {ω | lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) -
          avgCorrParam θ • xbar) ≤ cInfNorm * Real.sqrt (Real.log d / n)} ≤
        μ.real {ω | ‖xhat ω - xbar‖ ≤
          (2 * ρ * cInfNorm / avgCorrParam θ) * Real.sqrt (Real.log d / n)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_ae)
  exact hprob.trans hmeas_le

/-! ### 3. Observation Model Constructors and Non-Vacuity -/

/-- Average correlation parameter for the noiseless 1-bit sign model equals $\sqrt{2/\pi}$. -/
theorem avgCorrParam_signOne {n : ℕ} (hn : 1 ≤ n) :
    avgCorrParam (fun _ : Fin n ↦ signOne) = Real.sqrt (2 / Real.pi) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgCorrParam_def]
  simp only [corrParam_signOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

/-- The noiseless 1-bit observation model $y_i = \mathrm{sign}(\langle a_i, \bar{x}\rangle)$ with
i.i.d. standard Gaussian sensing vectors satisfies `GeneralOneBitModel`. -/
theorem generalOneBitModel_noiseless {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {xbar : EuclideanSpace ℝ (Fin d)}
    (ha_meas : ∀ i, Measurable (a i))
    (ha_law : ∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (ha_ind : iIndepFun a μ)
    (hy_eq : ∀ i ω, y i ω = signOne ⟪a i ω, xbar⟫)
    (hn : 1 ≤ n) :
    GeneralOneBitModel μ a y (fun _ ↦ signOne) xbar := by
  have hinner_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, xbar⟫) :=
    continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)
  have hy_fun : ∀ i, y i = fun ω ↦ signOne ⟪a i ω, xbar⟫ := fun i ↦ funext (hy_eq i)
  have hy_meas : ∀ i, Measurable (y i) := fun i ↦ by
    rw [hy_fun i]
    exact measurable_signOne.comp (hinner_meas.comp (ha_meas i))
  refine
    { a_measurable := ha_meas
      y_measurable := hy_meas
      theta_measurable := fun _ ↦ measurable_signOne
      y_mem_sign := fun i ω ↦ by rw [hy_eq i ω]; exact signOne_mem_sign _
      theta_mem_Icc := fun _ t ↦ signOne_mem_Icc t
      condExp_eq := fun i ↦ ?_
      condIndep := fun i ↦ ?_
      a_hasLaw := ha_law
      indep_samples := ?_
      avgCorr_pos := ?_ }
  · have hsm : StronglyMeasurable[MeasurableSpace.comap (a i) inferInstance] (y i) := by
      rw [hy_fun i]
      exact (measurable_signOne.comp
        (hinner_meas.comp (comap_measurable (a i)))).stronglyMeasurable
    have hint : Integrable (y i) μ :=
      Integrable.of_bound (hy_meas i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, hy_eq i ω, abs_signOne])
    rw [condExp_of_stronglyMeasurable (ha_meas i).comap_le hsm hint]
    exact Filter.Eventually.of_forall (hy_eq i)
  · have hmeas_left :
        Measurable[MeasurableSpace.comap (fun ω ↦ ⟪a i ω, xbar⟫) inferInstance] (y i) := by
      rw [hy_fun i]
      exact measurable_signOne.comp (comap_measurable (fun ω ↦ ⟪a i ω, xbar⟫))
    exact condIndepFun_of_measurable_left hmeas_left (ha_meas i)
  · have hcomp := ha_ind.comp (fun _ v ↦ (v, signOne ⟪v, xbar⟫))
      (fun _ ↦ measurable_id.prodMk (measurable_signOne.comp hinner_meas))
    convert hcomp using 1
    ext i ω
    · rfl
    · exact hy_eq i ω
  · rw [avgCorrParam_signOne hn]
    exact Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)

/-- Canonical product-measure instantiation of the noiseless 1-bit observation model on
$\Omega = (\mathbb{R}^d)^n$ equipped with the product standard Gaussian law. -/
theorem generalOneBitModel_pi_stdGaussian {n d : ℕ} (hn : 1 ≤ n)
    (xbar : EuclideanSpace ℝ (Fin d)) :
    GeneralOneBitModel
      (Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))
      (fun i (ω : Fin n → EuclideanSpace ℝ (Fin d)) ↦ ω i)
      (fun i (ω : Fin n → EuclideanSpace ℝ (Fin d)) ↦ signOne ⟪ω i, xbar⟫)
      (fun _ ↦ signOne)
      xbar := by
  let μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
  have ha_meas : ∀ i : Fin n, Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦ ω i) :=
    fun i ↦ measurable_pi_apply i
  have ha_law : ∀ i : Fin n,
      HasLaw (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦ ω i)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) μ :=
    fun i ↦ (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i).hasLaw
  have ha_ind : iIndepFun (fun i (ω : Fin n → EuclideanSpace ℝ (Fin d)) ↦ ω i) μ :=
    iIndepFun_pi (fun _ : Fin n ↦ aemeasurable_id)
  exact generalOneBitModel_noiseless ha_meas ha_law ha_ind (fun _ _ ↦ rfl) hn

/-- Non-vacuity witness for the general 1-bit observation model: for every $n \ge 1$, $d \ge 1$,
and unit vector $\bar{x} \in \mathbb{R}^d$, the canonical product Gaussian space
$\Omega = (\mathbb{R}^d)^n$ satisfies `GeneralOneBitModel` and the sparse approximation bound. -/
theorem exists_generalOneBitModel {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (xbar : EuclideanSpace ℝ (Fin d)) (hxbar : ‖xbar‖ = 1) :
    let μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
    GeneralOneBitModel μ (fun i ω ↦ ω i) (fun i ω ↦ signOne ⟪ω i, xbar⟫)
      (fun _ ↦ signOne) xbar ∧
      1 - (d : ℝ) ^ (-10 : ℤ) ≤
        μ.real {ω | ‖oneShotEstimator (fun i ↦ ω i) (fun i ↦ signOne ⟪ω i, xbar⟫)
          (l0Norm xbar) - xbar‖ ≤
            (cMain / avgCorrParam (fun _ : Fin n ↦ signOne)) *
              Real.sqrt ((l0Norm xbar : ℝ) * Real.log d / n)} := by
  have hmodel := generalOneBitModel_pi_stdGaussian hn xbar
  exact ⟨hmodel, main_sparse_approx hmodel hxbar rfl le_rfl hn hd⟩

/-- Average correlation parameter for the noisy 1-bit sign-flip model equals
$\sqrt{2/\pi} (1 - 2 \bar{p})$ where $\bar{p} = \frac{1}{n} \sum_{i=1}^n p_i$. -/
theorem avgCorrParam_noisy {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℝ) :
    avgCorrParam (fun i g ↦ (1 - 2 * p i) * signOne g) =
      Real.sqrt (2 / Real.pi) * (1 - 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, p i)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgCorrParam_def]
  simp only [corrParam_const_mul_signOne, ← Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum]
  field_simp [hn_ne]

private lemma integral_sign_eq_one_sub_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ} {p : ℝ}
    (hξ_meas : Measurable ξ) (hξ_sign : ∀ ω, ξ ω = 1 ∨ ξ ω = -1)
    (hξ_prob : μ.real {ω | ξ ω = 1} = 1 - p) :
    ∫ ω, ξ ω ∂μ = 1 - 2 * p := by
  let E : Set Ω := {ω | ξ ω = 1}
  have hE_meas : MeasurableSet E := hξ_meas (measurableSet_singleton (1 : ℝ))
  have hξ_eq : ξ = fun ω ↦ (2 : ℝ) * E.indicator (1 : Ω → ℝ) ω - 1 := by
    ext ω
    by_cases hω : ω ∈ E
    · have h1 : ξ ω = 1 := hω
      rw [h1, Set.indicator_of_mem hω, Pi.one_apply]
      norm_num
    · have hneg : ξ ω = -1 := by
        rcases hξ_sign ω with h1 | h1
        · exact absurd h1 hω
        · exact h1
      rw [hneg, Set.indicator_of_notMem hω]
      norm_num
  have hint_ind : Integrable (E.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  rw [hξ_eq, integral_sub (hint_ind.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_one hE_meas, integral_const, probReal_univ, one_smul]
  have hE_prob : μ.real E = 1 - p := hξ_prob
  linarith

private lemma condExp_indicator_mul_of_indep_tower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m' m_a m_ξ : MeasurableSpace Ω}
    (hm'_le_ma : m' ≤ m_a) (hm_a : m_a ≤ mΩ) (hm_ξ : m_ξ ≤ mΩ)
    (hind : Indep m_ξ m_a μ)
    {A T : Set Ω} (hA : MeasurableSet[m_ξ] A) (hT : MeasurableSet[m_a] T) :
    μ[A.indicator (1 : Ω → ℝ) * T.indicator (1 : Ω → ℝ) | m'] =ᵐ[μ]
      μ.real A • μ[T.indicator (1 : Ω → ℝ) | m'] := by
  have hA_Ω : MeasurableSet[mΩ] A := hm_ξ A hA
  have hT_Ω : MeasurableSet[mΩ] T := hm_a T hT
  have hsm_A : StronglyMeasurable[m_ξ] (A.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator hA
  have hsm_T : StronglyMeasurable[m_a] (T.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator hT
  have hint_A : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA_Ω
  have hint_AT : Integrable (T.indicator (1 : Ω → ℝ) * A.indicator (1 : Ω → ℝ)) μ := by
    rw [← Set.inter_indicator_one]
    exact (integrable_const (1 : ℝ)).indicator (hT_Ω.inter hA_Ω)
  have hstep1 :
      μ[T.indicator (1 : Ω → ℝ) * A.indicator (1 : Ω → ℝ) | m_a] =ᵐ[μ]
        μ.real A • T.indicator (1 : Ω → ℝ) := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hsm_T hint_AT hint_A
    have h2 := condExp_indep_eq hm_ξ hm_a hsm_A hind
    filter_upwards [h1, h2] with ω hω1 hω2
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hω1 ⊢
    rw [hω1, hω2, integral_indicator_one hA_Ω, mul_comm]
  rw [mul_comm (A.indicator (1 : Ω → ℝ))]
  calc μ[T.indicator (1 : Ω → ℝ) * A.indicator (1 : Ω → ℝ) | m']
      =ᵐ[μ] μ[μ[T.indicator (1 : Ω → ℝ) * A.indicator (1 : Ω → ℝ) | m_a] | m'] :=
        (condExp_condExp_of_le hm'_le_ma hm_a).symm
    _ =ᵐ[μ] μ[μ.real A • T.indicator (1 : Ω → ℝ) | m'] :=
        condExp_congr_ae hstep1
    _ =ᵐ[μ] μ.real A • μ[T.indicator (1 : Ω → ℝ) | m'] :=
        condExp_smul (μ.real A) (T.indicator (1 : Ω → ℝ)) m'

/-- The noisy 1-bit observation model $y_i = \xi_i \mathrm{sign}(\langle a_i, \bar{x}\rangle)$ with
independent random sign flips $\Pr(\xi_i = 1) = 1 - p_i$, $p_i \in [0, 1/2)$, satisfies
`GeneralOneBitModel` with link functions $\theta_i(g) = (1 - 2p_i)\mathrm{sign}(g)$. -/
theorem generalOneBitModel_noisy {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ξ y : Fin n → Ω → ℝ}
    {p : Fin n → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    (ha_meas : ∀ i, Measurable (a i))
    (ha_law : ∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_sign : ∀ i ω, ξ i ω = 1 ∨ ξ i ω = -1)
    (hp : ∀ i, p i ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hξ_prob : ∀ i, μ.real {ω | ξ i ω = 1} = 1 - p i)
    (hξ_indep_a : ∀ i, IndepFun (ξ i) (a i) μ)
    (hind_samples : iIndepFun (fun i ω ↦ (a i ω, ξ i ω)) μ)
    (hy_eq : ∀ i ω, y i ω = ξ i ω * signOne ⟪a i ω, xbar⟫)
    (hn : 1 ≤ n) :
    GeneralOneBitModel μ a y (fun i g ↦ (1 - 2 * p i) * signOne g) xbar := by
  have hinner_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, xbar⟫) :=
    continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)
  have hy_fun : ∀ i, y i = fun ω ↦ ξ i ω * signOne ⟪a i ω, xbar⟫ := fun i ↦ funext (hy_eq i)
  have hy_meas : ∀ i, Measurable (y i) := fun i ↦ by
    rw [hy_fun i]
    exact (hξ_meas i).mul (measurable_signOne.comp (hinner_meas.comp (ha_meas i)))
  have hy_sign : ∀ i ω, y i ω = 1 ∨ y i ω = -1 := fun i ω ↦ by
    rw [hy_eq i ω]
    rcases hξ_sign i ω with h1 | h1 <;> rcases signOne_mem_sign ⟪a i ω, xbar⟫ with h2 | h2 <;>
      simp [h1, h2]
  refine
    { a_measurable := ha_meas
      y_measurable := hy_meas
      theta_measurable := fun _ ↦ measurable_const.mul measurable_signOne
      y_mem_sign := hy_sign
      theta_mem_Icc := fun i t ↦ ?_
      condExp_eq := fun i ↦ ?_
      condIndep := fun i ↦ ?_
      a_hasLaw := ha_law
      indep_samples := ?_
      avgCorr_pos := ?_ }
  · have hpi := hp i
    rcases signOne_mem_sign t with h | h <;> simp only [h, Set.mem_Icc] <;> constructor <;>
      linarith [hpi.1, hpi.2]
  · have hmean : ∫ ω, ξ i ω ∂μ = 1 - 2 * p i :=
      integral_sign_eq_one_sub_two_mul (hξ_meas i) (hξ_sign i) (hξ_prob i)
    have hint_y : Integrable ((fun ω ↦ signOne ⟪a i ω, xbar⟫) * ξ i) μ :=
      Integrable.of_bound
        ((measurable_signOne.comp (hinner_meas.comp (ha_meas i))).mul
          (hξ_meas i)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω ↦ by
          simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_signOne, one_mul]
          rcases hξ_sign i ω with h | h <;> simp [h])
    have hint_ξ : Integrable (ξ i) μ :=
      Integrable.of_bound (hξ_meas i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          rcases hξ_sign i ω with h | h <;> simp [h])
    let m_a : MeasurableSpace Ω := MeasurableSpace.comap (a i) inferInstance
    let m_ξ : MeasurableSpace Ω := MeasurableSpace.comap (ξ i) inferInstance
    have hm_a : m_a ≤ mΩ := (ha_meas i).comap_le
    have hm_ξ : m_ξ ≤ mΩ := (hξ_meas i).comap_le
    have hsm_sgn : StronglyMeasurable[m_a] (fun ω ↦ signOne ⟪a i ω, xbar⟫) :=
      (measurable_signOne.comp (hinner_meas.comp (comap_measurable (a i)))).stronglyMeasurable
    have hy_comm : y i = (fun ω ↦ signOne ⟪a i ω, xbar⟫) * ξ i := by
      ext ω; simp only [Pi.mul_apply]; rw [hy_eq i ω, mul_comm]
    rw [hy_comm]
    have h1 := condExp_mul_of_stronglyMeasurable_left hsm_sgn hint_y hint_ξ
    have h2 := condExp_indep_eq hm_ξ hm_a (comap_measurable (ξ i)).stronglyMeasurable
      (hξ_indep_a i)
    filter_upwards [h1, h2] with ω hω1 hω2
    simp only [Pi.mul_apply] at hω1
    rw [hω1, hω2, hmean, mul_comm]
  · rw [condIndepFun_iff_condExp_inter_preimage_eq_mul (hy_meas i) (ha_meas i)]
    intro s t hs ht
    let g : Ω → ℝ := fun ω ↦ ⟪a i ω, xbar⟫
    let P : Set Ω := g ⁻¹' Set.Ici 0
    let N : Set Ω := g ⁻¹' Set.Iio 0
    let A : Set Ω := (ξ i) ⁻¹' s
    let B : Set Ω := (fun ω ↦ -ξ i ω) ⁻¹' s
    let T : Set Ω := (a i) ⁻¹' t
    have hind_y_eq :
        ((y i) ⁻¹' s).indicator (1 : Ω → ℝ) =
          P.indicator (1 : Ω → ℝ) * A.indicator (1 : Ω → ℝ) +
            N.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ) := by
      ext ω
      simp only [Pi.add_apply, Pi.mul_apply]
      by_cases hg : 0 ≤ g ω
      · have hP : ω ∈ P := hg
        have hN : ω ∉ N := not_lt.mpr hg
        have hy1 : y i ω = ξ i ω := by rw [hy_eq i ω, signOne_of_nonneg hg, mul_one]
        rw [Set.indicator_of_mem hP, Set.indicator_of_notMem hN, Pi.one_apply, one_mul, zero_mul,
          add_zero]
        by_cases hA : ω ∈ A
        · have hyA : ω ∈ (y i) ⁻¹' s := by simpa [A, Set.mem_preimage, hy1] using hA
          rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hA]
        · have hyA : ω ∉ (y i) ⁻¹' s := by simpa [A, Set.mem_preimage, hy1] using hA
          rw [Set.indicator_of_notMem hyA, Set.indicator_of_notMem hA]
      · have hlt : g ω < 0 := not_le.mp hg
        have hP : ω ∉ P := hg
        have hN : ω ∈ N := hlt
        have hy2 : y i ω = -ξ i ω := by rw [hy_eq i ω, signOne_of_neg hlt]; ring
        rw [Set.indicator_of_notMem hP, Set.indicator_of_mem hN, Pi.one_apply, zero_mul, one_mul,
          zero_add]
        by_cases hB : ω ∈ B
        · have hyB : ω ∈ (y i) ⁻¹' s := by simpa [B, Set.mem_preimage, hy2] using hB
          rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hB]
        · have hyB : ω ∉ (y i) ⁻¹' s := by simpa [B, Set.mem_preimage, hy2] using hB
          rw [Set.indicator_of_notMem hyB, Set.indicator_of_notMem hB]
    have hind_inter_eq :
        ((y i) ⁻¹' s ∩ T).indicator (1 : Ω → ℝ) =
          P.indicator (1 : Ω → ℝ) * (A.indicator (1 : Ω → ℝ) * T.indicator (1 : Ω → ℝ)) +
            N.indicator (1 : Ω → ℝ) * (B.indicator (1 : Ω → ℝ) * T.indicator (1 : Ω → ℝ)) := by
      rw [Set.inter_indicator_one, hind_y_eq]
      ext ω
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    let m' : MeasurableSpace Ω := MeasurableSpace.comap g inferInstance
    let m_a : MeasurableSpace Ω := MeasurableSpace.comap (a i) inferInstance
    let m_ξ : MeasurableSpace Ω := MeasurableSpace.comap (ξ i) inferInstance
    have hm_a : m_a ≤ mΩ := (ha_meas i).comap_le
    have hm_ξ : m_ξ ≤ mΩ := (hξ_meas i).comap_le
    have hm'_le_ma : m' ≤ m_a := by
      change MeasurableSpace.comap ((fun v ↦ ⟪v, xbar⟫) ∘ a i) inferInstance ≤
        MeasurableSpace.comap (a i) inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hinner_meas.comap_le
    have hm' : m' ≤ mΩ := hm'_le_ma.trans hm_a
    have hP_m' : MeasurableSet[m'] P := ⟨Set.Ici 0, measurableSet_Ici, rfl⟩
    have hN_m' : MeasurableSet[m'] N := ⟨Set.Iio 0, measurableSet_Iio, rfl⟩
    have hA_mξ : MeasurableSet[m_ξ] A := ⟨s, hs, rfl⟩
    have hB_mξ : MeasurableSet[m_ξ] B :=
      ⟨(- · : ℝ → ℝ) ⁻¹' s, measurable_neg hs, rfl⟩
    have hT_ma : MeasurableSet[m_a] T := ⟨t, ht, rfl⟩
    have hP_Ω : MeasurableSet[mΩ] P := hm' P hP_m'
    have hN_Ω : MeasurableSet[mΩ] N := hm' N hN_m'
    have hA_Ω : MeasurableSet[mΩ] A := hm_ξ A hA_mξ
    have hB_Ω : MeasurableSet[mΩ] B := hm_ξ B hB_mξ
    have hT_Ω : MeasurableSet[mΩ] T := hm_a T hT_ma
    have hsm_P : StronglyMeasurable[m'] (P.indicator (1 : Ω → ℝ)) :=
      stronglyMeasurable_const.indicator hP_m'
    have hsm_N : StronglyMeasurable[m'] (N.indicator (1 : Ω → ℝ)) :=
      stronglyMeasurable_const.indicator hN_m'
    have hint_A : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hA_Ω
    have hint_B : Integrable (B.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hB_Ω
    have hint_PA : Integrable (P.indicator (1 : Ω → ℝ) * A.indicator (1 : Ω → ℝ)) μ := by
      rw [← Set.inter_indicator_one]; exact (integrable_const (1 : ℝ)).indicator (hP_Ω.inter hA_Ω)
    have hint_NB : Integrable (N.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ)) μ := by
      rw [← Set.inter_indicator_one]; exact (integrable_const (1 : ℝ)).indicator (hN_Ω.inter hB_Ω)
    have hint_AT : Integrable (A.indicator (1 : Ω → ℝ) * T.indicator (1 : Ω → ℝ)) μ := by
      rw [← Set.inter_indicator_one]; exact (integrable_const (1 : ℝ)).indicator (hA_Ω.inter hT_Ω)
    have hint_BT : Integrable (B.indicator (1 : Ω → ℝ) * T.indicator (1 : Ω → ℝ)) μ := by
      rw [← Set.inter_indicator_one]; exact (integrable_const (1 : ℝ)).indicator (hB_Ω.inter hT_Ω)
    have hint_PAT :
        Integrable (P.indicator (1 : Ω → ℝ) *
          (A.indicator (1 : Ω → ℝ) * T.indicator (1 : Ω → ℝ))) μ := by
      rw [← Set.inter_indicator_one, ← Set.inter_indicator_one]
      exact (integrable_const (1 : ℝ)).indicator (hP_Ω.inter (hA_Ω.inter hT_Ω))
    have hint_NBT :
        Integrable (N.indicator (1 : Ω → ℝ) *
          (B.indicator (1 : Ω → ℝ) * T.indicator (1 : Ω → ℝ))) μ := by
      rw [← Set.inter_indicator_one, ← Set.inter_indicator_one]
      exact (integrable_const (1 : ℝ)).indicator (hN_Ω.inter (hB_Ω.inter hT_Ω))
    have hind_m' : Indep m_ξ m' μ := indep_of_indep_of_le_right (hξ_indep_a i) hm'_le_ma
    have hA_ce : μ[A.indicator (1 : Ω → ℝ) | m'] =ᵐ[μ] fun _ ↦ μ.real A := by
      have hsm : StronglyMeasurable[m_ξ] (A.indicator (1 : Ω → ℝ)) :=
        stronglyMeasurable_const.indicator hA_mξ
      have h := condExp_indep_eq hm_ξ hm' hsm hind_m'
      filter_upwards [h] with ω hω
      rw [hω, integral_indicator_one hA_Ω]
    have hB_ce : μ[B.indicator (1 : Ω → ℝ) | m'] =ᵐ[μ] fun _ ↦ μ.real B := by
      have hsm : StronglyMeasurable[m_ξ] (B.indicator (1 : Ω → ℝ)) :=
        stronglyMeasurable_const.indicator hB_mξ
      have h := condExp_indep_eq hm_ξ hm' hsm hind_m'
      filter_upwards [h] with ω hω
      rw [hω, integral_indicator_one hB_Ω]
    have hAT_ce := @condExp_indicator_mul_of_indep_tower Ω mΩ μ _ m' m_a m_ξ
      hm'_le_ma hm_a hm_ξ (hξ_indep_a i) A T hA_mξ hT_ma
    have hBT_ce := @condExp_indicator_mul_of_indep_tower Ω mΩ μ _ m' m_a m_ξ
      hm'_le_ma hm_a hm_ξ (hξ_indep_a i) B T hB_mξ hT_ma
    have hy_ce :
        μ[((y i) ⁻¹' s).indicator (1 : Ω → ℝ) | m'] =ᵐ[μ]
          fun ω ↦ P.indicator (1 : Ω → ℝ) ω * μ.real A +
            N.indicator (1 : Ω → ℝ) ω * μ.real B := by
      rw [hind_y_eq]
      have hadd := condExp_add hint_PA hint_NB m'
      have hP := condExp_mul_of_stronglyMeasurable_left hsm_P hint_PA hint_A
      have hN := condExp_mul_of_stronglyMeasurable_left hsm_N hint_NB hint_B
      filter_upwards [hadd, hP, hN, hA_ce, hB_ce] with ω h1 h2 h3 h4 h5
      simp only [Pi.add_apply, Pi.mul_apply] at h1 h2 h3
      rw [h1, h2, h3, h4, h5]
    have hinter_ce :
        μ[((y i) ⁻¹' s ∩ T).indicator (1 : Ω → ℝ) | m'] =ᵐ[μ]
          fun ω ↦ (P.indicator (1 : Ω → ℝ) ω * μ.real A +
            N.indicator (1 : Ω → ℝ) ω * μ.real B) *
              (μ[T.indicator (1 : Ω → ℝ) | m']) ω := by
      rw [hind_inter_eq]
      have hadd := condExp_add hint_PAT hint_NBT m'
      have hP := condExp_mul_of_stronglyMeasurable_left hsm_P hint_PAT hint_AT
      have hN := condExp_mul_of_stronglyMeasurable_left hsm_N hint_NBT hint_BT
      filter_upwards [hadd, hP, hN, hAT_ce, hBT_ce] with ω h1 h2 h3 h4 h5
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5]
      ring
    filter_upwards [hinter_ce, hy_ce] with ω h1 h2
    change (μ[((y i) ⁻¹' s ∩ T).indicator (1 : Ω → ℝ) | m']) ω =
      (μ[((y i) ⁻¹' s).indicator (1 : Ω → ℝ) | m']) ω *
        (μ[T.indicator (1 : Ω → ℝ) | m']) ω
    rw [h1, h2]
  · have hcomp := hind_samples.comp
      (fun _ (q : EuclideanSpace ℝ (Fin d) × ℝ) ↦ (q.1, q.2 * signOne ⟪q.1, xbar⟫))
      (fun _ ↦ measurable_fst.prodMk
        (measurable_snd.mul (measurable_signOne.comp (hinner_meas.comp measurable_fst))))
    convert hcomp using 1
    ext i ω
    · rfl
    · exact hy_eq i ω
  · rw [avgCorrParam_noisy hn p]
    have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) :=
      Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsum_lt : ∑ i : Fin n, p i < (n : ℝ) * (1 / 2) := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      calc ∑ i : Fin n, p i < ∑ _i : Fin n, ((1 : ℝ) / 2) :=
            Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ (hp i).2
        _ = (n : ℝ) * (1 / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hpAvg_lt : (n : ℝ)⁻¹ * ∑ i : Fin n, p i < 1 / 2 := by
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, p i
          < (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 2)) :=
            mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hn_pos)
        _ = 1 / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    exact mul_pos hsqrt_pos (by linarith)

/-! ### 4. Corollaries 3.3 and 3.4: Sample Complexity Bounds -/

/-- Sample complexity for noiseless 1-bit compressed sensing: for any $\varepsilon \in (0, 1)$,
collecting at least $n \ge (\pi / 2) c^2 \varepsilon^{-2} k \log d$ measurements guarantees
$\|\hat{x} - \bar{x}\|_2 \le \varepsilon$ with probability at least $1 - d^{-10}$. -/
theorem corollary_noiseless_one_bit_cs {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {xbar : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (ha_meas : ∀ i, Measurable (a i))
    (ha_law : ∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (ha_ind : iIndepFun a μ)
    (hy_eq : ∀ i ω, y i ω = signOne ⟪a i ω, xbar⟫)
    (hxbar_norm : ‖xbar‖ = 1) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hsample : (Real.pi / 2) * cMain ^ 2 * ε⁻¹ ^ 2 * k * Real.log d ≤ n) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k - xbar‖ ≤ ε} := by
  have hmodel := generalOneBitModel_noiseless ha_meas ha_law ha_ind hy_eq hn
  have hmain := main_sparse_approx hmodel hxbar_norm hxbar_sparse hsk hn hd
  rw [avgCorrParam_signOne hn] at hmain
  have hε_pos : 0 < ε := hε.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hbound_le :
      (cMain / Real.sqrt (2 / Real.pi)) * Real.sqrt ((k : ℝ) * Real.log d / n) ≤ ε := by
    have hsq :
        ((cMain / Real.sqrt (2 / Real.pi)) * Real.sqrt ((k : ℝ) * Real.log d / n)) ^ 2 ≤
          ε ^ 2 := by
      have h2pi_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
      have hrad_nonneg : 0 ≤ (k : ℝ) * Real.log d / n := by positivity
      rw [mul_pow, div_pow, Real.sq_sqrt h2pi_pos.le, Real.sq_sqrt hrad_nonneg]
      have hlhs :
          cMain ^ 2 / (2 / Real.pi) * ((k : ℝ) * Real.log d / n) =
            ((Real.pi / 2) * cMain ^ 2 * ε⁻¹ ^ 2 * k * Real.log d) * (ε ^ 2 / n) := by
        field_simp [Real.pi_pos.ne', hε_pos.ne', hn_pos.ne']
      rw [hlhs]
      calc ((Real.pi / 2) * cMain ^ 2 * ε⁻¹ ^ 2 * k * Real.log d) * (ε ^ 2 / n)
          ≤ (n : ℝ) * (ε ^ 2 / n) :=
            mul_le_mul_of_nonneg_right hsample (by positivity)
        _ = ε ^ 2 := by field_simp [hn_pos.ne']
    exact le_of_sq_le_sq hsq hε_pos.le
  refine hmain.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  exact hω.trans hbound_le

/-- Sample complexity for noisy 1-bit compressed sensing: under independent sign flips with
probabilities $p_i \in [0, 1/2)$ and average $\bar{p} = \frac{1}{n} \sum_{i=1}^n p_i$, collecting
at least $n \ge (\pi / 2) c^2 ((1 - 2\bar{p})\varepsilon)^{-2} k \log d$ measurements guarantees
$\|\hat{x} - \bar{x}\|_2 \le \varepsilon$ with probability at least $1 - d^{-10}$. -/
theorem corollary_noisy_one_bit_cs {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ξ y : Fin n → Ω → ℝ}
    {p : Fin n → ℝ} {xbar : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (ha_meas : ∀ i, Measurable (a i))
    (ha_law : ∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_sign : ∀ i ω, ξ i ω = 1 ∨ ξ i ω = -1)
    (hp : ∀ i, p i ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hξ_prob : ∀ i, μ.real {ω | ξ i ω = 1} = 1 - p i)
    (hξ_indep_a : ∀ i, IndepFun (ξ i) (a i) μ)
    (hind_samples : iIndepFun (fun i ω ↦ (a i ω, ξ i ω)) μ)
    (hy_eq : ∀ i ω, y i ω = ξ i ω * signOne ⟪a i ω, xbar⟫)
    (hxbar_norm : ‖xbar‖ = 1) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hsample :
      (Real.pi / 2) * cMain ^ 2 *
        ((1 - 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, p i)) * ε)⁻¹ ^ 2 * k * Real.log d ≤ n) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k - xbar‖ ≤ ε} := by
  have hmodel := generalOneBitModel_noisy ha_meas ha_law hξ_meas hξ_sign hp hξ_prob hξ_indep_a
    hind_samples hy_eq hn
  have hmain := main_sparse_approx hmodel hxbar_norm hxbar_sparse hsk hn hd
  let pAvg : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, p i
  have havg := avgCorrParam_noisy hn p
  have hlam_pos : 0 < Real.sqrt (2 / Real.pi) * (1 - 2 * pAvg) := by
    simpa only [pAvg, ← havg] using hmodel.avgCorr_pos
  have hfactor_pos : 0 < 1 - 2 * pAvg := by
    have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) :=
      Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
    exact pos_of_mul_pos_right hlam_pos hsqrt_pos.le
  rw [havg] at hmain
  have hε_pos : 0 < ε := hε.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hbound_le :
      (cMain / (Real.sqrt (2 / Real.pi) * (1 - 2 * pAvg))) *
        Real.sqrt ((k : ℝ) * Real.log d / n) ≤ ε := by
    have hsq :
        ((cMain / (Real.sqrt (2 / Real.pi) * (1 - 2 * pAvg))) *
          Real.sqrt ((k : ℝ) * Real.log d / n)) ^ 2 ≤ ε ^ 2 := by
      have h2pi_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
      have hrad_nonneg : 0 ≤ (k : ℝ) * Real.log d / n := by positivity
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt h2pi_pos.le, Real.sq_sqrt hrad_nonneg]
      have hlhs :
          cMain ^ 2 / (2 / Real.pi * (1 - 2 * pAvg) ^ 2) * ((k : ℝ) * Real.log d / n) =
            ((Real.pi / 2) * cMain ^ 2 * ((1 - 2 * pAvg) * ε)⁻¹ ^ 2 * k * Real.log d) *
              (ε ^ 2 / n) := by
        field_simp [Real.pi_pos.ne', hfactor_pos.ne', hε_pos.ne', hn_pos.ne']
      rw [hlhs]
      calc ((Real.pi / 2) * cMain ^ 2 * ((1 - 2 * pAvg) * ε)⁻¹ ^ 2 * k * Real.log d) *
              (ε ^ 2 / n)
          ≤ (n : ℝ) * (ε ^ 2 / n) :=
            mul_le_mul_of_nonneg_right hsample (by positivity)
        _ = ε ^ 2 := by field_simp [hn_pos.ne']
    exact le_of_sq_le_sq hsq hε_pos.le
  refine hmain.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  exact hω.trans hbound_le

/-! ### 5. Theorem 4.2: Support Recovery -/

/-- Support inclusion guarantee: when the minimum nonzero coordinate magnitude $\bar{x}_{\min}$
exceeds the sparse approximation error bound, the support of $\bar{x}$ is contained in the support
of the one-shot estimator with probability at least $1 - d^{-10}$. -/
theorem support_recovery {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    (hmodel : GeneralOneBitModel μ a y θ xbar)
    (hxbar_norm : ‖xbar‖ = 1) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hmin : (cMain / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n) < minSupportAbs xbar) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | supp xbar ⊆ supp (oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k)} := by
  have hmain := main_sparse_approx hmodel hxbar_norm hxbar_sparse hsk hn hd
  refine hmain.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  exact supp_subset_of_norm_sub_lt_minSupportAbs (lt_of_le_of_lt hω hmin)

/-- Exact support recovery guarantee: when the sparsity $k = s$ is known and $\bar{x}_{\min}$
exceeds the estimation error bound, the one-shot estimator recovers the exact support
$\mathrm{supp}(\hat{x}) = \mathrm{supp}(\bar{x})$ with probability at least $1 - d^{-10}$. -/
theorem exact_support_recovery {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    (hmodel : GeneralOneBitModel μ a y θ xbar)
    (hxbar_norm : ‖xbar‖ = 1) (hxbar_sparse : l0Norm xbar = s)
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hmin : (cMain / avgCorrParam θ) * Real.sqrt ((s : ℝ) * Real.log d / n) < minSupportAbs xbar) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | supp (oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) s) = supp xbar} := by
  have hmain := main_sparse_approx hmodel hxbar_norm hxbar_sparse le_rfl hn hd
  refine hmain.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  have hl0 : l0Norm (oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) s) ≤ l0Norm xbar := by
    rw [hxbar_sparse]
    exact l0Norm_oneShotEstimator_le _ _ s
  exact supp_eq_of_norm_sub_lt_minSupportAbs_of_l0Norm_le (lt_of_le_of_lt hω hmin) hl0

/-- Joint-hypothesis non-vacuity witness for `corollary_noisy_one_bit_cs`: for every dimension
$d \ge 1$, unit $s$-sparse signal $\bar{x}$, $s \le k$, accuracy $\varepsilon \in (0, 1)$, and
sign-flip probability $p_0 \in [0, 1/2)$, there exists $n \ge 1$ such that the canonical product
space $\Omega = (\mathbb{R}^d \times \mathrm{Bool})^n$ with independent standard Gaussian sensing
vectors and Bernoulli($1 - p_0$) sign flips satisfies all hypotheses and the conclusion of
`corollary_noisy_one_bit_cs`. -/
theorem exists_noisy_one_bit_cs {d s k : ℕ} (hd : 1 ≤ d)
    {xbar : EuclideanSpace ℝ (Fin d)} (hxbar_norm : ‖xbar‖ = 1) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s ≤ k) {ε p0 : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hp0 : p0 ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    ∃ (n : ℕ) (_ : 1 ≤ n),
      let νb : Measure Bool :=
        ENNReal.ofReal (1 - p0) • Measure.dirac true + ENNReal.ofReal p0 • Measure.dirac false
      let ν : Measure (EuclideanSpace ℝ (Fin d) × Bool) :=
        (stdGaussian (EuclideanSpace ℝ (Fin d))).prod νb
      let Ω := Fin n → EuclideanSpace ℝ (Fin d) × Bool
      let μ : Measure Ω := Measure.pi (fun _ : Fin n ↦ ν)
      let a : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ (ω i).1
      let ξ : Fin n → Ω → ℝ := fun i ω ↦ if (ω i).2 then 1 else -1
      let y : Fin n → Ω → ℝ := fun i ω ↦ ξ i ω * signOne ⟪a i ω, xbar⟫
      (Real.pi / 2) * cMain ^ 2 *
          ((1 - 2 * ((n : ℝ)⁻¹ * ∑ _i : Fin n, p0)) * ε)⁻¹ ^ 2 * k * Real.log d ≤ n ∧
      1 - (d : ℝ) ^ (-10 : ℤ) ≤
        μ.real {ω | ‖oneShotEstimator (fun i ↦ a i ω) (fun i ↦ y i ω) k - xbar‖ ≤ ε} := by
  let B : ℝ := (Real.pi / 2) * cMain ^ 2 * ((1 - 2 * p0) * ε)⁻¹ ^ 2 * k * Real.log d
  obtain ⟨n0, hn0⟩ := exists_nat_gt B
  let n : ℕ := max n0 1
  have hn1 : 1 ≤ n := le_max_right n0 1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have havg_p : (n : ℝ)⁻¹ * ∑ _i : Fin n, p0 = p0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  have hsample :
      (Real.pi / 2) * cMain ^ 2 *
        ((1 - 2 * ((n : ℝ)⁻¹ * ∑ _i : Fin n, p0)) * ε)⁻¹ ^ 2 * k * Real.log d ≤ n := by
    rw [havg_p]
    exact le_trans hn0.le (by exact_mod_cast le_max_left n0 1)
  refine ⟨n, hn1, hsample, ?_⟩
  let νb : Measure Bool :=
    ENNReal.ofReal (1 - p0) • Measure.dirac true + ENNReal.ofReal p0 • Measure.dirac false
  have hνb_prob : IsProbabilityMeasure νb := by
    refine ⟨?_⟩
    have h1 : 0 ≤ 1 - p0 := by linarith [hp0.2]
    have hadd : ENNReal.ofReal (1 - p0) + ENNReal.ofReal p0 = 1 := by
      rw [← ENNReal.ofReal_add h1 hp0.1]
      norm_num
    simpa [νb] using hadd
  let ν : Measure (EuclideanSpace ℝ (Fin d) × Bool) :=
    (stdGaussian (EuclideanSpace ℝ (Fin d))).prod νb
  let Ω := Fin n → EuclideanSpace ℝ (Fin d) × Bool
  let μ : Measure Ω := Measure.pi (fun _ : Fin n ↦ ν)
  let a : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ (ω i).1
  let fξ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ξ : Fin n → Ω → ℝ := fun i ω ↦ fξ (ω i).2
  let y : Fin n → Ω → ℝ := fun i ω ↦ ξ i ω * signOne ⟪a i ω, xbar⟫
  have hfξ_meas : Measurable fξ := measurable_of_finite fξ
  have heval : ∀ i : Fin n, HasLaw (fun ω : Ω ↦ ω i) ν μ := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw
  have ha_meas : ∀ i : Fin n, Measurable (a i) := fun i ↦
    measurable_fst.comp (measurable_pi_apply i)
  have hξ_meas : ∀ i : Fin n, Measurable (ξ i) := fun i ↦
    hfξ_meas.comp (measurable_snd.comp (measurable_pi_apply i))
  have ha_law : ∀ i : Fin n, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ := fun i ↦
    MeasureTheory.measurePreserving_fst.hasLaw.fun_comp (heval i)
  have hb_law : ∀ i : Fin n, HasLaw (fun ω : Ω ↦ (ω i).2) νb μ := fun i ↦
    MeasureTheory.measurePreserving_snd.hasLaw.fun_comp (heval i)
  have hξ_sign : ∀ i ω, ξ i ω = 1 ∨ ξ i ω = -1 := fun i ω ↦ by
    cases h : (ω i).2 <;> simp [ξ, fξ, h]
  have hξ_prob : ∀ i : Fin n, μ.real {ω | ξ i ω = 1} = 1 - p0 := by
    intro i
    have hpre : {ω : Ω | ξ i ω = 1} = {ω : Ω | (ω i).2 = true} := by
      ext ω
      cases h : (ω i).2 <;> simp [ξ, fξ, h]
      norm_num
    rw [hpre]
    have hmeq : μ {ω : Ω | (ω i).2 = true} = νb {true} :=
      (hb_law i).measure_eq (measurableSet_singleton true)
    have h1 : 0 ≤ 1 - p0 := by linarith [hp0.2]
    have hνb_true : νb {true} = ENNReal.ofReal (1 - p0) := by
      simp [νb]
    rw [Measure.real, hmeq, hνb_true, ENNReal.toReal_ofReal h1]
  have hξ_indep_a : ∀ i : Fin n, IndepFun (ξ i) (a i) μ := by
    intro i
    have hind_ab : IndepFun (a i) (fun ω : Ω ↦ (ω i).2) μ :=
      (indepFun_iff_hasLaw_prodMk_prod (ha_law i) (hb_law i)).mpr (heval i)
    exact (hind_ab.symm).comp hfξ_meas measurable_id
  have hind_samples : iIndepFun (fun i ω ↦ (a i ω, ξ i ω)) μ := by
    have hpi : iIndepFun (fun i (ω : Ω) ↦ ω i) μ :=
      iIndepFun_pi (fun _ : Fin n ↦ aemeasurable_id)
    exact hpi.comp (fun _ p ↦ (p.1, fξ p.2))
      (fun _ ↦ measurable_fst.prodMk (hfξ_meas.comp measurable_snd))
  exact corollary_noisy_one_bit_cs ha_meas ha_law hξ_meas hξ_sign (fun _ ↦ hp0) hξ_prob
    hξ_indep_a hind_samples (fun _ _ ↦ rfl) hxbar_norm hxbar_sparse hsk hn1 hd hε hsample

end Papers.arxiv_2007_03641
