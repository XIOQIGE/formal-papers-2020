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

public import Papers.arxiv_2007_03641.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Moments, Expectation Identities, and $\ell_\infty$ Concentration

This module proves the probabilistic foundations for Jie Shen,
*One-Bit Compressed Sensing via One-Shot Hard Thresholding* (`arXiv:2007.03641v1`):

1. The standard normal first absolute moment $\mathbb{E}_{g \sim N(0,1)}[|g|] = \sqrt{2/\pi}$
   and correlation parameters for noiseless and noisy 1-bit link functions (Sections 3.1–3.2).
2. Linear projections, orthogonality-induced independence, and almost-sure non-vanishing of the
   correlation vector $A^\top y$ for standard multivariate Gaussian sensing vectors.
3. Lemma 3.5 (`lem:mean`): $\mathbb{E}[y_i a_i] = \lambda_i \bar{x}$.
4. Elementary sub-Gaussian MGF bound for centered sign-flipped standard normal random variables.
5. Lemma 3.6 (`lem:inf norm`): high-probability $\ell_\infty$-norm concentration of
   $\frac{1}{n} A^\top y - \lambda \bar{x}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2007_03641

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace NNReal

/-! ### 1. Standard Gaussian First Absolute Moment -/

private lemma hasDerivAt_neg_exp_neg_sq_div_two (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    convert (hp.neg.div_const 2) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (Real.exp (-x ^ 2 / 2) * (-x)) x :=
    h1.exp
  convert h2.neg using 1
  ring

private lemma tendsto_neg_exp_neg_sq_div_two :
    Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hneg : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot := by
    have := tendsto_neg_atTop_atBot.comp hsq
    simpa only [Function.comp_def, neg_div] using this
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  simpa using hexp.neg

private lemma integral_Ioi_mul_exp_neg_sq_div_two :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ ↦ hasDerivAt_neg_exp_neg_sq_div_two x)
    (fun _ hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_nonneg _))
    tendsto_neg_exp_neg_sq_div_two
  simpa using h

private lemma integrableOn_Ioi_mul_exp_neg_sq_div_two :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ ↦ hasDerivAt_neg_exp_neg_sq_div_two x)
    (fun _ hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_nonneg _))
    tendsto_neg_exp_neg_sq_div_two

/-- The first absolute moment of a standard normal random variable equals $\sqrt{2/\pi}$. -/
theorem integral_abs_gaussianReal_zero_one :
    ∫ g : ℝ, |g| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| = c * (|x| * Real.exp (-x ^ 2 / 2)) := by
    intro x
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, c]
    ring
  simp_rw [hpdf]
  rw [integral_const_mul]
  have hf_Ioi : IntegrableOn (fun x : ℝ ↦ |x| * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) := by
    refine integrableOn_Ioi_mul_exp_neg_sq_div_two.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have hf_Iic : IntegrableOn (fun x : ℝ ↦ |x| * Real.exp (-x ^ 2 / 2)) (Set.Iic 0) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
      ext x; simp
    have hIci : IntegrableOn (fun x : ℝ ↦ |x| * Real.exp (-x ^ 2 / 2)) (Set.Ici 0) := by
      rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Set.Iic 0) (f := fun x : ℝ ↦ |x| * Real.exp (-x ^ 2 / 2))).mp
    refine h1 ?_
    rw [hpre]
    simpa only [Function.comp_def, abs_neg, neg_sq] using hIci
  rw [← intervalIntegral.integral_Iic_add_Ioi hf_Iic hf_Ioi]
  have hIic_eq :
      ∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) =
        ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ ↦ |x| * Real.exp (-x ^ 2 / 2))
    simp only [neg_zero, abs_neg, neg_sq] at h
    exact h.symm
  have hIoi_eq : ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← integral_Ioi_mul_exp_neg_sq_div_two]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_of_pos hx]
  rw [hIic_eq, hIoi_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hmul : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    have h4 : (2 / Real.pi) * (2 * Real.pi) = 2 ^ 2 := by field_simp
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hc_eq : c * (1 + 1) = 2 / Real.sqrt (2 * Real.pi) := by
    simp only [c]; ring
  rw [hc_eq, div_eq_iff hsqrt_pos.ne', hmul]

/-- The correlation parameter of the noiseless binary sign link equals $\sqrt{2/\pi}$. -/
theorem corrParam_signOne : corrParam signOne = Real.sqrt (2 / Real.pi) := by
  rw [corrParam_def]
  simp only [mul_signOne]
  exact integral_abs_gaussianReal_zero_one

/-- The correlation parameter of a scaled binary sign link $g \mapsto c\,\mathrm{sign}(g)$ equals
$c \sqrt{2/\pi}$. -/
theorem corrParam_const_mul_signOne (c : ℝ) :
    corrParam (fun g ↦ c * signOne g) = c * Real.sqrt (2 / Real.pi) := by
  rw [corrParam_def]
  have h : (fun g : ℝ ↦ g * (c * signOne g)) = fun g : ℝ ↦ c * |g| := by
    ext g
    calc g * (c * signOne g) = c * (g * signOne g) := by ring
      _ = c * |g| := by rw [mul_signOne]
  rw [h, integral_const_mul, integral_abs_gaussianReal_zero_one]

/-! ### 2. Standard Multivariate Gaussian Projections and Orthogonality -/

private lemma hasLaw_inner_of_stdGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫)
      (gaussianReal 0 (‖u‖₊ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) u
  have hL_apply : ∀ x : EuclideanSpace ℝ (Fin d), L x = ⟪x, u⟫ := fun x ↦ by
    simp only [L, InnerProductSpace.toDual_apply_apply]
    exact real_inner_comm x u
  have hL_norm : ‖L‖ = ‖u‖ := by
    simp [L]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) := by
    simpa only [← hL_apply] using L.continuous.measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) = ⇑L := by
    ext x; exact (hL_apply x).symm
  rw [hfun]
  have : IsFiniteMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).map L) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_map_eq_charFunDual_smul, charFunDual_stdGaussian, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, norm_smul, Real.norm_eq_abs,
    hL_norm, NNReal.coe_pow, coe_nnNorm]
  congr 1
  push_cast
  have habs : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    norm_cast
    exact sq_abs t
  calc -((((|t| : ℝ) : ℂ) * (‖u‖ : ℂ)) ^ 2) / 2
      = -(((|t| : ℝ) : ℂ) ^ 2 * (‖u‖ : ℂ) ^ 2) / 2 := by ring
    _ = -((t : ℂ) ^ 2 * (‖u‖ : ℂ) ^ 2) / 2 := by rw [habs]
    _ = -((‖u‖ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) := by ring

/-- Any linear projection $\langle a, u \rangle$ of a standard Gaussian vector $a \sim N(0, I_d)$
has law $N(0, \|u\|_2^2)$. -/
theorem hasLaw_inner_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω ↦ ⟪a ω, u⟫) (gaussianReal 0 (‖u‖₊ ^ 2)) μ :=
  (hasLaw_inner_of_stdGaussian u).fun_comp ha

/-- Any unit-direction projection $\langle a, u \rangle$ ($\|u\|_2 = 1$) of a standard Gaussian
vector $a \sim N(0, I_d)$ is standard normal $N(0, 1)$. -/
theorem hasLaw_inner_stdGaussian_of_norm_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    HasLaw (fun ω ↦ ⟪a ω, u⟫) (gaussianReal 0 1) μ := by
  have h := hasLaw_inner_stdGaussian ha u
  have hv : ‖u‖₊ ^ 2 = 1 := by
    ext; simp [hu]
  rwa [hv] at h

/-- Each coordinate $a_j$ of a standard Gaussian vector $a \sim N(0, I_d)$ is standard normal
$N(0, 1)$. -/
theorem hasLaw_coord_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin d))) μ) (j : Fin d) :
    HasLaw (fun ω ↦ a ω j) (gaussianReal 0 1) μ := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_inner : ∀ ω, ⟪a ω, e⟫ = a ω j := fun ω ↦ by
    simp [e, EuclideanSpace.inner_single_right]
  simpa only [he_inner] using hasLaw_inner_stdGaussian_of_norm_eq_one ha he_norm

/-- Orthogonal projections $\langle a, u \rangle$ and $\langle a, v \rangle$ ($\langle u, v \rangle
= 0$) of a standard Gaussian vector $a \sim N(0, I_d)$ are independent. -/
theorem indepFun_inner_stdGaussian_of_inner_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    {u v : EuclideanSpace ℝ (Fin d)} (huv : ⟪u, v⟫ = 0) :
    IndepFun (fun ω ↦ ⟪a ω, u⟫) (fun ω ↦ ⟪a ω, v⟫) μ := by
  by_cases hu : u = 0
  · subst hu
    simpa only [inner_zero_right] using indepFun_const_left (0 : ℝ) (fun ω ↦ ⟪a ω, v⟫)
  by_cases hv : v = 0
  · subst hv
    simpa only [inner_zero_right] using indepFun_const_right (fun ω ↦ ⟪a ω, u⟫) (0 : ℝ)
  let u' : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
  let v' : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu'_norm : ‖u'‖ = 1 := by
    simp [u', norm_smul, inv_mul_cancel₀ hu_pos.ne']
  have hv'_norm : ‖v'‖ = 1 := by
    simp [v', norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have huv' : ⟪u', v'⟫ = 0 := by
    simp [u', v', inner_smul_left, inner_smul_right, huv]
  have hne' : u' ≠ v' := by
    intro h
    rw [h] at huv'
    rw [real_inner_self_eq_norm_sq, hv'_norm, one_pow] at huv'
    norm_num at huv'
  let S : Finset (EuclideanSpace ℝ (Fin d)) := {u', v'}
  have horth : Orthonormal ℝ ((↑) : S → EuclideanSpace ℝ (Fin d)) := by
    rw [orthonormal_iff_ite]
    intro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [hu'_norm]
    · simp [huv', hne']
    · rw [real_inner_comm]
      simp [huv', hne'.symm]
    · simp [hv'_norm]
  obtain ⟨U, b, hSU, hb⟩ := horth.exists_orthonormalBasis_extension
  let iu : U := ⟨u', hSU (by simp [S])⟩
  let iv : U := ⟨v', hSU (by simp [S])⟩
  have hiuv : iu ≠ iv := fun h ↦ hne' (congrArg Subtype.val h)
  have hbu : b iu = u' := by rw [hb]
  have hbv : b iv = v' := by rw [hb]
  let ν : Measure (U → ℝ) := Measure.pi (fun _ : U ↦ gaussianReal 0 1)
  let φ : (U → ℝ) → EuclideanSpace ℝ (Fin d) := fun x ↦ ∑ i : U, x i • b i
  have hφ_meas : Measurable φ :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).smul measurable_const
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) = ν.map φ :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hφ_inner : ∀ (x : U → ℝ) (i : U), ⟪φ x, b i⟫ = x i := by
    intro x i
    simp only [φ, sum_inner, real_inner_smul_left]
    rw [Finset.sum_eq_single i]
    · rw [orthonormal_iff_ite.mp b.orthonormal i i]; simp
    · intro j _ hji
      rw [orthonormal_iff_ite.mp b.orthonormal j i]
      simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hindep_ν : IndepFun (fun x : U → ℝ ↦ x iu) (fun x : U → ℝ ↦ x iv) ν :=
    (iIndepFun_pi (fun _ : U ↦ aemeasurable_id)).indepFun hiuv
  have hlaw_iu : HasLaw (fun x : U → ℝ ↦ x iu) (gaussianReal 0 1) ν :=
    (MeasureTheory.measurePreserving_eval (fun _ : U ↦ gaussianReal 0 1) iu).hasLaw
  have hlaw_iv : HasLaw (fun x : U → ℝ ↦ x iv) (gaussianReal 0 1) ν :=
    (MeasureTheory.measurePreserving_eval (fun _ : U ↦ gaussianReal 0 1) iv).hasLaw
  have hlaw_prod_ν :
      HasLaw (fun x : U → ℝ ↦ (x iu, x iv))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ν :=
    (indepFun_iff_hasLaw_prodMk_prod hlaw_iu hlaw_iv).mp hindep_ν
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ × ℝ := fun z ↦ (⟪z, u'⟫, ⟪z, v'⟫)
  have hψ_meas : Measurable ψ :=
    (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.prodMk
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable
  have hψφ : ψ ∘ φ = fun x : U → ℝ ↦ (x iu, x iv) := by
    ext x
    · simp only [Function.comp_def, ψ, ← hbu, hφ_inner]
    · simp only [Function.comp_def, ψ, ← hbv, hφ_inner]
  have hlaw_prod_std :
      HasLaw ψ ((gaussianReal 0 1).prod (gaussianReal 0 1))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨hψ_meas.aemeasurable, ?_⟩
    rw [hstd, Measure.map_map hψ_meas hφ_meas, hψφ]
    exact hlaw_prod_ν.map_eq
  have hlaw_prod_μ :
      HasLaw (fun ω ↦ (⟪a ω, u'⟫, ⟪a ω, v'⟫))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) μ :=
    hlaw_prod_std.fun_comp ha
  have hindep' : IndepFun (fun ω ↦ ⟪a ω, u'⟫) (fun ω ↦ ⟪a ω, v'⟫) μ :=
    (indepFun_iff_hasLaw_prodMk_prod
      (hasLaw_inner_stdGaussian_of_norm_eq_one ha hu'_norm)
      (hasLaw_inner_stdGaussian_of_norm_eq_one ha hv'_norm)).mpr hlaw_prod_μ
  have hcomp := hindep'.comp (measurable_const_mul ‖u‖) (measurable_const_mul ‖v‖)
  have hfu : ((‖u‖ * ·) ∘ fun ω ↦ ⟪a ω, u'⟫) = fun ω ↦ ⟪a ω, u⟫ := by
    ext ω
    simp only [Function.comp_def, u', inner_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
  have hfv : ((‖v‖ * ·) ∘ fun ω ↦ ⟪a ω, v'⟫) = fun ω ↦ ⟪a ω, v⟫ := by
    ext ω
    simp only [Function.comp_def, v', inner_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
  rwa [hfu, hfv] at hcomp

/-- The sum of $n$ independent standard normal random variables has law $N(0, n)$. -/
lemma hasLaw_sum_gaussianReal_zero_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) (hind : iIndepFun X μ) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω) (gaussianReal 0 (n : ℝ≥0)) μ := by
  have hm : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hX i).aemeasurable
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hm i
  refine ⟨hsum_meas, ?_⟩
  have : IsFiniteMeasure (μ.map (fun ω ↦ ∑ i : Fin n, X i ω)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun ?_
  ext t
  have hfun : (fun ω ↦ ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i := by
    ext ω; simp
  rw [hfun]
  have hcf := congrFun (hind.charFun_map_sum_eq_prod hm) t
  rw [hcf]
  simp only [Finset.prod_apply, charFun_gaussianReal]
  have hprod :
      ∏ i : Fin n, charFun (μ.map (X i)) t =
        ∏ _i : Fin n, Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(hX i).map_eq, charFun_gaussianReal]
    simp [neg_div]
  rw [hprod, ← Complex.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_natCast]
  congr 1
  push_cast
  ring

/-- For independent standard Gaussian sensing vectors and arbitrary binary signs
$y_i \in \{-1, 1\}$, the correlation vector $A^\top y = \sum_{i=1}^n y_i a_i$ is almost surely
nonzero whenever $n \ge 1$ and $d \ge 1$. -/
theorem ae_correlationVec_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (ha : ∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (hind : iIndepFun a μ)
    {y : Fin n → Ω → ℝ} (hy : ∀ i ω, y i ω = 1 ∨ y i ω = -1) :
    ∀ᵐ ω ∂μ, correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) ≠ 0 := by
  classical
  let j₀ : Fin d := ⟨0, by omega⟩
  rw [ae_iff]
  simp only [not_not]
  have hsub :
      {ω | correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) = 0} ⊆
        ⋃ σ : Fin n → Bool,
          {ω | ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * a i ω j₀ = 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    refine ⟨fun i ↦ decide (y i ω = 1), ?_⟩
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j₀) hω
    simp only [correlationVec_apply, PiLp.zero_apply] at hcoord
    rw [← hcoord]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hy i ω with h1 | h2
    · simp [h1]
    · rw [h2]; split_ifs with h
      · simp [h2] at h; norm_num at h
      · ring
  refine measure_mono_null hsub (measure_iUnion_null fun σ ↦ ?_)
  let s : Fin n → ℝ := fun i ↦ if σ i then (1 : ℝ) else -1
  let X : Fin n → Ω → ℝ := fun i ω ↦ s i * a i ω j₀
  have hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ := by
    intro i
    have hcoord := hasLaw_coord_stdGaussian (ha i) j₀
    have hmul := gaussianReal_const_mul hcoord (s i)
    convert hmul using 2
    · ring
    · ext
      by_cases hσ : σ i <;> simp [s, hσ]
  have hX_ind : iIndepFun X μ :=
    hind.comp (fun i (v : EuclideanSpace ℝ (Fin d)) ↦ s i * v j₀)
      (fun i ↦ measurable_const.mul ((PiLp.continuous_apply 2 _ j₀).measurable))
  have hsum_law := hasLaw_sum_gaussianReal_zero_one hX_law hX_ind
  have hn_ne : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : NullSingletonClass (gaussianReal 0 (n : ℝ≥0)) :=
    nullSingletonClass_gaussianReal hn_ne
  have hmeas_zero : MeasurableSet ({x : ℝ | x = 0}) := measurableSet_singleton (0 : ℝ)
  have hmeq := hsum_law.measure_eq hmeas_zero
  simpa only [X, Set.ofPred_eq_eq_singleton, measure_singleton] using hmeq

/-! ### 3. Expectation Identity (Lemma 3.5) -/

private lemma integrable_stdGaussian_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha_meas : Measurable a)
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin d))) μ) :
    Integrable a μ := by
  have hcoord : ∀ j : Fin d, Integrable (fun ω ↦ |a ω j|) μ := fun j ↦
    ((hasLaw_coord_stdGaussian ha j).integrable
      ((memLp_id_gaussianReal 1).integrable le_rfl)).norm
  have hsum : Integrable (fun ω ↦ ∑ j : Fin d, |a ω j|) μ := by
    suffices ∀ s : Finset (Fin d), Integrable (fun ω ↦ ∑ j ∈ s, |a ω j|) μ from this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hjs ih =>
      exact ((hcoord j).add ih).congr
        (Filter.Eventually.of_forall fun ω ↦ (Finset.sum_cons (s := s) (a := j)
          (f := fun k ↦ |a ω k|) hjs).symm)
  refine hsum.mono' ha_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hle : ‖a ω‖ ≤ ∑ j : Fin d, |a ω j| := by
    have hsq : ‖a ω‖ ^ 2 ≤ (∑ j : Fin d, |a ω j|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j : Fin d, (a ω j) ^ 2
          = ∑ j : Fin d, |a ω j| ^ 2 := by simp [sq_abs]
        _ ≤ (∑ j : Fin d, |a ω j|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
    exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  exact hle

private lemma inner_integral_smul_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {xbar : EuclideanSpace ℝ (Fin d)}
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha_meas : Measurable a)
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    {y : Ω → ℝ} (hy_meas : Measurable y) (hy : ∀ ω, y ω = 1 ∨ y ω = -1)
    {θ : ℝ → ℝ}
    (hcond : μ[y | MeasurableSpace.comap a inferInstance] =ᵐ[μ] fun ω ↦ θ ⟪a ω, xbar⟫)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, ∫ ω, y ω • a ω ∂μ⟫ = ∫ ω, ⟪a ω, v⟫ * θ ⟪a ω, xbar⟫ ∂μ := by
  have hy_abs : ∀ ω, |y ω| = 1 := fun ω ↦ by
    rcases hy ω with h | h <;> simp [h]
  have hint_ya : Integrable (fun ω ↦ y ω • a ω) μ := by
    refine (integrable_stdGaussian_of_hasLaw ha_meas ha).mono
      (hy_meas.smul ha_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [norm_smul, hy_abs ω]
  have hint_inner : Integrable (fun ω ↦ ⟪a ω, v⟫) μ :=
    (hasLaw_inner_stdGaussian ha v).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hint_mul : Integrable (fun ω ↦ ⟪a ω, v⟫ * y ω) μ := by
    refine hint_inner.mono
      (((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp
        ha_meas).mul hy_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Real.norm_eq_abs, hy_abs ω]
  have hint_y : Integrable y μ :=
    Integrable.of_bound hy_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs, hy_abs ω])
  let m : MeasurableSpace Ω := MeasurableSpace.comap a inferInstance
  have hm : m ≤ mΩ := ha_meas.comap_le
  have hsm_inner : StronglyMeasurable[m] (fun ω ↦ ⟪a ω, v⟫) :=
    ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  calc ⟪v, ∫ ω, y ω • a ω ∂μ⟫
      = ∫ ω, ⟪v, y ω • a ω⟫ ∂μ := (integral_inner hint_ya v).symm
    _ = ∫ ω, ⟪a ω, v⟫ * y ω ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [real_inner_smul_right, real_inner_comm v (a ω), mul_comm]
    _ = ∫ ω, (μ[fun ω ↦ ⟪a ω, v⟫ * y ω | m]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, ⟪a ω, v⟫ * (μ[y | m]) ω ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hsm_inner hint_mul hint_y)
    _ = ∫ ω, ⟪a ω, v⟫ * θ ⟪a ω, xbar⟫ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hcond] with ω hω
        rw [hω]

/-- Expectation identity: under the general 1-bit observation model with standard Gaussian sensing
vector $a \sim N(0, I_d)$ and unit signal $\|\bar{x}\|_2 = 1$, the expected correlation vector
equals $\lambda \bar{x}$. -/
theorem integral_smul_eq_corrParam_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {xbar : EuclideanSpace ℝ (Fin d)} (hxbar : ‖xbar‖ = 1)
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha_meas : Measurable a)
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    {y : Ω → ℝ} (hy_meas : Measurable y) (hy : ∀ ω, y ω = 1 ∨ y ω = -1)
    {θ : ℝ → ℝ} (hθ_meas : Measurable θ)
    (hcond : μ[y | MeasurableSpace.comap a inferInstance] =ᵐ[μ] fun ω ↦ θ ⟪a ω, xbar⟫) :
    ∫ ω, y ω • a ω ∂μ = corrParam θ • xbar := by
  have hxbar_part : ⟪xbar, ∫ ω, y ω • a ω ∂μ⟫ = corrParam θ := by
    rw [inner_integral_smul_eq ha_meas ha hy_meas hy hcond xbar]
    have hlaw := hasLaw_inner_stdGaussian_of_norm_eq_one ha hxbar
    have hf : AEStronglyMeasurable (fun g : ℝ ↦ g * θ g) (gaussianReal 0 1) :=
      (measurable_id.mul hθ_meas).aestronglyMeasurable
    have hcomp := hlaw.integral_comp hf
    simpa only [Function.comp_def, corrParam_def] using hcomp
  have horth_part : ∀ w : EuclideanSpace ℝ (Fin d), ⟪xbar, w⟫ = 0 →
      ⟪w, ∫ ω, y ω • a ω ∂μ⟫ = 0 := by
    intro w hw
    rw [inner_integral_smul_eq ha_meas ha hy_meas hy hcond w]
    have hind_raw : IndepFun (fun ω ↦ ⟪a ω, w⟫) (fun ω ↦ ⟪a ω, xbar⟫) μ :=
      indepFun_inner_stdGaussian_of_inner_eq_zero ha (by rw [real_inner_comm]; exact hw)
    have hind : IndepFun (fun ω ↦ ⟪a ω, w⟫) (fun ω ↦ θ ⟪a ω, xbar⟫) μ :=
      hind_raw.comp measurable_id hθ_meas
    have hm1 : AEStronglyMeasurable (fun ω ↦ ⟪a ω, w⟫) μ :=
      ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp
        ha_meas).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ θ ⟪a ω, xbar⟫) μ :=
      (hθ_meas.comp ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp
        ha_meas)).aestronglyMeasurable
    have hmul := hind.integral_mul_eq_mul_integral hm1 hm2
    have hmean_w : ∫ ω, ⟪a ω, w⟫ ∂μ = 0 := by
      have hlaw_w := hasLaw_inner_stdGaussian ha w
      rw [hlaw_w.integral_eq, integral_id_gaussianReal]
    simpa only [Pi.mul_apply, hmean_w, zero_mul] using hmul
  refine ext_inner_left ℝ fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin d) := v - ⟪xbar, v⟫ • xbar
  have hw : ⟪xbar, w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hxbar]
    ring
  have hv_eq : v = ⟪xbar, v⟫ • xbar + w := by
    simp only [w]; abel
  conv_lhs => rw [hv_eq]
  rw [inner_add_left, real_inner_smul_left, hxbar_part, horth_part w hw, add_zero,
    real_inner_smul_right, real_inner_comm v xbar, mul_comm]

/-- Coordinatewise expectation identity $\mathbb{E}[a_j y] = \lambda \bar{x}_j$. -/
theorem integral_mul_coord_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {xbar : EuclideanSpace ℝ (Fin d)} (hxbar : ‖xbar‖ = 1)
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha_meas : Measurable a)
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    {y : Ω → ℝ} (hy_meas : Measurable y) (hy : ∀ ω, y ω = 1 ∨ y ω = -1)
    {θ : ℝ → ℝ} (hθ_meas : Measurable θ)
    (hcond : μ[y | MeasurableSpace.comap a inferInstance] =ᵐ[μ] fun ω ↦ θ ⟪a ω, xbar⟫)
    (j : Fin d) :
    ∫ ω, a ω j * y ω ∂μ = corrParam θ * xbar j := by
  have hy_abs : ∀ ω, |y ω| = 1 := fun ω ↦ by
    rcases hy ω with h | h <;> simp [h]
  have hint_ya : Integrable (fun ω ↦ y ω • a ω) μ := by
    refine (integrable_stdGaussian_of_hasLaw ha_meas ha).mono
      (hy_meas.smul ha_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [norm_smul, hy_abs ω]
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hvec := integral_smul_eq_corrParam_smul hxbar ha_meas ha hy_meas hy hθ_meas hcond
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪e, v⟫) hvec
  rw [← integral_inner hint_ya e] at h1
  have hlhs : (∫ ω, ⟪e, y ω • a ω⟫ ∂μ) = ∫ ω, a ω j * y ω ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [real_inner_smul_right, real_inner_comm (a ω) e, mul_comm]
    simp [e, EuclideanSpace.inner_single_right]
  have hrhs : ⟪e, corrParam θ • xbar⟫ = corrParam θ * xbar j := by
    rw [real_inner_smul_right, real_inner_comm xbar e]
    simp [e, EuclideanSpace.inner_single_right]
  rwa [hlhs, hrhs] at h1

/-! ### 4. Sub-Gaussian MGF of Centered Sign-Flipped Standard Normal -/

/-- Explicit variance proxy constant for a centered random variable with $|X| = |G|$ where
$G \sim N(0, 1)$. -/
def subgaussianSignConst : ℝ≥0 := 324

lemma subgaussianSignConst_def : subgaussianSignConst = 324 := by rfl

private lemma exp_le_one_add_add_half_sq_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 / 2 - Real.exp x
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (1 + x - Real.exp x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      convert hp.div_const 2 using 1
      ring
    exact (h1.add h2).sub (Real.hasDerivAt_exp x)
  have hanti : Antitone h := by
    refine antitone_of_deriv_nonpos (fun x ↦ (hh_deriv x).differentiableAt) (fun x ↦ ?_)
    rw [(hh_deriv x).deriv]
    linarith [Real.add_one_le_exp x]
  have h0 : h 0 ≤ h u := hanti hu
  simp only [h, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, Real.exp_zero, sub_self] at h0
  linarith

private lemma exp_le_one_add_add_half_sq_mul_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp u := by
  let g : ℝ → ℝ := fun x ↦ 1 + (x + x ^ 2 / 2 - 1) * Real.exp x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((2 * x + x ^ 2 / 2) * Real.exp x) x := fun x ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2 - 1) (1 + x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1
        ring
      exact ((hasDerivAt_id x).add hsq).sub_const 1
    have hmul := hp.mul (Real.hasDerivAt_exp x)
    convert hmul.const_add 1 using 1
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hg_deriv x).deriv]
    have hx_nonneg : 0 ≤ x := le_of_lt hx
    positivity
  have hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x := fun x hx ↦ by
    have h0 := hg_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
    simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, zero_sub, Real.exp_zero,
      mul_one, add_neg_cancel] at h0
    exact h0
  let f : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 / 2 * Real.exp x - Real.exp x
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (g x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * Real.exp t)
        (x * Real.exp x + x ^ 2 / 2 * Real.exp x) x :=
      hsq.mul (Real.hasDerivAt_exp x)
    convert (h1.add h2).sub (Real.hasDerivAt_exp x) using 1
    simp only [g]
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hf_deriv x).deriv]
    exact hg_nonneg x (le_of_lt hx)
  have h0 := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  simp only [f, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, zero_mul, Real.exp_zero,
    sub_self] at h0
  linarith

private lemma exp_le_one_add_add_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    exact exp_le_one_add_add_half_sq_mul_exp_of_nonneg hu
  · have hle : u ≤ 0 := le_of_not_ge hu
    have h1 := exp_le_one_add_add_half_sq_of_nonpos hle
    have h2 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    have h3 : u ^ 2 / 2 ≤ u ^ 2 / 2 * Real.exp |u| := by
      nlinarith [sq_nonneg u]
    linarith

private lemma half_sq_le_exp_abs (w : ℝ) : w ^ 2 / 2 ≤ Real.exp |w| := by
  have h := Real.sum_le_exp_of_nonneg (abs_nonneg w) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add, sq_abs] at h
  linarith [abs_nonneg w]

private lemma integrable_exp_mul_abs_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) μ) (s : ℝ) :
    Integrable (fun ω ↦ Real.exp (s * |G ω|)) μ := by
  have hint1 : Integrable (fun ω ↦ Real.exp (s * G ω)) μ :=
    hG.integrable_comp (integrable_exp_mul_gaussianReal s)
  have hint2 : Integrable (fun ω ↦ Real.exp ((-s) * G ω)) μ :=
    hG.integrable_comp (integrable_exp_mul_gaussianReal (-s))
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (s * |G ω|)) μ :=
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).aestronglyMeasurable).comp_aemeasurable hG.aemeasurable
  refine (hint1.add hint2).mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  dsimp only [Pi.add_apply]
  rcases le_or_gt 0 (G ω) with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.exp_pos ((-s) * G ω)]
  · rw [abs_of_neg h]
    have heq : s * (-G ω) = (-s) * G ω := by ring
    rw [heq]
    linarith [Real.exp_pos (s * G ω)]

private lemma integral_exp_mul_abs_gaussian_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) μ) (s : ℝ) :
    ∫ ω, Real.exp (s * |G ω|) ∂μ ≤ 2 * Real.exp (s ^ 2 / 2) := by
  have hint1 : Integrable (fun ω ↦ Real.exp (s * G ω)) μ :=
    hG.integrable_comp (integrable_exp_mul_gaussianReal s)
  have hint2 : Integrable (fun ω ↦ Real.exp ((-s) * G ω)) μ :=
    hG.integrable_comp (integrable_exp_mul_gaussianReal (-s))
  have hint_abs := integrable_exp_mul_abs_gaussian hG s
  have hpt : ∀ ω, Real.exp (s * |G ω|) ≤ Real.exp (s * G ω) + Real.exp ((-s) * G ω) := fun ω ↦ by
    rcases le_or_gt 0 (G ω) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-s) * G ω)]
    · rw [abs_of_neg h]
      have heq : s * (-G ω) = (-s) * G ω := by ring
      rw [heq]
      linarith [Real.exp_pos (s * G ω)]
  calc ∫ ω, Real.exp (s * |G ω|) ∂μ
      ≤ ∫ ω, (Real.exp (s * G ω) + Real.exp ((-s) * G ω)) ∂μ :=
        integral_mono hint_abs (hint1.add hint2) hpt
    _ = (∫ ω, Real.exp (s * G ω) ∂μ) + (∫ ω, Real.exp ((-s) * G ω) ∂μ) :=
        integral_add hint1 hint2
    _ = mgf G μ s + mgf G μ (-s) := by simp [mgf]
    _ = Real.exp (s ^ 2 / 2) + Real.exp (s ^ 2 / 2) := by
        rw [mgf_gaussianReal hG, mgf_gaussianReal hG]
        simp
    _ = 2 * Real.exp (s ^ 2 / 2) := by ring

/-- Any measurable random variable $X$ with $|X| = |G|$ where $G \sim N(0, 1)$ has a centered
sub-Gaussian moment generating function with variance proxy `subgaussianSignConst`. -/
theorem hasSubgaussianMGF_centered_of_abs_eq_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X G : Ω → ℝ} (hX : Measurable X)
    (hG : HasLaw G (gaussianReal 0 1) μ) (habs : ∀ ω, |X ω| = |G ω|) :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) subgaussianSignConst μ := by
  let m : ℝ := ∫ ω', X ω' ∂μ
  let W : Ω → ℝ := fun ω ↦ X ω - m
  have hG_int : Integrable G μ :=
    hG.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hX_int : Integrable X μ := by
    refine hG_int.mono hX.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Real.norm_eq_abs, habs ω]
  have hm_abs_le : |m| ≤ 1 := by
    have h1 : |m| ≤ ∫ ω', |X ω'| ∂μ := by
      simpa only [m, Real.norm_eq_abs] using norm_integral_le_integral_norm X
    have h2 : ∫ ω', |X ω'| ∂μ = ∫ ω', |G ω'| ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ habs ω')
    have h3 : ∫ ω', |G ω'| ∂μ = Real.sqrt (2 / Real.pi) := by
      have hcomp := hG.integral_comp continuous_abs.aestronglyMeasurable
      simpa only [Function.comp_def, integral_abs_gaussianReal_zero_one] using hcomp
    have h4 : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hW_abs : ∀ ω, |W ω| ≤ |G ω| + 1 := fun ω ↦ by
    calc |W ω| = |X ω - m| := rfl
      _ ≤ |X ω| + |m| := abs_sub (X ω) m
      _ = |G ω| + |m| := by rw [habs ω]
      _ ≤ |G ω| + 1 := by linarith
  have hW_meas : Measurable W := hX.sub measurable_const
  have hW_int : Integrable W μ := hX_int.sub (integrable_const m)
  have hW_mean : ∫ ω, W ω ∂μ = 0 := by
    simp only [W]
    rw [integral_sub hX_int (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  have h_int_exp : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * W ω)) μ := by
    intro t
    have hdom : Integrable (fun ω ↦ Real.exp |t| * Real.exp (|t| * |G ω|)) μ :=
      (integrable_exp_mul_abs_gaussian hG |t|).const_mul (Real.exp |t|)
    refine hdom.mono' (Real.continuous_exp.measurable.comp
      (measurable_const.mul hW_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : t * W ω ≤ |t| * |W ω| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |t| * |W ω| ≤ |t| * (|G ω| + 1) :=
      mul_le_mul_of_nonneg_left (hW_abs ω) (abs_nonneg t)
    linarith
  refine ⟨h_int_exp, fun t ↦ ?_⟩
  rw [subgaussianSignConst_def]
  simp only [NNReal.coe_ofNat]
  by_cases ht : 1 ≤ |t|
  · have hpt : ∀ ω, Real.exp (t * W ω) ≤ Real.exp |t| * Real.exp (|t| * |G ω|) := fun ω ↦ by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : t * W ω ≤ |t| * |W ω| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |t| * |W ω| ≤ |t| * (|G ω| + 1) :=
        mul_le_mul_of_nonneg_left (hW_abs ω) (abs_nonneg t)
      linarith
    have hdom : Integrable (fun ω ↦ Real.exp |t| * Real.exp (|t| * |G ω|)) μ :=
      (integrable_exp_mul_abs_gaussian hG |t|).const_mul (Real.exp |t|)
    have hmgf : mgf W μ t ≤ Real.exp |t| * (2 * Real.exp (|t| ^ 2 / 2)) := by
      calc mgf W μ t
          = ∫ ω, Real.exp (t * W ω) ∂μ := rfl
        _ ≤ ∫ ω, Real.exp |t| * Real.exp (|t| * |G ω|) ∂μ :=
            integral_mono (h_int_exp t) hdom hpt
        _ = Real.exp |t| * ∫ ω, Real.exp (|t| * |G ω|) ∂μ := integral_const_mul _ _
        _ ≤ Real.exp |t| * (2 * Real.exp (|t| ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left
              (integral_exp_mul_abs_gaussian_le hG |t|) (Real.exp_nonneg _)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have htsq : |t| ≤ t ^ 2 := by
      have : |t| * 1 ≤ |t| * |t| := mul_le_mul_of_nonneg_left ht (abs_nonneg t)
      simpa [sq_abs, sq] using this
    have h1sq : (1 : ℝ) ≤ t ^ 2 := ht.trans htsq
    calc mgf W μ t
        ≤ Real.exp |t| * (2 * Real.exp (|t| ^ 2 / 2)) := hmgf
      _ ≤ Real.exp |t| * (Real.exp 1 * Real.exp (t ^ 2 / 2)) := by
          rw [sq_abs]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp (|t| + 1 + t ^ 2 / 2) := by
          rw [← Real.exp_add, ← Real.exp_add, add_assoc]
      _ ≤ Real.exp (324 * t ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
  · have ht_le : |t| ≤ 1 := le_of_not_ge ht
    have hpt : ∀ ω, Real.exp (t * W ω) ≤
        1 + t * W ω + (t ^ 2 * Real.exp 2) * Real.exp (2 * |G ω|) := by
      intro ω
      have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (t * W ω)
      have habs_tw : |t * W ω| ≤ |W ω| := by
        rw [abs_mul]
        calc |t| * |W ω| ≤ 1 * |W ω| := mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
          _ = |W ω| := one_mul _
      have hexp_tw : Real.exp |t * W ω| ≤ Real.exp |W ω| := Real.exp_le_exp.mpr habs_tw
      have hsq_term : (t * W ω) ^ 2 / 2 * Real.exp |t * W ω| ≤
          t ^ 2 * Real.exp (2 * |W ω|) := by
        have hhalf := half_sq_le_exp_abs (W ω)
        have hstep1 : (t * W ω) ^ 2 / 2 * Real.exp |t * W ω| =
            t ^ 2 * ((W ω ^ 2 / 2) * Real.exp |t * W ω|) := by ring
        rw [hstep1]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        calc W ω ^ 2 / 2 * Real.exp |t * W ω|
            ≤ Real.exp |W ω| * Real.exp |W ω| :=
              mul_le_mul hhalf hexp_tw (Real.exp_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (2 * |W ω|) := by
              rw [← Real.exp_add]; congr 1; ring
      have hW_exp : Real.exp (2 * |W ω|) ≤ Real.exp 2 * Real.exp (2 * |G ω|) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hW_abs ω])
      have hcomb : t ^ 2 * Real.exp (2 * |W ω|) ≤
          (t ^ 2 * Real.exp 2) * Real.exp (2 * |G ω|) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hW_exp (sq_nonneg t)
      linarith
    have hint_g2 : Integrable (fun ω ↦ Real.exp (2 * |G ω|)) μ :=
      integrable_exp_mul_abs_gaussian hG 2
    have hint_rhs :
        Integrable (fun ω ↦ 1 + t * W ω + (t ^ 2 * Real.exp 2) * Real.exp (2 * |G ω|)) μ :=
      ((integrable_const (1 : ℝ)).add (hW_int.const_mul t)).add
        (hint_g2.const_mul (t ^ 2 * Real.exp 2))
    have hmgf : mgf W μ t ≤ 1 + (2 * Real.exp 4) * t ^ 2 := by
      calc mgf W μ t
          = ∫ ω, Real.exp (t * W ω) ∂μ := rfl
        _ ≤ ∫ ω, (1 + t * W ω + (t ^ 2 * Real.exp 2) * Real.exp (2 * |G ω|)) ∂μ :=
            integral_mono (h_int_exp t) hint_rhs hpt
        _ = (∫ ω, (1 + t * W ω) ∂μ) +
              (∫ ω, (t ^ 2 * Real.exp 2) * Real.exp (2 * |G ω|) ∂μ) :=
            integral_add ((integrable_const 1).add (hW_int.const_mul t))
              (hint_g2.const_mul (t ^ 2 * Real.exp 2))
        _ = ((∫ _ω, (1 : ℝ) ∂μ) + t * (∫ ω, W ω ∂μ)) +
              (t ^ 2 * Real.exp 2) * (∫ ω, Real.exp (2 * |G ω|) ∂μ) := by
            rw [integral_add (integrable_const 1) (hW_int.const_mul t), integral_const_mul,
              integral_const_mul]
        _ = 1 + (t ^ 2 * Real.exp 2) * (∫ ω, Real.exp (2 * |G ω|) ∂μ) := by
            rw [integral_const, probReal_univ, one_smul, hW_mean, mul_zero, add_zero]
        _ ≤ 1 + (t ^ 2 * Real.exp 2) * (2 * Real.exp (2 ^ 2 / 2)) := by
            have hb := integral_exp_mul_abs_gaussian_le hG 2
            have hnn : 0 ≤ t ^ 2 * Real.exp 2 := by positivity
            linarith [mul_le_mul_of_nonneg_left hb hnn]
        _ = 1 + (2 * Real.exp 4) * t ^ 2 := by
            have h4 : Real.exp 2 * Real.exp (2 ^ 2 / 2) = Real.exp 4 := by
              rw [← Real.exp_add]; congr 1; norm_num
            calc 1 + (t ^ 2 * Real.exp 2) * (2 * Real.exp (2 ^ 2 / 2))
                = 1 + 2 * (Real.exp 2 * Real.exp (2 ^ 2 / 2)) * t ^ 2 := by ring
              _ = 1 + (2 * Real.exp 4) * t ^ 2 := by rw [h4]
    have hexp4 : Real.exp 4 < 81 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he4]
      calc (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 := by gcongr
        _ = 81 := by norm_num
    calc mgf W μ t
        ≤ 1 + (2 * Real.exp 4) * t ^ 2 := hmgf
      _ ≤ Real.exp ((2 * Real.exp 4) * t ^ 2) := by
          linarith [Real.add_one_le_exp ((2 * Real.exp 4) * t ^ 2)]
      _ ≤ Real.exp (324 * t ^ 2 / 2) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [sq_nonneg t]

/-! ### 5. Infinity-Norm Concentration (Lemma 3.6) -/

/-- Absolute constant in the $\ell_\infty$-norm concentration bound. -/
noncomputable def cInfNorm : ℝ := Real.sqrt (24 * (subgaussianSignConst : ℝ))

lemma cInfNorm_def : cInfNorm = Real.sqrt (24 * (subgaussianSignConst : ℝ)) := by rfl

lemma cInfNorm_pos : 0 < cInfNorm := by
  rw [cInfNorm_def, subgaussianSignConst_def]
  exact Real.sqrt_pos.mpr (by norm_num)

private lemma cInfNorm_sq : cInfNorm ^ 2 = 24 * (subgaussianSignConst : ℝ) := by
  rw [cInfNorm_def, Real.sq_sqrt (by positivity)]

private lemma avg_sub_coord_eq {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : Fin n → ℝ → ℝ) (xbar : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ((n : ℝ)⁻¹ • correlationVec a y - avgCorrParam θ • xbar) j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (a i j * y i - corrParam (θ i) * xbar j) := by
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, correlationVec_apply, avgCorrParam_def]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, mul_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Complementary tail bound for $\ell_\infty$-norm concentration when $d \ge 2$:
$\Pr(\|\frac{1}{n} A^\top y - \lambda \bar{x}\|_\infty > c_\infty \sqrt{\log d / n}) \le
d^{-10}$. -/
theorem prob_lInfNorm_avg_sub_gt {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    (hmodel : GeneralOneBitModel μ a y θ xbar) (hxbar : ‖xbar‖ = 1)
    (hn : 1 ≤ n) (hd : 2 ≤ d) :
    μ.real {ω | cInfNorm * Real.sqrt (Real.log d / n) <
      lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) -
        avgCorrParam θ • xbar)} ≤ (d : ℝ) ^ (-10 : ℤ) := by
  let t : ℝ := cInfNorm * Real.sqrt (Real.log d / n)
  have ht_nonneg : 0 ≤ t := mul_nonneg cInfNorm_pos.le (Real.sqrt_nonneg _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_two : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_nonneg : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  let v : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) - avgCorrParam θ • xbar
  have hsub_union :
      {ω | t < lInfNorm (v ω)} ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin d)), {ω | t ≤ |v ω j|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
    by_contra hall
    push Not at hall
    have hle : lInfNorm (v ω) ≤ t :=
      (lInfNorm_le_iff ht_nonneg).mpr fun j ↦ le_of_lt (hall j)
    linarith
  have hcoord_bound : ∀ j : Fin d, μ.real {ω | t ≤ |v ω j|} ≤ (d : ℝ) ^ (-11 : ℤ) := by
    intro j
    let Z : Fin n → Ω → ℝ := fun i ω ↦ a i ω j * y i ω - corrParam (θ i) * xbar j
    have hZ_subG : ∀ i : Fin n, HasSubgaussianMGF (Z i) subgaussianSignConst μ := by
      intro i
      have hmean := integral_mul_coord_eq hxbar (hmodel.a_measurable i) (hmodel.a_hasLaw i)
        (hmodel.y_measurable i) (hmodel.y_mem_sign i) (hmodel.theta_measurable i)
        (hmodel.condExp_eq i) j
      have hX_meas : Measurable (fun ω ↦ a i ω j * y i ω) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
          (hmodel.a_measurable i)).mul (hmodel.y_measurable i)
      have habs : ∀ ω, |a i ω j * y i ω| = |a i ω j| := fun ω ↦ by
        rcases hmodel.y_mem_sign i ω with h | h <;> simp [h]
      have hsub := hasSubgaussianMGF_centered_of_abs_eq_gaussian hX_meas
        (hasLaw_coord_stdGaussian (hmodel.a_hasLaw i) j) habs
      simpa only [Z, hmean] using hsub
    have hZ_ind : iIndepFun Z μ := by
      let g : Fin n → EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
        fun i p ↦ p.1 j * p.2 - corrParam (θ i) * xbar j
      have hg : ∀ i, Measurable (g i) := fun i ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp measurable_fst).mul
          measurable_snd).sub measurable_const
      exact hmodel.indep_samples.comp g hg
    have hnegZ_subG : ∀ i : Fin n, HasSubgaussianMGF (fun ω ↦ -Z i ω) subgaussianSignConst μ :=
      fun i ↦ (hZ_subG i).neg
    have hnegZ_ind : iIndepFun (fun i ω ↦ -Z i ω) μ :=
      hZ_ind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
    have hset_sub :
        {ω | t ≤ |v ω j|} ⊆
          {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Z i ω} ∪
            {ω | (n : ℝ) * t ≤ ∑ i : Fin n, (-Z i ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      have hvj : v ω j = (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω :=
        avg_sub_coord_eq (fun i ↦ a i ω) (fun i ↦ y i ω) θ xbar j
      rw [hvj, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)] at hω
      have hnt : (n : ℝ) * t ≤ |∑ i : Fin n, Z i ω| := by
        calc (n : ℝ) * t ≤ (n : ℝ) * ((n : ℝ)⁻¹ * |∑ i : Fin n, Z i ω|) :=
              mul_le_mul_of_nonneg_left hω hn_pos.le
          _ = |∑ i : Fin n, Z i ω| := by
              rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      rw [le_abs] at hnt
      simpa only [Finset.sum_neg_distrib] using hnt
    have hε : 0 ≤ (n : ℝ) * t := mul_nonneg hn_pos.le ht_nonneg
    have hpos_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_ind
      (s := Finset.univ) (fun i _ ↦ hZ_subG i) hε
    have hneg_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hnegZ_ind
      (s := Finset.univ) (fun i _ ↦ hnegZ_subG i) hε
    have hexp_eq :
        -((n : ℝ) * t) ^ 2 / (2 * ((∑ _i : Fin n, subgaussianSignConst : ℝ≥0) : ℝ)) =
          -12 * Real.log d := by
      have hsum_c : ((∑ _i : Fin n, subgaussianSignConst : ℝ≥0) : ℝ) =
          (n : ℝ) * (subgaussianSignConst : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hc_ne : (subgaussianSignConst : ℝ) ≠ 0 := by
        rw [subgaussianSignConst_def]; norm_num
      have hsq_t : t ^ 2 = cInfNorm ^ 2 * (Real.log d / n) := by
        simp only [t, mul_pow, Real.sq_sqrt (div_nonneg hlog_nonneg hn_pos.le)]
      rw [hsum_c, mul_pow, hsq_t, cInfNorm_sq]
      field_simp [hn_pos.ne', hc_ne]
      ring
    rw [hexp_eq] at hpos_tail hneg_tail
    have hsum_le :
        μ.real {ω | t ≤ |v ω j|} ≤ 2 * Real.exp (-12 * Real.log d) := by
      calc μ.real {ω | t ≤ |v ω j|}
          ≤ μ.real ({ω | (n : ℝ) * t ≤ ∑ i : Fin n, Z i ω} ∪
              {ω | (n : ℝ) * t ≤ ∑ i : Fin n, (-Z i ω)}) :=
            measureReal_mono hset_sub (measure_ne_top _ _)
        _ ≤ μ.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Z i ω} +
              μ.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, (-Z i ω)} :=
            measureReal_union_le _ _
        _ ≤ Real.exp (-12 * Real.log d) + Real.exp (-12 * Real.log d) :=
            add_le_add hpos_tail hneg_tail
        _ = 2 * Real.exp (-12 * Real.log d) := by ring
    have hexp_pow : Real.exp (-12 * Real.log d) = (d : ℝ) ^ (-12 : ℤ) := by
      rw [show (-12 : ℝ) * Real.log d = -((12 : ℕ) * Real.log d) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hd_pos, zpow_neg]
      norm_cast
    calc μ.real {ω | t ≤ |v ω j|}
        ≤ 2 * (d : ℝ) ^ (-12 : ℤ) := by rwa [hexp_pow] at hsum_le
      _ ≤ (d : ℝ) * (d : ℝ) ^ (-12 : ℤ) :=
          mul_le_mul_of_nonneg_right hd_two (zpow_nonneg hd_pos.le _)
      _ = (d : ℝ) ^ (-11 : ℤ) := by
          have h1 : (d : ℝ) = (d : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
          conv_lhs => arg 1; rw [h1]
          rw [← zpow_add₀ hd_pos.ne']
          norm_num
  calc μ.real {ω | t < lInfNorm (v ω)}
      ≤ μ.real (⋃ j ∈ (Finset.univ : Finset (Fin d)), {ω | t ≤ |v ω j|}) :=
        measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin d)), μ.real {ω | t ≤ |v ω j|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin d)), (d : ℝ) ^ (-11 : ℤ) :=
        Finset.sum_le_sum fun j _ ↦ hcoord_bound j
    _ = (d : ℝ) * (d : ℝ) ^ (-11 : ℤ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (d : ℝ) ^ (-10 : ℤ) := by
        have h1 : (d : ℝ) = (d : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
        conv_lhs => arg 1; rw [h1]
        rw [← zpow_add₀ hd_pos.ne']
        norm_num

/-- High-probability $\ell_\infty$-norm concentration: under the general 1-bit observation model
with unit signal $\|\bar{x}\|_2 = 1$, $n \ge 1$, and $d \ge 1$,
$\|\frac{1}{n} A^\top y - \lambda \bar{x}\|_\infty \le c_\infty \sqrt{\log d / n}$ holds with
probability at least $1 - d^{-10}$. -/
theorem prob_lInfNorm_avg_sub_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)}
    (hmodel : GeneralOneBitModel μ a y θ xbar) (hxbar : ‖xbar‖ = 1)
    (hn : 1 ≤ n) (hd : 1 ≤ d) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) -
        avgCorrParam θ • xbar) ≤ cInfNorm * Real.sqrt (Real.log d / n)} := by
  by_cases hd1 : d = 1
  · subst hd1
    have hzero : 1 - ((1 : ℕ) : ℝ) ^ (-10 : ℤ) = 0 := by norm_num
    rw [hzero]
    exact measureReal_nonneg
  · have hd2 : 2 ≤ d := by omega
    let v : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (n : ℝ)⁻¹ • correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω) - avgCorrParam θ • xbar
    let t : ℝ := cInfNorm * Real.sqrt (Real.log d / n)
    have hv_meas : Measurable v := by
      have hcorr : Measurable (fun ω ↦ correlationVec (fun i ↦ a i ω) (fun i ↦ y i ω)) := by
        simp only [correlationVec_def]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          (hmodel.y_measurable i).smul (hmodel.a_measurable i)
      exact (measurable_const (a := (n : ℝ)⁻¹).smul hcorr).sub measurable_const
    have hnorm_meas : Measurable (fun ω ↦ lInfNorm (v ω)) := by
      have hlInf_cont : Continuous (lInfNorm (d := d)) := by
        simp only [funext lInfNorm_def]
        exact continuous_norm.comp
          (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
      exact hlInf_cont.measurable.comp hv_meas
    have hS_meas : MeasurableSet {ω | lInfNorm (v ω) ≤ t} :=
      measurableSet_le hnorm_meas measurable_const
    have hcompl : {ω | lInfNorm (v ω) ≤ t}ᶜ = {ω | t < lInfNorm (v ω)} := by
      ext ω
      simp [not_le]
    have hgt := prob_lInfNorm_avg_sub_gt hmodel hxbar hn hd2
    have hcomp_eq : μ.real {ω | t < lInfNorm (v ω)} = 1 - μ.real {ω | lInfNorm (v ω) ≤ t} := by
      rw [← hcompl, measureReal_compl hS_meas, probReal_univ]
    linarith

end Papers.arxiv_2007_03641
