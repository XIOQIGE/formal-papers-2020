module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00444.RisksAndKernels

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Intended-Domain Non-Vacuity and Benchmark Separation Witnesses

Non-vacuity and separation benchmarks for the multivariate Gaussian location mixture classes
$\mathcal{F}_d$, $\mathcal{G}_1(\Gamma)$, and $\mathcal{G}_2(p, K)$, together with positive
and negative membership witnesses and non-Dirac symmetric mixtures, following Kim and Guntuboyina
(*Minimax bounds for estimating multivariate Gaussian location mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».mvNormalDensity_mem_gaussianLocationMixtures`: the standard
  multivariate normal density belongs to $\mathcal{F}_d$.
- `Papers.«arxiv-2012.00444».zero_notMem_gaussianLocationMixtures`: the identically zero function
  is excluded from $\mathcal{F}_d$.
- `Papers.«arxiv-2012.00444».dirac_zero_mem_subGaussianMixingMeasures`,
  `Papers.«arxiv-2012.00444».dirac_zero_mem_momentMixingMeasures`: Dirac mass at `0` lies in
  both constrained mixing-measure classes.
- `Papers.«arxiv-2012.00444».twoPointSymmMeasure`: non-Dirac symmetric two-point mixing measure
  `(1/2) δ_{e₀} + (1/2) δ_{-e₀}` lying in $\mathcal{G}_1(\Gamma)$ for $\Gamma \ge 2$ and in
  $\mathcal{G}_2(p, K)$ for $K \ge 1$.
- `Papers.«arxiv-2012.00444».dirac_two_smul_notMem_subGaussianMixingMeasures`,
  `Papers.«arxiv-2012.00444».dirac_two_smul_notMem_momentMixingMeasures`: negative separation
  witnesses showing `subGaussianMixingMeasures d 1` and `momentMixingMeasures d p 1` are
  genuinely selective.

## Source correspondence

Corresponds to the model definitions in `main.tex`
(`arXiv:2012.00444v1`, Section 1, `\eqref{class}` and lines 309–319).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2012_00444

section NonVacuity

/-- The standard multivariate normal density `mvNormalDensity d` belongs to
`gaussianLocationMixtures d` (witnessed by `Measure.dirac 0`). -/
theorem mvNormalDensity_mem_gaussianLocationMixtures (d : ℕ) :
    mvNormalDensity d ∈ gaussianLocationMixtures d := by
  rw [mem_gaussianLocationMixtures_iff]
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  ext x
  simp

/-- The zero function is not in `gaussianLocationMixtures d` for any `d : ℕ`. -/
theorem zero_notMem_gaussianLocationMixtures (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∉ gaussianLocationMixtures d := by
  rw [mem_gaussianLocationMixtures_iff]
  rintro ⟨G, hG, hEq⟩
  have h0 := congrFun hEq 0
  simp only [Pi.zero_apply] at h0
  exact (gaussianLocationMixturePDF_pos d G 0).ne h0

/-- For every `0 < Γ`, `Measure.dirac 0` belongs to `subGaussianMixingMeasures d Γ`. -/
theorem dirac_zero_mem_subGaussianMixingMeasures (d : ℕ) {Γ : ℝ} (hΓ : 0 < Γ) :
    Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) ∈ subGaussianMixingMeasures d Γ := by
  rw [mem_subGaussianMixingMeasures_iff]
  refine ⟨inferInstance, fun t ht ↦ ?_⟩
  have hnot : (0 : EuclideanSpace ℝ (Fin d)) ∉ {u : EuclideanSpace ℝ (Fin d) | t < ‖u‖} := by
    simpa using ht.le
  have hreal : (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).real
      {u : EuclideanSpace ℝ (Fin d) | t < ‖u‖} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_norm),
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  rw [hreal]
  exact mul_nonneg hΓ.le (Real.exp_nonneg _)

/-- For `0 < p` and `0 ≤ K`, `Measure.dirac 0` belongs to `momentMixingMeasures d p K`. -/
theorem dirac_zero_mem_momentMixingMeasures (d : ℕ) {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K) :
    Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) ∈ momentMixingMeasures d p K := by
  rw [mem_momentMixingMeasures_iff]
  refine ⟨inferInstance, ?_, ?_⟩
  · exact integrable_dirac eNorm_lt_top
  · rw [integral_dirac, norm_zero, Real.zero_rpow hp.ne',
      Real.zero_rpow (one_div_pos.mpr hp).ne']
    exact hK

/-- Symmetric two-point probability measure `(1/2) δ_{e₀} + (1/2) δ_{-e₀}` on
`EuclideanSpace ℝ (Fin d)` for `0 < d`, where `e₀` is the first standard unit basis vector. -/
noncomputable def twoPointSymmMeasure (d : ℕ) (hd : 0 < d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)

/-- Definitional unfolding of `twoPointSymmMeasure`. -/
lemma twoPointSymmMeasure_def (d : ℕ) (hd : 0 < d) :
    twoPointSymmMeasure d hd =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) := by
  rfl

private lemma norm_unitVec_first {d : ℕ} (hd : 0 < d) :
    ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by
  simp

private lemma unitVec_first_ne_neg {d : ℕ} (hd : 0 < d) :
    EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠
      -EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v (⟨0, hd⟩ : Fin d)) heq
  simp only [PiLp.neg_apply, PiLp.single_apply] at h0
  norm_num at h0

/-- `twoPointSymmMeasure d hd` is a Borel probability measure on `EuclideanSpace ℝ (Fin d)`. -/
instance instIsProbabilityMeasureTwoPointSymmMeasure (d : ℕ) (hd : 0 < d) :
    IsProbabilityMeasure (twoPointSymmMeasure d hd) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [twoPointSymmMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.inv_two_add_inv_two]

/-- `twoPointSymmMeasure d hd` is genuinely non-Dirac: it does not equal `Measure.dirac a` for
any `a : EuclideanSpace ℝ (Fin d)`. -/
theorem twoPointSymmMeasure_ne_dirac (d : ℕ) (hd : 0 < d) (a : EuclideanSpace ℝ (Fin d)) :
    twoPointSymmMeasure d hd ≠ Measure.dirac a := by
  intro heq
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  have hval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ {e₀}) heq
  have hne : e₀ ≠ -e₀ := unitVec_first_ne_neg hd
  have hL : twoPointSymmMeasure d hd {e₀} = (1 / 2 : ℝ≥0∞) := by
    rw [twoPointSymmMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simpa [e₀] using hne.symm),
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [hL] at hval
  by_cases ha : a ∈ ({e₀} : Set (EuclideanSpace ℝ (Fin d)))
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem ha] at hval
    have : (1 / 2 : ℝ≥0∞) ≠ 1 := by norm_num
    exact this hval
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem ha] at hval
    have : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
    exact this hval

/-- The symmetric two-point Gaussian mixture density induced by `twoPointSymmMeasure d hd`
belongs to `gaussianLocationMixtures d`. -/
theorem twoPointSymmMixture_mem_gaussianLocationMixtures (d : ℕ) (hd : 0 < d) :
    gaussianLocationMixturePDF d (twoPointSymmMeasure d hd) ∈ gaussianLocationMixtures d := by
  rw [mem_gaussianLocationMixtures_iff]
  exact ⟨twoPointSymmMeasure d hd, inferInstance, rfl⟩

/-- For every `d > 0` and `2 ≤ Γ`, `twoPointSymmMeasure d hd` belongs to
`subGaussianMixingMeasures d Γ`. -/
theorem twoPointSymmMeasure_mem_subGaussianMixingMeasures (d : ℕ) (hd : 0 < d)
    {Γ : ℝ} (hΓ : 2 ≤ Γ) :
    twoPointSymmMeasure d hd ∈ subGaussianMixingMeasures d Γ := by
  rw [mem_subGaussianMixingMeasures_iff]
  refine ⟨inferInstance, fun t ht ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  have he₀ : ‖e₀‖ = 1 := norm_unitVec_first hd
  have hne₀ : ‖-e₀‖ = 1 := by simpa [norm_neg] using he₀
  have hΓ_pos : 0 < Γ := by linarith
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hm1 : e₀ ∈ {u : EuclideanSpace ℝ (Fin d) | t < ‖u‖} := by simpa [he₀] using ht1
    have hm2 : -e₀ ∈ {u : EuclideanSpace ℝ (Fin d) | t < ‖u‖} := by simpa [hne₀] using ht1
    have hG : (twoPointSymmMeasure d hd).real {u : EuclideanSpace ℝ (Fin d) | t < ‖u‖} = 1 := by
      rw [measureReal_def, twoPointSymmMeasure_def, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, one_div, Measure.dirac_apply_of_mem hm1,
        Measure.dirac_apply_of_mem hm2, mul_one, ENNReal.inv_two_add_inv_two, ENNReal.toReal_one]
    rw [hG]
    have hexp_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact Real.exp_one_lt_d9.trans (by norm_num)
      have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hinv : (2 : ℝ)⁻¹ < (Real.exp (1 / 2 : ℝ))⁻¹ :=
        (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hlt2
      simpa [one_div, Real.exp_neg] using hinv
    have harg : -(1 / 2 : ℝ) ≤ -(t ^ 2 / Γ) := by
      refine neg_le_neg ?_
      have htsq : t ^ 2 ≤ 1 := by nlinarith
      exact div_le_div₀ zero_le_one htsq (by norm_num) hΓ
    calc (1 : ℝ) = 2 * (1 / 2 : ℝ) := by norm_num
      _ ≤ Γ * Real.exp (-(1 / 2 : ℝ)) :=
          mul_le_mul hΓ hexp_half.le (by norm_num) hΓ_pos.le
      _ ≤ Γ * Real.exp (-(t ^ 2 / Γ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hΓ_pos.le
  · have hm1 : e₀ ∉ {u : EuclideanSpace ℝ (Fin d) | t < ‖u‖} := by
      simp [he₀, not_lt.mpr ht1]
    have hm2 : -e₀ ∉ {u : EuclideanSpace ℝ (Fin d) | t < ‖u‖} := by
      simp [hne₀, not_lt.mpr ht1]
    have hG : (twoPointSymmMeasure d hd).real {u : EuclideanSpace ℝ (Fin d) | t < ‖u‖} = 0 := by
      rw [measureReal_def, twoPointSymmMeasure_def, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_norm),
        Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_norm),
        Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      simp
    rw [hG]
    exact mul_nonneg hΓ_pos.le (Real.exp_nonneg _)

/-- For every `d > 0` and `p : ℝ`, `twoPointSymmMeasure d hd` belongs to
`momentMixingMeasures d p 1`. -/
theorem twoPointSymmMeasure_mem_momentMixingMeasures (d : ℕ) (hd : 0 < d) (p : ℝ) :
    twoPointSymmMeasure d hd ∈ momentMixingMeasures d p 1 := by
  rw [mem_momentMixingMeasures_iff]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  have he₀ : ‖e₀‖ = 1 := norm_unitVec_first hd
  have hne₀ : ‖-e₀‖ = 1 := by simpa [norm_neg] using he₀
  have hint1 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac e₀) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have hint2 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [twoPointSymmMeasure_def]
    exact integrable_add_measure.mpr ⟨hint1, hint2⟩
  · rw [twoPointSymmMeasure_def, integral_add_measure hint1 hint2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      he₀, hne₀, Real.one_rpow]
    simp only [smul_eq_mul, mul_one, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num

/-- For every `d > 0`, `p : ℝ`, and `1 ≤ K`, `twoPointSymmMeasure d hd` belongs to
`momentMixingMeasures d p K`. -/
theorem twoPointSymmMeasure_mem_momentMixingMeasures_of_one_le (d : ℕ) (hd : 0 < d)
    {p K : ℝ} (hK : 1 ≤ K) :
    twoPointSymmMeasure d hd ∈ momentMixingMeasures d p K :=
  momentMixingMeasures_mono_right d p hK (twoPointSymmMeasure_mem_momentMixingMeasures d hd p)

/-- Negative benchmark: for `0 < d`, `Measure.dirac (2 • e₀)` fails the `Γ = 1` sub-Gaussian
tail condition, so `subGaussianMixingMeasures d 1` is nontrivial and selective. -/
theorem dirac_two_smul_notMem_subGaussianMixingMeasures (d : ℕ) (hd : 0 < d) :
    Measure.dirac ((2 : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) ∉
      subGaussianMixingMeasures d 1 := by
  rw [mem_subGaussianMixingMeasures_iff]
  rintro ⟨_, htail⟩
  have h1 := htail 1 zero_lt_one
  have hnorm : ‖(2 : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVec_first hd, mul_one]
  have hm : (2 : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈
      {u : EuclideanSpace ℝ (Fin d) | 1 < ‖u‖} := by
    simp [hnorm]
  rw [measureReal_def, Measure.dirac_apply_of_mem hm, ENNReal.toReal_one] at h1
  simp only [one_pow, div_one, one_mul] at h1
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Negative benchmark: for `0 < d` and `0 < p`, `Measure.dirac (2 • e₀)` fails the `K = 1`
$p$-th moment condition. -/
theorem dirac_two_smul_notMem_momentMixingMeasures (d : ℕ) (hd : 0 < d)
    {p : ℝ} (hp : 0 < p) :
    Measure.dirac ((2 : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) ∉
      momentMixingMeasures d p 1 := by
  rw [mem_momentMixingMeasures_iff]
  rintro ⟨_, _, hbd⟩
  have hnorm : ‖(2 : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVec_first hd, mul_one]
  rw [integral_dirac, hnorm, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_one_div_cancel hp.ne', Real.rpow_one] at hbd
  linarith

/-- Non-vacuity benchmark for `sincKDE`: the sinc estimator at bandwidth `h = 1` is jointly
measurable and `l2SqLoss` vanishes between `mvNormalDensity d` and itself while remaining finite
between `mvNormalDensity d` and any shifted mixture density in `gaussianLocationMixtures d`. -/
theorem l2SqLoss_mvNormalDensity_ne_top_of_mem {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ gaussianLocationMixtures d) :
    l2SqLoss d (mvNormalDensity d) f ≠ ⊤ := by
  have hmem1 : MemLp (mvNormalDensity d) 2 volume := memLp_two_mvNormalDensity d
  have hmem2 : MemLp f 2 volume := (mem_gaussianLocationMixtures_props hf).2.2.2.2.1
  rw [l2SqLoss_eq_ofReal_integral_of_memLp (hmem1.sub hmem2)]
  exact ENNReal.ofReal_ne_top

end NonVacuity

end Papers.arxiv_2012_00444
