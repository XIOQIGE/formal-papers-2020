module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Cherukuri, Ashish R. Hota,
   "Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
   Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ashish Cherukuri and Ashish R. Hota,
"Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm

import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# 1-Wasserstein Optimal Couplings, Empirical Measures, and Ambiguity Balls

This module formalizes the `1`-Wasserstein optimal transport, empirical distribution, and
data-driven ambiguity ball infrastructure from Section II.B of Cherukuri and Hota, *Consistency of
Distributionally Robust Risk- and Chance-Constrained Optimization under Wasserstein Ambiguity Sets*
(`arXiv:2012.08850v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_08850.dist_le_integral_of_isCoupling`,
  `Papers.arxiv_2012_08850.exists_optimalCoupling_dist_eq`,
  `Papers.arxiv_2012_08850.abs_integral_sub_integral_le_mul_dist`,
  `Papers.arxiv_2012_08850.integrable_of_lipschitz_dist`.
* `Papers.arxiv_2012_08850.empiricalWasserstein1`,
  `Papers.arxiv_2012_08850.empiricalWasserstein1_def`,
  `Papers.arxiv_2012_08850.toProbabilityMeasure_empiricalWasserstein1`,
  `Papers.arxiv_2012_08850.toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure`,
  `Papers.arxiv_2012_08850.integrable_empiricalWasserstein1`,
  `Papers.arxiv_2012_08850.integral_empiricalWasserstein1`,
  `Papers.arxiv_2012_08850.dist_empiricalWasserstein1_le`,
  `Papers.arxiv_2012_08850.lipschitzWith_empiricalWasserstein1`,
  `Papers.arxiv_2012_08850.continuous_empiricalWasserstein1`,
  `Papers.arxiv_2012_08850.measurable_dist_empiricalWasserstein1`.
* `Papers.arxiv_2012_08850.wassersteinAmbiguityBall1`,
  `Papers.arxiv_2012_08850.wassersteinAmbiguityBall1_def`,
  `Papers.arxiv_2012_08850.mem_wassersteinAmbiguityBall1_iff`,
  `Papers.arxiv_2012_08850.empiricalWasserstein1_mem_wassersteinAmbiguityBall1`,
  `Papers.arxiv_2012_08850.nonempty_wassersteinAmbiguityBall1`,
  `Papers.arxiv_2012_08850.wassersteinAmbiguityBall1_mono`,
  `Papers.arxiv_2012_08850.exists_mem_wassersteinAmbiguityBall1_convexComb`,
  `Papers.arxiv_2012_08850.image_toMeasure_wassersteinAmbiguityBall1_eq_empiricalWassersteinBall`,
  `Papers.arxiv_2012_08850.isCompact_image_wassersteinAmbiguityBall1`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section II:

*  and :
  `dist_le_integral_of_isCoupling`, `exists_optimalCoupling_dist_eq`,
  `integrable_of_lipschitz_dist`, `abs_integral_sub_integral_le_mul_dist`.
* :
  `empiricalWasserstein1`, `empiricalWasserstein1_def`,
  `toProbabilityMeasure_empiricalWasserstein1`,
  `toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure`,
  `integrable_empiricalWasserstein1`, `integral_empiricalWasserstein1`,
  `dist_empiricalWasserstein1_le`, `lipschitzWith_empiricalWasserstein1`,
  `continuous_empiricalWasserstein1`, `measurable_dist_empiricalWasserstein1`,
  `wassersteinAmbiguityBall1`, `wassersteinAmbiguityBall1_def`,
  `mem_wassersteinAmbiguityBall1_iff`, `empiricalWasserstein1_mem_wassersteinAmbiguityBall1`,
  `nonempty_wassersteinAmbiguityBall1`, `wassersteinAmbiguityBall1_mono`,
  `exists_mem_wassersteinAmbiguityBall1_convexComb`,
  `image_toMeasure_wassersteinAmbiguityBall1_eq_empiricalWassersteinBall`,
  `isCompact_image_wassersteinAmbiguityBall1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open ChanceConstrained Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

section CouplingAndDuality

variable {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ]

/-- Every coupling `γ` of two `1`-Wasserstein laws `μ` and `ν` whose displacement is integrable
bounds `dist μ ν` from above by `∫ z, dist z.1 z.2 ∂γ`. -/
theorem dist_le_integral_of_isCoupling {μ ν : TauCeti.WassersteinSpace 1 Ξ}
    {γ : Measure (Ξ × Ξ)}
    (hγ : TauCeti.IsCoupling γ ((μ : ProbabilityMeasure Ξ) : Measure Ξ)
      ((ν : ProbabilityMeasure Ξ) : Measure Ξ))
    (hint : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) γ) :
    dist μ ν ≤ ∫ z, dist z.1 z.2 ∂γ := by
  have hle := TauCeti.wassersteinEDist_le hγ 1
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hle
  simp only [eNorm_eq_self, edist_dist] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ dist_nonneg)] at hle
  rw [TauCeti.WassersteinSpace.dist_def]
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ dist_nonneg) hle

/-- Optimal-coupling attainment of the `1`-Wasserstein distance on a Polish Borel metric space:
for any `μ, ν : TauCeti.WassersteinSpace 1 Ξ`, there exists a coupling `γ` of `μ` and `ν` with
`∫ z, dist z.1 z.2 ∂γ = dist μ ν`. -/
theorem exists_optimalCoupling_dist_eq (μ ν : TauCeti.WassersteinSpace 1 Ξ) :
    ∃ γ : Measure (Ξ × Ξ),
      TauCeti.IsCoupling γ ((μ : ProbabilityMeasure Ξ) : Measure Ξ)
        ((ν : ProbabilityMeasure Ξ) : Measure Ξ) ∧
      ∫ z, dist z.1 z.2 ∂γ = dist μ ν := by
  let μ₀ : Measure Ξ := ((μ : ProbabilityMeasure Ξ) : Measure Ξ)
  let ν₀ : Measure Ξ := ((ν : ProbabilityMeasure Ξ) : Measure Ξ)
  obtain ⟨γ, hγ, hval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 1) one_ne_zero ENNReal.one_ne_top μ₀ ν₀ ⟨_, TauCeti.isCoupling_prod μ₀ ν₀⟩
  refine ⟨γ, hγ, ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hval
  simp only [eNorm_eq_self] at hval
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ dist_nonneg)
    continuous_dist.measurable.aestronglyMeasurable]
  simp_rw [← edist_dist]
  rw [hval, TauCeti.WassersteinSpace.dist_def]

/-- Kantorovich–Rubinstein expectation Lipschitz inequality on `TauCeti.WassersteinSpace 1 Ξ`:
if `|f ξ - f ξ'| ≤ L * dist ξ ξ'` for all `ξ, ξ'` with `0 ≤ L`, then
`|∫ ξ, f ξ ∂μ - ∫ ξ, f ξ ∂ν| ≤ L * dist μ ν`. -/
theorem abs_integral_sub_integral_le_mul_dist (μ ν : TauCeti.WassersteinSpace 1 Ξ)
    {f : Ξ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ ξ ξ' : Ξ, |f ξ - f ξ'| ≤ L * dist ξ ξ') :
    |∫ ξ, f ξ ∂((μ : ProbabilityMeasure Ξ) : Measure Ξ) -
      ∫ ξ, f ξ ∂((ν : ProbabilityMeasure Ξ) : Measure Ξ)| ≤ L * dist μ ν := by
  let μ₀ : Measure Ξ := ((μ : ProbabilityMeasure Ξ) : Measure Ξ)
  let ν₀ : Measure Ξ := ((ν : ProbabilityMeasure Ξ) : Measure Ξ)
  rcases hL.eq_or_lt with rfl | hL_pos
  · obtain ⟨ξ₀⟩ : Nonempty Ξ := nonempty_of_isProbabilityMeasure μ₀
    have hconst : ∀ ξ, f ξ = f ξ₀ := fun ξ ↦ sub_eq_zero.mp <| abs_eq_zero.mp <|
      le_antisymm ((hf ξ ξ₀).trans_eq (zero_mul _)) (abs_nonneg _)
    simp_rw [hconst]
    simp
  · let g : Ξ → ℝ := fun ξ ↦ L⁻¹ * f ξ
    have hg_lip : LipschitzWith 1 g := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro ξ ξ'
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      calc |L⁻¹ * f ξ - L⁻¹ * f ξ'|
          = L⁻¹ * |f ξ - f ξ'| := by
            rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
        _ ≤ L⁻¹ * (L * dist ξ ξ') :=
            mul_le_mul_of_nonneg_left (hf ξ ξ') (inv_nonneg.mpr hL_pos.le)
        _ = dist ξ ξ' := inv_mul_cancel_left₀ hL_pos.ne' _
    have hg_μ : Integrable g μ₀ := μ.hasFiniteMoment.integrable_of_lipschitzWith hg_lip
    have hg_ν : Integrable g ν₀ := ν.hasFiniteMoment.integrable_of_lipschitzWith hg_lip
    have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := μ₀) (ν := ν₀) hg_lip hg_μ hg_ν
    have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := μ₀) (ν := ν₀) hg_lip.neg hg_μ.neg hg_ν.neg
    simp only [Pi.neg_apply, integral_neg, sub_neg_eq_add] at hneg
    rw [← TauCeti.WassersteinSpace.edist_def, edist_dist] at hpos hneg
    have hpos_r : ∫ ξ, g ξ ∂μ₀ - ∫ ξ, g ξ ∂ν₀ ≤ dist μ ν :=
      (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hpos
    have hneg_r : -(∫ ξ, g ξ ∂μ₀) + ∫ ξ, g ξ ∂ν₀ ≤ dist μ ν :=
      (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hneg
    have habs_g : |∫ ξ, g ξ ∂μ₀ - ∫ ξ, g ξ ∂ν₀| ≤ dist μ ν :=
      abs_le.mpr ⟨by linarith, hpos_r⟩
    have hf_eq : ∀ ξ : Ξ, f ξ = L * g ξ := fun ξ ↦ (mul_inv_cancel_left₀ hL_pos.ne' (f ξ)).symm
    simp_rw [hf_eq, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hL_pos]
    exact mul_le_mul_of_nonneg_left habs_g hL_pos.le

end CouplingAndDuality

section LipschitzIntegrable

variable {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]

/-- Every real-valued function satisfying `|f ξ - f ξ'| ≤ L * dist ξ ξ'` with `0 ≤ L` is integrable
under every `μ : TauCeti.WassersteinSpace 1 Ξ`. -/
theorem integrable_of_lipschitz_dist (μ : TauCeti.WassersteinSpace 1 Ξ) {f : Ξ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ ξ ξ' : Ξ, |f ξ - f ξ'| ≤ L * dist ξ ξ') :
    Integrable f ((μ : ProbabilityMeasure Ξ) : Measure Ξ) := by
  have hf_lip : LipschitzWith (Real.toNNReal L) f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro ξ ξ'
    rw [Real.coe_toNNReal L hL, Real.dist_eq]
    exact hf ξ ξ'
  exact μ.hasFiniteMoment.integrable_of_lipschitzWith hf_lip

end LipschitzIntegrable

section EmpiricalWassersteinDef

variable {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]

/-- The empirical distribution `(N : ℝ)⁻¹ ∑_{i : Fin N} δ_{ξ i}` of an `N`-point sample
`ξ : Fin N → Ξ` (`N : ℕ+`), bundled as an element of `TauCeti.WassersteinSpace 1 Ξ`. -/
noncomputable def empiricalWasserstein1 (N : ℕ+) (ξ : Fin N → Ξ) :
    TauCeti.WassersteinSpace 1 Ξ :=
  TauCeti.WassersteinSpace.mk (TauCeti.Probability.empiricalMeasureOfFintype ξ) (by
    classical
    obtain ⟨s, hs⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype ξ
    exact TauCeti.hasFiniteMoment_of_ae_mem_finset (ξ 0) hs)

/-- Definitional unfolding of `empiricalWasserstein1`. -/
theorem empiricalWasserstein1_def (N : ℕ+) (ξ : Fin N → Ξ) :
    empiricalWasserstein1 N ξ =
      TauCeti.WassersteinSpace.mk (TauCeti.Probability.empiricalMeasureOfFintype ξ) (by
        classical
        obtain ⟨s, hs⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype ξ
        exact TauCeti.hasFiniteMoment_of_ae_mem_finset (ξ 0) hs) := rfl

/-- Coercing `empiricalWasserstein1 N ξ` to `ProbabilityMeasure Ξ` yields
`TauCeti.Probability.empiricalMeasureOfFintype ξ`. -/
@[simp, grind =]
theorem toProbabilityMeasure_empiricalWasserstein1 (N : ℕ+) (ξ : Fin N → Ξ) :
    (empiricalWasserstein1 N ξ : ProbabilityMeasure Ξ) =
      TauCeti.Probability.empiricalMeasureOfFintype ξ :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- The underlying `Measure Ξ` of `empiricalWasserstein1 N ξ` coincides with
`(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ)`. -/
theorem toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure (N : ℕ+) (ξ : Fin N → Ξ) :
    ((empiricalWasserstein1 N ξ : ProbabilityMeasure Ξ) : Measure Ξ) =
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) := by
  rw [toProbabilityMeasure_empiricalWasserstein1,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype]

/-- Every real-valued function `f : Ξ → ℝ` is integrable with respect to the finitely supported
measure `empiricalWasserstein1 N ξ`. -/
theorem integrable_empiricalWasserstein1 (N : ℕ+) (ξ : Fin N → Ξ) (f : Ξ → ℝ) :
    Integrable f ((empiricalWasserstein1 N ξ : ProbabilityMeasure Ξ) : Measure Ξ) := by
  rw [toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure,
    TauCeti.Probability.empiricalFiniteMeasure_toMeasure, ← Measure.sum_fintype]
  exact integrable_sum_dirac (fun _ ↦ by simp) Summable.of_finite

/-- Expectation against `empiricalWasserstein1 N ξ` evaluates to the sample average
`(N : ℝ)⁻¹ * ∑ i : Fin N, f (ξ i)` for every `f : Ξ → ℝ`. -/
theorem integral_empiricalWasserstein1 (N : ℕ+) (ξ : Fin N → Ξ) (f : Ξ → ℝ) :
    ∫ x, f x ∂((empiricalWasserstein1 N ξ : ProbabilityMeasure Ξ) : Measure Ξ) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, f (ξ i) := by
  rw [toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [Fintype.card_fin, smul_eq_mul]

end EmpiricalWassersteinDef

section EmpiricalWassersteinMetric

variable {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ]

/-- Sample perturbation bound for the empirical `1`-Wasserstein distribution:
`dist (empiricalWasserstein1 N ξ) (empiricalWasserstein1 N ξ')` is at most
`(N : ℝ)⁻¹ * ∑ i : Fin N, dist (ξ i) (ξ' i)`. -/
theorem dist_empiricalWasserstein1_le (N : ℕ+) (ξ ξ' : Fin N → Ξ) :
    dist (empiricalWasserstein1 N ξ) (empiricalWasserstein1 N ξ') ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (ξ i) (ξ' i) := by
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (X := Ξ) (p := 1)
    measurable_edist one_ne_zero ENNReal.one_ne_top (Finset.univ : Finset (Fin N))
    (a := fun _ ↦ (((N : ℕ) : ℝ≥0∞)⁻¹)) (fun _ _ ↦ by simp)
    (fun i ↦ Measure.dirac (ξ i)) (fun i ↦ Measure.dirac (ξ' i))
  simp only [ENNReal.toReal_one, ENNReal.rpow_one,
    TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist] at hmix
  have hrhs : (∑ i : Fin N, (((N : ℕ) : ℝ≥0∞)⁻¹) * ENNReal.ofReal (dist (ξ i) (ξ' i))) =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (ξ i) (ξ' i)) := by
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr N.pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
  rw [hrhs] at hmix
  rw [TauCeti.WassersteinSpace.dist_def, toProbabilityMeasure_empiricalWasserstein1,
    toProbabilityMeasure_empiricalWasserstein1,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  simp only [Fintype.card_fin]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)) hmix

/-- `empiricalWasserstein1 N` is `1`-Lipschitz from the `ℓ_∞` product space `Fin N → Ξ` into
`TauCeti.WassersteinSpace 1 Ξ`. -/
theorem lipschitzWith_empiricalWasserstein1 (N : ℕ+) :
    LipschitzWith 1 (empiricalWasserstein1 N : (Fin N → Ξ) → TauCeti.WassersteinSpace 1 Ξ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro ξ ξ'
  rw [NNReal.coe_one, one_mul]
  have hN_ne : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  calc dist (empiricalWasserstein1 N ξ) (empiricalWasserstein1 N ξ')
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (ξ i) (ξ' i) := dist_empiricalWasserstein1_le N ξ ξ'
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, dist ξ ξ' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist ξ ξ' i)
          (by positivity)
    _ = dist ξ ξ' := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN_ne]

/-- Continuity of `ξ ↦ empiricalWasserstein1 N ξ` into the `1`-Wasserstein space. -/
@[fun_prop]
theorem continuous_empiricalWasserstein1 (N : ℕ+) :
    Continuous (empiricalWasserstein1 N : (Fin N → Ξ) → TauCeti.WassersteinSpace 1 Ξ) :=
  (lipschitzWith_empiricalWasserstein1 N).continuous

/-- Joint Borel measurability of the empirical `1`-Wasserstein distance
`ξ ↦ dist P (empiricalWasserstein1 N ξ)` on `Fin N → Ξ`. -/
@[fun_prop]
theorem measurable_dist_empiricalWasserstein1 (P : TauCeti.WassersteinSpace 1 Ξ) (N : ℕ+) :
    Measurable fun ξ : Fin N → Ξ ↦ dist P (empiricalWasserstein1 N ξ) :=
  (continuous_const.dist (continuous_empiricalWasserstein1 N)).measurable

/-- Data-driven `1`-Wasserstein ambiguity ball of radius `θ` centered at the empirical distribution
`empiricalWasserstein1 N ξ`: `Metric.closedBall (empiricalWasserstein1 N ξ) θ`. -/
noncomputable def wassersteinAmbiguityBall1 (N : ℕ+) (ξ : Fin N → Ξ) (θ : ℝ) :
    Set (TauCeti.WassersteinSpace 1 Ξ) :=
  Metric.closedBall (empiricalWasserstein1 N ξ) θ

/-- Definitional unfolding of `wassersteinAmbiguityBall1`. -/
theorem wassersteinAmbiguityBall1_def (N : ℕ+) (ξ : Fin N → Ξ) (θ : ℝ) :
    wassersteinAmbiguityBall1 N ξ θ = Metric.closedBall (empiricalWasserstein1 N ξ) θ := rfl

/-- Membership characterization for `wassersteinAmbiguityBall1`. -/
@[simp, grind =]
theorem mem_wassersteinAmbiguityBall1_iff {N : ℕ+} {ξ : Fin N → Ξ} {θ : ℝ}
    {Q : TauCeti.WassersteinSpace 1 Ξ} :
    Q ∈ wassersteinAmbiguityBall1 N ξ θ ↔ dist Q (empiricalWasserstein1 N ξ) ≤ θ :=
  Metric.mem_closedBall

/-- For `0 ≤ θ`, the empirical distribution belongs to its own Wasserstein ambiguity ball. -/
theorem empiricalWasserstein1_mem_wassersteinAmbiguityBall1 (N : ℕ+) (ξ : Fin N → Ξ) {θ : ℝ}
    (hθ : 0 ≤ θ) : empiricalWasserstein1 N ξ ∈ wassersteinAmbiguityBall1 N ξ θ :=
  Metric.mem_closedBall_self hθ

/-- For `0 ≤ θ`, `wassersteinAmbiguityBall1 N ξ θ` is nonempty. -/
theorem nonempty_wassersteinAmbiguityBall1 (N : ℕ+) (ξ : Fin N → Ξ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (wassersteinAmbiguityBall1 N ξ θ).Nonempty :=
  ⟨empiricalWasserstein1 N ξ, empiricalWasserstein1_mem_wassersteinAmbiguityBall1 N ξ hθ⟩

/-- Monotonicity of `wassersteinAmbiguityBall1 N ξ θ` in the radius `θ`. -/
theorem wassersteinAmbiguityBall1_mono (N : ℕ+) (ξ : Fin N → Ξ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    wassersteinAmbiguityBall1 N ξ θ₁ ⊆ wassersteinAmbiguityBall1 N ξ θ₂ :=
  Metric.closedBall_subset_closedBall hθ

/-- Convexity of `wassersteinAmbiguityBall1 N ξ θ` under measure mixtures: for any
`Q₁, Q₂ ∈ wassersteinAmbiguityBall1 N ξ θ` and `lam ∈ Set.Icc (0 : ℝ) 1`, there exists
`Q ∈ wassersteinAmbiguityBall1 N ξ θ` realizing the convex combination of `Q₁` and `Q₂` and
evaluating expectations linearly. -/
theorem exists_mem_wassersteinAmbiguityBall1_convexComb {N : ℕ+} {ξ : Fin N → Ξ} {θ : ℝ}
    {Q₁ Q₂ : TauCeti.WassersteinSpace 1 Ξ} (hQ₁ : Q₁ ∈ wassersteinAmbiguityBall1 N ξ θ)
    (hQ₂ : Q₂ ∈ wassersteinAmbiguityBall1 N ξ θ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Q ∈ wassersteinAmbiguityBall1 N ξ θ,
      ((Q : ProbabilityMeasure Ξ) : Measure Ξ) =
        ENNReal.ofReal lam • ((Q₁ : ProbabilityMeasure Ξ) : Measure Ξ) +
          ENNReal.ofReal (1 - lam) • ((Q₂ : ProbabilityMeasure Ξ) : Measure Ξ) ∧
      ∀ f : Ξ → ℝ,
        Integrable f ((Q₁ : ProbabilityMeasure Ξ) : Measure Ξ) →
        Integrable f ((Q₂ : ProbabilityMeasure Ξ) : Measure Ξ) →
        ∫ x, f x ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ) =
          lam * ∫ x, f x ∂((Q₁ : ProbabilityMeasure Ξ) : Measure Ξ) +
            (1 - lam) * ∫ x, f x ∂((Q₂ : ProbabilityMeasure Ξ) : Measure Ξ) := by
  let a : ℝ≥0∞ := ENNReal.ofReal lam
  let b : ℝ≥0∞ := ENNReal.ofReal (1 - lam)
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← ENNReal.ofReal_add hlam.1 h1lam, add_sub_cancel, ENNReal.ofReal_one]
  obtain ⟨Q, hQ_meas⟩ := TauCeti.WassersteinSpace.exists_coe_eq_smul_add_smul hab Q₁ Q₂
  have hθ_nn : 0 ≤ θ := dist_nonneg.trans (mem_wassersteinAmbiguityBall1_iff.mp hQ₁)
  have hQ_mem : Q ∈ wassersteinAmbiguityBall1 N ξ θ := by
    rw [mem_wassersteinAmbiguityBall1_iff, dist_comm, TauCeti.WassersteinSpace.dist_def]
    let emp : Measure Ξ := ((empiricalWasserstein1 N ξ : ProbabilityMeasure Ξ) : Measure Ξ)
    have hconv := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := 1) measurable_edist hab
      emp ((Q₁ : ProbabilityMeasure Ξ) : Measure Ξ) ((Q₂ : ProbabilityMeasure Ξ) : Measure Ξ)
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hconv
    rw [← hQ_meas] at hconv
    have h₁ : TauCeti.wassersteinEDist 1 emp ((Q₁ : ProbabilityMeasure Ξ) : Measure Ξ) ≤
        ENNReal.ofReal θ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist, ← TauCeti.WassersteinSpace.edist_def,
        edist_dist]
      exact ENNReal.ofReal_le_ofReal (mem_wassersteinAmbiguityBall1_iff.mp hQ₁)
    have h₂ : TauCeti.wassersteinEDist 1 emp ((Q₂ : ProbabilityMeasure Ξ) : Measure Ξ) ≤
        ENNReal.ofReal θ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist, ← TauCeti.WassersteinSpace.edist_def,
        edist_dist]
      exact ENNReal.ofReal_le_ofReal (mem_wassersteinAmbiguityBall1_iff.mp hQ₂)
    have hbound : TauCeti.wassersteinEDist 1 emp ((Q : ProbabilityMeasure Ξ) : Measure Ξ) ≤
        ENNReal.ofReal θ := by
      refine hconv.trans ?_
      calc a * TauCeti.wassersteinEDist 1 emp ((Q₁ : ProbabilityMeasure Ξ) : Measure Ξ) +
            b * TauCeti.wassersteinEDist 1 emp ((Q₂ : ProbabilityMeasure Ξ) : Measure Ξ)
          ≤ a * ENNReal.ofReal θ + b * ENNReal.ofReal θ := by gcongr
        _ = ENNReal.ofReal θ := by rw [← add_mul, hab, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal hθ_nn hbound
  refine ⟨Q, hQ_mem, hQ_meas, fun f hf₁ hf₂ ↦ ?_⟩
  rw [hQ_meas, integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
      (hf₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hlam.1,
    ENNReal.toReal_ofReal h1lam, smul_eq_mul, smul_eq_mul]

/-- Bridge identifying the underlying measures of `wassersteinAmbiguityBall1 N ξ θ` with
`ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξ θ` for `0 ≤ θ`. -/
theorem image_toMeasure_wassersteinAmbiguityBall1_eq_empiricalWassersteinBall
    (N : ℕ+) (ξ : Fin N → Ξ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ ((Q : ProbabilityMeasure Ξ) : Measure Ξ)) ''
        wassersteinAmbiguityBall1 N ξ θ =
      empiricalWassersteinBall 1 Set.univ ξ θ := by
  ext μ
  simp only [Set.mem_image, mem_wassersteinAmbiguityBall1_iff,
    mem_empiricalWassersteinBall_iff, Set.compl_univ, measure_empty, true_and]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨inferInstance, ?_⟩
    rw [← toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure,
      ← TauCeti.WassersteinSpace.edist_def, edist_dist]
    exact ENNReal.ofReal_le_ofReal hQ
  · rintro ⟨hprob, hW⟩
    let emp := empiricalWasserstein1 N ξ
    rw [← toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure] at hW
    have hW_symm : TauCeti.wassersteinEDist 1
        ((emp : ProbabilityMeasure Ξ) : Measure Ξ) μ ≠ ∞ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
    have hmom : TauCeti.HasFiniteMoment 1 μ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist emp.hasFiniteMoment).mpr hW_symm
    let Q : TauCeti.WassersteinSpace 1 Ξ := TauCeti.WassersteinSpace.mk ⟨μ, hprob⟩ hmom
    have hQ_coe : (Q : ProbabilityMeasure Ξ) = ⟨μ, hprob⟩ :=
      TauCeti.WassersteinSpace.coe_mk ⟨μ, hprob⟩ hmom
    have hQ_meas : ((Q : ProbabilityMeasure Ξ) : Measure Ξ) = μ := by
      rw [hQ_coe, ProbabilityMeasure.coe_mk]
    refine ⟨Q, ?_, hQ_meas⟩
    rw [TauCeti.WassersteinSpace.dist_def, hQ_meas]
    exact ENNReal.toReal_le_of_le_ofReal hθ hW

end EmpiricalWassersteinMetric

section WeakCompactness

variable {Ξ : Type*} [MetricSpace Ξ] [ProperSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]

/-- On a proper Borel metric space `Ξ` (such as any closed subset of `ℝ^m`), the empirical
`1`-Wasserstein ambiguity ball `wassersteinAmbiguityBall1 N ξ θ` is weakly compact in
`ProbabilityMeasure Ξ`. -/
theorem isCompact_image_wassersteinAmbiguityBall1 (N : ℕ+) (ξ : Fin N → Ξ) (θ : ℝ) :
    IsCompact
      ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ (Q : ProbabilityMeasure Ξ)) ''
        wassersteinAmbiguityBall1 N ξ θ) := by
  rcases lt_or_ge θ 0 with hθ_neg | hθ
  · rw [wassersteinAmbiguityBall1_def, Metric.closedBall_eq_empty.mpr hθ_neg, Set.image_empty]
    exact isCompact_empty
  · set S := wassersteinAmbiguityBall1 N ξ θ
    set S' : Set (ProbabilityMeasure Ξ) :=
      (fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ (Q : ProbabilityMeasure Ξ)) '' S
    have htight : IsTightMeasureSet {((μ : ProbabilityMeasure Ξ) : Measure Ξ) | μ ∈ S} :=
      TauCeti.WassersteinSpace.isTightMeasureSet_of_isBounded Metric.isBounded_closedBall
    have hK : IsCompact (closure S') := by
      refine isCompact_closure_of_isTightMeasureSet ?_
      convert htight using 1
      ext ν
      simp [S']
    let emp : ProbabilityMeasure Ξ := (empiricalWasserstein1 N ξ : ProbabilityMeasure Ξ)
    have hlsc : LowerSemicontinuous fun P : ProbabilityMeasure Ξ ↦
        TauCeti.wassersteinEDist 1 (P : Measure Ξ) (emp : Measure Ξ) :=
      (TauCeti.lowerSemicontinuous_wassersteinEDist 1).comp
        (continuous_id.prodMk continuous_const)
    have hS'_eq : S' = {P : ProbabilityMeasure Ξ |
        TauCeti.wassersteinEDist 1 (P : Measure Ξ) (emp : Measure Ξ) ≤ ENNReal.ofReal θ} := by
      ext P
      simp only [S', S, Set.mem_image, mem_wassersteinAmbiguityBall1_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨Q, hQ, rfl⟩
        rw [← TauCeti.WassersteinSpace.edist_def, edist_dist]
        exact ENNReal.ofReal_le_ofReal hQ
      · intro hW
        have hW_symm : TauCeti.wassersteinEDist 1 (emp : Measure Ξ) (P : Measure Ξ) ≠ ∞ := by
          rw [TauCeti.wassersteinEDist_comm measurable_edist]
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
        have hmom : TauCeti.HasFiniteMoment 1 (P : Measure Ξ) :=
          (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
            measurable_edist (empiricalWasserstein1 N ξ).hasFiniteMoment).mpr hW_symm
        refine ⟨TauCeti.WassersteinSpace.mk P hmom, ?_, TauCeti.WassersteinSpace.coe_mk P hmom⟩
        rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.coe_mk]
        exact ENNReal.toReal_le_of_le_ofReal hθ hW
    have hclosed : IsClosed S' := hS'_eq ▸ hlsc.isClosed_preimage (ENNReal.ofReal θ)
    exact hclosed.closure_eq ▸ hK

end WeakCompactness

end Papers.arxiv_2012_08850
