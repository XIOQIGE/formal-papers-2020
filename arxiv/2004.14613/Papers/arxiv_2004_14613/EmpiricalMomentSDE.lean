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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Papers.arxiv_2004_14613.BetaLaguerreProcess

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Empirical Itô Formula, Stieltjes Transform PDE, and Moment Martingale Bounds

Formalizes Sections 3.2 and 3.3 (through Lemma 3.4) of Trinh–Trinh (2021), *Beta Laguerre
processes in a high temperature regime*:
1. Divided-difference symmetrization (`Papers.arxiv_2004_14613.dividedDiff`,
   `Papers.arxiv_2004_14613.symmetrized_interaction_sum`), empirical Itô formula (Equation (11))
   stated on the canonical `TauCeti.Probability.empiricalMeasureOfFintype` carrier, and the
   Stieltjes transform PDE (Remark 3.1) via `MeasureTheory.resolventTransform`.
2. Moment SDEs (Equations (14)–(15)), localization-and-Fatou finite-horizon moment bootstrap
   from the pure β-Laguerre SDE, exact `L²` isometry for the moment martingale (Equation (13)),
   variation-of-constants explicit representation (Equation (16)), uniform-in-`N` expected
   moment bounds, and Lemma 3.4 convergence in probability to `0` of the supremum norm of the
   moment martingale.

## Main declarations

* `Papers.arxiv_2004_14613.dividedDiff`,
  `Papers.arxiv_2004_14613.symmetrized_interaction_sum`,
  `Papers.arxiv_2004_14613.dividedDiff_mul_deriv_pow`,
  `Papers.arxiv_2004_14613.betaLaguerre_ito_formula_empirical`,
  `Papers.arxiv_2004_14613.IsBoundedC2LinearWeighted`,
  `Papers.arxiv_2004_14613.SatisfiesBetaLaguerreLimitingEq`,
  `Papers.arxiv_2004_14613.resolventTransform_pde_integral_of_limitingEq`,
  `Papers.arxiv_2004_14613.hasDerivAt_resolventTransform_of_limitingEq`.
* `Papers.arxiv_2004_14613.betaLaguerreMomentDrift`,
  `Papers.arxiv_2004_14613.betaLaguerreMomentIntegrand`,
  `Papers.arxiv_2004_14613.betaLaguerreMomentMartingale`,
  `Papers.arxiv_2004_14613.brownianIntegrable_betaLaguerreMomentIntegrand`,
  `Papers.arxiv_2004_14613.multiItoQuadVar_betaLaguerreMomentIntegrand`,
  `Papers.arxiv_2004_14613.integrable_empiricalMoment_of_isBetaLaguerreProcess`,
  `Papers.arxiv_2004_14613.integrableOn_empiricalMoment_and_drift`,
  `Papers.arxiv_2004_14613.betaLaguerre_moment_integral_form`,
  `Papers.arxiv_2004_14613.integral_sq_betaLaguerreMomentMartingale`,
  `Papers.arxiv_2004_14613.explicit_solution_of_integral_form`,
  `Papers.arxiv_2004_14613.uniform_bound_expected_empiricalMoment_of_bdd`,
  `Papers.arxiv_2004_14613.uniform_bound_expected_empiricalMoment`,
  `Papers.arxiv_2004_14613.tendsto_prob_sSup_betaLaguerreMomentMartingale_of_bdd`,
  `Papers.arxiv_2004_14613.tendsto_prob_sSup_betaLaguerreMomentMartingale`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2004.14613`):
Section 3.2 (Equation (11) lines 380–394, Remark 3.1 Stieltjes PDE lines 399–409,
Equation (5) lines 219–223) and Section 3.3 (Equations (13)–(16) lines 449–464,
Lemma 3.4 lines 500–533).
-/

@[expose] public section
noncomputable section
open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2004_14613

private lemma integrableOn_Iic_continuous_mul {g b : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : Continuous g) (hb : IntegrableOn b (Iic t) nnvolume) :
    IntegrableOn (fun s ↦ g s * b s) (Iic t) nnvolume := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hg.continuousOn
  refine (hb.norm.const_mul M).mono'
    ((hg.continuousOn.mono fun s (hs : s ∈ Iic t) ↦ Set.mem_Icc.mpr ⟨zero_le, hs⟩)
      |>.aestronglyMeasurable measurableSet_Iic |>.mul hb.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
  change |g s * b s| ≤ M * ‖b s‖
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using hM s (Set.mem_Icc.mpr ⟨zero_le, hs⟩)) (abs_nonneg _)

private lemma integrableOn_Iic_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    IntegrableOn g (Iic t) nnvolume :=
  (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    fun _ (hs : _ ∈ Iic t) ↦ Set.mem_Icc.mpr ⟨zero_le, hs⟩

section LocalItoHelpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private lemma locallyBrownianIntegrable_of_continuous {Y : ℝ≥0 → Ω → ℝ}
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) :
    LocallyBrownianIntegrable ℱ P Y := by
  refine ⟨hY_pred, hY_cont.mono fun ω hcω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hcω.continuousOn
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact MemLp.of_bound hcω.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hM s ⟨hs.1.le, hs.2⟩)

private lemma ito_formula_all {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hsde : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ deriv f (X s ω') * σ s ω') t ω +
        ∫ s in Iic t, (deriv f (X s ω) * b s ω + (1 / 2) * deriv (deriv f) (X s ω) * (σ s ω) ^ 2)
          ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ hW.ito_formula_contDiff_predictable hc hf
    (T := (n : ℝ≥0)) hX_pred hX_cont hσ (hb (n : ℝ≥0))
    (hsde.mono fun _ h t _ ↦ h t)] with ω hn t
  obtain ⟨n, hle⟩ := exists_nat_ge (t : ℝ); exact hn n t (NNReal.coe_le_coe.mp hle)

end LocalItoHelpers


/-! ### 3. Empirical Itô Formula and Stieltjes Transform PDE (Section 3.2) -/

section EmpiricalItoAndStieltjesPDE

/-- The divided difference `(g x - g y) / (x - y)` extended along `x = y` by `g' x`. -/
def dividedDiff (g g' : ℝ → ℝ) (x y : ℝ) : ℝ := if x = y then g' x else (g x - g y) / (x - y)
theorem dividedDiff_def (g g' : ℝ → ℝ) (x y : ℝ) :
    dividedDiff g g' x y = if x = y then g' x else (g x - g y) / (x - y) := rfl
@[simp, grind =]
theorem dividedDiff_self (g g' : ℝ → ℝ) (x : ℝ) : dividedDiff g g' x x = g' x := ite_eq_left rfl
theorem dividedDiff_of_ne (g g' : ℝ → ℝ) {x y : ℝ} (hxy : x ≠ y) :
    dividedDiff g g' x y = (g x - g y) / (x - y) := ite_eq_right hxy

/-- Polynomial divided-difference identity for `g(u) = u * (k * u ^ (k - 1))` (`k ≥ 1`). -/
theorem dividedDiff_mul_deriv_pow {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    dividedDiff (fun u ↦ u * ((k : ℝ) * u ^ (k - 1))) (fun u ↦ (k : ℝ) ^ 2 * u ^ (k - 1)) x y =
      (k : ℝ) * ∑ r ∈ Finset.range k, x ^ r * y ^ (k - 1 - r) := by
  by_cases hxy : x = y
  · subst hxy; rw [dividedDiff_self]
    rw [Finset.sum_congr rfl fun r hr ↦ by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hr))],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · rw [dividedDiff_of_ne _ _ hxy]
    have hpow (u : ℝ) : u * ((k : ℝ) * u ^ (k - 1)) = (k : ℝ) * u ^ k := by
      rw [← mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk]
    rw [hpow x, hpow y, ← mul_sub, mul_div_assoc]; congr 1
    rw [div_eq_iff (sub_ne_zero.mpr hxy)]; exact (geom_sum₂_mul x y k).symm

/-- **Symmetrization identity for the pairwise interaction drift** of the empirical Itô formula. -/
theorem symmetrized_interaction_sum {N : ℕ} (hN : 0 < N) (c : ℝ) (f' f'' : ℝ → ℝ)
    {x : Fin N → ℝ} (hx : Function.Injective x) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, f' (x i) *
        ((c / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i - x j)) =
      c * ((N : ℝ)⁻¹ * ∑ i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N,
            dividedDiff (fun u ↦ u * f' u) (fun u ↦ u * f'' u + f' u) (x i) (x j)) -
        (c / (N : ℝ)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (x i * f'' (x i) + f' (x i))) := by
  let g : ℝ → ℝ := fun u ↦ u * f' u; let g' : ℝ → ℝ := fun u ↦ u * f'' u + f' u
  have hswap : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (x i) / (x i - x j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (-g (x j)) / (x i - x j) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    exact Finset.sum_nbij (fun p : (i : Fin N) × Fin N ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
        ⟨(Finset.ne_of_mem_erase (Finset.mem_sigma.mp hp).2).symm, Finset.mem_univ _⟩⟩)
      (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
        ⟨(Finset.ne_of_mem_erase (Finset.mem_sigma.mp hq).2).symm, Finset.mem_univ _⟩⟩, rfl⟩)
      fun _ _ ↦ by dsimp only; rw [neg_div, ← div_neg, neg_sub]
  have h2sum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (2 * g (x i)) / (x i - x j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, dividedDiff g g' (x i) (x j) := by
    rw [show ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (2 * g (x i)) / (x i - x j) =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (x i) / (x i - x j)) +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (x i) / (x i - x j) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [dividedDiff_of_ne _ _ (hx.ne (Finset.ne_of_mem_erase hj).symm)]; ring
  have hdiag : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, dividedDiff g g' (x i) (x j) =
      (∑ i : Fin N, ∑ j : Fin N, dividedDiff g g' (x i) (x j)) - ∑ i : Fin N, g' (x i) := by
    simp_rw [show ∀ i : Fin N, ∑ j : Fin N, dividedDiff g g' (x i) (x j) =
      g' (x i) + ∑ j ∈ Finset.univ.erase i, dividedDiff g g' (x i) (x j) from fun i ↦ by
        rw [← dividedDiff_self g g' (x i)]
        exact (Finset.add_sum_erase Finset.univ
          (fun j ↦ dividedDiff g g' (x i) (x j)) (Finset.mem_univ i)).symm,
      Finset.sum_add_distrib]; ring
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show (N : ℝ)⁻¹ * ∑ i : Fin N, f' (x i) *
        ((c / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i - x j)) =
      (c / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (2 * g (x i)) / (x i - x j) by
      simp_rw [show ∀ i : Fin N, f' (x i) * ((c / (N : ℝ)) *
          ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i - x j)) =
        (c / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, (2 * g (x i)) / (x i - x j) from fun i ↦ by
          rw [mul_left_comm, Finset.mul_sum]
          exact congrArg ((c / (N : ℝ)) * ·)
            (Finset.sum_congr rfl fun _ _ ↦ by dsimp only [g]; ring), ← Finset.mul_sum]
      field_simp [hN0],
    h2sum, hdiag]; simp_rw [← Finset.mul_sum]; field_simp [hN0]; rfl

/-- **Empirical Itô formula for β-Laguerre processes**: decomposes the empirical average of any
`C²` test function `f` into its local martingale, linear drift, symmetrized divided-difference
interaction, and diagonal correction terms. -/
theorem betaLaguerre_ito_formula_empirical {N : ℕ} [NeZero N] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α c : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ}
    (hΛ : IsBetaLaguerreProcess hB α (2 * c / (N : ℝ)) Λ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∫ x, f x ∂(empiricalMeasureOfFintype (fun i ↦ Λ i t ω) : Measure ℝ)) -
        (∫ x, f x ∂(empiricalMeasureOfFintype (fun i ↦ Λ i 0 ω) : Measure ℝ)) =
        multiLocalItoIntegral hB
          (fun i s ω' ↦ (N : ℝ)⁻¹ * Real.sqrt (2 * Λ i s ω') * deriv f (Λ i s ω')) t ω +
        ∫ s in Iic t,
          ((∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x)
              ∂(empiricalMeasureOfFintype (fun i ↦ Λ i s ω) : Measure ℝ)) +
            c * (∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
                  (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
                ∂(empiricalMeasureOfFintype (fun i ↦ Λ i s ω) : Measure ℝ)
                ∂(empiricalMeasureOfFintype (fun i ↦ Λ i s ω) : Measure ℝ)) -
            (c / (N : ℝ)) * (∫ x, (x * deriv (deriv f) x + deriv f x)
              ∂(empiricalMeasureOfFintype (fun i ↦ Λ i s ω) : Measure ℝ))) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  have hN : 0 < N := NeZero.pos N
  rcases hΛ with ⟨-, -, hΛ_pred, hΛ_cont, hΛ_W, hΛ_strict, hΛ_drift_int, hΛ_sde⟩
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  let σ : Fin N → ℝ≥0 → Ω → ℝ := fun i s ω ↦ Real.sqrt (2 * Λ i s ω)
  let b : Fin N → ℝ≥0 → Ω → ℝ :=
    fun i s ω ↦ betaLaguerreDrift N α (2 * c / (N : ℝ)) i (fun j ↦ Λ j s ω)
  have hσ_loc (i : Fin N) : LocallyBrownianIntegrable ℱ P (σ i) :=
    locallyBrownianIntegrable_of_continuous (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact Real.continuous_sqrt.stronglyMeasurable.comp_measurable
        ((hΛ_pred i).const_mul 2).measurable)
      ((hΛ_cont i).mono fun _ h ↦ Real.continuous_sqrt.comp (continuous_const.mul h))
  have hH_loc (i : Fin N) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv f (Λ i s ω) * σ i s ω) :=
    locallyBrownianIntegrable_of_continuous (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (hdf_cont.stronglyMeasurable.comp_measurable (hΛ_pred i).measurable).mul
        (hσ_loc i).isStronglyPredictable)
      ((hΛ_cont i).mono fun _ h ↦
        (hdf_cont.comp h).mul (Real.continuous_sqrt.comp (continuous_const.mul h)))
  have hstoch_eq (i : Fin N) :
      (fun t ω ↦ (N : ℝ)⁻¹ * (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ deriv f (Λ i s ω') * σ i s ω') t ω) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (N : ℝ)⁻¹ * σ i s ω' * deriv f (Λ i s ω')) :=
    ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_const_mul_indist (hc i) (N : ℝ)⁻¹
      (hH_loc i)).symm.trans <|
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hc i)
      ((hH_loc i).const_mul (N : ℝ)⁻¹)
      (by let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact ((hσ_loc i).isStronglyPredictable.const_mul (N : ℝ)⁻¹).mul
            (hdf_cont.stronglyMeasurable.comp_measurable (hΛ_pred i).measurable))
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by ring
  have hdrift_int (i : Fin N) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ deriv f (Λ i s ω) * b i s ω +
        (1 / 2) * deriv (deriv f) (Λ i s ω) * (σ i s ω) ^ 2) (Iic t) nnvolume := by
    filter_upwards [hΛ_cont i, ae_all_iff.mpr fun n : ℕ ↦ hΛ_drift_int i (n : ℝ≥0)] with ω hcω hbn t
    obtain ⟨n, hle⟩ := exists_nat_ge (t : ℝ)
    exact (integrableOn_Iic_continuous_mul (hdf_cont.comp hcω)
      ((hbn n).mono_set (Iic_subset_Iic.mpr (NNReal.coe_le_coe.mp hle)))).add
      (integrableOn_Iic_of_continuous ((continuous_const.mul (hddf_cont.comp hcω)).mul
        ((Real.continuous_sqrt.comp (continuous_const.mul hcω)).pow 2)) t)
  filter_upwards [ae_all_iff.mpr fun i ↦ ito_formula_all (hB.coord_isFilteredPreBrownianReal i)
    (hc i) hf (hΛ_pred i) (hΛ_cont i) (hσ_loc i) (hΛ_drift_int i) (hΛ_sde i),
    ae_all_iff.mpr hstoch_eq, ae_all_iff.mpr hdrift_int, hΛ_W, hΛ_strict]
    with ω hitoω hstω hdintω hWω hstrictω t
  simp_rw [integral_empiricalMeasureOfFintype_real]; rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [show ∑ i : Fin N, (f (Λ i t ω) - f (Λ i 0 ω)) =
      (∑ i : Fin N, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ deriv f (Λ i s ω') * σ i s ω') t ω) +
      ∫ s in Iic t, ∑ i : Fin N, (deriv f (Λ i s ω) * b i s ω +
        (1 / 2) * deriv (deriv f) (Λ i s ω) * (σ i s ω) ^ 2) ∂nnvolume by
      have hsum_eq : ∑ i : Fin N, (f (Λ i t ω) - f (Λ i 0 ω)) =
          (∑ i : Fin N, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ deriv f (Λ i s ω') * σ i s ω') t ω) +
          ∑ i : Fin N, ∫ s in Iic t, (deriv f (Λ i s ω) * b i s ω +
            (1 / 2) * deriv (deriv f) (Λ i s ω) * (σ i s ω) ^ 2) ∂nnvolume := by
        simp_rw [fun i ↦ hitoω i t, Finset.sum_add_distrib]; rfl
      rw [hsum_eq, ← integral_finsetSum Finset.univ fun i _ ↦ hdintω i t],
    mul_add, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hstω i t,
    ← multiLocalItoIntegral_apply hB, ← integral_const_mul]
  congr 1; refine setIntegral_congr_ae measurableSet_Iic (hstrictω.mono fun s hs _ ↦ ?_)
  simp_rw [show ∀ i : Fin N,
      deriv f (Λ i s ω) * b i s ω + (1 / 2) * deriv (deriv f) (Λ i s ω) * (σ i s ω) ^ 2 =
        (α * deriv f (Λ i s ω) - Λ i s ω * deriv f (Λ i s ω) +
          Λ i s ω * deriv (deriv f) (Λ i s ω)) +
        deriv f (Λ i s ω) * ((c / (N : ℝ)) *
          ∑ j ∈ Finset.univ.erase i, (2 * Λ i s ω) / (Λ i s ω - Λ j s ω)) from fun i ↦ by
      dsimp only [σ, b]
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) ((hWω s).1 i)), betaLaguerreDrift_def]; ring,
    Finset.sum_add_distrib, mul_add]
  rw [symmetrized_interaction_sum hN c (deriv f) (deriv (deriv f))
    (strictWeylChamberB_injective hs)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
/-- Test-function class for the β-Laguerre limiting equation: `C²(ℝ)` functions with
`f`, `f'`, `f''`, `x f'`, and `x f''` uniformly bounded on `ℝ`. -/
def IsBoundedC2LinearWeighted (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ (∃ C, ∀ x, |deriv f x| ≤ C) ∧
    (∃ C, ∀ x, |deriv (deriv f) x| ≤ C) ∧ (∃ C, ∀ x, |x * deriv f x| ≤ C) ∧
    (∃ C, ∀ x, |x * deriv (deriv f) x| ≤ C)
@[simp low, grind =]
theorem isBoundedC2LinearWeighted_iff {f : ℝ → ℝ} :
    IsBoundedC2LinearWeighted f ↔ ContDiff ℝ 2 f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧
      (∃ C, ∀ x, |deriv f x| ≤ C) ∧ (∃ C, ∀ x, |deriv (deriv f) x| ≤ C) ∧
      (∃ C, ∀ x, |x * deriv f x| ≤ C) ∧ (∃ C, ∀ x, |x * deriv (deriv f) x| ≤ C) := Iff.rfl
/-- Weak-form limiting integro-differential equation for the high-temperature β-Laguerre
empirical measure flow in `C([0, T], P(ℝ_{≥ 0}))`. -/
def SatisfiesBetaLaguerreLimitingEq (α c T : ℝ) (μ : ℝ → ProbabilityMeasure ℝ) : Prop :=
  ContinuousOn μ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, (μ t : Measure ℝ) (Iio 0) = 0) ∧
    ∀ f : ℝ → ℝ, IsBoundedC2LinearWeighted f → ∀ t ∈ Icc 0 T,
      ∫ x, f x ∂(μ t : Measure ℝ) = ∫ x, f x ∂(μ 0 : Measure ℝ) +
        (∫ s in (0 : ℝ)..t, ∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x)
          ∂(μ s : Measure ℝ)) +
        c * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
          (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
          ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)
@[simp low, grind =]
theorem satisfiesBetaLaguerreLimitingEq_iff {α c T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ} :
    SatisfiesBetaLaguerreLimitingEq α c T μ ↔
      ContinuousOn μ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, (μ t : Measure ℝ) (Iio 0) = 0) ∧
        ∀ f : ℝ → ℝ, IsBoundedC2LinearWeighted f → ∀ t ∈ Icc 0 T,
          ∫ x, f x ∂(μ t : Measure ℝ) = ∫ x, f x ∂(μ 0 : Measure ℝ) +
            (∫ s in (0 : ℝ)..t, ∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x)
              ∂(μ s : Measure ℝ)) +
            c * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
              (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
              ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ) := Iff.rfl
/-- Exact complex kernel identity for the linear operator applied to `f_z(x) = (x - z)⁻¹`. -/
theorem resolvent_linear_operator_identity (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    (α : ℂ) * (-((x : ℂ) - z)⁻¹ ^ 2) - (x : ℂ) * (-((x : ℂ) - z)⁻¹ ^ 2) +
        (x : ℂ) * (2 * ((x : ℂ) - z)⁻¹ ^ 3) =
      ((x : ℂ) - z)⁻¹ + (2 + z - (α : ℂ)) * ((x : ℂ) - z)⁻¹ ^ 2 +
        2 * z * ((x : ℂ) - z)⁻¹ ^ 3 := by
  have hxz : (x : ℂ) - z ≠ 0 := fun h ↦ hz (by simpa using (congrArg Complex.im h).symm)
  field_simp [hxz]; ring
/-- Exact complex divided-difference identity for `x ↦ -x (x - z)⁻²` (on and off diagonal). -/
theorem resolvent_dividedDiff_identity {z : ℂ} (hz : z.im ≠ 0) (x y : ℝ) :
    (if x = y then (x : ℂ) * (2 * ((x : ℂ) - z)⁻¹ ^ 3) + (-((x : ℂ) - z)⁻¹ ^ 2)
      else ((x : ℂ) * (-((x : ℂ) - z)⁻¹ ^ 2) - (y : ℂ) * (-((y : ℂ) - z)⁻¹ ^ 2)) /
        ((x : ℂ) - (y : ℂ))) =
      ((x : ℂ) - z)⁻¹ * ((y : ℂ) - z)⁻¹ + z * ((x : ℂ) - z)⁻¹ ^ 2 * ((y : ℂ) - z)⁻¹ +
        z * ((x : ℂ) - z)⁻¹ * ((y : ℂ) - z)⁻¹ ^ 2 := by
  have hxz : (x : ℂ) - z ≠ 0 := fun h ↦ hz (by simpa using (congrArg Complex.im h).symm)
  have hyz : (y : ℂ) - z ≠ 0 := fun h ↦ hz (by simpa using (congrArg Complex.im h).symm)
  by_cases hxy : x = y
  · subst hxy; rw [ite_eq_left rfl]; field_simp [hxz]; ring
  · rw [ite_eq_right hxy]
    have hxyC : (x : ℂ) - (y : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hxy)
    field_simp [hxz, hyz, hxyC]; ring

private lemma resolvent_eq_inv (z : ℂ) (x : ℝ) : resolvent (R := ℝ) z x = ((x : ℂ) - z)⁻¹ := by
  simp [resolvent, Ring.inverse_eq_inv']
private lemma continuous_inv_sub_pow {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    Continuous (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ ^ k) :=
  ((Complex.continuous_ofReal.sub continuous_const).inv₀
    (fun x h ↦ hz (by simpa using (congrArg Complex.im h).symm))).pow k
private lemma norm_inv_sub_le {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : ‖((x : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  simpa only [resolvent_eq_inv] using Complex.norm_resolvent_real_le z x hz
private lemma norm_inv_sub_pow_le {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) (k : ℕ) :
    ‖((x : ℂ) - z)⁻¹ ^ k‖ ≤ |z.im|⁻¹ ^ k := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inv_sub_le hz x) k
private lemma integrable_inv_sub_pow {ν : Measure ℝ} [IsFiniteMeasure ν] {z : ℂ} (hz : z.im ≠ 0)
    (k : ℕ) : Integrable (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ ^ k) ν :=
  Integrable.of_bound (continuous_inv_sub_pow hz k).aestronglyMeasurable (|z.im|⁻¹ ^ k)
    (.of_forall fun x ↦ norm_inv_sub_pow_le hz x k)
/-- First complex derivative of `MeasureTheory.resolventTransform ν` off the real axis. -/
theorem hasDerivAt_resolventTransform_im_ne_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (resolventTransform ν) (∫ x : ℝ, ((x : ℂ) - z)⁻¹ ^ 2 ∂ν) z := by
  simpa only [resolvent_eq_inv] using hasDerivAt_resolventTransform (μ := ν) z
    (by rintro ⟨x, -, hx⟩; exact hz (by simpa using (congrArg Complex.im hx).symm))
/-- Second complex derivative of `MeasureTheory.resolventTransform ν` off the real axis. -/
theorem hasDerivAt_deriv_resolventTransform_im_ne_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (deriv (resolventTransform ν)) (∫ x : ℝ, 2 * ((x : ℂ) - z)⁻¹ ^ 3 ∂ν) z := by
  let r : ℝ := |z.im| / 2; have hr : 0 < r := half_pos (abs_pos.mpr hz)
  have hs_nhds : Metric.ball z r ∈ 𝓝 z := Metric.ball_mem_nhds z hr
  have hw_im {w : ℂ} (hw : w ∈ Metric.ball z r) : r ≤ |w.im| := by
    have him := (Complex.abs_im_le_norm (w - z)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    have htri := abs_sub_abs_le_abs_sub z.im w.im
    rw [Complex.sub_im, abs_sub_comm] at him; dsimp only [r] at him ⊢; linarith
  have hw_ne {w : ℂ} (hw : w ∈ Metric.ball z r) : w.im ≠ 0 := fun h0 ↦ by
    have := hw_im hw; rw [h0, abs_zero] at this; linarith
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem hs_nhds fun w hw ↦
    (hasDerivAt_resolventTransform_im_ne_zero (ν := ν) (hw_ne hw)).deriv)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun w x ↦ 2 * ((x : ℂ) - w)⁻¹ ^ 3)
    hs_nhds (Filter.eventually_of_mem hs_nhds fun w hw ↦
      (continuous_inv_sub_pow (hw_ne hw) 2).aestronglyMeasurable) (integrable_inv_sub_pow hz 2)
    (continuous_const.mul (continuous_inv_sub_pow hz 3)).aestronglyMeasurable
    (.of_forall fun x w hw ↦ by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 from Complex.norm_of_nonneg (by norm_num), norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_inv_sub_le (hw_ne hw) x).trans (inv_anti₀ hr (hw_im hw))) 3) (by norm_num))
    (integrable_const (2 * r⁻¹ ^ 3)) (.of_forall fun x w hw ↦ by
      have hxw : (x : ℂ) - w ≠ 0 := fun h ↦ hw_ne hw (by simpa using (congrArg Complex.im h).symm)
      have h1 : HasDerivAt (fun u : ℂ ↦ ((x : ℂ) - u)⁻¹) (((x : ℂ) - w)⁻¹ ^ 2) w := by
        convert (show HasDerivAt (fun u : ℂ ↦ (x : ℂ) - u) (-1) w by
          simpa using (hasDerivAt_id w).const_sub (x : ℂ)).inv hxw using 1; field_simp [hxw]
      convert h1.pow 2 using 1; ring)).2

private lemma isBoundedC2LinearWeighted_resolvent_part {z : ℂ} (hz : z.im ≠ 0) (L : ℂ →L[ℝ] ℝ) :
    IsBoundedC2LinearWeighted (fun x : ℝ ↦ L (((x : ℂ) - z)⁻¹)) ∧
      (∀ x : ℝ, deriv (fun u : ℝ ↦ L (((u : ℂ) - z)⁻¹)) x = L (-((x : ℂ) - z)⁻¹ ^ 2)) ∧
      (∀ x : ℝ, deriv (deriv (fun u : ℝ ↦ L (((u : ℂ) - z)⁻¹))) x =
        L (2 * ((x : ℂ) - z)⁻¹ ^ 3)) := by
  have hne (x : ℝ) : (x : ℂ) - z ≠ 0 := fun h ↦ hz (by simpa using (congrArg Complex.im h).symm)
  have hd1 (x : ℝ) : HasDerivAt (fun u : ℝ ↦ ((u : ℂ) - z)⁻¹) (-((x : ℂ) - z)⁻¹ ^ 2) x := by
    convert (show HasDerivAt (fun u : ℝ ↦ (u : ℂ) - z) 1 x by
      simpa using Complex.ofRealCLM.hasDerivAt.sub_const z).inv (hne x) using 1; field_simp [hne x]
  have hd2 (x : ℝ) : HasDerivAt (fun u : ℝ ↦ -((u : ℂ) - z)⁻¹ ^ 2) (2 * ((x : ℂ) - z)⁻¹ ^ 3) x := by
    convert (show HasDerivAt (fun u : ℝ ↦ ((u : ℂ) - z)⁻¹ ^ 2) (-(2 * ((x : ℂ) - z)⁻¹ ^ 3)) x by
      convert (hd1 x).pow 2 using 1; ring).neg using 1; ring
  have hd1_L (x : ℝ) : HasDerivAt (fun u : ℝ ↦ L (((u : ℂ) - z)⁻¹))
      (L (-((x : ℂ) - z)⁻¹ ^ 2)) x := L.hasFDerivAt.comp_hasDerivAt x (hd1 x)
  have hd2_L (x : ℝ) : HasDerivAt (deriv (fun u : ℝ ↦ L (((u : ℂ) - z)⁻¹)))
      (L (2 * ((x : ℂ) - z)⁻¹ ^ 3)) x := by
    rw [show deriv (fun u : ℝ ↦ L (((u : ℂ) - z)⁻¹)) = fun u : ℝ ↦ L (-((u : ℂ) - z)⁻¹ ^ 2) from
      funext fun u ↦ (hd1_L u).deriv]
    exact L.hasFDerivAt.comp_hasDerivAt x (hd2 x)
  have hxz (x : ℝ) : (x : ℂ) * ((x : ℂ) - z)⁻¹ = 1 + z * ((x : ℂ) - z)⁻¹ := by
    field_simp [hne x]; ring
  have hn2 : ‖(2 : ℂ)‖ = 2 := Complex.norm_of_nonneg (by norm_num)
  refine ⟨⟨L.contDiff.comp ((Complex.ofRealCLM.contDiff.sub contDiff_const).inv hne),
    ⟨‖L‖ * |z.im|⁻¹, fun x ↦ (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_inv_sub_le hz x) (norm_nonneg L))⟩,
    ⟨‖L‖ * |z.im|⁻¹ ^ 2, fun x ↦ by
      rw [(hd1_L x).deriv]; exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (by rw [norm_neg]; exact norm_inv_sub_pow_le hz x 2) (norm_nonneg L))⟩,
    ⟨‖L‖ * (2 * |z.im|⁻¹ ^ 3), fun x ↦ by
      rw [(hd2_L x).deriv]; exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (by
          rw [norm_mul, hn2]
          exact mul_le_mul_of_nonneg_left (norm_inv_sub_pow_le hz x 3) (by norm_num))
        (norm_nonneg L))⟩,
    ⟨‖L‖ * (|z.im|⁻¹ + ‖z‖ * |z.im|⁻¹ ^ 2), fun x ↦ by
      rw [(hd1_L x).deriv, ← smul_eq_mul, ← L.map_smul]
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
      rw [Complex.real_smul, show (x : ℂ) * -((x : ℂ) - z)⁻¹ ^ 2 =
        -(((x : ℂ) * ((x : ℂ) - z)⁻¹) * ((x : ℂ) - z)⁻¹) by ring, hxz x,
        show -((1 + z * ((x : ℂ) - z)⁻¹) * ((x : ℂ) - z)⁻¹) =
          -(((x : ℂ) - z)⁻¹ + z * ((x : ℂ) - z)⁻¹ ^ 2) by ring, norm_neg]
      exact (norm_add_le _ _).trans (add_le_add (norm_inv_sub_le hz x) (by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_inv_sub_pow_le hz x 2) (norm_nonneg z)))⟩,
    ⟨‖L‖ * (2 * |z.im|⁻¹ ^ 2 + 2 * ‖z‖ * |z.im|⁻¹ ^ 3), fun x ↦ by
      rw [(hd2_L x).deriv, ← smul_eq_mul, ← L.map_smul]
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
      rw [Complex.real_smul, show (x : ℂ) * (2 * ((x : ℂ) - z)⁻¹ ^ 3) =
        2 * (((x : ℂ) * ((x : ℂ) - z)⁻¹) * ((x : ℂ) - z)⁻¹ ^ 2) by ring, hxz x,
        show 2 * ((1 + z * ((x : ℂ) - z)⁻¹) * ((x : ℂ) - z)⁻¹ ^ 2) =
          2 * ((x : ℂ) - z)⁻¹ ^ 2 + 2 * z * ((x : ℂ) - z)⁻¹ ^ 3 by ring]
      exact (norm_add_le _ _).trans (add_le_add
        (by rw [norm_mul, hn2]
            exact mul_le_mul_of_nonneg_left (norm_inv_sub_pow_le hz x 2) (by norm_num))
        (by rw [norm_mul, norm_mul, hn2]
            exact mul_le_mul_of_nonneg_left (norm_inv_sub_pow_le hz x 3) (by positivity)))⟩⟩,
    fun x ↦ (hd1_L x).deriv, fun x ↦ (hd2_L x).deriv⟩

private lemma continuousOn_integral_pow_resolvent {T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hμ : ContinuousOn μ (Icc 0 T)) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ContinuousOn (fun s ↦ ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ^ k ∂(μ s : Measure ℝ)) (Icc 0 T) :=
  (continuous_iff_continuousAt.mpr fun _ ↦
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp continuous_id.continuousAt
      ⟨⟨fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ ^ k, continuous_inv_sub_pow hz k⟩, 2 * |z.im|⁻¹ ^ k,
        fun x y ↦ by
          rw [dist_eq_norm]
          linarith [norm_sub_le (((x : ℂ) - z)⁻¹ ^ k) (((y : ℂ) - z)⁻¹ ^ k),
            norm_inv_sub_pow_le hz x k, norm_inv_sub_pow_le hz y k]⟩)
    |>.comp_continuousOn hμ
private lemma integral_L_add_add_three (L : ℂ →L[ℝ] ℝ) {ν : Measure ℝ} {f₁ f₂ f₃ : ℝ → ℂ}
    (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν) (h₃ : Integrable f₃ ν) :
    ∫ x, L (f₁ x + f₂ x + f₃ x) ∂ν = L ((∫ x, f₁ x ∂ν) + (∫ x, f₂ x ∂ν) + ∫ x, f₃ x ∂ν) := by
  change ∫ x, L ((f₁ + f₂ + f₃) x) ∂ν = _
  rw [L.integral_comp_comm ((h₁.add h₂).add h₃)]; congr 1
  exact (integral_add (h₁.add h₂) h₃).trans (congrArg (· + _) (integral_add h₁ h₂))
private lemma continuousOn_resolvent_pde_terms {α T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hμ : ContinuousOn μ (Icc 0 T)) {z : ℂ} (hz : z.im ≠ 0) :
    ContinuousOn (fun s ↦ resolventTransform (μ s : Measure ℝ) z +
        (2 + z - (α : ℂ)) * deriv (resolventTransform (μ s : Measure ℝ)) z +
        z * deriv (deriv (resolventTransform (μ s : Measure ℝ))) z) (Icc 0 T) ∧
      ContinuousOn (fun s ↦ resolventTransform (μ s : Measure ℝ) z ^ 2 +
        2 * z * resolventTransform (μ s : Measure ℝ) z *
          deriv (resolventTransform (μ s : Measure ℝ)) z) (Icc 0 T) := by
  have hS : ContinuousOn (fun s ↦ resolventTransform (μ s : Measure ℝ) z) (Icc 0 T) :=
    (continuousOn_integral_pow_resolvent hμ hz 1).congr fun s _ ↦ by
      simp only [resolventTransform_apply, resolvent_eq_inv, pow_one]
  have hS1 : ContinuousOn (fun s ↦ deriv (resolventTransform (μ s : Measure ℝ)) z) (Icc 0 T) :=
    (continuousOn_integral_pow_resolvent hμ hz 2).congr fun s _ ↦
      (hasDerivAt_resolventTransform_im_ne_zero (ν := (μ s : Measure ℝ)) hz).deriv
  have hS2 : ContinuousOn
      (fun s ↦ deriv (deriv (resolventTransform (μ s : Measure ℝ))) z) (Icc 0 T) :=
    (ContinuousOn.mul (continuousOn_const (c := (2 : ℂ)))
      (continuousOn_integral_pow_resolvent hμ hz 3)).congr fun s _ ↦ by
        dsimp only [Pi.mul_apply]
        rw [(hasDerivAt_deriv_resolventTransform_im_ne_zero (ν := (μ s : Measure ℝ)) hz).deriv,
          integral_const_mul]
  exact ⟨(hS.add (continuousOn_const.mul hS1)).add (continuousOn_const.mul hS2),
    (hS.pow 2).add ((continuousOn_const.mul hS).mul hS1)⟩

/-- **Stieltjes transform PDE (integral form)** for solutions of the limiting β-Laguerre
integro-differential equation on `ℂ \ ℝ`. -/
theorem resolventTransform_pde_integral_of_limitingEq {α c T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hμ : SatisfiesBetaLaguerreLimitingEq α c T μ) {z : ℂ} (hz : z.im ≠ 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    resolventTransform (μ t : Measure ℝ) z - resolventTransform (μ 0 : Measure ℝ) z =
      ∫ s in (0 : ℝ)..t, (resolventTransform (μ s : Measure ℝ) z +
        (2 + z - (α : ℂ)) * deriv (resolventTransform (μ s : Measure ℝ)) z +
        z * deriv (deriv (resolventTransform (μ s : Measure ℝ))) z +
        (c : ℂ) * (resolventTransform (μ s : Measure ℝ) z ^ 2 +
          2 * z * resolventTransform (μ s : Measure ℝ) z *
            deriv (resolventTransform (μ s : Measure ℝ)) z)) := by
  let S (s : ℝ) : ℂ := resolventTransform (μ s : Measure ℝ) z
  let S1 (s : ℝ) : ℂ := deriv (resolventTransform (μ s : Measure ℝ)) z
  let S2 (s : ℝ) : ℂ := deriv (deriv (resolventTransform (μ s : Measure ℝ))) z
  let A (s : ℝ) : ℂ := S s + (2 + z - (α : ℂ)) * S1 s + z * S2 s
  let B (s : ℝ) : ℂ := S s ^ 2 + 2 * z * S s * S1 s
  have hS_eq (s : ℝ) : S s = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂(μ s : Measure ℝ) := by
    simp only [S, resolventTransform_apply, resolvent_eq_inv]
  have hS1_eq (s : ℝ) :=
    (hasDerivAt_resolventTransform_im_ne_zero (ν := (μ s : Measure ℝ)) hz).deriv
  have hS2_eq (s : ℝ) :=
    (hasDerivAt_deriv_resolventTransform_im_ne_zero (ν := (μ s : Measure ℝ)) hz).deriv
  obtain ⟨hA_cont, hB_cont⟩ := continuousOn_resolvent_pde_terms (α := α) hμ.1 hz
  have hsub : Set.uIcc 0 t ⊆ Icc 0 T := by rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hA_int : IntervalIntegrable A volume 0 t := (hA_cont.mono hsub).intervalIntegrable
  have hB_int : IntervalIntegrable B volume 0 t := (hB_cont.mono hsub).intervalIntegrable
  have hL_eq (L : ℂ →L[ℝ] ℝ) : L (S t - S 0) = L (∫ s in (0 : ℝ)..t, (A s + (c : ℂ) * B s)) := by
    obtain ⟨hf_bdd, hd1, hd2⟩ := isBoundedC2LinearWeighted_resolvent_part hz L
    let g : ℝ → ℝ := fun x ↦ L (((x : ℂ) - z)⁻¹)
    have heq := hμ.2.2 g hf_bdd t ht
    have hpow1 (s : ℝ) : Integrable (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹) (μ s : Measure ℝ) := by
      simpa only [pow_one] using integrable_inv_sub_pow (ν := (μ s : Measure ℝ)) hz 1
    have hpow2 (s : ℝ) := integrable_inv_sub_pow (ν := (μ s : Measure ℝ)) hz 2
    have hpow3 (s : ℝ) := integrable_inv_sub_pow (ν := (μ s : Measure ℝ)) hz 3
    have hterm_A (s : ℝ) :
        ∫ x, (α * deriv g x - x * deriv g x + x * deriv (deriv g) x) ∂(μ s : Measure ℝ) =
        L (A s) := by
      simp_rw [show ∀ x : ℝ, α * deriv g x - x * deriv g x + x * deriv (deriv g) x =
        L (((x : ℂ) - z)⁻¹ + (2 + z - (α : ℂ)) * ((x : ℂ) - z)⁻¹ ^ 2 +
          2 * z * ((x : ℂ) - z)⁻¹ ^ 3) from fun x ↦ by
        rw [hd1 x, hd2 x, ← resolvent_linear_operator_identity α hz x, map_add, map_sub,
          ← Complex.real_smul, ← Complex.real_smul, ← Complex.real_smul,
          L.map_smul, L.map_smul, L.map_smul]; simp only [smul_eq_mul]]
      rw [integral_L_add_add_three L (hpow1 s) ((hpow2 s).const_mul _) ((hpow3 s).const_mul _),
        integral_const_mul, ← hS_eq s, ← hS1_eq s,
        show ∫ x : ℝ, 2 * z * ((x : ℂ) - z)⁻¹ ^ 3 ∂(μ s : Measure ℝ) = z * S2 s from by
          rw [show S2 s = _ from hS2_eq s, ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun _ ↦ by ring)]
    have hterm_B (s : ℝ) :
        ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv g u)
          (fun u ↦ u * deriv (deriv g) u + deriv g u) x y
          ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ) = L (B s) := by
      simp_rw [show ∀ x y : ℝ, dividedDiff (fun u ↦ u * deriv g u)
          (fun u ↦ u * deriv (deriv g) u + deriv g u) x y =
          L (((x : ℂ) - z)⁻¹ * ((y : ℂ) - z)⁻¹ + z * ((x : ℂ) - z)⁻¹ ^ 2 * ((y : ℂ) - z)⁻¹ +
            z * ((x : ℂ) - z)⁻¹ * ((y : ℂ) - z)⁻¹ ^ 2) from fun x y ↦ by
        rw [← resolvent_dividedDiff_identity hz x y, dividedDiff_def]
        by_cases hxy : x = y
        · rw [ite_eq_left hxy, ite_eq_left hxy, hd1 x, hd2 x, map_add, ← Complex.real_smul,
            L.map_smul, smul_eq_mul]
        · rw [ite_eq_right hxy, ite_eq_right hxy, hd1 x, hd1 y]
          have hsub' : ((x : ℂ) * -((x : ℂ) - z)⁻¹ ^ 2 - (y : ℂ) * -((y : ℂ) - z)⁻¹ ^ 2) /
              ((x : ℂ) - (y : ℂ)) = ((x - y)⁻¹ : ℝ) •
              ((x : ℂ) * -((x : ℂ) - z)⁻¹ ^ 2 - (y : ℂ) * -((y : ℂ) - z)⁻¹ ^ 2) := by
            rw [Complex.real_smul, div_eq_inv_mul]; push_cast; rfl
          rw [hsub', L.map_smul, map_sub, ← Complex.real_smul, ← Complex.real_smul,
            L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]]
      simp_rw [show ∀ x : ℝ, ∫ y, L (((x : ℂ) - z)⁻¹ * ((y : ℂ) - z)⁻¹ +
          z * ((x : ℂ) - z)⁻¹ ^ 2 * ((y : ℂ) - z)⁻¹ +
          z * ((x : ℂ) - z)⁻¹ * ((y : ℂ) - z)⁻¹ ^ 2) ∂(μ s : Measure ℝ) =
        L (((x : ℂ) - z)⁻¹ * S s + z * ((x : ℂ) - z)⁻¹ ^ 2 * S s +
          z * ((x : ℂ) - z)⁻¹ * S1 s) from fun x ↦ by
        rw [integral_L_add_add_three L ((hpow1 s).const_mul _) ((hpow1 s).const_mul _)
          ((hpow2 s).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
          ← hS_eq s, ← show S1 s = _ from hS1_eq s]]
      rw [integral_L_add_add_three L ((hpow1 s).mul_const _) (((hpow2 s).const_mul _).mul_const _)
        (((hpow1 s).const_mul _).mul_const _), integral_mul_const, integral_mul_const,
        integral_mul_const, integral_const_mul, integral_const_mul, ← hS_eq s,
        ← show S1 s = _ from hS1_eq s]
      congr 1; dsimp only [B]; ring
    simp_rw [show ∀ s : ℝ, ∫ x, g x ∂(μ s : Measure ℝ) = L (S s) from fun s ↦ by
      rw [L.integral_comp_comm (hpow1 s), ← hS_eq s], hterm_A, hterm_B] at heq
    rw [intervalIntegral.integral_add hA_int (hB_int.const_mul (c : ℂ)),
      intervalIntegral.integral_const_mul, map_sub, map_add, ← Complex.real_smul, L.map_smul,
      smul_eq_mul, ← L.intervalIntegral_comp_comm hA_int, ← L.intervalIntegral_comp_comm hB_int]
    linarith
  exact Complex.ext (hL_eq Complex.reCLM) (hL_eq Complex.imCLM)

/-- **Stieltjes transform PDE (differential form)** for solutions of the limiting β-Laguerre
integro-differential equation on `ℂ \ ℝ`. -/
theorem hasDerivAt_resolventTransform_of_limitingEq {α c T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hμ : SatisfiesBetaLaguerreLimitingEq α c T μ) {z : ℂ} (hz : z.im ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ resolventTransform (μ s : Measure ℝ) z)
      (resolventTransform (μ t : Measure ℝ) z +
        (2 + z - (α : ℂ)) * deriv (resolventTransform (μ t : Measure ℝ)) z +
        z * deriv (deriv (resolventTransform (μ t : Measure ℝ))) z +
        (c : ℂ) * (resolventTransform (μ t : Measure ℝ) z ^ 2 +
          2 * z * resolventTransform (μ t : Measure ℝ) z *
            deriv (resolventTransform (μ t : Measure ℝ)) z)) t := by
  obtain ⟨hA_cont, hB_cont⟩ := continuousOn_resolvent_pde_terms (α := α) hμ.1 hz
  have hG_cont := hA_cont.add ((continuousOn_const (c := (c : ℂ))).mul hB_cont)
  have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  exact ((intervalIntegral.integral_hasDerivAt_right
    (hG_cont.mono (by rw [Set.uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)
      |>.intervalIntegrable)
    ((hG_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hG_cont.continuousAt hnhds)).const_add (resolventTransform (μ 0 : Measure ℝ) z))
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun _ hs ↦
      eq_add_of_sub_eq' (resolventTransform_pde_integral_of_limitingEq hμ hz hs))
end EmpiricalItoAndStieltjesPDE
/-! ### 4. Moment SDEs, Variation-of-Constants Formula, and Martingale Convergence (Section 3.3) -/
section MomentSDEAndMartingaleBounds

/-- The lower-order moment drift `F_k^{(N)}(x)` of the `k`-th empirical moment SDE. -/
def betaLaguerreMomentDrift (N : ℕ) (α c : ℝ) (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  ((k : ℝ) * (α + (k : ℝ) - 1) - c * (k : ℝ) ^ 2 / (N : ℝ)) * empiricalMoment N x (k - 1) +
    c * (k : ℝ) * ∑ r ∈ Finset.range k, empiricalMoment N x r * empiricalMoment N x (k - 1 - r)
theorem betaLaguerreMomentDrift_def (N : ℕ) (α c : ℝ) (k : ℕ) (x : Fin N → ℝ) :
    betaLaguerreMomentDrift N α c k x =
      ((k : ℝ) * (α + (k : ℝ) - 1) - c * (k : ℝ) ^ 2 / (N : ℝ)) * empiricalMoment N x (k - 1) +
        c * (k : ℝ) * ∑ r ∈ Finset.range k,
          empiricalMoment N x r * empiricalMoment N x (k - 1 - r) := rfl

/-- Uniform linear upper bound on `F_k^{(N)}(x)` in terms of `S_{k-1}(x)`. -/
theorem betaLaguerreMomentDrift_le {N : ℕ} (hN : 0 < N) {α c : ℝ} (hc : 0 ≤ c) {k : ℕ}
    (hk : 1 ≤ k) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    betaLaguerreMomentDrift N α c k x ≤
      ((k : ℝ) * (|α| + (k : ℝ)) + c * (k : ℝ) ^ 2) * empiricalMoment N x (k - 1) := by
  rw [betaLaguerreMomentDrift_def]
  have hsum_le : ∑ r ∈ Finset.range k, empiricalMoment N x r * empiricalMoment N x (k - 1 - r) ≤
      (k : ℝ) * empiricalMoment N x (k - 1) :=
    (Finset.sum_le_sum fun r hr ↦ by
      have hadd : r + (k - 1 - r) = k - 1 :=
        Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hr))
      simpa only [hadd] using empiricalMoment_mul_le hN hx r (k - 1 - r)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hcoeff : (k : ℝ) * (α + (k : ℝ) - 1) - c * (k : ℝ) ^ 2 / (N : ℝ) ≤
      (k : ℝ) * (|α| + (k : ℝ)) := by
    have : 0 ≤ c * (k : ℝ) ^ 2 / (N : ℝ) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) k, le_abs_self α]
  nlinarith [mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hc (Nat.cast_nonneg (α := ℝ) k)),
    mul_le_mul_of_nonneg_right hcoeff (empiricalMoment_nonneg hx (k - 1))]

/-- The `k`-th moment martingale integrand `(k / N) * √(2 Λ_i) * Λ_i^{k - 1}`. -/
def betaLaguerreMomentIntegrand {N : ℕ} {Ω : Type*} (k : ℕ) (Λ : Fin N → ℝ≥0 → Ω → ℝ)
    (i : Fin N) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ((k : ℝ) / (N : ℝ)) * Real.sqrt (2 * Λ i s ω) * (Λ i s ω) ^ (k - 1)
@[simp, grind =]
theorem betaLaguerreMomentIntegrand_apply {N : ℕ} {Ω : Type*} (k : ℕ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) (i : Fin N) (s : ℝ≥0) (ω : Ω) :
    betaLaguerreMomentIntegrand k Λ i s ω =
      ((k : ℝ) / (N : ℝ)) * Real.sqrt (2 * Λ i s ω) * (Λ i s ω) ^ (k - 1) := rfl

/-- The `k`-th moment `L²`-martingale `M_k^{(N)}(t) = ∑_i ∫₀^t (k/N) √(2 Λ_i) Λ_i^{k-1} dB_i`. -/
def betaLaguerreMomentMartingale {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (k : ℕ) (Λ : Fin N → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  indepMultiIto hB (betaLaguerreMomentIntegrand k Λ)
theorem betaLaguerreMomentMartingale_def {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (k : ℕ) (Λ : Fin N → ℝ≥0 → Ω → ℝ) :
    betaLaguerreMomentMartingale hB k Λ = indepMultiIto hB (betaLaguerreMomentIntegrand k Λ) := rfl
@[simp, grind =]
theorem betaLaguerreMomentMartingale_apply {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (k : ℕ) (Λ : Fin N → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    betaLaguerreMomentMartingale hB k Λ t ω =
      indepMultiIto hB (betaLaguerreMomentIntegrand k Λ) t ω := rfl

section MomentSDEHelpers
variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integrable_prod_nonneg_of_bound [IsProbabilityMeasure P] {A : Set ℝ≥0}
    (hA : MeasurableSet A) {T : ℝ≥0} (hAT : A ⊆ Iic T) {F : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ F) (hnn : ∀ᵐ ω ∂P, ∀ s, 0 ≤ F s ω)
    (hint : ∀ s ≤ T, Integrable (F s) P) {D : ℝ} (hD : ∀ s ≤ T, ∫ ω, F s ω ∂P ≤ D) :
    Integrable (Function.uncurry F) ((nnvolume.restrict A).prod P) := by
  have : IsFiniteMeasure (nnvolume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hAT) (by rw [nnvolume_Iic]; exact ENNReal.coe_lt_top)⟩
  have hsm := hpred.mono ℱ.predictable_le_prod
  refine (integrable_prod_iff hsm.aestronglyMeasurable).mpr
    ⟨(ae_restrict_mem hA).mono fun s hs ↦ hint s (hAT hs),
      (integrable_const D).mono'
        (MeasureTheory.StronglyMeasurable.integral_prod_right' hsm.norm).aestronglyMeasurable
        ((ae_restrict_mem hA).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have hae : (fun ω ↦ ‖Function.uncurry F (s, ω)‖) =ᵐ[P] F s :=
            hnn.mono fun ω hω ↦ Real.norm_of_nonneg (hω s)
          exact (integral_congr_ae hae).le.trans (hD s (hAT hs)))⟩

theorem integrableOn_empiricalMoment_and_drift {y : Fin N → ℝ≥0 → ℝ}
    (hy : ∀ i, Continuous (fun s ↦ y i s)) (α c : ℝ) (k : ℕ) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ empiricalMoment N (fun i ↦ y i s) k) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ betaLaguerreMomentDrift N α c k (fun i ↦ y i s)) (Iic t) nnvolume := by
  have hcont_S (m : ℕ) : Continuous (fun s ↦ empiricalMoment N (fun i ↦ y i s) m) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ (hy i).pow m)
  exact ⟨integrableOn_Iic_of_continuous (hcont_S k) t,
    integrableOn_Iic_of_continuous ((continuous_const.mul (hcont_S (k - 1))).add
      (continuous_const.mul (continuous_finsetSum (Finset.range k) fun r _ ↦
        (hcont_S r).mul (hcont_S (k - 1 - r))))) t⟩

private lemma locallyBrownianIntegrable_betaLaguerreMomentIntegrand
    {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ}
    (hΛ : IsBetaLaguerreProcess hB α β Λ) (k : ℕ) (i : Fin N) :
    LocallyBrownianIntegrable ℱ P (betaLaguerreMomentIntegrand k Λ i) :=
  locallyBrownianIntegrable_of_continuous
    (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (stronglyMeasurable_const.mul (Real.continuous_sqrt.stronglyMeasurable.comp_measurable
        ((hΛ.isStronglyPredictable i).const_mul 2).measurable)).mul
          ((hΛ.isStronglyPredictable i).pow (k - 1)))
    ((hΛ.ae_continuous i).mono fun _ hcω ↦
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul hcω))).mul
        (hcω.pow (k - 1)))

private lemma exists_joint_localizingSequence_brownianIntegrable [IsProbabilityMeasure P]
    {H : Fin N → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧
      ∀ n i, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H i t ω else 0) := by
  choose σ hσ_loc _ _ hσ_bi using fun i ↦ (hH i).exists_isLocalizingSequence_brownianIntegrable
  have hS : ∀ s : Finset (Fin N), ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧
      ∀ n, ∀ i ∈ s, τ n ≤ σ i n := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top ℱ P, fun _ _ h ↦ by simp at h⟩
    | @insert a s _ ih =>
      obtain ⟨τ, hτ_loc, hτ_le⟩ := ih
      refine ⟨τ ⊓ σ a, hτ_loc.min (hσ_loc a), fun n i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro ω; exact min_le_right _ _
      · intro ω; exact (min_le_left _ _).trans (hτ_le n i his ω)
  obtain ⟨τ, hτ_loc, hτ_le⟩ := hS Finset.univ
  refine ⟨τ, hτ_loc, fun n i ↦ ?_⟩
  have hpred : IsStronglyPredictable ℱ
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H i t ω else 0) :=
    IsStronglyPredictable.ite_le (hH i).isStronglyPredictable (hτ_loc.isStoppingTime n)
  refine ⟨hpred, fun T ↦ ((hσ_bi i n).2 T).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  change ‖if (p.1 : WithTop ℝ≥0) ≤ τ n p.2 then H i p.1 p.2 else 0‖ ≤
    ‖if (p.1 : WithTop ℝ≥0) ≤ σ i n p.2 then H i p.1 p.2 else 0‖
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (hτ_le n i (Finset.mem_univ i) p.2)) h2
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

private lemma betaLaguerre_moment_integral_form_local (hN : 0 < N)
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α c : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ}
    (hΛ : IsBetaLaguerreProcess hB α (2 * c / (N : ℝ)) Λ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      empiricalMoment N (fun i ↦ Λ i t ω) k = empiricalMoment N (fun i ↦ Λ i 0 ω) k -
        (k : ℝ) * (∫ s in Iic t, empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume) +
        multiLocalItoIntegral hB (betaLaguerreMomentIntegrand k Λ) t ω +
        ∫ s in Iic t, betaLaguerreMomentDrift N α c k (fun i ↦ Λ i s ω) ∂nnvolume := by
  have : NeZero N := ⟨hN.ne'⟩
  have := hB.isProbabilityMeasure
  have hdf : deriv (fun x : ℝ ↦ x ^ k) = fun x ↦ (k : ℝ) * x ^ (k - 1) :=
    funext fun x ↦ (hasDerivAt_pow k x).deriv
  have hddf : deriv (deriv (fun x : ℝ ↦ x ^ k)) =
      fun x ↦ (k : ℝ) * ((k : ℝ) - 1) * x ^ (k - 2) := by
    rw [hdf]; ext x; rw [((hasDerivAt_pow (k - 1) x).const_mul (k : ℝ)).deriv]
    rcases k with _ | _ | k'
    · omega
    · simp
    · rw [show k' + 2 - 1 = k' + 1 from rfl, show k' + 1 - 1 = k' from rfl,
        show k' + 2 - 2 = k' from rfl, show ((k' + 1 : ℕ) : ℝ) = ((k' + 2 : ℕ) : ℝ) - 1 by
          push_cast; ring]; ring
  have hloc_eq : multiLocalItoIntegral hB
      (fun i s ω' ↦ (N : ℝ)⁻¹ * Real.sqrt (2 * Λ i s ω') * deriv (fun x : ℝ ↦ x ^ k) (Λ i s ω'))
      ≡ᵐ[P] multiLocalItoIntegral hB (betaLaguerreMomentIntegrand k Λ) := by
    have hstep (i : Fin N) : (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (N : ℝ)⁻¹ * Real.sqrt (2 * Λ i s ω') * deriv (fun x : ℝ ↦ x ^ k) (Λ i s ω'))
        ≡ᵐ[P] (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (betaLaguerreMomentIntegrand k Λ i) := by
      let G : ℝ≥0 → Ω → ℝ :=
        fun s ω' ↦ (N : ℝ)⁻¹ * Real.sqrt (2 * Λ i s ω') * deriv (fun x : ℝ ↦ x ^ k) (Λ i s ω')
      have hG_pred : IsStronglyPredictable ℱ G := by
        dsimp only [G]; rw [hdf]; let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact ((Real.continuous_sqrt.stronglyMeasurable.comp_measurable
          ((hΛ.isStronglyPredictable i).const_mul 2).measurable).const_mul (N : ℝ)⁻¹).mul
            (stronglyMeasurable_const.mul ((hΛ.isStronglyPredictable i).pow (k - 1)))
      exact ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hc i)
        (locallyBrownianIntegrable_betaLaguerreMomentIntegrand hΛ k i) hG_pred
        fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
          dsimp only [G]; rw [hdf, betaLaguerreMomentIntegrand_apply]; ring).symm
    filter_upwards [ae_all_iff.mpr hstep] with ω hω t
    rw [multiLocalItoIntegral_apply, multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hω i t
  filter_upwards [betaLaguerre_ito_formula_empirical hB hc hΛ
      (f := fun x : ℝ ↦ x ^ k) (contDiff_id.pow k),
    hloc_eq, ae_all_iff.mpr hΛ.ae_continuous] with ω hitoω hMω hcontω t
  have ht := hitoω t
  simp_rw [integral_pow_empiricalMeasureOfFintype] at ht
  rw [hMω t] at ht
  obtain ⟨hint_S, hint_F⟩ := integrableOn_empiricalMoment_and_drift hcontω α c k t
  have hdrift_eq : ∫ s in Iic t,
      ((∫ x, (α * deriv (fun u : ℝ ↦ u ^ k) x - x * deriv (fun u : ℝ ↦ u ^ k) x +
          x * deriv (deriv (fun u : ℝ ↦ u ^ k)) x)
          ∂(empiricalMeasureOfFintype (fun i ↦ Λ i s ω) : Measure ℝ)) +
        c * (∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv (fun w : ℝ ↦ w ^ k) u)
              (fun u ↦ u * deriv (deriv (fun w : ℝ ↦ w ^ k)) u + deriv (fun w : ℝ ↦ w ^ k) u) x y
            ∂(empiricalMeasureOfFintype (fun i ↦ Λ i s ω) : Measure ℝ)
            ∂(empiricalMeasureOfFintype (fun i ↦ Λ i s ω) : Measure ℝ)) -
        (c / (N : ℝ)) * (∫ x, (x * deriv (deriv (fun u : ℝ ↦ u ^ k)) x +
            deriv (fun u : ℝ ↦ u ^ k) x)
          ∂(empiricalMeasureOfFintype (fun i ↦ Λ i s ω) : Measure ℝ))) ∂nnvolume =
      -(k : ℝ) * (∫ s in Iic t, empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume) +
        ∫ s in Iic t, betaLaguerreMomentDrift N α c k (fun i ↦ Λ i s ω) ∂nnvolume := by
    rw [← integral_const_mul, ← integral_add (hint_S.const_mul _) hint_F]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    simp_rw [hddf, hdf, integral_empiricalMeasureOfFintype_real]
    have hxpow (u : ℝ) : u * ((k : ℝ) * u ^ (k - 1)) = (k : ℝ) * u ^ k := by
      rw [← mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk]
    have hxpow2 (u : ℝ) : u * ((k : ℝ) * ((k : ℝ) - 1) * u ^ (k - 2)) =
        (k : ℝ) * ((k : ℝ) - 1) * u ^ (k - 1) := by
      rcases k with _ | _ | k'
      · omega
      · push_cast; ring
      · rw [show k' + 2 - 2 = k' by omega, show k' + 2 - 1 = k' + 1 by omega,
          ← mul_left_comm, ← pow_succ']
    have hdiag_f (u : ℝ) : u * ((k : ℝ) * ((k : ℝ) - 1) * u ^ (k - 2)) + (k : ℝ) * u ^ (k - 1) =
        (k : ℝ) ^ 2 * u ^ (k - 1) := by rw [hxpow2 u]; ring
    rw [show (N : ℝ)⁻¹ * ∑ i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N,
        dividedDiff (fun u ↦ u * ((k : ℝ) * u ^ (k - 1)))
          (fun u ↦ u * ((k : ℝ) * ((k : ℝ) - 1) * u ^ (k - 2)) + (k : ℝ) * u ^ (k - 1))
          (Λ i s ω) (Λ j s ω) = (k : ℝ) * ∑ r ∈ Finset.range k,
            empiricalMoment N (fun i ↦ Λ i s ω) r *
              empiricalMoment N (fun i ↦ Λ i s ω) (k - 1 - r) by
        simp_rw [show ∀ x y, dividedDiff (fun u ↦ u * ((k : ℝ) * u ^ (k - 1)))
            (fun u ↦ u * ((k : ℝ) * ((k : ℝ) - 1) * u ^ (k - 2)) + (k : ℝ) * u ^ (k - 1)) x y =
            (k : ℝ) * ∑ r ∈ Finset.range k, x ^ r * y ^ (k - 1 - r) from fun x y ↦ by
          rw [show (fun u : ℝ ↦ u * ((k : ℝ) * ((k : ℝ) - 1) * u ^ (k - 2)) + (k : ℝ) * u ^ (k - 1))
            = fun u ↦ (k : ℝ) ^ 2 * u ^ (k - 1) from funext hdiag_f]
          exact dividedDiff_mul_deriv_pow hk x y, ← Finset.mul_sum, empiricalMoment_def]
        rw [show ∑ i : Fin N, ∑ j : Fin N, ∑ r ∈ Finset.range k,
            Λ i s ω ^ r * Λ j s ω ^ (k - 1 - r) = ∑ r ∈ Finset.range k,
              (∑ i : Fin N, Λ i s ω ^ r) * (∑ j : Fin N, Λ j s ω ^ (k - 1 - r)) by
          calc _ = ∑ i : Fin N, ∑ r ∈ Finset.range k, ∑ j : Fin N,
                Λ i s ω ^ r * Λ j s ω ^ (k - 1 - r) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ r ∈ Finset.range k, ∑ i : Fin N, ∑ j : Fin N,
                Λ i s ω ^ r * Λ j s ω ^ (k - 1 - r) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum, ← Finset.sum_mul],
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp_rw [hxpow, hxpow2]; rw [betaLaguerreMomentDrift_def]
    simp only [empiricalMoment_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]; ring
  rw [hdrift_eq] at ht; linarith

/-- **Finite-horizon empirical moment integrability and uniform bound** derived directly from the
pure β-Laguerre SDE via stopping-time localization and Fatou's lemma, given initial moment
integrability up to order `m`. -/
theorem integrable_empiricalMoment_of_isBetaLaguerreProcess (hN : 0 < N)
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ)
    (m : ℕ) (hinit : ∀ j ≤ m, Integrable (fun ω ↦ empiricalMoment N (fun i ↦ Λ i 0 ω) j) P)
    {T : ℝ≥0} :
    IsStronglyPredictable ℱ (fun s ω ↦ empiricalMoment N (fun i ↦ Λ i s ω) m) ∧
      ∃ C : ℝ, ∀ s ≤ T, Integrable (fun ω ↦ empiricalMoment N (fun i ↦ Λ i s ω) m) P ∧
        ∫ ω, empiricalMoment N (fun i ↦ Λ i s ω) m ∂P ≤ C := by
  have := hB.isProbabilityMeasure
  have hpred (j : ℕ) :
      IsStronglyPredictable ℱ (fun s ω ↦ empiricalMoment N (fun i ↦ Λ i s ω) j) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hΛ.isStronglyPredictable i).pow j).const_mul _
  refine ⟨hpred m, ?_⟩
  let c : ℝ := β * (N : ℝ) / 2
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hΛ.beta_nonneg (Nat.cast_nonneg _)) zero_le_two
  have hβ_eq : 2 * c / (N : ℝ) = β := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [c]; field_simp [hN0]
  have hΛc : IsBetaLaguerreProcess hB α (2 * c / (N : ℝ)) Λ := hβ_eq.symm ▸ hΛ
  induction m with
  | zero =>
    refine ⟨1, fun s _ ↦ ?_⟩
    simp_rw [empiricalMoment_zero hN]
    exact ⟨integrable_const 1, by simp⟩
  | succ k ih =>
    obtain ⟨D, hD⟩ := ih (fun j hj ↦ hinit j (hj.trans (Nat.le_succ k)))
    have hD_nn : 0 ≤ D := (integral_nonneg_of_ae
      (hΛ.ae_weylChamberB.mono fun ω hω ↦ empiricalMoment_nonneg (hω 0).1 k)).trans (hD 0 zero_le).2
    let C : ℝ := ((k + 1 : ℕ) : ℝ) * (|α| + ((k + 1 : ℕ) : ℝ)) + c * ((k + 1 : ℕ) : ℝ) ^ 2
    have hC_nn : 0 ≤ C := by positivity
    let S1 : ℝ≥0 → Ω → ℝ := fun s ω ↦ empiricalMoment N (fun i ↦ Λ i s ω) (k + 1)
    let M0 : ℝ := ∫ ω, S1 0 ω ∂P
    have hM0_nn : 0 ≤ M0 := integral_nonneg_of_ae
      (hΛ.ae_weylChamberB.mono fun ω hω ↦ empiricalMoment_nonneg (hω 0).1 (k + 1))
    have hinit_k1 : Integrable (S1 0) P := hinit (k + 1) le_rfl
    refine ⟨M0 + (T : ℝ) * (C * D), fun t ht ↦ ?_⟩
    have hSk_prod : Integrable (fun p : ℝ≥0 × Ω ↦ empiricalMoment N (fun i ↦ Λ i p.1 p.2) k)
        ((nnvolume.restrict (Iic t)).prod P) :=
      integrable_prod_nonneg_of_bound (T := t) measurableSet_Iic Subset.rfl (hpred k)
        (hΛ.ae_weylChamberB.mono fun _ hω s ↦ empiricalMoment_nonneg (hω s).1 k)
        (fun s hs ↦ (hD s (hs.trans ht)).1) (fun s hs ↦ (hD s (hs.trans ht)).2)
    obtain ⟨τ, hτ_loc, hτ_bi⟩ := exists_joint_localizingSequence_brownianIntegrable
      (fun i ↦ locallyBrownianIntegrable_betaLaguerreMomentIntegrand hΛ (k + 1) i)
    let Hloc : ℕ → Fin N → ℝ≥0 → Ω → ℝ := fun n i s ω ↦
      if (s : WithTop ℝ≥0) ≤ τ n ω then betaLaguerreMomentIntegrand (k + 1) Λ i s ω else 0
    have hfm := betaLaguerre_moment_integral_form_local hN hB hc hΛc (Nat.succ_pos k)
    have hint_rhs_int : Integrable
        (fun ω ↦ C * ∫ s in Iic t, empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume) P :=
      hSk_prod.integral_prod_right.const_mul C
    have hstep_lintegral (n : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (stoppedProcess S1 (τ n) t ω) ∂P ≤
          ENNReal.ofReal (M0 + (T : ℝ) * (C * D)) := by
      have hstop_eq := (hB.stoppedProcess_multiLocalItoIntegral_indist hc
        (fun i ↦ locallyBrownianIntegrable_betaLaguerreMomentIntegrand hΛ (k + 1) i)
        (hτ_loc.isStoppingTime n)).trans
        (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hτ_bi n))
      have hpt : stoppedProcess S1 (τ n) t ≤ᵐ[P] fun ω ↦
          (S1 0 ω + indepMultiIto hB (Hloc n) t ω) +
          C * ∫ s in Iic t, empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume := by
        filter_upwards [hfm, hstop_eq, hΛ.ae_weylChamberB, ae_all_iff.mpr hΛ.ae_continuous]
          with ω hfmω hstω hWω hcontω
        let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ n ω)).untopA
        have hu_le : u ≤ t := by
          dsimp only [u]
          cases hτ : τ n ω with
          | top => rw [min_eq_left le_top]; rfl
          | coe r => rw [← WithTop.coe_min]; exact min_le_left _ _
        have hfm_u := hfmω u
        have hM_u : multiLocalItoIntegral hB (betaLaguerreMomentIntegrand (k + 1) Λ) u ω =
            indepMultiIto hB (Hloc n) t ω := hstω t
        have hS1_nn : 0 ≤ ∫ s in Iic u, S1 s ω ∂nnvolume :=
          setIntegral_nonneg measurableSet_Iic fun s _ ↦ empiricalMoment_nonneg (hWω s).1 (k + 1)
        have hF_le : ∫ s in Iic u, betaLaguerreMomentDrift N α c (k + 1)
              (fun i ↦ Λ i s ω) ∂nnvolume ≤
            C * ∫ s in Iic t, empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume := by
          have h1 : ∫ s in Iic u, betaLaguerreMomentDrift N α c (k + 1)
                (fun i ↦ Λ i s ω) ∂nnvolume ≤
              ∫ s in Iic u, C * empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume :=
            setIntegral_mono_on (integrableOn_empiricalMoment_and_drift hcontω α c (k + 1) u).2
              ((integrableOn_empiricalMoment_and_drift hcontω α c k u).1.const_mul C)
              measurableSet_Iic fun s _ ↦
                betaLaguerreMomentDrift_le hN hc_nn (Nat.succ_pos k) (hWω s).1
          rw [integral_const_mul] at h1
          have h2 : ∫ s in Iic u, empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume ≤
              ∫ s in Iic t, empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume :=
            setIntegral_mono_set (integrableOn_empiricalMoment_and_drift hcontω α c k t).1
              (.of_forall fun s ↦ empiricalMoment_nonneg (hWω s).1 k)
              (Eventually.of_forall (Iic_subset_Iic.mpr hu_le))
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_nn)
        change S1 u ω ≤ _
        have hmul_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ∫ s in Iic u, S1 s ω ∂nnvolume :=
          mul_nonneg (Nat.cast_nonneg _) hS1_nn
        change S1 u ω = S1 0 ω - ((k + 1 : ℕ) : ℝ) * (∫ s in Iic u, S1 s ω ∂nnvolume) +
          multiLocalItoIntegral hB (betaLaguerreMomentIntegrand (k + 1) Λ) u ω +
          ∫ s in Iic u, betaLaguerreMomentDrift N α c (k + 1) (fun i ↦ Λ i s ω) ∂nnvolume at hfm_u
        linarith
      have hM_int : Integrable (indepMultiIto hB (Hloc n) t) P :=
        (hB.martingale_indepMultiIto hc (hτ_bi n)).integrable t
      have h12 : Integrable (fun ω ↦ S1 0 ω + indepMultiIto hB (Hloc n) t ω) P :=
        hinit_k1.add hM_int
      have hrhs_int : Integrable (fun ω ↦ (S1 0 ω + indepMultiIto hB (Hloc n) t ω) +
          C * ∫ s in Iic t, empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume) P :=
        h12.add hint_rhs_int
      have hstop_sm : StronglyMeasurable (stoppedProcess S1 (τ n) t) :=
        (hpred (k + 1)).isStronglyProgressive.stronglyMeasurable_stoppedProcess
          (hτ_loc.isStoppingTime n) t
      have hstop_nn : (0 : Ω → ℝ) ≤ᵐ[P] stoppedProcess S1 (τ n) t :=
        hΛ.ae_weylChamberB.mono fun ω hω ↦ empiricalMoment_nonneg (hω _).1 (k + 1)
      have hstop_int : Integrable (stoppedProcess S1 (τ n) t) P :=
        integrable_of_le_of_le hstop_sm.aestronglyMeasurable hstop_nn hpt (integrable_const 0)
          hrhs_int
      have hE_le : ∫ ω, stoppedProcess S1 (τ n) t ω ∂P ≤ M0 + (T : ℝ) * (C * D) := by
        have hbound := integral_mono_ae hstop_int hrhs_int hpt
        rw [integral_add h12 hint_rhs_int, integral_add hinit_k1 hM_int,
          hB.integral_indepMultiIto_eq_zero hc (hτ_bi n) t, add_zero, integral_const_mul,
          ← integral_integral_swap hSk_prod] at hbound
        have hle := setIntegral_mono_on hSk_prod.integral_prod_left
          (integrableOn_Iic_of_continuous (continuous_const (y := D)) t)
          measurableSet_Iic fun s hs ↦ (hD s (hs.trans ht)).2
        rw [setIntegral_const, Measure.real, nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul] at hle
        linarith [mul_le_mul_of_nonneg_left
          (hle.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hD_nn)) hC_nn,
          show C * ((T : ℝ) * D) = (T : ℝ) * (C * D) by ring]
      rw [← ofReal_integral_eq_lintegral_ofReal hstop_int hstop_nn]
      exact ENNReal.ofReal_le_ofReal hE_le
    have hlim_eq : (fun ω ↦ ENNReal.ofReal (S1 t ω)) =ᵐ[P]
        fun ω ↦ liminf (fun n ↦ ENNReal.ofReal (stoppedProcess S1 (τ n) t ω)) atTop := by
      filter_upwards [hτ_loc.tendsto_top] with ω hτ_top
      have hev : ∀ᶠ n in atTop, (t : WithTop ℝ≥0) ≤ τ n ω :=
        (hτ_top.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).mono fun _ h ↦ le_of_lt h
      have hconst : (fun n ↦ ENNReal.ofReal (stoppedProcess S1 (τ n) t ω)) =ᶠ[atTop]
          fun _ ↦ ENNReal.ofReal (S1 t ω) := hev.mono fun n hn ↦ by
        simp only [stoppedProcess, min_eq_left hn]; rfl
      exact (tendsto_const_nhds.congr' hconst.symm).liminf_eq.symm
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (S1 t ω) ∂P ≤ ENNReal.ofReal (M0 + (T : ℝ) * (C * D)) := by
      calc ∫⁻ ω, ENNReal.ofReal (S1 t ω) ∂P
          = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (stoppedProcess S1 (τ n) t ω)) atTop ∂P :=
            lintegral_congr_ae hlim_eq
        _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (stoppedProcess S1 (τ n) t ω) ∂P) atTop :=
            lintegral_liminf_le' fun n ↦
              ((hpred (k + 1)).isStronglyProgressive.stronglyMeasurable_stoppedProcess
                (hτ_loc.isStoppingTime n) t).aemeasurable.ennreal_ofReal
        _ ≤ ENNReal.ofReal (M0 + (T : ℝ) * (C * D)) :=
            liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ zero_le⟩ fun b hb ↦
              let ⟨n, hn⟩ := hb.exists
              hn.trans (hstep_lintegral n)
    have hS1_nn : (0 : Ω → ℝ) ≤ᵐ[P] S1 t :=
      hΛ.ae_weylChamberB.mono fun ω hω ↦ empiricalMoment_nonneg (hω t).1 (k + 1)
    have hS1_int : Integrable (S1 t) P := by
      refine ⟨(((hpred (k + 1)).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hS1_nn]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hS1_int, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hS1_int hS1_nn]
    exact hlint_le

private lemma integrable_prod_empiricalMoment_of_bound (hN : 0 < N)
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (m : ℕ)
    (hinit : ∀ j ≤ m, Integrable (fun ω ↦ empiricalMoment N (fun i ↦ Λ i 0 ω) j) P)
    {T : ℝ≥0} {A : Set ℝ≥0} (hA : MeasurableSet A) (hAT : A ⊆ Iic T) {D : ℝ}
    (hD : ∀ s ≤ T, ∫ ω, empiricalMoment N (fun i ↦ Λ i s ω) m ∂P ≤ D) :
    Integrable (fun p : ℝ≥0 × Ω ↦ empiricalMoment N (fun i ↦ Λ i p.1 p.2) m)
      ((nnvolume.restrict A).prod P) := by
  have := hB.isProbabilityMeasure
  obtain ⟨hpred, _, hS⟩ :=
    integrable_empiricalMoment_of_isBetaLaguerreProcess hN hc hΛ m hinit (T := T)
  exact integrable_prod_nonneg_of_bound hA hAT hpred
    (hΛ.ae_weylChamberB.mono fun _ hω s ↦ empiricalMoment_nonneg (hω s).1 m)
    (fun s hs ↦ (hS s hs).1) hD

/-- Each coordinate moment integrand belongs to `BrownianIntegrable ℱ P` whenever the initial
empirical moments up to order `2 k - 1` are integrable. -/
theorem brownianIntegrable_betaLaguerreMomentIntegrand (hN : 0 < N)
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ)
    {k : ℕ} (hk : 1 ≤ k)
    (hinit : ∀ j ≤ 2 * k - 1, Integrable (fun ω ↦ empiricalMoment N (fun i ↦ Λ i 0 ω) j) P)
    (i : Fin N) : BrownianIntegrable ℱ P (betaLaguerreMomentIntegrand k Λ i) := by
  have := hB.isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ (betaLaguerreMomentIntegrand k Λ i) :=
    (locallyBrownianIntegrable_betaLaguerreMomentIntegrand hΛ k i).isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  refine (memLp_two_iff_integrable_sq
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable).mpr ?_
  obtain ⟨-, C, hC⟩ :=
    integrable_empiricalMoment_of_isBetaLaguerreProcess hN hc hΛ (2 * k - 1) hinit (T := T)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsq_le (s : ℝ≥0) (ω : Ω) (hω : (Λ · s ω) ∈ weylChamberB N) :
      (betaLaguerreMomentIntegrand k Λ i s ω) ^ 2 ≤
        (2 * (k : ℝ) ^ 2 / (N : ℝ)) * empiricalMoment N (fun j ↦ Λ j s ω) (2 * k - 1) := by
    have hsq : (betaLaguerreMomentIntegrand k Λ i s ω) ^ 2 =
        (2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) * (Λ i s ω) ^ (2 * k - 1) := by
      rw [betaLaguerreMomentIntegrand_apply, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (by norm_num) (hω.1 i)), ← pow_mul,
        show ((k : ℝ) / (N : ℝ)) ^ 2 * (2 * Λ i s ω) * Λ i s ω ^ ((k - 1) * 2) =
          (2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) * (Λ i s ω ^ 1 * Λ i s ω ^ ((k - 1) * 2)) by
            field_simp [hN0], ← pow_add, show 1 + (k - 1) * 2 = 2 * k - 1 by omega]
    rw [hsq, empiricalMoment_def]
    have hsingle : (Λ i s ω) ^ (2 * k - 1) ≤ ∑ j : Fin N, (Λ j s ω) ^ (2 * k - 1) :=
      Finset.single_le_sum (fun j _ ↦ pow_nonneg (hω.1 j) _) (Finset.mem_univ i)
    calc (2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) * (Λ i s ω) ^ (2 * k - 1)
        ≤ (2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) * ∑ j : Fin N, (Λ j s ω) ^ (2 * k - 1) :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)
      _ = (2 * (k : ℝ) ^ 2 / (N : ℝ)) * ((N : ℝ)⁻¹ * ∑ j : Fin N, (Λ j s ω) ^ (2 * k - 1)) := by
          field_simp [hN0]
  have hsec_int (s : ℝ≥0) (hs : s ≤ T) :
      Integrable (fun ω ↦ (betaLaguerreMomentIntegrand k Λ i s ω) ^ 2) P :=
    ((hC s hs).1.const_mul (2 * (k : ℝ) ^ 2 / (N : ℝ))).mono'
      (((hpred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable.pow 2)
      (hΛ.ae_weylChamberB.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le s ω (hω s))
  exact integrable_prod_nonneg_of_bound measurableSet_Ioc (fun _ hs ↦ hs.2)
    (by let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact hpred.pow 2)
    (.of_forall fun _ _ ↦ sq_nonneg _) hsec_int
    (D := (2 * (k : ℝ) ^ 2 / (N : ℝ)) * C) fun s hs ↦ by
      refine (integral_mono_ae (hsec_int s hs) ((hC s hs).1.const_mul _)
        (hΛ.ae_weylChamberB.mono fun ω hω ↦ hsq_le s ω (hω s))).trans ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hC s hs).2 (by positivity)

/-- **Quadratic variation of the `k`-th moment martingale** expressed in terms of the
`(2 k - 1)`-th empirical moment. -/
theorem multiItoQuadVar_betaLaguerreMomentIntegrand (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} (hnn : ∀ s : ℝ≥0, ∀ i : Fin N, 0 ≤ Λ i s ω)
    (hcont : ∀ i : Fin N, Continuous (fun s ↦ Λ i s ω)) :
    multiItoQuadVar (betaLaguerreMomentIntegrand k Λ) t ω = (2 * (k : ℝ) ^ 2 / (N : ℝ)) *
      ∫ s in Ioc 0 t, empiricalMoment N (fun i ↦ Λ i s ω) (2 * k - 1) ∂nnvolume := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [multiItoQuadVar_apply]; simp_rw [itoQuadVar_apply]
  have hint_i (i : Fin N) :
      IntegrableOn (fun s ↦ (betaLaguerreMomentIntegrand k Λ i s ω) ^ 2) (Ioc 0 t) nnvolume := by
    refine (integrableOn_Iic_of_continuous
      (((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul (hcont i)))).mul
        ((hcont i).pow (k - 1))).pow 2) t).mono_set ?_
    intro s hs; exact hs.2
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hterm (i : Fin N) : (betaLaguerreMomentIntegrand k Λ i s ω) ^ 2 =
      (2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) * (Λ i s ω) ^ (2 * k - 1) := by
    rw [betaLaguerreMomentIntegrand_apply, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg (by norm_num) (hnn s i)), ← pow_mul,
      show ((k : ℝ) / (N : ℝ)) ^ 2 * (2 * Λ i s ω) * Λ i s ω ^ ((k - 1) * 2) =
        (2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) * (Λ i s ω ^ 1 * Λ i s ω ^ ((k - 1) * 2)) by
          field_simp [hN0], ← pow_add, show 1 + (k - 1) * 2 = 2 * k - 1 by omega]
  simp_rw [hterm, ← Finset.mul_sum, empiricalMoment_def]; field_simp [hN0]

/-- **Moment integral equation** expressing the `k`-th empirical moment in terms of the `L²`
moment martingale and lower-order empirical moments. -/
theorem betaLaguerre_moment_integral_form (hN : 0 < N) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) {α c : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ}
    (hΛ : IsBetaLaguerreProcess hB α (2 * c / (N : ℝ)) Λ) {k : ℕ} (hk : 1 ≤ k)
    (hinit : ∀ j ≤ 2 * k - 1, Integrable (fun ω ↦ empiricalMoment N (fun i ↦ Λ i 0 ω) j) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      empiricalMoment N (fun i ↦ Λ i t ω) k = empiricalMoment N (fun i ↦ Λ i 0 ω) k -
        (k : ℝ) * (∫ s in Iic t, empiricalMoment N (fun i ↦ Λ i s ω) k ∂nnvolume) +
        betaLaguerreMomentMartingale hB k Λ t ω +
        ∫ s in Iic t, betaLaguerreMomentDrift N α c k (fun i ↦ Λ i s ω) ∂nnvolume := by
  have hbi := brownianIntegrable_betaLaguerreMomentIntegrand hN hc hΛ hk hinit
  have hloc_eq := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hbi
  filter_upwards [betaLaguerre_moment_integral_form_local hN hB hc hΛ hk, hloc_eq]
    with ω hfmω hMω t
  rw [betaLaguerreMomentMartingale_apply, ← hMω t]; exact hfmω t

/-- **Exact `L²` isometry for the `k`-th moment martingale** in terms of the expected
`(2 k - 1)`-th empirical moment integrated over `(0, T]`. -/
theorem integral_sq_betaLaguerreMomentMartingale (hN : 0 < N)
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) {k : ℕ}
    (hk : 1 ≤ k)
    (hinit : ∀ j ≤ 2 * k - 1, Integrable (fun ω ↦ empiricalMoment N (fun i ↦ Λ i 0 ω) j) P)
    (T : ℝ≥0) :
    ∫ ω, (betaLaguerreMomentMartingale hB k Λ T ω) ^ 2 ∂P = (2 * (k : ℝ) ^ 2 / (N : ℝ)) *
      ∫ s in Ioc 0 T, (∫ ω, empiricalMoment N (fun i ↦ Λ i s ω) (2 * k - 1) ∂P) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  rw [betaLaguerreMomentMartingale_def,
    hB.integral_sq_indepMultiIto hc
      (brownianIntegrable_betaLaguerreMomentIntegrand hN hc hΛ hk hinit) T,
    integral_congr_ae (show multiItoQuadVar (betaLaguerreMomentIntegrand k Λ) T =ᵐ[P] fun ω ↦
      (2 * (k : ℝ) ^ 2 / (N : ℝ)) *
        ∫ s in Ioc 0 T, empiricalMoment N (fun i ↦ Λ i s ω) (2 * k - 1) ∂nnvolume by
      filter_upwards [hΛ.ae_weylChamberB, ae_all_iff.mpr hΛ.ae_continuous] with ω hWω hcontω
      exact multiItoQuadVar_betaLaguerreMomentIntegrand hN hk (fun s i ↦ (hWω s).1 i) hcontω),
    integral_const_mul]
  congr 1
  obtain ⟨-, C, hC⟩ :=
    integrable_empiricalMoment_of_isBetaLaguerreProcess hN hc hΛ (2 * k - 1) hinit (T := T)
  exact (integral_integral_swap (integrable_prod_empiricalMoment_of_bound hN hc hΛ (2 * k - 1) hinit
    measurableSet_Ioc (fun _ hs ↦ hs.2) fun s hs ↦ (hC s hs).2)).symm
end MomentSDEHelpers
/-- **Explicit variation-of-constants solution** for linear Volterra integral equations on
`[0, T]`. -/
theorem explicit_solution_of_integral_form {T S₀ k : ℝ} (hT : 0 ≤ T) {S Φ : ℝ → ℝ}
    (hS_cont : ContinuousOn S (Icc 0 T)) (hΦ_cont : ContinuousOn Φ (Icc 0 T))
    (hEq : ∀ t ∈ Icc 0 T, S t = S₀ - k * (∫ s in (0 : ℝ)..t, S s) + Φ t) :
    ∀ t ∈ Icc 0 T, S t = S₀ * Real.exp (-k * t) + Φ t -
      k * (∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s)) * Real.exp (-k * t) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · have h0 := hEq 0 ⟨le_rfl, hT⟩
    simp only [mul_zero, Real.exp_zero, mul_one, intervalIntegral.integral_same, sub_zero] at h0 ⊢
    exact h0
  let Ψ (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, S s
  have hsubT : Set.uIcc 0 t ⊆ Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hΨ_cont : ContinuousOn Ψ (Icc 0 t) := by
    have hc : ContinuousOn Ψ (Set.uIcc 0 t) := intervalIntegral.continuousOn_primitive_interval
      ((hS_cont.mono hsubT).integrableOn_compact isCompact_uIcc)
    rwa [Set.uIcc_of_le ht.1] at hc
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (k * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hΦe_int : IntervalIntegrable (fun s ↦ Φ s * Real.exp (k * s)) volume 0 t :=
    ((hΦ_cont.mono hsubT).mul hexp_cont.continuousOn).intervalIntegrable
  have hS0e_int : IntervalIntegrable (fun s ↦ S₀ * Real.exp (k * s)) volume 0 t :=
    (continuous_const.mul hexp_cont).continuousOn.intervalIntegrable
  have hsplit : (fun s ↦ (S₀ + Φ s) * Real.exp (k * s)) =
      fun s ↦ S₀ * Real.exp (k * s) + Φ s * Real.exp (k * s) := funext fun _ ↦ by ring
  have hftc : ∫ s in (0 : ℝ)..t, (S₀ + Φ s) * Real.exp (k * s) = Ψ t * Real.exp (k * t) := by
    have hpd : ∀ u ∈ Ioo 0 t, HasDerivAt (fun x ↦ Ψ x * Real.exp (k * x))
        ((S₀ + Φ u) * Real.exp (k * u)) u := fun u hu ↦ by
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have hΨd := intervalIntegral.integral_hasDerivAt_right
        (hS_cont.mono (by rw [Set.uIcc_of_le hu.1.le]
                          exact Icc_subset_Icc_right (hu.2.le.trans ht.2))).intervalIntegrable
        ((hS_cont.mono (Ioo_subset_Icc_self.trans hsub)).stronglyMeasurableAtFilter isOpen_Ioo u hu)
        ((hS_cont.mono hsub).continuousAt (Icc_mem_nhds hu.1 hu.2))
      have hexp : HasDerivAt (fun x ↦ Real.exp (k * x)) (Real.exp (k * u) * k) u := by
        simpa using ((hasDerivAt_id u).const_mul k).exp
      convert hΨd.mul hexp using 1
      have hSu := hEq u ⟨hu.1.le, hu.2.le.trans ht.2⟩
      change S u = S₀ - k * Ψ u + Φ u at hSu; rw [hSu]; ring
    simpa [Ψ] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hΨ_cont.mul hexp_cont.continuousOn) hpd (by rw [hsplit]; exact hS0e_int.add hΦe_int)
  have hΨ_val : k * Ψ t = S₀ * (1 - Real.exp (-k * t)) +
      k * (∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s)) * Real.exp (-k * t) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hexp_int : ∫ s in (0 : ℝ)..t, S₀ * Real.exp (k * s) =
          (S₀ / k) * (Real.exp (k * t) - 1) := by
        have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
          have hexp : HasDerivAt (fun u ↦ Real.exp (k * u)) (Real.exp (k * x) * k) x := by
            simpa using ((hasDerivAt_id x).const_mul k).exp
          convert hexp.const_mul (S₀ / k) using 1; field_simp [hk0]) hS0e_int
        simp only [mul_zero, Real.exp_zero] at h2; linarith
      rw [hsplit, intervalIntegral.integral_add hS0e_int hΦe_int, hexp_int] at hftc
      have he : Real.exp (k * t) * Real.exp (-k * t) = 1 := by rw [← Real.exp_add]; simp
      have hmul := congrArg (fun u ↦ k * u * Real.exp (-k * t)) hftc
      linarith [show k * (Ψ t * Real.exp (k * t)) * Real.exp (-k * t) = k * Ψ t by
          rw [show k * (Ψ t * Real.exp (k * t)) * Real.exp (-k * t) =
            k * Ψ t * (Real.exp (k * t) * Real.exp (-k * t)) by ring, he, mul_one],
        show k * (S₀ / k * (Real.exp (k * t) - 1) +
            ∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s)) * Real.exp (-k * t) =
          S₀ * (1 - Real.exp (-k * t)) +
            k * (∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s)) * Real.exp (-k * t) by
          rw [show k * (S₀ / k * (Real.exp (k * t) - 1) +
                ∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s)) * Real.exp (-k * t) =
              (k * (S₀ / k)) * ((Real.exp (k * t) * Real.exp (-k * t)) - Real.exp (-k * t)) +
                k * (∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s)) * Real.exp (-k * t) by ring,
            mul_div_cancel₀ S₀ hk0, he]]
  have hSt := hEq t ht; change S t = S₀ - k * Ψ t + Φ t at hSt; linarith

section HighTemperatureSequence
variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ} {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
  {P : ∀ n, Measure (Ω n)} {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}

/-- **Uniform expected-moment bound** for general inverse-temperature schedules
`β : ℕ → ℝ` with `0 ≤ β n` and `β n * N n / 2 ≤ Cβ`, assuming integrable initial moments with
uniformly bounded expectations. -/
theorem uniform_bound_expected_empiricalMoment_of_bdd (hN : ∀ n, 0 < N n)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α : ℝ} {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n) {Cβ : ℝ}
    (hβ_le : ∀ n, β n * (N n : ℝ) / 2 ≤ Cβ)
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    (hinit_int : ∀ k n, Integrable (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k) (P n))
    (hinit : ∀ k : ℕ, ∃ M : ℝ, ∀ n : ℕ,
      ∫ ω, empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k ∂(P n) ≤ M) (T : ℝ≥0) :
    ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∀ t ≤ T,
      ∫ ω, empiricalMoment (N n) (fun i ↦ Λ n i t ω) k ∂(P n) ≤ D := by
  have hCβ_nn : 0 ≤ Cβ :=
    (mul_nonneg (hβ_nn 0) (Nat.cast_nonneg _) |> (div_nonneg · zero_le_two)).trans (hβ_le 0)
  intro k; induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun n _ _ ↦ ?_⟩
    have := (hB n).isProbabilityMeasure; simp [empiricalMoment_zero (hN n)]
  | succ k ih =>
    obtain ⟨D, hDnn, hD⟩ := ih; obtain ⟨M, hM⟩ := hinit (k + 1)
    let C : ℝ := ((k + 1 : ℕ) : ℝ) * (|α| + ((k + 1 : ℕ) : ℝ)) + Cβ * ((k + 1 : ℕ) : ℝ) ^ 2
    have hCnn : 0 ≤ C := by positivity
    refine ⟨max M 0 + (T : ℝ) * (C * D), by positivity, fun n t ht ↦ ?_⟩
    have := (hB n).isProbabilityMeasure
    let cn : ℝ := β n * (N n : ℝ) / 2
    have hcn_nn : 0 ≤ cn := div_nonneg (mul_nonneg (hβ_nn n) (Nat.cast_nonneg _)) zero_le_two
    have hcn_le : cn ≤ Cβ := hβ_le n
    have hβ_eq : 2 * cn / (N n : ℝ) = β n := by
      have hNn0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN n).ne'
      dsimp only [cn]; field_simp [hNn0]
    have hΛn : IsBetaLaguerreProcess (hB n) α (2 * cn / (N n : ℝ)) (Λ n) := by
      rw [hβ_eq]; exact hΛ n
    have hbi := brownianIntegrable_betaLaguerreMomentIntegrand (hN n) (hcB n) hΛn (Nat.succ_pos k)
      (fun j _ ↦ hinit_int j n)
    obtain ⟨-, _, hS1⟩ := integrable_empiricalMoment_of_isBetaLaguerreProcess (hN n) (hcB n) hΛn
      (k + 1) (fun j _ ↦ hinit_int j n) (T := T)
    have hS_prod := integrable_prod_empiricalMoment_of_bound (hN n) (hcB n) hΛn k
      (fun j _ ↦ hinit_int j n) measurableSet_Iic (Iic_subset_Iic.mpr ht) (hD n)
    have hpt : (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i t ω) (k + 1)) ≤ᵐ[P n]
        fun ω ↦ (empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) (k + 1) +
          betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω) +
          C * ∫ s in Iic t, empiricalMoment (N n) (fun i ↦ Λ n i s ω) k ∂nnvolume := by
      have hfm := betaLaguerre_moment_integral_form (hN n) (hB n) (hcB n) hΛn (Nat.succ_pos k)
        (fun j _ ↦ hinit_int j n)
      filter_upwards [hfm, hΛn.ae_weylChamberB, ae_all_iff.mpr hΛn.ae_continuous]
        with ω hω hWω hcontω
      have ht_eq := hω t
      have hCn_le :
          ((k + 1 : ℕ) : ℝ) * (|α| + ((k + 1 : ℕ) : ℝ)) + cn * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ C := by
        dsimp only [C]; gcongr
      have hFle : ∫ s in Iic t, betaLaguerreMomentDrift (N n) α cn (k + 1)
            (fun i ↦ Λ n i s ω) ∂nnvolume ≤
          C * ∫ s in Iic t, empiricalMoment (N n) (fun i ↦ Λ n i s ω) k ∂nnvolume := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (integrableOn_empiricalMoment_and_drift hcontω α cn (k + 1) t).2
          ((integrableOn_empiricalMoment_and_drift hcontω α cn k t).1.const_mul C) measurableSet_Iic
          fun s _ ↦ ?_
        refine (betaLaguerreMomentDrift_le (hN n) hcn_nn (Nat.succ_pos k) (hWω s).1).trans ?_
        exact mul_le_mul_of_nonneg_right hCn_le (empiricalMoment_nonneg (hWω s).1 k)
      have hS_nn :
          0 ≤ ∫ s in Iic t, empiricalMoment (N n) (fun i ↦ Λ n i s ω) (k + 1) ∂nnvolume :=
        setIntegral_nonneg measurableSet_Iic fun s _ ↦ empiricalMoment_nonneg (hWω s).1 (k + 1)
      have hmul_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) *
          ∫ s in Iic t, empiricalMoment (N n) (fun i ↦ Λ n i s ω) (k + 1) ∂nnvolume :=
        mul_nonneg (Nat.cast_nonneg _) hS_nn
      linarith
    have hM_int : Integrable (betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t) (P n) :=
      ((hB n).martingale_indepMultiIto (hcB n) hbi).integrable t
    have hint_int : Integrable (fun ω ↦
        C * ∫ s in Iic t, empiricalMoment (N n) (fun i ↦ Λ n i s ω) k ∂nnvolume) (P n) :=
      (hS_prod.integral_prod_right).const_mul C
    have h12 : Integrable (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) (k + 1) +
        betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω) (P n) := (hS1 0 zero_le).1.add hM_int
    have hbound := integral_mono_ae (hS1 t ht).1 (show Integrable (fun ω ↦
        (empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) (k + 1) +
          betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω) +
          C * ∫ s in Iic t, empiricalMoment (N n) (fun i ↦ Λ n i s ω) k ∂nnvolume) (P n) from
      h12.add hint_int) hpt
    rw [integral_add h12 hint_int, integral_add (hS1 0 zero_le).1 hM_int,
      show ∫ ω, betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω ∂(P n) = 0 from by
        rw [betaLaguerreMomentMartingale_def]
        exact (hB n).integral_indepMultiIto_eq_zero (hcB n) hbi t,
      add_zero, integral_const_mul, ← integral_integral_swap hS_prod] at hbound
    have hle := setIntegral_mono_on hS_prod.integral_prod_left
      (integrableOn_const (by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top)) measurableSet_Iic
      fun s hs ↦ hD n s (hs.trans ht)
    rw [setIntegral_const, Measure.real, nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul] at hle
    linarith [hM n, le_max_left M 0, mul_le_mul_of_nonneg_left
      (hle.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hDnn)) hCnn,
      show C * ((T : ℝ) * D) = (T : ℝ) * (C * D) by ring]

/-- **Uniform expected-moment bound** for the high-temperature scaling `β = 2 * c / N`. -/
theorem uniform_bound_expected_empiricalMoment (hN : ∀ n, 0 < N n)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} (hc : 0 < c)
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (2 * c / (N n : ℝ)) (Λ n))
    (hinit_int : ∀ k n, Integrable (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k) (P n))
    (hinit : ∀ k : ℕ, ∃ M : ℝ, ∀ n : ℕ,
      ∫ ω, empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k ∂(P n) ≤ M) (T : ℝ≥0) :
    ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∀ t ≤ T,
      ∫ ω, empiricalMoment (N n) (fun i ↦ Λ n i t ω) k ∂(P n) ≤ D :=
  uniform_bound_expected_empiricalMoment_of_bdd hN hB hcB
    (fun n ↦ div_nonneg (mul_nonneg zero_le_two hc.le) (Nat.cast_nonneg _))
    (fun n ↦ by
      have hNn0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN n).ne'
      rw [show (2 * c / (N n : ℝ)) * (N n : ℝ) / 2 = c by field_simp [hNn0]])
    hΛ hinit_int hinit T

/-- **Supremum-norm convergence in probability of the moment martingale** for general
`β : ℕ → ℝ` with `0 ≤ β n` and `β n * N n / 2 ≤ Cβ`:
`P_n(sup_{t ∈ [0, T]} |M_k^{(N_n)}(t)| ≥ ε) → 0` as `n → ∞`. -/
theorem tendsto_prob_sSup_betaLaguerreMomentMartingale_of_bdd (hN : ∀ n, 0 < N n)
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α : ℝ} {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n) {Cβ : ℝ}
    (hβ_le : ∀ n, β n * (N n : ℝ) / 2 ≤ Cβ)
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    (hinit_int : ∀ k n, Integrable (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k) (P n))
    (hinit : ∀ k : ℕ, ∃ M : ℝ, ∀ n : ℕ,
      ∫ ω, empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k ∂(P n) ≤ M)
    {k : ℕ} (hk : 1 ≤ k) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n) {ω | ε ≤ sSup ((fun t ↦
        |betaLaguerreMomentMartingale (hB n) k (Λ n) t ω|) '' Set.Icc 0 T)}) atTop (𝓝 0) := by
  obtain ⟨D, -, hD⟩ :=
    uniform_bound_expected_empiricalMoment_of_bdd hN hB hcB hβ_nn hβ_le hΛ hinit_int hinit T
      (2 * k - 1)
  let K : ℝ := 8 * (k : ℝ) ^ 2 * (T : ℝ) * D / ε ^ 2
  have htend_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K / (N n : ℝ))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hN_top).const_mul K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun _ ↦ zero_le) fun n ↦ ?_
  have := (hB n).isProbabilityMeasure
  have hbi := brownianIntegrable_betaLaguerreMomentIntegrand (hN n) (hcB n) (hΛ n) hk
    (fun j _ ↦ hinit_int j n)
  let S (ω : Ω n) : ℝ :=
    sSup ((fun t ↦ |betaLaguerreMomentMartingale (hB n) k (Λ n) t ω|) '' Set.Icc 0 T)
  have hS_lp : MemLp S 2 (P n) :=
    ((hB n).martingale_indepMultiIto (hcB n) hbi).memLp_sSup_abs_Icc
      ((hB n).ae_continuous_indepMultiIto (hcB n) hbi) T ((hB n).memLp_indepMultiIto (hcB n) hbi T)
  have hdoob : ∫ ω, S ω ^ 2 ∂(P n) ≤
      4 * ∫ ω, (betaLaguerreMomentMartingale (hB n) k (Λ n) T ω) ^ 2 ∂(P n) :=
    ((hB n).martingale_indepMultiIto (hcB n) hbi).integral_sq_sSup_abs_Icc_le
      ((hB n).ae_continuous_indepMultiIto (hcB n) hbi) T ((hB n).memLp_indepMultiIto (hcB n) hbi T)
  have hMT_le : ∫ ω, (betaLaguerreMomentMartingale (hB n) k (Λ n) T ω) ^ 2 ∂(P n) ≤
      (2 * (k : ℝ) ^ 2 * (T : ℝ) * D) / (N n : ℝ) := by
    rw [integral_sq_betaLaguerreMomentMartingale (hN n) (hB n) (hcB n) (hΛ n) hk
      (fun j _ ↦ hinit_int j n) T]
    have hle := setIntegral_mono_on (integrable_prod_empiricalMoment_of_bound (hN n) (hcB n) (hΛ n)
        (2 * k - 1) (fun j _ ↦ hinit_int j n) (A := Ioc 0 T) measurableSet_Ioc
        (fun _ hs ↦ hs.2) (hD n)).integral_prod_left
      (integrableOn_const (by rw [nnvolume_Ioc, tsub_zero]; exact ENNReal.coe_ne_top))
      measurableSet_Ioc fun s hs ↦ hD n s hs.2
    rw [setIntegral_const, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
      smul_eq_mul] at hle
    linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (k : ℝ) ^ 2 / (N n : ℝ)),
      show 2 * (k : ℝ) ^ 2 / (N n : ℝ) * ((T : ℝ) * D) =
        2 * (k : ℝ) ^ 2 * (T : ℝ) * D / (N n : ℝ) by ring]
  have hle1 : (P n) {ω | ε ≤ S ω} ≤
      (ENNReal.ofReal (ε ^ 2))⁻¹ * ∫⁻ ω, ENNReal.ofReal (S ω ^ 2) ∂(P n) := by
    have hle' := mul_le_mul' (le_refl (ENNReal.ofReal (ε ^ 2))⁻¹) (mul_meas_ge_le_lintegral₀
      (μ := P n) hS_lp.integrable_sq.aemeasurable.ennreal_ofReal (ENNReal.ofReal (ε ^ 2)))
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
      ENNReal.ofReal_ne_top, one_mul] at hle'
    exact (measure_mono fun _ hω ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω 2)).trans hle'
  rw [← ofReal_integral_eq_lintegral_ofReal hS_lp.integrable_sq (.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hε),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg ε))] at hle1
  refine hle1.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [mul_le_mul_of_nonneg_left (hdoob.trans (mul_le_mul_of_nonneg_left hMT_le (by norm_num)))
    (inv_nonneg.mpr (sq_nonneg ε)),
    show (ε ^ 2)⁻¹ * (4 * (2 * (k : ℝ) ^ 2 * (T : ℝ) * D / (N n : ℝ))) = K / (N n : ℝ) by
      dsimp only [K]; ring]

/-- **Supremum-norm convergence in probability of the moment martingale** for `β = 2 * c / N`:
`P_n(sup_{t ∈ [0, T]} |M_k^{(N_n)}(t)| ≥ ε) → 0` as `n → ∞`. -/
theorem tendsto_prob_sSup_betaLaguerreMomentMartingale (hN : ∀ n, 0 < N n)
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} (hc : 0 < c)
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (2 * c / (N n : ℝ)) (Λ n))
    (hinit_int : ∀ k n, Integrable (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k) (P n))
    (hinit : ∀ k : ℕ, ∃ M : ℝ, ∀ n : ℕ,
      ∫ ω, empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k ∂(P n) ≤ M)
    {k : ℕ} (hk : 1 ≤ k) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n) {ω | ε ≤ sSup ((fun t ↦
        |betaLaguerreMomentMartingale (hB n) k (Λ n) t ω|) '' Set.Icc 0 T)}) atTop (𝓝 0) :=
  tendsto_prob_sSup_betaLaguerreMomentMartingale_of_bdd hN hN_top hB hcB
    (fun n ↦ div_nonneg (mul_nonneg zero_le_two hc.le) (Nat.cast_nonneg _))
    (fun n ↦ by
      have hNn0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN n).ne'
      rw [show (2 * c / (N n : ℝ)) * (N n : ℝ) / 2 = c by field_simp [hNn0]])
    hΛ hinit_int hinit hk T hε

end HighTemperatureSequence
end MomentSDEAndMartingaleBounds
end Papers.arxiv_2004_14613
end
end
