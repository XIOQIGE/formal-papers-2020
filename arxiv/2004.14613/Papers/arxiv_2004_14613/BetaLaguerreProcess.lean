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

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Beta Laguerre Processes, Type-B Radial Dunkl SDEs, and Ensemble Measures

Formalizes Sections 1–2 of Trinh–Trinh (2021), *Beta Laguerre processes in a high temperature
regime* (`arXiv:2004.14613`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
1. Type-B Weyl chamber `W_B`, β-Laguerre ensemble measure, canonical empirical measure
   (`TauCeti.Probability.empiricalMeasureOfFintype`), and empirical moments.
2. Type-B radial Dunkl and β-Laguerre SDEs and the Itô half-square transformation `λ_i = X_i² / 2`
   (see `Papers.arxiv_2004_14613.BetaLaguerreWitness` for concrete `[Nontrivial]` inhabitation
   witnesses at `N = 1`, where the pairwise interaction sum is empty and Weyl-chamber ordering is
   vacuous).

## Main declarations

* `Papers.arxiv_2004_14613.weylChamberB`, `Papers.arxiv_2004_14613.strictWeylChamberB`,
  `Papers.arxiv_2004_14613.weylChamberB_two_witness`,
  `Papers.arxiv_2004_14613.betaLaguerreWeight`,
  `Papers.arxiv_2004_14613.integrable_betaLaguerreWeight`,
  `Papers.arxiv_2004_14613.betaLaguerrePartition`,
  `Papers.arxiv_2004_14613.betaLaguerrePartition_pos`,
  `Papers.arxiv_2004_14613.betaLaguerreDensity`,
  `Papers.arxiv_2004_14613.betaLaguerreMeasure`,
  `Papers.arxiv_2004_14613.betaLaguerreEnsembleMeasure`,
  `Papers.arxiv_2004_14613.betaLaguerreWeight_two_witness`,
  `Papers.arxiv_2004_14613.empiricalMeasureOfFintype_apply_Iio_zero`,
  `Papers.arxiv_2004_14613.integrable_empiricalMeasureOfFintype`,
  `Papers.arxiv_2004_14613.integral_empiricalMeasureOfFintype_real`,
  `Papers.arxiv_2004_14613.empiricalMoment`,
  `Papers.arxiv_2004_14613.integral_pow_empiricalMeasureOfFintype`,
  `Papers.arxiv_2004_14613.empiricalMoment_mul_le`.
* `Papers.arxiv_2004_14613.radialDunklDrift`, `Papers.arxiv_2004_14613.betaLaguerreDrift`,
  `Papers.arxiv_2004_14613.IsRadialDunklTypeBProcess`,
  `Papers.arxiv_2004_14613.IsBetaLaguerreProcess`,
  `Papers.arxiv_2004_14613.isBetaLaguerreProcess_half_sq_of_isRadialDunklTypeBProcess`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2004.14613`):
Equations (1)–(3) (lines 179–186, 191–193, 206–208),
and Sections 2.1–2.2 (`W_B` lines 270–272, Equation (8) lines 295–297, lines 321–328).
-/

@[expose] public section
noncomputable section
open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2004_14613
/-! ### 1. Weyl Chamber `W_B`, β-Laguerre Ensemble Measure, and Empirical Measure -/
section WeylChamberAndBLE
/-- The closed type-B Weyl chamber `W_B = {x ∈ ℝ^N : 0 ≤ x_0 ≤ ⋯ ≤ x_{N-1}}`. -/
def weylChamberB (N : ℕ) : Set (Fin N → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ Monotone x}
theorem weylChamberB_def (N : ℕ) :
    weylChamberB N = {x : Fin N → ℝ | (∀ i, 0 ≤ x i) ∧ Monotone x} := rfl
@[simp, grind =]
theorem mem_weylChamberB {N : ℕ} {x : Fin N → ℝ} :
    x ∈ weylChamberB N ↔ (∀ i, 0 ≤ x i) ∧ Monotone x := Iff.rfl
/-- `weylChamberB N` is closed in `Fin N → ℝ`. -/
theorem isClosed_weylChamberB (N : ℕ) : IsClosed (weylChamberB N) := by
  rw [show weylChamberB N = (⋂ i : Fin N, {x : Fin N → ℝ | 0 ≤ x i}) ∩
      (⋂ (i : Fin N) (j : Fin N) (_ : i ≤ j), {x : Fin N → ℝ | x i ≤ x j}) by
    ext x; simp [mem_weylChamberB, Monotone]]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j))
theorem measurableSet_weylChamberB (N : ℕ) : MeasurableSet (weylChamberB N) :=
  (isClosed_weylChamberB N).measurableSet
/-- The open interior `{x ∈ ℝ^N : 0 < x_0 < ⋯ < x_{N-1}}` of `W_B`. -/
def strictWeylChamberB (N : ℕ) : Set (Fin N → ℝ) := {x | (∀ i, 0 < x i) ∧ StrictMono x}
theorem strictWeylChamberB_def (N : ℕ) :
    strictWeylChamberB N = {x : Fin N → ℝ | (∀ i, 0 < x i) ∧ StrictMono x} := rfl
@[simp, grind =]
theorem mem_strictWeylChamberB {N : ℕ} {x : Fin N → ℝ} :
    x ∈ strictWeylChamberB N ↔ (∀ i, 0 < x i) ∧ StrictMono x := Iff.rfl
theorem strictWeylChamberB_subset_weylChamberB (N : ℕ) :
    strictWeylChamberB N ⊆ weylChamberB N := fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2.monotone⟩
theorem isOpen_strictWeylChamberB (N : ℕ) : IsOpen (strictWeylChamberB N) := by
  rw [show strictWeylChamberB N = (⋂ i : Fin N, {x : Fin N → ℝ | 0 < x i}) ∩
      (⋂ (i : Fin N) (j : Fin N) (_ : i < j), {x : Fin N → ℝ | x i < x j}) by
    ext x; simp [mem_strictWeylChamberB, StrictMono]]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j))
theorem strictWeylChamberB_injective {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ strictWeylChamberB N) :
    Function.Injective x := hx.2.injective
/-- Positive and negative witnesses for `weylChamberB 2` and `strictWeylChamberB 2`. -/
theorem weylChamberB_two_witness :
    (![(1 : ℝ), 2] ∈ strictWeylChamberB 2 ∧ ![(1 : ℝ), 2] ∈ weylChamberB 2) ∧
      (![(2 : ℝ), 1] ∉ weylChamberB 2 ∧ ![(2 : ℝ), 1] ∉ strictWeylChamberB 2) := by
  have hpos : ![(1 : ℝ), 2] ∈ strictWeylChamberB 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hneg : ![(2 : ℝ), 1] ∉ weylChamberB 2 := fun h ↦ by
    have h01 := h.2 (by decide : (0 : Fin 2) ≤ 1); norm_num at h01
  exact ⟨⟨hpos, strictWeylChamberB_subset_weylChamberB 2 hpos⟩,
    ⟨hneg, fun h ↦ hneg (strictWeylChamberB_subset_weylChamberB 2 h)⟩⟩
/-- Unnormalized β-Laguerre ensemble weight on `Fin N → ℝ`, supported on `weylChamberB N`. -/
def betaLaguerreWeight (N : ℕ) (α β : ℝ) (x : Fin N → ℝ) : ℝ :=
  (weylChamberB N).indicator (fun y ↦ (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i| ^ β) *
    (∏ l : Fin N, y l ^ (α - 1) * Real.exp (-y l))) x
theorem betaLaguerreWeight_def (N : ℕ) (α β : ℝ) (x : Fin N → ℝ) :
    betaLaguerreWeight N α β x = (weylChamberB N).indicator (fun y ↦
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i| ^ β) *
        (∏ l : Fin N, y l ^ (α - 1) * Real.exp (-y l))) x := rfl
theorem betaLaguerreWeight_of_mem {N : ℕ} {α β : ℝ} {x : Fin N → ℝ} (hx : x ∈ weylChamberB N) :
    betaLaguerreWeight N α β x = (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| ^ β) *
      (∏ l : Fin N, x l ^ (α - 1) * Real.exp (-x l)) := Set.indicator_of_mem hx _
theorem betaLaguerreWeight_of_notMem {N : ℕ} {α β : ℝ} {x : Fin N → ℝ}
    (hx : x ∉ weylChamberB N) : betaLaguerreWeight N α β x = 0 := Set.indicator_of_notMem hx _
theorem betaLaguerreWeight_nonneg (N : ℕ) (α β : ℝ) (x : Fin N → ℝ) :
    0 ≤ betaLaguerreWeight N α β x := by
  rw [betaLaguerreWeight_def]
  exact Set.indicator_nonneg (fun y (hy : y ∈ weylChamberB N) ↦ mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.prod_nonneg fun l _ ↦ mul_nonneg (Real.rpow_nonneg (hy.1 l) _) (Real.exp_nonneg _))) x
theorem betaLaguerreWeight_pos_of_mem_strictWeylChamberB {N : ℕ} {α β : ℝ} {x : Fin N → ℝ}
    (hx : x ∈ strictWeylChamberB N) : 0 < betaLaguerreWeight N α β x := by
  rw [betaLaguerreWeight_of_mem (strictWeylChamberB_subset_weylChamberB N hx)]
  exact mul_pos (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ hj ↦
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_pos.mpr (hx.2 (Finset.mem_Ioi.mp hj))).ne') _)
    (Finset.prod_pos fun l _ ↦ mul_pos (Real.rpow_pos_of_pos (hx.1 l) _) (Real.exp_pos _))
/-- Positive and negative witnesses for `betaLaguerreWeight` at `N = 2`. -/
theorem betaLaguerreWeight_two_witness (α β : ℝ) :
    0 < betaLaguerreWeight 2 α β ![(1 : ℝ), 2] ∧ betaLaguerreWeight 2 α β ![(2 : ℝ), 1] = 0 :=
  ⟨betaLaguerreWeight_pos_of_mem_strictWeylChamberB weylChamberB_two_witness.1.1,
    betaLaguerreWeight_of_notMem weylChamberB_two_witness.2.1⟩
theorem measurable_betaLaguerreWeight (N : ℕ) (α β : ℝ) :
    Measurable (betaLaguerreWeight N α β) := by
  rw [show betaLaguerreWeight N α β = (weylChamberB N).indicator (fun x ↦
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| ^ β) *
        (∏ l : Fin N, x l ^ (α - 1) * Real.exp (-x l))) from funext (betaLaguerreWeight_def N α β)]
  exact Measurable.indicator (Measurable.mul
    (Finset.measurable_prod Finset.univ fun i _ ↦ Finset.measurable_prod (Finset.Ioi i) fun j _ ↦
      (continuous_abs.measurable.comp
        ((measurable_pi_apply (a := j) : Measurable fun x : Fin N → ℝ ↦ x j).sub
          (measurable_pi_apply i))).pow_const β)
    (Finset.measurable_prod Finset.univ fun l _ ↦
      ((measurable_pi_apply (a := l) : Measurable fun x : Fin N → ℝ ↦ x l).pow_const (α - 1)).mul
        (Real.measurable_exp.comp (measurable_pi_apply l).neg))) (measurableSet_weylChamberB N)

private lemma ae_forall_ne_zero_pi (N : ℕ) :
    ∀ᵐ x : Fin N → ℝ ∂(volume : Measure (Fin N → ℝ)), ∀ l : Fin N, x l ≠ 0 := by
  rw [ae_all_iff]; intro l; rw [ae_iff, show {x : Fin N → ℝ | ¬x l ≠ 0} =
      Set.univ.pi (Function.update (fun _ : Fin N ↦ (Set.univ : Set ℝ)) l {0}) by
    ext x; simp only [Set.mem_ofPred_eq, not_not, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun hx i ↦ by by_cases hi : i = l <;> simp [hi, hx], fun hx ↦ by simpa using hx l⟩]
  change Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
/-- For `α > 0` and `β > 0`, `betaLaguerreWeight N α β` is Lebesgue-integrable on `Fin N → ℝ`. -/
theorem integrable_betaLaguerreWeight {N : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (betaLaguerreWeight N α β) (volume : Measure (Fin N → ℝ)) := by
  let g : Fin N → ℝ → ℝ := fun l t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-u) * u ^ (α + (l : ℕ) * β - 1)) t
  have hprod_int : Integrable (fun x : Fin N → ℝ ↦ ∏ l : Fin N, g l (x l))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) :=
    Integrable.fintype_prod fun l ↦
      (Real.GammaIntegral_convergent (s := α + (l : ℕ) * β) (by positivity)).integrable_indicator
        measurableSet_Ioi
  refine hprod_int.mono' (measurable_betaLaguerreWeight N α β).aestronglyMeasurable
    ((ae_forall_ne_zero_pi N).mono fun x hx_ne ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (betaLaguerreWeight_nonneg N α β x)]
  by_cases hx : x ∈ weylChamberB N
  · have hx_pos : ∀ l : Fin N, 0 < x l := fun l ↦ lt_of_le_of_ne (hx.1 l) (hx_ne l).symm
    rw [betaLaguerreWeight_of_mem hx]
    have hvand : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| ^ β ≤
        ∏ l : Fin N, (x l) ^ ((l : ℕ) * β) := by
      calc ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| ^ β
          ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j) ^ β := by
            gcongr with i _ j hj
            rw [abs_of_nonneg (sub_nonneg.mpr (hx.2 (Finset.mem_Ioi.mp hj).le))]
            exact sub_le_self _ (hx.1 i)
        _ = ∏ j : Fin N, ∏ _i ∈ Finset.Iio j, (x j) ^ β := by
            rw [Finset.prod_sigma', Finset.prod_sigma']
            exact Finset.prod_nbij (fun p : (i : Fin N) × Fin N ↦ ⟨p.2, p.1⟩)
              (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                Finset.mem_Iio.mpr (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)⟩)
              (fun a _ b _ hab ↦ by cases a; cases b; cases hab; rfl)
              (fun q hq ↦ ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                Finset.mem_Ioi.mpr (Finset.mem_Iio.mp (Finset.mem_sigma.mp hq).2)⟩, rfl⟩)
              (fun _ _ ↦ rfl)
        _ = ∏ l : Fin N, (x l) ^ ((l : ℕ) * β) := Finset.prod_congr rfl fun l _ ↦ by
            rw [Finset.prod_const, Fin.card_Iio, ← Real.rpow_natCast,
              ← Real.rpow_mul (hx_pos l).le, mul_comm]
    refine (mul_le_mul_of_nonneg_right hvand (Finset.prod_nonneg fun l _ ↦
      mul_nonneg (Real.rpow_nonneg (hx_pos l).le _) (Real.exp_nonneg _))).trans_eq ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    dsimp only [g]; rw [Set.indicator_of_mem (hx_pos l)]
    rw [← show x l ^ ((l : ℕ) * β) * x l ^ (α - 1) = x l ^ (α + (l : ℕ) * β - 1) by
      rw [← Real.rpow_add (hx_pos l)]; congr 1; ring]; ring
  · rw [betaLaguerreWeight_of_notMem hx]
    exact Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg
      (fun _ hu ↦ mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _)) _
/-- The β-Laguerre ensemble partition function `Z_{N, α, β} = ∫ x, betaLaguerreWeight N α β x`. -/
def betaLaguerrePartition (N : ℕ) (α β : ℝ) : ℝ := ∫ x : Fin N → ℝ, betaLaguerreWeight N α β x
theorem betaLaguerrePartition_def (N : ℕ) (α β : ℝ) :
    betaLaguerrePartition N α β = ∫ x : Fin N → ℝ, betaLaguerreWeight N α β x := rfl
/-- For `α > 0` and `β > 0`, the β-Laguerre partition function is strictly positive. -/
theorem betaLaguerrePartition_pos {N : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < betaLaguerrePartition N α β := by
  have hint := integrable_betaLaguerreWeight (N := N) hα hβ
  refine lt_of_lt_of_le ?_ (setIntegral_le_integral (s := strictWeylChamberB N) hint
    (.of_forall (betaLaguerreWeight_nonneg N α β)))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall (betaLaguerreWeight_nonneg N α β)) hint.integrableOn]
  exact lt_of_lt_of_le ((isOpen_strictWeylChamberB N).measure_pos volume
    ⟨fun i : Fin N ↦ (i : ℝ) + 1, fun _ ↦ by positivity, fun i j hij ↦ by
      have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith⟩)
    (measure_mono fun x hx ↦ ⟨(betaLaguerreWeight_pos_of_mem_strictWeylChamberB hx).ne', hx⟩)
/-- Normalized β-Laguerre ensemble density `Z_{N, α, β}⁻¹ * betaLaguerreWeight N α β x`. -/
def betaLaguerreDensity (N : ℕ) (α β : ℝ) (x : Fin N → ℝ) : ℝ :=
  (betaLaguerrePartition N α β)⁻¹ * betaLaguerreWeight N α β x
theorem betaLaguerreDensity_def (N : ℕ) (α β : ℝ) (x : Fin N → ℝ) :
    betaLaguerreDensity N α β x =
      (betaLaguerrePartition N α β)⁻¹ * betaLaguerreWeight N α β x := rfl
theorem betaLaguerreDensity_nonneg {N : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : Fin N → ℝ) :
    0 ≤ betaLaguerreDensity N α β x :=
  mul_nonneg (inv_nonneg.mpr (betaLaguerrePartition_pos hα hβ).le)
    (betaLaguerreWeight_nonneg N α β x)
theorem integral_betaLaguerreDensity {N : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : Fin N → ℝ, betaLaguerreDensity N α β x = 1 := by
  rw [show betaLaguerreDensity N α β =
      fun x ↦ (betaLaguerrePartition N α β)⁻¹ * betaLaguerreWeight N α β x from rfl,
    integral_const_mul, ← betaLaguerrePartition_def,
    inv_mul_cancel₀ (betaLaguerrePartition_pos hα hβ).ne']
/-- The β-Laguerre ensemble measure on `Fin N → ℝ`. -/
def betaLaguerreMeasure (N : ℕ) (α β : ℝ) : Measure (Fin N → ℝ) :=
  (volume : Measure (Fin N → ℝ)).withDensity fun x ↦ ENNReal.ofReal (betaLaguerreDensity N α β x)
theorem betaLaguerreMeasure_def (N : ℕ) (α β : ℝ) :
    betaLaguerreMeasure N α β = (volume : Measure (Fin N → ℝ)).withDensity fun x ↦
      ENNReal.ofReal (betaLaguerreDensity N α β x) := rfl
theorem isProbabilityMeasure_betaLaguerreMeasure {N : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaLaguerreMeasure N α β) := by
  refine ⟨?_⟩
  have hint : Integrable (betaLaguerreDensity N α β) (volume : Measure (Fin N → ℝ)) :=
    (integrable_betaLaguerreWeight hα hβ).const_mul _
  rw [betaLaguerreMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (betaLaguerreDensity_nonneg hα hβ)),
    integral_betaLaguerreDensity hα hβ, ENNReal.ofReal_one]
/-- The canonical β-Laguerre ensemble as a `ProbabilityMeasure (Fin N → ℝ)`. -/
def betaLaguerreEnsembleMeasure (N : ℕ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityMeasure (Fin N → ℝ) :=
  ⟨betaLaguerreMeasure N α β, isProbabilityMeasure_betaLaguerreMeasure hα hβ⟩
@[simp, grind =]
theorem coe_betaLaguerreEnsembleMeasure (N : ℕ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (betaLaguerreEnsembleMeasure N α β hα hβ : Measure (Fin N → ℝ)) =
      betaLaguerreMeasure N α β := rfl
end WeylChamberAndBLE

section EmpiricalMeasureAndMoments
/-- The canonical empirical measure `empiricalMeasureOfFintype x` assigns zero mass to `(-∞, 0)`
whenever every coordinate `x i` is nonnegative. -/
theorem empiricalMeasureOfFintype_apply_Iio_zero {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx : ∀ i, 0 ≤ x i) : (empiricalMeasureOfFintype x : Measure ℝ) (Set.Iio 0) = 0 := by
  rw [empiricalMeasureOfFintype_apply measurableSet_Iio]
  rw [Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (not_lt.mpr (hx i)) _, mul_zero]
/-- Every function on `ℝ` is integrable against `empiricalMeasureOfFintype x` (a finite sum of
Dirac point masses). -/
theorem integrable_empiricalMeasureOfFintype {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} [NeZero N] (x : Fin N → ℝ) (f : ℝ → E) :
    Integrable f (empiricalMeasureOfFintype x : Measure ℝ) := by
  rw [empiricalMeasureOfFintype_toMeasure]
  exact integrable_finsetSum_measure.mpr fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (by simpa using NeZero.ne N))
/-- Integration of any real function against `empiricalMeasureOfFintype x` equals the empirical
average `(N : ℝ)⁻¹ * ∑ i, f (x i)`. -/
theorem integral_empiricalMeasureOfFintype_real {N : ℕ} [NeZero N] (x : Fin N → ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(empiricalMeasureOfFintype x : Measure ℝ) = (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i) := by
  rw [empiricalMeasureOfFintype_toMeasure, integral_finsetSum_measure (fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (by simpa using NeZero.ne N)))]
  simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
    integral_dirac, smul_eq_mul, ← Finset.mul_sum]
/-- The `k`-th empirical moment `(1 / N) ∑_{i = 1}^N x_i^k`. -/
def empiricalMoment (N : ℕ) (x : Fin N → ℝ) (k : ℕ) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, (x i) ^ k
theorem empiricalMoment_def (N : ℕ) (x : Fin N → ℝ) (k : ℕ) :
    empiricalMoment N x k = (N : ℝ)⁻¹ * ∑ i : Fin N, (x i) ^ k := rfl
@[simp, grind =]
theorem empiricalMoment_zero {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) : empiricalMoment N x 0 = 1 := by
  rw [empiricalMoment_def]; simp [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hN.ne')]
theorem empiricalMoment_nonneg {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    0 ≤ empiricalMoment N x k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hx i) k)
/-- The `k`-th power moment of `empiricalMeasureOfFintype x` equals `empiricalMoment N x k`. -/
theorem integral_pow_empiricalMeasureOfFintype {N : ℕ} [NeZero N] (x : Fin N → ℝ) (k : ℕ) :
    ∫ y, y ^ k ∂(empiricalMeasureOfFintype x : Measure ℝ) = empiricalMoment N x k :=
  integral_empiricalMeasureOfFintype_real x (fun y ↦ y ^ k)
/-- **Chebyshev moment product inequality**: `S_i(x) * S_j(x) ≤ S_{i + j}(x)`. -/
theorem empiricalMoment_mul_le {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} (hx : ∀ r, 0 ≤ x r)
    (i j : ℕ) : empiricalMoment N x i * empiricalMoment N x j ≤ empiricalMoment N x (i + j) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcheb : 0 ≤ ∑ a : Fin N, ∑ b : Fin N, (x a ^ i - x b ^ i) * (x a ^ j - x b ^ j) :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ (le_total (x a) (x b)).elim
      (fun h ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (hx a) h i))
        (sub_nonpos.mpr (pow_le_pow_left₀ (hx a) h j)))
      (fun h ↦ mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hx b) h i))
        (sub_nonneg.mpr (pow_le_pow_left₀ (hx b) h j)))
  have hexp : ∑ a : Fin N, ∑ b : Fin N, (x a ^ i - x b ^ i) * (x a ^ j - x b ^ j) =
      2 * (N : ℝ) * (∑ a : Fin N, x a ^ (i + j)) -
        2 * (∑ a : Fin N, x a ^ i) * (∑ b : Fin N, x b ^ j) := by
    simp_rw [show ∀ a b : Fin N, (x a ^ i - x b ^ i) * (x a ^ j - x b ^ j) =
        x a ^ (i + j) + x b ^ (i + j) - x a ^ i * x b ^ j - x b ^ i * x a ^ j from
      fun _ _ ↦ by rw [pow_add, pow_add]; ring, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ a : Fin N, ∑ b : Fin N, x a ^ i * x b ^ j =
        (∑ a : Fin N, x a ^ i) * (∑ b : Fin N, x b ^ j) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ a : Fin N, ∑ b : Fin N, x b ^ i * x a ^ j =
        (∑ a : Fin N, x a ^ i) * (∑ b : Fin N, x b ^ j) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, h2, ← Finset.mul_sum]; ring
  rw [hexp] at hcheb; rw [empiricalMoment_def, empiricalMoment_def, empiricalMoment_def]
  have hdiv := mul_le_mul_of_nonneg_left (show (∑ a : Fin N, x a ^ i) * (∑ b : Fin N, x b ^ j) ≤
    (N : ℝ) * ∑ a : Fin N, x a ^ (i + j) by linarith) (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
  linarith [show ((N : ℝ) ^ 2)⁻¹ * ((∑ a : Fin N, x a ^ i) * (∑ b : Fin N, x b ^ j)) =
      (N : ℝ)⁻¹ * (∑ a : Fin N, x a ^ i) * ((N : ℝ)⁻¹ * ∑ b : Fin N, x b ^ j) by field_simp [hN0],
    show ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ a : Fin N, x a ^ (i + j)) =
      (N : ℝ)⁻¹ * ∑ a : Fin N, x a ^ (i + j) by field_simp [hN0]]
end EmpiricalMeasureAndMoments
/-! ### 2. Type-B Radial Dunkl Process and β-Laguerre Process SDEs -/

section RadialDunklAndBetaLaguerreSDE
/-- Drift of the `i`-th coordinate of the type-B radial Dunkl SDE. -/
def radialDunklDrift (N : ℕ) (k₁ k₂ : ℝ) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  k₁ / x i + k₂ * ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i ^ 2 - x j ^ 2) - x i / 2
theorem radialDunklDrift_def (N : ℕ) (k₁ k₂ : ℝ) (i : Fin N) (x : Fin N → ℝ) :
    radialDunklDrift N k₁ k₂ i x =
      k₁ / x i + k₂ * ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i ^ 2 - x j ^ 2) - x i / 2 := rfl
/-- Drift of the `i`-th coordinate of the Ornstein–Uhlenbeck β-Laguerre SDE. -/
def betaLaguerreDrift (N : ℕ) (α β : ℝ) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  -x i + α + (β / 2) * ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i - x j)
theorem betaLaguerreDrift_def (N : ℕ) (α β : ℝ) (i : Fin N) (x : Fin N → ℝ) :
    betaLaguerreDrift N α β i x =
      -x i + α + (β / 2) * ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i - x j) := rfl
/-- Algebraic drift transformation under `λ_j = x_j² / 2` for `x_i ≠ 0`. -/
theorem mul_radialDunklDrift_add_half {N : ℕ} (k₁ k₂ : ℝ) (i : Fin N) {x : Fin N → ℝ}
    (hxi : x i ≠ 0) : x i * radialDunklDrift N k₁ k₂ i x + 1 / 2 =
      betaLaguerreDrift N (k₁ + 1 / 2) (2 * k₂) i (fun j ↦ (x j) ^ 2 / 2) := by
  rw [radialDunklDrift_def, betaLaguerreDrift_def]
  have hsum : x i * ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i ^ 2 - x j ^ 2) =
      ∑ j ∈ Finset.univ.erase i, (2 * ((x i) ^ 2 / 2)) / ((x i) ^ 2 / 2 - (x j) ^ 2 / 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hsq : x i ^ 2 - x j ^ 2 = 0
    · rw [hsq, show (x i) ^ 2 / 2 - (x j) ^ 2 / 2 = 0 by linarith, div_zero, div_zero, mul_zero]
    · have hsq' : (x i) ^ 2 / 2 - (x j) ^ 2 / 2 ≠ 0 := fun h ↦ hsq (by linarith)
      field_simp [hsq, hsq']
  rw [show x i * (k₁ / x i + k₂ * ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i ^ 2 - x j ^ 2) -
        x i / 2) + 1 / 2 = x i * (k₁ / x i) +
      k₂ * (x i * ∑ j ∈ Finset.univ.erase i, (2 * x i) / (x i ^ 2 - x j ^ 2)) - x i ^ 2 / 2 + 1 / 2
    by ring, mul_div_cancel₀ k₁ hxi, hsum]; ring

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
/-- Predicate characterizing an Ornstein–Uhlenbeck **type-B radial Dunkl process** with positive
root multiplicities `k₁, k₂ > 0`. -/
def IsRadialDunklTypeBProcess (ℱ : Filtration ℝ≥0 mΩ) (B : Fin N → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (k₁ k₂ : ℝ) (X : Fin N → ℝ≥0 → Ω → ℝ) : Prop :=
  0 < k₁ ∧ 0 < k₂ ∧
  (∀ i, IsStronglyPredictable ℱ (X i)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω)) ∧
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (fun i ↦ X i t ω) ∈ weylChamberB N) ∧
  (∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume, (fun i ↦ X i s ω) ∈ strictWeylChamberB N) ∧
  (∀ i T, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ radialDunklDrift N k₁ k₂ i (X · s ω)) (Iic T) nnvolume) ∧
  (∀ i, ∀ᵐ ω ∂P, ∀ t, X i t ω = X i 0 ω + B i t ω +
    ∫ s in Iic t, radialDunklDrift N k₁ k₂ i (X · s ω) ∂nnvolume)
@[simp low, grind =]
theorem isRadialDunklTypeBProcess_iff {k₁ k₂ : ℝ} {X : Fin N → ℝ≥0 → Ω → ℝ} :
    IsRadialDunklTypeBProcess ℱ B P k₁ k₂ X ↔
      0 < k₁ ∧ 0 < k₂ ∧
      (∀ i, IsStronglyPredictable ℱ (X i)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (fun i ↦ X i t ω) ∈ weylChamberB N) ∧
      (∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume, (fun i ↦ X i s ω) ∈ strictWeylChamberB N) ∧
      (∀ i T, ∀ᵐ ω ∂P,
        IntegrableOn (fun s ↦ radialDunklDrift N k₁ k₂ i (X · s ω)) (Iic T) nnvolume) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t, X i t ω = X i 0 ω + B i t ω +
        ∫ s in Iic t, radialDunklDrift N k₁ k₂ i (X · s ω) ∂nnvolume) := Iff.rfl
/-- Predicate characterizing an Ornstein–Uhlenbeck **β-Laguerre process** with parameters
`α > 0` and `β > 0`. -/
def IsBetaLaguerreProcess (hB : IsFilteredIndepPreBrownian ℱ B P) (α β : ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) : Prop :=
  0 < α ∧ 0 < β ∧
  (∀ i, IsStronglyPredictable ℱ (Λ i)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ Λ i t ω)) ∧
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (fun i ↦ Λ i t ω) ∈ weylChamberB N) ∧
  (∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume, (fun i ↦ Λ i s ω) ∈ strictWeylChamberB N) ∧
  (∀ i T, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ betaLaguerreDrift N α β i (Λ · s ω)) (Iic T) nnvolume) ∧
  (∀ i, ∀ᵐ ω ∂P, ∀ t, Λ i t ω = Λ i 0 ω +
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
      (fun s ω' ↦ Real.sqrt (2 * Λ i s ω')) t ω +
    ∫ s in Iic t, betaLaguerreDrift N α β i (Λ · s ω) ∂nnvolume)
@[simp low, grind =]
theorem isBetaLaguerreProcess_iff {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} :
    IsBetaLaguerreProcess hB α β Λ ↔
      0 < α ∧ 0 < β ∧
      (∀ i, IsStronglyPredictable ℱ (Λ i)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ Λ i t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (fun i ↦ Λ i t ω) ∈ weylChamberB N) ∧
      (∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume, (fun i ↦ Λ i s ω) ∈ strictWeylChamberB N) ∧
      (∀ i T, ∀ᵐ ω ∂P,
        IntegrableOn (fun s ↦ betaLaguerreDrift N α β i (Λ · s ω)) (Iic T) nnvolume) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t, Λ i t ω = Λ i 0 ω +
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ Real.sqrt (2 * Λ i s ω')) t ω +
        ∫ s in Iic t, betaLaguerreDrift N α β i (Λ · s ω) ∂nnvolume) := Iff.rfl

theorem IsBetaLaguerreProcess.alpha_pos {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) : 0 < α := hΛ.1
theorem IsBetaLaguerreProcess.beta_pos {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) : 0 < β := hΛ.2.1
theorem IsBetaLaguerreProcess.beta_nonneg {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) : 0 ≤ β := hΛ.2.1.le
theorem IsBetaLaguerreProcess.isStronglyPredictable {hB : IsFilteredIndepPreBrownian ℱ B P}
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (i : Fin N) :
    IsStronglyPredictable ℱ (Λ i) := hΛ.2.2.1 i
theorem IsBetaLaguerreProcess.ae_continuous {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (i : Fin N) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ Λ i t ω) := hΛ.2.2.2.1 i
theorem IsBetaLaguerreProcess.ae_weylChamberB {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (fun i ↦ Λ i t ω) ∈ weylChamberB N := hΛ.2.2.2.2.1
theorem IsBetaLaguerreProcess.ae_strictWeylChamberB {hB : IsFilteredIndepPreBrownian ℱ B P}
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume, (fun i ↦ Λ i s ω) ∈ strictWeylChamberB N := hΛ.2.2.2.2.2.1
theorem IsBetaLaguerreProcess.ae_integrableOn_drift {hB : IsFilteredIndepPreBrownian ℱ B P}
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (i : Fin N)
    (T : ℝ≥0) : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ betaLaguerreDrift N α β i (Λ · s ω)) (Iic T) nnvolume :=
  hΛ.2.2.2.2.2.2.1 i T
theorem IsBetaLaguerreProcess.ae_sde {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (i : Fin N) :
    ∀ᵐ ω ∂P, ∀ t, Λ i t ω = Λ i 0 ω + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ Real.sqrt (2 * Λ i s ω')) t ω +
      ∫ s in Iic t, betaLaguerreDrift N α β i (Λ · s ω) ∂nnvolume := hΛ.2.2.2.2.2.2.2 i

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

/-- **Half-square transformation from type-B radial Dunkl to β-Laguerre SDE**:
if `X` is a type-B radial Dunkl process with `(k₁, k₂)`, then `Λ i t ω = (X i t ω)² / 2` is a
β-Laguerre process with `α = k₁ + 1/2` and `β = 2 k₂`. -/
theorem isBetaLaguerreProcess_half_sq_of_isRadialDunklTypeBProcess
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {k₁ k₂ : ℝ} {X : Fin N → ℝ≥0 → Ω → ℝ} (hX : IsRadialDunklTypeBProcess ℱ B P k₁ k₂ X) :
    IsBetaLaguerreProcess hB (k₁ + 1 / 2) (2 * k₂) (fun i t ω ↦ (X i t ω) ^ 2 / 2) := by
  have := hB.isProbabilityMeasure
  rcases hX with ⟨hk₁, hk₂, hX_pred, hX_cont, hX_W, hX_strict, hX_drift_int, hX_sde⟩
  let Λ : Fin N → ℝ≥0 → Ω → ℝ := fun i t ω ↦ (X i t ω) ^ 2 / 2
  have hΛ_pred (i : Fin N) : IsStronglyPredictable ℱ (Λ i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((hX_pred i).pow 2).div stronglyMeasurable_const
  refine ⟨by linarith, by linarith,
    hΛ_pred, fun i ↦ (hX_cont i).mono fun _ hω ↦ (hω.pow 2).div_const 2,
    hX_W.mono fun ω hω t ↦ ⟨fun i ↦ by dsimp only [Λ]; positivity, fun i j hij ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ((hω t).1 i) ((hω t).2 hij) 2) (by norm_num)⟩,
    hX_strict.mono fun ω hω ↦ hω.mono fun s hs ↦
      ⟨fun i ↦ div_pos (sq_pos_of_pos (hs.1 i)) (by norm_num), fun i j hij ↦
        div_lt_div_of_pos_right (pow_lt_pow_left₀ (hs.2 hij) (hs.1 i).le two_ne_zero)
          (by norm_num)⟩,
    fun i T ↦ ?_, fun i ↦ ?_⟩
  · filter_upwards [hX_cont i, hX_strict, hX_drift_int i T] with ω hcω hstω hdω
    exact ((integrableOn_Iic_continuous_mul hcω hdω).add
      (integrableOn_Iic_of_continuous (continuous_const (y := (1 / 2 : ℝ))) T)).congr
      ((ae_restrict_of_ae hstω).mono fun s hs ↦
        mul_radialDunklDrift_add_half k₁ k₂ i (x := fun j ↦ X j s ω) (hs.1 i).ne')
  · have hWi := hB.coord_isFilteredPreBrownianReal i
    let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    have hdf : deriv f = fun u ↦ u := funext fun u ↦
      ((hasDerivAt_pow 2 u).div_const 2).deriv.trans (by ring)
    have hddf : deriv (deriv f) = fun _ ↦ (1 : ℝ) := by rw [hdf]; exact funext deriv_id
    have hito_all := ito_formula_all (σ := fun _ _ ↦ (1 : ℝ)) (f := f)
      hWi (hc i) ((contDiff_id.pow 2).div_const 2) (hX_pred i)
      (hX_cont i) ((locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const)
      (hX_drift_int i) (by
        filter_upwards [hX_sde i, hWi.localItoIntegral_one_indist (hc i)] with ω hsde h1 t
        rw [show (fun s ω' ↦ (1 : ℝ)) = (1 : ℝ≥0 → Ω → ℝ) from rfl, h1 t]; exact hsde t)
    have hX_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv f (X i s ω) * (1 : ℝ)) := by
      rw [hdf]; simpa only [mul_one] using
        locallyBrownianIntegrable_of_continuous (hX_pred i) (hX_cont i)
    have hsqrt_pred : IsStronglyPredictable ℱ (fun s ω ↦ Real.sqrt (2 * Λ i s ω)) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact Real.continuous_sqrt.stronglyMeasurable.comp_measurable
        ((hΛ_pred i).const_mul 2).measurable
    have hcongr := hWi.localItoIntegral_congr_indist (hc i) hX_loc hsqrt_pred fun _ ↦
      hX_W.mono fun ω hω ↦ .of_forall fun s ↦ by
        rw [hdf, mul_one]; dsimp only [Λ]
        rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq ((hω s).1 i)]
    filter_upwards [hito_all, hcongr, hX_strict] with ω hito heq hst t
    have ht := hito t; rw [heq t, hddf, hdf, setIntegral_congr_ae measurableSet_Iic
      (hst.mono fun s hs _ ↦ by simpa only [mul_one, one_pow] using
        mul_radialDunklDrift_add_half k₁ k₂ i (x := fun j ↦ X j s ω) (hs.1 i).ne')] at ht
    change Λ i t ω - Λ i 0 ω = _ at ht
    change Λ i t ω = Λ i 0 ω + hWi.localItoIntegral (fun s ω' ↦ Real.sqrt (2 * Λ i s ω')) t ω +
      ∫ s in Iic t, betaLaguerreDrift N (k₁ + 1 / 2) (2 * k₂) i (fun j ↦ Λ j s ω) ∂nnvolume
    linarith
end RadialDunklAndBetaLaguerreSDE

end Papers.arxiv_2004_14613
end
end
