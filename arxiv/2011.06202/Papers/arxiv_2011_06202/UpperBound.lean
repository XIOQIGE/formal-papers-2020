module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06202.Defs
public import Papers.arxiv_2011_06202.ExtensionMechanism
public import Papers.arxiv_2011_06202.TypicalSetConcentration
public import Papers.arxiv_2011_06202.TypicalHamming
public import Papers.arxiv_2011_06202.LowerBounds

import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sample-Complexity Upper Bounds and Minimax Rate Optimality (`arXiv:2011.06202v1`)

Formalizes the concentration of the restricted flattened-Laplace mechanism on `repTypicalSet`,
general `ε`-differentially private extension upper bounds, constant-`C` and logarithmic-`C`
sample-complexity upper bounds for `explicitExtendedMech`, minimax risk and sample-complexity
upper bounds, and the matching two-sided minimax optimal rate theorem (`thm:rate`).

## Main declarations

- `Papers.arxiv_2011_06202.restrictedMech_prob_abs_sub_ge_le`,
  `Papers.arxiv_2011_06202.accuracy_typical`,
  `Papers.arxiv_2011_06202.accuracy_typical_half`: quantitative and sample-complexity
  concentration of `restrictedMech` around `leftMedian X` on `repTypicalSet`.
- `Papers.arxiv_2011_06202.erratum_accuracy_typical_needs_C`: counterexample showing the
  necessity of the `C` factor on `Real.log (R / α + 1) / (ε * L * r)` under the repaired cap
  `L * r * n / (2 * C)`.
- `Papers.arxiv_2011_06202.upper_bound0_of_extension`,
  `Papers.arxiv_2011_06202.thm_upper_bound0`,
  `Papers.arxiv_2011_06202.thm_upper_bound`,
  `Papers.arxiv_2011_06202.thm_upper_bound_half`: general and constant-`C = 12` estimation-risk
  upper bounds for DP extensions agreeing with `restrictedMech` on `repTypicalSet` and for
  `explicitExtendedMech`.
- `Papers.arxiv_2011_06202.minimaxRisk_upper_bound`,
  `Papers.arxiv_2011_06202.minimaxRisk_upper_bound_half`,
  `Papers.arxiv_2011_06202.sampleComplexity_upper_bound`,
  `Papers.arxiv_2011_06202.sampleComplexity_upper_bound_half`: minimax risk and sample-complexity
  upper bounds across `β ∈ (0, 1)` and `β ∈ (0, 1 / 2]`.
- `Papers.arxiv_2011_06202.cor_upper_bound`,
  `Papers.arxiv_2011_06202.cor_upper_bound_explicit`: sample-complexity upper bounds for
  logarithmically scaling `C = C₀ * Real.log n`.
- `Papers.arxiv_2011_06202.thm_rate`: matching two-sided optimal minimax sample-complexity rate
  combining `sampleComplexity_upper_bound_half` and `minimax_sampleComplexity_lower_bound`.

## Source correspondence

Formalized from `arXiv:2011.06202v1`:
- `Lemma 3.4` and `Lemma B.2`
  (`MainStatistical.tex:75-77`, `AppendixMedian.tex:92-127`):
  `restrictedMech_prob_abs_sub_ge_le`, `accuracy_typical`, `accuracy_typical_half`.
- `Theorem B.5` and `Theorem 3.6` (`MainStatistical.tex:94-97`,
  `AppendixMedian.tex:282-325`): `upper_bound0_of_extension`, `thm_upper_bound0`,
  `thm_upper_bound`, `thm_upper_bound_half`, `minimaxRisk_upper_bound`,
  `sampleComplexity_upper_bound`.
- `Theorem 4.3` / `Remark 4.4` / `Corollary 4.14` (`MainAlgorithm.tex:87-101, 735-739`):
  `cor_upper_bound`, `cor_upper_bound_explicit`.
- `Theorem 3.1` (`MainStatistical.tex:19-24`): `thm_rate`.

## Formalization notes

- Under the repaired flattened-Laplace cap `L * r * n / (2 * C)` (required for `ε / 2`-DP in
  `Defs.lean` and `ExtensionMechanism.lean`), the flat tail density on `mechDomain R C r` has
  height `exp (-(ε * L * r * n) / (8 * C))` and width `2 * R + (8 * C - 3) * r`. Hence when `C`
  is quantified (`1 < C` or `10 ≤ C`), the global term in `accuracy_typical`,
  `accuracy_typical_half`, `upper_bound0_of_extension`, and `thm_upper_bound0` necessarily takes
  the form `C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)` (disproved without `C` in
  `erratum_accuracy_typical_needs_C`). At constant `C = 12` (`thm_upper_bound`,
  `sampleComplexity_upper_bound`, `thm_rate`), the `12` and `log 12` factors absorb into `K`.
- At logarithmic scaling `C = C₀ * Real.log n`, the `C * Real.log C` factor gives
  `(n : ℝ) / (Real.log n * Real.log (C₀ * Real.log n)) ≥ K * C₀ * B` in `cor_upper_bound` (and
  `n ≥ K' * (C₀ * B) * (Real.log (C₀ * B)) ^ 2` in `cor_upper_bound_explicit`).
- Matching `LowerBounds.lean` and `Errata.lean`, `thm_rate` is parameterized by fixed margins
  `c₀ ∈ (0, 1 / 2)` (`L * r ≤ 1 / 2 - c₀`) and `β₀ ∈ (0, 1 / 2)` (`β ≤ β₀`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_06202

/-! ### Concentration of `restrictedMech` on `repTypicalSet` (`lemma:accuracy-typical`) -/

section AccuracyTypical

private lemma integrable_restrictedScore_mem (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    Integrable (restrictedScore L R r C ε n X) volume := by
  have hfun : restrictedScore L R r C ε n X =
      (mechDomain R C r).indicator (restrictedScore L R r C ε n X) := by
    ext ω
    by_cases hω : ω ∈ mechDomain R C r
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, restrictedScore_def, Set.indicator_of_notMem hω]
  rw [hfun]
  exact (integrable_indicator_iff (measurableSet_mechDomain R C r)).mpr
    (integrableOn_restrictedScore L R r C ε n X)

private lemma restrictedMech_real_eq {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (restrictedMech L R r C ε n X).real E =
      (restrictedNormConst L R r C ε n X)⁻¹ *
        ∫ ω in E, restrictedScore L R r C ε n X ω := by
  have hZ_pos := restrictedNormConst_pos (L := L) hR hr hC hε X
  have hlint : ∫⁻ ω in E, ENNReal.ofReal (restrictedScore L R r C ε n X ω) ∂volume =
      ENNReal.ofReal (∫ ω in E, restrictedScore L R r C ε n X ω) := by
    rw [← lintegral_indicator hE]
    have hind : (fun ω : ℝ ↦
          E.indicator (fun ω ↦ ENNReal.ofReal (restrictedScore L R r C ε n X ω)) ω) =
        fun ω ↦ ENNReal.ofReal (E.indicator (restrictedScore L R r C ε n X) ω) := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω]
    rw [hind, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_restrictedScore_mem L R r C ε n X).indicator hE)
        (ae_of_all _ fun ω ↦ Set.indicator_nonneg
          (fun _ _ ↦ restrictedScore_nonneg L R r C ε n X _) ω),
      integral_indicator hE]
  rw [restrictedMech_def, measureReal_def, smul_apply, smul_eq_mul,
    withDensity_apply _ hE, hlint, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZ_pos.le, ENNReal.toReal_ofReal
      (setIntegral_nonneg hE fun _ _ ↦ restrictedScore_nonneg L R r C ε n X _)]

private lemma restrictedNormConst_ge_of_typical {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 1 / 2 < C) (hε : 0 < ε)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    let a : ℝ := ε * L * (n : ℝ) / (12 * C)
    (2 / a) * (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) ≤
      restrictedNormConst L R r C ε n X := by
  intro a
  have hC_pos : 0 < C := by linarith only [hC]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let s : ℝ := (3 / 2 : ℝ) * r
  let slope : ℝ := L * (n : ℝ) / (3 * C)
  let cap : ℝ := L * r * (n : ℝ) / (2 * C)
  let f : ℝ → ℝ := flattenedScore slope cap ε 0
  have hf_cont : Continuous f := by
    have hfun : f = fun ω ↦ Real.exp (-(ε / 4) * min (slope * |0 - ω|) cap) := by
      ext ω; exact flattenedScore_def slope cap ε 0 ω
    rw [hfun]; fun_prop
  have hs_le : s ≤ R + 4 * C * r := by dsimp [s]; nlinarith only [hR, hr, hC]
  have hsub : Set.Icc (-s) s ⊆ mechDomain R C r := by
    rw [mechDomain_def]; exact Set.Icc_subset_Icc (by linarith only [hs_le]) hs_le
  have hf_int : IntegrableOn f (mechDomain R C r) volume := by
    rw [mechDomain_def]
    exact hf_cont.continuousOn.integrableOn_Icc
  have hmono : ∫ ω in Set.Icc (-s) s, f ω ≤ ∫ ω in mechDomain R C r, f ω :=
    setIntegral_mono_set hf_int
      (ae_of_all _ fun ω ↦ by dsimp [f]; rw [flattenedScore_def]; exact (Real.exp_pos _).le)
      hsub.eventuallySubset
  have hZ_eq : restrictedNormConst L R r C ε n X = ∫ ω in mechDomain R C r, f ω :=
    restrictedNormConst_eq_centered hL hr hC hX
  have hIcc_eq : ∫ ω in Set.Icc (-s) s, f ω = ∫ ω in (-s)..s, f ω := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le (by dsimp [s]; linarith only [hr])]
  have hsplit : ∫ ω in (-s)..s, f ω = (∫ ω in (-s)..0, f ω) + ∫ ω in 0..s, f ω :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hneg : ∫ ω in (-s)..0, f ω = ∫ ω in 0..s, f ω := by
    have h1 := intervalIntegral.integral_comp_neg f (a := -s) (b := 0)
    rw [neg_zero, neg_neg] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun ω _ ↦ by simp [f, flattenedScore_def, abs_neg]
  have hpos_eq : ∫ ω in 0..s, f ω = ∫ ω in 0..s, Real.exp ((-a) * ω) := by
    refine intervalIntegral.integral_congr fun ω hω ↦ ?_
    rw [Set.uIcc_of_le (by dsimp [s]; linarith only [hr])] at hω
    have hslope_le : slope * |0 - ω| ≤ cap := by
      rw [zero_sub, abs_neg, abs_of_nonneg hω.1]
      calc
        slope * ω ≤ slope * s := mul_le_mul_of_nonneg_left hω.2 (by dsimp [slope]; positivity)
        _ = cap := by dsimp [slope, s, cap]; field_simp [hC_pos.ne']
    have ha_eq : -(ε / 4) * (slope * |0 - ω|) = (-a) * ω := by
      rw [zero_sub, abs_neg, abs_of_nonneg hω.1]; dsimp [a, slope]; ring
    dsimp [f]
    rw [flattenedScore_def, min_eq_left hslope_le, ha_eq]
  have hint_eval : ∫ ω in 0..s, Real.exp ((-a) * ω) =
      (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) / a := by
    have hmul : (-a) * ∫ ω in 0..s, Real.exp ((-a) * ω) =
        ∫ x in (-a) * 0..(-a) * s, Real.exp x :=
      intervalIntegral.mul_integral_comp_mul_left (-a) (f := Real.exp)
    have has : (-a) * s = -(ε * L * r * (n : ℝ) / (8 * C)) := by
      dsimp [a, s]; field_simp [hC_pos.ne']; ring
    rw [mul_zero, integral_exp, Real.exp_zero, has] at hmul
    have h1 : ∫ ω in 0..s, Real.exp ((-a) * ω) =
        (Real.exp (-(ε * L * r * (n : ℝ) / (8 * C))) - 1) / (-a) :=
      eq_div_of_mul_eq (neg_ne_zero.mpr ha_pos.ne') (by linarith only [hmul])
    linarith only [h1, show (Real.exp (-(ε * L * r * (n : ℝ) / (8 * C))) - 1) / (-a) =
      (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) / a by ring]
  calc
    (2 / a) * (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C))))
      = (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) / a +
          (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) / a := by ring
    _ = (∫ ω in (-s)..0, f ω) + ∫ ω in 0..s, f ω := by rw [hneg, hpos_eq, hint_eval]
    _ = ∫ ω in Set.Icc (-s) s, f ω := by rw [← hsplit, ← hIcc_eq]
    _ ≤ restrictedNormConst L R r C ε n X := hmono.trans_eq hZ_eq.symm

private lemma setIntegral_exp_tail_right {a m α : ℝ} (ha : 0 < a) :
    Integrable (fun ω : ℝ ↦ (Set.Ici (m + α)).indicator
        (fun ω ↦ Real.exp (-a * (ω - m))) ω) volume ∧
      ∫ ω : ℝ, (Set.Ici (m + α)).indicator (fun ω ↦ Real.exp (-a * (ω - m))) ω =
        Real.exp (-a * α) / a := by
  let g : ℝ → ℝ := (Set.Ioi α).indicator fun t ↦ Real.exp ((-a) * t)
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_mul_Ioi (by linarith only [ha]) α)
  have hg_eval : ∫ t : ℝ, g t = Real.exp (-a * α) / a := by
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (by linarith only [ha]) α]; ring
  have hae : (fun ω : ℝ ↦ (Set.Ici (m + α)).indicator (fun ω ↦ Real.exp (-a * (ω - m))) ω) =ᵐ[
      volume] fun ω ↦ g (ω - m) := by
    filter_upwards [(Ioi_ae_eq_Ici (a := m + α)).symm.mem_iff] with ω hω
    by_cases h1 : ω ∈ Set.Ici (m + α)
    · have h2 : ω - m ∈ Set.Ioi α := by have := hω.mp h1; rw [Set.mem_Ioi] at this ⊢; linarith
      dsimp [g]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h2 : ω - m ∉ Set.Ioi α := fun h ↦ h1 (hω.mpr (by rw [Set.mem_Ioi] at h ⊢; linarith))
      dsimp [g]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  exact ⟨(hg_int.comp_sub_right m).congr hae.symm,
    by rw [integral_congr_ae hae, integral_sub_right_eq_self g m, hg_eval]⟩

private lemma setIntegral_exp_tail_left {a m α : ℝ} (ha : 0 < a) :
    Integrable (fun ω : ℝ ↦ (Set.Iic (m - α)).indicator
        (fun ω ↦ Real.exp (-a * (m - ω))) ω) volume ∧
      ∫ ω : ℝ, (Set.Iic (m - α)).indicator (fun ω ↦ Real.exp (-a * (m - ω))) ω =
        Real.exp (-a * α) / a := by
  let g : ℝ → ℝ := (Set.Iic (-α)).indicator fun t ↦ Real.exp (a * t)
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_Iic ha (-α))
  have hg_eval : ∫ t : ℝ, g t = Real.exp (-a * α) / a := by
    rw [integral_indicator measurableSet_Iic, integral_exp_mul_Iic ha (-α)]; ring_nf
  have heq : (fun ω : ℝ ↦ (Set.Iic (m - α)).indicator (fun ω ↦ Real.exp (-a * (m - ω))) ω) =
      fun ω ↦ g (ω - m) := by
    ext ω; by_cases h1 : ω ∈ Set.Iic (m - α)
    · have h2 : ω - m ∈ Set.Iic (-α) := by rw [Set.mem_Iic] at h1 ⊢; linarith
      dsimp [g]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; ring_nf
    · have h2 : ω - m ∉ Set.Iic (-α) := by rw [Set.mem_Iic] at h1 ⊢; linarith
      dsimp [g]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [heq]
  exact ⟨hg_int.comp_sub_right m, by rw [integral_sub_right_eq_self g m, hg_eval]⟩

/-- Quantitative tail bound for `restrictedMech` on `repTypicalSet`: for `X ∈ repTypicalSet`
with `0 < L, R, r`, `1 / 2 < C`, and `0 < ε`, the deviation probability `|ω - leftMedian X| ≥ α`
is bounded in terms of the slope exponent `ε * L * n * α / (12 * C)` and flat-cap exponent
`ε * L * r * n / (8 * C)`. -/
theorem restrictedMech_prob_abs_sub_ge_le {L R r C ε α : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 1 / 2 < C) (hε : 0 < ε)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    (restrictedMech L R r C ε n X).real {ω : ℝ | α ≤ |ω - leftMedian X|} ≤
      (Real.exp (-(ε * L * (n : ℝ) / (12 * C)) * α) +
        (R + 4 * C * r) * (ε * L * (n : ℝ) / (12 * C)) *
          Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) /
        (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) := by
  have hC_pos : 0 < C := by linarith only [hC]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let a : ℝ := ε * L * (n : ℝ) / (12 * C)
  let slope : ℝ := L * (n : ℝ) / (3 * C)
  let cap : ℝ := L * r * (n : ℝ) / (2 * C)
  let m : ℝ := leftMedian X
  let Z : ℝ := restrictedNormConst L R r C ε n X
  let E : Set ℝ := {ω : ℝ | α ≤ |ω - m|}
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hZ_pos : 0 < Z := restrictedNormConst_pos hR hr hC_pos hε.le X
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const m))
  have hE_int : Integrable (E.indicator (restrictedScore L R r C ε n X)) volume :=
    (integrable_restrictedScore_mem L R r C ε n X).indicator hE_meas
  have hprob_eq : (restrictedMech L R r C ε n X).real E =
      Z⁻¹ * ∫ ω : ℝ, E.indicator (restrictedScore L R r C ε n X) ω := by
    rw [restrictedMech_real_eq hR hr hC_pos hε.le X hE_meas, integral_indicator hE_meas]
  let g₁ : ℝ → ℝ := (Set.Ici (m + α)).indicator fun ω ↦ Real.exp (-a * (ω - m))
  let g₂ : ℝ → ℝ := (Set.Iic (m - α)).indicator fun ω ↦ Real.exp (-a * (m - ω))
  let g₃ : ℝ → ℝ :=
    (mechDomain R C r).indicator fun _ ↦ Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))
  have hpw : ∀ ω : ℝ, E.indicator (restrictedScore L R r C ε n X) ω ≤ g₁ ω + g₂ ω + g₃ ω := by
    intro ω
    have hg₁_nn : 0 ≤ g₁ ω := Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
    have hg₂_nn : 0 ≤ g₂ ω := Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
    have hg₃_nn : 0 ≤ g₃ ω := Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
    by_cases hωE : ω ∈ E
    · by_cases hωD : ω ∈ mechDomain R C r
      · rw [Set.indicator_of_mem hωE, restrictedScore_def, Set.indicator_of_mem hωD,
          flattenedScore_def]
        by_cases hcap : slope * |m - ω| ≤ cap
        · rw [min_eq_left hcap, show -(ε / 4) * (slope * |m - ω|) = -a * |m - ω| by
            dsimp [a, slope]; ring]
          have hdist : α ≤ |ω - m| := hωE
          rcases le_total m ω with hmω | hωm
          · have hmem₁ : ω ∈ Set.Ici (m + α) := by
              rw [Set.mem_Ici]; linarith only [hdist, abs_of_nonneg (sub_nonneg.mpr hmω)]
            have hev : g₁ ω = Real.exp (-a * |m - ω|) := by
              dsimp [g₁]; rw [Set.indicator_of_mem hmem₁]; congr 1
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmω)]
            linarith only [hev, hg₂_nn, hg₃_nn]
          · have hmem₂ : ω ∈ Set.Iic (m - α) := by
              rw [Set.mem_Iic]; linarith only [hdist, abs_of_nonpos (sub_nonpos.mpr hωm)]
            have hev : g₂ ω = Real.exp (-a * |m - ω|) := by
              dsimp [g₂]; rw [Set.indicator_of_mem hmem₂]; congr 1
              rw [abs_of_nonneg (sub_nonneg.mpr hωm)]
            linarith only [hev, hg₁_nn, hg₃_nn]
        · rw [not_le] at hcap
          rw [min_eq_right hcap.le, show -(ε / 4) * cap = -(ε * L * r * (n : ℝ) / (8 * C)) by
            dsimp [cap]; ring]
          have hev : g₃ ω = Real.exp (-(ε * L * r * (n : ℝ) / (8 * C))) :=
            Set.indicator_of_mem hωD _
          linarith only [hev, hg₁_nn, hg₂_nn]
      · rw [Set.indicator_of_mem hωE, restrictedScore_def, Set.indicator_of_notMem hωD]
        linarith only [hg₁_nn, hg₂_nn, hg₃_nn]
    · rw [Set.indicator_of_notMem hωE]; linarith only [hg₁_nn, hg₂_nn, hg₃_nn]
  obtain ⟨hg₁_int, hg₁_eval⟩ := setIntegral_exp_tail_right (m := m) (α := α) ha_pos
  obtain ⟨hg₂_int, hg₂_eval⟩ := setIntegral_exp_tail_left (m := m) (α := α) ha_pos
  have hg₃_int : Integrable g₃ volume :=
    (integrable_indicator_iff (measurableSet_mechDomain R C r)).mpr
      (by rw [mechDomain_def]; exact continuousOn_const.integrableOn_Icc)
  have hg₃_eval : ∫ ω : ℝ, g₃ ω =
      (2 * R + 8 * C * r) * Real.exp (-(ε * L * r * (n : ℝ) / (8 * C))) := by
    rw [integral_indicator (measurableSet_mechDomain R C r), setIntegral_const, mechDomain_def,
      measureReal_def, Real.volume_Icc,
      show R + 4 * C * r - (-R - 4 * C * r) = 2 * R + 8 * C * r by ring,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hint_le : ∫ ω : ℝ, E.indicator (restrictedScore L R r C ε n X) ω ≤
      (2 / a) * Real.exp (-a * α) +
        (2 * R + 8 * C * r) * Real.exp (-(ε * L * r * (n : ℝ) / (8 * C))) := by
    have hg₁_int' : Integrable g₁ volume := hg₁_int
    have hg₂_int' : Integrable g₂ volume := hg₂_int
    have h12 : Integrable (fun ω ↦ g₁ ω + g₂ ω) volume :=
      (hg₁_int'.add hg₂_int').congr (ae_of_all _ fun ω ↦ Pi.add_apply g₁ g₂ ω)
    have h123 : Integrable (fun ω ↦ g₁ ω + g₂ ω + g₃ ω) volume :=
      (h12.add hg₃_int).congr (ae_of_all _ fun ω ↦ Pi.add_apply (fun ω ↦ g₁ ω + g₂ ω) g₃ ω)
    have hmono := integral_mono hE_int h123 hpw
    rw [integral_add h12 hg₃_int, integral_add hg₁_int' hg₂_int',
      hg₁_eval, hg₂_eval, hg₃_eval] at hmono
    linarith only [hmono, show Real.exp (-a * α) / a + Real.exp (-a * α) / a =
      (2 / a) * Real.exp (-a * α) by ring]
  have hZ_lo := restrictedNormConst_ge_of_typical hL hR hr hC hε hX
  change (2 / a) * (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) ≤ Z at hZ_lo
  have hden_pos : 0 < 1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C))) := by
    have : Real.exp (-(ε * L * r * (n : ℝ) / (8 * C))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    linarith only [this]
  have hlo_pos : 0 < (2 / a) * (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) :=
    mul_pos (div_pos two_pos ha_pos) hden_pos
  have hinv_le : Z⁻¹ ≤ ((2 / a) * (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))))⁻¹ :=
    (inv_le_inv₀ hZ_pos hlo_pos).mpr hZ_lo
  have hnum_nn : 0 ≤ ∫ ω : ℝ, E.indicator (restrictedScore L R r C ε n X) ω :=
    integral_nonneg fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ restrictedScore_nonneg L R r C ε n X _) _
  calc
    (restrictedMech L R r C ε n X).real E
        = Z⁻¹ * ∫ ω : ℝ, E.indicator (restrictedScore L R r C ε n X) ω := hprob_eq
    _ ≤ ((2 / a) * (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))))⁻¹ *
          ((2 / a) * Real.exp (-a * α) +
            (2 * R + 8 * C * r) * Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) :=
        mul_le_mul hinv_le hint_le hnum_nn (inv_nonneg.mpr hlo_pos.le)
    _ = (Real.exp (-a * α) +
          (R + 4 * C * r) * a * Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) /
          (1 - Real.exp (-(ε * L * r * (n : ℝ) / (8 * C)))) := by
        field_simp [ha_pos.ne', hden_pos.ne']; ring

private lemma real_log_twelve_le : Real.log 12 ≤ 4 * Real.log (2 : ℝ) := by
  have h : Real.log 12 ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  simpa [Real.log_pow] using h

private lemma log_two_div_beta_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.log 2 < Real.log (2 / β) :=
  Real.log_lt_log (by norm_num) ((lt_div_iff₀ hβ0).mpr (by linarith only [hβ1]))

private lemma log_two_div_le_two_mul_log_one_div {β : ℝ} (hβ0 : 0 < β) (hβ_le : β ≤ 1 / 2) :
    Real.log (2 / β) ≤ 2 * Real.log (1 / β) := by
  have h2_le : 2 ≤ 1 / β := (le_div_iff₀ hβ0).mpr (by linarith only [hβ_le])
  have hsq : 2 / β ≤ (1 / β) ^ 2 := by
    calc
      2 / β = 2 * (1 / β) := by ring
      _ ≤ (1 / β) * (1 / β) := mul_le_mul_of_nonneg_right h2_le (div_pos one_pos hβ0).le
      _ = (1 / β) ^ 2 := by ring
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq

/-- Concentration of `restrictedMech` around `leftMedian X` on `repTypicalSet`
(`lemma:accuracy-typical` / `lemma:accuracy-typical0`). Under the repaired cap
`L * r * n / (2 * C)`, `1 < C` requires `C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)`
in the sample-complexity threshold. -/
theorem accuracy_typical :
    ∃ K₁ > (0 : ℝ), ∀ {L R r C ε α β : ℝ} {n : ℕ} [NeZero n],
      0 < L → 0 < R → 0 < r → 1 < C → 0 < ε → 0 < α → α < r → 0 < β → β < 1 →
      K₁ * (C * Real.log (2 / β) / (ε * L * α) +
        C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) ≤ (n : ℝ) →
      ∀ X ∈ repTypicalSet L R r C n,
        (restrictedMech L R r C ε n X).real {ω : ℝ | α ≤ |ω - leftMedian X|} ≤ β := by
  refine ⟨80, by norm_num, ?_⟩
  intro L R r C ε α β n _ hL hR hr hC hε hα0 hαr hβ0 hβ1 hn X hX
  have hC_pos : 0 < C := by linarith only [hC]
  have hC_half : 1 / 2 < C := by linarith only [hC]
  have hlogβ_gt : Real.log 2 < Real.log (2 / β) := log_two_div_beta_pos hβ0 hβ1
  have hlogβ_pos : 0 < Real.log (2 / β) := (Real.log_pos (by norm_num)).trans hlogβ_gt
  have hlogR_pos : 0 < Real.log (R / α + 1) := Real.log_pos (by linarith [div_pos hR hα0])
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC
  let u : ℝ := ε * L * r * (n : ℝ) / (8 * C)
  have hu_ge : 10 * Real.log (2 / β) + 10 * (Real.log (R / α + 1) + Real.log C) ≤ u := by
    have hα_term : 10 * Real.log (2 / β) ≤
        10 * (ε * L * r / C) * (C * Real.log (2 / β) / (ε * L * α)) := by
      rw [show 10 * (ε * L * r / C) * (C * Real.log (2 / β) / (ε * L * α)) =
          10 * Real.log (2 / β) * (r / α) by field_simp [hε.ne', hL.ne', hC_pos.ne', hα0.ne']]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hα0).mpr hαr.le)
    have hr_term : 10 * (Real.log (R / α + 1) + Real.log C) =
        10 * (ε * L * r / C) * (C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) := by
      field_simp [hε.ne', hL.ne', hC_pos.ne', hr.ne']
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ε * L * r / (8 * C))
    have heq : (ε * L * r / (8 * C)) *
        (80 * (C * Real.log (2 / β) / (ε * L * α) +
          C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r))) =
        10 * (ε * L * r / C) * (C * Real.log (2 / β) / (ε * L * α)) +
          10 * (ε * L * r / C) *
            (C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) := by ring
    linarith only [hmul, heq, hα_term, hr_term, show (ε * L * r / (8 * C)) * (n : ℝ) = u by ring]
  have hden_ge : 1 / 2 ≤ 1 - Real.exp (-u) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hu2 : Real.log 2 ≤ u := by
      linarith only [hu_ge, hlogβ_gt, hlogR_pos, hlogC_pos, hlog2_pos]
    have h1 : Real.exp (-u) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hu2])
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), inv_eq_one_div]
    linarith only [h1, h2]
  have hterm1 : Real.exp (-(ε * L * (n : ℝ) / (12 * C)) * α) ≤ β / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ε * L * α / (12 * C))
    have h1 : (ε * L * α / (12 * C)) * (80 * (C * Real.log (2 / β) / (ε * L * α))) =
        80 * Real.log (2 / β) / 12 := by field_simp [hε.ne', hL.ne', hα0.ne', hC_pos.ne']
    have h2 : 0 ≤ (ε * L * α / (12 * C)) *
        (80 * (C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r))) := by positivity
    have h3 : (ε * L * α / (12 * C)) * (n : ℝ) = (ε * L * (n : ℝ) / (12 * C)) * α := by ring
    have hlog4 : Real.log (4 / β) ≤ 2 * Real.log (2 / β) := by
      rw [show (4 : ℝ) / β = 2 * (2 / β) by ring,
        Real.log_mul (by norm_num) (div_pos two_pos hβ0).ne']
      linarith only [hlogβ_gt]
    have hexp : Real.exp (-(ε * L * (n : ℝ) / (12 * C)) * α) ≤ Real.exp (-Real.log (4 / β)) :=
      Real.exp_le_exp.mpr (by linarith only [hmul, h1, h2, h3, hlog4, hlogβ_pos])
    have h2' : Real.exp (-Real.log (4 / β)) = β / 4 := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hβ0), inv_div]
    exact hexp.trans_eq h2'
  have hterm2 : (R + 4 * C * r) * (ε * L * (n : ℝ) / (12 * C)) * Real.exp (-u) ≤ β / 4 := by
    have hslope_eq : ε * L * (n : ℝ) / (12 * C) = (2 / 3) * (u / r) := by
      dsimp [u]; field_simp [hC_pos.ne', hr.ne']; ring
    have hwidth : R + 4 * C * r ≤ 4 * C * r * (R / α + 1) := by
      have hR_r : R ≤ R / α * r :=
        calc
          R = R / α * α := by field_simp [hα0.ne']
          _ ≤ R / α * r := mul_le_mul_of_nonneg_left hαr.le (div_pos hR hα0).le
      have hR_le : R / α * r ≤ 4 * C * r * (R / α) := by
        have hpos : 0 ≤ (R / α) * r := by positivity
        linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ 4 * C by linarith only [hC]) hpos]
      linarith only [hR_r, hR_le, show 4 * C * r * (R / α + 1) = 4 * C * r * (R / α) + 4 * C * r
        by ring]
    have hu_exp : u * Real.exp (-u) ≤ 2 * Real.exp (-(u / 2)) := by
      have hu2 : u ≤ 2 * Real.exp (u / 2) := by linarith only [Real.add_one_le_exp (u / 2)]
      have hmul := mul_le_mul_of_nonneg_right hu2 (Real.exp_pos (-(u / 2))).le
      have hcan : 2 * Real.exp (u / 2) * Real.exp (-(u / 2)) = 2 := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hexp_eq : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hmul, hcan]) (Real.exp_pos _).le
    have hpre : (R + 4 * C * r) * (ε * L * (n : ℝ) / (12 * C)) * Real.exp (-u) ≤
        6 * C * (R / α + 1) * Real.exp (-(u / 2)) := by
      rw [hslope_eq]
      have h1 : (R + 4 * C * r) * ((2 / 3) * (u / r)) * Real.exp (-u) ≤
          (4 * C * r * (R / α + 1)) * ((2 / 3) * (u / r)) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hwidth (by dsimp [u]; positivity)) (Real.exp_pos _).le
      have h2 : (4 * C * r * (R / α + 1)) * ((2 / 3) * (u / r)) * Real.exp (-u) =
          (8 / 3) * C * (R / α + 1) * (u * Real.exp (-u)) := by field_simp [hr.ne']; ring
      have h3 : (8 / 3) * C * (R / α + 1) * (u * Real.exp (-u)) ≤
          (8 / 3) * C * (R / α + 1) * (2 * Real.exp (-(u / 2))) :=
        mul_le_mul_of_nonneg_left hu_exp (by positivity)
      have h4 : 0 ≤ C * (R / α + 1) * Real.exp (-(u / 2)) := by positivity
      linarith only [h1, h2, h3, h4]
    have hlog_bd : Real.log (24 * C * (R / α + 1) / β) ≤ u / 2 := by
      rw [show 24 * C * (R / α + 1) / β = 12 * (2 / β) * (R / α + 1) * C by ring,
        Real.log_mul (by positivity) hC_pos.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (div_pos two_pos hβ0).ne']
      linarith only [hu_ge, real_log_twelve_le, hlogβ_gt, hlogR_pos, hlogC_pos]
    have hexp_half : Real.exp (-(u / 2)) ≤ β / (24 * C * (R / α + 1)) := by
      have h1 : Real.exp (-(u / 2)) ≤ Real.exp (-Real.log (24 * C * (R / α + 1) / β)) :=
        Real.exp_le_exp.mpr (by linarith only [hlog_bd])
      have h2 : Real.exp (-Real.log (24 * C * (R / α + 1) / β)) =
          β / (24 * C * (R / α + 1)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      exact h1.trans_eq h2
    have hmul := mul_le_mul_of_nonneg_left hexp_half (by positivity : 0 ≤ 6 * C * (R / α + 1))
    have heq : 6 * C * (R / α + 1) * (β / (24 * C * (R / α + 1))) = β / 4 := by
      have hne : R / α + 1 ≠ 0 := by positivity
      field_simp [hC_pos.ne', hne]; ring
    linarith only [hpre, hmul, heq]
  have hdiv : (Real.exp (-(ε * L * (n : ℝ) / (12 * C)) * α) +
      (R + 4 * C * r) * (ε * L * (n : ℝ) / (12 * C)) * Real.exp (-u)) /
      (1 - Real.exp (-u)) ≤ (β / 2) / (1 / 2) :=
    div_le_div₀ (by positivity) (by linarith only [hterm1, hterm2]) (by norm_num) hden_ge
  exact (restrictedMech_prob_abs_sub_ge_le (α := α) hL hR hr hC_half hε hX).trans
    (by dsimp [u] at hdiv; linarith only [hdiv])

/-- Specialization of `accuracy_typical` for `β ∈ (0, 1 / 2]` using `Real.log (1 / β)` in place
of `Real.log (2 / β)`. -/
theorem accuracy_typical_half :
    ∃ K₁ > (0 : ℝ), ∀ {L R r C ε α β : ℝ} {n : ℕ} [NeZero n],
      0 < L → 0 < R → 0 < r → 1 < C → 0 < ε → 0 < α → α < r → 0 < β → β ≤ 1 / 2 →
      K₁ * (C * Real.log (1 / β) / (ε * L * α) +
        C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) ≤ (n : ℝ) →
      ∀ X ∈ repTypicalSet L R r C n,
        (restrictedMech L R r C ε n X).real {ω : ℝ | α ≤ |ω - leftMedian X|} ≤ β := by
  obtain ⟨K₁, hK₁, hacc⟩ := accuracy_typical
  refine ⟨2 * K₁, by linarith only [hK₁], ?_⟩
  intro L R r C ε α β n _ hL hR hr hC hε hα0 hαr hβ0 hβ_le hn X hX
  have hlog2β := log_two_div_le_two_mul_log_one_div hβ0 hβ_le
  have hC_pos : 0 < C := by linarith only [hC]
  have h1 : C * Real.log (2 / β) / (ε * L * α) ≤ 2 * (C * Real.log (1 / β) / (ε * L * α)) := by
    have := mul_le_mul_of_nonneg_left hlog2β (by positivity : 0 ≤ C / (ε * L * α))
    linarith only [this,
      show C / (ε * L * α) * Real.log (2 / β) = C * Real.log (2 / β) / (ε * L * α) by ring,
      show C / (ε * L * α) * (2 * Real.log (1 / β)) =
        2 * (C * Real.log (1 / β) / (ε * L * α)) by ring]
  have hlogR_nn : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC.le
  have h2 : 0 ≤ C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r) := by positivity
  have hthresh : K₁ * (C * Real.log (2 / β) / (ε * L * α) +
      C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) ≤ (n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (by linarith only [h1, h2] :
      C * Real.log (2 / β) / (ε * L * α) + C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r) ≤
        2 * (C * Real.log (1 / β) / (ε * L * α) +
          C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r))) hK₁.le
    linarith only [hm, hn]
  exact hacc hL hR hr hC hε hα0 hαr hβ0 (by linarith only [hβ_le]) hthresh X hX

/-- Counterexample showing that under the repaired flattened-Laplace cap `L * r * n / (2 * C)`,
`accuracy_typical` cannot omit the `C` multiplier on `Real.log (R / α + 1) / (ε * L * r)` when
`C` is universally quantified. -/
theorem erratum_accuracy_typical_needs_C (K₁ : ℝ) (hK₁ : 0 < K₁) :
    ∃ (L R r C ε α β : ℝ) (n : ℕ) (_ : NeZero n) (X : Fin n → ℝ),
      0 < L ∧ 0 < R ∧ 0 < r ∧ L * r ≤ 1 / 2 ∧ 1 < C ∧ 0 < ε ∧ 0 < α ∧ α < r ∧
      0 < β ∧ β < 1 ∧
      K₁ * (C * Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)) ≤ (n : ℝ) ∧
      X ∈ repTypicalSet L R r C n ∧
      β < (restrictedMech L R r C ε n X).real {ω : ℝ | α ≤ |ω - leftMedian X|} := by
  let L : ℝ := 1 / 2; let r : ℝ := 1; let α : ℝ := 1 / 2; let β : ℝ := 1 / 2; let ε : ℝ := 1
  let C : ℝ := max 2 (100 * K₁)
  let R : ℝ := Real.exp (K₁ + 10)
  have hC : 1 < C := lt_of_lt_of_le (by norm_num) (le_max_left 2 (100 * K₁))
  have hCK : 100 * K₁ ≤ C := le_max_right 2 (100 * K₁)
  have hC_pos : 0 < C := by linarith only [hC]
  have hR_gt : 1 < R := Real.one_lt_exp_iff.mpr (by linarith only [hK₁])
  have hR_pos : 0 < R := by linarith only [hR_gt]
  let T : ℝ := K₁ * (C * Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r))
  have hT_pos : 0 < T := by
    have : 0 < Real.log (2 / β) := Real.log_pos (by dsimp [β]; norm_num)
    have : 0 < Real.log (R / α + 1) := Real.log_pos (by dsimp [α]; linarith only [hR_gt])
    dsimp [T, L, r, α, ε]; positivity
  let n : ℕ := Nat.ceil T
  have _ : NeZero n := ⟨(Nat.ceil_pos.mpr hT_pos).ne'⟩
  let X : Fin n → ℝ := 0
  have hX : X ∈ repTypicalSet L R r C n :=
    zero_mem_repTypicalSet (by norm_num : 0 < L) hR_pos (by norm_num : 0 < r) hC_pos n
  refine ⟨L, R, r, C, ε, α, β, n, inferInstance, X,
    by norm_num, hR_pos, by norm_num, by norm_num, hC, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, Nat.le_ceil T, hX, ?_⟩
  have h_med : leftMedian X = 0 := by
    change leftMedian (fun _ : Fin n ↦ (0 : ℝ)) = 0; exact leftMedian_const 0
  have hlogR_le : Real.log (2 * R + 1) ≤ K₁ + 12 := by
    have hlog := Real.log_le_log (by linarith only [hR_pos]) (by linarith only [hR_gt] :
      2 * R + 1 ≤ 3 * R)
    rw [Real.log_mul (by norm_num) hR_pos.ne', Real.log_exp] at hlog
    linarith only [hlog, Real.log_three_lt_d9]
  have hcap_bd : (L * r * (n : ℝ) / (2 * C)) * (ε / 4) ≤ (3 / 4 : ℝ) * K₁ + 2 := by
    have hn_lt : (n : ℝ) < 4 * Real.log 4 * K₁ * C + 2 * K₁ * Real.log (2 * R + 1) + 1 := by
      have hT_eq : T = 4 * Real.log 4 * K₁ * C + 2 * K₁ * Real.log (2 * R + 1) := by
        dsimp [T, L, r, α, β, ε]; norm_num; ring
      linarith only [Nat.ceil_lt_add_one hT_pos.le, hT_eq]
    have hlog4_lt : Real.log 4 < 2 := by rw [Real.log_four_eq]; linarith only [Real.log_two_lt_d9]
    have hKC : 0 < K₁ * C := mul_pos hK₁ hC_pos
    have h1 : 4 * Real.log 4 * K₁ * C < 8 * K₁ * C := by nlinarith only [hlog4_lt, hKC]
    have h2 : 2 * K₁ * Real.log (2 * R + 1) ≤ 2 * K₁ * (K₁ + 12) :=
      mul_le_mul_of_nonneg_left hlogR_le (by linarith only [hK₁])
    have h3 : 2 * K₁ * (K₁ + 12) ≤ (1 / 50 : ℝ) * C * (K₁ + 12) := by
      nlinarith only [hCK, hK₁]
    have heq : (L * r * (n : ℝ) / (2 * C)) * (ε / 4) = (n : ℝ) / (16 * C) := by
      dsimp [L, r, ε]; ring
    rw [heq, div_le_iff₀ (by positivity)]
    nlinarith only [hn_lt, h1, h2, h3, hC, hK₁]
  let Z : ℝ := restrictedNormConst L R r C ε n X
  have hZ_pos : 0 < Z := restrictedNormConst_pos hR_pos (by norm_num) hC_pos (by norm_num) X
  have hZ_gt : 2 < Z := by
    have hsub : Set.Icc (-R) R ⊆ mechDomain R C r := by
      rw [mechDomain_def]
      exact Set.Icc_subset_Icc (by dsimp [r]; nlinarith only [hC])
        (by dsimp [r]; nlinarith only [hC])
    have hmono1 := setIntegral_mono_on
      (continuousOn_const (c := Real.exp (-((3 / 4 : ℝ) * K₁ + 2)))).integrableOn_Icc
      ((integrableOn_restrictedScore L R r C ε n X).mono_set hsub) measurableSet_Icc
      fun ω hω ↦ by
        rw [restrictedScore_def, Set.indicator_of_mem (hsub hω), flattenedScore_def]
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonpos_left (min_le_right (L * (n : ℝ) / (3 * C) *
          |leftMedian X - ω|) (L * r * (n : ℝ) / (2 * C)))
          (by dsimp [ε]; norm_num : -(ε / 4) ≤ 0)
        linarith only [h1, hcap_bd]
    have hmono2 : ∫ ω in Set.Icc (-R) R, restrictedScore L R r C ε n X ω ≤ Z := by
      dsimp [Z]; rw [restrictedNormConst_def]
      exact setIntegral_mono_set (integrableOn_restrictedScore L R r C ε n X)
        (ae_of_all _ fun ω ↦ restrictedScore_nonneg L R r C ε n X ω) hsub.eventuallySubset
    have hconst : ∫ _ in Set.Icc (-R) R, Real.exp (-((3 / 4 : ℝ) * K₁ + 2)) =
        2 * R * Real.exp (-((3 / 4 : ℝ) * K₁ + 2)) := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc,
        show R - -R = 2 * R by ring, ENNReal.toReal_ofReal (by linarith only [hR_pos]), smul_eq_mul]
    have hprod : 2 * R * Real.exp (-((3 / 4 : ℝ) * K₁ + 2)) =
        2 * Real.exp ((1 / 4 : ℝ) * K₁ + 8) := by
      dsimp [R]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp_gt : 1 < Real.exp ((1 / 4 : ℝ) * K₁ + 8) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hK₁])
    linarith only [hmono1, hmono2, hconst, hprod, hexp_gt]
  let E_in : Set ℝ := {ω : ℝ | |ω - leftMedian X| < α}
  have hE_in_meas : MeasurableSet E_in :=
    measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub_const _)) measurable_const
  have hE_in_prob : (restrictedMech L R r C ε n X).real E_in < 1 / 2 := by
    have hE_in_eq : E_in = Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
      ext ω; simp [E_in, h_med, α, abs_lt]
    have hint_le : ∫ ω in E_in, restrictedScore L R r C ε n X ω ≤ 1 := by
      rw [hE_in_eq]
      have hle : ∫ ω in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), restrictedScore L R r C ε n X ω ≤
          ∫ _ in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ) :=
        setIntegral_mono_on (integrable_restrictedScore_mem L R r C ε n X).integrableOn
          ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          measurableSet_Ioo fun ω _ ↦ by
          rw [restrictedScore_def]
          by_cases hω : ω ∈ mechDomain R C r
          · rw [Set.indicator_of_mem hω, flattenedScore_def, Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [ε]; norm_num)
              (le_min (by dsimp [L]; positivity) (by dsimp [L, r]; positivity))
          · rw [Set.indicator_of_notMem hω]; norm_num
      have hvol : ∫ _ in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ) = 1 := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
          show (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 by ring, ENNReal.toReal_ofReal zero_le_one,
          smul_eq_mul, mul_one]
      linarith only [hle, hvol]
    rw [restrictedMech_real_eq hR_pos (by norm_num) hC_pos (by norm_num) X hE_in_meas]
    have h1 := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hZ_pos.le)
    have h2 : Z⁻¹ < (2 : ℝ)⁻¹ := (inv_lt_inv₀ hZ_pos two_pos).mpr hZ_gt
    linarith only [h1, h2]
  have _ : IsProbabilityMeasure (restrictedMech L R r C ε n X) :=
    isProbabilityMeasure_restrictedMech hR_pos (by norm_num) hC_pos (by norm_num) X
  have hcomp : E_inᶜ = {ω : ℝ | α ≤ |ω - leftMedian X|} := by ext ω; simp [E_in, not_lt]
  have hcompl_eq := probReal_compl_eq_one_sub (μ := restrictedMech L R r C ε n X) hE_in_meas
  rw [hcomp] at hcompl_eq
  dsimp [β]
  linarith only [hE_in_prob, hcompl_eq]

end AccuracyTypical

/-! ### General DP Extension and Constant-`C` Upper Bounds (`thm:upper_bound0` / `thm:upper_bound`)
-/

section UpperBoundExtension

private lemma upper_bound0_good_event_compl_le {L R r C α β : ℝ} {μ : Measure ℝ} {n : ℕ}
    [NeZero n] (hμ : IsAdmissibleDist L R r μ) (hL : 0 < L) (hC : 10 ≤ C)
    (hα0 : 0 < α) (hαr : α < r) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hn_stat : 2 * Real.log (16 / (β / 8) ^ 2) / (L ^ 2 * α ^ 2) ≤ (n : ℝ)) :
    let γ : ℝ := (β / 8) ^ 2
    let T₀ : ℕ := Nat.ceil (Real.log (16 / γ) / ((C - 1) ^ 2 / (2 * C)))
    (Measure.pi fun _ : Fin n ↦ μ).real
        (goodSpacingEvent L R r C n T₀ ∩
          {X : Fin n → ℝ | |leftMedian X - popMedian μ| < α / 2})ᶜ ≤
      γ / 2 := by
  intro γ T₀
  have _ : IsProbabilityMeasure μ := hμ.prob
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have _ : IsProbabilityMeasure P := inferInstance
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ < 1 := by dsimp [γ]; nlinarith only [hβ0, hβ1]
  have hC1_pos : 0 < C - 1 := by linarith only [hC]
  have hC_pos : 0 < C := by linarith only [hC]
  let lam : ℝ := (C - 1) ^ 2 / (2 * C)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlog16γ_pos : 0 < Real.log (16 / γ) :=
    Real.log_pos ((one_lt_div hγ0).mpr (by linarith only [hγ1]))
  have hT₀_pos : 1 ≤ T₀ := Nat.ceil_pos.mpr (div_pos hlog16γ_pos hlam_pos)
  let G₁ : Set (Fin n → ℝ) := goodSpacingEvent L R r C n T₀
  let G₂ : Set (Fin n → ℝ) := {X : Fin n → ℝ | |leftMedian X - popMedian μ| < α / 2}
  have hG₁c_le : P.real G₁ᶜ ≤ 2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) + γ / 4 := by
    have hsp := measureReal_compl_goodSpacingEvent_le (n := n) (T₀ := T₀) hμ (by linarith only [hC])
    have hlam_mul : Real.log (16 / γ) ≤ lam * (T₀ : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.log (16 / γ) / lam)) hlam_pos.le
      change lam * (Real.log (16 / γ) / lam) ≤ lam * (T₀ : ℝ) at h
      rwa [mul_div_cancel₀ _ hlam_pos.ne'] at h
    have hexp2 : Real.exp (-lam * ((max 1 T₀ : ℕ) : ℝ)) ≤ γ / 16 := by
      rw [max_eq_right hT₀_pos]
      have h1 : Real.exp (-lam * (T₀ : ℝ)) ≤ Real.exp (-Real.log (16 / γ)) :=
        Real.exp_le_exp.mpr (by linarith only [hlam_mul])
      have h2 : Real.exp (-Real.log (16 / γ)) = γ / 16 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      exact h1.trans_eq h2
    change P.real G₁ᶜ ≤ _ at hsp
    linarith only [hsp, hexp2]
  have hG₂c_le : P.real G₂ᶜ ≤ 2 * Real.exp (-((n : ℝ) * L ^ 2 * α ^ 2 / 2)) := by
    have hset : G₂ᶜ = {X : Fin n → ℝ | α / 2 ≤ |leftMedian X - popMedian μ|} := by
      ext X; simp [G₂]
    rw [hset, show -((n : ℝ) * L ^ 2 * α ^ 2 / 2) = -2 * (n : ℝ) * L ^ 2 * (α / 2) ^ 2 by ring]
    exact leftMedian_concentration (n := n) (t := α / 2) hμ
      (by linarith only [hα0]) (by linarith only [hα0, hαr])
  have hexp_α : 2 * Real.exp (-((n : ℝ) * L ^ 2 * α ^ 2 / 2)) ≤ γ / 8 := by
    have hmul : 2 * Real.log (16 / γ) ≤ (n : ℝ) * (L ^ 2 * α ^ 2) :=
      (div_le_iff₀ (by positivity)).mp hn_stat
    have h1 : Real.exp (-((n : ℝ) * L ^ 2 * α ^ 2 / 2)) ≤ Real.exp (-Real.log (16 / γ)) :=
      Real.exp_le_exp.mpr (by linarith only [hmul])
    have h2 : Real.exp (-Real.log (16 / γ)) = γ / 16 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith only [h1, h2]
  have hexp_r : 2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) ≤
      2 * Real.exp (-((n : ℝ) * L ^ 2 * α ^ 2 / 2)) := by
    gcongr
  exact ((Set.compl_inter G₁ G₂) ▸ measureReal_union_le G₁ᶜ G₂ᶜ).trans
    (by linarith only [hG₁c_le, hG₂c_le, hexp_α, hexp_r])

private lemma upper_bound0_good_event_err_le {L R r C ε α β : ℝ} {μ : Measure ℝ} {n : ℕ}
    [NeZero n] {A : (Fin n → ℝ) → Measure ℝ}
    (hA_DP : IsPureDPAlg A ε)
    (hA_acc : ∀ X' ∈ repTypicalSet L R r C n,
      (A X').real {ω : ℝ | α / 2 ≤ |ω - leftMedian X'|} ≤ (β / 8) ^ 2)
    (hL : 0 < L) (hC : 10 ≤ C) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {X : Fin n → ℝ}
    (hX1 : X ∈ goodSpacingEvent L R r C n
      (Nat.ceil (Real.log (16 / (β / 8) ^ 2) / ((C - 1) ^ 2 / (2 * C)))))
    (hX2 : |leftMedian X - popMedian μ| < α / 2) :
    (A X).real {ω : ℝ | α ≤ |ω - popMedian μ|} ≤ β / 2 := by
  have hA_rand := ((isPureDPAlg_iff A ε).mp hA_DP).1
  have hA_priv := ((isPureDPAlg_iff A ε).mp hA_DP).2
  have hA_prob := ((isRandomizedAlg_iff A).mp hA_rand).1
  let γ : ℝ := (β / 8) ^ 2
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ < 1 := by dsimp [γ]; nlinarith only [hβ0, hβ1]
  have hC1_pos : 0 < C - 1 := by linarith only [hC]
  have hC_pos : 0 < C := by linarith only [hC]
  let lam : ℝ := (C - 1) ^ 2 / (2 * C)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlog16γ_pos : 0 < Real.log (16 / γ) :=
    Real.log_pos ((one_lt_div hγ0).mpr (by linarith only [hγ1]))
  let T₀ : ℕ := Nat.ceil (Real.log (16 / γ) / lam)
  have hT₀_pos : 1 ≤ T₀ := Nat.ceil_pos.mpr (div_pos hlog16γ_pos hlam_pos)
  obtain ⟨X', hX'mem, hdist, hmed_eq⟩ := exists_repTypicalSet_of_goodSpacingEvent hL hC_pos hX1
  let E : Set ℝ := {ω : ℝ | α ≤ |ω - popMedian μ|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have hE_sub : E ⊆ {ω : ℝ | α / 2 ≤ |ω - leftMedian X'|} := fun ω hω ↦ by
    have htri : |ω - popMedian μ| ≤ |ω - leftMedian X| + |leftMedian X - popMedian μ| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (ω - leftMedian X)
        (leftMedian X - popMedian μ)
    change α / 2 ≤ |ω - leftMedian X'|
    rw [hmed_eq]
    linarith only [show α ≤ |ω - popMedian μ| from hω, hX2, htri]
  have _ : IsProbabilityMeasure (A X') := hA_prob X'
  have hA_X'_le : (A X').real E ≤ γ := (measureReal_mono hE_sub).trans (hA_acc X' hX'mem)
  have _ : IsProbabilityMeasure (A X) := hA_prob X
  have hdp_le : (A X).real E ≤ Real.exp ((hammingDist X X' : ℝ) * ε) * (A X').real E := by
    have h1 :=
      ((hA_priv.isApproxIndistinguishable_hammingDist_zero X X').approxIndistinguishableReal
        hE_meas).le_exp_mul_add_left
    rwa [add_zero] at h1
  have hdist_exp : (hammingDist X X' : ℝ) * ε ≤ (1 / 2) * Real.log (16 / γ) := by
    have hT₀_sub : ((T₀ - 1 : ℕ) : ℝ) ≤ Real.log (16 / γ) / lam := by
      rw [Nat.cast_sub hT₀_pos, Nat.cast_one]
      linarith only [Nat.ceil_lt_add_one (div_pos hlog16γ_pos hlam_pos).le]
    have hC_half_le : 4 * C / (C - 1) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hC])) two_pos]; nlinarith only [hC]
    have h2div : 2 * (Real.log (16 / γ) / lam) = (4 * C / (C - 1) ^ 2) * Real.log (16 / γ) := by
      dsimp [lam]; field_simp [(by linarith only [hC] : C - 1 ≠ 0), hC_pos.ne']; ring
    have hdistR : (hammingDist X X' : ℝ) ≤ 2 * ((T₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hdist
    have hdist_bd : (hammingDist X X' : ℝ) ≤ (1 / 2) * Real.log (16 / γ) := by
      have h4 := mul_le_mul_of_nonneg_right hC_half_le hlog16γ_pos.le
      linarith only [hdistR, hT₀_sub, h2div, h4]
    exact (mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg _)).trans
      ((mul_one _).le.trans hdist_bd)
  have hexp_sq : Real.exp ((hammingDist X X' : ℝ) * ε) ≤ 4 / Real.sqrt γ := by
    have h1 : Real.exp ((hammingDist X X' : ℝ) * ε) ≤
        Real.exp ((1 / 2) * Real.log (16 / γ)) := Real.exp_le_exp.mpr hdist_exp
    have h2 : Real.exp ((1 / 2) * Real.log (16 / γ)) = Real.sqrt (16 / γ) := by
      rw [mul_comm, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    have h3 : Real.sqrt (16 / γ) = 4 / Real.sqrt γ := by
      rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith only [h1, h2, h3]
  have hsqrt_γ : Real.sqrt γ = β / 8 := by dsimp [γ]; exact Real.sqrt_sq (by linarith only [hβ0])
  calc
    (A X).real E ≤ Real.exp ((hammingDist X X' : ℝ) * ε) * (A X').real E := hdp_le
    _ ≤ (4 / Real.sqrt γ) * γ := mul_le_mul hexp_sq hA_X'_le measureReal_nonneg (by positivity)
    _ = 4 * Real.sqrt γ := by
      have hne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
      field_simp [hne]; rw [Real.sq_sqrt hγ0.le]
    _ = β / 2 := by rw [hsqrt_γ]; ring

/-- Risk upper bound for any pure `ε`-differentially private mechanism `A` agreeing with
`restrictedMech L R r C ε n` on `repTypicalSet L R r C n` (`thm:upper_bound0`). -/
theorem upper_bound0_of_extension :
    ∃ K₂ > (0 : ℝ), ∀ {L R r C ε α β : ℝ} {n : ℕ} [NeZero n]
      {A : (Fin n → ℝ) → Measure ℝ},
      IsPureDPAlg A ε →
      (∀ X' ∈ repTypicalSet L R r C n, A X' = restrictedMech L R r C ε n X') →
      0 < L → 0 < R → 0 < r → 10 ≤ C → 0 < ε → ε ≤ 1 → 0 < α → α < r →
      0 < β → β < 1 →
      K₂ * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
        C * Real.log (2 / β) / (ε * L * α) +
        C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) ≤ (n : ℝ) →
      ∀ μ : Measure ℝ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β := by
  obtain ⟨K₁, hK₁, hacc⟩ := accuracy_typical
  refine ⟨max 20 (14 * K₁), lt_of_lt_of_le (by norm_num) (le_max_left 20 (14 * K₁)), ?_⟩
  intro L R r C ε α β n _ A hA_DP hA_ext hL hR hr hC hε0 hε1 hα0 hαr hβ0 hβ1 hn μ hμ
  have hA_rand := ((isPureDPAlg_iff A ε).mp hA_DP).1
  have hA_prob := ((isRandomizedAlg_iff A).mp hA_rand).1
  have hA_meas := ((isRandomizedAlg_iff A).mp hA_rand).2
  have _ : IsProbabilityMeasure μ := hμ.prob
  have hC1 : 1 < C := by linarith only [hC]
  have hC_pos : 0 < C := by linarith only [hC]
  have hlogβ_pos : 0 < Real.log (2 / β) :=
    (Real.log_pos (by norm_num)).trans (log_two_div_beta_pos hβ0 hβ1)
  have hlogR_nn : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC1
  let γ : ℝ := (β / 8) ^ 2
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ < 1 := by dsimp [γ]; nlinarith only [hβ0, hβ1]
  let T₀ : ℕ := Nat.ceil (Real.log (16 / γ) / ((C - 1) ^ 2 / (2 * C)))
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have _ : IsProbabilityMeasure P := inferInstance
  let G₁ : Set (Fin n → ℝ) := goodSpacingEvent L R r C n T₀
  let G₂ : Set (Fin n → ℝ) := {X : Fin n → ℝ | |leftMedian X - popMedian μ| < α / 2}
  let G : Set (Fin n → ℝ) := G₁ ∩ G₂
  have hG_meas : MeasurableSet G := (measurableSet_goodSpacingEvent L R r C n T₀).inter
    (measurableSet_lt (continuous_abs.measurable.comp (measurable_leftMedian.sub measurable_const))
      measurable_const)
  have hlog16γ_bd : Real.log (16 / γ) ≤ 10 * Real.log (2 / β) := by
    have h2β : 2 ≤ 2 / β := (le_div_iff₀ hβ0).mpr (by linarith only [hβ1])
    have h256 : (256 : ℝ) ≤ (2 / β) ^ 8 := by
      have h := pow_le_pow_left₀ (by norm_num) h2β 8; norm_num at h; exact h
    have hle : 16 / γ ≤ (2 / β) ^ 10 := by
      rw [show 16 / γ = 256 * (2 / β) ^ 2 by dsimp [γ]; ring,
        show (2 / β) ^ 10 = (2 / β) ^ 8 * (2 / β) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h256 (by positivity)
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
  have hlog2γ_bd : Real.log (2 / γ) ≤ 7 * Real.log (2 / β) := by
    have h2β : 2 ≤ 2 / β := (le_div_iff₀ hβ0).mpr (by linarith only [hβ1])
    have h32 : (32 : ℝ) ≤ (2 / β) ^ 5 := by
      have h := pow_le_pow_left₀ (by norm_num) h2β 5; norm_num at h; exact h
    have hle : 2 / γ ≤ (2 / β) ^ 7 := by
      rw [show 2 / γ = 32 * (2 / β) ^ 2 by dsimp [γ]; ring,
        show (2 / β) ^ 7 = (2 / β) ^ 5 * (2 / β) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h32 (by positivity)
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
  have hlogR2_bd : Real.log (R / (α / 2) + 1) ≤ 2 * Real.log (R / α + 1) := by
    have hle : R / (α / 2) + 1 ≤ (R / α + 1) ^ 2 := by
      rw [show R / (α / 2) + 1 = 2 * (R / α) + 1 by ring]
      nlinarith only [sq_nonneg (R / α)]
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
  have hn_stat : 2 * Real.log (16 / γ) / (L ^ 2 * α ^ 2) ≤ (n : ℝ) := by
    have hp1 : 0 ≤ C * Real.log (2 / β) / (ε * L * α) := by positivity
    have hp2 : 0 ≤ C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r) := by positivity
    have hp3 : 0 ≤ Real.log (2 / β) / (L ^ 2 * α ^ 2) := by positivity
    have hm := mul_le_mul (le_max_left 20 (14 * K₁))
      (by linarith only [hp1, hp2] : Real.log (2 / β) / (L ^ 2 * α ^ 2) ≤
        Real.log (2 / β) / (L ^ 2 * α ^ 2) + C * Real.log (2 / β) / (ε * L * α) +
          C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r))
      hp3 (by positivity)
    have h16 : 2 * Real.log (16 / γ) / (L ^ 2 * α ^ 2) ≤ 20 * Real.log (2 / β) / (L ^ 2 * α ^ 2) :=
      div_le_div_of_nonneg_right (by linarith only [hlog16γ_bd]) (by positivity)
    linarith only [h16, hm, hn, show 20 * (Real.log (2 / β) / (L ^ 2 * α ^ 2)) =
      20 * Real.log (2 / β) / (L ^ 2 * α ^ 2) by ring]
  have hn_acc : K₁ * (C * Real.log (2 / γ) / (ε * L * (α / 2)) +
      C * (Real.log (R / (α / 2) + 1) + Real.log C) / (ε * L * r)) ≤ (n : ℝ) := by
    have h14 : 14 * K₁ * (Real.log (2 / β) / (L ^ 2 * α ^ 2) + C * Real.log (2 / β) / (ε * L * α) +
        C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right 20 (14 * K₁)) (by positivity)).trans hn
    have hc1 : C * Real.log (2 / γ) / (ε * L * (α / 2)) ≤
        14 * (C * Real.log (2 / β) / (ε * L * α)) := by
      rw [show C * Real.log (2 / γ) / (ε * L * (α / 2)) =
        2 * C * Real.log (2 / γ) / (ε * L * α) by ring]
      have hnum : 2 * C * Real.log (2 / γ) ≤ 14 * (C * Real.log (2 / β)) := by
        nlinarith only [hlog2γ_bd, hC_pos]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
    have hc2 : C * (Real.log (R / (α / 2) + 1) + Real.log C) / (ε * L * r) ≤
        14 * (C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) := by
      have hnum : C * (Real.log (R / (α / 2) + 1) + Real.log C) ≤
          14 * (C * (Real.log (R / α + 1) + Real.log C)) := by
        nlinarith only [hlogR2_bd, hlogR_nn, hlogC_pos, hC_pos]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
    have hstat_nn : 0 ≤ 14 * K₁ * (Real.log (2 / β) / (L ^ 2 * α ^ 2)) := by positivity
    calc
      K₁ * (C * Real.log (2 / γ) / (ε * L * (α / 2)) +
          C * (Real.log (R / (α / 2) + 1) + Real.log C) / (ε * L * r))
        ≤ K₁ * (14 * (C * Real.log (2 / β) / (ε * L * α)) +
            14 * (C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r))) :=
          mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) hK₁.le
      _ ≤ 14 * K₁ * (Real.log (2 / β) / (L ^ 2 * α ^ 2) + C * Real.log (2 / β) / (ε * L * α) +
            C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) := by
          have heq : K₁ * (14 * (C * Real.log (2 / β) / (ε * L * α)) +
                14 * (C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r))) +
              14 * K₁ * (Real.log (2 / β) / (L ^ 2 * α ^ 2)) =
              14 * K₁ * (Real.log (2 / β) / (L ^ 2 * α ^ 2) + C * Real.log (2 / β) / (ε * L * α) +
                C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) := by ring
          linarith only [hstat_nn, heq]
      _ ≤ (n : ℝ) := h14
  have hP_Gc : P.real Gᶜ ≤ γ / 2 :=
    upper_bound0_good_event_compl_le hμ hL hC hα0 hαr hβ0 hβ1 hn_stat
  have hA_acc : ∀ X' ∈ repTypicalSet L R r C n,
      (A X').real {ω : ℝ | α / 2 ≤ |ω - leftMedian X'|} ≤ γ := fun X' hX' ↦ by
    rw [hA_ext X' hX']
    exact hacc hL hR hr hC1 hε0 (by linarith only [hα0]) (by linarith only [hα0, hαr])
      hγ0 hγ1 hn_acc X' hX'
  have hG_err : ∀ X ∈ G, (A X).real {ω : ℝ | α ≤ |ω - popMedian μ|} ≤ β / 2 := fun X hX ↦
    upper_bound0_good_event_err_le hA_DP hA_acc hL hC hε1 hβ0 hβ1 hX.1 hX.2
  let E : Set ℝ := {ω : ℝ | α ≤ |ω - popMedian μ|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  rw [estRisk_eq_integral hA_rand α]
  have hf_meas : Measurable fun X : Fin n → ℝ ↦ (A X).real E :=
    ((Measure.measurable_coe hE_meas).comp hA_meas).ennreal_toReal
  have hf_int : Integrable (fun X : Fin n → ℝ ↦ (A X).real E) P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all P fun X ↦ ?_)
    have _ : IsProbabilityMeasure (A X) := hA_prob X
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hg_int : Integrable (fun X : Fin n → ℝ ↦ β / 2 + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) X) P :=
    ((integrable_const (β / 2)).add ((integrable_indicator_iff hG_meas.compl).mpr
      (integrableOn_const (hs := measure_ne_top P Gᶜ)))).congr
      (ae_of_all P fun X ↦ Pi.add_apply (fun _ ↦ β / 2) (Gᶜ.indicator fun _ ↦ (1 : ℝ)) X)
  have hpw : ∀ X : Fin n → ℝ,
      (A X).real E ≤ β / 2 + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) X := fun X ↦ by
    by_cases hX : X ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hX), add_zero]; exact hG_err X hX
    · have _ : IsProbabilityMeasure (A X) := hA_prob X
      rw [Set.indicator_of_mem (Set.mem_compl hX)]
      linarith only [hβ0, measureReal_le_one (μ := A X) (s := E)]
  have hg_eval :
      ∫ X : Fin n → ℝ, (β / 2 + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) X) ∂P = β / 2 + P.real Gᶜ := by
    rw [integral_add (integrable_const (β / 2)) ((integrable_indicator_iff hG_meas.compl).mpr
        (integrableOn_const (hs := measure_ne_top P Gᶜ))),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_indicator hG_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
  change ∫ X : Fin n → ℝ, (A X).real E ∂P ≤ β
  linarith only [integral_mono hf_int hg_int hpw, hg_eval, hP_Gc,
    show γ ≤ β / 8 by dsimp [γ]; nlinarith only [hβ0, hβ1], hβ0]

/-- General-`C` risk upper bound for `explicitExtendedMech` (`thm:upper_bound0`). -/
theorem thm_upper_bound0 :
    ∃ K₂ > (0 : ℝ), ∀ {L R r C ε α β : ℝ} {n : ℕ} [NeZero n],
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 → 10 ≤ C → 0 < ε → ε ≤ 1 →
      0 < α → α < r → 0 < β → β < 1 →
      K₂ * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
        C * Real.log (2 / β) / (ε * L * α) +
        C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) ≤ (n : ℝ) →
      ∀ μ : Measure ℝ, IsAdmissibleDist L R r μ →
        estRisk μ (explicitExtendedMech L R r C ε n) α ≤ β := by
  obtain ⟨K₂, hK₂, hub⟩ := upper_bound0_of_extension
  refine ⟨K₂, hK₂, ?_⟩
  intro L R r C ε α β n _ hL hR hr hLr hC hε0 hε1 hα0 hαr hβ0 hβ1 hn μ hμ
  have hC_half : 1 / 2 < C := by linarith only [hC]
  exact hub (isPureDPAlg_explicitExtendedMech hL hR hr hLr hC_half hε0.le)
    (fun X' hX' ↦ explicitExtendedMech_eq_restrictedMech hL hr hLr hC_half hε0.le hX')
    hL hR hr hC hε0 hε1 hα0 hαr hβ0 hβ1 hn μ hμ

/-- Constant-`C = 12` risk upper bound for `explicitExtendedMech` (`thm:upper_bound`) across all
`β ∈ (0, 1)`. -/
theorem thm_upper_bound :
    ∃ K > (0 : ℝ), ∀ {L R r ε α β : ℝ} {n : ℕ} [NeZero n],
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 → 0 < ε → ε ≤ 1 →
      0 < α → α < r → 0 < β → β < 1 →
      K * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
        Real.log (2 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)) ≤ (n : ℝ) →
      ∀ μ : Measure ℝ, IsAdmissibleDist L R r μ →
        estRisk μ (explicitExtendedMech L R r 12 ε n) α ≤ β := by
  obtain ⟨K₂, hK₂, hub0⟩ := thm_upper_bound0
  refine ⟨60 * K₂, by positivity, ?_⟩
  intro L R r ε α β n _ hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1 hn μ hμ
  have hlogβ_gt : Real.log 2 < Real.log (2 / β) := log_two_div_beta_pos hβ0 hβ1
  have hlogβ_nn : 0 ≤ Real.log (2 / β) := by
    linarith only [hlogβ_gt, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h12_log12 : 12 * Real.log 12 / (ε * L * r) ≤ 48 * Real.log (2 / β) / (ε * L * α) := by
    have hnum : 12 * Real.log 12 ≤ 48 * Real.log (2 / β) := by
      linarith only [real_log_twelve_le, hlogβ_gt]
    have h1 : 12 * Real.log 12 / (ε * L * r) ≤ 48 * Real.log (2 / β) / (ε * L * r) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : 48 * Real.log (2 / β) / (ε * L * r) ≤ 48 * Real.log (2 / β) / (ε * L * α) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hαr.le (by positivity))
    exact h1.trans h2
  have hp1 : 0 ≤ Real.log (2 / β) / (L ^ 2 * α ^ 2) := by positivity
  have hp_priv : 0 ≤ Real.log (2 / β) / (ε * L * α) := by positivity
  have hlogR_nn : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have hp2 : 0 ≤ Real.log (R / α + 1) / (ε * L * r) := by positivity
  have h1 : Real.log (2 / β) / (L ^ 2 * α ^ 2) + 12 * Real.log (2 / β) / (ε * L * α) +
      12 * (Real.log (R / α + 1) + Real.log 12) / (ε * L * r) ≤
      60 * (Real.log (2 / β) / (L ^ 2 * α ^ 2) + Real.log (2 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)) := by
    have heq1 : 12 * Real.log (2 / β) / (ε * L * α) =
        12 * (Real.log (2 / β) / (ε * L * α)) := by ring
    have heq2 : 48 * Real.log (2 / β) / (ε * L * α) =
        48 * (Real.log (2 / β) / (ε * L * α)) := by ring
    have heq3 : 12 * (Real.log (R / α + 1) + Real.log 12) / (ε * L * r) =
        12 * (Real.log (R / α + 1) / (ε * L * r)) + 12 * Real.log 12 / (ε * L * r) := by ring
    have hdist : 60 * (Real.log (2 / β) / (L ^ 2 * α ^ 2) + Real.log (2 / β) / (ε * L * α) +
          Real.log (R / α + 1) / (ε * L * r)) =
        60 * (Real.log (2 / β) / (L ^ 2 * α ^ 2)) + 60 * (Real.log (2 / β) / (ε * L * α)) +
          60 * (Real.log (R / α + 1) / (ε * L * r)) := by ring
    linarith only [hp1, hp_priv, hp2, h12_log12, heq1, heq2, heq3, hdist]
  have hbd := ((mul_le_mul_of_nonneg_left h1 hK₂.le).trans_eq (by ring)).trans hn
  exact hub0 hL hR hr hLr (by norm_num) hε0 hε1 hα0 hαr hβ0 hβ1 hbd μ hμ

/-- Constant-`C = 12` risk upper bound for `explicitExtendedMech` specialized to `β ∈ (0, 1 / 2]`
with `Real.log (1 / β)`. -/
theorem thm_upper_bound_half :
    ∃ K > (0 : ℝ), ∀ {L R r ε α β : ℝ} {n : ℕ} [NeZero n],
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 → 0 < ε → ε ≤ 1 →
      0 < α → α < r → 0 < β → β ≤ 1 / 2 →
      K * (Real.log (1 / β) / (L ^ 2 * α ^ 2) +
        Real.log (1 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)) ≤ (n : ℝ) →
      ∀ μ : Measure ℝ, IsAdmissibleDist L R r μ →
        estRisk μ (explicitExtendedMech L R r 12 ε n) α ≤ β := by
  obtain ⟨K, hK, hub⟩ := thm_upper_bound
  refine ⟨2 * K, by linarith only [hK], ?_⟩
  intro L R r ε α β n _ hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ_le hn μ hμ
  have hlog2β := log_two_div_le_two_mul_log_one_div hβ0 hβ_le
  have h1 : Real.log (2 / β) / (L ^ 2 * α ^ 2) ≤ 2 * (Real.log (1 / β) / (L ^ 2 * α ^ 2)) :=
    (div_le_div_of_nonneg_right hlog2β (by positivity)).trans_eq (by ring)
  have h2 : Real.log (2 / β) / (ε * L * α) ≤ 2 * (Real.log (1 / β) / (ε * L * α)) :=
    (div_le_div_of_nonneg_right hlog2β (by positivity)).trans_eq (by ring)
  have hlogR_nn : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have h3 : 0 ≤ Real.log (R / α + 1) / (ε * L * r) := by positivity
  have hsum : Real.log (2 / β) / (L ^ 2 * α ^ 2) + Real.log (2 / β) / (ε * L * α) +
      Real.log (R / α + 1) / (ε * L * r) ≤
      2 * (Real.log (1 / β) / (L ^ 2 * α ^ 2) + Real.log (1 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)) := by
    linarith only [h1, h2, h3]
  have hbd : K * (Real.log (2 / β) / (L ^ 2 * α ^ 2) + Real.log (2 / β) / (ε * L * α) +
      Real.log (R / α + 1) / (ε * L * r)) ≤ (n : ℝ) :=
    ((mul_le_mul_of_nonneg_left hsum hK.le).trans_eq (by ring)).trans hn
  exact hub hL hR hr hLr hε0 hε1 hα0 hαr hβ0 (by linarith only [hβ_le]) hbd μ hμ

end UpperBoundExtension

/-! ### Minimax Risk and Sample Complexity Upper Bounds -/

section MinimaxAndSampleComplexity

private lemma one_lt_stat_div {L r α t : ℝ} (hL : 0 < L) (hLr : L * r ≤ 1 / 2)
    (hα0 : 0 < α) (hαr : α < r) (ht : 1 / 2 < t) : 1 < t / (L ^ 2 * α ^ 2) := by
  have hLα : L * α < 1 / 2 := (mul_lt_mul_of_pos_left hαr hL).trans_le hLr
  have hLα0 : 0 < L * α := mul_pos hL hα0
  have hsq : L ^ 2 * α ^ 2 < 1 / 4 := by
    have : (L * α) ^ 2 < (1 / 2) ^ 2 := by nlinarith only [hLα, hLα0]
    linarith only [this, show (L * α) ^ 2 = L ^ 2 * α ^ 2 by ring]
  rw [one_lt_div (by positivity)]
  linarith only [ht, hsq]

private lemma sampleComplexity_le_of_threshold {L R r ε α β K B : ℝ} (hK : 0 < K) (hB : 1 < B)
    (hstep : ∀ n : ℕ, K * B ≤ (n : ℝ) → minimaxRisk n ε L R r α ≤ β) :
    {n : ℕ | minimaxRisk n ε L R r α ≤ β}.Nonempty ∧
      (sampleComplexity α β R L r ε : ℝ) ≤ (K + 1) * B := by
  let N : ℕ := Nat.ceil (K * B)
  have hN_mem : N ∈ {n : ℕ | minimaxRisk n ε L R r α ≤ β} := hstep N (Nat.le_ceil _)
  refine ⟨⟨N, hN_mem⟩, ?_⟩
  have hsc : (sampleComplexity α β R L r ε : ℝ) ≤ (N : ℝ) := by
    rw [sampleComplexity_def]; exact_mod_cast Nat.sInf_le hN_mem
  have hN_lt : (N : ℝ) < K * B + 1 := Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hsc, hN_lt, hB]

/-- Minimax risk upper bound across all `β ∈ (0, 1)`. -/
theorem minimaxRisk_upper_bound :
    ∃ K > (0 : ℝ), ∀ {L R r ε α β : ℝ} {n : ℕ},
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 → 0 < ε → ε ≤ 1 →
      0 < α → α < r → 0 < β → β < 1 →
      K * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
        Real.log (2 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)) ≤ (n : ℝ) →
      minimaxRisk n ε L R r α ≤ β := by
  obtain ⟨K, hK, hub⟩ := thm_upper_bound
  refine ⟨K, hK, ?_⟩
  intro L R r ε α β n hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1 hn
  have hlogβ : 0 < Real.log (2 / β) := Real.log_pos ((one_lt_div hβ0).mpr (by linarith only [hβ1]))
  have hlogR : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have hpos : 0 < K * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
      Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)) := by positivity
  have _ : NeZero n := ⟨(Nat.cast_pos.mp (lt_of_lt_of_le hpos hn)).ne'⟩
  exact minimaxRisk_le_of_exists hL hR hr hLr
    ⟨explicitExtendedMech L R r 12 ε n,
      isPureDPAlg_explicitExtendedMech hL hR hr hLr (by norm_num) hε0.le,
      hub hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1 hn⟩

/-- Minimax risk upper bound for `β ∈ (0, 1 / 2]` using `Real.log (1 / β)`. -/
theorem minimaxRisk_upper_bound_half :
    ∃ K > (0 : ℝ), ∀ {L R r ε α β : ℝ} {n : ℕ},
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 → 0 < ε → ε ≤ 1 →
      0 < α → α < r → 0 < β → β ≤ 1 / 2 →
      K * (Real.log (1 / β) / (L ^ 2 * α ^ 2) +
        Real.log (1 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)) ≤ (n : ℝ) →
      minimaxRisk n ε L R r α ≤ β := by
  obtain ⟨K, hK, hub⟩ := thm_upper_bound_half
  refine ⟨K, hK, ?_⟩
  intro L R r ε α β n hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ_le hn
  have hlogβ : 0 < Real.log (1 / β) :=
    Real.log_pos ((one_lt_div hβ0).mpr (by linarith only [hβ_le]))
  have hlogR : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have hpos : 0 < K * (Real.log (1 / β) / (L ^ 2 * α ^ 2) +
      Real.log (1 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)) := by positivity
  have _ : NeZero n := ⟨(Nat.cast_pos.mp (lt_of_lt_of_le hpos hn)).ne'⟩
  exact minimaxRisk_le_of_exists hL hR hr hLr
    ⟨explicitExtendedMech L R r 12 ε n,
      isPureDPAlg_explicitExtendedMech hL hR hr hLr (by norm_num) hε0.le,
      hub hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ_le hn⟩

/-- Minimax sample-complexity upper bound and witness nonemptiness across all `β ∈ (0, 1)`. -/
theorem sampleComplexity_upper_bound :
    ∃ K > (0 : ℝ), ∀ {L R r ε α β : ℝ},
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 → 0 < ε → ε ≤ 1 →
      0 < α → α < r → 0 < β → β < 1 →
      {n : ℕ | minimaxRisk n ε L R r α ≤ β}.Nonempty ∧
      (sampleComplexity α β R L r ε : ℝ) ≤
        K * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
          Real.log (2 / β) / (ε * L * α) +
          Real.log (R / α + 1) / (ε * L * r)) := by
  obtain ⟨K, hK, hmini⟩ := minimaxRisk_upper_bound
  refine ⟨K + 1, by linarith only [hK], ?_⟩
  intro L R r ε α β hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1
  have hlogβ : 1 / 2 < Real.log (2 / β) := by
    linarith only [Real.log_two_gt_d9, log_two_div_beta_pos hβ0 hβ1]
  have hlogR : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have hp1 : 0 ≤ Real.log (2 / β) / (ε * L * α) := by positivity
  have hp2 : 0 ≤ Real.log (R / α + 1) / (ε * L * r) := by positivity
  have h1 := one_lt_stat_div hL hLr hα0 hαr hlogβ
  exact sampleComplexity_le_of_threshold hK (by linarith only [h1, hp1, hp2])
    fun n hn ↦ hmini hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1 hn

/-- Minimax sample-complexity upper bound and witness nonemptiness for `β ∈ (0, 1 / 2]` using
`Real.log (1 / β)`. -/
theorem sampleComplexity_upper_bound_half :
    ∃ K > (0 : ℝ), ∀ {L R r ε α β : ℝ},
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 → 0 < ε → ε ≤ 1 →
      0 < α → α < r → 0 < β → β ≤ 1 / 2 →
      {n : ℕ | minimaxRisk n ε L R r α ≤ β}.Nonempty ∧
      (sampleComplexity α β R L r ε : ℝ) ≤
        K * (Real.log (1 / β) / (L ^ 2 * α ^ 2) +
          Real.log (1 / β) / (ε * L * α) +
          Real.log (R / α + 1) / (ε * L * r)) := by
  obtain ⟨K, hK, hmini⟩ := minimaxRisk_upper_bound_half
  refine ⟨K + 1, by linarith only [hK], ?_⟩
  intro L R r ε α β hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ_le
  have hlogβ : 1 / 2 < Real.log (1 / β) := by
    have h2 : (2 : ℝ) ≤ 1 / β := (le_div_iff₀ hβ0).mpr (by linarith only [hβ_le])
    linarith only [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
  have hlogR : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have hp1 : 0 ≤ Real.log (1 / β) / (ε * L * α) := by positivity
  have hp2 : 0 ≤ Real.log (R / α + 1) / (ε * L * r) := by positivity
  have h1 := one_lt_stat_div hL hLr hα0 hαr hlogβ
  exact sampleComplexity_le_of_threshold hK (by linarith only [h1, hp1, hp2])
    fun n hn ↦ hmini hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ_le hn

end MinimaxAndSampleComplexity

/-! ### Logarithmic-`C` Corollary and Optimal Minimax Rate (`cor:upper_bound` / `thm:rate`) -/

section LogScalingAndRate

/-- Sample-complexity upper bound for `explicitExtendedMech` with logarithmically scaling
`C = C₀ * Real.log n` (`C₀ ≥ 10`, `n ≥ 3`): risk is at most `β` whenever
`n / (Real.log n * Real.log (C₀ * Real.log n)) ≥ K * C₀ * B`. -/
theorem cor_upper_bound :
    ∃ K > (0 : ℝ), ∀ {L R r C₀ ε α β : ℝ} {n : ℕ} [NeZero n],
      3 ≤ n → 10 ≤ C₀ → 0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 →
      0 < ε → ε ≤ 1 → 0 < α → α < r → 0 < β → β < 1 →
      K * C₀ * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
        Real.log (2 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)) ≤
        (n : ℝ) / (Real.log (n : ℝ) * Real.log (C₀ * Real.log (n : ℝ))) →
      ∀ μ : Measure ℝ, IsAdmissibleDist L R r μ →
        estRisk μ (explicitExtendedMech L R r (C₀ * Real.log (n : ℝ)) ε n) α ≤ β := by
  obtain ⟨K₂, hK₂, hub0⟩ := thm_upper_bound0
  refine ⟨5 * K₂, by positivity, ?_⟩
  intro L R r C₀ ε α β n _ hn3 hC₀ hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1 hn μ hμ
  have hlogn_gt : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hn3))
  let C : ℝ := C₀ * Real.log (n : ℝ)
  have hC10 : 10 ≤ C := by dsimp [C]; nlinarith only [hC₀, hlogn_gt]
  have hC_pos : 0 < C := by linarith only [hC10]
  have hlogC_gt2 : 2 < Real.log C := by
    have hlog10 : 2 < Real.log 10 := by
      rw [Real.log_ten_eq]; linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]
    exact lt_of_lt_of_le hlog10 (Real.log_le_log (by norm_num) hC10)
  have hden_pos : 0 < Real.log (n : ℝ) * Real.log C := mul_pos (by linarith only [hlogn_gt])
    (by linarith only [hlogC_gt2])
  have hn_mul : 5 * K₂ * C * Real.log C * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
      Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)) ≤ (n : ℝ) := by
    have h1 := (le_div_iff₀ hden_pos).mp hn
    have heq : 5 * K₂ * C₀ * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
        Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)) *
        (Real.log (n : ℝ) * Real.log C) =
        5 * K₂ * C * Real.log C * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
          Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)) := by
      dsimp [C]; ring
    linarith only [h1, heq]
  have hlogβ_gt : 1 / 2 < Real.log (2 / β) := by
    linarith only [Real.log_two_gt_d9, log_two_div_beta_pos hβ0 hβ1]
  have h1_le_priv : 1 / (ε * L * r) ≤ 2 * (Real.log (2 / β) / (ε * L * α)) := by
    have hdiv_le : 1 / (ε * L * r) ≤ 1 / (ε * L * α) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hαr.le (by positivity))
    have h2_le : 1 / (ε * L * α) ≤ (2 * Real.log (2 / β)) / (ε * L * α) :=
      div_le_div_of_nonneg_right (by linarith only [hlogβ_gt]) (by positivity)
    linarith only [hdiv_le, h2_le, show 2 * (Real.log (2 / β) / (ε * L * α)) =
      (2 * Real.log (2 / β)) / (ε * L * α) by ring]
  have hlogR_nn : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
  have hp_stat : 0 ≤ Real.log (2 / β) / (L ^ 2 * α ^ 2) := by positivity
  have hp_priv : 0 ≤ Real.log (2 / β) / (ε * L * α) := by positivity
  have hp_glob : 0 ≤ Real.log (R / α + 1) / (ε * L * r) := by positivity
  have h1 : Real.log (2 / β) / (L ^ 2 * α ^ 2) ≤
      C * Real.log C * (Real.log (2 / β) / (L ^ 2 * α ^ 2)) :=
    le_mul_of_one_le_left hp_stat (by nlinarith only [hC10, hlogC_gt2])
  have h2 : C * Real.log (2 / β) / (ε * L * α) ≤
      C * Real.log C * (Real.log (2 / β) / (ε * L * α)) := by
    rw [show C * Real.log (2 / β) / (ε * L * α) = C * (Real.log (2 / β) / (ε * L * α)) by ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hp_priv (by linarith only [hlogC_gt2])) hC_pos.le).trans_eq
      (by ring)
  have h3 : C * Real.log (R / α + 1) / (ε * L * r) ≤
      C * Real.log C * (Real.log (R / α + 1) / (ε * L * r)) := by
    rw [show C * Real.log (R / α + 1) / (ε * L * r) =
      C * (Real.log (R / α + 1) / (ε * L * r)) by ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hp_glob (by linarith only [hlogC_gt2])) hC_pos.le).trans_eq
      (by ring)
  have h4 : C * Real.log C / (ε * L * r) ≤
      2 * (C * Real.log C * (Real.log (2 / β) / (ε * L * α))) := by
    rw [show C * Real.log C / (ε * L * r) = C * Real.log C * (1 / (ε * L * r)) by ring]
    exact (mul_le_mul_of_nonneg_left h1_le_priv (by positivity)).trans_eq (by ring)
  have heq : C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r) =
      C * Real.log (R / α + 1) / (ε * L * r) + C * Real.log C / (ε * L * r) := by ring
  have h_sum_bd : Real.log (2 / β) / (L ^ 2 * α ^ 2) + C * Real.log (2 / β) / (ε * L * α) +
      C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r) ≤
      5 * C * Real.log C * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
        Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)) := by
    have hP1 : 0 ≤ C * Real.log C * (Real.log (2 / β) / (L ^ 2 * α ^ 2)) := by positivity
    have hP2 : 0 ≤ C * Real.log C * (Real.log (2 / β) / (ε * L * α)) := by positivity
    have hP3 : 0 ≤ C * Real.log C * (Real.log (R / α + 1) / (ε * L * r)) := by positivity
    have hdist : 5 * C * Real.log C * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
          Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)) =
        5 * (C * Real.log C * (Real.log (2 / β) / (L ^ 2 * α ^ 2))) +
          5 * (C * Real.log C * (Real.log (2 / β) / (ε * L * α))) +
          5 * (C * Real.log C * (Real.log (R / α + 1) / (ε * L * r))) := by ring
    linarith only [h1, h2, h3, h4, heq, hP1, hP2, hP3, hdist]
  have hthresh : K₂ * (Real.log (2 / β) / (L ^ 2 * α ^ 2) + C * Real.log (2 / β) / (ε * L * α) +
      C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)) ≤ (n : ℝ) :=
    ((mul_le_mul_of_nonneg_left h_sum_bd hK₂.le).trans_eq (by ring)).trans hn_mul
  exact hub0 hL hR hr hLr hC10 hε0 hε1 hα0 hαr hβ0 hβ1 hthresh μ hμ

private lemma log_explicit_const_le {a : ℝ} (ha1 : 1 ≤ a) :
    Real.log (10000 * a ^ 2) ≤ 18 * Real.sqrt a := by
  have hlog10000 : Real.log 10000 ≤ 14 := by
    rw [← Real.log_exp 14]
    refine Real.log_le_log (by norm_num) ?_
    have hp := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num : 14 ≠ 0)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    linarith only [hp]
  have hloga : Real.log a ≤ 2 * Real.sqrt a := by
    have hsq : a = (Real.sqrt a) ^ 2 := (Real.sq_sqrt (by linarith only [ha1])).symm
    calc
      Real.log a = 2 * Real.log (Real.sqrt a) := by
        conv_lhs => rw [hsq, Real.log_pow _ 2]; norm_num
      _ ≤ 2 * (Real.sqrt a - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith only [ha1]))) (by norm_num)
      _ ≤ 2 * Real.sqrt a := by linarith
  have hsq_a1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow a 2]
  push_cast
  linarith only [hlog10000, hloga, hsq_a1]

private lemma cor_explicit_sq_le {K a v : ℝ} (hK : 0 < K) (hKa : K ≤ a) (ha1 : 1 ≤ a)
    (hv_gt1 : 1 < v) :
    K * (Real.log (10000 * a ^ 2) + v ^ 2 + 4 * v) ^ 2 ≤ 10000 * a ^ 2 * v ^ 4 := by
  have hlogK'_nn : 0 ≤ Real.log (10000 * a ^ 2) :=
    Real.log_nonneg (by nlinarith only [ha1])
  have hlogK'_le : Real.log (10000 * a ^ 2) ≤ 18 * Real.sqrt a := log_explicit_const_le ha1
  have h3sq : (Real.log (10000 * a ^ 2) + v ^ 2 + 4 * v) ^ 2 ≤
      3 * ((Real.log (10000 * a ^ 2)) ^ 2 + v ^ 4 + 16 * v ^ 2) := by
    nlinarith only [sq_nonneg (Real.log (10000 * a ^ 2) - v ^ 2),
      sq_nonneg (Real.log (10000 * a ^ 2) - 4 * v), sq_nonneg (v ^ 2 - 4 * v)]
  have hL_sq : (Real.log (10000 * a ^ 2)) ^ 2 ≤ 324 * a := by
    have h1 := pow_le_pow_left₀ hlogK'_nn hlogK'_le 2
    rw [mul_pow, Real.sq_sqrt (by linarith only [ha1])] at h1
    linarith only [h1]
  have hv2_ge : 1 ≤ v ^ 2 := by nlinarith only [hv_gt1]
  have hv4_ge : 1 ≤ v ^ 4 := by nlinarith only [hv2_ge]
  have hv2_le4 : v ^ 2 ≤ v ^ 4 := by nlinarith only [hv2_ge]
  have h1 : 3 * K * (Real.log (10000 * a ^ 2)) ^ 2 ≤ 972 * a ^ 2 * v ^ 4 := by
    nlinarith only [hL_sq, hKa, hK, ha1, hv4_ge, sq_nonneg (Real.log (10000 * a ^ 2))]
  have h2 : 3 * K * v ^ 4 ≤ 3 * a * v ^ 4 := by nlinarith only [hKa, hK, hv4_ge]
  have h3 : 3 * K * (16 * v ^ 2) ≤ 48 * a * v ^ 4 := by
    nlinarith only [hKa, hK, hv2_le4, hv_gt1]
  have ha_sq : a ≤ a ^ 2 := by nlinarith only [ha1]
  nlinarith only [h3sq, h1, h2, h3, ha_sq, hK, hv4_ge]

/-- Explicit threshold version of `cor_upper_bound` with no `n`-dependence on the left-hand
side: `n ≥ K * (C₀ * B) * (Real.log (C₀ * B)) ^ 2` suffices for `C = C₀ * Real.log n`. -/
theorem cor_upper_bound_explicit :
    ∃ K > (0 : ℝ), ∀ {L R r C₀ ε α β : ℝ} {n : ℕ} [NeZero n],
      10 ≤ C₀ → 0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 →
      0 < ε → ε ≤ 1 → 0 < α → α < r → 0 < β → β < 1 →
      let B : ℝ := Real.log (2 / β) / (L ^ 2 * α ^ 2) +
        Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)
      K * (C₀ * B) * (Real.log (C₀ * B)) ^ 2 ≤ (n : ℝ) →
      ∀ μ : Measure ℝ, IsAdmissibleDist L R r μ →
        estRisk μ (explicitExtendedMech L R r (C₀ * Real.log (n : ℝ)) ε n) α ≤ β := by
  obtain ⟨K, hK, hcor⟩ := cor_upper_bound
  let a : ℝ := max K 1
  have ha1 : 1 ≤ a := le_max_right K 1
  have hKa : K ≤ a := le_max_left K 1
  let K' : ℝ := 10000 * a ^ 2
  refine ⟨K', by positivity, ?_⟩
  intro L R r C₀ ε α β n _ hC₀ hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1 B hn μ hμ
  have hB_gt : 1 < B := by
    have hlogβ : 1 / 2 < Real.log (2 / β) := by
      linarith only [Real.log_two_gt_d9, log_two_div_beta_pos hβ0 hβ1]
    have hlogR : 0 ≤ Real.log (R / α + 1) := Real.log_nonneg (by linarith [div_pos hR hα0])
    have hp1 : 0 ≤ Real.log (2 / β) / (ε * L * α) := by positivity
    have hp2 : 0 ≤ Real.log (R / α + 1) / (ε * L * r) := by positivity
    linarith only [one_lt_stat_div hL hLr hα0 hαr hlogβ, hp1, hp2, show B = _ from rfl]
  let M : ℝ := C₀ * B
  have hM_gt : 10 < M := by dsimp [M]; nlinarith only [hC₀, hB_gt]
  have hlogM_gt : 2 < Real.log M := by
    have he2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1]
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (by linarith only [he2, hM_gt])
  have hn3 : 3 ≤ n := by
    have hK' : 10000 ≤ K' := by dsimp [K']; nlinarith only [ha1]
    have hmul : 10000 * M * (Real.log M) ^ 2 ≤ K' * M * (Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK' (by linarith only [hM_gt])) (by positivity)
    have hsq4 : 4 < (Real.log M) ^ 2 := by nlinarith only [hlogM_gt]
    have hm4 : 40 < M * (Real.log M) ^ 2 := by nlinarith only [hM_gt, hsq4]
    have hlo : 400000 ≤ 10000 * M * (Real.log M) ^ 2 := by
      linarith only [hm4, show 10000 * M * (Real.log M) ^ 2 =
        10000 * (M * (Real.log M) ^ 2) by ring]
    have hM_eq : K' * M * (Real.log M) ^ 2 = K' * (C₀ * B) * (Real.log (C₀ * B)) ^ 2 := rfl
    exact_mod_cast (by linarith only [hn, hmul, hlo, hM_eq] : (3 : ℝ) ≤ (n : ℝ))
  let u : ℝ := (n : ℝ) / (K' * M)
  have hu_ge : (Real.log M) ^ 2 ≤ u := by
    dsimp [u]; rw [le_div_iff₀ (by positivity)]
    linarith only [hn, show K' * M * (Real.log M) ^ 2 =
      K' * (C₀ * B) * (Real.log (C₀ * B)) ^ 2 from rfl]
  have hu_gt4 : 4 < u := by nlinarith only [hu_ge, hlogM_gt]
  let v : ℝ := Real.sqrt (Real.sqrt u)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hu_gt4]))
  have hv2 : v ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have hv4 : v ^ 4 = u := by
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2, Real.sq_sqrt (by linarith only [hu_gt4])]
  have hv_gt1 : 1 < v := by
    have hv2_gt : 2 < v ^ 2 := by rw [hv2, Real.lt_sqrt (by norm_num)]; linarith only [hu_gt4]
    nlinarith only [hv2_gt, hv_pos]
  have hlogM_le : Real.log M ≤ v ^ 2 := by
    rw [hv2, Real.le_sqrt (by linarith only [hlogM_gt]) (by linarith only [hu_gt4])]; exact hu_ge
  have hlogu_le : Real.log u ≤ 4 * v := by
    rw [← hv4, Real.log_pow v 4]; push_cast
    linarith only [Real.log_le_sub_one_of_pos hv_pos]
  have hlogK'_nn : 0 ≤ Real.log K' := Real.log_nonneg (by dsimp [K']; nlinarith only [ha1])
  have hn_eq : (n : ℝ) = K' * M * u := by
    dsimp [u]; rw [mul_div_cancel₀ _ (by positivity)]
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log K' + v ^ 2 + 4 * v := by
    rw [hn_eq, Real.log_mul (by positivity) (by linarith only [hu_gt4]),
      Real.log_mul (by positivity) (by linarith only [hM_gt])]
    linarith only [hlogM_le, hlogu_le]
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by linarith only [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3])
  have hlog_sum_le : Real.log (Real.log (n : ℝ)) ≤ Real.log K' + 4 * v := by
    have h1 : Real.log (n : ℝ) ≤ (Real.log K' + 1) * (5 * v ^ 2) := by
      have hv_bd : v ^ 2 + 4 * v ≤ 5 * v ^ 2 := by nlinarith only [hv_gt1]
      have h_mul : Real.log K' ≤ Real.log K' * (5 * v ^ 2) :=
        le_mul_of_one_le_right hlogK'_nn (by nlinarith only [hv_gt1])
      linarith only [hlogn_le, hv_bd, h_mul]
    have h2 := (Real.log_le_log hlogn_pos h1).trans_eq
      (Real.log_mul (by linarith only [hlogK'_nn]) (by positivity))
    have h3 : Real.log (Real.log K' + 1) ≤ Real.log K' :=
      by linarith only
        [Real.log_le_sub_one_of_pos (by linarith only [hlogK'_nn] : 0 < Real.log K' + 1)]
    have h4 : Real.log (5 * v ^ 2) ≤ 4 * v := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow v 2]; push_cast
      linarith only [Real.log_five_lt_d9, Real.log_le_sub_one_of_pos hv_pos, hv_gt1]
    linarith only [h2, h3, h4]
  have hlogC₀_le : Real.log C₀ ≤ v ^ 2 :=
    (Real.log_le_log (by linarith only [hC₀]) (by dsimp [M]; nlinarith only [hC₀, hB_gt])).trans
      hlogM_le
  have hlogC_le : Real.log (C₀ * Real.log (n : ℝ)) ≤ Real.log K' + v ^ 2 + 4 * v := by
    rw [Real.log_mul (by linarith only [hC₀]) hlogn_pos.ne']
    linarith only [hlogC₀_le, hlog_sum_le]
  have hlogC_pos : 0 < Real.log (C₀ * Real.log (n : ℝ)) := by
    have h1 : 1 < Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hn3))
    exact Real.log_pos (by nlinarith only [hC₀, h1])
  have hprod_le : Real.log (n : ℝ) * Real.log (C₀ * Real.log (n : ℝ)) ≤
      (Real.log K' + v ^ 2 + 4 * v) ^ 2 :=
    (mul_le_mul hlogn_le hlogC_le hlogC_pos.le (by positivity)).trans_eq (sq _).symm
  have hsq_le : K * (Real.log K' + v ^ 2 + 4 * v) ^ 2 ≤ K' * u := by
    rw [← hv4]; exact cor_explicit_sq_le hK hKa ha1 hv_gt1
  have hcor_cond : K * C₀ * B ≤
      (n : ℝ) / (Real.log (n : ℝ) * Real.log (C₀ * Real.log (n : ℝ))) := by
    rw [le_div_iff₀ (mul_pos hlogn_pos hlogC_pos)]
    calc
      K * C₀ * B * (Real.log (n : ℝ) * Real.log (C₀ * Real.log (n : ℝ)))
          = M * (K * (Real.log (n : ℝ) * Real.log (C₀ * Real.log (n : ℝ)))) := by
        dsimp [M]; ring
      _ ≤ M * (K * (Real.log K' + v ^ 2 + 4 * v) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le hK.le)
          (by linarith only [hM_gt])
      _ ≤ M * (K' * u) := mul_le_mul_of_nonneg_left hsq_le (by linarith only [hM_gt])
      _ = (n : ℝ) := by rw [hn_eq]; ring
  exact hcor hn3 hC₀ hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1 hcor_cond μ hμ

/-- Optimal minimax sample-complexity rate (`thm:rate` of `MainStatistical.tex:19-24`):
for any fixed admissibility margin `c₀ ∈ (0, 1 / 2)` and confidence margin `β₀ ∈ (0, 1 / 2)`,
there exist absolute constants `c, K > 0` depending only on `(c₀, β₀)` such that across all
`(L, R, r, ε, α, β)` with `L * r ≤ 1 / 2 - c₀`, `0 < ε ≤ 1`, `α ∈ (0, min r R)`, and
`0 < β ≤ β₀`, the sample-complexity target set is nonempty (with minimax risk `≤ β` at
`sampleComplexity`) and `c * B ≤ sampleComplexity α β R L r ε ≤ K * B`. -/
theorem thm_rate {c₀ β₀ : ℝ} (hc₀0 : 0 < c₀) (hc₀ : c₀ < 1 / 2)
    (hβ₀0 : 0 < β₀) (hβ₀ : β₀ < 1 / 2) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ {L R r ε α β : ℝ},
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 - c₀ →
      0 < ε → ε ≤ 1 → 0 < α → α < min r R → 0 < β → β ≤ β₀ →
      let B : ℝ := Real.log (1 / β) / (L ^ 2 * α ^ 2) +
        Real.log (1 / β) / (ε * L * α) +
        Real.log (R / α + 1) / (ε * L * r)
      minimaxRisk (sampleComplexity α β R L r ε) ε L R r α ≤ β ∧
        c * B ≤ (sampleComplexity α β R L r ε : ℝ) ∧
        (sampleComplexity α β R L r ε : ℝ) ≤ K * B := by
  obtain ⟨c, hc, hLB⟩ := minimax_sampleComplexity_lower_bound hc₀0 hc₀ hβ₀0 hβ₀
  obtain ⟨K, hK, hUB⟩ := sampleComplexity_upper_bound_half
  refine ⟨c, hc, K, hK, ?_⟩
  intro L R r ε α β hL hR hr hLr hε0 hε1 hα0 hα hβ0 hβ_le
  obtain ⟨hne, hsc_ub⟩ := hUB hL hR hr (by linarith only [hLr, hc₀0]) hε0 hε1 hα0
    (lt_of_lt_of_le hα (min_le_left r R)) hβ0 (by linarith only [hβ_le, hβ₀])
  have hmini : minimaxRisk (sampleComplexity α β R L r ε) ε L R r α ≤ β := by
    rw [sampleComplexity_def]; exact Nat.sInf_mem hne
  exact ⟨hmini, hLB hL hR hr hLr hε0 hα0 hα hβ0 hβ_le hne, hsc_ub⟩

end LogScalingAndRate

end Papers.arxiv_2011_06202
