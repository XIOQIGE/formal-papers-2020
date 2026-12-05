module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12452.PositiveUniqueness
public import Papers.arxiv_2012_12452.TrialMaximality

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exact Variational Infima and Global Minimizer Uniqueness

Formalization of Section 4 (`(4.7)–(4.8)`) and Section 5 (`(5.10)`, `(5.15)`) of
`arXiv:2012.12452v2`
under standard Lean axioms: the exact variational infima `I₀ = 4 / 5` and `η₀ = 8π / 5`,
global minimizer attainment and uniqueness of `W₁(x) = tanh(x / 2)` over both `IsAdmHalfLine` and
`IsAdmEta0` via Du Bois–Reymond regularity bootstrapping and Euler–Lagrange stationarity, and
strict energy separation `η₀ < E(W₂)` relative to Section 5.

## Main declarations
`halfLineInfENN_eq_four_fifths`, `halfLineInf_eq_four_fifths`, `eta0InfENN_eq_eight_pi_div_five`,
`eta0Inf_eq_eight_pi_div_five`, `isMinOn_halfLineEnergyENN_extW1`,
`isMinOn_extStaticEnergyENN_extW1`, `eqOn_extW1_of_isAdmHalfLine_minimizer`,
`eq_extW1_of_isAdmEta0_minimizer`, `existsUnique_isAdmEta0_minimizer`,
`existsUnique_isAdmEta0_real_minimizer`, `eta0Inf_lt_extStaticEnergy_extW2`.

## Source correspondence
`black-hole-ym.tex` (`arXiv:2012.12452v2`): Section 4 (Eqs. `(4.7)`–`(4.8)`), Section 5 (Eq.
`(5.10)` equality and Eq. `(5.15)`).
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Private Measure-Theoretic and Absolute-Continuity Helpers -/
section PrivateHelpers

private theorem continuous_extC : Continuous extC := (contDiff_extC (n := 0)).continuous

private theorem ac_integral_eq_sub' {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (ht : t ∈ Icc a b) :
    ∫ s in a..t, deriv f s = f t - f a :=
  (hf.mono (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht))).integral_deriv_eq_sub

private theorem integrableOn_halfLineDensity_of_lt_top' {W : ℝ → ℝ} (hW : IsLocACOnIci W)
    (hfin : halfLineEnergyENN W < ⊤) : IntegrableOn (halfLineDensity W) (Ioi 0) := by
  have hCinv : Continuous (fun x ↦ (extC x ^ 2)⁻¹) :=
    (continuous_extC.pow 2).inv₀ fun x ↦ pow_ne_zero 2 (extC_pos x).ne'
  have hW_meas : AEStronglyMeasurable W (volume.restrict (Ioi (0 : ℝ))) :=
    (hW.continuousOn.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
  have hm0 : AEStronglyMeasurable
      (fun x ↦ (deriv W x ^ 2 + (W x ^ 2 - 1) ^ 2 * (2 : ℝ)⁻¹) * (extC x ^ 2)⁻¹)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((measurable_deriv W).aestronglyMeasurable.pow 2).add
      (((hW_meas.pow 2).sub aestronglyMeasurable_const).pow 2 |>.mul
        aestronglyMeasurable_const)).mul hCinv.aestronglyMeasurable
  refine ⟨hm0.congr (Eventually.of_forall fun x ↦ by
      rw [halfLineDensity_apply, div_eq_mul_inv, div_eq_mul_inv]), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (halfLineDensity_nonneg W))]
  rwa [halfLineEnergyENN_def] at hfin

private theorem halfLineEnergyENN_split_Ioo' {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    halfLineEnergyENN f = (∫⁻ x in Ioo (0 : ℝ) a, ENNReal.ofReal (halfLineDensity f x)) +
      ∫⁻ x in Ioi a, ENNReal.ofReal (halfLineDensity f x) := by
  have hIoi_split : Ioi (0 : ℝ) =ᵐ[volume] ((Ioo (0 : ℝ) a ∪ Ioi a) : Set ℝ) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton a),
      by simp [sdiff_eq_empty.mpr (union_subset Ioo_subset_Ioi_self (Ioi_subset_Ioi ha.le))]⟩
    simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and, not_lt,
      mem_singleton_iff] at hx ⊢
    exact le_antisymm hx.2.2 (hx.2.1 hx.1)
  rw [halfLineEnergyENN_def, setLIntegral_congr hIoi_split,
    lintegral_union (A := Ioo (0 : ℝ) a) (B := Ioi a) measurableSet_Ioi
      (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2.le h2)]

private theorem ae_abs_deriv_clampUnitHalfLine_le' {W : ℝ → ℝ} (hW : IsLocACOnIci W) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      |deriv (clampUnitHalfLine W) x| ≤ |deriv W x| := by
  have hIoi : (Ioi (0 : ℝ)) = ⋃ k : ℕ, Ioo (0 : ℝ) (k + 1) := by
    ext x
    exact ⟨fun hx ↦ let ⟨k, hk⟩ := exists_nat_gt x; mem_iUnion.mpr ⟨k, hx, by linarith⟩,
      fun hx ↦ (mem_iUnion.mp hx).choose_spec.1⟩
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ min 1 |t|) := by
    have h1 : LipschitzWith 1 (fun _ : ℝ ↦ (1 : ℝ)) :=
      (LipschitzWith.const (1 : ℝ)).weaken zero_le_one
    have h2 : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub u v
    have h3 := h1.min h2; rwa [max_self] at h3
  have hCeq : clampUnitHalfLine W = (fun t : ℝ ↦ min 1 |t|) ∘ W :=
    funext (clampUnitHalfLine_apply W)
  rw [hCeq, hIoi, ae_restrict_iUnion_iff]; intro k
  have ha : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hv := isLocACOnIci_iff.mp hW ((k : ℝ) + 1) ha
  have hacC := hlip.comp_absolutelyContinuousOnInterval hv
  have hdV := hv.hasWeakLineDerivOn.ae_hasDerivAt
    ((uIcc_of_le ha ▸ hv.continuousOn).mono Ioo_subset_Icc_self) EventuallyEq.rfl ha
  have hdC := hacC.hasWeakLineDerivOn.ae_hasDerivAt
    ((uIcc_of_le ha ▸ hacC.continuousOn).mono Ioo_subset_Icc_self) EventuallyEq.rfl ha
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hdV, hdC] with x hxV hxC hxmem
  have hmem : x ∈ uIoc (0 : ℝ) ((k : ℝ) + 1) := by rw [uIoc_of_le ha]; exact ⟨hxmem.1, hxmem.2.le⟩
  refine le_of_tendsto_of_tendsto (hxC hmem).tendsto_slope_zero.abs
    (hxV hmem).tendsto_slope_zero.abs ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [Function.comp_def, smul_eq_mul, abs_mul, abs_inv]
  exact mul_le_mul_of_nonneg_left (by
    simpa [Real.dist_eq, one_mul] using hlip.dist_le_mul (W (x + t)) (W x))
    (inv_nonneg.mpr (abs_nonneg t))

end PrivateHelpers

/-! ### Exact Infima `(5.10)`, `(4.8)` and Global Minimizer Uniqueness -/
section GlobalMinimizerUniqueness

/-- Equality in `(5.10)`: `I₀ = halfLineInfENN = ENNReal.ofReal (4 / 5)`. -/
theorem halfLineInfENN_eq_four_fifths : halfLineInfENN = ENNReal.ofReal (4 / 5) := by
  obtain ⟨W, hW_adm, hW_mono, hW_min, hW_sol⟩ := exists_halfLine_minimizer
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x := fun x hx ↦ by
    rw [← (isAdmHalfLine_iff.mp hW_adm).2.1]; exact hW_mono (mem_Ici.mpr le_rfl) hx.le hx
  have heq := hW_sol.eqOn_extW1_of_pos hpos
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), deriv W x = deriv extW1 x := fun x hx ↦
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ heq hy.le)
  have henergy : halfLineEnergyENN W = halfLineEnergyENN extW1 := by
    rw [halfLineEnergyENN_def, halfLineEnergyENN_def]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [halfLineDensity_apply, halfLineDensity_apply, heq hx.le, hderiv x hx]
  rw [← hW_min, henergy, halfLineEnergyENN_extW1]

/-- Real-valued half-line infimum equality `(5.10)`: `I₀ = halfLineInf = 4 / 5`. -/
theorem halfLineInf_eq_four_fifths : halfLineInf = 4 / 5 := by
  rw [halfLineInf_def, halfLineInfENN_eq_four_fifths, ENNReal.toReal_ofReal (by norm_num)]

/-- Extended pinned domain-wall infimum `(4.8)`: `η₀ = eta0InfENN = ENNReal.ofReal (8π / 5)`. -/
theorem eta0InfENN_eq_eight_pi_div_five : eta0InfENN = ENNReal.ofReal (8 * Real.pi / 5) := by
  rw [eta0InfENN_eq_two_pi_mul_halfLineInfENN, halfLineInfENN_eq_four_fifths,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  congr 1; ring

/-- Real-valued pinned domain-wall infimum `(4.8)`: `η₀ = eta0Inf = 8π / 5`. -/
theorem eta0Inf_eq_eight_pi_div_five : eta0Inf = 8 * Real.pi / 5 := by
  rw [eta0Inf_def, eta0InfENN_eq_eight_pi_div_five, ENNReal.toReal_ofReal (by positivity)]

/-- `extW1` attains `halfLineInfENN` in `IsAdmHalfLine`. -/
theorem isMinOn_halfLineEnergyENN_extW1 :
    IsAdmHalfLine extW1 ∧ halfLineEnergyENN extW1 = halfLineInfENN :=
  ⟨isAdmHalfLine_extW1, halfLineEnergyENN_extW1.trans halfLineInfENN_eq_four_fifths.symm⟩

/-- `extW1` attains `eta0InfENN` in `IsAdmEta0`. -/
theorem isMinOn_extStaticEnergyENN_extW1 :
    IsAdmEta0 extW1 ∧ extStaticEnergyENN extW1 = eta0InfENN :=
  ⟨isAdmEta0_extW1, extStaticEnergyENN_extW1.trans eta0InfENN_eq_eight_pi_div_five.symm⟩

private theorem abs_le_one_of_isAdmHalfLine_minimizer {W : ℝ → ℝ}
    (hW : IsAdmHalfLine W) (hmin : halfLineEnergyENN W = halfLineInfENN) :
    ∀ x ∈ Ici (0 : ℝ), |W x| ≤ 1 := by
  by_contra hnot; push Not at hnot
  obtain ⟨x₀, hx₀, hgt⟩ := hnot
  have hW_adm := isAdmHalfLine_iff.mp hW
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀ fun h ↦ by
    rw [← h, hW_adm.2.1, abs_zero] at hgt; linarith
  have hc : 0 < (|W x₀| - 1) / 2 := by linarith
  have hcont_x₀ : ContinuousAt (fun y ↦ |W y|) x₀ :=
    ((hW_adm.1.continuousOn x₀ hx₀).continuousAt (Ici_mem_nhds hx₀_pos)).abs
  obtain ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp
    (hcont_x₀.eventually (Ioi_mem_nhds (by linarith : 1 + (|W x₀| - 1) / 2 < |W x₀|)))
  let δ := min (ε / 2) (x₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hx₀_pos)
  let S : Set ℝ := Icc (x₀ - δ) (x₀ + δ)
  have hS_sub : S ⊆ Ioi 0 := fun y hy ↦ by
    have hδ_le : δ ≤ x₀ / 2 := min_le_right _ _
    exact mem_Ioi.mpr (by linarith [hy.1])
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hS_gt : ∀ y ∈ S, 1 + (|W x₀| - 1) / 2 < |W y| := fun y hy ↦ hmem <| by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, show δ ≤ ε / 2 from min_le_left _ _],
           by linarith [hy.2, show δ ≤ ε / 2 from min_le_left _ _]⟩
  have hW_fin : halfLineEnergyENN W < ⊤ := by
    rw [hmin, halfLineInfENN_eq_four_fifths]; exact ENNReal.ofReal_lt_top
  let V := clampUnitHalfLine W
  have hV_adm : IsAdmHalfLine V := isAdmHalfLine_clampUnitHalfLine hW
  have hV_fin : halfLineEnergyENN V < ⊤ :=
    (halfLineEnergyENN_clampUnitHalfLine_le hW_adm.1).trans_lt hW_fin
  have hI_W := integrableOn_halfLineDensity_of_lt_top' hW_adm.1 hW_fin
  have hI_V := integrableOn_halfLineDensity_of_lt_top' (isAdmHalfLine_iff.mp hV_adm).1 hV_fin
  have hae_deriv : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), |deriv V y| ≤ |deriv W y| :=
    ae_abs_deriv_clampUnitHalfLine_le' hW_adm.1
  have hae_le : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      halfLineDensity V y ≤ halfLineDensity W y := by
    filter_upwards [hae_deriv] with y hy
    rw [halfLineDensity_apply, halfLineDensity_apply]
    refine div_le_div_of_nonneg_right (add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by norm_num)))
      (sq_nonneg _)
    · rw [← sq_abs (deriv V y), ← sq_abs (deriv W y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    · by_cases h1 : |W y| ≤ 1
      · dsimp [V]; rw [clampUnitHalfLine_apply, min_eq_right h1, sq_abs]
      · dsimp [V]; rw [clampUnitHalfLine_apply, min_eq_left (le_of_not_ge h1), one_pow, sub_self,
          zero_pow two_ne_zero]
        exact sq_nonneg _
  let m : ℝ := ((1 + (|W x₀| - 1) / 2) ^ 2 - 1) ^ 2 / (2 * extC (x₀ + δ) ^ 2)
  have hm_pos : 0 < m := by
    have h1 : 1 < 1 + (|W x₀| - 1) / 2 := by linarith
    have h2 : 0 < ((1 + (|W x₀| - 1) / 2) ^ 2 - 1) ^ 2 := sq_pos_iff.mpr (by nlinarith)
    have hCpos : 0 < extC (x₀ + δ) := extC_pos _
    exact div_pos h2 (by positivity)
  have hC_le : ∀ y ∈ S, extC y ≤ extC (x₀ + δ) := fun y hy ↦ by
    have hy_pos : 0 < y := hS_sub hy
    rw [extC_def, extC_def, Real.cosh_le_cosh, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    linarith [hy.2]
  have hae_S : ∀ᵐ y ∂volume.restrict S, m ≤ halfLineDensity W y - halfLineDensity V y := by
    have hae_S0 := ae_restrict_of_ae_restrict_of_subset hS_sub hae_deriv
    rw [ae_restrict_iff' hS_meas] at hae_S0 ⊢
    filter_upwards [hae_S0] with y hdy hyS
    have hy_gt := hS_gt y hyS
    have hV_one : V y = 1 := by
      dsimp [V]; rw [clampUnitHalfLine_apply, min_eq_left (by linarith)]
    have hkin : deriv V y ^ 2 ≤ deriv W y ^ 2 := by
      rw [← sq_abs (deriv V y), ← sq_abs (deriv W y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdy hyS) 2
    have hpot_lb : m ≤ (W y ^ 2 - 1) ^ 2 / (2 * extC y ^ 2) := by
      have hW_sq : (1 + (|W x₀| - 1) / 2) ^ 2 ≤ W y ^ 2 := by
        rw [← sq_abs (W y)]; exact pow_le_pow_left₀ (by positivity) hy_gt.le 2
      have hnum : ((1 + (|W x₀| - 1) / 2) ^ 2 - 1) ^ 2 ≤ (W y ^ 2 - 1) ^ 2 := by
        have h1 : 0 < (1 + (|W x₀| - 1) / 2) ^ 2 - 1 := by nlinarith
        exact pow_le_pow_left₀ h1.le (by linarith) 2
      have hden : 2 * extC y ^ 2 ≤ 2 * extC (x₀ + δ) ^ 2 := by
        nlinarith [hC_le y hyS, extC_pos y, extC_pos (x₀ + δ)]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (by have := extC_pos y; positivity) hden).trans
        (div_le_div_of_nonneg_right hnum (by positivity))
    rw [halfLineDensity_apply, halfLineDensity_apply, hV_one, one_pow, sub_self,
      zero_pow two_ne_zero, zero_div, add_zero]
    have hk : deriv V y ^ 2 / extC y ^ 2 ≤ deriv W y ^ 2 / extC y ^ 2 :=
      div_le_div_of_nonneg_right hkin (sq_nonneg _)
    linarith [show (deriv W y ^ 2 + (W y ^ 2 - 1) ^ 2 / 2) / extC y ^ 2 =
        deriv W y ^ 2 / extC y ^ 2 + (W y ^ 2 - 1) ^ 2 / (2 * extC y ^ 2) by ring]
  have hdiff_int : IntegrableOn (fun y ↦ halfLineDensity W y - halfLineDensity V y) (Ioi 0) :=
    hI_W.sub hI_V
  have hdiff_split : (∫ y in Ioi (0 : ℝ), (halfLineDensity W y - halfLineDensity V y)) =
      (∫ y in S, (halfLineDensity W y - halfLineDensity V y)) +
        ∫ y in Ioi 0 \ S, (halfLineDensity W y - halfLineDensity V y) := by
    rw [← setIntegral_union (disjoint_sdiff_self_right) (measurableSet_Ioi.diff hS_meas)
      (hdiff_int.mono_set hS_sub) (hdiff_int.mono_set Set.sdiff_subset),
      Set.union_sdiff_cancel hS_sub]
  have hS_int_pos : 0 < ∫ y in S, (halfLineDensity W y - halfLineDensity V y) := by
    have hconst : ∫ _ in S, m = m * (2 * δ) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real,
        show S = Icc (x₀ - δ) (x₀ + δ) from rfl, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    have hle_S : ∫ _ in S, m ≤ ∫ y in S, (halfLineDensity W y - halfLineDensity V y) :=
      setIntegral_mono_ae_restrict (integrableOn_const (hs := by simp [S]) (hC := by simp))
        (hdiff_int.mono_set hS_sub) hae_S
    rw [hconst] at hle_S
    exact (mul_pos hm_pos (by linarith)).trans_le hle_S
  have hrem_nn : 0 ≤ ∫ y in Ioi 0 \ S, (halfLineDensity W y - halfLineDensity V y) := by
    refine setIntegral_nonneg_ae (measurableSet_Ioi.diff hS_meas) ?_
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (Set.sdiff_subset (s := Ioi (0 : ℝ)) (t := S)) hae_le
    rw [ae_restrict_iff' (measurableSet_Ioi.diff hS_meas)] at h1
    exact h1.mono fun y hy hyS ↦ sub_nonneg.mpr (hy hyS)
  have hreal_lt : halfLineEnergy V < halfLineEnergy W := by
    rw [halfLineEnergy_def, halfLineEnergy_def, ← sub_pos, ← integral_sub hI_W hI_V]
    exact hdiff_split ▸ (by linarith)
  have hV_nn : 0 ≤ halfLineEnergy V :=
    halfLineEnergy_def V ▸ setIntegral_nonneg measurableSet_Ioi fun x _ ↦ halfLineDensity_nonneg V x
  have henn_lt : halfLineEnergyENN V < halfLineEnergyENN W := by
    rw [halfLineEnergyENN_eq_ofReal hI_V, halfLineEnergyENN_eq_ofReal hI_W]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hreal_lt
  have hle_inf : halfLineInfENN ≤ halfLineEnergyENN V :=
    halfLineInfENN_def ▸ sInf_le ⟨V, hV_adm, rfl⟩
  exact absurd (hle_inf.trans_lt (henn_lt.trans_eq hmin)) (lt_irrefl _)

private theorem isHalfLineStaticSol_of_isAdmHalfLine_minimizer {V : ℝ → ℝ}
    (hV : IsAdmHalfLine V) (hmin : halfLineEnergyENN V = halfLineInfENN) :
    IsHalfLineStaticSol V := by
  have hV_adm := isAdmHalfLine_iff.mp hV
  have hloc := isLocACOnIci_iff.mp hV_adm.1
  have hV_fin : halfLineEnergyENN V < ⊤ := by
    rw [hmin, halfLineInfENN_eq_four_fifths]; exact ENNReal.ofReal_lt_top
  have hV_cont : ContinuousOn V (Ici 0) := hV_adm.1.continuousOn
  let V_ext : ℝ → ℝ := fun x ↦ if 0 ≤ x then V x else 0
  have hV_ext_eq : ∀ x ∈ Ici (0 : ℝ), V_ext x = V x := fun x hx ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hV_ext_cont : Continuous V_ext := by
    have h_iic : ContinuousOn V_ext (Iic 0) :=
      (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
        rcases eq_or_lt_of_le (hx : x ≤ 0) with rfl | hlt
        · simp [V_ext, hV_adm.2.1]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
    have h_ici : ContinuousOn V_ext (Ici 0) := hV_cont.congr fun x hx ↦ hV_ext_eq x hx
    rw [← continuousOn_univ, ← Iic_union_Ici]
    exact h_iic.union_of_isClosed h_ici isClosed_Iic isClosed_Ici
  let q : ℝ → ℝ := fun t ↦ (1 - V_ext t ^ 2) * V_ext t / extC t ^ 2
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, q t
  have hq_cont : Continuous q := ((continuous_const.sub (hV_ext_cont.pow 2)).mul hV_ext_cont).div
    (continuous_extC.pow 2) fun t ↦ pow_ne_zero 2 (extC_pos t).ne'
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (q x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 x)
      hq_cont.stronglyMeasurable.stronglyMeasurableAtFilter hq_cont.continuousAt
  have hF_c1 : ContDiff ℝ 1 F := by
    refine (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr
      ⟨fun x ↦ (hF_deriv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [show deriv F = q from funext fun x ↦ (hF_deriv x).deriv]
    exact contDiff_zero.mpr hq_cont
  have hEL_loc : ∀ a : ℝ, 0 < a → ∃ c : ℝ, ∀ x ∈ Icc 0 a,
      V x = ∫ t in (0 : ℝ)..x, (c - F t) * extC t ^ 2 := fun a ha ↦ by
    let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) a)
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hint_V : IntegrableOn (halfLineDensity V) (Ioi 0) :=
      integrableOn_halfLineDensity_of_lt_top' hV_adm.1 hV_fin
    have hV_deriv_sq : IntegrableOn (fun x ↦ deriv V x ^ 2) (Ioo 0 a) := by
      refine ((hint_V.mono_set Ioo_subset_Ioi_self).const_mul (extC a ^ 2)).mono'
        ((measurable_deriv V).pow_const 2).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with x hx
      have hC_le : extC x ≤ extC a := by
        have hx_pos : 0 < x := hx.1
        rw [extC_def, extC_def, Real.cosh_le_cosh, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
        linarith [hx.2.le]
      have hC2_le : extC x ^ 2 ≤ extC a ^ 2 := by nlinarith [extC_pos x, extC_pos a]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc deriv V x ^ 2 ≤ deriv V x ^ 2 + (V x ^ 2 - 1) ^ 2 / 2 :=
            le_add_of_nonneg_right (by positivity)
        _ = extC x ^ 2 * halfLineDensity V x := by
            rw [halfLineDensity_apply]; field_simp [(extC_pos x).ne']
        _ ≤ extC a ^ 2 * halfLineDensity V x :=
            mul_le_mul_of_nonneg_right hC2_le (halfLineDensity_nonneg V x)
    have hmem_V : MemLp (deriv V) 2 μ :=
      (memLp_two_iff_integrable_sq (measurable_deriv V).aestronglyMeasurable).mpr hV_deriv_sq
    have hEL_weak : ∀ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w → tsupport w ⊆ Ioo 0 a →
        ∫ x in Ioo 0 a,
          (deriv V x * deriv w x + (V x ^ 2 - 1) * V x * w x) / extC x ^ 2 = 0 := by
      intro w hw hws
      have hw0 : w 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hws h).1.ne rfl
      have hwa : w a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hws h).2.ne rfl
      have hzero : ∀ x ∉ Ioo 0 a, w x = 0 ∧ deriv w x = 0 := fun x hx ↦ by
        have hev : w =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hws h)
        exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq]; exact deriv_const x (0 : ℝ)⟩
      have hw1 : ContDiff ℝ 1 w := hw.of_le (WithTop.coe_le_coe.mpr le_top)
      have hdw_cont : Continuous (deriv w) := hw1.continuous_deriv le_rfl
      have hw_cont : Continuous w := hw.continuous
      have hV_Icc : ContinuousOn V (Icc 0 a) := hV_cont.mono Icc_subset_Ici_self
      have hd_ac := (hloc a ha.le).hasWeakLineDerivOn.ae_hasDerivAt
        ((uIcc_of_le ha.le ▸ (hloc a ha.le).continuousOn).mono Ioo_subset_Icc_self)
        EventuallyEq.rfl ha.le
      have hadm_t : ∀ t : ℝ, IsAdmHalfLine (fun x ↦ V x + t * w x) := fun t ↦ by
        refine isAdmHalfLine_iff.mpr ⟨isLocACOnIci_iff.mpr fun b hb ↦ ?_, ?_, ?_⟩
        · have hwt : ContDiff ℝ 1 (fun x ↦ t * w x) := contDiff_const.mul hw1
          exact (hloc b hb).add hwt.contDiffOn.absolutelyContinuousOnInterval
        · simp [hV_adm.2.1, hw0]
        · refine hV_adm.2.2.congr' ((eventually_ge_atTop a).mono fun x hx ↦ ?_)
          simp [(hzero x fun h ↦ not_lt_of_ge hx h.2).1]
      have hmin_t : ∀ t : ℝ, partialHalfLineEnergy a V ≤
          partialHalfLineEnergy a (fun x ↦ V x + t * w x) := fun t ↦ by
        have hle : halfLineEnergyENN V ≤ halfLineEnergyENN (fun x ↦ V x + t * w x) := by
          rw [hmin, halfLineInfENN_def]; exact sInf_le ⟨_, hadm_t t, rfl⟩
        have htail_eq :
            (∫⁻ x in Ioi a, ENNReal.ofReal (halfLineDensity (fun y ↦ V y + t * w y) x)) =
              ∫⁻ x in Ioi a, ENNReal.ofReal (halfLineDensity V x) :=
          setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
            have hev : (fun y ↦ V y + t * w y) =ᶠ[𝓝 x] V :=
              Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
                simp [(hzero y fun h ↦ not_lt_of_ge hy.le h.2).1]
            rw [halfLineDensity_apply, halfLineDensity_apply, hev.eq_of_nhds, hev.deriv_eq]
        have htail_fin : (∫⁻ x in Ioi a, ENNReal.ofReal (halfLineDensity V x)) ≠ ⊤ := by
          refine ne_top_of_le_ne_top hV_fin.ne ?_
          rw [halfLineEnergyENN_def]
          exact lintegral_mono_set (Ioi_subset_Ioi ha.le)
        rw [halfLineEnergyENN_split_Ioo' ha V, halfLineEnergyENN_split_Ioo' ha _, htail_eq,
          ENNReal.add_le_add_iff_right htail_fin] at hle
        have hint_Vt : IntegrableOn (halfLineDensity (fun x ↦ V x + t * w x)) (Ioo 0 a) := by
          have hae_deriv : deriv (fun x ↦ V x + t * w x) =ᵐ[μ]
              fun x ↦ deriv V x + t * deriv w x := by
            rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
            filter_upwards [hd_ac] with x hxV hxmem
            have hmem : x ∈ uIoc (0 : ℝ) a := by
              rw [uIoc_of_le ha.le]; exact ⟨hxmem.1, hxmem.2.le⟩
            exact ((hxV hmem).add (((hw1.differentiable (by decide) x).hasDerivAt).const_mul
              t)).deriv
          have hd_mem : MemLp (fun x ↦ deriv V x + t * deriv w x) 2 μ := by
            have hdw_mem : MemLp (deriv w) 2 μ := by
              rw [memLp_two_iff_integrable_sq hdw_cont.aestronglyMeasurable]
              exact (hdw_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
            exact hmem_V.add (hdw_mem.const_smul t)
          have hkin_int : IntegrableOn (fun x ↦ (deriv V x + t * deriv w x) ^ 2 / extC x ^ 2)
              (Ioo 0 a) := by
            have hC_inv_cont : Continuous (fun x ↦ (extC x ^ 2)⁻¹) :=
              (continuous_extC.pow 2).inv₀ fun x ↦ pow_ne_zero 2 (extC_pos x).ne'
            have hCinv : MemLp (fun x ↦ (deriv V x + t * deriv w x) / extC x ^ 2) 2 μ := by
              refine hd_mem.of_le_mul (c := (1 : ℝ))
                ((hd_mem.aestronglyMeasurable.mul hC_inv_cont.aestronglyMeasurable).congr
                  (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
                (Eventually.of_forall fun x ↦ ?_)
              rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (extC_pos x)), one_mul]
              exact div_le_self (abs_nonneg _) (by nlinarith [one_le_extC x])
            exact (hd_mem.integrable_mul hCinv).congr
              (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
          have hpot_int : IntegrableOn (fun x ↦ ((V x + t * w x) ^ 2 - 1) ^ 2 /
              (2 * extC x ^ 2)) (Ioo 0 a) := by
            have hc : ContinuousOn (fun x ↦ ((V x + t * w x) ^ 2 - 1) ^ 2 /
                (2 * extC x ^ 2)) (Icc 0 a) :=
              ((((hV_Icc.add (continuousOn_const.mul hw_cont.continuousOn)).pow 2).sub
                continuousOn_const).pow 2).div (continuousOn_const.mul
                (continuous_extC.continuousOn.pow 2)) fun x _ ↦ by
                  have := extC_pos x; positivity
            exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          refine (hkin_int.fun_add hpot_int).congr ?_
          rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae_deriv ⊢
          filter_upwards [hae_deriv] with x hx hxmem
          rw [halfLineDensity_apply, hx hxmem]; ring
        have hint_V0 : IntegrableOn (halfLineDensity V) (Ioo 0 a) :=
          hint_V.mono_set Ioo_subset_Ioi_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_V0
            (Eventually.of_forall (halfLineDensity_nonneg V)),
          ← ofReal_integral_eq_lintegral_ofReal hint_Vt
            (Eventually.of_forall (halfLineDensity_nonneg _)),
          ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo
            fun _ _ ↦ halfLineDensity_nonneg _ _)] at hle
        rw [partialHalfLineEnergy_def, partialHalfLineEnergy_def]
        exact hle
      let f₀ : ℝ → ℝ := fun x ↦ (deriv V x ^ 2 + (V x ^ 2 - 1) ^ 2 / 2) / extC x ^ 2
      let f₁ : ℝ → ℝ := fun x ↦ 2 * ((deriv V x * deriv w x + (V x ^ 2 - 1) * V x * w x) /
        extC x ^ 2)
      let f₂ : ℝ → ℝ := fun x ↦ (deriv w x ^ 2 + (3 * V x ^ 2 - 1) * w x ^ 2) / extC x ^ 2
      let f₃ : ℝ → ℝ := fun x ↦ 2 * V x * w x ^ 3 / extC x ^ 2
      let f₄ : ℝ → ℝ := fun x ↦ (w x ^ 4 / 2) / extC x ^ 2
      have hdiv : ∀ {G : ℝ → ℝ}, ContinuousOn G (Icc 0 a) →
          IntegrableOn (fun x ↦ G x / extC x ^ 2) (Ioo 0 a) := fun hG ↦
        (hG.div (continuous_extC.continuousOn.pow 2) fun x _ ↦
          pow_ne_zero 2 (extC_pos x).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hf₀ : IntegrableOn f₀ (Ioo 0 a) :=
        (hint_V.mono_set Ioo_subset_Ioi_self).congr_fun
          (fun _ _ ↦ halfLineDensity_apply V _) measurableSet_Ioo
      have hf₁ : IntegrableOn f₁ (Ioo 0 a) := by
        have hc : ContinuousOn (fun x ↦ deriv w x / extC x ^ 2) (Icc 0 a) :=
          hdw_cont.continuousOn.div (continuous_extC.continuousOn.pow 2) fun x _ ↦
            pow_ne_zero 2 (extC_pos x).ne'
        have hmem_rhs : MemLp (fun x ↦ deriv w x / extC x ^ 2) 2 μ := by
          rw [memLp_two_iff_integrable_sq
            ((hc.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)]
          exact (hc.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hpot : ContinuousOn (fun x ↦ (V x ^ 2 - 1) * V x * w x) (Icc 0 a) :=
          (((hV_Icc.pow 2).sub continuousOn_const).mul hV_Icc).mul hw_cont.continuousOn
        exact (((hmem_V.integrable_mul hmem_rhs).add (hdiv hpot)).const_mul 2).congr
          (Eventually.of_forall fun _ ↦ by dsimp [f₁, Pi.add_apply]; ring)
      have hf₂ : IntegrableOn f₂ (Ioo 0 a) := hdiv <|
        (hdw_cont.continuousOn.pow 2).add
          (((continuousOn_const.mul (hV_Icc.pow 2)).sub continuousOn_const).mul
            (hw_cont.continuousOn.pow 2))
      have hf₃ : IntegrableOn f₃ (Ioo 0 a) := hdiv <|
        ((continuousOn_const.mul hV_Icc).mul (hw_cont.continuousOn.pow 3))
      have hf₄ : IntegrableOn f₄ (Ioo 0 a) := hdiv <| (hw_cont.continuousOn.pow 4).div_const 2
      let J₁ := ∫ x in Ioo 0 a, f₁ x
      let J₂ := ∫ x in Ioo 0 a, f₂ x
      let J₃ := ∫ x in Ioo 0 a, f₃ x
      let J₄ := ∫ x in Ioo 0 a, f₄ x
      have hval : (fun t : ℝ ↦ partialHalfLineEnergy a (fun x ↦ V x + t * w x)) = fun t ↦
          partialHalfLineEnergy a V + t * J₁ + t ^ 2 * J₂ + t ^ 3 * J₃ + t ^ 4 * J₄ :=
        funext fun t ↦ by
        have hae_w : ∀ᵐ x ∂μ, deriv (fun y ↦ V y + t * w y) x = deriv V x + t * deriv w x := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [hd_ac] with x hxV hxmem
          have hmem : x ∈ uIoc (0 : ℝ) a := by
            rw [uIoc_of_le ha.le]; exact ⟨hxmem.1, hxmem.2.le⟩
          exact ((hxV hmem).add (((hw1.differentiable (by decide) x).hasDerivAt).const_mul
            t)).deriv
        have hcongr : partialHalfLineEnergy a (fun x ↦ V x + t * w x) =
            ∫ x in Ioo 0 a, f₀ x + t * f₁ x + t ^ 2 * f₂ x + t ^ 3 * f₃ x + t ^ 4 * f₄ x := by
          rw [partialHalfLineEnergy_def]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          rw [ae_restrict_iff' measurableSet_Ioo] at hae_w
          filter_upwards [hae_w] with x hx hxmem
          rw [halfLineDensity_apply, hx hxmem]; dsimp [f₀, f₁, f₂, f₃, f₄]; ring
        have h12 : IntegrableOn (fun x ↦ f₀ x + t * f₁ x) (Ioo 0 a) := hf₀.add (hf₁.const_mul t)
        have h123 : IntegrableOn (fun x ↦ f₀ x + t * f₁ x + t ^ 2 * f₂ x) (Ioo 0 a) :=
          h12.add (hf₂.const_mul (t ^ 2))
        have h1234 : IntegrableOn (fun x ↦ f₀ x + t * f₁ x + t ^ 2 * f₂ x + t ^ 3 * f₃ x)
            (Ioo 0 a) := h123.add (hf₃.const_mul (t ^ 3))
        rw [hcongr, integral_add h1234 (hf₄.const_mul (t ^ 4)),
          integral_add h123 (hf₃.const_mul (t ^ 3)), integral_add h12 (hf₂.const_mul (t ^ 2)),
          integral_add hf₀ (hf₁.const_mul t)]
        simp only [integral_const_mul, partialHalfLineEnergy_def]
        rw [setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ halfLineDensity_apply V _]
      have h0_eq : (fun x ↦ V x + (0 : ℝ) * w x) = V := by ext x; simp
      have hloc_min : IsLocalMin (fun t : ℝ ↦
          partialHalfLineEnergy a V + t * J₁ + t ^ 2 * J₂ + t ^ 3 * J₃ + t ^ 4 * J₄) 0 := by
        rw [← hval]
        refine Filter.Eventually.of_forall fun t ↦ ?_
        dsimp only; rw [h0_eq]; exact hmin_t t
      have hderiv_p : HasDerivAt (fun t : ℝ ↦
          partialHalfLineEnergy a V + t * J₁ + t ^ 2 * J₂ + t ^ 3 * J₃ + t ^ 4 * J₄) J₁ 0 :=
        ((((((hasDerivAt_const 0 (partialHalfLineEnergy a V)).add
          ((hasDerivAt_id 0).mul_const J₁)).add (((hasDerivAt_id 0).pow 2).mul_const J₂)).add
          (((hasDerivAt_id 0).pow 3).mul_const J₃)).add
          (((hasDerivAt_id 0).pow 4).mul_const J₄)).congr_deriv (by simp))
      have hJ1 : J₁ = 0 := hloc_min.hasDerivAt_eq_zero hderiv_p
      rw [show J₁ = 2 * ∫ x in Ioo 0 a,
          (deriv V x * deriv w x + (V x ^ 2 - 1) * V x * w x) / extC x ^ 2 from
        integral_const_mul _ _] at hJ1
      linarith
    have hDBR : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ Ioo 0 a →
        ∫ x, deriv ψ x • (deriv V x / extC x ^ 2 + F x) = 0 := fun ψ hψ hψs ↦ by
      have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
      have hdw_cont : Continuous (deriv ψ) := hψ1.continuous_deriv le_rfl
      have hψ_cont : Continuous ψ := hψ.continuous
      have hzero : ∀ x ∉ Ioo 0 a, ψ x = 0 ∧ deriv ψ x = 0 := fun x hx ↦ by
        have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hψs h)
        exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq]; exact deriv_const x (0 : ℝ)⟩
      have hdψ_mem : MemLp (fun x ↦ deriv ψ x / extC x ^ 2) 2 μ := by
        have hc : Continuous (fun x ↦ deriv ψ x / extC x ^ 2) :=
          hdw_cont.div (continuous_extC.pow 2) fun x ↦ pow_ne_zero 2 (extC_pos x).ne'
        rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
        exact (hc.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hI1 : IntegrableOn (fun x ↦ deriv V x * deriv ψ x / extC x ^ 2) (Ioo 0 a) :=
        (hmem_V.integrable_mul hdψ_mem).congr
          (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
      have hI2 : IntegrableOn (fun x ↦ deriv ψ x * F x) (Ioo 0 a) :=
        (hdw_cont.continuousOn.mul hF_c1.continuous.continuousOn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hI_pot : IntegrableOn (fun x ↦ (V x ^ 2 - 1) * V x * ψ x / extC x ^ 2) (Ioo 0 a) := by
        have hc : ContinuousOn (fun x ↦ (V x ^ 2 - 1) * V x * ψ x / extC x ^ 2) (Icc 0 a) :=
          ((((hV_cont.mono Icc_subset_Ici_self).pow 2 |>.sub continuousOn_const).mul
            (hV_cont.mono Icc_subset_Ici_self)).mul hψ_cont.continuousOn).div
            (continuous_extC.continuousOn.pow 2) fun x _ ↦ pow_ne_zero 2 (extC_pos x).ne'
        exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ ↦ ((hψ1.differentiable one_ne_zero) x).hasDerivAt)
        (fun x _ ↦ hF_deriv x)
        (hdw_cont.intervalIntegrable 0 a)
        (hq_cont.intervalIntegrable 0 a)
      rw [(hzero a (by simp)).1, (hzero 0 (by simp)).1, zero_mul, zero_mul, sub_self, zero_sub]
        at hibp
      have h_eq0 : (∫ x in Ioo 0 a, (V x ^ 2 - 1) * V x * ψ x / extC x ^ 2) =
          -∫ x in Ioo 0 a, ψ x * q x := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        dsimp [q]; rw [hV_ext_eq x hx.1.le]; ring
      have h_eq1 : (∫ x in Ioo 0 a, (V x ^ 2 - 1) * V x * ψ x / extC x ^ 2) =
          ∫ x in Ioo 0 a, deriv ψ x * F x := by
        rw [h_eq0, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le,
          hibp, neg_neg, intervalIntegral.integral_of_le ha.le,
          setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      have hIoo_0 : ∫ x in Ioo 0 a, deriv ψ x • (deriv V x / extC x ^ 2 + F x) = 0 := by
        rw [show (fun x ↦ deriv ψ x • (deriv V x / extC x ^ 2 + F x)) =
            fun x ↦ deriv V x * deriv ψ x / extC x ^ 2 + deriv ψ x * F x from
            funext fun _ ↦ by simp only [smul_eq_mul]; ring,
          integral_add hI1 hI2, ← h_eq1]
        have heq_w : (∫ x in Ioo 0 a, deriv V x * deriv ψ x / extC x ^ 2) +
            ∫ x in Ioo 0 a, (V x ^ 2 - 1) * V x * ψ x / extC x ^ 2 =
            ∫ x in Ioo 0 a, (deriv V x * deriv ψ x + (V x ^ 2 - 1) * V x * ψ x) /
              extC x ^ 2 := by
          rw [← integral_add hI1 hI_pot]
          exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
        rw [heq_w]; exact hEL_weak ψ hψ hψs
      rw [← hIoo_0, ← integral_indicator measurableSet_Ioo]; congr 1; ext x
      by_cases hx : x ∈ Ioo 0 a
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, (hzero x hx).2, zero_smul]
    have hloc_int : LocallyIntegrableOn (fun x ↦ deriv V x / extC x ^ 2 + F x) (Ioo 0 a) := by
      have h1 : IntegrableOn (fun x ↦ deriv V x / extC x ^ 2) (Ioo 0 a) := by
        have hCinv : MemLp (fun x ↦ (extC x ^ 2)⁻¹) 2 μ := by
          have hc : Continuous (fun x ↦ (extC x ^ 2)⁻¹) :=
            (continuous_extC.pow 2).inv₀ fun x ↦ pow_ne_zero 2 (extC_pos x).ne'
          rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
          exact (hc.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        exact (hmem_V.integrable_mul hCinv).congr
          (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])
      have h2 : IntegrableOn F (Ioo 0 a) :=
        hF_c1.continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      exact (h1.add h2).locallyIntegrableOn
    obtain ⟨c, hc⟩ := hloc_int.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hDBR
    refine ⟨c, fun x hx ↦ ?_⟩
    have hV0_x := ac_integral_eq_sub' ha.le (hloc a ha.le) hx
    rw [hV_adm.2.1, sub_zero] at hV0_x
    rw [← hV0_x]
    refine intervalIntegral.integral_congr_ae ?_
    have hc' : ∀ᵐ t ∂volume.restrict (Ioc 0 a), deriv V t / extC t ^ 2 + F t = c := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rw [ae_restrict_iff' measurableSet_Ioc] at hc'
    filter_upwards [hc'] with t ht htmem
    have ht_Ioc : t ∈ Ioc 0 a := by
      rw [uIoc_of_le hx.1] at htmem
      exact ⟨htmem.1, htmem.2.trans hx.2⟩
    have heq_t : deriv V t / extC t ^ 2 = c - F t := by linarith [ht ht_Ioc]
    rw [← heq_t, div_mul_cancel₀ _ (pow_ne_zero 2 (extC_pos t).ne')]
  choose cSeq hcSeq using fun k : ℕ ↦ hEL_loc ((k : ℝ) + 1) (by positivity)
  have hHk_c2 : ∀ k : ℕ,
      ContDiff ℝ 2 (fun y ↦ ∫ t in (0 : ℝ)..y, (cSeq k - F t) * extC t ^ 2) ∧
      ∀ y : ℝ, HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..z, (cSeq k - F t) * extC t ^ 2)
        ((cSeq k - F y) * extC y ^ 2) y := fun k ↦ by
    let G : ℝ → ℝ := fun t ↦ (cSeq k - F t) * extC t ^ 2
    have hG_c1 : ContDiff ℝ 1 G := (contDiff_const.sub hF_c1).mul ((contDiff_extC (n := 1)).pow 2)
    have hHk_d : ∀ y : ℝ, HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..z, G t) (G y) y := fun y ↦
      intervalIntegral.integral_hasDerivAt_right (hG_c1.continuous.intervalIntegrable 0 y)
        hG_c1.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hG_c1.continuous.continuousAt
    refine ⟨(contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
      ⟨fun y ↦ (hHk_d y).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩, hHk_d⟩
    rw [show deriv (fun z ↦ ∫ t in (0 : ℝ)..z, G t) = G from funext fun y ↦ (hHk_d y).deriv]
    exact hG_c1
  have hmem_Ico : ∀ (x b : ℝ), x < b → Icc 0 b ∈ nhdsWithin x (Ici 0) := fun x b hxb ↦
    Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hxb))
      self_mem_nhdsWithin) fun _ hy ↦ ⟨hy.2, hy.1.le⟩
  have hV_c2 : ContDiffOn ℝ 2 V (Ici 0) := fun x (hx : 0 ≤ x) ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt x
    have hx_lt : x < (k : ℝ) + 1 := by linarith
    exact ((hHk_c2 k).1.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hmem_Ico x ((k : ℝ) + 1) hx_lt) fun y hy ↦ hcSeq k y hy)
      (hcSeq k x ⟨hx, hx_lt.le⟩)
  refine isHalfLineStaticSol_iff.mpr ⟨hV_c2, hV_adm.2.1, fun x (hx : 0 ≤ x) ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt x
  have hx_lt : x < (k : ℝ) + 1 := by linarith
  have heq_Ico : ∀ y ∈ Ico 0 ((k : ℝ) + 1), derivWithin V (Ici 0) y / extC y ^ 2 = cSeq k - F y :=
    fun y hy ↦ by
      have hd_V : HasDerivWithinAt V ((cSeq k - F y) * extC y ^ 2) (Ici 0) y :=
        ((hHk_c2 k).2 y).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
          (Filter.eventually_of_mem (hmem_Ico y ((k : ℝ) + 1) hy.2) fun z hz ↦ hcSeq k z hz) hy.1
      rw [hd_V.derivWithin (uniqueDiffOn_Ici 0 y hy.1),
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (extC_pos y).ne')]
  have hmem_x : Ico 0 ((k : ℝ) + 1) ∈ nhdsWithin x (Ici 0) :=
    Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hx_lt))
      self_mem_nhdsWithin) fun _ hy ↦ ⟨hy.2, hy.1⟩
  have hd_v : HasDerivWithinAt (fun y ↦ derivWithin V (Ici 0) y / extC y ^ 2) (-q x) (Ici 0) x :=
    (((hasDerivAt_const x (cSeq k)).sub (hF_deriv x)).congr_deriv
      (by ring)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Filter.eventually_of_mem hmem_x heq_Ico) hx
  rw [hd_v.derivWithin (uniqueDiffOn_Ici 0 x hx)]
  dsimp [q]; rw [hV_ext_eq x hx]; ring

/-- Unconditional global minimizer uniqueness on `[0, ∞)`: any `IsAdmHalfLine` configuration `W`
attaining `I₀ = halfLineInfENN` equals `extW1(x) = tanh(x / 2)` at every `x ≥ 0`. -/
theorem eqOn_extW1_of_isAdmHalfLine_minimizer {W : ℝ → ℝ} (hW : IsAdmHalfLine W)
    (hmin : halfLineEnergyENN W = halfLineInfENN) : EqOn W extW1 (Ici 0) := by
  have hW_adm := isAdmHalfLine_iff.mp hW
  have h_abs : ∀ x ∈ Ici (0 : ℝ), |W x| ≤ 1 := abs_le_one_of_isAdmHalfLine_minimizer hW hmin
  let V := clampUnitHalfLine W
  have hV_eq : ∀ x ∈ Ici (0 : ℝ), V x = |W x| := fun x hx ↦ by
    dsimp [V]; rw [clampUnitHalfLine_apply, min_eq_right (h_abs x hx)]
  have hV_adm : IsAdmHalfLine V := isAdmHalfLine_clampUnitHalfLine hW
  have hV_min : halfLineEnergyENN V = halfLineInfENN :=
    le_antisymm ((halfLineEnergyENN_clampUnitHalfLine_le hW_adm.1).trans_eq hmin)
      (halfLineInfENN_def ▸ sInf_le ⟨V, hV_adm, rfl⟩)
  have hV_sol : IsHalfLineStaticSol V :=
    isHalfLineStaticSol_of_isAdmHalfLine_minimizer hV_adm hV_min
  have hV_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ V x := fun x _ ↦ (clampUnitHalfLine_mem_Icc W x).1
  have hV_ne : ∃ x ∈ Ioi (0 : ℝ), V x ≠ 0 := by
    obtain ⟨x, hx⟩ := eventually_atTop.mp
      ((isAdmHalfLine_iff.mp hV_adm).2.2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    exact ⟨max x 1, mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_right x 1)),
      by linarith [hx (max x 1) (le_max_left x 1)]⟩
  have hV_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < V x := fun x hx ↦ by
    rw [← (isHalfLineStaticSol_iff.mp hV_sol).2.1]
    exact hV_sol.strictMonoOn hV_nn hV_ne (mem_Ici.mpr le_rfl) hx.le hx
  have hW_ne : ∀ x ∈ Ioi (0 : ℝ), W x ≠ 0 := fun x hx ↦ by
    have hpos := hV_pos x hx
    rw [hV_eq x hx.le] at hpos
    exact abs_pos.mp hpos
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (hW_adm.2.2.eventually (Ioi_mem_nhds
    (by norm_num : (0 : ℝ) < 1)))
  let y₁ := max x₁ 1
  have hy₁_pos : 0 < y₁ := by positivity
  have hWy₁_pos : 0 < W y₁ := hx₁ y₁ (le_max_left x₁ 1)
  have hW_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x := fun x hx ↦ by
    by_contra hle; rw [not_lt] at hle
    rcases lt_trichotomy x y₁ with hxy | rfl | hyx
    · have hW_cont_Icc : ContinuousOn W (Icc x y₁) :=
        hW_adm.1.continuousOn.mono fun z hz ↦ hx.le.trans hz.1
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxy.le hW_cont_Icc ⟨hle, hWy₁_pos.le⟩
      exact hW_ne z (hx.trans_le hz.1) hz0
    · linarith
    · have hW_cont_Icc : ContinuousOn W (Icc y₁ x) :=
        hW_adm.1.continuousOn.mono fun z hz ↦ hy₁_pos.le.trans hz.1
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hyx.le hW_cont_Icc ⟨hle, hWy₁_pos.le⟩
      exact hW_ne z (hy₁_pos.trans_le hz.1) hz0
  have hV_ext := hV_sol.eqOn_extW1_of_pos hV_pos
  intro x hx
  rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
  · rw [hW_adm.2.1, extW1_zero]
  · calc W x = |W x| := (abs_of_pos (hW_pos x hx_pos)).symm
      _ = V x := (hV_eq x hx).symm
      _ = extW1 x := hV_ext hx

/-- Unconditional global minimizer uniqueness on `ℝ` (Section 4, `(4.7)` and Section 5, `(5.15)`):
any `IsAdmEta0` configuration `W` attaining `η₀ = eta0InfENN` equals `extW1(x) = tanh(x / 2)`
everywhere on `ℝ`. -/
theorem eq_extW1_of_isAdmEta0_minimizer {W : ℝ → ℝ} (hW : IsAdmEta0 W)
    (hmin : extStaticEnergyENN W = eta0InfENN) : W = extW1 := by
  have hW1_adm := hW.isAdmHalfLine
  have hW2_adm := hW.isAdmHalfLine_neg_comp_neg
  have h1_ge : halfLineInfENN ≤ halfLineEnergyENN W :=
    halfLineInfENN_def ▸ sInf_le ⟨W, hW1_adm, rfl⟩
  have h2_ge : halfLineInfENN ≤ halfLineEnergyENN (fun x ↦ -W (-x)) :=
    halfLineInfENN_def ▸ sInf_le ⟨_, hW2_adm, rfl⟩
  have hsum : halfLineEnergyENN W + halfLineEnergyENN (fun x ↦ -W (-x)) =
      halfLineInfENN + halfLineInfENN := by
    have hmul : ENNReal.ofReal Real.pi *
        (halfLineEnergyENN W + halfLineEnergyENN (fun x ↦ -W (-x))) =
        ENNReal.ofReal Real.pi * (halfLineInfENN + halfLineInfENN) := by
      rw [← extStaticEnergyENN_eq_pi_mul_add, hmin, eta0InfENN_eq_eight_pi_div_five,
        halfLineInfENN_eq_four_fifths, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi)]
      congr 1; ring
    have hpi_ne0 : ENNReal.ofReal Real.pi ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos
    exact (ENNReal.mul_right_inj hpi_ne0 ENNReal.ofReal_ne_top).mp hmul
  have hinf_nt : halfLineInfENN ≠ ⊤ := by
    rw [halfLineInfENN_eq_four_fifths]; exact ENNReal.ofReal_ne_top
  have h1_min : halfLineEnergyENN W = halfLineInfENN := by
    refine le_antisymm ?_ h1_ge
    by_contra hnot; rw [not_le] at hnot
    have hlt := add_le_add_right h2_ge (halfLineEnergyENN W)
    have hlt2 := ENNReal.add_lt_add_right hinf_nt hnot
    exact absurd (hlt2.trans_le (hlt.trans_eq hsum)) (lt_irrefl _)
  have h2_min : halfLineEnergyENN (fun x ↦ -W (-x)) = halfLineInfENN := by
    refine le_antisymm ?_ h2_ge
    by_contra hnot; rw [not_le] at hnot
    have hlt := add_le_add_left h1_ge (halfLineEnergyENN (fun x ↦ -W (-x)))
    have hlt2 := ENNReal.add_lt_add_left hinf_nt hnot
    exact absurd (hlt2.trans_le (hlt.trans_eq hsum)) (lt_irrefl _)
  have heq1 := eqOn_extW1_of_isAdmHalfLine_minimizer hW1_adm h1_min
  have heq2 := eqOn_extW1_of_isAdmHalfLine_minimizer hW2_adm h2_min
  ext x
  rcases le_total 0 x with hx | hx
  · exact heq1 hx
  · have hmx := heq2 (neg_nonneg.mpr hx)
    dsimp only at hmx
    rw [neg_neg, extW1_neg] at hmx
    linarith

/-- Existence and uniqueness of the pinned domain-wall energy minimizer `W₁` for `(4.7)`. -/
theorem existsUnique_isAdmEta0_minimizer :
    ∃! W : ℝ → ℝ, IsAdmEta0 W ∧ extStaticEnergyENN W = eta0InfENN :=
  ⟨extW1, isMinOn_extStaticEnergyENN_extW1, fun _ h ↦ eq_extW1_of_isAdmEta0_minimizer h.1 h.2⟩

/-- Real-valued existence and uniqueness of the pinned domain-wall energy minimizer `W₁` with
explicit integrability guard against Bochner totalization. -/
theorem existsUnique_isAdmEta0_real_minimizer :
    ∃! W : ℝ → ℝ, IsAdmEta0 W ∧ Integrable (extEnergyDensity W) ∧ extStaticEnergy W = eta0Inf := by
  refine ⟨extW1, ⟨isAdmEta0_extW1, integrable_extEnergyDensity_extW1,
      extStaticEnergy_extW1.trans eta0Inf_eq_eight_pi_div_five.symm⟩, fun W ⟨hW, hInt, hE⟩ ↦ ?_⟩
  refine eq_extW1_of_isAdmEta0_minimizer hW ?_
  rw [extStaticEnergyENN_eq_ofReal hInt, hE, eta0Inf_eq_eight_pi_div_five,
    eta0InfENN_eq_eight_pi_div_five]

/-- Strict separation between the pinned global minimum `η₀ = E(W₁) = 8π / 5` and the canonical
trial critical point `E(W₂)` (Section 5). -/
theorem eta0Inf_lt_extStaticEnergy_extW2 : eta0Inf < extStaticEnergy extW2 := by
  rw [eta0Inf_eq_eight_pi_div_five]
  exact eight_pi_div_five_lt_extStaticEnergy_extW2

end GlobalMinimizerUniqueness

end Papers.arxiv_2012_12452
