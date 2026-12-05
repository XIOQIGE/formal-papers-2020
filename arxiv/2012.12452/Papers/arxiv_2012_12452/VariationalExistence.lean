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

public import Papers.arxiv_2012_12452.ExactExteriorSolutions

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Variational Existence of the Exterior Energy-Minimizing Monopole

Direct-method existence proof for the pinned domain-wall minimization problem `η₀` via half-line
symmetry reduction `I₀`, local `[0, a]` minimization in `L²((0, a))`, diagonal weak/uniform
compactness extraction, du Bois–Reymond `C²` elliptic regularity, strict monotonicity, asymptotic
normalization `W(∞) = 1`, and odd extension to `ℝ` under standard Lean axioms.

## Main declarations
`oddExtend`, `oddExtend_of_nonneg`, `oddExtend_of_nonpos`, `oddExtend_zero`, `oddExtend_neg`,
`IsAdmEta0.isAdmHalfLine`, `IsAdmEta0.isAdmHalfLine_neg_comp_neg`,
`extStaticEnergyENN_eq_pi_mul_add`, `isAdmEta0_oddExtend`, `extStaticEnergyENN_oddExtend`,
`eta0InfENN_eq_two_pi_mul_halfLineInfENN`, `eta0Inf_eq_two_pi_mul_halfLineInf`,
`halfLineInfENN_le_four_fifths`, `halfLineInf_le_four_fifths`, `clampUnitHalfLine`,
`clampUnitHalfLine_mem_Icc`, `isAdmHalfLine_clampUnitHalfLine`,
`halfLineEnergyENN_clampUnitHalfLine_le`, `exists_partial_minimizer_halfLine`,
`exists_weak_limit_halfLineSol`.

## Source correspondence
`black-hole-ym.tex` (`arXiv:2012.12452v2`): Section 5, Eqs. `(5.1)–(5.11)`.
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

/-! ### Private Integral, Absolute Continuity, and Clamp Helpers -/
section PrivateHelpers

private theorem extC_le_extC {x a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) : extC x ≤ extC a := by
  rw [extC_def, extC_def, Real.cosh_le_cosh, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)]
  linarith

private theorem continuous_extC : Continuous extC := (contDiff_extC (n := 0)).continuous

private theorem ac_integral_eq_sub {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (ht : t ∈ Icc a b) :
    ∫ s in a..t, deriv f s = f t - f a :=
  (hf.mono (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht))).integral_deriv_eq_sub

private theorem ac_of_eqOn_integral {f g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (heq : ∀ t ∈ Icc a b, f t = c + ∫ s in a..t, g s) :
    AbsolutelyContinuousOnInterval f a b :=
  (((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)).add
    (hg.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦
      (heq t (uIcc_of_le hab ▸ ht)).symm

private theorem ac_neg_comp_neg {W : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hW : AbsolutelyContinuousOnInterval W (-b) (-a)) :
    AbsolutelyContinuousOnInterval (fun y ↦ -W (-y)) a b := by
  have hba : -b ≤ -a := neg_le_neg hab
  have hint0 := hW.intervalIntegrable_deriv_of_finiteDimensional
  have hint : IntervalIntegrable (fun u ↦ deriv W (-u)) volume a b := by
    refine ((hint0.comp_mul_left (c := (-1 : ℝ))).congr (fun u _ ↦ by ring_nf)).mono_set ?_
    simp only [div_neg, div_one, neg_neg]
    exact uIcc_subset_uIcc right_mem_uIcc left_mem_uIcc
  refine ac_of_eqOn_integral (c := -W (-a)) hab hint fun t ht ↦ ?_
  have hmt : -t ∈ Icc (-b) (-a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hma : -a ∈ Icc (-b) (-a) := ⟨by linarith, le_rfl⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint0.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hba ▸ hmt)))
    (hint0.mono_set (uIcc_subset_uIcc (uIcc_of_le hba ▸ hmt) right_mem_uIcc))
  have h1 := ac_integral_eq_sub hba hW hmt
  have h2 := ac_integral_eq_sub hba hW hma
  rw [show ∫ u in a..t, deriv W (-u) = ∫ s in (-t)..(-a), deriv W s by simp]; linarith

private theorem deriv_neg_comp_neg (W : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ -W (-y)) x = deriv W (-x) := by
  rw [show deriv (fun y ↦ -W (-y)) x = -deriv (fun y ↦ W (-y)) x from deriv.neg,
    deriv_comp_neg W x, neg_neg]

private theorem deriv_eqOn_of_eqOn_Ioo {f g : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hfg : EqOn f g (Ioo a b)) : deriv f x = deriv g x :=
  (hfg.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)).deriv_eq

private theorem deriv_eqOn_of_eqOn_Ioi {f g : ℝ → ℝ} {a x : ℝ} (hx : a < x)
    (hfg : EqOn f g (Ioi a)) : deriv f x = deriv g x :=
  (hfg.eventuallyEq_of_mem (Ioi_mem_nhds hx)).deriv_eq

private noncomputable def clampUnitFn (t : ℝ) : ℝ := min 1 |t|

private theorem clampUnitFn_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    clampUnitFn t = t := by rw [clampUnitFn, abs_of_nonneg ht.1, min_eq_right ht.2]

private theorem lipschitzWith_clampUnitFn : LipschitzWith 1 clampUnitFn := by
  have h1 : LipschitzWith 1 (fun _ : ℝ ↦ (1 : ℝ)) :=
    (LipschitzWith.const (1 : ℝ)).weaken zero_le_one
  have h2 : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub u v
  have h3 := h1.min h2; rwa [max_self] at h3

private theorem one_sub_clampUnitFn_sq_le (t : ℝ) :
    (clampUnitFn t ^ 2 - 1) ^ 2 ≤ (t ^ 2 - 1) ^ 2 := by
  by_cases ht : |t| ≤ 1
  · change (min 1 |t| ^ 2 - 1) ^ 2 ≤ (t ^ 2 - 1) ^ 2; rw [min_eq_right ht, sq_abs]
  · change (min 1 |t| ^ 2 - 1) ^ 2 ≤ (t ^ 2 - 1) ^ 2
    rw [min_eq_left (le_of_not_ge ht), one_pow, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _

end PrivateHelpers

/-! ### 1. Odd Reflection, Symmetry Reduction `(5.1)`, and Trial Upper Bound `(5.10)` -/
section SymmetryReduction

/-- Odd extension of a half-line profile `W` from `[0, ∞)` to `ℝ`. -/
noncomputable def oddExtend (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then W x else -W (-x)

theorem oddExtend_def (W : ℝ → ℝ) :
    oddExtend W = fun x ↦ if 0 ≤ x then W x else -W (-x) := by rfl

@[simp, grind =] theorem oddExtend_apply (W : ℝ → ℝ) (x : ℝ) :
    oddExtend W x = if 0 ≤ x then W x else -W (-x) := by rfl

/-- On `[0, ∞)`, `oddExtend W` agrees with `W`. -/
theorem oddExtend_of_nonneg (W : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : oddExtend W x = W x := by
  simp [oddExtend_apply, hx]

/-- On `(-∞, 0]`, `oddExtend W x = -W (-x)` whenever `W 0 = 0`. -/
theorem oddExtend_of_nonpos {W : ℝ → ℝ} (h0 : W 0 = 0) {x : ℝ} (hx : x ≤ 0) :
    oddExtend W x = -W (-x) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [oddExtend_apply, h0]
  · simp [oddExtend_apply, not_le.mpr hlt]

/-- Origin value `(oddExtend W) 0 = W 0`. -/
theorem oddExtend_zero (W : ℝ → ℝ) : oddExtend W 0 = W 0 := by simp [oddExtend_apply]

/-- Odd symmetry `oddExtend W (-x) = -oddExtend W x` whenever `W 0 = 0`. -/
theorem oddExtend_neg {W : ℝ → ℝ} (h0 : W 0 = 0) (x : ℝ) :
    oddExtend W (-x) = -oddExtend W x := by
  rcases le_total 0 x with hx | hx
  · rw [oddExtend_of_nonneg W hx, oddExtend_of_nonpos h0 (neg_nonpos.mpr hx), neg_neg]
  · rw [oddExtend_of_nonpos h0 hx, oddExtend_of_nonneg W (neg_nonneg.mpr hx), neg_neg]

/-- Restriction of a pinned full-line admissible configuration to `[0, ∞)`. -/
theorem IsAdmEta0.isAdmHalfLine {W : ℝ → ℝ} (hW : IsAdmEta0 W) : IsAdmHalfLine W := by
  rw [isAdmEta0_iff] at hW
  exact isAdmHalfLine_iff.mpr
    ⟨isLocACOnIci_iff.mpr fun b hb ↦ isLocAC_iff.mp hW.1 0 b hb, hW.2.2.2, hW.2.2.1⟩

/-- Negated reflection `x ↦ -W (-x)` of a pinned full-line admissible configuration is also
admissible on `[0, ∞)`. -/
theorem IsAdmEta0.isAdmHalfLine_neg_comp_neg {W : ℝ → ℝ} (hW : IsAdmEta0 W) :
    IsAdmHalfLine (fun x ↦ -W (-x)) := by
  rw [isAdmEta0_iff] at hW
  refine isAdmHalfLine_iff.mpr ⟨isLocACOnIci_iff.mpr fun b hb ↦ ?_, by simp [hW.2.2.2], ?_⟩
  · exact ac_neg_comp_neg hb (by simpa using isLocAC_iff.mp hW.1 (-b) 0 (by linarith))
  · simpa using (hW.2.1.comp tendsto_neg_atTop_atBot).neg

/-- Exact symmetry decomposition `(5.1)` of total exterior energy into right and reflected left
half-line contributions:
`E(W) = π (I(W) + I(x ↦ -W (-x)))`. -/
theorem extStaticEnergyENN_eq_pi_mul_add (W : ℝ → ℝ) :
    extStaticEnergyENN W =
      ENNReal.ofReal Real.pi * (halfLineEnergyENN W + halfLineEnergyENN (fun x ↦ -W (-x))) := by
  have hsplit : (∫⁻ x : ℝ, ENNReal.ofReal (extEnergyDensity W x)) =
      (∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (extEnergyDensity W x)) +
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (extEnergyDensity W x) := by
    rw [← setLIntegral_univ, ← Iic_union_Ioi,
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl),
      setLIntegral_congr Iio_ae_eq_Iic.symm]
  have hrefl : (∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (extEnergyDensity W x)) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (halfLineDensity (fun y ↦ -W (-y)) x / 2) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ ENNReal.ofReal (extEnergyDensity W x))
      (Iio 0)
    change (∫⁻ a in Neg.neg ⁻¹' Iio (0 : ℝ), ENNReal.ofReal (extEnergyDensity W (-a))) = _ at hmp
    rw [show (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi 0 by ext x; simp] at hmp
    rw [← hmp]; refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [extEnergyDensity_apply, halfLineDensity_apply, deriv_neg_comp_neg, extC_neg]; congr 1; ring
  have hhalf : ∀ g : ℝ → ℝ, (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (halfLineDensity g x / 2)) =
      ENNReal.ofReal (1 / 2) * halfLineEnergyENN g := fun g ↦ by
    rw [halfLineEnergyENN_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; ring
  have hpos : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (extEnergyDensity W x)) =
      ENNReal.ofReal (1 / 2) * halfLineEnergyENN W := by
    rw [← hhalf W]; refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [halfLineDensity_eq_two_mul_extEnergyDensity]; congr 1; ring
  have hpi2 : ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; congr 1; ring
  rw [extStaticEnergyENN_def, hsplit, hrefl, hhalf, hpos, ← mul_add,
    add_comm (halfLineEnergyENN (fun y ↦ -W (-y))), ← mul_assoc, hpi2]

/-- Extending any `IsAdmHalfLine` configuration oddly produces an `IsAdmEta0` configuration. -/
theorem isAdmEta0_oddExtend {W : ℝ → ℝ} (hW : IsAdmHalfLine W) : IsAdmEta0 (oddExtend W) := by
  rw [isAdmHalfLine_iff] at hW; have hloc := isLocACOnIci_iff.mp hW.1
  refine isAdmEta0_iff.mpr
    ⟨isLocAC_iff.mpr fun a b hab ↦ ?_, ?_, ?_, by rw [oddExtend_zero, hW.2.1]⟩
  · let R : ℝ := max (max (-a) b) 0; have hR0 : 0 ≤ R := le_max_right _ _
    have hac_pos : AbsolutelyContinuousOnInterval (oddExtend W) 0 R :=
      (hloc R hR0).congr fun t ht ↦ (oddExtend_of_nonneg W (uIcc_of_le hR0 ▸ ht).1).symm
    have hac_neg : AbsolutelyContinuousOnInterval (oddExtend W) (-R) 0 :=
      (ac_neg_comp_neg (neg_nonpos.mpr hR0) (by simpa using hloc R hR0)).congr fun t ht ↦
        (oddExtend_of_nonpos hW.2.1 (uIcc_of_le (neg_nonpos.mpr hR0) ▸ ht).2).symm
    exact ((TauCeti.absolutelyContinuousOnInterval_iff_and
      (mem_uIcc_of_le (neg_nonpos.mpr hR0) hR0)).mpr ⟨hac_neg, hac_pos⟩).mono
      (uIcc_of_le hab ▸ uIcc_of_le (by linarith : -R ≤ R) ▸ Icc_subset_Icc
        (by linarith [le_trans (le_max_left (-a) b) (le_max_left _ (0 : ℝ))])
        (le_trans (le_max_right (-a) b) (le_max_left _ (0 : ℝ))))
  · exact (hW.2.2.comp tendsto_neg_atBot_atTop).neg.congr'
      ((eventually_lt_atBot (0 : ℝ)).mono fun x hx ↦ (oddExtend_of_nonpos hW.2.1 hx.le).symm)
  · exact hW.2.2.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ (oddExtend_of_nonneg W hx).symm)

/-- Total exterior energy of the odd extension equals `2π I(W)`. -/
theorem extStaticEnergyENN_oddExtend {W : ℝ → ℝ} (h0 : W 0 = 0) :
    extStaticEnergyENN (oddExtend W) = ENNReal.ofReal (2 * Real.pi) * halfLineEnergyENN W := by
  have h1 : halfLineEnergyENN (oddExtend W) = halfLineEnergyENN W := by
    rw [halfLineEnergyENN_def, halfLineEnergyENN_def]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [halfLineDensity_apply, halfLineDensity_apply, oddExtend_of_nonneg W hx.le,
      deriv_eqOn_of_eqOn_Ioi hx (fun y hy ↦ oddExtend_of_nonneg W hy.le)]
  have h2 : halfLineEnergyENN (fun x ↦ -oddExtend W (-x)) = halfLineEnergyENN W := by
    rw [halfLineEnergyENN_def, halfLineEnergyENN_def]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have heq : EqOn (fun y ↦ -oddExtend W (-y)) W (Ioi 0) := fun y hy ↦ by
      dsimp only; rw [oddExtend_neg h0 y, neg_neg, oddExtend_of_nonneg W hy.le]
    rw [halfLineDensity_apply, halfLineDensity_apply, show -oddExtend W (-x) = W x from heq hx,
      deriv_eqOn_of_eqOn_Ioi hx heq]
  have hpi2 : ENNReal.ofReal Real.pi * 2 = ENNReal.ofReal (2 * Real.pi) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi)]
    congr 1; ring
  rw [extStaticEnergyENN_eq_pi_mul_add, h1, h2, ← two_mul, ← mul_assoc, hpi2]

/-- Symmetry identity `(5.1)`: `η₀ = 2π I₀` in `ℝ≥0∞`. -/
theorem eta0InfENN_eq_two_pi_mul_halfLineInfENN :
    eta0InfENN = ENNReal.ofReal (2 * Real.pi) * halfLineInfENN := by
  have h2pi_pos : 0 < ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_pos.mpr (by positivity)
  have h2pi_ne_top : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · rw [mul_comm, ← ENNReal.div_le_iff h2pi_pos.ne' h2pi_ne_top, halfLineInfENN_def]
    refine le_sInf ?_; rintro _ ⟨W, hW, rfl⟩
    rw [ENNReal.div_le_iff h2pi_pos.ne' h2pi_ne_top, mul_comm,
      ← extStaticEnergyENN_oddExtend (isAdmHalfLine_iff.mp hW).2.1, eta0InfENN_def]
    exact sInf_le ⟨oddExtend W, isAdmEta0_oddExtend hW, rfl⟩
  · rw [eta0InfENN_def]; refine le_sInf ?_; rintro _ ⟨W, hW, rfl⟩
    have hW1 : halfLineInfENN ≤ halfLineEnergyENN W :=
      halfLineInfENN_def ▸ sInf_le ⟨W, hW.isAdmHalfLine, rfl⟩
    have hW2 : halfLineInfENN ≤ halfLineEnergyENN (fun x ↦ -W (-x)) :=
      halfLineInfENN_def ▸ sInf_le ⟨fun x ↦ -W (-x), hW.isAdmHalfLine_neg_comp_neg, rfl⟩
    have hpi : ENNReal.ofReal (2 * Real.pi) * halfLineInfENN =
        ENNReal.ofReal Real.pi * (halfLineInfENN + halfLineInfENN) := by
      rw [← two_mul, ← mul_assoc, show ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal Real.pi * 2 by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi)]
        congr 1; ring]
    rw [hpi, extStaticEnergyENN_eq_pi_mul_add]
    exact mul_le_mul_right (add_le_add hW1 hW2) _

/-- Real-valued symmetry identity `(5.1)`: `η₀ = 2π I₀`. -/
theorem eta0Inf_eq_two_pi_mul_halfLineInf : eta0Inf = 2 * Real.pi * halfLineInf := by
  rw [eta0Inf_def, halfLineInf_def, eta0InfENN_eq_two_pi_mul_halfLineInfENN,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Extended upper bound `(5.10)`: `I₀ ≤ 4 / 5`. -/
theorem halfLineInfENN_le_four_fifths : halfLineInfENN ≤ ENNReal.ofReal (4 / 5) := by
  rw [halfLineInfENN_def, ← halfLineEnergyENN_extW1]
  exact sInf_le ⟨extW1, isAdmHalfLine_extW1, rfl⟩

/-- Real-valued upper bound `(5.10)`: `I₀ ≤ 4 / 5`. -/
theorem halfLineInf_le_four_fifths : halfLineInf ≤ 4 / 5 := by
  rw [halfLineInf_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top halfLineInfENN_le_four_fifths).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

end SymmetryReduction

/-! ### 2. `[0, 1]` Truncation and Local Minimization on `[0, a]` `(5.2)–(5.4)` -/
section LocalMinimization

/-- Reflection-truncation `min 1 |W x|` mapping any half-line configuration into `[0, 1]`. -/
noncomputable def clampUnitHalfLine (W : ℝ → ℝ) (x : ℝ) : ℝ := clampUnitFn (W x)

theorem clampUnitHalfLine_def (W : ℝ → ℝ) :
    clampUnitHalfLine W = fun x ↦ min 1 |W x| := by rfl

@[simp, grind =] theorem clampUnitHalfLine_apply (W : ℝ → ℝ) (x : ℝ) :
    clampUnitHalfLine W x = min 1 |W x| := by rfl

/-- Values of `clampUnitHalfLine W` lie in `[0, 1]` everywhere. -/
theorem clampUnitHalfLine_mem_Icc (W : ℝ → ℝ) (x : ℝ) :
    clampUnitHalfLine W x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (abs_nonneg _), min_le_left 1 _⟩

private theorem ae_abs_deriv_clampUnitHalfLine_le {v : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hv : AbsolutelyContinuousOnInterval v 0 a) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) a), |deriv (clampUnitHalfLine v) x| ≤ |deriv v x| := by
  have hacC := lipschitzWith_clampUnitFn.comp_absolutelyContinuousOnInterval hv
  have hdV := hv.hasWeakLineDerivOn.ae_hasDerivAt
    ((uIcc_of_le ha ▸ hv.continuousOn).mono Ioo_subset_Icc_self) EventuallyEq.rfl ha
  have hdC := hacC.hasWeakLineDerivOn.ae_hasDerivAt
    ((uIcc_of_le ha ▸ hacC.continuousOn).mono Ioo_subset_Icc_self) EventuallyEq.rfl ha
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hdV, hdC] with x hxV hxC hxmem
  have hmem : x ∈ uIoc (0 : ℝ) a := by rw [uIoc_of_le ha]; exact ⟨hxmem.1, hxmem.2.le⟩
  change |deriv (clampUnitFn ∘ v) x| ≤ |deriv v x|
  refine le_of_tendsto_of_tendsto (hxC hmem).tendsto_slope_zero.abs
    (hxV hmem).tendsto_slope_zero.abs ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [Function.comp_def, smul_eq_mul, abs_mul, abs_inv]
  exact mul_le_mul_of_nonneg_left (by
    simpa [Real.dist_eq, one_mul] using
      lipschitzWith_clampUnitFn.dist_le_mul (v (x + t)) (v x)) (inv_nonneg.mpr (abs_nonneg t))

/-- Clamping preserves half-line admissibility. -/
theorem isAdmHalfLine_clampUnitHalfLine {W : ℝ → ℝ} (hW : IsAdmHalfLine W) :
    IsAdmHalfLine (clampUnitHalfLine W) := by
  rw [isAdmHalfLine_iff] at hW
  refine isAdmHalfLine_iff.mpr ⟨isLocACOnIci_iff.mpr fun b hb ↦
    lipschitzWith_clampUnitFn.comp_absolutelyContinuousOnInterval
      (isLocACOnIci_iff.mp hW.1 b hb), by simp [clampUnitHalfLine_apply, hW.2.1], ?_⟩
  change Tendsto (clampUnitFn ∘ W) atTop (𝓝 1)
  simpa [clampUnitFn] using (lipschitzWith_clampUnitFn.continuous.tendsto 1).comp hW.2.2

/-- Clamping does not increase `halfLineEnergyENN`. -/
theorem halfLineEnergyENN_clampUnitHalfLine_le {W : ℝ → ℝ} (hW : IsLocACOnIci W) :
    halfLineEnergyENN (clampUnitHalfLine W) ≤ halfLineEnergyENN W := by
  rw [isLocACOnIci_iff] at hW
  have hIoi : (Ioi (0 : ℝ)) = ⋃ k : ℕ, Ioo (0 : ℝ) (k + 1) := by
    ext x; exact ⟨fun hx ↦ let ⟨k, hk⟩ := exists_nat_gt x; mem_iUnion.mpr ⟨k, hx, by linarith⟩,
      fun hx ↦ (mem_iUnion.mp hx).choose_spec.1⟩
  have hae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      |deriv (clampUnitHalfLine W) x| ≤ |deriv W x| :=
    hIoi ▸ (ae_restrict_iUnion_iff (fun k : ℕ ↦ Ioo (0 : ℝ) (k + 1))
      (fun x ↦ |deriv (clampUnitHalfLine W) x| ≤ |deriv W x|)).mpr
      fun k ↦ ae_abs_deriv_clampUnitHalfLine_le (by positivity) (hW ((k : ℝ) + 1) (by positivity))
  rw [halfLineEnergyENN_def, halfLineEnergyENN_def]
  refine setLIntegral_mono_ae' measurableSet_Ioi ?_
  rw [ae_restrict_iff' measurableSet_Ioi] at hae; filter_upwards [hae] with x hx hmem
  refine ENNReal.ofReal_le_ofReal ?_
  rw [halfLineDensity_apply, halfLineDensity_apply]
  refine div_le_div_of_nonneg_right (add_le_add ?_
    (div_le_div_of_nonneg_right (one_sub_clampUnitFn_sq_le (W x)) (by norm_num))) (sq_nonneg _)
  rw [← sq_abs (deriv (clampUnitHalfLine W) x), ← sq_abs (deriv W x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx hmem) 2

private theorem memLp_div_extC_sq {a : ℝ} (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    MemLp (fun x ↦ g x / extC x ^ 2) 2 (volume.restrict (Ioo (0 : ℝ) a)) := by
  have hCinv : Continuous (fun x ↦ (extC x ^ 2)⁻¹) :=
    (continuous_extC.pow 2).inv₀ fun x ↦ pow_ne_zero 2 (extC_pos x).ne'
  refine (Lp.memLp g).of_le_mul (c := (1 : ℝ))
    (((Lp.aestronglyMeasurable g).mul hCinv.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (extC_pos x)), one_mul]
  exact div_le_self (norm_nonneg (g x)) (by nlinarith [one_le_extC x])

private noncomputable def intervalPrimitive {a : ℝ}
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, g t

private theorem integrableOn_of_continuousOn_Icc {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Icc 0 a)) : IntegrableOn f (Ioo 0 a) :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem nhdsWithin_Ici_mem_Icc {x b : ℝ} (hxb : x < b) :
    Icc 0 b ∈ nhdsWithin x (Ici 0) :=
  Filter.mem_of_superset
    (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hxb)) self_mem_nhdsWithin)
    fun _ hy ↦ ⟨hy.2, hy.1.le⟩

private theorem intervalIntegrable_coe_Lp {a : ℝ} (ha : 0 < a)
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    IntervalIntegrable (g : ℝ → ℝ) volume 0 a := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) a)) := ⟨by simp⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
    ((Lp.memLp g).integrable one_le_two)

private theorem memLp_intervalIndicator (a x : ℝ) :
    MemLp ((Ioo 0 x).indicator fun _ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) a)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) a)) := ⟨by simp⟩
  exact MemLp.of_bound (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Ioo 0 x <;> simp [ht])

private noncomputable def intervalIndicatorLp (a x : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a)) :=
  (memLp_intervalIndicator a x).toLp ((Ioo 0 x).indicator fun _ ↦ (1 : ℝ))

private theorem inner_intervalIndicatorLp {a x : ℝ}
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    inner ℝ g (intervalIndicatorLp a x) = ∫ t in Ioo 0 x ∩ Ioo 0 a, g t := by
  rw [intervalIndicatorLp, L2.inner_def]
  have h1 : (∫ t in Ioo (0 : ℝ) a,
      inner ℝ (g t) (((memLp_intervalIndicator a x).toLp
        ((Ioo 0 x).indicator fun _ ↦ (1 : ℝ))) t)) =
      ∫ t in Ioo (0 : ℝ) a, (Ioo 0 x).indicator g t := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_intervalIndicator a x)] with t ht
    rw [ht]; by_cases hts : t ∈ Ioo 0 x <;> simp [hts]
  rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]

private theorem norm_sq_intervalIndicatorLp (a x : ℝ) :
    ‖intervalIndicatorLp a x‖ ^ 2 = volume.real (Ioo 0 x ∩ Ioo 0 a) := by
  rw [← real_inner_self_eq_norm_sq, inner_intervalIndicatorLp]
  have hae := ae_restrict_of_ae_restrict_of_subset
    (inter_subset_right (s := Ioo 0 x) (t := Ioo 0 a))
    (MemLp.coeFn_toLp (memLp_intervalIndicator a x))
  rw [ae_restrict_iff' (measurableSet_Ioo.inter measurableSet_Ioo)] at hae
  dsimp only [intervalIndicatorLp]
  rw [setIntegral_congr_ae (measurableSet_Ioo.inter measurableSet_Ioo) hae,
    setIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Ioo)
      fun _ ht ↦ indicator_of_mem ht.1 _,
    setIntegral_const, smul_eq_mul, mul_one]

private theorem intervalPrimitive_eq_inner {a : ℝ}
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) {x : ℝ} (hx : x ∈ Icc 0 a) :
    intervalPrimitive g x = inner ℝ g (intervalIndicatorLp a x) := by
  rw [inner_intervalIndicatorLp g, inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hx.2),
    intervalPrimitive, intervalIntegral.integral_of_le hx.1,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private theorem tendsto_inner_of_tendsto_weak {a : ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ g)))
    (y : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    Tendsto (fun n ↦ inner ℝ (u n) y) atTop (𝓝 (inner ℝ g y)) := by
  let H := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))
  let ℓ : StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap y
  have heq : ∀ z : H, ((topDualPairing ℝ H).flip (toWeakSpace ℝ H z)) ℓ = inner ℝ z y :=
    fun z ↦ by change ℓ z = inner ℝ z y; simp [ℓ, real_inner_comm]
  rw [← heq g]
  exact ((WeakBilin.eval_continuous (topDualPairing ℝ H).flip ℓ).continuousAt.tendsto.comp
    hlim).congr fun n ↦ heq (u n)

private theorem tendsto_intervalPrimitive_of_tendsto_weak {a : ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ g)))
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    Tendsto (fun n ↦ intervalPrimitive (u n) x) atTop (𝓝 (intervalPrimitive g x)) := by
  simp_rw [intervalPrimitive_eq_inner _ hx]
  exact tendsto_inner_of_tendsto_weak hlim (intervalIndicatorLp a x)

private theorem intervalPrimitive_eq_of_ae {a : ℝ}
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) {f : ℝ → ℝ}
    (hae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) a)] f) :
    ∀ x ∈ Icc 0 a, intervalPrimitive g x = ∫ t in (0 : ℝ)..x, f t := fun x hx ↦ by
  rw [intervalPrimitive]; refine intervalIntegral.integral_congr_ae ?_
  have hae' : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 a)] f := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae'
  filter_upwards [hae'] with t ht htmem
  exact ht ⟨(uIoc_of_le hx.1 ▸ htmem).1, (uIoc_of_le hx.1 ▸ htmem).2.trans hx.2⟩

private noncomputable def partialFunctional (a : ℝ)
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) : ℝ :=
  ∫ x in Ioo (0 : ℝ) a, (g x ^ 2 + (intervalPrimitive g x ^ 2 - 1) ^ 2 / 2) / extC x ^ 2

private theorem continuousOn_intervalPrimitive {a : ℝ} (ha : 0 < a)
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    ContinuousOn (intervalPrimitive g) (Icc 0 a) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_coe_Lp ha g) (uIcc_of_le ha.le ▸ left_mem_Icc.mpr ha.le)
  rwa [uIcc_of_le ha.le] at h1

private theorem integrableOn_potential_partial {a : ℝ} (ha : 0 < a)
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    IntegrableOn (fun x ↦ (intervalPrimitive g x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2)) (Ioo 0 a) :=
  integrableOn_of_continuousOn_Icc (by
    have := continuousOn_intervalPrimitive ha g; have := continuous_extC
    fun_prop (disch := intro x _; have := extC_pos x; positivity))

private theorem integrableOn_sq_div_extC_sq {a : ℝ}
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    IntegrableOn (fun x ↦ g x ^ 2 / extC x ^ 2) (Ioo 0 a) :=
  ((Lp.memLp g).integrable_mul (memLp_div_extC_sq g)).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private theorem integrableOn_partialFunctional_integrand {a : ℝ} (ha : 0 < a)
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    IntegrableOn (fun x ↦ (g x ^ 2 + (intervalPrimitive g x ^ 2 - 1) ^ 2 / 2) / extC x ^ 2)
      (Ioo 0 a) :=
  ((integrableOn_sq_div_extC_sq g).add (integrableOn_potential_partial ha g)).congr
    (Eventually.of_forall fun x ↦ by
      change g x ^ 2 / extC x ^ 2 + (intervalPrimitive g x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2) = _
      ring)

private theorem lowerBound_partialFunctional {a : ℝ} (ha : 0 < a)
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    (extC a ^ 2)⁻¹ * ‖g‖ ^ 2 ≤ partialFunctional a g := by
  have hsq : (∫ x in Ioo (0 : ℝ) a, inner ℝ (g x) (g x)) = ∫ x in Ioo (0 : ℝ) a, g x ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])
  have hint_sq : IntegrableOn (fun x ↦ g x ^ 2) (Ioo 0 a) :=
    (Lp.memLp g).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  rw [partialFunctional, ← real_inner_self_eq_norm_sq, L2.inner_def, hsq, ← integral_const_mul]
  refine setIntegral_mono_on (hint_sq.const_mul _)
    (integrableOn_partialFunctional_integrand ha g) measurableSet_Ioo fun x hx ↦ ?_
  have hC_le : extC x ≤ extC a := extC_le_extC hx.1.le hx.2.le
  have hinv_le : (extC a ^ 2)⁻¹ ≤ (extC x ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos (extC_pos x)) (by nlinarith [extC_pos x, extC_pos a])
  calc (extC a ^ 2)⁻¹ * g x ^ 2 ≤ (extC x ^ 2)⁻¹ * g x ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    _ ≤ (g x ^ 2 + (intervalPrimitive g x ^ 2 - 1) ^ 2 / 2) / extC x ^ 2 := by
        have := extC_pos x; rw [div_eq_inv_mul, mul_add]
        exact le_add_of_nonneg_right (by positivity)

private theorem tendsto_partial_potential_of_tendsto_weak {a : ℝ} (ha : 0 < a)
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ g))) :
    Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) a, (intervalPrimitive (u n) x ^ 2 - 1) ^ 2 /
      (2 * extC x ^ 2)) atTop
      (𝓝 (∫ x in Ioo (0 : ℝ) a, (intervalPrimitive g x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2))) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM (u 0) (mem_range_self 0))
  let B : ℝ := ((M * Real.sqrt a) ^ 2 + 1) ^ 2 / 2
  have hP_bdd : ∀ n, ∀ x ∈ Ioo 0 a,
      |intervalPrimitive (u n) x| ≤ M * Real.sqrt a := fun n x hx ↦ by
    rw [intervalPrimitive_eq_inner (u n) (Ioo_subset_Icc_self hx)]
    have hsq : ‖intervalIndicatorLp a x‖ ^ 2 ≤ a := by
      rw [norm_sq_intervalIndicatorLp,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hx.2.le),
        Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx.1.le]; exact hx.2.le
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hM (u n) (mem_range_self n))
      (by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq)
      (norm_nonneg _) hM_nn)
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) a)) := ⟨by simp⟩
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun n ↦ (integrableOn_potential_partial ha (u n)).aestronglyMeasurable)
    (integrable_const B) (fun n ↦ ?_) ?_
  · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with x hx
    have hPx : intervalPrimitive (u n) x ^ 2 ≤ (M * Real.sqrt a) ^ 2 :=
      sq_abs (intervalPrimitive (u n) x) ▸ pow_le_pow_left₀ (abs_nonneg _) (hP_bdd n x hx) 2
    have hnum2 : (intervalPrimitive (u n) x ^ 2 - 1) ^ 2 ≤ ((M * Real.sqrt a) ^ 2 + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_one]; linarith)) 2
    have hC1 : 1 ≤ extC x ^ 2 := by nlinarith [one_le_extC x]
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := extC_pos x; positivity)]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith)).trans
      (div_le_div_of_nonneg_right hnum2 (by norm_num))
  · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with x hx
    exact (((((tendsto_intervalPrimitive_of_tendsto_weak hlim
      (Ioo_subset_Icc_self hx)).pow 2).sub tendsto_const_nhds).pow 2).div_const _)

private theorem partialFunctional_eventually_ge_of_tendsto_weak {a : ℝ} (ha : 0 < a)
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ g)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, partialFunctional a g - ε ≤ partialFunctional a (u n) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) a)
  let gC : Lp ℝ 2 μ := (memLp_div_extC_sq g).toLp (fun x ↦ g x / extC x ^ 2)
  have hinner_eq : ∀ f : Lp ℝ 2 μ,
      inner ℝ f gC = ∫ x in Ioo (0 : ℝ) a, f x * (g x / extC x ^ 2) := fun f ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_div_extC_sq g)] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hgg : (∫ x in Ioo (0 : ℝ) a, g x * (g x / extC x ^ 2)) =
      ∫ x in Ioo (0 : ℝ) a, g x ^ 2 / extC x ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hkin : ∀ n : ℕ, 2 * inner ℝ (u n) gC - inner ℝ g gC ≤
      ∫ x in Ioo (0 : ℝ) a, u n x ^ 2 / extC x ^ 2 := fun n ↦ by
    have hnn : 0 ≤ ∫ x in Ioo (0 : ℝ) a, (u n x - g x) ^ 2 / extC x ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun x _ ↦ by have := extC_pos x; positivity
    have h1 : IntegrableOn (fun x ↦ 2 * (u n x * (g x / extC x ^ 2))) (Ioo 0 a) :=
      ((Lp.memLp (u n)).integrable_mul (memLp_div_extC_sq g)).const_mul 2
    have hsub := integral_sub (integrableOn_sq_div_extC_sq (u n)) h1
    have hadd := integral_add ((integrableOn_sq_div_extC_sq (u n)).sub h1)
      (integrableOn_sq_div_extC_sq g)
    simp only [Pi.sub_apply] at hsub hadd
    rw [show (∫ x in Ioo (0 : ℝ) a, (u n x - g x) ^ 2 / extC x ^ 2) =
        ∫ x in Ioo 0 a, (u n x ^ 2 / extC x ^ 2 - 2 * (u n x * (g x / extC x ^ 2))) +
          g x ^ 2 / extC x ^ 2 from setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
      hadd, hsub, integral_const_mul] at hnn
    rw [hinner_eq (u n), hinner_eq g, hgg]; linarith
  have hev1 : ∀ᶠ n in atTop, inner ℝ g gC - ε / 2 ≤
      ∫ x in Ioo (0 : ℝ) a, u n x ^ 2 / extC x ^ 2 :=
    ((tendsto_inner_of_tendsto_weak hlim gC).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))).mono fun n hn ↦ by
      rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).1, hkin n]
  have hev2 : ∀ᶠ n in atTop,
      (∫ x in Ioo (0 : ℝ) a, (intervalPrimitive g x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2)) - ε / 2 ≤
        ∫ x in Ioo (0 : ℝ) a, (intervalPrimitive (u n) x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2) :=
    ((tendsto_partial_potential_of_tendsto_weak ha hlim).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))).mono fun n hn ↦ by
      rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).1]
  have hsplit : ∀ f : Lp ℝ 2 μ, partialFunctional a f = (∫ x in Ioo 0 a, f x ^ 2 / extC x ^ 2) +
      ∫ x in Ioo 0 a, (intervalPrimitive f x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2) := fun f ↦ by
    rw [partialFunctional, ← integral_add (integrableOn_sq_div_extC_sq f)
      (integrableOn_potential_partial ha f)]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  filter_upwards [hev1, hev2] with n h1 h2
  rw [hinner_eq g, hgg] at h1; rw [hsplit g, hsplit (u n)]; linarith

private theorem partialFunctional_isWeakSeqLsc {a : ℝ} (ha : 0 < a) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun g ↦ (partialFunctional a g : EReal)) := by
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
  intro g u hlim; refine le_of_forall_lt fun c hc ↦ ?_
  have hcb : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ (partialFunctional a (u n) : EReal)) :=
    IsCoboundedUnder.of_frequently_le (a := (⊤ : EReal)) (Frequently.of_forall fun _ ↦ le_top)
  induction c using EReal.rec with
  | bot => exact (EReal.bot_lt_coe (partialFunctional a g - 1)).trans_le (le_liminf_of_le hcb
      ((partialFunctional_eventually_ge_of_tendsto_weak ha hlim one_pos).mono fun _ hn ↦
        EReal.coe_le_coe_iff.mpr hn))
  | coe r =>
    have hlt : r < partialFunctional a g := EReal.coe_lt_coe_iff.mp hc
    let ε := (partialFunctional a g - r) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
    exact (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith)).trans_le (le_liminf_of_le hcb
      ((partialFunctional_eventually_ge_of_tendsto_weak ha hlim hε).mono fun _ hn ↦
        EReal.coe_le_coe_iff.mpr hn))
  | top => exact False.elim (not_lt_of_ge le_top hc)

private theorem integrableOn_halfLineDensity_of_lt_top {W : ℝ → ℝ} (hW : IsLocACOnIci W)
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

private theorem memLp_deriv_of_energy_lt_top {W : ℝ → ℝ} {a : ℝ}
    (hW : IsLocACOnIci W) (hfin : halfLineEnergyENN W < ⊤) :
    MemLp (deriv W) 2 (volume.restrict (Ioo (0 : ℝ) a)) := by
  rw [memLp_two_iff_integrable_sq (measurable_deriv W).aestronglyMeasurable]
  refine (((integrableOn_halfLineDensity_of_lt_top hW hfin).mono_set
    Ioo_subset_Ioi_self).const_mul (extC a ^ 2)).mono'
    (measurable_deriv W |>.pow_const 2).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with x hx
  have hC2_le : extC x ^ 2 ≤ extC a ^ 2 := by
    nlinarith [extC_le_extC hx.1.le hx.2.le, extC_pos x, extC_pos a]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc deriv W x ^ 2 ≤ deriv W x ^ 2 + (W x ^ 2 - 1) ^ 2 / 2 :=
        le_add_of_nonneg_right (by positivity)
    _ = extC x ^ 2 * halfLineDensity W x := by
        rw [halfLineDensity_apply]; field_simp [(extC_pos x).ne']
    _ ≤ extC a ^ 2 * halfLineDensity W x :=
        mul_le_mul_of_nonneg_right hC2_le (halfLineDensity_nonneg W x)

private theorem isLocACOnIci_piecewise_Icc {v₁ W : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hv₁ : AbsolutelyContinuousOnInterval v₁ 0 a) (hW : IsLocACOnIci W) (hva : v₁ a = W a) :
    IsLocACOnIci (fun x ↦ if x ≤ a then v₁ x else W x) := by
  let W_mod : ℝ → ℝ := fun x ↦ if x ≤ a then v₁ x else W x
  have hIcc : ∀ x ∈ Icc 0 a, W_mod x = v₁ x := fun _ hx ↦ by simp [W_mod, hx.2]
  have hIci : ∀ x ∈ Ici a, W_mod x = W x := fun _ hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt <;> simp [W_mod, not_le.mpr, *]
  rw [isLocACOnIci_iff]; intro R hR; rcases le_total R a with hRa | haR
  · exact (hv₁.mono (uIcc_subset_uIcc_left (uIcc_of_le ha.le ▸ ⟨hR, hRa⟩))).congr fun t ht ↦
      (hIcc t ⟨(uIcc_of_le hR ▸ ht).1, (uIcc_of_le hR ▸ ht).2.trans hRa⟩).symm
  · exact (TauCeti.absolutelyContinuousOnInterval_iff_and (mem_uIcc_of_le ha.le haR)).mpr
      ⟨hv₁.congr fun t ht ↦ (hIcc t (uIcc_of_le ha.le ▸ ht)).symm,
       ((isLocACOnIci_iff.mp hW R hR).mono
         (uIcc_of_le haR ▸ uIcc_of_le hR ▸ Icc_subset_Icc_left ha.le)).congr
         fun t ht ↦ (hIci t (uIcc_of_le haR ▸ ht).1).symm⟩

private theorem intervalPrimitive_eq_ac_of_toLp {v : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hv : AbsolutelyContinuousOnInterval v 0 a) (hv0 : v 0 = 0)
    (hmem : MemLp (deriv v) 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    ∀ x ∈ Icc 0 a, intervalPrimitive (hmem.toLp (deriv v)) x = v x := fun x hx ↦ by
  rw [intervalPrimitive_eq_of_ae _ (MemLp.coeFn_toLp hmem) x hx,
    ac_integral_eq_sub ha.le hv hx, hv0, sub_zero]

private theorem integral_toLp_deriv_eq_sub {v : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hv : AbsolutelyContinuousOnInterval v 0 a)
    (hmem : MemLp (deriv v) 2 (volume.restrict (Ioo (0 : ℝ) a))) :
    ∫ x in Ioo (0 : ℝ) a, (hmem.toLp (deriv v)) x = v a - v 0 := by
  have hae := MemLp.coeFn_toLp hmem; rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
  rw [setIntegral_congr_ae measurableSet_Ioo hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ha.le,
    ac_integral_eq_sub ha.le hv (right_mem_Icc.mpr ha.le)]

private theorem partialHalfLineEnergy_eq_partialFunctional_of_eq {a : ℝ}
    {f : ℝ → ℝ} {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    (hf : ∀ x ∈ Icc 0 a, f x = intervalPrimitive g x)
    (hdf : deriv f =ᵐ[volume.restrict (Ioo (0 : ℝ) a)] (g : ℝ → ℝ)) :
    partialHalfLineEnergy a f = partialFunctional a g := by
  rw [partialHalfLineEnergy_def, partialFunctional]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hdf
  filter_upwards [hdf] with x hx1 hxmem
  rw [halfLineDensity_apply, hx1 hxmem, hf x (Ioo_subset_Icc_self hxmem)]

private theorem partialFunctional_deriv_variation_eq_zero {a b : ℝ} (ha : 0 < a)
    (g₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a)))
    (hg₁C : ∫ x in Ioo (0 : ℝ) a, g₁ x = b)
    (hg₁_min : IsMinOn (fun g ↦ (partialFunctional a g : EReal))
      {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a)) | ∫ x in Ioo (0 : ℝ) a, g x = b} g₁)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hws : tsupport w ⊆ Ioo 0 a) :
    ∫ x in Ioo 0 a,
      (g₁ x * deriv w x + (intervalPrimitive g₁ x ^ 2 - 1) * intervalPrimitive g₁ x * w x) /
        extC x ^ 2 = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) a)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let H := Lp ℝ 2 μ
  have hw0 : w 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hws h).1.ne rfl
  have hwa : w a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hws h).2.ne rfl
  have hdw_cont : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hw_cont : Continuous w := hw.continuous
  have hdw_mem : MemLp (deriv w) 2 μ := by
    rw [memLp_two_iff_integrable_sq hdw_cont.aestronglyMeasurable]
    exact integrableOn_of_continuousOn_Icc (hdw_cont.pow 2).continuousOn
  let h : H := hdw_mem.toLp (deriv w)
  have hh_ae : (h : ℝ → ℝ) =ᵐ[μ] deriv w := MemLp.coeFn_toLp hdw_mem
  have hPh : ∀ x ∈ Icc 0 a, intervalPrimitive h x = w x := fun x hx ↦ by
    rw [intervalPrimitive_eq_of_ae h hh_ae x hx,
      intervalIntegral.integral_deriv_eq_sub (fun y _ ↦ (hw.differentiable (by decide)) y)
        (hdw_cont.intervalIntegrable 0 x), hw0, sub_zero]
  have hh_int0 : ∫ x in Ioo (0 : ℝ) a, h x = 0 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le]
    exact (hPh a (right_mem_Icc.mpr ha.le)).trans hwa
  have hae_add : ∀ t : ℝ, ((g₁ + t • h : H) : ℝ → ℝ) =ᵐ[μ] fun x ↦ g₁ x + t * h x := fun t ↦ by
    filter_upwards [Lp.coeFn_add g₁ (t • h), Lp.coeFn_smul t h] with x hx1 hx2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢; rw [hx1, hx2]
  have hcomb_C : ∀ t : ℝ, g₁ + t • h ∈ {g : H | ∫ x in Ioo (0 : ℝ) a, g x = b} := fun t ↦ by
    change ∫ x in Ioo (0 : ℝ) a, (g₁ + t • h : H) x = b
    have hae' := hae_add t; rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae'
    rw [setIntegral_congr_ae measurableSet_Ioo hae',
      integral_add ((Lp.memLp g₁).integrable one_le_two)
        (((Lp.memLp h).integrable one_le_two).const_mul t),
      integral_const_mul, hg₁C, hh_int0, mul_zero, add_zero]
  have hP_comb : ∀ t : ℝ, ∀ x ∈ Ioo 0 a,
      intervalPrimitive (g₁ + t • h) x = intervalPrimitive g₁ x + t * w x := fun t x hx ↦ by
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le ha.le ▸ Ioo_subset_Icc_self hx)
    rw [intervalPrimitive_eq_of_ae (g₁ + t • h) (hae_add t) x (Ioo_subset_Icc_self hx),
      intervalIntegral.integral_add ((intervalIntegrable_coe_Lp ha g₁).mono_set hsub)
        (((intervalIntegrable_coe_Lp ha h).mono_set hsub).const_mul t),
      intervalIntegral.integral_const_mul]
    change intervalPrimitive g₁ x + t * intervalPrimitive h x = _
    rw [hPh x (Ioo_subset_Icc_self hx)]
  let P := intervalPrimitive g₁
  let f₀ : ℝ → ℝ := fun x ↦ (g₁ x ^ 2 + (P x ^ 2 - 1) ^ 2 / 2) / extC x ^ 2
  let f₁ : ℝ → ℝ := fun x ↦ 2 * ((g₁ x * deriv w x + (P x ^ 2 - 1) * P x * w x) / extC x ^ 2)
  let f₂ : ℝ → ℝ := fun x ↦ (deriv w x ^ 2 + (3 * P x ^ 2 - 1) * w x ^ 2) / extC x ^ 2
  let f₃ : ℝ → ℝ := fun x ↦ 2 * P x * w x ^ 3 / extC x ^ 2
  let f₄ : ℝ → ℝ := fun x ↦ (w x ^ 4 / 2) / extC x ^ 2
  have hP_cont := continuousOn_intervalPrimitive ha g₁; have hC_cont := continuous_extC
  have hdiv : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc 0 a) →
      IntegrableOn (fun x ↦ F x / extC x ^ 2) (Ioo 0 a) := fun hF ↦
    integrableOn_of_continuousOn_Icc (hF.div (hC_cont.continuousOn.pow 2) fun x _ ↦
      pow_ne_zero 2 (extC_pos x).ne')
  have hf₀ : IntegrableOn f₀ (Ioo 0 a) := integrableOn_partialFunctional_integrand ha g₁
  have hf₁ : IntegrableOn f₁ (Ioo 0 a) := by
    have hc : ContinuousOn (fun x ↦ deriv w x / extC x ^ 2) (Icc 0 a) := by
      fun_prop (disch := intro x _; exact pow_ne_zero 2 (extC_pos x).ne')
    have hmem_rhs : MemLp (fun x ↦ deriv w x / extC x ^ 2) 2 μ := by
      rw [memLp_two_iff_integrable_sq
        ((hc.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)]
      exact integrableOn_of_continuousOn_Icc (hc.pow 2)
    exact ((((Lp.memLp g₁).integrable_mul hmem_rhs).add
      (hdiv (F := fun x ↦ (P x ^ 2 - 1) * P x * w x) (by fun_prop))).const_mul 2).congr
      (Eventually.of_forall fun _ ↦ by dsimp [f₁]; ring)
  have hf₂ : IntegrableOn f₂ (Ioo 0 a) := hdiv (by fun_prop)
  have hf₃ : IntegrableOn f₃ (Ioo 0 a) := hdiv (by fun_prop)
  have hf₄ : IntegrableOn f₄ (Ioo 0 a) := hdiv (by fun_prop)
  let J₁ := ∫ x in Ioo 0 a, f₁ x; let J₂ := ∫ x in Ioo 0 a, f₂ x
  let J₃ := ∫ x in Ioo 0 a, f₃ x; let J₄ := ∫ x in Ioo 0 a, f₄ x
  have hval : (fun t : ℝ ↦ partialFunctional a (g₁ + t • h)) = fun t ↦
      partialFunctional a g₁ + t * J₁ + t ^ 2 * J₂ + t ^ 3 * J₃ + t ^ 4 * J₄ := funext fun t ↦ by
    have hae_w : ∀ᵐ x ∂volume.restrict (Ioo 0 a),
        ((g₁ + t • h : H) : ℝ → ℝ) x = g₁ x + t * deriv w x := by
      filter_upwards [hae_add t, hh_ae] with x hx1 hx2; rw [hx1, hx2]
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_w
    have hcongr : partialFunctional a (g₁ + t • h) =
        ∫ x in Ioo 0 a, f₀ x + t * f₁ x + t ^ 2 * f₂ x + t ^ 3 * f₃ x + t ^ 4 * f₄ x := by
      rw [partialFunctional]; refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hae_w] with x hx1 hxmem
      rw [hx1 hxmem, hP_comb t x hxmem]; dsimp [P, f₀, f₁, f₂, f₃, f₄]; ring
    have h12 : IntegrableOn (fun x ↦ f₀ x + t * f₁ x) (Ioo 0 a) := hf₀.add (hf₁.const_mul t)
    have h123 : IntegrableOn (fun x ↦ f₀ x + t * f₁ x + t ^ 2 * f₂ x) (Ioo 0 a) :=
      h12.add (hf₂.const_mul (t ^ 2))
    have h1234 : IntegrableOn (fun x ↦ f₀ x + t * f₁ x + t ^ 2 * f₂ x + t ^ 3 * f₃ x)
        (Ioo 0 a) := h123.add (hf₃.const_mul (t ^ 3))
    rw [hcongr, integral_add h1234 (hf₄.const_mul (t ^ 4)),
      integral_add h123 (hf₃.const_mul (t ^ 3)), integral_add h12 (hf₂.const_mul (t ^ 2)),
      integral_add hf₀ (hf₁.const_mul t)]
    simp only [integral_const_mul]; rfl
  have hmin_loc : IsLocalMin (fun t : ℝ ↦
      partialFunctional a g₁ + t * J₁ + t ^ 2 * J₂ + t ^ 3 * J₃ + t ^ 4 * J₄) 0 := by
    rw [← hval]; exact Filter.Eventually.of_forall fun t ↦ by
      simpa using EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hg₁_min (g₁ + t • h) (hcomb_C t))
  have hJ1 : J₁ = 0 := hmin_loc.hasDerivAt_eq_zero
    ((((((hasDerivAt_const 0 (partialFunctional a g₁)).add ((hasDerivAt_id 0).mul_const J₁)).add
      (((hasDerivAt_id 0).pow 2).mul_const J₂)).add
      (((hasDerivAt_id 0).pow 3).mul_const J₃)).add
      (((hasDerivAt_id 0).pow 4).mul_const J₄)).congr_deriv (by simp))
  rw [show J₁ = 2 * ∫ x in Ioo 0 a,
      (g₁ x * deriv w x + (P x ^ 2 - 1) * P x * w x) / extC x ^ 2 from
    integral_const_mul _ _] at hJ1
  linarith

private theorem halfLineEnergyENN_split_Ioo {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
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

/-- Local minimization `(5.3)–(5.4)` on `[0, a]`: any finite-energy `[0, 1]`-valued admissible
half-line configuration `W` can be replaced on `[0, a]` by a minimizer `W_mod` satisfying
`0 ≤ W_mod ≤ 1`, `halfLineEnergyENN W_mod ≤ halfLineEnergyENN W`, and the weak Euler–Lagrange
equation `(5.4)` on `(0, a)`. -/
theorem exists_partial_minimizer_halfLine {a : ℝ} (ha : 0 < a) {W : ℝ → ℝ}
    (hW : IsAdmHalfLine W) (hW_Icc : ∀ x ∈ Ici (0 : ℝ), W x ∈ Icc (0 : ℝ) 1)
    (hfin : halfLineEnergyENN W < ⊤) :
    ∃ W_mod : ℝ → ℝ, IsAdmHalfLine W_mod ∧ (∀ x ∈ Ici (0 : ℝ), W_mod x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ici a, W_mod x = W x) ∧
      partialHalfLineEnergy a W_mod ≤ partialHalfLineEnergy a W ∧
      halfLineEnergyENN W_mod ≤ halfLineEnergyENN W ∧
      ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → tsupport w ⊆ Ioo 0 a →
        ∫ x in Ioo 0 a,
          (deriv W_mod x * deriv w x + (W_mod x ^ 2 - 1) * W_mod x * w x) / extC x ^ 2 = 0 := by
  have hW_adm := isAdmHalfLine_iff.mp hW; have hlocW := isLocACOnIci_iff.mp hW_adm.1
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) a); have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let H := Lp ℝ 2 μ; let b : ℝ := W a; let C : Set H := {g : H | ∫ x in Ioo (0 : ℝ) a, g x = b}
  let ℓ : StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
      (intervalIndicatorLp a a)
  have hC_eq : C = ℓ ⁻¹' {b} := by
    ext g; simp only [C, mem_ofPred_eq, mem_preimage, mem_singleton_iff, ℓ,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have h1 := intervalPrimitive_eq_inner g (right_mem_Icc.mpr ha.le)
    rw [intervalPrimitive, intervalIntegral.integral_of_le ha.le,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm] at h1; rw [h1]
  have hmem_W : MemLp (deriv W) 2 μ := memLp_deriv_of_energy_lt_top hW_adm.1 hfin
  let gW : H := hmem_W.toLp (deriv W)
  have hgW_C : gW ∈ C := by
    change ∫ x in Ioo (0 : ℝ) a, gW x = b
    rw [integral_toLp_deriv_eq_sub ha (hlocW a ha.le) hmem_W, hW_adm.2.1, sub_zero]
  have hcoerc : TauCeti.IsNormCoerciveOn (fun g ↦ (partialFunctional a g : EReal)) C := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (α := (extC a ^ 2)⁻¹) (β := 0) (p := 2)
      (by have := extC_pos a; positivity) (by norm_num) fun g _ ↦ ?_
    rw [Real.rpow_two, sub_zero, EReal.coe_le_coe_iff]; exact lowerBound_partialFunctional ha g
  obtain ⟨g₀, hg₀C, hg₀_min, _⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace ⟨gW, hgW_C⟩
    ((hC_eq ▸ isClosed_singleton.preimage ℓ.continuous).isWeakSeqClosed_of_convex
      (hC_eq ▸ (convex_singleton b).linear_preimage ℓ.toLinearMap))
    ((partialFunctional_isWeakSeqLsc ha).isWeakSeqLowerSemicontinuousOn C) (Or.inr hcoerc)
  let v₀ : ℝ → ℝ := intervalPrimitive g₀
  have hac_v₀ : AbsolutelyContinuousOnInterval v₀ 0 a :=
    (intervalIntegrable_coe_Lp ha g₀).absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc
  let v₁ : ℝ → ℝ := clampUnitHalfLine v₀
  have hac_v₁ : AbsolutelyContinuousOnInterval v₁ 0 a :=
    lipschitzWith_clampUnitFn.comp_absolutelyContinuousOnInterval hac_v₀
  have hv₁_0 : v₁ 0 = 0 := by simp [v₁, clampUnitHalfLine_apply, v₀, intervalPrimitive]
  have hv₁_a : v₁ a = b := by
    have hv₀a : v₀ a = b := by
      change ∫ t in (0 : ℝ)..a, g₀ t = b
      rw [intervalIntegral.integral_of_le ha.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      exact hg₀C
    rw [show v₁ a = clampUnitFn (v₀ a) from rfl, hv₀a]
    exact clampUnitFn_eq_of_mem_Icc (hW_Icc a ha.le)
  have hd_v₁_le : ∀ᵐ x ∂μ, |deriv v₁ x| ≤ |g₀ x| := by
    have hd_cl := ae_abs_deriv_clampUnitHalfLine_le ha.le hac_v₀
    have hFTC := IntervalIntegrable.ae_hasDerivAt_integral (intervalIntegrable_coe_Lp ha g₀)
    dsimp [μ]; rw [ae_restrict_iff' measurableSet_Ioo] at hd_cl ⊢
    filter_upwards [hd_cl, hFTC] with x hxcl hxF hxmem
    have hmem : x ∈ uIoc (0 : ℝ) a := by rw [uIoc_of_le ha.le]; exact ⟨hxmem.1, hxmem.2.le⟩
    exact (hxcl hxmem).trans_eq (congrArg abs (hxF (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).deriv)
  have hmem_v₁ : MemLp (deriv v₁) 2 μ := (Lp.memLp g₀).of_le_mul (c := (1 : ℝ))
    (measurable_deriv v₁).aestronglyMeasurable
    (hd_v₁_le.mono fun _ hx ↦ by simpa [Real.norm_eq_abs, one_mul] using hx)
  let g₁ : H := hmem_v₁.toLp (deriv v₁)
  have hg₁_C : g₁ ∈ C := by
    change ∫ x in Ioo (0 : ℝ) a, g₁ x = b
    rw [integral_toLp_deriv_eq_sub ha hac_v₁ hmem_v₁, hv₁_0, hv₁_a, sub_zero]
  have hP_g₁ := intervalPrimitive_eq_ac_of_toLp ha hac_v₁ hv₁_0 hmem_v₁
  have hg₁_le_g₀ : partialFunctional a g₁ ≤ partialFunctional a g₀ := by
    refine setIntegral_mono_ae_restrict (integrableOn_partialFunctional_integrand ha g₁)
      (integrableOn_partialFunctional_integrand ha g₀) ?_
    have hae1 := MemLp.coeFn_toLp hmem_v₁; have hd' := hd_v₁_le; dsimp [μ] at hae1 hd'
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae1
    rw [ae_restrict_iff' measurableSet_Ioo] at hd'
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae1, hd'] with x hx1 hdx hxmem
    refine div_le_div_of_nonneg_right (add_le_add ?_ (by
      rw [hP_g₁ x (Ioo_subset_Icc_self hxmem)]
      exact div_le_div_of_nonneg_right (one_sub_clampUnitFn_sq_le (v₀ x)) (by norm_num)))
      (sq_nonneg _)
    rw [hx1 hxmem, ← sq_abs (deriv v₁ x), ← sq_abs (g₀ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdx hxmem) 2
  have hg₁_min : IsMinOn (fun g ↦ (partialFunctional a g : EReal)) C g₁ := fun g hg ↦
    (EReal.coe_le_coe_iff.mpr hg₁_le_g₀).trans (isMinOn_iff.mp hg₀_min g hg)
  let W_mod : ℝ → ℝ := fun x ↦ if x ≤ a then v₁ x else W x
  have hW_mod_eq_Icc : ∀ x ∈ Icc 0 a, W_mod x = v₁ x := fun _ hx ↦ by simp [W_mod, hx.2]
  have hW_mod_eq_Ioi : EqOn W_mod W (Ioi a) := fun _ hx ↦ by simp [W_mod, not_le.mpr hx]
  have hW_mod_Ici : ∀ x ∈ Ici a, W_mod x = W x := fun _ hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt <;> simp [W_mod, b, not_le.mpr, *]
  have hW_mod_adm : IsAdmHalfLine W_mod := isAdmHalfLine_iff.mpr
    ⟨isLocACOnIci_piecewise_Icc ha hac_v₁ hW_adm.1 hv₁_a,
      by rw [hW_mod_eq_Icc 0 (left_mem_Icc.mpr ha.le), hv₁_0],
      hW_adm.2.2.congr' ((eventually_ge_atTop a).mono fun x hx ↦ (hW_mod_Ici x hx).symm)⟩
  have hW_mod_Icc : ∀ x ∈ Ici (0 : ℝ), W_mod x ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    rcases le_total x a with hxa | hax
    · rw [hW_mod_eq_Icc x ⟨hx, hxa⟩]; exact clampUnitHalfLine_mem_Icc v₀ x
    · rw [hW_mod_Ici x hax]; exact hW_Icc x hx
  have hW_mod_Icc' : ∀ x ∈ Icc 0 a, W_mod x = intervalPrimitive g₁ x := fun x hx ↦ by
    rw [hW_mod_eq_Icc x hx, hP_g₁ x hx]
  have hd_W_mod_Ioo : deriv W_mod =ᵐ[volume.restrict (Ioo (0 : ℝ) a)] (g₁ : ℝ → ℝ) := by
    have hae1 := MemLp.coeFn_toLp hmem_v₁; dsimp [μ] at hae1
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae1 ⊢
    filter_upwards [hae1] with x hx1 hxmem
    rw [deriv_eqOn_of_eqOn_Ioo hxmem fun y hy ↦ hW_mod_eq_Icc y (Ioo_subset_Icc_self hy),
      ← hx1 hxmem]
  have hpart_le : partialHalfLineEnergy a W_mod ≤ partialHalfLineEnergy a W := by
    rw [partialHalfLineEnergy_eq_partialFunctional_of_eq hW_mod_Icc' hd_W_mod_Ioo,
      partialHalfLineEnergy_eq_partialFunctional_of_eq (fun x hx ↦
        (intervalPrimitive_eq_ac_of_toLp ha (hlocW a ha.le) hW_adm.2.1 hmem_W x hx).symm)
        (MemLp.coeFn_toLp hmem_W).symm]
    exact EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hg₁_min gW hgW_C)
  have henergy_le : halfLineEnergyENN W_mod ≤ halfLineEnergyENN W := by
    have htail : (∫⁻ x in Ioi a, ENNReal.ofReal (halfLineDensity W_mod x)) =
        ∫⁻ x in Ioi a, ENNReal.ofReal (halfLineDensity W x) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [halfLineDensity_apply, halfLineDensity_apply, hW_mod_eq_Ioi hx,
          deriv_eqOn_of_eqOn_Ioi hx hW_mod_eq_Ioi]
    have hint_mod : IntegrableOn (halfLineDensity W_mod) (Ioo 0 a) := by
      refine (integrableOn_partialFunctional_integrand ha g₁).congr ?_
      have hd' := hd_W_mod_Ioo; rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hd' ⊢
      filter_upwards [hd'] with x hx1 hxmem
      rw [halfLineDensity_apply, hx1 hxmem, hW_mod_Icc' x (Ioo_subset_Icc_self hxmem)]
    have hint_W : IntegrableOn (halfLineDensity W) (Ioo 0 a) :=
      (integrableOn_halfLineDensity_of_lt_top hW_adm.1 hfin).mono_set Ioo_subset_Ioi_self
    rw [halfLineEnergyENN_split_Ioo ha W_mod, halfLineEnergyENN_split_Ioo ha W,
      ← ofReal_integral_eq_lintegral_ofReal hint_mod
        (Eventually.of_forall (halfLineDensity_nonneg _)),
      ← ofReal_integral_eq_lintegral_ofReal hint_W
        (Eventually.of_forall (halfLineDensity_nonneg _)),
      ← partialHalfLineEnergy_def, ← partialHalfLineEnergy_def, htail]
    exact add_le_add_left (ENNReal.ofReal_le_ofReal hpart_le) _
  refine ⟨W_mod, hW_mod_adm, hW_mod_Icc, hW_mod_Ici, hpart_le, henergy_le, fun w hw hws ↦ ?_⟩
  refine (setIntegral_congr_ae measurableSet_Ioo ?_).trans
    (partialFunctional_deriv_variation_eq_zero ha g₁ hg₁_C hg₁_min hw hws)
  have hd' := hd_W_mod_Ioo; rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hd'
  filter_upwards [hd'] with x hx1 hxmem
  rw [hx1 hxmem, hW_mod_Icc' x (Ioo_subset_Icc_self hxmem)]

end LocalMinimization

/-! ### 3. Diagonal Weak Extraction, Global Minimizer, and `C²` Regularity `(5.5)–(5.9)` -/
section GlobalMinimizerAndRegularity

private theorem exists_strictMono_diagonal (P : ℕ → (ℕ → ℕ) → Prop)
    (hP_sub : ∀ k (φ ψ : ℕ → ℕ), StrictMono ψ → P k φ → P k (φ ∘ ψ))
    (hP_ex : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ)) :
    ∃ Φ : ℕ → ℕ, StrictMono Φ ∧ ∀ k : ℕ, P k (fun n ↦ Φ (n + k)) := by
  choose next hnext_mono hnext_P using hP_ex
  let step : ∀ k : ℕ, {φ : ℕ → ℕ // StrictMono φ} := Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
    ⟨prev.1 ∘ next k prev.1 prev.2, prev.2.comp (hnext_mono k prev.1 prev.2)⟩
  have hfactor : ∀ k d : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (step (k + d)).1 = (step k).1 ∘ ψ := by
    intro k d; induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ψ, hψ, heq⟩ := ih
      exact ⟨ψ ∘ next (k + d) (step (k + d)).1 (step (k + d)).2,
        hψ.comp (hnext_mono (k + d) (step (k + d)).1 (step (k + d)).2),
        congrArg (· ∘ next (k + d) (step (k + d)).1 (step (k + d)).2) heq⟩
  let Φ : ℕ → ℕ := fun n ↦ (step (n + 1)).1 n
  have hΦ_mono : StrictMono Φ := fun m n hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    obtain ⟨ψ, hψ, heq⟩ := hfactor (m + 1) (d + 1)
    have hle : m + d + 1 ≤ ψ (m + d + 1) := hψ.id_le (m + d + 1)
    calc Φ m = (step (m + 1)).1 m := rfl
      _ < (step (m + 1)).1 (ψ (m + d + 1)) := (step (m + 1)).2 (by omega)
      _ = Φ (m + d + 1) := by
          change _ = (step (m + d + 1 + 1)).1 (m + d + 1)
          rw [show m + d + 1 + 1 = m + 1 + (d + 1) by omega, heq]; rfl
  refine ⟨Φ, hΦ_mono, fun k ↦ ?_⟩
  let σ : ℕ → ℕ := fun n ↦ (hfactor (k + 1) n).choose (n + k)
  have hσ : ∀ n : ℕ, Φ (n + k) = (step (k + 1)).1 (σ n) := fun n ↦ by
    change (step (n + k + 1)).1 (n + k) = _
    rw [show n + k + 1 = k + 1 + n by omega, (hfactor (k + 1) n).choose_spec.2]; rfl
  have hσ_mono : StrictMono σ := fun m n hmn ↦ (step (k + 1)).2.lt_iff_lt.mp (by
    rw [← hσ m, ← hσ n]; exact hΦ_mono (by omega))
  have hstep : (step (k + 1)).1 = (step k).1 ∘ next k (step k).1 (step k).2 := rfl
  rw [show (fun n ↦ Φ (n + k)) = (step (k + 1)).1 ∘ σ from funext hσ]
  exact hP_sub k (step (k + 1)).1 σ hσ_mono (hstep ▸ hnext_P k (step k).1 (step k).2)

private theorem potentialPrimitive_props {W : ℝ → ℝ} (hW_cont : Continuous W) :
    let q : ℝ → ℝ := fun t ↦ (1 - W t ^ 2) * W t / extC t ^ 2
    let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, q t
    Continuous q ∧ (∀ x : ℝ, HasDerivAt F (q x) x) ∧ ContDiff ℝ 1 F := by
  intro q F
  have hq_cont : Continuous q := ((continuous_const.sub (hW_cont.pow 2)).mul hW_cont).div
    (continuous_extC.pow 2) fun t ↦ pow_ne_zero 2 (extC_pos t).ne'
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (q x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 x)
      hq_cont.stronglyMeasurable.stronglyMeasurableAtFilter hq_cont.continuousAt
  refine ⟨hq_cont, hF_deriv, (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr
    ⟨fun x ↦ (hF_deriv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩⟩
  rw [show deriv F = q from funext fun x ↦ (hF_deriv x).deriv]
  exact contDiff_zero.mpr hq_cont

private theorem weakEL_to_primitive_formula {a : ℝ} (ha : 0 < a)
    {Wseq : ℕ → ℝ → ℝ} {W : ℝ → ℝ} {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))} (hW_cont : Continuous W)
    (hWm_cont : ∀ n, ContinuousOn (Wseq n) (Ici 0))
    (hWm_Icc : ∀ n, ∀ x ∈ Ici (0 : ℝ), Wseq n x ∈ Icc (0 : ℝ) 1)
    (hWm_tend : ∀ x ∈ Icc 0 a, Tendsto (fun n ↦ Wseq n x) atTop (𝓝 (W x)))
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ g)))
    (hu_ae : ∀ n, (u n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) a)] deriv (Wseq n))
    (hu_mem : ∀ n, MemLp (deriv (Wseq n)) 2 (volume.restrict (Ioo (0 : ℝ) a)))
    (hW_ae : deriv W =ᵐ[volume.restrict (Ioo (0 : ℝ) a)] (g : ℝ → ℝ))
    (hW_eq_P : ∀ x ∈ Icc 0 a, W x = intervalPrimitive g x)
    (hEL_ev : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ Ioo 0 a →
      ∀ᶠ n in atTop, ∫ x in Ioo 0 a,
        (deriv (Wseq n) x * deriv ψ x + (Wseq n x ^ 2 - 1) * Wseq n x * ψ x) /
          extC x ^ 2 = 0) :
    ∃ c : ℝ, ∀ x ∈ Icc 0 a,
      W x = ∫ t in (0 : ℝ)..x, (c - ∫ s in (0 : ℝ)..t, (1 - W s ^ 2) * W s / extC s ^ 2) *
        extC t ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) a); have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let q : ℝ → ℝ := fun t ↦ (1 - W t ^ 2) * W t / extC t ^ 2
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, q t
  obtain ⟨hq_cont, hF_deriv, hF_c1⟩ := potentialPrimitive_props hW_cont
  have hDBR : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ Ioo 0 a →
      ∫ x, deriv ψ x • (deriv W x / extC x ^ 2 + F x) = 0 := fun ψ hψ hψs ↦ by
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hdψ_cont : Continuous (deriv ψ) := hψ1.continuous_deriv le_rfl
    have hψ_cont : Continuous ψ := hψ.continuous
    have hzero : ∀ x ∉ Ioo 0 a, ψ x = 0 ∧ deriv ψ x = 0 := fun x hx ↦ by
      have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hψs h)
      exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq]; exact deriv_const x (0 : ℝ)⟩
    have hdψ_mem : MemLp (fun x ↦ deriv ψ x / extC x ^ 2) 2 μ := by
      have hc : Continuous (fun x ↦ deriv ψ x / extC x ^ 2) :=
        hdψ_cont.div (continuous_extC.pow 2) fun x ↦ pow_ne_zero 2 (extC_pos x).ne'
      rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
      exact integrableOn_of_continuousOn_Icc (hc.pow 2).continuousOn
    let hLp : Lp ℝ 2 μ := hdψ_mem.toLp (fun x ↦ deriv ψ x / extC x ^ 2)
    have hinner_eq : ∀ (v : Lp ℝ 2 μ) (f : ℝ → ℝ), (v : ℝ → ℝ) =ᵐ[μ] f →
        (∫ x in Ioo 0 a, f x * deriv ψ x / extC x ^ 2) = inner ℝ v hLp := fun v f hvf ↦ by
      rw [L2.inner_def]; refine setIntegral_congr_ae measurableSet_Ioo ?_
      have h1 := hvf; have h2 := MemLp.coeFn_toLp hdψ_mem
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h1 h2
      filter_upwards [h1, h2] with x hx1 hx2 hxmem
      rw [RCLike.inner_apply, conj_trivial, hx1 hxmem, hx2 hxmem]; ring
    have hterm1 : Tendsto (fun n ↦ ∫ x in Ioo 0 a, deriv (Wseq n) x * deriv ψ x / extC x ^ 2)
        atTop (𝓝 (∫ x in Ioo 0 a, deriv W x * deriv ψ x / extC x ^ 2)) := by
      rw [hinner_eq g (deriv W) hW_ae.symm]
      exact (tendsto_inner_of_tendsto_weak hu_weak hLp).congr
        fun n ↦ (hinner_eq (u n) (deriv (Wseq n)) (hu_ae n)).symm
    have hpot_cont : ∀ n, ContinuousOn
        (fun x ↦ (Wseq n x ^ 2 - 1) * Wseq n x * ψ x / extC x ^ 2) (Icc 0 a) := fun n ↦
      (((((hWm_cont n).mono Icc_subset_Ici_self).pow 2 |>.sub continuousOn_const).mul
        ((hWm_cont n).mono Icc_subset_Ici_self)).mul hψ_cont.continuousOn).div
        (continuous_extC.continuousOn.pow 2) fun x _ ↦ pow_ne_zero 2 (extC_pos x).ne'
    have hterm2 : Tendsto
        (fun n ↦ ∫ x in Ioo 0 a, (Wseq n x ^ 2 - 1) * Wseq n x * ψ x / extC x ^ 2)
        atTop (𝓝 (∫ x in Ioo 0 a, (W x ^ 2 - 1) * W x * ψ x / extC x ^ 2)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ |ψ x|) (fun n ↦
        ((hpot_cont n).aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
        (integrableOn_of_continuousOn_Icc hψ_cont.continuousOn.abs) (fun n ↦ ?_) ?_
      · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with x hx
        have hxI := hWm_Icc n x hx.1.le
        have h1 : |Wseq n x ^ 2 - 1| ≤ 1 :=
          abs_le.mpr ⟨by nlinarith [hxI.1, hxI.2], by nlinarith [hxI.1, hxI.2]⟩
        have h2 : |Wseq n x| ≤ 1 := abs_le.mpr ⟨by linarith [hxI.1], hxI.2⟩
        have hC1 : 1 ≤ extC x ^ 2 := by nlinarith [one_le_extC x]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos (extC_pos x))]
        exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (abs_nonneg _)) zero_lt_one hC1).trans_eq
          (by ring)
      · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with x hx
        have ht := hWm_tend x (Ioo_subset_Icc_self hx)
        exact ((((ht.pow 2).sub tendsto_const_nhds).mul ht).mul tendsto_const_nhds).div_const _
    have hev_sum : ∀ᶠ n in atTop,
        (∫ x in Ioo 0 a, deriv (Wseq n) x * deriv ψ x / extC x ^ 2) +
          (∫ x in Ioo 0 a, (Wseq n x ^ 2 - 1) * Wseq n x * ψ x / extC x ^ 2) = 0 := by
      filter_upwards [hEL_ev ψ hψ hψs] with n hn
      rw [← integral_add (((hu_mem n).integrable_mul hdψ_mem).congr
          (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring))
        (integrableOn_of_continuousOn_Icc (hpot_cont n))]
      exact (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring).trans hn
    have hlim0 := tendsto_nhds_unique (hterm1.add hterm2)
      (tendsto_const_nhds.congr' (hev_sum.mono fun _ h ↦ h.symm))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ ((hψ1.differentiable one_ne_zero) x).hasDerivAt) (fun x _ ↦ hF_deriv x)
      (hdψ_cont.intervalIntegrable 0 a) (hq_cont.intervalIntegrable 0 a)
    rw [(hzero a (by simp)).1, (hzero 0 (by simp)).1, zero_mul, zero_mul, sub_self, zero_sub]
      at hibp
    have h_eq1 : (∫ x in Ioo 0 a, (W x ^ 2 - 1) * W x * ψ x / extC x ^ 2) =
        ∫ x in Ioo 0 a, deriv ψ x * F x := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le,
        show (∫ x in (0 : ℝ)..a, (W x ^ 2 - 1) * W x * ψ x / extC x ^ 2) =
          -∫ x in (0 : ℝ)..a, ψ x * q x from (by
            rw [← intervalIntegral.integral_neg]
            exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [q]; ring),
        hibp, neg_neg, intervalIntegral.integral_of_le ha.le,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hI1 : IntegrableOn (fun x ↦ deriv W x * deriv ψ x / extC x ^ 2) (Ioo 0 a) := by
      refine ((Lp.memLp g).integrable_mul hdψ_mem).congr ?_
      have h1 := hW_ae; rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h1 ⊢
      filter_upwards [h1] with x hx1 hxmem; simp only [Pi.mul_apply]; rw [hx1 hxmem]; ring
    have hI2 : IntegrableOn (fun x ↦ deriv ψ x * F x) (Ioo 0 a) :=
      integrableOn_of_continuousOn_Icc (hdψ_cont.mul hF_c1.continuous).continuousOn
    have hIoo_0 : ∫ x in Ioo 0 a, deriv ψ x • (deriv W x / extC x ^ 2 + F x) = 0 := by
      rw [show (fun x ↦ deriv ψ x • (deriv W x / extC x ^ 2 + F x)) =
          fun x ↦ deriv W x * deriv ψ x / extC x ^ 2 + deriv ψ x * F x from
          funext fun _ ↦ by simp only [smul_eq_mul]; ring,
        integral_add hI1 hI2, ← h_eq1]; exact hlim0
    rw [← hIoo_0, ← integral_indicator measurableSet_Ioo]; congr 1; ext x
    by_cases hx : x ∈ Ioo 0 a
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, (hzero x hx).2, zero_smul]
  have hloc : LocallyIntegrableOn (fun x ↦ deriv W x / extC x ^ 2 + F x) (Ioo 0 a) := by
    have h1 : IntegrableOn (fun x ↦ deriv W x / extC x ^ 2) (Ioo 0 a) := by
      refine ((memLp_div_extC_sq g).integrable one_le_two).congr ?_
      have h1 := hW_ae; rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h1 ⊢
      filter_upwards [h1] with x hx1 hxmem; rw [hx1 hxmem]
    exact (h1.add
      (integrableOn_of_continuousOn_Icc hF_c1.continuous.continuousOn)).locallyIntegrableOn
  obtain ⟨c, hc⟩ := hloc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hDBR
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [hW_eq_P x hx, intervalPrimitive]; refine intervalIntegral.integral_congr_ae ?_
  have hae' : ∀ᵐ t ∂volume.restrict (Ioc 0 a), (g : ℝ → ℝ) t = (c - F t) * extC t ^ 2 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hW_ae, hc] with t ht1 ht2
    rw [← ht1, ← show deriv W t / extC t ^ 2 = c - F t from by
        linarith [show deriv W t / extC t ^ 2 + F t = c from ht2],
      div_mul_cancel₀ _ (pow_ne_zero 2 (extC_pos t).ne')]
  rw [ae_restrict_iff' measurableSet_Ioc] at hae'
  filter_upwards [hae'] with t ht htmem
  exact ht ⟨(uIoc_of_le hx.1 ▸ htmem).1, (uIoc_of_le hx.1 ▸ htmem).2.trans hx.2⟩

/-- Weak-limit extraction `(5.5)–(5.9)`: there exists a locally absolutely continuous `[0, 1]`-
valued half-line static solution `W` with `W(0) = 0`, `I(W) ≤ I₀`, and `W ≢ 0` on `(0, ∞)`. -/
theorem exists_weak_limit_halfLineSol :
    ∃ W : ℝ → ℝ, IsLocACOnIci W ∧ W 0 = 0 ∧ (∀ x ∈ Ici (0 : ℝ), W x ∈ Icc (0 : ℝ) 1) ∧
      halfLineEnergyENN W ≤ halfLineInfENN ∧ (∃ x ∈ Ioi (0 : ℝ), W x ≠ 0) ∧
      IsHalfLineStaticSol W := by
  have hInf_ne_top : halfLineInfENN ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top halfLineInfENN_le_four_fifths
  have hex_seq : ∀ n : ℕ, ∃ W : ℝ → ℝ, IsAdmHalfLine W ∧ (∀ x ∈ Ici (0 : ℝ), W x ∈ Icc (0 : ℝ) 1) ∧
      halfLineEnergyENN W ≤ halfLineInfENN + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
      ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → tsupport w ⊆ Ioo 0 ((n : ℝ) + 1) →
        ∫ x in Ioo 0 ((n : ℝ) + 1),
          (deriv W x * deriv w x + (W x ^ 2 - 1) * W x * w x) / extC x ^ 2 = 0 := fun n ↦ by
    have hlt' : halfLineInfENN < halfLineInfENN + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right hInf_ne_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    rw [halfLineInfENN_def, sInf_lt_iff] at hlt'; obtain ⟨_, ⟨V, hV, rfl⟩, hVlt⟩ := hlt'
    have hVlt' : halfLineEnergyENN V < halfLineInfENN + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      halfLineInfENN_def ▸ hVlt
    have hV'_fin : halfLineEnergyENN (clampUnitHalfLine V) < ⊤ :=
      (halfLineEnergyENN_clampUnitHalfLine_le (isAdmHalfLine_iff.mp hV).1).trans_lt (hVlt'.trans
        (ENNReal.add_lt_top.mpr ⟨hInf_ne_top.lt_top, (ENNReal.inv_ne_top.mpr (by simp)).lt_top⟩))
    obtain ⟨W, hW_adm, hW_Icc, _, _, hW_le, hW_EL⟩ := exists_partial_minimizer_halfLine
      (a := (n : ℝ) + 1) (by positivity) (isAdmHalfLine_clampUnitHalfLine hV)
      (fun x _ ↦ clampUnitHalfLine_mem_Icc V x) hV'_fin
    exact ⟨W, hW_adm, hW_Icc,
      hW_le.trans ((halfLineEnergyENN_clampUnitHalfLine_le (isAdmHalfLine_iff.mp hV).1).trans
        hVlt'.le), hW_EL⟩
  choose Wseq hW_adm hWseq_Icc hW_le hW_EL using hex_seq
  have hW_bound : ∀ m : ℕ, halfLineEnergyENN (Wseq m) ≤ ENNReal.ofReal (4 / 5 + 1) := fun m ↦ by
    have hinv : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_cast; omega)
    calc halfLineEnergyENN (Wseq m) ≤ halfLineInfENN + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := hW_le m
      _ ≤ ENNReal.ofReal (4 / 5) + ENNReal.ofReal 1 :=
          add_le_add halfLineInfENN_le_four_fifths (ENNReal.ofReal_one ▸ hinv)
      _ = ENNReal.ofReal (4 / 5 + 1) := (ENNReal.ofReal_add (by norm_num) zero_le_one).symm
  have hW_lt_top : ∀ m : ℕ, halfLineEnergyENN (Wseq m) < ⊤ := fun m ↦
    (hW_bound m).trans_lt ENNReal.ofReal_lt_top
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hmem_deriv : ∀ k m : ℕ,
      MemLp (deriv (Wseq m)) 2 (volume.restrict (Ioo (0 : ℝ) (a k))) := fun _ m ↦
    memLp_deriv_of_energy_lt_top (isAdmHalfLine_iff.mp (hW_adm m)).1 (hW_lt_top m)
  let derivLp : ∀ k m : ℕ, Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) (a k))) := fun k m ↦
    (hmem_deriv k m).toLp (deriv (Wseq m))
  have hpart_derivLp : ∀ k m : ℕ,
      (∀ x ∈ Icc 0 (a k), intervalPrimitive (derivLp k m) x = Wseq m x) ∧
      partialFunctional (a k) (derivLp k m) = partialHalfLineEnergy (a k) (Wseq m) := fun k m ↦ by
    have ha : 0 < a k := by positivity
    have hWm := isAdmHalfLine_iff.mp (hW_adm m)
    have hP := intervalPrimitive_eq_ac_of_toLp ha (isLocACOnIci_iff.mp hWm.1 (a k) ha.le)
      hWm.2.1 (hmem_deriv k m)
    exact ⟨hP, (partialHalfLineEnergy_eq_partialFunctional_of_eq
      (fun x hx ↦ (hP x hx).symm) (MemLp.coeFn_toLp (hmem_deriv k m)).symm).symm⟩
  have hderivLp_norm : ∀ k m : ℕ, ‖derivLp k m‖ ≤ extC (a k) * Real.sqrt (4 / 5 + 1) :=
    fun k m ↦ by
    have ha : 0 < a k := by positivity
    have hint : IntegrableOn (halfLineDensity (Wseq m)) (Ioo 0 (a k)) :=
      (integrableOn_halfLineDensity_of_lt_top (isAdmHalfLine_iff.mp (hW_adm m)).1
        (hW_lt_top m)).mono_set fun _ h ↦ h.1
    have hpart_le : partialHalfLineEnergy (a k) (Wseq m) ≤ 4 / 5 + 1 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (by
        rw [partialHalfLineEnergy_def, ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall (halfLineDensity_nonneg _))]
        exact ((lintegral_mono_set (show Ioo (0 : ℝ) (a k) ⊆ Ioi 0 from fun _ h ↦ h.1)).trans
          (by rw [← halfLineEnergyENN_def]; exact hW_bound m)))
    have h1 := (lowerBound_partialFunctional ha (derivLp k m)).trans
      ((hpart_derivLp k m).2 ▸ hpart_le)
    have hC2 : 0 < extC (a k) ^ 2 := sq_pos_of_pos (extC_pos _)
    have hsq : ‖derivLp k m‖ ^ 2 ≤ (extC (a k) * Real.sqrt (4 / 5 + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      calc ‖derivLp k m‖ ^ 2 = extC (a k) ^ 2 * ((extC (a k) ^ 2)⁻¹ * ‖derivLp k m‖ ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hC2.ne', one_mul]
        _ ≤ extC (a k) ^ 2 * (4 / 5 + 1) := mul_le_mul_of_nonneg_left h1 hC2.le
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (extC_pos _).le (Real.sqrt_nonneg _)) hsq
  let P : ℕ → (ℕ → ℕ) → Prop := fun k φ ↦ ∃ g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) (a k))),
    Tendsto (fun n ↦ toWeakSpace ℝ _ (derivLp k (φ n))) atTop (𝓝 (toWeakSpace ℝ _ g))
  obtain ⟨Φ, hΦ_mono, hΦ_P⟩ := exists_strictMono_diagonal P
    (fun _ _ _ hψ ⟨g, hg⟩ ↦ ⟨g, hg.comp hψ.tendsto_atTop⟩) fun k φ _ ↦ by
      let R := extC (a k) * Real.sqrt (4 / 5 + 1)
      have hcomp := TauCeti.isCompact_toWeakSpace_closedBall
        TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
        (0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) (a k)))) R
      have hcl : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) (a k)))) ''
          Metric.closedBall 0 R)) := by rwa [hcomp.isClosed.closure_eq]
      obtain ⟨g, ψ, hψ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcl
        (u := fun n ↦ derivLp k (φ n)) (fun n ↦ mem_closedBall_zero_iff.mpr (hderivLp_norm k (φ n)))
      exact ⟨ψ, hψ, g, hlim⟩
  choose gLim hgLim_shift using hΦ_P
  have hgLim : ∀ k : ℕ,
      Tendsto (fun n ↦ toWeakSpace ℝ _ (derivLp k (Φ n))) atTop (𝓝 (toWeakSpace ℝ _ (gLim k))) :=
    fun k ↦ (Filter.tendsto_add_atTop_iff_nat k).mp (hgLim_shift k)
  let W : ℝ → ℝ := fun x ↦ if 0 ≤ x then limUnder atTop (fun n ↦ Wseq (Φ n) x) else 0
  have hW_tend : ∀ k : ℕ, ∀ x ∈ Icc 0 (a k),
      Tendsto (fun n ↦ Wseq (Φ n) x) atTop (𝓝 (intervalPrimitive (gLim k) x)) := fun k x hx ↦
    (tendsto_intervalPrimitive_of_tendsto_weak (hgLim k) hx).congr
      fun n ↦ (hpart_derivLp k (Φ n)).1 x hx
  have hW_eq_P : ∀ k : ℕ, ∀ x ∈ Icc 0 (a k), W x = intervalPrimitive (gLim k) x := fun k x hx ↦ by
    rw [show W x = limUnder atTop (fun n ↦ Wseq (Φ n) x) from
      ite_eq_left_iff.mpr fun h ↦ absurd hx.1 h]
    exact (hW_tend k x hx).limUnder_eq
  have hW_0 : W 0 = 0 := by rw [hW_eq_P 0 0 ⟨le_rfl, by positivity⟩]; simp [intervalPrimitive]
  have hW_Icc : ∀ x ∈ Ici (0 : ℝ), W x ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt x
    have hx_mem : x ∈ Icc 0 (a k) := ⟨hx, by dsimp [a]; linarith⟩
    rw [hW_eq_P k x hx_mem]; exact isClosed_Icc.mem_of_tendsto (hW_tend k x hx_mem)
      (Eventually.of_forall fun n ↦ hWseq_Icc (Φ n) x hx)
  have hW_ac : IsLocACOnIci W := isLocACOnIci_iff.mpr fun b hb ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt b; have hbk : b ≤ a k := by dsimp [a]; linarith
    exact ((intervalIntegrable_coe_Lp (by positivity : 0 < a k)
      (gLim k)).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc |>.mono
      (uIcc_of_le hb ▸ uIcc_of_le (by positivity : 0 ≤ a k) ▸ Icc_subset_Icc_right hbk)).congr
      fun t ht ↦ (hW_eq_P k t ⟨(uIcc_of_le hb ▸ ht).1, (uIcc_of_le hb ▸ ht).2.trans hbk⟩).symm
  have hW_cont : Continuous W := by
    have h_iic : ContinuousOn W (Iic 0) := continuousOn_const.congr fun x hx ↦ by
      rcases eq_or_lt_of_le (hx : x ≤ 0) with rfl | hlt
      · exact hW_0
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
    rw [← continuousOn_univ, ← Iic_union_Ici]
    exact h_iic.union_of_isClosed hW_ac.continuousOn isClosed_Iic isClosed_Ici
  have hdW_ae : ∀ k : ℕ, deriv W =ᵐ[volume.restrict (Ioo (0 : ℝ) (a k))] (gLim k : ℝ → ℝ) :=
    fun k ↦ by
    have hFTC := IntervalIntegrable.ae_hasDerivAt_integral
      (intervalIntegrable_coe_Lp (by positivity : 0 < a k) (gLim k))
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]; filter_upwards [hFTC] with x hxF hxmem
    have hmem : x ∈ uIoc 0 (a k) := by rw [uIoc_of_le (by positivity)]; exact ⟨hxmem.1, hxmem.2.le⟩
    rw [deriv_eqOn_of_eqOn_Ioo hxmem (fun y hy ↦ hW_eq_P k y (Ioo_subset_Icc_self hy))]
    exact (hxF (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).deriv
  have hW_energy_le : halfLineEnergyENN W ≤ halfLineInfENN := by
    have hl_le : ∀ k : ℕ, (∫⁻ x in Ioo (0 : ℝ) (a k), ENNReal.ofReal (halfLineDensity W x)) ≤
        halfLineInfENN := fun k ↦ by
      have ha : 0 < a k := by positivity
      have hpart_le : partialHalfLineEnergy (a k) W ≤ halfLineInfENN.toReal := by
        rw [partialHalfLineEnergy_eq_partialFunctional_of_eq (hW_eq_P k) (hdW_ae k)]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hupper : ∀ n : ℕ, partialFunctional (a k) (derivLp k (Φ n)) ≤
            halfLineInfENN.toReal + ((Φ n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
          have hint : IntegrableOn (halfLineDensity (Wseq (Φ n))) (Ioo 0 (a k)) :=
            (integrableOn_halfLineDensity_of_lt_top (isAdmHalfLine_iff.mp (hW_adm (Φ n))).1
              (hW_lt_top (Φ n))).mono_set fun _ h ↦ h.1
          have hof : ENNReal.ofReal (partialHalfLineEnergy (a k) (Wseq (Φ n))) ≤
              halfLineInfENN + ((Φ n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [partialHalfLineEnergy_def, ofReal_integral_eq_lintegral_ofReal hint
              (Eventually.of_forall (halfLineDensity_nonneg _))]
            exact (lintegral_mono_set (show Ioo (0 : ℝ) (a k) ⊆ Ioi 0 from fun _ h ↦ h.1)).trans
              (by rw [← halfLineEnergyENN_def]; exact hW_le (Φ n))
          have htr := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨hInf_ne_top, ENNReal.inv_ne_top.mpr (by positivity)⟩) hof
          rw [ENNReal.toReal_ofReal (partialHalfLineEnergy_def _ _ ▸
              setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ halfLineDensity_nonneg _ _),
            ENNReal.toReal_add hInf_ne_top (ENNReal.inv_ne_top.mpr (by positivity)),
            ENNReal.toReal_inv, ENNReal.toReal_natCast] at htr
          exact (hpart_derivLp k (Φ n)).2.symm ▸ htr
        have hlim_rhs : Tendsto (fun n ↦ halfLineInfENN.toReal + ((Φ n + 1 : ℕ) : ℝ)⁻¹)
            atTop (𝓝 halfLineInfENN.toReal) := by
          simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
              (StrictMono.tendsto_atTop fun m n hmn ↦ Nat.add_lt_add_right (hΦ_mono hmn) 1)))
        linarith [ge_of_tendsto hlim_rhs ((partialFunctional_eventually_ge_of_tendsto_weak ha
          (hgLim k) hε).mono fun n hn ↦ hn.trans (hupper n))]
      have hint_W : IntegrableOn (halfLineDensity W) (Ioo 0 (a k)) := by
        refine (integrableOn_partialFunctional_integrand ha (gLim k)).congr ?_
        have hae := hdW_ae k; rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae ⊢
        filter_upwards [hae] with x hx1 hxmem
        rw [halfLineDensity_apply, hx1 hxmem, hW_eq_P k x (Ioo_subset_Icc_self hxmem)]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_W
          (Eventually.of_forall (halfLineDensity_nonneg W)),
        ← partialHalfLineEnergy_def, ← ENNReal.ofReal_toReal hInf_ne_top]
      exact ENNReal.ofReal_le_ofReal hpart_le
    have hIoi_eq : (Ioi (0 : ℝ)).indicator (fun x ↦ ENNReal.ofReal (halfLineDensity W x)) =
        fun x ↦ ⨆ k : ℕ,
          (Ioo (0 : ℝ) (a k)).indicator (fun y ↦ ENNReal.ofReal (halfLineDensity W y)) x := by
      ext x; by_cases hx0 : 0 < x
      · obtain ⟨k, hk⟩ := exists_nat_gt x; rw [indicator_of_mem hx0]
        exact le_antisymm (le_iSup_of_le k (by
            rw [indicator_of_mem (s := Ioo 0 (a k)) ⟨hx0, by dsimp [a]; linarith⟩]))
          (iSup_le fun j ↦ by by_cases hmj : x ∈ Ioo (0 : ℝ) (a j) <;> simp [hmj])
      · rw [indicator_of_notMem hx0]; exact le_antisymm zero_le (iSup_le fun j ↦ by
          rw [indicator_of_notMem (fun (h : x ∈ Ioo (0 : ℝ) (a j)) ↦ hx0 h.1)])
    have hdens : Measurable (halfLineDensity W) := by
      rw [funext (halfLineDensity_apply W)]
      exact (((measurable_deriv W).pow_const 2).add
        (((hW_cont.measurable.pow_const 2).sub measurable_const).pow_const 2 |>.div_const 2)).div
        (continuous_extC.measurable.pow_const 2)
    rw [halfLineEnergyENN_def, ← lintegral_indicator measurableSet_Ioi, hIoi_eq,
      MeasureTheory.lintegral_iSup'
        (fun k ↦ (hdens.ennreal_ofReal.indicator measurableSet_Ioo).aemeasurable)
        (Eventually.of_forall fun x m n hmn ↦ by
          dsimp only; by_cases hm : x ∈ Ioo (0 : ℝ) (a m)
          · rw [indicator_of_mem hm, indicator_of_mem (s := Ioo 0 (a n))
              ⟨hm.1, lt_of_lt_of_le hm.2 (by dsimp [a]; gcongr)⟩]
          · rw [indicator_of_notMem hm]; exact zero_le)]
    exact iSup_le fun k ↦ by rw [lintegral_indicator measurableSet_Ioo]; exact hl_le k
  have hW_ne_zero : ∃ x ∈ Ioi (0 : ℝ), W x ≠ 0 := by
    by_contra hzero; push Not at hzero
    have heq0 : halfLineEnergyENN W = halfLineEnergyENN 0 := by
      rw [halfLineEnergyENN_def, halfLineEnergyENN_def]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [halfLineDensity_apply, halfLineDensity_apply, hzero x hx,
        deriv_eqOn_of_eqOn_Ioi hx hzero]; rfl
    exact absurd (not_lt_of_ge (halfLineEnergyENN_zero ▸ heq0 ▸
      hW_energy_le.trans halfLineInfENN_le_four_fifths)
      (ENNReal.ofReal_lt_one.mpr (by norm_num))) not_false
  let q : ℝ → ℝ := fun t ↦ (1 - W t ^ 2) * W t / extC t ^ 2
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, q t
  obtain ⟨_, hF_deriv, hF_c1⟩ := potentialPrimitive_props hW_cont
  have hc_const : ∀ k : ℕ, ∃ c : ℝ,
      ∀ x ∈ Icc 0 (a k), W x = ∫ t in (0 : ℝ)..x, (c - F t) * extC t ^ 2 := fun k ↦ by
    refine weakEL_to_primitive_formula (by positivity) hW_cont
      (fun n ↦ (isAdmHalfLine_iff.mp (hW_adm (Φ n))).1.continuousOn)
      (fun n x hx ↦ hWseq_Icc (Φ n) x hx) (fun x hx ↦ hW_eq_P k x hx ▸ hW_tend k x hx) (hgLim k)
      (fun n ↦ MemLp.coeFn_toLp (hmem_deriv k (Φ n))) (fun n ↦ hmem_deriv k (Φ n))
      (hdW_ae k) (hW_eq_P k) (fun ψ hψ hψs ↦ ?_)
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn' : k ≤ Φ n := hn.trans (hΦ_mono.id_le n)
    have hsub : Ioo 0 (a k) ⊆ Ioo 0 ((Φ n : ℝ) + 1) :=
      Ioo_subset_Ioo_right (by dsimp [a]; gcongr)
    let f : ℝ → ℝ := fun x ↦
      (deriv (Wseq (Φ n)) x * deriv ψ x + (Wseq (Φ n) x ^ 2 - 1) * Wseq (Φ n) x * ψ x) /
        extC x ^ 2
    have h0 := hW_EL (Φ n) ψ (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) (hψs.trans hsub)
    rw [← integral_indicator measurableSet_Ioo] at h0 ⊢
    have hind : (Ioo 0 (a k)).indicator f = (Ioo 0 ((Φ n : ℝ) + 1)).indicator f := by
      ext x; by_cases hx1 : x ∈ Ioo 0 (a k)
      · rw [indicator_of_mem hx1, indicator_of_mem (hsub hx1)]
      · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx1 (hψs h)
        rw [indicator_of_notMem hx1]; by_cases hx2 : x ∈ Ioo 0 ((Φ n : ℝ) + 1)
        · rw [indicator_of_mem hx2]; simp [f, hev.eq_of_nhds, hev.deriv_eq]
        · rw [indicator_of_notMem hx2]
    rw [hind, h0]
  choose cSeq hcSeq using hc_const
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
  have hW_c2 : ContDiffOn ℝ 2 W (Ici 0) := fun x (hx : 0 ≤ x) ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt x; have hx_lt : x < a k := by dsimp [a]; linarith
    exact ((hHk_c2 k).1.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_Ici_mem_Icc hx_lt) fun y hy ↦ hcSeq k y hy)
      (hcSeq k x ⟨hx, hx_lt.le⟩)
  refine ⟨W, hW_ac, hW_0, hW_Icc, hW_energy_le, hW_ne_zero,
    isHalfLineStaticSol_iff.mpr ⟨hW_c2, hW_0, fun x hx ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := exists_nat_gt x; have hx_lt : x < a k := by dsimp [a]; linarith
  have heq_Ico : ∀ y ∈ Ico 0 (a k), derivWithin W (Ici 0) y / extC y ^ 2 = cSeq k - F y :=
    fun y hy ↦ by
    have hd_W : HasDerivWithinAt W ((cSeq k - F y) * extC y ^ 2) (Ici 0) y :=
      ((hHk_c2 k).2 y).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (Filter.eventually_of_mem (nhdsWithin_Ici_mem_Icc hy.2) fun z hz ↦ hcSeq k z hz) hy.1
    rw [hd_W.derivWithin (uniqueDiffOn_Ici 0 y hy.1),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (extC_pos y).ne')]
  have hmem_x : Ico 0 (a k) ∈ nhdsWithin x (Ici 0) := Filter.mem_of_superset
    (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hx_lt)) self_mem_nhdsWithin)
    fun _ hy ↦ ⟨hy.2, hy.1⟩
  have hd_v : HasDerivWithinAt (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) (-q x) (Ici 0) x :=
    (((hasDerivAt_const x (cSeq k)).sub (hF_deriv x)).congr_deriv
      (by ring)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Filter.eventually_of_mem hmem_x heq_Ico) hx
  rw [hd_v.derivWithin (uniqueDiffOn_Ici 0 x hx)]; dsimp [q]; ring

end GlobalMinimizerAndRegularity

end Papers.arxiv_2012_12452
