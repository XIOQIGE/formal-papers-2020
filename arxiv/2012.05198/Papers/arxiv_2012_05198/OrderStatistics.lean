module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Vuksanovic, A. J. Hildebrand, "On
   cyclic and nontransitive probabilities", arXiv:2012.05198v3, https://arxiv.org/abs/2012.05198v3,
   DOI: https://doi.org/10.2140/involve.2021.14.327. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05198.Defs
public import Papers.arxiv_2012_05198.Auxiliary
public import Papers.arxiv_2012_05198.TripleProb
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Order Statistics of Random Cyclic Triples (Lemma 5.1 & Theorem 3)

Explicit inequality characterizations of the ordered cyclic triple region $C_3^{\mathrm{o}}$,
the uniform probability measure on $C_3$, transport to `TauCeti.orderStatistic`, exact
two-dimensional slice integral formulas, and Theorem 3 identifying the probability density
functions $f_1, f_2, f_3$ of the order statistics of a uniform cyclic triple on `Fin 3 → ℝ`.

## Main declarations

* `mem_orderedCyclicTripleSet_iff_smallest`, `mem_orderedCyclicTripleSet_iff_middle`,
  `mem_orderedCyclicTripleSet_iff_smallest_div`, `mem_orderedCyclicTripleSet_iff_middle_div`,
  `orderedCyclicTripleSet_smallest_intervals_nonempty`,
  `orderedCyclicTripleSet_middle_intervals_nonempty`: Lemma 5.1 characterizing
  $C_3^{\mathrm{o}}$ and interval nonemptiness.
* `isProbabilityMeasure_cond_cyclicSet_three`, `map_finThreeArrow_cond_cyclicSet_three`:
  the uniform probability distribution `ProbabilityTheory.cond volume (cyclicSet 3)` on $C_3$
  and its transport to `ℝ × ℝ × ℝ`.
* `volume_real_orderedCyclicTripleSet`, `map_sorted_cond_cyclicSet_three`:
  $\mathrm{vol}(C_3^{\mathrm{o}}) = p_3 / 6$ and the distribution of sorted order statistics
  $(X_1^*, X_2^*, X_3^*)$ on $\{x \in C_3 : \mathrm{Monotone}\, x\}$.
* `slice_integral_minCyclicDensity`, `slice_integral_midCyclicDensity`,
  `midCyclicDensity_eq_corrected_on_Icc_goldenOmega_one`,
  `midCyclicDensity_proof_line1729_counterexample`: 2D slice area computations and verification of
  the $[\omega, 1]$ branch formula counterexample at $y = 3/4$.
* `map_orderStatistic_zero_cond_cyclicSet_three`, `hasPDF_orderStatistic_zero`,
  `pdf_orderStatistic_zero_ae_eq`, `map_orderStatistic_one_cond_cyclicSet_three`,
  `hasPDF_orderStatistic_one`, `pdf_orderStatistic_one_ae_eq`,
  `map_orderStatistic_two_cond_cyclicSet_three`, `hasPDF_orderStatistic_two`,
  `pdf_orderStatistic_two_ae_eq`: Theorem 3 establishing the Lebesgue densities $f_1, f_2, f_3$
  of `TauCeti.orderStatistic (0/1/2 : Fin 3)` under `ProbabilityTheory.cond volume (cyclicSet 3)`.

## Source correspondence

* Lemma 5.1 (`lem:ordered-cyclic-characterizations`, `eq:smallest-variable-characterization`,
  `eq:middle-variable-characterization`): `mem_orderedCyclicTripleSet_iff_smallest`,
  `mem_orderedCyclicTripleSet_iff_middle`, `mem_orderedCyclicTripleSet_iff_smallest_div`,
  `mem_orderedCyclicTripleSet_iff_middle_div`,
  `orderedCyclicTripleSet_smallest_intervals_nonempty`,
  `orderedCyclicTripleSet_middle_intervals_nonempty` in
  `cyclic-triples-final3.tex`.
* Equation `eq:ordered-cyclic-volume`: `volume_real_orderedCyclicTripleSet`.
* Theorem 3 (`thm:main3`, `eq:min-density`, `eq:middle-density`, `eq:max-density`):
  `hasPDF_orderStatistic_zero`, `pdf_orderStatistic_zero_ae_eq`, `hasPDF_orderStatistic_one`,
  `pdf_orderStatistic_one_ae_eq`, `hasPDF_orderStatistic_two`, `pdf_orderStatistic_two_ae_eq`.

## Formalization Notes

In the proof of Theorem 3 (`cyclic-triples-final3.tex`, line 1729,
`arXiv:2012.05198v3`), the branch for $\omega \le y \le 1$ writes
$\frac{1}{2}\left(\frac{y^3}{2} - \frac{3y}{2} + 1\right)$ with an extraneous leading factor of
$\frac{1}{2}$; the correct slice area is $\frac{1}{2}(y^3 - 3y + 2) = \frac{y^3}{2} - \frac{3y}{2} +
1$, which matches the theorem statement \eqref{eq:middle-density}. Verified at $y = 3/4$ in
`midCyclicDensity_proof_line1729_counterexample`.
-/

public section

namespace Papers.arxiv_2012_05198

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Section 1: Lemma 5.1 (Ordered cyclic triple characterizations) -/

private theorem sq_add_le_one_iff_le_goldenOmega' {x : ℝ} (_hx : 0 ≤ x) :
    x + x ^ 2 ≤ 1 ↔ x ≤ goldenOmega := by
  have hfac : x + x ^ 2 - 1 = (x - goldenOmega) * (x + goldenOmega + 1) := by
    have hω := goldenOmega_sq; nlinarith
  have hpos : 0 < x + goldenOmega + 1 := by linarith [goldenOmega_pos]
  constructor
  · intro h; have hle0 : x - goldenOmega ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hpos
    linarith
  · intro h; have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le; linarith

private theorem one_sub_goldenOmega_pos : 0 < 1 - goldenOmega := sub_pos.mpr goldenOmega_lt_one
private theorem one_sub_goldenOmega_lt_half : 1 - goldenOmega < 1 / 2 := by
  linarith [one_half_lt_goldenOmega]

private theorem quad_three_sub_nonneg_iff {t : ℝ} (_ht1 : t ≤ 1) :
    0 ≤ t ^ 2 - 3 * t + 1 ↔ t ≤ 1 - goldenOmega := by
  have hfac : t ^ 2 - 3 * t + 1 = (t - (1 - goldenOmega)) * (t - (2 + goldenOmega)) := by
    have hω := goldenOmega_sq; nlinarith
  have hneg : t - (2 + goldenOmega) < 0 := by linarith [goldenOmega_pos]
  rw [hfac]
  constructor
  · intro h; by_contra hgt; push Not at hgt
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hneg]
  · exact fun h ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hneg.le

private theorem le_one_sub_div_two_sub_iff {x : ℝ} (hx1 : x ≤ 1) :
    x ≤ (1 - x) / (2 - x) ↔ x ≤ 1 - goldenOmega := by
  rw [le_div_iff₀ (by linarith : 0 < 2 - x), ← quad_three_sub_nonneg_iff hx1]
  constructor <;> intro h <;> linarith

private theorem le_one_sub_two_mul_div_one_sub_iff {y : ℝ} (hy1 : y < 1) :
    y ≤ (1 - 2 * y) / (1 - y) ↔ y ≤ 1 - goldenOmega := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - y), ← quad_three_sub_nonneg_iff hy1.le]
  constructor <;> intro h <;> linarith

/-- Division-free characterization of $C_3^{\mathrm{o}}$ (valid at $y = 0$) in terms of the
smallest coordinate $x$. -/
theorem mem_orderedCyclicTripleSet_iff_smallest {x y z : ℝ} :
    (x, y, z) ∈ orderedCyclicTripleSet ↔
      0 ≤ x ∧ x ≤ goldenOmega ∧ x ≤ y ∧ y ≤ Real.sqrt (1 - x) ∧
        max y ((1 - x) * (1 - y)) ≤ z ∧ z ≤ 1 ∧ y * z ≤ 1 - x := by
  constructor
  · rintro ⟨hcyc, hxy, hyz⟩
    simp only [mem_cyclicTripleSet_iff] at hcyc
    have hx : x ∈ Icc 0 1 := hcyc.mem_Icc 0
    have hy : y ∈ Icc 0 1 := hcyc.mem_Icc 1
    have hz : z ∈ Icc 0 1 := hcyc.mem_Icc 2
    have htry := (isCyclicTriple_iff_of_le hx hy hz hxy hyz).mp hcyc
    have hxx : x + x ^ 2 ≤ 1 := by
      have hmul : x * x ≤ y * z := mul_le_mul hxy (hxy.trans hyz) hx.1 hy.1
      nlinarith [htry.1]
    have hxω : x ≤ goldenOmega := (sq_add_le_one_iff_le_goldenOmega' hx.1).mp hxx
    have hyy : y ^ 2 ≤ 1 - x := by
      have hmul : y * y ≤ y * z := mul_le_mul_of_nonneg_left hyz hy.1
      nlinarith [htry.1]
    exact ⟨hx.1, hxω, hxy, Real.le_sqrt_of_sq_le hyy,
      max_le hyz (by linarith [htry.2]), hz.2, by linarith [htry.1]⟩
  · rintro ⟨hx0, hxω, hxy, hysqrt, hzlow, hz1, hyz⟩
    have hx1 : x ≤ 1 := hxω.trans goldenOmega_lt_one.le
    have hy0 : 0 ≤ y := hx0.trans hxy
    have hy1 : y ≤ 1 := (hysqrt.trans (Real.sqrt_le_sqrt (by linarith))).trans_eq Real.sqrt_one
    have hyz' : y ≤ z := (le_max_left _ _).trans hzlow
    exact ⟨(isCyclicTriple_iff_of_le ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ ⟨hy0.trans hyz', hz1⟩ hxy hyz').mpr
      ⟨by linarith, by linarith [(le_max_right y ((1 - x) * (1 - y))).trans hzlow]⟩,
      hxy, hyz'⟩

/-- Division-free characterization of $C_3^{\mathrm{o}}$ (valid at $y = 0$) in terms of the
middle coordinate $y$. -/
theorem mem_orderedCyclicTripleSet_iff_middle {x y z : ℝ} :
    (x, y, z) ∈ orderedCyclicTripleSet ↔
      0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ min y (1 - y ^ 2) ∧
        max y ((1 - x) * (1 - y)) ≤ z ∧ z ≤ 1 ∧ y * z ≤ 1 - x := by
  constructor
  · rintro ⟨hcyc, hxy, hyz⟩
    simp only [mem_cyclicTripleSet_iff] at hcyc
    have hx : x ∈ Icc 0 1 := hcyc.mem_Icc 0
    have hy : y ∈ Icc 0 1 := hcyc.mem_Icc 1
    have hz : z ∈ Icc 0 1 := hcyc.mem_Icc 2
    have htry := (isCyclicTriple_iff_of_le hx hy hz hxy hyz).mp hcyc
    have hyy : y ^ 2 ≤ 1 - x := by
      have hmul : y * y ≤ y * z := mul_le_mul_of_nonneg_left hyz hy.1
      nlinarith [htry.1]
    exact ⟨hy.1, hy.2, hx.1, le_min hxy (by linarith),
      max_le hyz (by linarith [htry.2]), hz.2, by linarith [htry.1]⟩
  · rintro ⟨hy0, hy1, hx0, hxub, hzlow, hz1, hyz⟩
    have hxy : x ≤ y := hxub.trans (min_le_left _ _)
    have hyz' : y ≤ z := (le_max_left _ _).trans hzlow
    exact ⟨(isCyclicTriple_iff_of_le ⟨hx0, hxy.trans hy1⟩ ⟨hy0, hy1⟩ ⟨hy0.trans hyz', hz1⟩
      hxy hyz').mpr ⟨by linarith, by linarith [(le_max_right y ((1 - x) * (1 - y))).trans hzlow]⟩,
      hxy, hyz'⟩

/-- Division form characterizing $C_3^{\mathrm{o}}$ in terms of the smallest coordinate $x$
when $y > 0$. -/
theorem mem_orderedCyclicTripleSet_iff_smallest_div {x y z : ℝ} (hy : 0 < y) :
    (x, y, z) ∈ orderedCyclicTripleSet ↔
      0 ≤ x ∧ x ≤ goldenOmega ∧ x ≤ y ∧ y ≤ Real.sqrt (1 - x) ∧
        max y ((1 - x) * (1 - y)) ≤ z ∧ z ≤ min 1 ((1 - x) / y) := by
  rw [mem_orderedCyclicTripleSet_iff_smallest, le_min_iff, le_div_iff₀ hy, mul_comm z y]

/-- Division form characterizing $C_3^{\mathrm{o}}$ in terms of the middle coordinate $y$
when $y > 0$. -/
theorem mem_orderedCyclicTripleSet_iff_middle_div {x y z : ℝ} (hy : 0 < y) :
    (x, y, z) ∈ orderedCyclicTripleSet ↔
      0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ min y (1 - y ^ 2) ∧
        max y ((1 - x) * (1 - y)) ≤ z ∧ z ≤ min 1 ((1 - x) / y) := by
  rw [mem_orderedCyclicTripleSet_iff_middle, le_min_iff (a := 1) (b := (1 - x) / y),
    le_div_iff₀ hy, mul_comm z y]

/-- Interval nonemptiness for the smallest-coordinate characterization of $C_3^{\mathrm{o}}$. -/
theorem orderedCyclicTripleSet_smallest_intervals_nonempty :
    0 ≤ goldenOmega ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ goldenOmega → x ≤ Real.sqrt (1 - x)) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ goldenOmega → x ≤ y → y ≤ Real.sqrt (1 - x) →
        max y ((1 - x) * (1 - y)) ≤ 1 ∧
        (0 < y → max y ((1 - x) * (1 - y)) ≤ min 1 ((1 - x) / y))) := by
  refine ⟨goldenOmega_pos.le, fun x hx0 hxω ↦ ?_, fun x y hx0 hxω hxy hysqrt ↦ ?_⟩
  · exact Real.le_sqrt_of_sq_le (by linarith [(sq_add_le_one_iff_le_goldenOmega' hx0).mpr hxω])
  · have hx1 : x ≤ 1 := hxω.trans goldenOmega_lt_one.le
    have hy0 : 0 ≤ y := hx0.trans hxy
    have hy1 : y ≤ 1 :=
      (hysqrt.trans (Real.sqrt_le_sqrt (by linarith))).trans_eq Real.sqrt_one
    have hmax1 : max y ((1 - x) * (1 - y)) ≤ 1 := max_le hy1 (by nlinarith)
    refine ⟨hmax1, fun hypos ↦ le_min hmax1 ((le_div_iff₀ hypos).mpr ?_)⟩
    have hysq : y ^ 2 ≤ 1 - x := by
      calc y ^ 2 ≤ Real.sqrt (1 - x) ^ 2 := pow_le_pow_left₀ hy0 hysqrt 2
        _ = 1 - x := Real.sq_sqrt (by linarith)
    rcases le_total y ((1 - x) * (1 - y)) with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; nlinarith

/-- Interval nonemptiness for the middle-coordinate characterization of $C_3^{\mathrm{o}}$. -/
theorem orderedCyclicTripleSet_middle_intervals_nonempty :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ min y (1 - y ^ 2)) ∧
      (∀ x y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ x → x ≤ min y (1 - y ^ 2) →
        max y ((1 - x) * (1 - y)) ≤ 1 ∧
        (0 < y → max y ((1 - x) * (1 - y)) ≤ min 1 ((1 - x) / y))) := by
  refine ⟨fun y hy0 hy1 ↦ le_min hy0 (by nlinarith), fun x y hy0 hy1 hx0 hxub ↦ ?_⟩
  have hxy : x ≤ y := hxub.trans (min_le_left _ _)
  have hx1 : x ≤ 1 := hxy.trans hy1
  have hmax1 : max y ((1 - x) * (1 - y)) ≤ 1 := max_le hy1 (by nlinarith)
  refine ⟨hmax1, fun hypos ↦ le_min hmax1 ((le_div_iff₀ hypos).mpr ?_)⟩
  have hysq : y ^ 2 ≤ 1 - x := by linarith [hxub.trans (min_le_right _ _)]
  rcases le_total y ((1 - x) * (1 - y)) with hle | hle
  · rw [max_eq_right hle]; nlinarith
  · rw [max_eq_left hle]; nlinarith

/-! ### Section 2: Uniform cyclic triple measure and order statistics -/

private theorem measurePreserving_finThreeArrow_vol :
    MeasurePreserving (TauCeti.finThreeArrow (β := ℝ)) volume volume := by
  rw [MeasureTheory.volume_pi, Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
  exact TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)

private theorem preimage_finThreeArrow_cyclicTripleSet :
    (TauCeti.finThreeArrow (β := ℝ)) ⁻¹' cyclicTripleSet = cyclicSet 3 := by
  ext x
  simp only [mem_preimage, mem_cyclicTripleSet_iff, TauCeti.finThreeArrow_apply,
    mem_cyclicSet_iff, isCyclicTriple_iff]
  have hx : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
  rw [hx]

private theorem preimage_finThreeArrow_orderedCyclicTripleSet :
    (TauCeti.finThreeArrow (β := ℝ)) ⁻¹' orderedCyclicTripleSet =
      {x : Fin 3 → ℝ | x ∈ cyclicSet 3 ∧ Monotone x} := by
  ext x
  simp only [mem_preimage, mem_orderedCyclicTripleSet_iff, mem_cyclicTripleSet_iff,
    TauCeti.finThreeArrow_apply, mem_ofPred_eq, mem_cyclicSet_iff, isCyclicTriple_iff]
  have hx : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
  rw [hx]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨h01, h12⟩ i j hij ↦ ?_, fun h ↦ ⟨h (by decide), h (by decide)⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all
    linarith

private theorem volume_cyclicTripleSet_ne_zero : volume cyclicTripleSet ≠ 0 := fun h0 ↦ by
  have hpos := cyclicProb_three_pos
  rw [cyclicProb_three_eq, Measure.real, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos

private theorem volume_cyclicTripleSet_ne_top : volume cyclicTripleSet ≠ ⊤ := fun htop ↦ by
  have hpos := cyclicProb_three_pos
  rw [cyclicProb_three_eq, Measure.real, htop, ENNReal.toReal_top] at hpos; exact lt_irrefl 0 hpos

/-- `cyclicSet 3` has positive Lebesgue measure. -/
theorem volume_cyclicSet_three_ne_zero : volume (cyclicSet 3) ≠ 0 := by
  rw [volume_cyclicSet_three]; exact volume_cyclicTripleSet_ne_zero

/-- `cyclicSet 3` has finite Lebesgue measure. -/
theorem volume_cyclicSet_three_ne_top : volume (cyclicSet 3) ≠ ⊤ := by
  rw [volume_cyclicSet_three]; exact volume_cyclicTripleSet_ne_top

/-- The conditional Lebesgue measure `ProbabilityTheory.cond volume (cyclicSet 3)` is a
probability measure. -/
theorem isProbabilityMeasure_cond_cyclicSet_three :
    IsProbabilityMeasure (ProbabilityTheory.cond volume (cyclicSet 3)) :=
  cond_isProbabilityMeasure_of_finite
    volume_cyclicSet_three_ne_zero volume_cyclicSet_three_ne_top

/-- Pushing `ProbabilityTheory.cond volume (cyclicSet 3)` forward along `TauCeti.finThreeArrow`
yields `ProbabilityTheory.cond volume cyclicTripleSet`. -/
theorem map_finThreeArrow_cond_cyclicSet_three :
    Measure.map (TauCeti.finThreeArrow (β := ℝ)) (ProbabilityTheory.cond volume (cyclicSet 3)) =
      ProbabilityTheory.cond volume cyclicTripleSet := by
  have hm3 : MeasurableSet (cyclicSet 3) := by
    rw [← preimage_finThreeArrow_cyclicTripleSet]
    exact measurableSet_cyclicTripleSet.preimage TauCeti.finThreeArrow.measurable
  ext S hS
  rw [Measure.map_apply TauCeti.finThreeArrow.measurable hS, cond_apply hm3,
    cond_apply measurableSet_cyclicTripleSet, volume_cyclicSet_three]
  have hpre : (TauCeti.finThreeArrow (β := ℝ)) ⁻¹' (cyclicTripleSet ∩ S) =
      cyclicSet 3 ∩ (TauCeti.finThreeArrow (β := ℝ)) ⁻¹' S := by
    ext x; simp [preimage_finThreeArrow_cyclicTripleSet]
  rw [← hpre, measurePreserving_finThreeArrow_vol.measure_preimage
    (measurableSet_cyclicTripleSet.inter hS).nullMeasurableSet]

private noncomputable def triMin (p : ℝ × ℝ × ℝ) : ℝ := min p.1 (min p.2.1 p.2.2)
private noncomputable def triMax (p : ℝ × ℝ × ℝ) : ℝ := max p.1 (max p.2.1 p.2.2)
private noncomputable def triMid (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 + p.2.1 + p.2.2 - triMin p - triMax p
private noncomputable def triSort (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (triMin p, triMid p, triMax p)

private theorem continuous_triMin : Continuous triMin :=
  continuous_fst.min
    ((continuous_fst.comp continuous_snd).min (continuous_snd.comp continuous_snd))
private theorem continuous_triMax : Continuous triMax :=
  continuous_fst.max
    ((continuous_fst.comp continuous_snd).max (continuous_snd.comp continuous_snd))
private theorem continuous_triMid : Continuous triMid :=
  (((continuous_fst.add (continuous_fst.comp continuous_snd)).add
    (continuous_snd.comp continuous_snd)).sub continuous_triMin).sub continuous_triMax
private theorem measurable_triSort : Measurable triSort :=
  (continuous_triMin.prodMk (continuous_triMid.prodMk continuous_triMax)).measurable

private theorem orderStatistic_zero_eq_triMin (x : Fin 3 → ℝ) :
    TauCeti.orderStatistic (0 : Fin 3) x = triMin (TauCeti.finThreeArrow x) := by
  rw [TauCeti.orderStatistic_zero, TauCeti.finThreeArrow_apply, triMin]
  refine le_antisymm
    (le_min (Finset.inf'_le x (Finset.mem_univ 0))
      (le_min (Finset.inf'_le x (Finset.mem_univ 1)) (Finset.inf'_le x (Finset.mem_univ 2))))
    (Finset.le_inf' Finset.univ_nonempty x fun i _ ↦ by
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _))

private theorem orderStatistic_two_eq_triMax (x : Fin 3 → ℝ) :
    TauCeti.orderStatistic (2 : Fin 3) x = triMax (TauCeti.finThreeArrow x) := by
  change TauCeti.orderStatistic (Fin.last 2) x = _
  rw [TauCeti.orderStatistic_last, TauCeti.finThreeArrow_apply, triMax]
  refine le_antisymm
    (Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ by
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _))
    (max_le (Finset.le_sup' x (Finset.mem_univ 0))
      (max_le (Finset.le_sup' x (Finset.mem_univ 1)) (Finset.le_sup' x (Finset.mem_univ 2))))

private theorem orderStatistic_one_eq_triMid (x : Fin 3 → ℝ) :
    TauCeti.orderStatistic (1 : Fin 3) x = triMid (TauCeti.finThreeArrow x) := by
  have hsum : ∑ k : Fin 3, TauCeti.orderStatistic k x = ∑ i : Fin 3, x i := by
    simpa [TauCeti.orderStatistic_def] using
      Fintype.sum_equiv (Tuple.sort x) (fun k ↦ x (Tuple.sort x k)) x (fun _ ↦ rfl)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, orderStatistic_zero_eq_triMin,
    orderStatistic_two_eq_triMax, TauCeti.finThreeArrow_apply] at hsum
  simp only [triMid, TauCeti.finThreeArrow_apply]
  linarith

private theorem sortedFinThree_eq_triSort (x : Fin 3 → ℝ) :
    (fun k : Fin 3 ↦ TauCeti.orderStatistic k x) =
      TauCeti.finThreeArrow.symm (triSort (TauCeti.finThreeArrow x)) := by
  ext k; rw [TauCeti.finThreeArrow_symm_apply]
  fin_cases k
  · exact orderStatistic_zero_eq_triMin x
  · exact orderStatistic_one_eq_triMid x
  · exact orderStatistic_two_eq_triMax x

private theorem triSort_eq_self {p : ℝ × ℝ × ℝ} (h12 : p.1 ≤ p.2.1) (h23 : p.2.1 ≤ p.2.2) :
    triSort p = p := by
  rcases p with ⟨x, y, z⟩; dsimp only at h12 h23
  have hmin : triMin (x, y, z) = x := by simp only [triMin, min_eq_left h23, min_eq_left h12]
  have hmax : triMax (x, y, z) = z := by
    simp only [triMax, max_eq_right h23, max_eq_right (h12.trans h23)]
  have hmid : triMid (x, y, z) = y := by simp only [triMid, hmin, hmax]; ring
  simp only [triSort, hmin, hmid, hmax]

private theorem triSort_swapYZ (p : ℝ × ℝ × ℝ) : triSort (p.1, p.2.2, p.2.1) = triSort p := by
  dsimp only [triSort]
  refine Prod.ext (by simp only [triMin, min_comm p.2.2 p.2.1]) (Prod.ext ?_ ?_)
  · simp only [triMid, triMin, triMax, min_comm, max_comm]; ring
  · simp only [triMax, max_comm p.2.2 p.2.1]

private theorem triSort_swapXY (p : ℝ × ℝ × ℝ) : triSort (p.2.1, p.1, p.2.2) = triSort p := by
  dsimp only [triSort]
  refine Prod.ext (by simp only [triMin, min_left_comm]) (Prod.ext ?_ ?_)
  · simp only [triMid, triMin, triMax, min_left_comm, max_left_comm]; ring
  · simp only [triMax, max_left_comm]

private theorem triSort_rotate (p : ℝ × ℝ × ℝ) : triSort (p.2.1, p.2.2, p.1) = triSort p :=
  (triSort_swapYZ (p.2.1, p.1, p.2.2)).trans (triSort_swapXY p)

private theorem triSort_rotate' (p : ℝ × ℝ × ℝ) : triSort (p.2.2, p.1, p.2.1) = triSort p :=
  (triSort_swapXY (p.1, p.2.2, p.2.1)).trans (triSort_swapYZ p)

private theorem triSort_reverse (p : ℝ × ℝ × ℝ) : triSort (p.2.2, p.2.1, p.1) = triSort p :=
  (triSort_swapYZ (p.2.2, p.1, p.2.1)).trans (triSort_rotate' p)

private theorem triMin_compl (p : ℝ × ℝ × ℝ) :
    triMin (1 - p.1, 1 - p.2.1, 1 - p.2.2) = 1 - triMax p := by
  simp only [triMin, triMax]
  rcases le_total p.1 p.2.1 with hxy | hyx <;> rcases le_total p.2.1 p.2.2 with hyz | hzy <;>
    rcases le_total p.1 p.2.2 with hxz | hzx <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

private theorem volume_eq_of_subset_diff_null' {A B N : Set (ℝ × ℝ × ℝ)}
    (hAB : A ⊆ B) (hBN : B ⊆ A ∪ N) (hN : volume N = 0) : volume A = volume B := by
  refine le_antisymm (measure_mono hAB) ?_
  calc volume B ≤ volume (A ∪ N) := measure_mono hBN
    _ ≤ volume A + volume N := measure_union_le A N
    _ = volume A := by rw [hN, add_zero]

private def strictOrderedCyclicTripleSet : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ orderedCyclicTripleSet ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2}

private theorem measurableSet_strictOrderedCyclicTripleSet :
    MeasurableSet strictOrderedCyclicTripleSet := by
  have h : strictOrderedCyclicTripleSet = orderedCyclicTripleSet ∩
      {p : ℝ × ℝ × ℝ | p.1 < p.2.1} ∩ {p : ℝ × ℝ × ℝ | p.2.1 < p.2.2} := by
    ext ⟨x, y, z⟩; simp only [strictOrderedCyclicTripleSet, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [h]
  exact (measurableSet_orderedCyclicTripleSet.inter
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))).inter
    (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))

private theorem chamber_measure_eq (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hmp : MeasurePreserving φ volume volume)
    (hcyc : ∀ p, φ p ∈ cyclicTripleSet ↔ p ∈ cyclicTripleSet)
    (hord : ∀ p, triSort (φ p) = triSort p)
    (C : Set (ℝ × ℝ × ℝ)) (hC : ∀ p, p ∈ C ↔ (φ p).1 < (φ p).2.1 ∧ (φ p).2.1 < (φ p).2.2)
    {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S) :
    volume ((cyclicTripleSet ∩ C) ∩ triSort ⁻¹' S) =
      volume (strictOrderedCyclicTripleSet ∩ S) := by
  have hpre : (cyclicTripleSet ∩ C) ∩ triSort ⁻¹' S =
      φ ⁻¹' (strictOrderedCyclicTripleSet ∩ S) := by
    ext p
    simp only [mem_inter_iff, mem_preimage, strictOrderedCyclicTripleSet,
      mem_orderedCyclicTripleSet_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hp, hpC⟩, hpS⟩
      have hlt := (hC p).mp hpC
      have hpS' : φ p ∈ S := by rwa [← hord p, triSort_eq_self hlt.1.le hlt.2.le] at hpS
      exact ⟨⟨⟨(hcyc p).mpr hp, hlt.1.le, hlt.2.le⟩, hlt⟩, hpS'⟩
    · rintro ⟨⟨⟨hφcyc, _, _⟩, hlt⟩, hpS⟩
      refine ⟨⟨(hcyc p).mp hφcyc, (hC p).mpr hlt⟩, ?_⟩
      rwa [← hord p, triSort_eq_self hlt.1.le hlt.2.le]
  rw [hpre]
  exact hmp.measure_preimage (measurableSet_strictOrderedCyclicTripleSet.inter hS).nullMeasurableSet

private theorem volume_cyclicTripleSet_inter_preimage_triSort
    {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S) :
    volume (cyclicTripleSet ∩ triSort ⁻¹' S) = 6 * volume (orderedCyclicTripleSet ∩ S) := by
  let C₁ : Set (ℝ × ℝ × ℝ) := {p | p.1 < p.2.1 ∧ p.2.1 < p.2.2}
  let C₂ : Set (ℝ × ℝ × ℝ) := {p | p.1 < p.2.2 ∧ p.2.2 < p.2.1}
  let C₃ : Set (ℝ × ℝ × ℝ) := {p | p.2.1 < p.1 ∧ p.1 < p.2.2}
  let C₄ : Set (ℝ × ℝ × ℝ) := {p | p.2.1 < p.2.2 ∧ p.2.2 < p.1}
  let C₅ : Set (ℝ × ℝ × ℝ) := {p | p.2.2 < p.1 ∧ p.1 < p.2.1}
  let C₆ : Set (ℝ × ℝ × ℝ) := {p | p.2.2 < p.2.1 ∧ p.2.1 < p.1}
  have m1 : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.1) := measurable_fst
  have m2 : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := measurable_fst.comp measurable_snd
  have m3 : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := measurable_snd.comp measurable_snd
  let A (C : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) := (cyclicTripleSet ∩ C) ∩ triSort ⁻¹' S
  have hAm : ∀ {C}, MeasurableSet C → MeasurableSet (A C) := fun hC ↦
    (measurableSet_cyclicTripleSet.inter hC).inter (hS.preimage measurable_triSort)
  have hv₁ : volume (A C₁) = volume (strictOrderedCyclicTripleSet ∩ S) :=
    chamber_measure_eq id (MeasurePreserving.id _) (fun _ ↦ Iff.rfl) (fun _ ↦ rfl) C₁
      (fun _ ↦ Iff.rfl) hS
  have hv₂ : volume (A C₂) = volume (strictOrderedCyclicTripleSet ∩ S) :=
    chamber_measure_eq (fun p ↦ (p.1, p.2.2, p.2.1)) measurePreserving_swapYZTriple
      (fun p ↦ ⟨fun h ↦ h.swap_yz, fun h ↦ h.swap_yz⟩) triSort_swapYZ C₂ (fun _ ↦ Iff.rfl) hS
  have hv₃ : volume (A C₃) = volume (strictOrderedCyclicTripleSet ∩ S) :=
    chamber_measure_eq (fun p ↦ (p.2.1, p.1, p.2.2)) measurePreserving_swapXYTriple
      (fun p ↦ ⟨fun h ↦ h.swap_xy, fun h ↦ h.swap_xy⟩) triSort_swapXY C₃ (fun _ ↦ Iff.rfl) hS
  have hv₄ : volume (A C₄) = volume (strictOrderedCyclicTripleSet ∩ S) :=
    chamber_measure_eq (fun p ↦ (p.2.1, p.2.2, p.1)) measurePreserving_rotateTriple
      (fun p ↦ ⟨fun h ↦ h.rotate', fun h ↦ h.rotate⟩) triSort_rotate C₄ (fun _ ↦ Iff.rfl) hS
  have hv₅ : volume (A C₅) = volume (strictOrderedCyclicTripleSet ∩ S) :=
    chamber_measure_eq (fun p ↦ (p.2.2, p.1, p.2.1)) measurePreserving_rotateTriple'
      (fun p ↦ ⟨fun h ↦ h.rotate, fun h ↦ h.rotate'⟩) triSort_rotate' C₅ (fun _ ↦ Iff.rfl) hS
  have hv₆ : volume (A C₆) = volume (strictOrderedCyclicTripleSet ∩ S) :=
    chamber_measure_eq (fun p ↦ (p.2.2, p.2.1, p.1)) measurePreserving_reverseTriple
      (fun p ↦ ⟨fun h ↦ h.reverse, fun h ↦ h.reverse⟩) triSort_reverse C₆ (fun _ ↦ Iff.rfl) hS
  have hunion : volume (A C₁ ∪ A C₂ ∪ A C₃ ∪ A C₄ ∪ A C₅ ∪ A C₆) =
      volume (cyclicTripleSet ∩ triSort ⁻¹' S) := by
    refine volume_eq_of_subset_diff_null'
      (by rintro p (((((hp | hp) | hp) | hp) | hp) | hp) <;> exact ⟨hp.1.1, hp.2⟩) ?_
      (measure_union_null (measure_union_null volume_diag_fst_snd volume_diag_fst_thd)
        volume_diag_snd_thd)
    rintro ⟨x, y, z⟩ ⟨hcyc, hS'⟩
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rcases lt_trichotomy y z with hyz | rfl | hzy
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hcyc, hxy, hyz⟩, hS'⟩)))))
      · exact Or.inr (Or.inr rfl)
      · rcases lt_trichotomy x z with hxz | rfl | hzx
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hcyc, hxz, hzy⟩, hS'⟩)))))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hcyc, hzx, hxy⟩, hS'⟩))
    · exact Or.inr (Or.inl (Or.inl rfl))
    · rcases lt_trichotomy y z with hyz | rfl | hzy
      · rcases lt_trichotomy x z with hxz | rfl | hzx
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hcyc, hyx, hxz⟩, hS'⟩))))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hcyc, hyz, hzx⟩, hS'⟩)))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr ⟨⟨hcyc, hzy, hyx⟩, hS'⟩)
  have hd12 : Disjoint (A C₁) (A C₂) :=
    disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.1.2.2, h2.1.2.2]
  have hd13 : Disjoint (A C₁ ∪ A C₂) (A C₃) := disjoint_left.mpr fun p h12 h3 ↦ by
    rcases h12 with h | h <;> linarith [h.1.2.1, h.1.2.2, h3.1.2.1, h3.1.2.2]
  have hd14 : Disjoint (A C₁ ∪ A C₂ ∪ A C₃) (A C₄) := disjoint_left.mpr fun p h13 h4 ↦ by
    rcases h13 with (h | h) | h <;> linarith [h.1.2.1, h.1.2.2, h4.1.2.1, h4.1.2.2]
  have hd15 : Disjoint (A C₁ ∪ A C₂ ∪ A C₃ ∪ A C₄) (A C₅) :=
    disjoint_left.mpr fun p h14 h5 ↦ by
      rcases h14 with ((h | h) | h) | h <;> linarith [h.1.2.1, h.1.2.2, h5.1.2.1, h5.1.2.2]
  have hd16 : Disjoint (A C₁ ∪ A C₂ ∪ A C₃ ∪ A C₄ ∪ A C₅) (A C₆) :=
    disjoint_left.mpr fun p h15 h6 ↦ by
      rcases h15 with (((h | h) | h) | h) | h <;> linarith [h.1.2.1, h.1.2.2, h6.1.2.1, h6.1.2.2]
  have hsum : volume (cyclicTripleSet ∩ triSort ⁻¹' S) =
      6 * volume (strictOrderedCyclicTripleSet ∩ S) := by
    rw [← hunion,
      measure_union hd16 (hAm ((measurableSet_lt m3 m2).inter (measurableSet_lt m2 m1))),
      measure_union hd15 (hAm ((measurableSet_lt m3 m1).inter (measurableSet_lt m1 m2))),
      measure_union hd14 (hAm ((measurableSet_lt m2 m3).inter (measurableSet_lt m3 m1))),
      measure_union hd13 (hAm ((measurableSet_lt m2 m1).inter (measurableSet_lt m1 m3))),
      measure_union hd12 (hAm ((measurableSet_lt m1 m3).inter (measurableSet_lt m3 m2))),
      hv₁, hv₂, hv₃, hv₄, hv₅, hv₆]
    ring
  have hstrict : volume (strictOrderedCyclicTripleSet ∩ S) =
      volume (orderedCyclicTripleSet ∩ S) := by
    refine volume_eq_of_subset_diff_null' (fun p hp ↦ ⟨hp.1.1, hp.2⟩) (fun p ⟨⟨hc, h1, h2⟩, hs⟩ ↦
      if h1' : p.1 = p.2.1 then Or.inr (Or.inl h1')
      else if h2' : p.2.1 = p.2.2 then Or.inr (Or.inr h2')
      else Or.inl ⟨⟨⟨hc, h1, h2⟩, lt_of_le_of_ne h1 h1', lt_of_le_of_ne h2 h2'⟩, hs⟩)
      (measure_union_null volume_diag_fst_snd volume_diag_snd_thd)
  rw [hsum, hstrict]

/-- Lebesgue volume of the ordered cyclic triple region:
$\mathrm{vol}(C_3^{\mathrm{o}}) = p_3 / 6$. -/
theorem volume_real_orderedCyclicTripleSet :
    volume.real orderedCyclicTripleSet = cyclicProb 3 / 6 := by
  have h := volume_cyclicTripleSet_inter_preimage_triSort MeasurableSet.univ
  simp only [preimage_univ, inter_univ] at h
  have hreal := congr_arg ENNReal.toReal h
  rw [ENNReal.toReal_mul, show (6 : ℝ≥0∞).toReal = 6 by norm_num] at hreal
  change volume.real cyclicTripleSet = 6 * volume.real orderedCyclicTripleSet at hreal
  rw [cyclicProb_three_eq]; linarith

private theorem map_triSort_cond_cyclicTripleSet :
    Measure.map triSort (ProbabilityTheory.cond volume cyclicTripleSet) =
      ProbabilityTheory.cond volume orderedCyclicTripleSet := by
  ext S hS
  rw [Measure.map_apply measurable_triSort hS,
    cond_apply measurableSet_cyclicTripleSet, cond_apply measurableSet_orderedCyclicTripleSet]
  have h0 := volume_cyclicTripleSet_inter_preimage_triSort MeasurableSet.univ
  simp only [preimage_univ, inter_univ] at h0
  rw [volume_cyclicTripleSet_inter_preimage_triSort hS, h0,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  calc ((6 : ℝ≥0∞)⁻¹ * (volume orderedCyclicTripleSet)⁻¹) *
        (6 * volume (orderedCyclicTripleSet ∩ S))
      = (volume orderedCyclicTripleSet)⁻¹ *
          ((6 : ℝ≥0∞)⁻¹ * 6 * volume (orderedCyclicTripleSet ∩ S)) := by ring
    _ = (volume orderedCyclicTripleSet)⁻¹ * volume (orderedCyclicTripleSet ∩ S) := by
        rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The sorted order-statistic vector `(fun k : Fin 3 ↦ TauCeti.orderStatistic k x)` of a
uniform cyclic triple on `Fin 3 → ℝ` is uniformly distributed on
`{x : Fin 3 → ℝ | x ∈ cyclicSet 3 ∧ Monotone x}`. -/
theorem map_sorted_cond_cyclicSet_three :
    Measure.map (fun x (k : Fin 3) ↦ TauCeti.orderStatistic k x)
      (ProbabilityTheory.cond volume (cyclicSet 3)) =
      ProbabilityTheory.cond volume {x : Fin 3 → ℝ | x ∈ cyclicSet 3 ∧ Monotone x} := by
  have hfun : (fun x (k : Fin 3) ↦ TauCeti.orderStatistic k x) =
      TauCeti.finThreeArrow.symm ∘ triSort ∘ TauCeti.finThreeArrow := by
    ext x k; exact congrFun (sortedFinThree_eq_triSort x) k
  rw [hfun, ← Measure.map_map TauCeti.finThreeArrow.symm.measurable
      (measurable_triSort.comp TauCeti.finThreeArrow.measurable),
    ← Measure.map_map measurable_triSort TauCeti.finThreeArrow.measurable,
    map_finThreeArrow_cond_cyclicSet_three, map_triSort_cond_cyclicTripleSet]
  have hord3 : MeasurableSet {x : Fin 3 → ℝ | x ∈ cyclicSet 3 ∧ Monotone x} := by
    rw [← preimage_finThreeArrow_orderedCyclicTripleSet]
    exact measurableSet_orderedCyclicTripleSet.preimage TauCeti.finThreeArrow.measurable
  ext S hS
  rw [Measure.map_apply TauCeti.finThreeArrow.symm.measurable hS,
    cond_apply measurableSet_orderedCyclicTripleSet, cond_apply hord3]
  have hvol_eq : volume orderedCyclicTripleSet =
      volume {x : Fin 3 → ℝ | x ∈ cyclicSet 3 ∧ Monotone x} := by
    rw [← preimage_finThreeArrow_orderedCyclicTripleSet]
    exact (measurePreserving_finThreeArrow_vol.measure_preimage
      measurableSet_orderedCyclicTripleSet.nullMeasurableSet).symm
  have hpre : (TauCeti.finThreeArrow (β := ℝ)).symm ⁻¹'
      ({x : Fin 3 → ℝ | x ∈ cyclicSet 3 ∧ Monotone x} ∩ S) =
      orderedCyclicTripleSet ∩ (TauCeti.finThreeArrow (β := ℝ)).symm ⁻¹' S := by
    ext p; simp only [mem_preimage, mem_inter_iff, ← preimage_finThreeArrow_orderedCyclicTripleSet,
      MeasurableEquiv.apply_symm_apply]
  rw [hvol_eq, ← hpre, measurePreserving_finThreeArrow_vol.symm.measure_preimage
    (hord3.inter hS).nullMeasurableSet]

/-! ### Section 3: Slice integrals, densities, and line 1729 discrepancy counterexample -/

private theorem integral_affine (c m a b : ℝ) :
    ∫ t in a..b, (c + m * t) = c * (b - a) + m * (b ^ 2 - a ^ 2) / 2 := by
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ m * t) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id]
  ring

private theorem integral_div_sub_id {c a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y in a..b, (c / y - y) = c * (Real.log b - Real.log a) - (b ^ 2 - a ^ 2) / 2 := by
  have hcont : ContinuousOn (fun y : ℝ ↦ c / y) (uIcc a b) := by
    refine continuousOn_const.div continuousOn_id fun y hy ↦ ?_
    rw [mem_uIcc] at hy
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ y) volume a b := continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub hcont.intervalIntegrable hi2,
    show (fun y : ℝ ↦ c / y) = fun y ↦ c * y⁻¹ by ext y; ring,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb,
    Real.log_div hb.ne' ha.ne', integral_id]

private theorem log_sqrt_one_sub {x : ℝ} (hx : 0 < 1 - x) :
    Real.log (Real.sqrt (1 - x)) = Real.log (1 - x) / 2 := by
  have hpow := Real.log_pow (Real.sqrt (1 - x)) 2
  rw [Real.sq_sqrt hx.le] at hpow; norm_num at hpow; linarith

private theorem continuousOn_min_slice {x a b : ℝ} (hx0 : 0 < x) (hxa : x ≤ a) :
    ContinuousOn (fun y : ℝ ↦ min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) (Icc a b) :=
  (continuousOn_const.inf (continuousOn_const.div continuousOn_id
    (fun _ hy ↦ by dsimp; linarith [hx0, hxa, hy.1]))).sub
    (continuous_id.max (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn

private theorem continuous_mid_slice (y : ℝ) :
    Continuous (fun x : ℝ ↦ min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) :=
  (continuous_const.min ((continuous_const.sub continuous_id).div_const y)).sub
    (continuous_const.max ((continuous_const.sub continuous_id).mul continuous_const))

private theorem ae_notMem_pair (a b : ℝ) : ∀ᵐ x ∂volume, x ∉ ({a, b} : Set ℝ) := by
  have hnull : volume ({a, b} : Set ℝ) = 0 :=
    measure_union_null (measure_singleton a) (measure_singleton b)
  rw [ae_iff]; convert hnull using 2
  ext x; simp only [mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]; tauto

private theorem measurableSet_Icc_pred (a b : ℝ) : MeasurableSet {x : ℝ | a ≤ x ∧ x ≤ b} :=
  (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)

private theorem measurableSet_Ioc_pred (a b : ℝ) : MeasurableSet {x : ℝ | a < x ∧ x ≤ b} :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)

private theorem minCyclicDensity_apply (x : ℝ) :
    minCyclicDensity x =
      if 0 ≤ x ∧ x ≤ 1 - goldenOmega then
        (3 / cyclicProb 3) *
          (x ^ 3 - 3 * x ^ 2 + (1 - x) / (2 - x) - (1 - x) * Real.log (1 - x))
      else if 1 - goldenOmega < x ∧ x ≤ 1 / 2 then
        (3 / cyclicProb 3) * (x ^ 2 - 3 * x + 1 - (1 - x) * Real.log (1 - x))
      else if 1 / 2 < x ∧ x ≤ goldenOmega then
        (3 / cyclicProb 3) *
          (x ^ 2 + x - 1 + (1 - x) * Real.log (1 - x) - 2 * (1 - x) * Real.log x)
      else 0 := by
  rw [one_sub_goldenOmega, goldenOmega_def]; rfl

private theorem minCyclicDensity_b1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - goldenOmega) :
    minCyclicDensity x =
      (3 / cyclicProb 3) *
        (x ^ 3 - 3 * x ^ 2 + (1 - x) / (2 - x) - (1 - x) * Real.log (1 - x)) := by
  rw [minCyclicDensity_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hx0, hx1⟩))]

private theorem minCyclicDensity_b3 {x : ℝ} (hx_half : 1 / 2 < x) (hxω : x ≤ goldenOmega) :
    minCyclicDensity x =
      (3 / cyclicProb 3) *
        (x ^ 2 + x - 1 + (1 - x) * Real.log (1 - x) - 2 * (1 - x) * Real.log x) := by
  rw [minCyclicDensity_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim
      ((one_sub_goldenOmega_lt_half.trans hx_half).not_ge h.2)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hx_half.not_ge h.2)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hx_half, hxω⟩))]

private theorem midCyclicDensity_apply (x : ℝ) :
    midCyclicDensity x =
      if 0 ≤ x ∧ x ≤ 1 - goldenOmega then (3 / cyclicProb 3) * (3 * x ^ 2 - x ^ 3)
      else if 1 - goldenOmega < x ∧ x ≤ 1 / 2 then
        (6 / cyclicProb 3) * (3 * x - x ^ 2 - 1 / (2 * (1 - x)))
      else if 1 / 2 < x ∧ x ≤ 1 then
        if 0 ≤ 1 - x ∧ 1 - x ≤ 1 - goldenOmega then
          (3 / cyclicProb 3) * (3 * (1 - x) ^ 2 - (1 - x) ^ 3)
        else (6 / cyclicProb 3) * (3 * (1 - x) - (1 - x) ^ 2 - 1 / (2 * x))
      else 0 := by
  rw [one_sub_goldenOmega]; rfl

private theorem midCyclicDensity_b1 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 - goldenOmega) :
    midCyclicDensity y = (3 / cyclicProb 3) * (3 * y ^ 2 - y ^ 3) := by
  rw [midCyclicDensity_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hy0, hy1⟩))]

private theorem measurable_minCyclicDensity : Measurable minCyclicDensity := by
  have h1x : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  have hlog1x : Measurable (fun x : ℝ ↦ Real.log (1 - x)) := Real.measurable_log.comp h1x
  change Measurable (fun x ↦ minCyclicDensity x); simp_rw [minCyclicDensity_apply]
  refine (measurable_const.mul ((((measurable_id.pow_const 3).sub
      (measurable_const.mul (measurable_id.pow_const 2))).add
      (h1x.div (measurable_const.sub measurable_id))).sub (h1x.mul hlog1x))).ite
    (measurableSet_Icc_pred _ _)
    ((measurable_const.mul ((((measurable_id.pow_const 2).sub
        (measurable_const.mul measurable_id)).add measurable_const).sub (h1x.mul hlog1x))).ite
      (measurableSet_Ioc_pred _ _)
      ((measurable_const.mul (((((measurable_id.pow_const 2).add measurable_id).sub
          measurable_const).add (h1x.mul hlog1x)).sub
          ((measurable_const.mul h1x).mul Real.measurable_log))).ite
        (measurableSet_Ioc_pred _ _) measurable_const))

private theorem measurable_midCyclicDensity : Measurable midCyclicDensity := by
  have h1x : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  have hm2a : MeasurableSet {x : ℝ | 0 ≤ 1 - x ∧ 1 - x ≤ 1 - goldenOmega} :=
    (measurableSet_le measurable_const h1x).inter (measurableSet_le h1x measurable_const)
  change Measurable (fun x ↦ midCyclicDensity x); simp_rw [midCyclicDensity_apply]
  refine (measurable_const.mul ((measurable_const.mul (measurable_id.pow_const 2)).sub
      (measurable_id.pow_const 3))).ite (measurableSet_Icc_pred _ _)
    ((measurable_const.mul (((measurable_const.mul measurable_id).sub
        (measurable_id.pow_const 2)).sub (measurable_const.div (measurable_const.mul h1x)))).ite
      (measurableSet_Ioc_pred _ _)
      (((measurable_const.mul ((measurable_const.mul (h1x.pow_const 2)).sub
          (h1x.pow_const 3))).ite hm2a
        (measurable_const.mul (((measurable_const.mul h1x).sub (h1x.pow_const 2)).sub
          (measurable_const.div (measurable_const.mul measurable_id))))).ite
        (measurableSet_Ioc_pred _ _) measurable_const))

private theorem measurable_maxCyclicDensity : Measurable maxCyclicDensity := by
  have h : maxCyclicDensity = fun x ↦ minCyclicDensity (1 - x) := by
    ext x; exact maxCyclicDensity_apply x
  rw [h]; exact measurable_minCyclicDensity.comp (measurable_const.sub measurable_id)

/-- `minCyclicDensity` vanishes outside $[0, \omega]$. -/
theorem minCyclicDensity_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Icc (0 : ℝ) goldenOmega) :
    minCyclicDensity x = 0 := by
  rw [minCyclicDensity_apply,
    ite_eq_right_iff.mpr (fun h ↦ False.elim <|
      hx ⟨h.1, h.2.trans (by linarith [one_half_lt_goldenOmega])⟩),
    ite_eq_right_iff.mpr (fun h ↦ False.elim <|
      hx ⟨by linarith [one_sub_goldenOmega_pos], h.2.trans one_half_lt_goldenOmega.le⟩),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hx ⟨by linarith, h.2⟩))]

/-- `midCyclicDensity` vanishes outside $[0, 1]$. -/
theorem midCyclicDensity_eq_zero_of_notMem {y : ℝ} (hy : y ∉ Icc (0 : ℝ) 1) :
    midCyclicDensity y = 0 := by
  rw [midCyclicDensity_apply,
    ite_eq_right_iff.mpr (fun h ↦ False.elim <|
      hy ⟨h.1, h.2.trans (by linarith [goldenOmega_pos])⟩),
    ite_eq_right_iff.mpr (fun h ↦ False.elim <|
      hy ⟨by linarith [one_sub_goldenOmega_pos], h.2.trans (by norm_num)⟩),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hy ⟨by linarith, h.2⟩))]

/-- `maxCyclicDensity` vanishes outside $[1 - \omega, 1]$. -/
theorem maxCyclicDensity_eq_zero_of_notMem {z : ℝ} (hz : z ∉ Icc (1 - goldenOmega) 1) :
    maxCyclicDensity z = 0 := by
  rw [maxCyclicDensity_apply]
  exact minCyclicDensity_eq_zero_of_notMem fun h ↦ hz ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem slice_integral_minCyclicDensity_zero :
    (6 / cyclicProb 3) * ∫ y in (0 : ℝ)..Real.sqrt (1 - 0),
      (min 1 ((1 - (0 : ℝ)) / y) - max y ((1 - (0 : ℝ)) * (1 - y))) = minCyclicDensity 0 := by
  rw [show Real.sqrt (1 - (0 : ℝ)) = 1 by norm_num]
  have heq : ∫ y in (0 : ℝ)..1, (min 1 ((1 - (0 : ℝ)) / y) - max y ((1 - (0 : ℝ)) * (1 - y))) =
      ∫ y in (0 : ℝ)..1, (1 - max y (1 - y)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [min_eq_left ((one_le_div hy.1).mpr (by linarith [hy.2]))]; ring_nf
  have hcont : Continuous (fun y : ℝ ↦ 1 - max y (1 - y)) :=
    continuous_const.sub (continuous_id.max (continuous_const.sub continuous_id))
  rw [heq, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ y in (0 : ℝ)..(1 / 2), (1 - max y (1 - y)) = ∫ y in (0 : ℝ)..(1 / 2), y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hy
    rw [max_eq_right (by linarith [hy.2])]; ring
  have h2 : ∫ y in (1 / 2 : ℝ)..1, (1 - max y (1 - y)) = ∫ y in (1 / 2 : ℝ)..1, (1 - y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hy
    rw [max_eq_left (by linarith [hy.1])]
  rw [h1, h2, integral_id, show (fun y : ℝ ↦ 1 - y) = fun y ↦ 1 + (-1) * y by ext y; ring,
    integral_affine, minCyclicDensity_b1 le_rfl one_sub_goldenOmega_pos.le]
  norm_num; ring

private theorem slice_integral_minCyclicDensity_branch1 {x : ℝ}
    (hx0 : 0 < x) (hxω1 : x ≤ 1 - goldenOmega) :
    (6 / cyclicProb 3) * ∫ y in x..Real.sqrt (1 - x),
      (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) = minCyclicDensity x := by
  have hx1 : x < 1 := by linarith [one_sub_goldenOmega_lt_half]
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  let m : ℝ := (1 - x) / (2 - x)
  have hm_ge : x ≤ m := (le_one_sub_div_two_sub_iff hx1.le).mpr hxω1
  have hm_le : m ≤ 1 - x := div_le_self h1x_pos.le (by linarith)
  have h1x_le_sqrt : 1 - x ≤ Real.sqrt (1 - x) := Real.le_sqrt_of_sq_le (by nlinarith)
  let f : ℝ → ℝ := fun y ↦ min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))
  have hi1 : IntervalIntegrable f volume x m :=
    (continuousOn_min_slice hx0 le_rfl).intervalIntegrable_of_Icc hm_ge
  have hi2 : IntervalIntegrable f volume m (1 - x) :=
    (continuousOn_min_slice hx0 hm_ge).intervalIntegrable_of_Icc hm_le
  have hi3 : IntervalIntegrable f volume (1 - x) (Real.sqrt (1 - x)) :=
    (continuousOn_min_slice hx0 (hm_ge.trans hm_le)).intervalIntegrable_of_Icc h1x_le_sqrt
  have hsplit : ∫ y in x..Real.sqrt (1 - x), f y =
      ((∫ y in x..m, f y) + ∫ y in m..(1 - x), f y) +
        ∫ y in (1 - x)..Real.sqrt (1 - x), f y := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hp1 : ∫ y in x..m, f y = ∫ y in x..m, (x + (1 - x) * y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hm_ge] at hy
    have hmin : min 1 ((1 - x) / y) = 1 :=
      min_eq_left ((one_le_div (hx0.trans_le hy.1)).mpr (hy.2.trans hm_le))
    have hmax : max y ((1 - x) * (1 - y)) = (1 - x) * (1 - y) := by
      have hym : y * (2 - x) ≤ 1 - x := (le_div_iff₀ (by linarith)).mp hy.2
      exact max_eq_right (by linarith)
    dsimp only [f]; rw [hmin, hmax]; ring
  have hp2 : ∫ y in m..(1 - x), f y = ∫ y in m..(1 - x), (1 + (-1) * y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hm_le] at hy
    have hmin : min 1 ((1 - x) / y) = 1 :=
      min_eq_left ((one_le_div ((hx0.trans_le hm_ge).trans_le hy.1)).mpr hy.2)
    have hmax : max y ((1 - x) * (1 - y)) = y := by
      have hym : 1 - x ≤ y * (2 - x) := (div_le_iff₀ (by linarith)).mp hy.1
      exact max_eq_left (by linarith)
    dsimp only [f]; rw [hmin, hmax]; ring
  have hp3 : ∫ y in (1 - x)..Real.sqrt (1 - x), f y =
      ∫ y in (1 - x)..Real.sqrt (1 - x), ((1 - x) / y - y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le h1x_le_sqrt] at hy
    have hmin : min 1 ((1 - x) / y) = (1 - x) / y :=
      min_eq_right ((div_le_one (h1x_pos.trans_le hy.1)).mpr hy.1)
    have hmax : max y ((1 - x) * (1 - y)) = y := by
      have hym : 1 - x ≤ y * (2 - x) := (div_le_iff₀ (by linarith)).mp (hm_le.trans hy.1)
      exact max_eq_left (by linarith)
    dsimp only [f]; rw [hmin, hmax]
  dsimp only [f] at hsplit
  rw [hsplit, hp1, hp2, hp3, integral_affine, integral_affine,
    integral_div_sub_id h1x_pos (Real.sqrt_pos.mpr h1x_pos), log_sqrt_one_sub h1x_pos,
    Real.sq_sqrt h1x_pos.le]
  have h2x : 2 - x ≠ 0 := by linarith
  have heq : (6 / cyclicProb 3) *
      ((x * (m - x) + (1 - x) * (m ^ 2 - x ^ 2) / 2 +
        (1 * (1 - x - m) + (-1) * ((1 - x) ^ 2 - m ^ 2) / 2)) +
        ((1 - x) * (Real.log (1 - x) / 2 - Real.log (1 - x)) -
          (1 - x - (1 - x) ^ 2) / 2)) =
      (3 / cyclicProb 3) *
        (x ^ 3 - 3 * x ^ 2 + (1 - x) / (2 - x) - (1 - x) * Real.log (1 - x)) := by
    dsimp only [m]; field_simp [h2x]; ring
  rw [heq, minCyclicDensity_b1 hx0.le hxω1]

private theorem slice_integral_minCyclicDensity_branch2 {x : ℝ}
    (hxω1 : 1 - goldenOmega < x) (hx_half : x ≤ 1 / 2) :
    (6 / cyclicProb 3) * ∫ y in x..Real.sqrt (1 - x),
      (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) = minCyclicDensity x := by
  have hx0 : 0 < x := one_sub_goldenOmega_pos.trans hxω1
  have h1x_pos : 0 < 1 - x := by linarith
  have hle1 : x ≤ 1 - x := by linarith
  have h1x_le_sqrt : 1 - x ≤ Real.sqrt (1 - x) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hm_lt : (1 - x) / (2 - x) < x := by
    by_contra hle; push Not at hle
    exact hxω1.not_ge ((le_one_sub_div_two_sub_iff (by linarith)).mp hle)
  let f : ℝ → ℝ := fun y ↦ min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))
  have hi1 : IntervalIntegrable f volume x (1 - x) :=
    (continuousOn_min_slice hx0 le_rfl).intervalIntegrable_of_Icc hle1
  have hi2 : IntervalIntegrable f volume (1 - x) (Real.sqrt (1 - x)) :=
    (continuousOn_min_slice hx0 hle1).intervalIntegrable_of_Icc h1x_le_sqrt
  have hsplit : ∫ y in x..Real.sqrt (1 - x), f y =
      (∫ y in x..(1 - x), f y) + ∫ y in (1 - x)..Real.sqrt (1 - x), f y :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hp1 : ∫ y in x..(1 - x), f y = ∫ y in x..(1 - x), (1 + (-1) * y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hle1] at hy
    have hmin : min 1 ((1 - x) / y) = 1 := min_eq_left ((one_le_div (hx0.trans_le hy.1)).mpr hy.2)
    have hmax : max y ((1 - x) * (1 - y)) = y := by
      have hym : 1 - x ≤ y * (2 - x) := (div_le_iff₀ (by linarith)).mp (hm_lt.le.trans hy.1)
      exact max_eq_left (by linarith)
    dsimp only [f]; rw [hmin, hmax]; ring
  have hp2 : ∫ y in (1 - x)..Real.sqrt (1 - x), f y =
      ∫ y in (1 - x)..Real.sqrt (1 - x), ((1 - x) / y - y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le h1x_le_sqrt] at hy
    have hmin : min 1 ((1 - x) / y) = (1 - x) / y :=
      min_eq_right ((div_le_one (h1x_pos.trans_le hy.1)).mpr hy.1)
    have hmax : max y ((1 - x) * (1 - y)) = y := by
      have hym : 1 - x ≤ y * (2 - x) :=
        (div_le_iff₀ (by linarith)).mp (hm_lt.le.trans (hle1.trans hy.1))
      exact max_eq_left (by linarith)
    dsimp only [f]; rw [hmin, hmax]
  dsimp only [f] at hsplit
  rw [hsplit, hp1, hp2, integral_affine,
    integral_div_sub_id h1x_pos (Real.sqrt_pos.mpr h1x_pos), log_sqrt_one_sub h1x_pos,
    Real.sq_sqrt h1x_pos.le]
  have heq : (6 / cyclicProb 3) *
      ((1 * (1 - x - x) + (-1) * ((1 - x) ^ 2 - x ^ 2) / 2) +
        ((1 - x) * (Real.log (1 - x) / 2 - Real.log (1 - x)) -
          (1 - x - (1 - x) ^ 2) / 2)) =
      (3 / cyclicProb 3) * (x ^ 2 - 3 * x + 1 - (1 - x) * Real.log (1 - x)) := by ring
  rw [heq, minCyclicDensity_apply]
  have hn1 : ¬(0 ≤ x ∧ x ≤ 1 - goldenOmega) := fun h ↦ hxω1.not_ge h.2
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hxω1, hx_half⟩))]

private theorem slice_integral_minCyclicDensity_branch3 {x : ℝ}
    (hx_half : 1 / 2 < x) (hxω : x < goldenOmega) :
    (6 / cyclicProb 3) * ∫ y in x..Real.sqrt (1 - x),
      (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) = minCyclicDensity x := by
  have hx0 : 0 < x := by linarith
  have h1x_pos : 0 < 1 - x := sub_pos.mpr (hxω.trans goldenOmega_lt_one)
  have hle_sqrt : x ≤ Real.sqrt (1 - x) :=
    orderedCyclicTripleSet_smallest_intervals_nonempty.2.1 x hx0.le hxω.le
  have hm_lt : (1 - x) / (2 - x) < x := by
    by_contra hle; push Not at hle
    have := (le_one_sub_div_two_sub_iff (hxω.trans goldenOmega_lt_one).le).mp hle
    linarith [one_sub_goldenOmega_lt_half]
  have hp : ∫ y in x..Real.sqrt (1 - x), (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) =
      ∫ y in x..Real.sqrt (1 - x), ((1 - x) / y - y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hle_sqrt] at hy
    have hmin : min 1 ((1 - x) / y) = (1 - x) / y :=
      min_eq_right ((div_le_one (hx0.trans_le hy.1)).mpr (by linarith [hy.1]))
    have hmax : max y ((1 - x) * (1 - y)) = y := by
      have hym : 1 - x ≤ y * (2 - x) := (div_le_iff₀ (by linarith)).mp (hm_lt.le.trans hy.1)
      exact max_eq_left (by linarith)
    rw [hmin, hmax]
  rw [hp, integral_div_sub_id hx0 (Real.sqrt_pos.mpr h1x_pos), log_sqrt_one_sub h1x_pos,
    Real.sq_sqrt h1x_pos.le]
  have heq : (6 / cyclicProb 3) *
      ((1 - x) * (Real.log (1 - x) / 2 - Real.log x) - (1 - x - x ^ 2) / 2) =
      (3 / cyclicProb 3) *
        (x ^ 2 + x - 1 + (1 - x) * Real.log (1 - x) - 2 * (1 - x) * Real.log x) := by ring
  rw [heq, minCyclicDensity_b3 hx_half hxω.le]

/-- Two-dimensional slice area identity for $f_1(x)$ on $[0, \omega]$. -/
theorem slice_integral_minCyclicDensity {x : ℝ} (hx : x ∈ Icc (0 : ℝ) goldenOmega) :
    (6 / cyclicProb 3) * ∫ y in x..Real.sqrt (1 - x),
      (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) = minCyclicDensity x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact slice_integral_minCyclicDensity_zero
  rcases le_or_gt x (1 - goldenOmega) with hxω1 | hxω1
  · exact slice_integral_minCyclicDensity_branch1 hx0 hxω1
  rcases le_or_gt x (1 / 2) with hx_half | hx_half
  · exact slice_integral_minCyclicDensity_branch2 hxω1 hx_half
  rcases eq_or_lt_of_le hx.2 with rfl | hxω
  · have hsqrt : Real.sqrt (1 - goldenOmega) = goldenOmega := by
      rw [← goldenOmega_sq, Real.sqrt_sq goldenOmega_pos.le]
    rw [hsqrt, intervalIntegral.integral_same, mul_zero,
      minCyclicDensity_b3 one_half_lt_goldenOmega le_rfl]
    have hlog : Real.log (1 - goldenOmega) = 2 * Real.log goldenOmega := by
      rw [← goldenOmega_sq, Real.log_pow]; norm_num
    rw [hlog, goldenOmega_sq]; ring
  · exact slice_integral_minCyclicDensity_branch3 hx_half hxω

private theorem slice_integral_midCyclicDensity_branch1 {y : ℝ}
    (hy0 : 0 < y) (hyω1 : y ≤ 1 - goldenOmega) :
    (6 / cyclicProb 3) * ∫ x in (0 : ℝ)..min y (1 - y ^ 2),
      (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) = midCyclicDensity y := by
  have hy_half : y < 1 / 2 := hyω1.trans_lt one_sub_goldenOmega_lt_half
  have hmin_eq : min y (1 - y ^ 2) = y := min_eq_left (by
    linarith [(sq_add_le_one_iff_le_goldenOmega' hy0.le).mpr
      (hyω1.trans (by linarith [one_half_lt_goldenOmega]))])
  have hc_ge : y ≤ (1 - 2 * y) / (1 - y) :=
    (le_one_sub_two_mul_div_one_sub_iff (by linarith)).mpr hyω1
  have hp : ∫ x in (0 : ℝ)..y, (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) =
      ∫ x in (0 : ℝ)..y, (y + (1 - y) * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hy0.le] at hx
    have hmin : min 1 ((1 - x) / y) = 1 :=
      min_eq_left ((one_le_div hy0).mpr (by linarith [hx.2, hy_half]))
    have hxc : x * (1 - y) ≤ 1 - 2 * y := (le_div_iff₀ (by linarith)).mp (hx.2.trans hc_ge)
    rw [hmin, max_eq_right (by linarith)]; ring
  rw [hmin_eq, hp, integral_affine]
  have heq : (6 / cyclicProb 3) * (y * (y - 0) + (1 - y) * (y ^ 2 - 0 ^ 2) / 2) =
      (3 / cyclicProb 3) * (3 * y ^ 2 - y ^ 3) := by ring
  rw [heq, midCyclicDensity_b1 hy0.le hyω1]

private theorem slice_integral_midCyclicDensity_branch2 {y : ℝ}
    (hyω1 : 1 - goldenOmega < y) (hy_half : y ≤ 1 / 2) :
    (6 / cyclicProb 3) * ∫ x in (0 : ℝ)..min y (1 - y ^ 2),
      (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) = midCyclicDensity y := by
  have hy0 : 0 < y := one_sub_goldenOmega_pos.trans hyω1
  have hmin_eq : min y (1 - y ^ 2) = y := min_eq_left (by
    linarith [(sq_add_le_one_iff_le_goldenOmega' hy0.le).mpr
      (hy_half.trans one_half_lt_goldenOmega.le)])
  let c : ℝ := (1 - 2 * y) / (1 - y)
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hcy : c < y := by
    by_contra hle; push Not at hle
    exact hyω1.not_ge ((le_one_sub_two_mul_div_one_sub_iff (by linarith)).mp hle)
  let f : ℝ → ℝ := fun x ↦ min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))
  have hsplit : ∫ x in (0 : ℝ)..y, f x = (∫ x in (0 : ℝ)..c, f x) + ∫ x in c..y, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_mid_slice y).intervalIntegrable 0 c)
      ((continuous_mid_slice y).intervalIntegrable c y)).symm
  have hp1 : ∫ x in (0 : ℝ)..c, f x = ∫ x in (0 : ℝ)..c, (y + (1 - y) * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hc0] at hx
    have hmin : min 1 ((1 - x) / y) = 1 :=
      min_eq_left ((one_le_div hy0).mpr (by linarith [hx.2, hcy.le, hy_half]))
    have hxc : x * (1 - y) ≤ 1 - 2 * y := (le_div_iff₀ (by linarith)).mp hx.2
    dsimp only [f]; rw [hmin, max_eq_right (by linarith)]; ring
  have hp2 : ∫ x in c..y, f x = ∫ x in c..y, (1 - y) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hcy.le] at hx
    have hmin : min 1 ((1 - x) / y) = 1 :=
      min_eq_left ((one_le_div hy0).mpr (by linarith [hx.2, hy_half]))
    have hxc : 1 - 2 * y ≤ x * (1 - y) := (div_le_iff₀ (by linarith)).mp hx.1
    dsimp only [f]; rw [hmin, max_eq_left (by linarith)]
  dsimp only [f] at hsplit
  rw [hmin_eq, hsplit, hp1, hp2, integral_affine, intervalIntegral.integral_const, smul_eq_mul]
  have h1y : 1 - y ≠ 0 := by linarith
  have heq : (6 / cyclicProb 3) *
      (y * (c - 0) + (1 - y) * (c ^ 2 - 0 ^ 2) / 2 + (y - c) * (1 - y)) =
      (6 / cyclicProb 3) * (3 * y - y ^ 2 - 1 / (2 * (1 - y))) := by
    dsimp only [c]; field_simp [h1y]; ring
  rw [heq, midCyclicDensity_apply]
  have hn1 : ¬(0 ≤ y ∧ y ≤ 1 - goldenOmega) := fun h ↦ hyω1.not_ge h.2
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hyω1, hy_half⟩))]

private theorem slice_integral_midCyclicDensity_branch3 {y : ℝ}
    (hy_half : 1 / 2 < y) (hyω : y ≤ goldenOmega) :
    (6 / cyclicProb 3) * ∫ x in (0 : ℝ)..min y (1 - y ^ 2),
      (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) = midCyclicDensity y := by
  have hy0 : 0 < y := by linarith
  have hy1 : y < 1 := hyω.trans_lt goldenOmega_lt_one
  have hmin_eq : min y (1 - y ^ 2) = y :=
    min_eq_left (by linarith [(sq_add_le_one_iff_le_goldenOmega' hy0.le).mpr hyω])
  have h0_le : 0 ≤ 1 - y := sub_nonneg.mpr hy1.le
  let f : ℝ → ℝ := fun x ↦ min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))
  have hsplit : ∫ x in (0 : ℝ)..y, f x =
      (∫ x in (0 : ℝ)..(1 - y), f x) + ∫ x in (1 - y)..y, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_mid_slice y).intervalIntegrable 0 (1 - y))
      ((continuous_mid_slice y).intervalIntegrable (1 - y) y)).symm
  have hp1 : ∫ x in (0 : ℝ)..(1 - y), f x = ∫ x in (0 : ℝ)..(1 - y), (1 - y) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h0_le] at hx
    have hmin : min 1 ((1 - x) / y) = 1 :=
      min_eq_left ((one_le_div hy0).mpr (by linarith [hx.2]))
    dsimp only [f]; rw [hmin, max_eq_left (by nlinarith [hx.1, hy_half])]
  have hp2 : ∫ x in (1 - y)..y, f x =
      ∫ x in (1 - y)..y, ((1 / y - y) + (-1 / y) * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith : 1 - y ≤ y)] at hx
    have hmin : min 1 ((1 - x) / y) = (1 - x) / y :=
      min_eq_right ((div_le_one hy0).mpr (by linarith [hx.1]))
    dsimp only [f]; rw [hmin, max_eq_left (by nlinarith [hx.1, h0_le, hy_half])]; ring
  dsimp only [f] at hsplit
  rw [hmin_eq, hsplit, hp1, hp2, intervalIntegral.integral_const, smul_eq_mul, integral_affine]
  have heq : (6 / cyclicProb 3) *
      (((1 - y - 0) * (1 - y)) +
        ((1 / y - y) * (y - (1 - y)) + (-1 / y) * (y ^ 2 - (1 - y) ^ 2) / 2)) =
      (6 / cyclicProb 3) * (3 * (1 - y) - (1 - y) ^ 2 - 1 / (2 * y)) := by
    field_simp [hy0.ne']; ring
  rw [heq, midCyclicDensity_apply]
  have hn1 : ¬(0 ≤ y ∧ y ≤ 1 - goldenOmega) :=
    fun h ↦ (one_sub_goldenOmega_lt_half.trans hy_half).not_ge h.2
  have hn2 : ¬(1 - goldenOmega < y ∧ y ≤ 1 / 2) := fun h ↦ hy_half.not_ge h.2
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hy_half, hy1.le⟩))]
  by_cases ha : 0 ≤ 1 - y ∧ 1 - y ≤ 1 - goldenOmega
  · have hy_eq : y = goldenOmega := by linarith [ha.2]
    subst hy_eq
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha))]
    have halg : 2 * (3 * (1 - goldenOmega) - (1 - goldenOmega) ^ 2 - 1 / (2 * goldenOmega)) =
        3 * (1 - goldenOmega) ^ 2 - (1 - goldenOmega) ^ 3 := by
      have hinv : 1 / (2 * goldenOmega) = (goldenOmega + 1) / 2 := by
        rw [div_eq_iff (mul_ne_zero two_ne_zero goldenOmega_pos.ne')]
        nlinarith [goldenOmega_sq]
      rw [hinv]; nlinarith [goldenOmega_sq, goldenOmega_cube]
    rw [show (6 : ℝ) / cyclicProb 3 = (3 / cyclicProb 3) * 2 by ring, mul_assoc, halg]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h))]

/-- Corrected branch formula for $f_2$ on $[\omega, 1]$, yielding
$(6 / p_3) \cdot \frac{1}{2}(y^3 - 3y + 2) = f_2(y)$. -/
theorem midCyclicDensity_eq_corrected_on_Icc_goldenOmega_one {y : ℝ}
    (hyω : goldenOmega ≤ y) (hy1 : y ≤ 1) :
    (6 / cyclicProb 3) * (1 / 2 * (y ^ 3 - 3 * y + 2)) = midCyclicDensity y := by
  have hy_half : 1 / 2 < y := one_half_lt_goldenOmega.trans_le hyω
  rw [midCyclicDensity_apply]
  have hn1 : ¬(0 ≤ y ∧ y ≤ 1 - goldenOmega) :=
    fun h ↦ (one_sub_goldenOmega_lt_half.trans hy_half).not_ge h.2
  have hn2 : ¬(1 - goldenOmega < y ∧ y ≤ 1 / 2) := fun h ↦ hy_half.not_ge h.2
  have ha : 0 ≤ 1 - y ∧ 1 - y ≤ 1 - goldenOmega := ⟨by linarith, by linarith⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hy_half, hy1⟩)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha))]
  ring

private theorem slice_integral_midCyclicDensity_branch4 {y : ℝ}
    (hyω : goldenOmega < y) (hy1 : y < 1) :
    (6 / cyclicProb 3) * ∫ x in (0 : ℝ)..min y (1 - y ^ 2),
      (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) = midCyclicDensity y := by
  have hy0 : 0 < y := goldenOmega_pos.trans hyω
  have hmin_eq : min y (1 - y ^ 2) = 1 - y ^ 2 := by
    refine min_eq_right ?_
    by_contra hlt; push Not at hlt
    exact hyω.not_ge ((sq_add_le_one_iff_le_goldenOmega' hy0.le).mp (by linarith))
  have h0_le : 0 ≤ 1 - y := sub_nonneg.mpr hy1.le
  let f : ℝ → ℝ := fun x ↦ min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))
  have hsplit : ∫ x in (0 : ℝ)..(1 - y ^ 2), f x =
      (∫ x in (0 : ℝ)..(1 - y), f x) + ∫ x in (1 - y)..(1 - y ^ 2), f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_mid_slice y).intervalIntegrable 0 (1 - y))
      ((continuous_mid_slice y).intervalIntegrable (1 - y) (1 - y ^ 2))).symm
  have hp1 : ∫ x in (0 : ℝ)..(1 - y), f x = ∫ x in (0 : ℝ)..(1 - y), (1 - y) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h0_le] at hx
    have hmin : min 1 ((1 - x) / y) = 1 := min_eq_left ((one_le_div hy0).mpr (by linarith [hx.2]))
    have hy_half : 1 / 2 < y := one_half_lt_goldenOmega.trans hyω
    dsimp only [f]; rw [hmin, max_eq_left (by nlinarith [hx.1])]
  have hp2 : ∫ x in (1 - y)..(1 - y ^ 2), f x =
      ∫ x in (1 - y)..(1 - y ^ 2), ((1 / y - y) + (-1 / y) * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by nlinarith : 1 - y ≤ 1 - y ^ 2)] at hx
    have hmin : min 1 ((1 - x) / y) = (1 - x) / y :=
      min_eq_right ((div_le_one hy0).mpr (by linarith [hx.1]))
    have hy_half : 1 / 2 < y := one_half_lt_goldenOmega.trans hyω
    dsimp only [f]; rw [hmin, max_eq_left (by nlinarith [hx.1, h0_le])]; ring
  dsimp only [f] at hsplit
  rw [hmin_eq, hsplit, hp1, hp2, intervalIntegral.integral_const, smul_eq_mul, integral_affine]
  have heq : (1 - y - 0) * (1 - y) +
      ((1 / y - y) * (1 - y ^ 2 - (1 - y)) +
        (-1 / y) * ((1 - y ^ 2) ^ 2 - (1 - y) ^ 2) / 2) =
      1 / 2 * (y ^ 3 - 3 * y + 2) := by field_simp [hy0.ne']; ring
  rw [heq]
  exact midCyclicDensity_eq_corrected_on_Icc_goldenOmega_one hyω.le hy1.le

/-- Two-dimensional slice area identity for $f_2(y)$ on $(0, 1)$. -/
theorem slice_integral_midCyclicDensity {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (6 / cyclicProb 3) * ∫ x in (0 : ℝ)..min y (1 - y ^ 2),
      (min 1 ((1 - x) / y) - max y ((1 - x) * (1 - y))) = midCyclicDensity y := by
  rcases le_or_gt y (1 - goldenOmega) with hyω1 | hyω1
  · exact slice_integral_midCyclicDensity_branch1 hy.1 hyω1
  rcases le_or_gt y (1 / 2) with hy_half | hy_half
  · exact slice_integral_midCyclicDensity_branch2 hyω1 hy_half
  rcases le_or_gt y goldenOmega with hyω | hyω
  · exact slice_integral_midCyclicDensity_branch3 hy_half hyω
  · exact slice_integral_midCyclicDensity_branch4 hyω hy.2

/-- Counterexample at $y = 3/4 \in [\omega, 1]$ showing that the true 2D slice integral equals
$11/128$ and matches `midCyclicDensity (3 / 4)`, refuting the spurious extra factor of $1/2$ in
$(y^3 / 2 - 3y / 2 + 1) / 2$. -/
theorem midCyclicDensity_proof_line1729_counterexample :
    goldenOmega ≤ (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ 1 ∧
      (∫ x in (0 : ℝ)..min (3 / 4 : ℝ) (1 - (3 / 4 : ℝ) ^ 2),
        (min 1 ((1 - x) / (3 / 4)) - max (3 / 4) ((1 - x) * (1 - (3 / 4))))) = 11 / 128 ∧
      (6 / cyclicProb 3) * (1 / 2 * ((3 / 4 : ℝ) ^ 3 / 2 - 3 * (3 / 4) / 2 + 1)) ≠
        midCyclicDensity (3 / 4) := by
  have hω : goldenOmega ≤ (3 / 4 : ℝ) := by
    rw [goldenOmega_def]
    have hsqrt : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hslice := slice_integral_midCyclicDensity (y := 3 / 4) ⟨by norm_num, by norm_num⟩
  have hmid : midCyclicDensity (3 / 4) = (6 / cyclicProb 3) * (11 / 128) := by
    rw [← midCyclicDensity_eq_corrected_on_Icc_goldenOmega_one hω (by norm_num)]; ring
  have hp3 : 0 < cyclicProb 3 := cyclicProb_three_pos
  have hint : ∫ x in (0 : ℝ)..min (3 / 4 : ℝ) (1 - (3 / 4 : ℝ) ^ 2),
      (min 1 ((1 - x) / (3 / 4)) - max (3 / 4) ((1 - x) * (1 - (3 / 4)))) = 11 / 128 :=
    mul_left_cancel₀ (div_ne_zero (by norm_num) hp3.ne') (hslice.trans hmid)
  refine ⟨hω, by norm_num, hint, ?_⟩
  rw [hmid]
  have hne : (6 / cyclicProb 3) * (1 / 2 * ((3 / 4 : ℝ) ^ 3 / 2 - 3 * (3 / 4) / 2 + 1)) <
      (6 / cyclicProb 3) * (11 / 128) := by
    have hpos : 0 < 6 / cyclicProb 3 := div_pos (by norm_num) hp3
    nlinarith
  exact hne.ne

/-- Nonnegativity of `minCyclicDensity` on $\mathbb{R}$. -/
theorem minCyclicDensity_nonneg (x : ℝ) : 0 ≤ minCyclicDensity x := by
  by_cases hx : x ∈ Icc (0 : ℝ) goldenOmega
  · rw [← slice_integral_minCyclicDensity hx]
    refine mul_nonneg (div_nonneg (by norm_num) cyclicProb_three_pos.le) ?_
    have hle : x ≤ Real.sqrt (1 - x) :=
      orderedCyclicTripleSet_smallest_intervals_nonempty.2.1 x hx.1 hx.2
    rw [intervalIntegral.integral_of_le hle]
    refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
    have hne := orderedCyclicTripleSet_smallest_intervals_nonempty.2.2 x y hx.1 hx.2 hy.1.le hy.2
    linarith [hne.2 (hx.1.trans_lt hy.1)]
  · rw [minCyclicDensity_eq_zero_of_notMem hx]

/-- Nonnegativity of `midCyclicDensity` on $\mathbb{R}$. -/
theorem midCyclicDensity_nonneg (y : ℝ) : 0 ≤ midCyclicDensity y := by
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rw [midCyclicDensity_b1 le_rfl one_sub_goldenOmega_pos.le]; norm_num
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [midCyclicDensity_one_sub (by norm_num) le_rfl]
      norm_num [sub_self]
      rw [midCyclicDensity_b1 le_rfl one_sub_goldenOmega_pos.le]; norm_num
    rw [← slice_integral_midCyclicDensity ⟨hy0, hy1⟩]
    refine mul_nonneg (div_nonneg (by norm_num) cyclicProb_three_pos.le) ?_
    have hle : (0 : ℝ) ≤ min y (1 - y ^ 2) :=
      orderedCyclicTripleSet_middle_intervals_nonempty.1 y hy0.le hy1.le
    rw [intervalIntegral.integral_of_le hle]
    refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
    have hne := orderedCyclicTripleSet_middle_intervals_nonempty.2 x y hy0.le hy1.le hx.1.le hx.2
    linarith [hne.2 hy0]
  · rw [midCyclicDensity_eq_zero_of_notMem hy]

/-- Nonnegativity of `maxCyclicDensity` on $\mathbb{R}$. -/
theorem maxCyclicDensity_nonneg (z : ℝ) : 0 ≤ maxCyclicDensity z := by
  rw [maxCyclicDensity_apply]; exact minCyclicDensity_nonneg (1 - z)

/-! ### Section 4: Theorem 3 (Probability density functions of the order statistics) -/

private theorem volume_slice2D_of_Ioo {c d : ℝ} (hcd : c ≤ d) {T : Set (ℝ × ℝ)}
    (hT : MeasurableSet T) {l u : ℝ → ℝ}
    (hcont : ContinuousOn (fun y ↦ u y - l y) (Icc c d)) (hle : ∀ y ∈ Ioo c d, l y ≤ u y)
    (hs_in : ∀ y ∈ Ioo c d, Prod.mk y ⁻¹' T = Ioc (l y) (u y) ∨ Prod.mk y ⁻¹' T = Icc (l y) (u y))
    (hs_out : ∀ y ∉ Icc c d, Prod.mk y ⁻¹' T = ∅) :
    volume T = ENNReal.ofReal (∫ y in c..d, u y - l y) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hT]
  have hae : (fun y : ℝ ↦ volume (Prod.mk y ⁻¹' T)) =ᵐ[volume]
      (Ioc c d).indicator (fun y ↦ ENNReal.ofReal (u y - l y)) := by
    filter_upwards [ae_notMem_pair c d] with y hy
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
    by_cases hyI : y ∈ Ioc c d
    · rw [indicator_of_mem hyI]
      rcases hs_in y ⟨hyI.1, lt_of_le_of_ne hyI.2 hy.2⟩ with hEq | hEq <;>
        simp [hEq, Real.volume_Ioc, Real.volume_Icc]
    · have hyNotIcc : y ∉ Icc c d := fun h ↦ hyI ⟨lt_of_le_of_ne h.1 (Ne.symm hy.1), h.2⟩
      rw [indicator_of_notMem hyI, hs_out y hyNotIcc, measure_empty]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioc]
  have hint_on : IntegrableOn (fun y ↦ u y - l y) (Ioc c d) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp (hcont.intervalIntegrable_of_Icc hcd)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc c d)] (fun y ↦ u y - l y) := by
    have hnull_r : (volume.restrict (Ioc c d)) {d} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (measure_singleton d).le)
    have hae_ne : ∀ᵐ y ∂(volume.restrict (Ioc c d)), y ≠ d := ae_iff.mpr (by simp [hnull_r])
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with y hyI hyd
    exact sub_nonneg.mpr (hle y ⟨hyI.1, lt_of_le_of_ne hyI.2 hyd⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn, intervalIntegral.integral_of_le hcd]

private theorem cond_ordered_fst_eq_withDensity {S : Set (ℝ × ℝ × ℝ)} (hSm : MeasurableSet S)
    {g : ℝ → ℝ}
    (hslice : ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal ((cyclicProb 3 / 6) * g x))
    {A : Set ℝ} (hA : MeasurableSet A) :
    (volume orderedCyclicTripleSet)⁻¹ * volume (S ∩ Prod.fst ⁻¹' A) =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) A := by
  have hfin : volume orderedCyclicTripleSet ≠ ⊤ :=
    ((measure_mono (fun _ hp ↦ hp.1 : orderedCyclicTripleSet ⊆ cyclicTripleSet)).trans_lt
      (lt_top_iff_ne_top.mpr volume_cyclicTripleSet_ne_top)).ne
  have hinv : (volume orderedCyclicTripleSet)⁻¹ = ENNReal.ofReal (6 / cyclicProb 3) := by
    rw [show volume orderedCyclicTripleSet = ENNReal.ofReal (cyclicProb 3 / 6) by
        rw [← volume_real_orderedCyclicTripleSet, Measure.real, ENNReal.ofReal_toReal hfin],
      ← ENNReal.ofReal_inv_of_pos (div_pos cyclicProb_three_pos (by norm_num))]
    congr 1; ring
  have hae : (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' (S ∩ Prod.fst ⁻¹' A))) =ᵐ[volume]
      A.indicator (fun x ↦ ENNReal.ofReal ((cyclicProb 3 / 6) * g x)) := by
    filter_upwards [hslice] with x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA,
        show Prod.mk x ⁻¹' (S ∩ Prod.fst ⁻¹' A) = Prod.mk x ⁻¹' S from by ext ⟨y, z⟩; simp [hxA],
        hx]
    · rw [indicator_of_notMem hxA,
        show Prod.mk x ⁻¹' (S ∩ Prod.fst ⁻¹' A) = ∅ from by ext ⟨y, z⟩; simp [hxA],
        measure_empty]
  rw [hinv, withDensity_apply _ hA, Measure.volume_eq_prod,
    Measure.prod_apply (hSm.inter (hA.preimage measurable_fst)),
    lintegral_congr_ae hae, lintegral_indicator hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) cyclicProb_three_pos.le)]
  congr 1; field_simp [cyclicProb_three_pos.ne']

private theorem pdf_of_map_withDensity {f : (Fin 3 → ℝ) → ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (_hf : HasPDF f (ProbabilityTheory.cond volume (cyclicSet 3)) volume)
    (hmap : Measure.map f (ProbabilityTheory.cond volume (cyclicSet 3)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    pdf f (ProbabilityTheory.cond volume (cyclicSet 3)) volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (g x) := by
  have := isProbabilityMeasure_cond_cyclicSet_three
  exact (pdf.eq_of_map_eq_withDensity (fun x ↦ ENNReal.ofReal (g x))
    (ENNReal.measurable_ofReal.comp hg).aemeasurable).mp hmap

/-- Pushforward of `ProbabilityTheory.cond volume (cyclicSet 3)` under the smallest order
statistic `TauCeti.orderStatistic (0 : Fin 3)` has density `minCyclicDensity`. -/
theorem map_orderStatistic_zero_cond_cyclicSet_three :
    Measure.map (TauCeti.orderStatistic (0 : Fin 3))
        (ProbabilityTheory.cond volume (cyclicSet 3)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (minCyclicDensity x)) := by
  have h : TauCeti.orderStatistic (0 : Fin 3) = Prod.fst ∘ triSort ∘ TauCeti.finThreeArrow :=
    funext orderStatistic_zero_eq_triMin
  rw [h, ← Measure.map_map measurable_fst
      (measurable_triSort.comp TauCeti.finThreeArrow.measurable),
    ← Measure.map_map measurable_triSort TauCeti.finThreeArrow.measurable,
    map_finThreeArrow_cond_cyclicSet_three, map_triSort_cond_cyclicTripleSet]
  ext A hA
  rw [Measure.map_apply measurable_fst hA, cond_apply measurableSet_orderedCyclicTripleSet]
  refine cond_ordered_fst_eq_withDensity measurableSet_orderedCyclicTripleSet ?_ hA
  filter_upwards [ae_notMem_pair 0 goldenOmega] with x hx
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  by_cases hxI : x ∈ Ioo (0 : ℝ) goldenOmega
  · have hle := orderedCyclicTripleSet_smallest_intervals_nonempty.2.1 x hxI.1.le hxI.2.le
    have hslice := volume_slice2D_of_Ioo hle
      ((measurable_prodMk_left (x := x)) measurableSet_orderedCyclicTripleSet)
      (continuousOn_min_slice hxI.1 le_rfl)
      (fun y hy ↦ (orderedCyclicTripleSet_smallest_intervals_nonempty.2.2 x y hxI.1.le
        hxI.2.le hy.1.le hy.2.le).2 (hxI.1.trans hy.1))
      (fun y hy ↦ Or.inr (by
        ext z; simp only [mem_preimage, mem_orderedCyclicTripleSet_iff_smallest_div
          (hxI.1.trans hy.1), mem_Icc]
        exact ⟨fun h ↦ h.2.2.2.2, fun hz ↦ ⟨hxI.1.le, hxI.2.le, hy.1.le, hy.2.le, hz⟩⟩))
      (fun y hy ↦ by
        ext z; simp only [mem_preimage, mem_orderedCyclicTripleSet_iff_smallest,
          mem_empty_iff_false, iff_false]; exact fun h ↦ hy ⟨h.2.2.1, h.2.2.2.1⟩)
    rw [hslice, ← slice_integral_minCyclicDensity ⟨hxI.1.le, hxI.2.le⟩]
    congr 1; field_simp [cyclicProb_three_pos.ne']
  · have hxOut : x ∉ Icc (0 : ℝ) goldenOmega :=
      fun h ↦ hxI ⟨lt_of_le_of_ne h.1 (Ne.symm hx.1), lt_of_le_of_ne h.2 hx.2⟩
    have hmt : Prod.mk x ⁻¹' orderedCyclicTripleSet = ∅ := by
      ext ⟨y, z⟩; simp only [mem_preimage, mem_orderedCyclicTripleSet_iff_smallest,
        mem_empty_iff_false, iff_false]; exact fun h ↦ hxOut ⟨h.1, h.2.1⟩
    rw [hmt, measure_empty, minCyclicDensity_eq_zero_of_notMem hxOut, mul_zero, ENNReal.ofReal_zero]

/-- The smallest order statistic `TauCeti.orderStatistic (0 : Fin 3)` has a Lebesgue probability
density function under `ProbabilityTheory.cond volume (cyclicSet 3)`. -/
theorem hasPDF_orderStatistic_zero :
    HasPDF (TauCeti.orderStatistic (0 : Fin 3))
      (ProbabilityTheory.cond volume (cyclicSet 3)) volume :=
  hasPDF_of_map_eq_withDensity (TauCeti.measurable_orderStatistic 0).aemeasurable
    (fun x ↦ ENNReal.ofReal (minCyclicDensity x))
    (ENNReal.measurable_ofReal.comp measurable_minCyclicDensity).aemeasurable
    map_orderStatistic_zero_cond_cyclicSet_three

/-- The Lebesgue probability density function of `TauCeti.orderStatistic (0 : Fin 3)` under
`ProbabilityTheory.cond volume (cyclicSet 3)` agrees almost everywhere with `minCyclicDensity`. -/
theorem pdf_orderStatistic_zero_ae_eq :
    pdf (TauCeti.orderStatistic (0 : Fin 3))
        (ProbabilityTheory.cond volume (cyclicSet 3)) volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (minCyclicDensity x) :=
  pdf_of_map_withDensity measurable_minCyclicDensity hasPDF_orderStatistic_zero
    map_orderStatistic_zero_cond_cyclicSet_three

/-- Pushforward of `ProbabilityTheory.cond volume (cyclicSet 3)` under the middle order
statistic `TauCeti.orderStatistic (1 : Fin 3)` has density `midCyclicDensity`. -/
theorem map_orderStatistic_one_cond_cyclicSet_three :
    Measure.map (TauCeti.orderStatistic (1 : Fin 3))
        (ProbabilityTheory.cond volume (cyclicSet 3)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (midCyclicDensity y)) := by
  let m2 : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.1
  have hm2 : Measurable m2 := measurable_fst.comp measurable_snd
  have h : TauCeti.orderStatistic (1 : Fin 3) = m2 ∘ triSort ∘ TauCeti.finThreeArrow :=
    funext orderStatistic_one_eq_triMid
  rw [h, ← Measure.map_map hm2 (measurable_triSort.comp TauCeti.finThreeArrow.measurable),
    ← Measure.map_map measurable_triSort TauCeti.finThreeArrow.measurable,
    map_finThreeArrow_cond_cyclicSet_three, map_triSort_cond_cyclicTripleSet]
  ext A hA
  rw [Measure.map_apply hm2 hA, cond_apply measurableSet_orderedCyclicTripleSet]
  let swapXY : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.2.1, p.1, p.2.2)
  let S₂ : Set (ℝ × ℝ × ℝ) := swapXY ⁻¹' orderedCyclicTripleSet
  have hS₂m : MeasurableSet S₂ := measurableSet_orderedCyclicTripleSet.preimage
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hvol_eq : volume (orderedCyclicTripleSet ∩ m2 ⁻¹' A) = volume (S₂ ∩ Prod.fst ⁻¹' A) := by
    rw [show S₂ ∩ Prod.fst ⁻¹' A = swapXY ⁻¹' (orderedCyclicTripleSet ∩ m2 ⁻¹' A) from by
        ext ⟨y, x, z⟩; simp [S₂, swapXY, m2]]
    exact (measurePreserving_swapXYTriple.measure_preimage
      (measurableSet_orderedCyclicTripleSet.inter (hA.preimage hm2)).nullMeasurableSet).symm
  rw [hvol_eq]
  refine cond_ordered_fst_eq_withDensity hS₂m ?_ hA
  filter_upwards [ae_notMem_pair 0 1] with y hy
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
  by_cases hyI : y ∈ Ioo (0 : ℝ) 1
  · have hle := orderedCyclicTripleSet_middle_intervals_nonempty.1 y hyI.1.le hyI.2.le
    have hslice := volume_slice2D_of_Ioo hle ((measurable_prodMk_left (x := y)) hS₂m)
      (continuous_mid_slice y).continuousOn
      (fun x hx ↦ (orderedCyclicTripleSet_middle_intervals_nonempty.2 x y hyI.1.le hyI.2.le
        hx.1.le hx.2.le).2 hyI.1)
      (fun x hx ↦ Or.inr (by
        ext z; simp only [S₂, swapXY, mem_preimage, mem_orderedCyclicTripleSet_iff_middle_div hyI.1,
          mem_Icc]
        exact ⟨fun h ↦ h.2.2.2.2, fun hz ↦ ⟨hyI.1.le, hyI.2.le, hx.1.le, hx.2.le, hz⟩⟩))
      (fun x hx ↦ by
        ext z; simp only [S₂, swapXY, mem_preimage, mem_orderedCyclicTripleSet_iff_middle,
          mem_empty_iff_false, iff_false]; exact fun h ↦ hx ⟨h.2.2.1, h.2.2.2.1⟩)
    rw [hslice, ← slice_integral_midCyclicDensity hyI]
    congr 1
    rw [← mul_assoc, div_mul_div_cancel₀ (by norm_num : (6 : ℝ) ≠ 0),
      div_self cyclicProb_three_pos.ne', one_mul]
  · have hyOut : y ∉ Icc (0 : ℝ) 1 :=
      fun h ↦ hyI ⟨lt_of_le_of_ne h.1 (Ne.symm hy.1), lt_of_le_of_ne h.2 hy.2⟩
    have hmt : Prod.mk y ⁻¹' S₂ = ∅ := by
      ext ⟨x, z⟩; simp only [S₂, swapXY, mem_preimage, mem_orderedCyclicTripleSet_iff_middle,
        mem_empty_iff_false, iff_false]; exact fun h ↦ hyOut ⟨h.1, h.2.1⟩
    rw [hmt, measure_empty, midCyclicDensity_eq_zero_of_notMem hyOut, mul_zero, ENNReal.ofReal_zero]

/-- The middle order statistic `TauCeti.orderStatistic (1 : Fin 3)` has a Lebesgue probability
density function under `ProbabilityTheory.cond volume (cyclicSet 3)`. -/
theorem hasPDF_orderStatistic_one :
    HasPDF (TauCeti.orderStatistic (1 : Fin 3))
      (ProbabilityTheory.cond volume (cyclicSet 3)) volume :=
  hasPDF_of_map_eq_withDensity (TauCeti.measurable_orderStatistic 1).aemeasurable
    (fun y ↦ ENNReal.ofReal (midCyclicDensity y))
    (ENNReal.measurable_ofReal.comp measurable_midCyclicDensity).aemeasurable
    map_orderStatistic_one_cond_cyclicSet_three

/-- The Lebesgue probability density function of `TauCeti.orderStatistic (1 : Fin 3)` under
`ProbabilityTheory.cond volume (cyclicSet 3)` agrees almost everywhere with `midCyclicDensity`. -/
theorem pdf_orderStatistic_one_ae_eq :
    pdf (TauCeti.orderStatistic (1 : Fin 3))
        (ProbabilityTheory.cond volume (cyclicSet 3)) volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (midCyclicDensity y) :=
  pdf_of_map_withDensity measurable_midCyclicDensity hasPDF_orderStatistic_one
    map_orderStatistic_one_cond_cyclicSet_three

/-- Pushforward of `ProbabilityTheory.cond volume (cyclicSet 3)` under the largest order
statistic `TauCeti.orderStatistic (2 : Fin 3)` has density `maxCyclicDensity`. -/
theorem map_orderStatistic_two_cond_cyclicSet_three :
    Measure.map (TauCeti.orderStatistic (2 : Fin 3))
        (ProbabilityTheory.cond volume (cyclicSet 3)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (maxCyclicDensity z)) := by
  let compl3 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦ 1 - x i
  let compl1 : ℝ → ℝ := fun t ↦ 1 - t
  have hc3m : Measurable compl3 :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hc1m : Measurable compl1 := measurable_const.sub measurable_id
  have hc1mp : MeasurePreserving compl1 volume volume := by
    convert (measurePreserving_add_right volume 1).comp
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving using 1
    ext t; simp [compl1]; ring
  have hc3mp_vol : MeasurePreserving compl3 volume volume := by
    rw [MeasureTheory.volume_pi]; exact volume_preserving_pi fun _ ↦ hc1mp
  have hc3mp : MeasurePreserving compl3 (ProbabilityTheory.cond volume (cyclicSet 3))
      (ProbabilityTheory.cond volume (cyclicSet 3)) := by
    refine ⟨hc3m, ?_⟩
    have hm3 : MeasurableSet (cyclicSet 3) := by
      rw [← preimage_finThreeArrow_cyclicTripleSet]
      exact measurableSet_cyclicTripleSet.preimage TauCeti.finThreeArrow.measurable
    ext S hS
    rw [Measure.map_apply hc3m hS, cond_apply hm3, cond_apply hm3]
    have hpre : compl3 ⁻¹' (cyclicSet 3 ∩ S) = cyclicSet 3 ∩ compl3 ⁻¹' S := by
      ext x; simp only [compl3, mem_preimage, mem_inter_iff, mem_cyclicSet_iff]
      refine ⟨fun ⟨hc, hS'⟩ ↦ ⟨?_, hS'⟩, fun ⟨hc, hS'⟩ ↦ ⟨hc.compl, hS'⟩⟩
      simpa [sub_sub_cancel] using hc.compl
    rw [← hpre, hc3mp_vol.measure_preimage (hm3.inter hS).nullMeasurableSet]
  have hord : TauCeti.orderStatistic (2 : Fin 3) =
      compl1 ∘ TauCeti.orderStatistic (0 : Fin 3) ∘ compl3 := by
    ext x
    dsimp only [Function.comp_apply, compl1, compl3]
    rw [orderStatistic_zero_eq_triMin, orderStatistic_two_eq_triMax,
      TauCeti.finThreeArrow_apply, TauCeti.finThreeArrow_apply, triMin_compl (x 0, x 1, x 2)]
    ring
  rw [hord, ← Measure.map_map hc1m ((TauCeti.measurable_orderStatistic 0).comp hc3m),
    ← Measure.map_map (TauCeti.measurable_orderStatistic 0) hc3m, hc3mp.map_eq,
    map_orderStatistic_zero_cond_cyclicSet_three]
  ext A hA
  rw [Measure.map_apply hc1m hA,
    withDensity_apply (fun x ↦ ENNReal.ofReal (minCyclicDensity x)) (hA.preimage hc1m),
    withDensity_apply (fun z ↦ ENNReal.ofReal (maxCyclicDensity z)) hA,
    ← lintegral_indicator (hA.preimage hc1m), ← lintegral_indicator hA]
  have hind : (A.indicator (fun z ↦ ENNReal.ofReal (maxCyclicDensity z))) ∘ compl1 =
      (compl1 ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (minCyclicDensity x)) := by
    ext x; by_cases hx : compl1 x ∈ A
    · simp only [Function.comp_apply, indicator_of_mem hx,
        indicator_of_mem (mem_preimage.mpr hx), maxCyclicDensity_apply, compl1, sub_sub_cancel]
    · simp only [Function.comp_apply, indicator_of_notMem hx,
        indicator_of_notMem (mt mem_preimage.mp hx)]
  rw [← hind]
  simpa only [Function.comp_def] using
    hc1mp.lintegral_comp ((ENNReal.measurable_ofReal.comp measurable_maxCyclicDensity).indicator hA)

/-- The largest order statistic `TauCeti.orderStatistic (2 : Fin 3)` has a Lebesgue probability
density function under `ProbabilityTheory.cond volume (cyclicSet 3)`. -/
theorem hasPDF_orderStatistic_two :
    HasPDF (TauCeti.orderStatistic (2 : Fin 3))
      (ProbabilityTheory.cond volume (cyclicSet 3)) volume :=
  hasPDF_of_map_eq_withDensity (TauCeti.measurable_orderStatistic 2).aemeasurable
    (fun z ↦ ENNReal.ofReal (maxCyclicDensity z))
    (ENNReal.measurable_ofReal.comp measurable_maxCyclicDensity).aemeasurable
    map_orderStatistic_two_cond_cyclicSet_three

/-- The Lebesgue probability density function of `TauCeti.orderStatistic (2 : Fin 3)` under
`ProbabilityTheory.cond volume (cyclicSet 3)` agrees almost everywhere with `maxCyclicDensity`. -/
theorem pdf_orderStatistic_two_ae_eq :
    pdf (TauCeti.orderStatistic (2 : Fin 3))
        (ProbabilityTheory.cond volume (cyclicSet 3)) volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (maxCyclicDensity z) :=
  pdf_of_map_withDensity measurable_maxCyclicDensity hasPDF_orderStatistic_two
    map_orderStatistic_two_cond_cyclicSet_three

end Papers.arxiv_2012_05198
