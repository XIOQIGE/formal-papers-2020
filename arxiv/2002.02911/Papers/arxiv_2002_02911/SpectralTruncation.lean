module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.KirchhoffSpectrum
public import PaperLib.Analysis.MetricGraph.PeriodicSpectra
public import Papers.arxiv_2002_02911.CosinePowerFamily
public import Papers.arxiv_2002_02911.TestFunctions

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral

/-!
# Spectral Truncation, Exact Error Bound, and Approximate Spectrum Bounds

Formalization of Section 3 of `arXiv:2002.02911v2`
(`main.tex`, lines 324--451) under standard Lean axioms:
spectral summability, Section 3.1 truncation split ( and
), exact error bound $\mathcal{E}_\varphi(u, s)$ and Remark 3.2, approximate-spectrum error
bounds, and the genuine-carrier witness refuting unguarded
.

## Formalization Notes

- Section 3.2, Eq.  (`main.tex` line 417) places the absolute value outside
  the integral instead of inside around $\sin((\tilde{k}_j + k_j)\ell / (2t))$. Witness
  `not_approx_error_step_unguarded` refutes it on `cycleGraph 1` with `cosTestFun`.
-/

public section

open scoped Real Topology Interval
open Filter MeasureTheory MetricGraph Set

namespace Papers.arxiv_2002_02911

section SpectralSeries

private lemma hasSum_setIntegral_Ioc_nat {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0) volume) :
    HasSum (fun r : ℕ ↦ ∫ x in Set.Ioc (r : ℝ) ((r : ℝ) + 1), g x) (∫ x in Set.Ioi 0, g x) := by
  have hU : (⋃ r : ℕ, Set.Ioc (r : ℝ) ((r : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    refine ⟨fun ⟨r, hr, _⟩ ↦ (Nat.cast_nonneg r).trans_lt hr, fun hx ↦ ?_⟩
    have hpos : 0 < Nat.ceil x := Nat.ceil_pos.mpr hx
    refine ⟨Nat.ceil x - 1, ?_, ?_⟩
    · by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
    · have := Nat.le_ceil x; rw [Nat.cast_sub hpos, Nat.cast_one]; linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun r : ℕ ↦ Set.Ioc (r : ℝ) ((r : ℝ) + 1)) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hxi.2, hxj.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hxj.2, hxi.1]
  have hgU : IntegrableOn g (⋃ r : ℕ, Set.Ioc (r : ℝ) ((r : ℝ) + 1)) volume := by rwa [hU]
  simpa only [hU] using MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hgU

private lemma integrableOn_Ioi_mul {F : ℝ → ℝ} {u₀ c : ℝ} (hc : 0 < c)
    (hF : IntegrableOn F (Set.Ioi (c * u₀)) volume) :
    IntegrableOn (fun x : ℝ ↦ F (c * x)) (Set.Ioi u₀) volume ∧
      ∫ x in Set.Ioi u₀, F (c * x) = c⁻¹ * ∫ z in Set.Ioi (c * u₀), F z := by
  have hind : (Set.Ioi u₀).indicator (fun x ↦ F (c * x)) =
      fun x ↦ ((Set.Ioi (c * u₀)).indicator F) (c * x) := by
    ext x; simp only [Set.indicator_apply, Set.mem_Ioi, mul_lt_mul_iff_right₀ hc]
  refine ⟨by
    rw [← integrable_indicator_iff measurableSet_Ioi, hind]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hF).comp_mul_left' hc.ne', ?_⟩
  rw [← integral_indicator measurableSet_Ioi, hind,
    Measure.integral_comp_mul_left (fun z ↦ (Set.Ioi (c * u₀)).indicator F z) c,
    abs_of_pos (inv_pos.mpr hc), smul_eq_mul, integral_indicator measurableSet_Ioi]

private lemma mul_sub_le_setIntegral_Ioc {g : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Set.Ioc a b) volume) (hy : ∀ x ∈ Set.Ioc a b, y ≤ g x) :
    y * (b - a) ≤ ∫ x in Set.Ioc a b, g x := by
  have hconst : ∫ _ in Set.Ioc a b, y = y * (b - a) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
  exact hconst ▸ setIntegral_mono_on (integrableOn_const (by simp)) hg measurableSet_Ioc hy

/-- Absolute summability of `testMajorant φ` at the Kirchhoff eigenfrequencies. -/
theorem summable_testMajorant_kirchhoffEigenfreq {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) :
    Summable (fun m : ℕ ↦ testMajorant φ (G.kirchhoffEigenfreq m)) := by
  let _ := Fintype.ofFinite V
  rw [← summable_nat_add_iff (Fintype.card V)]
  have hc : 0 < Real.pi / G.totalLen := div_pos Real.pi_pos G.totalLen_pos
  have hF : IntegrableOn (testMajorant φ) (Set.Ioi ((Real.pi / G.totalLen) * 0)) volume := by
    simpa only [mul_zero] using hφ.integrableOn_testMajorant
  have hint : IntegrableOn (fun x : ℝ ↦ testMajorant φ (x * Real.pi / G.totalLen))
      (Set.Ioi 0) volume :=
    (integrableOn_Ioi_mul hc hF).1.congr_fun (fun x _ ↦ congrArg _ (by ring)) measurableSet_Ioi
  refine Summable.of_nonneg_of_le (fun _ ↦ testMajorant_nonneg φ _) (fun r ↦ ?_)
    (hasSum_setIntegral_Ioc_nat hint).summable
  have hweyl := G.weyl_lower_kirchhoffEigenfreq (r + Fintype.card V)
  rw [show ((r + Fintype.card V : ℕ) : ℝ) + 1 - Fintype.card V = (r : ℝ) + 1 by
    push_cast; ring] at hweyl
  have hle := mul_sub_le_setIntegral_Ioc (by linarith : (r : ℝ) ≤ r + 1)
    (hint.mono_set fun _ hx ↦ (Nat.cast_nonneg r).trans_lt hx.1)
    (y := testMajorant φ (((r : ℝ) + 1) * Real.pi / G.totalLen)) fun _ hx ↦
    testMajorant_antitone φ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx.2 Real.pi_pos.le) G.totalLen_pos.le)
  rw [show (r : ℝ) + 1 - r = 1 by ring, mul_one] at hle
  exact (testMajorant_antitone φ hweyl).trans hle

/-- Absolute summability of `|(fourierWaveReal φ (G.kirchhoffEigenfreq m)).re|`. -/
theorem summable_abs_re_fourierWaveReal_kirchhoffEigenfreq {V BEdge : Type*} [Finite V]
    [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) :
    Summable (fun m : ℕ ↦ |(fourierWaveReal φ (G.kirchhoffEigenfreq m)).re|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun m ↦ abs_re_fourierWaveReal_le_testMajorant φ (G.kirchhoffEigenfreq m))
    (summable_testMajorant_kirchhoffEigenfreq G hφ)

/-- Summability of `(fourierWaveReal φ (G.kirchhoffEigenfreq m)).re`. -/
theorem summable_re_fourierWaveReal_kirchhoffEigenfreq {V BEdge : Type*} [Finite V]
    [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) :
    Summable (fun m : ℕ ↦ (fourierWaveReal φ (G.kirchhoffEigenfreq m)).re) :=
  (summable_abs_re_fourierWaveReal_kirchhoffEigenfreq G hφ).of_abs

/-- Full symmetric spectral series `2 Re φ̂(0) + 2 ∑_{k_m > 0} Re φ̂(k_m)`. -/
noncomputable def spectralSeries {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (φ : ℝ → ℝ) : ℝ :=
  2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
    if 0 < G.kirchhoffEigenfreq m then (fourierWaveReal φ (G.kirchhoffEigenfreq m)).re else 0

/-- Definitional unfolding of `spectralSeries`. -/
theorem spectralSeries_def {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (φ : ℝ → ℝ) :
    spectralSeries G φ = 2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
      if 0 < G.kirchhoffEigenfreq m then
        (fourierWaveReal φ (G.kirchhoffEigenfreq m)).re
      else 0 := by
  rw [spectralSeries]

/-- On a connected graph, `spectralSeries G φ = 2 * ∑' m, (fourierWaveReal φ (k_m)).re`. -/
theorem spectralSeries_eq_tsum_of_isConnected {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) (φ : ℝ → ℝ)
    (hsum : Summable (fun m : ℕ ↦ (fourierWaveReal φ (G.kirchhoffEigenfreq m)).re)) :
    spectralSeries G φ = 2 * ∑' m : ℕ, (fourierWaveReal φ (G.kirchhoffEigenfreq m)).re := by
  let f : ℕ → ℝ := fun m ↦
    if 0 < G.kirchhoffEigenfreq m then (fourierWaveReal φ (G.kirchhoffEigenfreq m)).re else 0
  have hf_succ (m : ℕ) : f (m + 1) = (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re :=
    ite_eq_left_iff.mpr fun h ↦
      absurd ((G.kirchhoffEigenfreq_pos_iff hG _).mpr (Nat.le_add_left 1 m)) h
  have hsumf : Summable f :=
    (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hsum).congr fun m ↦ (hf_succ m).symm)
  have hf0 : f 0 = 0 := by simp [f, G.kirchhoffEigenfreq_zero]
  rw [spectralSeries_def, hsum.tsum_eq_zero_add, G.kirchhoffEigenfreq_zero, hsumf.tsum_eq_zero_add,
    hf0, zero_add, tsum_congr hf_succ]; ring

/-- Truncated spectral sum `S_J(t)`. -/
noncomputable def truncatedSum {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (φ : ℝ → ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ m ∈ Finset.range J, (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq m)).re

/-- Definitional unfolding of `truncatedSum`. -/
theorem truncatedSum_def {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (φ : ℝ → ℝ) (J : ℕ) (t : ℝ) :
    truncatedSum G φ J t = 2 * ∑ m ∈ Finset.range J,
      (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq m)).re := by
  rw [truncatedSum]

/-- Spectral remainder tail `R_J(t)`. -/
noncomputable def spectralRemainder {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (φ : ℝ → ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  2 * ∑' r : ℕ, (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re

/-- Definitional unfolding of `spectralRemainder`. -/
theorem spectralRemainder_def {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (φ : ℝ → ℝ) (J : ℕ) (t : ℝ) :
    spectralRemainder G φ J t = 2 * ∑' r : ℕ,
      (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re := by
  rw [spectralRemainder]

/-- Splitting identity `u[φ̂_t] = S_J(t) + R_J(t)`. -/
theorem spectralSeries_rescaleTestFun_eq_truncatedSum_add_remainder {V BEdge : Type*} [Finite V]
    [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected)
    {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ) {t : ℝ} (ht : 0 < t) (J : ℕ) :
    spectralSeries G (rescaleTestFun t φ) = truncatedSum G φ J t + spectralRemainder G φ J t := by
  let _ := Fintype.ofFinite V
  have hsum := summable_re_fourierWaveReal_kirchhoffEigenfreq G (hφ.rescale ht)
  rw [spectralSeries_eq_tsum_of_isConnected G hG _ hsum, truncatedSum_def, spectralRemainder_def,
    ← hsum.sum_add_tsum_nat_add J, mul_add]
  congr 1; exact congrArg (2 * ·) (tsum_congr fun r ↦ by rw [Nat.add_comm])

/-- Triangle inequality `|S_J(t) - χ| ≤ |u[φ̂_t] - χ| + |R_J(t)|`. -/
theorem abs_truncatedSum_sub_eulerChar_le {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) {t : ℝ} (ht : 0 < t) (J : ℕ) :
    |truncatedSum G φ J t - (G.eulerChar : ℝ)| ≤
      |spectralSeries G (rescaleTestFun t φ) - (G.eulerChar : ℝ)| +
        |spectralRemainder G φ J t| := by
  have h := spectralSeries_rescaleTestFun_eq_truncatedSum_add_remainder G hG hφ ht J
  rw [show truncatedSum G φ J t - G.eulerChar =
    (spectralSeries G (rescaleTestFun t φ) - G.eulerChar) - spectralRemainder G φ J t by linarith]
  exact abs_sub _ _

end SpectralSeries

section ExactErrorBound

/-- For `φ ∈ T` and `x ≤ 0`, `testMajorant φ x = 1`. -/
theorem testMajorant_eq_one_of_nonpos {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ)
    {x : ℝ} (hx : x ≤ 0) :
    testMajorant φ x = 1 := by
  refine le_antisymm (hφ.testMajorant_le_one x) ?_
  have h0 : (fourierWaveReal φ 0).re = 1 := by rw [fourierWaveReal_zero, hφ.integral_eq_one]; simp
  have hle := abs_re_fourierWaveReal_le_testMajorant_of_le φ hx; rwa [h0, abs_one] at hle

/-- For `φ ∈ T`, `testMajorant φ` is integrable on `(a, +∞)` for every `a : ℝ`. -/
theorem integrableOn_testMajorant_Ioi {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ)
    (a : ℝ) :
    IntegrableOn (testMajorant φ) (Set.Ioi a) volume := by
  by_cases ha : 0 ≤ a
  · exact hφ.integrableOn_testMajorant.mono_set (Set.Ioi_subset_Ioi ha)
  · push Not at ha
    rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
    refine IntegrableOn.union (IntegrableOn.of_bound (by simp [Real.volume_Ioc])
      (testMajorant_antitone φ).measurable.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_)) hφ.integrableOn_testMajorant
    rw [Real.norm_eq_abs, abs_of_nonneg (testMajorant_nonneg φ x)]; exact hφ.testMajorant_le_one x

/-- Exact remainder error bound $\mathcal{E}_\varphi(u, s)$ (`main.tex` line 349). -/
noncomputable def exactErrorBound (φ : ℝ → ℝ) (u s : ℝ) : ℝ :=
  (2 * s / Real.pi) * ∫ x in Set.Ioi (Real.pi * u / s), testMajorant φ x

/-- Definitional unfolding of `exactErrorBound`. -/
theorem exactErrorBound_def (φ : ℝ → ℝ) (u s : ℝ) :
    exactErrorBound φ u s =
      (2 * s / Real.pi) * ∫ x in Set.Ioi (Real.pi * u / s), testMajorant φ x := by
  rw [exactErrorBound]

private lemma setIntegral_Ioi_split_testMajorant {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioi a, testMajorant φ x =
      (∫ x in Set.Ioc a b, testMajorant φ x) + ∫ x in Set.Ioi b, testMajorant φ x := by
  rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_testMajorant_Ioi hφ a).mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_testMajorant_Ioi hφ b), Set.Ioc_union_Ioi_eq_Ioi hab]

/-- Positivity of $\mathcal{E}_\varphi(u, s)$ for all $u \in \mathbb{R}$ and $s > 0$. -/
theorem exactErrorBound_pos {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ) (u : ℝ)
    {s : ℝ} (hs : 0 < s) :
    0 < exactErrorBound φ u s := by
  rw [exactErrorBound_def]; set a := Real.pi * u / s
  have hc : 0 < testMajorant φ (a + 2) := hφ.testMajorant_pos (a + 2)
  have hsub : Set.Ioc (a + 1) (a + 2) ⊆ Set.Ioi a := fun _ hx ↦ lt_trans (lt_add_one a) hx.1
  have h1 := mul_sub_le_setIntegral_Ioc (by linarith : a + 1 ≤ a + 2)
    ((integrableOn_testMajorant_Ioi hφ a).mono_set hsub)
    (y := testMajorant φ (a + 2)) fun _ hx ↦ testMajorant_antitone φ hx.2
  rw [show a + 2 - (a + 1) = 1 by ring, mul_one] at h1
  have h2 := setIntegral_mono_set (integrableOn_testMajorant_Ioi hφ a)
    (Eventually.of_forall fun x ↦ testMajorant_nonneg φ x) (Filter.EventuallySubset.of_subset hsub)
  exact mul_pos (by positivity) (by linarith)

/-- Joint continuity of $(u, s) \mapsto \mathcal{E}_\varphi(u, s)$ on
$\mathbb{R} \times (0, +\infty)$. -/
theorem continuousOn_exactErrorBound {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ exactErrorBound φ p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  have hlip : LipschitzWith 1 (fun a : ℝ ↦ ∫ x in Set.Ioi a, testMajorant φ x) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    suffices h : ∀ x y : ℝ, x ≤ y →
        |(∫ t in Set.Ioi x, testMajorant φ t) - ∫ t in Set.Ioi y, testMajorant φ t| ≤ |x - y| by
      rcases le_total a b with hab | hba
      · exact h a b hab
      · rw [abs_sub_comm, abs_sub_comm a b]; exact h b a hba
    intro a b hab
    have hsplit := setIntegral_Ioi_split_testMajorant hφ hab
    have hnn : 0 ≤ ∫ x in Set.Ioc a b, testMajorant φ x :=
      setIntegral_nonneg measurableSet_Ioc fun x _ ↦ testMajorant_nonneg φ x
    have hle : ∫ x in Set.Ioc a b, testMajorant φ x ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) :=
      setIntegral_mono_on ((integrableOn_testMajorant_Ioi hφ a).mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun x _ ↦ hφ.testMajorant_le_one x
    have hconst : ∫ _ in Set.Ioc a b, (1 : ℝ) = b - a := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    rw [show (∫ x in Set.Ioi a, testMajorant φ x) - ∫ x in Set.Ioi b, testMajorant φ x =
        ∫ x in Set.Ioc a b, testMajorant φ x by linarith,
      abs_of_nonneg hnn, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    linarith
  have hpre : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * p.2 / Real.pi) (Set.univ ×ˢ Set.Ioi 0) :=
    ((continuous_const.mul continuous_snd).div_const Real.pi).continuousOn
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ Real.pi * p.1 / p.2) (Set.univ ×ˢ Set.Ioi 0) :=
    (continuous_const.mul continuous_fst).continuousOn.div continuous_snd.continuousOn
      fun _ hp ↦ hp.2.ne'
  exact (hpre.mul (hlip.continuous.comp_continuousOn harg)).congr fun p _ ↦
    exactErrorBound_def φ p.1 p.2

/-- Continuity of $u \mapsto \mathcal{E}_\varphi(u, s)$ for fixed $s > 0$. -/
theorem continuous_exactErrorBound_fst {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ)
    {s : ℝ} (hs : 0 < s) :
    Continuous (fun u : ℝ ↦ exactErrorBound φ u s) :=
  (continuousOn_exactErrorBound hφ).comp_continuous (continuous_id.prodMk continuous_const)
    fun u ↦ ⟨Set.mem_univ u, hs⟩

/-- Strict antitonicity of $u \mapsto \mathcal{E}_\varphi(u, s)$ for fixed $s > 0$. -/
theorem strictAnti_exactErrorBound_fst {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ)
    {s : ℝ} (hs : 0 < s) :
    StrictAnti (fun u : ℝ ↦ exactErrorBound φ u s) := by
  intro u₁ u₂ hu; dsimp only; rw [exactErrorBound_def, exactErrorBound_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  set a₁ := Real.pi * u₁ / s; set a₂ := Real.pi * u₂ / s
  have ha : a₁ < a₂ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hu Real.pi_pos) hs
  have hsplit := setIntegral_Ioi_split_testMajorant hφ ha.le
  have hle := mul_sub_le_setIntegral_Ioc ha.le
    ((integrableOn_testMajorant_Ioi hφ a₁).mono_set Set.Ioc_subset_Ioi_self)
    (y := testMajorant φ a₂) fun _ hx ↦ testMajorant_antitone φ hx.2
  have hpos : 0 < testMajorant φ a₂ * (a₂ - a₁) := mul_pos (hφ.testMajorant_pos a₂) (sub_pos.mpr ha)
  linarith

/-- Decay $\mathcal{E}_\varphi(u, s) \to 0$ as $u \to +\infty$ for fixed $s > 0$. -/
theorem tendsto_exactErrorBound_atTop_zero {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun u : ℝ ↦ exactErrorBound φ u s) atTop (𝓝 0) := by
  have hlim : Tendsto (fun a : ℝ ↦ ∫ x : ℝ, (Set.Ioi a).indicator (testMajorant φ) x)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := (Set.Ioi (0 : ℝ)).indicator (testMajorant φ))
      (Eventually.of_forall fun a ↦
        (testMajorant_antitone φ).measurable.indicator measurableSet_Ioi |>.aestronglyMeasurable)
      (eventually_atTop.mpr ⟨0, fun a ha ↦ Eventually.of_forall fun x ↦ ?_⟩)
      ((integrable_indicator_iff measurableSet_Ioi).mpr hφ.integrableOn_testMajorant)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨x, fun a ha ↦ by simp [Set.mem_Ioi, not_lt_of_ge ha]⟩))
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Set.indicator_nonneg (fun y _ ↦ testMajorant_nonneg φ y) x)]
    exact Set.indicator_le_indicator_of_subset (Set.Ioi_subset_Ioi ha) (testMajorant_nonneg φ) x
  have htail : Tendsto (fun a : ℝ ↦ ∫ x in Set.Ioi a, testMajorant φ x) atTop (𝓝 0) := by
    simpa [integral_indicator measurableSet_Ioi] using hlim
  have harg := (tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const hs
  simpa only [mul_zero] using ((htail.comp harg).const_mul (2 * s / Real.pi)).congr fun u ↦
    (exactErrorBound_def φ u s).symm

/-- Strict monotonicity of $s \mapsto \mathcal{E}_\varphi(u, s)$ on $(0, +\infty)$. -/
theorem strictMonoOn_exactErrorBound_snd {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ)
    (u : ℝ) :
    StrictMonoOn (fun s : ℝ ↦ exactErrorBound φ u s) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs_lt; dsimp only
  have hs₁p : 0 < s₁ := hs₁; have hs₂p : 0 < s₂ := hs₂
  have hcov (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun y ↦ testMajorant φ (Real.pi * y / s)) (Set.Ioi u) volume ∧
        exactErrorBound φ u s = 2 * ∫ y in Set.Ioi u, testMajorant φ (Real.pi * y / s) := by
    have hmul := integrableOn_Ioi_mul (div_pos Real.pi_pos hs) (by
      simpa only [div_mul_eq_mul_div] using integrableOn_testMajorant_Ioi hφ (Real.pi * u / s))
    have hfun : (fun y : ℝ ↦ testMajorant φ (Real.pi / s * y)) =
        fun y ↦ testMajorant φ (Real.pi * y / s) := funext fun y ↦ congrArg _ (by ring)
    rw [hfun] at hmul; refine ⟨hmul.1, ?_⟩
    rw [hmul.2, exactErrorBound_def, inv_div, div_mul_eq_mul_div]; field_simp [Real.pi_ne_zero]
  obtain ⟨hint₁, heq₁⟩ := hcov s₁ hs₁p; obtain ⟨hint₂, heq₂⟩ := hcov s₂ hs₂p
  let g₁ : ℝ → ℝ := fun y ↦ testMajorant φ (Real.pi * y / s₁)
  let g₂ : ℝ → ℝ := fun y ↦ testMajorant φ (Real.pi * y / s₂)
  have hle_pt : ∀ y, g₁ y ≤ g₂ y := fun y ↦ by
    rcases le_or_gt y 0 with hy | hy
    · simp only [g₁, g₂,
        testMajorant_eq_one_of_nonpos hφ (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hy) hs₁p.le),
        testMajorant_eq_one_of_nonpos hφ (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hy) hs₂p.le), le_rfl]
    · exact testMajorant_antitone φ (div_lt_div_of_pos_left (mul_pos Real.pi_pos hy) hs₁p hs_lt).le
  let yseq : ℕ → ℝ := fun n ↦ (max u 0 + 1) * (s₂ / s₁) ^ n
  have hratio : 1 < s₂ / s₁ := (one_lt_div hs₁p).mpr hs_lt
  have hy_gt (n : ℕ) : u < yseq n := by
    have h1 : max u 0 + 1 ≤ yseq n := by
      simpa [yseq] using mul_le_mul_of_nonneg_left (one_le_pow₀ hratio.le) (by positivity)
    linarith [le_max_left u 0]
  have hy_pos (n : ℕ) : 0 < yseq n := mul_pos (by positivity) (pow_pos (div_pos hs₂p hs₁p) n)
  have hexists_strict : ∃ n : ℕ, g₁ (yseq n) < g₂ (yseq n) := by
    by_contra hall; push Not at hall
    have heq_all (n : ℕ) : g₁ (yseq n) = g₂ (yseq n) := le_antisymm (hle_pt _) (hall n)
    have hstep (n : ℕ) : g₁ (yseq n) = g₂ (yseq (n + 1)) := by
      simp only [g₁, g₂, yseq, pow_succ]; congr 1; field_simp [hs₁p.ne', hs₂p.ne']
    have hconst : ∀ n, g₂ (yseq n) = g₂ (yseq 0) := fun n ↦ by
      induction n with | zero => rfl | succ n ih => rw [← hstep n, heq_all n, ih]
    have htend : Tendsto (fun n : ℕ ↦ Real.pi * yseq n / s₂) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt hratio).const_mul_atTop
        (by positivity : 0 < Real.pi * (max u 0 + 1) / s₂)).congr fun n ↦ by
          simp only [yseq]; ring
    exact (hφ.testMajorant_pos _).ne' <| tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)
      ((tendsto_testMajorant_atTop_zero φ).comp htend)
  obtain ⟨n₀, hn₀⟩ := hexists_strict
  set y₀ := yseq n₀; set x₁ := Real.pi * y₀ / s₂; set x₂ := Real.pi * y₀ / s₁
  have hx₁₂ : x₁ < x₂ := div_lt_div_of_pos_left (mul_pos Real.pi_pos (hy_pos n₀)) hs₁p hs_lt
  have hex_z₀ : ∃ z₀ ∈ Set.Ico x₁ x₂, testMajorant φ x₂ < |(fourierWaveReal φ z₀).re| := by
    by_contra hnone; push Not at hnone
    exact absurd (testMajorant_le_of_forall_ge fun z hz ↦ by
      by_cases hzx : z < x₂
      · exact hnone z ⟨hz, hzx⟩
      · exact abs_re_fourierWaveReal_le_testMajorant_of_le φ (le_of_not_gt hzx)) (not_le_of_gt hn₀)
  obtain ⟨z₀, ⟨hz₀1, hz₀2⟩, hz₀_gt⟩ := hex_z₀
  have hcont_re : Continuous (fun y : ℝ ↦ (fourierWaveReal φ y).re) := by
    rw [show (fun y ↦ (fourierWaveReal φ y).re) = fun y ↦ ∫ ℓ : ℝ, Real.cos (ℓ * y) * φ ℓ from
      funext fun y ↦ re_fourierWaveReal_eq_integral hφ.integrable y]
    refine MeasureTheory.continuous_of_dominated (bound := fun ℓ : ℝ ↦ |φ ℓ|)
      (fun y ↦ ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
        hφ.continuous).aestronglyMeasurable)
      (fun y ↦ Eventually.of_forall fun ℓ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg ℓ)]
        exact mul_le_of_le_one_left (hφ.nonneg ℓ) (Real.abs_cos_le_one _))
      hφ.integrable.abs (Eventually.of_forall fun ℓ ↦ by fun_prop)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
    (continuous_abs.comp hcont_re).continuousAt
    (|(fourierWaveReal φ z₀).re| - testMajorant φ x₂) (sub_pos.mpr hz₀_gt)
  set z' := min ((z₀ + x₂) / 2) (z₀ + δ / 2)
  have hz₀_lt_z' : z₀ < z' := lt_min (by linarith) (by linarith)
  have hz'_gt : x₁ < z' := hz₀1.trans_lt hz₀_lt_z'
  have hz'_lt : z' < x₂ := (min_le_left _ _).trans_lt (by linarith)
  have hz'_val : testMajorant φ x₂ < |(fourierWaveReal φ z').re| := by
    have hb := hδ_ball (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz₀_lt_z'.le)]
      linarith [min_le_right ((z₀ + x₂) / 2) (z₀ + δ / 2)])
    rw [Real.dist_eq, abs_lt] at hb; dsimp only [Function.comp_def] at hb; linarith [hb.1]
  set b := s₂ * z' / Real.pi
  have hab : y₀ < b := (lt_div_iff₀ Real.pi_pos).mpr <| by
    calc y₀ * Real.pi = s₂ * x₁ := by dsimp [x₁]; field_simp [hs₂p.ne']
      _ < s₂ * z' := mul_lt_mul_of_pos_left hz'_gt hs₂p
  have hIoc_sub : Set.Ioc y₀ b ⊆ Set.Ioi u := fun y hy ↦ (hy_gt n₀).trans hy.1
  have hgap := mul_sub_le_setIntegral_Ioc hab.le ((hint₂.sub hint₁).mono_set hIoc_sub)
    (y := |(fourierWaveReal φ z').re| - testMajorant φ x₂) fun y hy ↦ by
      have hg₁ : g₁ y ≤ testMajorant φ x₂ := testMajorant_antitone φ
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1.le Real.pi_pos.le) hs₁p.le)
      have hg₂ : |(fourierWaveReal φ z').re| ≤ g₂ y :=
        (abs_re_fourierWaveReal_le_testMajorant φ z').trans
          (testMajorant_antitone φ ((div_le_iff₀ hs₂p).mpr <| by
            calc Real.pi * y ≤ Real.pi * b := mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le
              _ = z' * s₂ := by dsimp [b]; field_simp [Real.pi_ne_zero]))
      exact sub_le_sub hg₂ hg₁
  have hsub_set := setIntegral_mono_set (hint₂.sub hint₁)
    (Eventually.of_forall fun y ↦ sub_nonneg.mpr (hle_pt y))
    (Filter.EventuallySubset.of_subset hIoc_sub)
  have hpos : 0 < (|(fourierWaveReal φ z').re| - testMajorant φ x₂) * (b - y₀) :=
    mul_pos (sub_pos.mpr hz'_val) (sub_pos.mpr hab)
  have hdiff := integral_sub hint₂ hint₁
  change (∫ y in Set.Ioi u, g₂ y - g₁ y) =
    (∫ y in Set.Ioi u, g₂ y) - ∫ y in Set.Ioi u, g₁ y at hdiff
  change (|(fourierWaveReal φ z').re| - testMajorant φ x₂) * (b - y₀) ≤
    ∫ y in Set.Ioc y₀ b, (g₂ y - g₁ y) at hgap
  change ∫ y in Set.Ioc y₀ b, (g₂ y - g₁ y) ≤ ∫ y in Set.Ioi u, (g₂ y - g₁ y) at hsub_set
  rw [heq₁, heq₂]; linarith

/-- General antitone-majorant spectral remainder bound. -/
theorem abs_spectralRemainder_le_of_antitone_majorant {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (φ F : ℝ → ℝ) (J : ℕ)
    {t : ℝ} (ht : 0 < t)
    (hF_anti : AntitoneOn F (Set.Ioi (Real.pi * ((J : ℝ) - Fintype.card V) / (G.totalLen * t))))
    (hF_int : IntegrableOn F (Set.Ioi (Real.pi * ((J : ℝ) - Fintype.card V) / (G.totalLen * t))))
    (hF_maj : ∀ y : ℝ, G.kirchhoffEigenfreq J / t ≤ y → |(fourierWaveReal φ y).re| ≤ F y) :
    |spectralRemainder G φ J t| ≤
      (2 * G.totalLen * t / Real.pi) *
        ∫ x in Set.Ioi (Real.pi * ((J : ℝ) - Fintype.card V) / (G.totalLen * t)), F x := by
  set u₀ : ℝ := (J : ℝ) - Fintype.card V
  set c : ℝ := Real.pi / (G.totalLen * t); set a : ℝ := Real.pi * u₀ / (G.totalLen * t)
  have hc_pos : 0 < c := div_pos Real.pi_pos (mul_pos G.totalLen_pos ht)
  have ha_eq : a = c * u₀ := by dsimp [a, c]; ring
  have hmul := integrableOn_Ioi_mul hc_pos (ha_eq ▸ hF_int)
  let g : ℝ → ℝ := fun x ↦ F (c * (u₀ + x))
  have hind : (Set.Ioi (0 : ℝ)).indicator g =
      fun x ↦ ((Set.Ioi u₀).indicator (fun y ↦ F (c * y))) (u₀ + x) := by
    ext x; simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_right, g]
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi, hind]
    exact MeasureTheory.Integrable.comp_add_left
      ((integrable_indicator_iff measurableSet_Ioi).mpr hmul.1) u₀
  have hg_eq : ∫ x in Set.Ioi 0, g x = c⁻¹ * ∫ z in Set.Ioi a, F z := by
    rw [← integral_indicator measurableSet_Ioi, hind,
      MeasureTheory.integral_add_left_eq_self _ u₀, integral_indicator measurableSet_Ioi,
      hmul.2, ← ha_eq]
  have hhasSum := hasSum_setIntegral_Ioc_nat hg_int
  have hterm (r : ℕ) :
      |(fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re| ≤
        ∫ x in Set.Ioc (r : ℝ) ((r : ℝ) + 1), g x := by
    have hweyl := G.weyl_lower_kirchhoffEigenfreq (J + r)
    rw [show ((J + r : ℕ) : ℝ) + 1 - Fintype.card V = u₀ + (r : ℝ) + 1 by
      dsimp [u₀]; push_cast; ring] at hweyl
    have hweyl_t : c * (u₀ + (r : ℝ) + 1) ≤ G.kirchhoffEigenfreq (J + r) / t :=
      (le_of_eq (by dsimp [c]; ring)).trans (div_le_div_of_nonneg_right hweyl ht.le)
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have ha_lt : a < c * (u₀ + (r : ℝ) + 1) := ha_eq ▸ mul_lt_mul_of_pos_left (by linarith) hc_pos
    have hmaj : |(fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re| ≤
        F (c * (u₀ + (r : ℝ) + 1)) := by
      rw [fourierWaveReal_rescaleTestFun ht]
      exact (hF_maj _ (div_le_div_of_nonneg_right
        (G.monotone_kirchhoffEigenfreq (Nat.le_add_right J r)) ht.le)).trans
        (hF_anti ha_lt (ha_lt.trans_le hweyl_t) hweyl_t)
    have hint_le := mul_sub_le_setIntegral_Ioc (by linarith : (r : ℝ) ≤ r + 1)
      (hg_int.mono_set fun _ hx ↦ hr_nn.trans_lt hx.1)
      (y := F (c * (u₀ + (r : ℝ) + 1))) fun x hx ↦ by
        have hx_mem : c * (u₀ + x) ∈ Set.Ioi a := by
          rw [Set.mem_Ioi, ha_eq]
          exact mul_lt_mul_of_pos_left (by linarith [hr_nn.trans_lt hx.1]) hc_pos
        exact hF_anti hx_mem ha_lt (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hc_pos.le)
    rw [show (r : ℝ) + 1 - r = 1 by ring, mul_one] at hint_le; exact hmaj.trans hint_le
  have hsum_abs : Summable (fun r : ℕ ↦
      |(fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hhasSum.summable
  have htsum_abs :
      ∑' r : ℕ, |(fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re| ≤
        (G.totalLen * t / Real.pi) * ∫ z in Set.Ioi a, F z := by
    have h1 := hsum_abs.tsum_le_tsum hterm hhasSum.summable
    rwa [hhasSum.tsum_eq, hg_eq, (by dsimp [c]; rw [inv_div] : c⁻¹ = G.totalLen * t / Real.pi)]
      at h1
  have hnorm :
      |∑' r : ℕ, (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re| ≤
      ∑' r : ℕ, |(fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re| := by
    have hsum_norm : Summable (fun r : ℕ ↦
        ‖(fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
  rw [spectralRemainder_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |∑' r : ℕ, (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re|
      ≤ 2 * ∑' r : ℕ, |(fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (J + r))).re| :=
        mul_le_mul_of_nonneg_left hnorm zero_le_two
    _ ≤ 2 * ((G.totalLen * t / Real.pi) * ∫ z in Set.Ioi a, F z) :=
        mul_le_mul_of_nonneg_left htsum_abs zero_le_two
    _ = (2 * G.totalLen * t / Real.pi) * ∫ z in Set.Ioi a, F z := by ring

/-- Exact spectral remainder error bound `|R_J(t)| ≤ E_φ(J - M, L * t)` (`main.tex` lines
340--350). -/
theorem abs_spectralRemainder_le_exactErrorBound {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) (J : ℕ) {t : ℝ} (ht : 0 < t) :
    |spectralRemainder G φ J t| ≤
      exactErrorBound φ ((J : ℝ) - Fintype.card V) (G.totalLen * t) := by
  rw [exactErrorBound_def,
    show 2 * (G.totalLen * t) / Real.pi = 2 * G.totalLen * t / Real.pi by ring]
  exact abs_spectralRemainder_le_of_antitone_majorant G φ (testMajorant φ) J ht
    ((testMajorant_antitone φ).antitoneOn _) (integrableOn_testMajorant_Ioi hφ _)
    fun y _ ↦ abs_re_fourierWaveReal_le_testMajorant φ y

end ExactErrorBound

section ApproximateSpectrum

/-- Approximate truncated spectral sum `S̃_J(t)` (`main.tex` line 389). -/
noncomputable def approxTruncatedSum (φ : ℝ → ℝ) (kTilde : ℕ → ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ m ∈ Finset.range J, (fourierWaveReal (rescaleTestFun t φ) (kTilde m)).re

/-- Definitional unfolding of `approxTruncatedSum`. -/
theorem approxTruncatedSum_def (φ : ℝ → ℝ) (kTilde : ℕ → ℝ) (J : ℕ) (t : ℝ) :
    approxTruncatedSum φ kTilde J t =
      2 * ∑ m ∈ Finset.range J, (fourierWaveReal (rescaleTestFun t φ) (kTilde m)).re := by
  rw [approxTruncatedSum]

/-- Approximate total error bound `Ẽ_φ(u, L, t)` (, line 423). -/
noncomputable def approxErrorBound (φ : ℝ → ℝ) (δ u L t : ℝ) (J : ℕ) : ℝ :=
  exactErrorBound φ u (L * t) + 2 * δ * (J : ℝ) / t

/-- Definitional unfolding of `approxErrorBound`. -/
theorem approxErrorBound_def (φ : ℝ → ℝ) (δ u L t : ℝ) (J : ℕ) :
    approxErrorBound φ δ u L t J = exactErrorBound φ u (L * t) + 2 * δ * (J : ℝ) / t := by
  rw [approxErrorBound]

private lemma re_fourierWaveReal_eq_intervalIntegral_one {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun 1 φ) (k : ℝ) :
    (fourierWaveReal φ k).re = ∫ ℓ in (0 : ℝ)..1, Real.cos (ℓ * k) * φ ℓ := by
  rw [re_fourierWaveReal_eq_integral hφ.integrable k, intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ℓ hℓ ↦ ?_).symm
  have h0 : φ ℓ = 0 := by
    by_cases hle : ℓ ≤ 0
    · exact hφ.eq_zero_of_le_zero hle
    · exact hφ.eq_zero_of_ge (le_of_not_gt fun hlt ↦ hℓ ⟨lt_of_not_ge hle, hlt.le⟩)
  simp [h0]

/-- Repaired intermediate bound for Section 3.2 placing `|sin ...|` inside the integral. -/
theorem abs_approxTruncatedSum_sub_truncatedSum_le_integral {V BEdge : Type*} [Finite V]
    [Fintype BEdge] (G : MetricGraph V BEdge Empty) {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun 1 φ)
    (kTilde : ℕ → ℝ) (J : ℕ) {t δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ)
    (hk : ∀ m < J, |kTilde m - G.kirchhoffEigenfreq m| ≤ δ) :
    |approxTruncatedSum φ kTilde J t - truncatedSum G φ J t| ≤
      (2 * δ / t) * ∑ m ∈ Finset.range J,
        ∫ ℓ in (0 : ℝ)..1,
          |Real.sin (((kTilde m + G.kirchhoffEigenfreq m) * ℓ) / (2 * t))| * φ ℓ := by
  rw [approxTruncatedSum_def, truncatedSum_def, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_sub_distrib]
  have hφ_c := hφ.continuous
  have hterm (m : ℕ) (hm : m ∈ Finset.range J) :
      |(fourierWaveReal (rescaleTestFun t φ) (kTilde m)).re -
          (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq m)).re| ≤
        (δ / t) * ∫ ℓ in (0 : ℝ)..1,
          |Real.sin (((kTilde m + G.kirchhoffEigenfreq m) * ℓ) / (2 * t))| * φ ℓ := by
    rw [fourierWaveReal_rescaleTestFun ht, fourierWaveReal_rescaleTestFun ht,
      re_fourierWaveReal_eq_intervalIntegral_one hφ,
      re_fourierWaveReal_eq_intervalIntegral_one hφ,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    set k := G.kirchhoffEigenfreq m; set β := (kTilde m - k) / (2 * t)
    have hrew : (fun ℓ : ℝ ↦ Real.cos (ℓ * (kTilde m / t)) * φ ℓ - Real.cos (ℓ * (k / t)) * φ ℓ) =
        fun ℓ : ℝ ↦ -2 * Real.sin (((kTilde m + k) * ℓ) / (2 * t)) * Real.sin (β * ℓ) * φ ℓ := by
      ext ℓ; rw [← sub_mul, Real.cos_sub_cos]
      rw [show (ℓ * (kTilde m / t) + ℓ * (k / t)) / 2 = ((kTilde m + k) * ℓ) / (2 * t) by ring,
        show (ℓ * (kTilde m / t) - ℓ * (k / t)) / 2 = β * ℓ by dsimp [β]; ring]
    rw [hrew]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun ℓ hℓ ↦ ?_
    have hsin_le : |Real.sin (β * ℓ)| ≤ δ / (2 * t) := by
      refine Real.abs_sin_le_abs.trans ?_
      have hβ : |β| = |kTilde m - k| / (2 * t) := by
        dsimp [β]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
      rw [abs_mul, abs_of_nonneg hℓ.1, hβ]
      have hnum : |kTilde m - k| * ℓ ≤ δ * 1 :=
        mul_le_mul (hk m (Finset.mem_range.mp hm)) hℓ.2 hℓ.1 hδ
      rw [mul_one] at hnum
      calc |kTilde m - k| / (2 * t) * ℓ = (|kTilde m - k| * ℓ) / (2 * t) := by ring
        _ ≤ δ / (2 * t) := div_le_div_of_nonneg_right hnum (by positivity)
    calc |-2 * Real.sin (((kTilde m + k) * ℓ) / (2 * t)) * Real.sin (β * ℓ) * φ ℓ|
        = 2 * |Real.sin (β * ℓ)| * (|Real.sin (((kTilde m + k) * ℓ) / (2 * t))| * φ ℓ) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two,
            abs_of_nonneg (hφ.nonneg ℓ)]; ring
      _ ≤ 2 * (δ / (2 * t)) * (|Real.sin (((kTilde m + k) * ℓ) / (2 * t))| * φ ℓ) := by
          gcongr; exact mul_nonneg (abs_nonneg _) (hφ.nonneg ℓ)
      _ = (δ / t) * (|Real.sin (((kTilde m + k) * ℓ) / (2 * t))| * φ ℓ) := by field_simp [ht.ne']
  calc 2 * |∑ m ∈ Finset.range J, ((fourierWaveReal (rescaleTestFun t φ) (kTilde m)).re -
          (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq m)).re)|
      ≤ 2 * ∑ m ∈ Finset.range J, |(fourierWaveReal (rescaleTestFun t φ) (kTilde m)).re -
          (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq m)).re| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
    _ ≤ 2 * ∑ m ∈ Finset.range J, (δ / t) * ∫ ℓ in (0 : ℝ)..1,
          |Real.sin (((kTilde m + G.kirchhoffEigenfreq m) * ℓ) / (2 * t))| * φ ℓ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le_two
    _ = (2 * δ / t) * ∑ m ∈ Finset.range J, ∫ ℓ in (0 : ℝ)..1,
          |Real.sin (((kTilde m + G.kirchhoffEigenfreq m) * ℓ) / (2 * t))| * φ ℓ := by
        rw [← Finset.mul_sum]; ring

/-- Uniform linear perturbation bound `|S̃_J(t) - S_J(t)| ≤ 2 δ J / t`. -/
theorem abs_approxTruncatedSum_sub_truncatedSum_le {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun 1 φ)
    (kTilde : ℕ → ℝ) (J : ℕ) {t δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ)
    (hk : ∀ m < J, |kTilde m - G.kirchhoffEigenfreq m| ≤ δ) :
    |approxTruncatedSum φ kTilde J t - truncatedSum G φ J t| ≤ 2 * δ * (J : ℝ) / t := by
  have hφ_c := hφ.continuous
  have hint1 : ∫ ℓ in (0 : ℝ)..1, φ ℓ = 1 := by
    have h0 := re_fourierWaveReal_eq_intervalIntegral_one hφ 0
    simpa [fourierWaveReal_zero, hφ.integral_eq_one] using h0.symm
  have hsum : ∑ m ∈ Finset.range J, ∫ ℓ in (0 : ℝ)..1,
        |Real.sin (((kTilde m + G.kirchhoffEigenfreq m) * ℓ) / (2 * t))| * φ ℓ ≤ (J : ℝ) :=
    (Finset.sum_le_sum fun m _ ↦
      (intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1) (hφ_c.intervalIntegrable 0 1)
        fun ℓ _ ↦ mul_le_of_le_one_left (hφ.nonneg ℓ) (Real.abs_sin_le_one _)).trans_eq
          hint1).trans_eq
      (by simp)
  calc |approxTruncatedSum φ kTilde J t - truncatedSum G φ J t|
      ≤ (2 * δ / t) * ∑ m ∈ Finset.range J, ∫ ℓ in (0 : ℝ)..1,
          |Real.sin (((kTilde m + G.kirchhoffEigenfreq m) * ℓ) / (2 * t))| * φ ℓ :=
        abs_approxTruncatedSum_sub_truncatedSum_le_integral G hφ kTilde J ht hδ hk
    _ ≤ (2 * δ / t) * (J : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * δ * (J : ℝ) / t := by ring

/-- Genuine-carrier counterexample refuting unguarded Eq.  (`main.tex`
line 417) on `cycleGraph 1 zero_lt_one` with `cosTestFun`. -/
theorem not_approx_error_step_unguarded :
    let G := cycleGraph 1 zero_lt_one
    let t : ℝ := 257 / 256
    let δ : ℝ := Real.pi / 64
    let kTilde : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 2 * Real.pi + δ
    G.IsConnected ∧
    1 / G.minOrbitLength ≤ t ∧
    0 < δ ∧ δ ≤ t / (8 * (2 : ℕ)) ∧
    (∀ m < 2, |kTilde m - G.kirchhoffEigenfreq m| ≤ δ) ∧
    (2 * δ / t) * ∑ m ∈ Finset.range 2,
      |∫ ℓ in (0 : ℝ)..1,
        Real.sin (((kTilde m + G.kirchhoffEigenfreq m) * ℓ) / (2 * t)) * cosTestFun ℓ| = 0 ∧
    0 < |approxTruncatedSum cosTestFun kTilde 2 t - truncatedSum G cosTestFun 2 t| ∧
    ¬ (|approxTruncatedSum cosTestFun kTilde 2 t - truncatedSum G cosTestFun 2 t| ≤
      (2 * δ / t) * ∑ m ∈ Finset.range 2,
        |∫ ℓ in (0 : ℝ)..1,
          Real.sin (((kTilde m + G.kirchhoffEigenfreq m) * ℓ) / (2 * t)) * cosTestFun ℓ|) := by
  dsimp only
  set G := cycleGraph 1 zero_lt_one; set t : ℝ := 257 / 256; set δ : ℝ := Real.pi / 64
  set kTilde : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 2 * Real.pi + δ
  have ht_pos : 0 < t := by norm_num [t]
  have hδ_pos : 0 < δ := by positivity
  have hk0 : G.kirchhoffEigenfreq 0 = 0 := G.kirchhoffEigenfreq_zero
  have hk1 : G.kirchhoffEigenfreq 1 = 2 * Real.pi := by
    rw [kirchhoffEigenfreq_def, kirchhoffEigval_def, cycleGraph_kirchhoff_schrodingerEigval_eq]
    norm_num; exact Real.sqrt_sq Real.two_pi_pos.le
  have hmin : G.minOrbitLength = 1 := minOrbitLength_cycleGraph 1 zero_lt_one
  have hcond_err : ∀ m < 2, |kTilde m - G.kirchhoffEigenfreq m| ≤ δ := fun m hm ↦ by
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp [kTilde, hk0, hδ_pos.le]
    · simp [kTilde, hk1, abs_of_pos hδ_pos]
  have hcond_δ : δ ≤ t / (8 * (2 : ℕ)) := by have := Real.pi_lt_four; dsimp [δ, t]; linarith
  have hrhs0 : (2 * δ / t) * ∑ m ∈ Finset.range 2,
      |∫ ℓ in (0 : ℝ)..1,
        Real.sin (((kTilde m + G.kirchhoffEigenfreq m) * ℓ) / (2 * t)) * cosTestFun ℓ| = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hm0 : ∫ ℓ in (0 : ℝ)..1,
        Real.sin (((kTilde 0 + G.kirchhoffEigenfreq 0) * ℓ) / (2 * t)) * cosTestFun ℓ = 0 := by
      simp [kTilde, hk0]
    have hfreq1 : (kTilde 1 + G.kirchhoffEigenfreq 1) / (2 * t) = 2 * Real.pi := by
      simp only [kTilde, one_ne_zero, ↓reduceIte, hk1]; dsimp [δ, t]; ring
    have hm1 : ∫ ℓ in (0 : ℝ)..1,
        Real.sin (((kTilde 1 + G.kirchhoffEigenfreq 1) * ℓ) / (2 * t)) * cosTestFun ℓ = 0 := by
      have harg : (fun ℓ : ℝ ↦
          Real.sin (((kTilde 1 + G.kirchhoffEigenfreq 1) * ℓ) / (2 * t)) * cosTestFun ℓ) =
          fun ℓ ↦ Real.sin (2 * Real.pi * ℓ) * cosTestFun ℓ := funext fun ℓ ↦ by
        rw [show ((kTilde 1 + G.kirchhoffEigenfreq 1) * ℓ) / (2 * t) =
          ((kTilde 1 + G.kirchhoffEigenfreq 1) / (2 * t)) * ℓ by ring, hfreq1]
      rw [harg]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun ℓ : ℝ ↦ Real.sin (2 * Real.pi * ℓ) * cosTestFun ℓ) 1 (a := 0) (b := 1)
      norm_num at hsub
      have hanti : (fun ℓ : ℝ ↦ Real.sin (2 * Real.pi * (1 - ℓ)) * cosTestFun (1 - ℓ)) =
          fun ℓ ↦ -(Real.sin (2 * Real.pi * ℓ) * cosTestFun ℓ) := funext fun ℓ ↦ by
        have hsin : Real.sin (2 * Real.pi * (1 - ℓ)) = -Real.sin (2 * Real.pi * ℓ) := by
          rw [show 2 * Real.pi * (1 - ℓ) = 2 * Real.pi - 2 * Real.pi * ℓ by ring,
            Real.sin_two_pi_sub]
        have hcos : cosTestFun (1 - ℓ) = cosTestFun ℓ := by
          rw [cosTestFun_apply, cosTestFun_apply]
          have hiff : (1 - ℓ) ∈ Set.Icc (0 : ℝ) 1 ↔ ℓ ∈ Set.Icc (0 : ℝ) 1 := by
            simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
          split_ifs with h1 h2 h2
          · rw [show 2 * Real.pi * (1 - ℓ) = 2 * Real.pi - 2 * Real.pi * ℓ by ring,
              Real.cos_two_pi_sub]
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · rfl
        rw [hsin, hcos]; ring
      rw [hanti, intervalIntegral.integral_neg] at hsub; linarith
    rw [hm0, hm1]; simp
  have hlhs_pos :
      0 < |approxTruncatedSum cosTestFun kTilde 2 t - truncatedSum G cosTestFun 2 t| := by
    rw [approxTruncatedSum_def, truncatedSum_def, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one,
      (by simp [kTilde, hk0] : (fourierWaveReal (rescaleTestFun t cosTestFun) (kTilde 0)).re =
        (fourierWaveReal (rescaleTestFun t cosTestFun) (G.kirchhoffEigenfreq 0)).re)]
    set x₁ := 2 * Real.pi / t; set x₂ := (2 * Real.pi + δ) / t
    have hx₁_gt_pi : Real.pi < x₁ := by dsimp [x₁, t]; nlinarith [Real.pi_pos]
    have hx₁_lt_2pi : x₁ < 2 * Real.pi := by dsimp [x₁, t]; nlinarith [Real.pi_pos]
    have hx₂_eq : x₂ = 4 * Real.pi - x₁ := by dsimp [x₁, x₂, δ, t]; ring
    have hx₂_gt_2pi : 2 * Real.pi < x₂ := by linarith
    have hx₂_lt_3pi : x₂ < 3 * Real.pi := by linarith
    have hre_form {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 2 * Real.pi) (hx2 : x ≠ -(2 * Real.pi)) :
        (fourierWaveReal cosTestFun x).re =
          -(4 * Real.pi ^ 2 * Real.sin x) / (x * (x - 2 * Real.pi) * (x + 2 * Real.pi)) := by
      rw [fourierWaveReal_cosTestFun hx0 hx1 hx2]
      have hexp : Complex.exp (Complex.I * (x : ℂ) / 2) =
          (Real.cos (x / 2) : ℂ) + (Real.sin (x / 2) : ℂ) * Complex.I := by
        rw [show Complex.I * (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hre : (((-(8 * Real.pi ^ 2) / (x * (x - 2 * Real.pi) * (x + 2 * Real.pi)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) / 2) * (Real.sin (x / 2) : ℂ)).re =
          (-(8 * Real.pi ^ 2) / (x * (x - 2 * Real.pi) * (x + 2 * Real.pi))) *
            Real.cos (x / 2) * Real.sin (x / 2) := by
        rw [hexp]; simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
      rw [hre, show Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) by
        simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (x / 2)]
      ring
    have hsin₁ : Real.sin x₁ < 0 := by
      have h := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith : x₁ - 2 * Real.pi < 0)
        (by linarith : -Real.pi < x₁ - 2 * Real.pi)
      rwa [Real.sin_sub_two_pi] at h
    have hsin₂ : Real.sin x₂ = -Real.sin x₁ := by
      rw [hx₂_eq, show 4 * Real.pi - x₁ = (2 * Real.pi - x₁) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_two_pi_sub]
    have hre₁ : (fourierWaveReal (rescaleTestFun t cosTestFun) (G.kirchhoffEigenfreq 1)).re =
        (fourierWaveReal cosTestFun x₁).re := by rw [fourierWaveReal_rescaleTestFun ht_pos, hk1]
    have hre₂ : (fourierWaveReal (rescaleTestFun t cosTestFun) (kTilde 1)).re =
        (fourierWaveReal cosTestFun x₂).re := by
      rw [fourierWaveReal_rescaleTestFun ht_pos]; simp [kTilde, x₂]
    rw [hre₁, hre₂,
      hre_form (x := x₂) (by linarith) (by linarith) (by linarith),
      hre_form (x := x₁) (by linarith) (by linarith) (by linarith), hsin₂]
    set q := 4 * Real.pi ^ 2 * ((-Real.sin x₁) / (-(x₁ - 2 * Real.pi)))
    have hq_pos : 0 < q :=
      mul_pos (by positivity) (div_pos (neg_pos.mpr hsin₁) (neg_pos.mpr (by linarith)))
    have hlt_frac : q / (x₂ * (x₂ + 2 * Real.pi)) < q / (x₁ * (x₁ + 2 * Real.pi)) :=
      div_lt_div_of_pos_left hq_pos (by nlinarith) (by nlinarith)
    have hne : x₁ - 2 * Real.pi ≠ 0 := by linarith
    have heq₁ : -(4 * Real.pi ^ 2 * Real.sin x₁) / (x₁ * (x₁ - 2 * Real.pi) * (x₁ + 2 * Real.pi)) =
        -(q / (x₁ * (x₁ + 2 * Real.pi))) := by dsimp [q]; field_simp [hne]
    have heq₂ : -(4 * Real.pi ^ 2 * (-Real.sin x₁)) /
          (x₂ * (x₂ - 2 * Real.pi) * (x₂ + 2 * Real.pi)) =
        -(q / (x₂ * (x₂ + 2 * Real.pi))) := by
      rw [show x₂ - 2 * Real.pi = -(x₁ - 2 * Real.pi) by linarith]; dsimp [q]; field_simp [hne]
    rw [heq₁, heq₂]
    set a0 := (fourierWaveReal (rescaleTestFun t cosTestFun) (G.kirchhoffEigenfreq 0)).re
    rw [show 2 * (a0 + -(q / (x₂ * (x₂ + 2 * Real.pi)))) -
        2 * (a0 + -(q / (x₁ * (x₁ + 2 * Real.pi)))) =
        2 * (q / (x₁ * (x₁ + 2 * Real.pi)) - q / (x₂ * (x₂ + 2 * Real.pi))) by ring,
      abs_of_pos (by linarith)]
    linarith
  refine ⟨isConnected_cycleGraph 1 zero_lt_one, ?_, hδ_pos, hcond_δ, hcond_err, hrhs0, hlhs_pos, ?_⟩
  · rw [hmin, div_one]; norm_num [t]
  · rw [hrhs0]; exact not_le_of_gt hlhs_pos

end ApproximateSpectrum

end Papers.arxiv_2002_02911
