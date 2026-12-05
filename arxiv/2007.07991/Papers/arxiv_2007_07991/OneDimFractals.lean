module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Generalization of the
   Hausdorff Dimension Theorem for Fractals", arXiv:2007.07991v1 (submitted 2020-07-15, updated
   2021-06-05), https://arxiv.org/abs/2007.07991, DOI: https://doi.org/10.3390/math9131546.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_07991.ProductDimension

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# One-Dimensional Fractals and Continuum Families (`Lemmas 3.1–3.2`)

Formalization of Section 3 (`Lemma 3.1` and `Lemma 3.2`, equations `11`–`15`) of Mohsen Soltanifar,
*A Generalization of the Hausdorff Dimension Theorem for Fractals* (`arXiv:2007.07991v1`).

## Main declarations

- `geometricRatioOfDimH`, `exists_geometricRatio_of_dimH`: contraction parameter
  $\beta_0 = (s_0 + 1)^{-1/r} \in (0, 1/(s_0 + 1))$ solving $\log(s_0 + 1)/(-\log \beta_0) = r$.
- `oneDimFractalZeroMeasure` (eq. `11`), `oneDimFractalFullDimZeroMeasure` (eq. `12`),
  `oneDimFractalPosMeasure`: explicit one-dimensional fractals in all three cases of `Lemma 3.1`.
- `exists_fractal_real`: `Lemma 3.1`, existence of a fractal in $\mathbb{R}$ with Hausdorff
  dimension $1_{\{0\}}(l) \cdot r + 1_{(0,\infty)}(l)$ and Lebesgue measure $l$.
- `oneDimFractalZeroMeasureFamily` (eq. `13`), `oneDimFractalFullDimZeroMeasureFamily` (eq. `14`),
  `oneDimFractalPosMeasureFamily` (eq. `15`): continuum-indexed families of distinct fractals in
  $\mathbb{R}$.
- `exists_continuum_fractals_real`: `Lemma 3.2`, existence of a continuum $\mathfrak{c}$ of
  distinct fractals in $\mathbb{R}$ with prescribed Hausdorff dimension and Lebesgue measure.

## Source correspondence

- `Lemma 3.1` (`main.tex:206-229`, eqs. `11`–`12`):
  `oneDimFractalZeroMeasure`, `oneDimFractalFullDimZeroMeasure`, `oneDimFractalPosMeasure`,
  `exists_fractal_real`.
- `Lemma 3.2` (`main.tex:232-261`, eqs. `13`–`15`):
  `oneDimFractalZeroMeasureFamily`, `oneDimFractalFullDimZeroMeasureFamily`,
  `oneDimFractalPosMeasureFamily`, `exists_continuum_fractals_real`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Cardinal ENNReal Pointwise

namespace Papers.arxiv_2007_07991

/-! ### Measure and Dimension Helpers on `ℝ` -/

private lemma smallInductiveDimension_eq_zero_of_le_zero_of_nonempty {S : Set ℝ}
    (hS : S.Nonempty) (hle : smallInductiveDimension S ≤ 0) :
    smallInductiveDimension S = 0 := by
  have : Nonempty S := hS.to_subtype
  have : ZeroDimensionalSpace S :=
    smallInductiveDimension_le_zero_iff_zeroDimensionalSpace.mp hle
  exact smallInductiveDimension_eq_zero_of_zeroDimensionalSpace (X := S)

private lemma volume_image_add_right {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ) :
    volume ((fun y : ℝ ↦ y + c) '' S) = volume S := by
  have hpre : (fun y : ℝ ↦ y + c) '' S = (fun y : ℝ ↦ y + (-c)) ⁻¹' S := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      convert hx using 1
      ring
    · intro hy
      refine ⟨y + (-c), hy, by ring⟩
  rw [hpre]
  exact (measurePreserving_add_right volume (-c)).measure_preimage hS.nullMeasurableSet

private lemma volume_smul_real_of_pos {c : ℝ} (hc : 0 < c) {S : Set ℝ} (hS : MeasurableSet S) :
    volume (c • S) = ENNReal.ofReal c * volume S := by
  have : IsLocallyFiniteMeasure (Measure.map (fun x : ℝ ↦ c⁻¹ * x) volume) :=
    ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [Measure.map_apply (measurable_const_mul c⁻¹) measurableSet_Ioo]
      refine lt_of_le_of_lt (measure_mono fun y hy ↦ ?_)
        (measure_Icc_lt_top (a := c * (x - 1)) (b := c * (x + 1)))
      simp only [mem_preimage, mem_Ioo, mem_Icc] at hy ⊢
      have h1 := (mul_lt_mul_iff_of_pos_left hc).mpr hy.1
      have h2 := (mul_lt_mul_iff_of_pos_left hc).mpr hy.2
      rw [mul_inv_cancel_left₀ hc.ne'] at h1 h2
      exact ⟨le_of_lt h1, le_of_lt h2⟩⟩⟩
  have hmap : Measure.map (fun x : ℝ ↦ c⁻¹ * x) volume = ENNReal.ofReal c • volume := by
    refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
    have hpre_ioc : (fun x : ℝ ↦ c⁻¹ * x) ⁻¹' Ioc a b = Ioc (c * a) (c * b) := by
      ext x
      simp only [mem_preimage, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' := (mul_lt_mul_iff_of_pos_left hc).mpr h1
        have h2' := (mul_le_mul_iff_of_pos_left hc).mpr h2
        rw [mul_inv_cancel_left₀ hc.ne'] at h1' h2'
        exact ⟨h1', h2'⟩
      · rintro ⟨h1, h2⟩
        have h1' := (mul_lt_mul_iff_of_pos_left (inv_pos.mpr hc)).mpr h1
        have h2' := (mul_le_mul_iff_of_pos_left (inv_pos.mpr hc)).mpr h2
        rw [inv_mul_cancel_left₀ hc.ne'] at h1' h2'
        exact ⟨h1', h2'⟩
    rw [Measure.map_apply (measurable_const_mul c⁻¹) measurableSet_Ioc, hpre_ioc,
      Real.volume_Ioc, smul_apply, smul_eq_mul, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (le_of_lt hc), mul_sub]
  have hset : c • S = (fun x : ℝ ↦ c⁻¹ * x) ⁻¹' S := by
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem₀ hc.ne', smul_eq_mul, mem_preimage]
  rw [hset, ← Measure.map_apply (measurable_const_mul c⁻¹) hS, hmap, smul_apply, smul_eq_mul]

private lemma volume_affine_image_eq_zero {c : ℝ} (hc : 0 < c) (d : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hvol : volume S = 0) :
    volume ((fun x : ℝ ↦ c * x + d) '' S) = 0 := by
  have heq : (fun x : ℝ ↦ c * x + d) '' S = (fun y : ℝ ↦ y + d) '' (c • S) := by
    ext y
    simp only [mem_image, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c * x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [heq, volume_image_add_right (hS.const_smul₀ c) d, volume_smul_real_of_pos hc hS, hvol,
    mul_zero]

/-! ### Lemma 3.1: Existence of Fractals in `ℝ` with Given Hausdorff Dimension and Measure -/

/-- Contraction ratio $\beta_0(r, s_0) = \exp(-\log(s_0 + 1) / r)$ solving
$f_{s_0}(\beta_0) = \log(s_0 + 1) / (-\log \beta_0) = r$ in `Lemma 3.1(i)`. -/
noncomputable def geometricRatioOfDimH (r : ℝ) (s₀ : ℕ) : ℝ :=
  Real.exp (-Real.log (s₀ + 1 : ℝ) / r)

lemma geometricRatioOfDimH_def (r : ℝ) (s₀ : ℕ) :
    geometricRatioOfDimH r s₀ = Real.exp (-Real.log (s₀ + 1 : ℝ) / r) := by
  unfold geometricRatioOfDimH
  rfl

theorem geometricRatioOfDimH_pos (r : ℝ) (s₀ : ℕ) :
    0 < geometricRatioOfDimH r s₀ := by
  rw [geometricRatioOfDimH_def]
  exact Real.exp_pos _

theorem geometricRatioOfDimH_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    geometricRatioOfDimH r s₀ < 1 / (s₀ + 1 : ℝ) := by
  have hs1 : (1 : ℝ) < s₀ + 1 := by
    have : (1 : ℝ) ≤ s₀ := Nat.one_le_cast.mpr hs₀
    linarith
  have hlog_pos : 0 < Real.log (s₀ + 1 : ℝ) := Real.log_pos hs1
  have hlt : -Real.log (s₀ + 1 : ℝ) / r < -Real.log (s₀ + 1 : ℝ) := by
    rw [div_lt_iff₀ hr0]
    nlinarith
  calc geometricRatioOfDimH r s₀ = Real.exp (-Real.log (s₀ + 1 : ℝ) / r) :=
        geometricRatioOfDimH_def r s₀
    _ < Real.exp (-Real.log (s₀ + 1 : ℝ)) := Real.exp_lt_exp.mpr hlt
    _ = 1 / (s₀ + 1 : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

theorem dimH_geometricRatioOfDimH {r : ℝ} (hr0 : 0 < r) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Real.log (s₀ + 1 : ℝ) / (-Real.log (geometricRatioOfDimH r s₀)) = r := by
  have hs1 : (1 : ℝ) < s₀ + 1 := by
    have : (1 : ℝ) ≤ s₀ := Nat.one_le_cast.mpr hs₀
    linarith
  have hlog_ne : Real.log (s₀ + 1 : ℝ) ≠ 0 := (Real.log_pos hs1).ne'
  rw [geometricRatioOfDimH_def, Real.log_exp, neg_div, neg_neg]
  field_simp [hlog_ne]

/-- Intermediate-value existence statement from `Lemma 3.1(i)`: for $0 < r < 1$ and $s_0 \ge 1$,
there exists $\beta_0 \in (0, 1/(s_0 + 1))$ with $\log(s_0 + 1)/(-\log \beta_0) = r$. -/
theorem exists_geometricRatio_of_dimH {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ < 1 / (s₀ + 1 : ℝ) ∧
      Real.log (s₀ + 1 : ℝ) / (-Real.log β₀) = r :=
  ⟨geometricRatioOfDimH r s₀, geometricRatioOfDimH_pos r s₀,
    geometricRatioOfDimH_lt hr0 hr1 hs₀, dimH_geometricRatioOfDimH hr0 hs₀⟩

/-- Equation `(11)` (`Lemma 3.1(i)`): thin Uniform Cantor fractal
$F_{r,0,s_0} = C_{\{\beta_n(s_0,\beta_0,0)\}}(s_0, 0)$ of Hausdorff dimension $r \in (0, 1)$
and Lebesgue measure $0$. -/
noncomputable def oneDimFractalZeroMeasure (r : ℝ) (s₀ : ℕ) : Set ℝ :=
  uniformCantorSet (geometricRemovingSeq s₀ (geometricRatioOfDimH r s₀) 0) s₀

lemma oneDimFractalZeroMeasure_def (r : ℝ) (s₀ : ℕ) :
    oneDimFractalZeroMeasure r s₀ =
      uniformCantorSet (geometricRemovingSeq s₀ (geometricRatioOfDimH r s₀) 0) s₀ := by
  unfold oneDimFractalZeroMeasure
  rfl

theorem oneDimFractalZeroMeasure_subset_unit {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    oneDimFractalZeroMeasure r s₀ ⊆ Icc 0 1 := by
  rw [oneDimFractalZeroMeasure_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (geometricRatioOfDimH_pos r s₀) (geometricRatioOfDimH_lt hr0 hr1 hs₀) le_rfl zero_lt_one
  intro x hx
  rcases mem_uniformCantorStage_iff.mp (mem_uniformCantorSet_iff.mp hx 0) with ⟨w, hw⟩
  exact cantorInterval_subset_unit hrem hs₀ 0 w hw

theorem isClosed_oneDimFractalZeroMeasure (r : ℝ) (s₀ : ℕ) :
    IsClosed (oneDimFractalZeroMeasure r s₀) := by
  rw [oneDimFractalZeroMeasure_def]
  exact isClosed_uniformCantorSet _ s₀

theorem zero_mem_oneDimFractalZeroMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    (0 : ℝ) ∈ oneDimFractalZeroMeasure r s₀ := by
  rw [oneDimFractalZeroMeasure_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (geometricRatioOfDimH_pos r s₀) (geometricRatioOfDimH_lt hr0 hr1 hs₀) le_rfl zero_lt_one
  exact zero_mem_uniformCantorSet hrem hs₀

theorem one_mem_oneDimFractalZeroMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    (1 : ℝ) ∈ oneDimFractalZeroMeasure r s₀ := by
  rw [oneDimFractalZeroMeasure_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (geometricRatioOfDimH_pos r s₀) (geometricRatioOfDimH_lt hr0 hr1 hs₀) le_rfl zero_lt_one
  exact one_mem_uniformCantorSet hrem hs₀

theorem exists_mem_oneDimFractalZeroMeasure_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∃ x ∈ oneDimFractalZeroMeasure r s₀, x ∈ Ioo (0 : ℝ) 1 := by
  rw [oneDimFractalZeroMeasure_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (geometricRatioOfDimH_pos r s₀) (geometricRatioOfDimH_lt hr0 hr1 hs₀) le_rfl zero_lt_one
  exact exists_mem_uniformCantorSet_Ioo hrem hs₀

theorem volume_oneDimFractalZeroMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    volume (oneDimFractalZeroMeasure r s₀) = 0 := by
  have hrem := isRemovingSeq_geometricRemovingSeq
    (geometricRatioOfDimH_pos r s₀) (geometricRatioOfDimH_lt hr0 hr1 hs₀) le_rfl zero_lt_one
  rw [oneDimFractalZeroMeasure_def, volume_uniformCantorSet hrem hs₀, ENNReal.ofReal_zero]

theorem smallInductiveDimension_oneDimFractalZeroMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    smallInductiveDimension (oneDimFractalZeroMeasure r s₀) = 0 := by
  rw [oneDimFractalZeroMeasure_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (geometricRatioOfDimH_pos r s₀) (geometricRatioOfDimH_lt hr0 hr1 hs₀) le_rfl zero_lt_one
  exact smallInductiveDimension_uniformCantorSet hrem hs₀

theorem dimH_oneDimFractalZeroMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    dimH (oneDimFractalZeroMeasure r s₀) = ENNReal.ofReal r := by
  rw [oneDimFractalZeroMeasure_def,
    dimH_geometricUniformCantorSet_zero hs₀
      (geometricRatioOfDimH_pos r s₀) (geometricRatioOfDimH_lt hr0 hr1 hs₀),
    dimH_geometricRatioOfDimH hr0 hs₀]

theorem isFractal_oneDimFractalZeroMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    IsFractal (oneDimFractalZeroMeasure r s₀) := by
  refine isFractal_of_smallInductiveDimension_eq_zero
    ⟨0, zero_mem_oneDimFractalZeroMeasure hr0 hr1 hs₀⟩
    (smallInductiveDimension_oneDimFractalZeroMeasure hr0 hr1 hs₀) ?_
  rw [dimH_oneDimFractalZeroMeasure hr0 hr1 hs₀]
  exact ENNReal.ofReal_pos.mpr hr0

/-- Equation `(12)` (`Lemma 3.1(ii)`): countable union
$F_{1,0,s_0}^* = \bigcup_{n \in \mathbb{N}} F_{(n+1)/(n+2), 0, s_0}$ of thin fractals with
Hausdorff dimension $1$, small inductive dimension $0$, and Lebesgue measure $0$. -/
noncomputable def oneDimFractalFullDimZeroMeasure (s₀ : ℕ) : Set ℝ :=
  ⋃ n : ℕ, oneDimFractalZeroMeasure ((n + 1 : ℝ) / (n + 2 : ℝ)) s₀

lemma oneDimFractalFullDimZeroMeasure_def (s₀ : ℕ) :
    oneDimFractalFullDimZeroMeasure s₀ =
      ⋃ n : ℕ, oneDimFractalZeroMeasure ((n + 1 : ℝ) / (n + 2 : ℝ)) s₀ := by
  unfold oneDimFractalFullDimZeroMeasure
  rfl

private lemma seq_ratio_pos (n : ℕ) : 0 < (n + 1 : ℝ) / (n + 2 : ℝ) := by positivity

private lemma seq_ratio_lt_one (n : ℕ) : (n + 1 : ℝ) / (n + 2 : ℝ) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith

theorem oneDimFractalFullDimZeroMeasure_subset_unit {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    oneDimFractalFullDimZeroMeasure s₀ ⊆ Icc 0 1 := by
  rw [oneDimFractalFullDimZeroMeasure_def]
  refine iUnion_subset fun n ↦ ?_
  exact oneDimFractalZeroMeasure_subset_unit (seq_ratio_pos n) (seq_ratio_lt_one n) hs₀

theorem volume_oneDimFractalFullDimZeroMeasure {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    volume (oneDimFractalFullDimZeroMeasure s₀) = 0 := by
  rw [oneDimFractalFullDimZeroMeasure_def]
  exact measure_iUnion_null fun n ↦
    volume_oneDimFractalZeroMeasure (seq_ratio_pos n) (seq_ratio_lt_one n) hs₀

theorem smallInductiveDimension_oneDimFractalFullDimZeroMeasure {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    smallInductiveDimension (oneDimFractalFullDimZeroMeasure s₀) = 0 := by
  rw [oneDimFractalFullDimZeroMeasure_def]
  refine smallInductiveDimension_eq_zero_of_le_zero_of_nonempty ?_ ?_
  · refine ⟨0, mem_iUnion.mpr ⟨0, ?_⟩⟩
    exact zero_mem_oneDimFractalZeroMeasure (seq_ratio_pos 0) (seq_ratio_lt_one 0) hs₀
  · exact smallInductiveDimension_iUnion_le_zero_of_isClosed
      (fun n ↦ isClosed_oneDimFractalZeroMeasure _ s₀)
      (fun n ↦ (smallInductiveDimension_oneDimFractalZeroMeasure
        (seq_ratio_pos n) (seq_ratio_lt_one n) hs₀).le)

theorem dimH_oneDimFractalFullDimZeroMeasure {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    dimH (oneDimFractalFullDimZeroMeasure s₀) = 1 := by
  rw [oneDimFractalFullDimZeroMeasure_def, dimH_iUnion_countable]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    rw [dimH_oneDimFractalZeroMeasure (seq_ratio_pos n) (seq_ratio_lt_one n) hs₀]
    exact ENNReal.ofReal_le_one.mpr (le_of_lt (seq_ratio_lt_one n))
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε : ℝ))
    have hN_pos : (0 : ℝ) < N + 2 := by positivity
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    have hbound : 1 ≤ (N + 1 : ℝ) / (N + 2 : ℝ) + (ε : ℝ) := by
      have hmul : 1 < (N : ℝ) * (ε : ℝ) := (div_lt_iff₀ hε_pos).mp hN
      have hsub : 1 - (N + 1 : ℝ) / (N + 2 : ℝ) = 1 / (N + 2 : ℝ) := by
        field_simp [hN_pos.ne']
        ring
      have h1 : 1 / (N + 2 : ℝ) ≤ (ε : ℝ) := by
        rw [div_le_iff₀ hN_pos]
        nlinarith
      linarith
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((N + 1 : ℝ) / (N + 2 : ℝ) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal ((N + 1 : ℝ) / (N + 2 : ℝ)) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (le_of_lt (seq_ratio_pos N)) (NNReal.coe_nonneg ε),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ n : ℕ, dimH (oneDimFractalZeroMeasure ((n + 1 : ℝ) / (n + 2 : ℝ)) s₀)) +
            (ε : ℝ≥0∞) := by
          gcongr
          rw [← dimH_oneDimFractalZeroMeasure (seq_ratio_pos N) (seq_ratio_lt_one N) hs₀]
          exact le_iSup
            (fun n : ℕ ↦ dimH (oneDimFractalZeroMeasure ((n + 1 : ℝ) / (n + 2 : ℝ)) s₀)) N

theorem isFractal_oneDimFractalFullDimZeroMeasure {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    IsFractal (oneDimFractalFullDimZeroMeasure s₀) := by
  refine isFractal_of_smallInductiveDimension_eq_zero
    ⟨0, by
      rw [oneDimFractalFullDimZeroMeasure_def]
      exact mem_iUnion.mpr ⟨0, zero_mem_oneDimFractalZeroMeasure
        (seq_ratio_pos 0) (seq_ratio_lt_one 0) hs₀⟩⟩
    (smallInductiveDimension_oneDimFractalFullDimZeroMeasure hs₀) ?_
  rw [dimH_oneDimFractalFullDimZeroMeasure hs₀]
  exact zero_lt_one

/-- `Lemma 3.1(iii)`: fat Uniform Cantor fractal
$F_{1, l/(\lfloor l \rfloor + 1), s_0} = (\lfloor l \rfloor + 1) \cdot
C_{\{\beta_n(s_0, \beta_0, l/(\lfloor l \rfloor + 1))\}}(s_0, l/(\lfloor l \rfloor + 1))$
with Hausdorff dimension $1$, small inductive dimension $0$, and Lebesgue measure $l > 0$. -/
noncomputable def oneDimFractalPosMeasure (l : ℝ) (s₀ : ℕ) : Set ℝ :=
  linearTransformCantorSet (geometricRemovingSeq s₀ (1 / (2 * (s₀ + 1 : ℝ)))
    (l / (Nat.floor l + 1 : ℝ))) s₀ (Nat.floor l + 1 : ℝ) 0

lemma oneDimFractalPosMeasure_def (l : ℝ) (s₀ : ℕ) :
    oneDimFractalPosMeasure l s₀ =
      linearTransformCantorSet (geometricRemovingSeq s₀ (1 / (2 * (s₀ + 1 : ℝ)))
        (l / (Nat.floor l + 1 : ℝ))) s₀ (Nat.floor l + 1 : ℝ) 0 := by
  unfold oneDimFractalPosMeasure
  rfl

private lemma base_ratio_pos (s₀ : ℕ) : 0 < 1 / (2 * (s₀ + 1 : ℝ)) := by positivity

private lemma base_ratio_lt (s₀ : ℕ) : 1 / (2 * (s₀ + 1 : ℝ)) < 1 / (s₀ + 1 : ℝ) := by
  apply div_lt_div_of_pos_left zero_lt_one (by positivity)
  linarith

private lemma normalized_measure_pos {l : ℝ} (hl0 : 0 < l) :
    0 < l / (Nat.floor l + 1 : ℝ) :=
  div_pos hl0 (by positivity)

private lemma normalized_measure_lt_one (l : ℝ) :
    l / (Nat.floor l + 1 : ℝ) < 1 := by
  rw [div_lt_one (by positivity)]
  exact Nat.lt_floor_add_one l

theorem oneDimFractalPosMeasure_subset_Icc {l : ℝ} (hl0 : 0 < l) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    oneDimFractalPosMeasure l s₀ ⊆ Icc 0 (Nat.floor l + 1 : ℝ) := by
  rw [oneDimFractalPosMeasure_def, linearTransformCantorSet_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (base_ratio_pos s₀) (base_ratio_lt s₀)
    (le_of_lt (normalized_measure_pos hl0)) (normalized_measure_lt_one l)
  rintro _ ⟨x, hx, rfl⟩
  rcases mem_uniformCantorStage_iff.mp (mem_uniformCantorSet_iff.mp hx 0) with ⟨w, hw⟩
  have hx01 := cantorInterval_subset_unit hrem hs₀ 0 w hw
  have hk_pos : (0 : ℝ) < Nat.floor l + 1 := by positivity
  refine ⟨by nlinarith [hx01.1], by nlinarith [hx01.2]⟩

theorem isClosed_oneDimFractalPosMeasure (l : ℝ) (s₀ : ℕ) :
    IsClosed (oneDimFractalPosMeasure l s₀) := by
  have hk_ne : (Nat.floor l + 1 : ℝ) ≠ 0 := by positivity
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (Nat.floor l + 1 : ℝ) hk_ne
  have heq : oneDimFractalPosMeasure l s₀ =
      e '' uniformCantorSet (geometricRemovingSeq s₀ (1 / (2 * (s₀ + 1 : ℝ)))
        (l / (Nat.floor l + 1 : ℝ))) s₀ := by
    ext y
    simp [oneDimFractalPosMeasure_def, linearTransformCantorSet_def, e]
  rw [heq]
  exact e.isClosed_image.mpr (isClosed_uniformCantorSet _ s₀)

theorem zero_mem_oneDimFractalPosMeasure {l : ℝ} (hl0 : 0 < l) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    (0 : ℝ) ∈ oneDimFractalPosMeasure l s₀ := by
  rw [oneDimFractalPosMeasure_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (base_ratio_pos s₀) (base_ratio_lt s₀)
    (le_of_lt (normalized_measure_pos hl0)) (normalized_measure_lt_one l)
  exact mem_linearTransformCantorSet_iff.mpr ⟨0, zero_mem_uniformCantorSet hrem hs₀, by ring⟩

theorem floor_add_one_mem_oneDimFractalPosMeasure {l : ℝ} (hl0 : 0 < l)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    (Nat.floor l + 1 : ℝ) ∈ oneDimFractalPosMeasure l s₀ := by
  rw [oneDimFractalPosMeasure_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (base_ratio_pos s₀) (base_ratio_lt s₀)
    (le_of_lt (normalized_measure_pos hl0)) (normalized_measure_lt_one l)
  exact mem_linearTransformCantorSet_iff.mpr ⟨1, one_mem_uniformCantorSet hrem hs₀, by ring⟩

theorem exists_mem_oneDimFractalPosMeasure_Ioo {l : ℝ} (hl0 : 0 < l)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∃ x ∈ oneDimFractalPosMeasure l s₀, x ∈ Ioo (0 : ℝ) (Nat.floor l + 1 : ℝ) := by
  rw [oneDimFractalPosMeasure_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (base_ratio_pos s₀) (base_ratio_lt s₀)
    (le_of_lt (normalized_measure_pos hl0)) (normalized_measure_lt_one l)
  obtain ⟨y, hy_mem, hy0, hy1⟩ := exists_mem_uniformCantorSet_Ioo hrem hs₀
  have hk_pos : (0 : ℝ) < Nat.floor l + 1 := by positivity
  refine ⟨(Nat.floor l + 1 : ℝ) * y + 0,
    mem_linearTransformCantorSet_iff.mpr ⟨y, hy_mem, rfl⟩, ?_⟩
  simp only [add_zero]
  exact ⟨mul_pos hk_pos hy0, by nlinarith⟩

theorem volume_oneDimFractalPosMeasure {l : ℝ} (hl0 : 0 < l) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    volume (oneDimFractalPosMeasure l s₀) = ENNReal.ofReal l := by
  have hrem := isRemovingSeq_geometricRemovingSeq
    (base_ratio_pos s₀) (base_ratio_lt s₀)
    (le_of_lt (normalized_measure_pos hl0)) (normalized_measure_lt_one l)
  have hk_pos : (0 : ℝ) < Nat.floor l + 1 := by positivity
  rw [oneDimFractalPosMeasure_def, volume_linearTransformCantorSet hrem hs₀ hk_pos 0,
    mul_div_cancel₀ l hk_pos.ne']

theorem smallInductiveDimension_oneDimFractalPosMeasure {l : ℝ} (hl0 : 0 < l)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    smallInductiveDimension (oneDimFractalPosMeasure l s₀) = 0 := by
  rw [oneDimFractalPosMeasure_def]
  have hrem := isRemovingSeq_geometricRemovingSeq
    (base_ratio_pos s₀) (base_ratio_lt s₀)
    (le_of_lt (normalized_measure_pos hl0)) (normalized_measure_lt_one l)
  have hk_ne : (Nat.floor l + 1 : ℝ) ≠ 0 := by positivity
  exact smallInductiveDimension_linearTransformCantorSet hrem hs₀ hk_ne 0

theorem dimH_oneDimFractalPosMeasure {l : ℝ} (hl0 : 0 < l) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    dimH (oneDimFractalPosMeasure l s₀) = 1 := by
  have hk_ne : (Nat.floor l + 1 : ℝ) ≠ 0 := by positivity
  rw [oneDimFractalPosMeasure_def, linearTransformCantorSet_def,
    dimH_affine_image_real hk_ne 0,
    dimH_geometricUniformCantorSet_pos hs₀ (base_ratio_pos s₀) (base_ratio_lt s₀)
      (normalized_measure_pos hl0) (normalized_measure_lt_one l)]

theorem isFractal_oneDimFractalPosMeasure {l : ℝ} (hl0 : 0 < l) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    IsFractal (oneDimFractalPosMeasure l s₀) := by
  refine isFractal_of_smallInductiveDimension_eq_zero
    ⟨0, zero_mem_oneDimFractalPosMeasure hl0 hs₀⟩
    (smallInductiveDimension_oneDimFractalPosMeasure hl0 hs₀) ?_
  rw [dimH_oneDimFractalPosMeasure hl0 hs₀]
  exact zero_lt_one

/-- `Lemma 3.1` (`main.tex:206-229`): for any real $0 < r \le 1$ and $l \ge 0$, there exists a
fractal $F \subseteq \mathbb{R}$ with Hausdorff dimension $1_{\{0\}}(l) \cdot r + 1_{(0,\infty)}(l)$
and Lebesgue measure $l$. -/
theorem exists_fractal_real {r l : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 ≤ l) :
    ∃ F : Set ℝ,
      IsFractal F ∧
      dimH F = (if l = 0 then ENNReal.ofReal r else 1) ∧
      volume F = ENNReal.ofReal l := by
  rcases eq_or_lt_of_le hl0 with rfl | hl_pos
  · rcases eq_or_lt_of_le hr1 with rfl | hr_lt
    · refine ⟨oneDimFractalFullDimZeroMeasure 1,
        isFractal_oneDimFractalFullDimZeroMeasure le_rfl, ?_, ?_⟩
      · simp [dimH_oneDimFractalFullDimZeroMeasure le_rfl]
      · simp [volume_oneDimFractalFullDimZeroMeasure le_rfl]
    · refine ⟨oneDimFractalZeroMeasure r 1,
        isFractal_oneDimFractalZeroMeasure hr0 hr_lt le_rfl, ?_, ?_⟩
      · simp [dimH_oneDimFractalZeroMeasure hr0 hr_lt le_rfl]
      · simp [volume_oneDimFractalZeroMeasure hr0 hr_lt le_rfl]
  · refine ⟨oneDimFractalPosMeasure l 1,
      isFractal_oneDimFractalPosMeasure hl_pos le_rfl, ?_, ?_⟩
    · simp [hl_pos.ne', dimH_oneDimFractalPosMeasure hl_pos le_rfl]
    · exact volume_oneDimFractalPosMeasure hl_pos le_rfl

/-! ### Lemma 3.2: Continuum Families of Distinct Fractals in `ℝ` -/

/-- The family `{I : Set ℕ | 0 ∈ I ∧ I.Infinite}` of infinite subsets of `ℕ` containing `0`
has cardinality `𝔠` (`Cardinal.continuum`). -/
theorem mk_infinite_zero_mem_set_nat :
    #({I : Set ℕ | 0 ∈ I ∧ I.Infinite}) = 𝔠 := by
  apply le_antisymm
  · calc #({I : Set ℕ | 0 ∈ I ∧ I.Infinite}) ≤ #(Set ℕ) :=
          Cardinal.mk_subtype_le _
      _ = 𝔠 := Cardinal.mk_set_nat
  · let φ : Set ℕ → {I : Set ℕ | 0 ∈ I ∧ I.Infinite} := fun S ↦
      ⟨range (fun n : ℕ ↦ 2 * n) ∪ (fun n : ℕ ↦ 2 * n + 1) '' S,
        ⟨Or.inl ⟨0, rfl⟩,
          (Set.infinite_range_of_injective fun a b h ↦ by omega).mono subset_union_left⟩⟩
    have hφ_inj : Injective φ := by
      intro S₁ S₂ h
      ext n
      have hmem : 2 * n + 1 ∈ (φ S₁).1 ↔ 2 * n + 1 ∈ (φ S₂).1 := by rw [h]
      simp only [φ, mem_union, mem_range, mem_image] at hmem
      constructor
      · intro hn
        rcases hmem.mp (Or.inr ⟨n, hn, rfl⟩) with ⟨k, hk⟩ | ⟨k, hk, heq⟩
        · omega
        · have : k = n := by omega
          rwa [← this]
      · intro hn
        rcases hmem.mpr (Or.inr ⟨n, hn, rfl⟩) with ⟨k, hk⟩ | ⟨k, hk, heq⟩
        · omega
        · have : k = n := by omega
          rwa [← this]
    rw [← Cardinal.mk_set_nat]
    exact Cardinal.mk_le_of_injective hφ_inj

private noncomputable def dyadicPiece (m : ℕ) (S : Set ℝ) : Set ℝ :=
  (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m + 1) * x + (1 / 2 : ℝ) ^ (m + 1)) '' S

private lemma dyadicPiece_subset_Icc (m : ℕ) {S : Set ℝ} (hS : S ⊆ Icc 0 1) :
    dyadicPiece m S ⊆ Icc ((1 / 2 : ℝ) ^ (m + 1)) ((1 / 2 : ℝ) ^ m) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx01 := hS hx
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  have hpow_eq : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
    rw [pow_succ']
    ring
  refine ⟨by nlinarith [hx01.1], ?_⟩
  nlinarith [hx01.2]

private lemma mem_dyadicPiece_Ioo_not_mem_other {m m' : ℕ} (hne : m' ≠ m)
    {S' : Set ℝ} (hS' : S' ⊆ Icc 0 1) {x : ℝ}
    (hx0 : (1 / 2 : ℝ) ^ (m + 1) < x) (hx1 : x < (1 / 2 : ℝ) ^ m) :
    x ∉ dyadicPiece m' S' := by
  intro hx'
  have hsub := dyadicPiece_subset_Icc m' hS' hx'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : m' + 1 ≤ m := hlt
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (m' + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hle
    linarith [hsub.1]
  · have hle : m + 1 ≤ m' := hgt
    have hpow : (1 / 2 : ℝ) ^ m' ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hle
    linarith [hsub.2]

/-- Equation `(13)` (`Lemma 3.2(i)`): continuum-indexed family
$F_{r,0}^I = \bigcup_{m \in I} (\frac{1}{2^{m+1}} F_{r,0,m+1} + \frac{1}{2^{m+1}})$
of distinct fractals in `[0, 1]` with Hausdorff dimension $r \in (0, 1)$
and Lebesgue measure $0$. -/
noncomputable def oneDimFractalZeroMeasureFamily (r : ℝ) (I : Set ℕ) : Set ℝ :=
  ⋃ m ∈ I, dyadicPiece m (oneDimFractalZeroMeasure r (m + 1))

lemma oneDimFractalZeroMeasureFamily_def (r : ℝ) (I : Set ℕ) :
    oneDimFractalZeroMeasureFamily r I =
      ⋃ m ∈ I, (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m + 1) * x + (1 / 2 : ℝ) ^ (m + 1)) ''
        oneDimFractalZeroMeasure r (m + 1) := by
  unfold oneDimFractalZeroMeasureFamily dyadicPiece
  rfl

private lemma oneDimFractalZeroMeasureFamily_nonempty {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {I : Set ℕ} (hI : I.Nonempty) :
    (oneDimFractalZeroMeasureFamily r I).Nonempty := by
  obtain ⟨m, hm⟩ := hI
  refine ⟨(1 / 2 : ℝ) ^ (m + 1) * 0 + (1 / 2 : ℝ) ^ (m + 1), ?_⟩
  rw [oneDimFractalZeroMeasureFamily_def]
  exact mem_iUnion₂.mpr ⟨m, hm,
    ⟨0, zero_mem_oneDimFractalZeroMeasure hr0 hr1 (by omega : 1 ≤ m + 1), rfl⟩⟩

private lemma measurableSet_oneDimFractalZeroMeasureFamily (r : ℝ) (I : Set ℕ) :
    MeasurableSet (oneDimFractalZeroMeasureFamily r I) := by
  rw [oneDimFractalZeroMeasureFamily_def, biUnion_eq_iUnion]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hc_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (m.1 + 1)) hc_ne).trans
    (Homeomorph.addRight ((1 / 2 : ℝ) ^ (m.1 + 1)))
  have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m.1 + 1) * x + (1 / 2 : ℝ) ^ (m.1 + 1)) ''
      oneDimFractalZeroMeasure r (m.1 + 1) = e '' oneDimFractalZeroMeasure r (m.1 + 1) := by
    ext y; simp [e]
  rw [heq]
  exact (e.isClosed_image.mpr (isClosed_oneDimFractalZeroMeasure r (m.1 + 1))).measurableSet

theorem oneDimFractalZeroMeasureFamily_subset_unit {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (I : Set ℕ) :
    oneDimFractalZeroMeasureFamily r I ⊆ Icc 0 1 := by
  unfold oneDimFractalZeroMeasureFamily
  refine iUnion₂_subset fun m _ ↦ ?_
  have hsub := dyadicPiece_subset_Icc m
    (oneDimFractalZeroMeasure_subset_unit hr0 hr1 (by omega : 1 ≤ m + 1))
  intro x hx
  have hx' := hsub hx
  exact ⟨le_trans (by positivity) hx'.1,
    le_trans hx'.2 (pow_le_one₀ (by positivity) (by norm_num))⟩

theorem volume_oneDimFractalZeroMeasureFamily {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (I : Set ℕ) :
    volume (oneDimFractalZeroMeasureFamily r I) = 0 := by
  rw [oneDimFractalZeroMeasureFamily_def, biUnion_eq_iUnion]
  refine measure_iUnion_null fun m ↦ ?_
  have hrem := isRemovingSeq_geometricRemovingSeq
    (geometricRatioOfDimH_pos r (m.1 + 1))
    (geometricRatioOfDimH_lt hr0 hr1 (by omega : 1 ≤ m.1 + 1)) le_rfl zero_lt_one
  have hvol0 := volume_linearTransformCantorSet hrem (by omega : 1 ≤ m.1 + 1)
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m.1 + 1)) ((1 / 2 : ℝ) ^ (m.1 + 1))
  rw [linearTransformCantorSet_def, ← oneDimFractalZeroMeasure_def, mul_zero,
    ENNReal.ofReal_zero] at hvol0
  exact hvol0

theorem smallInductiveDimension_oneDimFractalZeroMeasureFamily {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {I : Set ℕ} (hI : I.Nonempty) :
    smallInductiveDimension (oneDimFractalZeroMeasureFamily r I) = 0 := by
  refine smallInductiveDimension_eq_zero_of_le_zero_of_nonempty
    (oneDimFractalZeroMeasureFamily_nonempty hr0 hr1 hI) ?_
  rw [oneDimFractalZeroMeasureFamily_def, biUnion_eq_iUnion]
  refine smallInductiveDimension_iUnion_le_zero_of_isClosed (fun m ↦ ?_) (fun m ↦ ?_)
  · have hc_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (m.1 + 1)) hc_ne).trans
      (Homeomorph.addRight ((1 / 2 : ℝ) ^ (m.1 + 1)))
    have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m.1 + 1) * x + (1 / 2 : ℝ) ^ (m.1 + 1)) ''
        oneDimFractalZeroMeasure r (m.1 + 1) = e '' oneDimFractalZeroMeasure r (m.1 + 1) := by
      ext y; simp [e]
    rw [heq]
    exact e.isClosed_image.mpr (isClosed_oneDimFractalZeroMeasure r (m.1 + 1))
  · have hc_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
    rw [smallInductiveDimension_affine_image_real hc_ne _]
    exact (smallInductiveDimension_oneDimFractalZeroMeasure hr0 hr1 (by omega : 1 ≤ m.1 + 1)).le

theorem dimH_oneDimFractalZeroMeasureFamily {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {I : Set ℕ} (hI : I.Nonempty) :
    dimH (oneDimFractalZeroMeasureFamily r I) = ENNReal.ofReal r := by
  have : Nonempty I := hI.to_subtype
  rw [oneDimFractalZeroMeasureFamily_def, biUnion_eq_iUnion, dimH_iUnion_countable]
  have hpiece : ∀ m : I,
      dimH ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m.1 + 1) * x + (1 / 2 : ℝ) ^ (m.1 + 1)) ''
        oneDimFractalZeroMeasure r (m.1 + 1)) = ENNReal.ofReal r := by
    intro m
    have hc_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
    rw [dimH_affine_image_real hc_ne _,
      dimH_oneDimFractalZeroMeasure hr0 hr1 (by omega : 1 ≤ m.1 + 1)]
  simp_rw [hpiece]
  exact ciSup_const

theorem isFractal_oneDimFractalZeroMeasureFamily {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {I : Set ℕ} (hI : I.Nonempty) :
    IsFractal (oneDimFractalZeroMeasureFamily r I) := by
  refine isFractal_of_smallInductiveDimension_eq_zero
    (oneDimFractalZeroMeasureFamily_nonempty hr0 hr1 hI)
    (smallInductiveDimension_oneDimFractalZeroMeasureFamily hr0 hr1 hI) ?_
  rw [dimH_oneDimFractalZeroMeasureFamily hr0 hr1 hI]
  exact ENNReal.ofReal_pos.mpr hr0

theorem oneDimFractalZeroMeasureFamily_injective {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Injective (oneDimFractalZeroMeasureFamily r) := by
  intro I₁ I₂ h
  ext m
  obtain ⟨y, hy_mem, hy0, hy1⟩ :=
    exists_mem_oneDimFractalZeroMeasure_Ioo hr0 hr1 (by omega : 1 ≤ m + 1)
  set x : ℝ := (1 / 2 : ℝ) ^ (m + 1) * y + (1 / 2 : ℝ) ^ (m + 1)
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  have hpow_eq : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
    rw [pow_succ']; ring
  have hx0 : (1 / 2 : ℝ) ^ (m + 1) < x := by dsimp [x]; nlinarith
  have hx1 : x < (1 / 2 : ℝ) ^ m := by dsimp [x]; nlinarith
  have hx_iff : ∀ I : Set ℕ, x ∈ oneDimFractalZeroMeasureFamily r I ↔ m ∈ I := by
    intro I
    unfold oneDimFractalZeroMeasureFamily
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨m', hm', hx'⟩
      by_cases hne : m' = m
      · rwa [← hne]
      · exact False.elim (mem_dyadicPiece_Ioo_not_mem_other hne
          (oneDimFractalZeroMeasure_subset_unit hr0 hr1 (by omega : 1 ≤ m' + 1)) hx0 hx1 hx')
    · intro hm
      exact ⟨m, hm, ⟨y, hy_mem, rfl⟩⟩
  rw [← hx_iff I₁, ← hx_iff I₂, h]

/-- Equation `(14)` (`Lemma 3.2(ii)`): continuum-indexed family
${F^*}_{1,0}^I = \bigcup_{n \in \mathbb{N}}
(\frac{1}{2^{n+1}} F_{(n+1)/(n+2), 0}^I + \frac{1}{2^{n+1}})$
of distinct fractals in `[0, 1]` with Hausdorff dimension $1$ and Lebesgue measure $0$. -/
noncomputable def oneDimFractalFullDimZeroMeasureFamily (I : Set ℕ) : Set ℝ :=
  ⋃ n : ℕ, dyadicPiece n (oneDimFractalZeroMeasureFamily ((n + 1 : ℝ) / (n + 2 : ℝ)) I)

lemma oneDimFractalFullDimZeroMeasureFamily_def (I : Set ℕ) :
    oneDimFractalFullDimZeroMeasureFamily I =
      ⋃ n : ℕ, (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (n + 1) * x + (1 / 2 : ℝ) ^ (n + 1)) ''
        oneDimFractalZeroMeasureFamily ((n + 1 : ℝ) / (n + 2 : ℝ)) I := by
  unfold oneDimFractalFullDimZeroMeasureFamily dyadicPiece
  rfl

private lemma oneDimFractalFullDimZeroMeasureFamily_nonempty {I : Set ℕ} (hI : I.Nonempty) :
    (oneDimFractalFullDimZeroMeasureFamily I).Nonempty := by
  obtain ⟨y, hy⟩ :=
    oneDimFractalZeroMeasureFamily_nonempty (seq_ratio_pos 0) (seq_ratio_lt_one 0) hI
  rw [oneDimFractalFullDimZeroMeasureFamily_def]
  exact ⟨(1 / 2 : ℝ) ^ ((0 : ℕ) + 1) * y + (1 / 2 : ℝ) ^ ((0 : ℕ) + 1),
    mem_iUnion.mpr ⟨0, ⟨y, hy, rfl⟩⟩⟩

theorem oneDimFractalFullDimZeroMeasureFamily_subset_unit (I : Set ℕ) :
    oneDimFractalFullDimZeroMeasureFamily I ⊆ Icc 0 1 := by
  unfold oneDimFractalFullDimZeroMeasureFamily
  refine iUnion_subset fun n ↦ ?_
  have hsub := dyadicPiece_subset_Icc n
    (oneDimFractalZeroMeasureFamily_subset_unit (seq_ratio_pos n) (seq_ratio_lt_one n) I)
  intro x hx
  have hx' := hsub hx
  exact ⟨le_trans (by positivity) hx'.1,
    le_trans hx'.2 (pow_le_one₀ (by positivity) (by norm_num))⟩

theorem volume_oneDimFractalFullDimZeroMeasureFamily (I : Set ℕ) :
    volume (oneDimFractalFullDimZeroMeasureFamily I) = 0 := by
  rw [oneDimFractalFullDimZeroMeasureFamily_def]
  refine measure_iUnion_null fun n ↦ ?_
  exact volume_affine_image_eq_zero (by positivity) _
    (measurableSet_oneDimFractalZeroMeasureFamily _ I)
    (volume_oneDimFractalZeroMeasureFamily (seq_ratio_pos n) (seq_ratio_lt_one n) I)

theorem smallInductiveDimension_oneDimFractalFullDimZeroMeasureFamily {I : Set ℕ}
    (hI : I.Nonempty) :
    smallInductiveDimension (oneDimFractalFullDimZeroMeasureFamily I) = 0 := by
  refine smallInductiveDimension_eq_zero_of_le_zero_of_nonempty
    (oneDimFractalFullDimZeroMeasureFamily_nonempty hI) ?_
  have hunion : oneDimFractalFullDimZeroMeasureFamily I =
      ⋃ p : ℕ × I,
        (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (p.1 + 1) * x + (1 / 2 : ℝ) ^ (p.1 + 1)) ''
          ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ (p.2.1 + 1) * x + (1 / 2 : ℝ) ^ (p.2.1 + 1)) ''
            oneDimFractalZeroMeasure ((p.1 + 1 : ℝ) / (p.1 + 2 : ℝ)) (p.2.1 + 1)) := by
    ext x
    simp only [oneDimFractalFullDimZeroMeasureFamily_def, oneDimFractalZeroMeasureFamily_def,
      mem_iUnion, mem_image, exists_prop, Prod.exists]
    constructor
    · rintro ⟨n, y, ⟨m, hm, z, hz, rfl⟩, rfl⟩
      exact ⟨n, ⟨m, hm⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨n, ⟨m, hm⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨n, _, ⟨m, hm, z, hz, rfl⟩, rfl⟩
  rw [hunion]
  refine smallInductiveDimension_iUnion_le_zero_of_isClosed (fun p ↦ ?_) (fun p ↦ ?_)
  · have hc1 : ((1 / 2 : ℝ) ^ (p.1 + 1)) ≠ 0 := by positivity
    have hc2 : ((1 / 2 : ℝ) ^ (p.2.1 + 1)) ≠ 0 := by positivity
    let e1 : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (p.1 + 1)) hc1).trans
      (Homeomorph.addRight ((1 / 2 : ℝ) ^ (p.1 + 1)))
    let e2 : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (p.2.1 + 1)) hc2).trans
      (Homeomorph.addRight ((1 / 2 : ℝ) ^ (p.2.1 + 1)))
    have heq :
        (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (p.1 + 1) * x + (1 / 2 : ℝ) ^ (p.1 + 1)) ''
          ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ (p.2.1 + 1) * x + (1 / 2 : ℝ) ^ (p.2.1 + 1)) ''
            oneDimFractalZeroMeasure ((p.1 + 1 : ℝ) / (p.1 + 2 : ℝ)) (p.2.1 + 1)) =
        e1 '' (e2 '' oneDimFractalZeroMeasure ((p.1 + 1 : ℝ) / (p.1 + 2 : ℝ)) (p.2.1 + 1)) := by
      ext y; simp [e1, e2]
    rw [heq]
    exact e1.isClosed_image.mpr (e2.isClosed_image.mpr (isClosed_oneDimFractalZeroMeasure _ _))
  · have hc1 : ((1 / 2 : ℝ) ^ (p.1 + 1)) ≠ 0 := by positivity
    have hc2 : ((1 / 2 : ℝ) ^ (p.2.1 + 1)) ≠ 0 := by positivity
    rw [smallInductiveDimension_affine_image_real hc1 _,
      smallInductiveDimension_affine_image_real hc2 _]
    exact (smallInductiveDimension_oneDimFractalZeroMeasure
      (seq_ratio_pos p.1) (seq_ratio_lt_one p.1) (by omega : 1 ≤ p.2.1 + 1)).le

theorem dimH_oneDimFractalFullDimZeroMeasureFamily {I : Set ℕ} (hI : I.Nonempty) :
    dimH (oneDimFractalFullDimZeroMeasureFamily I) = 1 := by
  rw [oneDimFractalFullDimZeroMeasureFamily_def, dimH_iUnion_countable]
  have hpiece : ∀ n : ℕ,
      dimH ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ (n + 1) * x + (1 / 2 : ℝ) ^ (n + 1)) ''
        oneDimFractalZeroMeasureFamily ((n + 1 : ℝ) / (n + 2 : ℝ)) I) =
        ENNReal.ofReal ((n + 1 : ℝ) / (n + 2 : ℝ)) := by
    intro n
    have hc_ne : ((1 / 2 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
    rw [dimH_affine_image_real hc_ne _,
      dimH_oneDimFractalZeroMeasureFamily (seq_ratio_pos n) (seq_ratio_lt_one n) hI]
  simp_rw [hpiece]
  apply le_antisymm
  · refine iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr (le_of_lt (seq_ratio_lt_one n))
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε : ℝ))
    have hN_pos : (0 : ℝ) < N + 2 := by positivity
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    have hbound : 1 ≤ (N + 1 : ℝ) / (N + 2 : ℝ) + (ε : ℝ) := by
      have hmul : 1 < (N : ℝ) * (ε : ℝ) := (div_lt_iff₀ hε_pos).mp hN
      have hsub : 1 - (N + 1 : ℝ) / (N + 2 : ℝ) = 1 / (N + 2 : ℝ) := by
        field_simp [hN_pos.ne']; ring
      have h1 : 1 / (N + 2 : ℝ) ≤ (ε : ℝ) := by
        rw [div_le_iff₀ hN_pos]; nlinarith
      linarith
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((N + 1 : ℝ) / (N + 2 : ℝ) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal ((N + 1 : ℝ) / (N + 2 : ℝ)) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (le_of_lt (seq_ratio_pos N)) (NNReal.coe_nonneg ε),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ n : ℕ, ENNReal.ofReal ((n + 1 : ℝ) / (n + 2 : ℝ))) + (ε : ℝ≥0∞) := by
          gcongr
          exact le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((n + 1 : ℝ) / (n + 2 : ℝ))) N

theorem isFractal_oneDimFractalFullDimZeroMeasureFamily {I : Set ℕ} (hI : I.Nonempty) :
    IsFractal (oneDimFractalFullDimZeroMeasureFamily I) := by
  refine isFractal_of_smallInductiveDimension_eq_zero
    (oneDimFractalFullDimZeroMeasureFamily_nonempty hI)
    (smallInductiveDimension_oneDimFractalFullDimZeroMeasureFamily hI) ?_
  rw [dimH_oneDimFractalFullDimZeroMeasureFamily hI]
  exact zero_lt_one

theorem oneDimFractalFullDimZeroMeasureFamily_injective :
    Injective oneDimFractalFullDimZeroMeasureFamily := by
  intro I₁ I₂ h
  ext m
  obtain ⟨y, hy_mem, hy0, hy1⟩ :=
    exists_mem_oneDimFractalZeroMeasure_Ioo (seq_ratio_pos 0) (seq_ratio_lt_one 0)
      (by omega : 1 ≤ m + 1)
  set x : ℝ := (1 / 2 : ℝ) ^ (m + 1) * y + (1 / 2 : ℝ) ^ (m + 1)
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  have hpow_eq : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
    rw [pow_succ']; ring
  have hx0 : (1 / 2 : ℝ) ^ (m + 1) < x := by dsimp [x]; nlinarith
  have hx1 : x < (1 / 2 : ℝ) ^ m := by dsimp [x]; nlinarith
  have hx_pos : 0 < x := lt_trans hpow_pos hx0
  set w : ℝ := (1 / 2 : ℝ) * x + (1 / 2 : ℝ)
  have hw_gt : (1 / 2 : ℝ) < w := by dsimp [w]; linarith
  have hw_iff : ∀ I : Set ℕ, w ∈ oneDimFractalFullDimZeroMeasureFamily I ↔ m ∈ I := by
    intro I
    unfold oneDimFractalFullDimZeroMeasureFamily
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, z, hz, heq⟩
      by_cases hn0 : n = 0
      · subst hn0
        simp only [zero_add, pow_one] at heq
        have hzx : z = x := by dsimp [w] at heq; linarith
        rw [hzx] at hz
        unfold oneDimFractalZeroMeasureFamily at hz
        simp only [mem_iUnion, exists_prop] at hz
        rcases hz with ⟨m', hm', hx'⟩
        by_cases hne : m' = m
        · rwa [← hne]
        · exact False.elim (mem_dyadicPiece_Ioo_not_mem_other hne
            (oneDimFractalZeroMeasure_subset_unit (seq_ratio_pos 0) (seq_ratio_lt_one 0)
              (by omega : 1 ≤ m' + 1)) hx0 hx1 hx')
      · exfalso
        have hz01 := dyadicPiece_subset_Icc n
          (oneDimFractalZeroMeasureFamily_subset_unit (seq_ratio_pos n) (seq_ratio_lt_one n) I)
          ⟨z, hz, heq⟩
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hn1
        simp only [pow_one] at hpow
        linarith [hz01.2]
    · intro hm
      refine ⟨0, x, ?_, ?_⟩
      · unfold oneDimFractalZeroMeasureFamily
        exact mem_iUnion₂.mpr ⟨m, hm, ⟨y, hy_mem, rfl⟩⟩
      · simp [w]
  rw [← hw_iff I₁, ← hw_iff I₂, h]

private noncomputable def posDyadicPiece (l : ℝ) (m : ℕ) (S : Set ℝ) : Set ℝ :=
  (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m + 1) * x + (Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) '' S

/-- Unnormalized dyadic union
$\bigcup_{m \in I} (\frac{1}{2^{m+1}} F_{1, l/(\lfloor l \rfloor + 1), m+1}
+ \frac{\lfloor l \rfloor + 1}{2^{m+1}})$ in `Lemma 3.2(iii)` (`eq. 15`). -/
noncomputable def oneDimFractalPosMeasureUnnorm (l : ℝ) (I : Set ℕ) : Set ℝ :=
  ⋃ m ∈ I, posDyadicPiece l m (oneDimFractalPosMeasure l (m + 1))

/-- Equation `(15)` (`Lemma 3.2(iii)`): continuum-indexed family
${F^*}^I_{1,l} = \frac{l}{\lambda_1(U_I)} \cdot U_I$ of distinct fractals
with Hausdorff dimension $1$ and Lebesgue measure $l > 0$. -/
noncomputable def oneDimFractalPosMeasureFamily (l : ℝ) (I : Set ℕ) : Set ℝ :=
  (l / (volume (oneDimFractalPosMeasureUnnorm l I)).toReal) • oneDimFractalPosMeasureUnnorm l I

private lemma dyadic_pos_piece_subset_Icc {l : ℝ} (hl0 : 0 < l) (m : ℕ) :
    posDyadicPiece l m (oneDimFractalPosMeasure l (m + 1)) ⊆
      Icc ((Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ (m + 1))
        ((Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ m) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx0k := oneDimFractalPosMeasure_subset_Icc hl0 (by omega : 1 ≤ m + 1) hx
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  have hpow_eq : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
    rw [pow_succ']; ring
  refine ⟨by nlinarith [hx0k.1], ?_⟩
  have hmul : (1 / 2 : ℝ) ^ (m + 1) * x ≤ (1 / 2 : ℝ) ^ (m + 1) * (Nat.floor l + 1 : ℝ) :=
    mul_le_mul_of_nonneg_left hx0k.2 (le_of_lt hpow_pos)
  nlinarith

private lemma volume_dyadic_pos_piece {l : ℝ} (hl0 : 0 < l) (m : ℕ) :
    volume (posDyadicPiece l m (oneDimFractalPosMeasure l (m + 1))) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * l) := by
  have hmeas_base : MeasurableSet (oneDimFractalPosMeasure l (m + 1)) :=
    (isClosed_oneDimFractalPosMeasure l (m + 1)).measurableSet
  have hmeas_scaled : MeasurableSet (((1 / 2 : ℝ) ^ (m + 1)) • oneDimFractalPosMeasure l (m + 1)) :=
    hmeas_base.const_smul₀ _
  have heq : posDyadicPiece l m (oneDimFractalPosMeasure l (m + 1)) =
      (fun y : ℝ ↦ y + (Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ''
        (((1 / 2 : ℝ) ^ (m + 1)) • oneDimFractalPosMeasure l (m + 1)) := by
    ext y
    simp only [posDyadicPiece, mem_image, mem_smul_set_iff_inv_smul_mem₀
      (by positivity : ((1 / 2 : ℝ) ^ (m + 1)) ≠ 0), smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(1 / 2 : ℝ) ^ (m + 1) * x, ?_, rfl⟩
      convert hx using 1
      field_simp
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(((1 / 2 : ℝ) ^ (m + 1))⁻¹) * z, hz, ?_⟩
      field_simp
  rw [heq, volume_image_add_right hmeas_scaled _,
    volume_smul_real_of_pos (by positivity) hmeas_base,
    volume_oneDimFractalPosMeasure hl0 (by omega : 1 ≤ m + 1),
    ← ENNReal.ofReal_mul (by positivity)]

private lemma measurableSet_oneDimFractalPosMeasureUnnorm (l : ℝ) (I : Set ℕ) :
    MeasurableSet (oneDimFractalPosMeasureUnnorm l I) := by
  unfold oneDimFractalPosMeasureUnnorm
  rw [biUnion_eq_iUnion]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hm_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (m.1 + 1)) hm_ne).trans
    (Homeomorph.addRight ((Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ (m.1 + 1)))
  have heq : posDyadicPiece l m.1 (oneDimFractalPosMeasure l (m.1 + 1)) =
      e '' oneDimFractalPosMeasure l (m.1 + 1) := by
    ext y; simp [posDyadicPiece, e]
  rw [heq]
  exact (e.isClosed_image.mpr (isClosed_oneDimFractalPosMeasure l (m.1 + 1))).measurableSet

private lemma oneDimFractalPosMeasureUnnorm_nonempty {l : ℝ} (hl0 : 0 < l)
    {I : Set ℕ} (hI : I.Nonempty) :
    (oneDimFractalPosMeasureUnnorm l I).Nonempty := by
  obtain ⟨m, hm⟩ := hI
  refine ⟨(1 / 2 : ℝ) ^ (m + 1) * 0 + (Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ (m + 1), ?_⟩
  unfold oneDimFractalPosMeasureUnnorm
  exact mem_iUnion₂.mpr ⟨m, hm,
    ⟨0, zero_mem_oneDimFractalPosMeasure hl0 (by omega : 1 ≤ m + 1), rfl⟩⟩

theorem oneDimFractalPosMeasureFamily_nonempty {l : ℝ} (hl0 : 0 < l)
    {I : Set ℕ} (hI : I.Nonempty) :
    (oneDimFractalPosMeasureFamily l I).Nonempty := by
  obtain ⟨x, hx⟩ := oneDimFractalPosMeasureUnnorm_nonempty hl0 hI
  exact ⟨(l / (volume (oneDimFractalPosMeasureUnnorm l I)).toReal) * x, ⟨x, hx, rfl⟩⟩

theorem measurableSet_oneDimFractalPosMeasureFamily (l : ℝ) (I : Set ℕ) :
    MeasurableSet (oneDimFractalPosMeasureFamily l I) := by
  unfold oneDimFractalPosMeasureFamily
  exact (measurableSet_oneDimFractalPosMeasureUnnorm l I).const_smul₀ _

private lemma volume_oneDimFractalPosMeasureUnnorm_pos_and_lt_top {l : ℝ} (hl0 : 0 < l)
    {I : Set ℕ} (hI : I.Nonempty) :
    0 < volume (oneDimFractalPosMeasureUnnorm l I) ∧
      volume (oneDimFractalPosMeasureUnnorm l I) < ⊤ := by
  obtain ⟨m₀, hm₀⟩ := hI
  have hsub_le : volume (posDyadicPiece l m₀ (oneDimFractalPosMeasure l (m₀ + 1))) ≤
      volume (oneDimFractalPosMeasureUnnorm l I) :=
    measure_mono (subset_biUnion_of_mem
      (u := fun m ↦ posDyadicPiece l m (oneDimFractalPosMeasure l (m + 1))) hm₀)
  have hpos : 0 < volume (oneDimFractalPosMeasureUnnorm l I) := by
    refine lt_of_lt_of_le ?_ hsub_le
    rw [volume_dyadic_pos_piece hl0 m₀]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have huniv_sub : oneDimFractalPosMeasureUnnorm l I ⊆ Icc 0 (Nat.floor l + 1 : ℝ) := by
    unfold oneDimFractalPosMeasureUnnorm
    refine iUnion₂_subset fun m _ ↦ ?_
    intro x hx
    have hx' := dyadic_pos_piece_subset_Icc hl0 m hx
    have hk_pos : (0 : ℝ) < Nat.floor l + 1 := by positivity
    refine ⟨le_trans (by positivity) hx'.1, ?_⟩
    have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hmul : (Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ m ≤ (Nat.floor l + 1 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt hk_pos)
    linarith [hx'.2]
  have hlt_top : volume (oneDimFractalPosMeasureUnnorm l I) < ⊤ := by
    calc volume (oneDimFractalPosMeasureUnnorm l I) ≤ volume (Icc (0 : ℝ) (Nat.floor l + 1 : ℝ)) :=
          measure_mono huniv_sub
      _ = ENNReal.ofReal (Nat.floor l + 1 : ℝ) := by rw [Real.volume_Icc, sub_zero]
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨hpos, hlt_top⟩

theorem oneDimFractalPosMeasureFamily_subset_Icc {l : ℝ} (hl0 : 0 < l)
    {I : Set ℕ} (h0 : 0 ∈ I) :
    oneDimFractalPosMeasureFamily l I ⊆ Icc 0 (2 * (Nat.floor l + 1 : ℝ)) := by
  have hk_pos : (0 : ℝ) < Nat.floor l + 1 := by positivity
  obtain ⟨_, hlt_top⟩ := volume_oneDimFractalPosMeasureUnnorm_pos_and_lt_top hl0 ⟨0, h0⟩
  have hsub0 : posDyadicPiece l 0 (oneDimFractalPosMeasure l 1) ⊆
      oneDimFractalPosMeasureUnnorm l I :=
    subset_biUnion_of_mem
      (u := fun m ↦ posDyadicPiece l m (oneDimFractalPosMeasure l (m + 1))) h0
  have hvol_ge : ENNReal.ofReal ((1 / 2 : ℝ) * l) ≤
      volume (oneDimFractalPosMeasureUnnorm l I) := by
    calc ENNReal.ofReal ((1 / 2 : ℝ) * l)
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ (0 + 1) * l) := by norm_num
      _ = volume (posDyadicPiece l 0 (oneDimFractalPosMeasure l 1)) :=
          (volume_dyadic_pos_piece hl0 0).symm
      _ ≤ volume (oneDimFractalPosMeasureUnnorm l I) := measure_mono hsub0
  set V : ℝ := (volume (oneDimFractalPosMeasureUnnorm l I)).toReal
  have hV_ge : (1 / 2 : ℝ) * l ≤ V :=
    (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp hvol_ge
  have hc_le : l / V ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rintro _ ⟨y, hy, rfl⟩
  have hy0k : y ∈ Icc (0 : ℝ) (Nat.floor l + 1 : ℝ) := by
    unfold oneDimFractalPosMeasureUnnorm at hy
    rcases mem_iUnion₂.mp hy with ⟨m, _, hxm⟩
    have hx' := dyadic_pos_piece_subset_Icc hl0 m hxm
    have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    refine ⟨le_trans (by positivity) hx'.1, ?_⟩
    have hmul : (Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ m ≤ (Nat.floor l + 1 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt hk_pos)
    linarith [hx'.2]
  rw [mem_Icc] at hy0k ⊢
  refine ⟨mul_nonneg (div_nonneg (le_of_lt hl0) (by linarith)) hy0k.1, ?_⟩
  exact mul_le_mul hc_le hy0k.2 hy0k.1 zero_le_two

theorem volume_oneDimFractalPosMeasureFamily {l : ℝ} (hl0 : 0 < l)
    {I : Set ℕ} (hI : I.Nonempty) :
    volume (oneDimFractalPosMeasureFamily l I) = ENNReal.ofReal l := by
  obtain ⟨hpos, hlt_top⟩ := volume_oneDimFractalPosMeasureUnnorm_pos_and_lt_top hl0 hI
  set V : ℝ := (volume (oneDimFractalPosMeasureUnnorm l I)).toReal
  have hv_pos : 0 < V := ENNReal.toReal_pos hpos.ne' hlt_top.ne
  have hc_pos : 0 < l / V := div_pos hl0 hv_pos
  have hv_eq : volume (oneDimFractalPosMeasureUnnorm l I) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal hlt_top.ne).symm
  unfold oneDimFractalPosMeasureFamily
  change volume ((l / V) • oneDimFractalPosMeasureUnnorm l I) = ENNReal.ofReal l
  rw [volume_smul_real_of_pos hc_pos (measurableSet_oneDimFractalPosMeasureUnnorm l I),
    hv_eq, ← ENNReal.ofReal_mul (le_of_lt hc_pos), div_mul_cancel₀ l hv_pos.ne']

theorem exists_countable_isClosed_cover_oneDimFractalPosMeasureFamily (l : ℝ) (I : Set ℕ) :
    ∃ B : I → Set ℝ, (∀ m, IsClosed (B m)) ∧ oneDimFractalPosMeasureFamily l I = ⋃ m, B m := by
  let c : ℝ := l / (volume (oneDimFractalPosMeasureUnnorm l I)).toReal
  refine ⟨fun m : I ↦ (fun x : ℝ ↦ c * x + 0) ''
      posDyadicPiece l m.1 (oneDimFractalPosMeasure l (m.1 + 1)), fun m ↦ ?_, ?_⟩
  · have hm_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (m.1 + 1)) hm_ne).trans
      (Homeomorph.addRight ((Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ (m.1 + 1)))
    have heq : (fun x : ℝ ↦ c * x + 0) ''
          posDyadicPiece l m.1 (oneDimFractalPosMeasure l (m.1 + 1)) =
        (fun x : ℝ ↦ c * x) '' (e '' oneDimFractalPosMeasure l (m.1 + 1)) := by
      ext y; simp [posDyadicPiece, e]
    dsimp only
    rw [heq]
    have hcl : IsClosed (e '' oneDimFractalPosMeasure l (m.1 + 1)) :=
      e.isClosed_image.mpr (isClosed_oneDimFractalPosMeasure l (m.1 + 1))
    by_cases hc : c = 0
    · rw [hc]
      by_cases hne : (e '' oneDimFractalPosMeasure l (m.1 + 1)).Nonempty
      · have himg : (fun x : ℝ ↦ (0 : ℝ) * x) '' (e '' oneDimFractalPosMeasure l (m.1 + 1)) =
            {0} := by
          ext y
          simp only [mem_image, zero_mul, mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hne.some, hne.some_mem, h.symm⟩⟩
        rw [himg]
        exact isClosed_singleton
      · rw [not_nonempty_iff_eq_empty.mp hne, image_empty]
        exact isClosed_empty
    · let ec : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ c hc
      have heq2 : (fun x : ℝ ↦ c * x) '' (e '' oneDimFractalPosMeasure l (m.1 + 1)) =
          ec '' (e '' oneDimFractalPosMeasure l (m.1 + 1)) := by
        ext y; simp [ec]
      rw [heq2]
      exact ec.isClosed_image.mpr hcl
  · ext y
    simp only [oneDimFractalPosMeasureFamily, oneDimFractalPosMeasureUnnorm, c,
      mem_smul_set, smul_eq_mul, mem_iUnion, mem_image, add_zero, exists_prop]
    constructor
    · rintro ⟨_, ⟨m, hm, x, hx, rfl⟩, rfl⟩
      exact ⟨⟨m, hm⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨m, hm⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨m, hm, x, hx, rfl⟩, rfl⟩

theorem smallInductiveDimension_oneDimFractalPosMeasureFamily {l : ℝ} (hl0 : 0 < l)
    {I : Set ℕ} (hI : I.Nonempty) :
    smallInductiveDimension (oneDimFractalPosMeasureFamily l I) = 0 := by
  refine smallInductiveDimension_eq_zero_of_le_zero_of_nonempty
    (oneDimFractalPosMeasureFamily_nonempty hl0 hI) ?_
  obtain ⟨hpos, hlt_top⟩ := volume_oneDimFractalPosMeasureUnnorm_pos_and_lt_top hl0 hI
  have hv_pos : 0 < (volume (oneDimFractalPosMeasureUnnorm l I)).toReal :=
    ENNReal.toReal_pos hpos.ne' hlt_top.ne
  have hc_ne : l / (volume (oneDimFractalPosMeasureUnnorm l I)).toReal ≠ 0 :=
    (div_pos hl0 hv_pos).ne'
  have hsmul : oneDimFractalPosMeasureFamily l I =
      (fun x : ℝ ↦ (l / (volume (oneDimFractalPosMeasureUnnorm l I)).toReal) * x + 0) ''
        oneDimFractalPosMeasureUnnorm l I := by
    ext y
    simp only [oneDimFractalPosMeasureFamily, mem_smul_set, smul_eq_mul, mem_image, add_zero]
  rw [hsmul, smallInductiveDimension_affine_image_real hc_ne 0,
    oneDimFractalPosMeasureUnnorm, biUnion_eq_iUnion]
  refine smallInductiveDimension_iUnion_le_zero_of_isClosed (fun m ↦ ?_) (fun m ↦ ?_)
  · have hm_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (m.1 + 1)) hm_ne).trans
      (Homeomorph.addRight ((Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ (m.1 + 1)))
    have heq : posDyadicPiece l m.1 (oneDimFractalPosMeasure l (m.1 + 1)) =
        e '' oneDimFractalPosMeasure l (m.1 + 1) := by
      ext y; simp [posDyadicPiece, e]
    rw [heq]
    exact e.isClosed_image.mpr (isClosed_oneDimFractalPosMeasure l (m.1 + 1))
  · have hm_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
    rw [posDyadicPiece, smallInductiveDimension_affine_image_real hm_ne _]
    exact (smallInductiveDimension_oneDimFractalPosMeasure hl0 (by omega : 1 ≤ m.1 + 1)).le

theorem dimH_oneDimFractalPosMeasureFamily {l : ℝ} (hl0 : 0 < l)
    {I : Set ℕ} (hI : I.Nonempty) :
    dimH (oneDimFractalPosMeasureFamily l I) = 1 := by
  have : Nonempty I := hI.to_subtype
  obtain ⟨hpos, hlt_top⟩ := volume_oneDimFractalPosMeasureUnnorm_pos_and_lt_top hl0 hI
  have hv_pos : 0 < (volume (oneDimFractalPosMeasureUnnorm l I)).toReal :=
    ENNReal.toReal_pos hpos.ne' hlt_top.ne
  have hc_ne : l / (volume (oneDimFractalPosMeasureUnnorm l I)).toReal ≠ 0 :=
    (div_pos hl0 hv_pos).ne'
  have hsmul : oneDimFractalPosMeasureFamily l I =
      (fun x : ℝ ↦ (l / (volume (oneDimFractalPosMeasureUnnorm l I)).toReal) * x + 0) ''
        oneDimFractalPosMeasureUnnorm l I := by
    ext y
    simp only [oneDimFractalPosMeasureFamily, mem_smul_set, smul_eq_mul, mem_image, add_zero]
  rw [hsmul, dimH_affine_image_real hc_ne 0,
    oneDimFractalPosMeasureUnnorm, biUnion_eq_iUnion, dimH_iUnion_countable]
  have hpiece : ∀ m : I,
      dimH (posDyadicPiece l m.1 (oneDimFractalPosMeasure l (m.1 + 1))) = 1 := by
    intro m
    have hm_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
    rw [posDyadicPiece, dimH_affine_image_real hm_ne _,
      dimH_oneDimFractalPosMeasure hl0 (by omega : 1 ≤ m.1 + 1)]
  simp_rw [hpiece]
  exact ciSup_const

theorem isFractal_oneDimFractalPosMeasureFamily {l : ℝ} (hl0 : 0 < l)
    {I : Set ℕ} (hI : I.Nonempty) :
    IsFractal (oneDimFractalPosMeasureFamily l I) := by
  refine isFractal_of_smallInductiveDimension_eq_zero
    (oneDimFractalPosMeasureFamily_nonempty hl0 hI)
    (smallInductiveDimension_oneDimFractalPosMeasureFamily hl0 hI) ?_
  rw [dimH_oneDimFractalPosMeasureFamily hl0 hI]
  exact zero_lt_one

theorem oneDimFractalPosMeasureFamily_injOn {l : ℝ} (hl0 : 0 < l) :
    InjOn (oneDimFractalPosMeasureFamily l) {I : Set ℕ | 0 ∈ I ∧ I.Infinite} := by
  intro I₁ hI₁ I₂ hI₂ h
  have hk_pos : (0 : ℝ) < Nat.floor l + 1 := by positivity
  obtain ⟨hpos1, hlt1⟩ := volume_oneDimFractalPosMeasureUnnorm_pos_and_lt_top hl0 ⟨0, hI₁.1⟩
  obtain ⟨hpos2, hlt2⟩ := volume_oneDimFractalPosMeasureUnnorm_pos_and_lt_top hl0 ⟨0, hI₂.1⟩
  set c₁ : ℝ := l / (volume (oneDimFractalPosMeasureUnnorm l I₁)).toReal
  set c₂ : ℝ := l / (volume (oneDimFractalPosMeasureUnnorm l I₂)).toReal
  have hc₁_pos : 0 < c₁ := div_pos hl0 (ENNReal.toReal_pos hpos1.ne' hlt1.ne)
  have hc₂_pos : 0 < c₂ := div_pos hl0 (ENNReal.toReal_pos hpos2.ne' hlt2.ne)
  have htop_mem : ∀ I : Set ℕ, 0 ∈ I →
      (Nat.floor l + 1 : ℝ) ∈ oneDimFractalPosMeasureUnnorm l I := by
    intro I h0
    unfold oneDimFractalPosMeasureUnnorm
    refine mem_iUnion₂.mpr ⟨0, h0, ?_⟩
    refine ⟨Nat.floor l + 1, floor_add_one_mem_oneDimFractalPosMeasure hl0 le_rfl, ?_⟩
    simp only [zero_add, pow_one]
    ring
  have hupper : ∀ I : Set ℕ, ∀ x ∈ oneDimFractalPosMeasureUnnorm l I,
      x ≤ (Nat.floor l + 1 : ℝ) := by
    intro I x hx
    unfold oneDimFractalPosMeasureUnnorm at hx
    rcases mem_iUnion₂.mp hx with ⟨m, _, hxm⟩
    have hx' := dyadic_pos_piece_subset_Icc hl0 m hxm
    have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith [hx'.2]
  have hc_eq : c₁ = c₂ := by
    have h1 : c₁ * (Nat.floor l + 1 : ℝ) ∈ oneDimFractalPosMeasureFamily l I₂ := by
      rw [← h]
      exact ⟨Nat.floor l + 1, htop_mem I₁ hI₁.1, rfl⟩
    have h2 : c₂ * (Nat.floor l + 1 : ℝ) ∈ oneDimFractalPosMeasureFamily l I₁ := by
      rw [h]
      exact ⟨Nat.floor l + 1, htop_mem I₂ hI₂.1, rfl⟩
    rcases h1 with ⟨y₂, hy₂, heq1⟩
    rcases h2 with ⟨y₁, hy₁, heq2⟩
    have hle1 : c₁ * (Nat.floor l + 1 : ℝ) ≤ c₂ * (Nat.floor l + 1 : ℝ) := by
      calc c₁ * (Nat.floor l + 1 : ℝ) = c₂ * y₂ := heq1.symm
        _ ≤ c₂ * (Nat.floor l + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (hupper I₂ y₂ hy₂) (le_of_lt hc₂_pos)
    have hle2 : c₂ * (Nat.floor l + 1 : ℝ) ≤ c₁ * (Nat.floor l + 1 : ℝ) := by
      calc c₂ * (Nat.floor l + 1 : ℝ) = c₁ * y₁ := heq2.symm
        _ ≤ c₁ * (Nat.floor l + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (hupper I₁ y₁ hy₁) (le_of_lt hc₁_pos)
    exact mul_right_cancel₀ hk_pos.ne' (le_antisymm hle1 hle2)
  have hunnorm_eq : oneDimFractalPosMeasureUnnorm l I₁ = oneDimFractalPosMeasureUnnorm l I₂ := by
    ext x
    constructor
    · intro hx
      have hmem : c₂ * x ∈ oneDimFractalPosMeasureFamily l I₂ := by
        rw [← h, ← hc_eq]
        exact ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hy, heq⟩
      rwa [← mul_left_cancel₀ hc₂_pos.ne' heq]
    · intro hx
      have hmem : c₁ * x ∈ oneDimFractalPosMeasureFamily l I₁ := by
        rw [h, hc_eq]
        exact ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hy, heq⟩
      rwa [← mul_left_cancel₀ hc₁_pos.ne' heq]
  ext m
  obtain ⟨y, hy_mem, hy0, hyk⟩ :=
    exists_mem_oneDimFractalPosMeasure_Ioo hl0 (by omega : 1 ≤ m + 1)
  set x : ℝ := (1 / 2 : ℝ) ^ (m + 1) * y + (Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  have hpow_eq : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
    rw [pow_succ']; ring
  have hx_lo : (Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) < x := by
    dsimp [x]
    nlinarith
  have hx_hi : x < (Nat.floor l + 1 : ℝ) * (1 / 2 : ℝ) ^ m := by
    dsimp [x]
    have hmul : (1 / 2 : ℝ) ^ (m + 1) * y < (1 / 2 : ℝ) ^ (m + 1) * (Nat.floor l + 1 : ℝ) :=
      mul_lt_mul_of_pos_left hyk hpow_pos
    nlinarith
  have hx_iff : ∀ I : Set ℕ, x ∈ oneDimFractalPosMeasureUnnorm l I ↔ m ∈ I := by
    intro I
    unfold oneDimFractalPosMeasureUnnorm
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨m', hm', hx'⟩
      by_cases hne : m' = m
      · rwa [← hne]
      · exfalso
        have hsub := dyadic_pos_piece_subset_Icc hl0 m' hx'
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hle : m' + 1 ≤ m := hlt
          have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (m' + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hle
          nlinarith [hsub.1]
        · have hle : m + 1 ≤ m' := hgt
          have hpow : (1 / 2 : ℝ) ^ m' ≤ (1 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hle
          nlinarith [hsub.2]
    · intro hm
      exact ⟨m, hm, ⟨y, hy_mem, rfl⟩⟩
  rw [← hx_iff I₁, ← hx_iff I₂, hunnorm_eq]

/-- `Lemma 3.2` (`main.tex:232-261`): for any real $0 < r \le 1$ and $l \ge 0$, there exists a
continuum (`𝔠`) of distinct fractals in $\mathbb{R}$ with Hausdorff dimension
$1_{\{0\}}(l) \cdot r + 1_{(0,\infty)}(l)$ and Lebesgue measure $l$. -/
theorem exists_continuum_fractals_real {r l : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 ≤ l) :
    ∃ ℱ : Set (Set ℝ),
      #ℱ = 𝔠 ∧
      ∀ F ∈ ℱ,
        IsFractal F ∧
        dimH F = (if l = 0 then ENNReal.ofReal r else 1) ∧
        volume F = ENNReal.ofReal l := by
  let ℐ : Set (Set ℕ) := {I : Set ℕ | 0 ∈ I ∧ I.Infinite}
  rcases eq_or_lt_of_le hl0 with rfl | hl_pos
  · rcases eq_or_lt_of_le hr1 with rfl | hr_lt
    · refine ⟨oneDimFractalFullDimZeroMeasureFamily '' ℐ, ?_, ?_⟩
      · rw [Cardinal.mk_image_eq oneDimFractalFullDimZeroMeasureFamily_injective]
        exact mk_infinite_zero_mem_set_nat
      · rintro _ ⟨I, hI, rfl⟩
        refine ⟨isFractal_oneDimFractalFullDimZeroMeasureFamily ⟨0, hI.1⟩, ?_, ?_⟩
        · simp [dimH_oneDimFractalFullDimZeroMeasureFamily ⟨0, hI.1⟩]
        · simp [volume_oneDimFractalFullDimZeroMeasureFamily I]
    · refine ⟨oneDimFractalZeroMeasureFamily r '' ℐ, ?_, ?_⟩
      · rw [Cardinal.mk_image_eq (oneDimFractalZeroMeasureFamily_injective hr0 hr_lt)]
        exact mk_infinite_zero_mem_set_nat
      · rintro _ ⟨I, hI, rfl⟩
        refine ⟨isFractal_oneDimFractalZeroMeasureFamily hr0 hr_lt ⟨0, hI.1⟩, ?_, ?_⟩
        · simp [dimH_oneDimFractalZeroMeasureFamily hr0 hr_lt ⟨0, hI.1⟩]
        · simp [volume_oneDimFractalZeroMeasureFamily hr0 hr_lt I]
  · refine ⟨oneDimFractalPosMeasureFamily l '' ℐ, ?_, ?_⟩
    · rw [Cardinal.mk_image_eq_of_injOn (oneDimFractalPosMeasureFamily l) ℐ
        (oneDimFractalPosMeasureFamily_injOn hl_pos)]
      exact mk_infinite_zero_mem_set_nat
    · rintro _ ⟨I, hI, rfl⟩
      refine ⟨isFractal_oneDimFractalPosMeasureFamily hl_pos ⟨0, hI.1⟩, ?_, ?_⟩
      · simp [hl_pos.ne', dimH_oneDimFractalPosMeasureFamily hl_pos ⟨0, hI.1⟩]
      · exact volume_oneDimFractalPosMeasureFamily hl_pos ⟨0, hI.1⟩

end Papers.arxiv_2007_07991
