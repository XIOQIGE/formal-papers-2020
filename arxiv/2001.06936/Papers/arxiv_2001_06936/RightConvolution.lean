module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2001_06936.SingularMeasures

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Right Convolution, $L^p$-Improving Measures, and Type Sets on $\mathbb{H}^n$

This module formalizes the right convolution operator $T_\mu f = f * \mu$, $L^p \to L^q$
boundedness, $L^p$-improving measures, and the type set $E_\mu$ on $\mathbb{H}^n$ from Section 1
and Section 3 of Pablo Rocha, *"$L^p$-improving properties of certain singular measures on the
Heisenberg group"* (`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.rightConv`, `Papers.arxiv_2001_06936.rightConv_comp_mul_left`,
  `Papers.arxiv_2001_06936.rightConv_muA_dilation`.
- `Papers.arxiv_2001_06936.HasLpBoundedness`,
  `Papers.arxiv_2001_06936.hasLpBoundedness_mono_measure`,
  `Papers.arxiv_2001_06936.IsLpImproving`, `Papers.arxiv_2001_06936.typeSet`,
  `Papers.arxiv_2001_06936.mem_typeSet_diag_of_isFiniteMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 1 (`\label{conv}`, `L85–L102`, `L152`): `rightConv`, `HasLpBoundedness`,
    `IsLpImproving`, `typeSet`, `mem_typeSet_diag_of_isFiniteMeasure`.
  - Section 3 (`L304`, `L314–L317`, `L350–L351`): `hasLpBoundedness_mono_measure`,
    `rightConv_muA_dilation`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

section RightConvolution

variable {n : ℕ}

/-- Right convolution $(f * \mu)(x, t) = \int_{\mathbb{H}^n} f((x, t) \cdot (y, s)^{-1})\,
d\mu(y, s)$ on $\mathbb{H}^n$. -/
noncomputable def rightConv (μ : Measure (HeisenbergGroup n)) (f : HeisenbergGroup n → ℂ)
    (p : HeisenbergGroup n) : ℂ :=
  ∫ q : HeisenbergGroup n, f (p * q⁻¹) ∂μ

/-- Definitional unfolding of `rightConv`. -/
theorem rightConv_def (μ : Measure (HeisenbergGroup n)) (f : HeisenbergGroup n → ℂ)
    (p : HeisenbergGroup n) :
    rightConv μ f p = ∫ q : HeisenbergGroup n, f (p * q⁻¹) ∂μ := by rfl

@[simp]
theorem rightConv_apply (μ : Measure (HeisenbergGroup n)) (f : HeisenbergGroup n → ℂ)
    (p : HeisenbergGroup n) :
    rightConv μ f p = ∫ q : HeisenbergGroup n, f (p * q⁻¹) ∂μ := by rfl

/-- Left-translation equivariance of `rightConv`: $T_\mu(f(g \cdot -))(p) = (T_\mu f)(g \cdot p)$.
-/
theorem rightConv_comp_mul_left (μ : Measure (HeisenbergGroup n)) (g : HeisenbergGroup n)
    (f : HeisenbergGroup n → ℂ) (p : HeisenbergGroup n) :
    rightConv μ (fun a ↦ f (g * a)) p = rightConv μ f (g * p) := by
  simp only [rightConv_def, mul_assoc]

/-- Parabolic dilation identity $(T_{\mu_A} f)_\delta = \delta^{2n} T_{\mu_A}(f_\delta)$ for
$\delta > 0$. -/
theorem rightConv_muA_dilation (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {r : ℝ} (hr : 0 < r) {f : HeisenbergGroup n → ℂ} (hf : Measurable f)
    (p : HeisenbergGroup n) :
    rightConv (muA A) f (HeisenbergGroup.dilation r p) =
      (r ^ (2 * n) : ℝ) • rightConv (muA A) (fun a ↦ f (HeisenbergGroup.dilation r a)) p := by
  have hm1 : Measurable (fun q : HeisenbergGroup n ↦ f (HeisenbergGroup.dilation r p * q⁻¹)) :=
    hf.comp ((measurable_const (a := HeisenbergGroup.dilation r p)).mul measurable_inv)
  have hm2 : Measurable (fun q : HeisenbergGroup n ↦ f (HeisenbergGroup.dilation r (p * q⁻¹))) :=
    hf.comp ((HeisenbergGroup.continuous_dilation r).measurable.comp
      ((measurable_const (a := p)).mul measurable_inv))
  rw [rightConv_def, rightConv_def, muA_def,
    integral_map (continuous_graphMap A).measurable.aemeasurable hm1.aestronglyMeasurable,
    integral_map (continuous_graphMap A).measurable.aemeasurable hm2.aestronglyMeasurable]
  have hpoint (y : EuclideanSpace ℝ (Fin (2 * n))) :
      HeisenbergGroup.dilation r (p * (graphMap A y)⁻¹) =
        HeisenbergGroup.dilation r p * (graphMap A (r • y))⁻¹ := by
    ext
    · simp
    · simp only [HeisenbergGroup.dilation_x, HeisenbergGroup.dilation_t, HeisenbergGroup.mul_t,
        HeisenbergGroup.inv_x, HeisenbergGroup.inv_t, graphMap_x, graphMap_t, quadForm_smul,
        symplecticForm_neg_right, symplecticForm_smul_left, symplecticForm_smul_right]
      ring
  simp_rw [hpoint]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by
    simp [finrank_euclideanSpace]
  have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) hr.ne'
  have hm_y : Measurable (fun y : EuclideanSpace ℝ (Fin (2 * n)) ↦
      f (HeisenbergGroup.dilation r p * (graphMap A y)⁻¹)) :=
    hm1.comp (continuous_graphMap A).measurable
  have hint := integral_map (measurable_const_smul r).aemeasurable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (2 * n))))) hm_y.aestronglyMeasurable
  rw [hmap, hfin, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    abs_inv, abs_pow, abs_of_pos hr] at hint
  rw [← hint, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]

/-- $L^p(\mathbb{H}^n) \to L^q(\mathbb{H}^n)$ boundedness of right convolution by $\mu$. -/
def HasLpBoundedness (n : ℕ) (μ : Measure (HeisenbergGroup n)) (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f : HeisenbergGroup n → ℂ, Measurable f → eLpNorm f p volume < ⊤ →
    eLpNorm (rightConv μ f) q volume ≤ C * eLpNorm f p volume

theorem hasLpBoundedness_iff {n : ℕ} {μ : Measure (HeisenbergGroup n)} {p q : ℝ≥0∞} :
    HasLpBoundedness n μ p q ↔
      ∃ C : ℝ≥0, ∀ f : HeisenbergGroup n → ℂ, Measurable f → eLpNorm f p volume < ⊤ →
        eLpNorm (rightConv μ f) q volume ≤ C * eLpNorm f p volume := by rfl

/-- A Borel measure $\mu$ on $\mathbb{H}^n$ is **$L^p$-improving** if $T_\mu$ is bounded from
$L^p(\mathbb{H}^n)$ into $L^q(\mathbb{H}^n)$ for some $1 \le p < q < \infty$. -/
def IsLpImproving (n : ℕ) (μ : Measure (HeisenbergGroup n)) : Prop :=
  ∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ q < ⊤ ∧ HasLpBoundedness n μ p q

theorem isLpImproving_iff {n : ℕ} {μ : Measure (HeisenbergGroup n)} :
    IsLpImproving n μ ↔ ∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ q < ⊤ ∧ HasLpBoundedness n μ p q := by rfl

/-- The **type set** $E_\mu = \{(1/p, 1/q) \in [0, 1] \times [0, 1] : \|T_\mu\|_{p, q} < \infty\}$
of a Borel measure $\mu$ on $\mathbb{H}^n$. -/
def typeSet (n : ℕ) (μ : Measure (HeisenbergGroup n)) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    HasLpBoundedness n μ (ENNReal.ofReal z.1)⁻¹ (ENNReal.ofReal z.2)⁻¹}

@[simp]
theorem mem_typeSet_iff {n : ℕ} {μ : Measure (HeisenbergGroup n)} {z : ℝ × ℝ} :
    z ∈ typeSet n μ ↔ z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      HasLpBoundedness n μ (ENNReal.ofReal z.1)⁻¹ (ENNReal.ofReal z.2)⁻¹ := by rfl

theorem measurable_rightConv {μ : Measure (HeisenbergGroup n)} [SFinite μ]
    {f : HeisenbergGroup n → ℂ} (hf : Measurable f) :
    Measurable (rightConv μ f) :=
  (hf.comp (continuous_fst.mul continuous_snd.inv).measurable).stronglyMeasurable
    |>.integral_prod_right' |>.measurable

/-- Monotonicity of $L^p \to L^q$ boundedness under measure domination $\mu_1 \le K \mu_2$ when
$\mu_2$ is locally finite (`IsFiniteMeasureOnCompacts`). -/
theorem hasLpBoundedness_mono_measure {μ₁ μ₂ : Measure (HeisenbergGroup n)}
    [IsFiniteMeasureOnCompacts μ₂] [SigmaFinite μ₂]
    {K : ℝ≥0} (hle : μ₁ ≤ (K : ℝ≥0∞) • μ₂) {p q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hB : HasLpBoundedness n μ₂ p q) : HasLpBoundedness n μ₁ p q := by
  let box : ℕ → Set (HeisenbergGroup n) := fun N ↦
    HeisenbergGroup.homeomorphProd.symm ''
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) N ×ˢ Set.Icc (-(N : ℝ)) N)
  have hbox_comp (N : ℕ) : IsCompact (box N) :=
    ((isCompact_closedBall 0 (N : ℝ)).prod isCompact_Icc).image
      HeisenbergGroup.homeomorphProd.symm.continuous
  have hbox_meas (N : ℕ) : MeasurableSet (box N) := (hbox_comp N).measurableSet
  have hbox_mem (N : ℕ) (x : HeisenbergGroup n) :
      x ∈ box N ↔ ‖x.x‖ ≤ (N : ℝ) ∧ |x.t| ≤ (N : ℝ) := by
    constructor
    · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, hux⟩
      rw [HeisenbergGroup.homeomorphProd_symm_apply] at hux
      have hx : u = x.x := congrArg HeisenbergGroup.x hux
      have ht : s = x.t := congrArg HeisenbergGroup.t hux
      rw [← hx, ← ht]
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu, abs_le.mpr hs⟩
    · rintro ⟨hx, ht⟩
      refine ⟨(x.x, x.t), ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
        abs_le.mp ht⟩, ?_⟩
      rw [← HeisenbergGroup.homeomorphProd_apply, HeisenbergGroup.homeomorphProd.symm_apply_apply]
  have hbox_mono : Monotone box := fun N₁ N₂ hN x hx ↦ by
    rw [hbox_mem] at hx ⊢
    exact ⟨hx.1.trans (Nat.cast_le.mpr hN), hx.2.trans (Nat.cast_le.mpr hN)⟩
  have hbox_univ : ⋃ N : ℕ, box N = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, hbox_mem, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x.x‖ |x.t|)
    exact ⟨N, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN⟩
  have : SigmaFinite μ₁ := by
    refine ⟨⟨⟨box, fun _ ↦ trivial, fun N ↦ ?_, hbox_univ⟩⟩⟩
    have h : μ₁ (box N) ≤ (K : ℝ≥0∞) * μ₂ (box N) := by
      simpa [smul_apply, smul_eq_mul] using Measure.le_iff.1 hle (box N) (hbox_meas N)
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hbox_comp N).measure_lt_top)
  rw [hasLpBoundedness_iff] at hB ⊢
  obtain ⟨B, hB⟩ := hB
  refine ⟨K * B, fun f hf hfp ↦ ?_⟩
  let gR : ℕ → HeisenbergGroup n → ℝ :=
    fun N x ↦ (box N).indicator (fun x ↦ min ‖f x‖ (N : ℝ)) x
  let g : ℕ → HeisenbergGroup n → ℂ := fun N x ↦ (gR N x : ℂ)
  have hgR_nonneg (N : ℕ) (x : HeisenbergGroup n) : 0 ≤ gR N x :=
    Set.indicator_nonneg (fun _ _ ↦ le_min (norm_nonneg _) (Nat.cast_nonneg _)) x
  have hgR_meas (N : ℕ) : Measurable (gR N) :=
    (hf.norm.min measurable_const).indicator (hbox_meas N)
  have hg_meas (N : ℕ) : Measurable (g N) := (hgR_meas N).complex_ofReal
  have hg_enorm (N : ℕ) (x : HeisenbergGroup n) : ‖g N x‖ₑ = ENNReal.ofReal (gR N x) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hgR_nonneg N x)]
  have hg_enorm_le (N : ℕ) (x : HeisenbergGroup n) : ‖g N x‖ₑ ≤ ‖f x‖ₑ := by
    rw [hg_enorm, ← ofReal_norm]
    by_cases hx : x ∈ box N
    · simp only [gR, Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · simp [gR, hx]
  have hg_mono : Monotone (fun N x ↦ ‖g N x‖ₑ) := fun N₁ N₂ hN x ↦ by
    dsimp only
    rw [hg_enorm, hg_enorm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx₁ : x ∈ box N₁
    · simp only [gR, Set.indicator_of_mem hx₁, Set.indicator_of_mem (hbox_mono hN hx₁)]
      exact min_le_min_left _ (Nat.cast_le.mpr hN)
    · simp only [gR, Set.indicator_of_notMem hx₁]; exact hgR_nonneg N₂ x
  have hg_tend (x : HeisenbergGroup n) :
      Tendsto (fun N : ℕ ↦ ‖g N x‖ₑ) atTop (𝓝 ‖f x‖ₑ) := by
    obtain ⟨N₁, hN₁⟩ := Set.mem_iUnion.mp (hbox_univ.symm ▸ Set.mem_univ x)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge ‖f x‖
    refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun N hN ↦ ?_
    have hxN : x ∈ box N := hbox_mono ((le_max_left _ _).trans hN) hN₁
    have hmin : min ‖f x‖ (N : ℝ) = ‖f x‖ :=
      min_eq_left (hN₂.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN)))
    rw [hg_enorm, ← ofReal_norm]
    simp [gR, Set.indicator_of_mem hxN, hmin]
  have hg_bound (N : ℕ) : eLpNorm (rightConv μ₂ (g N)) q volume ≤ B * eLpNorm f p volume := by
    have hgp : eLpNorm (g N) p volume ≤ eLpNorm f p volume :=
      eLpNorm_mono_eNorm (hg_meas N).aestronglyMeasurable fun x ↦ hg_enorm_le N x
    exact (hB (g N) (hg_meas N) (hgp.trans_lt hfp)).trans
      (mul_le_mul_of_nonneg_left hgp zero_le)
  have h_eq (N : ℕ) (a : HeisenbergGroup n) :
      ‖rightConv μ₂ (g N) a‖ₑ = ∫⁻ q', ‖g N (a * q'⁻¹)‖ₑ ∂μ₂ := by
    let Sa : Set (HeisenbergGroup n) := (fun z : HeisenbergGroup n ↦ z⁻¹ * a) '' box N
    have hSa_comp : IsCompact Sa := (hbox_comp N).image (by fun_prop)
    have hSa_mem (q' : HeisenbergGroup n) : a * q'⁻¹ ∈ box N ↔ q' ∈ Sa := by
      constructor
      · intro hq
        refine ⟨a * q'⁻¹, hq, ?_⟩
        simp [mul_assoc]
      · rintro ⟨z, hz, rfl⟩
        simpa [mul_assoc] using hz
    have : IsFiniteMeasure (μ₂.restrict Sa) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hSa_comp.measure_lt_top⟩
    have hint_res : IntegrableOn (fun q' ↦ gR N (a * q'⁻¹)) Sa μ₂ :=
      Integrable.of_bound
        ((hgR_meas N).comp ((measurable_const (a := a)).mul measurable_inv)).aestronglyMeasurable
        (N : ℝ) (ae_of_all _ fun q' ↦ by
          rw [Real.norm_of_nonneg (hgR_nonneg N _)]
          by_cases hq : a * q'⁻¹ ∈ box N
          · simp only [gR, Set.indicator_of_mem hq]; exact min_le_right _ _
          · simp [gR, hq])
    have hint : Integrable (fun q' ↦ gR N (a * q'⁻¹)) μ₂ := by
      refine hint_res.integrable_of_forall_notMem_eq_zero fun q' hq' ↦ ?_
      have hnot : a * q'⁻¹ ∉ box N := fun h ↦ hq' ((hSa_mem q').mp h)
      simp [gR, hnot]
    have hrc : rightConv μ₂ (g N) a = ((∫ q', gR N (a * q'⁻¹) ∂μ₂ : ℝ) : ℂ) := by
      rw [rightConv_def]; exact integral_ofReal
    rw [hrc, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ hgR_nonneg N _),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ hgR_nonneg N _)]
    exact lintegral_congr fun q' ↦ (hg_enorm N (a * q'⁻¹)).symm
  let hN : ℕ → HeisenbergGroup n → ℝ≥0∞ := fun N a ↦ ∫⁻ q', ‖g N (a * q'⁻¹)‖ₑ ∂μ₂
  let H : HeisenbergGroup n → ℝ≥0∞ := fun a ↦ ∫⁻ q', ‖f (a * q'⁻¹)‖ₑ ∂μ₂
  have hH_tend (a : HeisenbergGroup n) : Tendsto (fun N ↦ hN N a) atTop (𝓝 (H a)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun N ↦ ((hg_meas N).eNorm.comp (by fun_prop)).aemeasurable)
      (ae_of_all _ fun _ _ _ hN' ↦ hg_mono hN' _)
      (ae_of_all _ fun _ ↦ hg_tend _)
  have hpt (a : HeisenbergGroup n) : ‖rightConv μ₁ f a‖ₑ ≤ (K : ℝ≥0∞) * H a := by
    calc ‖rightConv μ₁ f a‖ₑ
        ≤ ∫⁻ q', ‖f (a * q'⁻¹)‖ₑ ∂μ₁ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ q', ‖f (a * q'⁻¹)‖ₑ ∂((K : ℝ≥0∞) • μ₂) := lintegral_mono' hle le_rfl
      _ = (K : ℝ≥0∞) * H a := by rw [lintegral_smul_measure, smul_eq_mul]
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [eLpNorm_exponent_top (measurable_rightConv hf).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hae : ∀ᵐ a ∂volume, ∀ N : ℕ, hN N a ≤ B * eLpNorm f p volume := by
      rw [ae_all_iff]
      intro N
      filter_upwards [ae_le_eLpNormEssSup (f := rightConv μ₂ (g N)) (μ := volume)] with a ha
      dsimp only [hN]
      rw [← h_eq N a]
      refine ha.trans ?_
      simpa [eLpNorm_exponent_top (measurable_rightConv (hg_meas N)).aestronglyMeasurable] using
        hg_bound N
    filter_upwards [hae] with a ha
    have hHa : H a ≤ B * eLpNorm f p volume := le_of_tendsto (hH_tend a) (Eventually.of_forall ha)
    calc ‖rightConv μ₁ f a‖ₑ
        ≤ (K : ℝ≥0∞) * H a := hpt a
      _ ≤ (K : ℝ≥0∞) * (B * eLpNorm f p volume) := mul_le_mul_of_nonneg_left hHa zero_le
      _ = (K * B : ℝ≥0) * eLpNorm f p volume := by rw [ENNReal.coe_mul, mul_assoc]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [eLpNorm_eq_eLpNorm' hq0 hqtop (measurable_rightConv hf).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have hhN_meas (N : ℕ) : Measurable (hN N) := by
      dsimp only [hN]
      simp_rw [← h_eq N]
      exact (measurable_rightConv (hg_meas N)).eNorm
    have hH_lint : ∫⁻ a, ((K : ℝ≥0∞) * H a) ^ q.toReal ≤
        ((K * B : ℝ≥0) * eLpNorm f p volume) ^ q.toReal := by
      have hT : ∀ a, Tendsto (fun N : ℕ ↦ ((K : ℝ≥0∞) * hN N a) ^ q.toReal) atTop
          (𝓝 (((K : ℝ≥0∞) * H a) ^ q.toReal)) := fun a ↦
        (ENNReal.continuous_rpow_const.tendsto _).comp
          (ENNReal.Tendsto.const_mul (hH_tend a) (Or.inr ENNReal.coe_ne_top))
      have hM : ∀ N₁ N₂ (h : N₁ ≤ N₂) a,
          ((K : ℝ≥0∞) * hN N₁ a) ^ q.toReal ≤ ((K : ℝ≥0∞) * hN N₂ a) ^ q.toReal :=
        fun N₁ N₂ h a ↦ ENNReal.rpow_le_rpow
          (mul_le_mul_of_nonneg_left (lintegral_mono fun _ ↦ hg_mono h _) zero_le) hq_pos.le
      have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
        (fun N ↦ ((measurable_const.mul (hhN_meas N)).pow_const q.toReal).aemeasurable)
        (ae_of_all _ fun a N₁ N₂ h ↦ hM N₁ N₂ h a) (ae_of_all _ hT)
      refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
      have hbound_N : ∫⁻ a, (hN N a) ^ q.toReal ≤ (B * eLpNorm f p volume) ^ q.toReal := by
        have h' := ENNReal.rpow_le_rpow (hg_bound N) hq_pos.le
        rw [eLpNorm_eq_eLpNorm' hq0 hqtop (measurable_rightConv (hg_meas N)).aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div,
          inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one] at h'
        dsimp only [hN]
        simpa only [← h_eq N] using h'
      calc ∫⁻ a, ((K : ℝ≥0∞) * hN N a) ^ q.toReal
          = ∫⁻ a, (K : ℝ≥0∞) ^ q.toReal * (hN N a) ^ q.toReal :=
            lintegral_congr fun a ↦ ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
        _ = (K : ℝ≥0∞) ^ q.toReal * ∫⁻ a, (hN N a) ^ q.toReal :=
            lintegral_const_mul _ (hhN_meas N |>.pow_const q.toReal)
        _ ≤ (K : ℝ≥0∞) ^ q.toReal * (B * eLpNorm f p volume) ^ q.toReal :=
            mul_le_mul_of_nonneg_left hbound_N zero_le
        _ = ((K : ℝ≥0∞) * (B * eLpNorm f p volume)) ^ q.toReal :=
            (ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le).symm
        _ = ((K * B : ℝ≥0) * eLpNorm f p volume) ^ q.toReal := by
            rw [ENNReal.coe_mul, mul_assoc]
    have hpow : ∫⁻ a, ‖rightConv μ₁ f a‖ₑ ^ q.toReal ≤
        ((K * B : ℝ≥0) * eLpNorm f p volume) ^ q.toReal :=
      (lintegral_mono fun a ↦ ENNReal.rpow_le_rpow (hpt a) hq_pos.le).trans hH_lint
    calc (∫⁻ a, ‖rightConv μ₁ f a‖ₑ ^ q.toReal) ^ (1 / q.toReal)
        ≤ (((K * B : ℝ≥0) * eLpNorm f p volume) ^ q.toReal) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow hpow (by positivity)
      _ = (K * B : ℝ≥0) * eLpNorm f p volume := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

/-- Every finite positive Borel measure $\mu$ on $\mathbb{H}^n$ has $L^p \to L^p$ bounded right
convolution for all $1 \le p \le \infty$, so the diagonal $\{(x, x) : x \in [0, 1]\}$ lies in
$E_\mu$. -/
theorem mem_typeSet_diag_of_isFiniteMeasure (μ : Measure (HeisenbergGroup n))
    [IsFiniteMeasure μ] {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (x, x) ∈ typeSet n μ := by
  refine ⟨hx, hx, ?_⟩
  set p := (ENNReal.ofReal x)⁻¹
  have hp1 : 1 ≤ p := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp [p]
    · dsimp [p]
      rw [← inv_one]
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_one.mpr hx.2)
  have h1 : HasLpBoundedness n μ 1 1 := by
    refine ⟨(μ Set.univ).toNNReal, fun f hf _ ↦ ?_⟩
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_rightConv hf).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]
    have hm : Measurable (Function.uncurry fun a q : HeisenbergGroup n ↦ ‖f (a * q⁻¹)‖ₑ) :=
      hf.eNorm.comp (continuous_fst.mul continuous_snd.inv).measurable
    calc ∫⁻ a, ‖rightConv μ f a‖ₑ ∂volume
        ≤ ∫⁻ a, ∫⁻ q, ‖f (a * q⁻¹)‖ₑ ∂μ ∂volume :=
          lintegral_mono fun a ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ q, ∫⁻ a, ‖f (a * q⁻¹)‖ₑ ∂volume ∂μ := lintegral_lintegral_swap hm.aemeasurable
      _ = ∫⁻ q, ∫⁻ a, ‖f a‖ₑ ∂volume ∂μ :=
          lintegral_congr fun q ↦ lintegral_mul_right_eq_self (fun a ↦ ‖f a‖ₑ) q⁻¹
      _ = μ Set.univ * ∫⁻ a, ‖f a‖ₑ ∂volume := by rw [lintegral_const, mul_comm]
  have htop : HasLpBoundedness n μ ⊤ ⊤ := by
    refine ⟨(μ Set.univ).toNNReal, fun f hf _ ↦ ?_⟩
    rw [eLpNorm_exponent_top (measurable_rightConv hf).aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable,
      ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    set M := eLpNorm f ⊤ volume
    have hM_eq : M = essSup (fun y ↦ ‖f y‖ₑ) volume := by
      rw [show M = eLpNorm f ⊤ volume from rfl,
        eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    let N : Set (HeisenbergGroup n) := {y | M < ‖f y‖ₑ}
    have hN_meas : MeasurableSet N := measurableSet_lt measurable_const hf.eNorm
    have hN_vol : volume N = 0 := by
      have hae := ae_le_eLpNormEssSup (f := f) (μ := volume)
      rw [ae_iff] at hae
      convert hae using 2
      ext y
      simp only [N, Set.mem_ofPred_eq, hM_eq, eLpNormEssSup_eq_essSup_eNorm, not_le]
    have hprod_meas : MeasurableSet {z : HeisenbergGroup n × HeisenbergGroup n | z.1 * z.2⁻¹ ∈ N} :=
      (continuous_fst.mul continuous_snd.inv).measurable hN_meas
    let ind : HeisenbergGroup n × HeisenbergGroup n → ℝ≥0∞ :=
      ({z : HeisenbergGroup n × HeisenbergGroup n | z.1 * z.2⁻¹ ∈ N}).indicator 1
    have hind_meas : Measurable (Function.uncurry fun a q ↦ ind (a, q)) :=
      measurable_one.indicator hprod_meas
    have hind_eq (a : HeisenbergGroup n) : μ {q | a * q⁻¹ ∈ N} = ∫⁻ q, ind (a, q) ∂μ := by
      have hsec_meas : MeasurableSet {q | a * q⁻¹ ∈ N} :=
        hprod_meas.preimage (measurable_const.prodMk measurable_id)
      rw [← lintegral_indicator_one hsec_meas]
      rfl
    have hswap : ∫⁻ a, μ {q | a * q⁻¹ ∈ N} ∂volume = 0 := by
      simp_rw [hind_eq]
      rw [lintegral_lintegral_swap hind_meas.aemeasurable]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun q ↦ ?_)
      dsimp only
      have hsec_meas : MeasurableSet ((fun a : HeisenbergGroup n ↦ a * q⁻¹) ⁻¹' N) :=
        hN_meas.preimage (by fun_prop)
      have hsec : (∫⁻ a, ind (a, q) ∂volume) =
          volume ((fun a : HeisenbergGroup n ↦ a * q⁻¹) ⁻¹' N) := by
        rw [← lintegral_indicator_one hsec_meas]
        rfl
      rw [hsec, measure_preimage_mul_right, hN_vol]
      rfl
    have hae_a : ∀ᵐ a ∂volume, μ {q | a * q⁻¹ ∈ N} = 0 := by
      refine (lintegral_eq_zero_iff ?_).mp hswap
      simp_rw [hind_eq]
      exact hind_meas.lintegral_prod_right'
    filter_upwards [hae_a] with a ha
    have hae_q : ∀ᵐ q ∂μ, ‖f (a * q⁻¹)‖ₑ ≤ essSup (fun y ↦ ‖f y‖ₑ) volume := by
      rw [← hM_eq, ae_iff]
      exact measure_mono_null (fun q hq ↦ by simpa [N] using lt_of_not_ge hq) ha
    calc ‖rightConv μ f a‖ₑ
        ≤ ∫⁻ q, ‖f (a * q⁻¹)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ : HeisenbergGroup n, essSup (fun y ↦ ‖f y‖ₑ) volume ∂μ := lintegral_mono_ae hae_q
      _ = μ Set.univ * essSup (fun y ↦ ‖f y‖ₑ) volume := by rw [lintegral_const, mul_comm]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [p] using htop
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simpa [p] using h1
  have hp_ne_top : p ≠ ⊤ := by
    dsimp [p]; exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hx0).ne'
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : (0 : ℝ) < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_ne_top
  have hp1_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_ne_top hp1
  refine ⟨(μ Set.univ).toNNReal, fun f hf _ ↦ ?_⟩
  have hm : Measurable (Function.uncurry fun a q : HeisenbergGroup n ↦ ‖f (a * q⁻¹)‖ₑ) :=
    hf.eNorm.comp (continuous_fst.mul continuous_snd.inv).measurable
  have hpoint (a : HeisenbergGroup n) :
      ‖rightConv μ f a‖ₑ ^ p.toReal ≤
        μ Set.univ ^ (p.toReal - 1) * ∫⁻ q, ‖f (a * q⁻¹)‖ₑ ^ p.toReal ∂μ := by
    have hle1 : ‖rightConv μ f a‖ₑ ≤ ∫⁻ q, ‖f (a * q⁻¹)‖ₑ * 1 ∂μ := by
      simpa [rightConv] using eNorm_integral_le_lintegral_eNorm (fun q ↦ f (a * q⁻¹))
    by_cases hq1 : p.toReal = 1
    · rw [hq1, sub_self, ENNReal.rpow_zero, one_mul]; simpa using hle1
    have hp_gt1 : 1 < p.toReal := lt_of_le_of_ne hp1_real (Ne.symm hq1)
    let r : ℝ := (1 - 1 / p.toReal)⁻¹
    have hconj : p.toReal.HolderConjugate r := by
      rw [Real.holderConjugate_iff]
      exact ⟨hp_gt1, by dsimp [r]; rw [inv_inv]; ring⟩
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      (f := fun q ↦ ‖f (a * q⁻¹)‖ₑ) (g := fun _ ↦ (1 : ℝ≥0∞))
      (hf.eNorm.comp ((measurable_const (a := a)).mul measurable_inv)).aemeasurable
      aemeasurable_const
    simp only [ENNReal.one_rpow, lintegral_const, one_div, one_mul] at hhold
    have hpow := ENNReal.rpow_le_rpow (hle1.trans hhold) hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one, mul_comm] at hpow
    have hexp : r⁻¹ * p.toReal = p.toReal - 1 := by
      dsimp [r]; rw [inv_inv, sub_mul, one_mul, one_div, inv_mul_cancel₀ hp_pos.ne']
    rwa [hexp] at hpow
  rw [eLpNorm_eq_eLpNorm' hp_ne_zero hp_ne_top (measurable_rightConv hf).aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm,
    eLpNorm_eq_eLpNorm' hp_ne_zero hp_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm]
  have hbound : ∫⁻ a, ‖rightConv μ f a‖ₑ ^ p.toReal ∂volume ≤
      (μ Set.univ ^ p.toReal) * ∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂volume := by
    calc ∫⁻ a, ‖rightConv μ f a‖ₑ ^ p.toReal ∂volume
        ≤ ∫⁻ a, μ Set.univ ^ (p.toReal - 1) * ∫⁻ q, ‖f (a * q⁻¹)‖ₑ ^ p.toReal ∂μ ∂volume :=
          lintegral_mono hpoint
      _ = μ Set.univ ^ (p.toReal - 1) * ∫⁻ a, ∫⁻ q, ‖f (a * q⁻¹)‖ₑ ^ p.toReal ∂μ ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1_real)
            (measure_ne_top μ Set.univ))
      _ = μ Set.univ ^ (p.toReal - 1) * ∫⁻ q, ∫⁻ a, ‖f (a * q⁻¹)‖ₑ ^ p.toReal ∂volume ∂μ := by
          rw [lintegral_lintegral_swap (hm.pow_const p.toReal).aemeasurable]
      _ = μ Set.univ ^ (p.toReal - 1) * ∫⁻ q, ∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂volume ∂μ := by
          congr 1
          exact lintegral_congr fun q ↦
            lintegral_mul_right_eq_self (fun a ↦ ‖f a‖ₑ ^ p.toReal) q⁻¹
      _ = (μ Set.univ ^ (p.toReal - 1) * μ Set.univ) * ∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂volume := by
          rw [lintegral_const, mul_comm (∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂volume), mul_assoc]
      _ = μ Set.univ ^ p.toReal * ∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂volume := by
          congr 1
          conv_lhs => rhs; rw [← ENNReal.rpow_one (μ Set.univ)]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp1_real) zero_le_one,
            sub_add_cancel]
  calc (∫⁻ a, ‖rightConv μ f a‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal)
      ≤ (μ Set.univ ^ p.toReal * ∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hbound (by positivity)
    _ = (μ Set.univ ^ p.toReal) ^ (1 / p.toReal) *
          (∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = (μ Set.univ).toNNReal * (∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
          ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]

end RightConvolution

end Papers.arxiv_2001_06936
