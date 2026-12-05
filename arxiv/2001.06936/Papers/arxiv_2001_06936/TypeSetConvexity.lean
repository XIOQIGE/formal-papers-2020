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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2001_06936.RightConvolution

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Type Set Convexity and Reflection Duality on $\mathbb{H}^n$

This module formalizes quantitative Riesz–Thorin interpolation, compact simple-function positive
kernel reduction, convexity of the type set $E_\mu$, and reflection/adjoint duality for the
fractional graph measures $\nu_\gamma$ from Section 3 of Pablo Rocha, *"$L^p$-improving properties
of certain singular measures on the Heisenberg group"* (`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.HasLpBoundWith`,
  `Papers.arxiv_2001_06936.HasLpBoundWith.mono_of_compact_simpleFunc`,
  `Papers.arxiv_2001_06936.HasLpBoundWith.of_compact_simpleFunc`,
  `Papers.arxiv_2001_06936.hasLpBoundWith_iff_simpleFunc`,
  `Papers.arxiv_2001_06936.HasLpBoundWith.interpolate`,
  `Papers.arxiv_2001_06936.HasLpBoundWith.diag_of_isFiniteMeasure`,
  `Papers.arxiv_2001_06936.convex_typeSet`.
- `Papers.arxiv_2001_06936.map_inv_nuGamma`,
  `Papers.arxiv_2001_06936.HasLpBoundWith.dual_inv`,
  `Papers.arxiv_2001_06936.mem_typeSet_nuGamma_dual`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 3 (`L303–L305`, `L358–L378`): quantitative Riesz–Thorin convexity and reflection
    duality for $\nu_\gamma$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

/-! ### 1. Quantitative $L^p \to L^q$ Bounds, Positive-Kernel Reduction, and Riesz–Thorin -/

section Interpolation

variable {n : ℕ}

/-- Quantitative $L^p(\mathbb{H}^n) \to L^q(\mathbb{H}^n)$ bound $\|T_\mu f\|_q \le M \|f\|_p$
with explicit constant $M \in \mathbb{R}_{\ge 0}$. -/
def HasLpBoundWith (n : ℕ) (μ : Measure (HeisenbergGroup n)) (p q : ℝ≥0∞) (M : ℝ≥0) : Prop :=
  ∀ f : HeisenbergGroup n → ℂ, Measurable f → eLpNorm f p volume < ⊤ →
    eLpNorm (rightConv μ f) q volume ≤ (M : ℝ≥0∞) * eLpNorm f p volume

@[simp]
theorem hasLpBoundWith_iff {μ : Measure (HeisenbergGroup n)} {p q : ℝ≥0∞} {M : ℝ≥0} :
    HasLpBoundWith n μ p q M ↔
      ∀ f : HeisenbergGroup n → ℂ, Measurable f → eLpNorm f p volume < ⊤ →
        eLpNorm (rightConv μ f) q volume ≤ (M : ℝ≥0∞) * eLpNorm f p volume := by rfl

theorem hasLpBoundedness_iff_exists_hasLpBoundWith {μ : Measure (HeisenbergGroup n)}
    {p q : ℝ≥0∞} :
    HasLpBoundedness n μ p q ↔ ∃ M : ℝ≥0, HasLpBoundWith n μ p q M := by
  rw [hasLpBoundedness_iff]
  rfl

/-- Forget the explicit operator norm constant in `HasLpBoundWith` to obtain
`HasLpBoundedness`. -/
theorem HasLpBoundWith.hasLpBoundedness {μ : Measure (HeisenbergGroup n)} {p q : ℝ≥0∞}
    {M : ℝ≥0} (h : HasLpBoundWith n μ p q M) : HasLpBoundedness n μ p q :=
  hasLpBoundedness_iff_exists_hasLpBoundWith.mpr ⟨M, h⟩

/-- Monotonicity of `HasLpBoundWith` in the operator norm constant $M_1 \le M_2$. -/
theorem HasLpBoundWith.mono_const {μ : Measure (HeisenbergGroup n)} {p q : ℝ≥0∞}
    {M₁ M₂ : ℝ≥0} (hM : M₁ ≤ M₂) (h : HasLpBoundWith n μ p q M₁) :
    HasLpBoundWith n μ p q M₂ := fun f hf hfp ↦
  (h f hf hfp).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr hM) zero_le)

private lemma simpleFunc_norm_le_sup {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (s : SimpleFunc α E) (x : α) :
    ‖s x‖ ≤ (s.range.sup fun c ↦ ‖c‖₊ : ℝ≥0) := by
  exact_mod_cast Finset.le_sup (f := fun c ↦ ‖c‖₊) (s.mem_range_self x)

private lemma measurable_coe_simpleFunc_nnreal {α : Type*} [MeasurableSpace α]
    (s : SimpleFunc α ℝ≥0) : Measurable (fun x ↦ (s x : ℂ)) :=
  (NNReal.continuous_coe.measurable.comp s.measurable).complex_ofReal

private lemma rightConv_simpleFunc_nnreal_enorm {μ : Measure (HeisenbergGroup n)}
    [IsFiniteMeasureOnCompacts μ] (s : SimpleFunc (HeisenbergGroup n) ℝ≥0)
    {C : Set (HeisenbergGroup n)} (hC : IsCompact C) (hsupp : ∀ x, x ∉ C → s x = 0)
    (a : HeisenbergGroup n) :
    ‖rightConv μ (fun x ↦ (s x : ℂ)) a‖ₑ = ∫⁻ q', (s (a * q'⁻¹) : ℝ≥0∞) ∂μ := by
  let Sa : Set (HeisenbergGroup n) := (fun z : HeisenbergGroup n ↦ z⁻¹ * a) '' C
  have hSa_comp : IsCompact Sa := hC.image (by fun_prop)
  have : IsFiniteMeasure (μ.restrict Sa) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hSa_comp.measure_lt_top⟩
  let sR : HeisenbergGroup n → ℝ := fun x ↦ (s x : ℝ)
  have hsR_meas : Measurable sR := NNReal.continuous_coe.measurable.comp s.measurable
  have hint_res : IntegrableOn (fun q' ↦ sR (a * q'⁻¹)) Sa μ :=
    Integrable.of_bound
      (hsR_meas.comp ((measurable_const (a := a)).mul measurable_inv)).aestronglyMeasurable
      (s.range.sup id : ℝ≥0) (ae_of_all _ fun q' ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast Finset.le_sup (f := id) (s.mem_range_self _))
  have hint : Integrable (fun q' ↦ sR (a * q'⁻¹)) μ := by
    refine hint_res.integrable_of_forall_notMem_eq_zero fun q' hq' ↦ ?_
    have hnot : a * q'⁻¹ ∉ C := fun h ↦ hq' ⟨a * q'⁻¹, h, by simp [mul_assoc]⟩
    simp [sR, hsupp _ hnot]
  have hrc : rightConv μ (fun x ↦ (s x : ℂ)) a = ((∫ q', sR (a * q'⁻¹) ∂μ : ℝ) : ℂ) := by
    rw [rightConv_def]; exact integral_ofReal
  rw [hrc, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ NNReal.coe_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)]
  exact lintegral_congr fun q' ↦ ENNReal.ofReal_coe_nnreal

/-- Quantitative monotonicity of $L^p \to L^q$ bounds under $\mu_1 \le K \mu_2$: it suffices
to verify the $L^p \to L^q$ bound with constant $M$ for $\mu_2$ on compactly supported
nonnegative simple functions. -/
theorem HasLpBoundWith.mono_of_compact_simpleFunc
    {μ₁ μ₂ : Measure (HeisenbergGroup n)} [IsFiniteMeasureOnCompacts μ₂] [SigmaFinite μ₂]
    {K M : ℝ≥0} (hle : μ₁ ≤ (K : ℝ≥0∞) • μ₂) {p q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hB : ∀ (s : SimpleFunc (HeisenbergGroup n) ℝ≥0) (C : Set (HeisenbergGroup n)),
      IsCompact C → (∀ x, x ∉ C → s x = 0) →
        eLpNorm (fun x ↦ (s x : ℂ)) p volume < ⊤ →
          eLpNorm (rightConv μ₂ (fun x ↦ (s x : ℂ))) q volume ≤
            (M : ℝ≥0∞) * eLpNorm (fun x ↦ (s x : ℂ)) p volume) :
    HasLpBoundWith n μ₁ p q (K * M) := by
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
      rw [← congrArg HeisenbergGroup.x hux, ← congrArg HeisenbergGroup.t hux]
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
  intro f hf hfp
  let sN : ℕ → SimpleFunc (HeisenbergGroup n) ℝ≥0 := fun N ↦
    ((SimpleFunc.eapprox (fun z ↦ ‖f z‖ₑ) N).map ENNReal.toNNReal).restrict (box N)
  let g : ℕ → HeisenbergGroup n → ℂ := fun N x ↦ (sN N x : ℂ)
  have hg_meas (N : ℕ) : Measurable (g N) := measurable_coe_simpleFunc_nnreal (sN N)
  have hsN_coe (N : ℕ) (x : HeisenbergGroup n) :
      (sN N x : ℝ≥0∞) = (box N).indicator (SimpleFunc.eapprox (fun z ↦ ‖f z‖ₑ) N) x := by
    dsimp [sN]
    rw [SimpleFunc.restrict_apply _ (hbox_meas N)]
    by_cases hx : x ∈ box N
    · simp [hx, ENNReal.coe_toNNReal (SimpleFunc.eapprox_lt_top _ N x).ne]
    · simp [hx]
  have hg_enorm (N : ℕ) (x : HeisenbergGroup n) : ‖g N x‖ₑ = (sN N x : ℝ≥0∞) := by
    dsimp [g]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  have hg_enorm_le (N : ℕ) (x : HeisenbergGroup n) : ‖g N x‖ₑ ≤ ‖f x‖ₑ := by
    rw [hg_enorm, hsN_coe]
    by_cases hx : x ∈ box N
    · simp only [Set.indicator_of_mem hx]
      calc SimpleFunc.eapprox (fun z ↦ ‖f z‖ₑ) N x
          ≤ ⨆ m, SimpleFunc.eapprox (fun z ↦ ‖f z‖ₑ) m x :=
            le_iSup (fun m ↦ SimpleFunc.eapprox (fun z ↦ ‖f z‖ₑ) m x) N
        _ = ‖f x‖ₑ := SimpleFunc.iSup_eapprox_apply hf.eNorm x
    · simp [hx]
  have hg_mono : Monotone (fun N x ↦ ‖g N x‖ₑ) := fun N₁ N₂ hN x ↦ by
    dsimp only
    rw [hg_enorm, hg_enorm, hsN_coe, hsN_coe]
    by_cases hx₁ : x ∈ box N₁
    · simp only [Set.indicator_of_mem hx₁, Set.indicator_of_mem (hbox_mono hN hx₁)]
      exact SimpleFunc.monotone_eapprox _ hN x
    · simp [hx₁]
  have hg_tend (x : HeisenbergGroup n) :
      Tendsto (fun N : ℕ ↦ ‖g N x‖ₑ) atTop (𝓝 ‖f x‖ₑ) := by
    obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp (hbox_univ.symm ▸ Set.mem_univ x)
    refine (SimpleFunc.tendsto_eapprox hf.eNorm x).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [hg_enorm, hsN_coe, Set.indicator_of_mem (hbox_mono hN hN₀)]
  have hsN_supp (N : ℕ) (x : HeisenbergGroup n) (hx : x ∉ box N) : sN N x = 0 := by
    dsimp [sN]
    rw [SimpleFunc.restrict_apply _ (hbox_meas N), Set.indicator_of_notMem hx]
  have hg_bound (N : ℕ) : eLpNorm (rightConv μ₂ (g N)) q volume ≤ M * eLpNorm f p volume := by
    have hgp : eLpNorm (g N) p volume ≤ eLpNorm f p volume :=
      eLpNorm_mono_eNorm (hg_meas N).aestronglyMeasurable fun x ↦ hg_enorm_le N x
    exact (hB (sN N) (box N) (hbox_comp N) (hsN_supp N) (hgp.trans_lt hfp)).trans
      (mul_le_mul_of_nonneg_left hgp zero_le)
  have h_eq (N : ℕ) (a : HeisenbergGroup n) :
      ‖rightConv μ₂ (g N) a‖ₑ = ∫⁻ q', ‖g N (a * q'⁻¹)‖ₑ ∂μ₂ := by
    rw [rightConv_simpleFunc_nnreal_enorm (sN N) (hbox_comp N) (hsN_supp N) a]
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
        ≤ ∫⁻ q', ‖f (a * q'⁻¹)‖ₑ ∂μ₁ := by
          rw [rightConv_def]; exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ q', ‖f (a * q'⁻¹)‖ₑ ∂((K : ℝ≥0∞) • μ₂) := lintegral_mono' hle le_rfl
      _ = (K : ℝ≥0∞) * H a := by rw [lintegral_smul_measure, smul_eq_mul]
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [eLpNorm_exponent_top (measurable_rightConv hf).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hae : ∀ᵐ a ∂volume, ∀ N : ℕ, hN N a ≤ M * eLpNorm f p volume := by
      rw [ae_all_iff]
      intro N
      filter_upwards [ae_le_eLpNormEssSup (f := rightConv μ₂ (g N)) (μ := volume)] with a ha
      dsimp only [hN]
      rw [← h_eq N a]
      refine ha.trans ?_
      simpa [eLpNorm_exponent_top (measurable_rightConv (hg_meas N)).aestronglyMeasurable] using
        hg_bound N
    filter_upwards [hae] with a ha
    have hHa : H a ≤ M * eLpNorm f p volume := le_of_tendsto (hH_tend a) (Eventually.of_forall ha)
    calc ‖rightConv μ₁ f a‖ₑ
        ≤ (K : ℝ≥0∞) * H a := hpt a
      _ ≤ (K : ℝ≥0∞) * (M * eLpNorm f p volume) := mul_le_mul_of_nonneg_left hHa zero_le
      _ = (K * M : ℝ≥0) * eLpNorm f p volume := by rw [ENNReal.coe_mul, mul_assoc]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [eLpNorm_eq_eLpNorm' hq0 hqtop (measurable_rightConv hf).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have hhN_meas (N : ℕ) : Measurable (hN N) := by
      dsimp only [hN]
      simp_rw [← h_eq N]
      exact (measurable_rightConv (hg_meas N)).eNorm
    have hH_lint : ∫⁻ a, ((K : ℝ≥0∞) * H a) ^ q.toReal ≤
        ((K * M : ℝ≥0) * eLpNorm f p volume) ^ q.toReal := by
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
      have hbound_N : ∫⁻ a, (hN N a) ^ q.toReal ≤ (M * eLpNorm f p volume) ^ q.toReal := by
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
        _ ≤ (K : ℝ≥0∞) ^ q.toReal * (M * eLpNorm f p volume) ^ q.toReal :=
            mul_le_mul_of_nonneg_left hbound_N zero_le
        _ = ((K : ℝ≥0∞) * (M * eLpNorm f p volume)) ^ q.toReal :=
            (ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le).symm
        _ = ((K * M : ℝ≥0) * eLpNorm f p volume) ^ q.toReal := by
            rw [ENNReal.coe_mul, mul_assoc]
    have hpow : ∫⁻ a, ‖rightConv μ₁ f a‖ₑ ^ q.toReal ≤
        ((K * M : ℝ≥0) * eLpNorm f p volume) ^ q.toReal :=
      (lintegral_mono fun a ↦ ENNReal.rpow_le_rpow (hpt a) hq_pos.le).trans hH_lint
    calc (∫⁻ a, ‖rightConv μ₁ f a‖ₑ ^ q.toReal) ^ (1 / q.toReal)
        ≤ (((K * M : ℝ≥0) * eLpNorm f p volume) ^ q.toReal) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow hpow (by positivity)
      _ = (K * M : ℝ≥0) * eLpNorm f p volume := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

/-- Positive-kernel reduction on compactly supported simple functions: for any locally finite
$\sigma$-finite measure $\mu$ and $q \ne 0$, testing compactly supported nonnegative simple
functions suffices to establish `HasLpBoundWith n μ p q M`. -/
theorem HasLpBoundWith.of_compact_simpleFunc {μ : Measure (HeisenbergGroup n)}
    [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ] {p q : ℝ≥0∞} (hq0 : q ≠ 0) {M : ℝ≥0}
    (hB : ∀ (s : SimpleFunc (HeisenbergGroup n) ℝ≥0) (C : Set (HeisenbergGroup n)),
      IsCompact C → (∀ x, x ∉ C → s x = 0) →
        eLpNorm (fun x ↦ (s x : ℂ)) p volume < ⊤ →
          eLpNorm (rightConv μ (fun x ↦ (s x : ℂ))) q volume ≤
            (M : ℝ≥0∞) * eLpNorm (fun x ↦ (s x : ℂ)) p volume) :
    HasLpBoundWith n μ p q M := by
  have hle : μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) • μ := by simp
  simpa using HasLpBoundWith.mono_of_compact_simpleFunc hle hq0 hB

/-- Quantitative monotonicity of $L^p \to L^q$ bounds under measure domination
$\mu_1 \le K \mu_2$. -/
theorem HasLpBoundWith.mono_measure {μ₁ μ₂ : Measure (HeisenbergGroup n)}
    [IsFiniteMeasureOnCompacts μ₂] [SigmaFinite μ₂]
    {K M : ℝ≥0} (hle : μ₁ ≤ (K : ℝ≥0∞) • μ₂) {p q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hB : HasLpBoundWith n μ₂ p q M) : HasLpBoundWith n μ₁ p q (K * M) :=
  HasLpBoundWith.mono_of_compact_simpleFunc hle hq0 fun s _ _ _ hs ↦
    hB _ (measurable_coe_simpleFunc_nnreal s) hs

/-- Positive-kernel reduction: for any locally finite $\sigma$-finite measure $\mu$ and $q \ne 0$,
`HasLpBoundWith n μ p q M` holds if and only if it holds on all nonnegative simple functions. -/
theorem hasLpBoundWith_iff_simpleFunc {μ : Measure (HeisenbergGroup n)}
    [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ] {p q : ℝ≥0∞} (hq0 : q ≠ 0) {M : ℝ≥0} :
    HasLpBoundWith n μ p q M ↔
      ∀ s : SimpleFunc (HeisenbergGroup n) ℝ≥0,
        eLpNorm (fun x ↦ (s x : ℂ)) p volume < ⊤ →
          eLpNorm (rightConv μ (fun x ↦ (s x : ℂ))) q volume ≤
            (M : ℝ≥0∞) * eLpNorm (fun x ↦ (s x : ℂ)) p volume := by
  constructor
  · exact fun h s hs ↦ h _ (measurable_coe_simpleFunc_nnreal s) hs
  · intro hs
    exact HasLpBoundWith.of_compact_simpleFunc hq0 fun s _ _ _ hsp ↦ hs s hsp

private noncomputable def rightConvLinearMap (μ : Measure (HeisenbergGroup n)) [IsFiniteMeasure μ] :
    SimpleFunc (HeisenbergGroup n) ℂ →ₗ[ℂ] (HeisenbergGroup n →ₘ[volume] ℂ) where
  toFun u := AEEqFun.mk (rightConv μ u) (measurable_rightConv u.measurable).aestronglyMeasurable
  map_add' u v := by
    have hu (a : HeisenbergGroup n) : Integrable (fun w ↦ u (a * w⁻¹)) μ :=
      Integrable.of_bound (u.measurable.comp (by fun_prop)).aestronglyMeasurable
        (u.range.sup fun c ↦ ‖c‖₊ : ℝ≥0) (ae_of_all _ fun _ ↦ simpleFunc_norm_le_sup u _)
    have hv (a : HeisenbergGroup n) : Integrable (fun w ↦ v (a * w⁻¹)) μ :=
      Integrable.of_bound (v.measurable.comp (by fun_prop)).aestronglyMeasurable
        (v.range.sup fun c ↦ ‖c‖₊ : ℝ≥0) (ae_of_all _ fun _ ↦ simpleFunc_norm_le_sup v _)
    rw [AEEqFun.mk_add_mk]
    refine AEEqFun.mk_eq_mk.mpr (ae_of_all _ fun a ↦ ?_)
    simp only [Pi.add_apply, rightConv_def, FunLike.coe_add]
    exact integral_add (hu a) (hv a)
  map_smul' c u := by
    rw [RingHom.id_apply, AEEqFun.smul_mk]
    refine AEEqFun.mk_eq_mk.mpr (ae_of_all _ fun a ↦ ?_)
    simp only [Pi.smul_apply, rightConv_def, FunLike.coe_smul]
    exact integral_smul c fun w ↦ u (a * w⁻¹)

/-- Quantitative Riesz–Thorin interpolation for right convolution by a finite measure $\mu$. -/
theorem HasLpBoundWith.interpolate {μ : Measure (HeisenbergGroup n)} [IsFiniteMeasure μ]
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ≥0} (h₀ : HasLpBoundWith n μ p₀ q₀ M₀) (h₁ : HasLpBoundWith n μ p₁ q₁ M₁) :
    HasLpBoundWith n μ p q (M₀ ^ (1 - θ) * M₁ ^ θ) := by
  have hq1 : 1 ≤ q := TauCeti.one_le_of_inv_eq hq₀ hq₁ ⟨hθ.1.le, hθ.2.le⟩ hq
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  rw [hasLpBoundWith_iff_simpleFunc hq0]
  intro s hs
  let u : SimpleFunc (HeisenbergGroup n) ℂ := s.map fun r : ℝ≥0 ↦ (r : ℂ)
  have hu_coe : (u : HeisenbergGroup n → ℂ) = fun x ↦ (s x : ℂ) := rfl
  have hT_norm (r : ℝ≥0∞) (v : SimpleFunc (HeisenbergGroup n) ℂ) :
      eLpNorm (rightConvLinearMap μ v) r volume = eLpNorm (rightConv μ v) r volume :=
    eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
  have heps : ∀ ε : ℝ≥0, 0 < ε →
      eLpNorm (rightConv μ (fun x ↦ (s x : ℂ))) q volume ≤
        ↑((M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ) * eLpNorm (fun x ↦ (s x : ℂ)) p volume := by
    intro ε hε
    have hb₀ : ∀ v : SimpleFunc (HeisenbergGroup n) ℂ,
        eLpNorm (rightConvLinearMap μ v) q₀ volume ≤ (M₀ + ε : ℝ≥0) * eLpNorm v p₀ volume := by
      intro v
      rw [hT_norm]
      rcases lt_or_eq_of_le (le_top : eLpNorm v p₀ volume ≤ ⊤) with hlt | htop
      · exact h₀.mono_const (le_add_of_nonneg_right zero_le) v v.measurable hlt
      · rw [htop, ENNReal.mul_top
          (ENNReal.coe_ne_zero.mpr (add_pos_of_nonneg_of_pos zero_le hε).ne')]
        exact le_top
    have hb₁ : ∀ v : SimpleFunc (HeisenbergGroup n) ℂ,
        eLpNorm (rightConvLinearMap μ v) q₁ volume ≤ (M₁ + ε : ℝ≥0) * eLpNorm v p₁ volume := by
      intro v
      rw [hT_norm]
      rcases lt_or_eq_of_le (le_top : eLpNorm v p₁ volume ≤ ⊤) with hlt | htop
      · exact h₁.mono_const (le_add_of_nonneg_right zero_le) v v.measurable hlt
      · rw [htop, ENNReal.mul_top
          (ENNReal.coe_ne_zero.mpr (add_pos_of_nonneg_of_pos zero_le hε).ne')]
        exact le_top
    simpa [hT_norm, hu_coe] using
      TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm hq₀ hq₁ hθ hp hq hb₀ hb₁ u
  let εSeq : ℕ → ℝ≥0 := fun k ↦ 1 / (k + 1 : ℝ≥0)
  have hε_tend : Tendsto εSeq atTop (𝓝 (0 : ℝ≥0)) := by
    have hreal : Tendsto (fun k : ℕ ↦ (1 / (k + 1 : ℝ))) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact NNReal.tendsto_coe.mp (by simpa [εSeq] using hreal)
  have hc₀ : Tendsto (fun k : ℕ ↦ (M₀ + εSeq k) ^ (1 - θ)) atTop (𝓝 (M₀ ^ (1 - θ))) :=
    (NNReal.continuous_rpow_const (sub_nonneg.mpr hθ.2.le)).continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add hε_tend)
  have hc₁ : Tendsto (fun k : ℕ ↦ (M₁ + εSeq k) ^ θ) atTop (𝓝 (M₁ ^ θ)) :=
    (NNReal.continuous_rpow_const hθ.1.le).continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add hε_tend)
  have hcoe : Tendsto
      (fun k : ℕ ↦ (↑((M₀ + εSeq k) ^ (1 - θ) * (M₁ + εSeq k) ^ θ) : ℝ≥0∞) *
        eLpNorm (fun x ↦ (s x : ℂ)) p volume)
      atTop
      (𝓝 ((↑(M₀ ^ (1 - θ) * M₁ ^ θ) : ℝ≥0∞) * eLpNorm (fun x ↦ (s x : ℂ)) p volume)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.mpr (hc₀.mul hc₁)) (Or.inr hs.ne)
  exact ge_of_tendsto hcoe (Eventually.of_forall fun k ↦ heps (εSeq k) (by positivity))

/-- Diagonal quantitative $L^p \to L^p$ bound $\|T_\mu f\|_p \le \mu(\mathbb{H}^n) \|f\|_p$ for
every finite measure $\mu$ and $1 \le p \le \infty$. -/
theorem HasLpBoundWith.diag_of_isFiniteMeasure (μ : Measure (HeisenbergGroup n))
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasLpBoundWith n μ p p (μ Set.univ).toNNReal := by
  have h1 : HasLpBoundWith n μ 1 1 (μ Set.univ).toNNReal := by
    intro f hf _
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_rightConv hf).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]
    have hm : Measurable (Function.uncurry fun a q : HeisenbergGroup n ↦ ‖f (a * q⁻¹)‖ₑ) :=
      hf.eNorm.comp (continuous_fst.mul continuous_snd.inv).measurable
    calc ∫⁻ a, ‖rightConv μ f a‖ₑ ∂volume
        ≤ ∫⁻ a, ∫⁻ q, ‖f (a * q⁻¹)‖ₑ ∂μ ∂volume :=
          lintegral_mono fun a ↦ by rw [rightConv_def]; exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ q, ∫⁻ a, ‖f (a * q⁻¹)‖ₑ ∂volume ∂μ := lintegral_lintegral_swap hm.aemeasurable
      _ = ∫⁻ q, ∫⁻ a, ‖f a‖ₑ ∂volume ∂μ :=
          lintegral_congr fun q ↦ lintegral_mul_right_eq_self (fun a ↦ ‖f a‖ₑ) q⁻¹
      _ = μ Set.univ * ∫⁻ a, ‖f a‖ₑ ∂volume := by rw [lintegral_const, mul_comm]
  have htop : HasLpBoundWith n μ ⊤ ⊤ (μ Set.univ).toNNReal := by
    intro f hf _
    rw [eLpNorm_exponent_top (measurable_rightConv hf).aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable,
      ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    set B := essSup (fun y ↦ ‖f y‖ₑ) volume
    let N : Set (HeisenbergGroup n) := {y | B < ‖f y‖ₑ}
    have hN_meas : MeasurableSet N := measurableSet_lt measurable_const hf.eNorm
    have hN_vol : volume N = 0 := by
      have hae := ae_le_eLpNormEssSup (f := f) (μ := volume)
      rw [ae_iff] at hae
      convert hae using 2
      ext y
      simp only [N, B, Set.mem_ofPred_eq, eLpNormEssSup_eq_essSup_eNorm, not_le]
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
    have hae_a : ∀ᵐ a ∂volume, μ {q | a * q⁻¹ ∈ N} = 0 :=
      (lintegral_eq_zero_iff (by simp_rw [hind_eq]; exact hind_meas.lintegral_prod_right')).mp hswap
    filter_upwards [hae_a] with a ha
    have hae_q : ∀ᵐ q ∂μ, ‖f (a * q⁻¹)‖ₑ ≤ B := by
      rw [ae_iff]
      exact measure_mono_null (fun q hq ↦ by simpa [N] using lt_of_not_ge hq) ha
    calc ‖rightConv μ f a‖ₑ
        ≤ ∫⁻ q, ‖f (a * q⁻¹)‖ₑ ∂μ := by
          rw [rightConv_def]; exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ : HeisenbergGroup n, B ∂μ := lintegral_mono_ae hae_q
      _ = μ Set.univ * eLpNormEssSup f volume := by
          rw [lintegral_const, mul_comm, eLpNormEssSup_eq_essSup_eNorm]
  rcases eq_or_lt_of_le hp with rfl | hp1
  · exact h1
  rcases eq_or_lt_of_le (le_top : p ≤ ⊤) with rfl | hptop
  · exact htop
  let θ : ℝ := p⁻¹.toReal
  have hpinv_pos : 0 < p⁻¹ := ENNReal.inv_pos.mpr hptop.ne
  have hpinv_lt1 : p⁻¹ < 1 := by rw [← inv_one]; exact ENNReal.inv_lt_inv.mpr hp1
  have hpinv_ne_top : p⁻¹ ≠ ⊤ := (hpinv_lt1.trans_le le_top).ne
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_pos hpinv_pos.ne' hpinv_ne_top, ?_⟩
    have hlt := (ENNReal.toReal_lt_toReal hpinv_ne_top ENNReal.one_ne_top).mpr hpinv_lt1
    simpa [θ] using hlt
  have hpinv : p⁻¹ = ENNReal.ofReal (1 - θ) * (⊤ : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * (1 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, inv_one, mul_one]
    exact (ENNReal.ofReal_toReal hpinv_ne_top).symm
  have hpow : (μ Set.univ).toNNReal ^ (1 - θ) * (μ Set.univ).toNNReal ^ θ =
      (μ Set.univ).toNNReal := by
    rcases eq_zero_or_pos (μ Set.univ).toNNReal with h0 | hpos
    · rw [h0, NNReal.zero_rpow (sub_pos.mpr hθ.2).ne', zero_mul]
    · rw [← NNReal.rpow_add hpos.ne', sub_add_cancel, NNReal.rpow_one]
  simpa [hpow] using HasLpBoundWith.interpolate le_top le_rfl hθ hpinv hpinv htop h1

/-- **Riesz–Thorin convexity of the type set**: for every finite Borel measure $\mu$ on
$\mathbb{H}^n$, the type set $E_\mu \subseteq [0, 1]^2$ is convex. -/
theorem convex_typeSet (n : ℕ) (μ : Measure (HeisenbergGroup n)) [IsFiniteMeasure μ] :
    Convex ℝ (typeSet n μ) := by
  intro z₀ hz₀ z₁ hz₁ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [show b = 1 by linarith, hz₁]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [show a = 1 by linarith, hz₀]
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hb_Ioo : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb_pos, by linarith⟩
  rw [mem_typeSet_iff] at hz₀ hz₁ ⊢
  refine ⟨convex_Icc 0 1 hz₀.1 hz₁.1 ha hb hab, convex_Icc 0 1 hz₀.2.1 hz₁.2.1 ha hb hab, ?_⟩
  obtain ⟨M₀, hM₀⟩ := hasLpBoundedness_iff_exists_hasLpBoundWith.mp hz₀.2.2
  obtain ⟨M₁, hM₁⟩ := hasLpBoundedness_iff_exists_hasLpBoundWith.mp hz₁.2.2
  have hone {x : ℝ} (hx : x ≤ 1) : 1 ≤ (ENNReal.ofReal x)⁻¹ := by
    rw [← inv_one]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_one.mpr hx)
  have hinv {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) :
      ((ENNReal.ofReal ((1 - b) * x₀ + b * x₁))⁻¹)⁻¹ =
        ENNReal.ofReal (1 - b) * ((ENNReal.ofReal x₀)⁻¹)⁻¹ +
          ENNReal.ofReal b * ((ENNReal.ofReal x₁)⁻¹)⁻¹ := by
    rw [inv_inv, inv_inv, inv_inv, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  exact (HasLpBoundWith.interpolate (hone hz₀.2.1.2) (hone hz₁.2.1.2) hb_Ioo
    (hinv hz₀.1.1 hz₁.1.1) (hinv hz₀.2.1.1 hz₁.2.1.1) hM₀ hM₁).hasLpBoundedness

end Interpolation

/-! ### 2. Reflection / Adjoint Duality for $\nu_\gamma$ -/

section Duality

variable {n : ℕ}

/-- Pushforward of $\nu_\gamma$ under group inversion $(y, s) \mapsto (-y, -s)$ equals the
measure $\nu_\gamma$ associated to $(-A, y \mapsto \eta(-y))$. -/
theorem map_inv_nuGamma (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : Measurable η) (γ : ℝ) :
    Measure.map Inv.inv (nuGamma A η γ) = nuGamma (-A) (fun y ↦ η (-y)) γ := by
  have hη_neg : Measurable fun y : EuclideanSpace ℝ (Fin (2 * n)) ↦ η (-y) :=
    hη.comp measurable_neg
  ext E hE
  rw [Measure.map_apply continuous_inv.measurable hE,
    nuGamma_apply A hη γ (continuous_inv.measurable hE),
    nuGamma_apply (-A) hη_neg γ hE]
  have hinv_graph (y : EuclideanSpace ℝ (Fin (2 * n))) :
      (graphMap A (-y))⁻¹ = graphMap (-A) y := by
    ext
    · simp
    · simp [quadForm_def, Matrix.mulVec_neg, Matrix.neg_mulVec, dotProduct_neg]
  let F : EuclideanSpace ℝ (Fin (2 * n)) → ℝ≥0∞ := fun y ↦
    (Inv.inv ⁻¹' E).indicator 1 (graphMap A y) * ENNReal.ofReal (η y * ‖y‖ ^ (-γ))
  have hpres := (Measure.measurePreserving_neg
    (volume : Measure (EuclideanSpace ℝ (Fin (2 * n))))).lintegral_comp_emb
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin (2 * n)))).measurableEmbedding F
  change ∫⁻ y, F y = _
  rw [← hpres]
  refine lintegral_congr fun y ↦ ?_
  dsimp only [F]
  rw [norm_neg]
  congr 1
  classical
  simp [Set.indicator_apply, hinv_graph]

/-- Adjoint duality for right convolution by a finite measure $\mu$: an $L^p \to L^q$ bound with
constant $M$ for $\mathrm{inv}_* \mu$ implies an $L^{q'} \to L^{p'}$ bound with the same constant
$M$ for $\mu$. -/
theorem HasLpBoundWith.dual_inv {μ : Measure (HeisenbergGroup n)} [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {M : ℝ≥0}
    (h : HasLpBoundWith n (Measure.map Inv.inv μ) p q M) :
    HasLpBoundWith n μ q.conjExponent p.conjExponent M := by
  have hp_conj : (p.conjExponent).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent hp).symm
  have hq_conj : (q.conjExponent).HolderConjugate q :=
    (ENNReal.HolderConjugate.conjExponent hq).symm
  exact HasLpBoundWith.of_compact_simpleFunc hp_conj.ne_zero
    fun s C hC hsupp _ ↦ by
      let f : HeisenbergGroup n → ℂ := fun x ↦ (s x : ℂ)
      have hf_meas : Measurable f := measurable_coe_simpleFunc_nnreal s
      let B_s : ℝ := ((s.range.sup id : ℝ≥0) : ℝ)
      have hf_ind : ∀ x, ‖f x‖ ≤ C.indicator (fun _ ↦ B_s) x := by
        intro x
        by_cases hx : x ∈ C
        · simp only [f, B_s, Set.indicator_of_mem hx, Complex.norm_real,
            Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact_mod_cast Finset.le_sup (f := id) (s.mem_range_self x)
        · simp [f, hsupp x hx, hx]
      have hC_vol : (volume : Measure (HeisenbergGroup n)) C ≠ ⊤ := by
        have hK : IsCompact (HeisenbergGroup.homeomorphProd '' C) :=
          hC.image HeisenbergGroup.homeomorphProd.continuous
        have hpre : C ⊆ HeisenbergGroup.measurableEquivProd ⁻¹'
            (HeisenbergGroup.homeomorphProd '' C) := fun x hx ↦ ⟨x, hx, by simp⟩
        have hlt : (volume : Measure (HeisenbergGroup n)) C < ⊤ :=
          (measure_mono hpre).trans_lt
            ((HeisenbergGroup.measurableEquivProd_measurePreserving.measure_preimage
              hK.measurableSet.nullMeasurableSet).symm ▸ hK.measure_lt_top)
        exact hlt.ne
      have hf_p' : MemLp f p.conjExponent volume :=
        MemLp.mono' (memLp_indicator_const p.conjExponent hC.measurableSet.nullMeasurableSet B_s
          (Or.inr hC_vol)) hf_meas.aestronglyMeasurable (ae_of_all _ hf_ind)
      have hrc_mem : MemLp (rightConv μ f) p.conjExponent volume :=
        ((HasLpBoundWith.diag_of_isFiniteMeasure μ hp_conj.one_le) f hf_meas
          hf_p'.eLpNorm_lt_top).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top hf_p'.eLpNorm_lt_top)
      refine @MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le _ _ _ _ _ _ _ _ hp_conj _ hrc_mem _
        fun g hg ↦ ?_
      let G : HeisenbergGroup n → ℂ := fun x ↦ (‖g x‖ : ℂ)
      have hG_meas : Measurable G := g.measurable.norm.complex_ofReal
      have hG_lp : eLpNorm G p volume = eLpNorm g p volume :=
        eLpNorm_congr_norm_ae hG_meas.aestronglyMeasurable g.measurable.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by simp [G])
      have hG_rc (b : HeisenbergGroup n) :
          ‖rightConv (Measure.map Inv.inv μ) G b‖ₑ = ∫⁻ w, ‖g (b * w)‖ₑ ∂μ := by
        have hm1 : Measurable (fun u : HeisenbergGroup n ↦ G (b * u⁻¹)) :=
          hG_meas.comp ((measurable_const (a := b)).mul measurable_inv)
        rw [rightConv_def, integral_map continuous_inv.measurable.aemeasurable
          hm1.aestronglyMeasurable]
        have hpt_eq : (fun w : HeisenbergGroup n ↦ G (b * w⁻¹⁻¹)) =
            fun w ↦ ((‖g (b * w)‖ : ℝ) : ℂ) := by
          ext w; simp [G]
        have hint : Integrable (fun w : HeisenbergGroup n ↦ ‖g (b * w)‖) μ :=
          Integrable.of_bound (g.measurable.comp (by fun_prop)).norm.aestronglyMeasurable
            (g.range.sup fun c ↦ ‖c‖₊ : ℝ≥0) (ae_of_all _ fun _ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact simpleFunc_norm_le_sup g _)
        have hrc_real : ∫ w, ((‖g (b * w)‖ : ℝ) : ℂ) ∂μ =
            ((∫ w, ‖g (b * w)‖ ∂μ : ℝ) : ℂ) := integral_ofReal
        rw [hpt_eq, hrc_real, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]
        exact lintegral_congr fun w ↦ ofReal_norm (g (b * w))
      have hm_prod1 : Measurable (Function.uncurry fun a w : HeisenbergGroup n ↦
          ‖f (a * w⁻¹)‖ₑ * ‖g a‖ₑ) :=
        (hf_meas.eNorm.comp (continuous_fst.mul continuous_snd.inv).measurable).mul
          (g.measurable.eNorm.comp measurable_fst)
      have hm_prod2 : Measurable (Function.uncurry fun w b : HeisenbergGroup n ↦
          ‖f b‖ₑ * ‖g (b * w)‖ₑ) :=
        (hf_meas.eNorm.comp measurable_snd).mul
          (g.measurable.eNorm.comp (continuous_snd.mul continuous_fst).measurable)
      calc ‖∫ a, rightConv μ f a * g a ∂volume‖ₑ
          ≤ ∫⁻ a, ‖rightConv μ f a‖ₑ * ‖g a‖ₑ ∂volume := by
            refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun a ↦ ?_)
            rw [eNorm_mul]
        _ ≤ ∫⁻ a, (∫⁻ w, ‖f (a * w⁻¹)‖ₑ ∂μ) * ‖g a‖ₑ ∂volume :=
            lintegral_mono fun a ↦ mul_le_mul_of_nonneg_right
              (by rw [rightConv_def]; exact eNorm_integral_le_lintegral_eNorm _) zero_le
        _ = ∫⁻ a, ∫⁻ w, ‖f (a * w⁻¹)‖ₑ * ‖g a‖ₑ ∂μ ∂volume :=
            lintegral_congr fun a ↦ (lintegral_mul_const _
              (hf_meas.eNorm.comp ((measurable_const (a := a)).mul measurable_inv))).symm
        _ = ∫⁻ w, ∫⁻ a, ‖f (a * w⁻¹)‖ₑ * ‖g a‖ₑ ∂volume ∂μ :=
            lintegral_lintegral_swap hm_prod1.aemeasurable
        _ = ∫⁻ w, ∫⁻ b, ‖f b‖ₑ * ‖g (b * w)‖ₑ ∂volume ∂μ := by
            refine lintegral_congr fun w ↦ ?_
            simpa [mul_assoc] using
              (lintegral_mul_right_eq_self (fun a ↦ ‖f (a * w⁻¹)‖ₑ * ‖g a‖ₑ) w).symm
        _ = ∫⁻ b, ∫⁻ w, ‖f b‖ₑ * ‖g (b * w)‖ₑ ∂μ ∂volume :=
            lintegral_lintegral_swap hm_prod2.aemeasurable
        _ = ∫⁻ b, ‖f b‖ₑ * (∫⁻ w, ‖g (b * w)‖ₑ ∂μ) ∂volume :=
            lintegral_congr fun b ↦ lintegral_const_mul _
              (g.measurable.eNorm.comp ((measurable_const (a := b)).mul measurable_id))
        _ = ∫⁻ b, ‖f b * rightConv (Measure.map Inv.inv μ) G b‖ₑ ∂volume := by
            refine lintegral_congr fun b ↦ ?_
            rw [eNorm_mul, hG_rc b]
        _ ≤ eLpNorm (fun b ↦ f b * rightConv (Measure.map Inv.inv μ) G b) 1 volume :=
            lintegral_eNorm_le_eLpNorm_one
        _ ≤ eLpNorm f q.conjExponent volume *
              eLpNorm (rightConv (Measure.map Inv.inv μ) G) q volume := by
            have : q.conjExponent.HolderConjugate q := hq_conj
            simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := volume)
              (f := f) (g := rightConv (Measure.map Inv.inv μ) G)
              (p := q.conjExponent) (q := q) (r := 1) (· * ·) 1 continuous_mul
              (ae_of_all _ fun _ ↦ by simp) zero_lt_one
        _ ≤ eLpNorm f q.conjExponent volume * ((M : ℝ≥0∞) * eLpNorm g p volume) := by
            gcongr
            rw [← hG_lp]
            exact h G hG_meas (hG_lp.symm ▸ hg.eLpNorm_lt_top)
        _ = ((M : ℝ≥0∞) * eLpNorm f q.conjExponent volume) * eLpNorm g p volume := by ring

/-- Reflection/adjoint symmetry for `typeSet` of $\nu_\gamma$: if $(1/p, 1/q) \in
E_{\nu_\gamma(-A, \eta \circ (-\mathrm{id}))}$, then $(1 - 1/q, 1 - 1/p) \in
E_{\nu_\gamma(A, \eta)}$. -/
theorem mem_typeSet_nuGamma_dual (hn : 1 ≤ n) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 2 * n) {z : ℝ × ℝ}
    (hz : z ∈ typeSet n (nuGamma (-A) (fun y ↦ η (-y)) γ)) :
    (1 - z.2, 1 - z.1) ∈ typeSet n (nuGamma A η γ) := by
  have : IsFiniteMeasure (nuGamma A η γ) := isFiniteMeasure_nuGamma hn A hη hγ₀ hγ
  rw [mem_typeSet_iff] at hz ⊢
  refine ⟨⟨by linarith [hz.2.1.2], by linarith [hz.2.1.1]⟩,
    ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, ?_⟩
  rw [← map_inv_nuGamma A hη.measurable γ] at hz
  obtain ⟨M, hM⟩ := hasLpBoundedness_iff_exists_hasLpBoundWith.mp hz.2.2
  have hone {x : ℝ} (hx : x ≤ 1) : 1 ≤ (ENNReal.ofReal x)⁻¹ := by
    rw [← inv_one]; exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_one.mpr hx)
  have hconj {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ((ENNReal.ofReal x)⁻¹).conjExponent = (ENNReal.ofReal (1 - x))⁻¹ := by
    have : (ENNReal.ofReal x)⁻¹.HolderConjugate (ENNReal.ofReal (1 - x))⁻¹ := by
      refine ENNReal.HolderConjugate.inv_inv ?_
      rw [← ENNReal.ofReal_add hx.1 (sub_nonneg.mpr hx.2), add_sub_cancel, ENNReal.ofReal_one]
    exact ENNReal.HolderConjugate.conjExponent_eq
  rw [← hconj hz.2.1, ← hconj hz.1]
  exact (hM.dual_inv (hone hz.1.2) (hone hz.2.1.2)).hasLpBoundedness

end Duality

end Papers.arxiv_2001_06936
