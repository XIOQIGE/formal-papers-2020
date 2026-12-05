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

public import Papers.arxiv_2001_06936.MollifiedKernel

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Vertically Mollified Convolution Operator and Endpoint $L^1 \to L^\infty$ / $L^2 \to L^2$ Bounds

This module formalizes compact coordinate boxes `hBox n N` on $\mathbb{H}^n$, the vertically
mollified right-convolution operator `mollifiedRightConv` ($T_{w,\varepsilon,\mu}$), vertical
compact-support and $L^1$-slice bounds for $f * \mu$, the endpoint $L^1 \to L^\infty$ bound at
$\mathrm{Re}(w) = 1$, and the endpoint $L^2 \to L^2$ bound at $\mathrm{Re}(w) = -a_0 < 0$ via
partial vertical Plancherel, supporting Section 3 of Pablo Rocha, *"$L^p$-improving properties of
certain singular measures on the Heisenberg group"* (`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.hBox`, `Papers.arxiv_2001_06936.isCompact_hBox`,
  `Papers.arxiv_2001_06936.measurableSet_hBox`,
  `Papers.arxiv_2001_06936.isFiniteMeasure_volume_hBox`.
- `Papers.arxiv_2001_06936.mollifiedRightConv`,
  `Papers.arxiv_2001_06936.measurable_mollifiedRightConv`,
  `Papers.arxiv_2001_06936.rightConv_vertical_support_and_bound`.
- `Papers.arxiv_2001_06936.eLpNorm_mollifiedRightConv_top_le`,
  `Papers.arxiv_2001_06936.eLpNorm_mollifiedRightConv_two_le`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 3 (`L265–L297`): analytic family $T_{z,\varepsilon}$ and boundary estimates at
    $\mathrm{Re}(z) = 1$ and $\mathrm{Re}(z) = -a_0 < 0$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real FourierTransform SchwartzMap Matrix

namespace Papers.arxiv_2001_06936

section MollifiedRightConv

variable {n : ℕ}

/-- Compact coordinate box $\{p \in \mathbb{H}^n : \|p.x\| \le N,\ |p.t| \le N\}$. -/
def hBox (n N : ℕ) : Set (HeisenbergGroup n) :=
  {p : HeisenbergGroup n | ‖p.x‖ ≤ (N : ℝ) ∧ |p.t| ≤ (N : ℝ)}

@[simp] theorem mem_hBox_iff {n N : ℕ} {p : HeisenbergGroup n} :
    p ∈ hBox n N ↔ ‖p.x‖ ≤ (N : ℝ) ∧ |p.t| ≤ (N : ℝ) := Iff.rfl

/-- Compactness of `hBox n N`. -/
theorem isCompact_hBox (n N : ℕ) : IsCompact (hBox n N) := by
  have heq : hBox n N = HeisenbergGroup.homeomorphProd.symm ''
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) N ×ˢ Set.Icc (-(N : ℝ)) N) := by
    ext p; simp only [mem_hBox_iff, Set.mem_image, Set.mem_prod, Metric.mem_closedBall,
      dist_zero_right, Set.mem_Icc, HeisenbergGroup.homeomorphProd_symm_apply]
    exact ⟨fun ⟨hx, ht⟩ ↦ ⟨(p.x, p.t), ⟨hx, abs_le.mp ht⟩, by cases p; rfl⟩,
      fun ⟨_, ⟨hx, ht⟩, h⟩ ↦ h ▸ ⟨hx, abs_le.mpr ht⟩⟩
  rw [heq]; exact ((isCompact_closedBall 0 (N : ℝ)).prod isCompact_Icc).image
    HeisenbergGroup.homeomorphProd.symm.continuous

/-- Measurability of `hBox n N`. -/
theorem measurableSet_hBox (n N : ℕ) : MeasurableSet (hBox n N) :=
  (isCompact_hBox n N).measurableSet

/-- Monotonicity of `hBox n` in the radius parameter `N`. -/
theorem hBox_mono (n : ℕ) : Monotone (hBox n) := fun _ _ h _ hp ↦
  ⟨hp.1.trans (Nat.cast_le.mpr h), hp.2.trans (Nat.cast_le.mpr h)⟩

/-- Exhaustion of $\mathbb{H}^n$ by the compact boxes `hBox n N`. -/
theorem iUnion_hBox (n : ℕ) : ⋃ N : ℕ, hBox n N = Set.univ := by
  ext p; simp only [Set.mem_iUnion, mem_hBox_iff, Set.mem_univ, iff_true]
  obtain ⟨N, hN⟩ := exists_nat_ge (max ‖p.x‖ |p.t|)
  exact ⟨N, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN⟩

/-- Finite measure of `volume.restrict (hBox n N)` on `HeisenbergGroup n`. -/
theorem isFiniteMeasure_volume_hBox (n N : ℕ) :
    IsFiniteMeasure ((volume : Measure (HeisenbergGroup n)).restrict (hBox n N)) := by
  have hK : IsCompact (HeisenbergGroup.homeomorphProd '' hBox n N) :=
    (isCompact_hBox n N).image HeisenbergGroup.homeomorphProd.continuous
  have hpre : hBox n N ⊆ HeisenbergGroup.measurableEquivProd ⁻¹'
      (HeisenbergGroup.homeomorphProd '' hBox n N) := fun x hx ↦ ⟨x, hx, by simp⟩
  exact ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hpre).trans_lt
      ((HeisenbergGroup.measurableEquivProd_measurePreserving.measure_preimage
        hK.measurableSet.nullMeasurableSet).symm ▸ hK.measure_lt_top)⟩

/-- Integrability of a strongly measurable function bounded on `Icc (-R) R` and vanishing
outside. -/
theorem integrable_Icc_of_bound {E : Type*} [NormedAddCommGroup E]
    {R B : ℝ} {f : ℝ → E} (hf : StronglyMeasurable f) (hbnd : ∀ s ∈ Set.Icc (-R) R, ‖f s‖ ≤ B)
    (hvan : ∀ s : ℝ, R < |s| → f s = 0) : Integrable f volume :=
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-R) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  IntegrableOn.integrable_of_forall_notMem_eq_zero
    (Integrable.of_bound (μ := volume.restrict (Set.Icc (-R) R))
      (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) B
      (ae_restrict_of_forall_mem measurableSet_Icc hbnd))
    fun s hs ↦ hvan s (not_le.mp fun h ↦ hs (abs_le.mp h))

/-- Product Fubini decomposition of a Lebesgue integral over `HeisenbergGroup n`. -/
theorem lintegral_heisenberg_eq_prod {g : HeisenbergGroup n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : HeisenbergGroup n, g p =
      ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ t : ℝ, g ⟨x, t⟩ := by
  have hmp := HeisenbergGroup.measurableEquivProd_measurePreserving (n := n).symm
  rw [← hmp.lintegral_comp_emb HeisenbergGroup.measurableEquivProd.symm.measurableEmbedding g,
    Measure.volume_eq_prod]
  simp_rw [HeisenbergGroup.measurableEquivProd_symm_apply]
  exact lintegral_prod (fun p : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ↦ g ⟨p.1, p.2⟩)
    (hg.comp HeisenbergGroup.continuous_mk.measurable).aemeasurable

/-- Vertically mollified right-convolution operator
$(T_{w,\varepsilon,\mu} f)(x, t) = \int_{\mathbb{R}} (f * \mu)(x, s)\, K_{w,\varepsilon}(t - s)\,
ds$. -/
noncomputable def mollifiedRightConv (μ : Measure (HeisenbergGroup n)) {ε : ℝ} (hε : 0 < ε)
    (w : ℂ) (f : HeisenbergGroup n → ℂ) (p : HeisenbergGroup n) : ℂ :=
  ∫ s : ℝ, rightConv μ f ⟨p.x, s⟩ * homKer hε w (p.t - s)

theorem mollifiedRightConv_def (μ : Measure (HeisenbergGroup n)) {ε : ℝ} (hε : 0 < ε)
    (w : ℂ) (f : HeisenbergGroup n → ℂ) (p : HeisenbergGroup n) :
    mollifiedRightConv μ hε w f p =
      ∫ s : ℝ, rightConv μ f ⟨p.x, s⟩ * homKer hε w (p.t - s) := by rfl

@[simp] theorem mollifiedRightConv_apply (μ : Measure (HeisenbergGroup n)) {ε : ℝ} (hε : 0 < ε)
    (w : ℂ) (f : HeisenbergGroup n → ℂ) (p : HeisenbergGroup n) :
    mollifiedRightConv μ hε w f p =
      ∫ s : ℝ, rightConv μ f ⟨p.x, s⟩ * homKer hε w (p.t - s) := by rfl

/-- Any measure $\mu \le \mu_A$ on $\mathbb{H}^n$ is $\sigma$-finite. -/
theorem sigmaFinite_of_le_muA (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A) : SigmaFinite μ :=
  Measure.sigmaFinite_of_le (muA A) hμ

/-- Bounded measurable functions supported inside `hBox n N` are Lebesgue integrable on
$\mathbb{H}^n$. -/
theorem integrable_of_bounded_hBox {n N : ℕ} {f : HeisenbergGroup n → ℂ} (hf : Measurable f)
    (B : ℝ) (hf_bnd : ∀ p, ‖f p‖ ≤ B) (hf_supp : ∀ p, p ∉ hBox n N → f p = 0) :
    Integrable f volume :=
  have := isFiniteMeasure_volume_hBox n N
  IntegrableOn.integrable_of_forall_notMem_eq_zero
    (Integrable.of_bound (μ := (volume : Measure (HeisenbergGroup n)).restrict (hBox n N))
      (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) B (ae_of_all _ hf_bnd))
    hf_supp

/-- Measurability of the vertical slice $s \mapsto (f * \mu)(x, s)$. -/
theorem measurable_rc_slice {μ : Measure (HeisenbergGroup n)} [SFinite μ]
    {f : HeisenbergGroup n → ℂ} (hf : Measurable f) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    Measurable (fun s : ℝ ↦ rightConv μ f ⟨x, s⟩) :=
  (measurable_rightConv (μ := μ) hf).comp
    (HeisenbergGroup.continuous_mk.measurable.comp (measurable_const.prodMk measurable_id))

/-- Measurability of the vertical convolution integrand $s \mapsto (f * \mu)(x, s)
K_{w,\varepsilon}(t - s)$. -/
theorem measurable_rc_mul_homKer {μ : Measure (HeisenbergGroup n)} [SFinite μ] {ε : ℝ}
    (hε : 0 < ε) (w : ℂ) {f : HeisenbergGroup n → ℂ} (hf : Measurable f)
    (p : HeisenbergGroup n) :
    Measurable (fun s : ℝ ↦ rightConv μ f ⟨p.x, s⟩ * homKer hε w (p.t - s)) :=
  (measurable_rc_slice hf p.x).mul (((continuous_homKer hε).comp
    (continuous_const.prodMk (continuous_const.sub continuous_id))).measurable)

private lemma mu_ball_le_volume (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A) (ρ : ℝ) :
    μ {q : HeisenbergGroup n | ‖q.x‖ ≤ ρ} ≤
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) (Metric.closedBall 0 ρ) := by
  have hm : MeasurableSet {q : HeisenbergGroup n | ‖q.x‖ ≤ ρ} :=
    measurableSet_le HeisenbergGroup.measurable_x.norm measurable_const
  have h1 := (Measure.le_iff.1 hμ _ hm).trans_eq (muA_apply A hm)
  rwa [show graphMap A ⁻¹' {q : HeisenbergGroup n | ‖q.x‖ ≤ ρ} = Metric.closedBall 0 ρ by
    ext y; simp [Metric.mem_closedBall, dist_zero_right]] at h1

private lemma hBox_right_mul_inv {n N : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) (s : ℝ)
    {q : HeisenbergGroup n} (hq : ⟨x, s⟩ * q⁻¹ ∈ hBox n N) :
    ‖q.x‖ ≤ ‖x‖ + N ∧ |q.t - (s - symplecticForm n x q.x)| ≤ N := by
  rw [mem_hBox_iff, HeisenbergGroup.mul_x, HeisenbergGroup.mul_t, HeisenbergGroup.inv_x,
    HeisenbergGroup.inv_t, symplecticForm_neg_right] at hq
  refine ⟨?_, by rw [show q.t - (s - symplecticForm n x q.x) =
      -(s + -q.t + -symplecticForm n x q.x) by ring, abs_neg]; exact hq.2⟩
  have htri := norm_sub_le (x + -q.x) x
  rw [show x + -q.x - x = -q.x by abel, norm_neg] at htri; linarith [hq.1]

/-- Slicewise $\mu$-integrability of $q \mapsto f(\langle x, s\rangle q^{-1})$ for bounded
measurable functions supported in `hBox n N`. -/
theorem integrable_rightConv_slice (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {f : HeisenbergGroup n → ℂ} (hf : Measurable f) {N : ℕ} {B : ℝ}
    (hf_bnd : ∀ p, ‖f p‖ ≤ B) (hf_supp : ∀ p, p ∉ hBox n N → f p = 0)
    (x : EuclideanSpace ℝ (Fin (2 * n))) (s : ℝ) :
    Integrable (fun q : HeisenbergGroup n ↦ f (⟨x, s⟩ * q⁻¹)) μ := by
  let ρ : ℝ := ‖x‖ + N
  have : IsFiniteMeasure (μ.restrict {q : HeisenbergGroup n | ‖q.x‖ ≤ ρ}) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (mu_ball_le_volume A hμ ρ).trans_lt (isCompact_closedBall 0 ρ).measure_lt_top⟩
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero
    (Integrable.of_bound ((hf.comp ((measurable_const (a := (⟨x, s⟩ : HeisenbergGroup n))).mul
      measurable_inv)).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      B (ae_of_all _ fun q ↦ hf_bnd _))
    fun q hq ↦ hf_supp _ fun hbox ↦ hq (Set.mem_ofPred_eq.mpr (hBox_right_mul_inv x s hbox).1)

/-- Vertical compact support, uniform pointwise bound, slice integrability, and $L^1$-slice
control for `rightConv μ f` when $\mu \le \mu_A$ and $f$ is bounded and supported in
`hBox n N`. -/
theorem rightConv_vertical_support_and_bound
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {f : HeisenbergGroup n → ℂ} (hf : Measurable f) {N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hf_bnd : ∀ p, ‖f p‖ ≤ B) (hf_supp : ∀ p, p ∉ hBox n N → f p = 0) (M : ℕ) :
    ∃ R Brc : ℝ, 0 ≤ R ∧ 0 ≤ Brc ∧
      (∀ x : EuclideanSpace ℝ (Fin (2 * n)), ‖x‖ ≤ M →
        ∀ s : ℝ, R < |s| → rightConv μ f ⟨x, s⟩ = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin (2 * n)), ‖x‖ ≤ M →
        ∀ s : ℝ, ‖rightConv μ f ⟨x, s⟩‖ ≤ Brc) ∧
      (∀ x : EuclideanSpace ℝ (Fin (2 * n)),
        Integrable (fun s : ℝ ↦ rightConv μ f ⟨x, s⟩) volume) ∧
      (∀ x : EuclideanSpace ℝ (Fin (2 * n)),
        ∫ s : ℝ, ‖rightConv μ f ⟨x, s⟩‖ ≤ ∫ p : HeisenbergGroup n, ‖f p‖) := by
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  have hf_int_vol : Integrable f volume := integrable_of_bounded_hBox hf B hf_bnd hf_supp
  let LJ := (Matrix.toEuclideanLin (symplecticJ n)).toContinuousLinearMap
  let LA := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let R₀ : ℝ := (M : ℝ) + N
  let R : ℝ := ‖LA‖ * R₀ ^ 2 + ‖LJ‖ * M * R₀ + N
  let Brc : ℝ := B * ((volume : Measure (EuclideanSpace ℝ (Fin (2 * n))))
    (Metric.closedBall 0 R₀)).toReal
  have hsymp_le : ∀ x y : EuclideanSpace ℝ (Fin (2 * n)),
      |symplecticForm n x y| ≤ ‖LJ‖ * ‖x‖ * ‖y‖ := fun x y ↦ by
    rw [symplecticForm_def, show x.ofLp ⬝ᵥ (symplecticJ n *ᵥ y.ofLp) = inner ℝ x (LJ y) by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        show LJ y = WithLp.toLp 2 (symplecticJ n *ᵥ y.ofLp) from
          Matrix.toLpLin_apply 2 2 (symplecticJ n) y]]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (LJ.le_opNorm y) (norm_nonneg _)).trans_eq (by ring))
  have hquad_le : ∀ y : EuclideanSpace ℝ (Fin (2 * n)), |quadForm A y| ≤ ‖LA‖ * ‖y‖ ^ 2 :=
    fun y ↦ by
    rw [quadForm_def, show y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) = inner ℝ y (LA y) by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        show LA y = WithLp.toLp 2 (A *ᵥ y.ofLp) from Matrix.toLpLin_apply 2 2 A y]]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (LA.le_opNorm y) (norm_nonneg _)).trans_eq (by ring))
  have hbnd_x : ∀ x : EuclideanSpace ℝ (Fin (2 * n)), ∀ s : ℝ, ‖rightConv μ f ⟨x, s⟩‖ ≤
      B * ((volume : Measure (EuclideanSpace ℝ (Fin (2 * n))))
        (Metric.closedBall 0 (‖x‖ + N))).toReal := fun x s ↦ by
    let ρ : ℝ := ‖x‖ + N
    have hμ_ball := mu_ball_le_volume A hμ ρ
    have hmR : MeasurableSet {q : HeisenbergGroup n | ‖q.x‖ ≤ ρ} :=
      measurableSet_le HeisenbergGroup.measurable_x.norm measurable_const
    calc ‖rightConv μ f ⟨x, s⟩‖
        ≤ ∫ q : HeisenbergGroup n, ‖f (⟨x, s⟩ * q⁻¹)‖ ∂μ := by
          rw [rightConv_def]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ q : HeisenbergGroup n,
            {q : HeisenbergGroup n | ‖q.x‖ ≤ ρ}.indicator (fun _ ↦ B) q ∂μ :=
          integral_mono (integrable_rightConv_slice A hμ hf hf_bnd hf_supp x s).norm
            ((integrable_indicator_iff hmR).mpr
              (integrableOn_const (hμ_ball.trans_lt (isCompact_closedBall 0 ρ).measure_lt_top).ne))
            fun q ↦ by
              by_cases hq : ‖q.x‖ ≤ ρ
              · rw [Set.indicator_of_mem hq]; exact hf_bnd _
              · rw [Set.indicator_of_notMem hq, hf_supp _ fun hb ↦ hq (hBox_right_mul_inv x s hb).1,
                  norm_zero]
      _ = B * (μ {q : HeisenbergGroup n | ‖q.x‖ ≤ ρ}).toReal := by
          rw [integral_indicator hmR, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
            (isCompact_closedBall 0 ρ).measure_lt_top.ne hμ_ball) hB
  have hvanish_x : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      ∀ s : ℝ, ‖LA‖ * (‖x‖ + N) ^ 2 + ‖LJ‖ * ‖x‖ * (‖x‖ + N) + N < |s| →
        rightConv μ f ⟨x, s⟩ = 0 := fun x s hs ↦ by
    let ρ : ℝ := ‖x‖ + N
    have hm_set : MeasurableSet (graphMap A '' (Metric.closedBall 0 ρ)) := by
      rw [show graphMap A '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ρ) =
          {q : HeisenbergGroup n | ‖q.x‖ ≤ ρ ∧ q.t = quadForm A q.x} by
        ext q; constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨by simpa [Metric.mem_closedBall] using hy, by simp⟩
        · rintro ⟨hx, ht⟩; exact ⟨q.x, by simpa [Metric.mem_closedBall] using hx,
            HeisenbergGroup.ext (graphMap_x A q.x) ((graphMap_t A q.x).trans ht.symm)⟩]
      exact (measurableSet_le HeisenbergGroup.measurable_x.norm measurable_const).inter
        (measurableSet_eq_fun HeisenbergGroup.measurable_t
          ((contDiff_quadForm (m := 0) A).continuous.measurable.comp
            HeisenbergGroup.measurable_x))
    have hm_diff : MeasurableSet
        ({q : HeisenbergGroup n | ‖q.x‖ ≤ ρ} \ (graphMap A '' (Metric.closedBall 0 ρ))) :=
      (measurableSet_le HeisenbergGroup.measurable_x.norm measurable_const).diff hm_set
    have hnull : μ ({q : HeisenbergGroup n | ‖q.x‖ ≤ ρ} \
        (graphMap A '' (Metric.closedBall 0 ρ))) = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ _ ≤ muA A _ := Measure.le_iff.1 hμ _ hm_diff
        _ = volume (graphMap A ⁻¹' _) := muA_apply A hm_diff
        _ = volume (∅ : Set (EuclideanSpace ℝ (Fin (2 * n)))) := by
            congr 1; ext y; simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq,
              graphMap_x, Set.mem_image, Metric.mem_closedBall, dist_zero_right,
              Set.mem_empty_iff_false, iff_false, not_and, not_not]
            exact fun hy ↦ ⟨y, hy, rfl⟩
        _ = 0 := by simp
    rw [rightConv_def]; refine integral_eq_zero_of_ae ?_
    have hae : ∀ᵐ q ∂μ, ‖q.x‖ ≤ ρ → q ∈ graphMap A '' (Metric.closedBall 0 ρ) := by
      rw [ae_iff]; refine measure_mono_null (fun q hq ↦ ?_) hnull
      simpa only [not_imp, Set.mem_sdiff, Set.mem_ofPred_eq] using hq
    filter_upwards [hae] with q hq
    by_cases hbox : ⟨x, s⟩ * q⁻¹ ∈ hBox n N
    · obtain ⟨hqx, hqt⟩ := hBox_right_mul_inv x s hbox
      obtain ⟨y, hy, rfl⟩ := hq hqx
      have hqt' : |quadForm A y - (s - symplecticForm n x y)| ≤ N := by simpa using hqt
      have h1 : |s| ≤ |s - symplecticForm n x y| + |symplecticForm n x y| := by
        simpa [sub_add_cancel] using abs_add_le (s - symplecticForm n x y) (symplecticForm n x y)
      have h2 : |s - symplecticForm n x y| ≤
          |quadForm A y| + |quadForm A y - (s - symplecticForm n x y)| := by
        have hadd := abs_add_le (s - symplecticForm n x y - quadForm A y) (quadForm A y)
        rw [sub_add_cancel, abs_sub_comm (s - symplecticForm n x y)] at hadd; linarith
      have hyR : ‖y‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hqA := (hquad_le y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hyR 2) (norm_nonneg _))
      have hqJ := (hsymp_le x y).trans (mul_le_mul_of_nonneg_left hyR (by positivity))
      linarith
    · exact hf_supp _ hbox
  have hrc_int : ∀ x, Integrable (fun s : ℝ ↦ rightConv μ f ⟨x, s⟩) volume := fun x ↦
    integrable_Icc_of_bound (measurable_rc_slice (μ := μ) hf x).stronglyMeasurable
      (fun s _ ↦ hbnd_x x s) (hvanish_x x)
  have hrc_int_le : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      ∫ s : ℝ, ‖rightConv μ f ⟨x, s⟩‖ ≤ ∫ p : HeisenbergGroup n, ‖f p‖ := fun x ↦ by
    rw [integral_norm_eq_lintegral_eNorm (measurable_rc_slice (μ := μ) hf x).aestronglyMeasurable,
      integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
    refine ENNReal.toReal_mono hf_int_vol.2.ne ?_
    have hm_prod : Measurable (Function.uncurry fun (s : ℝ) (q : HeisenbergGroup n) ↦
        ‖f (⟨x, s⟩ * q⁻¹)‖ₑ) :=
      hf.eNorm.comp ((HeisenbergGroup.continuous_mk.measurable.comp
        (measurable_const.prodMk measurable_fst)).mul (measurable_inv.comp measurable_snd))
    calc ∫⁻ s : ℝ, ‖rightConv μ f ⟨x, s⟩‖ₑ
        ≤ ∫⁻ s : ℝ, ∫⁻ q : HeisenbergGroup n, ‖f (⟨x, s⟩ * q⁻¹)‖ₑ ∂μ :=
          lintegral_mono fun s ↦ by rw [rightConv_def]; exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ q : HeisenbergGroup n, ∫⁻ s : ℝ, ‖f (⟨x, s⟩ * q⁻¹)‖ₑ ∂volume ∂μ :=
          lintegral_lintegral_swap hm_prod.aemeasurable
      _ = ∫⁻ q : HeisenbergGroup n, ∫⁻ s : ℝ, ‖f ⟨x - q.x, s⟩‖ₑ ∂volume ∂μ := by
          refine lintegral_congr fun q ↦ ?_
          have hsub : ∀ s : ℝ, ⟨x, s⟩ * q⁻¹ =
              (⟨x - q.x, s - (q.t + symplecticForm n x q.x)⟩ : HeisenbergGroup n) := fun s ↦
            HeisenbergGroup.ext (by simp [sub_eq_add_neg])
              (by simp [HeisenbergGroup.mul_t, symplecticForm_neg_right, sub_eq_add_neg]; ring)
          simp_rw [hsub]
          exact lintegral_sub_right_eq_self (fun u : ℝ ↦ ‖f ⟨x - q.x, u⟩‖ₑ)
            (q.t + symplecticForm n x q.x)
      _ ≤ ∫⁻ q : HeisenbergGroup n, ∫⁻ s : ℝ, ‖f ⟨x - q.x, s⟩‖ₑ ∂volume ∂(muA A) :=
          lintegral_mono' hμ le_rfl
      _ = ∫⁻ y : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ s : ℝ, ‖f ⟨x - y, s⟩‖ₑ ∂volume := by
          have hm_sub : Measurable (Function.uncurry fun (p : HeisenbergGroup n) (s : ℝ) ↦
              ‖f ⟨x - p.x, s⟩‖ₑ) :=
            hf.eNorm.comp (HeisenbergGroup.continuous_mk.measurable.comp
              ((measurable_const.sub (HeisenbergGroup.measurable_x.comp measurable_fst)).prodMk
                measurable_snd))
          rw [lintegral_muA A hm_sub.lintegral_prod_right]; simp [graphMap_x]
      _ = ∫⁻ z : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ s : ℝ, ‖f ⟨z, s⟩‖ₑ ∂volume :=
          lintegral_sub_left_eq_self (fun z ↦ ∫⁻ s : ℝ, ‖f ⟨z, s⟩‖ₑ) x
      _ = ∫⁻ p : HeisenbergGroup n, ‖f p‖ₑ := (lintegral_heisenberg_eq_prod hf.eNorm).symm
  refine ⟨R, Brc, by positivity, by positivity, ?_, ?_, hrc_int, hrc_int_le⟩
  · intro x hx s hs
    have hle : ‖LA‖ * (‖x‖ + N) ^ 2 + ‖LJ‖ * ‖x‖ * (‖x‖ + N) + N ≤ R := by dsimp [R, R₀]; gcongr
    exact hvanish_x x s (hle.trans_lt hs)
  · intro x hx s
    exact (hbnd_x x s).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      (isCompact_closedBall 0 R₀).measure_lt_top.ne
      (measure_mono (Metric.closedBall_subset_closedBall (by linarith)))) hB)

/-- Measurability of `mollifiedRightConv μ hε w f`. -/
theorem measurable_mollifiedRightConv
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) (w : ℂ) {f : HeisenbergGroup n → ℂ} (hf : Measurable f) :
    Measurable (mollifiedRightConv μ hε w f) := by
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  exact (((measurable_rightConv (μ := μ) hf).comp (HeisenbergGroup.continuous_mk.measurable.comp
    ((HeisenbergGroup.measurable_x.comp measurable_fst).prodMk measurable_snd))).mul
    (((continuous_homKer hε).comp (continuous_const.prodMk continuous_id)).measurable.comp
      ((HeisenbergGroup.measurable_t.comp measurable_fst).sub measurable_snd))
    ).stronglyMeasurable.integral_prod_right'.measurable

/-- Endpoint $L^1 \to L^\infty$ bound for $T_{1 + ib, \varepsilon, \mu}$. -/
theorem eLpNorm_mollifiedRightConv_top_le
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) (b : ℝ) {f : HeisenbergGroup n → ℂ} (hf : Measurable f)
    {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (hf_bnd : ∀ p, ‖f p‖ ≤ B)
    (hf_supp : ∀ p, p ∉ hBox n N → f p = 0) :
    eLpNorm (mollifiedRightConv μ hε (1 + Complex.I * b) f) ⊤ volume ≤
      ENNReal.ofReal ‖homFactor (1 + Complex.I * b)‖ * eLpNorm f 1 volume := by
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  have hmeas := measurable_mollifiedRightConv A hμ hε (1 + Complex.I * b) hf
  have hf_int_vol : Integrable f volume := integrable_of_bounded_hBox hf B hf_bnd hf_supp
  obtain ⟨_, _, _, _, _, _, hrc_int_all, hrc_le_all⟩ :=
    rightConv_vertical_support_and_bound A hμ hf hB hf_bnd hf_supp 0
  rw [eLpNorm_exponent_top hmeas.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun p ↦ ?_)
  have hnorm_le : ∀ s : ℝ, ‖rightConv μ f ⟨p.x, s⟩ * homKer hε (1 + Complex.I * b) (p.t - s)‖ ≤
      ‖homFactor (1 + Complex.I * b)‖ * ‖rightConv μ f ⟨p.x, s⟩‖ := fun s ↦ by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_homKer_one_add_im_le hε b (p.t - s)) (norm_nonneg _)
  have hint_prod := ((hrc_int_all p.x).norm.const_mul ‖homFactor (1 + Complex.I * b)‖).mono'
    (measurable_rc_mul_homKer hε (1 + Complex.I * b) hf p).aestronglyMeasurable
    (ae_of_all _ hnorm_le)
  have h1 : (eLpNorm f 1 volume).toReal = ∫ q : HeisenbergGroup n, ‖f q‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  have hle : ‖mollifiedRightConv μ hε (1 + Complex.I * b) f p‖ ≤
      ‖homFactor (1 + Complex.I * b)‖ * (eLpNorm f 1 volume).toReal :=
    calc ‖mollifiedRightConv μ hε (1 + Complex.I * b) f p‖
        ≤ ∫ s : ℝ, ‖rightConv μ f ⟨p.x, s⟩ * homKer hε (1 + Complex.I * b) (p.t - s)‖ := by
          rw [mollifiedRightConv_def]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, ‖homFactor (1 + Complex.I * b)‖ * ‖rightConv μ f ⟨p.x, s⟩‖ :=
          integral_mono hint_prod.norm ((hrc_int_all p.x).norm.const_mul _) hnorm_le
      _ = ‖homFactor (1 + Complex.I * b)‖ * ∫ s : ℝ, ‖rightConv μ f ⟨p.x, s⟩‖ :=
          integral_const_mul _ _
      _ ≤ ‖homFactor (1 + Complex.I * b)‖ * ∫ q : HeisenbergGroup n, ‖f q‖ :=
          mul_le_mul_of_nonneg_left (hrc_le_all p.x) (norm_nonneg _)
      _ = _ := by rw [h1]
  have hne : eLpNorm f 1 volume ≠ ⊤ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]; exact hf_int_vol.2.ne
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

private lemma ae_ne_zero_vol : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp

/-- Endpoint $L^2 \to L^2$ bound for $T_{-a_0 + ib, \varepsilon, \mu}$ under the vertical-$L^2$
Fourier multiplier estimate. -/
theorem eLpNorm_mollifiedRightConv_two_le
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) {a₀ : ℝ} (ha₀ : 0 < a₀) (b : ℝ) {K : ℝ} (hK : 0 ≤ K)
    {f : HeisenbergGroup n → ℂ} (hf : Measurable f)
    {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (hf_bnd : ∀ p, ‖f p‖ ≤ B)
    (hf_supp : ∀ p, p ∉ hBox n N → f p = 0)
    (hvf : ∀ lam : ℝ, lam ≠ 0 →
      ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
        ‖verticalFourier (rightConv μ f) lam x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((K * |lam| ^ (-a₀)) ^ 2) *
            ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ‖verticalFourier f lam x‖ₑ ^ (2 : ℝ)) :
    eLpNorm (mollifiedRightConv μ hε (-a₀ + Complex.I * b) f) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * ‖homFactor (1 + a₀ - Complex.I * b)‖ * K) *
        eLpNorm f 2 volume := by
  let w : ℂ := -a₀ + Complex.I * b
  have hw_re : w.re < 1 := by simp [w]; linarith
  have hw_1_sub : 1 - w = 1 + a₀ - Complex.I * b := by dsimp [w]; ring
  have hw_re_neg : (-w).re = a₀ := by simp [w]
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  have hrc_meas : Measurable (rightConv μ f) := measurable_rightConv hf
  have hm_meas : Measurable (mollifiedRightConv μ hε w f) :=
    measurable_mollifiedRightConv A hμ hε w hf
  have hgauss_int : Integrable (fun ξ : ℝ ↦
      ((|ξ| : ℝ) : ℂ) ^ (-w) * Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ))) := by
    refine (integrable_rpow_abs_exp_neg_sq hε hw_re).mono'
      ((((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const (-w)).mul
        (Continuous.measurable (by fun_prop))).aestronglyMeasurable) ?_
    filter_upwards [ae_ne_zero_vol] with ξ hξ0
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hξ0), Complex.neg_re,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  have hgauss_sq : Integrable (fun ξ : ℝ ↦
      (|ξ| ^ a₀ * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) ^ 2) := by
    refine (integrable_rpow_abs_exp_neg_sq (ε := Real.sqrt 2 * ε) (by positivity)
      (a := -2 * a₀) (by linarith)).congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
      show -(-2 * a₀) = a₀ * 2 by ring, ← Real.rpow_natCast (|ξ| ^ a₀) 2,
      ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, ← Real.exp_nat_mul]; ring_nf
  obtain ⟨_, _, _, _, _, _, hrc_x_int_all, _⟩ :=
    rightConv_vertical_support_and_bound A hμ hf hB hf_bnd hf_supp 0
  have hfiber_l2 : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      ∫⁻ t : ℝ, ‖mollifiedRightConv μ hε w f ⟨x, t⟩‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (‖homFactor (1 - w)‖ ^ 2) *
          ∫⁻ lam : ℝ, ENNReal.ofReal ((|lam| ^ a₀) ^ 2) *
            ‖verticalFourier (rightConv μ f) lam x‖ₑ ^ (2 : ℝ) := fun x ↦ by
    have hrc_x_int := hrc_x_int_all x
    let g : ℝ → ℂ := fun u ↦ rightConv μ f ⟨x, u⟩
    let Mfun : ℝ → ℂ := fun ξ ↦ homFactor (1 - w) *
      (((|ξ| : ℝ) : ℂ) ^ (-w) * Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ))) *
      verticalFourier (rightConv μ f) ξ x
    have hvf_bnd : ∀ ξ : ℝ, ‖verticalFourier (rightConv μ f) ξ x‖ ≤ ∫ u : ℝ, ‖g u‖ := fun ξ ↦ by
      rw [verticalFourier_def]
      calc ‖∫ u : ℝ, g u * Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ))‖
          ≤ ∫ u : ℝ, ‖g u * Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ u : ℝ, ‖g u‖ := integral_congr_ae (ae_of_all _ fun u ↦ by
            dsimp only; rw [norm_mul, Complex.norm_exp]; simp)
    have hM_meas : AEStronglyMeasurable Mfun volume := by
      have h1 : Measurable (fun ξ : ℝ ↦ ((|ξ| : ℝ) : ℂ) ^ (-w) *
          Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ))) :=
        ((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const (-w)).mul
          (Continuous.measurable (by fun_prop))
      have h2 : Measurable (fun ξ : ℝ ↦ verticalFourier (rightConv μ f) ξ x) := by
        rw [show (fun ξ : ℝ ↦ verticalFourier (rightConv μ f) ξ x) = fun ξ : ℝ ↦
            ∫ u : ℝ, hrc_x_int.aestronglyMeasurable.mk g u *
              Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ)) from funext fun ξ ↦ by
          rw [verticalFourier_def]; refine integral_congr_ae ?_
          filter_upwards [hrc_x_int.aestronglyMeasurable.ae_eq_mk] with u hu; rw [hu]]
        have hk_s : StronglyMeasurable (Function.uncurry fun (ξ u : ℝ) ↦
            hrc_x_int.aestronglyMeasurable.mk g u *
              Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ))) :=
          (hrc_x_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
            measurable_snd).mul (Continuous.stronglyMeasurable (by fun_prop))
        exact hk_s.integral_prod_right'.measurable
      exact ((measurable_const.mul h1).mul h2).aestronglyMeasurable
    have hM_bnd : ∀ᵐ ξ ∂volume, ‖Mfun ξ‖ ≤
        (‖homFactor (1 - w)‖ * ∫ u : ℝ, ‖g u‖) *
          (|ξ| ^ a₀ * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) := by
      filter_upwards [ae_ne_zero_vol] with ξ hξ0
      have hgn : 0 ≤ ∫ u : ℝ, ‖g u‖ := integral_nonneg fun _ ↦ norm_nonneg _
      dsimp only [Mfun]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hξ0),
        hw_re_neg, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact (mul_le_mul_of_nonneg_left (hvf_bnd ξ) (by positivity)).trans_eq (by ring)
    have hM_int : Integrable Mfun volume := by
      refine (hgauss_int.norm.const_mul (‖homFactor (1 - w)‖ * ∫ u : ℝ, ‖g u‖)).mono' hM_meas ?_
      filter_upwards [hM_bnd, ae_ne_zero_vol] with ξ hξ hξ0
      refine hξ.trans_eq ?_; congr 1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hξ0), hw_re_neg,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    have hM_memLp : MemLp Mfun 2 volume :=
      (memLp_two_iff_integrable_sq_norm hM_meas).mpr
        ((hgauss_sq.const_mul ((‖homFactor (1 - w)‖ * ∫ u : ℝ, ‖g u‖) ^ 2)).mono'
          (hM_meas.norm.pow 2) (by
            filter_upwards [hM_bnd] with ξ hξ
            rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hξ 2))
    have hm_eq_bf : ∀ t : ℝ, mollifiedRightConv μ hε w f ⟨x, t⟩ =
        bochnerFourierInv Mfun t := fun t ↦ by
      rw [mollifiedRightConv_def]
      let H : ℝ → ℝ → ℂ := fun u ξ ↦
        g u * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * homFactor (1 - w) *
          (((|ξ| : ℝ) : ℂ) ^ (-w) * Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (ξ : ℂ) * ((t - u : ℝ) : ℂ))))
      have hH_meas : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) :=
        (hrc_x_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          ((measurable_const.mul (((((Complex.continuous_ofReal.comp
            continuous_abs).measurable.pow_const (-w)).comp measurable_snd).mul
            (Continuous.measurable (by fun_prop))).mul
            (Continuous.measurable (by fun_prop))))).aestronglyMeasurable
      have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
        refine (((hrc_x_int.norm.mul_const ‖homFactor (1 - w)‖).mul_const
          (Real.sqrt (2 * Real.pi))⁻¹).mul_prod hgauss_int.norm).mono' hH_meas
          (ae_of_all _ fun p ↦ ?_)
        dsimp only [Function.uncurry, H]
        rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mul, Complex.norm_exp,
          show (Complex.I * (p.2 : ℂ) * ((t - p.1 : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero,
          mul_one]
        exact le_of_eq (by ring)
      have hlhs : ∫ u : ℝ, ∫ ξ : ℝ, H u ξ = ∫ u : ℝ, g u * homKer hε w (t - u) :=
        integral_congr_ae (ae_of_all _ fun u ↦ by
          dsimp only [H]; rw [homKer_eq_fourierInv_of_re_lt_one hε hw_re (t - u),
            ← integral_const_mul, ← integral_const_mul]
          congr 1; ext ξ; push_cast; ring)
      have hrhs : ∫ ξ : ℝ, ∫ u : ℝ, H u ξ = bochnerFourierInv Mfun t := by
        rw [bochnerFourierInv_def, Module.finrank_self, Nat.cast_one,
          show (2 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ by
            rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity),
              ← Real.sqrt_eq_rpow],
          Complex.real_smul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only [H, Mfun]
        have hpull : (∫ u : ℝ, g u * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            homFactor (1 - w) * (((|ξ| : ℝ) : ℂ) ^ (-w) *
            Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (ξ : ℂ) * ((t - u : ℝ) : ℂ))))) =
            ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * homFactor (1 - w) *
              (((|ξ| : ℝ) : ℂ) ^ (-w) * Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
              verticalFourier (rightConv μ f) ξ x := by
          rw [verticalFourier_def, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          have hexp : Complex.exp (Complex.I * (ξ : ℂ) * ((t - u : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
                Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          dsimp only; rw [hexp]; ring
        have heq_exp : Complex.exp (((inner ℝ ξ t : ℝ) : ℂ) * Complex.I) =
            Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) := by
          rw [RCLike.inner_apply, conj_trivial]; congr 1; push_cast; ring
        rw [hpull, heq_exp, smul_eq_mul, Complex.ofReal_inv]; ring
      rw [← hlhs, integral_integral_swap hH_int, hrhs]
    have hbf_inv : eLpNorm (bochnerFourierInv Mfun) 2 volume =
        eLpNorm Mfun 2 volume := by
      rw [show bochnerFourierInv Mfun =
        fun t ↦ bochnerFourier Mfun (-t) from
          funext (bochnerFourierInv_eq_bochnerFourier_neg Mfun)]
      exact (eLpNorm_comp_measurePreserving
        (memLp_bochnerFourier_two hM_int hM_memLp).aestronglyMeasurable
        (Measure.measurePreserving_neg volume)).trans
          (eLpNorm_bochnerFourier_two_eq hM_int hM_memLp)
    have hpow := congrArg (fun u : ℝ≥0∞ ↦ u ^ (2 : ℝ))
      ((congrArg (fun f ↦ eLpNorm f 2 volume) (funext hm_eq_bf)).trans hbf_inv)
    have hslice_meas :
        AEStronglyMeasurable (fun t : ℝ ↦ mollifiedRightConv μ hε w f ⟨x, t⟩) volume :=
      (hm_meas.comp (HeisenbergGroup.continuous_mk.measurable.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' (μ := volume) (p := 2) (by norm_num) (by norm_num) hslice_meas,
      eLpNorm_eq_eLpNorm' (μ := volume) (p := 2) (by norm_num) (by norm_num)
        hM_memLp.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at hpow
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one] at hpow
    rw [hpow, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ne_zero_vol] with lam hlam0
    have hlp : 0 < |lam| := abs_pos.mpr hlam0
    have hpow_m : ‖((|lam| : ℝ) : ℂ) ^ (-w) *
        Complex.exp (-((ε ^ 2 * lam ^ 2 / 2 : ℝ) : ℂ))‖ₑ ≤ ENNReal.ofReal (|lam| ^ a₀) := by
      rw [← ofReal_norm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlp, hw_re_neg,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.rpow_nonneg hlp.le _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    have hM_enorm : ‖Mfun lam‖ₑ ≤ ‖homFactor (1 - w)‖ₑ * ENNReal.ofReal (|lam| ^ a₀) *
        ‖verticalFourier (rightConv μ f) lam x‖ₑ := by
      dsimp only [Mfun]; rw [eNorm_mul, eNorm_mul]; gcongr
    have hM_sq := ENNReal.rpow_le_rpow hM_enorm zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ofReal_norm (homFactor (1 - w)),
      ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg (homFactor (1 - w))),
      ← ENNReal.ofReal_pow (Real.rpow_nonneg hlp.le _)] at hM_sq
    simpa only [← ENNReal.rpow_two, mul_assoc] using hM_sq
  have hf_int_vol : Integrable f volume := integrable_of_bounded_hBox hf B hf_bnd hf_supp
  have hf_two_vol : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      (have := isFiniteMeasure_volume_hBox n N
      IntegrableOn.integrable_of_forall_notMem_eq_zero
        (Integrable.of_bound (μ := (volume : Measure (HeisenbergGroup n)).restrict (hBox n N))
          ((hf.norm.pow_const (2 : ℕ)).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
          (B ^ 2) (ae_of_all _ fun p ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _)
              (hf_bnd p) 2)) fun p hp ↦ by simp [hf_supp p hp])
  have hvf_m : Measurable (Function.uncurry fun (lam : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n))) ↦
      verticalFourier (rightConv μ f) lam x) := by
    have hk : Measurable (Function.uncurry fun (p : ℝ × EuclideanSpace ℝ (Fin (2 * n))) (t : ℝ) ↦
        rightConv μ f ⟨p.2, t⟩ * Complex.exp (-Complex.I * (p.1 : ℂ) * (t : ℂ))) :=
      (hrc_meas.comp (HeisenbergGroup.continuous_mk.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        (Complex.continuous_exp.measurable.comp ((measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_fst))).mul
          (Complex.continuous_ofReal.measurable.comp measurable_snd)))
    rw [show (Function.uncurry fun (lam : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n))) ↦
        verticalFourier (rightConv μ f) lam x) = fun p ↦ ∫ t : ℝ, rightConv μ f ⟨p.2, t⟩ *
          Complex.exp (-Complex.I * (p.1 : ℂ) * (t : ℂ)) from
      funext fun ⟨lam, x⟩ ↦ verticalFourier_def _ _ _]
    exact hk.stronglyMeasurable.integral_prod_right'.measurable
  have hswap_vf :
      (∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ∫⁻ lam : ℝ, ENNReal.ofReal ((|lam| ^ a₀) ^ 2) *
            ‖verticalFourier (rightConv μ f) lam x‖ₑ ^ (2 : ℝ)) =
        ∫⁻ lam : ℝ, ENNReal.ofReal ((|lam| ^ a₀) ^ 2) *
          ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
            ‖verticalFourier (rightConv μ f) lam x‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_lintegral_swap ((((ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.pow_const a₀).pow_const (2 : ℕ))).comp
      measurable_snd).mul ((hvf_m.comp measurable_swap).eNorm.pow_const 2)).aemeasurable)]
    exact lintegral_congr fun lam ↦ lintegral_const_mul _
      ((hvf_m.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2)
  have hlam_est : ∫⁻ lam : ℝ, ENNReal.ofReal ((|lam| ^ a₀) ^ 2) *
        ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ‖verticalFourier (rightConv μ f) lam x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (K ^ 2) * ∫⁻ lam : ℝ, ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ‖verticalFourier f lam x‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ne_zero_vol] with lam hlam0
    have hlp : 0 < |lam| := abs_pos.mpr hlam0
    have h1 := mul_le_mul_of_nonneg_left (hvf lam hlam0)
      (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((|lam| ^ a₀) ^ 2))
    have hcancel : ENNReal.ofReal ((|lam| ^ a₀) ^ 2) *
        ENNReal.ofReal ((K * |lam| ^ (-a₀)) ^ 2) = ENNReal.ofReal (K ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1
      calc (|lam| ^ a₀) ^ 2 * (K * |lam| ^ (-a₀)) ^ 2
          = K ^ 2 * (|lam| ^ a₀ * |lam| ^ (-a₀)) ^ 2 := by ring
        _ = K ^ 2 := by rw [← Real.rpow_add hlp, add_neg_cancel, Real.rpow_zero, one_pow, mul_one]
    rwa [← mul_assoc, hcancel] at h1
  have htotal_sq :
      ∫⁻ p : HeisenbergGroup n, ‖mollifiedRightConv μ hε w f p‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖homFactor (1 - w)‖ * K) ^ 2) *
          ∫⁻ p : HeisenbergGroup n, ‖f p‖ₑ ^ (2 : ℝ) :=
    calc ∫⁻ p : HeisenbergGroup n, ‖mollifiedRightConv μ hε w f p‖ₑ ^ (2 : ℝ)
        = ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
            ∫⁻ t : ℝ, ‖mollifiedRightConv μ hε w f ⟨x, t⟩‖ₑ ^ (2 : ℝ) :=
          lintegral_heisenberg_eq_prod (hm_meas.eNorm.pow_const 2)
      _ ≤ ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ENNReal.ofReal (‖homFactor (1 - w)‖ ^ 2) *
            ∫⁻ lam : ℝ, ENNReal.ofReal ((|lam| ^ a₀) ^ 2) *
              ‖verticalFourier (rightConv μ f) lam x‖ₑ ^ (2 : ℝ) := lintegral_mono hfiber_l2
      _ = ENNReal.ofReal (‖homFactor (1 - w)‖ ^ 2) *
            ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ lam : ℝ, ENNReal.ofReal ((|lam| ^ a₀) ^ 2) *
              ‖verticalFourier (rightConv μ f) lam x‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (‖homFactor (1 - w)‖ ^ 2) *
            ∫⁻ lam : ℝ, ENNReal.ofReal ((|lam| ^ a₀) ^ 2) *
              ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
                ‖verticalFourier (rightConv μ f) lam x‖ₑ ^ (2 : ℝ) := by rw [hswap_vf]
      _ ≤ ENNReal.ofReal (‖homFactor (1 - w)‖ ^ 2) *
            (ENNReal.ofReal (K ^ 2) * ∫⁻ lam : ℝ, ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
              ‖verticalFourier f lam x‖ₑ ^ (2 : ℝ)) := by gcongr
      _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖homFactor (1 - w)‖ * K) ^ 2) *
            (ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ lam : ℝ, ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
              ‖verticalFourier f lam x‖ₑ ^ (2 : ℝ)) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          have hpi : 2 * Real.pi ≠ 0 := by positivity
          field_simp [hpi]
      _ = _ := by rw [← lintegral_enorm_sq_verticalFourier hf hf_int_vol hf_two_vol]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm_meas.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  have hsq_rpow :
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖homFactor (1 - w)‖ * K) ^ 2) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * ‖homFactor (1 + a₀ - Complex.I * b)‖ * K) := by
    have hreal : ((Real.sqrt (2 * Real.pi) * ‖homFactor (1 - w)‖ * K) ^ 2) ^ (1 / (2 : ℝ)) =
        Real.sqrt (2 * Real.pi) * ‖homFactor (1 + a₀ - Complex.I * b)‖ * K := by
      rw [← Real.rpow_natCast (Real.sqrt (2 * Real.pi) * ‖homFactor (1 - w)‖ * K) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num [hw_1_sub]
    exact (ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      (congrArg ENNReal.ofReal hreal)
  simp only [ENNReal.toReal_ofNat]
  exact ((ENNReal.rpow_le_rpow htotal_sq (by positivity)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))).trans_eq (by rw [hsq_rpow])

end MollifiedRightConv

end Papers.arxiv_2001_06936
