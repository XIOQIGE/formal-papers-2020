module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovannni Samaey, 'A
   micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals II: indirect reconstruction', arXiv:2003.11962 (v1),
   https://arxiv.org/abs/2003.11962v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_11962.Precomputation

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extended-State-Space Indirect-Reconstruction mM-MCMC and Detailed Balance

This module formalizes under standard Lean axioms the extended-state-space formulation of
micro-macro Markov chain Monte Carlo (mM-MCMC) with indirect reconstruction from Section 4.1 and
Theorem 1(i) of `arXiv:2003.11962v1`:

1. **Extended stationary target distribution $\eta(x, z)$**:
   joint density `extendedTargetPDF`, scalar reaction-coordinate formula matching `\eqref{eq:eta}`,
   exact microscopic marginal `gibbsMeasure β V`, exact macroscopic marginal density
   $Z_V^{-1} N_\lambda(z)$, conditional decompositions $\eta(x, z) = \eta(z \mid x)\,\mu(x) =
   Z_V^{-1} N_\lambda(z)\,\nu_\lambda(x; z)$, and sharpness counterexamples for $n \ge 2$,
   $Z_V \ne 1$, and proper image subsets $H = \mathrm{range}\,\xi \subsetneq \mathbb{R}^n$.
2. **Modified microscopic acceptance probability $\alpha_{\mathrm{F}}$**:
   `extendedMicroAcceptProb` (`\eqref{eq:matchingacceptance}`), cancellation of both the
   microscopic Boltzmann weights and the sharp Gaussian factors via Christen–Fox delayed acceptance,
   and $\lambda \to \infty$ unit-acceptance consistency when $\bar{\mu}_0 = \mu_0$ (Remark 1).
3. **Extended transition kernel $\mathcal{K}_{\mathrm{mM}}^*$ and detailed balance**:
   `extendedAcceptedDensity`, `extendedRejectionProb`, `extendedMMKernel`
   (`\eqref{eq:matchingtransitionkernel}`), symmetric flux factorization, and Theorem 1(i)
   reversibility (`isReversible_extendedMMKernel`) and stationarity (`invariant_extendedMMKernel`).

## Main declarations

* `Papers.arxiv_2003_11962.extendedTargetPDF`,
  `Papers.arxiv_2003_11962.extendedTargetPDF_scalarReactionCoord`,
  `Papers.arxiv_2003_11962.extendedTargetPDF_eq_indirectNormConst_mul_indirectReconstructPDF`,
  `Papers.arxiv_2003_11962.extendedTargetMeasure`,
  `Papers.arxiv_2003_11962.isProbabilityMeasure_extendedTargetMeasure`,
  `Papers.arxiv_2003_11962.fst_extendedTargetMeasure`,
  `Papers.arxiv_2003_11962.snd_extendedTargetMeasure`.
* `Papers.arxiv_2003_11962.extendedMicroAcceptProb`,
  `Papers.arxiv_2003_11962.extendedMicroAcceptProb_toReal`,
  `Papers.arxiv_2003_11962.extendedMicroAcceptProb_boltzmann_cancel`,
  `Papers.arxiv_2003_11962.delayedAcceptanceProb_extendedTargetPDF_eq_extendedMicroAcceptProb`.
* `Papers.arxiv_2003_11962.extendedAcceptedDensity`,
  `Papers.arxiv_2003_11962.extendedRejectionProb`,
  `Papers.arxiv_2003_11962.extendedMMKernel`,
  `Papers.arxiv_2003_11962.isMarkovKernel_extendedMMKernel`,
  `Papers.arxiv_2003_11962.extendedAcceptedDensity_mul_extendedTargetPDF_eq`,
  `Papers.arxiv_2003_11962.isReversible_extendedMMKernel`,
  `Papers.arxiv_2003_11962.invariant_extendedMMKernel`.

## Source correspondence

* `main2.tex`, :
  * , ,
    , `\eqref{eq:matchingacceptance}` (lines 305–348):
    `extendedMicroAcceptProb`, `extendedMicroAcceptProb_toReal`,
    `extendedMicroAcceptProb_boltzmann_cancel`,
    `delayedAcceptanceProb_extendedTargetPDF_eq_extendedMicroAcceptProb`,
    `tendsto_extendedMicroAcceptProb_toReal_atTop`.
  * , `\eqref{eq:matchingtransitionkernel}`,
    `\eqref{eq:eta}`, Theorem 1(i) (, lines 391–445):
    `extendedTargetPDF`, `extendedTargetMeasure`, `fst_extendedTargetMeasure`,
    `snd_extendedTargetMeasure`, `extendedAcceptedDensity`, `extendedRejectionProb`,
    `extendedMMKernel`, `isMarkovKernel_extendedMMKernel`,
    `extendedAcceptedDensity_mul_extendedTargetPDF_eq`,
    `isReversible_extendedMMKernel`, `invariant_extendedMMKernel`.

## Formalization Notes

* In `\eqref{eq:eta}` (`main2.tex`, line 407, `arXiv:2003.11962v1`),
  $\eta(x, z)$ is written with the one-dimensional prefactor $\sqrt{\beta \lambda / (2\pi)}$ and
  scalar square $(z - \xi(x))^2$ on $\mathbb{R}^d \times H$ ($H = \mathrm{range}\,\xi$), and line
  425 writes the $z$-marginal as $\eta(z) = N_\lambda(z)$:
  1. For reaction-coordinate dimension $n \ge 2$ (, line 120, and
     `\eqref{eq:constrainedinvariant}`, line 216), the normalized factor is
     $(\beta \lambda / (2\pi))^{n/2} \exp(-(\beta \lambda / 2)\lVert z - \xi(x)\rVert^2)\,\mu(x)$
     (`extendedTargetPDF`); retaining $\sqrt{\beta \lambda / (2\pi)}$ fails unit normalization at
     $n = 2$ (`integral_paperScalarPrefactorEta_ne_one_dim2`).
  2. Because $\int_{\mathbb{R}^n} N_\lambda(z)\,\mathrm{d}z = Z_V$
     (`integral_indirectNormConst_eq_partitionFunction`), the normalized $z$-marginal density of
     $\eta$ is $Z_V^{-1} N_\lambda(z)$ (`snd_extendedTargetMeasure`), which differs from
     $N_\lambda(z)$ whenever $Z_V \ne 1$ (`indirectNormConst_ne_marginalZ_harmonic`).
  3. When $H = \mathrm{range}\,\xi \subsetneq \mathbb{R}^n$ has $\mathrm{volume}(H^c) > 0$ (e.g.,
     $\xi(x) = \lVert x\rVert^2$ with $H = [0, \infty)$), restricting $z$ to $H$ makes
     $\int_{\mathbb{R}^d \times H} \eta(x, z)\,\mathrm{d}x\,\mathrm{d}z < 1$
     (`setIntegral_extendedTargetPDF_range_lt_one_sq`). Formulating the extended chain on the full
     ambient space $\mathbb{R}^d \times \mathbb{R}^n$ preserves unit normalization and exact
     microscopic marginal $\mu$ for every measurable $\xi : \mathbb{R}^d \to \mathbb{R}^n$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2003_11962

/-! ### Part 1: Extended Target Distribution $\eta(x, z)$ and Marginal Decompositions -/

section ExtendedTarget

variable {d n : ℕ}

/-- Joint stationary probability density $\eta(x, z) = \bigl(\frac{\lambda \beta}{2\pi}\bigr)^{n/2}
\exp\bigl(-\frac{\lambda \beta}{2}\lVert \xi(x) - z \rVert^2\bigr)\,\mu(x)$ on the extended state
space $\mathbb{R}^d \times \mathbb{R}^n$. -/
def extendedTargetPDF (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  gaussianReactionKernelPDF n β lam (ξ w.1) w.2 * gibbsPDF β V w.1

/-- Definitional unfolding of `extendedTargetPDF`. -/
theorem extendedTargetPDF_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    extendedTargetPDF β V ξ lam =
      fun w ↦ gaussianReactionKernelPDF n β lam (ξ w.1) w.2 * gibbsPDF β V w.1 := by rfl

/-- Pointwise evaluation of `extendedTargetPDF`. -/
@[simp, grind =] theorem extendedTargetPDF_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    extendedTargetPDF β V ξ lam w =
      gaussianReactionKernelPDF n β lam (ξ w.1) w.2 * gibbsPDF β V w.1 := by rfl

/-- For a scalar reaction coordinate $\xi = \mathrm{scalarReactionCoord}\;\xi_0$ ($n = 1$),
`extendedTargetPDF` simplifies to the one-dimensional formula
$\sqrt{\frac{\beta \lambda}{2\pi}} \exp\bigl(-\frac{\beta \lambda}{2}(z_0 - \xi_0(x))^2\bigr)
\mu(x)$. -/
theorem extendedTargetPDF_scalarReactionCoord (β lam : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (z₀ : ℝ) :
    extendedTargetPDF β V (scalarReactionCoord ξ₀) lam (x, EuclideanSpace.single 0 z₀) =
      √(β * lam / (2 * Real.pi)) *
        Real.exp (-(β * lam / 2) * (z₀ - ξ₀ x) ^ 2) * gibbsPDF β V x := by
  rw [extendedTargetPDF_apply, gaussianReactionKernelPDF_apply, Nat.cast_one, ← Real.sqrt_eq_rpow,
    scalarReactionCoord_apply, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  have hcomm : lam * β = β * lam := mul_comm lam β
  have hsq : (ξ₀ x - z₀) ^ 2 = (z₀ - ξ₀ x) ^ 2 := by ring
  rw [hcomm, hsq, mul_assoc]

/-- Strict positivity of `extendedTargetPDF` everywhere on $\mathbb{R}^d \times \mathbb{R}^n$ when
$\beta > 0$, $\lambda > 0$, and `boltzmannWeight β V` is integrable. -/
theorem extendedTargetPDF_pos {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hInt : Integrable (boltzmannWeight β V) volume)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    0 < extendedTargetPDF β V ξ lam w :=
  mul_pos (gaussianReactionKernelPDF_pos hβ hlam (ξ w.1) w.2) (gibbsPDF_pos hInt w.1)

/-- Nonnegativity of `extendedTargetPDF` when $\beta \lambda \ge 0$. -/
theorem extendedTargetPDF_nonneg {β lam : ℝ} (hβlam : 0 ≤ β * lam)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    0 ≤ extendedTargetPDF β V ξ lam w :=
  mul_nonneg (gaussianReactionKernelPDF_nonneg (mul_comm β lam ▸ hβlam) (ξ w.1) w.2)
    (gibbsPDF_nonneg β V w.1)

/-- Joint Borel measurability of `extendedTargetPDF` when $V$ and $\xi$ are measurable. -/
theorem measurable_extendedTargetPDF {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ) :
    Measurable (extendedTargetPDF β V ξ lam) :=
  ((measurable_uncurry_gaussianReactionKernelPDF n β lam).comp
    ((hξ.comp measurable_fst).prodMk measurable_snd)).mul
    ((measurable_gibbsPDF β hV).comp measurable_fst)

/-- Macroscopic-conditional factorization $\eta(x, z) = Z_V^{-1} N_\lambda(z)\,\nu_\lambda(x; z)$
for $\beta > 0$, $\lambda > 0$, measurable $V, \xi$, and integrable `boltzmannWeight β V`. -/
theorem extendedTargetPDF_eq_indirectNormConst_mul_indirectReconstructPDF {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin n)) :
    extendedTargetPDF β V ξ lam (x, z) =
      (partitionFunction β V)⁻¹ * indirectNormConst β V ξ lam z *
        indirectReconstructPDF β V ξ lam z x := by
  have hN : indirectNormConst β V ξ lam z ≠ 0 :=
    (indirectNormConst_pos hβ hlam hV hξ hInt z).ne'
  rw [extendedTargetPDF_apply, gibbsPDF_apply, indirectReconstructPDF_apply]
  calc gaussianReactionKernelPDF n β lam (ξ x) z *
          ((partitionFunction β V)⁻¹ * boltzmannWeight β V x)
      = (partitionFunction β V)⁻¹ *
          (indirectNormConst β V ξ lam z * (indirectNormConst β V ξ lam z)⁻¹) *
          (gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x) := by
        rw [mul_inv_cancel₀ hN]; ring
    _ = _ := by ring

/-- Integrating `extendedTargetPDF` over $z \in \mathbb{R}^n$ recovers the microscopic Gibbs
density `gibbsPDF β V x`. -/
theorem integral_extendedTargetPDF_snd {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z, extendedTargetPDF β V ξ lam (x, z) = gibbsPDF β V x := by
  simp_rw [extendedTargetPDF_apply]
  rw [integral_mul_const, integral_gaussianReactionKernelPDF_right hβ hlam (ξ x), one_mul]

/-- Integrating `extendedTargetPDF` over $x \in \mathbb{R}^d$ yields the normalized Weierstrass
marginal density $Z_V^{-1} N_\lambda(z)$. -/
theorem integral_extendedTargetPDF_fst (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∫ x, extendedTargetPDF β V ξ lam (x, z) =
      (partitionFunction β V)⁻¹ * indirectNormConst β V ξ lam z := by
  have hrew : (fun x ↦ extendedTargetPDF β V ξ lam (x, z)) =
      fun x ↦ (partitionFunction β V)⁻¹ *
        (gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x) := by
    ext x; rw [extendedTargetPDF_apply, gibbsPDF_apply]; ring
  rw [hrew, integral_const_mul, indirectNormConst_apply]

/-- Joint integrability and unit normalization of `extendedTargetPDF` on
$\mathbb{R}^d \times \mathbb{R}^n$. -/
theorem integrable_and_lintegral_extendedTargetPDF {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    Integrable (extendedTargetPDF β V ξ lam) (volume.prod volume) ∧
      ∫⁻ w, ENNReal.ofReal (extendedTargetPDF β V ξ lam w) ∂(volume.prod volume) = 1 := by
  have hm := measurable_extendedTargetPDF (β := β) (lam := lam) hV hξ
  have hl : ∫⁻ w, ENNReal.ofReal (extendedTargetPDF β V ξ lam w) ∂(volume.prod volume) = 1 := by
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    have hinner (x : EuclideanSpace ℝ (Fin d)) :
        ∫⁻ z, ENNReal.ofReal (extendedTargetPDF β V ξ lam (x, z)) =
          ENNReal.ofReal (gibbsPDF β V x) := by
      have hg_int : Integrable (fun z ↦ gaussianReactionKernelPDF n β lam (ξ x) z) volume := by
        simp_rw [gaussianReactionKernelPDF_symm n β lam (ξ x)]
        exact integrable_gaussianReactionKernelPDF_left hβ hlam (ξ x)
      have hz_int : Integrable (fun z ↦ extendedTargetPDF β V ξ lam (x, z)) volume := by
        simp_rw [extendedTargetPDF_apply]
        exact hg_int.mul_const (gibbsPDF β V x)
      rw [← ofReal_integral_eq_lintegral_ofReal hz_int
        (ae_of_all _ fun z ↦ extendedTargetPDF_nonneg (mul_pos hβ hlam).le V ξ (x, z)),
        integral_extendedTargetPDF_snd hβ hlam V ξ x]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gibbsPDF hInt)
      (ae_of_all _ (gibbsPDF_nonneg β V)), integral_gibbsPDF_eq_one hInt, ENNReal.ofReal_one]
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (extendedTargetPDF_nonneg (mul_pos hβ hlam).le V ξ))).mpr
    (hl ▸ ENNReal.one_lt_top)⟩, hl⟩

/-- Stationary probability measure $\eta$ on the extended state space
$\mathbb{R}^d \times \mathbb{R}^n$, defined by density `extendedTargetPDF` with respect to product
Lebesgue measure. -/
def extendedTargetMeasure (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :=
  (volume.prod volume).withDensity (fun w ↦ ENNReal.ofReal (extendedTargetPDF β V ξ lam w))

/-- Definitional unfolding of `extendedTargetMeasure`. -/
theorem extendedTargetMeasure_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    extendedTargetMeasure β V ξ lam =
      (volume.prod volume).withDensity
        (fun w ↦ ENNReal.ofReal (extendedTargetPDF β V ξ lam w)) := by rfl

/-- `extendedTargetMeasure` is a probability measure whenever $\beta > 0$, $\lambda > 0$, $V$ and
$\xi$ are measurable, and `boltzmannWeight β V` is integrable. -/
theorem isProbabilityMeasure_extendedTargetMeasure {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    IsProbabilityMeasure (extendedTargetMeasure β V ξ lam) := by
  refine ⟨?_⟩
  rw [extendedTargetMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (integrable_and_lintegral_extendedTargetPDF hβ hlam hV hξ hInt).2

/-- Identification of `extendedTargetMeasure` with `ProbabilityTheory.normalizedDensityMeasure` on
`volume.prod volume`. -/
theorem extendedTargetMeasure_eq_normalizedDensityMeasure {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    extendedTargetMeasure β V ξ lam =
      ProbabilityTheory.normalizedDensityMeasure (volume.prod volume)
        (fun w ↦ ENNReal.ofReal (extendedTargetPDF β V ξ lam w)) := by
  rw [ProbabilityTheory.normalizedDensityMeasure_def,
    (integrable_and_lintegral_extendedTargetPDF hβ hlam hV hξ hInt).2, inv_one, one_smul,
    extendedTargetMeasure_def]

/-- Exact microscopic marginal identity: projecting `extendedTargetMeasure β V ξ lam` onto the
first coordinate recovers `gibbsMeasure β V`. -/
theorem fst_extendedTargetMeasure {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    (extendedTargetMeasure β V ξ lam).map Prod.fst = gibbsMeasure β V := by
  have hm := (measurable_extendedTargetPDF (β := β) (lam := lam) hV hξ).ennreal_ofReal
  ext S hS
  rw [Measure.map_apply measurable_fst hS, extendedTargetMeasure_def,
    withDensity_apply _ (hS.preimage measurable_fst), gibbsMeasure_eq_withDensity_gibbsPDF hV hInt,
    withDensity_apply _ hS, ← lintegral_indicator (hS.preimage measurable_fst),
    lintegral_prod _ (hm.indicator (hS.preimage measurable_fst)).aemeasurable,
    ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · have hpre : ∀ z : EuclideanSpace ℝ (Fin n), (x, z) ∈ Prod.fst ⁻¹' S := fun _ ↦ hx
    simp_rw [indicator_of_mem (hpre _), indicator_of_mem hx]
    have hg_int : Integrable (fun z ↦ gaussianReactionKernelPDF n β lam (ξ x) z) volume := by
      simp_rw [gaussianReactionKernelPDF_symm n β lam (ξ x)]
      exact integrable_gaussianReactionKernelPDF_left hβ hlam (ξ x)
    have hz_int : Integrable (fun z ↦ extendedTargetPDF β V ξ lam (x, z)) volume := by
      simp_rw [extendedTargetPDF_apply]
      exact hg_int.mul_const (gibbsPDF β V x)
    rw [← ofReal_integral_eq_lintegral_ofReal hz_int
      (ae_of_all _ fun z ↦ extendedTargetPDF_nonneg (mul_pos hβ hlam).le V ξ (x, z)),
      integral_extendedTargetPDF_snd hβ hlam V ξ x]
  · have hpre : ∀ z : EuclideanSpace ℝ (Fin n), (x, z) ∉ Prod.fst ⁻¹' S := fun _ h ↦ hx h
    simp [hx, hpre]

/-- Exact macroscopic marginal identity: projecting `extendedTargetMeasure β V ξ lam` onto the
second coordinate yields the normalized Weierstrass density $Z_V^{-1} N_\lambda(z)$. -/
theorem snd_extendedTargetMeasure {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    (extendedTargetMeasure β V ξ lam).map Prod.snd =
      volume.withDensity
        (fun z ↦ ENNReal.ofReal ((partitionFunction β V)⁻¹ * indirectNormConst β V ξ lam z)) := by
  have hm := (measurable_extendedTargetPDF (β := β) (lam := lam) hV hξ).ennreal_ofReal
  ext S hS
  rw [Measure.map_apply measurable_snd hS, extendedTargetMeasure_def,
    withDensity_apply _ (hS.preimage measurable_snd), withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage measurable_snd),
    lintegral_prod_symm _ (hm.indicator (hS.preimage measurable_snd)).aemeasurable,
    ← lintegral_indicator hS]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ S
  · have hpre : ∀ x : EuclideanSpace ℝ (Fin d), (x, z) ∈ Prod.snd ⁻¹' S := fun _ ↦ hz
    simp_rw [indicator_of_mem (hpre _), indicator_of_mem hz]
    have hx_int : Integrable (fun x ↦ extendedTargetPDF β V ξ lam (x, z)) volume := by
      let c : ℝ := (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) * (partitionFunction β V)⁻¹
      have hrew : (fun x ↦ extendedTargetPDF β V ξ lam (x, z)) =
          fun x ↦ c * boltzmannWeight β (biasedPotential V ξ lam z) x := by
        ext x
        rw [extendedTargetPDF_apply, gibbsPDF_apply]
        calc gaussianReactionKernelPDF n β lam (ξ x) z *
              ((partitionFunction β V)⁻¹ * boltzmannWeight β V x)
            = c * (Real.exp (-(lam * β / 2) * ‖ξ x - z‖ ^ 2) * Real.exp (-β * V x)) := by
              rw [gaussianReactionKernelPDF_apply, boltzmannWeight_apply]; dsimp only [c]; ring
          _ = c * boltzmannWeight β (biasedPotential V ξ lam z) x := by
              rw [← Real.exp_add, boltzmannWeight_apply, biasedPotential_apply]; congr 2; ring
      rw [hrew]
      exact (integrable_boltzmannWeight_biasedPotential hξ (mul_pos hβ hlam).le hInt z).const_mul c
    rw [← ofReal_integral_eq_lintegral_ofReal hx_int
      (ae_of_all _ fun x ↦ extendedTargetPDF_nonneg (mul_pos hβ hlam).le V ξ (x, z)),
      integral_extendedTargetPDF_fst β V ξ lam z]
  · have hpre : ∀ x : EuclideanSpace ℝ (Fin d), (x, z) ∉ Prod.snd ⁻¹' S := fun _ h ↦ hz h
    simp [hz, hpre]

/-- Counterexample to the one-dimensional prefactor $\sqrt{\beta \lambda / (2\pi)}$ in
`\eqref{eq:eta}` when $n = 2$: on $(d, n) = (2, 2)$ with $V(x) = \frac{1}{2}\lVert x\rVert^2$,
$\xi = \mathrm{id}$, and $\beta = \lambda = 1$, integrating $\sqrt{1 / (2\pi)}
\exp(-\frac{1}{2}\lVert z - x\rVert^2)\,\mu(x)$ over $\mathbb{R}^2 \times \mathbb{R}^2$ gives
$\sqrt{2\pi} \ne 1$. -/
theorem integral_paperScalarPrefactorEta_ne_one_dim2 :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let V : E2 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    ∫ w : E2 × E2,
      √(1 * 1 / (2 * Real.pi)) * Real.exp (-(1 * 1 / 2) * ‖w.2 - w.1‖ ^ 2) *
        gibbsPDF 1 V w.1 ≠ 1 := by
  dsimp only
  let E2 := EuclideanSpace ℝ (Fin 2)
  let V : E2 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hInt : Integrable (boltzmannWeight 1 V) volume := by
    have hg := integrable_gaussianReactionKernelPDF_left (n := 2) zero_lt_one zero_lt_one 0
    have hrew : boltzmannWeight 1 V =
        fun x ↦ (2 * Real.pi) * gaussianReactionKernelPDF 2 1 1 x 0 := by
      ext x; rw [gaussianReactionKernelPDF_apply, boltzmannWeight_apply]
      have hexp : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
      rw [hexp, Real.rpow_one, sub_zero]; dsimp only [V]
      field_simp [h2pi_pos.ne']
    rw [hrew]; exact hg.const_mul _
  obtain ⟨hEtaInt, hEtaLint⟩ :=
    integrable_and_lintegral_extendedTargetPDF zero_lt_one zero_lt_one hV measurable_id hInt
  have hEtaOne : ∫ w : E2 × E2, extendedTargetPDF 1 V id 1 w = 1 := by
    have h := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hEtaInt
      (ae_of_all _ (extendedTargetPDF_nonneg (by norm_num) V id))).trans hEtaLint)
    rwa [ENNReal.toReal_ofReal (integral_nonneg (extendedTargetPDF_nonneg (by norm_num) V id)),
      ENNReal.toReal_one] at h
  have hrel : (fun w : E2 × E2 ↦ √(1 * 1 / (2 * Real.pi)) *
        Real.exp (-(1 * 1 / 2) * ‖w.2 - w.1‖ ^ 2) * gibbsPDF 1 V w.1) =
      fun w ↦ √(2 * Real.pi) * extendedTargetPDF 1 V id 1 w := by
    ext w
    rw [extendedTargetPDF_apply, gaussianReactionKernelPDF_apply]
    have hexp : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    dsimp only [id]
    rw [hexp, Real.rpow_one, norm_sub_rev w.2 w.1]
    have hsq : √(2 * Real.pi) * (1 * 1 / (2 * Real.pi)) = √(1 * 1 / (2 * Real.pi)) := by
      rw [show 1 * 1 / (2 * Real.pi) = (2 * Real.pi)⁻¹ by ring, Real.sqrt_inv]
      calc √(2 * Real.pi) * (2 * Real.pi)⁻¹
          = √(2 * Real.pi) * ((√(2 * Real.pi) * √(2 * Real.pi))⁻¹) := by
            rw [Real.mul_self_sqrt h2pi_pos.le]
        _ = (√(2 * Real.pi))⁻¹ := by
            have hs : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
            field_simp [hs]
    calc √(1 * 1 / (2 * Real.pi)) * Real.exp (-(1 * 1 / 2) * ‖w.1 - w.2‖ ^ 2) * gibbsPDF 1 V w.1
        = (√(2 * Real.pi) * (1 * 1 / (2 * Real.pi))) *
            Real.exp (-(1 * 1 / 2) * ‖w.1 - w.2‖ ^ 2) * gibbsPDF 1 V w.1 := by rw [hsq]
      _ = _ := by ring
  rw [hrel, integral_const_mul, hEtaOne, mul_one]
  have hgt : 1 < √(2 * Real.pi) := by
    rw [Real.lt_sqrt zero_le_one]; linarith [Real.two_le_pi]
  exact hgt.ne'

/-- Counterexample showing that $N_\lambda(z)$ differs from the normalized $z$-marginal density
$Z_V^{-1} N_\lambda(z)$ of $\eta$ whenever $Z_V \ne 1$, witnessed on $V(x) = \frac{1}{2}\lVert x
\rVert^2$ on $\mathbb{R}^1$ at $\beta = \lambda = 1$ and $z = 0$. -/
theorem indirectNormConst_ne_marginalZ_harmonic :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    indirectNormConst 1 V id 1 0 ≠ (partitionFunction 1 V)⁻¹ * indirectNormConst 1 V id 1 0 := by
  dsimp only
  let E1 := EuclideanSpace ℝ (Fin 1)
  let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  let c1 : ℝ := (1 * 1 / (2 * Real.pi)) ^ ((1 : ℝ) / 2)
  have hc1_pos : 0 < c1 := by positivity
  have hg1 := integral_gaussianReactionKernelPDF_left (n := 1) zero_lt_one zero_lt_one 0
  have hrew : (fun x : E1 ↦ gaussianReactionKernelPDF 1 1 1 x 0) =
      fun x ↦ c1 * boltzmannWeight 1 V x := by
    ext x; rw [gaussianReactionKernelPDF_apply, Nat.cast_one, boltzmannWeight_apply, sub_zero]
    dsimp only [V, c1]; congr 1; congr 1; ring
  have hInt : Integrable (boltzmannWeight 1 V) volume := by
    have hg_int := integrable_gaussianReactionKernelPDF_left (n := 1) zero_lt_one zero_lt_one 0
    have hrew2 : boltzmannWeight 1 V = fun x ↦ c1⁻¹ * gaussianReactionKernelPDF 1 1 1 x 0 := by
      ext x; rw [congrFun hrew x, ← mul_assoc, inv_mul_cancel₀ hc1_pos.ne', one_mul]
    rw [hrew2]; exact hg_int.const_mul _
  rw [hrew, integral_const_mul, ← partitionFunction_def] at hg1
  have hN_pos := indirectNormConst_pos zero_lt_one zero_lt_one hV measurable_id hInt 0
  have hc1_lt : c1 < 1 := by
    dsimp only [c1]
    refine Real.rpow_lt_one (by positivity) ?_ (by norm_num)
    rw [div_lt_one (by positivity)]; linarith [Real.two_le_pi]
  have hZ_inv : (partitionFunction 1 V)⁻¹ = c1 := eq_inv_of_mul_eq_one_left hg1 |>.symm
  rw [hZ_inv]
  intro heq
  exact hc1_lt.ne (mul_right_cancel₀ hN_pos.ne' (heq.symm.trans (one_mul _).symm))

/-- Counterexample showing that when $H = \mathrm{range}\,\xi \subsetneq \mathbb{R}^n$ has positive
complement Lebesgue measure, restricting $z$ to $H$ makes $\eta$ integrate to strictly less than
$1$: for $V(x) = \frac{1}{2}\lVert x\rVert^2$ and $\xi(x) = \lVert x\rVert^2 \cdot e_0$ on
$\mathbb{R}^1$, $\int_{\mathbb{R}^1 \times \mathrm{range}\,\xi} \eta(x, z)\,\mathrm{d}(x, z) < 1$.
-/
theorem setIntegral_extendedTargetPDF_range_lt_one_sq :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let ξ : E1 → E1 := scalarReactionCoord (fun x ↦ ‖x‖ ^ 2)
    ∫ w in (univ : Set E1) ×ˢ range ξ, extendedTargetPDF 1 V ξ 1 w ∂(volume.prod volume) < 1 := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let ξ : E1 → E1 := scalarReactionCoord (fun x ↦ ‖x‖ ^ 2)
  change ∫ w in (univ : Set E1) ×ˢ range ξ,
    extendedTargetPDF 1 V ξ 1 w ∂(volume.prod volume) < 1
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  have hξ : Measurable ξ := measurable_scalarReactionCoord (continuous_norm.pow 2).measurable
  let c1 : ℝ := (1 * 1 / (2 * Real.pi)) ^ ((1 : ℝ) / 2)
  have hc1_pos : 0 < c1 := by positivity
  have hInt : Integrable (boltzmannWeight 1 V) volume := by
    have hg_int := integrable_gaussianReactionKernelPDF_left (n := 1) zero_lt_one zero_lt_one 0
    have hrew : boltzmannWeight 1 V = fun x ↦ c1⁻¹ * gaussianReactionKernelPDF 1 1 1 x 0 := by
      ext x; rw [gaussianReactionKernelPDF_apply, Nat.cast_one, boltzmannWeight_apply, sub_zero]
      dsimp only [V, c1]; rw [← mul_assoc, inv_mul_cancel₀ hc1_pos.ne', one_mul]; congr 1; ring
    rw [hrew]; exact hg_int.const_mul _
  obtain ⟨hEtaInt, hEtaLint⟩ :=
    integrable_and_lintegral_extendedTargetPDF zero_lt_one zero_lt_one hV hξ hInt
  have hEtaOne : ∫ w : E1 × E1, extendedTargetPDF 1 V ξ 1 w ∂(volume.prod volume) = 1 := by
    have h := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hEtaInt
      (ae_of_all _ (extendedTargetPDF_nonneg (by norm_num) V ξ))).trans hEtaLint)
    rwa [ENNReal.toReal_ofReal (integral_nonneg (extendedTargetPDF_nonneg (by norm_num) V ξ)),
      ENNReal.toReal_one] at h
  let H : Set E1 := {z : E1 | 0 ≤ z 0}
  have hH_meas : MeasurableSet H :=
    measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hrange_sub : range ξ ⊆ H := by
    rintro z ⟨x, rfl⟩
    change 0 ≤ (scalarReactionCoord (fun y : E1 ↦ ‖y‖ ^ 2) x) 0
    simp [scalarReactionCoord_apply]
  have hsub_prod : (univ : Set E1) ×ˢ range ξ ⊆ (univ : Set E1) ×ˢ H :=
    prod_mono Subset.rfl hrange_sub
  have hle_H : ∫ w in (univ : Set E1) ×ˢ range ξ, extendedTargetPDF 1 V ξ 1 w ∂(volume.prod volume)
      ≤ ∫ w in (univ : Set E1) ×ˢ H, extendedTargetPDF 1 V ξ 1 w ∂(volume.prod volume) :=
    setIntegral_mono_set hEtaInt.integrableOn
      (ae_of_all _ (extendedTargetPDF_nonneg (by norm_num) V ξ)) (Eventually.of_forall hsub_prod)
  have hsplit := integral_add_compl ((MeasurableSet.univ : MeasurableSet (univ : Set E1)).prod
    hH_meas) hEtaInt
  rw [hEtaOne] at hsplit
  have hcompl_pos :
      0 < ∫ w in ((univ : Set E1) ×ˢ H)ᶜ, extendedTargetPDF 1 V ξ 1 w ∂(volume.prod volume) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (extendedTargetPDF_nonneg (by norm_num) V ξ)) hEtaInt.integrableOn]
    have hsup : Function.support (extendedTargetPDF 1 V ξ 1) = univ :=
      eq_univ_of_forall fun w ↦ (extendedTargetPDF_pos zero_lt_one zero_lt_one hInt w).ne'
    rw [hsup, univ_inter]
    let B : Set (E1 × E1) := Metric.ball (0 : E1) 1 ×ˢ Metric.ball (EuclideanSpace.single 0 (-2)) 1
    have hB_sub : B ⊆ (univ ×ˢ H)ᶜ := by
      rintro ⟨x, z⟩ ⟨_, hz⟩ ⟨_, hzH⟩
      have hdist : ‖z - EuclideanSpace.single 0 (-2)‖ < 1 := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have hcoord := PiLp.norm_apply_le (z - EuclideanSpace.single 0 (-2)) 0
      rw [PiLp.sub_apply, PiLp.single_eq_same, Real.norm_eq_abs] at hcoord
      have hz0 : 0 ≤ z 0 := hzH
      linarith [le_abs_self (z 0 - (-2))]
    refine lt_of_lt_of_le ?_ (measure_mono hB_sub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
      (Metric.measure_ball_pos volume _ zero_lt_one).ne'
  linarith

end ExtendedTarget

/-! ### Part 2: Modified Microscopic Acceptance Probability and Gaussian Cancellation -/

section ExtendedAcceptance

variable {d n : ℕ}

/-- Modified Stage-2 microscopic acceptance probability
$\alpha_{\mathrm{F}}(z' \mid z) = \min\bigl\{1, \frac{\bar{\mu}_0(z)\,N_\lambda(z')}
{\bar{\mu}_0(z')\,N_\lambda(z)}\bigr\}$ on the extended state space, depending only on $(z, z')$.
-/
def extendedMicroAcceptProb (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ) (z z' : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ProbabilityTheory.delayedAcceptanceProb
    (fun u ↦ ENNReal.ofReal (μ₀Bar u))
    (fun u ↦ ENNReal.ofReal (indirectNormConst β V ξ lam u)) z z'

/-- Definitional unfolding of `extendedMicroAcceptProb`. -/
theorem extendedMicroAcceptProb_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ) (z z' : EuclideanSpace ℝ (Fin n)) :
    extendedMicroAcceptProb β V ξ lam μ₀Bar z z' =
      ProbabilityTheory.delayedAcceptanceProb
        (fun u ↦ ENNReal.ofReal (μ₀Bar u))
        (fun u ↦ ENNReal.ofReal (indirectNormConst β V ξ lam u)) z z' := by rfl

/-- Pointwise evaluation of `extendedMicroAcceptProb`. -/
@[simp, grind =] theorem extendedMicroAcceptProb_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ) (z z' : EuclideanSpace ℝ (Fin n)) :
    extendedMicroAcceptProb β V ξ lam μ₀Bar z z' =
      ProbabilityTheory.delayedAcceptanceProb
        (fun u ↦ ENNReal.ofReal (μ₀Bar u))
        (fun u ↦ ENNReal.ofReal (indirectNormConst β V ξ lam u)) z z' := by rfl

/-- Joint Borel measurability of `extendedMicroAcceptProb` when $\beta \lambda \ge 0$, $\xi$ and
$\bar{\mu}_0$ are measurable, and `boltzmannWeight β V` is integrable. -/
theorem measurable_uncurry_extendedMicroAcceptProb {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ} (hβlam : 0 ≤ β * lam)
    (hξ : Measurable ξ) (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) :
    Measurable (Function.uncurry (extendedMicroAcceptProb β V ξ lam μ₀Bar)) := by
  unfold extendedMicroAcceptProb
  exact ProbabilityTheory.measurable_uncurry_delayedAcceptanceProb hμ.ennreal_ofReal
    (measurable_indirectNormConst hξ hβlam hInt).ennreal_ofReal

/-- Real-valued ratio formula `\eqref{eq:matchingacceptance}` for `extendedMicroAcceptProb` when
$N_\lambda(z) > 0$, $N_\lambda(z') \ge 0$, $\bar{\mu}_0(z) \ge 0$, and $\bar{\mu}_0(z') > 0$. -/
theorem extendedMicroAcceptProb_toReal {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ} {z z' : EuclideanSpace ℝ (Fin n)}
    (hN_z : 0 < indirectNormConst β V ξ lam z) (hN_z' : 0 ≤ indirectNormConst β V ξ lam z')
    (hμ_z : 0 ≤ μ₀Bar z) (hμ_z' : 0 < μ₀Bar z') :
    (extendedMicroAcceptProb β V ξ lam μ₀Bar z z').toReal =
      min 1 ((μ₀Bar z / μ₀Bar z') *
        (indirectNormConst β V ξ lam z' / indirectNormConst β V ξ lam z)) := by
  have hden : 0 < indirectNormConst β V ξ lam z * μ₀Bar z' := mul_pos hN_z hμ_z'
  have hne : ENNReal.ofReal (indirectNormConst β V ξ lam z) * ENNReal.ofReal (μ₀Bar z') ≠ 0 := by
    rw [← ENNReal.ofReal_mul hN_z.le]
    exact ENNReal.ofReal_ne_zero_iff.mpr hden
  rw [extendedMicroAcceptProb_apply, ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero
    (πHat := fun u ↦ ENNReal.ofReal (μ₀Bar u))
    (πTilde := fun u ↦ ENNReal.ofReal (indirectNormConst β V ξ lam u)) hne,
    ← ENNReal.ofReal_mul hN_z', ← ENNReal.ofReal_mul hN_z.le,
    ← ENNReal.ofReal_div_of_pos hden, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg (mul_nonneg hN_z' hμ_z) hden.le))]
  congr 1
  field_simp [hN_z.ne', hμ_z'.ne']

/-- Exact Boltzmann-factor cancellation in `\eqref{eq:matchingacceptance}`: removing the sharp
Gaussian factors from the direct-style acceptance ratio cancels $\mu(x') / \exp(-\beta V(x')) =
Z_V^{-1} = \mu(x) / \exp(-\beta V(x))$ and yields the $x, x'$-independent ratio
$(\bar{\mu}_0(z) / \bar{\mu}_0(z'))\,(N_\lambda(z') / N_\lambda(z))$. -/
theorem extendedMicroAcceptProb_boltzmann_cancel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    (hInt : Integrable (boltzmannWeight β V) volume)
    (x x' : EuclideanSpace ℝ (Fin d)) {z z' : EuclideanSpace ℝ (Fin n)}
    (hμ_z' : μ₀Bar z' ≠ 0) (hN_z : indirectNormConst β V ξ lam z ≠ 0) :
    min (1 : ℝ) ((gibbsPDF β V x' * μ₀Bar z * boltzmannWeight β V x *
        indirectNormConst β V ξ lam z') /
      (gibbsPDF β V x * μ₀Bar z' * boltzmannWeight β V x' *
        indirectNormConst β V ξ lam z)) =
      min 1 ((μ₀Bar z / μ₀Bar z') *
        (indirectNormConst β V ξ lam z' / indirectNormConst β V ξ lam z)) := by
  have hZ : partitionFunction β V ≠ 0 := (partitionFunction_pos hInt).ne'
  have hbx : boltzmannWeight β V x ≠ 0 := (boltzmannWeight_pos β V x).ne'
  have hbx' : boltzmannWeight β V x' ≠ 0 := (boltzmannWeight_pos β V x').ne'
  congr 1
  rw [gibbsPDF_apply, gibbsPDF_apply]
  field_simp [hZ, hbx, hbx', hμ_z', hN_z]

/-- Christen–Fox delayed-acceptance identity on $\mathbb{R}^d \times \mathbb{R}^n$: the Stage-2
delayed-acceptance probability for surrogate $\hat{\pi}(x, z) = \bar{\mu}_0(z)\,\nu_\lambda(x; z)$
and joint target $\tilde{\pi}(x, z) = \eta(x, z)$ cancels the sharp Gaussian factors
$\nu_\lambda(x; z)$ and $\nu_\lambda(x'; z')$ and equals `extendedMicroAcceptProb`. -/
theorem delayedAcceptanceProb_extendedTargetPDF_eq_extendedMicroAcceptProb {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (w w' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.delayedAcceptanceProb
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (μ₀Bar p.2 * indirectReconstructPDF β V ξ lam p.2 p.1))
        (fun p ↦ ENNReal.ofReal (extendedTargetPDF β V ξ lam p)) w w' =
      extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 := by
  have hZ : 0 < partitionFunction β V := partitionFunction_pos hInt
  have hν_w : 0 < indirectReconstructPDF β V ξ lam w.2 w.1 :=
    indirectReconstructPDF_pos hβ hlam hV hξ hInt w.2 w.1
  have hν_w' : 0 < indirectReconstructPDF β V ξ lam w'.2 w'.1 :=
    indirectReconstructPDF_pos hβ hlam hV hξ hInt w'.2 w'.1
  let c : ℝ≥0∞ := ENNReal.ofReal (partitionFunction β V)⁻¹ *
    ENNReal.ofReal (indirectReconstructPDF β V ξ lam w.2 w.1) *
    ENNReal.ofReal (indirectReconstructPDF β V ξ lam w'.2 w'.1)
  have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero
    (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hZ))
    (ENNReal.ofReal_ne_zero_iff.mpr hν_w)) (ENNReal.ofReal_ne_zero_iff.mpr hν_w')
  have hctop : c ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hN_w : 0 < indirectNormConst β V ξ lam w.2 := indirectNormConst_pos hβ hlam hV hξ hInt w.2
  have hN_w' : 0 < indirectNormConst β V ξ lam w'.2 :=
    indirectNormConst_pos hβ hlam hV hξ hInt w'.2
  have hfwd : ENNReal.ofReal (extendedTargetPDF β V ξ lam w) *
        ENNReal.ofReal (μ₀Bar w'.2 * indirectReconstructPDF β V ξ lam w'.2 w'.1) =
      (ENNReal.ofReal (indirectNormConst β V ξ lam w.2) * ENNReal.ofReal (μ₀Bar w'.2)) * c := by
    rw [extendedTargetPDF_eq_indirectNormConst_mul_indirectReconstructPDF hβ hlam hV hξ hInt
        w.1 w.2,
      ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hZ.le) hN_w.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ENNReal.ofReal_mul' hν_w'.le]
    dsimp only [c]; ring
  have hrev : ENNReal.ofReal (extendedTargetPDF β V ξ lam w') *
        ENNReal.ofReal (μ₀Bar w.2 * indirectReconstructPDF β V ξ lam w.2 w.1) =
      (ENNReal.ofReal (indirectNormConst β V ξ lam w'.2) * ENNReal.ofReal (μ₀Bar w.2)) * c := by
    rw [extendedTargetPDF_eq_indirectNormConst_mul_indirectReconstructPDF hβ hlam hV hξ hInt
        w'.1 w'.2,
      ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hZ.le) hN_w'.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ENNReal.ofReal_mul' hν_w.le]
    dsimp only [c]; ring
  by_cases h0 : ENNReal.ofReal (indirectNormConst β V ξ lam w.2) * ENNReal.ofReal (μ₀Bar w'.2) = 0
  · rw [ProbabilityTheory.delayedAcceptanceProb_of_mul_eq_zero
      (πHat := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (μ₀Bar p.2 * indirectReconstructPDF β V ξ lam p.2 p.1))
      (πTilde := fun p ↦ ENNReal.ofReal (extendedTargetPDF β V ξ lam p))
      (by rw [hfwd, h0, zero_mul]),
      extendedMicroAcceptProb_apply,
      ProbabilityTheory.delayedAcceptanceProb_of_mul_eq_zero
        (πHat := fun u ↦ ENNReal.ofReal (μ₀Bar u))
        (πTilde := fun u ↦ ENNReal.ofReal (indirectNormConst β V ξ lam u)) h0]
  · rw [ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero
      (πHat := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (μ₀Bar p.2 * indirectReconstructPDF β V ξ lam p.2 p.1))
      (πTilde := fun p ↦ ENNReal.ofReal (extendedTargetPDF β V ξ lam p))
      (by rw [hfwd]; exact mul_ne_zero h0 hc0),
      extendedMicroAcceptProb_apply,
      ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero
        (πHat := fun u ↦ ENNReal.ofReal (μ₀Bar u))
        (πTilde := fun u ↦ ENNReal.ofReal (indirectNormConst β V ξ lam u)) h0,
      hfwd, hrev, ENNReal.mul_div_mul_right _ _ hc0 hctop]

/-- Remark 1 directly on `extendedMicroAcceptProb`: when $\bar{\mu}_0 = \mu_0$ is the exact
marginal reaction-coordinate density, `(extendedMicroAcceptProb ... z z').toReal → 1` as
$\lambda \to \infty$. -/
theorem tendsto_extendedMicroAcceptProb_toReal_atTop {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z z' : EuclideanSpace ℝ (Fin n)} (hβ : 0 < β) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hV : Measurable V) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hcont : ContinuousAt (fiberBoltzmannIntegral β V ξ) z)
    (hcont' : ContinuousAt (fiberBoltzmannIntegral β V ξ) z')
    (hμz : 0 < marginalReactionPDF β V ξ z) (hμz' : 0 < marginalReactionPDF β V ξ z') :
    Tendsto (fun lam : ℝ ↦
      (extendedMicroAcceptProb β V ξ lam (marginalReactionPDF β V ξ) z z').toReal) atTop (𝓝 1) := by
  refine (tendsto_min_one_marginalReactionPDF_mul_indirectNormConst_div_atTop hβ hnd hξ hJ hInt
    hcont hcont' hμz hμz').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (extendedMicroAcceptProb_toReal
    (indirectNormConst_pos hβ hlam hV hξ.continuous.measurable hInt z)
    (indirectNormConst_pos hβ hlam hV hξ.continuous.measurable hInt z').le hμz.le hμz').symm

end ExtendedAcceptance

/-! ### Part 3: Extended Transition Kernel $\mathcal{K}_{\mathrm{mM}}^*$ and Theorem 1(i) -/

section ExtendedKernel

variable {d n : ℕ}

/-- Off-diagonal accepted transition density $\alpha_{\mathrm{F}}(z' \mid z)\,\nu_\lambda(x'; z')\,
\alpha_{\mathrm{CG}}(z' \mid z)\,q_0(z' \mid z)$ of extended indirect-reconstruction mM-MCMC on
$\mathbb{R}^d \times \mathbb{R}^n$. -/
def extendedAcceptedDensity (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w w' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 *
    ENNReal.ofReal (indirectReconstructPDF β V ξ lam w'.2 w'.1) *
    coarseAcceptProb μ₀Bar q₀ w.2 w'.2 * ENNReal.ofReal (q₀ w.2 w'.2)

/-- Definitional unfolding of `extendedAcceptedDensity`. -/
theorem extendedAcceptedDensity_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    extendedAcceptedDensity β V ξ lam μ₀Bar q₀ = fun w w' ↦
      extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 *
        ENNReal.ofReal (indirectReconstructPDF β V ξ lam w'.2 w'.1) *
        coarseAcceptProb μ₀Bar q₀ w.2 w'.2 * ENNReal.ofReal (q₀ w.2 w'.2) := by rfl

/-- Pointwise evaluation of `extendedAcceptedDensity`. -/
@[simp, grind =] theorem extendedAcceptedDensity_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w w' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' =
      extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 *
        ENNReal.ofReal (indirectReconstructPDF β V ξ lam w'.2 w'.1) *
        coarseAcceptProb μ₀Bar q₀ w.2 w'.2 * ENNReal.ofReal (q₀ w.2 w'.2) := by rfl

/-- Joint Borel measurability of `extendedAcceptedDensity`. -/
theorem measurable_uncurry_extendedAcceptedDensity {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβlam : 0 ≤ β * lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀)) :
    Measurable (Function.uncurry (extendedAcceptedDensity β V ξ lam μ₀Bar q₀)) := by
  let W := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) ×
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))
  have hm_z : Measurable (fun p : W ↦ (p.1.2, p.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hm_zx' : Measurable (fun p : W ↦ (p.2.2, p.2.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  have hm_F := (measurable_uncurry_extendedMicroAcceptProb hβlam hξ hInt hμ).comp hm_z
  have hm_ν := ((measurable_uncurry_indirectReconstructPDF hβlam hV hξ hInt).comp
    hm_zx').ennreal_ofReal
  have hq_enn : Measurable (Function.uncurry fun u v ↦ ENNReal.ofReal (q₀ u v)) :=
    hq.ennreal_ofReal
  have hm_cg : Measurable (fun p : W ↦ coarseAcceptProb μ₀Bar q₀ p.1.2 p.2.2) := by
    simpa [Function.comp_def, coarseAcceptProb_def] using
      (ProbabilityTheory.measurable_uncurry_mhAcceptProb hμ.ennreal_ofReal hq_enn).comp hm_z
  have hm_q := (hq.comp hm_z).ennreal_ofReal
  simpa only [Function.uncurry_def, Function.comp_def, Pi.mul_def,
    extendedAcceptedDensity_apply] using ((hm_F.mul hm_ν).mul hm_cg).mul hm_q

/-- Combined two-stage rejection probability
$1 - \int_{\mathbb{R}^d \times \mathbb{R}^n} k_{\mathrm{acc}}((x', z') \mid (x, z))\,
\mathrm{d}(x', z')$ at state $w = (x, z)$. -/
def extendedRejectionProb (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  1 - ∫⁻ w', extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' ∂(volume.prod volume)

/-- Definitional unfolding of `extendedRejectionProb`. -/
theorem extendedRejectionProb_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    extendedRejectionProb β V ξ lam μ₀Bar q₀ = fun w ↦
      1 - ∫⁻ w', extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' ∂(volume.prod volume) := by rfl

/-- Pointwise evaluation of `extendedRejectionProb`. -/
@[simp, grind =] theorem extendedRejectionProb_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    extendedRejectionProb β V ξ lam μ₀Bar q₀ w =
      1 - ∫⁻ w', extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' ∂(volume.prod volume) := by rfl

/-- Extended-state-space transition kernel $\mathcal{K}_{\mathrm{mM}}^*$
(`\eqref{eq:matchingtransitionkernel}`) of mM-MCMC with indirect reconstruction on
$\mathbb{R}^d \times \mathbb{R}^n$. -/
def extendedMMKernel (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.proposalDensityKernel (volume.prod volume)
      (extendedAcceptedDensity β V ξ lam μ₀Bar q₀) +
    Kernel.withDensity Kernel.id (fun w _ ↦ extendedRejectionProb β V ξ lam μ₀Bar q₀ w)

/-- Definitional unfolding of `extendedMMKernel`. -/
theorem extendedMMKernel_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    extendedMMKernel β V ξ lam μ₀Bar q₀ =
      ProbabilityTheory.proposalDensityKernel (volume.prod volume)
          (extendedAcceptedDensity β V ξ lam μ₀Bar q₀) +
        Kernel.withDensity Kernel.id
          (fun w _ ↦ extendedRejectionProb β V ξ lam μ₀Bar q₀ w) := by rfl

/-- Measure decomposition of `extendedMMKernel` at state $w = (x, z)$. -/
@[simp, grind =] theorem extendedMMKernel_apply {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβlam : 0 ≤ β * lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    extendedMMKernel β V ξ lam μ₀Bar q₀ w =
      (volume.prod volume).withDensity (extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w) +
        extendedRejectionProb β V ξ lam μ₀Bar q₀ w • Measure.dirac w := by
  have hacc := measurable_uncurry_extendedAcceptedDensity hβlam hV hξ hInt hμ hq
  have hrej : Measurable (Function.uncurry
      fun u (_ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) ↦
        extendedRejectionProb β V ξ lam μ₀Bar q₀ u) := by
    simpa only [Function.uncurry_def, Function.comp_def, Pi.sub_apply,
      extendedRejectionProb_apply] using
      (measurable_const.sub (hacc.lintegral_prod_right' (ν := volume.prod volume))).comp
        measurable_fst
  rw [extendedMMKernel_def, add_apply,
    ProbabilityTheory.proposalDensityKernel_apply (volume.prod volume) hacc w,
    Kernel.withDensity_apply Kernel.id hrej w, Kernel.id_apply]
  congr 1; ext s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- Evaluation of `extendedMMKernel` on any measurable set $S \subseteq \mathbb{R}^d \times
\mathbb{R}^n$. -/
theorem extendedMMKernel_apply' {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβlam : 0 ≤ β * lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    extendedMMKernel β V ξ lam μ₀Bar q₀ w S =
      (∫⁻ w' in S, extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' ∂(volume.prod volume)) +
        S.indicator 1 w * extendedRejectionProb β V ξ lam μ₀Bar q₀ w := by
  rw [extendedMMKernel_apply hβlam hV hξ hInt hμ hq w, add_apply, withDensity_apply _ hS,
    smul_apply, Measure.dirac_apply' w hS, smul_eq_mul, mul_comm]

/-- Sub-probability bound $\int k_{\mathrm{acc}}(w' \mid w)\,\mathrm{d}w' \le 1$ when $\beta > 0$,
$\lambda > 0$, and $q_0(z, \cdot)$ integrates to at most $1$ on $\mathbb{R}^n$. -/
theorem lintegral_extendedAcceptedDensity_le_one {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀))
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    ∫⁻ w', extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' ∂(volume.prod volume) ≤ 1 := by
  have hβlam : 0 ≤ β * lam := (mul_pos hβ hlam).le
  have hacc := measurable_uncurry_extendedAcceptedDensity hβlam hV hξ hInt hμ hq
  rw [lintegral_prod_symm _ hacc.of_uncurry_left.aemeasurable]
  calc ∫⁻ z', ∫⁻ x', extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w (x', z')
      ≤ ∫⁻ z', (∫⁻ x', ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) *
          ENNReal.ofReal (q₀ w.2 z') := by
        refine lintegral_mono fun z' ↦ ?_
        have hm_ν : Measurable (fun x' ↦
            ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) :=
          ((measurable_uncurry_indirectReconstructPDF hβlam hV hξ hInt).of_uncurry_left
            ).ennreal_ofReal
        rw [← lintegral_mul_const _ hm_ν]
        refine lintegral_mono fun x' ↦ ?_
        rw [extendedAcceptedDensity_apply]
        have h1 : extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z' ≤ 1 :=
          ProbabilityTheory.delayedAcceptanceProb_le_one _ _ _ _
        have h2 : coarseAcceptProb μ₀Bar q₀ w.2 z' ≤ 1 :=
          ProbabilityTheory.mhAcceptProb_le_one _ _ _ _
        calc extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z' *
              ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x') *
              coarseAcceptProb μ₀Bar q₀ w.2 z' * ENNReal.ofReal (q₀ w.2 z')
            ≤ 1 * ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x') * 1 *
                ENNReal.ofReal (q₀ w.2 z') :=
              mul_le_mul_left (mul_le_mul (mul_le_mul_left h1 _) h2 bot_le bot_le) _
          _ = _ := by rw [one_mul, mul_one]
    _ = ∫⁻ z', ENNReal.ofReal (q₀ w.2 z') := by
        refine lintegral_congr fun z' ↦ ?_
        have hν_int : Integrable (indirectReconstructPDF β V ξ lam z') volume := by
          rw [funext (indirectReconstructPDF_eq_gibbsPDF_biasedPotential hβ hlam V ξ z')]
          exact integrable_gibbsPDF (integrable_boltzmannWeight_biasedPotential hξ hβlam hInt z')
        rw [← ofReal_integral_eq_lintegral_ofReal hν_int
          (ae_of_all _ (indirectReconstructPDF_nonneg hβlam V ξ z')),
          integral_indirectReconstructPDF_eq_one hβ hlam hξ hInt z', ENNReal.ofReal_one, one_mul]
    _ ≤ 1 := hq_le w.2

/-- `extendedMMKernel` is a Markov kernel whenever $\beta > 0$, $\lambda > 0$, $V, \xi, \bar{\mu}_0,
q_0$ are measurable, `boltzmannWeight β V` is integrable, and $q_0(z, \cdot)$ integrates to at most
$1$. -/
theorem isMarkovKernel_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀))
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1) :
    IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) := by
  have hβlam : 0 ≤ β * lam := (mul_pos hβ hlam).le
  refine ⟨fun w ↦ ⟨?_⟩⟩
  rw [extendedMMKernel_apply' hβlam hV hξ hInt hμ hq w MeasurableSet.univ, Measure.restrict_univ,
    indicator_univ, Pi.one_apply, one_mul, extendedRejectionProb_apply]
  exact add_tsub_cancel_of_le (lintegral_extendedAcceptedDensity_le_one hβ hlam hV hξ hInt hμ hq
    hq_le w)

/-- Explicit symmetric flux factorization from the proof of Theorem 1(i) (lines 438–442):
multiplying `extendedAcceptedDensity` by `extendedTargetPDF` yields an expression manifestly
symmetric under swapping $w = (x, z)$ and $w' = (x', z')$. -/
theorem extendedAcceptedDensity_mul_extendedTargetPDF_eq {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    {w w' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)}
    (hμ_w : 0 < μ₀Bar w.2) (hμ_w' : 0 < μ₀Bar w'.2) :
    extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' *
        ENNReal.ofReal (extendedTargetPDF β V ξ lam w) =
      ENNReal.ofReal (partitionFunction β V)⁻¹ *
        min (ENNReal.ofReal ((indirectNormConst β V ξ lam w'.2)⁻¹ / μ₀Bar w.2))
          (ENNReal.ofReal ((indirectNormConst β V ξ lam w.2)⁻¹ / μ₀Bar w'.2)) *
        ENNReal.ofReal (gaussianReactionKernelPDF n β lam (ξ w'.1) w'.2 *
          gaussianReactionKernelPDF n β lam (ξ w.1) w.2) *
        ENNReal.ofReal (boltzmannWeight β V w.1 * boltzmannWeight β V w'.1) *
        min (ENNReal.ofReal (q₀ w.2 w'.2 * μ₀Bar w.2))
          (ENNReal.ofReal (q₀ w'.2 w.2 * μ₀Bar w'.2)) := by
  have hZ : 0 < partitionFunction β V := partitionFunction_pos hInt
  have hNw : 0 < indirectNormConst β V ξ lam w.2 := indirectNormConst_pos hβ hlam hV hξ hInt w.2
  have hNw' : 0 < indirectNormConst β V ξ lam w'.2 := indirectNormConst_pos hβ hlam hV hξ hInt w'.2
  let C : ℝ≥0∞ := ENNReal.ofReal (indirectNormConst β V ξ lam w.2) *
    ENNReal.ofReal (indirectNormConst β V ξ lam w'.2) * ENNReal.ofReal (μ₀Bar w'.2)
  have hC0 : C ≠ 0 := mul_ne_zero (mul_ne_zero
    (ENNReal.ofReal_ne_zero_iff.mpr hNw) (ENNReal.ofReal_ne_zero_iff.mpr hNw'))
    (ENNReal.ofReal_ne_zero_iff.mpr hμ_w')
  have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hda_min : extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 *
        ENNReal.ofReal (indirectNormConst β V ξ lam w'.2)⁻¹ =
      ENNReal.ofReal (μ₀Bar w.2) *
        min (ENNReal.ofReal ((indirectNormConst β V ξ lam w'.2)⁻¹ / μ₀Bar w.2))
          (ENNReal.ofReal ((indirectNormConst β V ξ lam w.2)⁻¹ / μ₀Bar w'.2)) := by
    refine (ENNReal.mul_right_inj hC0 hCtop).mp ?_
    have hda := ProbabilityTheory.mul_delayedAcceptanceProb_eq_min
      (πHat := fun u ↦ ENNReal.ofReal (μ₀Bar u))
      (πTilde := fun u ↦ ENNReal.ofReal (indirectNormConst β V ξ lam u))
      (θ := w.2) (θ' := w'.2) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have h1 : C * (extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 *
        ENNReal.ofReal (indirectNormConst β V ξ lam w'.2)⁻¹) =
        ENNReal.ofReal (indirectNormConst β V ξ lam w.2) * ENNReal.ofReal (μ₀Bar w'.2) *
          extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 := by
      dsimp only [C]
      calc ENNReal.ofReal (indirectNormConst β V ξ lam w.2) *
              ENNReal.ofReal (indirectNormConst β V ξ lam w'.2) *
              ENNReal.ofReal (μ₀Bar w'.2) *
              (extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 *
                ENNReal.ofReal (indirectNormConst β V ξ lam w'.2)⁻¹)
          = (ENNReal.ofReal (indirectNormConst β V ξ lam w'.2) *
              ENNReal.ofReal (indirectNormConst β V ξ lam w'.2)⁻¹) *
              (ENNReal.ofReal (indirectNormConst β V ξ lam w.2) * ENNReal.ofReal (μ₀Bar w'.2) *
                extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2) := by ring
        _ = _ := by
            rw [← ENNReal.ofReal_mul hNw'.le, mul_inv_cancel₀ hNw'.ne', ENNReal.ofReal_one,
              one_mul]
    rw [h1, extendedMicroAcceptProb_apply, hda]
    let D : ℝ≥0∞ := C * ENNReal.ofReal (μ₀Bar w.2)
    have hmono : Monotone (fun t : ℝ≥0∞ ↦ D * t) := fun _ _ hab ↦ mul_le_mul_right hab _
    rw [← mul_assoc C, hmono.map_min]
    congr 1
    · dsimp only [D, C]
      have hprod : ENNReal.ofReal (indirectNormConst β V ξ lam w'.2) *
          ENNReal.ofReal (μ₀Bar w.2) *
          ENNReal.ofReal ((indirectNormConst β V ξ lam w'.2)⁻¹ / μ₀Bar w.2) = 1 := by
        rw [← ENNReal.ofReal_mul hNw'.le, ← ENNReal.ofReal_mul (mul_pos hNw' hμ_w).le]
        have hc : indirectNormConst β V ξ lam w'.2 * μ₀Bar w.2 *
            ((indirectNormConst β V ξ lam w'.2)⁻¹ / μ₀Bar w.2) = 1 := by
          field_simp [hNw'.ne', hμ_w.ne']
        rw [hc, ENNReal.ofReal_one]
      calc ENNReal.ofReal (indirectNormConst β V ξ lam w.2) * ENNReal.ofReal (μ₀Bar w'.2)
          = ENNReal.ofReal (indirectNormConst β V ξ lam w.2) * ENNReal.ofReal (μ₀Bar w'.2) *
              (ENNReal.ofReal (indirectNormConst β V ξ lam w'.2) * ENNReal.ofReal (μ₀Bar w.2) *
                ENNReal.ofReal ((indirectNormConst β V ξ lam w'.2)⁻¹ / μ₀Bar w.2)) := by
            rw [hprod, mul_one]
        _ = _ := by ring
    · dsimp only [D, C]
      have hprod : ENNReal.ofReal (indirectNormConst β V ξ lam w.2) *
          ENNReal.ofReal (μ₀Bar w'.2) *
          ENNReal.ofReal ((indirectNormConst β V ξ lam w.2)⁻¹ / μ₀Bar w'.2) = 1 := by
        rw [← ENNReal.ofReal_mul hNw.le, ← ENNReal.ofReal_mul (mul_pos hNw hμ_w').le]
        have hc : indirectNormConst β V ξ lam w.2 * μ₀Bar w'.2 *
            ((indirectNormConst β V ξ lam w.2)⁻¹ / μ₀Bar w'.2) = 1 := by
          field_simp [hNw.ne', hμ_w'.ne']
        rw [hc, ENNReal.ofReal_one]
      calc ENNReal.ofReal (indirectNormConst β V ξ lam w'.2) * ENNReal.ofReal (μ₀Bar w.2)
          = ENNReal.ofReal (indirectNormConst β V ξ lam w'.2) * ENNReal.ofReal (μ₀Bar w.2) *
              (ENNReal.ofReal (indirectNormConst β V ξ lam w.2) * ENNReal.ofReal (μ₀Bar w'.2) *
                ENNReal.ofReal ((indirectNormConst β V ξ lam w.2)⁻¹ / μ₀Bar w'.2)) := by
            rw [hprod, mul_one]
        _ = _ := by ring
  have hcg_min : ENNReal.ofReal (μ₀Bar w.2) * coarseAcceptProb μ₀Bar q₀ w.2 w'.2 *
        ENNReal.ofReal (q₀ w.2 w'.2) =
      min (ENNReal.ofReal (q₀ w.2 w'.2 * μ₀Bar w.2))
        (ENNReal.ofReal (q₀ w'.2 w.2 * μ₀Bar w'.2)) := by
    have hmh := ProbabilityTheory.mul_mhAcceptProb_eq_min
      (π := fun u ↦ ENNReal.ofReal (μ₀Bar u)) (q := fun u v ↦ ENNReal.ofReal (q₀ u v))
      (θ := w.2) (θ' := w'.2) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    calc ENNReal.ofReal (μ₀Bar w.2) * coarseAcceptProb μ₀Bar q₀ w.2 w'.2 *
            ENNReal.ofReal (q₀ w.2 w'.2)
        = ENNReal.ofReal (μ₀Bar w.2) * ENNReal.ofReal (q₀ w.2 w'.2) *
            coarseAcceptProb μ₀Bar q₀ w.2 w'.2 := by ring
      _ = min (ENNReal.ofReal (μ₀Bar w.2) * ENNReal.ofReal (q₀ w.2 w'.2))
            (ENNReal.ofReal (μ₀Bar w'.2) * ENNReal.ofReal (q₀ w'.2 w.2)) := by
          rw [coarseAcceptProb_def, hmh]
      _ = _ := by
          rw [← ENNReal.ofReal_mul hμ_w.le, ← ENNReal.ofReal_mul hμ_w'.le,
            mul_comm (μ₀Bar w.2), mul_comm (μ₀Bar w'.2)]
  have hgw := (gaussianReactionKernelPDF_pos hβ hlam (ξ w.1) w.2).le
  have hgw' := (gaussianReactionKernelPDF_pos hβ hlam (ξ w'.1) w'.2).le
  have hbw := boltzmannWeight_nonneg β V w.1
  rw [extendedAcceptedDensity_apply, indirectReconstructPDF_apply, extendedTargetPDF_apply,
    gibbsPDF_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hNw'.le), ENNReal.ofReal_mul hgw',
    ENNReal.ofReal_mul hgw, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
    ENNReal.ofReal_mul hgw', ENNReal.ofReal_mul hbw]
  calc extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 *
          (ENNReal.ofReal (indirectNormConst β V ξ lam w'.2)⁻¹ *
            (ENNReal.ofReal (gaussianReactionKernelPDF n β lam (ξ w'.1) w'.2) *
              ENNReal.ofReal (boltzmannWeight β V w'.1))) *
          coarseAcceptProb μ₀Bar q₀ w.2 w'.2 * ENNReal.ofReal (q₀ w.2 w'.2) *
          (ENNReal.ofReal (gaussianReactionKernelPDF n β lam (ξ w.1) w.2) *
            (ENNReal.ofReal (partitionFunction β V)⁻¹ * ENNReal.ofReal (boltzmannWeight β V w.1)))
      = ENNReal.ofReal (partitionFunction β V)⁻¹ *
          (extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 w'.2 *
            ENNReal.ofReal (indirectNormConst β V ξ lam w'.2)⁻¹) *
          (ENNReal.ofReal (gaussianReactionKernelPDF n β lam (ξ w'.1) w'.2) *
            ENNReal.ofReal (gaussianReactionKernelPDF n β lam (ξ w.1) w.2)) *
          (ENNReal.ofReal (boltzmannWeight β V w.1) *
            ENNReal.ofReal (boltzmannWeight β V w'.1)) *
          (coarseAcceptProb μ₀Bar q₀ w.2 w'.2 * ENNReal.ofReal (q₀ w.2 w'.2)) := by ring
    _ = ENNReal.ofReal (partitionFunction β V)⁻¹ *
          min (ENNReal.ofReal ((indirectNormConst β V ξ lam w'.2)⁻¹ / μ₀Bar w.2))
            (ENNReal.ofReal ((indirectNormConst β V ξ lam w.2)⁻¹ / μ₀Bar w'.2)) *
          (ENNReal.ofReal (gaussianReactionKernelPDF n β lam (ξ w'.1) w'.2) *
            ENNReal.ofReal (gaussianReactionKernelPDF n β lam (ξ w.1) w.2)) *
          (ENNReal.ofReal (boltzmannWeight β V w.1) *
            ENNReal.ofReal (boltzmannWeight β V w'.1)) *
          (ENNReal.ofReal (μ₀Bar w.2) * coarseAcceptProb μ₀Bar q₀ w.2 w'.2 *
            ENNReal.ofReal (q₀ w.2 w'.2)) := by rw [hda_min]; ring
    _ = _ := by rw [hcg_min]

/-- Pointwise detailed-balance symmetry of `extendedAcceptedDensity` against `extendedTargetPDF`. -/
theorem flux_balance_extendedAcceptedDensity {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    {w w' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)}
    (hμ_w : 0 < μ₀Bar w.2) (hμ_w' : 0 < μ₀Bar w'.2) :
    ENNReal.ofReal (extendedTargetPDF β V ξ lam w) *
        extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' =
      ENNReal.ofReal (extendedTargetPDF β V ξ lam w') *
        extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w' w := by
  rw [mul_comm, extendedAcceptedDensity_mul_extendedTargetPDF_eq hβ hlam hV hξ hInt hμ_w hμ_w',
    mul_comm (ENNReal.ofReal (extendedTargetPDF β V ξ lam w')),
    extendedAcceptedDensity_mul_extendedTargetPDF_eq hβ hlam hV hξ hInt hμ_w' hμ_w,
    min_comm (ENNReal.ofReal ((indirectNormConst β V ξ lam w'.2)⁻¹ / μ₀Bar w.2)),
    mul_comm (gaussianReactionKernelPDF n β lam (ξ w'.1) w'.2),
    mul_comm (boltzmannWeight β V w.1),
    min_comm (ENNReal.ofReal (q₀ w.2 w'.2 * μ₀Bar w.2))]

/-- **Theorem 1(i)**: `extendedMMKernel` satisfies detailed balance (`IsReversible`) with respect to
`extendedTargetMeasure β V ξ lam` whenever $\beta > 0$, $\lambda > 0$, $V, \xi, \bar{\mu}_0, q_0$
are measurable, `boltzmannWeight β V` is integrable, and $\bar{\mu}_0$ is positive on
$\mathbb{R}^n$. -/
theorem isReversible_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hμ_pos : ∀ z, 0 < μ₀Bar z) :
    (extendedMMKernel β V ξ lam μ₀Bar q₀).IsReversible (extendedTargetMeasure β V ξ lam) := by
  have hβlam : 0 ≤ β * lam := (mul_pos hβ hlam).le
  let W := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)
  let acc := extendedAcceptedDensity β V ξ lam μ₀Bar q₀
  let rej := extendedRejectionProb β V ξ lam μ₀Bar q₀
  let πE (w : W) := ENNReal.ofReal (extendedTargetPDF β V ξ lam w)
  have hacc := measurable_uncurry_extendedAcceptedDensity hβlam hV hξ hInt hμ hq
  have hπE : Measurable πE := (measurable_extendedTargetPDF hV hξ).ennreal_ofReal
  intro A B hA hB
  simp_rw [extendedMMKernel_apply' hβlam hV hξ hInt hμ hq _ hB,
    extendedMMKernel_apply' hβlam hV hξ hInt hμ hq _ hA]
  have hm_int (S : Set W) : Measurable (fun w ↦ ∫⁻ w' in S, acc w w' ∂(volume.prod volume)) :=
    hacc.lintegral_prod_right' (ν := (volume.prod volume).restrict S)
  rw [lintegral_add_left (hm_int B), lintegral_add_left (hm_int A)]
  congr 1
  · rw [extendedTargetMeasure_def,
      setLIntegral_withDensity_eq_setLIntegral_mul (volume.prod volume) hπE (hm_int B) hA,
      setLIntegral_withDensity_eq_setLIntegral_mul (volume.prod volume) hπE (hm_int A) hB]
    simp only [Pi.mul_apply]
    have hpull (S T : Set W) :
        (∫⁻ w in S, πE w * ∫⁻ w' in T, acc w w' ∂(volume.prod volume) ∂(volume.prod volume)) =
          ∫⁻ w in S, ∫⁻ w' in T, πE w * acc w w' ∂(volume.prod volume) ∂(volume.prod volume) :=
      lintegral_congr fun w ↦ (lintegral_const_mul (πE w) hacc.of_uncurry_left).symm
    rw [hpull A B, hpull B A]
    have hbal : (∫⁻ w in A, ∫⁻ w' in B, πE w * acc w w'
          ∂(volume.prod volume) ∂(volume.prod volume)) =
        ∫⁻ w in A, ∫⁻ w' in B, πE w' * acc w' w ∂(volume.prod volume) ∂(volume.prod volume) :=
      lintegral_congr fun w ↦ lintegral_congr fun w' ↦
        flux_balance_extendedAcceptedDensity hβ hlam hV hξ hInt (hμ_pos w.2) (hμ_pos w'.2)
    rw [hbal]
    exact lintegral_lintegral_swap
      (((hπE.comp measurable_snd).mul (hacc.comp measurable_swap)).aemeasurable)
  · have hind (S : Set W) :
        (fun w ↦ S.indicator (1 : W → ℝ≥0∞) w * rej w) = S.indicator rej := by
      ext w; by_cases hw : w ∈ S <;> simp [hw]
    rw [hind B, hind A, lintegral_indicator hB, lintegral_indicator hA,
      Measure.restrict_restrict hB, Measure.restrict_restrict hA, inter_comm]

/-- Stationarity (`Invariant`) of `extendedTargetMeasure β V ξ lam` under `extendedMMKernel`. -/
theorem invariant_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hμ_pos : ∀ z, 0 < μ₀Bar z)
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1) :
    (extendedMMKernel β V ξ lam μ₀Bar q₀).Invariant (extendedTargetMeasure β V ξ lam) := by
  have : IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) :=
    isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  exact (isReversible_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos).invariant

end ExtendedKernel

end Papers.arxiv_2003_11962
