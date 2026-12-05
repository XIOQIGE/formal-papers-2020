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

public import PaperLib.Probability.MonteCarlo.Ergodicity
public import Papers.arxiv_2003_11962.ReactionCoordinates
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Biased Simulation, Indirect Reconstruction, and Naive Non-Reversibility

This module formalizes the biased overdamped Langevin potential, the indirect reconstruction
distribution $\nu_\lambda(x; z)$, its scaled Weierstrass normalization constant $N_\lambda(z)$,
the Euler–Maruyama / Metropolis-adjusted Langevin algorithm (MALA) indirect reconstruction kernel
with $K \to \infty$ total-variation burn-in convergence, and the non-reversibility of the naive
microscopic-only indirect-reconstruction micro-macro MCMC transition kernel from
`arXiv:2003.11962v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_11962.biasedPotential`,
  `Papers.arxiv_2003_11962.integrable_boltzmannWeight_biasedPotential`,
  `Papers.arxiv_2003_11962.gradient_biasedPotential_scalarReactionCoord`.
* `Papers.arxiv_2003_11962.gaussianReactionKernelPDF`,
  `Papers.arxiv_2003_11962.indirectNormConst`,
  `Papers.arxiv_2003_11962.indirectReconstructPDF`,
  `Papers.arxiv_2003_11962.indirectReconstructMeasure`,
  `Papers.arxiv_2003_11962.indirectNormConst_eq_mul_integral_map_gibbsMeasure`,
  `Papers.arxiv_2003_11962.indirectNormConst_eq_integral_fiberBoltzmannIntegral`,
  `Papers.arxiv_2003_11962.indirectNormConst_eq_mul_integral_marginalReactionPDF`.
* `Papers.arxiv_2003_11962.biasedEMMean`, `Papers.arxiv_2003_11962.biasedEMProposalPDF`,
  `Papers.arxiv_2003_11962.biasedMALAKernel`,
  `Papers.arxiv_2003_11962.isReversible_biasedMALAKernel`,
  `Papers.arxiv_2003_11962.tendsto_tvDist_pow_biasedMALAKernel_zero`.
* `Papers.arxiv_2003_11962.naiveIndirectAcceptProb`,
  `Papers.arxiv_2003_11962.naiveIndirectAcceptedDensity`,
  `Papers.arxiv_2003_11962.naiveIndirectKernel`,
  `Papers.arxiv_2003_11962.naiveIndirectAcceptedDensity_mul_gibbsPDF_eq_lintegral_min`,
  `Papers.arxiv_2003_11962.not_isReversible_naiveIndirectKernel_harmonic`.

## Source correspondence

* `main2.tex`, :
  * , `\eqref{eq:constrainedsimulation}`,
    `\eqref{eq:constrainedsimulation_discrete}`: `biasedPotential`, `biasedEMMean`,
    `biasedEMProposalPDF`, `biasedMALAKernel`, `tendsto_tvDist_pow_biasedMALAKernel_zero`.
  * `\eqref{eq:constrainedinvariant}`, `\eqref{eq:normalizationconstant}`:
    `gaussianReactionKernelPDF`, `indirectNormConst`, `indirectReconstructPDF`,
    `indirectReconstructMeasure`, `indirectNormConst_eq_mul_integral_marginalReactionPDF`.
  * , `\eqref{eq:kernel_direct}`: `naiveIndirectAcceptProb`,
    `naiveIndirectAcceptedDensity`, `naiveIndirectKernel`,
    `naiveIndirectAcceptedDensity_mul_gibbsPDF_eq_lintegral_min`,
    `not_isReversible_naiveIndirectKernel_harmonic`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2003_11962

/-! ### Part 1: Biased Potential, Boltzmann Domination, and Scalar-Coordinate Gradient -/

section BiasedPotential

variable {d n : ℕ}

/-- Biased microscopic potential $V(x) + \frac{\lambda}{2} \lVert \xi(x) - z \rVert^2$ on
$\mathbb{R}^d$ pulling the reaction coordinate $\xi(x)$ toward $z \in \mathbb{R}^n$. -/
noncomputable def biasedPotential (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  V x + (lam / 2) * ‖ξ x - z‖ ^ 2

/-- Definitional unfolding of `biasedPotential`. -/
theorem biasedPotential_def (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    biasedPotential V ξ lam z = fun x ↦ V x + (lam / 2) * ‖ξ x - z‖ ^ 2 := rfl

/-- Pointwise evaluation of `biasedPotential`. -/
@[simp, grind =] theorem biasedPotential_apply (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    biasedPotential V ξ lam z x = V x + (lam / 2) * ‖ξ x - z‖ ^ 2 := rfl

/-- Borel measurability of `biasedPotential` when $V$ and $\xi$ are measurable. -/
theorem measurable_biasedPotential {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hV : Measurable V)
    (hξ : Measurable ξ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    Measurable (biasedPotential V ξ lam z) :=
  hV.add (measurable_const.mul (((hξ.sub measurable_const).norm).pow_const 2))

/-- Pointwise Boltzmann weight domination: when $\beta \lambda \ge 0$, the quadratic penalty only
decreases the unnormalized Boltzmann weight. -/
theorem boltzmannWeight_biasedPotential_le {β lam : ℝ} (hβlam : 0 ≤ β * lam)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    boltzmannWeight β (biasedPotential V ξ lam z) x ≤ boltzmannWeight β V x := by
  rw [boltzmannWeight_apply, boltzmannWeight_apply, biasedPotential_apply]
  have hnn : 0 ≤ (β * lam / 2) * ‖ξ x - z‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  exact Real.exp_le_exp.mpr (by linarith)

/-- Lebesgue integrability of the biased Boltzmann weight whenever $\xi$ is measurable,
$\beta \lambda \ge 0$, and `boltzmannWeight β V` is integrable. -/
theorem integrable_boltzmannWeight_biasedPotential {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    (hβlam : 0 ≤ β * lam) (hInt : Integrable (boltzmannWeight β V) volume)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (boltzmannWeight β (biasedPotential V ξ lam z)) volume := by
  have hfac : boltzmannWeight β (biasedPotential V ξ lam z) =
      fun x ↦ boltzmannWeight β V x * Real.exp (-(β * lam / 2) * ‖ξ x - z‖ ^ 2) := by
    ext x; rw [boltzmannWeight_apply, boltzmannWeight_apply, biasedPotential_apply, ← Real.exp_add]
    congr 1; ring
  have hm : Measurable (fun x ↦ Real.exp (-(β * lam / 2) * ‖ξ x - z‖ ^ 2)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (((hξ.sub measurable_const).norm).pow_const 2))
  refine hInt.mono' (hfac ▸ hInt.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (boltzmannWeight_pos _ _ x)]
  exact boltzmannWeight_biasedPotential_le hβlam V ξ z x

/-- Gradient of `biasedPotential` for a scalar reaction coordinate $\xi_0 : \mathbb{R}^d \to
\mathbb{R}$: $\nabla\bigl(V + \frac{\lambda}{2}\lVert \xi(x) - z_0\rVert^2\bigr)(x) =
\nabla V(x) + \lambda(\xi_0(x) - z_0)\,\nabla \xi_0(x)$. -/
theorem gradient_biasedPotential_scalarReactionCoord
    {V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V x) (hξ₀ : DifferentiableAt ℝ ξ₀ x) (lam z₀ : ℝ) :
    gradient (biasedPotential V (scalarReactionCoord ξ₀) lam (EuclideanSpace.single 0 z₀)) x =
      gradient V x + (lam * (ξ₀ x - z₀)) • gradient ξ₀ x := by
  have hfun : biasedPotential V (scalarReactionCoord ξ₀) lam (EuclideanSpace.single 0 z₀) =
      fun y ↦ V y + (lam / 2) * (ξ₀ y - z₀) ^ 2 := by
    ext y; rw [biasedPotential_apply, scalarReactionCoord_apply, ← PiLp.single_sub,
      PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  rw [hfun]
  have hsub : HasFDerivAt (fun y ↦ ξ₀ y - z₀) (InnerProductSpace.toDual ℝ _ (gradient ξ₀ x)) x := by
    simpa using hξ₀.hasGradientAt.hasFDerivAt.sub_const z₀
  have hsq : HasFDerivAt (fun y ↦ (ξ₀ y - z₀) ^ 2)
      ((2 * (ξ₀ x - z₀)) • InnerProductSpace.toDual ℝ _ (gradient ξ₀ x)) x := by
    convert hsub.mul hsub using 1
    · ext y; simp only [Pi.mul_apply]; ring
    · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hpen : HasFDerivAt (fun y ↦ (lam / 2) * (ξ₀ y - z₀) ^ 2)
      (InnerProductSpace.toDual ℝ _ ((lam * (ξ₀ x - z₀)) • gradient ξ₀ x)) x := by
    convert hsq.const_mul (lam / 2) using 1; rw [map_smul, smul_smul]; congr 1; ring
  have htot : HasGradientAt (fun y ↦ V y + (lam / 2) * (ξ₀ y - z₀) ^ 2)
      (gradient V x + (lam * (ξ₀ x - z₀)) • gradient ξ₀ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hV.hasGradientAt.hasFDerivAt.add hpen
  exact htot.gradient

end BiasedPotential

/-! ### Part 2: Gaussian Reaction Kernel, $N_\lambda(z)$, and Indirect Reconstruction -/

section IndirectReconstruction

/-- Normalized isotropic Gaussian reaction factor
$\bigl(\frac{\lambda \beta}{2\pi}\bigr)^{n/2} \exp\bigl(-\frac{\lambda \beta}{2}
\lVert u - z \rVert^2\bigr)$ on $\mathbb{R}^n$. -/
noncomputable def gaussianReactionKernelPDF (n : ℕ) (β lam : ℝ)
    (u z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) * Real.exp (-(lam * β / 2) * ‖u - z‖ ^ 2)

/-- Definitional unfolding of `gaussianReactionKernelPDF`. -/
theorem gaussianReactionKernelPDF_def (n : ℕ) (β lam : ℝ) :
    gaussianReactionKernelPDF n β lam = fun u z ↦
      (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) * Real.exp (-(lam * β / 2) * ‖u - z‖ ^ 2) := rfl

/-- Pointwise evaluation of `gaussianReactionKernelPDF`. -/
@[simp, grind =] theorem gaussianReactionKernelPDF_apply (n : ℕ) (β lam : ℝ)
    (u z : EuclideanSpace ℝ (Fin n)) :
    gaussianReactionKernelPDF n β lam u z =
      (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) * Real.exp (-(lam * β / 2) * ‖u - z‖ ^ 2) := rfl

variable {d n : ℕ}

/-- Strict positivity of `gaussianReactionKernelPDF` when $\beta > 0$ and $\lambda > 0$. -/
theorem gaussianReactionKernelPDF_pos {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (u z : EuclideanSpace ℝ (Fin n)) : 0 < gaussianReactionKernelPDF n β lam u z := by
  rw [gaussianReactionKernelPDF_apply]; positivity

/-- Nonnegativity of `gaussianReactionKernelPDF` when $\beta \lambda \ge 0$. -/
theorem gaussianReactionKernelPDF_nonneg {β lam : ℝ} (hβlam : 0 ≤ lam * β)
    (u z : EuclideanSpace ℝ (Fin n)) : 0 ≤ gaussianReactionKernelPDF n β lam u z := by
  rw [gaussianReactionKernelPDF_apply]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hβlam (by positivity)) _) (Real.exp_nonneg _)

/-- Symmetry of `gaussianReactionKernelPDF` in $u$ and $z$. -/
theorem gaussianReactionKernelPDF_symm (n : ℕ) (β lam : ℝ) (u z : EuclideanSpace ℝ (Fin n)) :
    gaussianReactionKernelPDF n β lam u z = gaussianReactionKernelPDF n β lam z u := by
  rw [gaussianReactionKernelPDF_apply, gaussianReactionKernelPDF_apply, norm_sub_rev]

/-- Joint Borel measurability of `gaussianReactionKernelPDF`. -/
theorem measurable_uncurry_gaussianReactionKernelPDF (n : ℕ) (β lam : ℝ) :
    Measurable (Function.uncurry (gaussianReactionKernelPDF n β lam)) := by
  change Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) * Real.exp (-(lam * β / 2) * ‖p.1 - p.2‖ ^ 2))
  exact measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul (((measurable_fst.sub measurable_snd).norm).pow_const 2)))

/-- Exact identification of `gaussianReactionKernelPDF` with
`TauCeti.Probability.multivariateGaussianPDFReal` of mean $z$ and covariance
$(\lambda \beta)^{-1} I_n$ for $\beta > 0$ and $\lambda > 0$. -/
theorem gaussianReactionKernelPDF_eq_multivariateGaussianPDFReal {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (u z : EuclideanSpace ℝ (Fin n)) :
    gaussianReactionKernelPDF n β lam u z = TauCeti.Probability.multivariateGaussianPDFReal z
      ((lam * β)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) u := by
  have hlb : 0 < lam * β := mul_pos hlam hβ
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [gaussianReactionKernelPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
  have hdet : ((lam * β)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).det = ((lam * β)⁻¹) ^ n := by simp
  have hinv : (((lam * β)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin (u - z) =
      (lam * β) • (u - z) := by
    have hmat : ((lam * β)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        (lam * β) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hlb.ne', one_smul,
        mul_one])
    rw [hmat, map_smul]; simp
  have hquad : -⟪u - z, (((lam * β)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin (u - z)⟫
      / 2 = -(lam * β / 2) * ‖u - z‖ ^ 2 := by
    rw [hinv, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hpref : (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) =
      (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        ((lam * β)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) := by
    rw [hcard, hdet, ← Real.rpow_natCast ((lam * β)⁻¹) n,
      ← Real.rpow_mul (inv_nonneg.mpr hlb.le), Real.inv_rpow hlb.le,
      show (n : ℝ) * (-(1 : ℝ) / 2) = -((n : ℝ) / 2) by ring, Real.rpow_neg hlb.le, inv_inv,
      show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring,
      Real.div_rpow hlb.le h2pi.le, Real.rpow_neg h2pi.le, div_eq_mul_inv, mul_comm]
  rw [hpref, hquad]

private lemma integrable_and_lintegral_gaussianReactionKernelPDF {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun u ↦ gaussianReactionKernelPDF n β lam u z) volume ∧
      ∫⁻ u, ENNReal.ofReal (gaussianReactionKernelPDF n β lam u z) = 1 := by
  let S : Matrix (Fin n) (Fin n) ℝ := (lam * β)⁻¹ • 1
  have hS : S.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (mul_pos hlam hβ))
  have hprob : ∫⁻ u, TauCeti.Probability.multivariateGaussianPDF z S u = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      (congrArg (fun M : Measure (EuclideanSpace ℝ (Fin n)) ↦ M univ)
        (TauCeti.Probability.multivariateGaussian_eq_withDensity hS z)).symm
  have hl : ∫⁻ u, ENNReal.ofReal (gaussianReactionKernelPDF n β lam u z) = 1 :=
    (lintegral_congr fun u ↦ by
      rw [gaussianReactionKernelPDF_eq_multivariateGaussianPDFReal hβ hlam u z,
        TauCeti.Probability.multivariateGaussianPDF_def]).trans hprob
  refine ⟨⟨(measurable_uncurry_gaussianReactionKernelPDF n β lam).of_uncurry_right
    |>.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun u ↦ (gaussianReactionKernelPDF_pos hβ hlam u z).le)).mpr
      (hl ▸ ENNReal.one_lt_top)⟩, hl⟩

/-- Unit integral of `gaussianReactionKernelPDF` in its first argument when $\beta > 0$ and
$\lambda > 0$. -/
theorem integral_gaussianReactionKernelPDF_left {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (z : EuclideanSpace ℝ (Fin n)) :
    ∫ u, gaussianReactionKernelPDF n β lam u z = 1 := by
  obtain ⟨hInt, hl⟩ := integrable_and_lintegral_gaussianReactionKernelPDF hβ hlam z
  have htr := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ fun u ↦ (gaussianReactionKernelPDF_pos hβ hlam u z).le)).trans hl)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun u ↦
    (gaussianReactionKernelPDF_pos hβ hlam u z).le), ENNReal.toReal_one] at htr

/-- Unit integral of `gaussianReactionKernelPDF` in its second argument when $\beta > 0$ and
$\lambda > 0$. -/
theorem integral_gaussianReactionKernelPDF_right {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (u : EuclideanSpace ℝ (Fin n)) :
    ∫ z, gaussianReactionKernelPDF n β lam u z = 1 := by
  simp_rw [gaussianReactionKernelPDF_symm n β lam u]
  exact integral_gaussianReactionKernelPDF_left hβ hlam u

/-- Normalization constant $N_\lambda(z) = \int_{\mathbb{R}^d}
\bigl(\frac{\lambda \beta}{2\pi}\bigr)^{n/2} \exp\bigl(-\frac{\lambda \beta}{2}
\lVert \xi(x) - z \rVert^2\bigr) \exp(-\beta V(x))\,\mathrm{d}x$ of the indirect reconstruction
distribution. -/
noncomputable def indirectNormConst (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x

/-- Definitional unfolding of `indirectNormConst`. -/
theorem indirectNormConst_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    indirectNormConst β V ξ lam =
      fun z ↦ ∫ x, gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x := rfl

/-- Pointwise evaluation of `indirectNormConst`. -/
@[simp, grind =] theorem indirectNormConst_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    indirectNormConst β V ξ lam z =
      ∫ x, gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x := rfl

/-- Identification of `indirectNormConst` with the Gaussian prefactor times the partition function
of `biasedPotential`. -/
theorem indirectNormConst_eq_mul_partitionFunction_biasedPotential (β : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    indirectNormConst β V ξ lam z = (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) *
      partitionFunction β (biasedPotential V ξ lam z) := by
  rw [indirectNormConst_apply, partitionFunction_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [gaussianReactionKernelPDF_apply, boltzmannWeight_apply, boltzmannWeight_apply,
    biasedPotential_apply, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Strict positivity of `indirectNormConst` when $\beta > 0$, $\lambda > 0$, $V$ and $\xi$ are
measurable, and `boltzmannWeight β V` is integrable. -/
theorem indirectNormConst_pos {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    0 < indirectNormConst β V ξ lam z := by
  rw [indirectNormConst_eq_mul_partitionFunction_biasedPotential]
  have hIntB : Integrable (boltzmannWeight β (biasedPotential V ξ lam z)) volume :=
    hInt.mono'
      (measurable_boltzmannWeight β (measurable_biasedPotential hV hξ lam z)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (boltzmannWeight_pos _ _ x)]
        exact boltzmannWeight_biasedPotential_le (mul_pos hβ hlam).le V ξ z x)
  exact mul_pos (by positivity) (partitionFunction_pos hIntB)

/-- Uniform upper bound $N_\lambda(z) \le (\frac{\lambda \beta}{2\pi})^{n/2} Z_V$ when
$\beta \lambda \ge 0$ and `boltzmannWeight β V` is integrable. -/
theorem indirectNormConst_le {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hβlam : 0 ≤ β * lam)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    indirectNormConst β V ξ lam z ≤
      (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) * partitionFunction β V := by
  rw [indirectNormConst_eq_mul_partitionFunction_biasedPotential]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (div_nonneg (by linarith) (by positivity)) _)
  exact integral_mono (integrable_boltzmannWeight_biasedPotential hξ hβlam hInt z) hInt
    (boltzmannWeight_biasedPotential_le hβlam V ξ z)

/-- Continuity of `indirectNormConst` in $z \in \mathbb{R}^n$ via dominated convergence when
$\beta \lambda \ge 0$, $\xi$ is measurable, and `boltzmannWeight β V` is integrable. -/
theorem continuous_indirectNormConst {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hβlam : 0 ≤ β * lam) (hInt : Integrable (boltzmannWeight β V) volume) :
    Continuous (indirectNormConst β V ξ lam) := by
  have hlb : 0 ≤ lam * β := by linarith
  let c : ℝ := (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (div_nonneg hlb (by positivity)) _
  refine continuous_iff_continuousAt.mpr fun z₀ ↦
    continuousAt_of_dominated (bound := fun x ↦ c * boltzmannWeight β V x) ?_ ?_
      (hInt.const_mul c) ?_
  · exact Eventually.of_forall fun z ↦ (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (((hξ.sub measurable_const).norm).pow_const 2)))).aestronglyMeasurable
      |>.mul hInt.aestronglyMeasurable
  · refine Eventually.of_forall fun z ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (gaussianReactionKernelPDF_nonneg hlb (ξ x) z) (boltzmannWeight_nonneg β V x))]
    refine mul_le_mul_of_nonneg_right ?_ (boltzmannWeight_nonneg β V x)
    rw [gaussianReactionKernelPDF_apply]
    have hexp : Real.exp (-(lam * β / 2) * ‖ξ x - z‖ ^ 2) ≤ 1 := by
      have hnn : 0 ≤ (lam * β / 2) * ‖ξ x - z‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    simpa [c] using mul_le_mul_of_nonneg_left hexp hc_nn
  · refine ae_of_all _ fun x ↦ ?_
    exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2)))).mul
      continuous_const : Continuous fun z ↦
        gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x)).continuousAt

/-- Borel measurability of `indirectNormConst` when $\beta \lambda \ge 0$, $\xi$ is measurable,
and `boltzmannWeight β V` is integrable. -/
theorem measurable_indirectNormConst {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hβlam : 0 ≤ β * lam) (hInt : Integrable (boltzmannWeight β V) volume) :
    Measurable (indirectNormConst β V ξ lam) :=
  (continuous_indirectNormConst hξ hβlam hInt).measurable

/-- Fubini normalization $\int_{\mathbb{R}^n} N_\lambda(z)\,\mathrm{d}z = Z_V$ when $\beta > 0$,
$\lambda > 0$, $\xi$ is measurable, and `boltzmannWeight β V` is integrable. -/
theorem integral_indirectNormConst_eq_partitionFunction {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    ∫ z, indirectNormConst β V ξ lam z = partitionFunction β V := by
  let f (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
    gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x
  have hF_meas : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume) :=
    (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((((hξ.comp measurable_fst).sub measurable_snd).norm).pow_const 2)))).aestronglyMeasurable
      |>.mul (hInt.aestronglyMeasurable.comp_fst)
  have hF_lint : ∫⁻ p, ‖Function.uncurry f p‖ₑ ∂(volume.prod volume) < ⊤ := by
    rw [lintegral_prod _ hF_meas.eNorm]
    have hinner (x : EuclideanSpace ℝ (Fin d)) : ∫⁻ z, ‖f x z‖ₑ = ‖boltzmannWeight β V x‖ₑ := by
      have hpos (z) := (gaussianReactionKernelPDF_pos hβ hlam (ξ x) z).le
      have hbw := boltzmannWeight_nonneg β V x
      have heq (z) : ‖f x z‖ₑ = ENNReal.ofReal (boltzmannWeight β V x) *
          ENNReal.ofReal (gaussianReactionKernelPDF n β lam (ξ x) z) := by
        dsimp only [f]; rw [← ofReal_norm, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hpos z) hbw), ENNReal.ofReal_mul (hpos z), mul_comm]
      have hl_z : ∫⁻ z, ENNReal.ofReal (gaussianReactionKernelPDF n β lam (ξ x) z) = 1 := by
        simp_rw [gaussianReactionKernelPDF_symm n β lam (ξ x)]
        exact (integrable_and_lintegral_gaussianReactionKernelPDF hβ hlam (ξ x)).2
      simp_rw [heq]
      rw [lintegral_const_mul _
        ((measurable_uncurry_gaussianReactionKernelPDF n β lam).of_uncurry_left.ennreal_ofReal),
        hl_z, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hbw]
    dsimp only [Function.uncurry]; simp_rw [hinner]; exact hInt.hasFiniteIntegral
  have hF_int : Integrable (Function.uncurry f) (volume.prod volume) := ⟨hF_meas, hF_lint⟩
  have hswap := integral_integral_swap hF_int
  dsimp only [f] at hswap
  rw [indirectNormConst_def, ← hswap, partitionFunction_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [integral_mul_const, integral_gaussianReactionKernelPDF_right hβ hlam (ξ x),
    one_mul]

/-- Indirect reconstruction Lebesgue probability density $\nu_\lambda(x; z) =
N_\lambda(z)^{-1} \bigl(\frac{\lambda \beta}{2\pi}\bigr)^{n/2} \exp(-\beta V(x))
\exp\bigl(-\frac{\lambda \beta}{2}\lVert \xi(x) - z \rVert^2\bigr)$ on $\mathbb{R}^d$. -/
noncomputable def indirectReconstructPDF (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (indirectNormConst β V ξ lam z)⁻¹ *
    (gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x)

/-- Definitional unfolding of `indirectReconstructPDF`. -/
theorem indirectReconstructPDF_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    indirectReconstructPDF β V ξ lam z = fun x ↦ (indirectNormConst β V ξ lam z)⁻¹ *
      (gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x) := rfl

/-- Pointwise evaluation of `indirectReconstructPDF`. -/
@[simp, grind =] theorem indirectReconstructPDF_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    indirectReconstructPDF β V ξ lam z x = (indirectNormConst β V ξ lam z)⁻¹ *
      (gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x) := rfl

/-- Strict positivity of `indirectReconstructPDF` when $\beta > 0$, $\lambda > 0$, $V$ and $\xi$
are measurable, and `boltzmannWeight β V` is integrable. -/
theorem indirectReconstructPDF_pos {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    0 < indirectReconstructPDF β V ξ lam z x :=
  mul_pos (inv_pos.mpr (indirectNormConst_pos hβ hlam hV hξ hInt z))
    (mul_pos (gaussianReactionKernelPDF_pos hβ hlam (ξ x) z) (boltzmannWeight_pos β V x))

/-- Nonnegativity of `indirectReconstructPDF` when $\beta \lambda \ge 0$. -/
theorem indirectReconstructPDF_nonneg {β lam : ℝ} (hβlam : 0 ≤ β * lam)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ indirectReconstructPDF β V ξ lam z x := by
  have hlb : 0 ≤ lam * β := by linarith
  exact mul_nonneg (inv_nonneg.mpr (integral_nonneg fun y ↦
    mul_nonneg (gaussianReactionKernelPDF_nonneg hlb (ξ y) z) (boltzmannWeight_nonneg β V y)))
    (mul_nonneg (gaussianReactionKernelPDF_nonneg hlb (ξ x) z) (boltzmannWeight_nonneg β V x))

/-- Joint Borel measurability of `indirectReconstructPDF` in $(z, x)$ when $\beta \lambda \ge 0$,
$V$ and $\xi$ are measurable, and `boltzmannWeight β V` is integrable. -/
theorem measurable_uncurry_indirectReconstructPDF {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hβlam : 0 ≤ β * lam)
    (hV : Measurable V) (hξ : Measurable ξ) (hInt : Integrable (boltzmannWeight β V) volume) :
    Measurable (Function.uncurry (indirectReconstructPDF β V ξ lam)) := by
  change Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
    (indirectNormConst β V ξ lam p.1)⁻¹ *
      (gaussianReactionKernelPDF n β lam (ξ p.2) p.1 * boltzmannWeight β V p.2))
  exact ((measurable_indirectNormConst hξ hβlam hInt).inv.comp measurable_fst).mul
    ((measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((((hξ.comp measurable_snd).sub measurable_fst).norm).pow_const 2)))).mul
      ((measurable_boltzmannWeight β hV).comp measurable_snd))

/-- Exact cancellation of the Gaussian prefactor: `indirectReconstructPDF` coincides with the
normalized Gibbs density of `biasedPotential` when $\beta > 0$ and $\lambda > 0$. -/
theorem indirectReconstructPDF_eq_gibbsPDF_biasedPotential {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    indirectReconstructPDF β V ξ lam z x = gibbsPDF β (biasedPotential V ξ lam z) x := by
  let c : ℝ := (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2)
  have hc : c ≠ 0 := (by positivity : 0 < c).ne'
  have hnum : gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x =
      c * boltzmannWeight β (biasedPotential V ξ lam z) x := by
    rw [gaussianReactionKernelPDF_apply, boltzmannWeight_apply, boltzmannWeight_apply,
      biasedPotential_apply, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [indirectReconstructPDF_apply, indirectNormConst_eq_mul_partitionFunction_biasedPotential,
    hnum, gibbsPDF_apply, mul_inv]
  calc (c⁻¹ * (partitionFunction β (biasedPotential V ξ lam z))⁻¹) *
        (c * boltzmannWeight β (biasedPotential V ξ lam z) x)
      = (c⁻¹ * c) * ((partitionFunction β (biasedPotential V ξ lam z))⁻¹ *
          boltzmannWeight β (biasedPotential V ξ lam z) x) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]

/-- Unit normalization $\int_{\mathbb{R}^d} \nu_\lambda(x; z)\,\mathrm{d}x = 1$ of
`indirectReconstructPDF`. -/
theorem integral_indirectReconstructPDF_eq_one {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    ∫ x, indirectReconstructPDF β V ξ lam z x = 1 := by
  simp_rw [indirectReconstructPDF_eq_gibbsPDF_biasedPotential hβ hlam V ξ z]
  exact integral_gibbsPDF_eq_one
    (integrable_boltzmannWeight_biasedPotential hξ (mul_pos hβ hlam).le hInt z)

/-- Indirect reconstruction probability measure $\nu_\lambda(\cdot; z)$ on $\mathbb{R}^d$, defined
as the Gibbs measure of `biasedPotential V ξ lam z`. -/
noncomputable def indirectReconstructMeasure (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  gibbsMeasure β (biasedPotential V ξ lam z)

/-- Definitional unfolding of `indirectReconstructMeasure`. -/
theorem indirectReconstructMeasure_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    indirectReconstructMeasure β V ξ lam z = gibbsMeasure β (biasedPotential V ξ lam z) := rfl

/-- `indirectReconstructMeasure` is a probability measure whenever $\xi$ is measurable,
$\beta \lambda \ge 0$, and `boltzmannWeight β V` is integrable. -/
theorem isProbabilityMeasure_indirectReconstructMeasure {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hβlam : 0 ≤ β * lam)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (indirectReconstructMeasure β V ξ lam z) :=
  isProbabilityMeasure_gibbsMeasure (integrable_boltzmannWeight_biasedPotential hξ hβlam hInt z)

/-- Identification of `indirectReconstructMeasure` with `volume.withDensity` weighted by
`indirectReconstructPDF` when $\beta > 0$ and $\lambda > 0$. -/
theorem indirectReconstructMeasure_eq_withDensity_indirectReconstructPDF {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    indirectReconstructMeasure β V ξ lam z =
      volume.withDensity (fun x ↦ ENNReal.ofReal (indirectReconstructPDF β V ξ lam z x)) := by
  rw [indirectReconstructMeasure_def, gibbsMeasure_eq_withDensity_gibbsPDF
    (measurable_biasedPotential hV hξ lam z)
    (integrable_boltzmannWeight_biasedPotential hξ (mul_pos hβ hlam).le hInt z)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [indirectReconstructPDF_eq_gibbsPDF_biasedPotential hβ hlam V ξ z x]

/-- Bochner expectation of $f : \mathbb{R}^d \to \mathbb{R}$ against `indirectReconstructMeasure`
equals $\int_{\mathbb{R}^d} f(x)\,\nu_\lambda(x; z)\,\mathrm{d}x$. -/
theorem integral_indirectReconstructMeasure {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂(indirectReconstructMeasure β V ξ lam z) =
      ∫ x, f x * indirectReconstructPDF β V ξ lam z x := by
  rw [indirectReconstructMeasure_def, integral_gibbsMeasure
    (measurable_biasedPotential hV hξ lam z)
    (integrable_boltzmannWeight_biasedPotential hξ (mul_pos hβ hlam).le hInt z) f]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [indirectReconstructPDF_eq_gibbsPDF_biasedPotential hβ hlam V ξ z x]

/-- Measure-theoretic scaled Weierstrass transform identity: $N_\lambda(z)$ equals $Z_V$ times the
expectation of `gaussianReactionKernelPDF` under the pushforward `(gibbsMeasure β V).map ξ`. -/
theorem indirectNormConst_eq_mul_integral_map_gibbsMeasure {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    indirectNormConst β V ξ lam z = partitionFunction β V *
      ∫ u, gaussianReactionKernelPDF n β lam u z ∂((gibbsMeasure β V).map ξ) := by
  have hZ : 0 < partitionFunction β V := partitionFunction_pos hInt
  have hg_m : AEStronglyMeasurable (fun u ↦ gaussianReactionKernelPDF n β lam u z)
      ((gibbsMeasure β V).map ξ) :=
    (measurable_uncurry_gaussianReactionKernelPDF n β lam).of_uncurry_right.aestronglyMeasurable
  rw [integral_map hξ.aemeasurable hg_m, integral_gibbsMeasure hV hInt, ← integral_const_mul,
    indirectNormConst_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [gibbsPDF_apply]
  calc gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x
      = (partitionFunction β V * (partitionFunction β V)⁻¹) *
          (gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x) := by
        rw [mul_inv_cancel₀ hZ.ne', one_mul]
    _ = _ := by ring

/-- Co-area representation of $N_\lambda(z)$ as the convolution of `gaussianReactionKernelPDF`
with `fiberBoltzmannIntegral`. -/
theorem indirectNormConst_eq_integral_fiberBoltzmannIntegral {K : ℝ≥0} {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    indirectNormConst β V ξ lam z =
      ∫ u, gaussianReactionKernelPDF n β lam u z * fiberBoltzmannIntegral β V ξ u := by
  have hf_int : Integrable
      (fun x ↦ gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x) volume := by
    let c : ℝ := (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2)
    have hrew : (fun x ↦ gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x) =
        fun x ↦ c * boltzmannWeight β (biasedPotential V ξ lam z) x := by
      ext x; rw [gaussianReactionKernelPDF_apply, boltzmannWeight_apply, boltzmannWeight_apply,
        biasedPotential_apply, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hrew]
    exact (integrable_boltzmannWeight_biasedPotential hξ.continuous.measurable
      (mul_pos hβ hlam).le hInt z).const_mul c
  rw [indirectNormConst_apply, integral_eq_integral_reactionLevelSet hnd hξ hJ hf_int]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hpull : ∫ x in reactionLevelSet ξ u, (coareaJacobian ξ x)⁻¹ *
        (gaussianReactionKernelPDF n β lam (ξ x) z * boltzmannWeight β V x) ∂μHE[d - n] =
      ∫ x in reactionLevelSet ξ u, gaussianReactionKernelPDF n β lam u z *
        ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x) ∂μHE[d - n] :=
    setIntegral_congr_fun ((measurableSet_singleton u).preimage hξ.continuous.measurable)
      fun x hx ↦ by rw [mem_reactionLevelSet.mp hx]; ring
  rw [hpull, integral_const_mul, fiberBoltzmannIntegral_apply]

/-- Scaled Weierstrass convolution representation of $N_\lambda(z)$ against
`marginalReactionPDF`. -/
theorem indirectNormConst_eq_mul_integral_marginalReactionPDF {K : ℝ≥0} {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    indirectNormConst β V ξ lam z = partitionFunction β V *
      ∫ u, gaussianReactionKernelPDF n β lam u z * marginalReactionPDF β V ξ u := by
  have hZ : 0 < partitionFunction β V := partitionFunction_pos hInt
  rw [indirectNormConst_eq_integral_fiberBoltzmannIntegral hβ hlam hnd hξ hJ hInt z,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [marginalReactionPDF_apply]
  calc gaussianReactionKernelPDF n β lam u z * fiberBoltzmannIntegral β V ξ u
      = (partitionFunction β V * (partitionFunction β V)⁻¹) *
          (gaussianReactionKernelPDF n β lam u z * fiberBoltzmannIntegral β V ξ u) := by
        rw [mul_inv_cancel₀ hZ.ne', one_mul]
    _ = _ := by ring

end IndirectReconstruction

/-! ### Part 3: Biased Euler–Maruyama Proposal and $K$-Step MALA Burn-In -/

section BiasedMALA

variable {d n : ℕ}

/-- Drift-shifted Euler–Maruyama mean $x - \delta t\,\nabla\bigl(V + \frac{\lambda}{2}
\lVert \xi - z \rVert^2\bigr)(x)$ of the biased overdamped Langevin step. -/
noncomputable def biasedEMMean (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - dt • gradient (biasedPotential V ξ lam z) x

/-- Definitional unfolding of `biasedEMMean`. -/
theorem biasedEMMean_def (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    biasedEMMean V ξ lam dt z = fun x ↦ x - dt • gradient (biasedPotential V ξ lam z) x := rfl

/-- Pointwise evaluation of `biasedEMMean`. -/
@[simp, grind =] theorem biasedEMMean_apply (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    biasedEMMean V ξ lam dt z x = x - dt • gradient (biasedPotential V ξ lam z) x := rfl

/-- Scalar-reaction-coordinate expansion of `biasedEMMean`: when $V$ and $\xi_0$ are differentiable
at $x$, `biasedEMMean` equals $x - \delta t\,\nabla V(x) - \lambda(\xi_0(x) - z_0)\,\delta t\,
\nabla \xi_0(x)$. -/
theorem biasedEMMean_scalarReactionCoord {V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x) (hξ₀ : DifferentiableAt ℝ ξ₀ x)
    (lam dt z₀ : ℝ) :
    biasedEMMean V (scalarReactionCoord ξ₀) lam dt (EuclideanSpace.single 0 z₀) x =
      x - dt • gradient V x - (lam * (ξ₀ x - z₀) * dt) • gradient ξ₀ x := by
  rw [biasedEMMean_apply, gradient_biasedPotential_scalarReactionCoord hV hξ₀ lam z₀,
    smul_add, smul_smul, sub_add_eq_sub_sub, mul_comm dt]

/-- Euler–Maruyama Gaussian transition density $q_{\mathrm{EM}}(x' \mid x)$ on $\mathbb{R}^d$ with
mean `biasedEMMean V ξ lam dt z x` and isotropic covariance $2\beta^{-1}\delta t\,I_d$. -/
noncomputable def biasedEMProposalPDF (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (biasedEMMean V ξ lam dt z x)
    ((2 * β⁻¹ * dt) • (1 : Matrix (Fin d) (Fin d) ℝ)) x'

/-- Definitional unfolding of `biasedEMProposalPDF`. -/
theorem biasedEMProposalPDF_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    biasedEMProposalPDF β V ξ lam dt z = fun x x' ↦
      TauCeti.Probability.multivariateGaussianPDFReal (biasedEMMean V ξ lam dt z x)
        ((2 * β⁻¹ * dt) • (1 : Matrix (Fin d) (Fin d) ℝ)) x' := rfl

/-- Pointwise evaluation of `biasedEMProposalPDF`. -/
@[simp, grind =] theorem biasedEMProposalPDF_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (x x' : EuclideanSpace ℝ (Fin d)) :
    biasedEMProposalPDF β V ξ lam dt z x x' =
      TauCeti.Probability.multivariateGaussianPDFReal (biasedEMMean V ξ lam dt z x)
        ((2 * β⁻¹ * dt) • (1 : Matrix (Fin d) (Fin d) ℝ)) x' := rfl

/-- Strict positivity of `biasedEMProposalPDF` everywhere on $\mathbb{R}^d \times \mathbb{R}^d$
when $\beta > 0$ and $\delta t > 0$. -/
theorem biasedEMProposalPDF_pos {β dt : ℝ} (hβ : 0 < β) (hdt : 0 < dt)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} {z : EuclideanSpace ℝ (Fin n)} (x x' : EuclideanSpace ℝ (Fin d)) :
    0 < biasedEMProposalPDF β V ξ lam dt z x x' :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (Matrix.PosDef.one.smul (by positivity)).det_pos _ x'

/-- Joint Borel measurability of `biasedEMProposalPDF` when `biasedEMMean V ξ lam dt z` is
measurable. -/
theorem measurable_uncurry_biasedEMProposalPDF {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hm : Measurable (biasedEMMean V ξ lam dt z)) :
    Measurable (Function.uncurry (biasedEMProposalPDF β V ξ lam dt z)) := by
  let S : Matrix (Fin d) (Fin d) ℝ := (2 * β⁻¹ * dt) • 1
  have hfn : Function.uncurry (biasedEMProposalPDF β V ξ lam dt z) = fun p ↦
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪p.2 - biasedEMMean V ξ lam dt z p.1,
          S⁻¹.toEuclideanLin (p.2 - biasedEMMean V ξ lam dt z p.1)⟫ / 2) := by
    ext ⟨x, x'⟩; simp [biasedEMProposalPDF_apply,
      TauCeti.Probability.multivariateGaussianPDFReal_def, S]
  rw [hfn]
  have hdiff : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.2 - biasedEMMean V ξ lam dt z p.1) := measurable_snd.sub (hm.comp measurable_fst)
  have hlin := (LinearMap.continuous_of_finiteDimensional S⁻¹.toEuclideanLin).measurable.comp hdiff
  exact measurable_const.mul (Real.continuous_exp.measurable.comp
    (((continuous_inner.measurable.comp (hdiff.prodMk hlin)).neg).div_const 2))

/-- Unit normalization $\int_{\mathbb{R}^d} q_{\mathrm{EM}}(x' \mid x)\,\mathrm{d}x' = 1$ for
$\beta > 0$ and $\delta t > 0$. -/
theorem lintegral_biasedEMProposalPDF_eq_one {β dt : ℝ} (hβ : 0 < β) (hdt : 0 < dt)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} {z : EuclideanSpace ℝ (Fin n)} (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x', ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt z x x') = 1 := by
  have hS : ((2 * β⁻¹ * dt) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  simpa [withDensity_apply _ MeasurableSet.univ, TauCeti.Probability.multivariateGaussianPDF_def,
    biasedEMProposalPDF_apply] using (congrArg (fun M : Measure (EuclideanSpace ℝ (Fin d)) ↦ M univ)
      (TauCeti.Probability.multivariateGaussian_eq_withDensity hS
        (biasedEMMean V ξ lam dt z x))).symm

/-- Cancellation of $N_\lambda(z)$ and the Gaussian prefactor in the MALA acceptance ratio. -/
theorem mhAcceptProb_indirectReconstructPDF_eq_boltzmannWeight {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (z : EuclideanSpace ℝ (Fin n)) (x x' : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.mhAcceptProb (fun y ↦ ENNReal.ofReal (indirectReconstructPDF β V ξ lam z y))
        (fun u v ↦ ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt z u v)) x x' =
      ProbabilityTheory.mhAcceptProb
        (fun y ↦ ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam z) y))
        (fun u v ↦ ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt z u v)) x x' := by
  have hZ := partitionFunction_pos
    (integrable_boltzmannWeight_biasedPotential hξ (mul_pos hβ hlam).le hInt z)
  let c : ℝ≥0∞ := ENNReal.ofReal (partitionFunction β (biasedPotential V ξ lam z))⁻¹
  have hc0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hZ)
  let q (u v) := ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt z u v)
  have hpdf (y) : ENNReal.ofReal (indirectReconstructPDF β V ξ lam z y) =
      c * ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam z) y) := by
    rw [indirectReconstructPDF_eq_gibbsPDF_biasedPotential hβ hlam V ξ z y, gibbsPDF_apply,
      ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
  change ProbabilityTheory.mhAcceptProb _ q x x' = ProbabilityTheory.mhAcceptProb _ q x x'
  by_cases h0 : ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam z) x) * q x x' = 0
  · rw [ProbabilityTheory.mhAcceptProb_of_mul_eq_zero (by rw [hpdf x, mul_assoc, h0, mul_zero]),
      ProbabilityTheory.mhAcceptProb_of_mul_eq_zero h0]
  · have hc_ne : ENNReal.ofReal (indirectReconstructPDF β V ξ lam z x) * q x x' ≠ 0 := by
      rw [hpdf x, mul_assoc]; exact mul_ne_zero hc0 h0
    rw [ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hc_ne,
      ProbabilityTheory.mhAcceptProb_of_mul_ne_zero h0, hpdf x, hpdf x', mul_assoc c, mul_assoc c,
      ENNReal.mul_div_mul_left _ _ hc0 ENNReal.ofReal_ne_top]

/-- One-step MALA transition kernel on $\mathbb{R}^d$ for biased indirect reconstruction. -/
noncomputable def biasedMALAKernel (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.mhKernel volume
    (fun x ↦ ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam z) x))
    (fun x x' ↦ ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt z x x'))

/-- Definitional unfolding of `biasedMALAKernel`. -/
theorem biasedMALAKernel_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    biasedMALAKernel β V ξ lam dt z = ProbabilityTheory.mhKernel volume
      (fun x ↦ ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam z) x))
      (fun x x' ↦ ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt z x x')) := rfl

/-- `biasedMALAKernel` is a Markov kernel for $\beta > 0$, $\delta t > 0$, and measurable $V, \xi$,
and `biasedEMMean V ξ lam dt z`. -/
theorem isMarkovKernel_biasedMALAKernel {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hβ : 0 < β) (hdt : 0 < dt) (hV : Measurable V)
    (hξ : Measurable ξ) (hm : Measurable (biasedEMMean V ξ lam dt z)) :
    IsMarkovKernel (biasedMALAKernel β V ξ lam dt z) :=
  ProbabilityTheory.isMarkovKernel_mhKernel volume
    (measurable_boltzmannWeight β (measurable_biasedPotential hV hξ lam z)).ennreal_ofReal
    (measurable_uncurry_biasedEMProposalPDF hm).ennreal_ofReal
    (lintegral_biasedEMProposalPDF_eq_one hβ hdt)

/-- Detailed balance (`IsReversible`) of `biasedMALAKernel` with respect to
`indirectReconstructMeasure β V ξ lam z`. -/
theorem isReversible_biasedMALAKernel {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hV : Measurable V) (hξ : Measurable ξ)
    (hm : Measurable (biasedEMMean V ξ lam dt z)) :
    (biasedMALAKernel β V ξ lam dt z).IsReversible (indirectReconstructMeasure β V ξ lam z) :=
  ProbabilityTheory.isReversible_mhKernel_normalizedDensityMeasure volume
    (measurable_boltzmannWeight β (measurable_biasedPotential hV hξ lam z)).ennreal_ofReal
    (measurable_uncurry_biasedEMProposalPDF hm).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (`Invariant`) of `indirectReconstructMeasure` under `biasedMALAKernel`. -/
theorem invariant_biasedMALAKernel {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hβ : 0 < β) (hdt : 0 < dt) (hV : Measurable V)
    (hξ : Measurable ξ) (hm : Measurable (biasedEMMean V ξ lam dt z)) :
    (biasedMALAKernel β V ξ lam dt z).Invariant (indirectReconstructMeasure β V ξ lam z) :=
  ProbabilityTheory.invariant_mhKernel_normalizedDensityMeasure volume
    (measurable_boltzmannWeight β (measurable_biasedPotential hV hξ lam z)).ennreal_ofReal
    (measurable_uncurry_biasedEMProposalPDF hm).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_biasedEMProposalPDF_eq_one hβ hdt)

/-- Each $K$-step MALA iterate is a Markov kernel leaving `indirectReconstructMeasure` invariant. -/
theorem isMarkovKernel_and_invariant_pow_biasedMALAKernel {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hβ : 0 < β) (hdt : 0 < dt) (hV : Measurable V)
    (hξ : Measurable ξ) (hm : Measurable (biasedEMMean V ξ lam dt z)) (K : ℕ) :
    IsMarkovKernel (((biasedMALAKernel β V ξ lam dt z) ^ K : Kernel _ _)) ∧
      (((biasedMALAKernel β V ξ lam dt z) ^ K : Kernel _ _)).Invariant
        (indirectReconstructMeasure β V ξ lam z) := by
  have := isMarkovKernel_biasedMALAKernel hβ hdt hV hξ hm
  exact ⟨inferInstance, (invariant_biasedMALAKernel hβ hdt hV hξ hm).pow K⟩

/-- Total-variation burn-in convergence as $K \to \infty$ from any initial state $x_0 \in
\mathbb{R}^d$ to `indirectReconstructMeasure β V ξ lam z`. -/
theorem tendsto_tvDist_pow_biasedMALAKernel_zero {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hβ : 0 < β) (hlam : 0 < lam) (hdt : 0 < dt)
    (hV : Measurable V) (hξ : Measurable ξ) (hm : Measurable (biasedEMMean V ξ lam dt z))
    (hInt : Integrable (boltzmannWeight β V) volume) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun K : ℕ ↦ tvDist (((biasedMALAKernel β V ξ lam dt z) ^ K : Kernel _ _) x₀)
      (indirectReconstructMeasure β V ξ lam z)) atTop (𝓝 0) :=
  ProbabilityTheory.tendsto_tvDist_pow_mhKernel_apply_zero (NeZero.ne volume)
    (measurable_boltzmannWeight β (measurable_biasedPotential hV hξ lam z))
    (boltzmannWeight_pos β (biasedPotential V ξ lam z))
    (integrable_boltzmannWeight_biasedPotential hξ (mul_pos hβ hlam).le hInt z)
    (measurable_uncurry_biasedEMProposalPDF hm) (biasedEMProposalPDF_pos hβ hdt)
    (lintegral_biasedEMProposalPDF_eq_one hβ hdt) x₀

end BiasedMALA

/-! ### Part 4: Naive Microscopic Indirect Reconstruction and Non-Reversibility -/

section NaiveIndirectReconstruction

variable {d n : ℕ}

/-- Microscopic Stage-2 acceptance probability $\alpha_{\mathrm{F}}(x' \mid x, z')$ in the naive
microscopic-only formulation of indirect-reconstruction mM-MCMC. -/
noncomputable def naiveIndirectAcceptProb (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ) (x x' : EuclideanSpace ℝ (Fin d))
    (z' : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ProbabilityTheory.delayedAcceptanceProb
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (μ₀Bar p.2 * indirectReconstructPDF β V ξ lam p.2 p.1))
    (fun p ↦ ENNReal.ofReal (gibbsPDF β V p.1)) (x, ξ x) (x', z')

/-- Definitional unfolding of `naiveIndirectAcceptProb`. -/
theorem naiveIndirectAcceptProb_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ) (x x' : EuclideanSpace ℝ (Fin d))
    (z' : EuclideanSpace ℝ (Fin n)) :
    naiveIndirectAcceptProb β V ξ lam μ₀Bar x x' z' = ProbabilityTheory.delayedAcceptanceProb
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (μ₀Bar p.2 * indirectReconstructPDF β V ξ lam p.2 p.1))
      (fun p ↦ ENNReal.ofReal (gibbsPDF β V p.1)) (x, ξ x) (x', z') := rfl

/-- Pointwise evaluation of `naiveIndirectAcceptProb`. -/
@[simp, grind =] theorem naiveIndirectAcceptProb_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ) (x x' : EuclideanSpace ℝ (Fin d))
    (z' : EuclideanSpace ℝ (Fin n)) :
    naiveIndirectAcceptProb β V ξ lam μ₀Bar x x' z' = ProbabilityTheory.delayedAcceptanceProb
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (μ₀Bar p.2 * indirectReconstructPDF β V ξ lam p.2 p.1))
      (fun p ↦ ENNReal.ofReal (gibbsPDF β V p.1)) (x, ξ x) (x', z') := rfl

/-- Marginalized off-diagonal accepted transition density on $\mathbb{R}^d$ obtained by integrating
over all proposed macroscopic states $z' \in \mathbb{R}^n$. -/
noncomputable def naiveIndirectAcceptedDensity (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ z', naiveIndirectAcceptProb β V ξ lam μ₀Bar x x' z' *
    ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x') *
    coarseAcceptProb μ₀Bar q₀ (ξ x) z' * ENNReal.ofReal (q₀ (ξ x) z')

/-- Definitional unfolding of `naiveIndirectAcceptedDensity`. -/
theorem naiveIndirectAcceptedDensity_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀ = fun x x' ↦
      ∫⁻ z', naiveIndirectAcceptProb β V ξ lam μ₀Bar x x' z' *
        ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x') *
        coarseAcceptProb μ₀Bar q₀ (ξ x) z' * ENNReal.ofReal (q₀ (ξ x) z') := rfl

/-- Pointwise evaluation of `naiveIndirectAcceptedDensity`. -/
@[simp, grind =] theorem naiveIndirectAcceptedDensity_apply (β : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀ x x' =
      ∫⁻ z', naiveIndirectAcceptProb β V ξ lam μ₀Bar x x' z' *
        ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x') *
        coarseAcceptProb μ₀Bar q₀ (ξ x) z' * ENNReal.ofReal (q₀ (ξ x) z') := rfl

private lemma measurable_indirectPDF_pair {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hβlam : 0 ≤ β * lam)
    (hV : Measurable V) (hξ : Measurable ξ) (hInt : Integrable (boltzmannWeight β V) volume) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
      indirectReconstructPDF β V ξ lam p.1 p.2) :=
  measurable_uncurry_indirectReconstructPDF hβlam hV hξ hInt

private lemma measurable_naiveIntegrand {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβlam : 0 ≤ β * lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀)) :
    Measurable (fun w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin n) ↦
      naiveIndirectAcceptProb β V ξ lam μ₀Bar w.1.1 w.1.2 w.2 *
        ENNReal.ofReal (indirectReconstructPDF β V ξ lam w.2 w.1.2) *
        coarseAcceptProb μ₀Bar q₀ (ξ w.1.1) w.2 * ENNReal.ofReal (q₀ (ξ w.1.1) w.2)) := by
  let W := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin n)
  have hm_ν := measurable_indirectPDF_pair hβlam hV hξ hInt
  have hm_x : Measurable (fun w : W ↦ w.1.1) := measurable_fst.comp measurable_fst
  have hm_x' : Measurable (fun w : W ↦ w.1.2) := measurable_snd.comp measurable_fst
  have hm_z : Measurable (fun w : W ↦ ξ w.1.1) := hξ.comp hm_x
  have hm_z' : Measurable (fun w : W ↦ w.2) := measurable_snd
  have hda_fwd : Measurable (fun w : W ↦ ENNReal.ofReal (gibbsPDF β V w.1.1) *
      ENNReal.ofReal (μ₀Bar w.2 * indirectReconstructPDF β V ξ lam w.2 w.1.2)) :=
    ((measurable_gibbsPDF β hV).comp hm_x).ennreal_ofReal.mul
      (((hμ.comp hm_z').mul (hm_ν.comp (hm_z'.prodMk hm_x'))).ennreal_ofReal)
  have hda_rev : Measurable (fun w : W ↦ ENNReal.ofReal (gibbsPDF β V w.1.2) *
      ENNReal.ofReal (μ₀Bar (ξ w.1.1) * indirectReconstructPDF β V ξ lam (ξ w.1.1) w.1.1)) :=
    ((measurable_gibbsPDF β hV).comp hm_x').ennreal_ofReal.mul
      (((hμ.comp hm_z).mul (hm_ν.comp (hm_z.prodMk hm_x))).ennreal_ofReal)
  have hm_da : Measurable (fun w : W ↦ naiveIndirectAcceptProb β V ξ lam μ₀Bar w.1.1 w.1.2 w.2) :=
    Measurable.ite (hda_fwd (measurableSet_singleton 0)) measurable_const
      (measurable_const.min (hda_rev.div hda_fwd))
  have hm_q_fwd : Measurable (fun w : W ↦ ENNReal.ofReal (q₀ (ξ w.1.1) w.2)) :=
    (hq.comp (hm_z.prodMk hm_z')).ennreal_ofReal
  have hcg_fwd := (hμ.comp hm_z).ennreal_ofReal.mul hm_q_fwd
  have hcg_rev := (hμ.comp hm_z').ennreal_ofReal.mul ((hq.comp (hm_z'.prodMk hm_z)).ennreal_ofReal)
  have hm_cg : Measurable (fun w : W ↦ coarseAcceptProb μ₀Bar q₀ (ξ w.1.1) w.2) :=
    Measurable.ite (hcg_fwd (measurableSet_singleton 0)) measurable_const
      (measurable_const.min (hcg_rev.div hcg_fwd))
  have hm_ν2 : Measurable (fun w : W ↦
      ENNReal.ofReal (indirectReconstructPDF β V ξ lam w.2 w.1.2)) :=
    (hm_ν.comp (hm_z'.prodMk hm_x')).ennreal_ofReal
  exact ((hm_da.mul hm_ν2).mul hm_cg).mul hm_q_fwd

private lemma measurable_uncurry_naiveIndirectAcceptedDensity {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβlam : 0 ≤ β * lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀)) :
    Measurable (Function.uncurry (naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀)) :=
  (measurable_naiveIntegrand hβlam hV hξ hInt hμ hq).lintegral_prod_right' (ν := volume)

/-- On-site rejection probability $1 - \int_{\mathbb{R}^d} \mathcal{K}_{\mathrm{acc}}(y \mid x)\,
\mathrm{d}y$ of the naive microscopic indirect-reconstruction scheme. -/
noncomputable def naiveIndirectRejectionProb (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  1 - ∫⁻ y, naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀ x y

/-- Naive microscopic-only transition kernel $\mathcal{K}$ on $\mathbb{R}^d$ obtained by
marginalizing indirect-reconstruction proposals over $z' \in \mathbb{R}^n$. -/
noncomputable def naiveIndirectKernel (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.proposalDensityKernel volume
      (naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀) +
    Kernel.withDensity Kernel.id (fun x _ ↦ naiveIndirectRejectionProb β V ξ lam μ₀Bar q₀ x)

/-- Definitional unfolding of `naiveIndirectKernel`. -/
theorem naiveIndirectKernel_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    naiveIndirectKernel β V ξ lam μ₀Bar q₀ = ProbabilityTheory.proposalDensityKernel volume
      (naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀) +
      Kernel.withDensity Kernel.id
        (fun x _ ↦ naiveIndirectRejectionProb β V ξ lam μ₀Bar q₀ x) := rfl

/-- Measure decomposition of `naiveIndirectKernel` at state $x \in \mathbb{R}^d$. -/
@[simp, grind =] theorem naiveIndirectKernel_apply {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβlam : 0 ≤ β * lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (x : EuclideanSpace ℝ (Fin d)) :
    naiveIndirectKernel β V ξ lam μ₀Bar q₀ x =
      volume.withDensity (naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀ x) +
        naiveIndirectRejectionProb β V ξ lam μ₀Bar q₀ x • Measure.dirac x := by
  have hacc := measurable_uncurry_naiveIndirectAcceptedDensity hβlam hV hξ hInt hμ hq
  have hrej : Measurable (Function.uncurry
      fun u (_ : EuclideanSpace ℝ (Fin d)) ↦ naiveIndirectRejectionProb β V ξ lam μ₀Bar q₀ u) :=
    (measurable_const.sub (hacc.lintegral_prod_right' (ν := volume))).comp measurable_fst
  rw [naiveIndirectKernel_def, add_apply,
    ProbabilityTheory.proposalDensityKernel_apply volume hacc x,
    Kernel.withDensity_apply Kernel.id hrej x, Kernel.id_apply]
  congr 1; ext s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- Evaluation of `naiveIndirectKernel` on any measurable set $S \subseteq \mathbb{R}^d$. -/
theorem naiveIndirectKernel_apply' {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβlam : 0 ≤ β * lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (x : EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    naiveIndirectKernel β V ξ lam μ₀Bar q₀ x S =
      (∫⁻ y in S, naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀ x y) +
        S.indicator 1 x * naiveIndirectRejectionProb β V ξ lam μ₀Bar q₀ x := by
  rw [naiveIndirectKernel_apply hβlam hV hξ hInt hμ hq x, add_apply, withDensity_apply _ hS,
    smul_apply, Measure.dirac_apply' x hS, smul_eq_mul, mul_comm]

/-- `naiveIndirectKernel` is a Markov kernel when $\beta > 0$, $\lambda > 0$, $V, \xi, \bar{\mu}_0$
and $q_0$ are measurable, `boltzmannWeight β V` is integrable, and $q_0(z, \cdot)$ integrates to
$1$ for every $z$. -/
theorem isMarkovKernel_naiveIndirectKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hprob : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') = 1) :
    IsMarkovKernel (naiveIndirectKernel β V ξ lam μ₀Bar q₀) := by
  have hβlam : 0 ≤ β * lam := (mul_pos hβ hlam).le
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [naiveIndirectKernel_apply' hβlam hV hξ hInt hμ hq x MeasurableSet.univ,
    Measure.restrict_univ, indicator_univ, Pi.one_apply, one_mul, naiveIndirectRejectionProb]
  let g (w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin n)) :=
    naiveIndirectAcceptProb β V ξ lam μ₀Bar w.1.1 w.1.2 w.2 *
      ENNReal.ofReal (indirectReconstructPDF β V ξ lam w.2 w.1.2) *
      coarseAcceptProb μ₀Bar q₀ (ξ w.1.1) w.2 * ENNReal.ofReal (q₀ (ξ w.1.1) w.2)
  have hm_yz : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      g ((x, p.1), p.2)) := (measurable_naiveIntegrand hβlam hV hξ hInt hμ hq).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hacc_le : ∫⁻ y, naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀ x y ≤ 1 := by
    simp only [naiveIndirectAcceptedDensity_apply]
    change (∫⁻ y, ∫⁻ z', g ((x, y), z')) ≤ 1
    rw [lintegral_lintegral_swap hm_yz.aemeasurable]
    calc ∫⁻ z', ∫⁻ y, g ((x, y), z')
        ≤ ∫⁻ z', (∫⁻ y, ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' y)) *
            ENNReal.ofReal (q₀ (ξ x) z') := by
          refine lintegral_mono fun z' ↦ ?_
          have hm_y : Measurable (fun y ↦
              ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' y)) :=
            ((measurable_indirectPDF_pair hβlam hV hξ hInt).comp
              (measurable_const.prodMk measurable_id)).ennreal_ofReal
          rw [← lintegral_mul_const _ hm_y]; refine lintegral_mono fun y ↦ ?_; dsimp only [g]
          have h1 : naiveIndirectAcceptProb β V ξ lam μ₀Bar x y z' ≤ 1 :=
            ProbabilityTheory.delayedAcceptanceProb_le_one _ _ _ _
          have h2 : coarseAcceptProb μ₀Bar q₀ (ξ x) z' ≤ 1 :=
            ProbabilityTheory.mhAcceptProb_le_one _ _ _ _
          calc naiveIndirectAcceptProb β V ξ lam μ₀Bar x y z' *
                ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' y) *
                coarseAcceptProb μ₀Bar q₀ (ξ x) z' * ENNReal.ofReal (q₀ (ξ x) z')
              ≤ 1 * ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' y) * 1 *
                  ENNReal.ofReal (q₀ (ξ x) z') :=
                mul_le_mul_left (mul_le_mul (mul_le_mul_left h1 _) h2 bot_le bot_le) _
            _ = _ := by rw [one_mul, mul_one]
      _ = ∫⁻ z', ENNReal.ofReal (q₀ (ξ x) z') := by
          refine lintegral_congr fun z' ↦ ?_
          have hν_int : Integrable (indirectReconstructPDF β V ξ lam z') volume := by
            rw [funext (indirectReconstructPDF_eq_gibbsPDF_biasedPotential hβ hlam V ξ z')]
            exact integrable_gibbsPDF (integrable_boltzmannWeight_biasedPotential hξ hβlam hInt z')
          rw [← ofReal_integral_eq_lintegral_ofReal hν_int
            (ae_of_all _ (indirectReconstructPDF_nonneg hβlam V ξ z')),
            integral_indirectReconstructPDF_eq_one hβ hlam hξ hInt z', ENNReal.ofReal_one, one_mul]
      _ = 1 := hprob (ξ x)
  exact add_tsub_cancel_of_le hacc_le

/-- Exact detailed-balance flux expansion for `naiveIndirectAcceptedDensity`: multiplying the
off-diagonal kernel density by $\mu(x)$ yields an asymmetric integral in $x$ and $x'$ where
$\nu_\lambda(x'; z')$ varies with $z'$ while $\nu_\lambda(x; \xi(x))$ is pinned at $\xi(x)$. -/
theorem naiveIndirectAcceptedDensity_mul_gibbsPDF_eq_lintegral_min {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (x x' : EuclideanSpace ℝ (Fin d)) :
    naiveIndirectAcceptedDensity β V ξ lam μ₀Bar q₀ x x' * ENNReal.ofReal (gibbsPDF β V x) =
      ∫⁻ z', min
          (ENNReal.ofReal (gibbsPDF β V x * μ₀Bar z' * indirectReconstructPDF β V ξ lam z' x'))
          (ENNReal.ofReal (gibbsPDF β V x' * μ₀Bar (ξ x) *
            indirectReconstructPDF β V ξ lam (ξ x) x)) *
        min (ENNReal.ofReal (q₀ (ξ x) z' / μ₀Bar z'))
          (ENNReal.ofReal (q₀ z' (ξ x) / μ₀Bar (ξ x))) := by
  rw [naiveIndirectAcceptedDensity_apply, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z' ↦ ?_
  let mz : ℝ≥0∞ := ENNReal.ofReal (μ₀Bar (ξ x))
  let mz' : ℝ≥0∞ := ENNReal.ofReal (μ₀Bar z')
  have hcg_eq : coarseAcceptProb μ₀Bar q₀ (ξ x) z' * ENNReal.ofReal (q₀ (ξ x) z') =
      mz' * min (ENNReal.ofReal (q₀ (ξ x) z' / μ₀Bar z'))
        (ENNReal.ofReal (q₀ z' (ξ x) / μ₀Bar (ξ x))) := by
    have hfwd0 : mz * ENNReal.ofReal (q₀ (ξ x) z') ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (hμ_pos (ξ x)))
        (ENNReal.ofReal_ne_zero_iff.mpr (hq_pos (ξ x) z'))
    have hfwd_top : mz * ENNReal.ofReal (q₀ (ξ x) z') ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr (hμ_pos (ξ x)))
      ENNReal.ofReal_ne_top).mp ?_
    have hlhs : mz * (coarseAcceptProb μ₀Bar q₀ (ξ x) z' * ENNReal.ofReal (q₀ (ξ x) z')) =
        min (mz * ENNReal.ofReal (q₀ (ξ x) z')) (mz' * ENNReal.ofReal (q₀ z' (ξ x))) := by
      rw [coarseAcceptProb_def, ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hfwd0]
      have hmono : Monotone (fun t : ℝ≥0∞ ↦ (mz * ENNReal.ofReal (q₀ (ξ x) z')) * t) :=
        fun _ _ hab ↦ mul_le_mul_right hab _
      calc mz * (min 1 ((mz' * ENNReal.ofReal (q₀ z' (ξ x))) /
              (mz * ENNReal.ofReal (q₀ (ξ x) z'))) * ENNReal.ofReal (q₀ (ξ x) z'))
          = (mz * ENNReal.ofReal (q₀ (ξ x) z')) * min 1 ((mz' * ENNReal.ofReal (q₀ z' (ξ x))) /
              (mz * ENNReal.ofReal (q₀ (ξ x) z'))) := by ring
        _ = _ := by rw [hmono.map_min, mul_one, ENNReal.mul_div_cancel hfwd0 hfwd_top]
    have hmono2 : Monotone (fun t : ℝ≥0∞ ↦ (mz * mz') * t) := fun _ _ hab ↦ mul_le_mul_right hab _
    have hrhs : mz * (mz' * min (ENNReal.ofReal (q₀ (ξ x) z' / μ₀Bar z'))
        (ENNReal.ofReal (q₀ z' (ξ x) / μ₀Bar (ξ x)))) =
        min (mz * ENNReal.ofReal (q₀ (ξ x) z')) (mz' * ENNReal.ofReal (q₀ z' (ξ x))) := by
      rw [← mul_assoc mz mz', hmono2.map_min]; congr 1
      · rw [mul_assoc, ← ENNReal.ofReal_mul (hμ_pos z').le, mul_div_cancel₀ _ (hμ_pos z').ne']
      · rw [mul_comm mz mz', mul_assoc, ← ENNReal.ofReal_mul (hμ_pos (ξ x)).le,
          mul_div_cancel₀ _ (hμ_pos (ξ x)).ne']
    exact hlhs.trans hrhs.symm
  have hda := ProbabilityTheory.mul_delayedAcceptanceProb_eq_min
    (πHat := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (μ₀Bar p.2 * indirectReconstructPDF β V ξ lam p.2 p.1))
    (πTilde := fun p ↦ ENNReal.ofReal (gibbsPDF β V p.1)) (θ := (x, ξ x)) (θ' := (x', z'))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  dsimp only at hda
  have hν_nn := indirectReconstructPDF_nonneg (mul_pos hβ hlam).le V ξ z' x'
  have hhat1 : ENNReal.ofReal (gibbsPDF β V x) *
      (mz' * ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) =
      ENNReal.ofReal (gibbsPDF β V x * μ₀Bar z' * indirectReconstructPDF β V ξ lam z' x') := by
    rw [← ENNReal.ofReal_mul' hν_nn, ← ENNReal.ofReal_mul (gibbsPDF_pos hInt x).le, mul_assoc]
  rw [show ENNReal.ofReal (gibbsPDF β V x) *
      ENNReal.ofReal (μ₀Bar z' * indirectReconstructPDF β V ξ lam z' x') =
      ENNReal.ofReal (gibbsPDF β V x * μ₀Bar z' * indirectReconstructPDF β V ξ lam z' x') by
        rw [← ENNReal.ofReal_mul (gibbsPDF_pos hInt x).le, mul_assoc],
    show ENNReal.ofReal (gibbsPDF β V x') *
      ENNReal.ofReal (μ₀Bar (ξ x) * indirectReconstructPDF β V ξ lam (ξ x) x) =
      ENNReal.ofReal (gibbsPDF β V x' * μ₀Bar (ξ x) * indirectReconstructPDF β V ξ lam (ξ x) x) by
        rw [← ENNReal.ofReal_mul (gibbsPDF_pos hInt x').le, mul_assoc]] at hda
  calc naiveIndirectAcceptProb β V ξ lam μ₀Bar x x' z' *
        ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x') *
        coarseAcceptProb μ₀Bar q₀ (ξ x) z' * ENNReal.ofReal (q₀ (ξ x) z') *
        ENNReal.ofReal (gibbsPDF β V x)
      = naiveIndirectAcceptProb β V ξ lam μ₀Bar x x' z' *
          ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x') *
          (coarseAcceptProb μ₀Bar q₀ (ξ x) z' * ENNReal.ofReal (q₀ (ξ x) z')) *
          ENNReal.ofReal (gibbsPDF β V x) := by ring
    _ = (ENNReal.ofReal (gibbsPDF β V x) *
          (mz' * ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) *
          naiveIndirectAcceptProb β V ξ lam μ₀Bar x x' z') *
        min (ENNReal.ofReal (q₀ (ξ x) z' / μ₀Bar z'))
          (ENNReal.ofReal (q₀ z' (ξ x) / μ₀Bar (ξ x))) := by rw [hcg_eq]; ring
    _ = _ := by rw [hhat1, naiveIndirectAcceptProb_apply, hda]

private noncomputable def finOneLIE : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := EuclideanSpace.single 0 r
  map_add' a b := by ext i; fin_cases i; simp
  map_smul' c a := by ext i; fin_cases i; simp
  invFun v := v 0
  left_inv r := by simp
  right_inv v := by ext i; fin_cases i; simp
  norm_map' r := by simp [PiLp.norm_single]

/-- Non-reversibility of the naive microscopic-only indirect-reconstruction kernel on $\mathbb{R}^1$
with smooth harmonic potential $V(x) = \frac{1}{2}\lVert x\rVert^2$, $\xi = \mathrm{id}$,
$\beta = 1$, $\lambda = 1$, exact marginal $\bar{\mu}_0 = \mu$, and independent Gaussian
macroscopic proposal $q_0(z' \mid z) = \mu(z')$. -/
theorem not_isReversible_naiveIndirectKernel_harmonic :
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    ¬ (naiveIndirectKernel 1 V id 1 (gibbsPDF 1 V) (fun _ z' ↦ gibbsPDF 1 V z')).IsReversible
      (gibbsMeasure 1 V) := by
  dsimp only; let E1 := EuclideanSpace ℝ (Fin 1); let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let μ₀Bar : E1 → ℝ := gibbsPDF 1 V; let q₀ : E1 → E1 → ℝ := fun _ z' ↦ gibbsPDF 1 V z'
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  let c1 : ℝ := (1 * 1 / (2 * Real.pi)) ^ ((1 : ℝ) / 2); have hc1_pos : 0 < c1 := by positivity
  have hInt : Integrable (boltzmannWeight 1 V) volume := by
    obtain ⟨hg_int, _⟩ :=
      integrable_and_lintegral_gaussianReactionKernelPDF zero_lt_one zero_lt_one (0 : E1)
    have hrew : boltzmannWeight 1 V = fun x ↦ c1⁻¹ * gaussianReactionKernelPDF 1 1 1 x 0 := by
      ext x; rw [gaussianReactionKernelPDF_apply, Nat.cast_one, boltzmannWeight_apply]
      dsimp only [V, c1]; rw [sub_zero, ← mul_assoc, inv_mul_cancel₀ hc1_pos.ne', one_mul]
      congr 1; ring
    rw [hrew]; exact hg_int.const_mul _
  have hgPDF (x : E1) : gibbsPDF 1 V x = c1 * Real.exp (-‖x‖ ^ 2 / 2) := by
    have hg1 := integral_gaussianReactionKernelPDF_left zero_lt_one zero_lt_one (0 : E1)
    have hrew : (fun u ↦ gaussianReactionKernelPDF 1 1 1 u 0) =
        fun u ↦ c1 * boltzmannWeight 1 V u := by
      ext u; rw [gaussianReactionKernelPDF_apply, Nat.cast_one, boltzmannWeight_apply]
      dsimp only [V, c1]; rw [sub_zero]; congr 1; congr 1; ring
    rw [hrew, integral_const_mul, ← partitionFunction_def] at hg1
    rw [gibbsPDF_apply, eq_inv_of_mul_eq_one_right hg1, inv_inv, boltzmannWeight_apply]
    dsimp only [V]; congr 2; ring
  let c2 : ℝ := (2 * 1 / (2 * Real.pi)) ^ ((1 : ℝ) / 2); have hc2_pos : 0 < c2 := by positivity
  have hνPDF (z x : E1) : indirectReconstructPDF 1 V id 1 z x =
      c2 * Real.exp (-‖x - (1 / 2 : ℝ) • z‖ ^ 2) := by
    rw [indirectReconstructPDF_eq_gibbsPDF_biasedPotential zero_lt_one zero_lt_one V id z x]
    have hquad (y : E1) : biasedPotential V id 1 z y =
        ‖y - (1 / 2 : ℝ) • z‖ ^ 2 + ‖z‖ ^ 2 / 4 := by
      rw [biasedPotential_apply]; dsimp only [V, id]
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs]
      norm_num; ring
    have hbw (y : E1) : boltzmannWeight 1 (biasedPotential V id 1 z) y =
        (Real.exp (-‖z‖ ^ 2 / 4) * c2⁻¹) * gaussianReactionKernelPDF 1 1 2 y ((1 / 2 : ℝ) • z) := by
      rw [boltzmannWeight_apply, hquad y, gaussianReactionKernelPDF_apply, Nat.cast_one]
      have hmul : (Real.exp (-‖z‖ ^ 2 / 4) * c2⁻¹) *
          (c2 * Real.exp (-(2 * 1 / 2) * ‖y - (1 / 2 : ℝ) • z‖ ^ 2)) =
          Real.exp (-‖z‖ ^ 2 / 4) * (c2⁻¹ * c2) *
            Real.exp (-(2 * 1 / 2) * ‖y - (1 / 2 : ℝ) • z‖ ^ 2) := by ring
      change _ = (Real.exp (-‖z‖ ^ 2 / 4) * c2⁻¹) *
        (c2 * Real.exp (-(2 * 1 / 2) * ‖y - (1 / 2 : ℝ) • z‖ ^ 2))
      rw [hmul, inv_mul_cancel₀ hc2_pos.ne', mul_one, ← Real.exp_add]; congr 1; ring
    have hpart : partitionFunction 1 (biasedPotential V id 1 z) =
        Real.exp (-‖z‖ ^ 2 / 4) * c2⁻¹ := by
      rw [partitionFunction_def]; simp_rw [hbw]; rw [integral_const_mul,
        integral_gaussianReactionKernelPDF_left zero_lt_one zero_lt_two ((1 / 2 : ℝ) • z), mul_one]
    have hnz := mul_ne_zero (Real.exp_pos (-‖z‖ ^ 2 / 4)).ne' (inv_ne_zero hc2_pos.ne')
    rw [gibbsPDF_apply, hpart, hbw x, inv_mul_cancel_left₀ hnz,
      gaussianReactionKernelPDF_apply, Nat.cast_one]; dsimp only [c2]; congr 2; ring
  let C : ℝ := c1 * c1 * c2; have hC_pos : 0 < C := mul_pos (mul_pos hc1_pos hc1_pos) hc2_pos
  have hflux_eq (x x' : E1) :
      naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x x' * ENNReal.ofReal (gibbsPDF 1 V x) =
        ENNReal.ofReal C * ∫⁻ z', ENNReal.ofReal (Real.exp (min
          (-(‖x‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x' - (1 / 2 : ℝ) • z'‖ ^ 2))
          (-(‖x'‖ ^ 2 / 2 + 3 / 4 * ‖x‖ ^ 2)))) := by
    have hm_exp : Measurable (fun z' : E1 ↦ ENNReal.ofReal (Real.exp (min
        (-(‖x‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x' - (1 / 2 : ℝ) • z'‖ ^ 2))
        (-(‖x'‖ ^ 2 / 2 + 3 / 4 * ‖x‖ ^ 2))))) :=
      (Real.continuous_exp.measurable.comp
        ((((measurable_const.add (((measurable_id.norm).pow_const 2).div_const 2)).add
          (((measurable_const.sub (measurable_id.const_smul (1 / 2 : ℝ))).norm).pow_const
            2)).neg).min measurable_const)).ennreal_ofReal
    rw [naiveIndirectAcceptedDensity_mul_gibbsPDF_eq_lintegral_min zero_lt_one zero_lt_one hInt
      (fun z ↦ gibbsPDF_pos hInt z) (fun _ z' ↦ gibbsPDF_pos hInt z') x x',
      ← lintegral_const_mul _ hm_exp]
    refine lintegral_congr fun z' ↦ ?_
    have hq_min : min (ENNReal.ofReal (q₀ (id x) z' / μ₀Bar z'))
        (ENNReal.ofReal (q₀ z' (id x) / μ₀Bar (id x))) = 1 := by
      dsimp only [q₀, μ₀Bar, id]; rw [div_self (gibbsPDF_pos hInt z').ne',
        div_self (gibbsPDF_pos hInt x).ne', min_self, ENNReal.ofReal_one]
    rw [hq_min, mul_one, ← ENNReal.ofReal_min, Real.exp_monotone.map_min,
      ← ENNReal.ofReal_mul hC_pos.le, mul_min_of_nonneg _ _ hC_pos.le]
    dsimp only [id]; congr 2
    · rw [hgPDF x, hgPDF z', hνPDF z' x']
      have he : Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖z'‖ ^ 2 / 2) *
          Real.exp (-‖x' - (1 / 2 : ℝ) • z'‖ ^ 2) =
          Real.exp (-(‖x‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x' - (1 / 2 : ℝ) • z'‖ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← he]; dsimp only [C]; ring
    · have hsub : x - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x := by
        calc x - (1 / 2 : ℝ) • x = (1 : ℝ) • x - (1 / 2 : ℝ) • x := by rw [one_smul]
          _ = (1 - 1 / 2 : ℝ) • x := (sub_smul 1 (1 / 2) x).symm
          _ = (1 / 2 : ℝ) • x := by norm_num
      have hhalf : ‖x - (1 / 2 : ℝ) • x‖ ^ 2 = 1 / 4 * ‖x‖ ^ 2 := by
        rw [hsub, norm_smul, Real.norm_eq_abs]; norm_num; ring
      rw [hgPDF x', hgPDF x, hνPDF x x, hhalf]
      have he : Real.exp (-‖x'‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2) *
          Real.exp (-(1 / 4 * ‖x‖ ^ 2)) = Real.exp (-(‖x'‖ ^ 2 / 2 + 3 / 4 * ‖x‖ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← he]; dsimp only [C]; ring
  let p₁ : E1 := finOneLIE 40; let p_mid : E1 := finOneLIE (80 / 3)
  let A : Set E1 := Metric.ball 0 (1 / 10); let B : Set E1 := Metric.ball p₁ (1 / 10)
  let D : Set E1 := Metric.ball p_mid (1 / 10)
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hp1_norm : ‖p₁‖ = 40 := by rw [finOneLIE.norm_map, Real.norm_eq_abs]; norm_num
  have hpmid_norm : ‖p_mid‖ = 80 / 3 := by rw [finOneLIE.norm_map, Real.norm_eq_abs]; norm_num
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun y hyA hyB ↦ by
    have h1 : ‖y‖ < 1 / 10 := by simpa [A, dist_zero_right] using Metric.mem_ball.mp hyA
    have h2 : ‖y - p₁‖ < 1 / 10 := by simpa [B, dist_eq_norm] using Metric.mem_ball.mp hyB
    have htri : ‖p₁‖ ≤ ‖y‖ + ‖p₁ - y‖ := by simpa using norm_add_le y (p₁ - y)
    rw [norm_sub_rev] at h2; linarith [hp1_norm]
  have hrev_le (x x' : E1) (hx' : x' ∈ B) :
      naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x' x * ENNReal.ofReal (gibbsPDF 1 V x') ≤
        ENNReal.ofReal (C * 6 * Real.exp (-1094)) := by
    have hx'_sub : ‖x' - p₁‖ < 1 / 10 := by simpa [B, dist_eq_norm] using Metric.mem_ball.mp hx'
    have hx'_lo : 399 / 10 < ‖x'‖ := by
      have htri : ‖p₁‖ ≤ ‖x'‖ + ‖p₁ - x'‖ := by simpa using norm_add_le x' (p₁ - x')
      rw [norm_sub_rev] at hx'_sub; linarith [hp1_norm]
    have hx'_sq := pow_lt_pow_left₀ hx'_lo (by norm_num) (by norm_num : 2 ≠ 0)
    rw [hflux_eq x' x]
    have hpt (z' : E1) : ENNReal.ofReal (Real.exp (min
        (-(‖x'‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x - (1 / 2 : ℝ) • z'‖ ^ 2))
        (-(‖x‖ ^ 2 / 2 + 3 / 4 * ‖x'‖ ^ 2)))) ≤
        ENNReal.ofReal (Real.exp (-1094)) * ENNReal.ofReal (Real.exp (-(1 / 8) * ‖z'‖ ^ 2)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hm1 := min_le_left (-(‖x'‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x - (1 / 2 : ℝ) • z'‖ ^ 2))
        (-(‖x‖ ^ 2 / 2 + 3 / 4 * ‖x'‖ ^ 2))
      have hm2 := min_le_right (-(‖x'‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x - (1 / 2 : ℝ) • z'‖ ^ 2))
        (-(‖x‖ ^ 2 / 2 + 3 / 4 * ‖x'‖ ^ 2))
      linarith [sq_nonneg ‖x - (1 / 2 : ℝ) • z'‖, sq_nonneg ‖x‖]
    have hm_g4 : Measurable (fun z' : E1 ↦ ENNReal.ofReal (Real.exp (-(1 / 8) * ‖z'‖ ^ 2))) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_id.norm).pow_const 2))).ennreal_ofReal
    have hl_g4 : ∫⁻ z' : E1, ENNReal.ofReal (Real.exp (-(1 / 8) * ‖z'‖ ^ 2)) ≤
        ENNReal.ofReal 6 := by
      let c4 : ℝ := ((1 / 4 : ℝ) * 1 / (2 * Real.pi)) ^ ((1 : ℝ) / 2)
      have hc4_pos : 0 < c4 := by positivity
      have hl1 := (integrable_and_lintegral_gaussianReactionKernelPDF zero_lt_one
        (show (0 : ℝ) < 1 / 4 by norm_num) (0 : E1)).2
      have hrew (z' : E1) : ENNReal.ofReal (Real.exp (-(1 / 8) * ‖z'‖ ^ 2)) =
          ENNReal.ofReal c4⁻¹ * ENNReal.ofReal (gaussianReactionKernelPDF 1 1 (1 / 4) z' 0) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc4_pos.le), gaussianReactionKernelPDF_apply,
          Nat.cast_one, sub_zero]; dsimp only [c4]
        rw [← mul_assoc, inv_mul_cancel₀ hc4_pos.ne', one_mul]; congr 2; ring
      simp_rw [hrew]; rw [lintegral_const_mul _ ((measurable_uncurry_gaussianReactionKernelPDF 1 1
        (1 / 4)).of_uncurry_right.ennreal_ofReal), hl1, mul_one]
      have hc4_inv : c4⁻¹ = (8 * Real.pi) ^ ((1 : ℝ) / 2) := by
        have h8 : (1 / 4 : ℝ) * 1 / (2 * Real.pi) = (8 * Real.pi)⁻¹ := by field_simp; ring
        dsimp only [c4]; rw [h8, Real.inv_rpow (by positivity), inv_inv]
      rw [hc4_inv, ← Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by norm_num,
        by linarith [Real.pi_le_four]⟩)
    calc ENNReal.ofReal C * ∫⁻ z', ENNReal.ofReal (Real.exp (min
            (-(‖x'‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x - (1 / 2 : ℝ) • z'‖ ^ 2))
            (-(‖x‖ ^ 2 / 2 + 3 / 4 * ‖x'‖ ^ 2))))
        ≤ ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-1094)) *
            ∫⁻ z', ENNReal.ofReal (Real.exp (-(1 / 8) * ‖z'‖ ^ 2))) :=
          mul_le_mul_right (by rw [← lintegral_const_mul _ hm_g4]; exact lintegral_mono hpt) _
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-1094)) * ENNReal.ofReal 6) :=
          mul_le_mul_right (mul_le_mul_right hl_g4 _) _
      _ = ENNReal.ofReal (C * 6 * Real.exp (-1094)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hC_pos.le]
          congr 1; ring
  have hvolD : volume D = ENNReal.ofReal (1 / 5) := by
    have hpre : finOneLIE ⁻¹' D = Metric.ball (80 / 3 : ℝ) (1 / 10) := by
      ext r; simp only [mem_preimage, D, Metric.mem_ball, p_mid, finOneLIE.isometry.dist_eq]
    rw [← finOneLIE.measurePreserving.measure_preimage hD.nullMeasurableSet, hpre,
      Real.volume_ball]; norm_num
  have hfwd_ge (x x' : E1) (hx : x ∈ A) (hx' : x' ∈ B) :
      ENNReal.ofReal (C * (1 / 5) * Real.exp (-1080)) ≤
        naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x x' * ENNReal.ofReal (gibbsPDF 1 V x) := by
    have hx_lt : ‖x‖ < 1 / 10 := by simpa [A, dist_zero_right] using Metric.mem_ball.mp hx
    have hx'_sub : ‖x' - p₁‖ < 1 / 10 := by simpa [B, dist_eq_norm] using Metric.mem_ball.mp hx'
    have hx'_hi : ‖x'‖ < 401 / 10 := by
      have htri : ‖x'‖ ≤ ‖p₁‖ + ‖x' - p₁‖ := by simpa using norm_add_le p₁ (x' - p₁)
      linarith [hp1_norm]
    have hx_sq := pow_lt_pow_left₀ hx_lt (norm_nonneg x) (by norm_num : 2 ≠ 0)
    have hx'_sq := pow_lt_pow_left₀ hx'_hi (norm_nonneg x') (by norm_num : 2 ≠ 0)
    rw [hflux_eq x x']
    have hptD : ∀ z' ∈ D, ENNReal.ofReal (Real.exp (-1080)) ≤ ENNReal.ofReal (Real.exp (min
        (-(‖x‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x' - (1 / 2 : ℝ) • z'‖ ^ 2))
        (-(‖x'‖ ^ 2 / 2 + 3 / 4 * ‖x‖ ^ 2)))) := fun z' hz' ↦ by
      have hz's : ‖z' - p_mid‖ < 1 / 10 := by simpa [D, dist_eq_norm] using Metric.mem_ball.mp hz'
      have hz'_hi : ‖z'‖ < 803 / 30 := by
        have htri : ‖z'‖ ≤ ‖p_mid‖ + ‖z' - p_mid‖ := by simpa using norm_add_le p_mid (z' - p_mid)
        linarith [hpmid_norm]
      have hz'_sq := pow_lt_pow_left₀ hz'_hi (norm_nonneg z') (by norm_num : 2 ≠ 0)
      have hpm : (1 / 2 : ℝ) • p_mid + p_mid = p₁ := by
        dsimp only [p_mid, p₁]; rw [← map_smul, ← map_add]; congr 1; norm_num
      have hdiff_eq : x' - (1 / 2 : ℝ) • z' = (x' - p₁) - (1 / 2 : ℝ) • (z' - p_mid) + p_mid := by
        rw [← hpm, smul_sub]; abel
      have hdiff_hi : ‖x' - (1 / 2 : ℝ) • z'‖ < 1609 / 60 := by
        rw [hdiff_eq]
        have h1 := norm_add_le ((x' - p₁) - (1 / 2 : ℝ) • (z' - p_mid)) p_mid
        have h2 := norm_sub_le (x' - p₁) ((1 / 2 : ℝ) • (z' - p_mid))
        rw [norm_smul, Real.norm_eq_abs] at h2; norm_num at h2; linarith [hpmid_norm]
      have hdiff_sq := pow_lt_pow_left₀ hdiff_hi (norm_nonneg _) (by norm_num : 2 ≠ 0)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_min (by linarith) (by linarith)))
    calc ENNReal.ofReal (C * (1 / 5) * Real.exp (-1080))
        = ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-1080)) * volume D) := by
          rw [hvolD, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hC_pos.le]
          congr 1; ring
      _ ≤ ENNReal.ofReal C * ∫⁻ z' in D, ENNReal.ofReal (Real.exp (min
            (-(‖x‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x' - (1 / 2 : ℝ) • z'‖ ^ 2))
            (-(‖x'‖ ^ 2 / 2 + 3 / 4 * ‖x‖ ^ 2)))) :=
          mul_le_mul_right (by rw [← setLIntegral_const]; exact setLIntegral_mono' hD hptD) _
      _ ≤ ENNReal.ofReal C * ∫⁻ z', ENNReal.ofReal (Real.exp (min
            (-(‖x‖ ^ 2 / 2 + ‖z'‖ ^ 2 / 2 + ‖x' - (1 / 2 : ℝ) • z'‖ ^ 2))
            (-(‖x'‖ ^ 2 / 2 + 3 / 4 * ‖x‖ ^ 2)))) :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  intro hrev; have h11 : (0 : ℝ) ≤ 1 * 1 := by norm_num
  have hμ : Measurable μ₀Bar := measurable_gibbsPDF 1 hV
  have hq : Measurable (Function.uncurry q₀) := (measurable_gibbsPDF 1 hV).comp measurable_snd
  have hacc := measurable_uncurry_naiveIndirectAcceptedDensity h11 hV measurable_id hInt hμ hq
  have hπG : Measurable (fun x : E1 ↦ ENNReal.ofReal (gibbsPDF 1 V x)) := hμ.ennreal_ofReal
  have hbal := hrev hA hB
  have hm_intB : Measurable (fun x : E1 ↦
      ∫⁻ x' in B, naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x x') :=
    hacc.lintegral_prod_right' (ν := volume.restrict B)
  have hm_intA : Measurable (fun x' : E1 ↦
      ∫⁻ x in A, naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x' x) :=
    hacc.lintegral_prod_right' (ν := volume.restrict A)
  have hlhs : ∫⁻ x in A, naiveIndirectKernel 1 V id 1 μ₀Bar q₀ x B ∂(gibbsMeasure 1 V) =
      ∫⁻ x in A, ∫⁻ x' in B,
        naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x x' * ENNReal.ofReal (gibbsPDF 1 V x) := by
    rw [setLIntegral_congr_fun hA (fun x hx ↦ by
        rw [naiveIndirectKernel_apply' h11 hV measurable_id hInt hμ hq x hB,
          indicator_of_notMem (Set.disjoint_left.mp hdisj hx), zero_mul, add_zero]),
      gibbsMeasure_eq_withDensity_gibbsPDF hV hInt,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hπG hm_intB hA]
    refine lintegral_congr fun x ↦ ?_; dsimp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ hacc.of_uncurry_left]; exact lintegral_congr fun _ ↦ mul_comm _ _
  have hrhs : ∫⁻ x' in B, naiveIndirectKernel 1 V id 1 μ₀Bar q₀ x' A ∂(gibbsMeasure 1 V) =
      ∫⁻ x in A, ∫⁻ x' in B,
        naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x' x * ENNReal.ofReal (gibbsPDF 1 V x') := by
    rw [setLIntegral_congr_fun hB (fun x' hx' ↦ by
        rw [naiveIndirectKernel_apply' h11 hV measurable_id hInt hμ hq x' hA,
          indicator_of_notMem (Set.disjoint_right.mp hdisj hx'), zero_mul, add_zero]),
      gibbsMeasure_eq_withDensity_gibbsPDF hV hInt,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hπG hm_intA hB]
    have hpull : (∫⁻ x' in B, ENNReal.ofReal (gibbsPDF 1 V x') *
          ∫⁻ x in A, naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x' x) =
        ∫⁻ x' in B, ∫⁻ x in A, naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x' x *
          ENNReal.ofReal (gibbsPDF 1 V x') := lintegral_congr fun x' ↦ by
      rw [← lintegral_const_mul _ hacc.of_uncurry_left]; exact lintegral_congr fun _ ↦ mul_comm _ _
    have hm_prod : Measurable (Function.uncurry fun x' x : E1 ↦
        naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x' x * ENNReal.ofReal (gibbsPDF 1 V x')) :=
      hacc.mul (hπG.comp measurable_fst)
    dsimp only [Pi.mul_apply]; rw [hpull]; exact lintegral_lintegral_swap hm_prod.aemeasurable
  rw [hlhs, hrhs] at hbal
  have hub : (∫⁻ x in A, ∫⁻ x' in B,
      naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x' x * ENNReal.ofReal (gibbsPDF 1 V x')) ≤
      volume A * (volume B * ENNReal.ofReal (C * 6 * Real.exp (-1094))) := by
    calc (∫⁻ x in A, ∫⁻ x' in B,
            naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x' x * ENNReal.ofReal (gibbsPDF 1 V x'))
        ≤ ∫⁻ _ in A, volume B * ENNReal.ofReal (C * 6 * Real.exp (-1094)) :=
          setLIntegral_mono' hA fun x _ ↦ by
            rw [mul_comm, ← setLIntegral_const]; exact setLIntegral_mono' hB (hrev_le x)
      _ = _ := by rw [setLIntegral_const, mul_comm]
  have hlb : volume A * (volume B * ENNReal.ofReal (C * (1 / 5) * Real.exp (-1080))) ≤
      ∫⁻ x in A, ∫⁻ x' in B,
        naiveIndirectAcceptedDensity 1 V id 1 μ₀Bar q₀ x x' * ENNReal.ofReal (gibbsPDF 1 V x) := by
    calc volume A * (volume B * ENNReal.ofReal (C * (1 / 5) * Real.exp (-1080)))
        = ∫⁻ _ in A, volume B * ENNReal.ofReal (C * (1 / 5) * Real.exp (-1080)) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ _ := setLIntegral_mono' hA fun x hx ↦ by
          rw [mul_comm, ← setLIntegral_const]; exact setLIntegral_mono' hB fun x' ↦ hfwd_ge x x' hx
  have hstrict : ENNReal.ofReal (C * 6 * Real.exp (-1094)) <
      ENNReal.ofReal (C * (1 / 5) * Real.exp (-1080)) := by
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
    have hexp14 : (30 : ℝ) < Real.exp 14 := by
      have h5 : (19 / 5 : ℝ) ^ 5 ≤ (Real.exp (14 / 5)) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (14 / 5 : ℝ)]) 5
      rw [← Real.exp_nat_mul, show (5 : ℕ) * (14 / 5 : ℝ) = 14 by norm_num] at h5
      linarith [show (30 : ℝ) < (19 / 5 : ℝ) ^ 5 by norm_num]
    rw [show C * (1 / 5) * Real.exp (-1080) = C * (1 / 5) * Real.exp (-1094) * Real.exp 14 by
      rw [mul_assoc (C * (1 / 5)), ← Real.exp_add]; norm_num]
    have := mul_pos hC_pos (Real.exp_pos (-1094)); nlinarith
  exact (hlb.trans_eq hbal |>.trans hub).not_gt
    (ENNReal.mul_lt_mul_right (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      measure_ball_lt_top.ne
      (ENNReal.mul_lt_mul_right (Metric.measure_ball_pos volume p₁ (by norm_num)).ne'
        measure_ball_lt_top.ne hstrict))

end NaiveIndirectReconstruction

end Papers.arxiv_2003_11962
