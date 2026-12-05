module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos P. Bakas, Vagelis Plevris, Andreas
   Langousis, Savvas A. Chatzichristofis, "ITSO: A novel Inverse Transform Sampling-based
   Optimization algorithm for stochastic search", arXiv:2001.02500v3,
   https://arxiv.org/abs/2001.02500v3, DOI: https://doi.org/10.1007/s00477-021-02025-w. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Sampling Kernels, Marginal CDFs, and Coordinate-Wise ITSO Trajectories

This module formalizes under standard Lean axioms the domain geometry, order-reversing sampling
kernels, normalized marginal probability densities and cumulative distribution functions, Laplace
concentration toward Dirac measures, illustrative benchmark objectives, and elitist coordinate-wise
inverse transform sampling trajectories from Sections 1 and 2 of Bakas, Plevris, Langousis, and
Chatzichristofis, *ITSO: A novel Inverse Transform Sampling-based Optimization algorithm for
stochastic search* (`arXiv:2001.02500v3`).

## Main declarations

* `Papers.arxiv_2001_02500.searchBox`, `Papers.arxiv_2001_02500.argMinSet`,
  `Papers.arxiv_2001_02500.constVec`, `Papers.arxiv_2001_02500.updateCoord`: compact Euclidean
  hyperrectangular search domain, global minimizer set with maximization-negation duality, and
  coordinate update operations.
* `Papers.arxiv_2001_02500.gaussianKernel`, `Papers.arxiv_2001_02500.shiftedGaussianKernel`,
  `Papers.arxiv_2001_02500.maxShiftKernel`,
  `Papers.arxiv_2001_02500.regularizedLinearKernel`: parametric order-reversing kernels and
  their monotonicity and small-regularization limit properties.
* `Papers.arxiv_2001_02500.normalizedKernelPdf`, `Papers.arxiv_2001_02500.kernelProbMeasure`,
  `Papers.arxiv_2001_02500.cdf_kernelProbMeasure_of_mem`,
  `Papers.arxiv_2001_02500.kernelGaussianProbMeasure`: normalized kernel density on `[lb, ub]`,
  associated real probability law, and exact interval-integral representation of its cumulative
  distribution function.
* `Papers.arxiv_2001_02500.tendsto_kernelGaussianProbMeasure_dirac`,
  `Papers.arxiv_2001_02500.tendsto_shiftedGaussianProbMeasure_dirac`,
  `Papers.arxiv_2001_02500.tendsto_kernelGaussianProbMeasure_negShiftedQuad`,
  `Papers.arxiv_2001_02500.not_tendsto_kernelGaussianProbMeasure_negShiftedQuad_dirac_five`:
  weak convergence of Gaussian kernel laws to the Dirac law at a unique minimizer when
  `0 ≤ h x_m` (or after shifting by `f x_m`), together with an explicit negative-minimum
  counterexample on the benchmark `(x - 5)^2 - 5` where the unshifted Gaussian kernel concentrates
  at the zero `5 - √5` rather than the minimizer `5`.
* `Papers.arxiv_2001_02500.fig1Objective`, `Papers.arxiv_2001_02500.fig2Objective`,
  `Papers.arxiv_2001_02500.existsUnique_mem_argMinSet_fig2Objective_univ`,
  `Papers.arxiv_2001_02500.mem_Ioo_of_mem_argMinSet_fig2Objective_univ`: Heaviside CDF limit for
  `(x - 5)^2` and global minimizer uniqueness and four-decimal localization `(-2.24, -2.2399)` for
  `sin (x + 7/10) + (x + 7/10)^2 / 100`.
* `Papers.arxiv_2001_02500.itsoCandidate`, `Papers.arxiv_2001_02500.itsoStep`,
  `Papers.arxiv_2001_02500.itsoTrajectory`,
  `Papers.arxiv_2001_02500.f_itsoTrajectory_antitone`,
  `Papers.arxiv_2001_02500.itsoTrajectory_mem_searchBox`: elitist coordinate-wise inverse
  transform sampling updates, monotone objective decrease, and search-box invariance.

## Source correspondence

* Section 1 (`main.tex`, lines 55–65, Equation 1): `searchBox`,
  `argMinSet`, `argMinSet_neg`, `argMinSet_searchBox_nonempty`.
* Section 2 (`main.tex`, lines 77–94, Equations 2–5):
  `gaussianKernel`, `shiftedGaussianKernel`, `maxShiftKernel`, `regularizedLinearKernel`,
  `tendsto_kernelGaussianProbMeasure_dirac`, `tendsto_shiftedGaussianProbMeasure_dirac`.
* Section 2 (`main.tex`, lines 95–107, Equations 6–7):
  `normalizedKernelPdf`, `kernelProbMeasure`, `cdf_kernelProbMeasure_of_mem`.
* Section 2, Algorithm 1 (`main.tex`, lines 126–145): `itsoCandidate`,
  `itsoStep`, `itsoTrajectory`, `map_itsoCandidate_volume_Ioo`, `f_itsoTrajectory_antitone`,
  `itsoTrajectory_mem_searchBox`.
* Section 2, Figures 1–2 (`main.tex`, lines 109–184, and Appendix B Equations 34–35):
  `fig1Objective`, `fig2Objective`, `negShiftedQuad`.

## Implementation notes

* In Section 2 (`main.tex`, lines 78–85, Equations 2–3), the unshifted Gaussian
  kernel `k_i(f) = \exp(-f(x)^2 g(i))` is stated to concentrate at `\mathrm{arg\,min}\,f` as
  `g(i) \to +\infty`. Because `x \mapsto f(x)^2` reverses order only where `f \ge 0`, when the
  minimum value of `f` is negative the unshifted kernel concentrates at minima of `|f|` rather
  than `f`. On the benchmark `f_{x\_5}(x) = (x - 5)^2 - 5` (Equation 34) over `[0, 5]`, the
  unique global minimizer is `5` (`f(5) = -5`), whereas the normalized unshifted Gaussian kernel
  law converges weakly to `\delta_{5 - \sqrt{5}}` (`f(5 - \sqrt{5}) = 0`) and not to `\delta_5`
  (`tendsto_kernelGaussianProbMeasure_negShiftedQuad`,
  `not_tendsto_kernelGaussianProbMeasure_negShiftedQuad_dirac_five`). Concentration at `x_m`
  holds whenever `0 \le f(x_m)` (`tendsto_kernelGaussianProbMeasure_dirac`) or for the shifted
  kernel `\exp(-(f(x) - f(x_m))^2 g(i))` (`tendsto_shiftedGaussianProbMeasure_dirac`).
* Routine formalization conventions: in Section 1 (`main.tex`, line 55), `f : A \to \mathbb{R}^n`
  is a typographical slip for a real-valued objective `f : A \to \mathbb{R}` (as in Equation 1);
  in Equation 6, the nonnegative kernel `k(f(\cdot))` is normalized by its positive
  integral over `[lb_j, ub_j]` so that `P_{X_j}` defines a probability density integrating to `1`
  on `[lb_j, ub_j]`; and in Figure 2, the reported two-decimal center
  `x_m = -2.24` corresponds to the exact unique global minimizer located in `(-2.24, -2.2399)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2001_02500

/-! ### Section 1: Euclidean Search Box and Global Minimizer Set -/

/-- Axis-aligned compact hyperrectangular search domain `{x ∈ ℝⁿ | ∀ j, lb j ≤ x j ≤ ub j}`. -/
def searchBox {n : ℕ} (lb ub : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j, x j ∈ Set.Icc (lb j) (ub j)}

/-- Explicit set-builder characterization of `searchBox`. -/
theorem searchBox_def {n : ℕ} (lb ub : Fin n → ℝ) :
    searchBox lb ub = {x | ∀ j, x j ∈ Set.Icc (lb j) (ub j)} := by
  rfl

/-- Coordinatewise membership characterization for `searchBox`. -/
@[simp, grind =]
theorem mem_searchBox_iff {n : ℕ} {lb ub : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ searchBox lb ub ↔ ∀ j, x j ∈ Set.Icc (lb j) (ub j) := by
  rfl

/-- The hyperrectangular search domain `searchBox lb ub` is closed in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_searchBox {n : ℕ} (lb ub : Fin n → ℝ) : IsClosed (searchBox lb ub) := by
  have heq : searchBox lb ub =
      ⋂ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' Set.Icc (lb j) (ub j) := by
    ext x
    simp [searchBox]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous

/-- The hyperrectangular search domain `searchBox lb ub` is compact in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_searchBox {n : ℕ} (lb ub : Fin n → ℝ) : IsCompact (searchBox lb ub) := by
  have heq : searchBox lb ub =
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' (Set.univ.pi fun j ↦ Set.Icc (lb j) (ub j)) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun j _ ↦ hx j, rfl⟩
    · rintro ⟨y, hy, rfl⟩ j
      exact hy j (Set.mem_univ j)
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- The hyperrectangular search domain `searchBox lb ub` is Borel measurable. -/
theorem measurableSet_searchBox {n : ℕ} (lb ub : Fin n → ℝ) : MeasurableSet (searchBox lb ub) :=
  (isClosed_searchBox lb ub).measurableSet

/-- A hyperrectangular search box is nonempty if and only if every lower bound is at most the
corresponding upper bound. -/
theorem searchBox_nonempty_iff {n : ℕ} {lb ub : Fin n → ℝ} :
    (searchBox lb ub).Nonempty ↔ ∀ j, lb j ≤ ub j := by
  constructor
  · rintro ⟨x, hx⟩ j
    exact (hx j).1.trans (hx j).2
  · intro h
    exact ⟨WithLp.toLp 2 lb, fun j ↦ ⟨le_rfl, h j⟩⟩

/-- The set of global minimizers of a real-valued objective `f` on a domain `A`. -/
def argMinSet {α : Type*} (f : α → ℝ) (A : Set α) : Set α :=
  {x ∈ A | IsMinOn f A x}

/-- Explicit set-builder characterization of `argMinSet`. -/
theorem argMinSet_def {α : Type*} (f : α → ℝ) (A : Set α) :
    argMinSet f A = {x ∈ A | IsMinOn f A x} := by
  rfl

/-- Pointwise inequality characterization of membership in `argMinSet`. -/
@[simp, grind =]
theorem mem_argMinSet_iff {α : Type*} {f : α → ℝ} {A : Set α} {x : α} :
    x ∈ argMinSet f A ↔ x ∈ A ∧ ∀ y ∈ A, f x ≤ f y := by
  simp [argMinSet_def, isMinOn_iff]

/-- Every global minimizer of `f` on `A` belongs to `A`. -/
theorem argMinSet_subset {α : Type*} (f : α → ℝ) (A : Set α) : argMinSet f A ⊆ A := by
  exact fun _ hx ↦ hx.1

/-- Minimizing the negated objective `-f` on `A` coincides with maximizing `f` on `A`. -/
theorem argMinSet_neg {α : Type*} (f : α → ℝ) (A : Set α) :
    argMinSet (-f) A = {x ∈ A | IsMaxOn f A x} := by
  ext x
  simp [argMinSet_def, isMinOn_iff, isMaxOn_iff]

/-- Any objective continuous on a nonempty compact search box attains at least one global
minimizer. -/
theorem argMinSet_searchBox_nonempty {n : ℕ} {lb ub : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlu : ∀ j, lb j ≤ ub j)
    (hf : ContinuousOn f (searchBox lb ub)) :
    (argMinSet f (searchBox lb ub)).Nonempty := by
  exact (isCompact_searchBox lb ub).exists_isMinOn (searchBox_nonempty_iff.mpr hlu) hf

/-- Constant vector `(c, …, c)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def constVec (n : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ c)

/-- Explicit definition of `constVec`. -/
theorem constVec_def (n : ℕ) (c : ℝ) : constVec n c = WithLp.toLp 2 (fun _ ↦ c) := by
  rfl

/-- Coordinate evaluation of `constVec`. -/
@[simp, grind =]
theorem constVec_apply (n : ℕ) (c : ℝ) (j : Fin n) : constVec n c j = c := by
  rfl

/-- A constant vector lies in `searchBox lb ub` whenever the constant belongs to each coordinate
interval `[lb j, ub j]`. -/
theorem constVec_mem_searchBox {n : ℕ} {lb ub : Fin n → ℝ} {c : ℝ}
    (hc : ∀ j, c ∈ Set.Icc (lb j) (ub j)) :
    constVec n c ∈ searchBox lb ub := by
  exact fun j ↦ hc j

/-- Vector obtained from `x` by replacing coordinate `j` with `v` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def updateCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (v : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) j v)

/-- Explicit definition of `updateCoord`. -/
theorem updateCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (v : ℝ) :
    updateCoord x j v = WithLp.toLp 2 (Function.update (WithLp.ofLp x) j v) := by
  rfl

/-- Evaluating `updateCoord x j v` at the updated coordinate `j` returns `v`. -/
@[simp, grind =]
theorem updateCoord_same {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (v : ℝ) :
    updateCoord x j v j = v := by
  simp [updateCoord]

/-- Evaluating `updateCoord x j v` at any coordinate `k ≠ j` preserves `x k`. -/
@[simp]
theorem updateCoord_of_ne {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {j k : Fin n} (v : ℝ)
    (h : k ≠ j) : updateCoord x j v k = x k := by
  simp [updateCoord, h]

/-- Updating coordinate `j` of a point in `searchBox lb ub` by a value in `[lb j, ub j]` stays
inside `searchBox lb ub`. -/
theorem updateCoord_mem_searchBox {n : ℕ} {lb ub : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} {v : ℝ} (hx : x ∈ searchBox lb ub) (hv : v ∈ Set.Icc (lb j) (ub j)) :
    updateCoord x j v ∈ searchBox lb ub := by
  intro k
  by_cases hkj : k = j
  · subst hkj
    simpa using hv
  · simpa [hkj] using hx k

/-- Continuity of single-coordinate replacement `v ↦ updateCoord x j v`. -/
theorem continuous_updateCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Continuous (fun v ↦ updateCoord x j v) := by
  have heq : (fun v ↦ updateCoord x j v) =
      fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (Function.update (WithLp.ofLp x) j v) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
  by_cases hkj : k = j
  · subst hkj
    simpa using continuous_id'
  · simpa [hkj] using continuous_const

/-! ### Section 2: Order-Reversing Sampling Kernels -/

/-- Parametric unshifted Gaussian kernel `x ↦ exp (- f(x)^2 * g(i))`. -/
noncomputable def gaussianKernel {α : Type*} (f : α → ℝ) (g : ℕ → ℝ) (i : ℕ) (x : α) : ℝ :=
  Real.exp (-(f x) ^ 2 * g i)

/-- Explicit formula for `gaussianKernel`. -/
theorem gaussianKernel_def {α : Type*} (f : α → ℝ) (g : ℕ → ℝ) (i : ℕ) (x : α) :
    gaussianKernel f g i x = Real.exp (-(f x) ^ 2 * g i) := by
  rfl

/-- The Gaussian kernel is strictly positive everywhere. -/
theorem gaussianKernel_pos {α : Type*} (f : α → ℝ) (g : ℕ → ℝ) (i : ℕ) (x : α) :
    0 < gaussianKernel f g i x := by
  exact Real.exp_pos _

/-- When `g i ≥ 0`, `gaussianKernel f g i` reverses order on nonnegative values of `f`. -/
theorem gaussianKernel_le_of_nonneg_of_le {α : Type*} {f : α → ℝ} {g : ℕ → ℝ} {i : ℕ} {x y : α}
    (hg : 0 ≤ g i) (hfx : 0 ≤ f x) (hfxy : f x ≤ f y) :
    gaussianKernel f g i y ≤ gaussianKernel f g i x := by
  rw [gaussianKernel_def, gaussianKernel_def, Real.exp_le_exp]
  have hsq : (f x) ^ 2 ≤ (f y) ^ 2 := pow_le_pow_left₀ hfx hfxy 2
  have hmul : (f x) ^ 2 * g i ≤ (f y) ^ 2 * g i := mul_le_mul_of_nonneg_right hsq hg
  linarith

/-- Minimum-shifted Gaussian kernel `x ↦ exp (- (f(x) - fMin)^2 * g(i))`, which restores global
order reversal regardless of the sign of `fMin`. -/
noncomputable def shiftedGaussianKernel {α : Type*} (f : α → ℝ) (fMin : ℝ) (g : ℕ → ℝ) (i : ℕ)
    (x : α) : ℝ :=
  Real.exp (-(f x - fMin) ^ 2 * g i)

/-- Explicit formula for `shiftedGaussianKernel`. -/
theorem shiftedGaussianKernel_def {α : Type*} (f : α → ℝ) (fMin : ℝ) (g : ℕ → ℝ) (i : ℕ)
    (x : α) : shiftedGaussianKernel f fMin g i x = Real.exp (-(f x - fMin) ^ 2 * g i) := by
  rfl

/-- At shift `fMin = 0`, `shiftedGaussianKernel` reduces to `gaussianKernel`. -/
@[simp]
theorem shiftedGaussianKernel_zero {α : Type*} (f : α → ℝ) (g : ℕ → ℝ) (i : ℕ) (x : α) :
    shiftedGaussianKernel f 0 g i x = gaussianKernel f g i x := by
  simp [shiftedGaussianKernel, gaussianKernel]

/-- The shifted Gaussian kernel is strictly positive everywhere. -/
theorem shiftedGaussianKernel_pos {α : Type*} (f : α → ℝ) (fMin : ℝ) (g : ℕ → ℝ) (i : ℕ)
    (x : α) : 0 < shiftedGaussianKernel f fMin g i x := by
  exact Real.exp_pos _

/-- When `g i ≥ 0`, `shiftedGaussianKernel f fMin g i` reverses order on all values
above `fMin`. -/
theorem shiftedGaussianKernel_le_of_le {α : Type*} {f : α → ℝ} {fMin : ℝ} {g : ℕ → ℝ} {i : ℕ}
    {x y : α} (hg : 0 ≤ g i) (hfx : fMin ≤ f x) (hfxy : f x ≤ f y) :
    shiftedGaussianKernel f fMin g i y ≤ shiftedGaussianKernel f fMin g i x := by
  exact gaussianKernel_le_of_nonneg_of_le (f := fun z ↦ f z - fMin) hg (sub_nonneg.mpr hfx)
    (sub_le_sub_right hfxy fMin)

/-- Upper-bound shift kernel `x ↦ fMax - f(x)`. -/
def maxShiftKernel {α : Type*} (f : α → ℝ) (fMax : ℝ) (x : α) : ℝ :=
  fMax - f x

/-- Explicit formula for `maxShiftKernel`. -/
theorem maxShiftKernel_def {α : Type*} (f : α → ℝ) (fMax : ℝ) (x : α) :
    maxShiftKernel f fMax x = fMax - f x := by
  rfl

/-- The upper-bound shift kernel is nonnegative whenever `f x ≤ fMax`. -/
theorem maxShiftKernel_nonneg {α : Type*} {f : α → ℝ} {fMax : ℝ} {x : α} (hx : f x ≤ fMax) :
    0 ≤ maxShiftKernel f fMax x := by
  exact sub_nonneg.mpr hx

/-- The upper-bound shift kernel strictly reverses strict inequalities of `f`. -/
theorem maxShiftKernel_lt_iff {α : Type*} {f : α → ℝ} {fMax : ℝ} {x y : α} :
    maxShiftKernel f fMax x < maxShiftKernel f fMax y ↔ f y < f x := by
  exact sub_lt_sub_iff_left fMax

/-- Regularized affine min-max kernel `1 - (f(x) - fMin + e) / (fMax - fMin + e)`. -/
noncomputable def regularizedLinearKernel {α : Type*} (f : α → ℝ) (fMin fMax e : ℝ) (x : α) : ℝ :=
  1 - (f x - fMin + e) / (fMax - fMin + e)

/-- Explicit formula for `regularizedLinearKernel`. -/
theorem regularizedLinearKernel_def {α : Type*} (f : α → ℝ) (fMin fMax e : ℝ) (x : α) :
    regularizedLinearKernel f fMin fMax e x = 1 - (f x - fMin + e) / (fMax - fMin + e) := by
  rfl

/-- Algebraic simplification of `regularizedLinearKernel` when the denominator is nonzero. -/
theorem regularizedLinearKernel_eq_div {α : Type*} (f : α → ℝ) {fMin fMax e : ℝ} (x : α)
    (h : fMax - fMin + e ≠ 0) :
    regularizedLinearKernel f fMin fMax e x = (fMax - f x) / (fMax - fMin + e) := by
  rw [regularizedLinearKernel_def]
  field_simp [h]
  ring

/-- For `f x ∈ [fMin, fMax]` and positive regularization `e > 0`, `regularizedLinearKernel` takes
values in `[0, 1]`. -/
theorem regularizedLinearKernel_mem_Icc {α : Type*} {f : α → ℝ} {fMin fMax e : ℝ} {x : α}
    (hx : f x ∈ Set.Icc fMin fMax) (he : 0 < e) :
    regularizedLinearKernel f fMin fMax e x ∈ Set.Icc 0 1 := by
  have hden : 0 < fMax - fMin + e := by linarith [hx.1, hx.2]
  rw [regularizedLinearKernel_eq_div f x hden.ne']
  refine ⟨div_nonneg (sub_nonneg.mpr hx.2) hden.le, (div_le_one hden).mpr ?_⟩
  linarith [hx.1]

/-- For nonnegative denominator `0 ≤ fMax - fMin + e`, `regularizedLinearKernel` reverses order. -/
theorem regularizedLinearKernel_le_of_le {α : Type*} {f : α → ℝ} {fMin fMax e : ℝ} {x y : α}
    (hden : 0 ≤ fMax - fMin + e) (hfxy : f x ≤ f y) :
    regularizedLinearKernel f fMin fMax e y ≤ regularizedLinearKernel f fMin fMax e x := by
  rw [regularizedLinearKernel_def, regularizedLinearKernel_def]
  refine sub_le_sub_left ?_ 1
  exact div_le_div_of_nonneg_right (by linarith) hden

/-- As the regularization parameter `e` tends to `0⁺` for `fMin < fMax`,
`regularizedLinearKernel f fMin fMax e x` converges to `(fMax - f x) / (fMax - fMin)`. -/
theorem tendsto_regularizedLinearKernel_nhdsGT_zero {α : Type*} (f : α → ℝ) {fMin fMax : ℝ}
    (h : fMin < fMax) (x : α) :
    Tendsto (fun e ↦ regularizedLinearKernel f fMin fMax e x) (𝓝[>] 0)
      (𝓝 ((fMax - f x) / (fMax - fMin))) := by
  have hden_ne : fMax - fMin ≠ 0 := sub_ne_zero.mpr h.ne'
  have hcont : Tendsto (fun e : ℝ ↦ (fMax - f x) / (fMax - fMin + e)) (𝓝 0)
      (𝓝 ((fMax - f x) / (fMax - fMin))) := by
    have hadd : Tendsto (fun e : ℝ ↦ fMax - fMin + e) (𝓝 0) (𝓝 (fMax - fMin)) := by
      simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact tendsto_const_nhds.div hadd hden_ne
  refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have hpos : 0 < fMax - fMin + e := by linarith [Set.mem_Ioi.mp he]
  exact (regularizedLinearKernel_eq_div f x hpos.ne').symm

/-! ### Section 3: Normalized Kernel PDF, Probability Measure, and Marginal CDF -/

/-- Normalized univariate kernel density supported on `[lb, ub]`. -/
noncomputable def normalizedKernelPdf (lb ub : ℝ) (w : ℝ → ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc lb ub) (fun x ↦ w x / ∫ ξ in lb..ub, w ξ)

/-- Explicit indicator formula for `normalizedKernelPdf`. -/
theorem normalizedKernelPdf_def (lb ub : ℝ) (w : ℝ → ℝ) :
    normalizedKernelPdf lb ub w =
      Set.indicator (Set.Icc lb ub) (fun x ↦ w x / ∫ ξ in lb..ub, w ξ) := by
  rfl

/-- Inside `[lb, ub]`, `normalizedKernelPdf` equals `w x / ∫ ξ in lb..ub, w ξ`. -/
theorem normalizedKernelPdf_of_mem {lb ub x : ℝ} (w : ℝ → ℝ) (hx : x ∈ Set.Icc lb ub) :
    normalizedKernelPdf lb ub w x = w x / ∫ ξ in lb..ub, w ξ := by
  exact Set.indicator_of_mem hx _

/-- Outside `[lb, ub]`, `normalizedKernelPdf` vanishes. -/
theorem normalizedKernelPdf_of_notMem {lb ub x : ℝ} (w : ℝ → ℝ) (hx : x ∉ Set.Icc lb ub) :
    normalizedKernelPdf lb ub w x = 0 := by
  exact Set.indicator_of_notMem hx _

/-- When `lb ≤ ub` and `w` is nonnegative on `[lb, ub]`, `normalizedKernelPdf lb ub w` is
nonnegative everywhere on `ℝ`. -/
theorem normalizedKernelPdf_nonneg {lb ub : ℝ} {w : ℝ → ℝ} (hlu : lb ≤ ub)
    (hw_nonneg : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x) (x : ℝ) :
    0 ≤ normalizedKernelPdf lb ub w x := by
  by_cases hx : x ∈ Set.Icc lb ub
  · rw [normalizedKernelPdf_of_mem w hx]
    have hint_nn : 0 ≤ ∫ ξ in lb..ub, w ξ :=
      intervalIntegral.integral_nonneg hlu hw_nonneg
    exact div_nonneg (hw_nonneg x hx) hint_nn
  · rw [normalizedKernelPdf_of_notMem w hx]

private theorem integrable_normalizedKernelPdf {lb ub : ℝ} {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc lb ub)) :
    Integrable (normalizedKernelPdf lb ub w) volume := by
  rw [normalizedKernelPdf_def, integrable_indicator_iff measurableSet_Icc]
  exact hw_int.div_const _

private theorem integral_normalizedKernelPdf_eq_one {lb ub : ℝ} {w : ℝ → ℝ} (hlu : lb < ub)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) :
    ∫ x, normalizedKernelPdf lb ub w x = 1 := by
  rw [normalizedKernelPdf_def, integral_indicator measurableSet_Icc, integral_div,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu.le]
  exact div_self hw_pos.ne'

/-- Under integrability, nonnegativity on `[lb, ub]`, and positive normalizing integral,
`volume.withDensity (ENNReal.ofReal ∘ normalizedKernelPdf lb ub w)` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_normalizedKernelPdf {lb ub : ℝ} {w : ℝ → ℝ}
    (hlu : lb < ub) (hw_int : IntegrableOn w (Set.Icc lb ub))
    (hw_nonneg : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x) (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) :
    IsProbabilityMeasure
      (Measure.withDensity volume (fun x ↦ ENNReal.ofReal (normalizedKernelPdf lb ub w x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_normalizedKernelPdf hw_int)
      (ae_of_all _ (normalizedKernelPdf_nonneg hlu.le hw_nonneg)),
    integral_normalizedKernelPdf_eq_one hlu hw_pos, ENNReal.ofReal_one]

/-- Probability measure on `ℝ` with density `normalizedKernelPdf lb ub w`. -/
noncomputable def kernelProbMeasure (lb ub : ℝ) (w : ℝ → ℝ) (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) : ProbabilityMeasure ℝ :=
  ⟨Measure.withDensity volume (fun x ↦ ENNReal.ofReal (normalizedKernelPdf lb ub w x)),
    isProbabilityMeasure_withDensity_normalizedKernelPdf hlu hw_int hw_nonneg hw_pos⟩

/-- Coercion of `kernelProbMeasure` to `Measure ℝ`. -/
@[simp]
theorem coe_kernelProbMeasure (lb ub : ℝ) (w : ℝ → ℝ) (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) :
    (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) =
      Measure.withDensity volume (fun x ↦ ENNReal.ofReal (normalizedKernelPdf lb ub w x)) := by
  rfl

/-- `kernelProbMeasure` assigns zero mass to the complement of `[lb, ub]`. -/
theorem kernelProbMeasure_compl_Icc_eq_zero (lb ub : ℝ) (w : ℝ → ℝ) (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) :
    (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) (Set.Icc lb ub)ᶜ = 0 := by
  rw [coe_kernelProbMeasure, withDensity_apply _ measurableSet_Icc.compl]
  have hzero : ∀ᵐ x ∂volume.restrict (Set.Icc lb ub)ᶜ,
      ENNReal.ofReal (normalizedKernelPdf lb ub w x) = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc.compl]
    exact ae_of_all _ fun x hx ↦ by simp [normalizedKernelPdf_of_notMem w hx]
  exact lintegral_eq_zero_iff'
    ((integrable_normalizedKernelPdf hw_int).aemeasurable.ennreal_ofReal.restrict) |>.mpr hzero

/-- Below or at the lower bound `lb`, the cumulative distribution function of `kernelProbMeasure`
vanishes. -/
theorem cdf_kernelProbMeasure_of_le_lb {lb ub x : ℝ} {w : ℝ → ℝ} (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ t ∈ Set.Icc lb ub, 0 ≤ w t)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) (hx : x ≤ lb) :
    cdf (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) x = 0 := by
  let μ : Measure ℝ := kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos
  have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hIio : μ (Set.Iio lb) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_)
      (kernelProbMeasure_compl_Icc_eq_zero lb ub w hlu hw_int hw_nonneg hw_pos)
    intro hyIcc
    exact (not_le_of_gt hy) hyIcc.1
  have hsing : μ {lb} = 0 := hac (measure_singleton lb)
  have hIic_lb : μ (Set.Iic lb) = 0 := by
    rw [← Iio_union_right, measure_union_null hIio hsing]
  have hIic_x : μ (Set.Iic x) = 0 := measure_mono_null (Iic_subset_Iic.mpr hx) hIic_lb
  rw [cdf_eq_real, measureReal_def, hIic_x, ENNReal.toReal_zero]

/-- At or above the upper bound `ub`, the cumulative distribution function of `kernelProbMeasure`
is `1`. -/
theorem cdf_kernelProbMeasure_of_ub_le {lb ub x : ℝ} {w : ℝ → ℝ} (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ t ∈ Set.Icc lb ub, 0 ≤ w t)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) (hx : ub ≤ x) :
    cdf (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) x = 1 := by
  refine Measure.cdf_eq_one_of_ae_le _ ?_
  have hae : ∀ᵐ y ∂(kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ),
      y ∈ Set.Icc lb ub := by
    rw [ae_iff]
    exact kernelProbMeasure_compl_Icc_eq_zero lb ub w hlu hw_int hw_nonneg hw_pos
  exact hae.mono fun y hy ↦ hy.2.trans hx

/-- For every `x ∈ [lb, ub]`, the cumulative distribution function of `kernelProbMeasure` equals
the definite integral of `normalizedKernelPdf lb ub w` from `lb` to `x`. -/
theorem cdf_kernelProbMeasure_of_mem {lb ub x : ℝ} {w : ℝ → ℝ} (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ t ∈ Set.Icc lb ub, 0 ≤ w t)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) (hx : x ∈ Set.Icc lb ub) :
    cdf (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) x =
      ∫ ξ in lb..x, normalizedKernelPdf lb ub w ξ := by
  let μ : Measure ℝ := kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos
  have hcompl : μ (Set.Icc lb ub)ᶜ = 0 :=
    kernelProbMeasure_compl_Icc_eq_zero lb ub w hlu hw_int hw_nonneg hw_pos
  have hinter : Set.Iic x ∩ Set.Icc lb ub = Set.Icc lb x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hyx, hylb, _⟩ ↦ ⟨hylb, hyx⟩, fun ⟨hylb, hyx⟩ ↦ ⟨hyx, hylb, hyx.trans hx.2⟩⟩
  have hae_eq : (Set.Iic x : Set ℝ) =ᵐ[μ] Set.Icc lb x := by
    rw [← hinter]
    have hae : ∀ᵐ y ∂μ, y ∈ Set.Icc lb ub := by rwa [ae_iff]
    exact hae.mono fun y hy ↦ by simp [hy]
  rw [cdf_eq_real, measureReal_congr hae_eq]
  change (Measure.withDensity volume
    (fun t ↦ ENNReal.ofReal (normalizedKernelPdf lb ub w t))).real (Set.Icc lb x) = _
  rw [TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (normalizedKernelPdf_nonneg hlu.le hw_nonneg))
      measurableSet_Icc (integrable_normalizedKernelPdf hw_int).aemeasurable.restrict,
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hx.1]

/-- Unrestricted interval-integral identity for the cumulative distribution function of
`kernelProbMeasure` across all `x : ℝ`. -/
theorem cdf_kernelProbMeasure_eq_integral {lb ub : ℝ} {w : ℝ → ℝ} (hlu : lb < ub)
    (hw_int : IntegrableOn w (Set.Icc lb ub)) (hw_nonneg : ∀ t ∈ Set.Icc lb ub, 0 ≤ w t)
    (hw_pos : 0 < ∫ ξ in lb..ub, w ξ) (x : ℝ) :
    cdf (kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos : Measure ℝ) x =
      ∫ ξ in lb..x, normalizedKernelPdf lb ub w ξ := by
  have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
    (coe_kernelProbMeasure lb ub w hlu hw_int hw_nonneg hw_pos)
    (integrable_normalizedKernelPdf hw_int).aemeasurable
    (ae_of_all _ (normalizedKernelPdf_nonneg hlu.le hw_nonneg)) lb x
  rw [cdf_kernelProbMeasure_of_le_lb hlu hw_int hw_nonneg hw_pos le_rfl, sub_zero] at hsub
  exact hsub

private theorem continuousOn_gaussianKernel {lb ub : ℝ} {h : ℝ → ℝ} (g : ℕ → ℝ) (i : ℕ)
    (hh_cont : ContinuousOn h (Set.Icc lb ub)) :
    ContinuousOn (gaussianKernel h g i) (Set.Icc lb ub) :=
  Real.continuous_exp.comp_continuousOn (((hh_cont.pow 2).neg).mul continuousOn_const)

private theorem integral_gaussianKernel_pos {lb ub : ℝ} {h : ℝ → ℝ} (g : ℕ → ℝ) (i : ℕ)
    (hlu : lb < ub) (hh_cont : ContinuousOn h (Set.Icc lb ub)) :
    0 < ∫ ξ in lb..ub, gaussianKernel h g i ξ :=
  intervalIntegral.integral_pos hlu (continuousOn_gaussianKernel g i hh_cont)
    (fun x _ ↦ (gaussianKernel_pos h g i x).le)
    ⟨lb, left_mem_Icc.mpr hlu.le, gaussianKernel_pos h g i lb⟩

/-- Specialized probability measure on `[lb, ub]` built from the strictly positive Gaussian kernel
`gaussianKernel h g i`, requiring no auxiliary integral-positivity hypothesis. -/
noncomputable def kernelGaussianProbMeasure (lb ub : ℝ) (h : ℝ → ℝ) (g : ℕ → ℝ) (hlu : lb < ub)
    (hh_cont : ContinuousOn h (Set.Icc lb ub)) (i : ℕ) : ProbabilityMeasure ℝ :=
  kernelProbMeasure lb ub (gaussianKernel h g i) hlu
    (continuousOn_gaussianKernel g i hh_cont).integrableOn_Icc
    (fun x _ ↦ (gaussianKernel_pos h g i x).le)
    (integral_gaussianKernel_pos g i hlu hh_cont)

/-- Coercion of `kernelGaussianProbMeasure` to `Measure ℝ`. -/
theorem coe_kernelGaussianProbMeasure (lb ub : ℝ) (h : ℝ → ℝ) (g : ℕ → ℝ) (hlu : lb < ub)
    (hh_cont : ContinuousOn h (Set.Icc lb ub)) (i : ℕ) :
    (kernelGaussianProbMeasure lb ub h g hlu hh_cont i : Measure ℝ) =
      Measure.withDensity volume
        (fun x ↦ ENNReal.ofReal (normalizedKernelPdf lb ub (gaussianKernel h g i) x)) := by
  rfl

/-- `kernelGaussianProbMeasure` assigns zero mass outside `[lb, ub]`. -/
theorem kernelGaussianProbMeasure_compl_Icc_eq_zero (lb ub : ℝ) (h : ℝ → ℝ) (g : ℕ → ℝ)
    (hlu : lb < ub) (hh_cont : ContinuousOn h (Set.Icc lb ub)) (i : ℕ) :
    (kernelGaussianProbMeasure lb ub h g hlu hh_cont i : Measure ℝ) (Set.Icc lb ub)ᶜ = 0 := by
  exact kernelProbMeasure_compl_Icc_eq_zero lb ub (gaussianKernel h g i) hlu _ _ _

/-! ### Section 4: Laplace Dirac Concentration and Negative-Minimum Discrepancy -/

/-- Dirac point mass at `x_m` packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def diracProbMeasure (x_m : ℝ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac x_m, Measure.dirac.isProbabilityMeasure⟩

/-- Coercion of `diracProbMeasure x_m` to `Measure ℝ` is `Measure.dirac x_m`. -/
@[simp]
theorem coe_diracProbMeasure (x_m : ℝ) :
    (diracProbMeasure x_m : Measure ℝ) = Measure.dirac x_m := by
  rfl

private theorem integral_abs_sub_kernelGaussianProbMeasure {lb ub x_m : ℝ} {h : ℝ → ℝ}
    {g : ℕ → ℝ} (hlu : lb < ub) (hh_cont : ContinuousOn h (Set.Icc lb ub)) (φ : ℝ →ᵇ ℝ)
    (i : ℕ) :
    ∫ x, |φ x - φ x_m| ∂(kernelGaussianProbMeasure lb ub h g hlu hh_cont i : Measure ℝ) =
      (∫ x in Set.Icc lb ub, gaussianKernel h g i x * |φ x - φ x_m|) /
        ∫ x in Set.Icc lb ub, gaussianKernel h g i x := by
  let w := gaussianKernel h g i
  have hw_int : IntegrableOn w (Set.Icc lb ub) :=
    (continuousOn_gaussianKernel g i hh_cont).integrableOn_Icc
  have hw_nn : ∀ x ∈ Set.Icc lb ub, 0 ≤ w x := fun x _ ↦ (gaussianKernel_pos h g i x).le
  rw [kernelGaussianProbMeasure, coe_kernelProbMeasure,
    TauCeti.Probability.integral_withDensity_ofReal
      (integrable_normalizedKernelPdf hw_int).aemeasurable
      (ae_of_all _ (normalizedKernelPdf_nonneg hlu.le hw_nn))]
  have hind : (fun x ↦ normalizedKernelPdf lb ub w x • |φ x - φ x_m|) =
      Set.indicator (Set.Icc lb ub)
        (fun x ↦ (w x * |φ x - φ x_m|) / ∫ ξ in lb..ub, w ξ) := by
    ext x
    by_cases hx : x ∈ Set.Icc lb ub
    · simp [normalizedKernelPdf_of_mem w hx, Set.indicator_of_mem hx, div_mul_eq_mul_div]
    · simp [normalizedKernelPdf_of_notMem w hx, Set.indicator_of_notMem hx]
  rw [hind, integral_indicator measurableSet_Icc, integral_div,
    intervalIntegral.integral_of_le hlu.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Laplace concentration for Gaussian sampling kernels: if `h` is continuous on `[lb, ub]`,
attains a unique global minimum at `x_m ∈ [lb, ub]` with `0 ≤ h x_m`, and `g i → +∞`, then
`kernelGaussianProbMeasure lb ub h g hlu hh_cont i` converges weakly to `diracProbMeasure x_m`. -/
theorem tendsto_kernelGaussianProbMeasure_dirac {lb ub x_m : ℝ} {h : ℝ → ℝ} {g : ℕ → ℝ}
    (hlu : lb < ub) (hh_cont : ContinuousOn h (Set.Icc lb ub)) (hxm : x_m ∈ Set.Icc lb ub)
    (hh_nonneg : 0 ≤ h x_m) (hh_uniq : ∀ x ∈ Set.Icc lb ub, x ≠ x_m → h x_m < h x)
    (hg : Tendsto g atTop atTop) :
    Tendsto (kernelGaussianProbMeasure lb ub h g hlu hh_cont) atTop
      (𝓝 (diracProbMeasure x_m)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  rw [coe_diracProbMeasure, integral_dirac]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp φ.continuous.continuousAt (ε / 2)
    (half_pos hε)
  let I := Set.Icc lb ub
  let B := I ∩ Metric.ball x_m δ
  let K := I \ Metric.ball x_m δ
  have hB_meas : MeasurableSet B := measurableSet_Icc.inter Metric.isOpen_ball.measurableSet
  have hK_comp : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hBK_disj : Disjoint B K :=
    Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right
  have hdiff_bound : ∀ i,
      |∫ x, φ x ∂(kernelGaussianProbMeasure lb ub h g hlu hh_cont i : Measure ℝ) - φ x_m| ≤
        (∫ x in B, gaussianKernel h g i x * |φ x - φ x_m|) /
            (∫ x in I, gaussianKernel h g i x) +
          (∫ x in K, gaussianKernel h g i x * |φ x - φ x_m|) /
            (∫ x in I, gaussianKernel h g i x) := by
    intro i
    let μ : Measure ℝ := kernelGaussianProbMeasure lb ub h g hlu hh_cont i
    have hsub : ∫ x, φ x ∂μ - φ x_m = ∫ x, (φ x - φ x_m) ∂μ := by
      rw [integral_sub (φ.integrable μ) (integrable_const _), integral_const, probReal_univ,
        one_smul]
    have habs : |∫ x, (φ x - φ x_m) ∂μ| ≤ ∫ x, |φ x - φ x_m| ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ φ x - φ x_m)
    have hcont_prod : ContinuousOn (fun x ↦ gaussianKernel h g i x * |φ x - φ x_m|) I :=
      (continuousOn_gaussianKernel g i hh_cont).mul
        ((φ.continuous.sub continuous_const).abs.continuousOn)
    have hintI : IntegrableOn (fun x ↦ gaussianKernel h g i x * |φ x - φ x_m|) I :=
      hcont_prod.integrableOn_Icc
    rw [hsub]
    refine habs.trans ?_
    rw [integral_abs_sub_kernelGaussianProbMeasure hlu hh_cont φ i, ← add_div]
    refine le_of_eq ?_
    congr 1
    rw [← Set.inter_union_sdiff (Set.Icc lb ub) (Metric.ball x_m δ),
      setIntegral_union hBK_disj hK_meas (hintI.mono_set Set.inter_subset_left)
      (hintI.mono_set Set.sdiff_subset)]
  have hB_le : ∀ i,
      (∫ x in B, gaussianKernel h g i x * |φ x - φ x_m|) /
          ∫ x in I, gaussianKernel h g i x ≤ ε / 2 := by
    intro i
    have hw_int : IntegrableOn (gaussianKernel h g i) I :=
      (continuousOn_gaussianKernel g i hh_cont).integrableOn_Icc
    have hw_pos : 0 < ∫ x in I, gaussianKernel h g i x := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu.le]
      exact integral_gaussianKernel_pos g i hlu hh_cont
    rw [div_le_iff₀ hw_pos]
    have hmono1 : ∫ x in B, gaussianKernel h g i x * |φ x - φ x_m| ≤
        ∫ x in B, (ε / 2) * gaussianKernel h g i x := by
      refine setIntegral_mono_on
        (((continuousOn_gaussianKernel g i hh_cont).mul
          ((φ.continuous.sub continuous_const).abs.continuousOn)).integrableOn_Icc.mono_set
          Set.inter_subset_left)
        ((hw_int.mono_set Set.inter_subset_left).const_mul _) hB_meas fun x hx ↦ ?_
      have hx_dist : |φ x - φ x_m| ≤ ε / 2 := (hδ (Metric.mem_ball.mp hx.2)).le
      have hw_nn : 0 ≤ gaussianKernel h g i x := (gaussianKernel_pos h g i x).le
      nlinarith
    have hmono2 : ∫ x in B, (ε / 2) * gaussianKernel h g i x ≤
        (ε / 2) * ∫ x in I, gaussianKernel h g i x := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hw_int (ae_of_all _ fun x ↦ (gaussianKernel_pos h g i x).le)
          (Eventually.of_forall Set.inter_subset_left)) (half_pos hε).le
    exact hmono1.trans hmono2
  by_cases hKne : K.Nonempty
  · let q : ℝ → ℝ := fun x ↦ (h x) ^ 2
    have hq_cont : ContinuousOn q I := hh_cont.pow 2
    obtain ⟨x₁, hx₁K, hx₁_min⟩ := hK_comp.exists_isMinOn hKne (hq_cont.mono Set.sdiff_subset)
    have hx₁_ne : x₁ ≠ x_m := by
      intro heq
      subst heq
      exact hx₁K.2 (Metric.mem_ball_self hδ_pos)
    have hlt_h : h x_m < h x₁ := hh_uniq x₁ hx₁K.1 hx₁_ne
    have hlt_q : q x_m < q x₁ := by
      dsimp [q]
      nlinarith
    let m₁ := q x₁
    let c := (q x_m + m₁) / 2
    let η := (m₁ - q x_m) / 2
    have hη_pos : 0 < η := by dsimp [η, m₁]; linarith
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousWithinAt_iff.mp (hq_cont x_m hxm)
      ((m₁ - q x_m) / 2) hη_pos
    let r := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    let a := max lb (x_m - r)
    let b := min ub (x_m + r)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨hlu, by linarith [hxm.2]⟩, ⟨by linarith [hxm.1], by linarith⟩⟩
    have hJ_sub : Set.Icc a b ⊆ I := fun x hx ↦
      ⟨(le_max_left lb (x_m - r)).trans hx.1, hx.2.trans (min_le_left ub (x_m + r))⟩
    have hq_le_c : ∀ x ∈ Set.Icc a b, q x ≤ c := by
      intro x hx
      have hxl : x_m - r ≤ x := (le_max_right lb (x_m - r)).trans hx.1
      have hxr : x ≤ x_m + r := hx.2.trans (min_le_right ub (x_m + r))
      have hdist : dist x x_m < r₀ := by
        rw [Real.dist_eq, abs_lt]
        dsimp [r] at hxl hxr
        constructor <;> linarith [hr₀_pos]
      have hq_dist := hr₀ (hJ_sub hx) hdist
      rw [Real.dist_eq, abs_lt] at hq_dist
      dsimp [c, m₁] at hq_dist ⊢
      linarith [hq_dist.2]
    let M : ℝ := ‖φ‖ + |φ x_m| + 1
    have hM_pos : 0 < M := by
      have h1 : 0 ≤ ‖φ‖ := norm_nonneg φ
      have h2 : 0 ≤ |φ x_m| := abs_nonneg _
      dsimp [M]; linarith
    have hφ_le_M : ∀ x, |φ x - φ x_m| ≤ M := by
      intro x
      have htri : |φ x - φ x_m| ≤ |φ x| + |φ x_m| := abs_sub _ _
      have hnorm : |φ x| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x
      dsimp [M]; linarith
    have hlim_zero : Tendsto
        (fun i ↦ (M * (ub - lb) / (b - a)) * Real.exp (-η * g i)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun i ↦ -η * g i) atTop atBot := by
        have hpos_lim : Tendsto (fun i ↦ η * g i) atTop atTop :=
          Tendsto.const_mul_atTop hη_pos hg
        exact (tendsto_neg_atTop_atBot.comp hpos_lim).congr fun i ↦ by simp [neg_mul]
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (M * (ub - lb) / (b - a))
    filter_upwards [hg.eventually_ge_atTop 0,
      hlim_zero.eventually (gt_mem_nhds (half_pos hε))] with i hgi hsmall
    have hw_int : IntegrableOn (gaussianKernel h g i) I :=
      (continuousOn_gaussianKernel g i hh_cont).integrableOn_Icc
    have hZ_lower : (b - a) * Real.exp (-c * g i) ≤ ∫ x in I, gaussianKernel h g i x := by
      have hJ_int : ∫ x in Set.Icc a b, Real.exp (-c * g i) ≤
          ∫ x in Set.Icc a b, gaussianKernel h g i x := by
        refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
          (hw_int.mono_set hJ_sub) measurableSet_Icc fun x hx ↦ ?_
        rw [gaussianKernel_def, Real.exp_le_exp]
        have hqx := hq_le_c x hx
        nlinarith
      have hconst : ∫ _ in Set.Icc a b, Real.exp (-c * g i) =
          (b - a) * Real.exp (-c * g i) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab.le]
      have hsubI : ∫ x in Set.Icc a b, gaussianKernel h g i x ≤
          ∫ x in I, gaussianKernel h g i x :=
        setIntegral_mono_set hw_int
          (ae_of_all _ fun x ↦ (gaussianKernel_pos h g i x).le)
          (Eventually.of_forall hJ_sub)
      linarith
    have hK_upper : ∫ x in K, gaussianKernel h g i x * |φ x - φ x_m| ≤
        (M * (ub - lb)) * Real.exp (-m₁ * g i) := by
      have hK_fin : volume K ≠ ⊤ :=
        ((measure_mono Set.sdiff_subset).trans_lt measure_Icc_lt_top).ne
      have hprod_int : IntegrableOn (fun x ↦ gaussianKernel h g i x * |φ x - φ x_m|) K :=
        (((continuousOn_gaussianKernel g i hh_cont).mul
          ((φ.continuous.sub continuous_const).abs.continuousOn)).integrableOn_Icc).mono_set
          Set.sdiff_subset
      have hmonoK : ∫ x in K, gaussianKernel h g i x * |φ x - φ x_m| ≤
          ∫ _ in K, Real.exp (-m₁ * g i) * M := by
        refine setIntegral_mono_on hprod_int (integrableOn_const hK_fin) hK_meas fun x hx ↦ ?_
        have hqx : m₁ ≤ q x := hx₁_min hx
        have hexp : gaussianKernel h g i x ≤ Real.exp (-m₁ * g i) := by
          rw [gaussianKernel_def, Real.exp_le_exp]
          nlinarith
        exact mul_le_mul hexp (hφ_le_M x) (abs_nonneg _) (Real.exp_pos _).le
      have hvolK : volume.real K ≤ ub - lb := by
        calc volume.real K ≤ volume.real I :=
              measureReal_mono Set.sdiff_subset measure_Icc_lt_top.ne
          _ = ub - lb := Real.volume_real_Icc_of_le hlu.le
      rw [setIntegral_const, smul_eq_mul] at hmonoK
      have hvol_mul : volume.real K * (Real.exp (-m₁ * g i) * M) ≤
          (ub - lb) * (Real.exp (-m₁ * g i) * M) :=
        mul_le_mul_of_nonneg_right hvolK (mul_nonneg (Real.exp_pos _).le hM_pos.le)
      linarith
    have hZ_pos : 0 < ∫ x in I, gaussianKernel h g i x :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (Real.exp_pos _)) hZ_lower
    have hnum_nn : 0 ≤ (M * (ub - lb)) * Real.exp (-m₁ * g i) :=
      mul_nonneg (mul_nonneg hM_pos.le (sub_nonneg.mpr hlu.le)) (Real.exp_pos _).le
    have hK_div : (∫ x in K, gaussianKernel h g i x * |φ x - φ x_m|) /
        ∫ x in I, gaussianKernel h g i x ≤
        (M * (ub - lb) / (b - a)) * Real.exp (-η * g i) := by
      calc (∫ x in K, gaussianKernel h g i x * |φ x - φ x_m|) /
            ∫ x in I, gaussianKernel h g i x
          ≤ ((M * (ub - lb)) * Real.exp (-m₁ * g i)) /
              ((b - a) * Real.exp (-c * g i)) := by
            have h1 := div_le_div_of_nonneg_right hK_upper hZ_pos.le
            have h2 := div_le_div_of_nonneg_left hnum_nn
              (mul_pos (sub_pos.mpr hab) (Real.exp_pos _)) hZ_lower
            exact h1.trans h2
        _ = (M * (ub - lb) / (b - a)) *
              (Real.exp (-m₁ * g i) / Real.exp (-c * g i)) :=
            mul_div_mul_comm (M * (ub - lb)) (Real.exp (-m₁ * g i)) (b - a)
              (Real.exp (-c * g i))
        _ = (M * (ub - lb) / (b - a)) * Real.exp (-η * g i) := by
            rw [← Real.exp_sub]
            congr 2
            dsimp [c, η]
            ring
    rw [Real.dist_eq]
    calc |∫ x, φ x ∂(kernelGaussianProbMeasure lb ub h g hlu hh_cont i : Measure ℝ) - φ x_m|
        ≤ (∫ x in B, gaussianKernel h g i x * |φ x - φ x_m|) /
            (∫ x in I, gaussianKernel h g i x) +
          (∫ x in K, gaussianKernel h g i x * |φ x - φ x_m|) /
            (∫ x in I, gaussianKernel h g i x) := hdiff_bound i
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hB_le i) (hK_div.trans_lt hsmall)
      _ = ε := add_halves ε
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    filter_upwards with i
    rw [Real.dist_eq]
    calc |∫ x, φ x ∂(kernelGaussianProbMeasure lb ub h g hlu hh_cont i : Measure ℝ) - φ x_m|
        ≤ (∫ x in B, gaussianKernel h g i x * |φ x - φ x_m|) /
            (∫ x in I, gaussianKernel h g i x) +
          (∫ x in K, gaussianKernel h g i x * |φ x - φ x_m|) /
            (∫ x in I, gaussianKernel h g i x) := hdiff_bound i
      _ = (∫ x in B, gaussianKernel h g i x * |φ x - φ x_m|) /
            (∫ x in I, gaussianKernel h g i x) := by simp [hKne]
      _ ≤ ε / 2 := hB_le i
      _ < ε := half_lt_self hε

/-- Probability measure on `[lb, ub]` built from the minimum-shifted Gaussian kernel
`shiftedGaussianKernel f fMin g i`. -/
noncomputable def shiftedGaussianProbMeasure (lb ub : ℝ) (f : ℝ → ℝ) (fMin : ℝ) (g : ℕ → ℝ)
    (hlu : lb < ub) (hf_cont : ContinuousOn f (Set.Icc lb ub)) (i : ℕ) : ProbabilityMeasure ℝ :=
  kernelGaussianProbMeasure lb ub (fun x ↦ f x - fMin) g hlu
    (hf_cont.sub continuousOn_const) i

/-- Explicit `kernelGaussianProbMeasure` formula for `shiftedGaussianProbMeasure`. -/
theorem shiftedGaussianProbMeasure_def (lb ub : ℝ) (f : ℝ → ℝ) (fMin : ℝ) (g : ℕ → ℝ)
    (hlu : lb < ub) (hf_cont : ContinuousOn f (Set.Icc lb ub)) (i : ℕ) :
    shiftedGaussianProbMeasure lb ub f fMin g hlu hf_cont i =
      kernelGaussianProbMeasure lb ub (fun x ↦ f x - fMin) g hlu
        (hf_cont.sub continuousOn_const) i := by
  rfl

/-- Shifting by `f x_m` guarantees Laplace concentration at any unique global minimizer
`x_m ∈ [lb, ub]` of a continuous objective `f`, regardless of the sign of `f x_m`. -/
theorem tendsto_shiftedGaussianProbMeasure_dirac {lb ub x_m : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ}
    (hlu : lb < ub) (hf_cont : ContinuousOn f (Set.Icc lb ub)) (hxm : x_m ∈ Set.Icc lb ub)
    (hf_uniq : ∀ x ∈ Set.Icc lb ub, x ≠ x_m → f x_m < f x)
    (hg : Tendsto g atTop atTop) :
    Tendsto (shiftedGaussianProbMeasure lb ub f (f x_m) g hlu hf_cont) atTop
      (𝓝 (diracProbMeasure x_m)) := by
  refine tendsto_kernelGaussianProbMeasure_dirac (h := fun x ↦ f x - f x_m) hlu
    (hf_cont.sub continuousOn_const) hxm (by simp) (fun x hx hne ↦ ?_) hg
  linarith [hf_uniq x hx hne]

/-- One-dimensional negative-minimum quadratic benchmark `x ↦ (x - 5)^2 - 5`. -/
def negShiftedQuad (x : ℝ) : ℝ :=
  (x - 5) ^ 2 - 5

/-- Explicit formula for `negShiftedQuad`. -/
theorem negShiftedQuad_def (x : ℝ) : negShiftedQuad x = (x - 5) ^ 2 - 5 := by
  rfl

/-- Continuity of `negShiftedQuad`. -/
theorem continuous_negShiftedQuad : Continuous negShiftedQuad := by
  unfold negShiftedQuad
  fun_prop

/-- On `[0, 5]`, the unique global minimizer of `negShiftedQuad` is `5` (minimum value `-5`). -/
theorem argMinSet_negShiftedQuad_Icc : argMinSet negShiftedQuad (Set.Icc 0 5) = {5} := by
  ext x
  rw [mem_argMinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle : negShiftedQuad x ≤ negShiftedQuad 5 := hmin 5 (by norm_num)
    rw [negShiftedQuad_def, negShiftedQuad_def] at hle
    have hsq : (x - 5) ^ 2 ≤ 0 := by linarith
    have heq0 : x - 5 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  · rintro rfl
    refine ⟨by norm_num, fun y _ ↦ ?_⟩
    rw [negShiftedQuad_def, negShiftedQuad_def]
    nlinarith [sq_nonneg (y - 5)]

/-- On `[0, 5]`, the unshifted Gaussian kernel probability law for `negShiftedQuad` with
`g i = (i : ℝ)` converges weakly to `diracProbMeasure (5 - √5)` (where `negShiftedQuad` vanishes),
rather than to the global minimizer `5`. -/
theorem tendsto_kernelGaussianProbMeasure_negShiftedQuad
    (hlu : (0 : ℝ) < 5 := by norm_num)
    (hh_cont : ContinuousOn negShiftedQuad (Set.Icc 0 5) :=
      continuous_negShiftedQuad.continuousOn) :
    Tendsto
      (kernelGaussianProbMeasure 0 5 negShiftedQuad (fun i : ℕ ↦ (i : ℝ)) hlu hh_cont)
      atTop (𝓝 (diracProbMeasure (5 - Real.sqrt 5))) := by
  have habs_cont : ContinuousOn (fun x ↦ |negShiftedQuad x|) (Set.Icc 0 5) :=
    continuous_abs.comp_continuousOn hh_cont
  have heq_meas : kernelGaussianProbMeasure 0 5 negShiftedQuad (fun i : ℕ ↦ (i : ℝ)) hlu hh_cont =
      kernelGaussianProbMeasure 0 5 (fun x ↦ |negShiftedQuad x|) (fun i : ℕ ↦ (i : ℝ))
        hlu habs_cont := by
    ext1 i
    apply ProbabilityMeasure.toMeasure_injective
    rw [kernelGaussianProbMeasure, kernelGaussianProbMeasure, coe_kernelProbMeasure,
      coe_kernelProbMeasure]
    have hkern : gaussianKernel negShiftedQuad (fun i : ℕ ↦ (i : ℝ)) i =
        gaussianKernel (fun x ↦ |negShiftedQuad x|) (fun i : ℕ ↦ (i : ℝ)) i := by
      ext x
      simp [gaussianKernel_def, sq_abs]
    rw [hkern]
  rw [heq_meas]
  have hsqrt_le : Real.sqrt 5 ≤ 5 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hx0_mem : 5 - Real.sqrt 5 ∈ Set.Icc (0 : ℝ) 5 :=
    ⟨by linarith, by linarith [Real.sqrt_nonneg 5]⟩
  have hx0_val : |negShiftedQuad (5 - Real.sqrt 5)| = 0 := by
    rw [abs_eq_zero, negShiftedQuad_def]
    have hsq : (5 - Real.sqrt 5 - 5) ^ 2 = 5 := by
      calc (5 - Real.sqrt 5 - 5) ^ 2 = (Real.sqrt 5) ^ 2 := by ring
        _ = 5 := Real.sq_sqrt (by norm_num)
    linarith
  refine tendsto_kernelGaussianProbMeasure_dirac hlu habs_cont hx0_mem (by rw [hx0_val])
    (fun x hx hne ↦ ?_) tendsto_natCast_atTop_atTop
  rw [hx0_val, abs_pos]
  intro hzero
  rw [negShiftedQuad_def] at hzero
  have h5x_nn : 0 ≤ 5 - x := sub_nonneg.mpr hx.2
  have hsq5 : 5 = (5 - x) ^ 2 := by linarith [show (5 - x) ^ 2 = (x - 5) ^ 2 by ring]
  have hsqrt_eq : Real.sqrt 5 = 5 - x :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) h5x_nn).mpr hsq5
  exact hne (by linarith)

/-- On `[0, 5]`, the unshifted Gaussian kernel probability law for `negShiftedQuad` with
`g i = (i : ℝ)` does not converge weakly to `diracProbMeasure 5`. -/
theorem not_tendsto_kernelGaussianProbMeasure_negShiftedQuad_dirac_five
    (hlu : (0 : ℝ) < 5 := by norm_num)
    (hh_cont : ContinuousOn negShiftedQuad (Set.Icc 0 5) :=
      continuous_negShiftedQuad.continuousOn) :
    ¬ Tendsto
      (kernelGaussianProbMeasure 0 5 negShiftedQuad (fun i : ℕ ↦ (i : ℝ)) hlu hh_cont)
      atTop (𝓝 (diracProbMeasure 5)) := by
  intro h5
  have heq := tendsto_nhds_unique
    (tendsto_kernelGaussianProbMeasure_negShiftedQuad hlu hh_cont) h5
  have hmeas : (diracProbMeasure (5 - Real.sqrt 5) : Measure ℝ) {(5 : ℝ)} =
      (diracProbMeasure 5 : Measure ℝ) {(5 : ℝ)} := by rw [heq]
  have hne : 5 - Real.sqrt 5 ≠ (5 : ℝ) := by
    have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  simp [Measure.dirac_apply' _ (measurableSet_singleton (5 : ℝ)), Set.mem_singleton_iff,
    hne] at hmeas

/-! ### Section 5: Benchmark Objectives and Heaviside CDF Limits -/

/-- Unimodal quadratic benchmark `x ↦ (x - 5)^2`. -/
def fig1Objective (x : ℝ) : ℝ :=
  (x - 5) ^ 2

/-- Explicit formula for `fig1Objective`. -/
theorem fig1Objective_def (x : ℝ) : fig1Objective x = (x - 5) ^ 2 := by
  rfl

/-- Continuity of `fig1Objective`. -/
theorem continuous_fig1Objective : Continuous fig1Objective := by
  unfold fig1Objective
  fun_prop

/-- The unique global minimizer of `fig1Objective` on `ℝ` is `5`. -/
theorem argMinSet_fig1Objective_univ : argMinSet fig1Objective Set.univ = {5} := by
  ext x
  rw [mem_argMinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle : (x - 5) ^ 2 ≤ (5 - 5) ^ 2 := hmin 5 (Set.mem_univ 5)
    have h0 : (x - 5) ^ 2 ≤ 0 := by linarith
    have heq : x - 5 = 0 := sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
    linarith
  · rintro rfl
    exact ⟨Set.mem_univ 5, fun y _ ↦ by simp [fig1Objective_def, sq_nonneg]⟩

/-- When `5 ∈ [lb, ub]` and `g i → +∞`, the Gaussian kernel probability law of `fig1Objective`
converges weakly to `diracProbMeasure 5`. -/
theorem tendsto_kernelGaussianProbMeasure_fig1Objective_dirac {lb ub : ℝ} {g : ℕ → ℝ}
    (hlu : lb < ub) (h5 : (5 : ℝ) ∈ Set.Icc lb ub) (hg : Tendsto g atTop atTop)
    (hh_cont : ContinuousOn fig1Objective (Set.Icc lb ub) :=
      continuous_fig1Objective.continuousOn) :
    Tendsto (kernelGaussianProbMeasure lb ub fig1Objective g hlu hh_cont) atTop
      (𝓝 (diracProbMeasure 5)) := by
  refine tendsto_kernelGaussianProbMeasure_dirac hlu hh_cont h5
    (by simp [fig1Objective_def]) (fun x _ hne ↦ ?_) hg
  rw [fig1Objective_def, fig1Objective_def]
  have hsub : x - 5 ≠ 0 := sub_ne_zero.mpr hne
  simpa using sq_pos_of_ne_zero hsub

/-- Below `x_m = 5`, the cumulative distribution function of the Gaussian kernel law for
`fig1Objective` converges pointwise to the Heaviside value `0`. -/
theorem tendsto_cdf_fig1Objective_of_lt_five {lb ub x : ℝ} {g : ℕ → ℝ} (hlu : lb < ub)
    (h5 : (5 : ℝ) ∈ Set.Icc lb ub) (hg : Tendsto g atTop atTop) (hx : x < 5)
    (hh_cont : ContinuousOn fig1Objective (Set.Icc lb ub) :=
      continuous_fig1Objective.continuousOn) :
    Tendsto
      (fun i ↦ cdf (kernelGaussianProbMeasure lb ub fig1Objective g hlu hh_cont i : Measure ℝ) x)
      atTop (𝓝 0) := by
  have hweak := tendsto_kernelGaussianProbMeasure_fig1Objective_dirac hlu h5 hg hh_cont
  have hcont : ContinuousAt (cdf (diracProbMeasure 5 : Measure ℝ)) x := by
    rw [Measure.continuousAt_cdf_iff, coe_diracProbMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    simp [hx.ne']
  have hcdf_lim := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak hcont
  have hval : cdf (diracProbMeasure 5 : Measure ℝ) x = 0 := by
    rw [coe_diracProbMeasure, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic]
    simp [not_le.mpr hx]
  rwa [hval] at hcdf_lim

/-- Above `x_m = 5`, the cumulative distribution function of the Gaussian kernel law for
`fig1Objective` converges pointwise to the Heaviside value `1`. -/
theorem tendsto_cdf_fig1Objective_of_five_lt {lb ub x : ℝ} {g : ℕ → ℝ} (hlu : lb < ub)
    (h5 : (5 : ℝ) ∈ Set.Icc lb ub) (hg : Tendsto g atTop atTop) (hx : 5 < x)
    (hh_cont : ContinuousOn fig1Objective (Set.Icc lb ub) :=
      continuous_fig1Objective.continuousOn) :
    Tendsto
      (fun i ↦ cdf (kernelGaussianProbMeasure lb ub fig1Objective g hlu hh_cont i : Measure ℝ) x)
      atTop (𝓝 1) := by
  have hweak := tendsto_kernelGaussianProbMeasure_fig1Objective_dirac hlu h5 hg hh_cont
  have hcont : ContinuousAt (cdf (diracProbMeasure 5 : Measure ℝ)) x := by
    rw [Measure.continuousAt_cdf_iff, coe_diracProbMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    simp [hx.ne]
  have hcdf_lim := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak hcont
  have hval : cdf (diracProbMeasure 5 : Measure ℝ) x = 1 := by
    rw [coe_diracProbMeasure, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic]
    simp [hx.le]
  rwa [hval] at hcdf_lim

/-- Multimodal oscillatory-quadratic benchmark `sin (x + 7/10) + (x + 7/10)^2 / 100`. -/
noncomputable def fig2Objective (x : ℝ) : ℝ :=
  Real.sin (x + 7 / 10) + (x + 7 / 10) ^ 2 / 100

/-- Explicit formula for `fig2Objective`. -/
theorem fig2Objective_def (x : ℝ) :
    fig2Objective x = Real.sin (x + 7 / 10) + (x + 7 / 10) ^ 2 / 100 := by
  rfl

private noncomputable def fig2Shifted (u : ℝ) : ℝ :=
  Real.sin u + u ^ 2 / 100

private theorem fig2Objective_eq_shifted (x : ℝ) :
    fig2Objective x = fig2Shifted (x + 7 / 10) :=
  rfl

private theorem hasDerivAt_fig2Shifted (u : ℝ) :
    HasDerivAt fig2Shifted (Real.cos u + u / 50) u := by
  have h1 : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id' u
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (1 * u + u * 1) u :=
    (hid.mul hid).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ sq x)
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 100) (u / 50) u := by
    convert hsq.div_const (100 : ℝ) using 1
    ring
  exact h1.add h2

private theorem deriv_fig2Shifted : deriv fig2Shifted = fun u ↦ Real.cos u + u / 50 := by
  ext u
  exact (hasDerivAt_fig2Shifted u).deriv

private theorem hasDerivAt_deriv_fig2Shifted (u : ℝ) :
    HasDerivAt (deriv fig2Shifted) (-Real.sin u + 1 / 50) u := by
  rw [deriv_fig2Shifted]
  have h1 : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u
  have h2 : HasDerivAt (fun x : ℝ ↦ x / 50) (1 / 50) u := by
    simpa using (hasDerivAt_id' u).div_const (50 : ℝ)
  exact h1.add h2

private theorem deriv2_fig2Shifted_pos_on_Icc {u : ℝ} (hu : u ∈ Set.Icc (-Real.pi) 0) :
    0 < (deriv^[2] fig2Shifted) u := by
  change 0 < deriv (deriv fig2Shifted) u
  rw [(hasDerivAt_deriv_fig2Shifted u).deriv]
  have hsin_nonpos : Real.sin u ≤ 0 := by
    have hneg : 0 ≤ -u ∧ -u ≤ Real.pi := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hpos := Real.sin_nonneg_of_nonneg_of_le_pi hneg.1 hneg.2
    rw [Real.sin_neg] at hpos
    linarith
  linarith

private theorem strictConvexOn_fig2Shifted_Icc :
    StrictConvexOn ℝ (Set.Icc (-Real.pi) 0) fig2Shifted := by
  refine strictConvexOn_of_deriv2_pos' (convex_Icc (-Real.pi) 0) ?_
    (fun u hu ↦ deriv2_fig2Shifted_pos_on_Icc hu)
  unfold fig2Shifted
  fun_prop

private theorem strictMonoOn_deriv_fig2Shifted_Icc :
    StrictMonoOn (deriv fig2Shifted) (Set.Icc (-Real.pi) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-Real.pi) 0) ?_ fun u hu ↦
    deriv2_fig2Shifted_pos_on_Icc (interior_subset hu)
  rw [deriv_fig2Shifted]
  fun_prop

private theorem fig2Shifted_neg_pi_div_two_lt_outside {u : ℝ}
    (hu : u ∉ Set.Icc (-Real.pi) 0) :
    fig2Shifted (-Real.pi / 2) < fig2Shifted u := by
  have hval : fig2Shifted (-Real.pi / 2) = -1 + Real.pi ^ 2 / 400 := by
    unfold fig2Shifted
    have hsin : Real.sin (-Real.pi / 2) = -1 := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    rw [hsin]
    ring
  have hlt_zero : fig2Shifted (-Real.pi / 2) < 0 := by
    rw [hval]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith
  by_cases hu_mid : u ∈ Set.Ioc 0 Real.pi
  · have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu_mid.1.le hu_mid.2
    have hpsi_nn : 0 ≤ fig2Shifted u := by
      unfold fig2Shifted
      positivity
    exact hlt_zero.trans_le hpsi_nn
  · have habs : Real.pi < |u| := by
      rw [lt_abs]
      rcases lt_or_ge u (-Real.pi) with h1 | h1
      · exact Or.inr (by linarith)
      · have hpos : 0 < u := lt_of_not_ge fun hle0 ↦ hu ⟨h1, hle0⟩
        have hgt : Real.pi < u := lt_of_not_ge fun hlepi ↦ hu_mid ⟨hpos, hlepi⟩
        exact Or.inl hgt
    have hsq : Real.pi ^ 2 < u ^ 2 := by
      have hsq_abs : Real.pi ^ 2 < |u| ^ 2 :=
        pow_lt_pow_left₀ habs Real.pi_pos.le (by norm_num : 2 ≠ 0)
      simpa [sq_abs] using hsq_abs
    have hsin_ge : -1 ≤ Real.sin u := Real.neg_one_le_sin u
    rw [hval]
    unfold fig2Shifted
    have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith

private theorem existsUnique_mem_argMinSet_fig2Shifted_univ :
    ∃! u_m : ℝ, u_m ∈ argMinSet fig2Shifted Set.univ := by
  have hne : (Set.Icc (-Real.pi) 0).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith [Real.pi_pos])
  have hcont : Continuous fig2Shifted := by unfold fig2Shifted; fun_prop
  obtain ⟨u_m, hum_mem, hum_min⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have hum_le_half : fig2Shifted u_m ≤ fig2Shifted (-Real.pi / 2) :=
    hum_min ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hum_univ : u_m ∈ argMinSet fig2Shifted Set.univ := by
    rw [mem_argMinSet_iff]
    refine ⟨Set.mem_univ u_m, fun y _ ↦ ?_⟩
    by_cases hy : y ∈ Set.Icc (-Real.pi) 0
    · exact hum_min hy
    · exact hum_le_half.trans (fig2Shifted_neg_pi_div_two_lt_outside hy).le
  refine ⟨u_m, hum_univ, fun y hy ↦ ?_⟩
  dsimp only at hy
  rw [mem_argMinSet_iff] at hy hum_univ
  have hy_mem : y ∈ Set.Icc (-Real.pi) 0 := by
    by_contra hnot
    have hlt := hum_le_half.trans_lt (fig2Shifted_neg_pi_div_two_lt_outside hnot)
    linarith [hy.2 u_m (Set.mem_univ u_m)]
  by_contra hne_u
  have heq_val : fig2Shifted y = fig2Shifted u_m :=
    le_antisymm (hy.2 u_m (Set.mem_univ u_m)) (hum_univ.2 y (Set.mem_univ y))
  have hmid : fig2Shifted ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • u_m) <
      (1 / 2 : ℝ) • fig2Shifted y + (1 / 2 : ℝ) • fig2Shifted u_m :=
    strictConvexOn_fig2Shifted_Icc.2 hy_mem hum_mem hne_u
      (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hge := hum_univ.2 (1 / 2 * y + 1 / 2 * u_m) (Set.mem_univ _)
  linarith

private theorem mem_Ioo_of_mem_argMinSet_fig2Shifted_univ {u_m : ℝ}
    (hum : u_m ∈ argMinSet fig2Shifted Set.univ) :
    u_m ∈ Set.Ioo (-1.54) (-1.5399) := by
  have hum_Icc : u_m ∈ Set.Icc (-Real.pi) 0 := by
    by_contra hnot
    have hhalf_mem : -Real.pi / 2 ∈ Set.univ := Set.mem_univ _
    have hle := (mem_argMinSet_iff.mp hum).2 (-Real.pi / 2) hhalf_mem
    exact (fig2Shifted_neg_pi_div_two_lt_outside hnot).not_ge hle
  have hloc : IsLocalMin fig2Shifted u_m := hum.2.isLocalMin Filter.univ_mem
  have hderiv_zero : deriv fig2Shifted u_m = 0 := hloc.deriv_eq_zero
  have h_left_Icc : (-1.54 : ℝ) ∈ Set.Icc (-Real.pi) 0 :=
    ⟨by linarith [Real.pi_gt_d4], by norm_num⟩
  have h_right_Icc : (-1.5399 : ℝ) ∈ Set.Icc (-Real.pi) 0 :=
    ⟨by linarith [Real.pi_gt_d4], by norm_num⟩
  have hderiv_left : deriv fig2Shifted (-1.54) < 0 := by
    rw [(hasDerivAt_fig2Shifted (-1.54)).deriv]
    have hcos : Real.cos (-1.54) = Real.sin (Real.pi / 2 - 1.54) := by
      rw [Real.cos_neg, ← Real.sin_pi_div_two_sub]
    rw [hcos]
    have ht_pos : 0 < Real.pi / 2 - 1.54 := by linarith [Real.pi_gt_d6]
    have ht_lt : Real.pi / 2 - 1.54 < 0.0307965 := by linarith [Real.pi_lt_d6]
    have hsin_lt : Real.sin (Real.pi / 2 - 1.54) < Real.pi / 2 - 1.54 := Real.sin_lt ht_pos
    linarith
  have hderiv_right : 0 < deriv fig2Shifted (-1.5399) := by
    rw [(hasDerivAt_fig2Shifted (-1.5399)).deriv]
    have hcos : Real.cos (-1.5399) = Real.sin (Real.pi / 2 - 1.5399) := by
      rw [Real.cos_neg, ← Real.sin_pi_div_two_sub]
    rw [hcos]
    let t := Real.pi / 2 - 1.5399
    have ht_gt : 0.030896 < t := by dsimp [t]; linarith [Real.pi_gt_d6]
    have ht_lt : t < 0.0309 := by dsimp [t]; linarith [Real.pi_lt_d4]
    have ht_pos : 0 < t := by linarith
    have hcube : t ^ 3 < 0.0309 ^ 3 := pow_lt_pow_left₀ ht_lt ht_pos.le (by norm_num : 3 ≠ 0)
    have hsin_gt : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht_pos
    change 0 < Real.sin t + (-1.5399) / 50
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with rfl | hlt
    · linarith
    · have hm := strictMonoOn_deriv_fig2Shifted_Icc hum_Icc h_left_Icc hlt
      linarith
  · by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with rfl | hlt
    · linarith
    · have hm := strictMonoOn_deriv_fig2Shifted_Icc h_right_Icc hum_Icc hlt
      linarith

/-- The multimodal benchmark `fig2Objective` possesses a unique global minimizer on `ℝ`. -/
theorem existsUnique_mem_argMinSet_fig2Objective_univ :
    ∃! x_m : ℝ, x_m ∈ argMinSet fig2Objective Set.univ := by
  obtain ⟨u_m, hum, hum_uniq⟩ := existsUnique_mem_argMinSet_fig2Shifted_univ
  refine ⟨u_m - 7 / 10, ?_, fun x hx ↦ ?_⟩
  · rw [mem_argMinSet_iff] at hum ⊢
    refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
    rw [fig2Objective_eq_shifted, fig2Objective_eq_shifted]
    have heq : u_m - 7 / 10 + 7 / 10 = u_m := by ring
    rw [heq]
    exact hum.2 (y + 7 / 10) (Set.mem_univ _)
  · dsimp only at hx
    have hx_shift : x + 7 / 10 ∈ argMinSet fig2Shifted Set.univ := by
      rw [mem_argMinSet_iff] at hx ⊢
      refine ⟨Set.mem_univ _, fun u _ ↦ ?_⟩
      have h := hx.2 (u - 7 / 10) (Set.mem_univ _)
      rw [fig2Objective_eq_shifted, fig2Objective_eq_shifted] at h
      have heq : u - 7 / 10 + 7 / 10 = u := by ring
      rwa [heq] at h
    have heq_u := hum_uniq (x + 7 / 10) hx_shift
    linarith

/-- Every global minimizer of `fig2Objective` on `ℝ` lies in the open interval `(-2.24, -2.2399)`
(confirming the two-decimal value `-2.24` within `10⁻⁴`). -/
theorem mem_Ioo_of_mem_argMinSet_fig2Objective_univ :
    ∀ x_m ∈ argMinSet fig2Objective Set.univ, x_m ∈ Set.Ioo (-2.24) (-2.2399) := by
  intro x_m hxm
  have hshift : x_m + 7 / 10 ∈ argMinSet fig2Shifted Set.univ := by
    rw [mem_argMinSet_iff] at hxm ⊢
    refine ⟨Set.mem_univ _, fun u _ ↦ ?_⟩
    have h := hxm.2 (u - 7 / 10) (Set.mem_univ _)
    rw [fig2Objective_eq_shifted, fig2Objective_eq_shifted] at h
    have heq : u - 7 / 10 + 7 / 10 = u := by ring
    rwa [heq] at h
  have hu := mem_Ioo_of_mem_argMinSet_fig2Shifted_univ hshift
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Every global minimizer of `fig2Objective` on `ℝ` lies within `10⁻⁴` of `-2.24`. -/
theorem abs_sub_lt_of_mem_argMinSet_fig2Objective_univ :
    ∀ x_m ∈ argMinSet fig2Objective Set.univ, |x_m - (-2.24)| < 1 / 10000 := by
  intro x_m hxm
  have h := mem_Ioo_of_mem_argMinSet_fig2Objective_univ x_m hxm
  rw [abs_lt]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ### Section 6: Elitist Coordinate-Wise Inverse Transform Sampling Trajectories -/

/-- Candidate point generated by replacing coordinate `j` of `xStar` with the generalized inverse
CDF `quantile` of `μ` at uniform level `r`. -/
noncomputable def itsoCandidate {n : ℕ} (μ : ProbabilityMeasure ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (j : Fin n) (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  updateCoord xStar j ((μ : Measure ℝ).quantile r)

/-- Explicit definition of `itsoCandidate`. -/
theorem itsoCandidate_def {n : ℕ} (μ : ProbabilityMeasure ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (j : Fin n) (r : ℝ) :
    itsoCandidate μ xStar j r = updateCoord xStar j ((μ : Measure ℝ).quantile r) := by
  rfl

/-- Inverse transform sampling law for `itsoCandidate`: pushing uniform measure on `(0, 1)`
forward along `r ↦ itsoCandidate μ xStar j r` yields the pushforward of `μ` along single-coordinate
insertion `v ↦ updateCoord xStar j v`. -/
theorem map_itsoCandidate_volume_Ioo {n : ℕ} (μ : ProbabilityMeasure ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (itsoCandidate μ xStar j) =
      (μ : Measure ℝ).map (updateCoord xStar j) := by
  have hcomp : itsoCandidate μ xStar j = updateCoord xStar j ∘ (μ : Measure ℝ).quantile := rfl
  rw [hcomp, ← Measure.map_map (continuous_updateCoord xStar j).measurable
    (Measure.measurable_quantile (μ : Measure ℝ)), Measure.map_quantile_volume_Ioo]

/-- One elitist step of coordinate-wise inverse transform sampling optimization, accepting the
quantile candidate at coordinate `j` and level `r` if and only if it does not increase `f`. -/
noncomputable def itsoStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (j : Fin n) (r : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if f (itsoCandidate (μ j) xStar j r) ≤ f xStar then itsoCandidate (μ j) xStar j r else xStar

/-- Explicit conditional definition of `itsoStep`. -/
theorem itsoStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (j : Fin n) (r : ℝ) :
    itsoStep f μ xStar j r =
      if f (itsoCandidate (μ j) xStar j r) ≤ f xStar then itsoCandidate (μ j) xStar j r
      else xStar := by
  rfl

/-- Recursive trajectory of elitist coordinate-wise inverse transform sampling iterates driven by a
sequence of marginal laws `μ`, coordinate selections `coords`, and quantile levels `levels`. -/
noncomputable def itsoTrajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (coords : ℕ → Fin n) (levels : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x0
  | k + 1 => itsoStep f (μ k) (itsoTrajectory f μ x0 coords levels k) (coords k) (levels k)

/-- Initial iterate of `itsoTrajectory` at step `0`. -/
@[simp]
theorem itsoTrajectory_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (coords : ℕ → Fin n) (levels : ℕ → ℝ) :
    itsoTrajectory f μ x0 coords levels 0 = x0 := by
  rfl

/-- One-step recursion equation for `itsoTrajectory` at step `k + 1`. -/
@[simp]
theorem itsoTrajectory_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (coords : ℕ → Fin n) (levels : ℕ → ℝ) (k : ℕ) :
    itsoTrajectory f μ x0 coords levels (k + 1) =
      itsoStep f (μ k) (itsoTrajectory f μ x0 coords levels k) (coords k) (levels k) := by
  rfl

/-- A single elitist `itsoStep` never increases the objective value `f`. -/
theorem f_itsoStep_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (j : Fin n) (r : ℝ) :
    f (itsoStep f μ xStar j r) ≤ f xStar := by
  rw [itsoStep_def]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Objective values along any `itsoTrajectory` form a monotonically nonincreasing sequence. -/
theorem f_itsoTrajectory_antitone {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (coords : ℕ → Fin n) (levels : ℕ → ℝ) :
    Antitone (fun k ↦ f (itsoTrajectory f μ x0 coords levels k)) := by
  exact antitone_nat_of_succ_le fun k ↦ f_itsoStep_le f (μ k) _ (coords k) (levels k)

/-- At step `k + 1`, the objective value at `itsoTrajectory` is bounded above by the objective
value at the proposed quantile candidate. -/
theorem f_itsoTrajectory_le_candidate {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℕ → Fin n → ProbabilityMeasure ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (coords : ℕ → Fin n) (levels : ℕ → ℝ) (k : ℕ) :
    f (itsoTrajectory f μ x0 coords levels (k + 1)) ≤
      f (itsoCandidate (μ k (coords k)) (itsoTrajectory f μ x0 coords levels k)
        (coords k) (levels k)) := by
  rw [itsoTrajectory_succ, itsoStep_def]
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge h

/-- Search-box invariance of `itsoTrajectory`: if `x0 ∈ searchBox lb ub`, every coordinate law
`μ k j` is supported on `[lb j, ub j]`, and every uniform level lies in `(0, 1)`, then every
iterate remains in `searchBox lb ub`. -/
theorem itsoTrajectory_mem_searchBox {n : ℕ} {lb ub : Fin n → ℝ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℕ → Fin n → ProbabilityMeasure ℝ)
    {x0 : EuclideanSpace ℝ (Fin n)} {coords : ℕ → Fin n} {levels : ℕ → ℝ}
    (hx0 : x0 ∈ searchBox lb ub)
    (hsupp : ∀ k j, (μ k j : Measure ℝ) (Set.Icc (lb j) (ub j))ᶜ = 0)
    (hlev : ∀ k, levels k ∈ Set.Ioo 0 1) (k : ℕ) :
    itsoTrajectory f μ x0 coords levels k ∈ searchBox lb ub := by
  induction k with
  | zero => exact hx0
  | succ k ih =>
    rw [itsoTrajectory_succ, itsoStep_def]
    split_ifs
    · refine updateCoord_mem_searchBox ih ?_
      have hae : ∀ᵐ x ∂(μ k (coords k) : Measure ℝ),
          x ∈ Set.Icc (lb (coords k)) (ub (coords k)) := by
        rw [ae_iff]
        exact hsupp k (coords k)
      exact Set.ordConnected_Icc.quantile_mem hae (hlev k).1 (hlev k).2
    · exact ih

end Papers.arxiv_2001_02500
