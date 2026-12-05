module

public import Papers.arxiv_2012_14568.Concordance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Counterexample to Conditional-Expectation Quasi-Convexity in the Source Proof

In the proof of Theorem 2.6 (`main.tex`, lines 366 and 416–418),
the authors claim that if $U$ is a symmetric, quasi-convex polynomial on $\mathbb{R}^n$ with
$U(0) = 0$ and $(y^*, Y_A)$ decomposes $S_U^\perp = \mathbb{R}^r \times \mathbb{R}^t$ along an
orthonormal basis $\{\alpha_1, \dots, \alpha_r\}$ of $S_U^\perp \cap (S_U^\perp \cap S_V)^\perp$
and $\{\alpha_{r+1}, \dots, \alpha_{r+t}\}$ of $S_U^\perp \cap S_V$, then the conditional
expectation
$U^*(y^*) := \mathbb{E}[U(\sum_{i=1}^r y_i \alpha_i + \sum_{j=r+1}^{r+t} Y_j \alpha_j)]$
is quasi-convex (so its sublevel sets $A_{k_1} = \{y^* : U^*(y^*) \le k_1\}$ are convex).

This module constructs an explicit polynomial counterexample on $\mathbb{R}^3$ ($r = 2$, $t = 1$)
satisfying every standing and local hypothesis of Theorem 2.6 ($U, V$ even, quasi-convex,
$U(0) = V(0) = 0$, $r = 2 > 0$), and proves that its conditional expectation $U^*$ fails
quasi-convexity and has a non-convex sublevel set.

## Main declarations

- `ErrataCounterexample.qPoly`, `ErrataCounterexample.gPoly`, `ErrataCounterexample.uErr`,
  `ErrataCounterexample.vErr`: the quadratic form
  $Q(y_1, y_2, z) = y_1^2 + (z - y_2)^2 + \frac{1}{4}(y_2^2 + z^2)$, the strictly increasing
  quintic $g(s) = 6s^5 - 315s^4 + 6370s^3 - 61740s^2 + 288150s$, and the polynomials
  $U = g \circ Q$ and $V(y_1, y_2, z) = y_1^2 + y_2^2$ on $\mathbb{R}^3$.
- `ErrataCounterexample.uErr_even`, `ErrataCounterexample.uErr_quasiconvex`,
  `ErrataCounterexample.uErr_zero`, `ErrataCounterexample.uErr_constancySubspace`,
  `ErrataCounterexample.uErr_vErr_concordantOrder`: verification that $(U, V)$ satisfies every
  standing and local assumption of Theorem 2.6 with $r = 2 > 0$ and $t = 1$.
- `ErrataCounterexample.uStarErr_not_quasiconvex` and
  `ErrataCounterexample.uStarErr_sublevel_not_convex`: exact proof that at
  $p = (5/2, -1/2)$, $q = (2, -1)$, $m = \frac{1}{2}(p + q) = (9/4, -3/4)$,
  $\max(U^*(p), U^*(q)) < U^*(m)$.

## Source correspondence

- `main.tex`:
  - Proof of Theorem 2.6 (lines 359–367 and 416–418): refuted by
    `ErrataCounterexample.uStarErr_not_quasiconvex` and
    `ErrataCounterexample.uStarErr_sublevel_not_convex`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Nat RealInnerProductSpace

namespace Papers.«arxiv_2012_14568»

open MvPolynomial

namespace ErrataCounterexample

/-- Positive-definite quadratic form
$Q(y_1, y_2, z) = y_1^2 + (z - y_2)^2 + \frac{1}{4}(y_2^2 + z^2)$ on `ℝ³`. -/
@[expose]
def qPoly : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 + (X 2 - X 1) ^ 2 + (1 / 4 : ℝ) • (X 1 ^ 2 + X 2 ^ 2)

/-- Strictly increasing degree-5 polynomial
$g(s) = 6 s^5 - 315 s^4 + 6370 s^3 - 61740 s^2 + 288150 s$ with
$g'(s) = 30(s - 7)^2(s - 14)^2 + 30 \ge 30$. -/
@[expose]
def gPoly : Polynomial ℝ :=
  _root_.Polynomial.C 6 * _root_.Polynomial.X ^ 5 -
    _root_.Polynomial.C 315 * _root_.Polynomial.X ^ 4 +
    _root_.Polynomial.C 6370 * _root_.Polynomial.X ^ 3 -
    _root_.Polynomial.C 61740 * _root_.Polynomial.X ^ 2 +
    _root_.Polynomial.C 288150 * _root_.Polynomial.X

/-- Degree-10 symmetric quasi-convex polynomial $U = g \circ Q$ on `ℝ³` with $U(0) = 0$ and
$S_U = \{0\}$. -/
@[expose]
def uErr : MvPolynomial (Fin 3) ℝ :=
  (6 : ℝ) • qPoly ^ 5 - (315 : ℝ) • qPoly ^ 4 + (6370 : ℝ) • qPoly ^ 3 -
    (61740 : ℝ) • qPoly ^ 2 + (288150 : ℝ) • qPoly

/-- Auxiliary symmetric quasi-convex polynomial $V(x_0, x_1, x_2) = x_0^2 + x_1^2$ on `ℝ³`
with $S_V = \mathrm{span}(e_2)$. -/
@[expose]
def vErr : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 + X 1 ^ 2

theorem evalEuclidean_qPoly (x : EuclideanSpace ℝ (Fin 3)) :
    evalEuclidean qPoly x = x 0 ^ 2 + (x 2 - x 1) ^ 2 + (1 / 4 : ℝ) * (x 1 ^ 2 + x 2 ^ 2) := by
  simp only [qPoly, evalEuclidean_add, evalEuclidean_sub, evalEuclidean_smul, evalEuclidean_pow,
    evalEuclidean_X, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]

@[simp]
theorem eval_gPoly (s : ℝ) :
    gPoly.eval s = 6 * s ^ 5 - 315 * s ^ 4 + 6370 * s ^ 3 - 61740 * s ^ 2 + 288150 * s := by
  simp [gPoly]

theorem evalEuclidean_uErr (x : EuclideanSpace ℝ (Fin 3)) :
    evalEuclidean uErr x = gPoly.eval (evalEuclidean qPoly x) := by
  simp only [uErr, evalEuclidean_sub, evalEuclidean_add, evalEuclidean_smul, evalEuclidean_pow,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, eval_gPoly]

theorem evalEuclidean_vErr (x : EuclideanSpace ℝ (Fin 3)) :
    evalEuclidean vErr x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [vErr]

/-- The quadratic form `qPoly` is even on `ℝ³`. -/
theorem qPoly_even : Function.Even (evalEuclidean qPoly) := by
  intro x
  simp only [evalEuclidean_qPoly, PiLp.neg_apply]
  ring

/-- The polynomial `uErr` is even on `ℝ³`. -/
theorem uErr_even : Function.Even (evalEuclidean uErr) := by
  intro x
  simp only [evalEuclidean_uErr, qPoly_even x]

/-- The auxiliary polynomial `vErr` is even on `ℝ³`. -/
theorem vErr_even : Function.Even (evalEuclidean vErr) := by
  intro x
  simp only [evalEuclidean_vErr, PiLp.neg_apply]
  ring

/-- `uErr` vanishes at the origin. -/
theorem uErr_zero : evalEuclidean uErr 0 = 0 := by
  rw [evalEuclidean_uErr, evalEuclidean_qPoly]
  simp [eval_gPoly]

/-- `vErr` vanishes at the origin. -/
theorem vErr_zero : evalEuclidean vErr 0 = 0 := by
  rw [evalEuclidean_vErr]
  simp

private lemma sq_convexOn_coord (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ (ℓ x) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  nlinarith [sq_nonneg (ℓ x - ℓ y), mul_nonneg ha hb]

/-- The quadratic form `qPoly` is convex on `ℝ³`. -/
theorem qPoly_convexOn : ConvexOn ℝ Set.univ (evalEuclidean qPoly) := by
  let l0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap
  let l1 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
  let l2 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap
  let l21 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := l2 - l1
  have hconv : ConvexOn ℝ Set.univ
      (fun x ↦ (l0 x) ^ 2 + (l21 x) ^ 2 + (1 / 4 : ℝ) • ((l1 x) ^ 2 + (l2 x) ^ 2)) :=
    ((sq_convexOn_coord l0).add (sq_convexOn_coord l21)).add
      (((sq_convexOn_coord l1).add (sq_convexOn_coord l2)).smul (by norm_num))
  convert hconv using 1
  funext x
  rw [evalEuclidean_qPoly]
  change x 0 ^ 2 + (x 2 - x 1) ^ 2 + (1 / 4 : ℝ) * (x 1 ^ 2 + x 2 ^ 2) =
    x 0 ^ 2 + (x 2 - x 1) ^ 2 + (1 / 4 : ℝ) • (x 1 ^ 2 + x 2 ^ 2)
  rw [smul_eq_mul]

/-- The quintic `gPoly` is strictly increasing on `ℝ`. -/
theorem gPoly_strictMono : StrictMono (fun s ↦ gPoly.eval s) := by
  refine strictMono_of_hasDerivAt_pos (fun s ↦ gPoly.hasDerivAt s) fun s ↦ ?_
  have hval : gPoly.derivative.eval s = 30 * (s - 7) ^ 2 * (s - 14) ^ 2 + 30 := by
    simp only [gPoly, _root_.Polynomial.derivative_add, _root_.Polynomial.derivative_sub,
      _root_.Polynomial.derivative_mul, _root_.Polynomial.derivative_C,
      _root_.Polynomial.derivative_X_pow, _root_.Polynomial.derivative_X, zero_mul, zero_add,
      _root_.Polynomial.eval_add, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
      _root_.Polynomial.eval_one]
    ring
  rw [hval]
  positivity

/-- Composition with the strictly increasing quintic `gPoly` preserves quasi-convexity of
`qPoly`, so `uErr` is quasi-convex on `ℝ³`. -/
theorem uErr_quasiconvex : QuasiconvexOn ℝ Set.univ (evalEuclidean uErr) := by
  rw [quasiconvexOn_univ_iff_Icc]
  intro α hα x y
  simp only [evalEuclidean_uErr]
  have hQ := qPoly_convexOn.2 (Set.mem_univ x) (Set.mem_univ y) hα.1 (sub_nonneg.mpr hα.2)
    (add_sub_cancel α 1)
  have hle : evalEuclidean qPoly (α • x + (1 - α) • y) ≤
      max (evalEuclidean qPoly x) (evalEuclidean qPoly y) := by
    refine hQ.trans ?_
    simp only [smul_eq_mul]
    rcases le_total (evalEuclidean qPoly x) (evalEuclidean qPoly y) with hxy | hyx
    · rw [max_eq_right hxy]
      nlinarith [hα.1, sub_nonneg.mpr hα.2]
    · rw [max_eq_left hyx]
      nlinarith [hα.1, sub_nonneg.mpr hα.2]
  have hmono := gPoly_strictMono.monotone hle
  rcases le_total (evalEuclidean qPoly x) (evalEuclidean qPoly y) with hxy | hyx
  · rw [max_eq_right hxy] at hmono
    exact hmono.trans (le_max_right _ _)
  · rw [max_eq_left hyx] at hmono
    exact hmono.trans (le_max_left _ _)

/-- The polynomial `vErr` is quasi-convex on `ℝ³`. -/
theorem vErr_quasiconvex : QuasiconvexOn ℝ Set.univ (evalEuclidean vErr) := by
  rw [quasiconvexOn_univ_iff_Icc]
  intro α hα x y
  let l0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap
  let l1 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
  have hV : ConvexOn ℝ Set.univ (fun z ↦ (l0 z) ^ 2 + (l1 z) ^ 2) :=
    (sq_convexOn_coord l0).add (sq_convexOn_coord l1)
  have hle := hV.2 (Set.mem_univ x) (Set.mem_univ y) hα.1 (sub_nonneg.mpr hα.2)
    (add_sub_cancel α 1)
  change (α • x + (1 - α) • y) 0 ^ 2 + (α • x + (1 - α) • y) 1 ^ 2 ≤
    α * (x 0 ^ 2 + x 1 ^ 2) + (1 - α) * (y 0 ^ 2 + y 1 ^ 2) at hle
  simp only [evalEuclidean_vErr]
  refine hle.trans ?_
  rcases le_total (x 0 ^ 2 + x 1 ^ 2) (y 0 ^ 2 + y 1 ^ 2) with hxy | hyx
  · rw [max_eq_right hxy]
    nlinarith [hα.1, sub_nonneg.mpr hα.2]
  · rw [max_eq_left hyx]
    nlinarith [hα.1, sub_nonneg.mpr hα.2]

/-- The constancy subspace of `uErr` is trivial (`⊥`). -/
theorem uErr_constancySubspace : constancySubspace uErr = ⊥ := by
  rw [eq_bot_iff]
  intro α hα
  rw [mem_constancySubspace_iff uErr_quasiconvex uErr_zero] at hα
  have h1 := hα 1
  rw [one_smul, evalEuclidean_uErr] at h1
  have hg0 : gPoly.eval 0 = 0 := by simp [eval_gPoly]
  have hQ0 : evalEuclidean qPoly α = 0 := gPoly_strictMono.injective (h1.trans hg0.symm)
  rw [evalEuclidean_qPoly] at hQ0
  have hsq0 : α 0 ^ 2 = 0 := by
    have hge : 0 ≤ (α 2 - α 1) ^ 2 + (1 / 4 : ℝ) * (α 1 ^ 2 + α 2 ^ 2) := by positivity
    linarith [sq_nonneg (α 0)]
  have hsq1 : α 1 ^ 2 = 0 := by
    have hge : 0 ≤ α 0 ^ 2 + (α 2 - α 1) ^ 2 + (1 / 4 : ℝ) * α 2 ^ 2 := by positivity
    linarith [sq_nonneg (α 1)]
  have hsq2 : α 2 ^ 2 = 0 := by
    have hge : 0 ≤ α 0 ^ 2 + (α 2 - α 1) ^ 2 + (1 / 4 : ℝ) * α 1 ^ 2 := by positivity
    linarith [sq_nonneg (α 2)]
  have hx0 : α 0 = 0 := sq_eq_zero_iff.mp hsq0
  have hx1 : α 1 = 0 := sq_eq_zero_iff.mp hsq1
  have hx2 : α 2 = 0 := sq_eq_zero_iff.mp hsq2
  ext i
  fin_cases i <;> assumption

/-- The constancy subspace of `vErr` is spanned by the third basis vector `e₂`. -/
theorem vErr_constancySubspace :
    constancySubspace vErr = Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) 1} := by
  ext α
  rw [mem_constancySubspace_iff vErr_quasiconvex vErr_zero, Submodule.mem_span_singleton]
  constructor
  · intro hα
    have h1 := hα 1
    rw [one_smul, evalEuclidean_vErr] at h1
    have hsq0 : α 0 ^ 2 = 0 := by linarith [sq_nonneg (α 0), sq_nonneg (α 1)]
    have hsq1 : α 1 ^ 2 = 0 := by linarith [sq_nonneg (α 0), sq_nonneg (α 1)]
    have hx0 : α 0 = 0 := sq_eq_zero_iff.mp hsq0
    have hx1 : α 1 = 0 := sq_eq_zero_iff.mp hsq1
    refine ⟨α 2, ?_⟩
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro ⟨c, rfl⟩ t
    rw [evalEuclidean_vErr]
    simp

/-- The polynomials `uErr` and `vErr` have strictly positive concordant order `2`. -/
theorem uErr_vErr_concordantOrder : concordantOrder uErr vErr = 2 := by
  rw [concordantOrder_def, uErr_constancySubspace, vErr_constancySubspace]
  have htop : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))ᗮ = ⊤ := by simp
  rw [htop, top_inf_eq]
  have hne : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    simp at this
  rw [finrank_top, finrank_euclideanSpace_fin, finrank_span_singleton hne]

/-- Conditional expectation $U^*(y_1, y_2) = \mathbb{E}[U(y_1 e_0 + y_2 e_1 + Z e_2)]$ where
$Z \sim N(0, 1)$, integrating out the `splitH₂` coordinate `e₂`. -/
@[expose]
def uStarErr (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ z : ℝ, evalEuclidean uErr (WithLp.toLp 2 ![y 0, y 1, z]) ∂gaussianReal 0 1

/-- Identification of `uStarErr y` with the integral over the 1-dimensional Gaussian factor on
`splitH₂ uErr vErr = span {e₂}`. -/
theorem uStarErr_eq_splitH₂_integral (y : EuclideanSpace ℝ (Fin 2)) :
    uStarErr y =
      ∫ w : ↥(splitH₂ uErr vErr),
        evalEuclidean uErr (y 0 • EuclideanSpace.single 0 1 +
          y 1 • EuclideanSpace.single 1 1 + (w : EuclideanSpace ℝ (Fin 3)))
        ∂stdGaussian ↥(splitH₂ uErr vErr) := by
  have hH₂ : splitH₂ uErr vErr = Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) 1} := by
    rw [splitH₂_def, uErr_constancySubspace, vErr_constancySubspace]
    simp
  have h1 : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ = 1 := by
    rw [PiLp.norm_single]
    simp
  let e : ℝ →ₗᵢ[ℝ] ↥(splitH₂ uErr vErr) :=
    { toFun := fun z ↦ ⟨z • EuclideanSpace.single (2 : Fin 3) 1, by
        rw [hH₂]
        exact Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_singleton _))⟩
      map_add' := fun a b ↦ by ext i; simp [add_smul]
      map_smul' := fun c a ↦ by ext i; simp [smul_smul]
      norm_map' := fun z ↦ by
        change ‖z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = ‖z‖
        rw [norm_smul, h1, mul_one] }
  have hdim : Module.finrank ℝ ℝ = Module.finrank ℝ ↥(splitH₂ uErr vErr) := by
    have hne : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ≠ 0 := by
      intro h
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
      simp at this
    rw [Module.finrank_self, hH₂, finrank_span_singleton hne]
  let equiv : ℝ ≃ₗᵢ[ℝ] ↥(splitH₂ uErr vErr) := e.toLinearIsometryEquiv hdim
  have hmap : (gaussianReal 0 1).map equiv = stdGaussian ↥(splitH₂ uErr vErr) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, charFun_stdGaussian, integral_map equiv.continuous.measurable.aemeasurable
      (by fun_prop)]
    have hchar : (∫ z : ℝ, Complex.exp (⟪equiv z, t⟫ * Complex.I) ∂gaussianReal 0 1) =
        charFun (gaussianReal 0 1) ⟪equiv 1, t⟫ := by
      rw [charFun_apply]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have hez : equiv z = z • equiv 1 := by
        rw [← map_smul equiv z 1, smul_eq_mul, mul_one]
      dsimp only
      rw [hez, real_inner_smul_left, RCLike.inner_apply, conj_trivial]
      ring_nf
    rw [hchar, charFun_gaussianReal]
    have hinner : ‖t‖ = |⟪equiv 1, t⟫| := by
      let u := equiv 1
      have hu : ‖u‖ = 1 := by
        simp [u, equiv, e]
      have ht_mem : (t : EuclideanSpace ℝ (Fin 3)) ∈
          Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) 1} := by
        rw [← hH₂]
        exact t.2
      rcases Submodule.mem_span_singleton.mp ht_mem with ⟨c, hc⟩
      have htu : t = c • u := by
        ext i
        have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) hc
        simpa [u, equiv, e] using hi.symm
      rw [htu, norm_smul, Real.norm_eq_abs, hu, mul_one, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    simp only [Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one, one_mul]
    congr 2
    rw [hinner]
    simp only [mul_zero, zero_mul, zero_sub, ← Complex.ofReal_pow, sq_abs]
    ring
  rw [← hmap, integral_map equiv.continuous.measurable.aemeasurable]
  · refine integral_congr_ae (.of_forall fun z ↦ congrArg (evalEuclidean uErr) ?_)
    ext i
    fin_cases i <;> simp [equiv, e, EuclideanSpace.single]
  · fun_prop

private lemma integral_pow_gaussianReal_std (k : ℕ) :
    ∫ z : ℝ, z ^ k ∂gaussianReal 0 1 =
      if Even k then ((k - 1 : ℕ)‼ : ℝ) else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte]
    have h2 : m + m = 2 * m := by ring
    rw [h2]
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
  · have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    simp only [hodd, ↓reduceIte]
    simpa [_root_.ProbabilityTheory.centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 m

private lemma integral_deg10_poly_gaussianReal (c : Fin 11 → ℝ) :
    (∫ z : ℝ, ∑ k : Fin 11, c k * z ^ (k : ℕ) ∂gaussianReal 0 1) =
      c 0 + c 2 + 3 * c 4 + 15 * c 6 + 105 * c 8 + 945 * c 10 := by
  rw [integral_finsetSum (Finset.univ : Finset (Fin 11))
    (fun k _ ↦ (TauCeti.integrable_pow_gaussianReal (μ := 0) (v := 1) (k : ℕ)).const_mul (c k))]
  simp_rw [integral_const_mul, integral_pow_gaussianReal_std]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.even_iff]
  norm_num [Nat.doubleFactorial]
  ring

/-- First counterexample point $p = (5/2, -1/2)$. -/
@[expose]
def pErr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 2, -1 / 2]

/-- Second counterexample point $q = (2, -1)$. -/
@[expose]
def qErr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]

/-- Midpoint $m = \frac{1}{2}(p + q) = (9/4, -3/4)$. -/
@[expose]
def mErr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 4, -3 / 4]

/-- `mErr` is the midpoint of `pErr` and `qErr`. -/
theorem mErr_eq_midpoint : mErr = (1 / 2 : ℝ) • pErr + (1 / 2 : ℝ) • qErr := by
  ext i
  fin_cases i <;> simp [pErr, qErr, mErr] <;> norm_num

/-- Exact rational value of `uStarErr` at `pErr`. -/
theorem uStarErr_pErr : uStarErr pErr = 276792218895 / 524288 := by
  let c : Fin 11 → ℝ :=
    ![273242599875 / 524288, 11391375 / 32768, -43802805 / 131072, -2532565 / 2048,
      20485815 / 16384, 2690469 / 1024, 1099475 / 4096, -106125 / 128,
      -350625 / 2048, 9375 / 128, 9375 / 512]
  have hfun : (fun z : ℝ ↦ evalEuclidean uErr (WithLp.toLp 2 ![pErr 0, pErr 1, z])) =
      fun z : ℝ ↦ ∑ k : Fin 11, c k * z ^ (k : ℕ) := by
    funext z
    simp only [evalEuclidean_uErr, evalEuclidean_qPoly, eval_gPoly, pErr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Fin.sum_univ_succ, Fin.sum_univ_zero, c]
    norm_num
    ring
  rw [uStarErr, hfun, integral_deg10_poly_gaussianReal c]
  norm_num [c]

/-- Exact rational value of `uStarErr` at `qErr`. -/
theorem uStarErr_qErr : uStarErr qErr = 8448819 / 16 := by
  let c : Fin 11 → ℝ :=
    ![264942153 / 512, 904215 / 64, -5357325 / 512, -205555 / 16,
      2835105 / 256, 227169 / 32, -654025 / 256, -27375 / 16,
      43125 / 512, 9375 / 64, 9375 / 512]
  have hfun : (fun z : ℝ ↦ evalEuclidean uErr (WithLp.toLp 2 ![qErr 0, qErr 1, z])) =
      fun z : ℝ ↦ ∑ k : Fin 11, c k * z ^ (k : ℕ) := by
    funext z
    simp only [evalEuclidean_uErr, evalEuclidean_qPoly, eval_gPoly, qErr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Fin.sum_univ_succ, Fin.sum_univ_zero, c]
    norm_num
    ring
  rw [uStarErr, hfun, integral_deg10_poly_gaussianReal c]
  norm_num [c]

/-- Exact rational value of `uStarErr` at the midpoint `mErr`. -/
theorem uStarErr_mErr : uStarErr mErr = 283619090552547 / 536870912 := by
  let c : Fin 11 → ℝ :=
    ![279176855909427 / 536870912, 78753775725 / 16777216, -86727433845 / 33554432,
      -1865245455 / 262144, 4246332615 / 1048576, 176362767 / 32768,
      -43120525 / 65536, -1380375 / 1024, -680625 / 8192, 28125 / 256, 9375 / 512]
  have hfun : (fun z : ℝ ↦ evalEuclidean uErr (WithLp.toLp 2 ![mErr 0, mErr 1, z])) =
      fun z : ℝ ↦ ∑ k : Fin 11, c k * z ^ (k : ℕ) := by
    funext z
    simp only [evalEuclidean_uErr, evalEuclidean_qPoly, eval_gPoly, mErr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Fin.sum_univ_succ, Fin.sum_univ_zero, c]
    norm_num
    ring
  rw [uStarErr, hfun, integral_deg10_poly_gaussianReal c]
  norm_num [c]

/-- The midpoint value `uStarErr mErr` strictly exceeds both endpoint values `uStarErr pErr`
and `uStarErr qErr`. -/
theorem max_uStarErr_lt_midpoint : max (uStarErr pErr) (uStarErr qErr) < uStarErr mErr := by
  rw [uStarErr_pErr, uStarErr_qErr, uStarErr_mErr]
  norm_num

/-- Conditional Gaussian expectation does not preserve quasi-convexity of symmetric quasi-convex
polynomials: `uStarErr` is not quasi-convex on `ℝ²`. -/
theorem uStarErr_not_quasiconvex : ¬ QuasiconvexOn ℝ Set.univ uStarErr := by
  intro hqc
  have hle := (quasiconvexOn_univ_iff_Icc.mp hqc) (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ pErr qErr
  have hmid : (1 / 2 : ℝ) • pErr + (1 - 1 / 2 : ℝ) • qErr = mErr := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mErr_eq_midpoint]
  rw [hmid] at hle
  exact not_le_of_gt max_uStarErr_lt_midpoint hle

/-- The sublevel set `{y | uStarErr y ≤ max (uStarErr pErr) (uStarErr qErr)}` of the
conditional expectation `uStarErr` is not convex. -/
theorem uStarErr_sublevel_not_convex :
    ¬ Convex ℝ
      {y : EuclideanSpace ℝ (Fin 2) | uStarErr y ≤ max (uStarErr pErr) (uStarErr qErr)} := by
  intro hconv
  have hp : pErr ∈ {y | uStarErr y ≤ max (uStarErr pErr) (uStarErr qErr)} :=
    le_max_left (uStarErr pErr) (uStarErr qErr)
  have hq : qErr ∈ {y | uStarErr y ≤ max (uStarErr pErr) (uStarErr qErr)} :=
    le_max_right (uStarErr pErr) (uStarErr qErr)
  have hm := hconv hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [← mErr_eq_midpoint] at hm
  exact not_le_of_gt max_uStarErr_lt_midpoint hm

end ErrataCounterexample

end Papers.«arxiv_2012_14568»
