module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Purkayastha, Sukannya Purkayastha,
   "A Variant of Gradient Descent Algorithm Based on Gradient Averaging", arXiv:2012.02387 (v1),
   https://arxiv.org/abs/2012.02387. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.Optimization.Nonconvex.SaddleEscape.GradientFlow
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2012_02387.QuadraticForm
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Differentiability

/-!
# Explicit Heun Equivalence, Strict-Saddle Dichotomy, Errata Counterexamples, and 2D Witnesses

This module completes the formalization of `arXiv:2012.02387v1` on top of
`Papers.arxiv_2012_02387.Convergence` and `Papers.arxiv_2012_02387.QuadraticForm`:

1. **Equivalence with Explicit Heun's Method (`sample.tex:61`, Eq. (1))**: `gradAvgStep J α θ`
   equals `ButcherTableau.heunStep (fun x ↦ -∇ J x) α θ`.
2. **Strict Saddles and Random-Initialization Dichotomy (`sample.tex:176-177`, `appendix.tex:45`)**:
   Hessian, strict-saddle (`Optimization.IsStrictSaddlePt`), and local-minimum characterizations of
   `quadraticFormObj Q`; spectral divergence to $-\infty$ along any initialization with nonzero
   negative-eigenvalue component; basis-free almost-everywhere divergence / global convergence
   dichotomies for both GD and `Grad-Avg` under any measure $\mu \ll \mathrm{volume}$, including a
   matrix specialization on $\mathbb{R}^n$.
3. **Formalized Counterexamples and Sharp Repairs for Source Discrepancies
   (`README.md#formalization-notes`)**: strict
   Lipschitz inequality vacuity (`sample.tex:76`), stationary `Grad-Avg` at a strict saddle
   (`sample.tex:66`), bounded-below $C^\infty$ non-optimal stationary point (`sample.tex:103`), and
   the sharp convexity repair `isMinOn_of_convexOn_of_gradient_eq_zero`.
4. **Intended-Domain 2D Non-Vacuity and Step-Size Sharpness Witnesses**: concrete $2 \times 2$
   positive-definite witness satisfying all convergence hypotheses simultaneously while differing
   strictly from GD, plus a large-step ascent witness.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_02387.gradAvgStep_eq_heunStep_neg_gradient`
* `Papers.arxiv_2012_02387.hessianOperator_quadraticFormObj`,
  `Papers.arxiv_2012_02387.isStrictSaddlePt_quadraticFormObj_iff`,
  `Papers.arxiv_2012_02387.isLocalMin_quadraticFormObj_iff_forall_inner_nonneg`,
  `Papers.arxiv_2012_02387.not_isLocalMin_iff_isStrictSaddlePt_quadraticFormObj`
* `Papers.arxiv_2012_02387.tendsto_quadraticFormObj_gdIter_atBot_of_inner_neg_ne_zero`,
  `Papers.arxiv_2012_02387.tendsto_quadraticFormObj_gradAvgIter_atBot_of_inner_neg_ne_zero`,
  `Papers.arxiv_2012_02387.ae_tendsto_quadraticFormObj_gdIter_atBot_of_isStrictSaddlePt`,
  `Papers.arxiv_2012_02387.ae_tendsto_quadraticFormObj_gradAvgIter_atBot_of_isStrictSaddlePt`,
  `Papers.arxiv_2012_02387.tendsto_gdIter_and_gradAvgIter_quadraticFormObj_of_forall_isLocalMin`,
  `Papers.arxiv_2012_02387.quadraticFormObj_gd_gradAvg_dichotomy`,
  `Papers.arxiv_2012_02387.quadraticFormObj_gd_gradAvg_dichotomy_of_lt_inv_norm`,
  `Papers.arxiv_2012_02387.quadraticFormObj_matrix_gd_gradAvg_dichotomy`
* `Papers.arxiv_2012_02387.not_exists_strict_lipschitz_gradient`,
  `Papers.arxiv_2012_02387.exists_strictSaddle_gradAvgIter_stationary`,
  `Papers.arxiv_2012_02387.exists_boundedBelow_stationary_not_localMin`,
  `Papers.arxiv_2012_02387.isMinOn_of_convexOn_of_gradient_eq_zero`
* `Papers.arxiv_2012_02387.benchmarkObj_nonvacuity_witness`,
  `Papers.arxiv_2012_02387.gradAvgStep_increase_of_large_step`
-/

public section

namespace Papers.arxiv_2012_02387

open ButcherTableau Filter InnerProductSpace MeasureTheory PaperLib Set
open scoped Gradient NNReal RealInnerProductSpace Topology

/-! ### Part 1: Equivalence with Explicit Heun's Method -/

/-- A single `Grad-Avg` step with step size $\alpha$ on an objective $J$ is identical to a single
step of explicit Heun's method (`ButcherTableau.heunStep`) applied to the negative-gradient vector
field $x \mapsto -\nabla J(x)$. -/
theorem gradAvgStep_eq_heunStep_neg_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (J : E → ℝ) (α : ℝ) (θ : E) :
    gradAvgStep J α θ = heunStep (fun x ↦ -∇ J x) α θ := by
  rw [gradAvgStep_def, gradAvgPredictor_def, heunStep_apply]
  have hpred : θ + α • (-∇ J θ) = θ - α • ∇ J θ := by
    rw [smul_neg, sub_eq_add_neg]
  rw [hpred, ← neg_add, smul_neg, ← sub_eq_add_neg, smul_smul]
  congr 2
  ring

/-! ### Part 2: Strict Saddles and Random-Initialization Dichotomy for Quadratic Forms -/

section HilbertQuadraticSaddle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a symmetric continuous linear operator $Q : E \to_L[\mathbb{R}] E$, the Hessian operator of
`quadraticFormObj Q` at every point $x \in E$ equals $Q$. -/
theorem hessianOperator_quadraticFormObj {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (x : E) :
    TauCeti.hessianOperator (quadraticFormObj Q) x = Q := by
  rw [← TauCeti.fderiv_gradient, fderiv_gradient_quadraticFormObj hQ]

/-- A point $x \in E$ is a strict saddle point of `quadraticFormObj Q` for symmetric $Q$ if and only
if $Q x = 0$ and there exists a direction $v \in E$ with $\langle v, Q v \rangle < 0$. -/
theorem isStrictSaddlePt_quadraticFormObj_iff {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (x : E) :
    Optimization.IsStrictSaddlePt (quadraticFormObj Q) x ↔
      Q x = 0 ∧ ∃ v : E, ⟪v, Q v⟫_ℝ < 0 := by
  rw [Optimization.isStrictSaddlePt_iff, gradient_quadraticFormObj hQ,
    hessianOperator_quadraticFormObj hQ]

omit [CompleteSpace E] in
/-- Shift identity for a symmetric quadratic form at a critical point $Q x = 0$:
$f(x + v) = f(v)$. -/
private theorem quadraticFormObj_add_of_apply_eq_zero {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) {x : E} (hx : Q x = 0) (v : E) :
    quadraticFormObj Q (x + v) = quadraticFormObj Q v := by
  rw [quadraticFormObj_def, quadraticFormObj_def, map_add, hx, zero_add, inner_add_left]
  have hxv : ⟪x, Q v⟫_ℝ = 0 := by
    rw [← hQ.apply_clm x v, hx, inner_zero_left]
  rw [hxv, zero_add]

omit [CompleteSpace E] in
/-- At a critical point $Q x = 0$ of a symmetric quadratic form `quadraticFormObj Q`, $x$ is a local
minimizer if and only if $Q$ is positive semidefinite ($\langle v, Q v \rangle \ge 0$ for all
$v \in E$). -/
theorem isLocalMin_quadraticFormObj_iff_forall_inner_nonneg {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) {x : E} (hx : Q x = 0) :
    IsLocalMin (quadraticFormObj Q) x ↔ ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ := by
  have hfx : quadraticFormObj Q x = 0 := by
    rw [quadraticFormObj_def, hx, inner_zero_right, mul_zero]
  constructor
  · intro hmin v
    have hcont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
    have htend : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using hcont.tendsto 0
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 ≤ quadraticFormObj Q (x + t • v) := by
      simpa [hfx] using htend.eventually hmin
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    have ht_pos : 0 < δ / 2 := half_pos hδ
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith
    have hle := hball hdist
    rw [quadraticFormObj_add_of_apply_eq_zero hQ hx, quadraticFormObj_smul,
      quadraticFormObj_def] at hle
    have hfac : 0 < (δ / 2) ^ 2 * (1 / 2 : ℝ) := by positivity
    nlinarith
  · intro hpsd
    refine Eventually.of_forall fun y ↦ ?_
    have hy : y = x + (y - x) := (add_sub_cancel x y).symm
    rw [hy, quadraticFormObj_add_of_apply_eq_zero hQ hx, hfx, quadraticFormObj_def]
    exact mul_nonneg (by norm_num) (hpsd (y - x))

/-- At a critical point $Q x = 0$ of a symmetric quadratic form, failing to be a local minimizer is
equivalent to being a strict saddle point. -/
theorem not_isLocalMin_iff_isStrictSaddlePt_quadraticFormObj {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) {x : E} (hx : Q x = 0) :
    ¬ IsLocalMin (quadraticFormObj Q) x ↔ Optimization.IsStrictSaddlePt (quadraticFormObj Q) x := by
  rw [isLocalMin_quadraticFormObj_iff_forall_inner_nonneg hQ hx,
    isStrictSaddlePt_quadraticFormObj_iff hQ x]
  push Not
  simp [hx]

omit [CompleteSpace E] in
/-- General spectral divergence lemma: if eigenbasis coordinates evolve geometrically with
multipliers `m i` satisfying $|m_i| \le 1$ on nonnegative eigenvalues and $1 < m_{i_0}^2$ at a
negative eigenvalue $\lambda_{i_0} < 0$ with $\langle b_{i_0}, x_0 \rangle \ne 0$, then the
quadratic form values tend to $-\infty$. -/
private theorem tendsto_quadraticFormObj_atBot_of_spectral_multiplier {ι : Type*} [Fintype ι]
    {Q : E →L[ℝ] E} (b : OrthonormalBasis ι ℝ E) {eig m : ι → ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) {x₀ : E} {iter : ℕ → E}
    (hcoord : ∀ (i : ι) (t : ℕ), ⟪b i, iter t⟫_ℝ = (m i) ^ t * ⟪b i, x₀⟫_ℝ)
    (hm_nonneg : ∀ i, 0 ≤ eig i → |m i| ≤ 1)
    {i₀ : ι} (hi₀_neg : eig i₀ < 0) (hi₀_ne : ⟪b i₀, x₀⟫_ℝ ≠ 0) (hm_gt : 1 < (m i₀) ^ 2) :
    Tendsto (fun t ↦ quadraticFormObj Q (iter t)) atTop atBot := by
  classical
  set C : ℝ := (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.erase i₀, |eig i| * ⟪b i, x₀⟫_ℝ ^ 2
  set a : ℝ := (1 / 2 : ℝ) * (eig i₀ * ⟪b i₀, x₀⟫_ℝ ^ 2)
  have ha_neg : a < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hi₀_neg (sq_pos_of_ne_zero hi₀_ne))
  have hupper : ∀ t : ℕ, quadraticFormObj Q (iter t) ≤ C + a * ((m i₀) ^ 2) ^ t := by
    intro t
    rw [quadraticFormObj_eigenbasis_eq_sum b heig (iter t),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), mul_add]
    have hlead :
        (1 / 2 : ℝ) * (eig i₀ * ⟪b i₀, iter t⟫_ℝ ^ 2) = a * ((m i₀) ^ 2) ^ t := by
      rw [hcoord i₀ t, mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
      dsimp only [a]
      ring
    have hrest :
        (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.erase i₀, eig i * ⟪b i, iter t⟫_ℝ ^ 2 ≤ C := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
      rw [hcoord i t, mul_pow]
      by_cases hge : 0 ≤ eig i
      · have hm_sq : (m i ^ t) ^ 2 ≤ 1 := by
          have hpow : |m i| ^ t ≤ 1 := pow_le_one₀ (abs_nonneg _) (hm_nonneg i hge)
          rw [show (m i ^ t) ^ 2 = (|m i| ^ t) ^ 2 by rw [← abs_pow, sq_abs]]
          nlinarith [pow_nonneg (abs_nonneg (m i)) t]
        have hstep : eig i * ((m i ^ t) ^ 2 * ⟪b i, x₀⟫_ℝ ^ 2) ≤ eig i * ⟪b i, x₀⟫_ℝ ^ 2 := by
          have hinner := mul_le_mul_of_nonneg_right hm_sq (sq_nonneg ⟪b i, x₀⟫_ℝ)
          rw [one_mul] at hinner
          exact mul_le_mul_of_nonneg_left hinner hge
        rwa [abs_of_nonneg hge]
      · push Not at hge
        have hnonpos : eig i * ((m i ^ t) ^ 2 * ⟪b i, x₀⟫_ℝ ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hge.le (by positivity)
        have hnonneg : 0 ≤ |eig i| * ⟪b i, x₀⟫_ℝ ^ 2 := by positivity
        linarith
    linarith
  have hpow : Tendsto (fun t : ℕ ↦ ((m i₀) ^ 2) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hm_gt
  have hterm : Tendsto (fun t : ℕ ↦ a * ((m i₀) ^ 2) ^ t) atTop atBot := by
    simpa only [mul_comm] using hpow.atTop_mul_const_of_neg ha_neg
  exact tendsto_atBot_mono hupper (tendsto_atBot_add_const_left atTop C hterm)

/-- Spectral divergence of classical gradient descent on a symmetric quadratic form: if $Q$ is
diagonalized by an orthonormal eigenbasis $\{b_i\}$ with $|\lambda_i| \le L$ ($L > 0$),
$0 < \alpha < \frac{2}{L}$, and $x_0$ has a nonzero component along some negative-eigenvalue
eigenvector $b_{i_0}$, then $f(x_t) \to -\infty$ as $t \to \infty$. -/
theorem tendsto_quadraticFormObj_gdIter_atBot_of_inner_neg_ne_zero {ι : Type*} [Fintype ι]
    {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E)
    {eig : ι → ℝ} {L α : ℝ} (heig : ∀ i, Q (b i) = eig i • b i)
    (hL : 0 < L) (hle : ∀ i, |eig i| ≤ L) (hα₀ : 0 < α) (hαL : α < 2 / L) {x₀ : E}
    (hneg : ∃ i₀, eig i₀ < 0 ∧ ⟪b i₀, x₀⟫_ℝ ≠ 0) :
    Tendsto (fun t ↦ quadraticFormObj Q (gdIter (quadraticFormObj Q) α x₀ t)) atTop atBot := by
  obtain ⟨i₀, hi₀_neg, hi₀_ne⟩ := hneg
  refine tendsto_quadraticFormObj_atBot_of_spectral_multiplier b heig
    (fun i t ↦ inner_eigenvec_gdIter_quadraticFormObj hQ (heig i) α x₀ t) ?_ hi₀_neg hi₀_ne ?_
  · intro i hge
    have hprod_nonneg : 0 ≤ α * eig i := mul_nonneg hα₀.le hge
    have hprod_lt : α * eig i < 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hle i)) hα₀.le)
        ((lt_div_iff₀ hL).mp hαL)
    rw [abs_le]
    constructor <;> linarith
  · have hgt : 1 < 1 - α * eig i₀ := by nlinarith
    nlinarith

/-- Spectral divergence of `Grad-Avg` on a symmetric quadratic form: under the exact same step-size
and initialization hypotheses as classical gradient descent ($0 < \alpha < \frac{2}{L}$ and
$\langle b_{i_0}, x_0 \rangle \ne 0$ for some $\lambda_{i_0} < 0$), the `Grad-Avg` objective values
diverge to $-\infty$ as $t \to \infty$. -/
theorem tendsto_quadraticFormObj_gradAvgIter_atBot_of_inner_neg_ne_zero {ι : Type*} [Fintype ι]
    {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E)
    {eig : ι → ℝ} {L α : ℝ} (heig : ∀ i, Q (b i) = eig i • b i)
    (hL : 0 < L) (hle : ∀ i, |eig i| ≤ L) (hα₀ : 0 < α) (hαL : α < 2 / L) {x₀ : E}
    (hneg : ∃ i₀, eig i₀ < 0 ∧ ⟪b i₀, x₀⟫_ℝ ≠ 0) :
    Tendsto (fun t ↦ quadraticFormObj Q (gradAvgIter (quadraticFormObj Q) α x₀ t))
      atTop atBot := by
  obtain ⟨i₀, hi₀_neg, hi₀_ne⟩ := hneg
  refine tendsto_quadraticFormObj_atBot_of_spectral_multiplier b heig
    (fun i t ↦ inner_eigenvec_gradAvgIter_quadraticFormObj hQ (heig i) α x₀ t) ?_ hi₀_neg hi₀_ne ?_
  · intro i hge
    have hu_nonneg : 0 ≤ α * eig i := mul_nonneg hα₀.le hge
    have hu_lt : α * eig i < 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hle i)) hα₀.le)
        ((lt_div_iff₀ hL).mp hαL)
    have hlow : 0 ≤ 1 - α * eig i + (α * eig i) ^ 2 / 2 := by
      linarith [sq_nonneg (α * eig i - 1)]
    have hhigh : 1 - α * eig i + (α * eig i) ^ 2 / 2 ≤ 1 := by
      have hprod : 0 ≤ (α * eig i) * (2 - α * eig i) := mul_nonneg hu_nonneg (by linarith)
      nlinarith
    rw [abs_of_nonneg hlow]
    exact hhigh
  · have hu_neg : α * eig i₀ < 0 := mul_neg_of_pos_of_neg hα₀ hi₀_neg
    have hgt : 1 < 1 - α * eig i₀ + (α * eig i₀) ^ 2 / 2 := by nlinarith [sq_nonneg (α * eig i₀)]
    nlinarith

end HilbertQuadraticSaddle

section FiniteDimDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a symmetric operator $Q$ on a finite-dimensional real inner product space, strict negative
curvature implies the existence of a strictly negative eigenvalue in `hQ.eigenvectorBasis rfl`. -/
private theorem exists_eigenvalue_neg_of_exists_inner_neg {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (hneg : ∃ v : E, ⟪v, Q v⟫_ℝ < 0) :
    ∃ i₀ : Fin (Module.finrank ℝ E), hQ.eigenvalues rfl i₀ < 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨v, hv⟩ := hneg
  have heig : ∀ i, Q (hQ.eigenvectorBasis rfl i) =
      hQ.eigenvalues rfl i • hQ.eigenvectorBasis rfl i :=
    fun i ↦ hQ.apply_eigenvectorBasis rfl i
  have hsum := quadraticFormObj_eigenbasis_eq_sum (hQ.eigenvectorBasis rfl) heig v
  have hnonneg : 0 ≤ quadraticFormObj Q v := by
    rw [hsum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hall i) (sq_nonneg _))
  rw [quadraticFormObj_def] at hnonneg
  linarith

/-- For any nonzero vector $v$ in a finite-dimensional real inner product space $E$ and any measure
$\mu \ll \mathrm{volume}$, almost every $x_0 \in E$ satisfies $\langle v, x_0 \rangle \ne 0$. -/
private theorem ae_inner_ne_zero_of_absolutelyContinuous [MeasurableSpace E] [BorelSpace E]
    {v : E} (hv : v ≠ 0) {μ : Measure E} (hμ : μ ≪ volume) :
    ∀ᵐ x₀ ∂μ, ⟪v, x₀⟫_ℝ ≠ 0 := by
  let H : Submodule ℝ E := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hv_mem : v ∈ H := by rw [htop]; trivial
    exact hv (inner_self_eq_zero.mp hv_mem)
  have hμH : μ (H : Set E) = 0 := hμ (Measure.addHaar_submodule volume H hH_ne)
  rw [ae_iff]
  have hset : {x₀ : E | ¬ ⟪v, x₀⟫_ℝ ≠ 0} = (H : Set E) := by
    ext x₀
    simp [H]
  rwa [hset]

/-- Basis-free random-initialization divergence of classical gradient descent at a strict saddle:
for symmetric $Q$ with $0$ a strict saddle of `quadraticFormObj Q`, $0 < \alpha < \frac{2}{\|Q\|}$,
and $\mu \ll \mathrm{volume}$, gradient descent diverges to $-\infty$ for $\mu$-a.e. $x_0$. -/
theorem ae_tendsto_quadraticFormObj_gdIter_atBot_of_isStrictSaddlePt
    [MeasurableSpace E] [BorelSpace E] {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (hs : Optimization.IsStrictSaddlePt (quadraticFormObj Q) 0) {α : ℝ}
    (hα₀ : 0 < α) (hαL : α < 2 / ‖Q‖) {μ : Measure E} (hμ : μ ≪ volume) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun t ↦ quadraticFormObj Q (gdIter (quadraticFormObj Q) α x₀ t))
      atTop atBot := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_neg_of_exists_inner_neg hQ
    ((isStrictSaddlePt_quadraticFormObj_iff hQ 0).mp hs).2
  let b := hQ.eigenvectorBasis rfl
  let eig := hQ.eigenvalues rfl
  have heig : ∀ i, Q (b i) = eig i • b i := fun i ↦ hQ.apply_eigenvectorBasis rfl i
  have hle : ∀ i, |eig i| ≤ ‖Q‖ := fun i ↦
    abs_eigenvalue_le_opNorm (heig i) (b.orthonormal.ne_zero i)
  have hL : 0 < ‖Q‖ := lt_of_lt_of_le (abs_pos.mpr hi₀.ne) (hle i₀)
  filter_upwards [ae_inner_ne_zero_of_absolutelyContinuous (b.orthonormal.ne_zero i₀) hμ]
    with x₀ hx₀
  exact tendsto_quadraticFormObj_gdIter_atBot_of_inner_neg_ne_zero hQ b heig hL hle hα₀ hαL
    ⟨i₀, hi₀, hx₀⟩

/-- Basis-free random-initialization divergence of `Grad-Avg` at a strict saddle: for symmetric $Q$
with $0$ a strict saddle of `quadraticFormObj Q`, $0 < \alpha < \frac{2}{\|Q\|}$, and
$\mu \ll \mathrm{volume}$, `Grad-Avg` diverges to $-\infty$ for $\mu$-a.e. $x_0$. -/
theorem ae_tendsto_quadraticFormObj_gradAvgIter_atBot_of_isStrictSaddlePt
    [MeasurableSpace E] [BorelSpace E] {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (hs : Optimization.IsStrictSaddlePt (quadraticFormObj Q) 0) {α : ℝ}
    (hα₀ : 0 < α) (hαL : α < 2 / ‖Q‖) {μ : Measure E} (hμ : μ ≪ volume) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun t ↦ quadraticFormObj Q (gradAvgIter (quadraticFormObj Q) α x₀ t))
      atTop atBot := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_neg_of_exists_inner_neg hQ
    ((isStrictSaddlePt_quadraticFormObj_iff hQ 0).mp hs).2
  let b := hQ.eigenvectorBasis rfl
  let eig := hQ.eigenvalues rfl
  have heig : ∀ i, Q (b i) = eig i • b i := fun i ↦ hQ.apply_eigenvectorBasis rfl i
  have hle : ∀ i, |eig i| ≤ ‖Q‖ := fun i ↦
    abs_eigenvalue_le_opNorm (heig i) (b.orthonormal.ne_zero i)
  have hL : 0 < ‖Q‖ := lt_of_lt_of_le (abs_pos.mpr hi₀.ne) (hle i₀)
  filter_upwards [ae_inner_ne_zero_of_absolutelyContinuous (b.orthonormal.ne_zero i₀) hμ]
    with x₀ hx₀
  exact tendsto_quadraticFormObj_gradAvgIter_atBot_of_inner_neg_ne_zero hQ b heig hL hle hα₀ hαL
    ⟨i₀, hi₀, hx₀⟩

/-- Basis-free global convergence of both classical gradient descent and `Grad-Avg` when every
critical point of `quadraticFormObj Q` is a local minimizer (equivalently, $Q$ is positive
semidefinite): for any symmetric $Q \ne 0$, $0 < \alpha < \frac{2}{\|Q\|}$, and any $x_0 \in E$,
both iterate sequences converge to a common global minimizer $x^\star \in E$. -/
theorem tendsto_gdIter_and_gradAvgIter_quadraticFormObj_of_forall_isLocalMin
    {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (hQ_ne : Q ≠ 0)
    (hmin : ∀ x, Q x = 0 → IsLocalMin (quadraticFormObj Q) x) {α : ℝ}
    (hα₀ : 0 < α) (hαL : α < 2 / ‖Q‖) (x₀ : E) :
    ∃ xStar : E, IsMinOn (quadraticFormObj Q) Set.univ xStar ∧
      Tendsto (gdIter (quadraticFormObj Q) α x₀) atTop (𝓝 xStar) ∧
      Tendsto (gradAvgIter (quadraticFormObj Q) α x₀) atTop (𝓝 xStar) := by
  classical
  have hpsd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ :=
    (isLocalMin_quadraticFormObj_iff_forall_inner_nonneg hQ (map_zero Q)).mp (hmin 0 (map_zero Q))
  let b := hQ.eigenvectorBasis rfl
  let eig := hQ.eigenvalues rfl
  have heig : ∀ i, Q (b i) = eig i • b i := fun i ↦ hQ.apply_eigenvectorBasis rfl i
  have hnonneg : ∀ i, 0 ≤ eig i := by
    intro i
    have h1 := hpsd (b i)
    rw [heig i, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one] at h1
    exact h1
  have hle : ∀ i, eig i ≤ ‖Q‖ := fun i ↦
    (le_abs_self (eig i)).trans (abs_eigenvalue_le_opNorm (heig i) (b.orthonormal.ne_zero i))
  have hL : 0 < ‖Q‖ := norm_pos_iff.mpr hQ_ne
  refine ⟨∑ i ∈ Finset.univ.filter (fun i ↦ eig i = 0), ⟪b i, x₀⟫_ℝ • b i, ?_, ?_, ?_⟩
  · intro y _
    exact quadraticFormObj_ker_proj_le b heig hnonneg x₀ y
  · exact tendsto_gdIter_quadraticFormObj_ker hQ b heig hnonneg hle hL hα₀ hαL x₀
  · exact tendsto_gradAvgIter_quadraticFormObj_ker hQ b heig hnonneg hle hL hα₀ hαL x₀

/-- Random-initialization dichotomy for classical gradient descent and `Grad-Avg` on any nonzero
symmetric quadratic form `quadraticFormObj Q` with step size $0 < \alpha < \frac{2}{\|Q\|}$:
either every initialization converges under both methods to a common global minimizer, or $0$ is a
strict saddle point and for $\mu$-almost every initialization ($\mu \ll \mathrm{volume}$) both
methods escape to $-\infty$ in objective value. -/
theorem quadraticFormObj_gd_gradAvg_dichotomy [MeasurableSpace E] [BorelSpace E]
    {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (hQ_ne : Q ≠ 0) {α : ℝ}
    (hα₀ : 0 < α) (hαL : α < 2 / ‖Q‖) {μ : Measure E} (hμ : μ ≪ volume) :
    (∀ x₀ : E, ∃ xStar : E, IsMinOn (quadraticFormObj Q) Set.univ xStar ∧
        Tendsto (gdIter (quadraticFormObj Q) α x₀) atTop (𝓝 xStar) ∧
        Tendsto (gradAvgIter (quadraticFormObj Q) α x₀) atTop (𝓝 xStar)) ∨
      (Optimization.IsStrictSaddlePt (quadraticFormObj Q) 0 ∧
        ∀ᵐ x₀ ∂μ,
          Tendsto (fun t ↦ quadraticFormObj Q (gdIter (quadraticFormObj Q) α x₀ t)) atTop atBot ∧
          Tendsto (fun t ↦ quadraticFormObj Q (gradAvgIter (quadraticFormObj Q) α x₀ t))
            atTop atBot) := by
  by_cases hpsd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ
  · left
    intro x₀
    refine tendsto_gdIter_and_gradAvgIter_quadraticFormObj_of_forall_isLocalMin hQ hQ_ne ?_
      hα₀ hαL x₀
    intro x hx
    exact (isLocalMin_quadraticFormObj_iff_forall_inner_nonneg hQ hx).mpr hpsd
  · right
    push Not at hpsd
    have hs : Optimization.IsStrictSaddlePt (quadraticFormObj Q) 0 :=
      (isStrictSaddlePt_quadraticFormObj_iff hQ 0).mpr ⟨map_zero Q, hpsd⟩
    exact ⟨hs,
      (ae_tendsto_quadraticFormObj_gdIter_atBot_of_isStrictSaddlePt hQ hs hα₀ hαL hμ).and
        (ae_tendsto_quadraticFormObj_gradAvgIter_atBot_of_isStrictSaddlePt hQ hs hα₀ hαL hμ)⟩

/-- Corollary of `quadraticFormObj_gd_gradAvg_dichotomy` under the stricter step-size bound
$0 < \alpha < \frac{1}{\|Q\|}$. -/
theorem quadraticFormObj_gd_gradAvg_dichotomy_of_lt_inv_norm [MeasurableSpace E] [BorelSpace E]
    {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (hQ_ne : Q ≠ 0) {α : ℝ}
    (hα₀ : 0 < α) (hαL : α < 1 / ‖Q‖) {μ : Measure E} (hμ : μ ≪ volume) :
    (∀ x₀ : E, ∃ xStar : E, IsMinOn (quadraticFormObj Q) Set.univ xStar ∧
        Tendsto (gdIter (quadraticFormObj Q) α x₀) atTop (𝓝 xStar) ∧
        Tendsto (gradAvgIter (quadraticFormObj Q) α x₀) atTop (𝓝 xStar)) ∨
      (Optimization.IsStrictSaddlePt (quadraticFormObj Q) 0 ∧
        ∀ᵐ x₀ ∂μ,
          Tendsto (fun t ↦ quadraticFormObj Q (gdIter (quadraticFormObj Q) α x₀ t)) atTop atBot ∧
          Tendsto (fun t ↦ quadraticFormObj Q (gradAvgIter (quadraticFormObj Q) α x₀ t))
            atTop atBot) := by
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ_ne
  have hlt : α < 2 / ‖Q‖ := lt_trans hαL (div_lt_div_of_pos_right (by norm_num) hQ_pos)
  exact quadraticFormObj_gd_gradAvg_dichotomy hQ hQ_ne hα₀ hlt hμ

end FiniteDimDichotomy

/-- Specialization of the random-initialization dichotomy to symmetric $n \times n$ real matrices
$M = M^T$ acting on $\mathbb{R}^n = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$. -/
theorem quadraticFormObj_matrix_gd_gradAvg_dichotomy {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0) {α : ℝ}
    (hα₀ : 0 < α) (hαL : α < 2 / ‖M.toEuclideanLin.toContinuousLinearMap‖)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ≪ volume) :
    let Q := M.toEuclideanLin.toContinuousLinearMap
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
        ∃ xStar : EuclideanSpace ℝ (Fin n), IsMinOn (quadraticFormObj Q) Set.univ xStar ∧
          Tendsto (gdIter (quadraticFormObj Q) α x₀) atTop (𝓝 xStar) ∧
          Tendsto (gradAvgIter (quadraticFormObj Q) α x₀) atTop (𝓝 xStar)) ∨
      (Optimization.IsStrictSaddlePt (quadraticFormObj Q) 0 ∧
        ∀ᵐ x₀ ∂μ,
          Tendsto (fun t ↦ quadraticFormObj Q (gdIter (quadraticFormObj Q) α x₀ t)) atTop atBot ∧
          Tendsto (fun t ↦ quadraticFormObj Q (gradAvgIter (quadraticFormObj Q) α x₀ t))
            atTop atBot) :=
  quadraticFormObj_gd_gradAvg_dichotomy (isSymmetric_toEuclideanLin_of_isSymm hM) hM_ne hα₀ hαL hμ

/-! ### Part 3: Formalized Counterexamples and Sharp Repairs for Source Discrepancies -/

/-- Helper diagonal continuous linear operator `(x₀, x₁) ↦ (a * x₀, b * x₁)` on $\mathbb{R}^2$. -/
private noncomputable def diagOp2D (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.diagonal ![a, b]).toEuclideanLin.toContinuousLinearMap

private theorem isSymmetric_diagOp2D (a b : ℝ) :
    (diagOp2D a b :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
  isSymmetric_toEuclideanLin_of_isSymm (Matrix.isSymm_diagonal ![a, b])

private theorem diagOp2D_single (a b : ℝ) (i : Fin 2) :
    diagOp2D a b (EuclideanSpace.single i (1 : ℝ)) =
      ![a, b] i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [diagOp2D, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

private theorem norm_euclideanSpace_single_one (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simpa only [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i

private theorem opNorm_diagOp2D (a b : ℝ) :
    ‖diagOp2D a b‖ = max |a| |b| := by
  have heig : ∀ i : Fin 2,
      diagOp2D a b (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        ![a, b] i • EuclideanSpace.basisFun (Fin 2) ℝ i := fun i ↦ by
    simpa only [EuclideanSpace.basisFun_apply] using diagOp2D_single a b i
  rw [opNorm_eq_sup'_abs_eigenvalues (EuclideanSpace.basisFun (Fin 2) ℝ) heig]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i <;> simp
  · exact Finset.le_sup' (f := fun i : Fin 2 ↦ |![a, b] i|) (Finset.mem_univ 0)
  · exact Finset.le_sup' (f := fun i : Fin 2 ↦ |![a, b] i|) (Finset.mem_univ 1)

/-- Diagonal saddle operator `(x₀, x₁) ↦ (x₀, -x₁)` on $\mathbb{R}^2$ with eigenvalues $+1, -1$
and operator norm $1$. -/
private noncomputable def saddleOp2D :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  diagOp2D 1 (-1)

/-- No function $J : E \to \mathbb{R}$ on a nonempty Hilbert space can satisfy the strict Lipschitz
inequality $\|\nabla J(x) - \nabla J(y)\| < L \|x - y\|$ for all $x, y \in E$. -/
theorem not_exists_strict_lipschitz_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nonempty E] :
    ¬ ∃ (J : E → ℝ) (L : ℝ), 0 < L ∧ ∀ x y : E, ‖∇ J x - ∇ J y‖ < L * ‖x - y‖ := by
  rintro ⟨J, L, _, h⟩
  obtain ⟨x⟩ := ‹Nonempty E›
  simpa using h x x

/-- There exists a $C^\infty$ objective $J$ on $\mathbb{R}^2$ with $1$-Lipschitz gradient for which
$0$ is a strict saddle point (and not a local minimum) with $\nabla J(0) = 0$, yet
`gradAvgIter J α 0 k = 0` for every step size $\alpha$ and every step $k$. -/
theorem exists_strictSaddle_gradAvgIter_stationary :
    ∃ J : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ J ∧ LipschitzWith 1 (∇ J) ∧ Optimization.IsStrictSaddlePt J 0 ∧
      ¬ IsLocalMin J 0 ∧ ∇ J 0 = 0 ∧ ∀ (α : ℝ) (k : ℕ), gradAvgIter J α 0 k = 0 := by
  have hsymm : (saddleOp2D :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    isSymmetric_diagOp2D 1 (-1)
  have hnn : ‖saddleOp2D‖₊ = 1 := by
    ext
    change ‖diagOp2D 1 (-1)‖ = 1
    rw [opNorm_diagOp2D]
    norm_num
  have hs : Optimization.IsStrictSaddlePt (quadraticFormObj saddleOp2D) 0 := by
    rw [isStrictSaddlePt_quadraticFormObj_iff hsymm 0]
    refine ⟨map_zero saddleOp2D, EuclideanSpace.single (1 : Fin 2) 1, ?_⟩
    have h1 : saddleOp2D (EuclideanSpace.single (1 : Fin 2) 1) =
        (-1 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
      change diagOp2D 1 (-1) _ = _
      simpa using diagOp2D_single 1 (-1) 1
    rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_euclideanSpace_single_one]
    norm_num
  refine ⟨quadraticFormObj saddleOp2D, contDiff_quadraticFormObj saddleOp2D, ?_, hs, ?_, ?_, ?_⟩
  · simpa [hnn] using lipschitzWith_gradient_quadraticFormObj hsymm
  · exact (not_isLocalMin_iff_isStrictSaddlePt_quadraticFormObj hsymm (map_zero saddleOp2D)).mpr hs
  · rw [gradient_quadraticFormObj hsymm, map_zero]
  · intro α k
    have hgrad0 : ∇ (quadraticFormObj saddleOp2D) (gradAvgIter (quadraticFormObj saddleOp2D) α 0 0)
        = 0 := by
      rw [gradAvgIter_zero, gradient_quadraticFormObj hsymm, map_zero]
    simpa [gradAvgIter_zero] using gradAvgIter_eq_of_gradient_eq_zero hgrad0 (Nat.zero_le k)

/-- There exists a bounded-below $C^\infty$ objective $J$ on $\mathbb{R}^2$ with $1$-Lipschitz
gradient satisfying $\nabla J(0) = 0$ and `gradAvgIter J α 0 k = 0` for all $\alpha, k$, yet $0$ is
not a local minimum of $J$ (witnessed by $J(x) = \cos(x_0)$). -/
theorem exists_boundedBelow_stationary_not_localMin :
    ∃ J : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ⊤ J ∧ LipschitzWith 1 (∇ J) ∧ BddBelow (Set.range J) ∧
      ∇ J 0 = 0 ∧ ¬ IsLocalMin J 0 ∧ ∀ (α : ℝ) (k : ℕ), gradAvgIter J α 0 k = 0 := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (proj0 x)
  have hgrad : ∀ x, ∇ J x = -Real.sin (proj0 x) • EuclideanSpace.single (0 : Fin 2) 1 := by
    intro x
    have hfderiv : HasFDerivAt J ((-Real.sin (proj0 x)) • proj0) x :=
      (Real.hasDerivAt_cos (proj0 x)).comp_hasFDerivAt x proj0.hasFDerivAt
    have hgrad_at :
        HasGradientAt J (-Real.sin (proj0 x) • EuclideanSpace.single (0 : Fin 2) 1) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfderiv.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, toDual_apply_apply, real_inner_smul_left,
        EuclideanSpace.inner_single_left, one_mul, conj_trivial, proj0, PiLp.proj_apply]
    exact hgrad_at.gradient
  have hgrad0 : ∇ J 0 = 0 := by
    rw [hgrad 0]
    simp [proj0]
  refine ⟨J, Real.contDiff_cos.comp proj0.contDiff, ?_, ?_, hgrad0, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hgrad x, hgrad y, ← sub_smul, norm_smul, Real.norm_eq_abs,
      norm_euclideanSpace_single_one, mul_one, NNReal.coe_one, one_mul]
    have hsin : |-(Real.sin (proj0 x)) - -(Real.sin (proj0 y))| ≤ |proj0 x - proj0 y| := by
      have h1 : |-(Real.sin (proj0 x)) - -(Real.sin (proj0 y))| =
          |Real.sin (proj0 x) - Real.sin (proj0 y)| := by
        rw [← abs_neg]
        congr 1
        ring
      rw [h1]
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (proj0 x) (proj0 y)
    have hcoord : |proj0 x - proj0 y| ≤ ‖x - y‖ := by
      simpa [proj0, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
    exact hsin.trans hcoord
  · refine ⟨-1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Real.neg_one_le_cos (proj0 x)
  · intro hmin
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
    obtain ⟨δ, hδ, hball⟩ := hmin
    let t : ℝ := min (Real.pi / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos Real.pi_pos) (half_pos hδ)
    have ht_lt_pi : t < Real.pi :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self Real.pi_pos)
    let y : EuclideanSpace ℝ (Fin 2) := t • EuclideanSpace.single (0 : Fin 2) 1
    have hdist : dist y 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        norm_euclideanSpace_single_one, mul_one]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hle : J 0 ≤ J y := hball hdist
    have hJ0 : J 0 = 1 := by simp [J, proj0]
    have hJy : J y = Real.cos t := by simp [J, y, proj0, EuclideanSpace.single]
    rw [hJ0, hJy] at hle
    have hcos_lt : Real.cos t < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨ht_pos.le, ht_lt_pi.le⟩ ht_pos
    rw [Real.cos_zero] at hcos_lt
    linarith
  · intro α k
    have h0 : ∇ J (gradAvgIter J α 0 0) = 0 := by simpa [gradAvgIter_zero] using hgrad0
    simpa [gradAvgIter_zero] using gradAvgIter_eq_of_gradient_eq_zero h0 (Nat.zero_le k)

/-- For any convex differentiable objective $J : E \to \mathbb{R}$ on a real Hilbert space $E$,
every stationary point $\nabla J(\theta) = 0$ is a global minimizer of $J$. -/
theorem isMinOn_of_convexOn_of_gradient_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {J : E → ℝ} {θ : E}
    (hconv : ConvexOn ℝ Set.univ J) (hdiff : Differentiable ℝ J) (hgrad : ∇ J θ = 0) :
    IsMinOn J Set.univ θ := by
  intro y _
  have hsub := hconv.inner_gradient_sub_le (hdiff θ) y
  rw [hgrad, inner_zero_left] at hsub
  exact sub_nonneg.mp hsub

/-! ### Part 4: Intended-Domain 2D Non-Vacuity and Step-Size Sharpness Witnesses -/

/-- Benchmark positive-definite diagonal operator `(x₀, x₁) ↦ (2 * x₀, 6 * x₁)` on $\mathbb{R}^2$
with eigenvalues $2$ and $6$ and operator norm $6$. -/
private noncomputable def benchmarkQ :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  diagOp2D 2 6

private theorem isSymmetric_benchmarkQ :
    (benchmarkQ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
  isSymmetric_diagOp2D 2 6

private theorem benchmarkQ_single (i : Fin 2) :
    benchmarkQ (EuclideanSpace.single i (1 : ℝ)) =
      ![(2 : ℝ), 6] i • EuclideanSpace.single i (1 : ℝ) :=
  diagOp2D_single 2 6 i

private theorem nnnorm_benchmarkQ : ‖benchmarkQ‖₊ = 6 := by
  ext
  change ‖diagOp2D 2 6‖ = 6
  rw [opNorm_diagOp2D]
  norm_num

/-- Simultaneous non-vacuity witness on $\mathbb{R}^2$: for `f = quadraticFormObj benchmarkQ`
with Lipschitz constant $L = 6$, step size $\alpha = \frac{1}{18} = \frac{1}{3 \cdot 6}$, and
initial point $x_0 = (1, 1)$, all convergence hypotheses hold simultaneously, the trajectory
strictly decreases at the first step, converges to the unique minimizer $0$ with vanishing
gradients, and differs strictly from classical gradient descent. -/
theorem benchmarkObj_nonvacuity_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      let L : ℝ≥0 := 6
      let α : ℝ := 1 / 18
      ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f) ∧ 0 < (L : ℝ) ∧ 0 < α ∧
      α ≤ 1 / (3 * (L : ℝ)) ∧ BddBelow (Set.range f) ∧
      Antitone (fun k ↦ f (gradAvgIter f α x₀ k)) ∧
      f (gradAvgStep f α x₀) < f x₀ ∧
      Tendsto (gradAvgIter f α x₀) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∇ f (gradAvgIter f α x₀ k)) atTop (𝓝 0) ∧
      gradAvgStep f α x₀ ≠ gdStep f α x₀ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1
  have hLip : LipschitzWith (6 : ℝ≥0) (∇ (quadraticFormObj benchmarkQ)) := by
    simpa [nnnorm_benchmarkQ] using lipschitzWith_gradient_quadraticFormObj isSymmetric_benchmarkQ
  have hcd1 : ContDiff ℝ 1 (quadraticFormObj benchmarkQ) := contDiff_one_quadraticFormObj benchmarkQ
  have hL_pos : (0 : ℝ) < (6 : ℝ≥0) := by norm_num
  have hα_pos : (0 : ℝ) < 1 / 18 := by norm_num
  have hα_le : (1 / 18 : ℝ) ≤ 1 / (3 * ((6 : ℝ≥0) : ℝ)) := by norm_num
  have heig : ∀ i : Fin 2,
      benchmarkQ (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        ![(2 : ℝ), 6] i • EuclideanSpace.basisFun (Fin 2) ℝ i := fun i ↦ by
    simpa only [EuclideanSpace.basisFun_apply] using benchmarkQ_single i
  have hBdd : BddBelow (Set.range (quadraticFormObj benchmarkQ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [quadraticFormObj_eigenbasis_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ) heig x]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (by fin_cases i <;> norm_num) (sq_nonneg _)
  have hBdd_iter : BddBelow
      (Set.range (fun k ↦ quadraticFormObj benchmarkQ
        (gradAvgIter (quadraticFormObj benchmarkQ) (1 / 18) x₀ k))) := by
    obtain ⟨m, hm⟩ := hBdd
    exact ⟨m, fun _ ⟨k, hk⟩ ↦ hk ▸ hm ⟨_, rfl⟩⟩
  have hQx₀ : benchmarkQ x₀ =
      (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (6 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    simp only [x₀, map_add]
    rw [benchmarkQ_single 0, benchmarkQ_single 1]
    simp
  have hgrad_ne : ∇ (quadraticFormObj benchmarkQ) x₀ ≠ 0 := by
    intro h0
    rw [gradient_quadraticFormObj isSymmetric_benchmarkQ, hQx₀] at h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [EuclideanSpace.single] at hcoord
  refine ⟨quadraticFormObj benchmarkQ, x₀, hcd1, hLip, hL_pos, hα_pos, hα_le, hBdd,
    antitone_gradAvgIter hcd1 hLip hL_pos hα_pos.le hα_le x₀, ?_, ?_,
    tendsto_gradient_gradAvgIter_zero hcd1 hLip hL_pos hα_pos hα_le hBdd_iter, ?_⟩
  · have hdesc := apply_gradAvgStep_sub_le hcd1 hLip hα_pos.le
      (by norm_num : ((6 : ℝ≥0) : ℝ) * (1 / 18 : ℝ) ≤ 1 / 3) x₀
    have hpos : 0 < (2 / 3 : ℝ) * (1 / 18 : ℝ) * ‖∇ (quadraticFormObj benchmarkQ) x₀‖ ^ 2 := by
      have : 0 < ‖∇ (quadraticFormObj benchmarkQ) x₀‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
      positivity
    linarith
  · exact tendsto_gradAvgIter_quadraticFormObj_zero isSymmetric_benchmarkQ
      (EuclideanSpace.basisFun (Fin 2) ℝ) heig
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (by norm_num : (0 : ℝ) < 6) hα_pos (by norm_num : (1 / 18 : ℝ) < 2 / 6) x₀
  · intro heq
    have hsub := gradAvgStep_sub_gdStep_quadraticFormObj isSymmetric_benchmarkQ (1 / 18) x₀
    rw [heq, sub_self] at hsub
    have hQQx₀ : benchmarkQ (benchmarkQ x₀) =
        (4 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
        (36 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
      rw [hQx₀, map_add, map_smul, map_smul, benchmarkQ_single 0, benchmarkQ_single 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_smul]
      norm_num
    rw [hQQx₀] at hsub
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hsub
    simp [EuclideanSpace.single] at hcoord

/-- Step-size sharpness witness: for `f = quadraticFormObj benchmarkQ` ($L = 6$) and the overly
large step size $\alpha = 1 > \frac{2}{6}$, a single `Grad-Avg` step from $x_0 = e_1$ strictly
increases the objective value ($f(e_1) = 3 < 507 = f(\theta_1)$). -/
theorem gradAvgStep_increase_of_large_step :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 f ∧ LipschitzWith (6 : ℝ≥0) (∇ f) ∧ f x₀ < f (gradAvgStep f 1 x₀) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hLip : LipschitzWith (6 : ℝ≥0) (∇ (quadraticFormObj benchmarkQ)) := by
    simpa [nnnorm_benchmarkQ] using lipschitzWith_gradient_quadraticFormObj isSymmetric_benchmarkQ
  have hQe₁ : benchmarkQ e₁ = (6 : ℝ) • e₁ := by
    simpa [e₁] using benchmarkQ_single 1
  have hstep : gradAvgStep (quadraticFormObj benchmarkQ) 1 e₁ = (13 : ℝ) • e₁ := by
    rw [gradAvgStep_quadraticFormObj isSymmetric_benchmarkQ, hQe₁, map_smul, hQe₁,
      one_smul, smul_smul, smul_smul]
    calc e₁ - (6 : ℝ) • e₁ + ((1 : ℝ) ^ 2 / 2 * 6 * 6) • e₁
        = (1 : ℝ) • e₁ - (6 : ℝ) • e₁ + (18 : ℝ) • e₁ := by
          rw [one_smul]
          norm_num
      _ = (13 : ℝ) • e₁ := by
          rw [← sub_smul, ← add_smul]
          norm_num
  have hfe₁ : quadraticFormObj benchmarkQ e₁ = 3 := by
    rw [quadraticFormObj_def, hQe₁, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_euclideanSpace_single_one]
    norm_num
  refine ⟨quadraticFormObj benchmarkQ, e₁, contDiff_one_quadraticFormObj benchmarkQ, hLip, ?_⟩
  rw [hstep, quadraticFormObj_smul, hfe₁]
  norm_num

end Papers.arxiv_2012_02387
