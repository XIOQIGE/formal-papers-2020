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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Gradient Averaging (`Grad-Avg`) Algorithm and Convergence Analysis

This module formalizes the mathematical definitions, auxiliary calculus identities, inner-product
estimates, and monotone descent and convergence theorems for the `Grad-Avg` optimization algorithm
introduced by Saugata Purkayastha and Sukannya Purkayastha (`arXiv:2012.02387v1`, Sections 1–4).

Given a differentiable objective function $J : E \to \mathbb{R}$ on a real Hilbert space $E$ (with
explicit specialization to Euclidean space $\mathbb{R}^n = \text{EuclideanSpace } \mathbb{R}
(\text{Fin } n)$) and step size (learning rate) $\alpha \in \mathbb{R}$, classical gradient descent
updates $\theta \mapsto \theta - \alpha \nabla J(\theta)$, whereas `Grad-Avg` performs a
predictor-corrector update motivated by Heun's method:
$$\overline{\theta_{n+1}} = \theta_n - \alpha \nabla J(\theta_n), \qquad
  \theta_{n+1} = \theta_n -
    \alpha \frac{\nabla J(\theta_n) + \nabla J(\overline{\theta_{n+1}})}{2}.$$

## Main declarations

* `Papers.arxiv_2012_02387.gdStep`, `Papers.arxiv_2012_02387.gdIter`: single step and iterate
  sequence of classical gradient descent $\theta_{n+1} = \theta_n - \alpha \nabla J(\theta_n)$.
* `Papers.arxiv_2012_02387.gradAvgPredictor`, `Papers.arxiv_2012_02387.gradAvgDirection`,
  `Papers.arxiv_2012_02387.gradAvgStep`, `Papers.arxiv_2012_02387.gradAvgIter`: predictor
  $\overline{\theta_{n+1}}$, averaged gradient direction, single update step, and iterate sequence
  of the `Grad-Avg` algorithm.
* `Papers.arxiv_2012_02387.gradAvgStep_eq_self_iff_gradient_eq_zero`: under $L$-Lipschitz
  continuity of $\nabla J$ with $0 < \alpha$ and $L \alpha < 2$, fixed points of `gradAvgStep`
  coincide with stationary points $\nabla J(\theta) = 0$.
* `Papers.arxiv_2012_02387.norm_gradient_gradAvgPredictor_sub_le`,
  `Papers.arxiv_2012_02387.norm_gradient_gradAvgPredictor_sub_lt`: Lipschitz bounds on
  $\|\nabla J(\overline{\theta_{n+1}}) - \nabla J(\theta_n)\|$.
* `Papers.arxiv_2012_02387.gradAvgLine`, `Papers.arxiv_2012_02387.hasDerivAt_gradAvgLine`,
  `Papers.arxiv_2012_02387.deriv_gradAvgLine`,
  `Papers.arxiv_2012_02387.apply_gradAvgStep_sub_eq_integral`: restriction $f(t)$ of $J$ along the
  `Grad-Avg` line segment, its chain-rule derivative $f'(t)$, and the Fundamental Theorem of
  Calculus integral representation of $J(\theta_{n+1}) - J(\theta_n)$.
* `Papers.arxiv_2012_02387.norm_gradient_line_sub_le`,
  `Papers.arxiv_2012_02387.norm_gradient_line_sub_lt`,
  `Papers.arxiv_2012_02387.inner_sub_norm_mul_norm_le_inner`,
  `Papers.arxiv_2012_02387.norm_add_sq_sub_norm_sub_add_norm_mul_le_inner`,
  `Papers.arxiv_2012_02387.apply_gradAvgStep_sub_le_of_paper_inequalities`: line-segment gradient
  difference bounds, the two inner-product inequalities of the convergence proof, and their
  integrated descent estimate.
* `Papers.arxiv_2012_02387.apply_gradAvgStep_sub_le`,
  `Papers.arxiv_2012_02387.apply_gradAvgStep_le`,
  `Papers.arxiv_2012_02387.antitone_gradAvgIter`,
  `Papers.arxiv_2012_02387.antitone_gradAvgIter_euclidean`: quantitative single-step descent
  $J(\theta_{n+1}) - J(\theta_n) \le -\frac{2}{3}\alpha \|\nabla J(\theta_n)\|^2$ and monotone
  decreasing property of $\{J(\theta_n)\}$ for $0 \le \alpha \le \frac{1}{3L}$.
* `Papers.arxiv_2012_02387.tendsto_gradAvgIter_ciInf`,
  `Papers.arxiv_2012_02387.tendsto_gradient_gradAvgIter_zero`: convergence of $\{J(\theta_n)\}$ to
  its infimum by the Monotone Convergence Theorem when bounded below, and convergence of the
  gradients $\nabla J(\theta_n) \to 0$.

## Source correspondence

* Section 1 (lines 55–66, Eq. (1)) & Section 3 (Algorithm 1, lines 81–91): `gdStep`, `gdIter`,
  `gradAvgPredictor`, `gradAvgDirection`, `gradAvgStep`, `gradAvgIter`.
* Section 2 (Assumptions (i)–(ii) and Monotone Convergence Theorem, lines 73–78): hypotheses
  `ContDiff ℝ 1 J`, `LipschitzWith L (∇ J)`, and `BddBelow`, combined in
  `tendsto_gradAvgIter_ciInf`.
* Section 4 (Eqs. (2)–(3), stationary-point remark line 103): `gradAvgStep_def`,
  `gradAvgPredictor_def`, `gradAvgPredictor_gradAvgIter_eq_of_gradient_eq_zero`,
  `gradAvgIter_succ_eq_of_gradient_eq_zero`, `gradAvgIter_eq_of_gradient_eq_zero`,
  `gradAvgStep_eq_self_iff_gradient_eq_zero`.
* Section 4 (Theorem 1, lines 104–106): `antitone_gradAvgIter`,
  `antitone_gradAvgIter_euclidean`, `apply_gradAvgStep_le`.
* Section 4 (Eq. (4), lines 107–110): `norm_gradient_gradAvgPredictor_sub_le`,
  `norm_gradient_gradAvgPredictor_sub_lt`.
* Section 4 (Eq. (5), lines 111–115): `gradAvgLine`, `gradAvgLine_zero`, `gradAvgLine_one`.
* Section 4 (Eq. (6), lines 116–122): `hasDerivAt_gradAvgLine`, `deriv_gradAvgLine`.
* Section 4 (Eq. (7), lines 123–126): `apply_gradAvgStep_sub_eq_integral`.
* Section 4 (Eq. (8) and proof inequalities, lines 127–158): `norm_gradient_line_sub_le`,
  `norm_gradient_line_sub_lt`, `inner_sub_norm_mul_norm_le_inner`,
  `norm_add_sq_sub_norm_sub_add_norm_mul_le_inner`,
  `apply_gradAvgStep_sub_le_of_paper_inequalities`, `apply_gradAvgStep_sub_le`.

## Formalization Notes

See `Papers/arxiv_2012_02387/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2012_02387/SaddleAnalysis.lean` for the formalized counterexamples and adjustments
for the strict Lipschitz inequality in Section 2 (`sample.tex:76`), the saddle-point continuation
remark in Section 1 (`sample.tex:66`), the stationary-point optimality remark in Section 4
(`sample.tex:103`), and the implicit learning-rate sign $0 \le \alpha$ in Theorem 1. Theorem 1 and
all Section 4 convergence claims are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2012_02387

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Section 1 & Section 3: Classical Gradient Descent and `Grad-Avg` Iterates -/

/-- A single step of classical gradient descent with objective `J` and step size `α`:
$\theta \mapsto \theta - \alpha \nabla J(\theta)$. -/
noncomputable def gdStep (J : E → ℝ) (α : ℝ) (θ : E) : E :=
  θ - α • ∇ J θ

theorem gdStep_def (J : E → ℝ) (α : ℝ) (θ : E) :
    gdStep J α θ = θ - α • ∇ J θ :=
  rfl

@[simp, grind =]
theorem gdStep_zero_step (J : E → ℝ) (θ : E) :
    gdStep J 0 θ = θ := by
  simp [gdStep]

theorem gdStep_eq_self_of_gradient_eq_zero {J : E → ℝ} {α : ℝ} {θ : E} (h : ∇ J θ = 0) :
    gdStep J α θ = θ := by
  simp [gdStep, h]

theorem gdStep_eq_self_iff {J : E → ℝ} {α : ℝ} {θ : E} (hα : α ≠ 0) :
    gdStep J α θ = θ ↔ ∇ J θ = 0 := by
  simp [gdStep, sub_eq_self, hα]

/-- The iterate sequence of classical gradient descent starting at `θ₀` with step size `α`. -/
noncomputable def gdIter (J : E → ℝ) (α : ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | k + 1 => gdStep J α (gdIter J α θ₀ k)

@[simp, grind =]
theorem gdIter_zero (J : E → ℝ) (α : ℝ) (θ₀ : E) :
    gdIter J α θ₀ 0 = θ₀ :=
  rfl

@[simp, grind =]
theorem gdIter_succ (J : E → ℝ) (α : ℝ) (θ₀ : E) (k : ℕ) :
    gdIter J α θ₀ (k + 1) = gdStep J α (gdIter J α θ₀ k) :=
  rfl

theorem gdIter_eq_iterate (J : E → ℝ) (α : ℝ) (θ₀ : E) (k : ℕ) :
    gdIter J α θ₀ k = (gdStep J α)^[k] θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gdIter_succ, ih, Function.iterate_succ_apply']

theorem gdIter_def (J : E → ℝ) (α : ℝ) (θ₀ : E) (k : ℕ) :
    gdIter J α θ₀ k = (gdStep J α)^[k] θ₀ :=
  gdIter_eq_iterate J α θ₀ k

theorem gdIter_eq_of_gradient_eq_zero {J : E → ℝ} {α : ℝ} {θ₀ : E} {n m : ℕ}
    (h : ∇ J (gdIter J α θ₀ n) = 0) (hnm : n ≤ m) :
    gdIter J α θ₀ m = gdIter J α θ₀ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, gdIter_succ, ih]
    exact gdStep_eq_self_of_gradient_eq_zero h

/-- The predictor point $\overline{\theta_{n+1}} = \theta_n - \alpha \nabla J(\theta_n)$ in the
`Grad-Avg` algorithm. -/
noncomputable def gradAvgPredictor (J : E → ℝ) (α : ℝ) (θ : E) : E :=
  θ - α • ∇ J θ

theorem gradAvgPredictor_def (J : E → ℝ) (α : ℝ) (θ : E) :
    gradAvgPredictor J α θ = θ - α • ∇ J θ :=
  rfl

theorem gradAvgPredictor_eq_gdStep (J : E → ℝ) (α : ℝ) (θ : E) :
    gradAvgPredictor J α θ = gdStep J α θ :=
  rfl

@[simp, grind =]
theorem gradAvgPredictor_zero_step (J : E → ℝ) (θ : E) :
    gradAvgPredictor J 0 θ = θ := by
  simp [gradAvgPredictor]

theorem gradAvgPredictor_eq_self_of_gradient_eq_zero {J : E → ℝ} {α : ℝ} {θ : E}
    (h : ∇ J θ = 0) :
    gradAvgPredictor J α θ = θ := by
  simp [gradAvgPredictor, h]

/-- The averaged gradient direction
$\frac{1}{2}(\nabla J(\theta) + \nabla J(\theta - \alpha \nabla J(\theta)))$ used by `Grad-Avg`. -/
noncomputable def gradAvgDirection (J : E → ℝ) (α : ℝ) (θ : E) : E :=
  (1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ))

theorem gradAvgDirection_def (J : E → ℝ) (α : ℝ) (θ : E) :
    gradAvgDirection J α θ = (1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)) :=
  rfl

@[simp, grind =]
theorem gradAvgDirection_zero_step (J : E → ℝ) (θ : E) :
    gradAvgDirection J 0 θ = ∇ J θ := by
  rw [gradAvgDirection, gradAvgPredictor_zero_step, ← two_smul ℝ (∇ J θ), smul_smul]
  norm_num

theorem gradAvgDirection_eq_zero_of_gradient_eq_zero {J : E → ℝ} {α : ℝ} {θ : E}
    (h : ∇ J θ = 0) :
    gradAvgDirection J α θ = 0 := by
  rw [gradAvgDirection, gradAvgPredictor_eq_self_of_gradient_eq_zero h, h, add_zero, smul_zero]

/-- A single step of the `Grad-Avg` optimizer:
$\theta \mapsto \theta - \alpha \frac{1}{2}(\nabla J(\theta) +
\nabla J(\theta - \alpha \nabla J(\theta)))$. -/
noncomputable def gradAvgStep (J : E → ℝ) (α : ℝ) (θ : E) : E :=
  θ - α • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))

theorem gradAvgStep_def (J : E → ℝ) (α : ℝ) (θ : E) :
    gradAvgStep J α θ = θ - α • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ))) :=
  rfl

theorem gradAvgStep_eq_sub_smul_gradAvgDirection (J : E → ℝ) (α : ℝ) (θ : E) :
    gradAvgStep J α θ = θ - α • gradAvgDirection J α θ :=
  rfl

@[simp, grind =]
theorem gradAvgStep_zero_step (J : E → ℝ) (θ : E) :
    gradAvgStep J 0 θ = θ := by
  simp [gradAvgStep]

theorem gradAvgStep_eq_self_of_gradient_eq_zero {J : E → ℝ} {α : ℝ} {θ : E}
    (h : ∇ J θ = 0) :
    gradAvgStep J α θ = θ := by
  rw [gradAvgStep_eq_sub_smul_gradAvgDirection, gradAvgDirection_eq_zero_of_gradient_eq_zero h,
    smul_zero, sub_zero]

/-- The iterate sequence $\{\theta_n\}$ generated by the `Grad-Avg` scheme starting at `θ₀`. -/
noncomputable def gradAvgIter (J : E → ℝ) (α : ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | k + 1 => gradAvgStep J α (gradAvgIter J α θ₀ k)

@[simp, grind =]
theorem gradAvgIter_zero (J : E → ℝ) (α : ℝ) (θ₀ : E) :
    gradAvgIter J α θ₀ 0 = θ₀ :=
  rfl

@[simp, grind =]
theorem gradAvgIter_succ (J : E → ℝ) (α : ℝ) (θ₀ : E) (k : ℕ) :
    gradAvgIter J α θ₀ (k + 1) = gradAvgStep J α (gradAvgIter J α θ₀ k) :=
  rfl

theorem gradAvgIter_eq_iterate (J : E → ℝ) (α : ℝ) (θ₀ : E) (k : ℕ) :
    gradAvgIter J α θ₀ k = (gradAvgStep J α)^[k] θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gradAvgIter_succ, ih, Function.iterate_succ_apply']

theorem gradAvgIter_def (J : E → ℝ) (α : ℝ) (θ₀ : E) (k : ℕ) :
    gradAvgIter J α θ₀ k = (gradAvgStep J α)^[k] θ₀ :=
  gradAvgIter_eq_iterate J α θ₀ k

/-- If $\nabla J(\theta_n) = 0$, the predictor $\overline{\theta_{n+1}}$ reduces to
$\theta_n$. -/
theorem gradAvgPredictor_gradAvgIter_eq_of_gradient_eq_zero {J : E → ℝ} {α : ℝ} {θ₀ : E} {n : ℕ}
    (h : ∇ J (gradAvgIter J α θ₀ n) = 0) :
    gradAvgPredictor J α (gradAvgIter J α θ₀ n) = gradAvgIter J α θ₀ n :=
  gradAvgPredictor_eq_self_of_gradient_eq_zero h

/-- If $\nabla J(\theta_n) = 0$, the next `Grad-Avg` iterate $\theta_{n+1}$ reduces to
$\theta_n$. -/
theorem gradAvgIter_succ_eq_of_gradient_eq_zero {J : E → ℝ} {α : ℝ} {θ₀ : E} {n : ℕ}
    (h : ∇ J (gradAvgIter J α θ₀ n) = 0) :
    gradAvgIter J α θ₀ (n + 1) = gradAvgIter J α θ₀ n :=
  gradAvgStep_eq_self_of_gradient_eq_zero h

/-- If $\nabla J(\theta_n) = 0$, all subsequent `Grad-Avg` iterates remain stationary at
$\theta_n$. -/
theorem gradAvgIter_eq_of_gradient_eq_zero {J : E → ℝ} {α : ℝ} {θ₀ : E} {n m : ℕ}
    (h : ∇ J (gradAvgIter J α θ₀ n) = 0) (hnm : n ≤ m) :
    gradAvgIter J α θ₀ m = gradAvgIter J α θ₀ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, gradAvgIter_succ, ih]
    exact gradAvgStep_eq_self_of_gradient_eq_zero h

/-! ### Section 4: Lipschitz Gradient Estimates, Chain Rule, and FTC Integral -/

/-- Under $L$-Lipschitz continuity of $\nabla J$, the difference between the gradient at the
predictor point $\overline{\theta_{n+1}} = \theta - \alpha \nabla J(\theta)$ and $\nabla J(\theta)$
is bounded by $L \|\alpha \nabla J(\theta)\|$. -/
theorem norm_gradient_gradAvgPredictor_sub_le {J : E → ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L (∇ J)) (α : ℝ) (θ : E) :
    ‖∇ J (gradAvgPredictor J α θ) - ∇ J θ‖ ≤ (L : ℝ) * ‖α • ∇ J θ‖ := by
  have h := hLip.norm_sub_le (gradAvgPredictor J α θ) θ
  rwa [gradAvgPredictor, sub_sub_cancel_left, norm_neg] at h

/-- Scalar-factored form of `norm_gradient_gradAvgPredictor_sub_le`:
$\|\nabla J(\overline{\theta_{n+1}}) - \nabla J(\theta)\| \le L |\alpha| \|\nabla J(\theta)\|$. -/
theorem norm_gradient_gradAvgPredictor_sub_le' {J : E → ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L (∇ J)) (α : ℝ) (θ : E) :
    ‖∇ J (gradAvgPredictor J α θ) - ∇ J θ‖ ≤ (L : ℝ) * |α| * ‖∇ J θ‖ := by
  refine (norm_gradient_gradAvgPredictor_sub_le hLip α θ).trans ?_
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]

/-- Nonnegative step-size form of `norm_gradient_gradAvgPredictor_sub_le`: for $\alpha \ge 0$,
$\|\nabla J(\overline{\theta_{n+1}}) - \nabla J(\theta)\| \le L \alpha \|\nabla J(\theta)\|$. -/
theorem norm_gradient_gradAvgPredictor_sub_le_of_nonneg {J : E → ℝ} {L : ℝ≥0} {α : ℝ}
    (hLip : LipschitzWith L (∇ J)) (hα : 0 ≤ α) (θ : E) :
    ‖∇ J (gradAvgPredictor J α θ) - ∇ J θ‖ ≤ (L : ℝ) * α * ‖∇ J θ‖ := by
  refine (norm_gradient_gradAvgPredictor_sub_le' hLip α θ).trans_eq ?_
  rw [abs_of_nonneg hα]

/-- The $\varepsilon_0$–$\delta_0$ formulation of the predictor gradient bound: for $L > 0$ and
$\varepsilon_0 > 0$, choosing $\delta_0 = \varepsilon_0 / L > 0$ satisfies
$L \delta_0 = \varepsilon_0$ and $\|\alpha \nabla J(\theta)\| < \delta_0 \implies
\|\nabla J(\overline{\theta_{n+1}}) - \nabla J(\theta)\| < L \delta_0 = \varepsilon_0$. -/
theorem norm_gradient_gradAvgPredictor_sub_lt {J : E → ℝ} {L : ℝ≥0} {α : ℝ} {θ : E} {ε₀ : ℝ}
    (hLip : LipschitzWith L (∇ J)) (hL : 0 < (L : ℝ)) (hε₀ : 0 < ε₀) :
    let δ₀ := ε₀ / (L : ℝ)
    0 < δ₀ ∧ (L : ℝ) * δ₀ = ε₀ ∧
      (‖α • ∇ J θ‖ < δ₀ →
        ‖∇ J (gradAvgPredictor J α θ) - ∇ J θ‖ < (L : ℝ) * δ₀) := by
  dsimp only
  refine ⟨div_pos hε₀ hL, mul_div_cancel₀ ε₀ hL.ne', fun hδ ↦ ?_⟩
  exact (norm_gradient_gradAvgPredictor_sub_le hLip α θ).trans_lt (mul_lt_mul_of_pos_left hδ hL)

/-- When $\nabla J$ is $L$-Lipschitz continuous and $0 < \alpha$ with $L \alpha < 2$ (in particular
for $0 < \alpha \le \frac{1}{3L}$), the `Grad-Avg` update fixes $\theta$ if and only if
$\nabla J(\theta) = 0$. -/
theorem gradAvgStep_eq_self_iff_gradient_eq_zero {J : E → ℝ} {L : ℝ≥0} {α : ℝ} {θ : E}
    (hLip : LipschitzWith L (∇ J)) (hα₀ : 0 < α) (hα : (L : ℝ) * α < 2) :
    gradAvgStep J α θ = θ ↔ ∇ J θ = 0 := by
  refine ⟨fun h ↦ ?_, gradAvgStep_eq_self_of_gradient_eq_zero⟩
  have hsum : ∇ J θ + ∇ J (gradAvgPredictor J α θ) = 0 := by
    have h1 : α • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ))) = 0 :=
      sub_eq_self.mp h
    rcases smul_eq_zero.mp h1 with hαz | h2
    · linarith
    · rcases smul_eq_zero.mp h2 with hhalf | h3
      · norm_num at hhalf
      · exact h3
  have hneg : ∇ J (gradAvgPredictor J α θ) = -∇ J θ := eq_neg_of_add_eq_zero_right hsum
  have hnorm : ‖∇ J (gradAvgPredictor J α θ) - ∇ J θ‖ = 2 * ‖∇ J θ‖ := by
    rw [hneg, ← neg_add', norm_neg, ← two_smul ℝ (∇ J θ), norm_smul, Real.norm_ofNat]
  have hle := norm_gradient_gradAvgPredictor_sub_le_of_nonneg hLip hα₀.le θ
  rw [hnorm] at hle
  have hzero : ‖∇ J θ‖ ≤ 0 := by nlinarith
  exact norm_le_zero_iff.mp hzero

/-- The one-dimensional restriction of $J$ along the `Grad-Avg` update segment:
$f(t) = J\bigl(\theta - \alpha t \frac{1}{2}(\nabla J(\theta) +
\nabla J(\overline{\theta_{n+1}}))\bigr)$. -/
noncomputable def gradAvgLine (J : E → ℝ) (α : ℝ) (θ : E) (t : ℝ) : ℝ :=
  J (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ))))

theorem gradAvgLine_def (J : E → ℝ) (α : ℝ) (θ : E) (t : ℝ) :
    gradAvgLine J α θ t =
      J (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))) :=
  rfl

@[simp, grind =]
theorem gradAvgLine_zero (J : E → ℝ) (α : ℝ) (θ : E) :
    gradAvgLine J α θ 0 = J θ := by
  simp [gradAvgLine]

@[simp, grind =]
theorem gradAvgLine_one (J : E → ℝ) (α : ℝ) (θ : E) :
    gradAvgLine J α θ 1 = J (gradAvgStep J α θ) := by
  simp [gradAvgLine, gradAvgStep]

/-- By the chain rule, the derivative of $f(t) = \text{gradAvgLine } J \, \alpha \, \theta \, t$ is
$\bigl\langle \nabla J\bigl(\theta - \alpha t \frac{1}{2}(\nabla J(\theta) +
\nabla J(\overline{\theta_{n+1}}))\bigr),
-\alpha \frac{1}{2}(\nabla J(\theta) + \nabla J(\overline{\theta_{n+1}})) \bigr\rangle$. -/
theorem hasDerivAt_gradAvgLine {J : E → ℝ} (hJ : ContDiff ℝ 1 J) (α : ℝ) (θ : E) (t : ℝ) :
    HasDerivAt (gradAvgLine J α θ)
      ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))),
        -(α • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ))))⟫_ℝ t := by
  set v : E := (1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ))
  set γ : ℝ → E := fun s ↦ θ - (α * s) • v
  have hmul : HasDerivAt (fun s : ℝ ↦ α * s) (α * 1) t := (hasDerivAt_id' t).const_mul α
  rw [mul_one] at hmul
  have hγ : HasDerivAt γ (-(α • v)) t := (hmul.smul_const v).const_sub θ
  have hJγ : HasFDerivAt J (toDual ℝ E (∇ J (γ t))) (γ t) :=
    ((hJ.differentiable one_ne_zero).differentiableAt).hasGradientAt.hasFDerivAt
  exact hJγ.comp_hasDerivAt t hγ

/-- Explicit formula for `deriv (gradAvgLine J α θ) t` via the chain rule. -/
theorem deriv_gradAvgLine {J : E → ℝ} (hJ : ContDiff ℝ 1 J) (α : ℝ) (θ : E) (t : ℝ) :
    deriv (gradAvgLine J α θ) t =
      ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))),
        -(α • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ))))⟫_ℝ :=
  (hasDerivAt_gradAvgLine hJ α θ t).deriv

/-- By the Fundamental Theorem of Calculus,
$J(\theta_{n+1}) - J(\theta_n) = \int_0^1 f'(t) \, dt$. -/
theorem apply_gradAvgStep_sub_eq_integral {J : E → ℝ} (hJ : ContDiff ℝ 1 J) (α : ℝ) (θ : E) :
    J (gradAvgStep J α θ) - J θ =
      ∫ t in (0 : ℝ)..1,
        ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))),
          -(α • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ))))⟫_ℝ := by
  set v : E := (1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ))
  have hcont : Continuous (fun t : ℝ ↦
      ⟪∇ J (θ - (α * t) • v), -(α • v)⟫_ℝ) := by
    have hgrad : Continuous (∇ J) := hJ.continuous_gradient one_ne_zero
    have hγ : Continuous (fun t : ℝ ↦ θ - (α * t) • v) :=
      continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)
    exact (hgrad.comp hγ).inner continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := gradAvgLine J α θ)
    (f' := fun t ↦ ⟪∇ J (θ - (α * t) • v), -(α • v)⟫_ℝ)
    (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hasDerivAt_gradAvgLine hJ α θ t)
    (hcont.intervalIntegrable 0 1)
  rw [gradAvgLine_one, gradAvgLine_zero] at hFTC
  exact hFTC.symm

/-! ### Section 4: Line-Segment Gradient Bound and Inner-Product Inequalities -/

/-- Under $L$-Lipschitz continuity of $\nabla J$, the gradient displacement along the `Grad-Avg`
segment is bounded by $L \bigl\|\alpha t \frac{1}{2}(\nabla J(\theta) +
\nabla J(\overline{\theta_{n+1}}))\bigr\|$. -/
theorem norm_gradient_line_sub_le {J : E → ℝ} {L : ℝ≥0} {α : ℝ} {θ : E} {t : ℝ}
    (hLip : LipschitzWith L (∇ J)) :
    ‖∇ J (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))) - ∇ J θ‖ ≤
      (L : ℝ) * ‖(α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))‖ := by
  have h := hLip.norm_sub_le
    (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))) θ
  rwa [sub_sub_cancel_left, norm_neg] at h

/-- Strict $\varepsilon$–$\delta$ form of the line-segment gradient difference estimate: for
$L > 0$, whenever $\bigl\|\alpha t \frac{1}{2}(\nabla J(\theta) +
\nabla J(\overline{\theta_{n+1}}))\bigr\| < \delta$ with $L \delta \le \varepsilon$, one has
$\bigl\|\nabla J\bigl(\theta - \alpha t \frac{1}{2}(\nabla J(\theta) +
\nabla J(\overline{\theta_{n+1}}))\bigr) - \nabla J(\theta)\bigr\| < \varepsilon$. -/
theorem norm_gradient_line_sub_lt {J : E → ℝ} {L : ℝ≥0} {α : ℝ} {θ : E} {t δ ε : ℝ}
    (hLip : LipschitzWith L (∇ J)) (hL : 0 < (L : ℝ))
    (hδ : ‖(α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))‖ < δ)
    (hε : (L : ℝ) * δ ≤ ε) :
    ‖∇ J (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))) - ∇ J θ‖ < ε :=
  (norm_gradient_line_sub_le hLip).trans_lt ((mul_lt_mul_of_pos_left hδ hL).trans_le hε)

omit [CompleteSpace E] in
/-- First inner-product inequality in the convergence proof:
$\langle u, v \rangle = \langle u - w, v \rangle + \langle w, v \rangle \ge
\langle w, v \rangle - \|u - w\| \|v\|$. -/
theorem inner_sub_norm_mul_norm_le_inner (u w v : E) :
    ⟪w, v⟫_ℝ - ‖u - w‖ * ‖v‖ ≤ ⟪u, v⟫_ℝ := by
  have hdecomp : ⟪u, v⟫_ℝ = ⟪u - w, v⟫_ℝ + ⟪w, v⟫_ℝ := by
    rw [inner_sub_left, sub_add_cancel]
  have hcs : -(‖u - w‖ * ‖v‖) ≤ ⟪u - w, v⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm (u - w) v)
  linarith

/-- Specialization of `inner_sub_norm_mul_norm_le_inner` to the `Grad-Avg` line-segment gradient
and the sum of gradients $\nabla J(\theta) + \nabla J(\overline{\theta_{n+1}})$. -/
theorem gradient_line_inner_ge (J : E → ℝ) (α : ℝ) (θ : E) (t : ℝ) :
    ⟪∇ J θ, ∇ J θ + ∇ J (gradAvgPredictor J α θ)⟫_ℝ -
      ‖∇ J (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))) - ∇ J θ‖ *
        ‖∇ J θ + ∇ J (gradAvgPredictor J α θ)‖ ≤
      ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • (∇ J θ + ∇ J (gradAvgPredictor J α θ)))),
        ∇ J θ + ∇ J (gradAvgPredictor J α θ)⟫_ℝ :=
  inner_sub_norm_mul_norm_le_inner _ _ _

omit [CompleteSpace E] in
/-- Second inner-product inequality in the convergence proof:
$\langle w, w + \bar w \rangle = \|w + \bar w\|^2 - \langle \bar w - w + w, w + \bar w \rangle
\ge \|w + \bar w\|^2 - (\|\bar w - w\| + \|w\|) \|w + \bar w\|$. -/
theorem norm_add_sq_sub_norm_sub_add_norm_mul_le_inner (w wBar : E) :
    ‖w + wBar‖ ^ 2 - (‖wBar - w‖ + ‖w‖) * ‖w + wBar‖ ≤ ⟪w, w + wBar⟫_ℝ := by
  have hdecomp : ⟪w, w + wBar⟫_ℝ = ‖w + wBar‖ ^ 2 - ⟪(wBar - w) + w, w + wBar⟫_ℝ := by
    rw [sub_add_cancel, ← real_inner_self_eq_norm_sq, ← inner_sub_left, add_sub_cancel_right]
  have hcs : ⟪(wBar - w) + w, w + wBar⟫_ℝ ≤ ‖(wBar - w) + w‖ * ‖w + wBar‖ :=
    real_inner_le_norm ((wBar - w) + w) (w + wBar)
  have htri : ‖(wBar - w) + w‖ * ‖w + wBar‖ ≤ (‖wBar - w‖ + ‖w‖) * ‖w + wBar‖ :=
    mul_le_mul_of_nonneg_right (norm_add_le (wBar - w) w) (norm_nonneg (w + wBar))
  linarith

/-- Specialization of `norm_add_sq_sub_norm_sub_add_norm_mul_le_inner` to $w = \nabla J(\theta)$
and $\bar w = \nabla J(\overline{\theta_{n+1}})$. -/
theorem gradient_inner_add_ge (J : E → ℝ) (α : ℝ) (θ : E) :
    ‖∇ J θ + ∇ J (gradAvgPredictor J α θ)‖ ^ 2 -
      (‖∇ J (gradAvgPredictor J α θ) - ∇ J θ‖ + ‖∇ J θ‖) *
        ‖∇ J θ + ∇ J (gradAvgPredictor J α θ)‖ ≤
      ⟪∇ J θ, ∇ J θ + ∇ J (gradAvgPredictor J α θ)⟫_ℝ :=
  norm_add_sq_sub_norm_sub_add_norm_mul_le_inner _ _

/-- Lower bound on the norm of the summed gradient:
$(2 - L \alpha) \|\nabla J(\theta)\| \le \|\nabla J(\theta) + \nabla J(\overline{\theta_{n+1}})\|$
for $\alpha \ge 0$. -/
theorem mul_norm_gradient_le_norm_add_gradAvgPredictor {J : E → ℝ} {L : ℝ≥0} {α : ℝ}
    (hLip : LipschitzWith L (∇ J)) (hα₀ : 0 ≤ α) (θ : E) :
    (2 - (L : ℝ) * α) * ‖∇ J θ‖ ≤ ‖∇ J θ + ∇ J (gradAvgPredictor J α θ)‖ := by
  have h2 : (2 : ℝ) • ∇ J θ =
      (∇ J θ + ∇ J (gradAvgPredictor J α θ)) - (∇ J (gradAvgPredictor J α θ) - ∇ J θ) := by
    rw [two_smul]
    abel
  have htri : 2 * ‖∇ J θ‖ ≤
      ‖∇ J θ + ∇ J (gradAvgPredictor J α θ)‖ + ‖∇ J (gradAvgPredictor J α θ) - ∇ J θ‖ := by
    calc 2 * ‖∇ J θ‖ = ‖(2 : ℝ) • ∇ J θ‖ := by rw [norm_smul, Real.norm_ofNat]
      _ = ‖(∇ J θ + ∇ J (gradAvgPredictor J α θ)) -
            (∇ J (gradAvgPredictor J α θ) - ∇ J θ)‖ := by rw [h2]
      _ ≤ ‖∇ J θ + ∇ J (gradAvgPredictor J α θ)‖ +
            ‖∇ J (gradAvgPredictor J α θ) - ∇ J θ‖ := norm_sub_le _ _
  have hpred := norm_gradient_gradAvgPredictor_sub_le_of_nonneg hLip hα₀ θ
  linarith

/-- Combining the Fundamental Theorem of Calculus integral with the two inner-product inequalities
and the Lipschitz gradient bounds yields the descent estimate:
$$J(\theta_{n+1}) - J(\theta_n) \le -\frac{\alpha}{2}\left(1 - 3 L \alpha +
\frac{L^2 \alpha^2}{2}\right)
  \|\nabla J(\theta_n)\| \|\nabla J(\theta_n) + \nabla J(\overline{\theta_{n+1}})\| \le 0$$
for $0 \le \alpha$ and $L \alpha \le \frac{1}{3}$. -/
theorem apply_gradAvgStep_sub_le_of_paper_inequalities {J : E → ℝ} {L : ℝ≥0} {α : ℝ}
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith L (∇ J))
    (hα₀ : 0 ≤ α) (hα : (L : ℝ) * α ≤ 1 / 3) (θ : E) :
    J (gradAvgStep J α θ) - J θ ≤
      -(α / 2) * (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) *
        ‖∇ J θ‖ * ‖∇ J θ + ∇ J (gradAvgPredictor J α θ)‖ ∧
    -(α / 2) * (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) *
        ‖∇ J θ‖ * ‖∇ J θ + ∇ J (gradAvgPredictor J α θ)‖ ≤
      -(2 / 3 : ℝ) * α * (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) *
        ‖∇ J θ‖ ^ 2 ∧
    -(2 / 3 : ℝ) * α * (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) *
        ‖∇ J θ‖ ^ 2 ≤ 0 := by
  set w : E := ∇ J θ
  set wBar : E := ∇ J (gradAvgPredictor J α θ)
  set S : E := w + wBar
  set c : ℝ := -(α / 2) * (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) * ‖w‖ * ‖S‖
  have hL₀ : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hLa_nonneg : 0 ≤ (L : ℝ) * α := mul_nonneg hL₀ hα₀
  have hpred : ‖wBar - w‖ ≤ (L : ℝ) * α * ‖w‖ :=
    norm_gradient_gradAvgPredictor_sub_le_of_nonneg hLip hα₀ θ
  have hS_lower : (2 - (L : ℝ) * α) * ‖w‖ ≤ ‖S‖ :=
    mul_norm_gradient_le_norm_add_gradAvgPredictor hLip hα₀ θ
  have hpoint : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), -(α • ((1 / 2 : ℝ) • S))⟫_ℝ ≤ c := by
    intro t ht
    have ht₀ : 0 ≤ t := ht.1
    have ht₁ : t ≤ 1 := ht.2
    have hline : ‖∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)) - w‖ ≤
        (1 / 2 : ℝ) * ((L : ℝ) * α) * ‖S‖ := by
      have h1 := norm_gradient_line_sub_le (J := J) (α := α) (θ := θ) (t := t) hLip
      have h2 : ‖(α * t) • ((1 / 2 : ℝ) • S)‖ = α * t * (1 / 2) * ‖S‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hα₀ ht₀),
          Real.norm_of_nonneg (by norm_num)]
        ring
      rw [h2] at h1
      have h3 : (L : ℝ) * (α * t * (1 / 2) * ‖S‖) ≤ (1 / 2 : ℝ) * ((L : ℝ) * α) * ‖S‖ := by
        have : (L : ℝ) * α * ‖S‖ * t ≤ (L : ℝ) * α * ‖S‖ * 1 :=
          mul_le_mul_of_nonneg_left ht₁ (mul_nonneg hLa_nonneg (norm_nonneg S))
        linarith
      exact h1.trans h3
    have hineq1 := gradient_line_inner_ge J α θ t
    have hineq2 := gradient_inner_add_ge J α θ
    have hcomb : (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) * ‖w‖ * ‖S‖ ≤
        ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), S⟫_ℝ := by
      have hA : (‖wBar - w‖ + ‖w‖) * ‖S‖ ≤ (1 + (L : ℝ) * α) * ‖w‖ * ‖S‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg S)
        linarith
      have hB : ‖∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)) - w‖ * ‖S‖ ≤
          (1 / 2 : ℝ) * ((L : ℝ) * α) * ‖S‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hline (norm_nonneg S)
        linarith
      have hC : (1 - (1 / 2 : ℝ) * ((L : ℝ) * α)) * ((2 - (L : ℝ) * α) * ‖w‖) ≤
          (1 - (1 / 2 : ℝ) * ((L : ℝ) * α)) * ‖S‖ := by
        refine mul_le_mul_of_nonneg_left hS_lower ?_
        linarith
      have hD : ((1 - (1 / 2 : ℝ) * ((L : ℝ) * α)) * ((2 - (L : ℝ) * α) * ‖w‖) -
          (1 + (L : ℝ) * α) * ‖w‖) * ‖S‖ ≤
          ((1 - (1 / 2 : ℝ) * ((L : ℝ) * α)) * ‖S‖ - (1 + (L : ℝ) * α) * ‖w‖) * ‖S‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg S)
        linarith
      linarith
    have hinner_eq :
        ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), -(α • ((1 / 2 : ℝ) • S))⟫_ℝ =
          -(α / 2) * ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), S⟫_ℝ := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_smul_right]
      ring
    rw [hinner_eq]
    have hmul := mul_le_mul_of_nonpos_left hcomb (by linarith : -(α / 2) ≤ 0)
    dsimp only [c]
    linarith
  have hcont : Continuous (fun t : ℝ ↦
      ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), -(α • ((1 / 2 : ℝ) • S))⟫_ℝ) := by
    have hgrad : Continuous (∇ J) := hJ.continuous_gradient one_ne_zero
    have hγ : Continuous (fun t : ℝ ↦ θ - (α * t) • ((1 / 2 : ℝ) • S)) :=
      continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)
    exact (hgrad.comp hγ).inner continuous_const
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
    zero_le_one (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) hpoint
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint_le
  rw [← apply_gradAvgStep_sub_eq_integral hJ α θ] at hint_le
  have hpoly_nonneg : 0 ≤ 1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2 := by
    have hsq : 0 ≤ ((L : ℝ) * α) ^ 2 := sq_nonneg ((L : ℝ) * α)
    nlinarith
  have hS_four_thirds : (4 / 3 : ℝ) * ‖w‖ ≤ ‖S‖ := by
    have : (4 / 3 : ℝ) * ‖w‖ ≤ (2 - (L : ℝ) * α) * ‖w‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
      linarith
    exact this.trans hS_lower
  have hstep2 : c ≤ -(2 / 3 : ℝ) * α * (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) *
      ‖w‖ ^ 2 := by
    have hfac : 0 ≤ (α / 2) * (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) * ‖w‖ :=
      mul_nonneg (mul_nonneg (by linarith) hpoly_nonneg) (norm_nonneg w)
    have hmul := mul_le_mul_of_nonneg_left hS_four_thirds hfac
    dsimp only [c]
    linarith
  have hstep3 : -(2 / 3 : ℝ) * α * (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) *
      ‖w‖ ^ 2 ≤ 0 := by
    have : 0 ≤ (2 / 3 : ℝ) * α * (1 - 3 * (L : ℝ) * α + (L : ℝ) ^ 2 * α ^ 2 / 2) * ‖w‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα₀) hpoly_nonneg) (sq_nonneg ‖w‖)
    linarith
  exact ⟨hint_le, hstep2, hstep3⟩

/-- Quantitative single-step descent bound for `Grad-Avg`: for a $C^1$ function $J$ with
$L$-Lipschitz gradient and $0 \le \alpha$ satisfying $L \alpha \le \frac{1}{3}$,
$$J(\text{gradAvgStep } J \, \alpha \, \theta) - J(\theta) \le
  -\frac{2}{3} \alpha \|\nabla J(\theta)\|^2.$$ -/
theorem apply_gradAvgStep_sub_le {J : E → ℝ} {L : ℝ≥0} {α : ℝ}
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith L (∇ J))
    (hα₀ : 0 ≤ α) (hα : (L : ℝ) * α ≤ 1 / 3) (θ : E) :
    J (gradAvgStep J α θ) - J θ ≤ -(2 / 3 : ℝ) * α * ‖∇ J θ‖ ^ 2 := by
  set w : E := ∇ J θ
  set wBar : E := ∇ J (gradAvgPredictor J α θ)
  set S : E := w + wBar
  set A : ℝ := -(α / 2) * ⟪w, S⟫_ℝ
  set B : ℝ := (1 / 8 : ℝ) * (L : ℝ) * α ^ 2 * ‖S‖ ^ 2
  have hL₀ : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hpoint : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), -(α • ((1 / 2 : ℝ) • S))⟫_ℝ ≤
        A + 2 * B * t := by
    intro t ht
    have ht₀ : 0 ≤ t := ht.1
    have hline : ‖∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)) - w‖ ≤
        (1 / 2 : ℝ) * (L : ℝ) * α * t * ‖S‖ := by
      have h1 := norm_gradient_line_sub_le (J := J) (α := α) (θ := θ) (t := t) hLip
      have h2 : ‖(α * t) • ((1 / 2 : ℝ) • S)‖ = α * t * (1 / 2) * ‖S‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hα₀ ht₀),
          Real.norm_of_nonneg (by norm_num)]
        ring
      rw [h2] at h1
      linarith
    have hineq1 := gradient_line_inner_ge J α θ t
    have hinner_eq :
        ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), -(α • ((1 / 2 : ℝ) • S))⟫_ℝ =
          -(α / 2) * ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), S⟫_ℝ := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_smul_right]
      ring
    rw [hinner_eq]
    have hmul1 : -(α / 2) * ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), S⟫_ℝ ≤
        -(α / 2) * (⟪w, S⟫_ℝ - ‖∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)) - w‖ * ‖S‖) :=
      mul_le_mul_of_nonpos_left hineq1 (by linarith : -(α / 2) ≤ 0)
    have hmul2 : (α / 2) * (‖∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)) - w‖ * ‖S‖) ≤
        (α / 2) * ((1 / 2 : ℝ) * (L : ℝ) * α * t * ‖S‖ * ‖S‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hline (norm_nonneg S)) (by linarith : 0 ≤ α / 2)
    dsimp only [A, B]
    linarith
  have hcont : Continuous (fun t : ℝ ↦
      ⟪∇ J (θ - (α * t) • ((1 / 2 : ℝ) • S)), -(α • ((1 / 2 : ℝ) • S))⟫_ℝ) := by
    have hgrad : Continuous (∇ J) := hJ.continuous_gradient one_ne_zero
    have hγ : Continuous (fun t : ℝ ↦ θ - (α * t) • ((1 / 2 : ℝ) • S)) :=
      continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)
    exact (hgrad.comp hγ).inner continuous_const
  have hcont_rhs : Continuous (fun t : ℝ ↦ A + 2 * B * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
    zero_le_one (hcont.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) hpoint
  have hint_rhs : (∫ t in (0 : ℝ)..1, (A + 2 * B * t)) = A + B := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ A * s + B * s ^ 2) (A + 2 * B * t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ A * s) (A * 1) t :=
        (hasDerivAt_id' t).const_mul A
      have h2 : HasDerivAt (fun s : ℝ ↦ B * s ^ 2) (B * ((2 : ℕ) * t ^ (2 - 1))) t :=
        (hasDerivAt_pow 2 t).const_mul B
      exact (h1.add h2).congr_deriv (by norm_num; ring)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_rhs.intervalIntegrable 0 1)
    linarith
  rw [← apply_gradAvgStep_sub_eq_integral hJ α θ, hint_rhs] at hint_le
  -- Use the inner-product parallelogram identity: ‖S‖^2 = 4 ⟪w, S⟫ - 4 ‖w‖^2 + ‖wBar - w‖^2
  have hpar : ‖S‖ ^ 2 = 4 * ⟪w, S⟫_ℝ - 4 * ‖w‖ ^ 2 + ‖wBar - w‖ ^ 2 := by
    have hS_split : S = (2 : ℝ) • w + (wBar - w) := by
      simp only [S, two_smul]
      abel
    have hnorm_S : ‖S‖ ^ 2 =
        ‖(2 : ℝ) • w‖ ^ 2 + 2 * ⟪(2 : ℝ) • w, wBar - w⟫_ℝ + ‖wBar - w‖ ^ 2 := by
      rw [hS_split, norm_add_sq_real]
    have h2w : ‖(2 : ℝ) • w‖ ^ 2 = 4 * ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_ofNat, mul_pow]
      ring
    have hinner_2w : 2 * ⟪(2 : ℝ) • w, wBar - w⟫_ℝ = 4 * ⟪w, S⟫_ℝ - 8 * ‖w‖ ^ 2 := by
      have hwS : ⟪w, S⟫_ℝ = ‖w‖ ^ 2 + ⟪w, wBar⟫_ℝ := by
        simp only [S, inner_add_right, real_inner_self_eq_norm_sq]
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hwS]
      ring
    linarith
  have hwS_ge : (2 - (L : ℝ) * α) * ‖w‖ ^ 2 ≤ ⟪w, S⟫_ℝ := by
    have hdecomp : ⟪w, S⟫_ℝ = 2 * ‖w‖ ^ 2 + ⟪w, wBar - w⟫_ℝ := by
      have : S = w + (w + (wBar - w)) := by simp only [S]; abel
      rw [this, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
      ring
    have hcs : -(‖w‖ * ‖wBar - w‖) ≤ ⟪w, wBar - w⟫_ℝ :=
      neg_le_of_abs_le (abs_real_inner_le_norm w (wBar - w))
    have hpred := norm_gradient_gradAvgPredictor_sub_le_of_nonneg hLip hα₀ θ
    have hmul := mul_le_mul_of_nonneg_left hpred (norm_nonneg w)
    nlinarith
  have hpred_sq : ‖wBar - w‖ ^ 2 ≤ ((L : ℝ) * α) ^ 2 * ‖w‖ ^ 2 := by
    have hpred := norm_gradient_gradAvgPredictor_sub_le_of_nonneg hLip hα₀ θ
    have hmul := mul_self_le_mul_self (norm_nonneg (wBar - w)) hpred
    nlinarith
  have hAB : A + B ≤ -(2 / 3 : ℝ) * α * ‖w‖ ^ 2 := by
    have hAB_eq : A + B =
        -(α / 2) * (1 - (L : ℝ) * α) * ⟪w, S⟫_ℝ -
          (1 / 2 : ℝ) * (L : ℝ) * α ^ 2 * ‖w‖ ^ 2 +
          (1 / 8 : ℝ) * (L : ℝ) * α ^ 2 * ‖wBar - w‖ ^ 2 := by
      dsimp only [A, B]
      rw [hpar]
      ring
    rw [hAB_eq]
    have hfac_nonpos : -(α / 2) * (1 - (L : ℝ) * α) ≤ 0 := by nlinarith
    have hterm1 := mul_le_mul_of_nonpos_left hwS_ge hfac_nonpos
    have hterm3 := mul_le_mul_of_nonneg_left hpred_sq
      (by positivity : 0 ≤ (1 / 8 : ℝ) * (L : ℝ) * α ^ 2)
    have hpoly :
        -(α / 2) * (1 - (L : ℝ) * α) * ((2 - (L : ℝ) * α) * ‖w‖ ^ 2) -
          (1 / 2 : ℝ) * (L : ℝ) * α ^ 2 * ‖w‖ ^ 2 +
          (1 / 8 : ℝ) * (L : ℝ) * α ^ 2 * (((L : ℝ) * α) ^ 2 * ‖w‖ ^ 2) =
        (-1 + (L : ℝ) * α -
          (1 / 2 : ℝ) * ((L : ℝ) * α) ^ 2 * (1 - (1 / 4 : ℝ) * ((L : ℝ) * α))) *
          (α * ‖w‖ ^ 2) := by ring
    have hcoeff :
        -1 + (L : ℝ) * α -
          (1 / 2 : ℝ) * ((L : ℝ) * α) ^ 2 * (1 - (1 / 4 : ℝ) * ((L : ℝ) * α)) ≤
        -(2 / 3 : ℝ) := by
      have hsq : 0 ≤ ((L : ℝ) * α) ^ 2 := sq_nonneg ((L : ℝ) * α)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hα₀ (sq_nonneg ‖w‖))
    linarith
  exact hint_le.trans hAB

/-! ### Section 4: Monotone Descent Theorem and Convergence Corollaries -/

/-- For $L > 0$, $\alpha \le \frac{1}{3L}$ implies $L \alpha \le \frac{1}{3}$. -/
private theorem mul_le_one_third_of_le_one_div_three_mul {L : ℝ≥0} {α : ℝ}
    (hL : 0 < (L : ℝ)) (hα : α ≤ 1 / (3 * (L : ℝ))) :
    (L : ℝ) * α ≤ 1 / 3 := by
  have h3L : 0 < 3 * (L : ℝ) := by positivity
  have h1 := (le_div_iff₀ h3L).mp hα
  linarith

/-- Single-step monotonicity of `Grad-Avg`: if $J \in C^1$, $\nabla J$ is $L$-Lipschitz with
$L > 0$, and $0 \le \alpha \le \frac{1}{3L}$, then $J(\theta_{n+1}) \le J(\theta_n)$. -/
theorem apply_gradAvgStep_le {J : E → ℝ} {L : ℝ≥0} {α : ℝ}
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith L (∇ J))
    (hL : 0 < (L : ℝ)) (hα₀ : 0 ≤ α) (hα : α ≤ 1 / (3 * (L : ℝ))) (θ : E) :
    J (gradAvgStep J α θ) ≤ J θ := by
  have hLa := mul_le_one_third_of_le_one_div_three_mul hL hα
  have hsub := apply_gradAvgStep_sub_le hJ hLip hα₀ hLa θ
  have hnonpos : -(2 / 3 : ℝ) * α * ‖∇ J θ‖ ^ 2 ≤ 0 := by
    have : 0 ≤ (2 / 3 : ℝ) * α * ‖∇ J θ‖ ^ 2 := by positivity
    linarith
  linarith

/-- Single-step monotonicity of `Grad-Avg` stated in the product form $L \alpha \le \frac{1}{3}$
(valid for all $L \ge 0$, including $L = 0$). -/
theorem apply_gradAvgStep_le_of_mul_le {J : E → ℝ} {L : ℝ≥0} {α : ℝ}
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith L (∇ J))
    (hα₀ : 0 ≤ α) (hα : (L : ℝ) * α ≤ 1 / 3) (θ : E) :
    J (gradAvgStep J α θ) ≤ J θ := by
  have hsub := apply_gradAvgStep_sub_le hJ hLip hα₀ hα θ
  have hnonpos : -(2 / 3 : ℝ) * α * ‖∇ J θ‖ ^ 2 ≤ 0 := by
    have : 0 ≤ (2 / 3 : ℝ) * α * ‖∇ J θ‖ ^ 2 := by positivity
    linarith
  linarith

/-- Monotone decreasing property of $\{J(\theta_n)\}$ for `Grad-Avg` on a real Hilbert space $E$:
if $J : E \to \mathbb{R}$ is $C^1$ with $L$-Lipschitz gradient $\nabla J$ ($L > 0$) and
$0 \le \alpha \le \frac{1}{3L}$, then the sequence $n \mapsto J(\theta_n)$ is antitone
(monotone decreasing). -/
theorem antitone_gradAvgIter {J : E → ℝ} {L : ℝ≥0} {α : ℝ}
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith L (∇ J))
    (hL : 0 < (L : ℝ)) (hα₀ : 0 ≤ α) (hα : α ≤ 1 / (3 * (L : ℝ))) (θ₀ : E) :
    Antitone (fun k ↦ J (gradAvgIter J α θ₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ apply_gradAvgStep_le hJ hLip hL hα₀ hα (gradAvgIter J α θ₀ k)

/-- Monotone decreasing property of $\{J(\theta_n)\}$ for `Grad-Avg` under the product condition
$0 \le \alpha$ and $L \alpha \le \frac{1}{3}$. -/
theorem antitone_gradAvgIter_of_mul_le {J : E → ℝ} {L : ℝ≥0} {α : ℝ}
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith L (∇ J))
    (hα₀ : 0 ≤ α) (hα : (L : ℝ) * α ≤ 1 / 3) (θ₀ : E) :
    Antitone (fun k ↦ J (gradAvgIter J α θ₀ k)) :=
  antitone_nat_of_succ_le fun k ↦
    apply_gradAvgStep_le_of_mul_le hJ hLip hα₀ hα (gradAvgIter J α θ₀ k)

/-- Euclidean specialization of the monotone decreasing theorem on
$\mathbb{R}^n = \text{EuclideanSpace } \mathbb{R} (\text{Fin } n)$: if
$J : \mathbb{R}^n \to \mathbb{R}$ is $C^1$ with $L$-Lipschitz gradient $\nabla J$ ($L > 0$) and
$0 \le \alpha \le \frac{1}{3L}$, then $\{J(\theta_n)\}$ is monotone decreasing. -/
theorem antitone_gradAvgIter_euclidean {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ≥0} {α : ℝ}
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith L (∇ J))
    (hL : 0 < (L : ℝ)) (hα₀ : 0 ≤ α) (hα : α ≤ 1 / (3 * (L : ℝ)))
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k ↦ J (gradAvgIter J α θ₀ k)) :=
  antitone_gradAvgIter hJ hLip hL hα₀ hα θ₀

/-- By the Monotone Convergence Theorem, when the sequence $\{J(\theta_n)\}$ generated by
`Grad-Avg` with $L > 0$ and $0 \le \alpha \le \frac{1}{3L}$ is bounded below, it converges to its
infimum $\inf_{k \in \mathbb{N}} J(\theta_k)$. -/
theorem tendsto_gradAvgIter_ciInf {J : E → ℝ} {L : ℝ≥0} {α : ℝ} {θ₀ : E}
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith L (∇ J))
    (hL : 0 < (L : ℝ)) (hα₀ : 0 ≤ α) (hα : α ≤ 1 / (3 * (L : ℝ)))
    (hBdd : BddBelow (range (fun k ↦ J (gradAvgIter J α θ₀ k)))) :
    Tendsto (fun k ↦ J (gradAvgIter J α θ₀ k)) atTop (𝓝 (⨅ k, J (gradAvgIter J α θ₀ k))) :=
  tendsto_atTop_ciInf (antitone_gradAvgIter hJ hLip hL hα₀ hα θ₀) hBdd

/-- Under the hypotheses of the monotone convergence corollary with $L > 0$ and
$0 < \alpha \le \frac{1}{3L}$, the gradients along the `Grad-Avg` trajectory converge to zero:
$\lim_{k \to \infty} \nabla J(\theta_k) = 0$. -/
theorem tendsto_gradient_gradAvgIter_zero {J : E → ℝ} {L : ℝ≥0} {α : ℝ} {θ₀ : E}
    (hJ : ContDiff ℝ 1 J) (hLip : LipschitzWith L (∇ J))
    (hL : 0 < (L : ℝ)) (hα₀ : 0 < α) (hα : α ≤ 1 / (3 * (L : ℝ)))
    (hBdd : BddBelow (range (fun k ↦ J (gradAvgIter J α θ₀ k)))) :
    Tendsto (fun k ↦ ∇ J (gradAvgIter J α θ₀ k)) atTop (𝓝 0) := by
  have hLa := mul_le_one_third_of_le_one_div_three_mul hL hα
  have hlim := tendsto_gradAvgIter_ciInf hJ hLip hL hα₀.le hα hBdd
  have hlim_succ : Tendsto (fun k ↦ J (gradAvgIter J α θ₀ (k + 1))) atTop
      (𝓝 (⨅ k, J (gradAvgIter J α θ₀ k))) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun k ↦ J (gradAvgIter J α θ₀ k) - J (gradAvgIter J α θ₀ (k + 1)))
      atTop (𝓝 0) := by
    simpa only [sub_self] using hlim.sub hlim_succ
  have hsq : Tendsto (fun k ↦ ‖∇ J (gradAvgIter J α θ₀ k)‖ ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun k ↦ ((2 / 3 : ℝ) * α)⁻¹ *
          (J (gradAvgIter J α θ₀ k) - J (gradAvgIter J α θ₀ (k + 1))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hdiff.const_mul (((2 / 3 : ℝ) * α)⁻¹)
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hupper
    have hdesc := apply_gradAvgStep_sub_le hJ hLip hα₀.le hLa (gradAvgIter J α θ₀ k)
    have hpos : 0 < (2 / 3 : ℝ) * α := by positivity
    rw [inv_mul_eq_div, le_div_iff₀' hpos, gradAvgIter_succ]
    linarith
  have hnorm : Tendsto (fun k ↦ ‖∇ J (gradAvgIter J α θ₀ k)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end Papers.arxiv_2012_02387
