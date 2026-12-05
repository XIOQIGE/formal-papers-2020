module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Jiawei Wang, Qing Xu,
   Jianqiang Wang, Keqiang Li, "Mixed platoon control of automated and human-driven vehicles at
   a signalized intersection: dynamical analysis and optimal control", arXiv:2010.16105,
   https://arxiv.org/abs/2010.16105. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2010_16105.PlatoonModel
public import Papers.arxiv_2010_16105.PlatoonStateSpace
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open-Loop Lyapunov and Spectral Stability Analysis of $1 + n$ Mixed Platoons

This module formalizes under standard Lean axioms the open-loop Lyapunov, asymptotic, and
spectral stability theory of the linearized $1 + n$ mixed vehicle platoon:

1. **Lyapunov and asymptotic stability of autonomous ODEs and Euclidean linear flows**:
   general equilibrium stability predicates `IsLyapunovStableAt` and `IsAsymptoticallyStableAt` on
   any real normed space, unique matrix-exponential representation of $[0, \infty)$ trajectories
   on `EuclideanSpace ℝ ι` under `Matrix.toEuclideanCLM`, uniform flow-boundedness characterization
   `isLyapunovStableAt_toEuclideanCLM_zero_iff`, and the exact Hurwitz spectral equivalence
   `isAsymptoticallyStableAt_toEuclideanCLM_zero_iff`.
2. **Single-HDV car-following stability and harmonic-center sharpness**:
   `isHurwitzStable_blockA1_iff` and `isAsymptoticallyStableAt_blockA1_iff` ($\alpha_1 > 0$ and
   $\alpha_2 > 0$), together with Lyapunov stability for $\alpha_1 > 0, \alpha_2 \ge 0$ via the
   quadratic mechanical energy $\alpha_1 \tilde{d}^2 + \tilde{v}^2$ and the strict separation
   witness at $\alpha_2 = 0$ (`isLyapunovStableAt_and_not_isAsymptoticallyStableAt_blockA1_zero`).
3. **Exact block-triangular characteristic polynomials**:
   closed-form characteristic polynomials `charpoly_platoonMatrixA`,
   `charpoly_hdvSubsystemMatrixA`, `charpoly_reducedPlatoonMatrixA`, the $n = 1$ quartic expansion
   `charpoly_platoonMatrixA_one`, and complex root characterizations.
4. **Full-platoon double-integrator drift disproof, three sharp repaired stability theorems, and
   OVM corollaries**:
   - unconditional disproof `not_isLyapunovStableAt_platoonMatrixA` for every $n \in \mathbb{N}$
     and all $(\alpha_1, \alpha_2, \alpha_3) \in \mathbb{R}^3$ due to linear position drift
     $x_0(t) = \eta t$ in the leading-CAV Jordan block `blockC1`, instantiated explicitly on the
     calibrated empirical OVM equilibrium (`table2OVM_equilibrium_and_not_isLyapunovStableAt`);
   - **Repaired stability for the $2n$-state following-HDV subsystem**:
     `isHurwitzStable_hdvSubsystemMatrixA_iff` and
     `isAsymptoticallyStableAt_hdvSubsystemMatrixA_iff` ($\alpha_1 > 0 \wedge \alpha_2 > 0$ for
     $n \ge 1$, independent of $n$ and $\alpha_3$);
   - **Repaired spectral criterion for the full $(2n + 2)$-state platoon matrix**:
     `rootMultiplicity_zero_and_re_neg_platoonMatrixA_iff` (root multiplicity $2$ at $0$ and
     strictly negative real parts for all nonzero eigenvalues iff $\alpha_1 > 0 \wedge
     \alpha_2 > 0$);
   - **Repaired Lyapunov stability and semisimple exponential convergence for the $(2n + 1)$-state
     velocity-headway quotient**: explicit zero-eigenspace projection `reducedPlatoonProj`,
     `isLyapunovStableAt_reducedPlatoonMatrixA`,
     `not_isAsymptoticallyStableAt_reducedPlatoonMatrixA`, and exponential trajectory convergence
     `tendsto_reducedPlatoonTrajectory_proj`;
   - **OVM, calibrated empirical OVM, and stochastic OVM corollaries**:
     `isAsymptoticallyStableAt_ovm_hdvSubsystem_iff`,
     `isAsymptoticallyStableAt_table2OVM_hdvSubsystem`, and
     `isAsymptoticallyStableAt_table2StochasticOVM_hdvSubsystem`.

## Main declarations

- `Papers.arxiv_2010_16105.IsLyapunovStableAt`,
  `Papers.arxiv_2010_16105.IsAsymptoticallyStableAt`,
  `Papers.arxiv_2010_16105.eq_toLp_exp_smul_mulVec_of_hasDerivWithinAt`,
  `Papers.arxiv_2010_16105.isLyapunovStableAt_toEuclideanCLM_zero_iff`,
  `Papers.arxiv_2010_16105.isAsymptoticallyStableAt_toEuclideanCLM_zero_iff`.
- `Papers.arxiv_2010_16105.isHurwitzStable_blockA1_iff`,
  `Papers.arxiv_2010_16105.isAsymptoticallyStableAt_blockA1_iff`,
  `Papers.arxiv_2010_16105.isLyapunovStableAt_and_not_isAsymptoticallyStableAt_blockA1_zero`.
- `Papers.arxiv_2010_16105.charpoly_platoonMatrixA`,
  `Papers.arxiv_2010_16105.charpoly_platoonMatrixA_one`,
  `Papers.arxiv_2010_16105.charpoly_hdvSubsystemMatrixA`,
  `Papers.arxiv_2010_16105.charpoly_reducedPlatoonMatrixA`.
- `Papers.arxiv_2010_16105.not_isLyapunovStableAt_platoonMatrixA`,
  `Papers.arxiv_2010_16105.table2OVM_equilibrium_and_not_isLyapunovStableAt`,
  `Papers.arxiv_2010_16105.isHurwitzStable_hdvSubsystemMatrixA_iff`,
  `Papers.arxiv_2010_16105.isAsymptoticallyStableAt_hdvSubsystemMatrixA_iff`,
  `Papers.arxiv_2010_16105.rootMultiplicity_zero_and_re_neg_platoonMatrixA_iff`,
  `Papers.arxiv_2010_16105.reducedPlatoonProj`,
  `Papers.arxiv_2010_16105.isLyapunovStableAt_reducedPlatoonMatrixA`,
  `Papers.arxiv_2010_16105.tendsto_reducedPlatoonTrajectory_proj`,
  `Papers.arxiv_2010_16105.isAsymptoticallyStableAt_ovm_hdvSubsystem_iff`,
  `Papers.arxiv_2010_16105.isAsymptoticallyStableAt_table2OVM_hdvSubsystem`,
  `Papers.arxiv_2010_16105.isAsymptoticallyStableAt_table2StochasticOVM_hdvSubsystem`.

## Source correspondence

- `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`):
  - Section 3.1:
    - Definition 1: `IsLyapunovStableAt`
    - Line 422 (linearized asymptotic vs Hurwitz stability): `IsAsymptoticallyStableAt`,
      `isAsymptoticallyStableAt_toEuclideanCLM_zero_iff`
    - Lemma 1: `isHurwitzStable_blockA1_iff`,
      `isAsymptoticallyStableAt_blockA1_iff`
    - Theorem 1 and line 470:
      `not_isLyapunovStableAt_platoonMatrixA`, `isAsymptoticallyStableAt_hdvSubsystemMatrixA_iff`,
      `rootMultiplicity_zero_and_re_neg_platoonMatrixA_iff`,
      `isLyapunovStableAt_reducedPlatoonMatrixA`
    - Line 472 (OVM linearized stability condition $\kappa > 0, V_2 C_1 > 0$):
      `isAsymptoticallyStableAt_ovm_hdvSubsystem_iff`, `isLyapunovStableAt_ovm_reducedPlatoon`
  - Section 3.3, line 754 (Table 2 OVM parameter stability):
    `isAsymptoticallyStableAt_table2OVM_hdvSubsystem`, `isLyapunovStableAt_table2OVM_reducedPlatoon`
  - Section 4.4 (stochastic OVM with $\gamma \in [0.9, 1.1]$):
    `isAsymptoticallyStableAt_stochasticOVM_hdvSubsystem`,
    `isAsymptoticallyStableAt_table2StochasticOVM_hdvSubsystem`
  - Appendix A:
    `charpoly_platoonMatrixA`, `charpoly_platoonMatrixA_one`, `charpoly_hdvSubsystemMatrixA`,
    `charpoly_reducedPlatoonMatrixA`

## Formalization Notes

- **Section 3.1, Theorem 1 and line 470 (`arXiv:2010.16105`)**:
  Theorem 1 and line 470 state that under open-loop zero input $u(t) = 0$, the full $(2n + 2)$-state
  mixed platoon system $\dot{X}(t) = A X(t)$ is Lyapunov stable if and
  only if $\alpha_1 > 0, \alpha_2 > 0$. Because the top-left $2 \times 2$ leading-CAV block
  $C_1 = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ is a non-semisimple Jordan block at
  eigenvalue $0$, any nonzero initial CAV velocity perturbation $X_1(0) = \eta \neq 0$ produces
  unbounded linear position drift $X_0(t) = X_0(0) + \eta t$, refuting Lyapunov stability of
  `platoonMatrixA n α₁ α₂ α₃` for every $n \in \mathbb{N}$ and all $\alpha_1, \alpha_2, \alpha_3$
  (`not_isLyapunovStableAt_platoonMatrixA`, instantiated on the calibrated Table 2 OVM equilibrium
  in `table2OVM_equilibrium_and_not_isLyapunovStableAt`). For $n \ge 1$, both asymptotic stability
  of the $2n$-state HDV error subsystem and the nonzero Hurwitz spectral criterion on
  `platoonMatrixA` hold if and only if $\alpha_1 > 0 \wedge \alpha_2 > 0$, while for all
  $n \in \mathbb{N}$ the $(2n + 1)$-state velocity-headway quotient `reducedPlatoonMatrixA`
  dropping the cyclic coordinate $x_0$ is Lyapunov stable whenever $\alpha_1 > 0$ and $\alpha_2 > 0$
  (Section 4 below). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2010_16105

open Filter Polynomial
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Lyapunov stability, asymptotic stability, and Euclidean linear systems -/

/-- Lyapunov stability of an equilibrium $x_e \in E$ for the autonomous system $\dot{x} = f(x)$ on
$[0, \infty)$: $f(x_e) = 0$ and for every $\varepsilon > 0$ there exists $\delta > 0$ such that
every $[0, \infty)$ trajectory with $\|x(0) - x_e\| < \delta$ satisfies $\|x(t) - x_e\| <
\varepsilon$ for all $t \ge 0$. -/
def IsLyapunovStableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x_e : E) : Prop :=
  f x_e = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
    (∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
    ‖x 0 - x_e‖ < δ → ∀ t ≥ 0, ‖x t - x_e‖ < ε

/-- Definitional unfolding of `IsLyapunovStableAt`. -/
theorem isLyapunovStableAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x_e : E) :
    IsLyapunovStableAt f x_e =
      (f x_e = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
        (∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x_e‖ < δ → ∀ t ≥ 0, ‖x t - x_e‖ < ε) := by rfl

@[simp, grind =]
theorem isLyapunovStableAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x_e : E) :
    IsLyapunovStableAt f x_e ↔
      f x_e = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
        (∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x_e‖ < δ → ∀ t ≥ 0, ‖x t - x_e‖ < ε := by rfl

/-- Specialization of `IsLyapunovStableAt` at the origin $x_e = 0$. -/
theorem isLyapunovStableAt_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) :
    IsLyapunovStableAt f 0 ↔
      f 0 = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
        (∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε := by
  simp

/-- Asymptotic stability of an equilibrium $x_e \in E$ for $\dot{x} = f(x)$ on $[0, \infty)$:
$x_e$ is Lyapunov stable and admits an attraction radius $\delta_0 > 0$ within which every
$[0, \infty)$ trajectory converges to $x_e$ as $t \to +\infty$. -/
def IsAsymptoticallyStableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x_e : E) : Prop :=
  IsLyapunovStableAt f x_e ∧ ∃ δ₀ > 0, ∀ x : ℝ → E,
    (∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
    ‖x 0 - x_e‖ < δ₀ → Tendsto x atTop (𝓝 x_e)

/-- Definitional unfolding of `IsAsymptoticallyStableAt`. -/
theorem isAsymptoticallyStableAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x_e : E) :
    IsAsymptoticallyStableAt f x_e =
      (IsLyapunovStableAt f x_e ∧ ∃ δ₀ > 0, ∀ x : ℝ → E,
        (∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x_e‖ < δ₀ → Tendsto x atTop (𝓝 x_e)) := by rfl

@[simp, grind =]
theorem isAsymptoticallyStableAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x_e : E) :
    IsAsymptoticallyStableAt f x_e ↔
      IsLyapunovStableAt f x_e ∧ ∃ δ₀ > 0, ∀ x : ℝ → E,
        (∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x_e‖ < δ₀ → Tendsto x atTop (𝓝 x_e) := by rfl

/-- Asymptotic stability implies Lyapunov stability. -/
theorem IsAsymptoticallyStableAt.isLyapunovStableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x_e : E} (h : IsAsymptoticallyStableAt f x_e) :
    IsLyapunovStableAt f x_e :=
  h.1

/-- Specialization of `IsAsymptoticallyStableAt` at the origin $x_e = 0$. -/
theorem isAsymptoticallyStableAt_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) :
    IsAsymptoticallyStableAt f 0 ↔
      IsLyapunovStableAt f 0 ∧ ∃ δ₀ > 0, ∀ x : ℝ → E,
        (∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0‖ < δ₀ → Tendsto x atTop (𝓝 0) := by
  simp [sub_zero]

private noncomputable def toEuclideanSpaceCLM (ι : Type*) [Fintype ι] :
    (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.toContinuousLinearMap

private noncomputable def ofEuclideanSpaceCLM (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.toContinuousLinearMap

@[simp]
private lemma toEuclideanSpaceCLM_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    toEuclideanSpaceCLM ι v = WithLp.toLp 2 v := rfl

@[simp]
private lemma ofEuclideanSpaceCLM_apply {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ofEuclideanSpaceCLM ι x = x.ofLp := rfl

private lemma norm_ofLp_le {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x.ofLp‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ PiLp.norm_apply_le x i

private lemma norm_toLp_le_card_add_one_mul {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ≤ (1 + Fintype.card ι : ℝ) * ‖v‖ := by
  have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 ≤
      ((1 + Fintype.card ι : ℝ) * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : ι, ‖v i‖ ^ 2 ≤ ∑ _i : ι, ‖v‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    have hcard : (Fintype.card ι : ℝ) ≤ (1 + Fintype.card ι : ℝ) ^ 2 := by
      have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      nlinarith
    calc
      ∑ i : ι, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι) i‖ ^ 2
        = ∑ i : ι, ‖v i‖ ^ 2 := rfl
      _ ≤ ∑ _i : ι, ‖v‖ ^ 2 := hsum
      _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp
      _ ≤ (1 + Fintype.card ι : ℝ) ^ 2 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ((1 + Fintype.card ι : ℝ) * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma hasDerivAt_exp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ v)
      (M *ᵥ (NormedSpace.exp (t • M) *ᵥ v)) t := by
  simpa only [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec M v t

/-- Global time derivative of the matrix-exponential trajectory
$t \mapsto \mathrm{toLp}_2(e^{t M} x_0)$ on `EuclideanSpace ℝ ι`. -/
theorem hasDerivAt_toLp_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (NormedSpace.exp (s • M) *ᵥ x₀.ofLp))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M
        (WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ x₀.ofLp))) t := by
  have hd := (toEuclideanSpaceCLM ι).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_mulVec M x₀.ofLp t)
  simpa only [Function.comp_def, toEuclideanSpaceCLM_apply, Matrix.toEuclideanCLM_toLp] using hd

/-- Half-line derivative within $[0, \infty)$ of the matrix-exponential trajectory on
`EuclideanSpace ℝ ι`. -/
theorem hasDerivWithinAt_toLp_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ WithLp.toLp 2 (NormedSpace.exp (s • M) *ᵥ x₀.ofLp))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M
        (WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ x₀.ofLp))) (Set.Ici 0) t :=
  (hasDerivAt_toLp_exp_smul_mulVec M x₀ t).hasDerivWithinAt

/-- Unique matrix-exponential representation of $[0, \infty)$ linear trajectories on
`EuclideanSpace ℝ ι`: every solution of $\dot{x}(t) = M x(t)$ within $[0, \infty)$ satisfies
$x(t) = \mathrm{toLp}_2(e^{t M} x(0))$ for all $t \ge 0$. -/
theorem eq_toLp_exp_smul_mulVec_of_hasDerivWithinAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {x : ℝ → EuclideanSpace ℝ ι}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ (x 0).ofLp) := by
  let v : ℝ → ι → ℝ := fun s ↦ (x s).ofLp
  have hv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt v (M *ᵥ v s) (Set.Ici 0) s := fun s hs ↦ by
    have hd := (ofEuclideanSpaceCLM ι).hasFDerivAt.comp_hasDerivWithinAt s (hx s hs)
    simpa only [Function.comp_def, ofEuclideanSpaceCLM_apply, Matrix.ofLp_toEuclideanCLM] using hd
  let g : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((-s) • M) *ᵥ v s
  have hg_coord : ∀ (i : ι) (s : ℝ), 0 ≤ s →
      HasDerivWithinAt (fun τ ↦ g τ i) 0 (Set.Ici 0) s := by
    intro i s hs
    let proj_ij (j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
      ({ toFun := fun N ↦ N i j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hexp_s : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M))
        (-(NormedSpace.exp ((-s) • M) * M)) s := by
      have h1 := (hasDerivAt_exp_smul_const M (-s)).scomp s (hasDerivAt_neg s)
      simpa only [Function.comp_def, neg_one_smul] using h1
    have hexp_ij : ∀ j : ι, HasDerivWithinAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M) i j)
        (-((NormedSpace.exp ((-s) • M) * M) i j)) (Set.Ici 0) s := fun j ↦ by
      have h := (proj_ij j).hasFDerivAt.comp_hasDerivAt s hexp_s
      exact (h.congr_deriv rfl).hasDerivWithinAt
    have hv_j : ∀ j : ι, HasDerivWithinAt (fun τ ↦ v τ j) ((M *ᵥ v s) j) (Set.Ici 0) s :=
      fun j ↦ hasDerivWithinAt_pi.mp (hv s hs) j
    have hsum : HasDerivWithinAt
        (fun τ : ℝ ↦ ∑ j : ι, NormedSpace.exp ((-τ) • M) i j * v τ j)
        (∑ j : ι, (-((NormedSpace.exp ((-s) • M) * M) i j) * v s j +
          NormedSpace.exp ((-s) • M) i j * (M *ᵥ v s) j)) (Set.Ici 0) s :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (hexp_ij j).fun_mul (hv_j j)
    refine hsum.congr_deriv ?_
    have hmul : ((NormedSpace.exp ((-s) • M) * M) *ᵥ v s) i =
        (NormedSpace.exp ((-s) • M) *ᵥ (M *ᵥ v s)) i := by
      rw [Matrix.mulVec_mulVec]
    simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
    change -(((NormedSpace.exp ((-s) • M) * M) *ᵥ v s) i) +
      (NormedSpace.exp ((-s) • M) *ᵥ (M *ᵥ v s)) i = 0
    rw [hmul, neg_add_cancel]
  have hgt : g t = v 0 := by
    ext i
    have hconst := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := fun τ ↦ g τ i)
      (fun s hs ↦ (hg_coord i s hs.1).continuousWithinAt.mono (fun _ hu ↦ hu.1))
      (fun s hs ↦ (hg_coord i s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
      t ⟨ht, le_rfl⟩
    simpa only [g, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using hconst
  have hexp_inv : NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • M) ((-t) • M)
      (((Commute.refl M).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hvt : v t = NormedSpace.exp (t • M) *ᵥ v 0 := by
    rw [← hgt]
    dsimp only [g]
    rw [Matrix.mulVec_mulVec, hexp_inv, Matrix.one_mulVec]
  exact (WithLp.ofLp_injective 2) hvt

/-- Uniform flow-boundedness characterization of linear Lyapunov stability on `EuclideanSpace ℝ ι`:
`Matrix.toEuclideanCLM M` is Lyapunov stable at $0$ if and only if there exists $C > 0$ bounding
$\|\mathrm{toLp}_2(e^{t M} x_0)\| \le C \|x_0\|$ for all $t \ge 0$ and all $x_0$. -/
theorem isLyapunovStableAt_toEuclideanCLM_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    IsLyapunovStableAt (Matrix.toEuclideanCLM (𝕜 := ℝ) M) 0 ↔
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x₀ : EuclideanSpace ℝ ι,
        ‖(WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ x₀.ofLp) : EuclideanSpace ℝ ι)‖ ≤
          C * ‖x₀‖ := by
  rw [isLyapunovStableAt_zero_iff]
  constructor
  · rintro ⟨_, hstab⟩
    obtain ⟨δ, hδ, hball⟩ := hstab 1 zero_lt_one
    refine ⟨2 / δ, by positivity, fun t ht x₀ ↦ ?_⟩
    by_cases hx0 : ‖x₀‖ = 0
    · have h0 : x₀ = 0 := norm_eq_zero.mp hx0
      subst h0
      simp
    · have hx_pos : 0 < ‖x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      let c : ℝ := (δ / 2) / ‖x₀‖
      have hc_pos : 0 < c := by positivity
      let y₀ : EuclideanSpace ℝ ι := c • x₀
      have hy₀_norm : ‖y₀‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        dsimp only [c]
        rw [div_mul_cancel₀ _ hx0]
        linarith
      let y : ℝ → EuclideanSpace ℝ ι :=
        fun s ↦ WithLp.toLp 2 (NormedSpace.exp (s • M) *ᵥ y₀.ofLp)
      have hy_sol : ∀ s ≥ 0, HasDerivWithinAt y
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M (y s)) (Set.Ici 0) s :=
        fun s _ ↦ hasDerivWithinAt_toLp_exp_smul_mulVec M y₀ s
      have hy0_eq : y 0 = y₀ := by simp [y]
      have hlt : ‖y t‖ < 1 := hball y hy_sol (by rwa [hy0_eq]) t ht
      have hy_smul : y t = c • WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ x₀.ofLp) := by
        ext i
        simp [y, y₀, Matrix.mulVec_smul]
      rw [hy_smul, norm_smul, Real.norm_of_nonneg hc_pos.le] at hlt
      have hle :
          ‖(WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ x₀.ofLp) : EuclideanSpace ℝ ι)‖ * c ≤ 1 :=
        by linarith
      have hinv : (2 / δ) * ‖x₀‖ = 1 / c := by
        dsimp only [c]
        field_simp [hδ.ne', hx0]
      rw [hinv]
      exact (le_div_iff₀ hc_pos).mpr hle
  · rintro ⟨C, hC, hbound⟩
    refine ⟨map_zero _, fun ε hε ↦ ⟨ε / C, div_pos hε hC, fun x hx hx0 t ht ↦ ?_⟩⟩
    rw [eq_toLp_exp_smul_mulVec_of_hasDerivWithinAt M hx ht]
    calc
      ‖(WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ (x 0).ofLp) : EuclideanSpace ℝ ι)‖
        ≤ C * ‖x 0‖ := hbound t ht (x 0)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hx0 hC
      _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Uniform Euclidean exponential decay for Hurwitz-stable matrices: if `M.IsHurwitzStable`, there
exist $K > 0$ and $\alpha > 0$ such that every $[0, \infty)$ solution of $\dot{x} = M x$ on
`EuclideanSpace ℝ ι` satisfies $\|x(t)\| \le K e^{-\alpha t} \|x(0)\|$ for all $t \ge 0$. -/
theorem exists_euclidean_exp_decay_of_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ x : ℝ → EuclideanSpace ℝ ι,
      (∀ t ≥ 0, HasDerivWithinAt x (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x t)) (Set.Ici 0) t) →
      ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖ := by
  obtain ⟨K₀, α, hK₀, hα, hdecay⟩ := hM.exists_exp_decay
  let C_ι : ℝ := 1 + Fintype.card ι
  have hC_pos : 0 < C_ι := by positivity
  refine ⟨C_ι * K₀, α, mul_pos hC_pos hK₀, hα, fun x hx t ht ↦ ?_⟩
  rw [eq_toLp_exp_smul_mulVec_of_hasDerivWithinAt M hx ht]
  let e : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp (s • M) *ᵥ (x 0).ofLp
  have he : ∀ s : ℝ, HasDerivAt e (M *ᵥ e s) s :=
    fun s ↦ hasDerivAt_exp_mulVec M (x 0).ofLp s
  have he0 : e 0 = (x 0).ofLp := by simp [e]
  have h1 : ‖(WithLp.toLp 2 (e t) : EuclideanSpace ℝ ι)‖ ≤ C_ι * ‖e t‖ :=
    norm_toLp_le_card_add_one_mul (e t)
  have h2 : ‖e t‖ ≤ K₀ * Real.exp (-α * t) * ‖(x 0).ofLp‖ := by
    simpa only [he0] using hdecay t ht e he
  have h3 : ‖(x 0).ofLp‖ ≤ ‖x 0‖ := norm_ofLp_le (x 0)
  calc
    ‖(WithLp.toLp 2 (e t) : EuclideanSpace ℝ ι)‖
      ≤ C_ι * ‖e t‖ := h1
    _ ≤ C_ι * (K₀ * Real.exp (-α * t) * ‖(x 0).ofLp‖) :=
      mul_le_mul_of_nonneg_left h2 hC_pos.le
    _ ≤ C_ι * (K₀ * Real.exp (-α * t) * ‖x 0‖) := by
      gcongr
    _ = (C_ι * K₀) * Real.exp (-α * t) * ‖x 0‖ := by ring

private lemma real_imag_eigen_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    {μ : ℂ} {w : ι → ℂ} (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w) :
    M *ᵥ (fun i ↦ (w i).re) = μ.re • (fun i ↦ (w i).re) - μ.im • (fun i ↦ (w i).im) ∧
      M *ᵥ (fun i ↦ (w i).im) = μ.im • (fun i ↦ (w i).re) + μ.re • (fun i ↦ (w i).im) := by
  constructor <;> ext i
  · have hre := congrArg Complex.re (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Pi.sub_apply] at hre ⊢
    exact hre
  · have him := congrArg Complex.im (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢
    linarith

private lemma exists_oscillating_pair_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hMv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ z y : ℝ → EuclideanSpace ℝ ι,
      (∀ t ≥ 0, HasDerivWithinAt z (Matrix.toEuclideanCLM (𝕜 := ℝ) M (z t)) (Set.Ici 0) t) ∧
      (∀ t ≥ 0, HasDerivWithinAt y (Matrix.toEuclideanCLM (𝕜 := ℝ) M (y t)) (Set.Ici 0) t) ∧
      ‖z 0‖ < δ₀ ∧ ‖y 0‖ < δ₀ ∧
      ∀ t : ℝ, ‖z t‖ ^ 2 + ‖y t‖ ^ 2 = Real.exp (μ.re * t) ^ 2 * (δ₀ / 2) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  let S : ℝ := ∑ i : ι, ((v i).re ^ 2 + (v i).im ^ 2)
  have hS_pos : 0 < S := by
    have hi₀_pos : 0 < (v i₀).re ^ 2 + (v i₀).im ^ 2 := by
      have hnsq : 0 < Complex.normSq (v i₀) := Complex.normSq_pos.mpr hi₀
      rw [Complex.normSq_apply] at hnsq
      linarith
    exact lt_of_lt_of_le hi₀_pos
      (Finset.single_le_sum (f := fun i : ι ↦ (v i).re ^ 2 + (v i).im ^ 2)
        (fun i _ ↦ by positivity) (Finset.mem_univ i₀))
  let r : ℝ := (δ₀ / 2) / Real.sqrt S
  let w : ι → ℂ := (r : ℂ) • v
  have hMw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w := by
    dsimp only [w]
    rw [Matrix.mulVec_smul, hMv, smul_comm]
  obtain ⟨hMu, hMq⟩ := real_imag_eigen_mulVec hMw
  let u : ι → ℝ := fun i ↦ (w i).re
  let q : ι → ℝ := fun i ↦ (w i).im
  have huq_sum : ∑ i : ι, (u i ^ 2 + q i ^ 2) = (δ₀ / 2) ^ 2 := by
    have hterm : ∀ i : ι, u i ^ 2 + q i ^ 2 = r ^ 2 * ((v i).re ^ 2 + (v i).im ^ 2) := fun i ↦ by
      simp only [u, q, w, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change r ^ 2 * S = (δ₀ / 2) ^ 2
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt hS_pos.le, div_mul_cancel₀ _ hS_pos.ne']
  let zv : ℝ → ι → ℝ := fun t i ↦
    Real.exp (μ.re * t) * (Real.cos (μ.im * t) * u i - Real.sin (μ.im * t) * q i)
  let yv : ℝ → ι → ℝ := fun t i ↦
    Real.exp (μ.re * t) * (Real.sin (μ.im * t) * u i + Real.cos (μ.im * t) * q i)
  let z : ℝ → EuclideanSpace ℝ ι := fun t ↦ WithLp.toLp 2 (zv t)
  let y : ℝ → EuclideanSpace ℝ ι := fun t ↦ WithLp.toLp 2 (yv t)
  have hzv_deriv : ∀ t : ℝ, HasDerivAt zv (M *ᵥ zv t) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro i
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ.re * s))
        (Real.exp (μ.re * t) * μ.re) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ.re).exp
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (μ.im * s))
        (-Real.sin (μ.im * t) * μ.im) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ.im).cos
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (μ.im * s))
        (Real.cos (μ.im * t) * μ.im) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ.im).sin
    have htrig := ((hcos.mul_const (u i)).sub (hsin.mul_const (q i)))
    refine (hexp.fun_mul htrig).congr_deriv ?_
    have hMzv : M *ᵥ zv t = Real.exp (μ.re * t) • (Real.cos (μ.im * t) • (M *ᵥ u) -
        Real.sin (μ.im * t) • (M *ᵥ q)) := by
      have hlin : zv t = Real.exp (μ.re * t) • (Real.cos (μ.im * t) • u -
          Real.sin (μ.im * t) • q) := by ext j; simp [zv]
      rw [hlin, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hcoord := congrFun hMzv i
    rw [hMu, hMq] at hcoord
    simp only [u, q, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hcoord ⊢
    rw [hcoord]; ring
  have hyv_deriv : ∀ t : ℝ, HasDerivAt yv (M *ᵥ yv t) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro i
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ.re * s))
        (Real.exp (μ.re * t) * μ.re) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ.re).exp
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (μ.im * s))
        (-Real.sin (μ.im * t) * μ.im) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ.im).cos
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (μ.im * s))
        (Real.cos (μ.im * t) * μ.im) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ.im).sin
    have htrig := ((hsin.mul_const (u i)).add (hcos.mul_const (q i)))
    refine (hexp.fun_mul htrig).congr_deriv ?_
    have hMyv : M *ᵥ yv t = Real.exp (μ.re * t) • (Real.sin (μ.im * t) • (M *ᵥ u) +
        Real.cos (μ.im * t) • (M *ᵥ q)) := by
      have hlin : yv t = Real.exp (μ.re * t) • (Real.sin (μ.im * t) • u +
          Real.cos (μ.im * t) • q) := by ext j; simp [yv]
      rw [hlin, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hcoord := congrFun hMyv i
    rw [hMu, hMq] at hcoord
    simp only [u, q, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hcoord ⊢
    rw [hcoord]; ring
  have hnorm_sum : ∀ t : ℝ, ‖z t‖ ^ 2 + ‖y t‖ ^ 2 = Real.exp (μ.re * t) ^ 2 * (δ₀ / 2) ^ 2 := by
    intro t
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
    have hpt : ∀ i : ι, ‖(z t).ofLp i‖ ^ 2 + ‖(y t).ofLp i‖ ^ 2 =
        Real.exp (μ.re * t) ^ 2 * (u i ^ 2 + q i ^ 2) := fun i ↦ by
      simp only [z, y, Real.norm_eq_abs, sq_abs]; dsimp only [zv, yv]
      linear_combination (Real.exp (μ.re * t)) ^ 2 * (u i ^ 2 + q i ^ 2) *
        Real.cos_sq_add_sin_sq (μ.im * t)
    simp_rw [hpt, ← Finset.mul_sum, huq_sum]
  have h0_sum : ‖z 0‖ ^ 2 + ‖y 0‖ ^ 2 = (δ₀ / 2) ^ 2 := by simpa using hnorm_sum 0
  refine ⟨z, y, fun t _ ↦ ?_, fun t _ ↦ ?_, ?_, ?_, hnorm_sum⟩
  · have hd := (toEuclideanSpaceCLM ι).hasFDerivAt.comp_hasDerivAt t (hzv_deriv t)
    exact (by simpa only [Function.comp_def, toEuclideanSpaceCLM_apply,
      Matrix.toEuclideanCLM_toLp, z] using hd : HasDerivAt z _ t).hasDerivWithinAt
  · have hd := (toEuclideanSpaceCLM ι).hasFDerivAt.comp_hasDerivAt t (hyv_deriv t)
    exact (by simpa only [Function.comp_def, toEuclideanSpaceCLM_apply,
      Matrix.toEuclideanCLM_toLp, y] using hd : HasDerivAt y _ t).hasDerivWithinAt
  · have hsq : ‖z 0‖ ^ 2 < δ₀ ^ 2 := by nlinarith [sq_nonneg ‖y 0‖, hδ₀]
    nlinarith [norm_nonneg (z 0)]
  · have hsq : ‖y 0‖ ^ 2 < δ₀ ^ 2 := by nlinarith [sq_nonneg ‖z 0‖, hδ₀]
    nlinarith [norm_nonneg (y 0)]

/-- Exact spectral characterization of linear asymptotic stability on `EuclideanSpace ℝ ι`:
the linear system $\dot{x} = M x$ is asymptotically stable at $0$ if and only if all complex
eigenvalues of $M$ have strictly negative real part (`M.IsHurwitzStable`). -/
theorem isAsymptoticallyStableAt_toEuclideanCLM_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    IsAsymptoticallyStableAt (Matrix.toEuclideanCLM (𝕜 := ℝ) M) 0 ↔ M.IsHurwitzStable := by
  constructor
  · intro hasymp
    rw [isAsymptoticallyStableAt_zero_iff] at hasymp
    obtain ⟨_, δ₀, hδ₀, hattr⟩ := hasymp
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro μ v hv hMv
    by_contra hnot
    have hre : 0 ≤ μ.re := not_lt.mp hnot
    obtain ⟨z, y, hz_sol, hy_sol, hz0_lt, hy0_lt, hnorm_sum⟩ :=
      exists_oscillating_pair_of_eigenvector hv hMv hδ₀
    have hsum_lim : Tendsto (fun t : ℝ ↦ ‖z t‖ ^ 2 + ‖y t‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hattr z hz_sol hz0_lt).norm.pow 2).add ((hattr y hy_sol hy0_lt).norm.pow 2)
    have hge : ∀ᶠ t : ℝ in atTop, (δ₀ / 2) ^ 2 ≤ ‖z t‖ ^ 2 + ‖y t‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hnorm_sum t]
      have hexp_ge : 1 ≤ Real.exp (μ.re * t) := Real.one_le_exp (mul_nonneg hre ht)
      have hexp_sq : 1 ≤ Real.exp (μ.re * t) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (δ₀ / 2)]
    have hle_zero : (δ₀ / 2) ^ 2 ≤ 0 := ge_of_tendsto hsum_lim hge
    linarith [sq_pos_of_pos (half_pos hδ₀)]
  · intro hM
    obtain ⟨K, α, hK, hα, hdecay⟩ := exists_euclidean_exp_decay_of_isHurwitzStable hM
    rw [isAsymptoticallyStableAt_zero_iff]
    refine ⟨?_, 1, zero_lt_one, fun x hx _ ↦ ?_⟩
    · rw [isLyapunovStableAt_zero_iff]
      refine ⟨map_zero _, fun ε hε ↦ ⟨ε / K, div_pos hε hK, fun x hx hx0 t ht ↦ ?_⟩⟩
      have hexp_le : Real.exp (-α * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc
        ‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖ := hdecay x hx t ht
        _ ≤ K * 1 * ‖x 0‖ := by gcongr
        _ < K * 1 * (ε / K) := by gcongr
        _ = ε := by field_simp [hK.ne']
    · refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0‖) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact hdecay x hx t ht
      · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp harg
        simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0‖

/-! ### 2. Single-HDV car-following stability and harmonic-center sharpness -/

/-- Single-HDV Hurwitz stability criterion: the $2 \times 2$ linearized car-following block
`blockA1 α₁ α₂` is Hurwitz stable if and only if $\alpha_1 > 0$ and $\alpha_2 > 0$. -/
theorem isHurwitzStable_blockA1_iff (α₁ α₂ : ℝ) :
    (blockA1 α₁ α₂).IsHurwitzStable ↔ 0 < α₁ ∧ 0 < α₂ := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_blockA1, det_blockA1, neg_lt_zero, and_comm]

/-- Single-HDV asymptotic stability criterion on `EuclideanSpace ℝ (Fin 2)`: the linearized
car-following system $\dot{z} = A_1 z$ is asymptotically stable at $0$ if and only if
$\alpha_1 > 0$ and $\alpha_2 > 0$. -/
theorem isAsymptoticallyStableAt_blockA1_iff (α₁ α₂ : ℝ) :
    IsAsymptoticallyStableAt (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA1 α₁ α₂)) 0 ↔
      0 < α₁ ∧ 0 < α₂ := by
  rw [isAsymptoticallyStableAt_toEuclideanCLM_zero_iff, isHurwitzStable_blockA1_iff]

/-- Whenever $\alpha_1 > 0$ and $\alpha_2 \ge 0$, the quadratic energy
$E(\tilde{d}, \tilde{v}) = \alpha_1 \tilde{d}^2 + \tilde{v}^2$ is nonincreasing along trajectories
of `blockA1 α₁ α₂`, rendering `blockA1 α₁ α₂` Lyapunov stable at $0$. -/
theorem isLyapunovStableAt_blockA1_of_pos_of_nonneg {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) :
    IsLyapunovStableAt (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA1 α₁ α₂)) 0 := by
  let m : ℝ := min α₁ 1
  let M : ℝ := max α₁ 1
  have hm_pos : 0 < m := lt_min hα₁ zero_lt_one
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right α₁ 1)
  let C : ℝ := Real.sqrt (M / m)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos hM_pos hm_pos)
  rw [isLyapunovStableAt_toEuclideanCLM_zero_iff]
  refine ⟨C, hC_pos, fun t ht x₀ ↦ ?_⟩
  let v : ℝ → Fin 2 → ℝ := fun s ↦ NormedSpace.exp (s • blockA1 α₁ α₂) *ᵥ x₀.ofLp
  have hv : ∀ s : ℝ, HasDerivAt v (blockA1 α₁ α₂ *ᵥ v s) s :=
    fun s ↦ hasDerivAt_exp_mulVec (blockA1 α₁ α₂) x₀.ofLp s
  let E : ℝ → ℝ := fun s ↦ α₁ * (v s 0 * v s 0) + v s 1 * v s 1
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (-2 * α₂ * (v s 1) ^ 2) s := by
    intro s
    have hv0 : HasDerivAt (fun τ ↦ v τ 0) (-v s 1) s := by
      have h0 := hasDerivAt_pi.mp (hv s) 0
      have hmul0 : (blockA1 α₁ α₂ *ᵥ v s) 0 = -v s 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rwa [hmul0] at h0
    have hv1 : HasDerivAt (fun τ ↦ v τ 1) (α₁ * v s 0 - α₂ * v s 1) s := by
      have h1 := hasDerivAt_pi.mp (hv s) 1
      have hmul1 : (blockA1 α₁ α₂ *ᵥ v s) 1 = α₁ * v s 0 - α₂ * v s 1 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, blockA1_one_zero, blockA1_one_one]
        ring
      rwa [hmul1] at h1
    refine (((hv0.fun_mul hv0).const_mul α₁).add (hv1.fun_mul hv1)).congr_deriv ?_
    ring
  have hE_anti : Antitone E :=
    antitone_of_hasDerivAt_nonpos hE_deriv fun s ↦ by
      change -2 * α₂ * (v s 1) ^ 2 ≤ 0
      nlinarith [sq_nonneg (v s 1)]
  have hE_le : E t ≤ E 0 := hE_anti ht
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (v t)
  have hv0_eq : v 0 = x₀.ofLp := by simp [v]
  have hlo : m * ‖y‖ ^ 2 ≤ E t := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hm1 : m ≤ α₁ := min_le_left α₁ 1
    have hm2 : m ≤ 1 := min_le_right α₁ 1
    simp only [y, Real.norm_eq_abs, sq_abs, E]
    nlinarith [sq_nonneg (v t 0), sq_nonneg (v t 1)]
  have hhi : E 0 ≤ M * ‖x₀‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hM1 : α₁ ≤ M := le_max_left α₁ 1
    have hM2 : 1 ≤ M := le_max_right α₁ 1
    simp only [E, hv0_eq, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x₀.ofLp 0), sq_nonneg (x₀.ofLp 1)]
  have hnorm_sq : ‖y‖ ^ 2 ≤ (C * ‖x₀‖) ^ 2 := by
    rw [mul_pow]
    have hC_sq : C ^ 2 = M / m := Real.sq_sqrt (div_pos hM_pos hm_pos).le
    rw [hC_sq, div_mul_eq_mul_div, le_div_iff₀' hm_pos]
    exact hlo.trans (hE_le.trans hhi)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))).mp hnorm_sq

/-- Undamped harmonic-center separation on `blockA1 α₁ 0`: for every $\alpha_1 > 0$ and
$\alpha_2 = 0$, the single-HDV linear system is Lyapunov stable at $0$ yet fails to be
asymptotically stable at $0$. -/
theorem isLyapunovStableAt_and_not_isAsymptoticallyStableAt_blockA1_zero {α₁ : ℝ}
    (hα₁ : 0 < α₁) :
    IsLyapunovStableAt (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA1 α₁ 0)) 0 ∧
      ¬ IsAsymptoticallyStableAt (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA1 α₁ 0)) 0 := by
  refine ⟨isLyapunovStableAt_blockA1_of_pos_of_nonneg hα₁ le_rfl, ?_⟩
  rw [isAsymptoticallyStableAt_blockA1_iff]
  rintro ⟨_, h0⟩
  exact lt_irrefl 0 h0

/-! ### 3. Exact block-triangular characteristic polynomials -/

/-- Exact characteristic polynomial of the $(2n + 2) \times (2n + 2)$ full mixed-platoon state
matrix: $\det(\lambda I - A) = \lambda^2 (\lambda^2 + \alpha_2 \lambda + \alpha_1)^n$. -/
theorem charpoly_platoonMatrixA (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    (platoonMatrixA n α₁ α₂ α₃).charpoly =
      X ^ 2 * (X ^ 2 + C α₂ * X + C α₁) ^ n := by
  induction n with
  | zero =>
    rw [platoonMatrixA_zero, charpoly_blockC1, pow_zero, mul_one]
  | succ k ih =>
    rw [← reindex_platoonStepEquiv_fromBlocks, Matrix.charpoly_reindex,
      Matrix.charpoly_fromBlocks_zero₁₂, ih, charpoly_blockA1,
      pow_succ (X ^ 2 + C α₂ * X + C α₁) k, mul_assoc]

/-- Quartic characteristic polynomial $\lambda^4 + \alpha_2 \lambda^3 + \alpha_1 \lambda^2$ of the
$1 + 1$ mixed platoon ($n = 1$). -/
theorem charpoly_platoonMatrixA_one (α₁ α₂ α₃ : ℝ) :
    (platoonMatrixA 1 α₁ α₂ α₃).charpoly =
      X ^ 4 + C α₂ * X ^ 3 + C α₁ * X ^ 2 := by
  rw [charpoly_platoonMatrixA, pow_one]
  ring

/-- Exact characteristic polynomial of the $2n \times 2n$ following-HDV subsystem matrix:
$\det(\lambda I - A_{\mathrm{HDV}}) = (\lambda^2 + \alpha_2 \lambda + \alpha_1)^n$. -/
theorem charpoly_hdvSubsystemMatrixA (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    (hdvSubsystemMatrixA n α₁ α₂ α₃).charpoly =
      (X ^ 2 + C α₂ * X + C α₁) ^ n := by
  induction n with
  | zero =>
    have : IsEmpty (Fin (2 * 0)) := by simp
    rw [pow_zero, Matrix.charpoly, Matrix.det_isEmpty]
  | succ k ih =>
    rw [← reindex_hdvStepEquiv_fromBlocks, Matrix.charpoly_reindex,
      Matrix.charpoly_fromBlocks_zero₁₂, ih, charpoly_blockA1,
      pow_succ (X ^ 2 + C α₂ * X + C α₁) k]

/-- Exact characteristic polynomial of the $(2n + 1) \times (2n + 1)$ velocity-headway reduced
platoon matrix:
$\det(\lambda I - A_{\mathrm{red}}) = \lambda (\lambda^2 + \alpha_2 \lambda + \alpha_1)^n$. -/
theorem charpoly_reducedPlatoonMatrixA (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    (reducedPlatoonMatrixA n α₁ α₂ α₃).charpoly =
      X * (X ^ 2 + C α₂ * X + C α₁) ^ n := by
  have hzero1 : (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X := by
    rw [Matrix.charpoly, Matrix.det_fin_one]
    simp [Matrix.charmatrix]
  rw [← reindex_reducedSplitEquiv_fromBlocks, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, hzero1, charpoly_hdvSubsystemMatrixA]

/-- Complex root characterization of `(platoonMatrixA n α₁ α₂ α₃).charpoly` for $n \ge 1$. -/
theorem aeval_charpoly_platoonMatrixA_eq_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (α₁ α₂ α₃ : ℝ) (μ : ℂ) :
    aeval μ (platoonMatrixA n α₁ α₂ α₃).charpoly = 0 ↔
      μ = 0 ∨ μ ^ 2 + (α₂ : ℂ) * μ + (α₁ : ℂ) = 0 := by
  rw [charpoly_platoonMatrixA, map_mul, map_pow, map_pow, map_add, map_add, map_mul, map_pow,
    aeval_X, aeval_C, aeval_C, Complex.coe_algebraMap, mul_eq_zero, sq_eq_zero_iff,
    pow_eq_zero_iff (by omega : n ≠ 0)]

/-- Closed-form quartic eigenvalue roots for $n = 1$ when $\alpha_2^2 - 4 \alpha_1 \ge 0$:
$\lambda_{1, 2} = 0$ and $\lambda_{3, 4} = -\frac{\alpha_2}{2} \mp
\frac{\sqrt{\alpha_2^2 - 4 \alpha_1}}{2}$. -/
theorem eval_charpoly_platoonMatrixA_one_real_roots {α₁ α₂ : ℝ}
    (hdisc : 0 ≤ α₂ ^ 2 - 4 * α₁) (α₃ : ℝ) (μ : ℝ) :
    (platoonMatrixA 1 α₁ α₂ α₃).charpoly.eval μ = 0 ↔
      μ = 0 ∨
        μ = -α₂ / 2 - Real.sqrt (α₂ ^ 2 - 4 * α₁) / 2 ∨
        μ = -α₂ / 2 + Real.sqrt (α₂ ^ 2 - 4 * α₁) / 2 := by
  set s : ℝ := Real.sqrt (α₂ ^ 2 - 4 * α₁)
  have hs : s ^ 2 = α₂ ^ 2 - 4 * α₁ := Real.sq_sqrt hdisc
  rw [charpoly_platoonMatrixA_one]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hfac : μ ^ 4 + α₂ * μ ^ 3 + α₁ * μ ^ 2 =
      μ ^ 2 * (μ - (-α₂ / 2 - s / 2)) * (μ - (-α₂ / 2 + s / 2)) := by
    linear_combination (μ ^ 2 / 4) * hs
  rw [hfac, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero, or_assoc]

/-! ### 4. Double-integrator drift disproof, sharp repaired theorems, and OVM corollaries -/

/-- **Open-loop full-platoon Lyapunov instability (double-integrator drift disproof)**:
for *every* platoon size $n \in \mathbb{N}$ and *every* $(\alpha_1, \alpha_2, \alpha_3) \in
\mathbb{R}^3$, the full $(2n + 2)$-state open-loop platoon system $\dot{X} = A X$ fails to be
Lyapunov stable at $0$ on `EuclideanSpace ℝ (Fin (2 * n + 2))` because an arbitrarily small initial
CAV velocity perturbation $X_1(0) = \eta > 0$ induces unbounded position drift $X_0(t) = \eta t$. -/
theorem not_isLyapunovStableAt_platoonMatrixA (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    ¬ IsLyapunovStableAt (Matrix.toEuclideanCLM (𝕜 := ℝ) (platoonMatrixA n α₁ α₂ α₃)) 0 := by
  rw [isLyapunovStableAt_zero_iff]
  rintro ⟨_, hstab⟩
  obtain ⟨δ, hδ, hball⟩ := hstab 1 zero_lt_one
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ
  let w₀ : Fin (2 * n + 2) → ℝ := Pi.single 1 η
  let w : ℝ → Fin (2 * n + 2) → ℝ :=
    fun t ↦ NormedSpace.exp (t • platoonMatrixA n α₁ α₂ α₃) *ᵥ w₀
  let X : ℝ → EuclideanSpace ℝ (Fin (2 * n + 2)) := fun t ↦ WithLp.toLp 2 (w t)
  have hX_sol : ∀ t ≥ 0, HasDerivWithinAt X
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (platoonMatrixA n α₁ α₂ α₃) (X t)) (Set.Ici 0) t := by
    intro t _
    have h0 : (WithLp.toLp 2 w₀ : EuclideanSpace ℝ (Fin (2 * n + 2))).ofLp = w₀ := rfl
    simpa only [X, w, h0] using
      hasDerivWithinAt_toLp_exp_smul_mulVec (platoonMatrixA n α₁ α₂ α₃) (WithLp.toLp 2 w₀) t
  have hX0_norm : ‖X 0‖ < δ := by
    have hX0 : X 0 = EuclideanSpace.single 1 η := by
      have hw0 : w 0 = w₀ := by simp [w]
      ext k
      simp [X, hw0, w₀, Pi.single_apply]
    rw [hX0, PiLp.norm_single, Real.norm_of_nonneg hη_pos.le]
    dsimp only [η]
    linarith
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (platoonMatrixA n α₁ α₂ α₃ *ᵥ w t) t :=
    fun t ↦ hasDerivAt_exp_mulVec (platoonMatrixA n α₁ α₂ α₃) w₀ t
  have hw1_const : ∀ t : ℝ, w t 1 = η := by
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ w s 1) 0 t := fun t ↦ by
      have h := hasDerivAt_pi.mp (hw_deriv t) 1
      rwa [platoonMatrixA_mulVec_one] at h
    intro t
    have h0 : w 0 1 = η := by simp [w, w₀]
    rw [← h0]
    exact is_const_of_deriv_eq_zero (fun s ↦ (hd1 s).differentiableAt)
      (fun s ↦ (hd1 s).deriv) t 0
  have hw0_drift : ∀ t : ℝ, w t 0 = η * t := by
    have hd0 : ∀ t : ℝ, HasDerivAt (fun s ↦ w s 0 - η * s) 0 t := fun t ↦ by
      have h := hasDerivAt_pi.mp (hw_deriv t) 0
      rw [platoonMatrixA_mulVec_zero, hw1_const t] at h
      have hlin : HasDerivAt (fun s : ℝ ↦ η * s) η t := by
        simpa using (hasDerivAt_id t).const_mul η
      exact (h.sub hlin).congr_deriv (sub_self η)
    intro t
    have h01 : (0 : Fin (2 * n + 2)) ≠ 1 := fun heq ↦ by
      have hv := congrArg Fin.val heq
      have hv1 : (1 : Fin (2 * n + 2)).val = 1 :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 (2 * n)))
      rw [Fin.val_zero, hv1] at hv
      exact absurd hv (by decide)
    have hinit : w 0 0 - η * 0 = 0 := by
      have hw00 : w 0 0 = w₀ 0 := by simp [w]
      rw [hw00, mul_zero, sub_zero]
      exact Pi.single_eq_of_ne h01 η
    have hdiff := is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt)
      (fun s ↦ (hd0 s).deriv) t 0
    rw [hinit] at hdiff
    exact sub_eq_zero.mp hdiff
  let t₁ : ℝ := 2 / η
  have ht₁_nonneg : 0 ≤ t₁ := by positivity
  have hlt1 : ‖X t₁‖ < 1 := hball X hX_sol hX0_norm t₁ ht₁_nonneg
  have hge2 : 2 ≤ ‖X t₁‖ := by
    have hcoord : ‖X t₁ 0‖ ≤ ‖X t₁‖ := PiLp.norm_apply_le (X t₁) 0
    have hval : ‖X t₁ 0‖ = 2 := by
      change ‖w t₁ 0‖ = 2
      rw [hw0_drift t₁]
      dsimp only [t₁]
      rw [mul_div_cancel₀ 2 hη_pos.ne']
      norm_num
    rwa [hval] at hcoord
  linarith

/-- Full-platoon open-loop asymptotic stability also fails for every $n \in \mathbb{N}$ and all
$(\alpha_1, \alpha_2, \alpha_3) \in \mathbb{R}^3$. -/
theorem not_isAsymptoticallyStableAt_platoonMatrixA (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    ¬ IsAsymptoticallyStableAt (Matrix.toEuclideanCLM (𝕜 := ℝ) (platoonMatrixA n α₁ α₂ α₃)) 0 :=
  fun h ↦ not_isLyapunovStableAt_platoonMatrixA n α₁ α₂ α₃ h.isLyapunovStableAt

/-- Concrete calibrated OVM counterexample satisfying every standing physical, smoothness,
equilibrium, and sensitivity-positivity assumption ($\alpha_1 > 0, \alpha_2 > 0, \alpha_3 = 0$,
$d^* > L_{\mathrm{veh}} > 0, v^* > 0$, $F(d^*, 0, v^*) = 0$) while the full $(2n + 2)$-state
open-loop platoon matrix fails `IsLyapunovStableAt` for every $n \in \mathbb{N}$. -/
theorem table2OVM_equilibrium_and_not_isLyapunovStableAt (n : ℕ) :
    let F := ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
    let d_star : ℝ := table2C2 / table2C1 + table2Lveh
    let v_star : ℝ := table2V1
    table2Lveh < d_star ∧
      0 < v_star ∧
      IsCarFollowingEquilibrium F d_star v_star ∧
      DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (d_star, 0, v_star) ∧
      0 < cfAlpha1 F d_star v_star ∧
      0 < cfAlpha2 F d_star v_star ∧
      cfAlpha3 F d_star v_star = 0 ∧
      ¬ IsLyapunovStableAt
          (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (platoonMatrixA n (cfAlpha1 F d_star v_star)
              (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)))
          0 := by
  intro F d_star v_star
  have hd_gt : table2Lveh < d_star := by
    dsimp only [d_star]
    have hdiv : 0 < table2C2 / table2C1 := div_pos table2C2_pos table2C1_pos
    linarith
  have heq : IsCarFollowingEquilibrium F d_star v_star := by
    rw [isCarFollowingEquilibrium_ovmCarFollowing_iff table2Kappa_pos.ne', ovmDesiredVelocity_apply]
    have harg : table2C1 * (d_star - table2Lveh) - table2C2 = 0 := by
      dsimp only [d_star]
      field_simp [table2C1_pos.ne']
      ring
    rw [harg, Real.tanh_zero, mul_zero, add_zero]
  refine ⟨hd_gt, table2V1_pos, heq,
    differentiableAt_ovmCarFollowing _ _ _ _ _ _ (d_star, 0, v_star), ?_, ?_, ?_,
    not_isLyapunovStableAt_platoonMatrixA n _ _ _⟩
  · rw [cfAlpha1_ovmCarFollowing]
    exact ovmAlpha1_table2_pos d_star
  · rw [cfAlpha2_ovmCarFollowing]
    exact table2Kappa_pos
  · exact cfAlpha3_ovmCarFollowing _ _ _ _ _ _ d_star v_star

/-- **Following-HDV subsystem Hurwitz stability criterion**: for every platoon size $n \ge 1$ and
arbitrary inter-vehicle relative-velocity coupling $\alpha_3 \in \mathbb{R}$, the $2n \times 2n$
following-HDV subsystem `hdvSubsystemMatrixA n α₁ α₂ α₃` is Hurwitz stable if and only if
$\alpha_1 > 0$ and $\alpha_2 > 0$. -/
theorem isHurwitzStable_hdvSubsystemMatrixA_iff {n : ℕ} (hn : 1 ≤ n) (α₁ α₂ α₃ : ℝ) :
    (hdvSubsystemMatrixA n α₁ α₂ α₃).IsHurwitzStable ↔ 0 < α₁ ∧ 0 < α₂ := by
  rw [Matrix.isHurwitzStable_iff, charpoly_hdvSubsystemMatrixA]
  have hpow : ∀ z : ℂ,
      aeval z ((X ^ 2 + C α₂ * X + C α₁) ^ n) = 0 ↔
        z ^ 2 + (α₂ : ℂ) * z + (α₁ : ℂ) = 0 := fun z ↦ by
    rw [map_pow, map_add, map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_C,
      Complex.coe_algebraMap, pow_eq_zero_iff (by omega : n ≠ 0)]
  simp_rw [hpow]
  rw [ODE.forall_re_neg_of_quadratic_iff α₂ α₁, and_comm]

/-- For *every* $n \in \mathbb{N}$ (including $n = 0$), $\alpha_1 > 0$ and $\alpha_2 > 0$ imply
Hurwitz stability of `hdvSubsystemMatrixA n α₁ α₂ α₃`. -/
theorem isHurwitzStable_hdvSubsystemMatrixA_of_pos (n : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (α₃ : ℝ) :
    (hdvSubsystemMatrixA n α₁ α₂ α₃).IsHurwitzStable := by
  cases n with
  | zero =>
    rw [Matrix.isHurwitzStable_iff, charpoly_hdvSubsystemMatrixA, pow_zero]
    simp
  | succ k =>
    exact (isHurwitzStable_hdvSubsystemMatrixA_iff (Nat.succ_le_succ (Nat.zero_le k))
      α₁ α₂ α₃).mpr ⟨hα₁, hα₂⟩

/-- **Following-HDV subsystem Euclidean ODE asymptotic stability criterion**: for every platoon
size $n \ge 1$ and arbitrary $\alpha_3 \in \mathbb{R}$, the $2n$-state following-HDV subsystem is
asymptotically stable at $0$ on `EuclideanSpace ℝ (Fin (2 * n))` if and only if
$\alpha_1 > 0$ and $\alpha_2 > 0$. -/
theorem isAsymptoticallyStableAt_hdvSubsystemMatrixA_iff {n : ℕ} (hn : 1 ≤ n)
    (α₁ α₂ α₃ : ℝ) :
    IsAsymptoticallyStableAt
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (hdvSubsystemMatrixA n α₁ α₂ α₃)) 0 ↔
      0 < α₁ ∧ 0 < α₂ := by
  rw [isAsymptoticallyStableAt_toEuclideanCLM_zero_iff,
    isHurwitzStable_hdvSubsystemMatrixA_iff hn]

/-- For $n \ge 1$, the algebraic multiplicity of $0$ in `(platoonMatrixA n α₁ α₂ α₃).charpoly`
equals $2$ if and only if $\alpha_1 \neq 0$. -/
theorem rootMultiplicity_zero_charpoly_platoonMatrixA_eq_two_iff {n : ℕ} (hn : 1 ≤ n)
    (α₁ α₂ α₃ : ℝ) :
    (platoonMatrixA n α₁ α₂ α₃).charpoly.rootMultiplicity 0 = 2 ↔ α₁ ≠ 0 := by
  let q : ℝ[X] := X ^ 2 + C α₂ * X + C α₁
  have hq_monic : q.Monic := by
    dsimp only [q]
    have hdeg : (C α₂ * X + C α₁ : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
      compute_degree!
    rw [add_assoc]
    exact (monic_X_pow 2).add_of_left hdeg
  have hqn_ne : q ^ n ≠ 0 := (hq_monic.pow n).ne_zero
  have hX0 : (X : ℝ[X]) = X - C 0 := by simp
  have hchar : (platoonMatrixA n α₁ α₂ α₃).charpoly = q ^ n * (X - C 0) ^ 2 := by
    rw [charpoly_platoonMatrixA, ← hX0, mul_comm]
  have hn0 : n ≠ 0 := by omega
  rw [hchar, Polynomial.rootMultiplicity_mul_X_sub_C_pow hqn_ne,
    Nat.add_eq_right, Polynomial.rootMultiplicity_eq_zero_iff]
  simp [q, hqn_ne, hn0]

/-- **Full-platoon nonzero-eigenvalue spectral criterion**: for $n \ge 1$, the characteristic
polynomial of `platoonMatrixA n α₁ α₂ α₃` has root multiplicity $2$ at $0$ and all nonzero complex
roots lie in the open left half-plane ($\mathrm{Re}(\mu) < 0$) if and only if
$\alpha_1 > 0$ and $\alpha_2 > 0$. -/
theorem rootMultiplicity_zero_and_re_neg_platoonMatrixA_iff {n : ℕ} (hn : 1 ≤ n)
    (α₁ α₂ α₃ : ℝ) :
    ((platoonMatrixA n α₁ α₂ α₃).charpoly.rootMultiplicity 0 = 2 ∧
      ∀ μ : ℂ, aeval μ (platoonMatrixA n α₁ α₂ α₃).charpoly = 0 → μ ≠ 0 → μ.re < 0) ↔
      0 < α₁ ∧ 0 < α₂ := by
  rw [rootMultiplicity_zero_charpoly_platoonMatrixA_eq_two_iff hn]
  constructor
  · rintro ⟨hα₁_ne, hspec⟩
    have hquad : ∀ μ : ℂ, μ ^ 2 + (α₂ : ℂ) * μ + (α₁ : ℂ) = 0 → μ.re < 0 := by
      intro μ hμ
      have hμ_ne : μ ≠ 0 := by
        intro h0
        rw [h0] at hμ
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          zero_add, Complex.ofReal_eq_zero] at hμ
        exact hα₁_ne hμ
      have hroot : aeval μ (platoonMatrixA n α₁ α₂ α₃).charpoly = 0 :=
        (aeval_charpoly_platoonMatrixA_eq_zero_iff hn α₁ α₂ α₃ μ).mpr (Or.inr hμ)
      exact hspec μ hroot hμ_ne
    exact and_comm.mp ((ODE.forall_re_neg_of_quadratic_iff α₂ α₁).mp hquad)
  · rintro ⟨hα₁, hα₂⟩
    refine ⟨hα₁.ne', fun μ hroot hμ_ne ↦ ?_⟩
    rcases (aeval_charpoly_platoonMatrixA_eq_zero_iff hn α₁ α₂ α₃ μ).mp hroot with rfl | hquad
    · exact absurd rfl hμ_ne
    · exact (ODE.forall_re_neg_of_quadratic_iff α₂ α₁).mpr ⟨hα₂, hα₁⟩ μ hquad

/-- Explicit semisimple zero-eigenspace projection matrix for the $(2n + 1) \times (2n + 1)$
velocity-headway system `reducedPlatoonMatrixA n α₁ α₂ α₃`, corresponding in block form along
`reducedSplitEquiv n` to $\begin{bmatrix} 1 & 0 \\ -A_{\mathrm{HDV}}^{-1} b & 0 \end{bmatrix}$. -/
noncomputable def reducedPlatoonProj (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.reindex (reducedSplitEquiv n) (reducedSplitEquiv n)
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (-((hdvSubsystemMatrixA n α₁ α₂ α₃)⁻¹ * reducedLeadCoupling n α₃)) 0)

/-- Definitional unfolding of `reducedPlatoonProj`. -/
theorem reducedPlatoonProj_def (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    reducedPlatoonProj n α₁ α₂ α₃ =
      Matrix.reindex (reducedSplitEquiv n) (reducedSplitEquiv n)
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (-((hdvSubsystemMatrixA n α₁ α₂ α₃)⁻¹ * reducedLeadCoupling n α₃)) 0) := by rfl

private lemma reindex_mul_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M₁ M₂ : Matrix ι ι ℝ) :
    Matrix.reindex e e M₁ * Matrix.reindex e e M₂ = Matrix.reindex e e (M₁ * M₂) := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- `reducedPlatoonProj n α₁ α₂ α₃` is idempotent for all parameters. -/
theorem isIdempotentElem_reducedPlatoonProj (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    IsIdempotentElem (reducedPlatoonProj n α₁ α₂ α₃) := by
  rw [IsIdempotentElem, reducedPlatoonProj_def, reindex_mul_reindex, Matrix.fromBlocks_multiply]
  simp

/-- When $\alpha_1 > 0$ and $\alpha_2 > 0$, `reducedPlatoonProj` annihilates
`reducedPlatoonMatrixA` on both sides and fixes its right kernel. -/
theorem reducedPlatoonProj_annihilates_and_fixes_ker (n : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (α₃ : ℝ) :
    reducedPlatoonMatrixA n α₁ α₂ α₃ * reducedPlatoonProj n α₁ α₂ α₃ = 0 ∧
      reducedPlatoonProj n α₁ α₂ α₃ * reducedPlatoonMatrixA n α₁ α₂ α₃ = 0 ∧
      ∀ v : Fin (2 * n + 1) → ℝ,
        reducedPlatoonMatrixA n α₁ α₂ α₃ *ᵥ v = 0 →
        reducedPlatoonProj n α₁ α₂ α₃ *ᵥ v = v := by
  let H := hdvSubsystemMatrixA n α₁ α₂ α₃
  let b := reducedLeadCoupling n α₃
  let e := reducedSplitEquiv n
  have hH_unit : IsUnit H.det :=
    (isHurwitzStable_hdvSubsystemMatrixA_of_pos n hα₁ hα₂ α₃).isUnit_det
  refine ⟨?_, ?_, ?_⟩
  · have h21 : b * (1 : Matrix (Fin 1) (Fin 1) ℝ) + H * (-(H⁻¹ * b)) = 0 := by
      rw [Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv H hH_unit,
        Matrix.one_mul, add_neg_cancel]
    have hblk : Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin (2 * n)) ℝ) b H *
        Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (0 : Matrix (Fin 1) (Fin (2 * n)) ℝ) (-(H⁻¹ * b))
          (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) = 0 := by
      rw [Matrix.fromBlocks_multiply, h21]
      simp [Matrix.fromBlocks_zero]
    rw [← reindex_reducedSplitEquiv_fromBlocks, reducedPlatoonProj_def, reindex_mul_reindex, hblk]
    simp
  · rw [← reindex_reducedSplitEquiv_fromBlocks, reducedPlatoonProj_def, reindex_mul_reindex,
      Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_zero]
  · intro v hv
    let w₁ : Fin 1 → ℝ := fun k ↦ v (e (Sum.inl k))
    let w₂ : Fin (2 * n) → ℝ := fun k ↦ v (e (Sum.inr k))
    have hve : v ∘ e = Sum.elim w₁ w₂ := by
      ext (k | k) <;> rfl
    have hmulVec_re : ∀ (M : Matrix (Fin 1 ⊕ Fin (2 * n)) (Fin 1 ⊕ Fin (2 * n)) ℝ),
        (Matrix.reindex e e M *ᵥ v) ∘ e = M *ᵥ Sum.elim w₁ w₂ := by
      intro M
      rw [← hve]
      ext x
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply]
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.sum_comp e (fun z ↦ M x (e.symm z) * v z)).symm
    have hB_zero : Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 b H *ᵥ
        Sum.elim w₁ w₂ = 0 := by
      have h1 := hmulVec_re (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 b H)
      rw [reindex_reducedSplitEquiv_fromBlocks, hv] at h1
      exact h1.symm
    rw [Matrix.fromBlocks_mulVec] at hB_zero
    have hbw : b *ᵥ w₁ + H *ᵥ w₂ = 0 := by
      simpa using congrArg (fun f ↦ f ∘ Sum.inr) hB_zero
    have hw₂_eq : (-(H⁻¹ * b)) *ᵥ w₁ = w₂ := by
      have hHw₂ : H *ᵥ w₂ = -(b *ᵥ w₁) := eq_neg_of_add_eq_zero_right hbw
      calc
        (-(H⁻¹ * b)) *ᵥ w₁ = -(H⁻¹ *ᵥ (b *ᵥ w₁)) := by
          rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
        _ = H⁻¹ *ᵥ (-(b *ᵥ w₁)) := (map_neg H⁻¹.mulVecLin (b *ᵥ w₁)).symm
        _ = H⁻¹ *ᵥ (H *ᵥ w₂) := by rw [hHw₂]
        _ = w₂ := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hH_unit, Matrix.one_mulVec]
    have hP_sum : Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (-(H⁻¹ * b)) 0 *ᵥ
        Sum.elim w₁ w₂ = Sum.elim w₁ w₂ := by
      rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
        add_zero, add_zero, hw₂_eq]
    have hPv_e : (reducedPlatoonProj n α₁ α₂ α₃ *ᵥ v) ∘ e = v ∘ e := by
      rw [reducedPlatoonProj_def]
      exact (hmulVec_re _).trans (hP_sum.trans hve.symm)
    ext m
    simpa using congrFun hPv_e (e.symm m)

/-- When $\alpha_1 > 0$ and $\alpha_2 > 0$, shifting `reducedPlatoonMatrixA` by
`reducedPlatoonProj` yields a Hurwitz-stable matrix for every $n \in \mathbb{N}$. -/
theorem isHurwitzStable_reducedPlatoonMatrixA_sub_proj (n : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (α₃ : ℝ) :
    (reducedPlatoonMatrixA n α₁ α₂ α₃ - reducedPlatoonProj n α₁ α₂ α₃).IsHurwitzStable := by
  let H := hdvSubsystemMatrixA n α₁ α₂ α₃
  let b := reducedLeadCoupling n α₃
  let c := -((hdvSubsystemMatrixA n α₁ α₂ α₃)⁻¹ * b)
  have hsub_eq :
      reducedPlatoonMatrixA n α₁ α₂ α₃ - reducedPlatoonProj n α₁ α₂ α₃ =
        Matrix.reindex (reducedSplitEquiv n) (reducedSplitEquiv n)
          (Matrix.fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (b - c) H) := by
    rw [← reindex_reducedSplitEquiv_fromBlocks, reducedPlatoonProj_def]
    ext i j
    simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (reducedSplitEquiv n).symm i with i₁ | i₂ <;>
      rcases (reducedSplitEquiv n).symm j with j₁ | j₂ <;> simp [H, b, c]
  have hneg1 : (-1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X + 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_one]
    simp [Matrix.charmatrix]
  have hchar :
      (reducedPlatoonMatrixA n α₁ α₂ α₃ - reducedPlatoonProj n α₁ α₂ α₃).charpoly =
        (X + 1) * H.charpoly := by
    rw [hsub_eq, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, hneg1]
  have hH := isHurwitzStable_hdvSubsystemMatrixA_of_pos n hα₁ hα₂ α₃
  rw [Matrix.isHurwitzStable_iff, hchar]
  intro z hz
  rw [map_mul, map_add, aeval_X, map_one, mul_eq_zero] at hz
  rcases hz with hz1 | hzH
  · have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz1
    rw [hz_eq]
    norm_num
  · exact Matrix.isHurwitzStable_iff.mp hH z hzH

private lemma exists_exp_decay_reducedPlatoonMatrixA_sub_proj (n : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (α₃ : ℝ) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t ≥ 0, ∀ v : Fin (2 * n + 1) → ℝ,
        ‖NormedSpace.exp (t • reducedPlatoonMatrixA n α₁ α₂ α₃) *ᵥ v -
            reducedPlatoonProj n α₁ α₂ α₃ *ᵥ v‖ ≤
          K * Real.exp (-α * t) *
            ‖v - reducedPlatoonProj n α₁ α₂ α₃ *ᵥ v‖ := by
  let A_red := reducedPlatoonMatrixA n α₁ α₂ α₃
  let P := reducedPlatoonProj n α₁ α₂ α₃
  have hP := isIdempotentElem_reducedPlatoonProj n α₁ α₂ α₃
  obtain ⟨hAP, hPA, _⟩ := reducedPlatoonProj_annihilates_and_fixes_ker n hα₁ hα₂ α₃
  obtain ⟨K, α, hK, hα, hdecay⟩ :=
    (isHurwitzStable_reducedPlatoonMatrixA_sub_proj n hα₁ hα₂ α₃).exists_exp_decay
  refine ⟨K, α, hK, hα, fun t ht v ↦ ?_⟩
  let x : ℝ → Fin (2 * n + 1) → ℝ := fun s ↦ NormedSpace.exp (s • A_red) *ᵥ v
  have hx_zero : x 0 = v := by simp [x]
  have hPx_deriv : ∀ s : ℝ, HasDerivAt (fun τ ↦ P *ᵥ x τ) 0 s := fun s ↦ by
    have hd := (LinearMap.toContinuousLinearMap P.mulVecLin).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_mulVec A_red v s)
    refine hd.congr_deriv ?_
    change P *ᵥ (A_red *ᵥ x s) = 0
    rw [Matrix.mulVec_mulVec, hPA, Matrix.zero_mulVec]
  have hPx_const : ∀ s : ℝ, P *ᵥ x s = P *ᵥ v := fun s ↦ by
    have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hPx_deriv τ).differentiableAt)
      (fun τ ↦ (hPx_deriv τ).deriv) s 0
    simpa [hx_zero] using hc
  have he_deriv : ∀ s : ℝ, HasDerivAt (fun τ ↦ x τ - P *ᵥ v)
      ((A_red - P) *ᵥ (x s - P *ᵥ v)) s := fun s ↦ by
    refine ((hasDerivAt_exp_mulVec A_red v s).sub_const (P *ᵥ v)).congr_deriv ?_
    change A_red *ᵥ x s = (A_red - P) *ᵥ (x s - P *ᵥ v)
    have hAPv : A_red *ᵥ (P *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, show A_red * P = 0 from hAP, Matrix.zero_mulVec]
    have hPPv : P *ᵥ (P *ᵥ v) = P *ᵥ v := by
      rw [Matrix.mulVec_mulVec, show P * P = P from hP.eq]
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, hAPv, hPPv, hPx_const s,
      sub_zero, sub_self, sub_zero]
  simpa [x, hx_zero] using hdecay t ht (fun τ ↦ x τ - P *ᵥ v) he_deriv

/-- **Velocity-headway reduced-platoon Lyapunov stability**:
dropping the cyclic CAV position coordinate $x_0$, whenever $\alpha_1 > 0$ and $\alpha_2 > 0$,
the $(2n + 1)$-dimensional velocity-headway open-loop platoon system
`reducedPlatoonMatrixA n α₁ α₂ α₃` is Lyapunov stable at $0$ on
`EuclideanSpace ℝ (Fin (2 * n + 1))` for *every* $n \in \mathbb{N}$ and *every*
$\alpha_3 \in \mathbb{R}$. -/
theorem isLyapunovStableAt_reducedPlatoonMatrixA (n : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (α₃ : ℝ) :
    IsLyapunovStableAt
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedPlatoonMatrixA n α₁ α₂ α₃)) 0 := by
  let A_red := reducedPlatoonMatrixA n α₁ α₂ α₃
  let P := reducedPlatoonProj n α₁ α₂ α₃
  obtain ⟨K, α, hK, hα, hdecay⟩ :=
    exists_exp_decay_reducedPlatoonMatrixA_sub_proj n hα₁ hα₂ α₃
  let LP : (Fin (2 * n + 1) → ℝ) →L[ℝ] (Fin (2 * n + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap P.mulVecLin
  let C_ι : ℝ := 1 + Fintype.card (Fin (2 * n + 1))
  have hC_pos : 0 < C_ι := by positivity
  let M_bound : ℝ := C_ι * ((1 + K) * (1 + ‖LP‖))
  have hM_pos : 0 < M_bound := by
    have h1 : 0 < 1 + K := by linarith
    have h2 : 0 < 1 + ‖LP‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
    exact mul_pos hC_pos (mul_pos h1 h2)
  rw [isLyapunovStableAt_toEuclideanCLM_zero_iff]
  refine ⟨M_bound, hM_pos, fun t ht y₀ ↦ ?_⟩
  let v := y₀.ofLp
  have hPv : ‖P *ᵥ v‖ ≤ ‖LP‖ * ‖v‖ := LP.le_opNorm v
  have hv_sub : ‖v - P *ᵥ v‖ ≤ (1 + ‖LP‖) * ‖v‖ := by
    calc
      ‖v - P *ᵥ v‖ ≤ ‖v‖ + ‖P *ᵥ v‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + ‖LP‖ * ‖v‖ := add_le_add_right hPv ‖v‖
      _ = (1 + ‖LP‖) * ‖v‖ := by ring
  have hexp_le : Real.exp (-α * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_v : ‖NormedSpace.exp (t • A_red) *ᵥ v‖ ≤ ((1 + K) * (1 + ‖LP‖)) * ‖v‖ := by
    calc
      ‖NormedSpace.exp (t • A_red) *ᵥ v‖
        = ‖P *ᵥ v + (NormedSpace.exp (t • A_red) *ᵥ v - P *ᵥ v)‖ := by abel_nf
      _ ≤ ‖P *ᵥ v‖ + ‖NormedSpace.exp (t • A_red) *ᵥ v - P *ᵥ v‖ := norm_add_le _ _
      _ ≤ ‖LP‖ * ‖v‖ + K * Real.exp (-α * t) * ‖v - P *ᵥ v‖ :=
        add_le_add hPv (hdecay t ht v)
      _ ≤ (1 + ‖LP‖) * ‖v‖ + K * 1 * ((1 + ‖LP‖) * ‖v‖) := by
        refine add_le_add (by nlinarith [norm_nonneg v]) ?_
        calc
          K * Real.exp (-α * t) * ‖v - P *ᵥ v‖
            ≤ K * 1 * ‖v - P *ᵥ v‖ := by gcongr
          _ ≤ K * 1 * ((1 + ‖LP‖) * ‖v‖) := by gcongr
      _ = ((1 + K) * (1 + ‖LP‖)) * ‖v‖ := by ring
  calc
    ‖(WithLp.toLp 2 (NormedSpace.exp (t • A_red) *ᵥ v) : EuclideanSpace ℝ (Fin (2 * n + 1)))‖
      ≤ C_ι * ‖NormedSpace.exp (t • A_red) *ᵥ v‖ := norm_toLp_le_card_add_one_mul _
    _ ≤ C_ι * (((1 + K) * (1 + ‖LP‖)) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hexp_v hC_pos.le
    _ ≤ C_ι * (((1 + K) * (1 + ‖LP‖)) * ‖y₀‖) := by
      have hfac : 0 ≤ (1 + K) * (1 + ‖LP‖) :=
        mul_nonneg (by linarith) (add_nonneg zero_le_one (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_ofLp_le y₀) hfac) hC_pos.le
    _ = M_bound * ‖y₀‖ := by ring

/-- Because `reducedPlatoonMatrixA` retains the simple zero eigenvalue of the unactuated leading-CAV
velocity $v_0$, it is never asymptotically stable at $0$. -/
theorem not_isAsymptoticallyStableAt_reducedPlatoonMatrixA (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    ¬ IsAsymptoticallyStableAt
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedPlatoonMatrixA n α₁ α₂ α₃)) 0 := by
  rw [isAsymptoticallyStableAt_toEuclideanCLM_zero_iff, Matrix.isHurwitzStable_iff]
  intro hH
  have hz : aeval (0 : ℂ) (reducedPlatoonMatrixA n α₁ α₂ α₃).charpoly = 0 := by
    rw [charpoly_reducedPlatoonMatrixA, map_mul, aeval_X, zero_mul]
  have hlt := hH 0 hz
  simp at hlt

/-- **Exponential convergence of $(2n + 1)$-state velocity-headway trajectories**: when
$\alpha_1 > 0$ and $\alpha_2 > 0$, every $[0, \infty)$ trajectory $Y$ of
`reducedPlatoonMatrixA n α₁ α₂ α₃` converges exponentially as $t \to +\infty$ to the projected
equilibrium `Matrix.toEuclideanCLM (reducedPlatoonProj n α₁ α₂ α₃) (Y 0)`. -/
theorem tendsto_reducedPlatoonTrajectory_proj (n : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (α₃ : ℝ)
    {Y : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hY : ∀ t ≥ 0, HasDerivWithinAt Y
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedPlatoonMatrixA n α₁ α₂ α₃) (Y t)) (Set.Ici 0) t) :
    Tendsto Y atTop
      (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedPlatoonProj n α₁ α₂ α₃) (Y 0))) := by
  obtain ⟨K, α, _, hα, hdecay⟩ :=
    exists_exp_decay_reducedPlatoonMatrixA_sub_proj n hα₁ hα₂ α₃
  let C_ι : ℝ := 1 + Fintype.card (Fin (2 * n + 1))
  let P := reducedPlatoonProj n α₁ α₂ α₃
  refine tendsto_sub_nhds_zero_iff.mp ?_
  refine squeeze_zero_norm'
      (a := fun t : ℝ ↦ C_ι * (K * Real.exp (-α * t) * ‖(Y 0).ofLp - P *ᵥ (Y 0).ofLp‖)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [eq_toLp_exp_smul_mulVec_of_hasDerivWithinAt _ hY ht]
    have hsub : WithLp.toLp 2 (NormedSpace.exp (t • reducedPlatoonMatrixA n α₁ α₂ α₃) *ᵥ
          (Y 0).ofLp) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) P (Y 0) =
        WithLp.toLp 2 (NormedSpace.exp (t • reducedPlatoonMatrixA n α₁ α₂ α₃) *ᵥ (Y 0).ofLp -
          P *ᵥ (Y 0).ofLp) := by
      ext k
      simp
    rw [hsub]
    exact (norm_toLp_le_card_add_one_mul _).trans
      (mul_le_mul_of_nonneg_left (hdecay t ht (Y 0).ofLp) (by positivity))
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa [mul_zero, zero_mul] using
      ((hexp.const_mul K).mul_const ‖(Y 0).ofLp - P *ᵥ (Y 0).ofLp‖).const_mul C_ι

/-! ### 5. OVM, empirical benchmark, and stochastic sensitivity-gain stability corollaries -/

/-- For $n \ge 1$, the linearized OVM following-HDV subsystem is asymptotically stable at $0$ if and
only if $\kappa > 0$ and $V_2 C_1 > 0$. -/
theorem isAsymptoticallyStableAt_ovm_hdvSubsystem_iff {n : ℕ} (hn : 1 ≤ n)
    (κ V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    let F := ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh
    IsAsymptoticallyStableAt
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (hdvSubsystemMatrixA n (cfAlpha1 F d_star v_star)
            (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)))
        0 ↔
      0 < κ ∧ 0 < V₂ * C₁ := by
  intro F
  rw [isAsymptoticallyStableAt_hdvSubsystemMatrixA_iff hn]
  simp only [F, cfAlpha1_ovmCarFollowing, cfAlpha2_ovmCarFollowing]
  exact ⟨fun ⟨hα₁, hκ⟩ ↦ ⟨hκ, (ovmAlpha1_pos_iff hκ C₂ L_veh d_star).mp hα₁⟩,
    fun ⟨hκ, hVC⟩ ↦ ⟨(ovmAlpha1_pos_iff hκ C₂ L_veh d_star).mpr hVC, hκ⟩⟩

/-- Hurwitz stability counterpart for the linearized OVM following-HDV subsystem ($n \ge 1$):
Hurwitz stable if and only if $\kappa > 0$ and $V_2 C_1 > 0$. -/
theorem isHurwitzStable_ovm_hdvSubsystem_iff {n : ℕ} (hn : 1 ≤ n)
    (κ V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    let F := ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh
    (hdvSubsystemMatrixA n (cfAlpha1 F d_star v_star)
        (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)).IsHurwitzStable ↔
      0 < κ ∧ 0 < V₂ * C₁ := by
  intro F
  rw [← isAsymptoticallyStableAt_toEuclideanCLM_zero_iff]
  exact isAsymptoticallyStableAt_ovm_hdvSubsystem_iff hn κ V₁ V₂ C₁ C₂ L_veh d_star v_star

/-- Whenever $\kappa > 0$ and $V_2 C_1 > 0$, the $(2n + 1)$-state OVM velocity-headway reduced
platoon system is Lyapunov stable at $0$ for every $n \in \mathbb{N}$. -/
theorem isLyapunovStableAt_ovm_reducedPlatoon (n : ℕ) {κ V₂ C₁ : ℝ}
    (hκ : 0 < κ) (hVC : 0 < V₂ * C₁) (V₁ C₂ L_veh d_star v_star : ℝ) :
    let F := ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh
    IsLyapunovStableAt
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (reducedPlatoonMatrixA n (cfAlpha1 F d_star v_star)
          (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)))
      0 := by
  intro F
  refine isLyapunovStableAt_reducedPlatoonMatrixA n ?_ ?_ _
  · simp only [F, cfAlpha1_ovmCarFollowing]
    exact (ovmAlpha1_pos_iff hκ C₂ L_veh d_star).mpr hVC
  · simp only [F, cfAlpha2_ovmCarFollowing]
    exact hκ

/-- Unconditional asymptotic stability of the $2n$-state following-HDV subsystem under the
calibrated empirical OVM parameters for every $n \ge 1$ and any reference pair $(d^*, v^*)$. -/
theorem isAsymptoticallyStableAt_table2OVM_hdvSubsystem {n : ℕ} (hn : 1 ≤ n)
    (d_star v_star : ℝ) :
    let F := ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
    IsAsymptoticallyStableAt
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (hdvSubsystemMatrixA n (cfAlpha1 F d_star v_star)
          (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)))
      0 := by
  intro F
  exact (isAsymptoticallyStableAt_ovm_hdvSubsystem_iff hn table2Kappa
    table2V1 table2V2 table2C1 table2C2 table2Lveh d_star v_star).mpr
    ⟨table2Kappa_pos, mul_pos table2V2_pos table2C1_pos⟩

/-- Unconditional Lyapunov stability of the $(2n + 1)$-state velocity-headway reduced platoon
under the calibrated empirical OVM parameters for every $n \in \mathbb{N}$. -/
theorem isLyapunovStableAt_table2OVM_reducedPlatoon (n : ℕ) (d_star v_star : ℝ) :
    let F := ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
    IsLyapunovStableAt
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (reducedPlatoonMatrixA n (cfAlpha1 F d_star v_star)
          (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)))
      0 :=
  isLyapunovStableAt_ovm_reducedPlatoon n table2Kappa_pos (mul_pos table2V2_pos table2C1_pos)
    table2V1 table2C2 table2Lveh d_star v_star

/-- Asymptotic stability of the $2n$-state following-HDV subsystem and Lyapunov stability of the
$(2n + 1)$-state velocity-headway quotient for the stochastic sensitivity-gain OVM with
$\gamma \in [0.9, 1.1]$, $\kappa > 0$, and $V_2 C_1 > 0$. -/
theorem isAsymptoticallyStableAt_stochasticOVM_hdvSubsystem {n : ℕ} (hn : 1 ≤ n)
    {γ κ V₂ C₁ : ℝ} (hγ : γ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10))
    (hκ : 0 < κ) (hVC : 0 < V₂ * C₁) (V₁ C₂ L_veh d_star v_star : ℝ) :
    let F := stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh
    IsAsymptoticallyStableAt
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (hdvSubsystemMatrixA n (cfAlpha1 F d_star v_star)
            (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)))
        0 ∧
      IsLyapunovStableAt
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (reducedPlatoonMatrixA n (cfAlpha1 F d_star v_star)
            (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)))
        0 := by
  intro F
  obtain ⟨hα₁, hα₂⟩ := stochasticOVM_alpha_pos_of_mem_Icc hγ hκ hVC V₁ C₂ L_veh d_star v_star
  exact ⟨(isAsymptoticallyStableAt_hdvSubsystemMatrixA_iff hn _ _ _).mpr ⟨hα₁, hα₂⟩,
    isLyapunovStableAt_reducedPlatoonMatrixA n hα₁ hα₂ _⟩

/-- Unconditional asymptotic and reduced-platoon Lyapunov stability for the calibrated empirical
stochastic OVM across the full sensitivity-gain interval $\gamma \in [0.9, 1.1]$ and every platoon
size $n \ge 1$. -/
theorem isAsymptoticallyStableAt_table2StochasticOVM_hdvSubsystem {n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) (d_star v_star : ℝ) :
    let F := stochasticOVMCarFollowing γ table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
    IsAsymptoticallyStableAt
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (hdvSubsystemMatrixA n (cfAlpha1 F d_star v_star)
            (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)))
        0 ∧
      IsLyapunovStableAt
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (reducedPlatoonMatrixA n (cfAlpha1 F d_star v_star)
            (cfAlpha2 F d_star v_star) (cfAlpha3 F d_star v_star)))
        0 :=
  isAsymptoticallyStableAt_stochasticOVM_hdvSubsystem hn hγ table2Kappa_pos
    (mul_pos table2V2_pos table2C1_pos) table2V1 table2C2 table2Lveh d_star v_star

end Papers.arxiv_2010_16105
