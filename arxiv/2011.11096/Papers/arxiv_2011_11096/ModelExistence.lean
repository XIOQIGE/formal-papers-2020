module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryeongkyung Yoon, Harish S. Bhat, Braxton
   Osting, "A non-autonomous equation discovery method for time signal classification",
   arXiv:2011.11096 (v1), https://arxiv.org/abs/2011.11096v1, DOI:
   https://doi.org/10.1137/21M1405216. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Softmax
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Non-Autonomous Equation Discovery (NAED): Continuum Limit, Softmax, and Existence/Uniqueness

This module formalizes the foundational mathematical model of the Non-Autonomous Equation Discovery
(NAED) method for continuous-time signal classification under standard Lean axioms:

1. **Infinite-Layer Continuum Limit from Recurrent Neural Networks**:
   - Traditional discrete-time sequence-to-label RNN transition `rnnTraditionalStep`.
   - Abstract discrete-time transition `rnnAbstractStep` and $N$-sublayer deep RNN recursion
     `rnnDeepIter`, recovering the single-layer recursion at $N = 1$.
   - Residual / near-identity Euler transition `rnnResidualStep` with step size $\delta t = N^{-1}$,
     its exact finite-difference quotient, and the continuum limit theorems
     `tendsto_rnnResidual_diffQuotient_of_hasDerivAt` and
     `tendsto_rnnResidual_discrepancy_of_hasDerivAt` as $N \to \infty$.

2. **Softmax Readout and Cross-Entropy Loss on Euclidean Spaces**:
   - The softmax map `softmax` on `EuclideanSpace ℝ Y` for any finite label set `Y`, with positive
     partition-function denominator `sum_exp_pos`.
   - Positivity, nonnegativity, partition-of-unity sum $\sum_{i \in Y} \sigma(z)_i = 1$, upper
     bound $\sigma(z)_i \le 1$, and shift invariance $\sigma(z + c \mathbf{1}) = \sigma(z)$.
   - Exact Fréchet derivative `softmaxFDeriv` (`hasFDerivAt_softmax`), operator norm bound
     $\|D\sigma(z)\| \le 1$ (`norm_softmaxFDeriv_le_one`), global $1$-Lipschitz continuity
     (`lipschitzWith_one_softmax`), and log-softmax Fréchet derivative
     (`hasFDerivAt_log_softmax_apply`).

3. **NAED Dynamical System and Local Existence/Uniqueness**:
   - Dictionary feature map `naedDictMap`, non-autonomous vector field `naedVectorField`,
     softmax linear readout `naedReadout` (with Lipschitz bound $\|A\|$), solution predicate
     `IsNAEDSolutionOn`, per-sample cross-entropy loss `naedSampleLoss`, and dataset cross-entropy
     objective `naedLoss`.
   - Local Lipschitz bounds `norm_naedDictMap_sub_le` and `norm_naedVectorField_sub_le` on a subset
     $K \subseteq \mathbb{R}^m$ with both sharp $\sqrt{d}\,\mathcal{L}$ and paper $d\,\mathcal{L}$
     constants.
   - Local existence and unconditional uniqueness of solutions to the NAED initial value problem on
     $[-\varepsilon, \varepsilon]$ (`naed_existsUnique_local_solution_Icc`) and forward in time on
     $[0, \varepsilon]$ (`naed_existsUnique_local_solution_forward`) whenever a closed ball
     $B_r(h_0) \subseteq K$ ($r > 0$) is contained in $K$.
   - Concrete 1D non-uniqueness counterexample `naed_boundary_compact_nonunique_counterexample`
     when $K = [-1, 0]$ is compact with nonempty interior but $h_0 = 0 \in \partial K$.

## Source correspondence

- : `Papers.arxiv_2011_11096.rnnTraditionalStep`
- : `Papers.arxiv_2011_11096.rnnAbstractStep`,
  `Papers.arxiv_2011_11096.rnnDeepIter_one_succ`
- : `Papers.arxiv_2011_11096.rnnDeepIter`
- : `Papers.arxiv_2011_11096.rnnResidualStep`,
  `Papers.arxiv_2011_11096.rnnResidualStep_diffQuotient`
- :
  `Papers.arxiv_2011_11096.tendsto_rnnResidual_diffQuotient_of_hasDerivAt`,
  `Papers.arxiv_2011_11096.tendsto_rnnResidual_discrepancy_of_hasDerivAt`
- , : `Papers.arxiv_2011_11096.IsNAEDSolutionOn`
- : `Papers.arxiv_2011_11096.softmax`, `Papers.arxiv_2011_11096.naedReadout`,
  `Papers.arxiv_2011_11096.hasFDerivAt_softmax`,
  `Papers.arxiv_2011_11096.lipschitzWith_one_softmax`
- : `Papers.arxiv_2011_11096.naedDictMap`,
  `Papers.arxiv_2011_11096.naedVectorField`
- : `Papers.arxiv_2011_11096.naedSampleLoss`, `Papers.arxiv_2011_11096.naedLoss`
- : `Papers.arxiv_2011_11096.norm_naedVectorField_sub_le`,
  `Papers.arxiv_2011_11096.naed_existsUnique_local_solution_Icc`,
  `Papers.arxiv_2011_11096.naed_existsUnique_local_solution_forward`,
  `Papers.arxiv_2011_11096.naed_boundary_compact_nonunique_counterexample`
-/

@[expose] public section

namespace Papers.arxiv_2011_11096

open Filter Function Metric Set
open scoped NNReal Topology

/-! ### Section 1.1: Deriving Non-Autonomous Equation Discovery from RNNs -/

/-- One discrete-time hidden-state update of a traditional sequence-to-label recurrent neural
network, $h_t = \phi(W h_{t-1} + U x_t + b)$. -/
def rnnTraditionalStep {m n : ℕ} (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  φ (W h + U x + b)

lemma rnnTraditionalStep_def {m n : ℕ} (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    rnnTraditionalStep φ W U b h x = φ (W h + U x + b) := rfl

@[simp, grind =]
lemma rnnTraditionalStep_zero {m n : ℕ} (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : rnnTraditionalStep φ W U b 0 0 = φ b := by
  simp [rnnTraditionalStep]

/-- Abstract discrete-time recurrent transition $h_t = f(h_{t-1}, x_t)$ encompassing general gated
recurrent architectures. -/
def rnnAbstractStep {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  f h x

lemma rnnAbstractStep_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    rnnAbstractStep f h x = f h x := rfl

/-- The traditional RNN update is a special case of the abstract recurrent transition. -/
lemma rnnTraditionalStep_eq_rnnAbstractStep {m n : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    rnnTraditionalStep φ W U b h x = rnnAbstractStep (fun h' x' ↦ φ (W h' + U x' + b)) h x := rfl

/-- Deep hidden-to-hidden RNN recursion obtained by inserting $N - 1$ intermediate sublayers per
unit time step, evaluating the input signal $x$ at subdivided times $t_i = i / N$. -/
noncomputable def rnnDeepIter {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => h₀
  | i + 1 => f (rnnDeepIter f N x h₀ i) (x (((i + 1 : ℕ) : ℝ) / (N : ℝ)))

@[simp, grind =]
lemma rnnDeepIter_zero {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m)) :
    rnnDeepIter f N x h₀ 0 = h₀ := rfl

@[simp, grind =]
lemma rnnDeepIter_succ {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    rnnDeepIter f N x h₀ (i + 1) =
      f (rnnDeepIter f N x h₀ i) (x (((i + 1 : ℕ) : ℝ) / (N : ℝ))) := rfl

/-- When $N = 1$ (zero intermediate sublayers inserted), the subdivided deep RNN recursion
recovers the standard integer-step recurrent iteration $h_{i+1} = f(h_i, x_{i+1})$. -/
lemma rnnDeepIter_one_succ {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    rnnDeepIter f 1 x h₀ (i + 1) =
      rnnAbstractStep f (rnnDeepIter f 1 x h₀ i) (x ((i + 1 : ℕ) : ℝ)) := by
  simp [rnnDeepIter, rnnAbstractStep]

/-- Near-identity (residual) hidden-to-hidden transition with step size $\delta t = N^{-1}$,
$f(h, x) = h + N^{-1} \Phi(h, x)$. -/
noncomputable def rnnResidualStep {m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  h + (N : ℝ)⁻¹ • Φ h x

lemma rnnResidualStep_def {m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    rnnResidualStep Φ N h x = h + (N : ℝ)⁻¹ • Φ h x := rfl

@[simp, grind =]
lemma rnnResidualStep_sub_self {m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    rnnResidualStep Φ N h x - h = (N : ℝ)⁻¹ • Φ h x :=
  add_sub_cancel_left h ((N : ℝ)⁻¹ • Φ h x)

/-- The scaled difference quotient of a single residual RNN sublayer step equals the vector field
$\Phi(h, x)$ whenever $N \ne 0$. -/
lemma rnnResidualStep_diffQuotient {m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {N : ℕ} (hN : N ≠ 0) (h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (N : ℝ) • (rnnResidualStep Φ N h x - h) = Φ h x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [rnnResidualStep_sub_self, smul_smul, mul_inv_cancel₀ hN', one_smul]

/-- Along the $N$-sublayer residual RNN recursion, the discrete difference quotient at substep
$i + 1$ equals the vector field evaluated at the previous hidden state and current input sample. -/
lemma rnnDeepIter_residual_diffQuotient {m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {N : ℕ} (hN : N ≠ 0) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (h₀ : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    (N : ℝ) • (rnnDeepIter (rnnResidualStep Φ N) N x h₀ (i + 1) -
      rnnDeepIter (rnnResidualStep Φ N) N x h₀ i) =
      Φ (rnnDeepIter (rnnResidualStep Φ N) N x h₀ i) (x (((i + 1 : ℕ) : ℝ) / (N : ℝ))) := by
  simpa only [rnnDeepIter_succ] using
    rnnResidualStep_diffQuotient Φ hN (rnnDeepIter (rnnResidualStep Φ N) N x h₀ i)
      (x (((i + 1 : ℕ) : ℝ) / (N : ℝ)))

/-- Helper: $-(N : \mathbb{R})^{-1} \to 0$ in the punctured neighborhood $\mathcal{N}_{\ne}(0)$ as
$N \to \infty$. -/
private lemma tendsto_neg_inv_natCast_nhdsNE_zero :
    Tendsto (fun N : ℕ ↦ -(N : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).neg
  · filter_upwards [eventually_ne_atTop 0] with N hN
    simp [Nat.cast_ne_zero.mpr hN]

/-- **Infinite-layer continuum limit (backward difference quotient)**: if a continuous-time hidden
trajectory $h : \mathbb{R} \to \mathbb{R}^m$ satisfies the NAED differential equation
$\frac{d}{dt} h(t) = \Phi(h(t), x(t))$ at time $t$, then as the number of sublayers $N \to \infty$,
the subdivided backward difference quotient $N (h(t) - h(t - N^{-1}))$ converges to
$\Phi(h(t), x(t))$. -/
theorem tendsto_rnnResidual_diffQuotient_of_hasDerivAt {m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (hh : HasDerivAt h (Φ (h t) (x t)) t) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) • (h t - h (t - (N : ℝ)⁻¹))) atTop (𝓝 (Φ (h t) (x t))) := by
  have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ • (h (t + u) - h t)) (𝓝[≠] 0) (𝓝 (Φ (h t) (x t))) := by
    simpa [slope_def_module] using hh.tendsto_slope_zero
  refine (hslope.comp tendsto_neg_inv_natCast_nhdsNE_zero).congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [inv_neg, inv_inv, neg_smul, ← smul_neg, neg_sub, ← sub_eq_add_neg]

/-- **Infinite-layer continuum limit (local residual truncation discrepancy)**: if $h$ satisfies
$\frac{d}{dt} h(t) = \Phi(h(t), x(t))$ at time $t$ and $\Phi(\cdot, x(t))$ is continuous at $h(t)$,
then the scaled one-step residual discrepancy
$N (h(t) - (h(t - N^{-1}) + N^{-1} \Phi(h(t - N^{-1}), x(t))))$ converges to $0$ as
$N \to \infty$. -/
theorem tendsto_rnnResidual_discrepancy_of_hasDerivAt {m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (hh : HasDerivAt h (Φ (h t) (x t)) t) (hΦ : ContinuousAt (fun w ↦ Φ w (x t)) (h t)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) • (h t - rnnResidualStep Φ N (h (t - (N : ℝ)⁻¹)) (x t)))
      atTop (𝓝 0) := by
  have hsub : Tendsto (fun N : ℕ ↦ t - (N : ℝ)⁻¹) atTop (𝓝 t) := by
    simpa using
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hΦ_lim : Tendsto (fun N : ℕ ↦ Φ (h (t - (N : ℝ)⁻¹)) (x t)) atTop (𝓝 (Φ (h t) (x t))) :=
    (hΦ.comp hh.continuousAt).tendsto.comp hsub
  have hdiff := (tendsto_rnnResidual_diffQuotient_of_hasDerivAt Φ x h t hh).sub hΦ_lim
  rw [sub_self] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  calc
    (N : ℝ) • (h t - h (t - (N : ℝ)⁻¹)) - Φ (h (t - (N : ℝ)⁻¹)) (x t)
      = (N : ℝ) • (h t - h (t - (N : ℝ)⁻¹)) -
          (N : ℝ) • ((N : ℝ)⁻¹ • Φ (h (t - (N : ℝ)⁻¹)) (x t)) := by
        rw [smul_smul, mul_inv_cancel₀ hN', one_smul]
    _ = (N : ℝ) • (h t - rnnResidualStep Φ N (h (t - (N : ℝ)⁻¹)) (x t)) := by
        rw [← smul_sub, sub_sub, rnnResidualStep_def]

/-! ### Section 2.1: Softmax Function, Fréchet Derivative, and $1$-Lipschitz Continuity -/

/-- The softmax map $\sigma : \mathbb{R}^{|\mathcal{Y}|} \to \mathbb{R}^{|\mathcal{Y}|}$ on the
Euclidean label space `EuclideanSpace ℝ Y`, defined componentwise by
$\sigma(z)_i = \frac{e^{z_i}}{\sum_{j \in Y} e^{z_j}}$. -/
noncomputable def softmax {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) :
    EuclideanSpace ℝ Y :=
  WithLp.toLp 2 ((Finset.univ : Finset Y).softmax z.ofLp)

lemma softmax_def {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) :
    softmax z = WithLp.toLp 2 fun i ↦ Real.exp (z.ofLp i) / ∑ j : Y, Real.exp (z.ofLp j) := rfl

@[simp, grind =]
lemma softmax_apply {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (i : Y) :
    softmax z i = Real.exp (z i) / ∑ j : Y, Real.exp (z j) := rfl

/-- When the label set $Y$ is nonempty, the softmax denominator $\sum_{j \in Y} e^{z_j}$ is
strictly positive. -/
lemma sum_exp_pos {Y : Type*} [Fintype Y] [Nonempty Y] (z : EuclideanSpace ℝ Y) :
    0 < ∑ j : Y, Real.exp (z j) :=
  Finset.sum_exp_pos Finset.univ_nonempty z.ofLp

/-- Every coordinate of `softmax z` is strictly positive. -/
lemma softmax_pos {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (i : Y) : 0 < softmax z i :=
  Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ z.ofLp i

/-- Every coordinate of `softmax z` is nonnegative. -/
lemma softmax_nonneg {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (i : Y) : 0 ≤ softmax z i :=
  Finset.softmax_nonneg Finset.univ z.ofLp i

/-- Every coordinate of `softmax z` is at most $1$. -/
lemma softmax_le_one {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (i : Y) : softmax z i ≤ 1 :=
  Finset.softmax_le_one z.ofLp (Finset.mem_univ i)

/-- The coordinates of `softmax z` sum to $1$ whenever the label set $Y$ is nonempty. -/
@[grind =]
lemma sum_softmax {Y : Type*} [Fintype Y] [Nonempty Y] (z : EuclideanSpace ℝ Y) :
    ∑ i : Y, softmax z i = 1 :=
  Finset.sum_softmax Finset.univ_nonempty z.ofLp

/-- Translation invariance of softmax under uniform scalar shifts $z \mapsto z + c \mathbf{1}$. -/
lemma softmax_add_const {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (c : ℝ) :
    softmax (z + WithLp.toLp 2 fun _ ↦ c) = softmax z := by
  ext i
  exact congrFun (Finset.softmax_add_const Finset.univ z.ofLp c) i

/-- Log-sum-exp identity for individual coordinates of `softmax`. -/
lemma log_softmax_eq {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (j : Y) :
    Real.log (softmax z j) = z j - Real.log (∑ k : Y, Real.exp (z k)) :=
  Finset.log_softmax ⟨j, Finset.mem_univ j⟩ z.ofLp j

/-- Coordinate continuous linear form for the Fréchet derivative of `softmax` at `z`:
$v \mapsto \sigma(z)_i (v_i - \sum_{j \in Y} \sigma(z)_j v_j)$. -/
noncomputable def softmaxFDerivCoord {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (i : Y) :
    EuclideanSpace ℝ Y →L[ℝ] ℝ :=
  softmax z i • ((EuclideanSpace.proj i : EuclideanSpace ℝ Y →L[ℝ] ℝ) -
    ∑ j : Y, softmax z j • (EuclideanSpace.proj j : EuclideanSpace ℝ Y →L[ℝ] ℝ))

@[simp, grind =]
lemma softmaxFDerivCoord_apply {Y : Type*} [Fintype Y] (z v : EuclideanSpace ℝ Y) (i : Y) :
    softmaxFDerivCoord z i v = softmax z i * (v i - ∑ j : Y, softmax z j * v j) := by
  simp [softmaxFDerivCoord, smul_eq_mul]

/-- The Fréchet derivative
$D\sigma(z) : \mathbb{R}^{|\mathcal{Y}|} \to_L \mathbb{R}^{|\mathcal{Y}|}$ of the softmax function
at $z$, acting by $(D\sigma(z) v)_i = \sigma(z)_i (v_i - \sum_{j \in Y} \sigma(z)_j v_j)$. -/
noncomputable def softmaxFDeriv {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) :
    EuclideanSpace ℝ Y →L[ℝ] EuclideanSpace ℝ Y :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Y ↦ ℝ)).symm.toContinuousLinearMap.comp
    (((Finset.univ : Finset Y).softmaxJacobian z.ofLp).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Y ↦ ℝ)).toContinuousLinearMap)

lemma softmaxFDeriv_def {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) :
    softmaxFDeriv z =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Y ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (softmaxFDerivCoord z)) := by
  ext v i
  simp [softmaxFDeriv, softmaxFDerivCoord, Finset.softmax_apply, softmax_apply]

@[simp, grind =]
lemma softmaxFDeriv_apply {Y : Type*} [Fintype Y] (z v : EuclideanSpace ℝ Y) (i : Y) :
    softmaxFDeriv z v i = softmax z i * (v i - ∑ j : Y, softmax z j * v j) := by
  simp [softmaxFDeriv, Finset.softmax_apply, softmax_apply]

/-- Fréchet derivative of the $j$-th log-softmax coordinate $z \mapsto \log(\sigma(z)_j)$:
$v \mapsto v_j - \sum_{k \in Y} \sigma(z)_k v_k$. -/
theorem hasFDerivAt_log_softmax_apply {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (j : Y) :
    HasFDerivAt (fun w : EuclideanSpace ℝ Y ↦ Real.log (softmax w j))
      ((EuclideanSpace.proj j : EuclideanSpace ℝ Y →L[ℝ] ℝ) -
        ∑ k : Y, softmax z k • (EuclideanSpace.proj k : EuclideanSpace ℝ Y →L[ℝ] ℝ)) z := by
  let ofL : EuclideanSpace ℝ Y →L[ℝ] (Y → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Y ↦ ℝ)).toContinuousLinearMap
  have h_lse :=
    (Finset.hasFDerivAt_logSumExp
      (⟨j, Finset.mem_univ j⟩ : (Finset.univ : Finset Y).Nonempty) z.ofLp).comp
      z ofL.hasFDerivAt
  have h_sub := (EuclideanSpace.proj j : EuclideanSpace ℝ Y →L[ℝ] ℝ).hasFDerivAt.fun_sub h_lse
  have h_fun : (fun w : EuclideanSpace ℝ Y ↦ w j - (Finset.univ : Finset Y).logSumExp w.ofLp) =
      fun w : EuclideanSpace ℝ Y ↦ Real.log (softmax w j) :=
    funext fun w ↦ (log_softmax_eq w j).symm
  dsimp only [EuclideanSpace.coe_proj, Function.comp_def] at h_sub
  rw [h_fun] at h_sub
  refine h_sub.congr_fderiv ?_
  ext v
  simp [ofL, Finset.softmax_apply, softmax_apply]

/-- Coordinate Fréchet differentiability of the $i$-th component of `softmax`. -/
theorem hasFDerivAt_softmax_apply {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (i : Y) :
    HasFDerivAt (fun w : EuclideanSpace ℝ Y ↦ softmax w i) (softmaxFDerivCoord z i) z := by
  let ofL : EuclideanSpace ℝ Y →L[ℝ] (Y → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Y ↦ ℝ)).toContinuousLinearMap
  have h :=
    (Finset.hasFDerivAt_softmax_apply
      (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset Y).Nonempty) z.ofLp i).comp
      z ofL.hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  simp [ofL, softmaxFDerivCoord, Finset.softmax_apply, softmax_apply]

/-- Exact Fréchet derivative of `softmax` on `EuclideanSpace ℝ Y`. -/
theorem hasFDerivAt_softmax {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) :
    HasFDerivAt softmax (softmaxFDeriv z) z := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have h_const : softmax = fun _ : EuclideanSpace ℝ Y ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    have h_fderiv : softmaxFDeriv z = 0 := by ext v i; exact hY.elim i
    rw [h_const, h_fderiv]
    exact hasFDerivAt_const 0 z
  · exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Y ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp z
      ((Finset.hasFDerivAt_softmax Finset.univ_nonempty z.ofLp).comp z
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Y ↦ ℝ)).toContinuousLinearMap.hasFDerivAt)

/-- `softmax` is everywhere Fréchet differentiable on `EuclideanSpace ℝ Y`. -/
theorem differentiable_softmax {Y : Type*} [Fintype Y] : Differentiable ℝ (softmax (Y := Y)) :=
  fun z ↦ (hasFDerivAt_softmax z).differentiableAt

@[simp, grind =]
lemma fderiv_softmax {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) :
    fderiv ℝ softmax z = softmaxFDeriv z :=
  (hasFDerivAt_softmax z).fderiv

/-- For every $z, v \in \mathbb{R}^{|\mathcal{Y}|}$, the Euclidean norm of $D\sigma(z) v$ satisfies
$\|D\sigma(z) v\|_2 \le \|v\|_2$. -/
theorem norm_softmaxFDeriv_apply_le {Y : Type*} [Fintype Y] (z v : EuclideanSpace ℝ Y) :
    ‖softmaxFDeriv z v‖ ≤ ‖v‖ :=
  Finset.norm_softmaxJacobian_euclidean_le z.ofLp v

/-- The operator norm of the Fréchet derivative of `softmax` is bounded by $1$ everywhere. -/
theorem norm_softmaxFDeriv_le_one {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) :
    ‖softmaxFDeriv z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [one_mul] using norm_softmaxFDeriv_apply_le z v

/-- The nnnorm of the Fréchet derivative of `softmax` is bounded by $1$ everywhere. -/
theorem nnnorm_softmaxFDeriv_le_one {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) :
    ‖softmaxFDeriv z‖₊ ≤ 1 :=
  norm_softmaxFDeriv_le_one z

/-- `softmax` is globally $1$-Lipschitz on `EuclideanSpace ℝ Y` with respect to the Euclidean
norm. -/
theorem lipschitzWith_one_softmax {Y : Type*} [Fintype Y] : LipschitzWith 1 (softmax (Y := Y)) :=
  Finset.lipschitzWith_softmax_euclidean

/-- Euclidean norm Lipschitz inequality for `softmax`:
$\|\sigma(z_1) - \sigma(z_2)\|_2 \le \|z_1 - z_2\|_2$. -/
theorem norm_softmax_sub_le {Y : Type*} [Fintype Y] (z₁ z₂ : EuclideanSpace ℝ Y) :
    ‖softmax z₁ - softmax z₂‖ ≤ ‖z₁ - z₂‖ := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    lipschitzWith_one_softmax.dist_le_mul z₁ z₂

/-! ### Section 2.1: NAED Dictionary Map, Vector Field, Readout, and Cross-Entropy Loss -/

/-- The dictionary feature map $\Xi : \mathbb{R}^m \to \mathbb{R}^d$ assembling scalar dictionary
functions $\xi_1, \dots, \xi_d : \mathbb{R}^m \to \mathbb{R}$ into a Euclidean vector
$\Xi(h) = (\xi_1(h), \dots, \xi_d(h))$. -/
def naedDictMap {m d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ξ j h

lemma naedDictMap_def {m d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h : EuclideanSpace ℝ (Fin m)) : naedDictMap ξ h = WithLp.toLp 2 fun j ↦ ξ j h := rfl

@[simp, grind =]
lemma naedDictMap_apply {m d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h : EuclideanSpace ℝ (Fin m)) (j : Fin d) : naedDictMap ξ h j = ξ j h := rfl

/-- The NAED right-hand side vector field $\Phi(h, x; \beta, B) = \beta \Xi(h) + B x$. -/
def naedVectorField {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  β (naedDictMap ξ h) + B x

lemma naedVectorField_def {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    naedVectorField ξ β B h x = β (naedDictMap ξ h) + B x := rfl

@[simp, grind =]
lemma naedVectorField_sub_same_input {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₁ h₂ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    naedVectorField ξ β B h₁ x - naedVectorField ξ β B h₂ x =
      β (naedDictMap ξ h₁ - naedDictMap ξ h₂) := by
  simp [naedVectorField, map_sub]

/-- The NAED softmax readout layer $\hat{y} = \sigma(A h + b)$ mapping a terminal hidden state
$h(T) \in \mathbb{R}^m$ to a predicted probability distribution over classes $Y$. -/
noncomputable def naedReadout {m : ℕ} {Y : Type*} [Fintype Y]
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ Y :=
  softmax (A h + b)

lemma naedReadout_def {m : ℕ} {Y : Type*} [Fintype Y]
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h : EuclideanSpace ℝ (Fin m)) :
    naedReadout A b h = softmax (A h + b) := rfl

@[simp, grind =]
lemma naedReadout_apply {m : ℕ} {Y : Type*} [Fintype Y]
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h : EuclideanSpace ℝ (Fin m)) (i : Y) :
    naedReadout A b h i = softmax (A h + b) i := rfl

/-- The coordinates of `naedReadout A b h` are strictly positive and sum to $1$ when $Y$ is
nonempty. -/
@[grind =]
lemma sum_naedReadout {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Y, naedReadout A b h i = 1 :=
  sum_softmax (A h + b)

/-- The NAED readout $\hat{y}(h) = \sigma(A h + b)$ is Lipschitz continuous with Lipschitz
constant $\|A\|$. -/
theorem norm_naedReadout_sub_le {m : ℕ} {Y : Type*} [Fintype Y]
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₁ h₂ : EuclideanSpace ℝ (Fin m)) :
    ‖naedReadout A b h₁ - naedReadout A b h₂‖ ≤ ‖A‖ * ‖h₁ - h₂‖ := by
  calc
    ‖naedReadout A b h₁ - naedReadout A b h₂‖
      ≤ ‖(A h₁ + b) - (A h₂ + b)‖ := norm_softmax_sub_le (A h₁ + b) (A h₂ + b)
    _ = ‖A (h₁ - h₂)‖ := by rw [add_sub_add_right_eq_sub, ← map_sub]
    _ ≤ ‖A‖ * ‖h₁ - h₂‖ := A.le_opNorm (h₁ - h₂)

/-- `naedReadout A b` is `‖A‖₊`-Lipschitz on `EuclideanSpace ℝ (Fin m)`. -/
theorem lipschitzWith_naedReadout {m : ℕ} {Y : Type*} [Fintype Y]
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y) :
    LipschitzWith ‖A‖₊ (naedReadout A b) :=
  LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ by
    simpa only [dist_eq_norm, coe_nnNorm] using norm_naedReadout_sub_le A b h₁ h₂

/-- Predicate asserting that $h : \mathbb{R} \to \mathbb{R}^m$ solves the NAED initial value
problem $\frac{d}{dt} h(t) = \beta \Xi(h(t)) + B x(t)$ on a time domain $S \subseteq \mathbb{R}$
with initial condition $h(0) = h_0$. -/
structure IsNAEDSolutionOn {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m)) (S : Set ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- The trajectory satisfies the initial condition $h(0) = h_0$. -/
  init : h 0 = h₀
  /-- The trajectory is continuous on the time domain $S$. -/
  continuousOn : ContinuousOn h S
  /-- At every $t \in S$, $h$ has derivative within $S$ equal to $\Phi(h(t), x(t); \beta, B)$. -/
  hasDerivWithinAt : ∀ t ∈ S, HasDerivWithinAt h (naedVectorField ξ β B (h t) (x t)) S t

lemma isNAEDSolutionOn_iff {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m)) (S : Set ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsNAEDSolutionOn ξ β B x h₀ S h ↔
      h 0 = h₀ ∧ ContinuousOn h S ∧
        ∀ t ∈ S, HasDerivWithinAt h (naedVectorField ξ β B (h t) (x t)) S t :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Smart constructor for `IsNAEDSolutionOn` deducing `ContinuousOn h S` automatically from
`HasDerivWithinAt`. -/
lemma IsNAEDSolutionOn.of_hasDerivWithinAt {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {h₀ : EuclideanSpace ℝ (Fin m)} {S : Set ℝ}
    {h : ℝ → EuclideanSpace ℝ (Fin m)} (hinit : h 0 = h₀)
    (hderiv : ∀ t ∈ S, HasDerivWithinAt h (naedVectorField ξ β B (h t) (x t)) S t) :
    IsNAEDSolutionOn ξ β B x h₀ S h :=
  ⟨hinit, HasDerivWithinAt.continuousOn hderiv, hderiv⟩

/-- Restriction of an NAED solution to a smaller time domain $S' \subseteq S$. -/
lemma IsNAEDSolutionOn.mono {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {h₀ : EuclideanSpace ℝ (Fin m)} {S S' : Set ℝ}
    {h : ℝ → EuclideanSpace ℝ (Fin m)}
    (hh : IsNAEDSolutionOn ξ β B x h₀ S h) (hsub : S' ⊆ S) :
    IsNAEDSolutionOn ξ β B x h₀ S' h :=
  ⟨hh.init, hh.continuousOn.mono hsub, fun t ht ↦ (hh.hasDerivWithinAt t (hsub ht)).mono hsub⟩

/-- Per-sample cross-entropy loss $-\sum_{j \in Y} y_j \log \sigma(z)_j$ between a target label
distribution $y \in \mathbb{R}^{|\mathcal{Y}|}$ and logit vector $z = A h(T) + b$. -/
noncomputable def naedSampleLoss {Y : Type*} [Fintype Y] (y z : EuclideanSpace ℝ Y) : ℝ :=
  - ∑ j : Y, y.ofLp j * Real.log ((softmax z).ofLp j)

lemma naedSampleLoss_def {Y : Type*} [Fintype Y] (y z : EuclideanSpace ℝ Y) :
    naedSampleLoss y z = - ∑ j : Y, y j * Real.log (softmax z j) := rfl

/-- Algebraic decomposition of the per-sample cross-entropy loss in terms of the log-sum-exp
partition function and linear logit pairing. -/
lemma naedSampleLoss_eq_sub_log_sum_exp {Y : Type*} [Fintype Y]
    (y z : EuclideanSpace ℝ Y) :
    naedSampleLoss y z =
      (∑ j : Y, y j) * Real.log (∑ k : Y, Real.exp (z k)) - ∑ j : Y, y j * z j := by
  rw [naedSampleLoss_def]
  simp_rw [log_softmax_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- When $y$ is a probability distribution ($\sum_{j \in Y} y_j = 1$), the per-sample
cross-entropy loss simplifies to $\log(\sum_{k \in Y} e^{z_k}) - \sum_{j \in Y} y_j z_j$. -/
lemma naedSampleLoss_of_sum_eq_one {Y : Type*} [Fintype Y]
    (y z : EuclideanSpace ℝ Y) (hy : ∑ j : Y, y j = 1) :
    naedSampleLoss y z = Real.log (∑ k : Y, Real.exp (z k)) - ∑ j : Y, y j * z j := by
  rw [naedSampleLoss_eq_sub_log_sum_exp, hy, one_mul]

/-- The per-sample cross-entropy loss is nonnegative whenever the target label weights $y_j$ are
nonnegative. -/
lemma naedSampleLoss_nonneg {Y : Type*} [Fintype Y]
    (y z : EuclideanSpace ℝ Y) (hy : ∀ j : Y, 0 ≤ y j) : 0 ≤ naedSampleLoss y z := by
  rw [naedSampleLoss_def, neg_nonneg]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy j)
    (Real.log_nonpos (softmax_nonneg z j) (softmax_le_one z j))

/-- Dataset cross-entropy loss objective
$J(\Theta) = -\frac{1}{N} \sum_{i \in [N]} \sum_{j \in \mathcal{Y}}
  [y_i]_j \log[\sigma(A h_i(T_i) + b)]_j$. -/
noncomputable def naedLoss {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, naedSampleLoss (y i) (A (hT i) + b)

lemma naedLoss_def {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) :
    naedLoss y A b hT = (N : ℝ)⁻¹ * ∑ i : Fin N, naedSampleLoss (y i) (A (hT i) + b) := rfl

/-! ### Section 2.1 & Appendix A: Local Existence and Uniqueness (Theorem 2.1) -/

/-- Helper: $\sqrt{d} \le d$ for every natural number $d : \mathbb{N}$. -/
private lemma sqrt_natCast_le (d : ℕ) : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
  exact_mod_cast Nat.le_self_pow two_ne_zero d

/-- If every dictionary element $\xi_i$ ($i \in \mathrm{Fin}\ d$) is $\mathcal{L}$-Lipschitz on
$K \subseteq \mathbb{R}^m$, then the vector dictionary map $\Xi : \mathbb{R}^m \to \mathbb{R}^d$
satisfies $\|\Xi(h_1) - \Xi(h_2)\|_2 \le \sqrt{d}\,\mathcal{L}\|h_1 - h_2\|_2 \le
d\,\mathcal{L}\|h_1 - h_2\|_2$ for all $h_1, h_2 \in K$. -/
theorem norm_naedDictMap_sub_le {m d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    {K : Set (EuclideanSpace ℝ (Fin m))} {L : ℝ} (hL : 0 ≤ L)
    (hξ : ∀ i : Fin d, ∀ h₁ ∈ K, ∀ h₂ ∈ K, |ξ i h₁ - ξ i h₂| ≤ L * ‖h₁ - h₂‖)
    {h₁ h₂ : EuclideanSpace ℝ (Fin m)} (hh₁ : h₁ ∈ K) (hh₂ : h₂ ∈ K) :
    ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ Real.sqrt (d : ℝ) * L * ‖h₁ - h₂‖ ∧
      Real.sqrt (d : ℝ) * L * ‖h₁ - h₂‖ ≤ (d : ℝ) * L * ‖h₁ - h₂‖ := by
  refine ⟨?_, by gcongr; exact sqrt_natCast_le d⟩
  have h_rhs_nonneg : 0 ≤ Real.sqrt (d : ℝ) * L * ‖h₁ - h₂‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) h_rhs_nonneg, EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i : Fin d, ((naedDictMap ξ h₁ - naedDictMap ξ h₂) i) ^ 2
      = ∑ i : Fin d, |ξ i h₁ - ξ i h₂| ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [PiLp.sub_apply, naedDictMap_apply, naedDictMap_apply, sq_abs]
    _ ≤ ∑ _i : Fin d, (L * ‖h₁ - h₂‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (hξ i h₁ hh₁ h₂ hh₂)
    _ = (d : ℝ) * (L * ‖h₁ - h₂‖) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Real.sqrt (d : ℝ) * L * ‖h₁ - h₂‖) ^ 2 := by
        nth_rw 1 [← Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Appendix A local Lipschitz estimate for the NAED vector field $\Phi(h, x_t; \beta, B)$ on
$K \subseteq \mathbb{R}^m$: if each $\xi_i$ is $\mathcal{L}$-Lipschitz on $K$, then
$\|\Phi(h_1, x_t) - \Phi(h_2, x_t)\| \le \sqrt{d}\,\mathcal{L}\|\beta\|\|h_1 - h_2\| \le
d\,\mathcal{L}\|\beta\|\|h_1 - h_2\|$. -/
theorem norm_naedVectorField_sub_le {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin m))} {L : ℝ} (hL : 0 ≤ L)
    (hξ : ∀ i : Fin d, ∀ h₁ ∈ K, ∀ h₂ ∈ K, |ξ i h₁ - ξ i h₂| ≤ L * ‖h₁ - h₂‖)
    {h₁ h₂ : EuclideanSpace ℝ (Fin m)} (hh₁ : h₁ ∈ K) (hh₂ : h₂ ∈ K)
    (x_t : EuclideanSpace ℝ (Fin n)) :
    ‖naedVectorField ξ β B h₁ x_t - naedVectorField ξ β B h₂ x_t‖ ≤
        Real.sqrt (d : ℝ) * L * ‖β‖ * ‖h₁ - h₂‖ ∧
      Real.sqrt (d : ℝ) * L * ‖β‖ * ‖h₁ - h₂‖ ≤ (d : ℝ) * L * ‖β‖ * ‖h₁ - h₂‖ := by
  obtain ⟨h₁_bound, h₂_bound⟩ := norm_naedDictMap_sub_le ξ hL hξ hh₁ hh₂
  refine ⟨?_, ?_⟩
  · calc
      ‖naedVectorField ξ β B h₁ x_t - naedVectorField ξ β B h₂ x_t‖
        = ‖β (naedDictMap ξ h₁ - naedDictMap ξ h₂)‖ := by rw [naedVectorField_sub_same_input]
      _ ≤ ‖β‖ * ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ := β.le_opNorm _
      _ ≤ ‖β‖ * (Real.sqrt (d : ℝ) * L * ‖h₁ - h₂‖) :=
          mul_le_mul_of_nonneg_left h₁_bound (norm_nonneg β)
      _ = Real.sqrt (d : ℝ) * L * ‖β‖ * ‖h₁ - h₂‖ := by ring
  · calc
      Real.sqrt (d : ℝ) * L * ‖β‖ * ‖h₁ - h₂‖
        = ‖β‖ * (Real.sqrt (d : ℝ) * L * ‖h₁ - h₂‖) := by ring
      _ ≤ ‖β‖ * ((d : ℝ) * L * ‖h₁ - h₂‖) := mul_le_mul_of_nonneg_left h₂_bound (norm_nonneg β)
      _ = (d : ℝ) * L * ‖β‖ * ‖h₁ - h₂‖ := by ring

/-- `LipschitzOnWith` form of the Appendix A local Lipschitz bound for `naedVectorField`. -/
lemma lipschitzOnWith_naedVectorField {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin m))} {L : ℝ} (hL : 0 ≤ L)
    (hξ : ∀ i : Fin d, ∀ h₁ ∈ K, ∀ h₂ ∈ K, |ξ i h₁ - ξ i h₂| ≤ L * ‖h₁ - h₂‖)
    (x_t : EuclideanSpace ℝ (Fin n)) :
    LipschitzOnWith ⟨(d : ℝ) * L * ‖β‖, by positivity⟩
      (fun h ↦ naedVectorField ξ β B h x_t) K := by
  refine LipschitzOnWith.of_dist_le_mul fun h₁ hh₁ h₂ hh₂ ↦ ?_
  simp only [dist_eq_norm]
  have hbound := norm_naedVectorField_sub_le ξ β B hL hξ hh₁ hh₂ x_t
  exact hbound.1.trans hbound.2

/-- Unconditional forward uniqueness helper on $[0, b]$: if $h$ solves the NAED IVP on $[0, b]$
and stays in $\overline{B}_{r/2}(h_0)$ while $\overline{B}_r(h_0) \subseteq K$ ($r > 0$), then
any solution $h'$ on $[0, b]$ agrees with $h$ on $[0, b]$ without assuming a priori that
$h'$ takes values in $K$. -/
private lemma naed_unique_on_Icc_right {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin m))} {r L b : ℝ}
    (hr : 0 < r) (hK_ball : closedBall h₀ r ⊆ K) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hξ : ∀ i : Fin d, ∀ h₁ ∈ K, ∀ h₂ ∈ K, |ξ i h₁ - ξ i h₂| ≤ L * ‖h₁ - h₂‖)
    {h h' : ℝ → EuclideanSpace ℝ (Fin m)} (hh : IsNAEDSolutionOn ξ β B x h₀ (Icc 0 b) h)
    (hh_ball : ∀ t ∈ Icc 0 b, h t ∈ closedBall h₀ (r / 2))
    (hh' : IsNAEDSolutionOn ξ β B x h₀ (Icc 0 b) h') : EqOn h' h (Icc 0 b) := by
  have hh_in_K : ∀ t ∈ Icc 0 b, h t ∈ K := fun t ht ↦
    hK_ball (closedBall_subset_closedBall (by linarith) (hh_ball t ht))
  have h_loc_unique : ∀ t₁ ∈ Icc 0 b, (∀ s ∈ Ico 0 t₁, h' s ∈ K) → EqOn h' h (Icc 0 t₁) := by
    intro t₁ ht₁ hh'_K
    have hsub : Icc 0 t₁ ⊆ Icc 0 b := Icc_subset_Icc_right ht₁.2
    refine ODE_solution_unique_of_mem_Icc_right
      (v := fun t w ↦ naedVectorField ξ β B w (x t)) (s := fun _ ↦ K)
      (K := ⟨(d : ℝ) * L * ‖β‖, by positivity⟩)
      (fun t _ ↦ lipschitzOnWith_naedVectorField ξ β B hL hξ (x t))
      (hh'.continuousOn.mono hsub)
      (fun t ht ↦ ((hh'.hasDerivWithinAt t (hsub (Ico_subset_Icc_self ht))).mono hsub)
        |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) hh'_K
      (hh.continuousOn.mono hsub)
      (fun t ht ↦ ((hh.hasDerivWithinAt t (hsub (Ico_subset_Icc_self ht))).mono hsub)
        |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht ↦ hh_in_K t (hsub (Ico_subset_Icc_self ht))) (hh'.init.trans hh.init.symm)
  let S : Set ℝ := (fun t ↦ ‖h' t - h₀‖) ⁻¹' Ici r ∩ Icc 0 b
  by_cases hS : S.Nonempty
  · exfalso
    have hS_closed : IsClosed S := by
      have hcont : ContinuousOn (fun t ↦ ‖h' t - h₀‖) (Icc 0 b) :=
        (hh'.continuousOn.sub continuousOn_const).norm
      dsimp only [S]; rw [Set.inter_comm]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.2.1⟩
    have ht_mem : sInf S ∈ S := hS_closed.csInf_mem hS hS_bdd
    have ht_Icc : sInf S ∈ Icc 0 b := ht_mem.2
    have h_before : ∀ s ∈ Ico 0 (sInf S), h' s ∈ K := fun s hs ↦ by
      have hs_not : s ∉ S := notMem_of_lt_csInf hs.2 hS_bdd
      have hs_Icc : s ∈ Icc 0 b := ⟨hs.1, hs.2.le.trans ht_Icc.2⟩
      have hs_lt : ‖h' s - h₀‖ < r := by
        by_contra hge; exact hs_not ⟨not_lt.mp hge, hs_Icc⟩
      exact hK_ball (mem_closedBall_iff_norm.mpr hs_lt.le)
    have heq : h' (sInf S) = h (sInf S) :=
      h_loc_unique (sInf S) ht_Icc h_before ⟨ht_Icc.1, le_rfl⟩
    have h_ge : r ≤ ‖h' (sInf S) - h₀‖ := ht_mem.1
    have h_le : ‖h (sInf S) - h₀‖ ≤ r / 2 :=
      mem_closedBall_iff_norm.mp (hh_ball (sInf S) ht_Icc)
    linarith [heq ▸ h_ge]
  · rw [not_nonempty_iff_eq_empty] at hS
    refine h_loc_unique b ⟨hb, le_rfl⟩ fun s hs ↦ ?_
    have hs_lt : ‖h' s - h₀‖ < r := by
      by_contra hge
      have : s ∈ S := ⟨not_lt.mp hge, Ico_subset_Icc_self hs⟩
      rw [hS] at this; exact this
    exact hK_ball (mem_closedBall_iff_norm.mpr hs_lt.le)

/-- Unconditional backward uniqueness helper on $[-b, 0]$: if $h$ solves the NAED IVP on $[-b, 0]$
and stays in $\overline{B}_{r/2}(h_0)$ while $\overline{B}_r(h_0) \subseteq K$ ($r > 0$), then
any solution $h'$ on $[-b, 0]$ agrees with $h$ on $[-b, 0]$. -/
private lemma naed_unique_on_Icc_left {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin m))} {r L b : ℝ}
    (hr : 0 < r) (hK_ball : closedBall h₀ r ⊆ K) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hξ : ∀ i : Fin d, ∀ h₁ ∈ K, ∀ h₂ ∈ K, |ξ i h₁ - ξ i h₂| ≤ L * ‖h₁ - h₂‖)
    {h h' : ℝ → EuclideanSpace ℝ (Fin m)} (hh : IsNAEDSolutionOn ξ β B x h₀ (Icc (-b) 0) h)
    (hh_ball : ∀ t ∈ Icc (-b) 0, h t ∈ closedBall h₀ (r / 2))
    (hh' : IsNAEDSolutionOn ξ β B x h₀ (Icc (-b) 0) h') : EqOn h' h (Icc (-b) 0) := by
  have hh_in_K : ∀ t ∈ Icc (-b) 0, h t ∈ K := fun t ht ↦
    hK_ball (closedBall_subset_closedBall (by linarith) (hh_ball t ht))
  have h_loc_unique : ∀ t₁ ∈ Icc (-b) 0, (∀ s ∈ Ioc t₁ 0, h' s ∈ K) → EqOn h' h (Icc t₁ 0) := by
    intro t₁ ht₁ hh'_K
    have hsub : Icc t₁ 0 ⊆ Icc (-b) 0 := Icc_subset_Icc_left ht₁.1
    refine ODE_solution_unique_of_mem_Icc_left
      (v := fun t w ↦ naedVectorField ξ β B w (x t)) (s := fun _ ↦ K)
      (K := ⟨(d : ℝ) * L * ‖β‖, by positivity⟩)
      (fun t _ ↦ lipschitzOnWith_naedVectorField ξ β B hL hξ (x t))
      (hh'.continuousOn.mono hsub)
      (fun t ht ↦ ((hh'.hasDerivWithinAt t (hsub (Ioc_subset_Icc_self ht))).mono hsub)
        |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht)) hh'_K
      (hh.continuousOn.mono hsub)
      (fun t ht ↦ ((hh.hasDerivWithinAt t (hsub (Ioc_subset_Icc_self ht))).mono hsub)
        |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht ↦ hh_in_K t (hsub (Ioc_subset_Icc_self ht))) (hh'.init.trans hh.init.symm)
  let S : Set ℝ := (fun t ↦ ‖h' t - h₀‖) ⁻¹' Ici r ∩ Icc (-b) 0
  by_cases hS : S.Nonempty
  · exfalso
    have hS_closed : IsClosed S := by
      have hcont : ContinuousOn (fun t ↦ ‖h' t - h₀‖) (Icc (-b) 0) :=
        (hh'.continuousOn.sub continuousOn_const).norm
      dsimp only [S]; rw [Set.inter_comm]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddAbove S := ⟨0, fun t ht ↦ ht.2.2⟩
    have ht_mem : sSup S ∈ S := hS_closed.csSup_mem hS hS_bdd
    have ht_Icc : sSup S ∈ Icc (-b) 0 := ht_mem.2
    have h_after : ∀ s ∈ Ioc (sSup S) 0, h' s ∈ K := fun s hs ↦ by
      have hs_not : s ∉ S := notMem_of_csSup_lt hs.1 hS_bdd
      have hs_Icc : s ∈ Icc (-b) 0 := ⟨ht_Icc.1.trans hs.1.le, hs.2⟩
      have hs_lt : ‖h' s - h₀‖ < r := by
        by_contra hge; exact hs_not ⟨not_lt.mp hge, hs_Icc⟩
      exact hK_ball (mem_closedBall_iff_norm.mpr hs_lt.le)
    have heq : h' (sSup S) = h (sSup S) :=
      h_loc_unique (sSup S) ht_Icc h_after ⟨le_rfl, ht_Icc.2⟩
    have h_ge : r ≤ ‖h' (sSup S) - h₀‖ := ht_mem.1
    have h_le : ‖h (sSup S) - h₀‖ ≤ r / 2 :=
      mem_closedBall_iff_norm.mp (hh_ball (sSup S) ht_Icc)
    linarith [heq ▸ h_ge]
  · rw [not_nonempty_iff_eq_empty] at hS
    refine h_loc_unique (-b) ⟨le_rfl, by linarith⟩ fun s hs ↦ ?_
    have hs_lt : ‖h' s - h₀‖ < r := by
      by_contra hge
      have : s ∈ S := ⟨not_lt.mp hge, Ioc_subset_Icc_self hs⟩
      rw [hS] at this; exact this
    exact hK_ball (mem_closedBall_iff_norm.mpr hs_lt.le)

/-- Internal Picard-Lindelöf construction on $[-\varepsilon, \varepsilon]$ keeping the trajectory
inside $\overline{B}_{r/2}(h_0) \subseteq \overline{B}_r(h_0) \subseteq K$. -/
private lemma naed_exists_local_solution_ball_half {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin m))} {r a L : ℝ}
    (hr : 0 < r) (hK_ball : closedBall h₀ r ⊆ K) (ha : 0 < a) (hx : ContinuousOn x (Icc (-a) a))
    (hL : 0 ≤ L) (hξ : ∀ i : Fin d, ∀ h₁ ∈ K, ∀ h₂ ∈ K, |ξ i h₁ - ξ i h₂| ≤ L * ‖h₁ - h₂‖) :
    ∃ ε > 0, ε ≤ a ∧ ∃ h : ℝ → EuclideanSpace ℝ (Fin m),
      IsNAEDSolutionOn ξ β B x h₀ (Icc (-ε) ε) h ∧ ∀ t, h t ∈ closedBall h₀ (r / 2) := by
  have hBx_cont : ContinuousOn (fun t ↦ ‖B (x t)‖) (Icc (-a) a) :=
    (B.continuous.comp_continuousOn hx).norm
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hBx_cont
  set K_lip : ℝ := (d : ℝ) * L * ‖β‖
  have hK_lip_nonneg : 0 ≤ K_lip := by positivity
  set M : ℝ := max 1 (K_lip * (r / 2) + ‖β (naedDictMap ξ h₀)‖ + max 0 Mx)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε : ℝ := min a ((r / 2) / M)
  have hε_pos : 0 < ε := lt_min ha (by positivity)
  have hε_le_a : ε ≤ a := min_le_left _ _
  have hIcc_sub : Icc (-ε) ε ⊆ Icc (-a) a := Icc_subset_Icc (neg_le_neg hε_le_a) hε_le_a
  have hball_half_sub : closedBall h₀ (r / 2) ⊆ K :=
    (closedBall_subset_closedBall (by linarith)).trans hK_ball
  let t₀ : Icc (-ε) ε := ⟨0, by linarith, by linarith⟩
  let r_half_nn : ℝ≥0 := ⟨r / 2, by positivity⟩
  let M_nn : ℝ≥0 := ⟨M, hM_pos.le⟩
  let K_nn : ℝ≥0 := ⟨K_lip, hK_lip_nonneg⟩
  have hPL : IsPicardLindelof (fun t w ↦ naedVectorField ξ β B w (x t))
      t₀ h₀ r_half_nn 0 M_nn K_nn := by
    refine
      { lipschitzOnWith := fun t _ ↦
          (lipschitzOnWith_naedVectorField ξ β B hL hξ (x t)).mono hball_half_sub
        continuousOn := fun w _ ↦
          continuousOn_const.add (B.continuous.comp_continuousOn (hx.mono hIcc_sub))
        norm_le := fun t ht w hw ↦ ?_
        mul_max_le := ?_ }
    · have hw_K : w ∈ K := hball_half_sub hw
      have hh₀_K : h₀ ∈ K := hK_ball (mem_closedBall_self hr.le)
      have h_diff := norm_naedVectorField_sub_le ξ β B hL hξ hw_K hh₀_K (x t)
      have h_lip : ‖naedVectorField ξ β B w (x t) - naedVectorField ξ β B h₀ (x t)‖ ≤
          K_lip * (r / 2) :=
        (h_diff.1.trans h_diff.2).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw) hK_lip_nonneg)
      have h_Bx : ‖B (x t)‖ ≤ max 0 Mx := by
        have hMx_t := hMx t (hIcc_sub ht)
        rw [Real.norm_eq_abs] at hMx_t
        exact (le_abs_self _).trans (hMx_t.trans (le_max_right 0 Mx))
      calc
        ‖naedVectorField ξ β B w (x t)‖
          ≤ ‖naedVectorField ξ β B w (x t) - naedVectorField ξ β B h₀ (x t)‖ +
              ‖naedVectorField ξ β B h₀ (x t)‖ := norm_le_norm_sub_add _ _
        _ ≤ K_lip * (r / 2) + (‖β (naedDictMap ξ h₀)‖ + ‖B (x t)‖) :=
            add_le_add h_lip (norm_add_le _ _)
        _ ≤ K_lip * (r / 2) + ‖β (naedDictMap ξ h₀)‖ + max 0 Mx := by linarith
        _ ≤ M := le_max_right _ _
    · change M * max (ε - 0) (0 - -ε) ≤ r / 2 - 0
      rw [sub_zero, sub_neg_eq_add, zero_add, max_self, sub_zero]
      calc
        M * ε ≤ M * ((r / 2) / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
        _ = r / 2 := mul_div_cancel₀ (r / 2) hM_pos.ne'
  have hx₀ : h₀ ∈ closedBall h₀ (0 : ℝ≥0) := mem_closedBall_self le_rfl
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hx₀
  let h : ℝ → EuclideanSpace ℝ (Fin m) := α.compProj
  have hh_init : h 0 = h₀ := by
    change α.compProj t₀.1 = h₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hh_deriv : ∀ t ∈ Icc (-ε) ε,
      HasDerivWithinAt h (naedVectorField ξ β B (h t) (x t)) (Icc (-ε) ε) t := by
    intro t ht
    refine (ODE.hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
      h₀ ht).congr_of_mem ?_ ht
    intro t' ht'
    dsimp only [h]; nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  exact ⟨ε, hε_pos, hε_le_a, h, IsNAEDSolutionOn.of_hasDerivWithinAt hh_init hh_deriv,
    fun t ↦ α.compProj_mem_closedBall hPL.mul_max_le⟩

/-- **Local Existence and Uniqueness for the NAED System on $[-\varepsilon, \varepsilon]$**:
Let $K \subseteq \mathbb{R}^m$ be a set containing a closed ball $\overline{B}_r(h_0) \subseteq K$
($r > 0$) around the initial state $h_0$ (no global compactness of $K$ is needed once this
interior ball is present), let $x : \mathbb{R} \to \mathbb{R}^n$ be continuous on $[-a, a]$
($a > 0$), and assume each dictionary function $\xi_i$ ($i \in \mathrm{Fin}\ d$) is
$\mathcal{L}$-Lipschitz on $K$ ($\mathcal{L} \ge 0$). Then there exists $\varepsilon \in (0, a]$
and a trajectory $h : \mathbb{R} \to \mathbb{R}^m$ such that:
1. $h$ solves the NAED initial value problem on $[-\varepsilon, \varepsilon]$,
2. $h(t) \in \overline{B}_r(h_0) \subseteq K$ for all $t \in [-\varepsilon, \varepsilon]$, and
3. $h$ is unconditionally unique on $[-\varepsilon, \varepsilon]$: every solution $h'$ of
   the NAED initial value problem on $[-\varepsilon, \varepsilon]$ agrees with $h$ on
   $[-\varepsilon, \varepsilon]$. -/
theorem naed_existsUnique_local_solution_Icc {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {r a L : ℝ} (hr : 0 < r) (hK_ball : closedBall h₀ r ⊆ K)
    (ha : 0 < a) (hx : ContinuousOn x (Icc (-a) a)) (hL : 0 ≤ L)
    (hξ : ∀ i : Fin d, ∀ h₁ ∈ K, ∀ h₂ ∈ K, |ξ i h₁ - ξ i h₂| ≤ L * ‖h₁ - h₂‖) :
    ∃ ε > 0, ε ≤ a ∧ ∃ h : ℝ → EuclideanSpace ℝ (Fin m),
      IsNAEDSolutionOn ξ β B x h₀ (Icc (-ε) ε) h ∧
      (∀ t ∈ Icc (-ε) ε, h t ∈ closedBall h₀ r) ∧ (∀ t ∈ Icc (-ε) ε, h t ∈ K) ∧
      (∀ h' : ℝ → EuclideanSpace ℝ (Fin m),
        IsNAEDSolutionOn ξ β B x h₀ (Icc (-ε) ε) h' → EqOn h' h (Icc (-ε) ε)) := by
  obtain ⟨ε, hε_pos, hε_le_a, h, hh_sol, hh_ball_half⟩ :=
    naed_exists_local_solution_ball_half ξ β B x h₀ hr hK_ball ha hx hL hξ
  have hball_r : ∀ t ∈ Icc (-ε) ε, h t ∈ closedBall h₀ r :=
    fun t _ ↦ closedBall_subset_closedBall (by linarith) (hh_ball_half t)
  refine ⟨ε, hε_pos, hε_le_a, h, hh_sol, hball_r,
    fun t ht ↦ hK_ball (hball_r t ht), fun h' hh' ↦ ?_⟩
  rw [← Icc_union_Icc_eq_Icc (by linarith : -ε ≤ 0) hε_pos.le]
  refine EqOn.union ?_ ?_
  · exact naed_unique_on_Icc_left ξ β B x h₀ hr hK_ball hL hε_pos.le hξ
      (hh_sol.mono (Icc_subset_Icc_right hε_pos.le)) (fun t _ ↦ hh_ball_half t)
      (hh'.mono (Icc_subset_Icc_right hε_pos.le))
  · exact naed_unique_on_Icc_right ξ β B x h₀ hr hK_ball hL hε_pos.le hξ
      (hh_sol.mono (Icc_subset_Icc_left (by linarith))) (fun t _ ↦ hh_ball_half t)
      (hh'.mono (Icc_subset_Icc_left (by linarith)))

/-- **Forward-Time Local Existence and Uniqueness for the NAED System on $[0, \varepsilon]$**:
Under the literal hypothesis of the source theorem that $x : [0, t_0] \to \mathbb{R}^n$ is
continuous on $[0, t_0]$ ($t_0 > 0$), with $\overline{B}_r(h_0) \subseteq K$ ($r > 0$) and each
$\xi_i$ $\mathcal{L}$-Lipschitz on $K$, there exists $\varepsilon \in (0, t_0]$ and a unique
solution $h$ of the NAED initial value problem on $[0, \varepsilon]$. -/
theorem naed_existsUnique_local_solution_forward {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {r t₀ L : ℝ} (hr : 0 < r) (hK_ball : closedBall h₀ r ⊆ K)
    (ht₀ : 0 < t₀) (hx : ContinuousOn x (Icc 0 t₀)) (hL : 0 ≤ L)
    (hξ : ∀ i : Fin d, ∀ h₁ ∈ K, ∀ h₂ ∈ K, |ξ i h₁ - ξ i h₂| ≤ L * ‖h₁ - h₂‖) :
    ∃ ε > 0, ε ≤ t₀ ∧ ∃ h : ℝ → EuclideanSpace ℝ (Fin m),
      IsNAEDSolutionOn ξ β B x h₀ (Icc 0 ε) h ∧
      (∀ t ∈ Icc 0 ε, h t ∈ closedBall h₀ r) ∧ (∀ t ∈ Icc 0 ε, h t ∈ K) ∧
      (∀ h' : ℝ → EuclideanSpace ℝ (Fin m),
        IsNAEDSolutionOn ξ β B x h₀ (Icc 0 ε) h' → EqOn h' h (Icc 0 ε)) := by
  let x_ext : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x (max t 0)
  have hx_ext : ContinuousOn x_ext (Icc (-t₀) t₀) :=
    hx.comp (continuous_id.max continuous_const).continuousOn
      (fun t ht ↦ ⟨le_max_right t 0, max_le ht.2 ht₀.le⟩)
  obtain ⟨ε, hε_pos, hε_le, h, hh_sol, hh_ball_half⟩ :=
    naed_exists_local_solution_ball_half ξ β B x_ext h₀ hr hK_ball ht₀ hx_ext hL hξ
  have hsub : Icc 0 ε ⊆ Icc (-ε) ε := Icc_subset_Icc_left (by linarith)
  have hh_sol_fwd : IsNAEDSolutionOn ξ β B x h₀ (Icc 0 ε) h := by
    refine ⟨hh_sol.init, hh_sol.continuousOn.mono hsub, fun t ht ↦ ?_⟩
    have hx_eq : x_ext t = x t := by dsimp only [x_ext]; rw [max_eq_left ht.1]
    rw [← hx_eq]
    exact (hh_sol.hasDerivWithinAt t (hsub ht)).mono hsub
  have hball_r : ∀ t ∈ Icc 0 ε, h t ∈ closedBall h₀ r :=
    fun t _ ↦ closedBall_subset_closedBall (by linarith) (hh_ball_half t)
  exact ⟨ε, hε_pos, hε_le, h, hh_sol_fwd, hball_r, fun t ht ↦ hK_ball (hball_r t ht),
    fun h' hh' ↦ naed_unique_on_Icc_right ξ β B x h₀ hr hK_ball hL hε_pos.le hξ
      hh_sol_fwd (fun t _ ↦ hh_ball_half t) hh'⟩

/-- Scalar helper: the $C^1$ function $f(t) = (\max(t, 0))^2 / 4$ has derivative
$f'(t) = \max(t, 0) / 2 = \sqrt{f(t)}$ for every $t \in \mathbb{R}$. -/
private lemma hasDerivAt_sq_max_zero_div_four (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2 / 4) (max t 0 / 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : (fun s : ℝ ↦ (max s 0) ^ 2 / 4) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs; simp [max_eq_right hs.le]
    rw [max_eq_right ht.le, zero_div]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
  · rw [max_self, zero_div, hasDerivAt_iff_tendsto_slope_zero]
    have h_squeeze : Tendsto (fun u : ℝ ↦ |u| / 4) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).div_const 4).mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) h_squeeze
    rcases le_or_gt u 0 with hu | hu
    · have h_zero : u⁻¹ • ((max (0 + u) 0) ^ 2 / 4 - (max 0 0) ^ 2 / 4) = 0 := by
        rw [zero_add, max_eq_right hu, max_self, sub_self, smul_zero]
      rw [h_zero, norm_zero]; positivity
    · have h_eq : u⁻¹ • ((max (0 + u) 0) ^ 2 / 4 - (max 0 0) ^ 2 / 4) = u / 4 := by
        rw [zero_add, max_eq_left hu.le, max_self, smul_eq_mul]
        have : u ≠ 0 := hu.ne'
        field_simp; ring
      rw [h_eq, Real.norm_eq_abs, abs_div, Nat.abs_ofNat]
  · have h_ev : (fun s : ℝ ↦ (max s 0) ^ 2 / 4) =ᶠ[𝓝 t] fun s ↦ s ^ 2 / 4 := by
      filter_upwards [lt_mem_nhds ht] with s hs; simp [max_eq_left hs.le]
    rw [max_eq_left ht.le]
    have h_quad : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) t := by
      convert ((hasDerivAt_pow 2 t).div_const 4) using 1; ring
    exact h_quad.congr_of_eventuallyEq h_ev

/-- **Sharpness of the Interior-Ball Hypothesis $B_r(h_0) \subseteq K$ ($r > 0$)**:
Even when $K \subset \mathbb{R}^1$ is a compact interval with nonempty interior (here
$K = [-1, 0]$), if $h_0 = 0$ lies on the boundary of $K$ rather than in $\mathrm{int}(K)$,
then $\xi_1(h) = \sqrt{\max(h_1, 0)}$ vanishes identically on $K$ (hence is $0$-Lipschitz on $K$),
yet for every $\varepsilon > 0$ the NAED initial value problem $\dot{h} = \xi_1(h)$ with
$h(0) = 0$ admits two distinct solutions $h_1(t) = 0$ and $h_2(t) = (\max(t, 0))^2 / 4$ on
$[-\varepsilon, \varepsilon]$. -/
theorem naed_boundary_compact_nonunique_counterexample :
    let h₀ : EuclideanSpace ℝ (Fin 1) := 0
    let K : Set (EuclideanSpace ℝ (Fin 1)) := closedBall (WithLp.toLp 2 ![-1 / 2]) (1 / 2)
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ h ↦ Real.sqrt (max (h 0) 0)
    let β : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.id ℝ _
    let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    IsCompact K ∧ (interior K).Nonempty ∧ h₀ ∈ K ∧ Continuous x ∧
      (∀ i : Fin 1, ∀ w₁ ∈ K, ∀ w₂ ∈ K, |ξ i w₁ - ξ i w₂| ≤ 0 * ‖w₁ - w₂‖) ∧
      ∀ ε > 0, ∃ h₁ h₂ : ℝ → EuclideanSpace ℝ (Fin 1),
        IsNAEDSolutionOn ξ β B x h₀ (Icc (-ε) ε) h₁ ∧
        IsNAEDSolutionOn ξ β B x h₀ (Icc (-ε) ε) h₂ ∧ h₁ ε ≠ h₂ ε := by
  intro h₀ K ξ β B x
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 2]
  have hc_int : c ∈ interior K := by
    have hsub : ball c (1 / 2) ⊆ K := ball_subset_closedBall
    exact interior_maximal hsub isOpen_ball (mem_ball_self (by norm_num))
  have hh₀_mem : h₀ ∈ K := by
    rw [mem_closedBall_iff_norm]
    have hnorm : ‖h₀ - c‖ = 1 / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one]
      simp [h₀, c]
      norm_num
    exact hnorm.le
  have hK_nonpos : ∀ w ∈ K, w 0 ≤ 0 := fun w hw ↦ by
    have hdist : ‖w - c‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hw
    have hcoord : |w 0 - c 0| ≤ 1 / 2 := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (w - c) 0).trans hdist
    have hc0 : c 0 = -1 / 2 := rfl
    rw [hc0] at hcoord
    linarith [(le_abs_self _).trans hcoord]
  refine ⟨isCompact_closedBall c (1 / 2), ⟨c, hc_int⟩, hh₀_mem, continuous_const, ?_, ?_⟩
  · intro i w₁ hw₁ w₂ hw₂
    have h1 : max (w₁ 0) 0 = 0 := max_eq_right (hK_nonpos w₁ hw₁)
    have h2 : max (w₂ 0) 0 = 0 := max_eq_right (hK_nonpos w₂ hw₂)
    simp [ξ, h1, h2]
  · intro ε hε
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let h₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let h₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ ((max t 0) ^ 2 / 4) • e₀
    refine ⟨h₁, h₂, ?_, ?_, ?_⟩
    · refine IsNAEDSolutionOn.of_hasDerivWithinAt rfl fun t _ ↦ ?_
      have hvec : naedVectorField ξ β B (h₁ t) (x t) = 0 := by
        ext i; fin_cases i; simp [naedVectorField, naedDictMap, ξ, β, B, h₁]
      rw [hvec]
      exact (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).hasDerivWithinAt
    · refine IsNAEDSolutionOn.of_hasDerivWithinAt (by simp [h₂, h₀]) fun t _ ↦ ?_
      have h_lp : HasDerivAt h₂ ((max t 0 / 2) • e₀) t :=
        (hasDerivAt_sq_max_zero_div_four t).smul_const e₀
      have hvec : naedVectorField ξ β B (h₂ t) (x t) = (max t 0 / 2) • e₀ := by
        ext i; fin_cases i
        simp only [naedVectorField, naedDictMap, ContinuousLinearMap.id_apply, zero_apply,
          add_zero, PiLp.smul_apply, smul_eq_mul, mul_one, ξ, β, B, h₂, e₀]
        have h_nonneg : 0 ≤ (max t 0) ^ 2 / 4 := by positivity
        have h_eq : (max t 0) ^ 2 / 4 = (max t 0 / 2) ^ 2 := by ring
        rw [max_eq_left h_nonneg, h_eq, Real.sqrt_sq (by positivity)]
      rw [hvec]
      exact h_lp.hasDerivWithinAt
    · intro h_eq
      have h_coord : h₁ ε 0 = h₂ ε 0 := congrArg (fun v ↦ v 0) h_eq
      dsimp only [h₁, h₂, e₀] at h_coord
      simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
        max_eq_left hε.le] at h_coord
      have : 0 < ε ^ 2 / 4 := by positivity
      linarith

end Papers.arxiv_2011_11096
