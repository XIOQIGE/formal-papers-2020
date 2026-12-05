module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hinz, Sara van de Geer, "Deep ReLU
   Programming", arXiv:2011.14895, https://arxiv.org/abs/2011.14895. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.EuclideanMetricDistortion
public import PaperLib.Statistics.Estimation.QuantileRegression.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2011_14895.LocalRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extensions, Machine-Learning Applications, and Steepest Descent

This module formalizes the extensions, machine-learning network reformulations, and
gradient-descent comparison from Peter Hinz and Sara van de Geer, *Deep ReLU Programming*
(`arXiv:2011.14895`), proved under standard Lean axioms.

## Main declarations

- `piecewiseLinearAct`, `Statistics.checkLoss`, `twoReLUActivationNet`,
  `twoReLUActivationNet_eval`: general two-slope piecewise-linear activations
  `σ_{a,b}(x) = a ReLU(-x) + b ReLU(x)`, quantile pinball loss `ρ_α`, and exact two-ReLU-neuron
  realizations.
- `Geometry.matrixQuadForm`, `geometry_matrixQuadForm_add_smul`,
  `geometry_matrixQuadForm_pos_of_posDef`, `parabola_min_eq`, `quadDRPObj`, `quadDRPGrad`,
  `quadDRPObj_on_segment`, `quadDRP_clamped_step_spec`, `generalQuadDRPObj`,
  `generalQuadDRPObj_is_quadratic_on_segment`: Quadratic Deep ReLU Programming for additive
  `f(x) + xᵀ A x` and general `q(x, f(x))` objectives.
- `quantileRegLoss`, `quantileRegNet`, `quantileRegNet_eval`, `ladLoss_eq_two_mul_quantileRegNet`:
  one-hidden-layer ReLU network of widths `(p + 1, 2(N + p), 1)` for LASSO-penalized quantile
  regression and its LAD special case.
- `cladLoss`, `cladNet`, `cladNet_eval`: two-hidden-layer ReLU network of widths `(p, N, 2N, 1)`
  computing the Censored Least Absolute Deviation (CLAD) loss.
- `ReLUNetwork.withFirstLayer`, `flattenFirstLayer`, `blockDiagRep`, `stackVec`,
  `firstLayerDataMatrix`, `firstLayerL1Widths`, `firstLayerL1Net`, `firstLayerL1Net_eval`,
  `firstLayerL1Net_not_isRegularPoint_zero`: `(L + 2)`-hidden-layer ReLU network reformulating
  first-layer `L1` training loss of a deep ReLU network, and non-regularity at `0` when
  `0 < n₁` and `n₀ + 1 < N`.
- `lassoLoss`, `lassoReLUNet`, `posSemidef_transpose_mul_self`,
  `posDef_transpose_mul_self_of_injective`, `quadDRPObj_lassoReLUNet_eq_lassoLoss`: Quadratic Deep
  ReLU representation of classical squared-error LASSO (note that the displayed equation in the
  source omits the square exponent on `‖Y - X θ‖₂` while describing classical LASSO as a
  piecewise-quadratic objective of the form `eq:quadraticObjectiveFunction`).
- `steepest_descent_directional_deriv`: normalized directional derivative and Cauchy–Schwarz
  steepest-descent characterization `v = -(α • ∇φ(x))`.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §4.1.5 (`eq:otherActivation`, `eq:quadraticForm`, `eq:quadraticFormMinimum`, `eq:frakGradient`,
  `eq:quadraticObjectiveFunction`): `piecewiseLinearAct`, `Statistics.checkLoss`,
  `twoReLUActivationNet`, `Geometry.matrixQuadForm`, `parabola_min_eq`, `quadDRPObj`,
  `quadDRPGrad`, `quadDRP_clamped_step_spec`, `generalQuadDRPObj`.
- §4.3.2 (`eq:quantreg`): `quantileRegLoss`, `quantileRegNet`, `quantileRegNet_eval`,
  `ladLoss_eq_two_mul_quantileRegNet`.
- §4.3.3 (`eq:clad`): `cladLoss`, `cladNet`, `cladNet_eval`.
- §4.3.4: `ReLUNetwork.withFirstLayer`, `flattenFirstLayer`, `blockDiagRep`, `stackVec`,
  `firstLayerDataMatrix`, `firstLayerL1Widths`, `firstLayerL1Net`, `firstLayerL1Net_eval`,
  `firstLayerL1Net_not_isRegularPoint_zero`.
- §4.3.5: `lassoLoss`, `lassoReLUNet`, `posSemidef_transpose_mul_self`,
  `posDef_transpose_mul_self_of_injective`, `quadDRPObj_lassoReLUNet_eq_lassoLoss`.
- §4.4.2: `steepest_descent_directional_deriv`.
-/

public section

open Matrix Filter
open PaperLib
open scoped Topology

namespace Papers.arxiv_2011_14895

/-! ### Private Algebraic and Indexing Helpers -/

/-- Decomposition of the absolute value as the sum of positive and negative ReLU parts. -/
private theorem abs_eq_max_add_max_neg (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith), add_zero]
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (by linarith), zero_add]

/-- Decomposition of a real number as the difference of positive and negative ReLU parts. -/
private theorem eq_max_sub_max_neg (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right hx, max_eq_left (by linarith)]; ring

/-- Pulling a nonnegative scalar factor out of `max (c * x) 0`. -/
private theorem max_mul_zero_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    max (c * x) 0 = c * max x 0 := by
  simpa only [mul_zero] using (mul_max_of_nonneg x 0 hc).symm

/-- Dependent congruence for `ReLUNetwork.layerOut` across equal layer indices and coordinates. -/
private theorem layerOut_congr {M : ℕ} {w : Fin (M + 1) → ℕ} (g : ReLUNetwork w)
    (z : EuclideanSpace ℝ (Fin (w 0))) {k₁ k₂ : Fin (M + 1)} (hk : k₁ = k₂)
    (r₁ : Fin (w k₁)) (r₂ : Fin (w k₂)) (hr : r₁.val = r₂.val) :
    g.layerOut z k₁ r₁ = g.layerOut z k₂ r₂ := by
  subst hk; congr 1; exact Fin.ext hr

/-- Block indexing equivalence `(Fin N ⊕ Fin N) ≃ Fin (2 * N)`. -/
private def twoBlockEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Four-block indexing equivalence `((Fin N ⊕ Fin N) ⊕ (Fin p ⊕ Fin p)) ≃ Fin (2 * (N + p))`. -/
private def quantileIdxEquiv (N p : ℕ) :
    (Fin N ⊕ Fin N) ⊕ (Fin p ⊕ Fin p) ≃ Fin (2 * (N + p)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Row-wise weight-then-bias parameter indexing equivalence
`(Fin n₁ × Fin n₀) ⊕ Fin n₁ ≃ Fin (n₁ * (n₀ + 1))`. -/
private def firstLayerParamEquiv (n₀ n₁ : ℕ) :
    (Fin n₁ × Fin n₀) ⊕ Fin n₁ ≃ Fin (n₁ * (n₀ + 1)) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin n₁))).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

/-- Block indexing equivalence `(Fin p ⊕ Fin p) ⊕ Fin 2 ≃ Fin (2 * p + 2)` for LASSO neurons. -/
private def lassoIdxEquiv (p : ℕ) : (Fin p ⊕ Fin p) ⊕ Fin 2 ≃ Fin (2 * p + 2) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 2))).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-! ### Piecewise-Linear Activations and Pinball Loss -/

/-- General two-slope piecewise-linear activation `σ_{a,b}(x) = a * ReLU(-x) + b * ReLU(x)`. -/
def piecewiseLinearAct (a b x : ℝ) : ℝ :=
  a * max (-x) 0 + b * max x 0

/-- Definitional unfolding lemma for `piecewiseLinearAct`. -/
theorem piecewiseLinearAct_def (a b x : ℝ) :
    piecewiseLinearAct a b x = a * max (-x) 0 + b * max x 0 := by rfl

/-- On nonnegative inputs, `piecewiseLinearAct a b x` reduces to `b * x`. -/
theorem piecewiseLinearAct_nonneg {a b x : ℝ} (hx : 0 ≤ x) :
    piecewiseLinearAct a b x = b * x := by
  rw [piecewiseLinearAct_def, max_eq_right (by linarith), max_eq_left hx, mul_zero, zero_add]

/-- On nonpositive inputs, `piecewiseLinearAct a b x` reduces to `-a * x`. -/
theorem piecewiseLinearAct_nonpos {a b x : ℝ} (hx : x ≤ 0) :
    piecewiseLinearAct a b x = -a * x := by
  rw [piecewiseLinearAct_def, max_eq_left (by linarith), max_eq_right hx, mul_zero, add_zero]
  ring

/-- The absolute value is `piecewiseLinearAct 1 1`. -/
theorem abs_eq_piecewiseLinearAct (x : ℝ) : |x| = piecewiseLinearAct 1 1 x := by
  rw [piecewiseLinearAct_def, one_mul, one_mul, add_comm, ← abs_eq_max_add_max_neg]

/-- One-hidden-layer ReLU network of widths `(d, 2, 1)` realizing a single neuron
`x ↦ σ_{a,b}(⟨w, x⟩ + c)` via two opposing ReLU units. -/
def twoReLUActivationNet {d : ℕ} (a b : ℝ) (w : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ReLUNetwork ![d, 2] where
  weight
    | ⟨0, _⟩ => (Matrix.of fun (i : Fin 2) (j : Fin d) ↦
        if i = 0 then -(w.ofLp j) else w.ofLp j : Matrix (Fin 2) (Fin d) ℝ)
  bias
    | ⟨0, _⟩ => ![-c, c]
  outWeight := ![a, b]
  outBias := 0

/-- Exact evaluation of `twoReLUActivationNet`: it realizes `x ↦ σ_{a,b}(⟨w, x⟩ + c)`. -/
theorem twoReLUActivationNet_eval {d : ℕ} (a b : ℝ) (w x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (twoReLUActivationNet a b w c).eval x = piecewiseLinearAct a b (inner ℝ w x + c) := by
  let g := twoReLUActivationNet a b w c
  let x' : EuclideanSpace ℝ (Fin (![d, 2] 0)) := x
  let v0 : Fin (![d, 2] (0 : Fin 1).castSucc) → ℝ := x.ofLp
  let W : Matrix (Fin 2) (Fin d) ℝ := g.weight 0
  let B : Fin 2 → ℝ := g.bias 0
  let ow : Fin 2 → ℝ := g.outWeight
  have h0out : g.layerOut x' (0 : Fin 1).castSucc = v0 := by
    change g.layerOut x' 0 = x'.ofLp
    exact g.layerOut_zero x'
  have hlayer : g.layerOut x' (Fin.last 1) =
      fun j ↦ max ((g.weight 0 *ᵥ v0 + g.bias 0) j) 0 := by
    change g.layerOut x' (0 : Fin 1).succ = _
    rw [g.layerOut_succ, h0out]
  have heval : g.eval x = ow ⬝ᵥ (fun j ↦ max ((W *ᵥ x.ofLp + B) j) 0) := by
    change g.eval x' = _
    rw [ReLUNetwork.eval_def, hlayer]
    change ow ⬝ᵥ (fun j ↦ max ((W *ᵥ x.ofLp + B) j) 0) + 0 = _
    rw [add_zero]
  rw [heval, piecewiseLinearAct_def]
  simp only [dotProduct, Fin.sum_univ_two, ow, W, B, g, twoReLUActivationNet,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Matrix.mulVec, Matrix.of_apply,
    ite_true, Fin.one_eq_zero_iff, Nat.succ_ne_self, ite_false]
  have hinner : ∑ j : Fin d, w.ofLp j * x.ofLp j = inner ℝ w x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hneg : ∑ j : Fin d, -(w.ofLp j) * x.ofLp j = -(inner ℝ w x) := by
    rw [← hinner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hinner, hneg, show -(inner ℝ w x) + -c = -(inner ℝ w x + c) by ring]

/-! ### Quadratic Deep ReLU Programming -/

/-- Exact parabolic expansion of `q(x + t • v)` along a ray. -/
theorem geometry_matrixQuadForm_add_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    Geometry.matrixQuadForm A (x + t • v) =
      Geometry.matrixQuadForm A v * t ^ 2 +
        dotProduct x.ofLp ((A + Aᵀ) *ᵥ v.ofLp) * t +
        Geometry.matrixQuadForm A x := by
  rw [Geometry.matrixQuadForm_apply, Geometry.matrixQuadForm_apply,
    Geometry.matrixQuadForm_apply]
  have hof : (x + t • v).ofLp = x.ofLp + t • v.ofLp := rfl
  rw [hof, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    add_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    Matrix.add_mulVec, dotProduct_add]
  have hcross : dotProduct v.ofLp (A *ᵥ x.ofLp) = dotProduct x.ofLp (Aᵀ *ᵥ v.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hcross]
  simp only [smul_eq_mul]
  ring

/-- A positive definite matrix induces a strictly positive quadratic form on nonzero vectors. -/
theorem geometry_matrixQuadForm_pos_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    0 < Geometry.matrixQuadForm A v := by
  rw [Geometry.matrixQuadForm_apply]
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv ((WithLp.ofLp_injective 2) h)
  simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv'

/-- For `a > 0`, `t₀ = -b / (2 * a)` solves `2 * a * t₀ + b = 0` and is the unique global
minimizer of the parabola `t ↦ a * t ^ 2 + b * t + c`. -/
theorem parabola_min_eq {a b c : ℝ} (ha : 0 < a) :
    let t₀ := -b / (2 * a)
    2 * a * t₀ + b = 0 ∧
    (∀ t : ℝ, a * t₀ ^ 2 + b * t₀ + c ≤ a * t ^ 2 + b * t + c) ∧
    (∀ t : ℝ, a * t ^ 2 + b * t + c = a * t₀ ^ 2 + b * t₀ + c → t = t₀) := by
  intro t₀
  have hlin : 2 * a * t₀ + b = 0 := by dsimp only [t₀]; field_simp [ha.ne']; ring
  have hsq : ∀ t : ℝ,
      a * t ^ 2 + b * t + c - (a * t₀ ^ 2 + b * t₀ + c) = a * (t - t₀) ^ 2 := by
    intro t; rw [show b = -(2 * a * t₀) by linarith]; ring
  refine ⟨hlin, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hnn : 0 ≤ a * (t - t₀) ^ 2 := by positivity
    linarith [hsq t]
  · have hzero : a * (t - t₀) ^ 2 = 0 := by linarith [hsq t]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left ha.ne'))

/-- Additive Quadratic Deep ReLU objective `𝔟(x) = f(x) + xᵀ A x`. -/
def quadDRPObj {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (A : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (x : EuclideanSpace ℝ (Fin (n 0))) : ℝ :=
  f.eval x + Geometry.matrixQuadForm A x

/-- Definitional unfolding lemma for `quadDRPObj`. -/
theorem quadDRPObj_def {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (A : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (x : EuclideanSpace ℝ (Fin (n 0))) :
    quadDRPObj f A x = f.eval x + Geometry.matrixQuadForm A x := by rfl

/-- Subjective gradient `∇_{𝔟,s}(x) = (A + Aᵀ) x + ∇_s` of the additive Quadratic Deep ReLU
objective. -/
def quadDRPGrad {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (A : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) : EuclideanSpace ℝ (Fin (n 0)) :=
  WithLp.toLp 2 ((A + Aᵀ) *ᵥ x.ofLp) + f.gradient s

/-- Definitional unfolding lemma for `quadDRPGrad`. -/
theorem quadDRPGrad_def {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (A : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    quadDRPGrad f A s x = WithLp.toLp 2 ((A + Aᵀ) *ᵥ x.ofLp) + f.gradient s := by rfl

/-- On any ray segment `[0, tStar]` within the affine region of activation pattern `s`, the
additive Quadratic Deep ReLU objective restricts to an explicit quadratic polynomial. -/
theorem quadDRPObj_on_segment {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (A : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) {tStar : ℝ}
    (hcompat : ∀ t ∈ Set.Icc 0 tStar, s ∈ f.compatiblePatterns (x + t • v))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tStar) :
    quadDRPObj f A (x + t • v) =
      Geometry.matrixQuadForm A v * t ^ 2 +
        inner ℝ v (quadDRPGrad f A s x) * t +
        quadDRPObj f A x := by
  have hs0 : s ∈ f.compatiblePatterns x := by
    simpa using hcompat 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hst : s ∈ f.compatiblePatterns (x + t • v) := hcompat t ht
  rw [quadDRPObj_def, quadDRPObj_def, ← f.subjEval_eq_eval_of_mem hst,
    f.subjEval_add_smul, f.subjEval_eq_eval_of_mem hs0, geometry_matrixQuadForm_add_smul,
    quadDRPGrad_def, inner_add_right]
  have hsymm : inner ℝ v (WithLp.toLp 2 ((A + Aᵀ) *ᵥ x.ofLp)) =
      dotProduct x.ofLp ((A + Aᵀ) *ᵥ v.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_add, Matrix.transpose_transpose, add_comm Aᵀ A, dotProduct_comm]
  rw [hsymm]; ring

/-- Exact clamped step-size minimization along a ray segment `[0, tStar]`: when `q(v) > 0` and
`v` is a descent direction (`⟨v, ∇_{𝔟,s}(x)⟩ < 0`), the clamped minimizer
`tTilde = min tStar (-⟨v, ∇_{𝔟,s}(x)⟩ / (2 q(v)))` lies in `(0, tStar]`, minimizes `𝔟` over
`[0, tStar]`, and achieves strict decrease `𝔟(x + tTilde • v) < 𝔟(x)`. -/
theorem quadDRP_clamped_step_spec {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (A : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) {tStar : ℝ}
    (ha : 0 < Geometry.matrixQuadForm A v) (htStar : 0 < tStar)
    (hg : inner ℝ v (quadDRPGrad f A s x) < 0)
    (hcompat : ∀ t ∈ Set.Icc 0 tStar, s ∈ f.compatiblePatterns (x + t • v)) :
    let tTilde := min tStar
      (-inner ℝ v (quadDRPGrad f A s x) / (2 * Geometry.matrixQuadForm A v))
    (0 < tTilde ∧ tTilde ≤ tStar) ∧
    (∀ t ∈ Set.Icc 0 tStar, quadDRPObj f A (x + tTilde • v) ≤ quadDRPObj f A (x + t • v)) ∧
    quadDRPObj f A (x + tTilde • v) < quadDRPObj f A x := by
  dsimp only
  set a := Geometry.matrixQuadForm A v
  set b := inner ℝ v (quadDRPGrad f A s x)
  set c := quadDRPObj f A x
  set t₀ := -b / (2 * a)
  set tTilde := min tStar t₀
  have ht₀_pos : 0 < t₀ := div_pos (by linarith) (by linarith)
  have htTilde_pos : 0 < tTilde := lt_min htStar ht₀_pos
  have htTilde_le : tTilde ≤ tStar := min_le_left _ _
  have htTilde_mem : tTilde ∈ Set.Icc 0 tStar := ⟨htTilde_pos.le, htTilde_le⟩
  have hval : ∀ t ∈ Set.Icc 0 tStar,
      quadDRPObj f A (x + t • v) = a * t ^ 2 + b * t + c :=
    fun t ht ↦ quadDRPObj_on_segment f A s x v hcompat ht
  have hb : b = -(2 * a * t₀) := by
    have hlin := (parabola_min_eq (a := a) (b := b) (c := c) ha).1
    linarith
  have hdiff : ∀ t₁ t₂ : ℝ,
      (a * t₁ ^ 2 + b * t₁ + c) - (a * t₂ ^ 2 + b * t₂ + c) =
        a * ((t₁ - t₀) ^ 2 - (t₂ - t₀) ^ 2) := fun t₁ t₂ ↦ by rw [hb]; ring
  refine ⟨⟨htTilde_pos, htTilde_le⟩, ?_, ?_⟩
  · intro t ht
    rw [hval tTilde htTilde_mem, hval t ht]
    rcases le_total t₀ tStar with hle | hlt
    · have htEq : tTilde = t₀ := min_eq_right hle
      rw [htEq]
      have hnn : 0 ≤ a * (t - t₀) ^ 2 := by positivity
      linarith [hdiff t t₀]
    · have htEq : tTilde = tStar := min_eq_left hlt
      rw [htEq]
      have hsq : (tStar - t₀) ^ 2 ≤ (t - t₀) ^ 2 := by nlinarith [ht.2]
      have hnn : 0 ≤ a * ((t - t₀) ^ 2 - (tStar - t₀) ^ 2) := by nlinarith
      linarith [hdiff t tStar]
  · rw [hval tTilde htTilde_mem, show c = a * 0 ^ 2 + b * 0 + c by ring]
    rcases le_total t₀ tStar with hle | hlt
    · have htEq : tTilde = t₀ := min_eq_right hle
      rw [htEq]
      have hpos : 0 < a * t₀ ^ 2 := by positivity
      have := hdiff 0 t₀
      linarith
    · have htEq : tTilde = tStar := min_eq_left hlt
      rw [htEq]
      have hsq : (tStar - t₀) ^ 2 < (0 - t₀) ^ 2 := by nlinarith
      have hpos : 0 < a * ((0 - t₀) ^ 2 - (tStar - t₀) ^ 2) := by nlinarith
      linarith [hdiff 0 tStar]

/-- Corollary of `quadDRP_clamped_step_spec` when `A` is positive definite and `v ≠ 0`. -/
theorem quadDRP_clamped_step_spec_of_posDef {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    {A : Matrix (Fin (n 0)) (Fin (n 0)) ℝ} (hA : A.PosDef) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) {v : EuclideanSpace ℝ (Fin (n 0))} (hv : v ≠ 0)
    {tStar : ℝ} (htStar : 0 < tStar) (hg : inner ℝ v (quadDRPGrad f A s x) < 0)
    (hcompat : ∀ t ∈ Set.Icc 0 tStar, s ∈ f.compatiblePatterns (x + t • v)) :
    let tTilde := min tStar
      (-inner ℝ v (quadDRPGrad f A s x) / (2 * Geometry.matrixQuadForm A v))
    (0 < tTilde ∧ tTilde ≤ tStar) ∧
    (∀ t ∈ Set.Icc 0 tStar, quadDRPObj f A (x + tTilde • v) ≤ quadDRPObj f A (x + t • v)) ∧
    quadDRPObj f A (x + tTilde • v) < quadDRPObj f A x :=
  quadDRP_clamped_step_spec f A s x v (geometry_matrixQuadForm_pos_of_posDef hA hv)
    htStar hg hcompat

/-- General Quadratic Deep ReLU objective `Q(x) = q(x₁, …, x_{n₀}, f(x))` induced by an
`(n₀ + 1)`-ary matrix quadratic form. -/
def generalQuadDRPObj {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (A : Matrix (Fin (n 0 + 1)) (Fin (n 0 + 1)) ℝ) (x : EuclideanSpace ℝ (Fin (n 0))) : ℝ :=
  Geometry.matrixQuadForm A (WithLp.toLp 2 (Fin.snoc x.ofLp (f.eval x)))

/-- Definitional unfolding lemma for `generalQuadDRPObj`. -/
theorem generalQuadDRPObj_def {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (A : Matrix (Fin (n 0 + 1)) (Fin (n 0 + 1)) ℝ) (x : EuclideanSpace ℝ (Fin (n 0))) :
    generalQuadDRPObj f A x =
      Geometry.matrixQuadForm A (WithLp.toLp 2 (Fin.snoc x.ofLp (f.eval x))) := by rfl

/-- On any ray segment `[0, tStar]` within the affine region of `s`, the general objective
`Q(x + t • v) = q(x + t • v, f(x + t • v))` restricts to an explicit quadratic polynomial in `t`.
-/
theorem generalQuadDRPObj_is_quadratic_on_segment {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (A : Matrix (Fin (n 0 + 1)) (Fin (n 0 + 1)) ℝ) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) {tStar : ℝ}
    (hcompat : ∀ t ∈ Set.Icc 0 tStar, s ∈ f.compatiblePatterns (x + t • v))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tStar) :
    let xExt : EuclideanSpace ℝ (Fin (n 0 + 1)) := WithLp.toLp 2 (Fin.snoc x.ofLp (f.eval x))
    let vExt : EuclideanSpace ℝ (Fin (n 0 + 1)) :=
      WithLp.toLp 2 (Fin.snoc v.ofLp (inner ℝ v (f.gradient s)))
    generalQuadDRPObj f A (x + t • v) =
      Geometry.matrixQuadForm A vExt * t ^ 2 +
        dotProduct xExt.ofLp ((A + Aᵀ) *ᵥ vExt.ofLp) * t +
        generalQuadDRPObj f A x := by
  intro xExt vExt
  have hs0 : s ∈ f.compatiblePatterns x := by simpa using hcompat 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hfeval : f.eval (x + t • v) = f.eval x + t * inner ℝ v (f.gradient s) := by
    rw [← f.subjEval_eq_eval_of_mem (hcompat t ht), f.subjEval_add_smul,
      f.subjEval_eq_eval_of_mem hs0]
  have hext : WithLp.toLp 2 (Fin.snoc (x + t • v).ofLp (f.eval (x + t • v))) =
      xExt + t • vExt := by
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [xExt, vExt, PiLp.add_apply, PiLp.smul_apply, Fin.snoc_last, smul_eq_mul, hfeval]
    · simp only [xExt, vExt, PiLp.add_apply, PiLp.smul_apply, Fin.snoc_castSucc, smul_eq_mul]
  rw [generalQuadDRPObj_def, generalQuadDRPObj_def, hext, geometry_matrixQuadForm_add_smul]

/-! ### LASSO Penalized Quantile Regression -/

/-- LASSO-penalized quantile regression loss with intercept `θ₀` and slope vector `(θ₁, …, θ_p)`.
-/
def quantileRegLoss {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (α lam : ℝ) (θ : EuclideanSpace ℝ (Fin (p + 1))) : ℝ :=
  ∑ i : Fin N, Statistics.checkLoss α (y i - θ.ofLp 0 - ∑ j : Fin p, θ.ofLp j.succ * X i j) +
    lam * ∑ j : Fin p, |θ.ofLp j.succ|

/-- Definitional unfolding lemma for `quantileRegLoss`. -/
theorem quantileRegLoss_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (α lam : ℝ) (θ : EuclideanSpace ℝ (Fin (p + 1))) :
    quantileRegLoss X y α lam θ =
      ∑ i : Fin N,
        Statistics.checkLoss α (y i - θ.ofLp 0 - ∑ j : Fin p, θ.ofLp j.succ * X i j) +
        lam * ∑ j : Fin p, |θ.ofLp j.succ| := by rfl

/-- One-hidden-layer ReLU network of widths `(p + 1, 2(N + p), 1)` representing the
LASSO-penalized quantile regression loss. -/
def quantileRegNet {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (α lam : ℝ) : ReLUNetwork ![p + 1, 2 * (N + p)] where
  weight
    | ⟨0, _⟩ => (Matrix.of fun (r : Fin (2 * (N + p))) (c : Fin (p + 1)) ↦
        match (quantileIdxEquiv N p).symm r with
        | Sum.inl (Sum.inl i) => Fin.cases (-α) (fun j ↦ -α * X i j) c
        | Sum.inl (Sum.inr i) => Fin.cases (1 - α) (fun j ↦ (1 - α) * X i j) c
        | Sum.inr (Sum.inl j) => Fin.cases 0 (fun j' ↦ if j' = j then lam else 0) c
        | Sum.inr (Sum.inr j) => Fin.cases 0 (fun j' ↦ if j' = j then -lam else 0) c :
        Matrix (Fin (2 * (N + p))) (Fin (p + 1)) ℝ)
  bias
    | ⟨0, _⟩ => fun (r : Fin (2 * (N + p))) ↦
        match (quantileIdxEquiv N p).symm r with
        | Sum.inl (Sum.inl i) => α * y i
        | Sum.inl (Sum.inr i) => -(1 - α) * y i
        | Sum.inr _ => 0
  outWeight := fun _ ↦ 1
  outBias := 0

/-- For `α ∈ [0, 1]` and `λ ≥ 0`, `quantileRegNet` computes `quantileRegLoss` identically. -/
theorem quantileRegNet_eval {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam)
    (θ : EuclideanSpace ℝ (Fin (p + 1))) :
    (quantileRegNet X y α lam).eval θ = quantileRegLoss X y α lam θ := by
  let g := quantileRegNet X y α lam
  let θ' : EuclideanSpace ℝ (Fin (![p + 1, 2 * (N + p)] 0)) := θ
  let v0 : Fin (![p + 1, 2 * (N + p)] (0 : Fin 1).castSucc) → ℝ := θ.ofLp
  let W : Matrix (Fin (2 * (N + p))) (Fin (p + 1)) ℝ := g.weight 0
  let B : Fin (2 * (N + p)) → ℝ := g.bias 0
  have h0out : g.layerOut θ' (0 : Fin 1).castSucc = v0 := by
    change g.layerOut θ' 0 = θ'.ofLp
    exact g.layerOut_zero θ'
  have hlayer : g.layerOut θ' (Fin.last 1) =
      fun r ↦ max ((g.weight 0 *ᵥ v0 + g.bias 0) r) 0 := by
    change g.layerOut θ' (0 : Fin 1).succ = _
    rw [g.layerOut_succ, h0out]
  have heval : g.eval θ = ∑ r : Fin (2 * (N + p)), max ((W *ᵥ θ.ofLp + B) r) 0 := by
    change g.eval θ' = _
    rw [ReLUNetwork.eval_def, hlayer]
    change (fun _ : Fin (2 * (N + p)) ↦ (1 : ℝ)) ⬝ᵥ
      (fun r ↦ max ((W *ᵥ θ.ofLp + B) r) 0) + 0 = _
    simp only [dotProduct, one_mul, add_zero]
  rw [heval, quantileRegLoss_def, ← Equiv.sum_comp (quantileIdxEquiv N p)]
  simp only [Fintype.sum_sum_type]
  have hlin : ∀ (c : ℝ) (i : Fin N),
      (∑ k : Fin (p + 1), Fin.cases c (fun j ↦ c * X i j) k * θ.ofLp k) - c * y i =
        c * -(y i - θ.ofLp 0 - ∑ j : Fin p, θ.ofLp j.succ * X i j) := by
    intro c i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hsum : ∑ j : Fin p, c * X i j * θ.ofLp j.succ =
        c * ∑ j : Fin p, θ.ofLp j.succ * X i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring
  have h1 : ∀ i : Fin N,
      max ((W *ᵥ θ.ofLp + B) (quantileIdxEquiv N p (Sum.inl (Sum.inl i)))) 0 =
        α * max (y i - θ.ofLp 0 - ∑ j : Fin p, θ.ofLp j.succ * X i j) 0 := by
    intro i
    simp only [W, B, g, quantileRegNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply]
    have h := hlin (-α) i
    have harg : (∑ k : Fin (p + 1), Fin.cases (-α) (fun j ↦ -α * X i j) k * θ.ofLp k) + α * y i =
        α * (y i - θ.ofLp 0 - ∑ j : Fin p, θ.ofLp j.succ * X i j) := by linarith
    rw [harg, max_mul_zero_of_nonneg hα0]
  have h2 : ∀ i : Fin N,
      max ((W *ᵥ θ.ofLp + B) (quantileIdxEquiv N p (Sum.inl (Sum.inr i)))) 0 =
        (1 - α) * max (-(y i - θ.ofLp 0 - ∑ j : Fin p, θ.ofLp j.succ * X i j)) 0 := by
    intro i
    simp only [W, B, g, quantileRegNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply]
    have h := hlin (1 - α) i
    have harg : (∑ k : Fin (p + 1), Fin.cases (1 - α) (fun j ↦ (1 - α) * X i j) k * θ.ofLp k) +
          -(1 - α) * y i =
        (1 - α) * -(y i - θ.ofLp 0 - ∑ j : Fin p, θ.ofLp j.succ * X i j) := by linarith
    rw [harg, max_mul_zero_of_nonneg (by linarith : 0 ≤ 1 - α)]
  have h3p : ∀ j : Fin p,
      max ((W *ᵥ θ.ofLp + B) (quantileIdxEquiv N p (Sum.inr (Sum.inl j)))) 0 =
        lam * max (θ.ofLp j.succ) 0 := by
    intro j
    simp only [W, B, g, quantileRegNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply, add_zero]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact max_mul_zero_of_nonneg hlam (θ.ofLp j.succ)
  have h3n : ∀ j : Fin p,
      max ((W *ᵥ θ.ofLp + B) (quantileIdxEquiv N p (Sum.inr (Sum.inr j)))) 0 =
        lam * max (-(θ.ofLp j.succ)) 0 := by
    intro j
    simp only [W, B, g, quantileRegNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply, add_zero]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show -lam * θ.ofLp j.succ = lam * -(θ.ofLp j.succ) by ring]
    exact max_mul_zero_of_nonneg hlam (-(θ.ofLp j.succ))
  simp_rw [h1, h2, h3p, h3n, ← Finset.sum_add_distrib, ← Statistics.checkLoss_eq_pos_neg_part,
    ← mul_add, ← abs_eq_max_add_max_neg, ← Finset.mul_sum]

/-- Special case `α = 1 / 2`, `λ = 0`: twice `quantileRegNet` equals the Least Absolute Deviation
(LAD) regression objective. -/
theorem ladLoss_eq_two_mul_quantileRegNet {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (y : Fin N → ℝ) (θ : EuclideanSpace ℝ (Fin (p + 1))) :
    2 * (quantileRegNet X y (1 / 2) 0).eval θ =
      ∑ i : Fin N, |y i - θ.ofLp 0 - ∑ j : Fin p, θ.ofLp j.succ * X i j| := by
  rw [quantileRegNet_eval X y (by norm_num) (by norm_num) le_rfl θ, quantileRegLoss_def,
    zero_mul, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Statistics.checkLoss_one_half]; ring

/-! ### Censored Least Absolute Deviation (CLAD) -/

/-- Censored Least Absolute Deviation (CLAD) loss `∑ i, |y_i - max(⟨θ, x_i⟩, 0)|`. -/
def cladLoss {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin N, |y i - max (∑ j : Fin p, X i j * θ.ofLp j) 0|

/-- Definitional unfolding lemma for `cladLoss`. -/
theorem cladLoss_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    cladLoss X y θ = ∑ i : Fin N, |y i - max (∑ j : Fin p, X i j * θ.ofLp j) 0| := by rfl

/-- Two-hidden-layer ReLU network of widths `(p, N, 2N, 1)` computing the CLAD loss. -/
def cladNet {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ) :
    ReLUNetwork ![p, N, 2 * N] where
  weight
    | ⟨0, _⟩ => X
    | ⟨1, _⟩ => (Matrix.of fun (r : Fin (2 * N)) (c : Fin N) ↦
        match (twoBlockEquiv N).symm r with
        | Sum.inl i => if i = c then 1 else 0
        | Sum.inr i => if i = c then -1 else 0 : Matrix (Fin (2 * N)) (Fin N) ℝ)
  bias
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => fun (r : Fin (2 * N)) ↦
        match (twoBlockEquiv N).symm r with
        | Sum.inl i => -y i
        | Sum.inr i => y i
  outWeight := fun _ ↦ 1
  outBias := 0

/-- Exact evaluation of `cladNet`: it computes `cladLoss` for every parameter vector `θ`. -/
theorem cladNet_eval {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    (cladNet X y).eval θ = cladLoss X y θ := by
  let g := cladNet X y
  let θ' : EuclideanSpace ℝ (Fin (![p, N, 2 * N] 0)) := θ
  let v0 : Fin (![p, N, 2 * N] (0 : Fin 2).castSucc) → ℝ := θ.ofLp
  let h1vec : Fin N → ℝ := fun i ↦ max (∑ j : Fin p, X i j * θ.ofLp j) 0
  let h1vec' : Fin (![p, N, 2 * N] (1 : Fin 2).castSucc) → ℝ := h1vec
  let W2 : Matrix (Fin (2 * N)) (Fin N) ℝ := g.weight 1
  let B2 : Fin (2 * N) → ℝ := g.bias 1
  have h0out : g.layerOut θ' (0 : Fin 2).castSucc = v0 := by
    change g.layerOut θ' 0 = θ'.ofLp
    exact g.layerOut_zero θ'
  have h1 : g.layerOut θ' (1 : Fin 2).castSucc = h1vec' := by
    change g.layerOut θ' (0 : Fin 2).succ = _
    rw [g.layerOut_succ, h0out]
    funext i
    change max ((X *ᵥ θ.ofLp + (0 : Fin N → ℝ)) i) 0 = max (∑ j : Fin p, X i j * θ.ofLp j) 0
    simp [Matrix.mulVec, dotProduct]
  have h2 : g.layerOut θ' (Fin.last 2) =
      fun r ↦ max ((g.weight 1 *ᵥ h1vec' + g.bias 1) r) 0 := by
    change g.layerOut θ' (1 : Fin 2).succ = _
    rw [g.layerOut_succ, h1]
  have heval : g.eval θ = ∑ r : Fin (2 * N), max ((W2 *ᵥ h1vec + B2) r) 0 := by
    change g.eval θ' = _
    rw [ReLUNetwork.eval_def, h2]
    change (fun _ : Fin (2 * N) ↦ (1 : ℝ)) ⬝ᵥ
      (fun r ↦ max ((W2 *ᵥ h1vec + B2) r) 0) + 0 = _
    simp only [dotProduct, one_mul, add_zero]
  rw [heval, cladLoss_def, ← Equiv.sum_comp (twoBlockEquiv N)]
  simp only [Fintype.sum_sum_type]
  have hpos : ∀ i : Fin N,
      max ((W2 *ᵥ h1vec + B2) (twoBlockEquiv N (Sum.inl i))) 0 =
        max (-(y i - max (∑ j : Fin p, X i j * θ.ofLp j) 0)) 0 := by
    intro i
    simp only [W2, B2, g, cladNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    congr 1
    dsimp only [h1vec]
    ring
  have hneg : ∀ i : Fin N,
      max ((W2 *ᵥ h1vec + B2) (twoBlockEquiv N (Sum.inr i))) 0 =
        max (y i - max (∑ j : Fin p, X i j * θ.ofLp j) 0) 0 := by
    intro i
    simp only [W2, B2, g, cladNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    congr 1
    dsimp only [h1vec]
    ring
  simp_rw [hpos, hneg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm, ← abs_eq_max_add_max_neg]

/-! ### First-Layer L1 Loss-Optimization for Deep ReLU Networks -/

namespace ReLUNetwork

/-- Replace the first hidden layer weight matrix `W₁` and bias vector `b₁` of a network with at
least one hidden layer, keeping all subsequent layers fixed. -/
def withFirstLayer {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    (W₁ : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) (b₁ : Fin (n 1) → ℝ) : ReLUNetwork n where
  weight l := Fin.cases W₁ (fun l' ↦ f.weight l'.succ) l
  bias l := Fin.cases b₁ (fun l' ↦ f.bias l'.succ) l
  outWeight := f.outWeight
  outBias := f.outBias

/-- First-layer weight of `f.withFirstLayer W₁ b₁`. -/
@[simp] theorem withFirstLayer_weight_zero {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    (W₁ : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) (b₁ : Fin (n 1) → ℝ) :
    (f.withFirstLayer W₁ b₁).weight 0 = W₁ := by rfl

/-- Higher-layer weights of `f.withFirstLayer W₁ b₁` coincide with those of `f`. -/
@[simp] theorem withFirstLayer_weight_succ {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    (W₁ : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) (b₁ : Fin (n 1) → ℝ) (l : Fin L) :
    (f.withFirstLayer W₁ b₁).weight l.succ = f.weight l.succ := by rfl

/-- First-layer bias of `f.withFirstLayer W₁ b₁`. -/
@[simp] theorem withFirstLayer_bias_zero {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    (W₁ : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) (b₁ : Fin (n 1) → ℝ) :
    (f.withFirstLayer W₁ b₁).bias 0 = b₁ := by rfl

/-- Higher-layer biases of `f.withFirstLayer W₁ b₁` coincide with those of `f`. -/
@[simp] theorem withFirstLayer_bias_succ {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    (W₁ : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) (b₁ : Fin (n 1) → ℝ) (l : Fin L) :
    (f.withFirstLayer W₁ b₁).bias l.succ = f.bias l.succ := by rfl

/-- Output weights of `f.withFirstLayer W₁ b₁` coincide with those of `f`. -/
@[simp] theorem withFirstLayer_outWeight {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    (W₁ : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) (b₁ : Fin (n 1) → ℝ) :
    (f.withFirstLayer W₁ b₁).outWeight = f.outWeight := by rfl

/-- Output bias of `f.withFirstLayer W₁ b₁` coincides with that of `f`. -/
@[simp] theorem withFirstLayer_outBias {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    (W₁ : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) (b₁ : Fin (n 1) → ℝ) :
    (f.withFirstLayer W₁ b₁).outBias = f.outBias := by rfl

/-- Replacing the first layer with the network's own first layer recovers `f`. -/
@[simp] theorem withFirstLayer_self {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n) :
    f.withFirstLayer (f.weight 0) (f.bias 0) = f := by
  refine ReLUNetwork.ext ?_ ?_ rfl rfl
  · funext l
    refine Fin.cases rfl (fun _ ↦ rfl) l
  · funext l
    refine Fin.cases rfl (fun _ ↦ rfl) l

end ReLUNetwork

/-- Row-wise flattening of first-layer parameters `(W₁, b₁) ∈ ℝ^{n₁ × n₀} × ℝ^{n₁}` into a
vector `θ̃ ∈ ℝ^{n₁ (n₀ + 1)}`, placing weights row-by-row followed by biases. -/
def flattenFirstLayer {n₀ n₁ : ℕ} (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₁ : Fin n₁ → ℝ) :
    EuclideanSpace ℝ (Fin (n₁ * (n₀ + 1))) :=
  WithLp.toLp 2 fun k ↦
    match (firstLayerParamEquiv n₀ n₁).symm k with
    | Sum.inl (i, j) => W₁ i j
    | Sum.inr i => b₁ i

/-- Weight coordinate formula for `flattenFirstLayer`: index `i * n₀ + j` stores `W₁ i j`. -/
theorem flattenFirstLayer_apply_weight {n₀ n₁ : ℕ} (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b₁ : Fin n₁ → ℝ) (i : Fin n₁) (j : Fin n₀) :
    (flattenFirstLayer W₁ b₁).ofLp
      ⟨i.val * n₀ + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ = W₁ i j := by
  have hk : firstLayerParamEquiv n₀ n₁ (Sum.inl (i, j)) =
      ⟨i.val * n₀ + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ := by
    ext; simp [firstLayerParamEquiv, finProdFinEquiv, finSumFinEquiv]; ring
  rw [← hk, flattenFirstLayer, WithLp.ofLp_toLp, Equiv.symm_apply_apply]

/-- Bias coordinate formula for `flattenFirstLayer`: index `n₁ * n₀ + i` stores `b₁ i`. -/
theorem flattenFirstLayer_apply_bias {n₀ n₁ : ℕ} (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b₁ : Fin n₁ → ℝ) (i : Fin n₁) :
    (flattenFirstLayer W₁ b₁).ofLp
      ⟨n₁ * n₀ + i.val, by have := i.isLt; nlinarith⟩ = b₁ i := by
  have hk : firstLayerParamEquiv n₀ n₁ (Sum.inr i) =
      ⟨n₁ * n₀ + i.val, by have := i.isLt; nlinarith⟩ := by
    ext; simp [firstLayerParamEquiv, finSumFinEquiv]
  rw [← hk, flattenFirstLayer, WithLp.ofLp_toLp, Equiv.symm_apply_apply]

/-- `N`-fold block-diagonal replication `D_N(W) ∈ ℝ^{(N a) × (N b)}` of `W ∈ ℝ^{a × b}`. -/
def blockDiagRep {a b : ℕ} (N : ℕ) (W : Matrix (Fin a) (Fin b) ℝ) :
    Matrix (Fin (N * a)) (Fin (N * b)) ℝ :=
  Matrix.of fun r c ↦
    if (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).1 then
      W (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2
    else 0

/-- `N`-fold stacked replication `T_N(b) ∈ ℝ^{N a}` of `b ∈ ℝ^a`. -/
def stackVec {a : ℕ} (N : ℕ) (b : Fin a → ℝ) : Fin (N * a) → ℝ :=
  fun r ↦ b (finProdFinEquiv.symm r).2

/-- Entrywise formula for `stackVec` on block `(i, j)`. -/
@[simp] theorem stackVec_apply {a : ℕ} (N : ℕ) (b : Fin a → ℝ) (i : Fin N) (j : Fin a) :
    stackVec N b (finProdFinEquiv (i, j)) = b j := by
  simp [stackVec]

/-- Block action of `blockDiagRep N W`: multiplying a stacked vector applies `W` independently to
each block `i : Fin N`. -/
theorem blockDiagRep_mulVec {a b : ℕ} (N : ℕ) (W : Matrix (Fin a) (Fin b) ℝ)
    (v : Fin (N * b) → ℝ) (i : Fin N) (j : Fin a) :
    (blockDiagRep N W *ᵥ v) (finProdFinEquiv (i, j)) =
      (W *ᵥ fun k ↦ v (finProdFinEquiv (i, k))) j := by
  simp only [Matrix.mulVec, dotProduct, blockDiagRep, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have hrow : ∀ i' : Fin N,
      (∑ k : Fin b, (if i = i' then W j k else 0) * v (finProdFinEquiv (i', k))) =
        if i = i' then ∑ k : Fin b, W j k * v (finProdFinEquiv (i', k)) else 0 :=
    fun i' ↦ by split_ifs <;> simp
  simp_rw [hrow, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The `(N n₁) × (n₁ (n₀ + 1))` sample data matrix `M_X` stacking the single-sample parameter
design blocks `M(x₁), …, M(x_N)`. -/
def firstLayerDataMatrix {N n₀ n₁ : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n₀)) :
    Matrix (Fin (N * n₁)) (Fin (n₁ * (n₀ + 1))) ℝ :=
  Matrix.of fun r c ↦
    let p := finProdFinEquiv.symm r
    match (firstLayerParamEquiv n₀ n₁).symm c with
    | Sum.inl (j', k) => if p.2 = j' then (x p.1).ofLp k else 0
    | Sum.inr j' => if p.2 = j' then 1 else 0

/-- Key action identity `M_X θ̃`: block `(i, j)` of
`firstLayerDataMatrix x *ᵥ flattenFirstLayer W₁ b₁` equals `(W₁ x_i + b₁)_j`. -/
theorem firstLayerDataMatrix_mulVec_flatten {N n₀ n₁ : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin n₀))
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₁ : Fin n₁ → ℝ) (i : Fin N) (j : Fin n₁) :
    (firstLayerDataMatrix x *ᵥ (flattenFirstLayer W₁ b₁).ofLp) (finProdFinEquiv (i, j)) =
      (W₁ *ᵥ (x i).ofLp + b₁) j := by
  simp only [Matrix.mulVec, dotProduct, firstLayerDataMatrix, Matrix.of_apply,
    Equiv.symm_apply_apply, Pi.add_apply]
  rw [← Equiv.sum_comp (firstLayerParamEquiv n₀ n₁)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, flattenFirstLayer, WithLp.ofLp_toLp,
    Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  congr 1
  have hrow : ∀ j' : Fin n₁,
      (∑ k : Fin n₀, if j = j' then (x i).ofLp k * W₁ j' k else 0) =
        if j = j' then ∑ k : Fin n₀, W₁ j' k * (x i).ofLp k else 0 := fun j' ↦ by
    split_ifs
    · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · simp
  simp_rw [hrow, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Layer width profile `(n₁ (n₀ + 1), N n₁, …, N n_{L+1}, 2N)` for the first-layer `L1`
loss network. Its input width at layer `0` is definitionally `n 1 * (n 0 + 1)`. -/
@[expose]
def firstLayerL1Widths {L : ℕ} (n : Fin (L + 2) → ℕ) (N : ℕ) : Fin (L + 3) → ℕ
  | ⟨0, _⟩ => n 1 * (n 0 + 1)
  | ⟨k + 1, _⟩ => if h : k < L + 1 then N * n ⟨k + 1, Nat.succ_lt_succ h⟩ else 2 * N

/-- Input width of `firstLayerL1Widths` is `n 1 * (n 0 + 1)`. -/
@[simp] theorem firstLayerL1Widths_zero {L : ℕ} (n : Fin (L + 2) → ℕ) (N : ℕ) :
    firstLayerL1Widths n N 0 = n 1 * (n 0 + 1) := by rfl

/-- Hidden layer width `m.castSucc.succ` of `firstLayerL1Widths` is `N * n m.succ`. -/
@[simp] theorem firstLayerL1Widths_castSucc_succ {L : ℕ} (n : Fin (L + 2) → ℕ) (N : ℕ)
    (m : Fin (L + 1)) :
    firstLayerL1Widths n N m.castSucc.succ = N * n m.succ := by
  rcases m with ⟨k, hk⟩
  simp [firstLayerL1Widths, hk]

/-- First hidden layer width of `firstLayerL1Widths` is `N * n 1`. -/
theorem firstLayerL1Widths_one {L : ℕ} (n : Fin (L + 2) → ℕ) (N : ℕ) :
    firstLayerL1Widths n N (0 : Fin (L + 2)).succ = N * n 1 :=
  firstLayerL1Widths_castSucc_succ n N 0

/-- Final hidden layer width of `firstLayerL1Widths` is `2 * N`. -/
@[simp] theorem firstLayerL1Widths_last {L : ℕ} (n : Fin (L + 2) → ℕ) (N : ℕ) :
    firstLayerL1Widths n N (Fin.last (L + 2)) = 2 * N := by
  simp [firstLayerL1Widths, Fin.last]

/-- Helper identifying the width at `l.succ` when `l.val < L + 1`. -/
private theorem firstLayerL1Widths_succ_of_lt {L : ℕ} (n : Fin (L + 2) → ℕ) (N : ℕ)
    {l : Fin (L + 2)} (hl : l.val < L + 1) :
    firstLayerL1Widths n N l.succ = N * n ⟨l.val + 1, Nat.succ_lt_succ hl⟩ := by
  have heq : l.succ = (⟨l.val, hl⟩ : Fin (L + 1)).castSucc.succ := Fin.ext rfl
  rw [heq, firstLayerL1Widths_castSucc_succ]; rfl

/-- Helper identifying the width at `l.castSucc` when `0 < l.val`. -/
private theorem firstLayerL1Widths_castSucc_of_pos {L : ℕ} (n : Fin (L + 2) → ℕ) (N : ℕ)
    {l : Fin (L + 2)} (hl : 0 < l.val) :
    firstLayerL1Widths n N l.castSucc = N * n ⟨l.val, l.isLt⟩ := by
  have hlt : l.val - 1 < L + 1 := by have := l.isLt; omega
  have heq : l.castSucc = (⟨l.val - 1, hlt⟩ : Fin (L + 1)).castSucc.succ := by
    ext; simp; omega
  rw [heq, firstLayerL1Widths_castSucc_succ]
  congr 2; ext; simp; omega

/-- Helper identifying `l = Fin.last (L + 1)` when `¬ l.val < L + 1`. -/
private theorem fin_eq_last_of_not_lt {L : ℕ} {l : Fin (L + 2)} (hl : ¬ l.val < L + 1) :
    l = Fin.last (L + 1) := by
  ext; have := l.isLt; simp only [Fin.val_last]; omega

/-- Helper identifying the width at `l.succ` as `2 * N` when `¬ l.val < L + 1`. -/
private theorem firstLayerL1Widths_succ_of_not_lt {L : ℕ} (n : Fin (L + 2) → ℕ) (N : ℕ)
    {l : Fin (L + 2)} (hl : ¬ l.val < L + 1) :
    firstLayerL1Widths n N l.succ = 2 * N := by
  rw [fin_eq_last_of_not_lt hl, Fin.succ_last, firstLayerL1Widths_last]

/-- Helper identifying the width at `l.castSucc` as `N * n (Fin.last (L + 1))` when
`¬ l.val < L + 1`. -/
private theorem firstLayerL1Widths_castSucc_of_not_lt {L : ℕ} (n : Fin (L + 2) → ℕ) (N : ℕ)
    {l : Fin (L + 2)} (hl : ¬ l.val < L + 1) :
    firstLayerL1Widths n N l.castSucc = N * n (Fin.last (L + 1)) := by
  rw [fin_eq_last_of_not_lt hl]
  have heq : (Fin.last (L + 1) : Fin (L + 2)).castSucc =
      (Fin.last L : Fin (L + 1)).castSucc.succ := Fin.ext rfl
  rw [heq, firstLayerL1Widths_castSucc_succ]; rfl

/-- The `(L + 2)`-hidden-layer ReLU network `f_L` of widths
`(n₁ (n₀ + 1), N n₁, …, N n_{L+1}, 2N)` computing the first-layer `L1` training loss
`∑ i, |f_θ(x_i) - y_i|` for a network `f` with `L + 1` hidden layers. -/
def firstLayerL1Net {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin (n 0))) (y : Fin N → ℝ) :
    ReLUNetwork (firstLayerL1Widths n N) where
  weight l :=
    if hl0 : l.val = 0 then
      Matrix.of fun r c ↦
        firstLayerDataMatrix x
          (r.cast (by have h0 : l = 0 := Fin.ext hl0; subst h0; exact firstLayerL1Widths_one n N))
          (c.cast (by have h0 : l = 0 := Fin.ext hl0; subst h0; rfl))
    else if hl : l.val < L + 1 then
      let m : Fin (L + 1) := ⟨l.val, hl⟩
      Matrix.of fun r c ↦
        blockDiagRep N (f.weight m)
          (r.cast (firstLayerL1Widths_succ_of_lt n N hl))
          (c.cast (firstLayerL1Widths_castSucc_of_pos n N (Nat.pos_of_ne_zero hl0)))
    else
      Matrix.of fun r c ↦
        let r' := r.cast (firstLayerL1Widths_succ_of_not_lt n N hl)
        let c' := c.cast (firstLayerL1Widths_castSucc_of_not_lt n N hl)
        let p := finProdFinEquiv.symm c'
        match (twoBlockEquiv N).symm r' with
        | Sum.inl i => if i = p.1 then f.outWeight p.2 else 0
        | Sum.inr i => if i = p.1 then -(f.outWeight p.2) else 0
  bias l :=
    if hl0 : l.val = 0 then
      0
    else if hl : l.val < L + 1 then
      let m : Fin (L + 1) := ⟨l.val, hl⟩
      fun r ↦ stackVec N (f.bias m) (r.cast (firstLayerL1Widths_succ_of_lt n N hl))
    else
      fun r ↦
        match (twoBlockEquiv N).symm (r.cast (firstLayerL1Widths_succ_of_not_lt n N hl)) with
        | Sum.inl i => f.outBias - y i
        | Sum.inr i => y i - f.outBias
  outWeight := fun _ ↦ 1
  outBias := 0

/-- Private accessor for layer-`0` weights of `firstLayerL1Net`. -/
private theorem firstLayerL1Net_weight_zero {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin (n 0))) (y : Fin N → ℝ)
    (r : Fin (firstLayerL1Widths n N (0 : Fin (L + 2)).succ))
    (c : Fin (firstLayerL1Widths n N 0)) :
    (firstLayerL1Net f x y).weight 0 r c =
      firstLayerDataMatrix x (r.cast (firstLayerL1Widths_one n N)) c := by
  rfl

/-- Private accessor for layer-`0` biases of `firstLayerL1Net`. -/
private theorem firstLayerL1Net_bias_zero {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin (n 0))) (y : Fin N → ℝ) :
    (firstLayerL1Net f x y).bias 0 = 0 := by
  rfl

/-- Private accessor for intermediate hidden-layer weights of `firstLayerL1Net`. -/
private theorem firstLayerL1Net_weight_mid {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin (n 0))) (y : Fin N → ℝ) (l : Fin L)
    (r : Fin (firstLayerL1Widths n N l.succ.castSucc.succ))
    (c : Fin (firstLayerL1Widths n N l.succ.castSucc.castSucc)) :
    (firstLayerL1Net f x y).weight l.succ.castSucc r c =
      blockDiagRep N (f.weight l.succ)
        (r.cast (firstLayerL1Widths_castSucc_succ n N l.succ))
        (c.cast (by
          have h := firstLayerL1Widths_castSucc_of_pos n N (l := l.succ.castSucc) (by simp)
          exact h)) := by
  have hne : l.succ.castSucc.val ≠ 0 := by simp
  have hlt : l.succ.castSucc.val < L + 1 := l.succ.isLt
  simp only [firstLayerL1Net, hne, dite_false, hlt, dite_true, Matrix.of_apply]
  congr 1

/-- Private accessor for intermediate hidden-layer biases of `firstLayerL1Net`. -/
private theorem firstLayerL1Net_bias_mid {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n)
    {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin (n 0))) (y : Fin N → ℝ) (l : Fin L)
    (r : Fin (firstLayerL1Widths n N l.succ.castSucc.succ)) :
    (firstLayerL1Net f x y).bias l.succ.castSucc r =
      stackVec N (f.bias l.succ) (r.cast (firstLayerL1Widths_castSucc_succ n N l.succ)) := by
  have hne : l.succ.castSucc.val ≠ 0 := by simp
  have hlt : l.succ.castSucc.val < L + 1 := l.succ.isLt
  simp only [firstLayerL1Net, hne, dite_false, hlt, dite_true]
  congr 1

/-- Layer-by-layer invariant for `firstLayerL1Net`: at hidden layer `m.castSucc.succ`, block
`(i, j)` of the network's output equals the `j`-th output of `f.withFirstLayer W₁ b₁` at layer
`m.succ` on sample `x i`. -/
private theorem firstLayerL1Net_layerOut_eq {L : ℕ} {n : Fin (L + 2) → ℕ}
    (f : ReLUNetwork n) {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin (n 0))) (y : Fin N → ℝ)
    (W₁ : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) (b₁ : Fin (n 1) → ℝ)
    (m : Fin (L + 1)) (i : Fin N) (j : Fin (n m.succ)) :
    (firstLayerL1Net f x y).layerOut (flattenFirstLayer W₁ b₁) m.castSucc.succ
        ((finProdFinEquiv (i, j)).cast (firstLayerL1Widths_castSucc_succ n N m).symm) =
      (f.withFirstLayer W₁ b₁).layerOut (x i) m.succ j := by
  let θ' : EuclideanSpace ℝ (Fin (firstLayerL1Widths n N 0)) := flattenFirstLayer W₁ b₁
  change (firstLayerL1Net f x y).layerOut θ' m.castSucc.succ _ = _
  induction m using Fin.induction with
  | zero =>
    have h0g : (firstLayerL1Net f x y).layerOut θ' (0 : Fin (L + 1)).castSucc.castSucc =
        θ'.ofLp := by
      change (firstLayerL1Net f x y).layerOut θ' 0 = θ'.ofLp
      exact ReLUNetwork.layerOut_zero _ _
    have h0f : (f.withFirstLayer W₁ b₁).layerOut (x i) (0 : Fin (L + 1)).castSucc =
        (x i).ofLp := by
      change (f.withFirstLayer W₁ b₁).layerOut (x i) 0 = (x i).ofLp
      exact ReLUNetwork.layerOut_zero _ _
    rw [ReLUNetwork.layerOut_succ, ReLUNetwork.layerOut_succ, h0g, h0f,
      ReLUNetwork.withFirstLayer_weight_zero, ReLUNetwork.withFirstLayer_bias_zero]
    dsimp only
    congr 1
    let j1 : Fin (n 1) := j
    have hbias0 : (firstLayerL1Net f x y).bias (0 : Fin (L + 1)).castSucc
        ((finProdFinEquiv (i, j)).cast (firstLayerL1Widths_castSucc_succ n N 0).symm) = 0 := by
      change (firstLayerL1Net f x y).bias 0
        ((finProdFinEquiv (i, j)).cast (firstLayerL1Widths_castSucc_succ n N 0).symm) = 0
      rw [firstLayerL1Net_bias_zero]
      rfl
    simp only [Pi.add_apply, hbias0, add_zero]
    let r0 : Fin (firstLayerL1Widths n N (0 : Fin (L + 2)).succ) :=
      (finProdFinEquiv (i, j1)).cast (firstLayerL1Widths_one n N).symm
    have hsum :
        ((firstLayerL1Net f x y).weight (0 : Fin (L + 1)).castSucc *ᵥ θ'.ofLp)
          ((finProdFinEquiv (i, j)).cast (firstLayerL1Widths_castSucc_succ n N 0).symm) =
        (firstLayerDataMatrix x *ᵥ (flattenFirstLayer W₁ b₁).ofLp) (finProdFinEquiv (i, j1)) := by
      change ((firstLayerL1Net f x y).weight 0 *ᵥ θ'.ofLp) r0 = _
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hw : (firstLayerL1Net f x y).weight 0 r0 c =
          firstLayerDataMatrix x (finProdFinEquiv (i, j1)) c := by
        have h1 := firstLayerL1Net_weight_zero f x y r0 c
        have hr : r0.cast (firstLayerL1Widths_one n N) = finProdFinEquiv (i, j1) := Fin.ext rfl
        rw [hr] at h1
        exact h1
      exact congrArg (fun v ↦ v * θ'.ofLp c) hw
    rw [hsum, firstLayerDataMatrix_mulVec_flatten]
    rfl
  | succ l ih =>
    rw [ReLUNetwork.layerOut_succ, ReLUNetwork.layerOut_succ,
      ReLUNetwork.withFirstLayer_weight_succ, ReLUNetwork.withFirstLayer_bias_succ]
    simp only [Pi.add_apply, firstLayerL1Net_bias_mid]
    have hbias :
        stackVec N (f.bias l.succ)
          (((finProdFinEquiv (i, j)).cast
            (firstLayerL1Widths_castSucc_succ n N l.succ).symm).cast
            (firstLayerL1Widths_castSucc_succ n N l.succ)) =
        f.bias l.succ j := by
      have hcast :
          (((finProdFinEquiv (i, j)).cast
            (firstLayerL1Widths_castSucc_succ n N l.succ).symm).cast
            (firstLayerL1Widths_castSucc_succ n N l.succ)) = finProdFinEquiv (i, j) :=
        Fin.ext rfl
      rw [hcast, stackVec_apply]
    rw [hbias]
    congr 1
    let hcastW : firstLayerL1Widths n N l.succ.castSucc.castSucc = N * n l.succ.castSucc :=
      firstLayerL1Widths_castSucc_of_pos n N (l := l.succ.castSucc) (by simp)
    let v : Fin (N * n l.succ.castSucc) → ℝ := fun c ↦
      (firstLayerL1Net f x y).layerOut θ' l.castSucc.castSucc.succ
        (c.cast (firstLayerL1Widths_castSucc_succ n N l.castSucc).symm)
    have hsum :
        ((firstLayerL1Net f x y).weight l.succ.castSucc *ᵥ
            (firstLayerL1Net f x y).layerOut θ' l.succ.castSucc.castSucc)
          ((finProdFinEquiv (i, j)).cast (firstLayerL1Widths_castSucc_succ n N l.succ).symm) =
        (blockDiagRep N (f.weight l.succ) *ᵥ v) (finProdFinEquiv (i, j)) := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_equiv (finCongr hcastW) (by simp) fun c _ ↦ ?_
      rw [firstLayerL1Net_weight_mid]
      have hr : (((finProdFinEquiv (i, j)).cast
          (firstLayerL1Widths_castSucc_succ n N l.succ).symm).cast
          (firstLayerL1Widths_castSucc_succ n N l.succ)) = finProdFinEquiv (i, j) := Fin.ext rfl
      have hc : (firstLayerL1Net f x y).layerOut θ' l.succ.castSucc.castSucc c =
          v (finCongr hcastW c) :=
        layerOut_congr (firstLayerL1Net f x y) θ' (Fin.ext rfl) _ _ rfl
      rw [hr, hc]
      rfl
    rw [hsum, blockDiagRep_mulVec]
    have hv_eq : (fun k ↦ v (finProdFinEquiv (i, k))) =
        (f.withFirstLayer W₁ b₁).layerOut (x i) l.succ.castSucc :=
      funext fun k ↦ ih k
    rw [hv_eq]

/-- Exact evaluation of `firstLayerL1Net`: evaluated at the flattened first-layer parameters
`flattenFirstLayer W₁ b₁`, it equals the `L1` training loss
`∑ i : Fin N, |(f.withFirstLayer W₁ b₁).eval (x i) - y i|`. -/
theorem firstLayerL1Net_eval {L : ℕ} {n : Fin (L + 2) → ℕ} (f : ReLUNetwork n) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin (n 0))) (y : Fin N → ℝ)
    (W₁ : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) (b₁ : Fin (n 1) → ℝ) :
    (firstLayerL1Net f x y).eval (flattenFirstLayer W₁ b₁) =
      ∑ i : Fin N, |(f.withFirstLayer W₁ b₁).eval (x i) - y i| := by
  let θ' : EuclideanSpace ℝ (Fin (firstLayerL1Widths n N 0)) := flattenFirstLayer W₁ b₁
  change (firstLayerL1Net f x y).eval θ' = _
  rw [ReLUNetwork.eval_def]
  let lLast : Fin (L + 2) := Fin.last (L + 1)
  have hl0 : lLast.val ≠ 0 := by simp [lLast]
  have hlt : ¬ lLast.val < L + 1 := by simp [lLast]
  change (fun _ ↦ (1 : ℝ)) ⬝ᵥ (firstLayerL1Net f x y).layerOut θ' lLast.succ + 0 = _
  rw [ReLUNetwork.layerOut_succ, add_zero]
  simp only [dotProduct, one_mul]
  let eOut : Fin N ⊕ Fin N ≃ Fin (firstLayerL1Widths n N lLast.succ) :=
    (twoBlockEquiv N).trans (finCongr (firstLayerL1Widths_succ_of_not_lt n N hlt).symm)
  rw [← Equiv.sum_comp eOut, Fintype.sum_sum_type]
  let hLast : Fin N → Fin (n (Fin.last (L + 1))) → ℝ :=
    fun i ↦ (f.withFirstLayer W₁ b₁).layerOut (x i) (Fin.last (L + 1))
  let eIn := (finCongr (firstLayerL1Widths_castSucc_of_not_lt n N hlt)).trans finProdFinEquiv.symm
  have hlayer_last : ∀ (i' : Fin N) (j : Fin (n (Fin.last (L + 1)))),
      (firstLayerL1Net f x y).layerOut θ' lLast.castSucc (eIn.symm (i', j)) = hLast i' j := by
    intro i' j
    have h1 := firstLayerL1Net_layerOut_eq f x y W₁ b₁ (Fin.last L) i' j
    have h2 : (firstLayerL1Net f x y).layerOut θ' lLast.castSucc (eIn.symm (i', j)) =
        (firstLayerL1Net f x y).layerOut θ' (Fin.last L).castSucc.succ
          ((finProdFinEquiv (i', j)).cast
            (firstLayerL1Widths_castSucc_succ n N (Fin.last L)).symm) :=
      layerOut_congr (firstLayerL1Net f x y) θ' (Fin.ext rfl) _ _ (by simp [eIn])
    exact h2.trans h1
  have hdot : ∀ (sgn : ℝ) (i : Fin N),
      (∑ c : Fin (firstLayerL1Widths n N lLast.castSucc),
        (if i = (finProdFinEquiv.symm
            (c.cast (firstLayerL1Widths_castSucc_of_not_lt n N hlt))).1
          then sgn * f.outWeight (finProdFinEquiv.symm
            (c.cast (firstLayerL1Widths_castSucc_of_not_lt n N hlt))).2
          else 0) * (firstLayerL1Net f x y).layerOut θ' lLast.castSucc c) =
        sgn * (f.outWeight ⬝ᵥ hLast i) := by
    intro sgn i
    rw [← Equiv.sum_comp eIn.symm, Fintype.sum_prod_type]
    have hsimp : ∀ (i' : Fin N) (j : Fin (n (Fin.last (L + 1)))),
        (if i = (finProdFinEquiv.symm
            ((eIn.symm (i', j)).cast (firstLayerL1Widths_castSucc_of_not_lt n N hlt))).1
          then sgn * f.outWeight (finProdFinEquiv.symm
            ((eIn.symm (i', j)).cast (firstLayerL1Widths_castSucc_of_not_lt n N hlt))).2
          else 0) * (firstLayerL1Net f x y).layerOut θ' lLast.castSucc (eIn.symm (i', j)) =
        if i = i' then sgn * (f.outWeight j * hLast i' j) else 0 := by
      intro i' j
      have he : finProdFinEquiv.symm
          ((eIn.symm (i', j)).cast (firstLayerL1Widths_castSucc_of_not_lt n N hlt)) = (i', j) := by
        simp [eIn]
      rw [he, hlayer_last i' j]
      split_ifs <;> ring
    simp_rw [hsimp]
    have hrow : ∀ i' : Fin N,
        (∑ j : Fin (n (Fin.last (L + 1))),
          if i = i' then sgn * (f.outWeight j * hLast i' j) else 0) =
        if i = i' then sgn * (f.outWeight ⬝ᵥ hLast i') else 0 := fun i' ↦ by
      split_ifs <;> simp [dotProduct, Finset.mul_sum]
    simp_rw [hrow, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hw_pos : ∀ (i : Fin N) (c : Fin (firstLayerL1Widths n N lLast.castSucc)),
      (firstLayerL1Net f x y).weight lLast (eOut (Sum.inl i)) c =
        if i = (finProdFinEquiv.symm
            (c.cast (firstLayerL1Widths_castSucc_of_not_lt n N hlt))).1
        then f.outWeight (finProdFinEquiv.symm
            (c.cast (firstLayerL1Widths_castSucc_of_not_lt n N hlt))).2
        else 0 := by
    intro i c
    have hr : (eOut (Sum.inl i)).cast (firstLayerL1Widths_succ_of_not_lt n N hlt) =
        twoBlockEquiv N (Sum.inl i) := Fin.ext rfl
    simp only [firstLayerL1Net, hl0, dite_false, hlt, Matrix.of_apply, hr, Equiv.symm_apply_apply]
  have hw_neg : ∀ (i : Fin N) (c : Fin (firstLayerL1Widths n N lLast.castSucc)),
      (firstLayerL1Net f x y).weight lLast (eOut (Sum.inr i)) c =
        if i = (finProdFinEquiv.symm
            (c.cast (firstLayerL1Widths_castSucc_of_not_lt n N hlt))).1
        then -(f.outWeight (finProdFinEquiv.symm
            (c.cast (firstLayerL1Widths_castSucc_of_not_lt n N hlt))).2)
        else 0 := by
    intro i c
    have hr : (eOut (Sum.inr i)).cast (firstLayerL1Widths_succ_of_not_lt n N hlt) =
        twoBlockEquiv N (Sum.inr i) := Fin.ext rfl
    simp only [firstLayerL1Net, hl0, dite_false, hlt, Matrix.of_apply, hr, Equiv.symm_apply_apply]
  have hb_pos : ∀ i : Fin N,
      (firstLayerL1Net f x y).bias lLast (eOut (Sum.inl i)) = f.outBias - y i := by
    intro i
    have hr : (eOut (Sum.inl i)).cast (firstLayerL1Widths_succ_of_not_lt n N hlt) =
        twoBlockEquiv N (Sum.inl i) := Fin.ext rfl
    simp only [firstLayerL1Net, hl0, dite_false, hlt, hr, Equiv.symm_apply_apply]
  have hb_neg : ∀ i : Fin N,
      (firstLayerL1Net f x y).bias lLast (eOut (Sum.inr i)) = y i - f.outBias := by
    intro i
    have hr : (eOut (Sum.inr i)).cast (firstLayerL1Widths_succ_of_not_lt n N hlt) =
        twoBlockEquiv N (Sum.inr i) := Fin.ext rfl
    simp only [firstLayerL1Net, hl0, dite_false, hlt, hr, Equiv.symm_apply_apply]
  have hpos : ∀ i : Fin N,
      ((firstLayerL1Net f x y).weight lLast *ᵥ
          (firstLayerL1Net f x y).layerOut θ' lLast.castSucc +
        (firstLayerL1Net f x y).bias lLast) (eOut (Sum.inl i)) =
      (f.withFirstLayer W₁ b₁).eval (x i) - y i := by
    intro i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hw_pos, hb_pos]
    have hd := hdot 1 i
    simp only [one_mul] at hd
    rw [hd, ReLUNetwork.eval_def, ReLUNetwork.withFirstLayer_outWeight,
      ReLUNetwork.withFirstLayer_outBias]
    dsimp only [hLast]; ring
  have hneg : ∀ i : Fin N,
      ((firstLayerL1Net f x y).weight lLast *ᵥ
          (firstLayerL1Net f x y).layerOut θ' lLast.castSucc +
        (firstLayerL1Net f x y).bias lLast) (eOut (Sum.inr i)) =
      -((f.withFirstLayer W₁ b₁).eval (x i) - y i) := by
    intro i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hw_neg, hb_neg]
    have hd := hdot (-1) i
    simp only [neg_one_mul] at hd
    rw [hd, ReLUNetwork.eval_def, ReLUNetwork.withFirstLayer_outWeight,
      ReLUNetwork.withFirstLayer_outBias]
    dsimp only [hLast]; ring
  simp_rw [hpos, hneg, ← Finset.sum_add_distrib, ← abs_eq_max_add_max_neg]

/-- Non-regularity of `firstLayerL1Net` at the origin `0` whenever `n₁ > 0` and `N > n₀ + 1`:
because the first-layer bias vector is `0` and every row of `M_X` has a unit bias entry `1 ≠ 0`,
all `N * n₁` first-layer neurons are critical at `0`, exceeding the input dimension
`n₁ * (n₀ + 1)`. -/
theorem firstLayerL1Net_not_isRegularPoint_zero {L : ℕ} {n : Fin (L + 2) → ℕ}
    (f : ReLUNetwork n) {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin (n 0))) (y : Fin N → ℝ)
    (hn₁ : 0 < n 1) (hN : n 0 + 1 < N) :
    ¬ (firstLayerL1Net f x y).IsRegularPoint 0 := by
  intro hreg
  let g := firstLayerL1Net f x y
  let s := g.activationPattern 0
  have hs : s ∈ g.compatiblePatterns 0 := g.activationPattern_mem_compatiblePatterns 0
  have hle : (g.criticalIndices 0).card ≤ n 1 * (n 0 + 1) := hreg.card_criticalIndices_le
  rw [hreg.criticalIndices_eq_subj hs] at hle
  let l0 : Fin (L + 2) := 0
  let S : Finset (NeuronIdx (firstLayerL1Widths n N)) :=
    Finset.univ.image fun r : Fin (firstLayerL1Widths n N l0.succ) ↦ (⟨l0, r⟩ : NeuronIdx _)
  have hS_sub : S ⊆ g.subjCriticalIndices s 0 := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨r, _, rfl⟩
    rw [g.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [g.subjReluArgs_def]
      have h0 : g.subjLayerOut s 0 l0.castSucc = 0 := by
        change g.subjLayerOut s 0 0 = 0
        exact g.subjLayerOut_zero s 0
      rw [h0, Matrix.mulVec_zero, firstLayerL1Net_bias_zero, zero_add]
      rfl
    · intro hv0
      let r' : Fin (N * n 1) := r.cast (firstLayerL1Widths_one n N)
      let j : Fin (n 1) := (finProdFinEquiv.symm r').2
      let col : Fin (firstLayerL1Widths n N 0) := firstLayerParamEquiv (n 0) (n 1) (Sum.inr j)
      have hcoord : (g.normalVec s l0 r).ofLp col = 0 := by rw [hv0]; rfl
      rw [g.normalVec_apply, Matrix.mul_apply] at hcoord
      have hM : ∀ q : Fin (firstLayerL1Widths n N 0),
          g.subjLayerMatrix s 0 q col = if q = col then 1 else 0 := by
        intro q
        rw [g.subjLayerMatrix_zero s]
        rfl
      have hsum : ∑ q : Fin (firstLayerL1Widths n N l0.castSucc),
          g.weight l0 r q * g.subjLayerMatrix s l0.castSucc q col =
          g.weight 0 r col := by
        let wRow : Fin (firstLayerL1Widths n N 0) → ℝ := fun q ↦ g.weight 0 r q
        change ∑ q : Fin (firstLayerL1Widths n N 0),
          wRow q * g.subjLayerMatrix s 0 q col = wRow col
        simp_rw [hM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, firstLayerL1Net_weight_zero] at hcoord
      have hval : firstLayerDataMatrix x r' col = 1 := by
        simp [firstLayerDataMatrix, col, r', j]
      rw [hval] at hcoord
      exact one_ne_zero hcoord
  have hS_card : S.card = N * n 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ hEq ↦ eq_of_heq (Sigma.mk.inj hEq).2),
      Finset.card_univ, Fintype.card_fin]
    exact firstLayerL1Widths_one n N
  have hcard_le : N * n 1 ≤ n 1 * (n 0 + 1) :=
    hS_card ▸ (Finset.card_le_card hS_sub).trans hle
  nlinarith

/-! ### LASSO Optimization as Quadratic Deep ReLU Programming -/

/-- Classical squared-error LASSO objective `‖y - X θ‖₂² + λ ∑ j, |θ_j|`. -/
noncomputable def lassoLoss {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (lam : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖WithLp.toLp 2 (y - X *ᵥ θ.ofLp)‖ ^ 2 + lam * ∑ j : Fin p, |θ.ofLp j|

/-- Definitional unfolding lemma for `lassoLoss`. -/
theorem lassoLoss_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (lam : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    lassoLoss X y lam θ =
      ‖WithLp.toLp 2 (y - X *ᵥ θ.ofLp)‖ ^ 2 + lam * ∑ j : Fin p, |θ.ofLp j| := by rfl

/-- The Gram matrix `Xᵀ * X` of any real design matrix `X` is positive semidefinite. -/
theorem posSemidef_transpose_mul_self {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) :
    (Xᵀ * X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose, Matrix.mul_apply]
  · have hq : dotProduct (star v) ((Xᵀ * X) *ᵥ v) = dotProduct (X *ᵥ v) (X *ᵥ v) := by
      simp only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hq]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((X *ᵥ v) i)

/-- If `X` has injective column action (`X.mulVec` injective), then `Xᵀ * X` is positive definite.
-/
theorem posDef_transpose_mul_self_of_injective {N p : ℕ} {X : Matrix (Fin N) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) : (Xᵀ * X).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_transpose_mul_self X).isHermitian, fun v hv ↦ ?_⟩
  have hXv : X *ᵥ v ≠ 0 := fun h0 ↦ hv (hX (by simpa only [Matrix.mulVec_zero] using h0))
  have hq : dotProduct (star v) ((Xᵀ * X) *ᵥ v) = dotProduct (X *ᵥ v) (X *ᵥ v) := by
    simp only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hXv
  exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg ((X *ᵥ v) k))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- One-hidden-layer ReLU network of widths `(p, 2p + 2, 1)` computing the piecewise-affine part
`‖y‖₂² - 2 ⟨Xᵀ y, θ⟩ + λ ∑ j, |θ_j|` of the LASSO objective. -/
def lassoReLUNet {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (lam : ℝ) : ReLUNetwork ![p, 2 * p + 2] where
  weight
    | ⟨0, _⟩ => (Matrix.of fun (r : Fin (2 * p + 2)) (c : Fin p) ↦
        match (lassoIdxEquiv p).symm r with
        | Sum.inl (Sum.inl j) => if j = c then lam else 0
        | Sum.inl (Sum.inr j) => if j = c then -lam else 0
        | Sum.inr k => if k = 0 then -2 * (Xᵀ *ᵥ y) c else 2 * (Xᵀ *ᵥ y) c :
        Matrix (Fin (2 * p + 2)) (Fin p) ℝ)
  bias
    | ⟨0, _⟩ => 0
  outWeight := fun (r : Fin (2 * p + 2)) ↦
    match (lassoIdxEquiv p).symm r with
    | Sum.inl _ => 1
    | Sum.inr k => if k = 0 then 1 else -1
  outBias := ∑ i : Fin N, y i ^ 2

/-- Quadratic Deep ReLU representation of the classical squared-error LASSO objective: for
`lam ≥ 0`, `quadDRPObj (lassoReLUNet X y lam) (Xᵀ * X) θ = lassoLoss X y lam θ`. -/
theorem quadDRPObj_lassoReLUNet_eq_lassoLoss {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (y : Fin N → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (θ : EuclideanSpace ℝ (Fin p)) :
    quadDRPObj (lassoReLUNet X y lam) (Xᵀ * X) θ = lassoLoss X y lam θ := by
  let g := lassoReLUNet X y lam
  let A' : Matrix (Fin (![p, 2 * p + 2] 0)) (Fin (![p, 2 * p + 2] 0)) ℝ := Xᵀ * X
  let θ' : EuclideanSpace ℝ (Fin (![p, 2 * p + 2] 0)) := θ
  let v0 : Fin (![p, 2 * p + 2] (0 : Fin 1).castSucc) → ℝ := θ.ofLp
  let W : Matrix (Fin (2 * p + 2)) (Fin p) ℝ := g.weight 0
  let ow : Fin (2 * p + 2) → ℝ := g.outWeight
  change quadDRPObj g A' θ' = _
  rw [quadDRPObj_def, Geometry.matrixQuadForm_apply, ReLUNetwork.eval_def, lassoLoss_def]
  have h0out : g.layerOut θ' (0 : Fin 1).castSucc = v0 := by
    change g.layerOut θ' 0 = θ'.ofLp
    exact g.layerOut_zero θ'
  have hlayer : g.layerOut θ' (Fin.last 1) =
      fun r ↦ max ((g.weight 0 *ᵥ v0 + g.bias 0) r) 0 := by
    change g.layerOut θ' (0 : Fin 1).succ = _
    rw [g.layerOut_succ, h0out]
  have hnet : g.outWeight ⬝ᵥ g.layerOut θ' (Fin.last 1) + g.outBias =
      lam * ∑ j : Fin p, |θ.ofLp j| - 2 * dotProduct (Xᵀ *ᵥ y) θ.ofLp + ∑ i : Fin N, y i ^ 2 := by
    rw [hlayer]
    change ow ⬝ᵥ (fun r ↦ max ((W *ᵥ θ.ofLp + (0 : Fin (2 * p + 2) → ℝ)) r) 0) +
        (∑ i : Fin N, y i ^ 2) = _
    congr 1
    simp only [dotProduct, add_zero]
    rw [← Equiv.sum_comp (lassoIdxEquiv p)]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hpos : ∀ j : Fin p,
        ow (lassoIdxEquiv p (Sum.inl (Sum.inl j))) *
          max ((W *ᵥ θ.ofLp) (lassoIdxEquiv p (Sum.inl (Sum.inl j)))) 0 =
        lam * max (θ.ofLp j) 0 := by
      intro j
      simp only [ow, W, g, lassoReLUNet, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact max_mul_zero_of_nonneg hlam (θ.ofLp j)
    have hneg : ∀ j : Fin p,
        ow (lassoIdxEquiv p (Sum.inl (Sum.inr j))) *
          max ((W *ᵥ θ.ofLp) (lassoIdxEquiv p (Sum.inl (Sum.inr j)))) 0 =
        lam * max (-(θ.ofLp j)) 0 := by
      intro j
      simp only [ow, W, g, lassoReLUNet, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [show -lam * θ.ofLp j = lam * -(θ.ofLp j) by ring]
      exact max_mul_zero_of_nonneg hlam (-(θ.ofLp j))
    have hl1 :
        ow (lassoIdxEquiv p (Sum.inr 0)) *
          max ((W *ᵥ θ.ofLp) (lassoIdxEquiv p (Sum.inr 0))) 0 =
        max (-(2 * dotProduct (Xᵀ *ᵥ y) θ.ofLp)) 0 := by
      simp only [ow, W, g, lassoReLUNet, Equiv.symm_apply_apply, ite_true, one_mul, Matrix.mulVec,
        dotProduct, Matrix.of_apply]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hl2 :
        ow (lassoIdxEquiv p (Sum.inr 1)) *
          max ((W *ᵥ θ.ofLp) (lassoIdxEquiv p (Sum.inr 1))) 0 =
        -max (2 * dotProduct (Xᵀ *ᵥ y) θ.ofLp) 0 := by
      simp only [ow, W, g, lassoReLUNet, Equiv.symm_apply_apply, Fin.one_eq_zero_iff,
        Nat.succ_ne_self, ite_false, neg_one_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
      congr 2
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hpos, hneg, hl1, hl2, ← Finset.sum_add_distrib, ← mul_add,
      ← abs_eq_max_add_max_neg, ← Finset.mul_sum]
    have hlin := eq_max_sub_max_neg (-(2 * dotProduct (Xᵀ *ᵥ y) θ.ofLp))
    rw [neg_neg] at hlin
    have hlin' : max (-(2 * dotProduct (Xᵀ *ᵥ y) θ.ofLp)) 0 +
        -max (2 * dotProduct (Xᵀ *ᵥ y) θ.ofLp) 0 = -(2 * dotProduct (Xᵀ *ᵥ y) θ.ofLp) := by
      linarith
    rw [hlin']
    simp only [dotProduct]
    ring
  have hnorm : ‖WithLp.toLp 2 (y - X *ᵥ θ.ofLp)‖ ^ 2 =
      ∑ i : Fin N, y i ^ 2 - 2 * dotProduct (Xᵀ *ᵥ y) θ.ofLp +
        dotProduct θ'.ofLp (A' *ᵥ θ'.ofLp) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    have hexp : ∑ i : Fin N, (y i - (X *ᵥ θ.ofLp) i) ^ 2 =
        (∑ i : Fin N, y i ^ 2) - 2 * dotProduct y (X *ᵥ θ.ofLp) +
          dotProduct (X *ᵥ θ.ofLp) (X *ᵥ θ.ofLp) := by
      simp only [dotProduct, Finset.mul_sum]
      have hsub : ∀ i : Fin N, (y i - (X *ᵥ θ.ofLp) i) ^ 2 =
          y i ^ 2 - 2 * (y i * (X *ᵥ θ.ofLp) i) + (X *ᵥ θ.ofLp) i * (X *ᵥ θ.ofLp) i :=
        fun _ ↦ by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : dotProduct y (X *ᵥ θ.ofLp) = dotProduct (Xᵀ *ᵥ y) θ.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hquad : dotProduct (X *ᵥ θ.ofLp) (X *ᵥ θ.ofLp) =
        dotProduct θ'.ofLp (A' *ᵥ θ'.ofLp) := by
      symm
      change dotProduct θ.ofLp ((Xᵀ * X) *ᵥ θ.ofLp) = dotProduct (X *ᵥ θ.ofLp) (X *ᵥ θ.ofLp)
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hexp, hcross, hquad]
  rw [hnet, hnorm]; ring

/-! ### Relation to Gradient Descent Procedures -/

/-- Steepest-descent directional derivative theorem: if `φ : ℝ^{n₀} → ℝ` is Fréchet differentiable
at `x` with gradient `g`, then for every nonzero direction `v`, the normalized directional
derivative equals `⟨v / ‖v‖, g⟩`, is bounded below by `-‖g‖` by Cauchy–Schwarz, and attains this
global minimum along every negative gradient ray `v = -(α • g)` (`α > 0`, `g ≠ 0`). -/
theorem steepest_descent_directional_deriv {n₀ : ℕ}
    {φ : EuclideanSpace ℝ (Fin n₀) → ℝ} {g x : EuclideanSpace ℝ (Fin n₀)}
    (hφ : HasFDerivAt φ (innerSL ℝ g) x) :
    (∀ v : EuclideanSpace ℝ (Fin n₀), v ≠ 0 →
      Tendsto (fun t : ℝ ↦ (φ (x + t • v) - φ x) / (t * ‖v‖))
        (𝓝[≠] 0) (𝓝 (inner ℝ (‖v‖⁻¹ • v) g))) ∧
    (∀ v : EuclideanSpace ℝ (Fin n₀), v ≠ 0 → -‖g‖ ≤ inner ℝ (‖v‖⁻¹ • v) g) ∧
    (g ≠ 0 → ∀ α : ℝ, 0 < α →
      -(α • g) ≠ 0 ∧ inner ℝ (‖-(α • g)‖⁻¹ • (-(α • g))) g = -‖g‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hray : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const v
      rw [one_smul] at h1
      exact h1.const_add x
    have hx0 : x + (0 : ℝ) • v = x := by simp
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (inner ℝ v g) 0 := by
      have h0 : HasDerivAt (φ ∘ fun t : ℝ ↦ x + t • v) ((innerSL ℝ g) v) 0 :=
        (hx0.symm ▸ hφ).comp_hasDerivAt 0 hray
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h0
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (x + t • v) - φ x))
        (𝓝[≠] 0) (𝓝 (inner ℝ v g)) := by
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using
        hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    have hscaled : Tendsto (fun t : ℝ ↦ ‖v‖⁻¹ * (t⁻¹ * (φ (x + t • v) - φ x)))
        (𝓝[≠] 0) (𝓝 (‖v‖⁻¹ * inner ℝ v g)) := hslope.const_mul ‖v‖⁻¹
    have hfun : (fun t : ℝ ↦ ‖v‖⁻¹ * (t⁻¹ * (φ (x + t • v) - φ x))) =
        (fun t : ℝ ↦ (φ (x + t • v) - φ x) / (t * ‖v‖)) := funext fun t ↦ by ring
    have hlim : ‖v‖⁻¹ * inner ℝ v g = inner ℝ (‖v‖⁻¹ • v) g := by
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [hfun, hlim] at hscaled
    exact hscaled
  · intro v hv
    have hcs := abs_real_inner_le_norm (‖v‖⁻¹ • v) g
    have hnorm : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    rw [hnorm, one_mul] at hcs
    exact (abs_le.mp hcs).1
  · intro hg α hα
    refine ⟨neg_ne_zero.mpr (smul_ne_zero hα.ne' hg), ?_⟩
    have hnorm : ‖-(α • g)‖ = α * ‖g‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hα.le]
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    rw [hnorm, inner_smul_left, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    field_simp [hα.ne', hg_pos.ne']

end Papers.arxiv_2011_14895
