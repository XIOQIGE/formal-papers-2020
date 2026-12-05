module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.Trajectory

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.arxiv_2012_13087.SpectralBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rule Objectives, Variational Dominance, and Step Helpers for SSDM

Foundational rule-induced objective API, variational-max dominance, Cesàro iterate averages, and
shared algebraic/spectral step estimates for Stochastic Steepest Descent with Momentum (`SSDM`)
from Morshed–Ahmad–Noor-E-Alam (`arXiv:2012.13087v1`):

1. **Rule-induced expected objective and convexity**: `SketchProblem.ruleObj`,
   `SketchProblem.measurable_ruleObj`, `SketchProblem.convexOn_sketchObj_univ`, and
   `SketchProblem.convexOn_ruleObj_const`.
2. **Variational-max dominance**: `SketchProblem.IsVariationalMaxRule` (covering state-independent
   rules via `isVariationalMaxRule_const` and subset-argmax greedy rules via
   `isVariationalMaxRule_of_subset_argmax`), plus `ssdm_cross_iterate_m4_counterexample` showing
   why the cross-iterate conditional inner-product bound fails for arbitrary measurable rules.
3. **Cesàro averages and shared SSD/SSDM step inequalities**: `ssdmCesaroAvg`,
   `globalMu1Pos_le_globalMu2_of_pos`, `SketchProblem.ssdStep_normSq_le`,
   `SketchProblem.ssdStepsize_sq_mul_normSq_gradG_le`, `SketchProblem.ssdStepsize_mul_sketchObj_ge`,
   `SketchProblem.ssdStepsize_mul_inner_diff_ge`, `idempotent_posSemidef_eigs`, and
   `SketchProblem.ssdmTrajLaw_integral_shift_snd`.

## Main declarations

- `Papers.«arxiv-2012.13087».SketchProblem.ruleObj`,
  `Papers.«arxiv-2012.13087».SketchProblem.IsVariationalMaxRule`,
  `Papers.«arxiv-2012.13087».ssdmCesaroAvg`
- `Papers.«arxiv-2012.13087».globalMu1Pos_le_globalMu2_of_pos`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdStep_normSq_le`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdStepsize_sq_mul_normSq_gradG_le`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdStepsize_mul_sketchObj_ge`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdStepsize_mul_inner_diff_ge`,
  `Papers.«arxiv-2012.13087».matNormSq_sub_le_two_add_two`,
  `Papers.«arxiv-2012.13087».two_mul_matInner_diff_le`,
  `Papers.«arxiv-2012.13087».idempotent_posSemidef_eigs`,
  `Papers.«arxiv-2012.13087».measurable_matNormSq_sub_const`,
  `Papers.«arxiv-2012.13087».SketchProblem.globalMu_eq_const_of_forall`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdmTrajLaw_integral_shift_snd`
- `Papers.«arxiv-2012.13087».ssdm_cross_iterate_m4_counterexample`

## Source correspondence

- `sample.tex`:
  - Section 5, proof of Theorem 15 (`th:momentum1`), eqs. `(31)–(33)` (lines 1245–1274):
    `SketchProblem.ssdStep_normSq_le`, `matNormSq_sub_le_two_add_two`,
    `two_mul_matInner_diff_le`, `SketchProblem.ssdStepsize_mul_inner_diff_ge`,
    `SketchProblem.IsVariationalMaxRule`, `ssdm_cross_iterate_m4_counterexample`
  - Section 5, proof of Theorem 17 (`th:cesaro`), eqs. `(38)–(41)` (lines 1322–1365):
    `SketchProblem.ssdStepsize_sq_mul_normSq_gradG_le`,
    `SketchProblem.ssdStepsize_mul_sketchObj_ge`, `ssdmCesaroAvg`

## Formalization notes

- Proof eq. `(33)` of Theorem 15 (line 1273) identifies `∑_i p_i(x_k) f_i(x_{k-1})` with
  `f(x_{k-1})`, which requires `IsVariationalMaxRule` (`ssdm_cross_iterate_m4_counterexample`).
-/

public section

namespace Papers.arxiv_2012_13087

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder

section RuleObjectiveAndHelpers

namespace SketchProblem

variable {m n p q : ℕ} (P : SketchProblem m n p q)

/-- Expected objective `f(x) = ∑ i, (rule x i).toReal * f_i(x)` induced by a Markov sketching
rule `rule : (Fin n → ℝ) → PMF (Fin q)`. -/
noncomputable def ruleObj (rule : (Fin n → ℝ) → PMF (Fin q)) (x : Fin n → ℝ) : ℝ :=
  P.expectedObj (fun i ↦ (rule x i).toReal) x
/-- Unapplied definitional unfolding of `ruleObj`. -/
theorem ruleObj_def (rule : (Fin n → ℝ) → PMF (Fin q)) :
    P.ruleObj rule = fun x ↦ P.expectedObj (fun i ↦ (rule x i).toReal) x := by rfl
/-- Pointwise evaluation of `ruleObj`. -/
@[simp, grind =]
theorem ruleObj_apply (rule : (Fin n → ℝ) → PMF (Fin q)) (x : Fin n → ℝ) :
    P.ruleObj rule x = P.expectedObj (fun i ↦ (rule x i).toReal) x := by rfl
/-- Nonnegativity of `ruleObj rule x`. -/
theorem ruleObj_nonneg (rule : (Fin n → ℝ) → PMF (Fin q)) (x : Fin n → ℝ) :
    0 ≤ P.ruleObj rule x := by
  rw [ruleObj_apply, expectedObj_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (P.sketchObj_nonneg i x)
/-- At any consistent solution `A *ᵥ xStar = b`, `ruleObj rule xStar` vanishes. -/
theorem ruleObj_eq_zero_of_sol (rule : (Fin n → ℝ) → PMF (Fin q)) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) : P.ruleObj rule xStar = 0 := by
  rw [ruleObj_apply, expectedObj_def]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [sketchObj_def, hxStar, sub_self, matNormSq_zero_vec, mul_zero, mul_zero]
/-- Borel measurability of `ruleObj rule` when `x ↦ (rule x).toMeasure` is measurable. -/
theorem measurable_ruleObj {rule : (Fin n → ℝ) → PMF (Fin q)}
    (hrule : Measurable fun x ↦ (rule x).toMeasure) : Measurable (P.ruleObj rule) := by
  have hm_prob : ∀ i : Fin q, Measurable fun x : Fin n → ℝ ↦ (rule x i).toReal := fun i ↦ by
    have heq : (fun x : Fin n → ℝ ↦ rule x i) = fun x ↦ (rule x).toMeasure {i} :=
      funext fun x ↦ (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)).symm
    exact ENNReal.measurable_toReal.comp
      (heq ▸ (Measure.measurable_coe (measurableSet_singleton i)).comp hrule)
  rw [ruleObj_def]
  change Measurable fun x : Fin n → ℝ ↦ ∑ i : Fin q, (rule x i).toReal * P.sketchObj i x
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hm_prob i).mul (P.measurable_sketchObj i)
/-- Every individual sketch objective `sketchObj i` is convex on `Set.univ`. -/
theorem convexOn_sketchObj_univ (i : Fin q) : ConvexOn ℝ Set.univ (P.sketchObj i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : Fin n → ℝ := a • x + b • y
  have hx := P.sketchObj_convex_subgrad i z x; have hy := P.sketchObj_convex_subgrad i z y
  have hlin : a * (P.sketchGrad i z ⬝ᵥ (z - x)) + b * (P.sketchGrad i z ⬝ᵥ (z - y)) = 0 := by
    have hcomb : a • (z - x) + b • (z - y) = 0 := by
      calc a • (z - x) + b • (z - y) = (a + b) • z - (a • x + b • y) := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    rw [← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_smul, ← dotProduct_add,
      hcomb, dotProduct_zero]
  have hax := mul_le_mul_of_nonneg_left (show P.sketchObj i z - P.sketchGrad i z ⬝ᵥ (z - x) ≤
    P.sketchObj i x by linarith) ha
  have hby := mul_le_mul_of_nonneg_left (show P.sketchObj i z - P.sketchGrad i z ⬝ᵥ (z - y) ≤
    P.sketchObj i y by linarith) hb
  have hsum : a * P.sketchObj i z + b * P.sketchObj i z = P.sketchObj i z := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; linarith
/-- For any state-independent rule `fun _ ↦ p`, `ruleObj (fun _ ↦ p)` is convex on `Set.univ`. -/
theorem convexOn_ruleObj_const (p : PMF (Fin q)) :
    ConvexOn ℝ Set.univ (P.ruleObj (fun _ ↦ p)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [ruleObj_apply, expectedObj_def, smul_eq_mul]
  calc ∑ i : Fin q, (p i).toReal * P.sketchObj i (a • x + b • y)
      ≤ ∑ i : Fin q, (p i).toReal * (a * P.sketchObj i x + b * P.sketchObj i y) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [smul_eq_mul] using (P.convexOn_sketchObj_univ i).2 trivial trivial ha hb hab)
          ENNReal.toReal_nonneg
    _ = a * (∑ i : Fin q, (p i).toReal * P.sketchObj i x) +
          b * (∑ i : Fin q, (p i).toReal * P.sketchObj i y) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Cross-iterate variational dominance of a Markov sketching rule: evaluating `f_i(y)` under
the distribution `rule x` selected at `x` never exceeds `ruleObj rule y`. -/
def IsVariationalMaxRule (rule : (Fin n → ℝ) → PMF (Fin q)) : Prop :=
  ∀ x y : Fin n → ℝ, P.expectedObj (fun i ↦ (rule x i).toReal) y ≤ P.ruleObj rule y
/-- Characterization of `IsVariationalMaxRule`. -/
@[simp, grind =]
theorem isVariationalMaxRule_iff (rule : (Fin n → ℝ) → PMF (Fin q)) :
    P.IsVariationalMaxRule rule ↔
      ∀ x y : Fin n → ℝ, P.expectedObj (fun i ↦ (rule x i).toReal) y ≤ P.ruleObj rule y := by
  rfl
/-- Every state-independent sketching rule `fun _ ↦ p` satisfies `IsVariationalMaxRule`. -/
theorem isVariationalMaxRule_const (p : PMF (Fin q)) : P.IsVariationalMaxRule (fun _ ↦ p) := by
  rw [isVariationalMaxRule_iff]; exact fun _ _ ↦ le_rfl
/-- Any rule realized as a nonnegative weighted average of subset-wise maximizers (including
Greedy Sketching over `τ`-subsets) satisfies `IsVariationalMaxRule`. -/
theorem isVariationalMaxRule_of_subset_argmax {α : Type*} [Fintype α]
    (rule : (Fin n → ℝ) → PMF (Fin q)) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (sel : (Fin n → ℝ) → α → Fin q)
    (hmax : ∀ x y : Fin n → ℝ, ∀ a : α, P.sketchObj (sel x a) y ≤ P.sketchObj (sel y a) y)
    (hprob : ∀ x : Fin n → ℝ, ∀ i : Fin q,
      (rule x i).toReal = ∑ a : α, if sel x a = i then w a else 0) :
    P.IsVariationalMaxRule rule := by
  rw [isVariationalMaxRule_iff]; intro x y
  have hexpand : ∀ z : Fin n → ℝ,
      P.expectedObj (fun i ↦ (rule z i).toReal) y = ∑ a : α, w a * P.sketchObj (sel z a) y := by
    intro z; rw [expectedObj_def]
    calc ∑ i : Fin q, (rule z i).toReal * P.sketchObj i y
        = ∑ i : Fin q, ∑ a : α, (if sel z a = i then w a else 0) * P.sketchObj i y :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hprob z i, Finset.sum_mul]
      _ = ∑ a : α, ∑ i : Fin q, if sel z a = i then w a * P.sketchObj i y else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            split_ifs <;> ring
      _ = ∑ a : α, w a * P.sketchObj (sel z a) y := Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [ruleObj_apply, hexpand x, hexpand y]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hmax x y a) (hw a)

end SketchProblem

/-- Cesàro average `(1 / k) ∑_{m=0}^{k-1} (z m).1 = (1 / k) ∑_{l=1}^k x_l` of the primary
iterates along an SSDM pair trajectory `z : ℕ → (Fin n → ℝ) × (Fin n → ℝ)`. -/
noncomputable def ssdmCesaroAvg {n : ℕ} (z : ℕ → (Fin n → ℝ) × (Fin n → ℝ)) (k : ℕ) :
    Fin n → ℝ :=
  (k : ℝ)⁻¹ • ∑ m ∈ Finset.range k, (z m).1
/-- Unapplied definitional unfolding of `ssdmCesaroAvg`. -/
theorem ssdmCesaroAvg_def {n : ℕ} (z : ℕ → (Fin n → ℝ) × (Fin n → ℝ)) :
    ssdmCesaroAvg z = fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ m ∈ Finset.range k, (z m).1 := by rfl
/-- Pointwise evaluation of `ssdmCesaroAvg`. -/
@[simp, grind =]
theorem ssdmCesaroAvg_apply {n : ℕ} (z : ℕ → (Fin n → ℝ) × (Fin n → ℝ)) (k : ℕ) :
    ssdmCesaroAvg z k = (k : ℝ)⁻¹ • ∑ m ∈ Finset.range k, (z m).1 := by rfl
/-- At horizon `k = 1`, `ssdmCesaroAvg z 1` equals the initial primary iterate `(z 0).1`. -/
theorem ssdmCesaroAvg_one {n : ℕ} (z : ℕ → (Fin n → ℝ) × (Fin n → ℝ)) :
    ssdmCesaroAvg z 1 = (z 0).1 := by simp [ssdmCesaroAvg_apply]

/-! ### Algebraic, Spectral, and Trajectory Helpers -/

/-- When `0 < globalMu1Pos`, the dictionary-wide minimum positive eigenvalue satisfies
`globalMu1Pos ≤ globalMu2` and `0 < globalMu2`. -/
theorem globalMu1Pos_le_globalMu2_of_pos {m n p q : ℕ} (P : SketchProblem m n p q)
    (hμ1 : 0 < P.globalMu1Pos) : P.globalMu1Pos ≤ P.globalMu2 ∧ 0 < P.globalMu2 := by
  have hq : 0 < q := by
    by_contra hnot; rw [SketchProblem.globalMu1Pos_def, dite_eq_right hnot] at hμ1
    exact lt_irrefl 0 hμ1
  let i0 : Fin q := ⟨0, hq⟩
  have hle : P.globalMu1Pos ≤ P.globalMu2 :=
    (P.globalMu1Pos_le_mu1PosOf i0).trans
      ((minPosEigenvalue_le_maxEigenvalueReal (P.posSemidef_sketchT i0)).trans
        (P.mu2Of_le_globalMu2 i0))
  exact ⟨hle, hμ1.trans_le hle⟩

private theorem sketchGradG_eq_invHalf_T {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.sketchGradG i x = matrixInvHalf P.G *ᵥ (P.sketchT i *ᵥ P.errTransform x xStar) := by
  rw [P.sketchGradG_eq_Ginv_Z_mulVec i hxStar x, ← P.matrixHalf_mul_sketchT_mul_matrixHalf i,
    SketchProblem.errTransform_def, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hinv_half : P.G⁻¹ * (matrixHalf P.G * P.sketchT i * matrixHalf P.G) =
      matrixInvHalf P.G * P.sketchT i * matrixHalf P.G := by
    calc P.G⁻¹ * (matrixHalf P.G * P.sketchT i * matrixHalf P.G)
        = matrixInvHalf P.G * (matrixInvHalf P.G * matrixHalf P.G) *
            P.sketchT i * matrixHalf P.G := by
          rw [← matrixInvHalf_mul_self P.G_posDef]; simp only [Matrix.mul_assoc]
      _ = matrixInvHalf P.G * P.sketchT i * matrixHalf P.G := by
          rw [matrixInvHalf_mul_matrixHalf P.G_posDef, Matrix.mul_one]
  rw [hinv_half, ← mulVec_mulVec]

private theorem matNormSq_G_sketchGradG_eq {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    matNormSq P.G (P.sketchGradG i x) =
      P.errTransform x xStar ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ P.errTransform x xStar) := by
  rw [sketchGradG_eq_invHalf_T P i hxStar x, matNormSq_def,
    matInner_congr_mul (isSymm_matrixInvHalf P.G_posDef)]
  have hmid : matrixInvHalf P.G * P.G * matrixInvHalf P.G = 1 := by
    calc matrixInvHalf P.G * P.G * matrixInvHalf P.G
        = (matrixInvHalf P.G * matrixHalf P.G) * (matrixHalf P.G * matrixInvHalf P.G) := by
          nth_rw 2 [← matrixHalf_mul_self P.G_posDef.posSemidef]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [matrixInvHalf_mul_matrixHalf P.G_posDef, matrixHalf_mul_matrixInvHalf P.G_posDef,
            Matrix.one_mul]
  rw [hmid, matInner_congr_mul (P.isSymm_sketchT i), Matrix.mul_one, sq]

private theorem matNormSq_Z_sketchGradG_eq {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    matNormSq (P.sketchZ i) (P.sketchGradG i x) =
      P.errTransform x xStar ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ P.errTransform x xStar) := by
  rw [sketchGradG_eq_invHalf_T P i hxStar x, matNormSq_def,
    matInner_congr_mul (isSymm_matrixInvHalf P.G_posDef)]
  have hT3 : P.sketchT i * P.sketchT i * P.sketchT i = P.sketchT i ^ 3 := by
    rw [pow_succ, pow_succ, pow_one]
  rw [← SketchProblem.sketchT_def P i, matInner_congr_mul (P.isSymm_sketchT i), hT3]

private theorem matInner_sketchGradG_eq_dot {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    (x v : Fin n → ℝ) : matInner P.G (P.sketchGradG i x) v = P.sketchGrad i x ⬝ᵥ v := by
  have hGdet : IsUnit P.G.det := (Matrix.isUnit_iff_isUnit_det _).mp P.G_posDef.isUnit
  rw [matInner_def, symm_dotProduct_mulVec_comm P.G_posDef.isHermitian.isSymm,
    SketchProblem.sketchGradG_def, mulVec_mulVec, Matrix.mul_nonsing_inv P.G hGdet, one_mulVec,
    dotProduct_comm]

namespace SketchProblem

/-- Inner product identity `⟪x - x*, ∇^G f_i(x)⟫_G = 2 f_i(x)` at any solution `A *ᵥ x* = b`. -/
theorem matInner_sub_sol_sketchGradG {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    matInner P.G (x - xStar) (P.sketchGradG i x) = 2 * P.sketchObj i x := by
  have hsym := P.G_posDef.isHermitian.isSymm
  rw [matInner_def, symm_dotProduct_mulVec_comm hsym, ← matInner_def, matInner_sketchGradG_eq_dot,
    P.sketchGrad_eq_Z_mulVec i hxStar x, P.sketchObj_eq_normSq_Z i hxStar x, matNormSq_def,
    dotProduct_comm]; ring

/-- Quadratic gradient-norm bound `α_i(x)^2 ‖∇^G f_i(x)‖_G^2 ≤ 2 α_i(x) f_i(x)` derived from
the Cauchy–Schwarz moment inequality `(rᵀ T_i^2 r)^2 ≤ (rᵀ T_i r) (rᵀ T_i^3 r)`. -/
theorem ssdStepsize_sq_mul_normSq_gradG_le {m n p q : ℕ} (P : SketchProblem m n p q)
    (i : Fin q) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    (P.ssdStepsize i x) ^ 2 * matNormSq P.G (P.sketchGradG i x) ≤
      2 * P.ssdStepsize i x * P.sketchObj i x := by
  by_cases hx0 : P.sketchObj i x = 0
  · simp [hx0, (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i x).mp hx0]
  · set r := P.errTransform x xStar; set Ti := P.sketchT i
    have hden_ne : matNormSq (P.sketchZ i) (P.sketchGradG i x) ≠ 0 :=
      mt (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff_sketchObj_eq_zero i x).mp hx0
    have hden_pos : 0 < r ⬝ᵥ ((Ti ^ 3) *ᵥ r) := by
      rw [← matNormSq_Z_sketchGradG_eq P i hxStar x]
      exact lt_of_le_of_ne (matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchZ i) _) hden_ne.symm
    have hM2_nn : 0 ≤ r ⬝ᵥ ((Ti ^ 2) *ᵥ r) := by
      rw [← matNormSq_G_sketchGradG_eq P i hxStar x]
      exact matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef _
    have hα : P.ssdStepsize i x = (r ⬝ᵥ ((Ti ^ 2) *ᵥ r)) / (r ⬝ᵥ ((Ti ^ 3) *ᵥ r)) := by
      have h := P.ssdStepsize_eq_ratio_T i hxStar x; dsimp only at h
      rw [h, ite_eq_right hden_pos.ne']
    have h2obj : 2 * P.sketchObj i x = r ⬝ᵥ (Ti *ᵥ r) := by
      rw [P.sketchObj_eq_normSq_T i hxStar x, matNormSq_def]; ring
    have hcomm : 2 * P.ssdStepsize i x * P.sketchObj i x =
        P.ssdStepsize i x * (2 * P.sketchObj i x) := by ring
    rw [hcomm, hα, matNormSq_G_sketchGradG_eq P i hxStar x, h2obj]
    set M1 := r ⬝ᵥ (Ti *ᵥ r); set M2 := r ⬝ᵥ ((Ti ^ 2) *ᵥ r); set M3 := r ⬝ᵥ ((Ti ^ 3) *ᵥ r)
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (pow_pos hden_pos 2) hden_pos]
    have hcs := mul_le_mul_of_nonneg_right (moment_ratio_psd P i r).1 hM2_nn
    nlinarith

/-- Lower bound `f_i(x) / μ_2 ≤ α_i(x) f_i(x)` for the exact steepest-descent stepsize. -/
theorem ssdStepsize_mul_sketchObj_ge {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.sketchObj i x / P.globalMu2 ≤ P.ssdStepsize i x * P.sketchObj i x := by
  by_cases hx0 : P.sketchObj i x = 0
  · simp [hx0]
  · have hden_ne : matNormSq (P.sketchZ i) (P.sketchGradG i x) ≠ 0 :=
      mt (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff_sketchObj_eq_zero i x).mp hx0
    have hden_pos : 0 < P.errTransform x xStar ⬝ᵥ
        ((P.sketchT i ^ 3) *ᵥ P.errTransform x xStar) := by
      rw [← matNormSq_Z_sketchGradG_eq P i hxStar x]
      exact lt_of_le_of_ne (matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchZ i) _) hden_ne.symm
    have hbds := ssdStepsize_bounds P i hxStar x hden_pos
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbds.2.2.1.trans hbds.1) (P.sketchObj_nonneg i x)

/-- Single-step `G`-norm contraction estimate for `ssdStep ω i x` around `A *ᵥ x* = b` when
`0 < ω < 2`: `‖ssdStep ω i x - x*‖_G^2 ≤ ‖x - x*‖_G^2 - (2 ω (2 - ω) / μ_2) f_i(x)`. -/
theorem ssdStep_normSq_le {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (x : Fin n → ℝ) :
    matNormSq P.G (P.ssdStep ω i x - xStar) ≤
      matNormSq P.G (x - xStar) - (2 * ω * (2 - ω) / P.globalMu2) * P.sketchObj i x := by
  have hdiff : P.ssdStep ω i x - xStar =
      (x - xStar) - (ω * P.ssdStepsize i x) • P.sketchGradG i x := by
    rw [SketchProblem.ssdStep_def]; abel
  rw [hdiff, matNormSq_sub P.G_posDef.isHermitian.isSymm, matNormSq_smul]
  have hinner : matInner P.G (x - xStar) ((ω * P.ssdStepsize i x) • P.sketchGradG i x) =
      ω * P.ssdStepsize i x * (2 * P.sketchObj i x) := by
    rw [matInner_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← matInner_def,
      P.matInner_sub_sol_sketchGradG i hxStar x]
  have hquad := mul_le_mul_of_nonneg_left (P.ssdStepsize_sq_mul_normSq_gradG_le i hxStar x)
    (sq_nonneg ω)
  have hlo := mul_le_mul_of_nonneg_left (P.ssdStepsize_mul_sketchObj_ge i hxStar x)
    (show 0 ≤ 2 * ω * (2 - ω) by nlinarith)
  have hrw : 2 * ω * (2 - ω) * (P.sketchObj i x / P.globalMu2) =
      (2 * ω * (2 - ω) / P.globalMu2) * P.sketchObj i x := by ring
  rw [hinner]; nlinarith

end SketchProblem

/-- Parallelogram bound `‖xCurr - xPrev‖_G^2 ≤ 2 ‖xCurr - x*‖_G^2 + 2 ‖xPrev - x*‖_G^2`. -/
theorem matNormSq_sub_le_two_add_two {m n p q : ℕ} (P : SketchProblem m n p q)
    (xCurr xPrev xStar : Fin n → ℝ) :
    matNormSq P.G (xCurr - xPrev) ≤
      2 * matNormSq P.G (xCurr - xStar) + 2 * matNormSq P.G (xPrev - xStar) := by
  have hsym := P.G_posDef.isHermitian.isSymm
  have hdiff : xCurr - xPrev = (xCurr - xStar) - (xPrev - xStar) := by abel
  have h1 := matNormSq_sub hsym (xCurr - xStar) (xPrev - xStar)
  have h2 := matNormSq_add hsym (xCurr - xStar) (xPrev - xStar)
  have hnn := matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef
    ((xCurr - xStar) + (xPrev - xStar))
  rw [hdiff]; linarith

/-- Cross-term bound `2 ⟪xCurr - x*, xCurr - xPrev⟫_G ≤ 3 ‖xCurr - x*‖_G^2 + ‖xPrev - x*‖_G^2`. -/
theorem two_mul_matInner_diff_le {m n p q : ℕ} (P : SketchProblem m n p q)
    (xCurr xPrev xStar : Fin n → ℝ) :
    2 * matInner P.G (xCurr - xStar) (xCurr - xPrev) ≤
      3 * matNormSq P.G (xCurr - xStar) + matNormSq P.G (xPrev - xStar) := by
  have hsub : (xCurr - xStar) - (xCurr - xPrev) = xPrev - xStar := by abel
  have hpara := matNormSq_sub P.G_posDef.isHermitian.isSymm (xCurr - xStar) (xCurr - xPrev)
  rw [hsub] at hpara
  linarith [matNormSq_sub_le_two_add_two P xCurr xPrev xStar]

namespace SketchProblem

/-- Subgradient and stepsize sandwich inequality:
`f_i(xCurr) / μ_2 - f_i(xPrev) / μ_1^+ ≤ α_i(xCurr) ⟪∇^G f_i(xCurr), xCurr - xPrev⟫_G`. -/
theorem ssdStepsize_mul_inner_diff_ge {m n p q : ℕ} (P : SketchProblem m n p q)
    (hμ1 : 0 < P.globalMu1Pos) (i : Fin q) (xCurr xPrev : Fin n → ℝ) :
    P.sketchObj i xCurr / P.globalMu2 - P.sketchObj i xPrev / P.globalMu1Pos ≤
      P.ssdStepsize i xCurr * matInner P.G (P.sketchGradG i xCurr) (xCurr - xPrev) := by
  by_cases hx0 : P.sketchObj i xCurr = 0
  · have hg0 := (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i xCurr).mp hx0
    have hnn : 0 ≤ P.sketchObj i xPrev / P.globalMu1Pos :=
      div_nonneg (P.sketchObj_nonneg i xPrev) hμ1.le
    simp only [hx0, zero_div, hg0, matInner_def, zero_dotProduct, mul_zero]; linarith
  · obtain ⟨xStar, hxStar⟩ := P.consistent
    have hden_ne : matNormSq (P.sketchZ i) (P.sketchGradG i xCurr) ≠ 0 :=
      mt (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff_sketchObj_eq_zero i xCurr).mp hx0
    have hden_pos : 0 < P.errTransform xCurr xStar ⬝ᵥ
        ((P.sketchT i ^ 3) *ᵥ P.errTransform xCurr xStar) := by
      rw [← matNormSq_Z_sketchGradG_eq P i hxStar xCurr]
      exact lt_of_le_of_ne (matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchZ i) _) hden_ne.symm
    have hbds := ssdStepsize_bounds P i hxStar xCurr hden_pos
    have hα_lo : (P.globalMu2)⁻¹ ≤ P.ssdStepsize i xCurr := hbds.2.2.1.trans hbds.1
    have hα_hi : P.ssdStepsize i xCurr ≤ (P.globalMu1Pos)⁻¹ := hbds.2.1.trans (hbds.2.2.2 hμ1)
    have hμ2 := (globalMu1Pos_le_globalMu2_of_pos P hμ1).2
    have hα_nn : 0 ≤ P.ssdStepsize i xCurr := (inv_nonneg.mpr hμ2.le).trans hα_lo
    rw [matInner_sketchGradG_eq_dot]
    have hstep1 := mul_le_mul_of_nonneg_left (P.sketchObj_convex_subgrad i xCurr xPrev) hα_nn
    have hlo : P.sketchObj i xCurr / P.globalMu2 ≤ P.ssdStepsize i xCurr * P.sketchObj i xCurr := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hα_lo (P.sketchObj_nonneg i xCurr)
    have hhi : P.ssdStepsize i xCurr * P.sketchObj i xPrev ≤ P.sketchObj i xPrev / P.globalMu1Pos :=
      by rw [div_eq_mul_inv, mul_comm (P.sketchObj i xPrev)]
         exact mul_le_mul_of_nonneg_right hα_hi (P.sketchObj_nonneg i xPrev)
    linarith

end SketchProblem

/-- Any nonzero positive-semidefinite idempotent matrix `D * D = D` has `minPosEigenvalue D = 1`
and `maxEigenvalueReal D = 1`. -/
theorem idempotent_posSemidef_eigs {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hpsd : D.PosSemidef) (hsq : D * D = D) (hne : D ≠ 0) :
    minPosEigenvalue D = 1 ∧ maxEigenvalueReal D = 1 := by
  classical
  have hH := hpsd.isHermitian
  have hne_fin : Nonempty (Fin n) := by
    by_contra hE; rw [not_nonempty_iff] at hE
    exact hne (Matrix.ext fun i _ ↦ (hE.false i).elim)
  have heig01 : ∀ k : Fin n, hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := fun k ↦ by
    let v := (hH.eigenvectorBasis k).ofLp
    have hvv : v ⬝ᵥ v = 1 := by
      have hsq1 : ‖hH.eigenvectorBasis k‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq1; simpa [dotProduct, sq, v] using hsq1
    have hDv : D *ᵥ v = hH.eigenvalues k • v := hH.mulVec_eigenvectorBasis k
    have hDDv : (D * D) *ᵥ v = (hH.eigenvalues k ^ 2) • v := by
      rw [← mulVec_mulVec, hDv, Matrix.mulVec_smul, hDv, smul_smul, sq]
    rw [hsq, hDv] at hDDv
    have hdot := congrArg (· ⬝ᵥ v) hDDv
    simp only [smul_dotProduct, smul_eq_mul, hvv, mul_one] at hdot
    rcases mul_eq_zero.mp (show hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 by linarith) with
      h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hmin1 : minPosEigenvalue D = 1 := by
    rcases (isLeast_minPosEigenvalue hpsd hne).1 with ⟨⟨k, hk⟩, hpos⟩
    rcases heig01 k with hk0 | hk1 <;> linarith
  have hmax1 : maxEigenvalueReal D = 1 := by
    have hge1 : 1 ≤ maxEigenvalueReal D := hmin1 ▸ minPosEigenvalue_le_maxEigenvalueReal hpsd
    have hle1 : maxEigenvalueReal D ≤ 1 := by
      rw [maxEigenvalueReal_def, dite_eq_left hH, dite_eq_left hne_fin]
      dsimp only
      let _ : Nonempty (Fin n) := hne_fin
      rcases (@Matrix.IsHermitian.isGreatest_range_eigenvalues_maxEigenvalue _ _ _ _
        (fun a b ↦ Classical.propDecidable (a = b)) hne_fin _ hH).1 with ⟨k, hk⟩
      have hle : hH.eigenvalues k ≤ 1 := by rcases heig01 k with hk0 | hk1 <;> linarith
      exact le_trans hk.symm.le hle
    linarith
  exact ⟨hmin1, hmax1⟩

/-- Borel measurability of the centered quadratic norm `x ↦ matNormSq G (x - xStar)`. -/
theorem measurable_matNormSq_sub_const {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (xStar : Fin n → ℝ) : Measurable fun x : Fin n → ℝ ↦ matNormSq G (x - xStar) := by
  have hm : Continuous fun x : Fin n → ℝ ↦ G *ᵥ (x - xStar) := by
    change Continuous fun x : Fin n → ℝ ↦ fun i : Fin n ↦ ∑ j : Fin n, G i j * (x j - xStar j)
    fun_prop
  have hc : Continuous fun x : Fin n → ℝ ↦ matNormSq G (x - xStar) := by
    change Continuous fun x : Fin n → ℝ ↦ ∑ i : Fin n, (x i - xStar i) * (G *ᵥ (x - xStar)) i
    fun_prop
  exact hc.measurable

namespace SketchProblem

/-- If every sketch operator has constant spectral bounds `mu1PosOf i = c` and `mu2Of i = c`,
then `globalMu1Pos = c` and `globalMu2 = c`. -/
theorem globalMu_eq_const_of_forall {m n p q : ℕ} [NeZero q] (P : SketchProblem m n p q)
    {c : ℝ} (h1 : ∀ i : Fin q, P.mu1PosOf i = c) (h2 : ∀ i : Fin q, P.mu2Of i = c) :
    P.globalMu1Pos = c ∧ P.globalMu2 = c := by
  have hq : 0 < q := NeZero.pos q
  let i0 : Fin q := ⟨0, hq⟩
  refine ⟨?_, ?_⟩
  · rw [SketchProblem.globalMu1Pos_def, dite_eq_left hq]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i0)).trans (h1 i0).le)
      (Finset.le_inf' _ _ fun i _ ↦ (h1 i).ge)
  · rw [SketchProblem.globalMu2_def, dite_eq_left hq]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (h2 i).le)
      ((h2 i0).ge.trans (Finset.le_sup' _ (Finset.mem_univ i0)))

/-- Shift identity for the lagging coordinate under `ssdmTrajLaw`:
`E[g((z (k + 1)).2)] = E[g((z k).1)]` for every measurable observable `g`. -/
theorem ssdmTrajLaw_integral_shift_snd {m n p q : ℕ} (P : SketchProblem m n p q)
    (ω γ : ℝ) (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) (k : ℕ) :
    ∫ z, g (z (k + 1)).2 ∂(P.ssdmTrajLaw ω γ x₀ rule hrule) =
      ∫ z, g (z k).1 ∂(P.ssdmTrajLaw ω γ x₀ rule hrule) := by
  change ∫ z, (g ∘ Prod.snd) (z (k + 1)) ∂(P.ssdmTrajLaw ω γ x₀ rule hrule) = _
  rw [P.integral_eval_succ_ssdmTrajLaw ω γ x₀ rule hrule k (hg.comp measurable_snd)]
  congr 1; ext z; dsimp only [Function.comp]
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

end SketchProblem

/-- **Counterexample to the cross-iterate expectation bound without `IsVariationalMaxRule`**:
On `2 × 2` coordinate sketching (`A = G = B = I_2`, `S_0 = e_1`, `S_1 = e_2`, so
`μ_1^+ = μ_2 = 1`), there exists a measurable state-dependent rule `rule` satisfying
`(1 / 10) ‖x - x*‖_G^2 ≤ 2 f(x) ≤ (9 / 10) ‖x - x*‖_G^2` everywhere, yet at `xCurr = ![1, 0]` and
`xPrev = ![10, 0]` the conditional inner-product expectation is strictly smaller than
`2 f(xCurr) / μ_2 - 2 f(xPrev) / μ_1^+`. -/
theorem ssdm_cross_iterate_m4_counterexample :
    ∃ (P : SketchProblem 2 2 1 2) (rule : (Fin 2 → ℝ) → PMF (Fin 2)) (xCurr xPrev : Fin 2 → ℝ),
      P.G = P.B ∧ P.globalMu1Pos = 1 ∧ P.globalMu2 = 1 ∧
      Measurable (fun x ↦ (rule x).toMeasure) ∧
      (∀ x : Fin 2 → ℝ, (1 / 10 : ℝ) * matNormSq P.G (x - P.optSol) ≤ 2 * P.ruleObj rule x ∧
        2 * P.ruleObj rule x ≤ (9 / 10 : ℝ) * matNormSq P.G (x - P.optSol)) ∧
      2 * ∑ i : Fin 2, (rule xCurr i).toReal *
          (P.ssdStepsize i xCurr * matInner P.G (P.sketchGradG i xCurr) (xCurr - xPrev)) <
        2 * P.ruleObj rule xCurr / P.globalMu2 - 2 * P.ruleObj rule xPrev / P.globalMu1Pos := by
  classical
  let S : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun i ↦
    Matrix.of fun r _ ↦ if r = i then 1 else 0
  have hrows : ∀ r : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ).row r ≠ 0 := fun r h ↦ by
    have := congrFun h r; simp [Matrix.row_apply] at this
  let P : SketchProblem 2 2 1 2 :=
    { A := 1, b := 0, t := 0, G := 1, B := 1, S := S,
      G_posDef := Matrix.PosDef.one, B_posDef := Matrix.PosDef.one,
      consistent := ⟨0, by simp⟩, no_zero_rows := hrows }
  have hinv1 : matrixInvHalf (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [matrixInvHalf_def, CFC.sqrt_one, inv_one]
  have hH_eq : ∀ i : Fin 2, P.sketchProjH i =
      diagonal (fun j : Fin 2 ↦ if j = i then (1 : ℝ) else 0) := fun i ↦ by
    have hM : (P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i = 1 := by
      simp only [P, S]; ext a b'; fin_cases a; fin_cases b'; fin_cases i <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [SketchProblem.sketchProjH_def, hM, symmPinv_def,
      covariancePseudoInverse_of_posDef Matrix.PosDef.one]
    simp only [P, S]; ext a b'; fin_cases a <;> fin_cases b' <;> fin_cases i <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_one]
  have hT_eq : ∀ i : Fin 2, P.sketchT i =
      diagonal (fun j : Fin 2 ↦ if j = i then (1 : ℝ) else 0) := fun i ↦ by
    rw [SketchProblem.sketchT_def, SketchProblem.sketchZ_def, hH_eq i]; simp [P, hinv1]
  have heig : ∀ i : Fin 2, P.mu1PosOf i = 1 ∧ P.mu2Of i = 1 := fun i ↦
    idempotent_posSemidef_eigs (P.posSemidef_sketchT i) (P.sketchT_sq_of_G_eq_B rfl i)
      (by rw [hT_eq i]; intro h0; have := congrFun (congrFun h0 i) i; simp at this)
  have ⟨hμ1, hμ2⟩ := P.globalMu_eq_const_of_forall (fun i ↦ (heig i).1) (fun i ↦ (heig i).2)
  have h91 : (9 / 10 : ℝ≥0∞) + 1 / 10 = 1 := by
    rw [← ENNReal.add_div, show (9 + 1 : ℝ≥0∞) = 10 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  let pHi : PMF (Fin 2) := PMF.ofFintype (fun i ↦ if i = 0 then (9 / 10 : ℝ≥0∞) else 1 / 10)
    (by rw [Fin.sum_univ_two]; simpa using h91)
  let pLo : PMF (Fin 2) := PMF.ofFintype (fun i ↦ if i = 0 then (1 / 10 : ℝ≥0∞) else 9 / 10)
    (by rw [Fin.sum_univ_two]; simpa [add_comm] using h91)
  let rule : (Fin 2 → ℝ) → PMF (Fin 2) := fun x ↦ if x 0 ≤ 5 then pHi else pLo
  have hmeas : Measurable (fun x : Fin 2 → ℝ ↦ (rule x).toMeasure) := by
    have heq : (fun x : Fin 2 → ℝ ↦ (rule x).toMeasure) =
        fun x ↦ if x 0 ≤ 5 then pHi.toMeasure else pLo.toMeasure := by
      ext x s; dsimp [rule]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (isClosed_le (continuous_apply 0) continuous_const).measurableSet
      measurable_const measurable_const
  have hopt : P.optSol = 0 := (P.eq_optSol_iff.mpr ⟨by simp [P], by simp [P]⟩).symm
  have hf_val : ∀ (i : Fin 2) (x : Fin 2 → ℝ), P.sketchObj i x = (1 / 2 : ℝ) * (x i) ^ 2 := by
    intro i x; rw [SketchProblem.sketchObj_def, hH_eq i]
    fin_cases i <;> simp [P, matNormSq_def, dotProduct, mulVec, Fin.sum_univ_two, sq]
  have hpHi0 : (pHi 0).toReal = 9 / 10 := by simp [pHi, ENNReal.toReal_div]
  have hpHi1 : (pHi 1).toReal = 1 / 10 := by simp [pHi]
  have hpLo0 : (pLo 0).toReal = 1 / 10 := by simp [pLo]
  have hpLo1 : (pLo 1).toReal = 9 / 10 := by simp [pLo, ENNReal.toReal_div]
  refine ⟨P, rule, ![1, 0], ![10, 0], rfl, hμ1, hμ2, hmeas, ?_, ?_⟩
  · intro x
    rw [hopt, sub_zero, SketchProblem.ruleObj_apply, SketchProblem.expectedObj_def,
      Fin.sum_univ_two, hf_val 0 x, hf_val 1 x,
      show matNormSq P.G x = (x 0) ^ 2 + (x 1) ^ 2 by
        simp [P, matNormSq_def, dotProduct, Fin.sum_univ_two, sq]]
    dsimp only [rule]; split_ifs
    · rw [hpHi0, hpHi1]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · rw [hpLo0, hpLo1]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · have hg0 : P.sketchGradG 0 ![1, 0] = ![1, 0] := by
      rw [SketchProblem.sketchGradG_def, SketchProblem.sketchGrad_def, hH_eq 0]
      ext j; fin_cases j <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
    have hg1 : P.sketchGradG 1 ![1, 0] = 0 := by
      rw [SketchProblem.sketchGradG_def, SketchProblem.sketchGrad_def, hH_eq 1]
      ext j; fin_cases j <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
    rw [Fin.sum_univ_two, ssdStepsize_eq_one_of_G_eq_B P rfl 0,
      ssdStepsize_eq_one_of_G_eq_B P rfl 1, hg0, hg1, hμ1, hμ2,
      SketchProblem.ruleObj_apply, SketchProblem.ruleObj_apply,
      SketchProblem.expectedObj_def, SketchProblem.expectedObj_def,
      Fin.sum_univ_two, Fin.sum_univ_two,
      hf_val 0 ![1, 0], hf_val 1 ![1, 0], hf_val 0 ![10, 0], hf_val 1 ![10, 0],
      show rule ![1, 0] = pHi by dsimp [rule]; norm_num,
      show rule ![10, 0] = pLo by dsimp [rule]; norm_num, hpHi0, hpHi1, hpLo0, hpLo1]
    simp [P, matInner_one, dotProduct, Fin.sum_univ_two]; norm_num

end RuleObjectiveAndHelpers

end Papers.arxiv_2012_13087
