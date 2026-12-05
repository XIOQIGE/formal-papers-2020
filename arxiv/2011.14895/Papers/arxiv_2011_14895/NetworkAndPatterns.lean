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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Deep ReLU Networks, Subjective Patterns, and Compatibility

This module formalizes the foundational objects and basic stability theorems for real-valued
feed-forward ReLU neural networks from Peter Hinz and Sara van de Geer, *Deep ReLU Programming*
(`arXiv:2011.14895`), proved under standard Lean axioms.

## Main declarations

- `ReLUNetwork`: a real-valued feed-forward ReLU neural network with `L` hidden layers of widths
  `n 0, …, n (Fin.last L)` and scalar output layer (`outWeight`, `outBias`).
- `reluMLPSpec`, `ReLUNetwork.mlpEquiv`, `ReLUNetwork.eval_eq_mlpSpec_realize`: canonical bridge
  between `ReLUNetwork` and `TauCeti.Neuromanifold.MLPSpec`.
- `NeuronIdx`, `HyperplanePattern`, `ActivationPattern`, `actVal`, `actDiag`: neuron indexing,
  hyperplane sign patterns in `{-1, 0, 1}`, Boolean activation patterns in `{0, 1}`, and diagonal
  activation matrices.
- `ReLUNetwork.layerOut`, `ReLUNetwork.eval`, `ReLUNetwork.reluArgs`,
  `ReLUNetwork.hyperplanePattern`, `ReLUNetwork.activationPattern`,
  `ReLUNetwork.attainedActivationPatterns`, `reluFunctionClass`: objective evaluation and patterns.
- `ReLUNetwork.subjLayerOut`, `ReLUNetwork.subjEval`, `ReLUNetwork.subjReluArgs`,
  `ReLUNetwork.subjHyperplanePattern`, `ReLUNetwork.subjLayerMatrix`, `ReLUNetwork.subjLayerBias`,
  `ReLUNetwork.normalVec`, `ReLUNetwork.normalBias`, `ReLUNetwork.orientedNormalVec`,
  `ReLUNetwork.gradient`, `ReLUNetwork.subjBias`: subjective fixed-activation networks, affine
  representations, normal vectors, oriented normal vectors, gradients, layer-locality congruences,
  and continuity results.
- `IsCompatible`, `ReLUNetwork.compatiblePatterns`, `ReLUNetwork.subjCompatiblePatterns`,
  `ReLUNetwork.affineRegion`: compatibility between hyperplane and activation patterns, stability of
  ReLU arguments, objective values, and constant-hyperplane-pattern sets, convexity and closedness
  of affine regions, and the piecewise-affine convex partition of `ℝ^{n₀}`.
- `exampleActivationNet`, `exampleForbiddenPattern`, `exampleActivationNet_reluArgs`,
  `exampleActivationNet_attainedActivationPatterns`, `exampleActivationNet_card_attained`: the
  two-hidden-layer example partitioning `ℝ²` into `7` attained activation regions.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §1.1 (`eq:f`, `eq:F`, `eq:partition`): `ReLUNetwork`, `ReLUNetwork.eval`, `reluFunctionClass`,
  `ReLUNetwork.piecewise_affine_partition`, `ReLUNetwork.eval_eq_sum_indicator`.
- §2 (`eq:I`, `eq:args`), §2.1 (`eq:hyperplanePattern`, `eq:activationPattern`,
  `ex:activationPattern`): `NeuronIdx`, `ReLUNetwork.reluArgs`, `HyperplanePattern`,
  `ReLUNetwork.hyperplanePattern`, `ActivationPattern`, `ReLUNetwork.activationPattern`,
  `ReLUNetwork.actVal_activationPattern_eq_max`, `ReLUNetwork.attainedActivationPatterns`,
  `exampleActivationNet`, `exampleActivationNet_card_attained`.
- §2.2 (`eq:tildef`, `eq:subjectiveArgs`, `eq:subjectiveHPattern`): `ReLUNetwork.subjEval`,
  `ReLUNetwork.subjReluArgs`, `ReLUNetwork.subjHyperplanePattern`.
- §2.3 & §A.1 (`eq:compatible`, `eq:compatibleSignatures`, `def:representingSignaturesFixed`,
  `thm:argumentRepresentation`, `cor:representation`, `cor:sameHyperplanePatternSet`,
  `lem:compatibleReluArgumetns`): `IsCompatible`, `ReLUNetwork.compatiblePatterns`,
  `ReLUNetwork.subjCompatiblePatterns`, `ReLUNetwork.compatiblePatterns_eq_subjCompatiblePatterns`,
  `ReLUNetwork.reluArgs_eq_subjReluArgs_of_mem`, `ReLUNetwork.subjEval_eq_eval_of_mem`,
  `ReLUNetwork.hyperplanePattern_eq_set_eq_subj`,
  `ReLUNetwork.mem_compatiblePatterns_iff_subjReluArgs`.
- §2.5 (`eq:explFormulation`, `eq:v`, `eq:orientedNormal`) and §2.8 (`eq:gradient`):
  `ReLUNetwork.normalVec`, `ReLUNetwork.normalBias`, `ReLUNetwork.subjReluArgs_eq_inner_add`,
  `ReLUNetwork.orientedNormalVec`, `ReLUNetwork.gradient`, `ReLUNetwork.subjEval_eq_inner_add`.
- §4.4.1 (`R_s`): `ReLUNetwork.affineRegion`, `ReLUNetwork.convex_affineRegion`,
  `ReLUNetwork.isClosed_affineRegion`.
-/

public section

open Matrix TauCeti.Neuromanifold

namespace Papers.arxiv_2011_14895

/-! ### Core Network Structure & `MLPSpec` Bridge -/

/-- A real-valued feed-forward ReLU neural network with `L` hidden layers of widths
`n 0, …, n (Fin.last L)` and a scalar affine output layer. -/
@[ext]
structure ReLUNetwork {L : ℕ} (n : Fin (L + 1) → ℕ) where
  /-- Weight matrix `W_l` mapping layer `l - 1` to hidden layer `l`. -/
  weight : (l : Fin L) → Matrix (Fin (n l.succ)) (Fin (n l.castSucc)) ℝ
  /-- Bias vector `b_l` for hidden layer `l`. -/
  bias : (l : Fin L) → Fin (n l.succ) → ℝ
  /-- Output layer weight vector `W_{L + 1}`. -/
  outWeight : Fin (n (Fin.last L)) → ℝ
  /-- Output layer scalar bias `b_{L + 1}`. -/
  outBias : ℝ

/-- The `TauCeti.Neuromanifold.MLPSpec` of depth `L + 1` with layer widths `n 0, …, n L, 1` and
ReLU activation `t ↦ max t 0` on all hidden layers. Its width at layer `0` is definitionally `n 0`.
-/
@[expose]
def reluMLPSpec {L : ℕ} (n : Fin (L + 1) → ℕ) : MLPSpec ℝ (L + 1) where
  width
    | ⟨0, _⟩ => n 0
    | ⟨k + 1, _⟩ => if h : k < L then n ⟨k + 1, Nat.succ_lt_succ h⟩ else 1
  activation _ t := max t 0

/-- Each hidden activation of `reluMLPSpec n` is `t ↦ max t 0`. -/
@[simp]
theorem reluMLPSpec_activation {L : ℕ} (n : Fin (L + 1) → ℕ) (l : Fin L) (t : ℝ) :
    (reluMLPSpec n).activation l t = max t 0 := by
  rfl

/-- For `k : Fin (L + 1)`, the `k`-th width of `reluMLPSpec n` equals `n k`. -/
@[simp]
theorem reluMLPSpec_width_castSucc {L : ℕ} (n : Fin (L + 1) → ℕ) (k : Fin (L + 1)) :
    (reluMLPSpec n).width k.castSucc = n k := by
  rcases k with ⟨_ | m, hm⟩
  · rfl
  · have hlt : m < L := Nat.lt_of_succ_lt_succ hm
    simp [reluMLPSpec, hlt]

/-- The output width of `reluMLPSpec n` is `1`. -/
@[simp]
theorem reluMLPSpec_width_last {L : ℕ} (n : Fin (L + 1) → ℕ) :
    (reluMLPSpec n).width (Fin.last (L + 1)) = 1 := by
  simp [reluMLPSpec, Fin.last]

/-- The width tuple of `reluMLPSpec n` agrees with `Fin.snoc n 1`. -/
theorem reluMLPSpec_width {L : ℕ} (n : Fin (L + 1) → ℕ) :
    (reluMLPSpec n).width = Fin.snoc n 1 := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro k
    simp

/-- Helper equality identifying `(reluMLPSpec n).width i.succ` at a hidden layer `i.val < L`. -/
private theorem reluMLPSpec_width_succ_of_lt {L : ℕ} (n : Fin (L + 1) → ℕ)
    {i : Fin (L + 1)} (hi : i.val < L) :
    (reluMLPSpec n).width i.succ = n (Fin.succ ⟨i.val, hi⟩) := by
  have h : i.succ = (Fin.succ ⟨i.val, hi⟩).castSucc := Fin.ext rfl
  rw [h, reluMLPSpec_width_castSucc]

/-- Helper equality identifying `(reluMLPSpec n).width i.castSucc` at a hidden layer `i.val < L`. -/
private theorem reluMLPSpec_width_castSucc_of_lt {L : ℕ} (n : Fin (L + 1) → ℕ)
    {i : Fin (L + 1)} (hi : i.val < L) :
    (reluMLPSpec n).width i.castSucc = n (Fin.castSucc ⟨i.val, hi⟩) := by
  rw [reluMLPSpec_width_castSucc]
  congr 1

/-- Helper equality identifying `i = Fin.last L` when `¬ i.val < L`. -/
private theorem eq_last_of_not_lt {L : ℕ} {i : Fin (L + 1)} (hi : ¬ i.val < L) :
    i = Fin.last L := by
  ext
  have hlt := i.isLt
  simp only [Fin.val_last]
  omega

/-- Helper equality identifying `(reluMLPSpec n).width i.succ = 1` when `¬ i.val < L`. -/
private theorem reluMLPSpec_width_succ_of_not_lt {L : ℕ} (n : Fin (L + 1) → ℕ)
    {i : Fin (L + 1)} (hi : ¬ i.val < L) :
    (reluMLPSpec n).width i.succ = 1 := by
  rw [eq_last_of_not_lt hi, Fin.succ_last, reluMLPSpec_width_last]

/-- Helper equality identifying `(reluMLPSpec n).width i.castSucc` when `¬ i.val < L`. -/
private theorem reluMLPSpec_width_castSucc_of_not_lt {L : ℕ} (n : Fin (L + 1) → ℕ)
    {i : Fin (L + 1)} (hi : ¬ i.val < L) :
    (reluMLPSpec n).width i.castSucc = n (Fin.last L) := by
  rw [eq_last_of_not_lt hi, reluMLPSpec_width_castSucc]

/-- Convert a `ReLUNetwork n` into affine parameters for `reluMLPSpec n`. -/
def ReLUNetwork.toMLPParameters {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) : (reluMLPSpec n).Parameters :=
  fun i ↦
    if hi : i.val < L then
      let l : Fin L := ⟨i.val, hi⟩
      (fun r c ↦ f.weight l (r.cast (reluMLPSpec_width_succ_of_lt n hi))
        (c.cast (reluMLPSpec_width_castSucc_of_lt n hi)),
       fun r ↦ f.bias l (r.cast (reluMLPSpec_width_succ_of_lt n hi)))
    else
      (fun _ c ↦ f.outWeight (c.cast (reluMLPSpec_width_castSucc_of_not_lt n hi)),
       fun _ ↦ f.outBias)

/-- Reconstruct a `ReLUNetwork n` from affine parameters of `reluMLPSpec n`. -/
def ReLUNetwork.ofMLPParameters {L : ℕ} {n : Fin (L + 1) → ℕ}
    (θ : (reluMLPSpec n).Parameters) : ReLUNetwork n where
  weight l r c :=
    (θ l.castSucc).1
      (r.cast (reluMLPSpec_width_succ_of_lt n l.isLt).symm)
      (c.cast (reluMLPSpec_width_castSucc_of_lt n l.isLt).symm)
  bias l r :=
    (θ l.castSucc).2 (r.cast (reluMLPSpec_width_succ_of_lt n l.isLt).symm)
  outWeight c :=
    (θ (Fin.last L)).1
      ⟨0, by simp [Fin.succ_last]⟩
      (c.cast (reluMLPSpec_width_castSucc n (Fin.last L)).symm)
  outBias :=
    (θ (Fin.last L)).2 ⟨0, by simp [Fin.succ_last]⟩

/-- Equivalence between `ReLUNetwork n` and the affine parameter space `(reluMLPSpec n).Parameters`.
-/
def ReLUNetwork.mlpEquiv {L : ℕ} (n : Fin (L + 1) → ℕ) :
    ReLUNetwork n ≃ (reluMLPSpec n).Parameters where
  toFun := ReLUNetwork.toMLPParameters
  invFun := ReLUNetwork.ofMLPParameters
  left_inv f := by
    ext l r c
    · simp only [ReLUNetwork.ofMLPParameters, ReLUNetwork.toMLPParameters, Fin.val_castSucc,
        Fin.isLt, dite_true]
      congr 1
    · simp only [ReLUNetwork.ofMLPParameters, ReLUNetwork.toMLPParameters, Fin.val_castSucc,
        Fin.isLt, dite_true]
      congr 1
    · simp only [ReLUNetwork.ofMLPParameters, ReLUNetwork.toMLPParameters, Fin.val_last,
        lt_self_iff_false, dite_false]
      congr 1
    · simp [ReLUNetwork.ofMLPParameters, ReLUNetwork.toMLPParameters]
  right_inv θ := by
    funext i
    by_cases hi : i.val < L
    · have hi' : (⟨i.val, hi⟩ : Fin L).castSucc = i := Fin.ext rfl
      ext r c
      · simp only [ReLUNetwork.toMLPParameters, hi, dite_true, ReLUNetwork.ofMLPParameters]
        cases hi'
        congr 1
      · simp only [ReLUNetwork.toMLPParameters, hi, dite_true, ReLUNetwork.ofMLPParameters]
        cases hi'
        congr 1
    · have hi' : i = Fin.last L := eq_last_of_not_lt hi
      subst hi'
      have h1 : (reluMLPSpec n).width (Fin.last L).succ = 1 :=
        reluMLPSpec_width_succ_of_not_lt n hi
      have hzero : ∀ r : Fin ((reluMLPSpec n).width (Fin.last L).succ),
          (⟨0, by simp [Fin.succ_last]⟩ : Fin ((reluMLPSpec n).width (Fin.last L).succ)) = r := by
        intro r
        ext
        have := r.isLt
        omega
      ext r c
      · simp only [ReLUNetwork.toMLPParameters, hi, dite_false, ReLUNetwork.ofMLPParameters]
        rw [hzero r]
        congr 1
      · simp only [ReLUNetwork.toMLPParameters, hi, dite_false, ReLUNetwork.ofMLPParameters]
        rw [hzero r]

/-! ### Neuron Indices, Patterns, and Diagonal Activation Matrices -/

/-- The index set of all hidden neurons `(l, j)` of a network with layer widths `n`. -/
abbrev NeuronIdx {L : ℕ} (n : Fin (L + 1) → ℕ) :=
  (l : Fin L) × Fin (n l.succ)

/-- A hyperplane pattern assigning a sign in `{-1, 0, 1}` to each hidden neuron. -/
abbrev HyperplanePattern {L : ℕ} (n : Fin (L + 1) → ℕ) :=
  (l : Fin L) → Fin (n l.succ) → SignType

/-- An activation pattern assigning an active (`true`) or inactive (`false`) flag to each hidden
neuron. -/
abbrev ActivationPattern {L : ℕ} (n : Fin (L + 1) → ℕ) :=
  (l : Fin L) → Fin (n l.succ) → Bool

/-- The real value (`1` for active, `0` for inactive) for a Boolean neuron activation. -/
def actVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Definitional unfolding lemma for `actVal`. -/
theorem actVal_def (b : Bool) : actVal b = if b then 1 else 0 := by rfl

/-- An active neuron has activation multiplier `1`. -/
@[simp] theorem actVal_true : actVal true = 1 := by rfl

/-- An inactive neuron has activation multiplier `0`. -/
@[simp] theorem actVal_false : actVal false = 0 := by rfl

/-- The activation multiplier is nonnegative. -/
theorem actVal_nonneg (b : Bool) : 0 ≤ actVal b := by cases b <;> simp

/-- The activation multiplier is at most `1`. -/
theorem actVal_le_one (b : Bool) : actVal b ≤ 1 := by cases b <;> simp

/-- The activation multiplier is idempotent. -/
theorem actVal_mul_self (b : Bool) : actVal b * actVal b = actVal b := by cases b <;> simp

/-- Shifted activation multiplier for an active neuron: `actVal true - 1 / 2 = 1 / 2`. -/
theorem actVal_sub_half_true : actVal true - 1 / 2 = 1 / 2 := by norm_num

/-- Shifted activation multiplier for an inactive neuron: `actVal false - 1 / 2 = -(1 / 2)`. -/
theorem actVal_sub_half_false : actVal false - 1 / 2 = -(1 / 2) := by norm_num

/-- Scaled shifted activation multiplier equals `1` when active and `-1` when inactive. -/
theorem two_mul_actVal_sub_half (b : Bool) :
    2 * (actVal b - 1 / 2) = if b then 1 else -1 := by
  cases b <;> norm_num

/-- Coordinate-level characterization of sign-activation compatibility in terms of cases. -/
theorem sign_mul_actVal_sub_half_nonneg_iff_cases {h : SignType} {b : Bool} :
    0 ≤ ((h : ℤ) : ℝ) * (actVal b - 1 / 2) ↔ (b = true → h ≠ -1) ∧ (b = false → h ≠ 1) := by
  cases b <;> cases h <;> norm_num [SignType.cast]

/-- Coordinate-level equivalence between sign compatibility and raw ReLU-argument compatibility. -/
theorem sign_mul_actVal_sub_half_nonneg_iff {a : ℝ} {b : Bool} :
    0 ≤ ((SignType.sign a : ℤ) : ℝ) * (actVal b - 1 / 2) ↔ 0 ≤ a * (actVal b - 1 / 2) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> cases b
  · rw [sign_neg ha]
    simp only [actVal_false, SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
    constructor <;> intro <;> linarith
  · rw [sign_neg ha]
    simp only [actVal_true, SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
    constructor <;> intro <;> linarith
  · simp
  · simp
  · rw [sign_pos ha]
    simp only [actVal_false, SignType.coe_one, Int.cast_one]
    constructor <;> intro <;> linarith
  · rw [sign_pos ha]
    simp only [actVal_true, SignType.coe_one, Int.cast_one]
    constructor <;> intro <;> linarith

/-- Case characterization of raw ReLU-argument compatibility `0 ≤ a * (actVal b - 1 / 2)`. -/
theorem mul_actVal_sub_half_nonneg_iff_cases {a : ℝ} {b : Bool} :
    0 ≤ a * (actVal b - 1 / 2) ↔ (b = true → 0 ≤ a) ∧ (b = false → a ≤ 0) := by
  cases b <;> (constructor <;> intro h <;> simp at h ⊢ <;> linarith)

/-- If `b` is compatible with `SignType.sign a`, then `actVal b * a = max a 0`. -/
theorem actVal_mul_eq_max_of_compat {a : ℝ} {b : Bool}
    (h : 0 ≤ ((SignType.sign a : ℤ) : ℝ) * (actVal b - 1 / 2)) :
    actVal b * a = max a 0 := by
  rw [sign_mul_actVal_sub_half_nonneg_iff, mul_actVal_sub_half_nonneg_iff_cases] at h
  cases b
  · simp [max_eq_right (h.2 rfl)]
  · simp [max_eq_left (h.1 rfl)]

/-- If `0 ≤ a * (actVal b - 1 / 2)`, then `actVal b * a = max a 0`. -/
theorem actVal_mul_eq_max_of_mul_nonneg {a : ℝ} {b : Bool}
    (h : 0 ≤ a * (actVal b - 1 / 2)) :
    actVal b * a = max a 0 :=
  actVal_mul_eq_max_of_compat (sign_mul_actVal_sub_half_nonneg_iff.mpr h)

/-- The diagonal matrix with entries `actVal (s j)` along the diagonal. -/
def actDiag {m : ℕ} (s : Fin m → Bool) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j ↦ actVal (s j))

/-- Definitional unfolding lemma for `actDiag`. -/
theorem actDiag_def {m : ℕ} (s : Fin m → Bool) :
    actDiag s = Matrix.diagonal (fun j ↦ actVal (s j)) := by rfl

/-- Multiplying a vector by `actDiag s` scales each coordinate `j` by `actVal (s j)`. -/
@[simp] theorem actDiag_mulVec {m : ℕ} (s : Fin m → Bool) (v : Fin m → ℝ) (j : Fin m) :
    (actDiag s *ᵥ v) j = actVal (s j) * v j := by
  simp [actDiag, Matrix.mulVec_diagonal]

/-- Every diagonal activation matrix is symmetric. -/
@[simp] theorem actDiag_transpose {m : ℕ} (s : Fin m → Bool) :
    (actDiag s)ᵀ = actDiag s := by
  simp [actDiag]

/-- Entrywise product of `actDiag s` on the left of a matrix. -/
theorem actDiag_mul_apply {m k : ℕ} (s : Fin m → Bool) (A : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) (j : Fin k) :
    (actDiag s * A) i j = actVal (s i) * A i j := by
  simp [actDiag, Matrix.diagonal_mul]

/-! ### Objective Evaluation and Patterns -/

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Output of layer `k` of a `ReLUNetwork` evaluated on input `x ∈ ℝ^{n₀}`, with layer `0` being
the input and each subsequent hidden layer applying coordinatewise ReLU to `W_l h + b_l`. -/
def layerOut (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    (k : Fin (L + 1)) → Fin (n k) → ℝ :=
  Fin.induction x.ofLp (fun l h j ↦ max ((f.weight l *ᵥ h + f.bias l) j) 0)

/-- Layer `0` output is the input coordinate vector. -/
@[simp] theorem layerOut_zero (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.layerOut x 0 = x.ofLp :=
  Fin.induction_zero ..

/-- Recursive formula for hidden layer output `l.succ`. -/
@[simp] theorem layerOut_succ (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    f.layerOut x l.succ =
      fun j ↦ max ((f.weight l *ᵥ f.layerOut x l.castSucc + f.bias l) j) 0 :=
  Fin.induction_succ ..

/-- The real-valued function realized by a `ReLUNetwork`: affine output layer applied to the final
hidden layer. -/
def eval (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) : ℝ :=
  f.outWeight ⬝ᵥ f.layerOut x (Fin.last L) + f.outBias

/-- Definitional unfolding lemma for `ReLUNetwork.eval`. -/
theorem eval_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.eval x = f.outWeight ⬝ᵥ f.layerOut x (Fin.last L) + f.outBias := by rfl

/-- Pre-activation ReLU arguments `A(x)_l = W_l h_{l-1}(x) + b_l` at hidden layer `l`. -/
def reluArgs (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    Fin (n l.succ) → ℝ :=
  f.weight l *ᵥ f.layerOut x l.castSucc + f.bias l

/-- Definitional unfolding lemma for `ReLUNetwork.reluArgs`. -/
theorem reluArgs_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    f.reluArgs x l = f.weight l *ᵥ f.layerOut x l.castSucc + f.bias l := by rfl

/-- The output of hidden layer `l.succ` is coordinatewise ReLU applied to `f.reluArgs x l`. -/
theorem layerOut_succ_eq_max_reluArgs (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (l : Fin L) (j : Fin (n l.succ)) :
    f.layerOut x l.succ j = max (f.reluArgs x l j) 0 := by
  simp [reluArgs]

/-- Prefix outputs of `ReLUNetwork` agree with `MLPSpec.evalPrefix` on `reluMLPSpec n`. -/
private theorem layerOut_eq_mlpSpec_evalPrefix (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (x₀ : Fin ((reluMLPSpec n).width 0) → ℝ)
    (hx₀ : ∀ c : Fin (n 0), x.ofLp c = x₀ (c.cast (reluMLPSpec_width_castSucc n 0).symm))
    (k : Fin (L + 1)) (j : Fin (n k)) :
    f.layerOut x k j =
      (reluMLPSpec n).evalPrefix f.toMLPParameters x₀
        k.castSucc (j.cast (reluMLPSpec_width_castSucc n k).symm) := by
  induction k using Fin.induction with
  | zero =>
    change x.ofLp j =
      (reluMLPSpec n).evalPrefix f.toMLPParameters x₀ 0
        (j.cast (reluMLPSpec_width_castSucc n 0).symm)
    rw [MLPSpec.evalPrefix_zero]
    exact hx₀ j
  | succ l ih =>
    have hsucc : (reluMLPSpec n).width l.castSucc.succ = n l.succ :=
      reluMLPSpec_width_succ_of_lt n (i := l.castSucc) l.isLt
    change max ((f.weight l *ᵥ f.layerOut x l.castSucc + f.bias l) j) 0 =
      (reluMLPSpec n).evalPrefix f.toMLPParameters x₀ l.castSucc.succ (j.cast hsucc.symm)
    rw [MLPSpec.evalPrefix_succ, MLPSpec.layerActivation_castSucc]
    dsimp only
    rw [reluMLPSpec_activation]
    congr 1
    simp only [Pi.add_apply, toMLPParameters, Fin.val_castSucc, Fin.isLt, dite_true]
    have hbias : f.bias l j = f.bias l ((j.cast hsucc.symm).cast hsucc) := by congr 1
    rw [hbias]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_equiv
      (finCongr (reluMLPSpec_width_castSucc_of_lt n (i := l.castSucc) l.isLt)).symm
      (by simp) fun c _ ↦ ?_
    have hc : (finCongr (reluMLPSpec_width_castSucc_of_lt n (i := l.castSucc) l.isLt)).symm c =
        c.cast (reluMLPSpec_width_castSucc n l.castSucc).symm := Fin.ext rfl
    rw [hc, ih c]
    congr 2

/-- Evaluation of `f : ReLUNetwork n` agrees with `(reluMLPSpec n).realize f.toMLPParameters`. -/
theorem eval_eq_mlpSpec_realize (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.eval x =
      (reluMLPSpec n).realize f.toMLPParameters x.ofLp ⟨0, by simp⟩ := by
  let x₀ : Fin ((reluMLPSpec n).width 0) → ℝ := x.ofLp
  change f.eval x = (reluMLPSpec n).realize f.toMLPParameters x₀ ⟨0, by simp⟩
  rw [eval, MLPSpec.realize_succ, Pi.add_apply]
  have hnotlt : ¬ (Fin.last L).val < L := by simp
  simp only [toMLPParameters, hnotlt, dite_false]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_equiv (finCongr (reluMLPSpec_width_castSucc_of_not_lt n hnotlt)).symm
    (by simp) fun c _ ↦ ?_
  have hc : (finCongr (reluMLPSpec_width_castSucc_of_not_lt n hnotlt)).symm c =
      c.cast (reluMLPSpec_width_castSucc n (Fin.last L)).symm := Fin.ext rfl
  rw [hc, layerOut_eq_mlpSpec_evalPrefix f x x₀ (fun _ ↦ rfl) (Fin.last L) c]
  congr 2

/-- The objective hyperplane pattern `H(x) = sign.(A(x))` at input `x`. -/
noncomputable def hyperplanePattern (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    HyperplanePattern n :=
  fun l j ↦ SignType.sign (f.reluArgs x l j)

/-- Entrywise unfolding lemma for `ReLUNetwork.hyperplanePattern`. -/
theorem hyperplanePattern_apply (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (l : Fin L) (j : Fin (n l.succ)) :
    f.hyperplanePattern x l j = SignType.sign (f.reluArgs x l j) := by rfl

/-- The objective activation pattern `S(x)`: neuron `(l, j)` is active iff `0 < A(x)_{l,j}`. -/
noncomputable def activationPattern (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    ActivationPattern n :=
  fun l j ↦ decide (0 < f.reluArgs x l j)

/-- Entrywise unfolding lemma for `ReLUNetwork.activationPattern`. -/
theorem activationPattern_apply (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (l : Fin L) (j : Fin (n l.succ)) :
    f.activationPattern x l j = decide (0 < f.reluArgs x l j) := by rfl

/-- A neuron is active at `x` if and only if its ReLU argument is strictly positive. -/
theorem activationPattern_eq_true_iff (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (l : Fin L) (j : Fin (n l.succ)) :
    f.activationPattern x l j = true ↔ 0 < f.reluArgs x l j := by
  simp [activationPattern]

/-- A neuron is inactive at `x` if and only if its ReLU argument is nonpositive. -/
theorem activationPattern_eq_false_iff (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (l : Fin L) (j : Fin (n l.succ)) :
    f.activationPattern x l j = false ↔ f.reluArgs x l j ≤ 0 := by
  simp [activationPattern]

/-- The real activation value equals `ReLU` applied to the hyperplane sign pattern:
`actVal (S(x)_{l,j}) = max (H(x)_{l,j}) 0`. -/
theorem actVal_activationPattern_eq_max (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (l : Fin L) (j : Fin (n l.succ)) :
    actVal (f.activationPattern x l j) = max ((f.hyperplanePattern x l j : ℤ) : ℝ) 0 := by
  rcases lt_trichotomy (f.reluArgs x l j) 0 with h | h | h
  · have hf : f.activationPattern x l j = false := (f.activationPattern_eq_false_iff x l j).mpr h.le
    rw [hf, actVal_false, hyperplanePattern_apply, sign_neg h]
    norm_num [SignType.cast]
  · have hf : f.activationPattern x l j = false := (f.activationPattern_eq_false_iff x l j).mpr h.le
    rw [hf, actVal_false, hyperplanePattern_apply, h, sign_zero]
    norm_num [SignType.cast]
  · have ht : f.activationPattern x l j = true := (f.activationPattern_eq_true_iff x l j).mpr h
    rw [ht, actVal_true, hyperplanePattern_apply, sign_pos h]
    norm_num [SignType.cast]

/-- The set `S_f` of activation patterns attained by `f` over all inputs `x ∈ ℝ^{n₀}`. -/
noncomputable def attainedActivationPatterns (f : ReLUNetwork n) : Set (ActivationPattern n) :=
  Set.range f.activationPattern

/-- Definitional unfolding lemma for `ReLUNetwork.attainedActivationPatterns`. -/
theorem attainedActivationPatterns_def (f : ReLUNetwork n) :
    f.attainedActivationPatterns = Set.range f.activationPattern := by rfl

/-- Membership characterization for `ReLUNetwork.attainedActivationPatterns`. -/
@[simp, grind =]
theorem mem_attainedActivationPatterns_iff (f : ReLUNetwork n) (s : ActivationPattern n) :
    s ∈ f.attainedActivationPatterns ↔ ∃ x, f.activationPattern x = s := by
  exact Iff.rfl

end ReLUNetwork

/-- The class `F` of real-valued functions `ℝ^{n₀} → ℝ` realized by feed-forward ReLU neural
networks of architecture `n`. -/
def reluFunctionClass {L : ℕ} (n : Fin (L + 1) → ℕ) :
    Set (EuclideanSpace ℝ (Fin (n 0)) → ℝ) :=
  Set.range (ReLUNetwork.eval (n := n))

/-- Membership characterization for `reluFunctionClass`. -/
@[simp, grind =]
theorem mem_reluFunctionClass_iff {L : ℕ} {n : Fin (L + 1) → ℕ}
    (φ : EuclideanSpace ℝ (Fin (n 0)) → ℝ) :
    φ ∈ reluFunctionClass n ↔ ∃ f : ReLUNetwork n, f.eval = φ := by
  exact Iff.rfl

/-! ### Subjective Evaluation, Normal Vectors, Oriented Normal Vectors, and Gradients -/

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Subjective output of layer `k` when the hidden neuron activations are frozen to `s`. -/
def subjLayerOut (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) : (k : Fin (L + 1)) → Fin (n k) → ℝ :=
  Fin.induction x.ofLp (fun l h ↦ actDiag (s l) *ᵥ (f.weight l *ᵥ h + f.bias l))

/-- Subjective layer `0` output is the input coordinate vector. -/
@[simp] theorem subjLayerOut_zero (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.subjLayerOut s x 0 = x.ofLp :=
  Fin.induction_zero ..

/-- Recursive formula for subjective hidden layer output `l.succ`. -/
@[simp] theorem subjLayerOut_succ (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    f.subjLayerOut s x l.succ =
      actDiag (s l) *ᵥ (f.weight l *ᵥ f.subjLayerOut s x l.castSucc + f.bias l) :=
  Fin.induction_succ ..

/-- The subjective affine network `f̃_s(x)` induced by fixing the activation pattern to `s`. -/
def subjEval (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) : ℝ :=
  f.outWeight ⬝ᵥ f.subjLayerOut s x (Fin.last L) + f.outBias

/-- Definitional unfolding lemma for `ReLUNetwork.subjEval`. -/
theorem subjEval_def (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.subjEval s x = f.outWeight ⬝ᵥ f.subjLayerOut s x (Fin.last L) + f.outBias := by rfl

/-- Subjective ReLU arguments `Ã_s(x)_l` at hidden layer `l` under fixed activation pattern `s`. -/
def subjReluArgs (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) : Fin (n l.succ) → ℝ :=
  f.weight l *ᵥ f.subjLayerOut s x l.castSucc + f.bias l

/-- Definitional unfolding lemma for `ReLUNetwork.subjReluArgs`. -/
theorem subjReluArgs_def (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    f.subjReluArgs s x l = f.weight l *ᵥ f.subjLayerOut s x l.castSucc + f.bias l := by rfl

/-- Subjective layer output `l.succ` equals `actDiag (s l)` applied to `f.subjReluArgs s x l`. -/
theorem subjLayerOut_succ_eq_actDiag_subjReluArgs (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    f.subjLayerOut s x l.succ = actDiag (s l) *ᵥ f.subjReluArgs s x l :=
  subjLayerOut_succ f s x l

/-- Subjective hyperplane pattern `H̃_s(x) = sign.(Ã_s(x))` induced by `s`. -/
noncomputable def subjHyperplanePattern (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) : HyperplanePattern n :=
  fun l j ↦ SignType.sign (f.subjReluArgs s x l j)

/-- Entrywise unfolding lemma for `ReLUNetwork.subjHyperplanePattern`. -/
theorem subjHyperplanePattern_apply (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) (j : Fin (n l.succ)) :
    f.subjHyperplanePattern s x l j = SignType.sign (f.subjReluArgs s x l j) := by rfl

/-- Cumulative linear transformation `diag(s_k) W_k ⋯ diag(s_1) W_1` mapping `ℝ^{n₀}` to layer `k`.
-/
def subjLayerMatrix (f : ReLUNetwork n) (s : ActivationPattern n) :
    (k : Fin (L + 1)) → Matrix (Fin (n k)) (Fin (n 0)) ℝ :=
  Fin.induction 1 (fun l M ↦ actDiag (s l) * f.weight l * M)

/-- At layer `0`, the subjective layer matrix is the identity. -/
@[simp] theorem subjLayerMatrix_zero (f : ReLUNetwork n) (s : ActivationPattern n) :
    f.subjLayerMatrix s 0 = 1 :=
  Fin.induction_zero ..

/-- Recursive formula for the subjective layer matrix at `l.succ`. -/
@[simp] theorem subjLayerMatrix_succ (f : ReLUNetwork n) (s : ActivationPattern n) (l : Fin L) :
    f.subjLayerMatrix s l.succ = actDiag (s l) * f.weight l * f.subjLayerMatrix s l.castSucc :=
  Fin.induction_succ ..

/-- The cumulative affine offset vector at layer `k` under fixed activation pattern `s`. -/
def subjLayerBias (f : ReLUNetwork n) (s : ActivationPattern n) :
    (k : Fin (L + 1)) → Fin (n k) → ℝ :=
  Fin.induction 0 (fun l c ↦ actDiag (s l) *ᵥ (f.weight l *ᵥ c + f.bias l))

/-- At layer `0`, the subjective layer bias is `0`. -/
@[simp] theorem subjLayerBias_zero (f : ReLUNetwork n) (s : ActivationPattern n) :
    f.subjLayerBias s 0 = 0 :=
  Fin.induction_zero ..

/-- Recursive formula for the subjective layer bias at `l.succ`. -/
@[simp] theorem subjLayerBias_succ (f : ReLUNetwork n) (s : ActivationPattern n) (l : Fin L) :
    f.subjLayerBias s l.succ =
      actDiag (s l) *ᵥ (f.weight l *ᵥ f.subjLayerBias s l.castSucc + f.bias l) :=
  Fin.induction_succ ..

/-- Explicit affine decomposition of subjective layer outputs:
`f.subjLayerOut s x k = f.subjLayerMatrix s k *ᵥ x.ofLp + f.subjLayerBias s k`. -/
theorem subjLayerOut_eq_mulVec_add (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (k : Fin (L + 1)) :
    f.subjLayerOut s x k = f.subjLayerMatrix s k *ᵥ x.ofLp + f.subjLayerBias s k := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [subjLayerOut_succ, ih, subjLayerMatrix_succ, subjLayerBias_succ]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, add_assoc]

/-- The subjective normal vector `ṽ_{s,l,j} ∈ ℝ^{n₀}` of neuron `(l, j)` under activation
pattern `s`. -/
def normalVec (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) : EuclideanSpace ℝ (Fin (n 0)) :=
  WithLp.toLp 2 (fun r ↦ (f.weight l * f.subjLayerMatrix s l.castSucc) j r)

/-- Coordinate formula for `ReLUNetwork.normalVec`. -/
theorem normalVec_apply (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) (r : Fin (n 0)) :
    (f.normalVec s l j).ofLp r = (f.weight l * f.subjLayerMatrix s l.castSucc) j r := by rfl

/-- The subjective affine offset `w̃_{s,l,j} ∈ ℝ` of neuron `(l, j)` under activation
pattern `s`. -/
def normalBias (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) : ℝ :=
  (f.weight l *ᵥ f.subjLayerBias s l.castSucc + f.bias l) j

/-- Definitional unfolding lemma for `ReLUNetwork.normalBias`. -/
theorem normalBias_def (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) :
    f.normalBias s l j = (f.weight l *ᵥ f.subjLayerBias s l.castSucc + f.bias l) j := by rfl

/-- Separation of `normalBias` into lower-layer contributions plus the neuron's own bias. -/
theorem normalBias_eq_lower_add_bias (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) :
    f.normalBias s l j = (f.weight l *ᵥ f.subjLayerBias s l.castSucc) j + f.bias l j := by rfl

/-- Explicit affine representation of subjective ReLU arguments:
`Ã_s(x)_{l,j} = ⟨x, ṽ_{s,l,j}⟩ + w̃_{s,l,j}`. -/
theorem subjReluArgs_eq_inner_add (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) (j : Fin (n l.succ)) :
    f.subjReluArgs s x l j = inner ℝ x (f.normalVec s l j) + f.normalBias s l j := by
  rw [subjReluArgs, subjLayerOut_eq_mulVec_add, Matrix.mulVec_add, add_assoc, Pi.add_apply,
    ← normalBias_def, Matrix.mulVec_mulVec]
  congr 1

/-- Translation identity for subjective ReLU arguments:
`Ã_s(x + v)_{l,j} = Ã_s(x)_{l,j} + ⟨v, ṽ_{s,l,j}⟩`. -/
theorem subjReluArgs_add (f : ReLUNetwork n) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) (j : Fin (n l.succ)) :
    f.subjReluArgs s (x + v) l j =
      f.subjReluArgs s x l j + inner ℝ v (f.normalVec s l j) := by
  rw [subjReluArgs_eq_inner_add, subjReluArgs_eq_inner_add, inner_add_left]
  ring

/-- Ray identity for subjective ReLU arguments:
`Ã_s(x + t • v)_{l,j} = Ã_s(x)_{l,j} + t * ⟨v, ṽ_{s,l,j}⟩`. -/
theorem subjReluArgs_add_smul (f : ReLUNetwork n) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (t : ℝ) (l : Fin L) (j : Fin (n l.succ)) :
    f.subjReluArgs s (x + t • v) l j =
      f.subjReluArgs s x l j + t * inner ℝ v (f.normalVec s l j) := by
  rw [subjReluArgs_add, inner_smul_left]
  simp

/-- Affine combination identity for subjective ReLU arguments. -/
theorem subjReluArgs_combo (f : ReLUNetwork n) (s : ActivationPattern n)
    {a b : ℝ} (hab : a + b = 1) (x y : EuclideanSpace ℝ (Fin (n 0)))
    (l : Fin L) (j : Fin (n l.succ)) :
    f.subjReluArgs s (a • x + b • y) l j =
      a * f.subjReluArgs s x l j + b * f.subjReluArgs s y l j := by
  rw [subjReluArgs_eq_inner_add, subjReluArgs_eq_inner_add, subjReluArgs_eq_inner_add,
    inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  linear_combination -(f.normalBias s l j * hab)

/-- The oriented normal vector `ũ_{s,l,j}` equals `ṽ_{s,l,j}` if neuron `(l, j)` is active in `s`
and `-ṽ_{s,l,j}` if inactive. -/
def orientedNormalVec (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) : EuclideanSpace ℝ (Fin (n 0)) :=
  if s l j then f.normalVec s l j else -f.normalVec s l j

/-- Definitional unfolding lemma for `ReLUNetwork.orientedNormalVec`. -/
theorem orientedNormalVec_def (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) :
    f.orientedNormalVec s l j = if s l j then f.normalVec s l j else -f.normalVec s l j := by rfl

/-- Oriented normal vector at an active neuron. -/
theorem orientedNormalVec_of_true (f : ReLUNetwork n) {s : ActivationPattern n}
    {l : Fin L} {j : Fin (n l.succ)} (hs : s l j = true) :
    f.orientedNormalVec s l j = f.normalVec s l j := by
  simp [orientedNormalVec, hs]

/-- Oriented normal vector at an inactive neuron. -/
theorem orientedNormalVec_of_false (f : ReLUNetwork n) {s : ActivationPattern n}
    {l : Fin L} {j : Fin (n l.succ)} (hs : s l j = false) :
    f.orientedNormalVec s l j = -f.normalVec s l j := by
  simp [orientedNormalVec, hs]

/-- Scalar-multiple formula relating `orientedNormalVec` and `normalVec`. -/
theorem orientedNormalVec_eq_smul (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) :
    f.orientedNormalVec s l j = (2 * (actVal (s l j) - 1 / 2)) • f.normalVec s l j := by
  rw [orientedNormalVec, two_mul_actVal_sub_half]
  cases s l j <;> simp

/-- Inner product with an oriented normal vector expressed in terms of `normalVec`. -/
theorem inner_orientedNormalVec_eq (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) (v : EuclideanSpace ℝ (Fin (n 0))) :
    inner ℝ v (f.orientedNormalVec s l j) =
      2 * (actVal (s l j) - 1 / 2) * inner ℝ v (f.normalVec s l j) := by
  rw [orientedNormalVec_eq_smul, inner_smul_right]

/-- An oriented normal vector is nonzero if and only if the underlying normal vector is nonzero. -/
theorem orientedNormalVec_ne_zero_iff (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) :
    f.orientedNormalVec s l j ≠ 0 ↔ f.normalVec s l j ≠ 0 := by
  rw [orientedNormalVec]
  cases s l j <;> simp

/-- The subjective gradient `∇_s = (W_{L+1} diag(s_L) W_L ⋯ diag(s_1) W_1)ᵀ ∈ ℝ^{n₀}` associated
with activation pattern `s`. -/
def gradient (f : ReLUNetwork n) (s : ActivationPattern n) : EuclideanSpace ℝ (Fin (n 0)) :=
  WithLp.toLp 2 ((f.subjLayerMatrix s (Fin.last L))ᵀ *ᵥ f.outWeight)

/-- Coordinate formula for `ReLUNetwork.gradient`. -/
theorem gradient_apply (f : ReLUNetwork n) (s : ActivationPattern n) (r : Fin (n 0)) :
    (f.gradient s).ofLp r = ((f.subjLayerMatrix s (Fin.last L))ᵀ *ᵥ f.outWeight) r := by rfl

/-- The constant offset of the affine map `f̃_s`. -/
def subjBias (f : ReLUNetwork n) (s : ActivationPattern n) : ℝ :=
  f.outWeight ⬝ᵥ f.subjLayerBias s (Fin.last L) + f.outBias

/-- Definitional unfolding lemma for `ReLUNetwork.subjBias`. -/
theorem subjBias_def (f : ReLUNetwork n) (s : ActivationPattern n) :
    f.subjBias s = f.outWeight ⬝ᵥ f.subjLayerBias s (Fin.last L) + f.outBias := by rfl

/-- Explicit affine representation of the subjective network:
`f̃_s(x) = ⟨x, ∇_s⟩ + subjBias s`. -/
theorem subjEval_eq_inner_add (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.subjEval s x = inner ℝ x (f.gradient s) + f.subjBias s := by
  rw [subjEval, subjLayerOut_eq_mulVec_add, dotProduct_add, add_assoc, ← subjBias_def]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [gradient, WithLp.ofLp_toLp, star_trivial, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec]

/-- Translation identity for the subjective network: `f̃_s(x + v) = f̃_s(x) + ⟨v, ∇_s⟩`. -/
theorem subjEval_add (f : ReLUNetwork n) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) :
    f.subjEval s (x + v) = f.subjEval s x + inner ℝ v (f.gradient s) := by
  rw [subjEval_eq_inner_add, subjEval_eq_inner_add, inner_add_left]
  ring

/-- Ray identity for the subjective network: `f̃_s(x + t • v) = f̃_s(x) + t * ⟨v, ∇_s⟩`. -/
theorem subjEval_add_smul (f : ReLUNetwork n) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (t : ℝ) :
    f.subjEval s (x + t • v) = f.subjEval s x + t * inner ℝ v (f.gradient s) := by
  rw [subjEval_add, inner_smul_left]
  simp

/-! ### Layer-Locality and Parameter-Independence Congruences -/

/-- Subjective layer matrix at `k` depends only on activations at layers strictly below `k`. -/
theorem subjLayerMatrix_congr_lt (f : ReLUNetwork n) {s s' : ActivationPattern n}
    {k : Fin (L + 1)} (h : ∀ m : Fin L, m.castSucc < k → s m = s' m) :
    f.subjLayerMatrix s k = f.subjLayerMatrix s' k := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [subjLayerMatrix_succ, subjLayerMatrix_succ, h l Fin.castSucc_lt_succ,
      ih fun m hm ↦ h m (hm.trans Fin.castSucc_lt_succ)]

/-- Normal vector `ṽ_{s,l,j}` depends only on activations at layers strictly before `l`. -/
theorem normalVec_congr_lt (f : ReLUNetwork n) {s s' : ActivationPattern n}
    {l : Fin L} (j : Fin (n l.succ)) (h : ∀ m : Fin L, m < l → s m = s' m) :
    f.normalVec s l j = f.normalVec s' l j := by
  have hM := f.subjLayerMatrix_congr_lt fun m hm ↦ h m (Fin.castSucc_lt_castSucc_iff.mp hm)
  simp [normalVec, hM]

/-- Subjective layer matrix depends only on the hidden-layer weight matrices (not on biases). -/
theorem subjLayerMatrix_congr_weight {f f' : ReLUNetwork n} (hw : f.weight = f'.weight)
    (s : ActivationPattern n) (k : Fin (L + 1)) :
    f.subjLayerMatrix s k = f'.subjLayerMatrix s k := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih => rw [subjLayerMatrix_succ, subjLayerMatrix_succ, hw, ih]

/-- Normal vectors depend only on the hidden-layer weight matrices (not on biases). -/
theorem normalVec_congr_weight {f f' : ReLUNetwork n} (hw : f.weight = f'.weight)
    (s : ActivationPattern n) (l : Fin L) (j : Fin (n l.succ)) :
    f.normalVec s l j = f'.normalVec s l j := by
  simp [normalVec, hw, subjLayerMatrix_congr_weight hw]

/-- Oriented normal vectors depend only on the hidden-layer weight matrices (not on biases). -/
theorem orientedNormalVec_congr_weight {f f' : ReLUNetwork n} (hw : f.weight = f'.weight)
    (s : ActivationPattern n) (l : Fin L) (j : Fin (n l.succ)) :
    f.orientedNormalVec s l j = f'.orientedNormalVec s l j := by
  simp [orientedNormalVec, normalVec_congr_weight hw]

/-- Subjective gradients depend only on the weight matrices and output weights (not on biases). -/
theorem gradient_congr_weight {f f' : ReLUNetwork n} (hw : f.weight = f'.weight)
    (ho : f.outWeight = f'.outWeight) (s : ActivationPattern n) :
    f.gradient s = f'.gradient s := by
  simp [gradient, ho, subjLayerMatrix_congr_weight hw]

/-- Subjective layer bias at `k` depends only on hidden weights and biases strictly below `k`. -/
theorem subjLayerBias_congr_lt {f f' : ReLUNetwork n} (hw : f.weight = f'.weight)
    {k : Fin (L + 1)} (hb : ∀ m : Fin L, m.castSucc < k → f.bias m = f'.bias m)
    (s : ActivationPattern n) :
    f.subjLayerBias s k = f'.subjLayerBias s k := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [subjLayerBias_succ, subjLayerBias_succ, hw, hb l Fin.castSucc_lt_succ,
      ih fun m hm ↦ hb m (hm.trans Fin.castSucc_lt_succ)]

/-- Subjective layer bias at `l.castSucc` depends only on hidden weights and on biases at layers
strictly before `l`. -/
theorem subjLayerBias_congr_bias_lt {f f' : ReLUNetwork n} (hw : f.weight = f'.weight)
    {l : Fin L} (hb : ∀ m : Fin L, m < l → f.bias m = f'.bias m)
    (s : ActivationPattern n) :
    f.subjLayerBias s l.castSucc = f'.subjLayerBias s l.castSucc :=
  subjLayerBias_congr_lt hw (fun m hm ↦ hb m (Fin.castSucc_lt_castSucc_iff.mp hm)) s

/-- Subjective layer bias at `k` depends only on activations at layers strictly below `k`. -/
theorem subjLayerBias_congr_pattern_lt (f : ReLUNetwork n) {s s' : ActivationPattern n}
    {k : Fin (L + 1)} (h : ∀ m : Fin L, m.castSucc < k → s m = s' m) :
    f.subjLayerBias s k = f.subjLayerBias s' k := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [subjLayerBias_succ, subjLayerBias_succ, h l Fin.castSucc_lt_succ,
      ih fun m hm ↦ h m (hm.trans Fin.castSucc_lt_succ)]

/-! ### Continuity of Objective and Subjective Maps -/

/-- Every hidden layer output `x ↦ f.layerOut x k` is continuous. -/
theorem continuous_layerOut (f : ReLUNetwork n) (k : Fin (L + 1)) :
    Continuous (fun x ↦ f.layerOut x k) := by
  induction k using Fin.induction with
  | zero =>
    simpa only [layerOut_zero] using PiLp.continuous_ofLp 2 (fun _ : Fin (n 0) ↦ ℝ)
  | succ l ih =>
    simp only [layerOut_succ]
    refine continuous_pi fun j ↦ Continuous.max ?_ continuous_const
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
      ((continuous_apply c).comp ih)).add continuous_const

/-- The objective ReLU argument map `x ↦ f.reluArgs x l` at layer `l` is continuous. -/
theorem continuous_reluArgs (f : ReLUNetwork n) (l : Fin L) :
    Continuous (fun x ↦ f.reluArgs x l) := by
  refine continuous_pi fun j ↦ ?_
  simp only [reluArgs, Pi.add_apply, Matrix.mulVec, dotProduct]
  exact (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
    ((continuous_apply c).comp (f.continuous_layerOut l.castSucc))).add continuous_const

/-- Each coordinate `x ↦ f.reluArgs x l j` is continuous. -/
theorem continuous_reluArgs_coord (f : ReLUNetwork n) (l : Fin L) (j : Fin (n l.succ)) :
    Continuous (fun x ↦ f.reluArgs x l j) :=
  (continuous_apply j).comp (f.continuous_reluArgs l)

/-- The realized function `f.eval : ℝ^{n₀} → ℝ` of every ReLU network is continuous. -/
theorem continuous_eval (f : ReLUNetwork n) : Continuous f.eval := by
  change Continuous (fun x ↦ f.outWeight ⬝ᵥ f.layerOut x (Fin.last L) + f.outBias)
  simp only [dotProduct]
  exact (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
    ((continuous_apply c).comp (f.continuous_layerOut (Fin.last L)))).add continuous_const

/-- Every subjective layer output `x ↦ f.subjLayerOut s x k` is continuous. -/
theorem continuous_subjLayerOut (f : ReLUNetwork n) (s : ActivationPattern n)
    (k : Fin (L + 1)) : Continuous (fun x ↦ f.subjLayerOut s x k) := by
  refine continuous_pi fun j ↦ ?_
  simp only [subjLayerOut_eq_mulVec_add, Pi.add_apply, Matrix.mulVec, dotProduct]
  exact (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
    ((continuous_apply c).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (n 0) ↦ ℝ)))).add
    continuous_const

/-- Each coordinate `x ↦ f.subjReluArgs s x l j` is continuous. -/
theorem continuous_subjReluArgs_coord (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) : Continuous (fun x ↦ f.subjReluArgs s x l j) := by
  simp_rw [subjReluArgs_eq_inner_add]
  exact (continuous_id.inner continuous_const).add continuous_const

/-- The subjective ReLU argument map `x ↦ f.subjReluArgs s x l` at layer `l` is continuous. -/
theorem continuous_subjReluArgs (f : ReLUNetwork n) (s : ActivationPattern n) (l : Fin L) :
    Continuous (fun x ↦ f.subjReluArgs s x l) :=
  continuous_pi fun j ↦ f.continuous_subjReluArgs_coord s l j

/-- The subjective affine network `f.subjEval s : ℝ^{n₀} → ℝ` is continuous. -/
theorem continuous_subjEval (f : ReLUNetwork n) (s : ActivationPattern n) :
    Continuous (f.subjEval s) := by
  change Continuous (fun x ↦ f.subjEval s x)
  simp_rw [subjEval_eq_inner_add]
  exact (continuous_id.inner continuous_const).add continuous_const

end ReLUNetwork

/-! ### Compatibility, Stability, and Convex Partition -/

/-- A hyperplane pattern `h` and an activation pattern `s` are compatible if
`0 ≤ h_{l,j} * (s_{l,j} - 1 / 2)` for every hidden neuron `(l, j)`. -/
def IsCompatible {L : ℕ} {n : Fin (L + 1) → ℕ}
    (h : HyperplanePattern n) (s : ActivationPattern n) : Prop :=
  ∀ (l : Fin L) (j : Fin (n l.succ)), 0 ≤ ((h l j : ℤ) : ℝ) * (actVal (s l j) - 1 / 2)

/-- Definitional unfolding lemma for `IsCompatible`. -/
theorem isCompatible_def {L : ℕ} {n : Fin (L + 1) → ℕ}
    (h : HyperplanePattern n) (s : ActivationPattern n) :
    IsCompatible h s ↔
      ∀ (l : Fin L) (j : Fin (n l.succ)), 0 ≤ ((h l j : ℤ) : ℝ) * (actVal (s l j) - 1 / 2) := by
  exact Iff.rfl

/-- Characterization of `IsCompatible` by its defining coordinatewise inequalities. -/
@[simp, grind =]
theorem isCompatible_iff {L : ℕ} {n : Fin (L + 1) → ℕ}
    (h : HyperplanePattern n) (s : ActivationPattern n) :
    IsCompatible h s ↔
      ∀ (l : Fin L) (j : Fin (n l.succ)), 0 ≤ ((h l j : ℤ) : ℝ) * (actVal (s l j) - 1 / 2) := by
  exact Iff.rfl

/-- Case-split characterization of pattern compatibility. -/
theorem isCompatible_iff_cases {L : ℕ} {n : Fin (L + 1) → ℕ}
    (h : HyperplanePattern n) (s : ActivationPattern n) :
    IsCompatible h s ↔
      ∀ (l : Fin L) (j : Fin (n l.succ)),
        (s l j = true → h l j ≠ -1) ∧ (s l j = false → h l j ≠ 1) := by
  simp only [isCompatible_iff, sign_mul_actVal_sub_half_nonneg_iff_cases]

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- The set `S^C(x)` of activation patterns compatible with the objective hyperplane pattern
`H(x)`. -/
noncomputable def compatiblePatterns (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    Set (ActivationPattern n) :=
  {s | IsCompatible (f.hyperplanePattern x) s}

/-- Definitional unfolding lemma for `ReLUNetwork.compatiblePatterns`. -/
theorem compatiblePatterns_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.compatiblePatterns x = {s | IsCompatible (f.hyperplanePattern x) s} := by rfl

/-- Membership characterization for `ReLUNetwork.compatiblePatterns`. -/
@[simp, grind =]
theorem mem_compatiblePatterns_iff (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (s : ActivationPattern n) :
    s ∈ f.compatiblePatterns x ↔ IsCompatible (f.hyperplanePattern x) s := by
  exact Iff.rfl

/-- The set `S̃^C(x)` of activation patterns compatible with their own subjective hyperplane
pattern `H̃_s(x)`. -/
noncomputable def subjCompatiblePatterns (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    Set (ActivationPattern n) :=
  {s | IsCompatible (f.subjHyperplanePattern s x) s}

/-- Definitional unfolding lemma for `ReLUNetwork.subjCompatiblePatterns`. -/
theorem subjCompatiblePatterns_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.subjCompatiblePatterns x = {s | IsCompatible (f.subjHyperplanePattern s x) s} := by rfl

/-- Membership characterization for `ReLUNetwork.subjCompatiblePatterns`. -/
@[simp, grind =]
theorem mem_subjCompatiblePatterns_iff (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (s : ActivationPattern n) :
    s ∈ f.subjCompatiblePatterns x ↔ IsCompatible (f.subjHyperplanePattern s x) s := by
  exact Iff.rfl

/-- The closed affine region `R_s = {x ∈ ℝ^{n₀} | s ∈ S^C(x)}` for activation pattern `s`. -/
noncomputable def affineRegion (f : ReLUNetwork n) (s : ActivationPattern n) :
    Set (EuclideanSpace ℝ (Fin (n 0))) :=
  {x | s ∈ f.compatiblePatterns x}

/-- Definitional unfolding lemma for `ReLUNetwork.affineRegion`. -/
theorem affineRegion_def (f : ReLUNetwork n) (s : ActivationPattern n) :
    f.affineRegion s = {x | s ∈ f.compatiblePatterns x} := by rfl

/-- Membership characterization for `ReLUNetwork.affineRegion`. -/
@[simp, grind =]
theorem mem_affineRegion_iff (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    x ∈ f.affineRegion s ↔ s ∈ f.compatiblePatterns x := by
  exact Iff.rfl

/-- The objective activation pattern `S(x)` is always compatible with `x`. -/
theorem activationPattern_mem_compatiblePatterns (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.activationPattern x ∈ f.compatiblePatterns x := by
  rw [mem_compatiblePatterns_iff, isCompatible_iff_cases]
  intro l j
  refine ⟨fun ht hneg ↦ ?_, fun hf hpos ↦ ?_⟩
  · have hpos : 0 < f.reluArgs x l j := (f.activationPattern_eq_true_iff x l j).mp ht
    have hlt : f.reluArgs x l j < 0 := sign_eq_neg_one_iff.mp hneg
    linarith
  · have hle : f.reluArgs x l j ≤ 0 := (f.activationPattern_eq_false_iff x l j).mp hf
    have hgt : 0 < f.reluArgs x l j := sign_eq_one_iff.mp hpos
    linarith

/-- If `s ∈ S^C(x)`, then the objective and subjective layer outputs coincide at every layer. -/
theorem layerOut_eq_subjLayerOut_of_mem (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) (k : Fin (L + 1)) :
    f.layerOut x k = f.subjLayerOut s x k := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih =>
    funext j
    rw [layerOut_succ_eq_max_reluArgs, subjLayerOut_succ_eq_actDiag_subjReluArgs, actDiag_mulVec]
    have harg : f.reluArgs x l j = f.subjReluArgs s x l j := by simp [reluArgs, subjReluArgs, ih]
    rw [← harg]
    exact (actVal_mul_eq_max_of_compat (hs l j)).symm

/-- If `s ∈ S̃^C(x)`, then the objective and subjective layer outputs coincide at every layer. -/
theorem layerOut_eq_subjLayerOut_of_mem_subj (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.subjCompatiblePatterns x) (k : Fin (L + 1)) :
    f.layerOut x k = f.subjLayerOut s x k := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih =>
    funext j
    rw [layerOut_succ_eq_max_reluArgs, subjLayerOut_succ_eq_actDiag_subjReluArgs, actDiag_mulVec]
    have harg : f.reluArgs x l j = f.subjReluArgs s x l j := by simp [reluArgs, subjReluArgs, ih]
    rw [harg]
    exact (actVal_mul_eq_max_of_compat (hs l j)).symm

/-- Stability of ReLU arguments for objective-compatible patterns: `s ∈ S^C(x) → A(x) = Ã_s(x)`. -/
theorem reluArgs_eq_subjReluArgs_of_mem (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) :
    f.reluArgs x = f.subjReluArgs s x := by
  funext l
  simp [reluArgs, subjReluArgs, f.layerOut_eq_subjLayerOut_of_mem hs l.castSucc]

/-- Stability of ReLU arguments for subjective-compatible patterns:
`s ∈ S̃^C(x) → A(x) = Ã_s(x)`. -/
theorem reluArgs_eq_subjReluArgs_of_mem_subj (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.subjCompatiblePatterns x) :
    f.reluArgs x = f.subjReluArgs s x := by
  funext l
  simp [reluArgs, subjReluArgs, f.layerOut_eq_subjLayerOut_of_mem_subj hs l.castSucc]

/-- Stability of hyperplane patterns: if `s ∈ S^C(x)`, then `H(x) = H̃_s(x)`. -/
theorem hyperplanePattern_eq_subjHyperplanePattern_of_mem (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) :
    f.hyperplanePattern x = f.subjHyperplanePattern s x := by
  funext l j
  have h := congrFun (congrFun (f.reluArgs_eq_subjReluArgs_of_mem hs) l) j
  simp [hyperplanePattern, subjHyperplanePattern, h]

/-- Objective and subjective compatibility sets coincide: `S^C(x) = S̃^C(x)`. -/
theorem compatiblePatterns_eq_subjCompatiblePatterns (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.compatiblePatterns x = f.subjCompatiblePatterns x := by
  ext s
  constructor
  · intro hs
    have hH := f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hs
    rw [mem_compatiblePatterns_iff] at hs
    rw [mem_subjCompatiblePatterns_iff, ← hH]
    exact hs
  · intro hs
    have hA := f.reluArgs_eq_subjReluArgs_of_mem_subj hs
    have hH : f.hyperplanePattern x = f.subjHyperplanePattern s x := by
      funext l j
      simp [hyperplanePattern, subjHyperplanePattern, congrFun (congrFun hA l) j]
    rw [mem_subjCompatiblePatterns_iff] at hs
    rw [mem_compatiblePatterns_iff, hH]
    exact hs

/-- Stability of the network value: if `s ∈ S^C(x)`, then `f̃_s(x) = f(x)`. -/
theorem subjEval_eq_eval_of_mem (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) :
    f.subjEval s x = f.eval x := by
  simp [subjEval, eval, f.layerOut_eq_subjLayerOut_of_mem hs (Fin.last L)]

/-- Every input evaluation agrees with the subjective evaluation at its own activation pattern. -/
theorem eval_eq_subjEval_activationPattern (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.eval x = f.subjEval (f.activationPattern x) x :=
  (f.subjEval_eq_eval_of_mem (f.activationPattern_mem_compatiblePatterns x)).symm

/-- Stability of the constant-hyperplane-pattern level set:
for `s ∈ S^C(x)`, `{y | H(y) = H(x)} = {y | H̃_s(y) = H̃_s(x)}`. -/
theorem hyperplanePattern_eq_set_eq_subj (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) :
    {y | f.hyperplanePattern y = f.hyperplanePattern x} =
      {y | f.subjHyperplanePattern s y = f.subjHyperplanePattern s x} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  have hHx := f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hs
  constructor
  · intro hy
    have hsy : s ∈ f.compatiblePatterns y := by
      rw [mem_compatiblePatterns_iff, hy]
      exact hs
    rw [← f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hsy, ← hHx, hy]
  · intro hy
    have hsx : s ∈ f.subjCompatiblePatterns x := by
      rwa [← f.compatiblePatterns_eq_subjCompatiblePatterns]
    have hsy_subj : s ∈ f.subjCompatiblePatterns y := by
      rw [mem_subjCompatiblePatterns_iff, hy]
      exact hsx
    have hsy : s ∈ f.compatiblePatterns y := by
      rwa [f.compatiblePatterns_eq_subjCompatiblePatterns]
    rw [f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hsy, hy, ← hHx]

/-- Characterization of compatibility purely via subjective ReLU arguments:
`s ∈ S^C(x)` iff `0 ≤ Ã_s(x)_{l,j} * (actVal (s l j) - 1 / 2)` for all `(l, j)`. -/
theorem mem_compatiblePatterns_iff_subjReluArgs (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n) :
    s ∈ f.compatiblePatterns x ↔
      ∀ (l : Fin L) (j : Fin (n l.succ)),
        0 ≤ f.subjReluArgs s x l j * (actVal (s l j) - 1 / 2) := by
  rw [f.compatiblePatterns_eq_subjCompatiblePatterns, mem_subjCompatiblePatterns_iff,
    isCompatible_iff]
  simp only [subjHyperplanePattern_apply, sign_mul_actVal_sub_half_nonneg_iff]

/-- Case characterization of compatibility via subjective ReLU arguments. -/
theorem mem_compatiblePatterns_iff_cases (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n) :
    s ∈ f.compatiblePatterns x ↔
      ∀ (l : Fin L) (j : Fin (n l.succ)),
        (s l j = true → 0 ≤ f.subjReluArgs s x l j) ∧
        (s l j = false → f.subjReluArgs s x l j ≤ 0) := by
  rw [f.mem_compatiblePatterns_iff_subjReluArgs]
  simp only [mul_actVal_sub_half_nonneg_iff_cases]

/-- Characterization of the activation pattern `S(x) = s` via subjective ReLU arguments. -/
theorem activationPattern_eq_iff_subjReluArgs (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n) :
    f.activationPattern x = s ↔
      ∀ (l : Fin L) (j : Fin (n l.succ)),
        (s l j = true → 0 < f.subjReluArgs s x l j) ∧
        (s l j = false → f.subjReluArgs s x l j ≤ 0) := by
  constructor
  · intro hxs
    have hs : s ∈ f.compatiblePatterns x := hxs ▸ f.activationPattern_mem_compatiblePatterns x
    have hA := f.reluArgs_eq_subjReluArgs_of_mem hs
    intro l j
    have hlj : f.activationPattern x l j = s l j := congrFun (congrFun hxs l) j
    have hAlj : f.reluArgs x l j = f.subjReluArgs s x l j := congrFun (congrFun hA l) j
    rw [← hAlj]
    exact ⟨fun ht ↦ (f.activationPattern_eq_true_iff x l j).mp (hlj.trans ht),
      fun hf ↦ (f.activationPattern_eq_false_iff x l j).mp (hlj.trans hf)⟩
  · intro h
    have hs : s ∈ f.compatiblePatterns x := by
      rw [f.mem_compatiblePatterns_iff_cases]
      exact fun l j ↦ ⟨fun ht ↦ ((h l j).1 ht).le, (h l j).2⟩
    have hA := f.reluArgs_eq_subjReluArgs_of_mem hs
    funext l j
    have hAlj : f.reluArgs x l j = f.subjReluArgs s x l j := congrFun (congrFun hA l) j
    cases hs_val : s l j
    · exact (f.activationPattern_eq_false_iff x l j).mpr (hAlj.symm ▸ (h l j).2 hs_val)
    · exact (f.activationPattern_eq_true_iff x l j).mpr (hAlj.symm ▸ (h l j).1 hs_val)

/-- Every activation region `{x | S(x) = s}` is convex. -/
theorem convex_activationRegion (f : ReLUNetwork n) (s : ActivationPattern n) :
    Convex ℝ {x | f.activationPattern x = s} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, f.activationPattern_eq_iff_subjReluArgs] at hx hy ⊢
  intro l j
  rw [f.subjReluArgs_combo s hab x y l j]
  refine ⟨fun ht ↦ ?_, fun hf ↦ by nlinarith [(hx l j).2 hf, (hy l j).2 hf]⟩
  have h1 := (hx l j).1 ht
  have h2 := (hy l j).1 ht
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_eq : b = 1 := by linarith
    rw [hb_eq]; linarith
  · nlinarith

/-- Every closed affine region `R_s = {x | s ∈ S^C(x)}` is convex. -/
theorem convex_affineRegion (f : ReLUNetwork n) (s : ActivationPattern n) :
    Convex ℝ (f.affineRegion s) := by
  intro x hx y hy a b ha hb hab
  rw [mem_affineRegion_iff, f.mem_compatiblePatterns_iff_cases] at hx hy ⊢
  intro l j
  rw [f.subjReluArgs_combo s hab x y l j]
  exact ⟨fun ht ↦ by nlinarith [(hx l j).1 ht, (hy l j).1 ht],
    fun hf ↦ by nlinarith [(hx l j).2 hf, (hy l j).2 hf]⟩

/-- Every affine region `R_s = {x | s ∈ S^C(x)}` is closed in `ℝ^{n₀}`. -/
theorem isClosed_affineRegion (f : ReLUNetwork n) (s : ActivationPattern n) :
    IsClosed (f.affineRegion s) := by
  have heq : f.affineRegion s =
      ⋂ (l : Fin L) (j : Fin (n l.succ)),
        {x | 0 ≤ f.subjReluArgs s x l j * (actVal (s l j) - 1 / 2)} := by
    ext x
    simp [f.mem_compatiblePatterns_iff_subjReluArgs]
  rw [heq]
  exact isClosed_iInter fun l ↦ isClosed_iInter fun j ↦
    isClosed_le continuous_const ((f.continuous_subjReluArgs_coord s l j).mul continuous_const)

/-- The input space `ℝ^{n₀}` is partitioned into pairwise disjoint convex activation regions
`{x | S(x) = s}` indexed by `s ∈ S_f`, on each of which `f` is given by the affine map
`x ↦ ⟨x, ∇_s⟩ + subjBias s`. -/
theorem piecewise_affine_partition (f : ReLUNetwork n) :
    f.attainedActivationPatterns.PairwiseDisjoint (fun s ↦ {x | f.activationPattern x = s}) ∧
    (⋃ s ∈ f.attainedActivationPatterns, {x | f.activationPattern x = s}) = Set.univ ∧
    (∀ s ∈ f.attainedActivationPatterns, Convex ℝ {x | f.activationPattern x = s}) ∧
    (∀ s ∈ f.attainedActivationPatterns, ∀ x ∈ {x | f.activationPattern x = s},
      f.eval x = inner ℝ x (f.gradient s) + f.subjBias s) := by
  refine ⟨?_, ?_, fun s _ ↦ f.convex_activationRegion s, ?_⟩
  · intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨f.activationPattern x, ⟨x, rfl⟩, rfl⟩
  · intro s _ x hx
    rw [Set.mem_ofPred_eq] at hx
    rw [f.eval_eq_subjEval_activationPattern, hx, f.subjEval_eq_inner_add]

/-- Indicator-sum piecewise-affine representation of a feed-forward ReLU neural network over its
activation partition. -/
theorem eval_eq_sum_indicator (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.eval x =
      ∑ s : ActivationPattern n,
        Set.indicator {y | f.activationPattern y = s}
          (fun y ↦ inner ℝ y (f.gradient s) + f.subjBias s) x := by
  rw [Finset.sum_eq_single (f.activationPattern x)]
  · have hmem : x ∈ {y | f.activationPattern y = f.activationPattern x} := rfl
    rw [Set.indicator_of_mem hmem, f.eval_eq_subjEval_activationPattern, f.subjEval_eq_inner_add]
  · intro s _ hne
    exact Set.indicator_of_notMem (fun hx : f.activationPattern x = s ↦ hne hx.symm) _
  · intro h
    exact absurd (Finset.mem_univ _) h

end ReLUNetwork

/-! ### Two-Hidden-Layer Activation-Pattern Example -/

/-- The two-hidden-layer ReLU network of architecture `(2, 2, 1, 1)` with
`W₁ = [[1, -1], [1, 1]]`, `b₁ = 0`, `W₂ = [[1, 1]]`, `b₂ = [-1]`, `W₃ = [1]`, `b₃ = 0`. -/
def exampleActivationNet : ReLUNetwork ![2, 2, 1] where
  weight
    | ⟨0, _⟩ => !![1, -1; 1, 1]
    | ⟨1, _⟩ => !![1, 1]
  bias
    | ⟨0, _⟩ => ![0, 0]
    | ⟨1, _⟩ => ![-1]
  outWeight := ![1]
  outBias := 0

/-- The single unattained activation pattern `((false, false), true)` of `exampleActivationNet`. -/
def exampleForbiddenPattern : ActivationPattern ![2, 2, 1]
  | ⟨0, _⟩ => ![false, false]
  | ⟨1, _⟩ => ![true]

/-- Explicit formulas for the ReLU arguments of `exampleActivationNet`. -/
theorem exampleActivationNet_reluArgs (x : EuclideanSpace ℝ (Fin 2)) :
    exampleActivationNet.reluArgs x 0 (0 : Fin 2) = x.ofLp 0 - x.ofLp 1 ∧
    exampleActivationNet.reluArgs x 0 (1 : Fin 2) = x.ofLp 0 + x.ofLp 1 ∧
    exampleActivationNet.reluArgs x 1 (0 : Fin 1) =
      max (x.ofLp 0 - x.ofLp 1) 0 + max (x.ofLp 0 + x.ofLp 1) 0 - 1 := by
  have h00 : exampleActivationNet.reluArgs x 0 (0 : Fin 2) = x.ofLp 0 - x.ofLp 1 := by
    change (!![(1 : ℝ), -1; 1, 1] *ᵥ x.ofLp + ![(0 : ℝ), 0]) (0 : Fin 2) = x.ofLp 0 - x.ofLp 1
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have h01 : exampleActivationNet.reluArgs x 0 (1 : Fin 2) = x.ofLp 0 + x.ofLp 1 := by
    change (!![(1 : ℝ), -1; 1, 1] *ᵥ x.ofLp + ![(0 : ℝ), 0]) (1 : Fin 2) = x.ofLp 0 + x.ofLp 1
    simp [dotProduct, Fin.sum_univ_two]
  have h10 : exampleActivationNet.reluArgs x 1 (0 : Fin 1) =
      max (x.ofLp 0 - x.ofLp 1) 0 + max (x.ofLp 0 + x.ofLp 1) 0 - 1 := by
    have hlayer0 : exampleActivationNet.layerOut x (1 : Fin 3) (0 : Fin 2) =
        max (x.ofLp 0 - x.ofLp 1) 0 := by
      simpa [h00] using exampleActivationNet.layerOut_succ_eq_max_reluArgs x 0 (0 : Fin 2)
    have hlayer1 : exampleActivationNet.layerOut x (1 : Fin 3) (1 : Fin 2) =
        max (x.ofLp 0 + x.ofLp 1) 0 := by
      simpa [h01] using exampleActivationNet.layerOut_succ_eq_max_reluArgs x 0 (1 : Fin 2)
    change (!![(1 : ℝ), 1] *ᵥ exampleActivationNet.layerOut x (1 : Fin 3) + ![(-1 : ℝ)])
      (0 : Fin 1) = _
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hlayer0, hlayer1]
    simp [Matrix.of_apply]
    ring
  exact ⟨h00, h01, h10⟩

/-- Helper lemma matching an `ActivationPattern ![2, 2, 1]` by its three coordinates. -/
private theorem activationPattern_example_eq_iff (s t : ActivationPattern ![2, 2, 1]) :
    s = t ↔ s 0 (0 : Fin 2) = t 0 (0 : Fin 2) ∧
      s 0 (1 : Fin 2) = t 0 (1 : Fin 2) ∧ s 1 (0 : Fin 1) = t 1 (0 : Fin 1) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h00, h01, h10⟩
    funext l j
    fin_cases l <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10

/-- Helper showing that `(x₀, x₁)` witnesses attainment of a pattern matching its three signs. -/
private theorem exampleActivationNet_attained_by (s : ActivationPattern ![2, 2, 1])
    (x₀ x₁ : ℝ)
    (h0 : decide (0 < x₀ - x₁) = s 0 (0 : Fin 2))
    (h1 : decide (0 < x₀ + x₁) = s 0 (1 : Fin 2))
    (h2 : decide (0 < max (x₀ - x₁) 0 + max (x₀ + x₁) 0 - 1) = s 1 (0 : Fin 1)) :
    ∃ x, exampleActivationNet.activationPattern x = s := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]
  refine ⟨x, ?_⟩
  obtain ⟨r00, r01, r10⟩ := exampleActivationNet_reluArgs x
  rw [activationPattern_example_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · change decide (0 < exampleActivationNet.reluArgs x 0 (0 : Fin 2)) = s 0 (0 : Fin 2)
    rw [r00]
    simpa [x] using h0
  · change decide (0 < exampleActivationNet.reluArgs x 0 (1 : Fin 2)) = s 0 (1 : Fin 2)
    rw [r01]
    simpa [x] using h1
  · change decide (0 < exampleActivationNet.reluArgs x 1 (0 : Fin 1)) = s 1 (0 : Fin 1)
    rw [r10]
    simpa [x] using h2

/-- The attained activation patterns of `exampleActivationNet` are precisely all patterns other
than `exampleForbiddenPattern`. -/
theorem exampleActivationNet_attainedActivationPatterns :
    exampleActivationNet.attainedActivationPatterns = {exampleForbiddenPattern}ᶜ := by
  ext s
  simp only [ReLUNetwork.mem_attainedActivationPatterns_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩ hEq
    obtain ⟨h00, h01, h10⟩ := exampleActivationNet_reluArgs x
    have hc := (activationPattern_example_eq_iff _ _).mp hEq
    have hle0 : x.ofLp (0 : Fin 2) - x.ofLp (1 : Fin 2) ≤ 0 := by
      have := (exampleActivationNet.activationPattern_eq_false_iff x 0 (0 : Fin 2)).mp hc.1
      linarith
    have hle1 : x.ofLp (0 : Fin 2) + x.ofLp (1 : Fin 2) ≤ 0 := by
      have := (exampleActivationNet.activationPattern_eq_false_iff x 0 (1 : Fin 2)).mp hc.2.1
      linarith
    have hgt : 0 < max (x.ofLp (0 : Fin 2) - x.ofLp (1 : Fin 2)) 0 +
        max (x.ofLp (0 : Fin 2) + x.ofLp (1 : Fin 2)) 0 - 1 := by
      have := (exampleActivationNet.activationPattern_eq_true_iff x 1 (0 : Fin 1)).mp hc.2.2
      linarith
    rw [max_eq_right hle0, max_eq_right hle1] at hgt
    linarith
  · intro hne
    have hforb : s 0 (0 : Fin 2) = false ∧ s 0 (1 : Fin 2) = false ∧
        s 1 (0 : Fin 1) = true → False := fun h ↦
      hne ((activationPattern_example_eq_iff s exampleForbiddenPattern).mpr ⟨h.1, h.2.1, h.2.2⟩)
    cases h00 : s 0 (0 : Fin 2) <;> cases h01 : s 0 (1 : Fin 2) <;> cases h10 : s 1 (0 : Fin 1)
    · exact exampleActivationNet_attained_by s 0 0 (by norm_num [h00]) (by norm_num [h01])
        (by norm_num [h10])
    · exact False.elim (hforb ⟨h00, h01, h10⟩)
    · exact exampleActivationNet_attained_by s 0 ((1 : ℝ) / 2) (by norm_num [h00])
        (by norm_num [h01]) (by norm_num [h10])
    · exact exampleActivationNet_attained_by s 0 2 (by norm_num [h00]) (by norm_num [h01])
        (by norm_num [h10])
    · exact exampleActivationNet_attained_by s 0 (-((1 : ℝ) / 2)) (by norm_num [h00])
        (by norm_num [h01]) (by norm_num [h10])
    · exact exampleActivationNet_attained_by s 0 (-2) (by norm_num [h00]) (by norm_num [h01])
        (by norm_num [h10])
    · exact exampleActivationNet_attained_by s ((1 : ℝ) / 4) 0 (by norm_num [h00])
        (by norm_num [h01]) (by norm_num [h10])
    · exact exampleActivationNet_attained_by s 1 0 (by norm_num [h00]) (by norm_num [h01])
        (by norm_num [h10])

/-- The two-hidden-layer example partitions `ℝ²` into `7` attained activation regions. -/
theorem exampleActivationNet_card_attained :
    exampleActivationNet.attainedActivationPatterns.ncard = 7 := by
  rw [exampleActivationNet_attainedActivationPatterns]
  have hcard : Fintype.card (ActivationPattern ![2, 2, 1]) = 8 := by
    simp [ActivationPattern, Fin.prod_univ_two]
  rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
    Set.ncard_univ, Nat.card_eq_fintype_card, hcard]

end Papers.arxiv_2011_14895
