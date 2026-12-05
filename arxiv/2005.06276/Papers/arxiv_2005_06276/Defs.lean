/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Peng, Weiyu Li, Qing Ling,
   "Byzantine-Robust Decentralized Stochastic Optimization over Static and Time-Varying
   Networks", arXiv:2005.06276, https://arxiv.org/abs/2005.06276. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for Byzantine-Robust Decentralized Stochastic Optimization

Shared definitions and basic API for the static and time-varying Byzantine-robust decentralized
stochastic optimization problems of Peng, Li, and Ling (`arXiv:2005.06276`).

## Main declarations

* `regNeighbors`, `byzNeighbors`, `OrientedEdge`, `avgGraph`: regular/Byzantine neighborhood sets,
  oriented reliable edges (`i < j`), and the average graph $(\mathcal{R}, \bar{\mathcal{E}}_R)$.
* `stackModel`, `l1Norm`, `lInfNorm`, `IsScalarSign`, `IsSignVec`, `oddSignVec`: stacked consensus
  vectors, $\ell_1$/$\ell_\infty$ norms on `EuclideanSpace ℝ (Fin p)`, element-wise sign
  subgradients of $\|\cdot\|_1$, and the canonical odd sign vector.
* `localExpectedLoss`, `localObj`, `globalObj`, `staticPenalizedObj`, `weightedPenalizedObj`:
  the Byzantine-free objective (Eq. (1)), static TV-penalized objective (Eq. (3)), and
  time-varying average TV-penalized objective (Eq. (7)).
* `weightedIncidenceMatrix`, `incidenceMatrix`, `minPosSingularValue`, `staticLambda0`,
  `weightedLambda0`: oriented node-edge incidence matrices, minimum positive singular value
  $\tilde{\sigma}_{\min}$, and critical penalty thresholds $\lambda_0$.
* `stepAlphaUnder`, `stepEta`, `stepSize`, `staticDelta0`, `staticDelta2`, `convergenceDelta1`,
  `timeVaryingDelta4`, `timeVaryingDelta6`: step-size schedules and convergence neighborhood
  constants for Theorems 2–3 and 5–6.
* `empEdgeFreq`, `liminfEdgeFreq`, `IsEmpiricalGraphLimit`: time-varying edge appearance
  frequencies and empirical graph distribution convergence (Assumption 2).

## Source correspondence

From `desto-journal-submitted-revised-1013-black.tex` (`arXiv:2005.06276`, updated 2020-12-17):

* Section 2.1: Eq. (1), Eq. (3), `sign`, Algorithms 1–2.
* Section 2.2: `empEdgeFreq`, `liminfEdgeFreq`, `avgGraph`, `IsEmpiricalGraphLimit`
  (Assumption 2), Eq. (7).
* Section 3: `incidenceMatrix`, `weightedIncidenceMatrix`, `minPosSingularValue`, `staticLambda0`,
  `weightedLambda0`, step-size rules, and $\Delta_0$–$\Delta_6$.

## Formalization notes

None in definitions; see `README.md` (`## Formalization Notes`) for the sign-antisymmetry note on
Theorem 2 and Theorem 3.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2005_06276

/-! ### Graphs, neighborhoods, oriented edges, and average network -/

section Graphs

variable {V : Type*}

/-- Regular neighbors of a regular agent `i` in an undirected graph `G`. -/
def regNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (i : {v : V // v ∈ R}) : Finset {v : V // v ∈ R} :=
  Finset.univ.filter fun j ↦ G.Adj i.1 j.1

/-- Definition of `regNeighbors`. -/
theorem regNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (i : {v : V // v ∈ R}) :
    regNeighbors G R i = Finset.univ.filter fun j ↦ G.Adj i.1 j.1 := by rfl

/-- Membership characterization for `regNeighbors`. -/
@[simp]
theorem mem_regNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] {R : Finset V}
    {i j : {v : V // v ∈ R}} : j ∈ regNeighbors G R i ↔ G.Adj i.1 j.1 := by
  simp [regNeighbors]

/-- Byzantine neighbors of a regular agent `i` in an undirected graph `G`. -/
def byzNeighbors [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (i : {v : V // v ∈ R}) : Finset {v : V // v ∉ R} :=
  Finset.univ.filter fun j ↦ G.Adj i.1 j.1

/-- Definition of `byzNeighbors`. -/
theorem byzNeighbors_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (i : {v : V // v ∈ R}) :
    byzNeighbors G R i = Finset.univ.filter fun j ↦ G.Adj i.1 j.1 := by rfl

/-- Membership characterization for `byzNeighbors`. -/
@[simp]
theorem mem_byzNeighbors [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : Finset V} {i : {v : V // v ∈ R}} {j : {v : V // v ∉ R}} :
    j ∈ byzNeighbors G R i ↔ G.Adj i.1 j.1 := by
  simp [byzNeighbors]

/-- Oriented edges `e = (i, j)` with `i < j` of an undirected simple graph `H`. -/
abbrev OrientedEdge {α : Type*} [LinearOrder α] (H : SimpleGraph α) : Type _ :=
  {e : α × α // e.1 < e.2 ∧ H.Adj e.1 e.2}

/-- Average undirected graph on a vertex type `α` induced by positive edge frequencies `a`. -/
def avgGraph {α : Type*} (a : α → α → ℝ) : SimpleGraph α where
  Adj i j := i ≠ j ∧ 0 < a i j ∧ 0 < a j i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `avgGraph`. -/
@[simp]
theorem avgGraph_adj {α : Type*} {a : α → α → ℝ} {i j : α} :
    (avgGraph a).Adj i j ↔ i ≠ j ∧ 0 < a i j ∧ 0 < a j i := by rfl

/-- Adjacency characterization for `avgGraph` when the weight function `a` is symmetric. -/
theorem avgGraph_adj_of_symm {α : Type*} {a : α → α → ℝ} (hsym : ∀ i j, a i j = a j i)
    {i j : α} : (avgGraph a).Adj i j ↔ i ≠ j ∧ 0 < a i j := by
  simp [avgGraph_adj, hsym j i]

end Graphs

/-! ### Stacked models, norms, and element-wise sign subgradients -/

section NormsAndSign

/-- Stack a common model `x̃ ∈ ℝ^p` identically across all agents indexed by `α`. -/
def stackModel (α : Type*) {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    PiLp 2 (fun _ : α ↦ EuclideanSpace ℝ (Fin p)) :=
  WithLp.toLp 2 fun _ ↦ x

/-- Definition of `stackModel`. -/
theorem stackModel_def (α : Type*) {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    stackModel α x = WithLp.toLp 2 fun _ ↦ x := by rfl

/-- Coordinate evaluation of `stackModel`. -/
@[simp]
theorem stackModel_apply (α : Type*) {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (i : α) :
    stackModel α x i = x := by rfl

/-- `stackModel` is injective whenever the agent index type is nonempty. -/
theorem stackModel_injective (α : Type*) [Nonempty α] {p : ℕ} :
    Function.Injective (stackModel α (p := p)) := by
  intro x y h
  obtain ⟨i⟩ := ‹Nonempty α›
  simpa using congrArg (fun z ↦ z i) h

/-- Squared Euclidean norm of the difference of two stacked vectors equals the sum of agent-wise
squared Euclidean norms. -/
theorem norm_sq_piLp_eq_sum {α : Type*} [Fintype α] {p : ℕ}
    (x y : PiLp 2 fun _ : α ↦ EuclideanSpace ℝ (Fin p)) :
    ‖x - y‖ ^ 2 = ∑ i : α, ‖x i - y i‖ ^ 2 := by
  simpa [Real.rpow_two] using PiLp.norm_sq_eq_of_L2 (β := fun _ : α ↦ EuclideanSpace ℝ (Fin p))
    (x - y)

/-- Squared Euclidean norm of a vector in `EuclideanSpace ℝ (Fin p)` equals the sum of squared
coordinates. -/
theorem euclidean_norm_sq_eq_sum {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ^ 2 = ∑ c : Fin p, (v c) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  congr 1
  ext c
  simp [Real.norm_eq_abs, sq_abs]

/-- The $\ell_1$ norm `∑ c, |v c|` on `EuclideanSpace ℝ (Fin p)`. -/
def l1Norm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ c : Fin p, |v c|

/-- Definition of `l1Norm`. -/
theorem l1Norm_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    l1Norm v = ∑ c : Fin p, |v c| := by rfl

/-- `l1Norm` is nonnegative. -/
theorem l1Norm_nonneg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1Norm` vanishes at `0`. -/
@[simp]
theorem l1Norm_zero {p : ℕ} : l1Norm (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  simp [l1Norm]

/-- `l1Norm` is even: `l1Norm (-v) = l1Norm v`. -/
@[simp]
theorem l1Norm_neg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm]

/-- `l1Norm` is symmetric on differences: `l1Norm (x - y) = l1Norm (y - x)`. -/
theorem l1Norm_sub_comm {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    l1Norm (x - y) = l1Norm (y - x) := by
  rw [← l1Norm_neg, neg_sub]

/-- `l1Norm` is convex on `Set.univ`. -/
theorem convexOn_l1Norm {p : ℕ} : ConvexOn ℝ Set.univ (l1Norm (p := p)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1Norm, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  calc |(a • x + b • y) c|
      = |a * x c + b * y c| := by simp
    _ ≤ |a * x c| + |b * y c| := abs_add_le _ _
    _ = a * |x c| + b * |y c| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The $\ell_\infty$ norm on `EuclideanSpace ℝ (Fin p)` via Mathlib's sup norm on `Fin p → ℝ`. -/
def lInfNorm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖WithLp.ofLp v‖

/-- Definition of `lInfNorm`. -/
theorem lInfNorm_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    lInfNorm v = ‖WithLp.ofLp v‖ := by rfl

/-- `lInfNorm` is nonnegative. -/
theorem lInfNorm_nonneg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : 0 ≤ lInfNorm v :=
  norm_nonneg _

/-- Every coordinate magnitude is bounded by `lInfNorm`. -/
theorem abs_apply_le_lInfNorm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (c : Fin p) :
    |v c| ≤ lInfNorm v := by
  simpa [lInfNorm, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp v) c

/-- Upper bound criterion for `lInfNorm`. -/
theorem lInfNorm_le_iff {p : ℕ} {v : EuclideanSpace ℝ (Fin p)} {M : ℝ} (hM : 0 ≤ M) :
    lInfNorm v ≤ M ↔ ∀ c : Fin p, |v c| ≤ M := by
  simpa [lInfNorm, Real.norm_eq_abs] using pi_norm_le_iff_of_nonneg hM (x := WithLp.ofLp v)

/-- The $\ell_\infty$ norm is bounded by the Euclidean $\ell_2$ norm. -/
theorem lInfNorm_le_norm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : lInfNorm v ≤ ‖v‖ := by
  rw [lInfNorm_le_iff (norm_nonneg v)]
  intro c
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v c

/-- The Euclidean $\ell_2$ norm is bounded by `√p` times the $\ell_\infty$ norm. -/
theorem norm_le_sqrt_mul_lInfNorm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ≤ Real.sqrt (p : ℝ) * lInfNorm v := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (p : ℝ) * lInfNorm v) ^ 2 := by
    rw [euclidean_norm_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    calc ∑ c : Fin p, (v c) ^ 2
        ≤ ∑ _c : Fin p, (lInfNorm v) ^ 2 := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [← sq_abs (v c)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_lInfNorm v c) 2
      _ = (p : ℝ) * (lInfNorm v) ^ 2 := by simp
  have h_rhs : 0 ≤ Real.sqrt (p : ℝ) * lInfNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (lInfNorm_nonneg v)
  nlinarith [norm_nonneg v, hsq]

/-- Hölder inequality pairing `lInfNorm` and `l1Norm` on `EuclideanSpace ℝ (Fin p)`. -/
theorem inner_le_lInfNorm_mul_l1Norm {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ ≤ lInfNorm u * l1Norm v := by
  rw [PiLp.inner_apply, l1Norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  calc ⟪u c, v c⟫
      = v c * u c := by simp [mul_comm]
    _ ≤ |v c * u c| := le_abs_self _
    _ = |u c| * |v c| := by rw [abs_mul, mul_comm]
    _ ≤ lInfNorm u * |v c| :=
        mul_le_mul_of_nonneg_right (abs_apply_le_lInfNorm u c) (abs_nonneg _)

/-- Scalar subgradient of `|·|` at `t`: equals `1` if `t > 0`, `-1` if `t < 0`, and lies in
`[-1, 1]` if `t = 0`. -/
def IsScalarSign (t s : ℝ) : Prop :=
  (0 < t → s = 1) ∧ (t < 0 → s = -1) ∧ |s| ≤ 1

/-- Definition of `IsScalarSign`. -/
theorem isScalarSign_def (t s : ℝ) :
    IsScalarSign t s = ((0 < t → s = 1) ∧ (t < 0 → s = -1) ∧ |s| ≤ 1) := by rfl

/-- Characterization of `IsScalarSign`. -/
@[simp]
theorem isScalarSign_iff {t s : ℝ} :
    IsScalarSign t s ↔ (0 < t → s = 1) ∧ (t < 0 → s = -1) ∧ |s| ≤ 1 := by rfl

/-- `IsScalarSign t s` is equivalent to `|s| ≤ 1` and `s * t = |t|`. -/
theorem isScalarSign_iff_abs_le_and_mul_eq {t s : ℝ} :
    IsScalarSign t s ↔ |s| ≤ 1 ∧ s * t = |t| := by
  constructor
  · rintro ⟨hpos, hneg, habs⟩
    refine ⟨habs, ?_⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [hneg ht, abs_of_neg ht]; ring
    · simp
    · rw [hpos ht, abs_of_pos ht]; ring
  · rintro ⟨habs, hmul⟩
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, habs⟩
    · rw [abs_of_pos ht] at hmul
      nlinarith
    · rw [abs_of_neg ht] at hmul
      nlinarith

/-- `IsScalarSign t s` characterizes the convex subdifferential of `|·|` at `t`. -/
theorem isScalarSign_iff_subgrad {t s : ℝ} :
    IsScalarSign t s ↔ ∀ y : ℝ, |t| + s * (y - t) ≤ |y| := by
  rw [isScalarSign_iff_abs_le_and_mul_eq]
  constructor
  · rintro ⟨habs, hmul⟩ y
    have hsy : s * y ≤ |y| := by
      calc s * y ≤ |s * y| := le_abs_self _
        _ = |s| * |y| := abs_mul s y
        _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right habs (abs_nonneg y)
        _ = |y| := one_mul _
    linarith
  · intro hsub
    have h1 : |t| + s * (0 - t) ≤ |0| := hsub 0
    have h2 : |t| + s * (2 * t - t) ≤ |2 * t| := hsub (2 * t)
    have h3 : |t| + s * ((t + 1) - t) ≤ |t + 1| := hsub (t + 1)
    have h4 : |t| + s * ((t - 1) - t) ≤ |t - 1| := hsub (t - 1)
    have h2' : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos two_pos]
    have hmul : s * t = |t| := by
      simp only [abs_zero] at h1
      linarith
    have habs : |s| ≤ 1 := by
      rw [abs_le]
      have htri1 : |t + 1| ≤ |t| + 1 := by simpa using abs_add_le t 1
      have htri2 : |t - 1| ≤ |t| + 1 := by
        simpa [sub_eq_add_neg] using abs_add_le t (-1)
      constructor <;> linarith
    exact ⟨habs, hmul⟩

/-- Monotonicity of scalar sign subgradients: `(s₁ - s₂) * (t₁ - t₂) ≥ 0`. -/
theorem scalarSign_monotonicity {t₁ t₂ s₁ s₂ : ℝ}
    (h₁ : IsScalarSign t₁ s₁) (h₂ : IsScalarSign t₂ s₂) :
    0 ≤ (s₁ - s₂) * (t₁ - t₂) := by
  have h12 := (isScalarSign_iff_subgrad.1 h₁) t₂
  have h21 := (isScalarSign_iff_subgrad.1 h₂) t₁
  linarith

/-- Element-wise sign subgradient of `l1Norm` at `v ∈ ℝ^p`. -/
def IsSignVec {p : ℕ} (v s : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ c : Fin p, IsScalarSign (v c) (s c)

/-- Definition of `IsSignVec`. -/
theorem isSignVec_def {p : ℕ} (v s : EuclideanSpace ℝ (Fin p)) :
    IsSignVec v s = ∀ c : Fin p, IsScalarSign (v c) (s c) := by rfl

/-- Characterization of `IsSignVec`. -/
@[simp]
theorem isSignVec_iff {p : ℕ} {v s : EuclideanSpace ℝ (Fin p)} :
    IsSignVec v s ↔ ∀ c : Fin p, IsScalarSign (v c) (s c) := by rfl

/-- Every element-wise sign vector has `lInfNorm s ≤ 1`. -/
theorem IsSignVec.lInfNorm_le_one {p : ℕ} {v s : EuclideanSpace ℝ (Fin p)} (h : IsSignVec v s) :
    lInfNorm s ≤ 1 :=
  (lInfNorm_le_iff zero_le_one).2 fun c ↦ (h c).2.2

/-- Every element-wise sign vector has squared Euclidean norm at most `p`. -/
theorem IsSignVec.norm_sq_le {p : ℕ} {v s : EuclideanSpace ℝ (Fin p)} (h : IsSignVec v s) :
    ‖s‖ ^ 2 ≤ (p : ℝ) := by
  rw [euclidean_norm_sq_eq_sum]
  calc ∑ c : Fin p, (s c) ^ 2
      ≤ ∑ _c : Fin p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [← sq_abs (s c)]
        nlinarith [(h c).2.2, abs_nonneg (s c)]
    _ = (p : ℝ) := by simp

/-- Negation flips `IsSignVec`: `IsSignVec v s → IsSignVec (-v) (-s)`. -/
theorem IsSignVec.neg {p : ℕ} {v s : EuclideanSpace ℝ (Fin p)} (h : IsSignVec v s) :
    IsSignVec (-v) (-s) := by
  intro c
  have hc := h c
  simp only [PiLp.neg_apply, isScalarSign_iff, abs_neg]
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, hc.2.2⟩
  · have := hc.2.1 (by linarith); linarith
  · have := hc.1 (by linarith); linarith

/-- Subgradient characterization of `IsSignVec`. -/
theorem isSignVec_iff_subgrad {p : ℕ} {v s : EuclideanSpace ℝ (Fin p)} :
    IsSignVec v s ↔ ∀ y : EuclideanSpace ℝ (Fin p), l1Norm v + ⟪s, y - v⟫ ≤ l1Norm y := by
  constructor
  · intro hs y
    rw [l1Norm, l1Norm, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hc := (isScalarSign_iff_subgrad.1 (hs c)) (y c)
    simpa [mul_comm] using hc
  · intro hsub c
    rw [isScalarSign_iff_subgrad]
    intro yc
    let y : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j ↦ if j = c then yc else v j
    have hy := hsub y
    rw [l1Norm, l1Norm, PiLp.inner_apply, ← Finset.sum_add_distrib] at hy
    have hsum :
        ∑ j : Fin p, (|v j| + ⟪s j, y j - v j⟫) - ∑ j : Fin p, |y j| =
          (|v c| + s c * (yc - v c)) - |yc| := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single c]
      · simp [y, mul_comm]
      · intro j _ hj
        simp [y, hj]
      · intro hc'
        exact absurd (Finset.mem_univ c) hc'
    simp only [PiLp.sub_apply] at hy
    linarith

/-- Monotonicity of element-wise sign vectors: `⟪s₁ - s₂, v₁ - v₂⟫ ≥ 0`. -/
theorem signVec_monotonicity {p : ℕ} {v₁ v₂ s₁ s₂ : EuclideanSpace ℝ (Fin p)}
    (h₁ : IsSignVec v₁ s₁) (h₂ : IsSignVec v₂ s₂) :
    0 ≤ ⟪s₁ - s₂, v₁ - v₂⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  have hc := scalarSign_monotonicity (h₁ c) (h₂ c)
  simpa [mul_comm] using hc

/-- Canonical odd element-wise sign vector (`Real.sign`, with `sign 0 = 0`). -/
def oddSignVec {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun c ↦ Real.sign (v c)

/-- Definition of `oddSignVec`. -/
theorem oddSignVec_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    oddSignVec v = WithLp.toLp 2 fun c ↦ Real.sign (v c) := by rfl

/-- Coordinate evaluation of `oddSignVec`. -/
@[simp]
theorem oddSignVec_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (c : Fin p) :
    oddSignVec v c = Real.sign (v c) := by rfl

/-- `oddSignVec v` is a valid element-wise sign subgradient at `v`. -/
theorem isSignVec_oddSignVec {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    IsSignVec v (oddSignVec v) := by
  intro c
  refine ⟨fun h ↦ by simp [Real.sign_of_pos h], fun h ↦ by simp [Real.sign_of_neg h], ?_⟩
  rcases lt_trichotomy (v c) 0 with h | h | h
  · simp [Real.sign_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h]

/-- `oddSignVec` is odd: `oddSignVec (-v) = -oddSignVec v`. -/
@[simp]
theorem oddSignVec_neg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    oddSignVec (-v) = -oddSignVec v := by
  ext c
  simp [Real.sign_neg]

/-- Euclidean norm-squared bound for a finite sum of vectors bounded coordinate-wise by `M`. -/
theorem norm_sq_sum_le_card_sq_mul {ι : Type*} {p : ℕ} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin p)) {M : ℝ} (hv : ∀ j ∈ s, lInfNorm (v j) ≤ M) :
    ‖∑ j ∈ s, v j‖ ^ 2 ≤ (s.card : ℝ) ^ 2 * M ^ 2 * (p : ℝ) := by
  rw [euclidean_norm_sq_eq_sum]
  calc ∑ c : Fin p, ((∑ j ∈ s, v j) c) ^ 2
      ≤ ∑ _c : Fin p, ((s.card : ℝ) * M) ^ 2 := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have hsum : |(∑ j ∈ s, v j) c| ≤ (s.card : ℝ) * M := by
          calc |(∑ j ∈ s, v j) c|
              = |∑ j ∈ s, v j c| := by simp
            _ ≤ ∑ j ∈ s, |v j c| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ s, M := Finset.sum_le_sum fun j hj ↦
                (abs_apply_le_lInfNorm (v j) c).trans (hv j hj)
            _ = (s.card : ℝ) * M := by simp
        rw [← sq_abs ((∑ j ∈ s, v j) c)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsum 2
    _ = (s.card : ℝ) ^ 2 * M ^ 2 * (p : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end NormsAndSign

/-! ### Optimization objectives -/

section Objectives

variable {V Ξ : Type*} [MeasurableSpace Ξ]

/-- Local expected empirical loss `𝔼_{ξ ~ D}[F(x, ξ)]` for a single regular agent. -/
def localExpectedLoss {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : Measure Ξ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ ξ, F x ξ ∂D

/-- Definition of `localExpectedLoss`. -/
theorem localExpectedLoss_def {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : Measure Ξ)
    (x : EuclideanSpace ℝ (Fin p)) :
    localExpectedLoss F D x = ∫ ξ, F x ξ ∂D := by rfl

/-- Local composite objective `𝔼_{ξ ~ D}[F(x, ξ)] + f₀(x)` for a single regular agent. -/
def localObj {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  localExpectedLoss F D x + f₀ x

/-- Definition of `localObj`. -/
theorem localObj_def {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    localObj F D f₀ x = localExpectedLoss F D x + f₀ x := by rfl

/-- Byzantine-free decentralized optimization objective (Eq. (1)). -/
def globalObj {p : ℕ} (R : Finset V) (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ x

/-- Definition of `globalObj`. -/
theorem globalObj_def {p : ℕ} (R : Finset V) (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    globalObj R F D f₀ x = ∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ x := by rfl

/-- Static TV-norm penalized objective (Eq. (3)). -/
def staticPenalizedObj {p : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam : ℝ)
    (x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : {v : V // v ∈ R},
    (localObj F (D i) f₀ (x i) + (lam / 2) * ∑ j ∈ regNeighbors G R i, l1Norm (x i - x j))

/-- Definition of `staticPenalizedObj`. -/
theorem staticPenalizedObj_def {p : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam : ℝ)
    (x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)) :
    staticPenalizedObj G R F D f₀ lam x =
      ∑ i : {v : V // v ∈ R},
        (localObj F (D i) f₀ (x i) +
          (lam / 2) * ∑ j ∈ regNeighbors G R i, l1Norm (x i - x j)) := by rfl

/-- Weighted TV-norm penalized objective (Eq. (7)) over the average network `(ℛ, Ē_R)` with edge
weights `a`. -/
def weightedPenalizedObj [LinearOrder V] {p : ℕ}
    (R : Finset V) (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    [DecidableRel (avgGraph a).Adj]
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam : ℝ)
    (x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) +
    lam * ∑ e : OrientedEdge (avgGraph a), a e.1.1 e.1.2 * l1Norm (x e.1.1 - x e.1.2)

/-- Definition of `weightedPenalizedObj`. -/
theorem weightedPenalizedObj_def [LinearOrder V] {p : ℕ}
    (R : Finset V) (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    [DecidableRel (avgGraph a).Adj]
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam : ℝ)
    (x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)) :
    weightedPenalizedObj R a F D f₀ lam x =
      (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : OrientedEdge (avgGraph a), a e.1.1 e.1.2 * l1Norm (x e.1.1 - x e.1.2) := by rfl

/-- Evaluating `staticPenalizedObj` at a consensus vector `stackModel _ x̃` equals `globalObj`. -/
@[simp]
theorem staticPenalizedObj_stackModel {p : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    staticPenalizedObj G R F D f₀ lam (stackModel {v : V // v ∈ R} x) = globalObj R F D f₀ x := by
  simp [staticPenalizedObj, globalObj]

/-- Evaluating `weightedPenalizedObj` at a consensus vector `stackModel _ x̃` equals `globalObj`. -/
@[simp]
theorem weightedPenalizedObj_stackModel [LinearOrder V] {p : ℕ}
    (R : Finset V) (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    [DecidableRel (avgGraph a).Adj]
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    weightedPenalizedObj R a F D f₀ lam (stackModel {v : V // v ∈ R} x) =
      globalObj R F D f₀ x := by
  simp [weightedPenalizedObj, globalObj]

end Objectives

/-! ### Weighted oriented incidence matrices, singular values, and critical thresholds -/

section Incidence

/-- Weighted oriented node-edge incidence matrix of an undirected graph `H` on a linearly ordered
vertex type `α`: for `e = (i, j)` with `i < j`, entry `(i, e)` is `w e` and `(j, e)` is `-w e`. -/
def weightedIncidenceMatrix {α : Type*} [LinearOrder α] (H : SimpleGraph α)
    (w : OrientedEdge H → ℝ) : Matrix α (OrientedEdge H) ℝ :=
  Matrix.of fun i e ↦ if i = e.1.1 then w e else if i = e.1.2 then -(w e) else 0

/-- Entry formula for `weightedIncidenceMatrix`. -/
@[simp]
theorem weightedIncidenceMatrix_apply {α : Type*} [LinearOrder α] (H : SimpleGraph α)
    (w : OrientedEdge H → ℝ) (i : α) (e : OrientedEdge H) :
    weightedIncidenceMatrix H w i e =
      if i = e.1.1 then w e else if i = e.1.2 then -(w e) else 0 := by rfl

/-- Unweighted oriented node-edge incidence matrix of an undirected graph `H` (`w ≡ 1`). -/
def incidenceMatrix {α : Type*} [LinearOrder α] (H : SimpleGraph α) :
    Matrix α (OrientedEdge H) ℝ :=
  weightedIncidenceMatrix H fun _ ↦ 1

/-- Definition of `incidenceMatrix`. -/
theorem incidenceMatrix_def {α : Type*} [LinearOrder α] (H : SimpleGraph α) :
    incidenceMatrix H = weightedIncidenceMatrix H fun _ ↦ 1 := by rfl

/-- Minimum nonzero singular value $\tilde{\sigma}_{\min}(A)$ of a real matrix `A`. -/
def minPosSingularValue {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  sInf {s : ℝ | ∃ k : ℕ, A.toEuclideanLin.singularValues k = s ∧ 0 < s}

/-- Definition of `minPosSingularValue`. -/
theorem minPosSingularValue_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    minPosSingularValue A =
      sInf {s : ℝ | ∃ k : ℕ, A.toEuclideanLin.singularValues k = s ∧ 0 < s} := by rfl

/-- Maximum $\ell_\infty$ norm of a family of vectors in `ℝ^p` indexed by `α`. -/
def maxLInfNorm {α : Type*} [Fintype α] {p : ℕ} (v : α → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ((Finset.univ.sup fun i : α ↦ ‖WithLp.ofLp (v i)‖₊ : NNReal) : ℝ)

/-- Definition of `maxLInfNorm`. -/
theorem maxLInfNorm_def {α : Type*} [Fintype α] {p : ℕ} (v : α → EuclideanSpace ℝ (Fin p)) :
    maxLInfNorm v = ((Finset.univ.sup fun i : α ↦ ‖WithLp.ofLp (v i)‖₊ : NNReal) : ℝ) := by rfl

/-- `maxLInfNorm` is nonnegative. -/
theorem maxLInfNorm_nonneg {α : Type*} [Fintype α] {p : ℕ} (v : α → EuclideanSpace ℝ (Fin p)) :
    0 ≤ maxLInfNorm v :=
  NNReal.coe_nonneg _

/-- Each agent's $\ell_\infty$ norm is bounded by `maxLInfNorm`. -/
theorem lInfNorm_le_maxLInfNorm {α : Type*} [Fintype α] {p : ℕ}
    (v : α → EuclideanSpace ℝ (Fin p)) (i : α) :
    lInfNorm (v i) ≤ maxLInfNorm v := by
  rw [lInfNorm, maxLInfNorm, ← coe_nnNorm]
  exact_mod_cast Finset.le_sup (f := fun j : α ↦ ‖WithLp.ofLp (v j)‖₊) (Finset.mem_univ i)

/-- Critical TV penalty threshold $\lambda_0$ for a weighted graph `(H, w)`. -/
def weightedLambda0 {α : Type*} [Fintype α] [LinearOrder α] {p : ℕ}
    (H : SimpleGraph α) [DecidableRel H.Adj] (w : OrientedEdge H → ℝ)
    (gradAtOpt : α → EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.sqrt (Fintype.card α : ℝ) / minPosSingularValue (weightedIncidenceMatrix H w) *
    maxLInfNorm gradAtOpt

/-- Definition of `weightedLambda0`. -/
theorem weightedLambda0_def {α : Type*} [Fintype α] [LinearOrder α] {p : ℕ}
    (H : SimpleGraph α) [DecidableRel H.Adj] (w : OrientedEdge H → ℝ)
    (gradAtOpt : α → EuclideanSpace ℝ (Fin p)) :
    weightedLambda0 H w gradAtOpt =
      Real.sqrt (Fintype.card α : ℝ) / minPosSingularValue (weightedIncidenceMatrix H w) *
        maxLInfNorm gradAtOpt := by rfl

/-- Critical TV penalty threshold $\lambda_0$ for the static regular subgraph (Theorem 1). -/
def staticLambda0 {V : Type*} [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (gradAtOpt : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)) : ℝ :=
  weightedLambda0 (G.induce (R : Set V)) (fun _ ↦ 1) gradAtOpt

/-- Definition of `staticLambda0`. -/
theorem staticLambda0_def {V : Type*} [LinearOrder V] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (gradAtOpt : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)) :
    staticLambda0 G R gradAtOpt =
      weightedLambda0 (G.induce (R : Set V)) (fun _ ↦ 1) gradAtOpt := by rfl

end Incidence

/-! ### Step-size schedules and convergence neighborhood constants -/

section StepSizeAndConstants

/-- Step-size cap $\underline{\alpha} = \min_{i \in \mathcal{R}} \frac{1}{4(u_i + L_i)}$. -/
def stepAlphaUnder {α : Type*} [Fintype α] [Nonempty α] (u L : α → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ 1 / (4 * (u i + L i))

/-- Definition of `stepAlphaUnder`. -/
theorem stepAlphaUnder_def {α : Type*} [Fintype α] [Nonempty α] (u L : α → ℝ) :
    stepAlphaUnder u L =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ 1 / (4 * (u i + L i)) := by rfl

/-- Contraction parameter $\eta = \min_{i \in \mathcal{R}} \frac{2 u_i L_i}{u_i + L_i} - \epsilon$.
-/
def stepEta {α : Type*} [Fintype α] [Nonempty α] (u L : α → ℝ) (eps : ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty fun i ↦ 2 * u i * L i / (u i + L i)) - eps

/-- Definition of `stepEta`. -/
theorem stepEta_def {α : Type*} [Fintype α] [Nonempty α] (u L : α → ℝ) (eps : ℝ) :
    stepEta u L eps =
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦ 2 * u i * L i / (u i + L i)) - eps := by rfl

/-- Step-size sequence $\alpha^k = \min\{\underline{\alpha}, \frac{\overline{\alpha}}{k + 1}\}$. -/
def stepSize (alphaUnder alphaOver : ℝ) (k : ℕ) : ℝ :=
  min alphaUnder (alphaOver / ((k : ℝ) + 1))

/-- Definition of `stepSize`. -/
theorem stepSize_def (alphaUnder alphaOver : ℝ) (k : ℕ) :
    stepSize alphaUnder alphaOver k = min alphaUnder (alphaOver / ((k : ℝ) + 1)) := by rfl

/-- Variance/TV constant $\Delta_0$ in Theorem 2. -/
def staticDelta0 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (p : ℕ) (lam : ℝ) (delta : {v : V // v ∈ R} → ℝ) : ℝ :=
  ∑ i : {v : V // v ∈ R},
    (32 * lam ^ 2 * ((regNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
      4 * lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) + 2 * (delta i) ^ 2)

/-- Definition of `staticDelta0`. -/
theorem staticDelta0_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) (p : ℕ) (lam : ℝ) (delta : {v : V // v ∈ R} → ℝ) :
    staticDelta0 G R p lam delta =
      ∑ i : {v : V // v ∈ R},
        (32 * lam ^ 2 * ((regNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
          4 * lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
          2 * (delta i) ^ 2) := by rfl

/-- Byzantine neighborhood constant $\Delta_2$ in Theorem 2. -/
def staticDelta2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (p : ℕ) (lam eps : ℝ) : ℝ :=
  ∑ i : {v : V // v ∈ R}, lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) / eps

/-- Definition of `staticDelta2`. -/
theorem staticDelta2_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) (p : ℕ) (lam eps : ℝ) :
    staticDelta2 G R p lam eps =
      ∑ i : {v : V // v ∈ R},
        lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) / eps := by rfl

/-- Shared sublinear constant formula for $\Delta_1$ (Theorem 2) and $\Delta_5$ (Theorem 5). -/
def convergenceDelta1 (alphaOver eta delta0 : ℝ) (k₀ : ℕ) (ek₀ : ℝ) : ℝ :=
  max (alphaOver ^ 2 * delta0 / (eta * alphaOver - 1))
    (((k₀ : ℝ) + 1) * ek₀ + alphaOver ^ 2 * delta0 / ((k₀ : ℝ) + 1))

/-- Definition of `convergenceDelta1`. -/
theorem convergenceDelta1_def (alphaOver eta delta0 : ℝ) (k₀ : ℕ) (ek₀ : ℝ) :
    convergenceDelta1 alphaOver eta delta0 k₀ ek₀ =
      max (alphaOver ^ 2 * delta0 / (eta * alphaOver - 1))
        (((k₀ : ℝ) + 1) * ek₀ + alphaOver ^ 2 * delta0 / ((k₀ : ℝ) + 1)) := by rfl

/-- Time-varying variance/TV constant $\Delta_4$ in Theorem 5. -/
def timeVaryingDelta4 {V : Type*} (R : Finset V)
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (p : ℕ) (lam : ℝ) (delta : {v : V // v ∈ R} → ℝ) : ℝ :=
  ∑ i : {v : V // v ∈ R},
    (32 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) +
      4 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) + 2 * (delta i) ^ 2)

/-- Definition of `timeVaryingDelta4`. -/
theorem timeVaryingDelta4_def {V : Type*} (R : Finset V)
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (p : ℕ) (lam : ℝ) (delta : {v : V // v ∈ R} → ℝ) :
    timeVaryingDelta4 R Rall Ball p lam delta =
      ∑ i : {v : V // v ∈ R},
        (32 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) +
          4 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) + 2 * (delta i) ^ 2) := by rfl

/-- Time-varying neighborhood constant $\Delta_6$ in Theorem 5. -/
def timeVaryingDelta6 {V : Type*} (R : Finset V)
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (p : ℕ) (lam eps : ℝ) : ℝ :=
  ∑ i : {v : V // v ∈ R},
    (2 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) / eps +
      8 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) / eps)

/-- Definition of `timeVaryingDelta6`. -/
theorem timeVaryingDelta6_def {V : Type*} (R : Finset V)
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (p : ℕ) (lam eps : ℝ) :
    timeVaryingDelta6 R Rall Ball p lam eps =
      ∑ i : {v : V // v ∈ R},
        (2 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) / eps +
          8 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) / eps) := by rfl

end StepSizeAndConstants

/-! ### Time-varying graph frequencies and empirical distribution convergence -/

section TimeVaryingGraphs

variable {V : Type*}

/-- Empirical appearance frequency of edge `(i, j)` over times `0, ..., K`. -/
def empEdgeFreq (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (i j : V) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (K + 1), if (Gseq k).Adj i j then (1 : ℝ) else 0) / ((K : ℝ) + 1)

/-- Definition of `empEdgeFreq`. -/
theorem empEdgeFreq_def (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (i j : V) (K : ℕ) :
    empEdgeFreq Gseq i j K =
      (∑ k ∈ Finset.range (K + 1), if (Gseq k).Adj i j then (1 : ℝ) else 0) /
        ((K : ℝ) + 1) := by rfl

/-- `empEdgeFreq` lies in `[0, 1]`. -/
theorem empEdgeFreq_nonneg (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (i j : V) (K : ℕ) : 0 ≤ empEdgeFreq Gseq i j K := by
  unfold empEdgeFreq
  refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ ?_) (by positivity)
  split_ifs <;> norm_num

/-- `empEdgeFreq` is at most `1`. -/
theorem empEdgeFreq_le_one (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (i j : V) (K : ℕ) : empEdgeFreq Gseq i j K ≤ 1 := by
  unfold empEdgeFreq
  rw [div_le_one (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
  calc ∑ k ∈ Finset.range (K + 1), (if (Gseq k).Adj i j then (1 : ℝ) else 0)
      ≤ ∑ _k ∈ Finset.range (K + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun _ _ ↦ ?_
        split_ifs <;> norm_num
    _ = (K : ℝ) + 1 := by simp

/-- Limiting inferior appearance frequency $\bar{a}_e = \liminf_{K \to \infty} \frac{1}{K+1}
\sum_{k=0}^K \zeta_e^k$. -/
def liminfEdgeFreq (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (i j : V) : ℝ :=
  Filter.liminf (empEdgeFreq Gseq i j) Filter.atTop

/-- Definition of `liminfEdgeFreq`. -/
theorem liminfEdgeFreq_def (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (i j : V) :
    liminfEdgeFreq Gseq i j = Filter.liminf (empEdgeFreq Gseq i j) Filter.atTop := by rfl

/-- Symmetry of `empEdgeFreq` in `(i, j)`. -/
theorem empEdgeFreq_symm (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (i j : V) (K : ℕ) : empEdgeFreq Gseq i j K = empEdgeFreq Gseq j i K := by
  unfold empEdgeFreq
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [SimpleGraph.adj_comm]

/-- Symmetry of `liminfEdgeFreq` in `(i, j)`. -/
theorem liminfEdgeFreq_symm (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (i j : V) : liminfEdgeFreq Gseq i j = liminfEdgeFreq Gseq j i := by
  simp only [liminfEdgeFreq]
  congr 1
  ext K
  exact empEdgeFreq_symm Gseq i j K

/-- Empirical distribution convergence of a random graph sequence `Gseq` to a limiting random graph
`Gbar` (Assumption 2). -/
def IsEmpiricalGraphLimit {ΩG ΩG' : Type*} [MeasurableSpace ΩG] [MeasurableSpace ΩG']
    (μG : Measure ΩG) (μG' : Measure ΩG')
    (Gseq : ℕ → ΩG → SimpleGraph V) (Gbar : ΩG' → SimpleGraph V) : Prop :=
  ∀ᵐ ω ∂μG, ∀ H : SimpleGraph V,
    Filter.Tendsto
      (fun K : ℕ ↦
        (∑ k ∈ Finset.range (K + 1),
          @ite ℝ (Gseq k ω = H) (Classical.propDecidable _) 1 0) / ((K : ℝ) + 1))
      Filter.atTop
      (nhds (μG'.real {ω' | Gbar ω' = H}))

/-- Definition of `IsEmpiricalGraphLimit`. -/
theorem isEmpiricalGraphLimit_def {ΩG ΩG' : Type*} [MeasurableSpace ΩG] [MeasurableSpace ΩG']
    (μG : Measure ΩG) (μG' : Measure ΩG')
    (Gseq : ℕ → ΩG → SimpleGraph V) (Gbar : ΩG' → SimpleGraph V) :
    IsEmpiricalGraphLimit μG μG' Gseq Gbar =
      (∀ᵐ ω ∂μG, ∀ H : SimpleGraph V,
        Filter.Tendsto
          (fun K : ℕ ↦
            (∑ k ∈ Finset.range (K + 1),
              @ite ℝ (Gseq k ω = H) (Classical.propDecidable _) 1 0) / ((K : ℝ) + 1))
          Filter.atTop
          (nhds (μG'.real {ω' | Gbar ω' = H}))) := by rfl

end TimeVaryingGraphs

end Papers.arxiv_2005_06276

end
