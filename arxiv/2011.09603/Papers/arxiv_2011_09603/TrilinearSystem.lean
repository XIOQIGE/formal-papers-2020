module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Sharafutdinov, "Killing tensor
   fields of third rank on a two-dimensional Riemannian torus", arXiv:2011.09603v1,
   https://arxiv.org/abs/2011.09603. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Trilinear Sequence System on Nonzero Integers

This module formalizes the algebraic and analytic classification of complex sequence triples
`(x, y, z)` indexed by nonzero integers (`arXiv:2011.09603v1`, Sections 1, 4–5) satisfying the
trilinear system `x n₁ * y n₂ - x (n₁ + n₂) * z n₂ + y (n₁ + n₂) * z (-n₁) = 0` for `n₁ ≠ 0`,
`n₂ ≠ 0`, `n₁ + n₂ ≠ 0`, together with conjugate-symmetry parity and `ℓ¹` decay on positive indices.
Every such solution is one-dimensional, meaning that at least two of the three sequences vanish on
all nonzero integers. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_09603.IsTrilinearSolution`: the trilinear sequence equation on nonzero
  integer indices.
* `Papers.arxiv_2011_09603.IsHermitianSeq`: conjugate-symmetry parity `x (-n) = conj (x n)` for
  `n ≠ 0`.
* `Papers.arxiv_2011_09603.HasL1Decay`: summability of `‖x (n + 1)‖ + ‖y (n + 1)‖ + ‖z (n + 1)‖`
  over `n : ℕ`.
* `Papers.arxiv_2011_09603.IsOneDimSeqSolution`: vanishing of at least two of `x, y, z` on all
  nonzero integers.
* `Papers.arxiv_2011_09603.lemma_4_1`: classification of solutions under the additional
  nonvanishing hypothesis `0 < ‖x 1‖ + ‖y 1‖ + ‖z 1‖`.
* `Papers.arxiv_2011_09603.theorem_1_3`: every conjugate-symmetric `ℓ¹`-decaying trilinear
  solution is one-dimensional (`ℤ → ℂ` formulation).
* `Papers.arxiv_2011_09603.theorem_1_3_subtype`: subtype formulation on `{n : ℤ // n ≠ 0} → ℂ`.
* `Papers.arxiv_2011_09603.exists_nontrivial_trilinearSolution`: non-vacuous geometric-decay
  benchmark witness satisfying all hypotheses of the classification theorems.

## Source correspondence

* Eq. (1.13): `IsTrilinearSolution`
* Eq. (1.14): `IsHermitianSeq`
* Eq. (1.15): `HasL1Decay`
* Eq. (4.1): `IsTrilinearSolution.comp_neg`, `IsTrilinearSolution.symm1`,
  `IsTrilinearSolution.symm2`, `IsTrilinearSolution.symm3`
* Eqs. (4.2)–(4.4): `IsTrilinearSolution.subsys_xy`, `IsTrilinearSolution.subsys_yz`,
  `IsTrilinearSolution.subsys_xz`
* Eq. (4.5): `IsTrilinearSolution.norm_sq_sub_zy_mul_x`,
  `IsTrilinearSolution.norm_sq_sub_xz_mul_y`, `IsTrilinearSolution.norm_sq_sub_xy_mul_z`
* Lemma 4.1 (Sections 4–5): `lemma_4_1`
* Theorem 1.5 (Sections 1 and 4): `theorem_1_3`, `theorem_1_3_subtype`
-/

public section

namespace Papers.arxiv_2011_09603

/-! ### Core predicates and unfolding API -/

/-- Three sequences `x, y, z : ℤ → ℂ` satisfy the trilinear system on nonzero indices if
`x n₁ * y n₂ - x (n₁ + n₂) * z n₂ + y (n₁ + n₂) * z (-n₁) = 0` whenever `n₁ ≠ 0`, `n₂ ≠ 0`, and
`n₁ + n₂ ≠ 0`. -/
def IsTrilinearSolution (x y z : ℤ → ℂ) : Prop :=
  ∀ n₁ n₂ : ℤ, n₁ ≠ 0 → n₂ ≠ 0 → n₁ + n₂ ≠ 0 →
    x n₁ * y n₂ - x (n₁ + n₂) * z n₂ + y (n₁ + n₂) * z (-n₁) = 0

/-- Propositional unfolding of `IsTrilinearSolution`. -/
theorem isTrilinearSolution_def (x y z : ℤ → ℂ) :
    IsTrilinearSolution x y z =
      ∀ n₁ n₂ : ℤ, n₁ ≠ 0 → n₂ ≠ 0 → n₁ + n₂ ≠ 0 →
        x n₁ * y n₂ - x (n₁ + n₂) * z n₂ + y (n₁ + n₂) * z (-n₁) = 0 := by
  rfl

/-- Equivalence characterization of `IsTrilinearSolution`. -/
@[simp, grind =]
theorem isTrilinearSolution_iff {x y z : ℤ → ℂ} :
    IsTrilinearSolution x y z ↔
      ∀ n₁ n₂ : ℤ, n₁ ≠ 0 → n₂ ≠ 0 → n₁ + n₂ ≠ 0 →
        x n₁ * y n₂ - x (n₁ + n₂) * z n₂ + y (n₁ + n₂) * z (-n₁) = 0 := by
  rfl

/-- A complex sequence `x : ℤ → ℂ` is conjugate-symmetric on nonzero indices if
`x (-n) = starRingEnd ℂ (x n)` for every `n ≠ 0`. -/
def IsHermitianSeq (x : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, n ≠ 0 → x (-n) = starRingEnd ℂ (x n)

/-- Propositional unfolding of `IsHermitianSeq`. -/
theorem isHermitianSeq_def (x : ℤ → ℂ) :
    IsHermitianSeq x = ∀ n : ℤ, n ≠ 0 → x (-n) = starRingEnd ℂ (x n) := by
  rfl

/-- Equivalence characterization of `IsHermitianSeq`. -/
@[simp, grind =]
theorem isHermitianSeq_iff {x : ℤ → ℂ} :
    IsHermitianSeq x ↔ ∀ n : ℤ, n ≠ 0 → x (-n) = starRingEnd ℂ (x n) := by
  rfl

/-- Three sequences `x, y, z : ℤ → ℂ` satisfy the `ℓ¹` decay condition on positive indices if
`fun n : ℕ ↦ ‖x (n + 1)‖ + ‖y (n + 1)‖ + ‖z (n + 1)‖` is summable. -/
def HasL1Decay (x y z : ℤ → ℂ) : Prop :=
  Summable (fun n : ℕ ↦ ‖x ((n : ℤ) + 1)‖ + ‖y ((n : ℤ) + 1)‖ + ‖z ((n : ℤ) + 1)‖)

/-- Propositional unfolding of `HasL1Decay`. -/
theorem hasL1Decay_def (x y z : ℤ → ℂ) :
    HasL1Decay x y z =
      Summable (fun n : ℕ ↦ ‖x ((n : ℤ) + 1)‖ + ‖y ((n : ℤ) + 1)‖ + ‖z ((n : ℤ) + 1)‖) := by
  rfl

/-- Equivalence characterization of `HasL1Decay`. -/
@[simp, grind =]
theorem hasL1Decay_iff {x y z : ℤ → ℂ} :
    HasL1Decay x y z ↔
      Summable (fun n : ℕ ↦ ‖x ((n : ℤ) + 1)‖ + ‖y ((n : ℤ) + 1)‖ + ‖z ((n : ℤ) + 1)‖) := by
  rfl

/-- Three sequences `x, y, z : ℤ → ℂ` form a one-dimensional solution on nonzero indices if at
least two of the three sequences vanish at every nonzero integer. -/
def IsOneDimSeqSolution (x y z : ℤ → ℂ) : Prop :=
  (∀ n : ℤ, n ≠ 0 → y n = 0 ∧ z n = 0) ∨
    (∀ n : ℤ, n ≠ 0 → x n = 0 ∧ z n = 0) ∨
    (∀ n : ℤ, n ≠ 0 → x n = 0 ∧ y n = 0)

/-- Propositional unfolding of `IsOneDimSeqSolution`. -/
theorem isOneDimSeqSolution_def (x y z : ℤ → ℂ) :
    IsOneDimSeqSolution x y z =
      ((∀ n : ℤ, n ≠ 0 → y n = 0 ∧ z n = 0) ∨
        (∀ n : ℤ, n ≠ 0 → x n = 0 ∧ z n = 0) ∨
        (∀ n : ℤ, n ≠ 0 → x n = 0 ∧ y n = 0)) := by
  rfl

/-- Equivalence characterization of `IsOneDimSeqSolution`. -/
@[simp, grind =]
theorem isOneDimSeqSolution_iff {x y z : ℤ → ℂ} :
    IsOneDimSeqSolution x y z ↔
      (∀ n : ℤ, n ≠ 0 → y n = 0 ∧ z n = 0) ∨
        (∀ n : ℤ, n ≠ 0 → x n = 0 ∧ z n = 0) ∨
        (∀ n : ℤ, n ≠ 0 → x n = 0 ∧ y n = 0) := by
  rfl

/-- Every one-dimensional sequence triple satisfies `IsTrilinearSolution`. -/
theorem IsOneDimSeqSolution.isTrilinearSolution {x y z : ℤ → ℂ}
    (h : IsOneDimSeqSolution x y z) : IsTrilinearSolution x y z := by
  intro n₁ n₂ hn₁ hn₂ hn₁₂
  rcases h with h1 | h2 | h3
  · rw [(h1 n₂ hn₂).1, (h1 n₂ hn₂).2, (h1 (n₁ + n₂) hn₁₂).1]
    ring
  · rw [(h2 n₁ hn₁).1, (h2 n₂ hn₂).2, (h2 (-n₁) (neg_ne_zero.mpr hn₁)).2]
    ring
  · rw [(h3 n₁ hn₁).1, (h3 (n₁ + n₂) hn₁₂).1, (h3 (n₁ + n₂) hn₁₂).2]
    ring

/-! ### Basic properties of parity and `ℓ¹` decay -/

/-- Conjugate-symmetry on nonzero indices implies evenness of the norm at every integer. -/
theorem IsHermitianSeq.norm_neg {x : ℤ → ℂ} (hx : IsHermitianSeq x) (n : ℤ) :
    ‖x (-n)‖ = ‖x n‖ := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [hx n hn, Complex.norm_conj]

/-- Conjugate-symmetry on nonzero indices preserves vanishing under index negation. -/
theorem IsHermitianSeq.neg_eq_zero_iff {x : ℤ → ℂ} (hx : IsHermitianSeq x) (n : ℤ) :
    x (-n) = 0 ↔ x n = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [hx n hn, map_eq_zero]

private lemma mul_neg_eq_norm_sq {x : ℤ → ℂ} (hx : IsHermitianSeq x) {n : ℤ} (hn : n ≠ 0) :
    x n * x (-n) = (‖x n‖ : ℂ) ^ 2 := by
  rw [hx n hn, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Summability of the first component under `HasL1Decay`. -/
theorem HasL1Decay.summable_left {x y z : ℤ → ℂ} (h : HasL1Decay x y z) :
    Summable (fun n : ℕ ↦ ‖x ((n : ℤ) + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      have hy : 0 ≤ ‖y ((n : ℤ) + 1)‖ := norm_nonneg _
      have hz : 0 ≤ ‖z ((n : ℤ) + 1)‖ := norm_nonneg _
      linarith) h

/-- Summability of the middle component under `HasL1Decay`. -/
theorem HasL1Decay.summable_mid {x y z : ℤ → ℂ} (h : HasL1Decay x y z) :
    Summable (fun n : ℕ ↦ ‖y ((n : ℤ) + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      have hx : 0 ≤ ‖x ((n : ℤ) + 1)‖ := norm_nonneg _
      have hz : 0 ≤ ‖z ((n : ℤ) + 1)‖ := norm_nonneg _
      linarith) h

/-- Summability of the third component under `HasL1Decay`. -/
theorem HasL1Decay.summable_right {x y z : ℤ → ℂ} (h : HasL1Decay x y z) :
    Summable (fun n : ℕ ↦ ‖z ((n : ℤ) + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      have hx : 0 ≤ ‖x ((n : ℤ) + 1)‖ := norm_nonneg _
      have hy : 0 ≤ ‖y ((n : ℤ) + 1)‖ := norm_nonneg _
      linarith) h

private lemma hasL1Decay_of_summable {x y z : ℤ → ℂ}
    (hx : Summable (fun n : ℕ ↦ ‖x ((n : ℤ) + 1)‖))
    (hy : Summable (fun n : ℕ ↦ ‖y ((n : ℤ) + 1)‖))
    (hz : Summable (fun n : ℕ ↦ ‖z ((n : ℤ) + 1)‖)) :
    HasL1Decay x y z :=
  (hx.add hy).add hz

/-! ### Scalar homogeneity, symmetries, and sublattice dilation -/

/-- Complex scalar homogeneity of the trilinear sequence system. -/
theorem IsTrilinearSolution.smul_complex {x y z : ℤ → ℂ} (h : IsTrilinearSolution x y z)
    (c : ℂ) : IsTrilinearSolution (c • x) (c • y) (c • z) := by
  intro n₁ n₂ hn₁ hn₂ hn₁₂
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    c * x n₁ * (c * y n₂) - c * x (n₁ + n₂) * (c * z n₂) + c * y (n₁ + n₂) * (c * z (-n₁))
        = c ^ 2 * (x n₁ * y n₂ - x (n₁ + n₂) * z n₂ + y (n₁ + n₂) * z (-n₁)) := by ring
    _ = 0 := by rw [h n₁ n₂ hn₁ hn₂ hn₁₂, mul_zero]

/-- Real scalar homogeneity of the trilinear sequence system. -/
theorem IsTrilinearSolution.smul_real {x y z : ℤ → ℂ} (h : IsTrilinearSolution x y z)
    (a : ℝ) : IsTrilinearSolution (a • x) (a • y) (a • z) :=
  h.smul_complex (a : ℂ)

/-- Real scalar multiplication preserves conjugate-symmetry on nonzero indices. -/
theorem IsHermitianSeq.smul_real {x : ℤ → ℂ} (hx : IsHermitianSeq x) (a : ℝ) :
    IsHermitianSeq (a • x) := by
  intro n hn
  simp only [Pi.smul_apply, Complex.real_smul, hx n hn, map_mul, Complex.conj_ofReal]

/-- Multiplication by `Complex.I` converts conjugate-antisymmetric sequences into
conjugate-symmetric sequences on nonzero indices. -/
theorem isHermitianSeq_I_smul {x : ℤ → ℂ}
    (hx : ∀ n : ℤ, n ≠ 0 → x (-n) = -starRingEnd ℂ (x n)) :
    IsHermitianSeq (Complex.I • x) := by
  intro n hn
  simp only [Pi.smul_apply, smul_eq_mul, hx n hn, map_mul, Complex.conj_I]
  ring

/-- Complex scalar multiplication preserves `HasL1Decay`. -/
theorem HasL1Decay.smul_complex {x y z : ℤ → ℂ} (h : HasL1Decay x y z) (c : ℂ) :
    HasL1Decay (c • x) (c • y) (c • z) := by
  have hmul : ∀ w : ℤ → ℂ, Summable (fun n : ℕ ↦ ‖w ((n : ℤ) + 1)‖) →
      Summable (fun n : ℕ ↦ ‖(c • w) ((n : ℤ) + 1)‖) := by
    intro w hw
    simp only [Pi.smul_apply, norm_smul]
    exact hw.mul_left ‖c‖
  exact hasL1Decay_of_summable (hmul x h.summable_left) (hmul y h.summable_mid)
    (hmul z h.summable_right)

/-- Real scalar multiplication preserves `HasL1Decay`. -/
theorem HasL1Decay.smul_real {x y z : ℤ → ℂ} (h : HasL1Decay x y z) (a : ℝ) :
    HasL1Decay (a • x) (a • y) (a • z) :=
  h.smul_complex (a : ℂ)

/-- Nonzero complex scalar cancellation for `IsOneDimSeqSolution`. -/
theorem IsOneDimSeqSolution.of_smul_complex {x y z : ℤ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : IsOneDimSeqSolution (c • x) (c • y) (c • z)) :
    IsOneDimSeqSolution x y z := by
  simp only [IsOneDimSeqSolution, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or] at h
  exact h

/-- Nonzero real scalar cancellation for `IsOneDimSeqSolution`. -/
theorem IsOneDimSeqSolution.of_smul_real {x y z : ℤ → ℂ} {a : ℝ} (ha : a ≠ 0)
    (h : IsOneDimSeqSolution (a • x) (a • y) (a • z)) :
    IsOneDimSeqSolution x y z :=
  h.of_smul_complex (Complex.ofReal_ne_zero.mpr ha)

/-- Simultaneous index negation `(n₁, n₂) ↦ (-n₁, -n₂)` preserves `IsTrilinearSolution`. -/
theorem IsTrilinearSolution.comp_neg {x y z : ℤ → ℂ} (h : IsTrilinearSolution x y z) :
    IsTrilinearSolution (fun n ↦ x (-n)) (fun n ↦ y (-n)) (fun n ↦ z (-n)) := by
  intro n₁ n₂ hn₁ hn₂ hn₁₂
  dsimp only
  have h' := h (-n₁) (-n₂) (neg_ne_zero.mpr hn₁) (neg_ne_zero.mpr hn₂) (by omega)
  have hsum : -(n₁ + n₂) = -n₁ + -n₂ := by omega
  rw [hsum]
  exact h'

/-- First symmetry `(x, y, z) ↦ (y, x, fun n ↦ -z (-n))` of `IsTrilinearSolution`. -/
theorem IsTrilinearSolution.symm1 {x y z : ℤ → ℂ} (h : IsTrilinearSolution x y z) :
    IsTrilinearSolution y x (fun n ↦ -z (-n)) := by
  intro n₁ n₂ hn₁ hn₂ hn₁₂
  dsimp only
  have h' := h n₂ n₁ hn₂ hn₁ (by omega)
  have hsum : n₁ + n₂ = n₂ + n₁ := add_comm n₁ n₂
  rw [hsum, neg_neg]
  linear_combination h'

/-- Second symmetry `(x, y, z) ↦ (z, y, x)` of `IsTrilinearSolution`. -/
theorem IsTrilinearSolution.symm2 {x y z : ℤ → ℂ} (h : IsTrilinearSolution x y z) :
    IsTrilinearSolution z y x := by
  intro n₁ n₂ hn₁ hn₂ hn₁₂
  have h' := h (-n₁) (n₁ + n₂) (neg_ne_zero.mpr hn₁) hn₁₂ (by
    have : -n₁ + (n₁ + n₂) = n₂ := by omega
    rw [this]
    exact hn₂)
  have hsum : -n₁ + (n₁ + n₂) = n₂ := by omega
  rw [hsum, neg_neg] at h'
  linear_combination h'

/-- Third symmetry `(x, y, z) ↦ (fun n ↦ -x (-n), z, y)` of `IsTrilinearSolution`. -/
theorem IsTrilinearSolution.symm3 {x y z : ℤ → ℂ} (h : IsTrilinearSolution x y z) :
    IsTrilinearSolution (fun n ↦ -x (-n)) z y := by
  intro n₁ n₂ hn₁ hn₂ hn₁₂
  dsimp only
  have h' := h (-(n₁ + n₂)) n₂ (neg_ne_zero.mpr hn₁₂) hn₂ (by
    have : -(n₁ + n₂) + n₂ = -n₁ := by omega
    rw [this]
    exact neg_ne_zero.mpr hn₁)
  have hsum : -(n₁ + n₂) + n₂ = -n₁ := by omega
  rw [hsum, neg_neg] at h'
  linear_combination h'

/-- Negated index reflection `fun n ↦ -x (-n)` preserves `IsHermitianSeq`. -/
theorem IsHermitianSeq.neg_comp_neg {x : ℤ → ℂ} (hx : IsHermitianSeq x) :
    IsHermitianSeq (fun n ↦ -x (-n)) := by
  intro n hn
  dsimp only
  rw [neg_neg, map_neg, hx n hn, Complex.conj_conj]

/-- First symmetry `(y, x, fun n ↦ -z (-n))` preserves `HasL1Decay` when `z` is
conjugate-symmetric. -/
theorem HasL1Decay.symm1 {x y z : ℤ → ℂ} (h : HasL1Decay x y z) (hz : IsHermitianSeq z) :
    HasL1Decay y x (fun n ↦ -z (-n)) := by
  refine hasL1Decay_of_summable h.summable_mid h.summable_left ?_
  have heq : (fun n : ℕ ↦ ‖-z (-((n : ℤ) + 1))‖) = fun n : ℕ ↦ ‖z ((n : ℤ) + 1)‖ := by
    ext n
    rw [norm_neg, hz.norm_neg]
  rw [heq]
  exact h.summable_right

/-- Second symmetry `(z, y, x)` preserves `HasL1Decay`. -/
theorem HasL1Decay.symm2 {x y z : ℤ → ℂ} (h : HasL1Decay x y z) :
    HasL1Decay z y x :=
  hasL1Decay_of_summable h.summable_right h.summable_mid h.summable_left

/-- Third symmetry `(fun n ↦ -x (-n), z, y)` preserves `HasL1Decay` when `x` is
conjugate-symmetric. -/
theorem HasL1Decay.symm3 {x y z : ℤ → ℂ} (h : HasL1Decay x y z) (hx : IsHermitianSeq x) :
    HasL1Decay (fun n ↦ -x (-n)) z y := by
  refine hasL1Decay_of_summable ?_ h.summable_right h.summable_mid
  have heq : (fun n : ℕ ↦ ‖-x (-((n : ℤ) + 1))‖) = fun n : ℕ ↦ ‖x ((n : ℤ) + 1)‖ := by
    ext n
    rw [norm_neg, hx.norm_neg]
  rw [heq]
  exact h.summable_left

/-- Invariance of `IsOneDimSeqSolution` under `(x, y, z) ↦ (y, x, fun n ↦ -z (-n))`. -/
theorem isOneDimSeqSolution_symm1_iff {x y z : ℤ → ℂ} :
    IsOneDimSeqSolution y x (fun n ↦ -z (-n)) ↔ IsOneDimSeqSolution x y z := by
  have hz_iff : ∀ w : ℤ → ℂ,
      (∀ n : ℤ, n ≠ 0 → w n = 0 ∧ -z (-n) = 0) ↔ ∀ n : ℤ, n ≠ 0 → w n = 0 ∧ z n = 0 := by
    intro w
    constructor <;> intro hw n hn
    · refine ⟨(hw n hn).1, ?_⟩
      have hzn := (hw (-n) (neg_ne_zero.mpr hn)).2
      rw [neg_neg, neg_eq_zero] at hzn
      exact hzn
    · refine ⟨(hw n hn).1, ?_⟩
      rw [neg_eq_zero]
      exact (hw (-n) (neg_ne_zero.mpr hn)).2
  have hxy_iff : (∀ n : ℤ, n ≠ 0 → y n = 0 ∧ x n = 0) ↔ ∀ n : ℤ, n ≠ 0 → x n = 0 ∧ y n = 0 := by
    simp only [and_comm]
  dsimp only [IsOneDimSeqSolution]
  rw [hz_iff x, hz_iff y, hxy_iff]
  tauto

/-- Invariance of `IsOneDimSeqSolution` under `(x, y, z) ↦ (z, y, x)`. -/
theorem isOneDimSeqSolution_symm2_iff {x y z : ℤ → ℂ} :
    IsOneDimSeqSolution z y x ↔ IsOneDimSeqSolution x y z := by
  simp only [IsOneDimSeqSolution, and_comm]
  tauto

/-- Invariance of `IsOneDimSeqSolution` under `(x, y, z) ↦ (fun n ↦ -x (-n), z, y)`. -/
theorem isOneDimSeqSolution_symm3_iff {x y z : ℤ → ℂ} :
    IsOneDimSeqSolution (fun n ↦ -x (-n)) z y ↔ IsOneDimSeqSolution x y z := by
  have hx_iff : ∀ w : ℤ → ℂ,
      (∀ n : ℤ, n ≠ 0 → -x (-n) = 0 ∧ w n = 0) ↔ ∀ n : ℤ, n ≠ 0 → x n = 0 ∧ w n = 0 := by
    intro w
    constructor <;> intro hw n hn
    · refine ⟨?_, (hw n hn).2⟩
      have hxn := (hw (-n) (neg_ne_zero.mpr hn)).1
      rw [neg_neg, neg_eq_zero] at hxn
      exact hxn
    · refine ⟨?_, (hw n hn).2⟩
      rw [neg_eq_zero]
      exact (hw (-n) (neg_ne_zero.mpr hn)).1
  have hzy_iff : (∀ n : ℤ, n ≠ 0 → z n = 0 ∧ y n = 0) ↔ ∀ n : ℤ, n ≠ 0 → y n = 0 ∧ z n = 0 := by
    simp only [and_comm]
  dsimp only [IsOneDimSeqSolution]
  rw [hzy_iff, hx_iff y, hx_iff z]
  tauto

/-- Nonzero integer sublattice dilation `n ↦ k * n` preserves `IsTrilinearSolution`. -/
theorem IsTrilinearSolution.comp_mul {x y z : ℤ → ℂ} (h : IsTrilinearSolution x y z)
    {k : ℤ} (hk : k ≠ 0) :
    IsTrilinearSolution (fun n ↦ x (k * n)) (fun n ↦ y (k * n)) (fun n ↦ z (k * n)) := by
  intro n₁ n₂ hn₁ hn₂ hn₁₂
  dsimp only
  have h' := h (k * n₁) (k * n₂) (mul_ne_zero hk hn₁) (mul_ne_zero hk hn₂) (by
    rw [← mul_add]
    exact mul_ne_zero hk hn₁₂)
  rw [← mul_add] at h'
  rw [mul_neg]
  exact h'

/-- Nonzero integer sublattice dilation `n ↦ k * n` preserves `IsHermitianSeq`. -/
theorem IsHermitianSeq.comp_mul {x : ℤ → ℂ} (hx : IsHermitianSeq x) {k : ℤ} (hk : k ≠ 0) :
    IsHermitianSeq (fun n ↦ x (k * n)) := by
  intro n hn
  dsimp only
  rw [mul_neg, hx (k * n) (mul_ne_zero hk hn)]

private lemma summable_norm_comp_pos_mul {w : ℤ → ℂ}
    (hw : Summable (fun n : ℕ ↦ ‖w ((n : ℤ) + 1)‖)) {k : ℤ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ ‖w (k * ((n : ℤ) + 1))‖) := by
  let m : ℕ := k.toNat
  have hm : 1 ≤ m := by omega
  have hkm : (m : ℤ) = k := Int.toNat_of_nonneg (by omega)
  let g : ℕ → ℕ := fun n ↦ m * (n + 1) - 1
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    have ha : 1 ≤ m * (a + 1) := Nat.mul_pos hm (Nat.succ_pos a)
    have hb : 1 ≤ m * (b + 1) := Nat.mul_pos hm (Nat.succ_pos b)
    have hmab : m * (a + 1) = m * (b + 1) := by omega
    have hab' : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_left hm hmab
    omega
  refine (hw.comp_injective hg_inj).congr fun n ↦ ?_
  dsimp [Function.comp, g]
  have hn_pos : 1 ≤ m * (n + 1) := Nat.mul_pos hm (Nat.succ_pos n)
  have h1 : (((m * (n + 1) - 1 : ℕ) : ℤ) + 1) = ((m * (n + 1) : ℕ) : ℤ) := by omega
  have h2 : ((m * (n + 1) : ℕ) : ℤ) = k * ((n : ℤ) + 1) := by
    push_cast
    rw [hkm]
  rw [h1, h2]

/-- Positive integer sublattice dilation `n ↦ k * n` (`1 ≤ k`) preserves `HasL1Decay`. -/
theorem HasL1Decay.comp_mul {x y z : ℤ → ℂ} (h : HasL1Decay x y z) {k : ℤ} (hk : 1 ≤ k) :
    HasL1Decay (fun n ↦ x (k * n)) (fun n ↦ y (k * n)) (fun n ↦ z (k * n)) :=
  hasL1Decay_of_summable
    (summable_norm_comp_pos_mul h.summable_left hk)
    (summable_norm_comp_pos_mul h.summable_mid hk)
    (summable_norm_comp_pos_mul h.summable_right hk)

/-! ### Collapse of two-dimensional solutions to one-dimensional solutions -/

/-- Any trilinear solution with `z` vanishing on all nonzero indices and `y` conjugate-symmetric
is one-dimensional. -/
theorem IsTrilinearSolution.isOneDimSeqSolution_of_z_eq_zero {x y z : ℤ → ℂ}
    (hsol : IsTrilinearSolution x y z) (hy : IsHermitianSeq y)
    (hz0 : ∀ n : ℤ, n ≠ 0 → z n = 0) :
    IsOneDimSeqSolution x y z := by
  by_cases hx_all : ∀ n : ℤ, n ≠ 0 → x n = 0
  · exact Or.inr (Or.inl fun n hn ↦ ⟨hx_all n hn, hz0 n hn⟩)
  · push Not at hx_all
    rcases hx_all with ⟨n₀, hn₀, hxn₀⟩
    refine Or.inl fun m hm ↦ ⟨?_, hz0 m hm⟩
    have hy_not_neg : ∀ k : ℤ, k ≠ 0 → n₀ + k ≠ 0 → y k = 0 := by
      intro k hk hsum
      have heq := hsol n₀ k hn₀ hk hsum
      rw [hz0 k hk, hz0 (-n₀) (neg_ne_zero.mpr hn₀)] at heq
      simp only [mul_zero, sub_zero, add_zero, mul_eq_zero] at heq
      exact heq.resolve_left hxn₀
    by_cases hsum : n₀ + m = 0
    · have hm_eq : m = -n₀ := by omega
      subst hm_eq
      rw [hy.neg_eq_zero_iff]
      exact hy_not_neg n₀ hn₀ (by omega)
    · exact hy_not_neg m hm hsum

/-- Any trilinear solution with `y` vanishing on all nonzero indices and `z` conjugate-symmetric
is one-dimensional. -/
theorem IsTrilinearSolution.isOneDimSeqSolution_of_y_eq_zero {x y z : ℤ → ℂ}
    (hsol : IsTrilinearSolution x y z) (hz : IsHermitianSeq z)
    (hy0 : ∀ n : ℤ, n ≠ 0 → y n = 0) :
    IsOneDimSeqSolution x y z :=
  isOneDimSeqSolution_symm3_iff.mp (hsol.symm3.isOneDimSeqSolution_of_z_eq_zero hz hy0)

/-- Any trilinear solution with `x` vanishing on all nonzero indices and `y` conjugate-symmetric
is one-dimensional. -/
theorem IsTrilinearSolution.isOneDimSeqSolution_of_x_eq_zero {x y z : ℤ → ℂ}
    (hsol : IsTrilinearSolution x y z) (hy : IsHermitianSeq y)
    (hx0 : ∀ n : ℤ, n ≠ 0 → x n = 0) :
    IsOneDimSeqSolution x y z :=
  isOneDimSeqSolution_symm2_iff.mp (hsol.symm2.isOneDimSeqSolution_of_z_eq_zero hy hx0)

/-! ### Finite linear subsystems and norm-squared difference identities -/

/-- First finite linear subsystem `z (n - m) * x n - z (-m) * y n = x m * y (n - m)` for
`1 ≤ m ≤ n - 1`. -/
theorem IsTrilinearSolution.subsys_xy {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    {n m : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    z (n - m) * x n - z (-m) * y n = x m * y (n - m) := by
  have h := hsol m (n - m) (by omega) (by omega) (by omega)
  have hsum : m + (n - m) = n := by omega
  rw [hsum] at h
  linear_combination -h

/-- Second finite linear subsystem `x (-m) * y n - x (n - m) * z n = -y (n - m) * z m` for
`1 ≤ m ≤ n - 1`. -/
theorem IsTrilinearSolution.subsys_yz {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    {n m : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    x (-m) * y n - x (n - m) * z n = -y (n - m) * z m := by
  have h := hsol (-m) n (by omega) (by omega) (by omega)
  have hsum : -m + n = n - m := by omega
  rw [hsum, neg_neg] at h
  linear_combination h

/-- Third finite linear subsystem `y (-m) * x n + y (n - m) * z (-n) = x (n - m) * z (-m)` for
`1 ≤ m ≤ n - 1`. -/
theorem IsTrilinearSolution.subsys_xz {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    {n m : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    y (-m) * x n + y (n - m) * z (-n) = x (n - m) * z (-m) := by
  have h := hsol n (-m) (by omega) (by omega) (by omega)
  have hsum : n + -m = n - m := by omega
  rw [hsum] at h
  linear_combination h

/-- First norm-squared difference identity
`((‖z m‖ : ℂ) ^ 2 - (‖y m‖ : ℂ) ^ 2) * x n = ((‖z (n - m)‖ : ℂ) ^ 2 - (‖y (n - m)‖ : ℂ) ^ 2) * x n`
for `1 ≤ m ≤ n - 1`. -/
theorem IsTrilinearSolution.norm_sq_sub_zy_mul_x {x y z : ℤ → ℂ}
    (hsol : IsTrilinearSolution x y z) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    {n m : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    ((‖z m‖ : ℂ) ^ 2 - (‖y m‖ : ℂ) ^ 2) * x n =
      ((‖z (n - m)‖ : ℂ) ^ 2 - (‖y (n - m)‖ : ℂ) ^ 2) * x n := by
  have aux : ∀ k : ℤ, 1 ≤ k → k ≤ n - 1 →
      ((‖z (n - k)‖ : ℂ) ^ 2 - (‖y (n - k)‖ : ℂ) ^ 2) * x n =
        z (-(n - k)) * z (-k) * y n + y k * y (n - k) * z (-n) := by
    intro k hk1 hkn
    have h1 := hsol.subsys_xy hk1 hkn
    have h2 := hsol.subsys_xz (n := n) (m := n - k) (by omega) (by omega)
    have hnk : n - (n - k) = k := by omega
    rw [hnk] at h2
    have hcomb : (z (n - k) * z (-(n - k)) - y (n - k) * y (-(n - k))) * x n =
        z (-(n - k)) * z (-k) * y n + y k * y (n - k) * z (-n) := by
      linear_combination z (-(n - k)) * h1 - y (n - k) * h2
    rw [mul_neg_eq_norm_sq hz (by omega), mul_neg_eq_norm_sq hy (by omega)] at hcomb
    exact hcomb
  have ha := aux (n - m) (by omega) (by omega)
  have hb := aux m hm1 hmn
  have hnm : n - (n - m) = m := by omega
  rw [hnm] at ha
  linear_combination ha - hb

/-- Second norm-squared difference identity
`((‖x m‖ : ℂ) ^ 2 - (‖z m‖ : ℂ) ^ 2) * y n = ((‖x (n - m)‖ : ℂ) ^ 2 - (‖z (n - m)‖ : ℂ) ^ 2) * y n`
for `1 ≤ m ≤ n - 1`. -/
theorem IsTrilinearSolution.norm_sq_sub_xz_mul_y {x y z : ℤ → ℂ}
    (hsol : IsTrilinearSolution x y z) (hx : IsHermitianSeq x) (hz : IsHermitianSeq z)
    {n m : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    ((‖x m‖ : ℂ) ^ 2 - (‖z m‖ : ℂ) ^ 2) * y n =
      ((‖x (n - m)‖ : ℂ) ^ 2 - (‖z (n - m)‖ : ℂ) ^ 2) * y n := by
  have h := hsol.symm1.norm_sq_sub_zy_mul_x hx hz.neg_comp_neg hm1 hmn
  simp only [norm_neg, hz.norm_neg] at h
  linear_combination -h

/-- Third norm-squared difference identity
`((‖x m‖ : ℂ) ^ 2 - (‖y m‖ : ℂ) ^ 2) * z n = ((‖x (n - m)‖ : ℂ) ^ 2 - (‖y (n - m)‖ : ℂ) ^ 2) * z n`
for `1 ≤ m ≤ n - 1`. -/
theorem IsTrilinearSolution.norm_sq_sub_xy_mul_z {x y z : ℤ → ℂ}
    (hsol : IsTrilinearSolution x y z) (hx : IsHermitianSeq x) (hy : IsHermitianSeq y)
    {n m : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    ((‖x m‖ : ℂ) ^ 2 - (‖y m‖ : ℂ) ^ 2) * z n =
      ((‖x (n - m)‖ : ℂ) ^ 2 - (‖y (n - m)‖ : ℂ) ^ 2) * z n :=
  hsol.symm2.norm_sq_sub_zy_mul_x hy hx hm1 hmn

/-! ### Classification under `0 < ‖x 1‖ + ‖y 1‖ + ‖z 1‖` -/

private lemma branch1_periodic_induction {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    (hx : IsHermitianSeq x) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    {n₀ : ℤ} (hn₀_ge2 : 2 ≤ n₀) (hx1 : ‖x 1‖ = 1) (hy1 : y 1 = 0) (hz1 : z 1 = 0)
    (hyn₀_ne : y n₀ ≠ 0) (hzn₀_ne : z n₀ ≠ 0) (hxn₀_ne : x (-n₀) ≠ 0)
    (hy_pred : y (n₀ - 1) = 0) (hx_pred : ‖x (n₀ - 1)‖ = 1) (hyz_n₀ : ‖y n₀‖ = ‖z n₀‖) :
    ∀ k : ℕ,
      ‖x ((k : ℤ) * n₀ + 1)‖ = 1 ∧
        y ((k : ℤ) * n₀ + 1) = 0 ∧
        z ((k : ℤ) * n₀ + 1) = 0 ∧
        ‖y (((k : ℤ) + 1) * n₀)‖ = ‖z (((k : ℤ) + 1) * n₀)‖ ∧
        z (((k : ℤ) + 1) * n₀) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    exact ⟨hx1, hy1, hz1, hyz_n₀, hzn₀_ne⟩
  | succ k ih =>
    rcases ih with ⟨_, hyk, hzk, hyzk_norm, hzk_ne⟩
    have hyk_neg : y (-((k : ℤ) * n₀ + 1)) = 0 := (hy.neg_eq_zero_iff _).mpr hyk
    have hzk_neg : z (-((k : ℤ) * n₀ + 1)) = 0 := (hz.neg_eq_zero_iff _).mpr hzk
    let N : ℤ := ((k : ℤ) + 1) * n₀ + 1
    have hzk1 : z N = 0 := by
      have heq := hsol.subsys_xz (n := N) (m := (k : ℤ) * n₀ + 1) (by nlinarith) (by nlinarith)
      have hsub : N - ((k : ℤ) * n₀ + 1) = n₀ := by dsimp [N]; ring
      rw [hsub] at heq
      simp only [hyk_neg, hzk_neg, zero_mul, zero_add, mul_zero, mul_eq_zero] at heq
      exact (hz.neg_eq_zero_iff N).mp (heq.resolve_left hyn₀_ne)
    have hyk1 : y N = 0 := by
      have heq := hsol.subsys_yz (n := N) (m := n₀) (by omega) (by dsimp [N]; nlinarith)
      have hsub : N - n₀ = (k : ℤ) * n₀ + 1 := by dsimp [N]; ring
      rw [hsub] at heq
      simp only [hyk, hzk1, mul_zero, sub_zero, neg_zero, zero_mul, mul_eq_zero] at heq
      exact heq.resolve_left hxn₀_ne
    have hxk1 : ‖x N‖ = 1 := by
      have heq := hsol.subsys_xy (n := N) (m := 1) (by omega) (by dsimp [N]; nlinarith)
      have hsub : N - 1 = ((k : ℤ) + 1) * n₀ := by dsimp [N]; ring
      rw [hsub, hyk1, mul_zero, sub_zero] at heq
      have hnorm := congrArg norm heq
      rw [norm_mul, norm_mul, hx1, one_mul, ← hyzk_norm] at hnorm
      have hy_pos : 0 < ‖y (((k : ℤ) + 1) * n₀)‖ := by
        rw [hyzk_norm]
        exact norm_pos_iff.mpr hzk_ne
      exact mul_left_cancel₀ hy_pos.ne' (hnorm.trans (mul_one _).symm)
    let M : ℤ := ((k : ℤ) + 2) * n₀
    have hyzM_norm : ‖y M‖ = ‖z M‖ := by
      have heq := hsol.subsys_yz (n := M) (m := N) (by dsimp [N]; nlinarith)
        (by dsimp [M, N]; nlinarith)
      have hsub : M - N = n₀ - 1 := by dsimp [M, N]; ring
      rw [hsub, hy_pred, neg_zero, zero_mul, sub_eq_zero] at heq
      have hnorm := congrArg norm heq
      rw [norm_mul, norm_mul, hx.norm_neg, hxk1, hx_pred, one_mul, one_mul] at hnorm
      exact hnorm
    have hzM_ne : z M ≠ 0 := by
      intro hzM
      have hyM : y M = 0 := by
        rw [← norm_eq_zero, hyzM_norm, norm_eq_zero]
        exact hzM
      have hyk_ne : y (((k : ℤ) + 1) * n₀) ≠ 0 := by
        rw [← norm_ne_zero_iff, hyzk_norm, norm_ne_zero_iff]
        exact hzk_ne
      have heq := hsol.subsys_yz (n := M) (m := n₀) (by omega) (by dsimp [M]; nlinarith)
      have hsub : M - n₀ = ((k : ℤ) + 1) * n₀ := by dsimp [M]; ring
      rw [hsub] at heq
      simp only [hyM, hzM, mul_zero, sub_zero] at heq
      exact mul_ne_zero (neg_ne_zero.mpr hyk_ne) hzn₀_ne heq.symm
    have hN_eq : (((k + 1 : ℕ) : ℤ) * n₀ + 1) = N := by
      dsimp only [N]
      push_cast
      rfl
    have hM_eq : ((((k + 1 : ℕ) : ℤ) + 1) * n₀) = M := by
      dsimp only [M]
      push_cast
      ring
    rw [hN_eq, hM_eq]
    exact ⟨hxk1, hyk1, hzk1, hyzM_norm, hzM_ne⟩

private lemma lemma_4_1_branch1 {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    (hx : IsHermitianSeq x) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    (hdec : HasL1Decay x y z) (hx1 : ‖x 1‖ = 1) (hy1 : y 1 = 0) (hz1 : z 1 = 0) :
    IsOneDimSeqSolution x y z := by
  classical
  have hx1_ne : x 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx1
    norm_num at hx1
  have hz_neg1 : z (-1) = 0 := (hz.neg_eq_zero_iff 1).mpr hz1
  by_cases hyz_pos : ∀ m : ℕ, 1 ≤ m → y m = 0 ∧ z m = 0
  · refine Or.inl fun n hn ↦ ?_
    by_cases hpos : 1 ≤ n
    · have hcast : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
      rw [← hcast]
      exact hyz_pos n.toNat (by omega)
    · have hneg : 1 ≤ (-n).toNat := by omega
      have hcast : (((-n).toNat : ℤ)) = -n := Int.toNat_of_nonneg (by omega)
      have hpair := hyz_pos (-n).toNat hneg
      rw [hcast, hy.neg_eq_zero_iff, hz.neg_eq_zero_iff] at hpair
      exact hpair
  · exfalso
    push Not at hyz_pos
    have hex : ∃ m : ℕ, 1 ≤ m ∧ ¬ (y m = 0 ∧ z m = 0) := by
      rcases hyz_pos with ⟨m, hm1, hnot⟩
      exact ⟨m, hm1, fun h ↦ hnot h.1 h.2⟩
    let n₀_nat : ℕ := Nat.find hex
    have hn₀_spec : 1 ≤ n₀_nat ∧ ¬ (y n₀_nat = 0 ∧ z n₀_nat = 0) := Nat.find_spec hex
    have hn₀_min : ∀ m : ℕ, m < n₀_nat → 1 ≤ m → y m = 0 ∧ z m = 0 := by
      intro m hm hm1
      by_contra hnot
      exact Nat.find_min hex hm ⟨hm1, hnot⟩
    have hn₀_ne1 : n₀_nat ≠ 1 := by
      intro h1
      apply hn₀_spec.2
      rw [h1]
      exact ⟨hy1, hz1⟩
    let n₀ : ℤ := (n₀_nat : ℤ)
    have hn₀_ge2 : 2 ≤ n₀ := by dsimp [n₀]; omega
    have hyn₀_ne : y n₀ ≠ 0 := by
      intro hyn₀
      have heq := hsol (1 - n₀) n₀ (by omega) (by omega) (by omega)
      have hsum : 1 - n₀ + n₀ = 1 := by omega
      rw [hsum] at heq
      simp only [hyn₀, hy1, mul_zero, zero_mul, zero_sub, add_zero, neg_eq_zero,
        mul_eq_zero] at heq
      exact hn₀_spec.2 ⟨hyn₀, heq.resolve_left hx1_ne⟩
    have hzn₀_ne : z n₀ ≠ 0 := by
      intro hzn₀
      have heq := hsol 1 n₀ (by omega) (by omega) (by omega)
      simp only [hzn₀, hz_neg1, mul_zero, sub_zero, add_zero, mul_eq_zero] at heq
      exact hyn₀_ne (heq.resolve_left hx1_ne)
    have hxn₀_ne : x (-n₀) ≠ 0 := by
      intro hxn₀
      have hxn₀' : x n₀ = 0 := (hx.neg_eq_zero_iff n₀).mp hxn₀
      have heq := hsol.subsys_yz (n := 2 * n₀) (m := n₀) (by omega) (by omega)
      have hsub : 2 * n₀ - n₀ = n₀ := by omega
      rw [hsub] at heq
      simp only [hxn₀, hxn₀', zero_mul, sub_zero] at heq
      exact mul_ne_zero (neg_ne_zero.mpr hyn₀_ne) hzn₀_ne heq.symm
    have hy_pred : y (n₀ - 1) = 0 := by
      have hcast : n₀ - 1 = ((n₀_nat - 1 : ℕ) : ℤ) := by dsimp [n₀]; omega
      rw [hcast]
      exact (hn₀_min (n₀_nat - 1) (by omega) (by omega)).1
    have hnorm_pred_and_yn₀ : ‖x (n₀ - 1)‖ = 1 ∧ ‖y n₀‖ = ‖z n₀‖ := by
      have heq1 := hsol.subsys_yz (n := n₀) (m := 1) (by omega) (by omega)
      rw [hz1, mul_zero, sub_eq_zero] at heq1
      have hnorm1 : ‖y n₀‖ = ‖x (n₀ - 1)‖ * ‖z n₀‖ := by
        have := congrArg norm heq1
        rw [norm_mul, norm_mul, hx.norm_neg, hx1, one_mul] at this
        exact this
      have heq2 := hsol.subsys_yz (n := n₀) (m := n₀ - 1) (by omega) (by omega)
      have hsub : n₀ - (n₀ - 1) = 1 := by omega
      rw [hsub, hy1, neg_zero, zero_mul, sub_eq_zero] at heq2
      have hnorm2 : ‖x (n₀ - 1)‖ * ‖y n₀‖ = ‖z n₀‖ := by
        have := congrArg norm heq2
        rw [norm_mul, norm_mul, hx.norm_neg, hx1, one_mul] at this
        exact this
      have hzn₀_pos : 0 < ‖z n₀‖ := norm_pos_iff.mpr hzn₀_ne
      have hx_nonneg : 0 ≤ ‖x (n₀ - 1)‖ := norm_nonneg _
      have hx_sq : ‖x (n₀ - 1)‖ ^ 2 * ‖z n₀‖ = 1 * ‖z n₀‖ := by nlinarith
      have hx_sq1 : ‖x (n₀ - 1)‖ ^ 2 = 1 := mul_right_cancel₀ hzn₀_pos.ne' hx_sq
      have hx_eq1 : ‖x (n₀ - 1)‖ = 1 := by nlinarith
      exact ⟨hx_eq1, by rw [hnorm1, hx_eq1, one_mul]⟩
    have hind := branch1_periodic_induction hsol hx hy hz hn₀_ge2 hx1 hy1 hz1 hyn₀_ne hzn₀_ne
      hxn₀_ne hy_pred hnorm_pred_and_yn₀.1 hnorm_pred_and_yn₀.2
    let g : ℕ → ℕ := fun k ↦ k * n₀_nat
    have hg_inj : Function.Injective g := fun a b hab ↦
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < n₀_nat) hab
    have hsum_one : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine (hdec.summable_left.comp_injective hg_inj).congr fun k ↦ ?_
      dsimp only [Function.comp, g]
      have hk1 := (hind k).1
      dsimp only [n₀] at hk1
      rw [Nat.cast_mul]
      exact hk1
    have h10 : (1 : ℝ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hsum_one.tendsto_atTop_zero
    norm_num at h10

private lemma branch2_equal_pos_norms {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    (hx : IsHermitianSeq x) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    (hdec : HasL1Decay x y z) (hx1 : ‖x 1‖ = 1) (hy1 : y 1 ≠ 0) (hz1 : z 1 ≠ 0) :
    (∀ k : ℕ, 0 < ‖x ((k : ℤ) + 1)‖) ∧
      (∀ k : ℕ, ‖y ((k : ℤ) + 1)‖ = ‖x ((k : ℤ) + 1)‖) ∧
      (∀ k : ℕ, ‖z ((k : ℤ) + 1)‖ = ‖x ((k : ℤ) + 1)‖) := by
  have hx1_ne : x 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx1
    norm_num at hx1
  have htwo_imp_three : ∀ n : ℤ, 1 ≤ n →
      (x n ≠ 0 ∧ y n ≠ 0 → z n ≠ 0) ∧
      (y n ≠ 0 ∧ z n ≠ 0 → x n ≠ 0) ∧
      (x n ≠ 0 ∧ z n ≠ 0 → y n ≠ 0) := by
    intro n hn
    have hsub : 2 * n - n = n := by omega
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hxn, hyn⟩ hzn
      have heq := hsol.subsys_xy (n := 2 * n) (m := n) hn (by omega)
      have hzn_neg : z (-n) = 0 := (hz.neg_eq_zero_iff n).mpr hzn
      rw [hsub] at heq
      simp only [hzn, hzn_neg, zero_mul, sub_zero] at heq
      exact mul_ne_zero hxn hyn heq.symm
    · rintro ⟨hyn, hzn⟩ hxn
      have heq := hsol.subsys_yz (n := 2 * n) (m := n) hn (by omega)
      have hxn_neg : x (-n) = 0 := (hx.neg_eq_zero_iff n).mpr hxn
      rw [hsub] at heq
      simp only [hxn, hxn_neg, zero_mul, sub_zero] at heq
      exact mul_ne_zero (neg_ne_zero.mpr hyn) hzn heq.symm
    · rintro ⟨hxn, hzn⟩ hyn
      have heq := hsol.subsys_xz (n := 2 * n) (m := n) hn (by omega)
      have hyn_neg : y (-n) = 0 := (hy.neg_eq_zero_iff n).mpr hyn
      rw [hsub] at heq
      simp only [hyn, hyn_neg, zero_mul, add_zero] at heq
      have hzn_neg : z (-n) ≠ 0 := mt (hz.neg_eq_zero_iff n).mp hzn
      exact mul_ne_zero hxn hzn_neg heq.symm
  have hall_ne : ∀ k : ℕ,
      x ((k : ℤ) + 1) ≠ 0 ∧ y ((k : ℤ) + 1) ≠ 0 ∧ z ((k : ℤ) + 1) ≠ 0 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add]
      exact ⟨hx1_ne, hy1, hz1⟩
    | succ k ih =>
      rcases ih with ⟨hxk, hyk, _⟩
      let N : ℤ := (k : ℤ) + 1
      have hN1 : 1 ≤ N := by omega
      have hcast : (((k + 1 : ℕ) : ℤ) + 1) = N + 1 := by dsimp [N]
      rw [hcast]
      have hor_xy : x (N + 1) ≠ 0 ∨ y (N + 1) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have heq := hsol.subsys_xy (n := N + 1) (m := 1) (by omega) (by omega)
        have hsub : N + 1 - 1 = N := by omega
        rw [hsub] at heq
        simp only [hboth.1, hboth.2, mul_zero, sub_zero] at heq
        exact mul_ne_zero hx1_ne hyk heq.symm
      have hor_yz : y (N + 1) ≠ 0 ∨ z (N + 1) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have heq := hsol.subsys_yz (n := N + 1) (m := 1) (by omega) (by omega)
        have hsub : N + 1 - 1 = N := by omega
        rw [hsub] at heq
        simp only [hboth.1, hboth.2, mul_zero, sub_zero] at heq
        exact mul_ne_zero (neg_ne_zero.mpr hyk) hz1 heq.symm
      have hor_xz : x (N + 1) ≠ 0 ∨ z (N + 1) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have heq := hsol.subsys_xz (n := N + 1) (m := 1) (by omega) (by omega)
        have hsub : N + 1 - 1 = N := by omega
        have hzN1_neg : z (-(N + 1)) = 0 := (hz.neg_eq_zero_iff (N + 1)).mpr hboth.2
        rw [hsub] at heq
        simp only [hboth.1, hzN1_neg, mul_zero, add_zero] at heq
        have hz1_neg : z (-1) ≠ 0 := mt (hz.neg_eq_zero_iff 1).mp hz1
        exact mul_ne_zero hxk hz1_neg heq.symm
      have h3 := htwo_imp_three (N + 1) (by omega)
      rcases hor_xy with hxN1 | hyN1
      · rcases hor_yz with hyN1 | hzN1
        · exact ⟨hxN1, hyN1, h3.1 ⟨hxN1, hyN1⟩⟩
        · exact ⟨hxN1, h3.2.2 ⟨hxN1, hzN1⟩, hzN1⟩
      · rcases hor_xz with hxN1 | hzN1
        · exact ⟨hxN1, hyN1, h3.1 ⟨hxN1, hyN1⟩⟩
        · exact ⟨h3.2.1 ⟨hyN1, hzN1⟩, hyN1, hzN1⟩
  have hnorm_xz_const : ∀ k : ℕ,
      ‖x ((k : ℤ) + 1)‖ ^ 2 - ‖z ((k : ℤ) + 1)‖ ^ 2 = ‖x 1‖ ^ 2 - ‖z 1‖ ^ 2 := by
    intro k
    have heq := hsol.norm_sq_sub_xz_mul_y hx hz (n := (k : ℤ) + 2) (m := 1) (by omega) (by omega)
    have hsub : (k : ℤ) + 2 - 1 = (k : ℤ) + 1 := by omega
    rw [hsub] at heq
    have hy_ne : y ((k : ℤ) + 2) ≠ 0 := by
      have := (hall_ne (k + 1)).2.1
      push_cast at this
      have h2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rwa [h2] at this
    exact Complex.ofReal_inj.mp (by push_cast; exact (mul_right_cancel₀ hy_ne heq).symm)
  have hnorm_xy_const : ∀ k : ℕ,
      ‖x ((k : ℤ) + 1)‖ ^ 2 - ‖y ((k : ℤ) + 1)‖ ^ 2 = ‖x 1‖ ^ 2 - ‖y 1‖ ^ 2 := by
    intro k
    have heq := hsol.norm_sq_sub_xy_mul_z hx hy (n := (k : ℤ) + 2) (m := 1) (by omega) (by omega)
    have hsub : (k : ℤ) + 2 - 1 = (k : ℤ) + 1 := by omega
    rw [hsub] at heq
    have hz_ne : z ((k : ℤ) + 2) ≠ 0 := by
      have := (hall_ne (k + 1)).2.2
      push_cast at this
      have h2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rwa [h2] at this
    exact Complex.ofReal_inj.mp (by push_cast; exact (mul_right_cancel₀ hz_ne heq).symm)
  have htx := hdec.summable_left.tendsto_atTop_zero
  have hty := hdec.summable_mid.tendsto_atTop_zero
  have htz := hdec.summable_right.tendsto_atTop_zero
  have hxz0 : ‖x 1‖ ^ 2 - ‖z 1‖ ^ 2 = 0 := by
    have ht1 := (htx.pow 2).sub (htz.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self] at ht1
    have ht2 : Filter.Tendsto
        (fun k : ℕ ↦ ‖x ((k : ℤ) + 1)‖ ^ 2 - ‖z ((k : ℤ) + 1)‖ ^ 2)
        Filter.atTop (nhds (‖x 1‖ ^ 2 - ‖z 1‖ ^ 2)) := by
      simp_rw [hnorm_xz_const]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht2 ht1
  have hxy0 : ‖x 1‖ ^ 2 - ‖y 1‖ ^ 2 = 0 := by
    have ht1 := (htx.pow 2).sub (hty.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self] at ht1
    have ht2 : Filter.Tendsto
        (fun k : ℕ ↦ ‖x ((k : ℤ) + 1)‖ ^ 2 - ‖y ((k : ℤ) + 1)‖ ^ 2)
        Filter.atTop (nhds (‖x 1‖ ^ 2 - ‖y 1‖ ^ 2)) := by
      simp_rw [hnorm_xy_const]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht2 ht1
  have hr_pos : ∀ k : ℕ, 0 < ‖x ((k : ℤ) + 1)‖ := fun k ↦ norm_pos_iff.mpr (hall_ne k).1
  refine ⟨hr_pos, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hsq := (hnorm_xy_const k).trans hxy0
    have h1 := (hr_pos k).le
    have h2 : 0 ≤ ‖y ((k : ℤ) + 1)‖ := norm_nonneg _
    nlinarith
  · have hsq := (hnorm_xz_const k).trans hxz0
    have h1 := (hr_pos k).le
    have h2 : 0 ≤ ‖z ((k : ℤ) + 1)‖ := norm_nonneg _
    nlinarith

private lemma lemma_4_1_branch2_false {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    (hx : IsHermitianSeq x) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    (hdec : HasL1Decay x y z) (hx1 : ‖x 1‖ = 1) (hy1 : y 1 ≠ 0) (hz1 : z 1 ≠ 0) :
    False := by
  rcases branch2_equal_pos_norms hsol hx hy hz hdec hx1 hy1 hz1 with
    ⟨hr_pos, hy_norm, hz_norm⟩
  let r : ℕ → ℝ := fun k ↦ ‖x ((k : ℤ) + 1)‖
  have hy1_norm : ‖y 1‖ = 1 := by simpa [hx1] using hy_norm 0
  have hz1_norm : ‖z 1‖ = 1 := by simpa [hx1] using hz_norm 0
  have hrec : ∀ k : ℕ, 1 ≤ k → r k < 1 → r k ≤ (1 + r k) * r (k + 1) := by
    intro k hk1 hrk_lt1
    let N : ℤ := (k : ℤ) + 1
    have eq1 := hsol.subsys_xy (n := N + 1) (m := 1) (by omega) (by dsimp [N]; omega)
    have eq2 := hsol.subsys_xy (n := N + 1) (m := N) (by dsimp [N]; omega) (by omega)
    have hsub1 : N + 1 - 1 = N := by omega
    have hsub2 : N + 1 - N = 1 := by omega
    rw [hsub1] at eq1
    rw [hsub2] at eq2
    have hcomb : (z 1 * z (-1) - z N * z (-N)) * x (N + 1) =
        y 1 * z (-1) * x N - x 1 * y N * z (-N) := by
      linear_combination z (-1) * eq2 - z (-N) * eq1
    rw [mul_neg_eq_norm_sq hz one_ne_zero, mul_neg_eq_norm_sq hz (by dsimp [N]; omega),
      hz1_norm, hz_norm k] at hcomb
    have hcomb' : ((1 - r k ^ 2 : ℝ) : ℂ) * x (N + 1) =
        y 1 * z (-1) * x N - x 1 * y N * z (-N) := by
      dsimp [r]
      push_cast
      simpa using hcomb
    have hnorm_eq := congrArg norm hcomb'
    have h1_sub_pos : 0 < 1 - r k ^ 2 := by
      have : 0 < r k := hr_pos k
      nlinarith
    have hrk1_eq : ‖x (N + 1)‖ = r (k + 1) := by
      dsimp only [r, N]
      have hidx : (k : ℤ) + 1 + 1 = ((k + 1 : ℕ) : ℤ) + 1 := by omega
      rw [hidx]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1_sub_pos.le, hrk1_eq] at hnorm_eq
    have hrev : ‖y 1 * z (-1) * x N‖ - ‖x 1 * y N * z (-N)‖ ≤
        ‖y 1 * z (-1) * x N - x 1 * y N * z (-N)‖ := norm_sub_norm_le _ _
    have hterm1 : ‖y 1 * z (-1) * x N‖ = r k := by
      rw [norm_mul, norm_mul, hy1_norm, hz.norm_neg, hz1_norm]
      dsimp [r, N]
      ring
    have hterm2 : ‖x 1 * y N * z (-N)‖ = r k ^ 2 := by
      rw [norm_mul, norm_mul, hx1, hz.norm_neg, hy_norm k, hz_norm k]
      dsimp [r]
      ring
    rw [hterm1, hterm2, ← hnorm_eq] at hrev
    have h1_sub_r : 0 < 1 - r k := by linarith
    nlinarith
  have htx : Filter.Tendsto r Filter.atTop (nhds 0) := hdec.summable_left.tendsto_atTop_zero
  have hev : ∀ᶠ k in Filter.atTop, r k < 1 := htx.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K₀, hK₀⟩
  let k₀ : ℕ := max K₀ 1
  have hk₀_lt1 : ∀ k : ℕ, k₀ ≤ k → r k < 1 := fun k hk ↦ hK₀ k ((le_max_left K₀ 1).trans hk)
  have hexp_sum_le : ∀ m : ℕ,
      r k₀ ≤ Real.exp (∑ j ∈ Finset.Ico k₀ (k₀ + m), r j) * r (k₀ + m) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      have hk₀_ge1 : 1 ≤ k₀ := le_max_right K₀ 1
      have hstep := hrec (k₀ + m) (by omega) (hk₀_lt1 (k₀ + m) (by omega))
      have h1_exp : 1 + r (k₀ + m) ≤ Real.exp (r (k₀ + m)) := by
        linarith [Real.add_one_le_exp (r (k₀ + m))]
      have hstep_exp : r (k₀ + m) ≤ Real.exp (r (k₀ + m)) * r (k₀ + m + 1) :=
        hstep.trans (mul_le_mul_of_nonneg_right h1_exp (hr_pos (k₀ + m + 1)).le)
      have hmul := mul_le_mul_of_nonneg_left hstep_exp
        (Real.exp_nonneg (∑ j ∈ Finset.Ico k₀ (k₀ + m), r j))
      have hico : k₀ + (m + 1) = (k₀ + m) + 1 := by omega
      rw [hico, Finset.sum_Ico_succ_top (by omega : k₀ ≤ k₀ + m), Real.exp_add, mul_assoc]
      exact ih.trans hmul
  have hr_sum : Summable r := hdec.summable_left
  let M : ℝ := Real.exp (∑' j : ℕ, r j)
  have hbound : ∀ m : ℕ, r k₀ ≤ M * r (k₀ + m) := by
    intro m
    have hsum_le : ∑ j ∈ Finset.Ico k₀ (k₀ + m), r j ≤ ∑' j : ℕ, r j :=
      hr_sum.sum_le_tsum (Finset.Ico k₀ (k₀ + m)) (fun j _ ↦ (hr_pos j).le)
    have hexp_le : Real.exp (∑ j ∈ Finset.Ico k₀ (k₀ + m), r j) ≤ M :=
      Real.exp_le_exp.mpr hsum_le
    exact (hexp_sum_le m).trans (mul_le_mul_of_nonneg_right hexp_le (hr_pos (k₀ + m)).le)
  have ht_shift : Filter.Tendsto (fun m : ℕ ↦ r (k₀ + m)) Filter.atTop (nhds 0) := by
    have heq : (fun m : ℕ ↦ r (k₀ + m)) = fun m : ℕ ↦ r (m + k₀) := by
      ext m
      rw [add_comm]
    rw [heq]
    exact (Filter.tendsto_add_atTop_iff_nat k₀).mpr htx
  have ht_rhs : Filter.Tendsto (fun m : ℕ ↦ M * r (k₀ + m)) Filter.atTop (nhds 0) := by
    simpa using ht_shift.const_mul M
  have hrk₀_le : r k₀ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds ht_rhs hbound
  linarith [hr_pos k₀]

private lemma lemma_4_1_of_x_one_ne_zero {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    (hx : IsHermitianSeq x) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    (hdec : HasL1Decay x y z) (hx1_ne : x 1 ≠ 0) :
    IsOneDimSeqSolution x y z := by
  have hx1_pos : 0 < ‖x 1‖ := norm_pos_iff.mpr hx1_ne
  let a : ℝ := (‖x 1‖)⁻¹
  have ha_ne : a ≠ 0 := inv_ne_zero hx1_pos.ne'
  let x' : ℤ → ℂ := a • x
  let y' : ℤ → ℂ := a • y
  let z' : ℤ → ℂ := a • z
  have hsol' : IsTrilinearSolution x' y' z' := hsol.smul_real a
  have hx' : IsHermitianSeq x' := hx.smul_real a
  have hy' : IsHermitianSeq y' := hy.smul_real a
  have hz' : IsHermitianSeq z' := hz.smul_real a
  have hdec' : HasL1Decay x' y' z' := hdec.smul_real a
  have hx'1_norm : ‖x' 1‖ = 1 := by
    change ‖a • x 1‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx1_pos.le), inv_mul_cancel₀ hx1_pos.ne']
  have hx'1_ne : x' 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx'1_norm
    norm_num at hx'1_norm
  have halt : (y' 1 = 0 ∧ z' 1 = 0) ∨ (y' 1 ≠ 0 ∧ z' 1 ≠ 0) := by
    by_cases hz'1 : z' 1 = 0
    · left
      refine ⟨?_, hz'1⟩
      have hz'_neg1 : z' (-1) = 0 := (hz'.neg_eq_zero_iff 1).mpr hz'1
      have heq := hsol' 1 1 one_ne_zero one_ne_zero (by omega)
      simp only [hz'1, hz'_neg1, mul_zero, sub_zero, add_zero, mul_eq_zero] at heq
      exact heq.resolve_left hx'1_ne
    · by_cases hy'1 : y' 1 = 0
      · exfalso
        have hy'_neg1 : y' (-1) = 0 := (hy'.neg_eq_zero_iff 1).mpr hy'1
        have heq := hsol' 2 (-1) (by omega) (by omega) (by omega)
        have hsum : (2 : ℤ) + -1 = 1 := by omega
        rw [hsum] at heq
        simp only [hy'1, hy'_neg1, mul_zero, zero_mul, zero_sub, add_zero, neg_eq_zero,
          mul_eq_zero] at heq
        exact hz'1 ((hz'.neg_eq_zero_iff 1).mp (heq.resolve_left hx'1_ne))
      · exact Or.inr ⟨hy'1, hz'1⟩
  have h1d' : IsOneDimSeqSolution x' y' z' := by
    rcases halt with ⟨hy'1, hz'1⟩ | ⟨hy'1, hz'1⟩
    · exact lemma_4_1_branch1 hsol' hx' hy' hz' hdec' hx'1_norm hy'1 hz'1
    · exact False.elim (lemma_4_1_branch2_false hsol' hx' hy' hz' hdec' hx'1_norm hy'1 hz'1)
  exact h1d'.of_smul_real ha_ne

/-- Every conjugate-symmetric `ℓ¹`-decaying solution of the trilinear sequence system satisfying
`0 < ‖x 1‖ + ‖y 1‖ + ‖z 1‖` is one-dimensional. -/
theorem lemma_4_1 {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    (hx : IsHermitianSeq x) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    (hdec : HasL1Decay x y z) (h1 : 0 < ‖x 1‖ + ‖y 1‖ + ‖z 1‖) :
    IsOneDimSeqSolution x y z := by
  by_cases hx1 : x 1 ≠ 0
  · exact lemma_4_1_of_x_one_ne_zero hsol hx hy hz hdec hx1
  · push Not at hx1
    by_cases hy1 : y 1 ≠ 0
    · exact isOneDimSeqSolution_symm1_iff.mp
        (lemma_4_1_of_x_one_ne_zero hsol.symm1 hy hx hz.neg_comp_neg (hdec.symm1 hz) hy1)
    · push Not at hy1
      have hz1 : z 1 ≠ 0 := by
        intro hz1
        rw [hx1, hy1, hz1, norm_zero, add_zero, add_zero] at h1
        exact lt_irrefl 0 h1
      exact isOneDimSeqSolution_symm2_iff.mp
        (lemma_4_1_of_x_one_ne_zero hsol.symm2 hz hy hx hdec.symm2 hz1)

/-! ### Full classification and subtype formulation -/

private lemma exists_min_pos_ne_zero {w : ℤ → ℂ} (hw : IsHermitianSeq w)
    (hnw : ¬ (∀ n : ℤ, n ≠ 0 → w n = 0)) :
    ∃ p : ℤ, 1 ≤ p ∧ w p ≠ 0 ∧ ∀ k : ℤ, 1 ≤ k → k < p → w k = 0 := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ w m ≠ 0 := by
    push Not at hnw
    rcases hnw with ⟨n, hn, hwn⟩
    by_cases hpos : 1 ≤ n
    · refine ⟨n.toNat, by omega, ?_⟩
      have hcast : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
      rwa [hcast]
    · refine ⟨(-n).toNat, by omega, ?_⟩
      have hcast : (((-n).toNat : ℤ)) = -n := Int.toNat_of_nonneg (by omega)
      rw [hcast]
      exact mt (hw.neg_eq_zero_iff n).mp hwn
  let p_nat : ℕ := Nat.find hex
  refine ⟨p_nat, Nat.one_le_cast.mpr (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro k hk1 hkp
  have hcast : ((k.toNat : ℤ)) = k := Int.toNat_of_nonneg (by omega)
  rw [← hcast]
  by_contra hwk
  exact Nat.find_min hex (by omega : k.toNat < p_nat) ⟨by omega, hwk⟩

private lemma false_of_ordered_min_indices {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    (hx : IsHermitianSeq x) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    (hdec : HasL1Decay x y z) {p q r : ℤ} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hxp : x p ≠ 0) (hyq : y q ≠ 0) (hz_min : ∀ k : ℤ, 1 ≤ k → k < r → z k = 0) :
    False := by
  have hq : 1 ≤ q := hp.trans hpq
  have hq_ne : q ≠ 0 := by omega
  have h1d := lemma_4_1 (hsol.comp_mul hq_ne) (hx.comp_mul hq_ne) (hy.comp_mul hq_ne)
    (hz.comp_mul hq_ne) (hdec.comp_mul hq) (by
      simp only [mul_one]
      have hyq_pos : 0 < ‖y q‖ := norm_pos_iff.mpr hyq
      have hxq_nn : 0 ≤ ‖x q‖ := norm_nonneg _
      have hzq_nn : 0 ≤ ‖z q‖ := norm_nonneg _
      linarith)
  have hzq : z q = 0 := by
    rcases h1d with h1 | h2 | h3
    · exact absurd (by simpa using (h1 1 one_ne_zero).1) hyq
    · simpa using (h2 1 one_ne_zero).2
    · exact absurd (by simpa using (h3 1 one_ne_zero).2) hyq
  have hzp_neg : z (-p) = 0 := by
    rw [hz.neg_eq_zero_iff]
    rcases hpq.eq_or_lt with rfl | hlt
    · exact hzq
    · exact hz_min p hp (hlt.trans_le hqr)
  have heq := hsol p q (by omega) hq_ne (by omega)
  simp only [hzq, hzp_neg, mul_zero, sub_zero, add_zero] at heq
  exact mul_ne_zero hxp hyq heq

private lemma false_of_first_min_le {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    (hx : IsHermitianSeq x) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    (hdec : HasL1Decay x y z) {p q r : ℤ} (hp : 1 ≤ p) (hpq : p ≤ q) (hpr : p ≤ r)
    (hxp : x p ≠ 0) (hyq : y q ≠ 0) (hzr : z r ≠ 0)
    (hy_min : ∀ k : ℤ, 1 ≤ k → k < q → y k = 0)
    (hz_min : ∀ k : ℤ, 1 ≤ k → k < r → z k = 0) :
    False := by
  rcases le_total q r with hqr | hrq
  · exact false_of_ordered_min_indices hsol hx hy hz hdec hp hpq hqr hxp hyq hz_min
  · have hxp' : -x (-p) ≠ 0 := by
      rw [neg_ne_zero]
      exact mt (hx.neg_eq_zero_iff p).mp hxp
    exact false_of_ordered_min_indices hsol.symm3 hx.neg_comp_neg hz hy (hdec.symm3 hx)
      hp hpr hrq hxp' hzr hy_min

/-- Every conjugate-symmetric `ℓ¹`-decaying solution of the trilinear sequence system on nonzero
integers is one-dimensional. -/
theorem theorem_1_3 {x y z : ℤ → ℂ} (hsol : IsTrilinearSolution x y z)
    (hx : IsHermitianSeq x) (hy : IsHermitianSeq y) (hz : IsHermitianSeq z)
    (hdec : HasL1Decay x y z) :
    IsOneDimSeqSolution x y z := by
  by_contra hnot1d
  rcases exists_min_pos_ne_zero hx (fun hx0 ↦
      hnot1d (hsol.isOneDimSeqSolution_of_x_eq_zero hy hx0)) with ⟨p, hp, hxp, hx_min⟩
  rcases exists_min_pos_ne_zero hy (fun hy0 ↦
      hnot1d (hsol.isOneDimSeqSolution_of_y_eq_zero hz hy0)) with ⟨q, hq, hyq, hy_min⟩
  rcases exists_min_pos_ne_zero hz (fun hz0 ↦
      hnot1d (hsol.isOneDimSeqSolution_of_z_eq_zero hy hz0)) with ⟨r, hr, hzr, hz_min⟩
  rcases le_total p q with hpq | hqp
  · rcases le_total p r with hpr | hrp
    · exact false_of_first_min_le hsol hx hy hz hdec hp hpq hpr hxp hyq hzr hy_min hz_min
    · exact false_of_first_min_le hsol.symm2 hz hy hx hdec.symm2 hr (hrp.trans hpq) hrp
        hzr hyq hxp hy_min hx_min
  · rcases le_total q r with hqr | hrq
    · have hz_neg_r : -z (-r) ≠ 0 := by
        rw [neg_ne_zero]
        exact mt (hz.neg_eq_zero_iff r).mp hzr
      have hz_neg_min : ∀ k : ℤ, 1 ≤ k → k < r → -z (-k) = 0 := by
        intro k hk1 hkr
        rw [neg_eq_zero, hz.neg_eq_zero_iff]
        exact hz_min k hk1 hkr
      exact false_of_first_min_le hsol.symm1 hy hx hz.neg_comp_neg (hdec.symm1 hz)
        hq hqp hqr hyq hxp hz_neg_r hx_min hz_neg_min
    · exact false_of_first_min_le hsol.symm2 hz hy hx hdec.symm2 hr hrq (hrq.trans hqp)
        hzr hyq hxp hy_min hx_min

/-- Subtype formulation on `{n : ℤ // n ≠ 0} → ℂ`: every conjugate-symmetric `ℓ¹`-decaying
solution of the trilinear sequence system on `ℤ \ {0}` has at least two identically zero component
sequences. -/
theorem theorem_1_3_subtype {x y z : {n : ℤ // n ≠ 0} → ℂ}
    (hsol : ∀ (n₁ n₂ : {n : ℤ // n ≠ 0}) (h12 : n₁.1 + n₂.1 ≠ 0),
      x n₁ * y n₂ - x ⟨n₁.1 + n₂.1, h12⟩ * z n₂ +
        y ⟨n₁.1 + n₂.1, h12⟩ * z ⟨-n₁.1, neg_ne_zero.mpr n₁.2⟩ = 0)
    (hx : ∀ n : {n : ℤ // n ≠ 0}, x ⟨-n.1, neg_ne_zero.mpr n.2⟩ = starRingEnd ℂ (x n))
    (hy : ∀ n : {n : ℤ // n ≠ 0}, y ⟨-n.1, neg_ne_zero.mpr n.2⟩ = starRingEnd ℂ (y n))
    (hz : ∀ n : {n : ℤ // n ≠ 0}, z ⟨-n.1, neg_ne_zero.mpr n.2⟩ = starRingEnd ℂ (z n))
    (hdec : Summable (fun n : ℕ ↦
      ‖x ⟨(n : ℤ) + 1, (Nat.cast_add_one_pos n).ne'⟩‖ +
        ‖y ⟨(n : ℤ) + 1, (Nat.cast_add_one_pos n).ne'⟩‖ +
        ‖z ⟨(n : ℤ) + 1, (Nat.cast_add_one_pos n).ne'⟩‖)) :
    (∀ n : {n : ℤ // n ≠ 0}, y n = 0 ∧ z n = 0) ∨
      (∀ n : {n : ℤ // n ≠ 0}, x n = 0 ∧ z n = 0) ∨
      (∀ n : {n : ℤ // n ≠ 0}, x n = 0 ∧ y n = 0) := by
  let extSeq : ({n : ℤ // n ≠ 0} → ℂ) → ℤ → ℂ :=
    fun w n ↦ if hn : n ≠ 0 then w ⟨n, hn⟩ else 0
  have hext : ∀ (w : {n : ℤ // n ≠ 0} → ℂ) (n : ℤ) (hn : n ≠ 0), extSeq w n = w ⟨n, hn⟩ := by
    intro w n hn
    dsimp only [extSeq]
    split_ifs
    rfl
  have hsol' : IsTrilinearSolution (extSeq x) (extSeq y) (extSeq z) := by
    intro n₁ n₂ hn₁ hn₂ hn₁₂
    rw [hext x n₁ hn₁, hext y n₂ hn₂, hext x (n₁ + n₂) hn₁₂, hext z n₂ hn₂,
      hext y (n₁ + n₂) hn₁₂, hext z (-n₁) (neg_ne_zero.mpr hn₁)]
    exact hsol ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ hn₁₂
  have hx' : IsHermitianSeq (extSeq x) := fun n hn ↦ by
    rw [hext x (-n) (neg_ne_zero.mpr hn), hext x n hn]
    exact hx ⟨n, hn⟩
  have hy' : IsHermitianSeq (extSeq y) := fun n hn ↦ by
    rw [hext y (-n) (neg_ne_zero.mpr hn), hext y n hn]
    exact hy ⟨n, hn⟩
  have hz' : IsHermitianSeq (extSeq z) := fun n hn ↦ by
    rw [hext z (-n) (neg_ne_zero.mpr hn), hext z n hn]
    exact hz ⟨n, hn⟩
  have hdec' : HasL1Decay (extSeq x) (extSeq y) (extSeq z) := by
    refine hdec.congr fun n ↦ ?_
    have hn : ((n : ℤ) + 1) ≠ 0 := (Nat.cast_add_one_pos n).ne'
    rw [hext x _ hn, hext y _ hn, hext z _ hn]
  rcases theorem_1_3 hsol' hx' hy' hz' hdec' with h1 | h2 | h3
  · refine Or.inl fun ⟨n, hn⟩ ↦ ?_
    have hp := h1 n hn
    rwa [hext y n hn, hext z n hn] at hp
  · refine Or.inr (Or.inl fun ⟨n, hn⟩ ↦ ?_)
    have hp := h2 n hn
    rwa [hext x n hn, hext z n hn] at hp
  · refine Or.inr (Or.inr fun ⟨n, hn⟩ ↦ ?_)
    have hp := h3 n hn
    rwa [hext x n hn, hext y n hn] at hp

/-- Non-vacuous geometric-decay witness `x n = ((2 : ℂ)⁻¹) ^ n.natAbs`, `y = 0`, `z = 0`
satisfying the trilinear sequence equation, conjugate-symmetry parity, `ℓ¹` decay, and
`0 < ‖x 1‖ + ‖y 1‖ + ‖z 1‖`, with every nonzero term of `x` nonvanishing. -/
theorem exists_nontrivial_trilinearSolution :
    ∃ x y z : ℤ → ℂ, IsTrilinearSolution x y z ∧
      IsHermitianSeq x ∧ IsHermitianSeq y ∧ IsHermitianSeq z ∧
      HasL1Decay x y z ∧ 0 < ‖x 1‖ + ‖y 1‖ + ‖z 1‖ ∧ ∀ n : ℤ, n ≠ 0 → x n ≠ 0 := by
  let x : ℤ → ℂ := fun n ↦ ((2 : ℂ)⁻¹) ^ n.natAbs
  refine ⟨x, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsOneDimSeqSolution.isTrilinearSolution (Or.inl fun _ _ ↦ ⟨rfl, rfl⟩)
  · intro n _
    dsimp [x]
    rw [Int.natAbs_neg, map_pow, map_inv₀, map_ofNat]
  · intro _ _
    simp
  · intro _ _
    simp
  · dsimp [HasL1Decay, x]
    have hgeom : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by positivity) (by norm_num))
    refine hgeom.congr fun n ↦ ?_
    have hnat : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    simp only [norm_zero, add_zero, hnat, norm_pow, norm_inv, Complex.norm_ofNat]
  · dsimp [x]
    norm_num
  · intro n _
    dsimp [x]
    exact pow_ne_zero _ (inv_ne_zero two_ne_zero)

end Papers.arxiv_2011_09603
