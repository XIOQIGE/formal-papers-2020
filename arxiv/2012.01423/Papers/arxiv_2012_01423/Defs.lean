module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. B. Paris, "On some F\'ejer-type
   trigonometric sums", arXiv:2012.01423, https://arxiv.org/abs/2012.01423. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fejér-Type Trigonometric Sums: Core Definitions, Symmetries, and Derivatives

Core definitions and foundational APIs for R. B. Paris, *On some F\'ejer-type trigonometric sums*
(`arXiv:2012.01423v1`), covering the classical sine and cosine partial sums $s_n(x)$ and $c_n(x)$,
the four composed Fejér-type sums $S_n^{(1)}(x)$, $S_n^{(2)}(x)$, $S_n^{(3)}(x)$, and
$S_n^{(4)}(x)$, their special values, periodicity, parity, symmetries, smoothness, and derivatives.
All declarations live strictly in `namespace Papers.arxiv_2012_01423`.

## Main declarations

* **Canonical trigonometric sums**: `fejerSineSum`, `fejerCosineSum`, `fejerCosCosSum`,
  `fejerCosSinSum`, `fejerSinCosSum`, `fejerSinSinSum`, together with `fejerSineSum_two`,
  `Finset.range` forms, and recurrence formulas.
* **Periodicity, parity, symmetries, and special values**: $2\pi$-periodicity, parity,
  $2\pi - x$ and $\pi - x$ symmetries, non-symmetry witnesses `exists_fejerSinCosSum_pi_sub_ne`
  and `exists_fejerSinSinSum_pi_sub_ne`, and special values at $0$, $\pi$, and integer multiples
  of $\pi$ or $2\pi$.
* **Smoothness and derivatives**: `contDiff_fejer*`, `differentiable_fejer*`, `continuous_fejer*`,
  `hasDerivAt_fejer*`, `deriv_fejer*`, and endpoint derivatives `deriv_fejerSineSum_zero`,
  `deriv_fejerSineSum_pi_eq_sum`, `deriv_fejerSineSum_pi`, `deriv_fejerSinSinSum_zero`,
  `deriv_fejerSinSinSum_pi_eq_sum`, `deriv_fejerSinSinSum_pi`.

## Source correspondence

* `FejerSums.tex` (`arXiv:2012.01423v1`):
  - `\label{e11}`, `\label{e13}`: `fejerSineSum`, `fejerCosineSum`,
    `fejerCosCosSum`, `fejerCosSinSum`, `fejerSinCosSum`, `fejerSinSinSum`.
  - `\label{e221a}`: `deriv_fejerSineSum_zero`, `deriv_fejerSineSum_pi_eq_sum`,
    `deriv_fejerSineSum_pi`.
  - `\label{e221e}`, `\label{e223}`: `fejerSineSum_two`,
    `fejerCosineSum_two_pi_mul_int`, `fejerCosineSum_two_pi_mul_nat`, `fejerCosineSum_two_pi_sub`.
  - Section 3 symmetries and endpoint evaluations: `fejerCosCosSum_pi_sub`,
    `fejerCosSinSum_pi_sub`, `exists_fejerSinCosSum_pi_sub_ne`,
    `exists_fejerSinSinSum_pi_sub_ne`, `fejerCosCosSum_apply_zero`, `fejerCosSinSum_apply_zero`,
    `fejerCosSinSum_pi`, `fejerSinCosSum_apply_zero`, `fejerSinCosSum_pi`,
    `fejerSinCosSum_pi_eq_mul_sum`.
  - `\label{e51}`: `deriv_fejerSinSinSum_zero`, `deriv_fejerSinSinSum_pi_eq_sum`,
    `deriv_fejerSinSinSum_pi`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter Set Real
open scoped Topology Real ContDiff

/-! ### Private finite-sum helpers -/

private lemma sum_Icc_div_eq_sum_range (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.Icc 1 n, g (k * x) / k) =
      ∑ k ∈ Finset.range n, g ((k + 1) * x) / (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.sum_range_succ, ih, Nat.cast_add_one]

private lemma sum_Icc_div_succ (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), g (k * x) / k) =
      (∑ k ∈ Finset.Icc 1 n, g (k * x) / k) + g ((n + 1) * x) / (n + 1) := by
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.cast_add_one]

private lemma sum_Icc_const_div (c : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, c / (k : ℝ)) = (harmonic n : ℝ) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, harmonic_succ]; push_cast; ring

private lemma sum_Icc_div_periodic (g : ℝ → ℝ) (hg : Function.Periodic g (2 * π)) (n : ℕ) :
    Function.Periodic (fun x ↦ ∑ k ∈ Finset.Icc 1 n, g (k * x) / k) (2 * π) := fun x ↦
  Finset.sum_congr rfl fun k _ ↦ by
    congr 1
    simpa [show (k : ℝ) * (x + 2 * π) = k * x + k * (2 * π) by ring] using hg.nat_mul k (k * x)

private lemma contDiff_sum_Icc_div (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.Icc 1 n, g (k * x) / k) := by fun_prop

private lemma hasDerivAt_sum_Icc_div (g g' : ℝ → ℝ)
    (hg : ∀ u, HasDerivAt g (g' u) u) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑ k ∈ Finset.Icc 1 n, g (k * y) / k)
      (∑ k ∈ Finset.Icc 1 n, g' (k * x)) x := by
  induction n with
  | zero => simpa using hasDerivAt_const x (0 : ℝ)
  | succ n ih =>
    have hk0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hd : HasDerivAt (fun y ↦ g ((n + 1 : ℕ) * y) / (n + 1 : ℕ)) (g' ((n + 1 : ℕ) * x)) x :=
      (((hg ((n + 1 : ℕ) * x)).comp x
        ((hasDerivAt_id' x).const_mul ((n + 1 : ℕ) : ℝ))).div_const
        ((n + 1 : ℕ) : ℝ)).congr_deriv (by field_simp [hk0])
    simpa only [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Pi.add_def] using ih.add hd

private lemma cos_neg_one_pow_mul (k : ℕ) (u : ℝ) : cos ((-1 : ℝ) ^ k * u) = cos u := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, pow_mul]; norm_num
  · rw [pow_add, pow_mul]; norm_num

private lemma sin_neg_one_pow_mul (k : ℕ) (u : ℝ) :
    sin ((-1 : ℝ) ^ k * u) = (-1 : ℝ) ^ k * sin u := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, pow_mul]; norm_num
  · have ho : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [ho, neg_one_mul, sin_neg, neg_one_mul]

private lemma sum_Icc_neg_one_pow (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k) = if Even n then 0 else -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp : (-1 : ℝ) ^ (m + m + 1) = -1 := by rw [← two_mul, pow_add, pow_mul]; norm_num
      simp [show Even (m + m) from ⟨m, rfl⟩, show ¬Even (m + m + 1) by simp [← two_mul], hp]
    · have hp : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
      simp [show ¬Even (2 * m + 1) by simp, show Even (2 * m + 1 + 1) from ⟨m + 1, by ring⟩, hp]

/-! ### Six canonical Fejér-type trigonometric sums -/

/-- The classical Fejér sine partial sum $s_n(x) = \sum_{k=1}^n \frac{\sin(kx)}{k}$. -/
def fejerSineSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, sin (k * x) / k

/-- The classical cosine partial sum $c_n(x) = \sum_{k=1}^n \frac{\cos(kx)}{k}$. -/
def fejerCosineSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, cos (k * x) / k

/-- The composed Fejér-type sum $S_n^{(1)}(x) = \sum_{k=1}^n \frac{\cos(\cos(kx))}{k}$. -/
def fejerCosCosSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, cos (cos (k * x)) / k

/-- The composed Fejér-type sum $S_n^{(2)}(x) = \sum_{k=1}^n \frac{\cos(\sin(kx))}{k}$. -/
def fejerCosSinSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, cos (sin (k * x)) / k

/-- The composed Fejér-type sum $S_n^{(3)}(x) = \sum_{k=1}^n \frac{\sin(\cos(kx))}{k}$. -/
def fejerSinCosSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, sin (cos (k * x)) / k

/-- The composed Fejér-type sum $S_n^{(4)}(x) = \sum_{k=1}^n \frac{\sin(\sin(kx))}{k}$. -/
def fejerSinSinSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, sin (sin (k * x)) / k

/-! ### Unfolding, `range`, and recurrence APIs -/

/-- Unfolds `fejerSineSum n x` to $\sum_{k=1}^n \frac{\sin(kx)}{k}$. -/
theorem fejerSineSum_def (n : ℕ) (x : ℝ) :
    fejerSineSum n x = ∑ k ∈ Finset.Icc 1 n, sin (k * x) / k := by rfl

/-- Zero-indexed `Finset.range` representation of `fejerSineSum`. -/
theorem fejerSineSum_eq_sum_range (n : ℕ) (x : ℝ) :
    fejerSineSum n x = ∑ k ∈ Finset.range n, sin ((k + 1) * x) / (k + 1) :=
  sum_Icc_div_eq_sum_range sin n x

@[simp, grind =] theorem fejerSineSum_zero (x : ℝ) : fejerSineSum 0 x = 0 := by simp [fejerSineSum]
@[grind =] theorem fejerSineSum_one (x : ℝ) : fejerSineSum 1 x = sin x := by simp [fejerSineSum]
@[simp, grind =] theorem fejerSineSum_succ (n : ℕ) (x : ℝ) :
    fejerSineSum (n + 1) x = fejerSineSum n x + sin ((n + 1) * x) / (n + 1) :=
  sum_Icc_div_succ sin n x

/-- Factored form $s_2(x) = \sin x (1 + \cos x)$ of the two-term Fejér sine sum. -/
theorem fejerSineSum_two (x : ℝ) : fejerSineSum 2 x = sin x * (1 + cos x) := by
  have h : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [fejerSineSum, h, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, one_mul,
    div_one, Nat.cast_ofNat, sin_two_mul]; ring

/-- Unfolds `fejerCosineSum n x` to $\sum_{k=1}^n \frac{\cos(kx)}{k}$. -/
theorem fejerCosineSum_def (n : ℕ) (x : ℝ) :
    fejerCosineSum n x = ∑ k ∈ Finset.Icc 1 n, cos (k * x) / k := by rfl

/-- Zero-indexed `Finset.range` representation of `fejerCosineSum`. -/
theorem fejerCosineSum_eq_sum_range (n : ℕ) (x : ℝ) :
    fejerCosineSum n x = ∑ k ∈ Finset.range n, cos ((k + 1) * x) / (k + 1) :=
  sum_Icc_div_eq_sum_range cos n x

@[simp, grind =] theorem fejerCosineSum_zero (x : ℝ) : fejerCosineSum 0 x = 0 := by
  simp [fejerCosineSum]
@[grind =] theorem fejerCosineSum_one (x : ℝ) : fejerCosineSum 1 x = cos x := by
  simp [fejerCosineSum]
@[simp, grind =] theorem fejerCosineSum_succ (n : ℕ) (x : ℝ) :
    fejerCosineSum (n + 1) x = fejerCosineSum n x + cos ((n + 1) * x) / (n + 1) :=
  sum_Icc_div_succ cos n x

/-- Unfolds `fejerCosCosSum n x` to $\sum_{k=1}^n \frac{\cos(\cos(kx))}{k}$. -/
theorem fejerCosCosSum_def (n : ℕ) (x : ℝ) :
    fejerCosCosSum n x = ∑ k ∈ Finset.Icc 1 n, cos (cos (k * x)) / k := by rfl

/-- Zero-indexed `Finset.range` representation of `fejerCosCosSum`. -/
theorem fejerCosCosSum_eq_sum_range (n : ℕ) (x : ℝ) :
    fejerCosCosSum n x = ∑ k ∈ Finset.range n, cos (cos ((k + 1) * x)) / (k + 1) :=
  sum_Icc_div_eq_sum_range (fun u ↦ cos (cos u)) n x

@[simp, grind =] theorem fejerCosCosSum_zero (x : ℝ) : fejerCosCosSum 0 x = 0 := by
  simp [fejerCosCosSum]
@[grind =] theorem fejerCosCosSum_one (x : ℝ) : fejerCosCosSum 1 x = cos (cos x) := by
  simp [fejerCosCosSum]
@[simp, grind =] theorem fejerCosCosSum_succ (n : ℕ) (x : ℝ) :
    fejerCosCosSum (n + 1) x = fejerCosCosSum n x + cos (cos ((n + 1) * x)) / (n + 1) :=
  sum_Icc_div_succ (fun u ↦ cos (cos u)) n x

/-- Unfolds `fejerCosSinSum n x` to $\sum_{k=1}^n \frac{\cos(\sin(kx))}{k}$. -/
theorem fejerCosSinSum_def (n : ℕ) (x : ℝ) :
    fejerCosSinSum n x = ∑ k ∈ Finset.Icc 1 n, cos (sin (k * x)) / k := by rfl

/-- Zero-indexed `Finset.range` representation of `fejerCosSinSum`. -/
theorem fejerCosSinSum_eq_sum_range (n : ℕ) (x : ℝ) :
    fejerCosSinSum n x = ∑ k ∈ Finset.range n, cos (sin ((k + 1) * x)) / (k + 1) :=
  sum_Icc_div_eq_sum_range (fun u ↦ cos (sin u)) n x

@[simp, grind =] theorem fejerCosSinSum_zero (x : ℝ) : fejerCosSinSum 0 x = 0 := by
  simp [fejerCosSinSum]
@[grind =] theorem fejerCosSinSum_one (x : ℝ) : fejerCosSinSum 1 x = cos (sin x) := by
  simp [fejerCosSinSum]
@[simp, grind =] theorem fejerCosSinSum_succ (n : ℕ) (x : ℝ) :
    fejerCosSinSum (n + 1) x = fejerCosSinSum n x + cos (sin ((n + 1) * x)) / (n + 1) :=
  sum_Icc_div_succ (fun u ↦ cos (sin u)) n x

/-- Unfolds `fejerSinCosSum n x` to $\sum_{k=1}^n \frac{\sin(\cos(kx))}{k}$. -/
theorem fejerSinCosSum_def (n : ℕ) (x : ℝ) :
    fejerSinCosSum n x = ∑ k ∈ Finset.Icc 1 n, sin (cos (k * x)) / k := by rfl

/-- Zero-indexed `Finset.range` representation of `fejerSinCosSum`. -/
theorem fejerSinCosSum_eq_sum_range (n : ℕ) (x : ℝ) :
    fejerSinCosSum n x = ∑ k ∈ Finset.range n, sin (cos ((k + 1) * x)) / (k + 1) :=
  sum_Icc_div_eq_sum_range (fun u ↦ sin (cos u)) n x

@[simp, grind =] theorem fejerSinCosSum_zero (x : ℝ) : fejerSinCosSum 0 x = 0 := by
  simp [fejerSinCosSum]
@[grind =] theorem fejerSinCosSum_one (x : ℝ) : fejerSinCosSum 1 x = sin (cos x) := by
  simp [fejerSinCosSum]
@[simp, grind =] theorem fejerSinCosSum_succ (n : ℕ) (x : ℝ) :
    fejerSinCosSum (n + 1) x = fejerSinCosSum n x + sin (cos ((n + 1) * x)) / (n + 1) :=
  sum_Icc_div_succ (fun u ↦ sin (cos u)) n x

/-- Unfolds `fejerSinSinSum n x` to $\sum_{k=1}^n \frac{\sin(\sin(kx))}{k}$. -/
theorem fejerSinSinSum_def (n : ℕ) (x : ℝ) :
    fejerSinSinSum n x = ∑ k ∈ Finset.Icc 1 n, sin (sin (k * x)) / k := by rfl

/-- Zero-indexed `Finset.range` representation of `fejerSinSinSum`. -/
theorem fejerSinSinSum_eq_sum_range (n : ℕ) (x : ℝ) :
    fejerSinSinSum n x = ∑ k ∈ Finset.range n, sin (sin ((k + 1) * x)) / (k + 1) :=
  sum_Icc_div_eq_sum_range (fun u ↦ sin (sin u)) n x

@[simp, grind =] theorem fejerSinSinSum_zero (x : ℝ) : fejerSinSinSum 0 x = 0 := by
  simp [fejerSinSinSum]
@[grind =] theorem fejerSinSinSum_one (x : ℝ) : fejerSinSinSum 1 x = sin (sin x) := by
  simp [fejerSinSinSum]
@[simp, grind =] theorem fejerSinSinSum_succ (n : ℕ) (x : ℝ) :
    fejerSinSinSum (n + 1) x = fejerSinSinSum n x + sin (sin ((n + 1) * x)) / (n + 1) :=
  sum_Icc_div_succ (fun u ↦ sin (sin u)) n x

/-! ### Periodicity, parity, symmetries, and special values -/

/-- `fejerSineSum n` has period $2\pi$. -/
theorem fejerSineSum_periodic (n : ℕ) : Function.Periodic (fejerSineSum n) (2 * π) :=
  sum_Icc_div_periodic sin sin_periodic n

/-- `fejerCosineSum n` has period $2\pi$. -/
theorem fejerCosineSum_periodic (n : ℕ) : Function.Periodic (fejerCosineSum n) (2 * π) :=
  sum_Icc_div_periodic cos cos_periodic n

/-- `fejerCosCosSum n` has period $2\pi$. -/
theorem fejerCosCosSum_periodic (n : ℕ) : Function.Periodic (fejerCosCosSum n) (2 * π) :=
  sum_Icc_div_periodic (fun u ↦ cos (cos u)) (fun u ↦ by dsimp only; rw [cos_periodic u]) n

/-- `fejerCosSinSum n` has period $2\pi$. -/
theorem fejerCosSinSum_periodic (n : ℕ) : Function.Periodic (fejerCosSinSum n) (2 * π) :=
  sum_Icc_div_periodic (fun u ↦ cos (sin u)) (fun u ↦ by dsimp only; rw [sin_periodic u]) n

/-- `fejerSinCosSum n` has period $2\pi$. -/
theorem fejerSinCosSum_periodic (n : ℕ) : Function.Periodic (fejerSinCosSum n) (2 * π) :=
  sum_Icc_div_periodic (fun u ↦ sin (cos u)) (fun u ↦ by dsimp only; rw [cos_periodic u]) n

/-- `fejerSinSinSum n` has period $2\pi$. -/
theorem fejerSinSinSum_periodic (n : ℕ) : Function.Periodic (fejerSinSinSum n) (2 * π) :=
  sum_Icc_div_periodic (fun u ↦ sin (sin u)) (fun u ↦ by dsimp only; rw [sin_periodic u]) n

@[simp, grind =] theorem fejerSineSum_neg (n : ℕ) (x : ℝ) :
    fejerSineSum n (-x) = -fejerSineSum n x := by simp [fejerSineSum, neg_div]

/-- Anti-symmetry $s_n(2\pi - x) = -s_n(x)$ of `fejerSineSum`. -/
theorem fejerSineSum_two_pi_sub (n : ℕ) (x : ℝ) :
    fejerSineSum n (2 * π - x) = -fejerSineSum n x := by
  rw [show 2 * π - x = -x + 2 * π by ring, fejerSineSum_periodic n (-x), fejerSineSum_neg]

@[simp, grind =] theorem fejerCosineSum_neg (n : ℕ) (x : ℝ) :
    fejerCosineSum n (-x) = fejerCosineSum n x := by simp [fejerCosineSum]

/-- Reflection symmetry $c_n(2\pi - x) = c_n(x)$ of `fejerCosineSum`. -/
theorem fejerCosineSum_two_pi_sub (n : ℕ) (x : ℝ) :
    fejerCosineSum n (2 * π - x) = fejerCosineSum n x := by
  rw [show 2 * π - x = -x + 2 * π by ring, fejerCosineSum_periodic n (-x), fejerCosineSum_neg]

@[simp, grind =] theorem fejerCosCosSum_neg (n : ℕ) (x : ℝ) :
    fejerCosCosSum n (-x) = fejerCosCosSum n x := by simp [fejerCosCosSum]

/-- Reflection symmetry $S_n^{(1)}(2\pi - x) = S_n^{(1)}(x)$ of `fejerCosCosSum`. -/
theorem fejerCosCosSum_two_pi_sub (n : ℕ) (x : ℝ) :
    fejerCosCosSum n (2 * π - x) = fejerCosCosSum n x := by
  rw [show 2 * π - x = -x + 2 * π by ring, fejerCosCosSum_periodic n (-x), fejerCosCosSum_neg]

/-- Symmetry $S_n^{(1)}(\pi - x) = S_n^{(1)}(x)$ of `fejerCosCosSum` about $x = \pi / 2$. -/
theorem fejerCosCosSum_pi_sub (n : ℕ) (x : ℝ) : fejerCosCosSum n (π - x) = fejerCosCosSum n x :=
  Finset.sum_congr rfl fun k _ ↦ by
    rw [show (k : ℝ) * (π - x) = k * π - k * x by ring, cos_nat_mul_pi_sub, cos_neg_one_pow_mul]

@[simp, grind =] theorem fejerCosSinSum_neg (n : ℕ) (x : ℝ) :
    fejerCosSinSum n (-x) = fejerCosSinSum n x := by simp [fejerCosSinSum]

/-- Reflection symmetry $S_n^{(2)}(2\pi - x) = S_n^{(2)}(x)$ of `fejerCosSinSum`. -/
theorem fejerCosSinSum_two_pi_sub (n : ℕ) (x : ℝ) :
    fejerCosSinSum n (2 * π - x) = fejerCosSinSum n x := by
  rw [show 2 * π - x = -x + 2 * π by ring, fejerCosSinSum_periodic n (-x), fejerCosSinSum_neg]

/-- Symmetry $S_n^{(2)}(\pi - x) = S_n^{(2)}(x)$ of `fejerCosSinSum` about $x = \pi / 2$. -/
theorem fejerCosSinSum_pi_sub (n : ℕ) (x : ℝ) : fejerCosSinSum n (π - x) = fejerCosSinSum n x :=
  Finset.sum_congr rfl fun k _ ↦ by
    rw [show (k : ℝ) * (π - x) = k * π - k * x by ring, sin_nat_mul_pi_sub, cos_neg,
      cos_neg_one_pow_mul]

@[simp, grind =] theorem fejerSinCosSum_neg (n : ℕ) (x : ℝ) :
    fejerSinCosSum n (-x) = fejerSinCosSum n x := by simp [fejerSinCosSum]

/-- Reflection symmetry $S_n^{(3)}(2\pi - x) = S_n^{(3)}(x)$ of `fejerSinCosSum`. -/
theorem fejerSinCosSum_two_pi_sub (n : ℕ) (x : ℝ) :
    fejerSinCosSum n (2 * π - x) = fejerSinCosSum n x := by
  rw [show 2 * π - x = -x + 2 * π by ring, fejerSinCosSum_periodic n (-x), fejerSinCosSum_neg]

@[simp, grind =] theorem fejerSinSinSum_neg (n : ℕ) (x : ℝ) :
    fejerSinSinSum n (-x) = -fejerSinSinSum n x := by simp [fejerSinSinSum, neg_div]

/-- Anti-symmetry $S_n^{(4)}(2\pi - x) = -S_n^{(4)}(x)$ of `fejerSinSinSum`. -/
theorem fejerSinSinSum_two_pi_sub (n : ℕ) (x : ℝ) :
    fejerSinSinSum n (2 * π - x) = -fejerSinSinSum n x := by
  rw [show 2 * π - x = -x + 2 * π by ring, fejerSinSinSum_periodic n (-x), fejerSinSinSum_neg]

/-- `fejerSinCosSum 1` is not symmetric about $\pi / 2$ on $(0, \pi)$. -/
theorem exists_fejerSinCosSum_pi_sub_ne :
    ∃ x ∈ Set.Ioo 0 π, fejerSinCosSum 1 (π - x) ≠ fejerSinCosSum 1 x := by
  refine ⟨π / 3, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
  rw [fejerSinCosSum_one, fejerSinCosSum_one, cos_pi_sub, cos_pi_div_three, sin_neg]
  linarith [sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [two_le_pi])]

/-- `fejerSinSinSum 2` is not symmetric about $\pi / 2$ on $(0, \pi)$. -/
theorem exists_fejerSinSinSum_pi_sub_ne :
    ∃ x ∈ Set.Ioo 0 π, fejerSinSinSum 2 (π - x) ≠ fejerSinSinSum 2 x := by
  refine ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have h2 (y : ℝ) : fejerSinSinSum 2 y = sin (sin y) + sin (sin (2 * y)) / 2 := by
    simp [fejerSinSinSum, hIcc]
  rw [h2, h2, sin_pi_sub, show (2 : ℝ) * (π - π / 4) = 2 * π - π / 2 by ring,
    show (2 : ℝ) * (π / 4) = π / 2 by ring, sin_two_pi_sub, sin_pi_div_two, sin_neg]
  linarith [sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [two_le_pi])]

/-! ### Special values at `0`, `π`, and integer multiples of `π` and `2π` -/

@[simp, grind =] theorem fejerSineSum_apply_zero (n : ℕ) : fejerSineSum n 0 = 0 := by
  simp [fejerSineSum]

/-- `fejerSineSum n` vanishes at every integer multiple of $\pi$. -/
theorem fejerSineSum_int_mul_pi (n : ℕ) (m : ℤ) : fejerSineSum n (m * π) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by
    rw [show (k : ℝ) * (m * π) = ((k * m : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi, zero_div]

@[simp, grind =] theorem fejerSineSum_pi (n : ℕ) : fejerSineSum n π = 0 := by
  simpa using fejerSineSum_int_mul_pi n 1

@[simp, grind =] theorem fejerCosineSum_apply_zero (n : ℕ) :
    fejerCosineSum n 0 = (harmonic n : ℝ) := by simpa [fejerCosineSum] using sum_Icc_const_div 1 n

/-- At integer multiples of $2\pi$, `fejerCosineSum n` equals the $n$th harmonic number. -/
theorem fejerCosineSum_two_pi_mul_int (n : ℕ) (k : ℤ) :
    fejerCosineSum n (2 * π * k) = (harmonic n : ℝ) := by
  have h := (fejerCosineSum_periodic n).int_mul k 0
  rwa [zero_add, mul_comm (k : ℝ) (2 * π), fejerCosineSum_apply_zero] at h

/-- At natural multiples of $2\pi$, `fejerCosineSum n` equals the $n$th harmonic number. -/
theorem fejerCosineSum_two_pi_mul_nat (n k : ℕ) :
    fejerCosineSum n (2 * π * k) = (harmonic n : ℝ) := by
  simpa using fejerCosineSum_two_pi_mul_int n (k : ℤ)

/-- Alternating harmonic representation $c_n(\pi) = \sum_{k=1}^n \frac{(-1)^k}{k}$. -/
theorem fejerCosineSum_pi (n : ℕ) :
    fejerCosineSum n π = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k / k :=
  Finset.sum_congr rfl fun k _ ↦ by rw [cos_nat_mul_pi]

@[simp, grind =] theorem fejerCosCosSum_apply_zero (n : ℕ) :
    fejerCosCosSum n 0 = (harmonic n : ℝ) * cos 1 := by
  simpa [fejerCosCosSum] using sum_Icc_const_div (cos 1) n

@[simp, grind =] theorem fejerCosCosSum_pi (n : ℕ) :
    fejerCosCosSum n π = (harmonic n : ℝ) * cos 1 := by simpa using fejerCosCosSum_pi_sub n 0

@[simp, grind =] theorem fejerCosSinSum_apply_zero (n : ℕ) :
    fejerCosSinSum n 0 = (harmonic n : ℝ) := by simpa [fejerCosSinSum] using sum_Icc_const_div 1 n

@[simp, grind =] theorem fejerCosSinSum_pi (n : ℕ) : fejerCosSinSum n π = (harmonic n : ℝ) := by
  simpa using fejerCosSinSum_pi_sub n 0

@[simp, grind =] theorem fejerSinCosSum_apply_zero (n : ℕ) :
    fejerSinCosSum n 0 = (harmonic n : ℝ) * sin 1 := by
  simpa [fejerSinCosSum] using sum_Icc_const_div (sin 1) n

/-- Evaluation $S_n^{(3)}(\pi) = \sin(1) c_n(\pi)$ in terms of `fejerCosineSum`. -/
theorem fejerSinCosSum_pi (n : ℕ) : fejerSinCosSum n π = sin 1 * fejerCosineSum n π := by
  rw [fejerSinCosSum_def, fejerCosineSum_pi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cos_nat_mul_pi, ← mul_one ((-1 : ℝ) ^ k), sin_neg_one_pow_mul, mul_one]; ring

/-- Alternating-sum form $S_n^{(3)}(\pi) = \sin(1) \sum_{k=1}^n \frac{(-1)^k}{k}$. -/
theorem fejerSinCosSum_pi_eq_mul_sum (n : ℕ) :
    fejerSinCosSum n π = sin 1 * ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k / k := by
  rw [fejerSinCosSum_pi, fejerCosineSum_pi]

@[simp, grind =] theorem fejerSinSinSum_apply_zero (n : ℕ) : fejerSinSinSum n 0 = 0 := by
  simp [fejerSinSinSum]

/-- `fejerSinSinSum n` vanishes at every integer multiple of $\pi$. -/
theorem fejerSinSinSum_int_mul_pi (n : ℕ) (m : ℤ) : fejerSinSinSum n (m * π) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by
    rw [show (k : ℝ) * (m * π) = ((k * m : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi,
      sin_zero, zero_div]

@[simp, grind =] theorem fejerSinSinSum_pi (n : ℕ) : fejerSinSinSum n π = 0 := by
  simpa using fejerSinSinSum_int_mul_pi n 1

/-! ### Smoothness and derivatives -/

/-- `fejerSineSum n` is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_fejerSineSum (n : ℕ) : ContDiff ℝ ∞ (fejerSineSum n) :=
  contDiff_sum_Icc_div sin contDiff_sin n

@[fun_prop] theorem differentiable_fejerSineSum (n : ℕ) : Differentiable ℝ (fejerSineSum n) :=
  (contDiff_fejerSineSum n).differentiable (by simp)

@[fun_prop] theorem continuous_fejerSineSum (n : ℕ) : Continuous (fejerSineSum n) :=
  (contDiff_fejerSineSum n).continuous

/-- Pointwise derivative of `fejerSineSum n`. -/
theorem hasDerivAt_fejerSineSum (n : ℕ) (x : ℝ) :
    HasDerivAt (fejerSineSum n) (∑ k ∈ Finset.Icc 1 n, cos (k * x)) x :=
  hasDerivAt_sum_Icc_div sin cos hasDerivAt_sin n x

/-- Derivative formula $s_n'(x) = \sum_{k=1}^n \cos(kx)$. -/
theorem deriv_fejerSineSum (n : ℕ) (x : ℝ) :
    deriv (fejerSineSum n) x = ∑ k ∈ Finset.Icc 1 n, cos (k * x) :=
  (hasDerivAt_fejerSineSum n x).deriv

/-- `fejerCosineSum n` is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_fejerCosineSum (n : ℕ) : ContDiff ℝ ∞ (fejerCosineSum n) :=
  contDiff_sum_Icc_div cos contDiff_cos n

@[fun_prop] theorem differentiable_fejerCosineSum (n : ℕ) : Differentiable ℝ (fejerCosineSum n) :=
  (contDiff_fejerCosineSum n).differentiable (by simp)

@[fun_prop] theorem continuous_fejerCosineSum (n : ℕ) : Continuous (fejerCosineSum n) :=
  (contDiff_fejerCosineSum n).continuous

/-- Pointwise derivative of `fejerCosineSum n`. -/
theorem hasDerivAt_fejerCosineSum (n : ℕ) (x : ℝ) :
    HasDerivAt (fejerCosineSum n) (-∑ k ∈ Finset.Icc 1 n, sin (k * x)) x := by
  rw [← Finset.sum_neg_distrib]
  exact hasDerivAt_sum_Icc_div cos (fun u ↦ -sin u) hasDerivAt_cos n x

/-- Derivative formula $c_n'(x) = -\sum_{k=1}^n \sin(kx)$. -/
theorem deriv_fejerCosineSum (n : ℕ) (x : ℝ) :
    deriv (fejerCosineSum n) x = -∑ k ∈ Finset.Icc 1 n, sin (k * x) :=
  (hasDerivAt_fejerCosineSum n x).deriv

/-- `fejerCosCosSum n` is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_fejerCosCosSum (n : ℕ) : ContDiff ℝ ∞ (fejerCosCosSum n) :=
  contDiff_sum_Icc_div (fun u ↦ cos (cos u)) (contDiff_cos.comp contDiff_cos) n

@[fun_prop] theorem differentiable_fejerCosCosSum (n : ℕ) : Differentiable ℝ (fejerCosCosSum n) :=
  (contDiff_fejerCosCosSum n).differentiable (by simp)

@[fun_prop] theorem continuous_fejerCosCosSum (n : ℕ) : Continuous (fejerCosCosSum n) :=
  (contDiff_fejerCosCosSum n).continuous

/-- Pointwise derivative of `fejerCosCosSum n`. -/
theorem hasDerivAt_fejerCosCosSum (n : ℕ) (x : ℝ) :
    HasDerivAt (fejerCosCosSum n) (∑ k ∈ Finset.Icc 1 n, sin (cos (k * x)) * sin (k * x)) x :=
  hasDerivAt_sum_Icc_div (fun u ↦ cos (cos u)) (fun u ↦ sin (cos u) * sin u)
    (fun u ↦ ((hasDerivAt_cos (cos u)).comp u (hasDerivAt_cos u)).congr_deriv (by ring)) n x

/-- Derivative formula $\frac{d}{dx} S_n^{(1)}(x) = \sum_{k=1}^n \sin(\cos(kx)) \sin(kx)$. -/
theorem deriv_fejerCosCosSum (n : ℕ) (x : ℝ) :
    deriv (fejerCosCosSum n) x = ∑ k ∈ Finset.Icc 1 n, sin (cos (k * x)) * sin (k * x) :=
  (hasDerivAt_fejerCosCosSum n x).deriv

/-- `fejerCosSinSum n` is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_fejerCosSinSum (n : ℕ) : ContDiff ℝ ∞ (fejerCosSinSum n) :=
  contDiff_sum_Icc_div (fun u ↦ cos (sin u)) (contDiff_cos.comp contDiff_sin) n

@[fun_prop] theorem differentiable_fejerCosSinSum (n : ℕ) : Differentiable ℝ (fejerCosSinSum n) :=
  (contDiff_fejerCosSinSum n).differentiable (by simp)

@[fun_prop] theorem continuous_fejerCosSinSum (n : ℕ) : Continuous (fejerCosSinSum n) :=
  (contDiff_fejerCosSinSum n).continuous

/-- Pointwise derivative of `fejerCosSinSum n`. -/
theorem hasDerivAt_fejerCosSinSum (n : ℕ) (x : ℝ) :
    HasDerivAt (fejerCosSinSum n) (-∑ k ∈ Finset.Icc 1 n, sin (sin (k * x)) * cos (k * x)) x := by
  rw [← Finset.sum_neg_distrib]
  exact hasDerivAt_sum_Icc_div (fun u ↦ cos (sin u)) (fun u ↦ -(sin (sin u) * cos u))
    (fun u ↦ ((hasDerivAt_cos (sin u)).comp u (hasDerivAt_sin u)).congr_deriv (by ring)) n x

/-- Derivative formula $\frac{d}{dx} S_n^{(2)}(x) = -\sum_{k=1}^n \sin(\sin(kx)) \cos(kx)$. -/
theorem deriv_fejerCosSinSum (n : ℕ) (x : ℝ) :
    deriv (fejerCosSinSum n) x = -∑ k ∈ Finset.Icc 1 n, sin (sin (k * x)) * cos (k * x) :=
  (hasDerivAt_fejerCosSinSum n x).deriv

/-- `fejerSinCosSum n` is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_fejerSinCosSum (n : ℕ) : ContDiff ℝ ∞ (fejerSinCosSum n) :=
  contDiff_sum_Icc_div (fun u ↦ sin (cos u)) (contDiff_sin.comp contDiff_cos) n

@[fun_prop] theorem differentiable_fejerSinCosSum (n : ℕ) : Differentiable ℝ (fejerSinCosSum n) :=
  (contDiff_fejerSinCosSum n).differentiable (by simp)

@[fun_prop] theorem continuous_fejerSinCosSum (n : ℕ) : Continuous (fejerSinCosSum n) :=
  (contDiff_fejerSinCosSum n).continuous

/-- Pointwise derivative of `fejerSinCosSum n`. -/
theorem hasDerivAt_fejerSinCosSum (n : ℕ) (x : ℝ) :
    HasDerivAt (fejerSinCosSum n) (-∑ k ∈ Finset.Icc 1 n, cos (cos (k * x)) * sin (k * x)) x := by
  rw [← Finset.sum_neg_distrib]
  exact hasDerivAt_sum_Icc_div (fun u ↦ sin (cos u)) (fun u ↦ -(cos (cos u) * sin u))
    (fun u ↦ ((hasDerivAt_sin (cos u)).comp u (hasDerivAt_cos u)).congr_deriv (by ring)) n x

/-- Derivative formula $\frac{d}{dx} S_n^{(3)}(x) = -\sum_{k=1}^n \cos(\cos(kx)) \sin(kx)$. -/
theorem deriv_fejerSinCosSum (n : ℕ) (x : ℝ) :
    deriv (fejerSinCosSum n) x = -∑ k ∈ Finset.Icc 1 n, cos (cos (k * x)) * sin (k * x) :=
  (hasDerivAt_fejerSinCosSum n x).deriv

/-- `fejerSinSinSum n` is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_fejerSinSinSum (n : ℕ) : ContDiff ℝ ∞ (fejerSinSinSum n) :=
  contDiff_sum_Icc_div (fun u ↦ sin (sin u)) (contDiff_sin.comp contDiff_sin) n

@[fun_prop] theorem differentiable_fejerSinSinSum (n : ℕ) : Differentiable ℝ (fejerSinSinSum n) :=
  (contDiff_fejerSinSinSum n).differentiable (by simp)

@[fun_prop] theorem continuous_fejerSinSinSum (n : ℕ) : Continuous (fejerSinSinSum n) :=
  (contDiff_fejerSinSinSum n).continuous

/-- Pointwise derivative of `fejerSinSinSum n`. -/
theorem hasDerivAt_fejerSinSinSum (n : ℕ) (x : ℝ) :
    HasDerivAt (fejerSinSinSum n) (∑ k ∈ Finset.Icc 1 n, cos (sin (k * x)) * cos (k * x)) x :=
  hasDerivAt_sum_Icc_div (fun u ↦ sin (sin u)) (fun u ↦ cos (sin u) * cos u)
    (fun u ↦ (hasDerivAt_sin (sin u)).comp u (hasDerivAt_sin u)) n x

/-- Derivative formula $\frac{d}{dx} S_n^{(4)}(x) = \sum_{k=1}^n \cos(\sin(kx)) \cos(kx)$. -/
theorem deriv_fejerSinSinSum (n : ℕ) (x : ℝ) :
    deriv (fejerSinSinSum n) x = ∑ k ∈ Finset.Icc 1 n, cos (sin (k * x)) * cos (k * x) :=
  (hasDerivAt_fejerSinSinSum n x).deriv

/-! ### Endpoint derivative evaluations -/

@[simp, grind =] theorem deriv_fejerSineSum_zero (n : ℕ) : deriv (fejerSineSum n) 0 = n := by
  simp [deriv_fejerSineSum]

/-- Alternating-sum representation $s_n'(\pi) = \sum_{k=1}^n (-1)^k$. -/
theorem deriv_fejerSineSum_pi_eq_sum (n : ℕ) :
    deriv (fejerSineSum n) π = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k := by
  rw [deriv_fejerSineSum]; exact Finset.sum_congr rfl fun k _ ↦ cos_nat_mul_pi k

/-- Parity formula for $s_n'(\pi)$: $0$ for even $n$ and $-1$ for odd $n$. -/
theorem deriv_fejerSineSum_pi (n : ℕ) : deriv (fejerSineSum n) π = if Even n then 0 else -1 := by
  rw [deriv_fejerSineSum_pi_eq_sum, sum_Icc_neg_one_pow]

@[simp, grind =] theorem deriv_fejerSinSinSum_zero (n : ℕ) : deriv (fejerSinSinSum n) 0 = n := by
  simp [deriv_fejerSinSinSum]

/-- Alternating-sum representation $\frac{d}{dx} S_n^{(4)}(\pi) = \sum_{k=1}^n (-1)^k$. -/
theorem deriv_fejerSinSinSum_pi_eq_sum (n : ℕ) :
    deriv (fejerSinSinSum n) π = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k := by
  rw [deriv_fejerSinSinSum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (k : ℝ) * π = (k : ℤ) * π by simp, sin_int_mul_pi, cos_zero, one_mul, cos_int_mul_pi]
  simp

/-- Parity formula for $\frac{d}{dx} S_n^{(4)}(\pi)$: $0$ for even $n$ and $-1$ for odd $n$. -/
theorem deriv_fejerSinSinSum_pi (n : ℕ) :
    deriv (fejerSinSinSum n) π = if Even n then 0 else -1 := by
  rw [deriv_fejerSinSinSum_pi_eq_sum, sum_Icc_neg_one_pow]

end Papers.arxiv_2012_01423

end
