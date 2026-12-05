module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-Variable Knop–Sahi Interpolation Polynomials for `ρ = (-n - 1/2, 0)`

Lean 4 formalization of the two-variable Knop–Sahi interpolation polynomial theory used in
Dene Lepine, *Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
`\frak{osp}(1|2n)`* (`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- **Falling factorials and generalized binomial coefficients**:
  - `fallingFact`, `genChoose`, `fallingFact_add`,
    `fallingFact_add_chuVandermonde`, `fallingFact_half_int_ne_zero`,
    `eval_fallingFact`, `totalDegree_fallingFact_le`,
    `map_fallingFact`.
- **Bivariate symmetry and Knop–Sahi characterization**:
  - `swapVars`, `isSymmetric_iff_swapVars`, `shiftedPt`,
    `knopSahiNorm`, `IsKnopSahiPoly`.
- **Uniqueness, explicit construction, shift property, and evaluation formulas**:
  - `eq_zero_of_isSymmetric_of_vanish`, `IsKnopSahiPoly.unique`.
  - `knopSahiHarmPoly`, `isSymmetric_knopSahiHarmPoly`,
    `isKnopSahiPoly_knopSahiHarmPoly`.
  - `knopSahiPoly`, `knopSahiPoly_zero`, `knopSahiPoly_shift`,
    `isKnopSahiPoly_knopSahiPoly`.
  - `capelliFormulaA`, `capelliFormulaB`,
    `eval_knopSahiHarmPoly_div_norm`, `eval_knopSahiPoly_div_norm`.

## Source correspondence

Formalizes the Knop–Sahi polynomial characterization, uniqueness, harmonic explicit formula,
shift recurrence, and eigenvalue ratio formulas from
`CdCalculation.tex` (`arXiv:2011.08357v1`):
- Section 2 (`lines 269–302`): `IsKnopSahiPoly`, `knopSahiNorm`, `CapEvalThm`
  (`capelliFormulaA`, `capelliFormulaB`, `eval_knopSahiPoly_div_norm`).
- Section 5 (`lines 1039–1085`): `knopSahiHarmPoly`, `isKnopSahiPoly_knopSahiHarmPoly`,
  Proposition 5.6 and Proposition 5.7 (`CapHarmFormula`, `eval_knopSahiHarmPoly_div_norm`),
  `knopSahiPoly_shift`, `isKnopSahiPoly_knopSahiPoly`, `IsKnopSahiPoly.unique`.
-/

@[expose] public section

namespace Papers.arxiv_2011_08357

/-! ### Falling factorials and generalized binomial coefficients -/

/-- The falling factorial `x^{\underline{k}} = x (x - 1) ⋯ (x - k + 1)` in a ring `R`. -/
def fallingFact {R : Type*} [Ring R] (x : R) : ℕ → R
  | 0 => 1
  | k + 1 => fallingFact x k * (x - (k : R))

@[simp]
theorem fallingFact_zero {R : Type*} [Ring R] (x : R) : fallingFact x 0 = 1 :=
  rfl

@[simp]
theorem fallingFact_succ {R : Type*} [Ring R] (x : R) (k : ℕ) :
    fallingFact x (k + 1) = fallingFact x k * (x - (k : R)) :=
  rfl

/-- Falling factorial of length `1` equals `x`. -/
theorem fallingFact_one {R : Type*} [Ring R] (x : R) : fallingFact x 1 = x := by
  simp

@[simp]
theorem fallingFact_add {R : Type*} [Ring R] (x : R) (a b : ℕ) :
    fallingFact x (a + b) = fallingFact x a * fallingFact (x - (a : R)) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, fallingFact_succ, ih, fallingFact_succ, mul_assoc, Nat.cast_add, sub_sub]

/-- Left-peeling recurrence `x^{\underline{k+1}} = x (x - 1)^{\underline{k}}`. -/
theorem fallingFact_succ_left {R : Type*} [Ring R] (x : R) (k : ℕ) :
    fallingFact x (k + 1) = x * fallingFact (x - 1) k := by
  rw [Nat.add_comm, fallingFact_add, fallingFact_one, Nat.cast_one]

/-- Map of a falling factorial under a ring homomorphism. -/
@[simp]
theorem map_fallingFact {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : R) (k : ℕ) :
    f (fallingFact x k) = fallingFact (f x) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Evaluation of a polynomial falling factorial. -/
theorem eval_fallingFact {σ R : Type*} [CommRing R] (v : σ → R)
    (p : MvPolynomial σ R) (k : ℕ) :
    MvPolynomial.eval v (fallingFact p k) = fallingFact (MvPolynomial.eval v p) k :=
  map_fallingFact (MvPolynomial.eval v) p k

/-- Total degree bound for a falling factorial of a multivariate polynomial. -/
theorem totalDegree_fallingFact_le {σ R : Type*} [CommRing R]
    (p : MvPolynomial σ R) (k : ℕ) :
    (fallingFact p k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fallingFact_succ]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsub : (p - (k : MvPolynomial σ R)).totalDegree ≤ p.totalDegree := by
      rw [← MvPolynomial.C_eq_natCast]
      exact MvPolynomial.totalDegree_sub_C_le p (k : R)
    calc
      (fallingFact p k).totalDegree + (p - (k : MvPolynomial σ R)).totalDegree
        ≤ k * p.totalDegree + p.totalDegree := Nat.add_le_add ih hsub
      _ = (k + 1) * p.totalDegree := by ring

/-- Vanishing of `m^{\underline{k}}` when `m < k` for natural numbers cast to a ring. -/
theorem fallingFact_natCast_eq_zero_of_lt {R : Type*} [Ring R] {m k : ℕ} (h : m < k) :
    fallingFact (m : R) k = 0 := by
  have hk : k = (m + 1) + (k - (m + 1)) := by omega
  rw [hk, fallingFact_add, fallingFact_succ, sub_self, mul_zero, zero_mul]

/-- The falling factorial `k^{\underline{k}}` equals `k!` in any ring. -/
theorem fallingFact_natCast_self {R : Type*} [Ring R] (k : ℕ) :
    fallingFact (k : R) k = (k.factorial : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fallingFact_succ_left, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ih,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- Half-integer falling factorials `(m - 1/2)^{\underline{k}}` never vanish in `ℂ`. -/
theorem fallingFact_half_int_ne_zero (m : ℤ) (k : ℕ) :
    fallingFact ((m : ℂ) - 1 / 2) k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fallingFact_succ]
    refine mul_ne_zero ih ?_
    intro h0
    have h1 : (((2 * (m - (k : ℤ)) : ℤ) : ℂ)) = ((1 : ℤ) : ℂ) := by
      push_cast
      calc
        2 * ((m : ℂ) - (k : ℂ)) = 2 * ((m : ℂ) - 1 / 2 - (k : ℂ)) + 1 := by ring
        _ = 1 := by rw [h0, mul_zero, zero_add]
    have h2 : 2 * (m - (k : ℤ)) = 1 := Int.cast_injective h1
    omega

/-- Non-vanishing of `(a - (b + 1/2))^{\underline{k}}` in `ℂ` for `a, b, k : ℕ`. -/
theorem fallingFact_nat_sub_half_ne_zero (a b k : ℕ) :
    fallingFact ((a : ℂ) - ((b : ℂ) + 1 / 2)) k ≠ 0 := by
  simpa [Int.cast_sub, Int.cast_natCast, sub_sub, add_sub_assoc] using
    fallingFact_half_int_ne_zero ((a : ℤ) - (b : ℤ)) k

/-- Non-vanishing of `(n + 1/2)^{\underline{k}}` in `ℂ` for `n, k : ℕ`. -/
theorem fallingFact_nat_add_half_ne_zero (n k : ℕ) :
    fallingFact ((n : ℂ) + 1 / 2) k ≠ 0 := by
  have h := fallingFact_half_int_ne_zero ((n : ℤ) + 1) k
  have heq : (((n : ℤ) + 1 : ℤ) : ℂ) - 1 / 2 = (n : ℂ) + 1 / 2 := by
    push_cast
    ring
  rwa [heq] at h

/-- Chu–Vandermonde identity for falling factorials in a commutative ring. -/
theorem fallingFact_add_chuVandermonde {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    fallingFact (x + y) k =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : R) * fallingFact x j * fallingFact y (k - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fallingFact_succ, ih, Finset.sum_mul]
    have hsplit :
        ∀ j ∈ Finset.range (k + 1),
          (Nat.choose k j : R) * fallingFact x j * fallingFact y (k - j) *
            (x + y - (k : R)) =
          (Nat.choose k j : R) * fallingFact x (j + 1) * fallingFact y (k - j) +
            (Nat.choose k j : R) * fallingFact x j * fallingFact y (k + 1 - j) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k + 1 - j = (k - j) + 1 by omega]
      rw [fallingFact_succ x j, fallingFact_succ y (k - j)]
      have hcast : ((k - j : ℕ) : R) = (k : R) - (j : R) := Nat.cast_sub hjk
      rw [hcast]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 :
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : R) * fallingFact x (j + 1) * fallingFact y (k - j) =
        (∑ j ∈ Finset.range k,
          (Nat.choose k j : R) * fallingFact x (j + 1) * fallingFact y (k - j)) +
          fallingFact x (k + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, fallingFact_zero,
        Nat.cast_one, one_mul, mul_one]
    have hsum2 :
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : R) * fallingFact x j * fallingFact y (k + 1 - j) =
        fallingFact y (k + 1) +
          ∑ j ∈ Finset.range k,
            (Nat.choose k (j + 1) : R) * fallingFact x (j + 1) * fallingFact y (k - j) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, fallingFact_zero, Nat.cast_one,
        one_mul, one_mul, Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k + 1 - (j + 1) = k - j by omega]
    have hrhs :
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : R) * fallingFact x j * fallingFact y (k + 1 - j) =
        fallingFact y (k + 1) +
          (∑ j ∈ Finset.range k,
            (Nat.choose (k + 1) (j + 1) : R) * fallingFact x (j + 1) *
              fallingFact y (k - j)) +
          fallingFact x (k + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, fallingFact_zero,
        Nat.cast_one, one_mul, mul_one, Finset.sum_range_succ', Nat.choose_zero_right,
        fallingFact_zero, Nat.cast_one, one_mul, one_mul, Nat.sub_zero]
      have hmid :
          ∑ j ∈ Finset.range k,
            (Nat.choose (k + 1) (j + 1) : R) * fallingFact x (j + 1) *
              fallingFact y (k + 1 - (j + 1)) =
          ∑ j ∈ Finset.range k,
            (Nat.choose (k + 1) (j + 1) : R) * fallingFact x (j + 1) *
              fallingFact y (k - j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show k + 1 - (j + 1) = k - j by omega]
      rw [hmid]
      ring
    rw [hsum1, hsum2, hrhs]
    have hpas :
        ∑ j ∈ Finset.range k,
          (Nat.choose (k + 1) (j + 1) : R) * fallingFact x (j + 1) *
            fallingFact y (k - j) =
        (∑ j ∈ Finset.range k,
          (Nat.choose k j : R) * fallingFact x (j + 1) * fallingFact y (k - j)) +
          ∑ j ∈ Finset.range k,
            (Nat.choose k (j + 1) : R) * fallingFact x (j + 1) * fallingFact y (k - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hpas]
    ring

/-- The generalized binomial coefficient `x^{\underline{k}} / k!` in a field `K`. -/
def genChoose {K : Type*} [Field K] (x : K) (k : ℕ) : K :=
  fallingFact x k / (k.factorial : K)

/-- Unfolding lemma for `genChoose`. -/
theorem genChoose_def {K : Type*} [Field K] (x : K) (k : ℕ) :
    genChoose x k = fallingFact x k / (k.factorial : K) :=
  rfl

@[simp]
theorem genChoose_zero {K : Type*} [Field K] (x : K) : genChoose x 0 = 1 := by
  simp [genChoose]

@[simp]
theorem genChoose_one {K : Type*} [Field K] (x : K) : genChoose x 1 = x := by
  simp [genChoose]

/-- Non-vanishing of `genChoose ((n : ℂ) + 1 / 2) k` for `n, k : ℕ`. -/
theorem genChoose_nat_add_half_ne_zero (n k : ℕ) :
    genChoose ((n : ℂ) + 1 / 2) k ≠ 0 := by
  rw [genChoose_def]
  exact div_ne_zero (fallingFact_nat_add_half_ne_zero n k)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-! ### Symmetry and Knop–Sahi characterization -/

noncomputable section

/-- The `ℂ`-algebra automorphism of `MvPolynomial (Fin 2) ℂ` swapping `X 0` and `X 1`. -/
def swapVars : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.renameEquiv ℂ (Equiv.swap 0 1)

/-- Definition lemma for `swapVars`. -/
theorem swapVars_def :
    swapVars = MvPolynomial.renameEquiv ℂ (Equiv.swap 0 1) :=
  rfl

@[simp]
theorem swapVars_X_zero :
    swapVars (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [swapVars_def]

@[simp]
theorem swapVars_X_one :
    swapVars (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simp [swapVars_def]

@[simp]
theorem swapVars_C (c : ℂ) :
    swapVars (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [swapVars_def]

@[simp]
theorem swapVars_swapVars (P : MvPolynomial (Fin 2) ℂ) :
    swapVars (swapVars P) = P := by
  have hsymm : swapVars.symm = swapVars := by
    rw [swapVars_def, MvPolynomial.renameEquiv_symm, Equiv.symm_swap]
  nth_rw 1 [← hsymm]
  exact swapVars.apply_symm_apply P

/-- `swapVars` preserves total degree. -/
theorem totalDegree_swapVars (P : MvPolynomial (Fin 2) ℂ) :
    (swapVars P).totalDegree = P.totalDegree :=
  MvPolynomial.totalDegree_renameEquiv _ P

/-- Evaluation of `swapVars P` swaps the two coordinates. -/
theorem eval_swapVars (v : Fin 2 → ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval v (swapVars P) = MvPolynomial.eval ![v 1, v 0] P := by
  rw [swapVars_def, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  have hfun : v ∘ Equiv.swap 0 1 = ![v 1, v 0] := by
    funext i
    fin_cases i <;> simp
  rw [hfun]

/-- A bivariate polynomial over `ℂ` is symmetric (`MvPolynomial.IsSymmetric`) if and only if
it is fixed by `swapVars`. -/
theorem isSymmetric_iff_swapVars {P : MvPolynomial (Fin 2) ℂ} :
    P.IsSymmetric ↔ swapVars P = P := by
  constructor
  · intro h
    simpa [swapVars_def, MvPolynomial.renameEquiv_apply] using h (Equiv.swap 0 1)
  · intro h σ
    have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (σ 0).isLt with h | h
        · left; exact Fin.ext (Nat.lt_one_iff.mp h)
        · right; exact Fin.ext h
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (σ 1).isLt with h | h
        · left; exact Fin.ext (Nat.lt_one_iff.mp h)
        · right; exact Fin.ext h
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · left
        ext i
        fin_cases i
        · simpa using congrArg Fin.val h0
        · simpa using congrArg Fin.val h1
      · right
        ext i
        fin_cases i
        · simpa using congrArg Fin.val h0
        · simpa using congrArg Fin.val h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rcases hσ with rfl | rfl
    · simp
    · simpa [swapVars_def, MvPolynomial.renameEquiv_apply] using h

/-- Symmetry is preserved under `aeval` by variable substitutions commuting with `swapVars`. -/
theorem isSymmetric_aeval {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsSymmetric) {f : Fin 2 → MvPolynomial (Fin 2) ℂ}
    (hf0 : swapVars (f 0) = f 1) (hf1 : swapVars (f 1) = f 0) :
    (MvPolynomial.aeval f P).IsSymmetric := by
  have hcomp : swapVars.toAlgHom.comp (MvPolynomial.aeval f) =
      (MvPolynomial.aeval f).comp swapVars.toAlgHom := by
    ext i
    fin_cases i
    · simp [hf0]
    · simp [hf1]
  rw [isSymmetric_iff_swapVars] at hP ⊢
  calc
    swapVars (MvPolynomial.aeval f P)
      = (swapVars.toAlgHom.comp (MvPolynomial.aeval f)) P := rfl
    _ = (MvPolynomial.aeval f) (swapVars P) := congrArg (· P) hcomp
    _ = MvPolynomial.aeval f P := by rw [hP]

/-- The shifted point `μ + ρ = (μ₁ - (n + 1/2), μ₂)` for `ρ = (-n - 1/2, 0)`. -/
def shiftedPt (n : ℕ) (μ : ℕ × ℕ) : Fin 2 → ℂ :=
  ![(μ.1 : ℂ) - ((n : ℂ) + 1 / 2), (μ.2 : ℂ)]

/-- Definition lemma for `shiftedPt`. -/
theorem shiftedPt_def (n : ℕ) (μ : ℕ × ℕ) :
    shiftedPt n μ = ![(μ.1 : ℂ) - ((n : ℂ) + 1 / 2), (μ.2 : ℂ)] :=
  rfl

@[simp]
theorem shiftedPt_zero (n : ℕ) (μ : ℕ × ℕ) :
    shiftedPt n μ 0 = (μ.1 : ℂ) - ((n : ℂ) + 1 / 2) :=
  rfl

@[simp]
theorem shiftedPt_one (n : ℕ) (μ : ℕ × ℕ) :
    shiftedPt n μ 1 = (μ.2 : ℂ) :=
  rfl

/-- The Knop–Sahi normalization constant
`(ν₁ - ν₂)! · ν₂! · (ν₁ - (n + 1/2))^{\underline{ν₂}}`. -/
def knopSahiNorm (n : ℕ) (ν : ℕ × ℕ) : ℂ :=
  ((ν.1 - ν.2).factorial : ℂ) * (ν.2.factorial : ℂ) *
    fallingFact ((ν.1 : ℂ) - ((n : ℂ) + 1 / 2)) ν.2

/-- Definition lemma for `knopSahiNorm`. -/
theorem knopSahiNorm_def (n : ℕ) (ν : ℕ × ℕ) :
    knopSahiNorm n ν = ((ν.1 - ν.2).factorial : ℂ) * (ν.2.factorial : ℂ) *
      fallingFact ((ν.1 : ℂ) - ((n : ℂ) + 1 / 2)) ν.2 :=
  rfl

@[simp]
theorem knopSahiNorm_zero (n k : ℕ) : knopSahiNorm n (k, 0) = (k.factorial : ℂ) := by
  simp [knopSahiNorm]

/-- The normalization constant `knopSahiNorm n ν` is nonzero for all `n` and `ν`. -/
theorem knopSahiNorm_ne_zero (n : ℕ) (ν : ℕ × ℕ) : knopSahiNorm n ν ≠ 0 := by
  rw [knopSahiNorm_def]
  exact mul_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (fallingFact_nat_sub_half_ne_zero ν.1 n ν.2)

/-- Characterization of the Knop–Sahi interpolation polynomial `P_ν^ρ` for `ρ = (-n - 1/2, 0)`. -/
structure IsKnopSahiPoly (n : ℕ) (ν : ℕ × ℕ) (P : MvPolynomial (Fin 2) ℂ) : Prop where
  /-- Symmetry in the two variables `X 0` and `X 1`. -/
  symmetric : P.IsSymmetric
  /-- Total degree at most `|ν| = ν₁ + ν₂`. -/
  totalDegree_le : P.totalDegree ≤ ν.1 + ν.2
  /-- Vanishing on all shifted partitions `μ + ρ` with `μ ≠ ν` and `|μ| ≤ |ν|`. -/
  vanish : ∀ μ : ℕ × ℕ, μ.2 ≤ μ.1 → μ.1 + μ.2 ≤ ν.1 + ν.2 → μ ≠ ν →
    MvPolynomial.eval (shiftedPt n μ) P = 0
  /-- Normalization value at `ν + ρ`. -/
  eval_self : MvPolynomial.eval (shiftedPt n ν) P = knopSahiNorm n ν

/-- Equivalence characterization of `IsKnopSahiPoly`. -/
theorem isKnopSahiPoly_iff {n : ℕ} {ν : ℕ × ℕ} {P : MvPolynomial (Fin 2) ℂ} :
    IsKnopSahiPoly n ν P ↔
      P.IsSymmetric ∧ P.totalDegree ≤ ν.1 + ν.2 ∧
        (∀ μ : ℕ × ℕ, μ.2 ≤ μ.1 → μ.1 + μ.2 ≤ ν.1 + ν.2 → μ ≠ ν →
          MvPolynomial.eval (shiftedPt n μ) P = 0) ∧
        MvPolynomial.eval (shiftedPt n ν) P = knopSahiNorm n ν where
  mp h := ⟨h.symmetric, h.totalDegree_le, h.vanish, h.eval_self⟩
  mpr h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-! ### Auxiliary multivariate polynomial helpers -/

private theorem totalDegree_aeval_le {σ R : Type*} [CommSemiring R]
    {f : σ → MvPolynomial σ R} (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i ∈ d.support, (f i ^ d i).totalDegree
      ≤ ∑ i ∈ d.support, d i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ d.support, d i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hf i)
    _ = d.sum fun _ e ↦ e := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd

private theorem funext_fin2 {α : Type*} {f g : Fin 2 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

private theorem eval_aeval_fin2 (v : Fin 2 → ℂ) (f : Fin 2 → MvPolynomial (Fin 2) ℂ)
    (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem eval_eval₂_X_zero (Q : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    Polynomial.eval z (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] Q) =
      MvPolynomial.eval ![z, 0] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

private theorem natDegree_eval₂_X_zero_le (Q : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] Q).natDegree ≤ Q.totalDegree := by
  conv_lhs => rw [Q.as_sum, MvPolynomial.eval₂_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [MvPolynomial.eval₂_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  cases h1 : m 1 with
  | zero =>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_zero,
      mul_one, Polynomial.natDegree_X_pow]
    have hm_le : m 0 + m 1 ≤ Q.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
    omega
  | succ k =>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_pow (Nat.succ_ne_zero k), mul_zero, Polynomial.natDegree_zero, Nat.zero_le]

private theorem coeff_eval₂_X_zero (Q : MvPolynomial (Fin 2) ℂ) (k : ℕ) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] Q).coeff k =
      Q.coeff (Finsupp.single 0 k) := by
  conv_lhs => rw [Q.as_sum, MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff]
  have hterm :
      ∀ m ∈ Q.support,
        (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0]
            (MvPolynomial.monomial m (Q.coeff m))).coeff k =
          if m = Finsupp.single 0 k then Q.coeff m else 0 := by
    intro m _
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    by_cases hm1 : m 1 = 0
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hm1,
        pow_zero, mul_one, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      have hiff : m 0 = k ↔ m = Finsupp.single 0 k := by
        constructor
        · intro hk
          ext i
          fin_cases i
          · simp [hk]
          · simp [hm1]
        · rintro rfl
          simp
      simp [Finsupp.single_apply, hiff]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_pow hm1, mul_zero, Polynomial.coeff_zero]
      rw [eq_comm, ite_eq_right_iff]
      intro hsingle
      exfalso
      apply hm1
      rw [hsingle]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

/-! ### Uniqueness via vanishing on shifted partitions -/

/-- A symmetric bivariate polynomial over `ℂ` of total degree at most `d` that vanishes at
`shiftedPt n μ` for all partitions `μ` with `|μ| ≤ d` is identically zero. -/
theorem eq_zero_of_isSymmetric_of_vanish (n d : ℕ) (Q : MvPolynomial (Fin 2) ℂ)
    (hsym : Q.IsSymmetric) (hdeg : Q.totalDegree ≤ d)
    (hvan : ∀ μ : ℕ × ℕ, μ.2 ≤ μ.1 → μ.1 + μ.2 ≤ d →
      MvPolynomial.eval (shiftedPt n μ) Q = 0) :
    Q = 0 := by
  induction d using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    let g : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] Q
    let pts : Finset ℂ :=
      (Finset.range (d + 1)).image (fun k : ℕ ↦ (k : ℂ) - ((n : ℂ) + 1 / 2))
    have hinj : Function.Injective (fun k : ℕ ↦ (k : ℂ) - ((n : ℂ) + 1 / 2)) := by
      intro a b hab
      exact Nat.cast_injective (sub_left_injective hab)
    have hcard : g.natDegree < pts.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      exact (natDegree_eval₂_X_zero_le Q).trans_lt (Nat.lt_succ_of_le hdeg)
    have hg_van : ∀ z ∈ pts, g.eval z = 0 := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [g]
      rw [eval_eval₂_X_zero]
      have hpt : (![(k : ℂ) - ((n : ℂ) + 1 / 2), 0] : Fin 2 → ℂ) = shiftedPt n (k, 0) := by
        apply funext_fin2 <;> simp
      rw [hpt]
      exact hvan (k, 0) (Nat.zero_le k) (by simpa using hkd)
    have hg0 : g = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' g pts hg_van hcard
    have hm1_ne : ∀ m ∈ Q.support, m 1 ≠ 0 := by
      intro m hm hm1
      have hcm := coeff_eval₂_X_zero Q (m 0)
      change g.coeff (m 0) = Q.coeff (Finsupp.single 0 (m 0)) at hcm
      rw [hg0, Polynomial.coeff_zero] at hcm
      have hm_eq : m = Finsupp.single 0 (m 0) := by
        ext i
        fin_cases i
        · simp
        · simp [hm1]
      rw [← hm_eq] at hcm
      exact MvPolynomial.mem_support_iff.mp hm hcm.symm
    have hX1 : MvPolynomial.X (1 : Fin 2) ∣ Q := by
      rw [Q.as_sum]
      refine Finset.dvd_sum fun m hm ↦ ?_
      exact MvPolynomial.X_dvd_monomial.mpr (Or.inr (hm1_ne m hm))
    obtain ⟨Q₁, hQ₁⟩ := hX1
    have hswapQ : swapVars Q = Q := isSymmetric_iff_swapVars.mp hsym
    have hX0_Q : MvPolynomial.X (0 : Fin 2) ∣ MvPolynomial.X 1 * Q₁ := by
      have hdvd : swapVars (MvPolynomial.X 1) ∣ swapVars Q := map_dvd swapVars ⟨Q₁, hQ₁⟩
      rw [swapVars_X_one, hswapQ] at hdvd
      rwa [hQ₁] at hdvd
    have hX0_Q₁ : MvPolynomial.X (0 : Fin 2) ∣ Q₁ := by
      rcases MvPolynomial.X_dvd_mul_iff.mp hX0_Q with h01 | h0Q₁
      · exfalso
        have h01' : (0 : Fin 2) = 1 := MvPolynomial.X_dvd_X.mp h01
        exact absurd h01' (by decide)
      · exact h0Q₁
    obtain ⟨R, hR⟩ := hX0_Q₁
    have hQR : Q = MvPolynomial.X 0 * MvPolynomial.X 1 * R := by
      rw [hQ₁, hR]
      ring
    by_cases hR0 : R = 0
    · rw [hQR, hR0, mul_zero]
    have hX0X1_ne : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
    have hdeg_X0X1 :
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).totalDegree = 2 := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 0)
        (MvPolynomial.X_ne_zero 1), MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    have hdeg_Q : Q.totalDegree = 2 + R.totalDegree := by
      rw [hQR, MvPolynomial.totalDegree_mul_of_isDomain hX0X1_ne hR0, hdeg_X0X1]
    have hd2 : 2 ≤ d := by omega
    have hsymR : R.IsSymmetric := by
      rw [isSymmetric_iff_swapVars]
      have hmul :
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) * swapVars R =
            (MvPolynomial.X 0 * MvPolynomial.X 1) * R := by
        calc
          (MvPolynomial.X 0 * MvPolynomial.X 1) * swapVars R
            = (swapVars (MvPolynomial.X 1) * swapVars (MvPolynomial.X 0)) * swapVars R := by
              simp
          _ = swapVars (MvPolynomial.X 0 * MvPolynomial.X 1 * R) := by
              rw [map_mul, map_mul]
              ring
          _ = swapVars Q := by rw [← hQR]
          _ = Q := hswapQ
          _ = (MvPolynomial.X 0 * MvPolynomial.X 1) * R := hQR
      exact mul_left_cancel₀ hX0X1_ne hmul
    let add1 : Fin 2 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0 + 1, MvPolynomial.X 1 + 1]
    let sub1 : Fin 2 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1]
    let R_shift : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval add1 R
    have hsym_shift : R_shift.IsSymmetric := by
      refine isSymmetric_aeval hsymR ?_ ?_
      · simp [add1]
      · simp [add1]
    have hdeg_shift : R_shift.totalDegree ≤ d - 2 := by
      have hf : ∀ i : Fin 2, (add1 i).totalDegree ≤ 1 := by
        intro i
        fin_cases i
        · refine (MvPolynomial.totalDegree_add _ _).trans ?_
          simp
        · refine (MvPolynomial.totalDegree_add _ _).trans ?_
          simp
      exact (totalDegree_aeval_le hf R).trans (by omega)
    have hvan_shift : ∀ η : ℕ × ℕ, η.2 ≤ η.1 → η.1 + η.2 ≤ d - 2 →
        MvPolynomial.eval (shiftedPt n η) R_shift = 0 := by
      intro η hη12 hηdeg
      let μ : ℕ × ℕ := (η.1 + 1, η.2 + 1)
      have hμ12 : μ.2 ≤ μ.1 := Nat.succ_le_succ hη12
      have hμdeg : μ.1 + μ.2 ≤ d := by
        dsimp only [μ]
        omega
      have hQμ := hvan μ hμ12 hμdeg
      rw [hQR, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_X] at hQμ
      have hpt0 : shiftedPt n μ 0 ≠ 0 := by
        simpa [shiftedPt, μ, fallingFact_one] using
          fallingFact_nat_sub_half_ne_zero (η.1 + 1) n 1
      have hpt1 : shiftedPt n μ 1 ≠ 0 := by
        simp only [shiftedPt_one, μ, Nat.cast_add, Nat.cast_one]
        exact_mod_cast Nat.succ_ne_zero η.2
      have hRμ : MvPolynomial.eval (shiftedPt n μ) R = 0 :=
        (mul_eq_zero.mp hQμ).resolve_left (mul_ne_zero hpt0 hpt1)
      have heval_shift :
          MvPolynomial.eval (shiftedPt n η) R_shift = MvPolynomial.eval (shiftedPt n μ) R := by
        dsimp only [R_shift]
        rw [eval_aeval_fin2]
        have hpt : (fun i ↦ MvPolynomial.eval (shiftedPt n η) (add1 i)) = shiftedPt n μ := by
          apply funext_fin2
          · simp only [add1, Matrix.cons_val_zero, MvPolynomial.eval_add, MvPolynomial.eval_X,
              map_one, shiftedPt_zero, μ, Nat.cast_add, Nat.cast_one]
            ring
          · simp only [add1, Matrix.cons_val_one, Matrix.cons_val_fin_one, MvPolynomial.eval_add,
              MvPolynomial.eval_X, map_one, shiftedPt_one, μ, Nat.cast_add, Nat.cast_one]
        rw [hpt]
      rwa [heval_shift]
    have hR_shift_eq : R_shift = 0 :=
      ih (d - 2) (by omega) R_shift hsym_shift hdeg_shift hvan_shift
    have hR_zero : R = 0 := by
      have hback : MvPolynomial.aeval sub1 R_shift = R := by
        dsimp only [R_shift]
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        have hid : (fun i : Fin 2 ↦ MvPolynomial.aeval sub1 (add1 i)) = MvPolynomial.X := by
          funext i
          fin_cases i <;> simp [add1, sub1]
        rw [hid, MvPolynomial.aeval_X_left_apply]
      rw [← hback, hR_shift_eq, map_zero]
    exact absurd hR_zero hR0

/-! ### Explicit construction, symmetry, shift property, and evaluation formulas -/

/-- The harmonic Knop–Sahi interpolation polynomial `P_{(k, 0)}^ρ` in two variables over `ℂ`
for `ρ = (-n - 1/2, 0)`. -/
def knopSahiHarmPoly (n k : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (genChoose ((n : ℂ) + 1 / 2) k)⁻¹ *
    ∑ i ∈ Finset.range (k + 1),
      MvPolynomial.C (genChoose ((n : ℂ) + 1 / 2) (k - i) *
          genChoose ((n : ℂ) + 1 / 2) i) *
        fallingFact (MvPolynomial.X 0 + MvPolynomial.C ((n : ℂ) + 1 / 2 - (i : ℂ))) (k - i) *
        fallingFact (MvPolynomial.X 1) i

/-- Definition lemma for `knopSahiHarmPoly`. -/
theorem knopSahiHarmPoly_def (n k : ℕ) :
    knopSahiHarmPoly n k =
      MvPolynomial.C (genChoose ((n : ℂ) + 1 / 2) k)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          MvPolynomial.C (genChoose ((n : ℂ) + 1 / 2) (k - i) *
              genChoose ((n : ℂ) + 1 / 2) i) *
            fallingFact (MvPolynomial.X 0 + MvPolynomial.C ((n : ℂ) + 1 / 2 - (i : ℂ))) (k - i) *
            fallingFact (MvPolynomial.X 1) i :=
  rfl

private theorem sum_range_sub_eq_sum_ite {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), f i j =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), if i + j ≤ k then f i j else 0 := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Symmetric Chu–Vandermonde double-sum expansion of `knopSahiHarmPoly n k`. -/
theorem knopSahiHarmPoly_eq_symm_sum (n k : ℕ) :
    knopSahiHarmPoly n k =
      MvPolynomial.C (genChoose ((n : ℂ) + 1 / 2) k)⁻¹ *
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
          MvPolynomial.C
              (fallingFact ((n : ℂ) + 1 / 2) (k - i) * fallingFact ((n : ℂ) + 1 / 2) (k - j) /
                ((i.factorial : ℂ) * (j.factorial : ℂ) * ((k - i - j).factorial : ℂ))) *
            fallingFact (MvPolynomial.X 0) j * fallingFact (MvPolynomial.X 1) i := by
  rw [knopSahiHarmPoly_def]
  set a : ℂ := (n : ℂ) + 1 / 2
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [fallingFact_add_chuVandermonde (MvPolynomial.X 0) (MvPolynomial.C (a - (i : ℂ))) (k - i)]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmap : fallingFact (MvPolynomial.C (a - (i : ℂ)) : MvPolynomial (Fin 2) ℂ) (k - i - j) =
      MvPolynomial.C (fallingFact (a - (i : ℂ)) (k - i - j)) :=
    (map_fallingFact (MvPolynomial.C (σ := Fin 2) : ℂ →+* MvPolynomial (Fin 2) ℂ)
      (a - (i : ℂ)) (k - i - j)).symm
  rw [hmap, ← MvPolynomial.C_eq_natCast]
  have hchoose : ((Nat.choose (k - i) j : ℕ) : ℂ) * (j.factorial : ℂ) *
      ((k - i - j).factorial : ℂ) = ((k - i).factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hjfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkijfac : ((k - i - j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i - j))
  have hkifac : ((k - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hifac : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hchoose_eq : ((Nat.choose (k - i) j : ℕ) : ℂ) =
      ((k - i).factorial : ℂ) / ((j.factorial : ℂ) * ((k - i - j).factorial : ℂ)) :=
    eq_div_of_mul_eq (mul_ne_zero hjfac hkijfac) (by simpa [mul_assoc] using hchoose)
  have hff_add :
      fallingFact a i * fallingFact (a - (i : ℂ)) (k - i - j) = fallingFact a (k - j) := by
    rw [← fallingFact_add, show i + (k - i - j) = k - j by omega]
  have hscalar :
      genChoose a (k - i) * genChoose a i * ((Nat.choose (k - i) j : ℕ) : ℂ) *
          fallingFact (a - (i : ℂ)) (k - i - j) =
        fallingFact a (k - i) * fallingFact a (k - j) /
          ((i.factorial : ℂ) * (j.factorial : ℂ) * ((k - i - j).factorial : ℂ)) := by
    rw [genChoose_def, genChoose_def, hchoose_eq]
    calc
      fallingFact a (k - i) / ((k - i).factorial : ℂ) * (fallingFact a i / (i.factorial : ℂ)) *
            (((k - i).factorial : ℂ) / ((j.factorial : ℂ) * ((k - i - j).factorial : ℂ))) *
            fallingFact (a - (i : ℂ)) (k - i - j)
        = fallingFact a (k - i) * (fallingFact a i * fallingFact (a - (i : ℂ)) (k - i - j)) /
            ((i.factorial : ℂ) * (j.factorial : ℂ) * ((k - i - j).factorial : ℂ)) := by
          field_simp [hkifac, hifac, hjfac, hkijfac]
      _ = fallingFact a (k - i) * fallingFact a (k - j) /
            ((i.factorial : ℂ) * (j.factorial : ℂ) * ((k - i - j).factorial : ℂ)) := by
          rw [hff_add]
  calc
    MvPolynomial.C (σ := Fin 2) (genChoose a (k - i) * genChoose a i) *
        (MvPolynomial.C ((Nat.choose (k - i) j : ℕ) : ℂ) *
          fallingFact (MvPolynomial.X (0 : Fin 2)) j *
          MvPolynomial.C (fallingFact (a - (i : ℂ)) (k - i - j))) *
        fallingFact (MvPolynomial.X (1 : Fin 2)) i
      = MvPolynomial.C (σ := Fin 2)
          (genChoose a (k - i) * genChoose a i * ((Nat.choose (k - i) j : ℕ) : ℂ) *
            fallingFact (a - (i : ℂ)) (k - i - j)) *
        fallingFact (MvPolynomial.X (0 : Fin 2)) j *
        fallingFact (MvPolynomial.X (1 : Fin 2)) i := by
          simp only [MvPolynomial.C_mul]
          ring
    _ = MvPolynomial.C (σ := Fin 2)
          (fallingFact a (k - i) * fallingFact a (k - j) /
            ((i.factorial : ℂ) * (j.factorial : ℂ) * ((k - i - j).factorial : ℂ))) *
        fallingFact (MvPolynomial.X (0 : Fin 2)) j *
        fallingFact (MvPolynomial.X (1 : Fin 2)) i := by
          rw [hscalar]

/-- Symmetry of the harmonic Knop–Sahi polynomial `knopSahiHarmPoly n k`. -/
theorem isSymmetric_knopSahiHarmPoly (n k : ℕ) :
    (knopSahiHarmPoly n k).IsSymmetric := by
  rw [isSymmetric_iff_swapVars, knopSahiHarmPoly_eq_symm_sum, map_mul, swapVars_C]
  congr 1
  let a : ℂ := (n : ℂ) + 1 / 2
  let term : ℕ → ℕ → MvPolynomial (Fin 2) ℂ := fun i j ↦
    MvPolynomial.C
        (fallingFact a (k - i) * fallingFact a (k - j) /
          ((i.factorial : ℂ) * (j.factorial : ℂ) * ((k - i - j).factorial : ℂ))) *
      fallingFact (MvPolynomial.X 0) j * fallingFact (MvPolynomial.X 1) i
  change swapVars (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), term i j) =
    ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), term i j
  rw [map_sum]
  have hswap :
      ∀ i j : ℕ, swapVars (term i j) = term j i := by
    intro i j
    dsimp only [term]
    rw [map_mul, map_mul, swapVars_C, map_fallingFact, map_fallingFact, swapVars_X_zero,
      swapVars_X_one, Nat.sub_right_comm k i j]
    have hcoeff :
        fallingFact a (k - i) * fallingFact a (k - j) /
            ((i.factorial : ℂ) * (j.factorial : ℂ) * ((k - j - i).factorial : ℂ)) =
          fallingFact a (k - j) * fallingFact a (k - i) /
            ((j.factorial : ℂ) * (i.factorial : ℂ) * ((k - j - i).factorial : ℂ)) := by
      ring
    rw [hcoeff]
    ring
  have hmap :
      ∑ i ∈ Finset.range (k + 1),
          swapVars (∑ j ∈ Finset.range (k - i + 1), term i j) =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), term j i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hswap i j
  rw [hmap, sum_range_sub_eq_sum_ite, sum_range_sub_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_comm]

/-- Total degree bound `(knopSahiHarmPoly n k).totalDegree ≤ k`. -/
theorem totalDegree_knopSahiHarmPoly_le (n k : ℕ) :
    (knopSahiHarmPoly n k).totalDegree ≤ k := by
  rw [knopSahiHarmPoly_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hC : (MvPolynomial.C (σ := Fin 2) (genChoose ((n : ℂ) + 1 / 2) (k - i) *
      genChoose ((n : ℂ) + 1 / 2) i)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hx :
      (MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (σ := Fin 2) ((n : ℂ) + 1 / 2 - (i : ℂ))).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]; decide)
  have h1 :
      (fallingFact
        (MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (σ := Fin 2) ((n : ℂ) + 1 / 2 - (i : ℂ))) (k - i)).totalDegree ≤
        k - i := by
    have hle := totalDegree_fallingFact_le
      (MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (σ := Fin 2) ((n : ℂ) + 1 / 2 - (i : ℂ))) (k - i)
    exact hle.trans (by simpa using Nat.mul_le_mul_left (k - i) hx)
  have h2 : (fallingFact (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) i).totalDegree ≤
      i := by
    have hle := totalDegree_fallingFact_le (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) i
    simpa [MvPolynomial.totalDegree_X] using hle
  have hprod :
      (MvPolynomial.C (σ := Fin 2) (genChoose ((n : ℂ) + 1 / 2) (k - i) *
            genChoose ((n : ℂ) + 1 / 2) i) *
          fallingFact
            (MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C (σ := Fin 2) ((n : ℂ) + 1 / 2 - (i : ℂ)))
            (k - i)).totalDegree ≤ k - i :=
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [hC, zero_add]; exact h1)
  exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hprod h2).trans_eq (by omega))

private theorem eval_knopSahiHarmPoly (n k : ℕ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (knopSahiHarmPoly n k) =
      (genChoose ((n : ℂ) + 1 / 2) k)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          genChoose ((n : ℂ) + 1 / 2) (k - i) * genChoose ((n : ℂ) + 1 / 2) i *
            fallingFact (x + ((n : ℂ) + 1 / 2) - (i : ℂ)) (k - i) * fallingFact y i := by
  rw [knopSahiHarmPoly_def, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_fallingFact,
    eval_fallingFact, MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf

/-- Explicit formula for `knopSahiHarmPoly n k` evaluated at `shiftedPt n μ` normalized by
`knopSahiNorm n (k, 0)` (used in Proposition 5.6 and Proposition 5.7, `CapHarmFormula`). -/
theorem eval_knopSahiHarmPoly_div_norm (n k : ℕ) (μ : ℕ × ℕ) :
    MvPolynomial.eval (shiftedPt n μ) (knopSahiHarmPoly n k) / knopSahiNorm n (k, 0) =
      (fallingFact ((n : ℂ) + 1 / 2) k)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          genChoose ((n : ℂ) + 1 / 2) (k - i) * genChoose ((n : ℂ) + 1 / 2) i *
            fallingFact ((μ.1 : ℂ) - (i : ℂ)) (k - i) * fallingFact (μ.2 : ℂ) i := by
  rw [shiftedPt_def, eval_knopSahiHarmPoly, knopSahiNorm_zero, genChoose_def]
  have hsub : ∀ i : ℕ, (μ.1 : ℂ) - ((n : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) - (i : ℂ) =
      (μ.1 : ℂ) - (i : ℂ) := fun i ↦ by ring
  simp_rw [hsub]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hff : fallingFact ((n : ℂ) + 1 / 2) k ≠ 0 := fallingFact_nat_add_half_ne_zero n k
  field_simp [hfac, hff]

/-- `knopSahiHarmPoly n k` satisfies the Knop–Sahi characterization for `(k, 0)`. -/
theorem isKnopSahiPoly_knopSahiHarmPoly (n k : ℕ) :
    IsKnopSahiPoly n (k, 0) (knopSahiHarmPoly n k) := by
  refine ⟨isSymmetric_knopSahiHarmPoly n k, ?_, ?_, ?_⟩
  · simpa using totalDegree_knopSahiHarmPoly_le n k
  · intro μ hμ12 hμdeg hμne
    rw [shiftedPt_def, eval_knopSahiHarmPoly]
    have hsum0 :
        ∑ i ∈ Finset.range (k + 1),
          genChoose ((n : ℂ) + 1 / 2) (k - i) * genChoose ((n : ℂ) + 1 / 2) i *
            fallingFact ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) - (i : ℂ)) (k - i) *
            fallingFact (μ.2 : ℂ) i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : μ.2 < i
      · rw [fallingFact_natCast_eq_zero_of_lt hi, mul_zero]
      · have hiμ2 : i ≤ μ.2 := Nat.le_of_not_lt hi
        have hiμ1 : i ≤ μ.1 := hiμ2.trans hμ12
        have hμ1_lt : μ.1 < k := by
          by_contra hk
          have hk1 : k ≤ μ.1 := Nat.le_of_not_lt hk
          have hμeq : μ = (k, 0) := Prod.ext (by omega) (by omega)
          exact hμne hμeq
        have hdiff : μ.1 - i < k - i := by omega
        have hcast :
            (μ.1 : ℂ) - ((n : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) - (i : ℂ) =
              ((μ.1 - i : ℕ) : ℂ) := by
          rw [Nat.cast_sub hiμ1]
          ring
        rw [hcast, fallingFact_natCast_eq_zero_of_lt hdiff, mul_zero, zero_mul]
    rw [hsum0, mul_zero]
  · rw [shiftedPt_def, eval_knopSahiHarmPoly, knopSahiNorm_zero]
    have hsingle :
        ∑ i ∈ Finset.range (k + 1),
          genChoose ((n : ℂ) + 1 / 2) (k - i) * genChoose ((n : ℂ) + 1 / 2) i *
            fallingFact ((k : ℂ) - ((n : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) - (i : ℂ)) (k - i) *
            fallingFact (0 : ℂ) i =
          genChoose ((n : ℂ) + 1 / 2) k * (k.factorial : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · simp [fallingFact_natCast_self]
      · intro i _ hi0
        have hi_pos : (0 : ℕ) < i := Nat.pos_of_ne_zero hi0
        have hzero : fallingFact ((0 : ℕ) : ℂ) i = 0 := fallingFact_natCast_eq_zero_of_lt hi_pos
        rw [Nat.cast_zero] at hzero
        exact mul_eq_zero_of_right _ hzero
      · intro h0
        exfalso
        exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
    dsimp only
    rw [Nat.cast_zero, hsingle, ← mul_assoc,
      inv_mul_cancel₀ (genChoose_nat_add_half_ne_zero n k), one_mul]

/-- Explicit construction of the two-variable Knop–Sahi interpolation polynomial `P_ν^ρ`
for `ρ = (-n - 1/2, 0)`. -/
def knopSahiPoly (n : ℕ) (ν : ℕ × ℕ) : MvPolynomial (Fin 2) ℂ :=
  fallingFact (MvPolynomial.X 0) ν.2 * fallingFact (MvPolynomial.X 1) ν.2 *
    MvPolynomial.aeval
      ![MvPolynomial.X 0 - (ν.2 : MvPolynomial (Fin 2) ℂ),
        MvPolynomial.X 1 - (ν.2 : MvPolynomial (Fin 2) ℂ)]
      (knopSahiHarmPoly n (ν.1 - ν.2))

/-- Definition lemma for `knopSahiPoly`. -/
theorem knopSahiPoly_def (n : ℕ) (ν : ℕ × ℕ) :
    knopSahiPoly n ν =
      fallingFact (MvPolynomial.X 0) ν.2 * fallingFact (MvPolynomial.X 1) ν.2 *
        MvPolynomial.aeval
          ![MvPolynomial.X 0 - (ν.2 : MvPolynomial (Fin 2) ℂ),
            MvPolynomial.X 1 - (ν.2 : MvPolynomial (Fin 2) ℂ)]
          (knopSahiHarmPoly n (ν.1 - ν.2)) :=
  rfl

/-- At `ν₂ = 0`, `knopSahiPoly n (k, 0)` reduces to `knopSahiHarmPoly n k`. -/
theorem knopSahiPoly_zero (n k : ℕ) :
    knopSahiPoly n (k, 0) = knopSahiHarmPoly n k := by
  rw [knopSahiPoly_def]
  have harg :
      ![MvPolynomial.X (0 : Fin 2) - ((0 : ℕ) : MvPolynomial (Fin 2) ℂ),
        MvPolynomial.X (1 : Fin 2) - ((0 : ℕ) : MvPolynomial (Fin 2) ℂ)] =
        (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℂ) := by
    apply funext_fin2 <;> simp
  simp only [Nat.sub_zero, fallingFact_zero, mul_one, one_mul]
  rw [harg, MvPolynomial.aeval_X_left_apply]

/-- Shift recurrence `P_ν^ρ(x, y) = x y P_{(ν₁ - 1, ν₂ - 1)}^ρ(x - 1, y - 1)` for `1 ≤ ν₂ ≤ ν₁`. -/
theorem knopSahiPoly_shift (n : ℕ) {ν : ℕ × ℕ} (h2 : 1 ≤ ν.2) (h12 : ν.2 ≤ ν.1) :
    knopSahiPoly n ν =
      MvPolynomial.X 0 * MvPolynomial.X 1 *
        MvPolynomial.aeval ![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1]
          (knopSahiPoly n (ν.1 - 1, ν.2 - 1)) := by
  rw [knopSahiPoly_def, knopSahiPoly_def]
  simp only [map_mul, map_fallingFact, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hdiff : (ν.1 - 1) - (ν.2 - 1) = ν.1 - ν.2 := by omega
  let shift1 : Fin 2 → MvPolynomial (Fin 2) ℂ :=
    ![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1]
  have hcomp :
      (fun i : Fin 2 ↦
        MvPolynomial.aeval shift1
          (![MvPolynomial.X (0 : Fin 2) - ((ν.2 - 1 : ℕ) : MvPolynomial (Fin 2) ℂ),
            MvPolynomial.X (1 : Fin 2) - ((ν.2 - 1 : ℕ) : MvPolynomial (Fin 2) ℂ)] i)) =
        ![MvPolynomial.X (0 : Fin 2) - (ν.2 : MvPolynomial (Fin 2) ℂ),
          MvPolynomial.X (1 : Fin 2) - (ν.2 : MvPolynomial (Fin 2) ℂ)] := by
    have hcast :
        ((ν.2 - 1 : ℕ) : MvPolynomial (Fin 2) ℂ) + 1 = (ν.2 : MvPolynomial (Fin 2) ℂ) := by
      exact_mod_cast Nat.sub_add_cancel h2
    apply funext_fin2
    · simp only [shift1, Matrix.cons_val_zero, map_sub, MvPolynomial.aeval_X, map_natCast]
      rw [sub_sub, add_comm 1, hcast]
    · simp only [shift1, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub,
        MvPolynomial.aeval_X, map_natCast]
      rw [sub_sub, add_comm 1, hcast]
  have hff0 :
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) *
          fallingFact (MvPolynomial.X (0 : Fin 2) - 1) (ν.2 - 1) =
        fallingFact (MvPolynomial.X (0 : Fin 2)) ν.2 := by
    have := (fallingFact_succ_left (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
      (ν.2 - 1)).symm
    rwa [Nat.sub_add_cancel h2] at this
  have hff1 :
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) *
          fallingFact (MvPolynomial.X (1 : Fin 2) - 1) (ν.2 - 1) =
        fallingFact (MvPolynomial.X (1 : Fin 2)) ν.2 := by
    have := (fallingFact_succ_left (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)
      (ν.2 - 1)).symm
    rwa [Nat.sub_add_cancel h2] at this
  change fallingFact (MvPolynomial.X 0) ν.2 * fallingFact (MvPolynomial.X 1) ν.2 *
      MvPolynomial.aeval
        ![MvPolynomial.X 0 - (ν.2 : MvPolynomial (Fin 2) ℂ),
          MvPolynomial.X 1 - (ν.2 : MvPolynomial (Fin 2) ℂ)]
        (knopSahiHarmPoly n (ν.1 - ν.2)) =
    MvPolynomial.X 0 * MvPolynomial.X 1 *
      (fallingFact (MvPolynomial.X 0 - 1) (ν.2 - 1) *
        fallingFact (MvPolynomial.X 1 - 1) (ν.2 - 1) *
        (MvPolynomial.aeval fun i ↦
          MvPolynomial.aeval shift1
            (![MvPolynomial.X (0 : Fin 2) - ((ν.2 - 1 : ℕ) : MvPolynomial (Fin 2) ℂ),
              MvPolynomial.X (1 : Fin 2) - ((ν.2 - 1 : ℕ) : MvPolynomial (Fin 2) ℂ)] i))
          (knopSahiHarmPoly n ((ν.1 - 1) - (ν.2 - 1))))
  rw [hdiff, hcomp]
  calc
    fallingFact (MvPolynomial.X 0) ν.2 * fallingFact (MvPolynomial.X 1) ν.2 *
        MvPolynomial.aeval
          ![MvPolynomial.X 0 - (ν.2 : MvPolynomial (Fin 2) ℂ),
            MvPolynomial.X 1 - (ν.2 : MvPolynomial (Fin 2) ℂ)]
          (knopSahiHarmPoly n (ν.1 - ν.2))
      = (MvPolynomial.X 0 * fallingFact (MvPolynomial.X 0 - 1) (ν.2 - 1)) *
          (MvPolynomial.X 1 * fallingFact (MvPolynomial.X 1 - 1) (ν.2 - 1)) *
          MvPolynomial.aeval
            ![MvPolynomial.X 0 - (ν.2 : MvPolynomial (Fin 2) ℂ),
              MvPolynomial.X 1 - (ν.2 : MvPolynomial (Fin 2) ℂ)]
            (knopSahiHarmPoly n (ν.1 - ν.2)) := by rw [hff0, hff1]
    _ = MvPolynomial.X 0 * MvPolynomial.X 1 *
          (fallingFact (MvPolynomial.X 0 - 1) (ν.2 - 1) *
            fallingFact (MvPolynomial.X 1 - 1) (ν.2 - 1) *
            MvPolynomial.aeval
              ![MvPolynomial.X 0 - (ν.2 : MvPolynomial (Fin 2) ℂ),
                MvPolynomial.X 1 - (ν.2 : MvPolynomial (Fin 2) ℂ)]
              (knopSahiHarmPoly n (ν.1 - ν.2))) := by ring

/-- `knopSahiPoly n ν` satisfies `IsKnopSahiPoly n ν` whenever `ν.2 ≤ ν.1`. -/
theorem isKnopSahiPoly_knopSahiPoly (n : ℕ) {ν : ℕ × ℕ} (hν : ν.2 ≤ ν.1) :
    IsKnopSahiPoly n ν (knopSahiPoly n ν) := by
  let subν : Fin 2 → MvPolynomial (Fin 2) ℂ :=
    ![MvPolynomial.X 0 - (ν.2 : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.X 1 - (ν.2 : MvPolynomial (Fin 2) ℂ)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [knopSahiPoly_def]
    refine MvPolynomial.IsSymmetric.mul ?_ ?_
    · rw [isSymmetric_iff_swapVars, map_mul, map_fallingFact, map_fallingFact, swapVars_X_zero,
        swapVars_X_one, mul_comm]
    · refine isSymmetric_aeval (isSymmetric_knopSahiHarmPoly n (ν.1 - ν.2)) ?_ ?_
      · simp
      · simp
  · rw [knopSahiPoly_def]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hff0 :
        (fallingFact (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ν.2).totalDegree ≤
          ν.2 := by
      simpa [MvPolynomial.totalDegree_X] using
        totalDegree_fallingFact_le (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ν.2
    have hff1 :
        (fallingFact (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ν.2).totalDegree ≤
          ν.2 := by
      simpa [MvPolynomial.totalDegree_X] using
        totalDegree_fallingFact_le (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ν.2
    have hf : ∀ i : Fin 2, (subν i).totalDegree ≤ 1 := by
      intro i
      fin_cases i
      · change (MvPolynomial.X (0 : Fin 2) - (ν.2 : MvPolynomial (Fin 2) ℂ)).totalDegree ≤ 1
        rw [← MvPolynomial.C_eq_natCast]
        exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)
      · change (MvPolynomial.X (1 : Fin 2) - (ν.2 : MvPolynomial (Fin 2) ℂ)).totalDegree ≤ 1
        rw [← MvPolynomial.C_eq_natCast]
        exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)
    have haeval :
        (MvPolynomial.aeval subν (knopSahiHarmPoly n (ν.1 - ν.2))).totalDegree ≤ ν.1 - ν.2 :=
      (totalDegree_aeval_le hf _).trans (totalDegree_knopSahiHarmPoly_le n (ν.1 - ν.2))
    change (fallingFact (MvPolynomial.X (0 : Fin 2)) ν.2 *
          fallingFact (MvPolynomial.X (1 : Fin 2)) ν.2).totalDegree +
        (MvPolynomial.aeval subν (knopSahiHarmPoly n (ν.1 - ν.2))).totalDegree ≤ ν.1 + ν.2
    calc
      (fallingFact (MvPolynomial.X (0 : Fin 2)) ν.2 *
            fallingFact (MvPolynomial.X (1 : Fin 2)) ν.2).totalDegree +
          (MvPolynomial.aeval subν (knopSahiHarmPoly n (ν.1 - ν.2))).totalDegree
        ≤ (ν.2 + ν.2) + (ν.1 - ν.2) :=
          Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add hff0 hff1)) haeval
      _ = ν.1 + ν.2 := by omega
  · intro μ hμ12 hμdeg hμne
    rw [knopSahiPoly_def, MvPolynomial.eval_mul, MvPolynomial.eval_mul, eval_fallingFact,
      eval_fallingFact, MvPolynomial.eval_X, MvPolynomial.eval_X, shiftedPt_zero, shiftedPt_one]
    by_cases hμlt : μ.2 < ν.2
    · rw [fallingFact_natCast_eq_zero_of_lt hμlt, mul_zero, zero_mul]
    · have hν2μ2 : ν.2 ≤ μ.2 := Nat.le_of_not_lt hμlt
      have hν2μ1 : ν.2 ≤ μ.1 := hν2μ2.trans hμ12
      let η : ℕ × ℕ := (μ.1 - ν.2, μ.2 - ν.2)
      have heval_shift :
          MvPolynomial.eval (shiftedPt n μ)
              (MvPolynomial.aeval subν (knopSahiHarmPoly n (ν.1 - ν.2))) =
            MvPolynomial.eval (shiftedPt n η) (knopSahiHarmPoly n (ν.1 - ν.2)) := by
        rw [eval_aeval_fin2]
        have hpt : (fun i ↦ MvPolynomial.eval (shiftedPt n μ) (subν i)) = shiftedPt n η := by
          apply funext_fin2
          · simp only [subν, Matrix.cons_val_zero, MvPolynomial.eval_sub, MvPolynomial.eval_X,
              map_natCast, shiftedPt_zero, η, Nat.cast_sub hν2μ1]
            ring
          · simp only [subν, Matrix.cons_val_one, Matrix.cons_val_fin_one, MvPolynomial.eval_sub,
              MvPolynomial.eval_X, map_natCast, shiftedPt_one, η, Nat.cast_sub hν2μ2]
        rw [hpt]
      have hη_van :
          MvPolynomial.eval (shiftedPt n η) (knopSahiHarmPoly n (ν.1 - ν.2)) = 0 := by
        apply (isKnopSahiPoly_knopSahiHarmPoly n (ν.1 - ν.2)).vanish η
        · dsimp only [η]; omega
        · dsimp only [η]; omega
        · intro hηeq
          apply hμne
          have h1 := congrArg Prod.fst hηeq
          have h2 := congrArg Prod.snd hηeq
          dsimp only [η] at h1 h2
          exact Prod.ext (by omega) (by omega)
      change fallingFact ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2)) ν.2 * fallingFact (μ.2 : ℂ) ν.2 *
          MvPolynomial.eval (shiftedPt n μ)
            (MvPolynomial.aeval subν (knopSahiHarmPoly n (ν.1 - ν.2))) = 0
      rw [heval_shift, hη_van, mul_zero]
  · rw [knopSahiPoly_def, MvPolynomial.eval_mul, MvPolynomial.eval_mul, eval_fallingFact,
      eval_fallingFact, MvPolynomial.eval_X, MvPolynomial.eval_X, shiftedPt_zero, shiftedPt_one]
    have heval_harm :
        MvPolynomial.eval (shiftedPt n ν)
            (MvPolynomial.aeval subν (knopSahiHarmPoly n (ν.1 - ν.2))) =
          ((ν.1 - ν.2).factorial : ℂ) := by
      have heq :
          MvPolynomial.eval (shiftedPt n ν)
              (MvPolynomial.aeval subν (knopSahiHarmPoly n (ν.1 - ν.2))) =
            MvPolynomial.eval (shiftedPt n (ν.1 - ν.2, 0)) (knopSahiHarmPoly n (ν.1 - ν.2)) := by
        rw [eval_aeval_fin2]
        have hpt : (fun i ↦ MvPolynomial.eval (shiftedPt n ν) (subν i)) =
            shiftedPt n (ν.1 - ν.2, 0) := by
          apply funext_fin2
          · simp only [subν, Matrix.cons_val_zero, MvPolynomial.eval_sub, MvPolynomial.eval_X,
              map_natCast, shiftedPt_zero, Nat.cast_sub hν]
            ring
          · simp [subν]
        rw [hpt]
      rw [heq, (isKnopSahiPoly_knopSahiHarmPoly n (ν.1 - ν.2)).eval_self, knopSahiNorm_zero]
    change fallingFact ((ν.1 : ℂ) - ((n : ℂ) + 1 / 2)) ν.2 * fallingFact (ν.2 : ℂ) ν.2 *
        MvPolynomial.eval (shiftedPt n ν)
          (MvPolynomial.aeval subν (knopSahiHarmPoly n (ν.1 - ν.2))) = knopSahiNorm n ν
    rw [heval_harm, fallingFact_natCast_self, knopSahiNorm_def]
    ring

/-- Any polynomial satisfying `IsKnopSahiPoly n ν` equals `knopSahiPoly n ν`. -/
theorem IsKnopSahiPoly.eq_knopSahiPoly {n : ℕ} {ν : ℕ × ℕ} (hν : ν.2 ≤ ν.1)
    {P : MvPolynomial (Fin 2) ℂ} (hP : IsKnopSahiPoly n ν P) :
    P = knopSahiPoly n ν := by
  have hK := isKnopSahiPoly_knopSahiPoly n hν
  rw [← sub_eq_zero]
  refine eq_zero_of_isSymmetric_of_vanish n (ν.1 + ν.2) (P - knopSahiPoly n ν) ?_ ?_ ?_
  · exact hP.symmetric.sub hK.symmetric
  · refine (MvPolynomial.totalDegree_sub P (knopSahiPoly n ν)).trans ?_
    exact max_le hP.totalDegree_le hK.totalDegree_le
  · intro μ hμ12 hμdeg
    rw [MvPolynomial.eval_sub, sub_eq_zero]
    by_cases hμ : μ = ν
    · subst hμ
      rw [hP.eval_self, hK.eval_self]
    · rw [hP.vanish μ hμ12 hμdeg hμ, hK.vanish μ hμ12 hμdeg hμ]

/-- Uniqueness of the two-variable Knop–Sahi interpolation polynomial. -/
theorem IsKnopSahiPoly.unique {n : ℕ} {ν : ℕ × ℕ} (hν : ν.2 ≤ ν.1)
    {P₁ P₂ : MvPolynomial (Fin 2) ℂ} (h₁ : IsKnopSahiPoly n ν P₁)
    (h₂ : IsKnopSahiPoly n ν P₂) :
    P₁ = P₂ :=
  (h₁.eq_knopSahiPoly hν).trans (h₂.eq_knopSahiPoly hν).symm

/-- The prefactor `a` in Theorem 2.6 (`CapEvalThm`). -/
def capelliFormulaA (n : ℕ) (ν μ : ℕ × ℕ) : ℂ :=
  fallingFact (μ.2 : ℂ) ν.2 * fallingFact ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2)) ν.2 /
    ((ν.2.factorial : ℂ) * fallingFact ((ν.1 : ℂ) - ((n : ℂ) + 1 / 2)) ν.2 *
      fallingFact ((n : ℂ) + 1 / 2) (ν.1 - ν.2))

/-- Definition lemma for `capelliFormulaA`. -/
theorem capelliFormulaA_def (n : ℕ) (ν μ : ℕ × ℕ) :
    capelliFormulaA n ν μ =
      fallingFact (μ.2 : ℂ) ν.2 * fallingFact ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2)) ν.2 /
        ((ν.2.factorial : ℂ) * fallingFact ((ν.1 : ℂ) - ((n : ℂ) + 1 / 2)) ν.2 *
          fallingFact ((n : ℂ) + 1 / 2) (ν.1 - ν.2)) :=
  rfl

/-- The sum factor `b` in Theorem 2.6 (`CapEvalThm`). -/
def capelliFormulaB (n : ℕ) (ν μ : ℕ × ℕ) : ℂ :=
  ∑ i ∈ Finset.range (ν.1 - ν.2 + 1),
    genChoose ((n : ℂ) + 1 / 2) (ν.1 - ν.2 - i) * genChoose ((n : ℂ) + 1 / 2) i *
      fallingFact ((μ.1 : ℂ) - (ν.2 : ℂ) - (i : ℂ)) (ν.1 - ν.2 - i) *
      fallingFact ((μ.2 : ℂ) - (ν.2 : ℂ)) i

/-- Definition lemma for `capelliFormulaB`. -/
theorem capelliFormulaB_def (n : ℕ) (ν μ : ℕ × ℕ) :
    capelliFormulaB n ν μ =
      ∑ i ∈ Finset.range (ν.1 - ν.2 + 1),
        genChoose ((n : ℂ) + 1 / 2) (ν.1 - ν.2 - i) * genChoose ((n : ℂ) + 1 / 2) i *
          fallingFact ((μ.1 : ℂ) - (ν.2 : ℂ) - (i : ℂ)) (ν.1 - ν.2 - i) *
          fallingFact ((μ.2 : ℂ) - (ν.2 : ℂ)) i :=
  rfl

private theorem eval_knopSahiPoly_general (n : ℕ) (ν₂ : ℕ) :
    ∀ ν₁ : ℕ, ν₂ ≤ ν₁ → ∀ x y : ℂ,
      MvPolynomial.eval ![x, y] (knopSahiPoly n (ν₁, ν₂)) / knopSahiNorm n (ν₁, ν₂) =
        (fallingFact y ν₂ * fallingFact x ν₂ /
          ((ν₂.factorial : ℂ) * fallingFact ((ν₁ : ℂ) - ((n : ℂ) + 1 / 2)) ν₂ *
            fallingFact ((n : ℂ) + 1 / 2) (ν₁ - ν₂))) *
          ∑ i ∈ Finset.range (ν₁ - ν₂ + 1),
            genChoose ((n : ℂ) + 1 / 2) (ν₁ - ν₂ - i) * genChoose ((n : ℂ) + 1 / 2) i *
              fallingFact (x + ((n : ℂ) + 1 / 2) - (ν₂ : ℂ) - (i : ℂ)) (ν₁ - ν₂ - i) *
              fallingFact (y - (ν₂ : ℂ)) i := by
  induction ν₂ with
  | zero =>
    intro ν₁ _ x y
    rw [knopSahiPoly_zero, eval_knopSahiHarmPoly, knopSahiNorm_zero, genChoose_def]
    simp only [fallingFact_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
      Nat.sub_zero, Nat.cast_zero, sub_zero]
    have hfac : (ν₁.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν₁)
    have hff : fallingFact ((n : ℂ) + 1 / 2) ν₁ ≠ 0 := fallingFact_nat_add_half_ne_zero n ν₁
    field_simp [hfac, hff]
  | succ m ih =>
    intro ν₁ hm x y
    have h2 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [knopSahiPoly_shift n (ν := (ν₁, m + 1)) h2 hm]
    have hpair : (ν₁ - 1, m + 1 - 1) = (ν₁ - 1, m) := by simp
    rw [hpair]
    have hm' : m ≤ ν₁ - 1 := by omega
    have h1_le : 1 ≤ ν₁ := by omega
    have hdiff : (ν₁ - 1) - m = ν₁ - (m + 1) := by omega
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
      eval_aeval_fin2]
    have hpt :
        (fun i ↦ MvPolynomial.eval ![x, y]
          (![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1] i)) = ![x - 1, y - 1] := by
      funext i
      fin_cases i <;> simp
    rw [hpt]
    have hih := ih (ν₁ - 1) hm' (x - 1) (y - 1)
    have hnorm_rel :
        knopSahiNorm n (ν₁, m + 1) =
          ((m + 1 : ℕ) : ℂ) * ((ν₁ : ℂ) - ((n : ℂ) + 1 / 2)) *
            knopSahiNorm n (ν₁ - 1, m) := by
      rw [knopSahiNorm_def, knopSahiNorm_def, hdiff]
      have hff :
          fallingFact ((ν₁ : ℂ) - ((n : ℂ) + 1 / 2)) (m + 1) =
            ((ν₁ : ℂ) - ((n : ℂ) + 1 / 2)) *
              fallingFact (((ν₁ - 1 : ℕ) : ℂ) - ((n : ℂ) + 1 / 2)) m := by
        rw [fallingFact_succ_left, Nat.cast_sub h1_le, Nat.cast_one]
        ring_nf
      rw [hff, Nat.factorial_succ, Nat.cast_mul]
      ring
    have hnorm_ne : knopSahiNorm n (ν₁ - 1, m) ≠ 0 := knopSahiNorm_ne_zero n (ν₁ - 1, m)
    have heval_eq :
        MvPolynomial.eval ![x - 1, y - 1] (knopSahiPoly n (ν₁ - 1, m)) =
          knopSahiNorm n (ν₁ - 1, m) *
            ((fallingFact (y - 1) m * fallingFact (x - 1) m /
              ((m.factorial : ℂ) * fallingFact (((ν₁ - 1 : ℕ) : ℂ) - ((n : ℂ) + 1 / 2)) m *
                fallingFact ((n : ℂ) + 1 / 2) ((ν₁ - 1) - m))) *
              ∑ i ∈ Finset.range ((ν₁ - 1) - m + 1),
                genChoose ((n : ℂ) + 1 / 2) ((ν₁ - 1) - m - i) *
                  genChoose ((n : ℂ) + 1 / 2) i *
                  fallingFact ((x - 1) + ((n : ℂ) + 1 / 2) - (m : ℂ) - (i : ℂ))
                    ((ν₁ - 1) - m - i) *
                  fallingFact ((y - 1) - (m : ℂ)) i) := by
      rw [← hih, mul_div_cancel₀ _ hnorm_ne]
    rw [heval_eq, hnorm_rel]
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hν1_ne : (ν₁ : ℂ) - ((n : ℂ) + 1 / 2) ≠ 0 := by
      simpa [fallingFact_one] using fallingFact_nat_sub_half_ne_zero ν₁ n 1
    have hmfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hffν_ne : fallingFact (((ν₁ - 1 : ℕ) : ℂ) - ((n : ℂ) + 1 / 2)) m ≠ 0 :=
      fallingFact_nat_sub_half_ne_zero (ν₁ - 1) n m
    have hffn_ne : fallingFact ((n : ℂ) + 1 / 2) (ν₁ - (m + 1)) ≠ 0 :=
      fallingFact_nat_add_half_ne_zero n (ν₁ - (m + 1))
    have hsum_eq :
        ∑ i ∈ Finset.range ((ν₁ - 1) - m + 1),
          genChoose ((n : ℂ) + 1 / 2) ((ν₁ - 1) - m - i) * genChoose ((n : ℂ) + 1 / 2) i *
            fallingFact ((x - 1) + ((n : ℂ) + 1 / 2) - (m : ℂ) - (i : ℂ)) ((ν₁ - 1) - m - i) *
            fallingFact ((y - 1) - (m : ℂ)) i =
        ∑ i ∈ Finset.range (ν₁ - (m + 1) + 1),
          genChoose ((n : ℂ) + 1 / 2) (ν₁ - (m + 1) - i) * genChoose ((n : ℂ) + 1 / 2) i *
            fallingFact (x + ((n : ℂ) + 1 / 2) - ((m + 1 : ℕ) : ℂ) - (i : ℂ))
              (ν₁ - (m + 1) - i) *
            fallingFact (y - ((m + 1 : ℕ) : ℂ)) i := by
      rw [hdiff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx_shift :
          (x - 1) + ((n : ℂ) + 1 / 2) - (m : ℂ) - (i : ℂ) =
            x + ((n : ℂ) + 1 / 2) - ((m + 1 : ℕ) : ℂ) - (i : ℂ) := by
        push_cast
        ring
      have hy_shift : (y - 1) - (m : ℂ) = y - ((m + 1 : ℕ) : ℂ) := by
        push_cast
        ring
      rw [hx_shift, hy_shift]
    rw [hsum_eq, hdiff]
    have hff_y : y * fallingFact (y - 1) m = fallingFact y (m + 1) :=
      (fallingFact_succ_left y m).symm
    have hff_x : x * fallingFact (x - 1) m = fallingFact x (m + 1) :=
      (fallingFact_succ_left x m).symm
    have hff_ν :
        ((ν₁ : ℂ) - ((n : ℂ) + 1 / 2)) *
            fallingFact (((ν₁ - 1 : ℕ) : ℂ) - ((n : ℂ) + 1 / 2)) m =
          fallingFact ((ν₁ : ℂ) - ((n : ℂ) + 1 / 2)) (m + 1) := by
      rw [fallingFact_succ_left, Nat.cast_sub h1_le, Nat.cast_one]
      ring_nf
    have hfac_succ : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_succ]
    calc
      x * y * (knopSahiNorm n (ν₁ - 1, m) *
          (fallingFact (y - 1) m * fallingFact (x - 1) m /
            ((m.factorial : ℂ) * fallingFact (((ν₁ - 1 : ℕ) : ℂ) - ((n : ℂ) + 1 / 2)) m *
              fallingFact ((n : ℂ) + 1 / 2) (ν₁ - (m + 1))) *
            ∑ i ∈ Finset.range (ν₁ - (m + 1) + 1),
              genChoose ((n : ℂ) + 1 / 2) (ν₁ - (m + 1) - i) * genChoose ((n : ℂ) + 1 / 2) i *
                fallingFact (x + ((n : ℂ) + 1 / 2) - ((m + 1 : ℕ) : ℂ) - (i : ℂ))
                  (ν₁ - (m + 1) - i) *
                fallingFact (y - ((m + 1 : ℕ) : ℂ)) i)) /
          (((m + 1 : ℕ) : ℂ) * ((ν₁ : ℂ) - ((n : ℂ) + 1 / 2)) * knopSahiNorm n (ν₁ - 1, m))
        = (y * fallingFact (y - 1) m) * (x * fallingFact (x - 1) m) /
            ((((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ)) *
              (((ν₁ : ℂ) - ((n : ℂ) + 1 / 2)) *
                fallingFact (((ν₁ - 1 : ℕ) : ℂ) - ((n : ℂ) + 1 / 2)) m) *
              fallingFact ((n : ℂ) + 1 / 2) (ν₁ - (m + 1))) *
            ∑ i ∈ Finset.range (ν₁ - (m + 1) + 1),
              genChoose ((n : ℂ) + 1 / 2) (ν₁ - (m + 1) - i) * genChoose ((n : ℂ) + 1 / 2) i *
                fallingFact (x + ((n : ℂ) + 1 / 2) - ((m + 1 : ℕ) : ℂ) - (i : ℂ))
                  (ν₁ - (m + 1) - i) *
                fallingFact (y - ((m + 1 : ℕ) : ℂ)) i := by
          field_simp [hnorm_ne, hm1_ne, hν1_ne, hmfac_ne, hffν_ne, hffn_ne]
      _ = fallingFact y (m + 1) * fallingFact x (m + 1) /
            ((((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ)) *
              fallingFact ((ν₁ : ℂ) - ((n : ℂ) + 1 / 2)) (m + 1) *
              fallingFact ((n : ℂ) + 1 / 2) (ν₁ - (m + 1))) *
            ∑ i ∈ Finset.range (ν₁ - (m + 1) + 1),
              genChoose ((n : ℂ) + 1 / 2) (ν₁ - (m + 1) - i) * genChoose ((n : ℂ) + 1 / 2) i *
                fallingFact (x + ((n : ℂ) + 1 / 2) - ((m + 1 : ℕ) : ℂ) - (i : ℂ))
                  (ν₁ - (m + 1) - i) *
                fallingFact (y - ((m + 1 : ℕ) : ℂ)) i := by
          rw [hff_y, hff_x, hff_ν]

/-- Explicit evaluation formula for the normalized Knop–Sahi interpolation polynomial
(Theorem 2.6, `CapEvalThm`). -/
theorem eval_knopSahiPoly_div_norm (n : ℕ) {ν : ℕ × ℕ} (hν : ν.2 ≤ ν.1) (μ : ℕ × ℕ) :
    MvPolynomial.eval (shiftedPt n μ) (knopSahiPoly n ν) / knopSahiNorm n ν =
      capelliFormulaA n ν μ * capelliFormulaB n ν μ := by
  have hgen :=
    eval_knopSahiPoly_general n ν.2 ν.1 hν ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2)) (μ.2 : ℂ)
  rw [show (ν.1, ν.2) = ν from Prod.eta ν] at hgen
  rw [shiftedPt_def, hgen, capelliFormulaA_def, capelliFormulaB_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub :
      (μ.1 : ℂ) - ((n : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) - (ν.2 : ℂ) - (i : ℂ) =
        (μ.1 : ℂ) - (ν.2 : ℂ) - (i : ℂ) := by
    ring
  rw [hsub]

end

end Papers.arxiv_2011_08357
