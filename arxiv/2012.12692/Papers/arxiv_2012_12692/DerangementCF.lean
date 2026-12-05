module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Lynch, "Derangements and Continued
   Fractions for $e$", arXiv:2012.12692 (v1), https://arxiv.org/abs/2012.12692v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12692.Derangements
public import Papers.arxiv_2012_12692.EulerAndPowerCF
public import Papers.arxiv_2012_12692.GeneralizedCF

import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Continued Fractions for $e$ from Derangement Numbers

This module formalizes Sections 4 and 5 of Peter Lynch, *Derangements and Continued Fractions for
$e$* (`arXiv:2012.12692v1`), deriving continued fraction expansions for $e$ and $(e - 1)^{-1}$
directly from the factorial and subfactorial sequences $(n!, !n)$ under standard Lean axioms:

1. **Inverting $(n!, !n)$ (`rawDerangementGCF`)**: From the determinant identities
   $n! \cdot !(n + 1) - (n + 1)! \cdot !n = (-1)^{n+1} n!$ and
   $(n + 2)! \cdot !n - n! \cdot !(n + 2) = (-1)^n (n + 1)!$, the inverse coefficient formulas
   recover $b_0 = 1$, $a_1 = 1$, $b_1 = 0$, and $a_n = b_n = n - 1$ for $n \ge 2$, yielding
   $1 + \frac{1}{0+}\,\frac{1}{1+}\,\frac{2}{2+}\,\frac{3}{3+}\,\cdots$ with convergents
   $n! / !n \to e$.
2. **Shifted derangement continued fraction (`derangementGCF`) and convergence-rate hierarchy**:
   Adjusting the first two partial fractions gives
   $2 + \frac{2}{2+}\,\frac{3}{3+}\,\frac{4}{4+}\,\cdots$, whose $n$-th convergent equals
   $(n + 2)! / !(n + 2)$, coincides with `rawDerangementGCF` shifted by $2$, converges to $e$ in
   both `convs` and `convs'`, satisfies $|r_n - e| < e / ((n + 3) \cdot !(n + 2))$, and converges
   strictly faster than both Euler's simple continued fraction and the power-ratio continued
   fraction (for both 0-based convergents `(derangementGCF ℝ).convs n` and Figure 1's 1-based
   ratios `(n + 1)! / !(n + 1)`).
3. **The Ramanujan Machine continued fraction (`ramanujanMachineGCF`)**: Shifting the head term to
   $0 + \frac{1}{1+}\,\frac{2}{2+}\,\frac{3}{3+}\,\cdots$ yields convergents
   $!(n + 2) / ((n + 2)! - !(n + 2)) = (r_n - 1)^{-1}$ for $n \ge 0$, proving convergence to
   $1 / (e - 1)$ in both `convs` and `convs'`.

## Main declarations

- `factorial_mul_subfactorial_succ_sub`, `factorial_add_two_mul_subfactorial_sub`: determinant
  identities for $(n!, !n)$.
- `invPartNum_factorial_subfactorial`, `invPartDen_factorial_subfactorial`: inverse coefficient
  evaluations on $(n!, !n)$.
- `rawDerangementPartNum`, `rawDerangementPartDen`, `rawDerangementGCF`: raw derangement
  continued fraction, convergent formulas `rawDerangementGCF_convs` / `rawDerangementGCF_convs'`,
  and limits `tendsto_rawDerangementGCF_convs` / `tendsto_rawDerangementGCF_convs'`.
- `derangementGCF`, `derangementGCF_nums`, `derangementGCF_dens`, `derangementGCF_convs`,
  `derangementGCF_convs'`, `rawDerangementGCF_convs_add_two`, `rawDerangementGCF_convs'_add_two`,
  `tendsto_derangementGCF_convs`, `tendsto_derangementGCF_convs'`, `derangementGCF_error_bound`,
  `derangementGCF_convs'_error_bound`: shifted derangement continued fraction, equivalence with
  `rawDerangementGCF`, limit $e$, and error estimate.
- `tendsto_subfactorial_ratio_succ_error_div_eulerExpGCF_error`,
  `tendsto_subfactorial_ratio_succ_error_div_powerExpGCF_error`,
  `tendsto_derangementGCF_error_div_eulerExpGCF_error`,
  `tendsto_derangementGCF_convs'_error_div_eulerExpGCF_convs'_error`,
  `tendsto_derangementGCF_error_div_powerExpGCF_error`,
  `tendsto_derangementGCF_convs'_error_div_powerExpGCF_convs'_error`: faster convergence of the
  derangement continued fraction relative to both Euler's simple continued fraction and the
  power-ratio continued fraction.
- `ramanujanMachineGCF`, `ramanujanMachineGCF_nums`, `ramanujanMachineGCF_dens`,
  `ramanujanMachineGCF_convs_succ`, `ramanujanMachineGCF_convs'`,
  `ramanujanMachineGCF_convs_eq_inv_derangementGCF_sub_one`,
  `ramanujanMachineGCF_convs'_eq_inv_derangementGCF_sub_one`,
  `tendsto_ramanujanMachineGCF_convs`, `tendsto_ramanujanMachineGCF_convs'`: Ramanujan Machine
  continued fraction, exact relation to `derangementGCF`, and convergence to $1 / (e - 1)$.

## Source correspondence

- `ArXiV-Derangements-01.tex` (`arXiv:2012.12692v1`), *Continued fraction from derangement
  numbers* (lines 208–249) and *The Ramanujan Machine* (lines 252–300):
  - Raw derangement continued fraction from $(n!, !n)$ (lines 218–228):
    `factorial_mul_subfactorial_succ_sub`, `factorial_add_two_mul_subfactorial_sub`,
    `invPartNum_factorial_subfactorial`, `invPartDen_factorial_subfactorial`,
    `rawDerangementGCF`, `rawDerangementGCF_eq_inv`, `rawDerangementGCF_convs`,
    `rawDerangementGCF_convs'`, `tendsto_rawDerangementGCF_convs`,
    `tendsto_rawDerangementGCF_convs'`.
  -  and Figure 1  (lines 229–249): `derangementGCF`,
    `derangementGCF_convs`, `derangementGCF_convs'`, `rawDerangementGCF_convs_add_two`,
    `rawDerangementGCF_convs'_add_two`, `tendsto_derangementGCF_convs`,
    `tendsto_derangementGCF_convs'`, `derangementGCF_error_bound`,
    `tendsto_subfactorial_ratio_succ_error_div_eulerExpGCF_error`,
    `tendsto_subfactorial_ratio_succ_error_div_powerExpGCF_error`,
    `tendsto_derangementGCF_error_div_eulerExpGCF_error`,
    `tendsto_derangementGCF_error_div_powerExpGCF_error`.
  -  and equivalence with  (lines 280–299):
    `ramanujanMachineGCF`, `ramanujanMachineGCF_nums`, `ramanujanMachineGCF_dens`,
    `ramanujanMachineGCF_convs_succ`, `ramanujanMachineGCF_convs'`,
    `ramanujanMachineGCF_convs_eq_inv_derangementGCF_sub_one`,
    `ramanujanMachineGCF_convs'_eq_inv_derangementGCF_sub_one`,
    `tendsto_ramanujanMachineGCF_convs`, `tendsto_ramanujanMachineGCF_convs'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_12692

open Filter
open scoped Topology

/-! ### Determinant identities and inverse coefficients for `(n!, !n)` -/

section DeterminantAndInverse

/-- Determinant identity $n! \cdot !(n + 1) - (n + 1)! \cdot !n = (-1)^{n + 1} n!$ in
$\mathbb{Z}$. -/
theorem factorial_mul_subfactorial_succ_sub (n : ℕ) :
    (n.factorial : ℤ) * (numDerangements (n + 1) : ℤ) -
      ((n + 1).factorial : ℤ) * (numDerangements n : ℤ) =
        (-1 : ℤ) ^ (n + 1) * (n.factorial : ℤ) := by
  rw [subfactorial_rec_one (Nat.succ_pos n), show n + 1 - 1 = n by omega, Nat.factorial_succ,
    Nat.succ_eq_add_one]
  push_cast
  ring

/-- Two-step determinant identity
$(n + 2)! \cdot !n - n! \cdot !(n + 2) = (-1)^n (n + 1)!$ in $\mathbb{Z}$. -/
theorem factorial_add_two_mul_subfactorial_sub (n : ℕ) :
    ((n + 2).factorial : ℤ) * (numDerangements n : ℤ) -
      (n.factorial : ℤ) * (numDerangements (n + 2) : ℤ) =
        (-1 : ℤ) ^ n * ((n + 1).factorial : ℤ) := by
  rw [subfactorial_rec_one (by omega : 1 ≤ n + 2), show n + 2 - 1 = n + 1 by omega,
    subfactorial_rec_one (Nat.succ_pos n), show n + 1 - 1 = n by omega,
    Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  have hpow1 : (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n := by
    rw [pow_succ]
    ring
  have hpow2 : (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n := by
    rw [pow_succ, pow_succ]
    ring
  push_cast
  rw [hpow1, hpow2]
  ring

/-- Partial numerator sequence for the raw derangement continued fraction:
`a 0 = 0`, `a 1 = 1`, and `a (k + 2) = k + 1`. -/
def rawDerangementPartNum (K : Type*) [Ring K] : ℕ → K
  | 0 => 0
  | 1 => 1
  | k + 2 => ((k + 1 : ℕ) : K)

/-- Definitional formula for `rawDerangementPartNum`. -/
theorem rawDerangementPartNum_def (K : Type*) [Ring K] (n : ℕ) :
    rawDerangementPartNum K n =
      match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => ((k + 1 : ℕ) : K) := by
  rcases n with _ | _ | k <;> rfl

/-- Value of `rawDerangementPartNum` at `0`. -/
@[simp]
theorem rawDerangementPartNum_zero (K : Type*) [Ring K] :
    rawDerangementPartNum K 0 = 0 := by
  rfl

/-- Value of `rawDerangementPartNum` at `1`. -/
@[simp]
theorem rawDerangementPartNum_one (K : Type*) [Ring K] :
    rawDerangementPartNum K 1 = 1 := by
  rfl

/-- Value of `rawDerangementPartNum` at `k + 2`. -/
@[simp]
theorem rawDerangementPartNum_add_two (K : Type*) [Ring K] (k : ℕ) :
    rawDerangementPartNum K (k + 2) = (k : K) + 1 := by
  change ((k + 1 : ℕ) : K) = (k : K) + 1
  push_cast
  rfl

/-- Partial denominator sequence for the raw derangement continued fraction:
`b 0 = 1`, `b 1 = 0`, and `b (k + 2) = k + 1`. -/
def rawDerangementPartDen (K : Type*) [Ring K] : ℕ → K
  | 0 => 1
  | 1 => 0
  | k + 2 => ((k + 1 : ℕ) : K)

/-- Definitional formula for `rawDerangementPartDen`. -/
theorem rawDerangementPartDen_def (K : Type*) [Ring K] (n : ℕ) :
    rawDerangementPartDen K n =
      match n with
      | 0 => 1
      | 1 => 0
      | k + 2 => ((k + 1 : ℕ) : K) := by
  rcases n with _ | _ | k <;> rfl

/-- Value of `rawDerangementPartDen` at `0`. -/
@[simp]
theorem rawDerangementPartDen_zero (K : Type*) [Ring K] :
    rawDerangementPartDen K 0 = 1 := by
  rfl

/-- Value of `rawDerangementPartDen` at `1`. -/
@[simp]
theorem rawDerangementPartDen_one (K : Type*) [Ring K] :
    rawDerangementPartDen K 1 = 0 := by
  rfl

/-- Value of `rawDerangementPartDen` at `k + 2`. -/
@[simp]
theorem rawDerangementPartDen_add_two (K : Type*) [Ring K] (k : ℕ) :
    rawDerangementPartDen K (k + 2) = (k : K) + 1 := by
  change ((k + 1 : ℕ) : K) = (k : K) + 1
  push_cast
  rfl

/-- Inverse partial numerator at index `0` for `(n!, !n)` vanishes. -/
theorem invPartNum_factorial_subfactorial_zero (K : Type*) [Field K] :
    invPartNum (fun n ↦ (n.factorial : K)) (fun n ↦ (numDerangements n : K)) 0 = 0 := by
  simp

/-- Inverse partial numerator at index `1` for `(n!, !n)` equals `1`. -/
theorem invPartNum_factorial_subfactorial_one (K : Type*) [Field K] :
    invPartNum (fun n ↦ (n.factorial : K)) (fun n ↦ (numDerangements n : K)) 1 = 1 := by
  simp

/-- Inverse partial numerator at index `k + 2` for `(n!, !n)` equals `k + 1`. -/
theorem invPartNum_factorial_subfactorial_add_two (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    invPartNum (fun n ↦ (n.factorial : K)) (fun n ↦ (numDerangements n : K)) (k + 2) =
      ((k + 1 : ℕ) : K) := by
  rw [invPartNum_add_two]
  have hnum_z :=
    congrArg (Int.cast (R := K)) (factorial_mul_subfactorial_succ_sub (k + 1))
  have hden_z :=
    congrArg (Int.cast (R := K)) (factorial_mul_subfactorial_succ_sub k)
  push_cast at hnum_z hden_z
  have hpow : (-1 : K) ^ (k + 2) = -(-1 : K) ^ (k + 1) := by
    rw [pow_succ]
    ring
  have hden_eq :
      ((k + 1).factorial : K) * (numDerangements k : K) -
          (k.factorial : K) * (numDerangements (k + 1) : K) =
        (-1 : K) ^ (k + 2) * (k.factorial : K) := by
    calc
      ((k + 1).factorial : K) * (numDerangements k : K) -
          (k.factorial : K) * (numDerangements (k + 1) : K)
          = -((k.factorial : K) * (numDerangements (k + 1) : K) -
              ((k + 1).factorial : K) * (numDerangements k : K)) := by ring
      _ = -((-1 : K) ^ (k + 1) * (k.factorial : K)) := by rw [hden_z]
      _ = (-1 : K) ^ (k + 2) * (k.factorial : K) := by rw [hpow]; ring
  have hden_ne : (-1 : K) ^ (k + 2) * (k.factorial : K) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hnum_z, hden_eq, div_eq_iff hden_ne, Nat.factorial_succ k]
  push_cast
  ring

/-- Complete identification of `invPartNum` on `(n!, !n)` with `rawDerangementPartNum`. -/
theorem invPartNum_factorial_subfactorial (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    invPartNum (fun m ↦ (m.factorial : K)) (fun m ↦ (numDerangements m : K)) n =
      rawDerangementPartNum K n := by
  rcases n with _ | _ | k
  · exact invPartNum_factorial_subfactorial_zero K
  · exact invPartNum_factorial_subfactorial_one K
  · rw [invPartNum_factorial_subfactorial_add_two K k, rawDerangementPartNum_add_two]
    push_cast
    rfl

/-- Inverse partial denominator at index `0` for `(n!, !n)` equals `1`. -/
theorem invPartDen_factorial_subfactorial_zero (K : Type*) [Field K] :
    invPartDen (fun n ↦ (n.factorial : K)) (fun n ↦ (numDerangements n : K)) 0 = 1 := by
  simp

/-- Inverse partial denominator at index `1` for `(n!, !n)` equals `0`. -/
theorem invPartDen_factorial_subfactorial_one (K : Type*) [Field K] :
    invPartDen (fun n ↦ (n.factorial : K)) (fun n ↦ (numDerangements n : K)) 1 = 0 := by
  simp

/-- Inverse partial denominator at index `k + 2` for `(n!, !n)` equals `k + 1`. -/
theorem invPartDen_factorial_subfactorial_add_two (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    invPartDen (fun n ↦ (n.factorial : K)) (fun n ↦ (numDerangements n : K)) (k + 2) =
      ((k + 1 : ℕ) : K) := by
  rw [invPartDen_add_two]
  have hnum_z :=
    congrArg (Int.cast (R := K)) (factorial_add_two_mul_subfactorial_sub k)
  have hden_z :=
    congrArg (Int.cast (R := K)) (factorial_mul_subfactorial_succ_sub k)
  push_cast at hnum_z hden_z
  have hpow : (-1 : K) ^ (k + 1) = -(-1 : K) ^ k := by
    rw [pow_succ]
    ring
  have hden_eq :
      ((k + 1).factorial : K) * (numDerangements k : K) -
          (k.factorial : K) * (numDerangements (k + 1) : K) =
        (-1 : K) ^ k * (k.factorial : K) := by
    calc
      ((k + 1).factorial : K) * (numDerangements k : K) -
          (k.factorial : K) * (numDerangements (k + 1) : K)
          = -((k.factorial : K) * (numDerangements (k + 1) : K) -
              ((k + 1).factorial : K) * (numDerangements k : K)) := by ring
      _ = -((-1 : K) ^ (k + 1) * (k.factorial : K)) := by rw [hden_z]
      _ = (-1 : K) ^ k * (k.factorial : K) := by rw [hpow]; ring
  have hden_ne : (-1 : K) ^ k * (k.factorial : K) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hnum_z, hden_eq, div_eq_iff hden_ne, Nat.factorial_succ k]
  push_cast
  ring

/-- Complete identification of `invPartDen` on `(n!, !n)` with `rawDerangementPartDen`. -/
theorem invPartDen_factorial_subfactorial (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    invPartDen (fun m ↦ (m.factorial : K)) (fun m ↦ (numDerangements m : K)) n =
      rawDerangementPartDen K n := by
  rcases n with _ | _ | k
  · exact invPartDen_factorial_subfactorial_zero K
  · exact invPartDen_factorial_subfactorial_one K
  · rw [invPartDen_factorial_subfactorial_add_two K k, rawDerangementPartDen_add_two]
    push_cast
    rfl

end DeterminantAndInverse

/-! ### Raw derangement continued fraction `rawDerangementGCF` -/

section RawDerangementGCF

/-- The raw derangement continued fraction
$1 + \frac{1}{0+}\,\frac{1}{1+}\,\frac{2}{2+}\,\frac{3}{3+}\,\cdots$
obtained directly by inverting $(n!, !n)$. -/
def rawDerangementGCF (K : Type*) [Ring K] : GenContFract K :=
  ofPaperCoeff 1 (rawDerangementPartNum K) (rawDerangementPartDen K)

/-- Definitional formula for `rawDerangementGCF`. -/
theorem rawDerangementGCF_def (K : Type*) [Ring K] :
    rawDerangementGCF K =
      ofPaperCoeff 1 (rawDerangementPartNum K) (rawDerangementPartDen K) := by
  rfl

/-- The head term of `rawDerangementGCF K` is `1`. -/
@[simp]
theorem rawDerangementGCF_h (K : Type*) [Ring K] : (rawDerangementGCF K).h = 1 := by
  rw [rawDerangementGCF_def, ofPaperCoeff_h]

/-- The `k`-th partial pair of `rawDerangementGCF K`. -/
@[simp]
theorem rawDerangementGCF_s_get? (K : Type*) [Ring K] (k : ℕ) :
    (rawDerangementGCF K).s.get? k =
      some ⟨rawDerangementPartNum K (k + 1), rawDerangementPartDen K (k + 1)⟩ := by
  rw [rawDerangementGCF_def, ofPaperCoeff_s_get?]

/-- `rawDerangementGCF K` never terminates. -/
@[simp]
theorem not_terminatedAt_rawDerangementGCF (K : Type*) [Ring K] (k : ℕ) :
    ¬(rawDerangementGCF K).TerminatedAt k :=
  not_terminatedAt_ofPaperCoeff 1 (rawDerangementPartNum K) (rawDerangementPartDen K) k

/-- Over any characteristic-zero field `K`, `rawDerangementGCF K` coincides with the inverse
continued fraction generated by `(n!, !n)`. -/
theorem rawDerangementGCF_eq_inv (K : Type*) [Field K] [CharZero K] :
    rawDerangementGCF K =
      ofPaperCoeff (Nat.factorial 0 : K)
        (invPartNum (fun n ↦ (n.factorial : K)) (fun n ↦ (numDerangements n : K)))
        (invPartDen (fun n ↦ (n.factorial : K)) (fun n ↦ (numDerangements n : K))) := by
  rw [rawDerangementGCF_def, Nat.factorial_zero, Nat.cast_one]
  congr 1
  · ext n
    exact (invPartNum_factorial_subfactorial K n).symm
  · ext n
    exact (invPartDen_factorial_subfactorial K n).symm

/-- The `n`-th convergent numerator of `rawDerangementGCF K` equals `n!`. -/
theorem rawDerangementGCF_nums (K : Type*) [DivisionRing K] (n : ℕ) :
    (rawDerangementGCF K).nums n = (n.factorial : K) := by
  rw [rawDerangementGCF_def]
  apply ofPaperCoeff_nums_eq_of_rec
  · simp
  · simp
  · intro k
    have hfac : (k + 2).factorial = (k + 1) * (k + 1).factorial + (k + 1) * k.factorial := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      ring
    simp only [rawDerangementPartDen_add_two, rawDerangementPartNum_add_two]
    rw [hfac]
    push_cast
    rfl

/-- The `n`-th convergent denominator of `rawDerangementGCF K` equals `!n`. -/
theorem rawDerangementGCF_dens (K : Type*) [DivisionRing K] (n : ℕ) :
    (rawDerangementGCF K).dens n = (numDerangements n : K) := by
  rw [rawDerangementGCF_def]
  apply ofPaperCoeff_dens_eq_of_rec
  · simp
  · simp
  · intro k
    simp only [rawDerangementPartDen_add_two, rawDerangementPartNum_add_two,
      numDerangements_add_two]
    push_cast
    rw [mul_add, add_comm]

/-- The `n`-th recursive convergent of `rawDerangementGCF K` equals `n! / !n`. -/
theorem rawDerangementGCF_convs (K : Type*) [DivisionRing K] (n : ℕ) :
    (rawDerangementGCF K).convs n = (n.factorial : K) / (numDerangements n : K) := by
  rw [GenContFract.conv_eq_num_div_den, rawDerangementGCF_nums, rawDerangementGCF_dens]

/-- For `n ≥ 2` over any strictly ordered field `K`, the direct convergent
`(rawDerangementGCF K).convs' n` equals `(rawDerangementGCF K).convs n`. -/
theorem rawDerangementGCF_convs' (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : 2 ≤ n) :
    (rawDerangementGCF K).convs' n = (rawDerangementGCF K).convs n := by
  rw [rawDerangementGCF_def]
  refine (ofPaperCoeff_convs'_eq_convs_of_pos_of_nonneg ?_ ?_ ?_).2
  · intro k _
    rcases k with _ | m
    · simp
    · simp only [rawDerangementPartNum_add_two]
      positivity
  · intro k _
    rcases k with _ | m
    · simp
    · simp only [rawDerangementPartDen_add_two]
      positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    right
    simp only [rawDerangementPartDen_add_two]
    positivity

/-- For `n ≥ 2` over any strictly ordered field `K`, `(rawDerangementGCF K).convs' n = n! / !n`. -/
theorem rawDerangementGCF_convs'_eq_div (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (hn : 2 ≤ n) :
    (rawDerangementGCF K).convs' n = (n.factorial : K) / (numDerangements n : K) := by
  rw [rawDerangementGCF_convs' K hn, rawDerangementGCF_convs]

/-- The recursive convergents of `rawDerangementGCF ℝ` converge to `Real.exp 1`. -/
theorem tendsto_rawDerangementGCF_convs :
    Tendsto (rawDerangementGCF ℝ).convs atTop (𝓝 (Real.exp 1)) := by
  refine tendsto_factorial_div_subfactorial.congr fun n ↦ ?_
  exact (rawDerangementGCF_convs ℝ n).symm

/-- The direct convergents of `rawDerangementGCF ℝ` converge to `Real.exp 1`. -/
theorem tendsto_rawDerangementGCF_convs' :
    Tendsto (rawDerangementGCF ℝ).convs' atTop (𝓝 (Real.exp 1)) := by
  refine tendsto_rawDerangementGCF_convs.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (rawDerangementGCF_convs' ℝ hn).symm

end RawDerangementGCF

/-! ### Shifted derangement continued fraction -/

section DerangementGCF

/-- The shifted derangement continued fraction:
$2 + \frac{2}{2+}\,\frac{3}{3+}\,\frac{4}{4+}\,\frac{5}{5+}\,\cdots$. -/
def derangementGCF (K : Type*) [Ring K] : GenContFract K :=
  ofPaperCoeff 2 (fun n ↦ ((n + 1 : ℕ) : K)) (fun n ↦ ((n + 1 : ℕ) : K))

/-- Definitional formula for `derangementGCF`. -/
theorem derangementGCF_def (K : Type*) [Ring K] :
    derangementGCF K =
      ofPaperCoeff 2 (fun n ↦ ((n + 1 : ℕ) : K)) (fun n ↦ ((n + 1 : ℕ) : K)) := by
  rfl

/-- The head term of `derangementGCF K` is `2`. -/
@[simp]
theorem derangementGCF_h (K : Type*) [Ring K] : (derangementGCF K).h = 2 := by
  rw [derangementGCF_def, ofPaperCoeff_h]

/-- The `k`-th partial pair of `derangementGCF K` is `some ⟨k + 2, k + 2⟩`. -/
@[simp]
theorem derangementGCF_s_get? (K : Type*) [Ring K] (k : ℕ) :
    (derangementGCF K).s.get? k = some ⟨(k : K) + 2, (k : K) + 2⟩ := by
  rw [derangementGCF_def, ofPaperCoeff_s_get?]
  simp only [show k + 1 + 1 = k + 2 from rfl, Nat.cast_add, Nat.cast_ofNat]

/-- `derangementGCF K` never terminates. -/
@[simp]
theorem not_terminatedAt_derangementGCF (K : Type*) [Ring K] (k : ℕ) :
    ¬(derangementGCF K).TerminatedAt k :=
  not_terminatedAt_ofPaperCoeff 2 (fun n ↦ ((n + 1 : ℕ) : K)) (fun n ↦ ((n + 1 : ℕ) : K)) k

/-- The `n`-th convergent numerator of `derangementGCF K` equals `(n + 2)!`. -/
theorem derangementGCF_nums (K : Type*) [DivisionRing K] (n : ℕ) :
    (derangementGCF K).nums n = ((n + 2).factorial : K) := by
  rw [derangementGCF_def]
  apply ofPaperCoeff_nums_eq_of_rec
  · norm_num [Nat.factorial]
  · norm_num [Nat.factorial]
  · intro k
    have hfac : (k + 4).factorial = (k + 3) * (k + 3).factorial + (k + 3) * (k + 2).factorial := by
      rw [Nat.factorial_succ (k + 3), Nat.factorial_succ (k + 2)]
      ring
    rw [show k + 2 + 2 = k + 4 from rfl, show k + 2 + 1 = k + 3 from rfl,
      show k + 1 + 2 = k + 3 from rfl, hfac]
    push_cast
    rfl

/-- The `n`-th convergent denominator of `derangementGCF K` equals `!(n + 2)`. -/
theorem derangementGCF_dens (K : Type*) [DivisionRing K] (n : ℕ) :
    (derangementGCF K).dens n = (numDerangements (n + 2) : K) := by
  rw [derangementGCF_def]
  apply ofPaperCoeff_dens_eq_of_rec
  · norm_num [numDerangements]
  · norm_num [numDerangements]
  · intro k
    have hder : numDerangements (k + 4) =
        (k + 3) * numDerangements (k + 3) + (k + 3) * numDerangements (k + 2) := by
      rw [show k + 4 = (k + 2) + 2 from rfl, numDerangements_add_two]
      ring
    rw [show k + 2 + 2 = k + 4 from rfl, show k + 2 + 1 = k + 3 from rfl,
      show k + 1 + 2 = k + 3 from rfl, hder]
    push_cast
    rfl

/-- The `n`-th recursive convergent of `derangementGCF K` equals `(n + 2)! / !(n + 2)`. -/
theorem derangementGCF_convs (K : Type*) [DivisionRing K] (n : ℕ) :
    (derangementGCF K).convs n = ((n + 2).factorial : K) / (numDerangements (n + 2) : K) := by
  rw [GenContFract.conv_eq_num_div_den, derangementGCF_nums, derangementGCF_dens]

/-- Over any strictly ordered field `K`, `(derangementGCF K).convs' n = (derangementGCF K).convs n`
for every `n : ℕ`. -/
theorem derangementGCF_convs' (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) :
    (derangementGCF K).convs' n = (derangementGCF K).convs n := by
  rw [derangementGCF_def]
  refine (ofPaperCoeff_convs'_eq_convs_of_pos_of_nonneg ?_ ?_ ?_).2
  · intro k _
    positivity
  · intro k _
    positivity
  · cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr (by positivity)

/-- Over any strictly ordered field `K`,
`(derangementGCF K).convs' n = (n + 2)! / !(n + 2)` for every `n : ℕ`. -/
theorem derangementGCF_convs'_eq_div (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) :
    (derangementGCF K).convs' n = ((n + 2).factorial : K) / (numDerangements (n + 2) : K) := by
  rw [derangementGCF_convs', derangementGCF_convs]

/-- Exact index-shift equivalence between `rawDerangementGCF` and `derangementGCF` on recursive
convergents: `(rawDerangementGCF K).convs (n + 2) = (derangementGCF K).convs n`. -/
theorem rawDerangementGCF_convs_add_two (K : Type*) [DivisionRing K] (n : ℕ) :
    (rawDerangementGCF K).convs (n + 2) = (derangementGCF K).convs n := by
  rw [rawDerangementGCF_convs, derangementGCF_convs]

/-- Exact index-shift equivalence between `rawDerangementGCF` and `derangementGCF` on direct
convergents: `(rawDerangementGCF K).convs' (n + 2) = (derangementGCF K).convs' n`. -/
theorem rawDerangementGCF_convs'_add_two (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) :
    (rawDerangementGCF K).convs' (n + 2) = (derangementGCF K).convs' n := by
  rw [rawDerangementGCF_convs' K (by omega), derangementGCF_convs', rawDerangementGCF_convs_add_two]

/-- The recursive convergents of `derangementGCF ℝ` converge to `Real.exp 1`. -/
theorem tendsto_derangementGCF_convs :
    Tendsto (derangementGCF ℝ).convs atTop (𝓝 (Real.exp 1)) := by
  have hshift : Tendsto (fun n : ℕ ↦ (rawDerangementGCF ℝ).convs (n + 2)) atTop
      (𝓝 (Real.exp 1)) :=
    tendsto_rawDerangementGCF_convs.comp (tendsto_add_atTop_nat 2)
  exact hshift.congr fun n ↦ rawDerangementGCF_convs_add_two ℝ n

/-- The direct convergents of `derangementGCF ℝ` converge to `Real.exp 1`. -/
theorem tendsto_derangementGCF_convs' :
    Tendsto (derangementGCF ℝ).convs' atTop (𝓝 (Real.exp 1)) := by
  refine tendsto_derangementGCF_convs.congr fun n ↦ ?_
  exact (derangementGCF_convs' ℝ n).symm

/-- Quantitative convergence rate bound for `derangementGCF`:
$|(n + 2)! / !(n + 2) - e| < e / ((n + 3) \cdot !(n + 2))$ for all `n : ℕ`. -/
theorem derangementGCF_error_bound (n : ℕ) :
    |(derangementGCF ℝ).convs n - Real.exp 1| <
      Real.exp 1 / (((n + 3 : ℕ) : ℝ) * (numDerangements (n + 2) : ℝ)) := by
  rw [derangementGCF_convs]
  have hrem := Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ (n + 2)
  have hq_pos : (0 : ℝ) < (numDerangements (n + 2) : ℝ) := by
    exact_mod_cast Nat.numDerangements_pos_of_two_le (by omega : 2 ≤ n + 2)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hscale :
      ((n + 2).factorial : ℝ) / (numDerangements (n + 2) : ℝ) - Real.exp 1 =
        (Real.exp 1 / (numDerangements (n + 2) : ℝ)) *
          (((n + 2).factorial : ℝ) / Real.exp 1 - (numDerangements (n + 2) : ℝ)) := by
    field_simp
  rw [hscale, abs_mul, abs_of_pos (div_pos he_pos hq_pos)]
  calc
    Real.exp 1 / (numDerangements (n + 2) : ℝ) *
        |((n + 2).factorial : ℝ) / Real.exp 1 - (numDerangements (n + 2) : ℝ)|
        < Real.exp 1 / (numDerangements (n + 2) : ℝ) * (1 / (((n + 2 + 1 : ℕ) : ℝ))) :=
      mul_lt_mul_of_pos_left hrem (div_pos he_pos hq_pos)
    _ = Real.exp 1 / (((n + 3 : ℕ) : ℝ) * (numDerangements (n + 2) : ℝ)) := by
      have hn3 : ((n + 2 + 1 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) := rfl
      rw [hn3]
      ring

/-- Quantitative convergence rate bound for direct convergents of `derangementGCF`. -/
theorem derangementGCF_convs'_error_bound (n : ℕ) :
    |(derangementGCF ℝ).convs' n - Real.exp 1| <
      Real.exp 1 / (((n + 3 : ℕ) : ℝ) * (numDerangements (n + 2) : ℝ)) := by
  rw [derangementGCF_convs']
  exact derangementGCF_error_bound n

private theorem mul_factorial_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial := by
  have hc : 1 ≤ (a + b).choose a := Nat.choose_pos (by omega)
  have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hmul
  calc
    a.factorial * b.factorial = 1 * (a.factorial * b.factorial) := (one_mul _).symm
    _ ≤ (a + b).choose a * (a.factorial * b.factorial) := Nat.mul_le_mul_right _ hc
    _ = (a + b).factorial := by simpa [mul_assoc] using hmul

private theorem prod_three_factorial_le {n : ℕ} (hn : 18 ≤ n) :
    (n / 3 + 2).factorial * (n / 3 + 2).factorial * (n / 6).factorial ≤ (n + 1).factorial := by
  have h1 := mul_factorial_le (n / 3 + 2) (n / 3 + 2)
  have h2 := mul_factorial_le (n / 3 + 2 + (n / 3 + 2)) (n / 6)
  have h3 : (n / 3 + 2 + (n / 3 + 2) + n / 6).factorial ≤ (n + 1).factorial :=
    Nat.factorial_le (by omega)
  exact (Nat.mul_le_mul_right _ h1).trans (h2.trans h3)

private theorem factorial_le_four_mul_subfactorial {m : ℕ} (hm : 2 ≤ m) :
    (m.factorial : ℝ) ≤ 4 * (numDerangements m : ℝ) := by
  have hrem := (abs_lt.mp (Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ m)).2
  have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / 3 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    exact_mod_cast (by omega : 3 ≤ m + 1)
  have hd1 : (1 : ℝ) ≤ (numDerangements m : ℝ) := by
    exact_mod_cast Nat.numDerangements_pos_of_two_le hm
  have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hdiv_le : (m.factorial : ℝ) / Real.exp 1 ≤ (numDerangements m : ℝ) + 1 / 3 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv_le he_pos.le
  rw [mul_div_cancel₀ _ he_pos.ne'] at hmul
  nlinarith

private theorem tendsto_pow_div_div_six_factorial (C : ℝ) (hC : 1 ≤ C) :
    Tendsto (fun n : ℕ ↦ C ^ n / ((n / 6).factorial : ℝ)) atTop (𝓝 0) := by
  have hdiv6 : Tendsto (fun n : ℕ ↦ n / 6) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨6 * b, fun n hn ↦ by omega⟩
  have hbase : Tendsto (fun m : ℕ ↦ C ^ 5 * ((C ^ 6) ^ m / (m.factorial : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (C ^ 6)).const_mul (C ^ 5)
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) (hbase.comp hdiv6)
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc, ← pow_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← pow_add]
  exact pow_le_pow_right₀ hC (by omega)

/-- The 1-based derangement approximants `(n + 1)! / !(n + 1)` converge strictly faster than
Euler's simple continued fraction: the truncation-error ratio
`|((n + 1)! / !(n + 1)) - e| / |eulerExpGCF.convs n - e|` tends to `0`. -/
theorem tendsto_subfactorial_ratio_succ_error_div_eulerExpGCF_error :
    Tendsto
      (fun n : ℕ ↦
        |((n + 1).factorial : ℝ) / (numDerangements (n + 1) : ℝ) - Real.exp 1| /
          |eulerExpGCF.convs n - Real.exp 1|)
      atTop (𝓝 0) := by
  have hdom : Tendsto
      (fun n : ℕ ↦ 4 * Real.exp 1 * 4096 * ((64 : ℝ) ^ n / ((n / 6).factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_div_div_six_factorial 64 (by norm_num)).const_mul (4 * Real.exp 1 * 4096)
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun n _ ↦ by positivity⟩)
    (eventually_atTop.mpr ⟨18, fun n hn ↦ ?_⟩) hdom
  have hshift : ((n + 1).factorial : ℝ) / (numDerangements (n + 1) : ℝ) =
      (derangementGCF ℝ).convs (n - 1) := by
    rw [derangementGCF_convs, show n - 1 + 2 = n + 1 by omega]
  rw [hshift]
  have herr := derangementGCF_error_bound (n - 1)
  rw [show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega] at herr
  have heul_gt := abs_eulerExpGCF_convs_sub_exp_one_gt n
  have ha1 : (1 : ℝ) ≤ (eulerCFSeq (n + 1) : ℝ) := by
    exact_mod_cast eulerCFSeq_pos (n + 1)
  have hden_pos :
      0 < (Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ) := by
    have h1 : 0 < Real.contDen eulerCFSeq n := Real.contDen_pos eulerCFSeq_pos n
    have h2 : 0 < Real.contDen eulerCFSeq (n + 2) := Real.contDen_pos eulerCFSeq_pos (n + 2)
    positivity
  have heul_lb :
      1 / ((Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ)) ≤
        |eulerExpGCF.convs n - Real.exp 1| := by
    calc
      1 / ((Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ))
          ≤ (eulerCFSeq (n + 1) : ℝ) /
              ((Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ)) :=
        div_le_div_of_nonneg_right ha1 hden_pos.le
      _ ≤ |eulerExpGCF.convs n - Real.exp 1| := heul_gt.le
  have hqn : Real.contDen eulerCFSeq n ≤ 8 ^ (n / 3 + 2) * (n / 3 + 2).factorial := by
    have hle1 := contDen_eulerCFSeq_le n
    have hpow : 8 ^ (n / 3 + 1) ≤ 8 ^ (n / 3 + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hfac : (n / 3 + 1).factorial ≤ (n / 3 + 2).factorial :=
      Nat.factorial_le (by omega)
    exact hle1.trans (Nat.mul_le_mul hpow hfac)
  have hqn2 : Real.contDen eulerCFSeq (n + 2) ≤ 8 ^ (n / 3 + 2) * (n / 3 + 2).factorial := by
    have hle2 := contDen_eulerCFSeq_le (n + 2)
    have hdiv : (n + 2) / 3 + 1 ≤ n / 3 + 2 := by omega
    have hpow : 8 ^ ((n + 2) / 3 + 1) ≤ 8 ^ (n / 3 + 2) :=
      Nat.pow_le_pow_right (by norm_num) hdiv
    have hfac : ((n + 2) / 3 + 1).factorial ≤ (n / 3 + 2).factorial :=
      Nat.factorial_le hdiv
    exact hle2.trans (Nat.mul_le_mul hpow hfac)
  have hq_prod_nat :
      Real.contDen eulerCFSeq n * Real.contDen eulerCFSeq (n + 2) ≤
        8 ^ (2 * (n / 3 + 2)) * ((n / 3 + 2).factorial * (n / 3 + 2).factorial) := by
    calc
      Real.contDen eulerCFSeq n * Real.contDen eulerCFSeq (n + 2)
          ≤ (8 ^ (n / 3 + 2) * (n / 3 + 2).factorial) *
              (8 ^ (n / 3 + 2) * (n / 3 + 2).factorial) := Nat.mul_le_mul hqn hqn2
      _ = (8 ^ (n / 3 + 2) * 8 ^ (n / 3 + 2)) *
            ((n / 3 + 2).factorial * (n / 3 + 2).factorial) := by ring
      _ = 8 ^ (2 * (n / 3 + 2)) * ((n / 3 + 2).factorial * (n / 3 + 2).factorial) := by
        rw [← pow_add, two_mul]
  have h8_bound : (8 : ℝ) ^ (2 * (n / 3 + 2)) ≤ 4096 * (64 : ℝ) ^ n := by
    have hexp : 2 * (n / 3 + 2) ≤ 2 * n + 4 := by omega
    calc
      (8 : ℝ) ^ (2 * (n / 3 + 2)) ≤ (8 : ℝ) ^ (2 * n + 4) :=
        pow_le_pow_right₀ (by norm_num) hexp
      _ = 4096 * (64 : ℝ) ^ n := by
        rw [pow_add, pow_mul]
        norm_num
        ring
  have hfac_prod :
      (((n / 3 + 2).factorial : ℝ) * ((n / 3 + 2).factorial : ℝ)) ≤
        ((n + 1).factorial : ℝ) / ((n / 6).factorial : ℝ) := by
    have h6_pos : (0 : ℝ) < ((n / 6).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [le_div_iff₀ h6_pos]
    exact_mod_cast prod_three_factorial_le hn
  have hq_prod_real :
      (Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ) ≤
        4096 * (64 : ℝ) ^ n * (((n + 1).factorial : ℝ) / ((n / 6).factorial : ℝ)) := by
    have hcast :
        (Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ) ≤
          (8 : ℝ) ^ (2 * (n / 3 + 2)) *
            (((n / 3 + 2).factorial : ℝ) * ((n / 3 + 2).factorial : ℝ)) := by
      exact_mod_cast hq_prod_nat
    exact hcast.trans (mul_le_mul h8_bound hfac_prod (by positivity) (by positivity))
  have hfac_le_sub : ((n + 1).factorial : ℝ) ≤ 4 * (numDerangements (n + 1) : ℝ) :=
    factorial_le_four_mul_subfactorial (by omega)
  have herr_le :
      |(derangementGCF ℝ).convs (n - 1) - Real.exp 1| ≤
        4 * Real.exp 1 / ((n + 1).factorial : ℝ) := by
    have h1 : (((n + 1).factorial : ℝ) / 4) ≤
        ((n + 2 : ℕ) : ℝ) * (numDerangements (n + 1) : ℝ) := by
      have hn2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n + 2)
      have hd_nn : (0 : ℝ) ≤ (numDerangements (n + 1) : ℝ) := by positivity
      nlinarith
    calc
      |(derangementGCF ℝ).convs (n - 1) - Real.exp 1|
          ≤ Real.exp 1 / (((n + 2 : ℕ) : ℝ) * (numDerangements (n + 1) : ℝ)) := herr.le
      _ ≤ Real.exp 1 / (((n + 1).factorial : ℝ) / 4) :=
        div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity) h1
      _ = 4 * Real.exp 1 / ((n + 1).factorial : ℝ) := by ring
  have hfac_ne : ((n + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden_ne : (Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ) ≠ 0 :=
    hden_pos.ne'
  calc
    |(derangementGCF ℝ).convs (n - 1) - Real.exp 1| / |eulerExpGCF.convs n - Real.exp 1|
        ≤ (4 * Real.exp 1 / ((n + 1).factorial : ℝ)) /
            (1 / ((Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ))) :=
      div_le_div₀ (by positivity) herr_le (by positivity) heul_lb
    _ = (4 * Real.exp 1 / ((n + 1).factorial : ℝ)) *
          ((Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ)) := by
      field_simp
    _ ≤ (4 * Real.exp 1 / ((n + 1).factorial : ℝ)) *
          (4096 * (64 : ℝ) ^ n * (((n + 1).factorial : ℝ) / ((n / 6).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left hq_prod_real (by positivity)
    _ = 4 * Real.exp 1 * 4096 * ((64 : ℝ) ^ n / ((n / 6).factorial : ℝ)) := by
      field_simp

/-- The 1-based derangement approximants `(n + 1)! / !(n + 1)` converge strictly faster than the
power-ratio continued fraction: the truncation-error ratio
`|((n + 1)! / !(n + 1)) - e| / |(powerExpGCF ℝ).convs n - e|` tends to `0`. -/
theorem tendsto_subfactorial_ratio_succ_error_div_powerExpGCF_error :
    Tendsto
      (fun n : ℕ ↦
        |((n + 1).factorial : ℝ) / (numDerangements (n + 1) : ℝ) - Real.exp 1| /
          |(powerExpGCF ℝ).convs n - Real.exp 1|)
      atTop (𝓝 0) := by
  have hprod := tendsto_subfactorial_ratio_succ_error_div_eulerExpGCF_error.mul
    tendsto_eulerExpGCF_error_div_powerExpGCF_error
  rw [mul_zero] at hprod
  refine hprod.congr fun n ↦ ?_
  have heul_ne : |eulerExpGCF.convs n - Real.exp 1| ≠ 0 :=
    (abs_eulerExpGCF_convs_sub_exp_one_pos n).ne'
  field_simp

/-- The shifted derangement continued fraction `derangementGCF` converges strictly faster than
Euler's simple continued fraction: the truncation-error ratio
`|(derangementGCF ℝ).convs n - e| / |eulerExpGCF.convs n - e|` tends to `0`. -/
theorem tendsto_derangementGCF_error_div_eulerExpGCF_error :
    Tendsto
      (fun n : ℕ ↦ |(derangementGCF ℝ).convs n - Real.exp 1| / |eulerExpGCF.convs n - Real.exp 1|)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
    tendsto_subfactorial_ratio_succ_error_div_eulerExpGCF_error
  have heul_pos : 0 < |eulerExpGCF.convs n - Real.exp 1| :=
    abs_eulerExpGCF_convs_sub_exp_one_pos n
  refine div_le_div_of_nonneg_right ?_ heul_pos.le
  rw [derangementGCF_convs]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.zero_add, Nat.factorial_two, Nat.factorial_one, numDerangements, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero, div_zero, zero_sub, abs_neg]
    have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [abs_of_neg (by linarith), abs_of_pos (Real.exp_pos 1)]
    linarith
  · have hrem_n2 := Nat.factorial_div_exp_sub_numDerangements_eq_pow_mul_integral (n + 2)
    have hrem_n1 := Nat.factorial_div_exp_sub_numDerangements_eq_pow_mul_integral (n + 1)
    have hint_anti :=
      Nat.strictAnti_integral_exp_mul_pow_zero_one (by omega : n + 1 < n + 2)
    have hint_pos : 0 ≤ ∫ t in (0 : ℝ)..1, Real.exp t * t ^ (n + 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        mul_nonneg (Real.exp_pos t).le (pow_nonneg ht.1 _)
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have habs_n2 :
        |((n + 2).factorial : ℝ) / Real.exp 1 - (numDerangements (n + 2) : ℝ)| =
          (1 / Real.exp 1) * ∫ t in (0 : ℝ)..1, Real.exp t * t ^ (n + 2) := by
      rw [hrem_n2, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos he_pos, abs_of_nonneg hint_pos]
    have hint_pos1 : 0 ≤ ∫ t in (0 : ℝ)..1, Real.exp t * t ^ (n + 1) :=
      hint_pos.trans hint_anti.le
    have habs_n1 :
        |((n + 1).factorial : ℝ) / Real.exp 1 - (numDerangements (n + 1) : ℝ)| =
          (1 / Real.exp 1) * ∫ t in (0 : ℝ)..1, Real.exp t * t ^ (n + 1) := by
      rw [hrem_n1, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos he_pos, abs_of_nonneg hint_pos1]
    have hd_n1_pos : (0 : ℝ) < (numDerangements (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.numDerangements_pos_of_two_le (by omega))
    have hd_n2_pos : (0 : ℝ) < (numDerangements (n + 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.numDerangements_pos_of_two_le (by omega))
    have hd_le : (numDerangements (n + 1) : ℝ) ≤ (numDerangements (n + 2) : ℝ) := by
      have hnat : numDerangements (n + 1) ≤ numDerangements (n + 2) := by
        rw [numDerangements_add_two]
        calc
          numDerangements (n + 1) ≤ numDerangements n + numDerangements (n + 1) :=
            Nat.le_add_left _ _
          _ ≤ (n + 1) * (numDerangements n + numDerangements (n + 1)) :=
            Nat.le_mul_of_pos_left _ (by omega)
      exact_mod_cast hnat
    have hscale2 :
        |((n + 2).factorial : ℝ) / (numDerangements (n + 2) : ℝ) - Real.exp 1| =
          (Real.exp 1 / (numDerangements (n + 2) : ℝ)) *
            |((n + 2).factorial : ℝ) / Real.exp 1 - (numDerangements (n + 2) : ℝ)| := by
      have hs : ((n + 2).factorial : ℝ) / (numDerangements (n + 2) : ℝ) - Real.exp 1 =
          (Real.exp 1 / (numDerangements (n + 2) : ℝ)) *
            (((n + 2).factorial : ℝ) / Real.exp 1 - (numDerangements (n + 2) : ℝ)) := by
        field_simp
      rw [hs, abs_mul, abs_of_pos (div_pos he_pos hd_n2_pos)]
    have hscale1 :
        |((n + 1).factorial : ℝ) / (numDerangements (n + 1) : ℝ) - Real.exp 1| =
          (Real.exp 1 / (numDerangements (n + 1) : ℝ)) *
            |((n + 1).factorial : ℝ) / Real.exp 1 - (numDerangements (n + 1) : ℝ)| := by
      have hs : ((n + 1).factorial : ℝ) / (numDerangements (n + 1) : ℝ) - Real.exp 1 =
          (Real.exp 1 / (numDerangements (n + 1) : ℝ)) *
            (((n + 1).factorial : ℝ) / Real.exp 1 - (numDerangements (n + 1) : ℝ)) := by
        field_simp
      rw [hs, abs_mul, abs_of_pos (div_pos he_pos hd_n1_pos)]
    rw [hscale2, hscale1, habs_n2, habs_n1]
    refine mul_le_mul
      (div_le_div_of_nonneg_left he_pos.le hd_n1_pos hd_le)
      (mul_le_mul_of_nonneg_left hint_anti.le (by positivity))
      (by positivity) (by positivity)

/-- Direct-convergent form of `tendsto_derangementGCF_error_div_eulerExpGCF_error`. -/
theorem tendsto_derangementGCF_convs'_error_div_eulerExpGCF_convs'_error :
    Tendsto
      (fun n : ℕ ↦
        |(derangementGCF ℝ).convs' n - Real.exp 1| / |eulerExpGCF.convs' n - Real.exp 1|)
      atTop (𝓝 0) := by
  refine tendsto_derangementGCF_error_div_eulerExpGCF_error.congr fun n ↦ ?_
  rw [derangementGCF_convs', eulerExpGCF_convs']

/-- The shifted derangement continued fraction `derangementGCF` converges strictly faster than the
power-ratio continued fraction: the truncation-error ratio
`|(derangementGCF ℝ).convs n - e| / |(powerExpGCF ℝ).convs n - e|` tends to `0`. -/
theorem tendsto_derangementGCF_error_div_powerExpGCF_error :
    Tendsto
      (fun n : ℕ ↦
        |(derangementGCF ℝ).convs n - Real.exp 1| / |(powerExpGCF ℝ).convs n - Real.exp 1|)
      atTop (𝓝 0) := by
  have hprod := tendsto_derangementGCF_error_div_eulerExpGCF_error.mul
    tendsto_eulerExpGCF_error_div_powerExpGCF_error
  rw [mul_zero] at hprod
  refine hprod.congr fun n ↦ ?_
  have heul_ne : |eulerExpGCF.convs n - Real.exp 1| ≠ 0 :=
    (abs_eulerExpGCF_convs_sub_exp_one_pos n).ne'
  field_simp

/-- Direct-convergent form of `tendsto_derangementGCF_error_div_powerExpGCF_error`. -/
theorem tendsto_derangementGCF_convs'_error_div_powerExpGCF_convs'_error :
    Tendsto
      (fun n : ℕ ↦
        |(derangementGCF ℝ).convs' n - Real.exp 1| / |(powerExpGCF ℝ).convs' n - Real.exp 1|)
      atTop (𝓝 0) := by
  refine tendsto_derangementGCF_error_div_powerExpGCF_error.congr fun n ↦ ?_
  rw [derangementGCF_convs', (powerExpGCF_convs' ℝ n).2]

end DerangementGCF

/-! ### The Ramanujan Machine continued fraction -/

section RamanujanMachineGCF

/-- The Ramanujan Machine continued fraction:
$0 + \frac{1}{1+}\,\frac{2}{2+}\,\frac{3}{3+}\,\frac{4}{4+}\,\cdots$. -/
def ramanujanMachineGCF (K : Type*) [Ring K] : GenContFract K :=
  ofPaperCoeff 0 (fun n ↦ (n : K)) (fun n ↦ (n : K))

/-- Definitional formula for `ramanujanMachineGCF`. -/
theorem ramanujanMachineGCF_def (K : Type*) [Ring K] :
    ramanujanMachineGCF K = ofPaperCoeff 0 (fun n ↦ (n : K)) (fun n ↦ (n : K)) := by
  rfl

/-- The head term of `ramanujanMachineGCF K` is `0`. -/
@[simp]
theorem ramanujanMachineGCF_h (K : Type*) [Ring K] : (ramanujanMachineGCF K).h = 0 := by
  rw [ramanujanMachineGCF_def, ofPaperCoeff_h]

/-- The `k`-th partial pair of `ramanujanMachineGCF K` is `some ⟨k + 1, k + 1⟩`. -/
@[simp]
theorem ramanujanMachineGCF_s_get? (K : Type*) [Ring K] (k : ℕ) :
    (ramanujanMachineGCF K).s.get? k = some ⟨(k : K) + 1, (k : K) + 1⟩ := by
  rw [ramanujanMachineGCF_def, ofPaperCoeff_s_get?]
  congr 2 <;> push_cast <;> rfl

/-- `ramanujanMachineGCF K` never terminates. -/
@[simp]
theorem not_terminatedAt_ramanujanMachineGCF (K : Type*) [Ring K] (k : ℕ) :
    ¬(ramanujanMachineGCF K).TerminatedAt k :=
  not_terminatedAt_ofPaperCoeff 0 (fun n ↦ (n : K)) (fun n ↦ (n : K)) k

/-- The `0`-th convergent numerator of `ramanujanMachineGCF K` is `0`. -/
theorem ramanujanMachineGCF_nums_zero (K : Type*) [DivisionRing K] :
    (ramanujanMachineGCF K).nums 0 = 0 := by
  rw [ramanujanMachineGCF_def, ofPaperCoeff_nums_zero]

/-- The `0`-th convergent denominator of `ramanujanMachineGCF K` is `1`. -/
theorem ramanujanMachineGCF_dens_zero (K : Type*) [DivisionRing K] :
    (ramanujanMachineGCF K).dens 0 = 1 := by
  rw [ramanujanMachineGCF_def, ofPaperCoeff_dens_zero]

/-- The `(n + 1)`-st convergent numerator of `ramanujanMachineGCF K` equals `!(n + 2)`. -/
theorem ramanujanMachineGCF_nums (K : Type*) [DivisionRing K] (n : ℕ) :
    (ramanujanMachineGCF K).nums (n + 1) = (numDerangements (n + 2) : K) := by
  let p : ℕ → K := fun m ↦ match m with | 0 => 0 | k + 1 => (numDerangements (k + 2) : K)
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = ((1 : ℕ) : K) * 0 + ((1 : ℕ) : K) := by
    simp [p, numDerangements]
  have hprec : ∀ k, p (k + 2) = ((k + 2 : ℕ) : K) * p (k + 1) + ((k + 2 : ℕ) : K) * p k := by
    intro k
    rcases k with _ | m
    · norm_num [p, numDerangements]
    · have hder : numDerangements (m + 4) =
          (m + 3) * numDerangements (m + 3) + (m + 3) * numDerangements (m + 2) := by
        rw [show m + 4 = (m + 2) + 2 from rfl, numDerangements_add_two]
        ring
      change (numDerangements (m + 4) : K) =
        ((m + 3 : ℕ) : K) * (numDerangements (m + 3) : K) +
          ((m + 3 : ℕ) : K) * (numDerangements (m + 2) : K)
      rw [hder]
      push_cast
      rfl
  rw [ramanujanMachineGCF_def]
  exact ofPaperCoeff_nums_eq_of_rec hp0 hp1 hprec

/-- The `(n + 1)`-st convergent denominator of `ramanujanMachineGCF K` equals
`(n + 2)! - !(n + 2)`. -/
theorem ramanujanMachineGCF_dens (K : Type*) [DivisionRing K] (n : ℕ) :
    (ramanujanMachineGCF K).dens (n + 1) =
      ((n + 2).factorial : K) - (numDerangements (n + 2) : K) := by
  let q : ℕ → K := fun m ↦
    match m with | 0 => 1 | k + 1 => ((k + 2).factorial : K) - (numDerangements (k + 2) : K)
  have hq0 : q 0 = 1 := rfl
  have hq1 : q 1 = ((1 : ℕ) : K) := by
    norm_num [q, Nat.factorial, numDerangements]
  have hqrec : ∀ k, q (k + 2) = ((k + 2 : ℕ) : K) * q (k + 1) + ((k + 2 : ℕ) : K) * q k := by
    intro k
    rcases k with _ | m
    · norm_num [q, Nat.factorial, numDerangements]
    · have hfac : (m + 4).factorial =
          (m + 3) * (m + 3).factorial + (m + 3) * (m + 2).factorial := by
        rw [Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2)]
        ring
      have hder : numDerangements (m + 4) =
          (m + 3) * numDerangements (m + 3) + (m + 3) * numDerangements (m + 2) := by
        rw [show m + 4 = (m + 2) + 2 from rfl, numDerangements_add_two]
        ring
      change ((m + 4).factorial : K) - (numDerangements (m + 4) : K) =
        ((m + 3 : ℕ) : K) * (((m + 3).factorial : K) - (numDerangements (m + 3) : K)) +
          ((m + 3 : ℕ) : K) * (((m + 2).factorial : K) - (numDerangements (m + 2) : K))
      rw [hfac, hder]
      push_cast
      rw [mul_sub, mul_sub]
      simp only [sub_eq_add_neg]
      abel
  rw [ramanujanMachineGCF_def]
  exact ofPaperCoeff_dens_eq_of_rec hq0 hq1 hqrec

/-- The `0`-th recursive convergent of `ramanujanMachineGCF K` is `0`. -/
theorem ramanujanMachineGCF_convs_zero (K : Type*) [DivisionRing K] :
    (ramanujanMachineGCF K).convs 0 = 0 := by
  rw [GenContFract.conv_eq_num_div_den, ramanujanMachineGCF_nums_zero,
    ramanujanMachineGCF_dens_zero, zero_div]

/-- The `(n + 1)`-st recursive convergent of `ramanujanMachineGCF K` equals
`!(n + 2) / ((n + 2)! - !(n + 2))`. -/
theorem ramanujanMachineGCF_convs_succ (K : Type*) [DivisionRing K] (n : ℕ) :
    (ramanujanMachineGCF K).convs (n + 1) =
      (numDerangements (n + 2) : K) /
        (((n + 2).factorial : K) - (numDerangements (n + 2) : K)) := by
  rw [GenContFract.conv_eq_num_div_den, ramanujanMachineGCF_nums, ramanujanMachineGCF_dens]

/-- Over any strictly ordered field `K`,
`(ramanujanMachineGCF K).convs' n = (ramanujanMachineGCF K).convs n` for every `n : ℕ`. -/
theorem ramanujanMachineGCF_convs' (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) :
    (ramanujanMachineGCF K).convs' n = (ramanujanMachineGCF K).convs n := by
  rw [ramanujanMachineGCF_def]
  refine (ofPaperCoeff_convs'_eq_convs_of_pos_of_nonneg ?_ ?_ ?_).2
  · intro k _
    positivity
  · intro k _
    positivity
  · cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr (by positivity)

/-- Exact convergent equivalence between the Ramanujan Machine continued fraction and the
shifted derangement continued fraction:
`(ramanujanMachineGCF K).convs (n + 1) = ((derangementGCF K).convs n - 1)⁻¹`. -/
theorem ramanujanMachineGCF_convs_eq_inv_derangementGCF_sub_one {K : Type*} [Field K] [CharZero K]
    (n : ℕ) :
    (ramanujanMachineGCF K).convs (n + 1) = ((derangementGCF K).convs n - 1)⁻¹ := by
  rw [ramanujanMachineGCF_convs_succ, derangementGCF_convs]
  have hq : (numDerangements (n + 2) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.numDerangements_pos_of_two_le (by omega : 2 ≤ n + 2)).ne'
  rw [div_sub_one hq, inv_div]

/-- Exact direct-convergent equivalence between the Ramanujan Machine continued fraction and the
shifted derangement continued fraction:
`(ramanujanMachineGCF K).convs' (n + 1) = ((derangementGCF K).convs' n - 1)⁻¹`. -/
theorem ramanujanMachineGCF_convs'_eq_inv_derangementGCF_sub_one {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) :
    (ramanujanMachineGCF K).convs' (n + 1) = ((derangementGCF K).convs' n - 1)⁻¹ := by
  rw [ramanujanMachineGCF_convs', derangementGCF_convs',
    ramanujanMachineGCF_convs_eq_inv_derangementGCF_sub_one]

/-- The recursive convergents of `ramanujanMachineGCF ℝ` converge to `1 / (Real.exp 1 - 1)`. -/
theorem tendsto_ramanujanMachineGCF_convs :
    Tendsto (ramanujanMachineGCF ℝ).convs atTop (𝓝 (1 / (Real.exp 1 - 1))) := by
  have he : Real.exp 1 - 1 ≠ 0 := by
    have hgt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    linarith
  have hinv :
      Tendsto (fun n : ℕ ↦ ((derangementGCF ℝ).convs n - 1)⁻¹) atTop
        (𝓝 (Real.exp 1 - 1)⁻¹) :=
    (tendsto_derangementGCF_convs.sub tendsto_const_nhds).inv₀ he
  have hshift :
      Tendsto (fun n : ℕ ↦ (ramanujanMachineGCF ℝ).convs (n + 1)) atTop
        (𝓝 (1 / (Real.exp 1 - 1))) := by
    rw [one_div]
    exact hinv.congr fun n ↦ (ramanujanMachineGCF_convs_eq_inv_derangementGCF_sub_one n).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- The direct convergents of `ramanujanMachineGCF ℝ` converge to `1 / (Real.exp 1 - 1)`. -/
theorem tendsto_ramanujanMachineGCF_convs' :
    Tendsto (ramanujanMachineGCF ℝ).convs' atTop (𝓝 (1 / (Real.exp 1 - 1))) := by
  refine tendsto_ramanujanMachineGCF_convs.congr fun n ↦ ?_
  exact (ramanujanMachineGCF_convs' ℝ n).symm

end RamanujanMachineGCF

end Papers.arxiv_2012_12692
