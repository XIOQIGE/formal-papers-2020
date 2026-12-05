module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor J. W. Guo, Ji-Cai Liu, Michael J.
   Schlosser, "An extension of a supercongruence of Long and Ramakrishna", arXiv:2012.13672,
   https://arxiv.org/abs/2012.13672v1, DOI: https://doi.org/10.1090/proc/16179. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.LiuTransformation
public import Papers.arxiv_2012_13672.Arithmetic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 2 Sums, Cyclotomic Setup, and Liu's `₇F₆` Specialization (`arXiv:2012.13672v1`)

Setup and Section 3 specialization (`\eqref{d-1}`) for Theorem 2 of
Victor J. W. Guo, Ji-Cai Liu, and Michael J. Schlosser, *An extension of a supercongruence of
Long and Ramakrishna* (`arXiv:2012.13672v1`):

1. **Truncated hypergeometric sums (`theorem2Sum`, `theorem2RhsSum`)**: defines
   $\sum_{k = 0}^{p - 1} (6 k + r) \left(\frac{(r / 3)_k}{k!}\right)^6$ and
   $\sum_{k = 0}^{1 - r} \frac{(r - 1)_k (r / 3)_k^3}{(1)_k (2 r / 3)_k^3}$, proves
   $p^5$-integrality (`theorem2Sum_isModIntegral`), and evaluates $r = \pm 1$.
2. **Base-3 index arithmetic and fifth cyclotomic field $\mathbb{Q}(\zeta_5)$**: proves index
   identities for $n = (2 p - r) / 3$, $(p - 2 r - 3) / 3$, $(p + r) / 3$ and lifting helpers for
   $\mathbb{Z}_{(p)}[\zeta_5] \hookrightarrow \mathbb{Q}(\zeta_5)$.
3. **Liu's `₇F₆` specialization (`liu_seven_six_specialization`)**: specializes
   `Hypergeometric.terminatingGeneralized_whipple_seven_six_liu` in $\mathbb{Q}(\zeta_5)$.

## Main declarations

- `Papers.arxiv_2012_13672.theorem2Sum`
- `Papers.arxiv_2012_13672.theorem2RhsSum`
- `Papers.arxiv_2012_13672.theorem2Sum_isModIntegral`
- `Papers.arxiv_2012_13672.cyclo5Field`
- `Papers.arxiv_2012_13672.cyclo5Root`
- `Papers.arxiv_2012_13672.cyclo5Local`
- `Papers.arxiv_2012_13672.liu_seven_six_specialization`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  `\eqref{eq:thm2}`, , `\eqref{d-1}`, `\eqref{eq:d2}`, `\eqref{a-1}`):
  `theorem2Sum`, `theorem2Sum_def`, `theorem2RhsSum`, `theorem2RhsSum_def`,
  `theorem2RhsSum_one`, `theorem2RhsSum_neg_one`, `theorem2Sum_mem_pLocalSubring`,
  `theorem2Sum_isModIntegral`, `thm2_arith`, `thm2_arith_odd`,
  `thm2_not_dvd_two_r_add_three_mul`, `cyclo5Field`, `cyclo5Root`, `cyclo5Local`,
  `liuTruncIndex`, `liuUpperIndex`, `monicAdjoinToRat_cyclo5_of_eq`,
  `monicAdjoinToRat_cyclo5_of_int_div_nat`, `liu_seven_six_specialization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open Finset Polynomial
open scoped Nat

/-! ### 1. Truncated Hypergeometric Sums and Basic Arithmetic -/

/-- The truncated hypergeometric sum
$\sum_{k = 0}^{p - 1} (6 k + r) \left(\frac{(r / 3)_k}{k!}\right)^6$. -/
noncomputable def theorem2Sum (r : ℤ) (p : ℕ) : ℚ :=
  ∑ k ∈ Finset.range p,
    (6 * (k : ℚ) + (r : ℚ)) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6

/-- Definitional unfolding of `theorem2Sum`. -/
theorem theorem2Sum_def (r : ℤ) (p : ℕ) :
    theorem2Sum r p =
      ∑ k ∈ Finset.range p,
        (6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 :=
  rfl

/-- The terminating ${}_4F_3$-type rational sum
$\sum_{k = 0}^{1 - r} \frac{(r - 1)_k (r / 3)_k^3}{(1)_k (2 r / 3)_k^3}$. -/
noncomputable def theorem2RhsSum (r : ℤ) : ℚ :=
  ∑ k ∈ Finset.range ((1 - r).toNat + 1),
    (ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
      ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3)

/-- Definitional unfolding of `theorem2RhsSum`. -/
theorem theorem2RhsSum_def (r : ℤ) :
    theorem2RhsSum r =
      ∑ k ∈ Finset.range ((1 - r).toNat + 1),
        (ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
          ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3) :=
  rfl

/-- Evaluation of `theorem2RhsSum` at `r = 1`. -/
theorem theorem2RhsSum_one : theorem2RhsSum 1 = 1 := by
  rw [theorem2RhsSum_def]; simp

/-- Evaluation of `theorem2RhsSum` at `r = -1`: `theorem2RhsSum (-1) = 7 / 4`. -/
theorem theorem2RhsSum_neg_one : theorem2RhsSum (-1) = 7 / 4 := by
  rw [theorem2RhsSum_def]
  rw [show (1 - (-1 : ℤ)).toNat + 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]
  norm_num

/-- Membership of `theorem2Sum r p` in `Rat.pLocalSubring p` for `p ≠ 3`. -/
lemma theorem2Sum_mem_pLocalSubring {r : ℤ} {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    theorem2Sum r p ∈ Rat.pLocalSubring p := by
  have h3cop := coprime_three_of_ne_three hp hp3
  have hr3 : (r : ℚ) / 3 ∈ Rat.pLocalSubring p :=
    Rat.mem_pLocalSubring_iff.mpr ((Rat.isModIntegral_intCast p r).div_natCast (by decide) h3cop)
  rw [theorem2Sum_def, Rat.mem_pLocalSubring_iff]
  refine Rat.isModIntegral_sum (Finset.range p) _ fun k hk ↦ ?_
  have hkp : k < p := Finset.mem_range.mp hk
  have hpoch : (ascPochhammer ℚ k).eval ((r : ℚ) / 3) ∈ Rat.pLocalSubring p := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Subring.prod_mem _ fun j _ ↦
      Subring.add_mem _ hr3 (Rat.mem_pLocalSubring_iff.mpr (Rat.isModIntegral_natCast p j))
  have hfac_cop : k.factorial.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial_of_lt hp hkp)).symm
  have hterm1 : Rat.IsModIntegral p (6 * (k : ℚ) + (r : ℚ)) :=
    ((Rat.isModIntegral_natCast p 6).mul (Rat.isModIntegral_natCast p k)).add
      (Rat.isModIntegral_intCast p r)
  have hterm2 : Rat.IsModIntegral p ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) :=
    (Rat.mem_pLocalSubring_iff.mp hpoch).div_natCast k.factorial_ne_zero hfac_cop
  exact hterm1.mul (hterm2.pow 6)

/-- For every integer `r` and every prime `p ≠ 3`, the truncated hypergeometric sum
`theorem2Sum r p` is $p^5$-integral (`Rat.IsModIntegral (p ^ 5)`). -/
theorem theorem2Sum_isModIntegral {r : ℤ} {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Rat.IsModIntegral (p ^ 5) (theorem2Sum r p) := by
  have h := Rat.mem_pLocalSubring_iff.mp (theorem2Sum_mem_pLocalSubring (r := r) hp hp3)
  exact Rat.isModIntegral_iff.mpr (h.pow_right 5)

/-- Base-$3$ index identities and non-divisibility bounds for $n = (2 p - r) / 3$ and
$m = 1 - r$. -/
lemma thm2_arith {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_cop : Int.gcd r 3 = 1) (hp : p.Prime)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let n := ((2 * (p : ℤ) - r) / 3).toNat
    let m := (1 - r).toNat
    3 * (n : ℤ) = 2 * (p : ℤ) - r ∧
    (m : ℤ) = 1 - r ∧
    0 < n ∧ n < p ∧ m < n ∧ ¬ (p : ℤ) ∣ r ∧ p ≠ 3 := by
  intro n m
  have hp2 : 2 ≤ p := hp.two_le
  have hp3 : p ≠ 3 := prime_ne_three_of_dvd hr_cop hp_mod
  have h3nr : ¬ (3 : ℤ) ∣ r := three_not_dvd_of_gcd hr_cop
  obtain ⟨u, hu⟩ := hp_mod
  have hu_pos : 1 ≤ u := by omega
  have h3n : 3 * (n : ℤ) = 2 * (p : ℤ) - r := by
    have hdiv : (2 * (p : ℤ) - r) / 3 = (p : ℤ) - u := by
      rw [show 2 * (p : ℤ) - r = 3 * ((p : ℤ) - u) by linarith]
      exact Int.mul_ediv_cancel_left _ (by decide)
    dsimp only [n]; rw [hdiv, Int.toNat_of_nonneg (by omega)]; linarith
  have hm_eq : (m : ℤ) = 1 - r := by dsimp only [m]; rw [Int.toNat_of_nonneg (by omega)]
  have hpnr : ¬ (p : ℤ) ∣ r := by
    intro ⟨q, hq⟩
    have hr_ne : r ≠ 0 := fun h0 ↦ h3nr (h0 ▸ dvd_zero _)
    have hq_ne : q ≠ 0 := fun h0 ↦ hr_ne (by rw [hq, h0, mul_zero])
    have hlo : -(p : ℤ) < r := by omega
    have hhi : r < (p : ℤ) := by omega
    have : q = 0 := by nlinarith
    exact hq_ne this
  exact ⟨h3n, hm_eq, by omega, by omega, by omega, hpnr, hp3⟩

/-- Odd-prime index splitting $n = ((p - 2 r - 3) / 3) + 1 + ((p + r) / 3)$ when $3 \mid p + r$. -/
lemma thm2_arith_odd {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_cop : Int.gcd r 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let n := ((2 * (p : ℤ) - r) / 3).toNat
    let mIdx := (((p : ℤ) - 2 * r - 3) / 3).toNat
    let kIdx := (((p : ℤ) + r) / 3).toNat
    3 * (mIdx : ℤ) = (p : ℤ) - 2 * r - 3 ∧
    3 * (kIdx : ℤ) = (p : ℤ) + r ∧
    mIdx + 1 + kIdx = n := by
  intro n mIdx kIdx
  obtain ⟨h3n, _, _, _, _, _, hp3⟩ := thm2_arith hr_le hr_cop hp hp_mod hp_ge
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · omega
  obtain ⟨u, hu⟩ := hp_mod
  have hu_pos : 1 ≤ u := by omega
  have h3mIdx : 3 * (mIdx : ℤ) = (p : ℤ) - 2 * r - 3 := by
    have hdiv : ((p : ℤ) - 2 * r - 3) / 3 = (p : ℤ) - 2 * u - 1 := by
      rw [show (p : ℤ) - 2 * r - 3 = 3 * ((p : ℤ) - 2 * u - 1) by linarith]
      exact Int.mul_ediv_cancel_left _ (by decide)
    dsimp only [mIdx]; rw [hdiv, Int.toNat_of_nonneg (by omega)]; linarith
  have h3kIdx : 3 * (kIdx : ℤ) = (p : ℤ) + r := by
    have hdiv : ((p : ℤ) + r) / 3 = u := by
      rw [hu]; exact Int.mul_ediv_cancel_left _ (by decide)
    dsimp only [kIdx]; rw [hdiv, Int.toNat_of_nonneg (by omega), hu]
  exact ⟨h3mIdx, h3kIdx, by omega⟩

/-- Non-divisibility `¬ p ∣ 2 * r + 3 * j` for `j < 1 - r`. -/
lemma thm2_not_dvd_two_r_add_three_mul {r : ℤ} {p : ℕ}
    (hr_cop : Int.gcd r 3 = 1) (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ))
    {j : ℕ} (hj : (j : ℤ) < 1 - r) : ¬ (p : ℤ) ∣ 2 * r + 3 * (j : ℤ) := by
  have h3nr : ¬ (3 : ℤ) ∣ r := three_not_dvd_of_gcd hr_cop
  intro ⟨q, hq⟩
  have hlo : -2 * (p : ℤ) < 2 * r + 3 * (j : ℤ) := by omega
  have hhi : 2 * r + 3 * (j : ℤ) < (p : ℤ) := by omega
  have hq_cases : q = -1 ∨ q = 0 := by
    by_contra hnot
    rcases le_or_gt q (-2) with hle | hgt
    · have : (p : ℤ) * q ≤ -2 * (p : ℤ) := by nlinarith
      linarith
    · have : 1 ≤ q := by omega
      have : (p : ℤ) ≤ (p : ℤ) * q := by nlinarith
      linarith
  rcases hq_cases with rfl | rfl
  · obtain ⟨u, hu⟩ := hp_mod
    exact h3nr ⟨-u - (j : ℤ), by linarith⟩
  · rw [mul_zero] at hq; exact h3nr (by omega)

/-! ### 2. Fifth Cyclotomic Setup and Liu's ${}_7F_6$ Specialization -/

/-- The fifth cyclotomic field $\mathbb{Q}(\zeta_5) = \mathbb{Q}[X] / (\Phi_5)$. -/
abbrev cyclo5Field : Type := AdjoinRoot (NumberTheory.cyclo5Poly.map (Int.castRingHom ℚ))

/-- Canonical primitive fifth root of unity $\zeta_5$ in `cyclo5Field`. -/
noncomputable abbrev cyclo5Root : cyclo5Field :=
  AdjoinRoot.root (NumberTheory.cyclo5Poly.map (Int.castRingHom ℚ))

/-- The $p$-local fifth cyclotomic ring $\mathbb{Z}_{(p)}[\zeta_5]$. -/
abbrev cyclo5Local (p : ℕ) : Type :=
  AdjoinRoot (NumberTheory.cyclo5Poly.map (Int.castRingHom (Rat.pLocalSubring p)))

/-- Truncation index $n = (2 p - r) / 3$ for the fifth-cyclotomic ${}_7F_6$ specialization. -/
abbrev liuTruncIndex (r : ℤ) (p : ℕ) : ℕ := ((2 * (p : ℤ) - r) / 3).toNat

/-- Auxiliary terminating index $m = 1 - r$ for the fifth-cyclotomic ${}_7F_6$ specialization. -/
abbrev liuUpperIndex (r : ℤ) : ℕ := (1 - r).toNat

private lemma ratCast_eq_cyclo5_of (q : ℚ) :
    (q : cyclo5Field) = AdjoinRoot.of (NumberTheory.cyclo5Poly.map (Int.castRingHom ℚ)) q := by
  simp

private lemma cyclo5_linear_ne_zero {a₀ a₁ a₂ a₃ : ℚ} (h : (a₁, a₂, a₃) ≠ (0, 0, 0)) :
    (a₀ : cyclo5Field) + (a₁ : cyclo5Field) * cyclo5Root +
      (a₂ : cyclo5Field) * cyclo5Root ^ 2 + (a₃ : cyclo5Field) * cyclo5Root ^ 3 ≠ 0 := by
  rw [ratCast_eq_cyclo5_of a₀, ratCast_eq_cyclo5_of a₁, ratCast_eq_cyclo5_of a₂,
    ratCast_eq_cyclo5_of a₃]
  exact NumberTheory.cyclo5Rat_linear_ne_zero h

/-- Image of a scalar element under `NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly`. -/
lemma monicAdjoinToRat_cyclo5_of_eq (p : ℕ) (x : Rat.pLocalSubring p) :
    NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly (AdjoinRoot.of _ x) =
      ((x : ℚ) : cyclo5Field) := by
  rw [NumberTheory.monicAdjoinToRat_of, ratCast_eq_cyclo5_of]

/-- Image of `(a : ℚ) / (d : ℚ)` under `NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly`. -/
lemma monicAdjoinToRat_cyclo5_of_int_div_nat (p d : ℕ) (a : ℤ)
    (hd0 : d ≠ 0) (hd : d.Coprime p) :
    NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly
        (AdjoinRoot.of _ (⟨(a : ℚ) / (d : ℚ), int_div_nat_mem_pLocalSubring a hd0 hd⟩ :
          Rat.pLocalSubring p)) =
      (a : cyclo5Field) / (d : cyclo5Field) := by
  rw [monicAdjoinToRat_cyclo5_of_eq]; push_cast; rfl

/-- Specialization of Liu's ${}_7F_6(1) \to {}_4F_3(1)$ transformation in $\mathbb{Q}(\zeta_5)$
with $m = 1 - r$, $t = r / 3$, $n = (2 p - r) / 3$, $a = 2 p \zeta / 3$, $b = 2 p \zeta^2 / 3$,
$c = 2 p \zeta^3 / 3$. -/
theorem liu_seven_six_specialization {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_coprime : Int.gcd r 3 = 1) (hp : p.Prime)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let t : cyclo5Field := (r : cyclo5Field) / 3
    let a : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root / 3
    let b : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root ^ 2 / 3
    let c : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root ^ 3 / 3
    Hypergeometric.terminatingGeneralized (liuTruncIndex r p)
        ![t, 1 + t / 2, -(liuTruncIndex r p : cyclo5Field), t - a, t - b, t - c,
          1 - t - liuUpperIndex r + liuTruncIndex r p + a + b + c]
        ![t / 2, 1 + t + liuTruncIndex r p, 1 + a, 1 + b, 1 + c,
          2 * t + liuUpperIndex r - liuTruncIndex r p - a - b - c] 1 =
      ((ascPochhammer cyclo5Field (liuTruncIndex r p)).eval (1 + t) *
        (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval
          (a + b + 2 - liuUpperIndex r - t) *
        (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval
          (a + c + 2 - liuUpperIndex r - t) *
        (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval
          (b + c + 2 - liuUpperIndex r - t)) /
      ((ascPochhammer cyclo5Field (liuTruncIndex r p)).eval (1 + a) *
        (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval (1 + b) *
        (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval (1 + c) *
        (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval
          (a + b + c + 1 - liuUpperIndex r - 2 * t)) *
      (((a + b + 1 - liuUpperIndex r - t) * (a + c + 1 - liuUpperIndex r - t) *
          (b + c + 1 - liuUpperIndex r - t)) /
        ((a + b + liuTruncIndex r p + 1 - liuUpperIndex r - t) *
          (a + c + liuTruncIndex r p + 1 - liuUpperIndex r - t) *
          (b + c + liuTruncIndex r p + 1 - liuUpperIndex r - t))) *
      Hypergeometric.terminatingGeneralized (liuUpperIndex r)
        ![-(liuUpperIndex r : cyclo5Field), -(liuTruncIndex r p : cyclo5Field),
          a + b + c + 1 - liuUpperIndex r - 2 * t,
          a + b + c + 1 + liuTruncIndex r p - liuUpperIndex r - t]
        ![a + b + 1 - liuUpperIndex r - t, a + c + 1 - liuUpperIndex r - t,
          b + c + 1 - liuUpperIndex r - t] 1 := by
  intro t a b c
  let K := cyclo5Field
  let ζ : K := cyclo5Root
  let n : ℕ := liuTruncIndex r p
  let m : ℕ := liuUpperIndex r
  obtain ⟨h3n, hm_eq, _, _, _, _, _⟩ := thm2_arith hr_le hr_coprime hp hp_mod hp_ge
  have h3nr : ¬ (3 : ℤ) ∣ r := three_not_dvd_of_gcd hr_coprime
  have hpQ_ne : (2 * (p : ℚ) / 3 : ℚ) ≠ 0 := by
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero; positivity
  have h3nK : 3 * (n : K) = 2 * (p : K) - (r : K) := by exact_mod_cast h3n
  have hmK : (m : K) = 1 - (r : K) := by exact_mod_cast hm_eq
  have ht2 : (ascPochhammer K n).eval (t / 2) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
      have hQ : ((r + 6 * (j : ℤ) : ℤ) : K) = 0 := by
        dsimp only [t] at h0; push_cast; linear_combination 6 * h0
      have hZ : r + 6 * (j : ℤ) = 0 := by exact_mod_cast hQ
      exact h3nr ⟨-2 * (j : ℤ), by omega⟩
  have htn : (ascPochhammer K n).eval (1 + t + n) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
      have hQ : ((3 + 2 * (p : ℤ) + 3 * (j : ℤ) : ℤ) : K) = 0 := by
        dsimp only [t] at h0; push_cast; linear_combination 3 * h0 - h3nK
      have hZ : 3 + 2 * (p : ℤ) + 3 * (j : ℤ) = 0 := by exact_mod_cast hQ
      omega
  have ha : (ascPochhammer K n).eval (1 + a) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ ↦ by
      have hEq : 1 + a + (j : K) =
          (((1 + (j : ℚ) : ℚ) : K) + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ +
            ((0 : ℚ) : K) * ζ ^ 2 + ((0 : ℚ) : K) * ζ ^ 3) := by
        dsimp only [a]; push_cast; ring
      rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  have hb : (ascPochhammer K n).eval (1 + b) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ ↦ by
      have hEq : 1 + b + (j : K) =
          (((1 + (j : ℚ) : ℚ) : K) + ((0 : ℚ) : K) * ζ +
            ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 2 + ((0 : ℚ) : K) * ζ ^ 3) := by
        dsimp only [b]; push_cast; ring
      rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  have hc : (ascPochhammer K n).eval (1 + c) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ ↦ by
      have hEq : 1 + c + (j : K) =
          (((1 + (j : ℚ) : ℚ) : K) + ((0 : ℚ) : K) * ζ +
            ((0 : ℚ) : K) * ζ ^ 2 + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 3) := by
        dsimp only [c]; push_cast; ring
      rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  have h2t : (ascPochhammer K n).eval (2 * t + m - n - a - b - c) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ ↦ by
      have hEq : 2 * t + m - n - a - b - c + (j : K) =
          (((1 - 2 * (p : ℚ) / 3 + (j : ℚ) : ℚ) : K) + ((-(2 * (p : ℚ) / 3) : ℚ) : K) * ζ +
            ((-(2 * (p : ℚ) / 3) : ℚ) : K) * ζ ^ 2 + ((-(2 * (p : ℚ) / 3) : ℚ) : K) * ζ ^ 3) := by
        dsimp only [t, a, b, c]; push_cast; linear_combination hmK - h3nK / 3
      rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  have hab : (ascPochhammer K (min m n)).eval (a + b + 1 - m - t) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ ↦ by
      have hEq : a + b + 1 - m - t + (j : K) =
          (((2 * (r : ℚ) / 3 + (j : ℚ) : ℚ) : K) + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ +
            ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 2 + ((0 : ℚ) : K) * ζ ^ 3) := by
        dsimp only [t, a, b]; push_cast; linear_combination -hmK
      rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  have hac : (ascPochhammer K (min m n)).eval (a + c + 1 - m - t) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ ↦ by
      have hEq : a + c + 1 - m - t + (j : K) =
          (((2 * (r : ℚ) / 3 + (j : ℚ) : ℚ) : K) + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ +
            ((0 : ℚ) : K) * ζ ^ 2 + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 3) := by
        dsimp only [t, a, c]; push_cast; linear_combination -hmK
      rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  have hbc : (ascPochhammer K (min m n)).eval (b + c + 1 - m - t) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ ↦ by
      have hEq : b + c + 1 - m - t + (j : K) =
          (((2 * (r : ℚ) / 3 + (j : ℚ) : ℚ) : K) + ((0 : ℚ) : K) * ζ +
            ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 2 + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 3) := by
        dsimp only [t, b, c]; push_cast; linear_combination -hmK
      rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  have habn : a + b + n + 1 - m - t ≠ 0 := by
    have hEq : a + b + n + 1 - m - t =
        ((((2 * (p : ℚ) + (r : ℚ)) / 3 : ℚ) : K) + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ +
          ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 2 + ((0 : ℚ) : K) * ζ ^ 3) := by
      dsimp only [t, a, b]; push_cast; linear_combination h3nK / 3 - hmK
    rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  have hacn : a + c + n + 1 - m - t ≠ 0 := by
    have hEq : a + c + n + 1 - m - t =
        ((((2 * (p : ℚ) + (r : ℚ)) / 3 : ℚ) : K) + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ +
          ((0 : ℚ) : K) * ζ ^ 2 + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 3) := by
      dsimp only [t, a, c]; push_cast; linear_combination h3nK / 3 - hmK
    rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  have hbcn : b + c + n + 1 - m - t ≠ 0 := by
    have hEq : b + c + n + 1 - m - t =
        ((((2 * (p : ℚ) + (r : ℚ)) / 3 : ℚ) : K) + ((0 : ℚ) : K) * ζ +
          ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 2 + ((2 * (p : ℚ) / 3 : ℚ) : K) * ζ ^ 3) := by
      dsimp only [t, b, c]; push_cast; linear_combination h3nK / 3 - hmK
    rw [hEq]; exact cyclo5_linear_ne_zero (by simp [hpQ_ne])
  exact Hypergeometric.terminatingGeneralized_whipple_seven_six_liu n m t a b c
    ht2 htn ha hb hc h2t hab hac hbc habn hacn hbcn

end Papers.arxiv_2012_13672
