/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Diophantine Equations, Modular Residue Shifts, and Two-Generator Spacing

This module develops the elementary Diophantine arithmetic needed to formalize Zhou and Yang's
structure theorem for $h$-fold sumsets $(hA)^{(t)}$ and its optimality:

1. **Two-variable nonnegative linear Diophantine equations**: solution sets
   `Int.nonnegLinearPairSols`, finiteness for positive coefficients, explicit equivalence with
   natural-number pairs, complete parametric integer classification, existence of at least `t`
   nonnegative integer solutions above the threshold `t * a₁ * a₂ - a₁ - a₂`, exact solution
   count `t - 1` at the threshold, and positivity of the threshold when `2 ≤ a₁` and `2 ≤ a₂`.
2. **Multivariate Bézout and modular residue-shift reduction**: erasing `0` preserves coprimality
   of a finite integer set, Bézout representation for coprime finite families `Fin k → ℤ`, and
   inductive modular residue-system shifting placing the first `k - 1` coefficients into
   `[s * b_{i+1}, (s + 1) * b_{i+1} - 1]`.
3. **Two-generator spacing lemma**: injectivity of coordinate sums `u + v` among solutions to
   `u * n + v * (n + 1) = p`, yielding the sharp upper bound on `p` from bounded-order sums.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2012_12017`.

- `Int.nonnegLinearPairSols`, `Int.nonnegLinearPairSols_def`, `Int.mem_nonnegLinearPairSols`,
  `Int.finite_nonnegLinearPairSols`, `Int.natProdEquivNonnegLinearPairSols`,
  `Int.natProdEquivNonnegLinearPairSols_apply`, `Int.natProdEquivNonnegLinearPairSols_symm_apply`:
  nonnegative integer solution sets of `a₁ * x + a₂ * y = n`, finiteness, and `ℕ × ℕ` bridge.
- `Int.linear_pair_eq_iff_exists_of_gcd_eq_one`, `Int.exists_injective_nonneg_linear_sols`,
  `Int.le_encard_nonnegLinearPairSols_of_gt`, `Int.encard_nonnegLinearPairSols_threshold`,
  `Int.not_le_encard_nonnegLinearPairSols_threshold`,
  `Int.not_exists_injective_nonneg_linear_sols_threshold`, `Int.threshold_pos_of_two_le`,
  `Int.exists_pos_int_lt_encard_nonnegLinearPairSols`: integer parametrization, existence of at
  least `t` nonnegative solutions above `t * a₁ * a₂ - a₁ - a₂`, and exact sharpness at the
  threshold.
- `Int.gcd_erase_zero_eq_one`, `Int.gcd_image_succ_eq_one`,
  `Int.exists_sum_mul_eq_of_gcd_image_eq_one`, `Int.exists_mod_shifted_linear_comb`:
  coprime deletion of zero, multivariate integer Bézout representation, and modular residue-shift
  normalization.
- `Int.le_mul_succ_of_injective_consecutive_sols`: upper bound on `p` from `t` distinct
  nonnegative representations of `p` by `n` and `n + 1` with `u + v ≤ h`.

## Source correspondence

- `main.tex`:
  - Lemma 2.4 (Eq. (2.1), Eq. (2.2), lines 225–262):
    `Int.nonnegLinearPairSols`, `Int.linear_pair_eq_iff_exists_of_gcd_eq_one`,
    `Int.exists_injective_nonneg_linear_sols`, `Int.le_encard_nonnegLinearPairSols_of_gt`,
    `Int.encard_nonnegLinearPairSols_threshold`, `Int.not_le_encard_nonnegLinearPairSols_threshold`,
    `Int.not_exists_injective_nonneg_linear_sols_threshold`, `Int.threshold_pos_of_two_le`,
    `Int.exists_pos_int_lt_encard_nonnegLinearPairSols`.
  - Lemma 2.2 (proof lines 152–165):
    `Int.gcd_erase_zero_eq_one`, `Int.gcd_image_succ_eq_one`,
    `Int.exists_sum_mul_eq_of_gcd_image_eq_one`, `Int.exists_mod_shifted_linear_comb`.
  - Remark 1.1 (proof lines 423–448):
    `Int.le_mul_succ_of_injective_consecutive_sols`.
-/

public section

namespace Papers.arxiv_2012_12017

namespace Int

/-! ### Two-variable nonnegative linear Diophantine equations -/

section NonnegLinearPair

/-- The set of nonnegative integer pairs `(x, y) : ℤ × ℤ` solving `a₁ * x + a₂ * y = n`. -/
@[expose]
def nonnegLinearPairSols (a₁ a₂ n : ℤ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a₁ * p.1 + a₂ * p.2 = n}

/-- Definitional expansion of `Int.nonnegLinearPairSols`. -/
theorem nonnegLinearPairSols_def (a₁ a₂ n : ℤ) :
    nonnegLinearPairSols a₁ a₂ n =
      {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a₁ * p.1 + a₂ * p.2 = n} :=
  rfl

/-- Membership characterization for `Int.nonnegLinearPairSols`. -/
@[simp, grind =]
theorem mem_nonnegLinearPairSols {a₁ a₂ n : ℤ} {p : ℤ × ℤ} :
    p ∈ nonnegLinearPairSols a₁ a₂ n ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a₁ * p.1 + a₂ * p.2 = n :=
  Iff.rfl

/-- When `a₁` and `a₂` are positive, `a₁ * x + a₂ * y = n` has finitely many nonnegative integer
solutions. -/
theorem finite_nonnegLinearPairSols {a₁ a₂ : ℤ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (n : ℤ) :
    (nonnegLinearPairSols a₁ a₂ n).Finite := by
  refine ((Set.finite_Icc 0 n).prod (Set.finite_Icc 0 n)).subset fun p hp ↦ ?_
  rw [mem_nonnegLinearPairSols] at hp
  rcases hp with ⟨hp1, hp2, hsum⟩
  have h1 : p.1 ≤ n := by nlinarith
  have h2 : p.2 ≤ n := by nlinarith
  exact ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩

/-- Equivalence between pairs in `ℕ × ℕ` satisfying `a₁ * p.1 + a₂ * p.2 = n` and
`Int.nonnegLinearPairSols a₁ a₂ n`. -/
@[expose]
def natProdEquivNonnegLinearPairSols (a₁ a₂ n : ℤ) :
    {p : ℕ × ℕ // a₁ * p.1 + a₂ * p.2 = n} ≃ nonnegLinearPairSols a₁ a₂ n where
  toFun p := ⟨((p.1.1 : ℤ), (p.1.2 : ℤ)), by
    rw [mem_nonnegLinearPairSols]
    exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, p.2⟩⟩
  invFun p := ⟨(p.1.1.natAbs, p.1.2.natAbs), by
    have hp := mem_nonnegLinearPairSols.mp p.2
    rw [Int.natAbs_of_nonneg hp.1, Int.natAbs_of_nonneg hp.2.1]
    exact hp.2.2⟩
  left_inv p := Subtype.ext (Prod.ext (Int.natAbs_natCast _) (Int.natAbs_natCast _))
  right_inv p := Subtype.ext <| by
    have hp := mem_nonnegLinearPairSols.mp p.2
    exact Prod.ext (Int.natAbs_of_nonneg hp.1) (Int.natAbs_of_nonneg hp.2.1)

/-- Forward evaluation of `Int.natProdEquivNonnegLinearPairSols`. -/
@[simp]
theorem natProdEquivNonnegLinearPairSols_apply (a₁ a₂ n : ℤ)
    (p : {p : ℕ × ℕ // a₁ * p.1 + a₂ * p.2 = n}) :
    (natProdEquivNonnegLinearPairSols a₁ a₂ n p : ℤ × ℤ) = ((p.1.1 : ℤ), (p.1.2 : ℤ)) :=
  rfl

/-- Inverse evaluation of `Int.natProdEquivNonnegLinearPairSols`. -/
@[simp]
theorem natProdEquivNonnegLinearPairSols_symm_apply (a₁ a₂ n : ℤ)
    (p : nonnegLinearPairSols a₁ a₂ n) :
    ((natProdEquivNonnegLinearPairSols a₁ a₂ n).symm p : ℕ × ℕ) =
      (p.1.1.natAbs, p.1.2.natAbs) :=
  rfl

/-- Complete parametric classification of all integer solutions to `a₁ * x + a₂ * y = n` from a
particular integer solution `(x₀, y₀)` whenever `Int.gcd a₁ a₂ = 1`. -/
theorem linear_pair_eq_iff_exists_of_gcd_eq_one {a₁ a₂ x₀ y₀ n x y : ℤ}
    (hcop : Int.gcd a₁ a₂ = 1) (h₀ : a₁ * x₀ + a₂ * y₀ = n) :
    a₁ * x + a₂ * y = n ↔ ∃ k : ℤ, x = x₀ + k * a₂ ∧ y = y₀ - k * a₁ := by
  constructor
  · intro hxy
    have hdiff : a₁ * (x - x₀) = a₂ * (y₀ - y) := by linarith
    have hdvd : a₂ ∣ x - x₀ := by
      refine Int.dvd_of_dvd_mul_right_of_gcd_one ⟨y₀ - y, hdiff⟩ ?_
      simpa [Int.gcd_comm] using hcop
    rcases eq_or_ne a₂ 0 with ha₂ | ha₂
    · have ha₁_abs : a₁.natAbs = 1 := by simpa [ha₂] using hcop
      have ha₁_sq : a₁ * a₁ = 1 := by
        rcases Int.natAbs_eq a₁ with h1 | h1 <;> rw [h1, ha₁_abs] <;> decide
      have ha₁_ne : a₁ ≠ 0 := by omega
      have hx : x = x₀ := by
        rw [ha₂, zero_mul] at hdiff
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha₁_ne)
      refine ⟨a₁ * (y₀ - y), ?_, ?_⟩
      · simp [hx, ha₂]
      · calc y = y₀ - (a₁ * a₁) * (y₀ - y) := by rw [ha₁_sq, one_mul]; ring
          _ = y₀ - a₁ * (y₀ - y) * a₁ := by ring
    · obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, by linarith, ?_⟩
      have hmul : a₂ * (y₀ - y) = a₂ * (k * a₁) := by
        calc a₂ * (y₀ - y) = a₁ * (x - x₀) := hdiff.symm
          _ = a₁ * (a₂ * k) := by rw [hk]
          _ = a₂ * (k * a₁) := by ring
      have hy : y₀ - y = k * a₁ := mul_left_cancel₀ ha₂ hmul
      linarith
  · rintro ⟨k, rfl, rfl⟩
    calc a₁ * (x₀ + k * a₂) + a₂ * (y₀ - k * a₁)
        = a₁ * x₀ + a₂ * y₀ := by ring
      _ = n := h₀

private lemma exists_pair_mul_eq_of_gcd_eq_one {a₁ a₂ : ℤ} (hcop : Int.gcd a₁ a₂ = 1) (n : ℤ) :
    ∃ x₀ y₀ : ℤ, a₁ * x₀ + a₂ * y₀ = n := by
  refine ⟨n * Int.gcdA a₁ a₂, n * Int.gcdB a₁ a₂, ?_⟩
  have hbez := Int.gcd_eq_gcd_ab a₁ a₂
  rw [hcop, Nat.cast_one] at hbez
  calc a₁ * (n * Int.gcdA a₁ a₂) + a₂ * (n * Int.gcdB a₁ a₂)
      = n * (a₁ * Int.gcdA a₁ a₂ + a₂ * Int.gcdB a₁ a₂) := by ring
    _ = n * 1 := by rw [← hbez]
    _ = n := mul_one n

/-- If `a₁, a₂ > 0` with `Int.gcd a₁ a₂ = 1` and `t * a₁ * a₂ - a₁ - a₂ < n`, then there exist at
least `t` distinct nonnegative integer pairs `(u, v) : ℕ × ℕ` solving `a₁ * u + a₂ * v = n`. -/
theorem exists_injective_nonneg_linear_sols {a₁ a₂ n : ℤ} {t : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcop : Int.gcd a₁ a₂ = 1)
    (hgt : (t : ℤ) * a₁ * a₂ - a₁ - a₂ < n) :
    ∃ uv : Fin t → ℕ × ℕ,
      Function.Injective uv ∧ ∀ i : Fin t, a₁ * (uv i).1 + a₂ * (uv i).2 = n := by
  obtain ⟨x₀, y₀, h₀⟩ := exists_pair_mul_eq_of_gcd_eq_one hcop n
  let k₀ : ℤ := (-1 - x₀) / a₂ + 1
  have hk₀_low : 0 ≤ x₀ + k₀ * a₂ := by
    have hdiv : a₂ * ((-1 - x₀) / a₂) + (-1 - x₀) % a₂ = -1 - x₀ :=
      Int.mul_ediv_add_emod (-1 - x₀) a₂
    have hrem : (-1 - x₀) % a₂ < a₂ := Int.emod_lt_of_pos (-1 - x₀) ha₂
    dsimp only [k₀]
    nlinarith
  have hk₀_high : a₂ * k₀ ≤ -1 - x₀ + a₂ := by
    have hdiv : a₂ * ((-1 - x₀) / a₂) + (-1 - x₀) % a₂ = -1 - x₀ :=
      Int.mul_ediv_add_emod (-1 - x₀) a₂
    have hrem : 0 ≤ (-1 - x₀) % a₂ := Int.emod_nonneg (-1 - x₀) ha₂.ne'
    dsimp only [k₀]
    nlinarith
  let xFn : Fin t → ℤ := fun i ↦ x₀ + (k₀ + i.1) * a₂
  let yFn : Fin t → ℤ := fun i ↦ y₀ - (k₀ + i.1) * a₁
  have hx_nonneg (i : Fin t) : 0 ≤ xFn i := by
    have hi : (0 : ℤ) ≤ i.1 := Int.natCast_nonneg i.1
    have : 0 ≤ (i.1 : ℤ) * a₂ := mul_nonneg hi ha₂.le
    dsimp only [xFn]
    linarith
  have hy_nonneg (i : Fin t) : 0 ≤ yFn i := by
    have hi_le : (i.1 : ℤ) ≤ (t : ℤ) - 1 := by
      have : i.1 + 1 ≤ t := i.isLt
      omega
    have ha₂_step : a₂ * (k₀ + i.1) ≤ -1 - x₀ + (t : ℤ) * a₂ := by
      have : a₂ * (i.1 : ℤ) ≤ a₂ * ((t : ℤ) - 1) := mul_le_mul_of_nonneg_left hi_le ha₂.le
      linarith
    have ha₁a₂_step : a₁ * a₂ * (k₀ + i.1) ≤ -a₁ - a₁ * x₀ + (t : ℤ) * a₁ * a₂ := by
      have hmul := mul_le_mul_of_nonneg_left ha₂_step ha₁.le
      linarith
    have hmul_lt : a₂ * ((k₀ + i.1) * a₁) < a₂ * (y₀ + 1) := by
      nlinarith
    have hy_lt : (k₀ + i.1) * a₁ < y₀ + 1 := lt_of_mul_lt_mul_of_nonneg_left hmul_lt ha₂.le
    dsimp only [yFn]
    omega
  refine ⟨fun i ↦ ((xFn i).natAbs, (yFn i).natAbs), ?_, fun i ↦ ?_⟩
  · intro i j hij
    have hfst := congrArg Prod.fst hij
    dsimp only at hfst
    have hcast : ((xFn i).natAbs : ℤ) = ((xFn j).natAbs : ℤ) := congrArg Int.ofNat hfst
    rw [Int.natAbs_of_nonneg (hx_nonneg i), Int.natAbs_of_nonneg (hx_nonneg j)] at hcast
    have hmul : (i.1 : ℤ) * a₂ = (j.1 : ℤ) * a₂ := by
      dsimp only [xFn] at hcast
      linarith
    have hval : (i.1 : ℤ) = (j.1 : ℤ) := mul_right_cancel₀ ha₂.ne' hmul
    exact Fin.ext (Int.ofNat.inj hval)
  · rw [Int.natAbs_of_nonneg (hx_nonneg i), Int.natAbs_of_nonneg (hy_nonneg i)]
    dsimp only [xFn, yFn]
    linarith

/-- If `a₁, a₂ > 0` with `Int.gcd a₁ a₂ = 1` and `t * a₁ * a₂ - a₁ - a₂ < n`, then
`Int.nonnegLinearPairSols a₁ a₂ n` has cardinality at least `t`. -/
theorem le_encard_nonnegLinearPairSols_of_gt {a₁ a₂ n : ℤ} {t : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcop : Int.gcd a₁ a₂ = 1)
    (hgt : (t : ℤ) * a₁ * a₂ - a₁ - a₂ < n) :
    (t : ℕ∞) ≤ (nonnegLinearPairSols a₁ a₂ n).encard := by
  obtain ⟨uv, hinj, huv⟩ := exists_injective_nonneg_linear_sols ha₁ ha₂ hcop hgt
  let f : Fin t → nonnegLinearPairSols a₁ a₂ n :=
    fun i ↦ natProdEquivNonnegLinearPairSols a₁ a₂ n ⟨uv i, huv i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hsub := (natProdEquivNonnegLinearPairSols a₁ a₂ n).injective hij
    exact hinj (congrArg Subtype.val hsub)
  rw [← ENat.card_coe_set_eq]
  have hle := ENat.card_le_card_of_injective hf_inj
  rwa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle

/-- Exact count at the threshold: when `a₁, a₂ > 0`, `Int.gcd a₁ a₂ = 1`, and `0 < t`, the
equation `a₁ * x + a₂ * y = t * a₁ * a₂ - a₁ - a₂` has precisely `t - 1` nonnegative integer
solutions. -/
theorem encard_nonnegLinearPairSols_threshold {a₁ a₂ : ℤ} {t : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcop : Int.gcd a₁ a₂ = 1) (ht : 0 < t) :
    (nonnegLinearPairSols a₁ a₂ ((t : ℤ) * a₁ * a₂ - a₁ - a₂)).encard =
      ((t - 1 : ℕ) : ℕ∞) := by
  let l : ℤ := (t : ℤ) * a₁ * a₂ - a₁ - a₂
  have h₀ : a₁ * ((t : ℤ) * a₂ - 1) + a₂ * (-1) = l := by
    dsimp only [l]
    ring
  let equivFin : Fin (t - 1) ≃ nonnegLinearPairSols a₁ a₂ l :=
    { toFun := fun k ↦
        ⟨((t : ℤ) * a₂ - 1 - ((k.1 : ℤ) + 1) * a₂, -1 + ((k.1 : ℤ) + 1) * a₁), by
          rw [mem_nonnegLinearPairSols]
          have hkt : k.1 + 1 < t :=
            Nat.lt_of_lt_of_eq (Nat.add_lt_add_right k.isLt 1) (Nat.sub_add_cancel ht)
          have hk_le : (k.1 : ℤ) + 1 ≤ (t : ℤ) - 1 := by omega
          have hx : 0 ≤ (t : ℤ) * a₂ - 1 - ((k.1 : ℤ) + 1) * a₂ := by
            have hmul : ((k.1 : ℤ) + 1) * a₂ ≤ ((t : ℤ) - 1) * a₂ :=
              mul_le_mul_of_nonneg_right hk_le ha₂.le
            nlinarith
          have hy : 0 ≤ -1 + ((k.1 : ℤ) + 1) * a₁ := by
            have h1 : (1 : ℤ) ≤ (k.1 : ℤ) + 1 := by omega
            have hmul : 1 * a₁ ≤ ((k.1 : ℤ) + 1) * a₁ :=
              mul_le_mul_of_nonneg_right h1 ha₁.le
            linarith
          exact ⟨hx, hy, by dsimp only [l]; ring⟩⟩
      invFun := fun p ↦
        ⟨((p.1.2 + 1) / a₁ - 1).natAbs, by
          have hp := mem_nonnegLinearPairSols.mp p.2
          obtain ⟨k, hk1, hk2⟩ := (linear_pair_eq_iff_exists_of_gcd_eq_one hcop h₀).mp hp.2.2
          have hnegk : -k * a₁ = p.1.2 + 1 := by linarith
          have hdiv : (p.1.2 + 1) / a₁ = -k := by
            rw [← hnegk, Int.mul_ediv_cancel _ ha₁.ne']
          have hnegk_pos : 0 < -k := by
            have : 0 < -k * a₁ := by linarith [hp.2.1]
            exact pos_of_mul_pos_left this ha₁.le
          have hnegk_lt : -k < t := by
            have hmul : -k * a₂ ≤ (t : ℤ) * a₂ - 1 := by linarith [hp.1]
            have : -k * a₂ < (t : ℤ) * a₂ := by linarith
            exact lt_of_mul_lt_mul_right this ha₂.le
          have hm1 : 0 ≤ -k - 1 := by omega
          have hm_lt : ((-k - 1).natAbs : ℤ) < (t - 1 : ℕ) := by
            rw [Int.natAbs_of_nonneg hm1]
            omega
          rw [hdiv]
          exact Int.ofNat_lt.mp hm_lt⟩
      left_inv := fun k ↦ by
        ext
        have hmul : (-1 + ((k.1 : ℤ) + 1) * a₁ + 1) / a₁ = (k.1 : ℤ) + 1 := by
          have : -1 + ((k.1 : ℤ) + 1) * a₁ + 1 = ((k.1 : ℤ) + 1) * a₁ := by ring
          rw [this, Int.mul_ediv_cancel _ ha₁.ne']
        dsimp only
        rw [hmul]
        simp
      right_inv := fun p ↦ by
        apply Subtype.ext
        have hp := mem_nonnegLinearPairSols.mp p.2
        obtain ⟨k, hk1, hk2⟩ := (linear_pair_eq_iff_exists_of_gcd_eq_one hcop h₀).mp hp.2.2
        have hnegk : -k * a₁ = p.1.2 + 1 := by linarith
        have hdiv : (p.1.2 + 1) / a₁ = -k := by
          rw [← hnegk, Int.mul_ediv_cancel _ ha₁.ne']
        have hnegk_pos : 0 < -k := by
          have : 0 < -k * a₁ := by linarith [hp.2.1]
          exact pos_of_mul_pos_left this ha₁.le
        have hm1 : 0 ≤ -k - 1 := by omega
        have hcast : (((((p.1.2 + 1) / a₁ - 1).natAbs : ℕ) : ℤ) + 1) = -k := by
          rw [hdiv, Int.natAbs_of_nonneg hm1]
          ring
        dsimp only
        rw [hcast]
        exact Prod.ext (by linarith) (by linarith) }
  have hcard : (nonnegLinearPairSols a₁ a₂ l).encard = ENat.card (Fin (t - 1)) := by
    rw [← ENat.card_coe_set_eq]
    exact (ENat.card_congr equivFin).symm
  rwa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hcard

/-- Sharpness at the threshold: when `a₁, a₂ > 0`, `Int.gcd a₁ a₂ = 1`, and `0 < t`, the
threshold `t * a₁ * a₂ - a₁ - a₂` does not have `t` nonnegative integer solutions. -/
theorem not_le_encard_nonnegLinearPairSols_threshold {a₁ a₂ : ℤ} {t : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcop : Int.gcd a₁ a₂ = 1) (ht : 0 < t) :
    ¬ (t : ℕ∞) ≤ (nonnegLinearPairSols a₁ a₂ ((t : ℤ) * a₁ * a₂ - a₁ - a₂)).encard := by
  rw [encard_nonnegLinearPairSols_threshold ha₁ ha₂ hcop ht, Nat.cast_le]
  omega

/-- Equivalent injective-family formulation of sharpness at the threshold
`t * a₁ * a₂ - a₁ - a₂`. -/
theorem not_exists_injective_nonneg_linear_sols_threshold {a₁ a₂ : ℤ} {t : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcop : Int.gcd a₁ a₂ = 1) (ht : 0 < t) :
    ¬ ∃ uv : Fin t → ℕ × ℕ,
      Function.Injective uv ∧
        ∀ i : Fin t, a₁ * (uv i).1 + a₂ * (uv i).2 = (t : ℤ) * a₁ * a₂ - a₁ - a₂ := by
  rintro ⟨uv, hinj, huv⟩
  apply not_le_encard_nonnegLinearPairSols_threshold ha₁ ha₂ hcop ht
  let f : Fin t → nonnegLinearPairSols a₁ a₂ ((t : ℤ) * a₁ * a₂ - a₁ - a₂) :=
    fun i ↦ natProdEquivNonnegLinearPairSols a₁ a₂ _ ⟨uv i, huv i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact hinj (congrArg Subtype.val ((natProdEquivNonnegLinearPairSols a₁ a₂ _).injective hij))
  rw [← ENat.card_coe_set_eq]
  have hle := ENat.card_le_card_of_injective hf_inj
  rwa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle

/-- Positivity of the threshold `t * a₁ * a₂ - a₁ - a₂` whenever `2 ≤ a₁`, `2 ≤ a₂`,
`Int.gcd a₁ a₂ = 1`, and `0 < t`. -/
theorem threshold_pos_of_two_le {a₁ a₂ : ℤ} {t : ℕ}
    (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (hcop : Int.gcd a₁ a₂ = 1) (ht : 0 < t) :
    0 < (t : ℤ) * a₁ * a₂ - a₁ - a₂ := by
  have hne : a₁ ≠ a₂ := by
    rintro rfl
    have h1 : a₁.natAbs = 1 := by simpa using hcop
    omega
  have hbase : 0 < a₁ * a₂ - a₁ - a₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have ht1 : (1 : ℤ) ≤ t := Int.ofNat_le.mpr ht
  nlinarith

/-- When `2 ≤ a₁`, `2 ≤ a₂`, `Int.gcd a₁ a₂ = 1`, and `0 < t`, there exists a positive integer
`n ≤ t * a₁ * a₂ - a₁ - a₂` with strictly fewer than `t` nonnegative integer solutions to
`a₁ * x + a₂ * y = n`. -/
theorem exists_pos_int_lt_encard_nonnegLinearPairSols {a₁ a₂ : ℤ} {t : ℕ}
    (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (hcop : Int.gcd a₁ a₂ = 1) (ht : 0 < t) :
    ∃ n : ℤ, 0 < n ∧ n ≤ (t : ℤ) * a₁ * a₂ - a₁ - a₂ ∧
      (nonnegLinearPairSols a₁ a₂ n).encard < (t : ℕ∞) := by
  refine ⟨(t : ℤ) * a₁ * a₂ - a₁ - a₂, threshold_pos_of_two_le ha₁ ha₂ hcop ht, le_rfl, ?_⟩
  rw [encard_nonnegLinearPairSols_threshold (by omega) (by omega) hcop ht, Nat.cast_lt]
  exact Nat.sub_lt ht Nat.zero_lt_one

end NonnegLinearPair

/-! ### Multivariate Bézout and modular residue-shift lemma -/

section MultivariateBezout

/-- Erasing `0` from a finite set of integers of gcd `1` preserves gcd `1`. -/
theorem gcd_erase_zero_eq_one {A : Finset ℤ} (hgcd : A.gcd id = 1) :
    (A.erase 0).gcd id = 1 := by
  have hfilt : {x ∈ A | id x ≠ 0} = A.erase 0 := by
    ext x
    simp [Finset.mem_erase, and_comm]
  have h := Finset.gcd_eq_gcd_filter_ne_zero (s := A) (f := id)
  rw [hfilt] at h
  exact h.symm.trans hgcd

/-- If `a : Fin (k + 1) → ℤ` is strictly monotone with `a 0 = 0` and
`(Finset.univ.image a).gcd id = 1`, then the positive part `i ↦ a i.succ` also has gcd `1`. -/
theorem gcd_image_succ_eq_one {k : ℕ} {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) :
    (Finset.univ.image fun i : Fin k ↦ a i.succ).gcd id = 1 := by
  have himg : (Finset.univ.image fun i : Fin k ↦ a i.succ) = (Finset.univ.image a).erase 0 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨i, rfl⟩
      have hpos : 0 < a i.succ := ha₀ ▸ ha (Fin.succ_pos i)
      exact ⟨hpos.ne', i.succ, rfl⟩
    · rintro ⟨hx0, j, rfl⟩
      cases j using Fin.cases with
      | zero => exact (hx0 ha₀).elim
      | succ i => exact ⟨i, rfl⟩
  rw [himg]
  exact gcd_erase_zero_eq_one hgcd

private lemma exists_sum_mul_eq_finset_gcd {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * f i = s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨c, hc⟩ := ih
    let A := Int.gcdA (f a) (s.gcd f)
    let B := Int.gcdB (f a) (s.gcd f)
    refine ⟨fun i ↦ if i = a then A else B * c i, ?_⟩
    rw [Finset.sum_insert has]
    simp only [↓reduceIte]
    have hsum : ∑ i ∈ s, (if i = a then A else B * c i) * f i = B * ∑ i ∈ s, c i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ has (h ▸ hi)
      simp only [hne, ↓reduceIte]
      ring
    rw [hsum, hc, Finset.gcd_insert, ← Int.coe_gcd]
    have hbez := Int.gcd_eq_gcd_ab (f a) (s.gcd f)
    dsimp only [A, B]
    linarith

/-- Multivariate Bézout identity: if `b : Fin k → ℤ` has gcd `1`, every integer `n` is a
`ℤ`-linear combination `∑ i, x i * b i = n`. -/
theorem exists_sum_mul_eq_of_gcd_image_eq_one {k : ℕ} {b : Fin k → ℤ}
    (hgcd : (Finset.univ.image b).gcd id = 1) (n : ℤ) :
    ∃ x : Fin k → ℤ, ∑ i : Fin k, x i * b i = n := by
  have hgcd' : Finset.univ.gcd b = 1 := by
    simpa [Finset.gcd_eq_gcd_image] using hgcd
  obtain ⟨c, hc⟩ := exists_sum_mul_eq_finset_gcd Finset.univ b
  rw [hgcd'] at hc
  refine ⟨fun i ↦ n * c i, ?_⟩
  calc ∑ i : Fin k, (n * c i) * b i
      = n * ∑ i : Fin k, c i * b i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = n * 1 := by rw [hc]
    _ = n := mul_one n

private lemma exists_mod_shifted_prefix {k : ℕ} {b : Fin k → ℤ} (hb : ∀ i, 0 < b i)
    {n : ℤ} {s : ℕ} (hx₀ : ∃ x : Fin k → ℤ, ∑ i : Fin k, x i * b i = n) :
    ∀ j : ℕ, ∃ x : Fin k → ℤ, (∑ i : Fin k, x i * b i = n) ∧
      ∀ (i : Fin k) (hi : i.1 + 1 < k), i.1 < j →
        (s : ℤ) * b ⟨i.1 + 1, hi⟩ ≤ x i ∧
          x i ≤ ((s + 1 : ℕ) : ℤ) * b ⟨i.1 + 1, hi⟩ - 1 := by
  intro j
  induction j with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hx₀
    exact ⟨x₀, hx₀, fun i _ hi0 ↦ (Nat.not_lt_zero i.1 hi0).elim⟩
  | succ j ih =>
    obtain ⟨y, hy_sum, hy_bd⟩ := ih
    by_cases hj1 : j + 1 < k
    · have hj : j < k := Nat.lt_of_succ_lt hj1
      let i₀ : Fin k := ⟨j, hj⟩
      let i₁ : Fin k := ⟨j + 1, hj1⟩
      have hi_ne : i₀ ≠ i₁ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [i₀, i₁] at hv
        omega
      let M : ℤ := b i₁
      have hM_pos : 0 < M := hb i₁
      let q : ℤ := (y i₀ - (s : ℤ) * M) / M
      let r : ℤ := (y i₀ - (s : ℤ) * M) % M
      have hdiv : M * q + r = y i₀ - (s : ℤ) * M := Int.mul_ediv_add_emod _ _
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hM_pos.ne'
      have hr_lt : r < M := Int.emod_lt_of_pos _ hM_pos
      let y' : Fin k → ℤ :=
        fun i ↦ y i + (if i = i₀ then -(q * b i₁) else 0) + (if i = i₁ then q * b i₀ else 0)
      refine ⟨y', ?_, fun i hi hij ↦ ?_⟩
      · calc ∑ i : Fin k, y' i * b i
            = ∑ i : Fin k, (y i * b i + (if i = i₀ then -(q * b i₁) * b i else 0) +
                (if i = i₁ then (q * b i₀) * b i else 0)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [y']
              split_ifs <;> ring
          _ = (∑ i : Fin k, y i * b i) +
                (∑ i : Fin k, (if i = i₀ then -(q * b i₁) * b i else 0)) +
                (∑ i : Fin k, (if i = i₁ then (q * b i₀) * b i else 0)) := by
              simp only [Finset.sum_add_distrib]
          _ = n + (-(q * b i₁) * b i₀) + (q * b i₀) * b i₁ := by
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hy_sum]
          _ = n := by ring
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hij' | hij_eq
        · have hne0 : i ≠ i₀ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hij'
          have hne1 : i ≠ i₁ := fun h ↦ by subst h; dsimp only [i₁] at hij'; omega
          have hy'_eq : y' i = y i := by simp [y', hne0, hne1]
          rw [hy'_eq]
          exact hy_bd i hi hij'
        · have hi0_eq : i = i₀ := Fin.ext hij_eq
          have hi1_eq : (⟨i.1 + 1, hi⟩ : Fin k) = i₁ := Fin.ext (by simp [hij_eq, i₁])
          have hy'_eq : y' i = (s : ℤ) * M + r := by
            rw [hi0_eq]
            dsimp only [y']
            simp only [↓reduceIte, hi_ne, add_zero]
            dsimp only [M] at hdiv ⊢
            linarith
          rw [hi1_eq, hy'_eq]
          refine ⟨by dsimp only [M]; linarith, ?_⟩
          rw [Nat.cast_succ, add_mul, one_mul]
          dsimp only [M] at hr_lt ⊢
          linarith
    · refine ⟨y, hy_sum, fun i hi hij ↦ hy_bd i hi ?_⟩
      by_contra hnot
      have hij_eq : i.1 = j := by omega
      exact hj1 (hij_eq ▸ hi)

/-- Modular residue-shift reduction: given positive integers `b : Fin k → ℤ` of gcd `1`, any
integer `n`, and a shift `s : ℕ`, there exists an integer solution `∑ i, x i * b i = n` with
`s * b_{i+1} ≤ x i ≤ (s + 1) * b_{i+1} - 1` for all `i + 1 < k`. -/
theorem exists_mod_shifted_linear_comb {k : ℕ} {b : Fin k → ℤ}
    (hb : ∀ i, 0 < b i) (hgcd : (Finset.univ.image b).gcd id = 1) (n : ℤ) (s : ℕ) :
    ∃ x : Fin k → ℤ,
      (∑ i : Fin k, x i * b i = n) ∧
        ∀ (i : Fin k) (hi : i.1 + 1 < k),
          (s : ℤ) * b ⟨i.1 + 1, hi⟩ ≤ x i ∧
            x i ≤ ((s + 1 : ℕ) : ℤ) * b ⟨i.1 + 1, hi⟩ - 1 := by
  obtain ⟨x, hx_sum, hx_bd⟩ :=
    exists_mod_shifted_prefix hb (exists_sum_mul_eq_of_gcd_image_eq_one hgcd n) (s := s) k
  exact ⟨x, hx_sum, fun i hi ↦ hx_bd i hi i.isLt⟩

end MultivariateBezout

/-! ### Two-generator spacing lemma -/

section TwoGenSpacing

/-- Given `t > 0` distinct pairs `(u_i, v_i) : ℕ × ℕ` with `u_i + v_i ≤ h` and
`u_i * n + v_i * (n + 1) = p`, the sums `u_i + v_i` are pairwise distinct, so `t - 1 ≤ h`,
`0 ≤ p`, and `p ≤ (h - (t - 1)) * (n + 1)`. -/
theorem le_mul_succ_of_injective_consecutive_sols {n t h : ℕ} (ht : 0 < t) {p : ℤ}
    {uv : Fin t → ℕ × ℕ} (hinj : Function.Injective uv)
    (huv : ∀ i : Fin t,
      (uv i).1 + (uv i).2 ≤ h ∧ ((uv i).1 : ℤ) * n + ((uv i).2 : ℤ) * (n + 1) = p) :
    t - 1 ≤ h ∧ 0 ≤ p ∧ p ≤ ((h - (t - 1) : ℕ) : ℤ) * (n + 1) := by
  let s : Fin t → ℕ := fun i ↦ (uv i).1 + (uv i).2
  have hs_inj : Function.Injective s := by
    intro i j hij
    have hp_i := (huv i).2
    have hp_j := (huv j).2
    have hsum_z : ((uv i).1 : ℤ) + (uv i).2 = ((uv j).1 : ℤ) + (uv j).2 := by
      exact_mod_cast hij
    have hv : ((uv i).2 : ℤ) = ((uv j).2 : ℤ) := by
      have hi' : ((uv i).1 : ℤ) * n + ((uv i).2 : ℤ) * (n + 1) =
          (((uv i).1 : ℤ) + (uv i).2) * n + (uv i).2 := by ring
      have hj' : ((uv j).1 : ℤ) * n + ((uv j).2 : ℤ) * (n + 1) =
          (((uv j).1 : ℤ) + (uv j).2) * n + (uv j).2 := by ring
      rw [hsum_z] at hi'
      linarith
    have hu : ((uv i).1 : ℤ) = ((uv j).1 : ℤ) := by linarith
    exact hinj (Prod.ext (Int.ofNat.inj hu) (Int.ofNat.inj hv))
  let S : Finset ℕ := Finset.univ.image s
  have hS_ne : S.Nonempty := by
    have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    exact Finset.univ_nonempty.image s
  let m : ℕ := S.min' hS_ne
  let M : ℕ := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
  have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
  have hm_le_M : m ≤ M := Finset.min'_le S M hM_mem
  have hS_sub : S ⊆ Finset.Icc m M := fun x hx ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  have hS_card : S.card = t := by
    rw [Finset.card_image_of_injective Finset.univ hs_inj, Finset.card_fin]
  have ht_le_card : t ≤ M + 1 - m := by
    have hc := Finset.card_le_card hS_sub
    rw [hS_card, Nat.card_Icc] at hc
    exact hc
  obtain ⟨iM, _, hiM⟩ := Finset.mem_image.mp hM_mem
  have hM_le_h : M ≤ h := hiM ▸ (huv iM).1
  have hmt_le_h : m + (t - 1) ≤ h := by omega
  have ht_sub_le_h : t - 1 ≤ h := by omega
  have hm_le_hsub : m ≤ h - (t - 1) := by omega
  obtain ⟨im, _, him⟩ := Finset.mem_image.mp hm_mem
  have hp_eq := (huv im).2
  have hp_nonneg : 0 ≤ p := by
    rw [← hp_eq]
    positivity
  have hp_le : p ≤ ((h - (t - 1) : ℕ) : ℤ) * (n + 1) := by
    have hm_z : ((uv im).1 : ℤ) + (uv im).2 ≤ ((h - (t - 1) : ℕ) : ℤ) := by
      have : s im ≤ h - (t - 1) := him.symm ▸ hm_le_hsub
      exact_mod_cast this
    have hn_le : (n : ℤ) ≤ (n : ℤ) + 1 := by omega
    have hu_nonneg : (0 : ℤ) ≤ (uv im).1 := Int.natCast_nonneg _
    have hn1_nonneg : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
    calc p = ((uv im).1 : ℤ) * n + ((uv im).2 : ℤ) * (n + 1) := hp_eq.symm
      _ ≤ ((uv im).1 : ℤ) * (n + 1) + ((uv im).2 : ℤ) * (n + 1) := by
          gcongr
      _ = (((uv im).1 : ℤ) + (uv im).2) * (n + 1) := by ring
      _ ≤ ((h - (t - 1) : ℕ) : ℤ) * (n + 1) := by
          gcongr
  exact ⟨ht_sub_le_h, hp_nonneg, hp_le⟩

end TwoGenSpacing

end Int

end Papers.arxiv_2012_12017
