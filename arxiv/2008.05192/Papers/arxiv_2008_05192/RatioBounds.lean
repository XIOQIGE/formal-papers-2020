module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Rosenfeld, "Lower-bounds on the
   growth of power-free languages over large alphabets", arXiv:2008.05192 (v1),
   https://arxiv.org/abs/2008.05192. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FractionalPower

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Threshold Order, Conjectural Asymptotics, and Step-Ratio Lower Bounds

This module formalizes the introductory threshold ordering, conjectural consequences of Shur's
conjecture, and inductive word-count step-ratio lower bounds for fractional-power-free languages,
all proved under standard Lean axioms:

1. **Extended power thresholds and growth monotonicity**:
   `PowerThreshold` adjoins infinitesimal successors `x^+` (`PowerThreshold.plus x`) immediately
   above each real `x` (`PowerThreshold.exact x`), equipped with a `LinearOrder` and extended
   growth rate `alphaExt k : PowerThreshold → ℝ`. Contrary to the source remark that `alphaExt k` is
   decreasing, `alphaExt k` is monotone (`alphaExt_monotone`), since larger thresholds forbid fewer
   patterns.
2. **Consequences of Shur's conjecture**:
   Assuming `Language.ShurPowerFreeGrowthConjecture`, we deduce the `small variation` and
   `big jump` asymptotic relations (`small_variation_of_shurConjecture`,
   `big_jump_of_shurConjecture`).
3. **Inductive step-ratio lower bounds for `(n / (n - 1))`-free and `(n / (n - 1))^+`-free words**:
   For `1 < n` and `x > 1` satisfying the quadratic inequality from the suffix counting argument
   (which automatically forces `n < k`, proved in `lt_of_first_quad_ineq` and
   `lt_of_second_quad_ineq`), every length step increases the language cardinality by a factor of
   at least `x` (`countOfLength_powerFree_succ_ge`, `lowboundlemma`, `lowboundlemma_Icc`, and
   `countOfLength_strictPowerFree_succ_ge`, `lowboundlemma2`, `lowboundlemma2_Icc`), yielding
   explicit Fekete growth lower bounds (`le_powerFreeGrowthRate_of_quad`,
   `le_strictPowerFreeGrowthRate_of_quad`).
4. **Counterexample to antitonicity**:
   On a 6-letter alphabet, `alphaExt 6 (exact (6 / 5)) ≤ 1` whereas
   `2 ≤ alphaExt 6 (exact (3 / 2))`, refuting antitonicity (`not_antitone_alphaExt_six`,
   `not_strictAnti_alphaExt_six`).

## Main declarations

- `PowerThreshold`, `exact_lt_plus_iff`, `plus_lt_exact_iff`, `exact_lt_exact_iff`,
  `plus_lt_plus_iff`, `exact_lt_plus_self`.
- `alphaExt`, `alphaExt_def`, `alphaExt_exact`, `alphaExt_plus`, `alphaExt_monotone`.
- `small_variation_of_shurConjecture`, `big_jump_of_shurConjecture`.
- `lt_of_first_quad_ineq`, `countOfLength_powerFree_succ_ge`, `lowboundlemma`, `lowboundlemma_Icc`,
  `le_powerFreeGrowthRate_of_quad`.
- `alphaExt_six_six_fifths_le_one`, `two_le_alphaExt_six_three_halves`,
  `not_antitone_alphaExt_six`, `not_strictAnti_alphaExt_six`.
- `lt_of_second_quad_ineq`, `countOfLength_strictPowerFree_succ_ge`, `lowboundlemma2`,
  `lowboundlemma2_Icc`, `le_strictPowerFreeGrowthRate_of_quad`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.05192v1`):
- Section 1 (extended threshold ordering and monotonicity, lines 79–84) — `PowerThreshold`,
  `alphaExt`, `alphaExt_monotone`.
- Section 1 (eqs. `(3)`–`(4)`, lines 85–90) — `small_variation_of_shurConjecture`,
  `big_jump_of_shurConjecture`.
- Section 2.1 (Lemma 1 and proof eq. `(7)`) — `countOfLength_powerFree_succ_ge`,
  `lowboundlemma`, `lowboundlemma_Icc`, `le_powerFreeGrowthRate_of_quad`.
- Section 2.2 (Lemma 3 and proof eq. `(9)`) — `countOfLength_strictPowerFree_succ_ge`,
  `lowboundlemma2`, `lowboundlemma2_Icc`, `le_strictPowerFreeGrowthRate_of_quad`.

## Formalization notes

- Section 1 (`main.tex` line 84, `arXiv:2008.05192v1`) states that `α(k, x)` is a decreasing
  function of `x` under the extended order on `PowerThreshold`. In fact `alphaExt k` is
  monotone (`alphaExt_monotone`), and at `k = 6` we have `alphaExt 6 (exact (6 / 5)) ≤ 1 < 2 ≤
  alphaExt 6 (exact (3 / 2))` (`not_antitone_alphaExt_six`, `not_strictAnti_alphaExt_six`).
-/

@[expose] public section

open Filter

namespace Papers.arxiv_2008_05192

/-! ### 1. Extended Threshold Order and Monotonicity of `alphaExt` -/

section ExtendedOrder

/-- Extended fractional-power thresholds adjoining an infinitesimal successor `x^+` (`plus x`)
immediately above each real number `x` (`exact x`). -/
inductive PowerThreshold : Type
  | exact (val : ℝ)
  | plus (val : ℝ)

namespace PowerThreshold

@[instance_reducible] noncomputable instance instDecidableEq : DecidableEq PowerThreshold :=
  fun a b ↦ match a, b with
  | exact x, exact y => decidable_of_iff (x = y) ⟨congrArg exact, exact.inj⟩
  | exact _, plus _ => isFalse (fun h ↦ by cases h)
  | plus _, exact _ => isFalse (fun h ↦ by cases h)
  | plus x, plus y => decidable_of_iff (x = y) ⟨congrArg plus, plus.inj⟩

/-- Underlying real value of an extended threshold (`x` for both `exact x` and `plus x^+`). -/
def val : PowerThreshold → ℝ
  | exact x => x
  | plus x => x

@[simp, grind =] lemma val_exact (x : ℝ) : (exact x).val = x := rfl
@[simp, grind =] lemma val_plus (x : ℝ) : (plus x).val = x := rfl

lemma exact_injective : Function.Injective exact := fun _ _ h ↦ exact.inj h
lemma plus_injective : Function.Injective plus := fun _ _ h ↦ plus.inj h
lemma exact_inj_iff {x y : ℝ} : exact x = exact y ↔ x = y := ⟨exact.inj, congrArg exact⟩
lemma plus_inj_iff {x y : ℝ} : plus x = plus y ↔ x = y := ⟨plus.inj, congrArg plus⟩
lemma exact_ne_plus (x y : ℝ) : exact x ≠ plus y := fun h ↦ by cases h
lemma plus_ne_exact (x y : ℝ) : plus x ≠ exact y := fun h ↦ by cases h

/-- Non-strict order relation on `PowerThreshold` matching `(ℝ ×ₗ Bool)` with `false < true`. -/
def le : PowerThreshold → PowerThreshold → Prop
  | exact x, exact y => x ≤ y
  | exact x, plus y => x ≤ y
  | plus x, exact y => x < y
  | plus x, plus y => x ≤ y

/-- Strict order relation on `PowerThreshold` placing `plus x` immediately after `exact x`. -/
def lt : PowerThreshold → PowerThreshold → Prop
  | exact x, exact y => x < y
  | exact x, plus y => x ≤ y
  | plus x, exact y => x < y
  | plus x, plus y => x < y

/-- Decidability of `PowerThreshold.le` inherited from `ℝ`. -/
@[instance_reducible] noncomputable def decidableLE : DecidableRel PowerThreshold.le
  | exact x, exact y => inferInstanceAs (Decidable (x ≤ y))
  | exact x, plus y => inferInstanceAs (Decidable (x ≤ y))
  | plus x, exact y => inferInstanceAs (Decidable (x < y))
  | plus x, plus y => inferInstanceAs (Decidable (x ≤ y))

/-- Decidability of `PowerThreshold.lt` inherited from `ℝ`. -/
@[instance_reducible] noncomputable def decidableLT : DecidableRel PowerThreshold.lt
  | exact x, exact y => inferInstanceAs (Decidable (x < y))
  | exact x, plus y => inferInstanceAs (Decidable (x ≤ y))
  | plus x, exact y => inferInstanceAs (Decidable (x < y))
  | plus x, plus y => inferInstanceAs (Decidable (x < y))

private lemma le_refl_aux : ∀ a : PowerThreshold, PowerThreshold.le a a
  | exact _ => le_rfl
  | plus _ => le_rfl

private lemma le_trans_aux :
    ∀ {a b c : PowerThreshold}, PowerThreshold.le a b → PowerThreshold.le b c →
      PowerThreshold.le a c
  | exact _, exact _, exact _, h1, h2 => h1.trans h2
  | exact _, exact _, plus _, h1, h2 => h1.trans h2
  | exact _, plus _, exact _, h1, h2 => h1.trans h2.le
  | exact _, plus _, plus _, h1, h2 => h1.trans h2
  | plus _, exact _, exact _, h1, h2 => h1.trans_le h2
  | plus _, exact _, plus _, h1, h2 => h1.le.trans h2
  | plus _, plus _, exact _, h1, h2 => h1.trans_lt h2
  | plus _, plus _, plus _, h1, h2 => h1.trans h2

private lemma le_antisymm_aux :
    ∀ {a b : PowerThreshold}, PowerThreshold.le a b → PowerThreshold.le b a → a = b
  | exact _, exact _, h1, h2 => congrArg exact (le_antisymm h1 h2)
  | exact _, plus _, h1, h2 => absurd (h1.trans_lt h2) (lt_irrefl _)
  | plus _, exact _, h1, h2 => absurd (h2.trans_lt h1) (lt_irrefl _)
  | plus _, plus _, h1, h2 => congrArg plus (le_antisymm h1 h2)

private lemma le_total_aux : ∀ a b : PowerThreshold, PowerThreshold.le a b ∨ PowerThreshold.le b a
  | exact x, exact y => le_total x y
  | exact x, plus y => (le_or_gt x y).imp_right id
  | plus x, exact y => (lt_or_ge x y).imp_left id
  | plus x, plus y => le_total x y

private lemma lt_iff_le_not_ge_aux :
    ∀ a b : PowerThreshold, PowerThreshold.lt a b ↔ PowerThreshold.le a b ∧ ¬ PowerThreshold.le b a
  | exact _, exact _ => lt_iff_le_not_ge
  | exact _, plus _ => ⟨fun h ↦ ⟨h, not_lt_of_ge h⟩, fun h ↦ h.1⟩
  | plus _, exact _ => ⟨fun h ↦ ⟨h, not_le_of_gt h⟩, fun h ↦ h.1⟩
  | plus _, plus _ => lt_iff_le_not_ge

noncomputable instance instLinearOrder : LinearOrder PowerThreshold where
  le := PowerThreshold.le
  lt := PowerThreshold.lt
  le_refl a := by exact le_refl_aux a
  le_trans _ _ _ h1 h2 := by exact le_trans_aux h1 h2
  le_antisymm _ _ h1 h2 := by exact le_antisymm_aux h1 h2
  le_total a b := by exact le_total_aux a b
  lt_iff_le_not_ge a b := by exact lt_iff_le_not_ge_aux a b
  toDecidableLE := decidableLE
  toDecidableLT := decidableLT
  toDecidableEq := inferInstance

end PowerThreshold

/-- Order characterization `exact x < plus y ↔ x ≤ y`. -/
@[simp, grind =] lemma exact_lt_plus_iff {x y : ℝ} :
    PowerThreshold.exact x < PowerThreshold.plus y ↔ x ≤ y := Iff.rfl

/-- Order characterization `plus x < exact y ↔ x < y`. -/
@[simp, grind =] lemma plus_lt_exact_iff {x y : ℝ} :
    PowerThreshold.plus x < PowerThreshold.exact y ↔ x < y := Iff.rfl

/-- Order characterization `exact x < exact y ↔ x < y`. -/
@[simp, grind =] lemma exact_lt_exact_iff {x y : ℝ} :
    PowerThreshold.exact x < PowerThreshold.exact y ↔ x < y := Iff.rfl

/-- Order characterization `plus x < plus y ↔ x < y`. -/
@[simp, grind =] lemma plus_lt_plus_iff {x y : ℝ} :
    PowerThreshold.plus x < PowerThreshold.plus y ↔ x < y := Iff.rfl

/-- Order characterization `exact x ≤ plus y ↔ x ≤ y`. -/
@[simp, grind =] lemma exact_le_plus_iff {x y : ℝ} :
    PowerThreshold.exact x ≤ PowerThreshold.plus y ↔ x ≤ y := Iff.rfl

/-- Order characterization `plus x ≤ exact y ↔ x < y`. -/
@[simp, grind =] lemma plus_le_exact_iff {x y : ℝ} :
    PowerThreshold.plus x ≤ PowerThreshold.exact y ↔ x < y := Iff.rfl

/-- Order characterization `exact x ≤ exact y ↔ x ≤ y`. -/
@[simp, grind =] lemma exact_le_exact_iff {x y : ℝ} :
    PowerThreshold.exact x ≤ PowerThreshold.exact y ↔ x ≤ y := Iff.rfl

/-- Order characterization `plus x ≤ plus y ↔ x ≤ y`. -/
@[simp, grind =] lemma plus_le_plus_iff {x y : ℝ} :
    PowerThreshold.plus x ≤ PowerThreshold.plus y ↔ x ≤ y := Iff.rfl

/-- Every real threshold `exact x` lies strictly below its infinitesimal successor `plus x`. -/
lemma exact_lt_plus_self (x : ℝ) : PowerThreshold.exact x < PowerThreshold.plus x :=
  exact_lt_plus_iff.mpr le_rfl

/-- Every real threshold `exact x` lies at or below its infinitesimal successor `plus x`. -/
lemma exact_le_plus_self (x : ℝ) : PowerThreshold.exact x ≤ PowerThreshold.plus x :=
  exact_le_plus_iff.mpr le_rfl

/-- No extended threshold lies strictly between `exact x` and `plus x`. -/
lemma not_exists_between_exact_plus (x : ℝ) :
    ¬ ∃ t : PowerThreshold, PowerThreshold.exact x < t ∧ t < PowerThreshold.plus x := by
  rintro ⟨t, h1, h2⟩
  cases t with
  | exact y => rw [exact_lt_exact_iff] at h1; rw [exact_lt_plus_iff] at h2; linarith
  | plus y => rw [exact_lt_plus_iff] at h1; rw [plus_lt_plus_iff] at h2; linarith

/-- Growth rate of `k`-letter words avoiding fractional powers up to an extended threshold
`PowerThreshold`. -/
noncomputable def alphaExt (k : ℕ) : PowerThreshold → ℝ
  | .exact β => Language.powerFreeGrowthRate k β
  | .plus β => Language.strictPowerFreeGrowthRate k β

lemma alphaExt_def (k : ℕ) (t : PowerThreshold) :
    alphaExt k t = match t with
      | .exact β => Language.powerFreeGrowthRate k β
      | .plus β => Language.strictPowerFreeGrowthRate k β := by
  cases t <;> rfl

@[simp, grind =] lemma alphaExt_exact (k : ℕ) (β : ℝ) :
    alphaExt k (PowerThreshold.exact β) = Language.powerFreeGrowthRate k β := rfl

@[simp, grind =] lemma alphaExt_plus (k : ℕ) (β : ℝ) :
    alphaExt k (PowerThreshold.plus β) = Language.strictPowerFreeGrowthRate k β := rfl

lemma alphaExt_nonneg (k : ℕ) (t : PowerThreshold) : 0 ≤ alphaExt k t := by
  cases t with
  | exact β => exact Language.powerFreeGrowthRate_nonneg k β
  | plus β => exact Language.strictPowerFreeGrowthRate_nonneg k β

/-- Monotonicity of the extended power-free growth rate: raising the forbidden-power threshold
weakens the avoidance condition and therefore cannot decrease the growth rate. -/
theorem alphaExt_monotone (k : ℕ) : Monotone (alphaExt k) := by
  intro a b hab
  cases a with
  | exact x =>
    cases b with
    | exact y =>
      rw [exact_le_exact_iff] at hab
      exact Language.powerFreeGrowthRate_mono_right hab
    | plus y =>
      rw [exact_le_plus_iff] at hab
      exact (Language.powerFreeGrowthRate_mono_right hab).trans
        (Language.powerFreeGrowthRate_le_strictPowerFreeGrowthRate k y)
  | plus x =>
    cases b with
    | exact y =>
      rw [plus_le_exact_iff] at hab
      exact Language.strictPowerFreeGrowthRate_le_powerFreeGrowthRate_of_lt hab
    | plus y =>
      rw [plus_le_plus_iff] at hab
      exact Language.strictPowerFreeGrowthRate_mono_right hab

end ExtendedOrder

/-! ### 2. Conditional Consequences of Shur's Conjecture -/

section ShurConsequences

private lemma cast_succ_div_sub_one_eq (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
  congr 1; push_cast; ring

private lemma real_add_one_div_sub_one_eq (n : ℕ) :
    ((n : ℝ) + 1) / ((n : ℝ) + 1 - 1) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
  push_cast; ring

/-- Conditional `small variation` relation: assuming `Language.ShurPowerFreeGrowthConjecture`,
for any integer `n ≥ 3`,
`α(k, n / (n - 1)) - α(k, ((n + 1) / n)^+) - 1 / k = O(1 / k^2)` as `k → ∞`. -/
theorem small_variation_of_shurConjecture (h : Language.ShurPowerFreeGrowthConjecture)
    {n : ℕ} (hn : 3 ≤ n) :
    (fun k : ℕ ↦
      Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
        Language.strictPowerFreeGrowthRate k (((n + 1 : ℕ) : ℝ) / (n : ℝ)) -
        (1 : ℝ) / (k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  have h1 := (h n hn).1
  have h2 := (h (n + 1) (by omega)).2
  have hdiff := h1.sub h2
  refine hdiff.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [cast_succ_div_sub_one_eq n]
  push_cast
  ring

/-- Variant of `small_variation_of_shurConjecture` written with `(n + 1) / (n + 1 - 1)` in ℝ. -/
theorem small_variation_of_shurConjecture_sub_one (h : Language.ShurPowerFreeGrowthConjecture)
    {n : ℕ} (hn : 3 ≤ n) :
    (fun k : ℕ ↦
      Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
        Language.strictPowerFreeGrowthRate k (((n : ℝ) + 1) / ((n : ℝ) + 1 - 1)) -
        (1 : ℝ) / (k : ℝ)) =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  simpa only [real_add_one_div_sub_one_eq n] using small_variation_of_shurConjecture h hn

/-- Conditional `big jump` relation: assuming `Language.ShurPowerFreeGrowthConjecture`,
for any integer `n ≥ 3`,
`α(k, (n / (n - 1))^+) - α(k, n / (n - 1)) - 1 = O(1 / k^2)` as `k → ∞`. -/
theorem big_jump_of_shurConjecture (h : Language.ShurPowerFreeGrowthConjecture)
    {n : ℕ} (hn : 3 ≤ n) :
    (fun k : ℕ ↦
      Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
        Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) - 1) =O[Filter.atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  have h1 := (h n hn).2
  have h2 := (h n hn).1
  have hdiff := h1.sub h2
  refine hdiff.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  dsimp only
  ring

end ShurConsequences

/-! ### 3. Unified Suffix-Counting Inductive Machinery -/

section SuffixCountingHelpers

private lemma nat_div_sub_one_le_iff_tail {n j len : ℕ} (hn : 1 < n) (hj : 1 ≤ j)
    (hjlen : j ≤ len) :
    n * j ≤ (n - 1) * len ↔ j + ((j - 1) / (n - 1) + 1) ≤ len := by
  have hm : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hmul : (n - 1) * len = (n - 1) * (len - j) + (n - 1) * j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjlen]
  have hmul_j : n * j = (n - 1) * j + j := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  rw [hmul, hmul_j]
  have h1 : (n - 1) * j + j ≤ (n - 1) * (len - j) + (n - 1) * j ↔ j ≤ (n - 1) * (len - j) := by
    omega
  have h2 : j ≤ (n - 1) * (len - j) ↔ (j - 1) / (n - 1) + 1 ≤ len - j := by
    rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hm, Nat.mul_comm]; omega
  rw [h1, h2]; omega

private lemma nat_div_sub_one_lt_iff_tail {n j len : ℕ} (hn : 1 < n) (hjlen : j ≤ len) :
    n * j < (n - 1) * len ↔ j + (j / (n - 1) + 1) ≤ len := by
  have hm : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hmul : (n - 1) * len = (n - 1) * (len - j) + (n - 1) * j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjlen]
  have hmul_j : n * j = (n - 1) * j + j := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  rw [hmul, hmul_j]
  have h1 : (n - 1) * j + j < (n - 1) * (len - j) + (n - 1) * j ↔ j < (n - 1) * (len - j) := by
    omega
  have h2 : j < (n - 1) * (len - j) ↔ j / (n - 1) + 1 ≤ len - j := by
    rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hm, Nat.mul_comm]
  rw [h1, h2]; omega

private lemma geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ q ∈ Finset.range N, r ^ q ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne N, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 N)) h1r.le

private lemma sum_range_prod_pow {r : ℝ} (m N : ℕ) :
    ∑ p ∈ Finset.range N ×ˢ Finset.range m, r ^ p.1 =
      (m : ℝ) * ∑ q ∈ Finset.range N, r ^ q := by
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]

private lemma sum_Icc_inv_pow_div_pred_le {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 1 < x) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 i, (x⁻¹) ^ ((j - 1) / m) ≤ (m : ℝ) * (x / (x - 1)) := by
  have hx0 : 0 < x := by linarith
  have hr0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hr1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  let f : ℕ → ℕ × ℕ := fun j ↦ ((j - 1) / m, (j - 1) % m)
  have hinj : Set.InjOn f (Finset.Icc 1 i) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.coe_Icc, Set.mem_Icc] at hj₁ hj₂
    dsimp only [f] at heq
    obtain ⟨hq, hr⟩ := Prod.mk.inj heq
    have hsub : j₁ - 1 = j₂ - 1 := by
      rw [← Nat.div_add_mod (j₁ - 1) m, ← Nat.div_add_mod (j₂ - 1) m, hq, hr]
    omega
  have hsub : (Finset.Icc 1 i).image f ⊆ Finset.range i ×ˢ Finset.range m := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨lt_of_le_of_lt (Nat.div_le_self _ _) (by omega), Nat.mod_lt _ hm⟩
  have hsum_le : ∑ p ∈ (Finset.Icc 1 i).image f, (x⁻¹) ^ p.1 ≤
      ∑ p ∈ Finset.range i ×ˢ Finset.range m, (x⁻¹) ^ p.1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _
  have hgeom : (m : ℝ) * ∑ q ∈ Finset.range i, (x⁻¹) ^ q ≤ (m : ℝ) * (1 / (1 - x⁻¹)) :=
    mul_le_mul_of_nonneg_left (geom_sum_range_le hr0 hr1 i) (Nat.cast_nonneg m)
  have hinv_eq : 1 / (1 - x⁻¹) = x / (x - 1) := by
    have : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'; field_simp
  calc ∑ j ∈ Finset.Icc 1 i, (x⁻¹) ^ ((j - 1) / m)
      = ∑ p ∈ (Finset.Icc 1 i).image f, (x⁻¹) ^ p.1 := by
        rw [Finset.sum_image]; exact fun j₁ hj₁ j₂ hj₂ heq ↦ hinj hj₁ hj₂ heq
    _ ≤ ∑ p ∈ Finset.range i ×ˢ Finset.range m, (x⁻¹) ^ p.1 := hsum_le
    _ = (m : ℝ) * ∑ q ∈ Finset.range i, (x⁻¹) ^ q := sum_range_prod_pow m i
    _ ≤ (m : ℝ) * (x / (x - 1)) := hinv_eq ▸ hgeom

private lemma sum_Icc_inv_pow_div_le {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 1 < x) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 i, (x⁻¹) ^ (j / m) ≤ (m : ℝ) * (x / (x - 1)) - 1 := by
  have hx0 : 0 < x := by linarith
  have hr0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hr1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  let g : ℕ → ℕ × ℕ := fun j ↦ (j / m, j % m)
  have hinj : Set.InjOn g (Finset.Icc 1 i) := fun j₁ _ j₂ _ heq ↦ by
    dsimp only [g] at heq
    obtain ⟨hq, hr⟩ := Prod.mk.inj heq
    rw [← Nat.div_add_mod j₁ m, ← Nat.div_add_mod j₂ m, hq, hr]
  have hsub : (Finset.Icc 1 i).image g ⊆
      (Finset.range (i + 1) ×ˢ Finset.range m).erase (0, 0) := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, Nat.lt_succ_of_le ((Nat.div_le_self j m).trans hj.2), Nat.mod_lt j hm⟩
    intro heq
    dsimp only [g] at heq
    obtain ⟨hq0, hr0'⟩ := Prod.mk.inj heq
    have hj0 : j = 0 := by rw [← Nat.div_add_mod j m, hq0, hr0']; simp
    omega
  have hmem0 : (0, 0) ∈ Finset.range (i + 1) ×ˢ Finset.range m := by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨Nat.succ_pos i, hm⟩
  have herase : ∑ p ∈ (Finset.range (i + 1) ×ˢ Finset.range m).erase (0, 0), (x⁻¹) ^ p.1 =
      (∑ p ∈ Finset.range (i + 1) ×ˢ Finset.range m, (x⁻¹) ^ p.1) - 1 := by
    have hadd := Finset.add_sum_erase (Finset.range (i + 1) ×ˢ Finset.range m)
      (fun p : ℕ × ℕ ↦ (x⁻¹) ^ p.1) hmem0
    dsimp only at hadd; rw [pow_zero] at hadd; linarith
  have hsum_le : ∑ p ∈ (Finset.Icc 1 i).image g, (x⁻¹) ^ p.1 ≤
      ∑ p ∈ (Finset.range (i + 1) ×ˢ Finset.range m).erase (0, 0), (x⁻¹) ^ p.1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _
  have hgeom : (m : ℝ) * ∑ q ∈ Finset.range (i + 1), (x⁻¹) ^ q ≤ (m : ℝ) * (1 / (1 - x⁻¹)) :=
    mul_le_mul_of_nonneg_left (geom_sum_range_le hr0 hr1 (i + 1)) (Nat.cast_nonneg m)
  have hinv_eq : 1 / (1 - x⁻¹) = x / (x - 1) := by
    have : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'; field_simp
  calc ∑ j ∈ Finset.Icc 1 i, (x⁻¹) ^ (j / m)
      = ∑ p ∈ (Finset.Icc 1 i).image g, (x⁻¹) ^ p.1 := by
        rw [Finset.sum_image]; exact fun j₁ hj₁ j₂ hj₂ heq ↦ hinj hj₁ hj₂ heq
    _ ≤ ∑ p ∈ (Finset.range (i + 1) ×ˢ Finset.range m).erase (0, 0), (x⁻¹) ^ p.1 := hsum_le
    _ = (m : ℝ) * ∑ q ∈ Finset.range (i + 1), (x⁻¹) ^ q - 1 := by
        rw [herase, sum_range_prod_pow]
    _ ≤ (m : ℝ) * (x / (x - 1)) - 1 := by linarith [hinv_eq ▸ hgeom]

private lemma countOfLength_sub_le_inv_pow_mul {α : Type*} {L : Language α} {x : ℝ} (hx : 1 < x)
    {i : ℕ} (ih : ∀ m < i, x * (L.countOfLength m : ℝ) ≤ (L.countOfLength (m + 1) : ℝ)) :
    ∀ k ≤ i, (L.countOfLength (i - k) : ℝ) ≤ (x⁻¹) ^ k * (L.countOfLength i : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hpow_le : ∀ k ≤ i, x ^ k * (L.countOfLength (i - k) : ℝ) ≤ (L.countOfLength i : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ihk =>
      have hstep := ih (i - (k + 1)) (by omega)
      rw [show i - (k + 1) + 1 = i - k by omega] at hstep
      calc x ^ (k + 1) * (L.countOfLength (i - (k + 1)) : ℝ)
          = x ^ k * (x * (L.countOfLength (i - (k + 1)) : ℝ)) := by ring
        _ ≤ x ^ k * (L.countOfLength (i - k) : ℝ) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hx0.le k)
        _ ≤ (L.countOfLength i : ℝ) := ihk (by omega)
  intro k hk
  calc (L.countOfLength (i - k) : ℝ)
      = (x⁻¹) ^ k * (x ^ k * (L.countOfLength (i - k) : ℝ)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0.ne', one_pow, one_mul]
    _ ≤ (x⁻¹) ^ k * (L.countOfLength i : ℝ) :=
        mul_le_mul_of_nonneg_left (hpow_le k hk) (pow_nonneg (inv_nonneg.mpr hx0.le) k)

private lemma append_singleton_inj {α : Type*} {p₁ p₂ : List α × α}
    (heq : p₁.1 ++ [p₁.2] = p₂.1 ++ [p₂.2]) : p₁ = p₂ := by
  have hlen : p₁.1.length = p₂.1.length := by
    have h := congrArg List.length heq
    simp only [List.length_append, List.length_singleton] at h
    omega
  obtain ⟨h1, h2⟩ := List.append_inj heq hlen
  exact Prod.ext h1 (List.singleton_inj.mp h2)

private lemma infix_dropLast_of_append_ne_nil {α : Type*} {s v r w : List α}
    (hst : s ++ v ++ r = w) (hr : r ≠ []) : v <:+: w.dropLast := by
  refine ⟨s, r.dropLast, ?_⟩
  rw [← hst, List.append_assoc, List.dropLast_append_of_ne_nil hr, ← List.append_assoc]

private lemma eq_of_take_and_drop_hasPeriod {α : Type*} {w₁ w₂ : List α} {i j t₀ : ℕ}
    (hj : 1 ≤ j) (ht₀ : 1 ≤ t₀) (hjt : j + t₀ ≤ i + 1)
    (hw₁_len : w₁.length = i + 1) (hw₂_len : w₂.length = i + 1)
    (htake : w₁.take (i + 1 - t₀) = w₂.take (i + 1 - t₀))
    (hp₁ : List.HasBoundedPeriod (w₁.drop (i + 1 - (j + t₀))) j)
    (hp₂ : List.HasBoundedPeriod (w₂.drop (i + 1 - (j + t₀))) j) : w₁ = w₂ := by
  let p := i + 1 - t₀
  let q := i + 1 - (j + t₀)
  refine List.ext_getElem (hw₁_len.trans hw₂_len.symm) fun m hm₁ hm₂ ↦ ?_
  have hmain : ∀ m < i + 1, ∀ (hm1 : m < w₁.length) (hm2 : m < w₂.length),
      w₁[m]'hm1 = w₂[m]'hm2 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro hm hm1 hm2
      by_cases hmp : m < p
      · have hm_t₁ : m < (w₁.take p).length := by rw [List.length_take_of_le (by omega)]; exact hmp
        have hm_t₂ : m < (w₂.take p).length := by rw [List.length_take_of_le (by omega)]; exact hmp
        have hget := congrArg (fun l : List α ↦ l[m]?) htake
        rw [List.getElem?_eq_getElem hm_t₁, List.getElem?_eq_getElem hm_t₂,
          Option.some.injEq, List.getElem_take, List.getElem_take] at hget
        exact hget
      · have hper_eq : ∀ {w : List α} (hw_len : w.length = i + 1)
            (hp : List.HasBoundedPeriod (w.drop q) j) (hmw : m < w.length)
            (hmjw : m - j < w.length), w[m - j]'hmjw = w[m]'hmw := by
          intro w hw_len hp hmw hmjw
          have hdrop_len : (w.drop q).length = i + 1 - q := by rw [List.length_drop, hw_len]
          have hstep := hp.getElem_eq_add (i := m - j - q) (by rw [hdrop_len]; omega)
          simp only [List.getElem_drop] at hstep
          have h1 : q + (m - j - q) = m - j := by omega
          have h2 : q + (m - j - q + j) = m := by omega
          simpa only [h1, h2] using hstep
        have hmjw₁ : m - j < w₁.length := by omega
        have hmjw₂ : m - j < w₂.length := by omega
        exact (hper_eq hw₁_len hp₁ hm1 hmjw₁).symm.trans
          ((ihm (m - j) (by omega) (by omega) hmjw₁ hmjw₂).trans (hper_eq hw₂_len hp₂ hm2 hmjw₂))
  exact hmain m (hw₁_len ▸ hm₁) hm₁ hm₂

private lemma countOfLength_succ_ge_of_forbid {α : Type*} [Fintype α]
    {L : Language α} (hL : L.IsFactorial) (t : ℕ → ℕ) (ht_pos : ∀ j, 1 ≤ t j)
    (hiff : ∀ u : List α, u ∈ L ↔
      ∀ v : List α, v <:+: u → ∀ j : ℕ, List.HasBoundedPeriod v j → ¬ (j + t j ≤ v.length))
    {x B : ℝ} (hx : 1 < x) (hB : x ≤ (Fintype.card α : ℝ) - B)
    (hsum : ∀ i : ℕ, ∑ j ∈ Finset.Icc 1 i, (x⁻¹) ^ (t j - 1) ≤ B) (i : ℕ) :
    x * (L.countOfLength i : ℝ) ≤ (L.countOfLength (i + 1) : ℝ) := by
  classical
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let V (m : ℕ) : Finset (List α) := (List.wordsOfLength α m).filter (· ∈ L)
    have hV_card : ∀ m : ℕ, (V m).card = L.countOfLength m := fun m ↦
      (Language.countOfLength_eq_card_filter_wordsOfLength L m).symm
    let Ext : Finset (List α) :=
      (V i ×ˢ (Finset.univ : Finset α)).image (fun p : List α × α ↦ p.1 ++ [p.2])
    have hExt_card : Ext.card = Fintype.card α * (V i).card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ append_singleton_inj h),
        Finset.card_product, Finset.card_univ, mul_comm]
    let F : Finset (List α) := Ext.filter (· ∉ L)
    have hV_succ_eq : V (i + 1) = Ext.filter (· ∈ L) := by
      ext w
      simp only [V, Ext, Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hw_len, hwL⟩
        have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
        refine ⟨⟨(w.dropLast, w.getLast hw_ne), ⟨?_, ?_⟩, List.dropLast_append_getLast hw_ne⟩,
          hwL⟩
        · rw [List.length_dropLast, hw_len, Nat.add_sub_cancel]
        · exact hL.mem_of_prefix (List.dropLast_prefix w) hwL
      · rintro ⟨⟨⟨u, a⟩, ⟨hu_len, _⟩, rfl⟩, hwaL⟩
        exact ⟨by simp only [List.length_append, List.length_singleton, hu_len], hwaL⟩
    have hpart : (V (i + 1)).card + F.card = Fintype.card α * (V i).card := by
      rw [hV_succ_eq, ← hExt_card]
      exact Finset.card_filter_add_card_filter_not (· ∈ L)
    let Fj (j : ℕ) : Finset (List α) :=
      F.filter (fun w ↦ j + t j ≤ i + 1 ∧ List.HasBoundedPeriod (w.drop (i + 1 - (j + t j))) j)
    have hF_sub : F ⊆ (Finset.Icc 1 i).biUnion Fj := by
      intro w hwF
      have hwExt : w ∈ Ext := (Finset.mem_filter.mp hwF).1
      have hw_not_L : w ∉ L := (Finset.mem_filter.mp hwF).2
      rcases Finset.mem_image.mp hwExt with ⟨⟨u, a⟩, hua, rfl⟩
      have huV : u ∈ V i := (Finset.mem_product.mp hua).1
      have hu_len : u.length = i := List.mem_wordsOfLength.mp (Finset.mem_filter.mp huV).1
      have huL : u ∈ L := (Finset.mem_filter.mp huV).2
      have hwa_len : (u ++ [a]).length = i + 1 := by
        simp only [List.length_append, List.length_singleton, hu_len]
      have hwa_bad : ¬ ∀ v : List α,
          v <:+: u ++ [a] → ∀ j : ℕ, List.HasBoundedPeriod v j → ¬ (j + t j ≤ v.length) :=
        fun hforb ↦ hw_not_L ((hiff (u ++ [a])).mpr hforb)
      push Not at hwa_bad
      rcases hwa_bad with ⟨v, hv_inf, j, hv_per, hv_len⟩
      have hv_suff : v <:+ u ++ [a] := by
        rcases hv_inf with ⟨s, r, hsr⟩
        by_cases hr : r = []
        · subst hr; rw [List.append_nil] at hsr; exact ⟨s, hsr⟩
        · exfalso
          have hv_u : v <:+: u := by
            simpa only [List.dropLast_concat] using infix_dropLast_of_append_ne_nil hsr hr
          exact (hiff u).mp huL v hv_u j hv_per hv_len
      have hv_le_len : v.length ≤ i + 1 := hwa_len ▸ hv_suff.length_le
      have hjt : j + t j ≤ i + 1 := hv_len.trans hv_le_len
      have ht_ge := ht_pos j
      have hj_mem : j ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨hv_per.pos, by omega⟩
      refine Finset.mem_biUnion.mpr ⟨j, hj_mem, Finset.mem_filter.mpr ⟨hwF, hjt, ?_⟩⟩
      rcases hv_suff with ⟨s, hs⟩
      have hs_len : s.length = i + 1 - v.length := by
        have hlen := congrArg List.length hs; rw [List.length_append, hwa_len] at hlen; omega
      have hdrop_eq : (u ++ [a]).drop (i + 1 - (j + t j)) = v.drop (v.length - (j + t j)) := by
        rw [← hs, show i + 1 - (j + t j) = s.length + (v.length - (j + t j)) by omega,
          ← List.drop_drop, List.drop_left]
      have hdrop_len : j ≤ ((u ++ [a]).drop (i + 1 - (j + t j))).length := by
        rw [List.length_drop, hwa_len]; omega
      rw [hdrop_eq]
      exact hv_per.infix (List.drop_suffix _ _).isInfix (hdrop_eq ▸ hdrop_len)
    have hFj_real : ∀ j ∈ Finset.Icc 1 i,
        ((Fj j).card : ℝ) ≤ (x⁻¹) ^ (t j - 1) * (L.countOfLength i : ℝ) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have ht_ge := ht_pos j
      by_cases hjt : j + t j ≤ i + 1
      · have hcard : (Fj j).card ≤ L.countOfLength (i + 1 - t j) := by
          rw [← hV_card]
          refine Finset.card_le_card_of_injOn (fun w ↦ w.take (i + 1 - t j)) ?_ ?_
          · intro w hw
            rw [Finset.mem_coe, Finset.mem_filter] at hw
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hw.1).1 with ⟨⟨u, a⟩, hua, rfl⟩
            have huV : u ∈ V i := (Finset.mem_product.mp hua).1
            have hu_len : u.length = i := List.mem_wordsOfLength.mp (Finset.mem_filter.mp huV).1
            have huL : u ∈ L := (Finset.mem_filter.mp huV).2
            have htake_u : (u ++ [a]).take (i + 1 - t j) = u.take (i + 1 - t j) :=
              List.take_append_of_le_length (by omega)
            have hlen_le : i + 1 - t j ≤ (u ++ [a]).length := by
              simp only [List.length_append, List.length_singleton, hu_len]; omega
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨List.mem_wordsOfLength.mpr ?_, ?_⟩)
            · exact List.length_take_of_le hlen_le
            · dsimp only; rw [htake_u]; exact hL.mem_of_prefix (List.take_prefix _ _) huL
          · intro w₁ hw₁ w₂ hw₂ htake
            rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
            have hw_len : ∀ w ∈ F, w.length = i + 1 := fun w hw ↦ by
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hw).1 with ⟨⟨u, a⟩, hua, rfl⟩
              have hu_len : u.length = i :=
                List.mem_wordsOfLength.mp (Finset.mem_filter.mp (Finset.mem_product.mp hua).1).1
              simp only [List.length_append, List.length_singleton, hu_len]
            exact eq_of_take_and_drop_hasPeriod hj.1 (ht_pos j) hjt
              (hw_len w₁ hw₁.1) (hw_len w₂ hw₂.1) htake hw₁.2.2 hw₂.2.2
        have hle1 : ((Fj j).card : ℝ) ≤ (L.countOfLength (i - (t j - 1)) : ℝ) := by
          rw [← show i + 1 - t j = i - (t j - 1) by omega]; exact_mod_cast hcard
        exact hle1.trans (countOfLength_sub_le_inv_pow_mul hx ih (t j - 1) (by omega))
      · have hFj_empty : Fj j = ∅ := by
          ext w; simp only [Fj, Finset.mem_filter, Finset.notMem_empty, iff_false]
          exact fun h ↦ hjt h.2.1
        rw [hFj_empty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _) (Nat.cast_nonneg _)
    have hF_real : (F.card : ℝ) ≤ B * (L.countOfLength i : ℝ) := by
      have hcard_real : (F.card : ℝ) ≤ ∑ j ∈ Finset.Icc 1 i, ((Fj j).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hF_sub).trans Finset.card_biUnion_le
      calc (F.card : ℝ) ≤ ∑ j ∈ Finset.Icc 1 i, ((Fj j).card : ℝ) := hcard_real
        _ ≤ ∑ j ∈ Finset.Icc 1 i, (x⁻¹) ^ (t j - 1) * (L.countOfLength i : ℝ) :=
            Finset.sum_le_sum hFj_real
        _ = (∑ j ∈ Finset.Icc 1 i, (x⁻¹) ^ (t j - 1)) * (L.countOfLength i : ℝ) := by
            rw [← Finset.sum_mul]
        _ ≤ B * (L.countOfLength i : ℝ) :=
            mul_le_mul_of_nonneg_right (hsum i) (Nat.cast_nonneg _)
    have hpart_real : (L.countOfLength (i + 1) : ℝ) + (F.card : ℝ) =
        (Fintype.card α : ℝ) * (L.countOfLength i : ℝ) := by
      rw [← hV_card (i + 1), ← hV_card i]; exact_mod_cast hpart
    calc x * (L.countOfLength i : ℝ)
        ≤ ((Fintype.card α : ℝ) - B) * (L.countOfLength i : ℝ) :=
          mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)
      _ = (Fintype.card α : ℝ) * (L.countOfLength i : ℝ) - B * (L.countOfLength i : ℝ) := by ring
      _ ≤ (Fintype.card α : ℝ) * (L.countOfLength i : ℝ) - (F.card : ℝ) := by linarith
      _ = (L.countOfLength (i + 1) : ℝ) := by linarith

end SuffixCountingHelpers

/-! ### 4. First Lower Bound and Fekete Consequence -/

section FirstLowerBound

private lemma card_Icc_one (k : ℕ) : Fintype.card ↥(Finset.Icc 1 k) = k := by
  rw [Fintype.card_coe, Nat.card_Icc]
  omega

private lemma add_two_le_add_mul_div {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 1 < x) :
    (n : ℝ) + 2 ≤ x + ((n : ℝ) - 1) * (x / (x - 1)) := by
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : 0 ≤ (x - 2) ^ 2 / (x - 1) := div_nonneg (sq_nonneg _) hx1.le
  have hfrac : 0 ≤ x / (x - 1) - 1 := by
    rw [sub_nonneg, one_le_div hx1]
    linarith
  have hterm : 0 ≤ ((n : ℝ) - 2) * (x / (x - 1) - 1) := mul_nonneg (by linarith) hfrac
  have hid :
      x + ((n : ℝ) - 1) * (x / (x - 1)) - ((n : ℝ) + 2) =
        ((n : ℝ) - 2) * (x / (x - 1) - 1) + (x - 2) ^ 2 / (x - 1) := by
    field_simp
    ring
  linarith

/-- The first quadratic step-ratio inequality `x ≤ k - (n - 1) * (x / (x - 1))` with `1 < n`
and `1 < x` automatically implies `n < k` (indeed `n + 2 ≤ k`). -/
theorem lt_of_first_quad_ineq {k n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 1 < x)
    (hquad : x ≤ (k : ℝ) - ((n : ℝ) - 1) * (x / (x - 1))) : n < k := by
  have h := add_two_le_add_mul_div hn hx
  exact Nat.cast_lt.mp (by linarith : (n : ℝ) < (k : ℝ))

/-- Inductive step-ratio lower bound for `(n / (n - 1))`-free words over any finite alphabet `α`
of cardinality `k` with `1 < n`: whenever `x > 1` satisfies `x ≤ k - (n - 1) * (x / (x - 1))`
(which forces `n < k` by `lt_of_first_quad_ineq`), `c_{i + 1} ≥ x * c_i` for every length `i`. -/
theorem countOfLength_powerFree_succ_ge {α : Type*} [Fintype α] {n : ℕ} (hn : 1 < n)
    {x : ℝ} (hx : 1 < x)
    (hquad : x ≤ (Fintype.card α : ℝ) - ((n : ℝ) - 1) * (x / (x - 1))) (i : ℕ) :
    x * ((Language.powerFree α ((n : ℝ) / ((n : ℝ) - 1))).countOfLength i : ℝ) ≤
      ((Language.powerFree α ((n : ℝ) / ((n : ℝ) - 1))).countOfLength (i + 1) : ℝ) := by
  let t : ℕ → ℕ := fun j ↦ (j - 1) / (n - 1) + 1
  have hiff : ∀ u : List α, u ∈ Language.powerFree α ((n : ℝ) / ((n : ℝ) - 1)) ↔
      ∀ v : List α, v <:+: u → ∀ j : ℕ, List.HasBoundedPeriod v j → ¬ (j + t j ≤ v.length) := by
    intro u
    rw [Language.mem_powerFree_iff, List.isPowerFreeWord_nat_div_iff hn]
    refine ⟨fun hu v hv j hj hlen ↦ ?_, fun hu v hv j hj hmul ↦ ?_⟩
    · exact hu v hv j hj ((nat_div_sub_one_le_iff_tail hn hj.pos hj.le_length).mpr hlen)
    · exact hu v hv j hj ((nat_div_sub_one_le_iff_tail hn hj.pos hj.le_length).mp hmul)
  have hsum : ∀ m : ℕ,
      ∑ j ∈ Finset.Icc 1 m, (x⁻¹) ^ (t j - 1) ≤ ((n : ℝ) - 1) * (x / (x - 1)) := by
    intro m
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (le_of_lt hn), Nat.cast_one]
    simpa only [t, Nat.add_sub_cancel, hcast] using
      sum_Icc_inv_pow_div_pred_le (Nat.sub_pos_of_lt hn) hx m
  exact countOfLength_succ_ge_of_forbid (Language.isFactorial_powerFree α _) t
    (fun _ ↦ Nat.le_add_left 1 _) hiff hx hquad hsum i

/-- Canonical `Fin k` specialization of `countOfLength_powerFree_succ_ge`. -/
theorem lowboundlemma {k n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 1 < x)
    (hquad : x ≤ (k : ℝ) - ((n : ℝ) - 1) * (x / (x - 1))) (i : ℕ) :
    x * ((Language.powerFree (Fin k) ((n : ℝ) / ((n : ℝ) - 1))).countOfLength i : ℝ) ≤
      ((Language.powerFree (Fin k) ((n : ℝ) / ((n : ℝ) - 1))).countOfLength (i + 1) : ℝ) := by
  exact countOfLength_powerFree_succ_ge (α := Fin k) hn hx
    (by simpa [Fintype.card_fin] using hquad) i

/-- Alphabet `{1, ..., k}` specialization of `countOfLength_powerFree_succ_ge`. -/
theorem lowboundlemma_Icc {k n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 1 < x)
    (hquad : x ≤ (k : ℝ) - ((n : ℝ) - 1) * (x / (x - 1))) (i : ℕ) :
    x * ((Language.powerFree ↥(Finset.Icc 1 k)
        ((n : ℝ) / ((n : ℝ) - 1))).countOfLength i : ℝ) ≤
      ((Language.powerFree ↥(Finset.Icc 1 k)
        ((n : ℝ) / ((n : ℝ) - 1))).countOfLength (i + 1) : ℝ) := by
  exact countOfLength_powerFree_succ_ge (α := ↥(Finset.Icc 1 k)) hn hx
    (by simpa [card_Icc_one] using hquad) i

/-- Fekete growth-rate consequence: if `1 < n` and `x > 1` satisfies
`x ≤ k - (n - 1) * (x / (x - 1))` (which forces `n < k`), then `x ≤ α(k, n / (n - 1))`. -/
theorem le_powerFreeGrowthRate_of_quad {k n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx : 1 < x) (hquad : x ≤ (k : ℝ) - ((n : ℝ) - 1) * (x / (x - 1))) :
    x ≤ Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) := by
  rw [Language.powerFreeGrowthRate_def]
  exact (Language.isFactorial_powerFree (Fin k) _).le_growthRate_of_ratio_ge
    (Language.nil_mem_powerFree (Fin k) _) (by linarith) (lowboundlemma hn hx hquad)

/-- Benchmark non-vacuity check for `lowboundlemma` and `le_powerFreeGrowthRate_of_quad` at
`k = 6, n = 3, x = 2`: `(3 / 2)`-free words over 6 letters satisfy `c_{i+1} ≥ 2 c_i` and
`α(6, 3 / 2) ≥ 2`. -/
lemma lowboundlemma_benchmark_six_three (i : ℕ) :
    (2 : ℝ) * ((Language.powerFree (Fin 6) (3 / 2 : ℝ)).countOfLength i : ℝ) ≤
      ((Language.powerFree (Fin 6) (3 / 2 : ℝ)).countOfLength (i + 1) : ℝ) := by
  have h32 : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) := by norm_num
  rw [h32]
  exact lowboundlemma (k := 6) (n := 3) (by omega) (x := 2) (by norm_num) (by norm_num) i

end FirstLowerBound

/-! ### 5. Standing-Assumption Counterexample to Antitonicity -/

section Counterexample

/-- At `k = 6` and threshold `6 / 5`, `alphaExt 6 (exact (6 / 5)) ≤ 1`. -/
theorem alphaExt_six_six_fifths_le_one :
    alphaExt 6 (PowerThreshold.exact (6 / 5)) ≤ 1 := by
  have h65 : (6 / 5 : ℝ) = ((6 : ℕ) : ℝ) / (((6 : ℕ) : ℝ) - 1) := by norm_num
  rw [alphaExt_exact, h65]
  have hle := Language.powerFreeGrowthRate_le_sub (n := 6) (k := 6) (by omega) (by omega)
  linarith

/-- At `k = 6` and threshold `3 / 2`, `2 ≤ alphaExt 6 (exact (3 / 2))`. -/
theorem two_le_alphaExt_six_three_halves :
    2 ≤ alphaExt 6 (PowerThreshold.exact (3 / 2)) := by
  have h32 : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) := by norm_num
  rw [alphaExt_exact, h32]
  exact le_powerFreeGrowthRate_of_quad (k := 6) (n := 3) (by omega) (x := 2) (by norm_num)
    (by norm_num)

/-- Counterexample refuting antitonicity of `alphaExt 6`: `exact (6 / 5) < exact (3 / 2)`
while `alphaExt 6 (exact (6 / 5)) ≤ 1 < 2 ≤ alphaExt 6 (exact (3 / 2))`. -/
theorem not_antitone_alphaExt_six : ¬ Antitone (alphaExt 6) := by
  intro hanti
  have hle_pt : PowerThreshold.exact (6 / 5) ≤ PowerThreshold.exact (3 / 2) := by
    rw [exact_le_exact_iff]; norm_num
  have h1 := alphaExt_six_six_fifths_le_one
  have h2 := two_le_alphaExt_six_three_halves
  have h3 := hanti hle_pt
  linarith

/-- Counterexample refuting strict antitonicity of `alphaExt 6`. -/
theorem not_strictAnti_alphaExt_six : ¬ StrictAnti (alphaExt 6) :=
  fun h ↦ not_antitone_alphaExt_six h.antitone

end Counterexample

/-! ### 6. Second Lower Bound and Fekete Consequence -/

section SecondLowerBound

/-- The second quadratic step-ratio inequality `x ≤ k + 1 - (n - 1) * (x / (x - 1))` with
`1 < n` and `1 < x` automatically implies `n < k` (indeed `n + 1 ≤ k`). -/
theorem lt_of_second_quad_ineq {k n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 1 < x)
    (hquad : x ≤ (k : ℝ) + 1 - ((n : ℝ) - 1) * (x / (x - 1))) : n < k := by
  have h := add_two_le_add_mul_div hn hx
  exact Nat.cast_lt.mp (by linarith : (n : ℝ) < (k : ℝ))

/-- Inductive step-ratio lower bound for `(n / (n - 1))^+`-free words over any finite alphabet `α`
of cardinality `k` with `1 < n`: whenever `x > 1` satisfies
`x ≤ k + 1 - (n - 1) * (x / (x - 1))` (which forces `n < k` by `lt_of_second_quad_ineq`),
`c_{i + 1} ≥ x * c_i` for every length `i`. -/
theorem countOfLength_strictPowerFree_succ_ge {α : Type*} [Fintype α] {n : ℕ} (hn : 1 < n)
    {x : ℝ} (hx : 1 < x)
    (hquad : x ≤ (Fintype.card α : ℝ) + 1 - ((n : ℝ) - 1) * (x / (x - 1))) (i : ℕ) :
    x * ((Language.strictPowerFree α ((n : ℝ) / ((n : ℝ) - 1))).countOfLength i : ℝ) ≤
      ((Language.strictPowerFree α ((n : ℝ) / ((n : ℝ) - 1))).countOfLength (i + 1) : ℝ) := by
  let t : ℕ → ℕ := fun j ↦ j / (n - 1) + 1
  have hiff : ∀ u : List α, u ∈ Language.strictPowerFree α ((n : ℝ) / ((n : ℝ) - 1)) ↔
      ∀ v : List α, v <:+: u → ∀ j : ℕ, List.HasBoundedPeriod v j → ¬ (j + t j ≤ v.length) := by
    intro u
    rw [Language.mem_strictPowerFree_iff, List.isStrictPowerFreeWord_nat_div_iff hn]
    refine ⟨fun hu v hv j hj hlen ↦ ?_, fun hu v hv j hj hlt ↦ ?_⟩
    · exact hu v hv j hj ((nat_div_sub_one_lt_iff_tail hn hj.le_length).mpr hlen)
    · exact hu v hv j hj ((nat_div_sub_one_lt_iff_tail hn hj.le_length).mp hlt)
  have hsum : ∀ m : ℕ,
      ∑ j ∈ Finset.Icc 1 m, (x⁻¹) ^ (t j - 1) ≤ ((n : ℝ) - 1) * (x / (x - 1)) - 1 := by
    intro m
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (le_of_lt hn), Nat.cast_one]
    simpa only [t, Nat.add_sub_cancel, hcast] using
      sum_Icc_inv_pow_div_le (Nat.sub_pos_of_lt hn) hx m
  have hB : x ≤ (Fintype.card α : ℝ) - (((n : ℝ) - 1) * (x / (x - 1)) - 1) := by linarith
  exact countOfLength_succ_ge_of_forbid (Language.isFactorial_strictPowerFree α _) t
    (fun _ ↦ Nat.le_add_left 1 _) hiff hx hB hsum i

/-- Canonical `Fin k` specialization of `countOfLength_strictPowerFree_succ_ge`. -/
theorem lowboundlemma2 {k n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 1 < x)
    (hquad : x ≤ (k : ℝ) + 1 - ((n : ℝ) - 1) * (x / (x - 1))) (i : ℕ) :
    x * ((Language.strictPowerFree (Fin k) ((n : ℝ) / ((n : ℝ) - 1))).countOfLength i : ℝ) ≤
      ((Language.strictPowerFree (Fin k)
        ((n : ℝ) / ((n : ℝ) - 1))).countOfLength (i + 1) : ℝ) := by
  exact countOfLength_strictPowerFree_succ_ge (α := Fin k) hn hx
    (by simpa [Fintype.card_fin] using hquad) i

/-- Alphabet `{1, ..., k}` specialization of `countOfLength_strictPowerFree_succ_ge`. -/
theorem lowboundlemma2_Icc {k n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 1 < x)
    (hquad : x ≤ (k : ℝ) + 1 - ((n : ℝ) - 1) * (x / (x - 1))) (i : ℕ) :
    x * ((Language.strictPowerFree ↥(Finset.Icc 1 k)
        ((n : ℝ) / ((n : ℝ) - 1))).countOfLength i : ℝ) ≤
      ((Language.strictPowerFree ↥(Finset.Icc 1 k)
        ((n : ℝ) / ((n : ℝ) - 1))).countOfLength (i + 1) : ℝ) := by
  exact countOfLength_strictPowerFree_succ_ge (α := ↥(Finset.Icc 1 k)) hn hx
    (by simpa [card_Icc_one] using hquad) i

/-- Fekete growth-rate consequence: if `1 < n` and `x > 1` satisfies
`x ≤ k + 1 - (n - 1) * (x / (x - 1))` (which forces `n < k`), then
`x ≤ α(k, (n / (n - 1))^+)`. -/
theorem le_strictPowerFreeGrowthRate_of_quad {k n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx : 1 < x) (hquad : x ≤ (k : ℝ) + 1 - ((n : ℝ) - 1) * (x / (x - 1))) :
    x ≤ Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) := by
  rw [Language.strictPowerFreeGrowthRate_def]
  exact (Language.isFactorial_strictPowerFree (Fin k) _).le_growthRate_of_ratio_ge
    (Language.nil_mem_strictPowerFree (Fin k) _) (by linarith) (lowboundlemma2 hn hx hquad)

/-- Benchmark non-vacuity check for `lowboundlemma2` at `k = 5, n = 3, x = 2`:
`(3 / 2)^+`-free words over 5 letters satisfy `c_{i+1} ≥ 2 c_i`. -/
lemma lowboundlemma2_benchmark_five_three (i : ℕ) :
    (2 : ℝ) * ((Language.strictPowerFree (Fin 5) (3 / 2 : ℝ)).countOfLength i : ℝ) ≤
      ((Language.strictPowerFree (Fin 5) (3 / 2 : ℝ)).countOfLength (i + 1) : ℝ) := by
  have h32 : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) := by norm_num
  rw [h32]
  exact lowboundlemma2 (k := 5) (n := 3) (by omega) (x := 2) (by norm_num) (by norm_num) i

/-- Benchmark non-vacuity check for `le_strictPowerFreeGrowthRate_of_quad` at `k = 5, n = 3, x = 2`:
`2 ≤ α(5, (3 / 2)^+)`. -/
lemma two_le_strictPowerFreeGrowthRate_five_three_halves :
    2 ≤ Language.strictPowerFreeGrowthRate 5 (3 / 2 : ℝ) := by
  have h32 : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) := by norm_num
  rw [h32]
  exact le_strictPowerFreeGrowthRate_of_quad (k := 5) (n := 3) (by omega) (x := 2) (by norm_num)
    (by norm_num)

end SecondLowerBound

end Papers.arxiv_2008_05192
