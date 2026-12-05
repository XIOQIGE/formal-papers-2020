module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Sh. Tlyusten, V. B. Tlyachev, "On Cross
   Hyperoperatorial Migration of Properties, Related to Natural Number Division Operator",
   arXiv:2011.08118 (v1), https://arxiv.org/abs/2011.08118v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat

/-!
# Hyperoperator Hierarchy and Rank Multiplicators

This module formalizes Section 1 of V. Sh. Tlyusten and V. B. Tlyachev, *On Cross Hyperoperatorial
Migration of Properties, Related to Natural Number Division Operator* (`arXiv:2011.08118v1`), in
standard Lean axioms.

We define the rank signum seed `sgn`, the Goodstein-style hyperoperator hierarchy `hyperop` over
`ℕ` (corresponding to $\mathbb{N}_0 = \mathbb{N} \cup \{0\}$ in the source paper, where the paper
uses $\mathbb{N} = \{1, 2, \dots\}$), its left-inverse `hyperopInv` with respect to the right
operand, and the right-to-left rank-`r` multiplicator `rmul` on finite sequences of natural
numbers. Because Lean's `ℕ` includes `0`, the low-rank closed forms explicitly record the exact
positivity guards separating $\mathbb{N}$ from $\mathbb{N}_0$ together with concrete boundary
counterexamples at `0`.

## Main declarations

* `Papers.arxiv_2011_08118.sgn`: rank signum seed mapping `0 ↦ 0` and `r + 1 ↦ 1`.
* `Papers.arxiv_2011_08118.hyperop`: recursive hyperoperator `H_r(a, x)` of rank `r`.
* `Papers.arxiv_2011_08118.hyperop_one_eq_mul`,
  `Papers.arxiv_2011_08118.hyperop_two_eq_pow`: low-rank closed forms on positive integers and
  accompanying zero-boundary counterexamples.
* `Papers.arxiv_2011_08118.strictMono_hyperop_right`,
  `Papers.arxiv_2011_08118.strictMonoOn_hyperop_left`: strict monotonicity in the right and left
  operands together with growth bounds `left_lt_hyperop`, `right_lt_hyperop`, and `sgn_lt_hyperop`.
* `Papers.arxiv_2011_08118.hyperopInv`: left-inverse `H_r⁻¹(a, y)` of `hyperop r a`, recovering
  subtraction, exact division, and discrete base-`a` logarithm (`hyperopInv_two_eq_log`) for
  `r = 0, 1, 2`.
* `Papers.arxiv_2011_08118.rmul`: right-to-left rank-`r` multiplicator on `List ℕ`.
* `Papers.arxiv_2011_08118.hyperop_assoc_on_pos_iff`,
  `Papers.arxiv_2011_08118.hyperop_not_assoc_of_two_le`: associativity on positive integers holds
  in the hyperoperator hierarchy if and only if `r = 0` or `r = 1`.

## Source correspondence

* Recursive hyperoperator schema : `hyperop`, `hyperop_zero`,
  `hyperop_succ_zero`, `hyperop_succ_one`, `hyperop_succ_add_two`, `hyperop_succ_succ_of_one_le`,
  `hyperop_sgn_right`.
* Initial hyperoperator ranks : `hyperop_zero`, `hyperop_one_eq_mul`,
  `hyperop_one_zero_ne_mul`, `hyperop_two_eq_pow`, `hyperop_two_eq_pow_of_le_one`,
  `hyperop_two_zero_two_counterexample`.
* Left-inverse `H_r⁻¹(a, H_r(a, x)) = x` and ranks `r = 0, 1, 2`: `hyperopInv`,
  `hyperopInv_hyperop`, `hyperopInv_one_one_hyperop`, `hyperopInv_zero_eq_sub`,
  `hyperopInv_one_eq_div`, `hyperopInv_two_pow`, `hyperopInv_two_eq_log`.
* Rank-`r` multiplicator (Definition 1, ), associativity remark, and worked
  examples: `rmul`, `rmul_reverse_eq_foldr`, `rmul_zero_singleton`, `rmul_one_triple`,
  `rmul_two_triple`, `rmul_zero_eq_sum`, `rmul_one_eq_prod`, `hyperop_zero_assoc`,
  `hyperop_one_assoc`, `hyperop_not_assoc_of_two_le`, `hyperop_assoc_on_pos_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08118

/-! ### Rank signum seed -/

/-- Rank signum seed on `ℕ`, equal to `0` at rank `0` and `1` at every positive rank. This serves
as the right identity element of the rank-`r` hyperoperator and the empty-product seed of the
rank-`r` multiplicator. -/
def sgn : ℕ → ℕ
  | 0 => 0
  | _ + 1 => 1

/-- Conditional characterization of `sgn` as `0` at `r = 0` and `1` otherwise. -/
theorem sgn_def (r : ℕ) : sgn r = if r = 0 then 0 else 1 := by
  cases r <;> rfl

@[simp, grind =]
theorem sgn_zero : sgn 0 = 0 := by rfl

@[simp, grind =]
theorem sgn_succ (r : ℕ) : sgn (r + 1) = 1 := by rfl

@[simp, grind =]
theorem sgn_eq_zero_iff {r : ℕ} : sgn r = 0 ↔ r = 0 := by
  cases r <;> simp

/-- The rank signum equals `1` if and only if the rank is positive. -/
theorem sgn_eq_one_iff {r : ℕ} : sgn r = 1 ↔ 0 < r := by
  cases r <;> simp

/-- At any positive rank, `sgn r = 1`. -/
theorem sgn_of_pos {r : ℕ} (hr : 0 < r) : sgn r = 1 :=
  sgn_eq_one_iff.mpr hr

/-- The rank signum is bounded above by `1` for every rank `r`. -/
theorem sgn_le_one (r : ℕ) : sgn r ≤ 1 := by
  cases r <;> simp

/-- Characterization of `sgn r < n` by splitting into rank `0` (`0 < n`) and positive rank
(`1 < n`). -/
theorem sgn_lt_iff {r n : ℕ} : sgn r < n ↔ (r = 0 ∧ 0 < n) ∨ (0 < r ∧ 1 < n) := by
  cases r <;> simp

/-- Characterization of `sgn r ≤ n`: either `r = 0` or `1 ≤ n`. -/
theorem sgn_le_iff {r n : ℕ} : sgn r ≤ n ↔ r = 0 ∨ 1 ≤ n := by
  cases r <;> simp

/-! ### Recursive hyperoperator hierarchy -/

/-- The Goodstein-style hyperoperator `hyperop r a x` of rank `r` on natural numbers `a, x : ℕ`:
addition `a + x` at rank `0`, seeded at higher ranks `r + 1` by `hyperop (r + 1) a 0 = 1` and
`hyperop (r + 1) a 1 = a`, with step `hyperop (r + 1) a (x + 1) = hyperop r a (hyperop (r + 1) a x)`
for `1 ≤ x`. -/
def hyperop : ℕ → ℕ → ℕ → ℕ
  | 0, a, x => a + x
  | _ + 1, _, 0 => 1
  | _ + 1, a, 1 => a
  | r + 1, a, x + 2 => hyperop r a (hyperop (r + 1) a (x + 1))

@[simp, grind =]
theorem hyperop_zero (a x : ℕ) : hyperop 0 a x = a + x := by
  rw [hyperop]

@[simp, grind =]
theorem hyperop_succ_zero (r a : ℕ) : hyperop (r + 1) a 0 = 1 := by
  rw [hyperop]

@[simp, grind =]
theorem hyperop_succ_one (r a : ℕ) : hyperop (r + 1) a 1 = a := by
  rw [hyperop]

@[simp, grind =]
theorem hyperop_succ_add_two (r a x : ℕ) :
    hyperop (r + 1) a (x + 2) = hyperop r a (hyperop (r + 1) a (x + 1)) := by
  rw [hyperop]

/-- Recursive step of `hyperop (r + 1) a (x + 1)` whenever `1 ≤ x`. -/
theorem hyperop_succ_succ_of_one_le (r a : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    hyperop (r + 1) a (x + 1) = hyperop r a (hyperop (r + 1) a x) := by
  cases x with
  | zero => omega
  | succ k => exact hyperop_succ_add_two r a k

@[simp, grind =]
theorem hyperop_sgn_right (r a : ℕ) : hyperop r a (sgn r) = a := by
  cases r <;> simp

/-! ### Low-rank closed forms and zero-boundary counterexamples -/

/-- At rank `1`, `hyperop 1 a x` agrees with multiplication `a * x` for every positive `x`. -/
theorem hyperop_one_eq_mul (a : ℕ) {x : ℕ} (hx : 0 < x) : hyperop 1 a x = a * x := by
  induction x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [hyperop_succ_succ_of_one_le 0 a (Nat.succ_pos m), ih (Nat.succ_pos m),
        hyperop_zero, Nat.add_comm, ← Nat.mul_succ]

/-- At `x = 0`, `hyperop 1 a 0 = 1` differs from `a * 0 = 0` for every `a : ℕ`. -/
theorem hyperop_one_zero_ne_mul (a : ℕ) : hyperop 1 a 0 ≠ a * 0 := by
  simp

/-- Concrete counterexample showing `hyperop 1 2 0 ≠ 2 * 0` at the `x = 0` boundary. -/
theorem hyperop_one_two_zero_counterexample : hyperop 1 2 0 ≠ 2 * 0 :=
  hyperop_one_zero_ne_mul 2

/-- At rank `2`, `hyperop 2 a x` agrees with `a ^ x` for all `x : ℕ` whenever `0 < a`. -/
theorem hyperop_two_eq_pow {a : ℕ} (ha : 0 < a) (x : ℕ) : hyperop 2 a x = a ^ x := by
  induction x with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [hyperop_succ_succ_of_one_le 1 a (Nat.succ_pos m), ih,
        hyperop_one_eq_mul a (Nat.pow_pos ha), ← Nat.pow_add_one']

/-- At rank `2`, `hyperop 2 a x = a ^ x` holds for every base `a : ℕ` when `x ≤ 1`. -/
theorem hyperop_two_eq_pow_of_le_one (a : ℕ) {x : ℕ} (hx : x ≤ 1) : hyperop 2 a x = a ^ x := by
  cases x with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ m => omega

/-- Concrete counterexample showing `hyperop 2 0 2 = 1 ≠ 0 ^ 2` when the base is `0` and `x = 2`. -/
theorem hyperop_two_zero_two_counterexample : hyperop 2 0 2 ≠ 0 ^ 2 := by
  rw [hyperop_succ_add_two 1 0 0, hyperop_succ_one, hyperop_succ_zero]
  simp

@[simp, grind =]
theorem hyperop_one_left_of_two_le {r : ℕ} (hr : 2 ≤ r) (x : ℕ) : hyperop r 1 x = 1 := by
  match r, hr with
  | k + 2, _ =>
    induction x with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        rw [hyperop_succ_succ_of_one_le (k + 1) 1 (Nat.succ_pos m), ih, hyperop_succ_one]

/-- Every positive-rank hyperoperator maps `(2, 2)` to `4`. -/
theorem hyperop_two_two {r : ℕ} (hr : 0 < r) : hyperop r 2 2 = 4 := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [hyperop_succ_add_two 0 2 0, hyperop_succ_one, hyperop_zero]
    | succ m =>
      rw [hyperop_succ_add_two (m + 1) 2 0, hyperop_succ_one]
      exact ih (Nat.succ_pos m)

/-- At rank `3` (tetration), `hyperop 3 a (x + 1) = a ^ hyperop 3 a x` for `0 < a` and `1 ≤ x`. -/
theorem hyperop_three_succ_of_one_le {a : ℕ} (ha : 0 < a) {x : ℕ} (hx : 1 ≤ x) :
    hyperop 3 a (x + 1) = a ^ hyperop 3 a x := by
  rw [hyperop_succ_succ_of_one_le 2 a hx, hyperop_two_eq_pow ha]

/-! ### Positivity, strict monotonicity, growth bounds, and left-inverse -/

/-- For positive rank `r` and positive base `a`, `hyperop r a x` is positive for all `x : ℕ`. -/
theorem hyperop_pos_of_pos {r a : ℕ} (hr : 0 < r) (ha : 0 < a) (x : ℕ) :
    0 < hyperop r a x := by
  induction r generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      cases x with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simpa using ha
        | succ m =>
          rw [hyperop_succ_succ_of_one_le 0 a (Nat.succ_pos m), hyperop_zero]
          exact Nat.add_pos_left ha _
    | succ j =>
      cases x with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simpa using ha
        | succ m =>
          rw [hyperop_succ_succ_of_one_le (j + 1) a (Nat.succ_pos m)]
          exact ih (Nat.succ_pos j) _

/-- When both operands `a` and `x` are positive, `hyperop r a x` is positive at every rank `r`. -/
theorem hyperop_pos {r a x : ℕ} (ha : 0 < a) (hx : 0 < x) : 0 < hyperop r a x := by
  cases r with
  | zero =>
    rw [hyperop_zero]
    exact lt_trans ha (Nat.lt_add_of_pos_right hx)
  | succ k => exact hyperop_pos_of_pos (Nat.succ_pos k) ha x

/-- For any base `a > 1` and positive rank `r + 1`, `hyperop (r + 1) a x` strictly dominates `x`
for every `x : ℕ`. -/
theorem lt_hyperop_succ_of_one_lt (r : ℕ) {a : ℕ} (ha : 1 < a) (x : ℕ) :
    x < hyperop (r + 1) a x := by
  induction r generalizing x with
  | zero =>
    induction x with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simpa using ha
      | succ m =>
        rw [hyperop_succ_succ_of_one_le 0 a (Nat.le_add_left 1 m), hyperop_zero]
        omega
  | succ r ih_r =>
    induction x with
    | zero => simp
    | succ n ih_x =>
      cases n with
      | zero => simpa using ha
      | succ m =>
        rw [hyperop_succ_succ_of_one_le (r + 1) a (Nat.le_add_left 1 m)]
        have hstep := ih_r (hyperop (r + 1 + 1) a (m + 1))
        omega

/-- Whenever `sgn r < a`, the hyperoperator `hyperop r a` is strictly monotone in its right
operand on all of `ℕ`. -/
theorem strictMono_hyperop_right {r a : ℕ} (ha : sgn r < a) : StrictMono (hyperop r a) := by
  refine strictMono_nat_of_lt_succ fun x ↦ ?_
  cases r with
  | zero =>
    simp only [hyperop_zero]
    omega
  | succ r =>
    simp only [sgn_succ] at ha
    cases x with
    | zero => simpa using ha
    | succ m =>
      rw [hyperop_succ_succ_of_one_le r a (Nat.le_add_left 1 m)]
      cases r with
      | zero =>
        simp only [hyperop_zero]
        omega
      | succ j =>
        exact lt_hyperop_succ_of_one_lt j ha _

/-- Whenever `sgn r < a`, `hyperop r a` is injective in its right operand. -/
theorem hyperop_right_injective {r a : ℕ} (ha : sgn r < a) : Function.Injective (hyperop r a) :=
  (strictMono_hyperop_right ha).injective

/-- Under `sgn r < a`, `hyperop r a x = a` holds if and only if `x = sgn r`. -/
theorem hyperop_eq_self_iff {r a x : ℕ} (ha : sgn r < a) :
    hyperop r a x = a ↔ x = sgn r := by
  nth_rw 2 [← hyperop_sgn_right r a]
  exact (hyperop_right_injective ha).eq_iff

/-- When both operands strictly exceed `sgn r`, `hyperop r a x` strictly exceeds the left operand
`a`. -/
theorem left_lt_hyperop {r a x : ℕ} (ha : sgn r < a) (hx : sgn r < x) : a < hyperop r a x :=
  calc
    a = hyperop r a (sgn r) := (hyperop_sgn_right r a).symm
    _ < hyperop r a x := strictMono_hyperop_right ha hx

/-- When both operands strictly exceed `sgn r`, `hyperop r a x` strictly exceeds the right operand
`x`. -/
theorem right_lt_hyperop {r a x : ℕ} (ha : sgn r < a) (hx : sgn r < x) : x < hyperop r a x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have h1 : (sgn r).succ ≤ hyperop r a (sgn r) := by
      rw [hyperop_sgn_right]
      exact ha
    exact lt_of_le_of_lt h1 (strictMono_hyperop_right ha (Nat.lt_succ_self (sgn r)))
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep : hyperop r a ((sgn r).succ + d) < hyperop r a (((sgn r).succ + d) + 1) :=
      strictMono_hyperop_right ha (Nat.lt_succ_self ((sgn r).succ + d))
    omega

/-- When `sgn r < a` and `sgn r ≤ x`, the output `hyperop r a x` strictly exceeds `sgn r`. -/
theorem sgn_lt_hyperop {r a x : ℕ} (ha : sgn r < a) (hx : sgn r ≤ x) :
    sgn r < hyperop r a x :=
  calc
    sgn r < a := ha
    _ = hyperop r a (sgn r) := (hyperop_sgn_right r a).symm
    _ ≤ hyperop r a x := (strictMono_hyperop_right ha).monotone hx

/-- Strict monotonicity of `hyperop r · x` on positive left operands whenever `1 ≤ x`. -/
theorem hyperop_lt_hyperop_left {r a b x : ℕ} (ha : 0 < a) (hab : a < b) (hx : 1 ≤ x) :
    hyperop r a x < hyperop r b x := by
  have hb_sgn : ∀ k, sgn k < b := fun k ↦ lt_of_le_of_lt (sgn_le_one k) (lt_of_le_of_lt ha hab)
  induction r generalizing x with
  | zero =>
    simp only [hyperop_zero]
    omega
  | succ r ih_r =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
    induction k with
    | zero => simpa using hab
    | succ k ih_k =>
      rw [hyperop_succ_succ_of_one_le r a (Nat.succ_pos k),
        hyperop_succ_succ_of_one_le r b (Nat.succ_pos k)]
      have hu_pos : 1 ≤ hyperop (r + 1) a (k + 1) :=
        hyperop_pos_of_pos (Nat.succ_pos r) ha (k + 1)
      have h1 : hyperop r a (hyperop (r + 1) a (k + 1)) <
          hyperop r b (hyperop (r + 1) a (k + 1)) := ih_r hu_pos
      have h2 : hyperop r b (hyperop (r + 1) a (k + 1)) <
          hyperop r b (hyperop (r + 1) b (k + 1)) :=
        strictMono_hyperop_right (hb_sgn r) (ih_k (Nat.succ_pos k))
      exact lt_trans h1 h2

/-- For every rank `r` and right operand `x ≥ 1`, `a ↦ hyperop r a x` is strictly monotone on
`{a : ℕ | 0 < a}`. -/
theorem strictMonoOn_hyperop_left (r : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    StrictMonoOn (fun a ↦ hyperop r a x) {a : ℕ | 0 < a} :=
  fun _ ha _ _ hab ↦ hyperop_lt_hyperop_left ha hab hx

/-- Left-inverse `hyperopInv r a y` of `hyperop r a` with respect to the right operand, defined via
`sInf` over solutions `x` of `hyperop r a x = y` (restricting to `1 ≤ x` in the degenerate case
`r = 1 ∧ a = 1` where `hyperop 1 1 0 = hyperop 1 1 1 = 1`). -/
noncomputable def hyperopInv (r a y : ℕ) : ℕ :=
  sInf {x : ℕ | (r = 1 ∧ a = 1 → 1 ≤ x) ∧ hyperop r a x = y}

/-- Unfolding equation for `hyperopInv`. -/
theorem hyperopInv_def (r a y : ℕ) :
    hyperopInv r a y = sInf {x : ℕ | (r = 1 ∧ a = 1 → 1 ≤ x) ∧ hyperop r a x = y} := by
  rfl

@[simp, grind =]
theorem hyperopInv_hyperop {r a : ℕ} (ha : sgn r < a) (x : ℕ) :
    hyperopInv r a (hyperop r a x) = x := by
  have hx_mem : x ∈ {z : ℕ | (r = 1 ∧ a = 1 → 1 ≤ z) ∧ hyperop r a z = hyperop r a x} := by
    refine ⟨fun ⟨hr, ha1⟩ ↦ ?_, rfl⟩
    subst hr ha1
    simp at ha
  have hmem := Nat.sInf_mem ⟨x, hx_mem⟩
  exact hyperop_right_injective ha hmem.2

/-- At `r = 1, a = 1`, `hyperopInv 1 1` is a left inverse to `hyperop 1 1` on positive inputs
`1 ≤ x`. -/
theorem hyperopInv_one_one_hyperop {x : ℕ} (hx : 1 ≤ x) :
    hyperopInv 1 1 (hyperop 1 1 x) = x := by
  have hx_mem : x ∈ {z : ℕ | (1 = 1 ∧ 1 = 1 → 1 ≤ z) ∧ hyperop 1 1 z = hyperop 1 1 x} :=
    ⟨fun _ ↦ hx, rfl⟩
  have hmem := Nat.sInf_mem ⟨x, hx_mem⟩
  have hz_pos : 0 < hyperopInv 1 1 (hyperop 1 1 x) := hmem.1 ⟨rfl, rfl⟩
  have heq : hyperop 1 1 (hyperopInv 1 1 (hyperop 1 1 x)) = hyperop 1 1 x := hmem.2
  have h1 := hyperop_one_eq_mul 1 hz_pos
  have h2 := hyperop_one_eq_mul 1 hx
  omega

/-- At rank `0`, `hyperopInv 0 a y` recovers natural number subtraction `y - a` whenever `a ≤ y`. -/
theorem hyperopInv_zero_eq_sub {a y : ℕ} (hay : a ≤ y) : hyperopInv 0 a y = y - a := by
  have hmem0 : y - a ∈ {z : ℕ | (0 = 1 ∧ a = 1 → 1 ≤ z) ∧ hyperop 0 a z = y} := by
    refine ⟨by simp, ?_⟩
    rw [hyperop_zero, Nat.add_sub_of_le hay]
  have hmem := Nat.sInf_mem ⟨y - a, hmem0⟩
  have heq : hyperop 0 a (hyperopInv 0 a y) = y := hmem.2
  rw [hyperop_zero] at heq
  omega

/-- At rank `1`, `hyperopInv 1 a y` recovers exact integer division `y / a` whenever `0 < a`,
`0 < y`, and `a ∣ y`. -/
theorem hyperopInv_one_eq_div {a y : ℕ} (ha : 0 < a) (hy : 0 < y) (hdvd : a ∣ y) :
    hyperopInv 1 a y = y / a := by
  have hmul : a * (y / a) = y := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < y / a := by
    rcases Nat.eq_zero_or_pos (y / a) with h0 | hpos
    · rw [h0, Nat.mul_zero] at hmul
      omega
    · exact hpos
  have hmem0 : y / a ∈ {z : ℕ | (1 = 1 ∧ a = 1 → 1 ≤ z) ∧ hyperop 1 a z = y} :=
    ⟨fun _ ↦ hq_pos, by rw [hyperop_one_eq_mul a hq_pos, hmul]⟩
  have hmem := Nat.sInf_mem ⟨y / a, hmem0⟩
  have hz_pos : 0 < hyperopInv 1 a y := by
    rcases Nat.eq_zero_or_pos (hyperopInv 1 a y) with hz0 | hzpos
    · have hy1 : y = 1 := by
        have h := hmem.2
        change hyperop 1 a (hyperopInv 1 a y) = y at h
        rw [hz0, hyperop_succ_zero] at h
        exact h.symm
      subst hy1
      have ha1 : a = 1 := Nat.eq_one_of_dvd_one hdvd
      have hge1 : 1 ≤ hyperopInv 1 a 1 := hmem.1 ⟨rfl, ha1⟩
      omega
    · exact hzpos
  have heq : hyperop 1 a (hyperopInv 1 a y) = y := hmem.2
  rw [hyperop_one_eq_mul a hz_pos] at heq
  exact Nat.mul_left_cancel ha (heq.trans hmul.symm)

/-- At rank `2`, `hyperopInv 2 a (a ^ x)` agrees with the discrete base-`a` logarithm
`Nat.log a (a ^ x)` for every base `a > 1` and exponent `x : ℕ`. -/
theorem hyperopInv_two_pow {a : ℕ} (ha : 1 < a) (x : ℕ) :
    hyperopInv 2 a (a ^ x) = Nat.log a (a ^ x) := by
  have ha_pos : 0 < a := Nat.zero_lt_of_lt ha
  have ha_sgn : sgn 2 < a := by simpa using ha
  rw [← hyperop_two_eq_pow ha_pos x, hyperopInv_hyperop ha_sgn x, hyperop_two_eq_pow ha_pos x,
    Nat.log_pow ha x]

/-- At rank `2`, `hyperopInv 2 a y` recovers the discrete base-`a` logarithm `Nat.log a y`
whenever `1 < a` and `y` is a power of `a`. -/
theorem hyperopInv_two_eq_log {a y : ℕ} (ha : 1 < a) (hy : ∃ x, a ^ x = y) :
    hyperopInv 2 a y = Nat.log a y := by
  obtain ⟨x, rfl⟩ := hy
  exact hyperopInv_two_pow ha x

/-! ### Rank-`r` multiplicator -/

/-- The rank-`r` multiplicator `rmul r v` of a finite sequence `v = [v₁, …, vₙ]`, evaluating
`H_r(vₙ, H_r(vₙ₋₁, …, H_r(v₁, sgn r)…))` from right to left starting at `sgn r`. -/
def rmul (r : ℕ) (v : List ℕ) : ℕ :=
  v.foldl (fun acc x ↦ hyperop r x acc) (sgn r)

/-- Unfolding equation for `rmul` in terms of `List.foldl`. -/
theorem rmul_def (r : ℕ) (v : List ℕ) :
    rmul r v = v.foldl (fun acc x ↦ hyperop r x acc) (sgn r) := by
  rfl

@[simp, grind =]
theorem rmul_nil (r : ℕ) : rmul r [] = sgn r := by rfl

@[simp, grind =]
theorem rmul_singleton (r a : ℕ) : rmul r [a] = a := by
  simp [rmul]

@[simp, grind =]
theorem rmul_concat (r : ℕ) (v : List ℕ) (a : ℕ) :
    rmul r (v ++ [a]) = hyperop r a (rmul r v) := by
  simp [rmul]

/-- Rank-`r` multiplicator of a two-element list `[a, b]`. -/
theorem rmul_pair (r a b : ℕ) : rmul r [a, b] = hyperop r b a := by
  simp [rmul]

/-- Rank-`r` multiplicator of a three-element list `[a, b, c]`. -/
theorem rmul_triple (r a b c : ℕ) : rmul r [a, b, c] = hyperop r c (hyperop r b a) := by
  simp [rmul]

/-- Evaluating `rmul r` on `u.reverse` coincides with right-associated `List.foldr (hyperop r)`
seeded by `sgn r`. -/
theorem rmul_reverse_eq_foldr (r : ℕ) (u : List ℕ) :
    rmul r u.reverse = u.foldr (hyperop r) (sgn r) := by
  rw [rmul_def, List.foldl_reverse]

/-- Right-associated `List.foldr (hyperop r)` on `v.reverse` recovers `rmul r v`. -/
theorem foldr_reverse_eq_rmul (r : ℕ) (v : List ℕ) :
    v.reverse.foldr (hyperop r) (sgn r) = rmul r v := by
  rw [← rmul_reverse_eq_foldr, List.reverse_reverse]

/-- Peeling the outer operand from `rmul r (a :: u).reverse`. -/
theorem rmul_cons_reverse (r a : ℕ) (u : List ℕ) :
    rmul r (a :: u).reverse = hyperop r a (rmul r u.reverse) := by
  rw [List.reverse_cons, rmul_concat]

/-- Worked example at rank `0` for a singleton sequence `[v₁]`. -/
theorem rmul_zero_singleton (v₁ : ℕ) : rmul 0 [v₁] = v₁ :=
  rmul_singleton 0 v₁

/-- Worked example at rank `1` for `[v₁, v₂, v₃]` with `0 < v₁` and `0 < v₂`. -/
theorem rmul_one_triple {v₁ v₂ v₃ : ℕ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    rmul 1 [v₁, v₂, v₃] = v₃ * (v₂ * v₁) := by
  rw [rmul_triple, hyperop_one_eq_mul v₂ hv₁, hyperop_one_eq_mul v₃ (Nat.mul_pos hv₂ hv₁)]

/-- Worked example at rank `2` for `[v₁, v₂, v₃]` with `0 < v₂` and `0 < v₃`. -/
theorem rmul_two_triple {v₁ v₂ v₃ : ℕ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    rmul 2 [v₁, v₂, v₃] = v₃ ^ (v₂ ^ v₁) := by
  rw [rmul_triple, hyperop_two_eq_pow hv₂ v₁, hyperop_two_eq_pow hv₃ (v₂ ^ v₁)]

/-- At rank `0`, `rmul 0 v` equals the list sum `v.sum`. -/
theorem rmul_zero_eq_sum (v : List ℕ) : rmul 0 v = v.sum := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    rw [rmul_concat, ih, hyperop_zero, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
      Nat.add_comm]

private lemma list_prod_pos : ∀ {v : List ℕ}, (∀ a ∈ v, 0 < a) → 0 < v.prod
  | [], _ => by simp
  | a :: xs, hv =>
    Nat.mul_pos (hv a List.mem_cons_self)
      (list_prod_pos fun x hx ↦ hv x (List.mem_cons_of_mem a hx))

/-- At rank `1`, `rmul 1 v` equals the list product `v.prod` whenever every entry of `v` is
positive. -/
theorem rmul_one_eq_prod {v : List ℕ} (hv : ∀ a ∈ v, 0 < a) : rmul 1 v = v.prod := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    have hxs : ∀ x ∈ xs, 0 < x := fun x hx ↦ hv x (List.mem_append_left [a] hx)
    rw [rmul_concat, ih hxs, hyperop_one_eq_mul a (list_prod_pos hxs), List.prod_append,
      List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_comm]

/-- For any nonempty sequence `v` whose entries strictly exceed `sgn r`, `rmul r v` strictly
exceeds `sgn r`. -/
theorem sgn_lt_rmul {r : ℕ} {v : List ℕ} (hne : v ≠ []) (hv : ∀ a ∈ v, sgn r < a) :
    sgn r < rmul r v := by
  induction v using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton xs a ih =>
    have ha : sgn r < a := hv a (by simp)
    rw [rmul_concat]
    rcases eq_or_ne xs [] with rfl | hxs_ne
    · rw [rmul_nil]
      exact sgn_lt_hyperop ha le_rfl
    · have hxs : ∀ x ∈ xs, sgn r < x := fun x hx ↦ hv x (List.mem_append_left [a] hx)
      exact sgn_lt_hyperop ha (Nat.le_of_lt (ih hxs_ne hxs))

/-! ### Associativity across hyperoperator ranks -/

/-- Addition (`hyperop 0`) is associative on all of `ℕ`. -/
theorem hyperop_zero_assoc (a b c : ℕ) :
    hyperop 0 (hyperop 0 a b) c = hyperop 0 a (hyperop 0 b c) := by
  simp [Nat.add_assoc]

/-- Multiplication (`hyperop 1`) is associative whenever the second and third operands are
positive. -/
theorem hyperop_one_assoc {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    hyperop 1 (hyperop 1 a b) c = hyperop 1 a (hyperop 1 b c) := by
  rw [hyperop_one_eq_mul _ hc, hyperop_one_eq_mul a hb, hyperop_one_eq_mul b hc,
    hyperop_one_eq_mul a (Nat.mul_pos hb hc), Nat.mul_assoc]

/-- For every rank `r ≥ 2`, `hyperop r` fails to be associative on positive integers, witnessed by
`(2, 1, 2)` where the left-associated value is `4` and the right-associated value is `2`. -/
theorem hyperop_not_assoc_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    hyperop r (hyperop r 2 1) 2 ≠ hyperop r 2 (hyperop r 1 2) := by
  rw [hyperop_one_left_of_two_le hr 2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [hyperop_succ_one, hyperop_two_two (Nat.succ_pos (k + 1))]
  decide

/-- Over positive integers, `hyperop r` is associative if and only if `r = 0` (addition) or `r = 1`
(multiplication). -/
theorem hyperop_assoc_on_pos_iff {r : ℕ} :
    (∀ a > 0, ∀ b > 0, ∀ c > 0,
      hyperop r (hyperop r a b) c = hyperop r a (hyperop r b c)) ↔ r = 0 ∨ r = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hr
    have hr2 : 2 ≤ r := by omega
    exact hyperop_not_assoc_of_two_le hr2 (h 2 (by omega) 1 (by omega) 2 (by omega))
  · rintro (rfl | rfl)
    · intro a _ b _ c _
      exact hyperop_zero_assoc a b c
    · intro a _ b hb c hc
      exact hyperop_one_assoc hb hc

end Papers.arxiv_2011_08118
