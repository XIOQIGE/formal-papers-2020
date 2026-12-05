module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaijong Hwang, Christoph A. Marx, Joseph Seaward, Svetlana Jitomirskaya, and Maxim Olshanii,
"Growth of the Wang-Casati-Prosen counter in an integrable billiard", arXiv:2011.09467 (v4),
https://arxiv.org/abs/2011.09467, published in SciPost Phys. 14, 017 (2023),
https://doi.org/10.21468/SciPostPhys.14.2.017. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Dynamics.Circle.ConvergentError

/-!
# Wang-Casati-Prosen Counter Definitions, Rational Periodicity, and Convergent Bridges

This module formalizes the circle-rotation Wang-Casati-Prosen counter setup from Sections 3 and 5
of Hwang, Marx, Seaward, Jitomirskaya, and Olshanii (`arXiv:2011.09467v4`), together with rational
periodicity and continued-fraction convergent bridges into
`PaperLib.Dynamics.Circle.ConvergentError`.

## Main declarations

- `rotTraj`, `rotObsFun`, `rotObs`, `obsChi`, `rotObsProd`, `counterInc`, `counterSum`: the
  rotational trajectory `x_j^{(α)}`, interval indicator observable `f^{(β)}`, multiplier `χ`, sign
  product, counter increment `ε_j^{(α,β)}`, and cumulative counter `S_j^{(α,β)}`.
- `periodSign`, `rotTraj_add_of_rat`, `rotObs_add_of_rat`, `rotObsProd_add_of_rat`,
  `counterInc_add_of_rat`, `counterSum_add_of_rat`: period sign `η` and exact periodicity /
  sign-flip laws for rational rotations `α = p / q` (`1 ≤ q`).
- `counterSum_mul_of_periodSign_eq_one`, `counterSum_mul_of_periodSign_eq_neg_one`,
  `unbounded_counterSum_of_periodSign_eq_one`, `limsup_counterSum_of_periodSign_eq_one`:
  multi-period growth vs. bounded oscillation for rational rotations, including `EReal` `limsup`
  divergence when `periodSign = 1` and `counterSum ... q ≠ 0`.
- `convergent_eq_convNum_div_convDen`, `coprime_convNum_natAbs_convDen`,
  `convNum_pos_of_mem_Ioo`, `convNum_le_convDen_of_mem_Ioo`, `convNum_lt_convDen_of_mem_Ioo`,
  `convNum_zero_lt_convDen_of_mem_Ioo`: bridges connecting `Real.convergent`, `Dynamics.convNum`,
  and `Dynamics.convDen` for irrational `σ`.

## Source correspondence

- `Hwang_counter_to_arXiv_V12.tex` (`arXiv:2011.09467v4`):
  - Section 3 (lines 275–356, Eqs. (2)–(8)): `rotTraj`, `rotObsFun`, `rotObs`,
    `obsChi`, `rotObsProd`, `counterInc`, `counterSum` and their equational and sign APIs.
  - Section 5 (lines 629–691, Eqs. (14)–(15)):
    `periodSign`, `rotTraj_add_of_rat`, `rotObs_add_of_rat`, `rotObsProd_add_of_rat`,
    `counterInc_add_of_rat`, `counterSum_add_of_rat`, `counterSum_mul_of_periodSign_eq_one`,
    `counterSum_mul_of_periodSign_eq_neg_one`, `unbounded_counterSum_of_periodSign_eq_one`,
    `limsup_counterSum_of_periodSign_eq_one`, and the convergent bridges
    `convergent_eq_convNum_div_convDen`, `coprime_convNum_natAbs_convDen`,
    `convNum_pos_of_mem_Ioo`, `convNum_le_convDen_of_mem_Ioo`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09467

open Dynamics PaperLib.Dynamics

/-! ### Section 3: Rotational Trajectory, Observable, Increments, and Counter -/

/-- The `α`-rotational trajectory starting at `x₀` with step `α`, given by `rotTraj α x₀ 0 = x₀`
and `rotTraj α x₀ (j + 1) = Int.fract (rotTraj α x₀ j + α)`. -/
noncomputable def rotTraj (α x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | j + 1 => Int.fract (rotTraj α x₀ j + α)

/-- Definitional formula for `rotTraj α x₀ j`. -/
theorem rotTraj_def (α x₀ : ℝ) (j : ℕ) :
    rotTraj α x₀ j = match j with | 0 => x₀ | k + 1 => Int.fract (rotTraj α x₀ k + α) := by
  cases j <;> rfl

/-- Initial value `rotTraj α x₀ 0 = x₀`. -/
@[simp, grind =]
theorem rotTraj_zero (α x₀ : ℝ) : rotTraj α x₀ 0 = x₀ := rfl

/-- One-step recurrence `rotTraj α x₀ (j + 1) = Int.fract (rotTraj α x₀ j + α)`. -/
@[simp, grind =]
theorem rotTraj_succ (α x₀ : ℝ) (j : ℕ) :
    rotTraj α x₀ (j + 1) = Int.fract (rotTraj α x₀ j + α) := rfl

/-- Closed form `rotTraj α x₀ j = Int.fract (x₀ + j * α)` for initial conditions `x₀ ∈ [0, 1)`. -/
theorem rotTraj_eq_fract_add {α x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) (j : ℕ) :
    rotTraj α x₀ j = Int.fract (x₀ + (j : ℝ) * α) := by
  induction j with
  | zero =>
    rw [rotTraj_zero, Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr hx₀]
  | succ j ih =>
    have hsub : Int.fract (x₀ + (j : ℝ) * α) + α =
        (x₀ + ((j + 1 : ℕ) : ℝ) * α) + ((-⌊x₀ + (j : ℝ) * α⌋ : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [rotTraj_succ, ih, hsub, Int.fract_add_intCast]

/-- Nonnegativity of the rotational trajectory when `0 ≤ x₀`. -/
theorem rotTraj_nonneg {α x₀ : ℝ} (hx₀ : 0 ≤ x₀) (j : ℕ) : 0 ≤ rotTraj α x₀ j := by
  cases j with
  | zero => exact hx₀
  | succ j => exact Int.fract_nonneg _

/-- Strict upper bound `rotTraj α x₀ j < 1` when `x₀ < 1`. -/
theorem rotTraj_lt_one {α x₀ : ℝ} (hx₀ : x₀ < 1) (j : ℕ) : rotTraj α x₀ j < 1 := by
  cases j with
  | zero => exact hx₀
  | succ j => exact Int.fract_lt_one _

/-- Invariance of `[0, 1)` along the rotational trajectory `rotTraj α x₀` when `x₀ ∈ [0, 1)`. -/
theorem rotTraj_mem_Ico {α x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) (j : ℕ) :
    rotTraj α x₀ j ∈ Set.Ico 0 1 :=
  ⟨rotTraj_nonneg hx₀.1 j, rotTraj_lt_one hx₀.2 j⟩

/-- Observable `f^{(β)}(x)` equal to `1` when `x < β` and `-1` when `β ≤ x`. -/
noncomputable def rotObsFun (β x : ℝ) : ℤ :=
  if x < β then 1 else -1

/-- Definitional formula for `rotObsFun β x`. -/
theorem rotObsFun_def (β x : ℝ) : rotObsFun β x = if x < β then 1 else -1 := rfl

/-- `rotObsFun β x = 1` if and only if `x < β`. -/
@[simp, grind =]
theorem rotObsFun_eq_one_iff (β x : ℝ) : rotObsFun β x = 1 ↔ x < β := by
  rw [rotObsFun_def]
  split_ifs with h <;> simp [h]

/-- `rotObsFun β x = -1` if and only if `β ≤ x`. -/
@[simp, grind =]
theorem rotObsFun_eq_neg_one_iff (β x : ℝ) : rotObsFun β x = -1 ↔ β ≤ x := by
  rw [rotObsFun_def]
  split_ifs with h
  · simp [h]
  · simp [not_lt.mp h]

/-- `rotObsFun β x` always takes value `1` or `-1`. -/
theorem rotObsFun_eq_one_or_neg_one (β x : ℝ) :
    rotObsFun β x = 1 ∨ rotObsFun β x = -1 := by
  rw [rotObsFun_def]
  split_ifs <;> simp

/-- Squaring `rotObsFun β x` yields `1`. -/
@[simp, grind =]
theorem rotObsFun_sq (β x : ℝ) : rotObsFun β x ^ 2 = 1 := by
  rcases rotObsFun_eq_one_or_neg_one β x with h | h <;> simp [h]

/-- The absolute value of `rotObsFun β x` is `1`. -/
@[simp, grind =]
theorem rotObsFun_abs (β x : ℝ) : |rotObsFun β x| = 1 := by
  rcases rotObsFun_eq_one_or_neg_one β x with h | h <;> simp [h]

/-- Observable sequence `f_j^{(α, β)} := rotObsFun β (rotTraj α x₀ j)`. -/
noncomputable def rotObs (α β x₀ : ℝ) (j : ℕ) : ℤ :=
  rotObsFun β (rotTraj α x₀ j)

/-- Definitional formula for `rotObs α β x₀ j`. -/
theorem rotObs_def (α β x₀ : ℝ) (j : ℕ) :
    rotObs α β x₀ j = rotObsFun β (rotTraj α x₀ j) := rfl

/-- `rotObs α β x₀ j = 1` if and only if `rotTraj α x₀ j < β`. -/
@[simp, grind =]
theorem rotObs_eq_one_iff (α β x₀ : ℝ) (j : ℕ) :
    rotObs α β x₀ j = 1 ↔ rotTraj α x₀ j < β :=
  rotObsFun_eq_one_iff β (rotTraj α x₀ j)

/-- `rotObs α β x₀ j = -1` if and only if `β ≤ rotTraj α x₀ j`. -/
@[simp, grind =]
theorem rotObs_eq_neg_one_iff (α β x₀ : ℝ) (j : ℕ) :
    rotObs α β x₀ j = -1 ↔ β ≤ rotTraj α x₀ j :=
  rotObsFun_eq_neg_one_iff β (rotTraj α x₀ j)

/-- `rotObs α β x₀ j` always takes value `1` or `-1`. -/
theorem rotObs_eq_one_or_neg_one (α β x₀ : ℝ) (j : ℕ) :
    rotObs α β x₀ j = 1 ∨ rotObs α β x₀ j = -1 :=
  rotObsFun_eq_one_or_neg_one β (rotTraj α x₀ j)

/-- Squaring `rotObs α β x₀ j` yields `1`. -/
@[simp, grind =]
theorem rotObs_sq (α β x₀ : ℝ) (j : ℕ) : rotObs α β x₀ j ^ 2 = 1 :=
  rotObsFun_sq β (rotTraj α x₀ j)

/-- The absolute value of `rotObs α β x₀ j` is `1`. -/
@[simp, grind =]
theorem rotObs_abs (α β x₀ : ℝ) (j : ℕ) : |rotObs α β x₀ j| = 1 :=
  rotObsFun_abs β (rotTraj α x₀ j)

/-- Multiplier function `χ(f)` taking value `2` when `f = 1` and `1` otherwise. -/
def obsChi (f : ℤ) : ℤ :=
  if f = 1 then 2 else 1

/-- Definitional formula for `obsChi f`. -/
theorem obsChi_def (f : ℤ) : obsChi f = if f = 1 then 2 else 1 := rfl

/-- Evaluation of `obsChi` at `1`. -/
@[simp, grind =]
theorem obsChi_one : obsChi 1 = 2 := rfl

/-- Evaluation of `obsChi` at `-1`. -/
@[simp, grind =]
theorem obsChi_neg_one : obsChi (-1) = 1 := rfl

/-- `obsChi f` is strictly positive for all `f : ℤ`. -/
theorem obsChi_pos (f : ℤ) : 0 < obsChi f := by
  rw [obsChi_def]
  split_ifs <;> omega

/-- Cumulative sign product `∏_{j'=0}^j f_{j'}^{(α, β)}`. -/
noncomputable def rotObsProd (α β x₀ : ℝ) (j : ℕ) : ℤ :=
  ∏ j' ∈ Finset.range (j + 1), rotObs α β x₀ j'

/-- Definitional formula for `rotObsProd α β x₀ j`. -/
theorem rotObsProd_def (α β x₀ : ℝ) (j : ℕ) :
    rotObsProd α β x₀ j = ∏ j' ∈ Finset.range (j + 1), rotObs α β x₀ j' := rfl

/-- Base value `rotObsProd α β x₀ 0 = rotObs α β x₀ 0`. -/
@[simp, grind =]
theorem rotObsProd_zero (α β x₀ : ℝ) : rotObsProd α β x₀ 0 = rotObs α β x₀ 0 := by
  rw [rotObsProd_def, Finset.prod_range_one]

/-- One-step product recurrence
`rotObsProd α β x₀ (j + 1) = rotObsProd α β x₀ j * rotObs α β x₀ (j + 1)`. -/
theorem rotObsProd_succ (α β x₀ : ℝ) (j : ℕ) :
    rotObsProd α β x₀ (j + 1) = rotObsProd α β x₀ j * rotObs α β x₀ (j + 1) := by
  rw [rotObsProd_def, Finset.prod_range_succ, rotObsProd_def]

/-- `rotObsProd α β x₀ j` always takes value `1` or `-1`. -/
theorem rotObsProd_eq_one_or_neg_one (α β x₀ : ℝ) (j : ℕ) :
    rotObsProd α β x₀ j = 1 ∨ rotObsProd α β x₀ j = -1 := by
  induction j with
  | zero =>
    rw [rotObsProd_zero]
    exact rotObs_eq_one_or_neg_one α β x₀ 0
  | succ j ih =>
    rw [rotObsProd_succ]
    rcases ih with h | h <;> rcases rotObs_eq_one_or_neg_one α β x₀ (j + 1) with h' | h' <;>
      simp [h, h']

/-- Squaring `rotObsProd α β x₀ j` yields `1`. -/
@[simp, grind =]
theorem rotObsProd_sq (α β x₀ : ℝ) (j : ℕ) : rotObsProd α β x₀ j ^ 2 = 1 := by
  rcases rotObsProd_eq_one_or_neg_one α β x₀ j with h | h <;> simp [h]

/-- The absolute value of `rotObsProd α β x₀ j` is `1`. -/
@[simp, grind =]
theorem rotObsProd_abs (α β x₀ : ℝ) (j : ℕ) : |rotObsProd α β x₀ j| = 1 := by
  rcases rotObsProd_eq_one_or_neg_one α β x₀ j with h | h <;> simp [h]

/-- Counter increment `ε_j^{(α, β)} := obsChi (rotObs α β x₀ j) * rotObsProd α β x₀ j`. -/
noncomputable def counterInc (α β x₀ : ℝ) (j : ℕ) : ℤ :=
  obsChi (rotObs α β x₀ j) * rotObsProd α β x₀ j

/-- Definitional formula for `counterInc α β x₀ j`. -/
theorem counterInc_def (α β x₀ : ℝ) (j : ℕ) :
    counterInc α β x₀ j = obsChi (rotObs α β x₀ j) * rotObsProd α β x₀ j := rfl

/-- When `rotObs α β x₀ j = 1`, `counterInc α β x₀ j = 2 * rotObsProd α β x₀ j`. -/
theorem counterInc_eq_of_eq_one {α β x₀ : ℝ} {j : ℕ} (h : rotObs α β x₀ j = 1) :
    counterInc α β x₀ j = 2 * rotObsProd α β x₀ j := by
  rw [counterInc_def, h, obsChi_one]

/-- When `rotObs α β x₀ j = -1`, `counterInc α β x₀ j = rotObsProd α β x₀ j`. -/
theorem counterInc_eq_of_eq_neg_one {α β x₀ : ℝ} {j : ℕ} (h : rotObs α β x₀ j = -1) :
    counterInc α β x₀ j = rotObsProd α β x₀ j := by
  rw [counterInc_def, h, obsChi_neg_one, one_mul]

/-- Every counter increment `counterInc α β x₀ j` is nonzero. -/
theorem counterInc_ne_zero (α β x₀ : ℝ) (j : ℕ) : counterInc α β x₀ j ≠ 0 := by
  rw [counterInc_def]
  refine mul_ne_zero (obsChi_pos _).ne' ?_
  rcases rotObsProd_eq_one_or_neg_one α β x₀ j with h | h <;> simp [h]

/-- The integer sign `Int.sign (counterInc α β x₀ j)` equals `rotObsProd α β x₀ j`. -/
theorem sign_counterInc_eq_rotObsProd (α β x₀ : ℝ) (j : ℕ) :
    Int.sign (counterInc α β x₀ j) = rotObsProd α β x₀ j := by
  rw [counterInc_def]
  rcases rotObsProd_eq_one_or_neg_one α β x₀ j with h | h
  · rw [h, mul_one]
    exact Int.sign_eq_one_of_pos (obsChi_pos _)
  · rw [h, mul_neg_one]
    exact Int.sign_eq_neg_one_of_neg (neg_lt_zero.mpr (obsChi_pos _))

/-- Wang-Casati-Prosen counter `S_j^{(α, β)} := ∑_{j'=0}^{j-1} ε_{j'}^{(α, β)}`. -/
noncomputable def counterSum (α β x₀ : ℝ) (j : ℕ) : ℤ :=
  ∑ j' ∈ Finset.range j, counterInc α β x₀ j'

/-- Definitional formula for `counterSum α β x₀ j`. -/
theorem counterSum_def (α β x₀ : ℝ) (j : ℕ) :
    counterSum α β x₀ j = ∑ j' ∈ Finset.range j, counterInc α β x₀ j' := rfl

/-- Initial counter value `counterSum α β x₀ 0 = 0`. -/
@[simp, grind =]
theorem counterSum_zero (α β x₀ : ℝ) : counterSum α β x₀ 0 = 0 := by
  rw [counterSum_def, Finset.range_zero, Finset.sum_empty]

/-- One-step counter recurrence
`counterSum α β x₀ (j + 1) = counterSum α β x₀ j + counterInc α β x₀ j`. -/
@[simp, grind =]
theorem counterSum_succ (α β x₀ : ℝ) (j : ℕ) :
    counterSum α β x₀ (j + 1) = counterSum α β x₀ j + counterInc α β x₀ j := by
  rw [counterSum_def, Finset.sum_range_succ, counterSum_def]

/-! ### Section 5: Periodicity of Rational Rotations and Auxiliary Growth -/

/-- Period sign `∏_{j=0}^{q-1} f_j^{(α, β)}` over a block of length `q`. -/
noncomputable def periodSign (α β x₀ : ℝ) (q : ℕ) : ℤ :=
  ∏ j ∈ Finset.range q, rotObs α β x₀ j

/-- Definitional formula for `periodSign α β x₀ q`. -/
theorem periodSign_def (α β x₀ : ℝ) (q : ℕ) :
    periodSign α β x₀ q = ∏ j ∈ Finset.range q, rotObs α β x₀ j := rfl

/-- `periodSign α β x₀ q` always takes value `1` or `-1`. -/
theorem periodSign_eq_one_or_neg_one (α β x₀ : ℝ) (q : ℕ) :
    periodSign α β x₀ q = 1 ∨ periodSign α β x₀ q = -1 := by
  induction q with
  | zero =>
    left
    rw [periodSign_def, Finset.range_zero, Finset.prod_empty]
  | succ q ih =>
    rw [periodSign_def, Finset.prod_range_succ, ← periodSign_def]
    rcases ih with h | h <;> rcases rotObs_eq_one_or_neg_one α β x₀ q with h' | h' <;>
      simp [h, h']

/-- For `1 ≤ q`, `periodSign α β x₀ q` coincides with `rotObsProd α β x₀ (q - 1)`. -/
theorem periodSign_eq_rotObsProd {α β x₀ : ℝ} {q : ℕ} (hq : 1 ≤ q) :
    periodSign α β x₀ q = rotObsProd α β x₀ (q - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [periodSign_def, rotObsProd_def, Nat.add_sub_cancel]

/-- For `1 ≤ q`, `periodSign α β x₀ q` coincides with `Int.sign (counterInc α β x₀ (q - 1))`. -/
theorem periodSign_eq_sign_counterInc {α β x₀ : ℝ} {q : ℕ} (hq : 1 ≤ q) :
    periodSign α β x₀ q = Int.sign (counterInc α β x₀ (q - 1)) := by
  rw [periodSign_eq_rotObsProd hq, sign_counterInc_eq_rotObsProd]

/-- For any rational rotation `(p : ℝ) / q` (`1 ≤ q`) and `x₀ ∈ [0, 1)`, the trajectory is
`q`-periodic. -/
theorem rotTraj_add_of_rat {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    (j : ℕ) :
    rotTraj ((p : ℝ) / q) x₀ (j + q) = rotTraj ((p : ℝ) / q) x₀ j := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [rotTraj_eq_fract_add hx₀ (j + q), rotTraj_eq_fract_add hx₀ j, Nat.cast_add, add_mul,
    mul_div_cancel₀ _ hq0, ← add_assoc, Int.fract_add_intCast]

/-- For any rational rotation `(p : ℝ) / q` (`1 ≤ q`) and `x₀ ∈ [0, 1)`, the observable sequence is
`q`-periodic. -/
theorem rotObs_add_of_rat {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {β x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    (j : ℕ) :
    rotObs ((p : ℝ) / q) β x₀ (j + q) = rotObs ((p : ℝ) / q) β x₀ j := by
  rw [rotObs_def, rotObs_def, rotTraj_add_of_rat hq hx₀]

/-- For any rational rotation `(p : ℝ) / q` (`1 ≤ q`) and `x₀ ∈ [0, 1)`, shifting `rotObsProd` by
`q` multiplies by `periodSign ((p : ℝ) / q) β x₀ q`. -/
theorem rotObsProd_add_of_rat {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {β x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    (j : ℕ) :
    rotObsProd ((p : ℝ) / q) β x₀ (j + q) =
      periodSign ((p : ℝ) / q) β x₀ q * rotObsProd ((p : ℝ) / q) β x₀ j := by
  rw [rotObsProd_def, show j + q + 1 = q + (j + 1) by omega, Finset.prod_range_add,
    ← periodSign_def]
  congr 1
  rw [rotObsProd_def]
  refine Finset.prod_congr rfl fun j' _ ↦ ?_
  rw [add_comm q j', rotObs_add_of_rat hq hx₀]

/-- For any rational rotation `(p : ℝ) / q` (`1 ≤ q`) and `x₀ ∈ [0, 1)`, the counter increment is
`q`-periodic when `periodSign = 1` and `q`-antiperiodic when `periodSign = -1`. -/
theorem counterInc_add_of_rat {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {β x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    (j : ℕ) :
    counterInc ((p : ℝ) / q) β x₀ (j + q) =
      periodSign ((p : ℝ) / q) β x₀ q * counterInc ((p : ℝ) / q) β x₀ j := by
  rw [counterInc_def, counterInc_def, rotObs_add_of_rat hq hx₀, rotObsProd_add_of_rat hq hx₀]
  ring

/-- Period shift law for the counter along a rational rotation `(p : ℝ) / q` (`1 ≤ q`) with
`x₀ ∈ [0, 1)`. -/
theorem counterSum_add_of_rat {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {β x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    (j : ℕ) :
    counterSum ((p : ℝ) / q) β x₀ (j + q) =
      counterSum ((p : ℝ) / q) β x₀ q +
        periodSign ((p : ℝ) / q) β x₀ q * counterSum ((p : ℝ) / q) β x₀ j := by
  rw [counterSum_def, add_comm j q, Finset.sum_range_add, ← counterSum_def]
  congr 1
  calc
    ∑ x ∈ Finset.range j, counterInc ((p : ℝ) / q) β x₀ (q + x)
      = ∑ x ∈ Finset.range j,
          (periodSign ((p : ℝ) / q) β x₀ q * counterInc ((p : ℝ) / q) β x₀ x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [add_comm q x, counterInc_add_of_rat hq hx₀]
    _ = periodSign ((p : ℝ) / q) β x₀ q * counterSum ((p : ℝ) / q) β x₀ j := by
          rw [← Finset.mul_sum, counterSum_def]

/-- Linear growth `S_{N q} = N * S_q` along period multiples for a rational rotation `(p : ℝ) / q`
(`1 ≤ q`) with `x₀ ∈ [0, 1)` when `periodSign = 1`. -/
theorem counterSum_mul_of_periodSign_eq_one {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {β x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hsign : periodSign ((p : ℝ) / q) β x₀ q = 1) (N : ℕ) :
    counterSum ((p : ℝ) / q) β x₀ (N * q) = (N : ℤ) * counterSum ((p : ℝ) / q) β x₀ q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, counterSum_add_of_rat hq hx₀, hsign, one_mul, ih]
    push_cast
    ring

/-- Bounded period-multiple oscillation `S_{N q} = (if Even N then 0 else 1) * S_q` for a rational
rotation `(p : ℝ) / q` (`1 ≤ q`) with `x₀ ∈ [0, 1)` when `periodSign = -1`. -/
theorem counterSum_mul_of_periodSign_eq_neg_one {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {β x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hsign : periodSign ((p : ℝ) / q) β x₀ q = -1) (N : ℕ) :
    counterSum ((p : ℝ) / q) β x₀ (N * q) =
      (if Even N then 0 else 1) * counterSum ((p : ℝ) / q) β x₀ q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, counterSum_add_of_rat hq hx₀, hsign, ih]
    by_cases hN : Even N
    · have hN1 : ¬ Even (N + 1) := by simpa [Nat.even_add_one] using hN
      simp [hN, hN1]
    · have hN1 : Even (N + 1) := Nat.even_add_one.mpr hN
      simp [hN, hN1]

/-- If `periodSign = 1` and `counterSum ... q ≠ 0` for a rational rotation `(p : ℝ) / q` (`1 ≤ q`)
with `x₀ ∈ [0, 1)`, then `counterSum` takes arbitrarily large absolute values. -/
theorem unbounded_counterSum_of_periodSign_eq_one {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {β x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hsign : periodSign ((p : ℝ) / q) β x₀ q = 1)
    (hne : counterSum ((p : ℝ) / q) β x₀ q ≠ 0) (M : ℕ) :
    ∃ j : ℕ, M < (counterSum ((p : ℝ) / q) β x₀ j).natAbs := by
  refine ⟨(M + 1) * q, ?_⟩
  rw [counterSum_mul_of_periodSign_eq_one hq hx₀ hsign (M + 1), Int.natAbs_mul,
    Int.natAbs_natCast]
  have hpos : 1 ≤ (counterSum ((p : ℝ) / q) β x₀ q).natAbs := Int.natAbs_pos.mpr hne
  nlinarith

/-- If `periodSign = 1` and `counterSum ... q ≠ 0` for a rational rotation `(p : ℝ) / q` (`1 ≤ q`)
with `x₀ ∈ [0, 1)`, then the `EReal` `limsup` of `|(counterSum ... j)|` is `⊤`. -/
theorem limsup_counterSum_of_periodSign_eq_one {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {β x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hsign : periodSign ((p : ℝ) / q) β x₀ q = 1)
    (hne : counterSum ((p : ℝ) / q) β x₀ q ≠ 0) :
    Filter.limsup (fun j ↦ ((counterSum ((p : ℝ) / q) β x₀ j).natAbs : EReal))
      Filter.atTop = ⊤ := by
  rw [← top_le_iff, Filter.le_limsup_iff]
  intro y hy
  rw [Filter.frequently_atTop]
  intro j₀
  induction y using EReal.rec with
  | bot => exact ⟨j₀, le_rfl, by rw [← EReal.coe_natCast]; exact EReal.bot_lt_coe _⟩
  | top => exact absurd hy (lt_irrefl ⊤)
  | coe r =>
    obtain ⟨M, hM⟩ := exists_nat_gt r
    refine ⟨(max j₀ M + 1) * q, ?_, ?_⟩
    · exact (le_max_left j₀ M).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hq))
    · rw [counterSum_mul_of_periodSign_eq_one hq hx₀ hsign (max j₀ M + 1),
        Int.natAbs_mul, Int.natAbs_natCast]
      have hpos : 1 ≤ (counterSum ((p : ℝ) / q) β x₀ q).natAbs := Int.natAbs_pos.mpr hne
      have hgt :
          r < (((max j₀ M + 1) * (counterSum ((p : ℝ) / q) β x₀ q).natAbs : ℕ) : ℝ) := by
        have hnat : M < (max j₀ M + 1) * (counterSum ((p : ℝ) / q) β x₀ q).natAbs := by
          have := le_max_right j₀ M
          nlinarith
        exact hM.trans (Nat.cast_lt.mpr hnat)
      rw [← EReal.coe_natCast]
      exact EReal.coe_lt_coe hgt

/-! ### Bridges to `PaperLib.Dynamics.Circle.ConvergentError` -/

/-- For irrational `σ`, the `n`-th convergent cast to `ℝ` equals `convNum σ n / convDen σ n`. -/
theorem convergent_eq_convNum_div_convDen {σ : ℝ} (hσ : Irrational σ) (n : ℕ) :
    (σ.convergent n : ℝ) = (convNum σ n : ℝ) / (convDen σ n : ℝ) := by
  rw [Rat.cast_def, ← convNum_eq_num_convergent hσ n, den_convergent_eq_convDen hσ n]

/-- For irrational `σ`, `(convNum σ n).natAbs` and `convDen σ n` are coprime. -/
theorem coprime_convNum_natAbs_convDen {σ : ℝ} (hσ : Irrational σ) (n : ℕ) :
    Nat.Coprime (convNum σ n).natAbs (convDen σ n) := by
  rw [convNum_eq_num_convergent hσ n, ← den_convergent_eq_convDen hσ n]
  exact (σ.convergent n).reduced

/-- For `σ ∈ (0, 1)`, the `0`-th convergent numerator `convNum σ 0` is `0`. -/
theorem convNum_zero_eq_zero_of_mem_Ioo {σ : ℝ} (hσ01 : σ ∈ Set.Ioo 0 1) :
    convNum σ 0 = 0 := by
  rw [convNum_zero, cfPartQuot_zero]
  exact Int.floor_eq_zero_iff.mpr ⟨hσ01.1.le, hσ01.2⟩

/-- For `σ ∈ (0, 1)`, the `1`-st convergent numerator `convNum σ 1` is `1`. -/
theorem convNum_one_eq_one_of_mem_Ioo {σ : ℝ} (hσ01 : σ ∈ Set.Ioo 0 1) :
    convNum σ 1 = 1 := by
  rw [convNum_one, ← convNum_zero, convNum_zero_eq_zero_of_mem_Ioo hσ01]
  ring

/-- For irrational `σ ∈ (0, 1)` and every `n : ℕ`, `0 ≤ convNum σ n`. -/
theorem convNum_nonneg_of_mem_Ioo {σ : ℝ} (hσ : Irrational σ) (hσ01 : σ ∈ Set.Ioo 0 1)
    (n : ℕ) : 0 ≤ convNum σ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [convNum_zero_eq_zero_of_mem_Ioo hσ01]
    · rw [convNum_one_eq_one_of_mem_Ioo hσ01]
      omega
    · rw [convNum_add_two]
      have ha : 1 ≤ cfPartQuot σ (k + 2) := one_le_cfPartQuot_succ hσ (k + 1)
      have h1 : 0 ≤ convNum σ (k + 1) := ih (k + 1) (by omega)
      have h0 : 0 ≤ convNum σ k := ih k (by omega)
      nlinarith

/-- For irrational `σ ∈ (0, 1)` and `1 ≤ n`, the convergent numerator `convNum σ n` is strictly
positive. -/
theorem convNum_pos_of_mem_Ioo {σ : ℝ} (hσ : Irrational σ) (hσ01 : σ ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 < convNum σ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    rw [zero_add, convNum_one_eq_one_of_mem_Ioo hσ01]
    omega
  | succ k =>
    rw [show k + 1 + 1 = k + 2 by omega, convNum_add_two]
    have ha : 1 ≤ cfPartQuot σ (k + 2) := one_le_cfPartQuot_succ hσ (k + 1)
    have h1 : 0 < convNum σ (k + 1) := convNum_pos_of_mem_Ioo hσ hσ01 (by omega)
    have h0 : 0 ≤ convNum σ k := convNum_nonneg_of_mem_Ioo hσ hσ01 k
    nlinarith

private lemma convNum_lt_and_le_convDen_of_mem_Ioo {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) (n : ℕ) :
    (n ≠ 1 → convNum σ n < (convDen σ n : ℤ)) ∧ convNum σ n ≤ (convDen σ n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [convNum_zero_eq_zero_of_mem_Ioo hσ01, convDen_zero]
      exact ⟨fun _ ↦ by omega, by omega⟩
    · rw [convNum_one_eq_one_of_mem_Ioo hσ01]
      have hq : 1 ≤ convDen σ 1 := one_le_convDen hσ 1
      exact ⟨fun hne ↦ absurd rfl hne, by exact_mod_cast hq⟩
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hstrict : convNum σ (k + 2) < (convDen σ (k + 2) : ℤ) := by
        rw [convNum_add_two, convDen_add_two]
        have ha1 : 1 ≤ cfPartQuot σ (k + 2) := one_le_cfPartQuot_succ hσ (k + 1)
        have ha_eq : cfPartQuot σ (k + 2) = (cfPartQuotNat σ (k + 2) : ℤ) := by
          rw [cfPartQuotNat_def]
          omega
        rw [ha_eq]
        have haNat : (1 : ℤ) ≤ (cfPartQuotNat σ (k + 2) : ℤ) := by
          exact_mod_cast one_le_cfPartQuotNat_succ hσ (k + 1)
        push_cast
        rcases eq_or_ne k 0 with rfl | hk0
        · have h0lt := ih0.1 (by omega)
          have h1le := ih1.2
          have hq1pos : (0 : ℤ) < (convDen σ 1 : ℤ) := by
            exact_mod_cast one_le_convDen hσ 1
          nlinarith
        · have h1lt := ih1.1 (by omega)
          have h0le := ih0.2
          nlinarith
      exact ⟨fun _ ↦ hstrict, hstrict.le⟩

/-- For `σ ∈ (0, 1)`, `convNum σ 0 < convDen σ 0`. -/
theorem convNum_zero_lt_convDen_of_mem_Ioo {σ : ℝ} (hσ01 : σ ∈ Set.Ioo 0 1) :
    convNum σ 0 < (convDen σ 0 : ℤ) := by
  rw [convNum_zero_eq_zero_of_mem_Ioo hσ01, convDen_zero]
  omega

/-- For irrational `σ ∈ (0, 1)` and `2 ≤ n`, `convNum σ n < convDen σ n`. -/
theorem convNum_lt_convDen_of_mem_Ioo {σ : ℝ} (hσ : Irrational σ) (hσ01 : σ ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 2 ≤ n) : convNum σ n < (convDen σ n : ℤ) :=
  (convNum_lt_and_le_convDen_of_mem_Ioo hσ hσ01 n).1 (by omega)

/-- For irrational `σ ∈ (0, 1)` and every `n : ℕ`, `convNum σ n ≤ convDen σ n`. -/
theorem convNum_le_convDen_of_mem_Ioo {σ : ℝ} (hσ : Irrational σ) (hσ01 : σ ∈ Set.Ioo 0 1)
    (n : ℕ) : convNum σ n ≤ (convDen σ n : ℤ) :=
  (convNum_lt_and_le_convDen_of_mem_Ioo hσ hσ01 n).2

end Papers.arxiv_2011_09467
