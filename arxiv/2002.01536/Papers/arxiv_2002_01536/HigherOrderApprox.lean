module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2002_01536.Defs

/-!
# Higher-Order Asymptotic Switching Approximation (`arXiv:2002.01536`, Section 4)

Formalizes the higher-order approximation method of Mohamed Salman,
*"The utilization of total mass to determine the switching points in the symmetric boundary
control of a diffusion problem"*, `arXiv:2002.01536`, Section 4 (`eq:4.0`–`eq:4.9`):

- Asymmetric mass thresholds $M = 1 - \frac{8}{\pi^2}\alpha$ and $m = \frac{8}{\pi^2}\beta$
  (`eq:4.0`), derived by retaining the full steady-state series
  $8\sum_{k=0}^\infty \lambda_{2k+1}^{-2} = 1$ while truncating the transient modes at $k = 0$.
- Closed-form higher-order switching points $t_n$ (`eq:4.1`–`eq:4.7`), their explicit exponential
  identities $e^{-\pi^2 t_n}$, and strict monotonicity $0 = t_0 < t_1 < t_2 < \cdots$ for
  $\alpha > 0$, $\beta > 0$, $\alpha + \beta < 1$.
- Inductive verification that the higher-order truncated total mass hits $M$ at every odd
  switching time $t_{2n+1}$ and hits $m$ at every even switching time $t_{2n+2}$ (`n ≥ 0`).
- Explicit alternating switching intervals
  $t_{2n} - t_{2n-1} = \frac{1}{\pi^2}\ln\frac{1-\alpha}{\beta}$ (`eq:4.8`) and
  $t_{2n+1} - t_{2n} = \frac{1}{\pi^2}\ln\frac{1-\beta}{\alpha}$ (`eq:4.9`), together with their
  reduction to the symmetric Section 3 interval when $\alpha = \beta$.
-/

public section

namespace Papers.arxiv_2002_01536

open scoped BigOperators

/-! ### Asymmetric Mass Thresholds (`eq:4.0`) -/

/-- Upper mass threshold $M = 1 - \frac{8}{\pi^2}\alpha$ (`eq:4.0`). -/
noncomputable def higherOrderUpper (α : ℝ) : ℝ :=
  1 - (8 / Real.pi ^ 2) * α

/-- Lower mass threshold $m = \frac{8}{\pi^2}\beta$ (`eq:4.0`). -/
noncomputable def higherOrderLower (β : ℝ) : ℝ :=
  (8 / Real.pi ^ 2) * β

/-- Definitional unfolding of `higherOrderUpper`. -/
lemma higherOrderUpper_def (α : ℝ) :
    higherOrderUpper α = 1 - (8 / Real.pi ^ 2) * α := by
  unfold higherOrderUpper; rfl

/-- Definitional unfolding of `higherOrderLower`. -/
lemma higherOrderLower_def (β : ℝ) :
    higherOrderLower β = (8 / Real.pi ^ 2) * β := by
  unfold higherOrderLower; rfl

/-- Series representation of the upper threshold (`eq:4.0`):
$8\left(\sum_{k=0}^\infty \lambda_{2k+1}^{-2} - \frac{\alpha}{\lambda_1^2}\right) = M$. -/
theorem higherOrderUpper_eq_series (α : ℝ) :
    8 * (∑' k : ℕ, 1 / (oddEigenval k) ^ 2 - α / (oddEigenval 0) ^ 2) =
      higherOrderUpper α := by
  rw [mul_sub, eight_mul_tsum_inv_oddEigenval_sq, oddEigenval_zero, higherOrderUpper_def]
  ring

/-- Ordering $0 < m < M < 1$ of the asymmetric thresholds whenever $\alpha, \beta > 0$ and
$\alpha + \beta < 1$. -/
lemma higherOrderThresholds_ordered {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β < 1) :
    0 < higherOrderLower β ∧ higherOrderLower β < higherOrderUpper α ∧ higherOrderUpper α < 1 := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (8 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi_sq_pos : 0 < Real.pi ^ 2 := by positivity
  have hcoeff_pos : 0 < 8 / Real.pi ^ 2 := by positivity
  have hcoeff_lt : 8 / Real.pi ^ 2 < 1 := (div_lt_one hpi_sq_pos).mpr hpi_sq
  rw [higherOrderLower_def, higherOrderUpper_def]
  refine ⟨mul_pos hcoeff_pos hβ, ?_, ?_⟩
  · have hmul : (8 / Real.pi ^ 2) * (α + β) < 1 := by
      calc
        (8 / Real.pi ^ 2) * (α + β) < 1 * 1 := by nlinarith
        _ = 1 := one_mul 1
    linarith
  · have hpos : 0 < (8 / Real.pi ^ 2) * α := mul_pos hcoeff_pos hα
    linarith

/-! ### Closed-Form Higher-Order Switching Points (`eq:4.1`–`eq:4.7`) -/

/-- Closed-form higher-order switching points $t_n$ (`eq:4.6`–`eq:4.7`), with $t_0 = 0$,
$$t_{2k+1} = \frac{1}{\pi^2}\ln\frac{(1-\alpha)^k(1-\beta)^k}{\alpha^{k+1}\beta^k}, \qquad
t_{2k+2} = \frac{1}{\pi^2}\ln\frac{(1-\alpha)^{k+1}(1-\beta)^k}{\alpha^{k+1}\beta^{k+1}}.$$ -/
noncomputable def higherOrderSwitchTime (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let k := n / 2
    if Even n then
      (1 / Real.pi ^ 2) * Real.log (((1 - α) ^ k * (1 - β) ^ k) / (α ^ (k + 1) * β ^ k))
    else
      (1 / Real.pi ^ 2) *
        Real.log (((1 - α) ^ (k + 1) * (1 - β) ^ k) / (α ^ (k + 1) * β ^ (k + 1)))

@[simp]
theorem higherOrderSwitchTime_zero (α β : ℝ) :
    higherOrderSwitchTime α β 0 = 0 := by
  simp [higherOrderSwitchTime]

@[simp]
theorem higherOrderSwitchTime_odd (α β : ℝ) (k : ℕ) :
    higherOrderSwitchTime α β (2 * k + 1) =
      (1 / Real.pi ^ 2) * Real.log (((1 - α) ^ k * (1 - β) ^ k) / (α ^ (k + 1) * β ^ k)) := by
  simp [higherOrderSwitchTime]

@[simp]
theorem higherOrderSwitchTime_even_succ (α β : ℝ) (k : ℕ) :
    higherOrderSwitchTime α β (2 * k + 2) =
      (1 / Real.pi ^ 2) *
        Real.log (((1 - α) ^ (k + 1) * (1 - β) ^ k) / (α ^ (k + 1) * β ^ (k + 1))) := by
  have h1 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hodd : ¬ Even (2 * k + 1) := by simp
  rw [h1]
  simp [higherOrderSwitchTime, hdiv, hodd]

/-- Closed-form expression for $t_{2n}$ when $n \ge 1$ (`eq:4.6`). -/
theorem higherOrderSwitchTime_even (α β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    higherOrderSwitchTime α β (2 * n) =
      (1 / Real.pi ^ 2) *
        Real.log (((1 - α) ^ n * (1 - β) ^ (n - 1)) / (α ^ n * β ^ n)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h2, higherOrderSwitchTime_even_succ]
  simp

private lemma exp_neg_pi_sq_mul_inv_pi_sq_log {x : ℝ} (hx : 0 < x) :
    Real.exp (-Real.pi ^ 2 * ((1 / Real.pi ^ 2) * Real.log x)) = x⁻¹ := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have harg : -Real.pi ^ 2 * ((1 / Real.pi ^ 2) * Real.log x) = -Real.log x := by
    field_simp
  rw [harg, Real.exp_neg, Real.exp_log hx]

private lemma exp_pi_sq_mul_inv_pi_sq_log {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.pi ^ 2 * ((1 / Real.pi ^ 2) * Real.log x)) = x := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have harg : Real.pi ^ 2 * ((1 / Real.pi ^ 2) * Real.log x) = Real.log x := by
    field_simp
  rw [harg, Real.exp_log hx]

/-- Exponential identity (`eq:4.6`) at even switching points $t_{2n}$ ($n \ge 1$):
$e^{-\pi^2 t_{2n}} = \frac{\alpha^n \beta^n}{(1-\alpha)^n (1-\beta)^{n-1}}$. -/
theorem exp_neg_pi_sq_higherOrderSwitchTime_even {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-Real.pi ^ 2 * higherOrderSwitchTime α β (2 * n)) =
      (α ^ n * β ^ n) / ((1 - α) ^ n * (1 - β) ^ (n - 1)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hx : 0 < ((1 - α) ^ n * (1 - β) ^ (n - 1)) / (α ^ n * β ^ n) := by positivity
  rw [higherOrderSwitchTime_even α β hn, exp_neg_pi_sq_mul_inv_pi_sq_log hx, inv_div]

/-- Exponential identity (`eq:4.7`) at odd switching points $t_{2n+1}$ ($n \ge 0$):
$e^{-\pi^2 t_{2n+1}} = \frac{\alpha^{n+1} \beta^n}{(1-\alpha)^n (1-\beta)^n}$. -/
theorem exp_neg_pi_sq_higherOrderSwitchTime_odd {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    Real.exp (-Real.pi ^ 2 * higherOrderSwitchTime α β (2 * n + 1)) =
      (α ^ (n + 1) * β ^ n) / ((1 - α) ^ n * (1 - β) ^ n) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hx : 0 < ((1 - α) ^ n * (1 - β) ^ n) / (α ^ (n + 1) * β ^ n) := by positivity
  rw [higherOrderSwitchTime_odd, exp_neg_pi_sq_mul_inv_pi_sq_log hx, inv_div]

/-- Explicit exponential formula for $t_1$ (`eq:4.1`): $e^{-\pi^2 t_1} = \alpha$. -/
theorem exp_neg_pi_sq_higherOrderSwitchTime_one {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.exp (-Real.pi ^ 2 * higherOrderSwitchTime α β 1) = α := by
  simpa using exp_neg_pi_sq_higherOrderSwitchTime_odd hα0 hα1 hβ0 hβ1 0

/-- Explicit exponential formula for $t_2$ (`eq:4.2`):
$e^{-\pi^2 t_2} = \frac{\alpha\beta}{1-\alpha}$. -/
theorem exp_neg_pi_sq_higherOrderSwitchTime_two {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.exp (-Real.pi ^ 2 * higherOrderSwitchTime α β 2) = (α * β) / (1 - α) := by
  simpa using exp_neg_pi_sq_higherOrderSwitchTime_even hα0 hα1 hβ0 hβ1 (le_refl 1)

/-- Explicit exponential formula for $t_3$ (`eq:4.3`):
$e^{-\pi^2 t_3} = \frac{\alpha^2\beta}{(1-\alpha)(1-\beta)}$. -/
theorem exp_neg_pi_sq_higherOrderSwitchTime_three {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.exp (-Real.pi ^ 2 * higherOrderSwitchTime α β 3) =
      (α ^ 2 * β) / ((1 - α) * (1 - β)) := by
  simpa using exp_neg_pi_sq_higherOrderSwitchTime_odd hα0 hα1 hβ0 hβ1 1

/-- Explicit exponential formula for $t_4$ (`eq:4.4`):
$e^{-\pi^2 t_4} = \frac{\alpha^2\beta^2}{(1-\alpha)^2(1-\beta)}$. -/
theorem exp_neg_pi_sq_higherOrderSwitchTime_four {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.exp (-Real.pi ^ 2 * higherOrderSwitchTime α β 4) =
      (α ^ 2 * β ^ 2) / ((1 - α) ^ 2 * (1 - β)) := by
  simpa using exp_neg_pi_sq_higherOrderSwitchTime_even hα0 hα1 hβ0 hβ1 (by decide : 1 ≤ 2)

/-- Explicit exponential formula for $t_5$ (`eq:4.5`):
$e^{-\pi^2 t_5} = \frac{\alpha^3\beta^2}{(1-\alpha)^2(1-\beta)^2}$. -/
theorem exp_neg_pi_sq_higherOrderSwitchTime_five {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.exp (-Real.pi ^ 2 * higherOrderSwitchTime α β 5) =
      (α ^ 3 * β ^ 2) / ((1 - α) ^ 2 * (1 - β) ^ 2) := by
  simpa using exp_neg_pi_sq_higherOrderSwitchTime_odd hα0 hα1 hβ0 hβ1 2

private lemma exp_pi_sq_higherOrderSwitchTime_even {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β (2 * n)) =
      ((1 - α) ^ n * (1 - β) ^ (n - 1)) / (α ^ n * β ^ n) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hx : 0 < ((1 - α) ^ n * (1 - β) ^ (n - 1)) / (α ^ n * β ^ n) := by positivity
  rw [higherOrderSwitchTime_even α β hn, exp_pi_sq_mul_inv_pi_sq_log hx]

private lemma exp_pi_sq_higherOrderSwitchTime_odd {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β (2 * n + 1)) =
      ((1 - α) ^ n * (1 - β) ^ n) / (α ^ (n + 1) * β ^ n) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hx : 0 < ((1 - α) ^ n * (1 - β) ^ n) / (α ^ (n + 1) * β ^ n) := by positivity
  rw [higherOrderSwitchTime_odd, exp_pi_sq_mul_inv_pi_sq_log hx]

/-! ### Alternating Switching Intervals & Reduction to Section 3 (`eq:4.8`, `eq:4.9`) -/

/-- Even-to-odd switching interval (`eq:4.8`, with the $\frac{1}{\pi^2}$ time scaling):
$t_{2n} - t_{2n-1} = \frac{1}{\pi^2} \ln \frac{1 - \alpha}{\beta}$ for all $n \ge 1$. -/
theorem higherOrderSwitchTime_even_sub_odd {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    higherOrderSwitchTime α β (2 * n) - higherOrderSwitchTime α β (2 * n - 1) =
      (1 / Real.pi ^ 2) * Real.log ((1 - α) / β) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hA : 0 < ((1 - α) ^ (k + 1) * (1 - β) ^ k) / (α ^ (k + 1) * β ^ (k + 1)) := by
    positivity
  have hB : 0 < ((1 - α) ^ k * (1 - β) ^ k) / (α ^ (k + 1) * β ^ k) := by
    positivity
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega,
    higherOrderSwitchTime_even_succ, higherOrderSwitchTime_odd,
    ← mul_sub, ← Real.log_div hA.ne' hB.ne']
  congr 2
  have hαne : α ≠ 0 := hα0.ne'
  have hβne : β ≠ 0 := hβ0.ne'
  have h1αne : 1 - α ≠ 0 := h1α.ne'
  have h1βne : 1 - β ≠ 0 := h1β.ne'
  rw [pow_succ (1 - α) k, pow_succ β k]
  field_simp

/-- Odd-to-even switching interval (`eq:4.9`, with the $\frac{1}{\pi^2}$ time scaling):
$t_{2n+1} - t_{2n} = \frac{1}{\pi^2} \ln \frac{1 - \beta}{\alpha}$ for all $n \ge 1$. -/
theorem higherOrderSwitchTime_odd_sub_even {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    higherOrderSwitchTime α β (2 * n + 1) - higherOrderSwitchTime α β (2 * n) =
      (1 / Real.pi ^ 2) * Real.log ((1 - β) / α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hA : 0 < ((1 - α) ^ (k + 1) * (1 - β) ^ (k + 1)) / (α ^ (k + 2) * β ^ (k + 1)) := by
    positivity
  have hB : 0 < ((1 - α) ^ (k + 1) * (1 - β) ^ k) / (α ^ (k + 1) * β ^ (k + 1)) := by
    positivity
  rw [higherOrderSwitchTime_odd, show 2 * (k + 1) = 2 * k + 2 by omega,
    higherOrderSwitchTime_even_succ, ← mul_sub, ← Real.log_div hA.ne' hB.ne']
  congr 2
  have hαne : α ≠ 0 := hα0.ne'
  have hβne : β ≠ 0 := hβ0.ne'
  have h1αne : 1 - α ≠ 0 := h1α.ne'
  have h1βne : 1 - β ≠ 0 := h1β.ne'
  rw [pow_succ (1 - β) k, pow_succ α (k + 1)]
  field_simp

/-- Strict monotonicity $0 = t_0 < t_1 < t_2 < \cdots$ of the higher-order switching points
whenever $\alpha > 0$, $\beta > 0$, and $\alpha + \beta < 1$. -/
theorem higherOrderSwitchTime_strictMono {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β < 1) :
    StrictMono (higherOrderSwitchTime α β) := by
  have hα1 : α < 1 := by linarith
  have hβ1 : β < 1 := by linarith
  have hpi_pos : 0 < 1 / Real.pi ^ 2 := by positivity
  refine strictMono_nat_of_lt_succ fun m => ?_
  rcases m with _ | m
  · rw [Nat.zero_add, higherOrderSwitchTime_zero, show (1 : ℕ) = 2 * 0 + 1 by rfl,
      higherOrderSwitchTime_odd]
    simp only [pow_zero, mul_one, zero_add, pow_one]
    have hgt : 1 < 1 / α := (one_lt_div hα).mpr hα1
    exact mul_pos hpi_pos (Real.log_pos hgt)
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 + 1 = 2 * (k + 1) by omega,
        show k + k + 1 = 2 * (k + 1) - 1 by omega, ← sub_pos,
        higherOrderSwitchTime_even_sub_odd hα hα1 hβ hβ1 (by omega : 1 ≤ k + 1)]
      have hgt : 1 < (1 - α) / β := (one_lt_div hβ).mpr (by linarith)
      exact mul_pos hpi_pos (Real.log_pos hgt)
    · rw [show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, ← sub_pos,
        higherOrderSwitchTime_odd_sub_even hα hα1 hβ hβ1 (by omega : 1 ≤ k + 1)]
      have hgt : 1 < (1 - β) / α := (one_lt_div hα).mpr (by linarith)
      exact mul_pos hpi_pos (Real.log_pos hgt)

/-- Reduction to the symmetric Section 3 switching interval
$\frac{1}{\pi^2}\ln\frac{1-\alpha}{\alpha}$ when $\alpha = \beta$ (`0 < α < 1/2`). -/
theorem higherOrderSwitchTime_intervals_eq_of_eq {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    higherOrderSwitchTime α α (2 * n) - higherOrderSwitchTime α α (2 * n - 1) =
        (1 / Real.pi ^ 2) * Real.log ((1 - α) / α) ∧
      higherOrderSwitchTime α α (2 * n + 1) - higherOrderSwitchTime α α (2 * n) =
        (1 / Real.pi ^ 2) * Real.log ((1 - α) / α) := by
  have hα1 : α < 1 := by linarith
  exact ⟨higherOrderSwitchTime_even_sub_odd hα0 hα1 hα0 hα1 hn,
    higherOrderSwitchTime_odd_sub_even hα0 hα1 hα0 hα1 hn⟩

/-! ### Verification of Higher-Order Truncated Switching Equations (`thm:higher-order`) -/

/-- Higher-order truncated total mass on even stages $2n$ ($\phi = 1$ on $[t_{2n}, \tau)$),
retaining the full steady-state series $8\sum_{k=0}^\infty \lambda_{2k+1}^{-2} = 1$ and the
dominant $k = 0$ exponential mode. -/
noncomputable def higherOrderEvenMass (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  1 - (8 / Real.pi ^ 2) * Real.exp (-Real.pi ^ 2 * τ) *
    (∑ j ∈ Finset.range (2 * n + 1), ((-1 : ℝ) ^ j) * Real.exp (Real.pi ^ 2 * t j))

/-- Higher-order truncated total mass on odd stages $2n + 1$ ($\phi = 0$ on $[t_{2n+1}, \tau)$),
retaining the dominant $k = 0$ exponential mode. -/
noncomputable def higherOrderOddMass (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  (8 / Real.pi ^ 2) * Real.exp (-Real.pi ^ 2 * τ) *
    (∑ j ∈ Finset.range (2 * n + 2), ((-1 : ℝ) ^ (j + 1)) * Real.exp (Real.pi ^ 2 * t j))

/-- Definitional unfolding of `higherOrderEvenMass`. -/
lemma higherOrderEvenMass_def (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    higherOrderEvenMass t n τ =
      1 - (8 / Real.pi ^ 2) * Real.exp (-Real.pi ^ 2 * τ) *
        (∑ j ∈ Finset.range (2 * n + 1), ((-1 : ℝ) ^ j) * Real.exp (Real.pi ^ 2 * t j)) := by
  unfold higherOrderEvenMass; rfl

/-- Definitional unfolding of `higherOrderOddMass`. -/
lemma higherOrderOddMass_def (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    higherOrderOddMass t n τ =
      (8 / Real.pi ^ 2) * Real.exp (-Real.pi ^ 2 * τ) *
        (∑ j ∈ Finset.range (2 * n + 2),
          ((-1 : ℝ) ^ (j + 1)) * Real.exp (Real.pi ^ 2 * t j)) := by
  unfold higherOrderOddMass; rfl

private lemma even_alternating_sum_and_odd_alternating_sum {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    (∑ j ∈ Finset.range (2 * n + 1),
        ((-1 : ℝ) ^ j) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j) =
      ((1 - α) ^ n * (1 - β) ^ n) / (α ^ n * β ^ n)) ∧
    (∑ j ∈ Finset.range (2 * n + 2),
        ((-1 : ℝ) ^ (j + 1)) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j) =
      ((1 - α) ^ (n + 1) * (1 - β) ^ n) / (α ^ (n + 1) * β ^ n)) := by
  have hαne : α ≠ 0 := hα0.ne'
  have hβne : β ≠ 0 := hβ0.ne'
  induction n with
  | zero =>
    have heven0 :
        ∑ j ∈ Finset.range 1,
            ((-1 : ℝ) ^ j) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j) =
          ((1 - α) ^ 0 * (1 - β) ^ 0) / (α ^ 0 * β ^ 0) := by
      simp
    have hodd0 :
        ∑ j ∈ Finset.range 2,
            ((-1 : ℝ) ^ (j + 1)) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j) =
          ((1 - α) ^ 1 * (1 - β) ^ 0) / (α ^ 1 * β ^ 0) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h1 : Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β 1) = 1 / α := by
        simpa using exp_pi_sq_higherOrderSwitchTime_odd hα0 hα1 hβ0 hβ1 0
      simp only [higherOrderSwitchTime_zero, mul_zero, Real.exp_zero, pow_zero, pow_one,
        zero_add, mul_one, h1]
      norm_num
      field_simp
      ring
    exact ⟨heven0, hodd0⟩
  | succ n ih =>
    obtain ⟨iheven, ihodd⟩ := ih
    have hstep_even :
        ∑ j ∈ Finset.range (2 * (n + 1) + 1),
            ((-1 : ℝ) ^ j) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j) =
          ((1 - α) ^ (n + 1) * (1 - β) ^ (n + 1)) / (α ^ (n + 1) * β ^ (n + 1)) := by
      have hrange : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
      rw [hrange, Finset.sum_range_succ]
      have hflip :
          ∑ j ∈ Finset.range (2 * n + 2),
              ((-1 : ℝ) ^ j) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j) =
            -(∑ j ∈ Finset.range (2 * n + 2),
                ((-1 : ℝ) ^ (j + 1)) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
        ring
      have hsign : (-1 : ℝ) ^ (2 * n + 2) = 1 :=
        Even.neg_one_pow ⟨n + 1, by omega⟩
      have hexp :
          Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β (2 * n + 2)) =
            ((1 - α) ^ (n + 1) * (1 - β) ^ n) / (α ^ (n + 1) * β ^ (n + 1)) := by
        have h2 : 2 * n + 2 = 2 * (n + 1) := by omega
        rw [h2, exp_pi_sq_higherOrderSwitchTime_even hα0 hα1 hβ0 hβ1 (by omega : 1 ≤ n + 1)]
        simp
      rw [hflip, ihodd, hsign, one_mul, hexp, pow_succ (1 - β) n, pow_succ β n]
      field_simp
      ring
    have hstep_odd :
        ∑ j ∈ Finset.range (2 * (n + 1) + 2),
            ((-1 : ℝ) ^ (j + 1)) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j) =
          ((1 - α) ^ (n + 2) * (1 - β) ^ (n + 1)) / (α ^ (n + 2) * β ^ (n + 1)) := by
      have hrange : 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 := by omega
      rw [hrange, Finset.sum_range_succ]
      have hflip :
          ∑ j ∈ Finset.range (2 * (n + 1) + 1),
              ((-1 : ℝ) ^ (j + 1)) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j) =
            -(∑ j ∈ Finset.range (2 * (n + 1) + 1),
                ((-1 : ℝ) ^ j) * Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
        ring
      have hsign : (-1 : ℝ) ^ (2 * (n + 1) + 1 + 1) = 1 :=
        Even.neg_one_pow ⟨n + 2, by omega⟩
      have hexp :
          Real.exp (Real.pi ^ 2 * higherOrderSwitchTime α β (2 * (n + 1) + 1)) =
            ((1 - α) ^ (n + 1) * (1 - β) ^ (n + 1)) / (α ^ (n + 2) * β ^ (n + 1)) :=
        exp_pi_sq_higherOrderSwitchTime_odd hα0 hα1 hβ0 hβ1 (n + 1)
      rw [hflip, hstep_even, hsign, one_mul, hexp, pow_succ (1 - α) (n + 1), pow_succ α (n + 1)]
      field_simp
      ring
    exact ⟨hstep_even, hstep_odd⟩

/-- Verification of the higher-order truncated switching equation on even stages: at
$\tau = t_{2n+1}$, the higher-order truncated mass equals the upper threshold $M$ for all
$n \ge 0$. -/
theorem higherOrderEvenMass_switch {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β < 1) (n : ℕ) :
    higherOrderEvenMass (higherOrderSwitchTime α β) n (higherOrderSwitchTime α β (2 * n + 1)) =
      higherOrderUpper α := by
  have hα1 : α < 1 := by linarith
  have hβ1 : β < 1 := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hαne : α ≠ 0 := hα.ne'
  have hβne : β ≠ 0 := hβ.ne'
  have h1αne : 1 - α ≠ 0 := h1α.ne'
  have h1βne : 1 - β ≠ 0 := h1β.ne'
  rw [higherOrderEvenMass_def, higherOrderUpper_def,
    exp_neg_pi_sq_higherOrderSwitchTime_odd hα hα1 hβ hβ1 n,
    (even_alternating_sum_and_odd_alternating_sum hα hα1 hβ hβ1 n).1]
  congr 1
  rw [pow_succ α n]
  field_simp

/-- Verification of the higher-order truncated switching equation on odd stages: at
$\tau = t_{2n+2}$, the higher-order truncated mass equals the lower threshold $m$ for all
$n \ge 0$. -/
theorem higherOrderOddMass_switch {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β < 1) (n : ℕ) :
    higherOrderOddMass (higherOrderSwitchTime α β) n (higherOrderSwitchTime α β (2 * n + 2)) =
      higherOrderLower β := by
  have hα1 : α < 1 := by linarith
  have hβ1 : β < 1 := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hαne : α ≠ 0 := hα.ne'
  have hβne : β ≠ 0 := hβ.ne'
  have h1αne : 1 - α ≠ 0 := h1α.ne'
  have h1βne : 1 - β ≠ 0 := h1β.ne'
  have h2 : higherOrderSwitchTime α β (2 * n + 2) = higherOrderSwitchTime α β (2 * (n + 1)) := by
    ring_nf
  rw [higherOrderOddMass_def, higherOrderLower_def, h2,
    exp_neg_pi_sq_higherOrderSwitchTime_even hα hα1 hβ hβ1 (by omega : 1 ≤ n + 1),
    (even_alternating_sum_and_odd_alternating_sum hα hα1 hβ hβ1 n).2]
  simp only [Nat.add_sub_cancel]
  rw [pow_succ β n]
  field_simp

end Papers.arxiv_2002_01536
