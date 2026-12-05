module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "An Accurate Numerical Method and Algorithm for Constructing Solutions
of Chaotic Systems", arXiv:2011.10664 (v1), https://arxiv.org/abs/2011.10664 (DOI:
10.5890/JAND.2020.06.004; Journal of Applied Nonlinear Dynamics 9(2) (2020) 207-221). Original
paper copyright (c) 2020 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2011_10664.QuadraticODE

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall

/-!
# Power-Series Convergence, Tail Bounds, and Grönwall IVP Uniqueness

This module proves the Lozi--Pogonin--Pchelintsev coefficient majorant, absolute summability on
$h_2(x_0)|t| < 1$, explicit geometric truncation tail bounds, termwise differentiation showing
`QuadraticODE.seriesSum` solves the IVP, Grönwall IVP uniqueness, semigroup gluing, and exact
forward-backward time reversal, together with a scalar Riccati benchmark.

## Main declarations

- `QuadraticODE.l1VecNorm_powerCoeff_le_max`, `QuadraticODE.summable_abs_powerCoeff_mul_pow`,
  `QuadraticODE.l1VecNorm_seriesSum_sub_partialSum_le`, `QuadraticODE.exists_truncation_degree`:
  coefficient majorant, convergence, geometric tail bound, and uniform truncation degree.
- `QuadraticODE.hasDerivAt_seriesSum`, `QuadraticODE.eq_seriesSum_of_hasDerivWithinAt`,
  `QuadraticODE.eq_seriesSum_shift`, `QuadraticODE.seriesSum_neg_seriesSum`: exact ODE
  satisfaction, Grönwall uniqueness, semigroup shift, and forward-backward round-trip identity.
- `riccatiScalarODE`, `riccatiScalarODE_powerCoeff`, `riccatiScalarODE_seriesSum`: scalar Riccati
  ODE benchmark $\dot{x} = -x^2$.

## Source correspondence

- `Pchelintsev_article_2020.tex` (`arXiv:2011.10664v1`,
  Sections 2 and 5): Eqs. (3) and (5) (lines 298--378, 653--746).
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2011_10664

section MajorantAndConvergence

namespace QuadraticODE

/-- One-step $\ell^1$ recurrence inequality for the power-series coefficients. -/
theorem mul_succ_l1VecNorm_powerCoeff_succ_le {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    (i : ℕ) :
    ((i : ℝ) + 1) * l1VecNorm (ode.powerCoeff x₀ (i + 1)) ≤
      l1MatrixNorm ode.lin * l1VecNorm (ode.powerCoeff x₀ i) +
        ode.mu * ∑ j ∈ Finset.range (i + 1),
          l1VecNorm (ode.powerCoeff x₀ j) * l1VecNorm (ode.powerCoeff x₀ (i - j)) := by
  have hpos : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  have hquad : ∀ p : Fin d,
      |∑ j ∈ Finset.range (i + 1),
          dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j)) (ode.powerCoeff x₀ (i - j))| ≤
        l1MatrixNorm (ode.quad p) * ∑ j ∈ Finset.range (i + 1),
          l1VecNorm (ode.powerCoeff x₀ j) * l1VecNorm (ode.powerCoeff x₀ (i - j)) := by
    intro p
    calc
      |∑ j ∈ Finset.range (i + 1),
          dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j)) (ode.powerCoeff x₀ (i - j))|
          ≤ ∑ j ∈ Finset.range (i + 1),
            |dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
              (ode.powerCoeff x₀ (i - j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (i + 1),
            l1MatrixNorm (ode.quad p) *
              (l1VecNorm (ode.powerCoeff x₀ j) * l1VecNorm (ode.powerCoeff x₀ (i - j))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simpa only [mul_assoc] using
          abs_dotProduct_mulVec_le (ode.quad p) (ode.powerCoeff x₀ j) (ode.powerCoeff x₀ (i - j))
      _ = l1MatrixNorm (ode.quad p) * ∑ j ∈ Finset.range (i + 1),
            l1VecNorm (ode.powerCoeff x₀ j) * l1VecNorm (ode.powerCoeff x₀ (i - j)) := by
        rw [Finset.mul_sum]
  calc
    ((i : ℝ) + 1) * l1VecNorm (ode.powerCoeff x₀ (i + 1))
        = l1VecNorm (((i : ℝ) + 1) • ode.powerCoeff x₀ (i + 1)) := by
      rw [l1VecNorm_smul, abs_of_nonneg hpos]
    _ = l1VecNorm (ode.lin.mulVec (ode.powerCoeff x₀ i) +
          fun p ↦ ∑ j ∈ Finset.range (i + 1),
            dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
              (ode.powerCoeff x₀ (i - j))) := by
      rw [ode.mul_succ_powerCoeff_succ]
    _ ≤ l1VecNorm (ode.lin.mulVec (ode.powerCoeff x₀ i)) +
          l1VecNorm (fun p ↦ ∑ j ∈ Finset.range (i + 1),
            dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
              (ode.powerCoeff x₀ (i - j))) :=
      l1VecNorm_add_le _ _
    _ ≤ l1MatrixNorm ode.lin * l1VecNorm (ode.powerCoeff x₀ i) +
          ∑ p : Fin d, l1MatrixNorm (ode.quad p) * ∑ j ∈ Finset.range (i + 1),
            l1VecNorm (ode.powerCoeff x₀ j) * l1VecNorm (ode.powerCoeff x₀ (i - j)) :=
      add_le_add (l1VecNorm_mulVec_le ode.lin _) (Finset.sum_le_sum fun p _ ↦ hquad p)
    _ ≤ l1MatrixNorm ode.lin * l1VecNorm (ode.powerCoeff x₀ i) +
          ode.mu * ∑ j ∈ Finset.range (i + 1),
            l1VecNorm (ode.powerCoeff x₀ j) * l1VecNorm (ode.powerCoeff x₀ (i - j)) := by
      refine add_le_add le_rfl ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ode.sum_l1MatrixNorm_quad_le_mu ?_
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (l1VecNorm_nonneg _) (l1VecNorm_nonneg _)

private lemma l1VecNorm_powerCoeff_le_of_bound {d : ℕ} (ode : QuadraticODE d) {x₀ : Fin d → ℝ}
    {C : ℝ} (hC0 : l1VecNorm x₀ ≤ C) (hC1 : 1 ≤ C)
    (hstepC : l1MatrixNorm ode.lin + ode.mu * C ≤ ode.h2 x₀) (i : ℕ) :
    l1VecNorm (ode.powerCoeff x₀ i) ≤ C * (ode.h2 x₀) ^ i := by
  have hC_nonneg : 0 ≤ C := zero_le_one.trans hC1
  have hstrong : ∀ n : ℕ, ∀ k ≤ n, l1VecNorm (ode.powerCoeff x₀ k) ≤ C * (ode.h2 x₀) ^ k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simpa using hC0
    | succ n ih =>
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hlin : l1MatrixNorm ode.lin * l1VecNorm (ode.powerCoeff x₀ n) ≤
            ((n : ℝ) + 1) * l1MatrixNorm ode.lin * (C * (ode.h2 x₀) ^ n) := by
          have hle := mul_le_mul_of_nonneg_left (ih n le_rfl) (l1MatrixNorm_nonneg ode.lin)
          have hmul := mul_le_mul_of_nonneg_right h1
            (mul_nonneg (l1MatrixNorm_nonneg ode.lin)
              (mul_nonneg hC_nonneg (pow_nonneg (ode.h2_nonneg x₀) n)))
          linarith
        have hsum :
            ∑ j ∈ Finset.range (n + 1),
              l1VecNorm (ode.powerCoeff x₀ j) * l1VecNorm (ode.powerCoeff x₀ (n - j)) ≤
              ((n : ℝ) + 1) * C ^ 2 * (ode.h2 x₀) ^ n := by
          calc
            ∑ j ∈ Finset.range (n + 1),
                l1VecNorm (ode.powerCoeff x₀ j) * l1VecNorm (ode.powerCoeff x₀ (n - j))
                ≤ ∑ j ∈ Finset.range (n + 1),
                  (C * (ode.h2 x₀) ^ j) * (C * (ode.h2 x₀) ^ (n - j)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              exact mul_le_mul (ih j hjle) (ih (n - j) (Nat.sub_le n j))
                (l1VecNorm_nonneg _) (mul_nonneg hC_nonneg (pow_nonneg (ode.h2_nonneg x₀) j))
            _ = ∑ _j ∈ Finset.range (n + 1), C ^ 2 * (ode.h2 x₀) ^ n := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hp : (ode.h2 x₀) ^ j * (ode.h2 x₀) ^ (n - j) = (ode.h2 x₀) ^ n := by
                rw [← pow_add, Nat.add_sub_of_le hjle]
              rw [show (C * (ode.h2 x₀) ^ j) * (C * (ode.h2 x₀) ^ (n - j)) =
                C ^ 2 * ((ode.h2 x₀) ^ j * (ode.h2 x₀) ^ (n - j)) by ring, hp]
            _ = ((n : ℝ) + 1) * C ^ 2 * (ode.h2 x₀) ^ n := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have hcomb : ((n : ℝ) + 1) * l1VecNorm (ode.powerCoeff x₀ (n + 1)) ≤
            ((n : ℝ) + 1) * (C * (ode.h2 x₀) ^ (n + 1)) := by
          have hstep := ode.mul_succ_l1VecNorm_powerCoeff_succ_le x₀ n
          have hsum' := add_le_add hlin (mul_le_mul_of_nonneg_left hsum ode.mu_nonneg)
          have hstep' := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hstepC
              (mul_nonneg hC_nonneg (pow_nonneg (ode.h2_nonneg x₀) n))) hpos.le
          have halg : ((n : ℝ) + 1) * l1MatrixNorm ode.lin * (C * (ode.h2 x₀) ^ n) +
              ode.mu * (((n : ℝ) + 1) * C ^ 2 * (ode.h2 x₀) ^ n) =
              ((n : ℝ) + 1) * ((l1MatrixNorm ode.lin + ode.mu * C) * (C * (ode.h2 x₀) ^ n)) := by
            ring
          have hpow : ((n : ℝ) + 1) * (ode.h2 x₀ * (C * (ode.h2 x₀) ^ n)) =
              ((n : ℝ) + 1) * (C * (ode.h2 x₀) ^ (n + 1)) := by rw [pow_succ']; ring
          linarith
        exact le_of_mul_le_mul_left hcomb hpos
      · exact ih k (Nat.lt_succ_iff.mp hlt)
  exact hstrong i i le_rfl

/-- Coefficient majorant when $\|x_0\|_1 \le 1$: $\|\alpha_i\|_1 \le h_2(x_0)^i$. -/
theorem l1VecNorm_powerCoeff_le_of_le_one {d : ℕ} (ode : QuadraticODE d) {x₀ : Fin d → ℝ}
    (hx : l1VecNorm x₀ ≤ 1) (i : ℕ) :
    l1VecNorm (ode.powerCoeff x₀ i) ≤ (ode.h2 x₀) ^ i := by
  have hstep := ode.l1MatrixNorm_lin_add_mu_le_h2 x₀
  simpa only [one_mul] using
    ode.l1VecNorm_powerCoeff_le_of_bound hx le_rfl (by simpa only [mul_one] using hstep) i

/-- Coefficient majorant when $1 < \|x_0\|_1$: $\|\alpha_i\|_1 \le \|x_0\|_1 h_2(x_0)^i$. -/
theorem l1VecNorm_powerCoeff_le_of_gt_one {d : ℕ} (ode : QuadraticODE d) {x₀ : Fin d → ℝ}
    (hx : 1 < l1VecNorm x₀) (i : ℕ) :
    l1VecNorm (ode.powerCoeff x₀ i) ≤ l1VecNorm x₀ * (ode.h2 x₀) ^ i := by
  have hx0 : 0 ≤ l1VecNorm x₀ := l1VecNorm_nonneg x₀
  have hlin_mu_le : l1MatrixNorm ode.lin + ode.mu * l1VecNorm x₀ ≤ ode.h2 x₀ := by
    rw [ode.h2_of_gt_one hx]
    have hA : l1MatrixNorm ode.lin ≤ l1MatrixNorm ode.lin * l1VecNorm x₀ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.le (l1MatrixNorm_nonneg _)
    nlinarith [mul_nonneg ode.mu_nonneg (sq_nonneg (l1VecNorm x₀)), ode.mu_nonneg, hx0]
  exact ode.l1VecNorm_powerCoeff_le_of_bound le_rfl hx.le hlin_mu_le i

/-- Unified coefficient majorant $\|\alpha_i\|_1 \le \max(1, \|x_0\|_1) h_2(x_0)^i$. -/
theorem l1VecNorm_powerCoeff_le_max {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (i : ℕ) :
    l1VecNorm (ode.powerCoeff x₀ i) ≤ max 1 (l1VecNorm x₀) * (ode.h2 x₀) ^ i := by
  by_cases h : 1 < l1VecNorm x₀
  · simpa only [max_eq_right h.le] using ode.l1VecNorm_powerCoeff_le_of_gt_one h i
  · have hle : l1VecNorm x₀ ≤ 1 := not_lt.mp h
    simpa only [max_eq_left hle, one_mul] using ode.l1VecNorm_powerCoeff_le_of_le_one hle i

private theorem abs_powerCoeff_mul_pow_le {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    (t : ℝ) (i : ℕ) (p : Fin d) :
    |ode.powerCoeff x₀ i p * t ^ i| ≤ max 1 (l1VecNorm x₀) * (ode.h2 x₀ * |t|) ^ i := by
  calc
    |ode.powerCoeff x₀ i p * t ^ i|
        = |ode.powerCoeff x₀ i p| * |t| ^ i := by rw [abs_mul, abs_pow]
    _ ≤ l1VecNorm (ode.powerCoeff x₀ i) * |t| ^ i :=
      mul_le_mul_of_nonneg_right (abs_apply_le_l1VecNorm _ p) (pow_nonneg (abs_nonneg t) i)
    _ ≤ (max 1 (l1VecNorm x₀) * (ode.h2 x₀) ^ i) * |t| ^ i :=
      mul_le_mul_of_nonneg_right
        (ode.l1VecNorm_powerCoeff_le_max x₀ i) (pow_nonneg (abs_nonneg t) i)
    _ = max 1 (l1VecNorm x₀) * (ode.h2 x₀ * |t|) ^ i := by
      rw [mul_assoc, mul_pow]

/-- Coordinatewise absolute summability of the power series whenever $h_2(x_0)|t| < 1$. -/
theorem summable_abs_powerCoeff_mul_pow {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    {t : ℝ} (ht : ode.h2 x₀ * |t| < 1) (p : Fin d) :
    Summable fun i : ℕ ↦ |ode.powerCoeff x₀ i p * t ^ i| := by
  have h0 : 0 ≤ ode.h2 x₀ * |t| := mul_nonneg (ode.h2_nonneg x₀) (abs_nonneg t)
  exact (summable_geometric_of_lt_one h0 ht).mul_left (max 1 (l1VecNorm x₀)) |>.of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) (fun i ↦ ode.abs_powerCoeff_mul_pow_le x₀ t i p)

/-- Coordinatewise summability of the power series whenever $h_2(x_0)|t| < 1$. -/
theorem summable_powerCoeff_mul_pow {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    {t : ℝ} (ht : ode.h2 x₀ * |t| < 1) (p : Fin d) :
    Summable fun i : ℕ ↦ ode.powerCoeff x₀ i p * t ^ i :=
  (ode.summable_abs_powerCoeff_mul_pow x₀ ht p).of_abs

/-- Convergence of the polynomial partial sums to `ode.seriesSum x₀ t` whenever
$h_2(x_0)|t| < 1$. -/
theorem tendsto_partialSum_seriesSum {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    {t : ℝ} (ht : ode.h2 x₀ * |t| < 1) :
    Filter.Tendsto (fun N : ℕ ↦ ode.partialSum x₀ N t)
      Filter.atTop (nhds (ode.seriesSum x₀ t)) := by
  rw [tendsto_pi_nhds]
  intro p
  simp_rw [partialSum_apply, seriesSum_apply]
  exact (ode.summable_powerCoeff_mul_pow x₀ ht p).hasSum.tendsto_sum_nat

/-- Explicit geometric truncation error bound in $\ell^1$ whenever $h_2(x_0)|t| < 1$. -/
theorem l1VecNorm_seriesSum_sub_partialSum_le_of_mul_lt_one {d : ℕ} (ode : QuadraticODE d)
    (x₀ : Fin d → ℝ) {t : ℝ} (ht : ode.h2 x₀ * |t| < 1) (N : ℕ) :
    l1VecNorm (ode.seriesSum x₀ t - ode.partialSum x₀ N t) ≤
      max 1 (l1VecNorm x₀) * (ode.h2 x₀ * |t|) ^ N / (1 - ode.h2 x₀ * |t|) := by
  set r : ℝ := ode.h2 x₀ * |t|
  have hr0 : 0 ≤ r := mul_nonneg (ode.h2_nonneg x₀) (abs_nonneg t)
  have hgeom : Summable fun k : ℕ ↦ max 1 (l1VecNorm x₀) * r ^ (N + k) := by
    have hs := (summable_geometric_of_lt_one hr0 ht).mul_left (max 1 (l1VecNorm x₀) * r ^ N)
    simpa only [pow_add, mul_assoc] using hs
  have hterm : ∀ k : ℕ,
      (∑ p : Fin d, |ode.powerCoeff x₀ (N + k) p * t ^ (N + k)|) ≤
        max 1 (l1VecNorm x₀) * r ^ (N + k) := by
    intro k
    calc
      ∑ p : Fin d, |ode.powerCoeff x₀ (N + k) p * t ^ (N + k)|
          = l1VecNorm (ode.powerCoeff x₀ (N + k)) * |t| ^ (N + k) := by
        simp [l1VecNorm_def, abs_mul, abs_pow, Finset.sum_mul]
      _ ≤ (max 1 (l1VecNorm x₀) * (ode.h2 x₀) ^ (N + k)) * |t| ^ (N + k) :=
        mul_le_mul_of_nonneg_right (ode.l1VecNorm_powerCoeff_le_max x₀ (N + k))
          (pow_nonneg (abs_nonneg t) (N + k))
      _ = max 1 (l1VecNorm x₀) * r ^ (N + k) := by
        simp [r, mul_assoc, mul_pow]
  have hs_shift : ∀ p : Fin d,
      Summable fun k : ℕ ↦ |ode.powerCoeff x₀ (N + k) p * t ^ (N + k)| := fun p ↦ by
    simpa only [Function.comp_def, Nat.add_comm] using
      (ode.summable_abs_powerCoeff_mul_pow x₀ ht p).comp_injective (add_right_injective N)
  have hsum_coord : ∀ p : Fin d,
      |ode.seriesSum x₀ t p - ode.partialSum x₀ N t p| ≤
        ∑' k : ℕ, |ode.powerCoeff x₀ (N + k) p * t ^ (N + k)| := by
    intro p
    have hsplit : ode.seriesSum x₀ t p - ode.partialSum x₀ N t p =
        ∑' k : ℕ, ode.powerCoeff x₀ (N + k) p * t ^ (N + k) := by
      rw [seriesSum_apply, partialSum_apply,
        ← (ode.summable_powerCoeff_mul_pow x₀ ht p).sum_add_tsum_nat_add N]
      simp [Nat.add_comm]
    rw [hsplit]
    have hs_norm : Summable fun k : ℕ ↦ ‖ode.powerCoeff x₀ (N + k) p * t ^ (N + k)‖ := by
      simpa only [Real.norm_eq_abs] using hs_shift p
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
  calc
    l1VecNorm (ode.seriesSum x₀ t - ode.partialSum x₀ N t)
        = ∑ p : Fin d, |ode.seriesSum x₀ t p - ode.partialSum x₀ N t p| := rfl
    _ ≤ ∑ p : Fin d, ∑' k : ℕ, |ode.powerCoeff x₀ (N + k) p * t ^ (N + k)| :=
      Finset.sum_le_sum fun p _ ↦ hsum_coord p
    _ = ∑' k : ℕ, ∑ p : Fin d, |ode.powerCoeff x₀ (N + k) p * t ^ (N + k)| :=
      (Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin d)))
        (fun p _ ↦ hs_shift p)).symm
    _ ≤ ∑' k : ℕ, max 1 (l1VecNorm x₀) * r ^ (N + k) :=
      Summable.tsum_le_tsum hterm (summable_sum fun p _ ↦ hs_shift p) hgeom
    _ = max 1 (l1VecNorm x₀) * r ^ N / (1 - r) := by
      have hgeoms : (fun k : ℕ ↦ max 1 (l1VecNorm x₀) * r ^ (N + k)) =
          fun k : ℕ ↦ (max 1 (l1VecNorm x₀) * r ^ N) * r ^ k := by
        ext k; rw [pow_add, mul_assoc]
      rw [hgeoms, tsum_mul_left, tsum_geometric_of_lt_one hr0 ht, div_eq_mul_inv]

/-- Explicit geometric truncation error bound on $|t| \le \Delta t = (h_2(x_0) + \delta)^{-1}$. -/
theorem l1VecNorm_seriesSum_sub_partialSum_le {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ ode.stepLength δ x₀) (N : ℕ) :
    l1VecNorm (ode.seriesSum x₀ t - ode.partialSum x₀ N t) ≤
      max 1 (l1VecNorm x₀) * (ode.h2 x₀ * |t|) ^ N / (1 - ode.h2 x₀ * |t|) := by
  have hlt : ode.h2 x₀ * |t| < 1 :=
    (mul_le_mul_of_nonneg_left ht (ode.h2_nonneg x₀)).trans_lt (ode.h2_mul_stepLength_lt_one hδ x₀)
  exact ode.l1VecNorm_seriesSum_sub_partialSum_le_of_mul_lt_one x₀ hlt N

/-- Existence of a uniform polynomial truncation degree $N$ achieving prescribed $\ell^1$
accuracy $\varepsilon_p > 0$ across the full step segment $|t| \le \Delta t$. -/
theorem exists_truncation_degree {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) {δ εp : ℝ}
    (hδ : 0 < δ) (hε : 0 < εp) :
    ∃ N : ℕ, ∀ t : ℝ, |t| ≤ ode.stepLength δ x₀ →
      l1VecNorm (ode.seriesSum x₀ t - ode.partialSum x₀ N t) ≤ εp := by
  set q : ℝ := ode.h2 x₀ * ode.stepLength δ x₀
  have hq0 : 0 ≤ q := mul_nonneg (ode.h2_nonneg x₀) (ode.stepLength_pos hδ x₀).le
  have hq1 : q < 1 := ode.h2_mul_stepLength_lt_one hδ x₀
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set C : ℝ := max 1 (l1VecNorm x₀) / (1 - q)
  have htend : Filter.Tendsto (fun N : ℕ ↦ C * q ^ N) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
  obtain ⟨N, hN⟩ := (htend.eventually (Iic_mem_nhds hε)).exists
  refine ⟨N, fun t ht ↦ ?_⟩
  have hr_le : ode.h2 x₀ * |t| ≤ q := mul_le_mul_of_nonneg_left ht (ode.h2_nonneg x₀)
  have hr0 : 0 ≤ ode.h2 x₀ * |t| := mul_nonneg (ode.h2_nonneg x₀) (abs_nonneg t)
  have hpow : (ode.h2 x₀ * |t|) ^ N ≤ q ^ N := pow_le_pow_left₀ hr0 hr_le N
  have hM0 : 0 ≤ max 1 (l1VecNorm x₀) := le_trans zero_le_one (le_max_left _ _)
  calc
    l1VecNorm (ode.seriesSum x₀ t - ode.partialSum x₀ N t)
        ≤ max 1 (l1VecNorm x₀) * (ode.h2 x₀ * |t|) ^ N / (1 - ode.h2 x₀ * |t|) :=
      ode.l1VecNorm_seriesSum_sub_partialSum_le x₀ hδ ht N
    _ ≤ max 1 (l1VecNorm x₀) * q ^ N / (1 - q) := by
      refine div_le_div₀ (mul_nonneg hM0 (pow_nonneg hq0 N))
        (mul_le_mul_of_nonneg_left hpow hM0) h1q (sub_le_sub_left hr_le 1)
    _ = C * q ^ N := by simp [C, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ εp := hN

end QuadraticODE

end MajorantAndConvergence

section ExactSolutionAndUniqueness

namespace QuadraticODE

/-- Exact ODE solution property: whenever $h_2(x_0)|t| < 1$, `ode.seriesSum x₀` is
differentiable at $t$ with derivative `ode.rhs (ode.seriesSum x₀ t)`. -/
theorem hasDerivAt_seriesSum {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) {t : ℝ}
    (ht : ode.h2 x₀ * |t| < 1) :
    HasDerivAt (ode.seriesSum x₀) (ode.rhs (ode.seriesSum x₀ t)) t := by
  rw [hasDerivAt_pi]
  intro p
  let r : ℝ := if ode.h2 x₀ = 0 then |t| + 1 else (|t| + (ode.h2 x₀)⁻¹) / 2
  have h2_nonneg : 0 ≤ ode.h2 x₀ := ode.h2_nonneg x₀
  have hr_gt : |t| < r := by
    by_cases h0 : ode.h2 x₀ = 0
    · simp [r, h0]
    · have hpos : 0 < ode.h2 x₀ := lt_of_le_of_ne h2_nonneg (Ne.symm h0)
      have hlt : |t| < (ode.h2 x₀)⁻¹ := by
        rwa [← lt_div_iff₀' hpos, div_eq_mul_inv, one_mul] at ht
      simp only [r, h0, ↓reduceIte]
      linarith
  have hr_pos : 0 < r := (abs_nonneg t).trans_lt hr_gt
  have hr_mul : ode.h2 x₀ * r < 1 := by
    by_cases h0 : ode.h2 x₀ = 0
    · simp [h0]
    · have hpos : 0 < ode.h2 x₀ := lt_of_le_of_ne h2_nonneg (Ne.symm h0)
      have hlt : |t| < (ode.h2 x₀)⁻¹ := by
        rwa [← lt_div_iff₀' hpos, div_eq_mul_inv, one_mul] at ht
      have hr_lt : r < (ode.h2 x₀)⁻¹ := by
        simp only [r, h0, ↓reduceIte]
        linarith
      calc
        ode.h2 x₀ * r < ode.h2 x₀ * (ode.h2 x₀)⁻¹ := mul_lt_mul_of_pos_left hr_lt hpos
        _ = 1 := mul_inv_cancel₀ h0
  let g : ℕ → ℝ → ℝ := fun i s ↦ ode.powerCoeff x₀ i p * s ^ i
  let g' : ℕ → ℝ → ℝ := fun i s ↦ match i with
    | 0 => 0
    | k + 1 => ((k : ℝ) + 1) * ode.powerCoeff x₀ (k + 1) p * s ^ k
  let u : ℕ → ℝ := fun i ↦ match i with
    | 0 => 0
    | k + 1 => ((k : ℝ) + 1) * max 1 (l1VecNorm x₀) * (ode.h2 x₀) ^ (k + 1) * r ^ k
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hq0 : 0 ≤ ode.h2 x₀ * r := mul_nonneg h2_nonneg hr_pos.le
    have hqn : ‖ode.h2 x₀ * r‖ < 1 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hr_mul
    have hs1 : Summable fun k : ℕ ↦ (k : ℝ) * (ode.h2 x₀ * r) ^ k := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hqn
    have hs2 : Summable fun k : ℕ ↦ (ode.h2 x₀ * r) ^ k :=
      summable_geometric_of_lt_one hq0 hr_mul
    have heq : (fun k : ℕ ↦ u (k + 1)) = fun k : ℕ ↦
        (max 1 (l1VecNorm x₀) * ode.h2 x₀) *
          ((k : ℝ) * (ode.h2 x₀ * r) ^ k + (ode.h2 x₀ * r) ^ k) := by
      ext k
      simp only [u, pow_succ', mul_pow]
      ring
    rw [heq]
    exact (hs1.add hs2).mul_left _
  have hg : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n s) s := by
    intro n s _
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const s (ode.powerCoeff x₀ 0 p)
    | succ k =>
      have hd := (hasDerivAt_pow (k + 1) s).const_mul (ode.powerCoeff x₀ (k + 1) p)
      simpa [g, g', mul_assoc, mul_left_comm, mul_comm] using hd
  have hg' : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-r) r → ‖g' n s‖ ≤ u n := by
    intro n s hs
    cases n with
    | zero => simp [g', u]
    | succ k =>
      have hs_abs : |s| ≤ r := (abs_lt.mpr hs).le
      have hcoef : |ode.powerCoeff x₀ (k + 1) p| ≤
          max 1 (l1VecNorm x₀) * (ode.h2 x₀) ^ (k + 1) :=
        (abs_apply_le_l1VecNorm _ p).trans (ode.l1VecNorm_powerCoeff_le_max x₀ (k + 1))
      have hM : 0 ≤ max 1 (l1VecNorm x₀) * (ode.h2 x₀) ^ (k + 1) :=
        mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (pow_nonneg h2_nonneg _)
      calc
        ‖g' (k + 1) s‖
            = ((k : ℝ) + 1) * |ode.powerCoeff x₀ (k + 1) p| * |s| ^ k := by
          simp [g', Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
        _ ≤ ((k : ℝ) + 1) * (max 1 (l1VecNorm x₀) * (ode.h2 x₀) ^ (k + 1)) * r ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcoef (by positivity))
            (pow_le_pow_left₀ (abs_nonneg s) hs_abs k) (pow_nonneg (abs_nonneg s) k)
            (mul_nonneg (by positivity) hM)
        _ = u (k + 1) := by simp [u, mul_assoc]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  have ht_mem : t ∈ Set.Ioo (-r) r := abs_lt.mp hr_gt
  have hg0 : Summable fun n : ℕ ↦ g n 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.notMem_singleton.mp hn)
    simp [g]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    h0_mem hg0 ht_mem
  have hg'_summable : Summable fun n : ℕ ↦ g' n t :=
    .of_norm_bounded hu fun n ↦ hg' n t ht_mem
  have hshift : (∑' n : ℕ, g' n t) =
      ∑' i : ℕ, ((i : ℝ) + 1) * ode.powerCoeff x₀ (i + 1) p * t ^ i := by
    rw [hg'_summable.tsum_eq_zero_add]
    simp [g']
  have hc_abs : ∀ q : Fin d, Summable fun i : ℕ ↦ ‖ode.powerCoeff x₀ i q * t ^ i‖ := fun q ↦ by
    simpa only [Real.norm_eq_abs] using ode.summable_abs_powerCoeff_mul_pow x₀ ht q
  have hlin_sum : ∀ q : Fin d,
      Summable fun i : ℕ ↦ ode.lin p q * (ode.powerCoeff x₀ i q * t ^ i) :=
    fun q ↦ (ode.summable_powerCoeff_mul_pow x₀ ht q).mul_left (ode.lin p q)
  have hlin_eq : (fun i : ℕ ↦ (ode.lin.mulVec (ode.powerCoeff x₀ i)) p * t ^ i) =
      fun i : ℕ ↦ ∑ q : Fin d, ode.lin p q * (ode.powerCoeff x₀ i q * t ^ i) := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have hlin_all : Summable fun i : ℕ ↦ (ode.lin.mulVec (ode.powerCoeff x₀ i)) p * t ^ i :=
    hlin_eq ▸ summable_sum fun q _ ↦ hlin_sum q
  have hlin_tsum :
      (∑' i : ℕ, (ode.lin.mulVec (ode.powerCoeff x₀ i)) p * t ^ i) =
        (ode.lin.mulVec (ode.seriesSum x₀ t)) p := by
    rw [hlin_eq, Summable.tsum_finsetSum (fun q _ ↦ hlin_sum q)]
    simp [Matrix.mulVec, dotProduct, tsum_mul_left, seriesSum_apply]
  have hcauchy_sum : ∀ a b : Fin d,
      Summable fun i : ℕ ↦
        ode.quad p a b * ∑ j ∈ Finset.range (i + 1),
          (ode.powerCoeff x₀ j b * t ^ j) * (ode.powerCoeff x₀ (i - j) a * t ^ (i - j)) :=
    fun a b ↦ ((summable_norm_sum_mul_range_of_summable_norm
      (hc_abs b) (hc_abs a)).of_norm).mul_left _
  have hquad_eq :
      (fun i : ℕ ↦ (∑ j ∈ Finset.range (i + 1),
          dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
            (ode.powerCoeff x₀ (i - j))) * t ^ i) =
        fun i : ℕ ↦ ∑ a : Fin d, ∑ b : Fin d, ode.quad p a b * ∑ j ∈ Finset.range (i + 1),
          (ode.powerCoeff x₀ j b * t ^ j) * (ode.powerCoeff x₀ (i - j) a * t ^ (i - j)) := by
    ext i
    rw [Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range (i + 1),
        dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j)) (ode.powerCoeff x₀ (i - j)) *
            t ^ i =
          ∑ a : Fin d, ∑ b : Fin d, ode.quad p a b *
            ((ode.powerCoeff x₀ j b * t ^ j) * (ode.powerCoeff x₀ (i - j) a * t ^ (i - j))) := by
      intro j hj
      have htp : t ^ i = t ^ j * t ^ (i - j) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, htp]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
  have hquad_all : Summable fun i : ℕ ↦
      (∑ j ∈ Finset.range (i + 1),
        dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j)) (ode.powerCoeff x₀ (i - j))) *
          t ^ i :=
    hquad_eq ▸ summable_sum fun a _ ↦ summable_sum fun b _ ↦ hcauchy_sum a b
  have hquad_tsum :
      (∑' i : ℕ, (∑ j ∈ Finset.range (i + 1),
          dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j)) (ode.powerCoeff x₀ (i - j))) *
            t ^ i) =
        ode.quadMap (ode.seriesSum x₀ t) p := by
    rw [hquad_eq, Summable.tsum_finsetSum (fun a _ ↦ summable_sum fun b _ ↦ hcauchy_sum a b)]
    have hinner : ∀ a : Fin d,
        (∑' i : ℕ, ∑ b : Fin d, ode.quad p a b * ∑ j ∈ Finset.range (i + 1),
          (ode.powerCoeff x₀ j b * t ^ j) * (ode.powerCoeff x₀ (i - j) a * t ^ (i - j))) =
          (∑ b : Fin d, ode.quad p a b * ode.seriesSum x₀ t b) * ode.seriesSum x₀ t a := by
      intro a
      rw [Summable.tsum_finsetSum (fun b _ ↦ hcauchy_sum a b)]
      have hb : ∀ b : Fin d,
          (∑' i : ℕ, ode.quad p a b * ∑ j ∈ Finset.range (i + 1),
            (ode.powerCoeff x₀ j b * t ^ j) * (ode.powerCoeff x₀ (i - j) a * t ^ (i - j))) =
            ode.quad p a b * (ode.seriesSum x₀ t b * ode.seriesSum x₀ t a) := fun b ↦ by
        rw [tsum_mul_left,
          ← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hc_abs b) (hc_abs a)]
        rfl
      simp_rw [hb, ← mul_assoc, ← Finset.sum_mul]
    simp_rw [hinner, quadMap_apply, dotProduct, Matrix.mulVec]
    rfl
  have hmatch : (∑' n : ℕ, g' n t) = ode.rhs (ode.seriesSum x₀ t) p := by
    rw [hshift]
    have hrec : (fun i : ℕ ↦ ((i : ℝ) + 1) * ode.powerCoeff x₀ (i + 1) p * t ^ i) =
        fun i : ℕ ↦ (ode.lin.mulVec (ode.powerCoeff x₀ i)) p * t ^ i +
          (∑ j ∈ Finset.range (i + 1),
            dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
              (ode.powerCoeff x₀ (i - j))) * t ^ i := by
      ext i
      have h := congrFun (ode.mul_succ_powerCoeff_succ x₀ i) p
      have hi : ((i : ℝ) + 1) * ode.powerCoeff x₀ (i + 1) p =
          (ode.lin.mulVec (ode.powerCoeff x₀ i)) p +
            ∑ j ∈ Finset.range (i + 1),
              dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
                (ode.powerCoeff x₀ (i - j)) := by
        simpa [Pi.smul_apply, smul_eq_mul] using h
      rw [hi, add_mul]
    rw [hrec, hlin_all.tsum_add hquad_all, hlin_tsum, hquad_tsum, rhs_apply]
  simpa only [seriesSum_apply, g, hmatch] using hderiv

/-- Exact ODE solution property on the guaranteed step segment $|t| \le \Delta t$. -/
theorem hasDerivAt_seriesSum_of_le_stepLength {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ ode.stepLength δ x₀) :
    HasDerivAt (ode.seriesSum x₀) (ode.rhs (ode.seriesSum x₀ t)) t :=
  ode.hasDerivAt_seriesSum x₀
    ((mul_le_mul_of_nonneg_left ht (ode.h2_nonneg x₀)).trans_lt
      (ode.h2_mul_stepLength_lt_one hδ x₀))

private lemma eqOn_Icc_zero_of_lipschitzOnWith {d : ℕ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    (hv : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K v (Metric.closedBall 0 R))
    {b : ℝ} {f g : ℝ → (Fin d → ℝ)} (h0 : f 0 = g 0)
    (hf : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt f (v (f u)) (Set.Icc 0 b) u)
    (hg : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt g (v (g u)) (Set.Icc 0 b) u) :
    ∀ u ∈ Set.Icc 0 b, f u = g u := by
  have hf_cont : ContinuousOn f (Set.Icc 0 b) := fun u hu ↦ (hf u hu).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := fun u hu ↦ (hg u hu).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let R : ℝ := max R₁ R₂
  obtain ⟨K, hK⟩ := hv R
  have hf_mem : ∀ u ∈ Set.Ico 0 b, f u ∈ Metric.closedBall (0 : Fin d → ℝ) R := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₁ u (Set.Ico_subset_Icc_self hu)).trans (le_max_left R₁ R₂)
  have hg_mem : ∀ u ∈ Set.Ico 0 b, g u ∈ Metric.closedBall (0 : Fin d → ℝ) R := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₂ u (Set.Ico_subset_Icc_self hu)).trans (le_max_right R₁ R₂)
  have hf' : ∀ u ∈ Set.Ico 0 b, HasDerivWithinAt f (v (f u)) (Set.Ici u) u := fun u hu ↦
    (hf u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have hg' : ∀ u ∈ Set.Ico 0 b, HasDerivWithinAt g (v (g u)) (Set.Ici u) u := fun u hu ↦
    (hg u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  intro u hu
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ ↦ v) (s := fun _ ↦ Metric.closedBall 0 R) (δ := 0)
    (fun _ _ ↦ hK) hf_cont hf' hf_mem hg_cont hg' hg_mem (by simp [h0]) u hu
  rw [zero_mul, dist_le_zero] at hdist
  exact hdist

/-- Autonomous IVP uniqueness by Grönwall's inequality: any solution `y` of
$\dot{y} = \mathrm{rhs}(y)$ with $y(0) = x_0$ on `Set.uIcc 0 t` where $h_2(x_0)|t| < 1$
coincides with `ode.seriesSum x₀` throughout `Set.uIcc 0 t` (for both $t \ge 0$ and $t \le 0$). -/
theorem eq_seriesSum_of_hasDerivWithinAt {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    {t : ℝ} (ht : ode.h2 x₀ * |t| < 1) {y : ℝ → (Fin d → ℝ)} (hy0 : y 0 = x₀)
    (hy : ∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt y (ode.rhs (y s)) (Set.uIcc 0 t) s) :
    ∀ s ∈ Set.uIcc 0 t, y s = ode.seriesSum x₀ s := by
  have hz_deriv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (ode.seriesSum x₀) (ode.rhs (ode.seriesSum x₀ s)) s := by
    intro s hs
    have hs_abs : |s| ≤ |t| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [Set.uIcc_of_le ht0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg ht0]
        exact hs.2
      · rw [Set.uIcc_of_ge ht0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]
        linarith [hs.1]
    exact ode.hasDerivAt_seriesSum x₀
      ((mul_le_mul_of_nonneg_left hs_abs (ode.h2_nonneg x₀)).trans_lt ht)
  rcases le_total 0 t with ht0 | ht0
  · rw [Set.uIcc_of_le ht0] at hy hz_deriv ⊢
    have hv : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K ode.rhs (Metric.closedBall 0 R) :=
      fun R ↦ ⟨_, ode.lipschitzOnWith_rhs_closedBall R⟩
    exact eqOn_Icc_zero_of_lipschitzOnWith hv
      (by simp [hy0]) hy (fun s hs ↦ (hz_deriv s hs).hasDerivWithinAt)
  · rw [Set.uIcc_of_ge ht0] at hy hz_deriv ⊢
    have hv : ∀ R : ℝ, ∃ K : ℝ≥0,
        LipschitzOnWith K (fun x : Fin d → ℝ ↦ -ode.rhs x) (Metric.closedBall 0 R) :=
      fun R ↦ ⟨_, (ode.lipschitzOnWith_rhs_closedBall R).neg⟩
    have hf_rev : ∀ u ∈ Set.Icc 0 (-t),
        HasDerivWithinAt (fun v ↦ y (-v)) (-ode.rhs (y (-u))) (Set.Icc 0 (-t)) u := by
      intro u hu
      have hu' : -u ∈ Set.Icc t 0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hmap : Set.MapsTo (fun v : ℝ ↦ -v) (Set.Icc 0 (-t)) (Set.Icc t 0) :=
        fun v hv ↦ ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have hneg : HasDerivWithinAt (fun v : ℝ ↦ -v) (-1) (Set.Icc 0 (-t)) u :=
        (hasDerivAt_neg u).hasDerivWithinAt
      have hcomp := (hy (-u) hu').scomp u hneg hmap
      simpa only [Function.comp_def, neg_one_smul] using hcomp
    have hg_rev : ∀ u ∈ Set.Icc 0 (-t),
        HasDerivWithinAt (fun v ↦ ode.seriesSum x₀ (-v)) (-ode.rhs (ode.seriesSum x₀ (-u)))
          (Set.Icc 0 (-t)) u := by
      intro u hu
      have hu' : -u ∈ Set.Icc t 0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hcomp :=
        ((hz_deriv (-u) hu').scomp u (hasDerivAt_neg u)).hasDerivWithinAt (s := Set.Icc 0 (-t))
      simpa only [Function.comp_def, neg_one_smul] using hcomp
    have hrev := eqOn_Icc_zero_of_lipschitzOnWith hv
      (by simp [hy0]) hf_rev hg_rev
    intro s hs
    have hs' : -s ∈ Set.Icc 0 (-t) := ⟨neg_nonneg.mpr hs.2, neg_le_neg hs.1⟩
    simpa only [neg_neg] using hrev (-s) hs'

/-- Autonomous IVP uniqueness when `y` has full `HasDerivAt` along `Set.uIcc 0 t`. -/
theorem eq_seriesSum_of_hasDerivAt {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    {t : ℝ} (ht : ode.h2 x₀ * |t| < 1) {y : ℝ → (Fin d → ℝ)} (hy0 : y 0 = x₀)
    (hy : ∀ s ∈ Set.uIcc 0 t, HasDerivAt y (ode.rhs (y s)) s) :
    ∀ s ∈ Set.uIcc 0 t, y s = ode.seriesSum x₀ s :=
  ode.eq_seriesSum_of_hasDerivWithinAt x₀ ht hy0 fun s hs ↦ (hy s hs).hasDerivWithinAt

/-- Semigroup / gluing step: any solution on `Set.uIcc t₀ (t₀ + Δt)` with
$|\Delta t| \le \Delta t_{\mathrm{step}}(y(t_0))$ agrees at $t_0 + \Delta t$ with
`ode.seriesSum (y t₀) Δt`. -/
theorem eq_seriesSum_shift {d : ℕ} (ode : QuadraticODE d) {δ t₀ Δt : ℝ} (hδ : 0 < δ)
    {y : ℝ → (Fin d → ℝ)} (hΔt : |Δt| ≤ ode.stepLength δ (y t₀))
    (hy : ∀ s ∈ Set.uIcc t₀ (t₀ + Δt),
      HasDerivWithinAt y (ode.rhs (y s)) (Set.uIcc t₀ (t₀ + Δt)) s) :
    y (t₀ + Δt) = ode.seriesSum (y t₀) Δt := by
  have hlt : ode.h2 (y t₀) * |Δt| < 1 :=
    (mul_le_mul_of_nonneg_left hΔt (ode.h2_nonneg _)).trans_lt (ode.h2_mul_stepLength_lt_one hδ _)
  have hshift_deriv : ∀ s ∈ Set.uIcc 0 Δt,
      HasDerivWithinAt (fun τ ↦ y (t₀ + τ)) (ode.rhs (y (t₀ + s))) (Set.uIcc 0 Δt) s := by
    intro s hs
    have hmem : t₀ + s ∈ Set.uIcc t₀ (t₀ + Δt) := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
      · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
    have hmap : Set.MapsTo (fun τ : ℝ ↦ t₀ + τ) (Set.uIcc 0 Δt) (Set.uIcc t₀ (t₀ + Δt)) := by
      intro τ hτ
      rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
      · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
    have hadd : HasDerivWithinAt (fun τ : ℝ ↦ t₀ + τ) 1 (Set.uIcc 0 Δt) s :=
      ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
    have hcomp := (hy (t₀ + s) hmem).scomp s hadd hmap
    simpa only [Function.comp_def, one_smul] using hcomp
  have heq := ode.eq_seriesSum_of_hasDerivWithinAt (y t₀) hlt (by rw [add_zero]) hshift_deriv
  exact heq Δt Set.right_mem_uIcc

/-- Exact forward-backward round-trip identity: stepping forward by $\Delta t$ and backward by
$-\Delta t$ within the guaranteed convergence disks recovers the exact initial condition $x_0$. -/
theorem seriesSum_neg_seriesSum {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) {δ Δt : ℝ}
    (hδ : 0 < δ) (h1 : |Δt| ≤ ode.stepLength δ x₀)
    (h2 : |Δt| ≤ ode.stepLength δ (ode.seriesSum x₀ Δt)) :
    ode.seriesSum (ode.seriesSum x₀ Δt) (-Δt) = x₀ := by
  have hy : ∀ s ∈ Set.uIcc Δt (Δt + (-Δt)),
      HasDerivWithinAt (ode.seriesSum x₀) (ode.rhs (ode.seriesSum x₀ s))
        (Set.uIcc Δt (Δt + (-Δt))) s := by
    intro s hs
    rw [add_neg_cancel] at hs
    have hs_abs : |s| ≤ |Δt| := by
      rcases le_total 0 Δt with hΔ | hΔ
      · rw [Set.uIcc_of_ge hΔ] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg hΔ]
        exact hs.2
      · rw [Set.uIcc_of_le hΔ] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos hΔ]
        linarith [hs.1]
    exact (ode.hasDerivAt_seriesSum_of_le_stepLength x₀ hδ (hs_abs.trans h1)).hasDerivWithinAt
  have hneg : |-Δt| ≤ ode.stepLength δ (ode.seriesSum x₀ Δt) := by simpa only [abs_neg] using h2
  have hshift := ode.eq_seriesSum_shift hδ hneg hy
  simpa only [add_neg_cancel, seriesSum_zero] using hshift.symm

end QuadraticODE

end ExactSolutionAndUniqueness

section Benchmark

/-- The scalar Riccati ODE $\dot{x} = -x^2$ represented as a `QuadraticODE 1`. -/
def riccatiScalarODE : QuadraticODE 1 where
  lin := 0
  quad := fun _ ↦ Matrix.of (fun _ _ ↦ -1)

/-- Unfolding lemma for `riccatiScalarODE`. -/
theorem riccatiScalarODE_def :
    riccatiScalarODE = ⟨0, fun _ ↦ Matrix.of (fun _ _ ↦ -1)⟩ := rfl

/-- Vector field evaluation of `riccatiScalarODE` gives $\dot{x}_0 = -x_0^2$. -/
theorem riccatiScalarODE_rhs (x : Fin 1 → ℝ) :
    riccatiScalarODE.rhs x 0 = -(x 0) ^ 2 := by
  simp [riccatiScalarODE, QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply,
    Matrix.mulVec, dotProduct, sq]

/-- Exact computation of `riccatiScalarODE.mu`. -/
theorem riccatiScalarODE_mu : riccatiScalarODE.mu = 1 := by
  have hQ : l1MatrixNorm (riccatiScalarODE.quad 0) = 1 :=
    l1MatrixNorm_eq_of_col_bounds zero_le_one
      (fun _ ↦ by simp [riccatiScalarODE]) ⟨0, by simp [riccatiScalarODE]⟩
  simpa only [Nat.cast_one, one_mul] using
    riccatiScalarODE.mu_eq_of_quad_bounds zero_le_one
      (fun p ↦ by fin_cases p; exact hQ.le) ⟨0, hQ⟩

/-- Exact computation of `riccatiScalarODE.h2` at unit initial value $x_0 \equiv 1$. -/
theorem riccatiScalarODE_h2 : riccatiScalarODE.h2 (fun _ ↦ 1) = 1 := by
  have hx : l1VecNorm (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by simp [l1VecNorm_def]
  rw [riccatiScalarODE.h2_of_le_one hx.le, riccatiScalarODE_mu]
  simp [riccatiScalarODE]

/-- Exact closed form $\alpha_i = (-1)^i$ for the power-series coefficients of the scalar
Riccati IVP $\dot{x} = -x^2$, $x(0) = 1$. -/
theorem riccatiScalarODE_powerCoeff (i : ℕ) :
    riccatiScalarODE.powerCoeff (fun _ ↦ 1) i 0 = (-1 : ℝ) ^ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ k =>
      have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
      have hterm : ∀ j ∈ Finset.range (k + 1),
          dotProduct
            ((riccatiScalarODE.quad 0).mulVec (riccatiScalarODE.powerCoeff (fun _ ↦ 1) j))
            (riccatiScalarODE.powerCoeff (fun _ ↦ 1) (k - j)) = (-1 : ℝ) ^ (k + 1) := by
        intro j hj
        have hjlt : j < k + 1 := Finset.mem_range.mp hj
        have hsub_lt : k - j < k + 1 := Nat.lt_succ_of_le (Nat.sub_le k j)
        have h1 := ih j hjlt
        have h2 := ih (k - j) hsub_lt
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue]
        rw [h1, h2]
        simp only [riccatiScalarODE, Matrix.of_apply]
        have hjle : j ≤ k := Nat.lt_succ_iff.mp hjlt
        calc
          (-1 * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ (k - j)
              = -1 * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j)) := by ring
          _ = -1 * (-1 : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_of_le hjle]
          _ = (-1 : ℝ) ^ (k + 1) := by rw [pow_succ']
      rw [riccatiScalarODE.powerCoeff_succ_apply]
      have hlin :
          (riccatiScalarODE.lin.mulVec (riccatiScalarODE.powerCoeff (fun _ ↦ 1) k)) 0 = 0 := by
        simp [riccatiScalarODE]
      rw [hlin, zero_add, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- The convergent power series for $\dot{x} = -x^2$, $x(0) = 1$ equals $(1 + t)^{-1}$ for
all $|t| < 1$. -/
theorem riccatiScalarODE_seriesSum {t : ℝ} (ht : |t| < 1) :
    riccatiScalarODE.seriesSum (fun _ ↦ 1) t 0 = (1 + t)⁻¹ := by
  have heq : (fun i : ℕ ↦ riccatiScalarODE.powerCoeff (fun _ ↦ 1) i 0 * t ^ i) =
      fun i : ℕ ↦ (-t) ^ i := by
    ext i
    rw [riccatiScalarODE_powerCoeff i, ← mul_pow, neg_one_mul]
  rw [riccatiScalarODE.seriesSum_apply, heq, tsum_geometric_of_norm_lt_one (by simpa using ht)]
  ring_nf

end Benchmark

end Papers.arxiv_2011_10664
