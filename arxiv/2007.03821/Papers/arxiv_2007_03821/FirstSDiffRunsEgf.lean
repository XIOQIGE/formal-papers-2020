module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Nabawanda, F. Rakotondrajao, A. S.
   Bamunoba, "Run Distribution Over Flattened Partitions", arXiv:2007.03821 (v1),
   https://arxiv.org/abs/2007.03821v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03821.FirstSDiffRuns
public import Papers.arxiv_2007_03821.GeneratingFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import TauCeti.RingTheory.PowerSeries.Radius
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generating Function for Flattened Partitions with First $s$ Elements in Different Runs

Formalizes the bivariate exponential generating function $F^{[s]}(x, u)$ for $f_{n, k}^{(s)}$
(`arXiv:2007.03821v1`, Section 3 , Theorem ):

- Run-distribution polynomials `flattenedDiffRunPoly`
  ($f_n^{(s)}(x) = \sum_{\sigma} x^{\mathrm{run}(\sigma)}$ over flattened partitions of $[n]$
  whose first $s$ entries lie in different runs) and the recurrence `flattenedDiffRunPoly_succ`.
- Formal bivariate EGF `flattenedDiffEgf` ($F^{[s]}(x, u) = \sum_{n \ge 0} f_n^{(s)}(x)
  \frac{u^n}{n!}$) and the literal shifted source series `flattenedDiffShiftedEgf`
  (`main.tex:375`).
- Repaired Theorem  (`iterate_derivative_flattenedDiffEgf` and closed form
  `iterate_derivative_flattenedDiffEgf_closed`): for all $s \ge 1$,
  $\frac{\partial^s F^{[s]}}{\partial u^s} = \bigl(x(e^u - 1)\bigr)^{s-1}
  \frac{\partial F}{\partial u} = \bigl(x(e^u - 1)\bigr)^{s-1} x \exp(x(e^u - 1) + u(1 - x))$,
  together with `PowerSeries.evalY` specialization and real-analytic `iteratedDeriv` evaluation
  `iteratedDeriv_flattenedDiffAnalyticEgf`.
- Counterexamples `source_ddw_shifted_false_s1`, `source_ddw_shifted_false_s2`,
  `source_ddw_false_s1`, and `source_ddw_false_s2` refuting the off-by-one source formula
  `\eqref{ddw}` for both indexing conventions.

## Main declarations

- `Papers.arxiv_2007_03821.flattenedDiffRunPoly`,
  `Papers.arxiv_2007_03821.flattenedDiffRunPoly_succ`.
- `Papers.arxiv_2007_03821.flattenedDiffEgf`,
  `Papers.arxiv_2007_03821.flattenedDiffShiftedEgf`.
- `Papers.arxiv_2007_03821.iterate_derivative_flattenedDiffEgf`,
  `Papers.arxiv_2007_03821.iterate_derivative_flattenedDiffEgf_closed`,
  `Papers.arxiv_2007_03821.evalY_iterate_derivative_flattenedDiffEgf`.
- `Papers.arxiv_2007_03821.isEntire_evalY_flattenedDiffEgf`,
  `Papers.arxiv_2007_03821.flattenedDiffAnalyticEgf`,
  `Papers.arxiv_2007_03821.iteratedDeriv_flattenedDiffAnalyticEgf`.
- `Papers.arxiv_2007_03821.source_ddw_shifted_false_s1`,
  `Papers.arxiv_2007_03821.source_ddw_shifted_false_s2`,
  `Papers.arxiv_2007_03821.source_ddw_false_s1`,
  `Papers.arxiv_2007_03821.source_ddw_false_s2`.

## Source correspondence

- `main.tex` (v1), Section 3 (, `main.tex:368-395`),
  Theorem  and Equation `\eqref{ddw}`.

## Formalization Notes

- `main.tex:369-371, 375` (Theorem ): defines $F^{[s]}(x, u)$ with shifted index
  $f_{n+s, k}^{(s)}$ in `main.tex:375` while asserting $\partial^s F^{[s]} / \partial u^s$
  equals $(x(e^u - 1))^s F(x, u)$ in `\eqref{ddw}`, which is off by one derivative and one
  factor of $x(e^u - 1)$; the true identity for $F^{[s]}(x, u) = \sum_{n \ge 0} f_n^{(s)}(x)
  u^n / n!$ and $s \ge 1$ is $\partial^s F^{[s]} / \partial u^s = (x(e^u - 1))^{s-1}
  \partial F / \partial u$.
-/

public section

namespace Papers.arxiv_2007_03821

open Equiv (Perm)
open Finset
open scoped Polynomial PowerSeries

attribute [local instance] instDecidablePredFirstSDiffRuns

/-! ### 1. Run-distribution polynomials and generating series for `f_{n, k}^{(s)}` -/

section PolynomialAndEgf

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R m) f s

/-- Run-distribution polynomial `f_n^{(s)}(X) = ∑_{σ} X^{runCount σ}` over flattened partitions
of `Fin n` whose first `s` elements belong to different runs. -/
noncomputable def flattenedDiffRunPoly (R : Type*) [Semiring R] (s n : ℕ) : Polynomial R :=
  ∑ σ ∈ (flattenedPerms n).filter (FirstSDiffRuns s), Polynomial.X ^ runCount σ

theorem flattenedDiffRunPoly_def (R : Type*) [Semiring R] (s n : ℕ) :
    flattenedDiffRunPoly R s n =
      ∑ σ ∈ (flattenedPerms n).filter (FirstSDiffRuns s), Polynomial.X ^ runCount σ := by rfl

/-- The `k`-th coefficient of `flattenedDiffRunPoly R s n` is `(flattenedDiffCount s n k : R)`. -/
@[simp, grind =]
theorem coeff_flattenedDiffRunPoly (R : Type*) [Semiring R] (s n k : ℕ) :
    (flattenedDiffRunPoly R s n).coeff k = (flattenedDiffCount s n k : R) := by
  rw [flattenedDiffRunPoly_def, poly_coeff_sum]
  simp_rw [Polynomial.coeff_X_pow]
  have hcongr :
      (∑ x ∈ (flattenedPerms n).filter (FirstSDiffRuns s),
        (if k = runCount x then (1 : R) else 0)) =
        ∑ x ∈ (flattenedPerms n).filter (FirstSDiffRuns s),
          (if runCount x = k then (1 : R) else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  rw [hcongr, Finset.sum_boole, flattenedDiffCount_def, flattenedDiffRuns_def]
  congr 2
  ext σ
  simp only [Finset.mem_filter, mem_flattenedPermsRuns_iff, mem_flattenedPerms_iff]
  tauto

@[simp, grind =]
theorem flattenedDiffRunPoly_zero_left (R : Type*) [Semiring R] (n : ℕ) :
    flattenedDiffRunPoly R 0 n = flattenedRunPoly R n := by
  ext k
  rw [coeff_flattenedDiffRunPoly, coeff_flattenedRunPoly, flattenedDiffCount_zero_left]

theorem flattenedDiffRunPoly_one_left (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    flattenedDiffRunPoly R 1 n = flattenedRunPoly R n := by
  ext k
  rw [coeff_flattenedDiffRunPoly, coeff_flattenedRunPoly, flattenedDiffCount_one_left hn]

@[simp, grind =]
theorem flattenedDiffRunPoly_one_left_zero (R : Type*) [Semiring R] :
    flattenedDiffRunPoly R 1 0 = 0 := by
  ext k
  rw [coeff_flattenedDiffRunPoly, flattenedDiffCount_eq_zero_of_lt (by omega), Nat.cast_zero,
    Polynomial.coeff_zero]

theorem flattenedDiffRunPoly_eq_zero_of_lt (R : Type*) [Semiring R] {s n : ℕ} (hn : n < s) :
    flattenedDiffRunPoly R s n = 0 := by
  ext k
  rw [coeff_flattenedDiffRunPoly, flattenedDiffCount_eq_zero_of_lt hn, Nat.cast_zero,
    Polynomial.coeff_zero]

theorem flattenedDiffRunPoly_self_eq_zero (R : Type*) [Semiring R] {s : ℕ} (hs : 2 ≤ s) :
    flattenedDiffRunPoly R s s = 0 := by
  ext k
  rw [coeff_flattenedDiffRunPoly, flattenedDiffCount_self_eq_zero hs, Nat.cast_zero,
    Polynomial.coeff_zero]

/-- Polynomial recurrence corresponding to `flattenedDiffCount_succ` (`1 ≤ s`). -/
theorem flattenedDiffRunPoly_succ (R : Type*) [Semiring R] {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    flattenedDiffRunPoly R (s + 1) (n + s + 1) =
      Polynomial.X *
        ∑ i ∈ Finset.Icc 1 n,
          Polynomial.C (n.choose i : R) * flattenedDiffRunPoly R s (n + s - i) := by
  ext k
  cases k with
  | zero =>
    rw [coeff_flattenedDiffRunPoly, flattenedDiffCount_eq_zero_of_k_lt (by omega), Nat.cast_zero,
      Polynomial.coeff_X_mul_zero]
  | succ m =>
    rw [coeff_flattenedDiffRunPoly, flattenedDiffCount_succ s n (m + 1) hs (Nat.succ_pos m),
      Nat.cast_sum, Polynomial.coeff_X_mul, poly_coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_mul, Polynomial.coeff_C_mul, coeff_flattenedDiffRunPoly, Nat.add_sub_cancel]

/-- Bivariate exponential generating series
`F^{[s]}(x, u) = ∑_{n ≥ 0} flattenedDiffRunPoly A s n * u^n / n!` in `(Polynomial A)⟦X⟧`. -/
noncomputable def flattenedDiffEgf (A : Type*) [CommRing A] [Algebra ℚ A] (s : ℕ) :
    PowerSeries (Polynomial A) :=
  PowerSeries.egf (flattenedDiffRunPoly A s)

theorem flattenedDiffEgf_def (A : Type*) [CommRing A] [Algebra ℚ A] (s : ℕ) :
    flattenedDiffEgf A s = PowerSeries.egf (flattenedDiffRunPoly A s) := by rfl

@[simp, grind =]
theorem flattenedDiffEgf_one_eq (A : Type*) [CommRing A] [Algebra ℚ A] :
    flattenedDiffEgf A 1 = flattenedEgf A := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [flattenedDiffEgf_def, flattenedEgf_def, PowerSeries.coeff_egf, PowerSeries.coeff_egf]
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      flattenedDiffRunPoly_one_left A (by omega)]

/-- Literal shifted source series (`main.tex:375`):
`F^{[s]}_{src}(x, u) = ∑_{n ≥ 1} flattenedDiffRunPoly A s (n + s) * u^n / n!`. -/
noncomputable def flattenedDiffShiftedEgf (A : Type*) [CommRing A] [Algebra ℚ A] (s : ℕ) :
    PowerSeries (Polynomial A) :=
  PowerSeries.egf (fun n ↦ if n = 0 then 0 else flattenedDiffRunPoly A s (n + s))

theorem flattenedDiffShiftedEgf_def (A : Type*) [CommRing A] [Algebra ℚ A] (s : ℕ) :
    flattenedDiffShiftedEgf A s =
      PowerSeries.egf (fun n ↦ if n = 0 then 0 else flattenedDiffRunPoly A s (n + s)) := by
  rfl

private lemma iterate_derivative_egf {R : Type*} [CommRing R] [Algebra ℚ R] (t : ℕ)
    (f : ℕ → R) :
    (PowerSeries.derivative^[t]) (PowerSeries.egf f) = PowerSeries.egf (fun n ↦ f (n + t)) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, PowerSeries.derivative_egf]
    congr 1
    funext n
    rw [Nat.add_assoc, Nat.add_comm 1 t]

theorem flattenedDiffShiftedEgf_eq_iterate_derivative (A : Type*) [CommRing A] [Algebra ℚ A]
    {s : ℕ} (hs : 2 ≤ s) :
    flattenedDiffShiftedEgf A s = (PowerSeries.derivative^[s]) (flattenedDiffEgf A s) := by
  rw [flattenedDiffShiftedEgf_def, flattenedDiffEgf_def, iterate_derivative_egf]
  congr 1
  funext n
  cases n with
  | zero => simp [flattenedDiffRunPoly_self_eq_zero A hs]
  | succ m => simp

end PolynomialAndEgf

/-! ### 2. Repaired Theorem  and `PowerSeries.evalY` specialization -/

section RepairedDdw

private lemma exp_sub_one_eq_egf (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.exp R - 1 = PowerSeries.egf (fun n ↦ if n = 0 then (0 : R) else 1) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, PowerSeries.coeff_egf]
    simp
  | succ m =>
    rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, PowerSeries.coeff_egf,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), sub_zero, mul_one]

/-- Step identity for `1 ≤ s`:
`(d/du)^{s+1} F^{[s+1]}(x, u) = x (e^u - 1) * (d/du)^s F^{[s]}(x, u)` in `(Polynomial A)⟦X⟧`. -/
theorem iterate_derivative_flattenedDiffEgf_succ (A : Type*) [CommRing A] [Algebra ℚ A]
    {s : ℕ} (hs : 1 ≤ s) :
    (PowerSeries.derivative^[s + 1]) (flattenedDiffEgf A (s + 1)) =
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial A) - 1)) *
        (PowerSeries.derivative^[s]) (flattenedDiffEgf A s) := by
  rw [flattenedDiffEgf_def, flattenedDiffEgf_def, iterate_derivative_egf, iterate_derivative_egf,
    mul_assoc, exp_sub_one_eq_egf, PowerSeries.egf_mul, PowerSeries.C_mul_egf]
  congr 1
  funext n
  rw [show n + (s + 1) = n + s + 1 by omega, flattenedDiffRunPoly_succ A hs n]
  congr 1
  symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i : Polynomial A) *
      (if i = 0 then (0 : Polynomial A) else 1) * flattenedDiffRunPoly A s (j + s))]
  rcases n with _ | m
  · simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_zero, zero_mul]
    have hempty : Finset.Icc 1 0 = ∅ := by simp
    rw [hempty, Finset.sum_empty]
  · rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, ↓reduceIte, mul_zero, zero_mul, add_zero]
    have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦
        ⟨by omega, by omega⟩⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj
    simp only [Nat.succ_ne_zero, ↓reduceIte, mul_one, Polynomial.C_eq_natCast]
    rw [show m + 1 - (j + 1) + s = m + 1 + s - (j + 1) by omega]

/-- **Repaired Theorem  (`(Polynomial A)⟦X⟧` derivative form)**:
for all `1 ≤ s`,
`(d/du)^s F^{[s]}(x, u) = (x (exp(u) - 1))^{s - 1} * dF/du`. -/
theorem iterate_derivative_flattenedDiffEgf (A : Type*) [CommRing A] [Algebra ℚ A]
    {s : ℕ} (hs : 1 ≤ s) :
    (PowerSeries.derivative^[s]) (flattenedDiffEgf A s) =
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial A) - 1)) ^ (s - 1) *
        d⁄dX (flattenedEgf A) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  clear hs
  induction t with
  | zero =>
    simp only [zero_add, tsub_self, pow_zero, one_mul, Function.iterate_one,
      flattenedDiffEgf_one_eq]
  | succ t ih =>
    rw [iterate_derivative_flattenedDiffEgf_succ A (by omega), ih,
      show t + 1 + 1 - 1 = t + 1 by omega, show t + 1 - 1 = t by omega, pow_succ']
    ring

/-- **Repaired Theorem  (`(Polynomial A)⟦X⟧` closed form)**:
for all `1 ≤ s`,
`(d/du)^s F^{[s]}(x, u) = (x (exp(u) - 1))^{s - 1} * x exp(x (exp(u) - 1) + u (1 - x))`. -/
theorem iterate_derivative_flattenedDiffEgf_closed (A : Type*) [CommRing A] [Algebra ℚ A]
    {s : ℕ} (hs : 1 ≤ s) :
    (PowerSeries.derivative^[s]) (flattenedDiffEgf A s) =
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial A) - 1)) ^ (s - 1) *
        (PowerSeries.C Polynomial.X *
          (PowerSeries.exp (Polynomial A)).subst
            (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial A) - 1) +
              PowerSeries.X * PowerSeries.C (1 - Polynomial.X))) := by
  rw [iterate_derivative_flattenedDiffEgf A hs, derivative_flattenedEgf]

private lemma evalY_iterate_derivative {A : Type*} [CommRing A] (x : A) (t : ℕ)
    (F : (Polynomial A)⟦X⟧) :
    PowerSeries.evalY x ((PowerSeries.derivative^[t]) F) =
      (PowerSeries.derivative^[t]) (PowerSeries.evalY x F) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      PowerSeries.evalY_derivative, ih]

/-- Specialization of `iterate_derivative_flattenedDiffEgf` at any `x : A`. -/
theorem evalY_iterate_derivative_flattenedDiffEgf {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : A) {s : ℕ} (hs : 1 ≤ s) :
    (PowerSeries.derivative^[s]) (PowerSeries.evalY x (flattenedDiffEgf A s)) =
      (PowerSeries.C x * (PowerSeries.exp A - 1)) ^ (s - 1) *
        PowerSeries.evalY x (d⁄dX (flattenedEgf A)) := by
  rw [← evalY_iterate_derivative, iterate_derivative_flattenedDiffEgf A hs, map_mul, map_pow,
    map_mul, PowerSeries.evalY_C_X, map_sub, map_one,
    show PowerSeries.evalY x (PowerSeries.exp (Polynomial A)) = PowerSeries.exp A by
      rw [PowerSeries.evalY_def, PowerSeries.map_exp]]

/-- Closed-form specialization of repaired Theorem  at any `x : A`. -/
theorem evalY_iterate_derivative_flattenedDiffEgf_closed {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : A) {s : ℕ} (hs : 1 ≤ s) :
    (PowerSeries.derivative^[s]) (PowerSeries.evalY x (flattenedDiffEgf A s)) =
      (PowerSeries.C x * (PowerSeries.exp A - 1)) ^ (s - 1) *
        (PowerSeries.C x *
          (PowerSeries.exp A).subst
            (PowerSeries.C x * (PowerSeries.exp A - 1) +
              PowerSeries.X * PowerSeries.C (1 - x))) := by
  rw [evalY_iterate_derivative_flattenedDiffEgf x hs, evalY_derivative_flattenedEgf]

end RepairedDdw

/-! ### 3. Real-analytic `F^{[s]}(x, u)` and `iteratedDeriv` closed form -/

section AnalyticDdw

/-- For every `s : ℕ` and `x : ℝ`, `PowerSeries.evalY x (flattenedDiffEgf ℝ s)` is entire. -/
theorem isEntire_evalY_flattenedDiffEgf (s : ℕ) (x : ℝ) :
    (PowerSeries.evalY x (flattenedDiffEgf ℝ s)).IsEntire := by
  have hmaj : (PowerSeries.evalY |x| (PowerSeries.egf (flattenedRunPoly ℝ))).IsEntire := by
    rw [egf_flattenedRunPoly_eq, map_add, map_one]
    exact PowerSeries.isEntire_one.add (isEntire_evalY_flattenedEgf |x|)
  rw [← PowerSeries.radius_eq_top_iff] at hmaj ⊢
  have hle :
      (PowerSeries.evalY |x| (PowerSeries.egf (flattenedRunPoly ℝ))).radius ≤
        (PowerSeries.evalY x (flattenedDiffEgf ℝ s)).radius := by
    refine PowerSeries.radius_le_radius_of_norm_coeff_le fun n ↦ ?_
    rw [flattenedDiffEgf_def, PowerSeries.evalY_egf, PowerSeries.coeff_egf, PowerSeries.evalY_egf,
      PowerSeries.coeff_egf]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hpoly : ‖(flattenedDiffRunPoly ℝ s n).eval x‖ ≤ (flattenedRunPoly ℝ n).eval |x| := by
      rw [flattenedDiffRunPoly_def, flattenedRunPoly_def, ← Polynomial.coe_evalRingHom,
        ← Polynomial.coe_evalRingHom, map_sum, map_sum]
      refine (norm_sum_le _ _).trans ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, norm_pow,
        Real.norm_eq_abs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
        positivity
    have hnn : 0 ≤ (flattenedRunPoly ℝ n).eval |x| := by
      rw [flattenedRunPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_nonneg fun σ _ ↦ by
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]; positivity
    exact hpoly.trans_eq (Real.norm_of_nonneg hnn).symm
  exact top_unique (hmaj ▸ hle)

/-- Real-analytic two-variable exponential generating function
`F^{[s]}(x, u) = ∑_{n ≥ 0} f_n^{(s)}(x) u^n / n!` over `ℝ`. -/
noncomputable def flattenedDiffAnalyticEgf (s : ℕ) (x u : ℝ) : ℝ :=
  ∑' n : ℕ, (flattenedDiffRunPoly ℝ s n).eval x * u ^ n / (n.factorial : ℝ)

theorem flattenedDiffAnalyticEgf_def (s : ℕ) (x u : ℝ) :
    flattenedDiffAnalyticEgf s x u =
      ∑' n : ℕ, (flattenedDiffRunPoly ℝ s n).eval x * u ^ n / (n.factorial : ℝ) := by rfl

private lemma evalY_flattenedDiffEgf_coeff_mul_pow (s : ℕ) (x u : ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.evalY x (flattenedDiffEgf ℝ s)) * u ^ n =
      (flattenedDiffRunPoly ℝ s n).eval x * u ^ n / (n.factorial : ℝ) := by
  rw [flattenedDiffEgf_def, PowerSeries.evalY_egf, PowerSeries.coeff_egf]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  ring

theorem flattenedDiffAnalyticEgf_eq_evalAt (s : ℕ) (x u : ℝ) :
    flattenedDiffAnalyticEgf s x u =
      (PowerSeries.evalY x (flattenedDiffEgf ℝ s)).evalAt u := by
  rw [flattenedDiffAnalyticEgf_def, PowerSeries.evalAt_def]
  exact tsum_congr fun n ↦ by rw [smul_eq_mul, evalY_flattenedDiffEgf_coeff_mul_pow]

theorem summable_flattenedDiffAnalyticEgf_term (s : ℕ) (x u : ℝ) :
    Summable (fun n : ℕ ↦ (flattenedDiffRunPoly ℝ s n).eval x * u ^ n / (n.factorial : ℝ)) := by
  have hsum := ((isEntire_evalY_flattenedDiffEgf s x).hasSum_evalAt u).summable
  exact hsum.congr fun n ↦ by rw [smul_eq_mul, evalY_flattenedDiffEgf_coeff_mul_pow]

theorem flattenedDiffAnalyticEgf_one_eq (x u : ℝ) :
    flattenedDiffAnalyticEgf 1 x u = flattenedAnalyticEgf x u := by
  rw [flattenedDiffAnalyticEgf_eq_evalAt, flattenedAnalyticEgf_eq_evalAt, flattenedDiffEgf_one_eq]

private lemma iteratedDeriv_evalAt_of_isEntire (m : ℕ) :
    ∀ {f : ℝ⟦X⟧}, f.IsEntire →
      iteratedDeriv m (f.evalAt : ℝ → ℝ) = ((PowerSeries.derivative^[m]) f).evalAt := by
  induction m with
  | zero =>
    intro f _
    ext t
    rw [iteratedDeriv_zero, Function.iterate_zero_apply]
  | succ m ih =>
    intro f hf
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (f.evalAt : ℝ → ℝ) = (d⁄dX f).evalAt := by
      ext t
      exact ((hf.onOpenDisc (|t| + 1)).hasDerivAt_evalAt (lt_add_one |t|)).deriv
    rw [hderiv]
    exact ih hf.derivative

/-- **Real-analytic repaired Theorem **: for all `1 ≤ s` and `x u : ℝ`,
`iteratedDeriv s (flattenedDiffAnalyticEgf s x) u =
  (x * (Real.exp u - 1)) ^ (s - 1) * (x * Real.exp (x * (Real.exp u - 1) + u * (1 - x)))`. -/
theorem iteratedDeriv_flattenedDiffAnalyticEgf {s : ℕ} (hs : 1 ≤ s) (x u : ℝ) :
    iteratedDeriv s (flattenedDiffAnalyticEgf s x) u =
      (x * (Real.exp u - 1)) ^ (s - 1) *
        (x * Real.exp (x * (Real.exp u - 1) + u * (1 - x))) := by
  have heq : flattenedDiffAnalyticEgf s x =
      (PowerSeries.evalY x (flattenedDiffEgf ℝ s)).evalAt := by
    ext t; exact flattenedDiffAnalyticEgf_eq_evalAt s x t
  rw [heq, iteratedDeriv_evalAt_of_isEntire s (isEntire_evalY_flattenedDiffEgf s x),
    evalY_iterate_derivative_flattenedDiffEgf x hs]
  have hfac_ent : (PowerSeries.C x * (PowerSeries.exp ℝ - 1)).IsEntire :=
    (PowerSeries.isEntire_C x).mul (PowerSeries.isEntire_exp_real.sub PowerSeries.isEntire_one)
  have hpow_ent : ((PowerSeries.C x * (PowerSeries.exp ℝ - 1)) ^ (s - 1)).IsEntire :=
    hfac_ent.pow (s - 1)
  have hderiv_ent : (PowerSeries.evalY x (d⁄dX (flattenedEgf ℝ))).IsEntire := by
    rw [PowerSeries.evalY_derivative]
    exact (isEntire_evalY_flattenedEgf x).derivative
  rw [hpow_ent.evalAt_mul hderiv_ent u, hfac_ent.evalAt_pow (s - 1) u,
    (PowerSeries.isEntire_C x).evalAt_mul
      (PowerSeries.isEntire_exp_real.sub PowerSeries.isEntire_one) u,
    PowerSeries.IsEntire.evalAt_sub PowerSeries.isEntire_exp_real PowerSeries.isEntire_one u,
    PowerSeries.evalAt_C, PowerSeries.evalAt_exp_real, PowerSeries.evalAt_one,
    Algebra.algebraMap_self, RingHom.id_apply, evalAt_evalY_derivative_flattenedEgf x u]

@[simp, grind =]
theorem iteratedDeriv_flattenedDiffAnalyticEgf_zero {s : ℕ} (hs : 1 ≤ s) (x : ℝ) :
    iteratedDeriv s (flattenedDiffAnalyticEgf s x) 0 = if s = 1 then x else 0 := by
  rw [iteratedDeriv_flattenedDiffAnalyticEgf hs x 0]
  split_ifs with h1
  · subst h1; simp
  · have hpos : s - 1 ≠ 0 := by omega
    simp [hpos]

end AnalyticDdw

/-! ### 4. Counterexamples to source Equation `\eqref{ddw}` -/

section SourceDdwErrata

private lemma coeff_zero_mul_of_constantCoeff_zero {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) : PowerSeries.coeff 0 (f * g) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hg, mul_zero]

private lemma coeff_one_mul_of_constantCoeff_zero {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 1 (f * g) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hf, hg, zero_mul, mul_zero,
    add_zero]

/-- **Erratum counterexample (`s = 1`, literal shifted `main.tex:375`)** to `\eqref{ddw}`:
`∂ F_{src}^{[1]} / ∂u ≠ x (e^u - 1) F` over `ℚ[x]⟦u⟧` (comparing `coeff 0`). -/
theorem source_ddw_shifted_false_s1 :
    (PowerSeries.derivative^[1]) (flattenedDiffShiftedEgf ℚ 1) ≠
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 1 *
        flattenedEgf ℚ := by
  intro heq
  have hc := congrArg (fun F : (Polynomial ℚ)⟦X⟧ ↦ (PowerSeries.coeff 0 F).coeff 1) heq
  have hl : (PowerSeries.coeff 0 ((PowerSeries.derivative^[1]) (flattenedDiffShiftedEgf ℚ 1))).coeff
      1 = 1 := by
    rw [flattenedDiffShiftedEgf_def, iterate_derivative_egf, PowerSeries.coeff_egf]
    simp only [zero_add, one_ne_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one,
      map_one, one_mul, coeff_flattenedDiffRunPoly]
    have h21 : flattenedDiffCount 1 2 1 = 1 := by
      rw [flattenedDiffCount_one_left (by omega), flattenedCount_one_right (by omega)]
    rw [h21, Nat.cast_one]
  have hr : (PowerSeries.coeff 0 ((PowerSeries.C Polynomial.X *
      (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 1 * flattenedEgf ℚ)).coeff 1 = 0 := by
    rw [coeff_zero_mul_of_constantCoeff_zero (constantCoeff_flattenedEgf ℚ), Polynomial.coeff_zero]
  rw [hl, hr] at hc
  norm_num at hc

/-- **Erratum counterexample (`s = 2`, literal shifted `main.tex:375`)** to `\eqref{ddw}`:
`∂² F_{src}^{[2]} / ∂u² ≠ (x (e^u - 1))² F` over `ℚ[x]⟦u⟧` (comparing `coeff 0`). -/
theorem source_ddw_shifted_false_s2 :
    (PowerSeries.derivative^[2]) (flattenedDiffShiftedEgf ℚ 2) ≠
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 2 *
        flattenedEgf ℚ := by
  intro heq
  have hc := congrArg (fun F : (Polynomial ℚ)⟦X⟧ ↦ (PowerSeries.coeff 0 F).coeff 2) heq
  have hl : (PowerSeries.coeff 0 ((PowerSeries.derivative^[2]) (flattenedDiffShiftedEgf ℚ 2))).coeff
      2 = 3 := by
    rw [flattenedDiffShiftedEgf_def, iterate_derivative_egf, PowerSeries.coeff_egf]
    simp only [zero_add, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
      div_one, map_one, one_mul, coeff_flattenedDiffRunPoly]
    have h42 : flattenedDiffCount 2 4 2 = 3 := table2_vals.2.2.2.1
    rw [h42]
    norm_num
  have hr : (PowerSeries.coeff 0 ((PowerSeries.C Polynomial.X *
      (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 2 * flattenedEgf ℚ)).coeff 2 = 0 := by
    rw [coeff_zero_mul_of_constantCoeff_zero (constantCoeff_flattenedEgf ℚ), Polynomial.coeff_zero]
  rw [hl, hr] at hc
  norm_num at hc

/-- **Erratum counterexample (`s = 1`, unshifted `F^{[1]}`)** to `\eqref{ddw}`:
`∂ F^{[1]} / ∂u ≠ x (e^u - 1) F` over `ℚ[x]⟦u⟧` (comparing `coeff 0`). -/
theorem source_ddw_false_s1 :
    (PowerSeries.derivative^[1]) (flattenedDiffEgf ℚ 1) ≠
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 1 *
        flattenedEgf ℚ := by
  intro heq
  have hc := congrArg (fun F : (Polynomial ℚ)⟦X⟧ ↦ (PowerSeries.coeff 0 F).coeff 1) heq
  have hl : (PowerSeries.coeff 0 ((PowerSeries.derivative^[1]) (flattenedDiffEgf ℚ 1))).coeff 1 =
      1 := by
    rw [flattenedDiffEgf_one_eq, Function.iterate_one, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_derivative_flattenedEgf, Polynomial.coeff_X_one]
  have hr : (PowerSeries.coeff 0 ((PowerSeries.C Polynomial.X *
      (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 1 * flattenedEgf ℚ)).coeff 1 = 0 := by
    rw [coeff_zero_mul_of_constantCoeff_zero (constantCoeff_flattenedEgf ℚ), Polynomial.coeff_zero]
  rw [hl, hr] at hc
  norm_num at hc

/-- **Erratum counterexample (`s = 2`, unshifted `F^{[2]}`)** to `\eqref{ddw}`:
`∂² F^{[2]} / ∂u² ≠ (x (e^u - 1))² F` over `ℚ[x]⟦u⟧` (comparing `coeff 1`). -/
theorem source_ddw_false_s2 :
    (PowerSeries.derivative^[2]) (flattenedDiffEgf ℚ 2) ≠
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 2 *
        flattenedEgf ℚ := by
  intro heq
  have hc := congrArg (fun F : (Polynomial ℚ)⟦X⟧ ↦ (PowerSeries.coeff 1 F).coeff 2) heq
  have hl : (PowerSeries.coeff 1 ((PowerSeries.derivative^[2]) (flattenedDiffEgf ℚ 2))).coeff 2 =
      1 := by
    rw [flattenedDiffEgf_def, iterate_derivative_egf, PowerSeries.coeff_egf]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, map_one, one_mul,
      coeff_flattenedDiffRunPoly]
    have h32 : flattenedDiffCount 2 3 2 = 1 := table2_vals.2.1
    rw [h32, Nat.cast_one]
  have hU0 : PowerSeries.constantCoeff
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) = 0 := by
    simp
  have hV0 : PowerSeries.constantCoeff
      ((PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) *
        flattenedEgf ℚ) = 0 := by
    rw [map_mul, constantCoeff_flattenedEgf, mul_zero]
  have hr : (PowerSeries.coeff 1 ((PowerSeries.C Polynomial.X *
      (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 2 * flattenedEgf ℚ)).coeff 2 = 0 := by
    rw [pow_two, mul_assoc, coeff_one_mul_of_constantCoeff_zero hU0 hV0, Polynomial.coeff_zero]
  rw [hl, hr] at hc
  norm_num at hc

private lemma coeff_zero_mul_left_of_constantCoeff_zero {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) : PowerSeries.coeff 0 (f * g) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hf, zero_mul]

/-- **Erratum counterexample (`s = 1`, `n ≥ 0` convention for `F`)** to `\eqref{ddw}`:
`∂ F^{[1]} / ∂u ≠ x (e^u - 1) * egf(flattenedRunPoly)` over `ℚ[x]⟦u⟧` (comparing `coeff 0`). -/
theorem source_ddw_n0_false_s1 :
    (PowerSeries.derivative^[1]) (flattenedDiffEgf ℚ 1) ≠
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 1 *
        PowerSeries.egf (flattenedRunPoly ℚ) := by
  intro heq
  have hc := congrArg (fun F : (Polynomial ℚ)⟦X⟧ ↦ (PowerSeries.coeff 0 F).coeff 1) heq
  have hl : (PowerSeries.coeff 0 ((PowerSeries.derivative^[1]) (flattenedDiffEgf ℚ 1))).coeff 1 =
      1 := by
    rw [flattenedDiffEgf_one_eq, Function.iterate_one, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_derivative_flattenedEgf, Polynomial.coeff_X_one]
  have hU0 : PowerSeries.constantCoeff
      ((PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 1) = 0 := by
    simp
  have hr : (PowerSeries.coeff 0 ((PowerSeries.C Polynomial.X *
      (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 1 *
        PowerSeries.egf (flattenedRunPoly ℚ))).coeff 1 = 0 := by
    rw [coeff_zero_mul_left_of_constantCoeff_zero hU0, Polynomial.coeff_zero]
  rw [hl, hr] at hc
  norm_num at hc

/-- **Erratum counterexample (`s = 2`, `n ≥ 0` convention for `F`)** to `\eqref{ddw}`:
`∂² F^{[2]} / ∂u² ≠ (x (e^u - 1))² * egf(flattenedRunPoly)` over `ℚ[x]⟦u⟧`
(comparing `coeff 1`). -/
theorem source_ddw_n0_false_s2 :
    (PowerSeries.derivative^[2]) (flattenedDiffEgf ℚ 2) ≠
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 2 *
        PowerSeries.egf (flattenedRunPoly ℚ) := by
  intro heq
  have hc := congrArg (fun F : (Polynomial ℚ)⟦X⟧ ↦ (PowerSeries.coeff 1 F).coeff 2) heq
  have hl : (PowerSeries.coeff 1 ((PowerSeries.derivative^[2]) (flattenedDiffEgf ℚ 2))).coeff 2 =
      1 := by
    rw [flattenedDiffEgf_def, iterate_derivative_egf, PowerSeries.coeff_egf]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, map_one, one_mul,
      coeff_flattenedDiffRunPoly]
    have h32 : flattenedDiffCount 2 3 2 = 1 := table2_vals.2.1
    rw [h32, Nat.cast_one]
  have hU0 : PowerSeries.constantCoeff
      (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) = 0 := by
    simp
  have hV0 : PowerSeries.constantCoeff
      ((PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial ℚ) - 1)) *
        PowerSeries.egf (flattenedRunPoly ℚ)) = 0 := by
    rw [map_mul, hU0, zero_mul]
  have hr : (PowerSeries.coeff 1 ((PowerSeries.C Polynomial.X *
      (PowerSeries.exp (Polynomial ℚ) - 1)) ^ 2 *
        PowerSeries.egf (flattenedRunPoly ℚ))).coeff 2 = 0 := by
    rw [pow_two, mul_assoc, coeff_one_mul_of_constantCoeff_zero hU0 hV0, Polynomial.coeff_zero]
  rw [hl, hr] at hc
  norm_num at hc

end SourceDdwErrata

end Papers.arxiv_2007_03821
