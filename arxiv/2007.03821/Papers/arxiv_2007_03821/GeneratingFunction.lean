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

public import Papers.arxiv_2007_03821.TwoRunsRecurrence
public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Analytic.SaddlePoint
public import TauCeti.RingTheory.PowerSeries.Entire.Eval

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import TauCeti.RingTheory.PowerSeries.Radius
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Generating Function of the Run Distribution Over Flattened Partitions

Formalizes the bivariate exponential generating function $F(x, u)$ of the run distribution over
flattened partitions and its closed differential form (`arXiv:2007.03821v1`, Section 2.2):

- Run-enumerator polynomials `flattenedRunPoly` ($f_n(x) = \sum_{\sigma \in \mathcal{F}_n}
  x^{\mathrm{run}(\sigma)}$) and the formal bivariate exponential generating series
  `flattenedEgf` ($F(x, u) = \sum_{n \ge 1} f_n(x) \frac{u^n}{n!} \in A[x]\llbracket u \rrbracket$),
  linked to the $n \ge 0$ series via `egf_flattenedRunPoly_eq`.
- Second-order partial differential equation
  $\frac{\partial^2 F}{\partial u^2} = (1 + x(e^u - 1)) \frac{\partial F}{\partial u}$, initial
  condition $\frac{\partial F}{\partial u}(x, 0) = x$, and closed differential form
  $\frac{\partial F}{\partial u} = x \exp(x(e^u - 1) + u(1 - x))$ over any commutative
  $\mathbb{Q}$-algebra $A$, together with specialization at $x \in A$ via `PowerSeries.evalY`.
- Analytic bivariate generating function `flattenedAnalyticEgf` over $\mathbb{R}$, global
  summability for all $(x, u) \in \mathbb{R}^2$, and analytic derivative evaluation
  `HasDerivAt (flattenedAnalyticEgf x) (x * Real.exp (x * (Real.exp u - 1) + u * (1 - x))) u`.

## Main declarations

- `Papers.arxiv_2007_03821.flattenedRunPoly`: run-distribution polynomial $f_n(x)$.
- `Papers.arxiv_2007_03821.flattenedEgf`: bivariate EGF $F(x, u)$ in `(Polynomial A)⟦X⟧`.
- `Papers.arxiv_2007_03821.egf_flattenedRunPoly_eq`: relates $n \ge 0$ and $n \ge 1$ series.
- `Papers.arxiv_2007_03821.derivative_derivative_flattenedEgf`: second-order PDE in $u$.
- `Papers.arxiv_2007_03821.constantCoeff_derivative_flattenedEgf`: initial value at $u = 0$.
- `Papers.arxiv_2007_03821.derivative_flattenedEgf`: closed differential form of $F(x, u)$.
- `Papers.arxiv_2007_03821.evalY_derivative_flattenedEgf`: specialized form at $x \in A$.
- `Papers.arxiv_2007_03821.flattenedAnalyticEgf`: real-analytic two-variable EGF.
- `Papers.arxiv_2007_03821.summable_flattenedAnalyticEgf_term`: global summability on
  $\mathbb{R}$.
- `Papers.arxiv_2007_03821.hasDerivAt_flattenedAnalyticEgf`: real-analytic partial derivative.
- `Papers.arxiv_2007_03821.deriv_flattenedAnalyticEgf_zero`: initial derivative at $u = 0$.

## Source correspondence

- `main.tex` (v1):
  - Section 1 (`main.tex:150-152`): bivariate EGF definition ($n \ge 0$ convention).
  - Section 2.2 (`main.tex:300-356`, Theorem , Equations `\eqref{gg}`, `\eqref{ooo}`,
    `\eqref{op}`, `\eqref{no7}`, `\eqref{no8}`, `\eqref{o}`, `\eqref{no11}`): bivariate EGF
    ($n \ge 1$ convention), second-order differential equation, and closed differential form.

## Formalization Notes

None in Section 2.2 (note that including or omitting the $n = 0$ constant term $1$ in $F(x, u)$
leaves $\frac{\partial F}{\partial u}$ unchanged; both conventions are linked by
`egf_flattenedRunPoly_eq`).
-/

public section

namespace Papers.arxiv_2007_03821

open Equiv (Perm)
open Finset
open scoped NNReal ENNReal Polynomial PowerSeries

/-! ### 1. Run-distribution polynomials and bivariate exponential generating series -/

section PolynomialAndEgf

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R m) f s

/-- Run-distribution polynomial `f_n(X) = ∑_{σ ∈ flattenedPerms n} X^{runCount σ}` over a
semiring `R`. -/
noncomputable def flattenedRunPoly (R : Type*) [Semiring R] (n : ℕ) : Polynomial R :=
  ∑ σ ∈ flattenedPerms n, Polynomial.X ^ runCount σ

theorem flattenedRunPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    flattenedRunPoly R n = ∑ σ ∈ flattenedPerms n, Polynomial.X ^ runCount σ := by rfl

@[simp, grind =]
theorem flattenedRunPoly_zero (R : Type*) [Semiring R] : flattenedRunPoly R 0 = 1 := by
  have hs : flattenedPerms 0 = {1} := by ext σ; rw [Subsingleton.elim σ 1]; simp
  rw [flattenedRunPoly_def, hs, Finset.sum_singleton, runCount_zero, pow_zero]

@[simp, grind =]
theorem flattenedRunPoly_one (R : Type*) [Semiring R] : flattenedRunPoly R 1 = Polynomial.X := by
  have hs : flattenedPerms 1 = {1} := by ext σ; rw [Subsingleton.elim σ 1]; simp
  rw [flattenedRunPoly_def, hs, Finset.sum_singleton, runCount_one, pow_one]

/-- The `k`-th coefficient of `flattenedRunPoly R n` is `(flattenedCount n k : R)`. -/
@[simp, grind =]
theorem coeff_flattenedRunPoly (R : Type*) [Semiring R] (n k : ℕ) :
    (flattenedRunPoly R n).coeff k = (flattenedCount n k : R) := by
  rw [flattenedRunPoly_def, poly_coeff_sum]
  simp_rw [Polynomial.coeff_X_pow]
  have hcongr : (∑ x ∈ flattenedPerms n, (if k = runCount x then (1 : R) else 0)) =
      ∑ x ∈ flattenedPerms n, (if runCount x = k then (1 : R) else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  rw [hcongr, Finset.sum_boole, flattenedCount_def, flattenedPermsRuns_def]

/-- Expansion of `flattenedRunPoly R n` over `1 ≤ k ≤ n` for `1 ≤ n`. -/
theorem flattenedRunPoly_eq_sum_Icc (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    flattenedRunPoly R n =
      ∑ k ∈ Finset.Icc 1 n, Polynomial.C (flattenedCount n k : R) * Polynomial.X ^ k := by
  ext m
  rw [coeff_flattenedRunPoly, poly_coeff_sum]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m ∈ Finset.Icc 1 n
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; exact ite_eq_right_iff.mpr fun h ↦ absurd h hkm.symm
    · intro hnot; exact absurd hm hnot
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      rcases hm with hm0 | hmn
      · have hm_z : m = 0 := by omega
        rw [hm_z, flattenedCount_zero_right hn, Nat.cast_zero]
      · have h2 : 2 ≤ n ∨ n = 1 := by omega
        rcases h2 with h2n | rfl
        · rw [flattenedCount_eq_zero_of_le h2n hmn.le, Nat.cast_zero]
        · rw [flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega), Nat.cast_zero]
    · intro k hk
      have hne : m ≠ k := fun h ↦ hm (h ▸ hk)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Polynomial recurrence corresponding to splitting whether `1` and `2` lie in the same run. -/
theorem flattenedRunPoly_succ_succ (R : Type*) [Semiring R] (n : ℕ) :
    flattenedRunPoly R (n + 2) =
      flattenedRunPoly R (n + 1) +
        Polynomial.X *
          ∑ i ∈ Finset.Icc 1 n,
            Polynomial.C (n.choose i : R) * flattenedRunPoly R (n + 1 - i) := by
  ext k
  cases k with
  | zero =>
    rw [coeff_flattenedRunPoly, flattenedCount_zero_right (by omega), Nat.cast_zero,
      Polynomial.coeff_add, coeff_flattenedRunPoly, flattenedCount_zero_right (by omega),
      Nat.cast_zero, Polynomial.coeff_X_mul_zero, add_zero]
  | succ m =>
    rw [coeff_flattenedRunPoly, flattenedCount_succ_succ n (Nat.succ_pos m), Nat.cast_add,
      Nat.cast_sum, Polynomial.coeff_add, coeff_flattenedRunPoly, Polynomial.coeff_X_mul,
      poly_coeff_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_mul, Polynomial.coeff_C_mul, coeff_flattenedRunPoly]
    rfl

/-- Bivariate exponential generating series
`F(x, u) = ∑_{n ≥ 1} flattenedRunPoly A n * u^n / n!` in `(Polynomial A)⟦X⟧`. -/
noncomputable def flattenedEgf (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries (Polynomial A) :=
  PowerSeries.egf (fun n ↦ if n = 0 then 0 else flattenedRunPoly A n)

theorem flattenedEgf_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    flattenedEgf A = PowerSeries.egf (fun n ↦ if n = 0 then 0 else flattenedRunPoly A n) := by rfl

@[simp, grind =]
theorem constantCoeff_flattenedEgf (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.constantCoeff (flattenedEgf A) = 0 := by
  rw [flattenedEgf_def, PowerSeries.constantCoeff_egf]
  rfl

/-- Relation between the `n ≥ 0` exponential generating series of `flattenedRunPoly A` and
`flattenedEgf A` (`n ≥ 1`). -/
theorem egf_flattenedRunPoly_eq (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.egf (flattenedRunPoly A) = 1 + flattenedEgf A := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [PowerSeries.coeff_egf, map_add, PowerSeries.coeff_one, flattenedEgf_def,
      PowerSeries.coeff_egf]
    simp
  | succ m =>
    rw [PowerSeries.coeff_egf, map_add, PowerSeries.coeff_one, flattenedEgf_def,
      PowerSeries.coeff_egf, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add]

/-- Formal derivative of `flattenedEgf A` with respect to `u` (`PowerSeries.X`) shifts
`flattenedRunPoly A` by `1`. -/
theorem derivative_flattenedEgf_eq_egf (A : Type*) [CommRing A] [Algebra ℚ A] :
    d⁄dX (flattenedEgf A) = PowerSeries.egf (fun n ↦ flattenedRunPoly A (n + 1)) := by
  rw [flattenedEgf_def, PowerSeries.derivative_egf]
  congr 1

/-- Initial condition `(∂F/∂u)(x, 0) = x` (`PowerSeries.constantCoeff`). -/
@[simp, grind =]
theorem constantCoeff_derivative_flattenedEgf (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.constantCoeff (d⁄dX (flattenedEgf A)) = Polynomial.X := by
  rw [derivative_flattenedEgf_eq_egf, PowerSeries.constantCoeff_egf, flattenedRunPoly_one]

end PolynomialAndEgf

/-! ### 2. Second-order differential equation and closed differential form -/

section ClosedDifferentialForm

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

private lemma derivative_C_mul_eq {R : Type*} [CommSemiring R] (c : R) (g : R⟦X⟧) :
    d⁄dX (PowerSeries.C c * g) = PowerSeries.C c * d⁄dX g :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_derivative, mul_assoc]

/-- Second-order linear differential equation in `u`:
`∂²F/∂u² = (1 + x (exp(u) - 1)) * ∂F/∂u` in `(Polynomial A)⟦X⟧`. -/
theorem derivative_derivative_flattenedEgf (A : Type*) [CommRing A] [Algebra ℚ A] :
    d⁄dX (d⁄dX (flattenedEgf A)) =
      (1 + PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial A) - 1)) *
        d⁄dX (flattenedEgf A) := by
  rw [derivative_flattenedEgf_eq_egf, PowerSeries.derivative_egf, add_mul, one_mul,
    exp_sub_one_eq_egf, PowerSeries.C_mul_egf, PowerSeries.egf_mul, ← PowerSeries.egf_add]
  congr 1
  funext n
  simp only [Pi.add_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [flattenedRunPoly_succ_succ, Finset.mul_sum]
  congr 1
  symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ if i = 0 then (0 : Polynomial A) else
      (n.choose i : Polynomial A) * Polynomial.X * flattenedRunPoly A (j + 1))]
  rcases n with _ | m
  · simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte]
    have hempty : Finset.Icc 1 0 = ∅ := by simp
    rw [hempty, Finset.sum_empty]
  · rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
    have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦
        ⟨by omega, by omega⟩⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcast : (((m + 1).choose (j + 1) : ℕ) : Polynomial A) =
        Polynomial.C (((m + 1).choose (j + 1) : ℕ) : A) := by
      simp only [Polynomial.C_eq_natCast]
    have hsub : m + 1 - (j + 1) + 1 = m + 1 + 1 - (j + 1) := by
      have := Finset.mem_range.mp hj; omega
    rw [hcast, hsub]
    ring

/-- Closed differential form of `flattenedEgf A`:
`∂F/∂u = x * exp(x * (exp(u) - 1) + u * (1 - x))` in `(Polynomial A)⟦X⟧`. -/
theorem derivative_flattenedEgf (A : Type*) [CommRing A] [Algebra ℚ A] :
    d⁄dX (flattenedEgf A) =
      PowerSeries.C Polynomial.X *
        (PowerSeries.exp (Polynomial A)).subst
          (PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial A) - 1) +
            PowerSeries.X * PowerSeries.C (1 - Polynomial.X)) := by
  set W : PowerSeries (Polynomial A) :=
    PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial A) - 1) +
      PowerSeries.X * PowerSeries.C (1 - Polynomial.X)
  set P : PowerSeries (Polynomial A) :=
    1 + PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial A) - 1)
  have hW0 : PowerSeries.constantCoeff W = 0 := by
    dsimp only [W]
    rw [map_add, map_mul, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]
    ring
  have hWs : PowerSeries.HasSubst W := .of_constantCoeff_zero' hW0
  have hdW : d⁄dX W = P := by
    dsimp only [W, P]
    rw [mul_comm PowerSeries.X (PowerSeries.C (1 - Polynomial.X)), map_add, derivative_C_mul_eq,
      derivative_C_mul_eq, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one,
      sub_zero, PowerSeries.derivative_X, mul_one, map_sub, map_one]
    ring
  refine PowerSeries.eq_of_mul_derivative_eq_linear (U := 1) (P := P) (R := 0)
    (by rw [map_one]; exact isUnit_one) ?_ ?_ ?_
  · rw [constantCoeff_derivative_flattenedEgf, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by simpa only [PowerSeries.constantCoeff_eq] using hW0),
      Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.constantCoeff_exp, mul_one]
  · rw [one_mul, add_zero]
    exact derivative_derivative_flattenedEgf A
  · rw [one_mul, add_zero, derivative_C_mul_eq, PowerSeries.derivative_subst hWs,
      PowerSeries.derivative_exp, hdW]
    ring

/-- Specialization of `derivative_flattenedEgf` at any parameter `x : A` via `PowerSeries.evalY`. -/
theorem evalY_derivative_flattenedEgf {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    PowerSeries.evalY x (d⁄dX (flattenedEgf A)) =
      PowerSeries.C x *
        (PowerSeries.exp A).subst
          (PowerSeries.C x * (PowerSeries.exp A - 1) + PowerSeries.X * PowerSeries.C (1 - x)) := by
  set W : PowerSeries (Polynomial A) :=
    PowerSeries.C Polynomial.X * (PowerSeries.exp (Polynomial A) - 1) +
      PowerSeries.X * PowerSeries.C (1 - Polynomial.X)
  have hW0 : PowerSeries.constantCoeff W = 0 := by
    dsimp only [W]
    rw [map_add, map_mul, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]
    ring
  have hWs : PowerSeries.HasSubst W := .of_constantCoeff_zero' hW0
  rw [derivative_flattenedEgf, map_mul, PowerSeries.evalY_C_X, PowerSeries.evalY_subst x _ hWs]
  have hexp : PowerSeries.evalY x (PowerSeries.exp (Polynomial A)) = PowerSeries.exp A := by
    rw [PowerSeries.evalY_def, PowerSeries.map_exp]
  have hW : PowerSeries.evalY x W =
      PowerSeries.C x * (PowerSeries.exp A - 1) + PowerSeries.X * PowerSeries.C (1 - x) := by
    dsimp only [W]
    rw [map_add, map_mul, map_sub, map_one, map_mul, PowerSeries.evalY_C_X, hexp,
      PowerSeries.evalY_X, PowerSeries.evalY_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X]
  rw [hexp, hW]

end ClosedDifferentialForm

/-! ### 3. Real-analytic two-variable generating function -/

section AnalyticEgf

private lemma isEntire_of_norm_coeff_le {f g : ℝ⟦X⟧} (hf : f.IsEntire)
    (hle : ∀ n, ‖PowerSeries.coeff n g‖ ≤ ‖PowerSeries.coeff n f‖) : g.IsEntire := by
  rw [← PowerSeries.radius_eq_top_iff] at hf ⊢
  exact top_unique (hf ▸ PowerSeries.radius_le_radius_of_norm_coeff_le hle)

private lemma norm_coeff_pow_le_coeff_abs_pow (W : ℝ⟦X⟧) :
    ∀ k n : ℕ,
      ‖PowerSeries.coeff n (W ^ k)‖ ≤
        PowerSeries.coeff n ((PowerSeries.mk fun m ↦ ‖PowerSeries.coeff m W‖ : ℝ⟦X⟧) ^ k) := by
  set Wabs : ℝ⟦X⟧ := PowerSeries.mk fun m ↦ ‖PowerSeries.coeff m W‖
  intro k
  induction k with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro n
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
    rw [norm_mul, PowerSeries.coeff_mk]
    exact mul_le_mul_of_nonneg_right (ih ij.1) (norm_nonneg _)

private lemma isEntire_exp_subst_of_isEntire {W : ℝ⟦X⟧} (hW0 : PowerSeries.constantCoeff W = 0)
    (hW : W.IsEntire) : PowerSeries.IsEntire ((PowerSeries.exp ℝ).subst W) := by
  set E : ℝ⟦X⟧ := (PowerSeries.exp ℝ).subst W
  set Wabs : ℝ⟦X⟧ := PowerSeries.mk fun m ↦ ‖PowerSeries.coeff m W‖
  have hWabs : Wabs.IsEntire :=
    isEntire_of_norm_coeff_le hW fun n ↦ by simp [Wabs]
  have hWabs_nn : PowerSeries.HasNonnegCoeffs Wabs :=
    PowerSeries.hasNonnegCoeffs_mk_iff.mpr fun _ ↦ norm_nonneg _
  rw [← PowerSeries.radius_eq_top_iff]
  have hbound : ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤ E.radius := fun r ↦ by
    refine PowerSeries.le_radius_of_bound (Real.exp (Wabs.evalAt (r : ℝ))) fun n ↦ ?_
    dsimp only [E]
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ) hW0 n]
    have hnorm :
        ‖∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (PowerSeries.exp ℝ) • PowerSeries.coeff n (W ^ k)‖ * (r : ℝ) ^ n ≤
        ∑ k ∈ Finset.range (n + 1),
          (1 / (k.factorial : ℝ)) * (PowerSeries.coeff n (Wabs ^ k) * (r : ℝ) ^ n) := by
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [PowerSeries.coeff_exp, smul_eq_mul, norm_mul]
      have hfac_eq : ‖algebraMap ℚ ℝ (1 / (k.factorial : ℚ))‖ = 1 / (k.factorial : ℝ) := by
        rw [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
          Real.norm_of_nonneg (by positivity)]
      rw [hfac_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_coeff_pow_le_coeff_abs_pow W k n) (by positivity))
        (by positivity)
    refine hnorm.trans ?_
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (1 / (k.factorial : ℝ)) * (PowerSeries.coeff n (Wabs ^ k) * (r : ℝ) ^ n) ≤
          (Wabs.evalAt (r : ℝ)) ^ k / (k.factorial : ℝ) := fun k _ ↦ by
      have hwk_disc : (Wabs ^ k).OnOpenDisc ((r : ℝ) + 1) := (hWabs.pow k).onOpenDisc _
      have hle := PowerSeries.coeff_mul_pow_le_evalAt hwk_disc (NNReal.coe_nonneg r)
        (lt_add_one (r : ℝ)) n
      rw [hWabs.evalAt_pow k (r : ℝ)] at hle
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    have hWabs_r_nn : 0 ≤ Wabs.evalAt (r : ℝ) := by
      rw [PowerSeries.evalAt_def]
      exact tsum_nonneg fun m ↦ mul_nonneg (hWabs_nn.coeff_nonneg m) (by positivity)
    exact Real.sum_le_exp_of_nonneg hWabs_r_nn (n + 1)
  cases hrad : E.radius with
  | top => rfl
  | coe a =>
    have ha := hbound (a + 1)
    rw [hrad] at ha
    exact absurd (ENNReal.coe_le_coe.mp ha) (not_le_of_gt (lt_add_one a))

/-- Any formal power series over `ℝ` whose formal derivative is entire is itself entire. -/
theorem isEntire_of_derivative_isEntire {f : ℝ⟦X⟧} (hf : (d⁄dX f).IsEntire) :
    f.IsEntire := by
  have hsub : (f - PowerSeries.C (PowerSeries.constantCoeff f)).IsEntire := by
    refine isEntire_of_norm_coeff_le (PowerSeries.isEntire_X.mul hf) fun n ↦ ?_
    cases n with
    | zero => simp
    | succ m =>
      rw [map_sub, PowerSeries.coeff_succ_C, sub_zero, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, norm_mul]
      have h1 : (1 : ℝ) ≤ ‖(m : ℝ) + 1‖ := by
        rw [Real.norm_of_nonneg (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact le_mul_of_one_le_right (norm_nonneg _) h1
  have heq : f = (f - PowerSeries.C (PowerSeries.constantCoeff f)) +
      PowerSeries.C (PowerSeries.constantCoeff f) := by ring
  rw [heq]
  exact hsub.add (PowerSeries.isEntire_C _)

/-- For every `x : ℝ`, the specialized formal series `evalY x (flattenedEgf ℝ)` is entire. -/
theorem isEntire_evalY_flattenedEgf (x : ℝ) :
    (PowerSeries.evalY x (flattenedEgf ℝ)).IsEntire := by
  refine isEntire_of_derivative_isEntire ?_
  rw [← PowerSeries.evalY_derivative, evalY_derivative_flattenedEgf]
  set Wx : ℝ⟦X⟧ :=
    PowerSeries.C x * (PowerSeries.exp ℝ - 1) + PowerSeries.X * PowerSeries.C (1 - x)
  have hWx0 : PowerSeries.constantCoeff Wx = 0 := by simp [Wx]
  have hWx : Wx.IsEntire :=
    ((PowerSeries.isEntire_C x).mul
      (PowerSeries.isEntire_exp_real.sub PowerSeries.isEntire_one)).add
      (PowerSeries.isEntire_X.mul (PowerSeries.isEntire_C (1 - x)))
  exact (PowerSeries.isEntire_C x).mul (isEntire_exp_subst_of_isEntire hWx0 hWx)

/-- Analytic two-variable exponential generating function
`F(x, u) = ∑_{n ≥ 1} f_n(x) u^n / n!` over `ℝ`. -/
noncomputable def flattenedAnalyticEgf (x u : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else (flattenedRunPoly ℝ n).eval x * u ^ n / (n.factorial : ℝ)

theorem flattenedAnalyticEgf_def (x u : ℝ) :
    flattenedAnalyticEgf x u =
      ∑' n : ℕ,
        if n = 0 then 0 else (flattenedRunPoly ℝ n).eval x * u ^ n / (n.factorial : ℝ) :=
  by rfl

private lemma evalY_flattenedEgf_coeff_mul_pow (x u : ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.evalY x (flattenedEgf ℝ)) * u ^ n =
      if n = 0 then 0 else (flattenedRunPoly ℝ n).eval x * u ^ n / (n.factorial : ℝ) := by
  rw [flattenedEgf_def, PowerSeries.evalY_egf, PowerSeries.coeff_egf]
  split_ifs with hn
  · simp [hn]
  · simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    ring

/-- Agreement between `flattenedAnalyticEgf x u` and `evalAt u` of `evalY x (flattenedEgf ℝ)`. -/
theorem flattenedAnalyticEgf_eq_evalAt (x u : ℝ) :
    flattenedAnalyticEgf x u = (PowerSeries.evalY x (flattenedEgf ℝ)).evalAt u := by
  rw [flattenedAnalyticEgf_def, PowerSeries.evalAt_def]
  exact tsum_congr fun n ↦ by
    rw [smul_eq_mul, evalY_flattenedEgf_coeff_mul_pow]

/-- Global summability of the defining series of `flattenedAnalyticEgf x u` for all `x u : ℝ`. -/
theorem summable_flattenedAnalyticEgf_term (x u : ℝ) :
    Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else (flattenedRunPoly ℝ n).eval x * u ^ n / (n.factorial : ℝ)) := by
  have hsum := ((isEntire_evalY_flattenedEgf x).hasSum_evalAt u).summable
  exact hsum.congr fun n ↦ by rw [smul_eq_mul, evalY_flattenedEgf_coeff_mul_pow]

/-- Global summability of the `n + 1`-indexed series for `flattenedAnalyticEgf x u`. -/
theorem summable_flattenedAnalyticEgf_succ (x u : ℝ) :
    Summable (fun n : ℕ ↦
      (flattenedRunPoly ℝ (n + 1)).eval x * u ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  simpa using (summable_nat_add_iff 1).mpr (summable_flattenedAnalyticEgf_term x u)

/-- Shifted-index series representation of `flattenedAnalyticEgf x u`. -/
theorem flattenedAnalyticEgf_eq_tsum_succ (x u : ℝ) :
    flattenedAnalyticEgf x u =
      ∑' n : ℕ, (flattenedRunPoly ℝ (n + 1)).eval x * u ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [flattenedAnalyticEgf_def, (summable_flattenedAnalyticEgf_term x u).tsum_eq_zero_add]
  simp

@[simp, grind =]
theorem flattenedAnalyticEgf_zero_right (x : ℝ) : flattenedAnalyticEgf x 0 = 0 := by
  rw [flattenedAnalyticEgf_eq_evalAt, PowerSeries.evalAt_at_zero, PowerSeries.constantCoeff_evalY,
    constantCoeff_flattenedEgf, Polynomial.eval_zero, Algebra.algebraMap_self, RingHom.id_apply]

/-- Evaluation of the formal derivative `evalY x (d⁄dX (flattenedEgf ℝ))` at any `u : ℝ` equals
`x * Real.exp (x * (Real.exp u - 1) + u * (1 - x))`. -/
theorem evalAt_evalY_derivative_flattenedEgf (x u : ℝ) :
    (PowerSeries.evalY x (d⁄dX (flattenedEgf ℝ))).evalAt u =
      x * Real.exp (x * (Real.exp u - 1) + u * (1 - x)) := by
  set V : ℝ⟦X⟧ := PowerSeries.evalY x (d⁄dX (flattenedEgf ℝ))
  have hV_eq : V = d⁄dX (PowerSeries.evalY x (flattenedEgf ℝ)) :=
    PowerSeries.evalY_derivative x (flattenedEgf ℝ)
  have hV_ent : V.IsEntire := hV_eq ▸ (isEntire_evalY_flattenedEgf x).derivative
  have hdV : d⁄dX V = (1 + PowerSeries.C x * (PowerSeries.exp ℝ - 1)) * V := by
    have h2 := congrArg (PowerSeries.evalY x) (derivative_derivative_flattenedEgf ℝ)
    rw [PowerSeries.evalY_derivative, map_mul, map_add, map_one, map_mul, PowerSeries.evalY_C_X,
      map_sub, map_one, show PowerSeries.evalY x (PowerSeries.exp (Polynomial ℝ)) =
        PowerSeries.exp ℝ by rw [PowerSeries.evalY_def, PowerSeries.map_exp]] at h2
    exact h2
  let φ : ℝ → ℝ := fun t ↦ x * (Real.exp t - 1) + t * (1 - x)
  let g : ℝ → ℝ := fun t ↦ V.evalAt t * Real.exp (-φ t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hdisc : V.OnOpenDisc (|t| + 1) := hV_ent.onOpenDisc _
    have hVd : HasDerivAt V.evalAt ((d⁄dX V).evalAt t) t :=
      hdisc.hasDerivAt_evalAt (lt_add_one |t|)
    have hCexp : (PowerSeries.C x * (PowerSeries.exp ℝ - 1)).IsEntire :=
      (PowerSeries.isEntire_C x).mul (PowerSeries.isEntire_exp_real.sub PowerSeries.isEntire_one)
    have hP_ent : (1 + PowerSeries.C x * (PowerSeries.exp ℝ - 1)).IsEntire :=
      PowerSeries.isEntire_one.add hCexp
    have hdV_eval : (d⁄dX V).evalAt t = (1 + x * (Real.exp t - 1)) * V.evalAt t := by
      rw [hdV, hP_ent.evalAt_mul hV_ent t,
        PowerSeries.IsEntire.evalAt_add PowerSeries.isEntire_one hCexp t,
        PowerSeries.IsEntire.evalAt_mul (PowerSeries.isEntire_C x)
          (PowerSeries.isEntire_exp_real.sub PowerSeries.isEntire_one) t,
        PowerSeries.IsEntire.evalAt_sub PowerSeries.isEntire_exp_real PowerSeries.isEntire_one t,
        PowerSeries.evalAt_one, PowerSeries.evalAt_C, PowerSeries.evalAt_exp_real,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [hdV_eval] at hVd
    have hφd : HasDerivAt φ (x * Real.exp t + 1 * (1 - x)) t :=
      (((Real.hasDerivAt_exp t).sub_const 1).const_mul x).add ((hasDerivAt_id t).mul_const (1 - x))
    have hexpd :
        HasDerivAt (fun s ↦ Real.exp (-φ s)) (Real.exp (-φ t) * -(x * Real.exp t + 1 * (1 - x)))
          t := (hφd.neg).exp
    have hprod := hVd.mul hexpd
    convert hprod using 1
    ring
  have hg_const : g u = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) u 0
  have hg0 : g 0 = x := by
    dsimp only [g, φ]
    rw [PowerSeries.evalAt_at_zero, Algebra.algebraMap_self, RingHom.id_apply,
      PowerSeries.constantCoeff_evalY, constantCoeff_derivative_flattenedEgf, Polynomial.eval_X,
      Real.exp_zero, sub_self, mul_zero, zero_mul, add_zero, neg_zero, Real.exp_zero, mul_one]
  have hgu : V.evalAt u * Real.exp (-φ u) = x := hg_const.trans hg0
  calc
    V.evalAt u = V.evalAt u * Real.exp (-φ u) * Real.exp (φ u) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = x * Real.exp (x * (Real.exp u - 1) + u * (1 - x)) := by rw [hgu]

/-- Real-analytic closed differential form: for every `x u : ℝ`, `flattenedAnalyticEgf x` is
differentiable at `u` with derivative `x * Real.exp (x * (Real.exp u - 1) + u * (1 - x))`. -/
theorem hasDerivAt_flattenedAnalyticEgf (x u : ℝ) :
    HasDerivAt (flattenedAnalyticEgf x)
      (x * Real.exp (x * (Real.exp u - 1) + u * (1 - x))) u := by
  have heq : flattenedAnalyticEgf x = (PowerSeries.evalY x (flattenedEgf ℝ)).evalAt := by
    ext t; exact flattenedAnalyticEgf_eq_evalAt x t
  rw [heq, ← evalAt_evalY_derivative_flattenedEgf x u, PowerSeries.evalY_derivative]
  exact ((isEntire_evalY_flattenedEgf x).onOpenDisc (|u| + 1)).hasDerivAt_evalAt (lt_add_one |u|)

/-- Real-analytic derivative formula for `flattenedAnalyticEgf x` at any `u : ℝ`. -/
theorem deriv_flattenedAnalyticEgf (x u : ℝ) :
    deriv (flattenedAnalyticEgf x) u = x * Real.exp (x * (Real.exp u - 1) + u * (1 - x)) :=
  (hasDerivAt_flattenedAnalyticEgf x u).deriv

/-- Factored exponential form `x * exp(-x) * exp(x * (exp(u) - u) + u)` of the partial derivative
of `flattenedAnalyticEgf x` at `u : ℝ`. -/
theorem deriv_flattenedAnalyticEgf_factored (x u : ℝ) :
    deriv (flattenedAnalyticEgf x) u =
      x * Real.exp (-x) * Real.exp (x * (Real.exp u - u) + u) := by
  rw [deriv_flattenedAnalyticEgf, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Initial condition `(∂F/∂u)(x, 0) = x` for the real-analytic generating function. -/
@[simp, grind =]
theorem deriv_flattenedAnalyticEgf_zero (x : ℝ) : deriv (flattenedAnalyticEgf x) 0 = x := by
  rw [deriv_flattenedAnalyticEgf]
  simp

end AnalyticEgf

end Papers.arxiv_2007_03821
