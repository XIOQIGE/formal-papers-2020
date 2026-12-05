module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George P. Yanev, "Exponential and
   Hypoexponential Distributions: Some Characterizations", arXiv:2012.08498 (v1),
   https://arxiv.org/abs/2012.08498, DOI: https://doi.org/10.3390/math8122207. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.IteratedDifferentiable
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2012_08498.LagrangeWeights

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multinomial Leibniz Rule and Analytic Coefficient Recursion

This module formalizes the multinomial Leibniz formula for products of scaled functions and the
Taylor-coefficient induction used to solve the two Lagrange-weighted functional equations for
Laplace transforms of nonnegative random variables (corresponding to Theorems 1 and 3).

## Main declarations

* `Papers.«arxiv-2012.08498».multinomial_leibniz_prod`: multinomial Leibniz rule for the `k`-th
  derivative of a finite product `∏ i, v i t`.
* `Papers.«arxiv-2012.08498».iteratedDeriv_prod_comp_const_mul_zero`: evaluation at `0` of the
  `k`-th derivative of `∏ i, v (μ i * t)` for a real analytic function `v` at `0`.
* `Papers.«arxiv-2012.08498».analytic_eq_one_add_mul_of_lagrange_prod_eq_one`: local uniqueness
  for the first Lagrange-weighted product functional equation
  `∑ j, ℓ_j ∏_{i ≠ j} ψ (μ_i t) = 1`.
* `Papers.«arxiv-2012.08498».analytic_eq_one_add_id_of_lagrange_prod_eq_neg_id`: local uniqueness
  for the second Lagrange-weighted product functional equation
  `∑ j, (ℓ_j / μ_j) ∏_{i ≠ j} ψ (μ_i t) = -t`.

## Source correspondence

* `main.tex` (`arXiv:2012.08498v1`):
  - Section 2, Eq. (8): `multinomial_leibniz_prod`.
  - Section 2, Lemma 1, Eq. (9): `iteratedDeriv_prod_comp_const_mul_zero`.
  - Section 3, proof of Theorem 1 (Eqs. (12)–(23)):
    `analytic_eq_one_add_mul_of_lagrange_prod_eq_one`.
  - Section 3, proof of Theorem 3 (Eqs. (24)–(28); referred to as Theorem 2 in the proof header):
    `analytic_eq_one_add_id_of_lagrange_prod_eq_neg_id`.
-/

public section

open Filter Finset Topology
open scoped Nat Polynomial

namespace Papers.arxiv_2012_08498

/-! ### 1. Multinomial Leibniz Formula and Taylor Coefficients of Scaled Products -/

/-- Multinomial Leibniz rule for the `k`-th derivative of a finite product of iteratively
differentiable real functions. -/
theorem multinomial_leibniz_prod {n k : ℕ} {v : Fin n → ℝ → ℝ} {t : ℝ}
    (hv : ∀ i : Fin n, IteratedDifferentiableAt ℝ k (v i) t) :
    iteratedDeriv k (fun s => ∏ i : Fin n, v i s) t =
      ∑ α ∈ Finset.univ.piAntidiag k,
        ((k.factorial : ℝ) / ∏ i : Fin n, ((α i).factorial : ℝ)) *
          ∏ i : Fin n, iteratedDeriv (α i) (v i) t := by
  rw [iteratedDeriv_finset_prod_of_iteratedDifferentiableAt fun i _ => hv i]
  refine Finset.sum_congr rfl fun α hα => ?_
  congr 1
  obtain ⟨hsum, _⟩ := Finset.mem_piAntidiag.mp hα
  have hspec : (∏ i : Fin n, ((α i).factorial : ℝ)) * (Nat.multinomial Finset.univ α : ℝ) =
      (k.factorial : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ α
    rw [hsum] at hnat
    exact_mod_cast hnat
  have hne : (∏ i : Fin n, ((α i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact eq_div_of_mul_eq hne (mul_comm (∏ i : Fin n, ((α i).factorial : ℝ)) _ ▸ hspec)

private lemma iteratedDeriv_comp_const_mul_of_contDiffAt {m : ℕ} {v : ℝ → ℝ} {t : ℝ}
    (hv : ContDiffAt ℝ m v t) (c : ℝ) {s : ℝ} (hs : c * s = t) :
    iteratedDeriv m (fun x => v (c * x)) s = c ^ m * iteratedDeriv m v t := by
  subst hs
  induction m generalizing v s with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hv_ev : ∀ᶠ y in 𝓝 (c * s), DifferentiableAt ℝ v y :=
      (hv.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
    have hcont : ContinuousAt (fun x : ℝ => c * x) s := continuousAt_const.mul continuousAt_id
    have hderiv : deriv (fun x => v (c * x)) =ᶠ[𝓝 s] fun x => c * deriv v (c * x) := by
      filter_upwards [hcont.eventually hv_ev] with x hx
      change deriv (v ∘ HMul.hMul c) x = _
      simpa [mul_comm] using
        (HasDerivAt.comp x hx.hasDerivAt ((hasDerivAt_id x).const_mul c)).deriv
    rw [hderiv.iteratedDeriv_eq m, iteratedDeriv_const_mul_field]
    have hv' : ContDiffAt ℝ (m : ℕ) (deriv v) (c * s) :=
      hv.derivWithin (m := (m : ℕ)) (by norm_cast)
    rw [ih hv', pow_succ']
    ring

private lemma contDiffAt_comp_const_mul_zero {k : ℕ} {v : ℝ → ℝ}
    (hv : ContDiffAt ℝ k v 0) (c : ℝ) :
    ContDiffAt ℝ k (fun t : ℝ => v (c * t)) 0 := by
  have hmul : ContDiffAt ℝ k (fun t : ℝ => c * t) 0 := contDiffAt_const.mul contDiffAt_id
  have hv0 : ContDiffAt ℝ k v ((fun t : ℝ => c * t) 0) := by simpa using hv
  exact hv0.comp 0 hmul

private lemma iteratedDeriv_finset_prod_comp_const_mul_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {k : ℕ} {v : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hv : HasFPowerSeriesAt v p 0) (μ : ι → ℝ) :
    iteratedDeriv k (fun t => ∏ i ∈ s, v (μ i * t)) 0 =
      (k.factorial : ℝ) *
        ∑ α ∈ s.piAntidiag k,
          ∏ i ∈ s, μ i ^ α i * (iteratedDeriv (α i) v 0 / ((α i).factorial : ℝ)) := by
  have hv_cd : ∀ m : ℕ, ContDiffAt ℝ m v 0 := fun m =>
    hv.analyticAt.contDiffAt (n := (m : ℕ))
  have hvi : ∀ i ∈ s, IteratedDifferentiableAt ℝ k (fun t => v (μ i * t)) 0 := fun i _ =>
    (contDiffAt_comp_const_mul_zero (hv_cd k) (μ i)).iteratedDifferentiableAt
  rw [iteratedDeriv_finset_prod_of_iteratedDifferentiableAt hvi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  obtain ⟨hsum, _⟩ := Finset.mem_piAntidiag.mp hα
  have hspec : (∏ i ∈ s, ((α i).factorial : ℝ)) * (Nat.multinomial s α : ℝ) =
      (k.factorial : ℝ) := by
    have hnat := Nat.multinomial_spec s α
    rw [hsum] at hnat
    exact_mod_cast hnat
  have hne : (∏ i ∈ s, ((α i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmult : (Nat.multinomial s α : ℝ) =
      (k.factorial : ℝ) / ∏ i ∈ s, ((α i).factorial : ℝ) :=
    eq_div_of_mul_eq hne (mul_comm (∏ i ∈ s, ((α i).factorial : ℝ)) _ ▸ hspec)
  have hprod :
      ∏ i ∈ s, iteratedDeriv (α i) (fun t => v (μ i * t)) 0 =
        ∏ i ∈ s, μ i ^ α i * iteratedDeriv (α i) v 0 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact iteratedDeriv_comp_const_mul_of_contDiffAt (hv_cd (α i)) (μ i) (mul_zero _)
  rw [hmult, hprod]
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib]
  field_simp

/-- Evaluation at `0` of the `k`-th derivative of a scaled product `∏ i, v (μ i * t)` for a
real analytic function `v` at `0`. -/
theorem iteratedDeriv_prod_comp_const_mul_zero {n k : ℕ} {v : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (hv : HasFPowerSeriesAt v p 0) (μ : Fin n → ℝ) :
    iteratedDeriv k (fun t => ∏ i : Fin n, v (μ i * t)) 0 =
      (k.factorial : ℝ) *
        ∑ α ∈ Finset.univ.piAntidiag k,
          ∏ i : Fin n, μ i ^ α i * (iteratedDeriv (α i) v 0 / ((α i).factorial : ℝ)) :=
  iteratedDeriv_finset_prod_comp_const_mul_zero Finset.univ hv μ

/-! ### 2. Local Uniqueness for the Lagrange-Weighted Product Functional Equations -/

private lemma lagrange_one_add_mul_poly_eq_one {n : ℕ} (hn : 1 ≤ n) {μ : Fin n → ℝ}
    (hμ_ne : ∀ i, μ i ≠ 0) (hμ : Function.Injective μ) :
    ∑ j : Fin n,
        Polynomial.C (lagrangeWeight n (fun i => (μ i)⁻¹) j) *
          ∏ i ∈ Finset.univ.erase j, (1 + Polynomial.C (μ i) * Polynomial.X) =
      1 := by
  let nodes : Fin n → ℝ := fun m => -(μ m)⁻¹
  have hnodes_inj : Function.Injective nodes :=
    neg_injective.comp (inv_injective.comp hμ)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hnodes_inj.injOn
    ?_ ?_ fun m _ => ?_
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt
      (add_le_add Polynomial.degree_C_le (Polynomial.degree_prod_le _ _)) ?_
    have hcard : #(Finset.univ.erase j : Finset (Fin n)) = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hCX : ∀ i : Fin n, (Polynomial.C (μ i) * Polynomial.X).degree ≤ 1 := fun i =>
      (Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
    have hsum_deg :
        (∑ i ∈ Finset.univ.erase j,
            (1 + Polynomial.C (μ i) * Polynomial.X).degree) ≤
          ((n - 1 : ℕ) : WithBot ℕ) := by
      calc
        (∑ i ∈ Finset.univ.erase j,
            (1 + Polynomial.C (μ i) * Polynomial.X).degree)
          ≤ ∑ _i ∈ Finset.univ.erase j, (1 : WithBot ℕ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact (Polynomial.degree_add_le _ _).trans (max_le (by simp) (hCX i))
        _ = ((n - 1 : ℕ) : WithBot ℕ) := by simp [hcard]
    have hlt : (0 : WithBot ℕ) + ((n - 1 : ℕ) : WithBot ℕ) < (n : ℕ) := by
      rw [zero_add, Nat.cast_lt]
      omega
    simpa [Finset.card_univ, Fintype.card_fin] using
      lt_of_le_of_lt (add_le_add_right hsum_deg (0 : WithBot ℕ)) hlt
  · rw [Polynomial.degree_one, Finset.card_univ, Fintype.card_fin, ← Nat.cast_zero, Nat.cast_lt]
    omega
  · rw [Polynomial.eval_finsetSum, Polynomial.eval_one, Finset.sum_eq_single m]
    · simp only [nodes, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, lagrangeWeight_def]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i hi => ?_
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      have hne : μ i ≠ μ m := hμ.ne him
      have hsub : (μ i)⁻¹ - (μ m)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hne)
      have hi0 : μ i ≠ 0 := hμ_ne i
      have hm0 : μ m ≠ 0 := hμ_ne m
      field_simp
      ring
    · intro j _ hjm
      simp only [nodes, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, mul_eq_zero]
      right
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩) ?_
      rw [mul_neg, mul_inv_cancel₀ (hμ_ne m), add_neg_cancel]
    · intro hm_not
      exact False.elim (hm_not (Finset.mem_univ m))

private lemma lagrange_div_one_add_mul_poly_eq_neg_X {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (hμ_ne : ∀ i, μ i ≠ 0) (hμ : Function.Injective μ) :
    ∑ j : Fin n,
        Polynomial.C (lagrangeWeight n (fun i => (μ i)⁻¹) j / μ j) *
          ∏ i ∈ Finset.univ.erase j, (1 + Polynomial.C (μ i) * Polynomial.X) =
      -Polynomial.X := by
  let nodes : Fin n → ℝ := fun m => -(μ m)⁻¹
  have hnodes_inj : Function.Injective nodes :=
    neg_injective.comp (inv_injective.comp hμ)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hnodes_inj.injOn
    ?_ ?_ fun m _ => ?_
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt
      (add_le_add Polynomial.degree_C_le (Polynomial.degree_prod_le _ _)) ?_
    have hcard : #(Finset.univ.erase j : Finset (Fin n)) = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hCX : ∀ i : Fin n, (Polynomial.C (μ i) * Polynomial.X).degree ≤ 1 := fun i =>
      (Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
    have hsum_deg :
        (∑ i ∈ Finset.univ.erase j,
            (1 + Polynomial.C (μ i) * Polynomial.X).degree) ≤
          ((n - 1 : ℕ) : WithBot ℕ) := by
      calc
        (∑ i ∈ Finset.univ.erase j,
            (1 + Polynomial.C (μ i) * Polynomial.X).degree)
          ≤ ∑ _i ∈ Finset.univ.erase j, (1 : WithBot ℕ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact (Polynomial.degree_add_le _ _).trans (max_le (by simp) (hCX i))
        _ = ((n - 1 : ℕ) : WithBot ℕ) := by simp [hcard]
    have hlt : (0 : WithBot ℕ) + ((n - 1 : ℕ) : WithBot ℕ) < (n : ℕ) := by
      rw [zero_add, Nat.cast_lt]
      omega
    simpa [Finset.card_univ, Fintype.card_fin] using
      lt_of_le_of_lt (add_le_add_right hsum_deg (0 : WithBot ℕ)) hlt
  · rw [Polynomial.degree_neg, Polynomial.degree_X, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_one, Nat.cast_lt]
    omega
  · rw [Polynomial.eval_finsetSum, Polynomial.eval_neg, Polynomial.eval_X, Finset.sum_eq_single m]
    · simp only [nodes, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, lagrangeWeight_def, neg_neg]
      rw [div_mul_eq_mul_div, ← Finset.prod_mul_distrib]
      have hprod1 :
          ∏ i ∈ Finset.univ.erase m,
              ((μ i)⁻¹ / ((μ i)⁻¹ - (μ m)⁻¹) * (1 + μ i * -(μ m)⁻¹)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have him : i ≠ m := (Finset.mem_erase.mp hi).1
        have hne : μ i ≠ μ m := hμ.ne him
        have hsub : (μ i)⁻¹ - (μ m)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hne)
        have hi0 : μ i ≠ 0 := hμ_ne i
        have hm0 : μ m ≠ 0 := hμ_ne m
        field_simp
        ring
      rw [hprod1, one_div]
    · intro j _ hjm
      simp only [nodes, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, mul_eq_zero]
      right
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩) ?_
      rw [mul_neg, mul_inv_cancel₀ (hμ_ne m), add_neg_cancel]
    · intro hm_not
      exact False.elim (hm_not (Finset.mem_univ m))

private lemma deriv_pow_succ_fun (m : ℕ) :
    deriv (fun t : ℝ => t ^ (m + 1)) = fun t : ℝ => ((m + 1 : ℕ) : ℝ) * t ^ m := by
  induction m with
  | zero =>
    ext t
    simp
  | succ m ih =>
    ext t
    have heq : (fun x : ℝ => x ^ (m + 1 + 1)) = (fun x : ℝ => x) * fun x : ℝ => x ^ (m + 1) := by
      ext x
      rw [Pi.mul_apply, pow_succ']
    have hid : DifferentiableAt ℝ (fun x : ℝ => x) t := differentiableAt_id
    have hid_pow : ∀ r : ℕ, DifferentiableAt ℝ (fun x : ℝ => x ^ (r + 1)) t := by
      intro r
      induction r with
      | zero => simp [hid]
      | succ r ihr =>
        have heq_r : (fun x : ℝ => x ^ (r + 1 + 1)) =
            (fun x : ℝ => x) * fun x : ℝ => x ^ (r + 1) := by
          ext x
          rw [Pi.mul_apply, pow_succ']
        rw [heq_r]
        exact hid.mul ihr
    rw [heq, deriv_mul hid (hid_pow m), ih]
    simp only [deriv_id'', one_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma iteratedDeriv_pow_zero (k m : ℕ) :
    iteratedDeriv k (fun t : ℝ => t ^ m) 0 = if m = k then (k.factorial : ℝ) else 0 := by
  induction k generalizing m with
  | zero =>
    cases m <;> simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [deriv_pow_succ_fun m, iteratedDeriv_const_mul_field, ih m]
      split_ifs with hmk hmk'
      · subst hmk
        simp [Nat.factorial_succ]
      · omega
      · omega
      · simp

private lemma iteratedDeriv_poly_eval_zero (P : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => P.eval t) 0 = (k.factorial : ℝ) * P.coeff k := by
  have heq : (fun t : ℝ => P.eval t) =
      fun t => ∑ m ∈ Finset.range (max (P.natDegree + 1) (k + 1)), P.coeff m * t ^ m := by
    ext t
    rw [Polynomial.eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
  rw [heq]
  have hcd : ∀ m ∈ Finset.range (max (P.natDegree + 1) (k + 1)),
      ContDiffAt ℝ k (fun t : ℝ => P.coeff m * t ^ m) 0 := fun m _ =>
    contDiffAt_const.mul (contDiffAt_id.pow m)
  rw [iteratedDeriv_fun_sum hcd]
  rw [Finset.sum_eq_single k]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero, ite_eq_left rfl, mul_comm]
  · intro m _ hmk
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero, ite_eq_right hmk, mul_zero]
  · intro hk_not
    exact False.elim (hk_not (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_max_right _ _))))

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma sum_piAntidiag_one_add_coeff_eq_zero_of_two_le {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {μ : Fin n → ℝ} (hμ_ne : ∀ i, μ i ≠ 0) (hμ : Function.Injective μ) :
    (∑ j : Fin n,
        lagrangeWeight n (fun i => (μ i)⁻¹) j *
          ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
            if ∀ i ∈ (Finset.univ.erase j), α i ≤ 1 then ∏ i ∈ (Finset.univ.erase j), μ i ^ α i
            else 0) = 0 ∧
      (∑ j : Fin n,
          (lagrangeWeight n (fun i => (μ i)⁻¹) j / μ j) *
            ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
              if ∀ i ∈ (Finset.univ.erase j), α i ≤ 1 then ∏ i ∈ (Finset.univ.erase j), μ i ^ α i
              else 0) = 0 := by
  obtain ⟨p₀, hp₀⟩ := (analyticAt_const.add analyticAt_id : AnalyticAt ℝ (fun t : ℝ => 1 + t) 0)
  have hv₀_deriv : ∀ m : ℕ,
      iteratedDeriv m (fun t : ℝ => 1 + t) 0 / (m.factorial : ℝ) = if m ≤ 1 then 1 else 0 := by
    intro m
    cases m with
    | zero => simp
    | succ m =>
      cases m with
      | zero =>
        simp only [Nat.zero_add, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one,
          div_one, le_refl, ↓reduceIte]
        simp
      | succ m =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hd1 : deriv (fun t : ℝ => 1 + t) = fun _ : ℝ => (1 : ℝ) := funext fun x => by simp
        simp [hd1]
  have hterm : ∀ j : Fin n,
      (∑ α ∈ (Finset.univ.erase j).piAntidiag k,
          if ∀ i ∈ (Finset.univ.erase j), α i ≤ 1 then ∏ i ∈ (Finset.univ.erase j), μ i ^ α i
          else 0) =
        (∏ i ∈ (Finset.univ.erase j), (1 + Polynomial.C (μ i) * Polynomial.X)).coeff k := by
    intro j
    have hpoly_eq :
        (fun t : ℝ => ∏ i ∈ (Finset.univ.erase j), (1 + μ i * t)) =
          fun t =>
            (∏ i ∈ (Finset.univ.erase j), (1 + Polynomial.C (μ i) * Polynomial.X)).eval t := by
      ext t
      simp [Polynomial.eval_prod]
    have hcoeff_deriv :
        iteratedDeriv k (fun t => ∏ i ∈ (Finset.univ.erase j), (1 + μ i * t)) 0 =
          (k.factorial : ℝ) *
            (∏ i ∈ (Finset.univ.erase j), (1 + Polynomial.C (μ i) * Polynomial.X)).coeff k := by
      rw [hpoly_eq]
      exact iteratedDeriv_poly_eval_zero _ k
    have hleib :
        iteratedDeriv k (fun t => ∏ i ∈ (Finset.univ.erase j), (1 + μ i * t)) 0 =
          (k.factorial : ℝ) *
            ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
              ∏ i ∈ (Finset.univ.erase j),
                μ i ^ α i *
                  (iteratedDeriv (α i) (fun t : ℝ => 1 + t) 0 / ((α i).factorial : ℝ)) :=
      iteratedDeriv_finset_prod_comp_const_mul_zero (Finset.univ.erase j) (k := k) hp₀ μ
    rw [hcoeff_deriv] at hleib
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsum_eq := mul_left_cancel₀ hfac_ne hleib
    refine Eq.trans ?_ hsum_eq.symm
    refine Finset.sum_congr rfl fun α _ => ?_
    simp_rw [hv₀_deriv]
    by_cases hall : ∀ i ∈ Finset.univ.erase j, α i ≤ 1
    · rw [ite_eq_left hall]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [ite_eq_left (hall i hi), mul_one]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨i₀, hi₀, hgt⟩
      symm
      refine Finset.prod_eq_zero hi₀ ?_
      rw [ite_eq_right (by omega), mul_zero]
  simp_rw [hterm]
  have hp1 := congrArg (fun P : ℝ[X] => P.coeff k)
    (lagrange_one_add_mul_poly_eq_one (by omega) hμ_ne hμ)
  have hp2 := congrArg (fun P : ℝ[X] => P.coeff k)
    (lagrange_div_one_add_mul_poly_eq_neg_X hn hμ_ne hμ)
  simp only [coeff_finset_sum, Polynomial.coeff_C_mul] at hp1 hp2
  rw [Polynomial.coeff_one, ite_eq_right (by omega)] at hp1
  rw [Polynomial.coeff_neg, Polynomial.coeff_X, ite_eq_right (by omega), neg_zero] at hp2
  exact ⟨hp1, hp2⟩

private lemma contDiffAt_finset_prod {ι : Type*} (s : Finset ι) {k : ℕ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) 0) :
    ContDiffAt ℝ k (fun t => ∏ i ∈ s, f i t) 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simpa using (contDiffAt_const : ContDiffAt ℝ k (fun _ : ℝ => (1 : ℝ)) 0)
  | cons b t hbt ih =>
    have heq : (fun x => ∏ i ∈ cons b t hbt, f i x) = fun x => f b x * ∏ i ∈ t, f i x :=
      funext fun x => Finset.prod_cons hbt
    rw [heq]
    exact (hf b (mem_cons_self b t)).mul (ih fun i hi => hf i (mem_cons_of_mem hi))

private lemma differentiableAt_finset_prod_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf_diff : ∀ i ∈ s, DifferentiableAt ℝ (f i) 0) :
    DifferentiableAt ℝ (fun t => ∏ i ∈ s, f i t) 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons b t hbt ih =>
    have heq : (fun x => ∏ i ∈ cons b t hbt, f i x) = fun x => f b x * ∏ i ∈ t, f i x :=
      funext fun x => Finset.prod_cons hbt
    rw [heq]
    exact (hf_diff b (mem_cons_self b t)).mul
      (ih fun i hi => hf_diff i (mem_cons_of_mem hi))

private lemma deriv_finset_prod_zero_of_one {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf_diff : ∀ i ∈ s, DifferentiableAt ℝ (f i) 0)
    (hf0 : ∀ i ∈ s, f i 0 = 1) :
    deriv (fun t => ∏ i ∈ s, f i t) 0 = ∑ i ∈ s, deriv (f i) 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b t hbt ih =>
    have heq : (fun x => ∏ i ∈ cons b t hbt, f i x) = f b * fun x => ∏ i ∈ t, f i x :=
      funext fun x => Finset.prod_cons hbt
    have hfb : DifferentiableAt ℝ (f b) 0 := hf_diff b (mem_cons_self b t)
    have hft : DifferentiableAt ℝ (fun x => ∏ i ∈ t, f i x) 0 :=
      differentiableAt_finset_prod_zero t fun i hi => hf_diff i (mem_cons_of_mem hi)
    have hprod0 : ∏ i ∈ t, f i 0 = 1 :=
      Finset.prod_eq_one fun i hi => hf0 i (mem_cons_of_mem hi)
    rw [heq, deriv_mul hfb hft, hf0 b (mem_cons_self b t), hprod0,
      ih (fun i hi => hf_diff i (mem_cons_of_mem hi)) (fun i hi => hf0 i (mem_cons_of_mem hi)),
      Finset.sum_cons]
    ring

private lemma deriv_sum_lagrange_prod_zero {n : ℕ} {μ : Fin n → ℝ} {ψ : ℝ → ℝ}
    (hψ_an : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 1) (c : Fin n → ℝ) :
    deriv (fun t => ∑ j : Fin n, c j * ∏ i ∈ Finset.univ.erase j, ψ (μ i * t)) 0 =
      deriv ψ 0 * ∑ j : Fin n, c j * (∑ i : Fin n, μ i - μ j) := by
  have hψ_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun t => ψ (μ i * t)) 0 := by
    intro i
    have hcomp : DifferentiableAt ℝ (ψ ∘ fun t : ℝ => μ i * t) 0 := by
      refine DifferentiableAt.comp (0 : ℝ) ?_ ((differentiableAt_const _).mul differentiableAt_id)
      simpa using hψ_an.differentiableAt
    exact hcomp
  have hψ_deriv_val : ∀ i : Fin n, deriv (fun t => ψ (μ i * t)) 0 = deriv ψ 0 * μ i := by
    intro i
    have hd1 : HasDerivAt ψ (deriv ψ 0) (μ i * 0) := by
      simpa using hψ_an.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ => μ i * t) (μ i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (μ i)
    change deriv (ψ ∘ HMul.hMul (μ i)) 0 = _
    simpa [mul_comm] using (hd1.comp (0 : ℝ) hd2).deriv
  have hprod_diff : ∀ j : Fin n,
      DifferentiableAt ℝ (fun t => ∏ i ∈ Finset.univ.erase j, ψ (μ i * t)) 0 := fun j =>
    differentiableAt_finset_prod_zero (Finset.univ.erase j) fun i _ => hψ_diff i
  have hsum_deriv :
      deriv (fun t => ∑ j : Fin n, c j * ∏ i ∈ Finset.univ.erase j, ψ (μ i * t)) 0 =
        ∑ j : Fin n, c j * deriv (fun t => ∏ i ∈ Finset.univ.erase j, ψ (μ i * t)) 0 := by
    rw [deriv_fun_sum fun j _ => (hprod_diff j).const_mul (c j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact deriv_const_mul (c j) (hprod_diff j)
  rw [hsum_deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv_finset_prod_zero_of_one (Finset.univ.erase j) (fun i _ => hψ_diff i)
    (fun i _ => by simp [hψ0])]
  have hinner :
      ∑ i ∈ Finset.univ.erase j, deriv (fun t => ψ (μ i * t)) 0 =
        deriv ψ 0 * (∑ i : Fin n, μ i - μ j) := by
    simp_rw [hψ_deriv_val, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  rw [hinner]
  ring

private lemma analytic_eq_one_add_mul_of_iteratedDeriv_eq_zero {ψ : ℝ → ℝ}
    (hψ_an : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 1) (c : ℝ) (hc : deriv ψ 0 = c)
    (hhigher : ∀ k : ℕ, 2 ≤ k → iteratedDeriv k ψ 0 = 0) :
    ∀ᶠ t in 𝓝 0, ψ t = 1 + c * t := by
  let g : ℝ → ℝ := fun t => ψ t - (1 + c * t)
  have hg_an : AnalyticAt ℝ g 0 :=
    hψ_an.sub (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  rcases hg_an with ⟨q, r, hq⟩
  have hq_zero : q = 0 := by
    refine FormalMultilinearSeries.ext fun k => ContinuousMultilinearMap.ext fun v => ?_
    have hfac : (k.factorial : ℝ) * (q k fun _ => 1) = iteratedDeriv k g 0 := by
      have hsum := hq.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin k => (1 : ℝ))
      simpa [iteratedDeriv, Finset.sum_const, Fintype.card_perm, Fintype.card_fin] using hsum.symm
    have hd : iteratedDeriv k g 0 = 0 := by
      have hcd1 : ContDiffAt ℝ k ψ 0 := hψ_an.contDiffAt (n := (k : ℕ))
      have hcd2 : ContDiffAt ℝ k (fun t : ℝ => 1 + c * t) 0 :=
        contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
      rw [iteratedDeriv_fun_sub hcd1 hcd2]
      cases k with
      | zero => simp [hψ0]
      | succ k =>
        cases k with
        | zero =>
          simp only [Nat.zero_add, iteratedDeriv_one]
          have hd_lin : deriv (fun t : ℝ => 1 + c * t) 0 = c := by
            simp
          rw [hd_lin, hc, sub_self]
        | succ k =>
          rw [hhigher (k + 2) (by omega), zero_sub, neg_eq_zero,
            iteratedDeriv_succ', iteratedDeriv_succ']
          have hd_lin : deriv (fun t : ℝ => 1 + c * t) = fun _ : ℝ => c := funext fun x => by
            simp
          simp [hd_lin]
    rw [hd] at hfac
    have hk0 : (q k fun _ => 1) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hv_eq : v = fun i : Fin k => v i • (1 : ℝ) := funext fun i => by simp
    rw [hv_eq, (q k).map_smul_univ (fun i => v i) (fun _ => (1 : ℝ)), hk0, smul_zero]
    rfl
  rw [hq_zero] at hq
  filter_upwards [HasFPowerSeriesAt.eventually_eq_zero ⟨r, hq⟩] with t ht
  exact sub_eq_zero.mp ht

private lemma sum_piAntidiag_split_of_strong {n k : ℕ} (hk2 : 2 ≤ k) (μ : Fin n → ℝ)
    (a : ℕ → ℝ) (ha0 : a 0 = 1) (ih : ∀ m < k, 2 ≤ m → a m = 0) (j : Fin n) :
    (∑ α ∈ (Finset.univ.erase j).piAntidiag k,
        ∏ i ∈ Finset.univ.erase j, μ i ^ α i * a (α i)) =
      a k * (∑ i : Fin n, μ i ^ k - μ j ^ k) +
        a 1 ^ k * ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
          if ∀ i ∈ Finset.univ.erase j, α i ≤ 1 then
            ∏ i ∈ Finset.univ.erase j, μ i ^ α i
          else 0 := by
  have hpart :
      (∑ α ∈ (Finset.univ.erase j).piAntidiag k,
          ∏ i ∈ Finset.univ.erase j, μ i ^ α i * a (α i)) =
        (∑ α ∈ (Finset.univ.erase j).piAntidiag k,
          if ∃ i ∈ Finset.univ.erase j, α = Pi.single i k then
            ∏ i ∈ Finset.univ.erase j, μ i ^ α i * a (α i)
          else 0) +
        ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
          if ∀ i ∈ Finset.univ.erase j, α i ≤ 1 then
            ∏ i ∈ Finset.univ.erase j, μ i ^ α i * a (α i)
          else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    obtain ⟨hsumα, hsuppα⟩ := Finset.mem_piAntidiag.mp hα
    by_cases h1 : ∃ i ∈ Finset.univ.erase j, α = Pi.single i k
    · have hnot2 : ¬ ∀ i ∈ Finset.univ.erase j, α i ≤ 1 := by
        rcases h1 with ⟨i₀, hi₀, rfl⟩
        intro hall
        have := hall i₀ hi₀
        simp at this
        omega
      rw [ite_eq_left h1, ite_eq_right hnot2, add_zero]
    · rw [ite_eq_right h1, zero_add]
      by_cases h2 : ∀ i ∈ Finset.univ.erase j, α i ≤ 1
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        push Not at h2
        rcases h2 with ⟨i₀, hi₀, hgt⟩
        have hne_k : α i₀ ≠ k := by
          intro heq_k
          refine h1 ⟨i₀, hi₀, ?_⟩
          ext m
          by_cases hmi : m = i₀
          · subst hmi; simp [heq_k]
          · by_cases hmj : m ∈ Finset.univ.erase j
            · have him : i₀ ≠ m := Ne.symm hmi
              have hle2 : α i₀ + α m ≤ ∑ r ∈ Finset.univ.erase j, α r :=
                Finset.add_le_sum (fun _ _ => Nat.zero_le _) hi₀ hmj him
              rw [hsumα] at hle2
              have hm0 : α m = 0 := by omega
              rw [Pi.single_eq_of_ne hmi, hm0]
            · rw [Pi.single_eq_of_ne hmi]
              exact not_imp_comm.mp (hsuppα m) hmj
        have hle_k : α i₀ ≤ k := by
          rw [← hsumα]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀
        have ha_zero : a (α i₀) = 0 := ih (α i₀) (by omega) (by omega)
        refine Finset.prod_eq_zero hi₀ ?_
        simp [ha_zero]
  rw [hpart]
  congr 1
  · let emb : Fin n ↪ (Fin n → ℕ) :=
      ⟨fun i => Pi.single i k, fun i₁ i₂ h => by
        have := congrFun h i₁
        simp only [Pi.single_apply, ↓reduceIte] at this
        split_ifs at this with heq
        · exact heq
        · omega⟩
    have hemb_apply : ∀ i : Fin n, emb i = Pi.single i k := fun _ => rfl
    have himg_sub : (Finset.univ.erase j).map emb ⊆ (Finset.univ.erase j).piAntidiag k := by
      intro α hα
      rcases Finset.mem_map.mp hα with ⟨i, hi, rfl⟩
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun m hm => ?_⟩
      · simp only [hemb_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi
          simp [Pi.single_eq_of_ne hmi]
        · intro hi_not
          exact False.elim (hi_not hi)
      · by_cases hmi : m = i
        · subst hmi; exact hi
        · simp [hemb_apply, Pi.single_eq_of_ne hmi] at hm
    have h1_eq :
        (∑ α ∈ (Finset.univ.erase j).piAntidiag k,
            if ∃ i ∈ (Finset.univ.erase j), α = Pi.single i k then
              ∏ m ∈ Finset.univ.erase j, μ m ^ α m * a (α m)
            else 0) =
          ∑ i ∈ Finset.univ.erase j,
            ∏ m ∈ Finset.univ.erase j,
              μ m ^ ((Pi.single i k : Fin n → ℕ) m) * a ((Pi.single i k : Fin n → ℕ) m) := by
      rw [← Finset.sum_sdiff himg_sub]
      have hrest :
          ∑ α ∈ (Finset.univ.erase j).piAntidiag k \ (Finset.univ.erase j).map emb,
              (if ∃ i ∈ (Finset.univ.erase j), α = Pi.single i k then
                ∏ m ∈ Finset.univ.erase j, μ m ^ α m * a (α m)
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [Finset.mem_sdiff, Finset.mem_map] at hα
        refine ite_eq_right ?_
        rintro ⟨i, hi, rfl⟩
        exact hα.2 ⟨i, hi, rfl⟩
      rw [hrest, zero_add, Finset.sum_map]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hemb_apply]
      exact ite_eq_left ⟨i, hi, rfl⟩
    rw [h1_eq]
    have hterm1 : ∀ i ∈ Finset.univ.erase j,
        (∏ m ∈ Finset.univ.erase j,
          μ m ^ ((Pi.single i k : Fin n → ℕ) m) * a ((Pi.single i k : Fin n → ℕ) m)) =
          a k * μ i ^ k := by
      intro i hi
      rw [Finset.prod_eq_single i]
      · simp [mul_comm]
      · intro m _ hmi
        simp [Pi.single_eq_of_ne hmi, ha0]
      · intro hi_not
        exact False.elim (hi_not hi)
    rw [Finset.sum_congr rfl hterm1, ← Finset.mul_sum,
      Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    split_ifs with hall
    · obtain ⟨hsumα, _⟩ := Finset.mem_piAntidiag.mp hα
      have hprod_eq :
          (∏ i ∈ Finset.univ.erase j, μ i ^ α i * a (α i)) =
            (∏ i ∈ Finset.univ.erase j, a (α i)) *
              ∏ i ∈ Finset.univ.erase j, μ i ^ α i := by
        rw [Finset.prod_mul_distrib, mul_comm]
      have ha_prod :
          ∏ i ∈ Finset.univ.erase j, a (α i) =
            ∏ i ∈ Finset.univ.erase j, a 1 ^ α i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hle1 := hall i hi
        rcases hα_i : α i with _ | _ | m
        · simp [ha0]
        · simp
        · omega
      rw [hprod_eq, ha_prod,
        Finset.prod_pow_eq_pow_sum (Finset.univ.erase j) (fun i => α i) (a 1), hsumα]
    · simp

/-- Local uniqueness for the first functional equation: an analytic function `ψ` at `0` with
`ψ 0 = 1` and `0 < deriv ψ 0` satisfying `∑ j, ℓ_j ∏_{i ≠ j} ψ (μ_i t) = 1` near `0` must
agree with `1 + deriv ψ 0 * t` near `0`. -/
theorem analytic_eq_one_add_mul_of_lagrange_prod_eq_one {n : ℕ} (hn : 2 ≤ n)
    {μ : Fin n → ℝ} (hμ_pos : ∀ i, 0 < μ i) (hμ_inj : Function.Injective μ)
    {ψ : ℝ → ℝ} (hψ_an : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 1)
    (heq : ∀ᶠ t in 𝓝 0,
      ∑ j : Fin n,
          lagrangeWeight n (fun i => (μ i)⁻¹) j * ∏ i ∈ Finset.univ.erase j, ψ (μ i * t) =
        1) :
    ∀ᶠ t in 𝓝 0, ψ t = 1 + deriv ψ 0 * t := by
  have hμ_ne : ∀ i, μ i ≠ 0 := fun i => (hμ_pos i).ne'
  let lam : Fin n → ℝ := fun i => (μ i)⁻¹
  have hlam_pos : ∀ i, 0 < lam i := fun i => inv_pos.mpr (hμ_pos i)
  have hlam_inj : Function.Injective lam := inv_injective.comp hμ_inj
  let a : ℕ → ℝ := fun m => iteratedDeriv m ψ 0 / (m.factorial : ℝ)
  have ha0 : a 0 = 1 := by simp [a, hψ0]
  rcases hψ_an with ⟨p, hp⟩
  have hhigher : ∀ k : ℕ, 2 ≤ k → iteratedDeriv k ψ 0 = 0 := by
    intro k
    refine Nat.strong_induction_on k fun k ih hk2 => ?_
    have hderiv_eq := Filter.EventuallyEq.iteratedDeriv_eq k heq
    rw [iteratedDeriv_const, ite_eq_right (by omega)] at hderiv_eq
    have hsum_cd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ k
          (fun t => lagrangeWeight n lam j * ∏ i ∈ Finset.univ.erase j, ψ (μ i * t)) 0 := by
      intro j _
      refine contDiffAt_const.mul (contDiffAt_finset_prod (Finset.univ.erase j) fun i _ => ?_)
      exact contDiffAt_comp_const_mul_zero (hp.analyticAt.contDiffAt (n := (k : ℕ))) (μ i)
    rw [iteratedDeriv_fun_sum hsum_cd] at hderiv_eq
    have hterm_k : ∀ j : Fin n,
        iteratedDeriv k
            (fun t => lagrangeWeight n lam j * ∏ i ∈ Finset.univ.erase j, ψ (μ i * t)) 0 =
          (k.factorial : ℝ) * (lagrangeWeight n lam j *
            ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
              ∏ i ∈ Finset.univ.erase j, μ i ^ α i * a (α i)) := by
      intro j
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_finset_prod_comp_const_mul_zero (Finset.univ.erase j) (k := k) hp μ]
      ring
    simp_rw [hterm_k, ← Finset.mul_sum] at hderiv_eq
    have hsum_zero :
        ∑ j : Fin n, lagrangeWeight n lam j *
            ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
              ∏ i ∈ Finset.univ.erase j, μ i ^ α i * a (α i) = 0 :=
      (mul_eq_zero.mp hderiv_eq).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have ih_a : ∀ m < k, 2 ≤ m → a m = 0 := fun m hmk hm2 => by
      simp [a, ih m hmk hm2]
    simp_rw [sum_piAntidiag_split_of_strong hk2 μ a ha0 ih_a, mul_add,
      Finset.sum_add_distrib] at hsum_zero
    have hS2 := (sum_piAntidiag_one_add_coeff_eq_zero_of_two_le hn hk2 hμ_ne hμ_inj).1
    have hS2_zero :
        (∑ j : Fin n, lagrangeWeight n lam j *
            (a 1 ^ k * ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
              if ∀ i ∈ Finset.univ.erase j, α i ≤ 1 then
                ∏ i ∈ Finset.univ.erase j, μ i ^ α i
              else 0)) = 0 := by
      have hpull :
          (∑ j : Fin n, lagrangeWeight n lam j *
              (a 1 ^ k * ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
                if ∀ i ∈ Finset.univ.erase j, α i ≤ 1 then
                  ∏ i ∈ Finset.univ.erase j, μ i ^ α i
                else 0)) =
            a 1 ^ k * ∑ j : Fin n, lagrangeWeight n lam j *
              ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
                if ∀ i ∈ Finset.univ.erase j, α i ≤ 1 then
                  ∏ i ∈ Finset.univ.erase j, μ i ^ α i
                else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, hS2, mul_zero]
    rw [hS2_zero, add_zero] at hsum_zero
    have hS1_eq :
        (∑ j : Fin n, lagrangeWeight n lam j * (a k * (∑ i : Fin n, μ i ^ k - μ j ^ k))) =
          a k * (∑ i : Fin n, 1 / lam i ^ k - ∑ j : Fin n, lagrangeWeight n lam j / lam j ^ k) := by
      have hterm1 : ∀ j : Fin n,
          lagrangeWeight n lam j * (a k * (∑ i : Fin n, μ i ^ k - μ j ^ k)) =
            a k * ((∑ i : Fin n, μ i ^ k) * lagrangeWeight n lam j -
              lagrangeWeight n lam j * μ j ^ k) := fun j => by ring
      simp_rw [hterm1]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_lagrangeWeight_eq_one (by omega) hlam_inj, mul_one]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [lam, inv_pow]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [lam, inv_pow, div_eq_mul_inv]
    rw [hS1_eq] at hsum_zero
    have hge := sum_lagrangeWeight_div_pow_ge hn hlam_pos hlam_inj (by omega : 1 ≤ k)
    have hne := (sum_lagrangeWeight_div_pow_eq_iff hn hlam_pos hlam_inj (by omega : 1 ≤ k)).not.mpr
      (by omega : k ≠ 1)
    have hc_ne :
        ∑ i : Fin n, 1 / lam i ^ k - ∑ j : Fin n, lagrangeWeight n lam j / lam j ^ k ≠ 0 :=
      sub_ne_zero.mpr (lt_of_le_of_ne hge (Ne.symm hne)).ne
    have hak0 : a k = 0 := (mul_eq_zero.mp hsum_zero).resolve_right hc_ne
    exact (div_eq_zero_iff.mp hak0).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact analytic_eq_one_add_mul_of_iteratedDeriv_eq_zero hp.analyticAt hψ0 (deriv ψ 0) rfl hhigher

/-- Local uniqueness for the second functional equation: an analytic function `ψ` at `0` with
`ψ 0 = 1` satisfying `∑ j, (ℓ_j / μ_j) ∏_{i ≠ j} ψ (μ_i t) = -t` near `0` must agree with
`1 + t` near `0`. -/
theorem analytic_eq_one_add_id_of_lagrange_prod_eq_neg_id {n : ℕ} (hn : 2 ≤ n)
    {μ : Fin n → ℝ} (hμ_pos : ∀ i, 0 < μ i) (hμ_inj : Function.Injective μ)
    {ψ : ℝ → ℝ} (hψ_an : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 1)
    (heq : ∀ᶠ t in 𝓝 0,
      ∑ j : Fin n,
          (lagrangeWeight n (fun i => (μ i)⁻¹) j / μ j) *
            ∏ i ∈ Finset.univ.erase j, ψ (μ i * t) =
        -t) :
    ∀ᶠ t in 𝓝 0, ψ t = 1 + t := by
  have hμ_ne : ∀ i, μ i ≠ 0 := fun i => (hμ_pos i).ne'
  let lam : Fin n → ℝ := fun i => (μ i)⁻¹
  have hlam_pos : ∀ i, 0 < lam i := fun i => inv_pos.mpr (hμ_pos i)
  have hlam_inj : Function.Injective lam := inv_injective.comp hμ_inj
  have hsum_div_mu : ∑ j : Fin n, lagrangeWeight n lam j / μ j = 0 := by
    have h0 := sum_lagrangeWeight_mul_pow_eq_zero hn hlam_inj (k := 1) le_rfl (by omega)
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [lam, div_eq_mul_inv]
  have hderiv1 : deriv ψ 0 = 1 := by
    have hd_nhd :
        deriv (fun t => ∑ j : Fin n,
            (lagrangeWeight n lam j / μ j) * ∏ i ∈ Finset.univ.erase j, ψ (μ i * t)) 0 =
          deriv (fun t : ℝ => -t) 0 :=
      Filter.EventuallyEq.deriv_eq heq
    rw [deriv_sum_lagrange_prod_zero hψ_an hψ0] at hd_nhd
    have hd_neg : deriv (fun t : ℝ => -t) 0 = -1 := by
      simp
    rw [hd_neg] at hd_nhd
    have hcoeff :
        ∑ j : Fin n, (lagrangeWeight n lam j / μ j) * (∑ i : Fin n, μ i - μ j) = -1 := by
      calc
        ∑ j : Fin n, (lagrangeWeight n lam j / μ j) * (∑ i : Fin n, μ i - μ j)
          = (∑ i : Fin n, μ i) * (∑ j : Fin n, lagrangeWeight n lam j / μ j) -
              ∑ j : Fin n, lagrangeWeight n lam j := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rw [mul_comm (∑ j : Fin n, lagrangeWeight n lam j / μ j) (∑ i : Fin n, μ i)]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            exact div_mul_cancel₀ _ (hμ_ne j)
        _ = -1 := by
            rw [hsum_div_mu, mul_zero, zero_sub, sum_lagrangeWeight_eq_one (by omega) hlam_inj]
    rw [hcoeff, mul_neg_one] at hd_nhd
    linarith
  let a : ℕ → ℝ := fun m => iteratedDeriv m ψ 0 / (m.factorial : ℝ)
  have ha0 : a 0 = 1 := by simp [a, hψ0]
  rcases hψ_an with ⟨p, hp⟩
  have hhigher : ∀ k : ℕ, 2 ≤ k → iteratedDeriv k ψ 0 = 0 := by
    intro k
    refine Nat.strong_induction_on k fun k ih hk2 => ?_
    have hderiv_eq := Filter.EventuallyEq.iteratedDeriv_eq k heq
    have hneg_deriv : iteratedDeriv k (fun t : ℝ => -t) 0 = 0 := by
      rw [iteratedDeriv_fun_neg, iteratedDeriv_fun_id_zero (𝕜 := ℝ),
        ite_eq_right (by omega), neg_zero]
    rw [hneg_deriv] at hderiv_eq
    have hsum_cd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ k
          (fun t => (lagrangeWeight n lam j / μ j) *
            ∏ i ∈ Finset.univ.erase j, ψ (μ i * t)) 0 := by
      intro j _
      refine contDiffAt_const.mul (contDiffAt_finset_prod (Finset.univ.erase j) fun i _ => ?_)
      exact contDiffAt_comp_const_mul_zero (hp.analyticAt.contDiffAt (n := (k : ℕ))) (μ i)
    rw [iteratedDeriv_fun_sum hsum_cd] at hderiv_eq
    have hterm_k : ∀ j : Fin n,
        iteratedDeriv k
            (fun t => (lagrangeWeight n lam j / μ j) *
              ∏ i ∈ Finset.univ.erase j, ψ (μ i * t)) 0 =
          (k.factorial : ℝ) * ((lagrangeWeight n lam j / μ j) *
            ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
              ∏ i ∈ Finset.univ.erase j, μ i ^ α i * a (α i)) := by
      intro j
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_finset_prod_comp_const_mul_zero (Finset.univ.erase j) (k := k) hp μ]
      ring
    simp_rw [hterm_k, ← Finset.mul_sum] at hderiv_eq
    have hsum_zero :
        ∑ j : Fin n, (lagrangeWeight n lam j / μ j) *
            ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
              ∏ i ∈ Finset.univ.erase j, μ i ^ α i * a (α i) = 0 :=
      (mul_eq_zero.mp hderiv_eq).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have ih_a : ∀ m < k, 2 ≤ m → a m = 0 := fun m hmk hm2 => by
      simp [a, ih m hmk hm2]
    simp_rw [sum_piAntidiag_split_of_strong hk2 μ a ha0 ih_a, mul_add,
      Finset.sum_add_distrib] at hsum_zero
    have hS2 := (sum_piAntidiag_one_add_coeff_eq_zero_of_two_le hn hk2 hμ_ne hμ_inj).2
    have hS2_zero :
        (∑ j : Fin n, (lagrangeWeight n lam j / μ j) *
            (a 1 ^ k * ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
              if ∀ i ∈ Finset.univ.erase j, α i ≤ 1 then
                ∏ i ∈ Finset.univ.erase j, μ i ^ α i
              else 0)) = 0 := by
      have hpull :
          (∑ j : Fin n, (lagrangeWeight n lam j / μ j) *
              (a 1 ^ k * ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
                if ∀ i ∈ Finset.univ.erase j, α i ≤ 1 then
                  ∏ i ∈ Finset.univ.erase j, μ i ^ α i
                else 0)) =
            a 1 ^ k * ∑ j : Fin n, (lagrangeWeight n lam j / μ j) *
              ∑ α ∈ (Finset.univ.erase j).piAntidiag k,
                if ∀ i ∈ Finset.univ.erase j, α i ≤ 1 then
                  ∏ i ∈ Finset.univ.erase j, μ i ^ α i
                else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, hS2, mul_zero]
    rw [hS2_zero, add_zero] at hsum_zero
    have hS1_eq :
        (∑ j : Fin n, (lagrangeWeight n lam j / μ j) *
            (a k * (∑ i : Fin n, μ i ^ k - μ j ^ k))) =
          -(a k * ∑ j : Fin n, lagrangeWeight n lam j / lam j ^ (k - 1)) := by
      have hterm1 : ∀ j : Fin n,
          (lagrangeWeight n lam j / μ j) * (a k * (∑ i : Fin n, μ i ^ k - μ j ^ k)) =
            a k * ((∑ i : Fin n, μ i ^ k) * (lagrangeWeight n lam j / μ j) -
              (lagrangeWeight n lam j / μ j) * μ j ^ k) := fun j => by ring
      simp_rw [hterm1]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_div_mu, mul_zero, zero_sub, mul_neg]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      have hk_sub : k = (k - 1) + 1 := by omega
      have hj0 : μ j ≠ 0 := hμ_ne j
      rw [hk_sub, pow_succ', Nat.add_sub_cancel]
      simp only [lam, inv_pow, div_eq_mul_inv, inv_inv]
      field_simp
    rw [hS1_eq, neg_eq_zero] at hsum_zero
    have hd_ge := sum_lagrangeWeight_div_pow_ge hn hlam_pos hlam_inj (by omega : 1 ≤ k - 1)
    have h0n : 0 < n := by omega
    have hd_pos : 0 < ∑ j : Fin n, lagrangeWeight n lam j / lam j ^ (k - 1) := by
      refine lt_of_lt_of_le ?_ hd_ge
      refine Finset.sum_pos (fun j _ => div_pos zero_lt_one (pow_pos (hlam_pos j) (k - 1))) ?_
      exact Finset.univ_nonempty_iff.mpr ⟨⟨0, h0n⟩⟩
    have hak0 : a k = 0 := (mul_eq_zero.mp hsum_zero).resolve_right hd_pos.ne'
    exact (div_eq_zero_iff.mp hak0).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  simpa only [one_mul] using
    analytic_eq_one_add_mul_of_iteratedDeriv_eq_zero hp.analyticAt hψ0 1 hderiv1 hhigher

end Papers.arxiv_2012_08498
