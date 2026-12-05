module
/- Source paper attribution (adapted work):
   Author: Yilmaz Simsek.
   Title: "Construction of a generalization of the Leibnitz numbers and their properties".
   Source: arXiv:2011.13701v1, https://arxiv.org/abs/2011.13701v1
   (Adv. Stud. Contemp. Math. (Kyungshang), Vol. 31, No. 1, 2021).
   Copyright © 2020 Yilmaz Simsek.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified from
   the mathematical statements and proofs of the source paper.
   Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
   original author or licensor. -/

public import PaperLib.NumberTheory.Padics.VolkenbornMahler
public import Papers.arxiv_2011_13701.Defs

import TauCeti.NumberTheory.Padics.MahlerBasis.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Volkenborn Integral Representations of the Leibnitz Numbers

This module formalizes Section 5 of Yilmaz Simsek, *Construction of a generalization of the
Leibnitz numbers and their properties* (`arXiv:2011.13701v1`), developing $p$-adic Volkenborn
integral representations and combinatorial double-sum identities for the Leibnitz numbers
$\boldsymbol{l}(n, k)$ and polynomials $L_n(t)$.

## Main declarations

- **Mahler-coefficient Volkenborn integral formula**:
  `hasSum_volkenbornIntegral_mahlerEquiv_symm_of_space`,
  `volkenbornIntegral_mahlerEquiv_symm_of_space`,
  `hasSum_volkenbornIntegral_tsum_mahler`, `volkenbornIntegral_tsum_mahler`,
  `volkenbornIntegral_mahlerEquiv_symm_padic`.
- **Combinatorial double-sum identities**:
  `leibnizNumber_eq_sum_choose_factorial_div`, `sum_leibnizNumber_mul_pow_eq_double_sum`,
  `sum_leibnizNumber_mul_pow_eq_double_sum_field`, `sum_leibnizNumber_eq_double_sum`,
  `sum_leibnizNumber_eq_double_sum_rat`.
- **Falling-factorial moment and Volkenborn polynomial representation**:
  `volkenbornIntegral_descPochhammer_mul_eq`,
  `sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul`,
  `sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul_padic`,
  `sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul_padicComplex`.
- **Volkenborn generating function of $(1 - u)^x (1 - t u)^x$**:
  `leibnizVolkenbornIntegrand`, `leibnizVolkenbornIntegrand_def`,
  `leibnizVolkenbornIntegrand_zero_left`, `leibnizVolkenbornIntegrand_zero_arg`,
  `leibnizVolkenbornIntegrand_natCast`,
  `leibnizVolkenbornIntegrand_eq_mahlerBinomialPow`,
  `contDiffOne_leibnizVolkenbornIntegrand`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_shift_one`,
  `mul_volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog_div`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_log_div`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_add_log_div`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_padicInt_eq_log_div`,
  `degLog_add_add_mul`,
  `mul_volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog_add`,
  `hasSum_leibnizPolyEval_volkenbornIntegral`,
  `tsum_leibnizPolyEval_volkenbornIntegral`, `padic_mul_tsum_leibnizPolyEval_mul_pow`.
- **Concrete $p$-adic non-vacuity and sharpness witnesses**:
  `volkenbornIntegral_leibnizVolkenbornIntegrand_padic_three`,
  `contDiffOne_leibnizVolkenbornIntegrand_padicComplex_three`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_padic_two`,
  `sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul_padic_three_two`,
  `printed_leibnizVolkenbornIntegrand_shift_counterexample`.

## Source correspondence

- Equations (26)–(27):
  `hasSum_volkenbornIntegral_mahlerEquiv_symm_of_space`,
  `volkenbornIntegral_mahlerEquiv_symm_of_space`,
  `hasSum_volkenbornIntegral_tsum_mahler`, `volkenbornIntegral_tsum_mahler`,
  `volkenbornIntegral_mahlerEquiv_symm_padic`.
- Equation (28): `leibnizVolkenbornIntegrand`,
  `contDiffOne_leibnizVolkenbornIntegrand`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_shift_one`,
  `mul_volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog_div`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_log_div`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_add_log_div`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_padicInt_eq_log_div`,
  `hasSum_leibnizPolyEval_volkenbornIntegral`,
  `printed_leibnizVolkenbornIntegrand_shift_counterexample`.
- Theorem 5.1 (Equation (29)): `volkenbornIntegral_descPochhammer_mul_eq`,
  `sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul`,
  `sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul_padic`,
  `sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul_padicComplex`.
- Theorem 5.2 (Equation (30)): `leibnizNumber_eq_sum_choose_factorial_div`,
  `sum_leibnizNumber_mul_pow_eq_double_sum`, `sum_leibnizNumber_mul_pow_eq_double_sum_field`.
- Corollary 5.3 (Equation (31)): `sum_leibnizNumber_eq_double_sum`,
  `sum_leibnizNumber_eq_double_sum_rat`.

## Formalization notes

Formalization notes on Section 5 (see also `README.md`):
- In Equation (28), the source defines $f(x, u; t) = (1 - u)^x (1 - t u)^x$ for $u, x \in
  \mathbb{Z}_p$ and writes the translation identity $\int_{\mathbb{Z}_p} f(x + 1) d\mu_1(x) =
  \int_{\mathbb{Z}_p} f(x) d\mu_1(x) + f'(k)$ (with $k$ in place of $0$). Over any complete
  ultrametric extension $K / \mathbb{Q}_p$ (including $\mathbb{Q}_p$ and $\mathbb{C}_p$), the
  binomial series $(1 - u)^x$ and $(1 - t u)^x$ require $\lVert u \rVert < 1$ and
  $\lVert t u \rVert < 1$ (stronger than $u \in \mathbb{Z}_p$), the translation jump is $f'(0)$,
  and division by $(1 - u)(1 - t u) - 1$ requires $(1 - u)(1 - t u) \neq 1$; moreover, splitting
  $\log_p((1 - u)(1 - t u)) = \log_p(1 - u) + \log_p(1 - t u)$ on $\mathbb{Q}_p$ (for
  `Padic.padicLogOneAdd`) holds when $-u$ and $-t u$ lie in `Padic.IsLogExpConvergent`, while for
  `Padic.degLog 1` the additive identity holds across $\lVert u \rVert < 1$,
  $\lVert t u \rVert < 1$.
- In Theorem 5.1 (Equation (29)), Theorem 5.2 (Equation (30)), and Corollary 5.3 (Equation (31)),
  the finite polynomial identities hold unconditionally for all $n \in \mathbb{N}$ and all $t$
  (without restriction on $p$ or $t$), once the inner sum in Theorem 5.1 is evaluated via
  `PadicInt.volkenbornIntegral_descPochhammer_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2011_13701

open Filter Topology Finset Polynomial ZeroAtInftyContinuousMap PadicInt PaperLib.PadicInt
open scoped fwdDiff ZeroAtInfty

/-! ### 1. Mahler-coefficient Volkenborn integral formula -/

section MahlerCoeffs

section Space
variable {p : ℕ} [Fact p.Prime]

/-- **`HasSum` Mahler-coefficient Volkenborn integral formula**: for any continuous function
`f = (mahlerEquiv E).symm a` in a complete ultrametric normed `ℚ_[p]`-vector space `E` carrying a
bounded `ℤ_[p]`-module action, if `f ∈ C^1(ℤ_[p], E)` then the alternating series
`∑ (-1)^n (n + 1)⁻¹ • a n` converges to `volkenbornIntegral f`. -/
theorem hasSum_volkenbornIntegral_mahlerEquiv_symm_of_space {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [Module ℤ_[p] E]
    [IsBoundedSMul ℤ_[p] E] (a : C₀(ℕ, E)) (hf : ContDiffOne ((mahlerEquiv (p := p) E).symm a)) :
    HasSum (fun n : ℕ ↦ (-1 : ℚ_[p]) ^ n • (((n + 1 : ℕ) : ℚ_[p])⁻¹ • a n))
      (volkenbornIntegral ((mahlerEquiv (p := p) E).symm a)) :=
  (ContDiffOne.hasSum_volkenbornIntegral_mahler hf).congr_fun fun n ↦ by
    rw [fwdDiff_iter_zero_eq_mahlerEquiv, LinearIsometryEquiv.apply_symm_apply]

/-- **`tsum` Mahler-coefficient Volkenborn integral formula**: for `f = (mahlerEquiv E).symm a` in
`C^1(ℤ_[p], E)`, `volkenbornIntegral f = ∑' n, (-1)^n • ((n + 1)⁻¹ • a n)`. -/
theorem volkenbornIntegral_mahlerEquiv_symm_of_space {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [Module ℤ_[p] E]
    [IsBoundedSMul ℤ_[p] E] (a : C₀(ℕ, E)) (hf : ContDiffOne ((mahlerEquiv (p := p) E).symm a)) :
    volkenbornIntegral ((mahlerEquiv (p := p) E).symm a) =
      ∑' n : ℕ, (-1 : ℚ_[p]) ^ n • (((n + 1 : ℕ) : ℚ_[p])⁻¹ • a n) :=
  (hasSum_volkenbornIntegral_mahlerEquiv_symm_of_space a hf).tsum_eq.symm

/-- Explicit `ℚ_[p]` Mahler-coefficient Volkenborn integral formula for
`f = (mahlerEquiv ℚ_[p]).symm a ∈ C^1(ℤ_[p], ℚ_[p])`. -/
theorem volkenbornIntegral_mahlerEquiv_symm_padic (a : C₀(ℕ, ℚ_[p]))
    (hf : ContDiffOne ((mahlerEquiv (p := p) ℚ_[p]).symm a)) :
    volkenbornIntegral ((mahlerEquiv (p := p) ℚ_[p]).symm a) =
      ∑' n : ℕ, (-1 : ℚ_[p]) ^ n / ((n + 1 : ℕ) : ℚ_[p]) * a n := by
  rw [← (hasSum_volkenbornIntegral_mahlerEquiv_symm_of_space a hf).tsum_eq]
  exact tsum_congr fun n ↦ by rw [smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_assoc]

end Space

section FieldExtension
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **`HasSum` Mahler-series Volkenborn integral formula** over a complete ultrametric normed field
extension `K / ℚ_[p]`: if `a : ℕ → K` tends to `0` and
`x ↦ ∑' n, a n * algebraMap ℚ_[p] K (mahler n x)` belongs to `C^1(ℤ_[p], K)`, then the alternating
series `∑ (-1)^n / (n + 1) * a n` converges to its Volkenborn integral. -/
theorem hasSum_volkenbornIntegral_tsum_mahler {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    (hf : ContDiffOne (fun x : ℤ_[p] ↦
      ∑' n : ℕ, a n * algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]))) :
    HasSum (fun n : ℕ ↦ (-1 : K) ^ n / ((n + 1 : ℕ) : K) * a n)
      (volkenbornIntegral (fun x : ℤ_[p] ↦
        ∑' n : ℕ, a n * algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]))) := by
  let _ : Module ℤ_[p] K := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have _ : IsBoundedSMul ℤ_[p] K := IsBoundedSMul.of_norm_smul_le fun c v ↦ by
    change ‖(algebraMap ℤ_[p] ℚ_[p] c) • v‖ ≤ ‖c‖ * ‖v‖
    rw [norm_smul, PadicInt.algebraMap_apply, PadicInt.norm_coe]
  let c : C₀(ℕ, K) := ⟨⟨a, continuous_of_discreteTopology⟩, by
    change Tendsto a (cocompact ℕ) (𝓝 0); rwa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]⟩
  have hfc : (fun x : ℤ_[p] ↦ ∑' n : ℕ, a n * algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p])) =
      ⇑((mahlerEquiv (p := p) K).symm c) := by
    ext x; rw [mahlerEquiv_symm_apply, mahlerSeries_apply (a := c) ha]
    refine tsum_congr fun n ↦ ?_
    change a n * algebraMap ℚ_[p] K _ = (algebraMap ℤ_[p] ℚ_[p] (mahler n x)) • a n
    rw [PadicInt.algebraMap_apply, Algebra.smul_def, mul_comm]
  refine (ContDiffOne.hasSum_volkenbornIntegral_mahler hf).congr_fun fun n ↦ ?_
  have hcoeff : (fwdDiff 1)^[n] (fun x : ℤ_[p] ↦
      ∑' m : ℕ, a m * algebraMap ℚ_[p] K ((mahler m x : ℤ_[p]) : ℚ_[p])) 0 = a n := by
    rw [hfc, fwdDiff_iter_zero_eq_mahlerEquiv, LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [hcoeff, Algebra.smul_def, Algebra.smul_def, map_pow, map_neg, map_one, map_inv₀,
    map_natCast, div_eq_mul_inv, mul_assoc]

/-- **`tsum` Mahler-series Volkenborn integral formula** over a complete ultrametric normed field
extension `K / ℚ_[p]`: if `a : ℕ → K` tends to `0` and
`f(x) = ∑' n, a n * algebraMap ℚ_[p] K (mahler n x)` belongs to `C^1(ℤ_[p], K)`, then
`volkenbornIntegral f = ∑' n, (-1)^n / (n + 1) * a n`. -/
theorem volkenbornIntegral_tsum_mahler {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    (hf : ContDiffOne (fun x : ℤ_[p] ↦
      ∑' n : ℕ, a n * algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]))) :
    volkenbornIntegral (fun x : ℤ_[p] ↦
      ∑' n : ℕ, a n * algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p])) =
      ∑' n : ℕ, (-1 : K) ^ n / ((n + 1 : ℕ) : K) * a n :=
  (hasSum_volkenbornIntegral_tsum_mahler ha hf).tsum_eq.symm

end FieldExtension

end MahlerCoeffs

/-! ### 2. Combinatorial double-sum identities -/

section CombinatorialDoubleSum

private lemma choose_factorial_ratio_rat {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n - k) :
    (1 / (n.factorial : ℚ)) * (n.choose k : ℚ) * ((n - k).choose j : ℚ) * (k.choose j : ℚ) *
      ((j.factorial : ℚ) * ((n - j).factorial : ℚ)) =
      (k.choose j : ℚ) * ((n - j).choose k : ℚ) := by
  have h1 : (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h2 : ((n - k).choose j : ℚ) * j.factorial * (n - k - j).factorial = (n - k).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h3 : ((n - j).choose k : ℚ) * k.factorial * (n - j - k).factorial = (n - j).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - j)
  have hf (m : ℕ) : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← h3, ← show n - k - j = n - j - k by omega]
  field_simp [hf n, hf k, hf (n - k), hf j, hf (n - k - j)]; rw [← h1, ← h2]; ring
private lemma leibnizNumber_eq_sum_simplified {n k : ℕ} (hk : k ≤ n) :
    leibnizNumber n (n - k) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * ((n - j).choose k : ℚ) /
          ((n - j + 1 : ℕ) : ℚ) := by
  rw [leibnizNumber_symm hk]
  let P : ℚ[X] := ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℚ) ^ j * (k.choose j : ℚ) / ((n - j + 1 : ℕ) : ℚ)) *
      (1 + Polynomial.X) ^ (n - j)
  let Q : ℚ[X] := ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℚ) ^ j * (k.choose j : ℚ) / ((n - j + 1 : ℕ) : ℚ)) *
      (1 + Polynomial.X) ^ (n - j + 1)
  have hQP : Q = (1 + Polynomial.X) * P := by
    simp only [Q, P, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
  have hderiv : Polynomial.derivative Q = (1 + Polynomial.X) ^ (n - k) * Polynomial.X ^ k := by
    have hd : Polynomial.derivative Q = ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : ℚ) ^ j * (k.choose j : ℚ)) * (1 + Polynomial.X) ^ (n - j) := by
      simp only [Q, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        derivative_add, derivative_one, derivative_X, zero_add, mul_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_cancel, ← mul_assoc]; congr 1
      change Polynomial.C _ * Polynomial.C ((n - j + 1 : ℕ) : ℚ) = Polynomial.C _
      rw [← map_mul, div_mul_cancel₀ _ (by positivity)]
    have hfact : ∀ j ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : ℚ) ^ j * (k.choose j : ℚ)) * (1 + Polynomial.X) ^ (n - j) =
        (1 + Polynomial.X) ^ (n - k) *
          ((1 + Polynomial.X) ^ (k - j) * (-1 : ℚ[X]) ^ j * (k.choose j : ℚ[X])) := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n - j = (n - k) + (k - j) by omega, pow_add]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
    rw [hd, Finset.sum_congr rfl hfact, ← Finset.mul_sum]; congr 1
    rw [show Polynomial.X ^ k = ((-1 : ℚ[X]) + (1 + Polynomial.X)) ^ k by
      rw [show (-1 : ℚ[X]) + (1 + Polynomial.X : ℚ[X]) = Polynomial.X by ring], add_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQ_coeff_zero : ∀ m : ℕ, 1 ≤ m → m ≤ k → Q.coeff m = 0 := fun m hm1 hmk ↦ by
    have hc : (Polynomial.derivative Q).coeff (m - 1) = (m : ℚ) * Q.coeff m := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hm1]; push_cast [hm1]; ring
    have hzero : ((1 + Polynomial.X : ℚ[X]) ^ (n - k) * Polynomial.X ^ k).coeff (m - 1) = 0 := by
      rw [mul_comm, Polynomial.coeff_X_pow_mul']; simp [show ¬ (k ≤ m - 1) by omega]
    rw [hderiv, hzero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hQ0 : Q.eval 0 = (-1 : ℚ) ^ k * leibnizNumber n k := by
    rw [leibnizNumber_eq_alternating_sum hk]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X,
      add_zero, one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvk : v ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    rw [show (-1 : ℚ) ^ v = (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k - v) by
      rw [← pow_add, show k + (k - v) = 2 * (k - v) + v by omega, pow_add, pow_mul]; norm_num]; ring
  have hP_coeff : ∀ m : ℕ, m ≤ k → P.coeff m = (-1 : ℚ) ^ m * Q.coeff 0 := fun m hm ↦ by
    induction m with
    | zero => simpa using (congrArg (fun f : ℚ[X] ↦ f.coeff 0) hQP).symm
    | succ m ih =>
      have hc := congrArg (fun f : ℚ[X] ↦ f.coeff (m + 1)) hQP
      rw [hQ_coeff_zero (m + 1) m.succ_pos hm, add_mul, one_mul, coeff_add, coeff_X_mul,
        ih (Nat.le_of_succ_le hm)] at hc
      rw [pow_succ]; linarith
  have hPk := hP_coeff k le_rfl
  rw [Polynomial.coeff_zero_eq_eval_zero, hQ0] at hPk
  have hPk_rhs : P.coeff k = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ j * (k.choose j : ℚ) * ((n - j).choose k : ℚ) / ((n - j + 1 : ℕ) : ℚ) := by
    simp only [P, finsetSum_coeff, coeff_C_mul, add_comm 1 Polynomial.X, coeff_X_add_one_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hPk_rhs, hPk, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Binomial-factorial expansion of reflected Leibnitz numbers: for all `k ≤ n`,
$\boldsymbol{l}(n, n - k) = \frac{1}{n!} \sum_{j=0}^{n - k} (-1)^j \binom{n}{k} \binom{n - k}{j}
\binom{k}{j} \frac{j! (n - j)!}{n - j + 1}$ in $\mathbb{Q}$. -/
theorem leibnizNumber_eq_sum_choose_factorial_div {n k : ℕ} (hk : k ≤ n) :
    leibnizNumber n (n - k) =
      1 / (n.factorial : ℚ) * ∑ j ∈ Finset.range (n - k + 1),
          (-1 : ℚ) ^ j * (n.choose k : ℚ) * ((n - k).choose j : ℚ) * (k.choose j : ℚ) *
            ((j.factorial : ℚ) * ((n - j).factorial : ℚ) / ((n - j + 1 : ℕ) : ℚ)) := by
  rw [leibnizNumber_eq_sum_simplified hk, Finset.mul_sum,
    ← Finset.sum_subset (s₁ := Finset.range (min k (n - k) + 1))
      (Finset.range_subset_range.mpr (by omega)) fun j hj1 hj2 ↦ by
        rw [Finset.mem_range] at hj1 hj2
        rw [Nat.choose_eq_zero_of_lt (by omega : n - j < k), Nat.cast_zero, mul_zero, zero_div]]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.range (min k (n - k) + 1))
      (Finset.range_subset_range.mpr (by omega)) fun j hj1 hj2 ↦ by
        rw [Finset.mem_range] at hj1 hj2; simp [Nat.choose_eq_zero_of_lt (by omega : k < j)]]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ min k (n - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  linear_combination (-1 : ℚ) ^ j / ((n - j + 1 : ℕ) : ℚ) *
    choose_factorial_ratio_rat hk (hj_le.trans (min_le_right _ _))

/-- Combinatorial double-sum representation of the Leibnitz polynomial sum over any commutative
$\mathbb{Q}$-algebra ring $R$:
$\sum_{k=0}^n \boldsymbol{l}(n, k) t^k = \frac{1}{n!} \sum_{k=0}^n \sum_{j=0}^{n - k} (-1)^j
\binom{n}{k} \binom{n - k}{j} \binom{k}{j} \frac{j! (n - j)!}{n - j + 1} t^{n - k}$. -/
theorem sum_leibnizNumber_mul_pow_eq_double_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (t : R) :
    ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (leibnizNumber n k) * t ^ k =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
          (-1 : R) ^ j * (n.choose k : R) * ((n - k).choose j : R) * (k.choose j : R) *
            algebraMap ℚ R (((j.factorial : ℚ) * ((n - j).factorial : ℚ)) /
              ((n - j + 1 : ℕ) : ℚ)) * t ^ (n - k) := by
  rw [← Finset.sum_range_reflect (fun k ↦ algebraMap ℚ R (leibnizNumber n k) * t ^ k) (n + 1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega]
  have hcomb := congrArg (algebraMap ℚ R) (leibnizNumber_eq_sum_choose_factorial_div hkn)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] at hcomb
  rw [hcomb, mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]

/-- Combinatorial double-sum representation of $\sum_{k=0}^n \boldsymbol{l}(n, k) t^k$ over any
characteristic-zero field $K$. -/
theorem sum_leibnizNumber_mul_pow_eq_double_sum_field {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (t : K) :
    ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k =
      1 / (n.factorial : K) * ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
          (-1 : K) ^ j * (n.choose k : K) * ((n - k).choose j : K) * (k.choose j : K) *
            ((j.factorial : K) * ((n - j).factorial : K) / ((n - j + 1 : ℕ) : K)) *
              t ^ (n - k) := by
  simpa only [eq_ratCast, map_div₀, map_one, map_mul, map_natCast, map_add] using
    sum_leibnizNumber_mul_pow_eq_double_sum (R := K) n t

/-- Combinatorial double-sum identity for the Leibnitz row sum over any characteristic-zero
field $K$: $\sum_{k=0}^n \boldsymbol{l}(n, k) = \frac{1}{n!} \sum_{k=0}^n \sum_{j=0}^{n - k}
(-1)^j \binom{n}{k} \binom{n - k}{j} \binom{k}{j} \frac{j! (n - j)!}{n - j + 1}$. -/
theorem sum_leibnizNumber_eq_double_sum {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) =
      1 / (n.factorial : K) * ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
          (-1 : K) ^ j * (n.choose k : K) * ((n - k).choose j : K) * (k.choose j : K) *
            ((j.factorial : K) * ((n - j).factorial : K) / ((n - j + 1 : ℕ) : K)) := by
  simpa only [one_pow, mul_one] using sum_leibnizNumber_mul_pow_eq_double_sum_field (K := K) n 1

/-- Rational specialization of `sum_leibnizNumber_eq_double_sum`. -/
theorem sum_leibnizNumber_eq_double_sum_rat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), leibnizNumber n k =
      1 / (n.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
          (-1 : ℚ) ^ j * (n.choose k : ℚ) * ((n - k).choose j : ℚ) * (k.choose j : ℚ) *
            ((j.factorial : ℚ) * ((n - j).factorial : ℚ) / ((n - j + 1 : ℕ) : ℚ)) := by
  simpa using sum_leibnizNumber_eq_double_sum (K := ℚ) n

end CombinatorialDoubleSum

/-! ### 3. Falling-factorial Volkenborn moments and polynomial representation -/

section FallingFactorialIdentity

/-- Falling-factorial product Volkenborn moment formula for all $n, m \in \mathbb{N}$ over any
normed field extension $K / \mathbb{Q}_p$: $\int_{\mathbb{Z}_p} x_{(n)} x_{(m)}\,d\mu_1(x) =
\sum_{k=0}^m (-1)^{m + n - k} \binom{n}{k} \binom{m}{k} \frac{k!(n + m - k)!}{n + m - k + 1}$. -/
theorem volkenbornIntegral_descPochhammer_mul_eq {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (n m : ℕ) :
    volkenbornIntegral (fun x : ℤ_[p] ↦
      (descPochhammer K n).eval (algebraMap ℚ_[p] K (x : ℚ_[p])) *
        (descPochhammer K m).eval (algebraMap ℚ_[p] K (x : ℚ_[p]))) =
      ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ (m + n - k) * (n.choose k : K) * (m.choose k : K) *
        ((k.factorial : K) * ((n + m - k).factorial : K) / ((n + m - k + 1 : ℕ) : K)) :=
  volkenbornIntegral_descPochhammer_mul (p := p) (K := K) n m

/-- Falling-factorial Volkenborn representation of the Leibnitz polynomial sum over any normed
field extension $K / \mathbb{Q}_p$ and every prime $p$:
$\frac{(-1)^n}{n!} \sum_{k=0}^n \binom{n}{k} t^{n - k} \int_{\mathbb{Z}_p} x_{(k)} x_{(n - k)}
\, d\mu_1(x) = \sum_{k=0}^n \boldsymbol{l}(n, k) t^k$. -/
theorem sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul {p : ℕ} [Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℕ) (t : K) :
    (-1 : K) ^ n / (n.factorial : K) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * t ^ (n - k) *
          volkenbornIntegral (fun x : ℤ_[p] ↦
            (descPochhammer K k).eval (algebraMap ℚ_[p] K (x : ℚ_[p])) *
              (descPochhammer K (n - k)).eval (algebraMap ℚ_[p] K (x : ℚ_[p]))) =
      ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rw [sum_leibnizNumber_mul_pow_eq_double_sum_field (K := K) n t, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [volkenbornIntegral_descPochhammer_mul (p := p) (K := K) k (n - k),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hnk : n - k + k = n := Nat.sub_add_cancel hkn
  have hsign : (-1 : K) ^ n * (-1 : K) ^ (n - j) = (-1 : K) ^ j := by
    rw [← pow_add, show n + (n - j) = 2 * (n - j) + j by omega, pow_add, pow_mul]; norm_num
  rw [add_comm k (n - k), hnk, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (n.choose k : K) * ((n - k).choose j : K) * (k.choose j : K) *
    ((j.factorial : K) * ((n - j).factorial : K) * (((n - j + 1 : ℕ) : K)⁻¹)) *
    (n.factorial : K)⁻¹ * t ^ (n - k) * hsign

/-- Specialization of `sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul` to
$\mathbb{Q}_p$. -/
theorem sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul_padic {p : ℕ} [Fact p.Prime]
    (n : ℕ) (t : ℚ_[p]) :
    (-1 : ℚ_[p]) ^ n / (n.factorial : ℚ_[p]) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ_[p]) * t ^ (n - k) *
          volkenbornIntegral (fun x : ℤ_[p] ↦ (descPochhammer ℚ_[p] k).eval (x : ℚ_[p]) *
              (descPochhammer ℚ_[p] (n - k)).eval (x : ℚ_[p])) =
      ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℚ_[p]) * t ^ k := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
    sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul (p := p) (K := ℚ_[p]) n t

/-- Specialization of `sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul` to
$\mathbb{C}_p$. -/
theorem sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul_padicComplex {p : ℕ}
    [Fact p.Prime] (n : ℕ) (t : ℂ_[p]) :
    (-1 : ℂ_[p]) ^ n / (n.factorial : ℂ_[p]) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ_[p]) * t ^ (n - k) *
          volkenbornIntegral (fun x : ℤ_[p] ↦
            (descPochhammer ℂ_[p] k).eval (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) *
              (descPochhammer ℂ_[p] (n - k)).eval (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]))) =
      ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℂ_[p]) * t ^ k :=
  sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul (p := p) (K := ℂ_[p]) n t

end FallingFactorialIdentity

/-! ### 4. Volkenborn generating function of $(1 - u)^x (1 - t u)^x$ -/

section LeibnizGeneratingVolkenborn

private lemma combined_base_eq {R : Type*} [CommRing R] (u t : R) :
    (-u) + (-(t * u)) + (-u) * (-(t * u)) = (1 - u) * (1 - t * u) - 1 := by ring
private lemma neg_pow_mul_neg_mul_pow {R : Type*} [CommRing R] (u t : R) {n k : ℕ} (hkn : k ≤ n) :
    (-u) ^ k * (-(t * u)) ^ (n - k) = (-1 : R) ^ n * u ^ n * t ^ (n - k) := by
  rw [neg_eq_neg_one_mul u, neg_eq_neg_one_mul (t * u), mul_pow, mul_pow, mul_pow,
    show (-1 : R) ^ k * u ^ k * ((-1 : R) ^ (n - k) * (t ^ (n - k) * u ^ (n - k))) =
      ((-1 : R) ^ k * (-1 : R) ^ (n - k)) * (u ^ k * u ^ (n - k)) * t ^ (n - k) by ring,
    ← pow_add, ← pow_add, Nat.add_sub_cancel' hkn]
private lemma norm_combined_base_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {u t : K} (hu : ‖u‖ < 1) (htu : ‖t * u‖ < 1) : ‖(1 - u) * (1 - t * u) - 1‖ < 1 := by
  rw [← combined_base_eq]; exact norm_add_add_mul_lt_one (by rwa [norm_neg]) (by rwa [norm_neg])

section DefAndBasic
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- The $p$-adic integrand $f(x, u; t) = (1 - u)^x (1 - t u)^x$ realized via Mahler binomial
exponentials `mahlerBinomialPow (-u) x * mahlerBinomialPow (-(t * u)) x` on $\mathbb{Z}_p$
with values in a normed field extension $K / \mathbb{Q}_p$. -/
noncomputable def leibnizVolkenbornIntegrand (u t : K) (x : ℤ_[p]) : K :=
  mahlerBinomialPow (-u) x * mahlerBinomialPow (-(t * u)) x

/-- Unfolding identity for `leibnizVolkenbornIntegrand`. -/
theorem leibnizVolkenbornIntegrand_def (u t : K) (x : ℤ_[p]) :
    leibnizVolkenbornIntegrand (p := p) u t x =
      mahlerBinomialPow (-u) x * mahlerBinomialPow (-(t * u)) x := rfl

@[simp, grind =] theorem leibnizVolkenbornIntegrand_zero_left (t : K) (x : ℤ_[p]) :
    leibnizVolkenbornIntegrand (p := p) (0 : K) t x = 1 := by simp [leibnizVolkenbornIntegrand_def]
@[simp, grind =] theorem leibnizVolkenbornIntegrand_zero_arg (u t : K) :
    leibnizVolkenbornIntegrand (p := p) u t (0 : ℤ_[p]) = 1 := by
  simp [leibnizVolkenbornIntegrand_def]
@[simp, grind =] theorem leibnizVolkenbornIntegrand_natCast (u t : K) (m : ℕ) :
    leibnizVolkenbornIntegrand (p := p) u t (m : ℤ_[p]) = (1 - u) ^ m * (1 - t * u) ^ m := by
  simp [leibnizVolkenbornIntegrand_def, sub_eq_add_neg]

private lemma continuous_coe_mahler (m : ℕ) :
    Continuous (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K ((mahler m z : ℤ_[p]) : ℚ_[p])) :=
  (continuous_algebraMap ℚ_[p] K).comp
    (PadicInt.isEmbedding_coe_ringHom.continuous.comp (mahler m).continuous)
private noncomputable def leibnizTermFun (u t : K) (n : ℕ) (x : ℤ_[p]) : K :=
  (-1 : K) ^ n * u ^ n * ∑ k ∈ Finset.range (n + 1),
    algebraMap ℚ_[p] K ((mahler k x * mahler (n - k) x : ℤ_[p]) : ℚ_[p]) * t ^ (n - k)
private noncomputable def mahlerQuotient (k : ℕ) : C(ℤ_[p] × ℤ_[p], K) :=
  ⟨fun q ↦ ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : K)⁻¹ *
      algebraMap ℚ_[p] K (((mahler i (q.1 - q.2 - 1) * mahler (k - (i + 1)) q.2 : ℤ_[p]) : ℚ_[p])),
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul <|
      (continuous_algebraMap ℚ_[p] K).comp <| PadicInt.isEmbedding_coe_ringHom.continuous.comp <|
        ((mahler i).continuous.comp ((continuous_fst.sub continuous_snd).sub continuous_const)).mul
          ((mahler (k - (i + 1))).continuous.comp continuous_snd)⟩
private lemma mahler_sub_eq (k : ℕ) (x y : ℤ_[p]) :
    algebraMap ℚ_[p] K ((mahler k x : ℤ_[p]) : ℚ_[p]) -
        algebraMap ℚ_[p] K ((mahler k y : ℤ_[p]) : ℚ_[p]) =
      ((x - y : ℤ_[p]) : ℚ_[p]) • mahlerQuotient (p := p) (K := K) k (x, y) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hvand : mahler k x - mahler k y =
      ∑ i ∈ Finset.range k, mahler (i + 1) (x - y) * mahler (k - (i + 1)) y := by
    have hadd := Ring.add_choose_eq k (Commute.all (x - y) y)
    rw [sub_add_cancel, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at hadd
    simp only [Nat.sub_zero, Ring.choose_zero_right, one_mul, ← mahler_apply] at hadd
    exact sub_eq_of_eq_add hadd
  rw [← map_sub, ← PadicInt.coe_sub, hvand, PadicInt.coe_sum, map_sum, Algebra.smul_def]
  change ∑ i ∈ Finset.range k, _ = algebraMap ℚ_[p] K _ * ∑ i ∈ Finset.range k, _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have habs := congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K (z : ℚ_[p]))
    (mul_mahler_succ i (x - y))
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast, map_mul, map_natCast] at habs
  have hi0 : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr i.succ_ne_zero
  have hm_eq : algebraMap ℚ_[p] K ((mahler (i + 1) (x - y) : ℤ_[p]) : ℚ_[p]) =
      algebraMap ℚ_[p] K ((x - y : ℤ_[p]) : ℚ_[p]) *
        (((i + 1 : ℕ) : K)⁻¹ * algebraMap ℚ_[p] K ((mahler i (x - y - 1) : ℤ_[p]) : ℚ_[p])) :=
    mul_left_cancel₀ hi0 (by rw [habs]; field_simp [hi0])
  rw [PadicInt.coe_mul, map_mul, PadicInt.coe_mul, map_mul, hm_eq]; ring
private noncomputable def leibnizTermQuotient (u t : K) (n : ℕ) : C(ℤ_[p] × ℤ_[p], K) :=
  ⟨fun q ↦ ∑ k ∈ Finset.range (n + 1), ((-u) ^ k * (-(t * u)) ^ (n - k)) *
      (mahlerQuotient (p := p) (K := K) k q *
          algebraMap ℚ_[p] K ((mahler (n - k) q.1 : ℤ_[p]) : ℚ_[p]) +
        algebraMap ℚ_[p] K ((mahler k q.2 : ℤ_[p]) : ℚ_[p]) *
          mahlerQuotient (p := p) (K := K) (n - k) q),
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul <|
      ((mahlerQuotient (p := p) (K := K) k).continuous.mul
          ((continuous_coe_mahler (n - k)).comp continuous_fst)).add
        (((continuous_coe_mahler k).comp continuous_snd).mul
          (mahlerQuotient (p := p) (K := K) (n - k)).continuous)⟩
private lemma leibnizTermFun_sub_eq (u t : K) (n : ℕ) (x y : ℤ_[p]) :
    leibnizTermFun (p := p) u t n x - leibnizTermFun (p := p) u t n y =
      ((x - y : ℤ_[p]) : ℚ_[p]) • leibnizTermQuotient (p := p) u t n (x, y) := by
  have hterm (z : ℤ_[p]) : leibnizTermFun (p := p) u t n z =
      ∑ k ∈ Finset.range (n + 1), ((-u) ^ k * (-(t * u)) ^ (n - k)) *
        (algebraMap ℚ_[p] K ((mahler k z : ℤ_[p]) : ℚ_[p]) *
          algebraMap ℚ_[p] K ((mahler (n - k) z : ℤ_[p]) : ℚ_[p])) := by
    rw [leibnizTermFun, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [PadicInt.coe_mul, map_mul,
      neg_pow_mul_neg_mul_pow u t (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
  rw [hterm x, hterm y, ← Finset.sum_sub_distrib]
  change ∑ k ∈ Finset.range (n + 1), _ = ((x - y : ℤ_[p]) : ℚ_[p]) • ∑ k ∈ Finset.range (n + 1), _
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  set ax := algebraMap ℚ_[p] K ((mahler k x : ℤ_[p]) : ℚ_[p])
  set bx := algebraMap ℚ_[p] K ((mahler (n - k) x : ℤ_[p]) : ℚ_[p])
  set ay := algebraMap ℚ_[p] K ((mahler k y : ℤ_[p]) : ℚ_[p])
  set by_ := algebraMap ℚ_[p] K ((mahler (n - k) y : ℤ_[p]) : ℚ_[p])
  rw [← mul_sub, Algebra.smul_def, show ax * bx - ay * by_ = (ax - ay) * bx + ay * (bx - by_) by
    ring, mahler_sub_eq (p := p) (K := K) k x y, mahler_sub_eq (p := p) (K := K) (n - k) x y,
    Algebra.smul_def, Algebra.smul_def]; ring
private lemma leibnizTermFun_eq_sum_descPochhammer (u t : K) (n : ℕ) (x : ℤ_[p]) :
    leibnizTermFun (p := p) u t n x =
      ((-1 : K) ^ n / (n.factorial : K) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * t ^ (n - k) *
          ((descPochhammer K k).eval (algebraMap ℚ_[p] K (x : ℚ_[p])) *
            (descPochhammer K (n - k)).eval (algebraMap ℚ_[p] K (x : ℚ_[p])))) * u ^ n := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rw [leibnizTermFun, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpoch (m : ℕ) : (m.factorial : K) * algebraMap ℚ_[p] K ((mahler m x : ℤ_[p]) : ℚ_[p]) =
      (descPochhammer K m).eval (algebraMap ℚ_[p] K (x : ℚ_[p])) := by
    have hfac := DFunLike.congr_fun (TauCeti.factorial_smul_mahler (p := p) m) x
    change m.factorial • mahler m x = (descPochhammer ℤ_[p] m).eval x at hfac
    have hc := congrArg (TauCeti.padicIntAlgebraMap p K) hfac
    rw [nsmul_eq_mul, map_mul, map_natCast, ← Polynomial.eval_map_apply, descPochhammer_map] at hc
    simpa only [TauCeti.padicIntAlgebraMap_apply] using hc
  have hch : (n.choose k : K) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hf (m : ℕ) : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [PadicInt.coe_mul, map_mul, ← hpoch k, ← hpoch (n - k)]
  field_simp [hf n, hf k, hf (n - k)]; rw [← hch]; ring
end DefAndBasic

section UltrametricBounds
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [hK : NormedAlgebra ℚ_[p] K]
include hp hK in
private lemma norm_mahlerQuotient_le (k : ℕ) (q : ℤ_[p] × ℤ_[p]) :
    ‖mahlerQuotient (p := p) (K := K) k q‖ ≤ k := by
  change ‖∑ i ∈ Finset.range k, _‖ ≤ _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg k.cast_nonneg fun i hi ↦ ?_
  rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
  refine (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
  rw [norm_inv, TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_natCast_eq_zpow i.succ_ne_zero, zpow_neg, inv_inv, zpow_natCast]
  have hdvd : p ^ padicValNat p (i + 1) ≤ i + 1 := Nat.le_of_dvd i.succ_pos
    (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (i + 1))
  exact_mod_cast hdvd.trans (Finset.mem_range.mp hi)
include hp in
private lemma norm_leibnizTermQuotient_le (u t : K) (n : ℕ) :
    ‖leibnizTermQuotient (p := p) u t n‖ ≤ (n : ℝ) * (max ‖u‖ ‖t * u‖) ^ n := by
  set r : ℝ := max ‖u‖ ‖t * u‖
  have hr : 0 ≤ r := le_max_of_le_left (norm_nonneg u)
  refine (ContinuousMap.norm_le _ (mul_nonneg n.cast_nonneg (pow_nonneg hr n))).mpr fun q ↦ ?_
  change ‖∑ k ∈ Finset.range (n + 1), _‖ ≤ _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg n.cast_nonneg (pow_nonneg hr n)) fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [norm_mul, mul_comm (n : ℝ)]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (pow_nonneg hr n)
  · rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_neg]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖u‖ ‖t * u‖) k)
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖u‖ ‖t * u‖) (n - k))
      (by positivity) (by positivity)).trans_eq (by rw [← pow_add, Nat.add_sub_cancel' hkn])
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
      exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        ((norm_mahlerQuotient_le (p := p) (K := K) k q).trans (Nat.cast_le.mpr hkn))
    · rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        ((norm_mahlerQuotient_le (p := p) (K := K) (n - k) q).trans
          (Nat.cast_le.mpr (Nat.sub_le n k)))

end UltrametricBounds

section AnalyticAndIntegral
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Multiplicative collapse of the integrand:
`(1 - u)^x (1 - t u)^x = ((1 - u)(1 - t u))^x` on `ℤ_[p]` whenever `‖u‖ < 1` and `‖t * u‖ < 1`. -/
theorem leibnizVolkenbornIntegrand_eq_mahlerBinomialPow {u t : K} (hu : ‖u‖ < 1)
    (htu : ‖t * u‖ < 1) (x : ℤ_[p]) :
    leibnizVolkenbornIntegrand (p := p) u t x =
      mahlerBinomialPow ((1 - u) * (1 - t * u) - 1) x := by
  rw [leibnizVolkenbornIntegrand_def,
    mahlerBinomialPow_mul_right (by rwa [norm_neg]) (by rwa [norm_neg]) x, combined_base_eq]

private lemma leibnizVolkenbornIntegrand_eq_fn {u t : K} (hu : ‖u‖ < 1) (htu : ‖t * u‖ < 1) :
    leibnizVolkenbornIntegrand (p := p) u t =
      mahlerBinomialPow ((1 - u) * (1 - t * u) - 1) := by
  ext x; exact leibnizVolkenbornIntegrand_eq_mahlerBinomialPow hu htu x

/-- Strict $C^1$ regularity $f(\cdot, u; t) \in C^1(\mathbb{Z}_p, K)$ whenever $\lVert u \rVert < 1$
and $\lVert t u \rVert < 1$. -/
theorem contDiffOne_leibnizVolkenbornIntegrand {u t : K} (hu : ‖u‖ < 1) (htu : ‖t * u‖ < 1) :
    ContDiffOne (leibnizVolkenbornIntegrand (p := p) u t) := by
  rw [leibnizVolkenbornIntegrand_eq_fn hu htu]
  exact contDiffOne_mahlerBinomialPow (norm_combined_base_lt_one hu htu)

/-- Translation identity for the integrand:
$\int_{\mathbb{Z}_p} f(x + 1, u; t) d\mu_1(x) = \int_{\mathbb{Z}_p} f(x, u; t) d\mu_1(x) +
\mathrm{degLog}_1((1 - u)(1 - t u) - 1)$. -/
theorem volkenbornIntegral_leibnizVolkenbornIntegrand_shift_one {u t : K} (hu : ‖u‖ < 1)
    (htu : ‖t * u‖ < 1) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ leibnizVolkenbornIntegrand (p := p) u t (x + 1)) =
      volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) u t) +
        Padic.degLog (1 : K) ((1 - u) * (1 - t * u) - 1) := by
  rw [(contDiffOne_leibnizVolkenbornIntegrand (p := p) hu htu).volkenbornIntegral_shift_one,
    leibnizVolkenbornIntegrand_eq_fn hu htu,
    padicDeriv_mahlerBinomialPow (norm_combined_base_lt_one hu htu) 0,
    mahlerBinomialPow_zero_right, mul_one]

/-- Cleared-denominator Volkenborn integral identity:
$((1 - u)(1 - t u) - 1) \int_{\mathbb{Z}_p} (1 - u)^x (1 - t u)^x d\mu_1(x) =
\mathrm{degLog}_1((1 - u)(1 - t u) - 1)$ whenever $\lVert u \rVert < 1$ and
$\lVert t u \rVert < 1$. -/
theorem mul_volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog {u t : K} (hu : ‖u‖ < 1)
    (htu : ‖t * u‖ < 1) :
    ((1 - u) * (1 - t * u) - 1) * volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) u t) =
      Padic.degLog (1 : K) ((1 - u) * (1 - t * u) - 1) := by
  rw [leibnizVolkenbornIntegrand_eq_fn hu htu, mul_comm]
  exact volkenbornIntegral_mahlerBinomialPow_mul_eq_degLog (norm_combined_base_lt_one hu htu)

/-- Closed-form Volkenborn integral of $(1 - u)^x (1 - t u)^x$ over any complete ultrametric
normed field extension $K / \mathbb{Q}_p$:
$\int_{\mathbb{Z}_p} (1 - u)^x (1 - t u)^x d\mu_1(x) =
\frac{\mathrm{degLog}_1((1 - u)(1 - t u) - 1)}{(1 - u)(1 - t u) - 1}$
whenever $\lVert u \rVert < 1$, $\lVert t u \rVert < 1$, and $(1 - u)(1 - t u) \neq 1$. -/
theorem volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog_div {u t : K} (hu : ‖u‖ < 1)
    (htu : ‖t * u‖ < 1) (hden : (1 - u) * (1 - t * u) ≠ 1) :
    volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) u t) =
      Padic.degLog (1 : K) ((1 - u) * (1 - t * u) - 1) / ((1 - u) * (1 - t * u) - 1) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hden)
    (by rw [mul_comm]; exact mul_volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog hu htu)

end AnalyticAndIntegral

section PadicSpecializations
variable {p : ℕ} [Fact p.Prime]

/-- Closed-form Volkenborn integral of $(1 - u)^x (1 - t u)^x$ over $\mathbb{Q}_p$:
$\int_{\mathbb{Z}_p} (1 - u)^x (1 - t u)^x d\mu_1(x) =
\frac{\log_p((1 - u)(1 - t u))}{(1 - u)(1 - t u) - 1}$
whenever $\lVert u \rVert < 1$, $\lVert t u \rVert < 1$, and $(1 - u)(1 - t u) \neq 1$. -/
theorem volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_log_div {u t : ℚ_[p]}
    (hu : ‖u‖ < 1) (htu : ‖t * u‖ < 1) (hden : (1 - u) * (1 - t * u) ≠ 1) :
    volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) u t) =
      Padic.padicLogOneAdd ((1 - u) * (1 - t * u) - 1) / ((1 - u) * (1 - t * u) - 1) := by
  rw [volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog_div hu htu hden]
  have hlog := Padic.mul_degLog_eq_padicLogOneAdd (lam := (1 : ℚ_[p]))
    (t := (1 - u) * (1 - t * u) - 1) (by simpa using norm_combined_base_lt_one hu htu)
  simpa only [one_mul] using congrArg (· / ((1 - u) * (1 - t * u) - 1)) hlog

/-- Split logarithmic form of the Volkenborn integral of $(1 - u)^x (1 - t u)^x$ on $\mathbb{Q}_p$
when `-u` and `-(t * u)` lie in `Padic.IsLogExpConvergent` and `(1 - u) * (1 - t * u) ≠ 1`. -/
theorem volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_add_log_div {u t : ℚ_[p]}
    (hu : Padic.IsLogExpConvergent (-u)) (htu : Padic.IsLogExpConvergent (-(t * u)))
    (hden : (1 - u) * (1 - t * u) ≠ 1) :
    volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) u t) =
      (Padic.padicLogOneAdd (-u) + Padic.padicLogOneAdd (-(t * u))) /
        ((1 - u) * (1 - t * u) - 1) := by
  rw [volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_log_div
      (by simpa only [norm_neg] using hu.norm_lt_one)
      (by simpa only [norm_neg] using htu.norm_lt_one) hden,
    ← combined_base_eq, Padic.padicLogOneAdd_add_mul hu htu]

/-- Closed-form Volkenborn integral of $(1 - u)^x (1 - t u)^x$ for $p$-adic integers
$u, t \in \mathbb{Z}_p$ satisfying $\lVert u \rVert_p < 1$ and $(1 - u)(1 - t u) \neq 1$. -/
theorem volkenbornIntegral_leibnizVolkenbornIntegrand_padicInt_eq_log_div {u t : ℤ_[p]}
    (hu : ‖(u : ℚ_[p])‖ < 1)
    (hden : (1 - (u : ℚ_[p])) * (1 - (t : ℚ_[p]) * (u : ℚ_[p])) ≠ 1) :
    volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) (u : ℚ_[p]) (t : ℚ_[p])) =
      Padic.padicLogOneAdd ((1 - (u : ℚ_[p])) * (1 - (t : ℚ_[p]) * (u : ℚ_[p])) - 1) /
        ((1 - (u : ℚ_[p])) * (1 - (t : ℚ_[p]) * (u : ℚ_[p])) - 1) :=
  volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_log_div hu
    (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
      (by simpa using t.norm_le_one)).trans_lt hu) hden

end PadicSpecializations

section SeriesAndLogAdd
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private lemma volkenbornIntegral_leibnizTermFun (u t : K) (n : ℕ) :
    volkenbornIntegral (leibnizTermFun (p := p) u t n) =
      (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k) * u ^ n := by
  let mulC : K → K →L[ℚ_[p]] K := fun c ↦
    ⟨LinearMap.mulLeft ℚ_[p] c, continuous_const.mul continuous_id⟩
  let c : ℕ → K := fun k ↦
    u ^ n * ((-1 : K) ^ n / (n.factorial : K)) * ((n.choose k : K) * t ^ (n - k))
  let g : ℕ → ℤ_[p] → K := fun k x ↦ (descPochhammer K k).eval (algebraMap ℚ_[p] K (x : ℚ_[p])) *
      (descPochhammer K (n - k)).eval (algebraMap ℚ_[p] K (x : ℚ_[p]))
  have hg : ∀ k : ℕ, HasVolkenbornIntegral (g k) (volkenbornIntegral (g k)) := fun k ↦
    (ContDiffOne.aeval_polynomial (descPochhammer K k) |>.mul
      (ContDiffOne.aeval_polynomial (descPochhammer K (n - k)))).hasVolkenbornIntegral
  have htot := (HasVolkenbornIntegral.sum (Finset.range (n + 1)) fun k _ ↦
    (hg k).map (mulC (c k))).congr fun x ↦ by
      change ∑ k ∈ Finset.range (n + 1), c k * g k x = leibnizTermFun (p := p) u t n x
      rw [leibnizTermFun_eq_sum_descPochhammer u t n x, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [c, g]; ring
  rw [htot.volkenbornIntegral_eq,
    ← sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul (p := p) (K := K) n t,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by change c k * _ = _; dsimp only [c, g]; ring

/-- **Generating series for the Volkenborn integral (`HasSum` form)**: for all $u, t \in K$ with
$\lVert u \rVert < 1$ and $\lVert t u \rVert < 1$, the Leibnitz polynomial series
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^n \boldsymbol{l}(n, k) t^k\right) u^n$ converges to
$\int_{\mathbb{Z}_p} (1 - u)^x (1 - t u)^x d\mu_1(x)$. -/
theorem hasSum_leibnizPolyEval_volkenbornIntegral {u t : K} (hu : ‖u‖ < 1) (htu : ‖t * u‖ < 1) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k) * u ^ n)
      (volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) u t)) := by
  have hΦ : ∀ n x y, x ≠ y → leibnizTermQuotient (p := p) u t n (x, y) =
      ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ •
        (leibnizTermFun (p := p) u t n x - leibnizTermFun (p := p) u t n y) := fun n x y hxy ↦ by
    have hne : ((x - y : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      fun hc ↦ hxy (sub_eq_zero.mp (PadicInt.coe_inj.mp (by simpa using hc)))
    rw [leibnizTermFun_sub_eq, inv_smul_smul₀ hne]
  have hf0 : Tendsto (fun n : ℕ ↦ ‖leibnizTermFun (p := p) u t n 0‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; symm; rw [leibnizTermFun, Finset.sum_eq_zero fun k hk ↦ ?_, mul_zero, norm_zero]
    rcases k.eq_zero_or_pos with rfl | hkpos
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); simp [hm, mahler_apply]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'; simp [hm, mahler_apply]
  have hΦ0 : Tendsto (fun n : ℕ ↦ ‖leibnizTermQuotient (p := p) u t n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (norm_leibnizTermQuotient_le (p := p) u t)
      (tendsto_self_mul_const_pow_of_lt_one (le_max_of_le_left (norm_nonneg u)) (max_lt hu htu))
  obtain ⟨_, _, hsumm_I, htsum_I, _⟩ := volkenbornIntegral_tsum_of_contDiffOne hΦ hf0 hΦ0
  have hnorm_sum : ∀ {v : K}, ‖v‖ < 1 → ∀ x : ℤ_[p],
      Summable (fun k : ℕ ↦ ‖algebraMap ℚ_[p] K ((mahler k x : ℤ_[p]) : ℚ_[p]) * v ^ k‖) :=
    fun {v} hv x ↦ (summable_geometric_of_lt_one (norm_nonneg v) hv).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_mul, norm_pow, norm_algebraMap', PadicInt.norm_coe]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg v) k) (PadicInt.norm_le_one _)
  have hprod : ∀ x : ℤ_[p],
      (∑' n : ℕ, leibnizTermFun (p := p) u t n x) = leibnizVolkenbornIntegrand (p := p) u t x := by
    intro x
    rw [leibnizVolkenbornIntegrand_def, mahlerBinomialPow_def, mahlerBinomialPow_def,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hnorm_sum (by rwa [norm_neg]) x)
        (hnorm_sum (by rwa [norm_neg]) x)]
    refine tsum_congr fun n ↦ ?_; rw [leibnizTermFun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow := neg_pow_mul_neg_mul_pow u t (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [PadicInt.coe_mul, map_mul]
    linear_combination -(algebraMap ℚ_[p] K ((mahler k x : ℤ_[p]) : ℚ_[p]) *
      algebraMap ℚ_[p] K ((mahler (n - k) x : ℤ_[p]) : ℚ_[p])) * hpow
  rw [← volkenbornIntegral_congr hprod, htsum_I]
  exact hsumm_I.hasSum.congr_fun fun n ↦ (volkenbornIntegral_leibnizTermFun u t n).symm

/-- **`tsum` form of the Volkenborn generating series**:
$\int_{\mathbb{Z}_p} (1 - u)^x (1 - t u)^x d\mu_1(x) =
\sum_{n=0}^{\infty} \left(\sum_{k=0}^n \boldsymbol{l}(n, k) t^k\right) u^n$
whenever $\lVert u \rVert < 1$ and $\lVert t u \rVert < 1$. -/
theorem tsum_leibnizPolyEval_volkenbornIntegral {u t : K} (hu : ‖u‖ < 1) (htu : ‖t * u‖ < 1) :
    volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) u t) =
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k) * u ^ n :=
  (hasSum_leibnizPolyEval_volkenbornIntegral hu htu).tsum_eq.symm

include hp in
/-- Cleared-denominator identity for the $p$-adic Leibnitz generating series:
$((1 - u)(1 - t u) - 1) \sum_{n=0}^{\infty} \left(\sum_{k=0}^n \boldsymbol{l}(n, k) t^k\right)
u^n = \mathrm{degLog}_1(-u) + \mathrm{degLog}_1(-t u)$ on $\lVert u \rVert < 1$,
$\lVert t u \rVert < 1$. -/
theorem padic_mul_tsum_leibnizPolyEval_mul_pow {u t : K} (hu : ‖u‖ < 1) (htu : ‖t * u‖ < 1) :
    ((1 - u) * (1 - t * u) - 1) *
        ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k) * u ^ n =
      Padic.degLog (1 : K) (-u) + Padic.degLog (1 : K) (-(t * u)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  have hS := hasSum_leibnizPolyEval_volkenbornIntegral (p := p) hu htu
  set S : K := volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) u t)
  rw [hS.tsum_eq]
  have hS_eval : HasSum (fun n : ℕ ↦ leibnizPolyEval n t * u ^ n) S :=
    hS.congr_fun fun n ↦ by rw [leibnizPolyEval_eq_sum]; simp_rw [eq_ratCast]
  have hshift : HasSum (fun n : ℕ ↦ leibnizPolyEval (n + 1) t * u ^ (n + 1)) (S - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hS_eval
  have hdiff : HasSum
      (fun n : ℕ ↦ ((1 + t) * leibnizPolyEval (n + 1) t - t * leibnizPolyEval n t) * u ^ (n + 1))
      ((1 + t) * (S - 1) - t * u * S) :=
    ((hshift.mul_left (1 + t)).sub (hS_eval.mul_left (t * u))).congr_fun fun n ↦ by
      rw [pow_succ]; ring
  have hneg_pow : ∀ (v : K) (n : ℕ), (-1 : K) ^ (n + 1) * (-v) ^ (n + 2) = -v ^ (n + 2) :=
    fun v n ↦ by rw [neg_eq_neg_one_mul v, mul_pow, ← mul_assoc, ← pow_add,
      show n + 1 + (n + 2) = 2 * (n + 1) + 1 by omega, pow_add, pow_mul]; norm_num
  have hdiff_eq : HasSum
      (fun n : ℕ ↦ ((-1 : K) ^ (n + 1) * (-u) ^ (n + 2) / ((n + 2 : ℕ) : K) +
        (-1 : K) ^ (n + 1) * (-(t * u)) ^ (n + 2) / ((n + 2 : ℕ) : K)))
      ((-u) * ((1 + t) * (S - 1) - t * u * S)) := by
    refine (hdiff.mul_left (-u)).congr_fun fun n ↦ ?_
    rw [one_add_mul_leibnizPolyEval_succ_sub n t, eq_ratCast]; push_cast
    have hn2 : ((n : K) + 2) ≠ 0 := by exact_mod_cast (show (n + 2 : ℕ) ≠ 0 by omega)
    rw [hneg_pow u n, hneg_pow (t * u) n, mul_pow]; field_simp [hn2]; ring
  have hlog_u := (hasSum_nat_add_iff' 1).mpr
    (Padic.hasSum_degLog (p := p) (lam := (1 : K)) (t := -u) (by simpa using hu))
  have hlog_tu := (hasSum_nat_add_iff' 1).mpr
    (Padic.hasSum_degLog (p := p) (lam := (1 : K)) (t := -(t * u)) (by simpa using htu))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_one,
    div_one] at hlog_u hlog_tu
  linear_combination hdiff_eq.unique (hlog_u.add hlog_tu)

include hp in
/-- Additive homomorphism law for `Padic.degLog 1` across the entire open unit disc `‖a‖ < 1`,
`‖b‖ < 1` in any complete ultrametric extension `K / ℚ_[p]`:
`degLog 1 (a + b + a * b) = degLog 1 a + degLog 1 b`. -/
theorem degLog_add_add_mul {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Padic.degLog (1 : K) (a + b + a * b) = Padic.degLog (1 : K) a + Padic.degLog (1 : K) b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have ht : ‖(b / a) * (-a)‖ < 1 := by
      simpa only [mul_neg, norm_neg, div_mul_cancel₀ _ ha0] using hb
    have h1 := mul_volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog (p := p)
      (u := -a) (t := b / a) (by simpa using ha) ht
    have h2 := padic_mul_tsum_leibnizPolyEval_mul_pow (p := p) (K := K) (u := -a) (t := b / a)
      (by simpa using ha) ht
    rw [tsum_leibnizPolyEval_volkenbornIntegral (p := p) (by simpa using ha) ht] at h1
    have hbase : (1 - -a) * (1 - (b / a) * -a) - 1 = a + b + a * b := by field_simp [ha0]; ring
    rw [hbase] at h1 h2; rw [show -((b / a) * -a) = b by field_simp [ha0], neg_neg] at h2
    exact h1.symm.trans h2

include hp in
/-- Split logarithmic form of the cleared-denominator Volkenborn integral identity across the full
open unit disc `‖u‖ < 1`, `‖t * u‖ < 1` over any complete ultrametric extension `K / ℚ_[p]`. -/
theorem mul_volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog_add {u t : K}
    (hu : ‖u‖ < 1) (htu : ‖t * u‖ < 1) :
    ((1 - u) * (1 - t * u) - 1) * volkenbornIntegral (leibnizVolkenbornIntegrand (p := p) u t) =
      Padic.degLog (1 : K) (-u) + Padic.degLog (1 : K) (-(t * u)) := by
  rw [mul_volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog hu htu, ← combined_base_eq]
  exact degLog_add_add_mul (p := p) (by rwa [norm_neg]) (by rwa [norm_neg])

end SeriesAndLogAdd

end LeibnizGeneratingVolkenborn

/-! ### 5. Concrete $p$-adic non-vacuity and sharpness witnesses -/

section Witnesses

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private lemma norm_three_padic_three : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  simpa using Padic.norm_p (p := 3)
private lemma norm_three_padicComplex_three : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  simpa using (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
    (by simpa using Padic.norm_p (p := 3))
private lemma norm_four_padic_two : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
  rw [show (4 : ℚ_[2]) = ((2 : ℚ_[2]) ^ 2) by norm_num, norm_pow,
    show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]; norm_num

/-- Active non-vacuity witness on $\mathbb{Q}_3$ at $u = 3$, $t = 2$:
$f(x, 3; 2) = (1 - 3)^x (1 - 6)^x \in C^1(\mathbb{Z}_3, \mathbb{Q}_3)$, and
$\int_{\mathbb{Z}_3} f(x, 3; 2)\,d\mu_1(x) = \frac{\log_3(-2) + \log_3(-5)}{9} =
\sum_{n=0}^{\infty} L_n(2) 3^n$. -/
theorem volkenbornIntegral_leibnizVolkenbornIntegrand_padic_three :
    ContDiffOne (leibnizVolkenbornIntegrand (p := 3) (3 : ℚ_[3]) 2) ∧
      volkenbornIntegral (leibnizVolkenbornIntegrand (p := 3) (3 : ℚ_[3]) 2) =
        (Padic.padicLogOneAdd (-3 : ℚ_[3]) + Padic.padicLogOneAdd (-6 : ℚ_[3])) / 9 ∧
      HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℚ_[3]) *
          (2 : ℚ_[3]) ^ k) * (3 : ℚ_[3]) ^ n)
        (volkenbornIntegral (leibnizVolkenbornIntegrand (p := 3) (3 : ℚ_[3]) 2)) := by
  have hu_conv : Padic.IsLogExpConvergent (-3 : ℚ_[3]) :=
    Padic.isLogExpConvergent_of_norm_le_inv (by decide)
      (by rw [norm_neg, norm_three_padic_three]; norm_num)
  have htu_conv : Padic.IsLogExpConvergent (-(2 * 3 : ℚ_[3])) := hu_conv.of_norm_le <| by
    rw [norm_neg, norm_neg, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using Padic.norm_int_le_one (p := 3) 2)
  have hu1 : ‖(3 : ℚ_[3])‖ < 1 := by rw [norm_three_padic_three]; norm_num
  have htu1 : ‖(2 : ℚ_[3]) * 3‖ < 1 := by simpa only [norm_neg] using htu_conv.norm_lt_one
  have hval := volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_add_log_div (p := 3)
    hu_conv htu_conv (by norm_num)
  rw [show (1 - (3 : ℚ_[3])) * (1 - 2 * 3) - 1 = 9 by norm_num,
    show -(2 * (3 : ℚ_[3])) = -6 by norm_num] at hval
  exact ⟨contDiffOne_leibnizVolkenbornIntegrand hu1 htu1, hval,
    hasSum_leibnizPolyEval_volkenbornIntegral hu1 htu1⟩

/-- Active non-vacuity witness on $\mathbb{C}_3$ at $u = 3$, $t = 2$. -/
theorem contDiffOne_leibnizVolkenbornIntegrand_padicComplex_three :
    ContDiffOne (leibnizVolkenbornIntegrand (p := 3) (3 : ℂ_[3]) 2) ∧
      volkenbornIntegral (leibnizVolkenbornIntegrand (p := 3) (3 : ℂ_[3]) 2) =
        (Padic.degLog (1 : ℂ_[3]) (-3) + Padic.degLog (1 : ℂ_[3]) (-6)) / 9 ∧
      HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℂ_[3]) *
          (2 : ℂ_[3]) ^ k) * (3 : ℂ_[3]) ^ n)
        (volkenbornIntegral (leibnizVolkenbornIntegrand (p := 3) (3 : ℂ_[3]) 2)) := by
  have hu1 : ‖(3 : ℂ_[3])‖ < 1 := by rw [norm_three_padicComplex_three]; norm_num
  have htu1 : ‖(2 : ℂ_[3]) * 3‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] 2)).trans_lt hu1
  have hmul := mul_volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog_add (p := 3) hu1 htu1
  rw [show ((1 - (3 : ℂ_[3])) * (1 - 2 * 3) - 1) = 9 by norm_num,
    show -(2 * (3 : ℂ_[3])) = -6 by norm_num] at hmul
  exact ⟨contDiffOne_leibnizVolkenbornIntegrand hu1 htu1,
    eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact hmul),
    hasSum_leibnizPolyEval_volkenbornIntegral hu1 htu1⟩

/-- Active dyadic non-vacuity witness on $\mathbb{Q}_2$ at $u = 4$, $t = 1$:
$f(x, 4; 1) = (1 - 4)^x (1 - 4)^x \in C^1(\mathbb{Z}_2, \mathbb{Q}_2)$, and
$\int_{\mathbb{Z}_2} (1 - 4)^{2x}\,d\mu_1(x) = \frac{2 \log_2(-3)}{8} =
\sum_{n=0}^{\infty} L_n(1) 4^n$. -/
theorem volkenbornIntegral_leibnizVolkenbornIntegrand_padic_two :
    ContDiffOne (leibnizVolkenbornIntegrand (p := 2) (4 : ℚ_[2]) 1) ∧
      volkenbornIntegral (leibnizVolkenbornIntegrand (p := 2) (4 : ℚ_[2]) 1) =
        (Padic.padicLogOneAdd (-4 : ℚ_[2]) + Padic.padicLogOneAdd (-4 : ℚ_[2])) / 8 ∧
      HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℚ_[2]) *
          (1 : ℚ_[2]) ^ k) * (4 : ℚ_[2]) ^ n)
        (volkenbornIntegral (leibnizVolkenbornIntegrand (p := 2) (4 : ℚ_[2]) 1)) := by
  have hu_conv : Padic.IsLogExpConvergent (-4 : ℚ_[2]) := by
    rw [Padic.isLogExpConvergent_two_iff, norm_neg, norm_four_padic_two]
  have htu_conv : Padic.IsLogExpConvergent (-(1 * 4 : ℚ_[2])) := by simpa using hu_conv
  have hu1 : ‖(4 : ℚ_[2])‖ < 1 := by rw [norm_four_padic_two]; norm_num
  have htu1 : ‖(1 : ℚ_[2]) * 4‖ < 1 := by simpa using hu1
  have hval := volkenbornIntegral_leibnizVolkenbornIntegrand_padic_eq_add_log_div (p := 2)
    hu_conv htu_conv (by norm_num)
  rw [show (1 - (4 : ℚ_[2])) * (1 - 1 * 4) - 1 = 8 by norm_num,
    show -(1 * (4 : ℚ_[2])) = -4 by norm_num] at hval
  exact ⟨contDiffOne_leibnizVolkenbornIntegrand hu1 htu1, hval,
    hasSum_leibnizPolyEval_volkenbornIntegral hu1 htu1⟩

/-- Concrete evaluation of the falling-factorial Volkenborn polynomial sum on $\mathbb{Q}_3$ at
$n = 2$, $t = 2$: $\frac{1}{2} \sum_{k=0}^2 \binom{2}{k} 2^{2 - k}
\int_{\mathbb{Z}_3} x_{(k)} x_{(2 - k)}\,d\mu_1(x) = 2$. -/
theorem sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul_padic_three_two :
    (-1 : ℚ_[3]) ^ 2 / ((2).factorial : ℚ_[3]) *
        ∑ k ∈ Finset.range 3, ((2).choose k : ℚ_[3]) * (2 : ℚ_[3]) ^ (2 - k) *
          volkenbornIntegral (fun x : ℤ_[3] ↦ (descPochhammer ℚ_[3] k).eval (x : ℚ_[3]) *
              (descPochhammer ℚ_[3] (2 - k)).eval (x : ℚ_[3])) = 2 := by
  rw [sum_choose_mul_pow_volkenbornIntegral_descPochhammer_mul_padic (p := 3) 2 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    leibnizNumber_def]; norm_num

/-- Active counterexample on $\mathbb{Q}_3$ at $u = 3$, $t = 2$, $k = 1$ ($\lVert u \rVert < 1$,
$\lVert t u \rVert < 1$, $(1 - u)(1 - t u) \neq 1$, and $f \in C^1(\mathbb{Z}_3, \mathbb{Q}_3)$):
$\int_{\mathbb{Z}_3} f(x + 1)\,d\mu_1(x) \neq \int_{\mathbb{Z}_3} f(x)\,d\mu_1(x) + f'(1)$,
showing that the Volkenborn translation defect evaluates $f'$ at $0$ rather than $k \neq 0$. -/
theorem printed_leibnizVolkenbornIntegrand_shift_counterexample :
    ‖(3 : ℚ_[3])‖ < 1 ∧ ‖(2 : ℚ_[3]) * 3‖ < 1 ∧ (1 - (3 : ℚ_[3])) * (1 - 2 * 3) ≠ 1 ∧
      ContDiffOne (leibnizVolkenbornIntegrand (p := 3) (3 : ℚ_[3]) 2) ∧
      volkenbornIntegral
          (fun x : ℤ_[3] ↦ leibnizVolkenbornIntegrand (p := 3) (3 : ℚ_[3]) 2 (x + 1)) ≠
        volkenbornIntegral (leibnizVolkenbornIntegrand (p := 3) (3 : ℚ_[3]) 2) +
          padicDeriv (leibnizVolkenbornIntegrand (p := 3) (3 : ℚ_[3]) 2) 1 := by
  have hu1 : ‖(3 : ℚ_[3])‖ < 1 := by rw [norm_three_padic_three]; norm_num
  have htu1 : ‖(2 : ℚ_[3]) * 3‖ < 1 := by
    rw [norm_mul, norm_three_padic_three]
    exact (mul_le_of_le_one_left (by positivity)
      (by simpa using Padic.norm_int_le_one (p := 3) 2)).trans_lt (by norm_num)
  have h9lt : ‖(1 : ℚ_[3]) * 9‖ < Padic.expRadius 3 := by
    rw [one_mul, show (9 : ℚ_[3]) = 3 ^ 2 by norm_num, norm_pow, norm_three_padic_three]
    linarith [Padic.inv_lt_expRadius (p := 3) (by decide)]
  have h9 : ‖(9 : ℚ_[3])‖ < 1 := by simpa only [one_mul] using h9lt.trans Padic.expRadius_lt_one
  refine ⟨hu1, htu1, by norm_num, volkenbornIntegral_leibnizVolkenbornIntegrand_padic_three.1, ?_⟩
  intro heq; rw [volkenbornIntegral_leibnizVolkenbornIntegrand_shift_one (p := 3) hu1 htu1,
    leibnizVolkenbornIntegrand_eq_fn (p := 3) hu1 htu1,
    show (1 - (3 : ℚ_[3])) * (1 - 2 * 3) - 1 = (9 : ℚ_[3]) by norm_num,
    padicDeriv_mahlerBinomialPow (p := 3) h9 (1 : ℤ_[3]),
    show (1 : ℤ_[3]) = ((1 : ℕ) : ℤ_[3]) from rfl, mahlerBinomialPow_natCast, pow_one] at heq
  exact Padic.degLog_ne_zero (p := 3) (lam := (1 : ℚ_[3])) (by norm_num) h9lt
    (mul_left_cancel₀ (show (9 : ℚ_[3]) ≠ 0 by norm_num) (by linear_combination -heq))

end Witnesses

end Papers.arxiv_2011_13701
