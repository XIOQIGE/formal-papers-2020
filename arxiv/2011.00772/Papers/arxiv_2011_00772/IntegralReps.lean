module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Verma, Ravi Dwivedi, Vivek Sahai,
   "Some extended hypergeometric matrix functions and their fractional calculus",
   arXiv:2011.00772, https://arxiv.org/abs/2011.00772. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_00772.MatrixAnalysis

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Integral Representations of Extended Appell and Lauricella Matrix Functions

Formalization of Section 3 of Verma–Dwivedi–Sahai (arXiv:2011.00772): Euler-type integral
representations for the extended Appell hypergeometric matrix functions `F₁`, `F₂` and the
extended Lauricella hypergeometric matrix function of three variables `F_D^(3)`.

## Main declarations

* `extAppellF1_eq_integral`: Theorem 3.1 (, proof order eq. (3.7)).
* `extAppellF1_eq_integral_comm`: Theorem 3.1 in the literal statement factor order
  under the repaired commutation hypotheses `Commute B X` and `Commute B' X`.
* `hasSum_matrixPochhammer_add_prod`: double-series Cauchy/antidiagonal summation identity
  (eq. (3.10)) yielding `(1 - z - w)^(-A)`.
* `extAppellF2_eq_integral`: Theorem 3.2 (, eq. ).
* `extLauricellaFD3_eq_integral`: Theorem 3.3.

## Source correspondence

Corresponds to `main.tex` (arXiv:2011.00772), Section 3:
- Theorem 3.1: `extAppellF1_eq_integral`, `extAppellF1_eq_integral_comm`.
- Theorem 3.2: `extAppellF2_eq_integral`.
- Theorem 3.3: `extLauricellaFD3_eq_integral`.

## Formalization Notes

See `README.md#formalization-notes` for the matrix factor ordering discrepancy in the literal
statement of Theorem 3.1 when `B` or `B'` fails to commute with `X`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_00772

section IntegralRepresentations

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma summable_prod_mul_of_nonneg {f g : ℕ → ℝ}
    (hf0 : ∀ m, 0 ≤ f m) (hg0 : ∀ k, 0 ≤ g k)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))]
  refine ⟨fun m ↦ hg.mul_left (f m), ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

private lemma summable_triple_mul_of_nonneg {f g h : ℕ → ℝ}
    (hf0 : ∀ m, 0 ≤ f m) (hg0 : ∀ k, 0 ≤ g k) (hh0 : ∀ j, 0 ≤ h j)
    (hf : Summable f) (hg : Summable g) (hh : Summable h) :
    Summable (fun q : ℕ × ℕ × ℕ ↦ f q.1 * g q.2.1 * h q.2.2) := by
  have hgh : Summable (fun p : ℕ × ℕ ↦ g p.1 * h p.2) :=
    summable_prod_mul_of_nonneg hg0 hh0 hg hh
  have hprod : Summable (fun q : ℕ × ℕ × ℕ ↦ f q.1 * (g q.2.1 * h q.2.2)) := by
    rw [summable_prod_of_nonneg (f := fun q : ℕ × (ℕ × ℕ) ↦ f q.1 * (g q.2.1 * h q.2.2))
      (fun q ↦ mul_nonneg (hf0 q.1) (mul_nonneg (hg0 q.2.1) (hh0 q.2.2)))]
    refine ⟨fun m ↦ hgh.mul_left (f m), ?_⟩
    simp_rw [tsum_mul_left]
    exact hf.mul_right _
  simpa only [mul_assoc] using hprod

private lemma antidiagonal_sum_factorial_inv (a b : ℂ) (N : ℕ) :
    ∑ p ∈ Finset.antidiagonal N,
        ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (a ^ p.1 * b ^ p.2) =
      (N.factorial : ℂ)⁻¹ * (a + b) ^ N := by
  rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) * (a ^ i * b ^ j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : ((N.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((N - i).factorial : ℂ) =
      (N.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((N - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - i))
  have hfrac : (N.factorial : ℂ)⁻¹ * (N.choose i : ℂ) =
      (i.factorial : ℂ)⁻¹ * ((N - i).factorial : ℂ)⁻¹ := by
    field_simp [hN, hi0, hni0]
    linear_combination hchoose
  calc ((i.factorial : ℂ)⁻¹ * ((N - i).factorial : ℂ)⁻¹) * (a ^ i * b ^ (N - i))
      = ((N.factorial : ℂ)⁻¹ * (N.choose i : ℂ)) * (a ^ i * b ^ (N - i)) := by rw [← hfrac]
    _ = (N.factorial : ℂ)⁻¹ * (a ^ i * b ^ (N - i) * (N.choose i : ℂ)) := by ring

private lemma antidiagonal_sum_factorial_inv_real (a b : ℝ) (N : ℕ) :
    ∑ p ∈ Finset.antidiagonal N,
        ((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (a ^ p.1 * b ^ p.2) =
      (N.factorial : ℝ)⁻¹ * (a + b) ^ N := by
  rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((i.factorial : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹) * (a ^ i * b ^ j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : ((N.choose i : ℕ) : ℝ) * (i.factorial : ℝ) * ((N - i).factorial : ℝ) =
      (N.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((N - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - i))
  have hfrac : (N.factorial : ℝ)⁻¹ * (N.choose i : ℝ) =
      (i.factorial : ℝ)⁻¹ * ((N - i).factorial : ℝ)⁻¹ := by
    field_simp [hN, hi0, hni0]
    linear_combination hchoose
  calc ((i.factorial : ℝ)⁻¹ * ((N - i).factorial : ℝ)⁻¹) * (a ^ i * b ^ (N - i))
      = ((N.factorial : ℝ)⁻¹ * (N.choose i : ℝ)) * (a ^ i * b ^ (N - i)) := by rw [← hfrac]
    _ = (N.factorial : ℝ)⁻¹ * (a ^ i * b ^ (N - i) * (N.choose i : ℝ)) := by ring

private lemma summable_norm_matrixPochhammer_add_prod (A : Matrix n n ℂ) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s < 1) :
    Summable (fun p : ℕ × ℕ ↦
      ((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (r ^ p.1 * s ^ p.2) *
        ‖matrixPochhammer A (p.1 + p.2)‖) := by
  let g : ℕ × ℕ → ℝ := fun p ↦
    ((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (r ^ p.1 * s ^ p.2) *
      ‖matrixPochhammer A (p.1 + p.2)‖
  have hg0 : ∀ p, 0 ≤ g p := fun p ↦ by positivity
  have hN_sum : Summable (fun N : ℕ ↦ ∑ p ∈ Finset.antidiagonal N, g p) := by
    have hbase := summable_norm_matrixPochhammer_mul_pow A (add_nonneg hr hs) hrs
    convert hbase using 1
    ext N
    have hconst : ∀ p ∈ Finset.antidiagonal N,
        g p = (((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (r ^ p.1 * s ^ p.2)) *
          ‖matrixPochhammer A N‖ := by
      intro p hp
      simp only [g, Finset.mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, antidiagonal_sum_factorial_inv_real]
  let e : (Σ N : ℕ, {p : ℕ × ℕ // p.1 + p.2 = N}) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
  change Summable g
  rw [← e.summable_iff]
  change Summable (fun x : Σ N : ℕ, {p : ℕ × ℕ // p.1 + p.2 = N} ↦ g (e x))
  rw [summable_sigma_of_nonneg (fun x ↦ hg0 (e x))]
  refine ⟨fun N ↦ ?_, ?_⟩
  · have : Finite {p : ℕ × ℕ // p.1 + p.2 = N} := by
      refine Finite.of_injective (fun x : {p : ℕ × ℕ // p.1 + p.2 = N} ↦
          (⟨x.1, Finset.mem_antidiagonal.mpr x.2⟩ : Finset.antidiagonal N)) ?_
      intro x y hxy
      exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
    exact Summable.of_finite
  · convert hN_sum using 1
    funext N
    let eqv : {p : ℕ × ℕ // p.1 + p.2 = N} ≃ Finset.antidiagonal N :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_antidiagonal.mpr x.2⟩
        invFun := fun y ↦ ⟨y.1, Finset.mem_antidiagonal.mp y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have : Fintype {p : ℕ × ℕ // p.1 + p.2 = N} := Fintype.ofEquiv _ eqv.symm
    rw [tsum_fintype]
    change ∑ x : {p : ℕ × ℕ // p.1 + p.2 = N}, g x.1 = ∑ p ∈ Finset.antidiagonal N, g p
    rw [← Finset.sum_attach (Finset.antidiagonal N) g]
    exact Finset.sum_equiv eqv (fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-- **Double-series matrix binomial identity (eq. (3.10)):** for any complex matrix `A` and
`a, b : ℂ` with `‖a‖ + ‖b‖ < 1`,
`∑_{m, n ≥ 0} (A)_{m+n} a^m b^n / (m! n!) = (1 - a - b)^(-A)`. -/
theorem hasSum_matrixPochhammer_add_prod (A : Matrix n n ℂ) {a b : ℂ}
    (hab : ‖a‖ + ‖b‖ < 1) :
    HasSum
      (fun p : ℕ × ℕ ↦
        (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (a ^ p.1 * b ^ p.2)) •
          matrixPochhammer A (p.1 + p.2))
      (matrixPow (1 - a - b) (-A)) := by
  let f : ℕ × ℕ → Matrix n n ℂ := fun p ↦
    (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (a ^ p.1 * b ^ p.2)) •
      matrixPochhammer A (p.1 + p.2)
  have hf_norm : Summable (fun p : ℕ × ℕ ↦ ‖f p‖) := by
    have h := summable_norm_matrixPochhammer_add_prod A (norm_nonneg a) (norm_nonneg b) hab
    convert h using 1
    ext p
    simp only [f, norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  have hf_sum : Summable f := Summable.of_norm hf_norm
  let e : (Σ N : ℕ, {p : ℕ × ℕ // p.1 + p.2 = N}) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
  have hsum_eq : ∑' p : ℕ × ℕ, f p =
      ∑' N : ℕ, ∑ p ∈ Finset.antidiagonal N, f p := by
    rw [← e.tsum_eq f]
    have hsigma_sum : Summable (fun x : Σ N : ℕ, {p : ℕ × ℕ // p.1 + p.2 = N} ↦ f (e x)) :=
      e.summable_iff.mpr hf_sum
    rw [hsigma_sum.tsum_sigma']
    · congr 1; funext N
      let eqv : {p : ℕ × ℕ // p.1 + p.2 = N} ≃ Finset.antidiagonal N :=
        { toFun := fun x ↦ ⟨x.1, Finset.mem_antidiagonal.mpr x.2⟩
          invFun := fun y ↦ ⟨y.1, Finset.mem_antidiagonal.mp y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have : Fintype {p : ℕ × ℕ // p.1 + p.2 = N} := Fintype.ofEquiv _ eqv.symm
      rw [tsum_fintype]
      change ∑ x : {p : ℕ × ℕ // p.1 + p.2 = N}, f x.1 = ∑ p ∈ Finset.antidiagonal N, f p
      rw [← Finset.sum_attach (Finset.antidiagonal N) f]
      exact Finset.sum_equiv eqv (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    · intro N
      have : Finite {p : ℕ × ℕ // p.1 + p.2 = N} := by
        refine Finite.of_injective (fun x : {p : ℕ × ℕ // p.1 + p.2 = N} ↦
            (⟨x.1, Finset.mem_antidiagonal.mpr x.2⟩ : Finset.antidiagonal N)) ?_
        intro x y hxy
        exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
      exact Summable.of_finite
  have hab1 : ‖a + b‖ < 1 := lt_of_le_of_lt (norm_add_le a b) hab
  have h1d := hasSum_matrixPochhammer_mul_pow A hab1
  have htsum : ∑' p : ℕ × ℕ, f p = matrixPow (1 - a - b) (-A) := by
    rw [hsum_eq]
    have hinner : (fun N : ℕ ↦ ∑ p ∈ Finset.antidiagonal N, f p) =
        fun N : ℕ ↦ ((N.factorial : ℂ)⁻¹ * (a + b) ^ N) • matrixPochhammer A N := by
      ext N
      have hconst : ∀ p ∈ Finset.antidiagonal N,
          f p = (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (a ^ p.1 * b ^ p.2)) •
            matrixPochhammer A N := by
        intro p hp
        simp only [f, Finset.mem_antidiagonal.mp hp]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_smul, antidiagonal_sum_factorial_inv]
    rw [hinner, h1d.tsum_eq, sub_sub]
  rw [← htsum]
  exact hf_sum.hasSum

/-- **Theorem 3.1 (, proof order eq. (3.7)):** Euler-type integral representation of the
extended Appell hypergeometric matrix function `F₁(A, B, B'; C; z, w; X)` for positive stable `X`
and `‖z‖ < 1`, `‖w‖ < 1`. -/
theorem extAppellF1_eq_integral (A B B' C : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    extAppellF1 A B B' C X z w =
      gammaRatio C A *
        ∫ u in (0 : ℝ)..1,
          extMatrixBetaIntegrand A (C - A) X u *
            matrixPow (1 - z * (u : ℂ)) (-B) * matrixPow (1 - w * (u : ℂ)) (-B') := by
  rw [extAppellF1_def]
  congr 1
  obtain ⟨M, _, hM⟩ := hX.exists_bound_extMatrixBetaIntegrand A (C - A)
  let F : ℕ × ℕ → ℝ → Matrix n n ℂ := fun p u ↦
    (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) *
        ((z * (u : ℂ)) ^ p.1 * (w * (u : ℂ)) ^ p.2)) •
      (extMatrixBetaIntegrand A (C - A) X u *
        matrixPochhammer B p.1 * matrixPochhammer B' p.2)
  have hterm_eq : ∀ p : ℕ × ℕ,
      (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2)) •
        (extMatrixBeta (A + ((p.1 + p.2 : ℕ) : ℂ) • 1) (C - A) X *
          matrixPochhammer B p.1 * matrixPochhammer B' p.2) =
      ∫ u in Set.Ioo (0 : ℝ) 1, F p u := by
    intro p
    have hint : Integrable (extMatrixBetaIntegrand (A + ((p.1 + p.2 : ℕ) : ℂ) • 1) (C - A) X)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand
        (A + ((p.1 + p.2 : ℕ) : ℂ) • 1) (C - A)).1.mono_set Set.Ioo_subset_Ioc_self
    rw [extMatrixBeta_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_matrix_mul_right _ hint,
      integral_matrix_mul_right _ (hint.mul_const _),
      ← MeasureTheory.integral_smul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    simp only [F, extMatrixBetaIntegrand_add_nat A (C - A) X (p.1 + p.2) hu.1,
      smul_mul_assoc, smul_smul, mul_pow, pow_add]
    congr 1; ring
  have hF_int : ∀ p : ℕ × ℕ, IntegrableOn (F p) (Set.Ioo (0 : ℝ) 1) volume := by
    intro p
    have hint : Integrable (extMatrixBetaIntegrand (A + ((p.1 + p.2 : ℕ) : ℂ) • 1) (C - A) X)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand
        (A + ((p.1 + p.2 : ℕ) : ℂ) • 1) (C - A)).1.mono_set Set.Ioo_subset_Ioc_self
    have hscaled := ((hint.mul_const (matrixPochhammer B p.1)).mul_const
      (matrixPochhammer B' p.2)).smul
      (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2))
    refine hscaled.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    change (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2)) •
        (extMatrixBetaIntegrand (A + ((p.1 + p.2 : ℕ) : ℂ) • 1) (C - A) X u *
          matrixPochhammer B p.1 * matrixPochhammer B' p.2) = F p u
    simp only [F, extMatrixBetaIntegrand_add_nat A (C - A) X (p.1 + p.2) hu.1,
      smul_mul_assoc, smul_smul, mul_pow, pow_add]
    congr 1; ring
  have hbound : Summable (fun p : ℕ × ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖F p u‖) := by
    have hmaj : Summable (fun p : ℕ × ℕ ↦
        (((p.1.factorial : ℝ)⁻¹ * ‖z‖ ^ p.1 * ‖matrixPochhammer B p.1‖) *
          ((p.2.factorial : ℝ)⁻¹ * ‖w‖ ^ p.2 * ‖matrixPochhammer B' p.2‖)) * M) :=
      (summable_prod_mul_of_nonneg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
        (summable_norm_matrixPochhammer_mul_pow B (norm_nonneg z) hz)
        (summable_norm_matrixPochhammer_mul_pow B' (norm_nonneg w) hw)).mul_right M
    refine Summable.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) hmaj
    calc ∫ u in Set.Ioo (0 : ℝ) 1, ‖F p u‖
        ≤ ∫ _u in Set.Ioo (0 : ℝ) 1,
            (((p.1.factorial : ℝ)⁻¹ * ‖z‖ ^ p.1 * ‖matrixPochhammer B p.1‖) *
              ((p.2.factorial : ℝ)⁻¹ * ‖w‖ ^ p.2 * ‖matrixPochhammer B' p.2‖)) * M := by
          refine MeasureTheory.setIntegral_mono_on (hF_int p).norm (integrableOn_const (by simp))
            measurableSet_Ioo fun u hu ↦ ?_
          have hu0 : 0 ≤ u := hu.1.le
          simp only [F, norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hu0, mul_pow]
          have hnorm_mat : ‖extMatrixBetaIntegrand A (C - A) X u *
              matrixPochhammer B p.1 * matrixPochhammer B' p.2‖ ≤
              M * ‖matrixPochhammer B p.1‖ * ‖matrixPochhammer B' p.2‖ :=
            le_trans (norm_mul_le _ _)
              (mul_le_mul_of_nonneg_right
                (le_trans (norm_mul_le _ _)
                  (mul_le_mul_of_nonneg_right (hM u hu) (norm_nonneg _)))
                (norm_nonneg _))
          have hu1 : u ^ p.1 ≤ 1 := pow_le_one₀ hu0 hu.2.le
          have hu2 : u ^ p.2 ≤ 1 := pow_le_one₀ hu0 hu.2.le
          have hzw_le : ‖z‖ ^ p.1 * u ^ p.1 * (‖w‖ ^ p.2 * u ^ p.2) ≤
              ‖z‖ ^ p.1 * 1 * (‖w‖ ^ p.2 * 1) := by
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · exact mul_le_mul_of_nonneg_left hu1 (by positivity)
            · exact mul_le_mul_of_nonneg_left hu2 (by positivity)
          calc (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ *
                (‖z‖ ^ p.1 * u ^ p.1 * (‖w‖ ^ p.2 * u ^ p.2)) *
                ‖extMatrixBetaIntegrand A (C - A) X u *
                  matrixPochhammer B p.1 * matrixPochhammer B' p.2‖
              ≤ (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ *
                (‖z‖ ^ p.1 * 1 * (‖w‖ ^ p.2 * 1)) *
                (M * ‖matrixPochhammer B p.1‖ * ‖matrixPochhammer B' p.2‖) := by
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left hzw_le (by positivity))
                  hnorm_mat (norm_nonneg _) (by positivity)
            _ = (((p.1.factorial : ℝ)⁻¹ * ‖z‖ ^ p.1 * ‖matrixPochhammer B p.1‖) *
                ((p.2.factorial : ℝ)⁻¹ * ‖w‖ ^ p.2 * ‖matrixPochhammer B' p.2‖)) * M := by ring
      _ = (((p.1.factorial : ℝ)⁻¹ * ‖z‖ ^ p.1 * ‖matrixPochhammer B p.1‖) *
            ((p.2.factorial : ℝ)⁻¹ * ‖w‖ ^ p.2 * ‖matrixPochhammer B' p.2‖)) * M := by simp
  simp_rw [hterm_eq]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hbound]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hzu : ‖z * (u : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z) hu.2.le) hz
  have hwu : ‖w * (u : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg w) hu.2.le) hw
  have hsumB := hasSum_matrixPochhammer_mul_pow B hzu
  have hsumB' := hasSum_matrixPochhammer_mul_pow B' hwu
  have hF_sum : Summable (fun p : ℕ × ℕ ↦ F p u) := by
    refine Summable.of_norm ?_
    have hmaj := (summable_prod_mul_of_nonneg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (summable_norm_matrixPochhammer_mul_pow B (norm_nonneg _) hzu)
      (summable_norm_matrixPochhammer_mul_pow B' (norm_nonneg _) hwu)).mul_left
      ‖extMatrixBetaIntegrand A (C - A) X u‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hmaj
    dsimp only [F]
    rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_natCast, Complex.norm_natCast, norm_pow, norm_pow]
    calc (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ *
          (‖z * (u : ℂ)‖ ^ p.1 * ‖w * (u : ℂ)‖ ^ p.2) *
          ‖extMatrixBetaIntegrand A (C - A) X u *
            matrixPochhammer B p.1 * matrixPochhammer B' p.2‖
        ≤ (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ *
          (‖z * (u : ℂ)‖ ^ p.1 * ‖w * (u : ℂ)‖ ^ p.2) *
          (‖extMatrixBetaIntegrand A (C - A) X u‖ *
            ‖matrixPochhammer B p.1‖ * ‖matrixPochhammer B' p.2‖) := by
          gcongr
          exact le_trans (norm_mul_le _ _)
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖extMatrixBetaIntegrand A (C - A) X u‖ *
          ((p.1.factorial : ℝ)⁻¹ * ‖z * (u : ℂ)‖ ^ p.1 * ‖matrixPochhammer B p.1‖ *
            ((p.2.factorial : ℝ)⁻¹ * ‖w * (u : ℂ)‖ ^ p.2 * ‖matrixPochhammer B' p.2‖)) := by ring
  rw [hF_sum.tsum_prod]
  have hinner : ∀ m : ℕ, (∑' k : ℕ, F (m, k) u) =
      (((m.factorial : ℂ)⁻¹ * (z * (u : ℂ)) ^ m) •
        (extMatrixBetaIntegrand A (C - A) X u * matrixPochhammer B m)) *
      matrixPow (1 - w * (u : ℂ)) (-B') := by
    intro m
    have hmul := hsumB'.mul_left
      (((m.factorial : ℂ)⁻¹ * (z * (u : ℂ)) ^ m) •
        (extMatrixBetaIntegrand A (C - A) X u * matrixPochhammer B m))
    rw [← hmul.tsum_eq]
    congr 1; funext k
    dsimp only [F]
    rw [mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1; ring
  simp_rw [hinner]
  have houter := (hsumB.mul_left (extMatrixBetaIntegrand A (C - A) X u)).mul_right
    (matrixPow (1 - w * (u : ℂ)) (-B'))
  simpa only [mul_smul_comm, smul_mul_assoc] using houter.tsum_eq

/-- **Theorem 3.1 (, repaired statement order):** when `B` and `B'` commute with `X`,
`exp(-X / (u (1 - u)))` commutes past `(1 - z u)^(-B) (1 - w u)^(-B')`, giving the factor order
stated in Theorem 3.1. -/
theorem extAppellF1_eq_integral_comm (A B B' C : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) (hBX : Commute B X) (hB'X : Commute B' X)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    extAppellF1 A B B' C X z w =
      gammaRatio C A *
        ∫ u in (0 : ℝ)..1,
          matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (C - A - 1) *
            matrixPow (1 - z * (u : ℂ)) (-B) * matrixPow (1 - w * (u : ℂ)) (-B') *
            NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) := by
  rw [extAppellF1_eq_integral A B B' C hX hz hw]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [extMatrixBetaIntegrand_def]
  have hc1 : Commute (NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X))
      (matrixPow (1 - z * (u : ℂ)) (-B)) :=
    commute_matrixPow_right (commute_exp_smul_left hBX.symm _).neg_right _
  have hc2 : Commute (NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X))
      (matrixPow (1 - w * (u : ℂ)) (-B')) :=
    commute_matrixPow_right (commute_exp_smul_left hB'X.symm _).neg_right _
  calc matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (C - A - 1) *
        NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) *
        matrixPow (1 - z * (u : ℂ)) (-B) * matrixPow (1 - w * (u : ℂ)) (-B')
      = matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (C - A - 1) *
        (NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) *
          matrixPow (1 - z * (u : ℂ)) (-B)) * matrixPow (1 - w * (u : ℂ)) (-B') := by
        simp only [mul_assoc]
    _ = matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (C - A - 1) *
        (matrixPow (1 - z * (u : ℂ)) (-B) *
          NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) * matrixPow (1 - w * (u : ℂ)) (-B') := by
        rw [hc1.eq]
    _ = matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (C - A - 1) *
        matrixPow (1 - z * (u : ℂ)) (-B) *
        (NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) *
          matrixPow (1 - w * (u : ℂ)) (-B')) := by
        simp only [mul_assoc]
    _ = matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (C - A - 1) *
        matrixPow (1 - z * (u : ℂ)) (-B) * matrixPow (1 - w * (u : ℂ)) (-B') *
        NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) := by
        rw [hc2.eq]; simp only [mul_assoc]

/-- **Theorem 3.2 (, eq. ):** double-integral representation of the
extended Appell hypergeometric matrix function `F₂(A, B, B'; C, C'; z, w; X)` for positive stable
`X`, `B' X = X B'`, `C' X = X C'`, and `‖z‖ + ‖w‖ < 1`. -/
theorem extAppellF2_eq_integral (A B B' C C' : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) (hB'X : Commute B' X) (hC'X : Commute C' X)
    {z w : ℂ} (hzw : ‖z‖ + ‖w‖ < 1) :
    extAppellF2 A B B' C C' X z w =
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        matrixPow (1 - z * (u : ℂ) - w * (v : ℂ)) (-A) *
          matrixPow (u : ℂ) (B - 1) * matrixPow ((1 - u : ℝ) : ℂ) (C - B - 1) *
          matrixPow (v : ℂ) (B' - 1) * matrixPow ((1 - v : ℝ) : ℂ) (C' - B' - 1) *
          NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹ - (v * (1 - v) : ℂ)⁻¹) • X)) *
        (matrixGamma C * matrixGamma C' * matrixGammaInv B * matrixGammaInv B' *
          matrixGammaInv (C - B) * matrixGammaInv (C' - B')) := by
  rw [extAppellF2_def]
  congr 1
  obtain ⟨M₁, hM₁0, hM₁⟩ := hX.exists_bound_extMatrixBetaIntegrand B (C - B)
  obtain ⟨M₂, hM₂0, hM₂⟩ := hX.exists_bound_extMatrixBetaIntegrand B' (C' - B')
  let μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hprod_eq : μI.prod μI = (volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1) :=
    Measure.prod_restrict _ _
  have hae : ∀ᵐ uv : ℝ × ℝ ∂(μI.prod μI), uv.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ uv.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hprod_eq]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  let F : ℕ × ℕ → ℝ × ℝ → Matrix n n ℂ := fun p uv ↦
    (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) *
        ((z * (uv.1 : ℂ)) ^ p.1 * (w * (uv.2 : ℂ)) ^ p.2)) •
      (matrixPochhammer A (p.1 + p.2) *
        extMatrixBetaIntegrand B (C - B) X uv.1 *
        extMatrixBetaIntegrand B' (C' - B') X uv.2)
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) (μI.prod μI) := by
    intro p
    have h1 : Integrable (fun u ↦ extMatrixBetaIntegrand (B + (p.1 : ℂ) • 1) (C - B) X u) μI :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand
        (B + (p.1 : ℂ) • 1) (C - B)).1.mono_set Set.Ioo_subset_Ioc_self
    have h2 : Integrable (fun v ↦ extMatrixBetaIntegrand (B' + (p.2 : ℂ) • 1) (C' - B') X v) μI :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand
        (B' + (p.2 : ℂ) • 1) (C' - B')).1.mono_set Set.Ioo_subset_Ioc_self
    have hprod : Integrable (fun uv : ℝ × ℝ ↦
        extMatrixBetaIntegrand (B + (p.1 : ℂ) • 1) (C - B) X uv.1 *
          extMatrixBetaIntegrand (B' + (p.2 : ℂ) • 1) (C' - B') X uv.2) (μI.prod μI) :=
      h1.mul_prod h2
    have hscaled := (hprod.const_mul (matrixPochhammer A (p.1 + p.2))).smul
      (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2))
    refine hscaled.congr ?_
    filter_upwards [hae] with uv huv
    change (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2)) •
        (matrixPochhammer A (p.1 + p.2) *
          (extMatrixBetaIntegrand (B + (p.1 : ℂ) • 1) (C - B) X uv.1 *
            extMatrixBetaIntegrand (B' + (p.2 : ℂ) • 1) (C' - B') X uv.2)) = F p uv
    simp only [F, extMatrixBetaIntegrand_add_nat B (C - B) X p.1 huv.1.1,
      extMatrixBetaIntegrand_add_nat B' (C' - B') X p.2 huv.2.1,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_pow, mul_assoc]
    congr 1; ring
  have hterm_eq : ∀ p : ℕ × ℕ,
      (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2)) •
        (matrixPochhammer A (p.1 + p.2) *
          extMatrixBeta (B + (p.1 : ℂ) • 1) (C - B) X *
          extMatrixBeta (B' + (p.2 : ℂ) • 1) (C' - B') X) =
      ∫ uv, F p uv ∂(μI.prod μI) := by
    intro p
    rw [MeasureTheory.integral_prod _ (hF_int p)]
    have h1 : Integrable (extMatrixBetaIntegrand (B + (p.1 : ℂ) • 1) (C - B) X) μI :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand
        (B + (p.1 : ℂ) • 1) (C - B)).1.mono_set Set.Ioo_subset_Ioc_self
    have h2 : Integrable (extMatrixBetaIntegrand (B' + (p.2 : ℂ) • 1) (C' - B') X) μI :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand
        (B' + (p.2 : ℂ) • 1) (C' - B')).1.mono_set Set.Ioo_subset_Ioc_self
    rw [extMatrixBeta_def, extMatrixBeta_def,
      intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    change (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2)) •
        (matrixPochhammer A (p.1 + p.2) *
          (∫ u, extMatrixBetaIntegrand (B + (p.1 : ℂ) • 1) (C - B) X u ∂μI) *
          (∫ v, extMatrixBetaIntegrand (B' + (p.2 : ℂ) • 1) (C' - B') X v ∂μI)) =
      ∫ u, ∫ v, F p (u, v) ∂μI ∂μI
    rw [integral_matrix_mul_left _ h1,
      integral_matrix_mul_right _ (h1.const_mul _),
      ← MeasureTheory.integral_smul]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [integral_matrix_mul_left _ h2, ← MeasureTheory.integral_smul]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    simp only [F, extMatrixBetaIntegrand_add_nat B (C - B) X p.1 hu.1,
      extMatrixBetaIntegrand_add_nat B' (C' - B') X p.2 hv.1,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_pow]
    congr 1; ring
  have hbound : Summable (fun p : ℕ × ℕ ↦ ∫ uv, ‖F p uv‖ ∂(μI.prod μI)) := by
    have hmaj : Summable (fun p : ℕ × ℕ ↦
        (((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) *
          ‖matrixPochhammer A (p.1 + p.2)‖) * (M₁ * M₂)) :=
      (summable_norm_matrixPochhammer_add_prod A (norm_nonneg z) (norm_nonneg w) hzw).mul_right
        (M₁ * M₂)
    refine Summable.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) hmaj
    have hmeas_one : (μI.prod μI).real Set.univ = 1 := by
      rw [Measure.real, Measure.prod_apply_symm MeasurableSet.univ]
      simp [μI]
    calc ∫ uv, ‖F p uv‖ ∂(μI.prod μI)
        ≤ ∫ _uv, (((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) *
            ‖matrixPochhammer A (p.1 + p.2)‖) * (M₁ * M₂) ∂(μI.prod μI) := by
          refine MeasureTheory.integral_mono_ae (hF_int p).norm (integrable_const _) ?_
          filter_upwards [hae] with uv huv
          have hu0 : 0 ≤ uv.1 := huv.1.1.le
          have hv0 : 0 ≤ uv.2 := huv.2.1.le
          simp only [F, norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hu0, Real.norm_of_nonneg hv0, mul_pow]
          have hnorm_mat : ‖matrixPochhammer A (p.1 + p.2) *
              extMatrixBetaIntegrand B (C - B) X uv.1 *
              extMatrixBetaIntegrand B' (C' - B') X uv.2‖ ≤
              ‖matrixPochhammer A (p.1 + p.2)‖ * M₁ * M₂ :=
            le_trans (norm_mul_le _ _)
              (mul_le_mul
                (le_trans (norm_mul_le _ _)
                  (mul_le_mul_of_nonneg_left (hM₁ uv.1 huv.1) (norm_nonneg _)))
                (hM₂ uv.2 huv.2) (norm_nonneg _) (by positivity))
          have hu1 : uv.1 ^ p.1 ≤ 1 := pow_le_one₀ hu0 huv.1.2.le
          have hv2 : uv.2 ^ p.2 ≤ 1 := pow_le_one₀ hv0 huv.2.2.le
          have hzw_le : ‖z‖ ^ p.1 * uv.1 ^ p.1 * (‖w‖ ^ p.2 * uv.2 ^ p.2) ≤
              ‖z‖ ^ p.1 * 1 * (‖w‖ ^ p.2 * 1) := by
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · exact mul_le_mul_of_nonneg_left hu1 (by positivity)
            · exact mul_le_mul_of_nonneg_left hv2 (by positivity)
          calc (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ *
                (‖z‖ ^ p.1 * uv.1 ^ p.1 * (‖w‖ ^ p.2 * uv.2 ^ p.2)) *
                ‖matrixPochhammer A (p.1 + p.2) *
                  extMatrixBetaIntegrand B (C - B) X uv.1 *
                  extMatrixBetaIntegrand B' (C' - B') X uv.2‖
              ≤ (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ *
                (‖z‖ ^ p.1 * 1 * (‖w‖ ^ p.2 * 1)) *
                (‖matrixPochhammer A (p.1 + p.2)‖ * M₁ * M₂) := by
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left hzw_le (by positivity))
                  hnorm_mat (norm_nonneg _) (by positivity)
            _ = (((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) *
                ‖matrixPochhammer A (p.1 + p.2)‖) * (M₁ * M₂) := by ring
      _ = (((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) *
            ‖matrixPochhammer A (p.1 + p.2)‖) * (M₁ * M₂) := by
          rw [MeasureTheory.integral_const, hmeas_one, one_smul]
  simp_rw [hterm_eq]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hbound]
  let G : ℝ × ℝ → Matrix n n ℂ := fun uv ↦
    matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A) *
      matrixPow (uv.1 : ℂ) (B - 1) * matrixPow ((1 - uv.1 : ℝ) : ℂ) (C - B - 1) *
      matrixPow (uv.2 : ℂ) (B' - 1) * matrixPow ((1 - uv.2 : ℝ) : ℂ) (C' - B' - 1) *
      NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹ - (uv.2 * (1 - uv.2) : ℂ)⁻¹) • X)
  have hG_eq : ∀ uv : ℝ × ℝ, uv.1 ∈ Set.Ioo (0 : ℝ) 1 → uv.2 ∈ Set.Ioo (0 : ℝ) 1 →
      G uv = matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A) *
        (extMatrixBetaIntegrand B (C - B) X uv.1 *
          extMatrixBetaIntegrand B' (C' - B') X uv.2) := by
    intro uv _ _
    dsimp only [G]
    rw [extMatrixBetaIntegrand_def, extMatrixBetaIntegrand_def]
    have hcomm_B' : Commute (NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X))
        (matrixPow (uv.2 : ℂ) (B' - 1)) :=
      commute_matrixPow_right
        ((commute_exp_smul_left hB'X.symm _).sub_right (Commute.one_right _)) _
    have hcomm_C'B' : Commute (NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X))
        (matrixPow ((1 - uv.2 : ℝ) : ℂ) (C' - B' - 1)) :=
      commute_matrixPow_right
        (((commute_exp_smul_left hC'X.symm _).sub_right
          (commute_exp_smul_left hB'X.symm _)).sub_right (Commute.one_right _)) _
    have hexp_mul : NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X) *
        NormedSpace.exp ((-(uv.2 * (1 - uv.2) : ℂ)⁻¹) • X) =
        NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹ - (uv.2 * (1 - uv.2) : ℂ)⁻¹) • X) := by
      have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left _).smul_right _),
        ← add_smul, ← sub_eq_add_neg]
    symm
    calc matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A) *
          (matrixPow (uv.1 : ℂ) (B - 1) * matrixPow ((1 - uv.1 : ℝ) : ℂ) (C - B - 1) *
            NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X) *
            (matrixPow (uv.2 : ℂ) (B' - 1) * matrixPow ((1 - uv.2 : ℝ) : ℂ) (C' - B' - 1) *
              NormedSpace.exp ((-(uv.2 * (1 - uv.2) : ℂ)⁻¹) • X)))
        = matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A) *
          matrixPow (uv.1 : ℂ) (B - 1) * matrixPow ((1 - uv.1 : ℝ) : ℂ) (C - B - 1) *
          (NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X) *
            matrixPow (uv.2 : ℂ) (B' - 1)) *
          matrixPow ((1 - uv.2 : ℝ) : ℂ) (C' - B' - 1) *
          NormedSpace.exp ((-(uv.2 * (1 - uv.2) : ℂ)⁻¹) • X) := by simp only [mul_assoc]
      _ = matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A) *
          matrixPow (uv.1 : ℂ) (B - 1) * matrixPow ((1 - uv.1 : ℝ) : ℂ) (C - B - 1) *
          matrixPow (uv.2 : ℂ) (B' - 1) *
          (NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X) *
            matrixPow ((1 - uv.2 : ℝ) : ℂ) (C' - B' - 1)) *
          NormedSpace.exp ((-(uv.2 * (1 - uv.2) : ℂ)⁻¹) • X) := by
          rw [hcomm_B'.eq]; simp only [mul_assoc]
      _ = matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A) *
          matrixPow (uv.1 : ℂ) (B - 1) * matrixPow ((1 - uv.1 : ℝ) : ℂ) (C - B - 1) *
          matrixPow (uv.2 : ℂ) (B' - 1) * matrixPow ((1 - uv.2 : ℝ) : ℂ) (C' - B' - 1) *
          (NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X) *
            NormedSpace.exp ((-(uv.2 * (1 - uv.2) : ℂ)⁻¹) • X)) := by
          rw [hcomm_C'B'.eq]; simp only [mul_assoc]
      _ = _ := by rw [hexp_mul]
  have hae_eq : (fun uv ↦ ∑' p : ℕ × ℕ, F p uv) =ᵐ[μI.prod μI] G := by
    filter_upwards [hae] with uv huv
    have hzu_wv : ‖z * (uv.1 : ℂ)‖ + ‖w * (uv.2 : ℂ)‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg huv.1.1.le, Real.norm_of_nonneg huv.2.1.le]
      have h1 : ‖z‖ * uv.1 ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg z) huv.1.2.le
      have h2 : ‖w‖ * uv.2 ≤ ‖w‖ := mul_le_of_le_one_right (norm_nonneg w) huv.2.2.le
      linarith
    have hsum := ((hasSum_matrixPochhammer_add_prod A hzu_wv).mul_right
      (extMatrixBetaIntegrand B (C - B) X uv.1 *
        extMatrixBetaIntegrand B' (C' - B') X uv.2)).tsum_eq
    have htsum_F : (∑' p : ℕ × ℕ, F p uv) =
        matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A) *
          (extMatrixBetaIntegrand B (C - B) X uv.1 *
            extMatrixBetaIntegrand B' (C' - B') X uv.2) := by
      simpa only [F, smul_mul_assoc, mul_assoc] using hsum
    rw [htsum_F, ← hG_eq uv huv.1 huv.2]
  have hG_int : Integrable G (μI.prod μI) := by
    rw [hprod_eq]
    have hmeas_G : AEStronglyMeasurable G
        ((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1)) := by
      have hcont_pow : ContinuousOn
          (fun uv : ℝ × ℝ ↦ matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A))
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1) := by
        intro uv huv
        have hlt : ‖z * (uv.1 : ℂ) + w * (uv.2 : ℂ)‖ < 1 := by
          calc ‖z * (uv.1 : ℂ) + w * (uv.2 : ℂ)‖
              ≤ ‖z * (uv.1 : ℂ)‖ + ‖w * (uv.2 : ℂ)‖ := norm_add_le _ _
            _ = ‖z‖ * uv.1 + ‖w‖ * uv.2 := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg huv.1.1.le, Real.norm_of_nonneg huv.2.1.le]
            _ ≤ ‖z‖ + ‖w‖ := add_le_add
              (mul_le_of_le_one_right (norm_nonneg z) huv.1.2.le)
              (mul_le_of_le_one_right (norm_nonneg w) huv.2.2.le)
            _ < 1 := hzw
        have hre : 0 < (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)).re := by
          have hsub : 1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ) =
              1 - (z * (uv.1 : ℂ) + w * (uv.2 : ℂ)) := by ring
          rw [hsub, Complex.sub_re, Complex.one_re]
          linarith [Complex.abs_re_le_norm (z * (uv.1 : ℂ) + w * (uv.2 : ℂ)),
            le_abs_self (z * (uv.1 : ℂ) + w * (uv.2 : ℂ)).re]
        have hlin : Continuous (fun p : ℝ × ℝ ↦ 1 - z * (p.1 : ℂ) - w * (p.2 : ℂ)) :=
          (continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp
            continuous_fst))).sub (continuous_const.mul (Complex.continuous_ofReal.comp
              continuous_snd))
        have hlog : ContinuousAt
            (fun p : ℝ × ℝ ↦ Complex.log (1 - z * (p.1 : ℂ) - w * (p.2 : ℂ))) uv :=
          ContinuousAt.comp (g := Complex.log)
            (f := fun p : ℝ × ℝ ↦ 1 - z * (p.1 : ℂ) - w * (p.2 : ℂ))
            (Complex.hasDerivAt_log (Or.inl hre)).continuousAt hlin.continuousAt
        have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
        have hexp_c : ContinuousAt
            (fun p : ℝ × ℝ ↦ NormedSpace.exp
              (Complex.log (1 - z * (p.1 : ℂ) - w * (p.2 : ℂ)) • (-A))) uv :=
          NormedSpace.exp_continuous.continuousAt.comp (hlog.smul continuousAt_const)
        simpa only [matrixPow_def] using hexp_c.continuousWithinAt
      have hcont_b1 : ContinuousOn (fun uv : ℝ × ℝ ↦ extMatrixBetaIntegrand B (C - B) X uv.1)
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1) :=
        (continuousOn_extMatrixBetaIntegrand B (C - B) X).comp continuous_fst.continuousOn
          (fun _ h ↦ h.1)
      have hcont_b2 : ContinuousOn (fun uv : ℝ × ℝ ↦ extMatrixBetaIntegrand B' (C' - B') X uv.2)
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1) :=
        (continuousOn_extMatrixBetaIntegrand B' (C' - B') X).comp continuous_snd.continuousOn
          (fun _ h ↦ h.2)
      have hcont_prod : ContinuousOn
          (fun uv : ℝ × ℝ ↦ matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A) *
            (extMatrixBetaIntegrand B (C - B) X uv.1 *
              extMatrixBetaIntegrand B' (C' - B') X uv.2))
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1) :=
        hcont_pow.mul (hcont_b1.mul hcont_b2)
      refine (hcont_prod.aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo)).congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with uv huv
      exact (hG_eq uv huv.1 huv.2).symm
    let M_A : ℝ := ∑' p : ℕ × ℕ,
      ((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) *
        ‖matrixPochhammer A (p.1 + p.2)‖
    refine IntegrableOn.of_bound (by simp [Measure.prod_prod]) hmeas_G (M_A * (M₁ * M₂)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with uv huv
    rw [hG_eq uv huv.1 huv.2]
    have hu0 : 0 ≤ uv.1 := huv.1.1.le
    have hv0 : 0 ≤ uv.2 := huv.2.1.le
    have hzu_wv : ‖z * (uv.1 : ℂ)‖ + ‖w * (uv.2 : ℂ)‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hu0, Real.norm_of_nonneg hv0]
      linarith [mul_le_of_le_one_right (norm_nonneg z) huv.1.2.le,
        mul_le_of_le_one_right (norm_nonneg w) huv.2.2.le]
    have hpow_le : ‖matrixPow (1 - z * (uv.1 : ℂ) - w * (uv.2 : ℂ)) (-A)‖ ≤ M_A := by
      rw [← (hasSum_matrixPochhammer_add_prod A hzu_wv).tsum_eq]
      have hs1 : Summable (fun p : ℕ × ℕ ↦
          ‖(((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) *
              ((z * (uv.1 : ℂ)) ^ p.1 * (w * (uv.2 : ℂ)) ^ p.2)) •
            matrixPochhammer A (p.1 + p.2)‖) := by
        have h := summable_norm_matrixPochhammer_add_prod A
          (norm_nonneg (z * (uv.1 : ℂ))) (norm_nonneg (w * (uv.2 : ℂ))) hzu_wv
        convert h using 1
        ext p
        rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
          Complex.norm_natCast, Complex.norm_natCast, norm_pow, norm_pow]
      have hs2 : Summable (fun p : ℕ × ℕ ↦
          ((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) *
            ‖matrixPochhammer A (p.1 + p.2)‖) :=
        summable_norm_matrixPochhammer_add_prod A (norm_nonneg z) (norm_nonneg w) hzw
      calc ‖∑' p : ℕ × ℕ,
              (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) *
                  ((z * (uv.1 : ℂ)) ^ p.1 * (w * (uv.2 : ℂ)) ^ p.2)) •
                matrixPochhammer A (p.1 + p.2)‖
          ≤ ∑' p : ℕ × ℕ,
              ‖(((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) *
                  ((z * (uv.1 : ℂ)) ^ p.1 * (w * (uv.2 : ℂ)) ^ p.2)) •
                matrixPochhammer A (p.1 + p.2)‖ := norm_tsum_le_tsum_norm hs1
        _ ≤ M_A := by
          refine hs1.tsum_le_tsum (fun p ↦ ?_) hs2
          simp only [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hu0, Real.norm_of_nonneg hv0, mul_pow]
          have hu1 : uv.1 ^ p.1 ≤ 1 := pow_le_one₀ hu0 huv.1.2.le
          have hv2 : uv.2 ^ p.2 ≤ 1 := pow_le_one₀ hv0 huv.2.2.le
          have hzw_le : ‖z‖ ^ p.1 * uv.1 ^ p.1 * (‖w‖ ^ p.2 * uv.2 ^ p.2) ≤
              ‖z‖ ^ p.1 * 1 * (‖w‖ ^ p.2 * 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by positivity))
              (mul_le_mul_of_nonneg_left hv2 (by positivity)) (by positivity) (by positivity)
          calc (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ *
                (‖z‖ ^ p.1 * uv.1 ^ p.1 * (‖w‖ ^ p.2 * uv.2 ^ p.2)) *
                ‖matrixPochhammer A (p.1 + p.2)‖
              ≤ (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ *
                (‖z‖ ^ p.1 * 1 * (‖w‖ ^ p.2 * 1)) * ‖matrixPochhammer A (p.1 + p.2)‖ := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hzw_le (by positivity)) (norm_nonneg _)
            _ = ((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) *
                ‖matrixPochhammer A (p.1 + p.2)‖ := by ring
    exact le_trans (norm_mul_le _ _)
      (mul_le_mul hpow_le
        (le_trans (norm_mul_le _ _)
          (mul_le_mul (hM₁ uv.1 huv.1) (hM₂ uv.2 huv.2) (norm_nonneg _) hM₁0))
        (norm_nonneg _) (le_trans (norm_nonneg _) hpow_le))
  rw [MeasureTheory.integral_congr_ae hae_eq, MeasureTheory.integral_prod G hG_int]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- **Theorem 3.3:** Euler-type integral representation of the extended Lauricella
hypergeometric matrix function `F_D^(3)(A, B, B', B''; C; z, w, v; X)` for positive stable `X` and
`‖z‖ < 1`, `‖w‖ < 1`, `‖v‖ < 1`. -/
theorem extLauricellaFD3_eq_integral (A B B' B'' C : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) {z w v : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hv : ‖v‖ < 1) :
    extLauricellaFD3 A B B' B'' C X z w v =
      gammaRatio C A *
        ∫ u in (0 : ℝ)..1,
          extMatrixBetaIntegrand A (C - A) X u *
            matrixPow (1 - z * (u : ℂ)) (-B) * matrixPow (1 - w * (u : ℂ)) (-B') *
            matrixPow (1 - v * (u : ℂ)) (-B'') := by
  rw [extLauricellaFD3_def]
  congr 1
  obtain ⟨M, _, hM⟩ := hX.exists_bound_extMatrixBetaIntegrand A (C - A)
  let F : ℕ × ℕ × ℕ → ℝ → Matrix n n ℂ := fun q u ↦
    (((q.1.factorial : ℂ)⁻¹ * (q.2.1.factorial : ℂ)⁻¹ * (q.2.2.factorial : ℂ)⁻¹) *
        ((z * (u : ℂ)) ^ q.1 * (w * (u : ℂ)) ^ q.2.1 * (v * (u : ℂ)) ^ q.2.2)) •
      (extMatrixBetaIntegrand A (C - A) X u *
        matrixPochhammer B q.1 * matrixPochhammer B' q.2.1 * matrixPochhammer B'' q.2.2)
  have hterm_eq : ∀ q : ℕ × ℕ × ℕ,
      (((q.1.factorial : ℂ)⁻¹ * (q.2.1.factorial : ℂ)⁻¹ * (q.2.2.factorial : ℂ)⁻¹) *
          (z ^ q.1 * w ^ q.2.1 * v ^ q.2.2)) •
        (extMatrixBeta (A + ((q.1 + q.2.1 + q.2.2 : ℕ) : ℂ) • 1) (C - A) X *
          matrixPochhammer B q.1 * matrixPochhammer B' q.2.1 * matrixPochhammer B'' q.2.2) =
      ∫ u in Set.Ioo (0 : ℝ) 1, F q u := by
    intro q
    have hint : Integrable
        (extMatrixBetaIntegrand (A + ((q.1 + q.2.1 + q.2.2 : ℕ) : ℂ) • 1) (C - A) X)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand
        (A + ((q.1 + q.2.1 + q.2.2 : ℕ) : ℂ) • 1) (C - A)).1.mono_set Set.Ioo_subset_Ioc_self
    rw [extMatrixBeta_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_matrix_mul_right _ hint,
      integral_matrix_mul_right _ (hint.mul_const _),
      integral_matrix_mul_right _ ((hint.mul_const _).mul_const _),
      ← MeasureTheory.integral_smul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    simp only [F, extMatrixBetaIntegrand_add_nat A (C - A) X (q.1 + q.2.1 + q.2.2) hu.1,
      smul_mul_assoc, smul_smul, mul_pow, pow_add]
    congr 1; ring
  have hF_int : ∀ q : ℕ × ℕ × ℕ, IntegrableOn (F q) (Set.Ioo (0 : ℝ) 1) volume := by
    intro q
    have hint : Integrable
        (extMatrixBetaIntegrand (A + ((q.1 + q.2.1 + q.2.2 : ℕ) : ℂ) • 1) (C - A) X)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand
        (A + ((q.1 + q.2.1 + q.2.2 : ℕ) : ℂ) • 1) (C - A)).1.mono_set Set.Ioo_subset_Ioc_self
    have hscaled := (((hint.mul_const (matrixPochhammer B q.1)).mul_const
      (matrixPochhammer B' q.2.1)).mul_const (matrixPochhammer B'' q.2.2)).smul
      (((q.1.factorial : ℂ)⁻¹ * (q.2.1.factorial : ℂ)⁻¹ * (q.2.2.factorial : ℂ)⁻¹) *
        (z ^ q.1 * w ^ q.2.1 * v ^ q.2.2))
    refine hscaled.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    change (((q.1.factorial : ℂ)⁻¹ * (q.2.1.factorial : ℂ)⁻¹ * (q.2.2.factorial : ℂ)⁻¹) *
        (z ^ q.1 * w ^ q.2.1 * v ^ q.2.2)) •
        (extMatrixBetaIntegrand (A + ((q.1 + q.2.1 + q.2.2 : ℕ) : ℂ) • 1) (C - A) X u *
          matrixPochhammer B q.1 * matrixPochhammer B' q.2.1 *
          matrixPochhammer B'' q.2.2) = F q u
    simp only [F, extMatrixBetaIntegrand_add_nat A (C - A) X (q.1 + q.2.1 + q.2.2) hu.1,
      smul_mul_assoc, smul_smul, mul_pow, pow_add]
    congr 1; ring
  have hbound : Summable (fun q : ℕ × ℕ × ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖F q u‖) := by
    have hmaj : Summable (fun q : ℕ × ℕ × ℕ ↦
        (((q.1.factorial : ℝ)⁻¹ * ‖z‖ ^ q.1 * ‖matrixPochhammer B q.1‖) *
          ((q.2.1.factorial : ℝ)⁻¹ * ‖w‖ ^ q.2.1 * ‖matrixPochhammer B' q.2.1‖) *
          ((q.2.2.factorial : ℝ)⁻¹ * ‖v‖ ^ q.2.2 * ‖matrixPochhammer B'' q.2.2‖)) * M) :=
      (summable_triple_mul_of_nonneg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)
        (summable_norm_matrixPochhammer_mul_pow B (norm_nonneg z) hz)
        (summable_norm_matrixPochhammer_mul_pow B' (norm_nonneg w) hw)
        (summable_norm_matrixPochhammer_mul_pow B'' (norm_nonneg v) hv)).mul_right M
    refine Summable.of_nonneg_of_le (fun q ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun q ↦ ?_) hmaj
    calc ∫ u in Set.Ioo (0 : ℝ) 1, ‖F q u‖
        ≤ ∫ _u in Set.Ioo (0 : ℝ) 1,
            (((q.1.factorial : ℝ)⁻¹ * ‖z‖ ^ q.1 * ‖matrixPochhammer B q.1‖) *
              ((q.2.1.factorial : ℝ)⁻¹ * ‖w‖ ^ q.2.1 * ‖matrixPochhammer B' q.2.1‖) *
              ((q.2.2.factorial : ℝ)⁻¹ * ‖v‖ ^ q.2.2 * ‖matrixPochhammer B'' q.2.2‖)) * M := by
          refine MeasureTheory.setIntegral_mono_on (hF_int q).norm (integrableOn_const (by simp))
            measurableSet_Ioo fun u hu ↦ ?_
          have hu0 : 0 ≤ u := hu.1.le
          simp only [F, norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hu0, mul_pow]
          have hnorm_mat : ‖extMatrixBetaIntegrand A (C - A) X u *
              matrixPochhammer B q.1 * matrixPochhammer B' q.2.1 * matrixPochhammer B'' q.2.2‖ ≤
              M * ‖matrixPochhammer B q.1‖ * ‖matrixPochhammer B' q.2.1‖ *
                ‖matrixPochhammer B'' q.2.2‖ :=
            le_trans (norm_mul_le _ _)
              (mul_le_mul_of_nonneg_right
                (le_trans (norm_mul_le _ _)
                  (mul_le_mul_of_nonneg_right
                    (le_trans (norm_mul_le _ _)
                      (mul_le_mul_of_nonneg_right (hM u hu) (norm_nonneg _)))
                    (norm_nonneg _)))
                (norm_nonneg _))
          have hu1 : u ^ q.1 ≤ 1 := pow_le_one₀ hu0 hu.2.le
          have hu2 : u ^ q.2.1 ≤ 1 := pow_le_one₀ hu0 hu.2.le
          have hu3 : u ^ q.2.2 ≤ 1 := pow_le_one₀ hu0 hu.2.le
          have hzwv_le : ‖z‖ ^ q.1 * u ^ q.1 * (‖w‖ ^ q.2.1 * u ^ q.2.1) *
                (‖v‖ ^ q.2.2 * u ^ q.2.2) ≤
              ‖z‖ ^ q.1 * 1 * (‖w‖ ^ q.2.1 * 1) * (‖v‖ ^ q.2.2 * 1) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by positivity))
                (mul_le_mul_of_nonneg_left hu2 (by positivity)) (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_left hu3 (by positivity)) (by positivity) (by positivity)
          calc (q.1.factorial : ℝ)⁻¹ * (q.2.1.factorial : ℝ)⁻¹ * (q.2.2.factorial : ℝ)⁻¹ *
                (‖z‖ ^ q.1 * u ^ q.1 * (‖w‖ ^ q.2.1 * u ^ q.2.1) * (‖v‖ ^ q.2.2 * u ^ q.2.2)) *
                ‖extMatrixBetaIntegrand A (C - A) X u *
                  matrixPochhammer B q.1 * matrixPochhammer B' q.2.1 *
                  matrixPochhammer B'' q.2.2‖
              ≤ (q.1.factorial : ℝ)⁻¹ * (q.2.1.factorial : ℝ)⁻¹ * (q.2.2.factorial : ℝ)⁻¹ *
                (‖z‖ ^ q.1 * 1 * (‖w‖ ^ q.2.1 * 1) * (‖v‖ ^ q.2.2 * 1)) *
                (M * ‖matrixPochhammer B q.1‖ * ‖matrixPochhammer B' q.2.1‖ *
                  ‖matrixPochhammer B'' q.2.2‖) := by
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left hzwv_le (by positivity))
                  hnorm_mat (norm_nonneg _) (by positivity)
            _ = (((q.1.factorial : ℝ)⁻¹ * ‖z‖ ^ q.1 * ‖matrixPochhammer B q.1‖) *
                ((q.2.1.factorial : ℝ)⁻¹ * ‖w‖ ^ q.2.1 * ‖matrixPochhammer B' q.2.1‖) *
                ((q.2.2.factorial : ℝ)⁻¹ * ‖v‖ ^ q.2.2 * ‖matrixPochhammer B'' q.2.2‖)) * M := by
                ring
      _ = (((q.1.factorial : ℝ)⁻¹ * ‖z‖ ^ q.1 * ‖matrixPochhammer B q.1‖) *
            ((q.2.1.factorial : ℝ)⁻¹ * ‖w‖ ^ q.2.1 * ‖matrixPochhammer B' q.2.1‖) *
            ((q.2.2.factorial : ℝ)⁻¹ * ‖v‖ ^ q.2.2 * ‖matrixPochhammer B'' q.2.2‖)) * M := by simp
  simp_rw [hterm_eq]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hbound]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hzu : ‖z * (u : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z) hu.2.le) hz
  have hwu : ‖w * (u : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg w) hu.2.le) hw
  have hvu : ‖v * (u : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg v) hu.2.le) hv
  have hsumB := hasSum_matrixPochhammer_mul_pow B hzu
  have hsumB' := hasSum_matrixPochhammer_mul_pow B' hwu
  have hsumB'' := hasSum_matrixPochhammer_mul_pow B'' hvu
  have hF_sum : Summable (fun q : ℕ × ℕ × ℕ ↦ F q u) := by
    refine Summable.of_norm ?_
    have hmaj := (summable_triple_mul_of_nonneg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)
      (summable_norm_matrixPochhammer_mul_pow B (norm_nonneg _) hzu)
      (summable_norm_matrixPochhammer_mul_pow B' (norm_nonneg _) hwu)
      (summable_norm_matrixPochhammer_mul_pow B'' (norm_nonneg _) hvu)).mul_left
      ‖extMatrixBetaIntegrand A (C - A) X u‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hmaj
    dsimp only [F]
    rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_inv, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast, norm_pow, norm_pow, norm_pow]
    calc (q.1.factorial : ℝ)⁻¹ * (q.2.1.factorial : ℝ)⁻¹ * (q.2.2.factorial : ℝ)⁻¹ *
          (‖z * (u : ℂ)‖ ^ q.1 * ‖w * (u : ℂ)‖ ^ q.2.1 * ‖v * (u : ℂ)‖ ^ q.2.2) *
          ‖extMatrixBetaIntegrand A (C - A) X u *
            matrixPochhammer B q.1 * matrixPochhammer B' q.2.1 * matrixPochhammer B'' q.2.2‖
        ≤ (q.1.factorial : ℝ)⁻¹ * (q.2.1.factorial : ℝ)⁻¹ * (q.2.2.factorial : ℝ)⁻¹ *
          (‖z * (u : ℂ)‖ ^ q.1 * ‖w * (u : ℂ)‖ ^ q.2.1 * ‖v * (u : ℂ)‖ ^ q.2.2) *
          (‖extMatrixBetaIntegrand A (C - A) X u‖ *
            ‖matrixPochhammer B q.1‖ * ‖matrixPochhammer B' q.2.1‖ *
            ‖matrixPochhammer B'' q.2.2‖) := by
          gcongr
          exact le_trans (norm_mul_le _ _)
            (mul_le_mul_of_nonneg_right
              (le_trans (norm_mul_le _ _)
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
              (norm_nonneg _))
      _ = ‖extMatrixBetaIntegrand A (C - A) X u‖ *
          ((q.1.factorial : ℝ)⁻¹ * ‖z * (u : ℂ)‖ ^ q.1 * ‖matrixPochhammer B q.1‖ *
            ((q.2.1.factorial : ℝ)⁻¹ * ‖w * (u : ℂ)‖ ^ q.2.1 * ‖matrixPochhammer B' q.2.1‖) *
            ((q.2.2.factorial : ℝ)⁻¹ * ‖v * (u : ℂ)‖ ^ q.2.2 * ‖matrixPochhammer B'' q.2.2‖)) := by
          ring
  rw [hF_sum.tsum_prod]
  have hmid : ∀ m : ℕ, (∑' p : ℕ × ℕ, F (m, p) u) =
      (((m.factorial : ℂ)⁻¹ * (z * (u : ℂ)) ^ m) •
        (extMatrixBetaIntegrand A (C - A) X u * matrixPochhammer B m)) *
      matrixPow (1 - w * (u : ℂ)) (-B') * matrixPow (1 - v * (u : ℂ)) (-B'') := by
    intro m
    have hF_m : Summable (fun p : ℕ × ℕ ↦ F (m, p) u) :=
      hF_sum.comp_injective (fun _ _ h ↦ by cases h; rfl)
    rw [hF_m.tsum_prod]
    have hinner : ∀ k : ℕ, (∑' j : ℕ, F (m, k, j) u) =
        (((m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ *
            ((z * (u : ℂ)) ^ m * (w * (u : ℂ)) ^ k)) •
          (extMatrixBetaIntegrand A (C - A) X u *
            matrixPochhammer B m * matrixPochhammer B' k)) *
        matrixPow (1 - v * (u : ℂ)) (-B'') := by
      intro k
      have hmul := hsumB''.mul_left
        (((m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ *
            ((z * (u : ℂ)) ^ m * (w * (u : ℂ)) ^ k)) •
          (extMatrixBetaIntegrand A (C - A) X u *
            matrixPochhammer B m * matrixPochhammer B' k))
      rw [← hmul.tsum_eq]
      congr 1; funext j
      dsimp only [F]
      rw [mul_smul_comm, smul_mul_assoc, smul_smul]
      congr 1; ring
    simp_rw [hinner]
    have hmul2 := (hsumB'.mul_left
      (((m.factorial : ℂ)⁻¹ * (z * (u : ℂ)) ^ m) •
        (extMatrixBetaIntegrand A (C - A) X u * matrixPochhammer B m))).mul_right
      (matrixPow (1 - v * (u : ℂ)) (-B''))
    rw [← hmul2.tsum_eq]
    congr 1; funext k
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1; ring
  simp_rw [hmid]
  have houter := ((hsumB.mul_left (extMatrixBetaIntegrand A (C - A) X u)).mul_right
    (matrixPow (1 - w * (u : ℂ)) (-B'))).mul_right (matrixPow (1 - v * (u : ℂ)) (-B''))
  simpa only [mul_smul_comm, smul_mul_assoc] using houter.tsum_eq

end IntegralRepresentations

end Papers.arxiv_2011_00772
