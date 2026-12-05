module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Richard Lipton, Joël
   Ouaknine, James Worrell, "On the Skolem Problem and Prime Powers", arXiv:2006.07432 (v1),
   https://arxiv.org/abs/2006.07432, DOI: https://doi.org/10.1145/3373207.3404036. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2006_07432.Defs

import PaperLib.NumberTheory.RamificationInertia.PrimeSplitting
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.NormNum.Prime

/-!
# Machine-Checked Counterexamples for Boundary-Case Formalization Notes

Compiling counterexamples on canonical number-field carriers (`K = ℚ`, `𝓞 ℚ`, `AdjoinRoot`)
establishing the exact boundary and quantitative notes documented in `README.md` for Kenison,
Lipton, Ouaknine, and Worrell, *On the Skolem Problem and Prime Powers* (`arXiv:2006.07432v1`),
proved under standard Lean axioms.

## Main declarations

- **Prime-power congruence counterexamples at `k = 0`**:
  - `modp2_counterexample_k_zero` (witnesses the `k = 0` boundary case of Lemma 3.4, L778–779).
  - `modp3_counterexample_k_zero` (witnesses the `k = 0` boundary case of Lemma 4.4, L940–944 &
    L957).
- **Sum-of-prime-powers counterexample when `k_j = 0` is permitted**:
  - `inertiaDeg_rat` (computes `inertiaDeg ℚ p = 1` for every prime `p`).
  - `sump_counterexample_k_zero` (witnesses the `k_j = 0` boundary case of Lemma 4.7 at L1035–1039
    and the ideal-norm divisibility step in the proof of Theorem 4.6 at L1054–1061).
- **Complexity-bound counterexamples** (Section 3.2, L835 & L843):
  - `golden_ratio_exceeds_minpoly_height` (refutes `|λ| ≤ H(λ)` using `φ = (1 + √5) / 2`).
  - `degree_bound_exceeds_m_pow_S` (refutes `[K : ℚ] ≤ m ^ S` using `ℚ(∛2)` at `m = 1, S = 3`).
  - `complexity_bound_needs_u1_ne_zero` (shows `u_1 ≠ 0` is needed for a finite prime bound using
    `u_n = 1 ^ n + (-1) ^ n`).
-/

public section

namespace Papers.arxiv_2006_07432

open Polynomial NumberField
open scoped NumberField

private lemma not_mem_span_of_not_dvd_int {a b : ℤ} (h : ¬ a ∣ b) :
    (b : 𝓞 ℚ) ∉ Ideal.span {(a : 𝓞 ℚ)} := by
  rw [Ideal.mem_span_singleton]
  intro hdvd
  apply h
  simpa [map_intCast] using map_dvd Rat.ringOfIntegersEquiv hdvd

private lemma intCast_ne_zero_ringOfIntegers_rat {a : ℤ} (ha : a ≠ 0) : (a : 𝓞 ℚ) ≠ 0 := by
  intro h
  apply ha
  simpa [map_intCast] using congrArg Rat.ringOfIntegersEquiv h

/-! ### Section 1: Boundary Counterexamples at `k = 0` -/

/-- Counterexample to the integer-coefficient prime-power congruence lemma when `k = 0` is allowed:
for `K = ℚ`, `A = ![X]`, `lam = ![1]`, `p = 2`, `l = 1`, and `k = 0`, we have `v_1 = 0` and
`u_1 = 1`, so `v_1 ^ (2 ^ 0) - u_(1 * 2 ^ 0) = -1 ∉ 2 𝓞 ℚ`. -/
theorem modp2_counterexample_k_zero :
    ∃ (A : Fin 1 → ℤ[X]) (lam : Fin 1 → 𝓞 ℚ),
      (2 : ℕ).Prime ∧
        (simpleIntExpPoly A lam 1) ^ (2 ^ 0) - intExpPoly A lam (1 * 2 ^ 0) ∉
          Ideal.span {(2 : 𝓞 ℚ)} := by
  refine ⟨![Polynomial.X], ![(1 : 𝓞 ℚ)], Nat.prime_two, ?_⟩
  have hval :
      (simpleIntExpPoly (![Polynomial.X]) (![(1 : 𝓞 ℚ)]) 1) ^ (2 ^ 0) -
        intExpPoly (![Polynomial.X]) (![(1 : 𝓞 ℚ)]) (1 * 2 ^ 0) = ((-1 : ℤ) : 𝓞 ℚ) := by
    simp [simpleIntExpPoly_def, intExpPoly_def]
  rw [hval]
  exact not_mem_span_of_not_dvd_int (a := 2) (b := -1) (by omega)

/-- Counterexample to the Galois prime-power congruence lemma when `k = 0` is allowed: over the
Galois number field `ℚ`, the prime `2` is unramified, yet for `A = ![X]`, `lam = ![1]`, `l = 1`,
and `k = 0`, we have `v_1 - u_(1 * 2 ^ (0 * f(2))) = -1 ∉ 2 𝓞 ℚ`. -/
theorem modp3_counterexample_k_zero :
    ∃ (A : Fin 1 → (𝓞 ℚ)[X]) (lam : Fin 1 → 𝓞 ℚ),
      (2 : ℕ).Prime ∧ 2 ∉ NumberField.ramifiedPrimes ℚ ∧
        simpleExpPoly A lam 1 - expPoly A lam (1 * 2 ^ (0 * inertiaDeg ℚ 2)) ∉
          Ideal.span {(2 : 𝓞 ℚ)} := by
  refine ⟨![Polynomial.X], ![(1 : 𝓞 ℚ)], Nat.prime_two, ?_, ?_⟩
  · simp [NumberField.ramifiedPrimes_rat]
  · have hval :
        simpleExpPoly (![Polynomial.X]) (![(1 : 𝓞 ℚ)]) 1 -
          expPoly (![Polynomial.X]) (![(1 : 𝓞 ℚ)]) (1 * 2 ^ (0 * inertiaDeg ℚ 2)) =
            ((-1 : ℤ) : 𝓞 ℚ) := by
      simp [simpleExpPoly_def, expPoly_def]
    rw [hval]
    exact not_mem_span_of_not_dvd_int (a := 2) (b := -1) (by omega)

/-! ### Section 2: Sum-of-Prime-Powers Counterexample when `k_j = 0` Is Permitted -/

/-- Every rational prime `p` has inertial degree `1` in `ℚ`. -/
theorem inertiaDeg_rat (p : ℕ) (hp : p.Prime) : inertiaDeg ℚ p = 1 := by
  rw [inertiaDeg_def]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have _ : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  have hprod :
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 ℚ) *
          (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 ℚ) *
          ((Ideal.span {(p : ℤ)}).primesOver (𝓞 ℚ)).ncard =
        Module.finrank ℚ ℚ :=
    Ideal.ramificationIdxIn_mul_inertiaDegIn_mul_ncard_primesOver ℤ ℚ ℚ (𝓞 ℚ)
      (Ideal.span {(p : ℤ)})
  rw [Module.finrank_self] at hprod
  exact (mul_eq_one.mp (mul_eq_one.mp hprod).1).2

/-- Counterexample to the sum-of-prime-powers congruence lemma and ideal-norm divisibility argument
when zero exponents `k_j = 0` are permitted: over `ℚ` with `A = ![X - 6]`, `lam = ![1]`,
`l = ![1, 1]`, `k = ![1, 0]`, `p = 5`, and `c = 2`, we have `S_1 = 2 ∈ ℒ_2`, `S_5 = 6 ∈ 𝒬'_2(ℚ)`,
`u_(S_5) = 0`, yet `u_(S_5) - v_(S_1) = 6 ∉ 5 𝓞 ℚ` and `5 ∤ N(v_(S_1) 𝓞 ℚ) = 6`. -/
theorem sump_counterexample_k_zero :
    let A : Fin 1 → (𝓞 ℚ)[X] := ![Polynomial.X - Polynomial.C (6 : 𝓞 ℚ)]
    let lam : Fin 1 → 𝓞 ℚ := ![(1 : 𝓞 ℚ)]
    let l : Fin 2 → ℕ := ![1, 1]
    let k : Fin 2 → ℕ := ![1, 0]
    (5 : ℕ).Prime ∧
      5 ∉ NumberField.ramifiedPrimes ℚ ∧
      sumPrimePow ℚ l k 1 = 2 ∧
      sumPrimePow ℚ l k 1 ∈ lSet 2 (simpleExpPoly A lam) ∧
      sumPrimePow ℚ l k 5 = 6 ∧
      sumPrimePow ℚ l k 5 ∈ qSetSumGalois ℚ 2 (simpleExpPoly A lam) ∧
      expPoly A lam (sumPrimePow ℚ l k 5) = 0 ∧
      expPoly A lam (sumPrimePow ℚ l k 5) - simpleExpPoly A lam (sumPrimePow ℚ l k 1) ∉
        Ideal.span {(5 : 𝓞 ℚ)} ∧
      ¬ (5 ∣ (Ideal.span {simpleExpPoly A lam (sumPrimePow ℚ l k 1)}).absNorm) := by
  dsimp only
  set A : Fin 1 → (𝓞 ℚ)[X] := ![Polynomial.X - Polynomial.C (6 : 𝓞 ℚ)]
  set lam : Fin 1 → 𝓞 ℚ := ![(1 : 𝓞 ℚ)]
  set l : Fin 2 → ℕ := ![1, 1]
  set k : Fin 2 → ℕ := ![1, 0]
  have hp5 : (5 : ℕ).Prime := by norm_num
  have hunram : 5 ∉ NumberField.ramifiedPrimes ℚ := by
    simp [NumberField.ramifiedPrimes_rat]
  have hS1 : sumPrimePow ℚ l k 1 = 2 := by
    rw [sumPrimePow_one, Fin.sum_univ_two]
    simp [l]
  have hv2 : simpleExpPoly A lam 2 = ((-6 : ℤ) : 𝓞 ℚ) := by
    simp [simpleExpPoly_def, A, lam]
  have hS1_mem : sumPrimePow ℚ l k 1 ∈ lSet 2 (simpleExpPoly A lam) := by
    rw [hS1, mem_lSet_iff, hv2]
    exact ⟨le_rfl, intCast_ne_zero_ringOfIntegers_rat (by norm_num)⟩
  have hS5 : sumPrimePow ℚ l k 5 = 6 := by
    rw [sumPrimePow_prime l k hp5, inertiaDeg_rat 5 hp5, Fin.sum_univ_two]
    simp [l, k]
  have hS5_mem : sumPrimePow ℚ l k 5 ∈ qSetSumGalois ℚ 2 (simpleExpPoly A lam) := by
    rw [mem_qSetSumGalois_iff]
    refine ⟨2, l, k, 5, hS1_mem, hp5, hunram, ?_, rfl⟩
    intro j
    fin_cases j <;> simp [k]
  have hu6 : expPoly A lam (sumPrimePow ℚ l k 5) = 0 := by
    rw [hS5]
    simp [expPoly_def, A, lam]
  have hdiff :
      expPoly A lam (sumPrimePow ℚ l k 5) - simpleExpPoly A lam (sumPrimePow ℚ l k 1) ∉
        Ideal.span {(5 : 𝓞 ℚ)} := by
    rw [hu6, hS1, hv2]
    have h6 : (0 : 𝓞 ℚ) - ((-6 : ℤ) : 𝓞 ℚ) = ((6 : ℤ) : 𝓞 ℚ) := by push_cast; ring
    rw [h6]
    exact not_mem_span_of_not_dvd_int (a := 5) (b := 6) (by omega)
  have hndvd : ¬ (5 ∣ (Ideal.span {simpleExpPoly A lam (sumPrimePow ℚ l k 1)}).absNorm) := by
    rw [hS1, hv2]
    have hneg : ((-6 : ℤ) : 𝓞 ℚ) = -(6 : 𝓞 ℚ) := by push_cast; ring
    rw [hneg, Ideal.span_singleton_neg]
    have hcast : (6 : 𝓞 ℚ) = ((6 : ℕ) : 𝓞 ℚ) := by norm_num
    rw [hcast, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self,
      pow_one]
    omega
  exact ⟨hp5, hunram, hS1, hS1_mem, hS5, hS5_mem, hu6, hdiff, hndvd⟩

/-! ### Section 3: Complexity-Bound Counterexamples -/

private lemma degree_neg_X_sub_one_lt :
    ((-Polynomial.X - 1 : ℤ[X])).degree < (Polynomial.X ^ 2 : ℤ[X]).degree := by
  have hdeg1 : ((-Polynomial.X : ℤ[X]) - 1).degree ≤ 1 := by
    refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
    · simp
    · exact le_trans Polynomial.degree_one_le (by decide)
  exact lt_of_le_of_lt hdeg1 (by simp)

private lemma monic_golden_poly : (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X]).Monic := by
  have hP : (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X]) =
      Polynomial.X ^ 2 + (-Polynomial.X - 1) := by ring
  rw [hP]
  exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) degree_neg_X_sub_one_lt

private lemma aeval_golden_poly :
    Polynomial.aeval (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)
      (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X]) = 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hreal : ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 = 0 := by nlinarith [hsq]
  simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
  exact_mod_cast hreal

private lemma golden_ratio_minpoly_eq :
    minpoly ℤ (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) = Polynomial.X ^ 2 - Polynomial.X - 1 := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  set P : ℤ[X] := Polynomial.X ^ 2 - Polynomial.X - 1
  have hdegP : P.degree = 2 := by
    have hP : P = Polynomial.X ^ 2 + (-Polynomial.X - 1) := by ring
    rw [hP, Polynomial.degree_add_eq_left_of_degree_lt degree_neg_X_sub_one_lt]
    simp
  refine (minpoly.unique' ℤ (φ : ℂ) monic_golden_poly aeval_golden_poly ?_).symm
  intro q hq
  rw [hdegP] at hq
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  · refine Or.inr fun hqroot ↦ ?_
    have hnat : q.natDegree ≤ 1 := by
      have hlt : (q.natDegree : WithBot ℕ) < 2 := by rwa [← Polynomial.degree_eq_natDegree hq0]
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
    have hqeq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hnat
    have hevC : (q.coeff 1 : ℂ) * (φ : ℂ) + (q.coeff 0 : ℂ) = 0 := by
      rw [hqeq] at hqroot
      simpa using hqroot
    have hevR : (q.coeff 1 : ℝ) * φ + (q.coeff 0 : ℝ) = 0 := by exact_mod_cast hevC
    by_cases hb : q.coeff 1 = 0
    · have ha : q.coeff 0 = 0 := by
        rw [hb] at hevR
        simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at hevR
        exact hevR
      exact hq0 (by rw [hqeq, hb, ha]; simp)
    · have hirr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by norm_num)
      have hbR : (q.coeff 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have hsqrt :
          Real.sqrt 5 = (((-2 * q.coeff 0 - q.coeff 1 : ℤ) / (q.coeff 1 : ℤ) : ℚ) : ℝ) := by
        push_cast
        field_simp [hbR]
        dsimp [φ] at hevR
        linarith
      exact hirr ⟨(-2 * q.coeff 0 - q.coeff 1 : ℤ) / (q.coeff 1 : ℤ), hsqrt.symm⟩

/-- Golden-ratio counterexample to the height bound `|λ| ≤ H(λ)`: for the golden ratio
`φ = (1 + √5) / 2`, its minimal polynomial over `ℤ` is `P = X ^ 2 - X - 1`, which is monic with
all coefficients having absolute value at most `1` (height `1`), while `1 < ‖(φ : ℂ)‖`. -/
theorem golden_ratio_exceeds_minpoly_height :
    let P : ℤ[X] := Polynomial.X ^ 2 - Polynomial.X - 1
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    P.Monic ∧
      Polynomial.aeval (φ : ℂ) P = 0 ∧
      minpoly ℤ (φ : ℂ) = P ∧
      (∀ i, (P.coeff i).natAbs ≤ 1) ∧
      (1 : ℝ) < ‖(φ : ℂ)‖ := by
  dsimp only
  set P : ℤ[X] := Polynomial.X ^ 2 - Polynomial.X - 1
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hcoeff : ∀ i, (P.coeff i).natAbs ≤ 1 := by
    intro i
    match i with
    | 0 => simp [P, Polynomial.coeff_X]
    | 1 => simp [P, Polynomial.coeff_X, Polynomial.coeff_one]
    | 2 => simp [P, Polynomial.coeff_X, Polynomial.coeff_one]
    | n + 3 =>
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hnorm : (1 : ℝ) < ‖(φ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hgt : (1 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hφ : (1 : ℝ) < φ := by dsimp [φ]; linarith
    rw [abs_of_pos (by linarith)]
    exact hφ
  exact ⟨monic_golden_poly, aeval_golden_poly, golden_ratio_minpoly_eq, hcoeff, hnorm⟩

private lemma degree_neg_two_lt_cube {R : Type*} [CommRing R] [Nontrivial R] :
    ((-2 : R[X])).degree < (Polynomial.X ^ 3 : R[X]).degree := by
  have hC : (-2 : R[X]) = Polynomial.C (-2 : R) := by rw [map_neg, map_ofNat]
  rw [hC]
  exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)

private lemma monic_X_cube_sub_two_int : (Polynomial.X ^ 3 - 2 : ℤ[X]).Monic := by
  have hf : (Polynomial.X ^ 3 - 2 : ℤ[X]) = Polynomial.X ^ 3 + (-2 : ℤ[X]) := by ring
  rw [hf]
  exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 3) degree_neg_two_lt_cube

private lemma irreducible_X_cube_sub_two_int : Irreducible (Polynomial.X ^ 3 - 2 : ℤ[X]) := by
  set f : ℤ[X] := Polynomial.X ^ 3 - 2
  set P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have h2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hP : P.IsPrime := (Ideal.span_singleton_prime h2Z.ne_zero).mpr h2Z
  have hdeg : f.degree = 3 := by
    have hf : f = Polynomial.X ^ 3 + (-2 : ℤ[X]) := by ring
    rw [hf, Polynomial.degree_add_eq_left_of_degree_lt degree_neg_two_lt_cube]
    simp
  have hfl : f.leadingCoeff ∉ P := by
    rw [monic_X_cube_sub_two_int.leadingCoeff, Ideal.mem_span_singleton]
    omega
  have hfP : ∀ n : ℕ, (n : WithBot ℕ) < f.degree → f.coeff n ∈ P := by
    intro n hn
    rw [hdeg] at hn
    have hlt : n < 3 := WithBot.coe_lt_coe.mp hn
    interval_cases n
    · rw [show f.coeff 0 = -2 by simp [f], Ideal.mem_span_singleton]
      exact ⟨-1, by norm_num⟩
    · rw [show f.coeff 1 = 0 by simp [f]]
      exact P.zero_mem
    · rw [show f.coeff 2 = 0 by simp [f]]
      exact P.zero_mem
  have h0 : f.coeff 0 ∉ P ^ 2 := by
    rw [show f.coeff 0 = -2 by simp [f], Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    omega
  exact Polynomial.irreducible_of_eisenstein_criterion hP hfl hfP
    (by rw [hdeg]; decide) h0 monic_X_cube_sub_two_int.isPrimitive

/-- Degree-bound counterexample to `[K : ℚ] ≤ m ^ S` at `m = 1` and `S = 3`: the monic polynomial
`X ^ 3 - 2 ∈ ℤ[X]` has degree `3 ≤ 3` and is irreducible over `ℚ`, so the cubic number field
`K = AdjoinRoot (X ^ 3 - 2 : ℚ[X])` has `Module.finrank ℚ K = 3 > 1 ^ 3`. -/
theorem degree_bound_exceeds_m_pow_S :
    let P : ℤ[X] := Polynomial.X ^ 3 - 2
    let Pq : ℚ[X] := Polynomial.X ^ 3 - 2
    P.Monic ∧
      Irreducible Pq ∧
      Pq.natDegree ≤ 3 ∧
      Module.finrank ℚ (AdjoinRoot Pq) = 3 ∧
      1 ^ 3 < Module.finrank ℚ (AdjoinRoot Pq) := by
  dsimp only
  set P : ℤ[X] := Polynomial.X ^ 3 - 2
  set Pq : ℚ[X] := Polynomial.X ^ 3 - 2
  have hmap : P.map (Int.castRingHom ℚ) = Pq := by simp [P, Pq]
  have hirr : Irreducible Pq := by
    rw [← hmap]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      monic_X_cube_sub_two_int.isPrimitive).mp irreducible_X_cube_sub_two_int
  have hnatDeg : Pq.natDegree = 3 := by
    have hPq : Pq = Polynomial.X ^ 3 + (-2 : ℚ[X]) := by ring
    rw [hPq, Polynomial.natDegree_add_eq_left_of_degree_lt degree_neg_two_lt_cube,
      Polynomial.natDegree_X_pow]
  have hfinrank : Module.finrank ℚ (AdjoinRoot Pq) = 3 := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hirr.ne_zero), Fintype.card_fin,
      hnatDeg]
  exact ⟨monic_X_cube_sub_two_int, hirr, hnatDeg.le, hfinrank, by omega⟩

/-- Counterexample showing that the double-exponential prime bound requires `u_1 ≠ 0`: over `ℚ`,
the simple exponential polynomial `u_n = 1 ^ n + (-1) ^ n` has distinct algebraic integer roots
`1 ≠ -1`, vanishes at `n = 1`, and vanishes at every odd prime `p`, hence at arbitrarily large
primes. -/
theorem complexity_bound_needs_u1_ne_zero :
    let A : Fin 2 → ℤ := ![1, 1]
    let lam : Fin 2 → 𝓞 ℚ := ![1, -1]
    lam 0 ≠ lam 1 ∧
      constIntExpPoly A lam 1 = 0 ∧
      ∀ B : ℕ, ∃ p > B, p.Prime ∧ constIntExpPoly A lam p = 0 := by
  dsimp only
  set A : Fin 2 → ℤ := ![1, 1]
  set lam : Fin 2 → 𝓞 ℚ := ![1, -1]
  have hne : lam 0 ≠ lam 1 := by
    intro h
    have h1 : (1 : 𝓞 ℚ) = -1 := by simpa [lam] using h
    have h2 : ((2 : ℤ) : 𝓞 ℚ) = 0 := by
      have hadd : (1 : 𝓞 ℚ) + 1 = 0 := by linear_combination h1
      norm_cast at hadd
    exact intCast_ne_zero_ringOfIntegers_rat (by norm_num) h2
  have hu1 : constIntExpPoly A lam 1 = 0 := by
    rw [constIntExpPoly_def, Fin.sum_univ_two]
    simp [A, lam]
  refine ⟨hne, hu1, ?_⟩
  intro B
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max (B + 1) 3)
  have hgt : p > B := lt_of_lt_of_le (Nat.lt_succ_self B) (le_trans (le_max_left _ _) hge)
  have hne2 : p ≠ 2 := by
    have : 3 ≤ p := le_trans (le_max_right _ _) hge
    omega
  have hodd : Odd p := hp.odd_of_ne_two hne2
  refine ⟨p, hgt, hp, ?_⟩
  rw [constIntExpPoly_def, Fin.sum_univ_two]
  simp [A, lam, hodd.neg_one_pow]

end Papers.arxiv_2006_07432
