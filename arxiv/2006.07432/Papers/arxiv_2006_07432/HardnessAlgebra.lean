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

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic

import PaperLib.Algebra.LinearRecurrence.Closure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.PrimeCounting

/-!
# Number-Theoretic Ingredients, Cyclotomic LRS Carrier, and Subset-Sum Selector Reductions

Algebraic and number-theoretic foundations for the hardness reductions in Kenison, Lipton,
Ouaknine, and Worrell, *On the Skolem Problem and Prime Powers* (`arXiv:2006.07432v1`),
proved under standard Lean axioms.

## Main declarations

- **Number-theoretic prerequisites**:
  - `chinese_remainder_fin`: finite-family Chinese Remainder Theorem on `Fin m → ℕ`.
  - `dirichlet_primes_in_ap`: Dirichlet's theorem on primes of the form `l * q + r`.
  - `crt_dirichlet_distinct_primes`: combined CRT and Dirichlet corollary for distinct primes.
  - `nth_prime_le_poly`, `nth_odd_prime_eq`, `oddPrime`, `oddPrime_le_poly`: explicit quadratic
    Chebyshev upper bound on the `k`-th prime and `k`-th odd prime.
- **Cyclotomic linear recurrence carrier & selector polynomials**:
  - `IsCyclotomicRecurrence`, `CyclotomicLRS`, `CyclotomicLRS.seq`.
  - `primeSumPoly`, `prodPrimeSumPoly`, `cyclotomicSelectorPoly`,
    `isCyclotomicRecurrence_ofMonic_cyclotomicSelectorPoly`, `isSolution_of_periodic_comb`.
- **Decision languages & Subset-Sum selector reductions**:
  - `subsetSumLanguage`, `cyclotomicSkolemLanguage`, `primeCyclotomicSkolemLanguage`,
    `oddPrimeCyclotomicSkolemLanguage`.
  - `selectorZero`, `firstPrimes`, `subsetSumSeq`, `subsetSumCyclotomicLRS`,
    `exists_subsetSumSeq_eq_zero_iff`, `subsetSumCyclotomicLRS_mem_iff`.
  - `selectorOne`, `firstOddPrimes`, `primeSubsetSumSeq`, `primeSubsetSumCyclotomicLRS`,
    `exists_odd_prime_tau_eq_zero_iff`, `exists_prime_tau_eq_zero_iff`,
    `primeSubsetSumCyclotomicLRS_mem_odd_iff`, `primeSubsetSumCyclotomicLRS_mem_iff`.

## Source correspondence

- `Skolem-arXiv2020.tex` (`arXiv:2006.07432v1`), Section 5:
  Theorem 5.1 (CRT), Theorem 5.2 (Dirichlet), Corollary 5.3,
  Lemma 5.5, and Lemma 5.7.
-/

public section

namespace Papers.arxiv_2006_07432

open Polynomial

/-! ### Section 1: Chinese Remainder Theorem, Dirichlet's Theorem, and Distinct-Prime Corollary -/

/-- For a pairwise coprime family `n : Fin m → ℕ` of positive integers and integer target residues
`a : Fin m → ℤ`, there exists a unique natural number `r < ∏ k, n k` satisfying
`(r : ℤ) ≡ a k [ZMOD (n k : ℤ)]` for every `k : Fin m`. -/
theorem chinese_remainder_fin {m : ℕ} (n : Fin m → ℕ) (hn_pos : ∀ k, 0 < n k)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j)) (a : Fin m → ℤ) :
    ∃! r : ℕ, r < (∏ k : Fin m, n k) ∧ ∀ k : Fin m, (r : ℤ) ≡ a k [ZMOD (n k : ℤ)] := by
  induction m with
  | zero =>
    refine ⟨0, ⟨by simp, fun k ↦ Fin.elim0 k⟩, ?_⟩
    rintro y ⟨hy, _⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.lt_one_iff] at hy
    exact hy
  | succ m ih =>
    let n' : Fin m → ℕ := fun i ↦ n i.succ
    let a' : Fin m → ℤ := fun i ↦ a i.succ
    have hn'_pos : ∀ i, 0 < n' i := fun i ↦ hn_pos i.succ
    have hcop' : Pairwise fun i j ↦ Nat.Coprime (n' i) (n' j) :=
      fun _ _ hij ↦ hcop ((Fin.succ_injective m).ne hij)
    obtain ⟨r', ⟨hr'_lt, hr'_mod⟩, hr'_uniq⟩ := ih n' hn'_pos hcop' a'
    let P' : ℕ := ∏ i : Fin m, n' i
    have hP'_pos : 0 < P' := Finset.prod_pos fun i _ ↦ hn'_pos i
    have hn0_pos : 0 < n 0 := hn_pos 0
    have hcop0 : Nat.Coprime (n 0) P' :=
      Nat.coprime_prod_right_iff.mpr fun i _ ↦ hcop (Fin.succ_ne_zero i).symm
    let a0 : ℕ := (a 0 % (n 0 : ℤ)).toNat
    have ha0_mod : (a0 : ℤ) ≡ a 0 [ZMOD (n 0 : ℤ)] := by
      have hnonneg : 0 ≤ a 0 % (n 0 : ℤ) :=
        Int.emod_nonneg (a 0) (Int.natCast_ne_zero.mpr hn0_pos.ne')
      rw [Int.toNat_of_nonneg hnonneg]
      exact Int.mod_modEq (a 0) (n 0 : ℤ)
    let cr := Nat.chineseRemainder hcop0 a0 r'
    refine ⟨cr.1, ⟨?_, ?_⟩, ?_⟩
    · rw [Fin.prod_univ_succ]
      exact Nat.chineseRemainder_lt_mul hcop0 a0 r' hn0_pos.ne' hP'_pos.ne'
    · refine Fin.forall_fin_succ.mpr ⟨(Int.natCast_modEq_iff.mpr cr.2.1).trans ha0_mod, fun i ↦ ?_⟩
      have hdvd : n' i ∣ P' := Finset.dvd_prod_of_mem n' (Finset.mem_univ i)
      exact (Int.natCast_modEq_iff.mpr (cr.2.2.of_dvd hdvd)).trans (hr'_mod i)
    · rintro y ⟨hy_lt, hy_mod⟩
      rw [Fin.prod_univ_succ] at hy_lt
      have hy0 : y ≡ a0 [MOD n 0] :=
        Int.natCast_modEq_iff.mp ((hy_mod 0).trans ha0_mod.symm)
      have hy_rem_eq : y % P' = r' := by
        refine hr'_uniq (y % P') ⟨Nat.mod_lt y hP'_pos, fun i ↦ ?_⟩
        have hdvd : n' i ∣ P' := Finset.dvd_prod_of_mem n' (Finset.mem_univ i)
        have hmod_nat : y % P' ≡ y [MOD n' i] := (Nat.mod_modEq y P').of_dvd hdvd
        exact (Int.natCast_modEq_iff.mpr hmod_nat).trans (hy_mod i.succ)
      have hyP' : y ≡ r' [MOD P'] := by
        rw [← hy_rem_eq]
        exact (Nat.mod_modEq y P').symm
      have huniq_mod : y ≡ cr.1 [MOD n 0 * P'] :=
        Nat.chineseRemainder_modEq_unique hcop0 hy0 hyP'
      have hcr_lt : cr.1 < n 0 * P' :=
        Nat.chineseRemainder_lt_mul hcop0 a0 r' hn0_pos.ne' hP'_pos.ne'
      rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hcr_lt] at huniq_mod
      exact huniq_mod

/-- For coprime positive integers `q` and `r`, infinitely many natural numbers `l` yield a prime
of the form `l * q + r`. -/
theorem dirichlet_primes_in_ap {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime q r) :
    {l : ℕ | (l * q + r).Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  have h1 : N * q ≤ N * q * r := Nat.le_mul_of_pos_right (N * q) hr
  have h2 : r ≤ q * r := Nat.le_mul_of_pos_left r hq
  have hbound : N * q + r ≤ (N + 1) * q * r := by
    calc
      N * q + r ≤ N * q * r + q * r := Nat.add_le_add h1 h2
      _ = (N + 1) * q * r := by ring
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq ((N + 1) * q * r) hq.ne' hcop.symm
  have hp_gt' : N * q + r < p := lt_of_le_of_lt hbound hp_gt
  have hr_le : r ≤ p := by omega
  have hdvd : q ∣ p - r := (Nat.modEq_iff_dvd' hr_le).mp hp_mod.symm
  refine ⟨(p - r) / q, ?_, ?_⟩
  · change ((p - r) / q * q + r).Prime
    rw [Nat.div_mul_cancel hdvd, Nat.sub_add_cancel hr_le]
    exact hp_prime
  · have hmul_lt : N * q < (p - r) / q * q := by
      rw [Nat.div_mul_cancel hdvd]
      omega
    exact (Nat.mul_lt_mul_right hq).mp hmul_lt

/-- For a family `p : Fin m → ℕ` of distinct primes with product `P = ∏ k, p k` and integer
residues `a : Fin m → ℤ`, there is a unique natural number `r < P` with
`(r : ℤ) ≡ a k [ZMOD (p k : ℤ)]` for all `k`, and whenever `Nat.Coprime r P`, infinitely many
natural numbers `l` make `l * P + r` prime. -/
theorem crt_dirichlet_distinct_primes {m : ℕ} (p : Fin m → ℕ) (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) (a : Fin m → ℤ) :
    (∃! r : ℕ, r < (∏ k : Fin m, p k) ∧ ∀ k : Fin m, (r : ℤ) ≡ a k [ZMOD (p k : ℤ)]) ∧
      (∀ r : ℕ, r < (∏ k : Fin m, p k) → Nat.Coprime r (∏ k : Fin m, p k) →
        {l : ℕ | (l * (∏ k : Fin m, p k) + r).Prime}.Infinite) := by
  have hp_pos : ∀ k, 0 < p k := fun k ↦ (hp k).pos
  have hcop : Pairwise fun i j ↦ Nat.Coprime (p i) (p j) :=
    fun i j hij ↦ (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)
  refine ⟨chinese_remainder_fin p hp_pos hcop a, ?_⟩
  intro r hr_lt hcop_rP
  cases m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hr_lt ⊢
    have hr0 : r = 0 := Nat.lt_one_iff.mp hr_lt
    subst hr0
    simpa using Nat.infinite_setOfPred_prime
  | succ m =>
    let P := ∏ k : Fin (m + 1), p k
    have hP_pos : 0 < P := Finset.prod_pos fun k _ ↦ hp_pos k
    have hdvd0 : p 0 ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ 0)
    have hP_ge_two : 2 ≤ P := le_trans (hp 0).two_le (Nat.le_of_dvd hP_pos hdvd0)
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have hP1 : P = 1 := (Nat.coprime_zero_left P).mp hcop_rP
        omega
      · exact hr_pos
    exact dirichlet_primes_in_ap hP_pos hr_pos hcop_rP.symm

/-! ### Section 2: Quadratic Chebyshev Bound on the `k`-th Prime and Odd Primes -/

/-- Explicit quadratic upper bound `p_k ≤ 16 * (k + 2) ^ 2` on the `k`-th prime
(`0`-indexed via `Nat.nth Nat.Prime`). -/
theorem nth_prime_le_poly (k : ℕ) : Nat.nth Nat.Prime k ≤ 16 * (k + 2) ^ 2 := by
  let N : ℕ := 16 * (k + 2) ^ 2
  have hN4 : 4 ≤ N := by
    have hk : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 (k + 2) (by omega)
    dsimp [N]
    omega
  have hpi : (N : ℝ) * Real.log 2 / Real.log (N : ℝ) ≤ (Nat.primeCounting N : ℝ) :=
    Chebyshev.pi_ge_of_four_le hN4
  let t : ℝ := (k : ℝ) + 2
  have ht_pos : 0 < t := by positivity
  have h4t_gt_one : 1 < 4 * t := by dsimp [t]; linarith
  have hN_cast : (N : ℝ) = (4 * t) ^ 2 := by dsimp [N, t]; push_cast; ring
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    rw [hN_cast, Real.log_pow]
    positivity [Real.log_pos h4t_gt_one]
  have hlog_le : Real.log (N : ℝ) ≤ 8 * t := by
    rw [hN_cast, Real.log_pow]
    push_cast
    linarith [Real.log_le_self (by positivity : 0 ≤ 4 * t)]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ht_le_div : t ≤ (N : ℝ) * Real.log 2 / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hmul1 : t * Real.log (N : ℝ) ≤ 8 * t ^ 2 := by nlinarith
    have hmul2 : 8 * t ^ 2 ≤ (N : ℝ) * Real.log 2 := by rw [hN_cast]; nlinarith
    exact le_trans hmul1 hmul2
  have hk_le_pi : k + 2 ≤ Nat.primeCounting N := by
    have hcast : ((k + 2 : ℕ) : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
      have ht_eq : ((k + 2 : ℕ) : ℝ) = t := by dsimp [t]; push_cast; ring
      rw [ht_eq]
      exact le_trans ht_le_div hpi
    exact Nat.cast_le.mp hcast
  by_contra! hlt
  have hle_sub : N ≤ Nat.nth Nat.Prime k - 1 := by omega
  have hmono : Nat.primeCounting N ≤ Nat.primeCounting (Nat.nth Nat.Prime k - 1) :=
    Nat.monotone_primeCounting hle_sub
  rw [Nat.primeCounting_sub_one, Nat.primeCounting'_nth_eq] at hmono
  omega

/-- The `k`-th odd prime (`0`-indexed), given by `Nat.nth Nat.Prime (k + 1)`. -/
noncomputable def oddPrime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k + 1)

theorem oddPrime_def (k : ℕ) : oddPrime k = Nat.nth Nat.Prime (k + 1) := by rfl

theorem oddPrime_prime (k : ℕ) : (oddPrime k).Prime :=
  Nat.prime_nth_prime (k + 1)

theorem oddPrime_three_le (k : ℕ) : 3 ≤ oddPrime k := by
  rw [oddPrime_def, ← Nat.nth_prime_one_eq_three]
  exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (Nat.le_add_left 1 k)

theorem oddPrime_odd (k : ℕ) : Odd (oddPrime k) := by
  have h3 := oddPrime_three_le k
  exact (oddPrime_prime k).odd_of_ne_two (by omega)

theorem oddPrime_strictMono : StrictMono oddPrime :=
  fun _ _ h ↦ (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.add_lt_add_right h 1)

theorem oddPrime_le_poly (k : ℕ) : oddPrime k ≤ 16 * (k + 3) ^ 2 := by
  simpa [oddPrime_def, add_assoc] using nth_prime_le_poly (k + 1)

/-- `Nat.nth` enumeration of odd primes agrees with shifting `Nat.nth Nat.Prime` by `1`. -/
theorem nth_odd_prime_eq (k : ℕ) :
    Nat.nth (fun p ↦ p.Prime ∧ Odd p) k = Nat.nth Nat.Prime (k + 1) := by
  let P : ℕ → Prop := fun p ↦ p.Prime ∧ Odd p
  have hmem : ∀ j, P (oddPrime j) := fun j ↦ ⟨oddPrime_prime j, oddPrime_odd j⟩
  have hinf : (Set.ofPred P).Infinite :=
    Set.infinite_of_injective_forall_mem oddPrime_strictMono.injective hmem
  have hsurj : ∀ p, P p → ∃ m, oddPrime m = p := by
    rintro p ⟨hp_prime, hp_odd⟩
    have hp_range : p ∈ Set.range (Nat.nth Nat.Prime) := by
      rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
      exact hp_prime
    rcases hp_range with ⟨m, rfl⟩
    cases m with
    | zero =>
      rw [Nat.nth_prime_zero_eq_two] at hp_odd
      exact absurd hp_odd (by decide)
    | succ m => exact ⟨m, by rw [oddPrime_def]⟩
  suffices h : ∀ n, Nat.nth P n = oddPrime n by rw [h k, oddPrime_def]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine (Nat.isLeast_nth_of_infinite hinf n).unique ⟨⟨hmem n, fun j hj ↦ ?_⟩, ?_⟩
    · rw [ih j hj]
      exact oddPrime_strictMono hj
    · rintro x ⟨hxP, hx_gt⟩
      obtain ⟨m, rfl⟩ := hsurj x hxP
      by_contra! hmn
      have hlt_idx : m < n := oddPrime_strictMono.lt_iff_lt.mp hmn
      have hlt := hx_gt m hlt_idx
      rw [ih m hlt_idx] at hlt
      exact lt_irrefl _ hlt

/-! ### Section 3: Cyclotomic Linear Recurrence Carrier and Selector Polynomials -/

/-- An integer linear recurrence `E` is *cyclotomic* if every complex root of its characteristic
polynomial `E.charPoly` is a root of unity. -/
def IsCyclotomicRecurrence (E : LinearRecurrence ℤ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z E.charPoly = 0 → ∃ n : ℕ, 0 < n ∧ z ^ n = 1

theorem isCyclotomicRecurrence_def (E : LinearRecurrence ℤ) :
    IsCyclotomicRecurrence E =
      (∀ z : ℂ, Polynomial.aeval z E.charPoly = 0 → ∃ n : ℕ, 0 < n ∧ z ^ n = 1) := by rfl

@[simp]
theorem isCyclotomicRecurrence_iff {E : LinearRecurrence ℤ} :
    IsCyclotomicRecurrence E ↔
      ∀ z : ℂ, Polynomial.aeval z E.charPoly = 0 → ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by rfl

/-- Bundle representing an integer cyclotomic linear recurrence sequence via its recurrence,
initial values, and proof that all characteristic roots are roots of unity. -/
@[ext]
structure CyclotomicLRS where
  /-- Underlying integer linear recurrence. -/
  recurrence : LinearRecurrence ℤ
  /-- Initial values of length `recurrence.order`. -/
  init : Fin recurrence.order → ℤ
  /-- Every complex root of `recurrence.charPoly` is a root of unity. -/
  isCyclotomic : IsCyclotomicRecurrence recurrence

/-- The integer sequence `ℕ → ℤ` generated by a `CyclotomicLRS` instance. -/
def CyclotomicLRS.seq (L : CyclotomicLRS) : ℕ → ℤ :=
  L.recurrence.mkSol L.init

theorem CyclotomicLRS.seq_def (L : CyclotomicLRS) : L.seq = L.recurrence.mkSol L.init := by rfl

theorem CyclotomicLRS.seq_isSolution (L : CyclotomicLRS) : L.recurrence.IsSolution L.seq :=
  L.recurrence.is_sol_mkSol L.init

@[simp]
theorem CyclotomicLRS.seq_init (L : CyclotomicLRS) (i : Fin L.recurrence.order) :
    L.seq i = L.init i :=
  L.recurrence.mkSol_eq_init L.init i

theorem CyclotomicLRS.eq_seq_of_isSolution {L : CyclotomicLRS} {u : ℕ → ℤ}
    (hu : L.recurrence.IsSolution u) (hinit : ∀ i : Fin L.recurrence.order, u i = L.init i) :
    L.seq = u :=
  (L.recurrence.eq_mk_of_is_sol_of_eq_init' hu hinit).symm

private lemma monic_X_sub_one_int : (Polynomial.X - 1 : ℤ[X]).Monic := by
  simpa using Polynomial.monic_X_sub_C (1 : ℤ)

private lemma natDegree_X_sub_one_int : (Polynomial.X - 1 : ℤ[X]).natDegree = 1 := by
  simpa using Polynomial.natDegree_X_sub_C (1 : ℤ)

private lemma monic_X_pow_sub_one_int {p : ℕ} (hp : 0 < p) :
    (Polynomial.X ^ p - 1 : ℤ[X]).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hp.ne'

/-- Geometric sum polynomial `1 + X + ⋯ + X ^ (p - 1)` over `ℤ`. -/
noncomputable def primeSumPoly (p : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range p, Polynomial.X ^ j

theorem primeSumPoly_def (p : ℕ) :
    primeSumPoly p = ∑ j ∈ Finset.range p, Polynomial.X ^ j := by rfl

@[simp]
theorem coeff_primeSumPoly (p k : ℕ) :
    (primeSumPoly p).coeff k = if k < p then 1 else 0 := by
  rw [primeSumPoly_def]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_X_pow]
    split_ifs <;> omega

theorem coeff_primeSumPoly_nonneg (p k : ℕ) : 0 ≤ (primeSumPoly p).coeff k := by
  rw [coeff_primeSumPoly]
  split_ifs <;> norm_num

@[simp]
theorem eval_one_primeSumPoly (p : ℕ) : (primeSumPoly p).eval 1 = p := by
  simp [primeSumPoly_def]

theorem mul_primeSumPoly (p : ℕ) :
    (Polynomial.X - 1) * primeSumPoly p = Polynomial.X ^ p - 1 := by
  rw [mul_comm, primeSumPoly_def]
  simpa using geom_sum_mul (Polynomial.X : ℤ[X]) p

theorem primeSumPoly_natDegree {p : ℕ} (hp : 0 < p) :
    (primeSumPoly p).natDegree = p - 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_primeSumPoly]
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)
  · rw [coeff_primeSumPoly, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : p - 1 < p) h]
    exact one_ne_zero

theorem primeSumPoly_monic {p : ℕ} (hp : 0 < p) : (primeSumPoly p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, primeSumPoly_natDegree hp, coeff_primeSumPoly]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : p - 1 < p) h

/-- Product `∏ p ∈ ps, primeSumPoly p` of geometric sum polynomials over a list of periods. -/
noncomputable def prodPrimeSumPoly (ps : List ℕ) : ℤ[X] :=
  (ps.map primeSumPoly).prod

theorem prodPrimeSumPoly_def (ps : List ℕ) :
    prodPrimeSumPoly ps = (ps.map primeSumPoly).prod := by rfl

@[simp]
theorem prodPrimeSumPoly_nil : prodPrimeSumPoly [] = 1 := by rfl

@[simp]
theorem prodPrimeSumPoly_cons (p : ℕ) (ps : List ℕ) :
    prodPrimeSumPoly (p :: ps) = primeSumPoly p * prodPrimeSumPoly ps := by rfl

theorem prodPrimeSumPoly_monic {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) :
    (prodPrimeSumPoly ps).Monic := by
  induction ps with
  | nil => exact Polynomial.monic_one
  | cons p ps ih =>
    rw [prodPrimeSumPoly_cons]
    exact (primeSumPoly_monic (hps p List.mem_cons_self)).mul
      (ih fun q hq ↦ hps q (List.mem_cons_of_mem p hq))

theorem prodPrimeSumPoly_natDegree {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) :
    (prodPrimeSumPoly ps).natDegree = (ps.map (· - 1)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 0 < p := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, 0 < q := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    rw [prodPrimeSumPoly_cons, List.map_cons, List.sum_cons,
      (primeSumPoly_monic hp).natDegree_mul (prodPrimeSumPoly_monic hps'),
      primeSumPoly_natDegree hp, ih hps']

theorem coeff_prodPrimeSumPoly_nonneg (ps : List ℕ) :
    ∀ k : ℕ, 0 ≤ (prodPrimeSumPoly ps).coeff k := by
  induction ps with
  | nil =>
    intro k
    rw [prodPrimeSumPoly_nil, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | cons p ps ih =>
    intro k
    rw [prodPrimeSumPoly_cons, Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (coeff_primeSumPoly_nonneg p ij.1) (ih ij.2)

@[simp]
theorem eval_one_prodPrimeSumPoly (ps : List ℕ) :
    (prodPrimeSumPoly ps).eval 1 = (ps.prod : ℤ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [prodPrimeSumPoly_cons, List.prod_cons, Polynomial.eval_mul,
      eval_one_primeSumPoly, ih, Nat.cast_mul]

theorem coeff_prodPrimeSumPoly_le_prod (ps : List ℕ) (k : ℕ) :
    (prodPrimeSumPoly ps).coeff k ≤ (ps.prod : ℤ) := by
  by_cases hk : k ∈ (prodPrimeSumPoly ps).support
  · have hsum : (prodPrimeSumPoly ps).eval 1 =
        ∑ i ∈ (prodPrimeSumPoly ps).support, (prodPrimeSumPoly ps).coeff i := by
      simp [Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [← eval_one_prodPrimeSumPoly, hsum]
    exact Finset.single_le_sum (fun i _ ↦ coeff_prodPrimeSumPoly_nonneg ps i) hk
  · rw [Polynomial.notMem_support_iff.mp hk]
    positivity

/-- Cyclotomic selector polynomial `(X - 1) * prodPrimeSumPoly ps` annihilating constant terms
and every sequence of period `p ∈ ps`. -/
noncomputable def cyclotomicSelectorPoly (ps : List ℕ) : ℤ[X] :=
  (Polynomial.X - 1) * prodPrimeSumPoly ps

theorem cyclotomicSelectorPoly_def (ps : List ℕ) :
    cyclotomicSelectorPoly ps = (Polynomial.X - 1) * prodPrimeSumPoly ps := by rfl

theorem cyclotomicSelectorPoly_monic {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) :
    (cyclotomicSelectorPoly ps).Monic := by
  rw [cyclotomicSelectorPoly_def]
  exact monic_X_sub_one_int.mul (prodPrimeSumPoly_monic hps)

theorem cyclotomicSelectorPoly_natDegree {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) :
    (cyclotomicSelectorPoly ps).natDegree = 1 + (ps.map (· - 1)).sum := by
  rw [cyclotomicSelectorPoly_def,
    monic_X_sub_one_int.natDegree_mul (prodPrimeSumPoly_monic hps),
    natDegree_X_sub_one_int, prodPrimeSumPoly_natDegree hps]

theorem coeff_cyclotomicSelectorPoly_zero (ps : List ℕ) :
    (cyclotomicSelectorPoly ps).coeff 0 = -(prodPrimeSumPoly ps).coeff 0 := by
  simp [cyclotomicSelectorPoly_def, sub_mul]

theorem coeff_cyclotomicSelectorPoly_succ (ps : List ℕ) (k : ℕ) :
    (cyclotomicSelectorPoly ps).coeff (k + 1) =
      (prodPrimeSumPoly ps).coeff k - (prodPrimeSumPoly ps).coeff (k + 1) := by
  simp [cyclotomicSelectorPoly_def, sub_mul]

theorem natAbs_coeff_cyclotomicSelectorPoly_le_prod (ps : List ℕ) (k : ℕ) :
    ((cyclotomicSelectorPoly ps).coeff k).natAbs ≤ ps.prod := by
  cases k with
  | zero =>
    rw [coeff_cyclotomicSelectorPoly_zero, Int.natAbs_neg]
    have h0 := coeff_prodPrimeSumPoly_nonneg ps 0
    have hle := coeff_prodPrimeSumPoly_le_prod ps 0
    omega
  | succ k =>
    rw [coeff_cyclotomicSelectorPoly_succ]
    have h0 := coeff_prodPrimeSumPoly_nonneg ps k
    have h1 := coeff_prodPrimeSumPoly_nonneg ps (k + 1)
    have hle0 := coeff_prodPrimeSumPoly_le_prod ps k
    have hle1 := coeff_prodPrimeSumPoly_le_prod ps (k + 1)
    omega

theorem X_sub_one_dvd_cyclotomicSelectorPoly (ps : List ℕ) :
    Polynomial.X - 1 ∣ cyclotomicSelectorPoly ps := by
  rw [cyclotomicSelectorPoly_def]
  exact dvd_mul_right (Polynomial.X - 1) (prodPrimeSumPoly ps)

theorem X_pow_sub_one_dvd_cyclotomicSelectorPoly {ps : List ℕ} {p : ℕ} (hp : p ∈ ps) :
    Polynomial.X ^ p - 1 ∣ cyclotomicSelectorPoly ps := by
  rw [← mul_primeSumPoly p, cyclotomicSelectorPoly_def]
  exact mul_dvd_mul_left (Polynomial.X - 1) (List.dvd_prod (List.mem_map_of_mem hp))

private lemma exists_mem_aeval_primeSumPoly_eq_zero {ps : List ℕ} {z : ℂ}
    (hz : Polynomial.aeval z (prodPrimeSumPoly ps) = 0) :
    ∃ p ∈ ps, Polynomial.aeval z (primeSumPoly p) = 0 := by
  induction ps with
  | nil => simp only [prodPrimeSumPoly_nil, map_one, one_ne_zero] at hz
  | cons p ps ih =>
    rw [prodPrimeSumPoly_cons, map_mul, mul_eq_zero] at hz
    rcases hz with hzp | hzps
    · exact ⟨p, List.mem_cons_self, hzp⟩
    · obtain ⟨q, hq, hzq⟩ := ih hzps
      exact ⟨q, List.mem_cons_of_mem p hq, hzq⟩

/-- Every complex root of `cyclotomicSelectorPoly ps` (for positive periods `ps`) is a root of
unity, so `LinearRecurrence.ofMonic (cyclotomicSelectorPoly ps)` is cyclotomic. -/
theorem isCyclotomicRecurrence_ofMonic_cyclotomicSelectorPoly {ps : List ℕ}
    (hps : ∀ p ∈ ps, 0 < p) :
    IsCyclotomicRecurrence (LinearRecurrence.ofMonic (cyclotomicSelectorPoly ps)) := by
  rw [isCyclotomicRecurrence_iff]
  intro z hz
  rw [LinearRecurrence.charPoly_ofMonic (cyclotomicSelectorPoly_monic hps),
    cyclotomicSelectorPoly_def, map_mul, mul_eq_zero] at hz
  rcases hz with hz1 | hzprod
  · simp only [map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at hz1
    exact ⟨1, Nat.one_pos, by simp [hz1]⟩
  · obtain ⟨p, hp_mem, hzp⟩ := exists_mem_aeval_primeSumPoly_eq_zero hzprod
    have hpow : Polynomial.aeval z (Polynomial.X ^ p - 1 : ℤ[X]) = 0 := by
      rw [← mul_primeSumPoly p, map_mul, hzp, mul_zero]
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at hpow
    exact ⟨p, hps p hp_mem, hpow⟩

/-- The recurrence `LinearRecurrence.ofMonic (Polynomial.X ^ p - 1)` is cyclotomic for `0 < p`. -/
theorem isCyclotomicRecurrence_X_pow_sub_one {p : ℕ} (hp : 0 < p) :
    IsCyclotomicRecurrence (LinearRecurrence.ofMonic (Polynomial.X ^ p - 1)) := by
  rw [isCyclotomicRecurrence_iff]
  intro z hz
  rw [LinearRecurrence.charPoly_ofMonic (monic_X_pow_sub_one_int hp)] at hz
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at hz
  exact ⟨p, hp, hz⟩

/-- Any inhomogeneous integer linear combination `n ↦ b - ∑ i, a i * u i n` of periodic
sequences `u i` with positive periods `ps[i]` satisfies the linear recurrence
`LinearRecurrence.ofMonic (cyclotomicSelectorPoly ps)`. -/
theorem isSolution_of_periodic_comb {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p)
    (b : ℤ) (a : Fin ps.length → ℤ) (u : Fin ps.length → ℕ → ℤ)
    (hper : ∀ i : Fin ps.length, Function.Periodic (u i) ps[i]) :
    (LinearRecurrence.ofMonic (cyclotomicSelectorPoly ps)).IsSolution
      (fun n ↦ b - ∑ i : Fin ps.length, a i * u i n) := by
  let E := LinearRecurrence.ofMonic (cyclotomicSelectorPoly ps)
  have hcharE : E.charPoly = cyclotomicSelectorPoly ps :=
    LinearRecurrence.charPoly_ofMonic (cyclotomicSelectorPoly_monic hps)
  have hconst_sol : E.IsSolution (fun _ : ℕ ↦ b) := by
    have hper1 : Function.Periodic (fun _ : ℕ ↦ b) 1 := fun _ ↦ rfl
    have hsol1 : (LinearRecurrence.ofMonic (Polynomial.X ^ 1 - 1 : ℤ[X])).IsSolution
        (fun _ : ℕ ↦ b) :=
      (LinearRecurrence.isSolution_periodic_iff Nat.one_pos).mpr hper1
    refine hsol1.of_charPoly_dvd ?_
    rw [LinearRecurrence.charPoly_ofMonic (monic_X_pow_sub_one_int Nat.one_pos),
      pow_one, hcharE]
    exact X_sub_one_dvd_cyclotomicSelectorPoly ps
  have hu_mem : ∀ i : Fin ps.length, u i ∈ E.solSpace := by
    intro i
    have hp_mem : ps[i] ∈ ps := List.getElem_mem i.isLt
    have hp_pos : 0 < ps[i] := hps ps[i] hp_mem
    have hsol_p : (LinearRecurrence.ofMonic (Polynomial.X ^ ps[i] - 1 : ℤ[X])).IsSolution (u i) :=
      (LinearRecurrence.isSolution_periodic_iff hp_pos).mpr (hper i)
    refine (E.is_sol_iff_mem_solSpace (u i)).mp (hsol_p.of_charPoly_dvd ?_)
    rw [LinearRecurrence.charPoly_ofMonic (monic_X_pow_sub_one_int hp_pos), hcharE]
    exact X_pow_sub_one_dvd_cyclotomicSelectorPoly hp_mem
  have hconst_mem : (fun _ : ℕ ↦ b) ∈ E.solSpace :=
    (E.is_sol_iff_mem_solSpace _).mp hconst_sol
  have hcomb_mem :
      ((fun _ : ℕ ↦ b) - ∑ i : Fin ps.length, a i • u i) ∈ E.solSpace :=
    E.solSpace.sub_mem hconst_mem
      (E.solSpace.sum_mem fun i _ ↦ E.solSpace.smul_mem (a i) (hu_mem i))
  have heq :
      ((fun _ : ℕ ↦ b) - ∑ i : Fin ps.length, a i • u i) =
        fun n ↦ b - ∑ i : Fin ps.length, a i * u i n := by
    ext n
    simp [Finset.sum_apply]
  rw [heq] at hcomb_mem
  exact (E.is_sol_iff_mem_solSpace _).mpr hcomb_mem

/-! ### Section 4: Decision Languages and Divisibility Selector Reduction -/

/-- The Subset Sum decision language of pairs `(a, b)` where some subset of indices of `a` sums
to `b`. -/
def subsetSumLanguage : Set (List ℤ × ℤ) :=
  {inst | ∃ S : Finset (Fin inst.1.length), ∑ i ∈ S, inst.1[i] = inst.2}

theorem subsetSumLanguage_def :
    subsetSumLanguage =
      {inst | ∃ S : Finset (Fin inst.1.length), ∑ i ∈ S, inst.1[i] = inst.2} := by rfl

@[simp]
theorem mem_subsetSumLanguage_iff {inst : List ℤ × ℤ} :
    inst ∈ subsetSumLanguage ↔
      ∃ S : Finset (Fin inst.1.length), ∑ i ∈ S, inst.1[i] = inst.2 := by rfl

/-- Decision language of cyclotomic integer linear recurrence sequences having a zero at some
natural index `n : ℕ`. -/
def cyclotomicSkolemLanguage : Set CyclotomicLRS :=
  {L | ∃ n : ℕ, L.seq n = 0}

theorem cyclotomicSkolemLanguage_def :
    cyclotomicSkolemLanguage = {L | ∃ n : ℕ, L.seq n = 0} := by rfl

@[simp]
theorem mem_cyclotomicSkolemLanguage_iff {L : CyclotomicLRS} :
    L ∈ cyclotomicSkolemLanguage ↔ ∃ n : ℕ, L.seq n = 0 := by rfl

/-- Decision language of cyclotomic integer linear recurrence sequences having a zero at some
prime index `p`. -/
def primeCyclotomicSkolemLanguage : Set CyclotomicLRS :=
  {L | ∃ p : ℕ, p.Prime ∧ L.seq p = 0}

theorem primeCyclotomicSkolemLanguage_def :
    primeCyclotomicSkolemLanguage = {L | ∃ p : ℕ, p.Prime ∧ L.seq p = 0} := by rfl

@[simp]
theorem mem_primeCyclotomicSkolemLanguage_iff {L : CyclotomicLRS} :
    L ∈ primeCyclotomicSkolemLanguage ↔ ∃ p : ℕ, p.Prime ∧ L.seq p = 0 := by rfl

/-- Decision language of cyclotomic integer linear recurrence sequences having a zero at some
odd prime index `p`. -/
def oddPrimeCyclotomicSkolemLanguage : Set CyclotomicLRS :=
  {L | ∃ p : ℕ, p.Prime ∧ Odd p ∧ L.seq p = 0}

theorem oddPrimeCyclotomicSkolemLanguage_def :
    oddPrimeCyclotomicSkolemLanguage = {L | ∃ p : ℕ, p.Prime ∧ Odd p ∧ L.seq p = 0} := by rfl

@[simp]
theorem mem_oddPrimeCyclotomicSkolemLanguage_iff {L : CyclotomicLRS} :
    L ∈ oddPrimeCyclotomicSkolemLanguage ↔ ∃ p : ℕ, p.Prime ∧ Odd p ∧ L.seq p = 0 := by rfl

/-- Zero-residue selector sequence `s_p(n)`, equal to `1` if `p ∣ n` and `0` otherwise. -/
def selectorZero (p n : ℕ) : ℤ :=
  if p ∣ n then 1 else 0

theorem selectorZero_def (p n : ℕ) : selectorZero p n = if p ∣ n then 1 else 0 := by rfl

@[simp]
theorem selectorZero_zero (p : ℕ) : selectorZero p 0 = 1 := by simp [selectorZero_def]

theorem selectorZero_of_dvd {p n : ℕ} (h : p ∣ n) : selectorZero p n = 1 := by
  simp [selectorZero_def, h]

theorem selectorZero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : selectorZero p n = 0 := by
  simp [selectorZero_def, h]

theorem selectorZero_of_pos_lt {p n : ℕ} (hn_pos : 0 < n) (hn_lt : n < p) :
    selectorZero p n = 0 :=
  selectorZero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hn_pos hn_lt)

theorem selectorZero_periodic (p : ℕ) : Function.Periodic (selectorZero p) p := by
  intro n
  simp [selectorZero_def, Nat.dvd_add_self_right]

theorem selectorZero_add_self (p n : ℕ) : selectorZero p (n + p) = selectorZero p n :=
  selectorZero_periodic p n

theorem selectorZero_eq_sub {p n : ℕ} (hn : p ≤ n) :
    selectorZero p n = selectorZero p (n - p) := by
  have h := selectorZero_periodic p (n - p)
  rwa [Nat.sub_add_cancel hn] at h

theorem isSolution_selectorZero {p : ℕ} (hp : 0 < p) :
    (LinearRecurrence.ofMonic (Polynomial.X ^ p - 1)).IsSolution (selectorZero p) :=
  (LinearRecurrence.isSolution_periodic_iff hp).mpr (selectorZero_periodic p)

/-- List of the first `m` prime numbers `[p_0, p_1, …, p_{m-1}]`. -/
noncomputable def firstPrimes (m : ℕ) : List ℕ :=
  (List.range m).map (Nat.nth Nat.Prime)

theorem firstPrimes_def (m : ℕ) : firstPrimes m = (List.range m).map (Nat.nth Nat.Prime) := by rfl

@[simp]
theorem length_firstPrimes (m : ℕ) : (firstPrimes m).length = m := by simp [firstPrimes_def]

@[simp]
theorem getElem_firstPrimes (m i : ℕ) (hi : i < (firstPrimes m).length) :
    (firstPrimes m)[i] = Nat.nth Nat.Prime i := by simp [firstPrimes_def]

theorem prime_of_mem_firstPrimes {m p : ℕ} (hp : p ∈ firstPrimes m) : p.Prime := by
  rw [firstPrimes_def, List.mem_map] at hp
  rcases hp with ⟨k, _, rfl⟩
  exact Nat.prime_nth_prime k

theorem pos_of_mem_firstPrimes {m p : ℕ} (hp : p ∈ firstPrimes m) : 0 < p :=
  (prime_of_mem_firstPrimes hp).pos

/-- Inhomogeneous cyclotomic sequence `t(n) = b - ∑ i, a[i] * s_{p_i}(n)` associated to a
Subset Sum instance `(a, b)`. -/
noncomputable def subsetSumSeq (a : List ℤ) (b : ℤ) (n : ℕ) : ℤ :=
  b - ∑ i : Fin a.length, a[i] * selectorZero (Nat.nth Nat.Prime i.1) n

theorem subsetSumSeq_def (a : List ℤ) (b : ℤ) (n : ℕ) :
    subsetSumSeq a b n =
      b - ∑ i : Fin a.length, a[i] * selectorZero (Nat.nth Nat.Prime i.1) n := by rfl

theorem isSolution_subsetSumSeq (a : List ℤ) (b : ℤ) :
    (LinearRecurrence.ofMonic (cyclotomicSelectorPoly (firstPrimes a.length))).IsSolution
      (subsetSumSeq a b) := by
  let ps := firstPrimes a.length
  let e : Fin ps.length ≃ Fin a.length := finCongr (length_firstPrimes a.length)
  have hps : ∀ p ∈ ps, 0 < p := fun _ hp ↦ pos_of_mem_firstPrimes hp
  have hcomb := isSolution_of_periodic_comb hps b
    (fun j ↦ a[e j]) (fun j ↦ selectorZero ps[j]) (fun j ↦ selectorZero_periodic ps[j])
  have heq :
      (fun n ↦ b - ∑ j : Fin ps.length, a[e j] * selectorZero ps[j] n) = subsetSumSeq a b := by
    ext n
    rw [subsetSumSeq_def]
    congr 1
    refine Finset.sum_equiv e (fun _ ↦ by simp) fun j _ ↦ ?_
    have hps_j : ps[j] = Nat.nth Nat.Prime j.1 := getElem_firstPrimes a.length j.1 j.isLt
    rw [hps_j]
    rfl
  rwa [heq] at hcomb

/-- Bundled `CyclotomicLRS` constructed from a Subset Sum instance `inst = (a, b)` using
zero-residue prime selectors. -/
noncomputable def subsetSumCyclotomicLRS (inst : List ℤ × ℤ) : CyclotomicLRS where
  recurrence := LinearRecurrence.ofMonic (cyclotomicSelectorPoly (firstPrimes inst.1.length))
  init := fun j ↦ subsetSumSeq inst.1 inst.2 j.1
  isCyclotomic := isCyclotomicRecurrence_ofMonic_cyclotomicSelectorPoly
    (fun _ hp ↦ pos_of_mem_firstPrimes hp)

theorem subsetSumCyclotomicLRS_recurrence (inst : List ℤ × ℤ) :
    (subsetSumCyclotomicLRS inst).recurrence =
      LinearRecurrence.ofMonic (cyclotomicSelectorPoly (firstPrimes inst.1.length)) := by rfl

theorem subsetSumCyclotomicLRS_init (inst : List ℤ × ℤ)
    (j : Fin (subsetSumCyclotomicLRS inst).recurrence.order) :
    (subsetSumCyclotomicLRS inst).init j = subsetSumSeq inst.1 inst.2 j.1 := by rfl

@[simp]
theorem subsetSumCyclotomicLRS_seq (inst : List ℤ × ℤ) :
    (subsetSumCyclotomicLRS inst).seq = subsetSumSeq inst.1 inst.2 :=
  CyclotomicLRS.eq_seq_of_isSolution (isSolution_subsetSumSeq inst.1 inst.2)
    fun j ↦ (subsetSumCyclotomicLRS_init inst j).symm

private lemma dvd_finset_prod_of_prime {ι : Type*} {p : ℕ} (hp : p.Prime)
    (S : Finset ι) (f : ι → ℕ) (hdvd : p ∣ ∏ j ∈ S, f j) :
    ∃ j ∈ S, p ∣ f j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpx | hps
    · exact ⟨x, Finset.mem_insert_self x s, hpx⟩
    · obtain ⟨j, hjs, hpj⟩ := ih hps
      exact ⟨j, Finset.mem_insert_of_mem hjs, hpj⟩

/-- The sequence `subsetSumSeq a b` attains the value `0` at some `N : ℕ` if and only if
`(a, b)` belongs to `subsetSumLanguage`. -/
theorem exists_subsetSumSeq_eq_zero_iff (a : List ℤ) (b : ℤ) :
    (∃ N : ℕ, subsetSumSeq a b N = 0) ↔ (a, b) ∈ subsetSumLanguage := by
  classical
  rw [mem_subsetSumLanguage_iff]
  dsimp only
  constructor
  · rintro ⟨N, hN⟩
    rw [subsetSumSeq_def, sub_eq_zero] at hN
    refine ⟨Finset.univ.filter fun i : Fin a.length ↦ Nat.nth Nat.Prime i.1 ∣ N, ?_⟩
    rw [hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [selectorZero_def]
    split_ifs <;> ring
  · rintro ⟨S, hS⟩
    let N : ℕ := ∏ j ∈ S, Nat.nth Nat.Prime j.1
    refine ⟨N, ?_⟩
    have hdvd_iff : ∀ i : Fin a.length, Nat.nth Nat.Prime i.1 ∣ N ↔ i ∈ S := by
      intro i
      constructor
      · intro hdvd
        obtain ⟨j, hjS, hdiv⟩ := dvd_finset_prod_of_prime (Nat.prime_nth_prime i.1) S _ hdvd
        have heq_p : Nat.nth Nat.Prime i.1 = Nat.nth Nat.Prime j.1 :=
          (Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime i.1) (Nat.prime_nth_prime j.1)).mp hdiv
        have hij : i = j := Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime heq_p)
        rwa [hij]
      · exact fun hiS ↦ Finset.dvd_prod_of_mem (fun j : Fin a.length ↦ Nat.nth Nat.Prime j.1) hiS
    rw [subsetSumSeq_def, sub_eq_zero]
    have hsum_eq :
        ∑ i : Fin a.length, a[i] * selectorZero (Nat.nth Nat.Prime i.1) N = ∑ i ∈ S, a[i] := by
      calc
        ∑ i : Fin a.length, a[i] * selectorZero (Nat.nth Nat.Prime i.1) N =
            ∑ i : Fin a.length, if i ∈ S then a[i] else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [selectorZero_def, if_congr (hdvd_iff i) rfl rfl]
          split_ifs <;> ring
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin a.length ↦ i ∈ S), a[i] :=
          (Finset.sum_filter _ _).symm
        _ = ∑ i ∈ S, a[i] := by simp
    rw [hsum_eq, hS]

/-- Membership of `subsetSumCyclotomicLRS inst` in `cyclotomicSkolemLanguage` characterizes
`subsetSumLanguage`. -/
theorem subsetSumCyclotomicLRS_mem_iff (inst : List ℤ × ℤ) :
    subsetSumCyclotomicLRS inst ∈ cyclotomicSkolemLanguage ↔ inst ∈ subsetSumLanguage := by
  simp [exists_subsetSumSeq_eq_zero_iff]

/-! ### Section 5: Odd-Prime Unit-Residue Selectors and Prime Skolem Reduction -/

/-- Unit-residue selector sequence `σ_p(n)`, equal to `1` if `n % p = 1` and `0` otherwise. -/
def selectorOne (p n : ℕ) : ℤ :=
  if n % p = 1 then 1 else 0

theorem selectorOne_def (p n : ℕ) : selectorOne p n = if n % p = 1 then 1 else 0 := by rfl

@[simp]
theorem selectorOne_zero (p : ℕ) : selectorOne p 0 = 0 := by simp [selectorOne_def]

theorem selectorOne_one {p : ℕ} (hp : 1 < p) : selectorOne p 1 = 1 := by
  simp [selectorOne_def, Nat.mod_eq_of_lt hp]

theorem selectorOne_of_two_le_lt {p n : ℕ} (hn2 : 2 ≤ n) (hnp : n < p) :
    selectorOne p n = 0 := by
  rw [selectorOne_def, Nat.mod_eq_of_lt hnp]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

theorem selectorOne_periodic (p : ℕ) : Function.Periodic (selectorOne p) p := by
  intro n
  simp [selectorOne_def, Nat.add_mod_right]

theorem selectorOne_add_self (p n : ℕ) : selectorOne p (n + p) = selectorOne p n :=
  selectorOne_periodic p n

theorem selectorOne_eq_sub {p n : ℕ} (hn : p ≤ n) :
    selectorOne p n = selectorOne p (n - p) := by
  have h := selectorOne_periodic p (n - p)
  rwa [Nat.sub_add_cancel hn] at h

theorem isSolution_selectorOne {p : ℕ} (hp : 0 < p) :
    (LinearRecurrence.ofMonic (Polynomial.X ^ p - 1)).IsSolution (selectorOne p) :=
  (LinearRecurrence.isSolution_periodic_iff hp).mpr (selectorOne_periodic p)

/-- List of the first `m` odd prime numbers `[p_1, p_2, …, p_m]`. -/
noncomputable def firstOddPrimes (m : ℕ) : List ℕ :=
  (List.range m).map (fun k ↦ Nat.nth Nat.Prime (k + 1))

theorem firstOddPrimes_def (m : ℕ) :
    firstOddPrimes m = (List.range m).map (fun k ↦ Nat.nth Nat.Prime (k + 1)) := by rfl

@[simp]
theorem length_firstOddPrimes (m : ℕ) : (firstOddPrimes m).length = m := by
  simp [firstOddPrimes_def]

@[simp]
theorem getElem_firstOddPrimes (m i : ℕ) (hi : i < (firstOddPrimes m).length) :
    (firstOddPrimes m)[i] = Nat.nth Nat.Prime (i + 1) := by
  simp [firstOddPrimes_def]

theorem prime_of_mem_firstOddPrimes {m p : ℕ} (hp : p ∈ firstOddPrimes m) : p.Prime := by
  rw [firstOddPrimes_def, List.mem_map] at hp
  rcases hp with ⟨k, _, rfl⟩
  exact Nat.prime_nth_prime (k + 1)

theorem three_le_of_mem_firstOddPrimes {m p : ℕ} (hp : p ∈ firstOddPrimes m) : 3 ≤ p := by
  rw [firstOddPrimes_def, List.mem_map] at hp
  rcases hp with ⟨k, _, rfl⟩
  exact oddPrime_three_le k

theorem odd_of_mem_firstOddPrimes {m p : ℕ} (hp : p ∈ firstOddPrimes m) : Odd p := by
  rw [firstOddPrimes_def, List.mem_map] at hp
  rcases hp with ⟨k, _, rfl⟩
  exact oddPrime_odd k

theorem pos_of_mem_firstOddPrimes {m p : ℕ} (hp : p ∈ firstOddPrimes m) : 0 < p :=
  (prime_of_mem_firstOddPrimes hp).pos

/-- Inhomogeneous cyclotomic sequence `τ(n) = b - ∑ i, a[i] * σ_{p_{i+1}}(n)` associated to a
Subset Sum instance `(a, b)` using the first `a.length` odd primes. -/
noncomputable def primeSubsetSumSeq (a : List ℤ) (b : ℤ) (n : ℕ) : ℤ :=
  b - ∑ i : Fin a.length, a[i] * selectorOne (Nat.nth Nat.Prime (i.1 + 1)) n

theorem primeSubsetSumSeq_def (a : List ℤ) (b : ℤ) (n : ℕ) :
    primeSubsetSumSeq a b n =
      b - ∑ i : Fin a.length, a[i] * selectorOne (Nat.nth Nat.Prime (i.1 + 1)) n := by rfl

theorem isSolution_primeSubsetSumSeq (a : List ℤ) (b : ℤ) :
    (LinearRecurrence.ofMonic (cyclotomicSelectorPoly (firstOddPrimes a.length))).IsSolution
      (primeSubsetSumSeq a b) := by
  let ps := firstOddPrimes a.length
  let e : Fin ps.length ≃ Fin a.length := finCongr (length_firstOddPrimes a.length)
  have hps : ∀ p ∈ ps, 0 < p := fun _ hp ↦ pos_of_mem_firstOddPrimes hp
  have hcomb := isSolution_of_periodic_comb hps b
    (fun j ↦ a[e j]) (fun j ↦ selectorOne ps[j]) (fun j ↦ selectorOne_periodic ps[j])
  have heq :
      (fun n ↦ b - ∑ j : Fin ps.length, a[e j] * selectorOne ps[j] n) =
        primeSubsetSumSeq a b := by
    ext n
    rw [primeSubsetSumSeq_def]
    congr 1
    refine Finset.sum_equiv e (fun _ ↦ by simp) fun j _ ↦ ?_
    have hps_j : ps[j] = Nat.nth Nat.Prime (j.1 + 1) :=
      getElem_firstOddPrimes a.length j.1 j.isLt
    rw [hps_j]
    rfl
  rwa [heq] at hcomb

/-- Bundled `CyclotomicLRS` constructed from a Subset Sum instance `inst = (a, b)` using
unit-residue odd-prime selectors. -/
noncomputable def primeSubsetSumCyclotomicLRS (inst : List ℤ × ℤ) : CyclotomicLRS where
  recurrence := LinearRecurrence.ofMonic (cyclotomicSelectorPoly (firstOddPrimes inst.1.length))
  init := fun j ↦ primeSubsetSumSeq inst.1 inst.2 j.1
  isCyclotomic := isCyclotomicRecurrence_ofMonic_cyclotomicSelectorPoly
    (fun _ hp ↦ pos_of_mem_firstOddPrimes hp)

theorem primeSubsetSumCyclotomicLRS_recurrence (inst : List ℤ × ℤ) :
    (primeSubsetSumCyclotomicLRS inst).recurrence =
      LinearRecurrence.ofMonic (cyclotomicSelectorPoly (firstOddPrimes inst.1.length)) := by rfl

theorem primeSubsetSumCyclotomicLRS_init (inst : List ℤ × ℤ)
    (j : Fin (primeSubsetSumCyclotomicLRS inst).recurrence.order) :
    (primeSubsetSumCyclotomicLRS inst).init j = primeSubsetSumSeq inst.1 inst.2 j.1 := by rfl

@[simp]
theorem primeSubsetSumCyclotomicLRS_seq (inst : List ℤ × ℤ) :
    (primeSubsetSumCyclotomicLRS inst).seq = primeSubsetSumSeq inst.1 inst.2 :=
  CyclotomicLRS.eq_seq_of_isSolution (isSolution_primeSubsetSumSeq inst.1 inst.2)
    fun j ↦ (primeSubsetSumCyclotomicLRS_init inst j).symm

private lemma mem_subsetSumLanguage_of_primeSubsetSumSeq_eq_zero {a : List ℤ} {b : ℤ} {n : ℕ}
    (hn : primeSubsetSumSeq a b n = 0) :
    (a, b) ∈ subsetSumLanguage := by
  rw [mem_subsetSumLanguage_iff]
  dsimp only
  rw [primeSubsetSumSeq_def, sub_eq_zero] at hn
  refine ⟨Finset.univ.filter fun i : Fin a.length ↦
    n % Nat.nth Nat.Prime (i.1 + 1) = 1, ?_⟩
  rw [hn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [selectorOne_def]
  split_ifs <;> ring

/-- There exists an odd prime `p` with `primeSubsetSumSeq a b p = 0` if and only if `(a, b)`
belongs to `subsetSumLanguage`. -/
theorem exists_odd_prime_tau_eq_zero_iff (a : List ℤ) (b : ℤ) :
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ primeSubsetSumSeq a b p = 0) ↔
      (a, b) ∈ subsetSumLanguage := by
  classical
  constructor
  · rintro ⟨p, _, _, hp0⟩
    exact mem_subsetSumLanguage_of_primeSubsetSumSeq_eq_zero hp0
  · rw [mem_subsetSumLanguage_iff]
    dsimp only
    rintro ⟨S, hS⟩
    let p : Fin a.length → ℕ := fun i ↦ Nat.nth Nat.Prime (i.1 + 1)
    have hp : ∀ i, (p i).Prime := fun i ↦ Nat.prime_nth_prime (i.1 + 1)
    have hp3 : ∀ i, 3 ≤ p i := fun i ↦ oddPrime_three_le i.1
    have hinj : Function.Injective p := by
      intro i j hij
      have hval := Nat.nth_injective Nat.infinite_setOfPred_prime hij
      exact Fin.ext (Nat.add_right_cancel hval)
    let res : Fin a.length → ℤ := fun i ↦ if i ∈ S then 1 else 2
    obtain ⟨⟨r, ⟨hr_lt, hr_mod⟩, _⟩, hdir⟩ := crt_dirichlet_distinct_primes p hp hinj res
    let P := ∏ i : Fin a.length, p i
    have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ (hp i).pos
    have hcop_rP : Nat.Coprime r P := by
      refine Nat.coprime_prod_right_iff.mpr fun i _ ↦ ?_
      rw [Nat.coprime_comm, (hp i).coprime_iff_not_dvd]
      intro hdvd
      have hr0 : (r : ℤ) ≡ 0 [ZMOD (p i : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hdvd)
      have hres0 : (0 : ℤ) ≡ res i [ZMOD (p i : ℤ)] := hr0.symm.trans (hr_mod i)
      have hdvd_res : (p i : ℤ) ∣ res i := by simpa using hres0.dvd
      dsimp [res] at hdvd_res
      split_ifs at hdvd_res
      · have hle : p i ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp hdvd_res)
        linarith [hp3 i]
      · have hle : p i ≤ 2 := Nat.le_of_dvd Nat.two_pos (Int.ofNat_dvd.mp hdvd_res)
        linarith [hp3 i]
    have hinf_l : {l : ℕ | (l * P + r).Prime}.Infinite := hdir r hr_lt hcop_rP
    let f : ℕ → ℕ := fun l ↦ l * P + r
    have hf_inj : Function.Injective f := by
      intro l₁ l₂ hfeq
      dsimp [f] at hfeq
      exact Nat.eq_of_mul_eq_mul_right hP_pos (Nat.add_right_cancel hfeq)
    have hinf_primes : (f '' {l : ℕ | (l * P + r).Prime}).Infinite := hinf_l.image hf_inj.injOn
    obtain ⟨q, ⟨⟨l, hl_prime, rfl⟩, hq_ne2⟩⟩ :=
      (hinf_primes.sdiff (Set.finite_singleton 2)).nonempty
    have hq_prime : (l * P + r).Prime := hl_prime
    have hq_odd : Odd (l * P + r) := hq_prime.odd_of_ne_two hq_ne2
    refine ⟨l * P + r, hq_prime, hq_odd, ?_⟩
    have hmod_i : ∀ i : Fin a.length, (l * P + r) % p i = if i ∈ S then 1 else 2 := by
      intro i
      have hdvd_P : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
      have hqr_nat : l * P + r ≡ r [MOD p i] := by
        have hmul_dvd : p i ∣ l * P := dvd_mul_of_dvd_right hdvd_P l
        simp [Nat.ModEq, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hmul_dvd]
      have hqr_int : ((l * P + r : ℕ) : ℤ) ≡ res i [ZMOD (p i : ℤ)] :=
        (Int.natCast_modEq_iff.mpr hqr_nat).trans (hr_mod i)
      dsimp [res] at hqr_int
      have hp3_i := hp3 i
      split_ifs at hqr_int ⊢
      · have hmod1 : l * P + r ≡ 1 [MOD p i] := Int.natCast_modEq_iff.mp hqr_int
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p i)] at hmod1
        exact hmod1
      · have hmod2 : l * P + r ≡ 2 [MOD p i] := Int.natCast_modEq_iff.mp hqr_int
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 < p i)] at hmod2
        exact hmod2
    rw [primeSubsetSumSeq_def, sub_eq_zero]
    have hsum_eq :
        ∑ i : Fin a.length, a[i] * selectorOne (p i) (l * P + r) = ∑ i ∈ S, a[i] := by
      calc
        ∑ i : Fin a.length, a[i] * selectorOne (p i) (l * P + r) =
            ∑ i : Fin a.length, if i ∈ S then a[i] else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [selectorOne_def, hmod_i i]
          split_ifs <;> omega
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin a.length ↦ i ∈ S), a[i] :=
          (Finset.sum_filter _ _).symm
        _ = ∑ i ∈ S, a[i] := by simp
    rw [hsum_eq, hS]

/-- There exists a prime `p` with `primeSubsetSumSeq a b p = 0` if and only if `(a, b)` belongs
to `subsetSumLanguage`. -/
theorem exists_prime_tau_eq_zero_iff (a : List ℤ) (b : ℤ) :
    (∃ p : ℕ, p.Prime ∧ primeSubsetSumSeq a b p = 0) ↔
      (a, b) ∈ subsetSumLanguage := by
  constructor
  · rintro ⟨p, _, hp0⟩
    exact mem_subsetSumLanguage_of_primeSubsetSumSeq_eq_zero hp0
  · intro hmem
    obtain ⟨p, hp_prime, _, hp0⟩ := (exists_odd_prime_tau_eq_zero_iff a b).mpr hmem
    exact ⟨p, hp_prime, hp0⟩

/-- Membership of `primeSubsetSumCyclotomicLRS inst` in `oddPrimeCyclotomicSkolemLanguage`
characterizes `subsetSumLanguage`. -/
theorem primeSubsetSumCyclotomicLRS_mem_odd_iff (inst : List ℤ × ℤ) :
    primeSubsetSumCyclotomicLRS inst ∈ oddPrimeCyclotomicSkolemLanguage ↔
      inst ∈ subsetSumLanguage := by
  simp [exists_odd_prime_tau_eq_zero_iff]

/-- Membership of `primeSubsetSumCyclotomicLRS inst` in `primeCyclotomicSkolemLanguage`
characterizes `subsetSumLanguage`. -/
theorem primeSubsetSumCyclotomicLRS_mem_iff (inst : List ℤ × ℤ) :
    primeSubsetSumCyclotomicLRS inst ∈ primeCyclotomicSkolemLanguage ↔
      inst ∈ subsetSumLanguage := by
  simp [exists_prime_tau_eq_zero_iff]

end Papers.arxiv_2006_07432
