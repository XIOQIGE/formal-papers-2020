module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry I. Khomovsky, "On natural densities
   of sets of some type integers", arXiv:2011.13617, https://arxiv.org/abs/2011.13617. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13617.Section1
public import Papers.arxiv_2011_13617.Section2Main

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.ZetaValues

/-!
# Section 2 Level-Set Natural Densities $d_k$ and Generating-Series Identity Eq. (7)

This module completes the formalization of the level-set natural densities $d_k$ and the
three-way generating-function identity Eq. (7) (`main.tex:113-119`, Eqs. (7)–(9)) in the proof of
Theorem 3 of Dmitry I. Khomovsky, *On natural densities of sets of some type integers*
(`arXiv:2011.13617v1`):

- `Papers.arxiv_2011_13617.exponentSetLevelDensity`: the natural asymptotic density $d_k$ of the
  level set $\{y \ge 1 \mid g(y) = k\}$ for $g = \text{exponentSum } (\text{exponentIndicator } I)$
  (`main.tex:116`).
- `Papers.arxiv_2011_13617.tendsto_count_exponentSum_eq_div`,
  `Papers.arxiv_2011_13617.hasAsymptoticDensity_exponentSum_eq`: unconditional existence of the
  natural density $d_k$ for every exponent set $I \subseteq \mathbb{N}$ and every $k \in \mathbb{N}$
  (`main.tex:116`).
- `Papers.arxiv_2011_13617.exponentSetLevelDensity_zero_eq_tprod`,
  `Papers.arxiv_2011_13617.tendsto_countExponentSet_div_eq_levelDensity_zero`: Eq. (8)
  and Eq. (9) (`main.tex:117-119`), connecting $\lim_{x \to \infty} Q(x; I) / x$ to
  $d_0$.
- `Papers.arxiv_2011_13617.eq7_triple_identity_of_one_mem`: the full three-way identity Eq. (7)
  (`main.tex:114`) on the entire closed unit disk $\|z\| \le 1$ when $1 \in I$.
- `Papers.arxiv_2011_13617.eq7_triple_identity_of_norm_lt_one`: the full three-way identity
  Eq. (7) (`main.tex:114`) on the open unit disk $\|z\| < 1$ for arbitrary ordered interval unions
  (even when $1 \notin I$; for the boundary point $z = 1$ when $1 \notin I$, see
  `Counterexamples.lean` and `README.md` `## Formalization Notes`).
-/

public section

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2011_13617

/-- Decidable membership in `intervalUnion n a b`. -/
local instance instDecidableMemIntervalUnionGen (n : ℕ) (a b : ℕ → ℕ) (k : ℕ) :
    Decidable (k ∈ intervalUnion n a b) :=
  decidable_of_iff (∃ j ∈ Finset.Icc 1 n, a j ≤ k ∧ k ≤ b j) mem_intervalUnion_iff.symm

/-! ### Level-Set Indicators, Möbius Coefficients, and Natural Densities $d_k$ -/

/-- The indicator arithmetic function of the $k$-th level set
$\{n \ge 1 \mid \text{exponentSum } (\text{exponentIndicator } I)\ n = k\}$ (`main.tex:116`). -/
noncomputable def exponentSetLevelIndicator (I : Set ℕ) (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≠ 0 ∧ exponentSum (exponentIndicator I) n = k then 1 else 0, by simp⟩

/-- Definitional expansion of `exponentSetLevelIndicator`. -/
theorem exponentSetLevelIndicator_def (I : Set ℕ) (k : ℕ) :
    exponentSetLevelIndicator I k =
      ⟨fun n ↦ if n ≠ 0 ∧ exponentSum (exponentIndicator I) n = k then 1 else 0, by simp⟩ := by
  rfl

@[simp]
theorem exponentSetLevelIndicator_apply {I : Set ℕ} {k n : ℕ} (hn : n ≠ 0) :
    exponentSetLevelIndicator I k n =
      if exponentSum (exponentIndicator I) n = k then 1 else 0 := by
  simp [exponentSetLevelIndicator, hn]

/-- The Möbius transform $(F_{I, k} * \mu)$ of `exponentSetLevelIndicator I k`. -/
noncomputable def exponentSetMoebiusCoeff (I : Set ℕ) (k : ℕ) : ArithmeticFunction ℝ :=
  exponentSetLevelIndicator I k * (μ : ArithmeticFunction ℝ)

/-- Definitional expansion of `exponentSetMoebiusCoeff`. -/
theorem exponentSetMoebiusCoeff_def (I : Set ℕ) (k : ℕ) :
    exponentSetMoebiusCoeff I k =
      exponentSetLevelIndicator I k * (μ : ArithmeticFunction ℝ) := by rfl

/-- The natural asymptotic density $d_k$ of $\{y \ge 1 \mid g(y) = k\}$ for
$g = \text{exponentSum } (\text{exponentIndicator } I)$ (`main.tex:114-116`). -/
noncomputable def exponentSetLevelDensity (I : Set ℕ) (k : ℕ) : ℝ := by
  classical
  exact if 1 ∈ I then ∑' n : ℕ, exponentSetMoebiusCoeff I k n / (n : ℝ) else 0

/-- Definitional expansion of `exponentSetLevelDensity`. -/
theorem exponentSetLevelDensity_def (I : Set ℕ) (k : ℕ) :
    exponentSetLevelDensity I k = by
      classical
      exact if 1 ∈ I then ∑' n : ℕ, exponentSetMoebiusCoeff I k n / (n : ℝ) else 0 := by
  rfl

@[simp]
theorem exponentSetLevelDensity_of_one_mem {I : Set ℕ} (h1 : 1 ∈ I) (k : ℕ) :
    exponentSetLevelDensity I k = ∑' n : ℕ, exponentSetMoebiusCoeff I k n / (n : ℝ) := by
  simp [exponentSetLevelDensity, h1]

@[simp]
theorem exponentSetLevelDensity_of_one_notMem {I : Set ℕ} (h1 : 1 ∉ I) (k : ℕ) :
    exponentSetLevelDensity I k = 0 := by
  simp [exponentSetLevelDensity, h1]

/-! ### Case $1 \in I$: Polynomial Möbius Majorant on the Closed Unit Disk $\|z\| \le 1$ -/

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

private noncomputable def expSetPoly (I : Set ℕ) : ArithmeticFunction (Polynomial ℝ) :=
  ⟨fun n ↦ if n = 0 then 0 else Polynomial.monomial (exponentSum (exponentIndicator I) n) 1,
    by simp⟩

private lemma isMultiplicative_expSetPoly (I : Set ℕ) : (expSetPoly I).IsMultiplicative := by
  refine ⟨by simp [expSetPoly, ← Polynomial.X_pow_eq_monomial], fun {m n} hcop ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [expSetPoly, ArithmeticFunction.coe_mk, hm, hn, hmn, ↓reduceIte,
    exponentSum_mul_of_coprime _ hm hn hcop, Polynomial.monomial_mul_monomial, mul_one]

private noncomputable def expSetMoebiusPoly (I : Set ℕ) : ArithmeticFunction (Polynomial ℝ) :=
  expSetPoly I * (μ : ArithmeticFunction (Polynomial ℝ))

private lemma isMultiplicative_expSetMoebiusPoly (I : Set ℕ) :
    (expSetMoebiusPoly I).IsMultiplicative :=
  (isMultiplicative_expSetPoly I).mul ArithmeticFunction.isMultiplicative_moebius.intCast

private lemma coeff_expSetMoebiusPoly (I : Set ℕ) (n k : ℕ) :
    (expSetMoebiusPoly I n).coeff k = exponentSetMoebiusCoeff I k n := by
  simp only [expSetMoebiusPoly, exponentSetMoebiusCoeff, ArithmeticFunction.mul_apply,
    ArithmeticFunction.intCoe_apply]
  rw [poly_sum_coeff]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx1 : x.1 ≠ 0 := by
    rintro h0
    have hmul := Nat.mem_divisorsAntidiagonal.mp hx
    rw [h0, zero_mul] at hmul
    exact hmul.2 hmul.1.symm
  rw [exponentSetLevelIndicator_apply hx1]
  simp only [expSetPoly, ArithmeticFunction.coe_mk, hx1, ↓reduceIte]
  have hint : (μ x.2 : Polynomial ℝ) = Polynomial.C (μ x.2 : ℝ) :=
    (map_intCast (Polynomial.C : ℝ →+* Polynomial ℝ) (μ x.2)).symm
  rw [hint, Polynomial.coeff_mul_C, Polynomial.coeff_monomial, Finsupp.single_apply]

private lemma expSetMoebiusPoly_prime {I : Set ℕ} (h1 : 1 ∈ I) {p : ℕ} (hp : p.Prime) :
    expSetMoebiusPoly I p = 0 := by
  simp only [expSetMoebiusPoly, ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ expSetPoly I x * (μ y : Polynomial ℝ)),
    hp.divisors, Finset.sum_pair hp.one_lt.ne]
  have hp1 : expSetPoly I p = 1 := by
    simp [expSetPoly, hp.ne_zero, exponentSum_prime _ hp, h1, ← Polynomial.X_pow_eq_monomial]
  simp [(isMultiplicative_expSetPoly I).map_one, hp1, Nat.div_self hp.pos,
    ArithmeticFunction.moebius_apply_prime hp]

private lemma expSetMoebiusPoly_prime_pow_succ_succ (I : Set ℕ) {p j : ℕ} (hp : p.Prime) :
    expSetMoebiusPoly I (p ^ (j + 2)) =
      Polynomial.X ^ exponentIndicator I (j + 2) -
        Polynomial.X ^ exponentIndicator I (j + 1) := by
  simp only [expSetMoebiusPoly, ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦ expSetPoly I x * (μ y : Polynomial ℝ)),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hrem : ∑ i ∈ Finset.range (j + 1),
      expSetPoly I (p ^ i) * (μ (p ^ (j + 2) / p ^ i) : Polynomial ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hile : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.pow_div (by omega : i ≤ j + 2) hp.pos,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp [show j + 2 - i ≠ 1 by omega]
  have hdiv1 : p ^ (j + 2) / p ^ (j + 1) = p := by
    rw [Nat.pow_div (by omega : j + 1 ≤ j + 2) hp.pos]
    simp
  rw [hrem, zero_add, hdiv1, Nat.div_self (pow_pos hp.pos _),
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
  have hpow : ∀ m : ℕ, 1 ≤ m →
      expSetPoly I (p ^ m) = Polynomial.X ^ exponentIndicator I m := by
    intro m hm
    have hp_ne : p ^ m ≠ 0 := pow_ne_zero _ hp.ne_zero
    simp only [expSetPoly, ArithmeticFunction.coe_mk, hp_ne, ↓reduceIte,
      exponentSum_prime_pow _ hp hm, Polynomial.X_pow_eq_monomial]
  rw [hpow (j + 1) (by omega), hpow (j + 2) (by omega)]
  simp
  ring

private noncomputable def polyOneNorm (P : Polynomial ℝ) : ℝ :=
  ∑' k : ℕ, |P.coeff k|

private lemma summable_polyOneNorm_term (P : Polynomial ℝ) :
    Summable fun k : ℕ ↦ |P.coeff k| := by
  refine summable_of_ne_finset_zero (s := P.support) fun k hk ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hk, abs_zero]

private lemma polyOneNorm_nonneg (P : Polynomial ℝ) : 0 ≤ polyOneNorm P :=
  tsum_nonneg fun _ ↦ abs_nonneg _

private lemma coeff_le_polyOneNorm (P : Polynomial ℝ) (k : ℕ) :
    |P.coeff k| ≤ polyOneNorm P :=
  (summable_polyOneNorm_term P).le_tsum k fun _ _ ↦ abs_nonneg _

private lemma polyOneNorm_zero : polyOneNorm 0 = 0 := by
  simp [polyOneNorm]

private lemma polyOneNorm_one : polyOneNorm 1 = 1 := by
  rw [polyOneNorm, (summable_polyOneNorm_term 1).tsum_eq_zero_add]
  simp [Polynomial.coeff_one]

private lemma polyOneNorm_sub_le (A B : Polynomial ℝ) :
    polyOneNorm (A - B) ≤ polyOneNorm A + polyOneNorm B := by
  rw [polyOneNorm, polyOneNorm, polyOneNorm,
    ← (summable_polyOneNorm_term A).tsum_add (summable_polyOneNorm_term B)]
  refine (summable_polyOneNorm_term (A - B)).tsum_le_tsum (fun k ↦ ?_)
    ((summable_polyOneNorm_term A).add (summable_polyOneNorm_term B))
  rw [Polynomial.coeff_sub]
  exact abs_sub _ _

private lemma polyOneNorm_mul_X (P : Polynomial ℝ) :
    polyOneNorm (P * Polynomial.X) = polyOneNorm P := by
  rw [polyOneNorm, (summable_polyOneNorm_term (P * Polynomial.X)).tsum_eq_zero_add]
  simp [Polynomial.coeff_mul_X, polyOneNorm]

private lemma polyOneNorm_mul_X_pow (P : Polynomial ℝ) (m : ℕ) :
    polyOneNorm (P * Polynomial.X ^ m) = polyOneNorm P := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, polyOneNorm_mul_X, ih]

private def unitDiskPowBound (e : ℕ) : ℝ :=
  if e = 0 then 1 else if e = 1 then 0 else 2

private lemma unitDiskPowBound_nonneg (e : ℕ) : 0 ≤ unitDiskPowBound e := by
  rcases e with _ | _ | _
  · exact zero_le_one
  · exact le_rfl
  · norm_num [unitDiskPowBound]

private lemma polyOneNorm_mul_expSetMoebiusPoly_prime_pow_le {I : Set ℕ} (h1 : 1 ∈ I)
    (Q : Polynomial ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    polyOneNorm (Q * expSetMoebiusPoly I (p ^ e)) ≤
      polyOneNorm Q * unitDiskPowBound e := by
  rcases e with _ | _ | j
  · simp [unitDiskPowBound, (isMultiplicative_expSetMoebiusPoly I).map_one]
  · simp [unitDiskPowBound, expSetMoebiusPoly_prime h1 hp, polyOneNorm_zero]
  · change polyOneNorm (Q * expSetMoebiusPoly I (p ^ (j + 2))) ≤ polyOneNorm Q * 2
    rw [expSetMoebiusPoly_prime_pow_succ_succ I hp, mul_sub]
    calc polyOneNorm
          (Q * Polynomial.X ^ exponentIndicator I (j + 2) -
            Q * Polynomial.X ^ exponentIndicator I (j + 1))
        ≤ polyOneNorm (Q * Polynomial.X ^ exponentIndicator I (j + 2)) +
            polyOneNorm (Q * Polynomial.X ^ exponentIndicator I (j + 1)) :=
          polyOneNorm_sub_le _ _
      _ = polyOneNorm Q + polyOneNorm Q := by
          rw [polyOneNorm_mul_X_pow, polyOneNorm_mul_X_pow]
      _ = polyOneNorm Q * 2 := by ring

private lemma expSetMoebiusPoly_prod_prime_pow (I : Set ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    expSetMoebiusPoly I (∏ p ∈ S, p ^ e p) =
      ∏ p ∈ S, expSetMoebiusPoly I (p ^ e p) := by
  induction S using Finset.cons_induction with
  | empty => simp [(isMultiplicative_expSetMoebiusPoly I).map_one]
  | cons p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_cons.mpr (Or.inr hq))
    have hcop : (p ^ e p).Coprime (∏ q ∈ s, q ^ e q) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp (hs q hq)).mpr (ne_of_mem_of_not_mem hq hps).symm |>.pow _ _
    rw [Finset.prod_cons, Finset.prod_cons,
      (isMultiplicative_expSetMoebiusPoly I).map_mul_of_coprime hcop, ih hs]

private lemma polyOneNorm_prod_prime_pow_le {I : Set ℕ} (h1 : 1 ∈ I) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    polyOneNorm (∏ p ∈ S, expSetMoebiusPoly I (p ^ e p)) ≤
      ∏ p ∈ S, unitDiskPowBound (e p) := by
  induction S using Finset.cons_induction with
  | empty => simp [polyOneNorm_one]
  | cons p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_cons.mpr (Or.inr hq))
    rw [Finset.prod_cons, Finset.prod_cons, mul_comm (expSetMoebiusPoly I _),
      mul_comm (unitDiskPowBound _)]
    exact (polyOneNorm_mul_expSetMoebiusPoly_prime_pow_le h1 _ hp (e p)).trans
      (mul_le_mul_of_nonneg_right (ih hs) (unitDiskPowBound_nonneg (e p)))

private noncomputable def unitDiskMajorant (n : ℕ) : ℝ :=
  if n = 0 then 0 else (∏ p ∈ n.primeFactors, unitDiskPowBound (n.factorization p)) / (n : ℝ)

private lemma unitDiskMajorant_nonneg (n : ℕ) : 0 ≤ unitDiskMajorant n := by
  simp only [unitDiskMajorant]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ unitDiskPowBound_nonneg _) (Nat.cast_nonneg n)

private lemma polyOneNorm_expSetMoebiusPoly_div_le {I : Set ℕ} (h1 : 1 ∈ I) (n : ℕ) :
    polyOneNorm (expSetMoebiusPoly I n) / (n : ℝ) ≤ unitDiskMajorant n := by
  by_cases hn : n = 0
  · simp [hn, unitDiskMajorant, polyOneNorm_zero]
  · simp only [unitDiskMajorant, hn, ↓reduceIte]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      Nat.prod_factorization_pow_eq_self hn
    conv_lhs => rw [← hfac]
    rw [expSetMoebiusPoly_prod_prime_pow I n.primeFactors
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)]
    exact polyOneNorm_prod_prime_pow_le h1 n.primeFactors
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) n.factorization

private lemma unitDiskMajorant_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    unitDiskMajorant (m * n) = unitDiskMajorant m * unitDiskMajorant n := by
  by_cases hm : m = 0
  · simp [hm, unitDiskMajorant]
  by_cases hn : n = 0
  · simp [hn, unitDiskMajorant]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [unitDiskMajorant, hm, hn, hmn, ↓reduceIte, hcop.primeFactors_mul,
    Nat.factorization_mul hm hn, Nat.cast_mul]
  rw [Finset.prod_union hcop.disjoint_primeFactors, div_mul_div_comm]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ n.primeFactors :=
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hzero : n.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hn⟩)
    simp [Finsupp.add_apply, hzero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ m.primeFactors :=
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have hzero : m.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hm⟩)
    simp [Finsupp.add_apply, hzero]

private lemma unitDiskMajorant_prime {p : ℕ} (hp : p.Prime) : unitDiskMajorant p = 0 := by
  simp [unitDiskMajorant, hp.ne_zero, hp.primeFactors, hp.factorization_self, unitDiskPowBound]

private lemma unitDiskMajorant_prime_pow_succ_succ {p j : ℕ} (hp : p.Prime) :
    unitDiskMajorant (p ^ (j + 2)) = 2 / (p : ℝ) ^ (j + 2) := by
  have hp_ne : p ^ (j + 2) ≠ 0 := pow_ne_zero _ hp.ne_zero
  simp only [unitDiskMajorant, hp_ne, ↓reduceIte,
    Nat.primeFactors_prime_pow (by omega : j + 2 ≠ 0) hp, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.cast_pow]
  rfl

private lemma summable_unitDiskMajorant_prime_pow :
    Summable fun pk : Nat.Primes × ℕ ↦ unitDiskMajorant (pk.1 ^ (pk.2 + 2)) := by
  rw [summable_prod_of_nonneg (fun _ ↦ unitDiskMajorant_nonneg _)]
  have hterm : ∀ (p : Nat.Primes) (j : ℕ),
      unitDiskMajorant (p.1 ^ (j + 2)) =
        (2 / (p.1 : ℝ) ^ 2) * (1 / (p.1 : ℝ)) ^ j := fun p j ↦ by
    rw [unitDiskMajorant_prime_pow_succ_succ p.prop, one_div_pow, pow_add]
    have hp0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    field_simp [hp0]
  refine ⟨fun p ↦ ?_, ?_⟩
  · have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlt : 1 / (p.1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr hp1
    exact ((summable_geometric_of_lt_one (by positivity) hlt).mul_left
      (2 / (p.1 : ℝ) ^ 2)).congr fun j ↦ (hterm p j).symm
  · have hzeta : Summable fun p : Nat.Primes ↦ 4 * (1 / (p.1 : ℝ) ^ 2) :=
      ((hasSum_zeta_two.summable.comp_injective Nat.Primes.coe_nat_injective).mul_left 4).congr
        fun p ↦ by simp
    refine Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ unitDiskMajorant_nonneg _) (fun p ↦ ?_) hzeta
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.prop.two_le
    have hlt : 1 / (p.1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    simp_rw [hterm p]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]
    have hsub : (1 / 2 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by
      have : 1 / (p.1 : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two hp2
      linarith
    calc (2 / (p.1 : ℝ) ^ 2) * (1 - 1 / (p.1 : ℝ))⁻¹
        ≤ (2 / (p.1 : ℝ) ^ 2) * (1 / 2 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsub) (by positivity)
      _ = 4 * (1 / (p.1 : ℝ) ^ 2) := by ring

private lemma summable_unitDiskMajorant : Summable unitDiskMajorant := by
  let a : ℕ → ℝ := unitDiskMajorant
  have ha0 : a 0 = 0 := by simp [a, unitDiskMajorant]
  have ha1 : a 1 = 1 := by simp [a, unitDiskMajorant]
  have hamul : ∀ {m n : ℕ}, m.Coprime n → a (m * n) = a m * a n :=
    fun hmn ↦ unitDiskMajorant_mul_of_coprime hmn
  have hg_shift : Summable fun pk : Nat.Primes × ℕ ↦ a (pk.1 ^ (pk.2 + 2)) :=
    summable_unitDiskMajorant_prime_pow
  have hg_slice : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ a (p ^ e) := fun {p} hp ↦
    (_root_.summable_nat_add_iff 2).mp (by
      simpa only [Nat.add_assoc] using
        ((summable_prod_of_nonneg (fun _ ↦ unitDiskMajorant_nonneg _)).mp hg_shift).1
          (⟨p, hp⟩ : Nat.Primes))
  have hg_slice_norm : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ ‖a (p ^ e)‖ := fun {p} hp ↦
    (hg_slice hp).congr fun e ↦ (Real.norm_of_nonneg (unitDiskMajorant_nonneg _)).symm
  let b : Nat.Primes → ℝ := fun p ↦ ∑' k : ℕ, a (p ^ (k + 2))
  have hb_sum : Summable b :=
    ((summable_prod_of_nonneg (fun _ ↦ unitDiskMajorant_nonneg _)).mp hg_shift).2
  refine summable_of_sum_range_le (c := Real.exp (∑' p : Nat.Primes, b p))
    (fun _ ↦ unitDiskMajorant_nonneg _) fun N ↦ ?_
  have hprod := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    ha1 hamul hg_slice_norm N
  have hfac : ∀ p ∈ N.primesBelow, ∑' e : ℕ, a (p ^ e) ≤
      Real.exp (if hp : p.Prime then b (⟨p, hp⟩ : Nat.Primes) else 0) := fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hap : a p = 0 := unitDiskMajorant_prime hpp
    have hsum_e := hg_slice hpp
    have hsum_e1 : Summable fun k : ℕ ↦ a (p ^ (k + 1)) := by
      simpa only [Nat.add_assoc] using (_root_.summable_nat_add_iff 1).mpr hsum_e
    rw [hsum_e.tsum_eq_zero_add, pow_zero, ha1, hsum_e1.tsum_eq_zero_add, pow_one,
      hap, zero_add]
    simp only [hpp, ↓reduceDIte]
    simpa only [b, add_comm (1 : ℝ)] using Real.add_one_le_exp (∑' k : ℕ, a (p ^ (k + 2)))
  let embP : {p // p ∈ N.primesBelow} ↪ Nat.Primes :=
    ⟨fun x ↦ ⟨x.1, Nat.prime_of_mem_primesBelow x.2⟩,
      fun x y h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩
  have hsmooth_le : ∑' m : N.smoothNumbers, a m ≤ Real.exp (∑' p : Nat.Primes, b p) := by
    rw [hprod.2.tsum_eq]
    refine (Finset.prod_le_prod₀
      (fun _ _ ↦ tsum_nonneg fun _ ↦ unitDiskMajorant_nonneg _) hfac).trans ?_
    rw [← Real.exp_sum]
    gcongr
    calc ∑ p ∈ N.primesBelow, (if hp : p.Prime then b (⟨p, hp⟩ : Nat.Primes) else 0)
        = ∑ x ∈ N.primesBelow.attach, b (embP x) := by
          rw [← Finset.sum_attach]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx : x.1.Prime := Nat.prime_of_mem_primesBelow x.2
          simp only [hx, ↓reduceDIte]
          rfl
      _ = ∑ p ∈ N.primesBelow.attach.map embP, b p := (Finset.sum_map _ embP b).symm
      _ ≤ ∑' p : Nat.Primes, b p := hb_sum.sum_le_tsum _ fun _ _ ↦
          tsum_nonneg fun _ ↦ unitDiskMajorant_nonneg _
  let emb : {m // m ∈ (Finset.range N).erase 0} ↪ N.smoothNumbers :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1, fun p hp ↦
        (Nat.le_of_mem_primeFactorsList hp).trans_lt
          (Finset.mem_range.mp (Finset.mem_erase.mp x.2).2)⟩,
      fun x y h ↦ Subtype.ext (congrArg (fun z : N.smoothNumbers ↦ z.1) h)⟩
  have hsum_erase : ∑ m ∈ Finset.range N, a m = ∑ m ∈ (Finset.range N).erase 0, a m := by
    by_cases h0 : 0 ∈ Finset.range N
    · rw [← Finset.add_sum_erase (Finset.range N) a h0, ha0, zero_add]
    · rw [Finset.erase_eq_of_notMem h0]
  have hsmooth_sum : Summable fun m : N.smoothNumbers ↦ a m :=
    hprod.1.congr fun m ↦ Real.norm_of_nonneg (unitDiskMajorant_nonneg _)
  calc ∑ m ∈ Finset.range N, a m = ∑ m ∈ (Finset.range N).erase 0, a m := hsum_erase
    _ = ∑ x ∈ ((Finset.range N).erase 0).attach, (fun z : N.smoothNumbers ↦ a z.1) (emb x) := by
        rw [← Finset.sum_attach]
        rfl
    _ = ∑ y ∈ ((Finset.range N).erase 0).attach.map emb, a y.1 :=
        (Finset.sum_map _ emb (fun z : N.smoothNumbers ↦ a z.1)).symm
    _ ≤ ∑' m : N.smoothNumbers, a m :=
        hsmooth_sum.sum_le_tsum _ (fun _ _ ↦ unitDiskMajorant_nonneg _)
    _ ≤ Real.exp (∑' p : Nat.Primes, b p) := hsmooth_le

private lemma summable_polyOneNorm_expSetMoebiusPoly_div {I : Set ℕ} (h1 : 1 ∈ I) :
    Summable fun n : ℕ ↦ polyOneNorm (expSetMoebiusPoly I n) / (n : ℝ) :=
  Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (polyOneNorm_nonneg _) (Nat.cast_nonneg n))
    (polyOneNorm_expSetMoebiusPoly_div_le h1)
    summable_unitDiskMajorant

/-- When $1 \in I$, the weighted Möbius series $\sum_{n=1}^\infty |(F_{I, k} * \mu)(n)| / n$
converges absolutely for every $k \in \mathbb{N}$. -/
theorem summable_abs_exponentSetMoebiusCoeff_div {I : Set ℕ} (h1 : 1 ∈ I) (k : ℕ) :
    Summable fun n : ℕ ↦ |exponentSetMoebiusCoeff I k n| / (n : ℝ) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_polyOneNorm_expSetMoebiusPoly_div h1)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [← coeff_expSetMoebiusPoly]
  exact coeff_le_polyOneNorm (expSetMoebiusPoly I n) k

private lemma tendsto_count_exponentSum_eq_div_of_one_mem {I : Set ℕ} (h1 : 1 ∈ I) (k : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter
          fun y ↦ exponentSum (exponentIndicator I) y = k).card : ℝ) / x)
      atTop (𝓝 (exponentSetLevelDensity I k)) := by
  rw [exponentSetLevelDensity_of_one_mem h1]
  refine (tendsto_sum_div_of_summable_moebius_div (exponentSetLevelIndicator I k)
    (summable_abs_exponentSetMoebiusCoeff_div h1 k)).congr fun x ↦ ?_
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_ge : 1 ≤ y := (Finset.mem_Icc.mp hy).1
  have hy0 : y ≠ 0 := by omega
  rw [exponentSetLevelIndicator_apply hy0]
  by_cases hg : exponentSum (exponentIndicator I) y = k
  · simp [hg]
  · simp [hg]

/-! ### Case $1 \notin I$: Truncation Argument Showing $d_k = 0$ and Open-Disk Decay -/

private lemma pow_anti_of_nonneg_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {a b : ℕ}
    (hab : a ≤ b) :
    r ^ b ≤ r ^ a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [pow_succ]
    calc r ^ b * r ≤ r ^ b * 1 := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0 b)
      _ = r ^ b := mul_one _
      _ ≤ r ^ a := ih

private noncomputable def truncExpIndicator (I : Set ℕ) (s : Finset Nat.Primes)
    (α p : ℕ) : ℕ := by
  classical
  exact if ∃ q ∈ s, (q : ℕ) = p then exponentIndicator I α else 0

private lemma primeExponentSum_truncExpIndicator_le (I : Set ℕ) (s : Finset Nat.Primes) (u : ℕ) :
    primeExponentSum (truncExpIndicator I s) u ≤ exponentSum (exponentIndicator I) u := by
  rw [primeExponentSum_def, exponentSum_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  classical
  simp only [truncExpIndicator]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

private noncomputable def realExpEulerFactor (I : Set ℕ) (r : ℝ) (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) *
    (1 + ∑' i : ℕ, r ^ exponentIndicator I (i + 1) / (p : ℝ) ^ (i + 1))

private lemma summable_rpow_exponentIndicator_div {I : Set ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {p : ℕ} (hp : p.Prime) :
    Summable fun i : ℕ ↦ r ^ exponentIndicator I (i + 1) / (p : ℝ) ^ (i + 1) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    (summable_one_div_prime_pow_succ hp)
  refine div_le_div_of_nonneg_right (pow_le_one₀ hr0 hr1) (by positivity)

private lemma realExpEulerFactor_nonneg {I : Set ℕ} {r : ℝ} (hr0 : 0 ≤ r) {p : ℕ} (hp : p.Prime) :
    0 ≤ realExpEulerFactor I r p := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h1 : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have h2 : 0 ≤ 1 + ∑' i : ℕ, r ^ exponentIndicator I (i + 1) / (p : ℝ) ^ (i + 1) :=
    add_nonneg zero_le_one (tsum_nonneg fun _ ↦ by positivity)
  exact mul_nonneg h1 h2

private lemma realExpEulerFactor_le_one_sub {I : Set ℕ} (h1 : 1 ∉ I) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {p : ℕ} (hp : p.Prime) :
    realExpEulerFactor I r p ≤ 1 - (1 - r) / (2 * (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hsub0 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hsum_r := summable_rpow_exponentIndicator_div (I := I) hr0 hr1 hp
  have hsum_1 := summable_one_div_prime_pow_succ hp
  have hsplit_r := hsum_r.tsum_eq_zero_add
  have hsplit_1 := hsum_1.tsum_eq_zero_add
  simp only [zero_add, pow_one, exponentIndicator_of_notMem h1] at hsplit_r hsplit_1
  have hsum_tail_r : Summable fun j : ℕ ↦
      r ^ exponentIndicator I (j + 2) / (p : ℝ) ^ (j + 2) := by
    simpa only [Nat.add_assoc] using (_root_.summable_nat_add_iff 1).mpr hsum_r
  have hsum_tail_1 : Summable fun j : ℕ ↦ 1 / (p : ℝ) ^ (j + 2) := by
    simpa only [Nat.add_assoc] using (_root_.summable_nat_add_iff 1).mpr hsum_1
  have htail_le : (∑' j : ℕ, r ^ exponentIndicator I (j + 2) / (p : ℝ) ^ (j + 2)) ≤
      ∑' j : ℕ, 1 / (p : ℝ) ^ (j + 2) :=
    hsum_tail_r.tsum_le_tsum
      (fun j ↦ div_le_div_of_nonneg_right (pow_le_one₀ hr0 hr1) (by positivity)) hsum_tail_1
  have htsum_le : (∑' i : ℕ, r ^ exponentIndicator I (i + 1) / (p : ℝ) ^ (i + 1)) ≤
      1 / ((p : ℝ) - 1) - (1 - r) / (p : ℝ) := by
    have h1_val := tsum_one_div_prime_pow_succ hp
    rw [hsplit_r]
    rw [hsplit_1] at h1_val
    have hsub_r : (1 - r) / (p : ℝ) = 1 / (p : ℝ) - r / (p : ℝ) := sub_div 1 r (p : ℝ)
    change r / (p : ℝ) + ∑' j : ℕ, r ^ exponentIndicator I (j + 2) / (p : ℝ) ^ (j + 2) ≤
      1 / ((p : ℝ) - 1) - (1 - r) / (p : ℝ)
    have h1_val' : 1 / (p : ℝ) + ∑' j : ℕ, 1 / (p : ℝ) ^ (j + 2) = 1 / ((p : ℝ) - 1) := h1_val
    linarith
  have hfac_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hprod_le : realExpEulerFactor I r p ≤
      (1 - 1 / (p : ℝ)) * (1 + (1 / ((p : ℝ) - 1) - (1 - r) / (p : ℝ))) :=
    mul_le_mul_of_nonneg_left (by linarith) hfac_nonneg
  have halg : (1 - 1 / (p : ℝ)) * (1 + (1 / ((p : ℝ) - 1) - (1 - r) / (p : ℝ))) =
      1 - (((p : ℝ) - 1) / (p : ℝ)) * ((1 - r) / (p : ℝ)) := by
    field_simp [hp0, hsub0]
    ring
  have hhalf : (1 / 2 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hstep : (1 / 2 : ℝ) * ((1 - r) / (p : ℝ)) ≤
      (((p : ℝ) - 1) / (p : ℝ)) * ((1 - r) / (p : ℝ)) :=
    mul_le_mul_of_nonneg_right hhalf (div_nonneg (by linarith) (by positivity))
  have hrew : (1 / 2 : ℝ) * ((1 - r) / (p : ℝ)) = (1 - r) / (2 * (p : ℝ)) := by ring
  linarith

private lemma hasProd_realExpEulerFactor_zero {I : Set ℕ} (h1 : 1 ∉ I) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasProd (fun p : Nat.Primes ↦ realExpEulerFactor I r p) 0 := by
  have hu0 : ∀ p : Nat.Primes, 0 ≤ 1 - realExpEulerFactor I r p := fun p ↦ by
    have hle := realExpEulerFactor_le_one_sub h1 hr0 hr1.le p.prop
    have hpos : 0 ≤ (1 - r) / (2 * (p : ℝ)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hu1 : ∀ p : Nat.Primes, 1 - realExpEulerFactor I r p ≤ 1 := fun p ↦ by
    have hnn := realExpEulerFactor_nonneg (I := I) hr0 p.prop
    linarith
  have hnotsum : ¬ Summable fun p : Nat.Primes ↦ 1 - realExpEulerFactor I r p := by
    intro hsum
    apply Nat.Primes.not_summable_one_div
    have hscaled : Summable fun p : Nat.Primes ↦
        ((1 - r) / 2) * (1 / (p : ℝ)) := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (by linarith) (by positivity)) (fun p ↦ ?_) hsum
      have hle := realExpEulerFactor_le_one_sub h1 hr0 hr1.le p.prop
      have hrew : ((1 - r) / 2) * (1 / (p : ℝ)) = (1 - r) / (2 * (p : ℝ)) := by ring
      linarith
    have hc : (2 / (1 - r)) * ((1 - r) / 2) = 1 := by
      have hne : 1 - r ≠ 0 := by linarith
      field_simp [hne]
    refine (hscaled.mul_left (2 / (1 - r))).congr fun p ↦ ?_
    rw [← mul_assoc, hc, one_mul]
  simpa using hasProd_one_sub_zero_of_not_summable hu0 hu1 hnotsum

private lemma tendsto_trunc_rpow_mean {I : Set ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (s : Finset Nat.Primes) :
    Tendsto
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, r ^ primeExponentSum (truncExpIndicator I s) n) / x)
      atTop (𝓝 (∏ p ∈ s, realExpEulerFactor I r p)) := by
  let g_s := primeExponentSum (truncExpIndicator I s)
  let f_s := dirichletGenTerm g_s 0 (r : ℂ)
  have hf_s : f_s.IsMultiplicative :=
    isMultiplicative_dirichletGenTerm (primeExponentSum_one _)
      (fun hm hn hcop ↦ primeExponentSum_mul_of_coprime _ hm hn hcop) 0 (r : ℂ)
  have hf_apply : ∀ {n : ℕ}, n ≠ 0 → f_s n = (r : ℂ) ^ g_s n := fun {n} hn ↦ by
    simp [f_s, dirichletGenTerm_apply hn]
  have hp1 : Summable fun p : Nat.Primes ↦ ‖f_s p - 1‖ / (p : ℝ) := by
    refine summable_of_ne_finset_zero (s := s) fun p hp ↦ ?_
    have hnot : ¬ ∃ q ∈ s, (q : ℕ) = (p : ℕ) := by
      rintro ⟨q, hqs, hqp⟩
      exact hp (Subtype.ext hqp ▸ hqs)
    have hgp : g_s p = 0 := by
      classical
      simp [g_s, primeExponentSum_prime _ p.prop, truncExpIndicator, hnot]
    rw [hf_apply p.prop.ne_zero, hgp]
    simp
  have hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f_s (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun pk ↦ ?_)
      ArithmeticFunction.summable_pow_I_prime_pow_ge_two
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpos : (0 : ℝ) < ((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero (pk.2 + 2) pk.1.prop.ne_zero)
    have hnorm1 : ‖((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) ^ Complex.I‖ = 1 := by
      have hcast : ((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) = (((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) : ℂ) := by
        norm_cast
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.I_re, Real.rpow_zero]
    rw [hnorm1, hf_apply (pow_ne_zero _ pk.1.prop.ne_zero), norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact pow_le_one₀ hr0 hr1
  obtain ⟨M, hmean, hprod⟩ := hf_s.hasMeanValue_eulerProduct_hasProd hp1 hp2
  have hfac_eq : ∀ p : Nat.Primes,
      1 + (f_s p - 1) / (p : ℂ) +
          ∑' k : ℕ, (f_s (p ^ (k + 2)) - f_s (p ^ (k + 1))) / (p : ℂ) ^ (k + 2) =
        if p ∈ s then (realExpEulerFactor I r p : ℂ) else 1 := fun p ↦ by
    by_cases hps : p ∈ s
    · have hex : ∃ q ∈ s, (q : ℕ) = (p : ℕ) := ⟨p, hps, rfl⟩
      have hval : ∀ m : ℕ, 1 ≤ m → f_s (p ^ m) = (r : ℂ) ^ exponentIndicator I m := by
        intro m hm
        rw [hf_apply (pow_ne_zero _ p.prop.ne_zero)]
        congr 1
        classical
        simp [g_s, primeExponentSum_prime_pow _ p.prop hm, truncExpIndicator, hex]
      have hsum_c : Summable fun i : ℕ ↦
          (r : ℂ) ^ exponentIndicator I (i + 1) / (p : ℂ) ^ (i + 1) := by
        have hsr := summable_rpow_exponentIndicator_div (I := I) hr0 hr1 p.prop
        simpa using (Complex.hasSum_ofReal.mpr hsr.hasSum).summable
      have hw := wintner_eulerFactor_eq_one_sub_inv_mul
        (a := fun i ↦ (r : ℂ) ^ exponentIndicator I (i + 1)) (p := p) hsum_c
      have hfp : f_s p = (r : ℂ) ^ exponentIndicator I 1 := by simpa using hval 1 le_rfl
      have hfk : (∑' k : ℕ, (f_s (p ^ (k + 2)) - f_s (p ^ (k + 1))) / (p : ℂ) ^ (k + 2)) =
          ∑' k : ℕ, ((r : ℂ) ^ exponentIndicator I (k + 2) -
            (r : ℂ) ^ exponentIndicator I (k + 1)) / (p : ℂ) ^ (k + 2) := by
        refine tsum_congr fun k ↦ ?_
        rw [hval (k + 2) (by omega), hval (k + 1) (by omega)]
      simp only [hps, ↓reduceIte, realExpEulerFactor]
      rw [hfp, hfk, hw]
      push_cast
      rfl
    · have hnot : ¬ ∃ q ∈ s, (q : ℕ) = (p : ℕ) := by
        rintro ⟨q, hqs, hqp⟩
        exact hps (Subtype.ext hqp ▸ hqs)
      have hval : ∀ m : ℕ, 1 ≤ m → f_s (p ^ m) = 1 := by
        intro m hm
        rw [hf_apply (pow_ne_zero _ p.prop.ne_zero)]
        have hgm : g_s (p ^ m) = 0 := by
          classical
          simp [g_s, primeExponentSum_prime_pow _ p.prop hm, truncExpIndicator, hnot]
        simp [hgm]
      have hfp : f_s p = 1 := by simpa using hval 1 le_rfl
      have hfk : (∑' k : ℕ, (f_s (p ^ (k + 2)) - f_s (p ^ (k + 1))) / (p : ℂ) ^ (k + 2)) = 0 := by
        refine (tsum_congr fun k ↦ ?_).trans tsum_zero
        rw [hval (k + 2) (by omega), hval (k + 1) (by omega), sub_self, zero_div]
      simp [hps, hfp, hfk]
  have hM : M = ((∏ p ∈ s, realExpEulerFactor I r p : ℝ) : ℂ) := by
    rw [← hprod.tprod_eq, tprod_congr hfac_eq, tprod_eq_prod (s := s)]
    · rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun p hp ↦ by simp [hp]
    · intro p hp
      simp [hp]
  rw [hM] at hmean
  rw [← ArithmeticFunction.hasMeanValue_ofReal_iff]
  refine hmean.congr_of_pos fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by omega
  rw [hf_apply hn0]
  push_cast
  rfl

/-- When $1 \notin I$ and $0 \le r < 1$, the Cesàro mean of $r^{g(n)}$ converges to $0$. -/
theorem tendsto_sum_rpow_exponentSum_div_zero_of_one_notMem {I : Set ℕ} (h1 : 1 ∉ I) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, r ^ exponentSum (exponentIndicator I) n) / x)
      atTop (𝓝 0) := by
  have hprod0 := hasProd_realExpEulerFactor_zero h1 hr0 hr1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hprod0 (ε / 2) (half_pos hε))
  have hs_lt : ∏ p ∈ s, realExpEulerFactor I r p < ε / 2 := by
    have hdist := hs s le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hlim_s := tendsto_trunc_rpow_mean (I := I) hr0 hr1.le s
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Metric.tendsto_nhds.mp hlim_s (ε / 2) (half_pos hε)] with x hx1 hx_s
  have hnonneg : 0 ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, r ^ exponentSum (exponentIndicator I) n) / x :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  rw [Real.dist_eq] at hx_s
  have hle_trunc : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, r ^ exponentSum (exponentIndicator I) n) / x ≤
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, r ^ primeExponentSum (truncExpIndicator I s) n) / x := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
    exact pow_anti_of_nonneg_of_le_one hr0 hr1.le (primeExponentSum_truncExpIndicator_le I s n)
  have hlt_s :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, r ^ primeExponentSum (truncExpIndicator I s) n) / x < ε := by
    linarith [(le_abs_self _).trans_lt hx_s]
  exact hle_trunc.trans_lt hlt_s

/-! ### Unconditional Existence of Level-Set Densities $d_k$ (`main.tex:116`) -/

/-- **Level-set counting limit (`main.tex:116`)**: For *every* exponent set $I \subseteq \mathbb{N}$
and every $k \in \mathbb{N}$, the proportion of integers $1 \le y \le x$ satisfying
`exponentSum (exponentIndicator I) y = k` converges to `exponentSetLevelDensity I k` as
$x \to \infty$. -/
theorem tendsto_count_exponentSum_eq_div (I : Set ℕ) (k : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter
          fun y ↦ exponentSum (exponentIndicator I) y = k).card : ℝ) / x)
      atTop (𝓝 (exponentSetLevelDensity I k)) := by
  classical
  by_cases h1 : 1 ∈ I
  · exact tendsto_count_exponentSum_eq_div_of_one_mem h1 k
  · rw [exponentSetLevelDensity_of_one_notMem h1]
    have hmean0 := tendsto_sum_rpow_exponentSum_div_zero_of_one_notMem h1
      (r := 1 / 2) (by positivity) (by norm_num)
    have hscaled : Tendsto
        (fun x : ℝ ↦
          (2 : ℝ) ^ k *
            ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 2 : ℝ) ^ exponentSum (exponentIndicator I) n) / x))
        atTop (𝓝 0) := by
      simpa using hmean0.const_mul ((2 : ℝ) ^ k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right ?_ hx.le
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : exponentSum (exponentIndicator I) y = k
      · have hcancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
          rw [one_div_pow, mul_one_div_cancel (by positivity)]
        simp only [hy, ↓reduceIte, Nat.cast_one, hcancel, le_rfl]
      · simp only [hy, ↓reduceIte, Nat.cast_zero]
        positivity

/-- **Level-set natural asymptotic density (`main.tex:116`)**: For every $I \subseteq \mathbb{N}$
and every $k \in \mathbb{N}$, the level set
$\{y \in \mathbb{N} \mid 1 \le y \wedge \text{exponentSum } (\text{exponentIndicator } I)\ y = k\}$
has natural asymptotic density `exponentSetLevelDensity I k`. -/
theorem hasAsymptoticDensity_exponentSum_eq (I : Set ℕ) (k : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity
      {y : ℕ | 1 ≤ y ∧ exponentSum (exponentIndicator I) y = k}
      (exponentSetLevelDensity I k) :=
  hasAsymptoticDensity_of_tendsto_card_Icc_div
    (fun y ↦ exponentSum (exponentIndicator I) y = k)
    (tendsto_count_exponentSum_eq_div I k)

/-- **Eq. (9) (`main.tex:119`)**: $\lim_{x \to \infty} Q(x; I) / x = d_0$ for every exponent set
$I \subseteq \mathbb{N}$. -/
theorem tendsto_countExponentSet_div_eq_levelDensity_zero (I : Set ℕ) :
    Tendsto (fun x : ℝ ↦ (countExponentSet I x : ℝ) / x) atTop
      (𝓝 (exponentSetLevelDensity I 0)) := by
  refine (tendsto_count_exponentSum_eq_div I 0).congr fun x ↦ ?_
  rw [countExponentSet_eq_countZeroPrimeExponentSum, countZeroPrimeExponentSum_def]
  congr 1
  congr 1
  congr 1
  ext n
  simp [primeExponentSum_const_right]

/-- **Eq. (8) (`main.tex:117`)**: $d_0$ equals the Euler product of Theorem 4 for
`exponentIndicator I` (and, for ordered interval unions, the telescoping product of Theorem 3). -/
theorem exponentSetLevelDensity_zero_eq_tprod (I : Set ℕ) :
    exponentSetLevelDensity I 0 =
      ∏' p : Nat.Primes,
        primeExponentEulerFactor (fun α _ ↦ exponentIndicator I α) p := by
  have hlim1 := tendsto_countExponentSet_div_eq_levelDensity_zero I
  have hlim2 : Tendsto (fun x : ℝ ↦ (countExponentSet I x : ℝ) / x) atTop
      (𝓝 (∏' p : Nat.Primes,
        primeExponentEulerFactor (fun α _ ↦ exponentIndicator I α) p)) := by
    simpa only [countExponentSet_eq_countZeroPrimeExponentSum, primeExponentEulerFactor_def] using
      tendsto_countZeroPrimeExponentSum_div
        (h := fun α _ ↦ exponentIndicator I α)
        (fun i _ _ _ ↦ exponentIndicator_mem_zero_one I i)
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### Complete Three-Way Generating-Function Identity Eq. (7) (`main.tex:114`) -/

private noncomputable def expSetZFun (I : Set ℕ) (z : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else z ^ exponentSum (exponentIndicator I) n, by simp⟩

private lemma tsum_exponentSetMoebiusCoeff_mul_pow (I : Set ℕ) (z : ℂ) (n : ℕ) :
    ∑' k : ℕ, (exponentSetMoebiusCoeff I k n : ℂ) * z ^ k =
      (expSetZFun I z * (μ : ArithmeticFunction ℂ)) n := by
  let S : Finset ℕ :=
    n.divisorsAntidiagonal.image fun x ↦ exponentSum (exponentIndicator I) x.1
  have hzero : ∀ k ∉ S, (exponentSetMoebiusCoeff I k n : ℂ) * z ^ k = 0 := fun k hk ↦ by
    have hcoeff0 : exponentSetMoebiusCoeff I k n = 0 := by
      simp only [exponentSetMoebiusCoeff, ArithmeticFunction.mul_apply,
        ArithmeticFunction.intCoe_apply]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : exponentSum (exponentIndicator I) x.1 ≠ k := fun heq ↦
        hk (Finset.mem_image.mpr ⟨x, hx, heq⟩)
      simp [exponentSetLevelIndicator, hne]
    simp [hcoeff0]
  rw [tsum_eq_sum hzero]
  simp only [exponentSetMoebiusCoeff, expSetZFun, ArithmeticFunction.mul_apply,
    ArithmeticFunction.intCoe_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx1 : x.1 ≠ 0 := by
    rintro h0
    have hmul := Nat.mem_divisorsAntidiagonal.mp hx
    rw [h0, zero_mul] at hmul
    exact hmul.2 hmul.1.symm
  have hmem : exponentSum (exponentIndicator I) x.1 ∈ S := Finset.mem_image_of_mem _ hx
  have hterm : ∀ k ∈ S,
      (exponentSetLevelIndicator I k x.1 : ℂ) * (μ x.2 : ℂ) * z ^ k =
        if k = exponentSum (exponentIndicator I) x.1 then
          z ^ exponentSum (exponentIndicator I) x.1 * (μ x.2 : ℂ)
        else 0 := by
    intro k _
    rw [exponentSetLevelIndicator_apply hx1]
    by_cases hk : exponentSum (exponentIndicator I) x.1 = k
    · subst hk
      simp [mul_comm]
    · have hk' : k ≠ exponentSum (exponentIndicator I) x.1 := Ne.symm hk
      simp [hk, hk']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (exponentSum (exponentIndicator I) x.1)]
  simp [hx1, hmem]

/-- When $1 \in I$ and $\|z\| \le 1$, the generating series $\sum_{k=0}^\infty d_k z^k$ converges
absolutely. -/
theorem summable_norm_exponentSetLevelDensity_mul_pow {I : Set ℕ} (h1 : 1 ∈ I) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    Summable fun k : ℕ ↦ ‖(exponentSetLevelDensity I k : ℂ) * z ^ k‖ := by
  let H : ℕ × ℕ → ℝ := fun km ↦ |(expSetMoebiusPoly I km.2).coeff km.1| / (km.2 : ℝ)
  have hH_swap : Summable fun mk : ℕ × ℕ ↦ H mk.swap := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun m ↦ (summable_polyOneNorm_term (expSetMoebiusPoly I m)).div_const (m : ℝ), ?_⟩
    refine (summable_polyOneNorm_expSetMoebiusPoly_div h1).congr fun m ↦ ?_
    dsimp only [H, Prod.swap]
    rw [tsum_div_const, polyOneNorm]
  have hH : Summable H := by
    simpa only [Function.comp_def, Prod.swap_swap] using
      hH_swap.comp_injective Prod.swap_injective
  have hmajor : Summable fun k : ℕ ↦ ∑' m : ℕ, H (k, m) :=
    ((summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hH).2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmajor
  rw [exponentSetLevelDensity_of_one_mem h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow]
  have hs := summable_abs_exponentSetMoebiusCoeff_div h1 k
  have hs_norm : Summable fun m : ℕ ↦ ‖exponentSetMoebiusCoeff I k m / (m : ℝ)‖ :=
    hs.congr fun m ↦ by simp [Real.norm_eq_abs]
  have habs : |∑' m : ℕ, exponentSetMoebiusCoeff I k m / (m : ℝ)| ≤
      ∑' m : ℕ, |exponentSetMoebiusCoeff I k m| / (m : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_div, Nat.abs_cast] using norm_tsum_le_tsum_norm hs_norm
  calc |∑' m : ℕ, exponentSetMoebiusCoeff I k m / (m : ℝ)| * ‖z‖ ^ k
      ≤ (∑' m : ℕ, |exponentSetMoebiusCoeff I k m| / (m : ℝ)) * 1 :=
        mul_le_mul habs (pow_le_one₀ (norm_nonneg z) hz) (pow_nonneg (norm_nonneg z) k)
          (tsum_nonneg fun _ ↦ by positivity)
    _ = ∑' m : ℕ, H (k, m) := by
        rw [mul_one]
        refine tsum_congr fun m ↦ ?_
        dsimp only [H]
        rw [coeff_expSetMoebiusPoly]

/-- When $1 \in I$ and $\|z\| \le 1$, $\sum_{k=0}^\infty d_k z^k$ equals the Euler product of
Eq. (7) (`main.tex:114`). -/
theorem tsum_exponentSetLevelDensity_mul_pow_eq_tprod_of_one_mem {n : ℕ} {a b : ℕ → ℕ}
    (h1 : 1 ∈ intervalUnion n a b) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑' k : ℕ, (exponentSetLevelDensity (intervalUnion n a b) k : ℂ) * z ^ k =
      ∏' p : Nat.Primes,
        ((1 - 1 / (p : ℂ)) *
          (1 +
            (∑' i : ℕ, if i + 1 ∈ intervalUnion n a b then 1 / (p : ℂ) ^ (i + 1) else 0) +
            (∑' i : ℕ, if i + 1 ∉ intervalUnion n a b then z / (p : ℂ) ^ (i + 1) else 0))) := by
  let I := intervalUnion n a b
  let G : ℕ → ℕ → ℂ := fun m k ↦ (exponentSetMoebiusCoeff I k m : ℂ) * z ^ k / (m : ℂ)
  have hG_le : ∀ m k : ℕ, ‖G m k‖ ≤ |(expSetMoebiusPoly I m).coeff k| / (m : ℝ) :=
    fun m k ↦ by
      have hnorm : ‖G m k‖ = (|exponentSetMoebiusCoeff I k m| * ‖z‖ ^ k) / (m : ℝ) := by simp [G]
      rw [hnorm, ← coeff_expSetMoebiusPoly]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
      calc |(expSetMoebiusPoly I m).coeff k| * ‖z‖ ^ k
          ≤ |(expSetMoebiusPoly I m).coeff k| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (abs_nonneg _)
        _ = |(expSetMoebiusPoly I m).coeff k| := mul_one _
  have hG_summable : Summable (Function.uncurry G) := by
    refine Summable.of_norm ?_
    change Summable fun mk : ℕ × ℕ ↦ ‖G mk.1 mk.2‖
    have hdom_prod : Summable fun mk : ℕ × ℕ ↦
        |(expSetMoebiusPoly I mk.1).coeff mk.2| / (mk.1 : ℝ) := by
      rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
      refine ⟨fun m ↦ (summable_polyOneNorm_term (expSetMoebiusPoly I m)).div_const (m : ℝ), ?_⟩
      refine (summable_polyOneNorm_expSetMoebiusPoly_div h1).congr fun m ↦ ?_
      dsimp only
      rw [tsum_div_const, polyOneNorm]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun mk ↦ hG_le mk.1 mk.2) hdom_prod
  have hcomm : (∑' k : ℕ, ∑' m : ℕ, G m k) = ∑' m : ℕ, ∑' k : ℕ, G m k := hG_summable.tsum_comm
  have hlhs : (∑' k : ℕ, ∑' m : ℕ, G m k) =
      ∑' k : ℕ, (exponentSetLevelDensity I k : ℂ) * z ^ k := by
    refine tsum_congr fun k ↦ ?_
    rw [exponentSetLevelDensity_of_one_mem h1, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    simp only [G, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have hrhs : (∑' m : ℕ, ∑' k : ℕ, G m k) =
      ∑' m : ℕ, (expSetZFun I z * (μ : ArithmeticFunction ℂ)) m / (m : ℂ) := by
    refine tsum_congr fun m ↦ ?_
    simp_rw [G]
    rw [tsum_div_const, tsum_exponentSetMoebiusCoeff_mul_pow]
  have hf_mult : (expSetZFun I z).IsMultiplicative := by
    have hfeq : dirichletGenTerm (exponentSum (exponentIndicator I)) 0 z = expSetZFun I z := by
      ext m
      by_cases hm : m = 0
      · simp [expSetZFun, hm]
      · simp [expSetZFun, dirichletGenTerm_apply hm, hm]
    rw [← hfeq]
    exact isMultiplicative_dirichletGenTerm (exponentSum_one _)
      (fun hm hn hcop ↦ exponentSum_mul_of_coprime _ hm hn hcop) 0 z
  have hp1 : Summable fun p : Nat.Primes ↦ ‖expSetZFun I z p - 1‖ / (p : ℝ) := by
    refine summable_zero.congr fun p ↦ ?_
    simp [I, expSetZFun, p.prop.ne_zero, exponentSum_prime _ p.prop,
      exponentIndicator_of_mem h1]
  have hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖expSetZFun I z (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun pk ↦ ?_)
      ArithmeticFunction.summable_pow_I_prime_pow_ge_two
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpos : (0 : ℝ) < ((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero (pk.2 + 2) pk.1.prop.ne_zero)
    have hnorm1 : ‖((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) ^ Complex.I‖ = 1 := by
      have hcast : ((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) = (((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) : ℂ) := by
        norm_cast
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.I_re, Real.rpow_zero]
    rw [hnorm1]
    simp only [expSetZFun, ArithmeticFunction.coe_mk, pow_ne_zero _ pk.1.prop.ne_zero,
      ↓reduceIte, norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  have hmean_moeb := hf_mult.hasMeanValue_tsum_moebius_div hp1 hp2
  have hmean_nat : Tendsto
      (fun m : ℕ ↦ (∑ k ∈ Finset.Icc 1 m, z ^ exponentSum (exponentIndicator I) k) / (m : ℂ))
      atTop (𝓝 (∑' m : ℕ, (expSetZFun I z * (μ : ArithmeticFunction ℂ)) m / (m : ℂ))) := by
    refine hmean_moeb.tendsto_nat.congr fun m ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    simp [expSetZFun, hk0]
  have hlim_M := tendsto_mean_zpow_exponentSum_exponentIndicator h1 hz
  have hmoeb_eq_M := tendsto_nhds_unique hmean_nat hlim_M
  rw [← hlhs, hcomm, hrhs, hmoeb_eq_M]

/-- **Complete three-way identity Eq. (7) (`main.tex:114`) when $1 \in I$**:
For $I = \bigcup_{j=1}^n [a_j, b_j]$ with $1 \in I$ and *every* $z \in \mathbb{C}$ with
$\|z\| \le 1$, the Cesàro mean $\frac{1}{m} \sum_{k=1}^m z^{g(k)}$, the generating series
$\sum_{k=0}^\infty d_k z^k$, and the Euler product
$\prod_p (1 - 1/p)(1 + \sum_{i \in I} 1/p^i + \sum_{i \notin I} z/p^i)$ all converge
unconditionally (`Tendsto`, `HasSum`, `HasProd`) to the same complex value. -/
theorem eq7_triple_identity_of_one_mem {n : ℕ} {a b : ℕ → ℕ}
    (h1 : 1 ∈ intervalUnion n a b) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let I := intervalUnion n a b
    let M := ∏' p : Nat.Primes,
      ((1 - 1 / (p : ℂ)) *
        (1 +
          (∑' i : ℕ, if i + 1 ∈ I then 1 / (p : ℂ) ^ (i + 1) else 0) +
          (∑' i : ℕ, if i + 1 ∉ I then z / (p : ℂ) ^ (i + 1) else 0)))
    Summable (fun k : ℕ ↦ ‖(exponentSetLevelDensity I k : ℂ) * z ^ k‖) ∧
    HasSum (fun k : ℕ ↦ (exponentSetLevelDensity I k : ℂ) * z ^ k) M ∧
    Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ Finset.Icc 1 m, z ^ exponentSum (exponentIndicator I) k) / (m : ℂ))
      atTop (𝓝 M) := by
  intro I M
  have hsum := summable_norm_exponentSetLevelDensity_mul_pow h1 hz
  have heq : ∑' k : ℕ, (exponentSetLevelDensity I k : ℂ) * z ^ k = M :=
    tsum_exponentSetLevelDensity_mul_pow_eq_tprod_of_one_mem h1 hz
  refine ⟨hsum, ?_, tendsto_mean_zpow_exponentSum_exponentIndicator h1 hz⟩
  rw [← heq]
  exact hsum.of_norm.hasSum

/-- **Complete three-way identity Eq. (7) (`main.tex:114`) on the open disk $\|z\| < 1$**:
For *every* ordered interval sequence (whether $1 \in I$ or $1 \notin I$) and every
$z \in \mathbb{C}$ with $\|z\| < 1$, all three expressions in Eq. (7) converge unconditionally to
the same value. -/
theorem eq7_triple_identity_of_norm_lt_one (n : ℕ) (a b : ℕ → ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    let I := intervalUnion n a b
    let M := ∏' p : Nat.Primes,
      ((1 - 1 / (p : ℂ)) *
        (1 +
          (∑' i : ℕ, if i + 1 ∈ I then 1 / (p : ℂ) ^ (i + 1) else 0) +
          (∑' i : ℕ, if i + 1 ∉ I then z / (p : ℂ) ^ (i + 1) else 0)))
    HasSum (fun k : ℕ ↦ (exponentSetLevelDensity I k : ℂ) * z ^ k) M ∧
    Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ Finset.Icc 1 m, z ^ exponentSum (exponentIndicator I) k) / (m : ℂ))
      atTop (𝓝 M) := by
  intro I M
  by_cases h1 : 1 ∈ I
  · obtain ⟨_, hsum, hlim⟩ := eq7_triple_identity_of_one_mem h1 hz.le
    exact ⟨hsum, hlim⟩
  · have hprod_real := hasProd_realExpEulerFactor_zero h1 (norm_nonneg z) hz
    have hprod_c : HasProd
        (fun p : Nat.Primes ↦
          (1 - 1 / (p : ℂ)) *
            (1 +
              (∑' i : ℕ, if i + 1 ∈ I then 1 / (p : ℂ) ^ (i + 1) else 0) +
              (∑' i : ℕ, if i + 1 ∉ I then z / (p : ℂ) ^ (i + 1) else 0))) 0 := by
      rw [HasProd, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hprod_real
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ ?_
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
      have hdom := summable_one_div_prime_pow_succ p.prop
      have hsum1 : Summable fun i : ℕ ↦ if i + 1 ∈ I then 1 / (p : ℂ) ^ (i + 1) else 0 := by
        refine Summable.of_norm_bounded hdom fun i ↦ ?_
        by_cases hi : i + 1 ∈ I
        · simp [hi]
        · simp [hi]
      have hsum2 : Summable fun i : ℕ ↦ if i + 1 ∉ I then z / (p : ℂ) ^ (i + 1) else 0 := by
        refine Summable.of_norm_bounded (hdom.mul_left ‖z‖) fun i ↦ ?_
        by_cases hi : i + 1 ∈ I
        · simp only [hi, not_true_eq_false, ↓reduceIte, norm_zero]
          positivity
        · simp [hi, div_eq_mul_inv]
      have hcomb : (1 : ℂ) +
            (∑' i : ℕ, if i + 1 ∈ I then 1 / (p : ℂ) ^ (i + 1) else 0) +
            (∑' i : ℕ, if i + 1 ∉ I then z / (p : ℂ) ^ (i + 1) else 0) =
          1 + ∑' i : ℕ, z ^ exponentIndicator I (i + 1) / (p : ℂ) ^ (i + 1) := by
        rw [add_assoc, ← hsum1.tsum_add hsum2]
        congr 1
        refine tsum_congr fun i ↦ ?_
        by_cases hi : i + 1 ∈ I
        · simp [hi]
        · simp [hi]
      rw [hcomb, norm_mul, realExpEulerFactor]
      have hnorm_fac : ‖(1 : ℂ) - 1 / (p : ℂ)‖ = 1 - 1 / (p : ℝ) := by
        have hcast : (1 : ℂ) - 1 / (p : ℂ) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by
          push_cast
          rfl
        have hnn : 0 ≤ 1 - 1 / (p : ℝ) := by
          rw [sub_nonneg, div_le_iff₀ (by positivity)]
          linarith
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [hnorm_fac]
      refine mul_le_mul_of_nonneg_left ?_ (by
        rw [sub_nonneg, div_le_iff₀ (by positivity)]
        linarith)
      have hsr := summable_rpow_exponentIndicator_div (I := I) (norm_nonneg z) hz.le p.prop
      have hsc_norm : Summable fun i : ℕ ↦
          ‖z ^ exponentIndicator I (i + 1) / (p : ℂ) ^ (i + 1)‖ := by
        refine hsr.congr fun i ↦ ?_
        rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
      calc ‖(1 : ℂ) + ∑' i : ℕ, z ^ exponentIndicator I (i + 1) / (p : ℂ) ^ (i + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖∑' i : ℕ, z ^ exponentIndicator I (i + 1) / (p : ℂ) ^ (i + 1)‖ :=
            norm_add_le _ _
        _ ≤ 1 + ∑' i : ℕ, ‖z ^ exponentIndicator I (i + 1) / (p : ℂ) ^ (i + 1)‖ := by
            rw [norm_one]
            linarith [norm_tsum_le_tsum_norm hsc_norm]
        _ = 1 + ∑' i : ℕ, ‖z‖ ^ exponentIndicator I (i + 1) / (p : ℝ) ^ (i + 1) := by
            congr 1
            refine tsum_congr fun i ↦ ?_
            rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    have hM0 : M = 0 := hprod_c.tprod_eq
    rw [hM0]
    refine ⟨?_, ?_⟩
    · have hzero_term : (fun k : ℕ ↦ (exponentSetLevelDensity I k : ℂ) * z ^ k) = fun _ ↦ 0 := by
        ext k
        simp [exponentSetLevelDensity_of_one_notMem h1]
      rw [hzero_term]
      exact hasSum_zero
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal0 := tendsto_sum_rpow_exponentSum_div_zero_of_one_notMem h1 (norm_nonneg z) hz
      have hnat0 : Tendsto
          (fun m : ℕ ↦
            (∑ k ∈ Finset.Icc 1 m, ‖z‖ ^ exponentSum (exponentIndicator I) k) / (m : ℝ))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.floor_natCast] using
          hreal0.comp tendsto_natCast_atTop_atTop
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hnat0
      rw [norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_pow]

end Papers.arxiv_2011_13617
