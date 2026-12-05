module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Elboim, Ofir Gorodetsky, "Uniform
   estimates for almost primes over finite fields", arXiv:2008.05778,
   https://arxiv.org/abs/2008.05778, DOI: https://doi.org/10.1090/proc/15870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2008_05778.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Combinatorial, Moment, and Poisson Estimates

This module establishes the combinatorial and probabilistic prerequisites from Sections 2.1, 2.3,
and 5 of Elboim and Gorodetsky (`arXiv:2008.05778`):

* Section 2.1: the Prime Polynomial Theorem (`eq:ppt`) and exact point-mass formulas for
  $\Omega(f_n)$ at $k = 0, 1, n$.
* Stirling numbers of the first kind, the cycle-count distribution $\mathbb{P}(K(\pi_n) = k)$,
  and its generating polynomial $\binom{n + z - 1}{n}$.
* Moments, variance-based Chebyshev tail bounds (including Turán's method for $\Omega(f_n)$), and
  exponential tail bounds for $K(\pi_n)$ used in Section 5.
* Section 2.3: Lemma 2.5 (Chernoff tail bound for the Poisson distribution), first absolute
  central moment bound, and a Stirling lower bound near the mean $\log n$.
-/

public section

namespace Papers.arxiv_2008_05778

open scoped BigOperators Polynomial
open MeasureTheory Polynomial ProbabilityTheory

/-! ### Section 2.1: Prime polynomials (`eq:ppt`) and exact values of $\Omega(f_n)$ -/

/-- Upper bound $n \pi_q(n) \le q^n$ for monic irreducibles of degree $n \ge 1$ over
$\mathbb{F}_q$. -/
theorem nat_mul_monicIrreducibleCount_le (Fq : Type*) [Field Fq] [Fintype Fq]
    {n : ℕ} (hn : 1 ≤ n) :
    n * monicIrreducibleCount Fq n ≤ (Fintype.card Fq) ^ n :=
  mul_monicIrreducibleCount_le_card_pow Fq hn

private lemma sum_range_pow_le_two_mul_pow {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ d ∈ Finset.range (m + 1), q ^ d ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have := Nat.mul_le_mul_right (q ^ k) hq
    omega

/-- The Prime Polynomial Theorem (`eq:ppt`):
$|n \pi_q(n) - q^n| \le 2 q^{\lfloor n / 2 \rfloor}$ for all $n \ge 1$. -/
theorem nat_mul_monicIrreducibleCount_sub_pow_bound (Fq : Type*) [Field Fq] [Fintype Fq]
    {n : ℕ} (hn : 1 ≤ n) :
    |((n : ℝ) * (monicIrreducibleCount Fq n : ℝ)) - (Fintype.card Fq : ℝ) ^ n| ≤
      2 * (Fintype.card Fq : ℝ) ^ (n / 2) := by
  have hle_nat := nat_mul_monicIrreducibleCount_le Fq hn
  have hle : ((n : ℝ) * (monicIrreducibleCount Fq n : ℝ)) ≤
      (Fintype.card Fq : ℝ) ^ n := by exact_mod_cast hle_nat
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hsum : ∑ d ∈ n.divisors, d * monicIrreducibleCount Fq d =
      (Fintype.card Fq) ^ n :=
    sum_divisors_mul_monicIrreducibleCount Fq hn
  have hsplit : (Fintype.card Fq) ^ n = n * monicIrreducibleCount Fq n +
      ∑ d ∈ n.properDivisors, d * monicIrreducibleCount Fq d := by
    rw [← hsum, ← Nat.insert_self_properDivisors (Nat.pos_iff_ne_zero.mp hn),
      Finset.sum_insert Nat.self_notMem_properDivisors]
  have hsub : n.properDivisors ⊆ Finset.range (n / 2 + 1) := by
    intro d hd
    rcases (Nat.mem_properDivisors.mp hd).1 with ⟨k, hk⟩
    have hlt := (Nat.mem_properDivisors.mp hd).2
    have hk2 : 2 ≤ k := by by_contra h; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
    have h2d : 2 * d ≤ n := by rw [hk, mul_comm d k]; exact Nat.mul_le_mul_right d hk2
    rw [Finset.mem_range]; omega
  have hprop_le : ∑ d ∈ n.properDivisors, d * monicIrreducibleCount Fq d ≤
      2 * (Fintype.card Fq) ^ (n / 2) :=
    calc ∑ d ∈ n.properDivisors, d * monicIrreducibleCount Fq d
        ≤ ∑ d ∈ n.properDivisors, (Fintype.card Fq) ^ d :=
          Finset.sum_le_sum fun d hd ↦
            nat_mul_monicIrreducibleCount_le Fq
              (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 hn)
      _ ≤ ∑ d ∈ Finset.range (n / 2 + 1), (Fintype.card Fq) ^ d := Finset.sum_le_sum_of_subset hsub
      _ ≤ 2 * (Fintype.card Fq) ^ (n / 2) :=
          sum_range_pow_le_two_mul_pow Fintype.one_lt_card (n / 2)
  have hsub_nat : (Fintype.card Fq) ^ n - n * monicIrreducibleCount Fq n ≤
      2 * (Fintype.card Fq) ^ (n / 2) := by omega
  have hsub_real : ((Fintype.card Fq : ℝ) ^ n) -
      (n : ℝ) * (monicIrreducibleCount Fq n : ℝ) =
      (((Fintype.card Fq) ^ n - n * monicIrreducibleCount Fq n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle_nat, Nat.cast_pow, Nat.cast_mul]
  rw [hsub_real]; exact_mod_cast hsub_nat

/-- For $n \ge 1$, $\mathbb{P}(\Omega(f_n) = 1) = \pi_q(n) / q^n$. -/
theorem probPolyPrimeFactors_one (Fq : Type*) [Field Fq] [Fintype Fq]
    {n : ℕ} (hn : 1 ≤ n) :
    probPolyPrimeFactors Fq n 1 =
      (monicIrreducibleCount Fq n : ℝ) / ((Fintype.card Fq : ℝ) ^ n) := by
  classical
  rw [probPolyPrimeFactors_eq_card_div_pow]
  congr 1
  suffices h : ((monicOfDegree Fq n).filter fun f ↦ omegaPoly f = 1) =
      monicIrreduciblesFinset Fq n by
    rw [h, card_monicIrreduciblesFinset]
  ext f
  simp only [Finset.mem_filter, mem_monicOfDegree_iff, mem_monicIrreduciblesFinset]
  constructor
  · rintro ⟨⟨hmon, hdeg⟩, hom⟩
    have hf0 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
    rcases Multiset.card_eq_one.mp (by simpa [omegaPoly_def] using hom) with ⟨p, hp⟩
    have hpirr : Irreducible p :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor p
        (hp ▸ Multiset.mem_singleton_self p)
    have hassoc : Associated p f := by
      simpa [hp] using UniqueFactorizationMonoid.prod_normalizedFactors hf0
    exact ⟨hmon, hassoc.irreducible hpirr, hdeg⟩
  · rintro ⟨hmon, hirr, hdeg⟩
    exact ⟨⟨hmon, hdeg⟩, omegaPoly_irreducible hirr⟩

/-- $\mathbb{P}(\Omega(f_0) = 0) = 1$. -/
theorem probPolyPrimeFactors_zero (Fq : Type*) [Field Fq] [Fintype Fq] :
    probPolyPrimeFactors Fq 0 0 = 1 := by
  classical
  rw [probPolyPrimeFactors_eq_card_div_pow, monicOfDegree_zero]
  simp [Finset.filter_singleton]

/-- $\mathbb{P}(\Omega(f_0) = k) = 0$ for $k \neq 0$. -/
theorem probPolyPrimeFactors_zero_of_ne (Fq : Type*) [Field Fq] [Fintype Fq]
    {k : ℕ} (hk : k ≠ 0) :
    probPolyPrimeFactors Fq 0 k = 0 := by
  classical
  rw [probPolyPrimeFactors_eq_card_div_pow, monicOfDegree_zero]
  simp [Finset.filter_singleton, Ne.symm hk]

private lemma eq_X_sub_C_of_monic_natDegree_one {Fq : Type*} [Field Fq] {p : Fq[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = 1) : p = X - C (-p.coeff 0) := by
  ext m
  rcases m with _ | _ | m
  · simp
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]
    change p.coeff 1 = (X : Fq[X]).coeff 1
    rw [Polynomial.coeff_X_one, ← hdeg]
    exact hmon.leadingCoeff
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 2),
      Polynomial.coeff_X]

private lemma normalizedFactors_multiset_prod_linear {Fq : Type*} [Field Fq]
    [DecidableEq Fq] (s : Multiset Fq) :
    UniqueFactorizationMonoid.normalizedFactors (s.map fun a ↦ X - C a).prod =
      s.map (fun a ↦ X - C a) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha_mon : (X - C a : Fq[X]).Monic := Polynomial.monic_X_sub_C a
    have hs_mon : (s.map fun b : Fq ↦ X - C b).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic s (fun b ↦ X - C b) fun b _ ↦
        Polynomial.monic_X_sub_C b
    rw [Multiset.map_cons, Multiset.prod_cons,
      UniqueFactorizationMonoid.normalizedFactors_mul ha_mon.ne_zero hs_mon.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_irreducible (Polynomial.irreducible_X_sub_C a),
      ha_mon.normalize_eq_self, ih]
    rfl

/-- Exact point mass at $k = n$ (first unnumbered display in Section 5):
$\mathbb{P}(\Omega(f_n) = n) = \binom{q + n - 1}{n} / q^n$. -/
theorem probPolyPrimeFactors_self (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    probPolyPrimeFactors Fq n n =
      ((Fintype.card Fq + n - 1).choose n : ℝ) / ((Fintype.card Fq : ℝ) ^ n) := by
  classical
  rw [probPolyPrimeFactors_eq_card_div_pow]
  congr 1
  rw [← Sym.card_sym_eq_choose (α := Fq) n, ← Finset.card_univ]
  congr 1
  symm
  refine Finset.card_bij (fun (s : Sym Fq n) _ ↦ (s.1.map fun a ↦ X - C a).prod) ?_ ?_ ?_
  · intro s _
    rw [Finset.mem_filter, mem_monicOfDegree_iff]
    have hmon : (s.1.map fun a ↦ X - C a).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic s.1 (fun b ↦ X - C b) fun b _ ↦
        Polynomial.monic_X_sub_C b
    have hdeg : (s.1.map fun a ↦ X - C a).prod.natDegree = n := by
      rw [Polynomial.natDegree_multiset_prod _ (fun h0 ↦ by
        rcases Multiset.mem_map.mp h0 with ⟨b, -, hb⟩
        exact (Polynomial.monic_X_sub_C b).ne_zero hb)]
      simp
    refine ⟨⟨hmon, hdeg⟩, ?_⟩
    rw [omegaPoly_def]
    convert (by simp [normalizedFactors_multiset_prod_linear] :
      (UniqueFactorizationMonoid.normalizedFactors (s.1.map fun a ↦ X - C a).prod).card = n)
  · intro s₁ _ s₂ _ h
    have hnf := congrArg (fun p : Fq[X] ↦ UniqueFactorizationMonoid.normalizedFactors p) h
    rw [normalizedFactors_multiset_prod_linear, normalizedFactors_multiset_prod_linear] at hnf
    have hinj : Function.Injective (fun a : Fq ↦ (X - C a : Fq[X])) := fun a b hab ↦ by
      simpa using congrArg (fun p : Fq[X] ↦ p.coeff 0) hab
    exact Subtype.ext (Multiset.map_injective hinj hnf)
  · intro f hf
    rw [Finset.mem_filter, mem_monicOfDegree_iff] at hf
    rcases hf with ⟨⟨hmon, hdeg⟩, hom⟩
    set m := UniqueFactorizationMonoid.normalizedFactors f
    have hm_card : m.card = n := by simpa [omegaPoly_def] using hom
    have hm_mon : ∀ p ∈ m, p.Monic := fun p hp ↦
      ((Polynomial.mem_normalizedFactors_iff hmon.ne_zero).mp hp).2.1
    have hm_prod_mon : m.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic m id hm_mon
    have hm_prod_eq : m.prod = f :=
      Polynomial.eq_of_monic_of_associated hm_prod_mon
        hmon (UniqueFactorizationMonoid.prod_normalizedFactors hmon.ne_zero)
    have hdeg_sum : (m.map Polynomial.natDegree).sum = n := by
      rw [← Polynomial.natDegree_multiset_prod m (fun h0 ↦
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0 h0).ne_zero rfl),
        hm_prod_eq, hdeg]
    have hall_one : ∀ p ∈ m, p.natDegree = 1 := by
      have hge : ∀ p ∈ m, 1 ≤ p.natDegree := fun p hp ↦
        Nat.succ_le_of_lt
          (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp).natDegree_pos
      have hle_sum : ∀ t : Multiset Fq[X], (∀ q ∈ t, 1 ≤ q.natDegree) →
          t.card ≤ (t.map Polynomial.natDegree).sum := fun t ht ↦ by
        induction t using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
          have := ht a (Multiset.mem_cons_self a s)
          have := ih fun q hq ↦ ht q (Multiset.mem_cons_of_mem hq)
          omega
      intro p hp; by_contra hne
      rcases Multiset.exists_cons_of_mem hp with ⟨t, hmt⟩
      have hp2 : 2 ≤ p.natDegree := by have := hge p hp; omega
      have ht := hle_sum t fun q hq ↦ hge q (hmt ▸ Multiset.mem_cons_of_mem hq)
      rw [hmt, Multiset.card_cons] at hm_card
      rw [hmt, Multiset.map_cons, Multiset.sum_cons] at hdeg_sum
      omega
    refine ⟨⟨m.map fun p ↦ -p.coeff 0, by simp [hm_card]⟩, Finset.mem_univ _, ?_⟩
    have hmap : (m.map fun p ↦ -p.coeff 0).map (fun a ↦ X - C a) = m := by
      rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id m]
      exact Multiset.map_congr rfl fun p hp ↦
        (eq_X_sub_C_of_monic_natDegree_one (hm_mon p hp) (hall_one p hp)).symm
    rw [hmap, hm_prod_eq]

/-! ### Permutations, Stirling numbers of the first kind, and generating polynomial -/

private lemma orbitCount_decomposeFin_symm_zero {n : ℕ} (e : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (0, e)) = TauCeti.orbitCount e + 1 := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, e)
  have hσs : ∀ a : Fin n, σ a.succ = (e a).succ := fun a ↦ by
    simp [σ, Equiv.Perm.decomposeFin_symm_apply_succ]
  exact (TauCeti.orbitCount_add_one_eq_of_semiconj (f := Fin.succ) (p := (0 : Fin (n + 1)))
    (Fin.succ_injective n) (fun x ↦ Fin.succ_ne_zero x)
    (fun y hy ↦ ⟨y.pred hy, Fin.succ_pred y hy⟩) (fun x ↦ (hσs x).symm)).symm

private lemma orbitCount_decomposeFin_symm_succ {n : ℕ} (y : Fin n) (e : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (y.succ, e)) = TauCeti.orbitCount e := by
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, e)
  have hτ0 : τ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 e
  have hτs : ∀ x : Fin n, τ x.succ = (e x).succ := fun x ↦ by
    simp [τ, Equiv.Perm.decomposeFin_symm_apply_succ]
  have hdecomp : Equiv.Perm.decomposeFin.symm (y.succ, e) = Equiv.swap 0 y.succ * τ := by
    ext x
    exact Fin.cases (by simp [hτ0]) (fun _ ↦ by
      simp [Equiv.Perm.decomposeFin_symm_apply_succ, hτs]) x
  have hτ_cnt : TauCeti.orbitCount τ = TauCeti.orbitCount e + 1 :=
    orbitCount_decomposeFin_symm_zero e
  have horb := TauCeti.orbitCount_mul_swap_add_one hτ0 (Fin.succ_ne_zero y)
  rw [TauCeti.orbitCount_mul_comm, hτ_cnt, Equiv.swap_comm, ← hdecomp] at horb
  omega

/-- The number of permutations in $S_n$ with $k$ cycles is the unsigned Stirling number of the
first kind $c(n, k) = \mathrm{stirlingFirst}\, n\, k$. -/
theorem card_filter_totalCycleCount_eq_stirlingFirst (n k : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ TauCeti.orbitCount σ = k).card =
      Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [huniv]
    cases k <;> simp [Finset.filter_singleton, TauCeti.orbitCount_one]
  | succ n ih =>
    have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦
        TauCeti.orbitCount σ = k).card =
        (Finset.univ.filter fun p : Fin (n + 1) × Equiv.Perm (Fin n) ↦
          TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm p) = k).card :=
      Finset.card_bij (fun σ _ ↦ Equiv.Perm.decomposeFin σ)
        (fun σ hσ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hσ).2⟩)
        (fun _ _ _ _ h ↦ Equiv.Perm.decomposeFin.injective h)
        (fun p hp ↦ ⟨Equiv.Perm.decomposeFin.symm p,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          Equiv.Perm.decomposeFin.apply_symm_apply p⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have hsum_eq : ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n),
        (if TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (p, e)) = k then 1 else 0) =
        ∑ p : Fin (n + 1), (Finset.univ.filter fun e : Equiv.Perm (Fin n) ↦
          TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (p, e)) = k).card :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    rw [hsum_eq, Fin.sum_univ_succ]
    simp_rw [orbitCount_decomposeFin_symm_zero, orbitCount_decomposeFin_symm_succ, ih,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    cases k with
    | zero =>
      have h0 :
          (Finset.univ.filter fun e : Equiv.Perm (Fin n) ↦ TauCeti.orbitCount e + 1 = 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ ↦ Nat.succ_ne_zero _
      rw [h0, Finset.card_empty, zero_add, Nat.stirlingFirst_succ_zero]
      cases n <;> simp
    | succ k =>
      have hpred : (Finset.univ.filter fun e : Equiv.Perm (Fin n) ↦
          TauCeti.orbitCount e + 1 = k + 1).card = Nat.stirlingFirst n k := by
        simpa [Nat.succ_inj] using ih k
      rw [hpred, Nat.stirlingFirst_succ_succ, add_comm]

/-- $\mathbb{P}(K(\pi_n) = k) = c(n, k) / n!$. -/
theorem probPermCycleCount_eq_stirlingFirst_div_factorial (n k : ℕ) :
    probPermCycleCount n k = (Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ) := by
  rw [probPermCycleCount_eq_card_div_factorial, card_filter_totalCycleCount_eq_stirlingFirst]

/-- $\mathbb{P}(K(\pi_0) = 0) = 1$. -/
theorem probPermCycleCount_zero : probPermCycleCount 0 0 = 1 := by
  simp [probPermCycleCount_eq_stirlingFirst_div_factorial]

/-- $\mathbb{P}(K(\pi_0) = k) = 0$ for $k \neq 0$. -/
theorem probPermCycleCount_zero_of_ne {k : ℕ} (hk : k ≠ 0) : probPermCycleCount 0 k = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
  simp [probPermCycleCount_eq_stirlingFirst_div_factorial]

/-- For $n \ge 1$, $\mathbb{P}(K(\pi_n) = 1) = 1 / n$. -/
theorem probPermCycleCount_one {n : ℕ} (hn : 1 ≤ n) :
    probPermCycleCount n 1 = 1 / (n : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨m, rfl⟩
  rw [probPermCycleCount_eq_stirlingFirst_div_factorial, Nat.stirlingFirst_one_right,
    Nat.factorial_succ, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

/-- $\mathbb{P}(K(\pi_n) = n) = 1 / n!$. -/
theorem probPermCycleCount_self (n : ℕ) :
    probPermCycleCount n n = 1 / (n.factorial : ℝ) := by
  rw [probPermCycleCount_eq_stirlingFirst_div_factorial, Nat.stirlingFirst_self, Nat.cast_one]

/-- For $1 \le k \le n$, $\mathbb{P}(K(\pi_n) = k) > 0$. -/
theorem probPermCycleCount_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < probPermCycleCount n k := by
  rw [probPermCycleCount_eq_stirlingFirst_div_factorial]
  have hpos : 0 < Nat.stirlingFirst n k := by
    induction n generalizing k with
    | zero => omega
    | succ n ih =>
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk1) with ⟨m, rfl⟩
      cases m with
      | zero => rw [Nat.stirlingFirst_one_right]; exact Nat.factorial_pos n
      | succ m =>
        rw [Nat.stirlingFirst_succ_succ]
        have h1 : 0 < Nat.stirlingFirst n (m + 1) := ih (Nat.succ_pos m) (by omega)
        omega
  exact div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr (Nat.factorial_pos n))

private lemma one_add_sum_le_prod_one_add {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 + a i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, a i := Finset.sum_nonneg fun i _ ↦ ha i
    calc 1 + (∑ i ∈ Finset.range m, a i + a m)
        ≤ (1 + ∑ i ∈ Finset.range m, a i) * (1 + a m) := by nlinarith [ha m]
      _ ≤ (∏ i ∈ Finset.range m, (1 + a i)) * (1 + a m) :=
          mul_le_mul_of_nonneg_right ih (by linarith [ha m])

/-- Lower bound from the first unnumbered display in Section 5:
$\binom{n}{2} / (q \cdot n!) \le \mathbb{P}(\Omega(f_n) = n) - \mathbb{P}(K(\pi_n) = n)$ for
$n \ge 2$. -/
theorem probPolyPrimeFactors_self_sub_probPermCycleCount_self_ge
    (Fq : Type*) [Field Fq] [Fintype Fq] {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 2 : ℝ) / ((Fintype.card Fq : ℝ) * (n.factorial : ℝ)) ≤
      probPolyPrimeFactors Fq n n - probPermCycleCount n n := by
  rw [probPolyPrimeFactors_self, probPermCycleCount_self]
  have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hchoose_prod : ((Fintype.card Fq + n - 1).choose n : ℝ) * (n.factorial : ℝ) =
      ∏ i ∈ Finset.range n, ((Fintype.card Fq : ℝ) + (i : ℝ)) := by
    have hdesc : ∀ m : ℕ, 1 ≤ m → (Fintype.card Fq + m - 1).descFactorial m =
        ∏ i ∈ Finset.range m, (Fintype.card Fq + i) := fun m ↦ by
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro _
        cases m with
        | zero => simp
        | succ r =>
          rw [Finset.prod_range_succ, ← ih (Nat.succ_pos r)]
          have h1 : Fintype.card Fq + (r + 2) - 1 = (Fintype.card Fq + (r + 1) - 1) + 1 := by omega
          rw [h1, Nat.succ_descFactorial_succ, mul_comm]
          have h2 : Fintype.card Fq + (r + 1) - 1 + 1 = Fintype.card Fq + (r + 1) := by
            have := Fintype.card_pos (α := Fq); omega
          rw [h2]
    have hnat : (Fintype.card Fq + n - 1).choose n * n.factorial =
        ∏ i ∈ Finset.range n, (Fintype.card Fq + i) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, hdesc n (by omega)]
    exact_mod_cast hnat
  have hprod_div : ((Fintype.card Fq + n - 1).choose n : ℝ) / (Fintype.card Fq : ℝ) ^ n =
      (1 / (n.factorial : ℝ)) *
        ∏ i ∈ Finset.range n, (1 + (i : ℝ) / (Fintype.card Fq : ℝ)) := by
    have h1 : ∏ i ∈ Finset.range n, (1 + (i : ℝ) / (Fintype.card Fq : ℝ)) =
        (∏ i ∈ Finset.range n, ((Fintype.card Fq : ℝ) + (i : ℝ))) / (Fintype.card Fq : ℝ) ^ n := by
      calc ∏ i ∈ Finset.range n, (1 + (i : ℝ) / (Fintype.card Fq : ℝ))
          = ∏ i ∈ Finset.range n, (((Fintype.card Fq : ℝ) + (i : ℝ)) / (Fintype.card Fq : ℝ)) :=
            Finset.prod_congr rfl fun i _ ↦ by field_simp [hq.ne']
        _ = (∏ i ∈ Finset.range n, ((Fintype.card Fq : ℝ) + (i : ℝ))) /
              (∏ _ ∈ Finset.range n, (Fintype.card Fq : ℝ)) := Finset.prod_div_distrib _ _
        _ = (∏ i ∈ Finset.range n, ((Fintype.card Fq : ℝ) + (i : ℝ))) /
              (Fintype.card Fq : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_range]
    rw [h1, ← hchoose_prod]; field_simp [hq.ne', hfac.ne']
  rw [hprod_div]
  have hsum_i : ∑ i ∈ Finset.range n, (i : ℝ) / (Fintype.card Fq : ℝ) =
      (n.choose 2 : ℝ) / (Fintype.card Fq : ℝ) := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 1
    exact_mod_cast (show ∑ i ∈ Finset.range n, i = n.choose 2 by
      rw [Finset.sum_range_id, Nat.choose_two_right])
  have hbern := one_add_sum_le_prod_one_add (n := n) (a := fun i ↦ (i : ℝ) / (Fintype.card Fq : ℝ))
    (fun i ↦ div_nonneg (Nat.cast_nonneg i) hq.le)
  rw [hsum_i] at hbern
  have hmul := mul_le_mul_of_nonneg_left hbern (one_div_nonneg.mpr hfac.le)
  have hrw : (n.choose 2 : ℝ) / ((Fintype.card Fq : ℝ) * (n.factorial : ℝ)) =
      1 / (n.factorial : ℝ) * (1 + (n.choose 2 : ℝ) / (Fintype.card Fq : ℝ)) -
      1 / (n.factorial : ℝ) := by field_simp [hq.ne', hfac.ne']; ring
  linarith

private lemma sum_stirlingFirst_mul_pow {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : R) * x ^ k =
      ∏ j ∈ Finset.range n, (x + (j : R)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, Finset.sum_range_succ', Nat.stirlingFirst_succ_zero,
      Nat.cast_zero, zero_mul, add_zero]
    simp_rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul,
      Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range (m + 1),
        (m : R) * (Nat.stirlingFirst m (k + 1) : R) * x ^ (k + 1) =
        (m : R) * ∑ k ∈ Finset.range (m + 1), (Nat.stirlingFirst m k : R) * x ^ k := by
      rw [Finset.mul_sum, Finset.sum_range_succ,
        Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, mul_zero,
        zero_mul, add_zero, Finset.sum_range_succ']
      cases m with
      | zero => simp
      | succ r =>
        rw [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k ∈ Finset.range (m + 1), (Nat.stirlingFirst m k : R) * x ^ (k + 1) =
        x * ∑ k ∈ Finset.range (m + 1), (Nat.stirlingFirst m k : R) * x ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]; ring

/-- The cycle-count generating polynomial equals the generalized binomial coefficient:
$\sum_{k=0}^n \mathbb{P}(K(\pi_n) = k) z^k = \binom{n + z - 1}{n}$. -/
theorem sum_probPermCycleCount_mul_pow_eq_genBinom (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (probPermCycleCount n k : ℂ) * z ^ k = genBinom n z := by
  rw [genBinom_eq_prod, ← sum_stirlingFirst_mul_pow n z, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probPermCycleCount_eq_stirlingFirst_div_factorial]; push_cast; ring

/-- Real generating polynomial for $K(\pi_n)$:
$\sum_{k=0}^n \mathbb{P}(K(\pi_n) = k) x^k = \frac{1}{n!} \prod_{j=0}^{n-1} (x + j)$. -/
theorem sum_probPermCycleCount_mul_pow_real (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), probPermCycleCount n k * x ^ k =
      (∏ j ∈ Finset.range n, (x + (j : ℝ))) / (n.factorial : ℝ) := by
  rw [← sum_stirlingFirst_mul_pow n x, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probPermCycleCount_eq_stirlingFirst_div_factorial]; ring

/-- $\sum_{k=0}^n \mathbb{P}(K(\pi_n) = k) = 1$. -/
theorem sum_probPermCycleCount_eq_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), probPermCycleCount n k = 1 := by
  have h := sum_probPermCycleCount_mul_pow_real n 1
  simp only [one_pow, mul_one] at h
  rw [h]; clear h
  have hprod : ∏ j ∈ Finset.range n, ((1 : ℝ) + (j : ℝ)) = (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [hprod, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- $\sum_{k=0}^n \mathbb{P}(\Omega(f_n) = k) = 1$. -/
theorem sum_probPolyPrimeFactors_eq_one (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), probPolyPrimeFactors Fq n k = 1 := by
  classical
  simp_rw [probPolyPrimeFactors_eq_card_div_pow, ← Finset.sum_div, ← Nat.cast_sum]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      ((monicOfDegree Fq n).filter fun f ↦ omegaPoly f = k).card =
      (monicOfDegree Fq n).card :=
    (Finset.card_eq_sum_card_fiberwise fun f hf ↦ by
      rw [Finset.mem_coe, mem_monicOfDegree_iff] at hf
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, ← hf.2]
      exact omegaPoly_le_natDegree hf.1).symm
  rw [hsum, card_monicOfDegree, Nat.cast_pow,
    div_self (pow_ne_zero n (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]

/-! ### Section 5: Moments, variances, and tail bounds -/

/-- $\mathbb{E}[2^{K(\pi_n)}] = n + 1$. -/
theorem sum_probPermCycleCount_mul_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), probPermCycleCount n k * (2 : ℝ) ^ k = (n : ℝ) + 1 := by
  rw [sum_probPermCycleCount_mul_pow_real]
  have hprod : ∏ j ∈ Finset.range n, ((2 : ℝ) + (j : ℝ)) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [hprod, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- $\mathbb{E}[3^{K(\pi_n)}] = (n + 1)(n + 2) / 2$. -/
theorem sum_probPermCycleCount_mul_three_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), probPermCycleCount n k * (3 : ℝ) ^ k =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  rw [sum_probPermCycleCount_mul_pow_real]
  have hprod : ∏ j ∈ Finset.range n, ((3 : ℝ) + (j : ℝ)) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 * (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [hprod, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma filter_Icc_subset_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.Icc 1 n).filter p ⊆ Finset.range (n + 1) := fun _ hk ↦
  Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega)

/-- Exponential tail bound for $K(\pi_n)$ beyond $\frac{3}{2} \log n$. -/
theorem permCycleCount_tail_three_halves_log :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (3 / 2 : ℝ) * Real.log n < (k : ℝ)),
        probPermCycleCount n k ≤ C * (n : ℝ) ^ (-c) := by
  refine ⟨(3 / 2 : ℝ) * Real.log 2 - 1, by linarith [Real.log_two_gt_d9],
    2, by norm_num, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set s := (Finset.Icc 1 n).filter (fun k : ℕ ↦ (3 / 2 : ℝ) * Real.log n < (k : ℝ))
  have hmarkov : (n : ℝ) ^ ((3 / 2 : ℝ) * Real.log 2) * ∑ k ∈ s, probPermCycleCount n k ≤
      (n : ℝ) + 1 := by
    have hrpow : (n : ℝ) ^ ((3 / 2 : ℝ) * Real.log 2) = (2 : ℝ) ^ ((3 / 2 : ℝ) * Real.log n) := by
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hrpow, Finset.mul_sum, ← sum_probPermCycleCount_mul_two_pow n]
    calc ∑ k ∈ s, (2 : ℝ) ^ ((3 / 2 : ℝ) * Real.log n) * probPermCycleCount n k
        ≤ ∑ k ∈ s, probPermCycleCount n k * (2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [mul_comm (probPermCycleCount n k)]
            refine mul_le_mul_of_nonneg_right ?_ (probPermCycleCount_nonneg n k)
            rw [← Real.rpow_natCast (2 : ℝ) k]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (le_of_lt (Finset.mem_filter.mp hk).2)
      _ ≤ ∑ k ∈ Finset.range (n + 1), probPermCycleCount n k * (2 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_Icc_subset_range n _)
            (fun k _ _ ↦ mul_nonneg (probPermCycleCount_nonneg n k) (by positivity))
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((3 / 2 : ℝ) * Real.log 2) :=
    Real.rpow_pos_of_pos hn_pos _
  have hn2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc ∑ k ∈ s, probPermCycleCount n k
      ≤ ((n : ℝ) + 1) / (n : ℝ) ^ ((3 / 2 : ℝ) * Real.log 2) :=
        (le_div_iff₀' hpow_pos).mpr hmarkov
    _ ≤ (2 * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ) * Real.log 2) :=
        div_le_div_of_nonneg_right hn2 hpow_pos.le
    _ = 2 * (n : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2 - 1)) := by
        rw [mul_div_assoc]; congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]; congr 1; ring

/-- Sixth-moment bound $\mathbb{E}[K(\pi_n)^6] \le C (\log n)^6$ for $n \ge 2$. -/
theorem permCycleCount_sixth_moment_le :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, probPermCycleCount n k * (k : ℝ) ^ 6 ≤
        C * (Real.log n) ^ 6 := by
  refine ⟨10 ^ 6 + 192, by norm_num, fun n hn ↦ ?_⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log n := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn_real]
  set A := (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℝ) ≤ 10 * Real.log n)
  set B := (Finset.Icc 1 n).filter (fun k : ℕ ↦ ¬((k : ℝ) ≤ 10 * Real.log n))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n)
    (fun k : ℕ ↦ (k : ℝ) ≤ 10 * Real.log n)]
  have hA : ∑ k ∈ A, probPermCycleCount n k * (k : ℝ) ^ 6 ≤ 10 ^ 6 * (Real.log n) ^ 6 :=
    calc ∑ k ∈ A, probPermCycleCount n k * (k : ℝ) ^ 6
        ≤ (∑ k ∈ A, probPermCycleCount n k) * (10 * Real.log n) ^ 6 := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg k) (Finset.mem_filter.mp hk).2 6)
            (probPermCycleCount_nonneg n k)
      _ ≤ 1 * (10 * Real.log n) ^ 6 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← sum_probPermCycleCount_eq_one n]
          exact Finset.sum_le_sum_of_subset_of_nonneg (filter_Icc_subset_range n _)
            (fun k _ _ ↦ probPermCycleCount_nonneg n k)
      _ = 10 ^ 6 * (Real.log n) ^ 6 := by ring
  have hB_tail : ∑ k ∈ B, probPermCycleCount n k ≤
      ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 / (n : ℝ) ^ 10 := by
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      simpa [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)
    have hpow_ge : (n : ℝ) ^ 10 ≤ (3 : ℝ) ^ (10 * Real.log n) := by
      rw [← Real.rpow_natCast (n : ℝ) 10,
        show (3 : ℝ) ^ (10 * Real.log n) = (n : ℝ) ^ (10 * Real.log 3) by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_def_of_pos hn_pos]
          congr 1; ring]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have hmarkov : (n : ℝ) ^ 10 * ∑ k ∈ B, probPermCycleCount n k ≤
        ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 :=
      calc (n : ℝ) ^ 10 * ∑ k ∈ B, probPermCycleCount n k
          ≤ (3 : ℝ) ^ (10 * Real.log n) * ∑ k ∈ B, probPermCycleCount n k :=
            mul_le_mul_of_nonneg_right hpow_ge
              (Finset.sum_nonneg fun k _ ↦ probPermCycleCount_nonneg n k)
        _ ≤ ∑ k ∈ Finset.range (n + 1), probPermCycleCount n k * (3 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            exact le_trans (Finset.sum_le_sum fun k hk ↦ by
              rw [mul_comm (probPermCycleCount n k)]
              refine mul_le_mul_of_nonneg_right ?_ (probPermCycleCount_nonneg n k)
              rw [← Real.rpow_natCast (3 : ℝ) k]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (le_of_not_ge (Finset.mem_filter.mp hk).2))
              (Finset.sum_le_sum_of_subset_of_nonneg (filter_Icc_subset_range n _)
                (fun k _ _ ↦ mul_nonneg (probPermCycleCount_nonneg n k) (by positivity)))
        _ = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := sum_probPermCycleCount_mul_three_pow n
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) ^ 10)).mpr hmarkov
  have hB : ∑ k ∈ B, probPermCycleCount n k * (k : ℝ) ^ 6 ≤ 192 * (Real.log n) ^ 6 :=
    calc ∑ k ∈ B, probPermCycleCount n k * (k : ℝ) ^ 6
        ≤ (∑ k ∈ B, probPermCycleCount n k) * (n : ℝ) ^ 6 := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg k)
              (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2) 6)
            (probPermCycleCount_nonneg n k)
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 / (n : ℝ) ^ 10 * (n : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right hB_tail (by positivity)
      _ ≤ 3 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 10)]
          have hq : ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
          have h8 : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 10 := by
            have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            nlinarith [pow_pos hn_pos 8]
          calc ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 * (n : ℝ) ^ 6
              ≤ 3 * (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hq (by positivity)
            _ = 3 * (n : ℝ) ^ 8 := by ring
            _ ≤ 3 * (n : ℝ) ^ 10 := by linarith
      _ ≤ 192 * (Real.log n) ^ 6 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlog2 6
          norm_num at this; linarith
  linarith

private lemma sum_probPermCycleCount_mean_and_var (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), probPermCycleCount n k * (k : ℝ) = (harmonic n : ℝ)) ∧
    (∑ k ∈ Finset.range (n + 1), probPermCycleCount n k * ((k : ℝ) - (harmonic n : ℝ)) ^ 2 ≤
      (harmonic n : ℝ)) := by
  have hrec : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), probPermCycleCount m k * (k : ℝ) = (harmonic m : ℝ)) ∧
      (∑ k ∈ Finset.range (m + 1), probPermCycleCount m k * (k : ℝ) ^ 2 -
        (harmonic m : ℝ) ^ 2 ≤ (harmonic m : ℝ)) := fun m ↦ by
    induction m with
    | zero => simp [probPermCycleCount_zero]
    | succ m ih =>
      rcases ih with ⟨hmean, hvar⟩
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hprob : ∀ k : ℕ, probPermCycleCount (m + 1) (k + 1) =
          (m : ℝ) / ((m : ℝ) + 1) * probPermCycleCount m (k + 1) +
          1 / ((m : ℝ) + 1) * probPermCycleCount m k := fun k ↦ by
        simp only [probPermCycleCount_eq_stirlingFirst_div_factorial,
          Nat.stirlingFirst_succ_succ, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), hm1]
      have hshift : ∀ f : ℕ → ℝ, f 0 = 0 →
          ∑ k ∈ Finset.range (m + 2), probPermCycleCount (m + 1) k * f k =
            (m : ℝ) / ((m : ℝ) + 1) * (∑ k ∈ Finset.range (m + 1), probPermCycleCount m k * f k) +
            1 / ((m : ℝ) + 1) * (∑ k ∈ Finset.range (m + 1), probPermCycleCount m k * f (k + 1)) :=
        fun f hf0 ↦ by
          rw [Finset.sum_range_succ', hf0, mul_zero, add_zero]
          simp_rw [hprob, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          congr 2
          rw [Finset.sum_range_succ, probPermCycleCount_eq_stirlingFirst_div_factorial,
            Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_div,
            zero_mul, add_zero, Finset.sum_range_succ', hf0, mul_zero, add_zero]
      have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m : ℝ) + 1) := by
        rw [harmonic_succ]; push_cast; ring
      have hmean' : ∑ k ∈ Finset.range (m + 2), probPermCycleCount (m + 1) k * (k : ℝ) =
          (harmonic (m + 1) : ℝ) := by
        rw [hshift (fun k ↦ (k : ℝ)) (by simp)]
        have hp : ∑ k ∈ Finset.range (m + 1), probPermCycleCount m k * ((k + 1 : ℕ) : ℝ) =
            (harmonic m : ℝ) + 1 := by
          simp_rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Finset.sum_add_distrib, hmean,
            sum_probPermCycleCount_eq_one]
        rw [hmean, hp, hharm]; field_simp [hm1]; ring
      have hsq' : ∑ k ∈ Finset.range (m + 2), probPermCycleCount (m + 1) k * (k : ℝ) ^ 2 =
          (∑ k ∈ Finset.range (m + 1), probPermCycleCount m k * (k : ℝ) ^ 2) +
          (2 * (harmonic m : ℝ) + 1) / ((m : ℝ) + 1) := by
        rw [hshift (fun k ↦ (k : ℝ) ^ 2) (by simp)]
        have hp2 : ∑ k ∈ Finset.range (m + 1), probPermCycleCount m k * ((k + 1 : ℕ) : ℝ) ^ 2 =
            (∑ k ∈ Finset.range (m + 1), probPermCycleCount m k * (k : ℝ) ^ 2) +
              2 * (harmonic m : ℝ) + 1 := by
          simp_rw [show ∀ k : ℕ, probPermCycleCount m k * ((k + 1 : ℕ) : ℝ) ^ 2 =
              probPermCycleCount m k * (k : ℝ) ^ 2 + 2 * (probPermCycleCount m k * (k : ℝ)) +
                probPermCycleCount m k from fun k ↦ by push_cast; ring,
            Finset.sum_add_distrib, ← Finset.mul_sum, hmean, sum_probPermCycleCount_eq_one]
        rw [hp2]; field_simp [hm1]; ring
      refine ⟨hmean', ?_⟩
      rw [hsq', hharm]
      have halg : (2 * (harmonic m : ℝ) + 1) / ((m : ℝ) + 1) -
          ((harmonic m : ℝ) + 1 / ((m : ℝ) + 1)) ^ 2 =
          -(harmonic m : ℝ) ^ 2 + 1 / ((m : ℝ) + 1) - (1 / ((m : ℝ) + 1)) ^ 2 := by
        field_simp [hm1]; ring
      linarith [sq_nonneg (1 / ((m : ℝ) + 1))]
  rcases hrec n with ⟨hmean, hvar⟩
  refine ⟨hmean, ?_⟩
  simp_rw [show ∀ k : ℕ, probPermCycleCount n k * ((k : ℝ) - (harmonic n : ℝ)) ^ 2 =
      probPermCycleCount n k * (k : ℝ) ^ 2 -
      2 * (harmonic n : ℝ) * (probPermCycleCount n k * (k : ℝ)) +
      (harmonic n : ℝ) ^ 2 * probPermCycleCount n k from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean,
    sum_probPermCycleCount_eq_one]
  linarith

private lemma quarter_sqrt_le_sqrt_sub_one {q : ℕ} (hq : 2 ≤ q) :
    (1 / 4 : ℝ) * Real.sqrt q ≤ Real.sqrt q - 1 := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq : (4 / 3 : ℝ) ≤ Real.sqrt q := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  linarith

private lemma nat_le_log_of_three_pow_le {m n : ℕ} (hn : 3 ^ m ≤ n) : (m : ℝ) ≤ Real.log n := by
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)
  have h1 : ((3 : ℝ) ^ m) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Variance-based Chebyshev tail bound for $K(\pi_n)$ beyond $\sqrt{q} \log n$. -/
theorem permCycleCount_variance_tail :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 2 ≤ q →
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ Real.sqrt q * Real.log n < (k : ℝ)),
        probPermCycleCount n k ≤ C / ((q : ℝ) * Real.log n) := by
  refine ⟨128, by norm_num, 3 ^ 8, fun n hn q hq ↦ ?_⟩
  have hlogn : (8 : ℝ) ≤ Real.log n := by simpa using nat_le_log_of_three_pow_le hn
  have hlog_pos : 0 < Real.log n := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_q : (1 : ℝ) ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ q))
  have hharm : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have hgap : (1 / 8 : ℝ) * Real.sqrt q * Real.log n ≤
      Real.sqrt q * Real.log n - (harmonic n : ℝ) := by
    have := quarter_sqrt_le_sqrt_sub_one hq; nlinarith
  set s := (Finset.Icc 1 n).filter (fun k : ℕ ↦ Real.sqrt q * Real.log n < (k : ℝ))
  have hcheb : ((1 / 8 : ℝ) * Real.sqrt q * Real.log n) ^ 2 *
      ∑ k ∈ s, probPermCycleCount n k ≤ (harmonic n : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ s, ((1 / 8 : ℝ) * Real.sqrt q * Real.log n) ^ 2 * probPermCycleCount n k
        ≤ ∑ k ∈ s, probPermCycleCount n k * ((k : ℝ) - (harmonic n : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [mul_comm (probPermCycleCount n k)]
            refine mul_le_mul_of_nonneg_right ?_ (probPermCycleCount_nonneg n k)
            have hlt : Real.sqrt q * Real.log n < (k : ℝ) := (Finset.mem_filter.mp hk).2
            exact sq_le_sq' (by nlinarith) (by linarith)
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            probPermCycleCount n k * ((k : ℝ) - (harmonic n : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_Icc_subset_range n _)
            (fun k _ _ ↦ mul_nonneg (probPermCycleCount_nonneg n k) (sq_nonneg _))
      _ ≤ (harmonic n : ℝ) := (sum_probPermCycleCount_mean_and_var n).2
  have hden : ((1 / 8 : ℝ) * Real.sqrt q * Real.log n) ^ 2 =
      (1 / 64 : ℝ) * (q : ℝ) * (Real.log n) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
  rw [hden] at hcheb
  have hle : ∑ k ∈ s, probPermCycleCount n k ≤
      (2 * Real.log n) / ((1 / 64 : ℝ) * (q : ℝ) * (Real.log n) ^ 2) := by
    rw [le_div_iff₀' (by positivity)]; linarith
  have heq : (2 * Real.log n) / ((1 / 64 : ℝ) * (q : ℝ) * (Real.log n) ^ 2) =
      128 / ((q : ℝ) * Real.log n) := by field_simp [hq_pos.ne', hlog_pos.ne']; ring
  linarith

private lemma card_filter_dvd_monicOfDegree (Fq : Type*) [Field Fq] [Fintype Fq]
    {n : ℕ} {g : Fq[X]} [DecidablePred (g ∣ ·)] (hg : g.Monic) (hdeg : g.natDegree ≤ n) :
    ((monicOfDegree Fq n).filter fun f ↦ g ∣ f).card =
      (Fintype.card Fq) ^ (n - g.natDegree) := by
  rw [← card_monicOfDegree Fq (n - g.natDegree)]
  symm
  refine Finset.card_bij (fun h _ ↦ g * h)
    (fun h hh ↦ by
      rw [mem_monicOfDegree_iff] at hh
      refine Finset.mem_filter.mpr ⟨mem_monicOfDegree_iff.mpr ⟨hg.mul hh.1, ?_⟩, dvd_mul_right g h⟩
      rw [Polynomial.natDegree_mul hg.ne_zero hh.1.ne_zero, hh.2]; omega)
    (fun _ _ _ _ heq ↦ mul_left_cancel₀ hg.ne_zero heq)
    (fun f hf ↦ by
      rcases Finset.mem_filter.mp hf with ⟨hfm, ⟨h, rfl⟩⟩
      rcases mem_monicOfDegree_iff.mp hfm with ⟨hfmon, hfdeg⟩
      have hh0 : h ≠ 0 := right_ne_zero_of_mul hfmon.ne_zero
      have hhmon : h.Monic := by
        rw [Polynomial.Monic]
        simpa [Polynomial.leadingCoeff_mul, hg.leadingCoeff] using hfmon.leadingCoeff
      have hhdeg : h.natDegree = n - g.natDegree := by
        have := Polynomial.natDegree_mul hg.ne_zero hh0; omega
      exact ⟨h, mem_monicOfDegree_iff.mpr ⟨hhmon, hhdeg⟩, rfl⟩)

private lemma card_filter_dvd_monicOfDegree_le (Fq : Type*) [Field Fq] [Fintype Fq]
    {n : ℕ} {g : Fq[X]} [DecidablePred (g ∣ ·)] (hg : g.Monic) :
    (((monicOfDegree Fq n).filter fun f ↦ g ∣ f).card : ℝ) / ((Fintype.card Fq : ℝ) ^ n) ≤
      1 / ((Fintype.card Fq : ℝ) ^ g.natDegree) := by
  have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hdeg : g.natDegree ≤ n
  · rw [card_filter_dvd_monicOfDegree Fq hg hdeg, Nat.cast_pow]
    have hsplit : (Fintype.card Fq : ℝ) ^ n =
        (Fintype.card Fq : ℝ) ^ (n - g.natDegree) * (Fintype.card Fq : ℝ) ^ g.natDegree := by
      rw [← pow_add, Nat.sub_add_cancel hdeg]
    rw [hsplit]
    field_simp [(pow_pos hq (n - g.natDegree)).ne', (pow_pos hq g.natDegree).ne']
    exact le_rfl
  · have hemp : ((monicOfDegree Fq n).filter fun f ↦ g ∣ f) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun f hf hdvd ↦ by
        rcases mem_monicOfDegree_iff.mp hf with ⟨hfm, hfd⟩
        have := Polynomial.natDegree_le_of_dvd hdvd hfm.ne_zero; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity

private lemma sum_two_mul_add_three_div_two_pow (M : ℕ) :
    ∑ s ∈ Finset.range (M + 1), (2 * (s : ℝ) + 3) / (2 : ℝ) ^ s =
      10 - (2 * (M : ℝ) + 7) / (2 : ℝ) ^ M := by
  induction M with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]; push_cast
    field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]; ring

private lemma sum_Icc_one_div_two_pow_le_one (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (2 : ℝ) ^ d ≤ 1 := by
  have hexact : ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (2 : ℝ) ^ d = 1 - 1 / (2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, pow_succ]
      field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]; ring
  rw [hexact n]; linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n by positivity]

private lemma sum_double_max_inv_pow {r : ℝ} (hr : 2 ≤ r) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / r ^ (max j l) ≤
      1 / r + 10 / r ^ 2 := by
  have hr_pos : 0 < r := by linarith
  have hcomb : ∑ j ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / r ^ (max j l) =
      ∑ t ∈ Finset.Icc 1 m, (2 * (t : ℝ) - 1) / r ^ t := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Finset.sum_Icc_succ_top (Nat.succ_pos k)]
      simp_rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
      rw [Finset.sum_add_distrib, ih, max_self]
      have h1 : ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / r ^ max j (k + 1) = (k : ℝ) / r ^ (k + 1) := by
        rw [Finset.sum_congr rfl fun j hj ↦ by
            rw [Nat.max_eq_right (by have := (Finset.mem_Icc.mp hj).2; omega)],
          Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div]
      have h2 : ∑ l ∈ Finset.Icc 1 k, (1 : ℝ) / r ^ max (k + 1) l = (k : ℝ) / r ^ (k + 1) := by
        rw [Finset.sum_congr rfl fun l hl ↦ by
            rw [Nat.max_eq_left (by have := (Finset.mem_Icc.mp hl).2; omega)],
          Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div]
      rw [h1, h2]; push_cast; ring
  rw [hcomb]
  rcases m with _ | _ | m
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one, pow_one]
    linarith [show (0 : ℝ) ≤ 10 / r ^ 2 by positivity]
  · have hins : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, mul_one, pow_one]
    norm_num
    have hshift : ∑ t ∈ Finset.Icc 2 (m + 2), (2 * (t : ℝ) - 1) / r ^ t =
        ∑ s ∈ Finset.range (m + 1), (2 * (s : ℝ) + 3) / r ^ (s + 2) :=
      Finset.sum_bij (fun t _ ↦ t - 2)
        (fun t ht ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ht; omega))
        (fun _ ht₁ _ ht₂ h ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun s hs ↦ ⟨s + 2, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hs; omega⟩,
          by omega⟩)
        (fun t ht ↦ by
          rw [Finset.mem_Icc] at ht
          rw [show t - 2 + 2 = t by omega, Nat.cast_sub ht.1]; push_cast; ring)
    rw [hshift]
    calc ∑ s ∈ Finset.range (m + 1), (2 * (s : ℝ) + 3) / r ^ (s + 2)
        ≤ (1 / r ^ 2) * ∑ s ∈ Finset.range (m + 1), (2 * (s : ℝ) + 3) / (2 : ℝ) ^ s := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [pow_add, mul_comm (r ^ s) (r ^ 2), one_div_mul_eq_div, div_div,
            mul_comm ((2 : ℝ) ^ s)]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr s) (by positivity))
      _ ≤ (1 / r ^ 2) * 10 := by
          rw [sum_two_mul_add_three_div_two_pow m]
          exact mul_le_mul_of_nonneg_left
            (by linarith [show (0 : ℝ) ≤ (2 * (m : ℝ) + 7) / (2 : ℝ) ^ m by positivity])
            (by positivity)
      _ = 10 / r ^ 2 := by ring

private lemma omegaPoly_eq_sum_prime_powers (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [∀ a b : Fq[X], Decidable (a ∣ b)] {n : ℕ} {f : Fq[X]} (hf : f ∈ monicOfDegree Fq n) :
    (omegaPoly f : ℝ) =
      ∑ P ∈ (Finset.Icc 1 n).biUnion (monicIrreduciblesFinset Fq),
        ∑ j ∈ Finset.Icc 1 (n / P.natDegree), if P ^ j ∣ f then (1 : ℝ) else 0 := by
  rcases mem_monicOfDegree_iff.mp hf with ⟨hfmon, hfdeg⟩
  set PP := (Finset.Icc 1 n).biUnion (monicIrreduciblesFinset Fq)
  set m := UniqueFactorizationMonoid.normalizedFactors f
  have hsub : ∀ P ∈ m, P ∈ PP := fun P hP ↦ by
    rcases (Polynomial.mem_normalizedFactors_iff hfmon.ne_zero).mp hP with ⟨hPirr, hPmon, hPdvd⟩
    exact Finset.mem_biUnion.mpr ⟨P.natDegree,
      Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hPirr.natDegree_pos,
        hfdeg ▸ Polynomial.natDegree_le_of_dvd hPdvd hfmon.ne_zero⟩,
      mem_monicIrreduciblesFinset.mpr ⟨hPmon, hPirr, rfl⟩⟩
  have hcard : m.card = ∑ P ∈ PP, m.count P := by
    rw [← Multiset.toFinset_sum_count_eq m]
    exact Finset.sum_subset (fun P hP ↦ hsub P (Multiset.mem_toFinset.mp hP)) fun P _ hnot ↦
      Multiset.count_eq_zero.mpr (fun hmem ↦ hnot (Multiset.mem_toFinset.mpr hmem))
  have hcount : ∀ P ∈ PP, (m.count P : ℝ) =
      ∑ j ∈ Finset.Icc 1 (n / P.natDegree), if P ^ j ∣ f then (1 : ℝ) else 0 := fun P hP ↦ by
    rcases Finset.mem_biUnion.mp hP with ⟨d, hd, hPmem⟩
    rcases mem_monicIrreduciblesFinset.mp hPmem with ⟨hPmon, hPirr, hPdeg⟩
    have hdpos : 0 < P.natDegree := hPdeg ▸ (Finset.mem_Icc.mp hd).1
    have hdvd_iff : ∀ j : ℕ, P ^ j ∣ f ↔ j ≤ m.count P := fun j ↦ by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero j hPmon.ne_zero) hfmon.ne_zero,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hPirr,
        hPmon.normalize_eq_self, Multiset.nsmul_singleton, Multiset.le_iff_count]
      exact ⟨fun h ↦ by simpa using h P, fun h q ↦ by
        by_cases hq : q = P
        · subst hq; simpa using h
        · simp [Multiset.count_replicate, Ne.symm hq]⟩
    have hcnt_le : m.count P ≤ n / P.natDegree := by
      have hle := Polynomial.natDegree_le_of_dvd ((hdvd_iff (m.count P)).mpr le_rfl) hfmon.ne_zero
      rw [Polynomial.natDegree_pow, hfdeg] at hle
      exact (Nat.le_div_iff_mul_le hdpos).mpr hle
    have hsum_nat : ∑ j ∈ Finset.Icc 1 (n / P.natDegree),
        (if P ^ j ∣ f then (1 : ℝ) else 0) = ((Finset.Icc 1 (m.count P)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_Icc, hdvd_iff]; omega
    rw [hsum_nat, Nat.card_Icc, Nat.add_sub_cancel]
  have hom_eq : (omegaPoly f : ℝ) = (m.card : ℝ) := by
    rw [omegaPoly_def]; congr 2; convert rfl
  rw [hom_eq, hcard, Nat.cast_sum]
  exact Finset.sum_congr rfl hcount

/-- Turán-style variance tail bound for $\Omega(f_n)$ beyond $\sqrt{q} \log n$. -/
theorem polyPrimeFactors_variance_tail :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ), N₀ ≤ n →
      ∑ k ∈ (Finset.Icc 1 n).filter
          (fun k : ℕ ↦ Real.sqrt (Fintype.card Fq) * Real.log n < (k : ℝ)),
        probPolyPrimeFactors Fq n k ≤ C / ((Fintype.card Fq : ℝ) * Real.log n) := by
  classical
  refine ⟨128, by norm_num, 3 ^ 64, fun Fq _ _ n hn ↦ ?_⟩
  have hq2_nat : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast hq2_nat
  set q : ℝ := (Fintype.card Fq : ℝ)
  have hq_pos : 0 < q := by linarith
  have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
  have hlogn : (64 : ℝ) ≤ Real.log n := by simpa using nat_le_log_of_three_pow_le hn
  have hlog_pos : 0 < Real.log n := by linarith
  set PP := (Finset.Icc 1 n).biUnion (monicIrreduciblesFinset Fq)
  set I := PP.sigma fun P ↦ Finset.Icc 1 (n / P.natDegree)
  let ind : (Σ _ : Fq[X], ℕ) → Fq[X] → ℝ := fun u f ↦ if u.1 ^ u.2 ∣ f then 1 else 0
  let p : (Σ _ : Fq[X], ℕ) → ℝ := fun u ↦ 1 / q ^ (u.2 * u.1.natDegree)
  have hPP_mem : ∀ P ∈ PP, P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree := fun P hP ↦ by
    rcases Finset.mem_biUnion.mp hP with ⟨d, hd, hPmem⟩
    rcases mem_monicIrreduciblesFinset.mp hPmem with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 ▸ (Finset.mem_Icc.mp hd).1⟩
  have hEX : ∀ u ∈ I, (∑ f ∈ monicOfDegree Fq n, ind u f) / q ^ n = p u := fun u hu ↦ by
    rcases Finset.mem_sigma.mp hu with ⟨hu1, hu2⟩
    rcases hPP_mem u.1 hu1 with ⟨hPmon, _, hP1⟩
    have hdeg : (u.1 ^ u.2).natDegree ≤ n := by
      rw [Polynomial.natDegree_pow]
      exact (Nat.le_div_iff_mul_le (by omega)).mp (Finset.mem_Icc.mp hu2).2
    have hsum : ∑ f ∈ monicOfDegree Fq n, ind u f =
        (((monicOfDegree Fq n).filter fun f ↦ u.1 ^ u.2 ∣ f).card : ℝ) := by simp [ind]
    rw [hsum, card_filter_dvd_monicOfDegree Fq (hPmon.pow u.2) hdeg,
      Polynomial.natDegree_pow, Nat.cast_pow]
    have hsplit : q ^ n = q ^ (n - u.2 * u.1.natDegree) * q ^ (u.2 * u.1.natDegree) := by
      rw [← pow_add, Nat.sub_add_cancel (by simpa [Polynomial.natDegree_pow] using hdeg)]
    rw [hsplit]; simp only [p, q]
    field_simp [pow_ne_zero _ hq_pos.ne', (pow_pos hq_pos (u.2 * u.1.natDegree)).ne']
  set μ : ℝ := ∑ u ∈ I, p u
  have hsum_PP : ∀ g : ℕ → ℝ, ∑ P ∈ PP, g P.natDegree =
      ∑ d ∈ Finset.Icc 1 n, (monicIrreducibleCount Fq d : ℝ) * g d := fun g ↦ by
    rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_monicIrreduciblesFinset hne]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_congr rfl fun P hP ↦ by rw [(mem_monicIrreduciblesFinset.mp hP).2.2],
      Finset.sum_const, card_monicIrreduciblesFinset, nsmul_eq_mul]
  have hsum_PP_inv : ∑ P ∈ PP, (1 : ℝ) / q ^ P.natDegree ≤ (harmonic n : ℝ) := by
    rw [hsum_PP (fun d ↦ 1 / q ^ d)]
    calc ∑ d ∈ Finset.Icc 1 n, (monicIrreducibleCount Fq d : ℝ) * (1 / q ^ d)
        ≤ ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) := Finset.sum_le_sum fun d hd ↦ by
          have hd1 := (Finset.mem_Icc.mp hd).1
          have hle : (d : ℝ) * (monicIrreducibleCount Fq d : ℝ) ≤ q ^ d := by
            dsimp only [q]; exact_mod_cast nat_mul_monicIrreducibleCount_le Fq hd1
          rw [mul_one_div, div_le_div_iff₀ (pow_pos hq_pos d) (Nat.cast_pos.mpr hd1), one_mul,
            mul_comm]
          exact hle
      _ = (harmonic n : ℝ) := by simp [harmonic_eq_sum_Icc, one_div]
  have hsum_PP_inv_sq : ∑ P ∈ PP, (1 : ℝ) / (q ^ P.natDegree) ^ 2 ≤ 1 := by
    rw [hsum_PP (fun d ↦ 1 / (q ^ d) ^ 2)]
    calc ∑ d ∈ Finset.Icc 1 n, (monicIrreducibleCount Fq d : ℝ) * (1 / (q ^ d) ^ 2)
        ≤ ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (2 : ℝ) ^ d := Finset.sum_le_sum fun d hd ↦ by
          have hd1 := (Finset.mem_Icc.mp hd).1
          have hpi : (monicIrreducibleCount Fq d : ℝ) ≤ q ^ d := by
            have h1 : (d : ℝ) * (monicIrreducibleCount Fq d : ℝ) ≤ q ^ d := by
              dsimp only [q]; exact_mod_cast nat_mul_monicIrreducibleCount_le Fq hd1
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            nlinarith [Nat.cast_nonneg (α := ℝ) (monicIrreducibleCount Fq d)]
          rw [mul_one_div]
          calc (monicIrreducibleCount Fq d : ℝ) / (q ^ d) ^ 2
              ≤ q ^ d / (q ^ d) ^ 2 := div_le_div_of_nonneg_right hpi (by positivity)
            _ = 1 / q ^ d := by field_simp [(pow_pos hq_pos d).ne']
            _ ≤ 1 / (2 : ℝ) ^ d :=
                div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (pow_le_pow_left₀ (by norm_num) hq2 d)
      _ ≤ 1 := sum_Icc_one_div_two_pow_le_one n
  have hdiag_le : ∑ P ∈ PP, ∑ j ∈ Finset.Icc 1 (n / P.natDegree),
      ∑ l ∈ Finset.Icc 1 (n / P.natDegree), (1 : ℝ) / (q ^ P.natDegree) ^ (max j l) ≤
      Real.log n + 11 :=
    calc ∑ P ∈ PP, ∑ j ∈ Finset.Icc 1 (n / P.natDegree),
            ∑ l ∈ Finset.Icc 1 (n / P.natDegree), (1 : ℝ) / (q ^ P.natDegree) ^ (max j l)
        ≤ ∑ P ∈ PP, (1 / q ^ P.natDegree + 10 / (q ^ P.natDegree) ^ 2) :=
          Finset.sum_le_sum fun P hP ↦
            sum_double_max_inv_pow
              (le_trans hq2
                (le_self_pow₀ (by linarith) (Nat.pos_iff_ne_zero.mp (hPP_mem P hP).2.2)))
              (n / P.natDegree)
      _ = (∑ P ∈ PP, 1 / q ^ P.natDegree) + 10 * ∑ P ∈ PP, 1 / (q ^ P.natDegree) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Real.log n + 11 := by linarith [harmonic_le_one_add_log n]
  have hμ_le : μ ≤ Real.log n + 11 :=
    calc μ = ∑ P ∈ PP, ∑ j ∈ Finset.Icc 1 (n / P.natDegree), (1 : ℝ) / (q ^ P.natDegree) ^ j := by
          dsimp only [μ, I]; rw [Finset.sum_sigma]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp only [p]; rw [mul_comm, pow_mul]
      _ ≤ ∑ P ∈ PP, ∑ j ∈ Finset.Icc 1 (n / P.natDegree),
            ∑ l ∈ Finset.Icc 1 (n / P.natDegree), (1 : ℝ) / (q ^ P.natDegree) ^ (max j l) := by
          refine Finset.sum_le_sum fun P _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have h1 : 1 ∈ Finset.Icc 1 (n / P.natDegree) :=
            Finset.mem_Icc.mpr ⟨le_rfl, le_trans (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2⟩
          have hmax : max j 1 = j := Nat.max_eq_left (Finset.mem_Icc.mp hj).1
          simpa [hmax] using Finset.single_le_sum
            (f := fun l ↦ (1 : ℝ) / (q ^ P.natDegree) ^ max j l) (fun _ _ ↦ by positivity) h1
      _ ≤ Real.log n + 11 := hdiag_le
  have hvar_le : (∑ f ∈ monicOfDegree Fq n, ((omegaPoly f : ℝ) - μ) ^ 2) / q ^ n ≤
      Real.log n + 11 := by
    have hsq_exp : ∑ f ∈ monicOfDegree Fq n, ((omegaPoly f : ℝ) - μ) ^ 2 =
        ∑ u ∈ I, ∑ v ∈ I, ∑ f ∈ monicOfDegree Fq n, (ind u f - p u) * (ind v f - p v) :=
      calc ∑ f ∈ monicOfDegree Fq n, ((omegaPoly f : ℝ) - μ) ^ 2
          = ∑ f ∈ monicOfDegree Fq n, ∑ u ∈ I, ∑ v ∈ I, (ind u f - p u) * (ind v f - p v) :=
            Finset.sum_congr rfl fun f hf ↦ by
              have hω : (omegaPoly f : ℝ) = ∑ u ∈ I, ind u f := by
                rw [omegaPoly_eq_sum_prime_powers Fq hf]
                exact (Finset.sum_sigma PP (fun P ↦ Finset.Icc 1 (n / P.natDegree))
                  (fun u ↦ ind u f)).symm
              rw [hω, show μ = ∑ u ∈ I, p u from rfl, ← Finset.sum_sub_distrib, sq,
                Finset.sum_mul_sum]
        _ = ∑ u ∈ I, ∑ f ∈ monicOfDegree Fq n, ∑ v ∈ I, (ind u f - p u) * (ind v f - p v) :=
            Finset.sum_comm
        _ = ∑ u ∈ I, ∑ v ∈ I, ∑ f ∈ monicOfDegree Fq n, (ind u f - p u) * (ind v f - p v) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsq_exp, Finset.sum_div,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_div _ _ _]
    have hcov : ∀ u ∈ I, ∀ v ∈ I,
        (∑ f ∈ monicOfDegree Fq n, (ind u f - p u) * (ind v f - p v)) / q ^ n =
        (∑ f ∈ monicOfDegree Fq n, ind u f * ind v f) / q ^ n - p u * p v := fun u hu v hv ↦ by
      have h1 : ∀ f : Fq[X], (ind u f - p u) * (ind v f - p v) =
          ind u f * ind v f - p v * ind u f - p u * ind v f + p u * p v := fun _ ↦ by ring
      have hcard_q : ((monicOfDegree Fq n).card : ℝ) = q ^ n := by
        rw [card_monicOfDegree, Nat.cast_pow]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard_q, ← Finset.mul_sum, add_div, sub_div, mul_div_cancel_left₀ _ hqn_pos.ne',
        mul_div_assoc, hEX u hu, hEX v hv]
      ring
    calc ∑ u ∈ I, ∑ v ∈ I,
            (∑ f ∈ monicOfDegree Fq n, (ind u f - p u) * (ind v f - p v)) / q ^ n
        ≤ ∑ u ∈ I, ∑ v ∈ I,
            if u.1 = v.1 then 1 / (q ^ u.1.natDegree) ^ (max u.2 v.2) else 0 :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ by
            rw [hcov u hu v hv]
            rcases hPP_mem u.1 (Finset.mem_sigma.mp hu).1 with ⟨huMon, huIrr, _⟩
            rcases hPP_mem v.1 (Finset.mem_sigma.mp hv).1 with ⟨hvMon, hvIrr, _⟩
            by_cases heq : u.1 = v.1
            · simp only [heq, ↓reduceIte]
              have hprod : ∑ f ∈ monicOfDegree Fq n, ind u f * ind v f =
                  (((monicOfDegree Fq n).filter fun f ↦ v.1 ^ max u.2 v.2 ∣ f).card : ℝ) := by
                have hiff : ∀ f : Fq[X],
                    (v.1 ^ u.2 ∣ f ∧ v.1 ^ v.2 ∣ f) ↔ v.1 ^ max u.2 v.2 ∣ f := fun f ↦
                  ⟨fun ⟨h1, h2⟩ ↦ by
                    rcases le_total u.2 v.2 with h | h <;>
                      [rwa [Nat.max_eq_right h]; rwa [Nat.max_eq_left h]],
                   fun h ↦ ⟨dvd_trans (pow_dvd_pow v.1 (le_max_left _ _)) h,
                     dvd_trans (pow_dvd_pow v.1 (le_max_right _ _)) h⟩⟩
                have hpt : ∀ f : Fq[X], ind u f * ind v f =
                    if v.1 ^ max u.2 v.2 ∣ f then 1 else 0 := fun f ↦ by
                  simp only [ind, heq, ← hiff]; split_ifs <;> simp_all
                simp [hpt]
              rw [hprod]
              have hle := card_filter_dvd_monicOfDegree_le Fq (n := n) (hvMon.pow (max u.2 v.2))
              rw [Polynomial.natDegree_pow, mul_comm, pow_mul] at hle
              linarith [show 0 ≤ p u * p v by simp only [p]; positivity]
            · simp only [heq, ↓reduceIte]
              have hcop : IsCoprime (u.1 ^ u.2) (v.1 ^ v.2) := by
                refine (IsCoprime.pow_left ((UniqueFactorizationMonoid.irreducible_iff_prime.mp
                  huIrr).coprime_iff_not_dvd.mpr fun ⟨c, hc⟩ ↦ heq ?_)).pow_right
                have hc_unit : IsUnit c := (hvIrr.isUnit_or_isUnit hc).resolve_left huIrr.not_isUnit
                exact Polynomial.eq_of_monic_of_associated huMon hvMon
                  ⟨hc_unit.unit, by simpa using hc.symm⟩
              have hprod : ∑ f ∈ monicOfDegree Fq n, ind u f * ind v f =
                  (((monicOfDegree Fq n).filter fun f ↦ u.1 ^ u.2 * v.1 ^ v.2 ∣ f).card : ℝ) := by
                have hiff : ∀ f : Fq[X],
                    (u.1 ^ u.2 ∣ f ∧ v.1 ^ v.2 ∣ f) ↔ u.1 ^ u.2 * v.1 ^ v.2 ∣ f := fun f ↦
                  ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2,
                   fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
                have hpt : ∀ f : Fq[X], ind u f * ind v f =
                    if u.1 ^ u.2 * v.1 ^ v.2 ∣ f then 1 else 0 := fun f ↦ by
                  simp only [ind, ← hiff]; split_ifs <;> simp_all
                simp [hpt]
              rw [hprod]
              have hle := card_filter_dvd_monicOfDegree_le Fq (n := n)
                ((huMon.pow u.2).mul (hvMon.pow v.2))
              rw [Polynomial.natDegree_mul (pow_ne_zero _ huMon.ne_zero)
                (pow_ne_zero _ hvMon.ne_zero),
                Polynomial.natDegree_pow, Polynomial.natDegree_pow, pow_add] at hle
              have hpprod : p u * p v =
                  1 / (q ^ (u.2 * u.1.natDegree) * q ^ (v.2 * v.1.natDegree)) := by
                simp only [p]; ring
              linarith
      _ = ∑ P ∈ PP, ∑ j ∈ Finset.Icc 1 (n / P.natDegree),
            ∑ l ∈ Finset.Icc 1 (n / P.natDegree), (1 : ℝ) / (q ^ P.natDegree) ^ (max j l) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun P hP ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_sigma, Finset.sum_eq_single P]
          · simp
          · intro Q _ hQP; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hQP]
          · intro hnot; exact absurd hP hnot
      _ ≤ Real.log n + 11 := hdiag_le
  have hgap : (1 / 8 : ℝ) * Real.sqrt q * Real.log n ≤ Real.sqrt q * Real.log n - μ := by
    have hquarter := quarter_sqrt_le_sqrt_sub_one hq2_nat
    have hsqrt2 : (1.4 : ℝ) ≤ Real.sqrt q := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    nlinarith
  set F := (monicOfDegree Fq n).filter fun f ↦ Real.sqrt q * Real.log n < (omegaPoly f : ℝ)
  have hsum_eq : ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ Real.sqrt q * Real.log n < (k : ℝ)),
      probPolyPrimeFactors Fq n k = (F.card : ℝ) / q ^ n := by
    simp_rw [probPolyPrimeFactors_eq_card_div_pow, ← Finset.sum_div, ← Nat.cast_sum]
    congr 2
    have hfib := (Finset.card_eq_sum_card_fiberwise (f := omegaPoly) (s := F)
      (t := (Finset.Icc 1 n).filter fun k : ℕ ↦ Real.sqrt q * Real.log n < (k : ℝ)) fun f hf ↦ by
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hf) with ⟨hfm, hlt⟩
        rcases mem_monicOfDegree_iff.mp hfm with ⟨hfmon, hfdeg⟩
        have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow 64 3 (by omega)) hn
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨one_le_omegaPoly hfmon (hfdeg.symm ▸ hn1),
            hfdeg ▸ omegaPoly_le_natDegree hfmon⟩, hlt⟩)).symm
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg Finset.card ?_
    ext f; simp only [F, Finset.mem_filter]
    have hlt := (Finset.mem_filter.mp hk).2
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hlt⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hsum_eq]
  have hcheb : (1 / 64 : ℝ) * q * (Real.log n) ^ 2 * ((F.card : ℝ) / q ^ n) ≤ Real.log n + 11 := by
    rw [show (1 / 64 : ℝ) * q * (Real.log n) ^ 2 =
        ((1 / 8 : ℝ) * Real.sqrt q * Real.log n) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring]
    refine le_trans ?_ hvar_le
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hqn_pos]
    calc ((1 / 8 : ℝ) * Real.sqrt q * Real.log n) ^ 2 * (F.card : ℝ)
        = ∑ _ ∈ F, ((1 / 8 : ℝ) * Real.sqrt q * Real.log n) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ F, ((omegaPoly f : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum fun f hf ↦ sq_le_sq' (by nlinarith [(Finset.mem_filter.mp hf).2])
            (by linarith [(Finset.mem_filter.mp hf).2])
      _ ≤ ∑ f ∈ monicOfDegree Fq n, ((omegaPoly f : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hle : (F.card : ℝ) / q ^ n ≤ (2 * Real.log n) / ((1 / 64 : ℝ) * q * (Real.log n) ^ 2) := by
    rw [le_div_iff₀' (by positivity)]; linarith
  have heq : (2 * Real.log n) / ((1 / 64 : ℝ) * q * (Real.log n) ^ 2) =
      128 / (q * Real.log n) := by field_simp [hq_pos.ne', hlog_pos.ne']; ring
  linarith

/-! ### Section 2.3: Poisson distribution (Lemma 2.5 and Section 5 helpers) -/

/-- Upper tail Chernoff bound for the Poisson point-mass sum (`lem:poiss`). -/
theorem tsum_poissonProb_ge_le {lam x : ℝ} (hlam : 0 < lam) (hx : lam < x) :
    ∑' k : ℕ, (if x ≤ (k : ℝ) then poissonProb lam k else 0) ≤
      (Real.exp 1 * lam / x) ^ x * Real.exp (-lam) := by
  have hx_pos : 0 < x := lt_trans hlam hx
  have hz_gt : 1 < x / lam := (one_lt_div hlam).mpr hx
  have hsum_mgf : HasSum (fun k : ℕ ↦ poissonProb lam k * (x / lam) ^ k)
      (Real.exp ((x / lam - 1) * lam)) := by
    simpa [poissonProb_eq hlam.le, Real.coe_toNNReal lam hlam.le] using
      TauCeti.Probability.hasSum_pow_poissonMeasure lam.toNNReal (x / lam)
  have hterm : ∀ k : ℕ, (if x ≤ (k : ℝ) then poissonProb lam k else 0) * (x / lam) ^ x ≤
      poissonProb lam k * (x / lam) ^ k := fun k ↦ by
    have hp_nn : 0 ≤ poissonProb lam k := by rw [poissonProb_eq hlam.le]; positivity
    split_ifs with hk
    · refine mul_le_mul_of_nonneg_left ?_ hp_nn
      rw [← Real.rpow_natCast (x / lam) k]
      exact Real.rpow_le_rpow_of_exponent_le hz_gt.le hk
    · rw [zero_mul]; exact mul_nonneg hp_nn (pow_nonneg (by positivity) k)
  have htsum_le : (∑' k : ℕ, (if x ≤ (k : ℝ) then poissonProb lam k else 0)) * (x / lam) ^ x ≤
      Real.exp ((x / lam - 1) * lam) := by
    rw [← tsum_mul_right, ← hsum_mgf.tsum_eq]
    exact (Summable.of_nonneg_of_le (fun k ↦ by
      split_ifs <;> [rw [poissonProb_eq hlam.le]; skip] <;> positivity)
      hterm hsum_mgf.summable).tsum_le_tsum hterm hsum_mgf.summable
  have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos (div_pos hx_pos hlam) x)).mpr htsum_le
  have hrhs : Real.exp ((x / lam - 1) * lam) / (x / lam) ^ x =
      (Real.exp 1 * lam / x) ^ x * Real.exp (-lam) := by
    rw [show (x / lam - 1) * lam = x + (-lam) by field_simp [hlam.ne']; ring,
      Real.exp_add, mul_div_right_comm]
    congr 1
    rw [show Real.exp x = (Real.exp 1) ^ x by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul],
      ← Real.div_rpow (Real.exp_pos 1).le (div_pos hx_pos hlam).le]
    congr 1; field_simp [hlam.ne', hx_pos.ne']
  rwa [hrhs] at hdiv

/-- Lemma 2.5 (`lem:poiss`): for $X \sim \mathrm{Po}(\lambda)$ and $x > \lambda > 0$,
$\mathbb{P}(X \ge x) \le (e \lambda / x)^x e^{-\lambda}$. -/
theorem lemma_poiss_tail {lam x : ℝ} (hlam : 0 < lam) (hx : lam < x) :
    (ProbabilityTheory.poissonMeasure lam.toNNReal).real {k : ℕ | x ≤ (k : ℝ)} ≤
      (Real.exp 1 * lam / x) ^ x * Real.exp (-lam) := by
  set μ := ProbabilityTheory.poissonMeasure lam.toNNReal
  have hnn : ∀ k : ℕ, 0 ≤ if x ≤ (k : ℝ) then poissonProb lam k else 0 := fun k ↦ by
    split_ifs <;> [rw [poissonProb_eq hlam.le]; skip] <;> positivity
  have hμ : μ {k : ℕ | x ≤ (k : ℝ)} = ∑' k : ℕ, if x ≤ (k : ℝ) then μ {k} else 0 := by
    conv_lhs => rw [← Measure.sum_smul_dirac μ]
    simp only [Measure.sum_apply _ MeasurableSet.of_discrete, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    congr 1; ext k; by_cases hk : x ≤ (k : ℝ) <;> simp [hk]
  have hsumm : Summable fun k : ℕ ↦ if x ≤ (k : ℝ) then poissonProb lam k else 0 :=
    Summable.of_nonneg_of_le hnn
      (fun k ↦ by split_ifs <;> [exact le_rfl; (rw [poissonProb_eq hlam.le]; positivity)])
      (show Summable (fun k ↦ poissonProb lam k) by
        simpa [poissonProb_eq hlam.le, Real.coe_toNNReal lam hlam.le] using
          (TauCeti.Probability.hasSum_pow_poissonMeasure lam.toNNReal 1).summable)
  have hofReal : μ {k : ℕ | x ≤ (k : ℝ)} =
      ENNReal.ofReal (∑' k : ℕ, if x ≤ (k : ℝ) then poissonProb lam k else 0) := by
    rw [hμ, ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    congr 1; ext k; split_ifs
    · rw [poissonProb_def, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ {k})]
    · simp
  rw [Measure.real_def, hofReal, ENNReal.toReal_ofReal (tsum_nonneg hnn)]
  exact tsum_poissonProb_ge_le hlam hx

/-- Expectation of a $\mathrm{Po}(\lambda)$ distribution:
$\sum_{k=0}^\infty \mathbb{P}(X = k) \cdot k = \lambda$ for $\lambda \ge 0$. -/
theorem tsum_poissonProb_mul_nat_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑' k : ℕ, poissonProb lam k * (k : ℝ) = lam :=
  (show HasSum (fun k : ℕ ↦ poissonProb lam k * (k : ℝ)) lam by
    simpa [poissonProb_eq hlam, Real.coe_toNNReal lam hlam, Nat.descFactorial_one] using
      TauCeti.Probability.hasSum_descFactorial_poissonMeasure lam.toNNReal 1).tsum_eq

/-- First absolute central moment bound for $\mathrm{Po}(\lambda)$:
$\mathbb{E}|X - \lambda| \le \sqrt{\lambda}$ for $\lambda > 0$. -/
theorem tsum_poissonProb_mul_abs_sub_le {lam : ℝ} (hlam : 0 < lam) :
    ∑' k : ℕ, poissonProb lam k * |(k : ℝ) - lam| ≤ Real.sqrt lam := by
  have h0 : HasSum (fun k : ℕ ↦ poissonProb lam k) 1 := by
    simpa [poissonProb_eq hlam.le, Real.coe_toNNReal lam hlam.le] using
      TauCeti.Probability.hasSum_pow_poissonMeasure lam.toNNReal 1
  have h1 : HasSum (fun k : ℕ ↦ poissonProb lam k * (k : ℝ)) lam := by
    simpa [poissonProb_eq hlam.le, Real.coe_toNNReal lam hlam.le, Nat.descFactorial_one] using
      TauCeti.Probability.hasSum_descFactorial_poissonMeasure lam.toNNReal 1
  have h2 : HasSum (fun k : ℕ ↦ poissonProb lam k * (k.descFactorial 2 : ℝ)) (lam ^ 2) := by
    simpa [poissonProb_eq hlam.le, Real.coe_toNNReal lam hlam.le] using
      TauCeti.Probability.hasSum_descFactorial_poissonMeasure lam.toNNReal 2
  have hvar : HasSum (fun k : ℕ ↦ poissonProb lam k * ((k : ℝ) - lam) ^ 2) lam := by
    have heq : (fun k : ℕ ↦ poissonProb lam k * ((k : ℝ) - lam) ^ 2) =
        fun k : ℕ ↦ poissonProb lam k * (k.descFactorial 2 : ℝ) +
          (1 - 2 * lam) * (poissonProb lam k * (k : ℝ)) + lam ^ 2 * poissonProb lam k := by
      ext k
      have hdf : (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        cases k with
        | zero => simp
        | succ m => rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring
      rw [hdf]; ring
    rw [heq]; convert (h2.add (h1.mul_left (1 - 2 * lam))).add (h0.mul_left (lam ^ 2)) using 1; ring
  set s := Real.sqrt lam
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlam
  have hupper : HasSum (fun k : ℕ ↦
      (1 / (2 * s)) * (poissonProb lam k * ((k : ℝ) - lam) ^ 2) +
        (s / 2) * poissonProb lam k) s := by
    convert (hvar.mul_left (1 / (2 * s))).add (h0.mul_left (s / 2)) using 1
    rw [← Real.sq_sqrt hlam.le]; field_simp [hs_pos.ne']; ring
  have hle : ∀ k : ℕ, poissonProb lam k * |(k : ℝ) - lam| ≤
      (1 / (2 * s)) * (poissonProb lam k * ((k : ℝ) - lam) ^ 2) +
        (s / 2) * poissonProb lam k := fun k ↦ by
    have hp_nn : 0 ≤ poissonProb lam k := by rw [poissonProb_eq hlam.le]; positivity
    have hamgm : |(k : ℝ) - lam| ≤ ((k : ℝ) - lam) ^ 2 / (2 * s) + s / 2 := by
      have hsq : 0 ≤ (|(k : ℝ) - lam| - s) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at hsq
      have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * s)).mpr (by linarith :
        2 * s * |(k : ℝ) - lam| ≤ ((k : ℝ) - lam) ^ 2 + s ^ 2)
      have hrw : (((k : ℝ) - lam) ^ 2 + s ^ 2) / (2 * s) =
          ((k : ℝ) - lam) ^ 2 / (2 * s) + s / 2 := by field_simp [hs_pos.ne']
      linarith
    linarith [mul_le_mul_of_nonneg_left hamgm hp_nn,
      show poissonProb lam k * (((k : ℝ) - lam) ^ 2 / (2 * s) + s / 2) =
        (1 / (2 * s)) * (poissonProb lam k * ((k : ℝ) - lam) ^ 2) +
          (s / 2) * poissonProb lam k by ring]
  rw [← hupper.tsum_eq]
  exact (Summable.of_nonneg_of_le (fun k ↦ by rw [poissonProb_eq hlam.le]; positivity)
    hle hupper.summable).tsum_le_tsum hle hupper.summable

/-- Stirling-based lower bound for $\mathbb{P}(\mathrm{Po}(\log n) = \lfloor \log n \rfloor + i)$
with $0 \le i \le \sqrt{\log n}$ (used in the final unnumbered lower-bound displays of
Section 5). -/
theorem poissonProb_lower_near_mean :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ i : ℕ, (i : ℝ) ≤ Real.sqrt (Real.log n) →
      c / Real.sqrt (Real.log n) ≤ poissonProb (Real.log n) (Nat.floor (Real.log n) + i) := by
  refine ⟨(Real.exp 2 * Real.sqrt 2)⁻¹, by positivity, 3 ^ 4, fun n hn i hi ↦ ?_⟩
  set lam : ℝ := Real.log n
  set k : ℕ := Nat.floor lam + i
  have hlam : (4 : ℝ) ≤ lam := by simpa [lam] using nat_le_log_of_three_pow_le hn
  have hlam_pos : 0 < lam := by linarith
  have hk_lower : lam - 1 < (k : ℝ) := by
    have : (Nat.floor lam : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_right _ i
    linarith [Nat.lt_floor_add_one lam]
  have hk_upper : (k : ℝ) ≤ lam + Real.sqrt lam := by
    have : (k : ℝ) = (Nat.floor lam : ℝ) + (i : ℝ) := Nat.cast_add _ _
    linarith [Nat.floor_le hlam_pos.le]
  have hk_pos_nat : 1 ≤ k := by
    have : 3 < k := by exact_mod_cast (by linarith : (3 : ℝ) < (k : ℝ))
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt lam := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hk_le_two_lam : (k : ℝ) ≤ 2 * lam := by nlinarith [Real.sq_sqrt hlam_pos.le]
  have hfac_upper : (k.factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk_pos_nat) with ⟨m, hm⟩
    have hanti : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 1 := by
      rw [hm]; exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one, div_le_iff₀ (by positivity)] at hanti
    have hsqrt_eq : Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * (k : ℝ)) *
        ((k : ℝ) / Real.exp 1) ^ k) = Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [(by positivity : Real.sqrt 2 ≠ 0)]
    linarith
  have hlog_bound : (-1 : ℝ) ≤ ((k : ℝ) - lam) - (k : ℝ) * Real.log ((k : ℝ) / lam) := by
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hk_pos hlam_pos)) hk_pos.le
    have halg : ((k : ℝ) - lam) - (k : ℝ) * ((k : ℝ) / lam - 1) = -(((k : ℝ) - lam) ^ 2 / lam) := by
      field_simp [hlam_pos.ne']; ring
    have hdiff_sq : ((k : ℝ) - lam) ^ 2 ≤ lam := by
      have habs : |(k : ℝ) - lam| ≤ Real.sqrt lam := abs_le.mpr ⟨by linarith, by linarith⟩
      calc ((k : ℝ) - lam) ^ 2 = |(k : ℝ) - lam| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt lam) ^ 2 := sq_le_sq' (by linarith [abs_nonneg ((k : ℝ) - lam)]) habs
        _ = lam := Real.sq_sqrt hlam_pos.le
    linarith [(div_le_one hlam_pos).mpr hdiff_sq]
  have hexp_bound : Real.exp (-1) ≤ Real.exp ((k : ℝ) - lam) * (lam / (k : ℝ)) ^ k := by
    have hrw : Real.exp ((k : ℝ) - lam) * (lam / (k : ℝ)) ^ k =
        Real.exp (((k : ℝ) - lam) - (k : ℝ) * Real.log ((k : ℝ) / lam)) := by
      conv_rhs => rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (div_pos hk_pos hlam_pos),
        div_eq_mul_inv, ← inv_pow, inv_div]
    rw [hrw]; exact Real.exp_le_exp.mpr hlog_bound
  rw [poissonProb_eq hlam_pos.le]
  have hsqrt_k : Real.sqrt k ≤ Real.sqrt 2 * Real.sqrt lam := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hk_le_two_lam
  calc (Real.exp 2 * Real.sqrt 2)⁻¹ / Real.sqrt lam
      = Real.exp (-1) / (Real.exp 1 * (Real.sqrt 2 * Real.sqrt lam)) := by
        have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [hexp2, Real.exp_neg]
        field_simp [(Real.exp_pos 1).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
          (Real.sqrt_pos.mpr hlam_pos).ne']
    _ ≤ (Real.exp ((k : ℝ) - lam) * (lam / (k : ℝ)) ^ k) / (Real.exp 1 * Real.sqrt k) :=
        div_le_div₀ (by positivity) hexp_bound (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_k (Real.exp_pos 1).le)
    _ = Real.exp (-lam) * lam ^ k / (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) := by
        have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
        rw [div_pow, div_pow, Real.exp_sub, Real.exp_neg, hexpk]
        field_simp [(by positivity : (Real.exp 1) ^ k ≠ 0), (by positivity : (k : ℝ) ^ k ≠ 0),
          (Real.exp_pos 1).ne', (Real.sqrt_pos.mpr hk_pos).ne', (Real.exp_pos lam).ne']
    _ ≤ Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))
          hfac_upper

end Papers.arxiv_2008_05778
