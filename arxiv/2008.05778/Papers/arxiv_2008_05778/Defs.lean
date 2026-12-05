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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Core Definitions for Uniform Estimates for Almost Primes over Finite Fields

This module defines the fundamental objects studied in Elboim and Gorodetsky
(`arXiv:2008.05778`):

* The finset `monicOfDegree Fq n` ($\mathcal{M}_{n,q}$) of monic polynomials of degree $n$ over a
  finite field $\mathbb{F}_q$, the type `MonicIrreducible Fq` ($\mathcal{P}_q$), and the prime
  factor multiplicity function `omegaPoly` ($\Omega(f)$).
* The probability distributions `distPermCycleCount n` ($\mu_{K,n}$) and
  `distPolyPrimeFactors Fq n` ($\mu_{\Omega,n}$) on $\mathbb{N}$, their point masses
  `probPermCycleCount n k` ($\mathbb{P}(K(\pi_n) = k)$) and `probPolyPrimeFactors Fq n k`
  ($\mathbb{P}(\Omega(f_n) = k)$), and the total variation distance `tvDistCyclePrime Fq n`.
* The Poisson point mass `poissonProb` ($\mathbb{P}(X = k)$) built on
  `ProbabilityTheory.poissonMeasure`.
* The generating functions `permGenFun` ($F(u, z)$), `polyGenFun` ($F_q(u, z)$), the Euler
  correction factor `HFunc` ($H_q(u, z)$) and its specialization `hFunc` ($h_q(x)$), and the
  domains `domainA` ($A$) and `domainB` ($B$).
* The entire function `invZGamma` ($G(z) = 1 / \Gamma(z + 1)$), the generalized binomial
  coefficient `genBinom` ($\binom{n + z - 1}{n}$), and the keyhole contour $\gamma = \gamma_1 +
  \gamma_2$ used in Proposition 2.9 and Section 3.
-/

public section

namespace Papers.arxiv_2008_05778

open scoped BigOperators Polynomial Topology
open Complex MeasureTheory Polynomial ProbabilityTheory Set

/-! ### Monic polynomials and prime factor multiplicity -/

/-- The finite set $\mathcal{M}_{n,q}$ of monic polynomials of degree $n$ over a finite field
`Fq`, constructed via their lower-degree coefficient tuples. -/
noncomputable def monicOfDegree (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) : Finset Fq[X] :=
  let _ : DecidableEq Fq := Classical.decEq Fq
  Finset.univ.image fun c : Fin n → Fq ↦
    X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

/-- Definitional unfolding of `monicOfDegree`. -/
lemma monicOfDegree_def (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    monicOfDegree Fq n =
      (let _ : DecidableEq Fq := Classical.decEq Fq
      Finset.univ.image (fun c : Fin n → Fq ↦
        X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ))) := by
  rfl

/-- Membership characterization of `monicOfDegree`: $f \in \mathcal{M}_{n,q}$ if and only if
$f$ is monic of degree $n$. -/
@[simp]
lemma mem_monicOfDegree_iff {Fq : Type*} [Field Fq] [Fintype Fq] {n : ℕ} {f : Fq[X]} :
    f ∈ monicOfDegree Fq n ↔ f.Monic ∧ f.natDegree = n := by
  classical
  rw [monicOfDegree_def, Finset.mem_image]
  constructor
  · rintro ⟨c, -, rfl⟩
    have hsum_deg : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree < n ∨ n = 0 := by
      by_cases hn : n = 0
      · exact Or.inr hn
      · left
        refine (natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨Nat.pos_of_ne_zero hn, fun i _ ↦ ?_⟩
        by_cases hci : c i = 0
        · simp [hci, Nat.pos_of_ne_zero hn]
        · calc
            (C (c i) * X ^ (i : ℕ)).natDegree ≤ (C (c i)).natDegree + (X ^ (i : ℕ)).natDegree :=
              natDegree_mul_le
            _ = (i : ℕ) := by simp
            _ < n := i.isLt
    have hdeg_lt : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree < (X ^ n : Fq[X]).degree := by
      rcases hsum_deg with hlt | rfl
      · by_cases hs : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)) = 0
        · simp [hs]
        · rw [degree_eq_natDegree hs, degree_X_pow]
          exact_mod_cast hlt
      · simp
    refine ⟨(monic_X_pow n).add_of_left hdeg_lt, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow]
  · rintro ⟨hmon, hdeg⟩
    refine ⟨fun i ↦ f.coeff i, Finset.mem_univ _, ?_⟩
    ext m
    rw [coeff_add, coeff_X_pow, ← lcoeff_apply, map_sum]
    simp_rw [lcoeff_apply, coeff_C_mul_X_pow]
    by_cases hmn : m < n
    · have hne : m ≠ n := ne_of_lt hmn
      simp only [hne, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single ⟨m, hmn⟩]
      · simp
      · intro b _ hb
        have hbn : (b : ℕ) ≠ m := fun h ↦ hb (Fin.ext h)
        simp [Ne.symm hbn]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hge : n ≤ m := Nat.le_of_not_lt hmn
      have hzero : ∑ x : Fin n, (if m = (x : ℕ) then f.coeff (x : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : m ≠ (x : ℕ) := ne_of_gt (lt_of_lt_of_le x.isLt hge)
        simp [hne]
      rw [hzero, add_zero]
      rcases eq_or_lt_of_le hge with rfl | hlt
      · simp [← hdeg, hmon.leadingCoeff]
      · have hne : m ≠ n := ne_of_gt hlt
        simp [hne, coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hlt)]

/-- The cardinality of $\mathcal{M}_{n,q}$ is $q^n$. -/
@[simp]
lemma card_monicOfDegree (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    (monicOfDegree Fq n).card = (Fintype.card Fq) ^ n := by
  classical
  rw [monicOfDegree_def, Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    funext i
    have hcoeff := congrArg (fun p : Fq[X] ↦ p.coeff (i : ℕ)) h
    simp only [coeff_add, coeff_X_pow, ne_of_lt i.isLt, ↓reduceIte, zero_add] at hcoeff
    rw [← lcoeff_apply, map_sum, ← lcoeff_apply, map_sum] at hcoeff
    simp_rw [lcoeff_apply, coeff_C_mul_X_pow] at hcoeff
    have heval : ∀ c : Fin n → Fq,
        ∑ x : Fin n, (if (i : ℕ) = (x : ℕ) then c x else 0) = c i := fun c ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        have hne : (i : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [heval c₁, heval c₂] at hcoeff
    exact hcoeff

/-- The set $\mathcal{M}_{0,q}$ consists solely of the polynomial $1$. -/
@[simp]
lemma monicOfDegree_zero (Fq : Type*) [Field Fq] [Fintype Fq] :
    monicOfDegree Fq 0 = {1} := by
  ext f
  simp only [mem_monicOfDegree_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hm, hd⟩ ↦ Polynomial.eq_one_of_monic_natDegree_zero hm hd,
    fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩

/-- The set $\mathcal{M}_{n,q}$ is always nonempty. -/
lemma monicOfDegree_nonempty (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    (monicOfDegree Fq n).Nonempty := by
  refine ⟨X ^ n, ?_⟩
  rw [mem_monicOfDegree_iff]
  exact ⟨monic_X_pow n, natDegree_X_pow n⟩

/-- The subtype $\mathcal{P}_q$ of monic irreducible polynomials over a field `Fq`. -/
abbrev MonicIrreducible (Fq : Type*) [Field Fq] : Type _ :=
  {P : Fq[X] // P.Monic ∧ Irreducible P}

/-- Every monic irreducible polynomial has degree at least $1$. -/
lemma MonicIrreducible.one_le_natDegree {Fq : Type*} [Field Fq] (P : MonicIrreducible Fq) :
    1 ≤ P.1.natDegree :=
  Nat.succ_le_of_lt P.2.2.natDegree_pos

/-- The finite set $\mathcal{P}_q \cap \mathcal{M}_{d,q}$ of monic irreducible polynomials of
degree $d$ over a finite field `Fq`, built on `Polynomial.monicIrreduciblesOfDegree`. -/
noncomputable def monicIrreduciblesFinset (Fq : Type*) [Field Fq] [Fintype Fq] (d : ℕ) :
    Finset Fq[X] :=
  (Polynomial.finite_monicIrreduciblesOfDegree Fq d).toFinset

/-- The number $\pi_q(d) = |\mathcal{P}_q \cap \mathcal{M}_{d,q}|$ of monic irreducible
polynomials of degree $d$ over `Fq`. -/
noncomputable def monicIrreducibleCount (Fq : Type*) [Field Fq] [Fintype Fq] (d : ℕ) : ℕ :=
  Nat.card (Polynomial.monicIrreduciblesOfDegree Fq d)

/-- Membership characterization for `monicIrreduciblesFinset`. -/
lemma mem_monicIrreduciblesFinset {Fq : Type*} [Field Fq] [Fintype Fq] {d : ℕ} {f : Fq[X]} :
    f ∈ monicIrreduciblesFinset Fq d ↔ f.Monic ∧ Irreducible f ∧ f.natDegree = d := by
  simp [monicIrreduciblesFinset]

/-- The cardinality of `monicIrreduciblesFinset Fq d` equals `monicIrreducibleCount Fq d`. -/
lemma card_monicIrreduciblesFinset (Fq : Type*) [Field Fq] [Fintype Fq] (d : ℕ) :
    (monicIrreduciblesFinset Fq d).card = monicIrreducibleCount Fq d := by
  rw [monicIrreduciblesFinset, monicIrreducibleCount, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (Polynomial.finite_monicIrreduciblesOfDegree Fq d)]

/-- Monic irreducible finsets of distinct degrees are disjoint. -/
lemma disjoint_monicIrreduciblesFinset {Fq : Type*} [Field Fq] [Fintype Fq] {d₁ d₂ : ℕ}
    (hne : d₁ ≠ d₂) :
    Disjoint (monicIrreduciblesFinset Fq d₁) (monicIrreduciblesFinset Fq d₂) :=
  Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne ((mem_monicIrreduciblesFinset.mp hf₁).2.2.symm.trans
      (mem_monicIrreduciblesFinset.mp hf₂).2.2)

/-- Over $\mathbb{F}_q$, there are exactly $q$ monic irreducible polynomials of degree $1$. -/
lemma monicIrreducibleCount_one (Fq : Type*) [Field Fq] [Fintype Fq] :
    monicIrreducibleCount Fq 1 = Fintype.card Fq := by
  rw [monicIrreducibleCount, Nat.card_coe_set_eq,
    Polynomial.ncard_monicIrreduciblesOfDegree_one, Nat.card_eq_fintype_card]

/-- Gauss's divisor-sum identity: $\sum_{d \mid n} d \pi_q(d) = q^n$ for all $n \ge 1$. -/
theorem sum_divisors_mul_monicIrreducibleCount (Fq : Type*) [Field Fq] [Fintype Fq]
    {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * monicIrreducibleCount Fq d = (Fintype.card Fq) ^ n := by
  classical
  set P : Fq[X] := X ^ Nat.card Fq ^ n - X
  have hq_gt : 1 < Nat.card Fq ^ n := Nat.one_lt_pow hn.ne' Finite.one_lt_card
  have hmonP : P.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq_gt)
  have hdegP : P.natDegree = Nat.card Fq ^ n := natDegree_X_pow_sub_X hq_gt
  have hsepP : P.Separable := by
    obtain ⟨p, _, k, _, hcard⟩ := FiniteField.card' Fq
    rw [show P = X ^ (p ^ (k * n)) - X by simp [P, Nat.card_eq_fintype_card, hcard, pow_mul]]
    exact galois_poly_separable p _ (dvd_pow_self p (mul_ne_zero k.ne_zero hn.ne'))
  have hsq : Squarefree P := hsepP.squarefree
  have hfin := Polynomial.Factors.finite hsq.ne_zero
  let _ : Fintype P.Factors := Fintype.ofFinite _
  have hprod_factors : P = ∏ p : P.Factors, (p : Fq[X]) :=
    eq_of_monic_of_associated hmonP
      (monic_prod_of_monic _ _ fun p _ ↦ p.monic) (Polynomial.Factors.associated_prod hsq).symm
  have hfac_eq : P = ∏ d ∈ n.divisors, ∏ f ∈ monicIrreduciblesFinset Fq d, f := by
    have hbij : ∏ d ∈ n.divisors, ∏ f ∈ monicIrreduciblesFinset Fq d, f =
        ∏ f ∈ n.divisors.biUnion (monicIrreduciblesFinset Fq), f :=
      (Finset.prod_biUnion fun _ _ _ _ hne ↦ disjoint_monicIrreduciblesFinset hne).symm
    rw [hprod_factors, hbij]
    refine Finset.prod_bij (fun (p : P.Factors) _ ↦ (p : Fq[X])) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p _
      rw [Finset.mem_biUnion]
      refine ⟨(p : Fq[X]).natDegree, Nat.mem_divisors.mpr
        ⟨p.irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr p.dvd, hn.ne'⟩, ?_⟩
      exact mem_monicIrreduciblesFinset.mpr ⟨p.monic, p.irreducible, rfl⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro f hf
      rw [Finset.mem_biUnion] at hf
      obtain ⟨d, hd, hfd⟩ := hf
      obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp hfd
      have hdvd : f ∣ P :=
        hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hdeg ▸ Nat.dvd_of_mem_divisors hd)
      exact ⟨⟨f, hirr, hmon, hdvd⟩, Finset.mem_univ _, rfl⟩
  have hdeg_eq := congrArg natDegree hfac_eq
  rw [hdegP, Nat.card_eq_fintype_card, natDegree_prod_of_monic _ _ fun d _ ↦
    monic_prod_of_monic _ _ fun f hf ↦ (mem_monicIrreduciblesFinset.mp hf).1] at hdeg_eq
  rw [hdeg_eq]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [natDegree_prod_of_monic _ _ fun f hf ↦ (mem_monicIrreduciblesFinset.mp hf).1,
    Finset.sum_congr rfl fun f hf ↦ (mem_monicIrreduciblesFinset.mp hf).2.2,
    Finset.sum_const, smul_eq_mul, mul_comm, card_monicIrreduciblesFinset]

/-- Upper bound $n \pi_q(n) \le q^n$ for all $n \ge 1$. -/
lemma mul_monicIrreducibleCount_le_card_pow (Fq : Type*) [Field Fq] [Fintype Fq]
    {n : ℕ} (hn : 0 < n) :
    n * monicIrreducibleCount Fq n ≤ (Fintype.card Fq) ^ n := by
  rw [← sum_divisors_mul_monicIrreducibleCount Fq hn]
  exact Finset.single_le_sum (f := fun d ↦ d * monicIrreducibleCount Fq d)
    (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

/-- The number $\Omega(f)$ of monic irreducible factors dividing $f \in \mathbb{F}_q[X]$,
counted with multiplicity. -/
noncomputable def omegaPoly {Fq : Type*} [Field Fq] (f : Fq[X]) : ℕ :=
  let _ : DecidableEq Fq := Classical.decEq Fq
  (UniqueFactorizationMonoid.normalizedFactors f).card

/-- Definitional unfolding of `omegaPoly`. -/
lemma omegaPoly_def {Fq : Type*} [Field Fq] (f : Fq[X]) :
    omegaPoly f =
      (let _ : DecidableEq Fq := Classical.decEq Fq
      (UniqueFactorizationMonoid.normalizedFactors f).card) := by
  rfl

/-- $\Omega(1) = 0$. -/
@[simp]
lemma omegaPoly_one {Fq : Type*} [Field Fq] : omegaPoly (1 : Fq[X]) = 0 := by
  classical
  simp [omegaPoly_def]

/-- $\Omega(f g) = \Omega(f) + \Omega(g)$ for nonzero polynomials $f, g$. -/
lemma omegaPoly_mul {Fq : Type*} [Field Fq] {f g : Fq[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    omegaPoly (f * g) = omegaPoly f + omegaPoly g := by
  classical
  simp [omegaPoly_def, UniqueFactorizationMonoid.normalizedFactors_mul hf hg]

/-- $\Omega(P) = 1$ for any irreducible polynomial $P$. -/
lemma omegaPoly_irreducible {Fq : Type*} [Field Fq] {P : Fq[X]} (hP : Irreducible P) :
    omegaPoly P = 1 := by
  classical
  simp [omegaPoly_def, UniqueFactorizationMonoid.normalizedFactors_irreducible hP]

/-- For a monic polynomial $f$, $\Omega(f) \le \deg(f)$. -/
lemma omegaPoly_le_natDegree {Fq : Type*} [Field Fq] {f : Fq[X]} (hf : f.Monic) :
    omegaPoly f ≤ f.natDegree := by
  let _ : DecidableEq Fq := Classical.decEq Fq
  have hf0 : f ≠ 0 := hf.ne_zero
  rcases UniqueFactorizationMonoid.prod_normalizedFactors hf0 with ⟨u, hu⟩
  rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨c, hc, hcu⟩
  have hdeg_eq : (UniqueFactorizationMonoid.normalizedFactors f).prod.natDegree = f.natDegree := by
    conv_rhs => rw [← hu, ← hcu]
    exact (natDegree_mul_C hc.ne_zero).symm
  have hdeg : (UniqueFactorizationMonoid.normalizedFactors f).prod.natDegree =
      ((UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree).sum :=
    Polynomial.natDegree_multiset_prod _ fun h0 ↦
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0 h0).ne_zero rfl
  rw [hdeg_eq] at hdeg
  rw [omegaPoly_def, hdeg]
  change (UniqueFactorizationMonoid.normalizedFactors f).card ≤ _
  have hle : ∀ g ∈ UniqueFactorizationMonoid.normalizedFactors f, 1 ≤ g.natDegree := fun g hg ↦
    Nat.succ_le_of_lt
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).natDegree_pos
  generalize UniqueFactorizationMonoid.normalizedFactors f = s at hle ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha : 1 ≤ a.natDegree := hle a (Multiset.mem_cons_self a s)
    have hs : s.card ≤ (s.map Polynomial.natDegree).sum :=
      ih fun g hg ↦ hle g (Multiset.mem_cons_of_mem hg)
    omega

/-- A monic polynomial $f$ of positive degree has $\Omega(f) \ge 1$. -/
lemma one_le_omegaPoly {Fq : Type*} [Field Fq] {f : Fq[X]} (hf : f.Monic)
    (hdeg : 1 ≤ f.natDegree) : 1 ≤ omegaPoly f := by
  classical
  by_contra h
  have h0 : omegaPoly f = 0 := by omega
  rw [omegaPoly_def, Multiset.card_eq_zero] at h0
  have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
  rw [h0, Multiset.prod_zero] at hprod
  have hunit : IsUnit f := associated_one_iff_isUnit.mp hprod.symm
  have hdeg0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  omega

/-! ### Probability measures and total variation distance -/

/-- The distribution $\mu_{K,n}$ of the cycle count $K(\pi_n)$ on $\mathbb{N}$, defined as the
pushforward of the uniform measure on $S_n = \mathrm{Perm}(\mathrm{Fin}\, n)$. -/
noncomputable def distPermCycleCount (n : ℕ) : Measure ℕ :=
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map TauCeti.orbitCount

/-- Definitional unfolding of `distPermCycleCount`. -/
lemma distPermCycleCount_def (n : ℕ) :
    distPermCycleCount n =
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
        TauCeti.orbitCount) := by
  rfl

/-- The point mass $\mathbb{P}(K(\pi_n) = k)$. -/
noncomputable def probPermCycleCount (n k : ℕ) : ℝ :=
  (distPermCycleCount n).real {k}

/-- Definitional unfolding of `probPermCycleCount`. -/
lemma probPermCycleCount_def (n k : ℕ) :
    probPermCycleCount n k = (distPermCycleCount n).real {k} := by
  rfl

/-- Combinatorial formula for $\mathbb{P}(K(\pi_n) = k)$. -/
lemma probPermCycleCount_eq_card_div_factorial (n k : ℕ) :
    probPermCycleCount n k =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ TauCeti.orbitCount σ = k).card : ℝ) /
        (n.factorial : ℝ) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have hmeas : Measurable (TauCeti.orbitCount (α := Fin n)) := fun _ _ ↦ trivial
  rw [probPermCycleCount_def, distPermCycleCount_def, Measure.real_def,
    Measure.map_apply hmeas (measurableSet_singleton k),
    ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply (by trivial : MeasurableSet _)]
  have huniv : (Set.univ : Set (Equiv.Perm (Fin n))) =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))) :=
    Finset.coe_univ.symm
  have hinter : ((Set.univ : Set (Equiv.Perm (Fin n))) ∩ TauCeti.orbitCount ⁻¹' {k}) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ TauCeti.orbitCount σ = k :
        Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))) := by
    ext σ
    simp
  rw [hinter, huniv, Measure.count_apply_finset' (by trivial),
    Measure.count_apply_finset' (by trivial), Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

/-- The distribution $\mu_{\Omega,n}$ of the prime factor count $\Omega(f_n)$ on $\mathbb{N}$,
defined as the pushforward of the uniform measure on $\mathcal{M}_{n,q}$. -/
noncomputable def distPolyPrimeFactors (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) : Measure ℕ :=
  let _ : MeasurableSpace Fq[X] := ⊤
  (ProbabilityTheory.uniformOn (monicOfDegree Fq n : Set Fq[X])).map omegaPoly

/-- Definitional unfolding of `distPolyPrimeFactors`. -/
lemma distPolyPrimeFactors_def (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    distPolyPrimeFactors Fq n =
      (let _ : MeasurableSpace Fq[X] := ⊤
      (ProbabilityTheory.uniformOn (monicOfDegree Fq n : Set Fq[X])).map omegaPoly) := by
  rfl

/-- The point mass $\mathbb{P}(\Omega(f_n) = k)$. -/
noncomputable def probPolyPrimeFactors (Fq : Type*) [Field Fq] [Fintype Fq] (n k : ℕ) : ℝ :=
  (distPolyPrimeFactors Fq n).real {k}

/-- Definitional unfolding of `probPolyPrimeFactors`. -/
lemma probPolyPrimeFactors_def (Fq : Type*) [Field Fq] [Fintype Fq] (n k : ℕ) :
    probPolyPrimeFactors Fq n k = (distPolyPrimeFactors Fq n).real {k} := by
  rfl

/-- Combinatorial formula for $\mathbb{P}(\Omega(f_n) = k)$. -/
lemma probPolyPrimeFactors_eq_card_div_pow (Fq : Type*) [Field Fq] [Fintype Fq] (n k : ℕ) :
    probPolyPrimeFactors Fq n k =
      (((monicOfDegree Fq n).filter fun f ↦ omegaPoly f = k).card : ℝ) /
        ((Fintype.card Fq : ℝ) ^ n) := by
  classical
  let _ : MeasurableSpace Fq[X] := ⊤
  have _ : MeasurableSingletonClass Fq[X] := ⟨fun _ ↦ trivial⟩
  have hmeas : Measurable (omegaPoly (Fq := Fq)) := fun _ _ ↦ trivial
  rw [probPolyPrimeFactors_def, distPolyPrimeFactors_def, Measure.real_def,
    Measure.map_apply hmeas (measurableSet_singleton k),
    ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply (by trivial : MeasurableSet _)]
  have hinter : ((monicOfDegree Fq n : Set Fq[X]) ∩ omegaPoly ⁻¹' {k}) =
      (((monicOfDegree Fq n).filter fun f ↦ omegaPoly f = k : Finset Fq[X]) : Set Fq[X]) := by
    ext f
    simp [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hinter, Measure.count_apply_finset' (by trivial), Measure.count_apply_finset' (by trivial),
    card_monicOfDegree, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.cast_pow, inv_mul_eq_div]

/-- `distPermCycleCount n` is a probability measure. -/
lemma isProbabilityMeasure_distPermCycleCount (n : ℕ) :
    IsProbabilityMeasure (distPermCycleCount n) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (ProbabilityTheory.uniformOn
      (Set.univ : Set (Equiv.Perm (Fin n)))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hmeas : Measurable (TauCeti.orbitCount (α := Fin n)) := fun _ _ ↦ trivial
  rw [distPermCycleCount_def]
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- `distPolyPrimeFactors Fq n` is a probability measure. -/
lemma isProbabilityMeasure_distPolyPrimeFactors (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    IsProbabilityMeasure (distPolyPrimeFactors Fq n) := by
  let _ : MeasurableSpace Fq[X] := ⊤
  have _ : MeasurableSingletonClass Fq[X] := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (ProbabilityTheory.uniformOn (monicOfDegree Fq n : Set Fq[X])) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (monicOfDegree Fq n).finite_toSet
      (monicOfDegree_nonempty Fq n).to_set
  have hmeas : Measurable (omegaPoly (Fq := Fq)) := fun _ _ ↦ trivial
  rw [distPolyPrimeFactors_def]
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Nonnegativity of `probPermCycleCount`. -/
lemma probPermCycleCount_nonneg (n k : ℕ) : 0 ≤ probPermCycleCount n k := by
  rw [probPermCycleCount_def]
  exact measureReal_nonneg

/-- Nonnegativity of `probPolyPrimeFactors`. -/
lemma probPolyPrimeFactors_nonneg (Fq : Type*) [Field Fq] [Fintype Fq] (n k : ℕ) :
    0 ≤ probPolyPrimeFactors Fq n k := by
  rw [probPolyPrimeFactors_def]
  exact measureReal_nonneg

/-- For $n \ge 1$, $\mathbb{P}(K(\pi_n) = k) = 0$ if $k = 0$ or $k > n$. -/
lemma probPermCycleCount_eq_zero_of_not_mem_Icc {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ∉ Finset.Icc 1 n) : probPermCycleCount n k = 0 := by
  rw [probPermCycleCount_eq_card_div_factorial]
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfilt :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ TauCeti.orbitCount σ = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro σ _ heq
    apply hk
    rw [Finset.mem_Icc, ← heq]
    exact ⟨σ.orbitCount_pos, by simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
      σ.orbitCount_le_card⟩
  simp [hfilt]

/-- For $n \ge 1$, $\mathbb{P}(\Omega(f_n) = k) = 0$ if $k = 0$ or $k > n$. -/
lemma probPolyPrimeFactors_eq_zero_of_not_mem_Icc {Fq : Type*} [Field Fq] [Fintype Fq]
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ∉ Finset.Icc 1 n) : probPolyPrimeFactors Fq n k = 0 := by
  classical
  rw [probPolyPrimeFactors_eq_card_div_pow]
  have hfilt : ((monicOfDegree Fq n).filter fun f ↦ omegaPoly f = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro f hf heq
    rw [mem_monicOfDegree_iff] at hf
    apply hk
    rw [Finset.mem_Icc, ← heq]
    exact ⟨one_le_omegaPoly hf.1 (hf.2.symm ▸ hn), hf.2 ▸ omegaPoly_le_natDegree hf.1⟩
  simp [hfilt]

/-- Total variation distance
$d_{\mathrm{TV}}(\mu_{K,n}, \mu_{\Omega,n}) := \frac{1}{2} \sum_{k=1}^n
|\mathbb{P}(K(\pi_n)=k) - \mathbb{P}(\Omega(f_n)=k)|$. -/
noncomputable def tvDistCyclePrime (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, |probPermCycleCount n k - probPolyPrimeFactors Fq n k|

/-- Definitional unfolding of `tvDistCyclePrime`. -/
lemma tvDistCyclePrime_def (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    tvDistCyclePrime Fq n =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        |probPermCycleCount n k - probPolyPrimeFactors Fq n k| := by
  rfl

/-- Bridge to Mathlib's canonical `MeasureTheory.tvDist`: for $n \ge 1$, `tvDistCyclePrime Fq n`
equals half of `MeasureTheory.tvDist (distPermCycleCount n) (distPolyPrimeFactors Fq n)`. -/
theorem tvDistCyclePrime_eq_half_tvDist (Fq : Type*) [Field Fq] [Fintype Fq]
    {n : ℕ} (hn : 1 ≤ n) :
    tvDistCyclePrime Fq n =
      (1 / 2 : ℝ) * MeasureTheory.tvDist (distPermCycleCount n) (distPolyPrimeFactors Fq n) := by
  classical
  have _ : IsProbabilityMeasure (distPermCycleCount n) :=
    isProbabilityMeasure_distPermCycleCount n
  have _ : IsProbabilityMeasure (distPolyPrimeFactors Fq n) :=
    isProbabilityMeasure_distPolyPrimeFactors Fq n
  rw [tvDistCyclePrime_def]
  congr 1
  set μ := distPermCycleCount n
  set ν := distPolyPrimeFactors Fq n
  set s : Set ℕ := {k | ν {k} ≤ μ {k}}
  have hHahn : MeasureTheory.IsHahnDecomposition ν μ s := by
    refine ⟨MeasurableSet.of_discrete, ?_, ?_⟩
    · intro t
      rw [Measure.restrict_apply MeasurableSet.of_discrete,
        Measure.restrict_apply MeasurableSet.of_discrete]
      rw [← Measure.sum_smul_dirac ν, ← Measure.sum_smul_dirac μ]
      simp only [Measure.sum_apply _ MeasurableSet.of_discrete, smul_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
      refine tsum_le_tsum fun k ↦ ?_
      by_cases hkt : k ∈ t ∩ s
      · simp only [Set.indicator_of_mem hkt, Pi.one_apply, mul_one]
        exact hkt.2
      · simp [Set.indicator_of_notMem hkt]
    · intro t
      rw [Measure.restrict_apply MeasurableSet.of_discrete,
        Measure.restrict_apply MeasurableSet.of_discrete]
      rw [← Measure.sum_smul_dirac ν, ← Measure.sum_smul_dirac μ]
      simp only [Measure.sum_apply _ MeasurableSet.of_discrete, smul_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
      refine tsum_le_tsum fun k ↦ ?_
      by_cases hkt : k ∈ t ∩ sᶜ
      · simp only [Set.indicator_of_mem hkt, Pi.one_apply, mul_one]
        exact le_of_not_ge hkt.2
      · simp [Set.indicator_of_notMem hkt]
  rw [MeasureTheory.tvDist_comm, hHahn.tvDist_eq]
  have hreal_sum : ∀ (ρ : Measure ℕ) [IsFiniteMeasure ρ]
      (hsupp : ∀ k ∉ Finset.Icc 1 n, ρ.real {k} = 0) (A : Set ℕ),
      ρ.real A = ∑ k ∈ Finset.Icc 1 n, if k ∈ A then ρ.real {k} else 0 := by
    intro ρ _ hsupp A
    have hA : ρ A = ∑' k : ℕ, if k ∈ A then ρ {k} else 0 := by
      conv_lhs => rw [← Measure.sum_smul_dirac ρ]
      simp only [Measure.sum_apply _ MeasurableSet.of_discrete, smul_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
      congr 1; ext k; by_cases hk : k ∈ A <;> simp [hk]
    have hfin : ∑' k : ℕ, (if k ∈ A then ρ {k} else 0) =
        ∑ k ∈ Finset.Icc 1 n, if k ∈ A then ρ {k} else 0 := by
      refine tsum_eq_sum fun k hk ↦ ?_
      split_ifs
      · have h0 : ρ.real {k} = 0 := hsupp k hk
        rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top ρ {k})
      · rfl
    rw [Measure.real_def, hA, hfin, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [Measure.real_def]
    · intro k _; split_ifs <;> [exact measure_ne_top ρ {k}; exact ENNReal.zero_ne_top]
  have hμsupp : ∀ k ∉ Finset.Icc 1 n, μ.real {k} = 0 := fun k hk ↦
    probPermCycleCount_eq_zero_of_not_mem_Icc hn hk
  have hνsupp : ∀ k ∉ Finset.Icc 1 n, ν.real {k} = 0 := fun k hk ↦
    probPolyPrimeFactors_eq_zero_of_not_mem_Icc hn hk
  rw [hreal_sum μ hμsupp s, hreal_sum ν hνsupp s, hreal_sum ν hνsupp sᶜ, hreal_sum μ hμsupp sᶜ]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probPermCycleCount_def, probPolyPrimeFactors_def]
  by_cases hks : k ∈ s
  · have hle : ν.real {k} ≤ μ.real {k} :=
      ENNReal.toReal_mono (measure_ne_top μ {k}) hks
    simp only [hks, ↓reduceIte, Set.mem_compl_iff, not_true_eq_false, sub_self, add_zero]
    exact abs_of_nonneg (sub_nonneg.mpr hle)
  · have hlt : μ.real {k} ≤ ν.real {k} :=
      ENNReal.toReal_mono (measure_ne_top ν {k}) (le_of_not_ge hks)
    simp only [hks, ↓reduceIte, Set.mem_compl_iff, not_false_eq_true, sub_self, zero_add]
    rw [abs_of_nonpos (sub_nonpos.mpr hlt), neg_sub]

/-! ### Poisson distribution point mass -/

/-- The Poisson probability $\mathbb{P}(X = k) = e^{-\lambda} \lambda^k / k!$ for a Poisson
random variable $X \sim \mathrm{Po}(\lambda)$ with parameter $\lambda \ge 0$. -/
noncomputable def poissonProb (lam : ℝ) (k : ℕ) : ℝ :=
  (ProbabilityTheory.poissonMeasure lam.toNNReal).real {k}

/-- Definitional unfolding of `poissonProb`. -/
lemma poissonProb_def (lam : ℝ) (k : ℕ) :
    poissonProb lam k = (ProbabilityTheory.poissonMeasure lam.toNNReal).real {k} := by
  rfl

/-- Explicit formula for `poissonProb` when $\lambda \ge 0$. -/
lemma poissonProb_eq {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    poissonProb lam k = Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) := by
  rw [poissonProb_def, ProbabilityTheory.poissonMeasure_real_singleton,
    Real.coe_toNNReal lam hlam]

/-- Explicit formula for `poissonProb (Real.log n) k` when $n \ge 1$. -/
lemma poissonProb_log_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    poissonProb (Real.log n) k = (Real.log n) ^ k / ((n : ℝ) * (k.factorial : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [poissonProb_eq hlog, Real.exp_neg, Real.exp_log hn_pos]
  ring

/-! ### Generating functions and the Euler product $H_q(u, z)$ -/

/-- The local Euler factor $h_P(u, z) = \frac{(1 - (u/q)^{\deg P})^z}{1 - z(u/q)^{\deg P}}$
for a monic irreducible polynomial $P \in \mathcal{P}_q$. -/
noncomputable def hFactor (Fq : Type*) [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) (u z : ℂ) : ℂ :=
  Complex.exp (z * Complex.log (1 - (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree)) /
    (1 - z * (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree)

/-- Definitional unfolding of `hFactor`. -/
lemma hFactor_def (Fq : Type*) [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) (u z : ℂ) :
    hFactor Fq P u z =
      Complex.exp (z * Complex.log (1 - (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree)) /
        (1 - z * (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree) := by
  rfl

/-- The logarithmic local factor
$g_P(u, z) = z \log(1 - (u/q)^{\deg P}) - \log(1 - z(u/q)^{\deg P})$, satisfying
$\exp(g_P(u, z)) = h_P(u, z)$ on $B$. -/
noncomputable def logHFactor (Fq : Type*) [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) (u z : ℂ) : ℂ :=
  z * Complex.log (1 - (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree) -
    Complex.log (1 - z * (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree)

/-- Definitional unfolding of `logHFactor`. -/
lemma logHFactor_def (Fq : Type*) [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) (u z : ℂ) :
    logHFactor Fq P u z =
      z * Complex.log (1 - (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree) -
        Complex.log (1 - z * (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree) := by
  rfl

/-- The infinite product $H_q(u, z) := \prod_{P \in \mathcal{P}_q} h_P(u, z)$. -/
noncomputable def HFunc (Fq : Type*) [Field Fq] [Fintype Fq] (u z : ℂ) : ℂ :=
  ∏' P : MonicIrreducible Fq, hFactor Fq P u z

/-- Definitional unfolding of `HFunc`. -/
lemma HFunc_def (Fq : Type*) [Field Fq] [Fintype Fq] (u z : ℂ) :
    HFunc Fq u z = ∏' P : MonicIrreducible Fq, hFactor Fq P u z := by
  rfl

/-- The real Euler product
$h_q(x) := \prod_{P \in \mathcal{P}_q} (1 - x / |P|)^{-1} (1 - 1 / |P|)^x$. -/
noncomputable def hFunc (Fq : Type*) [Field Fq] [Fintype Fq] (x : ℝ) : ℝ :=
  ∏' P : MonicIrreducible Fq,
    (1 - x / ((Fintype.card Fq : ℝ) ^ P.1.natDegree))⁻¹ *
      (1 - 1 / ((Fintype.card Fq : ℝ) ^ P.1.natDegree)) ^ x

/-- Definitional unfolding of `hFunc`. -/
lemma hFunc_def (Fq : Type*) [Field Fq] [Fintype Fq] (x : ℝ) :
    hFunc Fq x =
      ∏' P : MonicIrreducible Fq,
        (1 - x / ((Fintype.card Fq : ℝ) ^ P.1.natDegree))⁻¹ *
          (1 - 1 / ((Fintype.card Fq : ℝ) ^ P.1.natDegree)) ^ x := by
  rfl

/-- $h_q(0) = 1$. -/
@[simp]
lemma hFunc_zero (Fq : Type*) [Field Fq] [Fintype Fq] : hFunc Fq 0 = 1 := by
  simp [hFunc_def]

/-- $h_q(1) = 1$. -/
@[simp]
lemma hFunc_one (Fq : Type*) [Field Fq] [Fintype Fq] : hFunc Fq 1 = 1 := by
  rw [hFunc_def]
  have h1 : ∀ P : MonicIrreducible Fq,
      (1 - 1 / ((Fintype.card Fq : ℝ) ^ P.1.natDegree))⁻¹ *
        (1 - 1 / ((Fintype.card Fq : ℝ) ^ P.1.natDegree)) ^ (1 : ℝ) = 1 := by
    intro P
    have hq : (2 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
    have hpow : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ P.1.natDegree :=
      le_trans hq (le_self_pow₀ (by linarith) (Nat.pos_iff_ne_zero.mp P.one_le_natDegree))
    have hne : (1 - 1 / ((Fintype.card Fq : ℝ) ^ P.1.natDegree)) ≠ 0 := by
      have hlt : 1 / ((Fintype.card Fq : ℝ) ^ P.1.natDegree) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    rw [Real.rpow_one, inv_mul_cancel₀ hne]
  simp_rw [h1]
  exact tprod_one

/-- The bidisc $A = \{(u, z) \in \mathbb{C}^2 : |u| < 1, |z| < 1\}$. -/
def domainA : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

/-- Membership in `domainA`. -/
@[simp]
lemma mem_domainA_iff {p : ℂ × ℂ} : p ∈ domainA ↔ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 := by
  rfl

/-- The convergence domain $B = \{(u, z) \in \mathbb{C}^2 : |u| < \sqrt{q}, |u z| < q\}$. -/
def domainB (Fq : Type*) [Fintype Fq] : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < Real.sqrt (Fintype.card Fq) ∧ ‖p.1 * p.2‖ < (Fintype.card Fq : ℝ)}

/-- Membership in `domainB`. -/
@[simp]
lemma mem_domainB_iff {Fq : Type*} [Fintype Fq] {p : ℂ × ℂ} :
    p ∈ domainB Fq ↔
      ‖p.1‖ < Real.sqrt (Fintype.card Fq) ∧ ‖p.1 * p.2‖ < (Fintype.card Fq : ℝ) := by
  rfl

/-- The bivariate generating function $F(u, z) = \sum_{n, k \ge 0} \mathbb{P}(K(\pi_n)=k) u^n z^k$
of cycle counts in random permutations. -/
noncomputable def permGenFun (u z : ℂ) : ℂ :=
  ∑' n : ℕ, ∑' k : ℕ, (probPermCycleCount n k : ℂ) * u ^ n * z ^ k

/-- Definitional unfolding of `permGenFun`. -/
lemma permGenFun_def (u z : ℂ) :
    permGenFun u z = ∑' n : ℕ, ∑' k : ℕ, (probPermCycleCount n k : ℂ) * u ^ n * z ^ k := by
  rfl

/-- The bivariate generating function
$F_q(u, z) = \sum_{n, k \ge 0} \mathbb{P}(\Omega(f_n)=k) u^n z^k$ of prime factor counts in
random monic polynomials over $\mathbb{F}_q$. -/
noncomputable def polyGenFun (Fq : Type*) [Field Fq] [Fintype Fq] (u z : ℂ) : ℂ :=
  ∑' n : ℕ, ∑' k : ℕ, (probPolyPrimeFactors Fq n k : ℂ) * u ^ n * z ^ k

/-- Definitional unfolding of `polyGenFun`. -/
lemma polyGenFun_def (Fq : Type*) [Field Fq] [Fintype Fq] (u z : ℂ) :
    polyGenFun Fq u z =
      ∑' n : ℕ, ∑' k : ℕ, (probPolyPrimeFactors Fq n k : ℂ) * u ^ n * z ^ k := by
  rfl

/-! ### Gamma reciprocal and generalized binomial coefficients -/

/-- The entire function $G(z) = 1 / \Gamma(z + 1)$, which equals $1 / (z \Gamma(z))$ for
$z \neq 0$ and satisfies $G(0) = 1$. -/
noncomputable def invZGamma (z : ℂ) : ℂ :=
  (Complex.Gamma (z + 1))⁻¹

/-- Definitional unfolding of `invZGamma`. -/
lemma invZGamma_def (z : ℂ) : invZGamma z = (Complex.Gamma (z + 1))⁻¹ := by
  rfl

/-- For $z \neq 0$, `invZGamma z = (z * Complex.Gamma z)⁻¹`. -/
lemma invZGamma_eq_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    invZGamma z = (z * Complex.Gamma z)⁻¹ := by
  rw [invZGamma_def, Complex.Gamma_add_one z hz]

/-- `invZGamma 0 = 1`. -/
@[simp]
lemma invZGamma_zero : invZGamma 0 = 1 := by
  simp [invZGamma_def]

/-- The generalized binomial coefficient
$\binom{n + z - 1}{n} = \frac{z(z + 1)\cdots(z + n - 1)}{n!}$. -/
noncomputable def genBinom (n : ℕ) (z : ℂ) : ℂ :=
  (ascPochhammer ℂ n).eval z / (n.factorial : ℂ)

/-- Definitional unfolding of `genBinom`. -/
lemma genBinom_def (n : ℕ) (z : ℂ) :
    genBinom n z = (ascPochhammer ℂ n).eval z / (n.factorial : ℂ) := by
  rfl

/-- Product representation of `genBinom`. -/
lemma genBinom_eq_prod (n : ℕ) (z : ℂ) :
    genBinom n z = (∏ j ∈ Finset.range n, (z + (j : ℂ))) / (n.factorial : ℂ) := by
  rw [genBinom_def]
  congr 1
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- `genBinom 0 z = 1`. -/
@[simp]
lemma genBinom_zero (z : ℂ) : genBinom 0 z = 1 := by
  simp [genBinom_def]

/-! ### Keyhole contour $\gamma = \gamma_1 + \gamma_2$ (Proposition 2.9 & Section 3) -/

/-- The outer radius $R = 1 + 1/\sqrt{n}$ of the keyhole contour $\gamma$. -/
noncomputable def contourR (n : ℕ) : ℝ :=
  1 + 1 / Real.sqrt n

/-- Definitional unfolding of `contourR`. -/
lemma contourR_def (n : ℕ) : contourR n = 1 + 1 / Real.sqrt n := by
  rfl

/-- The opening angle $\theta_1 \in (0, \pi/2)$ satisfying $R \sin(\theta_1) = 1/n$. -/
noncomputable def contourTheta1 (n : ℕ) : ℝ :=
  Real.arcsin (1 / ((n : ℝ) * contourR n))

/-- Definitional unfolding of `contourTheta1`. -/
lemma contourTheta1_def (n : ℕ) :
    contourTheta1 n = Real.arcsin (1 / ((n : ℝ) * contourR n)) := by
  rfl

/-- The lower horizontal segment $\gamma_1'(t) = -i/n - t$ for $t \in [-R \cos \theta_1, -1]$. -/
noncomputable def gamma1Seg1 (n : ℕ) (t : ℝ) : ℂ :=
  -(Complex.I / (n : ℂ)) - (t : ℂ)

/-- Definitional unfolding of `gamma1Seg1`. -/
lemma gamma1Seg1_def (n : ℕ) (t : ℝ) :
    gamma1Seg1 n t = -(Complex.I / (n : ℂ)) - (t : ℂ) := by
  rfl

/-- The inner semicircle $\gamma_1''(\theta) = 1 + e^{i(2\pi - \theta)}/n$ for
$\theta \in [\pi/2, 3\pi/2]$. -/
noncomputable def gamma1Arc (n : ℕ) (θ : ℝ) : ℂ :=
  1 + Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ)

/-- Definitional unfolding of `gamma1Arc`. -/
lemma gamma1Arc_def (n : ℕ) (θ : ℝ) :
    gamma1Arc n θ =
      1 + Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ) := by
  rfl

/-- The upper horizontal segment $\gamma_1'''(t) = i/n + t$ for $t \in [1, R \cos \theta_1]$. -/
noncomputable def gamma1Seg2 (n : ℕ) (t : ℝ) : ℂ :=
  Complex.I / (n : ℂ) + (t : ℂ)

/-- Definitional unfolding of `gamma1Seg2`. -/
lemma gamma1Seg2_def (n : ℕ) (t : ℝ) :
    gamma1Seg2 n t = Complex.I / (n : ℂ) + (t : ℂ) := by
  rfl

/-- The outer circular arc $\gamma_2(\theta) = R e^{i\theta}$ for
$\theta \in [\theta_1, 2\pi - \theta_1]$. -/
noncomputable def gamma2Arc (n : ℕ) (θ : ℝ) : ℂ :=
  (contourR n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- Definitional unfolding of `gamma2Arc`. -/
lemma gamma2Arc_def (n : ℕ) (θ : ℝ) :
    gamma2Arc n θ = (contourR n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

/-- The complex contour integral $\int_{\gamma_1} f(u)\, du$ along $\gamma_1 = \gamma_1' +
\gamma_1'' + \gamma_1'''$. -/
noncomputable def gamma1Integral (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  (∫ t in (-(contourR n * Real.cos (contourTheta1 n)))..(-1 : ℝ),
      (-1 : ℂ) * f (gamma1Seg1 n t)) +
  (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
      (-Complex.I * Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ)) *
        f (gamma1Arc n θ)) +
  (∫ t in (1 : ℝ)..(contourR n * Real.cos (contourTheta1 n)), f (gamma1Seg2 n t))

/-- Definitional unfolding of `gamma1Integral`. -/
lemma gamma1Integral_def (n : ℕ) (f : ℂ → ℂ) :
    gamma1Integral n f =
      (∫ t in (-(contourR n * Real.cos (contourTheta1 n)))..(-1 : ℝ),
          (-1 : ℂ) * f (gamma1Seg1 n t)) +
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          (-Complex.I * Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ)) *
            f (gamma1Arc n θ)) +
      (∫ t in (1 : ℝ)..(contourR n * Real.cos (contourTheta1 n)), f (gamma1Seg2 n t)) := by
  rfl

/-- The complex contour integral $\int_{\gamma_2} f(u)\, du$ along the outer circular arc
$\gamma_2$. -/
noncomputable def gamma2Integral (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∫ θ in (contourTheta1 n)..(2 * Real.pi - contourTheta1 n),
    (Complex.I * gamma2Arc n θ) * f (gamma2Arc n θ)

/-- Definitional unfolding of `gamma2Integral`. -/
lemma gamma2Integral_def (n : ℕ) (f : ℂ → ℂ) :
    gamma2Integral n f =
      ∫ θ in (contourTheta1 n)..(2 * Real.pi - contourTheta1 n),
        (Complex.I * gamma2Arc n θ) * f (gamma2Arc n θ) := by
  rfl

/-- The complex contour integral $\int_{\gamma} f(u)\, du = \int_{\gamma_1} f(u)\, du +
\int_{\gamma_2} f(u)\, du$ along the closed keyhole contour $\gamma = \gamma_1 + \gamma_2$. -/
noncomputable def keyholeIntegral (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  gamma1Integral n f + gamma2Integral n f

/-- Definitional unfolding of `keyholeIntegral`. -/
lemma keyholeIntegral_def (n : ℕ) (f : ℂ → ℂ) :
    keyholeIntegral n f = gamma1Integral n f + gamma2Integral n f := by
  rfl

/-- The arc-length integral $\int_{\gamma_1} g(u)\, |du|$. -/
noncomputable def gamma1ArcIntegral (n : ℕ) (g : ℂ → ℝ) : ℝ :=
  (∫ t in (-(contourR n * Real.cos (contourTheta1 n)))..(-1 : ℝ), g (gamma1Seg1 n t)) +
  (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), (1 / (n : ℝ)) * g (gamma1Arc n θ)) +
  (∫ t in (1 : ℝ)..(contourR n * Real.cos (contourTheta1 n)), g (gamma1Seg2 n t))

/-- Definitional unfolding of `gamma1ArcIntegral`. -/
lemma gamma1ArcIntegral_def (n : ℕ) (g : ℂ → ℝ) :
    gamma1ArcIntegral n g =
      (∫ t in (-(contourR n * Real.cos (contourTheta1 n)))..(-1 : ℝ), g (gamma1Seg1 n t)) +
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), (1 / (n : ℝ)) * g (gamma1Arc n θ)) +
      (∫ t in (1 : ℝ)..(contourR n * Real.cos (contourTheta1 n)), g (gamma1Seg2 n t)) := by
  rfl

/-- The arc-length integral $\int_{\gamma_2} g(u)\, |du|$. -/
noncomputable def gamma2ArcIntegral (n : ℕ) (g : ℂ → ℝ) : ℝ :=
  ∫ θ in (contourTheta1 n)..(2 * Real.pi - contourTheta1 n),
    contourR n * g (gamma2Arc n θ)

/-- Definitional unfolding of `gamma2ArcIntegral`. -/
lemma gamma2ArcIntegral_def (n : ℕ) (g : ℂ → ℝ) :
    gamma2ArcIntegral n g =
      ∫ θ in (contourTheta1 n)..(2 * Real.pi - contourTheta1 n),
        contourR n * g (gamma2Arc n θ) := by
  rfl

/-- The arc-length integral $\int_{\gamma} g(u)\, |du| = \int_{\gamma_1} g(u)\, |du| +
\int_{\gamma_2} g(u)\, |du|$. -/
noncomputable def keyholeArcIntegral (n : ℕ) (g : ℂ → ℝ) : ℝ :=
  gamma1ArcIntegral n g + gamma2ArcIntegral n g

/-- Definitional unfolding of `keyholeArcIntegral`. -/
lemma keyholeArcIntegral_def (n : ℕ) (g : ℂ → ℝ) :
    keyholeArcIntegral n g = gamma1ArcIntegral n g + gamma2ArcIntegral n g := by
  rfl

/-- The circle arc-length integral $\int_{|z| = r} g(z)\, |dz| =
\int_{-\pi}^{\pi} r \cdot g(r e^{i\theta})\, d\theta$. -/
noncomputable def circleArcIntegral (r : ℝ) (g : ℂ → ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, r * g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))

/-- Definitional unfolding of `circleArcIntegral`. -/
lemma circleArcIntegral_def (r : ℝ) (g : ℂ → ℝ) :
    circleArcIntegral r g =
      ∫ θ in (-Real.pi)..Real.pi, r * g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  rfl

end Papers.arxiv_2008_05778

end
