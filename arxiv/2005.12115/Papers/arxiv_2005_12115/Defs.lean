module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zelinsky, "Must a Primitive
   Non-Deficient Number Always Have a Small Component?", arXiv:2005.12115v5,
   https://arxiv.org/abs/2005.12115. Original paper copyright (c) 2026 Joshua Zelinsky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Non-Vacuity Witnesses (`arXiv:2005.12115v5`)

Foundational definitions for Joshua Zelinsky's *Must a Primitive Non-Deficient Number Always Have
a Small Component?* (`arXiv:2005.12115v5`, `namespace Papers.arxiv_2005_12115`):
* exact prime-power components $p^a \parallel n$ via `TauCeti.Nat.IsExactDivisor`;
* the radical inequality property $p^{a+1} < 2 R(n)$ (`SatisfiesRadicalInequality`) and
  Conjecture 1 (`TightRadicalBoundConjecture`, `TightRadicalBoundConjectureIndexed`);
* the Section 3 sets $A, B, C, C_O, C_M, D$, counting function $S(x)$, Proposition 16 predicates
  (Equations (14)–(15)), and open Conjectures 10–15, Question 17, and Conjecture 18;
* non-vacuity and non-tautology checks on concrete integers ($6, 2, 105, 945$).

## Main declarations

- `Papers.arxiv_2005_12115.isExactComponent`,
  `Papers.arxiv_2005_12115.SatisfiesRadicalInequality`,
  `Papers.arxiv_2005_12115.TightRadicalBoundConjecture`,
  `Papers.arxiv_2005_12115.TightRadicalBoundConjectureIndexed`.
- `Papers.arxiv_2005_12115.radicalSubSet`, `Papers.arxiv_2005_12115.setA`,
  `Papers.arxiv_2005_12115.setB`, `Papers.arxiv_2005_12115.setC`,
  `Papers.arxiv_2005_12115.setCOdd`, `Papers.arxiv_2005_12115.setCAvoid`,
  `Papers.arxiv_2005_12115.SatisfiesSmallGreatestPrime`,
  `Papers.arxiv_2005_12115.SatisfiesSmallComponentRelGreatest`,
  `Papers.arxiv_2005_12115.setD`, `Papers.arxiv_2005_12115.countUpTo`.
- `Papers.arxiv_2005_12115.Conjecture10` through `Papers.arxiv_2005_12115.Conjecture15`,
  `Papers.arxiv_2005_12115.Question17`, `Papers.arxiv_2005_12115.Conjecture18`.
- `Papers.arxiv_2005_12115.exists_satisfiesRadicalInequality`,
  `Papers.arxiv_2005_12115.exists_not_satisfiesRadicalInequality`,
  `Papers.arxiv_2005_12115.mem_setB_105`, `Papers.arxiv_2005_12115.mem_setB_945`,
  `Papers.arxiv_2005_12115.not_mem_setB_two`.

## Source correspondence (`main.tex`)

- Section 1 (`main.tex:89`): radical `UniqueFactorizationMonoid.radical` and components
  `isExactComponent`.
- Conjecture 1 (`main.tex:100-103`): `SatisfiesRadicalInequality`,
  `TightRadicalBoundConjecture`, `TightRadicalBoundConjectureIndexed`.
- Section 3 (`main.tex:293-321`): `setA`, `setB`, `setC`, `setCOdd`, `setCAvoid`, `countUpTo`,
  `Conjecture10`–`Conjecture15`.
- Proposition 16, Question 17, Conjecture 18 (`main.tex:327-386`):
  `SatisfiesSmallGreatestPrime`, `SatisfiesSmallComponentRelGreatest`, `setD`, `Question17`,
  `Conjecture18`.
-/

public section

namespace Papers.arxiv_2005_12115

open Finset Filter Topology UniqueFactorizationMonoid

section CoreDefinitions

/-- A prime-power component $p^a \parallel n$: $p$ is prime, $1 \le a$, and $p^a$ is an exact
divisor of $n$. -/
def isExactComponent (p a n : ℕ) : Prop :=
  p.Prime ∧ 1 ≤ a ∧ TauCeti.Nat.IsExactDivisor (p ^ a) n

/-- Unfolding lemma for `isExactComponent`. -/
theorem isExactComponent_def (p a n : ℕ) :
    isExactComponent p a n ↔ p.Prime ∧ 1 ≤ a ∧ TauCeti.Nat.IsExactDivisor (p ^ a) n := by
  rfl

/-- Characterization of `isExactComponent p a n` via `n.primeFactors` and `n.factorization`
for nonzero $n$. -/
@[simp]
theorem isExactComponent_iff_mem_primeFactors {p a n : ℕ} (hn : n ≠ 0) :
    isExactComponent p a n ↔ p ∈ n.primeFactors ∧ n.factorization p = a := by
  rw [isExactComponent_def]
  constructor
  · rintro ⟨hp, ha, hex⟩
    have hfac : n.factorization p = a :=
      (Nat.isExactDivisor_prime_pow_iff_factorization_eq hp (by omega) hn).mp hex
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, Nat.dvd_trans (dvd_pow_self p (by omega)) hex.dvd, hn⟩
    exact ⟨hmem, hfac⟩
  · rintro ⟨hp, rfl⟩
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have ha : 1 ≤ n.factorization p := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    exact ⟨hpr, ha, (Nat.isExactDivisor_prime_pow_iff_factorization_eq hpr (by omega) hn).mpr rfl⟩

/-- If `isExactComponent p a n`, then $n \ne 0$. -/
theorem isExactComponent.ne_zero {p a n : ℕ} (h : isExactComponent p a n) : n ≠ 0 := by
  obtain ⟨hp, ha, hex⟩ := (isExactComponent_def p a n).mp h
  rintro rfl
  have hex1 : p ^ a = 1 := TauCeti.Nat.isExactDivisor_zero_iff.mp hex
  have h2 : 2 ≤ p ^ a := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  omega

/-- If `isExactComponent p a n`, then $0 < n$. -/
theorem isExactComponent.pos {p a n : ℕ} (h : isExactComponent p a n) : 0 < n :=
  Nat.pos_of_ne_zero h.ne_zero

/-- A positive integer $n$ *satisfies the radical inequality* (Conjecture 1) if there exists a
component $p^a \parallel n$ with $p^{a+1} < 2 R(n)$. -/
def SatisfiesRadicalInequality (n : ℕ) : Prop :=
  0 < n ∧ ∃ p a : ℕ, isExactComponent p a n ∧ p ^ (a + 1) < 2 * radical n

/-- Definitional unfolding of `SatisfiesRadicalInequality`. -/
theorem satisfiesRadicalInequality_def (n : ℕ) :
    SatisfiesRadicalInequality n ↔
      0 < n ∧ ∃ p a : ℕ, isExactComponent p a n ∧ p ^ (a + 1) < 2 * radical n := by
  rfl

/-- Characterization of `SatisfiesRadicalInequality` via `n.primeFactors` and `n.factorization`. -/
@[simp]
theorem satisfiesRadicalInequality_iff_primeFactors {n : ℕ} :
    SatisfiesRadicalInequality n ↔
      0 < n ∧ ∃ p ∈ n.primeFactors,
        p ^ (n.factorization p + 1) < 2 * radical n := by
  rw [satisfiesRadicalInequality_def]
  constructor
  · rintro ⟨hn, p, a, hex, hlt⟩
    obtain ⟨hmem, rfl⟩ := (isExactComponent_iff_mem_primeFactors hn.ne').mp hex
    exact ⟨hn, p, hmem, hlt⟩
  · rintro ⟨hn, p, hmem, hlt⟩
    refine ⟨hn, p, n.factorization p, ?_, hlt⟩
    exact (isExactComponent_iff_mem_primeFactors hn.ne').mpr ⟨hmem, rfl⟩

/-- Any integer satisfying the radical inequality is positive. -/
theorem SatisfiesRadicalInequality.pos {n : ℕ} (h : SatisfiesRadicalInequality n) : 0 < n :=
  ((satisfiesRadicalInequality_def n).mp h).1

/-- Conjecture 1 (canonical form): every primitive non-deficient number $n$ has a component
$p^a \parallel n$ with $p^{a+1} < 2 R(n)$. -/
def TightRadicalBoundConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, n.PrimitiveNonDeficient → SatisfiesRadicalInequality n

/-- Definitional unfolding of `TightRadicalBoundConjecture`. -/
theorem tightRadicalBoundConjecture_def :
    TightRadicalBoundConjecture ↔
      ∀ ⦃n : ℕ⦄, n.PrimitiveNonDeficient → SatisfiesRadicalInequality n := by
  rfl

/-- Conjecture 1 (indexed prime-factorization form): if $n = \prod_{i=1}^k p_i^{a_i}$ with
$p_1 < \cdots < p_k$ primes and $a_i \ge 1$ is primitive non-deficient, then there exists $j$
with $p_j^{a_j+1} < 2 \prod_i p_i$. -/
def TightRadicalBoundConjectureIndexed : Prop :=
  ∀ (k : ℕ) (p a : Fin k → ℕ),
    (∀ i, (p i).Prime) → StrictMono p → (∀ i, 1 ≤ a i) →
    (∏ i, p i ^ a i).PrimitiveNonDeficient →
    ∃ j : Fin k, p j ^ (a j + 1) < 2 * (∏ i, p i)

/-- Definitional unfolding of `TightRadicalBoundConjectureIndexed`. -/
theorem tightRadicalBoundConjectureIndexed_def :
    TightRadicalBoundConjectureIndexed ↔
      ∀ (k : ℕ) (p a : Fin k → ℕ),
        (∀ i, (p i).Prime) → StrictMono p → (∀ i, 1 ≤ a i) →
        (∏ i, p i ^ a i).PrimitiveNonDeficient →
        ∃ j : Fin k, p j ^ (a j + 1) < 2 * (∏ i, p i) := by
  rfl

/-- Auxiliary subset $A_1$ of positive integers having a component $p^a \parallel n$ with
$p^{a+1} < R(n)$. -/
def radicalSubSet : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ p a : ℕ, isExactComponent p a n ∧ p ^ (a + 1) < radical n}

/-- Membership characterization of `radicalSubSet` via `n.primeFactors`. -/
@[simp]
theorem mem_radicalSubSet_iff {n : ℕ} :
    n ∈ radicalSubSet ↔
      0 < n ∧ ∃ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < radical n := by
  rw [radicalSubSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, p, a, hex, hlt⟩
    obtain ⟨hmem, rfl⟩ := (isExactComponent_iff_mem_primeFactors hn.ne').mp hex
    exact ⟨hn, p, hmem, hlt⟩
  · rintro ⟨hn, p, hmem, hlt⟩
    exact ⟨hn, p, n.factorization p,
      (isExactComponent_iff_mem_primeFactors hn.ne').mpr ⟨hmem, rfl⟩, hlt⟩

/-- Section 3 set $A$: positive integers $n$ satisfying $p_i^{a_i+1} < 2 R(n)$ for some $i$. -/
def setA : Set ℕ :=
  {n : ℕ | SatisfiesRadicalInequality n}

/-- Membership characterization of `setA`. -/
@[simp]
theorem mem_setA_iff {n : ℕ} : n ∈ setA ↔ SatisfiesRadicalInequality n := by
  rfl

/-- Inclusion $A_1 \subseteq A$. -/
theorem radicalSubSet_subset_setA : radicalSubSet ⊆ setA := by
  intro n hn
  obtain ⟨hpos, p, hmem, hlt⟩ := mem_radicalSubSet_iff.mp hn
  rw [mem_setA_iff, satisfiesRadicalInequality_iff_primeFactors]
  have hrad_pos : 0 < radical n := Nat.radical_pos n
  exact ⟨hpos, p, hmem, lt_trans hlt (by omega)⟩

/-- Section 3 set $B$: positive integers $n$ satisfying $p_i^{a_i+1} < 2 R(n)$ for all $i$. -/
def setB : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ p a : ℕ, isExactComponent p a n → p ^ (a + 1) < 2 * radical n}

/-- Membership characterization of `setB` via `n.primeFactors` and `n.factorization`. -/
@[simp]
theorem mem_setB_iff {n : ℕ} :
    n ∈ setB ↔ 0 < n ∧ ∀ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * radical n := by
  rw [setB, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, hall⟩
    refine ⟨hn, fun p hp ↦ hall p (n.factorization p) ?_⟩
    exact (isExactComponent_iff_mem_primeFactors hn.ne').mpr ⟨hp, rfl⟩
  · rintro ⟨hn, hall⟩
    refine ⟨hn, fun p a hex ↦ ?_⟩
    obtain ⟨hmem, rfl⟩ := (isExactComponent_iff_mem_primeFactors hn.ne').mp hex
    exact hall p hmem

/-- Section 3 set $C$ of all primitive non-deficient numbers. -/
def setC : Set ℕ :=
  {n : ℕ | n.PrimitiveNonDeficient}

/-- Membership characterization of `setC`. -/
@[simp]
theorem mem_setC_iff {n : ℕ} : n ∈ setC ↔ n.PrimitiveNonDeficient := by
  rfl

/-- Section 3 set $C_O$ of all odd primitive non-deficient numbers. -/
def setCOdd : Set ℕ :=
  {n : ℕ | Odd n ∧ n.PrimitiveNonDeficient}

/-- Membership characterization of `setCOdd`. -/
@[simp]
theorem mem_setCOdd_iff {n : ℕ} : n ∈ setCOdd ↔ Odd n ∧ n.PrimitiveNonDeficient := by
  rfl

/-- Section 3 set $C_M$ of primitive non-deficient numbers with no prime divisor in $M$. -/
def setCAvoid (M : Set ℕ) : Set ℕ :=
  {n : ℕ | n.PrimitiveNonDeficient ∧ ∀ p ∈ M, ¬ p ∣ n}

/-- Membership characterization of `setCAvoid`. -/
@[simp]
theorem mem_setCAvoid_iff {M : Set ℕ} {n : ℕ} :
    n ∈ setCAvoid M ↔ n.PrimitiveNonDeficient ∧ ∀ p ∈ M, ¬ p ∣ n := by
  rfl

/-- Identity $C_{\{2\}} = C_O$ from Section 3. -/
theorem setCAvoid_singleton_two : setCAvoid ({2} : Set ℕ) = setCOdd := by
  ext n
  simp only [mem_setCAvoid_iff, Set.mem_singleton_iff, forall_eq, mem_setCOdd_iff,
    ← even_iff_two_dvd, Nat.not_even_iff_odd, and_comm]

/-- First alternative of Proposition 16 (Equation (14)): $p_k < \sqrt{R(n)}$. -/
def SatisfiesSmallGreatestPrime (n : ℕ) : Prop :=
  0 < n ∧ (n.greatestPrimeFactor : ℝ) < Real.sqrt ((radical n : ℕ) : ℝ)

/-- Definitional unfolding of `SatisfiesSmallGreatestPrime`. -/
theorem satisfiesSmallGreatestPrime_def (n : ℕ) :
    SatisfiesSmallGreatestPrime n ↔
      0 < n ∧ (n.greatestPrimeFactor : ℝ) < Real.sqrt ((radical n : ℕ) : ℝ) := by
  rfl

/-- Natural-number equivalence for `SatisfiesSmallGreatestPrime`: $p_k < \sqrt{R} \iff p_k^2 < R$.
-/
theorem satisfiesSmallGreatestPrime_iff_sq_lt {n : ℕ} :
    SatisfiesSmallGreatestPrime n ↔ 0 < n ∧ n.greatestPrimeFactor ^ 2 < radical n := by
  rw [satisfiesSmallGreatestPrime_def, Real.lt_sqrt (Nat.cast_nonneg _)]
  exact and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl

/-- Second alternative of Proposition 16 (Equation (15)): there exists a prime factor $p \mid n$
with $p^{v_p(n)+1} < (k + 2 + p_1)(p_k - 1)$. -/
def SatisfiesSmallComponentRelGreatest (n : ℕ) : Prop :=
  0 < n ∧ ∃ p ∈ n.primeFactors,
    p ^ (n.factorization p + 1) < (n.primeFactors.card + 2 + n.minFac) * (n.greatestPrimeFactor - 1)

/-- Definitional unfolding of `SatisfiesSmallComponentRelGreatest`. -/
theorem satisfiesSmallComponentRelGreatest_def (n : ℕ) :
    SatisfiesSmallComponentRelGreatest n ↔
      0 < n ∧ ∃ p ∈ n.primeFactors,
        p ^ (n.factorization p + 1) <
          (n.primeFactors.card + 2 + n.minFac) * (n.greatestPrimeFactor - 1) := by
  rfl

/-- Section 3 set $D$ of odd primitive non-deficient numbers satisfying both Equation (14) and
Equation (15). -/
def setD : Set ℕ :=
  {n : ℕ | n ∈ setCOdd ∧ SatisfiesSmallGreatestPrime n ∧ SatisfiesSmallComponentRelGreatest n}

/-- Membership characterization of `setD`. -/
@[simp]
theorem mem_setD_iff {n : ℕ} :
    n ∈ setD ↔
      n ∈ setCOdd ∧ SatisfiesSmallGreatestPrime n ∧ SatisfiesSmallComponentRelGreatest n := by
  rfl

/-- Counting function $S(x) = \#\{n \in S \mid 1 \le n \le x\}$ for $S \subseteq \mathbb{N}$
and $x \in \mathbb{R}$. -/
noncomputable def countUpTo (S : Set ℕ) (x : ℝ) : ℕ := by
  classical exact ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)).card

/-- Definitional unfolding of `countUpTo`. -/
theorem countUpTo_def (S : Set ℕ) (x : ℝ) :
    countUpTo S x =
      by classical exact ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)).card := by
  rfl

/-- Filter-cardinality formula for `countUpTo` when `DecidablePred (· ∈ S)` is available. -/
theorem countUpTo_eq_card_filter (S : Set ℕ) [DecidablePred (· ∈ S)] (x : ℝ) :
    countUpTo S x = ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)).card := by
  classical
  rw [countUpTo_def]
  congr 1; ext n; simp

/-- Monotonicity of `countUpTo` in the set argument. -/
theorem countUpTo_mono_set {S₁ S₂ : Set ℕ} (h : S₁ ⊆ S₂) (x : ℝ) :
    countUpTo S₁ x ≤ countUpTo S₂ x := by
  classical
  simp only [countUpTo_eq_card_filter]
  exact Finset.card_le_card fun n hn ↦ by
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, h hn.2⟩

/-- Monotonicity of `countUpTo` in the real bound $x$. -/
theorem countUpTo_mono_right (S : Set ℕ) {x y : ℝ} (hxy : x ≤ y) :
    countUpTo S x ≤ countUpTo S y := by
  classical
  simp only [countUpTo_eq_card_filter]
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)

end CoreDefinitions

section OpenConjectures

/-- Conjecture 10: $\lim_{x \to \infty} (B \cap C)(x) / B(x) = 0$. -/
def Conjecture10 : Prop :=
  Tendsto (fun x : ℝ ↦ (countUpTo (setB ∩ setC) x : ℝ) / (countUpTo setB x : ℝ)) atTop (𝓝 0)

/-- Conjecture 11: $\lim_{x \to \infty} (B \cap C)(x) / C(x) = 0$. -/
def Conjecture11 : Prop :=
  Tendsto (fun x : ℝ ↦ (countUpTo (setB ∩ setC) x : ℝ) / (countUpTo setC x : ℝ)) atTop (𝓝 0)

/-- Conjecture 12: $\lim_{x \to \infty} (B \cap C_O)(x) / B(x) = 0$. -/
def Conjecture12 : Prop :=
  Tendsto (fun x : ℝ ↦ (countUpTo (setB ∩ setCOdd) x : ℝ) / (countUpTo setB x : ℝ)) atTop (𝓝 0)

/-- Conjecture 13: $\lim_{x \to \infty} (B \cap C_O)(x) / C_O(x) = 0$. -/
def Conjecture13 : Prop :=
  Tendsto (fun x : ℝ ↦ (countUpTo (setB ∩ setCOdd) x : ℝ) / (countUpTo setCOdd x : ℝ))
    atTop (𝓝 0)

/-- Conjecture 14: for every nonempty finite set of primes $M$,
$\lim_{x \to \infty} (B \cap C_M)(x) / B(x) = 0$. -/
def Conjecture14 : Prop :=
  ∀ M : Finset ℕ, M.Nonempty → (∀ p ∈ M, p.Prime) →
    Tendsto
      (fun x : ℝ ↦ (countUpTo (setB ∩ setCAvoid (M : Set ℕ)) x : ℝ) / (countUpTo setB x : ℝ))
      atTop (𝓝 0)

/-- Conjecture 15: for every nonempty finite set of primes $M$,
$\lim_{x \to \infty} (B \cap C_M)(x) / C_M(x) = 0$. -/
def Conjecture15 : Prop :=
  ∀ M : Finset ℕ, M.Nonempty → (∀ p ∈ M, p.Prime) →
    Tendsto
      (fun x : ℝ ↦
        (countUpTo (setB ∩ setCAvoid (M : Set ℕ)) x : ℝ) /
          (countUpTo (setCAvoid (M : Set ℕ)) x : ℝ))
      atTop (𝓝 0)

/-- Question 17: for every $\varepsilon > 0$, does there exist an odd primitive non-deficient
number $n$ with $\rad(n)^{1/2} < \varepsilon p_k$? -/
def Question17 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, n ∈ setCOdd ∧ Real.sqrt ((radical n : ℕ) : ℝ) < ε * (n.greatestPrimeFactor : ℝ)

/-- Conjecture 18: $\lim_{x \to \infty} D(x) / C_O(x) = 1$. -/
def Conjecture18 : Prop :=
  Tendsto (fun x : ℝ ↦ (countUpTo setD x : ℝ) / (countUpTo setCOdd x : ℝ)) atTop (𝓝 1)

end OpenConjectures

section NonVacuity

/-- Non-vacuity witness for `SatisfiesRadicalInequality`: $6 = 2^1 \cdot 3^1 \in A$. -/
theorem exists_satisfiesRadicalInequality : ∃ n : ℕ, SatisfiesRadicalInequality n := by
  refine ⟨6, ?_⟩
  rw [satisfiesRadicalInequality_iff_primeFactors]
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [h6, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    ext x; simp
  have hrad6 : radical 6 = 6 := by
    rw [Nat.radical_eq_prod_primeFactors, hpf6, Finset.prod_pair (by decide)]
    norm_num
  have hfac2 : (6 : ℕ).factorization 2 = 1 := by
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  refine ⟨by norm_num, 2, by rw [hpf6]; simp, ?_⟩
  rw [hfac2, hrad6]
  norm_num

/-- Non-tautology witness for `SatisfiesRadicalInequality`: $2 \notin A$ since $2^2 = 4 \not< 4$.
-/
theorem exists_not_satisfiesRadicalInequality : ∃ n : ℕ, ¬ SatisfiesRadicalInequality n := by
  refine ⟨2, fun h ↦ ?_⟩
  obtain ⟨_, p, hmem, hlt⟩ := satisfiesRadicalInequality_iff_primeFactors.mp h
  rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hmem
  subst hmem
  have hrad2 : radical 2 = 2 := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.prime_two.primeFactors, Finset.prod_singleton]
  rw [Nat.prime_two.factorization_self, hrad2] at hlt
  omega

/-- Concrete Section 3 example: $105 = 3 \cdot 5 \cdot 7 \in B$. -/
theorem mem_setB_105 : 105 ∈ setB := by
  rw [mem_setB_iff]
  have h105 : (105 : ℕ) = 3 * (5 * 7) := by norm_num
  have hpf : (105 : ℕ).primeFactors = {3, 5, 7} := by
    rw [h105, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_three.primeFactors, (by decide : Nat.Prime 5).primeFactors,
      (by decide : Nat.Prime 7).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hrad : radical 105 = 105 := by
    rw [Nat.radical_eq_prod_primeFactors, hpf,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    norm_num
  have hfac : ∀ p ∈ ({3, 5, 7} : Finset ℕ), (105 : ℕ).factorization p = 1 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [h105, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide)]
    · rw [show (105 : ℕ) = 5 * 21 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        (by decide : Nat.Prime 5).factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    · rw [show (105 : ℕ) = 7 * 15 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        (by decide : Nat.Prime 7).factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
  refine ⟨by norm_num, fun p hp ↦ ?_⟩
  rw [hpf] at hp
  rw [hfac p hp, hrad]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- Concrete Section 3 example: $945 = 3^3 \cdot 5 \cdot 7 \in B$. -/
theorem mem_setB_945 : 945 ∈ setB := by
  rw [mem_setB_iff]
  have h945 : (945 : ℕ) = 3 ^ 3 * (5 * 7) := by norm_num
  have hpf : (945 : ℕ).primeFactors = {3, 5, 7} := by
    rw [h945, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hrad : radical 945 = 105 := by
    rw [Nat.radical_eq_prod_primeFactors, hpf,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    norm_num
  have hfac3 : (945 : ℕ).factorization 3 = 3 := by
    rw [h945, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hfac5 : (945 : ℕ).factorization 5 = 1 := by
    rw [show (945 : ℕ) = 5 * 189 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      (by decide : Nat.Prime 5).factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hfac7 : (945 : ℕ).factorization 7 = 1 := by
    rw [show (945 : ℕ) = 7 * 135 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      (by decide : Nat.Prime 7).factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  refine ⟨by norm_num, fun p hp ↦ ?_⟩
  rw [hpf] at hp
  rw [hrad]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rw [hfac3]; norm_num
  · rw [hfac5]; norm_num
  · rw [hfac7]; norm_num

/-- Non-tautology witness for `setB`: $2 \notin B$. -/
theorem not_mem_setB_two : 2 ∉ setB := by
  intro h
  have h2 := (mem_setB_iff.mp h).2 2 (by simp [Nat.prime_two.primeFactors])
  have hrad2 : radical 2 = 2 := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.prime_two.primeFactors, Finset.prod_singleton]
  rw [Nat.prime_two.factorization_self, hrad2] at h2
  omega

end NonVacuity

end Papers.arxiv_2005_12115
