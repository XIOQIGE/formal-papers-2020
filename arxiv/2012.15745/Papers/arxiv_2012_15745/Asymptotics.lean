module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilshat Garipov, "About one matrix of
   composite numbers and her applications", arXiv:2012.15745 (v1),
   https://arxiv.org/abs/2012.15745v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2012_15745.Matrix

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCountingProof
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading-Element Counting Function and Prime Distribution Asymptotics

Formalization of Section 4 (Proposition 4.13 through Corollary 4.25) of Ilshat Garipov's preprint
*"About one matrix of composite numbers and her applications"* (`arXiv:2012.15745v1`), proved in
standard Lean axioms.

## Main declarations

- **Leading-element counting function $\pi_{M_T}(x)$**:
  `leadingCounting`, `leadingCounting_def`, `leadingCounting_mono`,
  `leadingCounting_of_lt_twentyFive`, `leadingCounting_eq_count_shiftedPrime`.
- **Floor and fractional-part identities**:
  `real_eq_floor_add_fract`, `real_eq_int_add_fract_unique`, `floor_le_self`,
  `fract_nonneg_and_lt_one`, `primeCounting_floor_eq_primeCounting_intFloor`,
  `leadingCounting_eq_leadingCounting_intFloor`.
- **Exact relation between $\pi(x)$ and $\pi_{M_T}(x^2)$ and quartic differences**:
  `primeCounting_eq_leadingCounting_add_two`, `cast_primeCounting_eq_leadingCounting_add_two`,
  `leadingCounting_eq_primeCounting_sqrt_sub_two`, `theorem_4_19_counterexample`,
  `primeCounting_sq_sub_eq_leadingCounting_quartic_sub`,
  `primeCounting_sq_sub_eq_leadingCounting_quartic_sub_of_nonneg`.
- **Explicit, eventual, and Chebyshev bounds**:
  `leadingCounting_explicit_bounds`, `leadingCounting_eventually_bounds`,
  `leadingCounting_eventually_le_two_add_eps`, `leadingCounting_chebyshev_bounds`,
  `shiftedPrime_sq_chebyshev_bounds`.
- **Prime Number Theorem and asymptotic equivalences**:
  `primeCounting_isEquivalent_div_log`, `tendsto_primeCounting_div_div_log`,
  `leadingCounting_isEquivalent_two_sqrt_div_log`, `tendsto_leadingCounting_div_two_sqrt_div_log`,
  `primeCounting_isEquivalent_half_sqrt_mul_leadingCounting`,
  `tendsto_primeCounting_div_half_sqrt_mul_leadingCounting`.

## Source correspondence

- Section 4, Definition of $\pi_{M_T}(x)$: `leadingCounting`, `leadingCounting_def`,
  `leadingCounting_mono`, `leadingCounting_of_lt_twentyFive`,
  `leadingCounting_eq_count_shiftedPrime`.
- Section 4, Proposition 4.13: `real_eq_floor_add_fract`, `real_eq_int_add_fract_unique`.
- Section 4, Properties 4.14–4.17 / Eq. (22)–(24): `floor_le_self`, `fract_nonneg_and_lt_one`,
  `primeCounting_floor_eq_primeCounting_intFloor`, `leadingCounting_eq_leadingCounting_intFloor`.
- Section 4, Theorem 4.18 / Eq. (25): `primeCounting_eq_leadingCounting_add_two`,
  `cast_primeCounting_eq_leadingCounting_add_two`, `leadingCounting_eq_primeCounting_sqrt_sub_two`.
- Section 4, Theorem 4.19: `theorem_4_19_counterexample`,
  `primeCounting_sq_sub_eq_leadingCounting_quartic_sub`,
  `primeCounting_sq_sub_eq_leadingCounting_quartic_sub_of_nonneg`.
- Section 4, Proposition 4.20 / Eq. (26): `leadingCounting_chebyshev_bounds`.
- Section 4, Corollary 4.21: `shiftedPrime_sq_chebyshev_bounds`.
- Section 4, Proposition 4.22 / Eq. (27)–(28): `leadingCounting_explicit_bounds`,
  `leadingCounting_eventually_bounds`, `leadingCounting_eventually_le_two_add_eps`.
- Section 4, Theorem 4.23 / Eq. (29): `primeCounting_isEquivalent_div_log`,
  `tendsto_primeCounting_div_div_log`.
- Section 4, Proposition 4.24 / Eq. (30): `leadingCounting_isEquivalent_two_sqrt_div_log`,
  `tendsto_leadingCounting_div_two_sqrt_div_log`.
- Section 4, Corollary 4.25: `primeCounting_isEquivalent_half_sqrt_mul_leadingCounting`,
  `tendsto_primeCounting_div_half_sqrt_mul_leadingCounting`.

## Formalization Notes

- **Theorem 4.19 (`arXiv:2012.15745v1`, Section 4)**: The stated implication assumes only
  $x^2 \ge 3$ for $x \in \mathbb{R}$, omitting the condition $(x + 1)^2 \ge 3$ (or $x \ge 0$).
  For negative $x$ such as $x = -2$, we have $x^2 = 4 \ge 3$ while $(x + 1)^2 = 1 < 3$, so
  $\pi((x + 1)^2) - \pi(x^2) = \pi(1) - \pi(4) = 0 - 2 = -2$, whereas
  $\pi_{M_T}((x + 1)^4) - \pi_{M_T}(x^4) = \pi_{M_T}(1) - \pi_{M_T}(16) = 0 - 0 = 0 \neq -2$
  (`theorem_4_19_counterexample`). Adding the hypothesis $3 \le (x + 1)^2$ (or $0 \le x$)
  restores the identity (`primeCounting_sq_sub_eq_leadingCounting_quartic_sub` and
  `primeCounting_sq_sub_eq_leadingCounting_quartic_sub_of_nonneg`).
-/

@[expose] public section

namespace Papers.arxiv_2012_15745

/-! ### 1. Leading-Element Counting Function $\pi_{M_T}(x)$ -/

/-- The leading-element counting function $\pi_{M_T}(x)$, counting the number of leading elements
of the $T$-matrix less than or equal to $x \in \mathbb{R}$. -/
noncomputable def leadingCounting (x : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ a ∈ leadingSet)).card

/-- Definitional unfolding of `leadingCounting`. -/
theorem leadingCounting_def (x : ℝ) :
    leadingCounting x =
      by classical exact ((Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ a ∈ leadingSet)).card :=
  rfl

/-- The leading-element counting function $\pi_{M_T}(x)$ is monotone nondecreasing on $\mathbb{R}$.
-/
theorem leadingCounting_mono : Monotone leadingCounting := by
  intro x y hxy
  classical
  rw [leadingCounting_def, leadingCounting_def]
  refine Finset.card_le_card ?_
  intro a ha
  rw [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
  exact ⟨⟨ha.1.1, ha.1.2.trans (Nat.floor_mono hxy)⟩, ha.2⟩

/-- Since the smallest leading element of $T$ is $5^2 = 25$, $\pi_{M_T}(x) = 0$ for all
$x < 25$. -/
theorem leadingCounting_of_lt_twentyFive {x : ℝ} (hx : x < 25) : leadingCounting x = 0 := by
  classical
  rw [leadingCounting_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha hmem
  rw [Finset.mem_Icc] at ha
  rw [leadingSet_eq_range] at hmem
  obtain ⟨k, rfl⟩ := hmem
  have hk5 : 5 ≤ shiftedPrime k := five_le_shiftedPrime k
  have h25 : 25 ≤ shiftedPrime k ^ 2 := by nlinarith
  have h25_le_floor : 25 ≤ ⌊x⌋₊ := le_trans h25 ha.2
  by_cases hx0 : 0 ≤ x
  · have h25R : (25 : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp h25_le_floor
    linarith
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hx0)
    omega

/-- Linear lower bound $k + 5 \le p(k + 1)$ for shifted primes. -/
private theorem add_five_le_shiftedPrime (k : ℕ) :
    k + 5 ≤ shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ := by
  induction k with
  | zero =>
    exact five_le_shiftedPrime 1
  | succ k ih =>
    have hlt : shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ <
        shiftedPrime ⟨k + 1 + 1, Nat.succ_pos (k + 1)⟩ :=
      shiftedPrime_strictMono (Subtype.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1)))
    omega

/-- Representation of $\pi_{M_T}(x)$ as the count of row indices $k$ with
$p(k + 1)^2 \le \lfloor x \rfloor_+$. -/
theorem leadingCounting_eq_count_shiftedPrime (x : ℝ) :
    leadingCounting x = by
      classical
      exact ((Finset.range ⌊x⌋₊).filter
        (fun k ↦ shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ ^ 2 ≤ ⌊x⌋₊)).card := by
  classical
  rw [leadingCounting_def]
  symm
  refine Finset.card_bij (fun k hk ↦ shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ ^ 2) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc, leadingSet_eq_range]
    have hp5 : 5 ≤ shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ :=
      five_le_shiftedPrime ⟨k + 1, Nat.succ_pos k⟩
    have h1 : 1 ≤ shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ ^ 2 := by nlinarith
    exact ⟨⟨h1, hk.2⟩, ⟨⟨k + 1, Nat.succ_pos k⟩, rfl⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hpn : (⟨k₁ + 1, Nat.succ_pos k₁⟩ : ℕ+) = ⟨k₂ + 1, Nat.succ_pos k₂⟩ :=
      shiftedPrime_sq_strictMono.injective heq
    exact Nat.succ.inj (Subtype.mk.inj hpn)
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc, leadingSet_eq_range] at ha
    rcases ha with ⟨⟨_, ha_le⟩, ⟨kp, rfl⟩⟩
    dsimp only at ha_le
    have hkp_eq : (⟨(kp : ℕ) - 1 + 1, Nat.succ_pos ((kp : ℕ) - 1)⟩ : ℕ+) = kp := by
      apply PNat.eq
      change (kp : ℕ) - 1 + 1 = (kp : ℕ)
      exact Nat.sub_add_cancel kp.pos
    refine ⟨(kp : ℕ) - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range, hkp_eq]
      have h1 : (kp : ℕ) - 1 + 5 ≤ shiftedPrime kp := by
        have h := add_five_le_shiftedPrime ((kp : ℕ) - 1)
        rwa [hkp_eq] at h
      have h2 : shiftedPrime kp ≤ shiftedPrime kp ^ 2 := Nat.le_self_pow (by decide) _
      exact ⟨by omega, ha_le⟩
    · rw [hkp_eq]

/-! ### 2. Floor and Fractional-Part Identities -/

/-- Decomposition $x = \lfloor x \rfloor + \{x\}$ of a real number into integer and fractional
parts. -/
theorem real_eq_floor_add_fract (x : ℝ) : x = (⌊x⌋ : ℝ) + Int.fract x :=
  (Int.floor_add_fract x).symm

/-- Uniqueness of the decomposition $x = n + f$ with $n \in \mathbb{Z}$ and $0 \le f < 1$. -/
theorem real_eq_int_add_fract_unique {x : ℝ} {n : ℤ} {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1)
    (h : x = (n : ℝ) + f) : n = ⌊x⌋ ∧ f = Int.fract x := by
  have hn : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hdecomp := real_eq_floor_add_fract x
  refine ⟨hn.symm, ?_⟩
  rw [hn] at hdecomp
  linarith

/-- Every real number satisfies $\lfloor x \rfloor \le x$. -/
theorem floor_le_self (x : ℝ) : (⌊x⌋ : ℝ) ≤ x :=
  Int.floor_le x

/-- The fractional part of every real number satisfies $0 \le \{x\} < 1$. -/
theorem fract_nonneg_and_lt_one (x : ℝ) : 0 ≤ Int.fract x ∧ Int.fract x < 1 :=
  ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩

/-- Compatibility between `Nat.floor` of the cast integer floor and `Nat.floor` for nonnegative
reals. -/
private theorem natFloor_intFloor_eq {x : ℝ} (hx : 0 ≤ x) : ⌊(⌊x⌋ : ℝ)⌋₊ = ⌊x⌋₊ := by
  have h1 : ((⌊x⌋₊ : ℤ) : ℝ) ≤ x := by exact_mod_cast Nat.floor_le hx
  have h2 : x < ((⌊x⌋₊ : ℤ) : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one x
  have hint : ⌊x⌋ = (⌊x⌋₊ : ℤ) := Int.floor_eq_iff.mpr ⟨h1, h2⟩
  rw [hint]
  norm_cast
  exact Nat.floor_natCast ⌊x⌋₊

/-- For every $x \ge 0$, the prime-counting function satisfies $\pi(x) = \pi(\lfloor x \rfloor)$. -/
theorem primeCounting_floor_eq_primeCounting_intFloor {x : ℝ} (hx : 0 ≤ x) :
    Nat.primeCounting ⌊x⌋₊ = Nat.primeCounting ⌊(⌊x⌋ : ℝ)⌋₊ := by
  rw [natFloor_intFloor_eq hx]

/-- For every $x \ge 0$, the leading-element counting function satisfies
$\pi_{M_T}(x) = \pi_{M_T}(\lfloor x \rfloor)$. -/
theorem leadingCounting_eq_leadingCounting_intFloor {x : ℝ} (hx : 0 ≤ x) :
    leadingCounting x = leadingCounting (⌊x⌋ : ℝ) := by
  classical
  rw [leadingCounting_def, leadingCounting_def, natFloor_intFloor_eq hx]

/-! ### 3. Relationship Between $\pi(x)$ and $\pi_{M_T}(x^2)$ and Quartic Differences -/

/-- Exact identity $\pi(x) = \pi_{M_T}(x^2) + 2$ in $\mathbb{N}$ for all $x \ge 3$. -/
theorem primeCounting_eq_leadingCounting_add_two {x : ℝ} (hx : 3 ≤ x) :
    Nat.primeCounting ⌊x⌋₊ = leadingCounting (x ^ 2) + 2 := by
  classical
  rw [leadingCounting_eq_count_shiftedPrime]
  have hx0 : 0 ≤ x := by linarith
  have hN3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  set N : ℕ := ⌊x⌋₊
  have hsplit : ((Finset.range (N + 1)).filter Nat.Prime).card =
      ((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ 5 ≤ p)).card + 2 := by
    have hsub : (Finset.range (N + 1)).filter Nat.Prime =
        insert 2 (insert 3 ((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ 5 ≤ p))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hpN, hp⟩
        rcases eq_or_ne p 2 with rfl | hp2
        · exact Or.inl rfl
        · rcases eq_or_ne p 3 with rfl | hp3
          · exact Or.inr (Or.inl rfl)
          · have hp_ge2 : 2 ≤ p := hp.two_le
            have hp_ne4 : p ≠ 4 := by
              rintro rfl
              exact absurd hp (by decide)
            exact Or.inr (Or.inr ⟨hpN, hp, by omega⟩)
      · rintro (rfl | rfl | ⟨hpN, hp, _⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · exact ⟨by omega, Nat.prime_three⟩
        · exact ⟨hpN, hp⟩
    rw [hsub]
    have h2_not : (2 : ℕ) ∉
        insert 3 ((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ 5 ≤ p)) := by
      simp
    have h3_not : (3 : ℕ) ∉ (Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ 5 ≤ p) := by
      simp
    rw [Finset.card_insert_of_notMem h2_not, Finset.card_insert_of_notMem h3_not]
  rw [hsplit]
  congr 1
  symm
  refine Finset.card_bij
    (fun k hk ↦ shiftedPrime ⟨k + 1, Nat.succ_pos k⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    rcases hk with ⟨hk_range, hsq⟩
    have hp : (shiftedPrime ⟨k + 1, Nat.succ_pos k⟩).Prime :=
      shiftedPrime_prime ⟨k + 1, Nat.succ_pos k⟩
    have hp5 : 5 ≤ shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ :=
      five_le_shiftedPrime ⟨k + 1, Nat.succ_pos k⟩
    have hsqR : ((shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ : ℝ) ^ 2) ≤ x ^ 2 := by
      have h1 : ((shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ ^ 2 : ℕ) : ℝ) ≤ x ^ 2 :=
        (Nat.le_floor_iff (sq_nonneg x)).mp hsq
      simpa using h1
    have hpR : (shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ : ℝ) ≤ x := by
      have hnn : (0 : ℝ) ≤ (shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpN : shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ ≤ N :=
      (Nat.le_floor_iff hx0).mpr hpR
    exact ⟨Nat.lt_succ_of_le hpN, hp, hp5⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hpn : (⟨k₁ + 1, Nat.succ_pos k₁⟩ : ℕ+) = ⟨k₂ + 1, Nat.succ_pos k₂⟩ :=
      shiftedPrime_inj heq
    exact Nat.succ.inj (Subtype.mk.inj hpn)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hpN, hp_prime, hp5⟩
    obtain ⟨kp, rfl⟩ := exists_shiftedPrime_eq hp_prime hp5
    have hkp_eq : (⟨(kp : ℕ) - 1 + 1, Nat.succ_pos ((kp : ℕ) - 1)⟩ : ℕ+) = kp := by
      apply PNat.eq
      change (kp : ℕ) - 1 + 1 = (kp : ℕ)
      exact Nat.sub_add_cancel kp.pos
    refine ⟨(kp : ℕ) - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range, hkp_eq]
      have hp_le_N : shiftedPrime kp ≤ N := Nat.lt_succ_iff.mp hpN
      have hpR : (shiftedPrime kp : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hp_le_N
      have hsqR : ((shiftedPrime kp ^ 2 : ℕ) : ℝ) ≤ x ^ 2 := by
        push_cast
        have hnn : (0 : ℝ) ≤ (shiftedPrime kp : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hsq_le : shiftedPrime kp ^ 2 ≤ ⌊x ^ 2⌋₊ :=
        (Nat.le_floor_iff (sq_nonneg x)).mpr hsqR
      have hk_lt : (kp : ℕ) - 1 < ⌊x ^ 2⌋₊ := by
        have h1 : (kp : ℕ) - 1 + 5 ≤ shiftedPrime kp := by
          have h := add_five_le_shiftedPrime ((kp : ℕ) - 1)
          rwa [hkp_eq] at h
        have h2 : shiftedPrime kp ≤ shiftedPrime kp ^ 2 := Nat.le_self_pow (by decide) _
        omega
      exact ⟨hk_lt, hsq_le⟩
    · rw [hkp_eq]

/-- Real-valued identity $\pi(x) = \pi_{M_T}(x^2) + 2$ for all $x \ge 3$. -/
theorem cast_primeCounting_eq_leadingCounting_add_two {x : ℝ} (hx : 3 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) = (leadingCounting (x ^ 2) : ℝ) + 2 := by
  exact_mod_cast primeCounting_eq_leadingCounting_add_two hx

/-- Square-root identity $\pi_{M_T}(x) = \pi(\sqrt{x}) - 2$ for all $x \ge 9$. -/
theorem leadingCounting_eq_primeCounting_sqrt_sub_two {x : ℝ} (hx : 9 ≤ x) :
    (leadingCounting x : ℝ) = (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) - 2 := by
  have hsqrt3 : 3 ≤ Real.sqrt x := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_le_sqrt hx
  have hcast := cast_primeCounting_eq_leadingCounting_add_two hsqrt3
  rw [Real.sq_sqrt (by linarith)] at hcast
  linarith

/-- Counterexample at $x = -2$ showing that the hypothesis $x^2 \ge 3$ alone does not imply
$\pi((x + 1)^2) - \pi(x^2) = \pi_{M_T}((x + 1)^4) - \pi_{M_T}(x^4)$: at $x = -2$, the left-hand
side equals $\pi(1) - \pi(4) = -2$ whereas the right-hand side equals
$\pi_{M_T}(1) - \pi_{M_T}(16) = 0$. -/
theorem theorem_4_19_counterexample :
    ¬ (∀ x : ℝ, 3 ≤ x ^ 2 →
      (Nat.primeCounting ⌊(x + 1) ^ 2⌋₊ : ℝ) - (Nat.primeCounting ⌊x ^ 2⌋₊ : ℝ) =
        (leadingCounting ((x + 1) ^ 4) : ℝ) - (leadingCounting (x ^ 4) : ℝ)) := by
  intro h
  have hneg2 := h (-2) (by norm_num)
  have hpi1 : Nat.primeCounting ⌊((-2 : ℝ) + 1) ^ 2⌋₊ = 0 := by
    have hfl : ⌊((-2 : ℝ) + 1) ^ 2⌋₊ = 1 := by
      rw [show ((-2 : ℝ) + 1) ^ 2 = ((1 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    rw [hfl]
    decide
  have hpi4 : Nat.primeCounting ⌊(-2 : ℝ) ^ 2⌋₊ = 2 := by
    have hfl : ⌊(-2 : ℝ) ^ 2⌋₊ = 4 := by
      rw [show (-2 : ℝ) ^ 2 = ((4 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    rw [hfl]
    decide
  have hlead1 : leadingCounting (((-2 : ℝ) + 1) ^ 4) = 0 :=
    leadingCounting_of_lt_twentyFive (by norm_num)
  have hlead16 : leadingCounting ((-2 : ℝ) ^ 4) = 0 :=
    leadingCounting_of_lt_twentyFive (by norm_num)
  rw [hpi1, hpi4, hlead1, hlead16] at hneg2
  norm_num at hneg2

/-- Quartic difference identity $\pi((x + 1)^2) - \pi(x^2) = \pi_{M_T}((x + 1)^4) - \pi_{M_T}(x^4)$
under the repaired hypotheses $3 \le x^2$ and $3 \le (x + 1)^2$. -/
theorem primeCounting_sq_sub_eq_leadingCounting_quartic_sub {x : ℝ} (hx : 3 ≤ x ^ 2)
    (hx1 : 3 ≤ (x + 1) ^ 2) :
    (Nat.primeCounting ⌊(x + 1) ^ 2⌋₊ : ℝ) - (Nat.primeCounting ⌊x ^ 2⌋₊ : ℝ) =
      (leadingCounting ((x + 1) ^ 4) : ℝ) - (leadingCounting (x ^ 4) : ℝ) := by
  have h1 := cast_primeCounting_eq_leadingCounting_add_two hx1
  have h2 := cast_primeCounting_eq_leadingCounting_add_two hx
  rw [show ((x + 1) ^ 2) ^ 2 = (x + 1) ^ 4 by ring] at h1
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at h2
  linarith

/-- Quartic difference identity $\pi((x + 1)^2) - \pi(x^2) = \pi_{M_T}((x + 1)^4) - \pi_{M_T}(x^4)$
for all nonnegative real numbers $x$ satisfying $3 \le x^2$. -/
theorem primeCounting_sq_sub_eq_leadingCounting_quartic_sub_of_nonneg {x : ℝ} (hx0 : 0 ≤ x)
    (hx : 3 ≤ x ^ 2) :
    (Nat.primeCounting ⌊(x + 1) ^ 2⌋₊ : ℝ) - (Nat.primeCounting ⌊x ^ 2⌋₊ : ℝ) =
      (leadingCounting ((x + 1) ^ 4) : ℝ) - (leadingCounting (x ^ 4) : ℝ) := by
  have hx1 : 3 ≤ (x + 1) ^ 2 := by nlinarith
  exact primeCounting_sq_sub_eq_leadingCounting_quartic_sub hx hx1

/-! ### 4. Explicit, Eventual, and Chebyshev Bounds -/

/-- For every real $u \ge 3$, $\log u > 1$. -/
private theorem one_lt_log_of_three_le {u : ℝ} (hu : 3 ≤ u) : 1 < Real.log u := by
  have hexp : Real.exp 1 < u := lt_of_lt_of_le Real.exp_one_lt_three hu
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp

/-- Strict monotonicity of $u \mapsto u / \log u$ on $[3, \infty)$. -/
private theorem div_log_lt_div_log {u v : ℝ} (hu : 3 ≤ u) (huv : u < v) :
    u / Real.log u < v / Real.log v := by
  have hlu : 1 < Real.log u := one_lt_log_of_three_le hu
  have hlv : 1 < Real.log v := one_lt_log_of_three_le (by linarith)
  have hlog_div : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at hlog_div
  have hmul1 : u * (Real.log v - Real.log u) ≤ v - u := by
    have h := mul_le_mul_of_nonneg_left hlog_div (by linarith : 0 ≤ u)
    have hrhs : u * (v / u - 1) = v - u := by
      field_simp [show u ≠ 0 by linarith]
    linarith
  have hmul2 : v - u < (v - u) * Real.log u :=
    lt_mul_of_one_lt_right (by linarith) hlu
  have hcross : u * Real.log v < v * Real.log u := by
    linarith
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Monotonicity of $u \mapsto u / \log u$ on $[3, \infty)$. -/
private theorem div_log_le_div_log {u v : ℝ} (hu : 3 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · exact (div_log_lt_div_log hu hlt).le

/-- Rational power criterion for logarithm lower bounds via $e < 68 / 25$. -/
private lemma div_lt_log_of_pow_lt {x : ℝ} {a b : ℕ} (hx : 0 < x) (hb : 0 < b)
    (h : (68 / 25 : ℝ) ^ a < x ^ b) : (a : ℝ) / b < Real.log x := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hexp_le : Real.exp a ≤ (68 / 25 : ℝ) ^ a := by
    rw [← mul_one (a : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) a
  have hpow_eq : x ^ b = Real.exp (b * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  exact (div_lt_iff₀ hb_pos).mpr
    (by linarith [Real.exp_lt_exp.mp (hexp_le.trans_lt (hpow_eq ▸ h))])

/-- Boolean certificate checking $(m + 1) / \log(m + 1) < \pi(m)$ via $e < 68 / 25$. -/
private def checkSmallPrimeCounting (m : ℕ) : Bool :=
  if m < 17 then true
  else 0 < m.primeCounting && 68 ^ (m + 1) < (m + 1) ^ m.primeCounting * 25 ^ (m + 1)

/-- Certified verification of $(m + 1) / \log(m + 1) < \pi(m)$ for all $17 \le m \le 58$. -/
private theorem smallPrimeCounting_ok :
    (List.range 59).all checkSmallPrimeCounting = true := by
  decide

/-- For every integer $m$ with $17 \le m \le 58$, $(m + 1) / \log(m + 1) \le \pi(m)$. -/
private theorem succ_div_log_le_primeCounting_of_Icc {m : ℕ} (hm17 : 17 ≤ m) (hm58 : m ≤ 58) :
    ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) ≤ (m.primeCounting : ℝ) := by
  have hmem : m ∈ List.range 59 := List.mem_range.mpr (by omega)
  have hok := List.all_eq_true.mp smallPrimeCounting_ok m hmem
  have hnot : ¬ (m < 17) := by omega
  simp only [checkSmallPrimeCounting, hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hpi_pos, hnat⟩
  have hnatR : (68 : ℝ) ^ (m + 1) < ((m + 1 : ℕ) : ℝ) ^ m.primeCounting * (25 : ℝ) ^ (m + 1) := by
    exact_mod_cast hnat
  have hpow : (68 / 25 : ℝ) ^ (m + 1) < ((m + 1 : ℕ) : ℝ) ^ m.primeCounting := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact hnatR
  have hlog_gt := div_lt_log_of_pow_lt (by positivity) hpi_pos hpow
  have hlog_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
  have hpi_posR : (0 : ℝ) < (m.primeCounting : ℝ) := by exact_mod_cast hpi_pos
  rw [div_lt_iff₀ hpi_posR] at hlog_gt
  rw [div_le_iff₀ hlog_pos]
  linarith

/-- Strict prime-counting lower bound $y / \log y < \pi(\lfloor y \rfloor_+)$ for all $y \ge 17$. -/
private theorem div_log_lt_primeCounting_floor {y : ℝ} (hy : 17 ≤ y) :
    y / Real.log y < (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
  by_cases hy59 : 59 ≤ y
  · have hRS := ExplicitPrimeAbundancy.rosserSchoenfeldPrimeCountingBound_proved y hy59
    have hy_pos : 0 < y := by linarith
    have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hdiv_pos : 0 < y / Real.log y := div_pos hy_pos hlog_pos
    have hfactor : 1 < 1 + 1 / (2 * Real.log y) := by
      have : 0 < 1 / (2 * Real.log y) := by positivity
      linarith
    have hstrict : y / Real.log y < y / Real.log y * (1 + 1 / (2 * Real.log y)) :=
      lt_mul_of_one_lt_right hdiv_pos hfactor
    exact lt_of_lt_of_le hstrict hRS
  · push Not at hy59
    set m : ℕ := ⌊y⌋₊
    have hm17 : 17 ≤ m := Nat.le_floor (by exact_mod_cast hy)
    have hm58 : m ≤ 58 := by
      have hm_le : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hm_lt : (m : ℝ) < 59 := by linarith
      have hm_lt_nat : m < 59 := by exact_mod_cast hm_lt
      omega
    have hy_lt : y < ((m + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one y
    have hstep1 : y / Real.log y < ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) :=
      div_log_lt_div_log (by linarith) hy_lt
    exact lt_of_lt_of_le hstep1 (succ_div_log_le_primeCounting_of_Icc hm17 hm58)

/-- Strict prime-counting upper bound $\pi(\lfloor y \rfloor_+) < 1.25506 \cdot y / \log y$ for
all $y \ge 17$. -/
private theorem primeCounting_floor_lt_125506_mul_div_log {y : ℝ} (hy : 17 ≤ y) :
    (Nat.primeCounting ⌊y⌋₊ : ℝ) < (125506 / 100000 : ℝ) * (y / Real.log y) := by
  set m : ℕ := ⌊y⌋₊
  have hm17 : 17 ≤ m := Nat.le_floor (by exact_mod_cast hy)
  have hm_le : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hle := Nat.primeCounting_le_125506_mul_div_log (by omega : 2 ≤ m)
  have hpi_pos : (0 : ℝ) < (m.primeCounting : ℝ) := by
    have hlt := div_log_lt_primeCounting_floor hy
    have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hdiv_pos : 0 < y / Real.log y := div_pos (by linarith) hlog_pos
    exact hdiv_pos.trans hlt
  have hirr : Irrational (Real.log (m : ℝ)) :=
    Real.irrational_log_of_isAlgebraic (by exact_mod_cast (by omega : 0 < m))
      (by exact_mod_cast (by omega : m ≠ 1)) (isAlgebraic_natCast m)
  have hne : (m.primeCounting : ℝ) ≠ (125506 / 100000 : ℝ) * (m : ℝ) / Real.log (m : ℝ) := by
    intro heq
    let q : ℚ := ((125506 * m : ℕ) : ℚ) / ((100000 * m.primeCounting : ℕ) : ℚ)
    have hlog_eq : Real.log (m : ℝ) = (q : ℝ) := by
      have hlog_ne : Real.log (m : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
      simp only [q]
      push_cast
      field_simp [hlog_ne, hpi_pos.ne']
      field_simp [hlog_ne] at heq
      linarith
    exact hirr ⟨q, hlog_eq.symm⟩
  have hstrict : (m.primeCounting : ℝ) < (125506 / 100000 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) := by
    have hlt : (m.primeCounting : ℝ) < (125506 / 100000 : ℝ) * (m : ℝ) / Real.log (m : ℝ) :=
      lt_of_le_of_ne hle hne
    simpa [mul_div_assoc] using hlt
  have hmono : (m : ℝ) / Real.log (m : ℝ) ≤ y / Real.log y :=
    div_log_le_div_log (by exact_mod_cast (by omega : 3 ≤ m)) hm_le
  exact lt_of_lt_of_le hstrict (mul_le_mul_of_nonneg_left hmono (by norm_num))

/-- Explicit upper and lower bounds for $\pi_{M_T}(x)$ for all $x \ge 289$. -/
theorem leadingCounting_explicit_bounds {x : ℝ} (hx : 289 ≤ x) :
    2 * (Real.sqrt x / Real.log x) - 2 < (leadingCounting x : ℝ) ∧
      (leadingCounting x : ℝ) < (251012 / 100000 : ℝ) * (Real.sqrt x / Real.log x) - 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hy17 : 17 ≤ Real.sqrt x := by
    have h289 : (17 : ℝ) = Real.sqrt 289 := by
      rw [show (289 : ℝ) = (17 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h289]
    exact Real.sqrt_le_sqrt hx
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0).symm
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    norm_num
  have hlead : (leadingCounting x : ℝ) = (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) - 2 :=
    leadingCounting_eq_primeCounting_sqrt_sub_two (by linarith)
  have hlo := div_log_lt_primeCounting_floor hy17
  have hhi := primeCounting_floor_lt_125506_mul_div_log hy17
  have h2eq : 2 * (Real.sqrt x / Real.log x) = Real.sqrt x / Real.log (Real.sqrt x) := by
    rw [hlogx]
    ring
  have h251eq : (251012 / 100000 : ℝ) * (Real.sqrt x / Real.log x) =
      (125506 / 100000 : ℝ) * (Real.sqrt x / Real.log (Real.sqrt x)) := by
    rw [hlogx]
    ring
  rw [hlead, h2eq, h251eq]
  exact ⟨by linarith, by linarith⟩

/-- Tendency of $\sqrt{x}$ to $+\infty$ as $x \to +\infty$. -/
private theorem tendsto_sqrt_atTop :
    Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
  have h1 : Real.sqrt (max 0 b ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq (le_max_left 0 b)] at h1
  exact le_trans (le_max_right 0 b) h1

/-- Eventual upper bound $\pi_{M_T}(x) \le (2 + \varepsilon) \frac{\sqrt{x}}{\log x} - 2$ for
every $\varepsilon > 0$. -/
theorem leadingCounting_eventually_le_two_add_eps {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (leadingCounting x : ℝ) ≤ (2 + ε) * (Real.sqrt x / Real.log x) - 2 := by
  have htend : Filter.Tendsto
      (fun x : ℝ ↦ (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) /
        (Real.sqrt x / Real.log (Real.sqrt x)))
      Filter.atTop (nhds 1) :=
    Nat.tendsto_primeCounting_floor_div_div_log.comp tendsto_sqrt_atTop
  have hev_ratio : ∀ᶠ x : ℝ in Filter.atTop,
      (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) / (Real.sqrt x / Real.log (Real.sqrt x)) ≤
        1 + ε / 2 :=
    htend.eventually_le_const (by linarith : (1 : ℝ) < 1 + ε / 2)
  filter_upwards [hev_ratio, Filter.eventually_ge_atTop (9 : ℝ)] with x hrat hx9
  have hx0 : 0 ≤ x := by linarith
  have hy3 : 3 ≤ Real.sqrt x := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_le_sqrt hx9
  have hdiv_pos : 0 < Real.sqrt x / Real.log (Real.sqrt x) :=
    div_pos (by linarith) (Real.log_pos (by linarith))
  have hpi_le : (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) ≤
      (1 + ε / 2) * (Real.sqrt x / Real.log (Real.sqrt x)) :=
    (div_le_iff₀ hdiv_pos).mp hrat
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0).symm
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    norm_num
  have hlead : (leadingCounting x : ℝ) = (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) - 2 :=
    leadingCounting_eq_primeCounting_sqrt_sub_two hx9
  have heq : (2 + ε) * (Real.sqrt x / Real.log x) =
      (1 + ε / 2) * (Real.sqrt x / Real.log (Real.sqrt x)) := by
    rw [hlogx]
    ring
  rw [hlead, heq]
  linarith

/-- Eventual sharper upper and lower bounds for $\pi_{M_T}(x)$ for sufficiently large $x$. -/
theorem leadingCounting_eventually_bounds :
    ∀ᶠ x : ℝ in Filter.atTop,
      2 * (Real.sqrt x / Real.log x) - 2 < (leadingCounting x : ℝ) ∧
        (leadingCounting x : ℝ) ≤ (22112 / 10000 : ℝ) * (Real.sqrt x / Real.log x) - 2 := by
  have hlo : ∀ᶠ x : ℝ in Filter.atTop,
      2 * (Real.sqrt x / Real.log x) - 2 < (leadingCounting x : ℝ) :=
    (Filter.eventually_ge_atTop (289 : ℝ)).mono fun x hx ↦
      (leadingCounting_explicit_bounds hx).1
  have hhi : ∀ᶠ x : ℝ in Filter.atTop,
      (leadingCounting x : ℝ) ≤ (22112 / 10000 : ℝ) * (Real.sqrt x / Real.log x) - 2 := by
    have h := leadingCounting_eventually_le_two_add_eps (by norm_num : (0 : ℝ) < 2112 / 10000)
    simpa [show (2 : ℝ) + 2112 / 10000 = 22112 / 10000 by norm_num] using h
  exact hlo.and hhi

/-- Chebyshev-type two-sided bounds for $\pi_{M_T}(x)$ for all $x \ge 9$. -/
theorem leadingCounting_chebyshev_bounds :
    ∃ a A : ℝ, 0 < a ∧ a < 1 ∧ 1 < A ∧
      ∀ x : ℝ, 9 ≤ x →
        2 * a * (Real.sqrt x / Real.log x) - 2 < (leadingCounting x : ℝ) ∧
          (leadingCounting x : ℝ) < 2 * A * (Real.sqrt x / Real.log x) - 2 := by
  refine ⟨1 / 4, 2, by norm_num, by norm_num, by norm_num, fun x hx9 ↦ ?_⟩
  by_cases hx289 : 289 ≤ x
  · obtain ⟨hlo, hhi⟩ := leadingCounting_explicit_bounds hx289
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hdiv_pos : 0 < Real.sqrt x / Real.log x :=
      div_pos (Real.sqrt_pos.mpr (by linarith)) hlog_pos
    exact ⟨by nlinarith, by nlinarith⟩
  · push Not at hx289
    set y : ℝ := Real.sqrt x
    have hy3 : 3 ≤ y := by
      have h9 : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
      exact Real.sqrt_le_sqrt hx9
    have hy17 : y < 17 := by
      have h289 : (17 : ℝ) = Real.sqrt 289 := by
        rw [show (289 : ℝ) = (17 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h289]
      exact Real.sqrt_lt_sqrt (by linarith) hx289
    have hlogx : Real.log x = 2 * Real.log y := by
      have hsq : x = y ^ 2 := (Real.sq_sqrt (by linarith)).symm
      conv_lhs => rw [hsq]
      rw [Real.log_pow]
      norm_num
    have hlead : (leadingCounting x : ℝ) = (Nat.primeCounting ⌊y⌋₊ : ℝ) - 2 :=
      leadingCounting_eq_primeCounting_sqrt_sub_two hx9
    have hlu : 1 < Real.log y := one_lt_log_of_three_le hy3
    have hlo_y : (1 / 4 : ℝ) * (y / Real.log y) < (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
      have hdiv_lt : y / Real.log y < y := div_lt_self (by linarith) hlu
      by_cases hy8 : y < 8
      · have hpi2 : 2 ≤ Nat.primeCounting ⌊y⌋₊ := by
          have hfl3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy3)
          have h3 : Nat.primeCounting 3 = 2 := by decide
          exact h3 ▸ Nat.monotone_primeCounting hfl3
        have hpi2R : (2 : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by exact_mod_cast hpi2
        linarith
      · push Not at hy8
        by_cases hy12 : y < 12
        · have hpi4 : 4 ≤ Nat.primeCounting ⌊y⌋₊ := by
            have hfl7 : 7 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (7 : ℝ) ≤ y))
            have h7 : Nat.primeCounting 7 = 4 := by decide
            exact h7 ▸ Nat.monotone_primeCounting hfl7
          have hpi4R : (4 : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by exact_mod_cast hpi4
          linarith
        · push Not at hy12
          have hpi5 : 5 ≤ Nat.primeCounting ⌊y⌋₊ := by
            have hfl11 : 11 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (11 : ℝ) ≤ y))
            have h11 : Nat.primeCounting 11 = 5 := by decide
            exact h11 ▸ Nat.monotone_primeCounting hfl11
          have hpi5R : (5 : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by exact_mod_cast hpi5
          linarith
    have hhi_y : (Nat.primeCounting ⌊y⌋₊ : ℝ) < 2 * (y / Real.log y) := by
      by_cases hy8 : y < 8
      · have hpi4 : Nat.primeCounting ⌊y⌋₊ ≤ 4 := by
          have hfl_lt : ⌊y⌋₊ < 8 := Nat.floor_lt' (by norm_num) |>.mpr (by exact_mod_cast hy8)
          have h7 : Nat.primeCounting 7 = 4 := by decide
          exact h7 ▸ Nat.monotone_primeCounting (by omega)
        have hpi4R : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 4 := by exact_mod_cast hpi4
        have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have hlog3_lt : Real.log 3 < 3 / 2 := lt_trans Real.log_three_lt_d9 (by norm_num)
        have h3_lt : (4 : ℝ) < 2 * (3 / Real.log 3) := by
          rw [show 2 * (3 / Real.log 3) = 6 / Real.log 3 by ring, lt_div_iff₀ hlog3_pos]
          linarith
        have hmono := div_log_le_div_log (le_refl 3) hy3
        linarith
      · push Not at hy8
        by_cases hy11 : y < 11
        · have hpi4 : Nat.primeCounting ⌊y⌋₊ ≤ 4 := by
            have hfl_lt : ⌊y⌋₊ < 11 := Nat.floor_lt' (by norm_num) |>.mpr (by exact_mod_cast hy11)
            have h10 : Nat.primeCounting 10 = 4 := by decide
            exact h10 ▸ Nat.monotone_primeCounting (by omega)
          have hpi4R : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 4 := by exact_mod_cast hpi4
          have hlog_lt : Real.log y < 28 / 10 := by
            have hy16 : y < (2 : ℝ) ^ (4 : ℕ) := by linarith
            have h1 : Real.log y < Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
              Real.log_lt_log (by linarith) hy16
            rw [Real.log_pow] at h1
            norm_num at h1
            linarith [Real.log_two_lt_d9]
          have h4_lt : (4 : ℝ) < 2 * (y / Real.log y) := by
            rw [show 2 * (y / Real.log y) = (2 * y) / Real.log y by ring,
              lt_div_iff₀ (by linarith)]
            linarith
          linarith
        · push Not at hy11
          have hpi6 : Nat.primeCounting ⌊y⌋₊ ≤ 6 := by
            have hfl_lt : ⌊y⌋₊ < 17 := Nat.floor_lt' (by norm_num) |>.mpr (by exact_mod_cast hy17)
            have h16 : Nat.primeCounting 16 = 6 := by decide
            exact h16 ▸ Nat.monotone_primeCounting (by omega)
          have hpi6R : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 6 := by exact_mod_cast hpi6
          have hlog_lt : Real.log y < 33 / 10 := by
            have hy27 : y < (3 : ℝ) ^ (3 : ℕ) := by linarith
            have h1 : Real.log y < Real.log ((3 : ℝ) ^ (3 : ℕ)) :=
              Real.log_lt_log (by linarith) hy27
            rw [Real.log_pow] at h1
            norm_num at h1
            linarith [Real.log_three_lt_d9]
          have h6_lt : (6 : ℝ) < 2 * (y / Real.log y) := by
            rw [show 2 * (y / Real.log y) = (2 * y) / Real.log y by ring,
              lt_div_iff₀ (by linarith)]
            linarith
          linarith
    have hleft : 2 * (1 / 4 : ℝ) * (Real.sqrt x / Real.log x) - 2 =
        (1 / 4 : ℝ) * (y / Real.log y) - 2 := by
      change 2 * (1 / 4 : ℝ) * (y / Real.log x) - 2 = (1 / 4 : ℝ) * (y / Real.log y) - 2
      rw [hlogx]
      ring
    have hright : 2 * (2 : ℝ) * (Real.sqrt x / Real.log x) - 2 =
        2 * (y / Real.log y) - 2 := by
      change 2 * (2 : ℝ) * (y / Real.log x) - 2 = 2 * (y / Real.log y) - 2
      rw [hlogx]
      ring
    rw [hleft, hright, hlead]
    exact ⟨by linarith, by linarith⟩

/-- Chebyshev-type two-sided bounds for squared leading elements $p(k)^2$ for all
$k \in \mathbb{N}^+$. -/
theorem shiftedPrime_sq_chebyshev_bounds :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
      ∀ k : ℕ+,
        b * ((k : ℝ) + 2) ^ 2 * Real.log ((k : ℝ) + 2) ^ 2 < (shiftedPrime k : ℝ) ^ 2 ∧
          (shiftedPrime k : ℝ) ^ 2 < B * ((k : ℝ) + 2) ^ 2 * Real.log ((k : ℝ) + 2) ^ 2 := by
  refine ⟨1 / 2, 5, by norm_num, by norm_num, fun k ↦ ?_⟩
  set n : ℕ := (k : ℕ) + 2
  have hn3 : 3 ≤ n := by
    have hk1 : 1 ≤ (k : ℕ) := k.pos
    omega
  have hnR3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn_cast : (n : ℝ) = (k : ℝ) + 2 := by
    simp only [n]
    push_cast
    ring
  have hsp_eq : shiftedPrime k = Nat.nth Nat.Prime (n - 1) := by
    rw [shiftedPrime_def]
    congr 1
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hnR3
  have hprod_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos (by linarith) (by linarith)
  have hlo : (1 / 2 : ℝ) * ((k : ℝ) + 2) ^ 2 * Real.log ((k : ℝ) + 2) ^ 2 <
      (shiftedPrime k : ℝ) ^ 2 := by
    rw [← hn_cast, hsp_eq]
    have hRS := Nat.mul_log_le_nth_prime_sub_one_of_rosserSchoenfeld
      Nat.rosser_nth_prime_lower_bound (by omega : 1 ≤ n)
    have hsq_le : ((n : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ (Nat.nth Nat.Prime (n - 1) : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) hRS
    have hsq_eq : ((n : ℝ) * Real.log (n : ℝ)) ^ 2 = (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2 := by ring
    have hpos_sq : 0 < (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2 := by positivity
    nlinarith
  have hhi_lin : (shiftedPrime k : ℝ) ≤ (22 / 10 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
    by_cases hk4 : (k : ℕ) < 4
    · have hk_cases : (k : ℕ) = 1 ∨ (k : ℕ) = 2 ∨ (k : ℕ) = 3 := by
        have hk1 : 1 ≤ (k : ℕ) := k.pos
        omega
      rcases hk_cases with hk1 | hk2 | hk3
      · have hkp : k = 1 := PNat.eq hk1
        subst hkp
        rw [shiftedPrime_one]
        have hn_eq : (n : ℝ) = 3 := by
          simp only [n]
          norm_num
        rw [hn_eq]
        linarith [Real.log_three_gt_d9]
      · have hkp : k = 2 := PNat.eq hk2
        subst hkp
        have hsp2 : shiftedPrime 2 = 7 := by
          have hp7 : Nat.Prime 7 := by decide
          have hc7 : Nat.count Nat.Prime 7 = 3 := by decide
          have hidx : ((2 : ℕ+) : ℕ) + 1 = 3 := rfl
          rw [shiftedPrime_def, hidx, ← hc7]
          exact Nat.nth_count hp7
        rw [hsp2]
        have hn_eq : (n : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by
          simp only [n]
          norm_num
        rw [hn_eq, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9]
      · have hkp : k = 3 := PNat.eq hk3
        subst hkp
        have hsp3 : shiftedPrime 3 = 11 := by
          have hp11 : Nat.Prime 11 := by decide
          have hc11 : Nat.count Nat.Prime 11 = 4 := by decide
          have hidx : ((3 : ℕ+) : ℕ) + 1 = 4 := rfl
          rw [shiftedPrime_def, hidx, ← hc11]
          exact Nat.nth_count hp11
        rw [hsp3]
        have hn_eq : (n : ℝ) = 5 := by
          simp only [n]
          norm_num
        rw [hn_eq]
        have hlog5 : 1 < Real.log 5 := one_lt_log_of_three_le (by norm_num)
        linarith
    · push Not at hk4
      have hn6 : 6 ≤ n := by omega
      rw [hsp_eq]
      have hhan := Nat.nth_prime_sub_one_le_mul_log_add_log_log_proved hn6
      have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hsum_le : Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) ≤
          (22 / 10 : ℝ) * Real.log (n : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by linarith : (0 : ℝ) ≤ (n : ℝ))
      linarith
  have hhi : (shiftedPrime k : ℝ) ^ 2 < 5 * ((k : ℝ) + 2) ^ 2 * Real.log ((k : ℝ) + 2) ^ 2 := by
    rw [← hn_cast]
    have hsp_nonneg : (0 : ℝ) ≤ (shiftedPrime k : ℝ) := Nat.cast_nonneg _
    have hsq : (shiftedPrime k : ℝ) ^ 2 ≤ ((22 / 10 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) hhi_lin
    have hrhs : ((22 / 10 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ 2 =
        (484 / 100 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2 := by ring
    have hpos_sq : 0 < (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2 := by positivity
    nlinarith
  exact ⟨hlo, hhi⟩

/-! ### 5. Prime Number Theorem and Asymptotic Equivalences -/

/-- Prime Number Theorem in ratio-limit form:
$\lim_{x \to \infty} \frac{\pi(x)}{x / \log x} = 1$. -/
theorem tendsto_primeCounting_div_div_log :
    Filter.Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      Filter.atTop (nhds 1) :=
  Nat.tendsto_primeCounting_floor_div_div_log

/-- Prime Number Theorem in asymptotic-equivalence form:
$\pi(x) \sim \frac{x}{\log x}$ as $x \to \infty$. -/
theorem primeCounting_isEquivalent_div_log :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ))
      (fun x : ℝ ↦ x / Real.log x) := by
  have hne : ∀ᶠ x : ℝ in Filter.atTop, x / Real.log x ≠ 0 :=
    (Filter.eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦
      (div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr tendsto_primeCounting_div_div_log

/-- Ratio limit $\lim_{y \to \infty} \frac{\log y}{y} = 0$. -/
private theorem tendsto_log_div_self_atTop :
    Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) := by
  have hlo : ∀ᶠ y : ℝ in Filter.atTop, (0 : ℝ) ≤ Real.log y / y :=
    (Filter.eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦
      div_nonneg (Real.log_nonneg hy) (by linarith)
  have hhi : ∀ᶠ y : ℝ in Filter.atTop, Real.log y / y ≤ 2 / Real.sqrt y := by
    refine (Filter.eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ?_
    have hy_pos : 0 < y := by linarith
    have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hlog_y : Real.log y = 2 * Real.log (Real.sqrt y) := by
      have hsq : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy_pos.le).symm
      conv_lhs => rw [hsq]
      rw [Real.log_pow]
      norm_num
    have hlog_s : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
      Real.log_le_sub_one_of_pos hs_pos
    have hnum : Real.log y ≤ 2 * Real.sqrt y := by linarith
    rw [div_le_div_iff₀ hy_pos hs_pos]
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    nlinarith
  have htend_rhs : Filter.Tendsto (fun y : ℝ ↦ 2 / Real.sqrt y) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs hlo hhi

/-- Ratio limit for the leading-element counting function:
$\lim_{x \to \infty} \frac{\pi_{M_T}(x)}{2 \sqrt{x} / \log x} = 1$. -/
theorem tendsto_leadingCounting_div_two_sqrt_div_log :
    Filter.Tendsto (fun x : ℝ ↦ (leadingCounting x : ℝ) / (2 * Real.sqrt x / Real.log x))
      Filter.atTop (nhds 1) := by
  have htend1 : Filter.Tendsto
      (fun x : ℝ ↦ (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) /
        (Real.sqrt x / Real.log (Real.sqrt x)))
      Filter.atTop (nhds 1) :=
    Nat.tendsto_primeCounting_floor_div_div_log.comp tendsto_sqrt_atTop
  have htend2 : Filter.Tendsto
      (fun x : ℝ ↦ 2 * (Real.log (Real.sqrt x) / Real.sqrt x))
      Filter.atTop (nhds (2 * 0)) :=
    tendsto_const_nhds.mul (tendsto_log_div_self_atTop.comp tendsto_sqrt_atTop)
  have htend_sub : Filter.Tendsto
      (fun x : ℝ ↦
        (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) / (Real.sqrt x / Real.log (Real.sqrt x)) -
          2 * (Real.log (Real.sqrt x) / Real.sqrt x))
      Filter.atTop (nhds 1) := by
    simpa using htend1.sub htend2
  refine htend_sub.congr' ?_
  refine (Filter.eventually_ge_atTop (9 : ℝ)).mono fun x hx9 ↦ ?_
  dsimp only
  have hx0 : 0 ≤ x := by linarith
  have hlead : (leadingCounting x : ℝ) = (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) - 2 :=
    leadingCounting_eq_primeCounting_sqrt_sub_two hx9
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0).symm
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    norm_num
  have hdenom : 2 * Real.sqrt x / Real.log x = Real.sqrt x / Real.log (Real.sqrt x) := by
    rw [hlogx]
    ring
  rw [hlead, hdenom, sub_div]
  congr 1
  rw [div_div_eq_mul_div, mul_div_assoc]

/-- Asymptotic law for the leading-element counting function:
$\pi_{M_T}(x) \sim \frac{2 \sqrt{x}}{\log x}$ as $x \to \infty$. -/
theorem leadingCounting_isEquivalent_two_sqrt_div_log :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (leadingCounting x : ℝ))
      (fun x : ℝ ↦ 2 * Real.sqrt x / Real.log x) := by
  have hne : ∀ᶠ x : ℝ in Filter.atTop, 2 * Real.sqrt x / Real.log x ≠ 0 :=
    (Filter.eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦
      (div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith)))
        (Real.log_pos (by linarith))).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr
    tendsto_leadingCounting_div_two_sqrt_div_log

/-- Asymptotic equivalence $\pi(x) \sim \frac{\sqrt{x}}{2} \cdot \pi_{M_T}(x)$ as
$x \to \infty$. -/
theorem primeCounting_isEquivalent_half_sqrt_mul_leadingCounting :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ))
      (fun x : ℝ ↦ (Real.sqrt x / 2) * (leadingCounting x : ℝ)) := by
  have hrefl : Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ Real.sqrt x / 2) (fun x : ℝ ↦ Real.sqrt x / 2) :=
    Asymptotics.IsEquivalent.refl
  have hmul : Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (Real.sqrt x / 2) * (leadingCounting x : ℝ))
      (fun x : ℝ ↦ (Real.sqrt x / 2) * (2 * Real.sqrt x / Real.log x)) :=
    hrefl.mul leadingCounting_isEquivalent_two_sqrt_div_log
  have hcongr : Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (Real.sqrt x / 2) * (leadingCounting x : ℝ))
      (fun x : ℝ ↦ x / Real.log x) := by
    refine hmul.congr_right ?_
    refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    calc
      (Real.sqrt x / 2) * (2 * Real.sqrt x / Real.log x)
          = (Real.sqrt x * Real.sqrt x) / Real.log x := by ring
      _ = x / Real.log x := by rw [hsq]
  exact primeCounting_isEquivalent_div_log.trans hcongr.symm

/-- Ratio limit $\lim_{x \to \infty} \frac{\pi(x)}{(\sqrt{x} / 2) \cdot \pi_{M_T}(x)} = 1$. -/
theorem tendsto_primeCounting_div_half_sqrt_mul_leadingCounting :
    Filter.Tendsto
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / ((Real.sqrt x / 2) * (leadingCounting x : ℝ)))
      Filter.atTop (nhds 1) := by
  have hne : ∀ᶠ x : ℝ in Filter.atTop, (Real.sqrt x / 2) * (leadingCounting x : ℝ) ≠ 0 := by
    refine (Filter.eventually_ge_atTop (25 : ℝ)).mono fun x hx ↦ ?_
    have hpos : 0 < leadingCounting x := by
      classical
      rw [leadingCounting_def, Finset.card_pos]
      refine ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, ?_⟩, ?_⟩⟩
      · exact Nat.le_floor (by exact_mod_cast hx)
      · rw [leadingSet_eq_range]
        exact ⟨1, by norm_num⟩
    have hlead_pos : (0 : ℝ) < (leadingCounting x : ℝ) := by exact_mod_cast hpos
    exact (mul_pos (by positivity) hlead_pos).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp
    primeCounting_isEquivalent_half_sqrt_mul_leadingCounting

end Papers.arxiv_2012_15745
