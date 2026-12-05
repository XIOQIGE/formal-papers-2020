module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Fokkink, Symeon Papavassiliou,
   Christos Pelekis, "On the monotonicity of tail probabilities" (arXiv metadata title: "Some
   inequalities on Binomial and Poisson probabilities"), arXiv:2011.11795 (arXiv:2011.11795v2),
   https://arxiv.org/abs/2011.11795. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11795.GeneralTailComparison
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tail Monotonicity for Independent Poisson Random Variables

This module formalizes the Poisson tail-monotonicity theory under standard Lean axioms from
Fokkink, Papavassiliou, and Pelekis (`arXiv:2011.11795v2`). In particular, we establish
unimodality and right-skewness of `Po(s)` for positive integers `s`, the strict Simmons-type tail
inequality `P(X ≥ m + 1) < P(X ≤ m - 1)` for `X ~ Po(m)` (`m ≥ 1`), the boundary bound
`P(X = 0) ≤ P(X ≥ 2m)` for `m ≥ 3`, left-loadedness under both `(L_1)` and `(L_2)` for all
positive integers `m` (unconditionally settling the paper's Poisson `(L_2)` conjecture in the
affirmative), the general tail monotonicity inequality for sums of independent Poisson random
variables with growing integer means, Teicher's inequality as a specialization to i.i.d. unit-rate
Poisson summands, and a joint non-vacuity witness on a non-identically-distributed infinite product
of Poisson laws.

## Main declarations

* `Papers.«arxiv-2011.11795».isUnimodalWithMode_poissonMeasure`,
  `Papers.«arxiv-2011.11795».isRightSkewedWithMode_poissonMeasure`,
  `Papers.«arxiv-2011.11795».isRightSkewedWithMode_of_hasLaw_poissonMeasure`: unimodality and
  right-skewness of `Po(s)` with mode `s ≥ 1`.
* `Papers.«arxiv-2011.11795».poissonMeasure_real_ge_add_one_lt_le_sub_one`,
  `Papers.«arxiv-2011.11795».measureReal_ge_add_one_lt_le_sub_one_of_hasLaw_poissonMeasure`:
  strict Simmons-type tail inequality `P(X ≥ m + 1) < P(X ≤ m - 1)` for `X ~ Po(m)`, `m ≥ 1`.
* `Papers.«arxiv-2011.11795».poissonMeasure_real_zero_le_ge_two_mul`,
  `Papers.«arxiv-2011.11795».measureReal_eq_zero_le_ge_two_mul_of_hasLaw_poissonMeasure`:
  boundary mass comparison `P(X = 0) ≤ P(X ≥ 2m)` for `X ~ Po(m)`, `m ≥ 3`.
* `Papers.«arxiv-2011.11795».isLeftLoadedL1_of_hasLaw_poissonMeasure`,
  `Papers.«arxiv-2011.11795».isLeftLoadedL2_of_hasLaw_poissonMeasure`,
  `Papers.«arxiv-2011.11795».isLeftLoadedWithMean_of_three_le_of_hasLaw_poissonMeasure`,
  `Papers.«arxiv-2011.11795».isLeftLoadedWithMean_of_hasLaw_poissonMeasure`: left-loadedness of
  `Po(m)` for all `m ≥ 1` under both `(L_1)` and `(L_2)`.
* `Papers.«arxiv-2011.11795».measureReal_sum_ge_le_of_iIndepFun_poissonMeasure`: tail monotonicity
  `P(∑_{i < k+1} X_i ≥ ∑_{i < k+1} l_i) ≤ P(∑_{i < k} X_i ≥ ∑_{i < k} l_i)` for independent
  Poisson variables `X_i ~ Po(l_i)` satisfying `1 ≤ l_i` and `l_k ≤ ∑_{i < k} l_i`.
* `Papers.«arxiv-2011.11795».poissonMeasure_tail_self_antitone`: Teicher's inequality
  `Po(k + 1).real {j | k + 1 ≤ j} ≤ Po(k).real {j | k ≤ j}` for `k ≥ 1`.
* `Papers.«arxiv-2011.11795».nonConstPoissonRates` and
  `Papers.«arxiv-2011.11795».nonConstPoissonRates_infinitePi_tail_monotone`: joint intended-domain
  witness on a non-identically-distributed infinite product of Poisson measures.

## Source correspondence

* Equation (2) (Teicher's inequality): `poissonMeasure_tail_self_antitone`.
* Theorem 3.1: `measureReal_sum_ge_le_of_iIndepFun_poissonMeasure`.
* Lemma 3.2: `poissonMeasure_real_ge_add_one_lt_le_sub_one`,
  `measureReal_ge_add_one_lt_le_sub_one_of_hasLaw_poissonMeasure`.
* Lemma 3.3: `isRightSkewedWithMode_poissonMeasure`,
  `isRightSkewedWithMode_of_hasLaw_poissonMeasure`.
* Lemma 3.4: `poissonMeasure_real_zero_le_ge_two_mul`,
  `measureReal_eq_zero_le_ge_two_mul_of_hasLaw_poissonMeasure`.
* Lemma 3.5: `isLeftLoadedL1_of_hasLaw_poissonMeasure`,
  `isLeftLoadedWithMean_of_three_le_of_hasLaw_poissonMeasure`,
  `isLeftLoadedWithMean_of_hasLaw_poissonMeasure`.
* Section 4 unlabelled Poisson `(L_2)` conjecture (resolved affirmatively for all `m ≥ 1`):
  `isLeftLoadedL2_poissonMeasure`, `isLeftLoadedL2_of_hasLaw_poissonMeasure`.
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2011_11795

/-! ### 1. Elementary Poisson mass ratios and factorial growth -/

private theorem poissonMeasure_real_singleton_succ (r : ℝ≥0) (k : ℕ) :
    Po(r).real {k + 1} = Po(r).real {k} * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ]
  push_cast
  have hk : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) Po(r) := by
  simpa only [Real.rpow_one] using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one

private theorem two_mul_pow_le_succ_pow {m : ℕ} (hm : 1 ≤ m) :
    2 * m ^ m ≤ (m + 1) ^ m := by
  have hbin : (m + 1) ^ m = ∑ k ∈ Finset.range (m + 1), m ^ k * 1 ^ (m - k) * m.choose k :=
    add_pow m 1 m
  have hsub : ({m - 1, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]
    omega
  have hsum_le :
      ∑ k ∈ ({m - 1, m} : Finset ℕ), m ^ k * 1 ^ (m - k) * m.choose k ≤ (m + 1) ^ m := by
    rw [hbin]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  have hpair :
      ∑ k ∈ ({m - 1, m} : Finset ℕ), m ^ k * 1 ^ (m - k) * m.choose k =
        m ^ (m - 1) * 1 ^ (m - (m - 1)) * m.choose (m - 1) +
          m ^ m * 1 ^ (m - m) * m.choose m :=
    Finset.sum_pair (by omega)
  have hchoose : m.choose (m - 1) = m := (Nat.choose_symm hm).trans (Nat.choose_one_right m)
  have hpow : m ^ (m - 1) * m = m ^ m := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  rw [hpair, hchoose, Nat.choose_self, one_pow, one_pow, mul_one, mul_one, mul_one, hpow] at hsum_le
  linarith

private theorem two_mul_factorial_le_pow {m : ℕ} (hm : 3 ≤ m) :
    (2 * m) ! ≤ m ^ (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2 : 2 * m ^ m ≤ (m + 1) ^ m := two_mul_pow_le_succ_pow (by omega)
    have h4 : 4 * m ^ (2 * m) ≤ (m + 1) ^ (2 * m) := by
      have hsq : (2 * m ^ m) ^ 2 ≤ ((m + 1) ^ m) ^ 2 := Nat.pow_le_pow_left h2 2
      calc
        4 * m ^ (2 * m) = (2 * m ^ m) ^ 2 := by ring
        _ ≤ ((m + 1) ^ m) ^ 2 := hsq
        _ = (m + 1) ^ (2 * m) := by ring
    calc
      (2 * (m + 1)) ! = (2 * m + 2) * (2 * m + 1) * (2 * m) ! := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      _ ≤ (2 * m + 2) * (2 * m + 1) * m ^ (2 * m) := Nat.mul_le_mul_left _ ih
      _ ≤ (2 * m + 2) * (2 * m + 2) * m ^ (2 * m) := by gcongr; omega
      _ = (m + 1) ^ 2 * (4 * m ^ (2 * m)) := by ring
      _ ≤ (m + 1) ^ 2 * (m + 1) ^ (2 * m) := Nat.mul_le_mul_left _ h4
      _ = (m + 1) ^ (2 * (m + 1)) := by ring

/-! ### 2. Unimodality and right-skewness of Poisson laws -/

/-- A Poisson measure `Po(s)` with integer parameter `s : ℕ` is unimodal with mode `s`. -/
theorem isUnimodalWithMode_poissonMeasure (s : ℕ) :
    IsUnimodalWithMode Po((s : ℝ≥0)) id s := by
  rw [isUnimodalWithMode_iff]
  have hid : ∀ k : ℕ, {n : ℕ | id n = k} = {k} := fun k ↦ rfl
  have hstep_mono : ∀ k : ℕ, k + 1 ≤ s →
      Po((s : ℝ≥0)).real {k} ≤ Po((s : ℝ≥0)).real {k + 1} := by
    intro k hks
    rw [poissonMeasure_real_singleton_succ]
    have hden : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hnum : ((k + 1 : ℕ) : ℝ) ≤ ((s : ℝ≥0) : ℝ) := by exact_mod_cast hks
    have hratio : 1 ≤ ((s : ℝ≥0) : ℝ) / ((k + 1 : ℕ) : ℝ) := (one_le_div hden).mpr hnum
    exact le_mul_of_one_le_right measureReal_nonneg hratio
  have hstep_anti : ∀ k : ℕ, s ≤ k →
      Po((s : ℝ≥0)).real {k + 1} ≤ Po((s : ℝ≥0)).real {k} := by
    intro k hsk
    rw [poissonMeasure_real_singleton_succ]
    have hden : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hnum : ((s : ℝ≥0) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ k + 1)
    have hratio : ((s : ℝ≥0) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hnum
    exact mul_le_of_le_one_right measureReal_nonneg hratio
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rw [Set.mem_Iic] at ha hb
    simp only [hid]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : Po((s : ℝ≥0)).real {a} ≤ Po((s : ℝ≥0)).real {a + d} := ih (by omega) (by omega)
      have h2 : Po((s : ℝ≥0)).real {a + d} ≤ Po((s : ℝ≥0)).real {a + d + 1} :=
        hstep_mono (a + d) (by omega)
      simpa only [Nat.add_assoc] using h1.trans h2
  · intro a ha b hb hab
    rw [Set.mem_Ici] at ha hb
    simp only [hid]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : Po((s : ℝ≥0)).real {a + d + 1} ≤ Po((s : ℝ≥0)).real {a + d} :=
        hstep_anti (a + d) (by omega)
      have h2 : Po((s : ℝ≥0)).real {a + d} ≤ Po((s : ℝ≥0)).real {a} := ih (by omega) (by omega)
      simpa only [Nat.add_assoc] using h1.trans h2

/-- Any random variable `S` with law `Po(s)` (`s : ℕ`) is unimodal with mode `s`. -/
theorem isUnimodalWithMode_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℕ} {s : ℕ} (hS : HasLaw S Po((s : ℝ≥0)) P) :
    IsUnimodalWithMode P S s :=
  (isUnimodalWithMode_id_iff_of_hasLaw hS).mp (isUnimodalWithMode_poissonMeasure s)

/-- For a positive integer `s : ℕ`, the Poisson law `Po(s)` is right-skewed with mode `s`. -/
theorem isRightSkewedWithMode_poissonMeasure {s : ℕ} (hs : 1 ≤ s) :
    IsRightSkewedWithMode Po((s : ℝ≥0)) id s := by
  rw [isRightSkewedWithMode_iff]
  refine ⟨isUnimodalWithMode_poissonMeasure s, ?_⟩
  let β : ℕ → ℝ := fun i ↦ Po((s : ℝ≥0)).real {s - i} / Po((s : ℝ≥0)).real {s + i - 1}
  have hs_pos : (0 : ℝ≥0) < (s : ℝ≥0) := by exact_mod_cast hs
  have hβ1 : β 1 = 1 := by
    dsimp [β]
    have hsub : (s - 1) + 1 = s := by omega
    have hstep := poissonMeasure_real_singleton_succ (s : ℝ≥0) (s - 1)
    rw [hsub] at hstep
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [NNReal.coe_natCast] at hstep
    rw [div_self hs_ne, mul_one] at hstep
    have hpos : 0 < Po((s : ℝ≥0)).real {s} := poissonMeasure_real_singleton_pos s hs_pos
    rw [← hstep, div_self hpos.ne']
  have hβ_anti : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ s → β (i + 1) ≤ β i := by
    intro i hi1 him
    have hstep_left := poissonMeasure_real_singleton_succ (s : ℝ≥0) (s - (i + 1))
    have hsub : s - (i + 1) + 1 = s - i := by omega
    rw [hsub] at hstep_left
    have hstep_right := poissonMeasure_real_singleton_succ (s : ℝ≥0) (s + i - 1)
    have hadd1 : s + i - 1 + 1 = s + i := by omega
    rw [hadd1] at hstep_right
    simp only [NNReal.coe_natCast] at hstep_left hstep_right
    have hs_real_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hsub_pos : (0 : ℝ) < ((s - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - i)
    have hadd_pos : (0 : ℝ) < ((s + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s + i)
    have hpos_r1 : 0 < Po((s : ℝ≥0)).real {s + i - 1} :=
      poissonMeasure_real_singleton_pos (s + i - 1) hs_pos
    have hβ_eq : β (i + 1) =
        β i * ((((s - i : ℕ) : ℝ) * ((s + i : ℕ) : ℝ)) / (s : ℝ) ^ 2) := by
      dsimp [β]
      rw [hstep_right]
      have hleft_eq : Po((s : ℝ≥0)).real {s - (i + 1)} =
          Po((s : ℝ≥0)).real {s - i} * (((s - i : ℕ) : ℝ) / (s : ℝ)) := by
        rw [hstep_left]
        field_simp
      rw [hleft_eq]
      field_simp
    have hquad_le : ((s - i : ℕ) : ℝ) * ((s + i : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by
      have hcast_sub : ((s - i : ℕ) : ℝ) = (s : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
      have hcast_add : ((s + i : ℕ) : ℝ) = (s : ℝ) + (i : ℝ) := by push_cast; ring
      rw [hcast_sub, hcast_add]
      nlinarith
    have hfac_le : (((s - i : ℕ) : ℝ) * ((s + i : ℕ) : ℝ)) / (s : ℝ) ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hs_real_pos)).mpr hquad_le
    have hβ_nn : 0 ≤ β i := div_nonneg measureReal_nonneg measureReal_nonneg
    rw [hβ_eq]
    exact mul_le_of_le_one_right hβ_nn hfac_le
  have hβ_le_one_all : ∀ i : ℕ, 1 ≤ i → i ≤ s → β i ≤ 1 := by
    intro i hi1
    induction i, hi1 using Nat.le_induction with
    | base => intro _; exact hβ1.le
    | succ k hk1 ih => intro hks; exact (hβ_anti k hk1 hks).trans (ih (by omega))
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hβ_le_one : β i ≤ 1 := hβ_le_one_all i hi.1 hi.2
  have hpos_r : 0 < Po((s : ℝ≥0)).real {s + i - 1} :=
    poissonMeasure_real_singleton_pos (s + i - 1) hs_pos
  exact (div_le_one hpos_r).mp hβ_le_one

/-- Any random variable `S` with law `Po(s)` for a positive integer `s : ℕ` is right-skewed with
mode `s`. -/
theorem isRightSkewedWithMode_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℕ} {s : ℕ} (hs : 1 ≤ s) (hS : HasLaw S Po((s : ℝ≥0)) P) :
    IsRightSkewedWithMode P S s :=
  (isRightSkewedWithMode_id_iff_of_hasLaw hS).mp (isRightSkewedWithMode_poissonMeasure hs)

/-! ### 3. Simmons-type tail bound, boundary bound, and Poisson left-loadedness -/

private theorem poissonMeasure_tail_and_leftLoaded {m : ℕ} (hm : 1 ≤ m) :
    Po((m : ℝ≥0)).real {k | m + 1 ≤ k} < Po((m : ℝ≥0)).real {k | k ≤ m - 1} ∧
      IsLeftLoadedL1 Po((m : ℝ≥0)) id m ∧ IsLeftLoadedL2 Po((m : ℝ≥0)) id m := by
  have hm_pos : (0 : ℝ≥0) < (m : ℝ≥0) := by exact_mod_cast hm
  have hX_int : Integrable (fun k : ℕ ↦ (id k : ℝ)) Po((m : ℝ≥0)) :=
    integrable_natCast_poissonMeasure (m : ℝ≥0)
  have hm_exp : ∫ k : ℕ, (id k : ℝ) ∂Po((m : ℝ≥0)) = (m : ℝ) := by
    simpa only [id_eq, NNReal.coe_natCast] using
      TauCeti.Probability.integral_natCast_poissonMeasure (m : ℝ≥0)
  have hpos_tail : 0 < Po((m : ℝ≥0)).real {k : ℕ | 2 * m + 1 ≤ id k} := by
    have hsub : ({2 * m + 1} : Set ℕ) ⊆ {k : ℕ | 2 * m + 1 ≤ id k} := fun k hk ↦ by
      simp only [Set.mem_singleton_iff] at hk
      simp [hk]
    exact lt_of_lt_of_le (poissonMeasure_real_singleton_pos (2 * m + 1) hm_pos)
      (measureReal_mono hsub)
  have hpmf_pos : ∀ i ∈ Finset.Icc 1 m, 0 < Po((m : ℝ≥0)).real {k : ℕ | id k = m - i} :=
    fun i _ ↦ poissonMeasure_real_singleton_pos (m - i) hm_pos
  refine tailBalanceTerm_one_pos_and_isLeftLoadedL1_of_uShaped_ratio hm hX_int hm_exp hpos_tail
    hpmf_pos ?_
  intro hm2
  refine ⟨?_, (m : ℝ), fun i hi1 him ↦ ?_⟩
  · have hsub1 : (m - 1) + 1 = m := by omega
    have hstep1 := poissonMeasure_real_singleton_succ (m : ℝ≥0) (m - 1)
    have hstep2 := poissonMeasure_real_singleton_succ (m : ℝ≥0) m
    rw [hsub1] at hstep1
    simp only [NNReal.coe_natCast] at hstep1 hstep2
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hm_ne, mul_one] at hstep1
    have hpos_sub : 0 < Po((m : ℝ≥0)).real {m - 1} :=
      poissonMeasure_real_singleton_pos (m - 1) hm_pos
    have hden_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlt_ratio : (m : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hden_pos]
      push_cast
      linarith
    simp only [Set.ofPred_eq_eq_singleton]
    calc
      Po((m : ℝ≥0)).real {m + 1}
        = Po((m : ℝ≥0)).real {m} * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := hstep2
      _ = Po((m : ℝ≥0)).real {m - 1} * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by rw [← hstep1]
      _ < Po((m : ℝ≥0)).real {m - 1} := mul_lt_of_lt_one_right hpos_sub hlt_ratio
  · simp only [Set.ofPred_eq_eq_singleton]
    have hsucc_plus := poissonMeasure_real_singleton_succ (m : ℝ≥0) (m + i)
    have hsucc_minus := poissonMeasure_real_singleton_succ (m : ℝ≥0) (m - (i + 1))
    have hsub_eq : m - (i + 1) + 1 = m - i := by omega
    have hadd_eq : m + (i + 1) = m + i + 1 := by omega
    rw [hsub_eq] at hsucc_minus
    rw [hadd_eq]
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsub_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - i)
    have hadd_pos : (0 : ℝ) < ((m + i + 1 : ℕ) : ℝ) := by positivity
    have hpmf_plus_pos : 0 < Po((m : ℝ≥0)).real {m + i} :=
      poissonMeasure_real_singleton_pos (m + i) hm_pos
    have hpmf_minus_pos : 0 < Po((m : ℝ≥0)).real {m - i} :=
      poissonMeasure_real_singleton_pos (m - i) hm_pos
    have hpmf_minus_succ_pos : 0 < Po((m : ℝ≥0)).real {m - (i + 1)} :=
      poissonMeasure_real_singleton_pos (m - (i + 1)) hm_pos
    have hminus_eq : Po((m : ℝ≥0)).real {m - (i + 1)} =
        Po((m : ℝ≥0)).real {m - i} * (((m - i : ℕ) : ℝ) / (m : ℝ)) := by
      rw [hsucc_minus, NNReal.coe_natCast]
      field_simp
    have hratio_eq :
        Po((m : ℝ≥0)).real {m + i + 1} / Po((m : ℝ≥0)).real {m - (i + 1)} =
          (Po((m : ℝ≥0)).real {m + i} / Po((m : ℝ≥0)).real {m - i}) *
            ((m : ℝ) ^ 2 / (((m - i : ℕ) : ℝ) * ((m + i + 1 : ℕ) : ℝ))) := by
      rw [hsucc_plus, hminus_eq, NNReal.coe_natCast]
      field_simp
    have hβ_pos : 0 < Po((m : ℝ≥0)).real {m + i} / Po((m : ℝ≥0)).real {m - i} :=
      div_pos hpmf_plus_pos hpmf_minus_pos
    have hden_pos : 0 < ((m - i : ℕ) : ℝ) * ((m + i + 1 : ℕ) : ℝ) := mul_pos hsub_pos hadd_pos
    rw [hratio_eq, le_mul_iff_one_le_right hβ_pos, one_le_div hden_pos]
    have hcast_sub : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
    have hcast_add : ((m + i + 1 : ℕ) : ℝ) = (m : ℝ) + (i : ℝ) + 1 := by push_cast; ring
    rw [hcast_sub, hcast_add]
    constructor <;> intro h <;> linarith

/-- Simmons-type strict tail inequality on `Po(m)`: for every positive integer `m : ℕ`,
`Po(m).real {k | m + 1 ≤ k} < Po(m).real {k | k ≤ m - 1}`. -/
theorem poissonMeasure_real_ge_add_one_lt_le_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Po((m : ℝ≥0)).real {k | m + 1 ≤ k} < Po((m : ℝ≥0)).real {k | k ≤ m - 1} :=
  (poissonMeasure_tail_and_leftLoaded hm).1

/-- Simmons-type strict tail inequality: if `X ~ Po(m)` with positive integer `m : ℕ`, then
`P(X ≥ m + 1) < P(X ≤ m - 1)`. -/
theorem measureReal_ge_add_one_lt_le_sub_one_of_hasLaw_poissonMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hX : HasLaw X Po((m : ℝ≥0)) P) :
    P.real {ω | m + 1 ≤ X ω} < P.real {ω | X ω ≤ m - 1} := by
  have hm1 : MeasurableSet {n : ℕ | m + 1 ≤ n} := measurableSet_Ici
  have hm2 : MeasurableSet {n : ℕ | n ≤ m - 1} := measurableSet_Iic
  rw [hX.measureReal_eq hm1, hX.measureReal_eq hm2]
  exact poissonMeasure_real_ge_add_one_lt_le_sub_one hm

/-- For `m ≥ 3`, `Po(m)` puts at least as much mass on `{k | 2 * m ≤ k}` as on `{0}`. -/
theorem poissonMeasure_real_zero_le_ge_two_mul {m : ℕ} (hm : 3 ≤ m) :
    Po((m : ℝ≥0)).real {0} ≤ Po((m : ℝ≥0)).real {k | 2 * m ≤ k} := by
  have h0 : Po((m : ℝ≥0)).real {0} = Real.exp (-((m : ℝ≥0) : ℝ)) := by
    simp [poissonMeasure_real_singleton]
  have h2m : Po((m : ℝ≥0)).real {2 * m} =
      Real.exp (-((m : ℝ≥0) : ℝ)) * (((m : ℝ≥0) : ℝ) ^ (2 * m) / ((2 * m) ! : ℝ)) := by
    rw [poissonMeasure_real_singleton, mul_div_assoc]
  have hfac_le : ((2 * m) ! : ℝ) ≤ ((m : ℝ≥0) : ℝ) ^ (2 * m) := by
    exact_mod_cast two_mul_factorial_le_pow hm
  have hfac_pos : (0 : ℝ) < ((2 * m) ! : ℝ) := by positivity
  have hratio_ge : 1 ≤ ((m : ℝ≥0) : ℝ) ^ (2 * m) / ((2 * m) ! : ℝ) :=
    (one_le_div hfac_pos).mpr hfac_le
  have hpt : Po((m : ℝ≥0)).real {0} ≤ Po((m : ℝ≥0)).real {2 * m} := by
    rw [h0, h2m]
    exact le_mul_of_one_le_right (Real.exp_pos _).le hratio_ge
  have hsub : ({2 * m} : Set ℕ) ⊆ {k : ℕ | 2 * m ≤ k} := fun k hk ↦ by
    simp only [Set.mem_singleton_iff] at hk
    simp [hk]
  exact hpt.trans (measureReal_mono hsub)

/-- If `X ~ Po(m)` with integer `m ≥ 3`, then `P(X = 0) ≤ P(X ≥ 2m)`. -/
theorem measureReal_eq_zero_le_ge_two_mul_of_hasLaw_poissonMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} (hm : 3 ≤ m)
    (hX : HasLaw X Po((m : ℝ≥0)) P) :
    P.real {ω | X ω = 0} ≤ P.real {ω | 2 * m ≤ X ω} := by
  have hm0 : MeasurableSet {n : ℕ | n = 0} := MeasurableSet.singleton 0
  have hm2 : MeasurableSet {n : ℕ | 2 * m ≤ n} := measurableSet_Ici
  rw [hX.measureReal_eq hm0, hX.measureReal_eq hm2]
  exact poissonMeasure_real_zero_le_ge_two_mul hm

/-- For every positive integer `m : ℕ`, `Po(m)` satisfies sign-change left-loadedness `(L_1)`. -/
theorem isLeftLoadedL1_poissonMeasure {m : ℕ} (hm : 1 ≤ m) :
    IsLeftLoadedL1 Po((m : ℝ≥0)) id m :=
  (poissonMeasure_tail_and_leftLoaded hm).2.1

/-- Any random variable `X ~ Po(m)` with positive integer `m : ℕ` satisfies `(L_1)`. -/
theorem isLeftLoadedL1_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m) (hX : HasLaw X Po((m : ℝ≥0)) P) :
    IsLeftLoadedL1 P X m :=
  (isLeftLoadedL1_id_iff_of_hasLaw hX).mp (isLeftLoadedL1_poissonMeasure hm)

/-- For every positive integer `m : ℕ`, `Po(m)` satisfies partial-sum left-loadedness `(L_2)`. -/
theorem isLeftLoadedL2_poissonMeasure {m : ℕ} (hm : 1 ≤ m) :
    IsLeftLoadedL2 Po((m : ℝ≥0)) id m :=
  (poissonMeasure_tail_and_leftLoaded hm).2.2

/-- Any random variable `X ~ Po(m)` with positive integer `m : ℕ` satisfies partial-sum
left-loadedness `(L_2)`. -/
theorem isLeftLoadedL2_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m) (hX : HasLaw X Po((m : ℝ≥0)) P) :
    IsLeftLoadedL2 P X m :=
  (isLeftLoadedL2_id_iff_of_hasLaw hX).mp (isLeftLoadedL2_poissonMeasure hm)

/-- For every positive integer `m : ℕ`, `Po(m)` is left-loaded with integer mean `m`. -/
theorem isLeftLoadedWithMean_poissonMeasure {m : ℕ} (hm : 1 ≤ m) :
    IsLeftLoadedWithMean Po((m : ℝ≥0)) id m := by
  have hX_int : Integrable (fun k : ℕ ↦ (id k : ℝ)) Po((m : ℝ≥0)) :=
    integrable_natCast_poissonMeasure (m : ℝ≥0)
  have hm_exp : ∫ k : ℕ, (id k : ℝ) ∂Po((m : ℝ≥0)) = (m : ℝ) := by
    simpa only [id_eq, NNReal.coe_natCast] using
      TauCeti.Probability.integral_natCast_poissonMeasure (m : ℝ≥0)
  exact IsLeftLoadedWithMean.of_l1 hX_int hm_exp (isLeftLoadedL1_poissonMeasure hm)

/-- Any random variable `X ~ Po(m)` with positive integer `m : ℕ` is left-loaded with mean `m`. -/
theorem isLeftLoadedWithMean_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m) (hX : HasLaw X Po((m : ℝ≥0)) P) :
    IsLeftLoadedWithMean P X m :=
  (isLeftLoadedWithMean_id_iff_of_hasLaw hX).mp (isLeftLoadedWithMean_poissonMeasure hm)

/-- Any random variable `X ~ Po(m)` with integer `m ≥ 3` is left-loaded with mean `m`. -/
theorem isLeftLoadedWithMean_of_three_le_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} (hm : 3 ≤ m) (hX : HasLaw X Po((m : ℝ≥0)) P) :
    IsLeftLoadedWithMean P X m :=
  isLeftLoadedWithMean_of_hasLaw_poissonMeasure (by omega) hX

/-! ### 4. Tail monotonicity for sums of independent Poisson variables and Teicher's inequality -/

/-- Tail monotonicity for sums of independent Poisson random variables: if `{X_i}` are mutually
independent with `X_i ~ Po(l_i)` for positive integers `l_i` satisfying
`l_k ≤ ∑ i ∈ Finset.range k, l_i` for `1 ≤ k`, then
`P(∑_{i < k+1} X_i ≥ ∑_{i < k+1} l_i) ≤ P(∑_{i < k} X_i ≥ ∑_{i < k} l_i)`. -/
theorem measureReal_sum_ge_le_of_iIndepFun_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : ℕ → ℕ} {X : ℕ → Ω → ℕ}
    (hl_pos : ∀ i, 1 ≤ l i)
    (hl_sum : ∀ k, 1 ≤ k → l k ≤ ∑ i ∈ Finset.range k, l i)
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Po((l i : ℝ≥0)) P)
    {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | ∑ i ∈ Finset.range (k + 1), l i ≤ ∑ i ∈ Finset.range (k + 1), X i ω} ≤
      P.real {ω | ∑ i ∈ Finset.range k, l i ≤ ∑ i ∈ Finset.range k, X i ω} := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let s : ℕ := ∑ i ∈ Finset.range k, l i
  let m : ℕ := l k
  have hm1 : 1 ≤ m := hl_pos k
  have hms : m ≤ s := hl_sum k hk
  have hs1 : 1 ≤ s := hm1.trans hms
  let S : Ω → ℕ := fun ω ↦ ∑ i ∈ Finset.range k, X i ω
  have hS_law : HasLaw S Po((s : ℝ≥0)) P := by
    have hlaw := hindep.hasLaw_sum_poissonMeasure (r := fun i ↦ (l i : ℝ≥0))
      (s := Finset.range k) fun i _ ↦ hX i
    have hrate : ∑ i ∈ Finset.range k, (l i : ℝ≥0) = (s : ℝ≥0) := by
      dsimp [s]
      push_cast
      rfl
    rwa [hrate] at hlaw
  have hindep_SX : IndepFun S (X k) P := by
    have h := hindep.indepFun_sum_range_succ₀ (fun i ↦ (hX i).aemeasurable) k
    have hfun : (∑ i ∈ Finset.range k, X i) = S := by
      funext ω
      exact Finset.sum_apply ω (Finset.range k) X
    rwa [hfun] at h
  have hS_skew : IsRightSkewedWithMode P S s :=
    isRightSkewedWithMode_of_hasLaw_poissonMeasure hs1 hS_law
  have hX_load : IsLeftLoadedWithMean P (X k) m :=
    isLeftLoadedWithMean_of_hasLaw_poissonMeasure hm1 (hX k)
  have hbound := measureReal_add_ge_le_of_rightSkewed_of_leftLoaded hm1 hms hS_law.aemeasurable
    hindep_SX hS_skew hX_load
  have hl_succ : ∑ i ∈ Finset.range (k + 1), l i = s + m := Finset.sum_range_succ l k
  have hX_succ : ∀ ω, ∑ i ∈ Finset.range (k + 1), X i ω = S ω + X k ω := fun ω ↦
    Finset.sum_range_succ (fun i ↦ X i ω) k
  simp_rw [hl_succ, hX_succ]
  exact hbound

/-- Coordinate projections on an infinite product of Poisson measures `Po(l_i)` are mutually
independent. -/
theorem iIndepFun_coord_infinitePi_poissonMeasure (l : ℕ → ℕ) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i)
      (Measure.infinitePi fun i ↦ Po((l i : ℝ≥0))) :=
  iIndepFun_infinitePi (X := fun _ (n : ℕ) ↦ n) fun _ ↦ measurable_id

/-- Each coordinate projection `ω ↦ ω i` under `Measure.infinitePi (fun j ↦ Po(l_j))` has law
`Po(l_i)`. -/
theorem hasLaw_coord_infinitePi_poissonMeasure (l : ℕ → ℕ) (i : ℕ) :
    HasLaw (fun ω : ℕ → ℕ ↦ ω i) Po((l i : ℝ≥0))
      (Measure.infinitePi fun j ↦ Po((l j : ℝ≥0))) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

/-- Teicher's inequality: for every positive integer `k : ℕ`,
`Po(k + 1).real {j | k + 1 ≤ j} ≤ Po(k).real {j | k ≤ j}`. -/
theorem poissonMeasure_tail_self_antitone {k : ℕ} (hk : 1 ≤ k) :
    Po(((k + 1 : ℕ) : ℝ≥0)).real {j | k + 1 ≤ j} ≤ Po((k : ℝ≥0)).real {j | k ≤ j} := by
  let l : ℕ → ℕ := fun _ ↦ 1
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun i ↦ Po((l i : ℝ≥0))
  let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  have hl_pos : ∀ i, 1 ≤ l i := fun _ ↦ le_rfl
  have hl_sum : ∀ m, 1 ≤ m → l m ≤ ∑ i ∈ Finset.range m, l i := fun m hm ↦ by
    simpa [l] using hm
  have hindep : iIndepFun X P := iIndepFun_coord_infinitePi_poissonMeasure l
  have hX : ∀ i, HasLaw (X i) Po((l i : ℝ≥0)) P :=
    hasLaw_coord_infinitePi_poissonMeasure l
  have hmono := measureReal_sum_ge_le_of_iIndepFun_poissonMeasure hl_pos hl_sum hindep hX hk
  have hsum_l : ∀ n : ℕ, ∑ i ∈ Finset.range n, l i = n := fun n ↦ by
    simp [l]
  have hS_law : ∀ n : ℕ, HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) Po((n : ℝ≥0)) P := by
    intro n
    have hlaw := hindep.hasLaw_sum_poissonMeasure (r := fun i ↦ (l i : ℝ≥0))
      (s := Finset.range n) fun i _ ↦ hX i
    have hrate : ∑ i ∈ Finset.range n, (l i : ℝ≥0) = (n : ℝ≥0) := by
      simp [l]
    rwa [hrate] at hlaw
  have hleft : P.real {ω | ∑ i ∈ Finset.range (k + 1), l i ≤ ∑ i ∈ Finset.range (k + 1), X i ω} =
      Po(((k + 1 : ℕ) : ℝ≥0)).real {j | k + 1 ≤ j} := by
    rw [hsum_l (k + 1)]
    exact (hS_law (k + 1)).measureReal_eq measurableSet_Ici
  have hright : P.real {ω | ∑ i ∈ Finset.range k, l i ≤ ∑ i ∈ Finset.range k, X i ω} =
      Po((k : ℝ≥0)).real {j | k ≤ j} := by
    rw [hsum_l k]
    exact (hS_law k).measureReal_eq measurableSet_Ici
  linarith [hmono, hleft, hright]

/-! ### 5. Intended-domain joint non-vacuity witness -/

/-- A non-identically-distributed sequence of positive integer Poisson rates `(2, 1, 3, 6, 12, ...)`
satisfying `l k ≤ ∑ i ∈ Finset.range k, l i` for all `1 ≤ k`. -/
def nonConstPoissonRates : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => 3 * 2 ^ n

/-- Every term of `nonConstPoissonRates` is at least `1`. -/
theorem one_le_nonConstPoissonRates (i : ℕ) : 1 ≤ nonConstPoissonRates i := by
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ n =>
      change 1 ≤ 3 * 2 ^ n
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      omega

/-- `nonConstPoissonRates` is non-constant (`l 0 = 2 ≠ 1 = l 1`). -/
theorem nonConstPoissonRates_zero_ne_one : nonConstPoissonRates 0 ≠ nonConstPoissonRates 1 := by
  decide

/-- Prefix sums of `nonConstPoissonRates` satisfy `∑_{i < n + 2} l_i = 3 * 2 ^ n`. -/
theorem sum_range_add_two_nonConstPoissonRates (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), nonConstPoissonRates i = 3 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change 3 * 2 ^ n + 3 * 2 ^ n = 3 * 2 ^ (n + 1)
    ring

/-- For every `k ≥ 1`, `nonConstPoissonRates k ≤ ∑ i ∈ Finset.range k, nonConstPoissonRates i`. -/
theorem nonConstPoissonRates_le_sum_range {k : ℕ} (hk : 1 ≤ k) :
    nonConstPoissonRates k ≤ ∑ i ∈ Finset.range k, nonConstPoissonRates i := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => decide
    | succ n =>
      rw [sum_range_add_two_nonConstPoissonRates n]
      rfl

/-- Intended-domain joint non-vacuity witness: on the infinite product probability space
`Measure.infinitePi (fun i : ℕ ↦ Po((nonConstPoissonRates i : ℝ≥0)))`, the coordinate projections
form an independent, non-identically-distributed Poisson family satisfying all hypotheses and the
tail-monotonicity conclusion of `measureReal_sum_ge_le_of_iIndepFun_poissonMeasure`. -/
theorem nonConstPoissonRates_infinitePi_tail_monotone {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun i : ℕ ↦ Po((nonConstPoissonRates i : ℝ≥0))
    P.real {ω : ℕ → ℕ | ∑ i ∈ Finset.range (k + 1), nonConstPoissonRates i ≤
        ∑ i ∈ Finset.range (k + 1), ω i} ≤
      P.real {ω : ℕ → ℕ | ∑ i ∈ Finset.range k, nonConstPoissonRates i ≤
        ∑ i ∈ Finset.range k, ω i} :=
  measureReal_sum_ge_le_of_iIndepFun_poissonMeasure
    one_le_nonConstPoissonRates
    (fun _ hk' ↦ nonConstPoissonRates_le_sum_range hk')
    (iIndepFun_coord_infinitePi_poissonMeasure nonConstPoissonRates)
    (hasLaw_coord_infinitePi_poissonMeasure nonConstPoissonRates)
    hk

end Papers.arxiv_2011_11795
