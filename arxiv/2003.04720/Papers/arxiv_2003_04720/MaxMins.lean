module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Pandey, "The mean and variance in
   coupons required to complete a collection", arXiv:2003.04720 (v1),
   https://arxiv.org/abs/2003.04720v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04720.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum-of-Minimums Identity and Expected Collection Time

This module formalizes the maximum-of-minimums approach to the coupon collector's problem from
`coupon_collectors.tex` (Section 2, lines 146–164, together with
the unequal-probability and uniform-probability expectation results).

## Main declarations

* `Papers.arxiv_2003_04720.collectionTime_eq_sum_powerset_subsetFirstHit`,
  `Papers.arxiv_2003_04720.collectionTime_eq_sum_powersetCard_subsetFirstHit`:
  pathwise maximum-of-minimums identities expressing the total coupon collection time as an
  alternating sum of subset hitting times over nonempty subsets and grouped by subset cardinality.
* `Papers.arxiv_2003_04720.integral_collectionTime_eq_alternating_sum`,
  `Papers.arxiv_2003_04720.integral_collectionTime_eq_alternating_sum_card`:
  expected collection time for unequal coupon probabilities `p` with strictly positive weights.
* `Papers.arxiv_2003_04720.integral_subsetFirstHit_uniform`,
  `Papers.arxiv_2003_04720.integral_collectionTime_uniform_via_maxMins`:
  specialization to `uniformSimplex n`, recovering `(n : ℝ) * harmonic n`.
* `Papers.arxiv_2003_04720.thm_p3_trailing_index_ne`,
  `Papers.arxiv_2003_04720.max_mins_nonstrict_ne`:
  counterexamples documenting the trailing-index typo and non-strict index inequalities in the
  source presentation.

## Source correspondence

* `coupon_collectors.tex`:
  * Section 2 (lines 146–164): pathwise max-of-mins identity and subset-minimum geometric law.
  * Unequal-probability expectation formula (lines 99–103 and 150–160).
  * Uniform-probability specialization (lines 87–91 and 159–162).

## Formalization Notes

* In `coupon_collectors.tex` (lines 99–103), the unequal-probability
  expectation statement writes `m` instead of `n` in the trailing term
  `(-1)^{m-1} / (p_1 + ... + p_m)` (disagreeing with `11 / 2` at `n = 3, m = 2` for the uniform
  simplex; see `thm_p3_trailing_index_ne`), and skips intermediate subset sums over all `k`-element
  subsets.
* Line 148 cites the second theorem (uniform variance) instead of the third theorem (unequal-
  probability mean), while line 163 notes that variance is not obtained by this method.
* Line 157 writes non-strict index inequalities `1 ≤ j ≤ k ≤ n` in the pairwise minimum sum;
  diagonal terms `j = k` must be excluded (see `max_mins_nonstrict_ne`).
-/

@[expose] public section

open Convexity Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2003_04720

/-! ### Pathwise Maximum-of-Minimums Identities -/

private lemma natCast_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ) :
    ((s.sup' hs f : ℕ) : ℝ) = s.sup' hs (fun i => (f i : ℝ)) := by
  apply le_antisymm
  · obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hsup]
    exact Finset.le_sup' (fun j => (f j : ℝ)) hi
  · refine Finset.sup'_le hs _ fun i hi => ?_
    exact Nat.cast_le.mpr (Finset.le_sup' f hi)

private lemma natCast_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ) :
    ((s.inf' hs f : ℕ) : ℝ) = s.inf' hs (fun i => (f i : ℝ)) := by
  apply le_antisymm
  · refine Finset.le_inf' hs _ fun i hi => ?_
    exact Nat.cast_le.mpr (Finset.inf'_le f hi)
  · obtain ⟨i, hi, hinf⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hinf]
    exact Finset.inf'_le (fun j => (f j : ℝ)) hi

/-- **Pathwise maximum-of-minimums identity.** For any positive `n` and any sequence
`ω : ℕ → Fin n` in which every coupon appears at least once,
$$\mathrm{collectionTime}(\omega)
  = \sum_{\emptyset \neq S \subseteq \mathrm{Fin}\,n} (-1)^{|S| - 1} \cdot
    \mathrm{subsetFirstHit}(\omega, S).$$ -/
theorem collectionTime_eq_sum_powerset_subsetFirstHit {n : ℕ} [NeZero n]
    {ω : ℕ → Fin n} (hω : ∀ j : Fin n, ∃ r, ω r = j) :
    (collectionTime ω : ℝ) =
      ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) * (subsetFirstHit ω S.1 : ℝ) := by
  rw [collectionTime_eq_sup'_firstHit hω,
    natCast_sup' Finset.univ Finset.univ_nonempty (firstHit ω),
    Finset.sup'_eq_sum_powerset_inf'_real]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hSne : S.1.Nonempty := (Finset.mem_filter.mp S.2).2
  rw [← natCast_inf' S.1 hSne (firstHit ω),
    ← subsetFirstHit_eq_inf'_firstHit hSne (fun j _ => hω j)]

/-- **Cardinality-grouped pathwise maximum-of-minimums identity.** For any positive `n` and any
sequence `ω : ℕ → Fin n` in which every coupon appears at least once,
$$\mathrm{collectionTime}(\omega)
  = \sum_{k=1}^n (-1)^{k - 1} \sum_{|S| = k} \mathrm{subsetFirstHit}(\omega, S).$$ -/
theorem collectionTime_eq_sum_powersetCard_subsetFirstHit {n : ℕ} [NeZero n]
    {ω : ℕ → Fin n} (hω : ∀ j : Fin n, ∃ r, ω r = j) :
    (collectionTime ω : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
        ∑ S ∈ Finset.univ.powersetCard k, (subsetFirstHit ω S : ℝ) := by
  rw [collectionTime_eq_sup'_firstHit hω,
    natCast_sup' Finset.univ Finset.univ_nonempty (firstHit ω),
    Finset.sup'_eq_sum_powersetCard_inf' Finset.univ Finset.univ_nonempty
      (fun j => (firstHit ω j : ℝ))]
  have hinner : ∀ k ∈ (Finset.Icc 1 (Finset.univ : Finset (Fin n)).card).attach,
      (∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard k.1).attach,
        t.1.inf' (Finset.card_pos.mp (by
          have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
          rw [(Finset.mem_powersetCard.mp t.2).2]
          exact hk)) (fun j => (firstHit ω j : ℝ))) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k.1, (subsetFirstHit ω S : ℝ) := by
    intro k _
    rw [← Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard k.1)
      (fun S => (subsetFirstHit ω S : ℝ))]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
    have htc : t.1.card = k.1 := (Finset.mem_powersetCard.mp t.2).2
    have htne : t.1.Nonempty := Finset.card_pos.mp (by omega)
    rw [← natCast_inf' t.1 htne (firstHit ω),
      ← subsetFirstHit_eq_inf'_firstHit htne (fun j _ => hω j)]
  have houter :
      (∑ k ∈ (Finset.Icc 1 (Finset.univ : Finset (Fin n)).card).attach,
        (-1 : ℤ) ^ (k.1 - 1) •
          ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard k.1).attach,
            t.1.inf' (Finset.card_pos.mp (by
              have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
              rw [(Finset.mem_powersetCard.mp t.2).2]
              exact hk)) (fun j => (firstHit ω j : ℝ))) =
      ∑ k ∈ (Finset.Icc 1 (Finset.univ : Finset (Fin n)).card).attach,
        (-1 : ℝ) ^ (k.1 - 1) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k.1,
            (subsetFirstHit ω S : ℝ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hinner k hk]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [houter, Finset.sum_attach (Finset.Icc 1 (Finset.univ : Finset (Fin n)).card)
    (fun k => (-1 : ℝ) ^ (k - 1) *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (subsetFirstHit ω S : ℝ)),
    Finset.card_fin]

/-! ### Expected Collection Time for Unequal and Uniform Probabilities -/

private lemma sum_weights_pos_of_nonempty {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) {S : Finset (Fin n)} (hS : S.Nonempty) :
    0 < ∑ j ∈ S, (p.weights j : ℝ) :=
  Finset.sum_pos (fun j _ => NNReal.coe_pos.mpr (hp j)) hS

private lemma integrable_subsetFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    {S : Finset (Fin n)} (hS : 0 < ∑ j ∈ S, (p.weights j : ℝ)) :
    Integrable (fun ω => (subsetFirstHit ω S : ℝ)) (couponLaw p) :=
  (memLp_shiftedGeometric (subsetWeightUnit_ne_zero p hS)
    (hasLaw_subsetFirstHit_sub_one p hS) (ae_one_le_subsetFirstHit p hS) 1).integrable le_rfl

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert ha_int.add hs_int using 1
    ext ω
    simp [Finset.sum_insert ha]

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int := integrable_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [heq, integral_add ha_int hs_int, ih fun i hi => hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

/-- **Expected collection time for unequal coupon probabilities.** When every coupon type
`j : Fin n` has strictly positive probability `p.weights j > 0`,
$$\mathbb{E}[\mathrm{collectionTime}]
  = \sum_{\emptyset \neq S \subseteq \mathrm{Fin}\,n}
    \frac{(-1)^{|S| - 1}}{\sum_{j \in S} p_j}.$$ -/
theorem integral_collectionTime_eq_alternating_sum {n : ℕ} [NeZero n]
    (p : StdSimplex ℝ≥0 (Fin n)) (hp : ∀ j : Fin n, 0 < p.weights j) :
    (couponLaw p)[fun ω => (collectionTime ω : ℝ)] =
      ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ) := by
  have hae : (fun ω => (collectionTime ω : ℝ)) =ᵐ[couponLaw p]
      fun ω => ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) * (subsetFirstHit ω S.1 : ℝ) := by
    filter_upwards [ae_exists_hit p hp] with ω hω
    exact collectionTime_eq_sum_powerset_subsetFirstHit hω
  rw [integral_congr_ae hae, integral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun S _ => ?_
    have hSpos := sum_weights_pos_of_nonempty p hp (Finset.mem_filter.mp S.2).2
    rw [integral_const_mul, integral_subsetFirstHit p hSpos, div_eq_mul_inv]
  · intro S _
    have hSpos := sum_weights_pos_of_nonempty p hp (Finset.mem_filter.mp S.2).2
    exact (integrable_subsetFirstHit p hSpos).const_mul _

/-- **Cardinality-grouped expected collection time for unequal coupon probabilities.** When every
coupon type `j : Fin n` has strictly positive probability `p.weights j > 0`,
$$\mathbb{E}[\mathrm{collectionTime}]
  = \sum_{k=1}^n (-1)^{k - 1} \sum_{|S| = k} \left(\sum_{j \in S} p_j\right)^{-1}.$$ -/
theorem integral_collectionTime_eq_alternating_sum_card {n : ℕ} [NeZero n]
    (p : StdSimplex ℝ≥0 (Fin n)) (hp : ∀ j : Fin n, 0 < p.weights j) :
    (couponLaw p)[fun ω => (collectionTime ω : ℝ)] =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
        ∑ S ∈ Finset.univ.powersetCard k, (∑ j ∈ S, (p.weights j : ℝ))⁻¹ := by
  have hae : (fun ω => (collectionTime ω : ℝ)) =ᵐ[couponLaw p]
      fun ω => ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
        ∑ S ∈ Finset.univ.powersetCard k, (subsetFirstHit ω S : ℝ) := by
    filter_upwards [ae_exists_hit p hp] with ω hω
    exact collectionTime_eq_sum_powersetCard_subsetFirstHit hω
  have hintS : ∀ k ∈ Finset.Icc 1 n, ∀ S ∈ Finset.univ.powersetCard k,
      Integrable (fun ω => (subsetFirstHit ω S : ℝ)) (couponLaw p) := by
    intro k hk S hS
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    exact integrable_subsetFirstHit p
      (sum_weights_pos_of_nonempty p hp (Finset.card_pos.mp (by omega)))
  rw [integral_congr_ae hae, integral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, integral_finset_sum_aux _ (hintS k hk)]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    exact integral_subsetFirstHit p
      (sum_weights_pos_of_nonempty p hp (Finset.card_pos.mp (by omega)))
  · intro k hk
    exact (integrable_finset_sum_aux _ (hintS k hk)).const_mul _

/-- Expected first hitting time of a nonempty coupon subset `S` under the uniform distribution
`uniformSimplex n`, equal to `n / |S|`. -/
lemma integral_subsetFirstHit_uniform {n : ℕ} [NeZero n]
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (couponLaw (uniformSimplex n))[fun ω => (subsetFirstHit ω S : ℝ)] =
      (n : ℝ) / (S.card : ℝ) := by
  have hpos : 0 < ∑ j ∈ S, ((uniformSimplex n).weights j : ℝ) :=
    sum_weights_pos_of_nonempty (uniformSimplex n)
      (fun _ => by simp [NeZero.pos n]) hS
  rw [integral_subsetFirstHit (uniformSimplex n) hpos]
  have hsum : (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) = (S.card : ℝ) / (n : ℝ) := by
    simp [uniformSimplex_weights, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum, inv_div]

/-- **Expected collection time for uniform coupon probabilities via maximum of minimums.**
Specializing the cardinality-grouped alternating expectation formula to `uniformSimplex n` and
evaluating the binomial-harmonic sum gives `n * H_n`. -/
theorem integral_collectionTime_uniform_via_maxMins (n : ℕ) [NeZero n] :
    (couponLaw (uniformSimplex n))[fun ω => (collectionTime ω : ℝ)] =
      (n : ℝ) * harmonic n := by
  have hp : ∀ j : Fin n, 0 < (uniformSimplex n).weights j := fun _ => by
    simp [NeZero.pos n]
  rw [integral_collectionTime_eq_alternating_sum_card (uniformSimplex n) hp]
  have hterm :
      (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
        ∑ S ∈ Finset.univ.powersetCard k,
          (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ))⁻¹) =
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * (Nat.choose n k : ℝ) / (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner :
        (∑ S ∈ Finset.univ.powersetCard k,
          (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ))⁻¹) =
        (Nat.choose n k : ℝ) * ((n : ℝ) / (k : ℝ)) := by
      have hconst : ∀ S ∈ Finset.univ.powersetCard k,
          (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ))⁻¹ = (n : ℝ) / (k : ℝ) := by
        intro S hS
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hsum : (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) = (k : ℝ) / (n : ℝ) := by
          simp [uniformSimplex_weights, Finset.sum_const, nsmul_eq_mul, hScard,
            div_eq_mul_inv]
        rw [hsum, inv_div]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hinner]
    ring
  rw [hterm, Harmonic.sum_neg_one_pow_mul_choose_div_eq_harmonic]

/-! ### Source Discrepancy Counterexamples -/

/-- **Trailing-index mismatch witness for unequal-probability expectation.** At `n = 3` and
`p = uniformSimplex 3`, the true expected collection time is `11 / 2`, whereas evaluating the
unequal-probability formula with trailing index `m = 2` (either with the pairwise sum included,
giving `3`, or omitting intermediate terms, giving `15 / 2`) disagrees with `11 / 2`. -/
theorem thm_p3_trailing_index_ne :
    (couponLaw (uniformSimplex 3))[fun ω => (collectionTime ω : ℝ)] = 11 / 2 ∧
    ((∑ j : Fin 3, ((uniformSimplex 3).weights j : ℝ)⁻¹) -
      (∑ S ∈ Finset.univ.powersetCard 2,
        (∑ j ∈ S, ((uniformSimplex 3).weights j : ℝ))⁻¹) +
      (-1 : ℝ) ^ (2 - 1) /
        (((uniformSimplex 3).weights 0 : ℝ) + ((uniformSimplex 3).weights 1 : ℝ))) ≠
      (couponLaw (uniformSimplex 3))[fun ω => (collectionTime ω : ℝ)] ∧
    ((∑ j : Fin 3, ((uniformSimplex 3).weights j : ℝ)⁻¹) +
      (-1 : ℝ) ^ (2 - 1) /
        (((uniformSimplex 3).weights 0 : ℝ) + ((uniformSimplex 3).weights 1 : ℝ))) ≠
      (couponLaw (uniformSimplex 3))[fun ω => (collectionTime ω : ℝ)] := by
  have hexp : (couponLaw (uniformSimplex 3))[fun ω => (collectionTime ω : ℝ)] = 11 / 2 := by
    rw [integral_collectionTime_uniform_via_maxMins 3]
    have hh3 : (harmonic 3 : ℝ) = 11 / 6 := by
      norm_num [harmonic_succ]
    rw [hh3]
    norm_num
  have hsing : (∑ j : Fin 3, ((uniformSimplex 3).weights j : ℝ)⁻¹) = 9 := by
    simp [uniformSimplex_weights]
    norm_num
  have hpair : (∑ S ∈ Finset.univ.powersetCard 2,
      (∑ j ∈ S, ((uniformSimplex 3).weights j : ℝ))⁻¹) = 9 / 2 := by
    have hconst : ∀ S ∈ Finset.univ.powersetCard 2,
        (∑ j ∈ S, ((uniformSimplex 3).weights j : ℝ))⁻¹ = 3 / 2 := by
      intro S hS
      have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      have hsum : (∑ j ∈ S, ((uniformSimplex 3).weights j : ℝ)) = 2 / 3 := by
        simp [uniformSimplex_weights, Finset.sum_const, nsmul_eq_mul, hScard]
        norm_num
      rw [hsum]
      norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have htrail : (-1 : ℝ) ^ (2 - 1) /
      (((uniformSimplex 3).weights 0 : ℝ) + ((uniformSimplex 3).weights 1 : ℝ)) = -3 / 2 := by
    simp [uniformSimplex_weights]
    norm_num
  refine ⟨hexp, ?_, ?_⟩
  · rw [hexp, hsing, hpair, htrail]
    norm_num
  · rw [hexp, hsing, htrail]
    norm_num

/-- **Non-strict index inequality counterexample for pathwise maximum of minimums.** At `n = 2`
and `ω(r) = r mod 2`, `collectionTime ω = 2`, whereas including diagonal pairs `j = k` via
non-strict index bounds `j ≤ k` yields `-1 ≠ 2`. -/
theorem max_mins_nonstrict_ne :
    let ω : ℕ → Fin 2 := fun r => ⟨r % 2, Nat.mod_lt r (by decide)⟩
    (collectionTime ω : ℝ) = 2 ∧
    ((∑ j : Fin 2, (firstHit ω j : ℝ)) -
      ∑ j : Fin 2, ∑ k ∈ Finset.Ici j, (min (firstHit ω j) (firstHit ω k) : ℝ)) ≠
      (collectionTime ω : ℝ) := by
  intro ω
  have hω : ∀ j : Fin 2, ∃ r, ω r = j := by
    intro j
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hf0 : firstHit ω 0 = 1 := by
    rw [firstHit_eq_subsetFirstHit, subsetFirstHit_eq_succ_iff]
    refine ⟨fun r hr => by omega, ?_⟩
    simp [ω]
  have hf1 : firstHit ω 1 = 2 := by
    rw [firstHit_eq_subsetFirstHit, subsetFirstHit_eq_succ_iff]
    refine ⟨fun r hr => ?_, ?_⟩
    · have hr0 : r = 0 := by omega
      subst hr0
      decide
    · decide
  have hcol : collectionTime ω = 2 := by
    apply le_antisymm
    · rw [collectionTime_le_iff (exists_allCollected_of_forall_exists hω) 2, allCollected_iff]
      intro j
      fin_cases j
      · exact mem_seenUpTo_iff.mpr ⟨0, by decide, rfl⟩
      · exact mem_seenUpTo_iff.mpr ⟨1, by decide, rfl⟩
    · calc
        2 = firstHit ω 1 := hf1.symm
        _ ≤ collectionTime ω := by
          rw [collectionTime_eq_sup'_firstHit hω]
          exact Finset.le_sup' (firstHit ω) (Finset.mem_univ (1 : Fin 2))
  have hcolR : (collectionTime ω : ℝ) = 2 := by
    exact_mod_cast hcol
  refine ⟨hcolR, ?_⟩
  rw [hcolR, Fin.sum_univ_two, Fin.sum_univ_two]
  have hici0 : Finset.Ici (0 : Fin 2) = {0, 1} := by decide
  have hici1 : Finset.Ici (1 : Fin 2) = {1} := by decide
  rw [hici0, hici1, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton,
    hf0, hf1]
  norm_num

end Papers.arxiv_2003_04720
