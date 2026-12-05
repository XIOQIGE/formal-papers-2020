module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Herden, Mark R. Sepanski, Jonathan Stanfill, Cordell C. Hammon, Joel Henningsen,
Henry Ickes, Jorge Marchena Menendez, Taylor Poe, Indalecio Ruiz, and Edward L. Smith,
"Counting the parts divisible by k in all the partitions of n whose parts have multiplicity less
than k", arXiv:2010.02788 (v1), https://arxiv.org/abs/2010.02788v1. Original paper copyright (c)
2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2010_02788.Definitions

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Function for $a_k(n)$

This module formalizes the formal power series generating function for $a_k(n)$ in
`arXiv:2010.02788`, Section 5:

1. `Papers.arxiv_2010_02788.divisiblePartSeries`: the ordinary generating series
   $A_k(q) = \sum_{n=0}^{\infty} a_k(n) q^n \in R\llbracket q \rrbracket$.
2. `Papers.arxiv_2010_02788.divisiblePartWeightTerm` and
   `Papers.arxiv_2010_02788.divisiblePartWeightSeries`: the weighted Lambert-type factor
   $W_k(q) = \sum_{m=1}^{\infty} \frac{\sum_{j=1}^{k-1} j q^{j k m}}{\sum_{j=0}^{k-1} q^{j k m}}$.
3. `Papers.arxiv_2010_02788.divisiblePartSeries_eq_countRestricted_mul_weightSeries`,
   `Papers.arxiv_2010_02788.divisiblePartSeries_eq_tprod_mul_weightSeries`, and
   `Papers.arxiv_2010_02788.pentagonalSeries_mul_divisiblePartSeries`: the product formula
   $$A_k(q) = \left(\prod_{n=1}^{\infty} \frac{1 - q^{kn}}{1 - q^n}\right) W_k(q)$$
   and its denominator-free form $(q; q)_\infty A_k(q) = (q^k; q^k)_\infty W_k(q)$.

## Main declarations

* `Papers.arxiv_2010_02788.divisiblePartSeries`,
  `Papers.arxiv_2010_02788.divisiblePartWeightTerm`,
  `Papers.arxiv_2010_02788.divisiblePartWeightSeries`.
* `Papers.arxiv_2010_02788.coeff_divisiblePartWeightSeries_of_not_dvd`,
  `Papers.arxiv_2010_02788.divisiblePartWeightSeries_eq_expand`.
* `Papers.arxiv_2010_02788.divisiblePartSeries_eq_countRestricted_mul_weightSeries`,
  `Papers.arxiv_2010_02788.divisiblePartSeries_eq_tprod_mul_weightSeries`,
  `Papers.arxiv_2010_02788.pentagonalSeries_mul_countRestrictedSeries`,
  `Papers.arxiv_2010_02788.pentagonalSeries_mul_divisiblePartSeries`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2010.02788`), Section 5:
* Generating function equation: `divisiblePartSeries`, `divisiblePartWeightSeries`,
  `divisiblePartSeries_eq_countRestricted_mul_weightSeries`,
  `divisiblePartSeries_eq_tprod_mul_weightSeries`, `pentagonalSeries_mul_divisiblePartSeries`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2010_02788

open Finset Nat.Partition PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Generating Function for $a_k(n)$ (Section 5) -/

/-- The ordinary generating formal power series $\sum_{n = 0}^{\infty} a_k(n) X^n \in R\llbracket X
\rrbracket$. -/
noncomputable def divisiblePartSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (divisiblePartCount k n : R)

lemma divisiblePartSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    divisiblePartSeries R k = PowerSeries.mk fun n ↦ (divisiblePartCount k n : R) := rfl

@[simp, grind =]
lemma coeff_divisiblePartSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (divisiblePartSeries R k).coeff n = (divisiblePartCount k n : R) :=
  PowerSeries.coeff_mk n _

/-- The $m$-th summand $\frac{\sum_{j=1}^{k-1} j X^{j k m}}{\sum_{j=0}^{k-1} X^{j k m}}$
appearing in the generating function for $a_k(n)$. -/
noncomputable def divisiblePartWeightTerm (R : Type*) [CommRing R] (k m : ℕ) : R⟦X⟧ :=
  (∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * (k * m))) *
    Ring.inverse (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * (k * m)))

lemma divisiblePartWeightTerm_def (R : Type*) [CommRing R] (k m : ℕ) :
    divisiblePartWeightTerm R k m =
      (∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * (k * m))) *
        Ring.inverse (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * (k * m))) := rfl

private lemma constantCoeff_geom_sum_X_pow {R : Type*} [CommRing R] {k a : ℕ}
    (hk : 1 ≤ k) (ha : 0 < a) :
    constantCoeff (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * a)) = 1 := by
  have hk1 : k = (k - 1) + 1 := by omega
  rw [map_sum, hk1, Finset.sum_range_succ']
  simp only [zero_mul, pow_zero, map_one]
  have h0 : ∀ x ∈ Finset.range (k - 1), constantCoeff ((X : R⟦X⟧) ^ ((x + 1) * a)) = 0 := by
    intro x _
    rw [map_pow, constantCoeff_X, zero_pow (Nat.mul_ne_zero (Nat.succ_ne_zero x) ha.ne')]
  rw [Finset.sum_eq_zero h0, zero_add]

private lemma isUnit_geom_sum_X_pow {R : Type*} [CommRing R] {k a : ℕ}
    (hk : 1 ≤ k) (ha : 0 < a) :
    IsUnit (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * a)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_geom_sum_X_pow hk ha]
  exact isUnit_one

private lemma X_pow_dvd_divisiblePartWeightTerm {R : Type*} [CommRing R] (k m : ℕ) :
    (X : R⟦X⟧) ^ (k * m) ∣ divisiblePartWeightTerm R k m := by
  rw [divisiblePartWeightTerm_def]
  refine dvd_mul_of_dvd_left ?_ _
  refine Finset.dvd_sum fun j _ ↦ ?_
  rcases j with _ | j
  · simp
  · rw [Algebra.smul_def, algebraMap_eq]
    refine dvd_mul_of_dvd_right ?_ _
    exact pow_dvd_pow (X : R⟦X⟧) (Nat.le_mul_of_pos_left (k * m) (Nat.succ_pos j))

/-- The infinite sum
$W_k(q) = \sum_{m=1}^{\infty} \frac{\sum_{j=1}^{k-1} j q^{j k m}}{\sum_{j=0}^{k-1} q^{j k m}}$
in `R⟦X⟧` (with `R` endowed with the discrete topology inside the definition so the series is
algebraic and topology-free). -/
noncomputable def divisiblePartWeightSeries (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  let _ : TopologicalSpace R := ⊥
  ∑' i : ℕ, divisiblePartWeightTerm R k (i + 1)

lemma divisiblePartWeightSeries_def (R : Type*) [CommRing R] (k : ℕ) :
    divisiblePartWeightSeries R k =
      let _ : TopologicalSpace R := ⊥
      ∑' i : ℕ, divisiblePartWeightTerm R k (i + 1) := rfl

private lemma summable_divisiblePartWeightTerm (R : Type*) [CommRing R] [TopologicalSpace R]
    {k : ℕ} (hk : 2 ≤ k) :
    Summable fun i : ℕ ↦ divisiblePartWeightTerm R k (i + 1) := by
  refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top R ?_
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d ↦ Filter.eventually_atTop.mpr ⟨d + 1, ?_⟩
  intro i hi
  nontriviality R using Subsingleton.eq_zero (α := R⟦X⟧)
  have hdvd := X_pow_dvd_divisiblePartWeightTerm (R := R) k (i + 1)
  have hord : ((k * (i + 1) : ℕ) : ℕ∞) ≤ (divisiblePartWeightTerm R k (i + 1)).order :=
    PowerSeries.nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hdvd)
  exact lt_of_lt_of_le (by exact_mod_cast (show d < k * (i + 1) by nlinarith)) hord

/-- The `n`-th coefficient of `divisiblePartWeightSeries R k` vanishes whenever `k ∤ n`. -/
theorem coeff_divisiblePartWeightSeries_of_not_dvd (R : Type*) [CommRing R] {k n : ℕ}
    (hk : 2 ≤ k) (hnd : ¬ k ∣ n) :
    (divisiblePartWeightSeries R k).coeff n = 0 := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [divisiblePartWeightSeries_def]
  have hsum := (summable_divisiblePartWeightTerm R hk).hasSum
  rw [WithPiTopology.hasSum_iff_hasSum_coeff] at hsum
  rw [← (hsum n).tsum_eq]
  suffices hzero : ∀ i : ℕ, (divisiblePartWeightTerm R k (i + 1)).coeff n = 0 by
    rw [show (fun i : ℕ ↦ (divisiblePartWeightTerm R k (i + 1)).coeff n) = 0 from funext hzero,
      Pi.zero_def, tsum_zero]
  intro i
  have hk0 : k ≠ 0 := by omega
  have hexp : divisiblePartWeightTerm R k (i + 1) =
      expand k hk0 ((∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * (i + 1))) *
        Ring.inverse (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * (i + 1)))) := by
    rw [divisiblePartWeightTerm_def, map_mul]
    congr 1
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.expand_C,
        map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2; ring
    · have hu := isUnit_geom_sum_X_pow (R := R) (k := k) (a := i + 1) (by omega) (Nat.succ_pos i)
      have hmap : expand k hk0 (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * (i + 1))) =
          ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * (k * (i + 1))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_pow, PowerSeries.expand_X, ← pow_mul]
        congr 1; ring
      rw [← hmap, Ring.inverse_of_isUnit (hu.map (expand k hk0)), Ring.inverse_of_isUnit hu]
      have hmul : expand k hk0 (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * (i + 1))) *
          expand k hk0 ↑(hu.unit⁻¹) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      exact ((hu.map (expand k hk0)).mul_left_cancel
        (by rw [IsUnit.mul_val_inv, hmul])).symm
  rw [hexp, PowerSeries.coeff_expand_of_not_dvd k hk0 _ hnd]

/-- `divisiblePartWeightSeries R k` lies in the image of `expand k`. -/
theorem divisiblePartWeightSeries_eq_expand (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    divisiblePartWeightSeries R k =
      expand k (by omega) (dissect k 0 (divisiblePartWeightSeries R k)) := by
  ext n
  by_cases h : k ∣ n
  · obtain ⟨q, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul, coeff_dissect, add_zero]
  · rw [PowerSeries.coeff_expand_of_not_dvd k (by omega) _ h,
      coeff_divisiblePartWeightSeries_of_not_dvd R hk h]

private lemma g_fac_eq_one_add_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (w : ℕ → R) (hw : ∀ c < k, w c = 1)
    (hw0 : ∀ c ≥ k, w c = 0) :
    (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((i + 1) * j)) =
      1 + ∑' j : ℕ, w (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := by
  have hk1 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk1, Finset.sum_range_succ']
  simp only [mul_zero, pow_zero]
  rw [add_comm]
  congr 1
  symm
  rw [tsum_eq_sum (s := Finset.range (k - 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [hw (j + 1) (by omega), one_smul]
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [hw0 (j + 1) (by omega), zero_smul]

private lemma count_restricted_fiber_card_eq {d k a j : ℕ} (ha_pos : 0 < a) (hj1 : 1 ≤ j)
    (hjk : j < k) (hjad : j * a ≤ d) :
    ((countRestricted (d - j * a) k).filter (fun p ↦ a ∉ p.parts)).card =
      ((countRestricted d k).filter (fun p ↦ p.parts.count a = j)).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun q ↦ ⟨⟨q.1.parts + Multiset.replicate j a,
        fun hi ↦ by
          rw [Multiset.mem_add] at hi
          rcases hi with hi | hi
          · exact q.1.parts_pos hi
          · rw [(Multiset.mem_replicate.mp hi).2]; exact ha_pos,
        by
          rw [Multiset.sum_add, q.1.parts_sum, Multiset.sum_replicate, smul_eq_mul]
          omega⟩,
        by
          rw [Finset.mem_filter, countRestricted, Finset.mem_filter]
          have hq := Finset.mem_filter.mp q.2
          have hqcr := (Finset.mem_filter.mp hq.1).2
          refine ⟨⟨Finset.mem_univ _, fun x _ ↦ ?_⟩, ?_⟩
          · rw [Multiset.count_add, Multiset.count_replicate]
            by_cases hxa : x = a
            · subst hxa
              rw [Multiset.count_eq_zero.mpr hq.2, zero_add, ite_eq_left rfl]
              exact hjk
            · rw [ite_eq_right (Ne.symm hxa), add_zero]
              by_cases hxq : x ∈ q.1.parts
              · exact hqcr x hxq
              · rw [Multiset.count_eq_zero.mpr hxq]; omega
          · rw [Multiset.count_add, Multiset.count_eq_zero.mpr hq.2, zero_add,
              Multiset.count_replicate_self]⟩
      invFun := fun p ↦ ⟨⟨p.1.parts.filter (· ≠ a),
        fun hi ↦ p.1.parts_pos (Multiset.mem_filter.mp hi).1,
        by
          have hp_cnt : p.1.parts.count a = j := (Finset.mem_filter.mp p.2).2
          have hsplit : p.1.parts.filter (· ≠ a) + Multiset.replicate j a = p.1.parts := by
            ext x
            rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
            by_cases hxa : x = a
            · subst hxa
              rw [ite_eq_right (not_not.mpr rfl), zero_add, ite_eq_left rfl, hp_cnt]
            · rw [ite_eq_left hxa, ite_eq_right (Ne.symm hxa), add_zero]
          have hs := congrArg Multiset.sum hsplit
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.1.parts_sum] at hs
          omega⟩,
        by
          rw [Finset.mem_filter, countRestricted, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, fun x hx ↦ ?_⟩, ?_⟩
          · have hx' := Multiset.mem_filter.mp hx
            rw [Multiset.count_filter, ite_eq_left hx'.2]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2 x hx'.1
          · intro ha'
            exact (Multiset.mem_filter.mp ha').2 rfl⟩
      left_inv := fun q ↦ by
        apply Subtype.ext; apply Nat.Partition.ext; ext x
        change ((q.1.parts + Multiset.replicate j a).filter (· ≠ a)).count x = q.1.parts.count x
        rw [Multiset.count_filter, Multiset.count_add, Multiset.count_replicate]
        by_cases hxa : x = a
        · subst hxa
          rw [ite_eq_right (not_not.mpr rfl),
            Multiset.count_eq_zero.mpr (Finset.mem_filter.mp q.2).2]
        · rw [ite_eq_left hxa, ite_eq_right (Ne.symm hxa), add_zero]
      right_inv := fun p ↦ by
        apply Subtype.ext; apply Nat.Partition.ext; ext x
        change (p.1.parts.filter (· ≠ a) + Multiset.replicate j a).count x = p.1.parts.count x
        rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
        by_cases hxa : x = a
        · subst hxa
          rw [ite_eq_right (not_not.mpr rfl), zero_add, ite_eq_left rfl,
            (Finset.mem_filter.mp p.2).2]
        · rw [ite_eq_left hxa, ite_eq_right (Ne.symm hxa), add_zero] }

/-- Key combinatorial generating-function identity for a single `k`-divisible part `a = k * m`:
summing `p.parts.count a` over all `k`-count-restricted partitions gives the product of the
count-restricted generating series with `divisiblePartWeightTerm R k m`. -/
private lemma hasProd_single_part_weighted (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] [DiscreteTopology R] {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    PowerSeries.mk (fun n ↦ (∑ p ∈ countRestricted n k, p.parts.count (k * m) : R)) =
      PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R)) *
        divisiblePartWeightTerm R k m := by
  let a := k * m
  have ha_pos : 0 < a := Nat.mul_pos (by omega) hm
  let f : ℕ → ℕ → R := fun i c ↦
    if i = a then (if c < k then (c : R) else 0)
    else (if c < k then 1 else 0)
  have hsum_eq_prod : ∀ n : ℕ,
      (∑ p ∈ countRestricted n k, (p.parts.count a : R)) =
        ∑ p : n.Partition, if a ∈ p.parts then p.parts.toFinsupp.prod f else 0 := by
    intro n
    trans ∑ p : n.Partition, if p ∈ countRestricted n k then (p.parts.count a : R) else 0
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hcr : p ∈ countRestricted n k
      · rw [ite_eq_left hcr]
        have hlt : ∀ i ∈ p.parts, p.parts.count i < k := (Finset.mem_filter.mp hcr).2
        by_cases ha : a ∈ p.parts
        · rw [ite_eq_left ha, Finsupp.prod, Multiset.toFinsupp_support]
          have hmem : a ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr ha
          rw [← Finset.mul_prod_erase _ _ hmem]
          have hfa : f a (p.parts.toFinsupp a) = (p.parts.count a : R) := by
            simp [f, hlt a ha]
          have hother : ∏ x ∈ p.parts.toFinset.erase a, f x (p.parts.toFinsupp x) = 1 := by
            refine Finset.prod_eq_one fun x hx ↦ ?_
            rw [Finset.mem_erase, Multiset.mem_toFinset] at hx
            simp [f, hx.1, hlt x hx.2]
          rw [hfa, hother, mul_one]
        · rw [ite_eq_right ha, Multiset.count_eq_zero.mpr ha, Nat.cast_zero]
      · rw [ite_eq_right hcr]
        by_cases ha : a ∈ p.parts
        · rw [ite_eq_left ha]
          rw [countRestricted, Finset.mem_filter] at hcr
          push Not at hcr
          obtain ⟨x, hx, hge⟩ := hcr (Finset.mem_univ p)
          rw [Finsupp.prod, Multiset.toFinsupp_support]
          refine (Finset.prod_eq_zero (i := x) (Multiset.mem_toFinset.mpr hx) ?_).symm
          simp only [f, Multiset.toFinsupp_apply]
          by_cases hxa : x = a
          · rw [ite_eq_left hxa, ite_eq_right (not_lt.mpr hge)]
          · rw [ite_eq_right hxa, ite_eq_right (not_lt.mpr hge)]
        · rw [ite_eq_right ha]
  have hmk : PowerSeries.mk (fun n ↦ (∑ p ∈ countRestricted n k, p.parts.count a : R)) =
      PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
        (if a ∈ p.parts then p.parts.toFinsupp.prod f else 0)) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simpa [Nat.cast_sum] using hsum_eq_prod n
  have hgen : PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
      (if a ∈ p.parts then p.parts.toFinsupp.prod f else 0)) *
      (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * a)) =
      PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R)) *
        (∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * a)) := by
    have hcr_prod := hasProd_powerSeriesMk_card_countRestricted R (show 0 < k by omega)
    let g_fac : ℕ → R⟦X⟧ := fun i ↦ ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((i + 1) * j)
    let g_mod : ℕ → R⟦X⟧ := fun i ↦
      if i + 1 = a then ∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * a)
      else g_fac i
    have hg_mod : HasProd g_mod
        (PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
          (if a ∈ p.parts then p.parts.toFinsupp.prod f else 0))) := by
      rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
      intro d
      refine tendsto_atTop_of_eventually_const fun s (hs : Finset.range (max (d + 1) a) ⊆ s) ↦ ?_
      have ha_mem_s : a - 1 ∈ s := hs (Finset.mem_range.mpr (by omega))
      rw [← Finset.mul_prod_erase _ _ ha_mem_s]
      have hg_a : g_mod (a - 1) = ∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * a) := by
        simp [g_mod, Nat.sub_add_cancel ha_pos]
      rw [hg_a]
      have hprod_erase : ∏ i ∈ s.erase (a - 1), g_mod i =
          ∏ i ∈ s.erase (a - 1), g_fac i := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i + 1 ≠ a := by have := (Finset.mem_erase.mp hi).1; omega
        simp [g_mod, hne]
      rw [hprod_erase]
      let f_no_a : ℕ → ℕ → R := fun i c ↦ if i ≠ a ∧ c < k then 1 else 0
      have hgen_no_a_all : ∀ r ≤ d, PowerSeries.coeff r (∏ i ∈ s.erase (a - 1), g_fac i) =
          (genFun f_no_a).coeff r := by
        intro r hr
        have hprod_no_a : HasProd
            (fun i : ℕ ↦ if i + 1 = a then (1 : R⟦X⟧) else g_fac i) (genFun f_no_a) := by
          convert hasProd_genFun f_no_a using 1
          ext1 i
          by_cases hia : i + 1 = a
          · rw [ite_eq_left hia]
            have h0 : ∀ j : ℕ,
                f_no_a (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) = 0 := by
              intro j; simp [f_no_a, hia]
            simp [h0]
          · rw [ite_eq_right hia]
            exact g_fac_eq_one_add_tsum hk i (fun c ↦ f_no_a (i + 1) c)
              (fun c hc ↦ by simp [f_no_a, hia, hc])
              (fun c hc ↦ by simp [f_no_a, not_lt.mpr hc])
        have heq_s : ∏ i ∈ s.erase (a - 1), g_fac i =
            ∏ i ∈ s, (if i + 1 = a then (1 : R⟦X⟧) else g_fac i) := by
          rw [← Finset.mul_prod_erase _ _ ha_mem_s,
            ite_eq_left (Nat.sub_add_cancel ha_pos), one_mul]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [ite_eq_right (by have := (Finset.mem_erase.mp hi).1; omega)]
        rw [heq_s]
        have hcoeff_eq : ∀ t : Finset ℕ, Finset.range r ⊆ t →
            PowerSeries.coeff r (∏ i ∈ t, (if i + 1 = a then (1 : R⟦X⟧) else g_fac i)) =
              PowerSeries.coeff r (∏ i ∈ Finset.range r,
                (if i + 1 = a then (1 : R⟦X⟧) else g_fac i)) := by
          intro t ht
          refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one ht fun i hi ↦ ?_
          rw [Finset.mem_sdiff, Finset.mem_range] at hi
          have hge : r ≤ i := not_lt.mp hi.2
          split_ifs
          · simp
          · have hk1 : k = (k - 1) + 1 := by omega
            dsimp only [g_fac]
            rw [hk1, Finset.sum_range_succ', mul_zero, pow_zero, add_sub_cancel_right]
            refine Finset.dvd_sum fun j _ ↦ ?_
            exact pow_dvd_pow (X : R⟦X⟧) (by nlinarith)
        rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at hprod_no_a
        have hlim := hprod_no_a r
        have hev : ∀ᶠ t in Filter.atTop,
            PowerSeries.coeff r (∏ i ∈ t, (if i + 1 = a then (1 : R⟦X⟧) else g_fac i)) =
              PowerSeries.coeff r (∏ i ∈ Finset.range r,
                (if i + 1 = a then (1 : R⟦X⟧) else g_fac i)) :=
          Filter.eventually_atTop.mpr ⟨Finset.range r, fun t ht ↦ hcoeff_eq t ht⟩
        have hconst := tendsto_const_nhds_iff.mp (hlim.congr' hev)
        rw [hcoeff_eq s ((Finset.range_mono (by omega)).trans hs), hconst]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
      have hconv : ∑ x ∈ Finset.antidiagonal d,
          PowerSeries.coeff x.1 (∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * a)) *
            PowerSeries.coeff x.2 (∏ i ∈ s.erase (a - 1), g_fac i) =
          ∑ x ∈ Finset.antidiagonal d,
            PowerSeries.coeff x.1 (∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * a)) *
              (genFun f_no_a).coeff x.2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx
        rw [hgen_no_a_all x.2 (by omega)]
      rw [hconv]
      have hLHS_eval : ∑ x ∈ Finset.antidiagonal d,
          PowerSeries.coeff x.1 (∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * a)) *
            (genFun f_no_a).coeff x.2 =
          ∑ j ∈ (Finset.range k).filter (fun j ↦ 1 ≤ j ∧ j * a ≤ d),
            (j : R) * (genFun f_no_a).coeff (d - j * a) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp_rw [map_sum, map_smul, coeff_X_pow, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases j with _ | j
        · simp
        · by_cases hle : (j + 1) * a ≤ d
          · rw [ite_eq_left ⟨Nat.succ_pos j, hle⟩, Finset.sum_eq_single ((j + 1) * a)]
            · simp
            · intro r _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [ite_eq_right (fun h ↦ hle h.2)]
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            rw [Finset.mem_range] at hr
            have hne : r ≠ (j + 1) * a := by omega
            simp [hne]
      rw [hLHS_eval]
      have hgen_no_a_card : ∀ r : ℕ, (genFun f_no_a).coeff r =
          ((countRestricted r k).filter (fun p ↦ a ∉ p.parts)).card := by
        intro r
        rw [coeff_genFun]
        symm
        trans ∑ p : r.Partition, if p ∈ countRestricted r k ∧ a ∉ p.parts then (1 : R) else 0
        · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext p
          simp [Finset.mem_filter]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hp : p ∈ countRestricted r k ∧ a ∉ p.parts
          · rw [ite_eq_left hp, Finsupp.prod, Multiset.toFinsupp_support]
            refine (Finset.prod_eq_one fun x hx ↦ ?_).symm
            rw [Multiset.mem_toFinset] at hx
            have hne : x ≠ a := fun h ↦ hp.2 (h ▸ hx)
            have hlt : p.parts.count x < k := (Finset.mem_filter.mp hp.1).2 x hx
            simp [f_no_a, hne, hlt]
          · rw [ite_eq_right hp, Finsupp.prod, Multiset.toFinsupp_support]
            by_cases ha_mem : a ∈ p.parts
            · refine (Finset.prod_eq_zero (i := a) (Multiset.mem_toFinset.mpr ha_mem) ?_).symm
              simp [f_no_a]
            · have hnotcr : p ∉ countRestricted r k := fun h ↦ hp ⟨h, ha_mem⟩
              rw [countRestricted, Finset.mem_filter] at hnotcr
              push Not at hnotcr
              obtain ⟨x, hx, hge⟩ := hnotcr (Finset.mem_univ p)
              refine (Finset.prod_eq_zero (i := x) (Multiset.mem_toFinset.mpr hx) ?_).symm
              simp only [f_no_a, Multiset.toFinsupp_apply, ite_eq_right_iff, and_imp]
              intro _ hlt; exact absurd hlt (not_lt.mpr hge)
      have hRHS_eq : ∑ p : d.Partition, (if a ∈ p.parts then p.parts.toFinsupp.prod f else 0) =
          ∑ p ∈ countRestricted d k, (p.parts.count a : R) :=
        (hsum_eq_prod d).symm
      rw [hRHS_eq]
      have hfiber : ∑ p ∈ countRestricted d k, (p.parts.count a : R) =
          ∑ j ∈ (Finset.range k).filter (fun j ↦ 1 ≤ j ∧ j * a ≤ d),
            (j : R) * (((countRestricted d k).filter (fun p ↦ p.parts.count a = j)).card : R) := by
        have hpos_only : ∑ p ∈ countRestricted d k, (p.parts.count a : R) =
            ∑ p ∈ (countRestricted d k).filter (fun p ↦ 1 ≤ p.parts.count a),
              (p.parts.count a : R) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hc : 1 ≤ p.parts.count a
          · rw [ite_eq_left hc]
          · rw [ite_eq_right hc, show p.parts.count a = 0 by omega, Nat.cast_zero]
        rw [hpos_only]
        have hmaps : ∀ p ∈ (countRestricted d k).filter (fun p ↦ 1 ≤ p.parts.count a),
            p.parts.count a ∈ (Finset.range k).filter (fun j ↦ 1 ≤ j ∧ j * a ≤ d) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_filter, Finset.mem_range]
          have hmem : a ∈ p.parts := Multiset.count_pos.mp (by omega)
          have hlt : p.parts.count a < k := (Finset.mem_filter.mp hp.1).2 a hmem
          have hle : p.parts.count a * a ≤ d := by
            have hsub : Multiset.replicate (p.parts.count a) a ≤ p.parts :=
              Multiset.le_count_iff_replicate_le.mp le_rfl
            obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hsub
            have hs := congrArg Multiset.sum hr
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs
            omega
          exact ⟨hlt, hp.2, hle⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        have hfilt_eq : ((countRestricted d k).filter (fun p ↦ 1 ≤ p.parts.count a)).filter
            (fun p ↦ p.parts.count a = j) =
            (countRestricted d k).filter (fun p ↦ p.parts.count a = j) := by
          ext p
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3 ▸ hj.2.1⟩, h3⟩⟩
        rw [hfilt_eq]
        trans ∑ _p ∈ (countRestricted d k).filter (fun p ↦ p.parts.count a = j), (j : R)
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
        · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hfiber]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [hgen_no_a_card (d - j * a), count_restricted_fiber_card_eq ha_pos hj.2.1 hj.1 hj.2.2]
    have hmul_eq : PowerSeries.mk (fun n ↦ ∑ p : n.Partition,
          (if a ∈ p.parts then p.parts.toFinsupp.prod f else 0)) *
          g_fac (a - 1) =
        PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R)) * g_mod (a - 1) := by
      rw [HasProd] at hg_mod hcr_prod
      have h1 := hg_mod.mul_const (g_fac (a - 1))
      have h2 := hcr_prod.mul_const (g_mod (a - 1))
      refine tendsto_nhds_unique ?_ h2
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ({a - 1} : Finset ℕ)] with s hs
      have ha_s : a - 1 ∈ s := hs (Finset.mem_singleton_self _)
      rw [← Finset.mul_prod_erase s g_mod ha_s, ← Finset.mul_prod_erase s g_fac ha_s]
      have herase : ∏ i ∈ s.erase (a - 1), g_mod i = ∏ i ∈ s.erase (a - 1), g_fac i := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i + 1 ≠ a := by have := (Finset.mem_erase.mp hi).1; omega
        simp [g_mod, hne]
      rw [herase]
      ring
    have hg_fac_a : g_fac (a - 1) = ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ (j * a) := by
      dsimp only [g_fac]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.sub_add_cancel ha_pos, mul_comm]
    have hg_mod_a : g_mod (a - 1) = ∑ j ∈ Finset.range k, (j : R) • (X : R⟦X⟧) ^ (j * a) := by
      simp [g_mod, Nat.sub_add_cancel ha_pos]
    rwa [hg_fac_a, hg_mod_a] at hmul_eq
  rw [hmk, divisiblePartWeightTerm_def, ← mul_assoc, ← hgen, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_geom_sum_X_pow (by omega) ha_pos), mul_one]

/-- Generating function for $a_k(n)$ in terms of the $k$-count-restricted partition
generating series:
$$\sum_{n=0}^{\infty} a_k(n) q^n =
  \left(\sum_{n=0}^{\infty} |\mathrm{countRestricted}(n, k)| q^n\right)
  \sum_{m=1}^{\infty} \frac{\sum_{j=1}^{k-1} j q^{j k m}}{\sum_{j=0}^{k-1} q^{j k m}}.$$ -/
theorem divisiblePartSeries_eq_countRestricted_mul_weightSeries (R : Type*) [CommRing R]
    {k : ℕ} (hk : 2 ≤ k) :
    divisiblePartSeries R k =
      PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R)) *
        divisiblePartWeightSeries R k := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hsum : HasSum (fun i : ℕ ↦
      PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R)) *
        divisiblePartWeightTerm R k (i + 1))
      (PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R)) *
        divisiblePartWeightSeries R k) := by
    rw [divisiblePartWeightSeries_def]
    exact (summable_divisiblePartWeightTerm R hk).hasSum.mul_left _
  have hsum' : HasSum (fun i : ℕ ↦
      PowerSeries.mk (fun n ↦ (∑ p ∈ countRestricted n k, p.parts.count (k * (i + 1)) : R)))
      (divisiblePartSeries R k) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n
    simp only [PowerSeries.coeff_mk, coeff_divisiblePartSeries, divisiblePartCount_def]
    have hvanish : ∀ i : ℕ, n < i →
        (∑ p ∈ countRestricted n k, (p.parts.count (k * (i + 1)) : R)) = 0 := by
      intro i hi
      suffices h0 : ∑ p ∈ countRestricted n k, p.parts.count (k * (i + 1)) = 0 by
        rw [← Nat.cast_sum, h0, Nat.cast_zero]
      refine Finset.sum_eq_zero fun p _ ↦ Multiset.count_eq_zero.mpr fun hmem ↦ ?_
      have hle := p.le_of_mem_parts hmem
      nlinarith
    have hfin : ∑ i ∈ Finset.range (n + 1),
        (∑ p ∈ countRestricted n k, (p.parts.count (k * (i + 1)) : R)) =
        ((∑ p ∈ countRestricted n k, (p.parts.filter (k ∣ ·)).card : ℕ) : R) := by
      have hnat : ∑ i ∈ Finset.range (n + 1),
          ∑ p ∈ countRestricted n k, p.parts.count (k * (i + 1)) =
          ∑ p ∈ countRestricted n k, (p.parts.filter (k ∣ ·)).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Multiset.toFinset_sum_count_eq (p.parts.filter (k ∣ ·))]
        have htf : (p.parts.filter (k ∣ ·)).toFinset = p.parts.toFinset.filter (k ∣ ·) := by
          ext x; simp
        rw [htf]
        trans ∑ a ∈ p.parts.toFinset.filter (k ∣ ·), p.parts.count a
        · symm
          refine Finset.sum_of_injOn (fun a ↦ a / k - 1) ?_ ?_ ?_ ?_
          · intro a ha b hb hab
            dsimp only at hab
            rw [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset] at ha hb
            have ha_pos := p.parts_pos ha.1
            have hb_pos := p.parts_pos hb.1
            have ha_div : 1 ≤ a / k := Nat.div_pos (Nat.le_of_dvd ha_pos ha.2) (by omega)
            have hb_div : 1 ≤ b / k := Nat.div_pos (Nat.le_of_dvd hb_pos hb.2) (by omega)
            have hdiv_eq : a / k = b / k := by omega
            rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hdiv_eq]
          · intro a ha
            dsimp only
            rw [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset] at ha
            rw [Finset.mem_coe, Finset.mem_range]
            have hle : a ≤ n := p.le_of_mem_parts ha.1
            have hdiv_le : a / k ≤ n := (Nat.div_le_self a k).trans hle
            omega
          · intro i hi hnot
            rw [Finset.mem_range] at hi
            by_cases hmem : k * (i + 1) ∈ p.parts
            · exfalso
              apply hnot
              refine ⟨k * (i + 1), ?_, ?_⟩
              · rw [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset]
                exact ⟨hmem, dvd_mul_right k (i + 1)⟩
              · dsimp only
                rw [Nat.mul_div_right _ (by omega), Nat.add_sub_cancel]
            · exact Multiset.count_eq_zero.mpr hmem
          · intro a ha
            rw [Finset.mem_filter, Multiset.mem_toFinset] at ha
            have ha_pos := p.parts_pos ha.1
            have ha_div : 1 ≤ a / k := Nat.div_pos (Nat.le_of_dvd ha_pos ha.2) (by omega)
            rw [Nat.sub_add_cancel ha_div, Nat.mul_div_cancel' ha.2]
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mem_filter] at ha
          exact (Multiset.count_filter_of_pos ha.2).symm
      rw [← hnat]
      push_cast
      rfl
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi
      simpa using hvanish i (by omega)
  have hcongr : (fun i : ℕ ↦
      PowerSeries.mk (fun n ↦ (∑ p ∈ countRestricted n k, p.parts.count (k * (i + 1)) : R))) =
      fun i : ℕ ↦ PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R)) *
        divisiblePartWeightTerm R k (i + 1) := by
    funext i
    simpa [Nat.cast_sum] using hasProd_single_part_weighted R hk (Nat.succ_pos i)
  rw [hcongr] at hsum'
  exact hsum'.unique hsum

/-- Denominator-free generating-function identity for $k$-count-restricted partitions:
$(q; q)_\infty \sum_{n=0}^{\infty} |\mathrm{countRestricted}(n, k)| q^n = (q^k; q^k)_\infty$. -/
theorem pentagonalSeries_mul_countRestrictedSeries (R : Type*) [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    pentagonalSeries R * PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R)) =
      expand k (by omega) (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hcr := hasProd_powerSeriesMk_card_countRestricted R (show 0 < k by omega)
  have hp := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have hmul := hp.mul hcr
  have hterm : (fun i : ℕ ↦ (1 - (X : R⟦X⟧) ^ (i + 1)) * ∑ j ∈ Finset.range k, X ^ ((i + 1) * j)) =
      fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (k * (i + 1)) := by
    funext i
    conv_lhs => simp only [pow_mul]
    rw [mul_comm, geom_sum_mul_neg, ← pow_mul, mul_comm (i + 1) k]
  rw [hterm] at hmul
  have hexp : HasProd (fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (k * (i + 1)))
      (expand k (by omega) (pentagonalSeries R)) :=
    (PowerSeries.hasProd_expand_comp hp k (by omega)).congr_fun fun i ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  exact hmul.unique hexp

/-- Infinite-product quotient form of the $k$-count-restricted partition generating series:
$$\sum_{n=0}^{\infty} |\mathrm{countRestricted}(n, k)| q^n
  = \prod_{n=1}^{\infty} \frac{1 - q^{kn}}{1 - q^n}.$$ -/
theorem countRestrictedSeries_eq_tprod_quotient (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (k * (n + 1))) *
        Ring.inverse (1 - (X : R⟦X⟧) ^ (n + 1)) := by
  have hprod : HasProd (fun n : ℕ ↦ ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((n + 1) * j))
      (PowerSeries.mk (fun n ↦ (#(countRestricted n k) : R))) :=
    hasProd_powerSeriesMk_card_countRestricted R (show 0 < k by omega)
  have hterm : ∀ n : ℕ, (1 - (X : R⟦X⟧) ^ (k * (n + 1))) *
      Ring.inverse (1 - (X : R⟦X⟧) ^ (n + 1)) =
      ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((n + 1) * j) := by
    intro n
    have hunit : IsUnit (1 - (X : R⟦X⟧) ^ (n + 1)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow, constantCoeff_X,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
      exact isUnit_one
    have hmul : (1 - (X : R⟦X⟧) ^ (k * (n + 1))) =
        (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((n + 1) * j)) * (1 - (X : R⟦X⟧) ^ (n + 1)) := by
      conv_rhs => simp only [pow_mul]
      rw [geom_sum_mul_neg, ← pow_mul, mul_comm (n + 1) k]
    rw [hmul, mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one]
  simp_rw [hterm]
  exact hprod.tprod_eq.symm

/-- Generating function for $a_k(n)$ in infinite-product quotient form:
$$\sum_{n=0}^{\infty} a_k(n) q^n = \left(\prod_{n=1}^{\infty} \frac{1-q^{kn}}{1-q^n}\right)
  \sum_{m=1}^{\infty} \frac{\sum_{j=1}^{k-1} j q^{j k m}}{\sum_{j=0}^{k-1} q^{j k m}}.$$ -/
theorem divisiblePartSeries_eq_tprod_mul_weightSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {k : ℕ} (hk : 2 ≤ k) :
    divisiblePartSeries R k =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (k * (n + 1))) *
        Ring.inverse (1 - (X : R⟦X⟧) ^ (n + 1))) *
        divisiblePartWeightSeries R k := by
  rw [divisiblePartSeries_eq_countRestricted_mul_weightSeries R hk,
    countRestrictedSeries_eq_tprod_quotient R (by omega)]

/-- Denominator-free generating-function identity for $a_k(n)$:
$(q; q)_\infty \sum_{n=0}^{\infty} a_k(n) q^n = (q^k; q^k)_\infty W_k(q)$. -/
theorem pentagonalSeries_mul_divisiblePartSeries (R : Type*) [CommRing R]
    {k : ℕ} (hk : 2 ≤ k) :
    pentagonalSeries R * divisiblePartSeries R k =
      expand k (by omega) (pentagonalSeries R) * divisiblePartWeightSeries R k := by
  rw [divisiblePartSeries_eq_countRestricted_mul_weightSeries R hk, ← mul_assoc,
    pentagonalSeries_mul_countRestrictedSeries R (by omega)]

end Papers.arxiv_2010_02788
