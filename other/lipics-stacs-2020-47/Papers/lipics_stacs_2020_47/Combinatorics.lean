module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, "On Computing
   Multilinear Polynomials Using Multi-r-ic Depth Four Circuits", lipics-stacs-2020-47, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Combinatorial and Asymptotic Lemmas

This module proves the combinatorial, binomial, coding-theoretic, and asymptotic tools used in
Suryajith Chillara, *On Computing Multilinear Polynomials Using Multi-r-ic Depth Four Circuits*
(LIPIcs STACS 2020, `doi:10.4230/LIPIcs.STACS.2020.47`).

## Main results

* `abs_log_factorial_div_sub_le`, `lemma5_factorial_ratio`: exact non-asymptotic and asymptotic
  logarithmic factorial ratio estimates (Lemma 5).
* `card_biUnion_ge_of_second_moment`, `lemma6_strong_inclusion_exclusion`: Chung–Erdős second
  moment bound and Strong Inclusion-Exclusion (Lemma 6).
* `sum_choose_le_mul_choose`, `sum_choose_le_geometric`, `choose_sub_ratio_le_pow`,
  `choose_le_exp_pow`: exact binomial sum and ratio inequalities used in Lemmas 8, 9, 12, and
  Theorem 16.
* `claim10_exists_hamming_packing`: generalized Hamming / Gilbert–Varshamov packing bound
  (Claim 10), derived from `PaperLib.InformationTheory.Coding.SpherePacking`.
-/

public section

namespace Papers.lipics_stacs_2020_47

/-! ### Lemma 5: Factorial Ratio Estimate -/

section FactorialRatio

private lemma factorial_add_eq_mul_prod (a f : ℕ) :
    ((a + f).factorial : ℝ) = (a.factorial : ℝ) * ∏ j ∈ Finset.range f, ((a + j + 1 : ℕ) : ℝ) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

private lemma factorial_eq_sub_mul_prod {a g : ℕ} (hg : g ≤ a) :
    (a.factorial : ℝ) = ((a - g).factorial : ℝ) * ∏ j ∈ Finset.range g, ((a - j : ℕ) : ℝ) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hg' : g ≤ a := Nat.le_of_succ_le hg
    rw [ih hg', Finset.prod_range_succ]
    have hsub : a - g = (a - (g + 1)) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
    push_cast
    ring

private lemma factorial_div_eq_pow_mul_prod {a f g : ℕ} (ha : 0 < a) (hg : g ≤ a) :
    (((a + f).factorial : ℝ) / ((a - g).factorial : ℝ)) =
      (a : ℝ) ^ (f + g) *
        (∏ j ∈ Finset.range f, (1 + ((j + 1 : ℕ) : ℝ) / (a : ℝ))) *
        (∏ j ∈ Finset.range g, (1 - (j : ℝ) / (a : ℝ))) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hfac0 : ((a - g).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnum : ((a + f).factorial : ℝ) =
      ((a - g).factorial : ℝ) *
        (∏ j ∈ Finset.range g, ((a - j : ℕ) : ℝ)) *
        (∏ j ∈ Finset.range f, ((a + j + 1 : ℕ) : ℝ)) := by
    rw [factorial_add_eq_mul_prod, factorial_eq_sub_mul_prod hg]
  rw [hnum, mul_assoc, mul_div_cancel_left₀ _ hfac0, pow_add]
  have hf : (∏ j ∈ Finset.range f, ((a + j + 1 : ℕ) : ℝ)) =
      (a : ℝ) ^ f * ∏ j ∈ Finset.range f, (1 + ((j + 1 : ℕ) : ℝ) / (a : ℝ)) := by
    have h1 : (a : ℝ) ^ f = ∏ _j ∈ Finset.range f, (a : ℝ) := by simp
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    field_simp
    ring
  have hgp : (∏ j ∈ Finset.range g, ((a - j : ℕ) : ℝ)) =
      (a : ℝ) ^ g * ∏ j ∈ Finset.range g, (1 - (j : ℝ) / (a : ℝ)) := by
    have h1 : (a : ℝ) ^ g = ∏ _j ∈ Finset.range g, (a : ℝ) := by simp
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ a := le_trans (le_of_lt (Finset.mem_range.mp hj)) hg
    rw [Nat.cast_sub hj_le]
    field_simp
  rw [hf, hgp]
  ring

private lemma sum_range_natCast (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

/-- Exact non-asymptotic version of Lemma 5: for all `a > 0` and `2 * g ≤ a`,
`|ln((a + f)! / (a - g)!) - (f + g) ln a| ≤ (f + g)² / a`. -/
theorem abs_log_factorial_div_sub_le {a f g : ℕ} (ha : 0 < a) (hg : 2 * g ≤ a) :
    |Real.log (((a + f).factorial : ℝ) / ((a - g).factorial : ℝ)) -
        ((f + g : ℕ) : ℝ) * Real.log (a : ℝ)| ≤
      ((f + g : ℕ) : ℝ) ^ 2 / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hg_le : g ≤ a := by omega
  rw [factorial_div_eq_pow_mul_prod ha hg_le]
  have hprod_f_pos : 0 < ∏ j ∈ Finset.range f, (1 + ((j + 1 : ℕ) : ℝ) / (a : ℝ)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hprod_g_pos : 0 < ∏ j ∈ Finset.range g, (1 - (j : ℝ) / (a : ℝ)) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjlt : j < g := Finset.mem_range.mp hj
    have hj_lt_a : (j : ℝ) < a := Nat.cast_lt.mpr (by omega)
    have hdiv : (j : ℝ) / (a : ℝ) < 1 := (div_lt_one ha_pos).mpr hj_lt_a
    linarith
  have hpow_pos : (0 : ℝ) < (a : ℝ) ^ (f + g) := pow_pos ha_pos _
  rw [Real.log_mul (ne_of_gt (mul_pos hpow_pos hprod_f_pos)) (ne_of_gt hprod_g_pos),
    Real.log_mul (ne_of_gt hpow_pos) (ne_of_gt hprod_f_pos),
    Real.log_pow, Real.log_prod (fun j _ ↦ by positivity),
    Real.log_prod (fun j hj ↦ by
      have hjlt : j < g := Finset.mem_range.mp hj
      have hj_lt_a : (j : ℝ) < a := Nat.cast_lt.mpr (by omega)
      have hdiv : (j : ℝ) / (a : ℝ) < 1 := (div_lt_one ha_pos).mpr hj_lt_a
      linarith)]
  have hcancel : ((f + g : ℕ) : ℝ) * Real.log (a : ℝ) +
      (∑ x ∈ Finset.range f, Real.log (1 + ((x + 1 : ℕ) : ℝ) / (a : ℝ))) +
      (∑ x ∈ Finset.range g, Real.log (1 - (x : ℝ) / (a : ℝ))) -
      ((f + g : ℕ) : ℝ) * Real.log (a : ℝ) =
      (∑ x ∈ Finset.range f, Real.log (1 + ((x + 1 : ℕ) : ℝ) / (a : ℝ))) +
      (∑ x ∈ Finset.range g, Real.log (1 - (x : ℝ) / (a : ℝ))) := by ring
  rw [hcancel, abs_le]
  constructor
  · -- Lower bound: log(1 + (j+1)/a) ≥ 0, and log(1 - j/a) ≥ -2 j / a for j < g ≤ a/2.
    have hf_nonneg : 0 ≤ ∑ x ∈ Finset.range f, Real.log (1 + ((x + 1 : ℕ) : ℝ) / (a : ℝ)) :=
      Finset.sum_nonneg fun x _ ↦ Real.log_nonneg (by
        have hpos : (0 : ℝ) ≤ ((x + 1 : ℕ) : ℝ) / (a : ℝ) := by positivity
        linarith)
    have hg_lb : -(((g : ℝ) ^ 2) / (a : ℝ)) ≤
        ∑ x ∈ Finset.range g, Real.log (1 - (x : ℝ) / (a : ℝ)) := by
      have hterm : ∀ x ∈ Finset.range g,
          -(2 * (x : ℝ) / (a : ℝ)) ≤ Real.log (1 - (x : ℝ) / (a : ℝ)) := by
        intro x hx
        have hxlt : x < g := Finset.mem_range.mp hx
        have h2x : 2 * (x : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 * x ≤ a by omega)
        have hxa : (x : ℝ) / (a : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have h1m : 1 / 2 ≤ 1 - (x : ℝ) / (a : ℝ) := by linarith
        have h1m_pos : 0 < 1 - (x : ℝ) / (a : ℝ) := by linarith
        have hinv : Real.log ((1 - (x : ℝ) / (a : ℝ))⁻¹) ≤ (1 - (x : ℝ) / (a : ℝ))⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
        rw [Real.log_inv] at hinv
        have hbound : (1 - (x : ℝ) / (a : ℝ))⁻¹ - 1 ≤ 2 * ((x : ℝ) / (a : ℝ)) := by
          have h1 : (1 - (x : ℝ) / (a : ℝ))⁻¹ - 1 =
              ((x : ℝ) / (a : ℝ)) / (1 - (x : ℝ) / (a : ℝ)) := by
            rw [eq_div_iff (ne_of_gt h1m_pos), sub_mul, inv_mul_cancel₀ (ne_of_gt h1m_pos)]
            ring
          rw [h1, div_le_iff₀ h1m_pos]
          have hnonneg : 0 ≤ (x : ℝ) / (a : ℝ) := by positivity
          nlinarith
        have hmul : 2 * ((x : ℝ) / (a : ℝ)) = 2 * (x : ℝ) / (a : ℝ) := by ring
        linarith
      have hsum := Finset.sum_le_sum hterm
      have hcalc : (∑ x ∈ Finset.range g, -(2 * (x : ℝ) / (a : ℝ))) =
          -((g : ℝ) * ((g : ℝ) - 1) / (a : ℝ)) := by
        rw [Finset.sum_neg_distrib]
        have hrew : (∑ x ∈ Finset.range g, 2 * (x : ℝ) / (a : ℝ)) =
            ((∑ x ∈ Finset.range g, (x : ℝ)) * 2) / (a : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hrew, sum_range_natCast]
      rw [hcalc] at hsum
      have hgg : (g : ℝ) * ((g : ℝ) - 1) ≤ (g : ℝ) ^ 2 := by nlinarith
      have hdiv : (g : ℝ) * ((g : ℝ) - 1) / (a : ℝ) ≤ (g : ℝ) ^ 2 / (a : ℝ) :=
        div_le_div_of_nonneg_right hgg (le_of_lt ha_pos)
      linarith
    have hsq : (g : ℝ) ^ 2 / (a : ℝ) ≤ ((f + g : ℕ) : ℝ) ^ 2 / (a : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt ha_pos)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) f, Nat.cast_nonneg (α := ℝ) g]
    linarith
  · -- Upper bound: log(1 - j/a) ≤ 0 and log(1 + (j+1)/a) ≤ (j+1)/a.
    have hg_nonpos : ∑ x ∈ Finset.range g, Real.log (1 - (x : ℝ) / (a : ℝ)) ≤ 0 := by
      refine Finset.sum_nonpos fun x hx ↦ ?_
      have hxlt : x < g := Finset.mem_range.mp hx
      have hx_lt_a : (x : ℝ) < a := Nat.cast_lt.mpr (by omega)
      have hdiv : (x : ℝ) / (a : ℝ) < 1 := (div_lt_one ha_pos).mpr hx_lt_a
      have hnonneg : (0 : ℝ) ≤ (x : ℝ) / (a : ℝ) := by positivity
      exact Real.log_nonpos (by linarith) (by linarith)
    have hf_ub : ∑ x ∈ Finset.range f, Real.log (1 + ((x + 1 : ℕ) : ℝ) / (a : ℝ)) ≤
        ((f : ℝ) ^ 2) / (a : ℝ) := by
      have hterm : ∀ x ∈ Finset.range f,
          Real.log (1 + ((x + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ((x + 1 : ℕ) : ℝ) / (a : ℝ) := by
        intro x _
        have hpos : 0 < 1 + ((x + 1 : ℕ) : ℝ) / (a : ℝ) := by positivity
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hsum := Finset.sum_le_sum hterm
      have hcalc : (∑ x ∈ Finset.range f, ((x + 1 : ℕ) : ℝ) / (a : ℝ)) =
          ((f : ℝ) * ((f : ℝ) + 1) / 2) / (a : ℝ) := by
        rw [← Finset.sum_div]
        congr 1
        have hs : (∑ x ∈ Finset.range f, ((x + 1 : ℕ) : ℝ)) =
            (∑ x ∈ Finset.range f, (x : ℝ)) + (f : ℝ) := by
          simp [Finset.sum_add_distrib]
        have hs2 := sum_range_natCast f
        linarith
      rw [hcalc] at hsum
      have hff : (f : ℝ) * ((f : ℝ) + 1) / 2 ≤ (f : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos f with rfl | hfpos
        · simp
        · have hf1 : (1 : ℝ) ≤ (f : ℝ) := Nat.one_le_cast.mpr hfpos
          nlinarith
      exact le_trans hsum (div_le_div_of_nonneg_right hff (le_of_lt ha_pos))
    have hsq : (f : ℝ) ^ 2 / (a : ℝ) ≤ ((f + g : ℕ) : ℝ) ^ 2 / (a : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt ha_pos)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) f, Nat.cast_nonneg (α := ℝ) g]
    linarith

/-- **Lemma 5 (Factorial ratio asymptotic, [9, Lemma 6]).** If `a, f, g : ℕ → ℕ` satisfy
`f + g = o(a)`, then `ln((a + f)! / (a - g)!) = (f + g) ln a ± O((f + g)² / a)`. -/
theorem lemma5_factorial_ratio (a f g : ℕ → ℕ)
    (h : (fun n ↦ ((f n + g n : ℕ) : ℝ)) =o[Filter.atTop] (fun n ↦ (a n : ℝ))) :
    (fun n ↦
        Real.log (((a n + f n).factorial : ℝ) / ((a n - g n).factorial : ℝ)) -
          ((f n + g n : ℕ) : ℝ) * Real.log (a n : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((f n + g n : ℕ) : ℝ) ^ 2 / (a n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [h.def (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hn ⊢
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hn
  have hnn : 0 ≤ ((f n + g n : ℕ) : ℝ) ^ 2 / (a n : ℝ) :=
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [one_mul, abs_of_nonneg hnn]
  have h2fg : 2 * (f n + g n) ≤ a n := by
    have : (2 * (f n + g n) : ℝ) ≤ (a n : ℝ) := by
      push_cast at hn ⊢
      linarith
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (a n) with ha0 | hapos
  · have hf0 : f n = 0 := by omega
    have hg0 : g n = 0 := by omega
    simp [ha0, hf0, hg0]
  · exact abs_log_factorial_div_sub_le (f := f n) (g := g n) hapos (by omega)

end FactorialRatio

/-! ### Lemma 6: Strong Inclusion-Exclusion (Chung–Erdős Bound) -/

section StrongInclusionExclusion

/-- Exact second-moment (Chung–Erdős) inequality for finite set unions:
`(∑_{i ∈ s} |W i|)² ≤ |⋃_{i ∈ s} W i| · (∑_{i ∈ s} |W i| + ∑_{i ≠ j} |W i ∩ W j|)`. -/
theorem sq_sum_card_le_card_biUnion_mul {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (W : ι → Finset α) :
    (∑ i ∈ s, ((W i).card : ℝ)) ^ 2 ≤
      ((s.biUnion W).card : ℝ) *
        (∑ i ∈ s, ((W i).card : ℝ) +
          ∑ i ∈ s, ∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ)) := by
  let U : Finset α := s.biUnion W
  let deg : α → ℝ := fun x ↦ ∑ i ∈ s, if x ∈ W i then 1 else 0
  have hsum1 : ∑ x ∈ U, deg x = ∑ i ∈ s, ((W i).card : ℝ) := by
    simp only [deg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsub : W i ⊆ U := Finset.subset_biUnion_of_mem W hi
    rw [← Finset.sum_filter]
    have hfilt : U.filter (fun x ↦ x ∈ W i) = W i := by
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx ↦ hsub hx
    rw [hfilt]
    simp
  have hsum2 : ∑ x ∈ U, (deg x) ^ 2 =
      ∑ i ∈ s, ((W i).card : ℝ) + ∑ i ∈ s, ∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ) := by
    have hexp : ∑ x ∈ U, (deg x) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, ((W i ∩ W j).card : ℝ) := by
      have hsq : ∀ x ∈ U, (deg x) ^ 2 =
          ∑ i ∈ s, ∑ j ∈ s, if x ∈ W i ∩ W j then (1 : ℝ) else 0 := by
        intro x _
        simp only [deg, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : x ∈ W i <;> by_cases hj : x ∈ W j <;> simp [hi, hj]
      rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : W i ∩ W j ⊆ U :=
        Finset.Subset.trans Finset.inter_subset_left (Finset.subset_biUnion_of_mem W hi)
      rw [← Finset.sum_filter]
      have hfilt : U.filter (fun x ↦ x ∈ W i ∩ W j) = W i ∩ W j := by
        ext x
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hx ↦ hsub hx
      rw [hfilt]
      simp
    rw [hexp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase s (fun j ↦ ((W i ∩ W j).card : ℝ)) hi, Finset.inter_self]
  have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := deg)
  rw [hsum1, hsum2] at hcs
  exact hcs

/-- Universal Chung–Erdős union lower bound: if
`∑_{i ≠ j} |W i ∩ W j| ≤ c · ∑_i |W i|` with `c ≥ 0`, then
`|⋃_i W i| ≥ (∑_i |W i|) / (1 + c)`. -/
theorem card_biUnion_ge_of_second_moment {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (W : ι → Finset α) {c : ℝ} (hc : 0 ≤ c)
    (hinter : (∑ i ∈ s, ∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ)) ≤
      c * ∑ i ∈ s, ((W i).card : ℝ)) :
    (∑ i ∈ s, ((W i).card : ℝ)) / (1 + c) ≤ ((s.biUnion W).card : ℝ) := by
  have hS_nonneg : 0 ≤ ∑ i ∈ s, ((W i).card : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h1c : 0 < 1 + c := by linarith
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0, zero_div]
    exact Nat.cast_nonneg _
  · have hcs := sq_sum_card_le_card_biUnion_mul s W
    have hstep : (∑ i ∈ s, ((W i).card : ℝ)) ^ 2 ≤
        ((s.biUnion W).card : ℝ) * ((1 + c) * ∑ i ∈ s, ((W i).card : ℝ)) := by
      refine le_trans hcs (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      linarith
    rw [div_le_iff₀ h1c]
    nlinarith

/-- **Lemma 6 (Strong Inclusion-Exclusion [22]).** Let `W₁, …, W_t` be finite subsets of a set `W`.
For `λ ≥ 1`, if `∑_{i < j} |W_i ∩ W_j| ≤ λ ∑_i |W_i|`, then
`|⋃_i W_i| ≥ (1 / (4 λ)) ∑_i |W_i|`. -/
theorem lemma6_strong_inclusion_exclusion {ι α : Type*} [LinearOrder ι] [DecidableEq α]
    (s : Finset ι) (W : ι → Finset α) {lam : ℝ} (hlam : 1 ≤ lam)
    (hinter : (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), ((W i ∩ W j).card : ℝ)) ≤
      lam * ∑ i ∈ s, ((W i).card : ℝ)) :
    (1 / (4 * lam)) * (∑ i ∈ s, ((W i).card : ℝ)) ≤ ((s.biUnion W).card : ℝ) := by
  have hdouble :
      (∑ i ∈ s, ∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ)) =
        2 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), ((W i ∩ W j).card : ℝ) := by
    have hsplit : ∀ i ∈ s,
        (∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ)) =
          (∑ j ∈ s.filter (fun j ↦ i < j), ((W i ∩ W j).card : ℝ)) +
            (∑ j ∈ s.filter (fun j ↦ j < i), ((W i ∩ W j).card : ℝ)) := by
      intro i _
      have herase : s.erase i = s.filter (fun j ↦ i < j) ∪ s.filter (fun j ↦ j < i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hj⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨hj, hlt⟩
          · exact Or.inl ⟨hj, hgt⟩
        · rintro (⟨hj, hgt⟩ | ⟨hj, hlt⟩)
          · exact ⟨ne_of_gt hgt, hj⟩
          · exact ⟨ne_of_lt hlt, hj⟩
      have hdisj : Disjoint (s.filter (fun j ↦ i < j)) (s.filter (fun j ↦ j < i)) := by
        rw [Finset.disjoint_filter]
        intro j _ hij hji
        exact lt_asymm hij hji
      rw [herase, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hswap :
        (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j < i), ((W i ∩ W j).card : ℝ)) =
          ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), ((W i ∩ W j).card : ℝ) := by
      calc
        (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j < i), ((W i ∩ W j).card : ℝ))
          = ∑ i ∈ s, ∑ j ∈ s, if j < i then ((W i ∩ W j).card : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_filter]
        _ = ∑ j ∈ s, ∑ i ∈ s, if j < i then ((W j ∩ W i).card : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.inter_comm]
        _ = ∑ j ∈ s, ∑ i ∈ s.filter (fun i ↦ j < i), ((W j ∩ W i).card : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter]
    rw [hswap, two_mul]
  have hinter2 :
      (∑ i ∈ s, ∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ)) ≤
        (2 * lam) * ∑ i ∈ s, ((W i).card : ℝ) := by
    rw [hdouble]
    linarith
  have hbound := card_biUnion_ge_of_second_moment s W (by linarith) hinter2
  have hS_nonneg : 0 ≤ ∑ i ∈ s, ((W i).card : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h1 : (1 / (4 * lam)) * (∑ i ∈ s, ((W i).card : ℝ)) ≤
      (∑ i ∈ s, ((W i).card : ℝ)) / (1 + 2 * lam) := by
    rw [one_div_mul_eq_div]
    refine div_le_div_of_nonneg_left hS_nonneg (by linarith) (by linarith)
  exact le_trans h1 hbound

end StrongInclusionExclusion

/-! ### Binomial Coefficient Sum and Ratio Bounds -/

section BinomialBounds

/-- Monotonicity of binomial coefficients on the lower half: for `i ≤ j` and `2 * j ≤ m`,
`m.choose i ≤ m.choose j`. -/
theorem choose_le_choose_of_le_half {m i j : ℕ} (hij : i ≤ j) (hjm : 2 * j ≤ m) :
    m.choose i ≤ m.choose j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    rw [hi]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      have h1 : m.choose i ≤ m.choose j := ih hij' (by omega)
      have h2 : m.choose j ≤ m.choose (j + 1) := by
        have hrec := Nat.choose_succ_right_eq m j
        have hle : j + 1 ≤ m - j := by omega
        have hmul : m.choose j * (j + 1) ≤ m.choose j * (m - j) :=
          Nat.mul_le_mul_left _ hle
        rw [← hrec] at hmul
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
      exact le_trans h1 h2

/-- Used in Lemma 8: for `2 ≤ a` and `2 * a < m`, `∑_{i=0}^{a} C(m, i) ≤ a · C(m, a)`. -/
theorem sum_choose_le_mul_choose {m a : ℕ} (ha : 2 ≤ a) (ham : 2 * a < m) :
    ∑ i ∈ Finset.range (a + 1), m.choose i ≤ a * m.choose a := by
  have hm5 : 5 ≤ m := by omega
  have h01 : m.choose 0 + m.choose 1 ≤ m.choose 2 := by
    rw [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]
    have hmul : 2 * (1 + m) ≤ m * (m - 1) := by
      have hm1 : m - 1 = (m - 5) + 4 := by omega
      have hm2 : m = (m - 5) + 5 := by omega
      rw [hm1, hm2]
      nlinarith
    omega
  have h2a : m.choose 2 ≤ m.choose a := choose_le_choose_of_le_half ha (by omega)
  have hsplit : ∑ i ∈ Finset.range (a + 1), m.choose i =
      (m.choose 0 + m.choose 1) + ∑ i ∈ Finset.Ico 2 (a + 1), m.choose i := by
    have hr : Finset.range (a + 1) = {0, 1} ∪ Finset.Ico 2 (a + 1) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    rw [hr, Finset.sum_union]
    · simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
  rw [hsplit]
  have htail : ∑ i ∈ Finset.Ico 2 (a + 1), m.choose i ≤ (a - 1) * m.choose a := by
    calc
      ∑ i ∈ Finset.Ico 2 (a + 1), m.choose i
        ≤ ∑ _i ∈ Finset.Ico 2 (a + 1), m.choose a :=
          Finset.sum_le_sum fun i hi ↦
            choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2) (by omega)
      _ = (a - 1) * m.choose a := by simp [Nat.card_Ico]
  calc
    (m.choose 0 + m.choose 1) + ∑ i ∈ Finset.Ico 2 (a + 1), m.choose i
      ≤ m.choose a + (a - 1) * m.choose a := Nat.add_le_add (le_trans h01 h2a) htail
    _ = a * m.choose a := by
      have : 1 + (a - 1) = a := by omega
      calc
        m.choose a + (a - 1) * m.choose a = (1 + (a - 1)) * m.choose a := by ring
        _ = a * m.choose a := by rw [this]

/-- Geometric-series upper bound on a prefix sum of binomial coefficients: for `2 * a < m`,
`∑_{i=0}^{a} C(m, i) ≤ ((m - a + 1) / (m - 2 a + 1)) · C(m, a)`. -/
theorem sum_choose_le_geometric {m a : ℕ} (ham : 2 * a < m) :
    (∑ i ∈ Finset.range (a + 1), (m.choose i : ℝ)) ≤
      (((m - a + 1 : ℕ) : ℝ) / ((m - 2 * a + 1 : ℕ) : ℝ)) * (m.choose a : ℝ) := by
  let r : ℝ := (a : ℝ) / ((m - a + 1 : ℕ) : ℝ)
  have hden_pos : (0 : ℝ) < ((m - a + 1 : ℕ) : ℝ) := by positivity
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    simp only [r, div_lt_one hden_pos]
    exact_mod_cast (show a < m - a + 1 by omega)
  have hstep : ∀ j ≤ a, (m.choose (a - j) : ℝ) ≤ r ^ j * (m.choose a : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ a := Nat.le_of_succ_le hj
      have h1 := ih hj'
      have hsub : a - j = (a - (j + 1)) + 1 := by omega
      have hrec := Nat.choose_succ_right_eq m (a - (j + 1))
      rw [← hsub] at hrec
      have hrecR : (m.choose (a - (j + 1)) : ℝ) * ((m - (a - (j + 1)) : ℕ) : ℝ) =
          (m.choose (a - j) : ℝ) * ((a - j : ℕ) : ℝ) := by exact_mod_cast hrec.symm
      have hratio : (m.choose (a - (j + 1)) : ℝ) ≤ r * (m.choose (a - j) : ℝ) := by
        have hma : (m - a + 1 : ℕ) ≤ m - (a - (j + 1)) := by omega
        have haj : a - j ≤ a := by omega
        have hmaR : ((m - a + 1 : ℕ) : ℝ) ≤ ((m - (a - (j + 1)) : ℕ) : ℝ) := by exact_mod_cast hma
        have hajR : ((a - j : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast haj
        have hpos_rhs : (0 : ℝ) < ((m - (a - (j + 1)) : ℕ) : ℝ) := lt_of_lt_of_le hden_pos hmaR
        rw [show r = (a : ℝ) / ((m - a + 1 : ℕ) : ℝ) from rfl]
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        have hle1 : (m.choose (a - (j + 1)) : ℝ) * ((m - a + 1 : ℕ) : ℝ) ≤
            (m.choose (a - (j + 1)) : ℝ) * ((m - (a - (j + 1)) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hmaR (Nat.cast_nonneg _)
        have hle2 : (m.choose (a - j) : ℝ) * ((a - j : ℕ) : ℝ) ≤ (m.choose (a - j) : ℝ) * (a : ℝ) :=
          mul_le_mul_of_nonneg_left hajR (Nat.cast_nonneg _)
        linarith
      calc
        (m.choose (a - (j + 1)) : ℝ) ≤ r * (m.choose (a - j) : ℝ) := hratio
        _ ≤ r * (r ^ j * (m.choose a : ℝ)) := mul_le_mul_of_nonneg_left h1 hr_nonneg
        _ = r ^ (j + 1) * (m.choose a : ℝ) := by rw [pow_succ']; ring
  have hrev : (∑ i ∈ Finset.range (a + 1), (m.choose i : ℝ)) =
      ∑ j ∈ Finset.range (a + 1), (m.choose (a - j) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun i ↦ (m.choose i : ℝ)) (a + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hrev]
  calc
    ∑ j ∈ Finset.range (a + 1), (m.choose (a - j) : ℝ)
      ≤ ∑ j ∈ Finset.range (a + 1), r ^ j * (m.choose a : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ hstep j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (∑ j ∈ Finset.range (a + 1), r ^ j) * (m.choose a : ℝ) := by rw [Finset.sum_mul]
    _ ≤ (1 / (1 - r)) * (m.choose a : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [geom_sum_eq (ne_of_lt hr_lt_one)]
        have h1mr : 0 < 1 - r := by linarith
        have hrew : (r ^ (a + 1) - 1) / (r - 1) = (1 - r ^ (a + 1)) / (1 - r) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt h1mr)
        have : 0 ≤ r ^ (a + 1) := pow_nonneg hr_nonneg _
        linarith
    _ = (((m - a + 1 : ℕ) : ℝ) / ((m - 2 * a + 1 : ℕ) : ℝ)) * (m.choose a : ℝ) := by
        congr 1
        have hnum : ((m - 2 * a + 1 : ℕ) : ℝ) = ((m - a + 1 : ℕ) : ℝ) - (a : ℝ) := by
          have : m - 2 * a + 1 + a = m - a + 1 := by omega
          have hR : ((m - 2 * a + 1 : ℕ) : ℝ) + (a : ℝ) = ((m - a + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        have hpos2 : (0 : ℝ) < ((m - 2 * a + 1 : ℕ) : ℝ) := by positivity
        simp only [r]
        rw [hnum]
        field_simp [ne_of_gt hden_pos, ne_of_gt (show (0 : ℝ) < ((m - a + 1 : ℕ) : ℝ) - (a : ℝ) by
          linarith)]

/-- Exact binomial ratio inequality used in Lemma 12: for `Δ ≤ ℓ ≤ M` with `0 < M`,
`C(M - Δ, ℓ - Δ) / C(M, ℓ) ≤ (ℓ / M)^Δ`. -/
theorem choose_sub_ratio_le_pow {M ℓ Δ : ℕ} (hΔ : Δ ≤ ℓ) (hℓ : ℓ ≤ M) (hM : 0 < M) :
    (((M - Δ).choose (ℓ - Δ) : ℝ) / (M.choose ℓ : ℝ)) ≤ ((ℓ : ℝ) / (M : ℝ)) ^ Δ := by
  induction Δ with
  | zero =>
    have hcpos : (0 : ℝ) < (M.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓ)
    simp [ne_of_gt hcpos]
  | succ Δ ih =>
    have hΔ' : Δ ≤ ℓ := Nat.le_of_succ_le hΔ
    have h1 := ih hΔ'
    have hMΔ : 0 < M - Δ := by omega
    have hℓΔ : 0 < ℓ - Δ := by omega
    have hsubM : M - Δ = (M - (Δ + 1)) + 1 := by omega
    have hsubℓ : ℓ - Δ = (ℓ - (Δ + 1)) + 1 := by omega
    have hrec : (M - Δ) * (M - (Δ + 1)).choose (ℓ - (Δ + 1)) =
        (ℓ - Δ) * (M - Δ).choose (ℓ - Δ) := by
      have h := Nat.add_one_mul_choose_eq (M - (Δ + 1)) (ℓ - (Δ + 1))
      rw [← hsubM, ← hsubℓ] at h
      simpa [mul_comm] using h
    have hrecR : ((M - Δ : ℕ) : ℝ) * ((M - (Δ + 1)).choose (ℓ - (Δ + 1)) : ℝ) =
        ((ℓ - Δ : ℕ) : ℝ) * ((M - Δ).choose (ℓ - Δ) : ℝ) := by exact_mod_cast hrec
    have hcpos : (0 : ℝ) < (M.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓ)
    have hMΔpos : (0 : ℝ) < ((M - Δ : ℕ) : ℝ) := Nat.cast_pos.mpr hMΔ
    have hfrac : ((M - (Δ + 1)).choose (ℓ - (Δ + 1)) : ℝ) / (M.choose ℓ : ℝ) =
        (((ℓ - Δ : ℕ) : ℝ) / ((M - Δ : ℕ) : ℝ)) *
          (((M - Δ).choose (ℓ - Δ) : ℝ) / (M.choose ℓ : ℝ)) := by
      field_simp [ne_of_gt hcpos, ne_of_gt hMΔpos]
      linarith
    have hmono : ((ℓ - Δ : ℕ) : ℝ) / ((M - Δ : ℕ) : ℝ) ≤ (ℓ : ℝ) / (M : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      rw [div_le_div_iff₀ hMΔpos hMpos, Nat.cast_sub hΔ', Nat.cast_sub (le_trans hΔ' hℓ)]
      have hℓM : (ℓ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hℓ
      have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [hfrac, pow_succ']
    refine mul_le_mul hmono h1 (by positivity) (by positivity)

/-- Elementary Stirling upper bound: for `0 < k`, `C(N, k) ≤ (e · N / k)^k`. -/
theorem choose_le_exp_pow (N : ℕ) {k : ℕ} (hk : 0 < k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : N.choose k * k.factorial ≤ N ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N k
  have hdescR : (N.choose k : ℝ) * (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast hdesc
  have hexp_term : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact le_trans
      (Finset.single_le_sum (f := fun j ↦ (k : ℝ) ^ j / (j.factorial : ℝ))
        (fun j _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (Nat.cast_nonneg _)) hmem) hsum
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hexp_term
  have hchoose_le : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hdescR
  have h1 : (N : ℝ) ^ k / (k.factorial : ℝ) =
      ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [div_pow]
    field_simp [ne_of_gt hk_pos, ne_of_gt hfac_pos]
  calc
    (N.choose k : ℝ) ≤ ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [← h1]; exact hchoose_le
    _ ≤ ((N : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k :=
      mul_le_mul_of_nonneg_left hexp_term (by positivity)
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
      rw [← mul_pow]
      congr 1
      ring

end BinomialBounds

/-! ### Claim 10: Generalized Hamming / Gilbert–Varshamov Packing Bound -/

section HammingPacking

/-- **Claim 10 (Generalized Hamming / Gilbert–Varshamov bound, [10, Section 1.7]).**
For positive integers `n, k, Δ₀` with `Δ₀ ≤ k`, there exists a subset `P ⊆ [n]^{2k}` of pairwise
Hamming distance at least `Δ₀` with `|P| ≥ n^{2k - Δ₀} / (Δ₀ · C(2k, Δ₀))`. -/
theorem claim10_exists_hamming_packing {n k Δ₀ : ℕ} (hn : 0 < n) (hΔ₀ : 0 < Δ₀) (hΔk : Δ₀ ≤ k) :
    ∃ P : Finset (Fin (2 * k) → Fin n),
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → Δ₀ ≤ hammingDist x y) ∧
      ((n : ℝ) ^ (2 * k - Δ₀)) / ((Δ₀ : ℝ) * ((2 * k).choose Δ₀ : ℝ)) ≤ (P.card : ℝ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C, _, hdist, _, hbound⟩ :=
    TauCeti.exists_code_gilbert_bound (ι := Fin (2 * k)) (α := Fin n) (d := Δ₀) hΔ₀
  let P : Finset (Fin (2 * k) → Fin n) := C.toFinset
  refine ⟨P, fun x hx y hy hxy ↦ hdist x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hxy,
    ?_⟩
  have hcard : Nat.card C = P.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card C]
  rw [Fintype.card_fin, Fintype.card_fin, hcard] at hbound
  have hvol : TauCeti.hammingBallVolume n (2 * k) (Δ₀ - 1) ≤
      Δ₀ * (2 * k).choose Δ₀ * n ^ Δ₀ := by
    rw [TauCeti.hammingBallVolume_def, Nat.sub_add_cancel hΔ₀]
    calc
      ∑ j ∈ Finset.range Δ₀, (2 * k).choose j * (n - 1) ^ j
        ≤ ∑ _j ∈ Finset.range Δ₀, (2 * k).choose Δ₀ * n ^ Δ₀ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjlt : j < Δ₀ := Finset.mem_range.mp hj
          refine Nat.mul_le_mul ?_ ?_
          · exact choose_le_choose_of_le_half (le_of_lt hjlt) (by omega)
          · exact le_trans (Nat.pow_le_pow_left (Nat.sub_le n 1) j)
              (Nat.pow_le_pow_right hn (le_of_lt hjlt))
      _ = Δ₀ * ((2 * k).choose Δ₀ * n ^ Δ₀) := by simp
      _ = Δ₀ * (2 * k).choose Δ₀ * n ^ Δ₀ := by ring
  have hprod_le : n ^ (2 * k) ≤ P.card * (Δ₀ * (2 * k).choose Δ₀ * n ^ Δ₀) :=
    le_trans hbound (Nat.mul_le_mul_left _ hvol)
  have hpow_split : n ^ (2 * k) = n ^ (2 * k - Δ₀) * n ^ Δ₀ := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow_split] at hprod_le
  have hnΔ_pos : 0 < n ^ Δ₀ := pow_pos hn Δ₀
  have hcancel : n ^ (2 * k - Δ₀) ≤ P.card * (Δ₀ * (2 * k).choose Δ₀) := by
    have : n ^ (2 * k - Δ₀) * n ^ Δ₀ ≤ (P.card * (Δ₀ * (2 * k).choose Δ₀)) * n ^ Δ₀ := by
      simpa [mul_assoc] using hprod_le
    exact Nat.le_of_mul_le_mul_right this hnΔ_pos
  have hden_pos : (0 : ℝ) < (Δ₀ : ℝ) * ((2 * k).choose Δ₀ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hΔ₀) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  rw [div_le_iff₀ hden_pos]
  exact_mod_cast hcancel

end HammingPacking

end Papers.lipics_stacs_2020_47
