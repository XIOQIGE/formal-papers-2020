module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Argentieri, "Diophantine sets in
   general are Cantor sets", arXiv:2012.13998, https://arxiv.org/abs/2012.13998. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13998.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergent Intervals and Measure Bounds (Lemmas 1–3 and Lemma 9)

This module formalizes the continued-fraction convergent intervals
$I_n = (p_n/q_n, p_{n+2}/q_{n+2})$ and inner gaps
$A_n = (p_n/q_n + \gamma/q_n^{\tau+1}, p_{n+2}/q_{n+2} - \gamma/q_{n+2}^{\tau+1})$
from Section 3 of Argentieri (`arXiv:2012.13998`), together with parity ordering and approximation
bounds for convergents, Lemmas 1–3, the deterministic
measure and accumulation core of Proposition 1, and Lemma 9.

## Main declarations

- `Papers.arxiv_2012_13998.convRat`, `Papers.arxiv_2012_13998.convInterval`,
  `Papers.arxiv_2012_13998.innerConvInterval`: the $n$-th convergent rational $p_n / q_n$,
  the even-step convergent interval $I_n = (p_n/q_n, p_{n+2}/q_{n+2})$, and the inner gap
  $A_n = (p_n/q_n + \gamma / q_n^{\tau+1}, p_{n+2}/q_{n+2} - \gamma / q_{n+2}^{\tau+1})$.
- `Papers.arxiv_2012_13998.convRat_even_lt_even_succ_succ`,
  `Papers.arxiv_2012_13998.convRat_even_lt_self`,
  `Papers.arxiv_2012_13998.self_lt_convRat_odd`,
  `Papers.arxiv_2012_13998.self_sub_convRat_even_lt_one_div_sq`,
  `Papers.arxiv_2012_13998.one_div_lt_self_sub_convRat_even`,
  `Papers.arxiv_2012_13998.strictMono_convRat_even`: parity order and error bounds for
  convergents of irrational $\alpha$.
- `Papers.arxiv_2012_13998.lemma1_non_intersect_A`: Lemma 1, showing that for
  large even $n$, rational intervals $(p/q - \gamma/q^{\tau+1}, p/q + \gamma/q^{\tau+1})$ with
  $p/q \notin I_n$ have endpoints outside $A_n$.
- `Papers.arxiv_2012_13998.lemma2_small_denom_bound`: Lemma 2, bounding
  $p/q + \gamma/q^{\tau+1}$ away from $p_{n+2}/q_{n+2} - \gamma/q_{n+2}^{\tau+1}$ by
  $2\gamma / q_{n+2}^{\tau-1}$ when $p/q \in I_n$ and $q < q_{n+2}$.
- `Papers.arxiv_2012_13998.lemma3_large_denom_measure`: Lemma 3, bounding the
  Lebesgue measure of the union of intervals around $p/q \in I_n$ with $q \ge q_{n+2}$ by
  $2\gamma / q_{n+2}^{\tau-1}$.
- `Papers.arxiv_2012_13998.pos_measure_inter_convInterval_of_strong_gap`,
  `Papers.arxiv_2012_13998.mem_accumPoints_diophantineSet_of_strong_gap`: deterministic core of
  Proposition 1.
- `Papers.arxiv_2012_13998.lemma9_accum_of_infinitely_many_gaps`: Lemma 9,
  deducing $\alpha \in \mathcal{A}(D_{\gamma,\tau})$ from infinitely many strong even-convergent
  gaps.

## Source correspondence

- `main.tex` (Section 3, lines 683–756):
  `convRat`, `convInterval`, `innerConvInterval`, `lemma1_non_intersect_A`,
  `lemma2_small_denom_bound`, `lemma3_large_denom_measure`.
- `main.tex` (Section 3, lines 886–974):
  `pos_measure_inter_convInterval_of_strong_gap`,
  `mem_accumPoints_diophantineSet_of_strong_gap`, and `lemma9_accum_of_infinitely_many_gaps`.
-/

@[expose] public section

open Filter Set Topology MeasureTheory GenContFract
open GenContFract (of)
open scoped ENNReal

namespace Papers.arxiv_2012_13998

/-! ### Convergent rationals, intervals, and parity ordering -/

/-- The $n$-th convergent rational $p_n / q_n \in \mathbb{R}$ of $\alpha \in \mathbb{R}$. -/
noncomputable def convRat (α : ℝ) (n : ℕ) : ℝ :=
  ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ)

/-- Definitional equality for `convRat`. -/
theorem convRat_def (α : ℝ) (n : ℕ) :
    convRat α n = ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) :=
  rfl

/-- `convRat α n` coincides with the real cast of `α.convergent n`. -/
theorem convRat_eq_ratCast (α : ℝ) (n : ℕ) :
    convRat α n = (α.convergent n : ℝ) := by
  rw [convRat_def, Rat.cast_def]

/-- At $n = 0$, `convRat α 0 = ⌊α⌋`. -/
@[simp]
theorem convRat_zero (α : ℝ) : convRat α 0 = ⌊α⌋ := by
  simp [convRat_eq_ratCast, Real.convergent_zero]

/-- The $n$-th convergent interval $I_n = (p_n / q_n, p_{n+2} / q_{n+2})$. -/
noncomputable def convInterval (α : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (convRat α n) (convRat α (n + 2))

/-- Definitional equality for `convInterval`. -/
theorem convInterval_def (α : ℝ) (n : ℕ) :
    convInterval α n = Ioo (convRat α n) (convRat α (n + 2)) :=
  rfl

/-- Membership characterization of `convInterval`. -/
@[simp, grind =]
theorem mem_convInterval {α x : ℝ} {n : ℕ} :
    x ∈ convInterval α n ↔ convRat α n < x ∧ x < convRat α (n + 2) :=
  Iff.rfl

/-- The inner gap interval
$A_n = (p_n / q_n + \gamma / q_n^{\tau+1}, p_{n+2} / q_{n+2} - \gamma / q_{n+2}^{\tau+1})$. -/
noncomputable def innerConvInterval (α γ τ : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1))
    (convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1))

/-- Definitional equality for `innerConvInterval`. -/
theorem innerConvInterval_def (α γ τ : ℝ) (n : ℕ) :
    innerConvInterval α γ τ n =
      Ioo (convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1))
        (convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1)) :=
  rfl

/-- Membership characterization of `innerConvInterval`. -/
@[simp, grind =]
theorem mem_innerConvInterval {α γ τ x : ℝ} {n : ℕ} :
    x ∈ innerConvInterval α γ τ n ↔
      convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < x ∧
        x < convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) :=
  Iff.rfl

private lemma den_convergent_pos_real (α : ℝ) (n : ℕ) : (0 : ℝ) < (α.convergent n).den := by
  exact_mod_cast (α.convergent n).pos

private lemma one_le_den_convergent_real (α : ℝ) (n : ℕ) : (1 : ℝ) ≤ (α.convergent n).den := by
  exact_mod_cast (α.convergent n).pos

private lemma den_convergent_lt_succ_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (α.convergent n).den < (α.convergent (n + 2)).den := by
  have hrec := den_convergent_succ_succ_nat hα n
  have ha1 : 1 ≤ (partialQuotient α (n + 2)).toNat := by
    have : 1 ≤ partialQuotient α (n + 2) := (partialQuotient_succ_eq_floor hα (n + 1)).2; omega
  have : 0 < (α.convergent (n + 1)).den := (α.convergent (n + 1)).pos
  nlinarith

private lemma den_convergent_lt_succ_of_one_le {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    (α.convergent n).den < (α.convergent (n + 1)).den := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hrec := den_convergent_succ_succ_nat hα k
  have ha1 : 1 ≤ (partialQuotient α (k + 2)).toNat := by
    have : 1 ≤ partialQuotient α (k + 2) := (partialQuotient_succ_eq_floor hα (k + 1)).2; omega
  have : 0 < (α.convergent k).den := (α.convergent k).pos
  have : 0 < (α.convergent (k + 1)).den := (α.convergent (k + 1)).pos
  nlinarith

/-- Exact two-step difference of even convergents:
$p_{n+2}/q_{n+2} - p_n/q_n = 1/(q_n q_{n+1}) - 1/(q_{n+1} q_{n+2})$ for even $n$. -/
theorem convRat_even_succ_succ_sub {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : Even n) :
    convRat α (n + 2) - convRat α n =
      1 / (((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ)) -
        1 / (((α.convergent (n + 1)).den : ℝ) * ((α.convergent (n + 2)).den : ℝ)) := by
  have hdet0 : ((α.convergent n).num : ℝ) * (α.convergent (n + 1)).den -
      (α.convergent n).den * (α.convergent (n + 1)).num = (-1 : ℝ) ^ (n + 1) := by
    exact_mod_cast Real.num_convergent_mul_den_sub (hα.not_of_terminatedAt n)
  have hdet1 : ((α.convergent (n + 1)).num : ℝ) * (α.convergent (n + 2)).den -
      (α.convergent (n + 1)).den * (α.convergent (n + 2)).num = (-1 : ℝ) ^ (n + 2) := by
    exact_mod_cast Real.num_convergent_mul_den_sub (hα.not_of_terminatedAt (n + 1))
  have hpow1 : (-1 : ℝ) ^ (n + 1) = -1 := by rw [pow_succ, hn.neg_one_pow]; ring
  have hpow2 : (-1 : ℝ) ^ (n + 2) = 1 := by rw [pow_succ, pow_succ, hn.neg_one_pow]; ring
  have hq0 := (den_convergent_pos_real α n).ne'
  have hq1 := (den_convergent_pos_real α (n + 1)).ne'
  have hq2 := (den_convergent_pos_real α (n + 2)).ne'
  have hs1 : convRat α (n + 1) - convRat α n =
      1 / (((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ)) := by
    rw [convRat_def, convRat_def]; field_simp [hq0, hq1]; linarith [hdet0, hpow1]
  have hs2 : convRat α (n + 2) - convRat α (n + 1) =
      -1 / (((α.convergent (n + 1)).den : ℝ) * ((α.convergent (n + 2)).den : ℝ)) := by
    rw [convRat_def, convRat_def]; field_simp [hq1, hq2]; linarith [hdet1, hpow2]
  calc convRat α (n + 2) - convRat α n
      = (convRat α (n + 2) - convRat α (n + 1)) + (convRat α (n + 1) - convRat α n) := by ring
    _ = _ := by rw [hs1, hs2]; ring

/-- For irrational $\alpha$ and even $n$, $p_n / q_n < p_{n+2} / q_{n+2}$. -/
theorem convRat_even_lt_even_succ_succ {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : Even n) :
    convRat α n < convRat α (n + 2) := by
  have hsub := convRat_even_succ_succ_sub hα hn
  have hq0 := den_convergent_pos_real α n
  have hq1 := den_convergent_pos_real α (n + 1)
  have hq2 := den_convergent_pos_real α (n + 2)
  have hq0_lt_q2 : ((α.convergent n).den : ℝ) < (α.convergent (n + 2)).den := by
    exact_mod_cast den_convergent_lt_succ_succ hα n
  have hlt : 1 / (((α.convergent (n + 1)).den : ℝ) * ((α.convergent (n + 2)).den : ℝ)) <
      1 / (((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ)) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]; nlinarith
  linarith

/-- For irrational $\alpha$ and even $n$, $p_n / q_n < \alpha$. -/
theorem convRat_even_lt_self {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : Even n) :
    convRat α n < α := by
  obtain ⟨ifp, hs, hfr_pos, _, _, _, _⟩ := exists_stream_completeQuotient hα n
  have hsub := sub_convs_eq hs
  simp only [hfr_pos.ne', ↓reduceIte, Real.convs_eq_convergent, ← convRat_eq_ratCast] at hsub
  have hB : ((of α).contsAux (n + 1)).b = ((α.convergent n).den : ℝ) := by
    rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, Real.den_convergent]
  have hpB : 0 ≤ ((of α).contsAux n).b := zero_le_of_contsAux_b
  have hq := den_convergent_pos_real α n
  rw [hn.neg_one_pow, hB] at hsub
  have : 0 < (1 : ℝ) / (((α.convergent n).den : ℝ) *
      (ifp.fr⁻¹ * ((α.convergent n).den : ℝ) + ((of α).contsAux n).b)) := by positivity
  linarith

/-- For irrational $\alpha$ and odd $n$, $\alpha < p_n / q_n$. -/
theorem self_lt_convRat_odd {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : Odd n) :
    α < convRat α n := by
  obtain ⟨ifp, hs, hfr_pos, _, _, _, _⟩ := exists_stream_completeQuotient hα n
  have hsub := sub_convs_eq hs
  simp only [hfr_pos.ne', ↓reduceIte, Real.convs_eq_convergent, ← convRat_eq_ratCast] at hsub
  have hB : ((of α).contsAux (n + 1)).b = ((α.convergent n).den : ℝ) := by
    rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, Real.den_convergent]
  have hpB : 0 ≤ ((of α).contsAux n).b := zero_le_of_contsAux_b
  have hq := den_convergent_pos_real α n
  rw [hn.neg_one_pow, neg_div, hB] at hsub
  have : 0 < (1 : ℝ) / (((α.convergent n).den : ℝ) *
      (ifp.fr⁻¹ * ((α.convergent n).den : ℝ) + ((of α).contsAux n).b)) := by positivity
  linarith

/-- For irrational $\alpha$ and even $n$, $\alpha - p_n / q_n < 1 / q_n^2$. -/
theorem self_sub_convRat_even_lt_one_div_sq {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : Even n) :
    α - convRat α n < 1 / ((α.convergent n).den : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp only [convRat_zero, Real.convergent_zero, Rat.den_intCast, Nat.cast_one, one_pow, div_one]
    exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one α)
  · have hlt_self := convRat_even_lt_self hα hn
    have hle := Real.abs_sub_convergent_le α n
    rw [← convRat_eq_ratCast, abs_of_pos (sub_pos.mpr hlt_self)] at hle
    have hq0 := den_convergent_pos_real α n
    have hq_lt : ((α.convergent n).den : ℝ) < (α.convergent (n + 1)).den := by
      exact_mod_cast den_convergent_lt_succ_of_one_le hα hn1
    calc α - convRat α n
        ≤ 1 / (((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ)) := hle
      _ < 1 / ((α.convergent n).den : ℝ) ^ 2 := by
          rw [sq, one_div_lt_one_div (by positivity) (by positivity)]; nlinarith

/-- For irrational $\alpha$ and even $n$,
$1 / (q_n (q_n + q_{n+1})) < \alpha - p_n / q_n$. -/
theorem one_div_lt_self_sub_convRat_even {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : Even n) :
    1 / (((α.convergent n).den : ℝ) *
      (((α.convergent n).den : ℝ) + ((α.convergent (n + 1)).den : ℝ))) < α - convRat α n := by
  have hlt := Real.one_div_lt_abs_sub_convergent hα n
  rw [← convRat_eq_ratCast, abs_of_pos (sub_pos.mpr (convRat_even_lt_self hα hn))] at hlt
  exact hlt

/-- Strict monotonicity of `convRat α` along even indices for irrational $\alpha$. -/
theorem strictMono_convRat_even {α : ℝ} (hα : Irrational α) {n m : ℕ}
    (hn : Even n) (hm : Even m) (hnm : n < m) :
    convRat α n < convRat α m := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨l, hl⟩ := hm
  rw [← two_mul] at hk hl
  subst hk hl
  have hkl : k < l := by omega
  clear hnm
  induction l generalizing k with
  | zero => omega
  | succ l ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkl with hlt | rfl
    · exact (ih k (by omega)).trans (convRat_even_lt_even_succ_succ hα (even_two_mul l))
    · exact convRat_even_lt_even_succ_succ hα (even_two_mul k)

private lemma monotoneOn_convRat_even {α : ℝ} (hα : Irrational α) {n m : ℕ}
    (hn : Even n) (hm : Even m) (hnm : n ≤ m) :
    convRat α n ≤ convRat α m := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact le_rfl
  · exact (strictMono_convRat_even hα hn hm hlt).le

/-! ### Auxiliary rational-location and asymptotic bounds -/

private lemma rat_den_eq_of_coprime {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q) :
    ((p : ℚ) / (q : ℚ)).den = q := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  exact_mod_cast Rat.den_div_eq_of_coprime hq_pos hcop

private lemma eq_convergent_of_convRat_eq {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) {k : ℕ} (heq : (p : ℝ) / q = convRat α k) :
    p = (α.convergent k).num ∧ q = (α.convergent k).den := by
  have hq_rat : (p : ℚ) / (q : ℚ) = α.convergent k := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rwa [← convRat_eq_ratCast]
  have hden : q = (α.convergent k).den := by
    rw [← rat_den_eq_of_coprime hq hcop, hq_rat]
  refine ⟨?_, hden⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [convRat_def, ← hden] at heq
  have hnumR : (p : ℝ) = ((α.convergent k).num : ℝ) := by
    field_simp [hq_ne] at heq; exact heq
  exact Int.cast_injective hnumR

private lemma gamma_lt_half_of_mem_diophantineSet {γ τ α : ℝ} (hα : α ∈ diophantineSet γ τ) :
    γ < 1 / 2 := by
  by_contra hge
  rw [diophantineSet_eq_empty_of_half_le (not_lt.mp hge) τ] at hα
  exact hα

private lemma rpow_div_lt_of_mem_diophantineSet_of_gt {γ τ α : ℝ} (hα : α ∈ diophantineSet γ τ)
    {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hgt : α < (p : ℝ) / q) :
    γ / (q : ℝ) ^ (τ + 1) ≤ (p : ℝ) / q - α := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hdist : Real.distInt ((q : ℝ) * α) ≤ (q : ℝ) * ((p : ℝ) / q - α) := by
    calc Real.distInt ((q : ℝ) * α)
        ≤ |(q : ℝ) * α - p| := Real.distInt_le_abs_sub_int _ p
      _ = (q : ℝ) * ((p : ℝ) / q - α) := by
          have heq : (q : ℝ) * α - p = -((q : ℝ) * ((p : ℝ) / q - α)) := by
            field_simp [hq0.ne']; ring
          rw [heq, abs_neg, abs_of_pos (mul_pos hq0 (sub_pos.mpr hgt))]
  have hbound := (hα.2 q hq).trans hdist
  have hrpow : (q : ℝ) ^ (τ + 1) = (q : ℝ) ^ τ * (q : ℝ) := by
    rw [Real.rpow_add hq0, Real.rpow_one]
  rw [hrpow, ← div_div, div_le_iff₀ hq0]
  linarith

private lemma rat_add_rpow_lt_self_of_lt {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 1 < τ)
    (hα : α ∈ diophantineSet γ τ)
    (h1 : ∀ n : ℕ, Even n → γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n)
    {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q) (hlt : (p : ℝ) / q < α) :
    (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) < α := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  have hγ_half := gamma_lt_half_of_mem_diophantineSet hα
  by_cases hconv : ∃ k : ℕ, (p : ℚ) / (q : ℚ) = α.convergent k
  · obtain ⟨k, hk⟩ := hconv
    have hcast : (p : ℝ) / q = convRat α k := by
      have : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = (α.convergent k : ℝ) := congrArg Rat.cast hk
      push_cast at this; rwa [convRat_eq_ratCast]
    obtain ⟨_, hq_eq⟩ := eq_convergent_of_convRat_eq hq hcop hcast
    rcases Nat.even_or_odd k with hev | hodd
    · have hk1 := h1 k hev; rw [← hq_eq, ← hcast] at hk1; linarith
    · linarith [self_lt_convRat_odd hirr hodd]
  · push Not at hconv
    have hleg : 1 / (2 * (q : ℝ) ^ 2) ≤ α - (p : ℝ) / q := by
      by_contra hlt_leg; rw [not_le] at hlt_leg
      have hden := rat_den_eq_of_coprime hq hcop
      have hleg_rat : |α - (((p : ℚ) / (q : ℚ) : ℚ) : ℝ)| <
          1 / (2 * (((p : ℚ) / (q : ℚ)).den : ℝ) ^ 2) := by
        push_cast; rw [hden, abs_of_pos (sub_pos.mpr hlt)]; exact hlt_leg
      obtain ⟨k, hk⟩ := Real.exists_rat_eq_convergent hleg_rat
      exact hconv k hk
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
    have hpow_le : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (τ + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num; linarith)
    have hdiv_lt : γ / (q : ℝ) ^ (τ + 1) < 1 / (2 * (q : ℝ) ^ 2) := by
      calc γ / (q : ℝ) ^ (τ + 1)
          ≤ γ / (q : ℝ) ^ 2 := div_le_div_of_nonneg_left hγ.le (by positivity) hpow_le
        _ < (1 / 2) / (q : ℝ) ^ 2 := div_lt_div_of_pos_right hγ_half (by positivity)
        _ = 1 / (2 * (q : ℝ) ^ 2) := by ring
    linarith

private lemma abs_den_mul_sub_num_of_lt {α : ℝ} {q : ℕ} {p : ℤ} (hq : 1 ≤ q)
    (hlt : (p : ℝ) / q < α) :
    |(q : ℝ) * α - p| = (q : ℝ) * (α - (p : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have heq : (q : ℝ) * α - p = (q : ℝ) * (α - (p : ℝ) / q) := by field_simp [hq0.ne']
  rw [heq, abs_of_pos (mul_pos hq0 (sub_pos.mpr hlt))]

private lemma den_convergent_lt_of_mem_convInterval {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hn : Even n) {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hmem : (p : ℝ) / q ∈ convInterval α n) :
    (α.convergent n).den < q := by
  by_contra hle; rw [not_lt] at hle
  have hlt_α : (p : ℝ) / q < α := hmem.2.trans (convRat_even_lt_self hα (hn.add (by decide)))
  have hqn_lt_α := convRat_even_lt_self hα hn
  rcases eq_or_lt_of_le hle with hq_eq | hq_lt
  · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hp_gt : (α.convergent n).num < p := by
      have h1 := hmem.1
      rw [convRat_def, ← hq_eq, div_lt_div_iff_of_pos_right hq0] at h1
      exact Int.cast_lt.mp h1
    have hp_ge : ((α.convergent n).num : ℝ) + 1 ≤ p := by
      exact_mod_cast (show (α.convergent n).num + 1 ≤ p by omega)
    have hstep : 1 / (q : ℝ) ≤ (p : ℝ) / q - convRat α n := by
      rw [convRat_def, ← hq_eq, ← sub_div, div_le_div_iff_of_pos_right hq0]; linarith
    have hsq : α - convRat α n < 1 / (q : ℝ) := by
      calc α - convRat α n
          < 1 / ((α.convergent n).den : ℝ) ^ 2 := self_sub_convRat_even_lt_one_div_sq hα hn
        _ = 1 / (q : ℝ) ^ 2 := by rw [hq_eq]
        _ ≤ 1 / (q : ℝ) := by
            have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
            exact div_le_div_of_nonneg_left zero_le_one hq0 (by nlinarith)
    linarith [hmem.1]
  · have hlag := Real.abs_den_convergent_mul_sub_num_lt_of_lt (hα.not_of_terminatedAt n) hq hq_lt p
    have eq1 := abs_den_mul_sub_num_of_lt (α.convergent n).pos hqn_lt_α
    have eq2 := abs_den_mul_sub_num_of_lt hq hlt_α
    have hqn_pos := den_convergent_pos_real α n
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hq_lt_qn : (q : ℝ) < (α.convergent n).den := by exact_mod_cast hq_lt
    have hmem1 := hmem.1
    rw [convRat_def] at hmem1
    rw [eq1, eq2] at hlag
    nlinarith

private lemma exists_even_convInterval_of_lt {α : ℝ} (hα : Irrational α) {x : ℝ}
    (hx0 : convRat α 0 < x) (hxα : x < α) (hne : ∀ k : ℕ, Even k → x ≠ convRat α k) :
    ∃ m : ℕ, Even m ∧ x ∈ convInterval α m := by
  have hex : ∃ k : ℕ, x < convRat α (2 * k) := by
    have htend : Tendsto (fun k : ℕ ↦ ((α.convergent (2 * k)).den : ℝ) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun m : ℕ ↦ ((α.convergent m).den : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hα))
      exact h1.comp (tendsto_atTop_mono (fun k ↦ by omega : ∀ k : ℕ, k ≤ 2 * k) tendsto_id)
    obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (1 / (α - x))).exists
    refine ⟨k, ?_⟩
    have hsub := self_sub_convRat_even_lt_one_div_sq hα (even_two_mul k)
    have hq_pos : (0 : ℝ) < ((α.convergent (2 * k)).den : ℝ) ^ 2 := by
      have := den_convergent_pos_real α (2 * k); positivity
    have hinv : 1 / ((α.convergent (2 * k)).den : ℝ) ^ 2 < α - x := by
      rw [div_lt_iff₀ hq_pos, ← div_lt_iff₀' (sub_pos.mpr hxα)]; exact hk
    linarith
  classical
  let k₀ := Nat.find hex
  have hk₀ : x < convRat α (2 * k₀) := Nat.find_spec hex
  have hk₀_ne0 : k₀ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk₀; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero hk₀_ne0
  rw [hj] at hk₀
  have hj_le : convRat α (2 * j) ≤ x := not_lt.mp (Nat.find_min hex (by omega : j < k₀))
  refine ⟨2 * j, even_two_mul j, hj_le.lt_of_ne' (hne (2 * j) (even_two_mul j)), ?_⟩
  simpa [mul_add] using hk₀

private lemma tendsto_den_convergent_rpow_atTop {α : ℝ} (hα : Irrational α) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ ((α.convergent n).den : ℝ) ^ s) atTop atTop :=
  (tendsto_rpow_atTop hs).comp (tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hα))

private lemma one_div_two_sq_le_sub_of_mem_convInterval {α : ℝ} (hα : Irrational α) {m : ℕ}
    (hm : Even m) {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (hmem : (p : ℝ) / q ∈ convInterval α m) (hhalf : 2 * q < (α.convergent (m + 2)).den) :
    1 / (2 * (q : ℝ) ^ 2) ≤ α - (p : ℝ) / q := by
  have hlt_α : (p : ℝ) / q < α :=
    hmem.2.trans (convRat_even_lt_self hα (hm.add (by decide : Even 2)))
  have hnot_conv : ∀ k : ℕ, (p : ℚ) / (q : ℚ) ≠ α.convergent k := by
    intro k hk
    have hcast : (p : ℝ) / q = convRat α k := by
      have : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = (α.convergent k : ℝ) := congrArg Rat.cast hk
      push_cast at this; rwa [convRat_eq_ratCast]
    obtain ⟨_, hq_eq⟩ := eq_convergent_of_convRat_eq hq hcop hcast
    have hk_gt : m < k := by
      by_contra hle_k
      have hden_le : (α.convergent k).den ≤ (α.convergent m).den :=
        Real.monotone_den_convergent α (not_lt.mp hle_k)
      have := den_convergent_lt_of_mem_convInterval hα hm hq hmem
      omega
    have hk_lt : k < m + 2 := by
      by_contra hge_k
      have hden_le : (α.convergent (m + 2)).den ≤ (α.convergent k).den :=
        Real.monotone_den_convergent α (not_lt.mp hge_k)
      omega
    obtain rfl : k = m + 1 := by omega
    linarith [self_lt_convRat_odd hα hm.add_one]
  by_contra hlt_leg; rw [not_le] at hlt_leg
  have hden := rat_den_eq_of_coprime hq hcop
  have hleg_rat : |α - (((p : ℚ) / (q : ℚ) : ℚ) : ℝ)| <
      1 / (2 * (((p : ℚ) / (q : ℚ)).den : ℝ) ^ 2) := by
    push_cast; rw [hden, abs_of_pos (sub_pos.mpr hlt_α)]; exact hlt_leg
  obtain ⟨k, hk⟩ := Real.exists_rat_eq_convergent hleg_rat
  exact hnot_conv k hk

private lemma rpow_div_lt_neg_convRat_zero {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 1 < τ)
    (hα : α ∈ diophantineSet γ τ) {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hlt : (p : ℝ) / q < convRat α 0) :
    (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) < convRat α 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hfl0 : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hα.1.1],
    by push_cast; linarith [hα.1.2]⟩
  rw [convRat_zero, hfl0, Int.cast_zero] at hlt ⊢
  have hp_neg : p ≤ -1 := by
    have hpR : (p : ℝ) < 0 := by
      rw [div_lt_iff₀ hq0, zero_mul] at hlt; exact hlt
    have hpZ : p < 0 := by exact_mod_cast hpR
    omega
  have hp_le : (p : ℝ) ≤ -1 := by exact_mod_cast hp_neg
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow_ge : (q : ℝ) ≤ (q : ℝ) ^ (τ + 1) := by
    conv_lhs => rw [← Real.rpow_one (q : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hγ_half := gamma_lt_half_of_mem_diophantineSet hα
  have hdiv_lt : γ / (q : ℝ) ^ (τ + 1) < 1 / (q : ℝ) := by
    calc γ / (q : ℝ) ^ (τ + 1)
        ≤ γ / (q : ℝ) := div_le_div_of_nonneg_left hγ.le hq0 hpow_ge
      _ < 1 / (q : ℝ) := div_lt_div_of_pos_right (by linarith) hq0
  have hpq_le : (p : ℝ) / q ≤ -1 / (q : ℝ) := div_le_div_of_nonneg_right hp_le hq0.le
  linarith [show (-1 : ℝ) / q + 1 / q = 0 by ring]

private lemma tendsto_convRat_even_atTop {α : ℝ} (hα : Irrational α) :
    Tendsto (fun j : ℕ ↦ α - convRat α (2 * j)) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ ↦ convRat α (2 * j)) atTop (𝓝 α) := by
  have h_diff : Tendsto (fun j : ℕ ↦ α - convRat α (2 * j)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun j : ℕ ↦ 1 / ((α.convergent (2 * j)).den : ℝ) ^ 2)
      (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (convRat_even_lt_self hα (even_two_mul j)))]
      exact (self_sub_convRat_even_lt_one_div_sq hα (even_two_mul j)).le
    · have h2' : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
        tendsto_atTop_mono (fun j ↦ by omega : ∀ j : ℕ, j ≤ 2 * j) tendsto_id
      have ht : Tendsto (fun j : ℕ ↦ ((α.convergent (2 * j)).den : ℝ) ^ 2) atTop atTop := by
        simpa [Function.comp_def, Real.rpow_natCast] using
          (tendsto_den_convergent_rpow_atTop hα two_pos).comp h2'
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp ht
  have hsub := (tendsto_const_nhds (x := α)).sub h_diff
  rw [sub_zero] at hsub
  exact ⟨h_diff, hsub.congr fun j ↦ by ring⟩

private lemma eventually_small_denom_in_convInterval_bound {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 1 < τ)
    (hα : α ∈ diophantineSet γ τ) :
    ∃ M : ℕ, ∀ m ≥ M, Even m → ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
      (p : ℝ) / q ∈ convInterval α m →
        convRat α m - γ / ((α.convergent m).den : ℝ) ^ (τ + 1) <
          (p : ℝ) / q - γ / (q : ℝ) ^ (τ + 1) ∧
        (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) <
          convRat α (m + 2) + γ / ((α.convergent (m + 2)).den : ℝ) ^ (τ + 1) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  have h1 : ∀ᶠ m : ℕ in atTop, γ * (2 : ℝ) ^ τ < ((α.convergent (m + 2)).den : ℝ) ^ (τ - 1) :=
    ((tendsto_den_convergent_rpow_atTop hirr (by linarith : 0 < τ - 1)).comp
      (tendsto_add_atTop_nat 2)).eventually_gt_atTop (γ * (2 : ℝ) ^ τ)
  have h2 : ∀ᶠ m : ℕ in atTop, 4 * γ ≤ ((α.convergent m).den : ℝ) ^ (τ - 1) :=
    (tendsto_den_convergent_rpow_atTop hirr (by linarith : 0 < τ - 1)).eventually_ge_atTop (4 * γ)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨M, fun m hm hev p q hq hcop hmem ↦ ?_⟩
  obtain ⟨hb1, hb2⟩ := hM m hm
  have hqm_lt_q := den_convergent_lt_of_mem_convInterval hirr hev hq hmem
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqm0 := den_convergent_pos_real α m
  have hqm2_0 := den_convergent_pos_real α (m + 2)
  refine ⟨?_, ?_⟩
  · have hrpow_lt : γ / (q : ℝ) ^ (τ + 1) < γ / ((α.convergent m).den : ℝ) ^ (τ + 1) :=
      div_lt_div_of_pos_left hγ (by positivity)
        (Real.rpow_lt_rpow hqm0.le (by exact_mod_cast hqm_lt_q) (by linarith))
    linarith [hmem.1]
  · set qm2 := ((α.convergent (m + 2)).den : ℝ)
    by_cases hhalf : (α.convergent (m + 2)).den ≤ 2 * q
    · have hhalfR : qm2 ≤ 2 * (q : ℝ) := by dsimp only [qm2]; exact_mod_cast hhalf
      have hnum_ge : 1 ≤ ((α.convergent (m + 2)).num : ℝ) * q - qm2 * (p : ℝ) := by
        have hlt_num : p * ((α.convergent (m + 2)).den : ℤ) <
            (α.convergent (m + 2)).num * (q : ℤ) := by
          have := hmem.2
          rw [convRat_def, div_lt_div_iff₀ hq0 hqm2_0] at this
          dsimp only [qm2] at this; exact_mod_cast this
        have hnumZ : (1 : ℤ) ≤ (α.convergent (m + 2)).num * (q : ℤ) -
            p * ((α.convergent (m + 2)).den : ℤ) := by omega
        have hnumR : (1 : ℝ) ≤ ((α.convergent (m + 2)).num : ℝ) * q -
            (p : ℝ) * ((α.convergent (m + 2)).den : ℝ) := by exact_mod_cast hnumZ
        dsimp only [qm2]; linarith
      have hdiff_ge : 1 / ((q : ℝ) * qm2) ≤ convRat α (m + 2) - (p : ℝ) / q := by
        calc 1 / ((q : ℝ) * qm2)
            ≤ (((α.convergent (m + 2)).num : ℝ) * q - qm2 * (p : ℝ)) / ((q : ℝ) * qm2) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
          _ = convRat α (m + 2) - (p : ℝ) / q := by
              rw [convRat_def]; dsimp only [qm2]; field_simp [hq0.ne', hqm2_0.ne']
      have hq_rpow : qm2 ^ τ ≤ (2 : ℝ) ^ τ * (q : ℝ) ^ τ :=
        (Real.rpow_le_rpow hqm2_0.le hhalfR (by linarith)).trans_eq
          (Real.mul_rpow zero_le_two hq0.le)
      have hq_tau1 : (q : ℝ) ^ (τ + 1) = (q : ℝ) ^ τ * (q : ℝ) := by
        rw [Real.rpow_add hq0, Real.rpow_one]
      have hqm2_tau : qm2 ^ τ = qm2 ^ (τ - 1) * qm2 := by
        calc qm2 ^ τ = qm2 ^ ((τ - 1) + 1) := by ring_nf
          _ = qm2 ^ (τ - 1) * qm2 := by rw [Real.rpow_add hqm2_0, Real.rpow_one]
      have hγ_lt : γ / (q : ℝ) ^ (τ + 1) < 1 / ((q : ℝ) * qm2) := by
        rw [hq_tau1, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
        have h2' : (2 : ℝ) ^ τ * (γ * qm2) < (2 : ℝ) ^ τ * (q : ℝ) ^ τ := by
          calc (2 : ℝ) ^ τ * (γ * qm2) = (γ * (2 : ℝ) ^ τ) * qm2 := by ring
            _ < qm2 ^ (τ - 1) * qm2 := mul_lt_mul_of_pos_right hb1 hqm2_0
            _ = qm2 ^ τ := hqm2_tau.symm
            _ ≤ (2 : ℝ) ^ τ * (q : ℝ) ^ τ := hq_rpow
        have := lt_of_mul_lt_mul_left h2' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ τ)
        nlinarith
      have : 0 < γ / qm2 ^ (τ + 1) := by positivity
      linarith
    · rw [not_le] at hhalf
      have hleg := one_div_two_sq_le_sub_of_mem_convInterval hirr hev hq hcop hmem hhalf
      have hconv_err := self_sub_convRat_even_lt_one_div_sq hirr (hev.add (by decide : Even 2))
      have hhalfR : 2 * (q : ℝ) < qm2 := by dsimp only [qm2]; exact_mod_cast hhalf
      have hquarter : 1 / (4 * (q : ℝ) ^ 2) < 1 / (2 * (q : ℝ) ^ 2) - 1 / qm2 ^ 2 := by
        have h1' : 1 / qm2 ^ 2 < 1 / (4 * (q : ℝ) ^ 2) := by
          rw [one_div_lt_one_div (by positivity) (by positivity)]; nlinarith
        have h2' : 1 / (2 * (q : ℝ) ^ 2) - 1 / (4 * (q : ℝ) ^ 2) = 1 / (4 * (q : ℝ) ^ 2) := by
          field_simp [hq0.ne']; ring
        linarith
      have hqm_rpow : ((α.convergent m).den : ℝ) ^ (τ - 1) ≤ (q : ℝ) ^ (τ - 1) :=
        Real.rpow_le_rpow hqm0.le (by exact_mod_cast hqm_lt_q.le) (by linarith)
      have hq_rpow_split : (q : ℝ) ^ (τ + 1) = (q : ℝ) ^ (τ - 1) * (q : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_add hq0]; congr 1; norm_num; ring
      have hγ_le : γ / (q : ℝ) ^ (τ + 1) ≤ 1 / (4 * (q : ℝ) ^ 2) := by
        rw [hq_rpow_split, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have : 0 < γ / qm2 ^ (τ + 1) := by positivity
      linarith

private lemma exists_lt_self_of_lt_convRat_bound {γ τ α B : ℝ} (hγ : 0 < γ) (hτ : 1 < τ)
    (hα : α ∈ diophantineSet γ τ)
    (h1 : ∀ n : ℕ, Even n → γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n)
    (hB : B < α) :
    ∃ C < α, ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
      (p : ℝ) / q < B → (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) ≤ C := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  set δ := (α - B) / 2
  have hδ_pos : 0 < δ := by simp only [δ]; linarith
  obtain ⟨T0, hT0⟩ := ((tendsto_den_convergent_rpow_atTop hirr (by linarith : 0 < τ + 1))
    |>.eventually_ge_atTop (γ / δ)).exists
  let T := (α.convergent T0).den
  have hT : ∀ q : ℕ, T ≤ q → γ / (q : ℝ) ^ (τ + 1) ≤ δ := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by
      have := (α.convergent T0).pos; exact_mod_cast (show 0 < q by omega)
    have hpow_le : ((α.convergent T0).den : ℝ) ^ (τ + 1) ≤ (q : ℝ) ^ (τ + 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq) (by linarith)
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hδ_pos]; exact hT0.trans hpow_le
  let box := (Finset.Ico (1 : ℤ) (T + 1)) ×ˢ (Finset.Icc 1 T)
  let fin_rat := box.filter fun pq ↦ (pq.1 : ℝ) / (pq.2 : ℝ) < α ∧
    Nat.Coprime pq.1.natAbs pq.2
  have hγ_lt_α : γ < α := by
    have h0 := h1 0 Even.zero
    have hfl0 : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hα.1.1],
      by push_cast; linarith [hα.1.2]⟩
    have hden0 : ((α.convergent 0).den : ℝ) = 1 := by simp [Real.convergent_zero]
    rw [convRat_zero, hfl0, Int.cast_zero, hden0, Real.one_rpow, div_one, sub_zero] at h0
    exact h0
  let C := if hne : fin_rat.Nonempty then
    max (max (α - δ) γ) (fin_rat.sup' hne fun pq ↦ (pq.1 : ℝ) / (pq.2 : ℝ) +
      γ / (pq.2 : ℝ) ^ (τ + 1))
  else max (α - δ) γ
  have hC_lt : C < α := by
    simp only [C]; split_ifs with hne
    · refine max_lt (max_lt (by linarith) hγ_lt_α) ((Finset.sup'_lt_iff _).mpr fun pq hpq ↦ ?_)
      have hmem := (Finset.mem_filter.mp hpq).2
      have hq : 1 ≤ pq.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hpq).1).2).1
      exact rat_add_rpow_lt_self_of_lt hγ hτ hα h1 hq hmem.2 hmem.1
    · exact max_lt (by linarith) hγ_lt_α
  refine ⟨C, hC_lt, fun p q hq hcop hltB ↦ ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hqT : T ≤ q
  · have hle1 : (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) ≤ α - δ := by
      have := hT q hqT; simp only [δ] at this ⊢; linarith
    simp only [C]; split_ifs
    · exact le_max_of_le_left (le_max_of_le_left hle1)
    · exact le_max_of_le_left hle1
  · rw [not_le] at hqT
    by_cases hp_pos : 1 ≤ p
    · have hp_lt_T1 : p < (T : ℤ) + 1 := by
        have : p < (q : ℤ) := Int.cast_lt.mp ((div_lt_one hq0).mp ((hltB.trans hB).trans hα.1.2))
        omega
      have hpq_mem : (p, q) ∈ fin_rat := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hp_pos, hp_lt_T1⟩,
          Finset.mem_Icc.mpr ⟨hq, hqT.le⟩⟩, hltB.trans hB, hcop⟩
      simp only [C]; split_ifs with hne_empty
      · exact le_max_of_le_right (Finset.le_sup'
          (fun pq : ℤ × ℕ ↦ (pq.1 : ℝ) / (pq.2 : ℝ) + γ / (pq.2 : ℝ) ^ (τ + 1)) hpq_mem)
      · exact absurd ⟨(p, q), hpq_mem⟩ hne_empty
    · have hp_le0 : (p : ℝ) ≤ 0 := by exact_mod_cast (show p ≤ 0 by omega)
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hle_γ : (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) ≤ γ := by
        have : (p : ℝ) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp_le0 hq0.le
        have : γ / (q : ℝ) ^ (τ + 1) ≤ γ :=
          div_le_self hγ.le (Real.one_le_rpow hq1 (by linarith))
        linarith
      simp only [C]; split_ifs
      · exact le_max_of_le_left (le_max_of_le_right hle_γ)
      · exact le_max_of_le_right hle_γ

/-! ### Lemma 1 -/

/-- **Lemma 1**: Suppose $\gamma > 0$, $\tau > 1$, $\alpha \in D_{\gamma,\tau}$,
$A_n \neq \emptyset$ for all even $n > N$, and $\alpha - p_n/q_n > \gamma/q_n^{\tau+1}$ for all
even $n$. Then for all sufficiently large even $n$, every reduced rational $p/q \notin I_n$
satisfies $p/q \pm \gamma/q^{\tau+1} \notin A_n$. -/
theorem lemma1_non_intersect_A {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 1 < τ)
    (hα : α ∈ diophantineSet γ τ)
    (hA : ∃ N : ℕ, ∀ n > N, Even n →
      convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
        convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1))
    (h1 : ∀ n : ℕ, Even n →
      γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n) :
    ∃ N₁ : ℕ, ∀ n > N₁, Even n → ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
      (p : ℝ) / q ∉ convInterval α n →
        (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) ∉ innerConvInterval α γ τ n ∧
          (p : ℝ) / q - γ / (q : ℝ) ^ (τ + 1) ∉ innerConvInterval α γ τ n := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  obtain ⟨N, hN⟩ := hA
  obtain ⟨M, hM⟩ := eventually_small_denom_in_convInterval_bound hγ hτ hα
  let K := 2 * max N M
  have hK_ev : Even K := even_two_mul _
  let S_even := (Finset.range (K + 1)).filter Even
  have hS_ne : S_even.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Even.zero⟩⟩
  let C_even := S_even.sup' hS_ne fun k ↦ convRat α k + γ / ((α.convergent k).den : ℝ) ^ (τ + 1)
  have hC_even_lt : C_even < α := (Finset.sup'_lt_iff _).mpr fun k hk ↦ by
    linarith [h1 k (Finset.mem_filter.mp hk).2]
  obtain ⟨C_box, hC_box_lt, hC_box⟩ :=
    exists_lt_self_of_lt_convRat_bound hγ hτ hα h1
      (convRat_even_lt_self hirr (hK_ev.add (by decide : Even 2)))
  let C_tot := max C_even C_box
  have hC_tot_lt : C_tot < α := max_lt hC_even_lt hC_box_lt
  have hconv_tendsto : Tendsto (fun n : ℕ ↦
      convRat α (2 * n) - γ / ((α.convergent (2 * n)).den : ℝ) ^ (τ + 1)) atTop (𝓝 α) := by
    have h_err : Tendsto (fun n : ℕ ↦
        α - convRat α (2 * n) + γ / ((α.convergent (2 * n)).den : ℝ) ^ (τ + 1)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (g := fun k : ℕ ↦ 2 / ((α.convergent (2 * k)).den : ℝ) ^ 2)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_pos (by
          have := sub_pos.mpr (convRat_even_lt_self hirr (even_two_mul k))
          have := den_convergent_pos_real α (2 * k); positivity)]
        have hpow : ((α.convergent (2 * k)).den : ℝ) ^ 2 ≤
            ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (one_le_den_convergent_real α _)
            (by norm_num; linarith)
        have hdiv : γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) ≤
            1 / ((α.convergent (2 * k)).den : ℝ) ^ 2 := by
          have := gamma_lt_half_of_mem_diophantineSet hα
          calc γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1)
              ≤ 1 / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ ≤ 1 / ((α.convergent (2 * k)).den : ℝ) ^ 2 :=
                one_div_le_one_div_of_le (by positivity) hpow
        have := self_sub_convRat_even_lt_one_div_sq hirr (even_two_mul k)
        calc α - convRat α (2 * k) + γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1)
            ≤ 1 / ((α.convergent (2 * k)).den : ℝ) ^ 2 +
                1 / ((α.convergent (2 * k)).den : ℝ) ^ 2 := by linarith
          _ = 2 / ((α.convergent (2 * k)).den : ℝ) ^ 2 := by ring
      · have h2' : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
          tendsto_atTop_mono (fun k ↦ by omega : ∀ k : ℕ, k ≤ 2 * k) tendsto_id
        have ht : Tendsto (fun k : ℕ ↦ ((α.convergent (2 * k)).den : ℝ) ^ 2) atTop atTop := by
          simpa [Function.comp_def, Real.rpow_natCast] using
            (tendsto_den_convergent_rpow_atTop hirr two_pos).comp h2'
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul (2 : ℝ)
    have hsub := (tendsto_const_nhds (x := α)).sub h_err
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by ring
  obtain ⟨L_idx, hL_idx⟩ := (hconv_tendsto.eventually (Ioi_mem_nhds hC_tot_lt)).exists
  refine ⟨max K (2 * L_idx), fun n hn hev p q hq hcop hnot_mem ↦ ?_⟩
  have hC_lt_n : C_tot < convRat α n - γ / ((α.convergent n).den : ℝ) ^ (τ + 1) := by
    have hmono := monotoneOn_convRat_even hirr (even_two_mul L_idx) hev (by omega)
    have hden_le : ((α.convergent (2 * L_idx)).den : ℝ) ^ (τ + 1) ≤
        ((α.convergent n).den : ℝ) ^ (τ + 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Real.monotone_den_convergent α (by omega)) (by linarith)
    have hdiv_le : γ / ((α.convergent n).den : ℝ) ^ (τ + 1) ≤
        γ / ((α.convergent (2 * L_idx)).den : ℝ) ^ (τ + 1) :=
      div_le_div_of_nonneg_left hγ.le (by positivity) hden_le
    linarith
  have hCe_lt_n : C_even < convRat α n - γ / ((α.convergent n).den : ℝ) ^ (τ + 1) :=
    (le_max_left _ _).trans_lt hC_lt_n
  have hCb_lt_n : C_box < convRat α n - γ / ((α.convergent n).den : ℝ) ^ (τ + 1) :=
    (le_max_right _ _).trans_lt hC_lt_n
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hγ_pos : 0 < γ / (q : ℝ) ^ (τ + 1) := by positivity
  have hqn_pos := den_convergent_pos_real α n
  have hqn2_pos := den_convergent_pos_real α (n + 2)
  have hγ_qn_pos : 0 < γ / ((α.convergent n).den : ℝ) ^ (τ + 1) := by positivity
  have hγ_qn2_pos : 0 < γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) := by positivity
  have h_out_left : ∀ {y r : ℝ}, 0 < r →
      y + r ≤ convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) →
      y + r ∉ innerConvInterval α γ τ n ∧ y - r ∉ innerConvInterval α γ τ n := by
    intro y r hr hle; simp only [mem_innerConvInterval, not_and_or, not_lt]
    exact ⟨Or.inl hle, Or.inl (by linarith)⟩
  have h_out_right : ∀ {y r : ℝ}, 0 < r →
      convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) ≤ y - r →
      y + r ∉ innerConvInterval α γ τ n ∧ y - r ∉ innerConvInterval α γ τ n := by
    intro y r hr hle; simp only [mem_innerConvInterval, not_and_or, not_lt]
    exact ⟨Or.inr (by linarith), Or.inr hle⟩
  rcases lt_trichotomy ((p : ℝ) / q) α with hlt_α | heq_α | hgt_α
  · by_cases h_eq_conv : ∃ m : ℕ, Even m ∧ (p : ℝ) / q = convRat α m
    · obtain ⟨m, hm_ev, hm_eq⟩ := h_eq_conv
      obtain ⟨_, hq_eq⟩ := eq_convergent_of_convRat_eq hq hcop hm_eq
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · by_cases hmK : m ≤ K
        · have hm_mem : m ∈ S_even :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_ev⟩
          have hle_Ce : (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) ≤ C_even := by
            rw [hm_eq, hq_eq]
            exact Finset.le_sup'
              (fun k ↦ convRat α k + γ / ((α.convergent k).den : ℝ) ^ (τ + 1)) hm_mem
          exact h_out_left hγ_pos (by linarith)
        · have hgap_m := hN m (by omega) hm_ev
          have hconv_le := monotoneOn_convRat_even hirr (hm_ev.add (by decide : Even 2)) hev
            (by obtain ⟨a, rfl⟩ := hm_ev; obtain ⟨b, rfl⟩ := hev; omega)
          have : 0 < γ / ((α.convergent (m + 2)).den : ℝ) ^ (τ + 1) := by positivity
          exact h_out_left hγ_pos (by rw [hm_eq, hq_eq]; linarith)
      · exact h_out_left hγ_pos (by rw [hm_eq, hq_eq])
      · have hn2_le_m : n + 2 ≤ m := by obtain ⟨a, rfl⟩ := hm_ev; obtain ⟨b, rfl⟩ := hev; omega
        rcases eq_or_lt_of_le hn2_le_m with rfl | hlt
        · exact h_out_right hγ_pos (by rw [hm_eq, hq_eq])
        · have ⟨a, ha⟩ := hm_ev; have ⟨b, hb⟩ := hev
          obtain ⟨d, rfl, hd_ev, hnd⟩ : ∃ d : ℕ, m = d + 2 ∧ Even d ∧ n + 2 ≤ d :=
            ⟨2 * (a - 1), by omega, even_two_mul _, by omega⟩
          have hgap_d := hN d (by omega) hd_ev
          have hconv_le := monotoneOn_convRat_even hirr (hev.add (by decide : Even 2)) hd_ev hnd
          have : 0 < γ / ((α.convergent d).den : ℝ) ^ (τ + 1) := by positivity
          exact h_out_right hγ_pos (by rw [hm_eq, hq_eq]; linarith)
    · push Not at h_eq_conv
      by_cases hlt_0 : (p : ℝ) / q < convRat α 0
      · have h_lt0 := rpow_div_lt_neg_convRat_zero hγ hτ hα hq hlt_0
        have h0_le_n := monotoneOn_convRat_even hirr Even.zero hev (Nat.zero_le n)
        exact h_out_left hγ_pos (by linarith)
      · have hgt_0 : convRat α 0 < (p : ℝ) / q :=
          (not_lt.mp hlt_0).lt_of_ne' (h_eq_conv 0 Even.zero)
        obtain ⟨m, hm_ev, hm_mem⟩ := exists_even_convInterval_of_lt hirr hgt_0 hlt_α h_eq_conv
        have hmn_ne : m ≠ n := fun hmn ↦ hnot_mem (hmn ▸ hm_mem)
        by_cases hmK : m ≤ K
        · have hm2_le := monotoneOn_convRat_even hirr
            (hm_ev.add (by decide : Even 2)) (hK_ev.add (by decide : Even 2)) (by omega)
          have hle_Cb := hC_box p q hq hcop (hm_mem.2.trans_le hm2_le)
          exact h_out_left hγ_pos (by linarith)
        · obtain ⟨hleft, hright⟩ := hM m (by omega) hm_ev p q hq hcop hm_mem
          rcases lt_trichotomy m n with hmn | rfl | hnm
          · have hm2_le_n : m + 2 ≤ n := by obtain ⟨a, rfl⟩ := hm_ev; obtain ⟨b, rfl⟩ := hev; omega
            rcases eq_or_lt_of_le hm2_le_n with rfl | hlt'
            · exact h_out_left hγ_pos (by linarith)
            · have hgap_m2 := hN (m + 2) (by omega) (hm_ev.add (by decide : Even 2))
              have hconv_le := monotoneOn_convRat_even hirr
                ((hm_ev.add (by decide : Even 2)).add (by decide : Even 2)) hev
                (by obtain ⟨a, rfl⟩ := hm_ev; obtain ⟨b, rfl⟩ := hev; omega)
              have : 0 < γ / ((α.convergent (m + 2 + 2)).den : ℝ) ^ (τ + 1) := by positivity
              exact h_out_left hγ_pos (by linarith)
          · exact absurd rfl hmn_ne
          · have hn2_le_m : n + 2 ≤ m := by obtain ⟨a, rfl⟩ := hm_ev; obtain ⟨b, rfl⟩ := hev; omega
            rcases eq_or_lt_of_le hn2_le_m with rfl | hlt'
            · exact h_out_right hγ_pos (by linarith)
            · have hgap_n2 := hN (n + 2) (by omega) (hev.add (by decide : Even 2))
              have hconv_le := monotoneOn_convRat_even hirr
                ((hev.add (by decide : Even 2)).add (by decide : Even 2)) hm_ev
                (by obtain ⟨a, rfl⟩ := hm_ev; obtain ⟨b, rfl⟩ := hev; omega)
              have hden_nat : (α.convergent (n + 2 + 2)).den ≤ (α.convergent m).den :=
                Real.monotone_den_convergent α
                  (by obtain ⟨a, rfl⟩ := hm_ev; obtain ⟨b, rfl⟩ := hev; omega)
              have hden_le : ((α.convergent (n + 2 + 2)).den : ℝ) ^ (τ + 1) ≤
                  ((α.convergent m).den : ℝ) ^ (τ + 1) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hden_nat) (by linarith)
              have hdiv_le : γ / ((α.convergent m).den : ℝ) ^ (τ + 1) ≤
                  γ / ((α.convergent (n + 2 + 2)).den : ℝ) ^ (τ + 1) :=
                div_le_div_of_nonneg_left hγ.le (by positivity) hden_le
              exact h_out_right hγ_pos (by linarith)
  · exact absurd (by push_cast; exact heq_α.symm) (hirr.ne_rat ((p : ℚ) / (q : ℚ)))
  · have hbound := rpow_div_lt_of_mem_diophantineSet_of_gt hα hq hgt_α
    have h1_n2 := h1 (n + 2) (hev.add (by decide : Even 2))
    exact h_out_right hγ_pos (by linarith)

/-! ### Lemma 2 -/

/-- **Lemma 2**: Let $\gamma > 0$, $\tau > 3$, and $\alpha \in D_{\gamma,\tau}$.
For all sufficiently large even $n$, every reduced rational $p/q \in I_n$ with $q < q_{n+2}$
satisfies
$p/q + \gamma/q^{\tau+1} < p_{n+2}/q_{n+2} - \gamma/q_{n+2}^{\tau+1} - 2\gamma/q_{n+2}^{\tau-1}$. -/
theorem lemma2_small_denom_bound {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 3 < τ)
    (hα : α ∈ diophantineSet γ τ) :
    ∃ N₁ : ℕ, ∀ n > N₁, Even n → ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
      (p : ℝ) / q ∈ convInterval α n → q < (α.convergent (n + 2)).den →
        (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) <
          convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
            2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  have h1 : ∀ᶠ n : ℕ in atTop,
      2 * (γ * (2 : ℝ) ^ (τ + 1) + γ) < ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1) :=
    ((tendsto_den_convergent_rpow_atTop hirr (by linarith : 0 < τ - 1)).comp
      (tendsto_add_atTop_nat 2)).eventually_gt_atTop _
  have h2 : ∀ᶠ n : ℕ in atTop, 4 * γ < ((α.convergent (n + 2)).den : ℝ) ^ (τ - 3) :=
    ((tendsto_den_convergent_rpow_atTop hirr (by linarith : 0 < τ - 3)).comp
      (tendsto_add_atTop_nat 2)).eventually_gt_atTop _
  have h3 : ∀ᶠ n : ℕ in atTop, 12 * γ ≤ ((α.convergent n).den : ℝ) ^ (τ - 1) :=
    (tendsto_den_convergent_rpow_atTop hirr (by linarith : 0 < τ - 1)).eventually_ge_atTop _
  have h4 : ∀ᶠ n : ℕ in atTop, 12 * γ ≤ ((α.convergent n).den : ℝ) ^ (τ - 3) :=
    (tendsto_den_convergent_rpow_atTop hirr (by linarith : 0 < τ - 3)).eventually_ge_atTop _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨N₁, fun n hn hev p q hq hcop hmem hq_lt ↦ ?_⟩
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hN₁ n hn.le
  have hqn_lt_q := den_convergent_lt_of_mem_convInterval hirr hev hq hmem
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqn0 := den_convergent_pos_real α n
  set qn2 := ((α.convergent (n + 2)).den : ℝ)
  have hqn2_0 : 0 < qn2 := den_convergent_pos_real α (n + 2)
  have hq_lt_qn2 : (q : ℝ) < qn2 := by dsimp only [qn2]; exact_mod_cast hq_lt
  by_cases hhalf : (α.convergent (n + 2)).den ≤ 2 * q
  · have hhalfR : qn2 ≤ 2 * (q : ℝ) := by dsimp only [qn2]; exact_mod_cast hhalf
    have hnum_ge : 1 ≤ ((α.convergent (n + 2)).num : ℝ) * q - qn2 * (p : ℝ) := by
      have hlt_num : p * ((α.convergent (n + 2)).den : ℤ) <
          (α.convergent (n + 2)).num * (q : ℤ) := by
        have := hmem.2
        rw [convRat_def, div_lt_div_iff₀ hq0 hqn2_0] at this
        dsimp only [qn2] at this; exact_mod_cast this
      have hnumZ : (1 : ℤ) ≤ (α.convergent (n + 2)).num * (q : ℤ) -
          p * ((α.convergent (n + 2)).den : ℤ) := by omega
      have hnumR : (1 : ℝ) ≤ ((α.convergent (n + 2)).num : ℝ) * q -
          (p : ℝ) * ((α.convergent (n + 2)).den : ℝ) := by exact_mod_cast hnumZ
      dsimp only [qn2]; linarith
    have hdiff_ge : 1 / qn2 ^ 2 ≤ convRat α (n + 2) - (p : ℝ) / q := by
      calc 1 / qn2 ^ 2 ≤ 1 / ((q : ℝ) * qn2) := by
            rw [sq, one_div_le_one_div (by positivity) (by positivity)]; nlinarith
        _ ≤ (((α.convergent (n + 2)).num : ℝ) * q - qn2 * (p : ℝ)) / ((q : ℝ) * qn2) :=
            div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ = convRat α (n + 2) - (p : ℝ) / q := by
            rw [convRat_def]; dsimp only [qn2]; field_simp [hq0.ne', hqn2_0.ne']
    have hq_rpow : qn2 ^ (τ + 1) ≤ (2 : ℝ) ^ (τ + 1) * (q : ℝ) ^ (τ + 1) :=
      (Real.rpow_le_rpow hqn2_0.le hhalfR (by linarith)).trans_eq (Real.mul_rpow zero_le_two hq0.le)
    have hγ_q_le : γ / (q : ℝ) ^ (τ + 1) ≤ γ * (2 : ℝ) ^ (τ + 1) / qn2 ^ (τ + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hqn2_split1 : qn2 ^ (τ + 1) = qn2 ^ (τ - 1) * qn2 ^ 2 := by
      rw [← Real.rpow_natCast qn2 2, ← Real.rpow_add hqn2_0]; congr 1; norm_num; ring
    have hqn2_split2 : qn2 ^ (τ - 1) = qn2 ^ (τ - 3) * qn2 ^ 2 := by
      rw [← Real.rpow_natCast qn2 2, ← Real.rpow_add hqn2_0]; congr 1; norm_num; ring
    have hsum1 : γ * (2 : ℝ) ^ (τ + 1) / qn2 ^ (τ + 1) + γ / qn2 ^ (τ + 1) < 1 / (2 * qn2 ^ 2) := by
      rw [← add_div, hqn2_split1, div_lt_div_iff₀ (by positivity) (by positivity)]
      have := mul_lt_mul_of_pos_right hb1 (by positivity : 0 < qn2 ^ 2); linarith
    have hsum2 : 2 * γ / qn2 ^ (τ - 1) < 1 / (2 * qn2 ^ 2) := by
      rw [hqn2_split2, div_lt_div_iff₀ (by positivity) (by positivity)]
      have := mul_lt_mul_of_pos_right hb2 (by positivity : 0 < qn2 ^ 2); linarith
    have hhalf_sq : 1 / (2 * qn2 ^ 2) + 1 / (2 * qn2 ^ 2) = 1 / qn2 ^ 2 := by ring
    linarith
  · rw [not_le] at hhalf
    have hleg := one_div_two_sq_le_sub_of_mem_convInterval hirr hev hq hcop hmem hhalf
    have hconv_err := self_sub_convRat_even_lt_one_div_sq hirr (hev.add (by decide : Even 2))
    have hhalfR : 2 * (q : ℝ) < qn2 := by dsimp only [qn2]; exact_mod_cast hhalf
    have hquarter : 1 / (4 * (q : ℝ) ^ 2) < 1 / (2 * (q : ℝ) ^ 2) - 1 / qn2 ^ 2 := by
      have h1' : 1 / qn2 ^ 2 < 1 / (4 * (q : ℝ) ^ 2) := by
        rw [one_div_lt_one_div (by positivity) (by positivity)]; nlinarith
      have h2' : 1 / (2 * (q : ℝ) ^ 2) - 1 / (4 * (q : ℝ) ^ 2) = 1 / (4 * (q : ℝ) ^ 2) := by
        field_simp [hq0.ne']; ring
      linarith
    have hqn_le_q : ((α.convergent n).den : ℝ) ≤ q := by exact_mod_cast hqn_lt_q.le
    have hq_rpow1 : ((α.convergent n).den : ℝ) ^ (τ - 1) ≤ (q : ℝ) ^ (τ - 1) :=
      Real.rpow_le_rpow hqn0.le hqn_le_q (by linarith)
    have hq_rpow2 : ((α.convergent n).den : ℝ) ^ (τ - 3) ≤ qn2 ^ (τ - 3) :=
      Real.rpow_le_rpow hqn0.le (hqn_le_q.trans hq_lt_qn2.le) (by linarith)
    have hq_split : (q : ℝ) ^ (τ + 1) = (q : ℝ) ^ (τ - 1) * (q : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_add hq0]; congr 1; norm_num; ring
    have hqn2_split : qn2 ^ (τ - 1) = qn2 ^ (τ - 3) * qn2 ^ 2 := by
      rw [← Real.rpow_natCast qn2 2, ← Real.rpow_add hqn2_0]; congr 1; norm_num; ring
    have hb_q : γ / (q : ℝ) ^ (τ + 1) ≤ 1 / (12 * (q : ℝ) ^ 2) := by
      rw [hq_split, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right (hb3.trans hq_rpow1) (by positivity : 0 ≤ (q : ℝ) ^ 2)
      linarith
    have hb_qn2 : γ / qn2 ^ (τ + 1) ≤ 1 / (12 * (q : ℝ) ^ 2) :=
      (div_le_div_of_nonneg_left hγ.le (by positivity)
        (Real.rpow_le_rpow hq0.le hq_lt_qn2.le (by linarith))).trans hb_q
    have hb_tail : 2 * γ / qn2 ^ (τ - 1) ≤ 1 / (12 * (q : ℝ) ^ 2) := by
      rw [hqn2_split, div_le_div_iff₀ (by positivity) (by positivity)]
      have h12 := mul_le_mul_of_nonneg_right (hb4.trans hq_rpow2) (by positivity : 0 ≤ qn2 ^ 2)
      have h4q : 12 * γ * (4 * (q : ℝ) ^ 2) ≤ 12 * γ * qn2 ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have : 0 ≤ γ * (q : ℝ) ^ 2 := by positivity
      linarith
    have htwelfth : 1 / (12 * (q : ℝ) ^ 2) + 1 / (12 * (q : ℝ) ^ 2) + 1 / (12 * (q : ℝ) ^ 2) =
        1 / (4 * (q : ℝ) ^ 2) := by ring
    linarith

/-! ### Lemma 3 -/

private lemma rpow_neg_succ_le_sub_of_two_le {x s : ℝ} (hx : 2 ≤ x) (hs : 0 < s) :
    1 / x ^ (s + 1) ≤ (1 / s) * (1 / (x - 1) ^ s - 1 / x ^ s) := by
  have hx1_pos : 0 < x - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Icc (x - 1) x) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hx1_pos.trans_le ht.1).ne'
  have hderiv : ∀ t ∈ Ioo (x - 1) x,
      HasDerivAt (fun u : ℝ ↦ u ^ (-s)) (-s * t ^ (-s - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hx1_pos.trans ht.1).ne')
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-s))
    (fun t : ℝ ↦ -s * t ^ (-s - 1)) (by linarith) hcont hderiv
  rw [show x - (x - 1) = 1 by ring, div_one] at hsl
  have hc_pos : 0 < c := hx1_pos.trans hc.1
  have hrpow_le : x ^ (-s - 1) ≤ c ^ (-s - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  have hdiff_eq : 1 / (x - 1) ^ s - 1 / x ^ s = s * c ^ (-s - 1) := by
    rw [one_div, one_div, ← Real.rpow_neg hx1_pos.le, ← Real.rpow_neg hx_pos.le]; linarith
  rw [hdiff_eq, show 1 / s * (s * c ^ (-s - 1)) = c ^ (-s - 1) by field_simp [hs.ne']]
  rw [one_div, ← Real.rpow_neg hx_pos.le, show -(s + 1) = -s - 1 by ring]
  exact hrpow_le

private lemma sum_one_div_rpow_le_of_two_le {q₀ : ℕ} (hq₀ : 2 ≤ q₀) {τ : ℝ} (hτ : 1 < τ)
    (S : Finset ℕ) (hS : ∀ q ∈ S, q₀ ≤ q) :
    ∑ q ∈ S, 1 / (q : ℝ) ^ τ ≤ (2 : ℝ) ^ (τ - 1) / ((τ - 1) * (q₀ : ℝ) ^ (τ - 1)) := by
  have hs : 0 < τ - 1 := by linarith
  let q₁ := q₀ - 1
  have hq₁_cast : (q₁ : ℝ) = (q₀ : ℝ) - 1 := by
    simp only [q₁, Nat.cast_sub (by omega : 1 ≤ q₀), Nat.cast_one]
  have hbdK : ∀ K : ℕ, ∑ k ∈ Finset.range K, 1 / ((q₁ + k + 1 : ℕ) : ℝ) ^ τ ≤
      (1 / (τ - 1)) * (1 / (q₁ : ℝ) ^ (τ - 1) -
        1 / ((q₁ + K : ℕ) : ℝ) ^ (τ - 1)) := by
    intro K
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, sub_self, mul_zero, le_rfl]
    | succ m ihm =>
      rw [Finset.sum_range_succ]
      have hm_ge : (2 : ℝ) ≤ ((q₁ + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ q₁ + m + 1 by omega)
      have hst := rpow_neg_succ_le_sub_of_two_le hm_ge hs
      have heq : ((q₁ + m + 1 : ℕ) : ℝ) - 1 = ((q₁ + m : ℕ) : ℝ) := by push_cast; ring
      have h_assoc : ((q₁ + (m + 1) : ℕ) : ℝ) = ((q₁ + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show q₁ + (m + 1) = q₁ + m + 1 by omega)
      rw [sub_add_cancel, heq] at hst; rw [h_assoc]
      linarith [show (1 / (τ - 1)) * (1 / (q₁ : ℝ) ^ (τ - 1) - 1 / ((q₁ + m : ℕ) : ℝ) ^ (τ - 1)) +
        (1 / (τ - 1)) * (1 / ((q₁ + m : ℕ) : ℝ) ^ (τ - 1) - 1 / ((q₁ + m + 1 : ℕ) : ℝ) ^ (τ - 1)) =
        (1 / (τ - 1)) * (1 / (q₁ : ℝ) ^ (τ - 1) - 1 / ((q₁ + m + 1 : ℕ) : ℝ) ^ (τ - 1)) by ring]
  let M := S.sup id + 1
  have hsub_img : S ⊆ (Finset.range M).image (fun k ↦ q₁ + k + 1) := by
    intro q hq
    refine Finset.mem_image.mpr ⟨q - q₀, Finset.mem_range.mpr ?_, ?_⟩
    · have hle : q ≤ S.sup id := Finset.le_sup (f := id) hq; omega
    · have := hS q hq; dsimp only [q₁]; omega
  have hsum_le : ∑ q ∈ S, 1 / (q : ℝ) ^ τ ≤ (1 / (τ - 1)) * (1 / ((q₀ : ℝ) - 1) ^ (τ - 1)) := by
    calc ∑ q ∈ S, 1 / (q : ℝ) ^ τ
        ≤ ∑ q ∈ (Finset.range M).image (fun k ↦ q₁ + k + 1), 1 / (q : ℝ) ^ τ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity
      _ = ∑ k ∈ Finset.range M, 1 / ((q₁ + k + 1 : ℕ) : ℝ) ^ τ :=
          Finset.sum_image fun a _ b _ hab ↦ by omega
      _ ≤ (1 / (τ - 1)) * (1 / (q₁ : ℝ) ^ (τ - 1) - 1 / ((q₁ + M : ℕ) : ℝ) ^ (τ - 1)) := hbdK M
      _ ≤ (1 / (τ - 1)) * (1 / ((q₀ : ℝ) - 1) ^ (τ - 1)) := by
          have : 0 ≤ (1 / (τ - 1)) * (1 / ((q₁ + M : ℕ) : ℝ) ^ (τ - 1)) := by positivity
          rw [hq₁_cast]; linarith
  have hq₀R : (2 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have := Real.rpow_le_rpow (x := (q₀ : ℝ) / 2) (y := (q₀ : ℝ) - 1) (z := τ - 1)
    (by positivity) (by linarith) hs.le
  calc ∑ q ∈ S, 1 / (q : ℝ) ^ τ
      ≤ (1 / (τ - 1)) * (1 / ((q₀ : ℝ) - 1) ^ (τ - 1)) := hsum_le
    _ ≤ (1 / (τ - 1)) * (1 / ((q₀ : ℝ) / 2) ^ (τ - 1)) := by gcongr
    _ = (2 : ℝ) ^ (τ - 1) / ((τ - 1) * (q₀ : ℝ) ^ (τ - 1)) := by
        rw [Real.div_rpow (by positivity) zero_le_two]; field_simp [hs.ne']

/-- **Lemma 3**: Let $\gamma > 0$, $\tau > 3$, and $\alpha \in D_{\gamma,\tau}$.
For all sufficiently large even $n$, the union of
$(p/q - \gamma/q^{\tau+1}, p/q + \gamma/q^{\tau+1})$ over $p/q \in I_n$ with $q \ge q_{n+2}$
has Lebesgue measure strictly less than $2\gamma / q_{n+2}^{\tau-1}$. -/
theorem lemma3_large_denom_measure {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 3 < τ)
    (hα : α ∈ diophantineSet γ τ) :
    ∃ N : ℕ, ∀ n > N, Even n →
      MeasureTheory.volume
        (⋃ (q : ℕ) (_ : (α.convergent (n + 2)).den ≤ q) (p : ℤ)
          (_ : (p : ℝ) / q ∈ convInterval α n),
          Ioo ((p : ℝ) / q - γ / (q : ℝ) ^ (τ + 1))
            ((p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1))) <
        ENNReal.ofReal (2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  have hs : 0 < τ - 1 := by linarith
  have h1 : ∀ᶠ n : ℕ in atTop,
      2 * (2 : ℝ) ^ (τ - 1) < (τ - 1) * ((α.convergent n).den : ℝ) ^ 2 := by
    have ht := (tendsto_den_convergent_rpow_atTop hirr two_pos).const_mul_atTop hs
    simpa [Real.rpow_natCast] using ht.eventually_gt_atTop (2 * (2 : ℝ) ^ (τ - 1))
  have h2 : ∀ᶠ n : ℕ in atTop,
      2 * (2 : ℝ) ^ (τ - 1) < (τ - 1) * ((α.convergent (n + 2)).den : ℝ) := by
    have ht := ((tendsto_den_convergent_rpow_atTop hirr zero_lt_one).comp
      (tendsto_add_atTop_nat 2)).const_mul_atTop hs
    simpa [Real.rpow_one] using ht.eventually_gt_atTop (2 * (2 : ℝ) ^ (τ - 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨N, fun n hn hev ↦ ?_⟩
  obtain ⟨hb1, hb2⟩ := hN n hn.le
  set qm2_nat := (α.convergent (n + 2)).den
  have hqm2_ge2 : 2 ≤ qm2_nat := by
    have h0 : 1 ≤ (α.convergent 0).den := (α.convergent 0).pos
    have h2' : (α.convergent 0).den < (α.convergent 2).den := den_convergent_lt_succ_succ hirr 0
    have hle' : (α.convergent 2).den ≤ qm2_nat := Real.monotone_den_convergent α (by omega)
    omega
  set qm2 := (qm2_nat : ℝ)
  have hqm2_pos : 0 < qm2 := by dsimp only [qm2]; exact_mod_cast (show 0 < qm2_nat by omega)
  set L := convRat α (n + 2) - convRat α n
  have hL_pos : 0 < L := sub_pos.mpr (convRat_even_lt_even_succ_succ hirr hev)
  have hL_lt : L < 1 / ((α.convergent n).den : ℝ) ^ 2 := by
    have := self_sub_convRat_even_lt_one_div_sq hirr hev
    have := convRat_even_lt_self hirr (hev.add (by decide : Even 2))
    linarith
  have h_rewrite :
      (⋃ (q : ℕ) (_ : qm2_nat ≤ q) (p : ℤ) (_ : (p : ℝ) / q ∈ convInterval α n),
        Ioo ((p : ℝ) / q - γ / (q : ℝ) ^ (τ + 1)) ((p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1))) =
      ⋃ (q : {q : ℕ // qm2_nat ≤ q}) (p : ℤ) (_ : (p : ℝ) / q.1 ∈ convInterval α n),
        Ioo ((p : ℝ) / q.1 - γ / (q.1 : ℝ) ^ (τ + 1))
          ((p : ℝ) / q.1 + γ / (q.1 : ℝ) ^ (τ + 1)) := by
    ext x; simp only [mem_iUnion, Subtype.exists, exists_prop]
  rw [h_rewrite]
  have h_per_q : ∀ q : {q : ℕ // qm2_nat ≤ q},
      MeasureTheory.volume (⋃ (p : ℤ) (_ : (p : ℝ) / q.1 ∈ convInterval α n),
        Ioo ((p : ℝ) / q.1 - γ / (q.1 : ℝ) ^ (τ + 1))
          ((p : ℝ) / q.1 + γ / (q.1 : ℝ) ^ (τ + 1))) ≤
      ENNReal.ofReal (2 * γ * (L + 1 / qm2)) * ENNReal.ofReal (1 / (q.1 : ℝ) ^ τ) := by
    intro q
    have hq_pos : (0 : ℝ) < q.1 := by
      have : 0 < q.1 := by have := q.2; omega
      exact_mod_cast this
    let a := (q.1 : ℝ) * convRat α n
    let b := (q.1 : ℝ) * convRat α (n + 2)
    let Pset := Finset.Ioc ⌊a⌋ ⌊b⌋
    have hsub_P : (⋃ (p : ℤ) (_ : (p : ℝ) / q.1 ∈ convInterval α n),
        Ioo ((p : ℝ) / q.1 - γ / (q.1 : ℝ) ^ (τ + 1))
          ((p : ℝ) / q.1 + γ / (q.1 : ℝ) ^ (τ + 1))) ⊆
        ⋃ p ∈ Pset, Ioo ((p : ℝ) / q.1 - γ / (q.1 : ℝ) ^ (τ + 1))
          ((p : ℝ) / q.1 + γ / (q.1 : ℝ) ^ (τ + 1)) := by
      intro x hx; simp only [mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨p, hp_mem, hx_int⟩ := hx
      refine ⟨p, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hx_int⟩
      · by_contra hle; rw [not_lt] at hle
        have hp_le_a : (p : ℝ) ≤ a := (Int.cast_le.mpr hle).trans (Int.floor_le a)
        have h1' := hp_mem.1; rw [lt_div_iff₀ hq_pos] at h1'; linarith
      · refine Int.le_floor.mpr ?_
        have h2' := hp_mem.2; rw [div_lt_iff₀ hq_pos] at h2'; dsimp only [b]; linarith
    have hcard_le : (Pset.card : ℝ) ≤ (q.1 : ℝ) * (L + 1 / qm2) := by
      have hab : a ≤ b := by dsimp only [a, b]; nlinarith
      have hcard_eq : (Pset.card : ℝ) = (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by
        have htoNat : ((⌊b⌋ - ⌊a⌋).toNat : ℤ) = ⌊b⌋ - ⌊a⌋ :=
          Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_le_floor hab))
        simp only [Pset, Int.card_Ioc]; exact_mod_cast htoNat
      rw [hcard_eq]
      have h1' := Int.floor_le b; have h2' := Int.sub_one_lt_floor a
      have hba : b - a = (q.1 : ℝ) * L := by dsimp only [b, a, L]; ring
      have hqm2_le_q : qm2 ≤ (q.1 : ℝ) := by dsimp only [qm2]; exact_mod_cast q.2
      have h1_le_div : 1 ≤ (q.1 : ℝ) * (1 / qm2) := by
        rw [mul_one_div, one_le_div hqm2_pos]; exact hqm2_le_q
      dsimp only [a, b] at h1' h2'; linarith
    calc MeasureTheory.volume (⋃ (p : ℤ) (_ : (p : ℝ) / q.1 ∈ convInterval α n),
          Ioo ((p : ℝ) / q.1 - γ / (q.1 : ℝ) ^ (τ + 1)) ((p : ℝ) / q.1 + γ / (q.1 : ℝ) ^ (τ + 1)))
        ≤ MeasureTheory.volume (⋃ p ∈ Pset, Ioo ((p : ℝ) / q.1 - γ / (q.1 : ℝ) ^ (τ + 1))
            ((p : ℝ) / q.1 + γ / (q.1 : ℝ) ^ (τ + 1))) := measure_mono hsub_P
      _ ≤ ∑ p ∈ Pset, MeasureTheory.volume (Ioo ((p : ℝ) / q.1 - γ / (q.1 : ℝ) ^ (τ + 1))
            ((p : ℝ) / q.1 + γ / (q.1 : ℝ) ^ (τ + 1))) := measure_biUnion_finset_le _ _
      _ = ∑ _ ∈ Pset, ENNReal.ofReal (2 * γ / (q.1 : ℝ) ^ (τ + 1)) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Real.volume_Ioo]; congr 1; ring
      _ = (Pset.card : ℝ≥0∞) * ENNReal.ofReal (2 * γ / (q.1 : ℝ) ^ (τ + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((q.1 : ℝ) * (L + 1 / qm2)) *
            ENNReal.ofReal (2 * γ / (q.1 : ℝ) ^ (τ + 1)) := by rw [← ENNReal.ofReal_natCast]; gcongr
      _ = ENNReal.ofReal (2 * γ * (L + 1 / qm2)) * ENNReal.ofReal (1 / (q.1 : ℝ) ^ τ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hq_tau1 : (q.1 : ℝ) ^ (τ + 1) = (q.1 : ℝ) ^ τ * (q.1 : ℝ) := by
            rw [Real.rpow_add hq_pos, Real.rpow_one]
          rw [hq_tau1]; field_simp [hq_pos.ne']
  have h_tsum_le : ∑' (q : {q : ℕ // qm2_nat ≤ q}), ENNReal.ofReal (1 / (q.1 : ℝ) ^ τ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (τ - 1) / ((τ - 1) * qm2 ^ (τ - 1))) := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have himg : ∑ x ∈ F.image (fun q : {q : ℕ // qm2_nat ≤ q} ↦ q.1), 1 / (x : ℝ) ^ τ =
        ∑ q ∈ F, 1 / (q.1 : ℝ) ^ τ :=
      Finset.sum_image fun a _ b _ hab ↦ Subtype.ext hab
    rw [← himg]
    exact sum_one_div_rpow_le_of_two_le hqm2_ge2 (by linarith) _ fun q hq ↦ by
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hq; exact q'.2
  have h_factor_lt : 2 * γ * (L + 1 / qm2) * ((2 : ℝ) ^ (τ - 1) / ((τ - 1) * qm2 ^ (τ - 1))) <
      2 * γ / qm2 ^ (τ - 1) := by
    have hqn_pos := den_convergent_pos_real α n
    have hL_half : L * (2 : ℝ) ^ (τ - 1) / (τ - 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ hs zero_lt_two]
      have : L * ((α.convergent n).den : ℝ) ^ 2 < 1 := by
        rw [← lt_div_iff₀ (by positivity)]; exact hL_lt
      nlinarith
    have hqm2_half : (1 / qm2) * (2 : ℝ) ^ (τ - 1) / (τ - 1) < 1 / 2 := by
      rw [one_div_mul_eq_div, div_div, div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
    have hsum_one : (L + 1 / qm2) * (2 : ℝ) ^ (τ - 1) / (τ - 1) < 1 := by
      linarith [show (L + 1 / qm2) * (2 : ℝ) ^ (τ - 1) / (τ - 1) =
        L * (2 : ℝ) ^ (τ - 1) / (τ - 1) + (1 / qm2) * (2 : ℝ) ^ (τ - 1) / (τ - 1) by ring]
    calc 2 * γ * (L + 1 / qm2) * ((2 : ℝ) ^ (τ - 1) / ((τ - 1) * qm2 ^ (τ - 1)))
        = (2 * γ / qm2 ^ (τ - 1)) * ((L + 1 / qm2) * (2 : ℝ) ^ (τ - 1) / (τ - 1)) := by
            field_simp [hs.ne', hqm2_pos.ne']
      _ < (2 * γ / qm2 ^ (τ - 1)) * 1 := mul_lt_mul_of_pos_left hsum_one (by positivity)
      _ = 2 * γ / qm2 ^ (τ - 1) := mul_one _
  calc MeasureTheory.volume
        (⋃ (q : {q : ℕ // qm2_nat ≤ q}) (p : ℤ) (_ : (p : ℝ) / q.1 ∈ convInterval α n),
          Ioo ((p : ℝ) / q.1 - γ / (q.1 : ℝ) ^ (τ + 1)) ((p : ℝ) / q.1 + γ / (q.1 : ℝ) ^ (τ + 1)))
      ≤ ∑' (q : {q : ℕ // qm2_nat ≤ q}), MeasureTheory.volume
          (⋃ (p : ℤ) (_ : (p : ℝ) / q.1 ∈ convInterval α n),
            Ioo ((p : ℝ) / q.1 - γ / (q.1 : ℝ) ^ (τ + 1))
              ((p : ℝ) / q.1 + γ / (q.1 : ℝ) ^ (τ + 1))) := measure_iUnion_le _
    _ ≤ ∑' (q : {q : ℕ // qm2_nat ≤ q}),
          ENNReal.ofReal (2 * γ * (L + 1 / qm2)) * ENNReal.ofReal (1 / (q.1 : ℝ) ^ τ) :=
        tsum_le_tsum h_per_q
    _ = ENNReal.ofReal (2 * γ * (L + 1 / qm2)) *
          ∑' (q : {q : ℕ // qm2_nat ≤ q}), ENNReal.ofReal (1 / (q.1 : ℝ) ^ τ) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (2 * γ * (L + 1 / qm2)) *
          ENNReal.ofReal ((2 : ℝ) ^ (τ - 1) / ((τ - 1) * qm2 ^ (τ - 1))) := by gcongr
    _ = ENNReal.ofReal
          (2 * γ * (L + 1 / qm2) * ((2 : ℝ) ^ (τ - 1) / ((τ - 1) * qm2 ^ (τ - 1)))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ < ENNReal.ofReal (2 * γ / qm2 ^ (τ - 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h_factor_lt

/-! ### Deterministic core of Proposition 1 and Lemma 9 -/

private lemma exists_coprime_rat_ball_of_notMem_diophantineSet {γ τ x : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hx_Ioo : x ∈ Ioo (0 : ℝ) 1) (hx_not : x ∉ diophantineSet γ τ) :
    ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ Nat.Coprime p.natAbs q ∧
      x ∈ Ioo ((p : ℝ) / q - γ / (q : ℝ) ^ (τ + 1)) ((p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1)) := by
  simp only [mem_diophantineSet, hx_Ioo, true_and, not_forall, not_le] at hx_not
  obtain ⟨q₀, hq₀, hdist⟩ := hx_not
  let p₀ := round ((q₀ : ℝ) * x)
  have habs : |(q₀ : ℝ) * x - p₀| < γ / (q₀ : ℝ) ^ τ := by simpa [Real.distInt_def, p₀] using hdist
  let g := Nat.gcd p₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p₀.natAbs hq₀
  let q := q₀ / g
  let p := p₀ / (g : ℤ)
  have hq : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq₀ (Nat.gcd_dvd_right _ _)) hg_pos
  have hcop : Nat.Coprime p.natAbs q := by
    have hcop0 := Nat.coprime_div_gcd_div_gcd (m := p₀.natAbs) (n := q₀) hg_pos
    have hp_abs : p.natAbs = p₀.natAbs / g := by
      dsimp only [p]
      rw [Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)), Int.natAbs_natCast]
    rwa [hp_abs]
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hp_mul : p * (g : ℤ) = p₀ := Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₀0 : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hfrac_eq : (p : ℝ) / q = (p₀ : ℝ) / q₀ := by
    have hq₀_eq : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
    have hp₀_eq : (p₀ : ℝ) = (p : ℝ) * (g : ℝ) := by exact_mod_cast hp_mul.symm
    rw [hq₀_eq, hp₀_eq]; field_simp [hq0.ne', hg0.ne']
  have habs_div : |x - (p : ℝ) / q| < γ / (q : ℝ) ^ (τ + 1) := by
    have h1' : |x - (p₀ : ℝ) / q₀| < γ / (q₀ : ℝ) ^ (τ + 1) := by
      have heq : x - (p₀ : ℝ) / q₀ = ((q₀ : ℝ) * x - p₀) / q₀ := by field_simp [hq₀0.ne']
      have hrpow : (q₀ : ℝ) ^ (τ + 1) = (q₀ : ℝ) ^ τ * (q₀ : ℝ) := by
        rw [Real.rpow_add hq₀0, Real.rpow_one]
      rw [heq, abs_div, abs_of_pos hq₀0, hrpow, ← div_div]
      exact div_lt_div_of_pos_right habs hq₀0
    rw [hfrac_eq]
    refine h1'.trans_le (div_le_div_of_nonneg_left hγ.le (by positivity) ?_)
    exact Real.rpow_le_rpow hq0.le (by exact_mod_cast Nat.div_le_self q₀ g) (by linarith)
  refine ⟨p, q, hq, hcop, ?_⟩
  rw [abs_sub_lt_iff] at habs_div; exact ⟨by linarith, by linarith⟩

private lemma pos_measure_inter_left_innerConvInterval {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 3 < τ)
    (hα : α ∈ diophantineSet γ τ)
    (h1 : ∀ n : ℕ, Even n → γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n) :
    ∃ K₀ : ℕ, ∀ k > K₀, Even k →
      (∀ n ≤ k, Even n →
        convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
          convRat α (k + 2) - γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1) -
            2 * γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ - 1)) →
      0 < MeasureTheory.volume (diophantineSet γ τ ∩
        Ioo (convRat α k)
          (convRat α (k + 2) - γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1))) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  obtain ⟨N_L2, hL2⟩ := lemma2_small_denom_bound hγ hτ hα
  obtain ⟨N_L3, hL3⟩ := lemma3_large_denom_measure hγ hτ hα
  obtain ⟨T_step, hT_step⟩ := eventually_small_denom_in_convInterval_bound hγ (by linarith) hα
  obtain ⟨v, hv_lt, hv_bound⟩ := exists_lt_self_of_lt_convRat_bound hγ (by linarith) hα h1
    (convRat_even_lt_self hirr (even_two_mul T_step))
  obtain ⟨J, hJ⟩ := ((tendsto_convRat_even_atTop hirr).2.eventually (Ioi_mem_nhds hv_lt)).exists
  refine ⟨max (max N_L2 N_L3) (2 * J), fun k hk hev hgap_k ↦ ?_⟩
  have hv_lt_k : v < convRat α k :=
    hJ.trans_le (monotoneOn_convRat_even hirr (even_two_mul J) hev (by omega))
  let R_k := convRat α (k + 2) - γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1) -
    2 * γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ - 1)
  let J_k := Ioo (convRat α k)
    (convRat α (k + 2) - γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1))
  let U_large := ⋃ (q : ℕ) (_ : (α.convergent (k + 2)).den ≤ q) (p : ℤ)
    (_ : (p : ℝ) / q ∈ convInterval α k),
    Ioo ((p : ℝ) / q - γ / (q : ℝ) ^ (τ + 1)) ((p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1))
  have hgap_kk : convRat α k + γ / ((α.convergent k).den : ℝ) ^ (τ + 1) < R_k := hgap_k k le_rfl hev
  have hfl0 : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hα.1.1],
    by push_cast; linarith [hα.1.2]⟩
  have hJ_sub : J_k ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    have h0_le : 0 ≤ convRat α k := by
      simpa [convRat_zero, hfl0] using monotoneOn_convRat_even hirr Even.zero hev (Nat.zero_le k)
    have := den_convergent_pos_real α (k + 2)
    have : 0 < γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1) := by positivity
    have hk2_lt : convRat α (k + 2) < 1 :=
      (convRat_even_lt_self hirr (hev.add (by decide : Even 2))).trans hα.1.2
    exact ⟨h0_le.trans_lt hx.1, by linarith [hx.2]⟩
  have h_sdiff_sub : J_k \ diophantineSet γ τ ⊆ Ioo (convRat α k) R_k ∪ U_large := by
    intro x ⟨hx_J, hx_not⟩
    obtain ⟨p, q, hq, hcop, hx_ball⟩ :=
      exists_coprime_rat_ball_of_notMem_diophantineSet hγ (by linarith) (hJ_sub hx_J) hx_not
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hqn_0 := den_convergent_pos_real α k; have hqn2_0 := den_convergent_pos_real α (k + 2)
    have : 0 < γ / ((α.convergent k).den : ℝ) ^ (τ + 1) := by positivity
    have : 0 < γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1) := by positivity
    by_cases hge_right : convRat α (k + 2) ≤ (p : ℝ) / q
    · exfalso
      rcases eq_or_lt_of_le hge_right with heq | hgt
      · obtain ⟨_, hq_eq⟩ := eq_convergent_of_convRat_eq hq hcop heq.symm
        dsimp only [J_k] at hx_J; rw [heq, ← hq_eq] at hx_J; linarith [hx_J.2, hx_ball.1]
      · have hqk2_lt_q : (α.convergent (k + 2)).den < q := by
          by_contra hle; rw [not_lt] at hle
          by_cases hgt_α : α < (p : ℝ) / q
          · have hb := rpow_div_lt_of_mem_diophantineSet_of_gt hα hq hgt_α
            have := convRat_even_lt_self hirr (hev.add (by decide : Even 2))
            dsimp only [J_k] at hx_J; linarith [hx_J.2, hx_ball.1]
          · rw [not_lt] at hgt_α
            have hlt_α : (p : ℝ) / q < α := hgt_α.lt_of_ne fun heq ↦
              hirr.ne_rat ((p : ℚ) / (q : ℚ)) (by push_cast; exact heq.symm)
            have hne_pair : (p, q) ≠ ((α.convergent (k + 2)).num, (α.convergent (k + 2)).den) := by
              intro hp; injection hp with hp1 hp2
              rw [convRat_def, ← hp1, ← hp2] at hgt; exact lt_irrefl _ hgt
            have hlag := Real.abs_den_convergent_mul_sub_num_le
              (hirr.not_of_terminatedAt (k + 2)) hq
              (hle.trans_lt (den_convergent_lt_succ_of_one_le hirr (by omega))) hne_pair
            have eq1 := abs_den_mul_sub_num_of_lt (α.convergent (k + 2)).pos
              (convRat_even_lt_self hirr (hev.add (by decide : Even 2)))
            have eq2 := abs_den_mul_sub_num_of_lt hq hlt_α
            rw [eq1, eq2] at hlag
            have hq_le_qn2 : (q : ℝ) ≤ (α.convergent (k + 2)).den := by exact_mod_cast hle
            rw [convRat_def] at hgt; nlinarith
        have hrpow_lt : γ / (q : ℝ) ^ (τ + 1) <
            γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1) :=
          div_lt_div_of_pos_left hγ (by positivity)
            (Real.rpow_lt_rpow hqn2_0.le (by exact_mod_cast hqk2_lt_q) (by linarith))
        linarith [hx_J.2, hx_ball.1]
    · rw [not_le] at hge_right
      by_cases hgt_left : convRat α k < (p : ℝ) / q
      · have hpq_I : (p : ℝ) / q ∈ convInterval α k := ⟨hgt_left, hge_right⟩
        by_cases hq_lt : q < (α.convergent (k + 2)).den
        · exact Or.inl ⟨hx_J.1, hx_ball.2.trans (hL2 k (by omega) hev p q hq hcop hpq_I hq_lt)⟩
        · refine Or.inr ?_
          simp only [U_large, mem_iUnion, exists_prop]
          exact ⟨q, not_lt.mp hq_lt, p, hpq_I, hx_ball⟩
      · rw [not_lt] at hgt_left
        have hlt_α : (p : ℝ) / q < α := hgt_left.trans_lt (convRat_even_lt_self hirr hev)
        have h_upper_Rk : (p : ℝ) / q + γ / (q : ℝ) ^ (τ + 1) < R_k := by
          by_cases h_eq_conv : ∃ n : ℕ, Even n ∧ (p : ℝ) / q = convRat α n
          · obtain ⟨n, hn_ev, hn_eq⟩ := h_eq_conv
            obtain ⟨_, hq_eq⟩ := eq_convergent_of_convRat_eq hq hcop hn_eq
            have hn_le_k : n ≤ k := by
              by_contra hgt_k
              linarith [strictMono_convRat_even hirr hev hn_ev (not_le.mp hgt_k)]
            rw [hn_eq, hq_eq]; exact hgap_k n hn_le_k hn_ev
          · push Not at h_eq_conv
            by_cases hlt_0 : (p : ℝ) / q < convRat α 0
            · have h_lt0 := rpow_div_lt_neg_convRat_zero hγ (by linarith) hα hq hlt_0
              have h0_le_k := monotoneOn_convRat_even hirr Even.zero hev (Nat.zero_le k)
              linarith
            · have hgt_0 : convRat α 0 < (p : ℝ) / q :=
                (not_lt.mp hlt_0).lt_of_ne' (h_eq_conv 0 Even.zero)
              obtain ⟨n, hn_ev, hn_mem⟩ :=
                exists_even_convInterval_of_lt hirr hgt_0 hlt_α h_eq_conv
              have hn_lt_k : n < k := by
                by_contra hge_k
                linarith [hn_mem.1, monotoneOn_convRat_even hirr hev hn_ev (not_lt.mp hge_k)]
              by_cases hn_T : T_step ≤ n
              · obtain ⟨_, hright⟩ := hT_step n hn_T hn_ev p q hq hcop hn_mem
                have hn2_le_k : n + 2 ≤ k := by
                  obtain ⟨a, rfl⟩ := hn_ev; obtain ⟨b, rfl⟩ := hev; omega
                have hgap_n2 := hgap_k (n + 2) hn2_le_k (hn_ev.add (by decide : Even 2))
                linarith
              · rw [not_le] at hn_T
                have hn2_le_2T := monotoneOn_convRat_even hirr (hn_ev.add (by decide : Even 2))
                  (even_two_mul T_step) (by obtain ⟨a, rfl⟩ := hn_ev; omega)
                have hle_v := hv_bound p q hq hcop (hn_mem.2.trans_le hn2_le_2T)
                linarith
        exact Or.inl ⟨hx_J.1, hx_ball.2.trans h_upper_Rk⟩
  have h_vol_sdiff :
      MeasureTheory.volume (J_k \ diophantineSet γ τ) < MeasureTheory.volume J_k := by
    have hpos1 : 0 ≤ R_k - convRat α k := by
      have : 0 < γ / ((α.convergent k).den : ℝ) ^ (τ + 1) := by positivity
      linarith
    have hpos2 : 0 ≤ 2 * γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ - 1) := by positivity
    have h_sum_eq : ENNReal.ofReal (R_k - convRat α k) +
        ENNReal.ofReal (2 * γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ - 1)) =
        MeasureTheory.volume J_k := by
      rw [← ENNReal.ofReal_add hpos1 hpos2, show J_k = Ioo (convRat α k)
        (convRat α (k + 2) - γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1)) from rfl,
        Real.volume_Ioo]
      congr 1; dsimp only [R_k]; ring
    calc MeasureTheory.volume (J_k \ diophantineSet γ τ)
        ≤ MeasureTheory.volume (Ioo (convRat α k) R_k ∪ U_large) := measure_mono h_sdiff_sub
      _ ≤ MeasureTheory.volume (Ioo (convRat α k) R_k) + MeasureTheory.volume U_large :=
          measure_union_le _ _
      _ = ENNReal.ofReal (R_k - convRat α k) + MeasureTheory.volume U_large := by
          rw [Real.volume_Ioo]
      _ < ENNReal.ofReal (R_k - convRat α k) +
            ENNReal.ofReal (2 * γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ - 1)) :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (hL3 k (by omega) hev)
      _ = MeasureTheory.volume J_k := h_sum_eq
  have h_decomp : MeasureTheory.volume (diophantineSet γ τ ∩ J_k) +
      MeasureTheory.volume (J_k \ diophantineSet γ τ) = MeasureTheory.volume J_k := by
    rw [inter_comm]
    exact MeasureTheory.measure_inter_add_sdiff J_k (isClosed_diophantineSet hγ τ).measurableSet
  by_contra h_not_pos; rw [not_lt, nonpos_iff_eq_zero] at h_not_pos
  rw [h_not_pos, zero_add] at h_decomp; exact h_vol_sdiff.ne h_decomp

/-- **Proposition 1 (`\label{p3}`, deterministic measure core)**: If $\gamma > 0$, $\tau > 3$,
$\alpha \in D_{\gamma,\tau}$, $\alpha - p_n/q_n > \gamma/q_n^{\tau+1}$ for all even $n$, and
$p_n/q_n + \gamma/q_n^{\tau+1} < p_{n+2}/q_{n+2} - \gamma/q_{n+2}^{\tau+1}
  - 2\gamma/q_{n+2}^{\tau-1}$
for all sufficiently large even $n$, then $\mu(D_{\gamma,\tau} \cap I_n) > 0$ for all
sufficiently large even $n$. -/
theorem pos_measure_inter_convInterval_of_strong_gap {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 3 < τ)
    (hα : α ∈ diophantineSet γ τ)
    (h1 : ∀ n : ℕ, Even n → γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n)
    (hgap : ∃ N₀ : ℕ, ∀ n > N₀, Even n →
      convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
        convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)) :
    ∃ N₂ : ℕ, ∀ n > N₂, Even n →
      0 < MeasureTheory.volume (diophantineSet γ τ ∩ convInterval α n) := by
  obtain ⟨N₀, hN₀⟩ := hgap
  obtain ⟨K₀, hK₀⟩ := pos_measure_inter_left_innerConvInterval hγ hτ hα h1
  let S_init := (Finset.range (N₀ + 1)).filter Even
  have hS_ne : S_init.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Even.zero⟩⟩
  let C_init := S_init.sup' hS_ne fun n ↦ convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1)
  have hC_lt : C_init < α := (Finset.sup'_lt_iff _).mpr fun n hn ↦ by
    linarith [h1 n (Finset.mem_filter.mp hn).2]
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  obtain ⟨J, hJ⟩ := ((tendsto_convRat_even_atTop hirr).2.eventually (Ioi_mem_nhds hC_lt)).exists
  refine ⟨max (max N₀ K₀) (2 * J), fun k hk hev ↦ ?_⟩
  have hC_lt_k : C_init < convRat α k :=
    hJ.trans_le (monotoneOn_convRat_even hirr (even_two_mul J) hev (by omega))
  have h_all_le : ∀ n ≤ k, Even n →
      convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
        convRat α (k + 2) - γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ - 1) := by
    intro n hn_le hn_ev
    have hgap_k := hN₀ k (by omega) hev
    have hqn_0 := den_convergent_pos_real α k
    have : 0 < γ / ((α.convergent k).den : ℝ) ^ (τ + 1) := by positivity
    by_cases hn0 : n ≤ N₀
    · have hmem : n ∈ S_init := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn_ev⟩
      have hle_C : convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) ≤ C_init :=
        Finset.le_sup' (fun m ↦ convRat α m + γ / ((α.convergent m).den : ℝ) ^ (τ + 1)) hmem
      linarith
    · rw [not_le] at hn0
      have hgap_n := hN₀ n hn0 hn_ev
      rcases eq_or_lt_of_le hn_le with rfl | hlt_nk
      · exact hgap_k
      · have hn2_le_k : n + 2 ≤ k := by obtain ⟨a, rfl⟩ := hn_ev; obtain ⟨b, rfl⟩ := hev; omega
        have hconv_le := monotoneOn_convRat_even hirr (hn_ev.add (by decide : Even 2)) hev hn2_le_k
        have := den_convergent_pos_real α (n + 2)
        have : 0 < γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) := by positivity
        have : 0 < 2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1) := by positivity
        linarith
  have hsub : Ioo (convRat α k)
      (convRat α (k + 2) - γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1)) ⊆
      convInterval α k := by
    intro x hx; have := den_convergent_pos_real α (k + 2)
    have : 0 < γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1) := by positivity
    exact ⟨hx.1, by linarith [hx.2]⟩
  exact (hK₀ k (by omega) hev h_all_le).trans_le (measure_mono (inter_subset_inter_right _ hsub))

/-- **Proposition 1 (`\label{p3}`, accumulation conclusion)**: Under the hypotheses of
`pos_measure_inter_convInterval_of_strong_gap`, $\alpha \in \mathcal{A}(D_{\gamma,\tau})$. -/
theorem mem_accumPoints_diophantineSet_of_strong_gap {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 3 < τ)
    (hα : α ∈ diophantineSet γ τ)
    (h1 : ∀ n : ℕ, Even n → γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n)
    (hgap : ∃ N₀ : ℕ, ∀ n > N₀, Even n →
      convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
        convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)) :
    α ∈ accumPoints (diophantineSet γ τ) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  obtain ⟨N₂, hN₂⟩ := pos_measure_inter_convInterval_of_strong_gap hγ hτ hα h1 hgap
  rw [mem_accumPoints_iff_forall_ball]; intro δ hδ
  obtain ⟨K, hK⟩ := ((tendsto_convRat_even_atTop hirr).1.eventually (Iio_mem_nhds hδ)).exists
  let n := 2 * (max N₂ K + 1); have hev : Even n := even_two_mul _
  obtain ⟨y, hyD, hyI⟩ := MeasureTheory.nonempty_of_measure_ne_zero (hN₂ n (by omega) hev).ne'
  have hy_lt_α : y < α := hyI.2.trans (convRat_even_lt_self hirr (hev.add (by decide : Even 2)))
  have hmono := monotoneOn_convRat_even hirr (even_two_mul K) hev (by omega)
  refine ⟨y, hyD, hy_lt_α.ne, ?_⟩
  rw [abs_of_neg (sub_neg.mpr hy_lt_α), neg_sub]; linarith [hyI.1]

/-- **Lemma 9**: Let $\gamma > 0$, $\tau > 3$, $\alpha \in D_{\gamma,\tau}$,
and $\alpha - p_n/q_n > \gamma/q_n^{\tau+1}$ for all even $n$. If for infinitely many even $m$,
every even $n < m$ satisfies
$p_n/q_n + \gamma/q_n^{\tau+1} < p_m/q_m - \gamma/q_m^{\tau+1} - 2\gamma/q_m^{\tau-1}$,
then $\alpha \in \mathcal{A}(D_{\gamma,\tau})$. -/
theorem lemma9_accum_of_infinitely_many_gaps {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 3 < τ)
    (hα : α ∈ diophantineSet γ τ)
    (h1 : ∀ n : ℕ, Even n → γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n)
    (hfreq : ∃ᶠ m in Filter.atTop, Even m ∧
      ∀ n < m, Even n →
        convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
          convRat α m - γ / ((α.convergent m).den : ℝ) ^ (τ + 1) -
            2 * γ / ((α.convergent m).den : ℝ) ^ (τ - 1)) :
    α ∈ accumPoints (diophantineSet γ τ) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  obtain ⟨K₀, hK₀⟩ := pos_measure_inter_left_innerConvInterval hγ hτ hα h1
  rw [mem_accumPoints_iff_forall_ball]; intro δ hδ
  obtain ⟨J, hJ⟩ := ((tendsto_convRat_even_atTop hirr).1.eventually (Iio_mem_nhds hδ)).exists
  obtain ⟨m, hm_ge, hm_ev, hm_gap⟩ := (frequently_atTop.mp hfreq) (max K₀ (2 * J) + 3)
  let k := m - 2
  have hk_ev : Even k := by obtain ⟨a, ha⟩ := hm_ev; exact ⟨a - 1, by omega⟩
  have hm_eq : m = k + 2 := by omega
  have hvol_pos := hK₀ k (by omega) hk_ev fun n hn_le hn_ev ↦ by
    simpa [← hm_eq] using hm_gap n (by omega) hn_ev
  obtain ⟨y, hyD, hyJ⟩ := MeasureTheory.nonempty_of_measure_ne_zero hvol_pos.ne'
  have hy_lt_α : y < α := by
    have := den_convergent_pos_real α (k + 2)
    have : 0 < γ / ((α.convergent (k + 2)).den : ℝ) ^ (τ + 1) := by positivity
    linarith [hyJ.2, convRat_even_lt_self hirr (hk_ev.add (by decide : Even 2))]
  have hmono := monotoneOn_convRat_even hirr (even_two_mul J) hk_ev (by omega)
  refine ⟨y, hyD, hy_lt_α.ne, ?_⟩
  rw [abs_of_neg (sub_neg.mpr hy_lt_α), neg_sub]; linarith [hyJ.1]

end Papers.arxiv_2012_13998
