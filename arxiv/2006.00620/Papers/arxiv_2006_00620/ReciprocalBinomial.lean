module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2006_00620.ClassicalEvaluations
public import Papers.arxiv_2006_00620.Hyperharmonic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Theorem 6: Generalized Hyperharmonic Reciprocal-Binomial Series and Diagonal Cases

This module formalizes the Beta-integral representation, Theorem 6 (Eqs. `(19)` and `(20)`), and
the $q = l$ diagonal evaluations (Eqs. `(21)`, `(22)`, and Conway--Guy hyperharmonic
specializations) from Section 3 of Mümün Can, Levent Kargın, Ayhan Dil, and Gültekin Soylu,
*"Euler sums of generalized harmonic numbers and connected extensions"* (`arXiv:2006.00620v2`).

## Main declarations

- `Papers.arxiv_2006_00620.one_div_mul_choose_eq_sum`,
  `Papers.arxiv_2006_00620.intervalIntegral_pow_mul_one_sub_pow`: alternating partial-fraction
  expansion and Beta integral formula for $\frac{1}{k\binom{k+l}{l}}$.
- `Papers.arxiv_2006_00620.summable_genHyperharmonic_div_add_mul_choose`,
  `Papers.arxiv_2006_00620.summable_genHyperharmonic_div_mul_choose`,
  `Papers.arxiv_2006_00620.tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted`,
  `Papers.arxiv_2006_00620.tsum_genHyperharmonic_div_add_mul_choose`,
  `Papers.arxiv_2006_00620.tsum_genHyperharmonic_div_mul_choose`: summability and Theorem 6
  closed forms for generalized hyperharmonic reciprocal-binomial series.
- `Papers.arxiv_2006_00620.tsum_genHyperharmonic_div_add_mul_choose_self`,
  `Papers.arxiv_2006_00620.tsum_genHyperharmonic_div_mul_choose_self`,
  `Papers.arxiv_2006_00620.tsum_hyperharmonic_div_mul_choose_self`,
  `Papers.arxiv_2006_00620.tsum_hyperharmonic_pred_div_mul_choose_self`: $q = l$ diagonal
  evaluations.

## Source correspondence

- `arXiv:2006.00620v2`, Section 3, Theorem 6 (Eqs. `(19)` and `(20)`, and Beta integral, `main.tex`
  lines 761–821): `one_div_mul_choose_eq_sum`, `intervalIntegral_pow_mul_one_sub_pow`,
  `summable_genHyperharmonic_div_add_mul_choose`, `summable_genHyperharmonic_div_mul_choose`,
  `tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted`,
  `tsum_genHyperharmonic_div_add_mul_choose`, `tsum_genHyperharmonic_div_mul_choose`.
- `arXiv:2006.00620v2`, Section 3, Eqs. `(21)` and `(22)` ($q = l$, `main.tex` lines 823–846):
  `tsum_genHyperharmonic_div_add_mul_choose_self`, `tsum_genHyperharmonic_div_mul_choose_self`,
  `tsum_hyperharmonic_div_mul_choose_self`, `tsum_hyperharmonic_pred_div_mul_choose_self`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_00620

open Finset Harmonic

/-! ### Beta Integral Identity and Reciprocal Binomial Partial Fractions -/

private lemma choose_succ_mul_eq (k l : ℕ) :
    (k + 1) * (k + 1 + l).choose l = (l + 1) * (k + l + 1).choose (l + 1) := by
  have h1 := Nat.add_one_mul_choose_eq (k + l) l
  have h2 := Nat.add_one_mul_choose_eq (k + l) k
  have hsym1 : (k + l).choose k = (k + l).choose l := Nat.choose_symm_add
  have hsym2 : (k + l + 1).choose (k + 1) = (k + 1 + l).choose l := by
    rw [show k + l + 1 = (k + 1) + l by omega]
    exact Nat.choose_symm_add
  rw [hsym1, hsym2] at h2
  calc
    (k + 1) * (k + 1 + l).choose l = (k + 1 + l).choose l * (k + 1) := mul_comm _ _
    _ = (k + l + 1).choose (l + 1) * (l + 1) := h2.symm.trans h1
    _ = (l + 1) * (k + l + 1).choose (l + 1) := mul_comm _ _

private lemma one_div_mul_choose_sub_succ {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    1 / ((k : ℝ) * ((k + l).choose l : ℝ)) -
        1 / (((k + 1 : ℕ) : ℝ) * ((k + 1 + l).choose l : ℝ)) =
      1 / ((k : ℝ) * ((k + l + 1).choose (l + 1) : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hl1_ne : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc1_ne : ((k + l).choose l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hc2_ne : ((k + 1 + l).choose l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hc3_ne : ((k + l + 1).choose (l + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hrel1 : ((k + l + 1 : ℕ) : ℝ) * ((k + l).choose l : ℝ) =
      ((k + l + 1).choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k + l) l
  have hrel2 : ((k + 1 : ℕ) : ℝ) * ((k + 1 + l).choose l : ℝ) =
      ((l + 1 : ℕ) : ℝ) * ((k + l + 1).choose (l + 1) : ℝ) := by
    exact_mod_cast choose_succ_mul_eq k l
  field_simp
  push_cast at hrel1 hrel2 ⊢
  nlinarith

private lemma sum_alternating_choose_succ (l : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ range (l + 2), (-1 : ℝ) ^ j * ((l + 1).choose j : ℝ) * g j) =
      (∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * (l.choose j : ℝ) * g j) -
        ∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * (l.choose j : ℝ) * g (j + 1) := by
  conv_lhs => rw [sum_range_succ' _ (l + 1)]
  rw [sum_range_succ' (fun j ↦ (-1 : ℝ) ^ j * (l.choose j : ℝ) * g j) l]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have htop : (-1 : ℝ) ^ (l + 1) * (l.choose (l + 1) : ℝ) * g (l + 1) = 0 := by simp
  have hshift :
      (∑ j ∈ range l, (-1 : ℝ) ^ (j + 1) * (l.choose (j + 1) : ℝ) * g (j + 1)) =
        ∑ j ∈ range (l + 1), (-1 : ℝ) ^ (j + 1) * (l.choose (j + 1) : ℝ) * g (j + 1) := by
    rw [sum_range_succ _ l, htop, add_zero]
  have hpas :
      (∑ j ∈ range (l + 1), (-1 : ℝ) ^ (j + 1) * ((l + 1).choose (j + 1) : ℝ) * g (j + 1)) =
        (∑ j ∈ range (l + 1), (-1 : ℝ) ^ (j + 1) * (l.choose (j + 1) : ℝ) * g (j + 1)) -
          ∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * (l.choose j : ℝ) * g (j + 1) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ l j, Nat.cast_add, pow_succ]; ring
  rw [hshift]; linarith

/-- Partial-fraction expansion of a reciprocal binomial product: for every integer $k \ge 1$ and
every $l \in \mathbb{N}$,
$\frac{1}{k\binom{k + l}{l}} = \sum_{j=0}^l \binom{l}{j} \frac{(-1)^j}{k + j}$. -/
theorem one_div_mul_choose_eq_sum {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    1 / ((k : ℝ) * ((k + l).choose l : ℝ)) =
      ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (-1 : ℝ) ^ j / ((k + j : ℕ) : ℝ) := by
  have haux : ∀ (l k : ℕ), 1 ≤ k →
      (∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * (l.choose j : ℝ) * (1 / ((k + j : ℕ) : ℝ))) =
        1 / ((k : ℝ) * ((k + l).choose l : ℝ)) := by
    intro l; induction l with
    | zero => intro k _; simp
    | succ l ih =>
      intro k hk'
      rw [sum_alternating_choose_succ l (fun j ↦ 1 / ((k + j : ℕ) : ℝ)), ih k hk']
      have hshift : (∑ j ∈ range (l + 1),
            (-1 : ℝ) ^ j * (l.choose j : ℝ) * (1 / ((k + (j + 1) : ℕ) : ℝ))) =
          ∑ j ∈ range (l + 1),
            (-1 : ℝ) ^ j * (l.choose j : ℝ) * (1 / (((k + 1) + j : ℕ) : ℝ)) :=
        sum_congr rfl fun j _ ↦ by rw [show k + (j + 1) = (k + 1) + j by omega]
      rw [hshift, ih (k + 1) (by omega), one_div_mul_choose_sub_succ hk' l, Nat.add_assoc k l 1]
  rw [← haux l k hk]; exact sum_congr rfl fun j _ ↦ by ring

/-- Euler Beta integral evaluation for integer exponents: for every integer $k \ge 1$ and every
$l \in \mathbb{N}$,
$\int_0^1 t^{k - 1} (1 - t)^l\,dt = \frac{1}{k\binom{k + l}{l}}$. -/
theorem intervalIntegral_pow_mul_one_sub_pow {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    (∫ t : ℝ in 0..1, t ^ (k - 1) * (1 - t) ^ l) =
      1 / ((k : ℝ) * ((k + l).choose l : ℝ)) := by
  have hexp : (fun t : ℝ ↦ t ^ (k - 1) * (1 - t) ^ l) =
      fun t : ℝ ↦ ∑ j ∈ range (l + 1), ((l.choose j : ℝ) * (-1 : ℝ) ^ j) * t ^ (k - 1 + j) := by
    ext t; rw [show (1 : ℝ) - t = (-t) + 1 by ring, add_pow, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show (-t) ^ j = (-1 : ℝ) ^ j * t ^ j by rw [← neg_one_mul t, mul_pow], one_pow, mul_one,
      pow_add]; ring
  rw [hexp, intervalIntegral.integral_finsetSum]
  · rw [one_div_mul_choose_eq_sum hk l]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hkj : k - 1 + j + 1 = k + j := by omega
    have hcast : ((k - 1 + j : ℕ) : ℝ) + 1 = ((k + j : ℕ) : ℝ) := by rw [← Nat.cast_add_one, hkj]
    rw [hkj, one_pow, zero_pow (by omega : k + j ≠ 0), sub_zero, hcast, mul_one_div]
  · exact fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1

/-! ### Theorem 6: Generalized Hyperharmonic Series with Reciprocal Binomial Coefficients -/

private lemma choose_add_mono {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    (a + c).choose c ≤ (b + d).choose d := by
  calc
    (a + c).choose c ≤ (b + c).choose c := Nat.choose_le_choose c (by omega)
    _ = (b + c).choose b := Nat.choose_symm_add.symm
    _ ≤ (b + d).choose b := Nat.choose_le_choose b (by omega)
    _ = (b + d).choose d := Nat.choose_symm_add

private lemma tendsto_genHyperharmonic_div_add_mul_choose_atTop {p q l : ℕ} (hp : 1 ≤ p)
    (hql : q ≤ l) (m : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦
        genHyperharmonic (p : ℤ) ((q : ℤ) + 1) N /
          (((N + 1 + m : ℕ) : ℝ) * ((N + 1 + m + l).choose l : ℝ)))
      Filter.atTop (nhds 0) := by
  have hmaj : Filter.Tendsto (fun N : ℕ ↦ 2 * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj (fun N ↦ ?_) (fun N ↦ ?_)
  · exact div_nonneg (genHyperharmonic_nonneg (by positivity) (p : ℤ) N) (by positivity)
  · have hgh := genHyperharmonic_le_choose_mul_harmonic (by exact_mod_cast hp : (1 : ℤ) ≤ p) q N
    have hch : ((N + q).choose q : ℝ) ≤ ((N + 1 + m + l).choose l : ℝ) := by
      exact_mod_cast choose_add_mono (by omega : N ≤ N + 1 + m) hql
    have hch_pos : (0 : ℝ) < ((N + 1 + m + l).choose l : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hharm : (harmonic N : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        (harmonic N : ℝ) = genHarmonic N 1 := (genHarmonic_one N).symm
        _ ≤ genHarmonic N (1 / 2) := genHarmonic_anti_right N (by norm_num)
        _ ≤ (N : ℝ) ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2 : ℝ) :=
            genHarmonic_le_rpow_div_one_sub N (by norm_num) (by norm_num)
        _ = 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by norm_num; ring
        _ ≤ 2 * ((N + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
            gcongr
            exact_mod_cast Nat.le_succ N
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hm_le : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ m
    calc
      genHyperharmonic (p : ℤ) ((q : ℤ) + 1) N /
          (((N + 1 + m : ℕ) : ℝ) * ((N + 1 + m + l).choose l : ℝ))
          ≤ (((N + 1 + m + l).choose l : ℝ) * (2 * ((N + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) /
              (((N + 1 : ℕ) : ℝ) * ((N + 1 + m + l).choose l : ℝ)) := by
            refine div_le_div₀
              (mul_nonneg hch_pos.le (mul_nonneg zero_le_two (Real.rpow_nonneg hN1_pos.le _)))
              (hgh.trans (mul_le_mul hch hharm
                (by rw [← genHarmonic_one]; exact genHarmonic_nonneg N 1) hch_pos.le))
              (mul_pos hN1_pos hch_pos)
              (mul_le_mul_of_nonneg_right hm_le hch_pos.le)
      _ = 2 * (((N + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((N + 1 : ℕ) : ℝ)) := by field_simp [hch_pos.ne']
      _ = 2 * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
            congr 1; rw [← Real.rpow_sub_one hN1_pos.ne']; norm_num

private lemma sum_range_genHyperharmonic_succ_div_add_mul_choose (p q l m N : ℕ) :
    (∑ n ∈ range N,
        genHyperharmonic (p : ℤ) ((q + 1 : ℕ) : ℤ) (n + 1) /
          (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + (l + 1)).choose (l + 1) : ℝ))) =
      (∑ n ∈ range N,
          genHyperharmonic (p : ℤ) (q : ℤ) (n + 1) /
            (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) -
        genHyperharmonic (p : ℤ) ((q : ℤ) + 1) N /
          (((N + 1 + m : ℕ) : ℝ) * ((N + 1 + m + l).choose l : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have hq_cast : (((q + 1 : ℕ) : ℤ)) = (q : ℤ) + 1 := by push_cast; rfl
    have htel := one_div_mul_choose_sub_succ (k := N + 1 + m) (by omega) l
    rw [show N + 1 + m + 1 = N + 1 + 1 + m by omega,
      show N + 1 + m + l + 1 = N + 1 + m + (l + 1) by omega] at htel
    have hrec := genHyperharmonic_succ_right (p : ℤ) (q : ℤ) N
    have hstep :
        genHyperharmonic (p : ℤ) ((q : ℤ) + 1) (N + 1) /
            (((N + 1 + m : ℕ) : ℝ) * ((N + 1 + m + (l + 1)).choose (l + 1) : ℝ)) =
          genHyperharmonic (p : ℤ) ((q : ℤ) + 1) N /
              (((N + 1 + m : ℕ) : ℝ) * ((N + 1 + m + l).choose l : ℝ)) +
            genHyperharmonic (p : ℤ) (q : ℤ) (N + 1) /
              (((N + 1 + m : ℕ) : ℝ) * ((N + 1 + m + l).choose l : ℝ)) -
            genHyperharmonic (p : ℤ) ((q : ℤ) + 1) (N + 1) /
              (((N + 1 + 1 + m : ℕ) : ℝ) * ((N + 1 + 1 + m + l).choose l : ℝ)) := by
      rw [div_eq_mul_one_div, ← htel, mul_sub, hrec]; ring
    rw [hq_cast, hstep]; ring

private lemma hasSum_genHyperharmonic_div_add_mul_choose {p q l : ℕ} (hp : 1 ≤ p) (hql : q ≤ l)
    (m : ℕ) :
    HasSum (fun n : ℕ ↦
        genHyperharmonic (p : ℤ) (q : ℤ) (n + 1) /
          (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ)))
      (∑ j ∈ range (l - q + 1),
        ((l - q).choose j : ℝ) * (-1 : ℝ) ^ j * shiftedHarmonicSeries p (m + j)) := by
  induction q generalizing l with
  | zero =>
    simp only [Nat.sub_zero, Nat.cast_zero]
    have hterm : ∀ j ∈ range (l + 1),
        HasSum (fun n : ℕ ↦
            ((l.choose j : ℝ) * (-1 : ℝ) ^ j) *
              (1 / (((n : ℝ) + 1) ^ p * ((n : ℝ) + 1 + ((m + j : ℕ) : ℝ)))))
          (((l.choose j : ℝ) * (-1 : ℝ) ^ j) * shiftedHarmonicSeries p (m + j)) := fun j _ ↦ by
      rw [shiftedHarmonicSeries_def]
      exact (summable_shiftedHarmonicSeries hp (m + j)).hasSum.mul_left _
    refine (hasSum_sum hterm).congr_fun fun n ↦ ?_
    rw [genHyperharmonic_zero_mid, zpow_natCast, div_eq_mul_one_div,
      one_div_mul_choose_eq_sum (by omega : 1 ≤ n + 1 + m) l, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hc2 : ((n + 1 + m + j : ℕ) : ℝ) = (n : ℝ) + 1 + ((m + j : ℕ) : ℝ) := by push_cast; ring
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnm_ne : (n : ℝ) + 1 + ((m + j : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hc1, hc2]; field_simp
  | succ q ih =>
    cases l with
    | zero => omega
    | succ l =>
      have hql' : q ≤ l := Nat.le_of_succ_le_succ hql
      rw [Nat.succ_sub_succ_eq_sub]
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ div_nonneg
        (genHyperharmonic_nonneg (by positivity) (p : ℤ) (n + 1)) (by positivity)) _).mpr ?_
      simp_rw [sum_range_genHyperharmonic_succ_div_add_mul_choose]
      have h1 := (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ div_nonneg
        (genHyperharmonic_nonneg (by positivity) (p : ℤ) (n + 1)) (by positivity)) _).mp (ih hql')
      have h2 := tendsto_genHyperharmonic_div_add_mul_choose_atTop hp hql' m
      simpa using h1.sub h2

/-- For all integers $p \ge 1$, $0 \le q \le l$, and $m \ge 0$, the reciprocal-binomial generalized
hyperharmonic series
$\sum_{n=0}^\infty \frac{H_{n+1}^{(p, q)}}{(n + 1 + m)\binom{n + 1 + m + l}{l}}$ is summable. -/
theorem summable_genHyperharmonic_div_add_mul_choose {p q l : ℕ} (hp : 1 ≤ p) (hql : q ≤ l)
    (m : ℕ) :
    Summable (fun n : ℕ ↦
      genHyperharmonic (p : ℤ) (q : ℤ) (n + 1) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) :=
  (hasSum_genHyperharmonic_div_add_mul_choose hp hql m).summable

/-- For all integers $p \ge 1$ and $0 \le q \le l$, the reciprocal-binomial generalized
hyperharmonic series $\sum_{n=0}^\infty \frac{H_{n+1}^{(p, q)}}{(n + 1)\binom{n + 1 + l}{l}}$ is
summable. -/
theorem summable_genHyperharmonic_div_mul_choose {p q l : ℕ} (hp : 1 ≤ p) (hql : q ≤ l) :
    Summable (fun n : ℕ ↦
      genHyperharmonic (p : ℤ) (q : ℤ) (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) :=
  summable_genHyperharmonic_div_add_mul_choose hp hql 0

/-- Representation of
$\sum_{n=0}^\infty \frac{H_{n+1}^{(p, q)}}{(n + 1 + m)\binom{n + 1 + m + l}{l}}$ as a finite
alternating binomial combination of `shiftedHarmonicSeries` for $p \ge 1$, $q \le l$, and
$m \in \mathbb{N}$. -/
theorem tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted {p q l : ℕ} (hp : 1 ≤ p)
    (hql : q ≤ l) (m : ℕ) :
    (∑' n : ℕ, genHyperharmonic (p : ℤ) (q : ℤ) (n + 1) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      ∑ j ∈ Finset.range (l - q + 1),
        ((l - q).choose j : ℝ) * (-1 : ℝ) ^ j * shiftedHarmonicSeries p (m + j) :=
  (hasSum_genHyperharmonic_div_add_mul_choose hp hql m).tsum_eq

/-- Closed-form evaluation of
$\sum_{n=0}^\infty \frac{H_{n+1}^{(p, q)}}{(n + 1 + m)\binom{n + 1 + m + l}{l}}$ in terms of
harmonic numbers and Riemann zeta values for $p \ge 1$, $q \le l$, and $m \ge 1$. -/
theorem tsum_genHyperharmonic_div_add_mul_choose {p q l m : ℕ} (hp : 1 ≤ p) (hql : q ≤ l)
    (hm : 1 ≤ m) :
    (∑' n : ℕ, genHyperharmonic (p : ℤ) (q : ℤ) (n + 1) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      ∑ j ∈ Finset.range (l - q + 1), ((l - q).choose j : ℝ) *
        ((-1 : ℝ) ^ (j + p - 1) * (harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ) ^ p +
          ∑ k ∈ Finset.Icc 1 (p - 1),
            (-1 : ℝ) ^ (j + k - 1) / ((m + j : ℕ) : ℝ) ^ k *
              (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re) := by
  rw [tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted hp hql m]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [shiftedHarmonicSeries_eq_closed hp (by omega : 1 ≤ m + j), shiftedHarmonicClosed_def]
  have hpz : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by omega
  have hjp : (-1 : ℝ) ^ j * (-1 : ℝ) ^ ((p : ℤ) - 1) = (-1 : ℝ) ^ (j + p - 1) := by
    rw [hpz, zpow_natCast, ← pow_add, show j + (p - 1) = j + p - 1 by omega]
  rw [mul_assoc, mul_add, mul_sum]; congr 1
  have h1 : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ ((p : ℤ) - 1) * (harmonic (m + j) : ℝ) /
      ((m + j : ℕ) : ℝ) ^ p) =
      (-1 : ℝ) ^ (j + p - 1) * (harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ) ^ p := by
    rw [← hjp]; ring
  have h2 : (∑ k ∈ Icc 1 (p - 1), (-1 : ℝ) ^ j * ((-1 : ℝ) ^ (k - 1) / ((m + j : ℕ) : ℝ) ^ k *
        (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re)) =
      ∑ k ∈ Icc 1 (p - 1), (-1 : ℝ) ^ (j + k - 1) / ((m + j : ℕ) : ℝ) ^ k *
        (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re :=
    sum_congr rfl fun k hk ↦ by
      rw [← show (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ (j + k - 1) by
        rw [← pow_add, show j + (k - 1) = j + k - 1 by have := (mem_Icc.mp hk).1; omega]]; ring
  rw [h1, h2, add_comm]

/-- Closed-form evaluation of
$\sum_{n=0}^\infty \frac{H_{n+1}^{(p, q)}}{(n + 1)\binom{n + 1 + l}{l}}$ in terms of harmonic
numbers and Riemann zeta values for $p \ge 1$ and $q \le l$. -/
theorem tsum_genHyperharmonic_div_mul_choose {p q l : ℕ} (hp : 1 ≤ p) (hql : q ≤ l) :
    (∑' n : ℕ, genHyperharmonic (p : ℤ) (q : ℤ) (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) =
      (riemannZeta (((p + 1 : ℕ) : ℂ))).re -
        ∑ j ∈ Finset.Icc 1 (l - q), ((l - q).choose j : ℝ) *
          ((-1 : ℝ) ^ (j + p) * (harmonic j : ℝ) / (j : ℝ) ^ p +
            ∑ k ∈ Finset.Icc 1 (p - 1),
              (-1 : ℝ) ^ (j + k) / (j : ℝ) ^ k *
                (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re) := by
  have h := tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted hp hql 0
  simp only [Nat.add_zero, zero_add] at h
  have hrng : range (l - q + 1) = insert 0 (Icc 1 (l - q)) := by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [h, hrng, sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    one_mul, shiftedHarmonicSeries_zero hp, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1; refine sum_congr rfl fun j hj ↦ ?_
  rw [shiftedHarmonicSeries_eq_closed hp (mem_Icc.mp hj).1, shiftedHarmonicClosed_def]
  have hjp : -((-1 : ℝ) ^ j * (-1 : ℝ) ^ ((p : ℤ) - 1)) = (-1 : ℝ) ^ (j + p) := by
    rw [show ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) by omega, zpow_natCast, ← pow_add,
      show j + p = j + (p - 1) + 1 by omega, pow_succ]; ring
  have hsum_k : -(∑ k ∈ Icc 1 (p - 1), (-1 : ℝ) ^ j * ((-1 : ℝ) ^ (k - 1) / (j : ℝ) ^ k *
        (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re)) =
      ∑ k ∈ Icc 1 (p - 1), (-1 : ℝ) ^ (j + k) / (j : ℝ) ^ k *
        (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun k hk ↦ ?_
    rw [← show -((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - 1)) = (-1 : ℝ) ^ (j + k) by
      rw [← pow_add, show j + k = j + (k - 1) + 1 by have := (mem_Icc.mp hk).1; omega,
        pow_succ]; ring]; ring
  have h1 : -((-1 : ℝ) ^ j * ((-1 : ℝ) ^ ((p : ℤ) - 1) * (harmonic j : ℝ) / (j : ℝ) ^ p)) =
      (-1 : ℝ) ^ (j + p) * (harmonic j : ℝ) / (j : ℝ) ^ p := by rw [← hjp]; ring
  rw [← h1, ← hsum_k, ← mul_sum]; ring

/-! ### Diagonal Specializations $q = l$ -/

/-- Diagonal evaluation ($q = l$, $m \ge 1$, $p \ge 1$):
$\sum_{n=0}^\infty \frac{H_{n+1}^{(p, q)}}{(n + 1 + m)\binom{n + 1 + m + q}{q}} =
\frac{(-1)^{p-1} H_m}{m^p} +
\sum_{i=1}^{p-1} \frac{(-1)^{i-1}}{m^i}\,\mathrm{Re}\,\zeta(p + 1 - i)$, independent of $q$. -/
theorem tsum_genHyperharmonic_div_add_mul_choose_self {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (q : ℕ) :
    (∑' n : ℕ, genHyperharmonic (p : ℤ) (q : ℤ) (n + 1) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + q).choose q : ℝ))) =
      (-1 : ℝ) ^ (p - 1) * (harmonic m : ℝ) / (m : ℝ) ^ p +
        ∑ i ∈ Finset.Icc 1 (p - 1),
          (-1 : ℝ) ^ (i - 1) / (m : ℝ) ^ i * (riemannZeta (((p + 1 - i : ℕ) : ℂ))).re := by
  rw [tsum_genHyperharmonic_div_add_mul_choose hp le_rfl hm]; simp

/-- Diagonal evaluation ($q = l$, $p \ge 1$):
$\sum_{n=0}^\infty \frac{H_{n+1}^{(p, q)}}{(n + 1)\binom{n + 1 + q}{q}} =
\mathrm{Re}\,\zeta(p + 1)$, independent of $q$. -/
theorem tsum_genHyperharmonic_div_mul_choose_self {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    (∑' n : ℕ, genHyperharmonic (p : ℤ) (q : ℤ) (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + q).choose q : ℝ))) =
      (riemannZeta (((p + 1 : ℕ) : ℂ))).re := by
  rw [tsum_genHyperharmonic_div_mul_choose hp le_rfl]; simp

/-- Conway--Guy diagonal evaluation: for every $q \in \mathbb{N}$,
$\sum_{n=0}^\infty \frac{h_{n+1}^{(q)}}{(n + 1)\binom{n + 1 + q}{q}} = \frac{\pi^2}{6}$. -/
theorem tsum_hyperharmonic_div_mul_choose_self (q : ℕ) :
    (∑' n : ℕ, hyperharmonic q (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + q).choose q : ℝ))) = Real.pi ^ 2 / 6 := by
  simp_rw [← genHyperharmonic_one_left]
  simpa [riemannZeta_two_re] using tsum_genHyperharmonic_div_mul_choose_self (p := 1) le_rfl q

/-- Shifted Conway--Guy diagonal evaluation: for every $q \in \mathbb{N}$,
$\sum_{n=0}^\infty \frac{h_n^{(q)}}{(n + 1)\binom{n + 1 + q}{q}} = 1$. -/
theorem tsum_hyperharmonic_pred_div_mul_choose_self (q : ℕ) :
    (∑' n : ℕ, hyperharmonic q n /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + q).choose q : ℝ))) = 1 := by
  cases q with
  | zero =>
    let f : ℕ → ℝ := fun n ↦ hyperharmonic 0 n / (((n + 1 : ℕ) : ℝ) * ((n + 1 + 0).choose 0 : ℝ))
    have hf0 : f 0 = 0 := by simp [f]
    have hshift : HasSum (fun k : ℕ ↦ f (k + 1)) 1 := by
      have h := hasSum_one_div_nat_add_one_mul_add (m := 1) le_rfl
      rw [genHarmonic_one_left, Nat.cast_one, div_one] at h
      refine h.congr_fun fun k ↦ ?_
      dsimp only [f]
      rw [hyperharmonic_zero_left_succ, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      push_cast; field_simp
    have htot : HasSum f 1 := by
      rw [← hasSum_nat_add_iff' 1]; simpa [Finset.range_one, hf0] using hshift
    exact htot.tsum_eq
  | succ r =>
    have hstep : ∀ n : ℕ, hyperharmonic (r + 1) n =
        hyperharmonic (r + 1) (n + 1) - hyperharmonic r (n + 1) := fun n ↦ by
      simp_rw [← genHyperharmonic_one_left, Nat.cast_succ]
      linarith [genHyperharmonic_succ_right 1 (r : ℤ) n]
    have hs1 : Summable (fun n : ℕ ↦ hyperharmonic (r + 1) (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + (r + 1)).choose (r + 1) : ℝ))) := by
      simp_rw [← genHyperharmonic_one_left]
      exact summable_genHyperharmonic_div_mul_choose (p := 1) le_rfl le_rfl
    have hs2 : Summable (fun n : ℕ ↦ hyperharmonic r (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + (r + 1)).choose (r + 1) : ℝ))) := by
      simp_rw [← genHyperharmonic_one_left]
      exact summable_genHyperharmonic_div_mul_choose (p := 1) le_rfl (Nat.le_succ r)
    have hcongr : (fun n : ℕ ↦ hyperharmonic (r + 1) n /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + (r + 1)).choose (r + 1) : ℝ))) =
        fun n : ℕ ↦ hyperharmonic (r + 1) (n + 1) /
            (((n + 1 : ℕ) : ℝ) * ((n + 1 + (r + 1)).choose (r + 1) : ℝ)) -
          hyperharmonic r (n + 1) /
            (((n + 1 : ℕ) : ℝ) * ((n + 1 + (r + 1)).choose (r + 1) : ℝ)) := by
      ext n; rw [hstep n, sub_div]
    have hv2 : (∑' n : ℕ, hyperharmonic r (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + (r + 1)).choose (r + 1) : ℝ))) =
        Real.pi ^ 2 / 6 - 1 := by
      simp_rw [← genHyperharmonic_one_left]
      have h := tsum_genHyperharmonic_div_mul_choose (p := 1) le_rfl (Nat.le_succ r)
      simp only [Nat.cast_one] at h; rw [h]; simp [riemannZeta_two_re]
    rw [hcongr, hs1.tsum_sub hs2, tsum_hyperharmonic_div_mul_choose_self (r + 1), hv2]; ring

end Papers.arxiv_2006_00620
