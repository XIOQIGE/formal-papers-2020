module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor J. W. Guo, Ji-Cai Liu, Michael J.
   Schlosser, "An extension of a supercongruence of Long and Ramakrishna", arXiv:2012.13672,
   https://arxiv.org/abs/2012.13672v1, DOI: https://doi.org/10.1090/proc/16179. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_13672.Theorem2Gamma

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extension of Long and Ramakrishna's Supercongruence (`arXiv:2012.13672v1`)

Formalization of the second main supercongruence (, `\eqref{eq:thm2}`) and its
$r = 1$ and $r = -1$ specializations in Section 1 (lines 195–197) of Victor J. W. Guo, Ji-Cai Liu,
and Michael J. Schlosser, *An extension of a supercongruence of Long and Ramakrishna*
(`arXiv:2012.13672v1`):

1. **Main modulo-$p^5$ supercongruence (`theorem2_supercongruence`)**: verifies the $p = 2, r = 1$
   boundary case directly and combines `theorem2_pochhammer_supercongruence` with
   `theorem2_pochhammer_ratio_mod_p` for odd primes.
2. **Section 1 specialization corollaries and concrete witnesses**: deduces the $p \equiv 5 \pmod 6$
   case of Long and Ramakrishna's supercongruence modulo $p^5$
   (`theorem2_cor_long_ramakrishna_mod_five`) and the $p \equiv 1 \pmod 6$ case of Liu's
   supercongruence modulo $p^5$ (`theorem2_cor_liu_mod_five`), together with concrete witnesses at
   $(r, p) = (1, 5)$, $(r, p) = (-1, 7)$, and $(r, p) = (-2, 5)$.

## Main declarations

- `Papers.arxiv_2012_13672.theorem2_supercongruence`
- `Papers.arxiv_2012_13672.theorem2_cor_long_ramakrishna_mod_five`
- `Papers.arxiv_2012_13672.theorem2_cor_liu_mod_five`
- `Papers.arxiv_2012_13672.theorem2_supercongruence_witness_five`
- `Papers.arxiv_2012_13672.theorem2_supercongruence_witness_seven`
- `Papers.arxiv_2012_13672.theorem2_supercongruence_witness_neg_two_five`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  `\eqref{eq:thm2}`, `\eqref{eq:d2}`, `\eqref{a-1}`, lines 195–197):
  `theorem2_supercongruence`, `theorem2_cor_long_ramakrishna_mod_five`,
  `theorem2_cor_liu_mod_five`, `theorem2_supercongruence_witness_five`,
  `theorem2_supercongruence_witness_seven`, `theorem2_supercongruence_witness_neg_two_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open Finset Polynomial
open scoped Nat

/-- **Truncated hypergeometric supercongruence modulo $p^5$**: for every integer $r \le 1$ coprime
to $3$ and every prime $p$ satisfying $p \equiv -r \pmod 3$ and $p \ge 3 - r$,
$\sum_{k = 0}^{p - 1} (6 k + r) \left(\frac{(r / 3)_k}{k!}\right)^6 \equiv
\frac{(-1)^{r + 1} 80 r p^4}{81} \cdot
\frac{\Gamma_p(1 + r / 3)^2}{\Gamma_p(1 + 2 r / 3)^3 \Gamma_p(1 - r / 3)^4}
\sum_{k = 0}^{1 - r} \frac{(r - 1)_k (r / 3)_k^3}{(1)_k (2 r / 3)_k^3} \pmod{p^5}$. -/
theorem theorem2_supercongruence {r : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hr_le : r ≤ 1) (hr_coprime : Int.gcd r 3 = 1)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    ‖(theorem2Sum r p : ℚ_[p]) -
      (((-1 : ℚ) ^ (r + 1) * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81 * theorem2RhsSum r : ℚ) : ℚ_[p]) *
        ((PadicInt.moritaGamma (p := p)
            (PadicInt.liftRat (1 + (r : ℚ) / 3)
              (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd hr_coprime hp_mod)
                (n := 3 + r) (by push_cast; ring))) : ℚ_[p]) ^ 2 /
          ((PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
                (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd hr_coprime hp_mod)
                  (n := 3 + 2 * r) (by push_cast; ring))) : ℚ_[p]) ^ 3 *
            (PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 - (r : ℚ) / 3)
                (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd hr_coprime hp_mod)
                  (n := 3 - r) (by push_cast; ring))) : ℚ_[p]) ^ 4))‖ ≤
      (p : ℝ) ^ (-5 : ℤ) := by
  let G : ℚ_[p] :=
    (PadicInt.moritaGamma (p := p)
        (PadicInt.liftRat (1 + (r : ℚ) / 3)
          (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd hr_coprime hp_mod)
            (n := 3 + r) (by push_cast; ring))) : ℚ_[p]) ^ 2 /
      ((PadicInt.moritaGamma (p := p)
          (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
            (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd hr_coprime hp_mod)
              (n := 3 + 2 * r) (by push_cast; ring))) : ℚ_[p]) ^ 3 *
        (PadicInt.moritaGamma (p := p)
          (PadicInt.liftRat (1 - (r : ℚ) / 3)
            (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd hr_coprime hp_mod)
              (n := 3 - r) (by push_cast; ring))) : ℚ_[p]) ^ 4)
  change ‖(theorem2Sum r p : ℚ_[p]) -
    (((-1 : ℚ) ^ (r + 1) * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81 * theorem2RhsSum r : ℚ) : ℚ_[p]) *
      G‖ ≤ (p : ℝ) ^ (-5 : ℤ)
  by_cases hp2 : p = 2
  · subst hp2
    have hr1 : r = 1 := by omega
    subst hr1
    have hval : theorem2Sum 1 2 = 736 / 729 := by
      rw [theorem2Sum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        ascPochhammer_one, ascPochhammer_zero]; norm_num
    have hlhs_norm : ‖(theorem2Sum 1 2 : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-5 : ℤ) := by
      rw [hval]
      have hden : ¬ 2 ∣ (736 / 729 : ℚ).den := by norm_num
      exact (PadicInt.pow_p_dvd_liftRat_iff_norm_le hden 5).mp
        ((PadicInt.pow_p_dvd_liftRat_iff hden 5).mpr (by norm_num))
    have hpref_norm : ‖(((-1 : ℚ) ^ ((1 : ℤ) + 1) * 80 * (1 : ℚ) * (2 : ℚ) ^ 4 / 81 *
        theorem2RhsSum 1 : ℚ) : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-5 : ℤ) := by
      rw [theorem2RhsSum_one]
      have hEq : (-1 : ℚ) ^ ((1 : ℤ) + 1) * 80 * 1 * 2 ^ 4 / 81 * 1 = 1280 / 81 := by norm_num
      rw [hEq]
      have hden : ¬ 2 ∣ (1280 / 81 : ℚ).den := by norm_num
      exact (PadicInt.pow_p_dvd_liftRat_iff_norm_le hden 5).mp
        ((PadicInt.pow_p_dvd_liftRat_iff hden 5).mpr (by norm_num))
    have hgamma_norm : ‖G‖ = 1 := by
      dsimp only [G]
      simp only [norm_div, norm_mul, norm_pow, PadicInt.norm_coe, PadicInt.norm_moritaGamma]
      norm_num
    have hrhs_norm :
        ‖((((-1 : ℚ) ^ ((1 : ℤ) + 1) * 80 * (1 : ℚ) * (2 : ℚ) ^ 4 / 81 *
            theorem2RhsSum 1 : ℚ) : ℚ_[2]) * G)‖ ≤ (2 : ℝ) ^ (-5 : ℤ) := by
      rw [norm_mul, hgamma_norm, mul_one]; exact hpref_norm
    rw [sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le hlhs_norm (by rw [norm_neg]; exact hrhs_norm))
  · let n : ℕ := ((2 * (p : ℤ) - r) / 3).toNat
    let mIdx : ℕ := (((p : ℤ) - 2 * r - 3) / 3).toNat
    let kIdx : ℕ := (((p : ℤ) + r) / 3).toNat
    let pochRat : ℚ := (ascPochhammer ℚ (n - 1)).eval (1 + (r : ℚ) / 3) *
      ((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 *
      ((ascPochhammer ℚ kIdx).eval 1) ^ 3 /
      ((ascPochhammer ℚ n).eval 1) ^ 4
    have hstep1 : ‖(theorem2Sum r p : ℚ_[p]) -
        ((((-1 : ℚ) ^ n * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81) * pochRat *
          theorem2RhsSum r : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-5 : ℤ) :=
      norm_sub_le_of_qModEq (e := 5) (by omega)
        (theorem2_pochhammer_supercongruence hr_le hr_coprime hp.out hp2 hp_mod hp_ge)
    have hstep2 : ‖(pochRat : ℚ_[p]) - (-1 : ℚ_[p]) ^ ((n : ℤ) + r + 1) * G‖ ≤
        (p : ℝ) ^ (-1 : ℤ) :=
      theorem2_pochhammer_ratio_mod_p (p := p) hp2 hr_le hr_coprime hp_mod hp_ge
    obtain ⟨_, _, s4R, hs4R_val, _⟩ :=
      liu_seven_six_rhs_four_three_mod_p hr_le hr_coprime hp.out hp_mod hp_ge
    have hp3 : p ≠ 3 := prime_ne_three_of_dvd hr_coprime hp_mod
    have h3cop := coprime_three_of_ne_three hp.out hp3
    have h81 : (81 : ℕ).Coprime p := by
      simpa only [show (81 : ℕ) = 3 ^ 4 by decide] using h3cop.pow_left 4
    have h80r_mem : 80 * (r : ℚ) / 81 ∈ Rat.pLocalSubring p := by
      have h : (((80 * r : ℤ) : ℚ) / ((81 : ℕ) : ℚ)) ∈ Rat.pLocalSubring p :=
        Rat.mem_pLocalSubring_iff.mpr
          (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide) h81 rfl).1
      simpa only [Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] using h
    have hcoeff_mem : (80 * (r : ℚ) / 81 * theorem2RhsSum r) ∈ Rat.pLocalSubring p := by
      rw [← hs4R_val]; exact Subring.mul_mem _ h80r_mem s4R.2
    have hcoeff_norm : ‖((80 * (r : ℚ) / 81 * theorem2RhsSum r : ℚ) : ℚ_[p])‖ ≤ 1 :=
      Padic.norm_rat_le_one (hp.out.coprime_iff_not_dvd.mp
        (Rat.isModIntegral_iff.mp (Rat.mem_pLocalSubring_iff.mp hcoeff_mem)).symm)
    have hsgn_prod : (-1 : ℚ_[p]) ^ n * (-1 : ℚ_[p]) ^ ((n : ℤ) + r + 1) =
        (-1 : ℚ_[p]) ^ (r + 1) := by
      rw [← zpow_natCast (-1 : ℚ_[p]) n, ← zpow_add₀ (by norm_num : (-1 : ℚ_[p]) ≠ 0),
        show (n : ℤ) + ((n : ℤ) + r + 1) = 2 * (n : ℤ) + (r + 1) by ring,
        zpow_add₀ (by norm_num), zpow_mul]; norm_num
    have hstep2_scaled :
        ‖((((-1 : ℚ) ^ n * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81) * pochRat *
            theorem2RhsSum r : ℚ) : ℚ_[p]) -
          ((((-1 : ℚ) ^ (r + 1) * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81 *
            theorem2RhsSum r : ℚ) : ℚ_[p]) * G)‖ ≤ (p : ℝ) ^ (-5 : ℤ) := by
      have hfac :
          ((((-1 : ℚ) ^ n * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81) * pochRat *
              theorem2RhsSum r : ℚ) : ℚ_[p]) -
            ((((-1 : ℚ) ^ (r + 1) * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81 *
              theorem2RhsSum r : ℚ) : ℚ_[p]) * G) =
          (-1 : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ 4 *
            ((80 * (r : ℚ) / 81 * theorem2RhsSum r : ℚ) : ℚ_[p]) *
            ((pochRat : ℚ_[p]) - (-1 : ℚ_[p]) ^ ((n : ℤ) + r + 1) * G) := by
        push_cast
        linear_combination
          ((80 : ℚ_[p]) * (r : ℚ_[p]) * (p : ℚ_[p]) ^ 4 / 81 * (theorem2RhsSum r : ℚ_[p]) * G) *
            hsgn_prod
      rw [hfac, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, Padic.norm_p]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      have hpow4 : ((p : ℝ)⁻¹) ^ 4 = (p : ℝ) ^ (-4 : ℤ) := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]; norm_num
      rw [hpow4]
      calc (p : ℝ) ^ (-4 : ℤ) * ‖((80 * (r : ℚ) / 81 * theorem2RhsSum r : ℚ) : ℚ_[p])‖ *
              ‖(pochRat : ℚ_[p]) - (-1 : ℚ_[p]) ^ ((n : ℤ) + r + 1) * G‖
          = (p : ℝ) ^ (-4 : ℤ) *
              (‖((80 * (r : ℚ) / 81 * theorem2RhsSum r : ℚ) : ℚ_[p])‖ *
                ‖(pochRat : ℚ_[p]) - (-1 : ℚ_[p]) ^ ((n : ℤ) + r + 1) * G‖) := by ring
        _ ≤ (p : ℝ) ^ (-4 : ℤ) * (1 * (p : ℝ) ^ (-1 : ℤ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcoeff_norm hstep2 (norm_nonneg _) zero_le_one) (by positivity)
        _ = (p : ℝ) ^ (-5 : ℤ) := by
            rw [one_mul, ← zpow_add₀ hp_pos.ne']; norm_num
    rw [show (theorem2Sum r p : ℚ_[p]) -
          (((-1 : ℚ) ^ (r + 1) * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81 * theorem2RhsSum r : ℚ) : ℚ_[p]) *
            G =
        ((theorem2Sum r p : ℚ_[p]) -
          ((((-1 : ℚ) ^ n * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81) * pochRat *
            theorem2RhsSum r : ℚ) : ℚ_[p])) +
        (((((-1 : ℚ) ^ n * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81) * pochRat *
            theorem2RhsSum r : ℚ) : ℚ_[p]) -
          (((-1 : ℚ) ^ (r + 1) * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81 * theorem2RhsSum r : ℚ) : ℚ_[p]) *
            G) by ring]
    exact (Padic.nonarchimedean _ _).trans (max_le hstep1 hstep2_scaled)

/-- **Specialization at $r = 1$ ($p \equiv 5 \pmod 6$)**: recovers the $p \equiv 5 \pmod 6$ case
of Long and Ramakrishna's supercongruence modulo $p^5$,
$\sum_{k = 0}^{p - 1} (6 k + 1) \left(\frac{(1 / 3)_k}{k!}\right)^6 \equiv
-\frac{10}{27} p^4 \Gamma_p(1 / 3)^9 \pmod{p^5}$. -/
theorem theorem2_cor_long_ramakrishna_mod_five {p : ℕ} [hp : Fact p.Prime] (hp6 : p % 6 = 5) :
    ‖(theorem2Sum 1 p : ℚ_[p]) -
      ((-(10 : ℚ) / 27 * (p : ℚ) ^ 4 : ℚ) : ℚ_[p]) *
        (PadicInt.moritaGamma (p := p)
          (PadicInt.liftRat (1 / 3 : ℚ)
            (not_dvd_den_div_three hp.out (by omega : p ≠ 3) (n := 1) (by norm_num))) : ℚ_[p]) ^
          9‖ ≤ (p : ℝ) ^ (-5 : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp_mod : (3 : ℤ) ∣ (p : ℤ) + 1 := ⟨((p + 1) / 3 : ℕ), by omega⟩
  have hmain := theorem2_supercongruence (r := 1) (p := p) le_rfl (by decide) hp_mod (by omega)
  have hd1 := not_dvd_den_div_three hp.out hp3 (q := (1 / 3 : ℚ)) (n := 1) (by norm_num)
  have hd2 := not_dvd_den_div_three hp.out hp3 (q := (2 / 3 : ℚ)) (n := 2) (by norm_num)
  have hu1 : IsUnit (PadicInt.liftRat (1 / 3 : ℚ) hd1) := by
    rw [PadicInt.isUnit_liftRat_iff]; norm_num [hp.out.ne_one]
  have hu2 : IsUnit (PadicInt.liftRat (2 / 3 : ℚ) hd2) := by
    rw [PadicInt.isUnit_liftRat_iff]
    rw [show ((2 / 3 : ℚ).num.natAbs : ℕ) = 2 by norm_num]
    exact fun h ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.out.ne_one)
  have hg43 : PadicInt.moritaGamma (p := p)
      (PadicInt.liftRat (1 + ((1 : ℤ) : ℚ) / 3)
        (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd (r := 1) (by decide) hp_mod)
          (n := 3 + 1) (by push_cast; ring))) =
      -PadicInt.liftRat (1 / 3 : ℚ) hd1 *
        PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) := by
    rw [← PadicInt.moritaGamma_add_one_of_isUnit hu1]
    congr 1; apply PadicInt.ext; simp; ring
  have hg53 : PadicInt.moritaGamma (p := p)
      (PadicInt.liftRat (1 + 2 * ((1 : ℤ) : ℚ) / 3)
        (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd (r := 1) (by decide) hp_mod)
          (n := 3 + 2 * 1) (by push_cast; ring))) =
      -PadicInt.liftRat (2 / 3 : ℚ) hd2 *
        PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) := by
    rw [← PadicInt.moritaGamma_add_one_of_isUnit hu2]
    congr 1; apply PadicInt.ext; simp; ring
  have hg23_eq : PadicInt.moritaGamma (p := p)
      (PadicInt.liftRat (1 - ((1 : ℤ) : ℚ) / 3)
        (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd (r := 1) (by decide) hp_mod)
          (n := 3 - 1) (by push_cast; ring))) =
      PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) := by
    congr 1; apply PadicInt.ext; simp; norm_num
  have hrefl : PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) *
      PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) = 1 := by
    have h := moritaGamma_one_third_mul_two_third hp2 hp3 (a := (p + 1) / 3)
      (by omega) (by omega) ⟨1, by omega⟩
    have heven : Even ((p + 1) / 3) := ⟨(p + 1) / 6, by omega⟩
    rwa [heven.neg_one_pow] at h
  have hreflQ : (PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℚ_[p]) *
      (PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℚ_[p]) = 1 := by
    simpa [PadicInt.coe_mul, PadicInt.coe_one] using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hrefl
  have h13_ne : (PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℚ_[p]) ≠ 0 :=
    PadicInt.coe_moritaGamma_ne_zero _
  have hg23_inv : (PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℚ_[p]) =
      (PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℚ_[p])⁻¹ :=
    eq_inv_of_mul_eq_one_right hreflQ
  rw [hg43, hg53, hg23_eq, theorem2RhsSum_one] at hmain
  have hEq :
      ((((-1 : ℚ) ^ ((1 : ℤ) + 1) * 80 * ((1 : ℤ) : ℚ) * (p : ℚ) ^ 4 / 81 * 1 : ℚ) : ℚ_[p]) *
        ((((-PadicInt.liftRat (1 / 3 : ℚ) hd1 *
            PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℤ_[p]) : ℚ_[p]) ^ 2) /
          ((((-PadicInt.liftRat (2 / 3 : ℚ) hd2 *
              PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℤ_[p]) : ℚ_[p]) ^ 3) *
            ((PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℚ_[p]) ^ 4)))) =
      ((-(10 : ℚ) / 27 * (p : ℚ) ^ 4 : ℚ) : ℚ_[p]) *
        (PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℚ_[p]) ^ 9 := by
    push_cast [PadicInt.coe_liftRat]; rw [hg23_inv]; field_simp [h13_ne]; ring
  rwa [hEq] at hmain

/-- **Specialization at $r = -1$ ($p \equiv 1 \pmod 6$)**: recovers the $p \equiv 1 \pmod 6$ case
of Liu's supercongruence modulo $p^5$,
$\sum_{k = 0}^{p - 1} (6 k - 1) \left(\frac{(-1 / 3)_k}{k!}\right)^6 \equiv
140 p^4 \Gamma_p(2 / 3)^9 \pmod{p^5}$. -/
theorem theorem2_cor_liu_mod_five {p : ℕ} [hp : Fact p.Prime] (hp6 : p % 6 = 1) :
    ‖(theorem2Sum (-1) p : ℚ_[p]) -
      ((140 * (p : ℚ) ^ 4 : ℚ) : ℚ_[p]) *
        (PadicInt.moritaGamma (p := p)
          (PadicInt.liftRat (2 / 3 : ℚ)
            (not_dvd_den_div_three hp.out (by omega : p ≠ 3) (n := 2) (by norm_num))) : ℚ_[p]) ^
          9‖ ≤ (p : ℝ) ^ (-5 : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp_ge7 : 7 ≤ p := by have := hp.out.two_le; omega
  have hp_mod : (3 : ℤ) ∣ (p : ℤ) + (-1) := ⟨((p - 1) / 3 : ℕ), by omega⟩
  have hmain := theorem2_supercongruence (r := -1) (p := p) (by omega) (by decide) hp_mod (by omega)
  have hd1 := not_dvd_den_div_three hp.out hp3 (q := (1 / 3 : ℚ)) (n := 1) (by norm_num)
  have hd2 := not_dvd_den_div_three hp.out hp3 (q := (2 / 3 : ℚ)) (n := 2) (by norm_num)
  have hu1 : IsUnit (PadicInt.liftRat (1 / 3 : ℚ) hd1) := by
    rw [PadicInt.isUnit_liftRat_iff]; norm_num [hp.out.ne_one]
  have hg23_eq : PadicInt.moritaGamma (p := p)
      (PadicInt.liftRat (1 + ((-1 : ℤ) : ℚ) / 3)
        (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd (r := -1) (by decide) hp_mod)
          (n := 3 + (-1)) (by push_cast; ring))) =
      PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) := by
    congr 1; apply PadicInt.ext; simp; norm_num
  have hg13_eq : PadicInt.moritaGamma (p := p)
      (PadicInt.liftRat (1 + 2 * ((-1 : ℤ) : ℚ) / 3)
        (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd (r := -1) (by decide) hp_mod)
          (n := 3 + 2 * (-1)) (by push_cast; ring))) =
      PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) := by
    congr 1; apply PadicInt.ext; simp; norm_num
  have hg43 : PadicInt.moritaGamma (p := p)
      (PadicInt.liftRat (1 - ((-1 : ℤ) : ℚ) / 3)
        (not_dvd_den_div_three hp.out (prime_ne_three_of_dvd (r := -1) (by decide) hp_mod)
          (n := 3 - (-1)) (by push_cast; ring))) =
      -PadicInt.liftRat (1 / 3 : ℚ) hd1 *
        PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) := by
    rw [← PadicInt.moritaGamma_add_one_of_isUnit hu1]
    congr 1; apply PadicInt.ext; simp; ring
  have hrefl : PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) *
      PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) = -1 := by
    have h := moritaGamma_one_third_mul_two_third hp2 hp3 (a := (2 * p + 1) / 3)
      (by omega) (by omega) ⟨2, by omega⟩
    have hodd : Odd ((2 * p + 1) / 3) := ⟨(p - 1) / 3, by omega⟩
    rwa [hodd.neg_one_pow] at h
  have hreflQ : (PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℚ_[p]) *
      (PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℚ_[p]) = -1 := by
    simpa [PadicInt.coe_mul, PadicInt.coe_neg, PadicInt.coe_one] using
      congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hrefl
  have h23_ne : (PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℚ_[p]) ≠ 0 :=
    PadicInt.coe_moritaGamma_ne_zero _
  have hg13_inv : (PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℚ_[p]) =
      -(PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℚ_[p])⁻¹ := by
    have h := eq_inv_of_mul_eq_one_left
      (by linear_combination -hreflQ :
        (-(PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℚ_[p])) *
          (PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℚ_[p]) = 1)
    linear_combination -h
  rw [hg23_eq, hg13_eq, hg43, theorem2RhsSum_neg_one] at hmain
  have hEq :
      ((((-1 : ℚ) ^ ((-1 : ℤ) + 1) * 80 * ((-1 : ℤ) : ℚ) * (p : ℚ) ^ 4 / 81 *
          (7 / 4) : ℚ) : ℚ_[p]) *
        (((PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℚ_[p]) ^ 2) /
          (((PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℚ_[p]) ^ 3) *
            (((-PadicInt.liftRat (1 / 3 : ℚ) hd1 *
              PadicInt.moritaGamma (PadicInt.liftRat (1 / 3 : ℚ) hd1) : ℤ_[p]) : ℚ_[p]) ^ 4)))) =
      ((140 * (p : ℚ) ^ 4 : ℚ) : ℚ_[p]) *
        (PadicInt.moritaGamma (PadicInt.liftRat (2 / 3 : ℚ) hd2) : ℚ_[p]) ^ 9 := by
    push_cast [PadicInt.coe_liftRat]; rw [hg13_inv]; field_simp [h23_ne]; ring
  rwa [hEq] at hmain

section Witnesses

/-- Local primality instance for concrete $5$-adic witnesses. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Local primality instance for concrete $7$-adic witnesses. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete intended-domain witness for `theorem2_supercongruence` at `r = 1, p = 5`
(in its Long–Ramakrishna specialization form). -/
theorem theorem2_supercongruence_witness_five :
    ‖(theorem2Sum 1 5 : ℚ_[5]) -
      ((-(10 : ℚ) / 27 * (5 : ℚ) ^ 4 : ℚ) : ℚ_[5]) *
        (PadicInt.moritaGamma (p := 5)
          (PadicInt.liftRat (1 / 3 : ℚ)
            (not_dvd_den_div_three (by decide) (by decide) (n := 1) (by norm_num))) : ℚ_[5]) ^
          9‖ ≤ (5 : ℝ) ^ (-5 : ℤ) :=
  theorem2_cor_long_ramakrishna_mod_five (p := 5) (by decide)

/-- Concrete intended-domain witness for `theorem2_supercongruence` at `r = -1, p = 7`
(in its Liu specialization form). -/
theorem theorem2_supercongruence_witness_seven :
    ‖(theorem2Sum (-1) 7 : ℚ_[7]) -
      ((140 * (7 : ℚ) ^ 4 : ℚ) : ℚ_[7]) *
        (PadicInt.moritaGamma (p := 7)
          (PadicInt.liftRat (2 / 3 : ℚ)
            (not_dvd_den_div_three (by decide) (by decide) (n := 2) (by norm_num))) : ℚ_[7]) ^
          9‖ ≤ (7 : ℝ) ^ (-5 : ℤ) :=
  theorem2_cor_liu_mod_five (p := 7) (by decide)

/-- Direct intended-domain witness for `theorem2_supercongruence` with even negative $r = -2$ and
$p = 5$ (exercising $1 - r = 3$ terms in `theorem2RhsSum`). -/
theorem theorem2_supercongruence_witness_neg_two_five :
    ‖(theorem2Sum (-2) 5 : ℚ_[5]) -
      (((-1 : ℚ) ^ ((-2 : ℤ) + 1) * 80 * ((-2 : ℤ) : ℚ) * (5 : ℚ) ^ 4 / 81 *
          theorem2RhsSum (-2) : ℚ) : ℚ_[5]) *
        ((PadicInt.moritaGamma (p := 5)
            (PadicInt.liftRat (1 + ((-2 : ℤ) : ℚ) / 3)
              (not_dvd_den_div_three (by decide) (prime_ne_three_of_dvd (r := -2) (by decide)
                ⟨1, by norm_num⟩) (n := 3 + (-2)) (by push_cast; ring))) : ℚ_[5]) ^ 2 /
          ((PadicInt.moritaGamma (p := 5)
              (PadicInt.liftRat (1 + 2 * ((-2 : ℤ) : ℚ) / 3)
                (not_dvd_den_div_three (by decide) (prime_ne_three_of_dvd (r := -2) (by decide)
                  ⟨1, by norm_num⟩) (n := 3 + 2 * (-2)) (by push_cast; ring))) : ℚ_[5]) ^ 3 *
            (PadicInt.moritaGamma (p := 5)
              (PadicInt.liftRat (1 - ((-2 : ℤ) : ℚ) / 3)
                (not_dvd_den_div_three (by decide) (prime_ne_three_of_dvd (r := -2) (by decide)
                  ⟨1, by norm_num⟩) (n := 3 - (-2)) (by push_cast; ring))) : ℚ_[5]) ^ 4))‖ ≤
      (5 : ℝ) ^ (-5 : ℤ) :=
  theorem2_supercongruence (r := -2) (p := 5) (by decide) (by decide)
    ⟨1, by norm_num⟩ (by norm_num)

end Witnesses

end Papers.arxiv_2012_13672
