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

public import Papers.arxiv_2012_13672.Theorem2Cyclotomic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Morita $p$-Adic Gamma Conversion for Theorem 2 (`arXiv:2012.13672v1`)

Section 3 Morita $p$-adic Gamma conversion (`\eqref{new-8}`) of Victor J. W. Guo, Ji-Cai Liu,
and Michael J. Schlosser, *An extension of a supercongruence of Long and Ramakrishna*
(`arXiv:2012.13672v1`):

1. **`theorem2_pochhammer_ratio_mod_p`**: converts the rational Pochhammer ratio from
   `theorem2_pochhammer_supercongruence` modulo $p$ in $\mathbb{Q}_p$ into
   $(-1)^{n + r + 1} \frac{\Gamma_p(1 + r / 3)^2}{\Gamma_p(1 + 2 r / 3)^3 \Gamma_p(1 - r / 3)^4}$.
2. **`moritaGamma_one_third_mul_two_third`**: reflection formula helper for
   $\Gamma_p(1/3)\Gamma_p(2/3)$ used in the $r = 1$ and $r = -1$ specializations.

## Main declarations

- `Papers.arxiv_2012_13672.theorem2_pochhammer_ratio_mod_p`
- `Papers.arxiv_2012_13672.moritaGamma_one_third_mul_two_third`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  `\eqref{new-8}`):
  `theorem2_pochhammer_ratio_mod_p`, `moritaGamma_one_third_mul_two_third`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open Finset Polynomial
open scoped Nat

private lemma thm2_index_arith {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_cop : Int.gcd r 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let n := ((2 * (p : ℤ) - r) / 3).toNat
    let mIdx := (((p : ℤ) - 2 * r - 3) / 3).toNat
    let kIdx := (((p : ℤ) + r) / 3).toNat
    3 * (n : ℤ) = 2 * (p : ℤ) - r ∧
    3 * (mIdx : ℤ) = (p : ℤ) - 2 * r - 3 ∧
    3 * (kIdx : ℤ) = (p : ℤ) + r ∧
    0 < n ∧ n < p ∧ mIdx + 1 + kIdx = n ∧ p ≠ 3 := by
  obtain ⟨h3n, _, hn_pos, hn_lt, _, _, hp3⟩ := thm2_arith hr_le hr_cop hp hp_mod hp_ge
  obtain ⟨h3mIdx, h3kIdx, hsplit⟩ := thm2_arith_odd hr_le hr_cop hp hp2 hp_mod hp_ge
  exact ⟨h3n, h3mIdx, h3kIdx, hn_pos, hn_lt, hsplit, hp3⟩

private lemma thm2_poch_factors_not_dvd {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_cop : Int.gcd r 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let n := ((2 * (p : ℤ) - r) / 3).toNat
    let mIdx := (((p : ℤ) - 2 * r - 3) / 3).toNat
    (∀ j < n - 1, ¬ (p : ℤ) ∣ 3 + r + 3 * (j : ℤ)) ∧
    (∀ j < mIdx, ¬ (p : ℤ) ∣ 3 + 2 * r + 3 * (j : ℤ)) := by
  intro n mIdx
  obtain ⟨h3n, h3mIdx, _, _, _, _, _⟩ := thm2_index_arith hr_le hr_cop hp hp2 hp_mod hp_ge
  have h3nr : ¬ (3 : ℤ) ∣ r := three_not_dvd_of_gcd hr_cop
  constructor
  · intro j hj ⟨q, hq⟩
    have hlo' : -(p : ℤ) < 3 + r + 3 * (j : ℤ) := by omega
    have hhi' : 3 + r + 3 * (j : ℤ) < 2 * (p : ℤ) := by omega
    have hq01 : q = 0 ∨ q = 1 := by
      by_contra hnot
      rcases le_or_gt q (-1) with hle | hgt
      · have : (p : ℤ) * q ≤ -(p : ℤ) := by nlinarith
        linarith
      · have : 2 ≤ q := by omega
        have : 2 * (p : ℤ) ≤ (p : ℤ) * q := by nlinarith
        linarith
    rcases hq01 with rfl | rfl
    · rw [mul_zero] at hq; exact h3nr ⟨-(1 + (j : ℤ)), by linarith⟩
    · obtain ⟨u, hu⟩ := hp_mod
      have h3_2r : (3 : ℤ) ∣ 2 * r := ⟨u - 1 - (j : ℤ), by linarith⟩
      exact h3nr (by omega)
  · intro j hj ⟨q, hq⟩
    have hlo' : -2 * (p : ℤ) < 3 + 2 * r + 3 * (j : ℤ) := by omega
    have hhi' : 3 + 2 * r + 3 * (j : ℤ) < (p : ℤ) := by omega
    have hq01 : q = -1 ∨ q = 0 := by
      by_contra hnot
      rcases le_or_gt q (-2) with hle | hgt
      · have : (p : ℤ) * q ≤ -2 * (p : ℤ) := by nlinarith
        linarith
      · have : 1 ≤ q := by omega
        have : (p : ℤ) ≤ (p : ℤ) * q := by nlinarith
        linarith
    rcases hq01 with rfl | rfl
    · obtain ⟨u, hu⟩ := hp_mod
      exact h3nr ⟨-(u + 1 + (j : ℤ)), by linarith⟩
    · rw [mul_zero] at hq; exact h3nr (by omega)

/-- **Morita $p$-adic Gamma congruence modulo $p$**: for an odd prime $p$ and integer $r \le 1$
with $\gcd(r, 3) = 1$, $3 \mid p + r$, and $3 - r \le p$, the rational Pochhammer ratio
$\frac{(1 + r / 3)_{n - 1} (1 + 2 r / 3)_{(p - 2 r - 3) / 3}^3 (1)_{(p + r) / 3}^3}{(1)_n^4}$
agrees modulo $p$ in $\mathbb{Q}_p$ with
$(-1)^{n + r + 1} \frac{\Gamma_p(1 + r / 3)^2}{\Gamma_p(1 + 2 r / 3)^3 \Gamma_p(1 - r / 3)^4}$. -/
theorem theorem2_pochhammer_ratio_mod_p {r : ℤ} {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr_le : r ≤ 1) (hr_coprime : Int.gcd r 3 = 1)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let n : ℕ := ((2 * (p : ℤ) - r) / 3).toNat
    let mIdx : ℕ := (((p : ℤ) - 2 * r - 3) / 3).toNat
    let kIdx : ℕ := (((p : ℤ) + r) / 3).toNat
    ‖(((ascPochhammer ℚ (n - 1)).eval (1 + (r : ℚ) / 3) *
        ((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 *
        ((ascPochhammer ℚ kIdx).eval 1) ^ 3 /
        ((ascPochhammer ℚ n).eval 1) ^ 4 : ℚ) : ℚ_[p]) -
      (-1 : ℚ_[p]) ^ ((n : ℤ) + r + 1) *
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
      (p : ℝ) ^ (-1 : ℤ) := by
  intro n mIdx kIdx
  obtain ⟨h3n, h3mIdx, h3kIdx, hn_pos, hn_lt, hsplit_n, hp3⟩ :=
    thm2_index_arith hr_le hr_coprime hp.out hp2 hp_mod hp_ge
  obtain ⟨hnd1, hnd2⟩ := thm2_poch_factors_not_dvd hr_le hr_coprime hp.out hp2 hp_mod hp_ge
  have hp_ndvd_3 : ¬ p ∣ 3 :=
    hp.out.coprime_iff_not_dvd.mp (coprime_three_of_ne_three hp.out hp3).symm
  have hd_1r3 := not_dvd_den_div_three hp.out hp3 (q := 1 + (r : ℚ) / 3) (n := 3 + r)
    (by push_cast; ring)
  have hd_12r3 := not_dvd_den_div_three hp.out hp3 (q := 1 + 2 * (r : ℚ) / 3) (n := 3 + 2 * r)
    (by push_cast; ring)
  have hd_1mr3 := not_dvd_den_div_three hp.out hp3 (q := 1 - (r : ℚ) / 3) (n := 3 - r)
    (by push_cast; ring)
  have hd_2p3 := not_dvd_den_div_three hp.out hp3 (q := 2 * (p : ℚ) / 3) (n := 2 * (p : ℤ))
    (by push_cast; ring)
  have hd_p3 := not_dvd_den_div_three hp.out hp3 (q := (p : ℚ) / 3) (n := (p : ℤ))
    (by push_cast; ring)
  have hd_1pr3 := not_dvd_den_div_three hp.out hp3 (q := 1 + ((p : ℚ) + (r : ℚ)) / 3)
    (n := 3 + (p : ℤ) + r) (by push_cast; ring)
  have hd_12pr3 := not_dvd_den_div_three hp.out hp3 (q := 1 + (2 * (p : ℚ) - (r : ℚ)) / 3)
    (n := 3 + 2 * (p : ℤ) - r) (by push_cast; ring)
  have hd_1 : ¬ p ∣ (1 : ℚ).den := by simp [hp.out.ne_one]
  have hd_0 : ¬ p ∣ (0 : ℚ).den := by simp [hp.out.ne_one]
  let g1 : ℤ_[p] := PadicInt.moritaGamma (PadicInt.liftRat (1 + (r : ℚ) / 3) hd_1r3)
  let g2 : ℤ_[p] := PadicInt.moritaGamma (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3) hd_12r3)
  let g3 : ℤ_[p] := PadicInt.moritaGamma (PadicInt.liftRat (1 - (r : ℚ) / 3) hd_1mr3)
  let g2p : ℤ_[p] := PadicInt.moritaGamma (PadicInt.liftRat (2 * (p : ℚ) / 3) hd_2p3)
  let gp : ℤ_[p] := PadicInt.moritaGamma (PadicInt.liftRat ((p : ℚ) / 3) hd_p3)
  let g1' : ℤ_[p] :=
    PadicInt.moritaGamma (PadicInt.liftRat (1 + ((p : ℚ) + (r : ℚ)) / 3) hd_1pr3)
  let g3' : ℤ_[p] :=
    PadicInt.moritaGamma (PadicInt.liftRat (1 + (2 * (p : ℚ) - (r : ℚ)) / 3) hd_12pr3)
  let x1 : ℤ_[p] := PadicInt.liftRat ((ascPochhammer ℚ (n - 1)).eval (1 + (r : ℚ) / 3))
    (PadicInt.not_dvd_den_ascPochhammer_eval hd_1r3 (n - 1))
  let x2 : ℤ_[p] := PadicInt.liftRat ((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3))
    (PadicInt.not_dvd_den_ascPochhammer_eval hd_12r3 mIdx)
  let x3 : ℤ_[p] := PadicInt.liftRat ((ascPochhammer ℚ kIdx).eval 1)
    (PadicInt.not_dvd_den_ascPochhammer_eval hd_1 kIdx)
  let x4 : ℤ_[p] := PadicInt.liftRat ((ascPochhammer ℚ n).eval 1)
    (PadicInt.not_dvd_den_ascPochhammer_eval hd_1 n)
  have h3nQ : 3 * (n : ℚ) = 2 * (p : ℚ) - (r : ℚ) := by exact_mod_cast h3n
  have h3mQ : 3 * (mIdx : ℚ) = (p : ℚ) - 2 * (r : ℚ) - 3 := by exact_mod_cast h3mIdx
  have h3kQ : 3 * (kIdx : ℚ) = (p : ℚ) + (r : ℚ) := by exact_mod_cast h3kIdx
  have hx1 : x1 * g1 = (-1 : ℤ_[p]) ^ (n - 1) * g2p := by
    have hmul := PadicInt.ascPochhammer_eval_mul_moritaGamma (p := p) (n := n - 1)
      (a := PadicInt.liftRat (1 + (r : ℚ) / 3) hd_1r3) fun j hj ↦
        not_dvd_padicInt_liftRat_add_nat 3 (by decide) hp_ndvd_3 hd_1r3 (a := 3 + r)
          (by push_cast; ring) j (hnd1 j hj)
    have harg : PadicInt.liftRat (1 + (r : ℚ) / 3) hd_1r3 + ((n - 1 : ℕ) : ℤ_[p]) =
        PadicInt.liftRat (2 * (p : ℚ) / 3) hd_2p3 := by
      apply PadicInt.ext
      rw [PadicInt.coe_add, PadicInt.coe_liftRat, PadicInt.coe_natCast, PadicInt.coe_liftRat]
      have hQ : 1 + (r : ℚ) / 3 + ((n - 1 : ℕ) : ℚ) = 2 * (p : ℚ) / 3 := by
        rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith
      exact_mod_cast hQ
    rw [PadicInt.ascPochhammer_eval_liftRat, harg] at hmul; exact hmul
  have hx2 : x2 * g2 = (-1 : ℤ_[p]) ^ mIdx * gp := by
    have hmul := PadicInt.ascPochhammer_eval_mul_moritaGamma (p := p) (n := mIdx)
      (a := PadicInt.liftRat (1 + 2 * (r : ℚ) / 3) hd_12r3) fun j hj ↦
        not_dvd_padicInt_liftRat_add_nat 3 (by decide) hp_ndvd_3 hd_12r3 (a := 3 + 2 * r)
          (by push_cast; ring) j (hnd2 j hj)
    have harg : PadicInt.liftRat (1 + 2 * (r : ℚ) / 3) hd_12r3 + (mIdx : ℤ_[p]) =
        PadicInt.liftRat ((p : ℚ) / 3) hd_p3 := by
      apply PadicInt.ext
      rw [PadicInt.coe_add, PadicInt.coe_liftRat, PadicInt.coe_natCast, PadicInt.coe_liftRat]
      exact_mod_cast (by linarith : 1 + 2 * (r : ℚ) / 3 + (mIdx : ℚ) = (p : ℚ) / 3)
    rw [PadicInt.ascPochhammer_eval_liftRat, harg] at hmul; exact hmul
  have h1_not_dvd : ∀ {M : ℕ}, M < p → ∀ j < M,
      ¬ (p : ℤ_[p]) ∣ PadicInt.liftRat (1 : ℚ) hd_1 + (j : ℤ_[p]) := fun {M} hMp j hj ↦
    not_dvd_padicInt_liftRat_add_nat 1 one_ne_zero hp.out.not_dvd_one hd_1 (a := 1) (by simp) j
      fun hd ↦ by
        have hNat : p ∣ 1 + j := by
          exact_mod_cast (by simpa [one_mul] using hd : (p : ℤ) ∣ 1 + (j : ℤ))
        have := Nat.le_of_dvd (by omega) hNat; omega
  have hx3 : -x3 = (-1 : ℤ_[p]) ^ kIdx * g1' := by
    have hmul := PadicInt.ascPochhammer_eval_mul_moritaGamma (p := p) (n := kIdx)
      (h1_not_dvd (by omega : kIdx < p))
    have harg : PadicInt.liftRat (1 : ℚ) hd_1 + (kIdx : ℤ_[p]) =
        PadicInt.liftRat (1 + ((p : ℚ) + (r : ℚ)) / 3) hd_1pr3 := by
      apply PadicInt.ext
      rw [PadicInt.coe_add, PadicInt.coe_liftRat, PadicInt.coe_natCast, PadicInt.coe_liftRat]
      exact_mod_cast (by linarith : (1 : ℚ) + (kIdx : ℚ) = 1 + ((p : ℚ) + (r : ℚ)) / 3)
    rw [PadicInt.ascPochhammer_eval_liftRat, harg, PadicInt.liftRat_one,
      PadicInt.moritaGamma_one] at hmul
    simpa [x3, mul_neg, mul_one] using hmul
  have hx4 : -x4 = (-1 : ℤ_[p]) ^ n * g3' := by
    have hmul := PadicInt.ascPochhammer_eval_mul_moritaGamma (p := p) (n := n) (h1_not_dvd hn_lt)
    have harg : PadicInt.liftRat (1 : ℚ) hd_1 + (n : ℤ_[p]) =
        PadicInt.liftRat (1 + (2 * (p : ℚ) - (r : ℚ)) / 3) hd_12pr3 := by
      apply PadicInt.ext
      rw [PadicInt.coe_add, PadicInt.coe_liftRat, PadicInt.coe_natCast, PadicInt.coe_liftRat]
      exact_mod_cast (by linarith : (1 : ℚ) + (n : ℚ) = 1 + (2 * (p : ℚ) - (r : ℚ)) / 3)
    rw [PadicInt.ascPochhammer_eval_liftRat, harg, PadicInt.liftRat_one,
      PadicInt.moritaGamma_one] at hmul
    simpa [x4, mul_neg, mul_one] using hmul
  have hsign : (-1 : ℚ_[p]) ^ ((n : ℤ) + r + 1) = -1 := by
    have heven : Even ((n : ℤ) + r) := ⟨(p : ℤ) - (n : ℤ), by linarith⟩
    obtain ⟨k, hk⟩ := heven
    rw [hk, show k + k + 1 = 2 * k + 1 by ring, zpow_add₀ (by norm_num), zpow_mul]; norm_num
  have hprodZ : (x1 * x2 ^ 3 * x3 ^ 3) * (g1 * g2 ^ 3) = -g2p * gp ^ 3 * g1' ^ 3 := by
    have hsgn_even : (-1 : ℤ_[p]) ^ (n - 1) * ((-1 : ℤ_[p]) ^ mIdx) ^ 3 *
        ((-1 : ℤ_[p]) ^ kIdx) ^ 3 = 1 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      have hexp : n - 1 + mIdx * 3 + kIdx * 3 = 2 * (2 * (n - 1)) := by omega
      rw [hexp, pow_mul]; norm_num
    have hx3' : x3 = -((-1 : ℤ_[p]) ^ kIdx * g1') := by linear_combination -hx3
    calc (x1 * x2 ^ 3 * x3 ^ 3) * (g1 * g2 ^ 3)
        = (x1 * g1) * (x2 * g2) ^ 3 * x3 ^ 3 := by ring
      _ = ((-1 : ℤ_[p]) ^ (n - 1) * g2p) * ((-1 : ℤ_[p]) ^ mIdx * gp) ^ 3 *
            (-((-1 : ℤ_[p]) ^ kIdx * g1')) ^ 3 := by rw [hx1, hx2, hx3']
      _ = -(((-1 : ℤ_[p]) ^ (n - 1) * ((-1 : ℤ_[p]) ^ mIdx) ^ 3 *
            ((-1 : ℤ_[p]) ^ kIdx) ^ 3) * (g2p * gp ^ 3 * g1' ^ 3)) := by ring
      _ = -g2p * gp ^ 3 * g1' ^ 3 := by rw [hsgn_even]; ring
  have hx4_pow : x4 ^ 4 = g3' ^ 4 := by
    have h4 : (-x4) ^ 4 = ((-1 : ℤ_[p]) ^ n * g3') ^ 4 := congrArg (· ^ 4) hx4
    have h1 : ((-1 : ℤ_[p]) ^ n) ^ 4 = 1 := by
      rw [← pow_mul, show n * 4 = 2 * (2 * n) by ring, pow_mul]; norm_num
    calc x4 ^ 4 = (-x4) ^ 4 := by ring
      _ = ((-1 : ℤ_[p]) ^ n) ^ 4 * g3' ^ 4 := by rw [h4]; ring
      _ = g3' ^ 4 := by rw [h1, one_mul]
  have hg2p_mod : (p : ℤ_[p]) ∣ g2p - 1 := by
    have h := dvd_moritaGamma_sub_of_div_three hp2 hp3 hd_2p3 hd_0 (k := 2) (by push_cast; ring)
    rwa [PadicInt.liftRat_zero, PadicInt.moritaGamma_zero] at h
  have hgp_mod : (p : ℤ_[p]) ∣ gp - 1 := by
    have h := dvd_moritaGamma_sub_of_div_three hp2 hp3 hd_p3 hd_0 (k := 1) (by push_cast; ring)
    rwa [PadicInt.liftRat_zero, PadicInt.moritaGamma_zero] at h
  have hg1'_mod : (p : ℤ_[p]) ∣ g1' - g1 :=
    dvd_moritaGamma_sub_of_div_three hp2 hp3 hd_1pr3 hd_1r3 (k := 1) (by push_cast; ring)
  have hg3'_mod : (p : ℤ_[p]) ∣ g3' - g3 :=
    dvd_moritaGamma_sub_of_div_three hp2 hp3 hd_12pr3 hd_1mr3 (k := 2) (by push_cast; ring)
  have hpow_dvd : ∀ {u v : ℤ_[p]} (k : ℕ), (p : ℤ_[p]) ∣ u - v → (p : ℤ_[p]) ∣ u ^ k - v ^ k := by
    intro u v k h
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ]; exact dvd_sub_mul ih h
  have hnum_diff : (p : ℤ_[p]) ∣ g2p * gp ^ 3 * g1' ^ 3 * g3 ^ 4 - g1 ^ 3 * g3' ^ 4 := by
    have hA : (p : ℤ_[p]) ∣ g2p * gp ^ 3 * g1' ^ 3 - 1 * 1 ^ 3 * g1 ^ 3 :=
      dvd_sub_mul (dvd_sub_mul hg2p_mod (hpow_dvd 3 hgp_mod)) (hpow_dvd 3 hg1'_mod)
    simp only [one_pow, mul_one, one_mul] at hA
    have hB : (p : ℤ_[p]) ∣ g2p * gp ^ 3 * g1' ^ 3 * g3 ^ 4 - g1 ^ 3 * g3 ^ 4 := by
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hA _
    have hC : (p : ℤ_[p]) ∣ g1 ^ 3 * g3 ^ 4 - g1 ^ 3 * g3' ^ 4 := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (by simpa [neg_sub] using dvd_neg.mpr (hpow_dvd 4 hg3'_mod)) _
    simpa only [sub_add_sub_cancel] using dvd_add hB hC
  have hx4_unit : IsUnit x4 := by
    rw [PadicInt.isUnit_liftRat_iff]; intro hd
    rw [ascPochhammer_eval_one_eq_fac] at hd
    exact prime_not_dvd_factorial_of_lt hp.out hn_lt (by simpa using hd)
  have hD_unit : IsUnit (x4 ^ 4 * g1 * g2 ^ 3 * g3 ^ 4) :=
    (((hx4_unit.pow 4).mul (PadicInt.isUnit_moritaGamma _)).mul
      ((PadicInt.isUnit_moritaGamma _).pow 3)).mul ((PadicInt.isUnit_moritaGamma _).pow 4)
  have hD_norm : ‖((x4 ^ 4 * g1 * g2 ^ 3 * g3 ^ 4 : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.mp hD_unit
  have hclear :
      ((((ascPochhammer ℚ (n - 1)).eval (1 + (r : ℚ) / 3) *
            ((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 *
            ((ascPochhammer ℚ kIdx).eval 1) ^ 3 /
            ((ascPochhammer ℚ n).eval 1) ^ 4 : ℚ) : ℚ_[p]) -
          (-1 : ℚ_[p]) * ((g1 : ℚ_[p]) ^ 2 / ((g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4))) *
        ((x4 ^ 4 * g1 * g2 ^ 3 * g3 ^ 4 : ℤ_[p]) : ℚ_[p]) =
      ((-(g2p * gp ^ 3 * g1' ^ 3 * g3 ^ 4 - g1 ^ 3 * g3' ^ 4) : ℤ_[p]) : ℚ_[p]) := by
    have hprodQ := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hprodZ
    have hx4Q := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hx4_pow
    push_cast at hprodQ hx4Q ⊢
    have hx4_ne : (x4 : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hx4_unit.ne_zero
    have hg2_ne : (g2 : ℚ_[p]) ≠ 0 := PadicInt.coe_moritaGamma_ne_zero _
    have hg3_ne : (g3 : ℚ_[p]) ≠ 0 := PadicInt.coe_moritaGamma_ne_zero _
    have hx1c : (((ascPochhammer ℚ (n - 1)).eval (1 + (r : ℚ) / 3) : ℚ) : ℚ_[p]) = (x1 : ℚ_[p]) :=
      (PadicInt.coe_liftRat _ _).symm
    have hx2c : (((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3) : ℚ) : ℚ_[p]) = (x2 : ℚ_[p]) :=
      (PadicInt.coe_liftRat _ _).symm
    have hx3c : (((ascPochhammer ℚ kIdx).eval 1 : ℚ) : ℚ_[p]) = (x3 : ℚ_[p]) :=
      (PadicInt.coe_liftRat _ _).symm
    have hx4c : (((ascPochhammer ℚ n).eval 1 : ℚ) : ℚ_[p]) = (x4 : ℚ_[p]) :=
      (PadicInt.coe_liftRat _ _).symm
    rw [hx1c, hx2c, hx3c, hx4c]
    calc ((x1 : ℚ_[p]) * (x2 : ℚ_[p]) ^ 3 * (x3 : ℚ_[p]) ^ 3 / (x4 : ℚ_[p]) ^ 4 -
            -1 * ((g1 : ℚ_[p]) ^ 2 / ((g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4))) *
          ((x4 : ℚ_[p]) ^ 4 * (g1 : ℚ_[p]) * (g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4)
        = ((x1 : ℚ_[p]) * (x2 : ℚ_[p]) ^ 3 * (x3 : ℚ_[p]) ^ 3 *
            ((g1 : ℚ_[p]) * (g2 : ℚ_[p]) ^ 3)) * (g3 : ℚ_[p]) ^ 4 +
          (g1 : ℚ_[p]) ^ 3 * (x4 : ℚ_[p]) ^ 4 := by
          field_simp [hx4_ne, hg2_ne, hg3_ne]; ring
      _ = (-(g2p : ℚ_[p]) * (gp : ℚ_[p]) ^ 3 * (g1' : ℚ_[p]) ^ 3) * (g3 : ℚ_[p]) ^ 4 +
          (g1 : ℚ_[p]) ^ 3 * (g3' : ℚ_[p]) ^ 4 := by rw [hprodQ, hx4Q]
      _ = -((g2p : ℚ_[p]) * (gp : ℚ_[p]) ^ 3 * (g1' : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4 -
          (g1 : ℚ_[p]) ^ 3 * (g3' : ℚ_[p]) ^ 4) := by ring
  obtain ⟨w, hw⟩ := dvd_neg.mpr hnum_diff
  have hwQ : ‖((-(g2p * gp ^ 3 * g1' ^ 3 * g3 ^ 4 - g1 ^ 3 * g3' ^ 4) : ℤ_[p]) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-1 : ℤ) := by
    rw [hw, PadicInt.coe_mul, PadicInt.coe_natCast, norm_mul, Padic.norm_p, PadicInt.norm_coe]
    simpa [one_div, zpow_neg_one] using mul_le_of_le_one_right (by positivity)
      (PadicInt.norm_le_one w)
  rw [hsign]
  change ‖_ - (-1 : ℚ_[p]) * ((g1 : ℚ_[p]) ^ 2 / ((g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4))‖ ≤ _
  calc ‖_ - (-1 : ℚ_[p]) * ((g1 : ℚ_[p]) ^ 2 / ((g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4))‖
      = ‖(_ - (-1 : ℚ_[p]) * ((g1 : ℚ_[p]) ^ 2 / ((g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4))) *
          ((x4 ^ 4 * g1 * g2 ^ 3 * g3 ^ 4 : ℤ_[p]) : ℚ_[p])‖ := by rw [norm_mul, hD_norm, mul_one]
    _ ≤ (p : ℝ) ^ (-1 : ℤ) := by rw [hclear]; exact hwQ

/-- Euler–Morita reflection product for $\Gamma_p(1 / 3) \Gamma_p(2 / 3)$. -/
lemma moritaGamma_one_third_mul_two_third {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    (hdvd : (p : ℤ) ∣ 3 * (a : ℤ) - 1) :
    PadicInt.moritaGamma (p := p)
        (PadicInt.liftRat (1 / 3 : ℚ)
          (not_dvd_den_div_three hp.out hp3 (n := 1) (by norm_num))) *
      PadicInt.moritaGamma (p := p)
        (PadicInt.liftRat (2 / 3 : ℚ)
          (not_dvd_den_div_three hp.out hp3 (n := 2) (by norm_num))) =
      (-1 : ℤ_[p]) ^ a := by
  have hd1 := not_dvd_den_div_three hp.out hp3 (q := (1 / 3 : ℚ)) (n := 1) (by norm_num)
  have hd2 := not_dvd_den_div_three hp.out hp3 (q := (2 / 3 : ℚ)) (n := 2) (by norm_num)
  have h1m : PadicInt.liftRat (2 / 3 : ℚ) hd2 = 1 - PadicInt.liftRat (1 / 3 : ℚ) hd1 :=
    PadicInt.ext (by simp; norm_num)
  have hsub : (p : ℤ_[p]) ∣ PadicInt.liftRat (1 / 3 : ℚ) hd1 - (a : ℤ_[p]) := by
    have hdiff : (1 / 3 : ℚ) - (a : ℚ) = ((1 - 3 * (a : ℤ) : ℤ) : ℚ) / (3 : ℕ) := by
      push_cast; ring
    have hd_diff := not_dvd_den_div_three hp.out hp3 (q := (1 / 3 : ℚ) - (a : ℚ))
      (n := 1 - 3 * (a : ℤ)) (by push_cast; ring)
    rw [show PadicInt.liftRat (1 / 3 : ℚ) hd1 - (a : ℤ_[p]) =
        PadicInt.liftRat ((1 / 3 : ℚ) - (a : ℚ)) hd_diff from PadicInt.ext (by simp),
      ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_liftRat_iff, pow_one]
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide)
      (coprime_three_of_ne_three hp.out hp3) hdiff).2 (by simpa [neg_sub] using dvd_neg.mpr hdvd)
  rw [h1m]
  exact PadicInt.moritaGamma_mul_one_sub_of_dvd_sub hp2 ha1 hap hsub

end Papers.arxiv_2012_13672
