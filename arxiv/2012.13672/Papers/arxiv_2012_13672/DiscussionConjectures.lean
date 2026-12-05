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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.LiuTransformation
public import Papers.arxiv_2012_13672.Arithmetic
public import Papers.arxiv_2012_13672.DiscussionQAnalogue

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Conjectures and Modulo-$p^2$ Setup (`arXiv:2012.13672v1`)

Formalization of Conjecture 1, Conjecture 2 (,
`\eqref{conj-3}`), and the first half of the modulo-$p^2$ proof of Conjecture 2 from Section 4
(`main.tex`, lines 540–568) of Victor J. W. Guo, Ji-Cai Liu, and Michael J. Schlosser, *An
extension of a supercongruence of Long and Ramakrishna* (`arXiv:2012.13672v1`).

## Main declarations

- `Papers.arxiv_2012_13672.ConjectureOne`
- `Papers.arxiv_2012_13672.conjectureOne_implies_mod_five`
- `Papers.arxiv_2012_13672.ConjectureTwo`
- `Papers.arxiv_2012_13672.conj2_gamma_reflection_prod_coe`
- `Papers.arxiv_2012_13672.conj2_lhs_qModEq_sq`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  , , `\eqref{conj-3}`, lines 540–568):
  `not_dvd_den_of_eq_div_three`, `ConjectureOne`, `conjectureOne_def`,
  `conjectureOne_implies_mod_five`, `ConjectureTwo`, `conjectureTwo_def`,
  `conj2_not_dvd_p_of_bounds`, `conj2_not_dvd_three_add_two_r_add_three_mul`,
  `pLocalSubring_isUnit_of_eq_div`, `div_three_mem_pLocalSubring`,
  `div_three_p_qModEq_zero`, `conj2_two_r3_isUnit`, `conj2_gamma_reflection_prod_coe`,
  `padic_gamma_diff_norm_le`, `conj2_div_three_setup`,
  `conj2_ascPochhammer_ne_zero_of_ne_zero`, `conj2_lhs_qModEq_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

/-- For a prime `p > 3`, any rational of the form `(n : ℚ) / 3` (`n : ℤ`) has denominator coprime
to `p`. -/
theorem not_dvd_den_of_eq_div_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {q : ℚ} {n : ℤ}
    (hq : q = (n : ℚ) / 3) : ¬ p ∣ q.den :=
  not_dvd_den_div_three hp (by omega) hq

/-- **Conjectural modulo-$p^6$ supercongruence for $p \equiv -r \pmod 3$**:
for every prime $p > 3$ and every integer $r \le 1$ coprime to $3$ with $p \equiv -r \pmod 3$ and
$p \ge 3 - r$, the truncated ${}_6F_5$-type sum $\sum_{k=0}^{p-1} (6k + r)\frac{(r/3)_k^6}{k!^6}$
matches $\frac{(-1)^{r+1} 80 r p^4}{81}
\frac{\Gamma_p(1 + r/3)^2}{\Gamma_p(1 + 2r/3)^3 \Gamma_p(1 - r/3)^4}
\sum_{k=0}^{1-r} \frac{(r-1)_k (r/3)_k^3}{(1)_k (2r/3)_k^3}$ modulo $p^6$. -/
def ConjectureOne : Prop :=
  ∀ (r : ℤ) (p : ℕ) [Fact p.Prime] (hp3 : 3 < p), r ≤ 1 → Int.gcd r 3 = 1 →
    (3 : ℤ) ∣ (p : ℤ) + r → 3 - r ≤ (p : ℤ) →
    ‖((∑ k ∈ Finset.range p,
        (6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 : ℚ) : ℚ_[p]) -
      ((((-1 : ℚ) ^ (r + 1) * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81 *
          ∑ k ∈ Finset.range ((1 - r).toNat + 1),
            (ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
              ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
            ((ascPochhammer ℚ k).eval 1 *
              ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3) : ℚ) : ℚ_[p]) *
        ((PadicInt.moritaGamma (p := p)
            (PadicInt.liftRat (1 + (r : ℚ) / 3)
              (not_dvd_den_of_eq_div_three Fact.out hp3 (n := 3 + r)
                (by push_cast; ring))) : ℚ_[p]) ^ 2 /
          ((PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three Fact.out hp3 (n := 3 + 2 * r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 3 *
            (PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 - (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three Fact.out hp3 (n := 3 - r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 4)))‖ ≤
      (p : ℝ) ^ (-6 : ℤ)

/-- Definitional unfolding of `ConjectureOne`. -/
theorem conjectureOne_def :
    ConjectureOne =
      (∀ (r : ℤ) (p : ℕ) [Fact p.Prime] (hp3 : 3 < p), r ≤ 1 → Int.gcd r 3 = 1 →
        (3 : ℤ) ∣ (p : ℤ) + r → 3 - r ≤ (p : ℤ) →
        ‖((∑ k ∈ Finset.range p,
            (6 * (k : ℚ) + (r : ℚ)) *
              ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 : ℚ) : ℚ_[p]) -
          ((((-1 : ℚ) ^ (r + 1) * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81 *
              ∑ k ∈ Finset.range ((1 - r).toNat + 1),
                (ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
                  ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
                ((ascPochhammer ℚ k).eval 1 *
                  ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3) : ℚ) : ℚ_[p]) *
            ((PadicInt.moritaGamma (p := p)
                (PadicInt.liftRat (1 + (r : ℚ) / 3)
                  (not_dvd_den_of_eq_div_three Fact.out hp3 (n := 3 + r)
                    (by push_cast; ring))) : ℚ_[p]) ^ 2 /
              ((PadicInt.moritaGamma (p := p)
                  (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
                    (not_dvd_den_of_eq_div_three Fact.out hp3 (n := 3 + 2 * r)
                      (by push_cast; ring))) : ℚ_[p]) ^ 3 *
                (PadicInt.moritaGamma (p := p)
                  (PadicInt.liftRat (1 - (r : ℚ) / 3)
                    (not_dvd_den_of_eq_div_three Fact.out hp3 (n := 3 - r)
                      (by push_cast; ring))) : ℚ_[p]) ^ 4)))‖ ≤
          (p : ℝ) ^ (-6 : ℤ)) := rfl

/-- Sanity check: `ConjectureOne` implies the corresponding modulo-$p^5$ supercongruence for every
prime $p > 3$. -/
theorem conjectureOne_implies_mod_five (hC1 : ConjectureOne)
    (r : ℤ) (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hr1 : r ≤ 1) (hcop : Int.gcd r 3 = 1)
    (hdiv : (3 : ℤ) ∣ (p : ℤ) + r) (hbound : 3 - r ≤ (p : ℤ)) :
    ‖((∑ k ∈ Finset.range p,
        (6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 : ℚ) : ℚ_[p]) -
      ((((-1 : ℚ) ^ (r + 1) * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81 *
          ∑ k ∈ Finset.range ((1 - r).toNat + 1),
            (ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
              ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
            ((ascPochhammer ℚ k).eval 1 *
              ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3) : ℚ) : ℚ_[p]) *
        ((PadicInt.moritaGamma (p := p)
            (PadicInt.liftRat (1 + (r : ℚ) / 3)
              (not_dvd_den_of_eq_div_three Fact.out hp3 (n := 3 + r)
                (by push_cast; ring))) : ℚ_[p]) ^ 2 /
          ((PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three Fact.out hp3 (n := 3 + 2 * r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 3 *
            (PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 - (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three Fact.out hp3 (n := 3 - r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 4)))‖ ≤
      (p : ℝ) ^ (-5 : ℤ) :=
  (hC1 r p hp3 hr1 hcop hdiv hbound).trans
    (zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega))

/-- **Conjectural modulo-$p^6$ supercongruence for $p \equiv r \pmod 3$**:
for every integer $r \le 1$ coprime to $3$ and every prime $p \ge 7$ with $p \equiv r \pmod 3$
and $p \ge 3 - 2r$, the truncated ${}_6F_5$-type sum matches
$\frac{(-1)^r 8 r p}{3}
\frac{\Gamma_p(1 + r/3)^2}{\Gamma_p(1 + 2r/3)^3 \Gamma_p(1 - r/3)^4}
\sum_{k=0}^{1-r} \frac{(r-1)_k (r/3)_k^3}{(1)_k (2r/3)_k^3}$ modulo $p^6$. -/
def ConjectureTwo : Prop :=
  ∀ (r : ℤ) (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p), r ≤ 1 → Int.gcd r 3 = 1 →
    (3 : ℤ) ∣ (p : ℤ) - r → 3 - 2 * r ≤ (p : ℤ) →
    ‖((∑ k ∈ Finset.range p,
        (6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 : ℚ) : ℚ_[p]) -
      ((((-1 : ℚ) ^ r * 8 * (r : ℚ) * (p : ℚ) / 3 *
          ∑ k ∈ Finset.range ((1 - r).toNat + 1),
            (ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
              ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
            ((ascPochhammer ℚ k).eval 1 *
              ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3) : ℚ) : ℚ_[p]) *
        ((PadicInt.moritaGamma (p := p)
            (PadicInt.liftRat (1 + (r : ℚ) / 3)
              (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 + r)
                (by push_cast; ring))) : ℚ_[p]) ^ 2 /
          ((PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 + 2 * r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 3 *
            (PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 - (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 - r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 4)))‖ ≤
      (p : ℝ) ^ (-6 : ℤ)

/-- Definitional unfolding of `ConjectureTwo`. -/
theorem conjectureTwo_def :
    ConjectureTwo =
      (∀ (r : ℤ) (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p), r ≤ 1 → Int.gcd r 3 = 1 →
        (3 : ℤ) ∣ (p : ℤ) - r → 3 - 2 * r ≤ (p : ℤ) →
        ‖((∑ k ∈ Finset.range p,
            (6 * (k : ℚ) + (r : ℚ)) *
              ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 : ℚ) : ℚ_[p]) -
          ((((-1 : ℚ) ^ r * 8 * (r : ℚ) * (p : ℚ) / 3 *
              ∑ k ∈ Finset.range ((1 - r).toNat + 1),
                (ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
                  ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
                ((ascPochhammer ℚ k).eval 1 *
                  ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3) : ℚ) : ℚ_[p]) *
            ((PadicInt.moritaGamma (p := p)
                (PadicInt.liftRat (1 + (r : ℚ) / 3)
                  (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 + r)
                    (by push_cast; ring))) : ℚ_[p]) ^ 2 /
              ((PadicInt.moritaGamma (p := p)
                  (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
                    (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 + 2 * r)
                      (by push_cast; ring))) : ℚ_[p]) ^ 3 *
                (PadicInt.moritaGamma (p := p)
                  (PadicInt.liftRat (1 - (r : ℚ) / 3)
                    (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 - r)
                      (by push_cast; ring))) : ℚ_[p]) ^ 4)))‖ ≤
          (p : ℝ) ^ (-6 : ℤ)) := rfl

/-! ### Modulo-$p^2$ Arithmetic and LHS Reduction Helpers -/

/-- Non-divisibility `¬ (p : ℤ) ∣ r` when `7 ≤ p`, `r ≤ 1`, `gcd(r, 3) = 1`, and
`3 - 2 * r ≤ p`. -/
lemma conj2_not_dvd_p_of_bounds {r : ℤ} {p : ℕ} (hp7 : 7 ≤ p) (hr1 : r ≤ 1)
    (hcop : Int.gcd r 3 = 1) (hbound : 3 - 2 * r ≤ (p : ℤ)) : ¬ (p : ℤ) ∣ r := by
  have hr_ne : r ≠ 0 := fun h0 ↦ three_not_dvd_of_gcd hcop (h0 ▸ dvd_zero _)
  intro ⟨t, ht⟩
  have h1 : -(p : ℤ) < r := by omega
  have h2 : r < (p : ℤ) := by omega
  have ht0 : t = 0 := by nlinarith
  rw [ht0, mul_zero] at ht; exact hr_ne ht

private lemma conj2_not_dvd_two_r_add_three_mul {r : ℤ} {p : ℕ} (hp7 : 7 ≤ p)
    (hcop : Int.gcd r 3 = 1) (hbound : 3 - 2 * r ≤ (p : ℤ)) {j : ℕ}
    (hj : (j : ℤ) < 1 - r) : ¬ (p : ℤ) ∣ 2 * r + 3 * (j : ℤ) := by
  have h3ndvd := three_not_dvd_of_gcd hcop; intro ⟨t, ht⟩
  have h1 : -(p : ℤ) < 2 * r + 3 * (j : ℤ) := by omega
  have h2 : 2 * r + 3 * (j : ℤ) < (p : ℤ) := by omega
  have ht0 : t = 0 := by nlinarith
  rw [ht0, mul_zero] at ht; exact h3ndvd (by omega)

/-- Non-divisibility `¬ (p : ℤ) ∣ 3 + 2 * r + 3 * j` for `j < n` when `3 * n = p - r`. -/
lemma conj2_not_dvd_three_add_two_r_add_three_mul {r : ℤ} {p n : ℕ} (hp7 : 7 ≤ p)
    (hr1 : r ≤ 1) (hcop : Int.gcd r 3 = 1) (hdiv : (3 : ℤ) ∣ (p : ℤ) - r)
    (hbound : 3 - 2 * r ≤ (p : ℤ)) (h3n : (3 : ℤ) * (n : ℤ) = (p : ℤ) - r) {j : ℕ}
    (hj : j < n) : ¬ (p : ℤ) ∣ 3 + 2 * r + 3 * (j : ℤ) := by
  have h3ndvd := three_not_dvd_of_gcd hcop; intro ⟨t, ht⟩
  have hjz : (j : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hlo : -(p : ℤ) < 3 + 2 * r + 3 * (j : ℤ) := by omega
  have hhi : 3 + 2 * r + 3 * (j : ℤ) < 2 * (p : ℤ) := by omega
  have ht01 : t = 0 ∨ t = 1 := by
    by_contra hnot; rcases le_or_gt t (-1) with hle | hgt
    · have : (p : ℤ) * t ≤ -(p : ℤ) := by nlinarith
      linarith
    · have : 2 ≤ t := by omega
      have : 2 * (p : ℤ) ≤ (p : ℤ) * t := by nlinarith
      linarith
  rcases ht01 with rfl | rfl
  · rw [mul_zero] at ht; exact h3ndvd (by omega)
  · rw [mul_one] at ht; obtain ⟨q, hq⟩ := hdiv; exact h3ndvd ⟨q - 1 - (j : ℤ), by linarith⟩

private lemma isModIntegral_of_eq_div_coprime {p b : ℕ} (hp : p.Prime) (hb0 : b ≠ 0)
    (hbp : ¬ p ∣ b) {q : ℚ} {a : ℤ} (hq : q = (a : ℚ) / (b : ℕ)) :
    Rat.IsModIntegral p q ∧ (¬ (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ q.num) := by
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div hb0 (hp.coprime_iff_not_dvd.mpr hbp).symm hq
  refine ⟨hPair.1, fun ha hpnum ↦ ?_⟩
  have hCrossQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)
      (Nat.cast_ne_zero.mpr hb0)).mp (by rw [Rat.num_div_den, hq])
  have hCrossZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hCrossQ
  have hpdvd : p ∣ (a * (q.den : ℤ)).natAbs :=
    Int.natCast_dvd.mp (hCrossZ ▸ dvd_mul_of_dvd_left hpnum _)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hpdvd
  rcases hp.dvd_mul.mp hpdvd with hpa | hpden
  · exact ha (Int.natCast_dvd.mpr hpa)
  · exact hp.not_dvd_one ((Rat.isModIntegral_iff.mp hPair.1).gcd_eq_one ▸ Nat.dvd_gcd hpden dvd_rfl)

/-- Unit criterion in `Rat.pLocalSubring p` for a fraction `(a : ℚ) / (b : ℕ)` with `¬ p ∣ b` and
`¬ (p : ℤ) ∣ a`. -/
lemma pLocalSubring_isUnit_of_eq_div {p b : ℕ} [hp : Fact p.Prime] (hb0 : b ≠ 0)
    (hbp : ¬ p ∣ b) {q : ℚ} {a : ℤ} (hq : q = (a : ℚ) / (b : ℕ)) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ hmem : q ∈ Rat.pLocalSubring p, IsUnit (⟨q, hmem⟩ : Rat.pLocalSubring p) := by
  have hq0 : q ≠ 0 := by
    rw [hq]; exact div_ne_zero (Int.cast_ne_zero.mpr fun h0 ↦ ha (h0 ▸ dvd_zero _))
      (Nat.cast_ne_zero.mpr hb0)
  exact ⟨Rat.mem_pLocalSubring_iff.mpr (isModIntegral_of_eq_div_coprime hp.out hb0 hbp hq).1,
    Rat.pLocalSubring_isUnit_iff.mpr
      ⟨hq0, (isModIntegral_of_eq_div_coprime hp.out hb0 hbp hq).2 ha⟩⟩

/-- Membership `(a : ℚ) / 3 ∈ Rat.pLocalSubring p` for every prime `p > 3`. -/
lemma div_three_mem_pLocalSubring {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a : ℤ) :
    (a : ℚ) / 3 ∈ Rat.pLocalSubring p :=
  Rat.mem_pLocalSubring_iff.mpr (isModIntegral_of_eq_div_coprime hp (by decide)
    (Nat.not_dvd_of_pos_of_lt (by omega) hp3) (q := (a : ℚ) / 3) (a := a) (by simp)).1

/-- Rational congruence `(p : ℚ) / 3 ≡ 0 (mod p)` for every prime `p > 3`. -/
lemma div_three_p_qModEq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p ((p : ℚ) / 3) 0 := by
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div (by decide)
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp3)).symm
    (q := (p : ℚ) / 3 - 0) (a := p) (by push_cast; ring)
  exact Rat.qModEq_iff.mpr ⟨Rat.isModIntegral_iff.mp hPair.1, hPair.2 dvd_rfl⟩

/-- Invertibility in `Rat.pLocalSubring p` of `(2 * r / 3)_k` for `k ≤ 1 - r` when `7 ≤ p` and
`3 - 2 * r ≤ p`. -/
lemma conj2_two_r3_isUnit {r : ℤ} {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hcop : Int.gcd r 3 = 1) (hbound : 3 - 2 * r ≤ (p : ℤ)) {k : ℕ} (hk : (k : ℤ) ≤ 1 - r) :
    ∃ hmem : (ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3) ∈ Rat.pLocalSubring p,
      IsUnit (⟨(ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3), hmem⟩ : Rat.pLocalSubring p) := by
  have hp3 : 3 < p := by omega
  have hp_ndvd_3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) hp3
  have h2r3_mem : 2 * (r : ℚ) / 3 ∈ Rat.pLocalSubring p := by
    simpa [Int.cast_mul, mul_div_assoc] using div_three_mem_pLocalSubring hp.out hp3 (2 * r)
  refine ⟨ascPochhammer_mem_pLocalSubring h2r3_mem k, ?_⟩
  induction k with
  | zero =>
    rw [show (⟨(ascPochhammer ℚ 0).eval (2 * (r : ℚ) / 3),
        ascPochhammer_mem_pLocalSubring h2r3_mem 0⟩ : Rat.pLocalSubring p) = 1 from
      Subtype.ext (by simp)]; exact isUnit_one
  | succ k' ih =>
    have hu := pLocalSubring_isUnit_of_eq_div (p := p) (b := 3) (by decide) hp_ndvd_3
      (q := 2 * (r : ℚ) / 3 + (k' : ℚ)) (a := 2 * r + 3 * (k' : ℤ)) (by push_cast; ring)
      (conj2_not_dvd_two_r_add_three_mul hp7 hcop hbound (by omega))
    rw [show (⟨(ascPochhammer ℚ (k' + 1)).eval (2 * (r : ℚ) / 3),
        ascPochhammer_mem_pLocalSubring h2r3_mem (k' + 1)⟩ : Rat.pLocalSubring p) =
        ⟨(ascPochhammer ℚ k').eval (2 * (r : ℚ) / 3),
          ascPochhammer_mem_pLocalSubring h2r3_mem k'⟩ * ⟨2 * (r : ℚ) / 3 + (k' : ℚ), hu.1⟩ from
      Subtype.ext (ascPochhammer_succ_eval k' (2 * (r : ℚ) / 3))]
    exact (ih (by omega)).mul hu.2

/-- Morita $p$-adic Gamma reflection identity
$\Gamma_p(1 + r / 3) \Gamma_p(1 - r / 3) = (-1)^{r + 1} (r / 3)$ in $\mathbb{Q}_p$ when
$3 n = p - r$. -/
lemma conj2_gamma_reflection_prod_coe {r : ℤ} {p n : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : 3 < p) (hp_ndvd_r : ¬ (p : ℤ) ∣ r)
    (hnp : n < p) (h3n : (3 : ℤ) * (n : ℤ) = (p : ℤ) - r) :
    (PadicInt.moritaGamma (p := p)
        (PadicInt.liftRat (1 + (r : ℚ) / 3)
          (not_dvd_den_of_eq_div_three hp.out hp3 (n := 3 + r) (by push_cast; ring))) : ℚ_[p]) *
      (PadicInt.moritaGamma (p := p)
        (PadicInt.liftRat (1 - (r : ℚ) / 3)
          (not_dvd_den_of_eq_div_three hp.out hp3 (n := 3 - r) (by push_cast; ring))) : ℚ_[p]) =
      (-1 : ℚ_[p]) ^ (r + 1) * ((r : ℚ_[p]) / 3) := by
  have hden_r3 := not_dvd_den_of_eq_div_three hp.out hp3 (q := (r : ℚ) / 3) (n := r) rfl
  let x : ℤ_[p] := PadicInt.liftRat ((r : ℚ) / 3) hden_r3
  have hx_unit : IsUnit x := by
    rw [PadicInt.isUnit_liftRat_iff]; intro hd
    exact (isModIntegral_of_eq_div_coprime hp.out (by decide)
      (Nat.not_dvd_of_pos_of_lt (by omega) hp3) (q := (r : ℚ) / 3) (a := r) (by simp)).2
      hp_ndvd_r (Int.natCast_dvd.mpr hd)
  have hx1_eq : PadicInt.liftRat (1 + (r : ℚ) / 3)
      (not_dvd_den_of_eq_div_three hp.out hp3 (n := 3 + r) (by push_cast; ring)) = x + 1 := by
    apply PadicInt.ext; rw [PadicInt.coe_liftRat, PadicInt.coe_add, PadicInt.coe_liftRat,
      PadicInt.coe_one]; push_cast; ring
  have hx1m_eq : PadicInt.liftRat (1 - (r : ℚ) / 3)
      (not_dvd_den_of_eq_div_three hp.out hp3 (n := 3 - r) (by push_cast; ring)) = 1 - x := by
    apply PadicInt.ext; rw [PadicInt.coe_liftRat, PadicInt.coe_sub, PadicInt.coe_one,
      PadicInt.coe_liftRat]; push_cast; ring
  have hdvd_rep : (p : ℤ_[p]) ∣ x - ((p - n : ℕ) : ℤ_[p]) := by
    have hdiff : (r : ℚ) / 3 - ((p - n : ℕ) : ℚ) = (((-2 : ℤ) * (p : ℤ) : ℤ) : ℚ) / (3 : ℕ) := by
      push_cast [Nat.cast_sub (le_of_lt hnp)]
      have h3nQ : (3 : ℚ) * (n : ℚ) = (p : ℚ) - (r : ℚ) := by exact_mod_cast h3n
      linarith
    have hden_diff := not_dvd_den_of_eq_div_three hp.out hp3 (n := -2 * (p : ℤ))
      (by simpa using hdiff)
    rw [show x - ((p - n : ℕ) : ℤ_[p]) =
        PadicInt.liftRat ((r : ℚ) / 3 - ((p - n : ℕ) : ℚ)) hden_diff by
      apply PadicInt.ext; rw [PadicInt.coe_sub, PadicInt.coe_liftRat, PadicInt.coe_natCast,
        PadicInt.coe_liftRat]; push_cast; ring,
      ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_liftRat_iff, pow_one]
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide)
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp3)).symm hdiff).2
      (dvd_mul_left _ _)
  have hProdZ : PadicInt.moritaGamma (p := p) (x + 1) * PadicInt.moritaGamma (p := p) (1 - x) =
      -x * (-1 : ℤ_[p]) ^ (p - n) := by
    rw [PadicInt.moritaGamma_add_one_of_isUnit hx_unit, mul_assoc,
      PadicInt.moritaGamma_mul_one_sub_of_dvd_sub hp2 (a := p - n) (by omega) (by omega) hdvd_rep]
  have hPar : (-1 : ℚ_[p]) ^ (p - n) = (-1 : ℚ_[p]) ^ r := by
    have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
    have h3n_mod : (3 * (n : ℤ)) % 2 = ((p : ℤ) - r) % 2 := congrArg (· % 2) h3n
    rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring, (Nat.even_iff.mpr (by omega : (p - n) % 2 = 0)).neg_one_pow,
        zpow_mul]; norm_num
    · rw [(Nat.odd_iff.mpr (by omega : (p - n) % 2 = 1)).neg_one_pow, zpow_add₀ (by norm_num),
        zpow_mul]; norm_num
  have hProdQ := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hProdZ
  push_cast at hProdQ; rw [hx1_eq, hx1m_eq]
  change ((PadicInt.moritaGamma (x + 1) : ℤ_[p]) : ℚ_[p]) *
      ((PadicInt.moritaGamma (1 - x) : ℤ_[p]) : ℚ_[p]) = _
  rw [hProdQ, hPar, show (x : ℚ_[p]) = (r : ℚ_[p]) / 3 by
      dsimp only [x]; rw [PadicInt.coe_liftRat]; push_cast; rfl,
    zpow_add₀ (by norm_num : (-1 : ℚ_[p]) ≠ 0), zpow_one]; ring

/-- Norm bound modulo $p$ in $\mathbb{Q}_p$ comparing $8 x_1^3 / x_2^3$ with
$(-1)^r 8 (r / 3) g_1^2 / (g_2^3 g_3^4)$ via Morita Gamma congruences and reflection. -/
lemma padic_gamma_diff_norm_le {p n : ℕ} [hp : Fact p.Prime] {r : ℤ}
    (g1 g1' g2 g3 g3' x1 x2 sgn r3 : ℤ_[p])
    (hx2_unit : IsUnit x2) (hg2_unit : IsUnit g2) (hg3_unit : IsUnit g3)
    (hx1_poch : x1 * g2 = (-1 : ℤ_[p]) ^ n * g1') (hx2_poch : -x2 = (-1 : ℤ_[p]) ^ n * g3')
    (hg1'_mod : (p : ℤ_[p]) ∣ g1' - g1) (hg3'_mod : (p : ℤ_[p]) ∣ g3' - g3)
    (hsgn_coe : (sgn : ℚ_[p]) = (-1 : ℚ_[p]) ^ r) (hr3_coe : (r3 : ℚ_[p]) = (r : ℚ_[p]) / 3)
    (hrefl : (g1 : ℚ_[p]) * (g3 : ℚ_[p]) = (-1 : ℚ_[p]) ^ (r + 1) * ((r : ℚ_[p]) / 3)) :
    ‖8 * (x1 : ℚ_[p]) ^ 3 / (x2 : ℚ_[p]) ^ 3 -
      (-1 : ℚ_[p]) ^ r * 8 * (r : ℚ_[p]) / 3 * ((g1 : ℚ_[p]) ^ 2 /
        ((g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4))‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  have hD_unit := ((hx2_unit.pow 3).mul (hg2_unit.pow 3)).mul (hg3_unit.pow 4)
  have hD_norm : ‖((x2 ^ 3 * g2 ^ 3 * g3 ^ 4 : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.mp hD_unit
  have hclear :
      (8 * (x1 : ℚ_[p]) ^ 3 / (x2 : ℚ_[p]) ^ 3 -
          (-1 : ℚ_[p]) ^ r * 8 * (r : ℚ_[p]) / 3 * ((g1 : ℚ_[p]) ^ 2 /
            ((g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4))) *
        ((x2 ^ 3 * g2 ^ 3 * g3 ^ 4 : ℤ_[p]) : ℚ_[p]) =
        8 * (x1 : ℚ_[p]) ^ 3 * (g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4 -
          (-1 : ℚ_[p]) ^ r * 8 * ((r : ℚ_[p]) / 3) * (g1 : ℚ_[p]) ^ 2 * (x2 : ℚ_[p]) ^ 3 := by
    push_cast; field_simp [PadicInt.coe_ne_zero.mpr hx2_unit.ne_zero,
      PadicInt.coe_ne_zero.mpr hg2_unit.ne_zero, PadicInt.coe_ne_zero.mpr hg3_unit.ne_zero]
  have hdiff_eq :
      8 * (x1 : ℚ_[p]) ^ 3 * (g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4 -
          (-1 : ℚ_[p]) ^ r * 8 * ((r : ℚ_[p]) / 3) * (g1 : ℚ_[p]) ^ 2 * (x2 : ℚ_[p]) ^ 3 =
        ((8 * (-1 : ℤ_[p]) ^ (3 * n) *
          (g3 ^ 3 * (g1' ^ 3 - g1 ^ 3) * g3 +
            g1 ^ 2 * (g3' ^ 3 - g3 ^ 3) * (sgn * r3)) : ℤ_[p]) : ℚ_[p]) := by
    have hx1Q : (x1 : ℚ_[p]) * (g2 : ℚ_[p]) = (-1 : ℚ_[p]) ^ n * (g1' : ℚ_[p]) := by
      simpa using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hx1_poch
    have hx2Q : (x2 : ℚ_[p]) = -((-1 : ℚ_[p]) ^ n * (g3' : ℚ_[p])) := by
      have h := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hx2_poch
      push_cast at h; linear_combination -h
    have h_g1g3_sign : (g1 : ℚ_[p]) * (g3 : ℚ_[p]) = -((-1 : ℚ_[p]) ^ r * ((r : ℚ_[p]) / 3)) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℚ_[p]) ≠ 0), zpow_one] at hrefl
      calc (g1 : ℚ_[p]) * (g3 : ℚ_[p]) = (-1 : ℚ_[p]) ^ r * (-1) * ((r : ℚ_[p]) / 3) := hrefl
        _ = -((-1 : ℚ_[p]) ^ r * ((r : ℚ_[p]) / 3)) := by ring
    push_cast; rw [hsgn_coe, hr3_coe]
    calc 8 * (x1 : ℚ_[p]) ^ 3 * (g2 : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4 -
          (-1 : ℚ_[p]) ^ r * 8 * ((r : ℚ_[p]) / 3) * (g1 : ℚ_[p]) ^ 2 * (x2 : ℚ_[p]) ^ 3
        = 8 * ((x1 : ℚ_[p]) * (g2 : ℚ_[p])) ^ 3 * (g3 : ℚ_[p]) ^ 4 -
            (-1 : ℚ_[p]) ^ r * 8 * ((r : ℚ_[p]) / 3) * (g1 : ℚ_[p]) ^ 2 *
              (-((-1 : ℚ_[p]) ^ n * (g3' : ℚ_[p]))) ^ 3 := by rw [← hx2Q]; ring
      _ = 8 * (-1 : ℚ_[p]) ^ (3 * n) * (g1' : ℚ_[p]) ^ 3 * (g3 : ℚ_[p]) ^ 4 +
            8 * (-1 : ℚ_[p]) ^ (3 * n) * (g1 : ℚ_[p]) ^ 2 * (g3' : ℚ_[p]) ^ 3 *
              ((-1 : ℚ_[p]) ^ r * ((r : ℚ_[p]) / 3)) := by
            rw [hx1Q, mul_pow, show ((-1 : ℚ_[p]) ^ n) ^ 3 = (-1 : ℚ_[p]) ^ (3 * n) by
              rw [← pow_mul, mul_comm]]; ring
      _ = 8 * (-1 : ℚ_[p]) ^ (3 * n) *
            ((g3 : ℚ_[p]) ^ 3 * ((g1' : ℚ_[p]) ^ 3 - (g1 : ℚ_[p]) ^ 3) * (g3 : ℚ_[p]) +
              (g1 : ℚ_[p]) ^ 2 * ((g3' : ℚ_[p]) ^ 3 - (g3 : ℚ_[p]) ^ 3) *
                ((-1 : ℚ_[p]) ^ r * ((r : ℚ_[p]) / 3))) +
          8 * (-1 : ℚ_[p]) ^ (3 * n) * (g1 : ℚ_[p]) ^ 2 * (g3 : ℚ_[p]) ^ 3 *
            ((g1 : ℚ_[p]) * (g3 : ℚ_[p]) + (-1 : ℚ_[p]) ^ r * ((r : ℚ_[p]) / 3)) := by ring
      _ = _ := by rw [h_g1g3_sign, neg_add_cancel, mul_zero, add_zero]; norm_cast
  have hp_dvd_diff : (p : ℤ_[p]) ∣ 8 * (-1 : ℤ_[p]) ^ (3 * n) *
      (g3 ^ 3 * (g1' ^ 3 - g1 ^ 3) * g3 + g1 ^ 2 * (g3' ^ 3 - g3 ^ 3) * (sgn * r3)) := by
    have hd1 : (p : ℤ_[p]) ∣ g1' ^ 3 - g1 ^ 3 :=
      (show g1' ^ 3 - g1 ^ 3 = (g1' - g1) * (g1' ^ 2 + g1' * g1 + g1 ^ 2) by ring) ▸
        dvd_mul_of_dvd_left hg1'_mod _
    have hd3 : (p : ℤ_[p]) ∣ g3' ^ 3 - g3 ^ 3 :=
      (show g3' ^ 3 - g3 ^ 3 = (g3' - g3) * (g3' ^ 2 + g3' * g3 + g3 ^ 2) by ring) ▸
        dvd_mul_of_dvd_left hg3'_mod _
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd3 _) _)) _
  obtain ⟨w, hw⟩ := hp_dvd_diff
  have hwQ : ‖((8 * (-1 : ℤ_[p]) ^ (3 * n) *
      (g3 ^ 3 * (g1' ^ 3 - g1 ^ 3) * g3 + g1 ^ 2 * (g3' ^ 3 - g3 ^ 3) * (sgn * r3)) : ℤ_[p]) :
      ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rw [hw, PadicInt.coe_mul, PadicInt.coe_natCast, norm_mul, Padic.norm_p, PadicInt.norm_coe]
    simpa [one_div, zpow_neg_one] using mul_le_of_le_one_right (by positivity)
      (PadicInt.norm_le_one w)
  calc ‖8 * (x1 : ℚ_[p]) ^ 3 / (x2 : ℚ_[p]) ^ 3 - _‖
      = ‖(8 * (x1 : ℚ_[p]) ^ 3 / (x2 : ℚ_[p]) ^ 3 - _) *
          ((x2 ^ 3 * g2 ^ 3 * g3 ^ 4 : ℤ_[p]) : ℚ_[p])‖ := by rw [norm_mul, hD_norm, mul_one]
    _ ≤ (p : ℝ) ^ (-1 : ℤ) := by rw [hclear, hdiff_eq]; exact hwQ

/-- Bundled membership and modulo-$p$ congruence properties for `r / 3` and `p / 3` when
`3 < p`. -/
lemma conj2_div_three_setup {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (r : ℤ) :
    (r : ℚ) / 3 ∈ Rat.pLocalSubring p ∧ (p : ℚ) / 3 ∈ Rat.pLocalSubring p ∧
      Rat.QModEq p ((p : ℚ) / 3) 0 :=
  ⟨div_three_mem_pLocalSubring hp.out hp3 r,
    by simpa using div_three_mem_pLocalSubring hp.out hp3 p,
    div_three_p_qModEq_zero hp.out hp3⟩

/-- Nonvanishing of `(a / b)_k` in `ℚ` when `a + b * j ≠ 0` for all `j < k`. -/
lemma conj2_ascPochhammer_ne_zero_of_ne_zero (b : ℕ) (hb0 : b ≠ 0)
    {a : ℤ} {k : ℕ} (h : ∀ j < k, a + (b : ℤ) * (j : ℤ) ≠ 0) :
    (ascPochhammer ℚ k).eval ((a : ℚ) / (b : ℚ)) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, hj, heq⟩
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have h0Q : ((a + (b : ℤ) * (j : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast; have h1 := congrArg (· * (b : ℚ)) heq
    field_simp [hbQ] at h1 ⊢; linear_combination h1
  exact h j hj (by exact_mod_cast h0Q)

private lemma conj2_lhs_tail_qModEq {r : ℤ} {p n : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (h3n : (3 : ℤ) * (n : ℤ) = (p : ℤ) - r) (hn_lt_p : n < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.range p,
        (6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6)
      (∑ k ∈ Finset.range (n + 1),
        (6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6) := by
  obtain ⟨hr3_mem, hp3_mem, hp3_mod0⟩ := conj2_div_three_setup (p := p) (by omega) r
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ p)]
  conv_rhs => rw [← add_zero (∑ k ∈ Finset.range (n + 1), _)]
  refine Rat.QModEq.add (Rat.QModEq.refl _ _) ?_
  rw [show (0 : ℚ) = ∑ _k ∈ Finset.Ico (n + 1) p, (0 : ℚ) from (Finset.sum_const_zero).symm]
  refine Rat.QModEq.sum _ fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hsplit : (ascPochhammer ℚ k).eval ((r : ℚ) / 3) =
      ((p : ℚ) / 3) * ((ascPochhammer ℚ n).eval ((r : ℚ) / 3) *
        (ascPochhammer ℚ (k - n - 1)).eval ((p : ℚ) / 3 + 1)) := by
    have hkEq : k = n + (1 + (k - n - 1)) := by omega
    conv_lhs => rw [hkEq, ascPochhammer_eval_add_split, ascPochhammer_eval_add_split,
      ascPochhammer_one]
    have hnQ : (3 : ℚ) * (n : ℚ) = (p : ℚ) - (r : ℚ) := by exact_mod_cast h3n
    rw [Polynomial.eval_X, show (r : ℚ) / 3 + (n : ℚ) = (p : ℚ) / 3 by linarith]; push_cast; ring
  have hfac_unit := factorial_isUnit_pLocalSubring (p := p) hk.2
  have hterm_mem := (ascPochhammer_mem_pLocalSubring hr3_mem n).mul
    (ascPochhammer_mem_pLocalSubring (hp3_mem.add (Rat.isModIntegral_natCast p 1)) (k - n - 1))
  have hpoch_mod0 : Rat.QModEq (p ^ 1) ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) 0 := by
    rw [pow_one, hsplit]
    simpa [mul_zero] using hp3_mod0.mul_right (Rat.mem_pLocalSubring_iff.mp hterm_mem)
  have hratio_mem := (ascPochhammer_mem_pLocalSubring hr3_mem k).div_natCast k.factorial_ne_zero
    ((hp.out.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial_of_lt hp.out hk.2)).symm)
  have hratio_mod0 :
      Rat.QModEq p ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) 0 := by
    have h := qModEq_div_of_isUnit (ascPochhammer_mem_pLocalSubring hr3_mem k)
      (k.factorial : Rat.pLocalSubring p).2 (k.factorial : Rat.pLocalSubring p).2
      hfac_unit hfac_unit hpoch_mod0 (Rat.QModEq.refl (p ^ 1) (k.factorial : ℚ))
    rw [zero_div] at h; simpa [pow_one] using h
  have hpow2 : Rat.QModEq (p ^ 2)
      (((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6) 0 := by
    have hp_dvd : (p : Rat.pLocalSubring p) ∣
        ⟨(ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ), hratio_mem⟩ := by
      simpa [pow_one, sub_zero] using (Rat.pLocalSubring_pow_dvd_iff (p := p) (m := 1)
        (x := ⟨_, hratio_mem⟩) (y := 0)).mpr (by simpa using hratio_mod0)
    have hp6_dvd : (p : Rat.pLocalSubring p) ^ 2 ∣
        ⟨(ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ), hratio_mem⟩ ^ 6 - 0 := by
      simpa [sub_zero] using dvd_trans (pow_dvd_pow (p : Rat.pLocalSubring p) (by omega : 2 ≤ 6))
        (by simpa using pow_dvd_pow_of_dvd hp_dvd 6)
    simpa using (Rat.pLocalSubring_pow_dvd_iff (p := p) (m := 2)
      (x := ⟨_, hratio_mem⟩ ^ 6) (y := 0)).mp hp6_dvd
  have hcoeff_mem : Rat.IsModIntegral (p ^ 2) (6 * (k : ℚ) + (r : ℚ)) :=
    isModIntegral_pow_of_mem (Rat.mem_pLocalSubring_iff.mpr
      (by simpa using Rat.isModIntegral_intCast p (6 * (k : ℤ) + r))) 2
  simpa [mul_zero] using hpow2.mul_left hcoeff_mem

/-- Reduction modulo $p^2$ of $\sum_{k=0}^{p-1} (6k + r)\frac{(r/3)_k^6}{k!^6}$ to $r$ times a
terminating well-poised ${}_7F_6(1)$ sum when $3 n = p - r$. -/
lemma conj2_lhs_qModEq_sq {r : ℤ} {p n m : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hr_ne : (r : ℚ) ≠ 0) (h3n : (3 : ℤ) * (n : ℤ) = (p : ℤ) - r)
    (hn_lt_p : n < p) (hm_eq : (m : ℤ) = 1 - r)
    (ht2 : (ascPochhammer ℚ n).eval (((r : ℚ) / 3) / 2) ≠ 0) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.range p,
        (6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6)
      ((r : ℚ) * Hypergeometric.terminatingGeneralized n
        ![(r : ℚ) / 3, 1 + ((r : ℚ) / 3) / 2, -(n : ℚ), (r : ℚ) / 3 - 0, (r : ℚ) / 3 - 0,
          (r : ℚ) / 3 - 0, 1 - (r : ℚ) / 3 - m + n + 0 + 0 + 0]
        ![((r : ℚ) / 3) / 2, 1 + (r : ℚ) / 3 + n, 1 + 0, 1 + 0, 1 + 0,
          2 * ((r : ℚ) / 3) + m - n - 0 - 0 - 0] 1) := by
  obtain ⟨hr3_mem, hp3_mem, hp3_mod0⟩ := conj2_div_three_setup (p := p) (by omega) r
  refine (conj2_lhs_tail_qModEq hp7 h3n hn_lt_p).trans ?_
  let t : ℚ := (r : ℚ) / 3
  have hliu_arg :
      Hypergeometric.terminatingGeneralized n
          ![t, 1 + t / 2, -(n : ℚ), t - 0, t - 0, t - 0, 1 - t - m + n + 0 + 0 + 0]
          ![t / 2, 1 + t + n, 1 + 0, 1 + 0, 1 + 0, 2 * t + m - n - 0 - 0 - 0] 1 =
        Hypergeometric.terminatingGeneralized n
          ![t, 1 + t / 2, -(n : ℚ), t, t, t, 1 - t - m + n]
          ![t / 2, 1 + t + n, 1, 1, 1, 2 * t + m - n] 1 := by
    congr 1 <;> funext i <;> fin_cases i <;> simp [sub_zero, add_zero]
  have hr_liu_eq : (r : ℚ) *
      Hypergeometric.terminatingGeneralized n
        ![t, 1 + t / 2, -(n : ℚ), t, t, t, 1 - t - m + n]
        ![t / 2, 1 + t + n, 1, 1, 1, 2 * t + m - n] 1 =
      ∑ k ∈ Finset.range (n + 1), (6 * (k : ℚ) + (r : ℚ)) *
        ((((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 4 *
            (ascPochhammer ℚ k).eval ((r : ℚ) / 3 - (p : ℚ) / 3) *
            (ascPochhammer ℚ k).eval ((r : ℚ) / 3 + (p : ℚ) / 3)) /
          ((k.factorial : ℚ) ^ 4 * (ascPochhammer ℚ k).eval (1 + (p : ℚ) / 3) *
            (ascPochhammer ℚ k).eval (1 - (p : ℚ) / 3))) := by
    rw [Hypergeometric.terminatingGeneralized_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hshift_div := ascPochhammer_eval_one_add_div_field (t / 2) k
      (div_ne_zero (div_ne_zero hr_ne (by norm_num)) (by norm_num))
      (Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn ht2)
    have h6kr : (t / 2 + (k : ℚ)) / (t / 2) = (6 * (k : ℚ) + (r : ℚ)) / (r : ℚ) := by
      dsimp [t]; field_simp [hr_ne]; ring
    have hmQ : (m : ℚ) = 1 - (r : ℚ) := by exact_mod_cast hm_eq
    have hnQ : (3 : ℚ) * (n : ℚ) = (p : ℚ) - (r : ℚ) := by exact_mod_cast h3n
    rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      mul_one]
    have h1k : (ascPochhammer ℚ k).eval 1 = (k.factorial : ℚ) := ascPochhammer_eval_one_eq_fac k
    rw [h1k, show -(n : ℚ) = (r : ℚ) / 3 - (p : ℚ) / 3 by linarith,
      show 1 - t - (m : ℚ) + (n : ℚ) = (r : ℚ) / 3 + (p : ℚ) / 3 by dsimp [t]; linarith,
      show 1 + t + (n : ℚ) = 1 + (p : ℚ) / 3 by dsimp [t]; linarith,
      show 2 * t + (m : ℚ) - (n : ℚ) = 1 - (p : ℚ) / 3 by dsimp [t]; linarith]
    have hrearr :
        (r : ℚ) *
          (((ascPochhammer ℚ k).eval t * ((ascPochhammer ℚ k).eval (1 + t / 2) *
              ((ascPochhammer ℚ k).eval ((r : ℚ) / 3 - (p : ℚ) / 3) *
                ((ascPochhammer ℚ k).eval t * ((ascPochhammer ℚ k).eval t *
                  ((ascPochhammer ℚ k).eval t *
                    (ascPochhammer ℚ k).eval ((r : ℚ) / 3 + (p : ℚ) / 3))))))) /
            ((k.factorial : ℚ) * ((ascPochhammer ℚ k).eval (t / 2) *
              ((ascPochhammer ℚ k).eval (1 + (p : ℚ) / 3) * ((k.factorial : ℚ) *
                ((k.factorial : ℚ) * ((k.factorial : ℚ) *
                  (ascPochhammer ℚ k).eval (1 - (p : ℚ) / 3)))))))) =
          (r : ℚ) * ((ascPochhammer ℚ k).eval (1 + t / 2) / (ascPochhammer ℚ k).eval (t / 2)) *
            ((((ascPochhammer ℚ k).eval t) ^ 4 *
                (ascPochhammer ℚ k).eval ((r : ℚ) / 3 - (p : ℚ) / 3) *
                (ascPochhammer ℚ k).eval ((r : ℚ) / 3 + (p : ℚ) / 3)) /
              ((k.factorial : ℚ) ^ 4 * (ascPochhammer ℚ k).eval (1 + (p : ℚ) / 3) *
                (ascPochhammer ℚ k).eval (1 - (p : ℚ) / 3))) := by ring
    rw [hrearr, hshift_div.trans h6kr]; dsimp [t]; field_simp [hr_ne]
  rw [hliu_arg, hr_liu_eq]
  refine Rat.QModEq.sum _ fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac_unit := factorial_isUnit_pLocalSubring (p := p) (lt_of_le_of_lt hkn hn_lt_p)
  have h1_mem : (1 : ℚ) ∈ Rat.pLocalSubring p := Rat.isModIntegral_one p
  have hnum_mod : Rat.QModEq (p ^ 2)
      (((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 6)
      (((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 4 *
        ((ascPochhammer ℚ k).eval ((r : ℚ) / 3 - (p : ℚ) / 3) *
          (ascPochhammer ℚ k).eval ((r : ℚ) / 3 + (p : ℚ) / 3))) := by
    have hpair := (ascPochhammer_mul_sub_add_qModEq hr3_mem hp3_mem hp3_mod0 k).symm
    rw [mul_comm ((ascPochhammer ℚ k).eval ((r : ℚ) / 3 + (p : ℚ) / 3))] at hpair
    simpa [pow_succ, mul_assoc] using hpair.mul_left
      (isModIntegral_pow_of_mem ((ascPochhammer_mem_pLocalSubring hr3_mem k).pow 4) 2)
  have hden_mod : Rat.QModEq (p ^ 2) ((k.factorial : ℚ) ^ 6)
      ((k.factorial : ℚ) ^ 4 * ((ascPochhammer ℚ k).eval (1 + (p : ℚ) / 3) *
        (ascPochhammer ℚ k).eval (1 - (p : ℚ) / 3))) := by
    have hpair := (ascPochhammer_mul_sub_add_qModEq h1_mem hp3_mem hp3_mod0 k).symm
    rw [ascPochhammer_eval_one_eq_fac] at hpair
    simpa [pow_succ, mul_assoc] using hpair.mul_left
      (isModIntegral_pow_of_mem ((Rat.isModIntegral_natCast p k.factorial).pow 4) 2)
  have hden1_mem : (k.factorial : ℚ) ^ 6 ∈ Rat.pLocalSubring p :=
    (Rat.isModIntegral_natCast p k.factorial).pow 6
  have hden1_unit : IsUnit (⟨(k.factorial : ℚ) ^ 6, hden1_mem⟩ : Rat.pLocalSubring p) := by
    convert hfac_unit.pow 6 using 1
  have hden2_mem : (k.factorial : ℚ) ^ 4 * ((ascPochhammer ℚ k).eval (1 + (p : ℚ) / 3) *
      (ascPochhammer ℚ k).eval (1 - (p : ℚ) / 3)) ∈ Rat.pLocalSubring p :=
    ((Rat.isModIntegral_natCast p k.factorial).pow 4).mul
      ((ascPochhammer_mem_pLocalSubring (h1_mem.add hp3_mem) k).mul
        (ascPochhammer_mem_pLocalSubring (h1_mem.sub hp3_mem) k))
  have hden2_unit : IsUnit (⟨_, hden2_mem⟩ : Rat.pLocalSubring p) := by
    have hmod1 : Rat.QModEq (p ^ 1)
        ((k.factorial : ℚ) ^ 4 * ((ascPochhammer ℚ k).eval (1 + (p : ℚ) / 3) *
          (ascPochhammer ℚ k).eval (1 - (p : ℚ) / 3))) ((k.factorial : ℚ) ^ 6) := by
      simpa using hden_mod.symm.of_dvd (dvd_pow_self p (by omega))
    exact Rat.pLocalSubring_isUnit_of_dvd_sub hden1_unit
      (by simpa [pow_one] using (Rat.pLocalSubring_pow_dvd_iff (p := p) (m := 1)).mpr hmod1)
  have hdiv_mod := qModEq_div_of_isUnit ((ascPochhammer_mem_pLocalSubring hr3_mem k).pow 6)
    hden1_mem hden2_mem hden1_unit hden2_unit hnum_mod hden_mod
  have hcoeff_mem : Rat.IsModIntegral (p ^ 2) (6 * (k : ℚ) + (r : ℚ)) :=
    isModIntegral_pow_of_mem (Rat.mem_pLocalSubring_iff.mpr (by
      simpa using Rat.isModIntegral_intCast p (6 * (k : ℤ) + r))) 2
  simpa [div_pow, mul_assoc] using hdiv_mod.mul_left hcoeff_mem

end Papers.arxiv_2012_13672
