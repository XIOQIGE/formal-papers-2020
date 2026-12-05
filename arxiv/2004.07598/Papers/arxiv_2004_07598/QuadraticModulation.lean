module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "A uniform set with fewer
   than expected arithmetic progressions of length 4", arXiv:2004.07598 (v2),
   https://arxiv.org/abs/2004.07598, DOI: https://doi.org/10.1007/s10474-020-01072-z. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07598.Defs
public import Papers.arxiv_2004_07598.IntervalFunction

import Papers.arxiv_2004_07598.IntervalDecomposition
import Papers.arxiv_2004_07598.QuadraticPhase
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quadratic-Phase Modulation and 4-AP Expectation of `gowersG`

This module constructs Gowers's quadratically modulated function `gowersG` on
$\mathbb{Z}_N = \mathbb{Z}/N\mathbb{Z}$ (`ZMod N`), proves that all of its Fourier
coefficients are bounded by $512\,N^{-1/2}\log N$, and establishes Lemma 4 together with the
resulting negative upper bound on `expectAP4 (gowersG N)`, from Section 2 of W. T. Gowers,
*A uniform set with fewer than expected arithmetic progressions of length 4*
(`arXiv:2004.07598v2`):

1. **Quadratically modulated function `gowersG`**:
   $G(x) = F(x)\,\mathrm{Re}(\omega^{x^2} + \omega^{-x^2} + \omega^{3x^2} + \omega^{-3x^2})$,
   which is real-valued, lies in $[-4, 4]$ (`abs_gowersG_le_four`, `gowersG_mem_Icc`), and
   satisfies `gowersG_ofReal_eq`.
2. **Uniform Fourier bound**:
   `norm_dftCoeff_gowersG_le` proves
   $\|\widehat{G}(r)\| \le 512\,N^{-1/2}\log N$ unconditionally for all $N \ge 6000$ and all
   $r \in \mathbb{Z}_N$ using the $64$-interval decomposition of `gowersF N` and the
   $\gcd$-refined quadratic-phase interval estimate.
3. **256-tuple expansion and Lemma 4**:
   Expanding $G(x)G(x+d)G(x+2d)G(x+3d)$ into $256$ quadratic-phase terms indexed by
   $(p, q, r, s) \in \{-3, -1, 1, 3\}^4$, classifying the unique vanishing tuples
   $(1, -3, 3, -1)$ and $(-1, 3, -3, 1)$, and bounding every remaining tuple via either the
   fixed-step decomposition `exists_interval_decomp_gowersF_d` or the fixed-basepoint
   decomposition `exists_interval_decomp_gowersF_x` proves
   `lemma4_abs_expectAP4_gowersG_sub_le` unconditionally for all $N \ge 6000$, yielding
   `expectAP4_gowersG_le`.

## Main declarations

* `gowersG`, `gowersG_def`, `gowersG_apply`, `gowersG_ofReal_eq`: definition and real/complex
  identities for the modulated function $G$.
* `abs_gowersG_le_four`, `gowersG_mem_Icc`: uniform pointwise $[-4, 4]$ bounds on $G$.
* `norm_dftCoeff_gowersG_le`: uniform Fourier bound $\|\widehat{G}(r)\| \le 512 N^{-1/2}\log N$.
* `lemma4_abs_expectAP4_gowersG_sub_le`:
  $|\mathrm{expectAP4}(G) - 2\,\mathrm{expectAP4}(F)| \le 2^{18} N^{-1/2}\log N$.
* `expectAP4_gowersG_le`:
  $\mathrm{expectAP4}(G) \le -1/50000 + 2^{18} N^{-1/2}\log N$.

## Source correspondence

* `quadraticexample.tex` (`arXiv:2004.07598v2`):
  - Section 2, lines 327–333 (definition of $G$, Fourier bound $512 N^{-1/2}\log N$, and range
    $[-4, 4]$): `gowersG`, `abs_gowersG_le_four`, `gowersG_mem_Icc`, `norm_dftCoeff_gowersG_le`.
  - Section 2, Lemma 4, lines 335–384 ($256$-tuple expansion and bound $2^{18} N^{-1/2}\log N$):
    `lemma4_abs_expectAP4_gowersG_sub_le`, `expectAP4_gowersG_le`.

## Implementation notes

* In `arXiv:2004.07598v2`, Section 2 (lines 330–331 and Lemma 4, lines 355–384) invokes Lemma 3
  with the bound $2 N^{-1/2}\log N$, which implicitly requires `2a` to be invertible in `ZMod N`
  for the quadratic leading coefficients $a \in \{\pm 1, \pm 3\}$ and $a \in \{u, w\}$. Using
  the unconditional $\sqrt{\gcd(2|a|, N)}$ refinement together with the explicit $256$-tuple
  average, both `norm_dftCoeff_gowersG_le` ($512$) and `lemma4_abs_expectAP4_gowersG_sub_le`
  ($2^{18}$) are proved here unconditionally for every modulus $N \ge 6000$ (prime or composite).
-/

public section

open scoped BigOperators Finset ZMod

namespace Papers.arxiv_2004_07598

open ZMod

/-! ### Definition and Range Bounds for `gowersG` -/

section DefinitionAndRange

/-- Gowers's quadratically modulated function on `ZMod N`:
$G(x) = F(x)\,\mathrm{Re}(\omega^{x^2} + \omega^{-x^2} + \omega^{3x^2} + \omega^{-3x^2})$. -/
noncomputable def gowersG (N : ℕ) [NeZero N] (x : ZMod N) : ℝ :=
  gowersF N x *
    ((stdAddChar (x ^ 2) : ℂ) + (stdAddChar (-(x ^ 2)) : ℂ) +
      (stdAddChar (3 * x ^ 2) : ℂ) + (stdAddChar (-(3 * x ^ 2)) : ℂ)).re

/-- Function-level definitional formula for `gowersG`. -/
theorem gowersG_def (N : ℕ) [NeZero N] :
    gowersG N = fun x : ZMod N ↦
      gowersF N x *
        ((stdAddChar (x ^ 2) : ℂ) + (stdAddChar (-(x ^ 2)) : ℂ) +
          (stdAddChar (3 * x ^ 2) : ℂ) + (stdAddChar (-(3 * x ^ 2)) : ℂ)).re := by
  rfl

/-- Pointwise evaluation formula for `gowersG`. -/
@[simp, grind =]
theorem gowersG_apply (N : ℕ) [NeZero N] (x : ZMod N) :
    gowersG N x =
      gowersF N x *
        ((stdAddChar (x ^ 2) : ℂ) + (stdAddChar (-(x ^ 2)) : ℂ) +
          (stdAddChar (3 * x ^ 2) : ℂ) + (stdAddChar (-(3 * x ^ 2)) : ℂ)).re := by
  rfl

/-- Complex-valued expansion of `gowersG`: since
$\omega^{x^2} + \omega^{-x^2} + \omega^{3x^2} + \omega^{-3x^2}$ is self-conjugate, casting
`gowersG N x` to `ℂ` removes `.re`. -/
theorem gowersG_ofReal_eq (N : ℕ) [NeZero N] (x : ZMod N) :
    ((gowersG N x : ℝ) : ℂ) =
      (gowersF N x : ℂ) *
        ((stdAddChar (x ^ 2) : ℂ) + (stdAddChar (-(x ^ 2)) : ℂ) +
          (stdAddChar (3 * x ^ 2) : ℂ) + (stdAddChar (-(3 * x ^ 2)) : ℂ)) := by
  let z : ℂ :=
    (stdAddChar (x ^ 2) : ℂ) + (stdAddChar (-(x ^ 2)) : ℂ) +
      (stdAddChar (3 * x ^ 2) : ℂ) + (stdAddChar (-(3 * x ^ 2)) : ℂ)
  have hconj : starRingEnd ℂ z = z := by
    dsimp only [z]
    simp only [map_add, ← AddChar.map_neg_eq_conj, neg_neg]
    ring
  have hz : ((z.re : ℝ) : ℂ) = z := Complex.conj_eq_iff_re.mp hconj
  rw [gowersG_apply, Complex.ofReal_mul]
  change (gowersF N x : ℂ) * ((z.re : ℝ) : ℂ) = (gowersF N x : ℂ) * z
  rw [hz]

/-- Pointwise bound `|gowersG N x| ≤ 4` for all `6000 ≤ N` and `x : ZMod N`. -/
theorem abs_gowersG_le_four {N : ℕ} [NeZero N] (hN : 6000 ≤ N) (x : ZMod N) :
    |gowersG N x| ≤ 4 := by
  have hf_abs : |gowersF N x| ≤ 1 := by
    have hmem := gowersF_mem_signs hN x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> simp [h]
  have hre_le : ∀ y : ZMod N, |(stdAddChar y : ℂ).re| ≤ 1 := fun y ↦
    (Complex.abs_re_le_norm (stdAddChar y : ℂ)).trans_eq
      (by rw [ZMod.stdAddChar_apply, Circle.norm_coe])
  have hsum_abs :
      |((stdAddChar (x ^ 2) : ℂ) + (stdAddChar (-(x ^ 2)) : ℂ) +
        (stdAddChar (3 * x ^ 2) : ℂ) + (stdAddChar (-(3 * x ^ 2)) : ℂ)).re| ≤ 4 := by
    simp only [Complex.add_re]
    have h1 := hre_le (x ^ 2)
    have h2 := hre_le (-(x ^ 2))
    have h3 := hre_le (3 * x ^ 2)
    have h4 := hre_le (-(3 * x ^ 2))
    have t1 := abs_add_le
      ((stdAddChar (x ^ 2) : ℂ).re + (stdAddChar (-(x ^ 2)) : ℂ).re +
        (stdAddChar (3 * x ^ 2) : ℂ).re)
      (stdAddChar (-(3 * x ^ 2)) : ℂ).re
    have t2 := abs_add_le
      ((stdAddChar (x ^ 2) : ℂ).re + (stdAddChar (-(x ^ 2)) : ℂ).re)
      (stdAddChar (3 * x ^ 2) : ℂ).re
    have t3 := abs_add_le (stdAddChar (x ^ 2) : ℂ).re (stdAddChar (-(x ^ 2)) : ℂ).re
    linarith
  rw [gowersG_apply, abs_mul]
  calc
    |gowersF N x| *
        |((stdAddChar (x ^ 2) : ℂ) + (stdAddChar (-(x ^ 2)) : ℂ) +
          (stdAddChar (3 * x ^ 2) : ℂ) + (stdAddChar (-(3 * x ^ 2)) : ℂ)).re|
      ≤ 1 * 4 := mul_le_mul hf_abs hsum_abs (abs_nonneg _) (by norm_num)
    _ = 4 := one_mul 4

/-- Range inclusion `gowersG N x ∈ Set.Icc (-4) 4` for all `6000 ≤ N` and `x : ZMod N`. -/
theorem gowersG_mem_Icc {N : ℕ} [NeZero N] (hN : 6000 ≤ N) (x : ZMod N) :
    gowersG N x ∈ Set.Icc (-4 : ℝ) 4 :=
  abs_le.mp (abs_gowersG_le_four hN x)

end DefinitionAndRange

/-! ### Uniform Fourier Bound on `gowersG` -/

section FourierBound

private def quadExps : Finset ℤ := {-3, -1, 1, 3}

private lemma sum_quadExps {α : Type*} [AddCommMonoid α] (f : ℤ → α) :
    ∑ x ∈ quadExps, f x = f (-3) + f (-1) + f 1 + f 3 := by
  rw [quadExps, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc, ← add_assoc]

private lemma sum_quadExps_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ∑ p ∈ quadExps, stdAddChar ((p : ZMod N) * x ^ 2) =
      (stdAddChar (x ^ 2) : ℂ) + (stdAddChar (-(x ^ 2)) : ℂ) +
        (stdAddChar (3 * x ^ 2) : ℂ) + (stdAddChar (-(3 * x ^ 2)) : ℂ) := by
  rw [sum_quadExps]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul]
  ring

private lemma eight_lt_log_of_le {N : ℕ} (hN : 6000 ≤ N) :
    (8 : ℝ) < Real.log N := by
  have hexp1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpow : (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
  have hlt : Real.exp 8 < (N : ℝ) := by
    have hN' : (6000 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith [show (2.72 : ℝ) ^ 8 < 6000 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 8) hlt
  rwa [Real.log_exp] at hlog

private lemma blockLen_div_add_log_le {N : ℕ} (hN : 6000 ≤ N) :
    (gowersBlockLen N : ℝ) / (N : ℝ) + Real.log N ≤ (9601 / 9600 : ℝ) * Real.log N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (gowersBlockLen N : ℝ) / (N : ℝ) ≤ 1 / 1200 := by
    rw [div_le_iff₀ hN_pos]
    linarith [gowersBlockLen_le_div_1200 N]
  have hlog : (8 : ℝ) < Real.log N := eight_lt_log_of_le hN
  linarith

/-- Uniform Fourier bound on `gowersG`: for every `6000 ≤ N` and every frequency `r : ZMod N`,
$\|\widehat{G}(r)\| \le 512\,N^{-1/2}\log N$. -/
theorem norm_dftCoeff_gowersG_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) (r : ZMod N) :
    ‖dftCoeff (fun x ↦ (gowersG N x : ℂ)) r‖ ≤
      512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  rcases exists_gowersF_64_intervals hN with ⟨I, ε, _, hInt, hcard, hε, _, hF⟩
  have hL : ∀ i, #(I i) ≤ gowersBlockLen N := fun i ↦ (hcard i).le
  have hε' : ∀ i, |ε i| ≤ 1 := fun i ↦ by
    have hmem := hε i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h <;> simp [h]
  have hdecomp :
      (fun x : ZMod N ↦ (gowersG N x : ℂ)) =
        fun x : ZMod N ↦ ∑ a ∈ quadExps,
          (gowersF N x : ℂ) * stdAddChar ((a : ZMod N) * x ^ 2 + 0 * x + 0) := by
    ext x
    rw [gowersG_ofReal_eq, ← sum_quadExps_stdAddChar, Finset.mul_sum]
    simp only [zero_mul, add_zero]
  rw [hdecomp, dftCoeff_sum]
  set L : ℝ := ((gowersBlockLen N : ℝ) / (N : ℝ) + Real.log N) * (N : ℝ) ^ (-(1 / 2 : ℝ))
  have hlogN_nonneg : 0 ≤ Real.log N := by linarith [eight_lt_log_of_le hN]
  have hN_rpow_nonneg : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hL_nonneg : 0 ≤ L := by
    have hnonneg : 0 ≤ (gowersBlockLen N : ℝ) / (N : ℝ) := by positivity
    exact mul_nonneg (by linarith) hN_rpow_nonneg
  have hterm : ∀ a ∈ quadExps,
      ‖dftCoeff (fun x : ZMod N ↦
          (gowersF N x : ℂ) * stdAddChar ((a : ZMod N) * x ^ 2 + 0 * x + 0)) r‖ ≤
        64 * Real.sqrt (Nat.gcd (2 * a.natAbs) N) * L := fun a _ ↦ by
    simpa only [Nat.cast_ofNat, mul_assoc, L] using
      norm_dftCoeff_signedIntervalSum_mul_quadPhase_le_int (N := N) (by omega) hInt hL hε' hF a 0
        0 r
  have hgcd2 : Real.sqrt (Nat.gcd (2 * (1 : ℤ).natAbs) N) ≤ (1.42 : ℝ) := by
    have hle : (Nat.gcd (2 * (1 : ℤ).natAbs) N : ℝ) ≤ 2 := by
      exact_mod_cast Nat.gcd_le_left N (by norm_num : 0 < 2 * (1 : ℤ).natAbs)
    exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hgcd6 : Real.sqrt (Nat.gcd (2 * (3 : ℤ).natAbs) N) ≤ (2.45 : ℝ) := by
    have hle : (Nat.gcd (2 * (3 : ℤ).natAbs) N : ℝ) ≤ 6 := by
      exact_mod_cast Nat.gcd_le_left N (by norm_num : 0 < 2 * (3 : ℤ).natAbs)
    exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hgcd_sum : ∑ a ∈ quadExps, Real.sqrt (Nat.gcd (2 * a.natAbs) N) ≤ 7.74 := by
    rw [sum_quadExps]
    have hgcd2n : Real.sqrt (Nat.gcd (2 * (-1 : ℤ).natAbs) N) ≤ (1.42 : ℝ) := by
      rw [Int.natAbs_neg]; exact hgcd2
    have hgcd6n : Real.sqrt (Nat.gcd (2 * (-3 : ℤ).natAbs) N) ≤ (2.45 : ℝ) := by
      rw [Int.natAbs_neg]; exact hgcd6
    linarith
  have hL_le : L ≤ (9601 / 9600 : ℝ) * Real.log N * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (blockLen_div_add_log_le hN) hN_rpow_nonneg
  calc
    ‖∑ a ∈ quadExps, dftCoeff (fun x : ZMod N ↦
        (gowersF N x : ℂ) * stdAddChar ((a : ZMod N) * x ^ 2 + 0 * x + 0)) r‖
      ≤ ∑ a ∈ quadExps, ‖dftCoeff (fun x : ZMod N ↦
          (gowersF N x : ℂ) * stdAddChar ((a : ZMod N) * x ^ 2 + 0 * x + 0)) r‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a ∈ quadExps, 64 * Real.sqrt (Nat.gcd (2 * a.natAbs) N) * L :=
        Finset.sum_le_sum hterm
    _ = 64 * (∑ a ∈ quadExps, Real.sqrt (Nat.gcd (2 * a.natAbs) N)) * L := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 64 * 7.74 * ((9601 / 9600 : ℝ) * Real.log N * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgcd_sum (by norm_num)) hL_le hL_nonneg
          (by norm_num)
    _ = 64 * 7.74 * (9601 / 9600 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) := by ring
    _ ≤ 512 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hN_rpow_nonneg hlogN_nonneg)
    _ = 512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by ring

end FourierBound

/-! ### 256-Tuple Expansion, Lemma 4, and 4-AP Upper Bound -/

section Lemma4AndAP4

private def quadExps3 : Finset (ℤ × ℤ × ℤ) := quadExps ×ˢ (quadExps ×ˢ quadExps)

private def quadExps4 : Finset (ℤ × ℤ × ℤ × ℤ) := quadExps ×ˢ quadExps3

private def uCoeff (t : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  t.1 + t.2.1 + t.2.2.1 + t.2.2.2

private def vCoeff (t : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  2 * t.2.1 + 4 * t.2.2.1 + 6 * t.2.2.2

private def wCoeff (t : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  t.2.1 + 4 * t.2.2.1 + 9 * t.2.2.2

private def tupleWeight (t : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  if uCoeff t ≠ 0 then 128 * (Nat.sqrt (8 * (uCoeff t).natAbs) + 1)
  else if wCoeff t ≠ 0 then 192 * (Nat.sqrt (8 * (wCoeff t).natAbs) + 1)
  else 0

private lemma ofReal_expect {α : Type*} [Fintype α] (f : α → ℝ) :
    ((𝔼 x : α, f x : ℝ) : ℂ) = 𝔼 x : α, (f x : ℂ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]

private lemma norm_expect_le_of_forall {α : Type*} [Fintype α] [Nonempty α]
    {g : α → ℂ} {B : ℝ} (hg : ∀ a, ‖g a‖ ≤ B) :
    ‖𝔼 a : α, g a‖ ≤ B := by
  rw [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc
    ‖∑ a : α, g a‖ ≤ ∑ a : α, ‖g a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ ↦ hg a
    _ = B * (Fintype.card α : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private lemma sqrt_two_mul_le (m : ℕ) :
    Real.sqrt (2 * (m : ℝ)) ≤ (1 / 2 : ℝ) * ((Nat.sqrt (8 * m) + 1 : ℕ) : ℝ) := by
  have hlt : 8 * m < (Nat.sqrt (8 * m) + 1) ^ 2 := by
    simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt (8 * m)
  have hreal : 8 * (m : ℝ) ≤ ((Nat.sqrt (8 * m) + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hlt.le
  have hsqrt : Real.sqrt (8 * (m : ℝ)) ≤ ((Nat.sqrt (8 * m) + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩
  have heq : Real.sqrt (2 * (m : ℝ)) = (1 / 2 : ℝ) * Real.sqrt (8 * (m : ℝ)) := by
    rw [show 2 * (m : ℝ) = (1 / 2 : ℝ) ^ 2 * (8 * (m : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  linarith

private lemma prod_four_sum_quadExps (a b c d : ℤ → ℂ) :
    (∑ p ∈ quadExps, a p) * (∑ q ∈ quadExps, b q) *
        (∑ r ∈ quadExps, c r) * (∑ s ∈ quadExps, d s) =
      ∑ t ∈ quadExps4, a t.1 * b t.2.1 * c t.2.2.1 * d t.2.2.2 := by
  have h34 :
      (∑ r ∈ quadExps, c r) * (∑ s ∈ quadExps, d s) =
        ∑ w ∈ quadExps ×ˢ quadExps, c w.1 * d w.2 := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have h234 :
      (∑ q ∈ quadExps, b q) * (∑ w ∈ quadExps ×ˢ quadExps, c w.1 * d w.2) =
        ∑ y ∈ quadExps3, b y.1 * (c y.2.1 * d y.2.2) := by
    rw [Finset.sum_mul_sum, quadExps3, ← Finset.sum_product']
  rw [mul_assoc _ (∑ r ∈ quadExps, c r), h34, mul_assoc _ (∑ q ∈ quadExps, b q), h234,
    Finset.sum_mul_sum, quadExps4, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma quadExps4_u_w_zero_iff {t : ℤ × ℤ × ℤ × ℤ} (ht : t ∈ quadExps4) :
    (uCoeff t = 0 ∧ wCoeff t = 0) ↔ t = (1, -3, 3, -1) ∨ t = (-1, 3, -3, 1) := by
  constructor
  · rintro ⟨hu, hw⟩
    rcases t with ⟨p, q, r, s⟩
    simp only [quadExps4, quadExps3, quadExps, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with ⟨hp, hq, hr, hs⟩
    simp only [uCoeff, wCoeff] at hu hw
    have hqb : -3 ≤ q ∧ q ≤ 3 := by rcases hq with rfl | rfl | rfl | rfl <;> omega
    have hrb : -3 ≤ r ∧ r ≤ 3 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
    rcases hs with rfl | rfl | rfl | rfl
    · omega
    · have hr_eq : r = 3 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
      subst hr_eq
      have hq_eq : q = -3 := by omega
      subst hq_eq
      have hp_eq : p = 1 := by omega
      subst hp_eq
      exact Or.inl rfl
    · have hr_eq : r = -3 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
      subst hr_eq
      have hq_eq : q = 3 := by omega
      subst hq_eq
      have hp_eq : p = -1 := by omega
      subst hp_eq
      exact Or.inr rfl
    · omega
  · rintro (rfl | rfl) <;> simp [uCoeff, wCoeff]

private def findSqrt (n k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 => if (k + 1) * (k + 1) ≤ n then findSqrt n (k + 1) fuel else k

private def tupleWeightFast (t : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  if uCoeff t ≠ 0 then 128 * (findSqrt (8 * (uCoeff t).natAbs) 0 20 + 1)
  else if wCoeff t ≠ 0 then 192 * (findSqrt (8 * (wCoeff t).natAbs) 0 20 + 1)
  else 0

private lemma natSqrt_eight_mul_eq {m : ℕ} (hm : m ≤ 42) :
    Nat.sqrt (8 * m) = findSqrt (8 * m) 0 20 := by
  have h : ∀ k ∈ Finset.range 43,
      findSqrt (8 * k) 0 20 * findSqrt (8 * k) 0 20 ≤ 8 * k ∧
        8 * k < (findSqrt (8 * k) 0 20 + 1) * (findSqrt (8 * k) 0 20 + 1) := by
    decide
  exact (Nat.eq_sqrt.mpr (h m (Finset.mem_range.mpr (by omega)))).symm

private lemma tupleWeight_eq_fast {t : ℤ × ℤ × ℤ × ℤ} (ht : t ∈ quadExps4) :
    tupleWeight t = tupleWeightFast t := by
  rcases t with ⟨p, q, r, s⟩
  simp only [quadExps4, quadExps3, quadExps, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton] at ht
  rcases ht with ⟨hp, hq, hr, hs⟩
  have hpb : -3 ≤ p ∧ p ≤ 3 := by rcases hp with rfl | rfl | rfl | rfl <;> omega
  have hqb : -3 ≤ q ∧ q ≤ 3 := by rcases hq with rfl | rfl | rfl | rfl <;> omega
  have hrb : -3 ≤ r ∧ r ≤ 3 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
  have hsb : -3 ≤ s ∧ s ≤ 3 := by rcases hs with rfl | rfl | rfl | rfl <;> omega
  have hu_le : (uCoeff (p, q, r, s)).natAbs ≤ 42 := by simp only [uCoeff]; omega
  have hw_le : (wCoeff (p, q, r, s)).natAbs ≤ 42 := by simp only [wCoeff]; omega
  simp only [tupleWeight, tupleWeightFast, natSqrt_eight_mul_eq hu_le, natSqrt_eight_mul_eq hw_le]

private def sliceWeightRS (p q : ℤ) : ℕ :=
  (tupleWeightFast (p, q, -3, -3) + tupleWeightFast (p, q, -3, -1) +
      tupleWeightFast (p, q, -3, 1) + tupleWeightFast (p, q, -3, 3)) +
    (tupleWeightFast (p, q, -1, -3) + tupleWeightFast (p, q, -1, -1) +
      tupleWeightFast (p, q, -1, 1) + tupleWeightFast (p, q, -1, 3)) +
    (tupleWeightFast (p, q, 1, -3) + tupleWeightFast (p, q, 1, -1) +
      tupleWeightFast (p, q, 1, 1) + tupleWeightFast (p, q, 1, 3)) +
    (tupleWeightFast (p, q, 3, -3) + tupleWeightFast (p, q, 3, -1) +
      tupleWeightFast (p, q, 3, 1) + tupleWeightFast (p, q, 3, 3))

private lemma sum_quadExps3_eq (p : ℤ) (hp : p ∈ quadExps) :
    ∑ y ∈ quadExps3, tupleWeight (p, y) =
      sliceWeightRS p (-3) + sliceWeightRS p (-1) +
        sliceWeightRS p 1 + sliceWeightRS p 3 := by
  have hcongr :
      ∑ y ∈ quadExps3, tupleWeight (p, y) = ∑ y ∈ quadExps3, tupleWeightFast (p, y) :=
    Finset.sum_congr rfl fun y hy ↦ tupleWeight_eq_fast (Finset.mk_mem_product hp hy)
  rw [hcongr, quadExps3, Finset.sum_product]
  have hinner (q : ℤ) :
      ∑ y ∈ quadExps ×ˢ quadExps, tupleWeightFast (p, q, y) = sliceWeightRS p q := by
    rw [Finset.sum_product]
    simp_rw [sum_quadExps]
    simp only [sliceWeightRS, add_assoc]
  simp_rw [hinner, sum_quadExps]

private lemma sum_tupleWeight_neg_three :
    ∑ y ∈ quadExps3, tupleWeight (-3, y) = 66432 := by
  rw [sum_quadExps3_eq (-3) (by decide)]
  decide

private lemma sum_tupleWeight_neg_one :
    ∑ y ∈ quadExps3, tupleWeight (-1, y) = 62272 := by
  rw [sum_quadExps3_eq (-1) (by decide)]
  decide

private lemma sum_tupleWeight_one :
    ∑ y ∈ quadExps3, tupleWeight (1, y) = 62272 := by
  rw [sum_quadExps3_eq 1 (by decide)]
  decide

private lemma sum_tupleWeight_three :
    ∑ y ∈ quadExps3, tupleWeight (3, y) = 66432 := by
  rw [sum_quadExps3_eq 3 (by decide)]
  decide

private lemma sum_tupleWeight_quadExps4 :
    ∑ t ∈ quadExps4, tupleWeight t = 257408 := by
  rw [quadExps4, Finset.sum_product, sum_quadExps,
    sum_tupleWeight_neg_three, sum_tupleWeight_neg_one,
    sum_tupleWeight_one, sum_tupleWeight_three]

private lemma norm_dftCoeff_slice_bound {N : ℕ} [NeZero N] (hN : 6000 ≤ N) {k m : ℕ}
    {I : Fin k → Finset (ZMod N)} {ε : Fin k → ℝ} {h : ZMod N → ℝ}
    (hk : k ≤ 2 * m) (hInt : ∀ i, IsCyclicInterval (I i))
    (hcard : ∀ i, #(I i) ≤ gowersBlockLen N) (hε : ∀ i, ε i ∈ ({-1, 1} : Set ℝ))
    (hh : ∀ y, h y = ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 y)
    {a : ℤ} (ha : a ≠ 0) (b c : ZMod N) :
    ‖dftCoeff (fun y : ZMod N ↦ (h y : ℂ) * stdAddChar ((a : ZMod N) * y ^ 2 + b * y + c)) 0‖ ≤
      ((m * (Nat.sqrt (8 * a.natAbs) + 1) : ℕ) : ℝ) *
        ((9601 / 9600 : ℝ) * Real.log N) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hlogN_nonneg : 0 ≤ Real.log N := by linarith [eight_lt_log_of_le hN]
  have hN_rpow_nonneg : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hε' : ∀ i, |ε i| ≤ 1 := fun i ↦ by
    have hmem := hε i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h' | h' <;> simp [h']
  have hdft := norm_dftCoeff_signedIntervalSum_mul_quadPhase_le_int (N := N) (by omega)
    hInt hcard hε' hh a b c 0
  have hk_le : (k : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hk
  have hgcd_le :
      Real.sqrt (Nat.gcd (2 * a.natAbs) N) ≤
        (1 / 2 : ℝ) * ((Nat.sqrt (8 * a.natAbs) + 1 : ℕ) : ℝ) := by
    have hpos : 0 < 2 * a.natAbs := by
      have := Int.natAbs_pos.mpr ha
      omega
    have hle : (Nat.gcd (2 * a.natAbs) N : ℝ) ≤ 2 * (a.natAbs : ℝ) := by
      exact_mod_cast Nat.gcd_le_left N hpos
    exact (Real.sqrt_le_sqrt hle).trans (sqrt_two_mul_le a.natAbs)
  have hcoef :
      (k : ℝ) * Real.sqrt (Nat.gcd (2 * a.natAbs) N) ≤
        ((m * (Nat.sqrt (8 * a.natAbs) + 1) : ℕ) : ℝ) := by
    have hmul := mul_le_mul hk_le hgcd_le (Real.sqrt_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    push_cast
    ring
  have h1 :
      (k : ℝ) * Real.sqrt (Nat.gcd (2 * a.natAbs) N) *
          ((gowersBlockLen N : ℝ) / (N : ℝ) + Real.log N) ≤
        ((m * (Nat.sqrt (8 * a.natAbs) + 1) : ℕ) : ℝ) * ((9601 / 9600 : ℝ) * Real.log N) :=
    mul_le_mul hcoef (blockLen_div_add_log_le hN) (by positivity) (by positivity)
  exact hdft.trans (mul_le_mul_of_nonneg_right h1 hN_rpow_nonneg)

private lemma norm_tuple_err_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) (t : ℤ × ℤ × ℤ × ℤ) :
    ‖if uCoeff t = 0 ∧ wCoeff t = 0 then (0 : ℂ) else
      𝔼 x : ZMod N, 𝔼 d : ZMod N,
        ((gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) *
            gowersF N (x + 3 * d) : ℝ) : ℂ) *
          stdAddChar ((uCoeff t : ZMod N) * x ^ 2 + (vCoeff t : ZMod N) * x * d +
            (wCoeff t : ZMod N) * d ^ 2)‖ ≤
      (tupleWeight t : ℝ) * ((9601 / 9600 : ℝ) * Real.log N) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  by_cases hu : uCoeff t = 0
  · by_cases hw : wCoeff t = 0
    · simp [hu, hw, tupleWeight]
    · have hnot : ¬(uCoeff t = 0 ∧ wCoeff t = 0) := fun h ↦ hw h.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        show tupleWeight t = 192 * (Nat.sqrt (8 * (wCoeff t).natAbs) + 1) by
          simp [tupleWeight, hu, hw]]
      refine norm_expect_le_of_forall fun x ↦ ?_
      rcases exists_interval_decomp_gowersF_x hN x with
        ⟨k, I, ε, hk, _, hInt, hcard, hε, hslice⟩
      have heq_dft :
          (𝔼 d : ZMod N,
            ((gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) *
                gowersF N (x + 3 * d) : ℝ) : ℂ) *
              stdAddChar ((uCoeff t : ZMod N) * x ^ 2 + (vCoeff t : ZMod N) * x * d +
                (wCoeff t : ZMod N) * d ^ 2)) =
            dftCoeff (fun d : ZMod N ↦
              ((gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) *
                  gowersF N (x + 3 * d) : ℝ) : ℂ) *
                stdAddChar ((wCoeff t : ZMod N) * d ^ 2 +
                  ((vCoeff t : ZMod N) * x) * d + (uCoeff t : ZMod N) * x ^ 2)) 0 := by
        rw [dftCoeff_zero]
        refine Finset.expect_congr rfl fun d _ ↦ ?_
        congr 2; ring
      rw [heq_dft]
      exact norm_dftCoeff_slice_bound hN (m := 192) (by omega) hInt hcard hε hslice hw
        ((vCoeff t : ZMod N) * x) ((uCoeff t : ZMod N) * x ^ 2)
  · have hnot : ¬(uCoeff t = 0 ∧ wCoeff t = 0) := fun h ↦ hu h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Finset.expect_comm,
      show tupleWeight t = 128 * (Nat.sqrt (8 * (uCoeff t).natAbs) + 1) by simp [tupleWeight, hu]]
    refine norm_expect_le_of_forall fun d ↦ ?_
    rcases exists_interval_decomp_gowersF_d hN d with
      ⟨k, I, ε, hk, _, hInt, hcard, hε, hslice⟩
    have heq_dft :
        (𝔼 x : ZMod N,
          ((gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) *
              gowersF N (x + 3 * d) : ℝ) : ℂ) *
            stdAddChar ((uCoeff t : ZMod N) * x ^ 2 + (vCoeff t : ZMod N) * x * d +
              (wCoeff t : ZMod N) * d ^ 2)) =
          dftCoeff (fun x : ZMod N ↦
            ((gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) *
                gowersF N (x + 3 * d) : ℝ) : ℂ) *
              stdAddChar ((uCoeff t : ZMod N) * x ^ 2 +
                ((vCoeff t : ZMod N) * d) * x + (wCoeff t : ZMod N) * d ^ 2)) 0 := by
      rw [dftCoeff_zero]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      congr 2; ring
    rw [heq_dft]
    exact norm_dftCoeff_slice_bound hN (m := 128) (by omega) hInt hcard hε hslice hu
      ((vCoeff t : ZMod N) * d) ((wCoeff t : ZMod N) * d ^ 2)

/-- For every `6000 ≤ N`, the 4-term arithmetic progression expectation of `gowersG N`
satisfies $|\mathrm{expectAP4}(G) - 2\,\mathrm{expectAP4}(F)| \le 2^{18} N^{-1/2}\log N$. -/
theorem lemma4_abs_expectAP4_gowersG_sub_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    |expectAP4 (gowersG N) - 2 * expectAP4 (gowersF N)| ≤
      (2 : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  let F4 : ZMod N → ZMod N → ℝ := fun x d ↦
    gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) * gowersF N (x + 3 * d)
  let term : ℤ × ℤ × ℤ × ℤ → ℂ := fun t ↦
    𝔼 x : ZMod N, 𝔼 d : ZMod N, (F4 x d : ℂ) *
      stdAddChar ((uCoeff t : ZMod N) * x ^ 2 + (vCoeff t : ZMod N) * x * d +
        (wCoeff t : ZMod N) * d ^ 2)
  have hexpG :
      ((expectAP4 (gowersG N) : ℝ) : ℂ) = ∑ t ∈ quadExps4, term t := by
    rw [expectAP4_apply, ofReal_expect]
    simp_rw [ofReal_expect, Complex.ofReal_mul, gowersG_ofReal_eq, ← sum_quadExps_stdAddChar]
    have hpt (x d : ZMod N) :
        ((gowersF N x : ℂ) * ∑ p ∈ quadExps, stdAddChar ((p : ZMod N) * x ^ 2)) *
            ((gowersF N (x + d) : ℂ) *
              ∑ q ∈ quadExps, stdAddChar ((q : ZMod N) * (x + d) ^ 2)) *
            ((gowersF N (x + 2 * d) : ℂ) *
              ∑ r ∈ quadExps, stdAddChar ((r : ZMod N) * (x + 2 * d) ^ 2)) *
            ((gowersF N (x + 3 * d) : ℂ) *
              ∑ s ∈ quadExps, stdAddChar ((s : ZMod N) * (x + 3 * d) ^ 2)) =
          ∑ t ∈ quadExps4, (F4 x d : ℂ) *
            stdAddChar ((uCoeff t : ZMod N) * x ^ 2 + (vCoeff t : ZMod N) * x * d +
              (wCoeff t : ZMod N) * d ^ 2) := by
      have hprod := prod_four_sum_quadExps
        (fun p ↦ stdAddChar ((p : ZMod N) * x ^ 2))
        (fun q ↦ stdAddChar ((q : ZMod N) * (x + d) ^ 2))
        (fun r ↦ stdAddChar ((r : ZMod N) * (x + 2 * d) ^ 2))
        (fun s ↦ stdAddChar ((s : ZMod N) * (x + 3 * d) ^ 2))
      rw [show ((gowersF N x : ℂ) * ∑ p ∈ quadExps, stdAddChar ((p : ZMod N) * x ^ 2)) *
          ((gowersF N (x + d) : ℂ) *
            ∑ q ∈ quadExps, stdAddChar ((q : ZMod N) * (x + d) ^ 2)) *
          ((gowersF N (x + 2 * d) : ℂ) *
            ∑ r ∈ quadExps, stdAddChar ((r : ZMod N) * (x + 2 * d) ^ 2)) *
          ((gowersF N (x + 3 * d) : ℂ) *
            ∑ s ∈ quadExps, stdAddChar ((s : ZMod N) * (x + 3 * d) ^ 2)) =
          (F4 x d : ℂ) *
            ((∑ p ∈ quadExps, stdAddChar ((p : ZMod N) * x ^ 2)) *
              (∑ q ∈ quadExps, stdAddChar ((q : ZMod N) * (x + d) ^ 2)) *
              (∑ r ∈ quadExps, stdAddChar ((r : ZMod N) * (x + 2 * d) ^ 2)) *
              (∑ s ∈ quadExps, stdAddChar ((s : ZMod N) * (x + 3 * d) ^ 2))) by
        dsimp only [F4]; push_cast; ring, hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; simp only [uCoeff, vCoeff, wCoeff]; push_cast; ring
    simp_rw [hpt, Finset.expect_sum_comm]
    rfl
  have hterm_zero : ∀ t : ℤ × ℤ × ℤ × ℤ, uCoeff t = 0 → vCoeff t = 0 → wCoeff t = 0 →
      term t = ((expectAP4 (gowersF N) : ℝ) : ℂ) := by
    intro t hu hv hw
    dsimp only [term, F4]
    rw [expectAP4_apply, ofReal_expect]
    simp_rw [ofReal_expect]
    refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun d _ ↦ ?_
    simp [hu, hv, hw]
  have hmain_eq :
      term (1, -3, 3, -1) = ((expectAP4 (gowersF N) : ℝ) : ℂ) ∧
        term (-1, 3, -3, 1) = ((expectAP4 (gowersF N) : ℝ) : ℂ) :=
    ⟨hterm_zero (1, -3, 3, -1) (by decide) (by decide) (by decide),
      hterm_zero (-1, 3, -3, 1) (by decide) (by decide) (by decide)⟩
  have hdiff :
      ((expectAP4 (gowersG N) - 2 * expectAP4 (gowersF N) : ℝ) : ℂ) =
        ∑ t ∈ quadExps4, (if uCoeff t = 0 ∧ wCoeff t = 0 then (0 : ℂ) else term t) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, hexpG]
    have hsplit :
        ∑ t ∈ quadExps4, term t =
          (∑ t ∈ quadExps4, (if uCoeff t = 0 ∧ wCoeff t = 0 then term t else 0)) +
            ∑ t ∈ quadExps4, (if uCoeff t = 0 ∧ wCoeff t = 0 then (0 : ℂ) else term t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : uCoeff t = 0 ∧ wCoeff t = 0 <;> simp [h]
    have hzero_sum :
        (∑ t ∈ quadExps4, (if uCoeff t = 0 ∧ wCoeff t = 0 then term t else 0)) =
          2 * ((expectAP4 (gowersF N) : ℝ) : ℂ) := by
      have hcongr :
          ∑ t ∈ quadExps4, (if uCoeff t = 0 ∧ wCoeff t = 0 then term t else 0) =
            ∑ t ∈ ({(1, -3, 3, -1), (-1, 3, -3, 1)} : Finset (ℤ × ℤ × ℤ × ℤ)), term t := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext t
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, h⟩
          exact (quadExps4_u_w_zero_iff ht).mp h
        · intro h
          have ht : t ∈ quadExps4 := by
            rcases h with rfl | rfl <;>
            simp [quadExps4, quadExps3, quadExps]
          exact ⟨ht, (quadExps4_u_w_zero_iff ht).mpr h⟩
      rw [hcongr, Finset.sum_pair (by decide), hmain_eq.1, hmain_eq.2, two_mul]
    rw [hsplit, hzero_sum]
    ring
  have hlogN_nonneg : 0 ≤ Real.log N := by linarith [eight_lt_log_of_le hN]
  have hN_rpow_nonneg : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  calc
    |expectAP4 (gowersG N) - 2 * expectAP4 (gowersF N)|
      = ‖((expectAP4 (gowersG N) - 2 * expectAP4 (gowersF N) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ t ∈ quadExps4, (if uCoeff t = 0 ∧ wCoeff t = 0 then (0 : ℂ) else term t)‖ := by
        rw [hdiff]
    _ ≤ ∑ t ∈ quadExps4,
          ‖if uCoeff t = 0 ∧ wCoeff t = 0 then (0 : ℂ) else term t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ quadExps4,
          (tupleWeight t : ℝ) * ((9601 / 9600 : ℝ) * Real.log N) * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun t _ ↦ norm_tuple_err_le hN t
    _ = ((∑ t ∈ quadExps4, tupleWeight t : ℕ) : ℝ) * (9601 / 9600 : ℝ) *
          ((N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        push_cast
        ring
    _ = (257408 : ℝ) * (9601 / 9600 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) := by
        rw [sum_tupleWeight_quadExps4]
        norm_num
    _ ≤ (2 : ℝ) ^ 18 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hN_rpow_nonneg hlogN_nonneg)
    _ = (2 : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by ring

/-- Upper bound on the 4-term arithmetic progression expectation of `gowersG N` for every
`6000 ≤ N`:
$\mathrm{expectAP4}(G) \le -1/50000 + 2^{18} N^{-1/2}\log N$. -/
theorem expectAP4_gowersG_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    expectAP4 (gowersG N) ≤
      -(1 / 50000 : ℝ) + (2 : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  have hF := expectAP4_gowersF_le hN
  have hdiff := (abs_le.mp (lemma4_abs_expectAP4_gowersG_sub_le hN)).2
  linarith

end Lemma4AndAP4

end Papers.arxiv_2004_07598
