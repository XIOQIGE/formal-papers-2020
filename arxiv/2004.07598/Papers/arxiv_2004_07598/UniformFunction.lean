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
public import Papers.arxiv_2004_07598.QuadraticModulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Papers.arxiv_2004_07598.QuadraticPhase

/-!
# Normalized $[0, 1]$-Valued Uniform Function `gowersP` and Corollary 5

This module constructs the normalized $[0, 1]$-valued function `gowersP` from `gowersG` on
$\mathbb{Z}_N = \mathbb{Z}/N\mathbb{Z}$ (`ZMod N`) and proves Corollary 5 of W. T. Gowers,
*A uniform set with fewer than expected arithmetic progressions of length 4* (`arXiv:2004.07598v2`),
unconditionally for all moduli $N \ge 2^{136}$ (prime or composite) under standard Lean axioms:

1. **Normalized weight function `gowersP`**:
   $P(x) = (G(x) + 4) / 8 \in [0, 1]$ for all $N \ge 6000$, with Fourier coefficients
   $\widehat{P}(0) = \frac{1}{2} + \widehat{G}(0)/8$ and $\widehat{P}(r) = \widehat{G}(r)/8$
   for $r \ne 0$, yielding mean close to $1/2$ and uniform Fourier bound $64 N^{-1/2} \log N$.
2. **16-term decomposition of `expectAP4 (gowersP N)` and Fourier bounds**:
   expanding $(1/2 + G(x)/8)\cdots(1/2 + G(x+3d)/8)$ splits `expectAP4 (gowersP N)` into
   $0$-bracket ($1/16$), $1$-bracket ($2^{-6} \cdot 4 \mathbb{E}_x G$), $2$-bracket
   ($2^{-8}(3\,\mathrm{expectG\_pair}_1 + 2\,\mathrm{expectG\_pair}_2 +
   \mathrm{expectG\_pair}_3)$), $3$-bracket
   ($2^{-10}(2\,\mathrm{expectAP3}(G) + 2\,\mathrm{expectG\_013})$), and $4$-bracket
   ($2^{-12}\,\mathrm{expectAP4}(G)$) contributions. Using `card_mul_eq_zero_int`, Parseval,
   Cauchy–Schwarz, `norm_dftCoeff_gowersG_le`, and `expectAP4_gowersG_le`, every term is bounded
   unconditionally for all $N \ge 6000$.
3. **Explicit quantitative and asymptotic Corollary 5**:
   combining the five contributions gives `expectAP4_gowersP_le` for all $N \ge 6000$, which
   for $N \ge 2^{136}$ implies `expectAP4 (gowersP N) ≤ 1/16 - 2^(-29)`
   (`expectAP4_gowersP_le_threshold`) and `corollary5_exists_uniform_function_ap4_lt`.

## Main declarations

* `gowersP`, `gowersP_def`, `gowersP_apply`, `gowersP_mem_Icc`: normalized $[0, 1]$-valued
  function $P(x) = (G(x) + 4) / 8$.
* `dftCoeff_gowersP_zero`, `dftCoeff_gowersP_of_ne_zero`, `abs_expect_gowersP_sub_half_le`,
  `norm_dftCoeff_gowersP_ne_zero_le`: Fourier and expectation estimates for `gowersP`.
* `expectG_pair`, `expectG_pair_eq_sum_filter`, `expectG_013`, `expectG_013_eq_sum_dftCoeff`,
  `abs_expectAP3_gowersG_le`, `abs_expectG_013_le`, `abs_expectG_013_le_of_coprime_six`:
  Fourier identities and bounds for the $2$-bracket and $3$-bracket expectations.
* `expectAP4_gowersP_eq`, `expectAP4_gowersP_le`, `expectAP4_gowersP_le_threshold`,
  `corollary5_exists_uniform_function_ap4_lt`: $16$-term decomposition and Corollary 5.

## Source correspondence

* `quadraticexample.tex` (`arXiv:2004.07598v2`):
  - Section 2, Corollary 5 (lines 389–408): `gowersP`, `gowersP_mem_Icc`,
    `dftCoeff_gowersP_zero`, `dftCoeff_gowersP_of_ne_zero`, `abs_expect_gowersP_sub_half_le`,
    `norm_dftCoeff_gowersP_ne_zero_le`.
  - Section 2, Corollary 5 (lines 410–461): `expectG_pair`, `expectG_013`,
    `expectAP4_gowersP_eq`, `expectAP4_gowersP_le`, `expectAP4_gowersP_le_threshold`,
    `corollary5_exists_uniform_function_ap4_lt`.

## Implementation notes

* In `arXiv:2004.07598v2`, Section 2, Corollary 5 (lines 430–460), the $2$-bracket terms are
  written as $2^{-8}(\mathbb{E}_x G(x))^2$ and the $3$-bracket Cauchy–Schwarz bound sets
  $\sum_r |\widehat{G}(2r)|^2 = \sum_r |\widehat{G}(-3r)|^2 = \|\widehat{G}\|_2^2$, both
  implicitly assuming $\gcd(N, 6) = 1$, while lines 456–459 combine the $15$ error terms
  heuristically as $2^7 N^{-1/2} \log N$. Here the exact $16$-term identity and fiberwise
  kernel bound (`card_mul_eq_zero_int`) give unconditional bounds for all $N \ge 6000$ (together
  with the sharpened `Nat.Coprime N 6` specialization for `expectG_013`), yielding the stated
  threshold $1/16 - 2^{-29}$ for every $N \ge 2^{136}$.
-/

public section

open scoped BigOperators Finset ZMod

namespace Papers.arxiv_2004_07598

open ZMod

/-! ### Definition, Range, and Fourier API for `gowersP` -/

section GowersP

/-- Normalized $[0, 1]$-valued weight function $P(x) = (G(x) + 4) / 8$ on `ZMod N`. -/
noncomputable def gowersP (N : ℕ) [NeZero N] (x : ZMod N) : ℝ :=
  (gowersG N x + 4) / 8

/-- Function-level definitional formula for `gowersP`. -/
theorem gowersP_def (N : ℕ) [NeZero N] :
    gowersP N = fun x : ZMod N ↦ (gowersG N x + 4) / 8 := by
  rfl

/-- Pointwise evaluation formula for `gowersP`. -/
@[simp, grind =]
theorem gowersP_apply (N : ℕ) [NeZero N] (x : ZMod N) :
    gowersP N x = (gowersG N x + 4) / 8 := by
  rfl

/-- Pointwise `[0, 1]` range inclusion for `gowersP N` whenever `6000 ≤ N`. -/
theorem gowersP_mem_Icc {N : ℕ} [NeZero N] (hN : 6000 ≤ N) (x : ZMod N) :
    gowersP N x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases gowersG_mem_Icc hN x with ⟨hlo, hhi⟩
  rw [gowersP_apply, Set.mem_Icc]
  constructor <;> linarith

private lemma gowersP_ofReal_eq (N : ℕ) [NeZero N] :
    (fun x : ZMod N ↦ (gowersP N x : ℂ)) =
      (fun _ : ZMod N ↦ (1 / 2 : ℂ)) + fun x : ZMod N ↦ (1 / 8 : ℂ) * (gowersG N x : ℂ) := by
  ext x
  rw [Pi.add_apply, gowersP_apply]
  push_cast
  ring

/-- Zero-frequency Fourier coefficient of `gowersP`: $\widehat{P}(0) = 1/2 + \widehat{G}(0)/8$. -/
theorem dftCoeff_gowersP_zero (N : ℕ) [NeZero N] :
    dftCoeff (fun x : ZMod N ↦ (gowersP N x : ℂ)) 0 =
      (1 / 2 : ℂ) + dftCoeff (fun x : ZMod N ↦ (gowersG N x : ℂ)) 0 / 8 := by
  rw [gowersP_ofReal_eq, dftCoeff_add, dftCoeff_const, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    dftCoeff_const_mul]
  ring

/-- Nonzero-frequency Fourier coefficient of `gowersP`: $\widehat{P}(r) = \widehat{G}(r)/8$
for `r ≠ 0`. -/
theorem dftCoeff_gowersP_of_ne_zero (N : ℕ) [NeZero N] {r : ZMod N} (hr : r ≠ 0) :
    dftCoeff (fun x : ZMod N ↦ (gowersP N x : ℂ)) r =
      dftCoeff (fun x : ZMod N ↦ (gowersG N x : ℂ)) r / 8 := by
  rw [gowersP_ofReal_eq, dftCoeff_add, dftCoeff_const_of_ne_zero (1 / 2 : ℂ) hr, zero_add,
    dftCoeff_const_mul]
  ring

/-- Mean-density deviation bound $|\mathbb{E}_x P(x) - 1/2| \le 64 N^{-1/2}\log N$ for all
`6000 ≤ N`. -/
theorem abs_expect_gowersP_sub_half_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    |𝔼 x : ZMod N, gowersP N x - 1 / 2| ≤ 64 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  have hexp : 𝔼 x : ZMod N, gowersP N x = 1 / 2 + (𝔼 x : ZMod N, gowersG N x) / 8 := by
    have hpt : (fun x : ZMod N ↦ gowersP N x) =
        fun x : ZMod N ↦ (1 / 2 : ℝ) + (1 / 8 : ℝ) * gowersG N x := by
      ext x
      rw [gowersP_apply]
      ring
    rw [hpt, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
      ← Finset.mul_expect]
    ring
  have hsub : 𝔼 x : ZMod N, gowersP N x - 1 / 2 = (𝔼 x : ZMod N, gowersG N x) / 8 := by
    rw [hexp]
    ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
    ← norm_dftCoeff_ofReal_zero (gowersG N)]
  have hG := norm_dftCoeff_gowersG_le hN 0
  linarith

/-- Uniform nonzero-frequency Fourier bound $\|\widehat{P}(r)\| \le 64 N^{-1/2}\log N$ for all
`6000 ≤ N` and `r ≠ 0`. -/
theorem norm_dftCoeff_gowersP_ne_zero_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) {r : ZMod N}
    (hr : r ≠ 0) :
    ‖dftCoeff (fun x : ZMod N ↦ (gowersP N x : ℂ)) r‖ ≤
      64 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  rw [dftCoeff_gowersP_of_ne_zero N hr, norm_div, Complex.norm_ofNat]
  have hG := norm_dftCoeff_gowersG_le hN r
  linarith

end GowersP

/-! ### Two-Bracket and Three-Bracket Expectations and Fourier Bounds -/

section BracketBounds

private lemma ofReal_expect {α : Type*} [Fintype α] (f : α → ℝ) :
    ((𝔼 x : α, f x : ℝ) : ℂ) = 𝔼 x : α, (f x : ℂ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]

private lemma sum_norm_dftCoeff_gowersG_sq_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    ∑ r : ZMod N, ‖dftCoeff (fun x ↦ (gowersG N x : ℂ)) r‖ ^ 2 ≤ 16 := by
  rw [sum_norm_dftCoeff_ofReal_sq]
  calc
    𝔼 x : ZMod N, (gowersG N x) ^ 2 ≤ 𝔼 _x : ZMod N, (16 : ℝ) := by
      refine Finset.expect_le_expect fun x _ ↦ ?_
      have h := abs_gowersG_le_four hN x
      rw [← sq_abs (gowersG N x)]
      nlinarith [abs_nonneg (gowersG N x)]
    _ = 16 := by simp

private lemma sum_norm_dftCoeff_mul_sq_le {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ℤ) :
    ∑ r : ZMod N, ‖dftCoeff f ((k : ZMod N) * r)‖ ^ 2 ≤
      (Nat.gcd k.natAbs N : ℝ) * ∑ s : ZMod N, ‖dftCoeff f s‖ ^ 2 := by
  have hfib :
      ∑ r : ZMod N, ‖dftCoeff f ((k : ZMod N) * r)‖ ^ 2 =
        ∑ s : ZMod N, ∑ _r ∈ Finset.univ.filter (fun r : ZMod N ↦ (k : ZMod N) * r = s),
          ‖dftCoeff f s‖ ^ 2 := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod N))
      (fun r : ZMod N ↦ (k : ZMod N) * r) (fun r : ZMod N ↦ ‖dftCoeff f ((k : ZMod N) * r)‖ ^ 2)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast (by
    set F : Finset (ZMod N) := Finset.univ.filter (fun r : ZMod N ↦ (k : ZMod N) * r = s)
    rcases F.eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
    · simp [hemp]
    · have hr₀_eq : (k : ZMod N) * r₀ = s := (Finset.mem_filter.mp hr₀).2
      have hcard_eq :
          #F = #(Finset.univ.filter (fun z : ZMod N ↦ (k : ZMod N) * z = 0)) := by
        refine Finset.card_nbij (fun r ↦ r - r₀) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
        · intro r hr
          have hr_eq : (k : ZMod N) * r = s := (Finset.mem_filter.mp hr).2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [mul_sub, hr_eq, hr₀_eq, sub_self]
        · intro z hz
          have hz_eq : (k : ZMod N) * z = 0 := (Finset.mem_filter.mp hz).2
          refine ⟨z + r₀, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
            add_sub_cancel_right z r₀⟩
          rw [mul_add, hz_eq, zero_add, hr₀_eq]
      rw [hcard_eq, card_mul_eq_zero_int])

/-- Pairwise shifted second moment of `gowersG N`:
$\mathbb{E}_{x, d \in \mathbb{Z}_N} G(x)\,G(x + m d)$. -/
noncomputable def expectG_pair (N : ℕ) [NeZero N] (m : ℕ) : ℝ :=
  𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N x * gowersG N (x + (m : ZMod N) * d)

/-- Function-level definitional formula for `expectG_pair`. -/
theorem expectG_pair_def (N : ℕ) [NeZero N] :
    expectG_pair N = fun m : ℕ ↦
      𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N x * gowersG N (x + (m : ZMod N) * d) := by
  rfl

/-- Pointwise evaluation formula for `expectG_pair`. -/
@[simp, grind =]
theorem expectG_pair_apply (N : ℕ) [NeZero N] (m : ℕ) :
    expectG_pair N m =
      𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N x * gowersG N (x + (m : ZMod N) * d) := by
  rfl

/-- Exact Fourier identity for `expectG_pair N m`:
$\mathbb{E}_{x, d} G(x)\,G(x + m d) = \sum_{m r = 0} \|\widehat{G}(r)\|^2$. -/
theorem expectG_pair_eq_sum_filter (N : ℕ) [NeZero N] (m : ℕ) :
    expectG_pair N m =
      ∑ r ∈ Finset.univ.filter (fun r : ZMod N ↦ (m : ZMod N) * r = 0),
        ‖dftCoeff (fun x : ZMod N ↦ (gowersG N x : ℂ)) r‖ ^ 2 := by
  classical
  let gR : ZMod N → ℝ := gowersG N
  let gC : ZMod N → ℂ := fun x ↦ (gR x : ℂ)
  have hC :
      ((expectG_pair N m : ℝ) : ℂ) =
        ∑ r ∈ Finset.univ.filter (fun r : ZMod N ↦ (m : ZMod N) * r = 0),
          ((‖dftCoeff gC r‖ ^ 2 : ℝ) : ℂ) := by
    rw [expectG_pair_apply, ofReal_expect]
    simp_rw [ofReal_expect, Complex.ofReal_mul]
    change (𝔼 x : ZMod N, 𝔼 d : ZMod N, gC x * gC (x + (m : ZMod N) * d)) = _
    have hterm (x d : ZMod N) :
        gC x * gC (x + (m : ZMod N) * d) =
          ∑ r : ZMod N, dftCoeff gC r * (gC x * stdAddChar (-((-r) * x))) *
            stdAddChar (((m : ZMod N) * r) * d) := by
      rw [← sum_dftCoeff_mul_stdAddChar gC (x + (m : ZMod N) * d), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hchar : stdAddChar (r * (x + (m : ZMod N) * d)) =
          stdAddChar (-((-r) * x)) * stdAddChar (((m : ZMod N) * r) * d) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hchar]; ring
    simp_rw [hterm, Finset.expect_sum_comm]
    have hsum_all :
        (∑ r : ZMod N, 𝔼 x : ZMod N, 𝔼 d : ZMod N,
            dftCoeff gC r * (gC x * stdAddChar (-((-r) * x))) *
              stdAddChar (((m : ZMod N) * r) * d)) =
          ∑ r : ZMod N, if (m : ZMod N) * r = 0 then ((‖dftCoeff gC r‖ ^ 2 : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpull :
          (𝔼 x : ZMod N, 𝔼 d : ZMod N,
              dftCoeff gC r * (gC x * stdAddChar (-((-r) * x))) *
                stdAddChar (((m : ZMod N) * r) * d)) =
            dftCoeff gC r * dftCoeff gC (-r) *
              𝔼 d : ZMod N, stdAddChar (((m : ZMod N) * r) * d) := by
        simp only [← Finset.mul_expect, ← Finset.expect_mul, ← dftCoeff_apply]
      have hchar_avg :
          (𝔼 d : ZMod N, (stdAddChar (((m : ZMod N) * r) * d) : ℂ)) =
            if (m : ZMod N) * r = 0 then (1 : ℂ) else 0 := by
        have hsum_char :
            (∑ d : ZMod N, (stdAddChar (((m : ZMod N) * r) * d) : ℂ)) =
              if (m : ZMod N) * r = 0 then (N : ℂ) else 0 := by
          simp_rw [mul_comm ((m : ZMod N) * r)]
          have h := AddChar.sum_mulShift ((m : ZMod N) * r) (ZMod.isPrimitive_stdAddChar N)
          rw [ZMod.card] at h
          exact h.trans (by split_ifs <;> simp)
        rw [Fintype.expect_eq_sum_div_card, ZMod.card, hsum_char]
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        by_cases hmr : (m : ZMod N) * r = 0 <;> simp [hmr, hN_ne]
      rw [hpull, hchar_avg, dftCoeff_ofReal_neg gR r, Complex.mul_conj', Complex.ofReal_pow]
      by_cases hmr : (m : ZMod N) * r = 0 <;> simp [hmr]
    rw [hsum_all, ← Finset.sum_filter]
  exact Complex.ofReal_injective (by simpa [gR, gC] using hC)

/-- Nonnegativity of `expectG_pair N m`. -/
theorem expectG_pair_nonneg (N : ℕ) [NeZero N] (m : ℕ) :
    0 ≤ expectG_pair N m := by
  rw [expectG_pair_eq_sum_filter]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Kernel-weighted upper bound on `expectG_pair N m` for `1 ≤ m` and `6000 ≤ N`. -/
theorem expectG_pair_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    expectG_pair N m ≤ (m : ℝ) * 512 ^ 2 * (N : ℝ)⁻¹ * (Real.log N) ^ 2 := by
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hB_sq :
      (512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) ^ 2 =
        512 ^ 2 * (N : ℝ)⁻¹ * (Real.log N) ^ 2 := by
    have hpow : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (Nat.cast_nonneg N),
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [mul_pow, mul_pow, hpow]
  have hcard : #(Finset.univ.filter (fun r : ZMod N ↦ (m : ZMod N) * r = 0)) ≤ m := by
    have hfilt :
        (Finset.univ.filter fun r : ZMod N ↦ (m : ZMod N) * r = 0) =
          Finset.univ.filter fun r : ZMod N ↦ ((m : ℤ) : ZMod N) * r = 0 := by
      ext r; simp
    rw [hfilt, card_mul_eq_zero_int, Int.natAbs_natCast]
    exact Nat.gcd_le_left N (by omega)
  rw [expectG_pair_eq_sum_filter]
  calc
    ∑ r ∈ Finset.univ.filter (fun r : ZMod N ↦ (m : ZMod N) * r = 0),
        ‖dftCoeff (fun x : ZMod N ↦ (gowersG N x : ℂ)) r‖ ^ 2
      ≤ ∑ _r ∈ Finset.univ.filter (fun r : ZMod N ↦ (m : ZMod N) * r = 0),
          (512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) ^ 2 :=
        Finset.sum_le_sum fun r _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_dftCoeff_gowersG_le hN r) 2
    _ = (#(Finset.univ.filter (fun r : ZMod N ↦ (m : ZMod N) * r = 0)) : ℝ) *
          (512 ^ 2 * (N : ℝ)⁻¹ * (Real.log N) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hB_sq]
    _ ≤ (m : ℝ) * (512 ^ 2 * (N : ℝ)⁻¹ * (Real.log N) ^ 2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = (m : ℝ) * 512 ^ 2 * (N : ℝ)⁻¹ * (Real.log N) ^ 2 := by ring

/-- Upper bound $| \mathrm{expectAP3}(G) | \le 8192 N^{-1/2}\log N$ for all `6000 ≤ N`. -/
theorem abs_expectAP3_gowersG_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    |expectAP3 (gowersG N)| ≤ 8192 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  let gC : ZMod N → ℂ := fun x ↦ (gowersG N x : ℂ)
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  calc
    |expectAP3 (gowersG N)|
      = ‖((expectAP3 (gowersG N) : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ r : ZMod N, dftCoeff gC r ^ 2 * dftCoeff gC (-(2 * r))‖ := by
        rw [expectAP3_eq_sum_dftCoeff]
    _ ≤ ∑ r : ZMod N, ‖dftCoeff gC r ^ 2 * dftCoeff gC (-(2 * r))‖ := norm_sum_le _ _
    _ = ∑ r : ZMod N, ‖dftCoeff gC r‖ ^ 2 * ‖dftCoeff gC (-(2 * r))‖ :=
        Finset.sum_congr rfl fun r _ ↦ by rw [norm_mul, norm_pow]
    _ ≤ ∑ r : ZMod N, ‖dftCoeff gC r‖ ^ 2 *
          (512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (norm_dftCoeff_gowersG_le hN (-(2 * r))) (sq_nonneg _)
    _ = (∑ r : ZMod N, ‖dftCoeff gC r‖ ^ 2) *
          (512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) := (Finset.sum_mul _ _ _).symm
    _ ≤ 16 * (512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) :=
        mul_le_mul_of_nonneg_right (sum_norm_dftCoeff_gowersG_sq_le hN) (by positivity)
    _ = 8192 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by ring

/-- Asymmetric three-point progression expectation
$\mathbb{E}_{x, d \in \mathbb{Z}_N} G(x)\,G(x + d)\,G(x + 3d)$. -/
noncomputable def expectG_013 (N : ℕ) [NeZero N] : ℝ :=
  𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N x * gowersG N (x + d) * gowersG N (x + 3 * d)

/-- Definitional formula for `expectG_013`. -/
theorem expectG_013_def (N : ℕ) [NeZero N] :
    expectG_013 N =
      𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N x * gowersG N (x + d) * gowersG N (x + 3 * d) := by
  rfl

/-- Pointwise evaluation formula for `expectG_013`. -/
@[simp, grind =]
theorem expectG_013_apply (N : ℕ) [NeZero N] :
    expectG_013 N =
      𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N x * gowersG N (x + d) * gowersG N (x + 3 * d) := by
  rfl

/-- Exact Fourier identity for `expectG_013 N` valid for every nonzero modulus `N`:
$\mathbb{E}_{x, d} G(x)\,G(x+d)\,G(x+3d) =
\sum_{r \in \mathbb{Z}_N} \widehat{G}(2r)\,\widehat{G}(-3r)\,\widehat{G}(r)$. -/
theorem expectG_013_eq_sum_dftCoeff (N : ℕ) [NeZero N] :
    ((expectG_013 N : ℝ) : ℂ) =
      ∑ r : ZMod N,
        dftCoeff (fun x : ZMod N ↦ (gowersG N x : ℂ)) (2 * r) *
          dftCoeff (fun x : ZMod N ↦ (gowersG N x : ℂ)) (-(3 * r)) *
          dftCoeff (fun x : ZMod N ↦ (gowersG N x : ℂ)) r := by
  let gC : ZMod N → ℂ := fun x ↦ (gowersG N x : ℂ)
  rw [expectG_013_apply, ofReal_expect]
  simp_rw [ofReal_expect, Complex.ofReal_mul]
  change (𝔼 x : ZMod N, 𝔼 d : ZMod N, gC x * gC (x + d) * gC (x + 3 * d)) = _
  have hreidx (x : ZMod N) :
      (𝔼 d : ZMod N, gC x * gC (x + d) * gC (x + 3 * d)) =
        𝔼 y : ZMod N, gC x * gC y * gC (3 * y - 2 * x) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft x)
      (fun d ↦ gC x * gC (x + d) * gC (x + 3 * d))
      (fun y ↦ gC x * gC y * gC (3 * y - 2 * x)) fun d ↦ ?_
    change gC x * gC (x + d) * gC (x + 3 * d) = gC x * gC (x + d) * gC (3 * (x + d) - 2 * x)
    congr 2; ring
  simp_rw [hreidx]
  have hterm (x y : ZMod N) :
      gC x * gC y * gC (3 * y - 2 * x) =
        ∑ r : ZMod N,
          dftCoeff gC r * (gC x * stdAddChar (-(2 * r * x))) *
            (gC y * stdAddChar (-(-(3 * r) * y))) := by
    rw [← sum_dftCoeff_mul_stdAddChar gC (3 * y - 2 * x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hchar : stdAddChar (r * (3 * y - 2 * x)) =
        stdAddChar (-(2 * r * x)) * stdAddChar (-(-(3 * r) * y)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [hchar]; ring
  simp_rw [hterm, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpull :
      (𝔼 x : ZMod N, 𝔼 y : ZMod N,
          dftCoeff gC r * (gC x * stdAddChar (-(2 * r * x))) *
            (gC y * stdAddChar (-(-(3 * r) * y)))) =
        dftCoeff gC r * dftCoeff gC (2 * r) * dftCoeff gC (-(3 * r)) := by
    simp only [← Finset.mul_expect, ← Finset.expect_mul, ← dftCoeff_apply]
  rw [hpull]; ring

private lemma abs_expectG_013_le_of_gcd_bound {N : ℕ} [NeZero N] (hN : 6000 ≤ N) {C : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hprod : (Nat.gcd 2 N : ℝ) * (Nat.gcd 3 N : ℝ) * 16 ^ 2 ≤ C ^ 2) :
    |expectG_013 N| ≤ 512 * C * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  let gC : ZMod N → ℂ := fun x ↦ (gowersG N x : ℂ)
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hsum2 :
      ∑ r : ZMod N, ‖dftCoeff gC (2 * r)‖ ^ 2 ≤ (Nat.gcd 2 N : ℝ) * 16 := by
    have h1 := sum_norm_dftCoeff_mul_sq_le gC 2
    simp only [Int.cast_ofNat] at h1
    rw [show (2 : ℤ).natAbs = 2 by decide] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (sum_norm_dftCoeff_gowersG_sq_le hN)
      (Nat.cast_nonneg _))
  have hsum3 :
      ∑ r : ZMod N, ‖dftCoeff gC (-(3 * r))‖ ^ 2 ≤ (Nat.gcd 3 N : ℝ) * 16 := by
    have h1 := sum_norm_dftCoeff_mul_sq_le gC (-3)
    have heq : (∑ r : ZMod N, ‖dftCoeff gC (((-3 : ℤ) : ZMod N) * r)‖ ^ 2) =
        ∑ r : ZMod N, ‖dftCoeff gC (-(3 * r))‖ ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Int.cast_neg, Int.cast_ofNat, neg_mul]
    rw [heq, show (-3 : ℤ).natAbs = 3 by decide] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (sum_norm_dftCoeff_gowersG_sq_le hN)
      (Nat.cast_nonneg _))
  have hcs_sq :
      (∑ r : ZMod N, ‖dftCoeff gC (2 * r)‖ * ‖dftCoeff gC (-(3 * r))‖) ^ 2 ≤ C ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N))
      (fun r ↦ ‖dftCoeff gC (2 * r)‖) (fun r ↦ ‖dftCoeff gC (-(3 * r))‖)
    have hmul :
        (∑ r : ZMod N, ‖dftCoeff gC (2 * r)‖ ^ 2) *
            (∑ r : ZMod N, ‖dftCoeff gC (-(3 * r))‖ ^ 2) ≤
          ((Nat.gcd 2 N : ℝ) * 16) * ((Nat.gcd 3 N : ℝ) * 16) :=
      mul_le_mul hsum2 hsum3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    linarith
  have hcs : ∑ r : ZMod N, ‖dftCoeff gC (2 * r)‖ * ‖dftCoeff gC (-(3 * r))‖ ≤ C :=
    le_of_sq_le_sq hcs_sq hC_nonneg
  calc
    |expectG_013 N|
      = ‖((expectG_013 N : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ r : ZMod N, dftCoeff gC (2 * r) * dftCoeff gC (-(3 * r)) * dftCoeff gC r‖ := by
        rw [expectG_013_eq_sum_dftCoeff]
    _ ≤ ∑ r : ZMod N, ‖dftCoeff gC (2 * r) * dftCoeff gC (-(3 * r)) * dftCoeff gC r‖ :=
        norm_sum_le _ _
    _ = ∑ r : ZMod N, ‖dftCoeff gC (2 * r)‖ * ‖dftCoeff gC (-(3 * r))‖ * ‖dftCoeff gC r‖ :=
        Finset.sum_congr rfl fun r _ ↦ by rw [norm_mul, norm_mul]
    _ ≤ ∑ r : ZMod N, ‖dftCoeff gC (2 * r)‖ * ‖dftCoeff gC (-(3 * r))‖ *
          (512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (norm_dftCoeff_gowersG_le hN r)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ r : ZMod N, ‖dftCoeff gC (2 * r)‖ * ‖dftCoeff gC (-(3 * r))‖) *
          (512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) := (Finset.sum_mul _ _ _).symm
    _ ≤ C * (512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) :=
        mul_le_mul_of_nonneg_right hcs (by positivity)
    _ = 512 * C * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by ring

/-- Unconditional upper bound $| \mathrm{expectG\_013}\, N | \le 20480 N^{-1/2}\log N$ for all
`6000 ≤ N`. -/
theorem abs_expectG_013_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    |expectG_013 N| ≤ 20480 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  have hg2 : (Nat.gcd 2 N : ℝ) ≤ 2 := by exact_mod_cast Nat.gcd_le_left N (by decide : 0 < 2)
  have hg3 : (Nat.gcd 3 N : ℝ) ≤ 3 := by exact_mod_cast Nat.gcd_le_left N (by decide : 0 < 3)
  have hbound := abs_expectG_013_le_of_gcd_bound hN (C := 40) (by norm_num) (by nlinarith)
  linarith

/-- Sharpened upper bound $| \mathrm{expectG\_013}\, N | \le 8192 N^{-1/2}\log N$ when
`6000 ≤ N` and `Nat.Coprime N 6`. -/
theorem abs_expectG_013_le_of_coprime_six {N : ℕ} [NeZero N] (hN : 6000 ≤ N)
    (hcop : Nat.Coprime N 6) :
    |expectG_013 N| ≤ 8192 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  have hg2 : Nat.gcd 2 N = 1 := (hcop.symm.coprime_dvd_left (by decide : 2 ∣ 6)).gcd_eq_one
  have hg3 : Nat.gcd 3 N = 1 := (hcop.symm.coprime_dvd_left (by decide : 3 ∣ 6)).gcd_eq_one
  have hbound := abs_expectG_013_le_of_gcd_bound hN (C := 16) (by norm_num)
    (by rw [hg2, hg3]; norm_num)
  linarith

end BracketBounds

/-! ### 16-Term Decomposition of `expectAP4 (gowersP N)` and Corollary 5 -/

section Corollary5

private lemma expect_gowersG_shift {N : ℕ} [NeZero N] (k : ZMod N) :
    (𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N (x + k * d)) = 𝔼 x : ZMod N, gowersG N x := by
  have hinner (d : ZMod N) :
      (𝔼 x : ZMod N, gowersG N (x + k * d)) = 𝔼 x : ZMod N, gowersG N x :=
    Fintype.expect_equiv (Equiv.addRight (k * d)) _ _ fun _ ↦ rfl
  rw [Finset.expect_comm]
  simp_rw [hinner]
  exact Finset.expect_const Finset.univ_nonempty _

private lemma expect_gowersG_pair_shift {N : ℕ} [NeZero N] (k : ZMod N) (m : ℕ) :
    (𝔼 x : ZMod N, 𝔼 d : ZMod N,
        gowersG N (x + k * d) * gowersG N (x + (k + (m : ZMod N)) * d)) =
      expectG_pair N m := by
  rw [expectG_pair_apply, Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (k * d)) _ _ fun x ↦ ?_
  change gowersG N (x + k * d) * gowersG N (x + (k + (m : ZMod N)) * d) =
    gowersG N (x + k * d) * gowersG N ((x + k * d) + (m : ZMod N) * d)
  congr 2
  ring

private lemma expect_gowersG_123 {N : ℕ} [NeZero N] :
    (𝔼 x : ZMod N, 𝔼 d : ZMod N,
        gowersG N (x + d) * gowersG N (x + 2 * d) * gowersG N (x + 3 * d)) =
      expectAP3 (gowersG N) := by
  rw [expectAP3_apply, Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight d) _ _ fun x ↦ ?_
  change gowersG N (x + d) * gowersG N (x + 2 * d) * gowersG N (x + 3 * d) =
    gowersG N (x + d) * gowersG N ((x + d) + d) * gowersG N ((x + d) + 2 * d)
  congr 2 <;> ring_nf

private lemma expect_gowersG_023 {N : ℕ} [NeZero N] :
    (𝔼 x : ZMod N, 𝔼 d : ZMod N,
        gowersG N x * gowersG N (x + 2 * d) * gowersG N (x + 3 * d)) =
      expectG_013 N := by
  rw [expectG_013_apply, Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Fintype.expect_equiv (Equiv.neg (ZMod N)) _ _ fun d ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (3 * d)) _ _ fun x ↦ ?_
  change gowersG N x * gowersG N (x + 2 * d) * gowersG N (x + 3 * d) =
    gowersG N (x + 3 * d) * gowersG N ((x + 3 * d) + -d) *
      gowersG N ((x + 3 * d) + 3 * -d)
  rw [show (x + 3 * d) + -d = x + 2 * d by ring,
    show (x + 3 * d) + 3 * -d = x by ring]
  ring

/-- Exact 16-term decomposition of `expectAP4 (gowersP N)` into 0-, 1-, 2-, 3-, and 4-bracket
expectations of `gowersG N`. -/
theorem expectAP4_gowersP_eq (N : ℕ) [NeZero N] :
    expectAP4 (gowersP N) =
      1 / 16 +
        (2 : ℝ) ^ (-6 : ℤ) * (4 * 𝔼 x : ZMod N, gowersG N x) +
        (2 : ℝ) ^ (-8 : ℤ) *
          (3 * expectG_pair N 1 + 2 * expectG_pair N 2 + expectG_pair N 3) +
        (2 : ℝ) ^ (-10 : ℤ) * (2 * expectAP3 (gowersG N) + 2 * expectG_013 N) +
        (2 : ℝ) ^ (-12 : ℤ) * expectAP4 (gowersG N) := by
  have hpt (x d : ZMod N) :
      gowersP N x * gowersP N (x + d) * gowersP N (x + 2 * d) * gowersP N (x + 3 * d) =
        (1 / 16 : ℝ) +
          (2 : ℝ) ^ (-6 : ℤ) * (gowersG N x + gowersG N (x + d) +
            gowersG N (x + 2 * d) + gowersG N (x + 3 * d)) +
          (2 : ℝ) ^ (-8 : ℤ) * (gowersG N x * gowersG N (x + d) +
            gowersG N x * gowersG N (x + 2 * d) + gowersG N x * gowersG N (x + 3 * d) +
            gowersG N (x + d) * gowersG N (x + 2 * d) +
            gowersG N (x + d) * gowersG N (x + 3 * d) +
            gowersG N (x + 2 * d) * gowersG N (x + 3 * d)) +
          (2 : ℝ) ^ (-10 : ℤ) * (gowersG N x * gowersG N (x + d) * gowersG N (x + 2 * d) +
            gowersG N (x + d) * gowersG N (x + 2 * d) * gowersG N (x + 3 * d) +
            gowersG N x * gowersG N (x + d) * gowersG N (x + 3 * d) +
            gowersG N x * gowersG N (x + 2 * d) * gowersG N (x + 3 * d)) +
          (2 : ℝ) ^ (-12 : ℤ) * (gowersG N x * gowersG N (x + d) *
            gowersG N (x + 2 * d) * gowersG N (x + 3 * d)) := by
    simp only [gowersP_apply]; norm_num; ring
  have hpull (c : ℝ) (f : ZMod N → ZMod N → ℝ) :
      (𝔼 x : ZMod N, 𝔼 d : ZMod N, c * f x d) = c * 𝔼 x : ZMod N, 𝔼 d : ZMod N, f x d := by
    simp only [← Finset.mul_expect]
  rw [expectAP4_apply]
  simp_rw [hpt]
  simp only [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [hpull ((2 : ℝ) ^ (-6 : ℤ)), hpull ((2 : ℝ) ^ (-8 : ℤ)), hpull ((2 : ℝ) ^ (-10 : ℤ)),
    hpull ((2 : ℝ) ^ (-12 : ℤ))]
  simp only [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  have e1b : (𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N (x + d)) = 𝔼 x : ZMod N, gowersG N x := by
    have h := expect_gowersG_shift (1 : ZMod N); simp_rw [one_mul] at h; exact h
  have e2bc :
      (𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N (x + d) * gowersG N (x + 2 * d)) =
        expectG_pair N 1 := by
    have h := expect_gowersG_pair_shift (1 : ZMod N) 1
    simp_rw [one_mul, show (1 : ZMod N) + ((1 : ℕ) : ZMod N) = 2 by norm_num] at h; exact h
  have e2bd :
      (𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N (x + d) * gowersG N (x + 3 * d)) =
        expectG_pair N 2 := by
    have h := expect_gowersG_pair_shift (1 : ZMod N) 2
    simp_rw [one_mul, show (1 : ZMod N) + ((2 : ℕ) : ZMod N) = 3 by norm_num] at h; exact h
  have e2cd :
      (𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N (x + 2 * d) * gowersG N (x + 3 * d)) =
        expectG_pair N 1 := by
    have h := expect_gowersG_pair_shift (2 : ZMod N) 1
    simp_rw [show (2 : ZMod N) + ((1 : ℕ) : ZMod N) = 3 by norm_num] at h; exact h
  have e2ab :
      (𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N x * gowersG N (x + d)) = expectG_pair N 1 := by
    simp [expectG_pair_apply]
  have e2ac :
      (𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N x * gowersG N (x + 2 * d)) = expectG_pair N 2 := by
    simp [expectG_pair_apply]
  have e2ad :
      (𝔼 x : ZMod N, 𝔼 d : ZMod N, gowersG N x * gowersG N (x + 3 * d)) = expectG_pair N 3 := by
    simp [expectG_pair_apply]
  rw [e1b, expect_gowersG_shift 2, expect_gowersG_shift 3, e2ab, e2ac, e2ad, e2bc, e2bd, e2cd,
    expect_gowersG_123, expect_gowersG_023, ← expectAP3_apply, ← expectG_013_apply,
    ← expectAP4_apply]
  ring

/-- Explicit quantitative upper bound on `expectAP4 (gowersP N)` valid unconditionally for every
`6000 ≤ N`. -/
theorem expectAP4_gowersP_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    expectAP4 (gowersP N) ≤
      1 / 16 - 1 / 204800000 +
        152 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N +
        10240 * (N : ℝ)⁻¹ * (Real.log N) ^ 2 := by
  have h1 : 𝔼 x : ZMod N, gowersG N x ≤ 512 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N :=
    (abs_le.mp (by rw [← norm_dftCoeff_ofReal_zero]; exact norm_dftCoeff_gowersG_le hN 0)).2
  have hp1 := expectG_pair_le hN (m := 1) (by omega)
  have hp2 := expectG_pair_le hN (m := 2) (by omega)
  have hp3 := expectG_pair_le hN (m := 3) (by omega)
  have h512sq : (512 : ℝ) ^ 2 = 262144 := by norm_num
  simp only [Nat.cast_one, Nat.cast_ofNat, h512sq] at hp1 hp2 hp3
  have h3a := (abs_le.mp (abs_expectAP3_gowersG_le hN)).2
  have h3b := (abs_le.mp (abs_expectG_013_le hN)).2
  have h4 := expectAP4_gowersG_le hN
  have h2_6 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  have h2_8 : (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
  have h2_10 : (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 := by norm_num
  have h2_12 : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
  have h2_18 : (2 : ℝ) ^ 18 = (262144 : ℝ) := by norm_num
  rw [h2_18] at h4
  rw [expectAP4_gowersP_eq, h2_6, h2_8, h2_10, h2_12]
  linarith

/-- Uniform threshold upper bound `expectAP4 (gowersP N) ≤ 1 / 16 - 2 ^ (-29 : ℤ)` for all
`2 ^ 136 ≤ N`. -/
theorem expectAP4_gowersP_le_threshold {N : ℕ} [NeZero N] (hN : 2 ^ 136 ≤ N) :
    expectAP4 (gowersP N) ≤ 1 / 16 - (2 : ℝ) ^ (-29 : ℤ) := by
  have h6000 : 6000 ≤ N := le_trans (by norm_num) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN_one
  have hlog_bd : Real.log N ≤ 8 * (N : ℝ) ^ (1 / 8 : ℝ) := by
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 8 : ℝ))
    rw [Real.log_rpow hN_pos] at hle
    linarith
  have hrpow1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hrpow2 : (N : ℝ)⁻¹ * ((N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_natCast ((N : ℝ) ^ (1 / 8 : ℝ)) 2,
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
    norm_num
  have hpow2 : (N : ℝ) ^ (-(3 / 8 : ℝ)) ≤ (2 : ℝ) ^ (-51 : ℤ) := by
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < ((2 ^ 136 : ℕ) : ℝ))
      (by exact_mod_cast hN : ((2 ^ 136 : ℕ) : ℝ) ≤ N) (by norm_num : -(3 / 8 : ℝ) ≤ 0)
    refine hle.trans_eq ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 136,
      ← Real.rpow_mul (by norm_num), show ((136 : ℕ) : ℝ) * -(3 / 8 : ℝ) = ((-51 : ℤ) : ℝ) by
        norm_num, Real.rpow_intCast]
  have herr1 : 152 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N ≤ 1216 * (N : ℝ) ^ (-(3 / 8 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_bd
      (by positivity : 0 ≤ 152 * (N : ℝ) ^ (-(1 / 2 : ℝ)))
    linarith [show 152 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (8 * (N : ℝ) ^ (1 / 8 : ℝ)) =
      1216 * (N : ℝ) ^ (-(3 / 8 : ℝ)) by rw [← hrpow1]; ring]
  have herr2 : 10240 * (N : ℝ)⁻¹ * (Real.log N) ^ 2 ≤ 655360 * (N : ℝ) ^ (-(3 / 8 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogN_nonneg hlog_bd 2)
      (by positivity : 0 ≤ 10240 * (N : ℝ)⁻¹)
    have hle34 : (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_one (by norm_num)
    have heq : 10240 * (N : ℝ)⁻¹ * (8 * (N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 =
        655360 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← hrpow2]; ring
    linarith
  have hmain := expectAP4_gowersP_le h6000
  have hstep : 656576 * (N : ℝ) ^ (-(3 / 8 : ℝ)) ≤ (2 : ℝ) ^ (-31 : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left hpow2 (by norm_num : (0 : ℝ) ≤ 656576)
    linarith [show (656576 : ℝ) * (2 : ℝ) ^ (-51 : ℤ) ≤ (2 : ℝ) ^ (-31 : ℤ) by norm_num]
  have hnum : 1 / 16 - 1 / 204800000 + (2 : ℝ) ^ (-31 : ℤ) ≤ 1 / 16 - (2 : ℝ) ^ (-29 : ℤ) := by
    norm_num
  linarith

/-- There exists an absolute constant $c > 0$ (witnessed by $c = 2^{-29}$) such that for every
sufficiently large modulus $N \ge 2^{136}$, there exists $P : \mathbb{Z}_N \to [0, 1]$ with
$|\mathbb{E}_x P(x) - 1/2| \le 64 N^{-1/2}\log N$,
$\|\widehat{P}(r)\| \le 64 N^{-1/2}\log N$ for all $r \ne 0$, and
$\mathbb{E}_{x, d} P(x)P(x+d)P(x+2d)P(x+3d) \le 1/16 - c$. -/
theorem corollary5_exists_uniform_function_ap4_lt :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∃ P : ZMod N → ℝ,
        (∀ x : ZMod N, P x ∈ Set.Icc (0 : ℝ) 1) ∧
        |𝔼 x : ZMod N, P x - 1 / 2| ≤ 64 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N ∧
        (∀ r : ZMod N, r ≠ 0 →
          ‖dftCoeff (fun x ↦ (P x : ℂ)) r‖ ≤
            64 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) ∧
        expectAP4 P ≤ 1 / 16 - c := by
  refine ⟨(2 : ℝ) ^ (-29 : ℤ), by positivity, 2 ^ 136, fun N _ hN ↦ ?_⟩
  have h6000 : 6000 ≤ N := le_trans (by norm_num) hN
  exact ⟨gowersP N, gowersP_mem_Icc h6000, abs_expect_gowersP_sub_half_le h6000,
    fun r hr ↦ norm_dftCoeff_gowersP_ne_zero_le h6000 hr,
    expectAP4_gowersP_le_threshold hN⟩

end Corollary5

end Papers.arxiv_2004_07598
