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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2004_07598.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2004_07598.BernoulliSampling
import Papers.arxiv_2004_07598.UniformFunction

/-!
# Uniform Subsets of `ZMod N` with Few 4-Term Arithmetic Progressions

This module establishes the main subset-level theorems, conjecture disproof, integer-sign
remark, and Ruzsa exponent bound of W. T. Gowers, *A uniform set with fewer than expected
arithmetic progressions of length 4* (`arXiv:2004.07598v2`), stated on canonical
`PaperLib.Combinatorics.Additive.UniformProgression` carriers under standard Lean axioms:

1. **Quantitative subset construction (`exists_uniformSet_ap4_lt_threshold`,
   `exists_uniformSet_ap4Count_le_threshold`, `exists_uniformSet_at_two_pow_136`)**:
   applying independent Bernoulli sampling (`exists_sampledSet_fourier_close_and_expectAP4_le`)
   to `gowersP N` yields, for every modulus $N \ge 2^{136}$, a subset $A \subseteq \mathbb{Z}_N$
   that is $(65 N^{-1/2} \log N)$-uniform (`ZMod.IsCyclicFourierUniform`), has density within
   $65 N^{-1/2} \log N$ of $1/2$, and satisfies
   $\mathrm{expectAP4Set}(A) \le 2^{-4} - 2^{-30}$ (equivalently,
   `ZMod.ap4Count A ≤ (2^(-4) - 2^(-30)) * N^2`), together with a concrete unconditional
   non-vacuity witness at $N = 2^{136}$ with density strictly in $(0, 1)$.
2. **Asymptotic uniform-subset theorems (`tendsto_rpow_neg_half_mul_log_atTop`,
   `theorem6_exists_uniformSet_ap4_lt`, `theorem6_exists_uniformSet_seq_tendsto`)**:
   since $N^{-1/2}\log N \to 0$ as $N \to \infty$, there exist absolute constants $c, C > 0$ and
   a sequence of subsets $A_N \subseteq \mathbb{Z}_N$ of asymptotic density $1/2 + o(1)$ such
   that $A_N$ is $(C N^{-1/2}\log N)$-uniform and has 4-AP density at most $2^{-4} - c$ for all
   sufficiently large $N$.
3. **Disproof of Gowers's uniform 4-AP conjecture (`GowersUniformAP4Conjecture`,
   `gowersUniformAP4Conjecture_iff_eventually`, `not_gowersUniformAP4Conjecture`)**:
   refutes the conjecture that for every $\varepsilon > 0$ there exists $c > 0$ such that every
   $c$-uniform subset $A \subseteq \mathbb{Z}_N$ of density $\delta$ contains at least
   $(\delta^4 - \varepsilon) N^2$ four-term progressions, and proves equivalence between its
   all-$N$ and sufficiently-large-$N$ formulations.
4. **Wolf's 18-point $\pm 1$ integer sign construction (`wolfIntSign`,
   `sum_ap4_wolfIntSign_eq`, `finsum_ap4_wolfIntSign_eq`,
   `wolf_remark_exists_pm1_18_ap4_eq_neg_36`)**:
   constructs a $\pm 1$-valued function on $\{1, \dots, 18\}$ (vanishing outside) whose integer
   4-AP sum over $\mathbb{Z}^2$ equals $-36$.
5. **Ruzsa's uniform 4-AP problem at small exponents (`not_ruzsaUniformAP4ProblemAt_four`,
   `not_ruzsaUniformAP4ProblemAt_of_le_four`)**:
   proves `¬ ZMod.RuzsaUniformAP4ProblemAt K` for every $K \le 4$, showing that any valid
   exponent in `ZMod.RuzsaUniformAP4Problem` must satisfy $K \ge 5$.

## Main declarations

* `exists_uniformSet_ap4_lt_threshold`, `exists_uniformSet_ap4Count_le_threshold`,
  `exists_uniformSet_at_two_pow_136`: quantitative uniform subset existence for $N \ge 2^{136}$
  and concrete witness at $N = 2^{136}$.
* `tendsto_rpow_neg_half_mul_log_atTop`, `theorem6_exists_uniformSet_ap4_lt`,
  `theorem6_exists_uniformSet_seq_tendsto`: asymptotic decay of $N^{-1/2}\log N$ and asymptotic
  existence of $(C N^{-1/2}\log N)$-uniform subsets of density $1/2 + o(1)$ with 4-AP density
  at most $2^{-4} - c$.
* `GowersUniformAP4Conjecture`, `gowersUniformAP4Conjecture_def`,
  `gowersUniformAP4Conjecture_iff`, `gowersUniformAP4Conjecture_iff_eventually`,
  `not_gowersUniformAP4Conjecture`: canonical statement, asymptotic-equivalence lemma, and
  refutation of Gowers's uniform 4-AP conjecture.
* `wolfIntSign`, `wolfIntSign_def`, `wolfIntSign_apply`, `wolfIntSign_mem_pm_one`,
  `wolfIntSign_eq_zero_of_not_Icc`, `sum_ap4_wolfIntSign_eq`, `finsum_ap4_wolfIntSign_eq`,
  `wolf_remark_exists_pm1_18_ap4_eq_neg_36`: Wolf's 18-element $\pm 1$ integer sign function
  with 4-AP sum $-36$.
* `not_ruzsaUniformAP4ProblemAt_four`, `not_ruzsaUniformAP4ProblemAt_of_le_four`: refutation of
  `ZMod.RuzsaUniformAP4ProblemAt K` for $K \le 4$.

## Source correspondence

* `quadraticexample.tex` (`arXiv:2004.07598v2`):
  - Section 1, lines 73–78 (mod-$N$ uniform 4-AP conjecture from Gowers `[3]` and its
    disproof): `GowersUniformAP4Conjecture`, `gowersUniformAP4Conjecture_iff_eventually`,
    `not_gowersUniformAP4Conjecture`.
  - Section 2, Remark after Lemma 1, lines 225–228 (Wolf `[6]` $\pm 1$ function on
    $\{1, \dots, 18\}$ with 4-AP sum $-36$): `wolfIntSign`, `sum_ap4_wolfIntSign_eq`,
    `finsum_ap4_wolfIntSign_eq`, `wolf_remark_exists_pm1_18_ap4_eq_neg_36`.
  - Section 2, Theorem 6, lines 463–502 (probabilistic extraction of a
    $C N^{-1/2}\log N$-uniform subset $A \subseteq \mathbb{Z}_N$ of density $1/2 + o(1)$ with
    $\mathbb{E}_{x, d} A(x)A(x+d)A(x+2d)A(x+3d) \le 2^{-4} - c$):
    `exists_uniformSet_ap4_lt_threshold`, `exists_uniformSet_ap4Count_le_threshold`,
    `exists_uniformSet_at_two_pow_136`, `tendsto_rpow_neg_half_mul_log_atTop`,
    `theorem6_exists_uniformSet_ap4_lt`, `theorem6_exists_uniformSet_seq_tendsto`.
  - Section 2, Problem and closing discussion, lines 504–522 (Ruzsa's open problem, Croot–Lev
    `[2]` Problem 3.2): imported `ZMod.RuzsaUniformAP4ProblemAt` and
    `ZMod.RuzsaUniformAP4Problem`, together with `not_ruzsaUniformAP4ProblemAt_four` and
    `not_ruzsaUniformAP4ProblemAt_of_le_four`.

## Implementation notes

* In `arXiv:2004.07598v2`, Section 2, Proof of Theorem 6 (lines 491–496), the equality
  $\mathbb{E}[\mathbb{E}_x A(x)A(x+d)A(x+2d)A(x+3d)] = \mathbb{E}_x P(x)P(x+d)P(x+2d)P(x+3d)$
  is asserted for every non-zero $d \in \mathbb{Z}_N$; for even $N$ or $3 \mid N$, steps with
  $2d = 0$ or $3d = 0$ create repeated points among $x, x+d, x+2d, x+3d$. Using the general
  torsion bound $+ 4/N$ from `BernoulliSampling.lean` (`integral_expectAP4Set_le`), Theorem 6
  holds unconditionally for all moduli $N \ge 2^{136}$ (prime or composite).
-/

public section

open scoped BigOperators Finset Topology ZMod

namespace Papers.arxiv_2004_07598

open Filter Finset ZMod

/-! ### Quantitative Uniform Subset Construction for $N \ge 2^{136}$ -/

section QuantitativeSubset

private lemma four_mul_nat_mul_exp_neg_sq_log_lt {N : ℕ} (hN : 2 ^ 136 ≤ N) :
    4 * (N : ℝ) * Real.exp (-(Real.log (N : ℝ)) ^ 2) < 4 * (2 : ℝ) ^ (-29 : ℤ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbase : ((2 : ℝ) ^ (136 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_ge : 136 * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hle := Real.log_le_log (by positivity) hbase
    rwa [Real.log_pow, Nat.cast_ofNat] at hle
  have hlogN_gt : (93 : ℝ) < Real.log (N : ℝ) := by nlinarith
  have hsq_gt : Real.log (N : ℝ) + 30 * Real.log 2 < (Real.log (N : ℝ)) ^ 2 := by
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hexp_eq :
      Real.exp (Real.log (N : ℝ) + 30 * Real.log 2) = (N : ℝ) * (2 : ℝ) ^ (30 : ℕ) := by
    rw [Real.exp_add, Real.exp_log hN_pos,
      show (30 : ℝ) * Real.log 2 = ((30 : ℕ) : ℝ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have hexp_lt : (N : ℝ) * (2 : ℝ) ^ (30 : ℕ) < Real.exp ((Real.log (N : ℝ)) ^ 2) :=
    hexp_eq ▸ Real.exp_lt_exp.mpr hsq_gt
  have hinv_lt :
      Real.exp (-(Real.log (N : ℝ)) ^ 2) < ((N : ℝ) * (2 : ℝ) ^ (30 : ℕ))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) hexp_lt
  have hmul_lt :
      4 * (N : ℝ) * Real.exp (-(Real.log (N : ℝ)) ^ 2) < 4 * ((2 : ℝ) ^ (30 : ℕ))⁻¹ := by
    have h1 := mul_lt_mul_of_pos_left hinv_lt (by positivity : (0 : ℝ) < 4 * (N : ℝ))
    have h2 : 4 * (N : ℝ) * ((N : ℝ) * (2 : ℝ) ^ (30 : ℕ))⁻¹ = 4 * ((2 : ℝ) ^ (30 : ℕ))⁻¹ := by
      field_simp [hN_pos.ne']
    exact h1.trans_eq h2
  exact hmul_lt.trans (by norm_num)

/-- Quantitative existence of a uniform subset with fewer than expected 4-term arithmetic
progressions: for every modulus `2 ^ 136 ≤ N`, there exists `A : Finset (ZMod N)` that is
`(65 * N ^ (-1/2) * log N)`-uniform, has density `#A / N` within `65 * N ^ (-1/2) * log N` of
`1 / 2`, and satisfies `expectAP4Set A ≤ 2 ^ (-4) - 2 ^ (-30)`. -/
theorem exists_uniformSet_ap4_lt_threshold {N : ℕ} [NeZero N] (hN : 2 ^ 136 ≤ N) :
    ∃ A : Finset (ZMod N),
      ZMod.IsCyclicFourierUniform A (65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) ∧
      |(#A : ℝ) / (N : ℝ) - 1 / 2| ≤ 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N ∧
      expectAP4Set A ≤ (2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ) := by
  have h6000 : 6000 ≤ N := le_trans (by norm_num) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h4N : 4 / (N : ℝ) ≤ (2 : ℝ) ^ (-29 : ℤ) / 4 := by
    rw [div_le_iff₀ hN_pos]
    have hle : ((2 ^ 136 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-29 : ℤ) / 4)
    have hnum : (4 : ℝ) ≤ (2 : ℝ) ^ (-29 : ℤ) / 4 * ((2 ^ 136 : ℕ) : ℝ) := by norm_num
    exact hnum.trans hmul
  obtain ⟨A, hfour, hap4⟩ := exists_sampledSet_fourier_close_and_expectAP4_le (gowersP N)
    (gowersP_mem_Icc h6000) (c := (2 : ℝ) ^ (-29 : ℤ)) (by positivity)
    (expectAP4_gowersP_le_threshold hN) h4N (four_mul_nat_mul_exp_neg_sq_log_lt hN)
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [isCyclicFourierUniform_iff_setDftCoeff]
    intro r hr
    have hdiff := hfour r
    have hP := norm_dftCoeff_gowersP_ne_zero_le h6000 hr
    have htri :
        ‖setDftCoeff A r‖ ≤
          ‖setDftCoeff A r - dftCoeff (fun x ↦ (gowersP N x : ℂ)) r‖ +
            ‖dftCoeff (fun x ↦ (gowersP N x : ℂ)) r‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (setDftCoeff A r - dftCoeff (fun x ↦ (gowersP N x : ℂ)) r)
        (dftCoeff (fun x ↦ (gowersP N x : ℂ)) r)
    linarith
  · have hdiff0 := hfour 0
    rw [setDftCoeff_zero, dftCoeff_ofReal_zero] at hdiff0
    have hcast :
        (((#A : ℝ) / (N : ℝ) - 𝔼 x : ZMod N, gowersP N x : ℝ) : ℂ) =
          (#A : ℂ) / (N : ℂ) - ((𝔼 x : ZMod N, gowersP N x : ℝ) : ℂ) := by
      push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs] at hdiff0
    have hmean := abs_expect_gowersP_sub_half_le h6000
    have htri := abs_add_le ((#A : ℝ) / (N : ℝ) - 𝔼 x : ZMod N, gowersP N x)
      (𝔼 x : ZMod N, gowersP N x - 1 / 2)
    rw [sub_add_sub_cancel] at htri
    linarith
  · exact hap4.trans_eq (by norm_num)

/-- Progression-count form of the quantitative subset construction: for every modulus
`2 ^ 136 ≤ N`, there exists `A : Finset (ZMod N)` that is `(65 * N ^ (-1/2) * log N)`-uniform,
has density `#A / N` within `65 * N ^ (-1/2) * log N` of `1 / 2`, and satisfies
`(ZMod.ap4Count A : ℝ) ≤ (2 ^ (-4) - 2 ^ (-30)) * N ^ 2`. -/
theorem exists_uniformSet_ap4Count_le_threshold {N : ℕ} [NeZero N] (hN : 2 ^ 136 ≤ N) :
    ∃ A : Finset (ZMod N),
      ZMod.IsCyclicFourierUniform A (65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) ∧
      |(#A : ℝ) / (N : ℝ) - 1 / 2| ≤ 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N ∧
      (ZMod.ap4Count A : ℝ) ≤ ((2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ)) * (N : ℝ) ^ 2 := by
  obtain ⟨A, hunif, hdens, hap4⟩ := exists_uniformSet_ap4_lt_threshold hN
  refine ⟨A, hunif, hdens, ?_⟩
  have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))
  rw [expectAP4Set_eq_ap4Count_div_sq, div_le_iff₀ hN_sq_pos] at hap4
  exact hap4

private lemma err_two_pow_136_lt_quarter :
    65 * ((2 ^ 136 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log ((2 ^ 136 : ℕ) : ℝ) < 1 / 4 := by
  have hrpow : ((2 ^ 136 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-68 : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 136,
      ← Real.rpow_mul (by norm_num),
      show ((136 : ℕ) : ℝ) * -(1 / 2 : ℝ) = ((-68 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  have hlog : Real.log ((2 ^ 136 : ℕ) : ℝ) < 136 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  rw [hrpow]
  have h1 :
      65 * (2 : ℝ) ^ (-68 : ℤ) * Real.log ((2 ^ 136 : ℕ) : ℝ) <
        65 * (2 : ℝ) ^ (-68 : ℤ) * 136 :=
    mul_lt_mul_of_pos_left hlog (by positivity)
  exact h1.trans (by norm_num)

/-- Concrete unconditional non-vacuity witness at `N = 2 ^ 136`: there exists a subset
`A : Finset (ZMod (2 ^ 136))` with density strictly in `(0, 1)`, Fourier uniformity at most
`65 * (2 ^ 136) ^ (-1/2) * log (2 ^ 136)`, and normalized 4-AP density at most
`2 ^ (-4) - 2 ^ (-30)`. -/
theorem exists_uniformSet_at_two_pow_136 :
    ∃ A : Finset (ZMod (2 ^ 136)),
      0 < (#A : ℝ) / ((2 ^ 136 : ℕ) : ℝ) ∧
      (#A : ℝ) / ((2 ^ 136 : ℕ) : ℝ) < 1 ∧
      ZMod.IsCyclicFourierUniform A
        (65 * ((2 ^ 136 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log ((2 ^ 136 : ℕ) : ℝ)) ∧
      expectAP4Set A ≤ (2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ) := by
  have : NeZero (2 ^ 136) := ⟨by positivity⟩
  obtain ⟨A, hunif, hdens, hap4⟩ := exists_uniformSet_ap4_lt_threshold (N := 2 ^ 136) le_rfl
  have herr := err_two_pow_136_lt_quarter
  have hbounds := abs_le.mp hdens
  exact ⟨A, by linarith, by linarith, hunif, hap4⟩

end QuantitativeSubset

/-! ### Asymptotic Decay and Asymptotic Uniform-Subset Theorems -/

section AsymptoticsAndTheorem6

/-- Asymptotic decay `(N : ℝ) ^ (-(1 / 2)) * Real.log N → 0` as `N → ∞`. -/
theorem tendsto_rpow_neg_half_mul_log_atTop :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) atTop (nhds 0) := by
  have hupper : Tendsto (fun N : ℕ ↦ 4 * (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using h0.const_mul (4 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    exact mul_nonneg (by positivity) (Real.log_nonneg hN1)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlog_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hN_pos] at hle
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (Real.rpow_nonneg hN_pos.le (-(1 / 2 : ℝ)))
    have hrpow :
        (N : ℝ) ^ (-(1 / 2 : ℝ)) * (4 * (N : ℝ) ^ (1 / 4 : ℝ)) =
          4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add hN_pos]
      norm_num
    exact hmul.trans_eq hrpow

/-- Existence of absolute constants `c, C > 0` and a vanishing error sequence `err : ℕ → ℝ`
such that for all sufficiently large moduli `N`, there is a `(C * N ^ (-1/2) * log N)`-uniform
subset `A : Finset (ZMod N)` with `|#A / N - 1 / 2| ≤ err N` and
`expectAP4Set A ≤ 2 ^ (-4) - c`. -/
theorem theorem6_exists_uniformSet_ap4_lt :
    ∃ c > 0, ∃ C > 0, ∃ err : ℕ → ℝ,
      Tendsto err atTop (nhds 0) ∧
      ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∃ A : Finset (ZMod N),
          ZMod.IsCyclicFourierUniform A (C * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) ∧
          |(#A : ℝ) / (N : ℝ) - 1 / 2| ≤ err N ∧
          expectAP4Set A ≤ (2 : ℝ) ^ (-4 : ℤ) - c := by
  refine ⟨(2 : ℝ) ^ (-30 : ℤ), by positivity, 65, by norm_num,
    fun N ↦ 65 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N), ?_, 2 ^ 136, fun N _ hN ↦ ?_⟩
  · simpa [mul_zero] using tendsto_rpow_neg_half_mul_log_atTop.const_mul (65 : ℝ)
  · obtain ⟨A, hunif, hdens, hap4⟩ := exists_uniformSet_ap4_lt_threshold hN
    exact ⟨A, hunif, by linarith, hap4⟩

/-- Sequence-level formulation of the main uniform-subset theorem: there exist absolute
constants `c, C > 0`, a threshold `N₀ ≥ 1`, and a family `A : ∀ N, Finset (ZMod N)` whose
densities `#(A N) / N` converge to `1 / 2` as `N → ∞`, such that for every `N ≥ N₀`, `A N` is
`(C * N ^ (-1/2) * log N)`-uniform and has 4-AP expectation at most `2 ^ (-4) - c`
(equivalently, `ZMod.ap4Count (A N) ≤ (2 ^ (-4) - c) * N ^ 2`). -/
theorem theorem6_exists_uniformSet_seq_tendsto :
    ∃ c > 0, ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∃ A : ∀ N : ℕ, Finset (ZMod N),
        Tendsto (fun N : ℕ ↦ (#(A N) : ℝ) / (N : ℝ)) atTop (nhds (1 / 2)) ∧
        ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
          ZMod.IsCyclicFourierUniform (A N) (C * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) ∧
          expectAP4Set (A N) ≤ (2 : ℝ) ^ (-4 : ℤ) - c ∧
          (ZMod.ap4Count (A N) : ℝ) ≤ ((2 : ℝ) ^ (-4 : ℤ) - c) * (N : ℝ) ^ 2 := by
  classical
  have hwit : ∀ (N : ℕ) [NeZero N], 2 ^ 136 ≤ N →
      ∃ B : Finset (ZMod N),
        ZMod.IsCyclicFourierUniform B (65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) ∧
        |(#B : ℝ) / (N : ℝ) - 1 / 2| ≤ 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N ∧
        expectAP4Set B ≤ (2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ) :=
    fun _ _ hN ↦ exists_uniformSet_ap4_lt_threshold hN
  let A : ∀ N : ℕ, Finset (ZMod N) := fun N ↦
    if hN : 2 ^ 136 ≤ N then
      @Classical.choose _ _ (@hwit N ⟨by omega⟩ hN)
    else ∅
  have hA_spec : ∀ (N : ℕ) [NeZero N], 2 ^ 136 ≤ N →
      ZMod.IsCyclicFourierUniform (A N) (65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) ∧
        |(#(A N) : ℝ) / (N : ℝ) - 1 / 2| ≤ 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N ∧
        expectAP4Set (A N) ≤ (2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ) := by
    intro N hNe hN
    have hAN : A N = @Classical.choose _ _ (@hwit N ⟨by omega⟩ hN) := by
      dsimp only [A]; split_ifs; rfl
    have hsub : (⟨by omega⟩ : NeZero N) = hNe := Subsingleton.elim _ _
    rw [hAN, hsub]
    exact Classical.choose_spec (@hwit N hNe hN)
  refine ⟨(2 : ℝ) ^ (-30 : ℤ), by positivity, 65, by norm_num, 2 ^ 136, by norm_num, A, ?_,
    fun N _ hN ↦ ?_⟩
  · have herr :
        Tendsto (fun N : ℕ ↦ 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) atTop (nhds 0) := by
      have h := tendsto_rpow_neg_half_mul_log_atTop.const_mul (65 : ℝ)
      simpa only [mul_assoc, mul_zero] using h
    have hsub : Tendsto (fun N : ℕ ↦ (#(A N) : ℝ) / (N : ℝ) - 1 / 2) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [eventually_ge_atTop (2 ^ 136)] with N hN
      have : NeZero N := ⟨by omega⟩
      rw [Real.norm_eq_abs]
      exact (hA_spec N hN).2.1
    simpa only [sub_add_cancel, zero_add] using hsub.add_const (1 / 2 : ℝ)
  · rcases hA_spec N hN with ⟨hunif, _, hap4⟩
    have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))
    have hcnt :
        (ZMod.ap4Count (A N) : ℝ) ≤
          ((2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ)) * (N : ℝ) ^ 2 := by
      have h1 := hap4
      rw [expectAP4Set_eq_ap4Count_div_sq, div_le_iff₀ hN_sq_pos] at h1
      exact h1
    exact ⟨hunif, hap4, hcnt⟩

end AsymptoticsAndTheorem6

/-! ### Disproof of Gowers's Uniform 4-AP Conjecture -/

section ConjectureDisproof

/-- The cyclic-group uniform 4-AP conjecture asserting that for every error tolerance `ε > 0`,
there exists a uniformity threshold `c > 0` such that every `c`-uniform subset
`A : Finset (ZMod N)` contains at least `((#A / N) ^ 4 - ε) * N ^ 2` four-term arithmetic
progressions. -/
def GowersUniformAP4Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    ZMod.IsCyclicFourierUniform A c →
      (((#A : ℝ) / (N : ℝ)) ^ 4 - ε) * (N : ℝ) ^ 2 ≤ (ZMod.ap4Count A : ℝ)

/-- Definitional formula for `GowersUniformAP4Conjecture`. -/
theorem gowersUniformAP4Conjecture_def :
    GowersUniformAP4Conjecture =
      (∀ ε : ℝ, 0 < ε → ∃ c > 0, ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
        ZMod.IsCyclicFourierUniform A c →
          (((#A : ℝ) / (N : ℝ)) ^ 4 - ε) * (N : ℝ) ^ 2 ≤ (ZMod.ap4Count A : ℝ)) := by
  rfl

/-- Logical characterization of `GowersUniformAP4Conjecture`. -/
@[simp, grind =]
theorem gowersUniformAP4Conjecture_iff :
    GowersUniformAP4Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
        ZMod.IsCyclicFourierUniform A c →
          (((#A : ℝ) / (N : ℝ)) ^ 4 - ε) * (N : ℝ) ^ 2 ≤ (ZMod.ap4Count A : ℝ) := by
  rfl

/-- Equivalence between `GowersUniformAP4Conjecture` and its asymptotic `∃ N₀, ∀ N ≥ N₀`
formulation: shrinking `c` below `(N₀ + 1)⁻¹` rules out all nonempty proper `c`-uniform subsets
for `N < N₀` via `ZMod.inv_card_le_of_isCyclicFourierUniform`, while `∅` and `Finset.univ`
satisfy the lower bound trivially. -/
theorem gowersUniformAP4Conjecture_iff_eventually :
    GowersUniformAP4Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∃ N₀ : ℕ,
        ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ A : Finset (ZMod N),
          ZMod.IsCyclicFourierUniform A c →
            (((#A : ℝ) / (N : ℝ)) ^ 4 - ε) * (N : ℝ) ^ 2 ≤ (ZMod.ap4Count A : ℝ) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨c, hc, hbound⟩ := h ε hε
    exact ⟨c, hc, 0, fun N _ _ A hunif ↦ hbound N A hunif⟩
  · obtain ⟨c₀, hc₀, N₀, hN₀⟩ := h ε hε
    let c : ℝ := min c₀ (((N₀ : ℝ) + 1)⁻¹)
    have hc_pos : 0 < c := lt_min hc₀ (inv_pos.mpr (by positivity))
    refine ⟨c, hc_pos, fun N _ A hunif ↦ ?_⟩
    by_cases hN : N₀ ≤ N
    · exact hN₀ N hN A (hunif.mono (min_le_left _ _))
    · by_cases hempty : A = ∅
      · subst hempty
        simp only [Finset.card_empty, Nat.cast_zero, zero_div, ap4Count_empty]
        have hnonpos : ((0 : ℝ) ^ 4 - ε) * (N : ℝ) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg (N : ℝ))
        exact hnonpos
      · by_cases huniv : A = Finset.univ
        · subst huniv
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
          rw [Finset.card_univ, ZMod.card, div_self hN_ne, one_pow, ap4Count_univ, Nat.cast_pow]
          nlinarith [sq_nonneg (N : ℝ)]
        · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
          have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
          have hle_inv : (N : ℝ)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ :=
            (ZMod.inv_card_le_of_isCyclicFourierUniform hA_ne huniv hunif).trans
              (min_le_right _ _)
          have hN_ge : (N₀ : ℝ) + 1 ≤ (N : ℝ) :=
            (inv_le_inv₀ hN_pos (by positivity)).mp hle_inv
          have hN_lt : (N : ℝ) < (N₀ : ℝ) := by exact_mod_cast lt_of_not_ge hN
          linarith

private lemma exists_large_N_err_le {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 2 ^ 136 ≤ N ∧ 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N ≤ η := by
  have herr :
      Tendsto (fun N : ℕ ↦ 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N) atTop (nhds 0) := by
    have h := tendsto_rpow_neg_half_mul_log_atTop.const_mul (65 : ℝ)
    simpa only [mul_assoc, mul_zero] using h
  have hev : ∀ᶠ N : ℕ in atTop,
      2 ^ 136 ≤ N ∧ 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N < η :=
    (eventually_ge_atTop (2 ^ 136)).and ((tendsto_order.mp herr).2 η hη)
  obtain ⟨N, hN, hlt⟩ := hev.exists
  exact ⟨N, hN, hlt.le⟩

/-- Disproof of `GowersUniformAP4Conjecture`. -/
theorem not_gowersUniformAP4Conjecture : ¬ GowersUniformAP4Conjecture := by
  intro hconj
  obtain ⟨c, hc, hbound⟩ := hconj ((2 : ℝ) ^ (-31 : ℤ)) (by positivity)
  set η : ℝ := min c ((2 : ℝ) ^ (-33 : ℤ))
  have hη : 0 < η := lt_min hc (by positivity)
  obtain ⟨N, hN, herr⟩ := exists_large_N_err_le hη
  have : NeZero N := ⟨by omega⟩
  obtain ⟨A, hunif, hdens, hap4⟩ := exists_uniformSet_ap4Count_le_threshold hN
  have hunif_c : ZMod.IsCyclicFourierUniform A c :=
    hunif.mono (herr.trans (min_le_left _ _))
  have hlow := hbound N A hunif_c
  set δ : ℝ := (#A : ℝ) / (N : ℝ)
  have hδ_ge : 1 / 2 - (2 : ℝ) ^ (-33 : ℤ) ≤ δ := by
    have h1 := (abs_le.mp hdens).1
    have h2 : 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N ≤ (2 : ℝ) ^ (-33 : ℤ) :=
      herr.trans (min_le_right _ _)
    linarith
  have hpow4 : (1 / 2 - (2 : ℝ) ^ (-33 : ℤ)) ^ 4 ≤ δ ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hδ_ge 4
  have hgap :
      (2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ) < δ ^ 4 - (2 : ℝ) ^ (-31 : ℤ) := by
    have hnum :
        (2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ) <
          (1 / 2 - (2 : ℝ) ^ (-33 : ℤ)) ^ 4 - (2 : ℝ) ^ (-31 : ℤ) := by norm_num
    exact hnum.trans_le (sub_le_sub_right hpow4 _)
  have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))
  have hstrict :
      ((2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ)) * (N : ℝ) ^ 2 <
        (δ ^ 4 - (2 : ℝ) ^ (-31 : ℤ)) * (N : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hgap hN_sq_pos
  linarith

end ConjectureDisproof

/-! ### Wolf's 18-Point $\pm 1$ Integer Sign Construction -/

section WolfRemark

/-- Explicit 18-tuple of $\pm 1$ signs on $\{1, \dots, 18\}$ achieving integer 4-AP sum `-36`. -/
def wolfSigns : List ℤ :=
  [1, -1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1]

/-- Integer sign function `f : ℤ → ℤ` equal to `±1` on `{1, ..., 18}` and `0` outside. -/
def wolfIntSign (n : ℤ) : ℤ :=
  if 1 ≤ n ∧ n ≤ 18 then wolfSigns.getD (n - 1).toNat 0 else 0

/-- Definitional formula for `wolfIntSign`. -/
theorem wolfIntSign_def (n : ℤ) :
    wolfIntSign n = if 1 ≤ n ∧ n ≤ 18 then wolfSigns.getD (n - 1).toNat 0 else 0 := by
  rfl

/-- Pointwise evaluation formula for `wolfIntSign`. -/
@[simp, grind =]
theorem wolfIntSign_apply (n : ℤ) :
    wolfIntSign n = if 1 ≤ n ∧ n ≤ 18 then wolfSigns.getD (n - 1).toNat 0 else 0 := by
  rfl

/-- On `{1, ..., 18}`, `wolfIntSign` takes values strictly in `{-1, 1}`. -/
theorem wolfIntSign_mem_pm_one {n : ℤ} (hn : 1 ≤ n ∧ n ≤ 18) :
    wolfIntSign n ∈ ({-1, 1} : Set ℤ) := by
  have hcheck : ∀ m ∈ Finset.Icc (1 : ℤ) 18,
      wolfIntSign m = -1 ∨ wolfIntSign m = 1 := by decide
  simpa using hcheck n (Finset.mem_Icc.mpr hn)

/-- Outside `{1, ..., 18}`, `wolfIntSign` vanishes identically. -/
theorem wolfIntSign_eq_zero_of_not_Icc {n : ℤ} (hn : ¬(1 ≤ n ∧ n ≤ 18)) :
    wolfIntSign n = 0 := by
  rw [wolfIntSign_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- Finite-box evaluation of the 4-AP sum of `wolfIntSign` over `x ∈ [1, 18]` and
`d ∈ [-6, 6]`, equal to `-36`. -/
theorem sum_ap4_wolfIntSign_eq :
    ∑ x ∈ Finset.Icc (1 : ℤ) 18, ∑ d ∈ Finset.Icc (-6 : ℤ) 6,
      wolfIntSign x * wolfIntSign (x + d) * wolfIntSign (x + 2 * d) *
        wolfIntSign (x + 3 * d) = -36 := by
  decide

/-- The full finitely supported 4-AP sum of `wolfIntSign` over `ℤ × ℤ` equals `-36`. -/
theorem finsum_ap4_wolfIntSign_eq :
    ∑ᶠ x : ℤ, ∑ᶠ d : ℤ,
      wolfIntSign x * wolfIntSign (x + d) * wolfIntSign (x + 2 * d) *
        wolfIntSign (x + 3 * d) = -36 := by
  have hinner (x : ℤ) :
      (∑ᶠ d : ℤ,
        wolfIntSign x * wolfIntSign (x + d) * wolfIntSign (x + 2 * d) *
          wolfIntSign (x + 3 * d)) =
      ∑ d ∈ Finset.Icc (-6 : ℤ) 6,
        wolfIntSign x * wolfIntSign (x + d) * wolfIntSign (x + 2 * d) *
          wolfIntSign (x + 3 * d) := by
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Function.mem_support] at hd
    have hx : 1 ≤ x ∧ x ≤ 18 := by
      by_contra h
      rw [wolfIntSign_eq_zero_of_not_Icc h, zero_mul, zero_mul, zero_mul] at hd
      exact hd rfl
    have hx3 : 1 ≤ x + 3 * d ∧ x + 3 * d ≤ 18 := by
      by_contra h
      rw [wolfIntSign_eq_zero_of_not_Icc h, mul_zero] at hd
      exact hd rfl
    rw [Finset.mem_coe, Finset.mem_Icc]
    omega
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (1 : ℤ) 18)]
  · exact sum_ap4_wolfIntSign_eq
  · intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra h
    have hzero :
        (∑ d ∈ Finset.Icc (-6 : ℤ) 6,
          wolfIntSign x * wolfIntSign (x + d) * wolfIntSign (x + 2 * d) *
            wolfIntSign (x + 3 * d)) = 0 :=
      Finset.sum_eq_zero fun d _ ↦ by
        rw [wolfIntSign_eq_zero_of_not_Icc h, zero_mul, zero_mul, zero_mul]
    exact hx hzero

/-- Existence of a function `f : ℤ → ℤ` taking only `±1` values on `{1, ..., 18}`, vanishing
outside `{1, ..., 18}`, and having integer 4-AP sum equal to `-36`. -/
theorem wolf_remark_exists_pm1_18_ap4_eq_neg_36 :
    ∃ f : ℤ → ℤ,
      (∀ n : ℤ, 1 ≤ n ∧ n ≤ 18 → f n ∈ ({-1, 1} : Set ℤ)) ∧
      (∀ n : ℤ, ¬(1 ≤ n ∧ n ≤ 18) → f n = 0) ∧
      (∑ᶠ x : ℤ, ∑ᶠ d : ℤ, f x * f (x + d) * f (x + 2 * d) * f (x + 3 * d)) = -36 :=
  ⟨wolfIntSign, fun _ ↦ wolfIntSign_mem_pm_one, fun _ ↦ wolfIntSign_eq_zero_of_not_Icc,
    finsum_ap4_wolfIntSign_eq⟩

end WolfRemark

/-! ### Ruzsa's Uniform 4-AP Problem at Small Exponents -/

section RuzsaSmallExponents

/-- Refutation of `ZMod.RuzsaUniformAP4ProblemAt 4`: uniform subsets of density at least
`1 / 2 - 2 ^ (-33)` need not contain `α ^ 4 * N ^ 2` four-term arithmetic progressions. -/
theorem not_ruzsaUniformAP4ProblemAt_four : ¬ ZMod.RuzsaUniformAP4ProblemAt 4 := by
  intro hruz
  set α : ℝ := 1 / 2 - (2 : ℝ) ^ (-33 : ℤ)
  have hα_mem : α ∈ Set.Ioc (0 : ℝ) 1 := by
    dsimp only [α]
    constructor <;> norm_num
  obtain ⟨c, hc, hbound⟩ := (ZMod.ruzsaUniformAP4ProblemAt_iff 4).mp hruz α hα_mem
  set η : ℝ := min c ((2 : ℝ) ^ (-33 : ℤ))
  have hη : 0 < η := lt_min hc (by positivity)
  obtain ⟨N, hN, herr⟩ := exists_large_N_err_le hη
  have : NeZero N := ⟨by omega⟩
  obtain ⟨A, hunif, hdens, hap4⟩ := exists_uniformSet_ap4Count_le_threshold hN
  have hunif_c : ZMod.IsCyclicFourierUniform A c :=
    hunif.mono (herr.trans (min_le_left _ _))
  have hdens_ge : α ≤ (#A : ℝ) / (N : ℝ) := by
    dsimp only [α]
    have h1 := (abs_le.mp hdens).1
    have h2 : 65 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N ≤ (2 : ℝ) ^ (-33 : ℤ) :=
      herr.trans (min_le_right _ _)
    linarith
  have hlow := hbound N A hdens_ge hunif_c
  have hgap : (2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ) < α ^ 4 := by
    dsimp only [α]
    norm_num
  have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))
  have hstrict :
      ((2 : ℝ) ^ (-4 : ℤ) - (2 : ℝ) ^ (-30 : ℤ)) * (N : ℝ) ^ 2 < α ^ 4 * (N : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hgap hN_sq_pos
  linarith

/-- For every exponent `K ≤ 4`, `ZMod.RuzsaUniformAP4ProblemAt K` is false; consequently any
exponent witnessing `ZMod.RuzsaUniformAP4Problem` must satisfy `5 ≤ K`. -/
theorem not_ruzsaUniformAP4ProblemAt_of_le_four {K : ℕ} (hK : K ≤ 4) :
    ¬ ZMod.RuzsaUniformAP4ProblemAt K :=
  fun h ↦ not_ruzsaUniformAP4ProblemAt_four (h.mono hK)

end RuzsaSmallExponents

end Papers.arxiv_2004_07598
