module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2001_01098.AdjointOperators

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Bernoulli Generating Series and Baker's Power-Series Inversion Operator

This module establishes the radius-`2π` Bernoulli generating series estimates and Baker's
power-series inversion formula for `Papers.arxiv_2001_01098.dExpOp` (`ℒ_A`) on the spectral-norm
ball `‖A‖ < π` over real or complex scalars (`[RCLike 𝕜]`):

1. **Bernoulli numbers and exact radius-`2π` generating series**: Euler zeta-value growth bound
   `|(bernoulli (2 * m) : ℝ)| / (2 * m)! ≤ 4 / (2π)^{2m}` (`m ≥ 1`), absolute convergence of
   `∑' k, (|B_k| / k!) r^k` for `0 ≤ r < 2π`, and the scalar Cauchy-product inversion identity
   `(∑' n, z^n / (n + 1)!) * (∑' k, (B_k / k!) z^k) = 1` on `‖z‖ < 2π`.
2. **Baker's inversion operator (`Papers.arxiv_2001_01098.dExpInvOp`) and equivalence
   (`Papers.arxiv_2001_01098.dExpOpCLE`)**: convergent Bernoulli-adjoint operator series
   `∑' k, (B_k / k!) • ad_A^k` on the spectral-norm ball `‖A‖ < π`, explicit majorant bounds,
   two-sided composition identities `dExpOp 𝕜 A ∘L dExpInvOp 𝕜 A = id` and
   `dExpInvOp 𝕜 A ∘L dExpOp 𝕜 A = id`, operator-norm continuity on `{A | ‖A‖ < π}`, the bundled
   continuous linear equivalence `Papers.arxiv_2001_01098.dExpOpCLE`, and real-to-complex
   compatibility.

## Main declarations

- `Papers.arxiv_2001_01098.abs_bernoulli_two_mul_div_factorial_le`,
  `Papers.arxiv_2001_01098.summable_abs_bernoulli_div_factorial_mul_pow`,
  `Papers.arxiv_2001_01098.tsum_pow_div_succ_factorial_mul_bernoulli`.
- `Papers.arxiv_2001_01098.dExpInvOp`, `Papers.arxiv_2001_01098.summable_dExpInvOp_term`,
  `Papers.arxiv_2001_01098.dExpInvOp_apply_eq_tsum`,
  `Papers.arxiv_2001_01098.norm_dExpInvOp_le`,
  `Papers.arxiv_2001_01098.norm_dExpInvOp_le_of_norm_le`,
  `Papers.arxiv_2001_01098.dExpOp_comp_dExpInvOp`,
  `Papers.arxiv_2001_01098.dExpInvOp_comp_dExpOp`,
  `Papers.arxiv_2001_01098.isUnit_dExpOp_of_norm_lt_pi`,
  `Papers.arxiv_2001_01098.continuousOn_dExpInvOp`,
  `Papers.arxiv_2001_01098.dExpOpCLE`,
  `Papers.arxiv_2001_01098.map_ofReal_dExpInvOp`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  - `\label{sec:prel}` (Bernoulli numbers and generating series):
    `Papers.arxiv_2001_01098.abs_bernoulli_two_mul_div_factorial_le`,
    `Papers.arxiv_2001_01098.summable_abs_bernoulli_div_factorial_mul_pow`,
    `Papers.arxiv_2001_01098.tsum_pow_div_succ_factorial_mul_bernoulli`.
  - `\label{lem:Baker}`, `\label{eq:inversion_baker}`:
    `Papers.arxiv_2001_01098.dExpInvOp`, `Papers.arxiv_2001_01098.dExpInvOp_apply_eq_tsum`,
    `Papers.arxiv_2001_01098.dExpOp_comp_dExpInvOp`,
    `Papers.arxiv_2001_01098.dExpInvOp_comp_dExpOp`, `Papers.arxiv_2001_01098.dExpOpCLE`,
    `Papers.arxiv_2001_01098.isUnit_dExpOp_of_norm_lt_pi`.
-/

public section

namespace Papers.arxiv_2001_01098

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

/-! ### 1. Bernoulli Numbers and Exact Radius-`2π` Generating Series -/

section BernoulliSeries

/-- Even Bernoulli growth bound from Euler's zeta formula: for every `m ≥ 1`,
`|(bernoulli (2 * m) : ℝ)| / (2 * m).factorial ≤ 4 / (2 * Real.pi) ^ (2 * m)`. -/
theorem abs_bernoulli_two_mul_div_factorial_le {m : ℕ} (hm : 1 ≤ m) :
    |(bernoulli (2 * m) : ℝ)| / (2 * m).factorial ≤ 4 / (2 * Real.pi) ^ (2 * m) := by
  have hm0 : m ≠ 0 := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  have hzeta := hasSum_zeta_nat hm0
  have hnonneg :
      0 ≤ (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / (2 * m).factorial := by
    rw [← hzeta.tsum_eq]
    exact tsum_nonneg fun _ ↦ by positivity
  have hle_two_zeta :
      (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / (2 * m).factorial ≤ Real.pi ^ 2 / 6 := by
    refine hasSum_le (fun n ↦ ?_) hzeta hasSum_zeta_two
    rcases eq_or_ne n 0 with rfl | hn
    · simp [zero_pow h2m0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by omega))
  have hpi_bound : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have habs_le :
      |(-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / (2 * m).factorial| ≤ 2 := by
    rw [abs_of_nonneg hnonneg]
    exact hle_two_zeta.trans hpi_bound
  have hpow2 : (2 : ℝ) ^ (2 * m - 1) = (2 : ℝ) ^ (2 * m) / 2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have h2pi_pos : 0 < (2 * Real.pi) ^ (2 * m) := by positivity
  have habs_eq :
      |(-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / (2 * m).factorial| =
        ((2 * Real.pi) ^ (2 * m) / 2) * (|(bernoulli (2 * m) : ℝ)| / (2 * m).factorial) := by
    have hrew :
        (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
            (bernoulli (2 * m) : ℝ) / (2 * m).factorial =
          (-1 : ℝ) ^ (m + 1) *
            (((2 * Real.pi) ^ (2 * m) / 2) * ((bernoulli (2 * m) : ℝ) / (2 * m).factorial)) := by
      rw [hpow2, mul_pow]
      ring
    rw [hrew, abs_mul, abs_neg_one_pow, one_mul, abs_mul, abs_of_pos (by positivity),
      abs_div, abs_of_pos (by positivity : 0 < ((2 * m).factorial : ℝ))]
  rw [habs_eq] at habs_le
  rw [le_div_iff₀ h2pi_pos]
  linarith

/-- The exponential generating series of `|B_k| / k!` converges on `[0, 2π)`: for every `r : ℝ`
with `0 ≤ r` and `r < 2 * Real.pi`,
`Summable (fun k : ℕ ↦ (|(bernoulli k : ℝ)| / k.factorial) * r ^ k)`. -/
theorem summable_abs_bernoulli_div_factorial_mul_pow {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 2 * Real.pi) :
    Summable (fun k : ℕ ↦ (|(bernoulli k : ℝ)| / k.factorial) * r ^ k) := by
  rw [← summable_nat_add_iff 2]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hgeom : Summable (fun k : ℕ ↦ 4 * (r / (2 * Real.pi)) ^ (k + 2)) :=
    ((summable_nat_add_iff 2).mpr
      (summable_geometric_of_lt_one (div_nonneg hr0 h2pi.le) ((div_lt_one h2pi).mpr hr))).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
  rcases (k + 2).even_or_odd with ⟨m, hm⟩ | hodd
  · rw [← two_mul] at hm
    rw [hm]
    calc
      (|(bernoulli (2 * m) : ℝ)| / (2 * m).factorial) * r ^ (2 * m)
          ≤ (4 / (2 * Real.pi) ^ (2 * m)) * r ^ (2 * m) :=
        mul_le_mul_of_nonneg_right (abs_bernoulli_two_mul_div_factorial_le (by omega))
          (pow_nonneg hr0 _)
      _ = 4 * (r / (2 * Real.pi)) ^ (2 * m) := by rw [div_pow]; ring
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp only [Rat.cast_zero, abs_zero, zero_div, zero_mul]
    positivity

private lemma norm_bernoulli_div_factorial {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    ‖((bernoulli k : 𝕜) / (k.factorial : 𝕜))‖ = |(bernoulli k : ℝ)| / k.factorial := by
  rw [norm_div, ← RCLike.ofReal_ratCast, RCLike.norm_ofReal, RCLike.norm_natCast]

private lemma sum_antidiagonal_inv_succ_factorial_mul_bernoulli (N : ℕ) :
    (∑ kl ∈ Finset.antidiagonal N,
      (((kl.1 + 1).factorial : ℚ)⁻¹ * (bernoulli kl.2 / kl.2.factorial))) =
      if N = 0 then 1 else 0 := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j ↦ (((j + 1).factorial : ℚ)⁻¹ * (bernoulli k / k.factorial)))]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (((N - k + 1).factorial : ℚ)⁻¹ * (bernoulli k / k.factorial)) =
        (((N + 1).choose k : ℚ) * bernoulli k) / (N + 1).factorial := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose :
        ((N + 1).choose k : ℚ) * k.factorial * (N - k + 1).factorial = (N + 1).factorial := by
      exact_mod_cast (Nat.succ_sub hkN ▸
        Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hkN))
    have hk_ne : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hnk_ne : ((N - k + 1).factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (N - k + 1)
    have hN_ne : ((N + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N + 1)
    rw [eq_div_iff hN_ne]
    calc
      (((N - k + 1).factorial : ℚ)⁻¹ * (bernoulli k / k.factorial)) * (N + 1).factorial
          = bernoulli k * (((N + 1).choose k : ℚ) *
              (k.factorial * (k.factorial : ℚ)⁻¹) *
              ((N - k + 1).factorial * ((N - k + 1).factorial : ℚ)⁻¹)) := by
        rw [← hchoose]; ring
      _ = ((N + 1).choose k : ℚ) * bernoulli k := by
        rw [mul_inv_cancel₀ hk_ne, mul_inv_cancel₀ hnk_ne]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sum_bernoulli (N + 1)]
  cases N <;> simp

private lemma sum_antidiagonal_bernoulli_mul_inv_succ_factorial (N : ℕ) :
    (∑ kl ∈ Finset.antidiagonal N,
      ((bernoulli kl.1 / kl.1.factorial) * ((kl.2 + 1).factorial : ℚ)⁻¹)) =
      if N = 0 then 1 else 0 := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm] using
    sum_antidiagonal_inv_succ_factorial_mul_bernoulli N

/-- Scalar Cauchy-product inversion identity for the Bernoulli generating series on the open disk
`‖z‖ < 2 * Real.pi`:
`(∑' n : ℕ, z ^ n / (n + 1).factorial) *
  (∑' k : ℕ, ((bernoulli k : 𝕜) / k.factorial) * z ^ k) = 1`. -/
theorem tsum_pow_div_succ_factorial_mul_bernoulli {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : ‖z‖ < 2 * Real.pi) :
    (∑' n : ℕ, z ^ n / (n + 1).factorial) *
      (∑' k : ℕ, ((bernoulli k : 𝕜) / k.factorial) * z ^ k) = 1 := by
  have hf : Summable (fun n : ℕ ↦ ‖z ^ n / ((n + 1).factorial : 𝕜)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Real.summable_pow_div_factorial ‖z‖)
    rw [norm_div, norm_pow, RCLike.norm_natCast]
    gcongr
    exact Nat.le_succ n
  have hg : Summable (fun k : ℕ ↦ ‖((bernoulli k : 𝕜) / (k.factorial : 𝕜)) * z ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_abs_bernoulli_div_factorial_mul_pow (norm_nonneg z) hz)
    rw [norm_mul, norm_bernoulli_div_factorial, norm_pow]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  have hcoeff (N : ℕ) :
      (∑ kl ∈ Finset.antidiagonal N,
          (z ^ kl.1 / ((kl.1 + 1).factorial : 𝕜)) *
            (((bernoulli kl.2 : 𝕜) / (kl.2.factorial : 𝕜)) * z ^ kl.2)) =
        if N = 0 then 1 else 0 := by
    have hcongr : ∀ kl ∈ Finset.antidiagonal N,
        (z ^ kl.1 / ((kl.1 + 1).factorial : 𝕜)) *
            (((bernoulli kl.2 : 𝕜) / (kl.2.factorial : 𝕜)) * z ^ kl.2) =
          (((((kl.1 + 1).factorial : ℚ)⁻¹ * (bernoulli kl.2 / kl.2.factorial)) : ℚ) : 𝕜) *
            z ^ N := by
      intro kl hkl
      rw [Finset.mem_antidiagonal] at hkl
      push_cast
      rw [div_eq_inv_mul, show ((kl.1 + 1).factorial : 𝕜)⁻¹ * z ^ kl.1 *
          (((bernoulli kl.2 : 𝕜) / (kl.2.factorial : 𝕜)) * z ^ kl.2) =
        (((kl.1 + 1).factorial : 𝕜)⁻¹ * ((bernoulli kl.2 : 𝕜) / (kl.2.factorial : 𝕜))) *
          (z ^ kl.1 * z ^ kl.2) by ring, ← pow_add, hkl]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← Rat.cast_sum,
      sum_antidiagonal_inv_succ_factorial_mul_bernoulli]
    split_ifs with hN <;> simp [hN]
  simp_rw [hcoeff, tsum_ite_eq]

end BernoulliSeries

/-! ### 2. Baker's Inversion Formula on `‖A‖ < π` -/

section BakerInversion

/-- Baker's power-series inverse operator
`ℒ_A⁻¹ = ∑' k : ℕ, ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k`
as a continuous `𝕜`-linear endomorphism on `(d × d)` matrices. On the spectral-norm ball
`‖A‖ < Real.pi`, this series converges absolutely in operator norm to the two-sided inverse of
`dExpOp 𝕜 A`. -/
@[expose] noncomputable def dExpInvOp (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 →L[𝕜] Matrix (Fin d) (Fin d) 𝕜 :=
  ∑' k : ℕ, ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k

section DExpInvOpAPI

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Definitional series expansion of `dExpInvOp`. -/
theorem dExpInvOp_def (A : Matrix (Fin d) (Fin d) 𝕜) :
    dExpInvOp 𝕜 A = ∑' k : ℕ, ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k := rfl

private lemma norm_dExpInvOp_term_le (A : Matrix (Fin d) (Fin d) 𝕜) (k : ℕ) :
    ‖((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k‖ ≤
      (|(bernoulli k : ℝ)| / k.factorial) * (2 * ‖A‖) ^ k := by
  rw [norm_smul, norm_bernoulli_div_factorial]
  exact mul_le_mul_of_nonneg_left (norm_adPow_le A k) (by positivity)

private lemma summable_norm_dExpOp_term (A : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun n : ℕ ↦ ‖(((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (2 * ‖A‖))
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul ?_ (norm_adPow_le A n) (norm_nonneg _) (by positivity)
  gcongr
  exact Nat.le_succ n

/-- Absolute operator-norm summability of the series defining `dExpInvOp` on `‖A‖ < Real.pi`. -/
theorem summable_norm_dExpInvOp_term {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi) :
    Summable (fun k : ℕ ↦ ‖((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_dExpInvOp_term_le A)
    (summable_abs_bernoulli_div_factorial_mul_pow (by positivity) (by linarith))

/-- Operator-norm summability of the series defining `dExpInvOp` on `‖A‖ < Real.pi`. -/
theorem summable_dExpInvOp_term {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi) :
    Summable (fun k : ℕ ↦ ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k) :=
  (summable_norm_dExpInvOp_term hA).of_norm

/-- Pointwise summability of Baker's inversion series on `‖A‖ < Real.pi`. -/
theorem summable_dExpInvOp_apply {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun k : ℕ ↦ ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k M) :=
  (summable_dExpInvOp_term hA).mapL (ContinuousLinearMap.apply 𝕜 _ M)

/-- Pointwise evaluation of `dExpInvOp` as a convergent Bernoulli-adjoint series for
`‖A‖ < Real.pi`. -/
theorem dExpInvOp_apply_eq_tsum {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    dExpInvOp 𝕜 A M = ∑' k : ℕ, ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k M :=
  (ContinuousLinearMap.apply 𝕜 _ M).map_tsum (summable_dExpInvOp_term hA)

/-- `HasSum` form of Baker's inversion series for `‖A‖ < Real.pi`. -/
theorem hasSum_dExpInvOp {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    HasSum (fun k : ℕ ↦ ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k M)
      (dExpInvOp 𝕜 A M) := by
  rw [dExpInvOp_apply_eq_tsum hA]
  exact (summable_dExpInvOp_apply hA M).hasSum

@[simp, grind =]
theorem dExpInvOp_zero :
    dExpInvOp 𝕜 (0 : Matrix (Fin d) (Fin d) 𝕜) =
      ContinuousLinearMap.id 𝕜 (Matrix (Fin d) (Fin d) 𝕜) := by
  rw [dExpInvOp_def, tsum_eq_single 0]
  · simp
  · intro k hk
    cases k with
    | zero => exact (hk rfl).elim
    | succ k => simp [smul_zero]

/-- Operator-norm bound on `dExpInvOp` by the scalar Bernoulli majorant series for
`‖A‖ < Real.pi`. -/
theorem norm_dExpInvOp_le {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi) :
    ‖dExpInvOp 𝕜 A‖ ≤
      ∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * ‖A‖) ^ k := by
  rw [dExpInvOp_def]
  exact tsum_of_norm_bounded
    (summable_abs_bernoulli_div_factorial_mul_pow (by positivity) (by linarith)).hasSum
    (norm_dExpInvOp_term_le A)

/-- Pointwise spectral-norm bound on `dExpInvOp` for `‖A‖ < Real.pi`. -/
theorem norm_dExpInvOp_apply_le {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    ‖dExpInvOp 𝕜 A M‖ ≤
      (∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * ‖A‖) ^ k) * ‖M‖ :=
  ((dExpInvOp 𝕜 A).le_opNorm M).trans
    (mul_le_mul_of_nonneg_right (norm_dExpInvOp_le hA) (norm_nonneg M))

/-- Monotonic uniform operator-norm bound on `dExpInvOp` across the closed ball `‖A‖ ≤ R` for any
`R < Real.pi`. -/
theorem norm_dExpInvOp_le_of_norm_le {A : Matrix (Fin d) (Fin d) 𝕜} {R : ℝ}
    (hAR : ‖A‖ ≤ R) (hR : R < Real.pi) :
    ‖dExpInvOp 𝕜 A‖ ≤
      ∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * R) ^ k := by
  have hA : ‖A‖ < Real.pi := hAR.trans_lt hR
  have h2R0 : 0 ≤ 2 * R := mul_nonneg zero_le_two ((norm_nonneg A).trans hAR)
  refine (norm_dExpInvOp_le hA).trans ?_
  refine (summable_abs_bernoulli_div_factorial_mul_pow (by positivity) (by linarith)).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity))
    (summable_abs_bernoulli_div_factorial_mul_pow h2R0 (by linarith))

/-- Monotonic uniform pointwise spectral-norm bound on `dExpInvOp` across `‖A‖ ≤ R` for any
`R < Real.pi`. -/
theorem norm_dExpInvOp_apply_le_of_norm_le {A : Matrix (Fin d) (Fin d) 𝕜} {R : ℝ}
    (hAR : ‖A‖ ≤ R) (hR : R < Real.pi) (M : Matrix (Fin d) (Fin d) 𝕜) :
    ‖dExpInvOp 𝕜 A M‖ ≤
      (∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * R) ^ k) * ‖M‖ :=
  ((dExpInvOp 𝕜 A).le_opNorm M).trans
    (mul_le_mul_of_nonneg_right (norm_dExpInvOp_le_of_norm_le hAR hR) (norm_nonneg M))

private lemma cauchy_prod_adPow_eq_id (A : Matrix (Fin d) (Fin d) 𝕜) (a b : ℕ → ℚ)
    (ha : Summable (fun n : ℕ ↦ ‖(a n : 𝕜) • adPow 𝕜 A n‖))
    (hb : Summable (fun k : ℕ ↦ ‖(b k : 𝕜) • adPow 𝕜 A k‖))
    (hab : ∀ N : ℕ, (∑ kl ∈ Finset.antidiagonal N, a kl.1 * b kl.2) = if N = 0 then 1 else 0) :
    (∑' n : ℕ, (a n : 𝕜) • adPow 𝕜 A n) ∘L (∑' k : ℕ, (b k : 𝕜) • adPow 𝕜 A k) =
      ContinuousLinearMap.id 𝕜 (Matrix (Fin d) (Fin d) 𝕜) := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  change (∑' n : ℕ, (a n : 𝕜) • adPow 𝕜 A n) * (∑' k : ℕ, (b k : 𝕜) • adPow 𝕜 A k) =
    (1 : E →L[𝕜] E)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
  have hcoeff (N : ℕ) :
      (∑ kl ∈ Finset.antidiagonal N,
          ((a kl.1 : 𝕜) • adPow 𝕜 A kl.1) * ((b kl.2 : 𝕜) • adPow 𝕜 A kl.2)) =
        if N = 0 then (1 : E →L[𝕜] E) else 0 := by
    have hcongr : ∀ kl ∈ Finset.antidiagonal N,
        ((a kl.1 : 𝕜) • adPow 𝕜 A kl.1) * ((b kl.2 : 𝕜) • adPow 𝕜 A kl.2) =
          (((a kl.1 * b kl.2 : ℚ) : 𝕜) • (adOp 𝕜 A ^ N)) := by
      intro kl hkl
      rw [Finset.mem_antidiagonal] at hkl
      rw [adPow_def, adPow_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        ← pow_add, hkl, Rat.cast_mul]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul, ← Rat.cast_sum, hab]
    split_ifs with hN <;> simp [hN]
  simp_rw [hcoeff, tsum_ite_eq]

/-- Right operator inversion on `‖A‖ < Real.pi`:
`dExpOp 𝕜 A ∘L dExpInvOp 𝕜 A = ContinuousLinearMap.id 𝕜 _`. -/
theorem dExpOp_comp_dExpInvOp {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi) :
    dExpOp 𝕜 A ∘L dExpInvOp 𝕜 A =
      ContinuousLinearMap.id 𝕜 (Matrix (Fin d) (Fin d) 𝕜) := by
  have ha : (fun n : ℕ ↦ (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n) =
      fun n ↦ ((((n + 1).factorial : ℚ)⁻¹ : ℚ) : 𝕜) • adPow 𝕜 A n := by
    ext n M; push_cast; rfl
  have hb : (fun k : ℕ ↦ ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k) =
      fun k ↦ ((bernoulli k / k.factorial : ℚ) : 𝕜) • adPow 𝕜 A k := by
    ext k M; push_cast; rfl
  rw [dExpOp_def, dExpInvOp_def, ha, hb]
  refine cauchy_prod_adPow_eq_id A _ _ ?_ ?_ sum_antidiagonal_inv_succ_factorial_mul_bernoulli
  · convert summable_norm_dExpOp_term A using 2 with n
    rw [congrFun ha n]
  · convert summable_norm_dExpInvOp_term hA using 2 with k
    rw [congrFun hb k]

/-- Left operator inversion on `‖A‖ < Real.pi`:
`dExpInvOp 𝕜 A ∘L dExpOp 𝕜 A = ContinuousLinearMap.id 𝕜 _`. -/
theorem dExpInvOp_comp_dExpOp {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi) :
    dExpInvOp 𝕜 A ∘L dExpOp 𝕜 A =
      ContinuousLinearMap.id 𝕜 (Matrix (Fin d) (Fin d) 𝕜) := by
  have ha : (fun k : ℕ ↦ ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k) =
      fun k ↦ ((bernoulli k / k.factorial : ℚ) : 𝕜) • adPow 𝕜 A k := by
    ext k M; push_cast; rfl
  have hb : (fun n : ℕ ↦ (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n) =
      fun n ↦ ((((n + 1).factorial : ℚ)⁻¹ : ℚ) : 𝕜) • adPow 𝕜 A n := by
    ext n M; push_cast; rfl
  rw [dExpInvOp_def, dExpOp_def, ha, hb]
  refine cauchy_prod_adPow_eq_id A _ _ ?_ ?_ sum_antidiagonal_bernoulli_mul_inv_succ_factorial
  · convert summable_norm_dExpInvOp_term hA using 2 with k
    rw [congrFun ha k]
  · convert summable_norm_dExpOp_term A using 2 with n
    rw [congrFun hb n]

/-- Pointwise right-inverse identity `dExpOp 𝕜 A (dExpInvOp 𝕜 A M) = M` for `‖A‖ < Real.pi`. -/
theorem dExpOp_dExpInvOp_apply {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    dExpOp 𝕜 A (dExpInvOp 𝕜 A M) = M :=
  DFunLike.congr_fun (dExpOp_comp_dExpInvOp hA) M

/-- Pointwise left-inverse identity `dExpInvOp 𝕜 A (dExpOp 𝕜 A M) = M` for `‖A‖ < Real.pi`. -/
theorem dExpInvOp_dExpOp_apply {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    dExpInvOp 𝕜 A (dExpOp 𝕜 A M) = M :=
  DFunLike.congr_fun (dExpInvOp_comp_dExpOp hA) M

/-- For `‖A‖ < Real.pi`, `dExpOp 𝕜 A` is a unit in the Banach algebra of continuous linear
endomorphisms. -/
theorem isUnit_dExpOp_of_norm_lt_pi {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi) :
    IsUnit (dExpOp 𝕜 A) :=
  ⟨⟨dExpOp 𝕜 A, dExpInvOp 𝕜 A, dExpOp_comp_dExpInvOp hA, dExpInvOp_comp_dExpOp hA⟩, rfl⟩

/-- Continuity of `A ↦ dExpInvOp 𝕜 A` in operator norm on the open ball `{A | ‖A‖ < Real.pi}`. -/
theorem continuousOn_dExpInvOp :
    ContinuousOn (dExpInvOp 𝕜 : Matrix (Fin d) (Fin d) 𝕜 →
      Matrix (Fin d) (Fin d) 𝕜 →L[𝕜] Matrix (Fin d) (Fin d) 𝕜)
      {A | ‖A‖ < Real.pi} := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  have hcont_ad : Continuous (adOp 𝕜 : E → E →L[𝕜] E) := by
    rw [show (adOp 𝕜 : E → E →L[𝕜] E) =
        fun A ↦ ContinuousLinearMap.mul 𝕜 E A - (ContinuousLinearMap.mul 𝕜 E).flip A from
      funext adOp_def]
    exact (ContinuousLinearMap.mul 𝕜 E).continuous.sub
      (ContinuousLinearMap.mul 𝕜 E).flip.continuous
  have hcont_pow (k : ℕ) : Continuous (fun A : E ↦ adPow 𝕜 A k) := by
    rw [show (fun A : E ↦ adPow 𝕜 A k) = fun A ↦ (adOp 𝕜 A) ^ k from
      funext fun A ↦ adPow_def A k]
    exact (continuous_pow k).comp hcont_ad
  intro A₀ hA₀
  simp only [Set.mem_ofPred] at hA₀
  let r : ℝ := (‖A₀‖ + Real.pi) / 2
  have hA₀r : ‖A₀‖ < r := by dsimp only [r]; linarith
  have hr_pi : r < Real.pi := by dsimp only [r]; linarith
  have h2r0 : 0 ≤ 2 * r := mul_nonneg zero_le_two ((norm_nonneg A₀).trans hA₀r.le)
  have hball : ContinuousOn (dExpInvOp 𝕜 : E → E →L[𝕜] E) (Metric.ball 0 r) := by
    rw [show (dExpInvOp 𝕜 : E → E →L[𝕜] E) =
        fun A ↦ ∑' k : ℕ, ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k from rfl]
    refine continuousOn_tsum
      (fun k ↦ (Continuous.smul (f := fun _ : E ↦ ((bernoulli k : 𝕜) / (k.factorial : 𝕜)))
        continuous_const (hcont_pow k)).continuousOn)
      (summable_abs_bernoulli_div_factorial_mul_pow h2r0 (by linarith))
      fun k A hA_mem ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hA_mem
    exact (norm_dExpInvOp_term_le A k).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity))
  exact (hball.continuousAt
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hA₀r))).continuousWithinAt

end DExpInvOpAPI

/-- Bundled continuous `𝕜`-linear equivalence induced by `dExpOp 𝕜 A` and its Baker power-series
inverse `dExpInvOp 𝕜 A` when `‖A‖ < Real.pi`. -/
@[expose] noncomputable def dExpOpCLE (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi) :
    Matrix (Fin d) (Fin d) 𝕜 ≃L[𝕜] Matrix (Fin d) (Fin d) 𝕜 :=
  ContinuousLinearEquiv.equivOfInverse' (dExpOp 𝕜 A) (dExpInvOp 𝕜 A)
    (dExpOp_comp_dExpInvOp hA) (dExpInvOp_comp_dExpOp hA)

section DExpOpCLEAPI

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

@[simp, grind =]
theorem dExpOpCLE_apply {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    dExpOpCLE 𝕜 hA M = dExpOp 𝕜 A M := rfl

/-- Identification of `(dExpOpCLE 𝕜 hA).symm` with `dExpInvOp 𝕜 A`. -/
theorem dExpOpCLE_symm_apply_eq_dExpInvOp {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    (dExpOpCLE 𝕜 hA).symm M = dExpInvOp 𝕜 A M := rfl

@[simp, grind =]
theorem dExpOpCLE_symm_apply {A : Matrix (Fin d) (Fin d) 𝕜} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    (dExpOpCLE 𝕜 hA).symm M =
      ∑' k : ℕ, ((bernoulli k : 𝕜) / (k.factorial : 𝕜)) • adPow 𝕜 A k M :=
  dExpInvOp_apply_eq_tsum hA M

end DExpOpCLEAPI

section Complexification

private noncomputable def mapOfRealCLM' {d : ℕ} :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  { toLinearMap :=
      { toFun := fun A ↦ A.map Complex.ofRealHom
        map_add' := fun A B ↦ by ext i j; simp
        map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
    cont := by
      change Continuous (fun (A : Matrix (Fin d) (Fin d) ℝ) i j ↦ (A i j : ℂ))
      fun_prop }

private lemma complex_norm_sq (w : ℂ) :
    ‖w‖ ^ 2 = |w.re| ^ 2 + |w.im| ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, sq_abs, sq_abs]

private lemma norm_map_ofReal_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A.map Complex.ofRealHom‖ ≤ ‖A‖ := by
  let B : Matrix (Fin d) (Fin d) ℂ := A.map Complex.ofRealHom
  let TA := toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
  let TB := toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B
  rw [← l2_opNorm_toEuclideanCLM A, ← l2_opNorm_toEuclideanCLM B]
  refine TB.opNorm_le_bound (norm_nonneg TA) fun z ↦ ?_
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (z.ofLp i).re)
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (z.ofLp i).im)
  have hnorm_z : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq z, EuclideanSpace.norm_sq_eq u, EuclideanSpace.norm_sq_eq v,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [u, v, Real.norm_eq_abs] using complex_norm_sq (z.ofLp i)
  have hnorm_TBz : ‖TB z‖ ^ 2 = ‖TA u‖ ^ 2 + ‖TA v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq (TB z), EuclideanSpace.norm_sq_eq (TA u),
      EuclideanSpace.norm_sq_eq (TA v), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : ((TB z).ofLp i).re = (TA u).ofLp i := by
      simp [TB, TA, B, u, Matrix.mulVec, dotProduct]
    have him : ((TB z).ofLp i).im = (TA v).ofLp i := by
      simp [TB, TA, B, v, Matrix.mulVec, dotProduct]
    simpa only [hre, him, Real.norm_eq_abs] using complex_norm_sq ((TB z).ofLp i)
  rw [hnorm_TBz, mul_pow, hnorm_z]
  calc
    ‖TA u‖ ^ 2 + ‖TA v‖ ^ 2
        ≤ (‖TA‖ * ‖u‖) ^ 2 + (‖TA‖ * ‖v‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) (TA.le_opNorm u) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (TA.le_opNorm v) 2)
    _ = ‖TA‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring

/-- Compatibility of `dExpInvOp` with complexification `Complex.ofRealHom` on `‖A‖ < Real.pi`. -/
theorem map_ofReal_dExpInvOp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ‖A‖ < Real.pi)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (dExpInvOp ℝ A M).map Complex.ofRealHom =
      dExpInvOp ℂ (A.map Complex.ofRealHom) (M.map Complex.ofRealHom) := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hAC : ‖A.map Complex.ofRealHom‖ < Real.pi := (norm_map_ofReal_le A).trans_lt hA
  rw [dExpInvOp_apply_eq_tsum hA, dExpInvOp_apply_eq_tsum hAC]
  change mapOfRealCLM' (∑' k : ℕ, ((bernoulli k : ℝ) / (k.factorial : ℝ)) • adPow ℝ A k M) = _
  rw [mapOfRealCLM'.map_tsum (summable_dExpInvOp_apply hA M)]
  refine tsum_congr fun k ↦ ?_
  rw [_root_.map_smul mapOfRealCLM']
  change ((bernoulli k : ℝ) / (k.factorial : ℝ)) • (adPow ℝ A k M).map Complex.ofRealHom = _
  rw [map_ofReal_adPow, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast
  rfl

end Complexification

end BakerInversion

end Papers.arxiv_2001_01098
