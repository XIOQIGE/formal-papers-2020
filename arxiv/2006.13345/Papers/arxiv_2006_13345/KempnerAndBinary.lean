module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Curious convergent
   series of integers with missing digits", arXiv:2006.13345v5, https://arxiv.org/abs/2006.13345.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_13345.BoundedQuotients

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kempner's Theorem, Binary Prescribed Digits, Witnesses, and Proof-Step Counterexample

This module formalizes Kempner's theorem (`main.tex` lines 105–115, 337–338), Corollary 1
(`main.tex` lines 407–429), non-constant-base joint witnesses on `Nat.GAdic.alternatingSeq`, and
a formal counterexample to an intermediate step in the proof of Theorem 1 (`main.tex` lines
394–395) from Melvyn B. Nathanson, *"Curious convergent series of integers with missing digits"*
(`arXiv:2006.13345v5`, `main.tex`).

## Main declarations

- `Papers.arxiv_2006_13345.kempner_base_hasAsymptoticDensity_zero_and_summable`,
  `Papers.arxiv_2006_13345.kempner_decimal_hasAsymptoticDensity_zero_and_summable`
- `Papers.arxiv_2006_13345.binaryPrescribedDigitSet`,
  `Papers.arxiv_2006_13345.binaryPrescribedDigitSet_def`,
  `Papers.arxiv_2006_13345.mem_binaryPrescribedDigitSet_iff`,
  `Papers.arxiv_2006_13345.mem_binaryPrescribedDigitSet_iff_block`,
  `Papers.arxiv_2006_13345.binaryPrescribedDigitSet_summable`,
  `Papers.arxiv_2006_13345.binaryPrescribedDigitSet_not_summable`
- `Papers.arxiv_2006_13345.exists_alternatingSeq_convergent_witness`,
  `Papers.arxiv_2006_13345.exists_alternatingSeq_divergent_witness`
- `Papers.arxiv_2006_13345.theorem_converges_proof_step_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2006.13345v5`):
  - Section 1 (`lines 105–115`, `337–338`):
    `kempner_base_hasAsymptoticDensity_zero_and_summable`,
    `kempner_decimal_hasAsymptoticDensity_zero_and_summable`.
  - Section 2, Corollary 1 (`lines 407–429`):
    `binaryPrescribedDigitSet`, `mem_binaryPrescribedDigitSet_iff_block`,
    `binaryPrescribedDigitSet_summable`, `binaryPrescribedDigitSet_not_summable`.

## Formalization notes

- **Section 2, proof of Theorem 1 (`main.tex` lines 394–395)**: the proof invokes Lemma 1(b) to
  lower-bound `|A_k| / g_{k+1}` for all `k ≥ k₁` without excluding indices `k ∈ I` where
  `U_k = [1, d_k - 1]` and `A_k = ∅` (`missingDigitsBlock g I U k = ∅`). The theorem statement
  itself remains true and is proved in `BoundedQuotients.lean`
  (`not_summable_recip_of_isBoundedQuotients`); a formal counterexample to the intermediate step is
  given by `theorem_converges_proof_step_counterexample`.
-/

public section

open PaperLib

namespace Papers.arxiv_2006_13345

/-! ### Kempner's theorem and binary prescribed-digit corollary -/

section KempnerAndCorollary1

/-- Kempner's theorem for arbitrary integer base `g ≥ 2` and any missing digit `c < g`
(including `c = 0`): `baseMissingDigitSet g c` has asymptotic density zero and a convergent
harmonic series. -/
theorem kempner_base_hasAsymptoticDensity_zero_and_summable {g c : ℕ} (hg : 2 ≤ g) (hc : c < g) :
    ProbabilityTheory.HasAsymptoticDensity (baseMissingDigitSet g c) 0 ∧
      Summable (fun a : baseMissingDigitSet g c ↦ (1 : ℝ) / (a : ℝ)) := by
  rw [baseMissingDigitSet_eq_missingDigitsSet hg c]
  refine hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients
    (Nat.GAdic.isBoundedQuotients_powSeq hg)
    (isProperDigitFilter_powSeq_singleton hg hc) (δ := 1) one_pos (k₀ := (4 * g) ^ 2) ?_
  intro k hk
  rw [countingFn_univ]
  have hg_gt : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hg_sub_pos : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 64 ≤ (4 * g) ^ 2 := by nlinarith
    exact_mod_cast (by omega : 0 < k)
  have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlog_ge : 1 / (g : ℝ) ≤ Real.log ((g : ℝ) / ((g : ℝ) - 1)) := by
    have hpos_div : (0 : ℝ) < ((g : ℝ) - 1) / (g : ℝ) := by positivity
    have hinv := Real.log_le_sub_one_of_pos hpos_div
    rw [← inv_div ((g : ℝ) - 1) (g : ℝ), Real.log_inv]
    have hsub : ((g : ℝ) - 1) / (g : ℝ) - 1 = -(1 / (g : ℝ)) := by
      field_simp
      ring
    linarith
  have hlogk : Real.log (k : ℝ) ≤ 2 * √(k : ℝ) := by
    have hsq : (k : ℝ) = √(k : ℝ) ^ 2 := (Real.sq_sqrt hk_pos.le).symm
    have h1 : Real.log (k : ℝ) = 2 * Real.log √(k : ℝ) := by
      rw [hsq, Real.log_pow]
      norm_num
    have h2 : Real.log √(k : ℝ) ≤ √(k : ℝ) :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    linarith
  have h4g_le : 4 * (g : ℝ) ≤ √(k : ℝ) := by
    have hk_real : (4 * (g : ℝ)) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hk
    exact (Real.le_sqrt_of_sq_le hk_real)
  have hmul_le : 4 * (g : ℝ) * √(k : ℝ) ≤ (k : ℝ) := by
    calc 4 * (g : ℝ) * √(k : ℝ) ≤ √(k : ℝ) * √(k : ℝ) :=
          mul_le_mul_of_nonneg_right h4g_le hsqrt_pos.le
      _ = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
  calc (((1 + 1 : ℝ) * Real.log (k : ℝ)) / Real.log ((g : ℝ) / ((g : ℝ) - 1)))
      ≤ (2 * (2 * √(k : ℝ))) / (1 / (g : ℝ)) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hlog_ge
    _ = 4 * (g : ℝ) * √(k : ℝ) := by field_simp; norm_num
    _ ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith

/-- Kempner's decimal theorem for every decimal digit `c < 10` (including `c = 0`):
`decimalMissingDigitSet c` has asymptotic density zero and a convergent harmonic series. -/
theorem kempner_decimal_hasAsymptoticDensity_zero_and_summable {c : ℕ} (hc : c < 10) :
    ProbabilityTheory.HasAsymptoticDensity (decimalMissingDigitSet c) 0 ∧
      Summable (fun a : decimalMissingDigitSet c ↦ (1 : ℝ) / (a : ℝ)) :=
  kempner_base_hasAsymptoticDensity_zero_and_summable (by decide : 2 ≤ 10) hc

/-- Binary prescribed-digit set: positive integers `n` whose canonical base-`2` digits `c_i`
satisfy `c_i = v_i` for all `i ∈ I ∩ [0, k]` (where `n ∈ [2^k, 2^{k+1} - 1]`). -/
def binaryPrescribedDigitSet (I : Set ℕ) (v : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ i < (Nat.digits 2 n).length, i ∈ I → (Nat.digits 2 n).getD i 0 = v i}

/-- Definitional unfolding of `binaryPrescribedDigitSet`. -/
theorem binaryPrescribedDigitSet_def (I : Set ℕ) (v : ℕ → ℕ) :
    binaryPrescribedDigitSet I v =
      {n : ℕ | 0 < n ∧ ∀ i < (Nat.digits 2 n).length, i ∈ I → (Nat.digits 2 n).getD i 0 = v i} := by
  rfl

/-- Membership characterization for `binaryPrescribedDigitSet`. -/
@[simp, grind =]
theorem mem_binaryPrescribedDigitSet_iff {I : Set ℕ} {v : ℕ → ℕ} {n : ℕ} :
    n ∈ binaryPrescribedDigitSet I v ↔
      0 < n ∧ ∀ i < (Nat.digits 2 n).length, i ∈ I → (Nat.digits 2 n).getD i 0 = v i :=
  Iff.rfl

/-- Blockwise characterization of `binaryPrescribedDigitSet I v`: `n` belongs to
`binaryPrescribedDigitSet I v` iff for the unique `k` with `n ∈ [2^k, 2^{k+1} - 1]`,
`Nat.GAdic.digit (Nat.GAdic.powSeq 2) n i = v i` for all `i ∈ I ∩ [0, k]`. -/
theorem mem_binaryPrescribedDigitSet_iff_block {I : Set ℕ} {v : ℕ → ℕ} {n : ℕ} :
    n ∈ binaryPrescribedDigitSet I v ↔
      ∃ k : ℕ, n ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1) ∧
        ∀ i ≤ k, i ∈ I → Nat.GAdic.digit (Nat.GAdic.powSeq 2) n i = v i := by
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  have hg := Nat.GAdic.isSeq_powSeq h2
  have hlen : Nat.GAdic.len (Nat.GAdic.powSeq 2) n = (Nat.digits 2 n).length :=
    Nat.GAdic.len_powSeq_eq_length_digits h2 n
  constructor
  · rintro ⟨hn, hdig⟩
    have hpos_len : 0 < (Nat.digits 2 n).length := by
      rw [← hlen]
      exact hg.len_pos_iff.mpr hn
    let k : ℕ := (Nat.digits 2 n).length - 1
    refine ⟨k, ?_, fun i hik hiI ↦ ?_⟩
    · have hblk := hg.mem_block_len hn
      rw [Nat.GAdic.mem_block_iff, hlen, show (Nat.digits 2 n).length - 1 = k from rfl,
        Nat.GAdic.powSeq_def, Nat.GAdic.powSeq_def] at hblk
      rw [show k + 1 = (Nat.digits 2 n).length from Nat.sub_add_cancel hpos_len]
      exact Finset.mem_Icc.mpr ⟨hblk.1, Nat.le_pred_of_lt hblk.2⟩
    · rw [Nat.GAdic.digit_powSeq_eq_digits_getD h2]
      exact hdig i (by omega) hiI
  · rintro ⟨k, hk, hdig⟩
    have hk_icc := Finset.mem_Icc.mp hk
    have hpos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) k) hk_icc.1
    have hlt : n < 2 ^ (k + 1) := by
      have hpow_pos : 0 < 2 ^ (k + 1) := pow_pos (by decide : 0 < 2) (k + 1)
      omega
    have hmem_blk : n ∈ Nat.GAdic.block (Nat.GAdic.powSeq 2) (k + 1) := by
      rw [Nat.GAdic.mem_block_iff, Nat.add_sub_cancel, Nat.GAdic.powSeq_def,
        Nat.GAdic.powSeq_def]
      exact ⟨hk_icc.1, hlt⟩
    have hlen_eq : (Nat.digits 2 n).length = k + 1 := by
      rw [← hlen]
      exact (hg.len_eq_iff hpos).mpr hmem_blk
    refine ⟨hpos, fun i hi hiI ↦ ?_⟩
    rw [← Nat.GAdic.digit_powSeq_eq_digits_getD h2]
    exact hdig i (by omega) hiI

private theorem binaryPrescribedDigitSet_eq_missingDigitsSet {I : Set ℕ} {v : ℕ → ℕ}
    (hv : ∀ i ∈ I, v i = 0 ∨ v i = 1) :
    binaryPrescribedDigitSet I v =
      missingDigitsSet (Nat.GAdic.powSeq 2) I (fun i ↦ {1 - v i}) := by
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  ext n
  simp only [mem_binaryPrescribedDigitSet_iff, mem_missingDigitsSet_iff,
    Nat.GAdic.len_powSeq_eq_length_digits h2, Finset.mem_singleton]
  refine and_congr_right fun hn ↦ forall₂_congr fun i _ ↦ forall_congr' fun hiI ↦ ?_
  rw [Nat.GAdic.digit_powSeq_eq_digits_getD h2]
  have hlt : (Nat.digits 2 n).getD i 0 < 2 := by
    rw [← Nat.GAdic.digit_powSeq_eq_digits_getD h2]
    have hlt_q := (Nat.GAdic.isSeq_powSeq h2).digit_lt n i
    rwa [Nat.GAdic.quotBase_powSeq h2 i] at hlt_q
  rcases hv i hiI with h0 | h1 <;> omega

private theorem isProperDigitFilter_binary {I : Set ℕ} {v : ℕ → ℕ}
    (hv : ∀ i ∈ I, v i = 0 ∨ v i = 1) :
    IsProperDigitFilter (Nat.GAdic.powSeq 2) I (fun i ↦ {1 - v i}) := by
  rw [isProperDigitFilter_def]
  intro i hiI
  refine ⟨Finset.singleton_nonempty _, ?_⟩
  rw [Nat.GAdic.quotBase_powSeq (by decide : 2 ≤ 2) i, Finset.ssubset_iff_of_subset]
  · rcases hv i hiI with h0 | h1
    · refine ⟨0, Finset.mem_range.mpr (by decide), ?_⟩
      simp [h0]
    · refine ⟨1, Finset.mem_range.mpr (by decide), ?_⟩
      simp [h1]
  · intro x hx
    rw [Finset.mem_singleton] at hx
    rcases hv i hiI with h0 | h1
    · simp only [h0, Nat.sub_zero] at hx
      exact Finset.mem_range.mpr (by omega)
    · simp only [h1, Nat.sub_self] at hx
      exact Finset.mem_range.mpr (by omega)

/-- Convergence criterion for `binaryPrescribedDigitSet I v`: if `(v_i)_{i ∈ I}` is a
`{0, 1}`-valued sequence and `countingFn I k ≥ (1 + δ) * log₂ k` for some `δ > 0` and all
`k ≥ k₀`, then the harmonic series over `binaryPrescribedDigitSet I v` converges. -/
theorem binaryPrescribedDigitSet_summable {I : Set ℕ} {v : ℕ → ℕ}
    (hv : ∀ i ∈ I, v i = 0 ∨ v i = 1) {δ : ℝ} (hδ : 0 < δ) {k₀ : ℕ}
    (hI : ∀ k ≥ k₀, (1 + δ) * Real.logb 2 (k : ℝ) ≤ (countingFn I k : ℝ)) :
    Summable (fun a : binaryPrescribedDigitSet I v ↦ (1 : ℝ) / (a : ℝ)) := by
  rw [binaryPrescribedDigitSet_eq_missingDigitsSet hv]
  refine summable_recip_of_isBoundedQuotients (Nat.GAdic.isBoundedQuotients_powSeq (by decide))
    (isProperDigitFilter_binary hv) hδ (k₀ := k₀) fun k hk ↦ ?_
  simp only [Nat.cast_ofNat]
  have hlog : Real.log ((2 : ℝ) / ((2 : ℝ) - 1)) = Real.log 2 := by norm_num
  rw [hlog, show ((1 + δ) * Real.log (k : ℝ)) / Real.log 2 = (1 + δ) * Real.logb 2 (k : ℝ) by
    rw [Real.logb, mul_div_assoc]]
  exact hI k hk

/-- Divergence criterion for `binaryPrescribedDigitSet I v`: if `(v_i)_{i ∈ I}` is a
`{0, 1}`-valued sequence and `countingFn I k ≤ (1 - δ) * log₂ k` for some `δ > 0` and all
`k ≥ k₁`, then the harmonic series over `binaryPrescribedDigitSet I v` diverges. -/
theorem binaryPrescribedDigitSet_not_summable {I : Set ℕ} {v : ℕ → ℕ}
    (hv : ∀ i ∈ I, v i = 0 ∨ v i = 1) {δ : ℝ} (hδ : 0 < δ) {k₁ : ℕ}
    (hI : ∀ k ≥ k₁, (countingFn I k : ℝ) ≤ (1 - δ) * Real.logb 2 (k : ℝ)) :
    ¬ Summable (fun a : binaryPrescribedDigitSet I v ↦ (1 : ℝ) / (a : ℝ)) := by
  rw [binaryPrescribedDigitSet_eq_missingDigitsSet hv]
  refine not_summable_recip_of_isBoundedQuotients (Nat.GAdic.isBoundedQuotients_powSeq (by decide))
    (isProperDigitFilter_binary hv) hδ (k₁ := k₁) fun k hk ↦ ?_
  simp only [Nat.cast_ofNat]
  rw [show ((1 - δ) * Real.log (k : ℝ)) / Real.log 2 = (1 - δ) * Real.logb 2 (k : ℝ) by
    rw [Real.logb, mul_div_assoc]]
  exact hI k hk

end KempnerAndCorollary1

/-! ### Non-constant-base joint witnesses and proof-step counterexample -/

section WitnessesAndErrata

private theorem isProperDigitFilter_alternatingSeq_zero (I : Set ℕ) :
    IsProperDigitFilter Nat.GAdic.alternatingSeq I (fun _ ↦ {0}) := by
  rw [isProperDigitFilter_def]
  intro i _
  refine ⟨Finset.singleton_nonempty 0, ?_⟩
  have h2 : 2 ≤ Nat.GAdic.quotBase Nat.GAdic.alternatingSeq i :=
    Nat.GAdic.isSeq_alternatingSeq.two_le_quotBase i
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_range.mpr (by omega)

/-- Concrete non-constant-base (`Nat.GAdic.alternatingSeq`, `d = 3`) witness for the
bounded-quotient convergence regime: forbidding digit `0` at every index `I = Set.univ` yields a
set of asymptotic density zero with a convergent harmonic series. -/
theorem exists_alternatingSeq_convergent_witness :
    ∃ (g : ℕ → ℕ) (d : ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ),
      Nat.GAdic.IsBoundedQuotients g d ∧ IsProperDigitFilter g I U ∧
        ProbabilityTheory.HasAsymptoticDensity (missingDigitsSet g I U) 0 ∧
        Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) := by
  refine ⟨Nat.GAdic.alternatingSeq, 3, Set.univ, fun _ ↦ {0},
    Nat.GAdic.isBoundedQuotients_alternatingSeq, isProperDigitFilter_alternatingSeq_zero Set.univ,
    ?_⟩
  refine hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients
    Nat.GAdic.isBoundedQuotients_alternatingSeq (isProperDigitFilter_alternatingSeq_zero Set.univ)
    (δ := 1) one_pos (k₀ := 200) ?_
  intro k hk
  rw [countingFn_univ]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlogk : Real.log (k : ℝ) ≤ 2 * √(k : ℝ) := by
    have h1 : Real.log (k : ℝ) = 2 * Real.log √(k : ℝ) := by
      have hsq : (k : ℝ) = √(k : ℝ) ^ 2 := (Real.sq_sqrt hk_pos.le).symm
      rw [hsq, Real.log_pow]
      norm_num
    have h2 : Real.log √(k : ℝ) ≤ √(k : ℝ) :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    linarith
  -- `log (3 / 2) > 1 / 3` since `exp 1 < 3 < (3/2)^3 = 27/8 = 3.375`.
  have hlog32 : (1 / 3 : ℝ) < Real.log ((3 : ℝ) / ((3 : ℝ) - 1)) := by
    have hexp1 : Real.exp 1 < ((3 : ℝ) / ((3 : ℝ) - 1)) ^ (3 : ℕ) := by
      have h := Real.exp_one_lt_d9
      norm_num at h ⊢
      linarith
    have h1 : 1 < 3 * Real.log ((3 : ℝ) / ((3 : ℝ) - 1)) := by
      conv_lhs => rw [← Real.log_exp 1]
      rw [show (3 : ℝ) * Real.log ((3 : ℝ) / ((3 : ℝ) - 1)) =
        Real.log (((3 : ℝ) / ((3 : ℝ) - 1)) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1
    linarith
  have hsqrt_le : 12 * √(k : ℝ) ≤ (k : ℝ) + 1 := by
    have hk_real : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : (12 * √(k : ℝ)) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk_pos.le]
      nlinarith
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  calc (((1 + 1 : ℝ) * Real.log (k : ℝ)) / Real.log ((3 : ℝ) / ((3 : ℝ) - 1)))
      ≤ (2 * (2 * √(k : ℝ))) / (1 / 3 : ℝ) :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) hlog32.le
    _ = 12 * √(k : ℝ) := by ring
    _ ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith

/-- Concrete non-constant-base (`Nat.GAdic.alternatingSeq`, `d = 3`) witness for the
bounded-quotient divergence regime: forbidding digit `0` on the sparse set `I = {27 ^ m | m : ℕ}`
yields a missing-digit set whose harmonic series diverges. -/
theorem exists_alternatingSeq_divergent_witness :
    ∃ (g : ℕ → ℕ) (d : ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ),
      Nat.GAdic.IsBoundedQuotients g d ∧ IsProperDigitFilter g I U ∧
        ¬ Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) := by
  let I : Set ℕ := {i : ℕ | ∃ m : ℕ, i = 27 ^ m}
  refine ⟨Nat.GAdic.alternatingSeq, 3, I, fun _ ↦ {0},
    Nat.GAdic.isBoundedQuotients_alternatingSeq, isProperDigitFilter_alternatingSeq_zero I, ?_⟩
  refine not_summable_recip_of_isBoundedQuotients Nat.GAdic.isBoundedQuotients_alternatingSeq
    (isProperDigitFilter_alternatingSeq_zero I) (δ := 1 / 2) (by norm_num) (k₁ := 729) ?_
  intro k hk
  -- Every `27 ^ m ≤ k` satisfies `m ≤ Nat.log 27 k`.
  have h27_gt : (1 : ℕ) < 27 := by decide
  have hcard_le : ∀ m : ℕ, k < 27 ^ m → countingFn I k ≤ m := by
    intro m hm
    have hsub : I ∩ Set.Iic k ⊆ ((Finset.range m).image (27 ^ ·) : Set ℕ) := by
      rintro i ⟨⟨j, rfl⟩, hik⟩
      have hjm : j < m := (Nat.pow_lt_pow_iff_right h27_gt).mp (lt_of_le_of_lt hik hm)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjm, rfl⟩)
    rw [countingFn_def]
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
      (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans (by simp))
  have hk_pos : 0 < k := by omega
  have hk_lt_pow : k < 27 ^ (Nat.log 27 k + 1) := Nat.lt_pow_succ_log_self h27_gt k
  have hpow_le_k : 27 ^ (Nat.log 27 k) ≤ k := Nat.pow_log_le_self 27 hk_pos.ne'
  have hcnt_le : countingFn I k ≤ Nat.log 27 k + 1 := hcard_le _ hk_lt_pow
  have hlog27_ge_2 : 2 ≤ Nat.log 27 k :=
    (Nat.le_log_iff_pow_le h27_gt hk_pos.ne').mpr (by simpa using hk)
  have hlog27_real : ((Nat.log 27 k : ℕ) : ℝ) * Real.log 27 ≤ Real.log (k : ℝ) := by
    have hle : ((27 ^ Nat.log 27 k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpow_le_k
    have hpos_p : (0 : ℝ) < ((27 ^ Nat.log 27 k : ℕ) : ℝ) := by positivity
    have hlog_p := Real.log_le_log hpos_p hle
    push_cast at hlog_p
    rwa [Real.log_pow] at hlog_p
  have hlog27_eq : Real.log (27 : ℝ) = 3 * Real.log (3 : ℝ) := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hle_half : ((Nat.log 27 k + 1 : ℕ) : ℝ) * Real.log 3 ≤
      (1 - (1 / 2 : ℝ)) * Real.log (k : ℝ) := by
    have hnat : ((Nat.log 27 k + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((Nat.log 27 k : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) ≤ ((Nat.log 27 k : ℕ) : ℝ) := by exact_mod_cast hlog27_ge_2
      push_cast
      linarith
    calc ((Nat.log 27 k + 1 : ℕ) : ℝ) * Real.log 3
        ≤ ((3 / 2 : ℝ) * ((Nat.log 27 k : ℕ) : ℝ)) * Real.log 3 :=
          mul_le_mul_of_nonneg_right hnat hlog3_pos.le
      _ = (1 / 2 : ℝ) * (((Nat.log 27 k : ℕ) : ℝ) * (3 * Real.log 3)) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) := by
          rw [← hlog27_eq]
          exact mul_le_mul_of_nonneg_left hlog27_real (by norm_num)
      _ = (1 - (1 / 2 : ℝ)) * Real.log (k : ℝ) := by ring
  calc (countingFn I k : ℝ)
      ≤ ((Nat.log 27 k + 1 : ℕ) : ℝ) := by exact_mod_cast hcnt_le
    _ ≤ ((1 - (1 / 2 : ℝ)) * Real.log (k : ℝ)) / Real.log (3 : ℝ) := by
        rwa [le_div_iff₀ hlog3_pos]

/-- Counterexample showing that under `Nat.GAdic.IsBoundedQuotients g d`,
`IsProperDigitFilter g I U`, and `countingFn I m ≤ (1 - δ) * log m / log d` for all `m ≥ k₁`, an
individual block `missingDigitsBlock g I U k` (`k ≥ k₁`) may still be empty and violate the
termwise lower bound `(1 / 2) * (1 / k ^ (1 - δ)) ≤ |A_k| / g (k + 1)` (witnessed by
`g = powSeq 3`, `d = 3`, `I = {9 ^ (m + 1) | m : ℕ}`, `U _ = {1, 2}`, `δ = 1 / 2`, `k₁ = k = 9`).
-/
theorem theorem_converges_proof_step_counterexample :
    ∃ (g : ℕ → ℕ) (d : ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) (δ : ℝ) (k₁ k : ℕ),
      Nat.GAdic.IsBoundedQuotients g d ∧ IsProperDigitFilter g I U ∧
        0 < δ ∧ k₁ ≤ k ∧
        (∀ m ≥ k₁, (countingFn I m : ℝ) ≤ ((1 - δ) * Real.log (m : ℝ)) / Real.log (d : ℝ)) ∧
        missingDigitsBlock g I U k = ∅ ∧
        ¬ ((1 / 2 : ℝ) * (1 / (k : ℝ) ^ (1 - δ)) ≤
          ((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ)) := by
  let g := Nat.GAdic.powSeq 3
  let I : Set ℕ := {i : ℕ | ∃ m : ℕ, i = 9 ^ (m + 1)}
  let U : ℕ → Finset ℕ := fun _ ↦ {1, 2}
  have hgd : Nat.GAdic.IsBoundedQuotients g 3 := Nat.GAdic.isBoundedQuotients_powSeq (by decide)
  have hU : IsProperDigitFilter g I U := by
    rw [isProperDigitFilter_def]
    intro i _
    refine ⟨⟨1, by simp [U]⟩, ?_⟩
    rw [Nat.GAdic.quotBase_powSeq (by decide : 2 ≤ 3) i, Finset.ssubset_iff_of_subset]
    · exact ⟨0, Finset.mem_range.mpr (by decide), by simp [U]⟩
    · intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by decide)
  have hI_bd : ∀ m ≥ 9,
      (countingFn I m : ℝ) ≤ ((1 - (1 / 2 : ℝ)) * Real.log (m : ℝ)) / Real.log (3 : ℝ) := by
    intro m hm
    have h9_gt : (1 : ℕ) < 9 := by decide
    have hm_pos : 0 < m := by omega
    have hcard_le : countingFn I m ≤ Nat.log 9 m := by
      have hm_lt : m < 9 ^ (Nat.log 9 m + 1) := Nat.lt_pow_succ_log_self h9_gt m
      have hsub : I ∩ Set.Iic m ⊆ ((Finset.range (Nat.log 9 m)).image (fun j ↦ 9 ^ (j + 1)) :
          Set ℕ) := by
        rintro i ⟨⟨j, rfl⟩, him⟩
        have hjm : j + 1 < Nat.log 9 m + 1 :=
          (Nat.pow_lt_pow_iff_right h9_gt).mp (lt_of_le_of_lt him hm_lt)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
      rw [countingFn_def]
      exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
        (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans (by simp))
    have hpow_le : 9 ^ Nat.log 9 m ≤ m := Nat.pow_log_le_self 9 hm_pos.ne'
    have hlog_p : ((Nat.log 9 m : ℕ) : ℝ) * Real.log 9 ≤ Real.log (m : ℝ) := by
      have hle : ((9 ^ Nat.log 9 m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpow_le
      have hlog := Real.log_le_log (by positivity) hle
      push_cast at hlog
      rwa [Real.log_pow] at hlog
    have hlog9 : Real.log (9 : ℝ) = 2 * Real.log (3 : ℝ) := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog3_pos]
    calc (countingFn I m : ℝ) * Real.log 3
        ≤ ((Nat.log 9 m : ℕ) : ℝ) * Real.log 3 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hlog3_pos.le
      _ = (1 / 2 : ℝ) * (((Nat.log 9 m : ℕ) : ℝ) * (2 * Real.log 3)) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.log (m : ℝ) := by
          rw [← hlog9]
          exact mul_le_mul_of_nonneg_left hlog_p (by norm_num)
      _ = (1 - (1 / 2 : ℝ)) * Real.log (m : ℝ) := by ring
  have hk_mem : (9 : ℕ) ∈ I := ⟨0, rfl⟩
  have hk_empty : missingDigitsBlock g I U 9 = ∅ := by
    rw [missingDigitsBlock_eq_empty_iff hgd.1 hU 9]
    refine ⟨hk_mem, ?_⟩
    rw [Nat.GAdic.quotBase_powSeq (by decide : 2 ≤ 3) 9]
    ext x
    simp [U, Finset.mem_Icc]
    omega
  refine ⟨g, 3, I, U, 1 / 2, 9, 9, hgd, hU, by norm_num, le_rfl, hI_bd, hk_empty, ?_⟩
  rw [hk_empty]
  simp only [Finset.card_empty, Nat.cast_zero, zero_div, not_le]
  positivity

end WitnessesAndErrata

end Papers.arxiv_2006_13345
