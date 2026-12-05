module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaijong Hwang, Christoph A. Marx, Joseph Seaward, Svetlana Jitomirskaya, and Maxim Olshanii,
"Growth of the Wang-Casati-Prosen counter in an integrable billiard", arXiv:2011.09467 (v4),
https://arxiv.org/abs/2011.09467, published in SciPost Phys. 14, 017 (2023),
https://doi.org/10.21468/SciPostPhys.14.2.017. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Dynamics.Circle.ConvergentError
public import PaperLib.Dynamics.Circle.ExpandingErgodic
public import PaperLib.MeasureTheory.Group.SteinhausWeil

import Mathlib.MeasureTheory.Function.Floor

/-!
# Continued-Fraction Sequences, Convergent Parities, and Full-Measure Initial Conditions

This module formalizes three ingredients from Hwang, Marx, Seaward, Jitomirskaya, and Olshanii
(`arXiv:2011.09467v4`) concerning continued-fraction parameter constructions and full-measure sets
of initial conditions on `[0, 1)`:

1. **Real realization of continued-fraction partial-quotient sequences**: given any sequence
   `b : ℕ → ℕ` with `1 ≤ b k`, `cfReal b := GenContFract.infEvalInt 0 (fun | 0 => 0 | k + 1 => b k)`
   (reusing `PaperLib.Algebra.ContinuedFractions.Evaluation`) yields an irrational real in
   `(0, 1)` with `cfPartQuotNat (cfReal b) (k + 1) = b k`.
2. **Convergent parity criteria**:
   - when all partial quotients `a_k = cfPartQuotNat σ k` (`1 ≤ k`) are odd, `p_n` is even iff
     `3 ∣ n` and `q_n` is even iff `n % 3 = 2`, so `n_m = 3 (2m - 1) + 1` (`1 ≤ m`) yields even
     indices `n_m ≥ 2` with both `(convNum σ n_m).natAbs` and `convDen σ n_m` odd;
   - for the linear continued fraction `b k = k + 2` (`σ = [0; 2, 3, 4, ...]`), both
     `(convNum σ (4 * m + 2)).natAbs` and `convDen σ (4 * m + 2)` are odd for all `m : ℕ`, with
     explicit convergent values `(p₂, q₂) = (3, 7)`, `(p₆, q₆) = (3015, 6961)`, and
     `(p₁₀, q₁₀) = (25121075, 57999271)`.
3. **Full Lebesgue measure of `omegaSet`**: for any sequence `q_seq : ℕ → ℕ` of odd denominators,
   the set `omegaSet q_seq ⊆ [0, 1)` of initial conditions satisfying `{x₀ q_seq m} < 1 - 1 / Q`
   frequently for some `Q ≥ 1` has full Lebesgue measure `1`, proved via the measurable proper
   subgroup `zeroLimitAddSubgroup q_seq ≤ UnitAddCircle` and the Steinhaus–Weil rigidity theorem.

## Main declarations

- `cfReal`, `cfReal_pos`, `cfReal_lt_one`, `cfReal_mem_Ioo`, `cfPartQuotNat_cfReal_succ`,
  `irrational_cfReal`: realization of irrational reals in `(0, 1)` from positive natural
  partial-quotient sequences via `GenContFract.infEvalInt`.
- `even_convNum_natAbs_iff_mod_three`, `even_convDen_iff_mod_three`,
  `odd_conv_subseq_of_forall_odd`: modulo-`3` convergent parity periodicity for odd partial
  quotients.
- `odd_conv_four_mul_add_two_of_linear`, `convNum_linear_two`, `convDen_linear_two`,
  `convNum_linear_six`, `convDen_linear_six`, `convNum_linear_ten`, `convDen_linear_ten`,
  `sigmaFixed`: stride-`4` odd convergent parity, exact convergent evaluations at `n = 2, 6, 10`,
  and concrete realization for `b k = k + 2`.
- `omegaSet`, `zero_mem_omegaSet`, `measurableSet_omegaSet`, `zeroLimitAddSubgroup`,
  `measurableSet_zeroLimitAddSubgroup`, `zeroLimitAddSubgroup_ne_top_of_forall_odd`,
  `volume_Ico_sdiff_omegaSet_eq_zero`, `volume_omegaSet_eq_one`,
  `volume_omegaSet_sigmaFixed_eq_one`: full Lebesgue measure of `omegaSet q_seq`.

## Source correspondence

- `Hwang_counter_to_arXiv_V12.tex` (`arXiv:2011.09467v4`):
  - Section 7 (Remark 7.2, Eqs. (25) and (27), lines 798–811):
    `omegaSet`, `omegaSet_def`, `mem_omegaSet_iff`, `omegaSet_subset_Ico`, `zero_mem_omegaSet`,
    `measurableSet_omegaSet`, `zeroLimitAddSubgroup`, `mem_zeroLimitAddSubgroup_iff`,
    `measurableSet_zeroLimitAddSubgroup`, `half_notMem_zeroLimitAddSubgroup_of_forall_odd`,
    `zeroLimitAddSubgroup_ne_top_of_forall_odd`,
    `Ico_sdiff_omegaSet_subset_preimage_zeroLimitAddSubgroup`,
    `volume_Ico_sdiff_omegaSet_eq_zero`, `volume_omegaSet_eq_one`.
  - Section 7 (Eqs. (28)–(30), lines 814–835): `cfReal`, `cfReal_def`, `cfReal_pos`,
    `cfReal_lt_one`, `cfReal_mem_Ioo`, `cfPartQuotNat_cfReal_succ`, `irrational_cfReal`,
    `even_convNum_natAbs_iff_mod_three`, `even_convDen_iff_mod_three`,
    `odd_conv_subseq_of_forall_odd`.
  - Section 8 (Eq. (52), lines 1037–1088):
    `odd_conv_four_mul_add_two_of_linear`, `convNum_linear_two`, `convDen_linear_two`,
    `convNum_linear_six`, `convDen_linear_six`, `convNum_linear_ten`, `convDen_linear_ten`,
    `sigmaFixed`, `sigmaFixed_def`, `irrational_sigmaFixed`, `sigmaFixed_mem_Ioo`,
    `cfPartQuotNat_sigmaFixed_succ`, `odd_conv_four_mul_add_two_sigmaFixed`,
    `volume_omegaSet_sigmaFixed_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09467

open Filter MeasureTheory Topology Dynamics PaperLib.Dynamics
open scoped ENNReal

/-! ### Continued-fraction real realization from a partial-quotient sequence -/

section ContinuedFractionRealization

/-- Real number `[0; b 0, b 1, …]` realized via `GenContFract.infEvalInt`. -/
noncomputable def cfReal (b : ℕ → ℕ) : ℝ :=
  GenContFract.infEvalInt 0 (fun | 0 => 0 | k + 1 => b k)

/-- Definitional formula for `cfReal b`. -/
theorem cfReal_def (b : ℕ → ℕ) :
    cfReal b = GenContFract.infEvalInt 0 (fun | 0 => 0 | k + 1 => b k) :=
  rfl

private lemma cfRealSeq_pos {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) :
    ∀ i : ℕ, 1 ≤ i → 1 ≤ (fun | 0 => 0 | k + 1 => b k) i := by
  intro i hi
  cases i with
  | zero => omega
  | succ k => exact hb k

/-- Whenever `∀ k, 1 ≤ b k`, the limit `cfReal b` is strictly positive. -/
theorem cfReal_pos {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) : 0 < cfReal b :=
  GenContFract.infEvalInt_zero_pos (cfRealSeq_pos hb)

/-- Whenever `∀ k, 1 ≤ b k`, the limit `cfReal b` is strictly less than `1`. -/
theorem cfReal_lt_one {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) : cfReal b < 1 :=
  GenContFract.infEvalInt_zero_lt_one (cfRealSeq_pos hb)

/-- Whenever `∀ k, 1 ≤ b k`, the limit `cfReal b` lies in the open unit interval `(0, 1)`. -/
theorem cfReal_mem_Ioo {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) : cfReal b ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨cfReal_pos hb, cfReal_lt_one hb⟩

/-- The `(k + 1)`-st natural partial quotient of `cfReal b` equals `b k` whenever
`∀ k, 1 ≤ b k`. -/
theorem cfPartQuotNat_cfReal_succ {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) (k : ℕ) :
    cfPartQuotNat (cfReal b) (k + 1) = b k := by
  have h01 := cfReal_mem_Ioo hb
  rw [← GenContFract.cfDigit_eq_cfPartQuotNat ⟨h01.1.le, h01.2⟩ k, cfReal_def,
    GenContFract.cfDigit_infEvalInt_zero (cfRealSeq_pos hb) (by omega)]

/-- Whenever `∀ k, 1 ≤ b k`, the continued-fraction limit `cfReal b` is irrational. -/
theorem irrational_cfReal {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) : Irrational (cfReal b) :=
  GenContFract.irrational_infEvalInt 0 (cfRealSeq_pos hb)

end ContinuedFractionRealization

/-! ### Convergent parity theorems for odd and linear partial-quotient sequences -/

section ConvergentParities

private lemma cfPartQuot_zero_eq_zero_of_mem_Ioo {σ : ℝ} (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1) :
    cfPartQuot σ 0 = 0 := by
  rw [cfPartQuot_zero, Int.floor_eq_zero_iff]
  exact ⟨hσ01.1.le, hσ01.2⟩

private lemma cfPartQuot_succ_eq_natCast {σ : ℝ} (hσ : Irrational σ) (k : ℕ) :
    cfPartQuot σ (k + 1) = (cfPartQuotNat σ (k + 1) : ℤ) := by
  rw [cfPartQuotNat_def]
  exact (Int.toNat_of_nonneg (by linarith [one_le_cfPartQuot_succ hσ k])).symm

private lemma convNum_nonneg_of_mem_Ioo {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) : 0 ≤ convNum σ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [cfPartQuot_zero_eq_zero_of_mem_Ioo hσ01]
    · simp [cfPartQuot_zero_eq_zero_of_mem_Ioo hσ01]
    · rw [convNum_add_two]
      have ha := one_le_cfPartQuot_succ hσ (n + 1)
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      nlinarith

private lemma convNum_natAbs_add_two {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (convNum σ (k + 2)).natAbs =
      cfPartQuotNat σ (k + 2) * (convNum σ (k + 1)).natAbs + (convNum σ k).natAbs := by
  have hz0 : ((convNum σ k).natAbs : ℤ) = convNum σ k :=
    Int.natAbs_of_nonneg (convNum_nonneg_of_mem_Ioo hσ hσ01 k)
  have hz1 : ((convNum σ (k + 1)).natAbs : ℤ) = convNum σ (k + 1) :=
    Int.natAbs_of_nonneg (convNum_nonneg_of_mem_Ioo hσ hσ01 (k + 1))
  have hz2 : ((convNum σ (k + 2)).natAbs : ℤ) = convNum σ (k + 2) :=
    Int.natAbs_of_nonneg (convNum_nonneg_of_mem_Ioo hσ hσ01 (k + 2))
  rw [← Int.natCast_inj, Nat.cast_add, Nat.cast_mul, hz0, hz1, hz2, convNum_add_two,
    cfPartQuot_succ_eq_natCast hσ (k + 1)]

private lemma convNum_natAbs_zero_of_mem_Ioo {σ : ℝ} (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1) :
    (convNum σ 0).natAbs = 0 := by
  simp [convNum_zero, cfPartQuot_zero_eq_zero_of_mem_Ioo hσ01]

private lemma convNum_natAbs_one_of_mem_Ioo {σ : ℝ} (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1) :
    (convNum σ 1).natAbs = 1 := by
  simp [convNum_one, cfPartQuot_zero_eq_zero_of_mem_Ioo hσ01]

private lemma mul_add_mod_two_of_odd {a y x : ℕ} (ha : a % 2 = 1) :
    (a * y + x) % 2 = (y + x) % 2 := by
  rw [Nat.add_mod, Nat.mul_mod, ha, one_mul, Nat.mod_mod, ← Nat.add_mod]

private lemma mul_add_mod_two_of_even {a y x : ℕ} (ha : a % 2 = 0) :
    (a * y + x) % 2 = x % 2 := by
  rw [Nat.add_mod, Nat.mul_mod, ha, zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod]

/-- **Odd-parity modulo-`3` periodicity (numerators)**: if `σ ∈ (0, 1)` is irrational and every
partial quotient `a_{k+1} = cfPartQuotNat σ (k + 1)` is odd, then `(convNum σ n).natAbs` is even
if and only if `n % 3 = 0`. -/
theorem even_convNum_natAbs_iff_mod_three {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1) (ha : ∀ k : ℕ, Odd (cfPartQuotNat σ (k + 1))) (n : ℕ) :
    Even (convNum σ n).natAbs ↔ n % 3 = 0 := by
  have hmod : ∀ n : ℕ, (convNum σ n).natAbs % 2 = if n % 3 = 0 then 0 else 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | k
      · rw [convNum_natAbs_zero_of_mem_Ioo hσ01]
        decide
      · rw [convNum_natAbs_one_of_mem_Ioo hσ01]
        decide
      · rw [convNum_natAbs_add_two hσ hσ01 0, convNum_natAbs_one_of_mem_Ioo hσ01,
          convNum_natAbs_zero_of_mem_Ioo hσ01, mul_one, add_zero, Nat.odd_iff.mp (ha 1)]
        decide
      · have h1 := convNum_natAbs_add_two hσ hσ01 (k + 1)
        have h0 := convNum_natAbs_add_two hσ hσ01 k
        have ho1 := Nat.odd_iff.mp (ha (k + 2))
        have ho0 := Nat.odd_iff.mp (ha (k + 1))
        have ihk := ih k (by omega)
        have hk3 : (k + 3) % 3 = k % 3 := by omega
        have heq : (convNum σ (k + 3)).natAbs % 2 = (convNum σ k).natAbs % 2 := by
          rw [h1, h0, mul_add_mod_two_of_odd ho1, Nat.add_mod, mul_add_mod_two_of_odd ho0]
          omega
        rw [heq, ihk, hk3]
  rw [Nat.even_iff, hmod n]
  split_ifs with h <;> simp [h]

/-- **Odd-parity modulo-`3` periodicity (denominators)**: if every partial quotient
`a_{k+1} = cfPartQuotNat σ (k + 1)` is odd, then `convDen σ n` is even if and only if
`n % 3 = 2`. -/
theorem even_convDen_iff_mod_three {σ : ℝ} (ha : ∀ k : ℕ, Odd (cfPartQuotNat σ (k + 1))) (n : ℕ) :
    Even (convDen σ n) ↔ n % 3 = 2 := by
  have hmod : ∀ n : ℕ, convDen σ n % 2 = if n % 3 = 2 then 0 else 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | k
      · simp [convDen_zero]
      · have ho := Nat.odd_iff.mp (ha 0)
        simp [convDen_one, ho]
      · rw [convDen_add_two, convDen_one, convDen_zero]
        have ho0 : cfPartQuotNat σ 1 % 2 = 1 := Nat.odd_iff.mp (ha 0)
        have ho1 := Nat.odd_iff.mp (ha 1)
        have hprod : (cfPartQuotNat σ 2 * cfPartQuotNat σ 1 + 1) % 2 = 0 := by
          rw [mul_add_mod_two_of_odd ho1, Nat.add_mod, ho0]
        simpa using hprod
      · have h1 := convDen_add_two σ (k + 1)
        have h0 := convDen_add_two σ k
        have ho1 := Nat.odd_iff.mp (ha (k + 2))
        have ho0 := Nat.odd_iff.mp (ha (k + 1))
        have ihk := ih k (by omega)
        have hk3 : (k + 3) % 3 = k % 3 := by omega
        have heq : convDen σ (k + 3) % 2 = convDen σ k % 2 := by
          rw [h1, h0, mul_add_mod_two_of_odd ho1, Nat.add_mod, mul_add_mod_two_of_odd ho0]
          omega
        rw [heq, ihk, hk3]
  rw [Nat.even_iff, hmod n]
  split_ifs with h <;> simp [h]

/-- **Odd-parity convergent subsequence**: under the hypotheses of the modulo-`3` parity lemmas,
for every `m ≥ 1`, the index `n_m = 3 * (2 * m - 1) + 1` is even and at least `2`, and both
`(convNum σ n_m).natAbs` and `convDen σ n_m` are odd. -/
theorem odd_conv_subseq_of_forall_odd {σ : ℝ} (hσ : Irrational σ) (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : ∀ k : ℕ, Odd (cfPartQuotNat σ (k + 1))) {m : ℕ} (hm : 1 ≤ m) :
    Even (3 * (2 * m - 1) + 1) ∧ 2 ≤ 3 * (2 * m - 1) + 1 ∧
      Odd (convNum σ (3 * (2 * m - 1) + 1)).natAbs ∧ Odd (convDen σ (3 * (2 * m - 1) + 1)) := by
  have heven : Even (3 * (2 * m - 1) + 1) := by
    rw [Nat.even_iff]
    omega
  have hge : 2 ≤ 3 * (2 * m - 1) + 1 := by omega
  have hmod : (3 * (2 * m - 1) + 1) % 3 = 1 := by omega
  have hnum : Odd (convNum σ (3 * (2 * m - 1) + 1)).natAbs := by
    rw [← Nat.not_even_iff_odd, even_convNum_natAbs_iff_mod_three hσ hσ01 ha, hmod]
    decide
  have hden : Odd (convDen σ (3 * (2 * m - 1) + 1)) := by
    rw [← Nat.not_even_iff_odd, even_convDen_iff_mod_three ha, hmod]
    decide
  exact ⟨heven, hge, hnum, hden⟩

/-- **Section 8 stride-`4` odd parity**: for an irrational `σ ∈ (0, 1)` with linear partial
quotients `cfPartQuotNat σ (k + 1) = k + 2` (`σ = [0; 2, 3, 4, …]`), both
`(convNum σ (4 * m + 2)).natAbs` and `convDen σ (4 * m + 2)` are odd for every `m : ℕ`. -/
theorem odd_conv_four_mul_add_two_of_linear {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1) (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) (m : ℕ) :
    Odd (convNum σ (4 * m + 2)).natAbs ∧ Odd (convDen σ (4 * m + 2)) := by
  have hinv : ∀ k : ℕ,
      (convNum σ (4 * k)).natAbs % 2 = 0 ∧ (convNum σ (4 * k + 1)).natAbs % 2 = 1 ∧
        convDen σ (4 * k) % 2 = 1 ∧ convDen σ (4 * k + 1) % 2 = 0 := by
    intro k
    induction k with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, convNum_natAbs_zero_of_mem_Ioo hσ01,
        convNum_natAbs_one_of_mem_Ioo hσ01, convDen_zero, convDen_one, ha 0]
      decide
    | succ k ih =>
      rcases ih with ⟨hp0, hp1, hq0, hq1⟩
      have hp2 : (convNum σ (4 * k + 2)).natAbs % 2 = 1 := by
        rw [convNum_natAbs_add_two hσ hσ01 (4 * k), ha (4 * k + 1),
          mul_add_mod_two_of_odd (by omega)]
        omega
      have hp3 : (convNum σ (4 * k + 3)).natAbs % 2 = 1 := by
        rw [convNum_natAbs_add_two hσ hσ01 (4 * k + 1), ha (4 * k + 2),
          mul_add_mod_two_of_even (by omega)]
        omega
      have hp4 : (convNum σ (4 * (k + 1))).natAbs % 2 = 0 := by
        rw [show 4 * (k + 1) = 4 * k + 2 + 2 by omega,
          convNum_natAbs_add_two hσ hσ01 (4 * k + 2), show 4 * k + 2 + 1 = 4 * k + 3 by omega,
          ha (4 * k + 3), mul_add_mod_two_of_odd (by omega), Nat.add_mod, hp3, hp2]
      have hp5 : (convNum σ (4 * (k + 1) + 1)).natAbs % 2 = 1 := by
        rw [show 4 * (k + 1) + 1 = 4 * k + 3 + 2 by omega,
          convNum_natAbs_add_two hσ hσ01 (4 * k + 3), ha (4 * k + 4),
          mul_add_mod_two_of_even (by omega)]
        exact hp3
      have hq2 : convDen σ (4 * k + 2) % 2 = 1 := by
        rw [convDen_add_two, ha (4 * k + 1), mul_add_mod_two_of_odd (by omega)]
        omega
      have hq3 : convDen σ (4 * k + 3) % 2 = 0 := by
        rw [convDen_add_two, ha (4 * k + 2), mul_add_mod_two_of_even (by omega)]
        omega
      have hq4 : convDen σ (4 * (k + 1)) % 2 = 1 := by
        rw [show 4 * (k + 1) = 4 * k + 2 + 2 by omega, convDen_add_two,
          show 4 * k + 2 + 1 = 4 * k + 3 by omega, ha (4 * k + 3),
          mul_add_mod_two_of_odd (by omega), Nat.add_mod, hq3, hq2]
      have hq5 : convDen σ (4 * (k + 1) + 1) % 2 = 0 := by
        rw [show 4 * (k + 1) + 1 = 4 * k + 3 + 2 by omega, convDen_add_two, ha (4 * k + 4),
          mul_add_mod_two_of_even (by omega)]
        exact hq3
      exact ⟨hp4, hp5, hq4, hq5⟩
  rcases hinv m with ⟨hp0, hp1, hq0, hq1⟩
  refine ⟨Nat.odd_iff.mpr ?_, Nat.odd_iff.mpr ?_⟩
  · rw [convNum_natAbs_add_two hσ hσ01 (4 * m), ha (4 * m + 1), mul_add_mod_two_of_odd (by omega)]
    omega
  · rw [convDen_add_two, ha (4 * m + 1), mul_add_mod_two_of_odd (by omega)]
    omega

private lemma cfPartQuot_linear_eq {σ : ℝ} (hσ : Irrational σ)
    (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) (k : ℕ) :
    cfPartQuot σ (k + 1) = ((k + 2 : ℕ) : ℤ) := by
  rw [cfPartQuot_succ_eq_natCast hσ k, ha k]

private lemma convNum_linear_step {σ : ℝ} (hσ : Irrational σ)
    (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) (k : ℕ) :
    convNum σ (k + 2) = ((k + 3 : ℕ) : ℤ) * convNum σ (k + 1) + convNum σ k := by
  rw [convNum_add_two, cfPartQuot_linear_eq hσ ha (k + 1)]

private lemma convDen_linear_step {σ : ℝ}
    (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) (k : ℕ) :
    convDen σ (k + 2) = (k + 3) * convDen σ (k + 1) + convDen σ k := by
  rw [convDen_add_two, ha (k + 1)]

/-- Exact numerator `p₂ = 3` for the linear continued fraction `b k = k + 2`. -/
theorem convNum_linear_two {σ : ℝ} (hσ : Irrational σ) (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) : convNum σ 2 = 3 := by
  have hp0 : convNum σ 0 = 0 := by rw [convNum_zero, cfPartQuot_zero_eq_zero_of_mem_Ioo hσ01]
  have hp1 : convNum σ 1 = 1 := by
    rw [convNum_one, cfPartQuot_zero_eq_zero_of_mem_Ioo hσ01]
    norm_num
  rw [convNum_linear_step hσ ha 0, hp0, hp1]
  norm_num

/-- Exact denominator `q₂ = 7` for the linear continued fraction `b k = k + 2`. -/
theorem convDen_linear_two {σ : ℝ} (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) :
    convDen σ 2 = 7 := by
  have hq0 : convDen σ 0 = 1 := convDen_zero σ
  have hq1 : convDen σ 1 = 2 := by rw [convDen_one, ha 0]
  rw [convDen_linear_step ha 0, hq0, hq1]

/-- Exact numerator `p₆ = 3015` for the linear continued fraction `b k = k + 2`. -/
theorem convNum_linear_six {σ : ℝ} (hσ : Irrational σ) (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) : convNum σ 6 = 3015 := by
  have hp1 : convNum σ 1 = 1 := by
    rw [convNum_one, cfPartQuot_zero_eq_zero_of_mem_Ioo hσ01]
    norm_num
  have hp2 := convNum_linear_two hσ hσ01 ha
  have hp3 : convNum σ 3 = 13 := by rw [convNum_linear_step hσ ha 1, hp1, hp2]; norm_num
  have hp4 : convNum σ 4 = 68 := by rw [convNum_linear_step hσ ha 2, hp2, hp3]; norm_num
  have hp5 : convNum σ 5 = 421 := by rw [convNum_linear_step hσ ha 3, hp3, hp4]; norm_num
  rw [convNum_linear_step hσ ha 4, hp4, hp5]
  norm_num

/-- Exact denominator `q₆ = 6961` for the linear continued fraction `b k = k + 2`. -/
theorem convDen_linear_six {σ : ℝ} (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) :
    convDen σ 6 = 6961 := by
  have hq1 : convDen σ 1 = 2 := by rw [convDen_one, ha 0]
  have hq2 := convDen_linear_two ha
  have hq3 : convDen σ 3 = 30 := by rw [convDen_linear_step ha 1, hq1, hq2]
  have hq4 : convDen σ 4 = 157 := by rw [convDen_linear_step ha 2, hq2, hq3]
  have hq5 : convDen σ 5 = 972 := by rw [convDen_linear_step ha 3, hq3, hq4]
  rw [convDen_linear_step ha 4, hq4, hq5]

/-- Exact numerator `p₁₀ = 25121075` for the linear continued fraction `b k = k + 2`. -/
theorem convNum_linear_ten {σ : ℝ} (hσ : Irrational σ) (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) : convNum σ 10 = 25121075 := by
  have hp5 : convNum σ 5 = 421 := by
    have hp1 : convNum σ 1 = 1 := by
      rw [convNum_one, cfPartQuot_zero_eq_zero_of_mem_Ioo hσ01]
      norm_num
    have hp2 := convNum_linear_two hσ hσ01 ha
    have hp3 : convNum σ 3 = 13 := by rw [convNum_linear_step hσ ha 1, hp1, hp2]; norm_num
    have hp4 : convNum σ 4 = 68 := by rw [convNum_linear_step hσ ha 2, hp2, hp3]; norm_num
    rw [convNum_linear_step hσ ha 3, hp3, hp4]; norm_num
  have hp6 := convNum_linear_six hσ hσ01 ha
  have hp7 : convNum σ 7 = 24541 := by rw [convNum_linear_step hσ ha 5, hp5, hp6]; norm_num
  have hp8 : convNum σ 8 = 223884 := by rw [convNum_linear_step hσ ha 6, hp6, hp7]; norm_num
  have hp9 : convNum σ 9 = 2263381 := by rw [convNum_linear_step hσ ha 7, hp7, hp8]; norm_num
  rw [convNum_linear_step hσ ha 8, hp8, hp9]
  norm_num

/-- Exact denominator `q₁₀ = 57999271` for the linear continued fraction `b k = k + 2`. -/
theorem convDen_linear_ten {σ : ℝ} (ha : ∀ k : ℕ, cfPartQuotNat σ (k + 1) = k + 2) :
    convDen σ 10 = 57999271 := by
  have hq5 : convDen σ 5 = 972 := by
    have hq1 : convDen σ 1 = 2 := by rw [convDen_one, ha 0]
    have hq2 := convDen_linear_two ha
    have hq3 : convDen σ 3 = 30 := by rw [convDen_linear_step ha 1, hq1, hq2]
    have hq4 : convDen σ 4 = 157 := by rw [convDen_linear_step ha 2, hq2, hq3]
    rw [convDen_linear_step ha 3, hq3, hq4]
  have hq6 := convDen_linear_six ha
  have hq7 : convDen σ 7 = 56660 := by rw [convDen_linear_step ha 5, hq5, hq6]
  have hq8 : convDen σ 8 = 516901 := by rw [convDen_linear_step ha 6, hq6, hq7]
  have hq9 : convDen σ 9 = 5225670 := by rw [convDen_linear_step ha 7, hq7, hq8]
  rw [convDen_linear_step ha 8, hq8, hq9]

/-- Explicit Section 8 continued-fraction parameter `σ = [0; 2, 3, 4, …]`. -/
noncomputable def sigmaFixed : ℝ :=
  cfReal (fun k ↦ k + 2)

/-- Definitional formula for `sigmaFixed`. -/
theorem sigmaFixed_def : sigmaFixed = cfReal (fun k ↦ k + 2) :=
  rfl

/-- `sigmaFixed` is irrational. -/
theorem irrational_sigmaFixed : Irrational sigmaFixed :=
  irrational_cfReal fun k ↦ by omega

/-- `sigmaFixed` lies in `(0, 1)`. -/
theorem sigmaFixed_mem_Ioo : sigmaFixed ∈ Set.Ioo (0 : ℝ) 1 :=
  cfReal_mem_Ioo fun k ↦ by omega

/-- The `(k + 1)`-st natural partial quotient of `sigmaFixed` is `k + 2`. -/
theorem cfPartQuotNat_sigmaFixed_succ (k : ℕ) : cfPartQuotNat sigmaFixed (k + 1) = k + 2 :=
  cfPartQuotNat_cfReal_succ (fun j ↦ by omega) k

end ConvergentParities

/-! ### Full Lebesgue measure of `omegaSet` -/

section FullMeasureInitialConditions

/-- Set `Ω` of initial conditions `x₀ ∈ [0, 1)` for which there exists `Q ≥ 1` such that
`{x₀ * q_seq m} < 1 - 1 / Q` holds for infinitely many `m : ℕ`. -/
noncomputable def omegaSet (q_seq : ℕ → ℕ) : Set ℝ :=
  ⋃ Q ≥ (1 : ℕ), {x₀ ∈ Set.Ico (0 : ℝ) 1 |
    ∃ᶠ m in Filter.atTop, Int.fract (x₀ * (q_seq m : ℝ)) < 1 - 1 / (Q : ℝ)}

/-- Definitional formula for `omegaSet q_seq`. -/
theorem omegaSet_def (q_seq : ℕ → ℕ) :
    omegaSet q_seq =
      ⋃ Q ≥ (1 : ℕ), {x₀ ∈ Set.Ico (0 : ℝ) 1 |
        ∃ᶠ m in Filter.atTop, Int.fract (x₀ * (q_seq m : ℝ)) < 1 - 1 / (Q : ℝ)} :=
  rfl

/-- Membership characterization for `omegaSet q_seq`. -/
@[simp, grind =]
theorem mem_omegaSet_iff {q_seq : ℕ → ℕ} {x₀ : ℝ} :
    x₀ ∈ omegaSet q_seq ↔
      x₀ ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ Q : ℕ, 1 ≤ Q ∧
        ∃ᶠ m in Filter.atTop, Int.fract (x₀ * (q_seq m : ℝ)) < 1 - 1 / (Q : ℝ) := by
  simp only [omegaSet_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨Q, hQ, hx, hfreq⟩ ↦ ⟨hx, Q, hQ, hfreq⟩, fun ⟨hx, Q, hQ, hfreq⟩ ↦ ⟨Q, hQ, hx, hfreq⟩⟩

/-- `omegaSet q_seq` is contained in `[0, 1)`. -/
theorem omegaSet_subset_Ico (q_seq : ℕ → ℕ) : omegaSet q_seq ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx ↦
  (mem_omegaSet_iff.mp hx).1

/-- The origin `0` always belongs to `omegaSet q_seq` (witnessed by `Q = 2`). -/
theorem zero_mem_omegaSet (q_seq : ℕ → ℕ) : (0 : ℝ) ∈ omegaSet q_seq := by
  refine mem_omegaSet_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, 2, by omega, ?_⟩
  refine Eventually.frequently (Eventually.of_forall fun m ↦ ?_)
  norm_num

/-- For every sequence `q_seq : ℕ → ℕ`, the set `omegaSet q_seq` is Borel measurable in `ℝ`. -/
theorem measurableSet_omegaSet (q_seq : ℕ → ℕ) : MeasurableSet (omegaSet q_seq) := by
  rw [omegaSet_def]
  refine MeasurableSet.iUnion fun Q ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have heq :
      {x₀ ∈ Set.Ico (0 : ℝ) 1 |
        ∃ᶠ m in Filter.atTop, Int.fract (x₀ * (q_seq m : ℝ)) < 1 - 1 / (Q : ℝ)} =
        Set.Ico (0 : ℝ) 1 ∩
          ⋂ N : ℕ, ⋃ m : ℕ, ⋃ (_ : N ≤ m),
            (fun x₀ : ℝ ↦ Int.fract (x₀ * (q_seq m : ℝ))) ⁻¹' Set.Iio (1 - 1 / (Q : ℝ)) := by
    ext x₀
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_Iio, exists_prop, Filter.frequently_atTop]
  rw [heq]
  refine measurableSet_Ico.inter (MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.iUnion fun _ ↦ ?_)
  exact (measurable_fract.comp (measurable_id.mul_const (q_seq m : ℝ))) measurableSet_Iio

/-- Additive subgroup of `UnitAddCircle` consisting of points `z` satisfying `q_seq m • z → 0`
as `m → ∞`. -/
def zeroLimitAddSubgroup (q_seq : ℕ → ℕ) : AddSubgroup UnitAddCircle where
  carrier := {z : UnitAddCircle | Filter.Tendsto (fun m ↦ q_seq m • z) Filter.atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simpa only [Set.mem_ofPred_eq, smul_add, add_zero] using hx.add hy
  neg_mem' {x} hx := by
    simpa only [Set.mem_ofPred_eq, smul_neg, neg_zero] using hx.neg

/-- Membership characterization for `zeroLimitAddSubgroup q_seq`. -/
@[simp, grind =]
theorem mem_zeroLimitAddSubgroup_iff {q_seq : ℕ → ℕ} {z : UnitAddCircle} :
    z ∈ zeroLimitAddSubgroup q_seq ↔
      Filter.Tendsto (fun m ↦ q_seq m • z) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- For every sequence `q_seq : ℕ → ℕ`, the subgroup `zeroLimitAddSubgroup q_seq` is Borel
measurable in `UnitAddCircle`. -/
theorem measurableSet_zeroLimitAddSubgroup (q_seq : ℕ → ℕ) :
    MeasurableSet (zeroLimitAddSubgroup q_seq : Set UnitAddCircle) := by
  have heq :
      (zeroLimitAddSubgroup q_seq : Set UnitAddCircle) =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m),
          (fun z : UnitAddCircle ↦ q_seq m • z) ⁻¹'
            Metric.ball (0 : UnitAddCircle) (1 / ((k : ℝ) + 1)) := by
    ext z
    simp only [SetLike.mem_coe, mem_zeroLimitAddSubgroup_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [Metric.tendsto_atTop]
    refine ⟨fun h k ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun m hm ↦ by simpa [dist_zero_right] using hN m hm⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun m hm ↦ by simpa [dist_zero_right] using (hN m hm).trans hk⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (continuous_const_smul (q_seq m)).measurable Metric.isOpen_ball.measurableSet

/-- When every `q_seq m` is odd, the half-period point `(1 / 2 : UnitAddCircle)` does not belong to
`zeroLimitAddSubgroup q_seq`. -/
theorem half_notMem_zeroLimitAddSubgroup_of_forall_odd {q_seq : ℕ → ℕ}
    (hq : ∀ m, Odd (q_seq m)) :
    ((1 / 2 : ℝ) : UnitAddCircle) ∉ zeroLimitAddSubgroup q_seq := by
  rw [mem_zeroLimitAddSubgroup_iff]
  have hconst :
      (fun m ↦ q_seq m • ((1 / 2 : ℝ) : UnitAddCircle)) =
        fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle) := by
    funext m
    obtain ⟨k, hk⟩ := hq m
    rw [hk, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    have hreal : ((2 * k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) + ((k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hreal, UnitAddCircle.coe_add_int]
  rw [hconst, tendsto_const_nhds_iff]
  intro h0
  have hnorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (1 : ℝ)
  have hzero : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 0 := by rw [h0, norm_zero]
  linarith

/-- When every `q_seq m` is odd, `zeroLimitAddSubgroup q_seq` is a proper subgroup of
`UnitAddCircle`. -/
theorem zeroLimitAddSubgroup_ne_top_of_forall_odd {q_seq : ℕ → ℕ} (hq : ∀ m, Odd (q_seq m)) :
    zeroLimitAddSubgroup q_seq ≠ ⊤ := fun htop ↦
  half_notMem_zeroLimitAddSubgroup_of_forall_odd hq (htop.symm ▸ trivial)

private lemma norm_coe_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le t 0

/-- Inclusion (Eq. (27)): every point in `[0, 1) \ omegaSet q_seq` projects into
`zeroLimitAddSubgroup q_seq`. -/
theorem Ico_sdiff_omegaSet_subset_preimage_zeroLimitAddSubgroup (q_seq : ℕ → ℕ) :
    Set.Ico (0 : ℝ) 1 \ omegaSet q_seq ⊆
      ((↑) : ℝ → UnitAddCircle) ⁻¹' (zeroLimitAddSubgroup q_seq : Set UnitAddCircle) := by
  intro x₀ ⟨hx0, hxnot⟩
  rw [Set.mem_preimage, SetLike.mem_coe, mem_zeroLimitAddSubgroup_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  have hnot_freq :
      ¬ ∃ᶠ m in Filter.atTop, Int.fract (x₀ * (q_seq m : ℝ)) < 1 - 1 / ((K + 1 : ℕ) : ℝ) :=
    fun hf ↦ hxnot (mem_omegaSet_iff.mpr ⟨hx0, K + 1, by omega, hf⟩)
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot_freq
  obtain ⟨N, hN⟩ := hnot_freq
  refine ⟨N, fun m hm ↦ ?_⟩
  have hle : 1 - 1 / ((K + 1 : ℕ) : ℝ) ≤ Int.fract (x₀ * (q_seq m : ℝ)) := not_lt.mp (hN m hm)
  have hlt1 : Int.fract (x₀ * (q_seq m : ℝ)) < 1 := Int.fract_lt_one _
  have hcoe :
      q_seq m • (x₀ : UnitAddCircle) =
        ((Int.fract (x₀ * (q_seq m : ℝ)) - 1 : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_comm (q_seq m : ℝ) x₀]
    have hshift :
        Int.fract (x₀ * (q_seq m : ℝ)) - 1 =
          x₀ * (q_seq m : ℝ) + ((-⌊x₀ * (q_seq m : ℝ)⌋ - 1 : ℤ) : ℝ) := by
      rw [Int.fract]
      push_cast
      ring
    rw [hshift, UnitAddCircle.coe_add_int]
  have habs :
      |Int.fract (x₀ * (q_seq m : ℝ)) - 1| ≤ 1 / ((K + 1 : ℕ) : ℝ) := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  rw [dist_zero_right, hcoe]
  calc
    ‖((Int.fract (x₀ * (q_seq m : ℝ)) - 1 : ℝ) : UnitAddCircle)‖
      ≤ |Int.fract (x₀ * (q_seq m : ℝ)) - 1| := norm_coe_le_abs _
    _ ≤ 1 / ((K + 1 : ℕ) : ℝ) := habs
    _ < ε := by simpa [Nat.cast_add, Nat.cast_one] using hK

/-- **Full-measure complement nullity**: if every `q_seq m` is odd, then `[0, 1) \ omegaSet q_seq`
has Lebesgue measure `0`. -/
theorem volume_Ico_sdiff_omegaSet_eq_zero {q_seq : ℕ → ℕ} (hq : ∀ m, Odd (q_seq m)) :
    MeasureTheory.volume (Set.Ico (0 : ℝ) 1 \ omegaSet q_seq) = 0 := by
  have hG0 :
      MeasureTheory.volume (zeroLimitAddSubgroup q_seq : Set UnitAddCircle) = 0 := by
    by_contra hne
    have htop :=
      MeasureTheory.addSubgroup_eq_top_of_nullMeasurableSet_addHaar_pos
        (MeasureTheory.volume : Measure UnitAddCircle)
        (zeroLimitAddSubgroup q_seq)
        (measurableSet_zeroLimitAddSubgroup q_seq).nullMeasurableSet
        (pos_iff_ne_zero.mpr hne)
    exact zeroLimitAddSubgroup_ne_top_of_forall_odd hq htop
  exact measure_mono_null (Ico_sdiff_omegaSet_subset_preimage_zeroLimitAddSubgroup q_seq)
    (UnitAddCircle.volume_preimage_coe_eq_zero hG0)

/-- **Remark 7.2**: if every `q_seq m` is odd, then `omegaSet q_seq` has full
Lebesgue measure `1`. -/
theorem volume_omegaSet_eq_one {q_seq : ℕ → ℕ} (hq : ∀ m, Odd (q_seq m)) :
    MeasureTheory.volume (omegaSet q_seq) = 1 := by
  have hIco : MeasureTheory.volume (Set.Ico (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Ico]
  refine le_antisymm ?_ ?_
  · calc
      MeasureTheory.volume (omegaSet q_seq)
        ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) := measure_mono (omegaSet_subset_Ico q_seq)
      _ = 1 := hIco
  · have hcov : Set.Ico (0 : ℝ) 1 ⊆ omegaSet q_seq ∪ (Set.Ico (0 : ℝ) 1 \ omegaSet q_seq) :=
      fun x hx ↦ by
        by_cases h : x ∈ omegaSet q_seq
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
    calc
      (1 : ℝ≥0∞) = MeasureTheory.volume (Set.Ico (0 : ℝ) 1) := hIco.symm
      _ ≤ MeasureTheory.volume (omegaSet q_seq ∪ (Set.Ico (0 : ℝ) 1 \ omegaSet q_seq)) :=
        measure_mono hcov
      _ ≤ MeasureTheory.volume (omegaSet q_seq) +
          MeasureTheory.volume (Set.Ico (0 : ℝ) 1 \ omegaSet q_seq) := measure_union_le _ _
      _ = MeasureTheory.volume (omegaSet q_seq) := by
        rw [volume_Ico_sdiff_omegaSet_eq_zero hq, add_zero]

/-- Non-vacuity witness for Section 8: `sigmaFixed` satisfies the stride-`4` odd convergent
parity condition along `n_m = 4 * m + 2`. -/
theorem odd_conv_four_mul_add_two_sigmaFixed (m : ℕ) :
    Odd (convNum sigmaFixed (4 * m + 2)).natAbs ∧ Odd (convDen sigmaFixed (4 * m + 2)) :=
  odd_conv_four_mul_add_two_of_linear irrational_sigmaFixed sigmaFixed_mem_Ioo
    cfPartQuotNat_sigmaFixed_succ m

/-- Non-vacuity witness combining Section 8 and Remark 7.2: the `omegaSet`
associated with the odd subsequence `m ↦ convDen sigmaFixed (4 * m + 2)` has Lebesgue
measure `1`. -/
theorem volume_omegaSet_sigmaFixed_eq_one :
    MeasureTheory.volume (omegaSet fun m ↦ convDen sigmaFixed (4 * m + 2)) = 1 :=
  volume_omegaSet_eq_one fun m ↦ (odd_conv_four_mul_add_two_sigmaFixed m).2

end FullMeasureInitialConditions

end Papers.arxiv_2011_09467
