module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Li, Ian McInerney, James J. Davis,
   George A. Constantinides, "Digit Stability Inference for Iterative Methods Using Redundant
   Number Representation", arXiv:2006.09427 (v1), https://arxiv.org/abs/2006.09427, DOI:
   https://doi.org/10.1109/TC.2020.3003529. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2006_09427.StationaryResidue

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Digit Stability Inference and Matrix Conditioning Analysis

This module formalizes the core digit stability definitions, existence lemma, main inference
theorem, hardware linear update formula, and matrix-conditioning analysis of `arXiv:2006.09427v1`
(Sections 4, 5, and 6.1):
1. **Definition 1**: `IsScalarDigitStable` and `IsVecDigitStable`, formalizing permanent stability
   of the `D` most-significant digits across all iterations `k > kHat`.
2. **Lemma 3**:
   - Interval disjointness under single-digit perturbation (`disjoint_shifted_residue_interval`,
     Equation (9)).
   - Sharp consistency theorem (`consistent_exact_of_norm_residue_lt_of_len_le`): when
     `‖s^{(kHat)}‖ < r ^ (-D)` (Equation (7)) and `wHat j` has precision `LHat j ≤ D`, `x^*_j` is
     strictly consistent with the `D - 1` MSDs of `wHat j`.
   - Frozen-prefix stability realization (`exists_stable_frozen_approximants`): when
     `‖s^{(kHat)}‖ < (1 / 2) * r ^ (-D)` and `LHat j ≤ D`, freezing the `D - 1` MSDs of `wHat j`
     yields permanently stable approximants (`IsVecDigitStable w kHat (D - 1)`) for every
     `‖G‖ < 1`.
3. **Theorem 1 and Equation (10)**:
   - Certified stable MSD count `stableDigitCount r gNorm D kHat k` and its equivalent linear
     hardware recurrence `linearStableDigitCount r alpha beta D kHat k` (Equation (10)).
   - Exponential residue bound `norm_residue_lt_rpow_neg_exponent` and main stability inference
     theorems (`stableDigits_consistency_inference`, `stableDigits_frozen_elision_inference`).
4. **Conditioning and E-method Comparison (Sections 4 and 6.1, Table I)**:
   - Break-even threshold `‖G‖ = 1 / (2 * r + 1)` certifying `D` stable MSDs at `k = kHat`.
   - Exact unit growth rate at `‖G‖ = 1 / r` (double the E-method threshold `1 / (2 * r)`),
     super-unit growth for `0 < ‖G‖ < 1 / r`, and unbounded linear growth of certified MSDs for
     every `0 < ‖G‖ < 1`.

## Main declarations

- `Papers.arxiv_2006_09427.IsScalarDigitStable`,
  `Papers.arxiv_2006_09427.IsVecDigitStable`.
- `Papers.arxiv_2006_09427.disjoint_shifted_residue_interval`,
  `Papers.arxiv_2006_09427.consistent_exact_of_norm_residue_lt_of_len_le`,
  `Papers.arxiv_2006_09427.exists_stable_frozen_approximants`.
- `Papers.arxiv_2006_09427.stableDigitShift`,
  `Papers.arxiv_2006_09427.stableDigitCount`,
  `Papers.arxiv_2006_09427.linearStableDigitCount`,
  `Papers.arxiv_2006_09427.stableDigitCount_eq_linearStableDigitCount`.
- `Papers.arxiv_2006_09427.norm_residue_lt_rpow_neg_exponent`,
  `Papers.arxiv_2006_09427.stableDigits_consistency_inference`,
  `Papers.arxiv_2006_09427.stableDigits_frozen_elision_inference`.
- `Papers.arxiv_2006_09427.stableDigitCount_at_kHat_eq_of_eq_inv`,
  `Papers.arxiv_2006_09427.stableDigitCount_succ_of_eq_inv`,
  `Papers.arxiv_2006_09427.tendsto_stableDigitCount_atTop`.

## Source correspondence

- `main.tex` (`arXiv:2006.09427v1`):
  - Section 4, Definition 1: `IsScalarDigitStable`, `IsVecDigitStable`.
  - Section 4, Lemma 3 (Equations (7)–(9)):
    `disjoint_shifted_residue_interval`, `consistent_exact_of_norm_residue_lt_of_len_le`,
    `exists_stable_frozen_approximants`.
  - Section 4, Theorem 1: `stableDigitCount`, `norm_residue_lt_rpow_neg_exponent`,
    `stableDigits_consistency_inference`, `stableDigits_frozen_elision_inference`.
  - Section 5, Equation (10) (`ψ^{(k)} = D + ⌊α - (k - kHat + 1) β⌋ - 1`):
    `linearStableDigitCount`, `stableDigitCount_eq_linearStableDigitCount`.
  - Section 4 (line 581) and Section 6.1 (Table I):
    `stableDigitCount_at_kHat_eq_of_eq_inv`, `stableDigitCount_succ_of_eq_inv`,
    `tendsto_stableDigitCount_atTop`.

## Formalization notes

- Lemma 3 and Theorem 1 state that `‖s^{(kHat)}‖ < r ^ (-D)` implies `x_j^*` is consistent with
  the `D - 1` MSDs of `x_j^{(k)}` and that those MSDs are stable across `k > kHat`. When
  `x_j^{(kHat)}` has word length `L > D` or re-encodes the same real value using overlapping
  redundant digit representations, both claims can fail (explicit counterexamples are in
  `JacobiBenchmark.lean`; see `README.md`, `## Formalization Notes`). Under `L ≤ D` for
  consistency (`consistent_exact_of_norm_residue_lt_of_len_le`), `L ≤ D` with
  `‖s^{(kHat)}‖ < (1 / 2) * r ^ (-D)` for frozen stability in Lemma 3
  (`exists_stable_frozen_approximants`), or `L_k ≤ ψ^{(k)}` under
  `‖s^{(k)}‖ < r ^ (-(ψ^{(k)} + 1))` in Theorem 1 (`stableDigits_frozen_elision_inference`), online
  MSD freezing guarantees permanently stable certified MSDs.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2006_09427

/-! ### Definition 1: Digit Stability -/

section DigitStabilityDef

/-- **Definition 1 (scalar)**: the `D` most-significant digits of a
scalar approximant sequence `w` at iteration `kHat` are stable iff `(w k).msd i = (w kHat).msd i`
for all `k > kHat` and all `i ∈ {1, ..., D}`. -/
def IsScalarDigitStable {r : ℕ} {L : ℕ → ℕ} (w : ∀ k, SignedDigitWord r (L k))
    (kHat D : ℕ) : Prop :=
  ∀ k > kHat, ∀ i ∈ Finset.Icc 1 D, (w k).msd i = (w kHat).msd i

/-- Definitional unfolding of `IsScalarDigitStable`. -/
theorem isScalarDigitStable_def {r : ℕ} {L : ℕ → ℕ} (w : ∀ k, SignedDigitWord r (L k))
    (kHat D : ℕ) :
    IsScalarDigitStable w kHat D =
      (∀ k > kHat, ∀ i ∈ Finset.Icc 1 D, (w k).msd i = (w kHat).msd i) := rfl

/-- Monotonicity of `IsScalarDigitStable` in the digit count `D`. -/
theorem IsScalarDigitStable.mono {r : ℕ} {L : ℕ → ℕ} {w : ∀ k, SignedDigitWord r (L k)}
    {kHat D₁ D₂ : ℕ} (h : IsScalarDigitStable w kHat D₂) (hD : D₁ ≤ D₂) :
    IsScalarDigitStable w kHat D₁ := fun k hk i hi ↦
  h k hk i (Finset.Icc_subset_Icc_right hD hi)

/-- **Definition 1 (vector)**: the `D` MSDs of a vector approximant
sequence `w` are stable from `kHat` onward iff every coordinate `j : I` has `D` stable MSDs. -/
def IsVecDigitStable {I : Type*} {r : ℕ} {L : ℕ → I → ℕ}
    (w : ∀ k (j : I), SignedDigitWord r (L k j)) (kHat D : ℕ) : Prop :=
  ∀ j : I, IsScalarDigitStable (fun k ↦ w k j) kHat D

/-- Definitional unfolding of `IsVecDigitStable`. -/
theorem isVecDigitStable_def {I : Type*} {r : ℕ} {L : ℕ → I → ℕ}
    (w : ∀ k (j : I), SignedDigitWord r (L k j)) (kHat D : ℕ) :
    IsVecDigitStable w kHat D = (∀ j : I, IsScalarDigitStable (fun k ↦ w k j) kHat D) := rfl

/-- Monotonicity of `IsVecDigitStable` in the digit count `D`. -/
theorem IsVecDigitStable.mono {I : Type*} {r : ℕ} {L : ℕ → I → ℕ}
    {w : ∀ k (j : I), SignedDigitWord r (L k j)} {kHat D₁ D₂ : ℕ}
    (h : IsVecDigitStable w kHat D₂) (hD : D₁ ≤ D₂) :
    IsVecDigitStable w kHat D₁ := fun j ↦ (h j).mono hD

end DigitStabilityDef

/-! ### Lemma 3: Interval Disjointness, Consistency, and Frozen-Prefix Stability -/

section ConstantExistence

/-- Helper bound on the `(D - 1)`-digit tail of a word `w` of length `L ≤ D`:
`|w.val - w.prefixVal (D - 1)| ≤ r ^ (-(D - 1)) - r ^ (-D)`. -/
private lemma abs_val_sub_prefixVal_pred_le {r L D : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    (hLD : L ≤ D) (w : SignedDigitWord r L) :
    |w.val - w.prefixVal (D - 1)| ≤
      (r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) - (r : ℝ) ^ (-(D : ℤ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  by_cases hLj : L ≤ D - 1
  · have hzero : w.val - w.prefixVal (D - 1) = 0 := by
      rw [SignedDigitWord.val_def, SignedDigitWord.prefixVal_def]
      have hIcc : Finset.Icc 1 (D - 1) = Finset.Icc 1 L ∪ Finset.Icc (L + 1) (D - 1) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) (D - 1)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
      rw [hIcc, Finset.sum_union hdisj]
      have hrest : ∑ i ∈ Finset.Icc (L + 1) (D - 1),
          (w.msd i : ℝ) * (r : ℝ) ^ (-(i : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_Icc] at hi
        rw [w.msd_of_gt (by omega)]
        simp
      linarith
    rw [hzero, abs_zero]
    have hstep : (r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) = (r : ℝ) * (r : ℝ) ^ (-(D : ℤ)) := by
      have hD_eq : -((D - 1 : ℕ) : ℤ) = 1 + -(D : ℤ) := by omega
      rw [hD_eq, zpow_add₀ hr_pos.ne', zpow_one]
    have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hrpowD_pos : (0 : ℝ) < (r : ℝ) ^ (-(D : ℤ)) := zpow_pos hr_pos _
    nlinarith
  · have hLeq : L = D := by omega
    have h1 := w.abs_val_sub_prefixVal_le hr (by omega : D - 1 ≤ L)
    simpa [hLeq] using h1

/-- **Equation (9) interval disjointness**: for `r ≥ 2`, `0 ≤ gNorm < 1`, and `k ≥ kHat`, the
open interval `I = (x - gNorm ^ (k - kHat) * r ^ (-D), x + gNorm ^ (k - kHat) * r ^ (-D))` is
disjoint from its translate `I' = I ± r ^ (-(D - 1))` because
`min I' - max I = (r - 2 * gNorm ^ (k - kHat)) * r ^ (-D) > 0`. -/
theorem disjoint_shifted_residue_interval {r D kHat k : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    {gNorm : ℝ} (hg0 : 0 ≤ gNorm) (hg1 : gNorm < 1) (x : ℝ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Disjoint
      (Set.Ioo (x - gNorm ^ (k - kHat) * (r : ℝ) ^ (-(D : ℤ)))
        (x + gNorm ^ (k - kHat) * (r : ℝ) ^ (-(D : ℤ))))
      (Set.Ioo (x + sgn * (r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) -
          gNorm ^ (k - kHat) * (r : ℝ) ^ (-(D : ℤ)))
        (x + sgn * (r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) +
          gNorm ^ (k - kHat) * (r : ℝ) ^ (-(D : ℤ)))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by norm_cast
  have hpow_le : gNorm ^ (k - kHat) ≤ 1 := pow_le_one₀ hg0 hg1.le
  have hrpow_pos : (0 : ℝ) < (r : ℝ) ^ (-(D : ℤ)) := zpow_pos hr_pos _
  have hstep : (r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) = (r : ℝ) * (r : ℝ) ^ (-(D : ℤ)) := by
    have hD_eq : -((D - 1 : ℕ) : ℤ) = 1 + -(D : ℤ) := by omega
    rw [hD_eq, zpow_add₀ hr_pos.ne', zpow_one]
  have h2_le_r :
      2 * gNorm ^ (k - kHat) * (r : ℝ) ^ (-(D : ℤ)) ≤ (r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) := by
    rw [hstep]
    have h2pow : 2 * gNorm ^ (k - kHat) ≤ (r : ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_right h2pow hrpow_pos.le
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [Set.mem_Ioo] at hy1 hy2
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
  · linarith
  · linarith

private lemma msd_cast {r L₁ L₂ : ℕ} (h : L₁ = L₂) (w : SignedDigitWord r L₁) (i : ℕ) :
    (h ▸ w).msd i = w.msd i := by
  subst h
  rfl

/-- **Lemma 3 (consistency under precision `L ≤ D`)**: if
`‖xHat - xStar‖ < r ^ (-D)` and each coordinate `j` of `xHat` is represented by a radix-`r`
signed-digit word `wHat j` of length `L j ≤ D`, then `xStar j` is consistent with the `D - 1`
MSDs of `wHat j` for every `j : I`. -/
theorem consistent_exact_of_norm_residue_lt_of_len_le {I : Type*} [Fintype I]
    {r D : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) {L : I → ℕ} (hLD : ∀ j, L j ≤ D)
    (wHat : ∀ j, SignedDigitWord r (L j)) {xHat xStar : I → ℝ}
    (hxHat : ∀ j, xHat j = (wHat j).val)
    (hres : ‖xHat - xStar‖ < (r : ℝ) ^ (-(D : ℤ))) (j : I) :
    IsDigitConsistent r ((wHat j).prefixVal (D - 1)) (xStar j) (D - 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrpowD_pos : (0 : ℝ) < (r : ℝ) ^ (-(D : ℤ)) := zpow_pos hr_pos _
  rw [isDigitConsistent_iff]
  have hcoord : |xHat j - xStar j| < (r : ℝ) ^ (-(D : ℤ)) := by
    have hpi := (pi_norm_lt_iff hrpowD_pos).mp hres j
    simpa [Real.norm_eq_abs] using hpi
  have htail := abs_val_sub_prefixVal_pred_le hr hD (hLD j) (wHat j)
  calc
    |xStar j - (wHat j).prefixVal (D - 1)|
      = |(xStar j - xHat j) + ((wHat j).val - (wHat j).prefixVal (D - 1))| := by
          rw [hxHat j]; ring_nf
    _ ≤ |xStar j - xHat j| + |(wHat j).val - (wHat j).prefixVal (D - 1)| := abs_add_le _ _
    _ = |xHat j - xStar j| + |(wHat j).val - (wHat j).prefixVal (D - 1)| := by
          rw [abs_sub_comm]
    _ < (r : ℝ) ^ (-(D : ℤ)) +
          ((r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) - (r : ℝ) ^ (-(D : ℤ))) :=
          add_lt_add_of_lt_of_le hcoord htail
    _ = (r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) := by ring

/-- **Lemma 3 (frozen-prefix stability realization)**: if
`‖s^{(kHat)}‖ < (1 / 2) * r ^ (-D)`, `‖G‖ < 1`, and `LHat j ≤ D`, then both `x^*_j` and every
subsequent stationary iterate `x^{(k)}_j` (`k > kHat`) lie strictly inside the `(D - 1)`-MSD
consistency interval of `wHat j`, so freezing those `D - 1` MSDs yields permanently stable
approximants (`IsVecDigitStable w kHat (D - 1)`) of arbitrary target precision `L k j ≥ D - 1`. -/
theorem exists_stable_frozen_approximants {I : Type*} [Fintype I] [DecidableEq I]
    {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N)
    (hG : ‖Matrix.splittingIterMatrix M N‖ < 1)
    {r D kHat : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    {LHat : I → ℕ} (hLD : ∀ j, LHat j ≤ D) (wHat : ∀ j, SignedDigitWord r (LHat j))
    (b : I → ℝ) (x : ℕ → I → ℝ)
    (hx : ∀ k, x (k + 1) = Matrix.splittingStep M N b (x k))
    (hxHat : ∀ j, x kHat j = (wHat j).val)
    (hres : ‖x kHat - A⁻¹ *ᵥ b‖ < (1 / 2) * (r : ℝ) ^ (-(D : ℤ)))
    (L : ℕ → I → ℕ) (hL_kHat : ∀ j, L kHat j = LHat j)
    (hL_ge : ∀ k > kHat, ∀ j, D - 1 ≤ L k j) :
    ∃ w : ∀ k (j : I), SignedDigitWord r (L k j),
      (∀ j, w kHat j = (hL_kHat j).symm ▸ wHat j) ∧
      IsVecDigitStable w kHat (D - 1) ∧
      (∀ k > kHat, ∀ j, IsDigitConsistent r ((w k j).val) (x k j) (L k j)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hhalf_pos : (0 : ℝ) < (1 / 2) * (r : ℝ) ^ (-(D : ℤ)) := by positivity
  let xStar := A⁻¹ *ᵥ b
  let p : ∀ j, SignedDigitWord r (D - 1) := fun j ↦ {
    digit := fun idx ↦ (wHat j).msd (idx.1 + 1)
    digit_mem := fun idx ↦ (wHat j).msd_mem (by omega : 1 ≤ r) (idx.1 + 1)
  }
  have hp_val : ∀ j, (p j).val = (wHat j).prefixVal (D - 1) := fun j ↦ by
    rw [SignedDigitWord.val_def, SignedDigitWord.prefixVal_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    rw [SignedDigitWord.msd_of_mem (p j) hi.1 hi.2]
    have hi1 : i - 1 + 1 = i := by omega
    change (wHat j).msd (i - 1 + 1) * (r : ℝ) ^ (-(i : ℤ)) = (wHat j).msd i * (r : ℝ) ^ (-(i : ℤ))
    rw [hi1]
  have hp_msd : ∀ j, ∀ i ∈ Finset.Icc 1 (D - 1), (p j).msd i = (wHat j).msd i := fun j i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    rw [SignedDigitWord.msd_of_mem (p j) hi.1 hi.2]
    have hi1 : i - 1 + 1 = i := by omega
    change (wHat j).msd (i - 1 + 1) = (wHat j).msd i
    rw [hi1]
  have hcons_k : ∀ k > kHat, ∀ j, IsDigitConsistent r (p j).val (x k j) (D - 1) := by
    intro k hk j
    rw [hp_val j, isDigitConsistent_iff]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
    have hnorm_m : ‖x (kHat + (m + 1)) - xStar‖ ≤
        ‖Matrix.splittingIterMatrix M N‖ ^ (m + 1) * ‖x kHat - xStar‖ :=
      norm_residue_add_le_pow_mul hsplit hG b x hx kHat (m + 1)
    have hpow_le : ‖Matrix.splittingIterMatrix M N‖ ^ (m + 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hG.le
    have hres_m : ‖x (kHat + (m + 1)) - xStar‖ < (1 / 2) * (r : ℝ) ^ (-(D : ℤ)) := by
      calc
        ‖x (kHat + (m + 1)) - xStar‖
          ≤ ‖Matrix.splittingIterMatrix M N‖ ^ (m + 1) * ‖x kHat - xStar‖ := hnorm_m
        _ ≤ 1 * ‖x kHat - xStar‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ < (1 / 2) * (r : ℝ) ^ (-(D : ℤ)) := by linarith
    have hcoord_m : |x (kHat + (m + 1)) j - xStar j| < (1 / 2) * (r : ℝ) ^ (-(D : ℤ)) := by
      have hpi := (pi_norm_lt_iff hhalf_pos).mp hres_m j
      simpa [Real.norm_eq_abs] using hpi
    have hcoord_hat : |x kHat j - xStar j| < (1 / 2) * (r : ℝ) ^ (-(D : ℤ)) := by
      have hpi := (pi_norm_lt_iff hhalf_pos).mp hres j
      simpa [Real.norm_eq_abs] using hpi
    have htail := abs_val_sub_prefixVal_pred_le hr hD (hLD j) (wHat j)
    calc
      |x (kHat + (m + 1)) j - (wHat j).prefixVal (D - 1)|
        = |(x (kHat + (m + 1)) j - xStar j) + (xStar j - x kHat j) +
            ((wHat j).val - (wHat j).prefixVal (D - 1))| := by
            rw [hxHat j]; ring_nf
      _ ≤ |(x (kHat + (m + 1)) j - xStar j) + (xStar j - x kHat j)| +
            |(wHat j).val - (wHat j).prefixVal (D - 1)| := abs_add_le _ _
      _ ≤ |x (kHat + (m + 1)) j - xStar j| + |xStar j - x kHat j| +
            |(wHat j).val - (wHat j).prefixVal (D - 1)| := by
            gcongr; exact abs_add_le _ _
      _ = |x (kHat + (m + 1)) j - xStar j| + |x kHat j - xStar j| +
            |(wHat j).val - (wHat j).prefixVal (D - 1)| := by
            rw [abs_sub_comm (xStar j) (x kHat j)]
      _ < (1 / 2) * (r : ℝ) ^ (-(D : ℤ)) + (1 / 2) * (r : ℝ) ^ (-(D : ℤ)) +
            ((r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) - (r : ℝ) ^ (-(D : ℤ))) := by linarith
      _ = (r : ℝ) ^ (-((D - 1 : ℕ) : ℤ)) := by ring
  choose wTail hwTail_msd hwTail_cons using
    fun (k : ℕ) (hk : k > kHat) (j : I) ↦
      exists_signedDigitWord_with_prefix hr (hL_ge k hk j) (p j) (hcons_k k hk j)
  let w : ∀ k (j : I), SignedDigitWord r (L k j) := fun k j ↦
    if hk : k > kHat then wTail k hk j
    else if hkeq : k = kHat then hkeq ▸ (hL_kHat j).symm ▸ wHat j
    else SignedDigitWord.zero r (L k j) (by omega)
  refine ⟨w, fun j ↦ ?_, fun j k hk i hi ↦ ?_, fun k hk j ↦ ?_⟩
  · simp [w]
  · dsimp only
    have hwk : w k j = wTail k hk j := by simp [w, hk]
    have hwhat : w kHat j = (hL_kHat j).symm ▸ wHat j := by simp [w]
    rw [hwk, hwTail_msd k hk j i hi, hp_msd j i hi, hwhat, msd_cast]
  · have hwk : w k j = wTail k hk j := by simp [w, hk]
    rw [hwk]
    exact hwTail_cons k hk j

end ConstantExistence

/-! ### Theorem 1 and Linear Hardware Recurrence (Equation (10)) -/

section MainTheorem

/-- The logarithmic digit-shift `⌊log_r ((1 - gNorm) / (2 * gNorm ^ (k - kHat + 1)))⌋` appearing in
Theorem 1. -/
noncomputable def stableDigitShift (r : ℕ) (gNorm : ℝ) (kHat k : ℕ) : ℤ :=
  ⌊Real.logb (r : ℝ) ((1 - gNorm) / (2 * gNorm ^ (k - kHat + 1)))⌋

/-- Definitional unfolding of `stableDigitShift`. -/
theorem stableDigitShift_def (r : ℕ) (gNorm : ℝ) (kHat k : ℕ) :
    stableDigitShift r gNorm kHat k =
      ⌊Real.logb (r : ℝ) ((1 - gNorm) / (2 * gNorm ^ (k - kHat + 1)))⌋ := rfl

/-- **Theorem 1 guaranteed stable MSD count**:
`ψ^{(k)} = D + ⌊log_r ((1 - ‖G‖) / (2 * ‖G‖ ^ (k - kHat + 1)))⌋ - 1`. -/
noncomputable def stableDigitCount (r : ℕ) (gNorm : ℝ) (D kHat k : ℕ) : ℤ :=
  (D : ℤ) + stableDigitShift r gNorm kHat k - 1

/-- Definitional unfolding of `stableDigitCount`. -/
theorem stableDigitCount_def (r : ℕ) (gNorm : ℝ) (D kHat k : ℕ) :
    stableDigitCount r gNorm D kHat k =
      (D : ℤ) + ⌊Real.logb (r : ℝ) ((1 - gNorm) / (2 * gNorm ^ (k - kHat + 1)))⌋ - 1 := rfl

/-- **Equation (10) hardware linear recurrence**:
`ψ^{(k)} = D + ⌊α - (k - kHat + 1) * β⌋ - 1` using precomputed constants `α` and `β`. -/
noncomputable def linearStableDigitCount (alpha beta : ℝ) (D kHat k : ℕ) : ℤ :=
  (D : ℤ) + ⌊alpha - ((k - kHat + 1 : ℕ) : ℝ) * beta⌋ - 1

/-- Definitional unfolding of `linearStableDigitCount`. -/
theorem linearStableDigitCount_def (alpha beta : ℝ) (D kHat k : ℕ) :
    linearStableDigitCount alpha beta D kHat k =
      (D : ℤ) + ⌊alpha - ((k - kHat + 1 : ℕ) : ℝ) * beta⌋ - 1 := rfl

/-- **Equation (10) equivalence**: for `r ≥ 2` and `0 < gNorm < 1`, setting
`α = log_r ((1 - gNorm) / 2)` and `β = log_r gNorm`, `stableDigitCount` equals
`linearStableDigitCount`. -/
theorem stableDigitCount_eq_linearStableDigitCount {r D kHat k : ℕ} (hr : 2 ≤ r)
    {gNorm : ℝ} (hg0 : 0 < gNorm) (hg1 : gNorm < 1) :
    stableDigitCount r gNorm D kHat k =
      linearStableDigitCount (Real.logb (r : ℝ) ((1 - gNorm) / 2))
        (Real.logb (r : ℝ) gNorm) D kHat k := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ne_one : (r : ℝ) ≠ 1 := by exact_mod_cast (by omega : r ≠ 1)
  have h1g_pos : 0 < (1 - gNorm) / 2 := by linarith
  have hpow_pos : 0 < gNorm ^ (k - kHat + 1) := pow_pos hg0 _
  rw [stableDigitCount_def, linearStableDigitCount_def]
  congr 2
  have hdiv : (1 - gNorm) / (2 * gNorm ^ (k - kHat + 1)) =
      ((1 - gNorm) / 2) / gNorm ^ (k - kHat + 1) := by ring
  rw [hdiv, Real.logb_div h1g_pos.ne' hpow_pos.ne', Real.logb_pow]

/-- **Theorem 1 exponential residue bound (lines 568–573)**: when `0 < ‖G‖ < 1`, `r ≥ 2`,
`1 ≤ kHat`, `kHat ≤ k`, and iterates `x (kHat - 1)` and `x kHat` share `D` identical MSDs on every
coordinate, `‖x k - A⁻¹ *ᵥ b‖ < r ^ (-(D + stableDigitShift r ‖G‖ kHat k))`. -/
theorem norm_residue_lt_rpow_neg_exponent {I : Type*} [Fintype I] [DecidableEq I]
    {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N)
    (hG_pos : 0 < ‖Matrix.splittingIterMatrix M N‖)
    (hG : ‖Matrix.splittingIterMatrix M N‖ < 1)
    {r D kHat k : ℕ} (hr : 2 ≤ r) (hkHat : 1 ≤ kHat) (hk : kHat ≤ k)
    {L₀ L₁ : I → ℕ} (hDL₀ : ∀ j, D ≤ L₀ j) (hDL₁ : ∀ j, D ≤ L₁ j)
    (w₀ : ∀ j, SignedDigitWord r (L₀ j)) (w₁ : ∀ j, SignedDigitWord r (L₁ j))
    (b : I → ℝ) (x : ℕ → I → ℝ)
    (hx : ∀ n, x (n + 1) = Matrix.splittingStep M N b (x n))
    (hx₀ : ∀ j, x (kHat - 1) j = (w₀ j).val) (hx₁ : ∀ j, x kHat j = (w₁ j).val)
    (hagree : ∀ j, ∀ d ∈ Finset.Icc 1 D, (w₀ j).msd d = (w₁ j).msd d) :
    ‖x k - A⁻¹ *ᵥ b‖ <
      (r : ℝ) ^ (-((D : ℤ) + stableDigitShift r ‖Matrix.splittingIterMatrix M N‖ kHat k)) := by
  set G := Matrix.splittingIterMatrix M N
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr_ne_one : (r : ℝ) ≠ 1 := by exact_mod_cast (by omega : r ≠ 1)
  have h1G_pos : 0 < 1 - ‖G‖ := sub_pos.mpr hG
  have hstep_kHat : x kHat = Matrix.splittingStep M N b (x (kHat - 1)) := by
    have hsucc := hx (kHat - 1)
    have hidx : kHat - 1 + 1 = kHat := by omega
    rwa [hidx] at hsucc
  have hres_kHat : ‖x kHat - A⁻¹ *ᵥ b‖ < (2 * ‖G‖ / (1 - ‖G‖)) * (r : ℝ) ^ (-(D : ℤ)) :=
    norm_residue_succ_lt_of_agreeing_msds hsplit hG_pos hG hr hDL₀ hDL₁ w₀ w₁ b
      (x (kHat - 1)) (x kHat) hstep_kHat hx₀ hx₁ hagree
  have hk_eq : kHat + (k - kHat) = k := by omega
  have hres_k : ‖x k - A⁻¹ *ᵥ b‖ <
      ‖G‖ ^ (k - kHat) * ((2 * ‖G‖ / (1 - ‖G‖)) * (r : ℝ) ^ (-(D : ℤ))) := by
    calc
      ‖x k - A⁻¹ *ᵥ b‖ = ‖x (kHat + (k - kHat)) - A⁻¹ *ᵥ b‖ := by rw [hk_eq]
      _ ≤ ‖G‖ ^ (k - kHat) * ‖x kHat - A⁻¹ *ᵥ b‖ :=
          norm_residue_add_le_pow_mul hsplit hG b x hx kHat (k - kHat)
      _ < ‖G‖ ^ (k - kHat) * ((2 * ‖G‖ / (1 - ‖G‖)) * (r : ℝ) ^ (-(D : ℤ))) :=
          mul_lt_mul_of_pos_left hres_kHat (pow_pos hG_pos _)
  set ratio : ℝ := (1 - ‖G‖) / (2 * ‖G‖ ^ (k - kHat + 1))
  have hratio_pos : 0 < ratio := by
    dsimp [ratio]
    have : 0 < 2 * ‖G‖ ^ (k - kHat + 1) := by positivity
    positivity
  have hcoeff_eq : ‖G‖ ^ (k - kHat) * (2 * ‖G‖ / (1 - ‖G‖)) = ratio⁻¹ := by
    dsimp [ratio]
    rw [pow_succ']
    have hpow_ne : ‖G‖ ^ (k - kHat) ≠ 0 := (pow_pos hG_pos _).ne'
    field_simp [hG_pos.ne', h1G_pos.ne', hpow_ne]
  have hrpow_exact : ratio⁻¹ * (r : ℝ) ^ (-(D : ℤ)) =
      (r : ℝ) ^ (-((D : ℝ) + Real.logb (r : ℝ) ratio)) := by
    have hlogb : (r : ℝ) ^ Real.logb (r : ℝ) ratio = ratio :=
      Real.rpow_logb hr_pos hr_ne_one hratio_pos
    conv_lhs => rw [← hlogb]
    rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_intCast, ← Real.rpow_add hr_pos]
    congr 1
    push_cast
    ring
  have hfloor_le : ((D : ℤ) + stableDigitShift r ‖G‖ kHat k : ℝ) ≤
      (D : ℝ) + Real.logb (r : ℝ) ratio := by
    push_cast
    rw [stableDigitShift_def]
    gcongr
    exact Int.floor_le _
  have hrpow_mono : (r : ℝ) ^ (-((D : ℝ) + Real.logb (r : ℝ) ratio)) ≤
      (r : ℝ) ^ (-((D : ℤ) + stableDigitShift r ‖G‖ kHat k)) := by
    rw [← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le hr_ge_one ?_
    push_cast at hfloor_le ⊢
    linarith
  calc
    ‖x k - A⁻¹ *ᵥ b‖
      < ‖G‖ ^ (k - kHat) * ((2 * ‖G‖ / (1 - ‖G‖)) * (r : ℝ) ^ (-(D : ℤ))) := hres_k
    _ = (‖G‖ ^ (k - kHat) * (2 * ‖G‖ / (1 - ‖G‖))) * (r : ℝ) ^ (-(D : ℤ)) := by ring
    _ = ratio⁻¹ * (r : ℝ) ^ (-(D : ℤ)) := by rw [hcoeff_eq]
    _ = (r : ℝ) ^ (-((D : ℝ) + Real.logb (r : ℝ) ratio)) := hrpow_exact
    _ ≤ (r : ℝ) ^ (-((D : ℤ) + stableDigitShift r ‖G‖ kHat k)) := hrpow_mono

/-- **Theorem 1 (consistency conclusion)**: if `x (kHat - 1)` and
`x kHat` share `D` identical MSDs on every coordinate, `0 < ‖G‖ < 1`, and at iteration `k ≥ kHat`
the certified digit count `ψ^{(k)} = stableDigitCount r ‖G‖ D kHat k` is nonnegative with `x k`
represented by words `w k j` of length `L k j ≤ (ψ^{(k)} + 1).toNat`, then `x^*_j` is strictly
consistent with the `ψ^{(k)}.toNat` MSDs of `w k j` for every `j : I`. -/
theorem stableDigits_consistency_inference {I : Type*} [Fintype I] [DecidableEq I]
    {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N)
    (hG_pos : 0 < ‖Matrix.splittingIterMatrix M N‖)
    (hG : ‖Matrix.splittingIterMatrix M N‖ < 1)
    {r D kHat k : ℕ} (hr : 2 ≤ r) (hkHat : 1 ≤ kHat) (hk : kHat ≤ k)
    {L₀ L₁ : I → ℕ} (hDL₀ : ∀ j, D ≤ L₀ j) (hDL₁ : ∀ j, D ≤ L₁ j)
    (w₀ : ∀ j, SignedDigitWord r (L₀ j)) (w₁ : ∀ j, SignedDigitWord r (L₁ j))
    (b : I → ℝ) (x : ℕ → I → ℝ)
    (hx : ∀ n, x (n + 1) = Matrix.splittingStep M N b (x n))
    (hx₀ : ∀ j, x (kHat - 1) j = (w₀ j).val) (hx₁ : ∀ j, x kHat j = (w₁ j).val)
    (hagree : ∀ j, ∀ d ∈ Finset.Icc 1 D, (w₀ j).msd d = (w₁ j).msd d)
    (hpsi_nn : 0 ≤ stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k)
    {Lk : I → ℕ}
    (hLk_le : ∀ j, Lk j ≤ (stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k).toNat + 1)
    (wk : ∀ j, SignedDigitWord r (Lk j)) (hxk : ∀ j, x k j = (wk j).val) (j : I) :
    IsDigitConsistent r
      ((wk j).prefixVal (stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k).toNat)
      ((A⁻¹ *ᵥ b) j)
      (stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k).toNat := by
  set psi := stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k
  set M_nat : ℕ := psi.toNat + 1
  have hM_eq :
      (M_nat : ℤ) = (D : ℤ) + stableDigitShift r ‖Matrix.splittingIterMatrix M N‖ kHat k := by
    dsimp [M_nat, psi] at hpsi_nn ⊢
    rw [stableDigitCount_def] at hpsi_nn ⊢
    rw [stableDigitShift_def]
    omega
  have hres_M : ‖x k - A⁻¹ *ᵥ b‖ < (r : ℝ) ^ (-(M_nat : ℤ)) := by
    rw [hM_eq]
    exact norm_residue_lt_rpow_neg_exponent hsplit hG_pos hG hr hkHat hk hDL₀ hDL₁ w₀ w₁ b x hx
      hx₀ hx₁ hagree
  have hcons := consistent_exact_of_norm_residue_lt_of_len_le hr (by omega : 1 ≤ M_nat) hLk_le wk
    hxk hres_M j
  simpa [M_nat] using hcons

/-- **Theorem 1 (frozen-prefix stability realization)**: when
`x (kHat - 1)` and `x kHat` share `D` identical MSDs on every coordinate, `0 < ‖G‖ < 1`, and
`0 ≤ ψ^{(k)}`, if `x k` is represented by `ψ^{(k)}`-digit words `w k` (`Lk j ≤ ψ^{(k)}`), then
freezing those `ψ^{(k)}` MSDs produces permanently stable approximants
(`IsVecDigitStable wFrozen k ψ^{(k)}`) of arbitrary target precision `L n j ≥ ψ^{(k)}` across all
iterations `n > k`. -/
theorem stableDigits_frozen_elision_inference {I : Type*} [Fintype I] [DecidableEq I]
    {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N)
    (hG_pos : 0 < ‖Matrix.splittingIterMatrix M N‖)
    (hG : ‖Matrix.splittingIterMatrix M N‖ < 1)
    {r D kHat k : ℕ} (hr : 2 ≤ r) (hkHat : 1 ≤ kHat) (hk : kHat ≤ k)
    {L₀ L₁ : I → ℕ} (hDL₀ : ∀ j, D ≤ L₀ j) (hDL₁ : ∀ j, D ≤ L₁ j)
    (w₀ : ∀ j, SignedDigitWord r (L₀ j)) (w₁ : ∀ j, SignedDigitWord r (L₁ j))
    (b : I → ℝ) (x : ℕ → I → ℝ)
    (hx : ∀ n, x (n + 1) = Matrix.splittingStep M N b (x n))
    (hx₀ : ∀ j, x (kHat - 1) j = (w₀ j).val) (hx₁ : ∀ j, x kHat j = (w₁ j).val)
    (hagree : ∀ j, ∀ d ∈ Finset.Icc 1 D, (w₀ j).msd d = (w₁ j).msd d)
    (hpsi_nn : 0 ≤ stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k)
    {Lk : I → ℕ}
    (hLk_le : ∀ j, Lk j ≤ (stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k).toNat)
    (wk : ∀ j, SignedDigitWord r (Lk j)) (hxk : ∀ j, x k j = (wk j).val)
    (L : ℕ → I → ℕ) (hL_k : ∀ j, L k j = Lk j)
    (hL_ge : ∀ n > k, ∀ j,
      (stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k).toNat ≤ L n j) :
    ∃ w : ∀ n (j : I), SignedDigitWord r (L n j),
      (∀ j, w k j = (hL_k j).symm ▸ wk j) ∧
      IsVecDigitStable w k
        (stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k).toNat ∧
      (∀ n > k, ∀ j, IsDigitConsistent r ((w n j).val) (x n j) (L n j)) := by
  set psi := stableDigitCount r ‖Matrix.splittingIterMatrix M N‖ D kHat k
  set M_nat : ℕ := psi.toNat + 1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpowM_pos : (0 : ℝ) < (r : ℝ) ^ (-(M_nat : ℤ)) := zpow_pos hr_pos _
  have hM_eq :
      (M_nat : ℤ) = (D : ℤ) + stableDigitShift r ‖Matrix.splittingIterMatrix M N‖ kHat k := by
    dsimp [M_nat, psi] at hpsi_nn ⊢
    rw [stableDigitCount_def] at hpsi_nn ⊢
    rw [stableDigitShift_def]
    omega
  have hres_M : ‖x k - A⁻¹ *ᵥ b‖ < (r : ℝ) ^ (-(M_nat : ℤ)) := by
    rw [hM_eq]
    exact norm_residue_lt_rpow_neg_exponent hsplit hG_pos hG hr hkHat hk hDL₀ hDL₁ w₀ w₁ b x hx
      hx₀ hx₁ hagree
  let xStar := A⁻¹ *ᵥ b
  let p : ∀ j, SignedDigitWord r psi.toNat := fun j ↦ {
    digit := fun idx ↦ (wk j).msd (idx.1 + 1)
    digit_mem := fun idx ↦ (wk j).msd_mem (by omega : 1 ≤ r) (idx.1 + 1)
  }
  have hp_val : ∀ j, (p j).val = x k j := fun j ↦ by
    rw [hxk j, SignedDigitWord.val_def, SignedDigitWord.val_def]
    have hIcc : Finset.Icc 1 psi.toNat =
        Finset.Icc 1 (Lk j) ∪ Finset.Icc (Lk j + 1) psi.toNat := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; have := hLk_le j; omega
    have hdisj : Disjoint (Finset.Icc 1 (Lk j)) (Finset.Icc (Lk j + 1) psi.toNat) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
    rw [hIcc, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ Finset.Icc 1 (Lk j), ((p j).msd i : ℝ) * (r : ℝ) ^ (-(i : ℤ)) =
        ∑ i ∈ Finset.Icc 1 (Lk j), ((wk j).msd i : ℝ) * (r : ℝ) ^ (-(i : ℤ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      rw [SignedDigitWord.msd_of_mem (p j) hi.1 (hi.2.trans (hLk_le j))]
      change ((wk j).msd (i - 1 + 1) : ℝ) * (r : ℝ) ^ (-(i : ℤ)) = _
      rw [show i - 1 + 1 = i by omega]
    have h2 : ∑ i ∈ Finset.Icc (Lk j + 1) psi.toNat,
        ((p j).msd i : ℝ) * (r : ℝ) ^ (-(i : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      rw [SignedDigitWord.msd_of_mem (p j) (by omega) hi.2]
      change ((wk j).msd (i - 1 + 1) : ℝ) * (r : ℝ) ^ (-(i : ℤ)) = 0
      rw [(wk j).msd_of_gt (by omega)]
      simp
    linarith
  have hp_msd : ∀ j, ∀ i ∈ Finset.Icc 1 psi.toNat, (p j).msd i = (wk j).msd i := fun j i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    rw [SignedDigitWord.msd_of_mem (p j) hi.1 hi.2]
    change (wk j).msd (i - 1 + 1) = (wk j).msd i
    congr 1
    omega
  have hcons_n : ∀ n > k, ∀ j, IsDigitConsistent r (p j).val (x n j) psi.toNat := by
    intro n hn j
    rw [hp_val j, isDigitConsistent_iff]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have hnorm_m : ‖x (k + (m + 1)) - xStar‖ < (r : ℝ) ^ (-(M_nat : ℤ)) := by
      calc
        ‖x (k + (m + 1)) - xStar‖
          ≤ ‖Matrix.splittingIterMatrix M N‖ ^ (m + 1) * ‖x k - xStar‖ :=
            norm_residue_add_le_pow_mul hsplit hG b x hx k (m + 1)
        _ ≤ 1 * ‖x k - xStar‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hG.le) (norm_nonneg _)
        _ < (r : ℝ) ^ (-(M_nat : ℤ)) := by simpa [xStar] using hres_M
    have hcoord_n : |x (k + (m + 1)) j - xStar j| < (r : ℝ) ^ (-(M_nat : ℤ)) := by
      have hpi := (pi_norm_lt_iff hrpowM_pos).mp hnorm_m j
      simpa [Real.norm_eq_abs] using hpi
    have hcoord_k : |x k j - xStar j| < (r : ℝ) ^ (-(M_nat : ℤ)) := by
      have hpi := (pi_norm_lt_iff hrpowM_pos).mp hres_M j
      simpa [Real.norm_eq_abs, xStar] using hpi
    have hstep_r : 2 * (r : ℝ) ^ (-(M_nat : ℤ)) ≤ (r : ℝ) ^ (-(psi.toNat : ℤ)) := by
      have hM_z : -(M_nat : ℤ) = -1 + -(psi.toNat : ℤ) := by dsimp [M_nat]; omega
      rw [hM_z, zpow_add₀ hr_pos.ne', zpow_neg_one]
      have hmul : 2 * ((r : ℝ)⁻¹ * (r : ℝ) ^ (-(psi.toNat : ℤ))) =
          (2 * (r : ℝ)⁻¹) * (r : ℝ) ^ (-(psi.toNat : ℤ)) := by ring
      rw [hmul]
      have h2inv : 2 * (r : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hr_pos]
        exact hr_ge
      exact (mul_le_mul_of_nonneg_right h2inv (zpow_nonneg hr_pos.le _)).trans_eq (one_mul _)
    calc
      |x (k + (m + 1)) j - x k j|
        = |(x (k + (m + 1)) j - xStar j) + (xStar j - x k j)| := by ring_nf
      _ ≤ |x (k + (m + 1)) j - xStar j| + |xStar j - x k j| := abs_add_le _ _
      _ = |x (k + (m + 1)) j - xStar j| + |x k j - xStar j| := by
          rw [abs_sub_comm (xStar j) (x k j)]
      _ < (r : ℝ) ^ (-(M_nat : ℤ)) + (r : ℝ) ^ (-(M_nat : ℤ)) := add_lt_add hcoord_n hcoord_k
      _ = 2 * (r : ℝ) ^ (-(M_nat : ℤ)) := by ring
      _ ≤ (r : ℝ) ^ (-(psi.toNat : ℤ)) := hstep_r
  choose wTail hwTail_msd hwTail_cons using
    fun (n : ℕ) (hn : n > k) (j : I) ↦
      exists_signedDigitWord_with_prefix hr (hL_ge n hn j) (p j) (hcons_n n hn j)
  let w : ∀ n (j : I), SignedDigitWord r (L n j) := fun n j ↦
    if hn : n > k then wTail n hn j
    else if hneq : n = k then hneq ▸ (hL_k j).symm ▸ wk j
    else SignedDigitWord.zero r (L n j) (by omega)
  refine ⟨w, fun j ↦ ?_, fun j n hn i hi ↦ ?_, fun n hn j ↦ ?_⟩
  · simp [w]
  · dsimp only
    have hwn : w n j = wTail n hn j := by simp [w, hn]
    have hwk : w k j = (hL_k j).symm ▸ wk j := by simp [w]
    rw [hwn, hwTail_msd n hn j i hi, hp_msd j i hi, hwk, msd_cast]
  · have hwn : w n j = wTail n hn j := by simp [w, hn]
    rw [hwn]
    exact hwTail_cons n hn j

end MainTheorem

/-! ### Conditioning Thresholds and E-Method Comparison (Sections 4 & 6.1) -/

section ConditioningComparison

/-- **Break-even threshold (Section 4, line 581)**: when `gNorm = 1 / (2 * r + 1)` with `r ≥ 2`,
`D` identical MSDs between approximants `kHat - 1` and `kHat` certify `D` stable MSDs immediately
at iteration `kHat`: `stableDigitCount r (1 / (2 * r + 1)) D kHat kHat = D`. -/
theorem stableDigitCount_at_kHat_eq_of_eq_inv {r D kHat : ℕ} (hr : 2 ≤ r) :
    stableDigitCount r (1 / (2 * (r : ℝ) + 1)) D kHat kHat = (D : ℤ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_gt_one : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hden : 2 * (r : ℝ) + 1 ≠ 0 := by linarith
  rw [stableDigitCount_def, Nat.sub_self, zero_add, pow_one]
  have hratio : (1 - 1 / (2 * (r : ℝ) + 1)) / (2 * (1 / (2 * (r : ℝ) + 1))) = (r : ℝ) := by
    field_simp [hden]
    ring
  rw [hratio, Real.logb_self_eq_one hr_gt_one, Int.floor_one]
  ring

/-- **E-method growth rate match (Section 6.1, line 675, Table I)**: when `gNorm = 1 / r`
(double the E-method's `1 / (2 * r)` bound), the certified stable MSD count grows by exactly `1`
digit per iteration for all `k ≥ kHat`: `stableDigitCount r (1 / r) D kHat (k + 1) =
stableDigitCount r (1 / r) D kHat k + 1`. -/
theorem stableDigitCount_succ_of_eq_inv {r D kHat k : ℕ} (hr : 2 ≤ r) (hk : kHat ≤ k) :
    stableDigitCount r (1 / (r : ℝ)) D kHat (k + 1) =
      stableDigitCount r (1 / (r : ℝ)) D kHat k + 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_gt_one : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hinv_pos : 0 < 1 / (r : ℝ) := one_div_pos.mpr hr_pos
  have hinv_lt_one : 1 / (r : ℝ) < 1 := by
    rw [div_lt_one hr_pos]
    exact hr_gt_one
  rw [stableDigitCount_eq_linearStableDigitCount hr hinv_pos hinv_lt_one,
    stableDigitCount_eq_linearStableDigitCount hr hinv_pos hinv_lt_one,
    linearStableDigitCount_def, linearStableDigitCount_def]
  have hlogb_inv : Real.logb (r : ℝ) (1 / (r : ℝ)) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one hr_gt_one]
  rw [hlogb_inv]
  have hdiff : ((k + 1 - kHat + 1 : ℕ) : ℝ) = ((k - kHat + 1 : ℕ) : ℝ) + 1 := by
    have : k + 1 - kHat + 1 = (k - kHat + 1) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  rw [hdiff]
  have hfloor :
      ⌊Real.logb (r : ℝ) ((1 - 1 / (r : ℝ)) / 2) - (((k - kHat + 1 : ℕ) : ℝ) + 1) * (-1)⌋ =
        ⌊Real.logb (r : ℝ) ((1 - 1 / (r : ℝ)) / 2) - ((k - kHat + 1 : ℕ) : ℝ) * (-1)⌋ + 1 := by
    have heq :
        Real.logb (r : ℝ) ((1 - 1 / (r : ℝ)) / 2) - (((k - kHat + 1 : ℕ) : ℝ) + 1) * (-1) =
          (Real.logb (r : ℝ) ((1 - 1 / (r : ℝ)) / 2) - ((k - kHat + 1 : ℕ) : ℝ) * (-1)) +
            (1 : ℤ) := by
      push_cast
      ring
    rw [heq, Int.floor_add_intCast]
  rw [hfloor]
  ring

/-- **Super-unit growth rate (Section 6.1, line 677)**: when `0 < gNorm < 1 / r`, the per-step
slope `-log_r gNorm` is strictly greater than `1`. -/
theorem one_lt_neg_logb_of_lt_inv {r : ℕ} (hr : 2 ≤ r) {gNorm : ℝ}
    (hg0 : 0 < gNorm) (hg_lt : gNorm < 1 / (r : ℝ)) :
    1 < -Real.logb (r : ℝ) gNorm := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_gt_one : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hlt : Real.logb (r : ℝ) gNorm < Real.logb (r : ℝ) (1 / (r : ℝ)) :=
    Real.logb_lt_logb hr_gt_one hg0 hg_lt
  rw [one_div, Real.logb_inv, Real.logb_self_eq_one hr_gt_one] at hlt
  linarith

/-- **Unbounded asymptotic digit stability for arbitrary conditioning (Section 4, lines 582–583)**:
for EVERY `0 < gNorm < 1` (including arbitrarily ill-conditioned systems with `gNorm ∈ (1 / r, 1)`),
`stableDigitCount r gNorm D kHat k → +∞` as `k → ∞`. -/
theorem tendsto_stableDigitCount_atTop {r D kHat : ℕ} (hr : 2 ≤ r)
    {gNorm : ℝ} (hg0 : 0 < gNorm) (hg1 : gNorm < 1) :
    Tendsto (fun k ↦ stableDigitCount r gNorm D kHat k) atTop atTop := by
  have hr_gt_one : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hbeta_neg : Real.logb (r : ℝ) gNorm < 0 :=
    Real.logb_neg hr_gt_one hg0 hg1
  have hslope_pos : 0 < -Real.logb (r : ℝ) gNorm := neg_pos.mpr hbeta_neg
  have hnat_tendsto : Tendsto (fun k : ℕ ↦ ((k - kHat + 1 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨N + kHat, fun k hk ↦ hN.trans ?_⟩
    exact_mod_cast (by omega : N ≤ k - kHat + 1)
  have hreal_tendsto :
      Tendsto (fun k : ℕ ↦
        Real.logb (r : ℝ) ((1 - gNorm) / 2) -
          ((k - kHat + 1 : ℕ) : ℝ) * Real.logb (r : ℝ) gNorm) atTop atTop := by
    have heq : (fun k : ℕ ↦
        Real.logb (r : ℝ) ((1 - gNorm) / 2) -
          ((k - kHat + 1 : ℕ) : ℝ) * Real.logb (r : ℝ) gNorm) =
        fun k : ℕ ↦
          Real.logb (r : ℝ) ((1 - gNorm) / 2) +
            ((k - kHat + 1 : ℕ) : ℝ) * (-Real.logb (r : ℝ) gNorm) := by
      ext k; ring
    rw [heq]
    exact tendsto_atTop_add_const_left atTop _
      (Tendsto.atTop_mul_const hslope_pos hnat_tendsto)
  have hfloor_tendsto :
      Tendsto (fun k : ℕ ↦
        ⌊Real.logb (r : ℝ) ((1 - gNorm) / 2) -
          ((k - kHat + 1 : ℕ) : ℝ) * Real.logb (r : ℝ) gNorm⌋) atTop atTop := by
    rw [tendsto_atTop_atTop] at hreal_tendsto ⊢
    intro z
    obtain ⟨K, hK⟩ := hreal_tendsto (z : ℝ)
    exact ⟨K, fun k hk ↦ Int.le_floor.mpr (hK k hk)⟩
  have hshift_tendsto :
      Tendsto (fun k : ℕ ↦
        (D : ℤ) + ⌊Real.logb (r : ℝ) ((1 - gNorm) / 2) -
          ((k - kHat + 1 : ℕ) : ℝ) * Real.logb (r : ℝ) gNorm⌋ - 1) atTop atTop := by
    rw [tendsto_atTop_atTop] at hfloor_tendsto ⊢
    intro z
    obtain ⟨K, hK⟩ := hfloor_tendsto (z - (D : ℤ) + 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have := hK k hk
    omega
  refine hshift_tendsto.congr fun k ↦ ?_
  rw [stableDigitCount_eq_linearStableDigitCount hr hg0 hg1, linearStableDigitCount_def]

end ConditioningComparison

end Papers.arxiv_2006_09427
