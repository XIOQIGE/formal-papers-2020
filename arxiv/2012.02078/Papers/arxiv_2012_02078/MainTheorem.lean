/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Aled Walker, "Extremal problems
   for GCDs", arXiv:2012.02078, https://arxiv.org/abs/2012.02078, DOI:
   https://doi.org/10.1017/s0963548321000092. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02078.MinimalCounterexample

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Log

/-!
# Main Theorem and Section 1 Corollaries (Section 1 of `arXiv:2012.02078`)

This module proves Green and Walker's main extremal GCD theorem (`mainthm`, Theorem 1.1 of
`arXiv:2012.02078`) via strong induction on `(finsetSupportPrimes (A ∪ B)).card` combining
`minimal_counterexample` and `not_counterexample_pos`, together with Remarks 1–5 of Section 1
and a joint intended-domain non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2012.02078».mainthm_pos`: scale-free `(0, ∞)` version of Theorem 1.1.
* `Papers.«arxiv-2012.02078».mainthm_at_threshold`: specialization for `X, Y, D ≥ 1`.
* `Papers.«arxiv-2012.02078».mainthm`: Theorem 1.1 of `arXiv:2012.02078`.
* `Papers.«arxiv-2012.02078».mainthm_crude`, `Papers.«arxiv-2012.02078».mainthm_diag`: Remark 1
  crude and diagonal bounds.
* `Papers.«arxiv-2012.02078».tight_delta_one_example`: Remark 2 sharpness example at `δ = 1`.
* `Papers.«arxiv-2012.02078».tight_delta_lt_one_example`: Remark 3 sharpness example for
  `δ ∈ (0, 1]`.
* `Papers.«arxiv-2012.02078».chase_diag_delta_one`: Remark 4 diagonal bound at `δ = 1`.
* `Papers.«arxiv-2012.02078».mainthm_prefix_intervals`: Remark 5 extension to `[1, X] × [1, Y]`.
* `Papers.«arxiv-2012.02078».mainthm_witness`: joint intended-domain witness.

## Source correspondence

* `main.tex`, Section 1 (lines 108–128):
  Theorem 1.1 (`mainthm_pos`, `mainthm_at_threshold`, `mainthm`), Remark 1
  (`mainthm_crude`, `mainthm_diag`), Remark 2 (`tight_delta_one_example`), Remark 3
  (`tight_delta_lt_one_example`), Remark 4 (`chase_diag_delta_one`), and Remark 5
  (`mainthm_prefix_intervals`).

## Formalization notes

None for the results in this module. (See `README.md#formalization-notes` for Lemma 2.1 and
Propositions 1.2 and 3.1.)
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2012_02078

section MainTheorem

/-- Scale-free `(0, ∞)` extremal GCD bound at `p₀ = smallPrimeThreshold ε`:
for `0 < ε < 1`, `0 < X, Y, D`, `0 < δ ≤ 1`, `A ⊂ [X, 2X]`, `B ⊂ [Y, 2Y]` with at least
`δ |A| |B|` pairs `(a, b) ∈ A × B` satisfying `D ≤ gcd(a, b)`, we have
`|A| |B| ≤ 1000 ^ (1 + #smallPrimes(A ∪ B)) * δ ^ (-2 - ε) * (X * Y / D ^ 2)`. -/
theorem mainthm_pos {ε X Y D δ : ℝ} {A B : Finset ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ)) :
    (A.card : ℝ) * (B.card : ℝ) ≤
      (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
        δ ^ (-2 - ε) * (X * Y / D ^ 2) := by
  suffices h : ∀ n : ℕ, ∀ {X Y D δ : ℝ} {A B : Finset ℕ},
      (finsetSupportPrimes (A ∪ B)).card = n →
      0 < X → 0 < Y → 0 < D → 0 < δ → δ ≤ 1 →
      (∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) →
      (∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y) →
      δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ) →
      (A.card : ℝ) * (B.card : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
          δ ^ (-2 - ε) * (X * Y / D ^ 2) from
    h _ rfl hX hY hD hδ0 hδ1 hA hB hsize
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X Y D δ A B hn hX hY hD hδ0 hδ1 hA hB hsize
    by_contra hbig; push Not at hbig
    have hmin : ∀ {X' Y' D' δ' : ℝ} {A' B' : Finset ℕ},
        0 < X' → 0 < Y' → 0 < D' → 0 < δ' → δ' ≤ 1 →
        (∀ a ∈ A', X' ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X') →
        (∀ b ∈ B', Y' ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y') →
        δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdPairsGe A' B' D').card : ℝ) →
        (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
        (A'.card : ℝ) * (B'.card : ℝ) ≤
          (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card) *
            δ' ^ (-2 - ε) * (X' * Y' / D' ^ 2) :=
      fun hX' hY' hD' hδ'0 hδ'1 hA' hB' hsize' hlt ↦
        ih _ (hn ▸ hlt) rfl hX' hY' hD' hδ'0 hδ'1 hA' hB' hsize'
    rcases minimal_counterexample hε0 hε1 hX hY hD hδ0 hA hB hsize hbig hmin with
      ⟨N, hN, Ω', hΩ'sub, hΩ'card, hval⟩
    have hΩ'prod : Ω' ⊆ A ×ˢ B := fun ab hab ↦ Finset.mem_product.mpr
      ⟨((mem_gcdPairsGe_iff).mp (hΩ'sub hab)).1, ((mem_gcdPairsGe_iff).mp (hΩ'sub hab)).2.1⟩
    have hnot := not_counterexample_pos hX hY hD hδ0 hN.ne' hA hB hΩ'prod (by linarith)
      (fun ab hab ↦ ((mem_gcdPairsGe_iff).mp (hΩ'sub hab)).2.2) hval
    have hpow : (1000 : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right 1 _))
    have hrpow := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith : -2 - ε ≤ -2)
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hpow hrpow (by positivity) (by positivity))
      (by positivity : 0 ≤ X * Y / D ^ 2)]

/-- Specialization of `mainthm_pos` to `1 ≤ X, Y, D` and `D ≤ min X Y` at
`p₀ = smallPrimeThreshold ε`. -/
theorem mainthm_at_threshold {ε X Y D δ : ℝ} {A B : Finset ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hD : 1 ≤ D) :
    D ≤ min X Y → 0 < δ → δ ≤ 1 →
    (∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) →
    (∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y) →
    δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ) →
    (A.card : ℝ) * (B.card : ℝ) ≤
      (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
        δ ^ (-2 - ε) * (X * Y / D ^ 2) :=
  fun _ hδ0 hδ1 hA hB hsize ↦
    mainthm_pos hε0 hε1 (zero_lt_one.trans_le hX) (zero_lt_one.trans_le hY)
      (zero_lt_one.trans_le hD) hδ0 hδ1 hA hB hsize

/-- Extremal GCD bound on dyadic intervals: for every `ε ∈ (0, 1)`, there exists a prime
threshold `p₀ : ℕ` such that for all `X, Y, D ≥ 1` with `D ≤ min X Y`, all `δ ∈ (0, 1]`, and
all finite sets `A ⊂ [X, 2X]`, `B ⊂ [Y, 2Y]` with at least `δ |A| |B|` pairs `(a, b) ∈ A × B`
having `gcd(a, b) ≥ D`, we have
`|A| |B| ≤ 1000 ^ (1 + #smallPrimes(p₀, A ∪ B)) * δ ^ (-2 - ε) * (X * Y / D ^ 2)`. -/
theorem mainthm {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ p₀ : ℕ, ∀ {X Y D δ : ℝ} {A B : Finset ℕ},
      1 ≤ X → 1 ≤ Y → 1 ≤ D → D ≤ min X Y → 0 < δ → δ ≤ 1 →
      (∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) →
      (∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y) →
      δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ) →
      (A.card : ℝ) * (B.card : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes p₀ (A ∪ B)).card) *
          δ ^ (-2 - ε) * (X * Y / D ^ 2) :=
  ⟨smallPrimeThreshold ε, fun hX hY hD hDmin hδ0 hδ1 hA hB hsize ↦
    mainthm_at_threshold hε0 hε1 hX hY hD hDmin hδ0 hδ1 hA hB hsize⟩

end MainTheorem

section Remarks

private lemma card_smallPrimes_le (p₀ : ℕ) (S : Finset ℕ) : (smallPrimes p₀ S).card ≤ p₀ + 1 :=
  (Finset.card_le_card fun _ hp ↦ Finset.mem_Icc.mpr
    ⟨Nat.zero_le _, ((mem_smallPrimes_iff).mp hp).2⟩).trans_eq (by simp)

/-- Uniform constant bound: for every `ε ∈ (0, 1)`, there exists `C > 0` depending only on `ε`
such that `|A| |B| ≤ C * δ ^ (-2 - ε) * (X * Y / D ^ 2)` under the hypotheses of `mainthm`. -/
theorem mainthm_crude {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ {X Y D δ : ℝ} {A B : Finset ℕ},
      1 ≤ X → 1 ≤ Y → 1 ≤ D → D ≤ min X Y → 0 < δ → δ ≤ 1 →
      (∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) →
      (∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y) →
      δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ) →
      (A.card : ℝ) * (B.card : ℝ) ≤ C * δ ^ (-2 - ε) * (X * Y / D ^ 2) := by
  rcases mainthm hε0 hε1 with ⟨p₀, hp₀⟩
  refine ⟨(1000 : ℝ) ^ (1 + (p₀ + 1)), by positivity,
    fun {X Y D δ} {A B} hX hY hD hDmin hδ0 hδ1 hA hB hsize ↦ ?_⟩
  have hpow : (1000 : ℝ) ^ (1 + (smallPrimes p₀ (A ∪ B)).card) ≤ (1000 : ℝ) ^ (1 + (p₀ + 1)) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1000)
      (Nat.add_le_add_left (card_smallPrimes_le p₀ (A ∪ B)) 1)
  exact (hp₀ hX hY hD hDmin hδ0 hδ1 hA hB hsize).trans
    (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (by positivity))

/-- Diagonal single-set extremal GCD bound: when `A ⊂ [X, 2X]` satisfies
`δ |A| ^ 2 ≤ |gcdPairsGe A A D|` (`1 ≤ D ≤ X`, `0 < δ ≤ 1`), we have
`|A| ≤ C * δ ^ (-1 - ε) * (X / D)`. -/
theorem mainthm_diag {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ {X D δ : ℝ} {A : Finset ℕ},
      1 ≤ X → 1 ≤ D → D ≤ X → 0 < δ → δ ≤ 1 →
      (∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) →
      δ * (A.card : ℝ) * (A.card : ℝ) ≤ ((gcdPairsGe A A D).card : ℝ) →
      (A.card : ℝ) ≤ C * δ ^ (-1 - ε) * (X / D) := by
  rcases mainthm_crude hε0 hε1 with ⟨C₀, hC₀, hcrude⟩
  refine ⟨√C₀, Real.sqrt_pos.mpr hC₀, fun {X D δ} {A} hX hD hDX hδ0 hδ1 hA hsize ↦ ?_⟩
  have hbound := hcrude hX hX hD (le_min hDX hDX) hδ0 hδ1 hA hA hsize
  have hrp : (δ ^ ((-2 - ε) / 2)) ^ 2 = δ ^ (-2 - ε) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hδ0.le]; ring_nf
  have hsq : (A.card : ℝ) ^ 2 ≤ (√C₀ * δ ^ ((-2 - ε) / 2) * (X / D)) ^ 2 := by
    rw [sq, mul_pow, mul_pow, Real.sq_sqrt hC₀.le, hrp, div_pow, sq X]; exact hbound
  exact (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith)) (Real.sqrt_nonneg C₀))
      (by positivity))

private lemma mem_filter_dvd_Icc_bounds {X : ℝ} {D a : ℕ}
    (hX : 0 ≤ X) (ha : a ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (D ∣ ·)) :
    X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X := by
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨hlo, hhi⟩
  exact ⟨(Nat.le_ceil X).trans (by exact_mod_cast hlo),
    (by exact_mod_cast hhi : (a : ℝ) ≤ (⌊2 * X⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))⟩

private lemma mem_filter_dvd_Icc_of_mul {X : ℝ} {d k : ℕ} (hd : 1 ≤ d) (hX : 0 ≤ X)
    (hk : k ∈ Finset.Icc ⌈X / (d : ℝ)⌉₊ ⌊2 * (X / (d : ℝ))⌋₊) :
    k * d ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (d ∣ ·) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  have hkr1 : X / (d : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk1)
  have hkr2 : (k : ℝ) ≤ 2 * (X / (d : ℝ)) :=
    (by exact_mod_cast hk2 : (k : ℝ) ≤ (⌊2 * (X / (d : ℝ))⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hx1 : X ≤ ((k * d : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← div_mul_cancel₀ X hd_pos.ne']
    exact mul_le_mul_of_nonneg_right hkr1 hd_pos.le
  have hx2 : ((k * d : ℕ) : ℝ) ≤ 2 * X := by
    rw [Nat.cast_mul, ← show 2 * (X / (d : ℝ)) * (d : ℝ) = 2 * X by field_simp [hd_pos.ne']]
    exact mul_le_mul_of_nonneg_right hkr2 hd_pos.le
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hx1, Nat.le_floor hx2⟩, dvd_mul_left d k⟩

private lemma card_Icc_ceil_floor_gt {r : ℝ} (hr : 1 ≤ r) :
    r - 1 < ((Finset.Icc ⌈r⌉₊ ⌊2 * r⌋₊).card : ℝ) := by
  have hle : ⌈r⌉₊ ≤ ⌊2 * r⌋₊ + 1 := by
    exact_mod_cast (by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hr),
      Nat.sub_one_lt_floor (2 * r)] : (⌈r⌉₊ : ℝ) ≤ ⌊2 * r⌋₊ + 1)
  rw [Nat.card_Icc, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hr), Nat.sub_one_lt_floor (2 * r)]

private lemma card_filter_dvd_Icc_ge {X : ℝ} {D : ℕ} (hD : 1 ≤ D) (hDX : (D : ℝ) ≤ X) :
    (1 / 2 : ℝ) * (X / (D : ℝ)) ≤
      (((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (D ∣ ·)).card : ℝ) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD; have hX_pos : 0 < X := hD_pos.trans_le hDX
  let J := Finset.Icc ⌈X / (D : ℝ)⌉₊ ⌊2 * (X / (D : ℝ))⌋₊
  have hmaps : J.image (· * D) ⊆ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (D ∣ ·) := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact mem_filter_dvd_Icc_of_mul hD hX_pos.le hk
  have hinj : Set.InjOn (· * D) (J : Set ℕ) := fun _ _ _ _ hab ↦ mul_right_cancel₀ (by omega) hab
  have hJ_le : (J.card : ℝ) ≤ (((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (D ∣ ·)).card : ℝ) := by
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hmaps)
  refine le_trans ?_ hJ_le
  by_cases hr2 : X / (D : ℝ) < 2
  · have hmem2 : 2 ∈ J := Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by norm_num; exact hr2.le),
      Nat.le_floor (by norm_num; linarith [(one_le_div hD_pos).mpr hDX])⟩
    have h1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨2, hmem2⟩
    linarith
  · linarith [card_Icc_ceil_floor_gt ((one_le_div hD_pos).mpr hDX)]

/-- Sharpness at `δ = 1`: for integer `D ≥ 1` and `X, Y ≥ D`, the multiples
`A = {x ∈ [X, 2X] : D ∣ x}` and `B = {y ∈ [Y, 2Y] : D ∣ y}` satisfy `gcdPairsGe A B D = A ×ˢ B`
and `(1 / 4) * (X * Y / D ^ 2) ≤ |A| |B|`. -/
theorem tight_delta_one_example {X Y : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hDX : (D : ℝ) ≤ X) (hDY : (D : ℝ) ≤ Y) :
    let A : Finset ℕ := (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (D ∣ ·)
    let B : Finset ℕ := (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (D ∣ ·)
    (∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) ∧
    (∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y) ∧
    gcdPairsGe A B (D : ℝ) = A ×ˢ B ∧
    (1 / 4 : ℝ) * (X * Y / (D : ℝ) ^ 2) ≤ (A.card : ℝ) * (B.card : ℝ) := by
  intro A B
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hA_bd : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X := fun a ha ↦
    mem_filter_dvd_Icc_bounds (hD_pos.le.trans hDX) ha
  have hB_bd : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y := fun b hb ↦
    mem_filter_dvd_Icc_bounds (hD_pos.le.trans hDY) hb
  have hgcd_eq : gcdPairsGe A B (D : ℝ) = A ×ˢ B := by
    ext ⟨a, b⟩; rw [mem_gcdPairsGe_iff, Finset.mem_product]
    refine ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, ?_⟩⟩
    have ha_pos : 0 < a := Nat.cast_pos.mp (hD_pos.trans_le (hDX.trans (hA_bd a ha).1))
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos)
      (Nat.dvd_gcd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  refine ⟨hA_bd, hB_bd, hgcd_eq, ?_⟩
  rw [show (1 / 4 : ℝ) * (X * Y / (D : ℝ) ^ 2) =
    ((1 / 2 : ℝ) * (X / (D : ℝ))) * ((1 / 2 : ℝ) * (Y / (D : ℝ))) by ring]
  exact mul_le_mul (card_filter_dvd_Icc_ge hD hDX) (card_filter_dvd_Icc_ge hD hDY)
    (by have := hD_pos.le.trans hDY; positivity) (Nat.cast_nonneg _)

private lemma sum_Ico_inv_sub_le (L : ℕ) :
    ∑ n ∈ Finset.Ico 11 L, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 / 10 := by
  by_cases hL : 11 ≤ L
  · suffices h : ∀ k : ℕ, ∑ n ∈ Finset.Ico 11 (11 + k),
        (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 / 10 - 1 / ((11 + k : ℕ) - 1 : ℝ) by
      have hk := h (L - 11); rw [show 11 + (L - 11) = L by omega] at hk; rw [hk]
      have h11 : (11 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < (L : ℝ) - 1)]
    intro k; induction k with
    | zero => norm_num
    | succ k ih => rw [show 11 + (k + 1) = (11 + k) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega), ih]; push_cast; ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num

private lemma card_filter_dvd_Icc_prime_le (M₁ M₂ p : ℕ) (hM₁ : 1 ≤ M₁) (hp : 1 ≤ p) :
    (((Finset.Icc M₁ M₂).filter (p ∣ ·)).card : ℝ) ≤
      ((Finset.Icc M₁ M₂).card : ℝ) / (p : ℝ) + 1 := by
  by_cases hM : M₁ ≤ M₂
  · have hsub : (Finset.Icc M₁ M₂).filter (p ∣ ·) ⊆
        (Finset.Ioc ((M₁ - 1) / p) (M₂ / p)).image (p * ·) := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huI, k, rfl⟩
      have h1 : (M₁ - 1) / p < k := by
        have hmul := Nat.mul_div_le (M₁ - 1) p; by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left p hle; have := (Finset.mem_Icc.mp huI).1; omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Ioc.mpr ⟨h1,
        (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp huI).2)⟩, rfl⟩
    have hcard : ((Finset.Icc M₁ M₂).filter (p ∣ ·)).card ≤ M₂ / p - (M₁ - 1) / p :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Nat.card_Ioc _ _))
    have hL_eq : ((Finset.Icc M₁ M₂).card : ℝ) = (M₂ : ℝ) - ((M₁ - 1 : ℕ) : ℝ) := by
      rw [Nat.card_Icc, show M₂ + 1 - M₁ = M₂ - (M₁ - 1) by omega, Nat.cast_sub (by omega)]
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hlo : (((M₁ - 1 : ℕ) : ℝ) / (p : ℝ)) - 1 < (((M₁ - 1) / p : ℕ) : ℝ) := by
      have h1 : M₁ - 1 < p * ((M₁ - 1) / p + 1) := by
        have := Nat.div_add_mod (M₁ - 1) p; have := Nat.mod_lt (M₁ - 1) hp; nlinarith
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hpR]; exact_mod_cast h1.trans_eq (mul_comm p _)
    have hR : (((Finset.Icc M₁ M₂).filter (p ∣ ·)).card : ℝ) ≤
        (M₂ : ℝ) / (p : ℝ) - (((M₁ - 1) / p : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcard
      rw [Nat.cast_sub (Nat.div_le_div_right (by omega))] at this
      linarith [(Nat.cast_div_le : ((M₂ / p : ℕ) : ℝ) ≤ (M₂ : ℝ) / (p : ℝ))]
    rw [hL_eq, sub_div]; linarith
  · simp [Finset.Icc_eq_empty hM]

private lemma card_coprime_pairs_Icc_ge {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁)
    (hL : 1000 ≤ (Finset.Icc M₁ M₂).card) :
    (1 / 16 : ℝ) * ((Finset.Icc M₁ M₂).card : ℝ) ^ 2 ≤
      ((((Finset.Icc M₁ M₂) ×ˢ (Finset.Icc M₁ M₂)).filter
        fun uv ↦ Nat.Coprime uv.1 uv.2).card : ℝ) := by
  let I := Finset.Icc M₁ M₂; let L : ℕ := I.card; let Psmall : Finset ℕ := {2, 3, 5, 7}
  have hM : M₁ ≤ M₂ := by
    by_contra hgt; rw [Finset.Icc_eq_empty hgt, Finset.card_empty] at hL; omega
  have hcov : (I ×ˢ I).filter (fun uv ↦ ¬ Nat.Coprime uv.1 uv.2) ⊆ I.image (fun u ↦ (u, u)) ∪
      Psmall.biUnion (fun p ↦ I.filter (p ∣ ·) ×ˢ I.filter (p ∣ ·)) ∪
      (Finset.Ico 11 L).biUnion (fun p ↦ I.filter (p ∣ ·) ×ˢ I.filter (p ∣ ·)) := by
    intro uv huv; rcases Finset.mem_filter.mp huv with ⟨huvP, hncop⟩
    rcases Finset.mem_product.mp huvP with ⟨huI, hvI⟩
    by_cases heq : uv.1 = uv.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨uv.1, huI, Prod.ext rfl heq⟩))
    · let p := (Nat.gcd uv.1 uv.2).minFac; have hp : p.Prime := Nat.minFac_prime hncop
      have hpu : p ∣ uv.1 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left uv.1 uv.2)
      have hpv : p ∣ uv.2 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right uv.1 uv.2)
      have hmem : uv ∈ I.filter (p ∣ ·) ×ˢ I.filter (p ∣ ·) := Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨huI, hpu⟩, Finset.mem_filter.mpr ⟨hvI, hpv⟩⟩
      by_cases hp11 : 11 ≤ p
      · have := Finset.mem_Icc.mp huI; have := Finset.mem_Icc.mp hvI
        have hL_eq : L = M₂ + 1 - M₁ := Nat.card_Icc M₁ M₂
        have hp_lt : p < L := by
          rcases lt_or_gt_of_ne heq with h | h
          · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hpv hpu); omega
          · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hpu hpv); omega
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ico.mpr ⟨hp11, hp_lt⟩, hmem⟩)
      · by_cases hp_sm : p ∈ Psmall
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, hp_sm, hmem⟩))
        · exfalso; have hp2 := hp.two_le; simp only [Psmall, mem_insert, mem_singleton] at hp_sm
          rcases (by omega : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10) with h | h | h | h | h <;>
            exact absurd (h ▸ hp) (by decide)
  have h1000 : (1000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hdiag_card : ((I.image fun u ↦ (u, u)).card : ℝ) ≤ (1 / 1000 : ℝ) * (L : ℝ) ^ 2 := by
    have : ((I.image fun u ↦ (u, u)).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast Finset.card_image_le
    nlinarith
  have hsmall_sum : ∑ p ∈ Psmall, ((I.filter (p ∣ ·) ×ˢ I.filter (p ∣ ·)).card : ℝ) ≤
      (1 / 2 : ℝ) * (L : ℝ) ^ 2 := by
    have hterm : ∀ p ∈ Psmall, ((I.filter (p ∣ ·) ×ˢ I.filter (p ∣ ·)).card : ℝ) ≤
        (L : ℝ) ^ 2 * (1 / (p : ℝ) + 1 / 1000) ^ 2 := fun p hp ↦ by
      have hp1 : 1 ≤ p := by rcases (by simpa [Psmall] using hp :
        p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) with rfl | rfl | rfl | rfl <;> omega
      have h1 := card_filter_dvd_Icc_prime_le M₁ M₂ p hM₁ hp1; rw [div_eq_mul_one_div] at h1
      have hSp : ((I.filter (p ∣ ·)).card : ℝ) ≤ (L : ℝ) * (1 / (p : ℝ) + 1 / 1000) := by linarith
      rw [Finset.card_product, Nat.cast_mul, ← sq]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hSp 2).trans_eq (by ring)
    have hnum : ∑ p ∈ Psmall, (1 / (p : ℝ) + 1 / 1000) ^ 2 ≤ 1 / 2 := by norm_num [Psmall]
    refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
    nlinarith [sq_nonneg (L : ℝ)]
  have hlarge_sum : ∑ p ∈ Finset.Ico 11 L, ((I.filter (p ∣ ·) ×ˢ I.filter (p ∣ ·)).card : ℝ) ≤
      (2 / 5 : ℝ) * (L : ℝ) ^ 2 := by
    have hterm : ∀ p ∈ Finset.Ico 11 L, ((I.filter (p ∣ ·) ×ˢ I.filter (p ∣ ·)).card : ℝ) ≤
        4 * (L : ℝ) ^ 2 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := fun p hp ↦ by
      rcases Finset.mem_Ico.mp hp with ⟨hp11, hpL⟩
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp11R : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
      have hdiv_ge : 1 ≤ (L : ℝ) / (p : ℝ) := (one_le_div hpR).mpr (by exact_mod_cast hpL.le)
      have hSp : ((I.filter (p ∣ ·)).card : ℝ) ≤ 2 * ((L : ℝ) / (p : ℝ)) := by
        linarith [card_filter_dvd_Icc_prime_le M₁ M₂ p hM₁ (by omega)]
      have hinv_le : 1 / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
        rw [div_sub_div _ _ (by linarith) hpR.ne', one_mul, mul_one, sub_sub_cancel]
        exact one_div_le_one_div_of_le (mul_pos (by linarith) hpR)
          (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hpR.le)
      rw [Finset.card_product, Nat.cast_mul, ← sq]
      exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) hSp 2).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hinv_le (by positivity))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]; nlinarith [sum_Ico_inv_sub_le L, sq_nonneg (L : ℝ)]
  have hcov_R : (((I ×ˢ I).filter fun uv ↦ ¬ Nat.Coprime uv.1 uv.2).card : ℝ) ≤
      (15 / 16 : ℝ) * (L : ℝ) ^ 2 := by
    have hle : ((I ×ˢ I).filter fun uv ↦ ¬ Nat.Coprime uv.1 uv.2).card ≤
        (I.image fun u ↦ (u, u)).card +
        (∑ p ∈ Psmall, (I.filter (p ∣ ·) ×ˢ I.filter (p ∣ ·)).card) +
        (∑ p ∈ Finset.Ico 11 L, (I.filter (p ∣ ·) ×ˢ I.filter (p ∣ ·)).card) :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (add_le_add
        ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le))
        Finset.card_biUnion_le))
    have hR0 := (Nat.cast_le (α := ℝ)).mpr hle
    push_cast at hR0; nlinarith [sq_nonneg (L : ℝ)]
  have hsplit_R : (((I ×ˢ I).filter fun uv ↦ Nat.Coprime uv.1 uv.2).card : ℝ) +
      (((I ×ˢ I).filter fun uv ↦ ¬ Nat.Coprime uv.1 uv.2).card : ℝ) = (L : ℝ) ^ 2 := by
    have hnat :=
      Finset.card_filter_add_card_filter_not (s := I ×ˢ I) (fun uv ↦ Nat.Coprime uv.1 uv.2)
    rw [Finset.card_product, ← sq] at hnat; exact_mod_cast hnat
  linarith

/-- Sharpness construction for `0 < δ ≤ 1`: for `D ≥ δ⁻¹` and `X ≥ 10000 * (D / δ)`, setting
`D₀ = ⌊δ * D⌋₊` and `A = {x ∈ [X, 2X] : D₀ ∣ x}` yields `|A| ^ 2 ≥ (1 / 4) δ ^ (-2) X ^ 2 / D ^ 2`
and `|gcdPairsGe A A D| ≥ c * δ * |A| ^ 2` for an absolute constant `c > 0`. -/
theorem tight_delta_lt_one_example :
    ∃ c > 0, ∀ {δ D X : ℝ},
      0 < δ → δ ≤ 1 → δ⁻¹ ≤ D → 10000 * (D / δ) ≤ X →
      let D₀ : ℕ := ⌊δ * D⌋₊
      let A : Finset ℕ := (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (D₀ ∣ ·)
      (∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) ∧
      (1 / 4 : ℝ) * δ ^ (-2 : ℝ) * (X ^ 2 / D ^ 2) ≤ (A.card : ℝ) ^ 2 ∧
      c * δ * (A.card : ℝ) ^ 2 ≤ ((gcdPairsGe A A D).card : ℝ) := by
  refine ⟨1 / 4096, by norm_num, ?_⟩; intro δ D X hδ0 hδ1 hDδ hX D₀ A
  have hD_pos : 0 < D := (inv_pos.mpr hδ0).trans_le hDδ
  have hD₀ : 1 ≤ D₀ := Nat.floor_pos.mpr
    ((mul_inv_cancel₀ hδ0.ne').symm.trans_le (mul_le_mul_of_nonneg_left hDδ hδ0.le))
  have hD₀_ne : D₀ ≠ 0 := Nat.ne_of_gt hD₀; have hD₀_pos : (0 : ℝ) < D₀ := Nat.cast_pos.mpr hD₀
  have hD₀_le : (D₀ : ℝ) ≤ δ * D := Nat.floor_le (by positivity)
  have hD₀_1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀
  have hδD_lt : δ * D < 2 * (D₀ : ℝ) := by linarith [Nat.lt_floor_add_one (δ * D)]
  have hD₀_le_D : (D₀ : ℝ) ≤ D := hD₀_le.trans (mul_le_of_le_one_left hD_pos.le hδ1)
  have hD_le_Dδ : D ≤ D / δ := le_div_self hD_pos.le hδ0 hδ1
  have hD₀_le_X : (D₀ : ℝ) ≤ X := by linarith
  have hX_pos : 0 < X := hD₀_pos.trans_le hD₀_le_X
  have hA_sq : (1 / 4 : ℝ) * δ ^ (-2 : ℝ) * (X ^ 2 / D ^ 2) ≤ (A.card : ℝ) ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * (X / (δ * D)) ≤ (A.card : ℝ) := by
      have := div_le_div_of_nonneg_left hX_pos.le hD₀_pos hD₀_le
      linarith [card_filter_dvd_Icc_ge hD₀ hD₀_le_X]
    have hinv : δ ^ (-2 : ℝ) = (δ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hδ0.le, Real.rpow_natCast]
    exact (pow_le_pow_left₀ (by positivity) hhalf 2).trans_eq' (by rw [hinv]; ring)
  let K : ℕ := ⌈D / (D₀ : ℝ)⌉₊
  have hK1 : 1 ≤ K := by exact_mod_cast ((one_le_div hD₀_pos).mpr hD₀_le_D).trans (Nat.le_ceil _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hDK : D ≤ (D₀ : ℝ) * (K : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hD₀_pos).mp (Nat.le_ceil _)
  have hK_lt : (K : ℝ) < 4 / δ := by
    have h1 : D / (D₀ : ℝ) < 2 / δ := by rw [div_lt_div_iff₀ hD₀_pos hδ0]; linarith
    have h2 : 1 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have h3 : 2 / δ + 2 / δ = 4 / δ := by ring
    linarith [Nat.ceil_lt_add_one (show 0 ≤ D / (D₀ : ℝ) by positivity)]
  let Dset : Finset ℕ := Finset.Icc K (2 * K - 1)
  let Iof : ℕ → Finset ℕ := fun d ↦
    Finset.Icc ⌈X / ((D₀ * d : ℕ) : ℝ)⌉₊ ⌊2 * (X / ((D₀ * d : ℕ) : ℝ))⌋₊
  let Pof : ℕ → Finset (ℕ × ℕ) := fun d ↦
    (Iof d ×ˢ Iof d).filter fun uv ↦ Nat.Coprime uv.1 uv.2
  let f : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun ⟨d, uv⟩ ↦ (D₀ * d * uv.1, D₀ * d * uv.2)
  have hS_maps : (Dset.sigma Pof).image f ⊆ gcdPairsGe A A D := fun ab hab ↦ by
    rcases Finset.mem_image.mp hab with ⟨⟨d, ⟨u, v⟩⟩, hmem, rfl⟩
    rcases Finset.mem_sigma.mp hmem with ⟨hd, huv⟩
    have hd_lo : K ≤ d := (Finset.mem_Icc.mp hd).1
    rcases Finset.mem_filter.mp huv with ⟨huvI, hcop⟩
    rcases Finset.mem_product.mp huvI with ⟨huI, hvI⟩
    have hmemA : ∀ w ∈ Iof d, D₀ * d * w ∈ A := fun w hw ↦ by
      rw [mul_comm (D₀ * d) w]
      have h1 := mem_filter_dvd_Icc_of_mul (Nat.mul_pos hD₀ (hK1.trans hd_lo)) hX_pos.le hw
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp h1).1, dvd_mul_of_dvd_right (dvd_mul_right D₀ d) w⟩
    exact (mem_gcdPairsGe_iff).mpr ⟨hmemA u huI, hmemA v hvI, by
      rw [Nat.gcd_mul_left, hcop, mul_one, Nat.cast_mul]
      exact hDK.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd_lo) hD₀_pos.le)⟩
  have hS_inj : Set.InjOn f (Dset.sigma Pof : Set (Σ _ : ℕ, ℕ × ℕ)) := by
    intro ⟨d₁, ⟨u₁, v₁⟩⟩ h1 ⟨d₂, ⟨u₂, v₂⟩⟩ h2 heq
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h1) with ⟨hd₁, huv₁⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h2) with ⟨_, huv₂⟩
    have hfst : D₀ * d₁ * u₁ = D₀ * d₂ * u₂ := congrArg Prod.fst heq
    have hsnd : D₀ * d₁ * v₁ = D₀ * d₂ * v₂ := congrArg Prod.snd heq
    have hgcd_eq : D₀ * d₁ = D₀ * d₂ := by
      have h := congrArg₂ Nat.gcd hfst hsnd
      rwa [Nat.gcd_mul_left, (Finset.mem_filter.mp huv₁).2, mul_one,
        Nat.gcd_mul_left, (Finset.mem_filter.mp huv₂).2, mul_one] at h
    have hd1 : 1 ≤ d₁ := hK1.trans (Finset.mem_Icc.mp hd₁).1
    have hd_eq : d₁ = d₂ := mul_left_cancel₀ hD₀_ne hgcd_eq; subst hd_eq
    have hDd0 : D₀ * d₁ ≠ 0 := Nat.mul_ne_zero hD₀_ne (by omega)
    rw [mul_left_cancel₀ hDd0 hfst, mul_left_cancel₀ hDd0 hsnd]
  have hP_bd : ∀ d ∈ Dset, (1 / 256 : ℝ) * (X / ((D₀ : ℝ) * (K : ℝ))) ^ 2 ≤
      ((Pof d).card : ℝ) := fun d hd ↦ by
    rcases Finset.mem_Icc.mp hd with ⟨hd_lo, hd_hi⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hK1.trans hd_lo)
    have hd_lt : (d : ℝ) < 8 / δ := by
      have : (d : ℝ) + 1 ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ 2 * K)
      have : 2 * (4 / δ) = 8 / δ := by ring
      linarith
    have hDd_pos : (0 : ℝ) < ((D₀ * d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hD₀ (hK1.trans hd_lo))
    have hDd_lt : ((D₀ * d : ℕ) : ℝ) < 8 * D := by
      rw [Nat.cast_mul]; calc (D₀ : ℝ) * (d : ℝ) < (D₀ : ℝ) * (8 / δ) :=
          mul_lt_mul_of_pos_left hd_lt hD₀_pos
        _ ≤ (δ * D) * (8 / δ) := mul_le_mul_of_nonneg_right hD₀_le (by positivity)
        _ = 8 * D := by field_simp [hδ0.ne']
    let R : ℝ := X / ((D₀ * d : ℕ) : ℝ)
    have hR_gt : 1250 < R := by
      have : 10000 * D ≤ X := by linarith
      dsimp [R]; rw [lt_div_iff₀ hDd_pos]; linarith
    have hI_gt : R - 1 < ((Iof d).card : ℝ) := card_Icc_ceil_floor_gt (by linarith)
    have hI_ge_R : (1 / 4 : ℝ) * (X / ((D₀ : ℝ) * (K : ℝ))) ≤ ((Iof d).card : ℝ) := by
      have h2 : (1 / 2 : ℝ) * (X / ((D₀ : ℝ) * (K : ℝ))) ≤ R := by
        rw [show (1 / 2 : ℝ) * (X / ((D₀ : ℝ) * K)) = X / ((D₀ : ℝ) * (2 * K)) by ring]
        dsimp [R]; rw [Nat.cast_mul]
        exact div_le_div_of_nonneg_left hX_pos.le (mul_pos hD₀_pos hd_pos)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : d ≤ 2 * K)) hD₀_pos.le)
      linarith
    have hcop : (1 / 16 : ℝ) * ((Iof d).card : ℝ) ^ 2 ≤ ((Pof d).card : ℝ) :=
      card_coprime_pairs_Icc_ge (M₂ := ⌊2 * R⌋₊)
        (by exact_mod_cast ((by linarith : (1 : ℝ) ≤ R).trans (Nat.le_ceil R)))
        (by exact_mod_cast (by linarith : (1000 : ℝ) ≤ ((Iof d).card : ℝ)))
    have hsq := pow_le_pow_left₀ (by positivity) hI_ge_R 2; nlinarith
  have hgcd_card : (1 / 256 : ℝ) * (X / (D₀ : ℝ)) ^ 2 / (K : ℝ) ≤
      ((gcdPairsGe A A D).card : ℝ) := by
    have hS_le : ((Dset.sigma Pof).card : ℝ) ≤ ((gcdPairsGe A A D).card : ℝ) := by
      exact_mod_cast
        (Finset.card_image_of_injOn hS_inj).symm.le.trans (Finset.card_le_card hS_maps)
    have hDset_card : Dset.card = K := by dsimp [Dset]; rw [Nat.card_Icc]; omega
    calc (1 / 256 : ℝ) * (X / (D₀ : ℝ)) ^ 2 / (K : ℝ)
        = ∑ _d ∈ Dset, ((1 / 256 : ℝ) * (X / ((D₀ : ℝ) * (K : ℝ))) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hDset_card]; field_simp [hK_pos.ne']
      _ ≤ ∑ d ∈ Dset, ((Pof d).card : ℝ) := Finset.sum_le_sum hP_bd
      _ ≤ ((gcdPairsGe A A D).card : ℝ) := by
          rw [← Nat.cast_sum, ← Finset.card_sigma]; exact hS_le
  have hA_sq_upper : (1 / 4 : ℝ) * (A.card : ℝ) ^ 2 ≤ (X / (D₀ : ℝ)) ^ 2 := by
    have hpr := card_filter_dvd_Icc_prime_le ⌈X⌉₊ ⌊2 * X⌋₊ D₀ (Nat.ceil_pos.mpr hX_pos) hD₀
    have hle_c : ⌈X⌉₊ ≤ ⌊2 * X⌋₊ + 1 := by exact_mod_cast (by
      linarith [hD₀_1.trans hD₀_le_X, Nat.ceil_lt_add_one hX_pos.le,
        Nat.sub_one_lt_floor (2 * X)] : (⌈X⌉₊ : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) + 1)
    have hIcc_le : ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).card : ℝ) ≤ X + 1 := by
      rw [Nat.card_Icc, Nat.cast_sub hle_c, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil X, Nat.floor_le (by positivity : 0 ≤ 2 * X)]
    have hdiv := div_le_div_of_nonneg_right hIcc_le hD₀_pos.le
    have hmul : ((X + 1) / (D₀ : ℝ) + 1) * (D₀ : ℝ) ≤ (2 * (X / (D₀ : ℝ))) * (D₀ : ℝ) := by
      field_simp [hD₀_pos.ne']; linarith
    have hA_le : (A.card : ℝ) ≤ 2 * (X / (D₀ : ℝ)) := by
      linarith [le_of_mul_le_mul_right hmul hD₀_pos]
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le 2]
  have hK_inv : δ / 4 ≤ 1 / (K : ℝ) := by
    have hδK : δ * (K : ℝ) < 4 := by
      have h1 := mul_lt_mul_of_pos_left hK_lt hδ0; rwa [mul_div_cancel₀ _ hδ0.ne'] at h1
    rw [div_le_div_iff₀ (by norm_num) hK_pos]; linarith
  refine ⟨fun a ha ↦ mem_filter_dvd_Icc_bounds hX_pos.le ha, hA_sq, ?_⟩
  calc (1 / 4096 : ℝ) * δ * (A.card : ℝ) ^ 2
      = (1 / 256 : ℝ) * ((1 / 4 : ℝ) * (A.card : ℝ) ^ 2) * (δ / 4) := by ring
    _ ≤ (1 / 256 : ℝ) * (X / (D₀ : ℝ)) ^ 2 * (1 / (K : ℝ)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hA_sq_upper (by norm_num)) hK_inv
        (by positivity) (by positivity)
    _ ≤ ((gcdPairsGe A A D).card : ℝ) := by convert hgcd_card using 1; ring

/-- Gap-separation bound for `A = B`, `X = Y`, `δ = 1`: if `A ⊂ [X, 2X]` with `1 ≤ D ≤ X`
and `D ≤ gcd(a, b)` for all `a, b ∈ A`, then `|A| ≤ 2 * (X / D)`. -/
theorem chase_diag_delta_one {X D : ℝ} {A : Finset ℕ}
    (_hX : 1 ≤ X) (hD : 1 ≤ D) (hDX : D ≤ X)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hgcd : ∀ a ∈ A, ∀ b ∈ A, D ≤ (Nat.gcd a b : ℝ)) :
    (A.card : ℝ) ≤ 2 * (X / D) := by
  have hD_pos : 0 < D := zero_lt_one.trans_le hD; let f : ℕ → ℕ := fun a ↦ ⌊((a : ℝ) - X) / D⌋₊
  have hlt_mono : ∀ x ∈ A, ∀ y ∈ A, x < y → f x < f y := fun x hx y hy hxy ↦ by
    have hsub_cast : ((y - x : ℕ) : ℝ) = (y : ℝ) - (x : ℝ) := Nat.cast_sub hxy.le
    have hdvd_nat : Nat.gcd x y ≤ y - x := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
      (Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y))
    have hD_le : D ≤ (y : ℝ) - (x : ℝ) :=
      (hgcd x hx y hy).trans (hsub_cast ▸ (by exact_mod_cast hdvd_nat))
    have hx_nn : 0 ≤ ((x : ℝ) - X) / D := div_nonneg (by linarith [(hA x hx).1]) hD_pos.le
    have hstep : ((x : ℝ) - X) / D + 1 ≤ ((y : ℝ) - X) / D := by
      rw [div_add_one hD_pos.ne', div_le_div_iff_of_pos_right hD_pos]; linarith
    exact Nat.lt_of_succ_le (Nat.le_floor (by rw [Nat.cast_succ]; linarith [Nat.floor_le hx_nn]))
  have hinj : Set.InjOn f (A : Set ℕ) := fun a ha b hb hab ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (hlt_mono a ha b hb h).ne
    · rfl
    · exact absurd hab.symm (hlt_mono b hb a ha h).ne
  have himg : A.image f ⊆ Finset.range (⌊X / D⌋₊ + 1) := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(hA a ha).2]) hD_pos.le)))
  have hcard : (A.card : ℝ) ≤ (⌊X / D⌋₊ : ℝ) + 1 := by
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans
      ((Finset.card_le_card himg).trans_eq (Finset.card_range _))
  linarith [(one_le_div hD_pos).mpr hDX, Nat.floor_le (show 0 ≤ X / D by positivity)]

end Remarks

section PrefixIntervalsAndWitness

private lemma sum_range_two_pow_log_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ i ∈ Finset.range (Nat.log 2 ⌊X⌋₊ + 1), (2 : ℝ) ^ i ≤ 2 * X := by
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ i ≤ 2 * (2 : ℝ) ^ k :=
    Nat.rec (by norm_num) fun k ih ↦ by
      rw [Nat.succ_eq_add_one, Finset.sum_range_succ]; linarith [pow_succ' (2 : ℝ) k]
  have h1 : (2 : ℝ) ^ Nat.log 2 ⌊X⌋₊ ≤ (⌊X⌋₊ : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hX).ne'
  exact (hsum _).trans (by linarith [Nat.floor_le (zero_le_one.trans hX)])

private lemma mem_dyadic_filter_bounds {S : Finset ℕ} {i a : ℕ}
    (hS : ∀ x ∈ S, 1 ≤ (x : ℝ)) (ha : a ∈ S.filter (Nat.log 2 · = i)) :
    (2 : ℝ) ^ i ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * (2 : ℝ) ^ i := by
  rcases Finset.mem_filter.mp ha with ⟨haS, hlog⟩
  have ha1 : 1 ≤ a := by exact_mod_cast hS a haS
  refine ⟨by exact_mod_cast (hlog ▸ Nat.pow_log_le_self 2 (by omega)), ?_⟩
  have hhi : (a : ℝ) < (2 : ℝ) ^ (i + 1) := by
    exact_mod_cast (hlog ▸ Nat.lt_pow_succ_log_self (by norm_num) a)
  linarith [show (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i by rw [pow_succ']]

/-- Prefix-interval extremal GCD bound on `[1, X]` and `[1, Y]`: via dyadic decomposition into
`[2^i, 2^(i+1)]` and `[2^j, 2^(j+1)]` together with `mainthm_pos` and discrete Hölder's
inequality, for every `ε ∈ (0, 1)` there exists `C > 0` such that any `A ⊂ [1, X]`, `B ⊂ [1, Y]`
with at least `δ |A| |B|` pairs `(a, b) ∈ A × B` having `gcd(a, b) ≥ D` satisfies
`|A| |B| ≤ C * δ ^ (-2 - ε) * (X * Y / D ^ 2)`. -/
theorem mainthm_prefix_intervals {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ {X Y D δ : ℝ} {A B : Finset ℕ},
      1 ≤ X → 1 ≤ Y → 1 ≤ D → D ≤ min X Y → 0 < δ → δ ≤ 1 →
      (∀ a ∈ A, 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ X) →
      (∀ b ∈ B, 1 ≤ (b : ℝ) ∧ (b : ℝ) ≤ Y) →
      δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ) →
      (A.card : ℝ) * (B.card : ℝ) ≤ C * δ ^ (-2 - ε) * (X * Y / D ^ 2) := by
  let p₀ := smallPrimeThreshold ε; let C₁ : ℝ := (1000 : ℝ) ^ (1 + (p₀ + 1))
  refine ⟨4 * C₁, by positivity, fun {X Y D δ} {A B} hX hY hD _hDmin hδ0 hδ1 hA hB hsize ↦ ?_⟩
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  by_cases hAB0 : A.card = 0 ∨ B.card = 0
  · rcases hAB0 with h0 | h0 <;>
      [rw [h0, Nat.cast_zero, zero_mul]; rw [h0, Nat.cast_zero, mul_zero]] <;> positivity
  push Not at hAB0
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := mul_pos
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB0.1)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB0.2))
  let I : Finset ℕ := Finset.range (Nat.log 2 ⌊X⌋₊ + 1)
  let J : Finset ℕ := Finset.range (Nat.log 2 ⌊Y⌋₊ + 1)
  let Af : ℕ → Finset ℕ := fun i ↦ A.filter (Nat.log 2 · = i)
  let Bf : ℕ → Finset ℕ := fun j ↦ B.filter (Nat.log 2 · = j)
  let Ωf : ℕ × ℕ → Finset (ℕ × ℕ) := fun ij ↦ gcdPairsGe (Af ij.1) (Bf ij.2) D
  have hA_sum : (A.card : ℝ) = ∑ i ∈ I, ((Af i).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise fun a ha ↦ Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor (hA a ha).2))))
  have hB_sum : (B.card : ℝ) = ∑ j ∈ J, ((Bf j).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise fun b hb ↦ Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor (hB b hb).2))))
  have hΩ_sum : ((gcdPairsGe A B D).card : ℝ) = ∑ ij ∈ I ×ˢ J, ((Ωf ij).card : ℝ) := by
    have hmaps : Set.MapsTo (fun ab : ℕ × ℕ ↦ (Nat.log 2 ab.1, Nat.log 2 ab.2))
        (gcdPairsGe A B D : Set (ℕ × ℕ)) ((I ×ˢ J : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
      fun ab hab ↦ by
        rw [Finset.mem_coe, mem_gcdPairsGe_iff] at hab
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.log_mono_right (b := 2) (Nat.le_floor (hA ab.1 hab.1).2))), Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (Nat.le_floor (hB ab.2 hab.2.1).2)))⟩)
    exact_mod_cast ((Finset.card_eq_sum_card_fiberwise hmaps).trans (Finset.sum_congr rfl
      fun ⟨i, j⟩ _ ↦ congrArg Finset.card (by ext ⟨a, b⟩; simp only [Finset.mem_filter,
        mem_gcdPairsGe_iff, Ωf, Af, Bf, Prod.mk.injEq]; tauto)))
  let q : ℝ := 2 + ε; let q' : ℝ := (2 + ε) / (1 + ε)
  have hq_pos : 0 < q := add_pos zero_lt_two hε0; have hq'_pos : 0 < q' := by positivity
  have hsum_inv : 1 / q + 1 / q' = 1 := by simpa [q, q', one_div] using conjExponent_two_add hε0
  have hpq : q.HolderConjugate q' :=
    (Real.holderConjugate_iff).mpr ⟨by linarith, by simpa [one_div] using hsum_inv⟩
  let f : ℕ × ℕ → ℝ := fun ij ↦ if (Ωf ij).Nonempty then
    (((Ωf ij).card : ℝ) / (((Af ij.1).card : ℝ) * ((Bf ij.2).card : ℝ))) *
      (((Af ij.1).card : ℝ) * ((Bf ij.2).card : ℝ)) ^ (1 / q) else 0
  let g : ℕ × ℕ → ℝ := fun ij ↦ (((Af ij.1).card : ℝ) * ((Bf ij.2).card : ℝ)) ^ (1 / q')
  have hne_pos : ∀ ij, (Ωf ij).Nonempty →
      (0 : ℝ) < ((Af ij.1).card : ℝ) * ((Bf ij.2).card : ℝ) := fun ij ⟨⟨a, b⟩, hab⟩ ↦
    have habm := (mem_gcdPairsGe_iff).mp hab
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, habm.1⟩))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨b, habm.2.1⟩))
  have hfg_eq : ∀ ij ∈ I ×ˢ J, f ij * g ij = ((Ωf ij).card : ℝ) := fun ij _ ↦ by
    by_cases hne : (Ωf ij).Nonempty
    · have hv_pos := hne_pos ij hne
      dsimp [f, g]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h), mul_assoc,
        ← Real.rpow_add hv_pos, hsum_inv, Real.rpow_one, div_mul_cancel₀ _ hv_pos.ne']
    · dsimp [f, g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul,
        Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
  have hf_pow_le : ∀ ij ∈ I ×ˢ J, f ij ^ q ≤ C₁ * ((2 : ℝ) ^ ij.1 * (2 : ℝ) ^ ij.2 / D ^ 2) := by
    intro ij _
    by_cases hne : (Ωf ij).Nonempty
    · have hu_pos : (0 : ℝ) < ((Ωf ij).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hv_pos := hne_pos ij hne
      let δij : ℝ := ((Ωf ij).card : ℝ) / (((Af ij.1).card : ℝ) * ((Bf ij.2).card : ℝ))
      have hδij_pos : 0 < δij := div_pos hu_pos hv_pos
      have hδij_le : δij ≤ 1 := by
        rw [div_le_one hv_pos]
        exact_mod_cast (Finset.card_le_card (fun xy hxy ↦ by
          rw [mem_gcdPairsGe_iff] at hxy; exact Finset.mem_product.mpr ⟨hxy.1, hxy.2.1⟩)).trans_eq
          (Finset.card_product _ _)
      have hmain_ij := mainthm_pos hε0 hε1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ ij.1)
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ ij.2) hD_pos hδij_pos hδij_le
        (fun x hx ↦ mem_dyadic_filter_bounds (fun z hz ↦ (hA z hz).1) hx)
        (fun y hy ↦ mem_dyadic_filter_bounds (fun z hz ↦ (hB z hz).1) hy)
        (by dsimp [δij]; rw [mul_assoc, div_mul_cancel₀ _ hv_pos.ne'])
      have hmain_C₁ : ((Af ij.1).card : ℝ) * ((Bf ij.2).card : ℝ) ≤
          C₁ * δij ^ (-q) * ((2 : ℝ) ^ ij.1 * (2 : ℝ) ^ ij.2 / D ^ 2) := hmain_ij.trans (by
        rw [show (-2 - ε : ℝ) = -q by dsimp [q]; ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
          (by norm_num : (1 : ℝ) ≤ 1000) (Nat.add_le_add_left (card_smallPrimes_le p₀ _) 1))
          (Real.rpow_nonneg hδij_pos.le _)) (by positivity))
      have hfq_eq : f ij ^ q = δij ^ q * (((Af ij.1).card : ℝ) * ((Bf ij.2).card : ℝ)) := by
        dsimp [f, δij]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h),
          Real.mul_rpow hδij_pos.le (by positivity), ← Real.rpow_mul hv_pos.le,
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_left hmain_C₁ (Real.rpow_nonneg hδij_pos.le q)
      rw [hfq_eq]; refine hmul.trans_eq ?_
      rw [show δij ^ q * (C₁ * δij ^ (-q) * ((2 : ℝ) ^ ij.1 * (2 : ℝ) ^ ij.2 / D ^ 2)) =
        C₁ * (δij ^ q * δij ^ (-q)) * ((2 : ℝ) ^ ij.1 * (2 : ℝ) ^ ij.2 / D ^ 2) by ring,
        ← Real.rpow_add hδij_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    · dsimp [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Real.zero_rpow hq_pos.ne']
      positivity
  have hsum_f : ∑ ij ∈ I ×ˢ J, f ij ^ q ≤ 4 * C₁ * (X * Y / D ^ 2) := by
    calc ∑ ij ∈ I ×ˢ J, f ij ^ q
        ≤ ∑ ij ∈ I ×ˢ J, C₁ * ((2 : ℝ) ^ ij.1 * (2 : ℝ) ^ ij.2 / D ^ 2) :=
          Finset.sum_le_sum hf_pow_le
      _ = (∑ i ∈ I, (2 : ℝ) ^ i) * (∑ j ∈ J, (2 : ℝ) ^ j) * (C₁ / D ^ 2) := by
          rw [Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (2 * X) * (2 * Y) * (C₁ / D ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul (sum_range_two_pow_log_le hX) (sum_range_two_pow_log_le hY)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)) (by positivity)
      _ = 4 * C₁ * (X * Y / D ^ 2) := by ring
  have hsum_g : ∑ ij ∈ I ×ˢ J, g ij ^ q' = (A.card : ℝ) * (B.card : ℝ) := by
    rw [Finset.sum_congr rfl fun ij _ ↦ by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq'_pos.ne', Real.rpow_one],
      Finset.sum_product]; simp only [← Finset.sum_mul_sum, ← hA_sum, ← hB_sum]
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (I ×ˢ J) (f := f) (g := g) hpq
    (fun ij _ ↦ by dsimp [f]; split_ifs <;> positivity) (fun ij _ ↦ by dsimp [g]; positivity)
  have hcancel : δ * ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / q) ≤
      (4 * C₁ * (X * Y / D ^ 2)) ^ (1 / q) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hAB_pos (1 / q'))
    calc δ * ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / q) *
          ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / q')
        = δ * ((A.card : ℝ) * (B.card : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hAB_pos, hsum_inv, Real.rpow_one]
      _ ≤ ∑ ij ∈ I ×ˢ J, f ij * g ij := by
          rw [Finset.sum_congr rfl hfg_eq, ← hΩ_sum]; linarith
      _ ≤ (4 * C₁ * (X * Y / D ^ 2)) ^ (1 / q) * ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / q') :=
          hholder.trans (by rw [hsum_g]; exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_f (by positivity)) (by positivity))
  have hpow_q := Real.rpow_le_rpow (by positivity) hcancel hq_pos.le
  rw [Real.mul_rpow hδ0.le (by positivity), ← Real.rpow_mul hAB_pos.le, ← Real.rpow_mul
    (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one] at hpow_q
  have hmul := mul_le_mul_of_nonneg_left hpow_q (Real.rpow_nonneg hδ0.le (-q))
  rw [← mul_assoc, ← Real.rpow_add hδ0, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul.trans_eq (by rw [show (-q : ℝ) = -2 - ε by dsimp [q]; ring]; ring)

/-- Joint intended-domain non-vacuity witness for `mainthm`:
`ε = 1 / 2`, `X = Y = 6`, `D = 2`, `δ = 1 / 2`, and `A = B = {6, 10, 12}`. -/
theorem mainthm_witness :
    let ε : ℝ := 1 / 2
    let X : ℝ := 6
    let Y : ℝ := 6
    let D : ℝ := 2
    let δ : ℝ := 1 / 2
    let A : Finset ℕ := {6, 10, 12}
    let B : Finset ℕ := {6, 10, 12}
    0 < ε ∧ ε < 1 ∧ 1 ≤ X ∧ 1 ≤ Y ∧ 1 ≤ D ∧ D ≤ min X Y ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) ∧
      (∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y) ∧
      δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ) ∧
      ∃ p₀ : ℕ, (A.card : ℝ) * (B.card : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes p₀ (A ∪ B)).card) *
          δ ^ (-2 - ε) * (X * Y / D ^ 2) := by
  intro ε X Y D δ A B
  have hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X := fun a ha ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num [X]
  have hsub : A ×ˢ B ⊆ gcdPairsGe A B D := fun ⟨x, y⟩ hxy ↦ by
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩; rw [mem_gcdPairsGe_iff]; refine ⟨hx, hy, ?_⟩
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num [D]
  have hcard : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ) := by
    have h9 : (9 : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ) := by
      exact_mod_cast (show 9 ≤ (A ×ˢ B).card by decide).trans (Finset.card_le_card hsub)
    rw [show δ * (A.card : ℝ) * (B.card : ℝ) = 9 / 2 by norm_num [A, B, δ]]; linarith
  rcases mainthm (by norm_num [ε] : 0 < ε) (by norm_num [ε] : ε < 1) with ⟨p₀, hp₀⟩
  exact ⟨by norm_num [ε], by norm_num [ε], by norm_num [X], by norm_num [Y], by norm_num [D],
    by norm_num [D, X, Y], by norm_num [δ], by norm_num [δ], hA, hA, hcard, p₀,
    hp₀ (by norm_num [X]) (by norm_num [Y]) (by norm_num [D]) (by norm_num [D, X, Y])
      (by norm_num [δ]) (by norm_num [δ]) hA hA hcard⟩

end PrefixIntervalsAndWitness

end Papers.arxiv_2012_02078
