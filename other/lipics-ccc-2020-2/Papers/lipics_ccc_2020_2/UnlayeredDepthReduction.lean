module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prerona Chatterjee, Mrinal Kumar, Adrian
   She, Ben Lee Volk, "A Quadratic Lower Bound for Algebraic Branching Programs",
   lipics-ccc-2020-2, DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.2. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_2.Defs
public import Papers.lipics_ccc_2020_2.ValiantCut
public import Papers.lipics_ccc_2020_2.Decomposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth Reduction for Unlayered Algebraic Branching Programs (Corollary 22)

This module formalizes Section 4 (Corollary 22) of Chatterjee, Kumar, She, and Volk
(*A Quadratic Lower Bound for Algebraic Branching Programs*, LIPIcs CCC 2020,
`doi:10.4230/LIPIcs.CCC.2020.2`), iterating the single-step vertex-cut lemma (`lemma_21`)
`⌈7 (log₂ log₂ n + log₂ Δ)⌉` times to reduce the depth of an unlayered ABP to at most `n / Δ`
while adding at most `n / 10` vertices and `n / 10` zero-constant-term product error terms.

## Main results

* `Papers.lipics_ccc_2020_2.corollary_22_explicit_all_depth`: explicit quantitative depth
  reduction to depth `≤ n / Δ` without assuming `√n ≤ B.depth`.
* `Papers.lipics_ccc_2020_2.corollary_22_explicit`: explicit quantitative Corollary 22 with
  `√n ≤ B.depth`.
* `Papers.lipics_ccc_2020_2.eventually_corollary_22_params`: asymptotic parameter threshold for
  `Δ(n) = n^{o(1)}`.
* `Papers.lipics_ccc_2020_2.corollary_22`: asymptotic Corollary 22 for `Δ(n) = n^{o(1)}`.
-/

public section

namespace Papers.lipics_ccc_2020_2

/-! ### 1. Quantitative analytic and arithmetic bounds -/

private theorem logb_two_gt_twelve {n : ℕ} (hn : 8100 ≤ n) : 12 < Real.logb 2 n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_gt : (2 : ℝ) ^ 12 < (n : ℝ) := by exact_mod_cast (by omega : 2 ^ 12 < n)
  have hlt : Real.log ((2 : ℝ) ^ 12) < Real.log n := Real.log_lt_log (by norm_num) hn_gt
  rw [Real.log_pow] at hlt
  norm_num at hlt
  rw [Real.logb, lt_div_iff₀ hlog2]
  exact hlt

private theorem logb_two_logb_two_gt_three {n : ℕ} (hn : 8100 ≤ n) :
    3 < Real.logb 2 (Real.logb 2 n) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h12 : 12 < Real.logb 2 n := logb_two_gt_twelve hn
  have hlt : Real.log ((2 : ℝ) ^ 3) < Real.log (Real.logb 2 n) :=
    Real.log_lt_log (by norm_num) (by linarith)
  rw [Real.log_pow] at hlt
  norm_num at hlt
  rw [Real.logb, lt_div_iff₀ hlog2]
  exact hlt

private theorem logb_two_nonneg_of_one_le {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 ≤ Real.logb 2 Δ := by
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hΔ' : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  exact div_nonneg (Real.log_nonneg hΔ') hlog2

private theorem sqrt_le_div_of_sq_le {n Δ : ℕ} (hΔ_pos : 1 ≤ Δ) (hΔ_sq : Δ ^ 2 ≤ n) :
    Real.sqrt n ≤ (n : ℝ) / Δ := by
  have hΔ_real : (0 : ℝ) < Δ := by exact_mod_cast hΔ_pos
  rw [le_div_iff₀ hΔ_real]
  have hsq_real : (Δ : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hΔ_sq
  have hmul : (Real.sqrt n * Δ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hnonneg : 0 ≤ (n : ℝ) + Real.sqrt n * Δ := by positivity
  nlinarith [hnonneg]

private theorem ninety_le_sqrt {n : ℕ} (hn : 8100 ≤ n) : (90 : ℝ) ≤ Real.sqrt n := by
  have h8100 : ((90 : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast (by omega : 90 ^ 2 ≤ n)
  exact Real.le_sqrt_of_sq_le h8100

private theorem one_add_eight_div_logb_pow_le_two {n k : ℕ} (hn : 8100 ≤ n)
    (hk : 16 * (k : ℝ) ≤ Real.logb 2 n) :
    (1 + 8 / Real.logb 2 n) ^ k ≤ 2 := by
  have hlog_pos : 0 < Real.logb 2 n := by linarith [logb_two_gt_twelve hn]
  have h1 : 1 + 8 / Real.logb 2 n ≤ Real.exp (8 / Real.logb 2 n) := by
    linarith [Real.add_one_le_exp (8 / Real.logb 2 n)]
  have hpow : (1 + 8 / Real.logb 2 n) ^ k ≤ Real.exp ((k : ℝ) * (8 / Real.logb 2 n)) := by
    calc (1 + 8 / Real.logb 2 n) ^ k
        ≤ (Real.exp (8 / Real.logb 2 n)) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp ((k : ℝ) * (8 / Real.logb 2 n)) := by
          rw [← Real.exp_nat_mul]
  have hexp_arg : (k : ℝ) * (8 / Real.logb 2 n) ≤ Real.log 2 := by
    have hdiv : (k : ℝ) * (8 / Real.logb 2 n) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hlog_pos]
      linarith
    linarith [Real.log_two_gt_d9]
  calc (1 + 8 / Real.logb 2 n) ^ k
      ≤ Real.exp ((k : ℝ) * (8 / Real.logb 2 n)) := hpow
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hexp_arg
    _ = 2 := Real.exp_log (by norm_num)

private theorem nine_tenths_pow_mul_le {n Δ k : ℕ} (hn : 8100 ≤ n) (hΔ_pos : 1 ≤ Δ)
    (hk : 7 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 Δ) ≤ k) :
    (9 / 10 : ℝ) ^ k * ((n : ℝ) * Real.logb 2 n) ≤ (n : ℝ) / Δ := by
  set L := Real.logb 2 (Real.logb 2 n) + Real.logb 2 Δ
  have hlog_pos : 0 < Real.logb 2 n := by linarith [logb_two_gt_twelve hn]
  have hL_pos : 0 < L := by
    linarith [logb_two_logb_two_gt_three hn, logb_two_nonneg_of_one_le hΔ_pos]
  have hΔ_pos_r : (0 : ℝ) < Δ := by exact_mod_cast hΔ_pos
  have hpow_le : (9 / 10 : ℝ) ^ k ≤ (9 / 10 : ℝ) ^ (7 * L) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk
  have hpow_split : (9 / 10 : ℝ) ^ (7 * L) = ((9 / 10 : ℝ) ^ (7 : ℝ)) ^ L := by
    rw [Real.rpow_mul (by norm_num)]
  have h910_7 : (9 / 10 : ℝ) ^ (7 : ℝ) ≤ 1 / 2 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hle_half : ((9 / 10 : ℝ) ^ (7 : ℝ)) ^ L ≤ (1 / 2 : ℝ) ^ L :=
    Real.rpow_le_rpow (by positivity) h910_7 (le_of_lt hL_pos)
  have hhalf_eq : (1 / 2 : ℝ) ^ L = (Real.logb 2 n * (Δ : ℝ))⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hlog_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hΔ_pos_r]
  have hbase : (9 / 10 : ℝ) ^ k ≤ (Real.logb 2 n * (Δ : ℝ))⁻¹ := by
    calc (9 / 10 : ℝ) ^ k ≤ (9 / 10 : ℝ) ^ (7 * L) := hpow_le
      _ = ((9 / 10 : ℝ) ^ (7 : ℝ)) ^ L := hpow_split
      _ ≤ (1 / 2 : ℝ) ^ L := hle_half
      _ = (Real.logb 2 n * (Δ : ℝ))⁻¹ := hhalf_eq
  have hmul := mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ (n : ℝ) * Real.logb 2 n)
  have hlog_ne : Real.logb 2 n ≠ 0 := ne_of_gt hlog_pos
  calc (9 / 10 : ℝ) ^ k * ((n : ℝ) * Real.logb 2 n)
      ≤ (Real.logb 2 n * (Δ : ℝ))⁻¹ * ((n : ℝ) * Real.logb 2 n) := hmul
    _ = (n : ℝ) / Δ := by field_simp [hlog_ne]

/-! ### 2. Iterative depth-reduction invariant -/

private theorem iter_depth_reduction {F : Type*} [CommRing F] {n Δ : ℕ}
    (B : UnlayeredABP F (Fin n)) (hn : 8100 ≤ n) (hΔ_pos : 1 ≤ Δ) (hΔ_sq : Δ ^ 2 ≤ n)
    (hdeg : B.HasDegLe Δ) (k : ℕ) (hk_two : (1 + 8 / Real.logb 2 n) ^ k ≤ 2) :
    ∀ t ≤ k,
      ∃ (Bt : UnlayeredABP F (Fin n)) (rt : ℕ)
        (Pt Qt : Fin rt → MvPolynomial (Fin n) F) (δt : F),
        Bt.HasDegLe Δ ∧
        (Bt.edgeSize : ℝ) ≤ (B.edgeSize : ℝ) * (1 + 8 / Real.logb 2 n) ^ t ∧
        Bt.size = B.size + rt ∧
        (rt : ℝ) ≤ (t : ℝ) * (4 * (2 * (B.edgeSize : ℝ)) / Real.logb 2 n) ∧
        (Bt.depth ≤ n / Δ ∨ (Bt.depth : ℝ) ≤ (9 / 10 : ℝ) ^ t * (B.depth : ℝ)) ∧
        (∀ i, HasZeroConstTerm (Pt i) ∧ HasZeroConstTerm (Qt i)) ∧
        Bt.toMvPolynomial =
          B.toMvPolynomial - (∑ i : Fin rt, Pt i * Qt i) - MvPolynomial.C δt := by
  have hlog_pos : 0 < Real.logb 2 n := by linarith [logb_two_gt_twelve hn]
  have hbase_ge_one : 1 ≤ 1 + 8 / Real.logb 2 n := by
    have : 0 ≤ 8 / Real.logb 2 n := by positivity
    linarith
  have hsqrt_div : Real.sqrt n ≤ (n : ℝ) / Δ := sqrt_le_div_of_sq_le hΔ_pos hΔ_sq
  have h90 : (90 : ℝ) ≤ Real.sqrt n := ninety_le_sqrt hn
  intro t ht
  induction t with
  | zero =>
    refine ⟨B, 0, Fin.elim0, Fin.elim0, 0, hdeg, by simp, rfl, by simp, ?_, ?_, ?_⟩
    · exact Or.inr (by simp)
    · intro i; exact i.elim0
    · simp
  | succ t ih =>
    obtain ⟨Bt, rt, Pt, Qt, δt, hBt_deg, hBt_edge, hBt_size, hrt_le, hBt_depth, hPQ, hBt_poly⟩ :=
      ih (Nat.le_of_succ_le ht)
    by_cases hstop : Bt.depth ≤ n / Δ ∨ (Bt.depth : ℝ) < Real.sqrt n
    · have hBt_le : Bt.depth ≤ n / Δ := by
        rcases hstop with h | hlt
        · exact h
        · have hlt_div : (Bt.depth : ℝ) < (n : ℝ) / Δ := lt_of_lt_of_le hlt hsqrt_div
          have hΔ_r : (0 : ℝ) < Δ := by exact_mod_cast hΔ_pos
          have hmul_r : (Bt.depth : ℝ) * Δ < n := (lt_div_iff₀ hΔ_r).mp hlt_div
          have hmul_n : Bt.depth * Δ ≤ n := by
            have : (Bt.depth * Δ : ℕ) < n := by exact_mod_cast hmul_r
            omega
          exact (Nat.le_div_iff_mul_le hΔ_pos).mpr hmul_n
      refine ⟨Bt, rt, Pt, Qt, δt, hBt_deg, ?_, hBt_size, ?_, Or.inl hBt_le, hPQ, hBt_poly⟩
      · calc (Bt.edgeSize : ℝ)
            ≤ (B.edgeSize : ℝ) * (1 + 8 / Real.logb 2 n) ^ t := hBt_edge
          _ ≤ (B.edgeSize : ℝ) * (1 + 8 / Real.logb 2 n) ^ (t + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [pow_succ]
              exact le_mul_of_one_le_right (by positivity) hbase_ge_one
      · have hstep_nonneg : 0 ≤ 4 * (2 * (B.edgeSize : ℝ)) / Real.logb 2 n := by positivity
        calc (rt : ℝ)
            ≤ (t : ℝ) * (4 * (2 * (B.edgeSize : ℝ)) / Real.logb 2 n) := hrt_le
          _ ≤ ((t + 1 : ℕ) : ℝ) * (4 * (2 * (B.edgeSize : ℝ)) / Real.logb 2 n) := by
              push_cast
              nlinarith
    · push Not at hstop
      rcases hstop with ⟨hBt_gt, hBt_sqrt⟩
      have hBt_90 : 90 ≤ Bt.depth := by
        have h90_r : (90 : ℝ) ≤ (Bt.depth : ℝ) := le_trans h90 hBt_sqrt
        exact_mod_cast h90_r
      have hBt_depth_r : (Bt.depth : ℝ) ≤ (9 / 10 : ℝ) ^ t * (B.depth : ℝ) := by
        rcases hBt_depth with h | h
        · omega
        · exact h
      obtain ⟨B', r', P', Q', δ', hB'_deg, hB'_size, _, _, hB'_edge, hB'_depth, hr', hPQ',
        hB'_poly⟩ :=
        lemma_21 Bt hBt_deg (by omega : 2 ≤ n) hBt_90 hBt_sqrt
      let P'' : Fin (rt + r') → MvPolynomial (Fin n) F := Fin.addCases Pt P'
      let Q'' : Fin (rt + r') → MvPolynomial (Fin n) F := Fin.addCases Qt Q'
      refine ⟨B', rt + r', P'', Q'', δt + δ', hB'_deg, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hmul : (Bt.edgeSize : ℝ) + 8 * (Bt.edgeSize : ℝ) / Real.logb 2 n =
            (Bt.edgeSize : ℝ) * (1 + 8 / Real.logb 2 n) := by ring
        calc (B'.edgeSize : ℝ)
            ≤ (Bt.edgeSize : ℝ) + 8 * (Bt.edgeSize : ℝ) / Real.logb 2 n := hB'_edge
          _ = (Bt.edgeSize : ℝ) * (1 + 8 / Real.logb 2 n) := hmul
          _ ≤ ((B.edgeSize : ℝ) * (1 + 8 / Real.logb 2 n) ^ t) * (1 + 8 / Real.logb 2 n) :=
              mul_le_mul_of_nonneg_right hBt_edge (by positivity)
          _ = (B.edgeSize : ℝ) * (1 + 8 / Real.logb 2 n) ^ (t + 1) := by
              rw [pow_succ]; ring
      · rw [hB'_size, hBt_size, Nat.add_assoc]
      · have hpow_le_two : (1 + 8 / Real.logb 2 n) ^ t ≤ 2 := by
          have ht_le_k : t ≤ k := Nat.le_of_succ_le ht
          exact le_trans (pow_le_pow_right₀ hbase_ge_one ht_le_k) hk_two
        have hBt_edge_2 : (Bt.edgeSize : ℝ) ≤ 2 * (B.edgeSize : ℝ) := by
          calc (Bt.edgeSize : ℝ)
              ≤ (B.edgeSize : ℝ) * (1 + 8 / Real.logb 2 n) ^ t := hBt_edge
            _ ≤ (B.edgeSize : ℝ) * 2 := mul_le_mul_of_nonneg_left hpow_le_two (Nat.cast_nonneg _)
            _ = 2 * (B.edgeSize : ℝ) := by ring
        have hr'_bound : (r' : ℝ) ≤ 4 * (2 * (B.edgeSize : ℝ)) / Real.logb 2 n := by
          refine le_trans hr' ?_
          gcongr
        push_cast
        linarith
      · refine Or.inr ?_
        have hB'_r : (B'.depth : ℝ) ≤ (9 / 10 : ℝ) * (Bt.depth : ℝ) := by
          have h10 : 10 * B'.depth ≤ 9 * Bt.depth := by omega
          have h10_r : (10 : ℝ) * (B'.depth : ℝ) ≤ 9 * (Bt.depth : ℝ) := by exact_mod_cast h10
          linarith
        calc (B'.depth : ℝ)
            ≤ (9 / 10 : ℝ) * (Bt.depth : ℝ) := hB'_r
          _ ≤ (9 / 10 : ℝ) * ((9 / 10 : ℝ) ^ t * (B.depth : ℝ)) :=
              mul_le_mul_of_nonneg_left hBt_depth_r (by norm_num)
          _ = (9 / 10 : ℝ) ^ (t + 1) * (B.depth : ℝ) := by rw [pow_succ']; ring
      · intro i
        refine Fin.addCases
          (motive := fun j => HasZeroConstTerm (Fin.addCases Pt P' j) ∧
            HasZeroConstTerm (Fin.addCases Qt Q' j))
          (fun j => by simpa only [Fin.addCases_left] using hPQ j)
          (fun j => by simpa only [Fin.addCases_right] using hPQ' j) i
      · have hsum : (∑ i : Fin (rt + r'), P'' i * Q'' i) =
            (∑ i : Fin rt, Pt i * Qt i) + (∑ j : Fin r', P' j * Q' j) := by
          rw [Fin.sum_univ_add]
          simp [P'', Q'', Fin.addCases_left, Fin.addCases_right]
        rw [hB'_poly, hBt_poly, hsum, map_add]
        ring

/-! ### 3. Explicit quantitative Corollary 22 -/

/-- Explicit quantitative Corollary 22 (for all depths): any unlayered ABP with edge degree `≤ Δ`
and at most `n log₂ n / (1000 (log₂ log₂ n + log₂ Δ))` edges satisfying the explicit parameter
thresholds can be transformed into an unlayered ABP of depth `≤ n / Δ` with at most `n / 10` added
vertices and `r ≤ n / 10` zero-constant-term product error terms. -/
theorem corollary_22_explicit_all_depth {F : Type*} [CommRing F] {n Δ : ℕ}
    (B : UnlayeredABP F (Fin n))
    (hn : 8100 ≤ n) (hΔ_pos : 1 ≤ Δ) (hΔ_sq : Δ ^ 2 ≤ n)
    (hsmall : 16 * (7 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 Δ) + 1) ≤ Real.logb 2 n)
    (hdeg : B.HasDegLe Δ)
    (hedges : (B.edgeSize : ℝ) ≤
      (n : ℝ) * Real.logb 2 n / (1000 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 Δ))) :
    ∃ (B' : UnlayeredABP F (Fin n)) (r : ℕ)
      (P Q : Fin r → MvPolynomial (Fin n) F) (δ : F),
      B'.HasDegLe Δ ∧
      B'.depth ≤ n / Δ ∧
      (B'.size : ℝ) ≤ (B.size : ℝ) + (n : ℝ) / 10 ∧
      (r : ℝ) ≤ (n : ℝ) / 10 ∧
      (∀ i, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
      B'.toMvPolynomial = B.toMvPolynomial - (∑ i : Fin r, P i * Q i) - MvPolynomial.C δ := by
  set L := Real.logb 2 (Real.logb 2 n) + Real.logb 2 Δ
  set k := Nat.ceil (7 * L)
  have hlog_pos : 0 < Real.logb 2 n := by linarith [logb_two_gt_twelve hn]
  have hL_gt : 3 < L := by
    linarith [logb_two_logb_two_gt_three hn, logb_two_nonneg_of_one_le hΔ_pos]
  have hL_pos : 0 < L := by linarith
  have hk_ge : 7 * L ≤ (k : ℝ) := Nat.le_ceil (7 * L)
  have hk_lt : (k : ℝ) < 7 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk_le_8L : (k : ℝ) ≤ 8 * L := by linarith
  have hk_small : 16 * (k : ℝ) ≤ Real.logb 2 n := by linarith
  have hk_two : (1 + 8 / Real.logb 2 n) ^ k ≤ 2 :=
    one_add_eight_div_logb_pow_le_two hn hk_small
  obtain ⟨B', r, P, Q, δ, hB'_deg, _, hB'_size, hr_le, hB'_depth, hPQ, hB'_poly⟩ :=
    iter_depth_reduction B hn hΔ_pos hΔ_sq hdeg k hk_two k le_rfl
  have hr_n10 : (r : ℝ) ≤ (n : ℝ) / 10 := by
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hlog_ne : Real.logb 2 n ≠ 0 := ne_of_gt hlog_pos
    have hr1 : (r : ℝ) ≤ (8 * L) * (4 * (2 * (B.edgeSize : ℝ)) / Real.logb 2 n) := by
      refine le_trans hr_le ?_
      exact mul_le_mul_of_nonneg_right hk_le_8L (by positivity)
    have hr2 : (8 * L) * (4 * (2 * (B.edgeSize : ℝ)) / Real.logb 2 n) ≤
        (8 * L) * (4 * (2 * ((n : ℝ) * Real.logb 2 n / (1000 * L))) / Real.logb 2 n) := by
      gcongr
    have hr3 : (8 * L) * (4 * (2 * ((n : ℝ) * Real.logb 2 n / (1000 * L))) / Real.logb 2 n) =
        (64 / 1000 : ℝ) * (n : ℝ) := by
      field_simp [hL_ne, hlog_ne]
      ring
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨B', r, P, Q, δ, hB'_deg, ?_, ?_, hr_n10, hPQ, hB'_poly⟩
  · rcases hB'_depth with h | h
    · exact h
    · have hdepth_edge : (B.depth : ℝ) ≤ (B.edgeSize : ℝ) := by
        exact_mod_cast B.depth_le_edgeSize
      have h1000L : 1 ≤ 1000 * L := by linarith
      have hedge_le : (B.edgeSize : ℝ) ≤ (n : ℝ) * Real.logb 2 n := by
        refine le_trans hedges ?_
        exact div_le_self (by positivity) h1000L
      have hB'_div : (B'.depth : ℝ) ≤ (n : ℝ) / Δ := by
        calc (B'.depth : ℝ)
            ≤ (9 / 10 : ℝ) ^ k * (B.depth : ℝ) := h
          _ ≤ (9 / 10 : ℝ) ^ k * ((n : ℝ) * Real.logb 2 n) :=
              mul_le_mul_of_nonneg_left (le_trans hdepth_edge hedge_le) (by positivity)
          _ ≤ (n : ℝ) / Δ := nine_tenths_pow_mul_le hn hΔ_pos hk_ge
      have hΔ_r : (0 : ℝ) < Δ := by exact_mod_cast hΔ_pos
      have hmul_r : (B'.depth : ℝ) * Δ ≤ n := (le_div_iff₀ hΔ_r).mp hB'_div
      have hmul_n : B'.depth * Δ ≤ n := by exact_mod_cast hmul_r
      exact (Nat.le_div_iff_mul_le hΔ_pos).mpr hmul_n
  · have hcast : (B'.size : ℝ) = (B.size : ℝ) + (r : ℝ) := by exact_mod_cast hB'_size
    linarith

/-- Explicit quantitative Corollary 22: under `√n ≤ B.depth` and the explicit parameter thresholds,
`B` can be depth-reduced to depth `≤ n / Δ` with at most `n / 10` added vertices and `r ≤ n / 10`
zero-constant-term product error terms. -/
theorem corollary_22_explicit {F : Type*} [CommRing F] {n Δ : ℕ} (B : UnlayeredABP F (Fin n))
    (hn : 8100 ≤ n) (hΔ_pos : 1 ≤ Δ) (hΔ_sq : Δ ^ 2 ≤ n)
    (hsmall : 16 * (7 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 Δ) + 1) ≤ Real.logb 2 n)
    (hdeg : B.HasDegLe Δ) (_hdepth : Real.sqrt n ≤ B.depth)
    (hedges : (B.edgeSize : ℝ) ≤
      (n : ℝ) * Real.logb 2 n / (1000 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 Δ))) :
    ∃ (B' : UnlayeredABP F (Fin n)) (r : ℕ)
      (P Q : Fin r → MvPolynomial (Fin n) F) (δ : F),
      B'.HasDegLe Δ ∧
      B'.depth ≤ n / Δ ∧
      (B'.size : ℝ) ≤ (B.size : ℝ) + (n : ℝ) / 10 ∧
      (r : ℝ) ≤ (n : ℝ) / 10 ∧
      (∀ i, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
      B'.toMvPolynomial = B.toMvPolynomial - (∑ i : Fin r, P i * Q i) - MvPolynomial.C δ :=
  corollary_22_explicit_all_depth B hn hΔ_pos hΔ_sq hsmall hdeg hedges

/-! ### 4. Asymptotic parameter thresholds and Corollary 22 -/

private theorem tendsto_logb_two_natCast :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 n) Filter.atTop Filter.atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa [Real.logb] using hnat.atTop_div_const hlog2

private theorem tendsto_log_div_self_atTop :
    Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 ((3 / ε) ^ 2), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_sq : (3 / ε) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hsqrt_ge : 3 / ε ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx_sq
  have hsqrt_pos : 0 < Real.sqrt x := lt_of_lt_of_le (by positivity) hsqrt_ge
  have hlog_sqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hlog_x : Real.log x ≤ 2 * Real.sqrt x := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt x := by linarith
  have hnonneg : 0 ≤ Real.log x / x := div_nonneg (Real.log_nonneg hx1) (by linarith)
  have hdiv_le : Real.log x / x ≤ 2 / Real.sqrt x := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
    calc Real.log x / x ≤ (2 * Real.sqrt x) / x :=
          div_le_div_of_nonneg_right hlog_x (by linarith)
      _ = (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by rw [hsq]
      _ = 2 / Real.sqrt x := by field_simp [ne_of_gt hsqrt_pos]
  have hbound : 2 / Real.sqrt x < ε := by
    calc 2 / Real.sqrt x ≤ 2 / (3 / ε) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
      _ = 2 * ε / 3 := by field_simp
      _ < ε := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hdiv_le hbound

private theorem tendsto_logb_two_logb_two_div_logb_two :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 n) / Real.logb 2 n)
      Filter.atTop (nhds 0) := by
  have hcomp : Filter.Tendsto (fun n : ℕ => Real.log (Real.logb 2 n) / Real.logb 2 n)
      Filter.atTop (nhds 0) := tendsto_log_div_self_atTop.comp tendsto_logb_two_natCast
  have hdiv : Filter.Tendsto
      (fun n : ℕ => (Real.log (Real.logb 2 n) / Real.logb 2 n) / Real.log 2)
      Filter.atTop (nhds (0 / Real.log 2)) := hcomp.div_const (Real.log 2)
  rw [zero_div] at hdiv
  refine hdiv.congr (fun n => ?_)
  simp only [Real.logb]
  ring

/-- For any `Δ(n) = n^{o(1)}` with `1 ≤ Δ(n)`, all explicit parameter thresholds of
`corollary_22_explicit` (including `10 * Δ(n) ≤ n`) hold for all sufficiently large `n`. -/
theorem eventually_corollary_22_params {Δ : ℕ → ℕ} (hΔ_pos : ∀ n, 1 ≤ Δ n)
    (hΔ_sub : Filter.Tendsto (fun n : ℕ => Real.logb 2 (Δ n) / Real.logb 2 n)
      Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop,
      8100 ≤ n ∧
      Δ n ^ 2 ≤ n ∧
      10 * Δ n ≤ n ∧
      16 * (7 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 (Δ n)) + 1) ≤ Real.logb 2 n := by
  have h_ge : ∀ᶠ n : ℕ in Filter.atTop, 8100 ≤ n := Filter.eventually_ge_atTop 8100
  have h_half : ∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (Δ n) / Real.logb 2 n < 1 / 2 :=
    hΔ_sub.eventually (gt_mem_nhds (by norm_num))
  have h_inv : Filter.Tendsto (fun n : ℕ => (Real.logb 2 n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_logb_two_natCast
  have h_ratio : Filter.Tendsto
      (fun n : ℕ =>
        16 * (7 * (Real.logb 2 (Real.logb 2 n) / Real.logb 2 n +
          Real.logb 2 (Δ n) / Real.logb 2 n) + (Real.logb 2 n)⁻¹))
      Filter.atTop (nhds 0) := by
    have hsum := tendsto_logb_two_logb_two_div_logb_two.add hΔ_sub
    have h7 := (hsum.const_mul 7).add h_inv
    simpa using h7.const_mul 16
  have h_le_one : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (7 * (Real.logb 2 (Real.logb 2 n) / Real.logb 2 n +
        Real.logb 2 (Δ n) / Real.logb 2 n) + (Real.logb 2 n)⁻¹) ≤ 1 :=
    (h_ratio.eventually (gt_mem_nhds (by norm_num))).mono (fun _ h => le_of_lt h)
  filter_upwards [h_ge, h_half, h_le_one] with n hn hhalf hratio
  have hlog_pos : 0 < Real.logb 2 n := by linarith [logb_two_gt_twelve hn]
  have hlog_ne : Real.logb 2 n ≠ 0 := ne_of_gt hlog_pos
  have hΔ_sq : Δ n ^ 2 ≤ n := by
    have hlog_lt : Real.logb 2 (Δ n) < (1 / 2 : ℝ) * Real.logb 2 n :=
      (div_lt_iff₀ hlog_pos).mp hhalf
    have h2log : 2 * Real.logb 2 (Δ n) < Real.logb 2 n := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hΔ_pos_r : (0 : ℝ) < (Δ n : ℝ) := by exact_mod_cast hΔ_pos n
    have hlog_nat : Real.log ((Δ n : ℝ) ^ 2) < Real.log (n : ℝ) := by
      rw [Real.log_pow]
      have h1 : 2 * (Real.log (Δ n) / Real.log 2) < Real.log n / Real.log 2 := by
        simpa [Real.logb] using h2log
      have h2 := (mul_lt_mul_iff_left₀ hlog2).mpr h1
      have h3 : (2 * (Real.log (Δ n) / Real.log 2)) * Real.log 2 = 2 * Real.log (Δ n) := by
        field_simp [ne_of_gt hlog2]
      have h4 : (Real.log n / Real.log 2) * Real.log 2 = Real.log n := by
        field_simp [ne_of_gt hlog2]
      push_cast
      linarith
    have hsq_r : ((Δ n : ℝ) ^ 2) < (n : ℝ) :=
      (Real.log_lt_log_iff (by positivity) (by exact_mod_cast (by omega : 0 < n))).mp hlog_nat
    have hsq_n : Δ n ^ 2 < n := by exact_mod_cast hsq_r
    omega
  have h10Δ : 10 * Δ n ≤ n := by
    have hsq100 : (10 * Δ n) ^ 2 ≤ n ^ 2 := by
      calc (10 * Δ n) ^ 2 = 100 * Δ n ^ 2 := by ring
        _ ≤ 100 * n := Nat.mul_le_mul_left 100 hΔ_sq
        _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
        _ = n ^ 2 := by ring
    by_contra h
    have hlt : n < 10 * Δ n := by omega
    nlinarith [hsq100, hlt]
  have hsmall : 16 * (7 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 (Δ n)) + 1) ≤
      Real.logb 2 n := by
    have hmul := mul_le_mul_of_nonneg_right hratio (le_of_lt hlog_pos)
    have hlhs : 16 * (7 * (Real.logb 2 (Real.logb 2 n) / Real.logb 2 n +
        Real.logb 2 (Δ n) / Real.logb 2 n) + (Real.logb 2 n)⁻¹) * Real.logb 2 n =
        16 * (7 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 (Δ n)) + 1) := by
      field_simp [hlog_ne]
    linarith
  exact ⟨hn, hΔ_sq, h10Δ, hsmall⟩

/-- Corollary 22 (asymptotic statement): for `Δ(n) = n^{o(1)}` with `1 ≤ Δ(n)`, for all
sufficiently large `n`, any unlayered ABP with edge degree `≤ Δ(n)`, depth `≥ √n`, and at most
`n log₂ n / (1000 (log₂ log₂ n + log₂ Δ(n)))` edges can be depth-reduced to depth `≤ n / Δ(n)`
with at most `n / 10` added vertices and `r ≤ n / 10` zero-constant-term product error terms. -/
theorem corollary_22 {Δ : ℕ → ℕ} (hΔ_pos : ∀ n, 1 ≤ Δ n)
    (hΔ_sub : Filter.Tendsto (fun n : ℕ => Real.logb 2 (Δ n) / Real.logb 2 n)
      Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (F : Type*) [CommRing F] (B : UnlayeredABP F (Fin n)),
      B.HasDegLe (Δ n) →
      Real.sqrt n ≤ B.depth →
      (B.edgeSize : ℝ) ≤
        (n : ℝ) * Real.logb 2 n / (1000 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 (Δ n))) →
      ∃ (B' : UnlayeredABP F (Fin n)) (r : ℕ)
        (P Q : Fin r → MvPolynomial (Fin n) F) (δ : F),
        B'.HasDegLe (Δ n) ∧
        B'.depth ≤ n / Δ n ∧
        (B'.size : ℝ) ≤ (B.size : ℝ) + (n : ℝ) / 10 ∧
        (r : ℝ) ≤ (n : ℝ) / 10 ∧
        (∀ i, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
        B'.toMvPolynomial = B.toMvPolynomial - (∑ i : Fin r, P i * Q i) - MvPolynomial.C δ := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (eventually_corollary_22_params hΔ_pos hΔ_sub)
  refine ⟨N₀, fun n hn F _ B hdeg hdepth hedges => ?_⟩
  rcases hN₀ n hn with ⟨hn8100, hΔ_sq, _, hsmall⟩
  exact corollary_22_explicit B hn8100 (hΔ_pos n) hΔ_sq hsmall hdeg hdepth hedges

end Papers.lipics_ccc_2020_2
