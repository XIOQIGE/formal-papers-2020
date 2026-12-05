module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Nikhil S. Mande, Rajat
   Mittal, Tulasimohan Molli, Manaswi Paraashar, Swagato Sanyal, "Tight Chang's-lemma-type
   bounds for Boolean functions", arXiv:2012.02335, https://arxiv.org/abs/2012.02335. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02335.ModifiedConstructions
public import Papers.arxiv_2012_02335.LowerBounds

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness Upper Bounds and Dominating Chang's Lemma for All Thresholds (`arXiv:2012.02335`)

This module formalizes Section 6.3 (`subsec:tightness`, proving Theorems 1.4 and 1.6 via
Claims `claim:setting parameters for tightstraightline`, `claim:setting parameters for tight curve`,
`claim: setting parameters for tight curve for k''`, and
`claim:setting parameters for tightstraightline for k''`) and Section 7
(`sec: beating chang all thresholds`, Claim
`claim: beating changs lemma for all thresholds for ADtt'`) of Sourav Chakraborty, Nikhil S. Mande,
Rajat Mittal, Tulasimohan Molli, Manaswi Paraashar, and Swagato Sanyal,
*"Tight Chang's-lemma-type bounds for Boolean functions"* (`arXiv:2012.02335`), under standard Lean
axioms.

## Source correspondence (`main.tex`, `arXiv:2012.02335`)

* `claim:setting parameters for tightstraightline` (`main.tex:2347`) —
  `setting_params_tight_line_k'`
* `claim:setting parameters for tight curve` (`main.tex:2362`) — `setting_params_tight_curve_k'`
* `claim: setting parameters for tight curve for k''` (`main.tex:2374`) —
  `setting_params_tight_curve_k''`
* `claim:setting parameters for tightstraightline for k''` (`main.tex:2388`) —
  `setting_params_tight_line_k''`
* `thm:delta upper bound in terms of rk and also k'` (`main.tex:346`) —
  `thm_delta_upper_bound_rk_k'`
* `thm:delta upper bound in terms of rk and also k''` (`main.tex:471`) —
  `thm_delta_upper_bound_rk_k''` (exact literal formula for `2 ρ ≤ κ'' ≤ κ`),
  `thm_delta_upper_bound_rk_k''_full_range` (full `ρ ≤ κ'' ≤ κ` domain using `log₂(2 κ'' / ρ)`),
  and counterexample witness `not_thm_delta_upper_bound_rk_k''_at_rho_succ` (at `κ'' = ρ + 1`,
  `ρ / (κ'' log₂(κ'' / ρ)) → +∞` while every Boolean function has `δ(f) ≤ 1`)
* `claim: beating changs lemma for all thresholds for ADtt'` (`main.tex:2673`) —
  `beating_chang_all_thresholds`
-/

public section

namespace Papers.arxiv_2012_02335

open Cslib Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

section DyadicAndLogHelpers

/-- Dyadic floor exponent `⌊log₂ X⌋` for `X ≥ 1`: returns `m = Nat.log 2 ⌊X⌋₊` satisfying
`X / 2 < 2^m ≤ X`. -/
private noncomputable def dyadicExp (X : ℝ) : ℕ :=
  Nat.log 2 ⌊X⌋₊

private theorem dyadicExp_spec {X : ℝ} (hX : 1 ≤ X) :
    X / 2 < (2 : ℝ) ^ dyadicExp X ∧ (2 : ℝ) ^ dyadicExp X ≤ X := by
  have hfl_pos : 0 < ⌊X⌋₊ := Nat.floor_pos.2 hX
  have hle_nat : 2 ^ dyadicExp X ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 hfl_pos.ne'
  have hlt_nat : ⌊X⌋₊ < 2 ^ (dyadicExp X + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊X⌋₊
  have hle : (2 : ℝ) ^ dyadicExp X ≤ X :=
    (show (2 : ℝ) ^ dyadicExp X ≤ (⌊X⌋₊ : ℝ) by exact_mod_cast hle_nat).trans
      (Nat.floor_le (by linarith))
  have hlt : X < 2 * (2 : ℝ) ^ dyadicExp X := by
    calc X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      _ ≤ (2 ^ (dyadicExp X + 1) : ℕ) := by exact_mod_cast hlt_nat
      _ = 2 * (2 : ℝ) ^ dyadicExp X := by push_cast; rw [pow_succ]; ring
  exact ⟨by linarith, hle⟩

private theorem le_dyadicExp_of_pow_le {k : ℕ} {X : ℝ} (h : (2 : ℝ) ^ k ≤ X) :
    k ≤ dyadicExp X := by
  have hnat : 2 ^ k ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast h)
  exact Nat.le_log_of_pow_le (by norm_num) hnat

/-- Even dyadic exponent `2 * s` (`s ≥ 1`) for `X ≥ 1`: satisfies `X < 2^(2 * s) ≤ 4 * X`. -/
private noncomputable def evenDyadicHalf (X : ℝ) : ℕ :=
  dyadicExp X / 2 + 1

private theorem evenDyadicHalf_spec {X : ℝ} (hX : 1 ≤ X) :
    1 ≤ evenDyadicHalf X ∧
    X < (2 : ℝ) ^ (2 * evenDyadicHalf X) ∧
    (2 : ℝ) ^ (2 * evenDyadicHalf X) ≤ 4 * X := by
  obtain ⟨hlt, hle⟩ := dyadicExp_spec hX
  set d := dyadicExp X
  have hd_lo : d + 1 ≤ 2 * evenDyadicHalf X := by simp only [evenDyadicHalf]; omega
  have hd_hi : 2 * evenDyadicHalf X ≤ d + 2 := by simp only [evenDyadicHalf]; omega
  refine ⟨by simp only [evenDyadicHalf]; omega, ?_, ?_⟩
  · calc X < 2 * (2 : ℝ) ^ d := by linarith
      _ = (2 : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (2 * evenDyadicHalf X) := pow_le_pow_right₀ (by norm_num) hd_lo
  · calc (2 : ℝ) ^ (2 * evenDyadicHalf X)
        ≤ (2 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) hd_hi
      _ = 4 * (2 : ℝ) ^ d := by rw [pow_add]; norm_num; ring
      _ ≤ 4 * X := by linarith

/-- Elementary lower bound `1 / 2 < Real.log 2` (from `log(1/2) < 1/2 - 1 = -1/2`). -/
private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  rw [Real.log_inv] at h
  linarith

/-- Elementary upper bound `Real.logb 2 x ≤ x` for all `x > 0`. -/
private theorem logb_two_le_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hln2_lt1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hlog : Real.log x ≤ x / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
    rw [Real.log_div hx.ne' (by norm_num)] at h
    linarith
  rw [Real.logb]
  by_cases hx1 : x ≤ 1
  · exact (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.le hx1) (by linarith)).trans hx.le
  · push Not at hx1
    have hpos : 0 < Real.log x := Real.log_pos hx1
    calc Real.log x / Real.log 2 ≤ (x / 2) / (1 / 2) := by
          exact div_le_div₀ (by positivity) hlog (by norm_num) hln2.le
      _ = x := by ring

/-- Exact antitonicity of `u ↦ log₂ u / u` on `[e, ∞)` (`main.tex:2596–2600`). -/
private theorem logb_div_antitone {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    Real.logb 2 v / v ≤ Real.logb 2 u / u := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hlogu : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu
  have hstep : Real.log v - Real.log u ≤ (v / u - 1) * Real.log u := by
    calc Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv_pos.ne' hu_pos.ne').symm
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
      _ ≤ (v / u - 1) * Real.log u :=
          le_mul_of_one_le_right (sub_nonneg.2 ((one_le_div hu_pos).2 huv)) hlogu
  have hmul : u * Real.log v ≤ v * Real.log u := by
    have := mul_le_mul_of_nonneg_left hstep hu_pos.le
    have hsimp : u * ((v / u - 1) * Real.log u) = (v - u) * Real.log u := by field_simp
    rw [hsimp] at this
    nlinarith
  have hln : Real.log v / v ≤ Real.log u / u := by
    rw [div_le_div_iff₀ hv_pos hu_pos]; linarith
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, div_right_comm _ (Real.log 2)]
  exact div_le_div_of_nonneg_right hln hln2.le

/-- Quasi-antitonicity of `u ↦ log₂ u / u` on the wider interval `[2, ∞)`: for `2 ≤ u ≤ v`,
`log₂ v / v ≤ 2 * (log₂ u / u)`. -/
private theorem logb_div_le_two_mul_of_two_le {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    Real.logb 2 v / v ≤ 2 * (Real.logb 2 u / u) := by
  by_cases hue : Real.exp 1 ≤ u
  · have h := logb_div_antitone hue huv
    have hpos : 0 ≤ Real.logb 2 u / u :=
      div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  · push Not at hue
    have hv_pos : 0 < v := by linarith
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlogv : Real.log v / v ≤ 1 / Real.exp 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hv_pos he_pos)
      rw [Real.log_div hv_pos.ne' he_pos.ne', Real.log_exp] at h
      exact (div_le_iff₀ hv_pos).2 (by rw [one_div, inv_mul_eq_div]; linarith)
    have hln2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
    have hlogbu : 1 ≤ Real.logb 2 u := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hu
    have h1 : Real.logb 2 v / v ≤ 2 / Real.exp 1 := by
      rw [Real.logb, div_right_comm]
      calc (Real.log v / v) / Real.log 2
          ≤ (1 / Real.exp 1) / Real.log 2 := div_le_div_of_nonneg_right hlogv (by linarith)
        _ ≤ (1 / Real.exp 1) / (1 / 2) := by
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hln2.le
        _ = 2 / Real.exp 1 := by ring
    have h2 : 1 / Real.exp 1 ≤ Real.logb 2 u / u := by
      calc 1 / Real.exp 1 ≤ 1 / u := one_div_le_one_div_of_le (by linarith) hue.le
        _ ≤ Real.logb 2 u / u := div_le_div_of_nonneg_right hlogbu (by linarith)
    have htwo : 2 / Real.exp 1 = 2 * (1 / Real.exp 1) := by ring
    linarith

/-- Consequence of `log₂ κ ≤ ρ ≤ κ^(1/2 - ε)` for `κ ≥ 16`: `ε < 1/2` and
`2 * ε * log₂ κ ≤ log₂ (κ / ρ^2)`. -/
private theorem logb_kappa_div_rho_sq {ρ κ : ℕ} {ε : ℝ} (hκ : 16 ≤ κ) (hε : 0 < ε)
    (hρ_lo : Real.logb 2 κ ≤ ρ) (hρ_hi : (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε)) :
    4 ≤ Real.logb 2 κ ∧
    ε < 1 / 2 ∧
    (ρ : ℝ) ^ 2 < (κ : ℝ) ∧
    2 * ε * Real.logb 2 κ ≤ Real.logb 2 ((κ : ℝ) / (ρ : ℝ) ^ 2) := by
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hκ_gt1 : (1 : ℝ) < κ := by exact_mod_cast (by omega : 1 < κ)
  have hL_ge4 : 4 ≤ Real.logb 2 κ := by
    have h16 : (4 : ℝ) = Real.logb 2 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [h16]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hκ)
  have hρ_pos : (0 : ℝ) < ρ := by linarith
  have hε_lt : ε < 1 / 2 := by
    by_contra hge
    push Not at hge
    have hle1 : (κ : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hκ_gt1.le (by linarith)
    linarith
  have hlog_ρ : Real.logb 2 ρ ≤ (1 / 2 - ε) * Real.logb 2 κ := by
    calc Real.logb 2 ρ ≤ Real.logb 2 ((κ : ℝ) ^ ((1 : ℝ) / 2 - ε)) :=
          Real.logb_le_logb_of_le (by norm_num) hρ_pos hρ_hi
      _ = (1 / 2 - ε) * Real.logb 2 κ := Real.logb_rpow_eq_mul_logb_of_pos hκ_pos
  have hlog_div : 2 * ε * Real.logb 2 κ ≤ Real.logb 2 ((κ : ℝ) / (ρ : ℝ) ^ 2) := by
    rw [Real.logb_div hκ_pos.ne' (pow_ne_zero 2 hρ_pos.ne'), Real.logb_pow]
    push_cast; linarith
  have hpos_div : 0 < Real.logb 2 ((κ : ℝ) / (ρ : ℝ) ^ 2) :=
    lt_of_lt_of_le (by positivity) hlog_div
  have hgt1 : 1 < (κ : ℝ) / (ρ : ℝ) ^ 2 := by
    by_contra hle
    push Not at hle
    have : Real.logb 2 ((κ : ℝ) / (ρ : ℝ) ^ 2) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (by positivity) hle
    linarith
  have hρ2_lt : (ρ : ℝ) ^ 2 < κ := (one_lt_div (sq_pos_of_pos hρ_pos)).1 hgt1
  exact ⟨hL_ge4, hε_lt, hρ2_lt, hlog_div⟩

private theorem reindex_to_fin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ∃ (n : ℕ) (g : (Fin n → Bool) → Bool),
      rank g = rank f ∧ sparsity g = sparsity f ∧ maxSuppEntropy g = maxSuppEntropy f ∧
      maxRankEntropy g = maxRankEntropy f ∧ weight g = weight f :=
  ⟨Fintype.card ι, reindexBool (Fintype.equivFin ι) f,
    fourier_invariants_reindexBool (Fintype.equivFin ι) f⟩

end DyadicAndLogHelpers

section ParameterSettingClaims

/-- Claim `claim:setting parameters for tightstraightline` (`main.tex:2347`) and Claim
`claim:setting parameters for tightstraightline for k''` (`main.tex:2388`): for all `ρ, κ, κ' ∈ ℕ`
with `κ ≥ 16`, all `ε > 0` with `log₂ κ ≤ ρ ≤ κ^(1/2 - ε)`, and `(κ log₂ κ) / ρ ≤ κ' ≤ κ`,
dyadically rounding `t ≈ 2 ρ / log₂ κ`, `t' ≈ κ (log₂ κ / ρ)^2`, and `a ≈ 4 κ' log₂ κ / ρ` in
`AD_{t, t', a}` yields:
* `2 ε ρ ≤ r(AD_{t, t', a}) ≤ 10 ρ`,
* `(1 / 8) κ ≤ k(AD_{t, t', a}) ≤ 12 κ`,
* `κ' ≤ k'(AD_{t, t', a}) = k''(AD_{t, t', a}) ≤ 4 κ'`,
* `(1 / 2) · (1 / κ) (ρ / log₂ κ)^2 ≤ δ(AD_{t, t', a}) ≤ 2 · (1 / κ) (ρ / log₂ κ)^2`. -/
public theorem setting_params_tight_line_k' {ρ κ κ' : ℕ} {ε : ℝ} (hκ : 16 ≤ κ) (hε : 0 < ε)
    (hρ_lo : Real.logb 2 κ ≤ ρ) (hρ_hi : (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε))
    (hκ'_lo : (κ : ℝ) * Real.logb 2 κ / ρ ≤ κ') (hκ'_hi : κ' ≤ κ) :
    ∃ m m' ma : ℕ,
      let f := adHugeAnd m m' ma
      let L := Real.logb 2 κ
      (2 * ε * (ρ : ℝ) ≤ rank f ∧ (rank f : ℝ) ≤ 10 * (ρ : ℝ)) ∧
      ((1 / 8 : ℝ) * (κ : ℝ) ≤ sparsity f ∧ (sparsity f : ℝ) ≤ 12 * (κ : ℝ)) ∧
      ((κ' : ℝ) ≤ maxSuppEntropy f ∧ maxSuppEntropy f ≤ 4 * (κ' : ℝ)) ∧
      maxRankEntropy f = maxSuppEntropy f ∧
      ((1 / 2 : ℝ) * ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2) ≤ weight f ∧
        weight f ≤ 2 * ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2)) := by
  obtain ⟨hL_ge4, _, hρ2_lt, hlog_div⟩ := logb_kappa_div_rho_sq hκ hε hρ_lo hρ_hi
  set L := Real.logb 2 κ
  have hL_pos : 0 < L := by linarith
  have hρ_pos : (0 : ℝ) < ρ := by linarith
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hκ'_r : (κ' : ℝ) ≤ κ := by exact_mod_cast hκ'_hi
  let Xt : ℝ := 2 * (ρ : ℝ) / L
  let Xt' : ℝ := (κ : ℝ) * L ^ 2 / (ρ : ℝ) ^ 2
  let Xa : ℝ := 4 * (κ' : ℝ) * L / (ρ : ℝ)
  have hXt_ge2 : 2 ≤ Xt := by
    dsimp [Xt]; rw [le_div_iff₀ hL_pos]; linarith
  have hXt'_ge16 : 16 ≤ Xt' := by
    dsimp [Xt']; rw [le_div_iff₀ (sq_pos_of_pos hρ_pos)]
    have : 16 * (ρ : ℝ) ^ 2 ≤ L ^ 2 * (ρ : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith
  have hXa_ge_4Xt' : 4 * Xt' ≤ Xa := by
    have hmul := mul_le_mul_of_nonneg_right hκ'_lo (div_nonneg (by linarith) hρ_pos.le : 0 ≤
      4 * L / ρ)
    calc 4 * Xt' = ((κ : ℝ) * L / ρ) * (4 * L / ρ) := by dsimp [Xt']; ring
      _ ≤ (κ' : ℝ) * (4 * L / ρ) := hmul
      _ = Xa := by dsimp [Xa]; ring
  let m := dyadicExp Xt
  let m' := dyadicExp Xt'
  let ma := dyadicExp Xa
  have hm1 : 1 ≤ m := le_dyadicExp_of_pow_le (k := 1) (by norm_num; linarith)
  have hm'1 : 1 ≤ m' := le_dyadicExp_of_pow_le (k := 1) (by norm_num; linarith)
  obtain ⟨ht_lo, ht_hi⟩ := dyadicExp_spec (X := Xt) (by linarith)
  obtain ⟨ht'_lo, ht'_hi⟩ := dyadicExp_spec (X := Xt') (by linarith)
  obtain ⟨ha_lo, ha_hi⟩ := dyadicExp_spec (X := Xa) (by linarith)
  have hma : m' + 1 ≤ ma := by
    apply le_dyadicExp_of_pow_le
    rw [pow_succ]; linarith
  refine ⟨m, m', ma, ?_⟩
  obtain ⟨hr, hk, hk', hk'', hδ⟩ := properties_of_adHugeAnd hm1 hm'1 hma
  set t := 2 ^ m
  set t' := 2 ^ m'
  set a := 2 ^ ma
  change (2 : ℝ) ^ m ≤ Xt at ht_hi
  change Xt / 2 < (2 : ℝ) ^ m at ht_lo
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht'_pos : (0 : ℝ) < (t' : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have ht_r : (t : ℝ) = (2 : ℝ) ^ m := by dsimp [t]; push_cast; rfl
  have ht'_r : (t' : ℝ) = (2 : ℝ) ^ m' := by dsimp [t']; push_cast; rfl
  have ha_r : (a : ℝ) = (2 : ℝ) ^ ma := by dsimp [a]; push_cast; rfl
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by
    rw [ht_r]; exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hm1)
  have ht'_ge2 : (2 : ℝ) ≤ (t' : ℝ) := by
    rw [ht'_r]; exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hm'1)
  have ha_ge_2t' : 2 * (t' : ℝ) ≤ (a : ℝ) := by
    rw [ha_r, ht'_r]
    calc 2 * (2 : ℝ) ^ m' = (2 : ℝ) ^ (m' + 1) := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ ma := pow_le_pow_right₀ (by norm_num) hma
  have hκ_ge16 : (16 : ℝ) ≤ κ := by exact_mod_cast hκ
  -- 1. Rank bounds: 2 ε ρ ≤ r ≤ 10 ρ
  have hr_lb : 2 * ε * (ρ : ℝ) ≤ rank (adHugeAnd m m' ma) := by
    have hr_ge : t * m' ≤ rank (adHugeAnd m m' ma) := by
      rw [hr]
      have ht1 : 1 ≤ t := Nat.one_le_two_pow
      have h1 : (t - 1) * m' + m' = t * m' := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel ht1]
      omega
    have hm'_lb : 2 * ε * L ≤ (m' : ℝ) := by
      have hlog_t' : (m' : ℝ) = Real.logb 2 ((2 : ℝ) ^ m') := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      have hhalf : (κ : ℝ) / (ρ : ℝ) ^ 2 ≤ Xt' / 2 := by
        dsimp [Xt']
        have hL2 : (2 : ℝ) ≤ L ^ 2 := by
          calc (2 : ℝ) ≤ 4 ^ 2 := by norm_num
            _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL_ge4 2
        calc (κ : ℝ) / (ρ : ℝ) ^ 2 = ((κ : ℝ) * 2 / (ρ : ℝ) ^ 2) / 2 := by ring
          _ ≤ ((κ : ℝ) * L ^ 2 / (ρ : ℝ) ^ 2) / 2 := by gcongr
      rw [hlog_t']
      exact hlog_div.trans (Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (hhalf.trans ht'_lo.le))
    have ht_ge_ρL : (ρ : ℝ) / L ≤ (t : ℝ) := by
      rw [ht_r]; dsimp [Xt] at ht_lo
      calc (ρ : ℝ) / L = 2 * (ρ : ℝ) / L / 2 := by ring
        _ ≤ (2 : ℝ) ^ m := ht_lo.le
    calc 2 * ε * (ρ : ℝ) = ((ρ : ℝ) / L) * (2 * ε * L) := by field_simp
      _ ≤ (t : ℝ) * (m' : ℝ) := mul_le_mul ht_ge_ρL hm'_lb (by positivity) ht_pos.le
      _ ≤ rank (adHugeAnd m m' ma) := by exact_mod_cast hr_ge
  have hr_ub : (rank (adHugeAnd m m' ma) : ℝ) ≤ 10 * (ρ : ℝ) := by
    have hL_div_ρ : L / ρ ≤ 1 := (div_le_one hρ_pos).2 hρ_lo
    have hm'_le : (m' : ℝ) ≤ 3 * L := by
      have ht'_ub : (2 : ℝ) ^ m' ≤ (κ : ℝ) ^ (3 : ℕ) := by
        calc (2 : ℝ) ^ m' ≤ Xt' := ht'_hi
          _ = (κ : ℝ) * (L / ρ) ^ 2 := by dsimp [Xt']; ring
          _ ≤ (κ : ℝ) * 1 ^ 2 := by gcongr
          _ = (κ : ℝ) ^ (1 : ℕ) := by ring
          _ ≤ (κ : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ht'_ub
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at h
      simpa using h
    have hma_le : (ma : ℝ) ≤ 2 * L := by
      have ha_ub : (2 : ℝ) ^ ma ≤ (κ : ℝ) ^ (2 : ℕ) := by
        calc (2 : ℝ) ^ ma ≤ Xa := ha_hi
          _ = 4 * (κ' : ℝ) * (L / ρ) := by dsimp [Xa]; ring
          _ ≤ 4 * (κ : ℝ) * 1 :=
              mul_le_mul (by linarith) hL_div_ρ (by positivity) (by positivity)
          _ ≤ (κ : ℝ) * (κ : ℝ) := by
              have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ κ by linarith) hκ_pos.le
              linarith
          _ = (κ : ℝ) ^ (2 : ℕ) := by ring
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ha_ub
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at h
      simpa using h
    have hm_le : (m : ℝ) ≤ 2 * L := by
      have ht_ub : (2 : ℝ) ^ m ≤ (κ : ℝ) ^ (2 : ℕ) := by
        have hρ_le_κ : (ρ : ℝ) ≤ κ := by
          have h1 : (1 : ℝ) ≤ ρ := by linarith
          have := mul_le_mul_of_nonneg_right h1 hρ_pos.le
          linarith [show (ρ : ℝ) * ρ = (ρ : ℝ) ^ 2 by ring]
        calc (2 : ℝ) ^ m ≤ 2 * (ρ : ℝ) / L := ht_hi
          _ ≤ 2 * (ρ : ℝ) / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          _ ≤ (κ : ℝ) * (κ : ℝ) := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ κ by linarith) hκ_pos.le
              linarith
          _ = (κ : ℝ) ^ (2 : ℕ) := by ring
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ht_ub
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at h
      simpa using h
    have hr_le : (rank (adHugeAnd m m' ma) : ℝ) ≤ (t : ℝ) * (m' : ℝ) + (ma : ℝ) + (m : ℝ) := by
      have hnat : rank (adHugeAnd m m' ma) ≤ t * m' + ma + m := by
        rw [hr]; gcongr; exact Nat.sub_le t 1
      exact_mod_cast hnat
    have ht_ub' : (t : ℝ) * L ≤ 2 * (ρ : ℝ) := by
      rw [ht_r]; exact (le_div_iff₀ hL_pos).1 ht_hi
    have h2L_le : 2 * L ≤ (t : ℝ) * L := mul_le_mul_of_nonneg_right ht_ge2 hL_pos.le
    calc (rank (adHugeAnd m m' ma) : ℝ)
        ≤ (t : ℝ) * (3 * L) + 2 * L + 2 * L := by
          linarith [mul_le_mul_of_nonneg_left hm'_le ht_pos.le]
      _ ≤ (t : ℝ) * (3 * L) + 2 * ((t : ℝ) * L) := by linarith
      _ = 5 * ((t : ℝ) * L) := by ring
      _ ≤ 10 * (ρ : ℝ) := by linarith
  -- 2. Sparsity bounds: (1/8) κ ≤ k ≤ 12 κ
  have hk_lb : (1 / 8 : ℝ) * (κ : ℝ) ≤ sparsity (adHugeAnd m m' ma) := by
    have ht1 : 1 ≤ t := Nat.one_le_two_pow
    have ht'1 : 1 ≤ t' := Nat.one_le_two_pow
    have hk_r : (sparsity (adHugeAnd m m' ma) : ℝ) =
        ((t : ℝ) - 1) * ((t' : ℝ) - 1) * (t : ℝ) + (t : ℝ) * (a : ℝ) := by
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub ht1, Nat.cast_sub ht'1, Nat.cast_one]
    have h1 : (1 / 4 : ℝ) * ((t : ℝ) ^ 2 * (t' : ℝ)) ≤
        ((t : ℝ) - 1) * ((t' : ℝ) - 1) * (t : ℝ) := by
      have hp : ((t : ℝ) / 2) * ((t' : ℝ) / 2) ≤ ((t : ℝ) - 1) * ((t' : ℝ) - 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_right hp ht_pos.le
      linarith
    have ht2 : ((ρ : ℝ) / L) ^ 2 ≤ (t : ℝ) ^ 2 := by
      rw [ht_r]
      have hge : (ρ : ℝ) / L ≤ (2 : ℝ) ^ m := by
        dsimp [Xt] at ht_lo
        calc (ρ : ℝ) / L = 2 * (ρ : ℝ) / L / 2 := by ring
          _ ≤ (2 : ℝ) ^ m := ht_lo.le
      exact pow_le_pow_left₀ (by positivity) hge 2
    have hprod : (1 / 2 : ℝ) * (κ : ℝ) ≤ (t : ℝ) ^ 2 * (t' : ℝ) := by
      calc (1 / 2 : ℝ) * (κ : ℝ) = ((ρ : ℝ) / L) ^ 2 * (Xt' / 2) := by
            dsimp [Xt']; field_simp
        _ ≤ (t : ℝ) ^ 2 * (t' : ℝ) := by
            rw [ht'_r]; exact mul_le_mul ht2 ht'_lo.le (by positivity) (sq_nonneg _)
    have hta : 0 ≤ (t : ℝ) * (a : ℝ) := by positivity
    linarith
  have hk_ub : (sparsity (adHugeAnd m m' ma) : ℝ) ≤ 12 * (κ : ℝ) := by
    have hnat : sparsity (adHugeAnd m m' ma) ≤ t ^ 2 * t' + t * a := by
      rw [hk]
      have : (t - 1) * (t' - 1) * t ≤ t * t' * t := by
        gcongr <;> exact Nat.sub_le _ 1
      calc (t - 1) * (t' - 1) * t + t * a ≤ t * t' * t + t * a := by omega
        _ = t ^ 2 * t' + t * a := by ring
    have ht2t' : (t : ℝ) ^ 2 * (t' : ℝ) ≤ 4 * (κ : ℝ) := by
      rw [ht_r, ht'_r]
      calc ((2 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ m' ≤ Xt ^ 2 * Xt' :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) ht_hi 2) ht'_hi
              (by positivity) (sq_nonneg _)
        _ = 4 * (κ : ℝ) := by dsimp [Xt, Xt']; field_simp; ring
    have hta : (t : ℝ) * (a : ℝ) ≤ 8 * (κ' : ℝ) := by
      rw [ht_r, ha_r]
      calc (2 : ℝ) ^ m * (2 : ℝ) ^ ma ≤ Xt * Xa :=
            mul_le_mul ht_hi ha_hi (by positivity) (by positivity)
        _ = 8 * (κ' : ℝ) := by dsimp [Xt, Xa]; field_simp; ring
    have hk_le : (sparsity (adHugeAnd m m' ma) : ℝ) ≤
      (t : ℝ) ^ 2 * (t' : ℝ) + (t : ℝ) * (a : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- 3. k' and k'' bounds: κ' ≤ k' = k'' ≤ 4 κ'
  have hk'_bounds :
      (κ' : ℝ) ≤ maxSuppEntropy (adHugeAnd m m' ma) ∧
      maxSuppEntropy (adHugeAnd m m' ma) ≤ 4 * (κ' : ℝ) := by
    rw [hk']
    refine ⟨?_, ?_⟩
    · have : 2 * (κ' : ℝ) ≤ (t : ℝ) * (a : ℝ) := by
        rw [ht_r, ha_r]
        calc 2 * (κ' : ℝ) = (Xt / 2) * (Xa / 2) := by dsimp [Xt, Xa]; field_simp; ring
          _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ ma :=
              mul_le_mul ht_lo.le ha_lo.le (by positivity) (by positivity)
      linarith
    · have : (t : ℝ) * (a : ℝ) ≤ 8 * (κ' : ℝ) := by
        rw [ht_r, ha_r]
        calc (2 : ℝ) ^ m * (2 : ℝ) ^ ma ≤ Xt * Xa :=
              mul_le_mul ht_hi ha_hi (by positivity) (by positivity)
          _ = 8 * (κ' : ℝ) := by dsimp [Xt, Xa]; field_simp; ring
      linarith
  -- 4. Weight bounds: (1/2) (1/κ) (ρ/L)^2 ≤ δ ≤ 2 (1/κ) (ρ/L)^2
  have hδ_bounds :
      (1 / 2 : ℝ) * ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2) ≤ weight (adHugeAnd m m' ma) ∧
      weight (adHugeAnd m m' ma) ≤ 2 * ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2) := by
    rw [hδ]
    have hinv_Xt' : 1 / Xt' = (1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2 := by
      dsimp [Xt']; field_simp
    have hδ_lo : 1 / (2 * (t' : ℝ)) ≤
        1 / (t' : ℝ) + 1 / ((a : ℝ) * (t : ℝ)) - 1 / ((t : ℝ) * (t' : ℝ)) := by
      have h1 : 1 / ((t : ℝ) * (t' : ℝ)) ≤ 1 / (2 * (t' : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ht_ge2 ht'_pos.le)
      have h2 : 0 < 1 / ((a : ℝ) * (t : ℝ)) := by positivity
      have h3 : 1 / (t' : ℝ) - 1 / (2 * (t' : ℝ)) = 1 / (2 * (t' : ℝ)) := by field_simp; ring
      linarith
    have hδ_hi :
        1 / (t' : ℝ) + 1 / ((a : ℝ) * (t : ℝ)) - 1 / ((t : ℝ) * (t' : ℝ)) ≤ 1 / (t' : ℝ) := by
      have hta_ge : (t : ℝ) * (t' : ℝ) ≤ (a : ℝ) * (t : ℝ) := by
        have := mul_le_mul_of_nonneg_right (by linarith : (t' : ℝ) ≤ a) ht_pos.le
        linarith
      have : 1 / ((a : ℝ) * (t : ℝ)) ≤ 1 / ((t : ℝ) * (t' : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hta_ge
      linarith
    refine ⟨?_, ?_⟩
    · calc (1 / 2 : ℝ) * ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2)
          = 1 / (2 * Xt') := by rw [← hinv_Xt']; ring
        _ ≤ 1 / (2 * (t' : ℝ)) := by
            rw [ht'_r]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
        _ ≤ _ := hδ_lo
    · calc _ ≤ 1 / (t' : ℝ) := hδ_hi
        _ ≤ 1 / (Xt' / 2) := by
            rw [ht'_r]; exact one_div_le_one_div_of_le (by positivity) ht'_lo.le
        _ = 2 * ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2) := by rw [← hinv_Xt']; ring
  exact ⟨⟨hr_lb, hr_ub⟩, ⟨hk_lb, hk_ub⟩, hk'_bounds, hk''.trans hk'.symm, hδ_bounds⟩

/-- Claim `claim:setting parameters for tightstraightline for k''` (`main.tex:2388`): follows
directly from `setting_params_tight_line_k'` since `k'(AD_{t, t', a}) = k''(AD_{t, t', a})`. -/
public theorem setting_params_tight_line_k'' {ρ κ κ'' : ℕ} {ε : ℝ} (hκ : 16 ≤ κ) (hε : 0 < ε)
    (hρ_lo : Real.logb 2 κ ≤ ρ) (hρ_hi : (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε))
    (hκ''_lo : (κ : ℝ) * Real.logb 2 κ / ρ ≤ κ'') (hκ''_hi : κ'' ≤ κ) :
    ∃ m m' ma : ℕ,
      let f := adHugeAnd m m' ma
      let L := Real.logb 2 κ
      (2 * ε * (ρ : ℝ) ≤ rank f ∧ (rank f : ℝ) ≤ 10 * (ρ : ℝ)) ∧
      ((1 / 8 : ℝ) * (κ : ℝ) ≤ sparsity f ∧ (sparsity f : ℝ) ≤ 12 * (κ : ℝ)) ∧
      ((κ'' : ℝ) ≤ maxRankEntropy f ∧ maxRankEntropy f ≤ 4 * (κ'' : ℝ)) ∧
      ((1 / 2 : ℝ) * ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2) ≤ weight f ∧
        weight f ≤ 2 * ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2)) := by
  obtain ⟨m, m', ma, hr, hk, hk', heq, hδ⟩ :=
    setting_params_tight_line_k' hκ hε hρ_lo hρ_hi hκ''_lo hκ''_hi
  exact ⟨m, m', ma, hr, hk, by rwa [heq], hδ⟩

/-- Claim `claim:setting parameters for tight curve` (`main.tex:2362`): for all `ρ, κ, κ' ∈ ℕ` with
`κ ≥ 16`, all `ε > 0` with `log₂ κ ≤ ρ ≤ κ^(1/2 - ε)`, and `√κ ≤ κ' ≤ (κ log₂ κ) / ρ`, dyadically
rounding `t ≈ 2 ρ / log₂ κ`, `t' ≈ 4 κ'^2 / κ`, and `ℓ = 4^s ≈ ((κ log₂ κ) / (κ' ρ))^2` in
`AAB_{t, t', ℓ}` (instantiated with the inner-product bent function `innerProductBent s`) yields:
* `2 ε ρ ≤ r(AAB_{t, t', ℓ}) ≤ 8 ρ`,
* `κ ≤ k(AAB_{t, t', ℓ}) ≤ 128 κ`,
* `κ' ≤ k'(AAB_{t, t', ℓ}) ≤ 8 κ'`,
* `(1 / 4) (κ / κ'^2) ≤ δ(AAB_{t, t', ℓ}) ≤ (1 / 2) (κ / κ'^2)`. -/
public theorem setting_params_tight_curve_k' {ρ κ κ' : ℕ} {ε : ℝ} (hκ : 16 ≤ κ) (hε : 0 < ε)
    (hρ_lo : Real.logb 2 κ ≤ ρ) (hρ_hi : (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε))
    (hκ'_lo : Real.sqrt κ ≤ κ') (hκ'_hi : (κ' : ℝ) ≤ (κ : ℝ) * Real.logb 2 κ / ρ) :
    ∃ m m' s : ℕ,
      let f := adAndOfBent m m' (2 * s) (innerProductBent s)
      (2 * ε * (ρ : ℝ) ≤ rank f ∧ (rank f : ℝ) ≤ 8 * (ρ : ℝ)) ∧
      ((κ : ℝ) ≤ sparsity f ∧ (sparsity f : ℝ) ≤ 128 * (κ : ℝ)) ∧
      ((κ' : ℝ) ≤ maxSuppEntropy f ∧ maxSuppEntropy f ≤ 8 * (κ' : ℝ)) ∧
      ((1 / 4 : ℝ) * ((κ : ℝ) / (κ' : ℝ) ^ 2) ≤ weight f ∧
        weight f ≤ (1 / 2 : ℝ) * ((κ : ℝ) / (κ' : ℝ) ^ 2)) := by
  obtain ⟨hL_ge4, _, hρ2_lt, hlog_div⟩ := logb_kappa_div_rho_sq hκ hε hρ_lo hρ_hi
  set L := Real.logb 2 κ
  have hL_pos : 0 < L := by linarith
  have hρ_pos : (0 : ℝ) < ρ := by linarith
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hκ_ge16 : (16 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hκ'_pos : (0 : ℝ) < κ' := lt_of_lt_of_le (Real.sqrt_pos.2 hκ_pos) hκ'_lo
  have hκ'_sq : (κ : ℝ) ≤ (κ' : ℝ) ^ 2 := by
    calc (κ : ℝ) = Real.sqrt κ ^ 2 := (Real.sq_sqrt hκ_pos.le).symm
      _ ≤ (κ' : ℝ) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg κ]) hκ'_lo
  let Xt : ℝ := 2 * (ρ : ℝ) / L
  let Xt' : ℝ := 4 * (κ' : ℝ) ^ 2 / (κ : ℝ)
  let Yℓ : ℝ := (κ : ℝ) * L / ((κ' : ℝ) * (ρ : ℝ))
  let Xℓ : ℝ := Yℓ ^ 2
  have hXt_ge2 : 2 ≤ Xt := (le_div_iff₀ hL_pos).2 (by linarith)
  have hXt'_ge4 : 4 ≤ Xt' := (le_div_iff₀ hκ_pos).2 (by linarith)
  have hYℓ_ge1 : 1 ≤ Yℓ := by
    dsimp [Yℓ]
    rw [one_le_div (mul_pos hκ'_pos hρ_pos)]
    exact (le_div_iff₀ hρ_pos).1 hκ'_hi
  have hXℓ_ge1 : 1 ≤ Xℓ := by dsimp [Xℓ]; nlinarith
  let m := dyadicExp Xt
  let m' := dyadicExp Xt'
  let s := evenDyadicHalf Xℓ
  have hm1 : 1 ≤ m := le_dyadicExp_of_pow_le (k := 1) (by norm_num; linarith)
  have hm'2 : 2 ≤ m' := le_dyadicExp_of_pow_le (k := 2) (by norm_num; linarith)
  obtain ⟨ht_lo, ht_hi⟩ := dyadicExp_spec (X := Xt) (by linarith)
  obtain ⟨ht'_lo, ht'_hi⟩ := dyadicExp_spec (X := Xt') (by linarith)
  obtain ⟨hs1, hℓ_lo, hℓ_hi⟩ := evenDyadicHalf_spec hXℓ_ge1
  refine ⟨m, m', s, ?_⟩
  obtain ⟨hr, hk, hk', _, hδ⟩ :=
    properties_of_adAndOfBent hm1 hm'2 (show 1 ≤ 2 * s by omega) (isBent_innerProductBent s)
  set t := 2 ^ m
  set t' := 2 ^ m'
  set ℓ := 2 ^ (2 * s)
  have ht_r : (t : ℝ) = (2 : ℝ) ^ m := by dsimp [t]; push_cast; rfl
  have ht'_r : (t' : ℝ) = (2 : ℝ) ^ m' := by dsimp [t']; push_cast; rfl
  have hℓ_r : (ℓ : ℝ) = (2 : ℝ) ^ (2 * s) := by dsimp [ℓ]; push_cast; rfl
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by
    rw [ht_r]; exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hm1)
  have ht'_ge4 : 4 ≤ t' := Nat.pow_le_pow_right (n := 2) (by omega) (i := 2) hm'2
  have hℓ_ge4 : 4 ≤ ℓ :=
    Nat.pow_le_pow_right (n := 2) (by omega) (i := 2) (show 2 ≤ 2 * s by omega)
  -- Product ℓ * t' ∈ [2 κ (L/ρ)^2, 16 κ (L/ρ)^2]
  have hℓt'_lo : 2 * (κ : ℝ) * (L / ρ) ^ 2 ≤ (ℓ : ℝ) * (t' : ℝ) := by
    rw [hℓ_r, ht'_r]
    calc 2 * (κ : ℝ) * (L / ρ) ^ 2 = Xℓ * (Xt' / 2) := by
          dsimp [Xℓ, Yℓ, Xt']; field_simp; ring
      _ ≤ (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ m' :=
          mul_le_mul hℓ_lo.le ht'_lo.le (by positivity) (by positivity)
  have hℓt'_hi : (ℓ : ℝ) * (t' : ℝ) ≤ 16 * (κ : ℝ) * (L / ρ) ^ 2 := by
    rw [hℓ_r, ht'_r]
    calc (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ m' ≤ (4 * Xℓ) * Xt' :=
          mul_le_mul hℓ_hi ht'_hi (by positivity) (by positivity)
      _ = 16 * (κ : ℝ) * (L / ρ) ^ 2 := by dsimp [Xℓ, Yℓ, Xt']; field_simp; ring
  -- 1. Rank: 2 ε ρ ≤ r ≤ 8 ρ
  have hlog_ℓt' : ((m' + 2 * s : ℕ) : ℝ) = Real.logb 2 ((ℓ : ℝ) * (t' : ℝ)) := by
    rw [hℓ_r, ht'_r, mul_comm ((2 : ℝ) ^ (2 * s)), ← pow_add, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  have ht_ge_ρL : (ρ : ℝ) / L ≤ (t : ℝ) := by
    rw [ht_r]; dsimp [Xt] at ht_lo
    calc (ρ : ℝ) / L = 2 * (ρ : ℝ) / L / 2 := by ring
      _ ≤ (2 : ℝ) ^ m := ht_lo.le
  have hr_lb : 2 * ε * (ρ : ℝ) ≤ rank (adAndOfBent m m' (2 * s) (innerProductBent s)) := by
    have h1 : 2 * ε * L ≤ ((m' + 2 * s : ℕ) : ℝ) := by
      rw [hlog_ℓt']
      have hge : (κ : ℝ) / (ρ : ℝ) ^ 2 ≤ (ℓ : ℝ) * (t' : ℝ) := by
        have h2L2 : (1 : ℝ) ≤ 2 * L ^ 2 := by
          have : (4 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL_ge4 2
          linarith
        calc (κ : ℝ) / (ρ : ℝ) ^ 2 = 1 * ((κ : ℝ) / (ρ : ℝ) ^ 2) := (one_mul _).symm
          _ ≤ (2 * L ^ 2) * ((κ : ℝ) / (ρ : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right h2L2 (by positivity)
          _ = 2 * (κ : ℝ) * (L / ρ) ^ 2 := by ring
          _ ≤ (ℓ : ℝ) * (t' : ℝ) := hℓt'_lo
      exact hlog_div.trans (Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hge)
    have hnat : t * (m' + 2 * s) ≤ rank (adAndOfBent m m' (2 * s) (innerProductBent s)) := by
      rw [hr]; omega
    calc 2 * ε * (ρ : ℝ) = ((ρ : ℝ) / L) * (2 * ε * L) := by field_simp
      _ ≤ (t : ℝ) * ((m' + 2 * s : ℕ) : ℝ) :=
          mul_le_mul ht_ge_ρL h1 (by positivity) ht_pos.le
      _ ≤ _ := by exact_mod_cast hnat
  have hr_ub : (rank (adAndOfBent m m' (2 * s) (innerProductBent s)) : ℝ) ≤ 8 * (ρ : ℝ) := by
    have h1 : ((m' + 2 * s : ℕ) : ℝ) ≤ 2 * L := by
      rw [hlog_ℓt']
      have hle : (ℓ : ℝ) * (t' : ℝ) ≤ (κ : ℝ) ^ (2 : ℕ) := by
        have hdiv : (L / ρ) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) ((div_le_one hρ_pos).2 hρ_lo) 2
        calc (ℓ : ℝ) * (t' : ℝ) ≤ 16 * (κ : ℝ) * (L / ρ) ^ 2 := hℓt'_hi
          _ ≤ 16 * (κ : ℝ) * 1 ^ 2 := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = 16 * (κ : ℝ) := by ring
          _ ≤ (κ : ℝ) * (κ : ℝ) := mul_le_mul_of_nonneg_right hκ_ge16 hκ_pos.le
          _ = (κ : ℝ) ^ (2 : ℕ) := by ring
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
      rw [Real.logb_pow] at h; simpa using h
    have hm_le : (m : ℝ) ≤ 2 * L := by
      have ht_ub : (2 : ℝ) ^ m ≤ (κ : ℝ) ^ (2 : ℕ) := by
        have hρ_le_κ : (ρ : ℝ) ≤ κ := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ρ by linarith) hρ_pos.le
          linarith [show (ρ : ℝ) * ρ = (ρ : ℝ) ^ 2 by ring]
        calc (2 : ℝ) ^ m ≤ 2 * (ρ : ℝ) / L := ht_hi
          _ ≤ 2 * (ρ : ℝ) / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          _ ≤ (κ : ℝ) * (κ : ℝ) := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ κ by linarith) hκ_pos.le
              linarith
          _ = (κ : ℝ) ^ (2 : ℕ) := by ring
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ht_ub
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at h
      simpa using h
    have htL : (t : ℝ) * L ≤ 2 * (ρ : ℝ) := by rw [ht_r]; exact (le_div_iff₀ hL_pos).1 ht_hi
    have h2L_le : 2 * L ≤ (t : ℝ) * L := mul_le_mul_of_nonneg_right ht_ge2 hL_pos.le
    rw [hr, Nat.cast_add, Nat.cast_mul]
    calc (t : ℝ) * ((m' + 2 * s : ℕ) : ℝ) + (m : ℝ)
        ≤ (t : ℝ) * (2 * L) + 2 * L := by linarith [mul_le_mul_of_nonneg_left h1 ht_pos.le]
      _ ≤ (t : ℝ) * (2 * L) + 2 * ((t : ℝ) * L) := by linarith
      _ = 4 * ((t : ℝ) * L) := by ring
      _ ≤ 8 * (ρ : ℝ) := by linarith
  -- 2. Sparsity: κ ≤ k ≤ 128 κ
  have heven : 2 ∣ t' := dvd_pow_self 2 (by omega)
  have hk_cast : (sparsity (adAndOfBent m m' (2 * s) (innerProductBent s)) : ℝ) =
      1 + (t : ℝ) ^ 2 * (((ℓ : ℝ) + 1) * (t' : ℝ) / 2 - 1) := by
    have hdiv_ge1 : 1 ≤ (ℓ + 1) * t' / 2 := by
      have : 4 ≤ (ℓ + 1) * t' := ht'_ge4.trans (Nat.le_mul_of_pos_left t' (Nat.succ_pos ℓ))
      omega
    have hdiv_r : (((ℓ + 1) * t' / 2 : ℕ) : ℝ) = ((ℓ : ℝ) + 1) * (t' : ℝ) / 2 := by
      rcases heven with ⟨q, hq⟩
      have hq_eq : (ℓ + 1) * (2 * q) / 2 = (ℓ + 1) * q := by
        rw [show (ℓ + 1) * (2 * q) = 2 * ((ℓ + 1) * q) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hq, hq_eq]; push_cast; ring
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hdiv_ge1, hdiv_r, Nat.cast_one]
  have ht'_r4 : (4 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge4
  have hℓ_r4 : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge4
  have hk_lb : (κ : ℝ) ≤ sparsity (adAndOfBent m m' (2 * s) (innerProductBent s)) := by
    have hmid : (ℓ : ℝ) * (t' : ℝ) / 2 ≤ ((ℓ : ℝ) + 1) * (t' : ℝ) / 2 - 1 := by linarith
    have ht2 : ((ρ : ℝ) / L) ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge_ρL 2
    calc (κ : ℝ) = ((ρ : ℝ) / L) ^ 2 * (2 * (κ : ℝ) * (L / ρ) ^ 2) / 2 := by field_simp
      _ ≤ (t : ℝ) ^ 2 * ((ℓ : ℝ) * (t' : ℝ)) / 2 := by
          have := mul_le_mul ht2 hℓt'_lo (by positivity) (sq_nonneg _)
          linarith
      _ ≤ 1 + (t : ℝ) ^ 2 * (((ℓ : ℝ) + 1) * (t' : ℝ) / 2 - 1) := by
          have := mul_le_mul_of_nonneg_left hmid (sq_nonneg (t : ℝ))
          linarith
      _ = _ := hk_cast.symm
  have hk_ub : (sparsity (adAndOfBent m m' (2 * s) (innerProductBent s)) : ℝ) ≤ 128 * (κ : ℝ) := by
    have hmid : ((ℓ : ℝ) + 1) * (t' : ℝ) / 2 - 1 ≤ (ℓ : ℝ) * (t' : ℝ) - 1 := by
      have : (t' : ℝ) ≤ (ℓ : ℝ) * (t' : ℝ) :=
        le_mul_of_one_le_left (by linarith) (by linarith)
      linarith
    have ht2 : (t : ℝ) ^ 2 ≤ (2 * (ρ : ℝ) / L) ^ 2 := by
      rw [ht_r]; exact pow_le_pow_left₀ (by positivity) ht_hi 2
    rw [hk_cast]
    calc 1 + (t : ℝ) ^ 2 * (((ℓ : ℝ) + 1) * (t' : ℝ) / 2 - 1)
        ≤ (t : ℝ) ^ 2 * ((ℓ : ℝ) * (t' : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hmid (sq_nonneg (t : ℝ))
          have h2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
            calc (1 : ℝ) ≤ 2 ^ 2 := by norm_num
              _ ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) ht_ge2 2
          linarith
      _ ≤ (2 * (ρ : ℝ) / L) ^ 2 * (16 * (κ : ℝ) * (L / ρ) ^ 2) :=
          mul_le_mul ht2 hℓt'_hi (by positivity) (by positivity)
      _ = 64 * (κ : ℝ) := by field_simp; ring
      _ ≤ 128 * (κ : ℝ) := by linarith
  -- 3. Max-supp-entropy: κ' ≤ k' ≤ 8 κ'
  have hsqrt_lo : Yℓ ≤ Real.sqrt (ℓ : ℝ) := by
    rw [hℓ_r, ← Real.sqrt_sq (by linarith : 0 ≤ Yℓ)]
    exact Real.sqrt_le_sqrt hℓ_lo.le
  have hsqrt_hi : Real.sqrt (ℓ : ℝ) ≤ 2 * Yℓ := by
    rw [hℓ_r, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * Yℓ)]
    exact Real.sqrt_le_sqrt (by dsimp [Xℓ] at hℓ_hi; linarith)
  have hk'_bounds :
      (κ' : ℝ) ≤ maxSuppEntropy (adAndOfBent m m' (2 * s) (innerProductBent s)) ∧
      maxSuppEntropy (adAndOfBent m m' (2 * s) (innerProductBent s)) ≤ 8 * (κ' : ℝ) := by
    rw [hk']
    refine ⟨?_, ?_⟩
    · have hprod : 2 * (κ' : ℝ) ≤ (t : ℝ) * (t' : ℝ) * Real.sqrt (ℓ : ℝ) := by
        rw [ht_r, ht'_r]
        calc 2 * (κ' : ℝ) = (Xt / 2) * (Xt' / 2) * Yℓ := by
              dsimp [Xt, Xt', Yℓ]; field_simp; ring
          _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m' * Real.sqrt (ℓ : ℝ) := by
              refine mul_le_mul (mul_le_mul ht_lo.le ht'_lo.le (by positivity) (by positivity))
                hsqrt_lo (by linarith) (by positivity)
      linarith
    · have hprod : (t : ℝ) * (t' : ℝ) * Real.sqrt (ℓ : ℝ) ≤ 16 * (κ' : ℝ) := by
        rw [ht_r, ht'_r]
        calc (2 : ℝ) ^ m * (2 : ℝ) ^ m' * Real.sqrt (ℓ : ℝ) ≤ Xt * Xt' * (2 * Yℓ) := by
              refine mul_le_mul (mul_le_mul ht_hi ht'_hi (by positivity) (by positivity))
                hsqrt_hi (by positivity) (by positivity)
          _ = 16 * (κ' : ℝ) := by dsimp [Xt, Xt', Yℓ]; field_simp; ring
      linarith
  -- 4. Weight: (1/4) (κ / κ'^2) ≤ δ ≤ (1/2) (κ / κ'^2)
  have hδ_bounds :
      (1 / 4 : ℝ) * ((κ : ℝ) / (κ' : ℝ) ^ 2) ≤
        weight (adAndOfBent m m' (2 * s) (innerProductBent s)) ∧
      weight (adAndOfBent m m' (2 * s) (innerProductBent s)) ≤
        (1 / 2 : ℝ) * ((κ : ℝ) / (κ' : ℝ) ^ 2) := by
    rw [hδ, ht'_r]
    refine ⟨?_, ?_⟩
    · calc (1 / 4 : ℝ) * ((κ : ℝ) / (κ' : ℝ) ^ 2) = 1 / Xt' := by dsimp [Xt']; field_simp
        _ ≤ 1 / (2 : ℝ) ^ m' := one_div_le_one_div_of_le (by positivity) ht'_hi
    · calc 1 / (2 : ℝ) ^ m' ≤ 1 / (Xt' / 2) := one_div_le_one_div_of_le (by positivity) ht'_lo.le
        _ = (1 / 2 : ℝ) * ((κ : ℝ) / (κ' : ℝ) ^ 2) := by dsimp [Xt']; field_simp; ring
  exact ⟨⟨hr_lb, hr_ub⟩, ⟨hk_lb, hk_ub⟩, hk'_bounds, hδ_bounds⟩

/-- Claim `claim: setting parameters for tight curve for k''` (`main.tex:2374`, proved uniformly on
the full interval `2 ρ ≤ κ'' ≤ (κ log₂ κ) / ρ`, which contains `[e ρ, (κ log₂ κ) / ρ]`): for all
`ρ, κ, κ'' ∈ ℕ` with `κ ≥ 16`, all `ε > 0` with `log₂ κ ≤ ρ ≤ κ^(1/2 - ε)`, and
`2 ρ ≤ κ'' ≤ (κ log₂ κ) / ρ`, dyadically rounding `t ≈ 4 ρ / log₂(κ''/ρ)`,
`t' ≈ 2 (κ''/ρ) log₂(κ''/ρ)`, and `p = ⌊log₂(4 κ / κ'')⌋` satisfies `2 ≤ p ≤ (t - 1) m'` and yields:
* `2 ρ ≤ r(mAD_{t, t', p}) ≤ 24 ρ`,
* `κ ≤ k(mAD_{t, t', p}) ≤ (128 / ε) κ`,
* `κ'' ≤ k''(mAD_{t, t', p}) ≤ 8 κ''`,
* `(1 / 2) · ρ / (κ'' log₂(κ''/ρ)) ≤ δ(mAD_{t, t', p}) ≤ ρ / (κ'' log₂(κ''/ρ))`. -/
public theorem setting_params_tight_curve_k'' {ρ κ κ'' : ℕ} {ε : ℝ} (hκ : 16 ≤ κ) (hε : 0 < ε)
    (hρ_lo : Real.logb 2 κ ≤ ρ) (hρ_hi : (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε))
    (hκ''_lo : 2 * (ρ : ℝ) ≤ κ'') (hκ''_hi : (κ'' : ℝ) ≤ (κ : ℝ) * Real.logb 2 κ / ρ) :
    ∃ (m m' p : ℕ) (u : Fin p ↪ NonFirstTargetVar m m'),
      let f := modifiedAd m m' p u
      (2 * (ρ : ℝ) ≤ rank f ∧ (rank f : ℝ) ≤ 24 * (ρ : ℝ)) ∧
      ((κ : ℝ) ≤ sparsity f ∧ (sparsity f : ℝ) ≤ 128 * (κ : ℝ) / ε) ∧
      ((κ'' : ℝ) ≤ maxRankEntropy f ∧ maxRankEntropy f ≤ 8 * (κ'' : ℝ)) ∧
      ((1 / 2 : ℝ) * ((ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ))) ≤ weight f ∧
        weight f ≤ (ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ))) := by
  obtain ⟨hL_ge4, hε_lt, _, hlog_div⟩ := logb_kappa_div_rho_sq hκ hε hρ_lo hρ_hi
  set L := Real.logb 2 κ
  have hL_pos : 0 < L := by linarith
  have hρ_pos : (0 : ℝ) < ρ := by linarith
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hκ''_pos : (0 : ℝ) < κ'' := by linarith
  set q := (κ'' : ℝ) / ρ
  have hq_ge2 : 2 ≤ q := (le_div_iff₀ hρ_pos).2 (by linarith)
  have hq_pos : 0 < q := by linarith
  set Lq := Real.logb 2 q
  have hLq_ge1 : 1 ≤ Lq := by
    dsimp [Lq]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq_ge2
  have hLq_pos : 0 < Lq := by linarith
  have hκ''_le_κ : (κ'' : ℝ) ≤ κ := by
    calc (κ'' : ℝ) ≤ (κ : ℝ) * (L / ρ) := by rw [← mul_div_assoc]; exact hκ''_hi
      _ ≤ (κ : ℝ) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hρ_pos).2 hρ_lo) hκ_pos.le
      _ = κ := mul_one _
  have hLq_le_L : Lq ≤ L := by
    apply Real.logb_le_logb_of_le (by norm_num) hq_pos
    calc q = (κ'' : ℝ) / ρ := rfl
      _ ≤ (κ : ℝ) / 1 := div_le_div₀ hκ_pos.le hκ''_le_κ (by norm_num) (by linarith)
      _ = κ := div_one _
  have hLq_le_ρ : Lq ≤ ρ := hLq_le_L.trans hρ_lo
  let Xt : ℝ := 4 * (ρ : ℝ) / Lq
  let Xt' : ℝ := 2 * q * Lq
  let Xp : ℝ := 4 * (κ : ℝ) / κ''
  have hXt_ge4 : 4 ≤ Xt := (le_div_iff₀ hLq_pos).2 (by linarith)
  have hXt'_ge4 : 4 ≤ Xt' := by dsimp [Xt']; nlinarith
  have hXp_ge4 : 4 ≤ Xp := (le_div_iff₀ hκ''_pos).2 (by linarith)
  let m := dyadicExp Xt
  let m' := dyadicExp Xt'
  let p := dyadicExp Xp
  have hm2 : 2 ≤ m := le_dyadicExp_of_pow_le (k := 2) (by norm_num; linarith)
  have hm'2 : 2 ≤ m' := le_dyadicExp_of_pow_le (k := 2) (by norm_num; linarith)
  have hp2 : 2 ≤ p := le_dyadicExp_of_pow_le (k := 2) (by norm_num; linarith)
  obtain ⟨ht_lo, ht_hi⟩ := dyadicExp_spec (X := Xt) (by linarith)
  obtain ⟨ht'_lo, ht'_hi⟩ := dyadicExp_spec (X := Xt') (by linarith)
  obtain ⟨hp_lo, hp_hi⟩ := dyadicExp_spec (X := Xp) (by linarith)
  set t := 2 ^ m
  set t' := 2 ^ m'
  have ht_r : (t : ℝ) = (2 : ℝ) ^ m := by dsimp [t]; push_cast; rfl
  have ht'_r : (t' : ℝ) = (2 : ℝ) ^ m' := by dsimp [t']; push_cast; rfl
  have ht_ge4 : (4 : ℝ) ≤ (t : ℝ) := by
    rw [ht_r]; exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hm2)
  -- Key lower bound m' ≥ Lq
  have hm'_ge_Lq : Lq ≤ (m' : ℝ) := by
    have h1 : q ≤ (2 : ℝ) ^ m' := by
      calc q = q * 1 := by ring
        _ ≤ q * Lq := mul_le_mul_of_nonneg_left hLq_ge1 hq_pos.le
        _ = Xt' / 2 := by dsimp [Xt']; ring
        _ ≤ (2 : ℝ) ^ m' := ht'_lo.le
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hq_pos h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  -- Verify p ≤ (t - 1) * m' so an embedding u : Fin p ↪ NonFirstTargetVar m m' exists!
  have hp_le_avail : p ≤ (t - 1) * m' := by
    have hp_le_L : (p : ℝ) ≤ L := by
      have hXp_le : (2 : ℝ) ^ p ≤ κ := by
        have hκ''_ge8 : (8 : ℝ) ≤ κ'' := by linarith
        calc (2 : ℝ) ^ p ≤ 4 * (κ : ℝ) / κ'' := hp_hi
          _ ≤ 4 * (κ : ℝ) / 8 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hκ''_ge8
          _ ≤ κ := by linarith
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hXp_le
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have htm'_ge : (ρ : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * (m' : ℝ) := by
      have ht1 : (ρ : ℝ) / Lq ≤ ((t - 1 : ℕ) : ℝ) := by
        have ht1_nat : 1 ≤ t := Nat.one_le_two_pow
        rw [Nat.cast_sub ht1_nat, Nat.cast_one]
        have ht_gt : 2 * ((ρ : ℝ) / Lq) ≤ (t : ℝ) := by
          rw [ht_r]; dsimp [Xt] at ht_lo
          calc 2 * ((ρ : ℝ) / Lq) = 4 * (ρ : ℝ) / Lq / 2 := by ring
            _ ≤ (2 : ℝ) ^ m := ht_lo.le
        linarith
      calc (ρ : ℝ) = ((ρ : ℝ) / Lq) * Lq := by field_simp
        _ ≤ ((t - 1 : ℕ) : ℝ) * (m' : ℝ) :=
            mul_le_mul ht1 hm'_ge_Lq hLq_pos.le (by positivity)
    have hreal : (p : ℝ) ≤ (((t - 1) * m' : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; linarith
    exact_mod_cast hreal
  obtain ⟨u⟩ := nonempty_embedding_nonFirstTargetVar hp_le_avail
  refine ⟨m, m', p, u, ?_⟩
  obtain ⟨hr, hk, _, hk'', hδ⟩ :=
    properties_of_modifiedAd (by omega : 1 ≤ m) (by omega : 1 ≤ m') hp2 u
  change rank (modifiedAd m m' p u) = t * m' + m at hr
  -- Product t * t' ∈ [2 κ'', 8 κ'']
  have htt'_lo : 2 * (κ'' : ℝ) ≤ (t : ℝ) * (t' : ℝ) := by
    rw [ht_r, ht'_r]
    calc 2 * (κ'' : ℝ) = (Xt / 2) * (Xt' / 2) := by dsimp [Xt, Xt', q]; field_simp; ring
      _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m' :=
          mul_le_mul ht_lo.le ht'_lo.le (by positivity) (by positivity)
  have htt'_hi : (t : ℝ) * (t' : ℝ) ≤ 8 * (κ'' : ℝ) := by
    rw [ht_r, ht'_r]
    calc (2 : ℝ) ^ m * (2 : ℝ) ^ m' ≤ Xt * Xt' :=
          mul_le_mul ht_hi ht'_hi (by positivity) (by positivity)
      _ = 8 * (κ'' : ℝ) := by dsimp [Xt, Xt', q]; field_simp; ring
  -- 1. Rank: 2 ρ ≤ r ≤ 24 ρ
  have hr_lb : 2 * (ρ : ℝ) ≤ rank (modifiedAd m m' p u) := by
    have hnat : t * m' ≤ rank (modifiedAd m m' p u) := by rw [hr]; omega
    calc 2 * (ρ : ℝ) = (Xt / 2) * Lq := by dsimp [Xt]; field_simp; ring
      _ ≤ (t : ℝ) * (m' : ℝ) := by
          rw [ht_r]; exact mul_le_mul ht_lo.le hm'_ge_Lq hLq_pos.le (by positivity)
      _ ≤ _ := by exact_mod_cast hnat
  have hr_ub : (rank (modifiedAd m m' p u) : ℝ) ≤ 24 * (ρ : ℝ) := by
    have hm'_le : (m' : ℝ) ≤ 3 * Lq := by
      have ht'_ub : (2 : ℝ) ^ m' ≤ q ^ (3 : ℕ) := by
        have hLq_le_q : Lq ≤ q := logb_two_le_self hq_pos
        calc (2 : ℝ) ^ m' ≤ 2 * q * Lq := ht'_hi
          _ ≤ q * q * q :=
              mul_le_mul (mul_le_mul_of_nonneg_right hq_ge2 hq_pos.le) hLq_le_q
                hLq_pos.le (by positivity)
          _ = q ^ (3 : ℕ) := by ring
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ht'_ub
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at h
      simpa using h
    have hr_le : rank (modifiedAd m m' p u) ≤ 2 * (t * m') := by
      have hm_le_t : m ≤ t := (Nat.lt_two_pow_self (n := m)).le
      have : m ≤ t * m' := hm_le_t.trans (Nat.le_mul_of_pos_right t (by omega))
      rw [hr]; omega
    calc (rank (modifiedAd m m' p u) : ℝ) ≤ 2 * ((t : ℝ) * (m' : ℝ)) := by exact_mod_cast hr_le
      _ ≤ 2 * (Xt * (3 * Lq)) := by
          rw [ht_r]
          have := mul_le_mul ht_hi hm'_le (by positivity) (by positivity)
          linarith
      _ = 24 * (ρ : ℝ) := by dsimp [Xt]; field_simp; ring
  -- 2. Sparsity: κ ≤ k ≤ 128 κ / ε
  have h2ptt'_lo : 4 * (κ : ℝ) ≤ (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) := by
    calc 4 * (κ : ℝ) = (Xp / 2) * (2 * (κ'' : ℝ)) := by dsimp [Xp]; field_simp
      _ ≤ (2 : ℝ) ^ p * ((t : ℝ) * (t' : ℝ)) :=
          mul_le_mul hp_lo.le htt'_lo (by positivity) (by positivity)
      _ = (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) := by ring
  have h2ptt'_hi : (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) ≤ 32 * (κ : ℝ) := by
    calc (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) = (2 : ℝ) ^ p * ((t : ℝ) * (t' : ℝ)) := by ring
      _ ≤ Xp * (8 * (κ'' : ℝ)) := mul_le_mul hp_hi htt'_hi (by positivity) (by positivity)
      _ = 32 * (κ : ℝ) := by dsimp [Xp]; field_simp; ring
  have hk_lb : (κ : ℝ) ≤ sparsity (modifiedAd m m' p u) := by
    have : 0 ≤ (t : ℝ) ^ 2 * (t' : ℝ) := by positivity
    have hk1 : (1 / 4 : ℝ) * ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ)) ≤
        sparsity (modifiedAd m m' p u) := hk.1
    linarith
  have ht_le_2p_sharp : (t : ℝ) ≤ (2 / ε) * (2 : ℝ) ^ p := by
    let v : ℝ := (κ : ℝ) * L / (ρ : ℝ) ^ 2
    have hqv : q ≤ v := by
      dsimp [q, v]
      calc (κ'' : ℝ) / ρ ≤ ((κ : ℝ) * L / ρ) / ρ := div_le_div_of_nonneg_right hκ''_hi hρ_pos.le
        _ = (κ : ℝ) * L / (ρ : ℝ) ^ 2 := by rw [div_div, sq]
    have hanti := logb_div_le_two_mul_of_two_le hq_ge2 hqv
    have hlogv : 2 * ε * L ≤ Real.logb 2 v := by
      have hge : (κ : ℝ) / (ρ : ℝ) ^ 2 ≤ v := by
        dsimp [v]
        calc (κ : ℝ) / (ρ : ℝ) ^ 2 = (κ : ℝ) * 1 / (ρ : ℝ) ^ 2 := by ring
          _ ≤ (κ : ℝ) * L / (ρ : ℝ) ^ 2 := by gcongr; linarith
      exact hlog_div.trans (Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hge)
    have hstep : Real.logb 2 v / (2 * v) ≤ Lq / q := by
      have := div_le_div_of_nonneg_right hanti (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show Real.logb 2 v / (2 * v) = (Real.logb 2 v / v) / 2 by ring,
        show (2 * (Lq / q)) / 2 = Lq / q by ring]
    have hratio : ε / 2 ≤ (2 : ℝ) ^ p / (t : ℝ) := by
      have hv_pos : 0 < v := by linarith
      calc ε / 2 = (2 * ε * L) / (4 * L) := by field_simp; ring
        _ ≤ Real.logb 2 v / (4 * L) := div_le_div_of_nonneg_right hlogv (by positivity)
        _ = ((κ : ℝ) / (2 * (ρ : ℝ) ^ 2)) * (Real.logb 2 v / (2 * v)) := by
            dsimp [v]; field_simp; ring
        _ ≤ ((κ : ℝ) / (2 * (ρ : ℝ) ^ 2)) * (Lq / q) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (Xp / 2) / Xt := by dsimp [Xp, Xt, q]; field_simp
        _ ≤ (2 : ℝ) ^ p / (t : ℝ) := by
            rw [ht_r]; exact div_le_div₀ (by positivity) hp_lo.le (by positivity) ht_hi
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < t)).1 hratio
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  have hk_ub_128 : (sparsity (modifiedAd m m' p u) : ℝ) ≤ 128 * (κ : ℝ) / ε := by
    have ht2t' : (t : ℝ) ^ 2 * (t' : ℝ) ≤ (2 / ε) * ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ)) := by
      have := mul_le_mul_of_nonneg_right ht_le_2p_sharp
        (by positivity : (0 : ℝ) ≤ (t : ℝ) * (t' : ℝ))
      linarith
    have h1_le : 1 + 2 / ε ≤ 4 / ε := by
      have h1 : 1 ≤ 2 / ε := (one_le_div hε).2 (by linarith)
      calc 1 + 2 / ε ≤ 2 / ε + 2 / ε := by linarith
        _ = 4 / ε := by ring
    have hk2 : (sparsity (modifiedAd m m' p u) : ℝ) ≤
        (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ) := hk.2
    calc (sparsity (modifiedAd m m' p u) : ℝ)
        ≤ (1 + 2 / ε) * ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ)) := by linarith
      _ ≤ (4 / ε) * (32 * (κ : ℝ)) :=
          mul_le_mul h1_le h2ptt'_hi (by positivity) (by positivity)
      _ = 128 * (κ : ℝ) / ε := by ring
  -- 3. Max-rank-entropy: κ'' ≤ k'' ≤ 8 κ''
  have hk''_bounds :
      (κ'' : ℝ) ≤ maxRankEntropy (modifiedAd m m' p u) ∧
      maxRankEntropy (modifiedAd m m' p u) ≤ 8 * (κ'' : ℝ) := by
    have hk''1 : (1 / 2 : ℝ) * ((t : ℝ) * (t' : ℝ)) ≤ maxRankEntropy (modifiedAd m m' p u) := hk''.1
    have hk''2 : maxRankEntropy (modifiedAd m m' p u) ≤ (t : ℝ) * (t' : ℝ) := hk''.2
    exact ⟨by linarith, by linarith⟩
  -- 4. Weight: (1/2) ρ / (κ'' log₂(κ''/ρ)) ≤ δ ≤ ρ / (κ'' log₂(κ''/ρ))
  have hδ_bounds :
      (1 / 2 : ℝ) * ((ρ : ℝ) / ((κ'' : ℝ) * Lq)) ≤ weight (modifiedAd m m' p u) ∧
      weight (modifiedAd m m' p u) ≤ (ρ : ℝ) / ((κ'' : ℝ) * Lq) := by
    have hδ' : weight (modifiedAd m m' p u) = 1 / (t' : ℝ) := hδ
    rw [hδ', ht'_r]
    refine ⟨?_, ?_⟩
    · calc (1 / 2 : ℝ) * ((ρ : ℝ) / ((κ'' : ℝ) * Lq)) = 1 / Xt' := by
            dsimp [Xt', q]; field_simp
        _ ≤ 1 / (2 : ℝ) ^ m' := one_div_le_one_div_of_le (by positivity) ht'_hi
    · calc 1 / (2 : ℝ) ^ m' ≤ 1 / (Xt' / 2) :=
            one_div_le_one_div_of_le (by positivity) ht'_lo.le
        _ = (ρ : ℝ) / ((κ'' : ℝ) * Lq) := by dsimp [Xt', q]; field_simp
  exact ⟨⟨hr_lb, hr_ub⟩, ⟨hk_lb, hk_ub_128⟩, hk''_bounds, hδ_bounds⟩

end ParameterSettingClaims

section HeadlineUpperBoundTheorems

/-- **Theorem 1.4** (`thm:delta upper bound in terms of rk and also k'`, `main.tex:346`):
for every constant `ε > 0`, there exist a threshold `κ₀ ∈ ℕ` (`κ₀ = 16`) and positive constants
`c_r, C_r, c_k, C_k, c_{k'}, C_{k'}, c_δ, C_δ > 0` such that for all `ρ, κ, κ' ∈ ℕ` with
`κ ≥ κ₀`, `log₂ κ ≤ ρ ≤ κ^(1/2 - ε)`, and `κ^(1/2) ≤ κ' ≤ κ`, there exists a Boolean function
`f : (Fin n → Bool) → Bool` with `r(f) = Θ(ρ)`, `k(f) = Θ(κ)`, `k'(f) = Θ(κ')`, and
`δ(f) = Θ(max {(1 / κ) (ρ / log₂ κ)^2, κ / κ'^2})`. -/
public theorem thm_delta_upper_bound_rk_k' (ε : ℝ) (hε : 0 < ε) :
    ∃ (κ₀ : ℕ) (cr Cr ck Ck ck' Ck' cδ Cδ : ℝ),
      0 < cr ∧ 0 < Cr ∧ 0 < ck ∧ 0 < Ck ∧ 0 < ck' ∧ 0 < Ck' ∧ 0 < cδ ∧ 0 < Cδ ∧
      ∀ ρ κ κ' : ℕ, κ₀ ≤ κ →
        Real.logb 2 κ ≤ ρ →
        (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε) →
        (κ : ℝ) ^ ((1 : ℝ) / 2) ≤ κ' →
        κ' ≤ κ →
        ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
          (cr * (ρ : ℝ) ≤ rank f ∧ (rank f : ℝ) ≤ Cr * (ρ : ℝ)) ∧
          (ck * (κ : ℝ) ≤ sparsity f ∧ (sparsity f : ℝ) ≤ Ck * (κ : ℝ)) ∧
          (ck' * (κ' : ℝ) ≤ maxSuppEntropy f ∧ maxSuppEntropy f ≤ Ck' * (κ' : ℝ)) ∧
          (cδ * max ((1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2)
              ((κ : ℝ) / (κ' : ℝ) ^ 2) ≤ weight f ∧
            weight f ≤ Cδ * max ((1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2)
              ((κ : ℝ) / (κ' : ℝ) ^ 2)) := by
  refine ⟨16, 2 * ε, 10, 1 / 8, 128, 1, 8, 1 / 4, 2, by positivity, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ρ κ κ' hκ hρ_lo hρ_hi hκ'_lo hκ'_hi
  have hsqrt : Real.sqrt κ ≤ κ' := by
    rwa [Real.sqrt_eq_rpow]
  set L := Real.logb 2 κ
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hL_pos : 0 < L := Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < κ))
  have hρ_pos : (0 : ℝ) < ρ := lt_of_lt_of_le hL_pos hρ_lo
  have hκ'_pos : (0 : ℝ) < κ' := lt_of_lt_of_le (Real.sqrt_pos.2 hκ_pos) hsqrt
  by_cases hsplit : (κ' : ℝ) ≤ (κ : ℝ) * L / ρ
  · obtain ⟨m, m', s, hr, hk, hk', hδ⟩ :=
      setting_params_tight_curve_k' hκ hε hρ_lo hρ_hi hsqrt hsplit
    obtain ⟨n, f, er, ek, ek', _, eδ⟩ :=
      reindex_to_fin (adAndOfBent m m' (2 * s) (innerProductBent s))
    have hmax : max ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2) ((κ : ℝ) / (κ' : ℝ) ^ 2) =
        (κ : ℝ) / (κ' : ℝ) ^ 2 := by
      apply max_eq_right
      have hsq : (κ' : ℝ) ^ 2 ≤ ((κ : ℝ) * L / ρ) ^ 2 :=
        sq_le_sq' (by linarith [show 0 < (κ : ℝ) * L / ρ by positivity]) hsplit
      calc (1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2
          = (κ : ℝ) / ((κ : ℝ) * L / ρ) ^ 2 := by field_simp
        _ ≤ (κ : ℝ) / (κ' : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left hκ_pos.le (sq_pos_of_pos hκ'_pos) hsq
    refine ⟨n, f, ?_, ?_, ?_, ?_⟩
    · rw [er]; exact ⟨hr.1, by linarith [hr.2]⟩
    · rw [ek]; exact ⟨by linarith [hk.1], hk.2⟩
    · rw [ek']; exact ⟨by linarith [hk'.1], hk'.2⟩
    · rw [eδ, hmax]
      have hpos : 0 ≤ (κ : ℝ) / (κ' : ℝ) ^ 2 := by positivity
      exact ⟨hδ.1, by linarith [hδ.2]⟩
  · push Not at hsplit
    obtain ⟨m, m', ma, hr, hk, hk', _, hδ⟩ :=
      setting_params_tight_line_k' hκ hε hρ_lo hρ_hi hsplit.le hκ'_hi
    obtain ⟨n, f, er, ek, ek', _, eδ⟩ := reindex_to_fin (adHugeAnd m m' ma)
    have hmax : max ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2) ((κ : ℝ) / (κ' : ℝ) ^ 2) =
        (1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2 := by
      apply max_eq_left
      have hsq : ((κ : ℝ) * L / ρ) ^ 2 ≤ (κ' : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [show 0 < (κ : ℝ) * L / ρ by positivity]) hsplit.le
      calc (κ : ℝ) / (κ' : ℝ) ^ 2 ≤ (κ : ℝ) / ((κ : ℝ) * L / ρ) ^ 2 :=
            div_le_div_of_nonneg_left hκ_pos.le (by positivity) hsq
        _ = (1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2 := by field_simp
    refine ⟨n, f, ?_, ?_, ?_, ?_⟩
    · rw [er]; exact hr
    · rw [ek]; exact ⟨hk.1, by linarith [hk.2]⟩
    · rw [ek']; exact ⟨by linarith [hk'.1], by linarith [hk'.2]⟩
    · rw [eδ, hmax]
      have hpos : 0 ≤ (1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2 := by positivity
      exact ⟨by linarith [hδ.1], hδ.2⟩

/-- **Theorem 1.6** (`thm:delta upper bound in terms of rk and also k''`, `main.tex:471`, with the
sharp boundary `2 ρ ≤ κ'' ≤ κ` ensuring `log₂(κ'' / ρ) ≥ 1`, covering the paper's proof interval
`e ρ ≤ κ'' ≤ κ` at `main.tex:479, 2376`): for every constant `ε > 0`, there exist `κ₀ ∈ ℕ`
(`κ₀ = 16`) and positive constants `c_r, C_r, c_k, C_k, c_{k''}, C_{k''}, c_δ, C_δ > 0` such that
for all `ρ, κ, κ'' ∈ ℕ` with `κ ≥ κ₀`, `log₂ κ ≤ ρ ≤ κ^(1/2 - ε)`, and `2 ρ ≤ κ'' ≤ κ`, there
exists a Boolean function `f : (Fin n → Bool) → Bool` with `r(f) = Θ(ρ)`, `k(f) = Θ(κ)`,
`k''(f) = Θ(κ'')`, and
`δ(f) = Θ(max {(1 / κ) (ρ / log₂ κ)^2, ρ / (κ'' log₂(κ'' / ρ))})`. -/
public theorem thm_delta_upper_bound_rk_k'' (ε : ℝ) (hε : 0 < ε) :
    ∃ (κ₀ : ℕ) (cr Cr ck Ck ck'' Ck'' cδ Cδ : ℝ),
      0 < cr ∧ 0 < Cr ∧ 0 < ck ∧ 0 < Ck ∧ 0 < ck'' ∧ 0 < Ck'' ∧ 0 < cδ ∧ 0 < Cδ ∧
      ∀ ρ κ κ'' : ℕ, κ₀ ≤ κ →
        Real.logb 2 κ ≤ ρ →
        (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε) →
        2 * (ρ : ℝ) ≤ κ'' →
        κ'' ≤ κ →
        ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
          (cr * (ρ : ℝ) ≤ rank f ∧ (rank f : ℝ) ≤ Cr * (ρ : ℝ)) ∧
          (ck * (κ : ℝ) ≤ sparsity f ∧ (sparsity f : ℝ) ≤ Ck * (κ : ℝ)) ∧
          (ck'' * (κ'' : ℝ) ≤ maxRankEntropy f ∧ maxRankEntropy f ≤ Ck'' * (κ'' : ℝ)) ∧
          (cδ * max ((1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2)
              ((ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ))) ≤ weight f ∧
            weight f ≤ Cδ * max ((1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2)
              ((ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ)))) := by
  let cr : ℝ := min (2 * ε) 2
  let Ck : ℝ := max 12 (128 / ε)
  let cδ : ℝ := min ε (1 / 2)
  refine ⟨16, cr, 24, 1 / 8, Ck, 1, 8, cδ, 2, by positivity, by norm_num, by norm_num,
    by positivity, by norm_num, by norm_num, by positivity, by norm_num, ?_⟩
  intro ρ κ κ'' hκ hρ_lo hρ_hi hκ''_lo hκ''_hi
  obtain ⟨hL_ge4, hε_lt, _, hlog_div⟩ := logb_kappa_div_rho_sq hκ hε hρ_lo hρ_hi
  set L := Real.logb 2 κ
  have hL_pos : 0 < L := by linarith
  have hρ_pos : (0 : ℝ) < ρ := by linarith
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hκ''_pos : (0 : ℝ) < κ'' := by linarith
  have hκ''_r : (κ'' : ℝ) ≤ κ := by exact_mod_cast hκ''_hi
  by_cases hsplit : (κ'' : ℝ) ≤ (κ : ℝ) * L / ρ
  · obtain ⟨m, m', p, u, hr, hk, hk'', hδ⟩ :=
      setting_params_tight_curve_k'' hκ hε hρ_lo hρ_hi hκ''_lo hsplit
    obtain ⟨n, f, er, ek, _, ek'', eδ⟩ := reindex_to_fin (modifiedAd m m' p u)
    set Lq := Real.logb 2 ((κ'' : ℝ) / ρ)
    have hLq_pos : 0 < Lq := by
      have : (2 : ℝ) ≤ (κ'' : ℝ) / ρ := (le_div_iff₀ hρ_pos).2 (by linarith)
      exact Real.logb_pos (by norm_num) (by linarith)
    have hLq_le_L : Lq ≤ L := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      calc (κ'' : ℝ) / ρ ≤ (κ : ℝ) / 1 := div_le_div₀ hκ_pos.le hκ''_r (by norm_num) (by linarith)
        _ = κ := div_one _
    have hmax : max ((1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2) ((ρ : ℝ) / ((κ'' : ℝ) * Lq)) =
        (ρ : ℝ) / ((κ'' : ℝ) * Lq) := by
      apply max_eq_right
      have hprod : (κ'' : ℝ) * Lq ≤ ((κ : ℝ) * L / ρ) * L :=
        mul_le_mul hsplit hLq_le_L hLq_pos.le (by positivity)
      calc (1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2
          = (ρ : ℝ) / (((κ : ℝ) * L / ρ) * L) := by field_simp
        _ ≤ (ρ : ℝ) / ((κ'' : ℝ) * Lq) :=
            div_le_div_of_nonneg_left hρ_pos.le (by positivity) hprod
    refine ⟨n, f, ?_, ?_, ?_, ?_⟩
    · rw [er]
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hρ_pos.le).trans hr.1, hr.2⟩
    · rw [ek]
      refine ⟨by linarith [hk.1], hk.2.trans ?_⟩
      calc 128 * (κ : ℝ) / ε = (128 / ε) * (κ : ℝ) := by ring
        _ ≤ Ck * (κ : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hκ_pos.le
    · rw [ek'']; exact ⟨by linarith [hk''.1], hk''.2⟩
    · rw [eδ, hmax]
      have hpos : 0 ≤ (ρ : ℝ) / ((κ'' : ℝ) * Lq) := by positivity
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hpos).trans hδ.1,
        by linarith [hδ.2]⟩
  · push Not at hsplit
    obtain ⟨m, m', ma, hr, hk, hk'', hδ⟩ :=
      setting_params_tight_line_k'' hκ hε hρ_lo hρ_hi hsplit.le hκ''_hi
    obtain ⟨n, f, er, ek, _, ek'', eδ⟩ := reindex_to_fin (adHugeAnd m m' ma)
    set A := (1 / (κ : ℝ)) * ((ρ : ℝ) / L) ^ 2
    set B := (ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ))
    have hlog_lb : 2 * ε * L ≤ Real.logb 2 ((κ'' : ℝ) / ρ) := by
      have hge : (κ : ℝ) / (ρ : ℝ) ^ 2 ≤ (κ'' : ℝ) / ρ := by
        calc (κ : ℝ) / (ρ : ℝ) ^ 2 = ((κ : ℝ) * 1 / ρ) / ρ := by rw [div_div, sq, mul_one]
          _ ≤ ((κ : ℝ) * L / ρ) / ρ := by gcongr; linarith
          _ ≤ (κ'' : ℝ) / ρ := div_le_div_of_nonneg_right hsplit.le hρ_pos.le
      exact hlog_div.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) hge)
    have hB_le : B ≤ (1 / (2 * ε)) * A := by
      have hden : ((κ : ℝ) * L / ρ) * (2 * ε * L) ≤ (κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ) :=
        mul_le_mul hsplit.le hlog_lb (by positivity) hκ''_pos.le
      calc B ≤ (ρ : ℝ) / (((κ : ℝ) * L / ρ) * (2 * ε * L)) :=
            div_le_div_of_nonneg_left hρ_pos.le (by positivity) hden
        _ = (1 / (2 * ε)) * A := by dsimp [A]; field_simp
    have hmax_le : max A B ≤ (1 / (2 * ε)) * A := by
      apply max_le _ hB_le
      have h1 : 1 ≤ 1 / (2 * ε) := (one_le_div (by positivity)).2 (by linarith)
      exact le_mul_of_one_le_left (by positivity) h1
    refine ⟨n, f, ?_, ?_, ?_, ?_⟩
    · rw [er]
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hρ_pos.le).trans hr.1,
        by linarith [hr.2]⟩
    · rw [ek]
      exact ⟨hk.1, hk.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hκ_pos.le)⟩
    · rw [ek'']; exact ⟨by linarith [hk''.1], by linarith [hk''.2]⟩
    · rw [eδ]
      refine ⟨?_, hδ.2.trans (mul_le_mul_of_nonneg_left (le_max_left A B) (by norm_num))⟩
      calc cδ * max A B ≤ ε * ((1 / (2 * ε)) * A) :=
            mul_le_mul (min_le_left _ _) hmax_le (le_trans (by positivity) (le_max_left A B)) hε.le
        _ = (1 / 2 : ℝ) * A := by field_simp
        _ ≤ weight (adHugeAnd m m' ma) := hδ.1

/-- Full-range companion to **Theorem 1.6** covering every `ρ ≤ κ'' ≤ κ` (including
`ρ ≤ κ'' < 2 ρ`) by writing `log₂(2 κ'' / ρ)` (which lies in `[log₂(κ'' / ρ), 2 log₂(κ'' / ρ)]`
for all `κ'' ≥ 2 ρ` and equals `1` at `κ'' = ρ`). -/
public theorem thm_delta_upper_bound_rk_k''_full_range (ε : ℝ) (hε : 0 < ε) :
    ∃ (κ₀ : ℕ) (cr Cr ck Ck ck'' Ck'' cδ Cδ : ℝ),
      0 < cr ∧ 0 < Cr ∧ 0 < ck ∧ 0 < Ck ∧ 0 < ck'' ∧ 0 < Ck'' ∧ 0 < cδ ∧ 0 < Cδ ∧
      ∀ ρ κ κ'' : ℕ, κ₀ ≤ κ →
        Real.logb 2 κ ≤ ρ →
        (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε) →
        ρ ≤ κ'' →
        κ'' ≤ κ →
        ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
          (cr * (ρ : ℝ) ≤ rank f ∧ (rank f : ℝ) ≤ Cr * (ρ : ℝ)) ∧
          (ck * (κ : ℝ) ≤ sparsity f ∧ (sparsity f : ℝ) ≤ Ck * (κ : ℝ)) ∧
          (ck'' * (κ'' : ℝ) ≤ maxRankEntropy f ∧ maxRankEntropy f ≤ Ck'' * (κ'' : ℝ)) ∧
          (cδ * max ((1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2)
              ((ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 (2 * (κ'' : ℝ) / ρ))) ≤ weight f ∧
            weight f ≤ Cδ * max ((1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2)
              ((ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 (2 * (κ'' : ℝ) / ρ)))) := by
  obtain ⟨κ₀, cr, Cr, ck, Ck, ck'', Ck'', cδ, Cδ,
    hcr, hCr, hck, hCk, hck'', hCk'', hcδ, hCδ, hmain⟩ := thm_delta_upper_bound_rk_k'' ε hε
  refine ⟨max κ₀ 64, cr, Cr, ck, Ck, ck'', 2 * Ck'', cδ / 2, 4 * Cδ,
    hcr, hCr, hck, hCk, hck'', by positivity, by positivity, by positivity, ?_⟩
  intro ρ κ κ'' hκ hρ_lo hρ_hi hκ''_lo hκ''_hi
  have hκ0 : κ₀ ≤ κ := (le_max_left _ _).trans hκ
  have hκ64 : 64 ≤ κ := (le_max_right _ _).trans hκ
  obtain ⟨hL_ge4, hε_lt, hρ2_lt, _⟩ := logb_kappa_div_rho_sq (by omega) hε hρ_lo hρ_hi
  have hρ_pos : (0 : ℝ) < ρ := by linarith
  have hκ''_r : (ρ : ℝ) ≤ κ'' := by exact_mod_cast hκ''_lo
  have hκ''_pos : (0 : ℝ) < κ'' := by linarith
  set A := (1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2
  have hA_pos : 0 < A := by positivity
  by_cases hge2 : 2 * ρ ≤ κ''
  · have hge2_r : 2 * (ρ : ℝ) ≤ κ'' := by exact_mod_cast hge2
    obtain ⟨n, f, hr, hk, hk'', hδ⟩ := hmain ρ κ κ'' hκ0 hρ_lo hρ_hi hge2_r hκ''_hi
    set L1 := Real.logb 2 ((κ'' : ℝ) / ρ)
    set L2 := Real.logb 2 (2 * (κ'' : ℝ) / ρ)
    have hL1_ge1 : 1 ≤ L1 := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        ((le_div_iff₀ hρ_pos).2 (by linarith))
    have hL2_eq : L2 = 1 + L1 := by
      dsimp [L2, L1]
      rw [show 2 * (κ'' : ℝ) / ρ = 2 * ((κ'' : ℝ) / ρ) by ring,
        Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num)]
    have hL2_pos : 0 < L2 := by linarith
    have hB_lo : (ρ : ℝ) / ((κ'' : ℝ) * L2) ≤ (ρ : ℝ) / ((κ'' : ℝ) * L1) :=
      div_le_div_of_nonneg_left hρ_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hκ''_pos.le)
    have hB_hi : (ρ : ℝ) / ((κ'' : ℝ) * L1) ≤ 2 * ((ρ : ℝ) / ((κ'' : ℝ) * L2)) := by
      calc (ρ : ℝ) / ((κ'' : ℝ) * L1) = 2 * ((ρ : ℝ) / ((κ'' : ℝ) * (2 * L1))) := by field_simp
        _ ≤ 2 * ((ρ : ℝ) / ((κ'' : ℝ) * L2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hρ_pos.le (by positivity)
                (mul_le_mul_of_nonneg_left (by linarith) hκ''_pos.le)) (by norm_num)
    refine ⟨n, f, hr, hk, ⟨hk''.1, by linarith [hk''.2, mul_pos hCk'' hκ''_pos]⟩, ?_, ?_⟩
    · have : max A ((ρ : ℝ) / ((κ'' : ℝ) * L2)) ≤ max A ((ρ : ℝ) / ((κ'' : ℝ) * L1)) :=
        max_le_max_left A hB_lo
      have hpos : 0 ≤ max A ((ρ : ℝ) / ((κ'' : ℝ) * L2)) := le_trans hA_pos.le (le_max_left _ _)
      calc (cδ / 2) * max A ((ρ : ℝ) / ((κ'' : ℝ) * L2))
          ≤ cδ * max A ((ρ : ℝ) / ((κ'' : ℝ) * L2)) := by nlinarith
        _ ≤ cδ * max A ((ρ : ℝ) / ((κ'' : ℝ) * L1)) := mul_le_mul_of_nonneg_left this hcδ.le
        _ ≤ weight f := hδ.1
    · have : max A ((ρ : ℝ) / ((κ'' : ℝ) * L1)) ≤ 2 * max A ((ρ : ℝ) / ((κ'' : ℝ) * L2)) := by
        apply max_le
        · linarith [le_max_left A ((ρ : ℝ) / ((κ'' : ℝ) * L2))]
        · linarith [hB_hi, le_max_right A ((ρ : ℝ) / ((κ'' : ℝ) * L2))]
      have hpos : 0 ≤ max A ((ρ : ℝ) / ((κ'' : ℝ) * L2)) := le_trans hA_pos.le (le_max_left _ _)
      calc weight f ≤ Cδ * max A ((ρ : ℝ) / ((κ'' : ℝ) * L1)) := hδ.2
        _ ≤ Cδ * (2 * max A ((ρ : ℝ) / ((κ'' : ℝ) * L2))) :=
            mul_le_mul_of_nonneg_left this hCδ.le
        _ ≤ (4 * Cδ) * max A ((ρ : ℝ) / ((κ'' : ℝ) * L2)) := by nlinarith
  · -- Case ρ ≤ κ'' < 2 ρ: evaluate at κ''₁ = 2 * ρ ≤ κ (since ρ < √κ and κ ≥ 64 ⇒ 2 ρ < κ)
    push Not at hge2
    have h2ρ_le_κ : 2 * ρ ≤ κ := by
      have hκ_r : (64 : ℝ) ≤ κ := by exact_mod_cast hκ64
      have hsq : (2 * (ρ : ℝ)) ^ 2 < (κ : ℝ) ^ 2 := by
        calc (2 * (ρ : ℝ)) ^ 2 = 4 * (ρ : ℝ) ^ 2 := by ring
          _ < 4 * (κ : ℝ) := by linarith
          _ ≤ (κ : ℝ) * (κ : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (κ : ℝ) ^ 2 := by ring
      have hlt : 2 * (ρ : ℝ) < κ := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      exact_mod_cast hlt.le
    obtain ⟨n, f, hr, hk, hk'', hδ⟩ :=
      hmain ρ κ (2 * ρ) hκ0 hρ_lo hρ_hi (by push_cast; linarith) h2ρ_le_κ
    have h2ρ_cast : ((2 * ρ : ℕ) : ℝ) = 2 * (ρ : ℝ) := by push_cast; rfl
    have hB1 : (ρ : ℝ) / (((2 * ρ : ℕ) : ℝ) * Real.logb 2 (((2 * ρ : ℕ) : ℝ) / ρ)) = 1 / 2 := by
      rw [h2ρ_cast, mul_div_cancel_right₀ _ hρ_pos.ne', Real.logb_self_eq_one (by norm_num)]
      field_simp
    set L2 := Real.logb 2 (2 * (κ'' : ℝ) / ρ)
    have hL2_bounds : 1 ≤ L2 ∧ L2 ≤ 2 := by
      refine ⟨?_, ?_⟩
      · rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
          ((le_div_iff₀ hρ_pos).2 (by linarith))
      · have h4 : (2 : ℝ) = Real.logb 2 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]; norm_num
        rw [h4]
        apply Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        have hlt_r : (κ'' : ℝ) < 2 * (ρ : ℝ) := by exact_mod_cast hge2
        exact (div_le_iff₀ hρ_pos).2 (by linarith)
    have hL2_pos : 0 < L2 := by linarith [hL2_bounds.1]
    have hB2_bounds :
        1 / 4 ≤ (ρ : ℝ) / ((κ'' : ℝ) * L2) ∧ (ρ : ℝ) / ((κ'' : ℝ) * L2) ≤ 1 := by
      have hlt_r : (κ'' : ℝ) < 2 * (ρ : ℝ) := by exact_mod_cast hge2
      refine ⟨?_, ?_⟩
      · calc (1 / 4 : ℝ) = (ρ : ℝ) / (4 * (ρ : ℝ)) := by field_simp
          _ ≤ (ρ : ℝ) / ((κ'' : ℝ) * L2) :=
              div_le_div_of_nonneg_left hρ_pos.le (by positivity)
                (by calc (κ'' : ℝ) * L2 ≤ (2 * (ρ : ℝ)) * 2 :=
                      mul_le_mul hlt_r.le hL2_bounds.2 hL2_pos.le (by positivity)
                  _ = 4 * (ρ : ℝ) := by ring)
      · exact (div_le_one (by positivity)).2
          (calc (ρ : ℝ) = (ρ : ℝ) * 1 := by ring
            _ ≤ (κ'' : ℝ) * L2 := mul_le_mul hκ''_r hL2_bounds.1 zero_le_one hκ''_pos.le)
    have hA_le : A ≤ 1 / 16 := by
      dsimp [A]
      calc (1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2
          = ((ρ : ℝ) ^ 2 / κ) / Real.logb 2 κ ^ 2 := by ring
        _ ≤ 1 / 4 ^ 2 :=
            div_le_div₀ zero_le_one ((div_le_one (by positivity)).2 hρ2_lt.le)
              (by norm_num) (pow_le_pow_left₀ (by norm_num) hL_ge4 2)
        _ = 1 / 16 := by norm_num
    have hmax1 : max A (1 / 2) = 1 / 2 := max_eq_right (by linarith)
    have hmax2 : max A ((ρ : ℝ) / ((κ'' : ℝ) * L2)) = (ρ : ℝ) / ((κ'' : ℝ) * L2) :=
      max_eq_right (by linarith [hB2_bounds.1])
    rw [hB1, hmax1] at hδ
    have hlt_r : (κ'' : ℝ) ≤ 2 * (ρ : ℝ) := by exact_mod_cast hge2.le
    rw [h2ρ_cast] at hk''
    refine ⟨n, f, hr, hk,
      ⟨le_trans (mul_le_mul_of_nonneg_left hlt_r hck''.le) hk''.1,
        hk''.2.trans (by linarith [mul_le_mul_of_nonneg_left hκ''_r hCk''.le])⟩, ?_, ?_⟩
    · rw [hmax2]
      calc (cδ / 2) * ((ρ : ℝ) / ((κ'' : ℝ) * L2)) ≤ (cδ / 2) * 1 :=
            mul_le_mul_of_nonneg_left hB2_bounds.2 (by positivity)
        _ = cδ * (1 / 2) := by ring
        _ ≤ weight f := hδ.1
    · rw [hmax2]
      calc weight f ≤ Cδ * (1 / 2) := hδ.2
        _ ≤ (4 * Cδ) * (1 / 4) := by linarith
        _ ≤ (4 * Cδ) * ((ρ : ℝ) / ((κ'' : ℝ) * L2)) :=
            mul_le_mul_of_nonneg_left hB2_bounds.1 (by positivity)

/-- Public counterexample witness for the boundary endpoint `κ'' ∈ [ρ, 2 ρ)` in the literal display
of **Theorem 1.6** (`thm:delta upper bound in terms of rk and also k''`, `main.tex:473`, vs. its
proof using `κ'' ≥ e ρ` at `main.tex:479, 2376`): for `ε = 1/4` and ANY putative threshold `κ₀` and
positive lower-bound constant `c_δ > 0`, there exist admissible parameters `κ ≥ κ₀`, `ρ`, and
`κ'' = ρ + 1` satisfying `log₂ κ ≤ ρ ≤ κ^(1/2 - ε)` and `ρ ≤ κ'' ≤ κ` for which NO Boolean function
`f : (Fin n → Bool) → Bool` can satisfy
`c_δ * max {(1/κ)(ρ/log₂ κ)^2, ρ / (κ'' log₂(κ''/ρ))} ≤ δ(f)` (since `δ(f) ≤ 1` always, whereas
`ρ / ((ρ + 1) log₂((ρ + 1) / ρ)) > (ln 2 / 2) * ρ > 1 / c_δ`). -/
public theorem not_thm_delta_upper_bound_rk_k''_at_rho_succ (κ₀ : ℕ) {cδ : ℝ} (hcδ : 0 < cδ) :
    let ε : ℝ := 1 / 4
    ∃ ρ κ κ'' : ℕ,
      κ₀ ≤ κ ∧
      Real.logb 2 κ ≤ ρ ∧
      (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε) ∧
      ρ ≤ κ'' ∧ κ'' ≤ κ ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
        ¬ (cδ * max ((1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2)
            ((ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ))) ≤ weight f) := by
  intro ε
  let m : ℕ := max 16 (max κ₀ (⌈4 / cδ⌉₊ + 1))
  let ρ : ℕ := 2 ^ m
  let κ : ℕ := 2 ^ (4 * m)
  let κ'' : ℕ := ρ + 1
  have hm16 : 16 ≤ m := le_max_left _ _
  have hm_κ₀ : κ₀ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_cδ : 4 / cδ < (m : ℝ) := by
    have hnat : ⌈4 / cδ⌉₊ < m :=
      lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans (le_max_right _ _))
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hnat)
  have hκ_ge_κ₀ : κ₀ ≤ κ :=
    hm_κ₀.trans ((by omega : m ≤ 4 * m).trans (Nat.lt_two_pow_self (n := 4 * m)).le)
  have hρ_cast : (ρ : ℝ) = (2 : ℝ) ^ m := by dsimp [ρ]; push_cast; rfl
  have hκ_cast : (κ : ℝ) = (2 : ℝ) ^ (4 * m) := by dsimp [κ]; push_cast; rfl
  have hκ''_cast : (κ'' : ℝ) = (ρ : ℝ) + 1 := by dsimp [κ'']; push_cast; rfl
  have hlogκ : Real.logb 2 κ = 4 * (m : ℝ) := by
    rw [hκ_cast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; push_cast; ring
  have h4m_le_2m : 4 * m ≤ 2 ^ m := by
    have hstep : ∀ k : ℕ, 4 ≤ k → 4 * k ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    exact hstep m (by omega)
  have hρ_lo : Real.logb 2 κ ≤ ρ := by
    rw [hlogκ]; exact_mod_cast h4m_le_2m
  have hρ_hi : (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
    have hexp : (1 : ℝ) / 2 - ε = 1 / 4 := by dsimp [ε]; norm_num
    have hpow : ((2 : ℝ) ^ (4 * m)) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rw [show (4 * (m : ℝ)) * (1 / 4) = (m : ℝ) by ring, Real.rpow_natCast]
    rw [hexp, hρ_cast, hκ_cast, hpow]
  have hκ''_le_κ : κ'' ≤ κ := by
    have h1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
      rw [pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    exact h1.trans (Nat.pow_le_pow_right (n := 2) (by omega) (by omega))
  refine ⟨ρ, κ, κ'', hκ_ge_κ₀, hρ_lo, hρ_hi, Nat.le_succ ρ, hκ''_le_κ, fun n f hle ↦ ?_⟩
  have hρ_pos : (0 : ℝ) < ρ := by positivity
  have hρ_ge_m : (m : ℝ) ≤ ρ := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hρ_gt_cδ : 4 / cδ < (ρ : ℝ) := lt_of_lt_of_le hm_cδ hρ_ge_m
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hratio_eq : (κ'' : ℝ) / ρ = 1 + 1 / (ρ : ℝ) := by
    rw [hκ''_cast]; field_simp
  have hlog_pos : 0 < Real.logb 2 ((κ'' : ℝ) / ρ) := by
    rw [hratio_eq]; exact Real.logb_pos (by norm_num) (by linarith [one_div_pos.2 hρ_pos])
  have hlog_ub : Real.logb 2 ((κ'' : ℝ) / ρ) ≤ 2 / (ρ : ℝ) := by
    rw [hratio_eq, Real.logb]
    have hln : Real.log (1 + 1 / (ρ : ℝ)) ≤ 1 / (ρ : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (ρ : ℝ) by positivity)
      linarith
    calc Real.log (1 + 1 / (ρ : ℝ)) / Real.log 2
        ≤ (1 / (ρ : ℝ)) / (1 / 2) := div_le_div₀ (by positivity) hln (by norm_num) hln2.le
      _ = 2 / (ρ : ℝ) := by ring
  have hκ''_ub : (κ'' : ℝ) ≤ 2 * (ρ : ℝ) := by
    rw [hκ''_cast]
    have : (1 : ℝ) ≤ ρ := by exact_mod_cast (Nat.one_le_two_pow (n := m))
    linarith
  have hB_lb : (ρ : ℝ) / 4 ≤ (ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ)) := by
    have hden : (κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ) ≤ 4 := by
      calc (κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ) ≤ (2 * (ρ : ℝ)) * (2 / (ρ : ℝ)) :=
            mul_le_mul hκ''_ub hlog_ub hlog_pos.le (by positivity)
        _ = 4 := by field_simp; ring
    exact div_le_div_of_nonneg_left hρ_pos.le (by positivity) hden
  have hgt1 : 1 < cδ * max ((1 / (κ : ℝ)) * ((ρ : ℝ) / Real.logb 2 κ) ^ 2)
      ((ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ))) := by
    calc (1 : ℝ) = cδ * ((4 / cδ) / 4) := by field_simp
      _ < cδ * ((ρ : ℝ) / 4) := mul_lt_mul_of_pos_left (by linarith) hcδ
      _ ≤ cδ * ((ρ : ℝ) / ((κ'' : ℝ) * Real.logb 2 ((κ'' : ℝ) / ρ))) :=
          mul_le_mul_of_nonneg_left hB_lb hcδ.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hcδ.le
  linarith [boolWeight_le_one f]

end HeadlineUpperBoundTheorems

end Papers.arxiv_2012_02335
