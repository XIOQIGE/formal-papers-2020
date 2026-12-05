module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and Pedro
   Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.TraceMethodCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Trace Method: Nomadic Spectral Radius Bounds (Theorems 22, 60, and 79)

This module proves **Theorem 60 / Theorem 79** (`prob_nomadicSpectralRadius_ge_le` and
`prob_nomadicSpectralRadius_ge_tendsto_zero`) and its specialization to two-eigenvalue atoms,
**Theorem 22** (`prob_nomadicSpectralRadius_twoEig_ge_le` and
`prob_nomadicSpectralRadius_twoEig_ge_tendsto_zero`).
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators
open Matrix SimpleGraph Filter Topology

/-! ### Part 3: Theorems 60, 79, and 22 (Spectral radius of random nomadic operator) -/

/-- Elementary growth lemma: `log x ≤ x ^ a / a` for `x ≥ 1` and `a > 0`. -/
private theorem log_le_rpow_div {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  have hx_pos : 0 < x := by linarith
  have h1 : a * Real.log x ≤ x ^ a := by
    have h2 := Real.add_one_le_exp (a * Real.log x)
    have h3 : Real.exp (a * Real.log x) = x ^ a := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    linarith
  exact (le_div_iff₀ ha).mpr (by linarith)

/-- Finite geometric sum bound: if `0 ≤ q ≤ 1 / 2`, then `∑ b ∈ range N, q ^ b ≤ 2`. -/
private theorem sum_geom_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (N : ℕ) :
    ∑ b ∈ Finset.range N, q ^ b ≤ 2 := by
  have h1 : (1 - q) * ∑ b ∈ Finset.range N, q ^ b = 1 - q ^ N := by
    have := geom_sum_mul q N
    linarith
  have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
  have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hsum_nn : 0 ≤ ∑ b ∈ Finset.range N, q ^ b :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _
  nlinarith

/-- Elementary asymptotic: `Real.log n / (n : ℝ) ^ a → 0` for any `a > 0`. -/
private theorem log_div_rpow_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (2 / a) / (n : ℝ) ^ (a / 2)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hnn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) ^ a :=
      div_nonneg (Real.log_nonneg hn1) (Real.rpow_pos_of_pos hn_pos _).le
    rw [Real.norm_of_nonneg hnn]
    have h1 := log_le_rpow_div hn1 (show 0 < a / 2 by linarith)
    have hpow : (n : ℝ) ^ a = (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (a / 2) := by
      rw [← Real.rpow_add hn_pos]; ring_nf
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : Real.log (n : ℝ) * (a / 2) ≤ (n : ℝ) ^ (a / 2) := by
      have := (le_div_iff₀ (show 0 < a / 2 by linarith)).mp h1; linarith
    have hp_pos : 0 < (n : ℝ) ^ (a / 2) := Real.rpow_pos_of_pos hn_pos _
    have h3 : Real.log (n : ℝ) ≤ (2 / a) * (n : ℝ) ^ (a / 2) := by
      have := (le_div_iff₀ (show 0 < a / 2 by linarith)).mp h1
      field_simp [ha.ne'] at this ⊢; linarith
    nlinarith
  · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (a / 2))⁻¹) atTop (𝓝 0) :=
      (tendsto_rpow_atTop (show 0 < a / 2 by linarith)).inv_tendsto_atTop.comp
        tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using h0.const_mul (2 / a)

/-- Pure-analysis asymptotic threshold `N₀` for the five parameter bounds used in Theorem 60/79. -/
private theorem eventually_traceMethod_bounds {r k₀ : ℕ} (hk₀_1 : 1 ≤ k₀)
    {κ K_fresh ρhat target : ℝ} (hκ_pos : 0 < κ) (hK_ge1 : 1 ≤ K_fresh) (hρhat_ge1 : 1 ≤ ρhat)
    (htgt_gt : Real.sqrt ρhat < target)
    (hrate_lt : 1 / ((k₀ : ℝ) * κ) < Real.log (target / Real.sqrt ρhat) / 2) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let ℓ := ⌊κ * Real.log (n : ℝ)⌋₊
      let M := 4 * k₀ * (ℓ + 1)
      let Q : ℝ := (((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ 3
      let Eerr : ℝ :=
        2 * (k₀ : ℝ) + ((r * r : ℕ) : ℝ) *
          (10 * (k₀ : ℝ) + 2 + 2 * (M : ℝ) * Real.log (M : ℝ) / (((ℓ / 2) - 1 : ℕ) : ℝ))
      let Pfac : ℝ :=
        2 * Real.exp 1 * ((M + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) *
          ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀))
      let Ebound : ℝ := Pfac * (n : ℝ) * ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr) / 2)
      4 ≤ ℓ ∧ M < n ∧ M ^ 2 ≤ n - M ∧
      Real.log ((M : ℕ) : ℝ) ≤ (((ℓ / 2) - 1 : ℕ) : ℝ) / 2 ∧
      Q ≤ (n : ℝ) / 2 ∧
      (n : ℝ) * Ebound < target ^ (2 * k₀ * ℓ) := by
  have hk₀_1R : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_1
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by linarith
  have hρhat_pos : 0 < ρhat := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt ρhat := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρhat_ge1
  have hsqrt_pos : 0 < Real.sqrt ρhat := by linarith
  let θ : ℝ := target / Real.sqrt ρhat
  have hθ_gt1 : 1 < θ := (one_lt_div hsqrt_pos).mpr htgt_gt
  have hlogθ_pos : 0 < Real.log θ := Real.log_pos hθ_gt1
  let ℓfn (n : ℕ) : ℕ := ⌊κ * Real.log (n : ℝ)⌋₊
  let Mfn (n : ℕ) : ℕ := 4 * k₀ * (ℓfn n + 1)
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_κlog : Tendsto (fun n : ℕ ↦ κ * Real.log (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hκ_pos htend_log
  have htend_ℓR : Tendsto (fun n : ℕ ↦ (ℓfn n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop] at htend_κlog ⊢
    intro b
    filter_upwards [htend_κlog (max (b + 1) 1)] with n hn
    have hnn : 0 ≤ κ * Real.log (n : ℝ) := by linarith [le_max_right (b + 1) 1]
    have hlt := Nat.lt_floor_add_one (κ * Real.log (n : ℝ))
    linarith [le_max_left (b + 1) 1]
  have hlogM_div_ℓ : ∀ C_m : ℝ, 0 < C_m →
      Tendsto (fun n : ℕ ↦ Real.log (C_m * ((Mfn n + 1 : ℕ) : ℝ)) / (ℓfn n : ℝ)) atTop (𝓝 0) := by
    intro C_m hCm
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (2 * (C_m * (4 * (k₀ : ℝ) * (κ + 2))) ^ (1 / 2 : ℝ)) /
        ((ℓfn n : ℝ) ^ (1 / 2 : ℝ))) ?_ ?_
    · filter_upwards [htend_ℓR.eventually (Filter.eventually_ge_atTop (max 4 (1 / C_m + 1))),
        htend_log.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hℓ4 hlog1
      have hℓ_ge4 : (4 : ℝ) ≤ (ℓfn n : ℝ) := le_trans (le_max_left _ _) hℓ4
      have hℓ_pos : (0 : ℝ) < (ℓfn n : ℝ) := by linarith
      have hM1_ge1 : (1 : ℝ) ≤ C_m * ((Mfn n + 1 : ℕ) : ℝ) := by
        have hMge : (ℓfn n : ℝ) ≤ ((Mfn n + 1 : ℕ) : ℝ) := by
          dsimp [Mfn]; push_cast; nlinarith [hk₀_1R]
        have h1 : 1 / C_m ≤ (ℓfn n : ℝ) := by linarith [le_max_right (4 : ℝ) (1 / C_m + 1)]
        have h2 : 1 ≤ C_m * (ℓfn n : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hCm).mp h1
        nlinarith
      have hlog_nn : 0 ≤ Real.log (C_m * ((Mfn n + 1 : ℕ) : ℝ)) := Real.log_nonneg hM1_ge1
      rw [Real.norm_of_nonneg (div_nonneg hlog_nn hℓ_pos.le)]
      have hM_le : C_m * ((Mfn n + 1 : ℕ) : ℝ) ≤
          (C_m * (4 * (k₀ : ℝ) * (κ + 2))) * (ℓfn n : ℝ) := by
        have h1a : ((Mfn n + 1 : ℕ) : ℝ) ≤ 8 * (k₀ : ℝ) * (ℓfn n : ℝ) := by
          dsimp [Mfn]; push_cast; nlinarith [hk₀_1R, hℓ_ge4]
        have hκ_nn : 0 ≤ 4 * (k₀ : ℝ) * κ * (ℓfn n : ℝ) := by positivity
        have h1 : ((Mfn n + 1 : ℕ) : ℝ) ≤ 4 * (k₀ : ℝ) * (κ + 2) * (ℓfn n : ℝ) := by linarith
        exact (mul_le_mul_of_nonneg_left h1 hCm.le).trans_eq (by ring)
      have hlog_step := log_le_rpow_div hM1_ge1 (show (0 : ℝ) < 1 / 2 by norm_num)
      have hrpow_le : (C_m * ((Mfn n + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤
          (C_m * (4 * (k₀ : ℝ) * (κ + 2))) ^ (1 / 2 : ℝ) * (ℓfn n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) hℓ_pos.le]
        exact Real.rpow_le_rpow (by positivity) hM_le (by norm_num)
      have hsq : (ℓfn n : ℝ) = (ℓfn n : ℝ) ^ (1 / 2 : ℝ) * (ℓfn n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hℓ_pos]; norm_num
      rw [div_le_div_iff₀ hℓ_pos (Real.rpow_pos_of_pos hℓ_pos _)]
      have hlog2 : Real.log (C_m * ((Mfn n + 1 : ℕ) : ℝ)) ≤
          2 * ((C_m * (4 * (k₀ : ℝ) * (κ + 2))) ^ (1 / 2 : ℝ) * (ℓfn n : ℝ) ^ (1 / 2 : ℝ)) := by
        linarith
      nlinarith [Real.rpow_pos_of_pos hℓ_pos (1 / 2 : ℝ)]
    · have h0 : Tendsto (fun n : ℕ ↦ ((ℓfn n : ℝ) ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).inv_tendsto_atTop.comp htend_ℓR
      simpa [div_eq_mul_inv] using
        h0.const_mul (2 * (C_m * (4 * (k₀ : ℝ) * (κ + 2))) ^ (1 / 2 : ℝ))
  have hev1 : ∀ᶠ n : ℕ in atTop, 4 ≤ ℓfn n := by
    filter_upwards [htend_ℓR.eventually (Filter.eventually_ge_atTop (4 : ℝ))] with n hn
    exact_mod_cast hn
  have hev2 : ∀ᶠ n : ℕ in atTop, Mfn n < n ∧ (Mfn n) ^ 2 ≤ n - Mfn n := by
    have hM_le_c : ∀ᶠ n : ℕ in atTop,
        (Mfn n : ℝ) ≤ (4 * (k₀ : ℝ) * (κ + 1)) * Real.log (n : ℝ) := by
      filter_upwards [htend_log.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hlog1
      have hℓle : (ℓfn n : ℝ) ≤ κ * Real.log (n : ℝ) := Nat.floor_le (by positivity)
      have h1 : 4 * (k₀ : ℝ) * ((ℓfn n : ℝ) + 1) ≤
          4 * (k₀ : ℝ) * (κ * Real.log (n : ℝ) + 1) := by gcongr
      have h2 : 4 * (k₀ : ℝ) * (κ * Real.log (n : ℝ) + 1) ≤
          (4 * (k₀ : ℝ) * (κ + 1)) * Real.log (n : ℝ) := by nlinarith
      dsimp [Mfn]; push_cast; exact h1.trans h2
    have hsmall_n := (log_div_rpow_tendsto_zero (a := 1 / 2) (by norm_num)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (4 * (k₀ : ℝ) * (κ + 1)) + 1) by positivity))
    filter_upwards [hM_le_c, hsmall_n, Filter.eventually_ge_atTop 4] with n hMc hrat hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hM_lt_sqrt : (Mfn n : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) / 2 := by
      have h1 : Real.log (n : ℝ) <
          (n : ℝ) ^ (1 / 2 : ℝ) / (2 * (4 * (k₀ : ℝ) * (κ + 1)) + 1) := by
        have := (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hrat
        rw [mul_comm] at this
        simpa [div_eq_mul_inv] using this
      have hC_pos : 0 < 4 * (k₀ : ℝ) * (κ + 1) := by positivity
      have hmul := mul_lt_mul_of_pos_left h1 hC_pos
      have hfrac : (4 * (k₀ : ℝ) * (κ + 1)) / (2 * (4 * (k₀ : ℝ) * (κ + 1)) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc (Mfn n : ℝ) ≤ (4 * (k₀ : ℝ) * (κ + 1)) * Real.log (n : ℝ) := hMc
        _ < (4 * (k₀ : ℝ) * (κ + 1)) *
              ((n : ℝ) ^ (1 / 2 : ℝ) / (2 * (4 * (k₀ : ℝ) * (κ + 1)) + 1)) := hmul
        _ = ((4 * (k₀ : ℝ) * (κ + 1)) / (2 * (4 * (k₀ : ℝ) * (κ + 1)) + 1)) *
              (n : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hfrac (Real.rpow_pos_of_pos hn_pos _).le
        _ = (n : ℝ) ^ (1 / 2 : ℝ) / 2 := by ring
    have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hM_nn : (0 : ℝ) ≤ (Mfn n : ℝ) := Nat.cast_nonneg _
    have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hMsq : ((Mfn n : ℝ)) ^ 2 + (Mfn n : ℝ) ≤ (n : ℝ) := by
      have h1 : (Mfn n : ℝ) ^ 2 ≤ (n : ℝ) / 4 := by
        have hpow := pow_le_pow_left₀ hM_nn hM_lt_sqrt.le 2
        rw [div_pow, hsq] at hpow
        linarith
      linarith
    have hMlt : Mfn n < n := by exact_mod_cast (show (Mfn n : ℝ) < (n : ℝ) by linarith)
    have hMsq_nat : (Mfn n) ^ 2 + Mfn n ≤ n := by exact_mod_cast hMsq
    exact ⟨hMlt, by omega⟩
  have hev3 : ∀ᶠ n : ℕ in atTop,
      Real.log ((Mfn n : ℕ) : ℝ) ≤ (((ℓfn n / 2) - 1 : ℕ) : ℝ) / 2 := by
    have h0 := (hlogM_div_ℓ 1 zero_lt_one).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))
    filter_upwards [htend_ℓR.eventually (Filter.eventually_ge_atTop (8 : ℝ)), h0] with n hℓ8 hrat
    have hℓ_nat : 8 ≤ ℓfn n := by exact_mod_cast hℓ8
    have hℓ_pos : (0 : ℝ) < (ℓfn n : ℝ) := by linarith
    have h1 : Real.log ((Mfn n + 1 : ℕ) : ℝ) < (ℓfn n : ℝ) / 8 := by
      rw [one_mul] at hrat
      have := (div_lt_iff₀ hℓ_pos).mp hrat
      linarith
    have hlog_le : Real.log ((Mfn n : ℕ) : ℝ) ≤ Real.log ((Mfn n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by dsimp [Mfn]; positivity) (by exact_mod_cast Nat.le_succ _)
    have hdiv_ge : (ℓfn n : ℝ) / 8 ≤ (((ℓfn n / 2) - 1 : ℕ) : ℝ) / 2 := by
      have hnat : ℓfn n ≤ 4 * (ℓfn n / 2 - 1) := by omega
      have hR : (ℓfn n : ℝ) ≤ 4 * (((ℓfn n / 2) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  let Qfn (n : ℕ) : ℝ := (((12 * (Mfn n + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ 3
  have hev4 : ∀ᶠ n : ℕ in atTop, Qfn n ≤ (n : ℝ) / 2 := by
    have hM_le_c : ∀ᶠ n : ℕ in atTop,
        ((Mfn n + 1 : ℕ) : ℝ) ≤ (4 * (k₀ : ℝ) * (κ + 2)) * Real.log (n : ℝ) := by
      filter_upwards [htend_log.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hlog1
      have hℓle : (ℓfn n : ℝ) ≤ κ * Real.log (n : ℝ) := Nat.floor_le (by positivity)
      have h1 : 4 * (k₀ : ℝ) * ((ℓfn n : ℝ) + 1) + 1 ≤
          4 * (k₀ : ℝ) * (κ * Real.log (n : ℝ) + 1) + 1 := by gcongr
      have h3 : 4 * (k₀ : ℝ) * (κ * Real.log (n : ℝ) + 1) + 1 ≤
          (4 * (k₀ : ℝ) * (κ + 2)) * Real.log (n : ℝ) := by nlinarith
      dsimp [Mfn]; push_cast; exact h1.trans h3
    let Cq : ℝ := (12 * (4 * (k₀ : ℝ) * (κ + 2)) ^ 2 * K_fresh) ^ 3
    have hCq_pos : 0 < Cq := by dsimp [Cq]; positivity
    have hrat := (log_div_rpow_tendsto_zero (a := 1 / 6) (by norm_num)).eventually
      (gt_mem_nhds (show (0 : ℝ) < (1 / (2 * Cq)) ^ (1 / 6 : ℝ) by positivity))
    filter_upwards [hM_le_c, hrat, Filter.eventually_ge_atTop 2] with n hMc hr hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hQ_le : Qfn n ≤ Cq * (Real.log (n : ℝ)) ^ 6 := by
      have h1 : ((12 * (Mfn n + 1) ^ 2 : ℕ) : ℝ) * K_fresh ≤
          (12 * (4 * (k₀ : ℝ) * (κ + 2)) ^ 2 * K_fresh) * (Real.log (n : ℝ)) ^ 2 := by
        have hsq : ((Mfn n + 1 : ℕ) : ℝ) ^ 2 ≤
            ((4 * (k₀ : ℝ) * (κ + 2)) * Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hMc 2
        have hK_nn : 0 ≤ 12 * K_fresh := by linarith
        calc ((12 * (Mfn n + 1) ^ 2 : ℕ) : ℝ) * K_fresh
            = ((Mfn n + 1 : ℕ) : ℝ) ^ 2 * (12 * K_fresh) := by
              rw [Nat.cast_mul, Nat.cast_pow]; push_cast; ring
          _ ≤ ((4 * (k₀ : ℝ) * (κ + 2)) * Real.log (n : ℝ)) ^ 2 * (12 * K_fresh) :=
              mul_le_mul_of_nonneg_right hsq hK_nn
          _ = (12 * (4 * (k₀ : ℝ) * (κ + 2)) ^ 2 * K_fresh) * (Real.log (n : ℝ)) ^ 2 := by ring
      dsimp [Qfn, Cq]
      calc (((12 * (Mfn n + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ 3
          ≤ ((12 * (4 * (k₀ : ℝ) * (κ + 2)) ^ 2 * K_fresh) * (Real.log (n : ℝ)) ^ 2) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
        _ = (12 * (4 * (k₀ : ℝ) * (κ + 2)) ^ 2 * K_fresh) ^ 3 * (Real.log (n : ℝ)) ^ 6 := by ring
    have hlog_pow6 : (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ≤ 1 / (2 * Cq) := by
      have hnn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
          (Real.rpow_pos_of_pos hn_pos _).le
      have h6 := pow_le_pow_left₀ hnn hr.le 6
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast ((1 / (2 * Cq)) ^ (1 / 6 : ℝ)) 6,
        ← Real.rpow_mul (by positivity)] at h6
      norm_num at h6
      exact h6.trans_eq (by field_simp [hCq_pos.ne'])
    have hmul := (div_le_iff₀ hn_pos).mp hlog_pow6
    have hfinal : Cq * (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) / 2 := by
      calc Cq * (Real.log (n : ℝ)) ^ 6 ≤ Cq * (1 / (2 * Cq) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul hCq_pos.le
        _ = (n : ℝ) / 2 := by field_simp [hCq_pos.ne']
    linarith
  let Eerr (n : ℕ) : ℝ :=
    2 * (k₀ : ℝ) + ((r * r : ℕ) : ℝ) *
      (10 * (k₀ : ℝ) + 2 +
       2 * (Mfn n : ℝ) * Real.log (Mfn n : ℝ) / (((ℓfn n / 2) - 1 : ℕ) : ℝ))
  let Pfac (n : ℕ) : ℝ :=
    2 * Real.exp 1 * ((Mfn n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) *
      ((((12 * (Mfn n + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀))
  let Ebound (n : ℕ) : ℝ :=
    Pfac n * (n : ℝ) * ρhat ^ ((2 * (k₀ : ℝ) * (ℓfn n : ℝ) + Eerr n) / 2)
  have hev5 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * Ebound n < target ^ (2 * k₀ * ℓfn n) := by
    have ht1 : Tendsto (fun n : ℕ ↦ Real.log (Pfac n) / (2 * (k₀ : ℝ) * (ℓfn n : ℝ)))
        atTop (𝓝 0) := by
      let Cp : ℝ := 2 * Real.exp 1 * ((r + 1 : ℕ) : ℝ) * ((12 : ℝ) * K_fresh) ^ (4 * k₀)
      have hCp_ge1 : 1 ≤ Cp := by
        have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have h2e : (1 : ℝ) ≤ 2 * Real.exp 1 := by linarith
        have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
        have h12 : (1 : ℝ) ≤ 12 * K_fresh := by linarith
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2e hr1)
          (one_le_pow₀ h12)
      refine squeeze_zero_norm'
        (a := fun n : ℕ ↦ (Real.log Cp + (8 * (k₀ : ℝ) + 1) *
            Real.log (1 * ((Mfn n + 1 : ℕ) : ℝ))) / (2 * (k₀ : ℝ) * (ℓfn n : ℝ))) ?_ ?_
      · filter_upwards [hev1] with n hℓ4
        have hℓ_pos : (0 : ℝ) < (ℓfn n : ℝ) := by exact_mod_cast (by omega : 0 < ℓfn n)
        have hP_ge1 : 1 ≤ Pfac n := by
          have h12 : (1 : ℝ) ≤ ((12 * (Mfn n + 1) ^ 2 : ℕ) : ℝ) * K_fresh := by
            have hnat : 1 ≤ 12 * (Mfn n + 1) ^ 2 :=
              Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (sq_pos_of_pos (Nat.succ_pos _)))
            have hR : (1 : ℝ) ≤ ((12 * (Mfn n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
            exact one_le_mul_of_one_le_of_one_le hR hK_ge1
          have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          have h2e : (1 : ℝ) ≤ 2 * Real.exp 1 := by linarith
          have hM1 : (1 : ℝ) ≤ ((Mfn n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Mfn n)
          have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2e hM1) hr1)
            (one_le_pow₀ h12)
        rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hP_ge1) (by positivity))]
        have hP_eq : Pfac n = Cp * ((Mfn n + 1 : ℕ) : ℝ) ^ (8 * k₀ + 1) := by
          dsimp [Pfac, Cp]; push_cast; rw [mul_pow, mul_pow, ← pow_mul]; ring
        rw [hP_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        simp only [one_mul]
        exact le_rfl
      · have h0a : Tendsto (fun n : ℕ ↦ Real.log Cp / (2 * (k₀ : ℝ) * (ℓfn n : ℝ)))
            atTop (𝓝 0) := by
          have hinv : Tendsto (fun n : ℕ ↦ (ℓfn n : ℝ)⁻¹) atTop (𝓝 0) :=
            htend_ℓR.inv_tendsto_atTop
          have := hinv.const_mul (Real.log Cp / (2 * (k₀ : ℝ)))
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
        have h0b : Tendsto (fun n : ℕ ↦ ((8 * (k₀ : ℝ) + 1) / (2 * (k₀ : ℝ))) *
            (Real.log (1 * ((Mfn n + 1 : ℕ) : ℝ)) / (ℓfn n : ℝ))) atTop (𝓝 0) := by
          simpa using (hlogM_div_ℓ 1 zero_lt_one).const_mul ((8 * (k₀ : ℝ) + 1) / (2 * (k₀ : ℝ)))
        have hsum := h0a.add h0b
        simp only [add_zero] at hsum
        refine hsum.congr fun n ↦ ?_
        ring
    have ht2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((k₀ : ℝ) * (ℓfn n : ℝ)))
        atTop (𝓝 (1 / ((k₀ : ℝ) * κ))) := by
      have hℓ_div : Tendsto (fun n : ℕ ↦ (ℓfn n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 κ) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun n : ℕ ↦ κ - 1 / Real.log (n : ℝ))
          (h := fun _ ↦ κ) ?_ tendsto_const_nhds ?_ ?_
        · have h0 : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
            htend_log.inv_tendsto_atTop.congr fun _ ↦ (one_div _).symm
          simpa using tendsto_const_nhds.sub h0
        · filter_upwards [htend_log.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hlog1
          have hlt := Nat.lt_floor_add_one (κ * Real.log (n : ℝ))
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by linarith)]
          linarith
        · filter_upwards [htend_log.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hlog1
          have hle : (ℓfn n : ℝ) ≤ κ * Real.log (n : ℝ) := Nat.floor_le (by positivity)
          exact (div_le_iff₀ (by linarith)).mpr hle
      have hinv := (hℓ_div.const_mul (k₀ : ℝ)).inv₀ (by positivity)
      have hlim : ((k₀ : ℝ) * κ)⁻¹ = 1 / ((k₀ : ℝ) * κ) := by rw [one_div]
      rw [hlim] at hinv
      refine hinv.congr' ?_
      filter_upwards [htend_log.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hlog1
      field_simp [(show Real.log (n : ℝ) ≠ 0 by linarith)]
    have ht3 : Tendsto (fun n : ℕ ↦
        (Eerr n / 2 * Real.log ρhat) / (2 * (k₀ : ℝ) * (ℓfn n : ℝ))) atTop (𝓝 0) := by
      have hE_div : Tendsto (fun n : ℕ ↦ Eerr n / (ℓfn n : ℝ)) atTop (𝓝 0) := by
        have hconst : Tendsto (fun n : ℕ ↦
            (2 * (k₀ : ℝ) + ((r * r : ℕ) : ℝ) * (10 * (k₀ : ℝ) + 2)) / (ℓfn n : ℝ))
            atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            htend_ℓR.inv_tendsto_atTop.const_mul
              (2 * (k₀ : ℝ) + ((r * r : ℕ) : ℝ) * (10 * (k₀ : ℝ) + 2))
        have hlogt : Tendsto (fun n : ℕ ↦
            (((r * r : ℕ) : ℝ) * (2 * (Mfn n : ℝ) * Real.log (Mfn n : ℝ) /
              (((ℓfn n / 2) - 1 : ℕ) : ℝ))) / (ℓfn n : ℝ)) atTop (𝓝 0) := by
          refine squeeze_zero_norm'
            (a := fun n : ℕ ↦ (((r * r : ℕ) : ℝ) * (64 * (k₀ : ℝ))) *
              (Real.log (1 * ((Mfn n + 1 : ℕ) : ℝ)) / (ℓfn n : ℝ))) ?_ ?_
          · filter_upwards [htend_ℓR.eventually (Filter.eventually_ge_atTop (8 : ℝ))] with n hℓ8
            have hℓ_nat : 8 ≤ ℓfn n := by exact_mod_cast hℓ8
            have hℓ_pos : (0 : ℝ) < (ℓfn n : ℝ) := by linarith
            have hM_ge1 : (1 : ℝ) ≤ (Mfn n : ℝ) := by
              dsimp [Mfn]
              exact_mod_cast Nat.succ_le_of_lt
                (Nat.mul_pos (Nat.mul_pos (by norm_num) hk₀_1) (Nat.succ_pos _))
            have hden_ge : (ℓfn n : ℝ) / 4 ≤ (((ℓfn n / 2) - 1 : ℕ) : ℝ) := by
              have : ℓfn n ≤ 4 * (ℓfn n / 2 - 1) := by omega
              have hR : (ℓfn n : ℝ) ≤ 4 * (((ℓfn n / 2) - 1 : ℕ) : ℝ) := by exact_mod_cast this
              linarith
            have hden_pos : 0 < (((ℓfn n / 2) - 1 : ℕ) : ℝ) := by linarith
            have hM_le : (Mfn n : ℝ) ≤ 8 * (k₀ : ℝ) * (ℓfn n : ℝ) := by
              dsimp [Mfn]; push_cast; nlinarith [hk₀_pos]
            have hlog_le : Real.log (Mfn n : ℝ) ≤ Real.log (1 * ((Mfn n + 1 : ℕ) : ℝ)) := by
              rw [one_mul]; exact Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ _)
            have hnn : 0 ≤ (((r * r : ℕ) : ℝ) * (2 * (Mfn n : ℝ) * Real.log (Mfn n : ℝ) /
                (((ℓfn n / 2) - 1 : ℕ) : ℝ))) / (ℓfn n : ℝ) :=
              div_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hM_ge1))
                  hden_pos.le)) hℓ_pos.le
            rw [Real.norm_of_nonneg hnn]
            have hfrac : 2 * (Mfn n : ℝ) / (((ℓfn n / 2) - 1 : ℕ) : ℝ) ≤ 64 * (k₀ : ℝ) := by
              rw [div_le_iff₀ hden_pos]; nlinarith
            have hlog_nn : 0 ≤ Real.log (Mfn n : ℝ) := Real.log_nonneg hM_ge1
            have h1 : 2 * (Mfn n : ℝ) * Real.log (Mfn n : ℝ) / (((ℓfn n / 2) - 1 : ℕ) : ℝ) ≤
                64 * (k₀ : ℝ) * Real.log (1 * ((Mfn n + 1 : ℕ) : ℝ)) := by
              calc 2 * (Mfn n : ℝ) * Real.log (Mfn n : ℝ) / (((ℓfn n / 2) - 1 : ℕ) : ℝ)
                  = (2 * (Mfn n : ℝ) / (((ℓfn n / 2) - 1 : ℕ) : ℝ)) * Real.log (Mfn n : ℝ) := by
                    ring
                _ ≤ (64 * (k₀ : ℝ)) * Real.log (1 * ((Mfn n + 1 : ℕ) : ℝ)) :=
                    mul_le_mul hfrac hlog_le hlog_nn (by positivity)
            calc (((r * r : ℕ) : ℝ) * (2 * (Mfn n : ℝ) * Real.log (Mfn n : ℝ) /
                    (((ℓfn n / 2) - 1 : ℕ) : ℝ))) / (ℓfn n : ℝ)
                ≤ (((r * r : ℕ) : ℝ) * (64 * (k₀ : ℝ) * Real.log (1 * ((Mfn n + 1 : ℕ) : ℝ)))) /
                    (ℓfn n : ℝ) := by gcongr
              _ = (((r * r : ℕ) : ℝ) * (64 * (k₀ : ℝ))) *
                    (Real.log (1 * ((Mfn n + 1 : ℕ) : ℝ)) / (ℓfn n : ℝ)) := by ring
          · simpa using
              (hlogM_div_ℓ 1 zero_lt_one).const_mul (((r * r : ℕ) : ℝ) * (64 * (k₀ : ℝ)))
        have hsum := hconst.add hlogt
        simp only [add_zero] at hsum
        refine hsum.congr fun n ↦ ?_
        dsimp [Eerr]; ring
      have hscaled := hE_div.const_mul (Real.log ρhat / (4 * (k₀ : ℝ)))
      simp only [mul_zero] at hscaled
      refine hscaled.congr fun n ↦ ?_
      ring
    have htot := (ht1.add ht2).add ht3
    simp only [zero_add, add_zero] at htot
    have hlt_lim : 1 / ((k₀ : ℝ) * κ) < Real.log θ := by linarith
    filter_upwards [htot.eventually (gt_mem_nhds hlt_lim), hev1,
      Filter.eventually_ge_atTop 2] with n hlt hℓ4 hn2
    have hℓ_pos : (0 : ℝ) < (ℓfn n : ℝ) := by exact_mod_cast (by omega : 0 < ℓfn n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hP_pos : 0 < Pfac n := by dsimp [Pfac]; positivity
    have hE_pos : 0 < (n : ℝ) * Ebound n := by dsimp [Ebound]; positivity
    have hmul_lt : Real.log (Pfac n) + 2 * Real.log (n : ℝ) +
        Eerr n / 2 * Real.log ρhat < (2 * (k₀ : ℝ) * (ℓfn n : ℝ)) * Real.log θ := by
      have h1 := (mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 2 * (k₀ : ℝ) * (ℓfn n : ℝ) by
        positivity))
      have hLHS : 2 * (k₀ : ℝ) * (ℓfn n : ℝ) *
          (Real.log (Pfac n) / (2 * (k₀ : ℝ) * (ℓfn n : ℝ)) +
           Real.log (n : ℝ) / ((k₀ : ℝ) * (ℓfn n : ℝ)) +
           Eerr n / 2 * Real.log ρhat / (2 * (k₀ : ℝ) * (ℓfn n : ℝ))) =
          Real.log (Pfac n) + 2 * Real.log (n : ℝ) + Eerr n / 2 * Real.log ρhat := by
        field_simp [hk₀_pos.ne', hℓ_pos.ne']
      rw [hLHS] at h1; exact h1
    have hlog_LHS : Real.log ((n : ℝ) * Ebound n) =
        Real.log (Pfac n) + 2 * Real.log (n : ℝ) +
        ((2 * (k₀ : ℝ) * (ℓfn n : ℝ) + Eerr n) / 2) * Real.log ρhat := by
      have hrew : (n : ℝ) * Ebound n =
          (Pfac n * (n : ℝ) ^ 2) * ρhat ^ ((2 * (k₀ : ℝ) * (ℓfn n : ℝ) + Eerr n) / 2) := by
        dsimp [Ebound]; ring
      rw [hrew, Real.log_mul (by positivity) (by positivity),
        Real.log_mul hP_pos.ne' (by positivity), Real.log_pow, Real.log_rpow hρhat_pos]
      push_cast; ring
    have hlog_RHS : Real.log (target ^ (2 * k₀ * ℓfn n)) =
        (2 * (k₀ : ℝ) * (ℓfn n : ℝ)) * Real.log θ +
        ((k₀ : ℝ) * (ℓfn n : ℝ)) * Real.log ρhat := by
      have hbase_eq : target = θ * Real.sqrt ρhat := by
        dsimp [θ]; field_simp [hsqrt_pos.ne']
      rw [Real.log_pow, hbase_eq, Real.log_mul (by linarith) hsqrt_pos.ne',
        Real.log_sqrt hρhat_pos.le]
      push_cast; ring
    have hlog_lt : Real.log ((n : ℝ) * Ebound n) < Real.log (target ^ (2 * k₀ * ℓfn n)) := by
      rw [hlog_LHS, hlog_RHS]; linarith
    exact (Real.log_lt_log_iff hE_pos (pow_pos (by linarith) _)).mp hlog_lt
  have hev_all := (((hev1.and hev2).and hev3).and hev4).and hev5
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨⟨⟨⟨h1, h2a, h2b⟩, h3⟩, h4⟩, h5⟩ := hN₀ n hn
  exact ⟨h1, h2a, h2b, h3, h4, h5⟩

/-- **Theorem 60 / Theorem 79**: For any `±1`-weighted loopless symmetric atoms `A`, any 1-wise
edge-uniform negation law `ν`, and any `ε > 0`, there exists a constant `C_prob > 0` such that
for all `n ≥ 1`,
`Pr[ρ(B_n) ≥ √ρ(|B₁|) + ε] ≤ C_prob / n^{99/100}`. -/
theorem prob_nomadicSpectralRadius_ge_le {r c : ℕ} (hrc : 1 ≤ r + c)
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {ν : Fin c → PMF (Fin r → ℤˣ)}
    (hA : ∀ j, (A j).IsSymm) (hdiag : ∀ j i, A j i i = 0)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hν : IsEdgeUniformNegationLaw A ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_prob : ℝ, 0 < C_prob ∧ ∀ n : ℕ, 1 ≤ n →
      (∑ p : ConstraintLift r c n × SignAssignment r c n,
        @ite ℝ (Real.sqrt (matrixSpectralRadius (absBaseNomadicMatrix A)) + ε ≤
          matrixSpectralRadius (nomadicMatrix A p.1 p.2))
          (Classical.propDecidable _)
          (randomSignedLiftPMF ν n p).toReal
          0) ≤ C_prob / ((n : ℝ) ^ (99 / 100 : ℝ)) := by
  classical
  by_cases hnil : (absBaseNomadicMatrix A) ^ (Fintype.card (InstanceDart (n := 1) A)) = 0
  · -- Nilpotent case: `ρ(B_n) = 0` deterministically!
    refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
    have hzero : (∑ p : ConstraintLift r c n × SignAssignment r c n,
        if Real.sqrt (matrixSpectralRadius (absBaseNomadicMatrix A)) + ε ≤
          matrixSpectralRadius (nomadicMatrix A p.1 p.2)
        then (randomSignedLiftPMF ν n p).toReal
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hB0 := matrixSpectralRadius_eq_zero_of_pow_eq_zero
        (nomadicMatrix_pow_eq_zero_of_absBase_pow_eq_zero hnil p.1 p.2)
      rw [hB0]
      have hgt : ¬ (Real.sqrt (matrixSpectralRadius (absBaseNomadicMatrix A)) + ε ≤ 0) := by
        linarith [Real.sqrt_nonneg (matrixSpectralRadius (absBaseNomadicMatrix A))]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hgt
    rw [hzero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  · -- Non-nilpotent case: `1 ≤ ρ(|B₁|)`!
    let ρ₁ := matrixSpectralRadius (absBaseNomadicMatrix A)
    have hρ₁_ge1 : 1 ≤ ρ₁ := one_le_matrixSpectralRadius_of_absBase_pow_ne_zero A hnil
    have hsqrt_ge1 : 1 ≤ Real.sqrt ρ₁ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ₁_ge1
    let η : ℝ := min 1 (ε / 4)
    have hη_pos : 0 < η := lt_min zero_lt_one (by linarith)
    have hη_le : η ≤ ε / 4 := min_le_right _ _
    let ρhat : ℝ := (Real.sqrt ρ₁ + η) ^ 2
    have hρhat_gt : ρ₁ < ρhat := by
      have hsq : Real.sqrt ρ₁ ^ 2 = ρ₁ := Real.sq_sqrt (by linarith)
      dsimp [ρhat]; nlinarith
    have hρhat_ge1 : 1 ≤ ρhat := by linarith
    have hρhat_pos : 0 < ρhat := by linarith
    have hsqrt_ρhat : Real.sqrt ρhat = Real.sqrt ρ₁ + η :=
      Real.sqrt_sq (by linarith)
    obtain ⟨C₀, hC₀_ge1, hdelta⟩ := exists_const_deltaCount_le A hρhat_gt
    let K_fresh : ℝ := C₀ * (((r + c + 1 : ℕ) : ℝ) ^ 3)
    have hK_ge1 : 1 ≤ K_fresh := by
      have hrc1 : (1 : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + c + 1)
      dsimp [K_fresh]; nlinarith [one_le_pow₀ hrc1 (n := 3)]
    let θ : ℝ := (Real.sqrt ρ₁ + ε) / Real.sqrt ρhat
    have hθ_gt1 : 1 < θ := by
      dsimp [θ]; rw [one_lt_div (by rw [hsqrt_ρhat]; linarith), hsqrt_ρhat]; linarith
    have hlogθ_pos : 0 < Real.log θ := Real.log_pos hθ_gt1
    let κ := tangleFreeKappa r c
    have hκ_pos : 0 < κ := tangleFreeKappa_pos r c
    -- Pick CONSTANT `k₀ ≥ 1` with `1 / (k₀ * κ) < Real.log θ / 2`!
    obtain ⟨k₀_raw, hk₀_gt⟩ := exists_nat_gt (2 / (κ * Real.log θ) + 1)
    let k₀ : ℕ := max k₀_raw 1
    have hk₀_1 : 1 ≤ k₀ := le_max_right _ _
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_1
    have hrate_lt : 1 / ((k₀ : ℝ) * κ) < Real.log θ / 2 := by
      have hk₀_ge : 2 / (κ * Real.log θ) < (k₀ : ℝ) := by
        have h1 : (k₀_raw : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast le_max_left k₀_raw 1
        linarith
      have h2 : 2 < (k₀ : ℝ) * (κ * Real.log θ) := (div_lt_iff₀ (by positivity)).mp hk₀_ge
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    obtain ⟨C_tf, hC_tf_pos, htf_prob⟩ := prob_not_isTangleFree_le r c hrc
    let ℓfn (n : ℕ) : ℕ := ⌊κ * Real.log (n : ℝ)⌋₊
    let Mfn (n : ℕ) : ℕ := 4 * k₀ * (ℓfn n + 1)
    let Qfn (n : ℕ) : ℝ := (((12 * (Mfn n + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ 3
    let Eerr (n : ℕ) : ℝ :=
      2 * (k₀ : ℝ) + ((r * r : ℕ) : ℝ) *
        (10 * (k₀ : ℝ) + 2 +
         2 * (Mfn n : ℝ) * Real.log (Mfn n : ℝ) / (((ℓfn n / 2) - 1 : ℕ) : ℝ))
    let Pfac (n : ℕ) : ℝ :=
      2 * Real.exp 1 * ((Mfn n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) *
        ((((12 * (Mfn n + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀))
    let Ebound (n : ℕ) : ℝ :=
      Pfac n * (n : ℝ) * ρhat ^ ((2 * (k₀ : ℝ) * (ℓfn n : ℝ) + Eerr n) / 2)
    obtain ⟨N₀, hN₀⟩ := eventually_traceMethod_bounds (r := r) hk₀_1 hκ_pos hK_ge1 hρhat_ge1
      (by rw [hsqrt_ρhat]; linarith) hrate_lt
    let C_prob : ℝ := max (C_tf + 1) ((max N₀ 1 : ℕ) : ℝ)
    refine ⟨C_prob, by positivity, fun n hn1 ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    by_cases hbig : N₀ ≤ n
    · obtain ⟨hℓ4, hMlt, hMsq, hlogM, hQle, hElt⟩ := hN₀ n hbig
      let ℓ := ℓfn n
      let M := Mfn n
      have hℓ1 : 1 ≤ ℓ := by dsimp only [ℓ, ℓfn]; omega
      -- Step A: `E[S] ≤ Ebound n` via `expected_selectiveTrace_le_R`, Lemma 83, Cor 78, Lemma 77.
      have hexp_le : (∑ p : ConstraintLift r c n × SignAssignment r c n,
          (randomSignedLiftPMF ν n p).toReal * selectiveTrace A p.1 p.2 k₀ ℓ) ≤ Ebound n := by
        have hstep1 := expected_selectiveTrace_le_R hA hpm hν hk₀_1 hℓ1 hMlt
        have hexp_e : Real.exp (((M : ℕ) : ℝ) ^ 2 / ((n : ℝ) - ((M : ℕ) : ℝ))) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hden : (0 : ℝ) < (n : ℝ) - (M : ℝ) := by
            have : (M : ℝ) < (n : ℝ) := by exact_mod_cast hMlt
            linarith
          rw [div_le_one hden]
          have hnat : M ^ 2 + M ≤ n := by dsimp only [M, Mfn, ℓfn] at *; omega
          have hR : (M : ℝ) ^ 2 + (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
          linarith
        -- Partition the sum `R` over `f = C.freshCount` and `b = C.boundaryCount`!
        let GoodL := Finset.univ.filter fun C : Linkage A n k₀ ℓ ↦
          C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree
        have hR_eq : (∑ C : Linkage A n k₀ ℓ,
              if C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree
              then ((n : ℝ)⁻¹) ^ C.edgeSet.card else 0) =
            ∑ C ∈ GoodL, ((n : ℝ)⁻¹) ^ (C.freshCount hk₀_1 + C.boundaryCount hk₀_1) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          rw [C.card_fresh_add_boundary_eq hk₀_1]
        have hR_le : (∑ C ∈ GoodL, ((n : ℝ)⁻¹) ^ (C.freshCount hk₀_1 + C.boundaryCount hk₀_1)) ≤
            (Pfac n / Real.exp 1) * (n : ℝ) *
              ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2) := by
          -- Fiber by `(C.freshCount hk₀_1, C.boundaryCount hk₀_1)` in `range (M+1) × range (M+1)`.
          have hmaps_fb : ∀ C ∈ GoodL,
              (C.freshCount hk₀_1, C.boundaryCount hk₀_1) ∈
                Finset.range (M + 1) ×ˢ Finset.range (M + 1) := by
            intro C _
            have hsum := C.card_fresh_add_boundary_eq hk₀_1
            have hleM : C.edgeSet.card ≤ M := C.card_edgeSet_le
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps_fb, Finset.sum_product]
          have hinner_b : ∀ f ∈ Finset.range (M + 1),
              (∑ b ∈ Finset.range (M + 1),
                ∑ C ∈ GoodL.filter (fun C ↦ (C.freshCount hk₀_1, C.boundaryCount hk₀_1) = (f, b)),
                  ((n : ℝ)⁻¹) ^ (C.freshCount hk₀_1 + C.boundaryCount hk₀_1)) ≤
              2 * (n : ℝ) * ((r + 1 : ℕ) : ℝ) *
                ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀)) *
                ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2) := by
            intro f _
            by_cases hf_ok : (f : ℝ) ≤ 2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n
            · have hterm_b : ∀ b ∈ Finset.range (M + 1),
                  (∑ C ∈ GoodL.filter
                    (fun C ↦ (C.freshCount hk₀_1, C.boundaryCount hk₀_1) = (f, b)),
                    ((n : ℝ)⁻¹) ^ (C.freshCount hk₀_1 + C.boundaryCount hk₀_1)) ≤
                  ((n : ℝ) * ((r + 1 : ℕ) : ℝ) *
                    ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀)) *
                    ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2)) *
                  (Qfn n / (n : ℝ)) ^ b := by
                intro b _
                have hfilt_eq : GoodL.filter (fun C ↦
                      (C.freshCount hk₀_1, C.boundaryCount hk₀_1) = (f, b)) =
                    Finset.univ.filter fun C : Linkage A n k₀ ℓ ↦
                      C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree ∧
                      C.freshCount hk₀_1 = f ∧ C.boundaryCount hk₀_1 = b := by
                  ext C; simp only [GoodL, Finset.mem_filter, Finset.mem_univ, true_and,
                    Prod.mk.injEq]; tauto
                have hsum_const : (∑ C ∈ GoodL.filter (fun C ↦
                      (C.freshCount hk₀_1, C.boundaryCount hk₀_1) = (f, b)),
                    ((n : ℝ)⁻¹) ^ (C.freshCount hk₀_1 + C.boundaryCount hk₀_1)) =
                    ((GoodL.filter (fun C ↦
                      (C.freshCount hk₀_1, C.boundaryCount hk₀_1) = (f, b))).card : ℝ) *
                    ((n : ℝ)⁻¹) ^ (f + b) := by
                  rw [Finset.sum_congr rfl fun C hC ↦ by
                    have h := Prod.mk.inj (Finset.mem_filter.mp hC).2
                    rw [h.1, h.2]]
                  simp
                rw [hsum_const, hfilt_eq]
                have h83 := card_linkages_le hdiag hk₀_1 hℓ1 hMlt hC₀_ge1 hρhat_ge1 hdelta f b
                have h83_eq : (@Finset.filter _ (fun C : Linkage A n k₀ ℓ ↦
                    C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree ∧
                    C.freshCount hk₀_1 = f ∧ C.boundaryCount hk₀_1 = b)
                    (Classical.decPred _) Finset.univ) =
                  (Finset.univ.filter fun C : Linkage A n k₀ ℓ ↦
                    C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree ∧
                    C.freshCount hk₀_1 = f ∧ C.boundaryCount hk₀_1 = b) := by ext C; simp
                rw [h83_eq] at h83
                have hrle : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
                have hpow_f : ρhat ^ ((f : ℝ) / 2) ≤
                    ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2) :=
                  Real.rpow_le_rpow_of_exponent_le hρhat_ge1 (by linarith)
                have hcancel : ((n : ℝ) ^ (f + 1)) * (((n : ℝ)⁻¹) ^ (f + b)) =
                    (n : ℝ) * ((n : ℝ)⁻¹) ^ b := by
                  rw [pow_succ, pow_add, inv_pow, inv_pow]
                  field_simp [hn_pos.ne']
                have hpow_kb : ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀ + 3 * b)) =
                    ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀)) * (Qfn n) ^ b := by
                  rw [pow_add, pow_mul (((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) 3 b]
                calc _ ≤ (((n : ℝ) ^ (f + 1)) * (r : ℝ) *
                      ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀ + 3 * b)) *
                      ρhat ^ ((f : ℝ) / 2)) * (((n : ℝ)⁻¹) ^ (f + b)) :=
                      mul_le_mul_of_nonneg_right h83 (by positivity)
                  _ = (((n : ℝ) ^ (f + 1)) * (((n : ℝ)⁻¹) ^ (f + b))) * (r : ℝ) *
                      ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀ + 3 * b)) *
                      ρhat ^ ((f : ℝ) / 2) := by ring
                  _ = (n : ℝ) * (r : ℝ) *
                      ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀)) *
                      ρhat ^ ((f : ℝ) / 2) * (Qfn n / (n : ℝ)) ^ b := by
                      rw [hcancel, hpow_kb, div_pow, inv_pow]; ring
                  _ ≤ ((n : ℝ) * ((r + 1 : ℕ) : ℝ) *
                      ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀)) *
                      ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2)) *
                      (Qfn n / (n : ℝ)) ^ b := by gcongr
              calc ∑ b ∈ Finset.range (M + 1), _
                  ≤ ∑ b ∈ Finset.range (M + 1),
                      ((n : ℝ) * ((r + 1 : ℕ) : ℝ) *
                        ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀)) *
                        ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2)) *
                      (Qfn n / (n : ℝ)) ^ b := Finset.sum_le_sum hterm_b
                _ = ((n : ℝ) * ((r + 1 : ℕ) : ℝ) *
                      ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀)) *
                      ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2)) *
                    ∑ b ∈ Finset.range (M + 1), (Qfn n / (n : ℝ)) ^ b := by rw [← Finset.mul_sum]
                _ ≤ _ * 2 := mul_le_mul_of_nonneg_left
                    (sum_geom_le_two (by dsimp [Qfn]; positivity)
                      ((div_le_iff₀ hn_pos).mpr (by linarith)) (M + 1)) (by positivity)
                _ = _ := by ring
            · -- By Corollary 78 + Lemma 77, no `C ∈ GoodL` can have `freshCount > 2k₀ℓ + Eerr n`!
              have hzero : (∑ b ∈ Finset.range (M + 1),
                  ∑ C ∈ GoodL.filter (fun C ↦ (C.freshCount hk₀_1, C.boundaryCount hk₀_1) = (f, b)),
                    ((n : ℝ)⁻¹) ^ (C.freshCount hk₀_1 + C.boundaryCount hk₀_1)) = 0 := by
                refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun C hC ↦ ?_
                exfalso; apply hf_ok
                obtain ⟨hCG, hfb⟩ := Finset.mem_filter.mp hC
                obtain ⟨hval, htf, hsf⟩ := (Finset.mem_filter.mp hCG).2
                have hfC : C.freshCount hk₀_1 = f := congr_arg Prod.fst hfb
                have h78 := card_vertSet_le_of_valid_singletonFree hdiag hk₀_1 hval hsf
                have h77 := card_degree_ge_three_linkage_le hdiag hk₀_1 hℓ4 htf hlogM
                rw [← C.card_fresh_eq hk₀_1, hfC] at h78
                have h78R : (f : ℝ) ≤ (2 * k₀ * (ℓ + 1) : ℕ) +
                    ((r * r : ℕ) : ℝ) *
                      ((Finset.univ.filter fun v : C.vertSet ↦ 3 ≤ C.graph.degree v).card : ℝ) := by
                  exact_mod_cast h78
                have hmul77 := mul_le_mul_of_nonneg_left h77 (Nat.cast_nonneg (α := ℝ) (r * r))
                dsimp only [Eerr, M, Mfn, ℓ] at h78R hmul77 ⊢
                push_cast at h78R hmul77 ⊢
                linarith
              rw [hzero]; positivity
          calc ∑ f ∈ Finset.range (M + 1), _
              ≤ ∑ _f ∈ Finset.range (M + 1),
                  (2 * (n : ℝ) * ((r + 1 : ℕ) : ℝ) *
                    ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀)) *
                    ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2)) :=
                Finset.sum_le_sum hinner_b
            _ = ((M + 1 : ℕ) : ℝ) * (2 * (n : ℝ) * ((r + 1 : ℕ) : ℝ) *
                  ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ (4 * k₀)) *
                  ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2)) := by
                simp [Finset.sum_const]
            _ = (Pfac n / Real.exp 1) * (n : ℝ) *
                  ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2) := by
                dsimp only [Pfac, M]; field_simp [(Real.exp_pos 1).ne']
        have hR_nn : 0 ≤ ∑ C ∈ GoodL, ((n : ℝ)⁻¹) ^ (C.freshCount hk₀_1 + C.boundaryCount hk₀_1) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hR_align : (∑ C : Linkage A n k₀ ℓ,
              @ite ℝ (C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree)
                (Classical.propDecidable _) (((n : ℝ)⁻¹) ^ C.edgeSet.card) 0) =
            ∑ C : Linkage A n k₀ ℓ,
              if C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree
              then ((n : ℝ)⁻¹) ^ C.edgeSet.card else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
        rw [hR_align, hR_eq] at hstep1
        calc _ ≤ Real.exp (((M : ℕ) : ℝ) ^ 2 / ((n : ℝ) - ((M : ℕ) : ℝ))) *
              ∑ C ∈ GoodL, ((n : ℝ)⁻¹) ^ (C.freshCount hk₀_1 + C.boundaryCount hk₀_1) := hstep1
          _ ≤ Real.exp 1 *
              ((Pfac n / Real.exp 1) * (n : ℝ) *
                ρhat ^ ((2 * (k₀ : ℝ) * (ℓ : ℝ) + Eerr n) / 2)) :=
              mul_le_mul hexp_e hR_le hR_nn (Real.exp_pos 1).le
          _ = Ebound n := by dsimp only [Ebound, ℓ]; field_simp [(Real.exp_pos 1).ne']
      -- Step B: Combine `prob_spectralRadius_gt_of_expected_le` + `prob_not_isTangleFree_le`!
      have hEb_pos : 0 < Ebound n := by dsimp [Ebound, Pfac]; positivity
      have hmarkov := prob_spectralRadius_gt_of_expected_le hEb_pos hk₀_1 hℓ1 hn1 hexp_le
      have hmk_align : (∑ H : ConstraintLift r c n,
            @ite ℝ (¬ IsTangleFree H.bipartiteGraph ℓ) (Classical.propDecidable _)
              (randomLiftPMF r c n H).toReal 0) =
          ∑ H : ConstraintLift r c n,
            if ¬ IsTangleFree H.bipartiteGraph ℓ then (randomLiftPMF r c n H).toReal else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
      rw [hmk_align] at hmarkov
      have hmono_ev : (∑ p : ConstraintLift r c n × SignAssignment r c n,
            if Real.sqrt ρ₁ + ε ≤ matrixSpectralRadius (nomadicMatrix A p.1 p.2)
            then (randomSignedLiftPMF ν n p).toReal else 0) ≤
          ∑ p : ConstraintLift r c n × SignAssignment r c n,
            if (n : ℝ) * Ebound n <
              (matrixSpectralRadius (nomadicMatrix A p.1 p.2)) ^ (2 * k₀ * ℓ)
            then (randomSignedLiftPMF ν n p).toReal else 0 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          calc (n : ℝ) * Ebound n < (Real.sqrt ρ₁ + ε) ^ (2 * k₀ * ℓ) := hElt
            _ ≤ (matrixSpectralRadius (nomadicMatrix A p.1 p.2)) ^ (2 * k₀ * ℓ) :=
                pow_le_pow_left₀ (by positivity) h1 _
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
      have htf_n := htf_prob n ℓ hn1 (Nat.floor_le (mul_nonneg hκ_pos.le (Real.log_nonneg hn_ge1)))
      have htf_eq : (∑ H : ConstraintLift r c n,
            if ¬ IsTangleFree H.bipartiteGraph ℓ then (randomLiftPMF r c n H).toReal else 0) =
          ∑ H : ConstraintLift r c n,
            if @decide (¬ IsTangleFree H.bipartiteGraph ℓ) (Classical.propDecidable _)
            then (randomLiftPMF r c n H).toReal else 0 := by
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        by_cases h : IsTangleFree H.bipartiteGraph ℓ <;> simp [h]
      have hinv_le : 1 / (n : ℝ) ≤ 1 / (n : ℝ) ^ (99 / 100 : ℝ) := by
        refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) ?_
        calc (n : ℝ) ^ (99 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      have hC_ge : C_tf + 1 ≤ C_prob := le_max_left _ _
      calc _ ≤ (∑ H : ConstraintLift r c n,
            if ¬ IsTangleFree H.bipartiteGraph ℓ then (randomLiftPMF r c n H).toReal else 0) +
            1 / (n : ℝ) := hmono_ev.trans hmarkov
        _ ≤ C_tf / (n : ℝ) ^ (99 / 100 : ℝ) + 1 / (n : ℝ) ^ (99 / 100 : ℝ) := by
            rw [htf_eq]; linarith
        _ = (C_tf + 1) / (n : ℝ) ^ (99 / 100 : ℝ) := by ring
        _ ≤ C_prob / (n : ℝ) ^ (99 / 100 : ℝ) := by gcongr
    · -- Small `n < N₀`: `Pr[...] ≤ 1 ≤ N₀ / n^{99/100} ≤ C_prob / n^{99/100}`!
      have hprob_le1 : (∑ p : ConstraintLift r c n × SignAssignment r c n,
            if Real.sqrt ρ₁ + ε ≤ matrixSpectralRadius (nomadicMatrix A p.1 p.2)
            then (randomSignedLiftPMF ν n p).toReal else 0) ≤ 1 := by
        calc _ ≤ ∑ p : ConstraintLift r c n × SignAssignment r c n,
              (randomSignedLiftPMF ν n p).toReal :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
          _ = 1 := by
              have hsum := (randomSignedLiftPMF ν n).tsum_coe
              rw [tsum_fintype] at hsum
              rw [← ENNReal.toReal_sum (fun p _ ↦ (randomSignedLiftPMF ν n).apply_ne_top p), hsum,
                ENNReal.toReal_one]
      have hpow_le : (n : ℝ) ^ (99 / 100 : ℝ) ≤ C_prob := by
        have h1 : (n : ℝ) ^ (99 / 100 : ℝ) ≤ (n : ℝ) := by
          calc (n : ℝ) ^ (99 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        have h2 : (n : ℝ) ≤ ((max N₀ 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ max N₀ 1 by omega)
        have h3 : ((max N₀ 1 : ℕ) : ℝ) ≤ C_prob := le_max_right _ _
        linarith
      exact hprob_le1.trans ((one_le_div (Real.rpow_pos_of_pos hn_pos _)).mpr hpow_le)

/-- **Theorem 22 / Theorem 60 (asymptotic `o_n(1)` form)**:
`Pr[ρ(B_n) ≥ √ρ(|B₁|) + ε] → 0` as `n → ∞`. -/
theorem prob_nomadicSpectralRadius_ge_tendsto_zero {r c : ℕ} (hrc : 1 ≤ r + c)
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {ν : Fin c → PMF (Fin r → ℤˣ)}
    (hA : ∀ j, (A j).IsSymm) (hdiag : ∀ j i, A j i i = 0)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hν : IsEdgeUniformNegationLaw A ν)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        @ite ℝ (Real.sqrt (matrixSpectralRadius (absBaseNomadicMatrix A)) + ε ≤
          matrixSpectralRadius (nomadicMatrix A p.1 p.2))
          (Classical.propDecidable _)
          (randomSignedLiftPMF ν n p).toReal
          0) atTop (𝓝 0) := by
  classical
  obtain ⟨C, _, hC⟩ := prob_nomadicSpectralRadius_ge_le hrc hA hdiag hpm hν hε
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ C / (n : ℝ) ^ (99 / 100 : ℝ)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnn : 0 ≤ ∑ p : ConstraintLift r c n × SignAssignment r c n,
        if Real.sqrt (matrixSpectralRadius (absBaseNomadicMatrix A)) + ε ≤
          matrixSpectralRadius (nomadicMatrix A p.1 p.2)
        then (randomSignedLiftPMF ν n p).toReal else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [Real.norm_of_nonneg hnn]
    exact hC n hn
  · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (99 / 100 : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).inv_tendsto_atTop.comp
        tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using h0.const_mul C

private theorem nonempty_instanceDart_of_twoEig {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 1 ≤ c) :
    Nonempty (InstanceDart (n := 1) A) := by
  let j₀ : Fin c := ⟨0, by omega⟩
  by_contra hempty
  have hzero : A j₀ = 0 := by
    ext u v
    by_contra hnz
    exact hempty ⟨⟨j₀, 0, u, v, hnz⟩⟩
  have heig0 : ∀ i : Fin r, (hA j₀).isHermitian.eigenvalues i = 0 := fun i ↦ by
    have hm := (hA j₀).isHermitian.mulVec_eigenvectorBasis i
    have h0v : A j₀ *ᵥ ((hA j₀).isHermitian.eigenvectorBasis i).ofLp = 0 := by
      ext u; simp [Matrix.mulVec, dotProduct, hzero]
    rw [h0v] at hm
    have hne : (hA j₀).isHermitian.eigenvectorBasis i ≠ 0 := by
      intro h0
      have h1 := (hA j₀).isHermitian.eigenvectorBasis.orthonormal.1 i
      simp [h0] at h1
    have hne_v : ((hA j₀).isHermitian.eigenvectorBasis i).ofLp ≠ 0 :=
      fun h ↦ hne (by ext k; exact congr_fun h k)
    exact (smul_eq_zero.mp hm.symm).resolve_right hne_v
  obtain ⟨i₁, hi₁⟩ := (hA j₀).exists_eig₁
  obtain ⟨i₂, hi₂⟩ := (hA j₀).exists_eig₂
  exact (hA j₀).ne (hi₁.symm.trans ((heig0 i₁).trans ((heig0 i₂).symm.trans hi₂)))

/-- **Theorem 22 (two-eigenvalue specialization, quantitative `O(1 / n^{99/100})`)**:
For `c ≥ 2` two-eigenvalue `±1`-weighted atoms `A` with eigenvalues `lam₁, lam₂`,
`Pr[ρ(B_n) ≥ √α_gr + ε] ≤ C_prob / n^{99/100}`. -/
theorem prob_nomadicSpectralRadius_twoEig_ge_le {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hc : 2 ≤ c) {ν : Fin c → PMF (Fin r → ℤˣ)} (hν : IsEdgeUniformNegationLaw A ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_prob : ℝ, 0 < C_prob ∧ ∀ n : ℕ, 1 ≤ n →
      (∑ p : ConstraintLift r c n × SignAssignment r c n,
        @ite ℝ (Real.sqrt (alphaGr lam₁ lam₂ c) + ε ≤
          matrixSpectralRadius (nomadicMatrix A p.1 p.2))
          (Classical.propDecidable _)
          (randomSignedLiftPMF ν n p).toReal
          0) ≤ C_prob / ((n : ℝ) ^ (99 / 100 : ℝ)) := by
  classical
  have hrad := matrixSpectralRadius_absBaseNomadicMatrix hA hpm (by omega)
    (nonempty_instanceDart_of_twoEig hA (by omega))
  rw [← hrad]
  exact prob_nomadicSpectralRadius_ge_le (by omega)
    (fun j ↦ (hA j).isSymm) (fun j i ↦ (hA j).diag_zero i) hpm hν hε

/-- **Theorem 22 (two-eigenvalue specialization, `o_n(1)`)**:
`Pr[ρ(B_n) ≥ √α_gr + ε] → 0` as `n → ∞`. -/
theorem prob_nomadicSpectralRadius_twoEig_ge_tendsto_zero {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hc : 2 ≤ c) {ν : Fin c → PMF (Fin r → ℤˣ)} (hν : IsEdgeUniformNegationLaw A ν)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        @ite ℝ (Real.sqrt (alphaGr lam₁ lam₂ c) + ε ≤
          matrixSpectralRadius (nomadicMatrix A p.1 p.2))
          (Classical.propDecidable _)
          (randomSignedLiftPMF ν n p).toReal
          0) atTop (𝓝 0) := by
  classical
  have hrad := matrixSpectralRadius_absBaseNomadicMatrix hA hpm (by omega)
    (nonempty_instanceDart_of_twoEig hA (by omega))
  rw [← hrad]
  exact prob_nomadicSpectralRadius_ge_tendsto_zero (by omega)
    (fun j ↦ (hA j).isSymm) (fun j i ↦ (hA j).diag_zero i) hpm hν hε

end Papers.lipics_stacs_2020_50
