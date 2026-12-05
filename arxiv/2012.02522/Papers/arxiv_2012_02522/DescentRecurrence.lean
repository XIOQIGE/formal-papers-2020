module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02522.DescentBounds

import PaperLib.Optimization.FirstOrder.DescentRecurrence

/-!
# Weighted Power-Descent Recurrences and Abstract Sharpness Rates

Weighted Polyak/power-descent recurrences and abstract sharpness-regime convergence rate
theorems for `θ ∈ (1/2, 1]`, `θ = 1/2`, and `θ ∈ [0, 1/2)`, proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology

/-! ### Section 1: Weighted Power-Descent Recurrence and Abstract Sharpness Rates -/

section WeightedPolyak

private lemma weighted_power_descent_antitone {q c : ℝ} {Δ α : ℕ → ℝ} {t₀ : ℕ}
    (hc : 0 < c) (hΔ : ∀ j ≥ t₀, 0 ≤ Δ j) (hα : ∀ j ≥ t₀, 0 ≤ α j)
    (hstep : ∀ j ≥ t₀, Δ (j + 1) ≤ Δ j - c * α j * (Δ j) ^ (1 + q)) :
    ∀ {m n : ℕ}, t₀ ≤ m → m ≤ n → Δ n ≤ Δ m := by
  intro m n hm hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hge : t₀ ≤ m + d := by omega
    have hnn : 0 ≤ c * α (m + d) * (Δ (m + d)) ^ (1 + q) :=
      mul_nonneg (mul_nonneg hc.le (hα _ hge)) (Real.rpow_nonneg (hΔ _ hge) _)
    exact (show Δ (m + d + 1) ≤ Δ (m + d) by linarith [hstep (m + d) hge]).trans
      (ih (Nat.le_add_right m d))

private lemma weighted_power_descent_inv_rpow {q c : ℝ} {Δ α : ℕ → ℝ} {t₀ t : ℕ}
    (hq : 0 < q) (hc : 0 < c) (hΔ : ∀ j ≥ t₀, 0 ≤ Δ j) (hα : ∀ j ≥ t₀, 0 ≤ α j)
    (hstep : ∀ j ≥ t₀, Δ (j + 1) ≤ Δ j - c * α j * (Δ j) ^ (1 + q))
    (ht : t₀ ≤ t) (hpos : 0 < Δ t) :
    (Δ t₀) ^ (-q) + q * c * ∑ i ∈ Finset.Ico t₀ t, α i ≤ (Δ t) ^ (-q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction n with
  | zero => simp
  | succ n ih =>
    have hge : t₀ ≤ t₀ + n := Nat.le_add_right t₀ n
    have hpos_n : 0 < Δ (t₀ + n) :=
      hpos.trans_le (weighted_power_descent_antitone hc hΔ hα hstep hge (Nat.le_succ _))
    have hih := ih hge hpos_n
    have hsub : c * α (t₀ + n) * (Δ (t₀ + n)) ^ (1 + q) ≤ Δ (t₀ + n) - Δ (t₀ + (n + 1)) := by
      rw [show t₀ + (n + 1) = (t₀ + n) + 1 by omega]; linarith [hstep (t₀ + n) hge]
    have hj := Optimization.inv_rpow_add_mul_le_inv_rpow_of_sub_ge hq
      (mul_nonneg hc.le (hα (t₀ + n) hge)) (hΔ (t₀ + n) hge) hpos hsub
    rw [show t₀ + (n + 1) = (t₀ + n) + 1 by omega] at hj ⊢
    rw [Finset.sum_Ico_succ_top hge, mul_add]; linarith

private lemma weighted_power_descent_le_anchored {q c : ℝ} {Δ α : ℕ → ℝ} {t₀ t : ℕ}
    (hq : 0 < q) (hc : 0 < c) (hΔ : ∀ j ≥ t₀, 0 ≤ Δ j) (hα : ∀ j ≥ t₀, 0 ≤ α j)
    (hstep : ∀ j ≥ t₀, Δ (j + 1) ≤ Δ j - c * α j * (Δ j) ^ (1 + q)) (ht : t₀ ≤ t) :
    Δ t ≤ Δ t₀ * (1 + q * c * (Δ t₀) ^ q * ∑ i ∈ Finset.Ico t₀ t, α i) ^ (-(1 / q)) := by
  set S := ∑ i ∈ Finset.Ico t₀ t, α i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ hα i (Finset.mem_Ico.mp hi).1
  have hΔ0 : 0 ≤ Δ t₀ := hΔ t₀ le_rfl; set B := 1 + q * c * (Δ t₀) ^ q * S
  have hB : 0 < B := by linarith [show 0 ≤ q * c * (Δ t₀) ^ q * S by positivity]
  rcases eq_or_lt_of_le (hΔ t ht) with hzero | hpos
  · rw [← hzero]; exact mul_nonneg hΔ0 (Real.rpow_nonneg hB.le _)
  · have hpos0 := hpos.trans_le (weighted_power_descent_antitone hc hΔ hα hstep le_rfl ht)
    have htele := weighted_power_descent_inv_rpow hq hc hΔ hα hstep ht hpos
    have h0q_pos : 0 < (Δ t₀) ^ (-q) := Real.rpow_pos_of_pos hpos0 (-q)
    have hc0 : (Δ t₀) ^ (-q) * (Δ t₀) ^ q = 1 := by
      rw [← Real.rpow_add hpos0, neg_add_cancel, Real.rpow_zero]
    have hprod_eq : (Δ t₀) ^ (-q) * B = (Δ t₀) ^ (-q) + q * c * S := by
      dsimp only [B]; linear_combination q * c * S * hc0
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos h0q_pos hB)
      (by linarith : (Δ t₀) ^ (-q) * B ≤ (Δ t) ^ (-q)) (neg_nonpos.mpr (one_div_nonneg.mpr hq.le))
    rwa [← Real.rpow_mul hpos.le, show (-q) * -(1 / q) = 1 by field_simp [hq.ne'],
      Real.rpow_one, Real.mul_rpow h0q_pos.le hB.le, ← Real.rpow_mul hpos0.le,
      show (-q) * -(1 / q) = 1 by field_simp [hq.ne'], Real.rpow_one] at hpow

private lemma weighted_power_descent_le_universal {q c : ℝ} {Δ α : ℕ → ℝ} {t₀ t : ℕ}
    (hq : 0 < q) (hc : 0 < c) (hΔ : ∀ j ≥ t₀, 0 ≤ Δ j) (hα : ∀ j ≥ t₀, 0 ≤ α j)
    (hstep : ∀ j ≥ t₀, Δ (j + 1) ≤ Δ j - c * α j * (Δ j) ^ (1 + q))
    (ht : t₀ < t) (hS_pos : 0 < ∑ i ∈ Finset.Ico t₀ t, α i) :
    Δ t ≤ (q * c * ∑ i ∈ Finset.Ico t₀ t, α i) ^ (-(1 / q)) := by
  have hA : 0 < q * c * ∑ i ∈ Finset.Ico t₀ t, α i := by positivity
  rcases eq_or_lt_of_le (hΔ t ht.le) with hzero | hpos
  · rw [← hzero]; exact Real.rpow_nonneg hA.le _
  · have hpos0 := hpos.trans_le (weighted_power_descent_antitone hc hΔ hα hstep le_rfl ht.le)
    have htele := weighted_power_descent_inv_rpow hq hc hΔ hα hstep ht.le hpos
    have h0q_pos : 0 < (Δ t₀) ^ (-q) := Real.rpow_pos_of_pos hpos0 (-q)
    have hpow := Real.rpow_le_rpow_of_nonpos hA
      (by linarith : q * c * ∑ i ∈ Finset.Ico t₀ t, α i ≤ (Δ t) ^ (-q))
      (neg_nonpos.mpr (one_div_nonneg.mpr hq.le))
    rwa [← Real.rpow_mul hpos.le, show (-q) * -(1 / q) = 1 by field_simp [hq.ne'],
      Real.rpow_one] at hpow

private lemma exists_first_le_of_linear_above {δ : ℕ → ℝ} {thresh ρ : ℝ}
    (hthresh : 0 < thresh) (hρ : 0 < ρ) (hδ_nn : ∀ t, 0 ≤ δ t)
    (hstep : ∀ t, thresh < δ t → δ (t + 1) ≤ δ t * (1 - ρ)) :
    ∃ t₀ : ℕ, δ t₀ ≤ thresh ∧ ∀ j < t₀, thresh < δ j := by
  classical
  have hex : ∃ t : ℕ, δ t ≤ thresh := by
    by_contra hall; push Not at hall
    have hlin : ∀ j ≥ 0, ρ * δ j ≤ δ j - δ (j + 1) := fun j _ ↦ by linarith [hstep j (hall j)]
    have hρ1 := Optimization.le_one_of_linear_descent (fun j _ ↦ hδ_nn j) hlin
      (hthresh.trans (hall 0))
    have htend : Tendsto (fun t ↦ (1 - ρ) ^ t * δ 0) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - ρ) (by linarith)
      simpa using h0.mul_const (δ 0)
    obtain ⟨t, ht⟩ := (htend.eventually (Iio_mem_nhds hthresh)).exists
    have hle : δ t ≤ (1 - ρ) ^ t * δ 0 := by
      simpa using Optimization.linear_descent_le_pow (fun j _ ↦ hδ_nn j) hlin (Nat.zero_le t)
    linarith [hall t]
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ lt_of_not_ge (Nat.find_min hex hj)⟩

private lemma lin_above_step_of_sharp {δNext_t δ_t α_t ζ θ M_up γ η : ℝ}
    (hζ : 0 < ζ) (hM : 0 < M_up) (hγ0 : 0 < γ) (hη1 : η < 1) (hα : 0 < α_t)
    (hδ_pos : 0 < δ_t) (hpow_le : δ_t ^ (2 * θ - 1) ≤ ζ ^ 2 / M_up)
    (himp : δNext_t - δ_t ≤
      α_t * γ * (1 - η) * (-1 * δ_t + 1 ^ 2 * M_up * δ_t ^ (2 * θ) / (2 * ζ ^ 2))) :
    δNext_t ≤ δ_t * (1 - (1 - η) * α_t * γ / 2) := by
  have hratio : M_up * δ_t ^ (2 * θ - 1) / ζ ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hζ)]
    exact (le_div_iff₀' hM).mp hpow_le |> fun h ↦ by linarith
  have hsplit : δ_t ^ (2 * θ) = δ_t * δ_t ^ (2 * θ - 1) := by
    conv_lhs => rw [show 2 * θ = 1 + (2 * θ - 1) by ring]
    rw [Real.rpow_add hδ_pos, Real.rpow_one]
  rw [one_pow, one_mul, hsplit] at himp
  have h1 : -1 * δ_t + M_up * (δ_t * δ_t ^ (2 * θ - 1)) / (2 * ζ ^ 2) ≤ -(δ_t / 2) := by
    rw [show M_up * (δ_t * δ_t ^ (2 * θ - 1)) / (2 * ζ ^ 2) =
      (δ_t / 2) * (M_up * δ_t ^ (2 * θ - 1) / ζ ^ 2) by ring]; nlinarith
  have h1η : 0 < 1 - η := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ α_t * γ * (1 - η) by positivity)]

private lemma quad_lambda_bracket {δ_t ζ θ M_up : ℝ} (hζ : 0 < ζ) (hM : 0 < M_up)
    (hδ_pos : 0 < δ_t) :
    -(ζ ^ 2 * δ_t ^ (1 - 2 * θ) / M_up) * δ_t +
        (ζ ^ 2 * δ_t ^ (1 - 2 * θ) / M_up) ^ 2 * M_up * δ_t ^ (2 * θ) / (2 * ζ ^ 2) =
      -(ζ ^ 2 / (2 * M_up)) * δ_t ^ (1 - 2 * θ) * δ_t := by
  have hpow_add : δ_t ^ (1 - 2 * θ) * δ_t ^ (2 * θ) = δ_t := by
    rw [← Real.rpow_add hδ_pos, show (1 - 2 * θ) + 2 * θ = 1 by ring, Real.rpow_one]
  have h2 : (ζ ^ 2 * δ_t ^ (1 - 2 * θ) / M_up) ^ 2 * M_up * δ_t ^ (2 * θ) / (2 * ζ ^ 2) =
      (ζ ^ 2 / (2 * M_up)) * δ_t ^ (1 - 2 * θ) * (δ_t ^ (1 - 2 * θ) * δ_t ^ (2 * θ)) := by
    field_simp [hM.ne', hζ.ne']
  rw [h2, hpow_add]; field_simp [hM.ne']; norm_num

/-- Abstract two-phase linear convergence rate for sharpness exponent `θ ∈ (1/2, 1]`. -/
theorem abstract_rate_gt_half {δ δNext α : ℕ → ℝ} {ζ ξ θ M_up γ η αBar : ℝ}
    (hζ : 0 < ζ) (hξ : 0 < ξ) (hM : 0 < M_up) (hγ0 : 0 < γ) (hη1 : η < 1) (hαBar : 0 < αBar)
    (hθ : θ ∈ Set.Ioc (1 / 2 : ℝ) 1) (hδ_nn : ∀ t, 0 ≤ δ t)
    (hδ_step : ∀ t, δ (t + 1) ≤ δNext t) (hδ_anti : Antitone δ)
    (hδ_le_ξ : ∀ t, δ t ≤ ξ) (hα_ge : ∀ t, αBar ≤ α t)
    (himprove : ∀ t, ∀ lam ∈ Set.Icc (0 : ℝ) 1, δNext t - δ t ≤
      α t * γ * (1 - η) * (-lam * δ t + lam ^ 2 * M_up * (δ t) ^ (2 * θ) / (2 * ζ ^ 2))) :
    (∀ t, (ζ ^ 2 / M_up) ^ (1 / (2 * θ - 1)) < δ t →
      δNext t ≤ δ t * (1 - (1 - η) * α t * γ * ζ ^ 2 * ξ ^ (1 - 2 * θ) / (2 * M_up))) ∧
    ∃ t₀ : ℕ, δ t₀ ≤ (ζ ^ 2 / M_up) ^ (1 / (2 * θ - 1)) ∧
      (∀ j < t₀, (ζ ^ 2 / M_up) ^ (1 / (2 * θ - 1)) < δ j) ∧
      ∀ t ≥ t₀, δNext t ≤ δ t * (1 - (1 - η) * α t * γ / 2) := by
  have h2θ : 0 < 2 * θ - 1 := by linarith [hθ.1]
  have h12θ : 1 - 2 * θ < 0 := by linarith [hθ.1]
  have h1η : 0 < 1 - η := by linarith
  set thresh := (ζ ^ 2 / M_up) ^ (1 / (2 * θ - 1))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by positivity) _
  have hthresh_pow : thresh ^ (2 * θ - 1) = ζ ^ 2 / M_up := by
    dsimp only [thresh]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2θ.ne',
      Real.rpow_one]
  have hearly : ∀ t, thresh < δ t → δNext t ≤
      δ t * (1 - (1 - η) * α t * γ * ζ ^ 2 * ξ ^ (1 - 2 * θ) / (2 * M_up)) := fun t hgt ↦ by
    have hδ_pos : 0 < δ t := hthresh_pos.trans hgt
    have hpow_gt : ζ ^ 2 / M_up < (δ t) ^ (2 * θ - 1) := by
      rw [← hthresh_pow]; exact Real.rpow_lt_rpow hthresh_pos.le hgt h2θ
    set lam := ζ ^ 2 * (δ t) ^ (1 - 2 * θ) / M_up; have hlam_pos : 0 < lam := by positivity
    have hlam_lt_one : lam < 1 := by
      have hmul : (δ t) ^ (1 - 2 * θ) * (δ t) ^ (2 * θ - 1) = 1 := by
        rw [← Real.rpow_add hδ_pos, show (1 - 2 * θ) + (2 * θ - 1) = 0 by ring, Real.rpow_zero]
      have h1 : (ζ ^ 2 / M_up) * (δ t) ^ (1 - 2 * θ) < 1 :=
        (mul_lt_mul_of_pos_right hpow_gt (Real.rpow_pos_of_pos hδ_pos _)).trans_eq
          (by rw [mul_comm, hmul])
      linarith [show lam = (ζ ^ 2 / M_up) * (δ t) ^ (1 - 2 * θ) by dsimp only [lam]; ring]
    have himp := himprove t lam ⟨hlam_pos.le, hlam_lt_one.le⟩
    rw [quad_lambda_bracket hζ hM hδ_pos] at himp
    have hξ_le := Real.rpow_le_rpow_of_nonpos hδ_pos (hδ_le_ξ t) h12θ.le
    have hα_pos : 0 < α t := hαBar.trans_le (hα_ge t)
    have hmul := mul_le_mul_of_nonneg_left hξ_le
      (show 0 ≤ α t * γ * (1 - η) * (ζ ^ 2 / (2 * M_up)) * δ t by positivity)
    have hre1 : α t * γ * (1 - η) * (-(ζ ^ 2 / (2 * M_up)) * (δ t) ^ (1 - 2 * θ) * δ t) =
        -(α t * γ * (1 - η) * (ζ ^ 2 / (2 * M_up)) * δ t * (δ t) ^ (1 - 2 * θ)) := by ring
    have hre2 : δ t * (1 - (1 - η) * α t * γ * ζ ^ 2 * ξ ^ (1 - 2 * θ) / (2 * M_up)) =
        δ t - α t * γ * (1 - η) * (ζ ^ 2 / (2 * M_up)) * δ t * ξ ^ (1 - 2 * θ) := by ring
    linarith
  have hρ_pos : 0 < (1 - η) * αBar * γ * ζ ^ 2 * ξ ^ (1 - 2 * θ) / (2 * M_up) := by positivity
  obtain ⟨t₀, ht₀_le, ht₀_min⟩ := exists_first_le_of_linear_above hthresh_pos hρ_pos hδ_nn
    (fun t hgt ↦ by
      have h1 := (hδ_step t).trans (hearly t hgt); have hδ_pos := hthresh_pos.trans hgt
      have hα_le : (1 - η) * αBar * γ * ζ ^ 2 * ξ ^ (1 - 2 * θ) / (2 * M_up) ≤
          (1 - η) * α t * γ * ζ ^ 2 * ξ ^ (1 - 2 * θ) / (2 * M_up) := by gcongr; exact hα_ge t
      nlinarith)
  refine ⟨hearly, t₀, ht₀_le, ht₀_min, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le (hδ_nn t) with hzero | hδ_pos
  · have hstep0 := himprove t 0 ⟨le_rfl, zero_le_one⟩; rw [← hzero] at hstep0 ⊢
    simp only [zero_mul, zero_pow two_ne_zero, Real.zero_rpow (by linarith [hθ.1] : 2 * θ ≠ 0),
      mul_zero, zero_div, add_zero, sub_zero] at hstep0; linarith
  · have hpow_le : (δ t) ^ (2 * θ - 1) ≤ ζ ^ 2 / M_up := by
      rw [← hthresh_pow]; exact Real.rpow_le_rpow hδ_pos.le ((hδ_anti ht).trans ht₀_le) h2θ.le
    exact lin_above_step_of_sharp hζ hM hγ0 hη1 (hαBar.trans_le (hα_ge t)) hδ_pos hpow_le
      (himprove t 1 ⟨zero_le_one, le_rfl⟩)

/-- Abstract global Q-linear convergence rate for sharpness exponent `θ = 1/2`. -/
theorem abstract_rate_eq_half {δ δNext α M_op : ℕ → ℝ} {ζ γ η : ℝ}
    (hζ : 0 < ζ) (hγ0 : 0 < γ) (hη1 : η < 1) (hδ_nn : ∀ t, 0 ≤ δ t)
    (hα_nn : ∀ t, 0 ≤ α t) (hM_nn : ∀ t, 0 ≤ M_op t)
    (himprove : ∀ t, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      δNext t - δ t ≤ α t * γ * (1 - η) * (-lam * δ t + lam ^ 2 * M_op t * δ t / (2 * ζ ^ 2))) :
    (∀ t, δNext t ≤ δ t * (1 - (1 - η) * α t * γ *
      (if ζ ^ 2 ≤ M_op t then ζ ^ 2 / (2 * M_op t) else 1 - M_op t / (2 * ζ ^ 2)))) ∧
    (∀ t, 0 < δ t → δNext t / δ t ≤ 1 - (1 - η) * α t * γ *
      (if ζ ^ 2 ≤ M_op t then ζ ^ 2 / (2 * M_op t) else 1 - M_op t / (2 * ζ ^ 2))) := by
  have hmain : ∀ t, δNext t ≤ δ t * (1 - (1 - η) * α t * γ *
      (if ζ ^ 2 ≤ M_op t then ζ ^ 2 / (2 * M_op t) else 1 - M_op t / (2 * ζ ^ 2))) := fun t ↦ by
    by_cases hle : ζ ^ 2 ≤ M_op t
    · simp only [hle, ↓reduceIte]
      have hM_pos : 0 < M_op t := (sq_pos_of_pos hζ).trans_le hle
      have himp := himprove t (ζ ^ 2 / M_op t) ⟨by positivity, (div_le_one hM_pos).mpr hle⟩
      have halg : -(ζ ^ 2 / M_op t) * δ t + (ζ ^ 2 / M_op t) ^ 2 * M_op t * δ t / (2 * ζ ^ 2) =
          -(δ t * (ζ ^ 2 / (2 * M_op t))) := by field_simp [hM_pos.ne', hζ.ne']; ring
      rw [halg] at himp; linarith
    · simp only [hle, ↓reduceIte]; have himp := himprove t 1 ⟨zero_le_one, le_rfl⟩
      have halg : -(1 : ℝ) * δ t + (1 : ℝ) ^ 2 * M_op t * δ t / (2 * ζ ^ 2) =
          -(δ t * (1 - M_op t / (2 * ζ ^ 2))) := by ring
      rw [halg] at himp; linarith
  refine ⟨hmain, fun t hpos ↦ (div_le_iff₀ hpos).mpr ?_⟩
  have := hmain t; have := hδ_nn t; have := hα_nn t; have := hM_nn t
  have := hγ0; have := hη1; linarith

/-- Abstract two-phase linear-then-sublinear convergence rate for sharpness exponent
`θ ∈ [0, 1/2)`. -/
theorem abstract_rate_lt_half {δ δNext α : ℕ → ℝ} {ζ θ M_up γ η αBar : ℝ}
    (hζ : 0 < ζ) (hM : 0 < M_up) (hγ0 : 0 < γ) (hη1 : η < 1) (hαBar : 0 < αBar)
    (hθ : θ ∈ Set.Ico (0 : ℝ) (1 / 2)) (hδ_nn : ∀ t, 0 ≤ δ t)
    (hδ_step : ∀ t, δ (t + 1) ≤ δNext t) (hδ_anti : Antitone δ) (hα_ge : ∀ t, αBar ≤ α t)
    (himprove : ∀ t, ∀ lam ∈ Set.Icc (0 : ℝ) 1, δNext t - δ t ≤
      α t * γ * (1 - η) * (-lam * δ t + lam ^ 2 * M_up * (δ t) ^ (2 * θ) / (2 * ζ ^ 2))) :
    (∀ t, (ζ ^ 2 / M_up) ^ (1 / (2 * θ - 1)) < δ t →
      δNext t ≤ δ t * (1 - (1 - η) * α t * γ / 2)) ∧
    ∃ t₀ : ℕ, δ t₀ ≤ (ζ ^ 2 / M_up) ^ (1 / (2 * θ - 1)) ∧
      (∀ j < t₀, (ζ ^ 2 / M_up) ^ (1 / (2 * θ - 1)) < δ j) ∧
      (∀ t ≥ t₀, δ t ≤ δ t₀ *
        (1 + (1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * M_up)) *
          (δ t₀) ^ (1 - 2 * θ) * ∑ i ∈ Finset.Ico t₀ t, α i) ^ (-(1 / (1 - 2 * θ)))) ∧
      ∀ t > t₀,
        δ t ≤ ((1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * M_up)) *
          ∑ i ∈ Finset.Ico t₀ t, α i) ^ (-(1 / (1 - 2 * θ))) ∧
        ((1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * M_up)) *
          ∑ i ∈ Finset.Ico t₀ t, α i) ^ (-(1 / (1 - 2 * θ))) ≤
        ((1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * M_up)) *
          ((t - t₀ : ℕ) : ℝ) * αBar) ^ (-(1 / (1 - 2 * θ))) := by
  have h12θ : 0 < 1 - 2 * θ := by linarith [hθ.2]
  have h2θ1 : 2 * θ - 1 < 0 := by linarith [hθ.2]
  have h1η : 0 < 1 - η := by linarith
  set thresh := (ζ ^ 2 / M_up) ^ (1 / (2 * θ - 1))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by positivity) _
  have hthresh_pow : thresh ^ (2 * θ - 1) = ζ ^ 2 / M_up := by
    dsimp only [thresh]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2θ1.ne,
      Real.rpow_one]
  have hthresh_inv : thresh ^ (1 - 2 * θ) = M_up / ζ ^ 2 := by
    dsimp only [thresh]
    rw [← Real.rpow_mul (by positivity),
      show (1 / (2 * θ - 1)) * (1 - 2 * θ) = -1 by field_simp [h2θ1.ne]; ring,
      Real.rpow_neg_one, inv_div]
  have hlin_above : ∀ t, thresh < δ t → δNext t ≤ δ t * (1 - (1 - η) * α t * γ / 2) :=
    fun t hgt ↦ lin_above_step_of_sharp hζ hM hγ0 hη1 (hαBar.trans_le (hα_ge t))
      (hthresh_pos.trans hgt)
      (by rw [← hthresh_pow]; exact Real.rpow_le_rpow_of_nonpos hthresh_pos hgt.le h2θ1.le)
      (himprove t 1 ⟨zero_le_one, le_rfl⟩)
  have hρ_pos : 0 < (1 - η) * αBar * γ / 2 := by positivity
  obtain ⟨t₀, ht₀_le, ht₀_min⟩ := exists_first_le_of_linear_above hthresh_pos hρ_pos hδ_nn
    (fun t hgt ↦ by
      have h1 := (hδ_step t).trans (hlin_above t hgt); have hδ_pos := hthresh_pos.trans hgt
      have hα_le : (1 - η) * αBar * γ / 2 ≤ (1 - η) * α t * γ / 2 := by gcongr; exact hα_ge t
      nlinarith)
  set c := (1 - η) * γ * ζ ^ 2 / (2 * M_up); have hc_pos : 0 < c := by positivity
  have hpow_step : ∀ j ≥ t₀, δ (j + 1) ≤ δ j - c * α j * (δ j) ^ (1 + (1 - 2 * θ)) := fun j hj ↦ by
    rcases eq_or_lt_of_le (hδ_nn j) with hzero | hδ_pos
    · have h0le : δ (j + 1) ≤ 0 := by linarith [hδ_anti (Nat.le_succ j)]
      rw [← hzero, Real.zero_rpow (by linarith)]; linarith
    · set lam := ζ ^ 2 * (δ j) ^ (1 - 2 * θ) / M_up; have hlam_pos : 0 < lam := by positivity
      have hlam_le : lam ≤ 1 := by
        have hpow := Real.rpow_le_rpow hδ_pos.le ((hδ_anti hj).trans ht₀_le) h12θ.le
        rw [hthresh_inv] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ζ ^ 2 / M_up)
        have h1 : (ζ ^ 2 / M_up) * (M_up / ζ ^ 2) = 1 := by field_simp [hM.ne', hζ.ne']
        linarith [show lam = (ζ ^ 2 / M_up) * (δ j) ^ (1 - 2 * θ) by dsimp only [lam]; ring]
      have himp' := (sub_le_sub_right (hδ_step j) _).trans (himprove j lam ⟨hlam_pos.le, hlam_le⟩)
      rw [quad_lambda_bracket hζ hM hδ_pos] at himp'
      have hpow_exp : (δ j) ^ (1 - 2 * θ) * δ j = (δ j) ^ (1 + (1 - 2 * θ)) := by
        rw [mul_comm, Real.rpow_add hδ_pos, Real.rpow_one]
      have heq : α j * γ * (1 - η) * (-(ζ ^ 2 / (2 * M_up)) * (δ j) ^ (1 - 2 * θ) * δ j) =
          -(c * α j * (δ j) ^ (1 + (1 - 2 * θ))) := by rw [← hpow_exp]; dsimp only [c]; ring
      linarith
  have hα_nn : ∀ j ≥ t₀, 0 ≤ α j := fun j _ ↦ hαBar.le.trans (hα_ge j)
  refine ⟨hlin_above, t₀, ht₀_le, ht₀_min, fun t ht ↦ weighted_power_descent_le_anchored h12θ
    hc_pos (fun j _ ↦ hδ_nn j) hα_nn hpow_step ht, fun t ht ↦ ?_⟩
  have hsum_ge : ((t - t₀ : ℕ) : ℝ) * αBar ≤ ∑ i ∈ Finset.Ico t₀ t, α i := by
    calc ((t - t₀ : ℕ) : ℝ) * αBar = ∑ _ ∈ Finset.Ico t₀ t, αBar := by simp [Nat.card_Ico]
      _ ≤ ∑ i ∈ Finset.Ico t₀ t, α i := Finset.sum_le_sum fun i _ ↦ hα_ge i
  have hsub_pos : (0 : ℝ) < ((t - t₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht)
  have hS_pos : 0 < ∑ i ∈ Finset.Ico t₀ t, α i := lt_of_lt_of_le (mul_pos hsub_pos hαBar) hsum_ge
  refine ⟨weighted_power_descent_le_universal h12θ hc_pos (fun j _ ↦ hδ_nn j) hα_nn
      hpow_step ht hS_pos, ?_⟩
  have hbase_le : (1 - 2 * θ) * c * ((t - t₀ : ℕ) : ℝ) * αBar ≤
      (1 - 2 * θ) * c * ∑ i ∈ Finset.Ico t₀ t, α i := by
    rw [mul_assoc ((1 - 2 * θ) * c)]
    exact mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg h12θ.le hc_pos.le)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le
    (neg_nonpos.mpr (one_div_nonneg.mpr h12θ.le))

end WeightedPolyak

end Papers.arxiv_2012_02522
