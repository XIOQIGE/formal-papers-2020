

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Melvyn Tyloo, "Network
   Inference using Sinusoidal Probing", arXiv:2002.00490v2, https://arxiv.org/abs/2002.00490, DOI:
   https://doi.org/10.1016/j.ifacol.2021.06.131. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_00490.LinearProbing

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectrum Range Estimation and Single-Node Agent Count Inference

Formalization of spectrum range estimation and single-node agent-number inference from Sections 2,
4, and 5 of Delabays and Tyloo, *Network Inference using Sinusoidal Probing* (`arXiv:2002.00490v2`):

1. **High-frequency attenuation & localization** (Section 4): `2 |a₀| / ω₀` bound,
   `O(ω₀⁻¹)` decay to `0`, steady-state/transient split, and off-diagonal (`i ≠ j`) `O(ω₀⁻²)`
   steady-state plus `O(ω₀⁻¹ exp (-λ₂ t))` transient decay around `a₀ / (|V| ω₀)`.
2. **Low-frequency consensus & active agent count** (Section 4, Eq. (9)): uniform
   consensus bounds, rescaled limit as `ω₀ → 0⁺`, and `activeAgentCount` transition `0 → |V|`.
3. **Single-node agent-number estimation** (Section 5, Eqs. (10)–(11), Fig. 2):
   `maxSelfProbingResponse`, `estimatedAgentCount`, `estimatedAgentCountAt`, error bounds, `round`
   recovery, constant-shift overshoot (`c < 0`), and divergence to `+∞` for `L.PosDef`.
4. **Unequal-weight `K₃` witness**: `3 ≤ λ₂`, `activeAgentCount`, `round = 3`, and shift overshoot.

## Main declarations

* `Papers.arxiv_2002_00490.abs_probingModeKernel_le`, `abs_probingResponse_le_div`,
  `isBigO_probingResponse_inv`, `tendsto_probingResponse_atTop`, `probingSteadyState`,
  `probingTransient`, `probingSteadyState_eq_of_ne`, `abs_probingSteadyState_le_of_ne`,
  `isBigO_probingSteadyState_inv_sq_of_ne`, `abs_probingTransient_sub_consensus_le`,
  `abs_probingResponse_sub_consensus_offDiag_le`, `abs_probingResponse_sub_consensus_le_sqrt`,
  `abs_probingResponse_sub_consensus_le`, `abs_probingResponse_sub_consensus_self_le`,
  `tendsto_normalized_probingResponse_atZero`, `activeAgentCount`,
  `activeAgentCount_eq_zero_of_lt_omega`, `activeAgentCount_eq_card_of_omega_lt`.
* `Papers.arxiv_2002_00490.maxSelfProbingResponse`, `bddAbove_abs_probingResponse_self`,
  `maxSelfProbingResponse_ge`, `maxSelfProbingResponse_le`, `estimatedAgentCount`,
  `estimatedAgentCountAt`, `estimatedAgentCount_le_card`, `zero_le_card_sub_estimatedAgentCount`,
  `card_sub_estimatedAgentCount_le`, `tendsto_estimatedAgentCount_atZero`,
  `round_estimatedAgentCount_eq_card`, `tendsto_estimatedAgentCountAt_pi_atZero`,
  `card_lt_shiftedEstimatedAgentCount`, `abs_probingResponse_posDef_le`,
  `tendsto_estimatedAgentCount_posDef_atZero`, `spectralGap_ge_of_forall_sum_eq_zero`,
  `three_le_spectralGap_k3Unequal`, `k3Unequal_activeAgentCount_zero`,
  `k3Unequal_activeAgentCount_full`, `k3Unequal_round_estimatedAgentCount_eq`,
  `k3Unequal_shiftedEstimatedAgentCount_gt`.

## Source correspondence

* `ntw_inf.tex` (`arXiv:2002.00490v2`): Sec. 2 (lines 98–100),
  Sec. 4 (lines 171–190, Eq. (9)),
  Sec. 5 (lines 194–224, Eqs. (10)–(11), Fig. 2).
-/

public section

open Filter Asymptotics
open scoped Matrix Topology

namespace Papers.arxiv_2002_00490

/-! ### 1. High-Frequency Attenuation and Off-Diagonal Localization -/

section HighFrequency

variable {V : Type*}

private lemma abs_sum_eigenvector_mul_le [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (s : Finset V) (i j : V) (a₀ : ℝ) (f : V → ℝ) {B : ℝ}
    (hf : ∀ k ∈ s, |f k| ≤ B) :
    |∑ k ∈ s, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
        (hL.eigenvectorUnitary : Matrix V V ℝ) j k * a₀ * f k| ≤
      (∑ k ∈ s, |(hL.eigenvectorUnitary : Matrix V V ℝ) i k *
        (hL.eigenvectorUnitary : Matrix V V ℝ) j k|) * (|a₀| * B) := by
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)).trans_eq
    (Finset.sum_mul ..).symm
  rw [abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf k hk) (abs_nonneg a₀))
    (abs_nonneg _)

private lemma abs_sum_eigenvector_mul_le_one [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (s : Finset V) (i j : V) (a₀ : ℝ) (f : V → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ k ∈ s, |f k| ≤ B) :
    |∑ k ∈ s, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
        (hL.eigenvectorUnitary : Matrix V V ℝ) j k * a₀ * f k| ≤ |a₀| * B := by
  have hsum : (∑ k ∈ s, |(hL.eigenvectorUnitary : Matrix V V ℝ) i k *
        (hL.eigenvectorUnitary : Matrix V V ℝ) j k|) ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg (s := s) fun k ↦ abs_nonneg _).trans
      (sum_abs_eigenvectorUnitary_mul_le_one hL i j)
  exact (abs_sum_eigenvector_mul_le hL s i j a₀ f hf).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum (by positivity))

/-- Cauchy–Schwarz bound on `probingModeKernel lam ω₀ t` for `ω₀ > 0`. -/
theorem abs_probingModeKernel_le (lam : ℝ) {ω₀ : ℝ} (hω₀ : 0 < ω₀) (t : ℝ) :
    |probingModeKernel lam ω₀ t| ≤
      1 / Real.sqrt (lam ^ 2 + ω₀ ^ 2) + ω₀ * Real.exp (-lam * t) / (lam ^ 2 + ω₀ ^ 2) := by
  have hden : 0 < lam ^ 2 + ω₀ ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (lam ^ 2 + ω₀ ^ 2) := Real.sqrt_pos.mpr hden
  have hcs_sq : (lam * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) ^ 2 ≤ lam ^ 2 + ω₀ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (ω₀ * t),
      sq_nonneg (lam * Real.cos (ω₀ * t) + ω₀ * Real.sin (ω₀ * t))]
  have hcs := (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hcs_sq)
  have hnum : |lam * Real.sin (ω₀ * t) + ω₀ * Real.exp (-lam * t) - ω₀ * Real.cos (ω₀ * t)| ≤
      Real.sqrt (lam ^ 2 + ω₀ ^ 2) + ω₀ * Real.exp (-lam * t) := by
    rw [show lam * Real.sin (ω₀ * t) + ω₀ * Real.exp (-lam * t) - ω₀ * Real.cos (ω₀ * t) =
      (lam * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) + ω₀ * Real.exp (-lam * t) by ring]
    exact (abs_add_le _ _).trans
      (by rw [abs_of_pos (mul_pos hω₀ (Real.exp_pos _))]; exact add_le_add hcs le_rfl)
  rw [probingModeKernel_apply, abs_div, abs_of_pos hden]
  refine (div_le_div_of_nonneg_right hnum hden.le).trans_eq ?_
  rw [add_div]; congr 1; rw [div_eq_div_iff hden.ne' hsqrt.ne', one_mul, Real.mul_self_sqrt hden.le]

private lemma abs_probingModeKernel_le_of_le {lam₂ lam ω₀ t : ℝ} (hlam₂ : 0 < lam₂)
    (hle : lam₂ ≤ lam) (hω₀ : 0 < ω₀) (ht : 0 ≤ t) :
    |probingModeKernel lam ω₀ t| ≤ 1 / Real.sqrt (lam₂ ^ 2 + ω₀ ^ 2) + ω₀ / (lam₂ ^ 2 + ω₀ ^ 2) :=
  have hden₂ : 0 < lam₂ ^ 2 + ω₀ ^ 2 := by positivity
  have hden : lam₂ ^ 2 + ω₀ ^ 2 ≤ lam ^ 2 + ω₀ ^ 2 := by nlinarith
  (abs_probingModeKernel_le lam hω₀ t).trans (add_le_add
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hden₂) (Real.sqrt_le_sqrt hden))
    ((div_le_div_of_nonneg_right (mul_le_of_le_one_right hω₀.le (Real.exp_le_one_iff.mpr (by
      nlinarith))) (by positivity)).trans (div_le_div_of_nonneg_left hω₀.le hden₂ hden)))

private lemma abs_probingModeKernel_le_two_div {lam ω₀ t : ℝ} (hlam : 0 ≤ lam) (hω₀ : 0 < ω₀)
    (ht : 0 ≤ t) : |probingModeKernel lam ω₀ t| ≤ 2 / ω₀ := by
  have hden : ω₀ ^ 2 ≤ lam ^ 2 + ω₀ ^ 2 := le_add_of_nonneg_left (sq_nonneg lam)
  have hexp : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := one_div_le_one_div_of_le hω₀ (Real.le_sqrt_of_sq_le hden)
  have h2 : ω₀ * Real.exp (-lam * t) / (lam ^ 2 + ω₀ ^ 2) ≤ 1 / ω₀ :=
    ((div_le_div_of_nonneg_right (mul_le_of_le_one_right hω₀.le hexp) (by positivity)).trans
      (div_le_div_of_nonneg_left hω₀.le (sq_pos_of_ne_zero hω₀.ne') hden)).trans_eq
        (by field_simp [hω₀.ne'])
  exact (abs_probingModeKernel_le lam hω₀ t).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Uniform `O(ω₀⁻¹)` bound on `|probingResponse|` for any PSD Hermitian matrix. -/
theorem abs_probingResponse_le_div [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hpsd : L.PosSemidef) (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i j : V) :
    |probingResponse hpsd.isHermitian a₀ ω₀ i t j| ≤ 2 * |a₀| / ω₀ := by
  rw [probingResponse_apply]
  exact (abs_sum_eigenvector_mul_le_one hpsd.isHermitian Finset.univ i j a₀ _ (by positivity)
    fun k _ ↦ abs_probingModeKernel_le_two_div (hpsd.eigenvalues_nonneg k) hω₀ ht).trans_eq
      (by ring)

/-- For any real Hermitian matrix, probing amplitude decays as `O(ω₀⁻¹)` as `ω₀ → ∞`. -/
theorem isBigO_probingResponse_inv [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ t : ℝ) (i j : V) :
    (fun ω₀ ↦ probingResponse hL a₀ ω₀ i t j) =O[atTop] (fun ω₀ ↦ ω₀⁻¹) := by
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  let C : ℝ := |a₀| * ∑ k : V, |U i k * U j k| * (1 + Real.exp (-hL.eigenvalues k * t))
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω₀ hω₀
  have hkern : ∀ k : V, |probingModeKernel (hL.eigenvalues k) ω₀ t| ≤
      (1 + Real.exp (-hL.eigenvalues k * t)) * ω₀⁻¹ := fun k ↦ by
    have hden : ω₀ ^ 2 ≤ hL.eigenvalues k ^ 2 + ω₀ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have h1 : 1 / Real.sqrt (hL.eigenvalues k ^ 2 + ω₀ ^ 2) ≤ ω₀⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hω₀ (Real.le_sqrt_of_sq_le hden)
    have h2 : ω₀ * Real.exp (-hL.eigenvalues k * t) / (hL.eigenvalues k ^ 2 + ω₀ ^ 2) ≤
        Real.exp (-hL.eigenvalues k * t) * ω₀⁻¹ :=
      (div_le_div_of_nonneg_left (mul_nonneg hω₀.le (Real.exp_pos _).le)
        (sq_pos_of_ne_zero hω₀.ne') hden).trans_eq (by field_simp [hω₀.ne'])
    linarith [abs_probingModeKernel_le (hL.eigenvalues k) hω₀ t]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hω₀), probingResponse_apply]
  calc |∑ k : V, U i k * U j k * a₀ * probingModeKernel (hL.eigenvalues k) ω₀ t|
      ≤ ∑ k : V, |U i k * U j k| * (|a₀| * ((1 + Real.exp (-hL.eigenvalues k * t)) * ω₀⁻¹)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hkern k) (abs_nonneg a₀)) (abs_nonneg _))
    _ = C * ω₀⁻¹ := by
        simp only [C, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- High-frequency probing responses vanish as `ω₀ → ∞`. -/
theorem tendsto_probingResponse_atTop [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ t : ℝ) (i j : V) :
    Tendsto (fun ω₀ ↦ probingResponse hL a₀ ω₀ i t j) atTop (𝓝 0) :=
  (isBigO_probingResponse_inv hL a₀ t i j).trans_tendsto tendsto_inv_atTop_zero

/-- Steady-state oscillatory component of `probingResponse` from the sinusoidal and cosinusoidal
terms across all eigenmodes. -/
noncomputable def probingSteadyState [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) : ℝ :=
  ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k * (hL.eigenvectorUnitary : Matrix V V ℝ)
    j k * a₀ * ((hL.eigenvalues k * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) /
      (hL.eigenvalues k ^ 2 + ω₀ ^ 2))

theorem probingSteadyState_def [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) : probingSteadyState hL a₀ ω₀ i = fun t j ↦
      ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k * (hL.eigenvectorUnitary : Matrix V V ℝ)
        j k * a₀ * ((hL.eigenvalues k * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) /
          (hL.eigenvalues k ^ 2 + ω₀ ^ 2)) := by rfl

@[simp, grind =]
theorem probingSteadyState_apply [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) : probingSteadyState hL a₀ ω₀ i t j =
      ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k * (hL.eigenvectorUnitary : Matrix V V ℝ)
        j k * a₀ * ((hL.eigenvalues k * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) /
          (hL.eigenvalues k ^ 2 + ω₀ ^ 2)) := by rfl

/-- Transient exponential relaxation component of `probingResponse` across all eigenmodes. -/
noncomputable def probingTransient [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) : ℝ :=
  ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k * (hL.eigenvectorUnitary : Matrix V V ℝ)
    j k * a₀ * (ω₀ * Real.exp (-hL.eigenvalues k * t) / (hL.eigenvalues k ^ 2 + ω₀ ^ 2))

theorem probingTransient_def [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) : probingTransient hL a₀ ω₀ i = fun t j ↦
      ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k * (hL.eigenvectorUnitary : Matrix V V ℝ)
        j k * a₀ * (ω₀ * Real.exp (-hL.eigenvalues k * t) / (hL.eigenvalues k ^ 2 + ω₀ ^ 2)) := by
  rfl

@[simp, grind =]
theorem probingTransient_apply [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) : probingTransient hL a₀ ω₀ i t j =
      ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k * (hL.eigenvectorUnitary : Matrix V V ℝ)
        j k * a₀ * (ω₀ * Real.exp (-hL.eigenvalues k * t) / (hL.eigenvalues k ^ 2 + ω₀ ^ 2)) := by
  rfl

/-- Exact decomposition `probingResponse = probingSteadyState + probingTransient`. -/
theorem probingResponse_eq_probingSteadyState_add_probingTransient [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) :
    probingResponse hL a₀ ω₀ i t j =
      probingSteadyState hL a₀ ω₀ i t j + probingTransient hL a₀ ω₀ i t j := by
  rw [probingResponse_apply, probingSteadyState_apply, probingTransient_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [probingModeKernel_apply]; ring

private lemma sum_eigenvectorUnitary_mul_eq_zero_of_ne [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) {i j : V} (hij : i ≠ j) :
    ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
      (hL.eigenvectorUnitary : Matrix V V ℝ) j k = 0 := by
  have hmul : ((hL.eigenvectorUnitary : Matrix V V ℝ) *
      star (hL.eigenvectorUnitary : Matrix V V ℝ)) i j = (1 : Matrix V V ℝ) i j := by
    rw [← Unitary.coe_star, Unitary.coe_mul_star_self]
  simpa [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply, hij] using hmul

/-- Off-diagonal (`i ≠ j`) cancellation of `-cos (ω₀ t) / ω₀` in `probingSteadyState`. -/
theorem probingSteadyState_eq_of_ne [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ : ℝ) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (t : ℝ) {i j : V} (hij : i ≠ j) :
    probingSteadyState hL a₀ ω₀ i t j =
      ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
        (hL.eigenvectorUnitary : Matrix V V ℝ) j k * a₀ *
        ((hL.eigenvalues k * Real.sin (ω₀ * t) +
          hL.eigenvalues k ^ 2 * Real.cos (ω₀ * t) / ω₀) / (hL.eigenvalues k ^ 2 + ω₀ ^ 2)) := by
  have hsub0 : ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
      (hL.eigenvectorUnitary : Matrix V V ℝ) j k * a₀ * (-Real.cos (ω₀ * t) / ω₀) = 0 := by
    rw [show (∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
          (hL.eigenvectorUnitary : Matrix V V ℝ) j k * a₀ * (-Real.cos (ω₀ * t) / ω₀)) =
        (∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
          (hL.eigenvectorUnitary : Matrix V V ℝ) j k) * (a₀ * (-Real.cos (ω₀ * t) / ω₀)) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      sum_eigenvectorUnitary_mul_eq_zero_of_ne hL hij, zero_mul]
  rw [probingSteadyState_apply, ← sub_zero (∑ k : V, _)]; conv_lhs => arg 2; rw [← hsub0]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hden : hL.eigenvalues k ^ 2 + ω₀ ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hω₀)).ne'
  rw [← mul_sub]; congr 1; field_simp [hω₀, hden]; ring

/-- Quantitative `O(ω₀⁻²)` bound on off-diagonal steady-state response (`i ≠ j`, `ω₀ > 0`). -/
theorem abs_probingSteadyState_le_of_ne [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ : ℝ) {ω₀ : ℝ} (hω₀ : 0 < ω₀) (t : ℝ) {i j : V} (hij : i ≠ j) :
    |probingSteadyState hL a₀ ω₀ i t j| ≤
      |a₀| * ((Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun k ↦ |hL.eigenvalues k|) / ω₀ ^ 2 +
        (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun k ↦ |hL.eigenvalues k|) ^ 2 / ω₀ ^ 3) := by
  let μ : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun k ↦ |hL.eigenvalues k|
  have hμ_ge : ∀ k : V, |hL.eigenvalues k| ≤ μ := fun k ↦
    Finset.le_sup' (fun m ↦ |hL.eigenvalues m|) (Finset.mem_univ k)
  have hμ_nn : 0 ≤ μ := (abs_nonneg _).trans (hμ_ge i)
  rw [probingSteadyState_eq_of_ne hL a₀ hω₀.ne' t hij]
  refine abs_sum_eigenvector_mul_le_one hL Finset.univ i j a₀ _ (by positivity) fun k _ ↦ ?_
  have hden : 0 < hL.eigenvalues k ^ 2 + ω₀ ^ 2 := by positivity
  have hsq : hL.eigenvalues k ^ 2 ≤ μ ^ 2 := by
    rw [← sq_abs (hL.eigenvalues k)]
    exact sq_le_sq' (by linarith [abs_nonneg (hL.eigenvalues k)]) (hμ_ge k)
  have hnum : |hL.eigenvalues k * Real.sin (ω₀ * t) +
      hL.eigenvalues k ^ 2 * Real.cos (ω₀ * t) / ω₀| ≤ μ + μ ^ 2 / ω₀ :=
    (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hμ_ge k)) (by
      rw [abs_div, abs_mul, abs_of_pos hω₀, abs_of_nonneg (sq_nonneg _)]
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)).trans hsq) hω₀.le))
  rw [abs_div, abs_of_pos hden]
  exact ((div_le_div_of_nonneg_right hnum hden.le).trans (div_le_div_of_nonneg_left
    (by positivity) (sq_pos_of_ne_zero hω₀.ne') (le_add_of_nonneg_left (sq_nonneg _)))).trans_eq
    (by rw [add_div, div_div, show ω₀ * ω₀ ^ 2 = ω₀ ^ 3 by ring])

/-- For `i ≠ j`, the steady-state probing response decays as `O(ω₀⁻²)` as `ω₀ → ∞`. -/
theorem isBigO_probingSteadyState_inv_sq_of_ne [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ t : ℝ) {i j : V} (hij : i ≠ j) :
    (fun ω₀ ↦ probingSteadyState hL a₀ ω₀ i t j) =O[atTop] (fun ω₀ ↦ (ω₀ ^ 2)⁻¹) := by
  let μ : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun k ↦ |hL.eigenvalues k|
  have hμ_nn : 0 ≤ μ := (abs_nonneg _).trans
    (Finset.le_sup' (fun m ↦ |hL.eigenvalues m|) (Finset.mem_univ i))
  refine IsBigO.of_bound (|a₀| * (μ + μ ^ 2)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω₀ hω₀
  have hω₀_pos : 0 < ω₀ := zero_lt_one.trans_le hω₀
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hω₀_pos.ne'))]
  have hpow3 : μ ^ 2 / ω₀ ^ 3 ≤ μ ^ 2 / ω₀ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_ne_zero hω₀_pos.ne') (by nlinarith)
  have hle1 : |probingSteadyState hL a₀ ω₀ i t j| ≤ |a₀| * (μ / ω₀ ^ 2 + μ ^ 2 / ω₀ ^ 3) :=
    abs_probingSteadyState_le_of_ne hL a₀ hω₀_pos t hij
  exact (hle1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow3)
    (abs_nonneg _))).trans_eq (by ring)

/-- Quantitative `O(ω₀⁻¹ * exp (-λ₂ * t))` decay of the non-consensus transient component. -/
theorem abs_probingTransient_sub_consensus_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i j : V) :
    |probingTransient N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
        a₀ / ((Fintype.card V : ℝ) * ω₀)| ≤
      |a₀| * (Real.exp (-spectralGap N hcard * t) / ω₀) := by
  let hL := N.isHermitian_laplacianMatrix; let U : Matrix V V ℝ := hL.eigenvectorUnitary
  let S := Finset.univ.filter fun k : V ↦ hL.eigenvalues k ≠ 0
  have hsplit : probingTransient hL a₀ ω₀ i t j = (∑ k ∈ Finset.univ.filter (fun k ↦
      hL.eigenvalues k = 0), U i k * U j k * a₀ * (ω₀ * Real.exp (-hL.eigenvalues k * t) /
        (hL.eigenvalues k ^ 2 + ω₀ ^ 2))) + ∑ k ∈ S, U i k * U j k * a₀ *
      (ω₀ * Real.exp (-hL.eigenvalues k * t) / (hL.eigenvalues k ^ 2 + ω₀ ^ 2)) := by
    rw [probingTransient_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k ↦ hL.eigenvalues k = 0)]
  have hzero : (∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k = 0), U i k * U j k * a₀ *
        (ω₀ * Real.exp (-hL.eigenvalues k * t) / (hL.eigenvalues k ^ 2 + ω₀ ^ 2))) =
      a₀ / ((Fintype.card V : ℝ) * ω₀) := by
    rw [show (∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k = 0), U i k * U j k * a₀ *
          (ω₀ * Real.exp (-hL.eigenvalues k * t) / (hL.eigenvalues k ^ 2 + ω₀ ^ 2))) =
        (∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k = 0), U i k * U j k) * (a₀ / ω₀) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [(Finset.mem_filter.mp hk).2]
        simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add]; field_simp [hω₀.ne'],
      sum_filter_eigenvalues_zero_eigenvectorUnitary_mul hconn i j]; ring
  rw [hsplit, hzero, add_sub_cancel_left]
  refine abs_sum_eigenvector_mul_le_one hL S i j a₀ _ (by positivity) fun k hk ↦ ?_
  have hgap := spectralGap_le_eigenvalue_of_ne_zero hconn hcard (Finset.mem_filter.mp hk).2
  have hden : 0 < hL.eigenvalues k ^ 2 + ω₀ ^ 2 := by positivity
  have hexp : Real.exp (-hL.eigenvalues k * t) ≤ Real.exp (-spectralGap N hcard * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_div, abs_of_pos hden, abs_of_pos (mul_pos hω₀ (Real.exp_pos _))]
  exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hω₀.le) hden.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hω₀.le (Real.exp_pos _).le)
      (sq_pos_of_ne_zero hω₀.ne') (le_add_of_nonneg_left (sq_nonneg _)))).trans_eq
    (by field_simp [hω₀.ne'])

/-- Off-diagonal (`i ≠ j`) high-frequency estimate on a connected network around `a₀ / (|V| ω₀)`. -/
theorem abs_probingResponse_sub_consensus_offDiag_le [Fintype V] [DecidableEq V] [Nonempty V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) {i j : V} (hij : i ≠ j) :
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
        a₀ / ((Fintype.card V : ℝ) * ω₀)| ≤
      |a₀| * (maxLaplacianEigenvalue N / ω₀ ^ 2 + maxLaplacianEigenvalue N ^ 2 / ω₀ ^ 3 +
        Real.exp (-spectralGap N hcard * t) / ω₀) := by
  let hL := N.isHermitian_laplacianMatrix
  have hsup_le : (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun k ↦ |hL.eigenvalues k|) ≤
      maxLaplacianEigenvalue N := Finset.sup'_le _ _ fun k _ ↦ by
    rw [abs_of_nonneg (eigenvalues_laplacianMatrix_nonneg N k)]
    exact eigenvalues_le_maxLaplacianEigenvalue N k
  have hsup_nn : 0 ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun k ↦ |hL.eigenvalues k| :=
    (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |hL.eigenvalues m|) (Finset.mem_univ i))
  have hss : |probingSteadyState hL a₀ ω₀ i t j| ≤
      |a₀| * (maxLaplacianEigenvalue N / ω₀ ^ 2 + maxLaplacianEigenvalue N ^ 2 / ω₀ ^ 3) :=
    (abs_probingSteadyState_le_of_ne hL a₀ hω₀ t hij).trans (by gcongr)
  rw [probingResponse_eq_probingSteadyState_add_probingTransient,
    show probingSteadyState hL a₀ ω₀ i t j + probingTransient hL a₀ ω₀ i t j -
      a₀ / ((Fintype.card V : ℝ) * ω₀) = probingSteadyState hL a₀ ω₀ i t j +
        (probingTransient hL a₀ ω₀ i t j - a₀ / ((Fintype.card V : ℝ) * ω₀)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hss
    (abs_probingTransient_sub_consensus_le hconn hcard a₀ hω₀ ht i j))).trans_eq (by ring)

end HighFrequency

/-! ### 2. Low-Frequency Consensus and Active Agent Count -/

section ConsensusAndActiveCount

variable {V : Type*}

private lemma sum_abs_eigenvectorUnitary_mul_filter_ne_zero_self [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (i : V) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ N.isHermitian_laplacianMatrix.eigenvalues k ≠ 0),
      |(N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) i k *
        (N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) i k| =
      1 - (Fintype.card V : ℝ)⁻¹ := by
  let hL := N.isHermitian_laplacianMatrix; let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hrow : ∑ k : V, U i k * U i k = 1 := by
    have hus : (U * star U) i i = 1 := by
      dsimp only [U]; rw [← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_apply_eq]
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial] using hus
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k ↦ hL.eigenvalues k = 0) (f := fun k ↦ U i k * U i k)
  rw [sum_filter_eigenvalues_zero_eigenvectorUnitary_mul hconn i i, hrow] at hsplit
  have habs : ∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k ≠ 0), |U i k * U i k| =
      ∑ k ∈ Finset.univ.filter (fun k ↦ ¬hL.eigenvalues k = 0), U i k * U i k :=
    Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (mul_self_nonneg _)
  linarith

private lemma abs_probingResponse_sub_consensus_sum_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i j : V) :
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
        (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t))| ≤
      (∑ k ∈ Finset.univ.filter (fun k ↦ N.isHermitian_laplacianMatrix.eigenvalues k ≠ 0),
        |(N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) i k *
          (N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) j k|) *
        (|a₀| * (1 / Real.sqrt (spectralGap N hcard ^ 2 + ω₀ ^ 2) +
          ω₀ / (spectralGap N hcard ^ 2 + ω₀ ^ 2))) := by
  let hL := N.isHermitian_laplacianMatrix
  rw [probingResponse_eq_consensus_add_nonzero hconn a₀ hω₀.ne' i t j, add_sub_cancel_left]
  exact abs_sum_eigenvector_mul_le hL (Finset.univ.filter fun k : V ↦ hL.eigenvalues k ≠ 0) i j a₀
    _ fun k hk ↦ abs_probingModeKernel_le_of_le (spectralGap_pos hconn hcard)
      (spectralGap_le_eigenvalue_of_ne_zero hconn hcard (Finset.mem_filter.mp hk).2) hω₀ ht

/-- Sharper `√(λ₂² + ω₀²)` low-frequency consensus bound on a connected resistor network. -/
theorem abs_probingResponse_sub_consensus_le_sqrt [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i j : V) :
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
        (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t))| ≤
      |a₀| * (1 / Real.sqrt (spectralGap N hcard ^ 2 + ω₀ ^ 2) +
        ω₀ / (spectralGap N hcard ^ 2 + ω₀ ^ 2)) := by
  let hL := N.isHermitian_laplacianMatrix
  have hsum_le : (∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k ≠ 0),
        |(hL.eigenvectorUnitary : Matrix V V ℝ) i k *
          (hL.eigenvectorUnitary : Matrix V V ℝ) j k|) ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg _).trans
      (sum_abs_eigenvectorUnitary_mul_le_one hL i j)
  have hgap_pos := spectralGap_pos hconn hcard
  exact (abs_probingResponse_sub_consensus_sum_le hconn hcard a₀ hω₀ ht i j).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum_le (by positivity))

private lemma inv_sqrt_add_div_le (lam₂ ω₀ : ℝ) (hlam₂ : 0 < lam₂) (hω₀ : 0 ≤ ω₀) :
    1 / Real.sqrt (lam₂ ^ 2 + ω₀ ^ 2) + ω₀ / (lam₂ ^ 2 + ω₀ ^ 2) ≤ 1 / lam₂ + ω₀ / lam₂ ^ 2 :=
  have hden : lam₂ ^ 2 ≤ lam₂ ^ 2 + ω₀ ^ 2 := le_add_of_nonneg_right (sq_nonneg ω₀)
  add_le_add (one_div_le_one_div_of_le hlam₂ (Real.le_sqrt_of_sq_le hden))
    (div_le_div_of_nonneg_left hω₀ (sq_pos_of_ne_zero hlam₂.ne') hden)

/-- Low-frequency consensus deviation bound on a connected resistor network in terms of `λ₂`. -/
theorem abs_probingResponse_sub_consensus_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i j : V) :
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
        (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t))| ≤
      |a₀| * (1 / spectralGap N hcard + ω₀ / spectralGap N hcard ^ 2) :=
  (abs_probingResponse_sub_consensus_le_sqrt hconn hcard a₀ hω₀ ht i j).trans
    (mul_le_mul_of_nonneg_left
      (inv_sqrt_add_div_le _ _ (spectralGap_pos hconn hcard) hω₀.le) (abs_nonneg a₀))

/-- Sharpened diagonal (`i = j`) low-frequency consensus bound with factor `1 - |V|⁻¹`. -/
theorem abs_probingResponse_sub_consensus_self_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i : V) :
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i -
        (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t))| ≤
      |a₀| * (1 - (Fintype.card V : ℝ)⁻¹) *
        (1 / spectralGap N hcard + ω₀ / spectralGap N hcard ^ 2) := by
  have hsum := abs_probingResponse_sub_consensus_sum_le hconn hcard a₀ hω₀ ht i i
  rw [sum_abs_eigenvectorUnitary_mul_filter_ne_zero_self hconn i] at hsum
  have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hfac : 0 ≤ 1 - (Fintype.card V : ℝ)⁻¹ := by linarith [inv_le_one_of_one_le₀ h1]
  exact (hsum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inv_sqrt_add_div_le _ _ (spectralGap_pos hconn hcard) hω₀.le) (abs_nonneg a₀))
    hfac)).trans_eq (by ring)

/-- Rescaled low-frequency consensus convergence: at `t = θ / ω₀` (`θ ≥ 0`),
`(|V| * ω₀ / a₀) * x_j^i(θ / ω₀) → 1 - cos θ` as `ω₀ → 0⁺`. -/
theorem tendsto_normalized_probingResponse_atZero [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ : ℝ} (ha₀ : a₀ ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) (i j : V) :
    Tendsto (fun ω₀ ↦ ((Fintype.card V : ℝ) * ω₀ / a₀) *
        probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i (θ / ω₀) j)
      (𝓝[>] 0) (𝓝 (1 - Real.cos θ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  let lam₂ : ℝ := spectralGap N hcard; let n : ℝ := (Fintype.card V : ℝ)
  have hzero : Tendsto (fun ω₀ : ℝ ↦ n * ω₀ * (1 / lam₂ + ω₀ / lam₂ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [mul_zero, zero_mul] using (Continuous.tendsto (by fun_prop : Continuous fun
      ω₀ : ℝ ↦ n * ω₀ * (1 / lam₂ + ω₀ / lam₂ ^ 2)) 0).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero)
  filter_upwards [self_mem_nhdsWithin] with ω₀ (hω₀ : 0 < ω₀)
  have hcon := abs_probingResponse_sub_consensus_le hconn hcard a₀ hω₀ (div_nonneg hθ hω₀.le) i j
  have harg : ω₀ * (θ / ω₀) = θ := mul_div_cancel₀ θ hω₀.ne'
  have hrew : (n * ω₀ / a₀) * probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i (θ / ω₀) j -
      (1 - Real.cos θ) = (n * ω₀ / a₀) * (probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i
        (θ / ω₀) j - (a₀ / (n * ω₀)) * (1 - Real.cos (ω₀ * (θ / ω₀)))) := by
    rw [harg]; dsimp only [n]; field_simp [ha₀, hn_pos.ne', hω₀.ne']
  rw [Real.norm_eq_abs, hrew, abs_mul, abs_div, abs_of_pos (mul_pos hn_pos hω₀)]
  refine (mul_le_mul_of_nonneg_left hcon (div_nonneg (mul_nonneg hn_pos.le hω₀.le)
    (abs_nonneg a₀))).trans_eq ?_
  dsimp only [n, lam₂]; field_simp [abs_ne_zero.mpr ha₀]

/-- Number of agents whose probing response magnitude is at least `θ` at time `t`. -/
noncomputable def activeAgentCount [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ θ : ℝ) (i : V) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j : V ↦
    θ ≤ |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j|).card

theorem activeAgentCount_def [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ θ : ℝ) : activeAgentCount N a₀ ω₀ θ =
      fun i t ↦ (Finset.univ.filter fun j : V ↦
        θ ≤ |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j|).card := by rfl

@[simp, grind =]
theorem activeAgentCount_apply [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ θ : ℝ) (i : V) (t : ℝ) :
    activeAgentCount N a₀ ω₀ θ i t = (Finset.univ.filter fun j : V ↦
      θ ≤ |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j|).card := by rfl

/-- High-frequency attenuation keeps `activeAgentCount = 0` when `2 |a₀| / θ < ω₀` (`θ > 0`). -/
theorem activeAgentCount_eq_zero_of_lt_omega [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ : ℝ) {ω₀ θ t : ℝ} (hθ : 0 < θ)
    (hω₀ : 2 * |a₀| / θ < ω₀) (ht : 0 ≤ t) (i : V) :
    activeAgentCount N a₀ ω₀ θ i t = 0 := by
  have hω₀_pos : 0 < ω₀ := lt_of_le_of_lt (div_nonneg (by positivity) hθ.le) hω₀
  have hlt : 2 * |a₀| / ω₀ < θ := (div_lt_iff₀ hω₀_pos).mpr (by linarith [(div_lt_iff₀ hθ).mp hω₀])
  rw [activeAgentCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _; push Not
  exact (abs_probingResponse_le_div N.posSemidef_laplacianMatrix a₀ hω₀_pos ht i j).trans_lt hlt

/-- Low-frequency synchronization yields `activeAgentCount = |V|` at `t = π / ω₀`. -/
theorem activeAgentCount_eq_card_of_omega_lt [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ θ : ℝ} (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀)
    (hlow : θ ≤ 2 * a₀ / ((Fintype.card V : ℝ) * ω₀) -
      a₀ * (1 / spectralGap N hcard + ω₀ / spectralGap N hcard ^ 2)) (i : V) :
    activeAgentCount N a₀ ω₀ θ i (Real.pi / ω₀) = Fintype.card V := by
  suffices hfilt : Finset.univ.filter (fun j : V ↦
      θ ≤ |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i (Real.pi / ω₀) j|) =
      Finset.univ by rw [activeAgentCount_apply, hfilt, Finset.card_univ]
  rw [Finset.filter_eq_self]; intro j _
  have hcon := abs_probingResponse_sub_consensus_le hconn hcard a₀ hω₀
    (div_nonneg Real.pi_pos.le hω₀.le) i j
  rw [mul_div_cancel₀ Real.pi hω₀.ne', Real.cos_pi, abs_of_pos ha₀,
    show (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - (-1 : ℝ)) =
      2 * a₀ / ((Fintype.card V : ℝ) * ω₀) by ring] at hcon
  exact hlow.trans (le_trans (by linarith [(abs_le.mp hcon).1]) (le_abs_self _))

end ConsensusAndActiveCount

/-! ### 3. Single-Node Number-of-Agents Estimation -/

section AgentCountInference

variable {V : Type*}

/-- Peak magnitude `x_i^{max} = sup_{t ≥ 0} |x_i^i(t)|` of the single-node self-probing response. -/
noncomputable def maxSelfProbingResponse [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i : V) : ℝ :=
  sSup ((fun t ↦ |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i|) '' Set.Ici 0)

theorem maxSelfProbingResponse_def [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i : V) : maxSelfProbingResponse N a₀
      ω₀ i = sSup ((fun t ↦ |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i|) ''
        Set.Ici 0) := by rfl

/-- Boundedness above of `{|x_i^i(t)| : t ≥ 0}` for any resistor network and `ω₀ > 0`. -/
theorem bddAbove_abs_probingResponse_self [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ : ℝ) {ω₀ : ℝ} (hω₀ : 0 < ω₀) (i : V) :
    BddAbove ((fun t ↦ |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i|) ''
      Set.Ici 0) := ⟨2 * |a₀| / ω₀, fun _ ⟨_, ht, hEq⟩ ↦
        hEq ▸ abs_probingResponse_le_div N.posSemidef_laplacianMatrix a₀ hω₀ ht i i⟩

private lemma probingResponse_pi_div_self_ge [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    {a₀ ω₀ : ℝ} (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀) (i : V) :
    2 * a₀ / ((Fintype.card V : ℝ) * ω₀) ≤
      probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i (Real.pi / ω₀) i := by
  let hL := N.isHermitian_laplacianMatrix
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have harg : ω₀ * (Real.pi / ω₀) = Real.pi := mul_div_cancel₀ Real.pi hω₀.ne'
  rw [probingResponse_eq_consensus_add_nonzero hconn a₀ hω₀.ne' i (Real.pi / ω₀) i, harg,
    Real.cos_pi, show (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - (-1 : ℝ)) =
      2 * a₀ / ((Fintype.card V : ℝ) * ω₀) by ring]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ ?_)
  have hkern : 0 ≤ probingModeKernel (hL.eigenvalues k) ω₀ (Real.pi / ω₀) := by
    rw [probingModeKernel_apply, harg, Real.sin_pi, Real.cos_pi, mul_zero, zero_add]
    exact div_nonneg (by nlinarith [Real.exp_pos (-hL.eigenvalues k * (Real.pi / ω₀))])
      (by positivity)
  exact mul_nonneg (mul_nonneg (mul_self_nonneg (U i k)) ha₀.le) hkern

/-- Lower bound on `maxSelfProbingResponse` from `t = π / ω₀` on a connected resistor network. -/
theorem maxSelfProbingResponse_ge [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    {a₀ ω₀ : ℝ} (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀) (i : V) :
    2 * a₀ / ((Fintype.card V : ℝ) * ω₀) ≤ maxSelfProbingResponse N a₀ ω₀ i :=
  (probingResponse_pi_div_self_ge hconn ha₀ hω₀ i).trans ((le_abs_self _).trans <|
    le_csSup (bddAbove_abs_probingResponse_self N a₀ hω₀ i)
      ⟨Real.pi / ω₀, div_nonneg Real.pi_pos.le hω₀.le, rfl⟩)

private lemma consensus_mem_Icc {n a₀ ω₀ : ℝ} (hn : 0 < n) (ha₀ : 0 ≤ a₀) (hω₀ : 0 < ω₀)
    (t : ℝ) : 0 ≤ (a₀ / (n * ω₀)) * (1 - Real.cos (ω₀ * t)) ∧
      (a₀ / (n * ω₀)) * (1 - Real.cos (ω₀ * t)) ≤ 2 * a₀ / (n * ω₀) :=
  have hcoef : 0 ≤ a₀ / (n * ω₀) := div_nonneg ha₀ (mul_pos hn hω₀).le
  have h1m_le : 1 - Real.cos (ω₀ * t) ≤ 2 := by linarith [Real.neg_one_le_cos (ω₀ * t)]
  ⟨mul_nonneg hcoef (by linarith [Real.cos_le_one (ω₀ * t)]),
    (mul_le_mul_of_nonneg_left h1m_le hcoef).trans_eq (by ring)⟩

/-- Upper bound on `maxSelfProbingResponse` on a connected resistor network with `2 ≤ |V|`. -/
theorem maxSelfProbingResponse_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ : ℝ} (ha₀ : 0 ≤ a₀) (hω₀ : 0 < ω₀) (i : V) :
    maxSelfProbingResponse N a₀ ω₀ i ≤
      2 * a₀ / ((Fintype.card V : ℝ) * ω₀) +
        a₀ * (1 - (Fintype.card V : ℝ)⁻¹) *
          (1 / spectralGap N hcard + ω₀ / spectralGap N hcard ^ 2) := by
  have : Nonempty V := hconn.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine csSup_le ⟨|probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i 0 i|, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; dsimp only
  have hself := abs_probingResponse_sub_consensus_self_le hconn hcard a₀ hω₀ ht i
  rw [abs_of_nonneg ha₀] at hself
  have ⟨hcons_nn, hcons_le⟩ := consensus_mem_Icc hn_pos ha₀ hω₀ t
  rw [show probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i =
      (probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i -
        (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t))) +
      (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hself
    ((abs_of_nonneg hcons_nn).trans_le hcons_le))).trans_eq (by ring)

/-- Single-node peak-response agent-count estimator `(2 a₀) / (maxSelfProbingResponse * ω₀)`. -/
noncomputable def estimatedAgentCount [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i : V) : ℝ :=
  (2 * a₀) / (maxSelfProbingResponse N a₀ ω₀ i * ω₀)

theorem estimatedAgentCount_def [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) :
    estimatedAgentCount N a₀ ω₀ = fun i ↦ (2 * a₀) / (maxSelfProbingResponse N a₀ ω₀ i * ω₀) := by
  rfl

@[simp, grind =]
theorem estimatedAgentCount_apply [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i : V) :
    estimatedAgentCount N a₀ ω₀ i = (2 * a₀) / (maxSelfProbingResponse N a₀ ω₀ i * ω₀) := by rfl

/-- Single-time-step agent-count estimator `(a₀ (1 - cos (ω₀ t))) / (x_i^i(t) ω₀)`. -/
noncomputable def estimatedAgentCountAt [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) : ℝ :=
  (a₀ * (1 - Real.cos (ω₀ * t))) / (probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i * ω₀)

theorem estimatedAgentCountAt_def [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) : estimatedAgentCountAt N a₀ ω₀ =
      fun i t ↦ (a₀ * (1 - Real.cos (ω₀ * t))) /
        (probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i * ω₀) := by rfl

@[simp, grind =]
theorem estimatedAgentCountAt_apply [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) :
    estimatedAgentCountAt N a₀ ω₀ i t = (a₀ * (1 - Real.cos (ω₀ * t))) /
      (probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i * ω₀) := by rfl

private lemma est_le_card_of_ge {n a₀ ω₀ x : ℝ} (hn : 0 < n) (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀)
    (hx : 2 * a₀ / (n * ω₀) ≤ x) : (2 * a₀) / (x * ω₀) ≤ n := by
  have hx_pos : 0 < x := (by positivity : (0 : ℝ) < 2 * a₀ / (n * ω₀)).trans_le hx
  rw [div_le_iff₀ (mul_pos hx_pos hω₀)]; linarith [(div_le_iff₀ (mul_pos hn hω₀)).mp hx]

private lemma card_sub_est_le_of_bounds {n lam₂ a₀ ω₀ x : ℝ} (hn : 0 < n) (hlam₂ : 0 < lam₂)
    (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀) (hlow : 2 * a₀ / (n * ω₀) ≤ x)
    (hup : x ≤ 2 * a₀ / (n * ω₀) + a₀ * (1 - n⁻¹) * (1 / lam₂ + ω₀ / lam₂ ^ 2)) :
    n - (2 * a₀) / (x * ω₀) ≤ n * (((n - 1) * ω₀ / (2 * lam₂)) * (1 + ω₀ / lam₂)) := by
  let L : ℝ := 2 * a₀ / (n * ω₀); let E : ℝ := a₀ * (1 - n⁻¹) * (1 / lam₂ + ω₀ / lam₂ ^ 2)
  have hL_pos : 0 < L := by positivity
  have hx_pos : 0 < x := hL_pos.trans_le hlow
  rw [show n - (2 * a₀) / (x * ω₀) = n * (x - L) / x by
    dsimp only [L]; field_simp [hn.ne', hω₀.ne', hx_pos.ne']]
  have hnum : n * (x - L) ≤ n * E := mul_le_mul_of_nonneg_left (by linarith) hn.le
  have hEnn : 0 ≤ n * E := mul_nonneg hn.le (by linarith)
  refine ((div_le_div_of_nonneg_right hnum hx_pos.le).trans
    (div_le_div_of_nonneg_left hEnn hL_pos hlow)).trans_eq ?_
  dsimp only [L, E]; field_simp [hn.ne', hlam₂.ne', ha₀.ne', hω₀.ne']

private lemma tendsto_squeeze_card_atZero (n lam₂ : ℝ) (f : ℝ → ℝ)
    (hlow : ∀ᶠ ω₀ in 𝓝[>] 0, n - n * (((n - 1) * ω₀ / (2 * lam₂)) * (1 + ω₀ / lam₂)) ≤ f ω₀)
    (hup : ∀ᶠ ω₀ in 𝓝[>] 0, f ω₀ ≤ n) : Tendsto f (𝓝[>] 0) (𝓝 n) :=
  have hc : Tendsto (fun ω₀ ↦ n - n * (((n - 1) * ω₀ / (2 * lam₂)) * (1 + ω₀ / lam₂))) (𝓝 0)
      (𝓝 (n - n * (((n - 1) * 0 / (2 * lam₂)) * (1 + 0 / lam₂)))) :=
    Continuous.tendsto (by fun_prop) 0
  have hlow_t : Tendsto (fun ω₀ ↦ n - n * (((n - 1) * ω₀ / (2 * lam₂)) * (1 + ω₀ / lam₂)))
      (𝓝[>] 0) (𝓝 n) := by
    simpa only [mul_zero, zero_div, add_zero, mul_one, sub_zero] using
      hc.mono_left nhdsWithin_le_nhds
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds hlow hup

/-- On a connected network with `a₀ > 0` and `ω₀ > 0`, `estimatedAgentCount ≤ |V|`. -/
theorem estimatedAgentCount_le_card [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    {a₀ ω₀ : ℝ} (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀) (i : V) :
    estimatedAgentCount N a₀ ω₀ i ≤ (Fintype.card V : ℝ) :=
  have : Nonempty V := hconn.nonempty
  est_le_card_of_ge (Nat.cast_pos.mpr Fintype.card_pos) ha₀ hω₀
    (maxSelfProbingResponse_ge hconn ha₀ hω₀ i)

/-- Nonnegativity of the agent-count estimation deficit `|V| - estimatedAgentCount N a₀ ω₀ i`. -/
theorem zero_le_card_sub_estimatedAgentCount [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    {a₀ ω₀ : ℝ} (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀) (i : V) :
    0 ≤ (Fintype.card V : ℝ) - estimatedAgentCount N a₀ ω₀ i :=
  sub_nonneg.mpr (estimatedAgentCount_le_card hconn ha₀ hω₀ i)

/-- Explicit spectral-gap error bound on `|V| - estimatedAgentCount N a₀ ω₀ i`. -/
theorem card_sub_estimatedAgentCount_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ : ℝ} (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀) (i : V) :
    (Fintype.card V : ℝ) - estimatedAgentCount N a₀ ω₀ i ≤
      (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) - 1) * ω₀ / (2 * spectralGap N hcard) *
        (1 + ω₀ / spectralGap N hcard)) :=
  card_sub_est_le_of_bounds (by exact_mod_cast (by omega : 0 < Fintype.card V))
    (spectralGap_pos hconn hcard) ha₀ hω₀ (maxSelfProbingResponse_ge hconn ha₀ hω₀ i)
    (maxSelfProbingResponse_le hconn hcard ha₀.le hω₀ i)

/-- `estimatedAgentCount N a₀ ω₀ i` converges to `Fintype.card V` as `ω₀ → 0⁺`. -/
theorem tendsto_estimatedAgentCount_atZero [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (i : V) :
    Tendsto (fun ω₀ ↦ estimatedAgentCount N a₀ ω₀ i) (𝓝[>] 0) (𝓝 (Fintype.card V : ℝ)) :=
  tendsto_squeeze_card_atZero (Fintype.card V : ℝ) (spectralGap N hcard) _
    (by filter_upwards [self_mem_nhdsWithin] with ω₀ (hω₀ : 0 < ω₀)
        linarith [card_sub_estimatedAgentCount_le hconn hcard ha₀ hω₀ i])
    (by filter_upwards [self_mem_nhdsWithin] with ω₀ (hω₀ : 0 < ω₀)
        exact estimatedAgentCount_le_card hconn ha₀ hω₀ i)

/-- Exact integer recovery: rounding `estimatedAgentCount` yields `|V|`. -/
theorem round_estimatedAgentCount_eq_card [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ : ℝ} (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀)
    (hupper : ω₀ ≤ spectralGap N hcard /
      (2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) (i : V) :
    round (estimatedAgentCount N a₀ ω₀ i) = (Fintype.card V : ℤ) := by
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  let n : ℝ := (Fintype.card V : ℝ); let lam₂ : ℝ := spectralGap N hcard
  have hlam₂ : 0 < lam₂ := spectralGap_pos hconn hcard
  have hn1 : 0 < n - 1 := by linarith
  have hdenom : 0 < 2 * n * (n - 1) := by positivity
  have hfactor : 1 + ω₀ / lam₂ ≤ 2 := by
    have := (div_le_one hlam₂).mpr (hupper.trans (div_le_self hlam₂.le (by nlinarith))); linarith
  have hmul_le : n * ((n - 1) * ω₀ / lam₂) ≤ 1 / 2 := by
    have hmul : 2 * n * (n - 1) * ω₀ ≤ lam₂ := by
      have h := (le_div_iff₀ hdenom).mp hupper; dsimp only [n, lam₂] at h ⊢; linarith
    have hdiv := (div_le_one hlam₂).mpr hmul
    linarith [show n * ((n - 1) * ω₀ / lam₂) = (2 * n * (n - 1) * ω₀ / lam₂) / 2 by ring]
  have hgap_err : n * (((n - 1) * ω₀ / (2 * lam₂)) * (1 + ω₀ / lam₂)) ≤ 1 / 2 := by
    rw [← mul_assoc]; exact ((mul_le_mul_of_nonneg_left hfactor
      (by positivity : 0 ≤ n * ((n - 1) * ω₀ / (2 * lam₂)))).trans_eq (by ring)).trans hmul_le
  have herr := (card_sub_estimatedAgentCount_le hconn hcard ha₀ hω₀ i).trans hgap_err
  have hle := estimatedAgentCount_le_card hconn ha₀ hω₀ i
  rw [round_eq_iff]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Convergence of `estimatedAgentCountAt` at `t = π / ω₀` to `Fintype.card V` as `ω₀ → 0⁺`. -/
theorem tendsto_estimatedAgentCountAt_pi_atZero [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (i : V) :
    Tendsto (fun ω₀ ↦ estimatedAgentCountAt N a₀ ω₀ i (Real.pi / ω₀))
      (𝓝[>] 0) (𝓝 (Fintype.card V : ℝ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  let n : ℝ := (Fintype.card V : ℝ); let lam₂ : ℝ := spectralGap N hcard
  refine tendsto_squeeze_card_atZero n lam₂ _ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ω₀ (hω₀ : 0 < ω₀)
    have harg : ω₀ * (Real.pi / ω₀) = Real.pi := mul_div_cancel₀ Real.pi hω₀.ne'
    have hself := abs_probingResponse_sub_consensus_self_le hconn hcard a₀ hω₀
      (div_nonneg Real.pi_pos.le hω₀.le) i
    rw [harg, Real.cos_pi, abs_of_pos ha₀,
      show (a₀ / (n * ω₀)) * (1 - (-1 : ℝ)) = 2 * a₀ / (n * ω₀) by ring] at hself
    rw [estimatedAgentCountAt_apply, harg, Real.cos_pi, show a₀ * (1 - (-1 : ℝ)) = 2 * a₀ by ring]
    linarith [card_sub_est_le_of_bounds hn_pos (spectralGap_pos hconn hcard) ha₀ hω₀
      (probingResponse_pi_div_self_ge hconn ha₀ hω₀ i) (by linarith [(abs_le.mp hself).2])]
  · filter_upwards [self_mem_nhdsWithin] with ω₀ (hω₀ : 0 < ω₀)
    rw [estimatedAgentCountAt_apply, mul_div_cancel₀ Real.pi hω₀.ne', Real.cos_pi,
      show a₀ * (1 - (-1 : ℝ)) = 2 * a₀ by ring]
    exact est_le_card_of_ge hn_pos ha₀ hω₀ (probingResponse_pi_div_self_ge hconn ha₀ hω₀ i)

/-- Constant-shift overshoot: a negative shift `c < 0` with `E < -c ≤ a₀ / (|V| ω₀)` causes the
shifted single-node estimator to strictly exceed `Fintype.card V`. -/
theorem card_lt_shiftedEstimatedAgentCount [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ c : ℝ} (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀) (hc : c < 0)
    (hE : a₀ * (1 - (Fintype.card V : ℝ)⁻¹) *
      (1 / spectralGap N hcard + ω₀ / spectralGap N hcard ^ 2) < -c)
    (hc_le : -c ≤ a₀ / ((Fintype.card V : ℝ) * ω₀)) (i : V) :
    (Fintype.card V : ℝ) < (2 * a₀) / (sSup ((fun t ↦
      |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i + c|) '' Set.Ici 0) * ω₀) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  let n : ℝ := (Fintype.card V : ℝ); let lam₂ : ℝ := spectralGap N hcard
  let E : ℝ := a₀ * (1 - n⁻¹) * (1 / lam₂ + ω₀ / lam₂ ^ 2)
  let S : Set ℝ := (fun t ↦
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i + c|) '' Set.Ici 0
  have hE' : E < -c := hE; have hc' : -c ≤ a₀ / (n * ω₀) := hc_le
  have h2 : 2 * a₀ / (n * ω₀) = 2 * (a₀ / (n * ω₀)) := by ring
  have hS_ne : S.Nonempty := ⟨_, 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove S := ⟨2 * a₀ / ω₀ + |c|, fun _ ⟨t, ht, hEq⟩ ↦ by
    have hdiv := abs_probingResponse_le_div N.posSemidef_laplacianMatrix a₀ hω₀ ht i i
    rw [abs_of_pos ha₀] at hdiv; exact hEq ▸ (abs_add_le _ _).trans (add_le_add hdiv le_rfl)⟩
  have hS_pos : 0 < sSup S := (neg_pos.mpr hc).trans_le (le_csSup hS_bdd
    ⟨0, le_rfl, by simp [abs_of_neg hc]⟩)
  have hS_lt : sSup S < 2 * a₀ / (n * ω₀) := by
    let B : ℝ := max (E - c) (2 * a₀ / (n * ω₀) + E + c)
    refine (csSup_le hS_ne fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ by
      have hself := abs_probingResponse_sub_consensus_self_le hconn hcard a₀ hω₀ ht i
      rw [abs_of_pos ha₀] at hself
      have ⟨hcons_nn, hcons_le⟩ := consensus_mem_Icc hn_pos ha₀.le hω₀ t
      exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by linarith [(abs_le.mp hself).1]),
        (by linarith [(abs_le.mp hself).2] : _ ≤ 2 * a₀ / (n * ω₀) + E + c).trans
          (le_max_right _ _)⟩ : sSup S ≤ B).trans_lt (max_lt (by linarith) (by linarith))
  have hmul_lt : sSup S * ω₀ < 2 * a₀ / n :=
    (mul_lt_mul_of_pos_right hS_lt hω₀).trans_eq (by field_simp [hn_pos.ne', hω₀.ne'])
  change n < (2 * a₀) / (sSup S * ω₀)
  rw [show n = (2 * a₀) / (2 * a₀ / n) by field_simp [hn_pos.ne', ha₀.ne']]
  exact div_lt_div_of_pos_left (by positivity) (mul_pos hS_pos hω₀) hmul_lt

/-- Non-diffusive bound: for `L.PosDef` (`λ₁ > 0`), `|x_j^i(t)| ≤ |a₀| (1 / λ₁ + ω₀ / λ₁²)`. -/
theorem abs_probingResponse_posDef_le [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL_pd : L.PosDef) (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t)
    (i j : V) :
    |probingResponse hL_pd.isHermitian a₀ ω₀ i t j| ≤
      |a₀| * (1 / hL_pd.isHermitian.minEigenvalue + ω₀ / hL_pd.isHermitian.minEigenvalue ^ 2) := by
  let hL := hL_pd.isHermitian; have hmin_pos : 0 < hL.minEigenvalue := hL_pd.minEigenvalue_pos
  rw [probingResponse_apply]
  exact (abs_sum_eigenvector_mul_le_one hL Finset.univ i j a₀ _ (by positivity) fun k _ ↦
    abs_probingModeKernel_le_of_le hmin_pos (hL.minEigenvalue_le_eigenvalues k) hω₀ ht).trans
    (mul_le_mul_of_nonneg_left (inv_sqrt_add_div_le hL.minEigenvalue ω₀ hmin_pos hω₀.le)
      (abs_nonneg a₀))

private lemma probingResponse_pi_div_posDef_pos [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL_pd : L.PosDef) {a₀ ω₀ : ℝ} (ha₀ : 0 < a₀) (hω₀ : 0 < ω₀) (i : V) :
    0 < probingResponse hL_pd.isHermitian a₀ ω₀ i (Real.pi / ω₀) i := by
  let hL := hL_pd.isHermitian; let U : Matrix V V ℝ := hL.eigenvectorUnitary
  let lamMax : ℝ := hL.maxEigenvalue
  have hrow : ∑ k : V, U i k * U i k = 1 := by
    have hus : (U * star U) i i = 1 := by
      dsimp only [U]; rw [← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_apply_eq]
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial] using hus
  have harg : ω₀ * (Real.pi / ω₀) = Real.pi := mul_div_cancel₀ Real.pi hω₀.ne'
  rw [probingResponse_apply]
  have hterm_ge : ∀ k : V, U i k * U i k * (a₀ * ω₀ / (lamMax ^ 2 + ω₀ ^ 2)) ≤
      U i k * U i k * a₀ * probingModeKernel (hL.eigenvalues k) ω₀ (Real.pi / ω₀) := fun k ↦ by
    have hk_le := hL.eigenvalues_le_maxEigenvalue k
    have hk_nn := hL_pd.posSemidef.eigenvalues_nonneg k
    have hkern : ω₀ / (lamMax ^ 2 + ω₀ ^ 2) ≤
        probingModeKernel (hL.eigenvalues k) ω₀ (Real.pi / ω₀) := by
      rw [probingModeKernel_apply, harg, Real.sin_pi, Real.cos_pi, mul_zero, zero_add]
      exact (div_le_div_of_nonneg_left hω₀.le (by positivity) (by nlinarith)).trans
        (div_le_div_of_nonneg_right
          (by nlinarith [Real.exp_pos (-hL.eigenvalues k * (Real.pi / ω₀))]) (by positivity))
    have hmul : a₀ * ω₀ / (lamMax ^ 2 + ω₀ ^ 2) ≤
        a₀ * probingModeKernel (hL.eigenvalues k) ω₀ (Real.pi / ω₀) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hkern ha₀.le
    exact (mul_le_mul_of_nonneg_left hmul (mul_self_nonneg _)).trans_eq (by ring)
  exact (by positivity : (0 : ℝ) < a₀ * ω₀ / (lamMax ^ 2 + ω₀ ^ 2)).trans_le (by
    rw [← one_mul (a₀ * ω₀ / _), ← hrow, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ hterm_ge k)

/-- Divergence to `+∞` of the single-node estimator as `ω₀ → 0⁺` for any `L.PosDef`. -/
theorem tendsto_estimatedAgentCount_posDef_atZero [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL_pd : L.PosDef) {a₀ : ℝ} (ha₀ : 0 < a₀) (i : V) :
    Tendsto (fun ω₀ ↦ (2 * a₀) / (sSup ((fun t ↦
      |probingResponse hL_pd.isHermitian a₀ ω₀ i t i|) '' Set.Ici 0) * ω₀)) (𝓝[>] 0) atTop := by
  let hL := hL_pd.isHermitian; let lam₁ : ℝ := hL.minEigenvalue
  have hlam₁ : 0 < lam₁ := hL_pd.minEigenvalue_pos
  have hlow_tend : Tendsto (fun ω₀ ↦ 2 / ((1 / lam₁ + ω₀ / lam₁ ^ 2) * ω₀)) (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun ω₀ : ℝ ↦ (1 / lam₁ + ω₀ / lam₁ ^ 2) * ω₀) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [zero_div, add_zero, mul_zero] using (Continuous.tendsto (by fun_prop :
          Continuous fun ω₀ ↦ (1 / lam₁ + ω₀ / lam₁ ^ 2) * ω₀) 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with ω₀ (hω₀ : 0 < ω₀)
            exact mul_pos (add_pos (one_div_pos.mpr hlam₁)
              (div_pos hω₀ (sq_pos_of_ne_zero hlam₁.ne'))) hω₀)
    simpa only [div_eq_mul_inv, Function.comp_def] using
      Tendsto.const_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp hmul)
  refine tendsto_atTop_mono' _ ?_ hlow_tend
  filter_upwards [self_mem_nhdsWithin] with ω₀ (hω₀ : 0 < ω₀)
  let S : Set ℝ := (fun t ↦ |probingResponse hL a₀ ω₀ i t i|) '' Set.Ici 0
  have hS_ne : S.Nonempty := ⟨|probingResponse hL a₀ ω₀ i 0 i|, 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove S := ⟨2 * |a₀| / ω₀, fun _ ⟨t, ht, hEq⟩ ↦
    hEq ▸ abs_probingResponse_le_div hL_pd.posSemidef a₀ hω₀ ht i i⟩
  have hS_le : sSup S ≤ a₀ * (1 / lam₁ + ω₀ / lam₁ ^ 2) := csSup_le hS_ne fun _ ⟨t, ht, hEq⟩ ↦ by
    rw [← hEq]; simpa only [abs_of_pos ha₀] using abs_probingResponse_posDef_le hL_pd a₀ hω₀ ht i i
  have hpi_pos := probingResponse_pi_div_posDef_pos hL_pd ha₀ hω₀ i
  have hS_pos : 0 < sSup S := hpi_pos.trans_le (le_csSup hS_bdd
    ⟨Real.pi / ω₀, div_nonneg Real.pi_pos.le hω₀.le, abs_of_pos hpi_pos⟩)
  have hden_le : sSup S * ω₀ ≤ a₀ * ((1 / lam₁ + ω₀ / lam₁ ^ 2) * ω₀) :=
    (mul_le_mul_of_nonneg_right hS_le hω₀.le).trans_eq (by ring)
  have hprod_pos : 0 < (1 / lam₁ + ω₀ / lam₁ ^ 2) * ω₀ :=
    mul_pos (add_pos (one_div_pos.mpr hlam₁) (div_pos hω₀ (sq_pos_of_ne_zero hlam₁.ne'))) hω₀
  exact (div_le_div_of_nonneg_left (by positivity) (mul_pos hS_pos hω₀) hden_le).trans_eq'
    (by field_simp [ha₀.ne', hprod_pos.ne'])

end AgentCountInference

/-! ### 4. Concrete Unequal-Weight `K₃` Kuramoto Witness -/

section ConcreteWitness

variable {V : Type*}

/-- Rayleigh lower bound on the spectral gap from the disagreement hyperplane `∑ i, x i = 0`. -/
theorem spectralGap_ge_of_forall_sum_eq_zero [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {c : ℝ}
    (hquad : ∀ x : V → ℝ, ∑ i : V, x i = 0 → c * (x ⬝ᵥ x) ≤ x ⬝ᵥ N.laplacianMatrix.mulVec x) :
    c ≤ spectralGap N hcard := by
  have hL : N.laplacianMatrix.IsHermitian := N.isHermitian_laplacianMatrix
  let m : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let k : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) m
  have heig : hL.eigenvalues k = spectralGap N hcard := by
    rw [spectralGap_def N, Matrix.secondSmallestEigenvalue_def,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL m]
  have hne : hL.eigenvalues k ≠ 0 := by rw [heig]; exact (spectralGap_pos hconn hcard).ne'
  let v : V → ℝ := ⇑(hL.eigenvectorBasis k)
  have hLv : N.laplacianMatrix *ᵥ v = hL.eigenvalues k • v := hL.mulVec_eigenvectorBasis k
  have hsum0 : ∑ i : V, v i = 0 := (mul_eq_zero.mp <| calc
    hL.eigenvalues k * ∑ i : V, v i = ∑ i : V, (hL.eigenvalues k • v) i := by
      rw [Finset.mul_sum]; rfl
    _ = ∑ i : V, (N.laplacianMatrix *ᵥ v) i := by rw [hLv]
    _ = 0 := N.sum_laplacianMatrix_mulVec_eq_zero v).resolve_left hne
  have hvv : v ⬝ᵥ v = 1 := by
    have hnorm : ‖hL.eigenvectorBasis k‖ ^ 2 = 1 := by
      rw [hL.eigenvectorBasis.orthonormal.1 k, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at hnorm; change ∑ i : V, ‖v i‖ ^ 2 = 1 at hnorm
    simp only [dotProduct, ← sq]; simpa only [Real.norm_eq_abs, sq_abs] using hnorm
  have hq := hquad v hsum0
  rwa [hvv, mul_one, hLv, dotProduct_smul, smul_eq_mul, hvv, mul_one, heig] at hq

/-- Explicit spectral-gap lower bound `3 ≤ λ₂` for the unequal-weight `K₃` Kuramoto network. -/
theorem three_le_spectralGap_k3Unequal :
    3 ≤ spectralGap (couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
      isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt)
        (by decide) := by
  refine spectralGap_ge_of_forall_sum_eq_zero k3Unequal_kuramoto_witness.2.2.2.2.1 (by decide)
    fun x hx ↦ ?_
  rw [ElectricalNetwork.ResistorNetwork.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]
  simp only [Fin.sum_univ_three, dotProduct, couplingNetwork_conductance, adjacencyWeight_apply,
    Pi.zero_apply, sub_self, deriv_kuramotoCoupling, Real.cos_zero, mul_one, k3UnequalWeight_apply,
    SimpleGraph.top_adj, ne_eq, Fin.isValue] at hx ⊢
  norm_num at hx ⊢
  nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 + x 1 + x 2)]

private lemma k3Unequal_gap_term_le :
    1 / spectralGap (couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
        isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt)
          (by decide) + (1 / 5 : ℝ) / spectralGap (couplingNetwork (⊤ : SimpleGraph (Fin 3))
        (kuramotoCoupling k3UnequalWeight) 0 isOddSymmetricCoupling_k3Unequal
        isAttractiveAt_k3Unequal.isStableAt) (by decide) ^ 2 ≤ 16 / 45 := by
  let N := couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
    isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt
  have h1 : 1 / spectralGap N (by decide) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) three_le_spectralGap_k3Unequal
  have h2 : (1 / 5 : ℝ) / spectralGap N (by decide) ^ 2 ≤ (1 / 5) / 9 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith [three_le_spectralGap_k3Unequal])
  linarith

/-- High-frequency witness on unequal-weight `K₃`: `activeAgentCount = 0` at `ω₀ = 3`. -/
theorem k3Unequal_activeAgentCount_zero (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    activeAgentCount (couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight)
      0 isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt) 1 3 1 i t = 0 :=
  activeAgentCount_eq_zero_of_lt_omega _ 1 one_pos (by norm_num) ht i

/-- Low-frequency full-synchronization witness on unequal-weight `K₃` at `ω₀ = 1 / 5`. -/
theorem k3Unequal_activeAgentCount_full (i : Fin 3) :
    activeAgentCount (couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight)
      0 isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt)
      1 (1 / 5) 1 i (Real.pi / (1 / 5)) = 3 := by
  let N := couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
    isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt
  have hcard3 : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  have hlow : (1 : ℝ) ≤ 2 * 1 / ((Fintype.card (Fin 3) : ℝ) * (1 / 5)) - 1 *
      (1 / spectralGap N (by decide) + (1 / 5) / spectralGap N (by decide) ^ 2) := by
    rw [hcard3]; linarith [k3Unequal_gap_term_le]
  simpa only [Fintype.card_fin] using activeAgentCount_eq_card_of_omega_lt
    k3Unequal_kuramoto_witness.2.2.2.2.1 (by decide) one_pos (by norm_num) hlow i

/-- Exact single-node agent-count recovery on unequal-weight `K₃`: `round = 3` at `ω₀ = 1 / 5`. -/
theorem k3Unequal_round_estimatedAgentCount_eq (i : Fin 3) :
    round (estimatedAgentCount (couplingNetwork (⊤ : SimpleGraph (Fin 3))
      (kuramotoCoupling k3UnequalWeight) 0 isOddSymmetricCoupling_k3Unequal
      isAttractiveAt_k3Unequal.isStableAt) 1 (1 / 5) i) = 3 := by
  let N := couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
    isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt
  have hcard3 : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  have hupper : (1 / 5 : ℝ) ≤ spectralGap N (by decide) / (2 * (Fintype.card (Fin 3) : ℝ) *
      ((Fintype.card (Fin 3) : ℝ) - 1)) := by
    rw [hcard3]; linarith [three_le_spectralGap_k3Unequal]
  exact (round_estimatedAgentCount_eq_card k3Unequal_kuramoto_witness.2.2.2.2.1 (by decide)
    one_pos (by norm_num) hupper i).trans (by norm_num)

/-- Constant-shift overshoot witness on unequal-weight `K₃`: with `c = -1`, estimate `> 3`. -/
theorem k3Unequal_shiftedEstimatedAgentCount_gt (i : Fin 3) :
    (3 : ℝ) < (2 * (1 : ℝ)) / (sSup ((fun t ↦ |probingResponse
        (couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
          isOddSymmetricCoupling_k3Unequal
          isAttractiveAt_k3Unequal.isStableAt).isHermitian_laplacianMatrix
        1 (1 / 5) i t i + (-1)|) '' Set.Ici 0) * (1 / 5)) := by
  let N := couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
    isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt
  have hcard3 : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  have hE : (1 : ℝ) * (1 - (Fintype.card (Fin 3) : ℝ)⁻¹) * (1 / spectralGap N (by decide) +
      (1 / 5) / spectralGap N (by decide) ^ 2) < -(-1 : ℝ) := by
    rw [hcard3]; linarith [k3Unequal_gap_term_le]
  have hc_le : -(-1 : ℝ) ≤ 1 / ((Fintype.card (Fin 3) : ℝ) * (1 / 5)) := by rw [hcard3]; norm_num
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using card_lt_shiftedEstimatedAgentCount
    k3Unequal_kuramoto_witness.2.2.2.2.1 (by decide) one_pos (by norm_num) (by norm_num) hE hc_le i

end ConcreteWitness

end Papers.arxiv_2002_00490
