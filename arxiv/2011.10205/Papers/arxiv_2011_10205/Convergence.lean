module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10205.WindowBounds
public import Papers.arxiv_2011_10205.WindowLowerBounds
public import Papers.arxiv_2011_10205.PriceOfAnarchy
public import Papers.arxiv_2011_10205.CriticalDrift

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Convergence, Game Cost Equivalence, Stability, and Strong Stability

This module completes the main probabilistic and game-theoretic theorems of Gaitonde and Tardos
(`arXiv:2011.10205v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Almost Sure Asymptotic Convergence (Theorem 4.1):**
   `tendsto_queueAge_div_patientRate_ae` proves that for any fixed strategy profile `p` and valid
   system parameters `(μ, lam)`, `queueAge t ω i / t → patientRate p μ lam i` almost surely for
   every queue `i`.
2. **Patient Queuing Game Cost & Nash Equivalence (Section 2.2, Theorem 3.3):**
   `HasAsymptoticAgingRate`, `hasAsymptoticAgingRate_iff_eq_patientRate`, `IsPatientGameNash`,
   `isPatientGameNash_iff_isPatientRateNash`, and `IsValidSystemParams.exists_isPatientGameNash`.
3. **Pathwise Equilibrium Stability (Corollary 5.2, Theorem 1.2):**
   `isQueueStable_iff_patientRate_eq_zero`,
   `isQueueStable_of_isPatientGameNash_of_e_majorizes_le`, and
   `isQueueStable_of_isPatientGameNash_of_e_majorizes`.
4. **Strong Stability (Theorem 4.4) and Critical Boundary Counterexamples:**
   `isStronglyStable_of_fullGroups_one_lt`, `isStronglyStable_mem_fullGroups_of_one_lt`, and
   `isQueueStronglyStable_of_one_lt_minClearRatio` prove uniform `L^r` moment bounds for every
   `r ≥ 0` on remaining pools and `fullGroups` groups with `1 < groupClearRatio`.
   `isQueueStronglyStable_of_isPatientGameNash_of_e_majorizes_of_ne_one` establishes strong
   stability under `e / (e - 1)` slack off the critical `f₁ = 1` boundary, while
   `exists_isPatientGameNash_e_majorizes_not_stronglyStable` witnesses a critical `f₁ = 1` Nash
   equilibrium under strict `e / (e - 1)` majorization that is stable yet not strongly stable, and
   `exists_algGroups_terminal_lumping_not_stronglyStable` witnesses a valid centrally feasible
   `2`-queue, `2`-server system refuting literal terminal-lumping Theorem 4.4 on
   `algGroups`.

## Source correspondence

* Almost sure convergence (`arXiv:2011.10205v1`, Theorem 4.1):
  `tendsto_queueAge_div_patientRate_ae`.
* Game cost and Nash equivalence (Section 2.2, Theorem 3.3):
  `HasAsymptoticAgingRate`, `hasAsymptoticAgingRate_iff_eq_patientRate`, `IsPatientGameNash`,
  `isPatientGameNash_iff_isPatientRateNash`, `IsValidSystemParams.exists_isPatientGameNash`.
* Pathwise Price of Anarchy (Corollary 5.2, Theorem 1.2):
  `isQueueStable_iff_patientRate_eq_zero`,
  `isQueueStable_of_isPatientGameNash_of_e_majorizes_le`,
  `isQueueStable_of_isPatientGameNash_of_e_majorizes`.
* Strong stability (Theorem 4.4): `isStronglyStable_of_fullGroups_one_lt`,
  `isStronglyStable_mem_fullGroups_of_one_lt`, `isQueueStronglyStable_of_one_lt_minClearRatio`.

## Source notes

* In `arXiv:2011.10205v1`, Theorem 4.4 asserts strong stability for each group `S_k`
  output by `algGroups` with `f_k > 1`. Because `algGroups` halts early and lumps all remaining
  queues into `[I]` whenever every sub-subset has clearance ratio `≥ 1`, the lumped terminal
  ratio can strictly exceed `1` while containing a critical sub-queue of clearance ratio `1`.
  Theorem `exists_algGroups_terminal_lumping_not_stronglyStable` provides a valid centrally
  feasible `2`-queue, `2`-server counterexample with `algGroups p μ lam = [Finset.univ]`,
  `f₀ = 2 > 1`, and unbounded `L^2` age on queue `0`, while `isStronglyStable_of_fullGroups_one_lt`
  and `isStronglyStable_mem_fullGroups_of_one_lt` establish the sharp result on `fullGroups`.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Quadratic window schedule and deterministic telescoping bounds -/

private def winLen (B ℓ : ℕ) : ℕ := (ℓ + 1) * B

private def winStart (B ℓ : ℕ) : ℕ := ∑ q ∈ Finset.range ℓ, winLen B q

private lemma winStart_zero (B : ℕ) : winStart B 0 = 0 := by simp [winStart]

private lemma winStart_succ (B ℓ : ℕ) : winStart B (ℓ + 1) = winStart B ℓ + winLen B ℓ := by
  simp [winStart, Finset.sum_range_succ]

private lemma winStart_mono (B : ℕ) : Monotone (winStart B) :=
  monotone_nat_of_le_succ fun ℓ ↦ by rw [winStart_succ]; exact Nat.le_add_right _ _

private lemma le_winStart {B : ℕ} (hB : 0 < B) : ∀ ℓ : ℕ, ℓ ≤ winStart B ℓ
  | 0 => le_rfl
  | ℓ + 1 => by
      rw [winStart_succ]
      have h1 : 1 ≤ winLen B ℓ := by
        dsimp only [winLen]
        exact Nat.mul_pos (Nat.succ_pos ℓ) hB
      exact Nat.add_le_add (le_winStart hB ℓ) h1

private lemma two_mul_winStart (B : ℕ) : ∀ ℓ : ℕ, 2 * winStart B ℓ = B * (ℓ * (ℓ + 1))
  | 0 => by simp [winStart_zero]
  | ℓ + 1 => by
      rw [winStart_succ, mul_add, two_mul_winStart B ℓ]
      dsimp only [winLen]; ring

private lemma winLen_div_winStart {B ℓ : ℕ} (hB : 0 < B) (hℓ : 1 ≤ ℓ) :
    (winLen B ℓ : ℝ) / (winStart B ℓ : ℝ) = 2 / (ℓ : ℝ) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hW_pos : (0 : ℝ) < (winStart B ℓ : ℝ) := Nat.cast_pos.mpr (hℓ.trans (le_winStart hB ℓ))
  have h2W : 2 * (winStart B ℓ : ℝ) = (B : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by
    exact_mod_cast two_mul_winStart B ℓ
  rw [div_eq_div_iff hW_pos.ne' hℓ_pos.ne']
  dsimp only [winLen]; push_cast
  calc ((ℓ : ℝ) + 1) * (B : ℝ) * (ℓ : ℝ) = (B : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by ring
    _ = 2 * (winStart B ℓ : ℝ) := h2W.symm

private lemma exists_winStart_interval {B : ℕ} (hB : 0 < B) (t : ℕ) :
    ∃ ℓ : ℕ, winStart B ℓ ≤ t ∧ t < winStart B (ℓ + 1) := by
  let S : Finset ℕ := (Finset.range (t + 1)).filter fun ℓ ↦ winStart B ℓ ≤ t
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), by
    rw [winStart_zero]; exact Nat.zero_le t⟩
  let ℓ : ℕ := S.max' ⟨0, h0⟩
  have hℓ_mem : ℓ ∈ S := Finset.max'_mem S ⟨0, h0⟩
  have hℓ_le : winStart B ℓ ≤ t := (Finset.mem_filter.mp hℓ_mem).2
  refine ⟨ℓ, hℓ_le, ?_⟩
  by_contra hnot
  push Not at hnot
  have hnext_mem : ℓ + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_winStart hB (ℓ + 1)).trans hnot)), hnot⟩
  exact Nat.not_succ_le_self ℓ (S.le_max' (ℓ + 1) hnext_mem)

private lemma le_of_winStart_le_lt_winStart_succ {B N ℓ t : ℕ}
    (h1 : winStart B N ≤ t) (h2 : t < winStart B (ℓ + 1)) : N ≤ ℓ := by
  by_contra hlt
  push Not at hlt
  have hle : winStart B (ℓ + 1) ≤ winStart B N := winStart_mono B hlt
  omega

private lemma eventually_div_le_of_window_upper {X : ℕ → ℝ} {B : ℕ} {f ε : ℝ}
    (hB : 0 < B) (hf : 0 ≤ f) (hX_nn : ∀ t, 0 ≤ X t)
    (hX_step : ∀ t s, X (t + s) ≤ X t + (s : ℝ))
    (h_ev : ∀ᶠ ℓ : ℕ in Filter.atTop,
      X (winStart B (ℓ + 1)) - X (winStart B ℓ) ≤ (1 - (1 - ε) * f) * (winLen B ℓ : ℝ) ∨
        X (winStart B ℓ) < (winLen B ℓ : ℝ) * f) :
    ∀ δ > 0, ∀ᶠ t : ℕ in Filter.atTop,
      X t / (t : ℝ) ≤ max 0 (1 - (1 - ε) * f) + δ := by
  let M : ℝ := max 0 (1 - (1 - ε) * f)
  have hM_nn : 0 ≤ M := le_max_left 0 _
  have hM_ge : 1 - (1 - ε) * f ≤ M := le_max_right 0 _
  obtain ⟨ℓ₀, hℓ₀⟩ := Filter.eventually_atTop.mp h_ev
  have hW_bd : ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      X (winStart B ℓ) ≤ X (winStart B ℓ₀) + M * (winStart B ℓ : ℝ) +
        (f + 1) * (winLen B ℓ : ℝ) := by
    intro ℓ hℓ
    induction ℓ, hℓ using Nat.le_induction with
    | base =>
      have h1 : 0 ≤ M * (winStart B ℓ₀ : ℝ) := mul_nonneg hM_nn (Nat.cast_nonneg _)
      have h2 : 0 ≤ (f + 1) * (winLen B ℓ₀ : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    | succ ℓ hℓ ih =>
      have hlen_le : (winLen B ℓ : ℝ) ≤ (winLen B (ℓ + 1) : ℝ) := by
        dsimp only [winLen]; push_cast
        have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
        nlinarith
      have hlen_nn : 0 ≤ (winLen B ℓ : ℝ) := Nat.cast_nonneg _
      have hf1_nn : 0 ≤ f + 1 := by linarith
      have hW_succ : (winStart B (ℓ + 1) : ℝ) = (winStart B ℓ : ℝ) + (winLen B ℓ : ℝ) := by
        exact_mod_cast winStart_succ B ℓ
      rcases hℓ₀ ℓ hℓ with hdec | hsmall
      · have hstep_M : X (winStart B (ℓ + 1)) ≤ X (winStart B ℓ) + M * (winLen B ℓ : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hM_ge hlen_nn]
        have hf1_le : (f + 1) * (winLen B ℓ : ℝ) ≤ (f + 1) * (winLen B (ℓ + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hlen_le hf1_nn
        rw [hW_succ]
        nlinarith
      · have hstep : X (winStart B (ℓ + 1)) ≤ X (winStart B ℓ) + (winLen B ℓ : ℝ) := by
          rw [winStart_succ]; exact hX_step (winStart B ℓ) (winLen B ℓ)
        have hsmall_le : X (winStart B (ℓ + 1)) ≤ (f + 1) * (winLen B (ℓ + 1) : ℝ) := by
          have hf1_le : (f + 1) * (winLen B ℓ : ℝ) ≤ (f + 1) * (winLen B (ℓ + 1) : ℝ) :=
            mul_le_mul_of_nonneg_left hlen_le hf1_nn
          linarith
        have h0_le_X0 : 0 ≤ X (winStart B ℓ₀) := hX_nn _
        have h0_le_MW : 0 ≤ M * (winStart B (ℓ + 1) : ℝ) := mul_nonneg hM_nn (Nat.cast_nonneg _)
        linarith
  intro δ hδ
  let N : ℕ := max ℓ₀ (max 1 (Nat.ceil (4 * (f + 2) / δ) + 1))
  let T₀ : ℕ := max (winStart B N) (Nat.ceil (2 * (X (winStart B ℓ₀) + 1) / δ) + 1)
  refine Filter.eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩
  obtain ⟨ℓ, hW_le, ht_lt⟩ := exists_winStart_interval hB t
  have hN_le_ℓ : N ≤ ℓ := le_of_winStart_le_lt_winStart_succ ((le_max_left _ _).trans ht) ht_lt
  have hℓ₀_le : ℓ₀ ≤ ℓ := (le_max_left _ _).trans hN_le_ℓ
  have h1_le_ℓ : 1 ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_le_ℓ
  have hceil1 : (Nat.ceil (4 * (f + 2) / δ) + 1 : ℕ) ≤ ℓ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN_le_ℓ
  have hceil2 : (Nat.ceil (2 * (X (winStart B ℓ₀) + 1) / δ) + 1 : ℕ) ≤ t :=
    (le_max_right _ _).trans ht
  have ht_pos : 0 < (t : ℝ) := by
    have ht_ge : 1 ≤ t := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hceil2)
    exact Nat.cast_pos.mpr ht_ge
  have hW_pos : 0 < (winStart B ℓ : ℝ) := Nat.cast_pos.mpr (h1_le_ℓ.trans (le_winStart hB ℓ))
  have hW_le_t : (winStart B ℓ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hW_le
  have hXt_le : X t ≤ X (winStart B ℓ) + (winLen B ℓ : ℝ) := by
    have hsplit : t = winStart B ℓ + (t - winStart B ℓ) := (Nat.add_sub_cancel' hW_le).symm
    have hdiff_le : t - winStart B ℓ ≤ winLen B ℓ := by
      have : t < winStart B ℓ + winLen B ℓ := winStart_succ B ℓ ▸ ht_lt
      omega
    have hstep := hX_step (winStart B ℓ) (t - winStart B ℓ)
    rw [← hsplit] at hstep
    have hdiff_cast : ((t - winStart B ℓ : ℕ) : ℝ) ≤ (winLen B ℓ : ℝ) :=
      Nat.cast_le.mpr hdiff_le
    linarith [hstep, hdiff_cast]
  have hX_bd : X t ≤ X (winStart B ℓ₀) + M * (t : ℝ) + (f + 2) * (winLen B ℓ : ℝ) := by
    have h1 := hW_bd ℓ hℓ₀_le
    have h2 : M * (winStart B ℓ : ℝ) ≤ M * (t : ℝ) := mul_le_mul_of_nonneg_left hW_le_t hM_nn
    linarith
  have hdiv_le : X t / (t : ℝ) ≤
      X (winStart B ℓ₀) / (t : ℝ) + M + (f + 2) * ((winLen B ℓ : ℝ) / (t : ℝ)) := by
    rw [div_le_iff₀ ht_pos]
    calc X t ≤ X (winStart B ℓ₀) + M * (t : ℝ) + (f + 2) * (winLen B ℓ : ℝ) := hX_bd
      _ = (X (winStart B ℓ₀) / (t : ℝ) + M + (f + 2) * ((winLen B ℓ : ℝ) / (t : ℝ))) *
            (t : ℝ) := by field_simp [ht_pos.ne']
  have hterm1 : X (winStart B ℓ₀) / (t : ℝ) ≤ δ / 2 := by
    have h1 : 2 * (X (winStart B ℓ₀) + 1) / δ ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hceil2)
    have h2 : 2 * (X (winStart B ℓ₀) + 1) ≤ δ * (t : ℝ) := by linarith [(div_le_iff₀ hδ).mp h1]
    rw [div_le_iff₀ ht_pos]
    linarith
  have hterm2 : (f + 2) * ((winLen B ℓ : ℝ) / (t : ℝ)) ≤ δ / 2 := by
    have hratio : (winLen B ℓ : ℝ) / (t : ℝ) ≤ 2 / (ℓ : ℝ) := by
      rw [← winLen_div_winStart hB h1_le_ℓ]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hW_pos hW_le_t
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr h1_le_ℓ
    have h1 : 4 * (f + 2) / δ ≤ (ℓ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hceil1)
    have h2 : 4 * (f + 2) ≤ δ * (ℓ : ℝ) := by linarith [(div_le_iff₀ hδ).mp h1]
    have h3 : (f + 2) * (2 / (ℓ : ℝ)) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hℓ_pos]; linarith
    exact (mul_le_mul_of_nonneg_left hratio (by linarith)).trans h3
  linarith

private lemma eventually_div_ge_of_window_lower {Z : ℕ → ℝ} {B : ℕ} {c A_sum : ℝ}
    (hB : 0 < B) (hA : 0 ≤ A_sum) (hZ_nn : ∀ t, 0 ≤ Z t)
    (hZ_step : ∀ t s, Z (t + s) ≤ Z t + (s : ℝ) * A_sum)
    (h_ev : ∀ᶠ ℓ : ℕ in Filter.atTop,
      c * (winLen B ℓ : ℝ) * A_sum ≤ Z (winStart B (ℓ + 1)) - Z (winStart B ℓ)) :
    ∀ δ > 0, ∀ᶠ t : ℕ in Filter.atTop, c * A_sum - δ ≤ Z t / (t : ℝ) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := Filter.eventually_atTop.mp h_ev
  have hW_bd : ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      Z (winStart B ℓ₀) + c * ((winStart B ℓ : ℝ) - (winStart B ℓ₀ : ℝ)) * A_sum ≤
        Z (winStart B ℓ) := by
    intro ℓ hℓ
    induction ℓ, hℓ using Nat.le_induction with
    | base => simp
    | succ ℓ hℓ ih =>
      have hinc := hℓ₀ ℓ hℓ
      have hW_succ : (winStart B (ℓ + 1) : ℝ) = (winStart B ℓ : ℝ) + (winLen B ℓ : ℝ) := by
        exact_mod_cast winStart_succ B ℓ
      rw [hW_succ]
      linarith
  intro δ hδ
  let N : ℕ := max ℓ₀ (max 1 (Nat.ceil (4 * (|c| + 1) * A_sum / δ) + 1))
  let T₀ : ℕ :=
    max (winStart B N) (Nat.ceil (2 * (|c| * (winStart B ℓ₀ : ℝ) * A_sum + 1) / δ) + 1)
  refine Filter.eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩
  obtain ⟨ℓ, hW_le, ht_lt⟩ := exists_winStart_interval hB t
  have hN_le_ℓ : N ≤ ℓ := le_of_winStart_le_lt_winStart_succ ((le_max_left _ _).trans ht) ht_lt
  have hℓ₀_le : ℓ₀ ≤ ℓ := (le_max_left _ _).trans hN_le_ℓ
  have h1_le_ℓ : 1 ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_le_ℓ
  have hceil1 : (Nat.ceil (4 * (|c| + 1) * A_sum / δ) + 1 : ℕ) ≤ ℓ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN_le_ℓ
  have hceil2 : (Nat.ceil (2 * (|c| * (winStart B ℓ₀ : ℝ) * A_sum + 1) / δ) + 1 : ℕ) ≤ t :=
    (le_max_right _ _).trans ht
  have ht_pos : 0 < (t : ℝ) := by
    have ht_ge : 1 ≤ t := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hceil2)
    exact Nat.cast_pos.mpr ht_ge
  have hW_pos : 0 < (winStart B ℓ : ℝ) := Nat.cast_pos.mpr (h1_le_ℓ.trans (le_winStart hB ℓ))
  have hW_le_t : (winStart B ℓ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hW_le
  have hdiff_le : winStart B (ℓ + 1) - t ≤ winLen B ℓ := by
    have : winStart B (ℓ + 1) = winStart B ℓ + winLen B ℓ := winStart_succ B ℓ
    omega
  have hZt_ge : Z (winStart B (ℓ + 1)) - (winLen B ℓ : ℝ) * A_sum ≤ Z t := by
    have hsplit : winStart B (ℓ + 1) = t + (winStart B (ℓ + 1) - t) :=
      (Nat.add_sub_cancel' ht_lt.le).symm
    have hstep := hZ_step t (winStart B (ℓ + 1) - t)
    rw [← hsplit] at hstep
    have hmul : ((winStart B (ℓ + 1) - t : ℕ) : ℝ) * A_sum ≤ (winLen B ℓ : ℝ) * A_sum :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_le) hA
    linarith
  have hW1_bd := hW_bd (ℓ + 1) (hℓ₀_le.trans (Nat.le_succ ℓ))
  have hW_gap_nn : 0 ≤ (winStart B (ℓ + 1) : ℝ) - (t : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr ht_lt.le)
  have hW_gap_le : (winStart B (ℓ + 1) : ℝ) - (t : ℝ) ≤ (winLen B ℓ : ℝ) := by
    have hsub : winStart B (ℓ + 1) ≤ t + winLen B ℓ := by
      rw [winStart_succ]; omega
    exact_mod_cast (by omega : (winStart B (ℓ + 1) : ℤ) - (t : ℤ) ≤ (winLen B ℓ : ℤ))
  have hgap_c : -(|c| * (winLen B ℓ : ℝ)) ≤ c * ((winStart B (ℓ + 1) : ℝ) - (t : ℝ)) := by
    have h1 : -(|c| * ((winStart B (ℓ + 1) : ℝ) - (t : ℝ))) ≤
        c * ((winStart B (ℓ + 1) : ℝ) - (t : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le c) hW_gap_nn
      linarith
    have h2 : |c| * ((winStart B (ℓ + 1) : ℝ) - (t : ℝ)) ≤ |c| * (winLen B ℓ : ℝ) :=
      mul_le_mul_of_nonneg_left hW_gap_le (abs_nonneg c)
    linarith
  have hℓ₀_c : -(|c| * (winStart B ℓ₀ : ℝ)) ≤ -(c * (winStart B ℓ₀ : ℝ)) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg (α := ℝ) (winStart B ℓ₀))
    linarith
  have hZ_split : c * (t : ℝ) * A_sum - (|c| + 1) * (winLen B ℓ : ℝ) * A_sum -
      |c| * (winStart B ℓ₀ : ℝ) * A_sum ≤ Z t := by
    have hdecomp : c * ((winStart B (ℓ + 1) : ℝ) - (winStart B ℓ₀ : ℝ)) * A_sum =
        c * (t : ℝ) * A_sum + c * ((winStart B (ℓ + 1) : ℝ) - (t : ℝ)) * A_sum -
          c * (winStart B ℓ₀ : ℝ) * A_sum := by ring
    have h1 : -(|c| * (winLen B ℓ : ℝ) * A_sum) ≤
        c * ((winStart B (ℓ + 1) : ℝ) - (t : ℝ)) * A_sum := by
      have := mul_le_mul_of_nonneg_right hgap_c hA; linarith
    have h2 : -(|c| * (winStart B ℓ₀ : ℝ) * A_sum) ≤ -(c * (winStart B ℓ₀ : ℝ) * A_sum) := by
      have := mul_le_mul_of_nonneg_right hℓ₀_c hA; linarith
    have hZ0_nn : 0 ≤ Z (winStart B ℓ₀) := hZ_nn _
    linarith
  have hdiv_ge : c * A_sum - (|c| + 1) * A_sum * ((winLen B ℓ : ℝ) / (t : ℝ)) -
      |c| * (winStart B ℓ₀ : ℝ) * A_sum / (t : ℝ) ≤ Z t / (t : ℝ) := by
    rw [le_div_iff₀ ht_pos]
    calc (c * A_sum - (|c| + 1) * A_sum * ((winLen B ℓ : ℝ) / (t : ℝ)) -
            |c| * (winStart B ℓ₀ : ℝ) * A_sum / (t : ℝ)) * (t : ℝ)
        = c * (t : ℝ) * A_sum - (|c| + 1) * (winLen B ℓ : ℝ) * A_sum -
            |c| * (winStart B ℓ₀ : ℝ) * A_sum := by field_simp [ht_pos.ne']
      _ ≤ Z t := hZ_split
  have hterm1 : (|c| + 1) * A_sum * ((winLen B ℓ : ℝ) / (t : ℝ)) ≤ δ / 2 := by
    have hratio : (winLen B ℓ : ℝ) / (t : ℝ) ≤ 2 / (ℓ : ℝ) := by
      rw [← winLen_div_winStart hB h1_le_ℓ]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hW_pos hW_le_t
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr h1_le_ℓ
    have h1 : 4 * (|c| + 1) * A_sum / δ ≤ (ℓ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hceil1)
    have h2 : 4 * (|c| + 1) * A_sum ≤ δ * (ℓ : ℝ) := by linarith [(div_le_iff₀ hδ).mp h1]
    have h3 : (|c| + 1) * A_sum * (2 / (ℓ : ℝ)) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hℓ_pos]; linarith
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans h3
  have hterm2 : |c| * (winStart B ℓ₀ : ℝ) * A_sum / (t : ℝ) ≤ δ / 2 := by
    have h1 : 2 * (|c| * (winStart B ℓ₀ : ℝ) * A_sum + 1) / δ ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hceil2)
    have h2 : 2 * (|c| * (winStart B ℓ₀ : ℝ) * A_sum + 1) ≤ δ * (t : ℝ) := by
      linarith [(div_le_iff₀ hδ).mp h1]
    rw [div_le_iff₀ ht_pos]; linarith
  linarith

/-! ### Almost sure asymptotic convergence (Theorem 4.1) -/

private lemma summable_const_mul_exp_neg {C₁ C₂ : ℝ} (hC₂ : 0 < C₂) :
    Summable (fun ℓ : ℕ ↦ C₁ * Real.exp (-C₂ * (ℓ : ℝ))) := by
  have heq : (fun ℓ : ℕ ↦ C₁ * Real.exp (-C₂ * (ℓ : ℝ))) =
      fun ℓ : ℕ ↦ C₁ * (Real.exp (-C₂)) ^ ℓ := by
    ext ℓ; rw [← Real.exp_nat_mul]; congr 2; ring
  rw [heq]
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C₁

private lemma eventually_sup_sdiff_prefixUnion_div_le {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {k : ℕ} (hk : k < (fullGroups p μ lam).length) :
    have hrem : (Finset.univ \ prefixUnion (fullGroups p μ lam) k).Nonempty :=
      (groupClearRatio_fullGroups_eq_minClearRatio p
        (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hk).1
    ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ δ > 0, ∀ᶠ t : ℕ in Filter.atTop,
      (Finset.univ \ prefixUnion (fullGroups p μ lam) k).sup' hrem
          (fun q ↦ queueAge t ω q) / (t : ℝ) ≤
        groupRate p μ lam (fullGroups p μ lam) k + δ := by
  have hrem := (groupClearRatio_fullGroups_eq_minClearRatio p
    (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hk).1
  let U : Finset (Fin n) := prefixUnion (fullGroups p μ lam) k
  let f_k : ℝ := groupClearRatio p μ lam (fullGroups p μ lam) k
  have hf_nn : 0 ≤ f_k := by
    dsimp only [f_k]; rw [groupClearRatio_of_lt p μ lam _ hk]
    exact clearRatio_nonneg p (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ (hvalid.lam_pos i).le) _ _
  have hm_ev : ∀ r : ℕ, ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ δ > 0, ∀ᶠ t : ℕ in Filter.atTop,
      (Finset.univ \ U).sup' hrem (fun q ↦ queueAge t ω q) / (t : ℝ) ≤
        max 0 (1 - (1 - 1 / ((r : ℝ) + 1)) * f_k) + δ := fun r ↦ by
    let ε : ℝ := 1 / ((r : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let B : ℕ := (Nat.ceil (6 / ε)) ^ (n - 1)
    have hB : 0 < B := pow_pos (Nat.ceil_pos.mpr (by positivity)) _
    obtain ⟨C₁, _, C₂, hC₂, hbound⟩ := queueAge_max_window_upper_bound p hvalid hk hε
    let X : (QueueSampleSpace n m) → ℕ → ℝ := fun ω t ↦
      (Finset.univ \ U).sup' hrem (fun q ↦ queueAge t ω q)
    let A_bad : ℕ → Set (QueueSampleSpace n m) := fun ℓ ↦
      {ω | (winLen B ℓ : ℝ) * f_k ≤ X ω (winStart B ℓ)} ∩
        {ω | (1 - (1 - ε) * f_k) * (winLen B ℓ : ℝ) <
          X ω (winStart B (ℓ + 1)) - X ω (winStart B ℓ)}
    have hsum : Summable (fun ℓ : ℕ ↦ (queueMeasure p μ lam).real (A_bad ℓ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun ℓ ↦ ?_)
        (summable_const_mul_exp_neg (C₁ := C₁) hC₂)
      have hb := hbound (winStart B ℓ) (ℓ + 1)
      dsimp only at hb
      have hlen_eq : (ℓ + 1) * B = winLen B ℓ := rfl
      have hW_eq : winStart B ℓ + winLen B ℓ = winStart B (ℓ + 1) := (winStart_succ B ℓ).symm
      rw [hlen_eq, hW_eq] at hb
      have hexp_le : Real.exp (-C₂ * ((ℓ + 1 : ℕ) : ℝ)) ≤ Real.exp (-C₂ * (ℓ : ℝ)) :=
        Real.exp_le_exp.mpr (by push_cast; linarith)
      have hC₁_nn : 0 ≤ C₁ * Real.exp (-C₂ * ((ℓ + 1 : ℕ) : ℝ)) := by positivity
      calc (queueMeasure p μ lam).real (A_bad ℓ)
          ≤ C₁ * Real.exp (-C₂ * ((ℓ + 1 : ℕ) : ℝ)) *
              (queueMeasure p μ lam).real {ω | (winLen B ℓ : ℝ) * f_k ≤ X ω (winStart B ℓ)} := hb
        _ ≤ C₁ * Real.exp (-C₂ * ((ℓ + 1 : ℕ) : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left measureReal_le_one hC₁_nn
        _ ≤ C₁ * Real.exp (-C₂ * (ℓ : ℝ)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp_le (by linarith)
    filter_upwards [first_borel_cantelli_eventually_notMem hsum] with ω hω
    have hX_nn : ∀ t, 0 ≤ X ω t := fun t ↦ by
      rcases hrem with ⟨q₀, hq₀⟩
      exact (queueAge_nonneg t ω q₀).trans (Finset.le_sup' (fun q ↦ queueAge t ω q) hq₀)
    have hX_step : ∀ t s, X ω (t + s) ≤ X ω t + (s : ℝ) := fun t s ↦ by
      rw [Finset.sup'_le_iff]; intro q hq
      linarith [queueAge_add_le t s ω q, Finset.le_sup' (fun q' ↦ queueAge t ω q') hq]
    have h_ev : ∀ᶠ ℓ : ℕ in Filter.atTop,
        X ω (winStart B (ℓ + 1)) - X ω (winStart B ℓ) ≤ (1 - (1 - ε) * f_k) * (winLen B ℓ : ℝ) ∨
          X ω (winStart B ℓ) < (winLen B ℓ : ℝ) * f_k := by
      filter_upwards [hω] with ℓ hℓ
      simp only [A_bad, Set.mem_inter_iff, mem_ofPred, not_and, not_lt] at hℓ
      by_cases hE : (winLen B ℓ : ℝ) * f_k ≤ X ω (winStart B ℓ)
      · exact Or.inl (hℓ hE)
      · exact Or.inr (not_le.mp hE)
    exact eventually_div_le_of_window_upper hB hf_nn hX_nn hX_step h_ev
  filter_upwards [ae_all_iff.mpr hm_ev] with ω hω δ hδ
  let r : ℕ := Nat.ceil (2 * f_k / δ)
  have hε_f : 1 / ((r : ℝ) + 1) * f_k ≤ δ / 2 := by
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h1 : 2 * f_k / δ ≤ (r : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by linarith)
    have h2 : 2 * f_k ≤ δ * ((r : ℝ) + 1) := by linarith [(div_le_iff₀ hδ).mp h1]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hr1_pos]
    linarith
  filter_upwards [hω r (δ / 2) (by linarith)] with t ht
  have hmax_le : max 0 (1 - (1 - 1 / ((r : ℝ) + 1)) * f_k) ≤
      groupRate p μ lam (fullGroups p μ lam) k + δ / 2 := by
    rw [groupRate_apply]
    change max 0 (1 - (1 - 1 / ((r : ℝ) + 1)) * f_k) ≤ max 0 (1 - f_k) + δ / 2
    have hcalc : 1 - (1 - 1 / ((r : ℝ) + 1)) * f_k =
        (1 - f_k) + 1 / ((r : ℝ) + 1) * f_k := by ring
    rw [hcalc]
    exact max_le (by linarith [le_max_left (0 : ℝ) (1 - f_k)])
      (by linarith [le_max_right (0 : ℝ) (1 - f_k)])
  linarith

private lemma mem_prefixUnion_iff {n : ℕ} :
    ∀ (gs : List (Finset (Fin n))) (k : ℕ) (u : Fin n),
      u ∈ prefixUnion gs k ↔ ∃ (j : ℕ) (_ : j < k) (hj : j < gs.length), u ∈ gs[j]
  | gs, 0, u => by simp
  | [], k + 1, u => by rw [prefixUnion_apply]; simp
  | S :: rest, k + 1, u => by
      have hsucc : prefixUnion (S :: rest) (k + 1) = S ∪ prefixUnion rest k := by
        rw [prefixUnion_apply, prefixUnion_apply, List.take_succ_cons, List.foldl_cons,
          Finset.empty_union]
        clear mem_prefixUnion_iff
        have hfold : ∀ (L : List (Finset (Fin n))) (A : Finset (Fin n)),
            L.foldl (· ∪ ·) A = A ∪ L.foldl (· ∪ ·) ∅ := fun L ↦ by
          induction L with
          | nil => intro A; simp
          | cons X xs ih =>
            intro A
            rw [List.foldl_cons, List.foldl_cons, Finset.empty_union, ih (A ∪ X), ih X,
              Finset.union_assoc]
        exact hfold _ S
      rw [hsucc, Finset.mem_union, mem_prefixUnion_iff rest k u]
      constructor
      · rintro (huS | ⟨j, hjk, hjl, huj⟩)
        · exact ⟨0, Nat.succ_pos k, by simp, huS⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hjk, by simp only [List.length_cons]; omega, huj⟩
      · rintro ⟨j, hjk, hjl, huj⟩
        cases j with
        | zero => exact Or.inl huj
        | succ j =>
          exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hjk,
            by simp only [List.length_cons] at hjl; omega, huj⟩

private lemma exists_getElem_of_mem_foldr_union' {n : ℕ} :
    ∀ (gs : List (Finset (Fin n))) {i : Fin n},
      i ∈ gs.foldr (· ∪ ·) ∅ → ∃ (k : ℕ) (hk : k < gs.length), i ∈ gs[k]
  | [], _, h => absurd h (Finset.notMem_empty _)
  | S :: rest, i, h => by
      rw [List.foldr_cons, Finset.mem_union] at h
      rcases h with hiS | hirest
      · exact ⟨0, Nat.zero_lt_succ _, hiS⟩
      · rcases exists_getElem_of_mem_foldr_union' rest hirest with ⟨k, hk, hik⟩
        exact ⟨k + 1, Nat.succ_lt_succ hk, hik⟩

private lemma fullGroups_getElem_subset_sdiff {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {k : ℕ} (hk : k < (fullGroups p μ lam).length) :
    (fullGroups p μ lam)[k] ⊆ Finset.univ \ prefixUnion (fullGroups p μ lam) k := by
  rcases groupClearRatio_fullGroups_eq_minClearRatio p
      (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hk with ⟨_, hget, _⟩
  rw [hget]
  exact nextBottleneckSet_subset p μ lam _ _

private lemma fullGroups_length_pos {n m : ℕ} (hn : 0 < n) (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) : 0 < (fullGroups p μ lam).length := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [fullGroups_apply, fullBottleneckPartition_of_nonempty p μ lam ∅ huniv, List.length_cons]
  exact Nat.succ_pos _

private lemma tendsto_of_sup_le_of_weighted_sum_ge {n : ℕ} {S : Finset (Fin n)}
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) {g : ℝ} {f : ℕ → Fin n → ℝ}
    (h_ub : ∀ δ > 0, ∀ᶠ t : ℕ in Filter.atTop, ∀ i ∈ S, f t i ≤ g + δ)
    (h_lb : ∀ δ > 0, ∀ᶠ t : ℕ in Filter.atTop,
      g * arrivalSum lam S - δ ≤ ∑ i ∈ S, lam i * f t i) :
    ∀ i₀ ∈ S, Filter.Tendsto (fun t : ℕ ↦ f t i₀) Filter.atTop (nhds g) := by
  intro i₀ hi₀
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := (η * lam i₀) / (2 * (1 + arrivalSum lam S))
  have hA_nn : 0 ≤ arrivalSum lam S := arrivalSum_nonneg (fun i ↦ (hlam i).le) S
  have hδ_pos : 0 < δ := by have := hlam i₀; positivity
  have hδ_lt : δ < η := by
    have hli : lam i₀ ≤ arrivalSum lam S := by
      rw [arrivalSum_apply]
      exact Finset.single_le_sum (fun i _ ↦ (hlam i).le) hi₀
    have hdenom : lam i₀ ≤ 2 * (1 + arrivalSum lam S) := by linarith
    have h1 : δ ≤ η / 2 := by
      dsimp only [δ]; rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hδ_mul : δ * (1 + arrivalSum lam S) / lam i₀ = η / 2 := by
    dsimp only [δ]; field_simp [(hlam i₀).ne', (by positivity : (0 : ℝ) < 1 + arrivalSum lam S).ne']
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (h_ub δ hδ_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (h_lb δ hδ_pos)
  refine ⟨max N₁ N₂, fun t ht ↦ ?_⟩
  have hub_t := hN₁ t ((le_max_left N₁ N₂).trans ht)
  have hlb_t := hN₂ t ((le_max_right N₁ N₂).trans ht)
  have hsum_erase : ∑ i ∈ S.erase i₀, lam i * f t i ≤
      (arrivalSum lam S - lam i₀) * (g + δ) := by
    calc ∑ i ∈ S.erase i₀, lam i * f t i
        ≤ ∑ i ∈ S.erase i₀, lam i * (g + δ) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hub_t i (Finset.mem_of_mem_erase hi)) (hlam i).le
      _ = (∑ i ∈ S.erase i₀, lam i) * (g + δ) := (Finset.sum_mul _ _ _).symm
      _ = (arrivalSum lam S - lam i₀) * (g + δ) := by
          rw [Finset.sum_erase_eq_sub hi₀, arrivalSum_apply]
  have hsplit : ∑ i ∈ S, lam i * f t i = lam i₀ * f t i₀ + ∑ i ∈ S.erase i₀, lam i * f t i :=
    (Finset.add_sum_erase S (fun i ↦ lam i * f t i) hi₀).symm
  have hlow_mul : lam i₀ * (g - f t i₀) ≤ δ * (1 + arrivalSum lam S) := by
    have h0 : 0 ≤ δ * lam i₀ := mul_nonneg hδ_pos.le (hlam i₀).le
    linarith
  have hlow : g - η < f t i₀ := by
    have h1 : g - f t i₀ ≤ η / 2 := by
      rw [← hδ_mul, le_div_iff₀ (hlam i₀), mul_comm]; exact hlow_mul
    linarith
  have hupp : f t i₀ < g + η := (hub_t i₀ hi₀).trans_lt (by linarith)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma firstGroup_weighted_sum_lower_bound_ae {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    (hk : 0 < (fullGroups p μ lam).length)
    (hf_lt : groupClearRatio p μ lam (fullGroups p μ lam) 0 < 1) :
    ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ δ > 0, ∀ᶠ t : ℕ in Filter.atTop,
      groupRate p μ lam (fullGroups p μ lam) 0 * arrivalSum lam (fullGroups p μ lam)[0] - δ ≤
        (∑ i ∈ (fullGroups p μ lam)[0], lam i * queueAge t ω i) / (t : ℝ) := by
  have hn : 0 < n := pos_of_lt_fullGroups_length p μ lam hk
  rcases groupClearRatio_fullGroups_eq_minClearRatio p
      (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hk with ⟨_, hget, _⟩
  rw [prefixUnion_zero, Finset.sdiff_empty] at hget
  let S₀ : Finset (Fin n) := (fullGroups p μ lam)[0]
  let f₀ : ℝ := groupClearRatio p μ lam (fullGroups p μ lam) 0
  have hf₀_eq : f₀ = clearRatio p μ lam ∅ S₀ := by
    dsimp only [f₀]; rw [groupClearRatio_of_lt p μ lam _ hk, prefixUnion_zero]
  have hf₀_eq' : f₀ = clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) := by
    rw [hf₀_eq]; dsimp only [S₀]; rw [hget]
  have hf₀_nn : 0 ≤ f₀ := by
    rw [hf₀_eq]; exact clearRatio_nonneg p (fun j ↦ hvalid.μ_nonneg j)
      (fun i ↦ (hvalid.lam_pos i).le) _ _
  have hA_nn : 0 ≤ arrivalSum lam S₀ := arrivalSum_nonneg (fun i ↦ (hvalid.lam_pos i).le) S₀
  have hm_ev : ∀ r : ℕ, ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ᶠ t : ℕ in Filter.atTop,
      (1 - (1 + 1 / ((r : ℝ) + 1)) * f₀) * arrivalSum lam S₀ ≤
        (∑ i ∈ S₀, lam i * queueAge t ω i) / (t : ℝ) := fun r ↦ by
    let ε : ℝ := 1 / ((r : ℝ) + 1)
    obtain ⟨A, _, B, hB, hbound⟩ :=
      queueAge_weighted_sum_firstGroup_lower_bound p hvalid hn (by positivity : 0 < ε)
    let bad : ℕ → Set (QueueSampleSpace n m) := fun t ↦
      {ω | ∑ i ∈ S₀, lam i * queueAge t ω i < (1 - (1 + ε) * f₀) * (t : ℝ) * arrivalSum lam S₀}
    have hsum : Summable (fun t : ℕ ↦ (queueMeasure p μ lam).real (bad t)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_)
        (summable_const_mul_exp_neg (C₁ := A) hB)
      dsimp only [bad]; rw [hf₀_eq']; dsimp only [S₀]; rw [hget]
      exact hbound t
    filter_upwards [first_borel_cantelli_eventually_notMem hsum] with ω hω
    filter_upwards [hω, Filter.eventually_ge_atTop 1] with t ht ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hge : (1 - (1 + ε) * f₀) * (t : ℝ) * arrivalSum lam S₀ ≤
        ∑ i ∈ S₀, lam i * queueAge t ω i := by
      simpa only [bad, mem_ofPred, not_lt] using ht
    rw [le_div_iff₀ ht_pos]
    linarith
  filter_upwards [ae_all_iff.mpr hm_ev] with ω hω δ hδ
  let r : ℕ := Nat.ceil (f₀ * arrivalSum lam S₀ / δ)
  have hε_bd : 1 / ((r : ℝ) + 1) * f₀ * arrivalSum lam S₀ ≤ δ := by
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h1 : f₀ * arrivalSum lam S₀ / δ ≤ (r : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
    have h2 : f₀ * arrivalSum lam S₀ ≤ δ * ((r : ℝ) + 1) := by linarith [(div_le_iff₀ hδ).mp h1]
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hr1_pos]
    linarith
  filter_upwards [hω r] with t ht
  have hrate_le : groupRate p μ lam (fullGroups p μ lam) 0 * arrivalSum lam S₀ - δ ≤
      (1 - (1 + 1 / ((r : ℝ) + 1)) * f₀) * arrivalSum lam S₀ := by
    rw [groupRate_apply]
    change max 0 (1 - f₀) * arrivalSum lam S₀ - δ ≤
      (1 - (1 + 1 / ((r : ℝ) + 1)) * f₀) * arrivalSum lam S₀
    have hsplit : (1 - (1 + 1 / ((r : ℝ) + 1)) * f₀) * arrivalSum lam S₀ =
        (1 - f₀) * arrivalSum lam S₀ - 1 / ((r : ℝ) + 1) * f₀ * arrivalSum lam S₀ := by ring
    rw [hsplit, max_eq_right (by linarith : 0 ≤ 1 - f₀)]
    linarith
  exact hrate_le.trans ht

private lemma succGroup_weighted_sum_lower_bound_ae {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s + 1 < (fullGroups p μ lam).length)
    (hf_lt : groupClearRatio p μ lam (fullGroups p μ lam) (s + 1) < 1)
    (h_ih : ∀ j < s + 1, (hj : j < (fullGroups p μ lam).length) →
      ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ u ∈ (fullGroups p μ lam)[j],
        Filter.Tendsto (fun t : ℕ ↦ queueAge t ω u / (t : ℝ)) Filter.atTop
          (nhds (groupRate p μ lam (fullGroups p μ lam) j))) :
    ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ δ > 0, ∀ᶠ t : ℕ in Filter.atTop,
      groupRate p μ lam (fullGroups p μ lam) (s + 1) *
          arrivalSum lam (fullGroups p μ lam)[s + 1] - δ ≤
        (∑ i ∈ (fullGroups p μ lam)[s + 1], lam i * queueAge t ω i) / (t : ℝ) := by
  have hn : 0 < n := pos_of_lt_fullGroups_length p μ lam hs
  have hU : (prefixUnion (fullGroups p μ lam) (s + 1)).Nonempty :=
    prefixUnion_fullGroups_nonempty p μ lam hs
  have hS : (fullGroups p μ lam)[s + 1].Nonempty := fullGroups_getElem_nonempty p μ lam hs
  have hrem := (groupClearRatio_fullGroups_eq_minClearRatio p
    (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hs).1
  let U : Finset (Fin n) := prefixUnion (fullGroups p μ lam) (s + 1)
  let S : Finset (Fin n) := (fullGroups p μ lam)[s + 1]
  let lam_n : ℝ := lam ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hlam_n_pos : 0 < lam_n := hvalid.lam_pos _
  let gs := fullGroups p μ lam
  let g_s : ℝ := groupRate p μ lam gs s
  let g_succ : ℝ := groupRate p μ lam gs (s + 1)
  have hf_s_lt : groupClearRatio p μ lam gs s < groupClearRatio p μ lam gs (s + 1) :=
    groupClearRatio_fullGroups_lt_succ p (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hs
  have hg_lt : g_succ < g_s := by
    dsimp only [g_succ, g_s]; rw [groupRate_apply, groupRate_apply]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  let η : ℝ := (g_s - g_succ) / 3
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have h_ih_all : ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ j ∈ Finset.range (s + 1),
      ∀ (hj : j < gs.length), ∀ u ∈ gs[j],
        Filter.Tendsto (fun t : ℕ ↦ queueAge t ω u / (t : ℝ)) Filter.atTop
          (nhds (groupRate p μ lam gs j)) := by
    refine (Filter.eventually_all_finset (Finset.range (s + 1))).mpr fun j hj ↦ ?_
    have hj_s : j < s + 1 := Finset.mem_range.mp hj
    have hj_len : j < gs.length := hj_s.trans hs
    filter_upwards [h_ih j hj_s hj_len] with ω hω _ u hu
    exact hω u hu
  have h_sep_ae : ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ᶠ t : ℕ in Filter.atTop,
      η * (t : ℝ) ≤ U.inf' hU (fun u ↦ queueAge t ω u) - S.sup' hS (fun i ↦ queueAge t ω i) := by
    filter_upwards [h_ih_all, eventually_sup_sdiff_prefixUnion_div_le p hvalid hs] with
      ω hω_ih hω_ub
    have hU_ev : ∀ u ∈ U, ∀ᶠ t : ℕ in Filter.atTop, (g_s - η) * (t : ℝ) ≤ queueAge t ω u := by
      intro u hu
      obtain ⟨j, hj_lt, hj_len, huj⟩ := (mem_prefixUnion_iff gs (s + 1) u).mp hu
      have hgj_ge : g_s ≤ groupRate p μ lam gs j := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hj_s | rfl
        · have hfj_lt := groupClearRatio_fullGroups_lt_of_lt p (fun q ↦ hvalid.μ_nonneg q)
            (fun q ↦ hvalid.lam_pos q) hj_s (Nat.lt_of_succ_lt hs)
          have hfs_lt1 : groupClearRatio p μ lam gs s < 1 := hf_s_lt.trans hf_lt
          have hfj_lt1 : groupClearRatio p μ lam gs j < 1 := hfj_lt.trans hfs_lt1
          dsimp only [g_s]; rw [groupRate_apply, groupRate_apply,
            max_eq_right (by linarith), max_eq_right (by linarith)]
          linarith
        · exact le_rfl
      obtain ⟨N, hN⟩ :=
        Metric.tendsto_atTop.mp (hω_ih j (Finset.mem_range.mpr hj_lt) hj_len u huj) η hη_pos
      filter_upwards [Filter.eventually_ge_atTop (max N 1)] with t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans ht)
      have hdist := hN t ((le_max_left N 1).trans ht)
      rw [Real.dist_eq, abs_lt] at hdist
      have hdiv : g_s - η ≤ queueAge t ω u / (t : ℝ) := by linarith
      exact (le_div_iff₀ ht_pos).mp hdiv
    have hU_all : ∀ᶠ t : ℕ in Filter.atTop,
        (g_s - η) * (t : ℝ) ≤ U.inf' hU (fun u ↦ queueAge t ω u) := by
      filter_upwards [(Filter.eventually_all_finset U).mpr hU_ev] with t ht
      exact (Finset.le_inf'_iff hU _).mpr ht
    have hS_sub : S ⊆ Finset.univ \ U := fullGroups_getElem_subset_sdiff p hvalid hs
    have hS_all : ∀ᶠ t : ℕ in Filter.atTop,
        S.sup' hS (fun i ↦ queueAge t ω i) ≤ (g_succ + η) * (t : ℝ) := by
      filter_upwards [hω_ub η hη_pos, Filter.eventually_ge_atTop 1] with t ht ht1
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      have hsup_le : S.sup' hS (fun i ↦ queueAge t ω i) ≤
          (Finset.univ \ U).sup' hrem (fun q ↦ queueAge t ω q) :=
        Finset.sup'_le hS _ fun i hi ↦ Finset.le_sup' (fun q ↦ queueAge t ω q) (hS_sub hi)
      exact hsup_le.trans ((div_le_iff₀ ht_pos).mp ht)
    filter_upwards [hU_all, hS_all] with t htU htS
    dsimp only [η] at htU htS ⊢
    linarith
  let ε_fn : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 1)
  let B_fn : ℕ → ℕ := fun r ↦ (Nat.ceil (6 / ε_fn r)) ^ (n - 1)
  have hm_ev : ∀ r : ℕ, ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ᶠ ℓ : ℕ in Filter.atTop,
      ω ∉ ({ω' : QueueSampleSpace n m | 2 * (winLen (B_fn r) ℓ : ℝ) / lam_n ≤
          U.inf' hU (fun u ↦ queueAge (winStart (B_fn r) ℓ) ω' u) -
            S.sup' hS (fun i ↦ queueAge (winStart (B_fn r) ℓ) ω' i)} ∩
        {ω' : QueueSampleSpace n m | (∑ i ∈ S, lam i * queueAge (winStart (B_fn r) (ℓ + 1)) ω' i) -
            (∑ i ∈ S, lam i * queueAge (winStart (B_fn r) ℓ) ω' i) <
          (1 - (1 + ε_fn r) * groupClearRatio p μ lam gs (s + 1)) *
            (winLen (B_fn r) ℓ : ℝ) * arrivalSum lam S}) := fun r ↦ by
    let ε : ℝ := ε_fn r
    let B : ℕ := B_fn r
    have hB : 0 < B := pow_pos (Nat.ceil_pos.mpr (by dsimp only [ε, ε_fn]; positivity)) _
    obtain ⟨A, _, B', hB', hbound⟩ := queueAge_weighted_sum_group_lower_bound_fullGroups
      p hvalid hs (by dsimp only [ε, ε_fn]; positivity : 0 < ε)
    let bad : ℕ → Set (QueueSampleSpace n m) := fun ℓ ↦
      {ω' | 2 * (winLen B ℓ : ℝ) / lam_n ≤
          U.inf' hU (fun u ↦ queueAge (winStart B ℓ) ω' u) -
            S.sup' hS (fun i ↦ queueAge (winStart B ℓ) ω' i)} ∩
        {ω' | (∑ i ∈ S, lam i * queueAge (winStart B (ℓ + 1)) ω' i) -
            (∑ i ∈ S, lam i * queueAge (winStart B ℓ) ω' i) <
          (1 - (1 + ε) * groupClearRatio p μ lam gs (s + 1)) * (winLen B ℓ : ℝ) *
            arrivalSum lam S}
    have hsum : Summable (fun ℓ : ℕ ↦ (queueMeasure p μ lam).real (bad ℓ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun ℓ ↦ ?_)
        (summable_const_mul_exp_neg (C₁ := A) hB')
      have hb := hbound (winStart B ℓ) (winLen B ℓ)
      dsimp only at hb
      rw [← winStart_succ B ℓ] at hb
      have hℓ_le : (ℓ : ℝ) ≤ (winLen B ℓ : ℝ) := by
        exact_mod_cast Nat.le_trans (Nat.le_succ ℓ) (Nat.le_mul_of_pos_right (ℓ + 1) hB)
      have hexp_le : Real.exp (-B' * (winLen B ℓ : ℝ)) ≤ Real.exp (-B' * (ℓ : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact hb.trans (mul_le_mul_of_nonneg_left hexp_le (by linarith))
    exact first_borel_cantelli_eventually_notMem hsum
  filter_upwards [h_sep_ae, ae_all_iff.mpr hm_ev] with ω hsep hbad δ hδ
  have hA_nn : 0 ≤ arrivalSum lam S := arrivalSum_nonneg (fun i ↦ (hvalid.lam_pos i).le) S
  have hA_pos : 0 < arrivalSum lam S := arrivalSum_pos hvalid.lam_pos hS
  let f_succ : ℝ := groupClearRatio p μ lam gs (s + 1)
  have hf_succ_nn : 0 ≤ f_succ := by
    dsimp only [f_succ]; rw [groupClearRatio_of_lt p μ lam _ hs]
    exact clearRatio_nonneg p (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ (hvalid.lam_pos i).le) _ _
  let r : ℕ := Nat.ceil (2 * f_succ * arrivalSum lam S / δ)
  let ε : ℝ := ε_fn r
  let B : ℕ := B_fn r
  have hB : 0 < B := pow_pos (Nat.ceil_pos.mpr (by dsimp only [ε, ε_fn]; positivity)) _
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hsep
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp (hbad r)
  let L₀ : ℕ := max (max T₁ L₂) (max 1 (Nat.ceil (4 / (η * lam_n)) + 1))
  have hZ_ev : ∀ᶠ ℓ : ℕ in Filter.atTop,
      (1 - (1 + ε) * f_succ) * (winLen B ℓ : ℝ) * arrivalSum lam S ≤
        (∑ i ∈ S, lam i * queueAge (winStart B (ℓ + 1)) ω i) -
          (∑ i ∈ S, lam i * queueAge (winStart B ℓ) ω i) := by
    refine Filter.eventually_atTop.mpr ⟨L₀, fun ℓ hℓ ↦ ?_⟩
    have hT₁_le : T₁ ≤ winStart B ℓ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (hℓ.trans (le_winStart hB ℓ))
    have hL₂_le : L₂ ≤ ℓ := ((le_max_right _ _).trans (le_max_left _ _)).trans hℓ
    have h1_le : 1 ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ
    have hceil_le : (Nat.ceil (4 / (η * lam_n)) + 1 : ℕ) ≤ ℓ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hℓ
    have hsep_ℓ : 2 * (winLen B ℓ : ℝ) / lam_n ≤
        U.inf' hU (fun u ↦ queueAge (winStart B ℓ) ω u) -
          S.sup' hS (fun i ↦ queueAge (winStart B ℓ) ω i) := by
      have h1 := hT₁ (winStart B ℓ) hT₁_le
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr h1_le
      have hW_pos : 0 < (winStart B ℓ : ℝ) := Nat.cast_pos.mpr (h1_le.trans (le_winStart hB ℓ))
      have h2 : 4 / (η * lam_n) ≤ (ℓ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hceil_le)
      have h3 : 4 / lam_n ≤ η * (ℓ : ℝ) := by
        have h4 : 4 ≤ η * lam_n * (ℓ : ℝ) := by
          linarith [(div_le_iff₀ (mul_pos hη_pos hlam_n_pos)).mp h2]
        rw [div_le_iff₀ hlam_n_pos]; linarith
      have h4 : 2 * ((winLen B ℓ : ℝ) / (winStart B ℓ : ℝ)) / lam_n ≤ η := by
        rw [winLen_div_winStart hB h1_le, show 2 * (2 / (ℓ : ℝ)) / lam_n =
          (4 / lam_n) / (ℓ : ℝ) by ring, div_le_iff₀ hℓ_pos]
        exact h3
      have h5 : 2 * (winLen B ℓ : ℝ) / lam_n ≤ η * (winStart B ℓ : ℝ) := by
        have := mul_le_mul_of_nonneg_right h4 hW_pos.le
        rwa [show 2 * ((winLen B ℓ : ℝ) / (winStart B ℓ : ℝ)) / lam_n * (winStart B ℓ : ℝ) =
          2 * (winLen B ℓ : ℝ) / lam_n by field_simp [hW_pos.ne']] at this
      exact h5.trans h1
    have hnot := hL₂ ℓ hL₂_le
    simp only [Set.mem_inter_iff, mem_ofPred, not_and, not_lt] at hnot
    exact hnot hsep_ℓ
  let Z : ℕ → ℝ := fun t ↦ ∑ i ∈ S, lam i * queueAge t ω i
  have hZ_nn : ∀ t, 0 ≤ Z t := fun t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvalid.lam_pos i).le (queueAge_nonneg t ω i)
  have hZ_step : ∀ t u, Z (t + u) ≤ Z t + (u : ℝ) * arrivalSum lam S := fun t u ↦ by
    dsimp only [Z]; rw [arrivalSum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (queueAge_add_le t u ω i) (hvalid.lam_pos i).le
    linarith
  have hZ_lb := eventually_div_ge_of_window_lower hB hA_nn hZ_nn hZ_step hZ_ev (δ / 2) (by linarith)
  have hε_bd : ε * f_succ * arrivalSum lam S ≤ δ / 2 := by
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h1 : 2 * f_succ * arrivalSum lam S / δ ≤ (r : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by linarith)
    have h2 : 2 * f_succ * arrivalSum lam S ≤ δ * ((r : ℝ) + 1) := by
      linarith [(div_le_iff₀ hδ).mp h1]
    dsimp only [ε, ε_fn]; rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hr1_pos]
    linarith
  filter_upwards [hZ_lb] with t ht
  have hg_eq : g_succ = 1 - f_succ := by
    dsimp only [g_succ, f_succ]; rw [groupRate_apply]; exact max_eq_right (by linarith)
  have hmul_eq : (1 - (1 + ε) * f_succ) * arrivalSum lam S =
      g_succ * arrivalSum lam S - ε * f_succ * arrivalSum lam S := by rw [hg_eq]; ring
  change g_succ * arrivalSum lam S - δ ≤ Z t / (t : ℝ)
  change (1 - (1 + ε) * f_succ) * arrivalSum lam S - δ / 2 ≤ Z t / (t : ℝ) at ht
  linarith

private lemma tendsto_queueAge_div_groupRate_fullGroups_ae {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam) :
    ∀ (k : ℕ) (hk : k < (fullGroups p μ lam).length),
      ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ i ∈ (fullGroups p μ lam)[k],
        Filter.Tendsto (fun t : ℕ ↦ queueAge t ω i / (t : ℝ)) Filter.atTop
          (nhds (groupRate p μ lam (fullGroups p μ lam) k)) := by
  intro k
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro hk
  by_cases hf1 : 1 ≤ groupClearRatio p μ lam (fullGroups p μ lam) k
  · have hg0 : groupRate p μ lam (fullGroups p μ lam) k = 0 := by
      rw [groupRate_apply]; exact max_eq_left (by linarith)
    have hsub := fullGroups_getElem_subset_sdiff p hvalid hk
    filter_upwards [eventually_sup_sdiff_prefixUnion_div_le p hvalid hk] with ω hω i hi
    rw [hg0, Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω (δ / 2) (by linarith))
    refine ⟨max N 1, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_right N 1).trans ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hub : queueAge t ω i / (t : ℝ) ≤ δ / 2 := by
      have hsup := Finset.le_sup' (fun q ↦ queueAge t ω q) (hsub hi)
      have hdiv := div_le_div_of_nonneg_right hsup ht_pos.le
      have hbd := hN t ((le_max_left N 1).trans ht)
      rw [hg0, zero_add] at hbd
      exact hdiv.trans hbd
    have hnn : 0 ≤ queueAge t ω i / (t : ℝ) := div_nonneg (queueAge_nonneg t ω i) ht_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · push Not at hf1
    have h_ub_ae := eventually_sup_sdiff_prefixUnion_div_le p hvalid hk
    have h_lb_ae : ∀ᵐ ω ∂(queueMeasure p μ lam), ∀ δ > 0, ∀ᶠ t : ℕ in Filter.atTop,
        groupRate p μ lam (fullGroups p μ lam) k *
            arrivalSum lam (fullGroups p μ lam)[k] - δ ≤
          (∑ i ∈ (fullGroups p μ lam)[k], lam i * queueAge t ω i) / (t : ℝ) := by
      cases k with
      | zero => exact firstGroup_weighted_sum_lower_bound_ae p hvalid hk hf1
      | succ s => exact succGroup_weighted_sum_lower_bound_ae p hvalid hk hf1 ih
    have hsub := fullGroups_getElem_subset_sdiff p hvalid hk
    filter_upwards [h_ub_ae, h_lb_ae] with ω hω_ub hω_lb
    refine tendsto_of_sup_le_of_weighted_sum_ge hvalid.lam_pos
      (f := fun t i ↦ queueAge t ω i / (t : ℝ)) (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
    · filter_upwards [hω_ub δ hδ, Filter.eventually_ge_atTop 1] with t ht ht1 i hi
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      exact (div_le_div_of_nonneg_right
        (Finset.le_sup' (fun q ↦ queueAge t ω q) (hsub hi)) ht_pos.le).trans ht
    · filter_upwards [hω_lb δ hδ] with t ht
      simpa only [mul_div_assoc', ← Finset.sum_div] using ht

/-- **Almost Sure Asymptotic Convergence (Theorem 4.1):** for any fixed strategy profile
`p` and valid system parameters `(μ, lam)`, almost surely every queue `i : Fin n` has asymptotic
aging rate `queueAge t ω i / t → patientRate p μ lam i`. -/
theorem tendsto_queueAge_div_patientRate_ae {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam) :
    ∀ᵐ ω ∂(queueMeasure p μ lam),
      ∀ i : Fin n,
        Filter.Tendsto (fun t : ℕ ↦ queueAge t ω i / (t : ℝ))
          Filter.atTop (nhds (patientRate p μ lam i)) := by
  have hall : ∀ᵐ ω ∂(queueMeasure p μ lam),
      ∀ (k : ℕ) (hk : k < (fullGroups p μ lam).length), ∀ i ∈ (fullGroups p μ lam)[k],
        Filter.Tendsto (fun t : ℕ ↦ queueAge t ω i / (t : ℝ)) Filter.atTop
          (nhds (groupRate p μ lam (fullGroups p μ lam) k)) := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k < (fullGroups p μ lam).length
    · filter_upwards [tendsto_queueAge_div_groupRate_fullGroups_ae p hvalid k hk] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall fun ω hk' ↦ absurd hk' hk
  have hsup := (pairwise_disjoint_and_sup_fullBottleneckPartition p μ lam ∅ Finset.univ).2
  rw [← fullGroups_apply] at hsup
  filter_upwards [hall] with ω hω i
  have hi_mem : i ∈ (fullGroups p μ lam).foldr (· ∪ ·) ∅ := hsup.symm ▸ Finset.mem_univ i
  obtain ⟨k, hk, hik⟩ := exists_getElem_of_mem_foldr_union' (fullGroups p μ lam) hi_mem
  rw [patientRate_eq_groupRate_fullGroups p (fun j ↦ hvalid.μ_nonneg j)
    (fun j ↦ hvalid.lam_pos j) hk hik]
  exact hω k hk i hik

/-! ### Patient queuing game cost and Nash equilibrium equivalence -/

/-- Queue `i` has almost sure asymptotic aging rate `c` under `(p, μ, lam)` when
`queueAge t ω i / t → c` almost surely under `queueMeasure p μ lam`. -/
def HasAsymptoticAgingRate {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (c : ℝ) : Prop :=
  ∀ᵐ ω ∂(queueMeasure p μ lam),
    Filter.Tendsto (fun t : ℕ ↦ queueAge t ω i / (t : ℝ)) Filter.atTop (nhds c)

theorem hasAsymptoticAgingRate_def {n m : ℕ} :
    @HasAsymptoticAgingRate n m = fun p μ lam i c ↦
      ∀ᵐ ω ∂(queueMeasure p μ lam),
        Filter.Tendsto (fun t : ℕ ↦ queueAge t ω i / (t : ℝ)) Filter.atTop (nhds c) := by rfl

@[simp] theorem hasAsymptoticAgingRate_iff {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} {i : Fin n} {c : ℝ} :
    HasAsymptoticAgingRate p μ lam i c ↔
      ∀ᵐ ω ∂(queueMeasure p μ lam),
        Filter.Tendsto (fun t : ℕ ↦ queueAge t ω i / (t : ℝ)) Filter.atTop (nhds c) := by rfl

/-- Almost sure asymptotic aging rates under `(p, μ, lam)` are uniquely given by
`patientRate p μ lam i`. -/
theorem hasAsymptoticAgingRate_iff_eq_patientRate {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    (i : Fin n) (c : ℝ) :
    HasAsymptoticAgingRate p μ lam i c ↔ c = patientRate p μ lam i := by
  rw [hasAsymptoticAgingRate_iff]
  constructor
  · intro hc
    obtain ⟨ω, hωc, hωr⟩ :=
      (hc.and (tendsto_queueAge_div_patientRate_ae p hvalid)).exists
    exact tendsto_nhds_unique hωc (hωr i)
  · rintro rfl
    filter_upwards [tendsto_queueAge_div_patientRate_ae p hvalid] with ω hω
    exact hω i

/-- Pure Nash equilibrium condition in the patient queuing game defined directly by almost sure
asymptotic aging limits. -/
def IsPatientGameNash {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (p : StrategyProfile n m) : Prop :=
  ∀ (i : Fin n) (q : Convexity.StdSimplex ℝ (Fin m)) (c_p c_q : ℝ),
    HasAsymptoticAgingRate p μ lam i c_p →
    HasAsymptoticAgingRate (Function.update p i q) μ lam i c_q →
    c_p ≤ c_q

theorem isPatientGameNash_def {n m : ℕ} :
    @IsPatientGameNash n m = fun μ lam p ↦
      ∀ (i : Fin n) (q : Convexity.StdSimplex ℝ (Fin m)) (c_p c_q : ℝ),
        HasAsymptoticAgingRate p μ lam i c_p →
        HasAsymptoticAgingRate (Function.update p i q) μ lam i c_q →
        c_p ≤ c_q := by rfl

@[simp] theorem isPatientGameNash_iff {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {p : StrategyProfile n m} :
    IsPatientGameNash μ lam p ↔
      ∀ (i : Fin n) (q : Convexity.StdSimplex ℝ (Fin m)) (c_p c_q : ℝ),
        HasAsymptoticAgingRate p μ lam i c_p →
        HasAsymptoticAgingRate (Function.update p i q) μ lam i c_q →
        c_p ≤ c_q := by rfl

/-- Under valid system parameters, Nash equilibria of the asymptotic aging-limit game coincide
with Nash equilibria for `patientRate`. -/
theorem isPatientGameNash_iff_isPatientRateNash {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hvalid : IsValidSystemParams μ lam) (p : StrategyProfile n m) :
    IsPatientGameNash μ lam p ↔ IsPatientRateNash μ lam p := by
  rw [isPatientGameNash_iff, isPatientRateNash_iff]
  constructor
  · intro h i q
    exact h i q (patientRate p μ lam i) (patientRate (Function.update p i q) μ lam i)
      ((hasAsymptoticAgingRate_iff_eq_patientRate p hvalid i _).mpr rfl)
      ((hasAsymptoticAgingRate_iff_eq_patientRate (Function.update p i q) hvalid i _).mpr rfl)
  · intro h i q c_p c_q hp hq
    rw [(hasAsymptoticAgingRate_iff_eq_patientRate p hvalid i c_p).mp hp,
      (hasAsymptoticAgingRate_iff_eq_patientRate (Function.update p i q) hvalid i c_q).mp hq]
    exact h i q

/-- Under standing parameter validity and `0 < m`, the patient queuing game admits a pure Nash
equilibrium. -/
theorem IsValidSystemParams.exists_isPatientGameNash {n m : ℕ} (hm : 0 < m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam) :
    ∃ p : StrategyProfile n m, IsPatientGameNash μ lam p := by
  obtain ⟨p, hp⟩ := hvalid.exists_isPatientRateNash hm
  exact ⟨p, (isPatientGameNash_iff_isPatientRateNash hvalid p).mpr hp⟩

/-! ### Pathwise equilibrium stability (Corollary 5.2, Theorem 1.2) -/

/-- Under valid system parameters, the queuing process is pathwise stable (`IsQueueStable`) if
and only if `patientRate p μ lam i = 0` for every queue `i`. -/
theorem isQueueStable_iff_patientRate_eq_zero {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam) :
    IsQueueStable p μ lam ↔ ∀ i : Fin n, patientRate p μ lam i = 0 := by
  rw [isQueueStable_iff, isStableProcess_iff]
  refine forall_congr' fun i ↦ ?_
  change HasAsymptoticAgingRate p μ lam i 0 ↔ patientRate p μ lam i = 0
  rw [hasAsymptoticAgingRate_iff_eq_patientRate p hvalid i 0, eq_comm]

/-- **Pathwise Price of Anarchy Stability (Corollary 5.2, Theorem 1.2, `≤`
majorization):** if `0 < n`, `0 < m`, `(μ, lam)` is valid, `p` is a pure Nash equilibrium of the
patient queuing game, and `(e / (e - 1)) * arrivalPrefixSum lam k ≤ serverPrefixSum μ k` for all
`1 ≤ k ≤ n`, then `IsQueueStable p μ lam`. -/
theorem isQueueStable_of_isPatientGameNash_of_e_majorizes_le {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {p : StrategyProfile n m} (hnash : IsPatientGameNash μ lam p)
    (hmaj : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum lam k ≤ serverPrefixSum μ k) :
    IsQueueStable p μ lam :=
  (isQueueStable_iff_patientRate_eq_zero p hvalid).mpr
    (patientRate_eq_zero_of_isPatientRateNash_of_e_majorizes_le hn hm hvalid
      ((isPatientGameNash_iff_isPatientRateNash hvalid p).mp hnash) hmaj)

/-- **Pathwise Price of Anarchy Stability (Corollary 5.2, Theorem 1.2, strict
majorization):** strict `e / (e - 1)` majorization implies `IsQueueStable p μ lam` at every pure
Nash equilibrium of the patient queuing game. -/
theorem isQueueStable_of_isPatientGameNash_of_e_majorizes {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {p : StrategyProfile n m} (hnash : IsPatientGameNash μ lam p)
    (hmaj : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum lam k < serverPrefixSum μ k) :
    IsQueueStable p μ lam :=
  isQueueStable_of_isPatientGameNash_of_e_majorizes_le hn hm hvalid hnash
    fun k hk1 hkn ↦ (hmaj k hk1 hkn).le

/-! ### Strong stability (Theorem 4.4) and critical boundary counterexamples -/

private lemma queueAge_eq_evalAge {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueAge t ω i = evalAge 0 queueRoute queueCoin (fun s ω' k ↦ queueStepGap s k ω') t ω i := by
  rw [queueAge_def, evalAge_def, queueTimestamp_def]

/-- **Strong stability (Theorem 4.4, sharp `fullGroups` remaining-pool form):** if
`k < (fullGroups p μ lam).length` and `1 < groupClearRatio p μ lam (fullGroups p μ lam) k`, then
for every `r ≥ 0` and every queue `i ∈ Finset.univ \ prefixUnion (fullGroups p μ lam) k`, the
`r`-th moments of `queueAge t ω i` are integrable and uniformly bounded in `t`. -/
theorem isStronglyStable_of_fullGroups_one_lt {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {k : ℕ} (hk : k < (fullGroups p μ lam).length)
    (hgt : 1 < groupClearRatio p μ lam (fullGroups p μ lam) k) :
    ∀ (r : ℝ), 0 ≤ r → ∀ i ∈ Finset.univ \ prefixUnion (fullGroups p μ lam) k,
      ∃ C : ℝ, ∀ t : ℕ,
        Integrable (fun ω ↦ (queueAge t ω i) ^ r) (queueMeasure p μ lam) ∧
          ∫ ω, (queueAge t ω i) ^ r ∂(queueMeasure p μ lam) ≤ C := by
  have hrem := (groupClearRatio_fullGroups_eq_minClearRatio p
    (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hk).1
  let f_k : ℝ := groupClearRatio p μ lam (fullGroups p μ lam) k
  let ε : ℝ := min (1 / 2) ((f_k - 1) / (2 * f_k))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h_gt : 1 < (1 - ε) * f_k := by
    have h2 : ε * f_k ≤ (f_k - 1) / 2 := by
      calc ε * f_k ≤ ((f_k - 1) / (2 * f_k)) * f_k :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = (f_k - 1) / 2 := by field_simp [show f_k ≠ 0 by linarith]
    nlinarith [show (1 - ε) * f_k = f_k - ε * f_k by ring]
  let B_step : ℕ := (Nat.ceil (6 / ε)) ^ (n - 1)
  have hB_pos : 0 < B_step := pow_pos (Nat.ceil_pos.mpr (by positivity)) _
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := queueAge_max_window_upper_bound_cond p hvalid hk hε_pos
  have hres := isStronglyStableProcess_subset_of_window_tail_bound
    (isAdaptedQueuingSystem_queueSampleSpace p μ lam)
    (fun i ↦ ⟨hvalid.lam_pos i, (hvalid.lam_lt_one i).le⟩)
    hrem hB_pos hε_pos hε_lt h_gt ⟨zero_lt_one, le_rfl⟩
    ⟨C₁, hC₁, C₂, hC₂, fun t a E₀ hE₀_meas hE₀_cond ↦ by
      simp only [Real.rpow_one]
      simp only [← queueAge_eq_evalAge] at hE₀_cond ⊢
      exact hbound t a E₀ hE₀_meas hE₀_cond⟩
  intro r hr i hi
  simpa only [← queueAge_eq_evalAge] using hres r hr i hi

/-- **Strong stability (Theorem 4.4, group-membership corollary):** every queue
`i ∈ (fullGroups p μ lam)[k]` is strongly stable whenever
`1 < groupClearRatio p μ lam (fullGroups p μ lam) k`. -/
theorem isStronglyStable_mem_fullGroups_of_one_lt {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {k : ℕ} (hk : k < (fullGroups p μ lam).length)
    (hgt : 1 < groupClearRatio p μ lam (fullGroups p μ lam) k) :
    ∀ (r : ℝ), 0 ≤ r → ∀ i ∈ (fullGroups p μ lam)[k],
      ∃ C : ℝ, ∀ t : ℕ,
        Integrable (fun ω ↦ (queueAge t ω i) ^ r) (queueMeasure p μ lam) ∧
          ∫ ω, (queueAge t ω i) ^ r ∂(queueMeasure p μ lam) ≤ C := by
  intro r hr i hi
  exact isStronglyStable_of_fullGroups_one_lt p hvalid hk hgt r hr i
    (fullGroups_getElem_subset_sdiff p hvalid hk hi)

/-- **Global strong stability (`1 < groupClearRatio ... fullGroups 0`):** if `0 < n`, `(μ, lam)`
is valid, and the minimum clearance ratio `groupClearRatio p μ lam (fullGroups p μ lam) 0` strictly
exceeds `1`, then the entire queuing system is strongly stable (`IsQueueStronglyStable p μ lam`). -/
theorem isQueueStronglyStable_of_one_lt_minClearRatio {n m : ℕ} (hn : 0 < n)
    (p : StrategyProfile n m) {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hvalid : IsValidSystemParams μ lam)
    (hgt : 1 < groupClearRatio p μ lam (fullGroups p μ lam) 0) :
    IsQueueStronglyStable p μ lam := by
  rw [isQueueStronglyStable_iff, isStronglyStableProcess_iff]
  intro r hr i
  exact isStronglyStable_of_fullGroups_one_lt p hvalid
    (fullGroups_length_pos hn p μ lam) hgt r hr i (by simp)

/-- Under `e / (e - 1)` majorization, any Nash equilibrium whose minimum clearance ratio is not
at the critical value `1` is globally strongly stable (`IsQueueStronglyStable p μ lam`). -/
theorem isQueueStronglyStable_of_isPatientGameNash_of_e_majorizes_of_ne_one {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hvalid : IsValidSystemParams μ lam) {p : StrategyProfile n m}
    (hnash : IsPatientGameNash μ lam p)
    (hmaj : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum lam k ≤ serverPrefixSum μ k)
    (hne : groupClearRatio p μ lam (fullGroups p μ lam) 0 ≠ 1) :
    IsQueueStronglyStable p μ lam := by
  have h1 : 1 ≤ clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) :=
    one_le_clearRatio_of_isPatientRateNash_of_e_majorizes_le hn hm hvalid
      ((isPatientGameNash_iff_isPatientRateNash hvalid p).mp hnash) hmaj
  have hk0 : 0 < (fullGroups p μ lam).length := fullGroups_length_pos hn p μ lam
  rcases groupClearRatio_fullGroups_eq_minClearRatio p
      (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hk0 with ⟨_, hget, _⟩
  rw [prefixUnion_zero, Finset.sdiff_empty] at hget
  have h0_eq : groupClearRatio p μ lam (fullGroups p μ lam) 0 =
      clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) := by
    rw [groupClearRatio_of_lt p μ lam _ hk0, prefixUnion_zero, hget]
  exact isQueueStronglyStable_of_one_lt_minClearRatio hn p hvalid
    (lt_of_le_of_ne (h0_eq ▸ h1) (Ne.symm hne))

/-! ### Critical boundary Nash equilibrium and lumped terminal counterexamples -/

private noncomputable def critMu : Fin 2 → ℝ := ![1, 1]
private noncomputable def critLam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable def critP : StrategyProfile 2 2 :=
  ![Convexity.StdSimplex.single 0, Convexity.StdSimplex.single 0]

private lemma crit_valid : IsValidSystemParams critMu critLam :=
  isValidSystemParams_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [critLam] <;> norm_num,
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [critLam] at hij ⊢,
     fun j ↦ by fin_cases j <;> simp [critMu],
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [critMu] at hij ⊢⟩

private lemma crit_feasible : IsCentrallyFeasible critMu critLam :=
  isCentrallyFeasible_iff.mpr fun k hk1 hk2 ↦ by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
      · rw [arrivalPrefixSum_apply, serverPrefixSum_apply, Finset.sum_filter, Finset.sum_filter,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [critLam, critMu]; norm_num

private lemma crit_e_maj : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum critLam k < serverPrefixSum critMu k := by
  intro k hk1 hk2
  have hexp_gt2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have hexp_sub_pos : 0 < Real.exp 1 - 1 := by linarith
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · rw [arrivalPrefixSum_apply, serverPrefixSum_apply, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.lt_one_iff, one_ne_zero, ↓reduceIte,
      add_zero, critLam, critMu, Matrix.cons_val_zero]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hexp_sub_pos]; linarith
  · rw [arrivalPrefixSum_apply, serverPrefixSum_apply, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceLT, ↓reduceIte, critLam, critMu,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, mul_one,
      show (1 + 1 : ℝ) = 2 by norm_num, div_lt_iff₀ hexp_sub_pos]
    linarith

private lemma fin2_nonempty_cases {T : Finset (Fin 2)} (hT : T.Nonempty) :
    T = {0} ∨ T = {1} ∨ T = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
  · right; right; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · exfalso; rcases hT with ⟨x, hx⟩; fin_cases x <;> contradiction

private lemma crit_expectedCleared_univ : expectedCleared critP critMu ∅ Finset.univ = 1 := by
  simp [expectedCleared_apply, Fin.sum_univ_two, critMu, critP, Convexity.StdSimplex.weights_single]

private lemma crit_clearRatio_univ : clearRatio critP critMu critLam ∅ Finset.univ = 1 := by
  rw [clearRatio_apply, crit_expectedCleared_univ, arrivalSum_apply, Fin.sum_univ_two]
  simp [critLam]; norm_num

private lemma crit_one_le_clearRatio {T : Finset (Fin 2)} (hT : T.Nonempty) :
    1 ≤ clearRatio critP critMu critLam ∅ T := by
  rcases fin2_nonempty_cases hT with rfl | rfl | rfl
  · simp [clearRatio_apply, expectedCleared_apply, Fin.sum_univ_two, critMu, critLam, critP,
      Convexity.StdSimplex.weights_single]
  · simp [clearRatio_apply, expectedCleared_apply, Fin.sum_univ_two, critMu, critLam, critP,
      Convexity.StdSimplex.weights_single]
  · rw [crit_clearRatio_univ]

/-- Concrete valid centrally feasible `2`-queue, `2`-server system with strict `e / (e - 1)`
majorization and a pure Nash equilibrium `p` of the patient queuing game (`IsPatientGameNash` and
`IsQueueStable`) sitting at the critical boundary `f₀ = 1`, where `IsQueueStronglyStable p μ lam`
fails. This confirms that Corollary 5.2 guarantees stability (`IsQueueStable`) rather than
strong stability (`IsQueueStronglyStable`) unless `f₀ ≠ 1`. -/
theorem exists_isPatientGameNash_e_majorizes_not_stronglyStable :
    ∃ (p : StrategyProfile 2 2) (μ : Fin 2 → ℝ) (lam : Fin 2 → ℝ),
      IsValidSystemParams μ lam ∧ IsCentrallyFeasible μ lam ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum lam k < serverPrefixSum μ k) ∧
      IsPatientGameNash μ lam p ∧ IsQueueStable p μ lam ∧
      groupClearRatio p μ lam (fullGroups p μ lam) 0 = 1 ∧
      ¬ IsQueueStronglyStable p μ lam := by
  have hrate0 : ∀ i : Fin 2, patientRate critP critMu critLam i = 0 := fun i ↦ by
    rw [patientRate_apply]
    exact algRate_of_forall_one_le _ _ _ ∅ Finset.univ
      (fun T hT _ ↦ crit_one_le_clearRatio hT) i
  have hnash : IsPatientGameNash critMu critLam critP := by
    rw [isPatientGameNash_iff_isPatientRateNash crit_valid, isPatientRateNash_iff]
    intro i q
    rw [hrate0 i]
    exact patientRate_nonneg _ _ _ i
  have hstable : IsQueueStable critP critMu critLam :=
    (isQueueStable_iff_patientRate_eq_zero critP crit_valid).mpr hrate0
  have hf0 : groupClearRatio critP critMu critLam (fullGroups critP critMu critLam) 0 = 1 := by
    have hk0 := fullGroups_length_pos (by norm_num : 0 < 2) critP critMu critLam
    rcases groupClearRatio_fullGroups_eq_minClearRatio critP
        (fun j ↦ crit_valid.μ_nonneg j) (fun i ↦ crit_valid.lam_pos i) hk0 with ⟨hrem, _, hmin⟩
    refine le_antisymm ?_ ?_
    · rw [hmin]
      refine (minClearRatio_le critP critMu critLam _ _ hrem Finset.univ_nonempty ?_).trans_eq ?_
      · simp [prefixUnion_zero]
      · rw [prefixUnion_zero, crit_clearRatio_univ]
    · rw [groupClearRatio_of_lt critP critMu critLam _ hk0, prefixUnion_zero]
      exact crit_one_le_clearRatio (fullGroups_getElem_nonempty critP critMu critLam hk0)
  have hnot_ss : ¬ IsQueueStronglyStable critP critMu critLam := by
    intro hss
    rw [isQueueStronglyStable_iff, isStronglyStableProcess_iff] at hss
    have hL2 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∃ C : ℝ, ∀ t : ℕ,
        Integrable (fun ω ↦ (evalAge 0 queueRoute queueCoin (fun s ω' k ↦ queueStepGap s k ω')
          t ω i) ^ 2) (queueMeasure critP critMu critLam) ∧
        ∫ ω, (evalAge 0 queueRoute queueCoin (fun s ω' k ↦ queueStepGap s k ω') t ω i) ^ 2
          ∂(queueMeasure critP critMu critLam) ≤ C := fun i _ ↦ by
      obtain ⟨C, hC⟩ := hss (2 : ℝ) (by norm_num) i
      refine ⟨C, fun t ↦ ?_⟩
      simpa only [Real.rpow_two, ← queueAge_eq_evalAge] using hC t
    refine not_bounded_L2_age_of_condExp_clr_le
      (isAdaptedQueuingSystem_queueSampleSpace critP critMu critLam)
      (fun i ↦ ⟨crit_valid.lam_pos i, crit_valid.lam_lt_one i⟩)
      (K := Finset.univ) Finset.univ_nonempty (fun s ↦ ?_) hL2
    have hce := condExp_sum_queueStepCleared_le_expectedCleared_empty critP critMu critLam
      (fun j ↦ ⟨crit_valid.μ_nonneg j, crit_valid.μ_le_one j⟩) s (Finset.univ : Finset (Fin 2))
    have har : arrivalSum critLam (Finset.univ : Finset (Fin 2)) = 1 := by
      simp [arrivalSum_apply, Fin.sum_univ_two, critLam]; norm_num
    simpa only [crit_expectedCleared_univ, har, ← queueStepCleared_def, ← queueTimestamp_def]
      using hce
  exact ⟨critP, critMu, critLam, crit_valid, crit_feasible, crit_e_maj, hnash, hstable, hf0,
    hnot_ss⟩

private noncomputable def lumpMu : Fin 2 → ℝ := ![1, 1 / 2]
private noncomputable def lumpLam : Fin 2 → ℝ := ![1 / 2, 1 / 4]
private noncomputable def lumpP : StrategyProfile 2 2 :=
  ![Convexity.StdSimplex.single 1, Convexity.StdSimplex.single 0]

private lemma lump_valid : IsValidSystemParams lumpMu lumpLam :=
  isValidSystemParams_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [lumpLam],
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [lumpLam] at hij ⊢; norm_num,
     fun j ↦ by fin_cases j <;> norm_num [lumpMu],
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [lumpMu] at hij ⊢; norm_num⟩

private lemma lump_feasible : IsCentrallyFeasible lumpMu lumpLam :=
  isCentrallyFeasible_iff.mpr fun k hk1 hk2 ↦ by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
      · rw [arrivalPrefixSum_apply, serverPrefixSum_apply, Finset.sum_filter, Finset.sum_filter,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [lumpLam, lumpMu]; norm_num

private lemma lump_expectedCleared_zero : expectedCleared lumpP lumpMu ∅ {0} = 1 / 2 := by
  simp [expectedCleared_apply, Fin.sum_univ_two, lumpMu, lumpP,
    Convexity.StdSimplex.weights_single]

private lemma lump_clearRatio_zero : clearRatio lumpP lumpMu lumpLam ∅ {0} = 1 := by
  rw [clearRatio_apply, lump_expectedCleared_zero, arrivalSum_apply, Finset.sum_singleton]
  simp [lumpLam]

private lemma lump_clearRatio_one : clearRatio lumpP lumpMu lumpLam ∅ {1} = 4 := by
  simp [clearRatio_apply, expectedCleared_apply, Fin.sum_univ_two, lumpMu, lumpLam, lumpP,
    Convexity.StdSimplex.weights_single]

private lemma lump_clearRatio_univ : clearRatio lumpP lumpMu lumpLam ∅ Finset.univ = 2 := by
  simp [clearRatio_apply, expectedCleared_apply, Fin.sum_univ_two, lumpMu, lumpLam, lumpP,
    Convexity.StdSimplex.weights_single]; norm_num

/-- **Counterexample refuting literal `algGroups` terminal-lumping Theorem 4.4:**
with `n = 2`, `m = 2`, `μ = ![1, 1 / 2]`, `lam = ![1 / 2, 1 / 4]`, and
`p = ![single 1, single 0]`, the instance is valid and centrally feasible, `algGroups` halts early
with `[Finset.univ]` and `groupClearRatio ... (algGroups p μ lam) 0 = 2 > 1`, yet queue `0` has
critical clearance ratio `1` and unbounded `L^2` age (so `¬ IsQueueStronglyStable p μ lam`). -/
theorem exists_algGroups_terminal_lumping_not_stronglyStable :
    ∃ (p : StrategyProfile 2 2) (μ : Fin 2 → ℝ) (lam : Fin 2 → ℝ),
      IsValidSystemParams μ lam ∧ IsCentrallyFeasible μ lam ∧
      algGroups p μ lam = [Finset.univ] ∧
      1 < groupClearRatio p μ lam (algGroups p μ lam) 0 ∧
      groupClearRatio p μ lam (algGroups p μ lam) 0 = 2 ∧
      (∃ hlen : 0 < (algGroups p μ lam).length, (0 : Fin 2) ∈ (algGroups p μ lam)[0]) ∧
      (¬ ∃ C : ℝ, ∀ t : ℕ,
        Integrable (fun ω ↦ (queueAge t ω 0) ^ 2) (queueMeasure p μ lam) ∧
        ∫ ω, (queueAge t ω 0) ^ 2 ∂(queueMeasure p μ lam) ≤ C) ∧
      ¬ IsQueueStronglyStable p μ lam := by
  have halg : algGroups lumpP lumpMu lumpLam = [Finset.univ] := by
    rw [algGroups_apply]
    refine algPartition_of_forall_one_le lumpP lumpMu lumpLam ∅ Finset.univ_nonempty fun T hT _ ↦ ?_
    rcases fin2_nonempty_cases hT with rfl | rfl | rfl
    · rw [lump_clearRatio_zero]
    · rw [lump_clearRatio_one]; norm_num
    · rw [lump_clearRatio_univ]; norm_num
  have hcr2 : groupClearRatio lumpP lumpMu lumpLam (algGroups lumpP lumpMu lumpLam) 0 = 2 := by
    rw [groupClearRatio_of_lt lumpP lumpMu lumpLam _ (by simp [halg])]
    simp only [halg, prefixUnion_zero, List.getElem_cons_zero, lump_clearRatio_univ]
  have hnot_L2 : ¬ ∃ C : ℝ, ∀ t : ℕ,
      Integrable (fun ω ↦ (queueAge t ω 0) ^ 2) (queueMeasure lumpP lumpMu lumpLam) ∧
      ∫ ω, (queueAge t ω 0) ^ 2 ∂(queueMeasure lumpP lumpMu lumpLam) ≤ C := by
    intro hbd
    have hL2 : ∀ i ∈ ({0} : Finset (Fin 2)), ∃ C : ℝ, ∀ t : ℕ,
        Integrable (fun ω ↦ (evalAge 0 queueRoute queueCoin (fun s ω' k ↦ queueStepGap s k ω')
          t ω i) ^ 2) (queueMeasure lumpP lumpMu lumpLam) ∧
        ∫ ω, (evalAge 0 queueRoute queueCoin (fun s ω' k ↦ queueStepGap s k ω') t ω i) ^ 2
          ∂(queueMeasure lumpP lumpMu lumpLam) ≤ C := fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]
      simpa only [← queueAge_eq_evalAge] using hbd
    refine not_bounded_L2_age_of_condExp_clr_le
      (isAdaptedQueuingSystem_queueSampleSpace lumpP lumpMu lumpLam)
      (fun i ↦ ⟨lump_valid.lam_pos i, lump_valid.lam_lt_one i⟩)
      (K := ({0} : Finset (Fin 2))) (Finset.singleton_nonempty 0) (fun s ↦ ?_) hL2
    have hce := condExp_sum_queueStepCleared_le_expectedCleared_empty lumpP lumpMu lumpLam
      (fun j ↦ ⟨lump_valid.μ_nonneg j, lump_valid.μ_le_one j⟩) s ({0} : Finset (Fin 2))
    have har : arrivalSum lumpLam ({0} : Finset (Fin 2)) = 1 / 2 := by
      simp [arrivalSum_apply, lumpLam]
    simpa only [lump_expectedCleared_zero, har, ← queueStepCleared_def, ← queueTimestamp_def]
      using hce
  have hnot_ss : ¬ IsQueueStronglyStable lumpP lumpMu lumpLam := by
    intro hss
    rw [isQueueStronglyStable_iff, isStronglyStableProcess_iff] at hss
    obtain ⟨C, hC⟩ := hss (2 : ℝ) (by norm_num) 0
    exact hnot_L2 ⟨C, fun t ↦ by simpa only [Real.rpow_two] using hC t⟩
  refine ⟨lumpP, lumpMu, lumpLam, lump_valid, lump_feasible, halg, ?_, hcr2, ?_, hnot_L2,
    hnot_ss⟩
  · linarith
  · exact ⟨by simp [halg], by simp [halg]⟩

/-! ### Example 1.1 game stability and Section 2.2 game-limit Price of Anarchy equivalence -/

/-- In Example 1.1, `ex1MyopicProfile` is NOT a Nash equilibrium of the patient queuing
game (`IsPatientGameNash`) and fails `IsQueueStable`. -/
theorem not_isPatientGameNash_and_not_isQueueStable_ex1MyopicProfile :
    ¬ IsPatientGameNash ex1Service ex1Arrival ex1MyopicProfile ∧
      ¬ IsQueueStable ex1MyopicProfile ex1Service ex1Arrival := by
  refine ⟨?_, ?_⟩
  · rw [isPatientGameNash_iff_isPatientRateNash isValidSystemParams_ex1]
    exact not_isPatientRateNash_ex1MyopicProfile
  · rw [isQueueStable_iff_patientRate_eq_zero _ isValidSystemParams_ex1]
    intro h0
    have h := h0 0
    rw [patientRate_ex1MyopicProfile 0] at h
    norm_num at h

/-- In Example 1.1, unilateral deviation to `ex1PatientProfile` IS a pure Nash equilibrium
(`IsPatientGameNash`) and renders the system pathwise stable (`IsQueueStable`). -/
theorem isPatientGameNash_and_isQueueStable_ex1PatientProfile :
    IsPatientGameNash ex1Service ex1Arrival ex1PatientProfile ∧
      IsQueueStable ex1PatientProfile ex1Service ex1Arrival := by
  refine ⟨?_, ?_⟩
  · rw [isPatientGameNash_iff_isPatientRateNash isValidSystemParams_ex1]
    exact isPatientRateNash_ex1PatientProfile
  · rw [isQueueStable_iff_patientRate_eq_zero _ isValidSystemParams_ex1]
    exact patientRate_ex1PatientProfile

private lemma isValidSystemParams_scaledArrival {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hvalid : IsValidSystemParams μ lam) {α : ℝ} (hα : 1 ≤ α) :
    IsValidSystemParams μ (scaledArrival α lam) := by
  have hα_pos : 0 < α := by linarith
  exact isValidSystemParams_iff.mpr
    ⟨fun l ↦ ⟨by rw [scaledArrival_apply]; exact mul_pos (inv_pos.mpr hα_pos) (hvalid.lam_pos l),
        by rw [scaledArrival_apply]; exact (mul_le_of_le_one_left (hvalid.lam_pos l).le
          (inv_le_one_of_one_le₀ hα)).trans_lt (hvalid.lam_lt_one l)⟩,
      fun _ _ hab ↦ by simpa [scaledArrival_apply] using
        mul_le_mul_of_nonneg_left (hvalid.antitone_lam hab) (inv_pos.mpr hα_pos).le,
      fun j ↦ ⟨hvalid.μ_nonneg j, hvalid.μ_le_one j⟩, hvalid.antitone_μ⟩

/-- Game-limit unstable scale set `instanceGameUnstableScales μ lam` from Section 2.2: scaling
factors `α ≥ 1` admitting an `IsPatientGameNash` equilibrium `p` in `𝒢(α)` and some queue `i`
with strictly positive almost sure asymptotic aging rate `c > 0`. -/
def instanceGameUnstableScales {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) : Set ℝ :=
  {α : ℝ | 1 ≤ α ∧ ∃ p : StrategyProfile n m,
    IsPatientGameNash μ (scaledArrival α lam) p ∧
      ∃ (i : Fin n) (c : ℝ), 0 < c ∧ HasAsymptoticAgingRate p μ (scaledArrival α lam) i c}

theorem instanceGameUnstableScales_def {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    instanceGameUnstableScales μ lam =
      {α : ℝ | 1 ≤ α ∧ ∃ p : StrategyProfile n m,
        IsPatientGameNash μ (scaledArrival α lam) p ∧
          ∃ (i : Fin n) (c : ℝ), 0 < c ∧ HasAsymptoticAgingRate p μ (scaledArrival α lam) i c} :=
  by rfl

@[simp] theorem mem_instanceGameUnstableScales {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {α : ℝ} :
    α ∈ instanceGameUnstableScales μ lam ↔
      1 ≤ α ∧ ∃ p : StrategyProfile n m,
        IsPatientGameNash μ (scaledArrival α lam) p ∧
          ∃ (i : Fin n) (c : ℝ), 0 < c ∧ HasAsymptoticAgingRate p μ (scaledArrival α lam) i c :=
  by rfl

/-- Under `IsValidSystemParams μ lam`, the game-limit unstable scales coincide verbatim with
`instanceUnstableScales μ lam`. -/
theorem instanceGameUnstableScales_eq_instanceUnstableScales {n m : ℕ} {μ : Fin m → ℝ}
    {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam) :
    instanceGameUnstableScales μ lam = instanceUnstableScales μ lam := by
  ext α
  rw [mem_instanceGameUnstableScales, mem_instanceUnstableScales]
  refine and_congr_right fun hα ↦ ?_
  have hvalid_α := isValidSystemParams_scaledArrival hvalid hα
  refine exists_congr fun p ↦ ?_
  rw [isPatientGameNash_iff_isPatientRateNash hvalid_α p]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
  constructor
  · rintro ⟨c, hc, hrate⟩
    rwa [← (hasAsymptoticAgingRate_iff_eq_patientRate p hvalid_α i c).mp hrate]
  · intro hpos
    exact ⟨patientRate p μ (scaledArrival α lam) i, hpos,
      (hasAsymptoticAgingRate_iff_eq_patientRate p hvalid_α i _).mpr rfl⟩

/-- Global Price of Anarchy defined directly from the Section 2.2 game-limit characterization
(`IsPatientGameNash` and `HasAsymptoticAgingRate`), coinciding with `e / (e - 1)`. -/
theorem patientQueuingGamePoA_eq :
    sSup {α : ℝ | 1 ≤ α ∧ ∃ (n m : ℕ) (μ : Fin m → ℝ) (lam : Fin n → ℝ),
      0 < n ∧ 0 < m ∧ IsValidSystemParams μ lam ∧ IsCentrallyFeasible μ lam ∧
        α ∈ instanceGameUnstableScales μ lam} =
      Real.exp 1 / (Real.exp 1 - 1) := by
  have heq : {α : ℝ | 1 ≤ α ∧ ∃ (n m : ℕ) (μ : Fin m → ℝ) (lam : Fin n → ℝ),
      0 < n ∧ 0 < m ∧ IsValidSystemParams μ lam ∧ IsCentrallyFeasible μ lam ∧
        α ∈ instanceGameUnstableScales μ lam} = globalUnstableScales := by
    ext α
    rw [mem_globalUnstableScales]
    simp only [mem_ofPred]
    refine and_congr_right fun _ ↦ exists_congr fun n ↦ exists_congr fun m ↦
      exists_congr fun μ ↦ exists_congr fun lam ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun hvalid ↦ and_congr_right fun _ ↦ ?_
    rw [instanceGameUnstableScales_eq_instanceUnstableScales hvalid]
  rw [heq, ← patientQueuingPoA_def, patientQueuingPoA_eq]

end Papers.arxiv_2011_10205
