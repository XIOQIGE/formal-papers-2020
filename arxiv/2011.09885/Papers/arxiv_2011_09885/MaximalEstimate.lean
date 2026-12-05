/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Barron, "An L^4 Maximal Estimate for
   Quadratic Weyl Sums", arXiv:2011.09885v4, https://arxiv.org/abs/2011.09885, DOI:
   https://doi.org/10.1093/imrn/rnab182. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.Basic
public import Papers.arxiv_2011_09885.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2011_09885.LargeQ
import Papers.arxiv_2011_09885.Rectangles

/-!
# Theorem 1.1: The $L^4$ Maximal Estimate for Quadratic Weyl Sums

This module formalizes Section 2 and Theorem 1.1 of Alex Barron,
*An $L^4$ maximal estimate for quadratic Weyl sums* (`arXiv:2011.09885v4`),
together with its $L^p$ (`0 < p ≤ 4`), measurable time-selection (§1.2), and constant-coefficient
Schrödinger maximal specializations:

1. **Dyadic scale partition and locally constant rectangle reduction (displays (2.1)–(2.2))**:
   `single_level_max_L4_le` combines `smallq_rectangles_L4_le` and
   `largeq_single_q_L4_le` via Farey approximation (`exists_coprime_rat_approx_Icc` and
   `tApprox_of_norm_quadWeylSum_ge`).
2. **Strong scale induction and Theorem 1.1**:
   `Papers.arxiv_2011_09885.weylMaximal_L4` and
   `Papers.arxiv_2011_09885.weylMaximal_L4_circle`.
3. **Direct Section 1 consequences**: `Papers.arxiv_2011_09885.weylMaximal_Lp`,
   `Papers.arxiv_2011_09885.weylSum_measurable_time_L4`, and
   `Papers.arxiv_2011_09885.schrodingerMaximalConjectureAt_weyl_const`.

## Main declarations

* `Papers.arxiv_2011_09885.weylMaximal_L4`,
  `Papers.arxiv_2011_09885.weylMaximal_L4_circle`,
  `Papers.arxiv_2011_09885.weylMaximal_Lp`,
  `Papers.arxiv_2011_09885.weylSum_measurable_time_L4`,
  `Papers.arxiv_2011_09885.schrodingerMaximalConjectureAt_weyl_const`.

## Source correspondence

`main.tex`:
* Theorem 1.1 and displays (1.1), (2.1), (2.2), (2.19): `weylMaximal_L4`, `weylMaximal_L4_circle`.
* Section 1 (display (1.3) for $a_n = 1$, $1 \le p \le 4$): `weylMaximal_Lp`,
  `schrodingerMaximalConjectureAt_weyl_const`.
* Section 1.2 (line 124, measurable time-selection bound): `weylSum_measurable_time_L4`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set GaussSum
open scoped ENNReal Real

namespace Papers.arxiv_2011_09885

/-! ### Part 1: Harmonic, Logarithmic, and Set-Integral Utilities -/

private lemma sum_Icc_inv_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ q ∈ Finset.Icc 1 M, (1 / (q : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hstep : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne', inv_div] at hlog
      have hdiff : (1 : ℝ) - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']; ring
      linarith
    push_cast
    linarith

private lemma one_add_log_pow_le {x : ℝ} (hx : 1 ≤ x) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    (1 + Real.log x) ^ k ≤ (1 + 1 / η) ^ k * x ^ ((k : ℝ) * η) := by
  have hx_pos : 0 < x := by linarith
  have hlog_le : Real.log x ≤ (1 / η) * x ^ η := by
    have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos η)
    rw [Real.log_rpow hx_pos] at h1
    have h2 : η * Real.log x ≤ x ^ η := by linarith
    have h3 : Real.log x ≤ x ^ η / η := (le_div_iff₀ hη).mpr (by linarith)
    simpa [div_eq_mul_inv, mul_comm] using h3
  have h1x : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have hlog_nn : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  have hbase : 1 + Real.log x ≤ (1 + 1 / η) * x ^ η := by
    calc
      1 + Real.log x ≤ x ^ η + (1 / η) * x ^ η := add_le_add h1x hlog_le
      _ = (1 + 1 / η) * x ^ η := by ring
  calc
    (1 + Real.log x) ^ k ≤ ((1 + 1 / η) * x ^ η) ^ k := pow_le_pow_left₀ hlog_nn hbase k
    _ = (1 + 1 / η) ^ k * (x ^ η) ^ k := mul_pow _ _ _
    _ = (1 + 1 / η) ^ k * x ^ ((k : ℝ) * η) := by
        rw [← Real.rpow_natCast (x ^ η) k, ← Real.rpow_mul hx_pos.le, mul_comm η (k : ℝ)]

private lemma exists_nat_mul_one_add_log_pow_rpow_neg_le (A : ℝ) (k : ℕ) {β target : ℝ}
    (hβ : 0 < β) (htarget : 0 < target) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      A * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-β) ≤ target := by
  by_cases hA : A ≤ 0
  · refine ⟨2, le_rfl, fun N hN ↦ ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have h1 : 0 ≤ (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-β) :=
      mul_nonneg (pow_nonneg (by linarith [Real.log_nonneg hN1]) k)
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    calc
      A * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-β)
          = -((-A) * ((1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-β))) := by ring
      _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (by linarith) h1)
      _ ≤ target := htarget.le
  · push Not at hA
    let η : ℝ := β / (2 * ((k : ℝ) + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    let C : ℝ := A * (1 + 1 / η) ^ k
    have hC : 0 < C := by dsimp [C]; positivity
    let N₀ : ℕ := max 2 (Nat.ceil ((C / target) ^ (2 / β)) + 1)
    refine ⟨N₀, le_max_left _ _, fun N hN ↦ ?_⟩
    have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN_ge : (C / target) ^ (2 / β) ≤ (N : ℝ) := by
      have hceil : (C / target) ^ (2 / β) ≤ (Nat.ceil ((C / target) ^ (2 / β)) : ℝ) :=
        Nat.le_ceil _
      have hNat : Nat.ceil ((C / target) ^ (2 / β)) ≤ N :=
        (Nat.le_succ _).trans ((le_max_right 2 _).trans hN)
      exact hceil.trans (by exact_mod_cast hNat)
    have hpow_ge : C / target ≤ (N : ℝ) ^ (β / 2) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hN_ge
        (by positivity : 0 ≤ β / 2)
      rwa [← Real.rpow_mul (by positivity),
        show (2 / β) * (β / 2) = 1 by field_simp [hβ.ne'], Real.rpow_one] at h
    have hneg_le : (N : ℝ) ^ (-β / 2) ≤ target / C := by
      rw [show (-β / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg hN_pos.le, ← one_div]
      calc
        1 / (N : ℝ) ^ (β / 2) ≤ 1 / (C / target) :=
          one_div_le_one_div_of_le (by positivity) hpow_ge
        _ = target / C := by field_simp [hC.ne', htarget.ne']
    have hlog := one_add_log_pow_le hN1 hη k
    have hexp : (k : ℝ) * η - β ≤ -β / 2 := by
      dsimp [η]
      have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have h1 : (k : ℝ) * (β / (2 * ((k : ℝ) + 1))) ≤ β / 2 := by
        calc
          (k : ℝ) * (β / (2 * ((k : ℝ) + 1)))
              ≤ ((k : ℝ) + 1) * (β / (2 * ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right hk1 (by positivity)
          _ = β / 2 := by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
      linarith
    have hrpow_le : (N : ℝ) ^ ((k : ℝ) * η) * (N : ℝ) ^ (-β) ≤ (N : ℝ) ^ (-β / 2) := by
      rw [← Real.rpow_add hN_pos, ← sub_eq_add_neg]
      exact Real.rpow_le_rpow_of_exponent_le hN1 hexp
    calc
      A * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-β)
          ≤ A * ((1 + 1 / η) ^ k * (N : ℝ) ^ ((k : ℝ) * η)) * (N : ℝ) ^ (-β) := by
            gcongr
      _ = C * ((N : ℝ) ^ ((k : ℝ) * η) * (N : ℝ) ^ (-β)) := by dsimp [C]; ring
      _ ≤ C * (N : ℝ) ^ (-β / 2) := mul_le_mul_of_nonneg_left hrpow_le hC.le
      _ ≤ C * (target / C) := mul_le_mul_of_nonneg_left hneg_le hC.le
      _ = target := by field_simp [hC.ne']

private lemma setIntegral_biUnion_le {ι : Type*} (s : Finset ι) (S : ι → Set ℝ)
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∀ i ∈ s, IntegrableOn f (S i) volume)
    (hs_meas : ∀ i ∈ s, MeasurableSet (S i)) :
    ∫ x in ⋃ i ∈ s, S i, f x ≤ ∑ i ∈ s, ∫ x in S i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    let U : Set ℝ := ⋃ i ∈ s, S i
    have hU_meas : MeasurableSet U :=
      MeasurableSet.biUnion s.countable_toSet fun i hi ↦ hs_meas i (Finset.mem_insert_of_mem hi)
    have hU_int : IntegrableOn f U volume :=
      integrableOn_finset_iUnion.mpr fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi)
    have ha_int : IntegrableOn f (S a) volume := hf_int a (Finset.mem_insert_self a s)
    have ha_meas : MeasurableSet (S a) := hs_meas a (Finset.mem_insert_self a s)
    have hsplit : S a ∪ U = S a ∪ (U \ S a) := by
      ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    have hdisj : Disjoint (S a) (U \ S a) := disjoint_sdiff_self_right
    have hsdiff_int : IntegrableOn f (U \ S a) volume := hU_int.mono_set Set.sdiff_subset
    rw [hsplit, setIntegral_union hdisj (hU_meas.diff ha_meas) ha_int hsdiff_int]
    have hsdiff_le : ∫ x in U \ S a, f x ≤ ∫ x in U, f x :=
      setIntegral_mono_set hU_int (ae_of_all _ hf_nn) Set.sdiff_subset.eventuallySubset
    have hih := ih (fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hs_meas i (Finset.mem_insert_of_mem hi))
    linarith

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  have hu : s ∪ t = s ∪ (t \ s) := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hu, Finset.sum_union disjoint_sdiff_self_right]
  exact add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ hf _)

private lemma sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (t a) (s.biUnion t) f hf).trans (add_le_add le_rfl ih)

/-! ### Part 2: Single-Level Rectangle Covering & Inductive Decomposition (`eq:oneDim`) -/

private noncomputable def largeQErrorConst : ℝ :=
  bourgainDispersiveConst ^ 2 * (1 + 1 / (64 * Real.pi))

private lemma largeQErrorConst_eq :
    largeQErrorConst =
      bourgainDispersiveConst ^ 2 + bourgainDispersiveConst ^ 2 / (64 * Real.pi) := by
  dsimp [largeQErrorConst]; ring

private lemma largeQErrorConst_pos : 0 < largeQErrorConst := by
  have hb := bourgainDispersiveConst_pos
  dsimp [largeQErrorConst]; positivity

private lemma single_level_max_L4_le {N : ℕ} (hN : 2 ≤ N) {α C_sm : ℝ} (hα : 3 / 4 ≤ α)
    (hα1 : α ≤ 1) (δ : ℝ) {E : Set ℝ} (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hE_meas : MeasurableSet E)
    (hE_val : ∀ x ∈ E, (N : ℝ) ^ α ≤ quadWeylMax N x ∧ quadWeylMax N x ≤ 2 * (N : ℝ) ^ α)
    (hSmallQ :
      ∀ (N : ℕ), 2 ≤ N → ∀ (α : ℝ), 3 / 4 ≤ α → α ≤ 1 →
        ∀ (Q_small : ℕ) (𝒬 : Finset (Set (ℝ × ℝ))),
          IsOneDimRectCollection 𝒬 →
          (∀ Q ∈ 𝒬, ∃ x₀ t₀ dx dt, 0 ≤ dx ∧ 0 ≤ dt ∧
            dt ≤ (1 / (64 * Real.pi)) * (N : ℝ) ^ (-4 + 2 * α) ∧
            Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) ∧
            Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1) →
          (∀ Q ∈ 𝒬, ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q_small ∧ a ≤ q ∧ Nat.Coprime a q ∧
            ∃ t_Q ∈ Prod.snd '' Q, |t_Q - (a : ℝ) / (q : ℝ)| ≤
              bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
                (N : ℝ) ^ (-2 * α) / (q : ℝ)) →
          (N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
            C_sm * ((Q_small : ℝ) + 1) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ 3)
    (hLarge_cond :
      (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 2 *
          (N : ℝ) ^ (-α) ≤ 1 ∧
        (bourgainDispersiveConst ^ 4 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 4 *
          (N : ℝ) ^ (-2 * α) ≤ 1 ∧
        bourgainDispersiveConst ^ 2 * largeQErrorConst *
          (1 + Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (2 - 4 * α) ≤ 1 ∧
        bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
          (N : ℝ) ^ (2 - 2 * α) ≤ (N : ℝ)) :
    ∫ x in E, (quadWeylMax N x) ^ 4 ≤
      (16384 * Real.pi) *
        (C_sm * (((Nat.floor ((N : ℝ) ^ δ) : ℕ) : ℝ) + 1) ^ 2 *
          (1 + Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ 3 +
        ∑ q ∈ Finset.Icc (Nat.floor ((N : ℝ) ^ δ) + 1)
            (Nat.floor (bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
              (N : ℝ) ^ (2 - 2 * α))),
          (80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 * (1 / (64 * Real.pi)) *
              (∫ x in (0 : ℝ)..1, (quadWeylMax (N / q) x) ^ 4) +
            (1 / (4 * Real.pi)) *
              (2 * (q : ℝ) + 4 * Real.pi * largeQErrorConst *
                (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α)) ^ 4)) := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  let M_x : ℕ := max 1 (Nat.ceil (64 * Real.pi * (N : ℝ) ^ (2 - α)))
  have hMx1 : 1 ≤ M_x := le_max_left _ _
  have hMx_pos : (0 : ℝ) < (M_x : ℝ) := Nat.cast_pos.mpr hMx1
  let dx : ℝ := 1 / (M_x : ℝ)
  let L_t : ℝ := (1 / (64 * Real.pi)) * (N : ℝ) ^ (-4 + 2 * α)
  have hdx_pos : 0 < dx := by dsimp [dx]; positivity
  have hLt_pos : 0 < L_t := by dsimp [L_t]; positivity
  have hdx_le : dx ≤ (1 / (64 * Real.pi)) * (N : ℝ) ^ (-2 + α) := by
    have hceil : 64 * Real.pi * (N : ℝ) ^ (2 - α) ≤ (M_x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    dsimp [dx]; rw [one_div, inv_le_comm₀ hMx_pos (by positivity)]
    refine hceil.trans_eq' ?_
    have hinv : ((N : ℝ) ^ (-2 + α))⁻¹ = (N : ℝ) ^ (2 - α) := by
      rw [show (-2 + α : ℝ) = -(2 - α) by ring, Real.rpow_neg hN_pos.le, inv_inv]
    rw [mul_inv, one_div, inv_inv, hinv]
  let I_i : ℕ → Set ℝ := fun i ↦ Set.Icc ((i : ℝ) / (M_x : ℝ)) (((i : ℝ) + 1) / (M_x : ℝ))
  let idxSet : Finset ℕ := (Finset.range M_x).filter fun i ↦ (I_i i ∩ E).Nonempty
  have hE_cov : E ⊆ ⋃ i ∈ idxSet, (I_i i ∩ E) := by
    intro x hx; have hx01 := hE_sub hx
    rcases eq_or_lt_of_le hx01.2 with rfl | hx_lt
    · have hi_lt : M_x - 1 < M_x := Nat.sub_lt hMx1 zero_lt_one
      have h1mem : (1 : ℝ) ∈ I_i (M_x - 1) := by
        dsimp [I_i]; rw [Nat.cast_sub hMx1, Nat.cast_one, Set.mem_Icc]
        exact ⟨(div_le_one hMx_pos).mpr (by linarith),
          by rw [sub_add_cancel, div_self hMx_pos.ne']⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, ⟨1, h1mem, hx⟩⟩)
        ⟨h1mem, hx⟩
    · let i : ℕ := Nat.floor (x * (M_x : ℝ))
      have hi_lt : i < M_x := by
        have hfl : (i : ℝ) ≤ x * (M_x : ℝ) := Nat.floor_le (mul_nonneg hx01.1 hMx_pos.le)
        exact_mod_cast (show (i : ℝ) < (M_x : ℝ) by nlinarith)
      have hx_mem : x ∈ I_i i := by
        dsimp [I_i]; rw [Set.mem_Icc]
        exact ⟨(div_le_iff₀ hMx_pos).mpr (Nat.floor_le (mul_nonneg hx01.1 hMx_pos.le)),
          (le_div_iff₀ hMx_pos).mpr (Nat.lt_floor_add_one _).le⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, ⟨x, hx_mem, hx⟩⟩)
        ⟨hx_mem, hx⟩
  let xPt : ℕ → ℝ := fun i ↦
    if h : i ∈ idxSet then Classical.choose (Finset.mem_filter.mp h).2 else 0
  let tPt : ℕ → ℝ := fun i ↦
    Classical.choose (exists_mem_Icc_norm_quadWeylSum_eq_quadWeylMax N (xPt i))
  have hxPt_mem (i : ℕ) (hi : i ∈ idxSet) : xPt i ∈ I_i i ∧ xPt i ∈ E := by
    dsimp [xPt]; rw [dite_eq_left hi]; exact Classical.choose_spec (Finset.mem_filter.mp hi).2
  have htPt_spec (i : ℕ) :
      tPt i ∈ Set.Icc (0 : ℝ) 1 ∧ ‖quadWeylSum N (xPt i) (tPt i)‖ = quadWeylMax N (xPt i) :=
    Classical.choose_spec (exists_mem_Icc_norm_quadWeylSum_eq_quadWeylMax N (xPt i))
  let approxOf : ℕ → ℕ × ℕ := fun i ↦
    let h := exists_coprime_rat_approx_Icc hN1 (htPt_spec i).1
    let aZ := Classical.choose h
    let q := Classical.choose (Classical.choose_spec h)
    (q, aZ.toNat)
  have happroxOf_spec (i : ℕ) (hi : i ∈ idxSet) :
      1 ≤ (approxOf i).1 ∧ (approxOf i).1 ≤ N ∧ (approxOf i).2 ≤ (approxOf i).1 ∧
      Nat.Coprime (approxOf i).2 (approxOf i).1 ∧
      ((approxOf i).1 : ℝ) ≤
        bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α) ∧
      |tPt i - ((approxOf i).2 : ℝ) / ((approxOf i).1 : ℝ)| ≤
        bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
          (N : ℝ) ^ (-2 * α) / ((approxOf i).1 : ℝ) := by
    let h := exists_coprime_rat_approx_Icc hN1 (htPt_spec i).1
    let aZ := Classical.choose h
    let q := Classical.choose (Classical.choose_spec h)
    obtain ⟨hq1, hqN, ha0, haq, hacop, ht_app⟩ :=
      Classical.choose_spec (Classical.choose_spec h)
    have haZ_eq : ((aZ.toNat : ℕ) : ℤ) = aZ := Int.toNat_of_nonneg ha0
    have haR_eq : ((aZ.toNat : ℕ) : ℝ) = (aZ : ℝ) := by exact_mod_cast haZ_eq
    have hacopN : Nat.Coprime aZ.toNat q := by
      have h1 : aZ.natAbs.Coprime q := hacop
      rwa [← haZ_eq, Int.natAbs_natCast] at h1
    have haZ_le : aZ.toNat ≤ q := by
      exact_mod_cast (by rwa [haZ_eq] : ((aZ.toNat : ℕ) : ℤ) ≤ (q : ℤ))
    have hge_w : 1 * (N : ℝ) ^ α ≤ ‖quadWeylSum N (xPt i) (tPt i)‖ := by
      rw [one_mul, (htPt_spec i).2]
      exact (hE_val (xPt i) (hxPt_mem i hi).2).1
    obtain ⟨hq_bound, ht_bound⟩ :=
      tApprox_of_norm_quadWeylSum_ge hN1 hq1 hqN hacop one_pos ht_app hge_w
    rw [div_one] at hq_bound ht_bound
    have ht_eq : bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
        (N : ℝ) ^ (2 - 2 * α) / ((q : ℝ) * (N : ℝ) ^ 2) =
        bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
          (N : ℝ) ^ (-2 * α) / (q : ℝ) := by
      have hsub : (N : ℝ) ^ (2 - 2 * α) / (N : ℝ) ^ 2 = (N : ℝ) ^ (-2 * α) := by
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]
        congr 1; push_cast; ring
      calc
        bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
            (N : ℝ) ^ (2 - 2 * α) / ((q : ℝ) * (N : ℝ) ^ 2)
            = bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
                ((N : ℝ) ^ (2 - 2 * α) / (N : ℝ) ^ 2) / (q : ℝ) := by ring
        _ = _ := by rw [hsub]
    rw [ht_eq] at ht_bound
    refine ⟨hq1, hqN, haZ_le, hacopN, hq_bound, ?_⟩
    change |tPt i - ((aZ.toNat : ℕ) : ℝ) / (q : ℝ)| ≤ _
    rwa [haR_eq]
  let Q_i : ℕ → Set (ℝ × ℝ) := fun i ↦ I_i i ×ˢ Set.Icc (tPt i) (tPt i + L_t)
  have hQ_fst (i : ℕ) : Prod.fst '' Q_i i = I_i i :=
    Set.fst_image_prod _ (Set.nonempty_Icc.2 (by linarith [hLt_pos]))
  have hQ_inj : Set.InjOn Q_i (idxSet : Set ℕ) := by
    intro i _ j _ heq
    have hfst : I_i i = I_i j := by rw [← hQ_fst i, ← hQ_fst j, heq]
    have hle_i : (i : ℝ) / (M_x : ℝ) ≤ ((i : ℝ) + 1) / (M_x : ℝ) := by
      rw [div_le_div_iff_of_pos_right hMx_pos]; linarith
    have hleft := congrArg sInf hfst
    dsimp [I_i] at hleft
    rw [csInf_Icc hle_i, csInf_Icc (by rw [div_le_div_iff_of_pos_right hMx_pos]; linarith)] at hleft
    have hi_eq : (i : ℝ) = (j : ℝ) :=
      mul_right_cancel₀ (inv_ne_zero hMx_pos.ne') (by simpa [div_eq_mul_inv] using hleft)
    exact_mod_cast hi_eq
  let 𝒬 : Finset (Set (ℝ × ℝ)) := idxSet.image Q_i
  have h𝒬_1D : IsOneDimRectCollection 𝒬 := by
    refine isOneDimRectCollection_of_grid hMx1 (fun Q hQ ↦ ?_) (fun Q₁ h₁ Q₂ h₂ heq ↦ ?_)
    · rcases Finset.mem_image.mp hQ with ⟨i, _, rfl⟩
      exact ⟨i, hQ_fst i⟩
    · rcases Finset.mem_image.mp h₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨i₂, hi₂, rfl⟩
      dsimp only at heq
      rw [hQ_fst, hQ_fst] at heq
      have hle1 : (i₁ : ℝ) / (M_x : ℝ) ≤ ((i₁ : ℝ) + 1) / (M_x : ℝ) := by
        rw [div_le_div_iff_of_pos_right hMx_pos]; linarith
      have hle2 : (i₂ : ℝ) / (M_x : ℝ) ≤ ((i₂ : ℝ) + 1) / (M_x : ℝ) := by
        rw [div_le_div_iff_of_pos_right hMx_pos]; linarith
      rw [Set.Icc_eq_Icc_iff hle1] at heq
      have hi_eq : (i₁ : ℝ) = (i₂ : ℝ) :=
        mul_right_cancel₀ (inv_ne_zero hMx_pos.ne') (by simpa [div_eq_mul_inv] using heq.1)
      have : i₁ = i₂ := by exact_mod_cast hi_eq
      subst this; rfl
  have hQ_rect (i : ℕ) (hi : i ∈ idxSet) :
      ((i : ℝ) + 1) / (M_x : ℝ) = (i : ℝ) / (M_x : ℝ) + dx ∧
      Set.Icc ((i : ℝ) / (M_x : ℝ)) ((i : ℝ) / (M_x : ℝ) + dx) ⊆ Set.Icc (0 : ℝ) 1 := by
    have hi_lt : i < M_x := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi1 : (i : ℝ) + 1 ≤ (M_x : ℝ) := by exact_mod_cast hi_lt
    have heq : ((i : ℝ) + 1) / (M_x : ℝ) = (i : ℝ) / (M_x : ℝ) + dx := by
      dsimp [dx]; ring
    refine ⟨heq, Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg i) hMx_pos.le) ?_⟩
    rw [← heq]
    exact (div_le_one hMx_pos).mpr hi1
  have hQ_low (i : ℕ) (hi : i ∈ idxSet) :
      ∀ p ∈ Q_i i, (1 / 2 : ℝ) * (N : ℝ) ^ α ≤ ‖quadWeylSum N p.1 p.2‖ := by
    intro p hp
    have hx_mem := hxPt_mem i hi
    have hval := hE_val (xPt i) hx_mem.2
    rw [← (htPt_spec i).2] at hval
    rcases hp with ⟨hp1, hp2⟩
    have hx_dist : |p.1 - xPt i| ≤ (1 / (16 * Real.pi)) * (N : ℝ) ^ (-2 + α) := by
      have hsub_dx : |p.1 - xPt i| ≤ dx := by
        dsimp [I_i] at hp1
        have hxI := hx_mem.1
        dsimp [I_i] at hxI
        rw [abs_le]
        have heq := (hQ_rect i hi).1
        constructor <;> linarith [hp1.1, hp1.2, hxI.1, hxI.2]
      refine hsub_dx.trans
        (hdx_le.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Real.pi_pos]
    have ht_dist : |p.2 - tPt i| ≤ (1 / (16 * Real.pi)) * (N : ℝ) ^ (-3 + α) := by
      have hsub_lt : |p.2 - tPt i| ≤ L_t := by
        rw [abs_le]; exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
      refine hsub_lt.trans ?_
      have hpow : (N : ℝ) ^ (-4 + 2 * α) ≤ (N : ℝ) ^ (-3 + α) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      calc
        L_t = (1 / (64 * Real.pi)) * (N : ℝ) ^ (-4 + 2 * α) := rfl
        _ ≤ (1 / (16 * Real.pi)) * (N : ℝ) ^ (-4 + 2 * α) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [Real.pi_pos]
        _ ≤ (1 / (16 * Real.pi)) * (N : ℝ) ^ (-3 + α) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    exact (norm_quadWeylSum_locally_const_of_radius hN1 zero_le_one (by simpa using hval.1)
      hval.2 hx_dist ht_dist).1
  have hE_le_sum :
      ∫ x in E, (quadWeylMax N x) ^ 4 ≤
        (16384 * Real.pi) * (N : ℝ) ^ (4 - 2 * α) *
          ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
    have hf_cont : Continuous (fun x : ℝ ↦ (quadWeylMax N x) ^ 4) :=
      (continuous_quadWeylMax N).pow 4
    have hf_int_Icc : IntegrableOn (fun x : ℝ ↦ (quadWeylMax N x) ^ 4) (Set.Icc (0 : ℝ) 1) :=
      hf_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hE_int :
        ∫ x in E, (quadWeylMax N x) ^ 4 ≤
          ∑ i ∈ idxSet, ∫ x in I_i i ∩ E, (quadWeylMax N x) ^ 4 := by
      have hU_int : IntegrableOn (fun x : ℝ ↦ (quadWeylMax N x) ^ 4)
          (⋃ i ∈ idxSet, (I_i i ∩ E)) :=
        hf_int_Icc.mono_set (Set.iUnion₂_subset fun i hi ↦
          Set.inter_subset_left.trans (by
            have hr := (hQ_rect i hi).2
            rwa [← (hQ_rect i hi).1] at hr))
      have hm1 : ∫ x in E, (quadWeylMax N x) ^ 4 ≤
          ∫ x in ⋃ i ∈ idxSet, (I_i i ∩ E), (quadWeylMax N x) ^ 4 :=
        setIntegral_mono_set hU_int (ae_of_all _ fun x ↦ pow_nonneg (quadWeylMax_nonneg N x) 4)
          hE_cov.eventuallySubset
      refine hm1.trans (setIntegral_biUnion_le idxSet (fun i ↦ I_i i ∩ E)
        (fun x ↦ pow_nonneg (quadWeylMax_nonneg N x) 4)
        (fun i hi ↦ hf_int_Icc.mono_set (Set.inter_subset_right.trans hE_sub))
        (fun _ _ ↦ measurableSet_Icc.inter hE_meas))
    have hpiece (i : ℕ) (hi : i ∈ idxSet) :
        ∫ x in I_i i ∩ E, (quadWeylMax N x) ^ 4 ≤
          (16384 * Real.pi) * (N : ℝ) ^ (4 - 2 * α) *
            ∫ p in Q_i i, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
      have hiE_meas : MeasurableSet (I_i i ∩ E) := measurableSet_Icc.inter hE_meas
      have hvol_le : volume.real (I_i i ∩ E) ≤ dx := by
        have hm := measure_mono (μ := volume) (Set.inter_subset_left : I_i i ∩ E ⊆ I_i i)
        have hfin : volume (I_i i) ≠ ⊤ := by
          dsimp [I_i]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
        have hr := ENNReal.toReal_mono hfin hm
        have hIvol : (volume (I_i i)).toReal = dx := by
          dsimp [I_i, dx]
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by
            rw [(hQ_rect i hi).1]; linarith [hdx_pos])]
          ring
        simpa [Measure.real, hIvol] using hr
      have hLHS_le : ∫ x in I_i i ∩ E, (quadWeylMax N x) ^ 4 ≤
          dx * (16 * ((N : ℝ) ^ α) ^ 4) := by
        have hint1 :
            ∫ x in I_i i ∩ E, (quadWeylMax N x) ^ 4 ≤
              ∫ _x in I_i i ∩ E, 16 * ((N : ℝ) ^ α) ^ 4 :=
          setIntegral_mono_on
            (hf_int_Icc.mono_set (Set.inter_subset_right.trans hE_sub))
            (integrableOn_const
              ((measure_mono (Set.inter_subset_right.trans hE_sub)).trans_lt
                (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne)
            hiE_meas (fun x hx ↦ by
              have hle := pow_le_pow_left₀ (quadWeylMax_nonneg N x) (hE_val x hx.2).2 4
              calc
                (quadWeylMax N x) ^ 4 ≤ (2 * (N : ℝ) ^ α) ^ 4 := hle
                _ = 16 * ((N : ℝ) ^ α) ^ 4 := by ring)
        rw [setIntegral_const, smul_eq_mul] at hint1
        exact hint1.trans (mul_le_mul_of_nonneg_right hvol_le (by positivity))
      have hQvol : volume.real (Q_i i) = dx * L_t := by
        have hrect_i : IsAxisParallelRect (Q_i i) dx L_t :=
          ⟨(i : ℝ) / (M_x : ℝ), tPt i, by dsimp [Q_i, I_i]; rw [(hQ_rect i hi).1]⟩
        rw [Measure.real, hrect_i.volume_eq, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hdx_pos.le, ENNReal.toReal_ofReal hLt_pos.le]
      have hRHS_ge : (dx * L_t) * ((1 / 16 : ℝ) * ((N : ℝ) ^ α) ^ 4) ≤
          ∫ p in Q_i i, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
        have hcomp : IsCompact (Q_i i) := isCompact_Icc.prod isCompact_Icc
        have hqmeas : MeasurableSet (Q_i i) := measurableSet_Icc.prod measurableSet_Icc
        have hcont_w : Continuous (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) :=
          ((continuous_quadWeylSum N).norm).pow 4
        have hmono :
            ∫ _p in Q_i i, (1 / 16 : ℝ) * ((N : ℝ) ^ α) ^ 4 ≤
              ∫ p in Q_i i, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
          setIntegral_mono_on (integrableOn_const hcomp.measure_lt_top.ne)
            (hcont_w.continuousOn.integrableOn_compact hcomp) hqmeas (fun p hp ↦ by
              have hle := pow_le_pow_left₀ (by positivity) (hQ_low i hi p hp) 4
              calc
                (1 / 16 : ℝ) * ((N : ℝ) ^ α) ^ 4 = ((1 / 2 : ℝ) * (N : ℝ) ^ α) ^ 4 := by ring
                _ ≤ ‖quadWeylSum N p.1 p.2‖ ^ 4 := hle)
        rwa [setIntegral_const, smul_eq_mul, hQvol] at hmono
      have hratio : (16384 * Real.pi) * (N : ℝ) ^ (4 - 2 * α) = 256 / L_t := by
        dsimp [L_t]
        have hr : ((N : ℝ) ^ (-4 + 2 * α))⁻¹ = (N : ℝ) ^ (4 - 2 * α) := by
          rw [show (-4 + 2 * α : ℝ) = -(4 - 2 * α) by ring, Real.rpow_neg hN_pos.le, inv_inv]
        rw [div_eq_mul_inv, mul_inv, one_div (64 * Real.pi), inv_inv, hr]
        ring
      have hmul := mul_le_mul_of_nonneg_left hRHS_ge
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 256) hLt_pos.le)
      have hlhs_eq : (256 / L_t) * ((dx * L_t) * ((1 / 16 : ℝ) * ((N : ℝ) ^ α) ^ 4)) =
          dx * (16 * ((N : ℝ) ^ α) ^ 4) := by
        field_simp [hLt_pos.ne']; ring
      rw [hlhs_eq, ← hratio] at hmul
      exact hLHS_le.trans hmul
    calc
      ∫ x in E, (quadWeylMax N x) ^ 4
          ≤ ∑ i ∈ idxSet, ∫ x in I_i i ∩ E, (quadWeylMax N x) ^ 4 := hE_int
      _ ≤ ∑ i ∈ idxSet, (16384 * Real.pi) * (N : ℝ) ^ (4 - 2 * α) *
            ∫ p in Q_i i, ‖quadWeylSum N p.1 p.2‖ ^ 4 := Finset.sum_le_sum hpiece
      _ = (16384 * Real.pi) * (N : ℝ) ^ (4 - 2 * α) *
            ∑ i ∈ idxSet, ∫ p in Q_i i, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
          rw [← Finset.mul_sum]
      _ = (16384 * Real.pi) * (N : ℝ) ^ (4 - 2 * α) *
            ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
          rw [Finset.sum_image (fun a ha b hb heq ↦ hQ_inj ha hb heq)]
  -- Partition `𝒬` into `𝒬_small` and `𝒬_q` for `q ∈ [Q_small + 1, Q_max]`
  let Q_small : ℕ := Nat.floor ((N : ℝ) ^ δ)
  let Q_max : ℕ :=
    Nat.floor (bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α))
  let idxOfQ : Set (ℝ × ℝ) → ℕ := fun Q ↦
    if h : Q ∈ 𝒬 then Classical.choose (Finset.mem_image.mp h) else 0
  have hidxOfQ (Q : Set (ℝ × ℝ)) (hQ : Q ∈ 𝒬) :
      idxOfQ Q ∈ idxSet ∧ Q_i (idxOfQ Q) = Q := by
    dsimp [idxOfQ]; rw [dite_eq_left hQ]
    exact Classical.choose_spec (Finset.mem_image.mp hQ)
  let 𝒬_small : Finset (Set (ℝ × ℝ)) := 𝒬.filter fun Q ↦ (approxOf (idxOfQ Q)).1 ≤ Q_small
  let 𝒬_q : ℕ → Finset (Set (ℝ × ℝ)) := fun q ↦ 𝒬.filter fun Q ↦ (approxOf (idxOfQ Q)).1 = q
  have h𝒬_part : 𝒬 ⊆ 𝒬_small ∪ (Finset.Icc (Q_small + 1) Q_max).biUnion 𝒬_q := by
    intro Q hQ
    by_cases hsm : (approxOf (idxOfQ Q)).1 ≤ Q_small
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQ, hsm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(approxOf (idxOfQ Q)).1, ?_,
        Finset.mem_filter.mpr ⟨hQ, rfl⟩⟩)
      have ha := happroxOf_spec (idxOfQ Q) (hidxOfQ Q hQ).1
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ha.2.2.2.2.1⟩
  have h𝒬_split :
      ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
        (∑ Q ∈ 𝒬_small, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) +
          ∑ q ∈ Finset.Icc (Q_small + 1) Q_max,
            ∑ Q ∈ 𝒬_q q, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
    have hnn (Q : Set (ℝ × ℝ)) : 0 ≤ ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
      setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 4)
    calc
      ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4
          ≤ ∑ Q ∈ 𝒬_small ∪ (Finset.Icc (Q_small + 1) Q_max).biUnion 𝒬_q,
              ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg h𝒬_part fun _ _ _ ↦ hnn _
      _ ≤ (∑ Q ∈ 𝒬_small, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) +
            ∑ Q ∈ (Finset.Icc (Q_small + 1) Q_max).biUnion 𝒬_q,
              ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
          sum_union_le_of_nonneg _ _ _ fun _ ↦ hnn _
      _ ≤ (∑ Q ∈ 𝒬_small, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) +
            ∑ q ∈ Finset.Icc (Q_small + 1) Q_max,
              ∑ Q ∈ 𝒬_q q, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
          add_le_add le_rfl
            (sum_biUnion_le_sum_of_nonneg _ _ _ fun _ ↦ hnn _)
  have hsm_bound :
      (N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬_small, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
        C_sm * ((Q_small : ℝ) + 1) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ 3 := by
    refine hSmallQ N hN α hα hα1 Q_small 𝒬_small
      (h𝒬_1D.subset (Finset.filter_subset _ _)) ?_ ?_
    · intro Q hQ
      have hQm := (Finset.mem_filter.mp hQ).1
      obtain ⟨hi, hQeq⟩ := hidxOfQ Q hQm
      rw [← hQeq]
      exact ⟨(idxOfQ Q : ℝ) / (M_x : ℝ), tPt (idxOfQ Q), dx, L_t, hdx_pos.le, hLt_pos.le,
        le_rfl, by dsimp [Q_i, I_i]; rw [(hQ_rect (idxOfQ Q) hi).1], (hQ_rect (idxOfQ Q) hi).2⟩
    · intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨hQm, hqsm⟩
      obtain ⟨hi, hQeq⟩ := hidxOfQ Q hQm
      rw [← hQeq]
      have ha := happroxOf_spec (idxOfQ Q) hi
      refine ⟨(approxOf (idxOfQ Q)).1, (approxOf (idxOfQ Q)).2, ha.1, hqsm, ha.2.2.1, ha.2.2.2.1,
        tPt (idxOfQ Q), ?_, ha.2.2.2.2.2⟩
      rw [show Q_i (idxOfQ Q) = I_i (idxOfQ Q) ×ˢ Set.Icc (tPt (idxOfQ Q)) (tPt (idxOfQ Q) + L_t)
        from rfl, Set.snd_image_prod (Set.nonempty_Icc.2 (by
          rw [(hQ_rect (idxOfQ Q) hi).1]; linarith [hdx_pos]))]
      exact ⟨le_rfl, by linarith [hLt_pos]⟩
  let R : ℝ := largeQErrorConst * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α)
  have hR_nn : 0 ≤ R := by dsimp [R]; have := largeQErrorConst_pos; positivity
  have hlg_bound (q : ℕ) (hq_mem : q ∈ Finset.Icc (Q_small + 1) Q_max) :
      (N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬_q q, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
        80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 * (1 / (64 * Real.pi)) *
            (∫ x in (0 : ℝ)..1, (quadWeylMax (N / q) x) ^ 4) +
          (1 / (4 * Real.pi)) *
            (2 * (q : ℝ) + 4 * Real.pi * largeQErrorConst *
              (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α)) ^ 4 := by
    have hq_range := Finset.mem_Icc.mp hq_mem
    have hq1 : 1 ≤ q := by omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hq_le_Qmax : (q : ℝ) ≤
        bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α) := by
      have h1 : (q : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hq_range.2
      exact h1.trans (Nat.floor_le (by positivity))
    have hdx_q : dx ≤ 1 / (q : ℝ) := by
      refine hdx_le.trans ?_
      rw [le_div_iff₀ hq_pos]
      calc
        (1 / (64 * Real.pi)) * (N : ℝ) ^ (-2 + α) * (q : ℝ)
            ≤ (1 / (64 * Real.pi)) * (N : ℝ) ^ (-2 + α) *
                (bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
                  (N : ℝ) ^ (2 - 2 * α)) :=
              mul_le_mul_of_nonneg_left hq_le_Qmax (by positivity)
        _ = (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 2 *
              ((N : ℝ) ^ (-2 + α) * (N : ℝ) ^ (2 - 2 * α)) := by ring
        _ = (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 2 *
              (N : ℝ) ^ (-α) := by
            rw [← Real.rpow_add hN_pos, show -2 + α + (2 - 2 * α) = -α by ring]
        _ ≤ 1 := hLarge_cond.1
    have hLt_q : L_t ≤ 1 / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hq2 : (q : ℝ) ^ 2 ≤
          bourgainDispersiveConst ^ 4 * (1 + Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (4 - 4 * α) := by
        have hp := pow_le_pow_left₀ hq_pos.le hq_le_Qmax 2
        refine hp.trans_eq ?_
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (2 - 2 * α)) 2,
          ← Real.rpow_mul hN_pos.le]
        ring_nf
      calc
        L_t * (q : ℝ) ^ 2 ≤ L_t *
            (bourgainDispersiveConst ^ 4 * (1 + Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (4 - 4 * α)) :=
          mul_le_mul_of_nonneg_left hq2 hLt_pos.le
        _ = (bourgainDispersiveConst ^ 4 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 4 *
              ((N : ℝ) ^ (-4 + 2 * α) * (N : ℝ) ^ (4 - 4 * α)) := by dsimp [L_t]; ring
        _ = (bourgainDispersiveConst ^ 4 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 4 *
              (N : ℝ) ^ (-2 * α) := by
            rw [← Real.rpow_add hN_pos, show -4 + 2 * α + (4 - 4 * α) = -2 * α by ring]
        _ ≤ 1 := hLarge_cond.2.1
    have h𝒬_q_1D : IsOneDimRectCollection (𝒬_q q) :=
      h𝒬_1D.subset (Finset.filter_subset (fun Q ↦ (approxOf (idxOfQ Q)).1 = q) 𝒬)
    have hsq_bound := largeq_single_q_L4_le (N := N) hq1 hLt_pos.le hLt_q hR_nn
      h𝒬_q_1D ?_ ?_
    · have hmul := mul_le_mul_of_nonneg_left hsq_bound (Real.rpow_nonneg hN_pos.le (4 - 2 * α))
      have hNLt : (N : ℝ) ^ (4 - 2 * α) * L_t = 1 / (64 * Real.pi) := by
        dsimp [L_t]
        rw [← mul_assoc, mul_comm ((N : ℝ) ^ (4 - 2 * α)) (1 / (64 * Real.pi)), mul_assoc,
          ← Real.rpow_add hN_pos, show 4 - 2 * α + (-4 + 2 * α) = 0 by ring,
          Real.rpow_zero, mul_one]
      have hNR : (N : ℝ) ^ 2 * R =
          largeQErrorConst * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α) := by
        dsimp [R]
        have hpow : (N : ℝ) ^ 2 * (N : ℝ) ^ (-2 * α) = (N : ℝ) ^ (2 - 2 * α) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]
          congr 1; push_cast; ring
        calc
          (N : ℝ) ^ 2 * (largeQErrorConst * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α))
              = largeQErrorConst * (1 + Real.log (N : ℝ)) ^ 2 *
                  ((N : ℝ) ^ 2 * (N : ℝ) ^ (-2 * α)) := by ring
          _ = largeQErrorConst * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α) := by
              rw [hpow]
      refine hmul.trans_eq ?_
      rw [mul_add, show 4 * Real.pi * (N : ℝ) ^ 2 * R = 4 * Real.pi * ((N : ℝ) ^ 2 * R) by ring,
        hNR]
      have hL16 : 16 * ((N : ℝ) ^ (4 - 2 * α) * L_t) = 1 / (4 * Real.pi) := by
        rw [hNLt]; field_simp [Real.pi_ne_zero]; ring
      calc
        (N : ℝ) ^ (4 - 2 * α) *
            (80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 * L_t *
              ∫ x in (0 : ℝ)..1, (quadWeylMax (N / q) x) ^ 4) +
          (N : ℝ) ^ (4 - 2 * α) *
            (16 * L_t *
              (2 * (q : ℝ) + 4 * Real.pi *
                (largeQErrorConst * (1 + Real.log (N : ℝ)) ^ 2 *
                  (N : ℝ) ^ (2 - 2 * α))) ^ 4)
            = 80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 *
                ((N : ℝ) ^ (4 - 2 * α) * L_t) *
                (∫ x in (0 : ℝ)..1, (quadWeylMax (N / q) x) ^ 4) +
              (16 * ((N : ℝ) ^ (4 - 2 * α) * L_t)) *
                (2 * (q : ℝ) + 4 * Real.pi * largeQErrorConst *
                  (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α)) ^ 4 := by ring
        _ = _ := by rw [hL16, hNLt]
    · intro Q hQ
      have hQm := (Finset.mem_filter.mp hQ).1
      obtain ⟨hi, hQeq⟩ := hidxOfQ Q hQm
      rw [← hQeq]
      exact ⟨(idxOfQ Q : ℝ) / (M_x : ℝ), tPt (idxOfQ Q), dx, L_t, hdx_pos.le, hLt_pos.le,
        hdx_q, le_rfl,
        by dsimp [Q_i, I_i]; rw [(hQ_rect (idxOfQ Q) hi).1], (hQ_rect (idxOfQ Q) hi).2⟩
    · intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨hQm, hqq⟩
      obtain ⟨hi, hQeq⟩ := hidxOfQ Q hQm
      rw [← hQeq]
      have ha := happroxOf_spec (idxOfQ Q) hi
      have hq_eq : (approxOf (idxOfQ Q)).1 = q := hqq
      refine ⟨((approxOf (idxOfQ Q)).2 : ℤ), by simpa [hq_eq] using ha.2.2.2.1, fun p hp ↦ ?_⟩
      have hp_t : |p.2 - tPt (idxOfQ Q)| ≤ L_t := by
        rcases hp with ⟨_, hp2⟩
        rw [abs_le]; exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
      have hqLt : (q : ℝ) * L_t ≤
          (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 2 *
            (N : ℝ) ^ (-2 * α) := by
        have hN_pow : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-2 * α) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        calc
          (q : ℝ) * L_t ≤
              (bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α)) *
                ((1 / (64 * Real.pi)) * (N : ℝ) ^ (-4 + 2 * α)) :=
              mul_le_mul_of_nonneg_right hq_le_Qmax hLt_pos.le
          _ = (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 2 *
                ((N : ℝ) ^ (2 - 2 * α) * (N : ℝ) ^ (-4 + 2 * α)) := by ring
          _ = (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 2 *
                (N : ℝ) ^ (-2 : ℝ) := by
              rw [← Real.rpow_add hN_pos, show 2 - 2 * α + (-4 + 2 * α) = -2 by ring]
          _ ≤ (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 2 *
                (N : ℝ) ^ (-2 * α) := mul_le_mul_of_nonneg_left hN_pow (by positivity)
      have hLt_div : L_t ≤
          (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 2 *
            (N : ℝ) ^ (-2 * α) / (q : ℝ) := (le_div_iff₀ hq_pos).mpr (by linarith)
      have hdist_pt : |tPt (idxOfQ Q) - (((approxOf (idxOfQ Q)).2 : ℤ) : ℝ) / (q : ℝ)| ≤
          bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
            (N : ℝ) ^ (-2 * α) / (q : ℝ) := by
        simpa [hq_eq] using ha.2.2.2.2.2
      have hp_R : |p.2 - (((approxOf (idxOfQ Q)).2 : ℤ) : ℝ) / (q : ℝ)| ≤ R / (q : ℝ) := by
        calc
          |p.2 - (((approxOf (idxOfQ Q)).2 : ℤ) : ℝ) / (q : ℝ)|
              ≤ |p.2 - tPt (idxOfQ Q)| +
                  |tPt (idxOfQ Q) - (((approxOf (idxOfQ Q)).2 : ℤ) : ℝ) / (q : ℝ)| :=
                abs_sub_le _ _ _
          _ ≤ L_t + bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
                (N : ℝ) ^ (-2 * α) / (q : ℝ) := add_le_add hp_t hdist_pt
          _ ≤ (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (N : ℝ)) ^ 2 *
                (N : ℝ) ^ (-2 * α) / (q : ℝ) +
              bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
                (N : ℝ) ^ (-2 * α) / (q : ℝ) := add_le_add hLt_div le_rfl
          _ = R / (q : ℝ) := by
              dsimp [R]; rw [largeQErrorConst_eq]; ring
      refine ⟨hp_R, hp_R.trans ?_⟩
      rw [div_le_div_iff₀ hq_pos (by positivity)]
      have hRq : R * (q : ℝ) ≤ 1 := by
        calc
          R * (q : ℝ) ≤
              (largeQErrorConst * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α)) *
                (bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
                  (N : ℝ) ^ (2 - 2 * α)) := mul_le_mul_of_nonneg_left hq_le_Qmax hR_nn
          _ = bourgainDispersiveConst ^ 2 * largeQErrorConst * (1 + Real.log (N : ℝ)) ^ 4 *
                ((N : ℝ) ^ (-2 * α) * (N : ℝ) ^ (2 - 2 * α)) := by ring
          _ = bourgainDispersiveConst ^ 2 * largeQErrorConst * (1 + Real.log (N : ℝ)) ^ 4 *
                (N : ℝ) ^ (2 - 4 * α) := by
              rw [← Real.rpow_add hN_pos, show -2 * α + (2 - 2 * α) = 2 - 4 * α by ring]
          _ ≤ 1 := hLarge_cond.2.2.1
      nlinarith [hq_pos]
  have hsum_all :
      (N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
        C_sm * ((Q_small : ℝ) + 1) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ 3 +
          ∑ q ∈ Finset.Icc (Q_small + 1) Q_max,
            (80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 * (1 / (64 * Real.pi)) *
                (∫ x in (0 : ℝ)..1, (quadWeylMax (N / q) x) ^ 4) +
              (1 / (4 * Real.pi)) *
                (2 * (q : ℝ) + 4 * Real.pi * largeQErrorConst *
                  (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α)) ^ 4) := by
    calc
      (N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4
          ≤ (N : ℝ) ^ (4 - 2 * α) *
              ((∑ Q ∈ 𝒬_small, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) +
                ∑ q ∈ Finset.Icc (Q_small + 1) Q_max,
                  ∑ Q ∈ 𝒬_q q, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) :=
            mul_le_mul_of_nonneg_left h𝒬_split (Real.rpow_nonneg hN_pos.le _)
      _ = ((N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬_small, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) +
            ∑ q ∈ Finset.Icc (Q_small + 1) Q_max,
              ((N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬_q q, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) := by
          rw [mul_add]; congr 1; rw [Finset.mul_sum]
      _ ≤ _ := add_le_add hsm_bound (Finset.sum_le_sum hlg_bound)
  exact hE_le_sum.trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_all (by positivity)

/-! ### Part 3: Strong Scale Induction (`prop:WeylMaximal`) & Section 1 Corollaries -/

private lemma nat_log_two_add_one_le {N : ℕ} (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) + 1 ≤ 2 * (1 + Real.log (N : ℝ)) := by
  have hpow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog_pow : Real.log ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_pow
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_nat : (Nat.log 2 N : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 N : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
  linarith

private lemma dyadic_level_inductive_L4_le {M : ℕ} (hM2 : 2 ≤ M) {ε δ C C_sm : ℝ}
    (hε : 0 < ε) (hδ_pos : 0 < δ) (hC_pos : 0 < C) (hC_sm_pos : 0 < C_sm)
    (ih : ∀ m < M, 1 ≤ m → ∫ x in (0 : ℝ)..1, (quadWeylMax m x) ^ 4 ≤ C ^ 4 * (m : ℝ) ^ (3 + 4 * ε))
    (hSmallQ :
      ∀ (N : ℕ), 2 ≤ N → ∀ (α : ℝ), 3 / 4 ≤ α → α ≤ 1 →
        ∀ (Q_small : ℕ) (𝒬 : Finset (Set (ℝ × ℝ))),
          IsOneDimRectCollection 𝒬 →
          (∀ Q ∈ 𝒬, ∃ x₀ t₀ dx dt, 0 ≤ dx ∧ 0 ≤ dt ∧
            dt ≤ (1 / (64 * Real.pi)) * (N : ℝ) ^ (-4 + 2 * α) ∧
            Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) ∧
            Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1) →
          (∀ Q ∈ 𝒬, ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q_small ∧ a ≤ q ∧ Nat.Coprime a q ∧
            ∃ t_Q ∈ Prod.snd '' Q, |t_Q - (a : ℝ) / (q : ℝ)| ≤
              bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
                (N : ℝ) ^ (-2 * α) / (q : ℝ)) →
          (N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
            C_sm * ((Q_small : ℝ) + 1) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ 3)
    (hLarge_all : ∀ {α : ℝ}, 3 / 4 ≤ α → α ≤ 1 →
      (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 2 *
          (M : ℝ) ^ (-α) ≤ 1 ∧
        (bourgainDispersiveConst ^ 4 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 4 *
          (M : ℝ) ^ (-2 * α) ≤ 1 ∧
        bourgainDispersiveConst ^ 2 * largeQErrorConst *
          (1 + Real.log (M : ℝ)) ^ 4 * (M : ℝ) ^ (2 - 4 * α) ≤ 1 ∧
        bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 *
          (M : ℝ) ^ (2 - 2 * α) ≤ (M : ℝ))
    {k : ℕ} (hk_le : k ≤ Nat.log 2 M) :
    ∫ x in {x ∈ Set.Icc (0 : ℝ) 1 |
        (M : ℝ) ^ ((3 : ℝ) / 4) < quadWeylMax M x ∧
        ((2 ^ k : ℕ) : ℝ) ≤ quadWeylMax M x ∧
        quadWeylMax M x < ((2 ^ (k + 1) : ℕ) : ℝ)}, (quadWeylMax M x) ^ 4 ≤
      (16384 * Real.pi) *
        (C_sm * (4 * (M : ℝ) ^ (2 * δ)) * (1 + Real.log (M : ℝ)) ^ 3 * (M : ℝ) ^ 3 +
          (80000 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 3 *
            (M : ℝ) ^ (-4 * δ * ε) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) +
          (1 / (4 * Real.pi)) *
            (2 * bourgainDispersiveConst ^ 2 + 4 * Real.pi * largeQErrorConst) ^ 4 *
            bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 10 *
            (M : ℝ) ^ (5 / 2 : ℝ)) := by
  have hb_pos := bourgainDispersiveConst_pos
  have hlargeQ_pos := largeQErrorConst_pos
  let c_large_base : ℝ := 2 * bourgainDispersiveConst ^ 2 + 4 * Real.pi * largeQErrorConst
  have hc_large_pos : 0 < c_large_base := by dsimp [c_large_base]; positivity
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
  let E_k : Set ℝ :=
    {x ∈ Set.Icc (0 : ℝ) 1 |
      (M : ℝ) ^ ((3 : ℝ) / 4) < quadWeylMax M x ∧
      ((2 ^ k : ℕ) : ℝ) ≤ quadWeylMax M x ∧
      quadWeylMax M x < ((2 ^ (k + 1) : ℕ) : ℝ)}
  have hEk_sub : E_k ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ hx.1
  have hEk_meas : MeasurableSet E_k :=
    measurableSet_Icc.inter
      ((measurableSet_lt measurable_const (continuous_quadWeylMax M).measurable).inter
        ((measurableSet_le measurable_const (continuous_quadWeylMax M).measurable).inter
          (measurableSet_lt (continuous_quadWeylMax M).measurable measurable_const)))
  let Q_small : ℕ := Nat.floor ((M : ℝ) ^ δ)
  have hQ_small_ge1 : 1 ≤ Q_small :=
    Nat.le_floor (by exact_mod_cast Real.one_le_rpow hM_ge1 hδ_pos.le)
  have hQ_small_add : (Q_small : ℝ) + 1 ≤ 2 * (M : ℝ) ^ δ := by
    linarith [Nat.floor_le (Real.rpow_nonneg hM_pos.le δ), Real.one_le_rpow hM_ge1 hδ_pos.le]
  have h2k_le_M : ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) := by
    have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 M := Nat.pow_le_pow_right (by decide) hk_le
    exact_mod_cast h1.trans (Nat.pow_log_le_self 2 (by omega : M ≠ 0))
  have h2k_ge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  let r : ℝ := Real.log ((2 ^ k : ℕ) : ℝ) / Real.log (M : ℝ)
  have hr_le1 : r ≤ 1 := (div_le_one hlogM_pos).mpr (Real.log_le_log (by positivity) h2k_le_M)
  let α : ℝ := max ((3 : ℝ) / 4) r
  have hα : 3 / 4 ≤ α := le_max_left _ _
  have hα1 : α ≤ 1 := max_le (by norm_num) hr_le1
  have hE_val : ∀ x ∈ E_k, (M : ℝ) ^ α ≤ quadWeylMax M x ∧ quadWeylMax M x ≤ 2 * (M : ℝ) ^ α := by
    intro x ⟨_, h34, h2lo, h2hi⟩
    have h2eq : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
    rcases le_total r (3 / 4) with hr34 | h34r
    · have h2k_le_34 : ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 4) := by
        have hlog_le := (div_le_iff₀ hlogM_pos).mp hr34
        rw [Real.rpow_def_of_pos hM_pos, ← Real.exp_log (by positivity : (0 : ℝ) < (2 ^ k : ℕ))]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [show α = 3 / 4 from max_eq_left hr34]
      exact ⟨h34.le, h2hi.le.trans (by linarith)⟩
    · have hMr : (M : ℝ) ^ r = ((2 ^ k : ℕ) : ℝ) := by
        rw [Real.rpow_def_of_pos hM_pos]; dsimp [r]
        rw [mul_div_cancel₀ _ hlogM_pos.ne', Real.exp_log (by positivity)]
      rw [show α = r from max_eq_right h34r, hMr]
      exact ⟨h2lo, h2hi.le.trans (by linarith)⟩
  have hsingle := single_level_max_L4_le hM2 hα hα1 δ hEk_sub hEk_meas hE_val hSmallQ
    (hLarge_all hα hα1)
  let Q_max : ℕ := Nat.floor
    (bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (2 - 2 * α))
  have hQmax_le_M : Q_max ≤ M := Nat.floor_le_of_le (hLarge_all hα hα1).2.2.2
  have hQmax_bound : (Q_max : ℝ) ≤
      bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) :=
    (Nat.floor_le (by positivity)).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)) (by positivity)
  have ht1 : C_sm * ((Q_small : ℝ) + 1) ^ 2 * (1 + Real.log (M : ℝ)) ^ 3 * (M : ℝ) ^ 3 ≤
      C_sm * (4 * (M : ℝ) ^ (2 * δ)) * (1 + Real.log (M : ℝ)) ^ 3 * (M : ℝ) ^ 3 := by
    have hsq : ((Q_small : ℝ) + 1) ^ 2 ≤ 4 * (M : ℝ) ^ (2 * δ) := by
      refine (pow_le_pow_left₀ (by positivity) hQ_small_add 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ δ) 2, ← Real.rpow_mul hM_pos.le]; ring_nf
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_sm_pos.le) (by positivity))
      (by positivity)
  have ht2_each (q : ℕ) (hq : q ∈ Finset.Icc (Q_small + 1) Q_max) :
      80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 * (1 / (64 * Real.pi)) *
          (∫ x in (0 : ℝ)..1, (quadWeylMax (M / q) x) ^ 4) ≤
        (80000 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (-4 * δ * ε) *
          C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) * (1 / (q : ℝ)) := by
    have hqr := Finset.mem_Icc.mp hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_le_M : q ≤ M := hqr.2.trans hQmax_le_M
    have hih := ih (M / q) (Nat.div_lt_self (by omega) (by omega))
      (Nat.div_pos hq_le_M (by omega))
    have hMq_le : ((M / q : ℕ) : ℝ) ^ (3 + 4 * ε) ≤
        (M : ℝ) ^ (3 + 4 * ε) * (q : ℝ) ^ (-(3 + 4 * ε)) := by
      have hdiv : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) :=
        (le_div_iff₀ hq_pos).mpr (by exact_mod_cast Nat.div_mul_le_self M q)
      calc
        ((M / q : ℕ) : ℝ) ^ (3 + 4 * ε) ≤ ((M : ℝ) / (q : ℝ)) ^ (3 + 4 * ε) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv (by positivity)
        _ = (M : ℝ) ^ (3 + 4 * ε) * (q : ℝ) ^ (-(3 + 4 * ε)) := by
            rw [Real.div_rpow hM_pos.le hq_pos.le _, div_eq_mul_inv, Real.rpow_neg hq_pos.le]
    have hih2 : ∫ x in (0 : ℝ)..1, (quadWeylMax (M / q) x) ^ 4 ≤
        C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) * (q : ℝ) ^ (-(3 + 4 * ε)) :=
      hih.trans <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hMq_le (by positivity)
    have hq_gt_Mδ : (M : ℝ) ^ δ ≤ (q : ℝ) := by
      have h1 : (M : ℝ) ^ δ < (Q_small : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (Q_small : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hqr.1
      linarith
    have hq_neg4ε : (q : ℝ) ^ (-4 * ε) ≤ (M : ℝ) ^ (-4 * δ * ε) := by
      rw [show (-4 * ε : ℝ) = -(4 * ε) by ring, Real.rpow_neg hq_pos.le,
        show (-4 * δ * ε : ℝ) = -(δ * (4 * ε)) by ring, Real.rpow_neg hM_pos.le,
        Real.rpow_mul hM_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hq_gt_Mδ (by positivity))
    have hq_pow_eq :
        (q : ℝ) ^ 2 * (q : ℝ) ^ (-(3 + 4 * ε)) = (q : ℝ) ^ (-4 * ε) * (1 / (q : ℝ)) := by
      rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_add hq_pos, one_div,
        ← Real.rpow_neg_one, ← Real.rpow_add hq_pos]
      congr 1; push_cast; ring
    have hlogq_sq : (1 + Real.log (q : ℝ)) ^ 2 ≤ (1 + Real.log (M : ℝ)) ^ 2 :=
      pow_le_pow_left₀
        (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ q)])
        (add_le_add_right (Real.log_le_log hq_pos (by exact_mod_cast hq_le_M)) 1) 2
    calc
      80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 * (1 / (64 * Real.pi)) *
          (∫ x in (0 : ℝ)..1, (quadWeylMax (M / q) x) ^ 4)
          ≤ 80000 * (q : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 * (1 / (64 * Real.pi)) *
              (C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) * (q : ℝ) ^ (-(3 + 4 * ε))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogq_sq (by positivity)) (by positivity)) hih2
              (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
                pow_nonneg (quadWeylMax_nonneg _ x) 4) (by positivity)
      _ = (80000 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 2 *
            ((q : ℝ) ^ (-4 * ε) * (1 / (q : ℝ))) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
          rw [← hq_pow_eq]; ring
      _ ≤ (80000 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 2 *
            ((M : ℝ) ^ (-4 * δ * ε) * (1 / (q : ℝ))) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
          gcongr
      _ = _ := by ring
  have hsum_inv : ∑ q ∈ Finset.Icc (Q_small + 1) Q_max, (1 / (q : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
    have hsub : Finset.Icc (Q_small + 1) Q_max ⊆ Finset.Icc 1 M := fun q hq ↦ by
      rw [Finset.mem_Icc] at hq ⊢; exact ⟨by omega, hq.2.trans hQmax_le_M⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_Icc_inv_le_one_add_log M hM1)
  have ht2_sum :
      ∑ q ∈ Finset.Icc (Q_small + 1) Q_max,
          80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 * (1 / (64 * Real.pi)) *
            (∫ x in (0 : ℝ)..1, (quadWeylMax (M / q) x) ^ 4) ≤
        (80000 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 3 * (M : ℝ) ^ (-4 * δ * ε) *
          C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
    calc
      ∑ q ∈ Finset.Icc (Q_small + 1) Q_max, _
          ≤ ((80000 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 2 *
              (M : ℝ) ^ (-4 * δ * ε) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε)) *
            ∑ q ∈ Finset.Icc (Q_small + 1) Q_max, (1 / (q : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum ht2_each
      _ ≤ ((80000 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 2 *
              (M : ℝ) ^ (-4 * δ * ε) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε)) *
            (1 + Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = _ := by ring
  have ht3_each (q : ℕ) (hq : q ∈ Finset.Icc (Q_small + 1) Q_max) :
      (1 / (4 * Real.pi)) *
          (2 * (q : ℝ) + 4 * Real.pi * largeQErrorConst *
            (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (2 - 2 * α)) ^ 4 ≤
        (1 / (4 * Real.pi)) * c_large_base ^ 4 *
          (1 + Real.log (M : ℝ)) ^ 8 * (M : ℝ) ^ 2 := by
    have hq_le : (q : ℝ) ≤
        bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) :=
      (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ (Q_max : ℝ)).trans hQmax_bound
    have hMpow : (M : ℝ) ^ (2 - 2 * α) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
    have hlin : 2 * (q : ℝ) + 4 * Real.pi * largeQErrorConst *
        (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (2 - 2 * α) ≤
        c_large_base * (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hMpow
        (by positivity : 0 ≤ 4 * Real.pi * largeQErrorConst * (1 + Real.log (M : ℝ)) ^ 2)
      dsimp [c_large_base]; linarith
    have hpow4 : (2 * (q : ℝ) + 4 * Real.pi * largeQErrorConst *
        (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (2 - 2 * α)) ^ 4 ≤
        c_large_base ^ 4 * (1 + Real.log (M : ℝ)) ^ 8 * (M : ℝ) ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) hlin 4).trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 2 : ℝ)) 4,
        ← Real.rpow_mul hM_pos.le]; norm_num
    calc
      (1 / (4 * Real.pi)) * (2 * (q : ℝ) + 4 * Real.pi * largeQErrorConst *
          (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (2 - 2 * α)) ^ 4
          ≤ (1 / (4 * Real.pi)) * (c_large_base ^ 4 * (1 + Real.log (M : ℝ)) ^ 8 * (M : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ = (1 / (4 * Real.pi)) * c_large_base ^ 4 * (1 + Real.log (M : ℝ)) ^ 8 * (M : ℝ) ^ 2 := by
            ring
  have ht3_sum :
      ∑ _q ∈ Finset.Icc (Q_small + 1) Q_max,
          (1 / (4 * Real.pi)) *
            (2 * (_q : ℝ) + 4 * Real.pi * largeQErrorConst *
              (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (2 - 2 * α)) ^ 4 ≤
        (1 / (4 * Real.pi)) * c_large_base ^ 4 * bourgainDispersiveConst ^ 2 *
          (1 + Real.log (M : ℝ)) ^ 10 * (M : ℝ) ^ (5 / 2 : ℝ) := by
    have hcard : ((Finset.Icc (Q_small + 1) Q_max).card : ℝ) ≤ (Q_max : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : Q_max + 1 - (Q_small + 1) ≤ Q_max)
    have hexp : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ 2 = (M : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hM_pos]; norm_num
    calc
      ∑ q ∈ Finset.Icc (Q_small + 1) Q_max, _
          ≤ ∑ _q ∈ Finset.Icc (Q_small + 1) Q_max,
              ((1 / (4 * Real.pi)) * c_large_base ^ 4 *
                (1 + Real.log (M : ℝ)) ^ 8 * (M : ℝ) ^ 2) := Finset.sum_le_sum ht3_each
      _ = ((Finset.Icc (Q_small + 1) Q_max).card : ℝ) *
            ((1 / (4 * Real.pi)) * c_large_base ^ 4 *
              (1 + Real.log (M : ℝ)) ^ 8 * (M : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ)) *
            ((1 / (4 * Real.pi)) * c_large_base ^ 4 *
              (1 + Real.log (M : ℝ)) ^ 8 * (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (hcard.trans hQmax_bound) (by positivity)
      _ = (1 / (4 * Real.pi)) * c_large_base ^ 4 * bourgainDispersiveConst ^ 2 *
            (1 + Real.log (M : ℝ)) ^ 10 * ((M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ 2) := by ring
      _ = _ := by rw [hexp]
  refine hsingle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.sum_add_distrib, ← add_assoc]
  exact add_le_add (add_le_add ht1 ht2_sum) ht3_sum

/-- **Theorem 1.1 (`prop:WeylMaximal`, `eq:mainMax`)**: for every $\varepsilon > 0$, there exists
$C > 0$ such that for every $N \in \mathbb{N}$,
$\left(\int_0^1 \left(\sup_{0 < t < 1} \|W_N(x, t)\|\right)^4 \, dx\right)^{1 / 4} \le
C N^{3 / 4 + \varepsilon}$. -/
theorem weylMaximal_L4 {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ,
      (∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  classical
  have hb_pos := bourgainDispersiveConst_pos
  have hlargeQ_pos := largeQErrorConst_pos
  obtain ⟨C_sm, hC_sm_pos, hSmallQ⟩ := smallq_rectangles_L4_le
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  let c_large_base : ℝ := 2 * bourgainDispersiveConst ^ 2 + 4 * Real.pi * largeQErrorConst
  have hc_large_pos : 0 < c_large_base := by dsimp [c_large_base]; positivity
  obtain ⟨N_c1, _, hcond1⟩ := exists_nat_mul_one_add_log_pow_rpow_neg_le
    (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) 2 (by norm_num : (0 : ℝ) < 3 / 4) zero_lt_one
  obtain ⟨N_c2, _, hcond2⟩ := exists_nat_mul_one_add_log_pow_rpow_neg_le
    (bourgainDispersiveConst ^ 4 / (64 * Real.pi)) 4 (by norm_num : (0 : ℝ) < 3 / 2) zero_lt_one
  obtain ⟨N_c3, _, hcond3⟩ := exists_nat_mul_one_add_log_pow_rpow_neg_le
    (bourgainDispersiveConst ^ 2 * largeQErrorConst) 4 zero_lt_one zero_lt_one
  obtain ⟨N_c4, _, hcond4⟩ := exists_nat_mul_one_add_log_pow_rpow_neg_le
    (bourgainDispersiveConst ^ 2) 2 (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  obtain ⟨N_t1, _, hterm1⟩ := exists_nat_mul_one_add_log_pow_rpow_neg_le
    (2 * (16384 * Real.pi) * C_sm * 4) 4
    (by linarith : 0 < 4 * ε - 2 * δ) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨N_t2, _, hterm2⟩ := exists_nat_mul_one_add_log_pow_rpow_neg_le
    (2 * (16384 * Real.pi) * (80000 / (64 * Real.pi))) 4
    (by positivity : 0 < 4 * δ * ε) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨N_t3, _, hterm3⟩ := exists_nat_mul_one_add_log_pow_rpow_neg_le
    (2 * (16384 * Real.pi) * (1 / (4 * Real.pi)) * c_large_base ^ 4 *
      bourgainDispersiveConst ^ 2) 11
    (by positivity : 0 < 1 / 2 + 4 * ε) (by norm_num : (0 : ℝ) < 1 / 4)
  let N₀ : ℕ := max 2 (max N_c1 (max N_c2 (max N_c3 (max N_c4 (max N_t1 (max N_t2 N_t3))))))
  have hN₀2 : 2 ≤ N₀ := le_max_left _ _
  let C : ℝ := max 2 (N₀ : ℝ)
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by positivity
  have hC4_ge16 : (16 : ℝ) ≤ C ^ 4 :=
    (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hC2 4)
  have hN₀_le_C : (N₀ : ℝ) ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, fun N ↦ ?_⟩
  suffices hmain : ∀ M : ℕ, 1 ≤ M →
      ∫ x in (0 : ℝ)..1, (quadWeylMax M x) ^ 4 ≤ C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [Real.zero_rpow (by positivity : (3 : ℝ) / 4 + ε ≠ 0)]
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ 4 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
        pow_nonneg (quadWeylMax_nonneg N x) 4
    refine (Real.rpow_le_rpow hint_nn (hmain N hN) (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      ← Real.rpow_natCast C 4, ← Real.rpow_mul hC_pos.le,
      ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1; · norm_num
    · congr 1; ring
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    by_cases hM_lt : M < N₀
    · have hint_le : ∫ x in (0 : ℝ)..1, (quadWeylMax M x) ^ 4 ≤ (M : ℝ) ^ 4 := by
        have hc : ∫ _x in (0 : ℝ)..1, (M : ℝ) ^ 4 = (M : ℝ) ^ 4 := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
        rw [← hc]
        exact intervalIntegral.integral_mono_on zero_le_one
          (((continuous_quadWeylMax M).pow 4).intervalIntegrable 0 1)
          intervalIntegrable_const fun x _ ↦
            pow_le_pow_left₀ (quadWeylMax_nonneg M x) (quadWeylMax_le M x) 4
      have hMC : (M : ℝ) ≤ C := (by exact_mod_cast hM_lt.le : (M : ℝ) ≤ (N₀ : ℝ)).trans hN₀_le_C
      have hM4_le_C4 : (M : ℝ) ^ 4 ≤ C ^ 4 := pow_le_pow_left₀ hM_pos.le hMC 4
      have hM_pow : (1 : ℝ) ≤ (M : ℝ) ^ (3 + 4 * ε) := Real.one_le_rpow hM_ge1 (by positivity)
      exact hint_le.trans ((by linarith : (M : ℝ) ^ 4 ≤ C ^ 4 * 1).trans
        (mul_le_mul_of_nonneg_left hM_pow (by positivity)))
    · have hM_ge : N₀ ≤ M := le_of_not_gt hM_lt
      have hM2 : 2 ≤ M := hN₀2.trans hM_ge
      have hLarge_all : ∀ {α : ℝ}, 3 / 4 ≤ α → α ≤ 1 →
          (bourgainDispersiveConst ^ 2 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 2 *
              (M : ℝ) ^ (-α) ≤ 1 ∧
            (bourgainDispersiveConst ^ 4 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 4 *
              (M : ℝ) ^ (-2 * α) ≤ 1 ∧
            bourgainDispersiveConst ^ 2 * largeQErrorConst *
              (1 + Real.log (M : ℝ)) ^ 4 * (M : ℝ) ^ (2 - 4 * α) ≤ 1 ∧
            bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 *
              (M : ℝ) ^ (2 - 2 * α) ≤ (M : ℝ) := by
        intro α hα hα1
        have hM_c1 : N_c1 ≤ M := ((le_max_left _ _).trans (le_max_right 2 _)).trans hM_ge
        have hM_c2 : N_c2 ≤ M :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 2 _))).trans hM_ge
        have hM_c3 : N_c3 ≤ M :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right 2 _)))).trans hM_ge
        have hM_c4 : N_c4 ≤ M :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 2 _))))).trans hM_ge
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith : -α ≤ -(3 / 4 : ℝ)))
            (by positivity)).trans (hcond1 M hM_c1)
        · exact (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith : -2 * α ≤ -(3 / 2 : ℝ)))
            (by positivity)).trans (hcond2 M hM_c2)
        · exact (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith : 2 - 4 * α ≤ -(1 : ℝ)))
            (by positivity)).trans (hcond3 M hM_c3)
        · have hexp : (M : ℝ) ^ (2 - 2 * α) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
          have hpow_half : (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (M : ℝ)]
            rw [← Real.rpow_add hM_pos]; norm_num
          calc
            bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 * (M : ℝ) ^ (2 - 2 * α)
                ≤ bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 *
                    (M : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = (bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 *
                  (M : ℝ) ^ (-(1 / 2 : ℝ))) * (M : ℝ) := by rw [← hpow_half]; ring
            _ ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right (hcond4 M hM_c4) hM_pos.le
            _ = (M : ℝ) := one_mul _
      let f : ℝ → ℝ := fun x ↦ (quadWeylMax M x) ^ 4
      have hf_cont : Continuous f := (continuous_quadWeylMax M).pow 4
      have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ pow_nonneg (quadWeylMax_nonneg M x) 4
      have hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
        hf_cont.continuousOn.integrableOn_compact isCompact_Icc
      let E_lo : Set ℝ :=
        {x ∈ Set.Icc (0 : ℝ) 1 | quadWeylMax M x ≤ (M : ℝ) ^ ((3 : ℝ) / 4)}
      let E_k : ℕ → Set ℝ := fun k ↦
        {x ∈ Set.Icc (0 : ℝ) 1 |
          (M : ℝ) ^ ((3 : ℝ) / 4) < quadWeylMax M x ∧
          ((2 ^ k : ℕ) : ℝ) ≤ quadWeylMax M x ∧
          quadWeylMax M x < ((2 ^ (k + 1) : ℕ) : ℝ)}
      have hElo_sub : E_lo ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ hx.1
      have hEk_sub (k : ℕ) : E_k k ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ hx.1
      let idxK : Finset ℕ := Finset.range (Nat.log 2 M + 1)
      have hE_lo_meas : MeasurableSet E_lo :=
        measurableSet_Icc.inter
          (measurableSet_le (continuous_quadWeylMax M).measurable measurable_const)
      have hE_k_meas (k : ℕ) : MeasurableSet (E_k k) :=
        measurableSet_Icc.inter
          ((measurableSet_lt measurable_const (continuous_quadWeylMax M).measurable).inter
            ((measurableSet_le measurable_const (continuous_quadWeylMax M).measurable).inter
              (measurableSet_lt (continuous_quadWeylMax M).measurable measurable_const)))
      have hcov : Set.Icc (0 : ℝ) 1 ⊆ E_lo ∪ ⋃ k ∈ idxK, E_k k := by
        intro x hx
        by_cases hlo : quadWeylMax M x ≤ (M : ℝ) ^ ((3 : ℝ) / 4)
        · exact Or.inl ⟨hx, hlo⟩
        · push Not at hlo; right
          let n : ℕ := Nat.floor (quadWeylMax M x)
          have hM34_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.one_le_rpow hM_ge1 (by norm_num)
          have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hM34_ge1.trans hlo.le)
          have hnM : n ≤ M := Nat.floor_le_of_le (quadWeylMax_le M x)
          let k : ℕ := Nat.log 2 n
          have hk_mem : k ∈ idxK :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnM))
          refine Set.mem_biUnion hk_mem ⟨hx, hlo, ?_, ?_⟩
          · have h2k : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) :=
              by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
            exact h2k.trans (Nat.floor_le (quadWeylMax_nonneg M x))
          · have hn1_le : n + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
            exact (Nat.lt_floor_add_one (quadWeylMax M x)).trans_le (by exact_mod_cast hn1_le)
      have hI_split : ∫ x in (0 : ℝ)..1, f x ≤
          (∫ x in E_lo, f x) + ∑ k ∈ idxK, ∫ x in E_k k, f x := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        let U : Set ℝ := ⋃ k ∈ idxK, E_k k
        have hU_sub : U ⊆ Set.Icc (0 : ℝ) 1 := Set.iUnion₂_subset fun k _ ↦ hEk_sub k
        have hU_meas : MeasurableSet U :=
          MeasurableSet.biUnion idxK.countable_toSet fun k _ ↦ hE_k_meas k
        have hU_int : IntegrableOn f U volume := hf_int.mono_set hU_sub
        have hElo_int : IntegrableOn f E_lo volume := hf_int.mono_set hElo_sub
        have hmono : ∫ x in Set.Icc (0 : ℝ) 1, f x ≤ ∫ x in E_lo ∪ U, f x :=
          setIntegral_mono_set (hElo_int.union hU_int) (ae_of_all _ hf_nn) hcov.eventuallySubset
        have hunion : ∫ x in E_lo ∪ U, f x ≤ (∫ x in E_lo, f x) + ∫ x in U, f x := by
          have hs : E_lo ∪ U = E_lo ∪ (U \ E_lo) := by
            ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
          have hsub_int : ∫ x in U \ E_lo, f x ≤ ∫ x in U, f x :=
            setIntegral_mono_set hU_int (ae_of_all _ hf_nn) Set.sdiff_subset.eventuallySubset
          rw [hs, setIntegral_union disjoint_sdiff_self_right (hU_meas.diff hE_lo_meas)
            hElo_int (hU_int.mono_set Set.sdiff_subset)]
          exact add_le_add le_rfl hsub_int
        have hbi : ∫ x in U, f x ≤ ∑ k ∈ idxK, ∫ x in E_k k, f x :=
          setIntegral_biUnion_le idxK E_k hf_nn
            (fun k _ ↦ hf_int.mono_set (hEk_sub k)) (fun k _ ↦ hE_k_meas k)
        exact hmono.trans (hunion.trans (add_le_add le_rfl hbi))
      have hlo_bound : ∫ x in E_lo, f x ≤ (1 / 16 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
        have hElo_fin : volume E_lo < ⊤ :=
          (measure_mono hElo_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        have hElo_vol : volume.real E_lo ≤ 1 := by
          have h := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
            (measure_mono hElo_sub)
          simpa [Measure.real, Real.volume_Icc] using h
        have hpt_lo : ∀ x ∈ E_lo, f x ≤ (M : ℝ) ^ 3 := fun x hx ↦ by
          refine (pow_le_pow_left₀ (quadWeylMax_nonneg M x) hx.2 4).trans_eq ?_
          rw [← Real.rpow_natCast ((M : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hM_pos.le]; norm_num
        have hint_lo : ∫ x in E_lo, f x ≤ volume.real E_lo * (M : ℝ) ^ 3 := by
          have hm := setIntegral_mono_on (hf_int.mono_set hElo_sub)
            (integrableOn_const hElo_fin.ne) hE_lo_meas hpt_lo
          rwa [setIntegral_const, smul_eq_mul] at hm
        have hM3_le : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ (3 + 4 * ε) := by
          rw [← Real.rpow_natCast (M : ℝ) 3]
          exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by push_cast; linarith)
        have h16 : (1 : ℝ) ≤ (1 / 16 : ℝ) * C ^ 4 := by linarith
        calc
          ∫ x in E_lo, f x ≤ 1 * (M : ℝ) ^ 3 :=
              hint_lo.trans (mul_le_mul_of_nonneg_right hElo_vol (by positivity))
          _ ≤ ((1 / 16 : ℝ) * C ^ 4) * (M : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right h16 (by positivity)
          _ ≤ (1 / 16 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) :=
              mul_le_mul_of_nonneg_left hM3_le (by positivity)
      have hidxK_card : (idxK.card : ℝ) ≤ 2 * (1 + Real.log (M : ℝ)) := by
        rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
        exact nat_log_two_add_one_le hM2
      have hsum_K : ∑ k ∈ idxK, ∫ x in E_k k, f x ≤
          (3 / 4 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
        let B₁ : ℝ :=
          (16384 * Real.pi) * (C_sm * (4 * (M : ℝ) ^ (2 * δ)) * (1 + Real.log (M : ℝ)) ^ 3 *
            (M : ℝ) ^ 3)
        let B₂ : ℝ :=
          (16384 * Real.pi) * ((80000 / (64 * Real.pi)) * (1 + Real.log (M : ℝ)) ^ 3 *
            (M : ℝ) ^ (-4 * δ * ε) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε))
        let B₃ : ℝ :=
          (16384 * Real.pi) * ((1 / (4 * Real.pi)) * c_large_base ^ 4 *
            bourgainDispersiveConst ^ 2 * (1 + Real.log (M : ℝ)) ^ 10 * (M : ℝ) ^ (5 / 2 : ℝ))
        have hstep1 : ∑ k ∈ idxK, ∫ x in E_k k, f x ≤
            2 * (1 + Real.log (M : ℝ)) * (B₁ + B₂ + B₃) := by
          calc
            ∑ k ∈ idxK, ∫ x in E_k k, f x ≤ ∑ _k ∈ idxK, (B₁ + B₂ + B₃) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hlev := dyadic_level_inductive_L4_le hM2 hε hδ_pos hC_pos hC_sm_pos ih
                  hSmallQ hLarge_all (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
                exact hlev.trans_eq (by dsimp [B₁, B₂, B₃, c_large_base]; ring)
            _ = (idxK.card : ℝ) * (B₁ + B₂ + B₃) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * (1 + Real.log (M : ℝ)) * (B₁ + B₂ + B₃) :=
                mul_le_mul_of_nonneg_right hidxK_card
                  (by have := Real.log_nonneg hM_ge1; dsimp [B₁, B₂, B₃]; positivity)
        have hB₁_le : 2 * (1 + Real.log (M : ℝ)) * B₁ ≤
            (1 / 4 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
          have hM_t1 : N_t1 ≤ M :=
            ((le_max_left _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans ((le_max_right _ _).trans
                ((le_max_right _ _).trans (le_max_right 2 _)))))).trans hM_ge
          have hcond := hterm1 M hM_t1
          have hpow1 : (M : ℝ) ^ 3 * (M : ℝ) ^ (2 * δ) =
              (M : ℝ) ^ (-(4 * ε - 2 * δ)) * (M : ℝ) ^ (3 + 4 * ε) := by
            rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
            congr 1; push_cast; ring
          have hC4_ge1 : (1 : ℝ) ≤ C ^ 4 := by linarith
          calc
            2 * (1 + Real.log (M : ℝ)) * B₁
                = (2 * (16384 * Real.pi) * C_sm * 4) * (1 + Real.log (M : ℝ)) ^ 4 *
                    ((M : ℝ) ^ 3 * (M : ℝ) ^ (2 * δ)) := by dsimp [B₁]; ring
            _ = ((2 * (16384 * Real.pi) * C_sm * 4) * (1 + Real.log (M : ℝ)) ^ 4 *
                    (M : ℝ) ^ (-(4 * ε - 2 * δ))) * (M : ℝ) ^ (3 + 4 * ε) := by rw [hpow1]; ring
            _ ≤ (1 / 4 : ℝ) * (M : ℝ) ^ (3 + 4 * ε) :=
                mul_le_mul_of_nonneg_right hcond (by positivity)
            _ ≤ (1 / 4 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (le_mul_of_one_le_left (by positivity) hC4_ge1) (by norm_num)
        have hB₂_le : 2 * (1 + Real.log (M : ℝ)) * B₂ ≤
            (1 / 4 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
          have hM_t2 : N_t2 ≤ M :=
            ((le_max_left _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans ((le_max_right _ _).trans
                ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 2 _))))))).trans
              hM_ge
          have hcond := hterm2 M hM_t2
          calc
            2 * (1 + Real.log (M : ℝ)) * B₂
                = ((2 * (16384 * Real.pi) * (80000 / (64 * Real.pi))) *
                    (1 + Real.log (M : ℝ)) ^ 4 * (M : ℝ) ^ (-(4 * δ * ε))) *
                    (C ^ 4 * (M : ℝ) ^ (3 + 4 * ε)) := by
                  dsimp [B₂]; rw [show -4 * δ * ε = -(4 * δ * ε) by ring]; ring
            _ ≤ (1 / 4 : ℝ) * (C ^ 4 * (M : ℝ) ^ (3 + 4 * ε)) :=
                mul_le_mul_of_nonneg_right hcond (by positivity)
            _ = (1 / 4 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by ring
        have hB₃_le : 2 * (1 + Real.log (M : ℝ)) * B₃ ≤
            (1 / 4 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
          have hM_t3 : N_t3 ≤ M :=
            ((le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans ((le_max_right _ _).trans
                ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 2 _))))))).trans
              hM_ge
          have hcond := hterm3 M hM_t3
          have hpow3 : (M : ℝ) ^ (5 / 2 : ℝ) =
              (M : ℝ) ^ (-(1 / 2 + 4 * ε)) * (M : ℝ) ^ (3 + 4 * ε) := by
            rw [← Real.rpow_add hM_pos]; congr 1; ring
          have hC4_ge1 : (1 : ℝ) ≤ C ^ 4 := by linarith
          calc
            2 * (1 + Real.log (M : ℝ)) * B₃
                = (2 * (16384 * Real.pi) * (1 / (4 * Real.pi)) * c_large_base ^ 4 *
                    bourgainDispersiveConst ^ 2) * (1 + Real.log (M : ℝ)) ^ 11 *
                    (M : ℝ) ^ (5 / 2 : ℝ) := by dsimp [B₃]; ring
            _ = ((2 * (16384 * Real.pi) * (1 / (4 * Real.pi)) * c_large_base ^ 4 *
                    bourgainDispersiveConst ^ 2) * (1 + Real.log (M : ℝ)) ^ 11 *
                    (M : ℝ) ^ (-(1 / 2 + 4 * ε))) * (M : ℝ) ^ (3 + 4 * ε) := by rw [hpow3]; ring
            _ ≤ (1 / 4 : ℝ) * (M : ℝ) ^ (3 + 4 * ε) :=
                mul_le_mul_of_nonneg_right hcond (by positivity)
            _ ≤ (1 / 4 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (le_mul_of_one_le_left (by positivity) hC4_ge1) (by norm_num)
        refine hstep1.trans ?_
        rw [mul_add, mul_add]; linarith
      have hrhs_nn : 0 ≤ C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := by positivity
      calc
        ∫ x in (0 : ℝ)..1, f x ≤ (∫ x in E_lo, f x) + ∑ k ∈ idxK, ∫ x in E_k k, f x := hI_split
        _ ≤ (1 / 16 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) +
              (3 / 4 : ℝ) * C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := add_le_add hlo_bound hsum_K
        _ = (13 / 16 : ℝ) * (C ^ 4 * (M : ℝ) ^ (3 + 4 * ε)) := by ring
        _ ≤ 1 * (C ^ 4 * (M : ℝ) ^ (3 + 4 * ε)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hrhs_nn
        _ = C ^ 4 * (M : ℝ) ^ (3 + 4 * ε) := one_mul _

/-- Circle formulation of Theorem 1.1 (`prop:WeylMaximal`) on `UnitAddCircle`. -/
theorem weylMaximal_L4_circle {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ,
      (∫ x : UnitAddCircle, (quadWeylMaxCircle N x) ^ 4 ∂AddCircle.haarAddCircle) ^
          ((1 : ℝ) / 4) ≤ C * (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  obtain ⟨C, hC, hbound⟩ := weylMaximal_L4 hε
  refine ⟨C, hC, fun N ↦ ?_⟩
  have heq : ∫ x : UnitAddCircle, (quadWeylMaxCircle N x) ^ 4 ∂AddCircle.haarAddCircle =
      ∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ 4 := by
    simp_rw [← Real.rpow_natCast _ 4]
    exact integral_quadWeylMaxCircle_rpow_eq_intervalIntegral N 4
  rw [heq]; exact hbound N

/-- General $L^p([0, 1])$ maximal estimate for `0 < p ≤ 4` (Section 1, `eq:conjecture` for
constant coefficients $a_n = 1$). -/
theorem weylMaximal_Lp {p : ℝ} (hp0 : 0 < p) (hp4 : p ≤ 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ,
      (∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ p) ^ (1 / p) ≤
        C * (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  obtain ⟨C, hC, hL4⟩ := weylMaximal_L4 hε
  refine ⟨C, hC, fun N ↦ ?_⟩
  let g : UnitAddCircle → ℝ := quadWeylMaxCircle N
  have hg_memLp (r : ℝ) : MemLp g (ENNReal.ofReal r) AddCircle.haarAddCircle :=
    ((continuous_quadWeylMaxCircle N).memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) AddCircle.haarAddCircle).mono_exponent le_top
  have hle : eLpNorm g (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
      eLpNorm g (ENNReal.ofReal 4) AddCircle.haarAddCircle :=
    MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp4)
  have hconv (r : ℝ) (hr : 0 < r) :
      eLpNorm g (ENNReal.ofReal r) AddCircle.haarAddCircle =
        ENNReal.ofReal ((∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ r) ^ (1 / r)) := by
    rw [(hg_memLp r).eLpNorm_eq_integral_rpow_norm (by simp [hr]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le, one_div]
    congr 2
    rw [show (fun x : UnitAddCircle ↦ ‖g x‖ ^ r) = fun x : UnitAddCircle ↦ (g x) ^ r from
      funext fun x ↦ congrArg (· ^ r) (Real.norm_of_nonneg (quadWeylMaxCircle_nonneg N x))]
    exact integral_quadWeylMaxCircle_rpow_eq_intervalIntegral N r
  rw [hconv p hp0, hconv 4 (by norm_num)] at hle
  have h4_nn : 0 ≤ (∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one
      fun x _ ↦ Real.rpow_nonneg (quadWeylMax_nonneg N x) 4) _
  have hreal := (ENNReal.ofReal_le_ofReal_iff h4_nn).1 hle
  have h4_eq : (∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) =
      (∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ 4) ^ ((1 : ℝ) / 4) := by
    congr 2; ext x; norm_cast
  exact (hreal.trans_eq h4_eq).trans (hL4 N)

/-- **Measurable time-selection $L^4([0, 1])$ bound** (Section 1.2): for every $\varepsilon > 0$,
there exists $C > 0$ such that for all $N \in \mathbb{N}$ and every measurable
$t : \mathbb{R} \to \mathbb{R}$,
$\left(\int_0^1 \|W_N(x, t(x))\|^4 \, dx\right)^{1 / 4} \le C N^{3 / 4 + \varepsilon}$. -/
theorem weylSum_measurable_time_L4 {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (N : ℕ) (t : ℝ → ℝ), Measurable t →
      (∫ x in (0 : ℝ)..1, ‖quadWeylSum N x (t x)‖ ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  obtain ⟨C, hC, hL4⟩ := weylMaximal_L4 hε
  refine ⟨C, hC, fun N t ht ↦ ?_⟩
  let f : ℝ → ℝ := fun x ↦ ‖quadWeylSum N x (t x)‖ ^ 4
  have hf_meas : Measurable f :=
    (((continuous_quadWeylSum N).measurable.comp (measurable_id.prodMk ht)).norm).pow_const 4
  have hmax_int : IntegrableOn (fun x ↦ (quadWeylMax N x) ^ 4) (Set.Ioc 0 1) volume :=
    ((continuous_quadWeylMax N).pow 4).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hf_int : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine hmax_int.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_quadWeylSum_le_quadWeylMax N x (t x)) 4
  have hint_le : ∫ x in (0 : ℝ)..1, f x ≤ ∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ 4 :=
    intervalIntegral.integral_mono_on zero_le_one hf_int
      (((continuous_quadWeylMax N).pow 4).intervalIntegrable 0 1)
      fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_quadWeylSum_le_quadWeylMax N x (t x)) 4
  have hf_nn : 0 ≤ ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ by dsimp [f]; positivity
  exact (Real.rpow_le_rpow hf_nn hint_le (by norm_num)).trans (hL4 N)

/-- **Weyl-sum case of the periodic Schrödinger maximal conjecture** (`eq:conjecture` for
$a_n = 1$ and $1 \le p \le 4$). -/
theorem schrodingerMaximalConjectureAt_weyl_const {p : ℝ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (∫ x in (0 : ℝ)..1,
        (AddCircle.periodicSchrodingerMax (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) ^
          (1 / p) ≤
        C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
          (∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖(1 : ℂ)‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, hLp⟩ := weylMaximal_Lp (by linarith : 0 < p) hp4 hε
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  have hsum : (∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖(1 : ℂ)‖ ^ 2) ^ ((1 : ℝ) / 2) =
      (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
    simp [hcard]
  have hrpow : (N : ℝ) ^ ((3 : ℝ) / 4 + ε) =
      (N : ℝ) ^ ((1 : ℝ) / 4 + ε) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hN)]; congr 1; ring
  simp_rw [← quadWeylMax_def]
  rw [hsum, mul_assoc, ← hrpow]
  exact hLp N

end Papers.arxiv_2011_09885
end
end
