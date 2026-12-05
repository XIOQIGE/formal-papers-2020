module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06961.BatchedIGDBase

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Batched IGD Dual Price Boundedness and Master Regret Bound (Section 6.5)

Formalizes Lemma `\ref{lem:batch}` (`lem_batch`, `norm_bigdPrice_le`), pointwise batched
telescoping and consumption bounds, the Fubini identity `integral_dualLQ_bigdPrice_eq`, and the
master expected-dual regret bound `bigd_expected_sub_dualLt_le`.

## Main declarations

* `bigdPrice_le_step_sum`, `lem_batch`, `norm_bigdPrice_le`.
* `bigd_virtual_sub_actual_reward_le`, `bigd_telescoping_sum_le`,
  `bigd_cum_consumption_sub_cap_le`, `bigd_virtual_sub_actual_reward_bound`.
* `integrable_dualLt_bigdPrice`, `integral_dualLQ_bigdPrice_eq`, `bigd_expected_sub_dualLt_le`.

## Source correspondence

Supports Section 6.5 and Appendix D (Lemma `\ref{lem:batch}` and proof of Theorem
`\ref{thm:batch}`) of `arXiv:2012.06961`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Lemma `lem:batch`: Batched Dual Price Boundedness -/

section BIGDPriceBounds

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}

/-- Deterministic step-sum upper bound on `bigdPrice` (for Bochner integrability). -/
theorem bigdPrice_le_step_sum (h : AssumptionOne X f g q) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (K : ℕ) {α : ℝ} (hα : 0 ≤ α) (l : ℕ) (H : Fin T → Θ) (i : Fin m) :
    bigdPrice g γ xSel K α l H i ≤
      (l : ℝ) * (α * ∑ t : Fin T, (1 + |γ t i|)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [bigdPrice_succ]
    have hsum_nn : 0 ≤ ∑ t : Fin T, (1 + |γ t i|) :=
      Finset.sum_nonneg fun t _ ↦ by positivity
    refine max_le ?_ (by positivity)
    have hbatch : ∑ t ∈ batchFinset T K l,
        (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i) ≤
        ∑ t : Fin T, (1 + |γ t i|) := by
      calc ∑ t ∈ batchFinset T K l,
            (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i)
          ≤ ∑ t ∈ batchFinset T K l, (1 + |γ t i|) := Finset.sum_le_sum fun t _ ↦ by
            have hg1 :=
              h.g_le_one _ (bigdVirtualAction_mem_X (g := g) (γ := γ) (K := K) (α := α)
                hxSel_mem H t) (H t) i
            linarith [neg_le_abs (γ t i)]
        _ ≤ ∑ t : Fin T, (1 + |γ t i|) :=
            Finset.sum_le_univ_sum_of_nonneg fun t ↦ by positivity
    have hmul := mul_le_mul_of_nonneg_left hbatch hα
    push_cast
    linarith

/-- **Lemma `lem:batch`** (Appendix D): for every batch index `l : ℕ`, trajectory `H`, and resource
`i : Fin m`, `bigdPrice g γ xSel K α l H i ≤ q + α * K`. -/
theorem lem_batch (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    {γ : Fin T → Fin m → ℝ} (hγ_nonneg : ∀ t i, 0 ≤ γ t i)
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 ≤ α)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    (l : ℕ) (H : Fin T → Θ) (i : Fin m) :
    bigdPrice g γ xSel K α l H i ≤ q + α * (K : ℝ) := by
  induction l generalizing i with
  | zero => simp only [bigdPrice_zero, Pi.zero_apply]; have := h.q_pos; positivity
  | succ l ih =>
    rw [bigdPrice_succ]
    refine max_le ?_ (by have := h.q_pos; positivity)
    let p : Fin m → ℝ := bigdPrice g γ xSel K α l H
    by_cases hpq : p i ≤ q
    · have hsum : ∑ t ∈ batchFinset T K l,
          (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i) ≤ (K : ℝ) := by
        calc ∑ t ∈ batchFinset T K l,
              (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i)
            ≤ ∑ _t ∈ batchFinset T K l, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
              linarith [h.g_le_one _ (bigdVirtualAction_mem_X (g := g) (γ := γ) (K := K) (α := α)
                hxSel_mem H t) (H t) i, hγ_nonneg t i]
          _ = ((batchFinset T K l).card : ℝ) := by simp
          _ ≤ (K : ℝ) := by exact_mod_cast card_batchFinset_le T hK l
      have hmul := mul_le_mul_of_nonneg_left hsum hα
      change p i + α * ∑ t ∈ batchFinset T K l,
        (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i) ≤ q + α * (K : ℝ)
      linarith
    · push Not at hpq
      have hsum_np : ∑ t ∈ batchFinset T K l,
          (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i) ≤ 0 := by
        refine Finset.sum_nonpos fun t ht ↦ ?_
        have hpt : bigdPrice g γ xSel K α (t.1 / K) H = p := by
          rw [mem_batchFinset_iff.mp ht]
        have hxT_eq : bigdVirtualAction g γ xSel K α H t = xSel p (H t) := by
          rw [bigdVirtualAction_def, hpt]
        have hg_zero : g (bigdVirtualAction g γ xSel K α H t) (H t) i = 0 := by
          rw [hxT_eq]
          by_contra hne
          have hx_mem : xSel p (H t) ∈ X := hxSel_mem p (H t)
          have hpos : 0 < g (xSel p (H t)) (H t) i :=
            lt_of_le_of_ne (h.g_nonneg _ hx_mem (H t) i) (Ne.symm hne)
          have hf_le := h.f_le_q_mul_g _ hx_mem (H t) i hpos
          have hsingle : p i * g (xSel p (H t)) (H t) i ≤
            ∑ j : Fin m, p j * g (xSel p (H t)) (H t) j :=
            Finset.single_le_sum
              (fun j _ ↦ mul_nonneg (bigdPrice_nonneg l H j) (h.g_nonneg _ hx_mem (H t) j))
              (Finset.mem_univ i)
          have hopt := hxSel_opt p (H t)
          have hnn := dualH_nonneg h hf0 p (H t)
          nlinarith
        linarith [hγ_nonneg t i]
      have hmul : α * ∑ t ∈ batchFinset T K l,
          (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα hsum_np
      change p i + α * ∑ t ∈ batchFinset T K l,
        (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i) ≤ q + α * (K : ℝ)
      linarith [ih i]

/-- `ℓ_∞` norm form of **Lemma `lem:batch`**: `‖bigdPrice ... l H‖ ≤ q + α * K`. -/
theorem norm_bigdPrice_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    {γ : Fin T → Fin m → ℝ} (hγ_nonneg : ∀ t i, 0 ≤ γ t i)
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 ≤ α)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    (l : ℕ) (H : Fin T → Θ) :
    ‖bigdPrice g γ xSel K α l H‖ ≤ q + α * (K : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by have := h.q_pos; positivity)]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (bigdPrice_nonneg l H i)]
  exact lem_batch h hf0 hγ_nonneg hK hα hxSel_mem hxSel_opt l H i

end BIGDPriceBounds

/-! ### 2. Pointwise Batched Telescoping, Virtual-vs-Actual, and Consumption Bounds -/

section PointwiseBIGDBounds

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

private lemma sum_indicator_prefix_gt_le_batch {T : ℕ} (a : Fin T → ℝ)
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1) (C : ℝ) :
    ∑ t : Fin T, (if C < ∑ s ∈ Finset.univ.filter (· ≤ t), a s then a t else 0) ≤
      max ((∑ t : Fin T, a t) - (C - 1)) 0 := by
  classical
  let A : Finset (Fin T) :=
    Finset.univ.filter (fun t : Fin T ↦ C < ∑ s ∈ Finset.univ.filter (· ≤ t), a s)
  rw [show (∑ t : Fin T, if C < ∑ s ∈ Finset.univ.filter (· ≤ t), a s then a t else 0) =
      ∑ t ∈ A, a t from (Finset.sum_filter _ _).symm]
  by_cases hA : A.Nonempty
  · let t₀ : Fin T := A.min' hA
    have hA_sub : A ⊆ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ t) := fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, Finset.min'_le A t ht⟩
    have hsum_le : ∑ t ∈ A, a t ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ t), a t :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun t _ _ ↦ ha0 t
    have hpart : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ t), a t) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t < t₀), a t) = ∑ t : Fin T, a t := by
      have hnot : Finset.univ.filter (fun t : Fin T ↦ ¬ t₀ ≤ t) =
          Finset.univ.filter (fun t : Fin T ↦ t < t₀) := by ext t; simp [not_le]
      rw [← hnot]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t₀ ≤ t) a
    have hpref : ∑ s ∈ Finset.univ.filter (· ≤ t₀), a s =
        a t₀ + ∑ s ∈ Finset.univ.filter (· < t₀), a s := by
      have hset : Finset.univ.filter (fun s : Fin T ↦ s ≤ t₀) =
          insert t₀ (Finset.univ.filter (fun s : Fin T ↦ s < t₀)) := by
        ext s; simp [le_iff_eq_or_lt]
      have hnotmem : t₀ ∉ Finset.univ.filter (fun s : Fin T ↦ s < t₀) := by simp
      rw [hset, Finset.sum_insert hnotmem]
    have hgt : C < ∑ s ∈ Finset.univ.filter (· ≤ t₀), a s :=
      (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
    exact (show ∑ t ∈ A, a t ≤ (∑ t : Fin T, a t) - (C - 1) by linarith [ha1 t₀]).trans
      (le_max_left _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
    exact le_max_right _ _

/-- Pointwise virtual-vs-actual reward bound for `B-IGD(γ, K, α)`. -/
theorem bigd_virtual_sub_actual_reward_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (K : ℕ) (α : ℝ) (H : Fin T → Θ) :
    ∑ t : Fin T,
        (f (bigdVirtualAction g γ xSel K α H t) (H t) -
          f (bigdAction g c γ xSel K α H t) (H t)) ≤
      q * ∑ i : Fin m,
        max ((∑ t : Fin T, g (bigdVirtualAction g γ xSel K α H t) (H t) i) - (c i - 1)) 0 := by
  classical
  let xV : Fin T → Fin k → ℝ := bigdVirtualAction g γ xSel K α H
  let xA : Fin T → Fin k → ℝ := bigdAction g c γ xSel K α H
  have hxV_mem : ∀ t : Fin T, xV t ∈ X := fun t ↦
    bigdVirtualAction_mem_X (g := g) (γ := γ) (K := K) (α := α) hxSel_mem H t
  have hg_le_virt : ∀ (s : Fin T) (i : Fin m), g (xA s) (H s) i ≤ g (xV s) (H s) i := fun s i ↦ by
    dsimp only [xA]
    rw [bigdAction_def]
    split_ifs
    · exact le_rfl
    · rw [h.g_zero]; exact h.g_nonneg _ (hxV_mem s) (H s) i
  have hper_t : ∀ t : Fin T, f (xV t) (H t) - f (xA t) (H t) ≤
      q * ∑ i : Fin m, if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
        then g (xV t) (H t) i else 0 := fun t ↦ by
    dsimp only [xA]
    rw [bigdAction_def]
    split_ifs with hcap
    · rw [sub_self]
      refine mul_nonneg h.q_pos.le (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs
      · exact h.g_nonneg _ (hxV_mem t) (H t) i
      · exact le_rfl
    · push Not at hcap
      obtain ⟨i₀, hi₀⟩ := hcap
      have hrem_nn := bigdRemCap_nonneg (g := g) (γ := γ) (xSel := xSel) (K := K) (α := α)
        hc h.g_zero t.1 H i₀
      have hg_pos : 0 < g (xV t) (H t) i₀ := lt_of_le_of_lt hrem_nn hi₀
      have hf_le := h.f_le_q_mul_g _ (hxV_mem t) (H t) i₀ hg_pos
      have hf0_nn := (zeroActionNonneg_iff.mp hf0) (H t)
      have hrem_eq := bigdRemCap_eq_sub_sum (g := g) (c := c) (γ := γ) (xSel := xSel)
        (K := K) (α := α) t.2.le H i₀
      have hsum_le : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1), g (xA s) (H s) i₀ ≤
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s < t), g (xV s) (H s) i₀ := by
        have hfeq : Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1) =
            Finset.univ.filter (fun s : Fin T ↦ s < t) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        rw [hfeq]; exact Finset.sum_le_sum fun s _ ↦ hg_le_virt s i₀
      have hpref : ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i₀ =
          g (xV t) (H t) i₀ + ∑ s ∈ Finset.univ.filter (· < t), g (xV s) (H s) i₀ := by
        have hset : Finset.univ.filter (fun s : Fin T ↦ s ≤ t) =
            insert t (Finset.univ.filter (fun s : Fin T ↦ s < t)) := by
          ext s; simp [le_iff_eq_or_lt]
        have hnotmem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s < t) := by simp
        rw [hset, Finset.sum_insert hnotmem]
      have hci₀ : c i₀ < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i₀ := by linarith
      have hsingle : g (xV t) (H t) i₀ ≤ ∑ i : Fin m,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
          then g (xV t) (H t) i else 0 := by
        have h1 := Finset.single_le_sum (f := fun i : Fin m ↦
            if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
            then g (xV t) (H t) i else 0)
          (fun i _ ↦ by
            split_ifs
            · exact h.g_nonneg _ (hxV_mem t) (H t) i
            · exact le_rfl)
          (Finset.mem_univ i₀)
        simpa [hci₀] using h1
      have hqmul := mul_le_mul_of_nonneg_left hsingle h.q_pos.le
      linarith
  calc ∑ t : Fin T, (f (xV t) (H t) - f (xA t) (H t))
      ≤ ∑ t : Fin T, q * ∑ i : Fin m,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
          then g (xV t) (H t) i else 0 := Finset.sum_le_sum fun t _ ↦ hper_t t
    _ = q * ∑ i : Fin m, ∑ t : Fin T,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
          then g (xV t) (H t) i else 0 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ q * ∑ i : Fin m, max ((∑ t : Fin T, g (xV t) (H t) i) - (c i - 1)) 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          sum_indicator_prefix_gt_le_batch (fun t ↦ g (xV t) (H t) i)
            (fun t ↦ h.g_nonneg _ (hxV_mem t) (H t) i)
            (fun t ↦ h.g_le_one _ (hxV_mem t) (H t) i) (c i)) h.q_pos.le

private lemma bigdPrice_eq_zero_of_one_le_gamma (h : AssumptionOne X f g q)
    {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (K : ℕ) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin m} (hγ1 : ∀ t : Fin T, 1 ≤ γ t i) (l : ℕ) (H : Fin T → Θ) :
    bigdPrice g γ xSel K α l H i = 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [bigdPrice_succ, ih, zero_add]
    have hsum_np : ∑ t ∈ batchFinset T K l,
        (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i) ≤ 0 :=
      Finset.sum_nonpos fun t _ ↦ by
        linarith [h.g_le_one _ (bigdVirtualAction_mem_X (g := g) (γ := γ) (K := K) (α := α)
          hxSel_mem H t) (H t) i, hγ1 t]
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hα hsum_np)

/-- **Pointwise batched telescoping dual-norm bound (Bound I)**: valid for ALL `T, K ≥ 1` and
`α > 0` without requiring `K ∣ T`. -/
theorem bigd_telescoping_sum_le (h : AssumptionOne X f g q)
    {γ : Fin T → Fin m → ℝ}
    (hγ_bound : ∀ i : Fin m, (∀ t : Fin T, 0 ≤ γ t i ∧ γ t i ≤ 1) ∨ (∀ t : Fin T, 1 ≤ γ t i))
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) (H : Fin T → Θ) :
    ∑ t : Fin T, ∑ i : Fin m,
        bigdPrice g γ xSel K α (t.1 / K) H i *
          (γ t i - g (bigdVirtualAction g γ xSel K α H t) (H t) i) ≤
      (m : ℝ) * (T : ℝ) * (K : ℝ) * α / 2 := by
  rw [Finset.sum_comm]
  calc ∑ i : Fin m, ∑ t : Fin T,
          bigdPrice g γ xSel K α (t.1 / K) H i *
            (γ t i - g (bigdVirtualAction g γ xSel K α H t) (H t) i)
      ≤ ∑ _i : Fin m, ((T : ℝ) * (K : ℝ) * α / 2) := Finset.sum_le_sum fun i _ ↦ by
        rcases hγ_bound i with h01 | hge1
        · rw [← sum_batchFinset_eq_univ hK]
          have hbatch : ∀ l : ℕ,
              ∑ t ∈ batchFinset T K l,
                bigdPrice g γ xSel K α (t.1 / K) H i *
                  (γ t i - g (bigdVirtualAction g γ xSel K α H t) (H t) i) ≤
              (1 / (2 * α)) *
                (bigdPrice g γ xSel K α l H i ^ 2 - bigdPrice g γ xSel K α (l + 1) H i ^ 2) +
                (α / 2) * ((batchFinset T K l).card : ℝ) ^ 2 := fun l ↦ by
            set p := bigdPrice g γ xSel K α l H i
            set D := ∑ t ∈ batchFinset T K l,
              (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i)
            set a := p + α * D
            have hlhs : ∑ t ∈ batchFinset T K l,
                bigdPrice g γ xSel K α (t.1 / K) H i *
                  (γ t i - g (bigdVirtualAction g γ xSel K α H t) (H t) i) = p * (-D) := by
              have h1 : ∑ t ∈ batchFinset T K l,
                  bigdPrice g γ xSel K α (t.1 / K) H i *
                    (γ t i - g (bigdVirtualAction g γ xSel K α H t) (H t) i) =
                  ∑ t ∈ batchFinset T K l,
                    p * (-(g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i)) :=
                Finset.sum_congr rfl fun t ht ↦ by
                  rw [mem_batchFinset_iff.mp ht]; ring
              rw [h1, ← Finset.mul_sum, Finset.sum_neg_distrib]
            have hD_abs : |D| ≤ ((batchFinset T K l).card : ℝ) := by
              calc |D| ≤ ∑ t ∈ batchFinset T K l,
                    |g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _t ∈ batchFinset T K l, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
                    have hg0 := h.g_nonneg _
                      (bigdVirtualAction_mem_X (g := g) (γ := γ) (K := K) (α := α) hxSel_mem H t)
                      (H t) i
                    have hg1 := h.g_le_one _
                      (bigdVirtualAction_mem_X (g := g) (γ := γ) (K := K) (α := α) hxSel_mem H t)
                      (H t) i
                    have hγ0 := (h01 t).1; have hγ1 := (h01 t).2
                    rw [abs_le]; constructor <;> linarith
                _ = ((batchFinset T K l).card : ℝ) := by simp
            have hD_sq : D ^ 2 ≤ ((batchFinset T K l).card : ℝ) ^ 2 := by
              rw [← sq_abs D]
              exact pow_le_pow_left₀ (abs_nonneg D) hD_abs 2
            have hnext : bigdPrice g γ xSel K α (l + 1) H i = max a 0 := bigdPrice_succ l H i
            have hmax_sq : (max a 0) ^ 2 ≤ a ^ 2 := by
              rcases le_total 0 a with ha | ha
              · rw [max_eq_left ha]
              · rw [max_eq_right ha]; simpa using sq_nonneg a
            have hkey : p * (-D) = (1 / (2 * α)) * (p ^ 2 - a ^ 2) + (α / 2) * D ^ 2 := by
              dsimp only [a]; field_simp [hα.ne']; ring
            have hmul1 := mul_le_mul_of_nonneg_left
              (show p ^ 2 - a ^ 2 ≤ p ^ 2 - (max a 0) ^ 2 by linarith)
              (by positivity : (0 : ℝ) ≤ 1 / (2 * α))
            have hmul2 := mul_le_mul_of_nonneg_left hD_sq (by positivity : (0 : ℝ) ≤ α / 2)
            rw [hlhs, hnext]
            linarith
          have htel : ∑ l ∈ Finset.range (numBatches T K),
              (bigdPrice g γ xSel K α l H i ^ 2 - bigdPrice g γ xSel K α (l + 1) H i ^ 2) =
              -(bigdPrice g γ xSel K α (numBatches T K) H i ^ 2) := by
            rw [Finset.sum_range_sub' (fun l ↦ bigdPrice g γ xSel K α l H i ^ 2) (numBatches T K)]
            simp
          calc ∑ l ∈ Finset.range (numBatches T K), ∑ t ∈ batchFinset T K l,
                bigdPrice g γ xSel K α (t.1 / K) H i *
                  (γ t i - g (bigdVirtualAction g γ xSel K α H t) (H t) i)
              ≤ ∑ l ∈ Finset.range (numBatches T K),
                  ((1 / (2 * α)) *
                      (bigdPrice g γ xSel K α l H i ^ 2 -
                        bigdPrice g γ xSel K α (l + 1) H i ^ 2) +
                    (α / 2) * ((batchFinset T K l).card : ℝ) ^ 2) :=
                Finset.sum_le_sum fun l _ ↦ hbatch l
            _ = (1 / (2 * α)) * (-(bigdPrice g γ xSel K α (numBatches T K) H i ^ 2)) +
                  (α / 2) * ∑ l ∈ Finset.range (numBatches T K),
                    ((batchFinset T K l).card : ℝ) ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel]
            _ ≤ (α / 2) * ((T : ℝ) * (K : ℝ)) := by
                have hnp : (1 / (2 * α)) *
                    (-(bigdPrice g γ xSel K α (numBatches T K) H i ^ 2)) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (sq_nonneg _))
                have hsq := mul_le_mul_of_nonneg_left (sum_card_batchFinset_sq_le (T := T) hK)
                  (by positivity : (0 : ℝ) ≤ α / 2)
                linarith
            _ = (T : ℝ) * (K : ℝ) * α / 2 := by ring
        · have hzero : ∑ t : Fin T,
              bigdPrice g γ xSel K α (t.1 / K) H i *
                (γ t i - g (bigdVirtualAction g γ xSel K α H t) (H t) i) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by
              rw [bigdPrice_eq_zero_of_one_le_gamma h hxSel_mem K hα.le hge1 (t.1 / K) H, zero_mul]
          rw [hzero]; positivity
    _ = (m : ℝ) * (T : ℝ) * (K : ℝ) * α / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit [MetricSpace Θ] in
/-- **Pointwise batched cumulative consumption bound**:
`∑ t, g_i(x̃_t; θ_t) - c_i ≤ (1 / α) * p_{numBatches T K} i`. -/
theorem bigd_cum_consumption_sub_cap_le (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    {γ : Fin T → Fin m → ℝ} (hγ_cap : ∀ i, ∑ t : Fin T, γ t i ≤ c i)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α)
    (H : Fin T → Θ) (i : Fin m) :
    (∑ t : Fin T, g (bigdVirtualAction g γ xSel K α H t) (H t) i) - c i ≤
      (1 / α) * bigdPrice g γ xSel K α (numBatches T K) H i := by
  have hstep : ∀ l : ℕ,
      ∑ t ∈ batchFinset T K l, (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i) ≤
        (1 / α) * bigdPrice g γ xSel K α (l + 1) H i -
          (1 / α) * bigdPrice g γ xSel K α l H i := fun l ↦ by
    have hge : bigdPrice g γ xSel K α l H i +
        α * ∑ t ∈ batchFinset T K l, (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i) ≤
        bigdPrice g γ xSel K α (l + 1) H i := by
      rw [bigdPrice_succ]; exact le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 1 / α)
    rw [mul_add, ← mul_assoc, one_div_mul_cancel hα.ne', one_mul] at hmul
    linarith
  have htel : ∑ l ∈ Finset.range (numBatches T K),
      ((1 / α) * bigdPrice g γ xSel K α (l + 1) H i -
        (1 / α) * bigdPrice g γ xSel K α l H i) =
      (1 / α) * bigdPrice g γ xSel K α (numBatches T K) H i := by
    rw [Finset.sum_range_sub (fun l ↦ (1 / α) * bigdPrice g γ xSel K α l H i) (numBatches T K)]
    simp
  have hsum : (∑ t : Fin T, g (bigdVirtualAction g γ xSel K α H t) (H t) i) - ∑ t : Fin T, γ t i ≤
      (1 / α) * bigdPrice g γ xSel K α (numBatches T K) H i := by
    rw [← Finset.sum_sub_distrib, ← sum_batchFinset_eq_univ hK, ← htel]
    exact Finset.sum_le_sum fun l _ ↦ hstep l
  exact (sub_le_sub_left (hγ_cap i) _).trans hsum

/-- **Combined Bound II for `B-IGD`**: pointwise virtual-minus-actual reward loss is at most
`m q^2 / α + m q K + q m`. -/
theorem bigd_virtual_sub_actual_reward_bound (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) {γ : Fin T → Fin m → ℝ}
    (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hγ_cap : ∀ i, ∑ t : Fin T, γ t i ≤ c i)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) (H : Fin T → Θ) :
    ∑ t : Fin T,
        (f (bigdVirtualAction g γ xSel K α H t) (H t) -
          f (bigdAction g c γ xSel K α H t) (H t)) ≤
      (m : ℝ) * q ^ 2 / α + (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) := by
  refine (bigd_virtual_sub_actual_reward_le h hf0 hc hxSel_mem K α H).trans ?_
  have hcoord : ∀ i : Fin m,
      max ((∑ t : Fin T, g (bigdVirtualAction g γ xSel K α H t) (H t) i) - (c i - 1)) 0 ≤
        q / α + (K : ℝ) + 1 := fun i ↦ by
    have hcum := bigd_cum_consumption_sub_cap_le g hγ_cap xSel hK hα H i
    have hpN := lem_batch h hf0 hγ_nonneg hK hα.le hxSel_mem hxSel_opt (numBatches T K) H i
    have hmul : (1 / α) * bigdPrice g γ xSel K α (numBatches T K) H i ≤ q / α + (K : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hpN (by positivity : (0 : ℝ) ≤ 1 / α)
      have h2 : (1 / α) * (q + α * (K : ℝ)) = q / α + (K : ℝ) := by field_simp [hα.ne']
      linarith
    refine max_le ?_ (by have := h.q_pos; positivity)
    linarith
  calc q * ∑ i : Fin m,
          max ((∑ t : Fin T, g (bigdVirtualAction g γ xSel K α H t) (H t) i) - (c i - 1)) 0
      ≤ q * ∑ _i : Fin m, (q / α + (K : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i) h.q_pos.le
    _ = (m : ℝ) * q ^ 2 / α + (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end PointwiseBIGDBounds

/-! ### 3. Fubini Identity and Master Expected-Dual Bound for `B-IGD` -/

section ExpectedBIGDBounds

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}

/-- Integrability of `H ↦ dualLt X f g (γ t) (P t) (bigdPrice g γ xSel K α (t.1 / K) H)`. -/
theorem integrable_dualLt_bigdPrice (h : AssumptionOne X f g q)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (γ : Fin T → Fin m → ℝ) {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (K : ℕ) {α : ℝ} (hα : 0 ≤ α) (t : Fin T) :
    Integrable (fun H ↦ dualLt X f g (γ t) (P t) (bigdPrice g γ xSel K α (t.1 / K) H))
      (Measure.pi P) := by
  have hp_meas := measurable_bigdPrice h γ hxSel_meas hxSel_mem K α (t.1 / K)
  have hcont : Continuous (dualLt X f g (γ t) (P t)) := by
    have hfun : dualLt X f g (γ t) (P t) =
        fun p ↦ (∑ i : Fin m, γ t i * p i) + dualLQ X f g (P t) p :=
      funext fun p ↦ dualLt_def X f g (γ t) (P t) p
    rw [hfun]
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i)).add (continuous_dualLQ h (P t))
  let B : Fin m → ℝ := fun i ↦ ((t.1 / K : ℕ) : ℝ) * (α * ∑ s : Fin T, (1 + |γ s i|))
  have hp_abs : ∀ (H : Fin T → Θ) (i : Fin m),
      |bigdPrice g γ xSel K α (t.1 / K) H i| ≤ B i := fun H i ↦ by
    rw [abs_of_nonneg (bigdPrice_nonneg (t.1 / K) H i)]
    exact bigdPrice_le_step_sum h γ hxSel_mem K hα (t.1 / K) H i
  refine Integrable.of_bound (hcont.measurable.comp hp_meas).aestronglyMeasurable
    ((∑ i : Fin m, |γ t i| * B i) + (1 + ∑ i : Fin m, B i))
    (Eventually.of_forall fun H ↦ ?_)
  rw [Real.norm_eq_abs, dualLt_def]
  have h1 : |∑ i : Fin m, γ t i * bigdPrice g γ xSel K α (t.1 / K) H i| ≤
      ∑ i : Fin m, |γ t i| * B i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp_abs H i) (abs_nonneg _))
  have h2 : |dualLQ X f g (P t) (bigdPrice g γ xSel K α (t.1 / K) H)| ≤ 1 + ∑ i : Fin m, B i := by
    rw [dualLQ_def]
    calc |∫ θ, dualH X f g (bigdPrice g γ xSel K α (t.1 / K) H) θ ∂(P t)|
        ≤ ∫ θ, |dualH X f g (bigdPrice g γ xSel K α (t.1 / K) H) θ| ∂(P t) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _θ, (1 + ∑ i : Fin m, B i) ∂(P t) :=
          integral_mono (integrable_dualH h _ (P t)).abs (integrable_const _) fun θ ↦
            (abs_dualH_le h _ θ).trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hp_abs H i))
      _ = 1 + ∑ i : Fin m, B i := by simp
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Fubini / independence identity for `B-IGD`**: as `bigdPrice ... (t.1 / K) H` depends
only on earlier batches (`s.1 < (t.1 / K) * K ≤ t.1`), `E[L_{P_t}(p_{t/K})] =
  E[h(p_{t/K}; θ_t)]`. -/
theorem integral_dualLQ_bigdPrice_eq (h : AssumptionOne X f g q)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (γ : Fin T → Fin m → ℝ) {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 ≤ α) (t : Fin T) :
    ∫ H, dualLQ X f g (P t) (bigdPrice g γ xSel K α (t.1 / K) H) ∂(Measure.pi P) =
      ∫ H, dualH X f g (bigdPrice g γ xSel K α (t.1 / K) H) (H t) ∂(Measure.pi P) := by
  classical
  have := h.secondCountableTopology
  let p_t : (Fin T → Θ) → Fin m → ℝ := bigdPrice g γ xSel K α (t.1 / K)
  have hp_meas : Measurable p_t := measurable_bigdPrice h γ hxSel_meas hxSel_mem K α (t.1 / K)
  let B : Fin m → ℝ := fun i ↦ ((t.1 / K : ℕ) : ℝ) * (α * ∑ s : Fin T, (1 + |γ s i|))
  have hp_abs : ∀ (H : Fin T → Θ) (i : Fin m), |p_t H i| ≤ B i := fun H i ↦ by
    rw [abs_of_nonneg (bigdPrice_nonneg (t.1 / K) H i)]
    exact bigdPrice_le_step_sum h γ hxSel_mem K hα (t.1 / K) H i
  have hdualH_meas : Measurable (fun z : (Fin m → ℝ) × Θ ↦ dualH X f g z.1 z.2) := by
    have heq : (fun z : (Fin m → ℝ) × Θ ↦ dualH X f g z.1 z.2) =
        fun z ↦ f (xSel z.1 z.2) z.2 - ∑ i : Fin m, z.1 i * g (xSel z.1 z.2) z.2 i :=
      funext fun z ↦ (hxSel_opt z.1 z.2).symm
    rw [heq]
    have hf_m : Measurable (fun z : (Fin m → ℝ) × Θ ↦ f (xSel z.1 z.2) z.2) :=
      measurable_comp_continuousOn_closed h.continuousOn_f_prod
        (hxSel_meas.prodMk measurable_snd) fun z ↦ ⟨hxSel_mem z.1 z.2, mem_univ _⟩
    have hg_m : ∀ i : Fin m,
        Measurable (fun z : (Fin m → ℝ) × Θ ↦ z.1 i * g (xSel z.1 z.2) z.2 i) := fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        (measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
          (hxSel_meas.prodMk measurable_snd) fun z ↦ ⟨hxSel_mem z.1 z.2, mem_univ _⟩)
    exact hf_m.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hg_m i)
  let u : (Fin T → Θ) × Θ → Fin T → Θ := fun z ↦ Function.update z.1 t z.2
  have hu_meas : Measurable u :=
    Measurable.of_eval fun s ↦ by
      by_cases hst : s = t
      · subst hst; simpa [u] using measurable_snd
      · simp only [u, Function.update_of_ne hst]
        exact (measurable_pi_apply s).comp measurable_fst
  have hΦ_meas : Measurable (fun H : Fin T → Θ ↦ dualH X f g (p_t H) (H t)) :=
    hdualH_meas.comp (hp_meas.prodMk (measurable_pi_apply t))
  have hprod_int : Integrable (fun z : (Fin T → Θ) × Θ ↦ dualH X f g (p_t z.1) z.2)
      ((Measure.pi P).prod (P t)) :=
    Integrable.of_bound
      (hdualH_meas.comp ((hp_meas.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
      (1 + ∑ i : Fin m, B i)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_dualH_le h (p_t z.1) z.2).trans
          (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hp_abs z.1 i)))
  symm
  calc ∫ H, dualH X f g (p_t H) (H t) ∂(Measure.pi P)
      = ∫ H, dualH X f g (p_t H) (H t) ∂(((Measure.pi P).prod (P t)).map u) := by
        rw [measure_pi_map_update P t]
    _ = ∫ z, dualH X f g (p_t (u z)) (u z t) ∂((Measure.pi P).prod (P t)) :=
        integral_map hu_meas.aemeasurable hΦ_meas.aestronglyMeasurable
    _ = ∫ z, dualH X f g (p_t z.1) z.2 ∂((Measure.pi P).prod (P t)) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        simp only [u, p_t, bigdPrice_update_self hK, Function.update_self]
    _ = ∫ H', (∫ θ, dualH X f g (p_t H') θ ∂(P t)) ∂(Measure.pi P) := integral_prod _ hprod_int
    _ = ∫ H', dualLQ X f g (P t) (p_t H') ∂(Measure.pi P) := by simp only [dualLQ_def]

/-- **Master expected-dual regret bound for `B-IGD(γ, K, α)`**:
`∑ t, E[L_t(p_{t/K})] - E[R_T(B-IGD)] ≤ (m / 2) T K α + m q^2 / α + m q K + q m`. -/
theorem bigd_expected_sub_dualLt_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {γ : Fin T → Fin m → ℝ}
    (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hγ_cap : ∀ i, ∑ t : Fin T, γ t i ≤ c i)
    (hγ_bound : ∀ i : Fin m, (∀ t : Fin T, γ t i ≤ 1) ∨ (∀ t : Fin T, 1 ≤ γ t i))
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) :
    (∑ t : Fin T, ∫ H, dualLt X f g (γ t) (P t)
        (bigdPrice g γ xSel K α (t.1 / K) H) ∂(Measure.pi P)) -
      ∫ H, policyReward f H (bigdAction g c γ xSel K α H) ∂(Measure.pi P) ≤
      ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
        (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) := by
  have := h.secondCountableTopology
  have hp_bound : ∀ (t : Fin T) (H : Fin T → Θ) (i : Fin m),
      |bigdPrice g γ xSel K α (t.1 / K) H i| ≤ q + α * (K : ℝ) := fun t H i ↦ by
    rw [abs_of_nonneg (bigdPrice_nonneg (t.1 / K) H i)]
    exact lem_batch h hf0 hγ_nonneg hK hα.le hxSel_mem hxSel_opt (t.1 / K) H i
  have hint_lin : ∀ t : Fin T,
      Integrable (fun H ↦ ∑ i : Fin m, γ t i * bigdPrice g γ xSel K α (t.1 / K) H i)
        (Measure.pi P) := fun t ↦ by
    have hm : Measurable (fun H ↦ ∑ i : Fin m, γ t i * bigdPrice g γ xSel K α (t.1 / K) H i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
        ((measurable_pi_apply i).comp (measurable_bigdPrice h γ hxSel_meas hxSel_mem K α (t.1 / K)))
    exact Integrable.of_bound hm.aestronglyMeasurable (∑ i : Fin m, |γ t i| * (q + α * (K : ℝ)))
      (Eventually.of_forall fun H ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp_bound t H i) (abs_nonneg _)))
  have hint_LQ : ∀ t : Fin T,
      Integrable (fun H ↦ dualLQ X f g (P t) (bigdPrice g γ xSel K α (t.1 / K) H))
        (Measure.pi P) := fun t ↦ by
    have heq : (fun H ↦ dualLQ X f g (P t) (bigdPrice g γ xSel K α (t.1 / K) H)) =
        fun H ↦ dualLt X f g (γ t) (P t) (bigdPrice g γ xSel K α (t.1 / K) H) -
          ∑ i : Fin m, γ t i * bigdPrice g γ xSel K α (t.1 / K) H i :=
      funext fun H ↦ by rw [dualLt_def]; ring
    rw [heq]
    exact (integrable_dualLt_bigdPrice h P γ hxSel_meas hxSel_mem K hα.le t).sub (hint_lin t)
  have hint_dualH : ∀ t : Fin T,
      Integrable (fun H ↦ dualH X f g (bigdPrice g γ xSel K α (t.1 / K) H) (H t))
        (Measure.pi P) := fun t ↦ by
    have hxT_m := measurable_bigdVirtualAction h γ hxSel_meas hxSel_mem K α t
    have hp_m := measurable_bigdPrice h γ hxSel_meas hxSel_mem K α (t.1 / K)
    have hθ_m : Measurable (fun H : Fin T → Θ ↦ H t) := measurable_pi_apply t
    have hmeas : Measurable (fun H ↦ dualH X f g (bigdPrice g γ xSel K α (t.1 / K) H) (H t)) := by
      have heq : (fun H ↦ dualH X f g (bigdPrice g γ xSel K α (t.1 / K) H) (H t)) =
          fun H ↦ f (bigdVirtualAction g γ xSel K α H t) (H t) -
            ∑ i : Fin m, bigdPrice g γ xSel K α (t.1 / K) H i *
              g (bigdVirtualAction g γ xSel K α H t) (H t) i :=
        funext fun H ↦ by
          rw [bigdVirtualAction_def]
          exact (hxSel_opt (bigdPrice g γ xSel K α (t.1 / K) H) (H t)).symm
      rw [heq]
      exact (measurable_comp_continuousOn_closed h.continuousOn_f_prod (hxT_m.prodMk hθ_m)
        fun H ↦ ⟨bigdVirtualAction_mem_X (g := g) (γ := γ) (K := K) (α := α) hxSel_mem H t,
          mem_univ _⟩).sub
        (Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_pi_apply i).comp hp_m).mul
            (measurable_comp_continuousOn_closed (h.continuousOn_g_prod i) (hxT_m.prodMk hθ_m)
              fun H ↦ ⟨bigdVirtualAction_mem_X (g := g) (γ := γ) (K := K) (α := α)
                hxSel_mem H t, mem_univ _⟩))
    exact Integrable.of_bound hmeas.aestronglyMeasurable (1 + (m : ℝ) * (q + α * (K : ℝ)))
      (Eventually.of_forall fun H ↦ by
        rw [Real.norm_eq_abs]
        calc |dualH X f g (bigdPrice g γ xSel K α (t.1 / K) H) (H t)|
            ≤ 1 + ∑ i : Fin m, |bigdPrice g γ xSel K α (t.1 / K) H i| := abs_dualH_le h _ _
          _ ≤ 1 + ∑ _i : Fin m, (q + α * (K : ℝ)) :=
              add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hp_bound t H i)
          _ = 1 + (m : ℝ) * (q + α * (K : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  let term : Fin T → (Fin T → Θ) → ℝ := fun t H ↦
    (∑ i : Fin m, γ t i * bigdPrice g γ xSel K α (t.1 / K) H i) +
      dualH X f g (bigdPrice g γ xSel K α (t.1 / K) H) (H t)
  have hint_term : ∀ t : Fin T, Integrable (term t) (Measure.pi P) :=
    fun t ↦ (hint_lin t).add (hint_dualH t)
  have hterm_eq : ∀ t : Fin T,
      ∫ H, dualLt X f g (γ t) (P t) (bigdPrice g γ xSel K α (t.1 / K) H) ∂(Measure.pi P) =
        ∫ H, term t H ∂(Measure.pi P) := fun t ↦ by
    simp only [dualLt_def, term]
    rw [integral_add (hint_lin t) (hint_LQ t),
      integral_dualLQ_bigdPrice_eq h P γ hxSel_meas hxSel_mem hxSel_opt hK hα.le t,
      ← integral_add (hint_lin t) (hint_dualH t)]
  have hint_rew : Integrable (fun H ↦ policyReward f H (bigdAction g c γ xSel K α H))
      (Measure.pi P) := by
    have h1 :=
      (bigdPolicyWithSel h hc γ xSel hxSel_meas hxSel_mem K hK α).integrable_policyReward h P
    rw [bigdPolicyWithSel_act] at h1
    exact h1
  have hint_sum_lhs : Integrable (fun H ↦ ∑ t : Fin T, term t H) (Measure.pi P) :=
    integrable_finsetSum Finset.univ fun t _ ↦ hint_term t
  have hrew_sub :
      (∑ t : Fin T, ∫ H, dualLt X f g (γ t) (P t)
          (bigdPrice g γ xSel K α (t.1 / K) H) ∂(Measure.pi P)) -
        ∫ H, policyReward f H (bigdAction g c γ xSel K α H) ∂(Measure.pi P) =
      ∫ H, ((∑ t : Fin T, term t H) - policyReward f H (bigdAction g c γ xSel K α H))
        ∂(Measure.pi P) := by
    simp_rw [hterm_eq]
    rw [← integral_finsetSum Finset.univ fun t _ ↦ hint_term t,
      ← integral_sub hint_sum_lhs hint_rew]
  rw [hrew_sub]
  have hpt : ∀ H : Fin T → Θ,
      (∑ t : Fin T, term t H) - policyReward f H (bigdAction g c γ xSel K α H) ≤
        ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
          (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) := fun H ↦ by
    have hsplit : (∑ t : Fin T, term t H) - policyReward f H (bigdAction g c γ xSel K α H) =
        (∑ t : Fin T, ∑ i : Fin m,
          bigdPrice g γ xSel K α (t.1 / K) H i *
            (γ t i - g (bigdVirtualAction g γ xSel K α H t) (H t) i)) +
        ∑ t : Fin T,
          (f (bigdVirtualAction g γ xSel K α H t) (H t) -
            f (bigdAction g c γ xSel K α H t) (H t)) := by
      rw [policyReward_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hopt := hxSel_opt (bigdPrice g γ xSel K α (t.1 / K) H) (H t)
      have hlin : ∑ i : Fin m, bigdPrice g γ xSel K α (t.1 / K) H i *
            (γ t i - g (bigdVirtualAction g γ xSel K α H t) (H t) i) =
          (∑ i : Fin m, γ t i * bigdPrice g γ xSel K α (t.1 / K) H i) -
            ∑ i : Fin m, bigdPrice g γ xSel K α (t.1 / K) H i *
              g (bigdVirtualAction g γ xSel K α H t) (H t) i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [term]
      rw [bigdVirtualAction_def] at hlin ⊢
      linarith
    rw [hsplit]
    have hI := bigd_telescoping_sum_le h
      (fun i ↦ (hγ_bound i).imp (fun hle t ↦ ⟨hγ_nonneg t i, hle t⟩) id) hxSel_mem hK hα H
    have hII := bigd_virtual_sub_actual_reward_bound h hf0 hc hγ_nonneg hγ_cap
      hxSel_mem hxSel_opt hK hα H
    linarith
  have hint_le := integral_mono (hint_sum_lhs.sub hint_rew)
    (integrable_const (((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
      (m : ℝ) * q * (K : ℝ) + q * (m : ℝ)))
    hpt
  simpa using hint_le

end ExpectedBIGDBounds

end Papers.arxiv_2012_06961
