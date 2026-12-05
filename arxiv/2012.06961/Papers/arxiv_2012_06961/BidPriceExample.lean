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

public import Papers.arxiv_2012_06961.StaticPolicyBase

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fixed Bid-Price Policy Counterexample (Appendix `\ref{bidPrice}`)

Formalizes the deterministic 1-resource online LP counterexample (`\eqref{egg1}`–`\eqref{egg2}`)
showing that a static bid-price policy using a dual optimal price `p̂*` from an arbitrarily
slightly misspecified prior (`W_T = (2/3) ε T`) can suffer linear regret `T / 6 = Ω(T)`.

## Main declarations

* Instance setup: `bidPriceCap`, `bidPriceTrueTheta`, `bidPricePriorTheta`, `bidPriceTrue`,
  `bidPricePrior`.
* Prior dual optimality and true zero-action uniqueness: `dualL_bidPricePrior_eq`,
  `isMinOn_dualL_bidPricePrior`, `bidPrice_unique_argmax_zero`.
* Linear regret and Wasserstein deviation: `offlineOptVal_bidPriceTrue`, `bidPriceZeroPolicy`,
  `expectedRegret_bidPriceZero`, `wbdb_bidPriceTrue_bidPricePrior_eq`,
  `wbdb_bidPriceTrue_bidPricePrior_le`, and `bidPriceZeroPolicy_regret_and_wbdb`.

## Source correspondence

Formalizes Appendix `\ref{bidPrice}` (`\eqref{egg1}`–`\eqref{egg2}`) of `arXiv:2012.06961`
(scaled by `1/2` so per-period rewards lie in `[0, 1]`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

/-- Capacity `c = T / 3` for the bid-price counterexample. -/
def bidPriceCap (T : ℕ) : Fin 1 → ℝ := fun _ ↦ ((T / 3 : ℕ) : ℝ)

@[simp]
lemma bidPriceCap_apply (T : ℕ) (i : Fin 1) : bidPriceCap T i = ((T / 3 : ℕ) : ℝ) := by
  unfold bidPriceCap; rfl

/-- True per-period reward coefficient `(1/2, 1/2, 1/4)` on the three thirds of `{0, ..., T - 1}`
(scaled by `1/2` from `\eqref{egg1}` so all rewards lie in `[0, 1]`). -/
noncomputable def bidPriceTrueTheta (T : ℕ) (t : Fin T) : Set.Icc (0 : ℝ) 1 :=
  if t.1 < 2 * (T / 3) then ⟨1 / 2, by norm_num, by norm_num⟩
  else ⟨1 / 4, by norm_num, by norm_num⟩

/-- Prior per-period reward coefficient `(1/2 + ε, 1/2 + ε/2, 1/4 + ε/2)` on the three thirds
(scaled by `1/2` from `\eqref{egg2}`). -/
noncomputable def bidPricePriorTheta (T : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (t : Fin T) :
    Set.Icc (0 : ℝ) 1 :=
  if t.1 < T / 3 then ⟨1 / 2 + ε, by linarith, by linarith⟩
  else if t.1 < 2 * (T / 3) then ⟨1 / 2 + ε / 2, by linarith, by linarith⟩
  else ⟨1 / 4 + ε / 2, by linarith, by linarith⟩

/-- Deterministic true distribution profile for the bid-price counterexample. -/
noncomputable def bidPriceTrue (T : ℕ) : Fin T → Measure (Set.Icc (0 : ℝ) 1) :=
  fun t ↦ Measure.dirac (bidPriceTrueTheta T t)

@[simp]
lemma bidPriceTrue_apply (T : ℕ) (t : Fin T) :
    bidPriceTrue T t = Measure.dirac (bidPriceTrueTheta T t) := by
  unfold bidPriceTrue; rfl

/-- Deterministic prior distribution profile for the bid-price counterexample. -/
noncomputable def bidPricePrior (T : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    Fin T → Measure (Set.Icc (0 : ℝ) 1) :=
  fun t ↦ Measure.dirac (bidPricePriorTheta T ε hε0 hε1 t)

@[simp]
lemma bidPricePrior_apply (T : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (t : Fin T) :
    bidPricePrior T ε hε0 hε1 t = Measure.dirac (bidPricePriorTheta T ε hε0 hε1 t) := by
  unfold bidPricePrior; rfl

private lemma bidPrice_third_cards {T : ℕ} (hT : 3 ∣ T) :
    (Finset.univ.filter (fun t : Fin T ↦ t.1 < T / 3)).card = T / 3 ∧
    (Finset.univ.filter (fun t : Fin T ↦ T / 3 ≤ t.1 ∧ t.1 < 2 * (T / 3))).card = T / 3 ∧
    (Finset.univ.filter (fun t : Fin T ↦ 2 * (T / 3) ≤ t.1)).card = T / 3 := by
  let c := T / 3
  have h3c : 3 * c = T := Nat.mul_div_cancel' hT
  refine ⟨?_, ?_, ?_⟩
  · suffices h : (Finset.univ.filter (fun t : Fin T ↦ t.1 < T / 3)).card =
        (Finset.univ : Finset (Fin c)).card from h.trans (Fintype.card_fin c)
    refine Finset.card_bij (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
    intro j _
    exact ⟨⟨j.1, by omega⟩, by simp [c, j.isLt], by ext; rfl⟩
  · suffices h : (Finset.univ.filter (fun t : Fin T ↦ T / 3 ≤ t.1 ∧ t.1 < 2 * (T / 3))).card =
        (Finset.univ : Finset (Fin c)).card from h.trans (Fintype.card_fin c)
    refine Finset.card_bij
      (fun a ha ↦ ⟨a.1 - c, by have ht' := (Finset.mem_filter.mp ha).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : a.1 - c = b.1 - c := Fin.mk.inj hab
      exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨j.1 + c, by omega⟩, by simp [c]; omega, by ext; simp⟩
  · suffices h : (Finset.univ.filter (fun t : Fin T ↦ 2 * (T / 3) ≤ t.1)).card =
        (Finset.univ : Finset (Fin c)).card from h.trans (Fintype.card_fin c)
    refine Finset.card_bij
      (fun a ha ↦ ⟨a.1 - 2 * c, by have ht' := (Finset.mem_filter.mp ha).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : a.1 - 2 * c = b.1 - 2 * c := Fin.mk.inj hab
      exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨j.1 + 2 * c, by omega⟩, by simp [c], by ext; simp⟩

private lemma sum_three_thirds {T : ℕ} (f : Fin T → ℝ) :
    ∑ t : Fin T, f t =
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < T / 3), f t) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ T / 3 ≤ t.1 ∧ t.1 < 2 * (T / 3)), f t) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 2 * (T / 3) ≤ t.1), f t) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : Fin T ↦ t.1 < T / 3) f).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun t : Fin T ↦ ¬ t.1 < T / 3))
    (fun t : Fin T ↦ t.1 < 2 * (T / 3)) f).symm
  rw [h1, h2, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega

/-- Explicit formula for `dualL` on the prior bid-price instance when `3 ∣ T`. -/
lemma dualL_bidPricePrior_eq {T : ℕ} (hT : 3 ∣ T) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (p : Fin 1 → ℝ) :
    dualL staticX staticF staticG (bidPriceCap T) (bidPricePrior T ε hε0 hε1) p =
      ((T / 3 : ℕ) : ℝ) * (p 0 + max (1 / 2 + ε - p 0) 0 +
        max (1 / 2 + ε / 2 - p 0) 0 + max (1 / 4 + ε / 2 - p 0) 0) := by
  obtain ⟨hc1, hc2, hc3⟩ := bidPrice_third_cards hT
  rw [dualL_def, Fin.sum_univ_one, bidPriceCap_apply]
  have hdirac : ∀ t : Fin T,
      dualLQ staticX staticF staticG (bidPricePrior T ε hε0 hε1 t) p =
        max ((bidPricePriorTheta T ε hε0 hε1 t).1 - p 0) 0 := fun t ↦ by
    have hm : StronglyMeasurable (fun θ ↦ dualH staticX staticF staticG p θ) :=
      (continuous_dualH_snd assumptionOne_static p).measurable.stronglyMeasurable
    rw [dualLQ_def, bidPricePrior_apply, integral_dirac' _ _ hm, dualH_static]
  simp_rw [hdirac]
  rw [sum_three_thirds]
  have hs1 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < T / 3),
      max ((bidPricePriorTheta T ε hε0 hε1 t).1 - p 0) 0 =
      ((T / 3 : ℕ) : ℝ) * max (1 / 2 + ε - p 0) 0 := by
    have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < T / 3),
        max ((bidPricePriorTheta T ε hε0 hε1 t).1 - p 0) 0 = max (1 / 2 + ε - p 0) 0 := by
      intro t ht
      have hlt1 : t.1 < T / 3 := (Finset.mem_filter.mp ht).2
      simp only [bidPricePriorTheta, hlt1, ↓reduceIte]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hc1, nsmul_eq_mul]
  have hs2 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ T / 3 ≤ t.1 ∧ t.1 < 2 * (T / 3)),
      max ((bidPricePriorTheta T ε hε0 hε1 t).1 - p 0) 0 =
      ((T / 3 : ℕ) : ℝ) * max (1 / 2 + ε / 2 - p 0) 0 := by
    have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ T / 3 ≤ t.1 ∧ t.1 < 2 * (T / 3)),
        max ((bidPricePriorTheta T ε hε0 hε1 t).1 - p 0) 0 = max (1 / 2 + ε / 2 - p 0) 0 := by
      intro t ht
      have h := (Finset.mem_filter.mp ht).2
      have hnot : ¬ t.1 < T / 3 := not_lt.mpr h.1
      simp only [bidPricePriorTheta, hnot, h.2, ↓reduceIte]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hc2, nsmul_eq_mul]
  have hs3 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 2 * (T / 3) ≤ t.1),
      max ((bidPricePriorTheta T ε hε0 hε1 t).1 - p 0) 0 =
      ((T / 3 : ℕ) : ℝ) * max (1 / 4 + ε / 2 - p 0) 0 := by
    have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ 2 * (T / 3) ≤ t.1),
        max ((bidPricePriorTheta T ε hε0 hε1 t).1 - p 0) 0 = max (1 / 4 + ε / 2 - p 0) 0 := by
      intro t ht
      have h := (Finset.mem_filter.mp ht).2
      have hnot1 : ¬ t.1 < T / 3 := by omega
      have hnot2 : ¬ t.1 < 2 * (T / 3) := not_lt.mpr h
      simp only [bidPricePriorTheta, hnot1, hnot2, ↓reduceIte]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hc3, nsmul_eq_mul]
  rw [hs1, hs2, hs3]
  ring

/-- Every `pHatStar` with `pHatStar 0 ∈ (1/2 + ε/2, 1/2 + ε)` minimizes the prior dual objective
`dualL` over all dual vectors `p : Fin 1 → ℝ` (and in particular over `p ≥ 0`). -/
theorem isMinOn_dualL_bidPricePrior {T : ℕ} (hT : 3 ∣ T) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    {pHatStar : Fin 1 → ℝ} (hp : pHatStar 0 ∈ Set.Ioo (1 / 2 + ε / 2) (1 / 2 + ε)) :
    IsMinOn (dualL staticX staticF staticG (bidPriceCap T) (bidPricePrior T ε hε0 hε1))
      Set.univ pHatStar := by
  intro p _
  change dualL staticX staticF staticG (bidPriceCap T) (bidPricePrior T ε hε0 hε1) pHatStar ≤
    dualL staticX staticF staticG (bidPriceCap T) (bidPricePrior T ε hε0 hε1) p
  rw [dualL_bidPricePrior_eq hT hε0 hε1 pHatStar, dualL_bidPricePrior_eq hT hε0 hε1 p]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hstar :
      pHatStar 0 + max (1 / 2 + ε - pHatStar 0) 0 +
        max (1 / 2 + ε / 2 - pHatStar 0) 0 + max (1 / 4 + ε / 2 - pHatStar 0) 0 =
        1 / 2 + ε := by
    rw [max_eq_left (by linarith [hp.2]), max_eq_right (by linarith [hp.1]),
      max_eq_right (by linarith [hp.1])]
    ring
  rw [hstar]
  have h1 : 1 / 2 + ε - p 0 ≤ max (1 / 2 + ε - p 0) 0 := le_max_left _ _
  have h2 : (0 : ℝ) ≤ max (1 / 2 + ε / 2 - p 0) 0 := le_max_right _ _
  have h3 : (0 : ℝ) ≤ max (1 / 4 + ε / 2 - p 0) 0 := le_max_right _ _
  linarith

/-- For any fixed prior dual optimal price `pHatStar 0 ∈ (1/2 + ε/2, 1/2 + ε)`, the unique
Lagrangian maximizer on the true problem at every period `t` is `x = 0`. -/
theorem bidPrice_unique_argmax_zero {T : ℕ} {ε : ℝ} (hε : 0 < ε)
    {pHatStar : Fin 1 → ℝ} (hp : pHatStar 0 ∈ Set.Ioo (1 / 2 + ε / 2) (1 / 2 + ε))
    (t : Fin T) {x : Fin 1 → ℝ} (_hx : x ∈ staticX) :
    (staticF x (bidPriceTrueTheta T t) -
      ∑ i : Fin 1, pHatStar i * staticG x (bidPriceTrueTheta T t) i =
        dualH staticX staticF staticG pHatStar (bidPriceTrueTheta T t)) ↔ x = 0 := by
  have hlt : (bidPriceTrueTheta T t).1 < pHatStar 0 := by
    dsimp only [bidPriceTrueTheta]
    split_ifs <;> linarith [hp.1]
  rw [dualH_static, max_eq_right (sub_nonpos.mpr hlt.le), staticF_apply, Fin.sum_univ_one,
    staticG_apply, ← sub_mul]
  constructor
  · intro heq
    have hne : (bidPriceTrueTheta T t).1 - pHatStar 0 ≠ 0 := sub_ne_zero.mpr hlt.ne
    have hx0 : x 0 = 0 := (mul_eq_zero.mp heq).resolve_left hne
    ext i
    rw [Fin.eq_zero i]
    exact hx0
  · rintro rfl
    simp

/-- Offline optimal value of the true bid-price problem equals `(T : ℝ) / 6` when `3 ∣ T`. -/
theorem offlineOptVal_bidPriceTrue {T : ℕ} (hT : 3 ∣ T) :
    offlineOptVal staticX staticF staticG (bidPriceCap T) (bidPriceTrueTheta T) =
      (T : ℝ) / 6 := by
  have h3c : 3 * (T / 3) = T := Nat.mul_div_cancel' hT
  have hcr : ((T / 3 : ℕ) : ℝ) / 2 = (T : ℝ) / 6 := by
    have h3cr : (3 : ℝ) * ((T / 3 : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast h3c
    linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨xs, hxs_feas, hxs_val⟩ :=
      exists_offlineOptimal assumptionOne_static (c := bidPriceCap T)
        (fun _ ↦ Nat.cast_nonneg _) (bidPriceTrueTheta T)
    have hrew : policyReward staticF (bidPriceTrueTheta T) xs =
        ∑ t : Fin T, (bidPriceTrueTheta T t).1 * xs t 0 := by
      rw [policyReward_def]
      exact Finset.sum_congr rfl fun t _ ↦ staticF_apply _ _
    rw [← hxs_val, hrew, ← hcr]
    have hsum : ∑ t : Fin T, (bidPriceTrueTheta T t).1 * xs t 0 ≤
        (1 / 2 : ℝ) * ∑ t : Fin T, xs t 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hle_half : (bidPriceTrueTheta T t).1 ≤ 1 / 2 := by
        dsimp only [bidPriceTrueTheta]; split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right hle_half (hxs_feas.mem_X t).1
    have hcap : ∑ t : Fin T, xs t 0 ≤ ((T / 3 : ℕ) : ℝ) := by
      have h0 := hxs_feas.sum_g_le 0
      simpa [staticG_apply, bidPriceCap_apply] using h0
    linarith
  · obtain ⟨hc1, _, _⟩ := bidPrice_third_cards hT
    let xs : Fin T → Fin 1 → ℝ := fun t ↦ if t.1 < T / 3 then (fun _ ↦ 1) else 0
    have hfeas : offlineFeasible staticX staticG (bidPriceCap T) (bidPriceTrueTheta T) xs := by
      refine offlineFeasible_iff.mpr ⟨fun t ↦ ?_, fun i ↦ ?_⟩
      · rw [mem_staticX_iff]
        dsimp only [xs]
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · simp only [staticG_apply, bidPriceCap_apply]
        have hcongr : (∑ t : Fin T, xs t 0) =
            ∑ _t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < T / 3), (1 : ℝ) := by
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [xs]; split_ifs <;> rfl
        rw [hcongr, Finset.sum_const, hc1, nsmul_eq_mul, mul_one]
    have hrew : policyReward staticF (bidPriceTrueTheta T) xs = (T : ℝ) / 6 := by
      rw [policyReward_def, ← hcr]
      have hcongr : (∑ t : Fin T, staticF (xs t) (bidPriceTrueTheta T t)) =
          ∑ _t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < T / 3), (1 / 2 : ℝ) := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [staticF_apply]
        dsimp only [xs, bidPriceTrueTheta]
        by_cases h1 : t.1 < T / 3
        · have h2 : t.1 < 2 * (T / 3) := by omega
          simp [h1, h2]
        · by_cases h2 : t.1 < 2 * (T / 3) <;> simp [h1, h2]
      rw [hcongr, Finset.sum_const, hc1, nsmul_eq_mul]
      ring
    rw [← hrew]
    exact offlineOptVal_ge_of_feasible assumptionOne_static hfeas

/-- Causal policy that executes the zero action (the unique bid-price action on `bidPriceTrue`). -/
def bidPriceZeroPolicy (T : ℕ) :
    CausalPolicy staticX staticG (bidPriceCap T) (T := T) (Θ := Set.Icc (0 : ℝ) 1) where
  act _ _ := 0
  measurable_act _ := measurable_const
  causal _ _ _ _ := rfl
  feasible H := offlineFeasible_zero assumptionOne_static (fun _ ↦ Nat.cast_nonneg _) H

/-- The fixed bid-price policy (executing `0` at every period) incurs linear expected regret
`(T : ℝ) / 6` on `bidPriceTrue T` when `3 ∣ T`. -/
theorem expectedRegret_bidPriceZero {T : ℕ} (hT : 3 ∣ T) :
    expectedRegret staticX staticF staticG (bidPriceCap T) (bidPriceTrue T)
      (bidPriceZeroPolicy T) = (T : ℝ) / 6 := by
  have : ∀ i : Fin T, IsProbabilityMeasure (bidPriceTrue T i) := fun i ↦ by
    rw [bidPriceTrue_apply]; infer_instance
  have hpi : Measure.pi (bidPriceTrue T) = Measure.dirac (bidPriceTrueTheta T) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases hmem : bidPriceTrueTheta T ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at hmem
      exact (Finset.prod_eq_one fun t _ ↦ by
        rw [bidPriceTrue_apply, Measure.dirac_apply' _ (hs t), Set.indicator_of_mem (hmem t),
          Pi.one_apply]).symm
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hmem
      rcases hmem with ⟨t, ht⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (by
        rw [bidPriceTrue_apply, Measure.dirac_apply' _ (hs t), Set.indicator_of_notMem ht])).symm
  have hm : Measurable (fun H : Fin T → Set.Icc (0 : ℝ) 1 ↦
      offlineOptVal staticX staticF staticG (bidPriceCap T) H -
        policyReward staticF H ((bidPriceZeroPolicy T).act H)) :=
    (measurable_offlineOptVal assumptionOne_static (fun _ ↦ Nat.cast_nonneg _)).sub
      ((bidPriceZeroPolicy T).measurable_policyReward assumptionOne_static)
  rw [expectedRegret_def, hpi, integral_dirac' _ _ hm.stronglyMeasurable,
    offlineOptVal_bidPriceTrue hT]
  simp [bidPriceZeroPolicy, policyReward_def, staticF_apply]

/-- Exact Wasserstein deviation budget between `bidPriceTrue` and `bidPricePrior`:
`wbdb = (2 / 3) · ε · T` when `3 ∣ T`. -/
theorem wbdb_bidPriceTrue_bidPricePrior_eq {T : ℕ} (hT : 3 ∣ T)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    wbdb (bidPriceTrue T) (bidPricePrior T ε hε0 hε1) = (2 / 3 : ℝ) * ε * (T : ℝ) := by
  obtain ⟨hc1, hc2, hc3⟩ := bidPrice_third_cards hT
  have h3cr : (3 : ℝ) * ((T / 3 : ℕ) : ℝ) = (T : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hT
  rw [wbdb_def]
  simp_rw [bidPriceTrue_apply, bidPricePrior_apply, wDist_dirac_dirac]
  rw [sum_three_thirds]
  have hs1 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < T / 3),
      dist (bidPriceTrueTheta T t) (bidPricePriorTheta T ε hε0 hε1 t) =
      ((T / 3 : ℕ) : ℝ) * ε := by
    have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < T / 3),
        dist (bidPriceTrueTheta T t) (bidPricePriorTheta T ε hε0 hε1 t) = ε := by
      intro t ht
      have h1 : t.1 < T / 3 := (Finset.mem_filter.mp ht).2
      have h2 : t.1 < 2 * (T / 3) := by omega
      simp only [bidPriceTrueTheta, bidPricePriorTheta, h1, h2, ↓reduceIte,
        Subtype.dist_eq, Real.dist_eq]
      rw [show (1 / 2 : ℝ) - (1 / 2 + ε) = -ε by ring, abs_neg, abs_of_nonneg hε0]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hc1, nsmul_eq_mul]
  have hs2 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ T / 3 ≤ t.1 ∧ t.1 < 2 * (T / 3)),
      dist (bidPriceTrueTheta T t) (bidPricePriorTheta T ε hε0 hε1 t) =
      ((T / 3 : ℕ) : ℝ) * (ε / 2) := by
    have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ T / 3 ≤ t.1 ∧ t.1 < 2 * (T / 3)),
        dist (bidPriceTrueTheta T t) (bidPricePriorTheta T ε hε0 hε1 t) = ε / 2 := by
      intro t ht
      have h := (Finset.mem_filter.mp ht).2
      have hnot : ¬ t.1 < T / 3 := not_lt.mpr h.1
      simp only [bidPriceTrueTheta, bidPricePriorTheta, hnot, h.2, ↓reduceIte,
        Subtype.dist_eq, Real.dist_eq]
      rw [show (1 / 2 : ℝ) - (1 / 2 + ε / 2) = -(ε / 2) by ring, abs_neg,
        abs_of_nonneg (div_nonneg hε0 (by norm_num))]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hc2, nsmul_eq_mul]
  have hs3 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 2 * (T / 3) ≤ t.1),
      dist (bidPriceTrueTheta T t) (bidPricePriorTheta T ε hε0 hε1 t) =
      ((T / 3 : ℕ) : ℝ) * (ε / 2) := by
    have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ 2 * (T / 3) ≤ t.1),
        dist (bidPriceTrueTheta T t) (bidPricePriorTheta T ε hε0 hε1 t) = ε / 2 := by
      intro t ht
      have h := (Finset.mem_filter.mp ht).2
      have hnot1 : ¬ t.1 < T / 3 := by omega
      have hnot2 : ¬ t.1 < 2 * (T / 3) := not_lt.mpr h
      simp only [bidPriceTrueTheta, bidPricePriorTheta, hnot1, hnot2, ↓reduceIte,
        Subtype.dist_eq, Real.dist_eq]
      rw [show (1 / 4 : ℝ) - (1 / 4 + ε / 2) = -(ε / 2) by ring, abs_neg,
        abs_of_nonneg (div_nonneg hε0 (by norm_num))]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hc3, nsmul_eq_mul]
  rw [hs1, hs2, hs3]
  calc ((T / 3 : ℕ) : ℝ) * ε + ((T / 3 : ℕ) : ℝ) * (ε / 2) + ((T / 3 : ℕ) : ℝ) * (ε / 2)
      = (2 / 3 : ℝ) * ε * (3 * ((T / 3 : ℕ) : ℝ)) := by ring
    _ = (2 / 3 : ℝ) * ε * (T : ℝ) := by rw [h3cr]

/-- Upper bound `wbdb (bidPriceTrue T) (bidPricePrior T ε) ≤ (2 / 3) · ε · T` when `3 ∣ T`. -/
theorem wbdb_bidPriceTrue_bidPricePrior_le {T : ℕ} (hT : 3 ∣ T)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    wbdb (bidPriceTrue T) (bidPricePrior T ε hε0 hε1) ≤ (2 / 3 : ℝ) * ε * (T : ℝ) :=
  (wbdb_bidPriceTrue_bidPricePrior_eq hT hε0 hε1).le

/-- Combined bid-price policy failure theorem (Appendix `\ref{bidPrice}`): for any `3 ∣ T` and
`ε ∈ (0, 1/4]`, any dual minimizer `pHatStar 0 ∈ (1/2 + ε/2, 1/2 + ε)` of the prior problem selects
`x_t = 0` at every true period `t`, incurring linear regret `T / 6` while `wbdb = (2/3) ε T`. -/
theorem bidPriceZeroPolicy_regret_and_wbdb {T : ℕ} (hT : 3 ∣ T)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {pHatStar : Fin 1 → ℝ} (hp : pHatStar 0 ∈ Set.Ioo (1 / 2 + ε / 2) (1 / 2 + ε)) :
    IsMinOn (dualL staticX staticF staticG (bidPriceCap T) (bidPricePrior T ε hε0.le hε1))
        Set.univ pHatStar ∧
      (∀ (t : Fin T) {x : Fin 1 → ℝ}, x ∈ staticX →
        ((staticF x (bidPriceTrueTheta T t) -
          ∑ i : Fin 1, pHatStar i * staticG x (bidPriceTrueTheta T t) i =
            dualH staticX staticF staticG pHatStar (bidPriceTrueTheta T t)) ↔ x = 0)) ∧
      expectedRegret staticX staticF staticG (bidPriceCap T) (bidPriceTrue T)
        (bidPriceZeroPolicy T) = (T : ℝ) / 6 ∧
      wbdb (bidPriceTrue T) (bidPricePrior T ε hε0.le hε1) = (2 / 3 : ℝ) * ε * (T : ℝ) :=
  ⟨isMinOn_dualL_bidPricePrior hT hε0.le hε1 hp,
   fun t {x} hx ↦ bidPrice_unique_argmax_zero hε0 hp t (x := x) hx,
   expectedRegret_bidPriceZero hT,
   wbdb_bidPriceTrue_bidPricePrior_eq hT hε0.le hε1⟩

end Papers.arxiv_2012_06961
