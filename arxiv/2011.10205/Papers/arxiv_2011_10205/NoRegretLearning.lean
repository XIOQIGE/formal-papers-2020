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

public import Papers.arxiv_2011_10205.FeasibilityAndLearning

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive No-Regret Learning Stability under Factor-of-2 Capacity Slack

This module formalizes high-probability window external no-regret learning stability
(Theorem 2.2 from `arXiv:2011.10205v1`) on top of `FeasibilityAndLearning`, together
with an unconditional non-degenerate stochastic witness satisfying every hypothesis of
`HasWindowNoRegret` and `isStronglyStableProcess_of_hasWindowNoRegret_of_two_majorizes`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2011_10205.counterfactualCleared`, `Papers.arxiv_2011_10205.HasWindowNoRegret`
* `Papers.arxiv_2011_10205.isStronglyStableProcess_of_hasWindowNoRegret_of_two_majorizes`
* `Papers.arxiv_2011_10205.noRegretWitnessService`,
  `Papers.arxiv_2011_10205.noRegretWitnessArrival`,
  `Papers.arxiv_2011_10205.noRegretWitnessRoute`,
  `Papers.arxiv_2011_10205.hasWindowNoRegret_noRegretWitnessRoute`,
  `Papers.arxiv_2011_10205.exists_nontrivial_hasWindowNoRegret_witness`

## Source correspondence

* No-regret learning stability under factor-of-2 capacity slack (`arXiv:2011.10205v1`,
  Theorem 2.2): `counterfactualCleared`, `HasWindowNoRegret`,
  `isStronglyStableProcess_of_hasWindowNoRegret_of_two_majorizes`, and unconditional witness
  `exists_nontrivial_hasWindowNoRegret_witness`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Adaptive No-Regret Learning under Factor-of-2 Slack (Theorem 2.2) -/

/-- Counterfactual single-step clearance indicator `W_{t,i}(j)` if queue `i` unilaterally deviates
to server `j` at step `t` while keeping all other queues' routes and server coins fixed. -/
noncomputable def counterfactualCleared {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ)
    (route : Fin n → Fin m) (coin : Fin m → Bool) (i : Fin n) (j : Fin m) : ℝ :=
  stepCleared t ts (Function.update route i j) coin i

theorem counterfactualCleared_def {n m : ℕ} :
    @counterfactualCleared n m = fun t ts route coin i j ↦
      stepCleared t ts (Function.update route i j) coin i := by
  rfl

@[simp] theorem counterfactualCleared_apply {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ)
    (route : Fin n → Fin m) (coin : Fin m → Bool) (i : Fin n) (j : Fin m) :
    counterfactualCleared t ts route coin i j =
      stepCleared t ts (Function.update route i j) coin i := by
  rfl

private lemma coin_indicator_le_sum_stepCleared_add_counterfactual {n m : ℕ} {t : ℕ}
    {ts : Fin n → ℤ} (r : Fin n → Fin m) (coin : Fin m → Bool) {K : Finset (Fin n)}
    {i : Fin n} (hiK : i ∈ K) (j : Fin m)
    (hact : ∀ q ∈ K, ts q ≤ (t : ℤ))
    (hdom : ∀ q ∈ K, ∀ q' ∉ K, ts q' ≤ (t : ℤ) → ts q < ts q') :
    (if coin j = true then (1 : ℝ) else 0) ≤
      (∑ q ∈ K, if r q = j then stepCleared t ts r coin q else 0) +
        counterfactualCleared t ts r coin i j := by
  by_cases hc : coin j = true
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc hn]
    by_cases hhit : ∃ q ∈ K, r q = j
    · obtain ⟨q₀, ⟨hq₀K, hsel₀⟩, _⟩ := existsUnique_selectedQueue_of_priority_dominance
        (U := ∅) (I := K) hact (by simpa using hdom) (by simp) hhit
      have hq₀r : r q₀ = j := (mem_activeSenders.mp (selectedQueue_mem_activeSenders hsel₀).1).2
      have hclr₀ : stepCleared t ts r coin q₀ = 1 :=
        stepCleared_eq_one_iff.mpr ⟨hq₀r.symm ▸ hc, hq₀r.symm ▸ hsel₀⟩
      have hterm_nn : ∀ q : Fin n,
          0 ≤ (if r q = j then stepCleared t ts r coin q else 0) := fun q ↦ by
        split_ifs
        · exact stepCleared_nonneg _ _ _ _ _
        · exact le_rfl
      have hterm : (if r q₀ = j then stepCleared t ts r coin q₀ else 0) ≤
          ∑ q ∈ K, if r q = j then stepCleared t ts r coin q else 0 :=
        Finset.single_le_sum (f := fun q ↦ if r q = j then stepCleared t ts r coin q else 0)
          (fun q _ ↦ hterm_nn q) hq₀K
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hq₀r hn, hclr₀] at hterm
      rw [counterfactualCleared_apply]
      linarith [stepCleared_nonneg t ts (Function.update r i j) coin i]
    · push Not at hhit
      let r' : Fin n → Fin m := Function.update r i j
      have hr'i : r' i = j := Function.update_self i j r
      have hdom' : ∀ x ∈ ({i} : Finset (Fin n)), ∀ q' ∉ K.erase i ∪ {i},
          ts q' ≤ (t : ℤ) → ts x < ts q' := fun x hx q' hq' hts' ↦ by
        rw [Finset.mem_singleton.mp hx]
        have hq'_notK : q' ∉ K := fun hqK ↦ hq' (by
          rw [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          by_cases h : q' = i
          · exact Or.inr h
          · exact Or.inl ⟨h, hqK⟩)
        exact hdom i hiK q' hq'_notK hts'
      have hU_avoid : ∀ u ∈ K.erase i, r' u ≠ j := fun u hu ↦ by
        rcases Finset.mem_erase.mp hu with ⟨hne, huK⟩
        dsimp only [r']; rw [Function.update_of_ne hne]; exact hhit u huK
      obtain ⟨x, ⟨hx, hsel'⟩, _⟩ := existsUnique_selectedQueue_of_priority_dominance
        (U := K.erase i) (I := {i}) (fun x hx ↦ hact x (Finset.mem_singleton.mp hx ▸ hiK))
        hdom' hU_avoid ⟨i, Finset.mem_singleton_self i, hr'i⟩
      have hxi : x = i := Finset.mem_singleton.mp hx
      subst hxi
      have hcf : counterfactualCleared t ts r coin x j = 1 := by
        rw [counterfactualCleared_apply, stepCleared_eq_one_iff, Function.update_self]
        exact ⟨hc, hsel'⟩
      have hsum_nn : 0 ≤ ∑ q ∈ K, if r q = j then stepCleared t ts r coin q else 0 :=
        Finset.sum_nonneg fun q _ ↦ by
          by_cases hq : r q = j
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hq hn]; exact stepCleared_nonneg _ _ _ _ _
          · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hq]
      linarith
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hc]
    have hsum_nn : 0 ≤ ∑ q ∈ K, if r q = j then stepCleared t ts r coin q else 0 :=
      Finset.sum_nonneg fun q _ ↦ by
        by_cases hq : r q = j
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hq hn]; exact stepCleared_nonneg _ _ _ _ _
        · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hq]
    rw [counterfactualCleared_apply]
    linarith [stepCleared_nonneg t ts (Function.update r i j) coin i]

private lemma sum_coinPrefix_le_two_mul_stepCleared_add_regret {n m : ℕ} {t : ℕ}
    {ts : Fin n → ℤ} (r : Fin n → Fin m) (coin : Fin m → Bool) {K : Finset (Fin n)}
    (i_of : Fin (min K.card m) → Fin n) (hi_mem : ∀ idx, i_of idx ∈ K)
    (hi_inj : Function.Injective i_of)
    (hact : ∀ q ∈ K, ts q ≤ (t : ℤ))
    (hdom : ∀ q ∈ K, ∀ q' ∉ K, ts q' ≤ (t : ℤ) → ts q < ts q') :
    ∑ j : Fin m with j.1 < K.card, (if coin j = true then (1 : ℝ) else 0) ≤
      2 * (∑ q ∈ K, stepCleared t ts r coin q) +
        ∑ idx : Fin (min K.card m),
          (counterfactualCleared t ts r coin (i_of idx)
              ⟨idx.1, lt_of_lt_of_le idx.2 (min_le_right _ _)⟩ -
            stepCleared t ts r coin (i_of idx)) := by
  let j_of : Fin (min K.card m) → Fin m :=
    fun idx ↦ ⟨idx.1, lt_of_lt_of_le idx.2 (min_le_right _ _)⟩
  have hj_inj : Function.Injective j_of := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  have hcoin_bij : ∑ j : Fin m with j.1 < K.card, (if coin j = true then (1 : ℝ) else 0) =
      ∑ idx : Fin (min K.card m), (if coin (j_of idx) = true then (1 : ℝ) else 0) := by
    refine (Finset.sum_bij (fun idx _ ↦ j_of idx) (fun idx _ ↦ ?_) (fun a _ b _ h ↦ hj_inj h)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le idx.2 (min_le_left _ _)⟩
    · have hj_lt : j.1 < K.card := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, lt_min hj_lt j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hpoint : ∑ idx : Fin (min K.card m), (if coin (j_of idx) = true then (1 : ℝ) else 0) ≤
      ∑ idx : Fin (min K.card m),
        ((∑ q ∈ K, if r q = j_of idx then stepCleared t ts r coin q else 0) +
          counterfactualCleared t ts r coin (i_of idx) (j_of idx)) :=
    Finset.sum_le_sum fun idx _ ↦
      coin_indicator_le_sum_stepCleared_add_counterfactual r coin (hi_mem idx) (j_of idx) hact hdom
  have hpart1 : ∑ idx : Fin (min K.card m),
      (∑ q ∈ K, if r q = j_of idx then stepCleared t ts r coin q else 0) ≤
      ∑ q ∈ K, stepCleared t ts r coin q := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    by_cases hex : ∃ idx₀ : Fin (min K.card m), r q = j_of idx₀
    · rcases hex with ⟨idx₀, hidx₀⟩
      rw [Finset.sum_eq_single idx₀]
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hidx₀ hn]
      · intro idx _ hne
        rw [ite_eq_right_iff.mpr fun hp : r q = j_of idx ↦
          False.elim (hne (hj_inj (hp.symm.trans hidx₀)))]
      · exact fun hnot ↦ absurd (Finset.mem_univ idx₀) hnot
    · push Not at hex
      calc ∑ idx : Fin (min K.card m), (if r q = j_of idx then stepCleared t ts r coin q else 0)
          = ∑ _idx : Fin (min K.card m), (0 : ℝ) :=
            Finset.sum_congr rfl fun idx _ ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp (hex idx)
        _ = 0 := by simp
        _ ≤ stepCleared t ts r coin q := stepCleared_nonneg _ _ _ _ _
  have hpart2 : ∑ idx : Fin (min K.card m), stepCleared t ts r coin (i_of idx) ≤
      ∑ q ∈ K, stepCleared t ts r coin q := by
    rw [← Finset.sum_image (f := fun q ↦ stepCleared t ts r coin q) (fun a _ b _ h ↦ hi_inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ stepCleared_nonneg _ _ _ _ _
    intro q hq; rcases Finset.mem_image.mp hq with ⟨idx, _, rfl⟩; exact hi_mem idx
  rw [hcoin_bij]
  refine hpoint.trans ?_
  rw [Finset.sum_add_distrib]
  have hsplit : ∑ idx : Fin (min K.card m),
        counterfactualCleared t ts r coin (i_of idx) (j_of idx) =
      ∑ idx : Fin (min K.card m), stepCleared t ts r coin (i_of idx) +
      ∑ idx : Fin (min K.card m),
        (counterfactualCleared t ts r coin (i_of idx) (j_of idx) -
          stepCleared t ts r coin (i_of idx)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun idx _ ↦ by ring
  linarith

/-- High-probability stretched-exponential window external no-regret property with exponent
`γ ∈ (0, 1]` for an adapted queuing system `(P, ℱ, route, coin, gap)`. -/
def HasWindowNoRegret {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (route : ℕ → Ω → Fin n → Fin m) (coin : ℕ → Ω → Fin m → Bool)
    (gap : ℕ → Ω → Fin n → ℕ) (γ : ℝ) : Prop :=
  ∀ δ > 0, ∃ C > 0, ∃ c > 0, ∀ (t₁ L₁ : ℕ) (i : Fin n) (j : Fin m) (E₁ : Set Ω),
    MeasurableSet[ℱ t₁] E₁ →
      P.real (E₁ ∩ {ω |
        ∑ k ∈ Finset.range L₁,
          counterfactualCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
            (route (t₁ + k) ω) (coin (t₁ + k) ω) i j -
        ∑ k ∈ Finset.range L₁,
          stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
            (route (t₁ + k) ω) (coin (t₁ + k) ω) i >
        δ * (L₁ : ℝ)}) ≤
        C * Real.exp (-c * (L₁ : ℝ) ^ γ) * P.real E₁

theorem hasWindowNoRegret_def {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] :
    @HasWindowNoRegret n m Ω mΩ = fun P ℱ route coin gap γ ↦
      ∀ δ > 0, ∃ C > 0, ∃ c > 0, ∀ (t₁ L₁ : ℕ) (i : Fin n) (j : Fin m) (E₁ : Set Ω),
        MeasurableSet[ℱ t₁] E₁ →
          P.real (E₁ ∩ {ω |
            ∑ k ∈ Finset.range L₁,
              counterfactualCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                (route (t₁ + k) ω) (coin (t₁ + k) ω) i j -
            ∑ k ∈ Finset.range L₁,
              stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                (route (t₁ + k) ω) (coin (t₁ + k) ω) i >
            δ * (L₁ : ℝ)}) ≤
            C * Real.exp (-c * (L₁ : ℝ) ^ γ) * P.real E₁ := by
  rfl

theorem hasWindowNoRegret_iff {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ} {γ : ℝ} :
    HasWindowNoRegret P ℱ route coin gap γ ↔
      ∀ δ > 0, ∃ C > 0, ∃ c > 0, ∀ (t₁ L₁ : ℕ) (i : Fin n) (j : Fin m) (E₁ : Set Ω),
        MeasurableSet[ℱ t₁] E₁ →
          P.real (E₁ ∩ {ω |
            ∑ k ∈ Finset.range L₁,
              counterfactualCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                (route (t₁ + k) ω) (coin (t₁ + k) ω) i j -
            ∑ k ∈ Finset.range L₁,
              stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                (route (t₁ + k) ω) (coin (t₁ + k) ω) i >
            δ * (L₁ : ℝ)}) ≤
            C * Real.exp (-c * (L₁ : ℝ) ^ γ) * P.real E₁ := by
  rfl

/-- **Adaptive no-regret learning stability under factor-of-2 slack (Theorem 2.2):**
if an adapted queuing system satisfies `HasWindowNoRegret` with exponent `γ ∈ (0, 1]` and
`2 * arrivalPrefixSum lam k < serverPrefixSum μ k` for all `1 ≤ k ≤ n`, then
`evalAge 0 route coin gap` is strongly stable. -/
theorem isStronglyStableProcess_of_hasWindowNoRegret_of_two_majorizes
    {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ} {γ : ℝ}
    (hvalid : IsValidSystemParams μ lam)
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hreg : HasWindowNoRegret P ℱ route coin gap γ)
    (hslack : ∀ k : ℕ, 1 ≤ k → k ≤ n → 2 * arrivalPrefixSum lam k < serverPrefixSum μ k) :
    IsStronglyStableProcess P (evalAge 0 route coin gap) := by
  by_cases hn : n = 0
  · subst hn; rw [isStronglyStableProcess_iff]; intro _ _ i; exact Fin.elim0 i
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hm : 0 < m := by
      by_contra hnot
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos hnot
      subst hm0
      have h1 := hslack 1 le_rfl hn_pos
      have hlam0 : 0 < lam ⟨0, hn_pos⟩ := hvalid.lam_pos ⟨0, hn_pos⟩
      have hle : lam ⟨0, hn_pos⟩ ≤ arrivalPrefixSum lam 1 := by
        rw [arrivalPrefixSum_apply]
        exact Finset.single_le_sum (fun i _ ↦ (hvalid.lam_pos i).le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩)
      have hsrv0 : serverPrefixSum μ 1 = 0 := by simp [serverPrefixSum_apply]
      linarith
    have hlam : ∀ i : Fin n, 0 < lam i ∧ lam i ≤ 1 :=
      fun i ↦ ⟨hvalid.lam_pos i, (hvalid.lam_lt_one i).le⟩
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn_pos)
    have hIcc_ne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn_pos⟩⟩
    let f₀ : ℝ := (Finset.Icc 1 n).inf' hIcc_ne
      (fun k ↦ serverPrefixSum μ k / (2 * arrivalPrefixSum lam k))
    have hf₀_gt1 : 1 < f₀ := (Finset.lt_inf'_iff hIcc_ne).mpr fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      have harr_pos : 0 < arrivalPrefixSum lam k := by
        rw [arrivalPrefixSum_apply]
        exact Finset.sum_pos (fun i _ ↦ hvalid.lam_pos i)
          ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
      exact (one_lt_div (by positivity)).mpr (hslack k hk1 hkn)
    have hf₀_pos : 0 < f₀ := zero_lt_one.trans hf₀_gt1
    let ε : ℝ := min (1 / 2) ((f₀ - 1) / (2 * f₀))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h_gt : 1 < (1 - ε) * f₀ := by
      have hle : ε ≤ (f₀ - 1) / (2 * f₀) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ f₀)
      have heq : (f₀ - 1) / (2 * f₀) * f₀ = (f₀ - 1) / 2 := by field_simp [hf₀_pos.ne']
      linarith
    let lam_min : ℝ := Finset.univ.inf' huniv lam
    have hlam_min_pos : 0 < lam_min := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hvalid.lam_pos i
    have h_gap_tail : ∀ δ_rel > 0, ∃ C_g > 0, ∃ c_g > 0,
        ∀ (t₁ L₁ : ℕ) (i : Fin n) (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
          P.real (E₁ ∩ {ω | ∑ k ∈ Finset.range L₁,
            stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
              (route (t₁ + k) ω) (coin (t₁ + k) ω) i *
              ((gap (t₁ + k) ω i : ℝ) - (lam i)⁻¹) < -(δ_rel * (L₁ : ℝ))}) ≤
            C_g * Real.exp (-c_g * (L₁ : ℝ) ^ γ) * P.real E₁ := by
      intro δ_rel hδ
      obtain ⟨C_g, hC_g, c_g, hc_g, htail⟩ :=
        adapted_gap_lower_tail hsys hlam (Fin.pos_iff_nonempty.mp hn_pos) hδ
      refine ⟨C_g, hC_g, c_g, hc_g, fun t₁ L₁ i E₁ hE₁ ↦ ?_⟩
      refine (htail t₁ L₁ i E₁ hE₁).trans ?_
      have hexp : Real.exp (-c_g * (L₁ : ℝ) ^ (1 : ℝ)) ≤ Real.exp (-c_g * (L₁ : ℝ) ^ γ) := by
        refine Real.exp_le_exp.mpr ?_
        by_cases hL : L₁ = 0
        · subst hL
          simp [Real.zero_rpow hγ.1.ne']
        · have h1L : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
          have hrpow := Real.rpow_le_rpow_of_exponent_le h1L hγ.2
          rw [Real.rpow_one] at hrpow
          rw [Real.rpow_one]
          have hmul := mul_le_mul_of_nonneg_left hrpow hc_g.le
          linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC_g.le) measureReal_nonneg
    have h_clr_tail : ∀ δ_rel ∈ Set.Ioo (0 : ℝ) 1, ∃ C_c > 0, ∃ c_c > 0,
        ∀ (t₁ L₁ : ℕ) (K : Finset (Fin n)), K.Nonempty → K ⊆ Finset.univ \ ∅ →
          ∀ (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
            P.real (E₁ ∩ {ω |
              (∀ k < L₁, ∀ i ∈ K,
                evalTimestamp 0 route coin gap (t₁ + k) ω i ≤ ((t₁ + k : ℕ) : ℤ) ∧
                ∀ q ∉ ∅ ∪ K,
                  evalTimestamp 0 route coin gap (t₁ + k) ω q ≤ ((t₁ + k : ℕ) : ℤ) →
                  evalTimestamp 0 route coin gap (t₁ + k) ω i <
                    evalTimestamp 0 route coin gap (t₁ + k) ω q) ∧
              ∑ k ∈ Finset.range L₁, ∑ i ∈ K,
                stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                  (route (t₁ + k) ω) (coin (t₁ + k) ω) i <
                (1 - δ_rel) * (L₁ : ℝ) * f₀ * arrivalSum lam K}) ≤
              C_c * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁ := by
      intro δ_rel hδ_rel
      let δ_reg : ℝ := δ_rel * f₀ * lam_min / (n : ℝ)
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hδ_reg_pos : 0 < δ_reg := div_pos (mul_pos (mul_pos hδ_rel.1 hf₀_pos) hlam_min_pos)
        hn_rpos
      obtain ⟨C_r, hC_r, c_r, hc_r, hreg_bd⟩ := (hasWindowNoRegret_iff.mp hreg) δ_reg hδ_reg_pos
      let c_coin : ℝ := 2 * δ_rel ^ 2 * f₀ ^ 2 * lam_min ^ 2 / (m : ℝ) ^ 2
      have hc_coin_pos : 0 < c_coin := by
        have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hδp : 0 < δ_rel := hδ_rel.1
        positivity
      let C_c : ℝ := 1 + (n : ℝ) * C_r
      let c_c : ℝ := min c_coin c_r
      have hC_c_pos : 0 < C_c := by positivity
      have hc_c_pos : 0 < c_c := lt_min hc_coin_pos hc_r
      refine ⟨C_c, hC_c_pos, c_c, hc_c_pos, fun t₁ L₁ K hK _ E₁ hE₁ ↦ ?_⟩
      by_cases hL₁ : L₁ = 0
      · subst hL₁
        simp only [Nat.cast_zero]
        have hempty : E₁ ∩ {ω : Ω |
            (∀ k < 0, ∀ i ∈ K,
              evalTimestamp 0 route coin gap (t₁ + k) ω i ≤ ((t₁ + k : ℕ) : ℤ) ∧
              ∀ q ∉ ∅ ∪ K,
                evalTimestamp 0 route coin gap (t₁ + k) ω q ≤ ((t₁ + k : ℕ) : ℤ) →
                evalTimestamp 0 route coin gap (t₁ + k) ω i <
                  evalTimestamp 0 route coin gap (t₁ + k) ω q) ∧
            ∑ k ∈ Finset.range 0, ∑ i ∈ K,
              stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                (route (t₁ + k) ω) (coin (t₁ + k) ω) i <
              (1 - δ_rel) * (0 : ℝ) * f₀ * arrivalSum lam K} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω ⟨_, _, hlt⟩ ↦ by simp at hlt
        rw [hempty, measureReal_empty]
        positivity
      · have hL₁_pos : 1 ≤ L₁ := Nat.pos_of_ne_zero hL₁
        have hK_mem : K.card ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨hK.card_pos, K.card_le_univ.trans_eq (Fintype.card_fin n)⟩
        have hcap : (2 * f₀) * arrivalPrefixSum lam K.card ≤ serverPrefixSum μ K.card := by
          have harr_pos : 0 < arrivalPrefixSum lam K.card := by
            rw [arrivalPrefixSum_apply]
            exact Finset.sum_pos (fun i _ ↦ hvalid.lam_pos i)
              ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK.card_pos⟩⟩
          have hf_le : f₀ ≤ serverPrefixSum μ K.card / (2 * arrivalPrefixSum lam K.card) :=
            Finset.inf'_le _ hK_mem
          have h1 := (le_div_iff₀ (by positivity : 0 < 2 * arrivalPrefixSum lam K.card)).mp hf_le
          linarith
        let k_eff : ℕ := min K.card m
        let i_of : Fin k_eff → Fin n := fun idx ↦
          (K.equivFin.symm ⟨idx.1, lt_of_lt_of_le idx.2 (min_le_left _ _)⟩).1
        have hi_mem : ∀ idx : Fin k_eff, i_of idx ∈ K := fun idx ↦
          (K.equivFin.symm ⟨idx.1, lt_of_lt_of_le idx.2 (min_le_left _ _)⟩).2
        have hi_inj : Function.Injective i_of := fun a b h ↦ by
          have hsub : (K.equivFin.symm ⟨a.1, lt_of_lt_of_le a.2 (min_le_left _ _)⟩) =
              K.equivFin.symm ⟨b.1, lt_of_lt_of_le b.2 (min_le_left _ _)⟩ := Subtype.ext h
          have hfin := K.equivFin.symm.injective hsub
          exact Fin.ext (Fin.mk.inj hfin)
        let j_of : Fin k_eff → Fin m := fun idx ↦
          ⟨idx.1, lt_of_lt_of_le idx.2 (min_le_right _ _)⟩
        let bad_coin : Set Ω := {ω | ∑ k ∈ Finset.range L₁,
          ∑ j : Fin m with j.1 < K.card, (if coin (t₁ + k) ω j = true then (1 : ℝ) else 0) ≤
            (1 - δ_rel / 2) * (L₁ : ℝ) * ((2 * f₀) * arrivalSum lam K)}
        let bad_reg : Fin k_eff → Set Ω := fun idx ↦ {ω |
          ∑ k ∈ Finset.range L₁,
            counterfactualCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
              (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx) (j_of idx) -
          ∑ k ∈ Finset.range L₁,
            stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
              (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx) >
          δ_reg * (L₁ : ℝ)}
        let bad_clr : Set Ω := {ω |
          (∀ k < L₁, ∀ i ∈ K,
            evalTimestamp 0 route coin gap (t₁ + k) ω i ≤ ((t₁ + k : ℕ) : ℤ) ∧
            ∀ q ∉ ∅ ∪ K,
              evalTimestamp 0 route coin gap (t₁ + k) ω q ≤ ((t₁ + k : ℕ) : ℤ) →
              evalTimestamp 0 route coin gap (t₁ + k) ω i <
                evalTimestamp 0 route coin gap (t₁ + k) ω q) ∧
          ∑ k ∈ Finset.range L₁, ∑ i ∈ K,
            stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
              (route (t₁ + k) ω) (coin (t₁ + k) ω) i <
            (1 - δ_rel) * (L₁ : ℝ) * f₀ * arrivalSum lam K}
        have hlam_le_arr : lam_min ≤ arrivalSum lam K := by
          rcases hK with ⟨i₀, hi₀⟩
          rw [arrivalSum_apply]
          exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans
            (Finset.single_le_sum (fun i _ ↦ (hvalid.lam_pos i).le) hi₀)
        have hsub : E₁ ∩ bad_clr ⊆ (E₁ ∩ bad_coin) ∪ ⋃ idx : Fin k_eff, (E₁ ∩ bad_reg idx) := by
          intro ω ⟨hωE, hprio, hclr_lt⟩
          by_contra hnot
          rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
          have hcoin_gt : (1 - δ_rel / 2) * (L₁ : ℝ) * ((2 * f₀) * arrivalSum lam K) <
              ∑ k ∈ Finset.range L₁, ∑ j : Fin m with j.1 < K.card,
                (if coin (t₁ + k) ω j = true then (1 : ℝ) else 0) :=
            lt_of_not_ge fun hle ↦ hnot.1 ⟨hωE, hle⟩
          have hreg_le : ∀ idx : Fin k_eff,
              ∑ k ∈ Finset.range L₁,
                counterfactualCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                  (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx) (j_of idx) -
              ∑ k ∈ Finset.range L₁,
                stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                  (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx) ≤
              δ_reg * (L₁ : ℝ) := fun idx ↦
            le_of_not_gt fun hgt ↦ hnot.2 idx ⟨hωE, hgt⟩
          have hstep_sum : ∑ k ∈ Finset.range L₁, ∑ j : Fin m with j.1 < K.card,
              (if coin (t₁ + k) ω j = true then (1 : ℝ) else 0) ≤
              2 * (∑ k ∈ Finset.range L₁, ∑ i ∈ K,
                stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                  (route (t₁ + k) ω) (coin (t₁ + k) ω) i) +
              ∑ idx : Fin (min K.card m), (∑ k ∈ Finset.range L₁,
                counterfactualCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                  (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx) (j_of idx) -
                ∑ k ∈ Finset.range L₁,
                  stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                    (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx)) := by
            have h1 : ∑ k ∈ Finset.range L₁, ∑ j : Fin m with j.1 < K.card,
                (if coin (t₁ + k) ω j = true then (1 : ℝ) else 0) ≤
                ∑ k ∈ Finset.range L₁, (2 * (∑ i ∈ K,
                  stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                    (route (t₁ + k) ω) (coin (t₁ + k) ω) i) +
                  ∑ idx : Fin (min K.card m),
                    (counterfactualCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                      (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx) (j_of idx) -
                      stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                        (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkL : k < L₁ := Finset.mem_range.mp hk
              exact sum_coinPrefix_le_two_mul_stepCleared_add_regret (route (t₁ + k) ω)
                (coin (t₁ + k) ω) i_of hi_mem hi_inj
                (fun i hi ↦ (hprio k hkL i hi).1)
                (fun i hi q hq ↦ (hprio k hkL i hi).2 q (by simpa using hq))
            refine h1.trans_eq ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun idx _ ↦ Finset.sum_sub_distrib _ _
          have hsum_reg_bd : ∑ idx : Fin k_eff, (∑ k ∈ Finset.range L₁,
              counterfactualCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx) (j_of idx) -
              ∑ k ∈ Finset.range L₁,
                stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
                  (route (t₁ + k) ω) (coin (t₁ + k) ω) (i_of idx)) ≤
              δ_rel * (L₁ : ℝ) * f₀ * arrivalSum lam K := by
            have hk_le_n : (k_eff : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (min_le_left K.card m).trans
                (K.card_le_univ.trans_eq (Fintype.card_fin n))
            calc ∑ idx : Fin k_eff, _ ≤ ∑ _idx : Fin k_eff, (δ_reg * (L₁ : ℝ)) :=
                  Finset.sum_le_sum fun idx _ ↦ hreg_le idx
              _ = (k_eff : ℝ) * (δ_reg * (L₁ : ℝ)) := by simp
              _ ≤ (n : ℝ) * (δ_reg * (L₁ : ℝ)) :=
                  mul_le_mul_of_nonneg_right hk_le_n (by positivity)
              _ = δ_rel * (L₁ : ℝ) * f₀ * lam_min := by
                  dsimp only [δ_reg]; field_simp [hn_rpos.ne']
              _ ≤ δ_rel * (L₁ : ℝ) * f₀ * arrivalSum lam K :=
                  mul_le_mul_of_nonneg_left hlam_le_arr
                    (mul_nonneg (mul_nonneg hδ_rel.1.le (Nat.cast_nonneg L₁)) hf₀_pos.le)
          have hcoef_eq : (1 - δ_rel / 2) * (L₁ : ℝ) * ((2 * f₀) * arrivalSum lam K) -
              δ_rel * (L₁ : ℝ) * f₀ * arrivalSum lam K =
              2 * ((1 - δ_rel) * (L₁ : ℝ) * f₀ * arrivalSum lam K) := by ring
          linarith
        have hcoin_tail : P.real (E₁ ∩ bad_coin) ≤
            Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁ := by
          have hbase := coinPrefix_block_tail hvalid hsys hm K (by positivity : 0 < 2 * f₀)
            (by linarith [hδ_rel.1] : 0 < δ_rel / 2) hcap t₁ L₁ hL₁_pos hE₁
          have h1L : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁_pos
          have hrpow := Real.rpow_le_rpow_of_exponent_le h1L hγ.2
          rw [Real.rpow_one] at hrpow
          have hpow_le : lam_min ^ 2 ≤ (arrivalSum lam K) ^ 2 :=
            pow_le_pow_left₀ hlam_min_pos.le hlam_le_arr 2
          have hexp_le : Real.exp (-(2 * (δ_rel / 2) ^ 2 * (2 * f₀) ^ 2 *
                (arrivalSum lam K) ^ 2 / (m : ℝ) ^ 2) * (L₁ : ℝ)) ≤
              Real.exp (-c_c * (L₁ : ℝ) ^ γ) := by
            refine Real.exp_le_exp.mpr ?_
            have hconst_eq : 2 * (δ_rel / 2) ^ 2 * (2 * f₀) ^ 2 = 2 * δ_rel ^ 2 * f₀ ^ 2 := by
              ring
            have hnum_le : 2 * δ_rel ^ 2 * f₀ ^ 2 * lam_min ^ 2 ≤
                2 * (δ_rel / 2) ^ 2 * (2 * f₀) ^ 2 * (arrivalSum lam K) ^ 2 := by
              rw [hconst_eq]
              exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
            have hcc_le : c_c ≤ 2 * (δ_rel / 2) ^ 2 * (2 * f₀) ^ 2 *
                (arrivalSum lam K) ^ 2 / (m : ℝ) ^ 2 :=
              (min_le_left _ _).trans (div_le_div_of_nonneg_right hnum_le (sq_nonneg _))
            calc -(2 * (δ_rel / 2) ^ 2 * (2 * f₀) ^ 2 * (arrivalSum lam K) ^ 2 / (m : ℝ) ^ 2) *
                  (L₁ : ℝ)
                ≤ -c_c * (L₁ : ℝ) :=
                  mul_le_mul_of_nonneg_right (neg_le_neg hcc_le) (Nat.cast_nonneg L₁)
              _ = -(c_c * (L₁ : ℝ)) := by ring
              _ ≤ -(c_c * (L₁ : ℝ) ^ γ) := neg_le_neg
                  (mul_le_mul_of_nonneg_left hrpow hc_c_pos.le)
              _ = -c_c * (L₁ : ℝ) ^ γ := by ring
          exact hbase.trans (mul_le_mul_of_nonneg_right hexp_le measureReal_nonneg)
        have hreg_sum_bd : P.real (⋃ idx : Fin k_eff, (E₁ ∩ bad_reg idx)) ≤
            ((n : ℝ) * C_r) * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁ := by
          have hbi : P.real (⋃ idx ∈ (Finset.univ : Finset (Fin k_eff)), (E₁ ∩ bad_reg idx)) ≤
              ∑ idx : Fin k_eff, P.real (E₁ ∩ bad_reg idx) :=
            measureReal_biUnion_finset_le _ _
          have heq_uni : (⋃ idx : Fin k_eff, (E₁ ∩ bad_reg idx)) =
              ⋃ idx ∈ (Finset.univ : Finset (Fin k_eff)), (E₁ ∩ bad_reg idx) := by
            ext ω; simp
          rw [heq_uni]
          refine hbi.trans ?_
          have hexp_r : Real.exp (-c_r * (L₁ : ℝ) ^ γ) ≤ Real.exp (-c_c * (L₁ : ℝ) ^ γ) :=
            Real.exp_le_exp.mpr (by
              nlinarith [min_le_right c_coin c_r, Real.rpow_nonneg (Nat.cast_nonneg L₁) γ])
          have hk_le_n : (k_eff : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (min_le_left K.card m).trans
              (K.card_le_univ.trans_eq (Fintype.card_fin n))
          calc ∑ idx : Fin k_eff, P.real (E₁ ∩ bad_reg idx)
              ≤ ∑ _idx : Fin k_eff, C_r * Real.exp (-c_r * (L₁ : ℝ) ^ γ) * P.real E₁ :=
                Finset.sum_le_sum fun idx _ ↦ hreg_bd t₁ L₁ (i_of idx) (j_of idx) E₁ hE₁
            _ ≤ ∑ _idx : Fin k_eff, C_r * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁ :=
                Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_r hC_r.le) measureReal_nonneg
            _ = (k_eff : ℝ) * (C_r * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁) := by simp
            _ ≤ (n : ℝ) * (C_r * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁) :=
                mul_le_mul_of_nonneg_right hk_le_n (by positivity)
            _ = ((n : ℝ) * C_r) * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁ := by ring
        calc P.real (E₁ ∩ bad_clr)
            ≤ P.real ((E₁ ∩ bad_coin) ∪ ⋃ idx : Fin k_eff, (E₁ ∩ bad_reg idx)) :=
              measureReal_mono hsub (measure_ne_top P _)
          _ ≤ P.real (E₁ ∩ bad_coin) + P.real (⋃ idx : Fin k_eff, (E₁ ∩ bad_reg idx)) :=
              measureReal_union_le _ _
          _ ≤ Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁ +
                ((n : ℝ) * C_r) * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁ :=
              add_le_add hcoin_tail hreg_sum_bd
          _ = C_c * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁ := by dsimp only [C_c]; ring
    have hhts : ∀ t i, Measurable[ℱ t] (fun ω ↦ evalTimestamp 0 route coin gap t ω i) :=
      fun t i ↦ measurable_evalTimestamp_coord_adapted hsys t i
    have hclr_m : ∀ t i, Measurable[ℱ (t + 1)] (fun ω ↦
        stepCleared t (evalTimestamp 0 route coin gap t ω) (route t ω) (coin t ω) i) :=
      fun t i ↦ measurable_stepCleared_coord_adapted hsys t i
    have hgap_m : ∀ t i, Measurable[ℱ (t + 1)] (fun ω ↦ gap t ω i) := fun t i ↦
      @measurable_pi_eval_coord Ω (Fin n) ℕ (ℱ (t + 1)) _ (gap t) (hsys.gap_meas t) i
    have h_win := evalAge_window_decrease_of_block_tail P ℱ 0 route coin gap lam
      (fun i ↦ hvalid.lam_pos i) (by simpa using huniv) hf₀_pos.le hγ hhts hclr_m hgap_m
      h_gap_tail h_clr_tail hn_pos hε_pos
    have h_win' : ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
        let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
        ∀ (E₀ : Set Ω), MeasurableSet[ℱ t] E₀ →
          (∀ ω ∈ E₀, (w : ℝ) * f₀ ≤
            Finset.univ.sup' huniv (fun q ↦ evalAge 0 route coin gap t ω q)) →
          P.real (E₀ ∩ {ω | (1 - (1 - ε) * f₀) * (w : ℝ) <
            Finset.univ.sup' huniv (fun q ↦ evalAge 0 route coin gap (t + w) ω q) -
              Finset.univ.sup' huniv (fun q ↦ evalAge 0 route coin gap t ω q)}) ≤
            C₁ * Real.exp (-C₂ * (a : ℝ) ^ γ) * P.real E₀ := by
      rcases h_win with ⟨C₁, hC₁, C₂, hC₂, hbd⟩
      refine ⟨C₁, hC₁, C₂, hC₂, fun t a E₀ hE₀ hcond ↦ ?_⟩
      simpa only [Finset.sdiff_empty] using hbd t a E₀ hE₀ fun ω hω ↦
        ⟨by simpa only [Finset.sdiff_empty] using hcond ω hω,
          ((Finset.univ \ ∅).filter _).card_le_univ.trans_eq (Fintype.card_fin n)⟩
    have hB_pos : 0 < (Nat.ceil (6 / ε)) ^ (n - 1) :=
      pow_pos (Nat.ceil_pos.mpr (by positivity)) (n - 1)
    exact isStronglyStableProcess_of_window_tail_bound hn_pos hsys hlam hB_pos hε_pos hε_lt1
      h_gt hγ h_win'

/-! ### Unconditional non-degenerate `HasWindowNoRegret` witness -/

/-- Server success rates `(4 / 5, 4 / 5)` for the factor-of-2 no-regret learning witness. -/
noncomputable def noRegretWitnessService : Fin 2 → ℝ := ![4 / 5, 4 / 5]
theorem noRegretWitnessService_def : noRegretWitnessService = ![4 / 5, 4 / 5] := by rfl
@[simp] theorem noRegretWitnessService_apply (j : Fin 2) :
    noRegretWitnessService j = 4 / 5 := by fin_cases j <;> rfl

/-- Arrival rates `(3 / 10, 1 / 4)` for the factor-of-2 no-regret learning witness. -/
noncomputable def noRegretWitnessArrival : Fin 2 → ℝ := ![3 / 10, 1 / 4]
theorem noRegretWitnessArrival_def : noRegretWitnessArrival = ![3 / 10, 1 / 4] := by rfl

/-- Dedicated one-to-one routing policy `noRegretWitnessRoute t ω i = i`. -/
def noRegretWitnessRoute : ℕ → EnvSampleSpace 2 2 → Fin 2 → Fin 2 := fun _ _ i ↦ i
theorem noRegretWitnessRoute_def :
    noRegretWitnessRoute = fun (_ : ℕ) (_ : EnvSampleSpace 2 2) (i : Fin 2) ↦ i := by rfl
@[simp] theorem noRegretWitnessRoute_apply (t : ℕ) (ω : EnvSampleSpace 2 2) (i : Fin 2) :
    noRegretWitnessRoute t ω i = i := by rfl

private lemma noRegretWitness_valid :
    IsValidSystemParams noRegretWitnessService noRegretWitnessArrival :=
  isValidSystemParams_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [noRegretWitnessArrival],
     fun i j hij ↦ by
       fin_cases i <;> fin_cases j <;> simp [noRegretWitnessArrival] at hij ⊢; norm_num,
     fun j ↦ by simp; norm_num,
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

private lemma noRegretWitness_slack : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    2 * arrivalPrefixSum noRegretWitnessArrival k < serverPrefixSum noRegretWitnessService k :=
  fun k hk1 hk2 ↦ by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
      · rw [arrivalPrefixSum_apply, serverPrefixSum_apply, Finset.sum_filter, Finset.sum_filter,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [noRegretWitnessArrival]; norm_num

private lemma noRegretWitness_adapted : IsAdaptedEnvPolicy noRegretWitnessRoute :=
  isAdaptedEnvPolicy_iff.mpr fun _ ↦ measurable_const

private lemma nr_stepCleared_eq_coin_of_le (s : ℕ) (ts : Fin 2 → ℤ) (i : Fin 2)
    (hact : ts i ≤ (s : ℤ)) (coin : Fin 2 → Bool) :
    stepCleared s ts (fun q ↦ q) coin i = if coin i = true then 1 else 0 := by
  have hsel : selectedQueue s ts (fun q ↦ q) i = some i := by
    refine selectedQueue_eq_some_iff.mpr ⟨mem_activeSenders.mpr ⟨hact, rfl⟩, fun k hk ↦ ?_⟩
    have hkeq : k = i := (mem_activeSenders.mp hk).2
    subst hkeq; exact Or.inr ⟨rfl, le_rfl⟩
  rw [stepCleared_apply, hsel]
  split_ifs <;> simp_all

private lemma nr_counterfactual_sub_stepCleared_le_ite (s : ℕ) (ts : Fin 2 → ℤ)
    (coin : Fin 2 → Bool) (i j : Fin 2) :
    counterfactualCleared s ts (fun q ↦ q) coin i j - stepCleared s ts (fun q ↦ q) coin i ≤
      if ts i ≤ (s : ℤ) then
        (if coin j = true then (1 : ℝ) else 0) - (if coin i = true then (1 : ℝ) else 0)
      else 0 := by
  by_cases hact : ts i ≤ (s : ℤ)
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hact hn, counterfactualCleared_apply,
      nr_stepCleared_eq_coin_of_le s ts i hact coin]
    refine sub_le_sub_right ?_ _
    by_cases hcf : stepCleared s ts (Function.update (fun q ↦ q) i j) coin i = 1
    · rcases stepCleared_eq_one_iff.mp hcf with ⟨hcoin, _⟩
      rw [hcf, Function.update_self] at *
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcoin hn]
    · have hcf0 : stepCleared s ts (Function.update (fun q ↦ q) i j) coin i = 0 :=
        (stepCleared_eq_zero_or_one _ _ _ _ _).resolve_right hcf
      rw [hcf0]; split_ifs <;> norm_num
  · have hgt : (s : ℤ) < ts i := not_le.mp hact
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hact, counterfactualCleared_apply,
      stepCleared_eq_zero_of_gt hgt, stepCleared_eq_zero_of_gt hgt, sub_self]

private lemma nr_measurable_one_add_indicator {Ω : Type*} [m' : MeasurableSpace Ω]
    {s : Set Ω} (hs : MeasurableSet s) {f : Ω → ℝ} (hf : Measurable f) :
    StronglyMeasurable (fun ω ↦ (1 : ℝ) + s.indicator f ω) :=
  (measurable_const.add (hf.indicator hs)).stronglyMeasurable

/-- The dedicated stochastic system `(noRegretWitnessService, noRegretWitnessArrival,
noRegretWitnessRoute)` unconditionally satisfies `HasWindowNoRegret` with exponent `γ = 1`. -/
theorem hasWindowNoRegret_noRegretWitnessRoute :
    HasWindowNoRegret (envMeasure noRegretWitnessService noRegretWitnessArrival)
      (envFiltration 2 2) noRegretWitnessRoute envCoin envGap 1 := by
  rw [hasWindowNoRegret_iff]
  intro δ hδ
  refine ⟨1, zero_lt_one, min 1 (δ ^ 2 / 2), lt_min zero_lt_one (by positivity),
    fun t₁ L₁ i j E₁ hE₁ ↦ ?_⟩
  rw [Real.rpow_one, one_mul]
  by_cases hL₁ : L₁ = 0
  · subst hL₁; simp
  · have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero hL₁
    have hsys := isAdaptedQueuingSystem_env
      noRegretWitnessService noRegretWitnessArrival noRegretWitness_adapted
    let P := envMeasure noRegretWitnessService noRegretWitnessArrival
    let ℱ := envFiltration 2 2
    let A_set : ℕ → Set (EnvSampleSpace 2 2) := fun k ↦
      {ω | evalTimestamp 0 noRegretWitnessRoute envCoin envGap (t₁ + k) ω i ≤
        ((t₁ + k : ℕ) : ℤ)}
    let f_diff : ℕ → EnvSampleSpace 2 2 → ℝ := fun k ω ↦
      (if envCoin (n := 2) (m := 2) (t₁ + k) ω j = true then (1 : ℝ) else 0) -
        (if envCoin (n := 2) (m := 2) (t₁ + k) ω i = true then (1 : ℝ) else 0)
    let X : ℕ → EnvSampleSpace 2 2 → ℝ := fun k ω ↦ 1 + (A_set k).indicator (f_diff k) ω
    have hA_meas : ∀ k : ℕ, MeasurableSet[ℱ (t₁ + k)] (A_set k) := fun k ↦ by
      have hts := measurable_evalTimestamp_coord_adapted hsys (t₁ + k) i
      change MeasurableSet[ℱ (t₁ + k)]
        ((fun ω ↦ evalTimestamp 0 noRegretWitnessRoute envCoin envGap (t₁ + k) ω i) ⁻¹'
          Set.Iic ((t₁ + k : ℕ) : ℤ))
      exact hts (DiscreteMeasurableSpace.forall_measurableSet _)
    have hX_meas : ∀ k < L₁, StronglyMeasurable[ℱ (t₁ + k + 1)] (X k) := fun k _ ↦ by
      have hm_coin := hsys.coin_meas (t₁ + k)
      have hf_m : Measurable[ℱ (t₁ + k + 1)] (f_diff k) :=
        @measurable_comp_discrete (EnvSampleSpace 2 2) (Fin 2 → Bool) ℝ
          (ℱ (t₁ + k + 1)) _ _ _ (envCoin (n := 2) (m := 2) (t₁ + k))
          (fun c : Fin 2 → Bool ↦
            (if c j = true then (1 : ℝ) else 0) - (if c i = true then (1 : ℝ) else 0))
          hm_coin
      have hA_m1 : MeasurableSet[ℱ (t₁ + k + 1)] (A_set k) :=
        ℱ.mono (Nat.le_succ (t₁ + k)) _ (hA_meas k)
      exact @nr_measurable_one_add_indicator (EnvSampleSpace 2 2) (ℱ (t₁ + k + 1))
        (A_set k) hA_m1 (f_diff k) hf_m
    have hX_mem : ∀ k < L₁, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 2 := fun k _ ↦
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [X]
        by_cases hωA : ω ∈ A_set k
        · rw [Set.indicator_of_mem hωA]; dsimp only [f_diff]; split_ifs <;> constructor <;> norm_num
        · rw [Set.indicator_of_notMem hωA]; constructor <;> norm_num
    have hX_ce : ∀ k < L₁, P[X k | ℱ (t₁ + k)] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := fun k _ ↦ by
      have hm_coin : Measurable (envCoin (n := 2) (m := 2) (t₁ + k)) :=
        (hsys.coin_meas (t₁ + k)).mono (ℱ.le (t₁ + k + 1)) le_rfl
      have hterm_int : ∀ u : Fin 2,
          Integrable (fun ω ↦ if envCoin (n := 2) (m := 2) (t₁ + k) ω u = true then (1 : ℝ) else 0)
            P := fun u ↦
        (integrable_const (1 : ℝ)).mono'
          (measurable_comp_discrete (fun c : Fin 2 → Bool ↦
            if c u = true then (1 : ℝ) else 0) hm_coin).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
      have hf_int : Integrable (f_diff k) P := (hterm_int j).sub (hterm_int i)
      have hf_comap : Measurable[MeasurableSpace.comap (envCoin (n := 2) (m := 2) (t₁ + k))
          inferInstance] (f_diff k) :=
        @measurable_comp_discrete (EnvSampleSpace 2 2) (Fin 2 → Bool) ℝ
          (MeasurableSpace.comap (envCoin (n := 2) (m := 2) (t₁ + k)) inferInstance) _ _ _
          (envCoin (n := 2) (m := 2) (t₁ + k))
          (fun c : Fin 2 → Bool ↦
            (if c j = true then (1 : ℝ) else 0) - (if c i = true then (1 : ℝ) else 0))
          (@comap_measurable (EnvSampleSpace 2 2) (Fin 2 → Bool) _ _)
      have hind : Indep (ℱ (t₁ + k))
          (MeasurableSpace.comap (envCoin (n := 2) (m := 2) (t₁ + k)) inferInstance) P :=
        indep_of_indep_of_le_left (indep_coin_of_isAdapted hsys (t₁ + k)) le_sup_left
      have hce_f := condExp_const_of_indep (ℱ.le (t₁ + k)) hind hf_comap hf_int
      have hint_f : ∫ ω, f_diff k ω ∂P = 0 := by
        dsimp only [f_diff]
        rw [integral_sub (hterm_int j) (hterm_int i),
          integral_coin_eq_mu noRegretWitness_valid hsys (t₁ + k) j,
          integral_coin_eq_mu noRegretWitness_valid hsys (t₁ + k) i]
        simp
      have hce_ind := condExp_indicator hf_int (hA_meas k)
      have hA_int : Integrable ((A_set k).indicator (f_diff k)) P :=
        hf_int.indicator (ℱ.le (t₁ + k) _ (hA_meas k))
      have hce_add := condExp_add (integrable_const (1 : ℝ)) hA_int (ℱ (t₁ + k))
      filter_upwards [hce_add, hce_ind, hce_f] with ω h1 h2 h3
      change P[(fun _ ↦ (1 : ℝ)) + (A_set k).indicator (f_diff k) | ℱ (t₁ + k)] ω ≤ 1
      rw [h1, Pi.add_apply, condExp_const (ℱ.le (t₁ + k)), h2, Set.indicator_apply]
      split_ifs
      · rw [h3, hint_f, add_zero]
      · rw [add_zero]
    have haz := measureReal_inter_sum_ge_of_condExp_le (P := P) (ℱ := ℱ) (X := X)
      (t₀ := t₁) (w := L₁) (M := 2) (μ_val := 1) (u := δ * (L₁ : ℝ))
      hE₁ (by norm_num) (mul_nonneg hδ.le (Nat.cast_nonneg L₁)) hX_meas hX_mem hX_ce
    have hsub : E₁ ∩ {ω |
        ∑ k ∈ Finset.range L₁,
          counterfactualCleared (t₁ + k)
              (evalTimestamp 0 noRegretWitnessRoute envCoin envGap (t₁ + k) ω)
              (noRegretWitnessRoute (t₁ + k) ω) (envCoin (t₁ + k) ω) i j -
        ∑ k ∈ Finset.range L₁,
          stepCleared (t₁ + k)
              (evalTimestamp 0 noRegretWitnessRoute envCoin envGap (t₁ + k) ω)
              (noRegretWitnessRoute (t₁ + k) ω) (envCoin (t₁ + k) ω) i >
        δ * (L₁ : ℝ)} ⊆
        E₁ ∩ {ω | (L₁ : ℝ) * 1 + δ * (L₁ : ℝ) ≤ ∑ k ∈ Finset.range L₁, X k ω} := by
      intro ω ⟨hωE, hreg_gt⟩
      refine ⟨hωE, ?_⟩
      change (L₁ : ℝ) * 1 + δ * (L₁ : ℝ) ≤ ∑ k ∈ Finset.range L₁, X k ω
      have hterm : ∀ k ∈ Finset.range L₁,
          counterfactualCleared (t₁ + k)
              (evalTimestamp 0 noRegretWitnessRoute envCoin envGap (t₁ + k) ω)
              (noRegretWitnessRoute (t₁ + k) ω) (envCoin (t₁ + k) ω) i j -
          stepCleared (t₁ + k)
              (evalTimestamp 0 noRegretWitnessRoute envCoin envGap (t₁ + k) ω)
              (noRegretWitnessRoute (t₁ + k) ω) (envCoin (t₁ + k) ω) i ≤
          (A_set k).indicator (f_diff k) ω := fun k _ ↦ by
        rw [Set.indicator_apply]
        exact nr_counterfactual_sub_stepCleared_le_ite (t₁ + k) _ _ i j
      have hsum_le := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib] at hsum_le
      have hX_sum : ∑ k ∈ Finset.range L₁, X k ω =
          (L₁ : ℝ) * 1 + ∑ k ∈ Finset.range L₁, (A_set k).indicator (f_diff k) ω := by
        simp [X, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hX_sum]
      change δ * (L₁ : ℝ) < _ at hreg_gt
      linarith
    have hexp_le : Real.exp (-2 * (δ * (L₁ : ℝ)) ^ 2 / ((L₁ : ℝ) * 2 ^ 2)) ≤
        Real.exp (-(min 1 (δ ^ 2 / 2)) * (L₁ : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hL₁_r : (0 : ℝ) < (L₁ : ℝ) := Nat.cast_pos.mpr hL₁_pos
      have heq : -2 * (δ * (L₁ : ℝ)) ^ 2 / ((L₁ : ℝ) * 2 ^ 2) = -(δ ^ 2 / 2) * (L₁ : ℝ) := by
        field_simp [hL₁_r.ne']
      rw [heq]
      nlinarith [min_le_right 1 (δ ^ 2 / 2)]
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (haz.trans (mul_le_mul_of_nonneg_right hexp_le measureReal_nonneg))

/-- **Unconditional non-degenerate witness for `HasWindowNoRegret` and Theorem 2.2:**
the `2`-queue, `2`-server system with `noRegretWitnessService = ![4 / 5, 4 / 5]`,
`noRegretWitnessArrival = ![3 / 10, 1 / 4]`, and dedicated routing `noRegretWitnessRoute`
satisfies `IsValidSystemParams`, `IsAdaptedQueuingSystem`, `γ = 1 ∈ Set.Ioc 0 1`,
`HasWindowNoRegret`, strict factor-of-2 capacity slack, and `IsStronglyStableProcess`. -/
theorem exists_nontrivial_hasWindowNoRegret_witness :
    ∃ (μ : Fin 2 → ℝ) (lam : Fin 2 → ℝ)
      (route : ℕ → EnvSampleSpace 2 2 → Fin 2 → Fin 2) (γ : ℝ),
      IsValidSystemParams μ lam ∧
      IsAdaptedQueuingSystem (envMeasure μ lam) (envFiltration 2 2) μ lam route
        (envCoin (n := 2) (m := 2)) (envGap (n := 2) (m := 2)) ∧
      γ ∈ Set.Ioc (0 : ℝ) 1 ∧
      HasWindowNoRegret (envMeasure μ lam) (envFiltration 2 2) route
        (envCoin (n := 2) (m := 2)) (envGap (n := 2) (m := 2)) γ ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 → 2 * arrivalPrefixSum lam k < serverPrefixSum μ k) ∧
      IsStronglyStableProcess (envMeasure μ lam)
        (evalAge 0 route (envCoin (n := 2) (m := 2)) (envGap (n := 2) (m := 2))) := by
  have hsys := isAdaptedQueuingSystem_env
    noRegretWitnessService noRegretWitnessArrival noRegretWitness_adapted
  have hγ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  exact ⟨noRegretWitnessService, noRegretWitnessArrival, noRegretWitnessRoute, 1,
    noRegretWitness_valid, hsys, hγ, hasWindowNoRegret_noRegretWitnessRoute,
    noRegretWitness_slack, isStronglyStableProcess_of_hasWindowNoRegret_of_two_majorizes
      noRegretWitness_valid hsys hγ hasWindowNoRegret_noRegretWitnessRoute noRegretWitness_slack⟩

end Papers.arxiv_2011_10205
