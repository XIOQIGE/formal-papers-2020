module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranvir Rana, Sreeram Kannan, David Tse,
   Pramod Viswanath, "Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self
   Allocation", arXiv:2005.09610 (v1), https://arxiv.org/abs/2005.09610. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09610.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Information-Theoretic Limits and Asynchronous Rotation

This module formalizes the information-theoretic upper bounds on achievable time-averaged
honest fractions and the asynchronous periodic rotation bound from `dynamicSA.tex` and
`systemView.tex` of `arXiv:2005.09610v1`:

- **Replicating adversary and general upper bound (`eq:info_theoretic_1`)**:
  `replicatingAdvStrategy` mirrors honest allocations proportionally as `(β / γ) * g_i`,
  capping `honestFrac` at `γ / (γ + β)` (`γ` when `γ + β = 1`), yielding
  `eq_info_theoretic_1_policy` and `eq_info_theoretic_1_optValue`.
- **Static uniform `O(1/K)` bound**: `concentratedAdvStrategy` places all adversarial power `β`
  on a single shard `i₀`, proving `staticUniform_worstCase_le`.
- **Finite-`N` (`N < K`) information-theoretic limit (`eqn:finiteNSum`, `eq:info_theoretic_2`)**:
  for policies with at most `N` active shards per round (`IsSupportBoundedPolicy`) and discrete
  `n`-node allocations (`n ≤ N`), `finiteN_sum_avgHonestFrac_le` and `eq_info_theoretic_2`
  strengthen the bound by `N / K`.
- **Asynchronous periodic rotation (`systemView.tex`)**: `convexOn_div_add_left` and
  `async_rotation_jensen` lift to `async_rotation_block_avg_ge` over `m` blocks of length `Δ`.

## Main declarations

- `Papers.arxiv_2005_09610.replicatingAdvStrategy`,
  `Papers.arxiv_2005_09610.eq_info_theoretic_1_policy`,
  `Papers.arxiv_2005_09610.eq_info_theoretic_1_optValue`.
- `Papers.arxiv_2005_09610.concentratedAdvStrategy`,
  `Papers.arxiv_2005_09610.staticUniform_worstCase_le`.
- `Papers.arxiv_2005_09610.IsSupportBoundedPolicy`,
  `Papers.arxiv_2005_09610.finiteN_sum_avgHonestFrac_le`,
  `Papers.arxiv_2005_09610.eq_info_theoretic_2`,
  `Papers.arxiv_2005_09610.eq_info_theoretic_2_discrete`.
- `Papers.arxiv_2005_09610.convexOn_div_add_left`,
  `Papers.arxiv_2005_09610.async_rotation_jensen`,
  `Papers.arxiv_2005_09610.async_rotation_block_avg_ge`.
- `Papers.arxiv_2005_09610.infoLimits_nonempty`.

## Source correspondence

- `dynamicSA.tex:35-42`, `\eqref{eq:info_theoretic_1}`: `replicatingAdvStrategy`,
  `honestFrac_replicating`, `eq_info_theoretic_1_policy`, `eq_info_theoretic_1_optValue`.
- `dynamicSA.tex:55-57`: `concentratedAdvStrategy`, `staticUniform_worstCase_le`.
- `dynamicSA.tex:247-257`, `\eqref{eqn:finiteNSum}`, `\eqref{eq:info_theoretic_2}`:
  `IsSupportBoundedPolicy`, `finiteN_sum_avgHonestFrac_le`, `eq_info_theoretic_2`,
  `eq_info_theoretic_2_discrete`.
- `systemView.tex:16-20`: `convexOn_div_add_left`, `async_rotation_jensen`,
  `async_rotation_block_avg_ge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2005_09610

open scoped BigOperators

/-! ### Replicating adversary and `eq:info_theoretic_1` -/

/-- Replicating adversary strategy setting `β_i = (β / γ) * γ_i` on every valid honest
allocation `g`, and falling back to `uniformAlloc K β` outside the honest simplex. -/
noncomputable def replicatingAdvStrategy (K : ℕ) (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 ≤ β) : AdvStrategy K β where
  choose _ _ g := by
    classical
    exact if IsHonestAlloc K γ g then fun i ↦ (β / γ) * g i else uniformAlloc K β
  valid _ _ g := by
    classical
    by_cases hg : IsHonestAlloc K γ g
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg h), isAdvAlloc_iff]
      refine ⟨fun i ↦ mul_nonneg (div_nonneg hβ hγ.le) (hg.nonneg i), ?_⟩
      rw [← Finset.mul_sum, hg.sum_eq, div_mul_cancel₀ _ hγ.ne']
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
      exact isAdvAlloc_uniformAlloc hK hβ

theorem replicatingAdvStrategy_choose_of_valid {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ))
    {g : Fin K → ℝ} (hg : IsHonestAlloc K γ g) :
    (replicatingAdvStrategy K hK hγ hβ).choose t hist g = fun i ↦ (β / γ) * g i := by
  unfold replicatingAdvStrategy; dsimp only; split_ifs; rfl

theorem replicatingAdvStrategy_choose_of_not_valid {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ))
    {g : Fin K → ℝ} (hg : ¬ IsHonestAlloc K γ g) :
    (replicatingAdvStrategy K hK hγ hβ).choose t hist g = uniformAlloc K β := by
  unfold replicatingAdvStrategy; dsimp only; split_ifs; rfl

theorem gameAdv_replicating {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 ≤ β) (f : HonestPolicy K γ) (t : ℕ) :
    gameAdv f (replicatingAdvStrategy K hK hγ hβ) t =
      fun i ↦ (β / γ) * gameHonest f (replicatingAdvStrategy K hK hγ hβ) t i := by
  rw [gameAdv_eq]
  exact replicatingAdvStrategy_choose_of_valid hK hγ hβ t _
    (gameHonest_valid f (replicatingAdvStrategy K hK hγ hβ) t)

/-- Against a proportional replicating allocation `(β / γ) * g`, every nonzero shard receives
honest fraction `γ / (γ + β)` and every zero shard receives `0`. -/
theorem honestFrac_replicating {K : ℕ} {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β)
    (g : Fin K → ℝ) (i : Fin K) :
    honestFrac g (fun j ↦ (β / γ) * g j) i = if g i = 0 then 0 else γ / (γ + β) := by
  rw [honestFrac_apply]
  by_cases hgi : g i = 0
  · simp [hgi]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgi)]
    have hsum : γ + β ≠ 0 := by linarith
    field_simp [hgi, hγ.ne', hsum]

theorem honestFrac_replicating_le {K : ℕ} {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β)
    (g : Fin K → ℝ) (i : Fin K) :
    honestFrac g (fun j ↦ (β / γ) * g j) i ≤ γ / (γ + β) := by
  rw [honestFrac_replicating hγ hβ g i]
  split_ifs
  · exact div_nonneg hγ.le (by linarith)
  · exact le_rfl

theorem honestFrac_replicating_eq_of_add_eq_one {K : ℕ} {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hsum : γ + β = 1) {g : Fin K → ℝ} {i : Fin K} (hgi : g i ≠ 0) :
    honestFrac g (fun j ↦ (β / γ) * g j) i = γ := by
  rw [honestFrac_replicating hγ hβ g i, ite_eq_right_iff.mpr (fun h ↦ absurd h hgi), hsum,
    div_one]

theorem honestFrac_replicating_le_of_add_eq_one {K : ℕ} {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hsum : γ + β = 1) (g : Fin K → ℝ) (i : Fin K) :
    honestFrac g (fun j ↦ (β / γ) * g j) i ≤ γ := by
  simpa [hsum] using honestFrac_replicating_le hγ hβ g i

theorem gameAvgFrac_replicating_le {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 ≤ β) (f : HonestPolicy K γ) (T : ℕ) (i : Fin K) :
    gameAvgFrac f (replicatingAdvStrategy K hK hγ hβ) T i ≤ γ / (γ + β) := by
  rw [gameAvgFrac_apply, avgHonestFrac_apply]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Nat.cast_zero, div_zero]
    exact div_nonneg hγ.le (by linarith)
  · have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [div_le_iff₀ hTr]
    calc
      ∑ t ∈ Finset.range T,
          honestFrac (gameHonest f (replicatingAdvStrategy K hK hγ hβ) t)
            (gameAdv f (replicatingAdvStrategy K hK hγ hβ) t) i
        ≤ ∑ _t ∈ Finset.range T, (γ / (γ + β)) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [gameAdv_replicating hK hγ hβ f t]
          exact honestFrac_replicating_le hγ hβ _ i
      _ = (γ / (γ + β)) * (T : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Information-theoretic limit `eq:info_theoretic_1` at policy level: no honest policy `f`
can guarantee worst-shard time-averaged honest fraction exceeding `γ / (γ + β)`. -/
theorem eq_info_theoretic_1_policy {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β)
    (f : HonestPolicy K γ) {T : ℕ} (_hT : 0 < T) :
    policyWorstCaseValue hK β f T ≤ γ / (γ + β) := by
  let a := replicatingAdvStrategy K hK hγ hβ
  have hgame : gameWorstAvgFrac hK f a T ≤ γ / (γ + β) := by
    let i0 : Fin K := ⟨0, hK⟩
    rw [gameWorstAvgFrac_def]
    exact (worstAvgFrac_le hK (gameAvgFrac f a T) i0).trans
      (gameAvgFrac_replicating_le hK hγ hβ f T i0)
  exact (policyWorstCaseValue_le_game hK f a T).trans hgame

theorem eq_info_theoretic_1_policy_of_add_eq_one {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ)
    (hβ : 0 ≤ β) (hsum : γ + β = 1) (f : HonestPolicy K γ) {T : ℕ} (hT : 0 < T) :
    policyWorstCaseValue hK β f T ≤ γ := by
  simpa [hsum] using eq_info_theoretic_1_policy hK hγ hβ f hT

/-- Minimax information-theoretic upper bound `\eqref{eq:info_theoretic_1}`:
`ψ(T) ≤ γ / (γ + β)`. -/
theorem eq_info_theoretic_1_optValue {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β)
    {T : ℕ} (hT : 0 < T) :
    optValue K hK γ β T ≤ γ / (γ + β) :=
  (optValue_le_iff hK hγ.le T).mpr fun f ↦ eq_info_theoretic_1_policy hK hγ hβ f hT

theorem eq_info_theoretic_1_optValue_of_add_eq_one {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ)
    (hβ : 0 ≤ β) (hsum : γ + β = 1) {T : ℕ} (hT : 0 < T) :
    optValue K hK γ β T ≤ γ := by
  simpa [hsum] using eq_info_theoretic_1_optValue hK hγ hβ hT

/-! ### Static uniform strategy `O(1/K)` bound -/

/-- Adversarial strategy concentrating all adversarial power `β` on a single shard `i₀`. -/
def concentratedAdvStrategy (K : ℕ) (β : ℝ) (hβ : 0 ≤ β) (i₀ : Fin K) : AdvStrategy K β where
  choose _ _ _ i := if i = i₀ then β else 0
  valid _ _ _ := by
    rw [isAdvAlloc_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · split_ifs
      · exact hβ
      · exact le_rfl
    · simp

@[simp]
theorem concentratedAdvStrategy_choose (K : ℕ) (β : ℝ) (hβ : 0 ≤ β) (i₀ : Fin K)
    (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) (g : Fin K → ℝ) :
    (concentratedAdvStrategy K β hβ i₀).choose t hist g = fun i ↦ if i = i₀ then β else 0 := by
  unfold concentratedAdvStrategy; rfl

theorem staticUniform_concentrated_honestFrac_raw {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (i₀ : Fin K) (t : ℕ) :
    honestFrac
        (gameHonest (staticUniformPolicy K hK γ hγ) (concentratedAdvStrategy K β hβ i₀) t)
        (gameAdv (staticUniformPolicy K hK γ hγ) (concentratedAdvStrategy K β hβ i₀) t) i₀ =
      (γ / (K : ℝ)) / (γ / (K : ℝ) + β) := by
  rw [honestFrac_apply, gameAdv_eq, gameHonest_eq]
  simp only [staticUniformPolicy_choose, concentratedAdvStrategy_choose, uniformAlloc_apply,
    ↓reduceIte]

theorem staticUniform_concentrated_honestFrac {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (i₀ : Fin K) (t : ℕ) :
    honestFrac
        (gameHonest (staticUniformPolicy K hK γ hγ) (concentratedAdvStrategy K β hβ i₀) t)
        (gameAdv (staticUniformPolicy K hK γ hγ) (concentratedAdvStrategy K β hβ i₀) t) i₀ =
      γ / (γ + β * (K : ℝ)) := by
  rw [staticUniform_concentrated_honestFrac_raw hK hγ hβ i₀ t]
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp
  · have h1 : γ / (K : ℝ) + β ≠ 0 := by positivity
    have h2 : γ + β * (K : ℝ) ≠ 0 := by positivity
    field_simp [hKr, h1, h2]

theorem staticUniform_concentrated_gameAvgFrac {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (i₀ : Fin K) {T : ℕ} (hT : 0 < T) :
    gameAvgFrac (staticUniformPolicy K hK γ hγ) (concentratedAdvStrategy K β hβ i₀) T i₀ =
      γ / (γ + β * (K : ℝ)) := by
  rw [gameAvgFrac_apply, avgHonestFrac_apply]
  simp only [staticUniform_concentrated_honestFrac hK hγ hβ i₀, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  exact mul_div_cancel_left₀ _ hTr

/-- Static uniform self-allocation suffers `O(1/K)` throughput suppression against a
single-shard concentrated adversary (`dynamicSA.tex:56`). -/
theorem staticUniform_worstCase_le {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    {T : ℕ} (hT : 0 < T) :
    policyWorstCaseValue hK β (staticUniformPolicy K hK γ hγ) T ≤ γ / (γ + β * (K : ℝ)) := by
  let f := staticUniformPolicy K hK γ hγ
  let i0 : Fin K := ⟨0, hK⟩
  let a := concentratedAdvStrategy K β hβ i0
  refine (policyWorstCaseValue_le_game hK f a T).trans ?_
  rw [gameWorstAvgFrac_def]
  exact (worstAvgFrac_le hK (gameAvgFrac f a T) i0).trans
    (staticUniform_concentrated_gameAvgFrac hK hγ hβ i0 hT).le

theorem staticUniform_worstCase_le_div_mul {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 ≤ γ)
    (hβ : 0 < β) {T : ℕ} (hT : 0 < T) :
    policyWorstCaseValue hK β (staticUniformPolicy K hK γ hγ) T ≤ γ / (β * (K : ℝ)) := by
  refine (staticUniform_worstCase_le hK hγ hβ.le hT).trans ?_
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  exact div_le_div_of_nonneg_left hγ (mul_pos hβ hKr) (le_add_of_nonneg_left hγ)

/-! ### Sparse / finite-`N` (`N < K`) information-theoretic limits -/

/-- Policy placing strictly positive honest allocation on at most `N` shards in every round. -/
def IsSupportBoundedPolicy (K N : ℕ) (γ : ℝ) (f : HonestPolicy K γ) : Prop :=
  ∀ t hist, (Finset.univ.filter fun i ↦ 0 < f.choose t hist i).card ≤ N

@[simp]
theorem isSupportBoundedPolicy_iff {K N : ℕ} {γ : ℝ} {f : HonestPolicy K γ} :
    IsSupportBoundedPolicy K N γ f ↔
      ∀ t hist, (Finset.univ.filter fun i ↦ 0 < f.choose t hist i).card ≤ N :=
  Iff.rfl

theorem IsSupportBoundedPolicy.mono {K N₁ N₂ : ℕ} {γ : ℝ} {f : HonestPolicy K γ}
    (hN : N₁ ≤ N₂) (hf : IsSupportBoundedPolicy K N₁ γ f) :
    IsSupportBoundedPolicy K N₂ γ f :=
  fun t hist ↦ (hf t hist).trans hN

/-- Any shard allocation whose positive support is covered by `n` discrete node assignments
places positive mass on at most `n` shards. -/
theorem card_support_le_of_nodeAssign {K n : ℕ} {g : Fin K → ℝ}
    (assign : Fin n → Option (Fin K)) (hcov : ∀ i, 0 < g i → ∃ j, assign j = some i) :
    (Finset.univ.filter fun i ↦ 0 < g i).card ≤ n := by
  let S : Finset (Fin K) := Finset.univ.filter fun i ↦ 0 < g i
  have hsub : S.image some ⊆ Finset.univ.image assign := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    obtain ⟨j, hj⟩ := hcov i hi.2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  calc
    S.card = (S.image some).card :=
      (Finset.card_image_of_injective S (fun _ _ h ↦ Option.some.inj h)).symm
    _ ≤ (Finset.univ.image assign).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Finset.card_fin n

/-- Honest allocation induced by `n` discrete nodes each selecting a shard via `assign`. -/
noncomputable def discreteNodeAlloc {K n : ℕ} (γ : ℝ) (assign : Fin n → Fin K) :
    Fin K → ℝ :=
  fun i ↦ (γ / (n : ℝ)) * ((Finset.univ.filter fun j ↦ assign j = i).card : ℝ)

theorem discreteNodeAlloc_def {K n : ℕ} (γ : ℝ) (assign : Fin n → Fin K) :
    discreteNodeAlloc γ assign =
      fun i ↦ (γ / (n : ℝ)) * ((Finset.univ.filter fun j ↦ assign j = i).card : ℝ) := by
  unfold discreteNodeAlloc; rfl

@[simp]
theorem discreteNodeAlloc_apply {K n : ℕ} (γ : ℝ) (assign : Fin n → Fin K) (i : Fin K) :
    discreteNodeAlloc γ assign i =
      (γ / (n : ℝ)) * ((Finset.univ.filter fun j ↦ assign j = i).card : ℝ) := by
  unfold discreteNodeAlloc; rfl

theorem isHonestAlloc_discreteNodeAlloc {K n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ)
    (assign : Fin n → Fin K) :
    IsHonestAlloc K γ (discreteNodeAlloc γ assign) := by
  rw [isHonestAlloc_iff]
  refine ⟨fun i ↦ mul_nonneg (div_nonneg hγ (Nat.cast_nonneg n)) (Nat.cast_nonneg _), ?_⟩
  simp only [discreteNodeAlloc_apply, ← Finset.mul_sum]
  have hsum : ∑ i : Fin K, ((Finset.univ.filter fun j ↦ assign j = i).card : ℝ) = (n : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    simp
  rw [hsum, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem card_support_discreteNodeAlloc_le {K n : ℕ} (γ : ℝ) (assign : Fin n → Fin K) :
    (Finset.univ.filter fun i ↦ 0 < discreteNodeAlloc γ assign i).card ≤ n := by
  refine card_support_le_of_nodeAssign (some ∘ assign) fun i hi ↦ ?_
  by_contra hnone
  push Not at hnone
  have hemp : (Finset.univ.filter fun j ↦ assign j = i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hji
    exact hnone j (congrArg some hji)
  simp [discreteNodeAlloc_apply, hemp] at hi

private theorem finiteN_round_sum_le {K N : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ)
    (hβ : 0 ≤ β) (f : HonestPolicy K γ) (hf : IsSupportBoundedPolicy K N γ f) (t : ℕ) :
    ∑ i : Fin K,
        honestFrac (gameHonest f (replicatingAdvStrategy K hK hγ hβ) t)
          (gameAdv f (replicatingAdvStrategy K hK hγ hβ) t) i ≤
      (γ / (γ + β)) * (N : ℝ) := by
  let a := replicatingAdvStrategy K hK hγ hβ
  let S : Finset (Fin K) := Finset.univ.filter fun i ↦ 0 < gameHonest f a t i
  have hScard : S.card ≤ N := by
    simpa only [S, gameHonest_eq] using hf t (playPrefix f a t)
  have hsub :
      ∑ i : Fin K, honestFrac (gameHonest f a t) (gameAdv f a t) i =
        ∑ i ∈ S, honestFrac (gameHonest f a t) (gameAdv f a t) i := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_).symm
    have hle0 : gameHonest f a t i ≤ 0 := by
      simpa [S] using hiS
    have hzero : gameHonest f a t i = 0 :=
      le_antisymm hle0 ((gameHonest_valid f a t).nonneg i)
    exact honestFrac_zero_left hzero
  rw [hsub]
  calc
    ∑ i ∈ S, honestFrac (gameHonest f a t) (gameAdv f a t) i
      ≤ ∑ _i ∈ S, (γ / (γ + β)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [gameAdv_replicating hK hγ hβ f t]
        exact honestFrac_replicating_le hγ hβ _ i
    _ = (S.card : ℝ) * (γ / (γ + β)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (γ / (γ + β)) := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hScard)
          (div_nonneg hγ.le (by linarith))
    _ = (γ / (γ + β)) * (N : ℝ) := mul_comm _ _

/-- Total shard average bound `\eqref{eqn:finiteNSum}` under at most `N` active shards per
round against `replicatingAdvStrategy`. -/
theorem finiteN_sum_avgHonestFrac_le {K N : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ)
    (hβ : 0 ≤ β) (f : HonestPolicy K γ) (hf : IsSupportBoundedPolicy K N γ f)
    {T : ℕ} (hT : 0 < T) :
    ∑ i : Fin K, gameAvgFrac f (replicatingAdvStrategy K hK hγ hβ) T i ≤
      (γ / (γ + β)) * (N : ℝ) := by
  let a := replicatingAdvStrategy K hK hγ hβ
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum :
      ∑ i : Fin K, gameAvgFrac f a T i =
        (∑ t ∈ Finset.range T,
          ∑ i : Fin K, honestFrac (gameHonest f a t) (gameAdv f a t) i) / (T : ℝ) := by
    simp only [gameAvgFrac_apply, avgHonestFrac_apply, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hsum, div_le_iff₀ hTr]
  calc
    ∑ t ∈ Finset.range T, ∑ i : Fin K, honestFrac (gameHonest f a t) (gameAdv f a t) i
      ≤ ∑ _t ∈ Finset.range T, ((γ / (γ + β)) * (N : ℝ)) :=
        Finset.sum_le_sum fun t _ ↦ finiteN_round_sum_le hK hγ hβ f hf t
    _ = (γ / (γ + β)) * (N : ℝ) * (T : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem finiteN_sum_avgHonestFrac_le_of_add_eq_one {K N : ℕ} (hK : 0 < K) {γ β : ℝ}
    (hγ : 0 < γ) (hβ : 0 ≤ β) (hsum : γ + β = 1) (f : HonestPolicy K γ)
    (hf : IsSupportBoundedPolicy K N γ f) {T : ℕ} (hT : 0 < T) :
    ∑ i : Fin K, gameAvgFrac f (replicatingAdvStrategy K hK hγ hβ) T i ≤ γ * (N : ℝ) := by
  simpa [hsum] using finiteN_sum_avgHonestFrac_le hK hγ hβ f hf hT

/-- Finite-`N` information-theoretic limit `\eqref{eq:info_theoretic_2}`:
`ψ_{f}(T) ≤ (γ / (γ + β)) * N / K`. -/
theorem eq_info_theoretic_2 {K N : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β)
    (f : HonestPolicy K γ) (hf : IsSupportBoundedPolicy K N γ f) {T : ℕ} (hT : 0 < T) :
    policyWorstCaseValue hK β f T ≤ (γ / (γ + β)) * (N : ℝ) / (K : ℝ) := by
  let a := replicatingAdvStrategy K hK hγ hβ
  refine (policyWorstCaseValue_le_game hK f a T).trans ?_
  rw [gameWorstAvgFrac_def]
  refine (worstAvgFrac_le_avg hK (gameAvgFrac f a T)).trans ?_
  exact div_le_div_of_nonneg_right (finiteN_sum_avgHonestFrac_le hK hγ hβ f hf hT)
    (Nat.cast_nonneg K)

theorem eq_info_theoretic_2_of_add_eq_one {K N : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ)
    (hβ : 0 ≤ β) (hsum : γ + β = 1) (f : HonestPolicy K γ)
    (hf : IsSupportBoundedPolicy K N γ f) {T : ℕ} (hT : 0 < T) :
    policyWorstCaseValue hK β f T ≤ γ * (N : ℝ) / (K : ℝ) := by
  simpa [hsum] using eq_info_theoretic_2 hK hγ hβ f hf hT

/-- Discrete `n`-node variant (`n ≤ N`) of `\eqref{eq:info_theoretic_2}`. -/
theorem eq_info_theoretic_2_discrete {K n N : ℕ} (hK : 0 < K) (hn : n ≤ N) {γ β : ℝ}
    (hγ : 0 < γ) (hβ : 0 ≤ β) (f : HonestPolicy K γ)
    (hf : IsSupportBoundedPolicy K n γ f) {T : ℕ} (hT : 0 < T) :
    policyWorstCaseValue hK β f T ≤ (γ / (γ + β)) * (n : ℝ) / (K : ℝ) ∧
      (γ / (γ + β)) * (n : ℝ) / (K : ℝ) ≤ (γ / (γ + β)) * (N : ℝ) / (K : ℝ) := by
  refine ⟨eq_info_theoretic_2 hK hγ hβ f hf hT, ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg K)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (div_nonneg hγ.le (by linarith))

/-- Node-assignment formulation of the discrete `n`-node bound (`n ≤ N`). -/
theorem eq_info_theoretic_2_of_nodeAssign {K n N : ℕ} (hK : 0 < K) (hn : n ≤ N) {γ β : ℝ}
    (hγ : 0 < γ) (hβ : 0 ≤ β) (f : HonestPolicy K γ)
    (nodeAssign : (t : ℕ) → (Fin t → (Fin K → ℝ) × (Fin K → ℝ)) → Fin n → Option (Fin K))
    (hcov : ∀ t hist i, 0 < f.choose t hist i → ∃ j, nodeAssign t hist j = some i)
    {T : ℕ} (hT : 0 < T) :
    policyWorstCaseValue hK β f T ≤ (γ / (γ + β)) * (N : ℝ) / (K : ℝ) := by
  have hf_n : IsSupportBoundedPolicy K n γ f :=
    fun t hist ↦ card_support_le_of_nodeAssign (nodeAssign t hist) (hcov t hist)
  exact eq_info_theoretic_2 hK hγ hβ f (hf_n.mono hn) hT

/-! ### Asynchronous periodic rotation Jensen inequality -/

/-- For `0 ≤ c`, the map `x ↦ c / (c + x)` is convex on `[0, ∞)` (`systemView.tex:17`). -/
theorem convexOn_div_add_left {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici 0) (fun x ↦ c / (c + x)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hcx : 0 < c + x := by linarith
    have hcy : 0 < c + y := by linarith
    have hcm : 0 < c + (a * x + b * y) := by
      have : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
      linarith
    rw [← sub_nonneg]
    have h_eq :
        a * (c / (c + x)) + b * (c / (c + y)) - c / (c + (a * x + b * y)) =
          c * a * b * (x - y) ^ 2 / ((c + x) * (c + y) * (c + (a * x + b * y))) := by
      have hb_eq : b = 1 - a := by linarith
      field_simp [hcx.ne', hcy.ne', hcm.ne']
      rw [hb_eq]; ring
    rw [h_eq]
    exact div_nonneg (by positivity) (by positivity)

/-- Block-level Jensen inequality (`systemView.tex:19`): for `Δ > 0`, `g_const ≥ 0`, and
`b : Fin Δ → ℝ` nonnegative, replacing `b` by its block mean `b_bar` does not increase the
sum of per-round honest fractions. -/
theorem async_rotation_jensen {Δ : ℕ} (hΔ : 0 < Δ) {g_const : ℝ} (hg : 0 ≤ g_const)
    (b : Fin Δ → ℝ) (hb : ∀ t, 0 ≤ b t) :
    (Δ : ℝ) * (g_const / (g_const + (∑ t : Fin Δ, b t) / (Δ : ℝ))) ≤
      ∑ t : Fin Δ, g_const / (g_const + b t) := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  let w : Fin Δ → ℝ := fun _ ↦ 1 / (Δ : ℝ)
  have hw_nonneg : ∀ t ∈ (Finset.univ : Finset (Fin Δ)), 0 ≤ w t :=
    fun _ _ ↦ div_nonneg zero_le_one hΔr.le
  have hw_sum : ∑ t : Fin Δ, w t = 1 := by
    simp only [w, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hΔr.ne'
  have hj := (convexOn_div_add_left hg).map_sum_le hw_nonneg hw_sum
    (fun t _ ↦ (hb t : b t ∈ Set.Ici (0 : ℝ)))
  have harg : ∑ t : Fin Δ, w t • b t = (∑ t : Fin Δ, b t) / (Δ : ℝ) := by
    simp only [w, smul_eq_mul, one_div, inv_mul_eq_div, Finset.sum_div]
  have hrhs : ∑ t : Fin Δ, w t • (g_const / (g_const + b t)) =
      (∑ t : Fin Δ, g_const / (g_const + b t)) / (Δ : ℝ) := by
    simp only [w, smul_eq_mul, one_div, inv_mul_eq_div, Finset.sum_div]
  rw [harg, hrhs, le_div_iff₀ hΔr, mul_comm] at hj
  exact hj

/-- Block-averaged adversarial sequence over `Δ`-round epochs. -/
noncomputable def blockAvgAlloc (Δ : ℕ) {K : ℕ} (b : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  (∑ k : Fin Δ, b ((t / Δ) * Δ + k.1) i) / (Δ : ℝ)

theorem blockAvgAlloc_def (Δ : ℕ) {K : ℕ} (b : ℕ → Fin K → ℝ) (t : ℕ) :
    blockAvgAlloc Δ b t = fun i ↦ (∑ k : Fin Δ, b ((t / Δ) * Δ + k.1) i) / (Δ : ℝ) := by
  unfold blockAvgAlloc; rfl

@[simp]
theorem blockAvgAlloc_apply (Δ : ℕ) {K : ℕ} (b : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) :
    blockAvgAlloc Δ b t i = (∑ k : Fin Δ, b ((t / Δ) * Δ + k.1) i) / (Δ : ℝ) := by
  unfold blockAvgAlloc; rfl

theorem isAdvAlloc_blockAvgAlloc {Δ K : ℕ} (hΔ : 0 < Δ) {β : ℝ} (b : ℕ → Fin K → ℝ)
    (hb : ∀ t, IsAdvAlloc K β (b t)) (t : ℕ) :
    IsAdvAlloc K β (blockAvgAlloc Δ b t) := by
  rw [isAdvAlloc_iff]
  have hΔr : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  refine ⟨fun i ↦ div_nonneg (Finset.sum_nonneg fun k _ ↦ (hb _).nonneg i) hΔr.le, ?_⟩
  simp only [blockAvgAlloc_apply, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hsum : ∑ k : Fin Δ, ∑ i : Fin K, b ((t / Δ) * Δ + k.1) i = (Δ : ℝ) * β := by
    simp only [fun k : Fin Δ ↦ (hb ((t / Δ) * Δ + k.1)).sum_eq, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hΔr.ne']

/-- Adversarial strategy playing the `Δ`-block average of the realized adversarial sequence of
`(f, a)`. -/
noncomputable def blockAvgAdvStrategy (Δ : ℕ) (hΔ : 0 < Δ) {K : ℕ} {γ β : ℝ}
    (f : HonestPolicy K γ) (a : AdvStrategy K β) : AdvStrategy K β where
  choose t _ _ := blockAvgAlloc Δ (gameAdv f a) t
  valid t _ _ := isAdvAlloc_blockAvgAlloc hΔ (gameAdv f a) (gameAdv_valid f a) t

@[simp]
theorem blockAvgAdvStrategy_choose (Δ : ℕ) (hΔ : 0 < Δ) {K : ℕ} {γ β : ℝ}
    (f : HonestPolicy K γ) (a : AdvStrategy K β) (t : ℕ)
    (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) (g : Fin K → ℝ) :
    (blockAvgAdvStrategy Δ hΔ f a).choose t hist g = blockAvgAlloc Δ (gameAdv f a) t := by
  unfold blockAvgAdvStrategy; rfl

/-- An honest policy that updates only at multiples of `Δ` and stays constant across each
`Δ`-round block. -/
def IsBlockConstantPolicy (Δ : ℕ) {K : ℕ} {γ : ℝ} (f : HonestPolicy K γ) : Prop :=
  ∀ n (k : Fin Δ) (hist : Fin (n * Δ + k.1) → (Fin K → ℝ) × (Fin K → ℝ)),
    f.choose (n * Δ + k.1) hist =
      f.choose (n * Δ) fun j ↦ hist ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩

theorem isBlockConstantPolicy_iff (Δ : ℕ) {K : ℕ} {γ : ℝ} (f : HonestPolicy K γ) :
    IsBlockConstantPolicy Δ f ↔
      ∀ n (k : Fin Δ) (hist : Fin (n * Δ + k.1) → (Fin K → ℝ) × (Fin K → ℝ)),
        f.choose (n * Δ + k.1) hist =
          f.choose (n * Δ) fun j ↦ hist ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ :=
  Iff.rfl

theorem gameHonest_blockConstant {Δ K : ℕ} {γ β : ℝ} {f : HonestPolicy K γ}
    (hf : IsBlockConstantPolicy Δ f) (a : AdvStrategy K β) (n : ℕ) (k : Fin Δ) :
    gameHonest f a (n * Δ + k.1) = gameHonest f a (n * Δ) := by
  rw [gameHonest_eq, gameHonest_eq, hf n k (playPrefix f a (n * Δ + k.1))]
  congr 1; funext j; rw [playPrefix_eq_playGame, playPrefix_eq_playGame]

private theorem sum_range_mul_eq_sum_blocks (Δ m : ℕ) (F : ℕ → ℝ) :
    ∑ t ∈ Finset.range (m * Δ), F t = ∑ n ∈ Finset.range m, ∑ k : Fin Δ, F (n * Δ + k.1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih,
      Fin.sum_univ_eq_sum_range (fun x ↦ F (m * Δ + x))]

/-- Coordinatewise `Δ`-block Jensen lifting over `m` blocks (`T = m * Δ`). -/
theorem async_rotation_avgHonestFrac_ge {Δ K : ℕ} (hΔ : 0 < Δ) (g b : ℕ → Fin K → ℝ)
    (hg_nonneg : ∀ t i, 0 ≤ g t i) (hb_nonneg : ∀ t i, 0 ≤ b t i)
    (hg_const : ∀ n (k : Fin Δ), g (n * Δ + k.1) = g (n * Δ)) (m : ℕ) (i : Fin K) :
    avgHonestFrac g (blockAvgAlloc Δ b) (m * Δ) i ≤ avgHonestFrac g b (m * Δ) i := by
  rw [avgHonestFrac_apply, avgHonestFrac_apply]
  rcases Nat.eq_zero_or_pos m with rfl | _hm
  · simp
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [sum_range_mul_eq_sum_blocks, sum_range_mul_eq_sum_blocks]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hdiv : ∀ k : Fin Δ, (n * Δ + k.1) / Δ = n := fun k ↦ by
      rw [mul_comm n Δ, Nat.mul_add_div hΔ, Nat.div_eq_of_lt k.isLt, add_zero]
    have h_lhs :
        ∑ k : Fin Δ, honestFrac (g (n * Δ + k.1)) (blockAvgAlloc Δ b (n * Δ + k.1)) i =
          (Δ : ℝ) * (g (n * Δ) i /
            (g (n * Δ) i + (∑ j : Fin Δ, b (n * Δ + j.1) i) / (Δ : ℝ))) := by
      simp only [honestFrac_apply, blockAvgAlloc_apply, hdiv, hg_const n, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    have h_rhs :
        ∑ k : Fin Δ, honestFrac (g (n * Δ + k.1)) (b (n * Δ + k.1)) i =
          ∑ k : Fin Δ, g (n * Δ) i / (g (n * Δ) i + b (n * Δ + k.1) i) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [honestFrac_apply, hg_const n k]
    rw [h_lhs, h_rhs]
    exact async_rotation_jensen hΔ (hg_nonneg (n * Δ) i) (fun k ↦ b (n * Δ + k.1) i)
      fun k ↦ hb_nonneg (n * Δ + k.1) i

/-- A block-constant `HonestPolicy` achieves at least as high time-averaged honest fraction
against any `AdvStrategy` `a` as its realized trajectory achieves against the block-averaged
`AdvStrategy`. -/
theorem async_rotation_block_avg_ge {Δ K : ℕ} (hΔ : 0 < Δ) {γ β : ℝ}
    (f : HonestPolicy K γ) (hf : IsBlockConstantPolicy Δ f) (a : AdvStrategy K β)
    (m : ℕ) (i : Fin K) :
    avgHonestFrac (gameHonest f a) (gameAdv f (blockAvgAdvStrategy Δ hΔ f a)) (m * Δ) i ≤
      gameAvgFrac f a (m * Δ) i := by
  have hadv : gameAdv f (blockAvgAdvStrategy Δ hΔ f a) = blockAvgAlloc Δ (gameAdv f a) := by
    ext t j; rw [gameAdv_eq, blockAvgAdvStrategy_choose]
  rw [hadv, gameAvgFrac_apply]
  exact async_rotation_avgHonestFrac_ge hΔ (gameHonest f a) (gameAdv f a)
    (fun t j ↦ (gameHonest_valid f a t).nonneg j) (fun t j ↦ (gameAdv_valid f a t).nonneg j)
    (fun n k ↦ gameHonest_blockConstant hf a n k) m i

theorem async_rotation_worst_block_avg_ge {Δ K : ℕ} (hK : 0 < K) (hΔ : 0 < Δ) {γ β : ℝ}
    (f : HonestPolicy K γ) (hf : IsBlockConstantPolicy Δ f) (a : AdvStrategy K β) (m : ℕ) :
    worstAvgFrac K hK
        (avgHonestFrac (gameHonest f a) (gameAdv f (blockAvgAdvStrategy Δ hΔ f a)) (m * Δ)) ≤
      gameWorstAvgFrac hK f a (m * Δ) := by
  rw [gameWorstAvgFrac_def, le_worstAvgFrac_iff]
  intro i; exact (worstAvgFrac_le hK _ i).trans (async_rotation_block_avg_ge hΔ f hf a m i)

/-- When a block-constant `HonestPolicy` does not depend on past history, `gameAvgFrac` and
`gameWorstAvgFrac` against any `AdvStrategy` `a` are bounded below by playing against
`blockAvgAdvStrategy Δ hΔ f a`. -/
theorem async_rotation_policy_block_avg_ge {Δ K : ℕ} (hΔ : 0 < Δ) {γ β : ℝ}
    (f : HonestPolicy K γ) (hf : IsBlockConstantPolicy Δ f)
    (hind : ∀ t h₁ h₂, f.choose t h₁ = f.choose t h₂) (a : AdvStrategy K β)
    (m : ℕ) (i : Fin K) :
    gameAvgFrac f (blockAvgAdvStrategy Δ hΔ f a) (m * Δ) i ≤ gameAvgFrac f a (m * Δ) i := by
  have hhon : gameHonest f (blockAvgAdvStrategy Δ hΔ f a) = gameHonest f a := by
    ext t j; rw [gameHonest_eq, gameHonest_eq, hind t (playPrefix f _ t) (playPrefix f a t)]
  rw [gameAvgFrac_apply, hhon]
  exact async_rotation_block_avg_ge hΔ f hf a m i

theorem async_rotation_policy_worst_block_avg_ge {Δ K : ℕ} (hK : 0 < K) (hΔ : 0 < Δ) {γ β : ℝ}
    (f : HonestPolicy K γ) (hf : IsBlockConstantPolicy Δ f)
    (hind : ∀ t h₁ h₂, f.choose t h₁ = f.choose t h₂) (a : AdvStrategy K β) (m : ℕ) :
    gameWorstAvgFrac hK f (blockAvgAdvStrategy Δ hΔ f a) (m * Δ) ≤
      gameWorstAvgFrac hK f a (m * Δ) := by
  rw [gameWorstAvgFrac_def, gameWorstAvgFrac_def, le_worstAvgFrac_iff]
  intro i
  exact (worstAvgFrac_le hK _ i).trans (async_rotation_policy_block_avg_ge hΔ f hf hind a m i)

/-! ### Non-vacuity witness -/

/-- Joint non-vacuity witness exhibiting parameters `(K = 2, N = 1, γ = 1/2, β = 1/2, T = 4,
Δ = 2)` and policies `f, a` satisfying all information-theoretic limit and periodic-rotation
hypotheses simultaneously. -/
theorem infoLimits_nonempty :
    ∃ (K N T Δ : ℕ) (hK : 0 < K) (hΔ : 0 < Δ) (γ β : ℝ) (hγ_le : 0 ≤ γ)
      (f : HonestPolicy K γ) (a : AdvStrategy K β),
      N < K ∧ 0 < γ ∧ 0 < β ∧ γ + β = 1 ∧ 0 < T ∧
      IsSupportBoundedPolicy K N γ f ∧
      IsBlockConstantPolicy Δ f ∧
      (∀ t h₁ h₂, f.choose t h₁ = f.choose t h₂) ∧
      policyWorstCaseValue hK β f T ≤ (γ / (γ + β)) * (N : ℝ) / (K : ℝ) ∧
      ∑ i : Fin K, gameAvgFrac f a T i ≤ (γ / (γ + β)) * (N : ℝ) ∧
      gameWorstAvgFrac hK f (blockAvgAdvStrategy Δ hΔ f a) (2 * Δ) ≤
        gameWorstAvgFrac hK f a (2 * Δ) ∧
      policyWorstCaseValue hK β (staticUniformPolicy K hK γ hγ_le) T ≤
        γ / (γ + β * (K : ℝ)) := by
  have hK : (0 : ℕ) < 2 := by decide
  have hΔ : (0 : ℕ) < 2 := by decide
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hT : (0 : ℕ) < 4 := by decide
  let f : HonestPolicy 2 (1 / 2) :=
    { choose := fun _ _ i ↦ if i = 0 then (1 / 2 : ℝ) else 0
      valid := fun _ _ ↦ by
        rw [isHonestAlloc_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · split_ifs <;> norm_num
        · simp }
  let a := replicatingAdvStrategy 2 hK hγ hβ
  have hsupp : IsSupportBoundedPolicy 2 1 (1 / 2) f := by
    intro t hist
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ 0 < f.choose t hist i) = {0} := by
      ext i
      fin_cases i <;> simp [f]
    simp [hfilt]
  have hblock : IsBlockConstantPolicy 2 f := fun _ _ _ ↦ rfl
  have hind : ∀ t h₁ h₂, f.choose t h₁ = f.choose t h₂ := fun _ _ _ ↦ rfl
  refine ⟨2, 1, 4, 2, hK, hΔ, 1 / 2, 1 / 2, hγ.le, f, a, by decide, hγ, by norm_num,
    by norm_num, hT, hsupp, hblock, hind, ?_, ?_, ?_, ?_⟩
  · exact eq_info_theoretic_2 hK hγ hβ f hsupp hT
  · exact finiteN_sum_avgHonestFrac_le hK hγ hβ f hsupp hT
  · exact async_rotation_policy_worst_block_avg_ge hK hΔ f hblock hind a 2
  · exact staticUniform_worstCase_le hK hγ.le hβ hT

end Papers.arxiv_2005_09610
