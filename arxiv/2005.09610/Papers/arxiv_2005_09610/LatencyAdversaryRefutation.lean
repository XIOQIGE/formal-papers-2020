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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Refutation of the Latency-Bounded Adversary Bound

This module formalizes the periodic latency-bounded adversary from Section 4 (`dynamicSA.tex`)
and Appendix (`proofs.tex`) of `arXiv:2005.09610v1`, together with a standard-Lean-axioms
refutation of the claimed `O(log K / K)` upper bound and of the reversed algebraic inequality in
the paper's proof.

## Main declarations

- `Papers.arxiv_2005_09610.advTargetCount`: clamped target shard count
  `min K (max 1 ⌊K / (log K)^t⌋)`.
- `Papers.arxiv_2005_09610.latencyPeriod`: period length `max 1 ⌊log K / log log K⌋`.
- `Papers.arxiv_2005_09610.worstShardsAtRound`: deterministic `Finset (Fin K)` of size
  `min K m` selecting the lowest-scoring shards.
- `Papers.arxiv_2005_09610.uniformOnSubsetAlloc`: uniform adversarial allocation of budget `β`
  over a nonempty subset of shards.
- `Papers.arxiv_2005_09610.latencyBoundedAdvOf`,
  `Papers.arxiv_2005_09610.latencyBoundedAdv`,
  `Papers.arxiv_2005_09610.latencyBoundedAvgAdv`: valid `AdvStrategy K β` constructions.
- `Papers.arxiv_2005_09610.prop_advlatency_refuted`,
  `Papers.arxiv_2005_09610.prop_advlatency_refuted_any_subset_adv`,
  `Papers.arxiv_2005_09610.prop_advlatency_not_O_log_div_K`: refutations showing that static
  uniform honest allocation achieves `Θ(1 / log K)` (exceeding any `C * (log K / K)`) at
  round `t = 1 ≤ τ`.
- `Papers.arxiv_2005_09610.erratum_proofs_log_sq_ineq_lt`,
  `Papers.arxiv_2005_09610.erratum_proofs_log_sq_ineq_false`: refutation of the inequality
  `K / (2 * log K) ≤ K / (log K)^2` for `K > exp 2`.
- `Papers.arxiv_2005_09610.latencyAdversary_standing_nonempty`: joint non-vacuity witness under
  all standing and local game parameters.

## Source correspondence

- `dynamicSA.tex:271-277`, `prop:advlatency`: periodic subset-targeting adversary (`advTargetCount`,
  `latencyPeriod`, `worstShardsAtRound`, `latencyBoundedAdv`) and refutation of the `O(log K / K)`
  worst-shard bound (`prop_advlatency_refuted`, `prop_advlatency_not_O_log_div_K`).
- `proofs.tex:220-235`, `app:latencyboundedadversary`: refutation of the claimed inequality
  `K / (2 * log K) ≤ K / (log K)^2` for `K > e^2` (`erratum_proofs_log_sq_ineq_false`).

## Formalization notes

- `prop:advlatency` (`dynamicSA.tex:272-277`) is false as stated: at step `t = 1` of the first
  period, the adversary spreads budget `β` over `⌊K / log K⌋` shards, so the static uniform
  honest policy `γ_i = γ / K` guarantees worst-shard honest fraction at least
  `γ / (γ + 2 β log K) = Θ(1 / log K)`, which strictly exceeds `C * (log K / K)` for all
  sufficiently large `K`.
- `proofs.tex:230,232` incorrectly asserts `K / (2 log K) ≤ K / (log K)^2` for `K > e^2`; in
  fact `K / (log K)^2 < K / (2 log K)` whenever `K > e^2`.
-/

public section

namespace Papers.arxiv_2005_09610

open scoped BigOperators

/-! ### Target shard count and period length -/

/-- Number of worst-performing shards targeted by the periodic subset-targeting adversary at
within-period step `t`, obtained by clamping `⌊K / (log K)^t⌋` to `[1, K]`. -/
noncomputable def advTargetCount (K t : ℕ) : ℕ :=
  min K (max 1 (Nat.floor ((K : ℝ) / (Real.log (K : ℝ)) ^ t)))

theorem advTargetCount_def (K t : ℕ) :
    advTargetCount K t = min K (max 1 (Nat.floor ((K : ℝ) / (Real.log (K : ℝ)) ^ t))) := by
  unfold advTargetCount; rfl

theorem advTargetCount_le (K t : ℕ) : advTargetCount K t ≤ K := by
  rw [advTargetCount_def]
  exact min_le_left _ _

theorem one_le_advTargetCount {K : ℕ} (hK : 0 < K) (t : ℕ) : 1 ≤ advTargetCount K t := by
  rw [advTargetCount_def]
  exact le_min hK (le_max_left _ _)

theorem advTargetCount_pos {K : ℕ} (hK : 0 < K) (t : ℕ) : 0 < advTargetCount K t :=
  one_le_advTargetCount hK t

/-- Period length `max 1 ⌊log K / log log K⌋` of the cyclic subset-targeting adversary. -/
noncomputable def latencyPeriod (K : ℕ) : ℕ :=
  max 1 (Nat.floor (Real.log (K : ℝ) / Real.log (Real.log (K : ℝ))))

theorem latencyPeriod_def (K : ℕ) :
    latencyPeriod K = max 1 (Nat.floor (Real.log (K : ℝ) / Real.log (Real.log (K : ℝ)))) := by
  unfold latencyPeriod; rfl

theorem one_le_latencyPeriod (K : ℕ) : 1 ≤ latencyPeriod K := by
  rw [latencyPeriod_def]
  exact le_max_left _ _

theorem latencyPeriod_pos (K : ℕ) : 0 < latencyPeriod K :=
  one_le_latencyPeriod K

private theorem one_lt_log_of_three_le {K : ℕ} (hK : 3 ≤ K) : 1 < Real.log (K : ℝ) := by
  have hexp : Real.exp 1 < (K : ℝ) := by
    have h3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    exact Real.exp_one_lt_three.trans_le h3
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private theorem floor_div_log_ge_one {K : ℕ} (hK : 3 ≤ K) :
    1 ≤ Nat.floor ((K : ℝ) / Real.log (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (K : ℝ) := by linarith [one_lt_log_of_three_le hK]
  have hlog_lt : Real.log (K : ℝ) < (K : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hK_pos]
  refine Nat.le_floor ?_
  exact_mod_cast (one_le_div hlog_pos).mpr hlog_lt.le

private theorem floor_div_log_lt {K : ℕ} (hK : 3 ≤ K) :
    Nat.floor ((K : ℝ) / Real.log (K : ℝ)) < K := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have h1 : 1 < Real.log (K : ℝ) := one_lt_log_of_three_le hK
  have hnonneg : 0 ≤ (K : ℝ) / Real.log (K : ℝ) := by positivity
  rw [Nat.floor_lt hnonneg]
  exact div_lt_self hK_pos h1

theorem advTargetCount_one_eq {K : ℕ} (hK : 3 ≤ K) :
    advTargetCount K 1 = Nat.floor ((K : ℝ) / Real.log (K : ℝ)) := by
  rw [advTargetCount_def, pow_one, max_eq_right (floor_div_log_ge_one hK)]
  exact min_eq_right (floor_div_log_lt hK).le

theorem advTargetCount_one_lt {K : ℕ} (hK : 3 ≤ K) : advTargetCount K 1 < K := by
  rw [advTargetCount_one_eq hK]
  exact floor_div_log_lt hK

/-! ### Deterministic worst-performing shard selection -/

private def scoreOrder {K : ℕ} (score : Fin K → ℝ) (i j : Fin K) : Prop :=
  score i < score j ∨ (score i = score j ∧ i ≤ j)

private theorem scoreOrder_isTrans {K : ℕ} (score : Fin K → ℝ) :
    IsTrans (Fin K) (scoreOrder score) := by
  refine ⟨fun a b c hab hbc ↦ ?_⟩
  rcases hab with hab | ⟨hab_eq, hab_le⟩
  · rcases hbc with hbc | ⟨hbc_eq, _⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (by linarith)
  · rcases hbc with hbc | ⟨hbc_eq, hbc_le⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨hab_eq.trans hbc_eq, hab_le.trans hbc_le⟩

private theorem scoreOrder_antisymm {K : ℕ} (score : Fin K → ℝ) :
    Std.Antisymm (scoreOrder score) := by
  refine ⟨fun a b hab hba ↦ ?_⟩
  rcases hab with hab | ⟨_, hab_le⟩ <;> rcases hba with hba | ⟨_, hba_le⟩
  · exfalso; exact (hab.trans hba).false
  · exfalso; linarith
  · exfalso; linarith
  · exact le_antisymm hab_le hba_le

private theorem scoreOrder_total {K : ℕ} (score : Fin K → ℝ) :
    Std.Total (scoreOrder score) := by
  refine ⟨fun a b ↦ ?_⟩
  rcases lt_trichotomy (score a) (score b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total a b with hab | hba
    · exact Or.inl (Or.inr ⟨heq, hab⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
  · exact Or.inr (Or.inl hgt)

private noncomputable def sortedShards {K : ℕ} (score : Fin K → ℝ) : List (Fin K) :=
  let : DecidableRel (scoreOrder score) := Classical.decRel _
  let : IsTrans (Fin K) (scoreOrder score) := scoreOrder_isTrans score
  let : Std.Antisymm (scoreOrder score) := scoreOrder_antisymm score
  let : Std.Total (scoreOrder score) := scoreOrder_total score
  Finset.univ.sort (scoreOrder score)

private theorem sortedShards_nodup {K : ℕ} (score : Fin K → ℝ) :
    (sortedShards score).Nodup := by
  let : DecidableRel (scoreOrder score) := Classical.decRel _
  let : IsTrans (Fin K) (scoreOrder score) := scoreOrder_isTrans score
  let : Std.Antisymm (scoreOrder score) := scoreOrder_antisymm score
  let : Std.Total (scoreOrder score) := scoreOrder_total score
  exact Finset.sort_nodup Finset.univ (scoreOrder score)

private theorem mem_sortedShards {K : ℕ} (score : Fin K → ℝ) (i : Fin K) :
    i ∈ sortedShards score := by
  let : DecidableRel (scoreOrder score) := Classical.decRel _
  let : IsTrans (Fin K) (scoreOrder score) := scoreOrder_isTrans score
  let : Std.Antisymm (scoreOrder score) := scoreOrder_antisymm score
  let : Std.Total (scoreOrder score) := scoreOrder_total score
  change i ∈ Finset.univ.sort (scoreOrder score)
  rw [Finset.mem_sort]
  exact Finset.mem_univ i

private theorem sortedShards_length {K : ℕ} (score : Fin K → ℝ) :
    (sortedShards score).length = K := by
  let : DecidableRel (scoreOrder score) := Classical.decRel _
  let : IsTrans (Fin K) (scoreOrder score) := scoreOrder_isTrans score
  let : Std.Antisymm (scoreOrder score) := scoreOrder_antisymm score
  let : Std.Total (scoreOrder score) := scoreOrder_total score
  change (Finset.univ.sort (scoreOrder score)).length = K
  rw [Finset.length_sort, Finset.card_fin]

private theorem sortedShards_pairwise {K : ℕ} (score : Fin K → ℝ) :
    (sortedShards score).Pairwise (scoreOrder score) := by
  let : DecidableRel (scoreOrder score) := Classical.decRel _
  let : IsTrans (Fin K) (scoreOrder score) := scoreOrder_isTrans score
  let : Std.Antisymm (scoreOrder score) := scoreOrder_antisymm score
  let : Std.Total (scoreOrder score) := scoreOrder_total score
  exact Finset.pairwise_sort Finset.univ (scoreOrder score)

/-- Finset of the `min K m` worst-performing shards under `score`, breaking ties by index. -/
noncomputable def worstShardsAtRound (K : ℕ) (score : Fin K → ℝ) (m : ℕ) : Finset (Fin K) :=
  ((sortedShards score).take (min K m)).toFinset

theorem worstShardsAtRound_card (K : ℕ) (score : Fin K → ℝ) (m : ℕ) :
    (worstShardsAtRound K score m).card = min K m := by
  have hnodup : ((sortedShards score).take (min K m)).Nodup :=
    (sortedShards_nodup score).sublist (List.take_sublist _ _)
  change (((sortedShards score).take (min K m)).toFinset).card = min K m
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, sortedShards_length score]
  exact min_eq_left (min_le_left K m)

theorem worstShardsAtRound_le {K : ℕ} {score : Fin K → ℝ} {m : ℕ} {i j : Fin K}
    (hi : i ∈ worstShardsAtRound K score m) (hj : j ∉ worstShardsAtRound K score m) :
    score i ≤ score j := by
  change i ∈ ((sortedShards score).take (min K m)).toFinset at hi
  change j ∉ ((sortedShards score).take (min K m)).toFinset at hj
  rw [List.mem_toFinset] at hi hj
  have hj_mem : j ∈ sortedShards score := mem_sortedShards score j
  rw [← List.take_append_drop (min K m) (sortedShards score), List.mem_append] at hj_mem
  have hj_drop : j ∈ (sortedShards score).drop (min K m) := by
    rcases hj_mem with htake | hdrop
    · exact False.elim (hj htake)
    · exact hdrop
  have hpair := sortedShards_pairwise score
  rw [← List.take_append_drop (min K m) (sortedShards score), List.pairwise_append] at hpair
  have hrel := hpair.2.2 i hi j hj_drop
  rcases hrel with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

theorem worstShardsAtRound_nonempty {K : ℕ} (hK : 0 < K) (score : Fin K → ℝ) {m : ℕ}
    (hm : 0 < m) : (worstShardsAtRound K score m).Nonempty := by
  rw [← Finset.card_pos, worstShardsAtRound_card]
  exact lt_min hK hm

/-! ### Uniform subset allocations and the latency-bounded adversary -/

/-- Adversarial allocation distributing budget `β` uniformly across the shard subset `S`. -/
noncomputable def uniformOnSubsetAlloc (K : ℕ) (S : Finset (Fin K)) (β : ℝ) : Fin K → ℝ :=
  fun i ↦ if i ∈ S then β / (S.card : ℝ) else 0

theorem uniformOnSubsetAlloc_def (K : ℕ) (S : Finset (Fin K)) (β : ℝ) :
    uniformOnSubsetAlloc K S β = fun i ↦ if i ∈ S then β / (S.card : ℝ) else 0 := by
  unfold uniformOnSubsetAlloc; rfl

@[simp]
theorem uniformOnSubsetAlloc_apply (K : ℕ) (S : Finset (Fin K)) (β : ℝ) (i : Fin K) :
    uniformOnSubsetAlloc K S β i = if i ∈ S then β / (S.card : ℝ) else 0 := by
  unfold uniformOnSubsetAlloc; rfl

theorem uniformOnSubsetAlloc_le {K : ℕ} {S : Finset (Fin K)} {β : ℝ} (hβ : 0 ≤ β)
    (i : Fin K) : uniformOnSubsetAlloc K S β i ≤ β / (S.card : ℝ) := by
  rw [uniformOnSubsetAlloc_apply]
  split_ifs
  · exact le_rfl
  · positivity

theorem isAdvAlloc_uniformOnSubset {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty)
    {β : ℝ} (hβ : 0 ≤ β) : IsAdvAlloc K β (uniformOnSubsetAlloc K S β) := by
  rw [isAdvAlloc_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [uniformOnSubsetAlloc_apply]
    split_ifs <;> positivity
  · simp only [uniformOnSubsetAlloc_apply, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    exact mul_div_cancel₀ _ hcard

/-- Periodic subset-targeting adversary parameterized by an arbitrary round scoring rule
`scoreFn`, uniformly allocating budget `β` on `advTargetCount K ((r % τ) + 1)` shards. -/
noncomputable def latencyBoundedAdvOf (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ)
    (scoreFn : (r : ℕ) → (Fin r → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ) → Fin K → ℝ) :
    AdvStrategy K β where
  choose r hist g :=
    let step : Fin τ := ⟨r % τ, Nat.mod_lt r hτ⟩
    let m := advTargetCount K (step.1 + 1)
    let S := worstShardsAtRound K (scoreFn r hist g) m
    uniformOnSubsetAlloc K S β
  valid r hist g := by
    let step : Fin τ := ⟨r % τ, Nat.mod_lt r hτ⟩
    let m := advTargetCount K (step.1 + 1)
    let S := worstShardsAtRound K (scoreFn r hist g) m
    exact isAdvAlloc_uniformOnSubset
      (worstShardsAtRound_nonempty hK _ (advTargetCount_pos hK _)) hβ

@[simp]
theorem latencyBoundedAdvOf_choose (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ)
    (scoreFn : (r : ℕ) → (Fin r → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ) → Fin K → ℝ)
    (r : ℕ) (hist : Fin r → (Fin K → ℝ) × (Fin K → ℝ)) (g : Fin K → ℝ) :
    (latencyBoundedAdvOf K hK β hβ τ hτ scoreFn).choose r hist g =
      uniformOnSubsetAlloc K
        (worstShardsAtRound K (scoreFn r hist g) (advTargetCount K ((r % τ) + 1))) β := by
  unfold latencyBoundedAdvOf; rfl

theorem latencyBoundedAdvOf_valid (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ)
    (scoreFn : (r : ℕ) → (Fin r → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ) → Fin K → ℝ)
    (r : ℕ) (hist : Fin r → (Fin K → ℝ) × (Fin K → ℝ)) (g : Fin K → ℝ) :
    IsAdvAlloc K β ((latencyBoundedAdvOf K hK β hβ τ hτ scoreFn).choose r hist g) :=
  (latencyBoundedAdvOf K hK β hβ τ hτ scoreFn).valid r hist g

theorem latencyBoundedAdvOf_round_zero_le {K : ℕ} (hK : 0 < K) {β : ℝ} (hβ : 0 ≤ β)
    {τ : ℕ} (hτ : 0 < τ)
    (scoreFn : (r : ℕ) → (Fin r → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ) → Fin K → ℝ)
    (hist : Fin 0 → (Fin K → ℝ) × (Fin K → ℝ)) (g : Fin K → ℝ) (i : Fin K) :
    (latencyBoundedAdvOf K hK β hβ τ hτ scoreFn).choose 0 hist g i ≤
      β / (advTargetCount K 1 : ℝ) := by
  rw [latencyBoundedAdvOf_choose, Nat.zero_mod, zero_add]
  have hcard :
      (worstShardsAtRound K (scoreFn 0 hist g) (advTargetCount K 1)).card =
        advTargetCount K 1 := by
    rw [worstShardsAtRound_card, min_eq_right (advTargetCount_le K 1)]
  simpa [hcard] using
    uniformOnSubsetAlloc_le
      (S := worstShardsAtRound K (scoreFn 0 hist g) (advTargetCount K 1)) hβ i

/-- Latency-bounded periodic adversary scoring shards by the current honest allocation `g`. -/
noncomputable def latencyBoundedAdv (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ) : AdvStrategy K β :=
  latencyBoundedAdvOf K hK β hβ τ hτ (fun _ _ g ↦ g)

theorem latencyBoundedAdv_def (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ) :
    latencyBoundedAdv K hK β hβ τ hτ =
      latencyBoundedAdvOf K hK β hβ τ hτ (fun _ _ g ↦ g) := by
  unfold latencyBoundedAdv; rfl

@[simp]
theorem latencyBoundedAdv_choose (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ) (r : ℕ) (hist : Fin r → (Fin K → ℝ) × (Fin K → ℝ))
    (g : Fin K → ℝ) :
    (latencyBoundedAdv K hK β hβ τ hτ).choose r hist g =
      uniformOnSubsetAlloc K
        (worstShardsAtRound K g (advTargetCount K ((r % τ) + 1))) β := by
  rw [latencyBoundedAdv_def, latencyBoundedAdvOf_choose]

theorem latencyBoundedAdv_valid (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ) (r : ℕ) (hist : Fin r → (Fin K → ℝ) × (Fin K → ℝ))
    (g : Fin K → ℝ) :
    IsAdvAlloc K β ((latencyBoundedAdv K hK β hβ τ hτ).choose r hist g) :=
  (latencyBoundedAdv K hK β hβ τ hτ).valid r hist g

/-- Variant of the latency-bounded adversary scoring shards by their cumulative past
time-averaged honest fractions. -/
noncomputable def latencyBoundedAvgAdv (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ) : AdvStrategy K β :=
  latencyBoundedAdvOf K hK β hβ τ hτ
    (fun r hist _ ↦
      avgHonestFrac
        (fun k ↦ if hk : k < r then (hist ⟨k, hk⟩).1 else 0)
        (fun k ↦ if hk : k < r then (hist ⟨k, hk⟩).2 else 0) r)

theorem latencyBoundedAvgAdv_def (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ) :
    latencyBoundedAvgAdv K hK β hβ τ hτ =
      latencyBoundedAdvOf K hK β hβ τ hτ
        (fun r hist _ ↦
          avgHonestFrac
            (fun k ↦ if hk : k < r then (hist ⟨k, hk⟩).1 else 0)
            (fun k ↦ if hk : k < r then (hist ⟨k, hk⟩).2 else 0) r) := by
  unfold latencyBoundedAvgAdv; rfl

@[simp]
theorem latencyBoundedAvgAdv_choose (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ) (r : ℕ) (hist : Fin r → (Fin K → ℝ) × (Fin K → ℝ))
    (g : Fin K → ℝ) :
    (latencyBoundedAvgAdv K hK β hβ τ hτ).choose r hist g =
      uniformOnSubsetAlloc K
        (worstShardsAtRound K
          (avgHonestFrac
            (fun k ↦ if hk : k < r then (hist ⟨k, hk⟩).1 else 0)
            (fun k ↦ if hk : k < r then (hist ⟨k, hk⟩).2 else 0) r)
          (advTargetCount K ((r % τ) + 1))) β := by
  rw [latencyBoundedAvgAdv_def, latencyBoundedAdvOf_choose]

theorem latencyBoundedAvgAdv_valid (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (τ : ℕ) (hτ : 0 < τ) (r : ℕ) (hist : Fin r → (Fin K → ℝ) × (Fin K → ℝ))
    (g : Fin K → ℝ) :
    IsAdvAlloc K β ((latencyBoundedAvgAdv K hK β hβ τ hτ).choose r hist g) :=
  (latencyBoundedAvgAdv K hK β hβ τ hτ).valid r hist g

/-! ### Lower bound for static uniform play and asymptotic separation -/

private theorem log_lt_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < 2 * √x := by
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have hsq : (√x) ^ 2 = x := Real.sq_sqrt hx.le
  calc
    Real.log x = Real.log ((√x) ^ 2) := by rw [hsq]
    _ = 2 * Real.log (√x) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (√x - 1) := by linarith [Real.log_le_sub_one_of_pos hs]
    _ < 2 * √x := by linarith

private theorem two_lt_div_log_of_sixteen_le {K : ℕ} (hK : 16 ≤ K) :
    2 < (K : ℝ) / Real.log (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (K : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < K)
  have hsqrt_le : 4 ≤ √(K : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have hlog_lt : Real.log (K : ℝ) < (K : ℝ) / 2 := by
    have h1 : Real.log (K : ℝ) < 2 * √(K : ℝ) := log_lt_two_mul_sqrt hK_pos
    have h2 : 4 * √(K : ℝ) ≤ (K : ℝ) := by
      have hsq : (√(K : ℝ)) ^ 2 = (K : ℝ) := Real.sq_sqrt hK_pos.le
      nlinarith
    linarith
  exact (lt_div_iff₀ hlog_pos).mpr (by linarith)

private theorem div_two_log_le_floor {K : ℕ} (hK : 16 ≤ K) :
    (K : ℝ) / (2 * Real.log (K : ℝ)) ≤ (Nat.floor ((K : ℝ) / Real.log (K : ℝ)) : ℝ) := by
  have htwo : 2 < (K : ℝ) / Real.log (K : ℝ) := two_lt_div_log_of_sixteen_le hK
  have hlt : (K : ℝ) / Real.log (K : ℝ) <
      (Nat.floor ((K : ℝ) / Real.log (K : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiv : (K : ℝ) / (2 * Real.log (K : ℝ)) = ((K : ℝ) / Real.log (K : ℝ)) / 2 := by
    ring
  linarith

private theorem round_zero_honestFrac_ge {K : ℕ} (hK : 16 ≤ K) {γ β : ℝ}
    (hγ : 0 < γ) (hβ : 0 ≤ β) (a : AdvStrategy K β) {m : ℕ}
    (hm : Nat.floor ((K : ℝ) / Real.log (K : ℝ)) ≤ m)
    (ha : ∀ i : Fin K, a.choose 0 Fin.elim0 (uniformAlloc K γ) i ≤ β / (m : ℝ)) :
    let hK_pos : 0 < K := by omega
    let f := staticUniformPolicy K hK_pos γ hγ.le
    ∀ i : Fin K,
      γ / (γ + 2 * β * Real.log (K : ℝ)) ≤ honestFrac (gameHonest f a 0) (gameAdv f a 0) i := by
  intro hK_pos f i
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hfloor_ge : (K : ℝ) / (2 * Real.log (K : ℝ)) ≤ (m : ℝ) :=
    (div_two_log_le_floor hK).trans (by exact_mod_cast hm)
  have hdiv_pos : 0 < (K : ℝ) / (2 * Real.log (K : ℝ)) := by positivity
  have hb_le : gameAdv f a 0 i ≤ 2 * β * Real.log (K : ℝ) / (K : ℝ) := by
    rw [gameAdv_eq, playPrefix_zero, gameHonest_eq, playPrefix_zero]
    simp only [f, staticUniformPolicy_choose]
    calc
      a.choose 0 Fin.elim0 (uniformAlloc K γ) i ≤ β / (m : ℝ) := ha i
      _ ≤ β / ((K : ℝ) / (2 * Real.log (K : ℝ))) :=
        div_le_div_of_nonneg_left hβ hdiv_pos hfloor_ge
      _ = 2 * β * Real.log (K : ℝ) / (K : ℝ) := by
        have hK_ne : (K : ℝ) ≠ 0 := hKr.ne'
        have hlog_ne : Real.log (K : ℝ) ≠ 0 := hlog_pos.ne'
        field_simp [hK_ne, hlog_ne]
  have hg_eq : gameHonest f a 0 i = γ / (K : ℝ) := by
    rw [gameHonest_eq, playPrefix_zero]
    simp [f]
  have hb_nonneg : 0 ≤ gameAdv f a 0 i := (gameAdv_valid f a 0).nonneg i
  have hmono :
      (γ / (K : ℝ)) / (γ / (K : ℝ) + 2 * β * Real.log (K : ℝ) / (K : ℝ)) ≤
        honestFrac (gameHonest f a 0) (gameAdv f a 0) i := by
    rw [honestFrac_apply, hg_eq]
    exact honestFrac_antitone_right (by positivity) hb_nonneg hb_le
  have hsimp :
      (γ / (K : ℝ)) / (γ / (K : ℝ) + 2 * β * Real.log (K : ℝ) / (K : ℝ)) =
        γ / (γ + 2 * β * Real.log (K : ℝ)) := by
    have hK_ne : (K : ℝ) ≠ 0 := hKr.ne'
    field_simp [hK_ne]
  rwa [hsimp] at hmono

private theorem gameWorstAvgFrac_one_eq_inf {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (f : HonestPolicy K γ) (a : AdvStrategy K β) {c : ℝ}
    (hc : ∀ i : Fin K, c ≤ honestFrac (gameHonest f a 0) (gameAdv f a 0) i) :
    c ≤ gameWorstAvgFrac hK f a 1 := by
  rw [gameWorstAvgFrac_def, le_worstAvgFrac_iff]
  intro i
  rw [gameAvgFrac_apply, avgHonestFrac_apply]
  simpa using hc i

private theorem exists_large_cube_threshold {γ β C : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hC : 0 < C) (K₀ : ℕ) :
    ∃ K : ℕ, K₀ ≤ K ∧ 16 ≤ K ∧
      C * Real.log (K : ℝ) * (γ + 2 * β * Real.log (K : ℝ)) < γ * (K : ℝ) := by
  let n : ℕ := max 3 (max K₀ (Nat.floor ((3 * C * γ + 18 * C * β) / γ) + 1))
  have hn3 : 3 ≤ n := le_max_left _ _
  have hnK₀ : K₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_bound : Nat.floor ((3 * C * γ + 18 * C * β) / γ) + 1 ≤ n :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_lt : 3 * C * γ + 18 * C * β < γ * (n : ℝ) := by
    have hlt : (3 * C * γ + 18 * C * β) / γ < (n : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn_bound)
    linarith [(div_lt_iff₀ hγ).mp hlt]
  have h27 : 27 ≤ n ^ 3 := by
    have hpow := Nat.pow_le_pow_left hn3 3
    norm_num at hpow
    exact hpow
  refine ⟨n ^ 3, ?_, ?_, ?_⟩
  · exact hnK₀.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)
  · omega
  · have hK_cast : ((n ^ 3 : ℕ) : ℝ) = (n : ℝ) ^ 3 := by push_cast; rfl
    have hlog_eq : Real.log ((n ^ 3 : ℕ) : ℝ) = 3 * Real.log (n : ℝ) := by
      rw [hK_cast, Real.log_pow]
      norm_num
    have hlog_pos : 0 < Real.log ((n ^ 3 : ℕ) : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < n ^ 3)
    have hlog_lt : Real.log ((n ^ 3 : ℕ) : ℝ) < 3 * (n : ℝ) := by
      rw [hlog_eq]
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hden_pos : 0 < γ + 2 * β * (3 * (n : ℝ)) := by positivity
    have hnsq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    calc
      C * Real.log ((n ^ 3 : ℕ) : ℝ) * (γ + 2 * β * Real.log ((n ^ 3 : ℕ) : ℝ))
          ≤ C * Real.log ((n ^ 3 : ℕ) : ℝ) * (γ + 2 * β * (3 * (n : ℝ))) := by
        gcongr
      _ < C * (3 * (n : ℝ)) * (γ + 2 * β * (3 * (n : ℝ))) := by
        gcongr
      _ = 3 * C * γ * (n : ℝ) + 18 * C * β * (n : ℝ) ^ 2 := by ring
      _ ≤ (3 * C * γ + 18 * C * β) * (n : ℝ) ^ 2 := by
        have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have h3Cγ : 0 ≤ 3 * C * γ := by positivity
        nlinarith
      _ < (γ * (n : ℝ)) * (n : ℝ) ^ 2 := by
        exact mul_lt_mul_of_pos_right hn_lt hnsq_pos
      _ = γ * ((n ^ 3 : ℕ) : ℝ) := by
        rw [hK_cast]
        ring

private theorem threshold_lt_honestFrac_bound {K : ℕ} (hK : 16 ≤ K) {γ β C : ℝ}
    (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hdom : C * Real.log (K : ℝ) * (γ + 2 * β * Real.log (K : ℝ)) < γ * (K : ℝ)) :
    C * (Real.log (K : ℝ) / (K : ℝ)) < γ / (γ + 2 * β * Real.log (K : ℝ)) := by
  have hKr : (0 : ℝ) < (K : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hden_pos : 0 < γ + 2 * β * Real.log (K : ℝ) := by positivity
  rw [mul_div_assoc', div_lt_div_iff₀ hKr hden_pos]
  exact hdom

/-! ### Case-2 refutation theorems -/

/-- Generalized refutation of the `O(log K / K)` worst-shard bound: for any positive budgets
`γ, β` with `γ + β = 1`, any constant `C > 0`, and any threshold `K₀`, there exists `K ≥ K₀` such
that for *every* adversarial strategy allocating at most `β / m` per shard at round `0` (with
`m ≥ ⌊K / log K⌋`, under any subset-selection or tie-breaking rule), the static uniform honest
policy yields a worst-shard honest fraction strictly larger than `C * (log K / K)` at step `1`.
-/
theorem prop_advlatency_refuted_any_subset_adv {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (_hsum : γ + β = 1) {C : ℝ} (hC : 0 < C) (K₀ : ℕ) :
    ∃ (K : ℕ) (hK : 0 < K),
      K₀ ≤ K ∧
      1 ≤ latencyPeriod K ∧
      ∀ (a : AdvStrategy K β) (m : ℕ),
        Nat.floor ((K : ℝ) / Real.log (K : ℝ)) ≤ m →
        (∀ i : Fin K, a.choose 0 Fin.elim0 (uniformAlloc K γ) i ≤ β / (m : ℝ)) →
        let f := staticUniformPolicy K hK γ hγ.le
        C * (Real.log (K : ℝ) / (K : ℝ)) < gameWorstAvgFrac hK f a 1 ∧
        ∀ i : Fin K,
          C * (Real.log (K : ℝ) / (K : ℝ)) <
            honestFrac (gameHonest f a 0) (gameAdv f a 0) i := by
  obtain ⟨K, hK₀, hK16, hdom⟩ := exists_large_cube_threshold hγ hβ.le hC K₀
  have hK : 0 < K := by omega
  refine ⟨K, hK, hK₀, one_le_latencyPeriod K, fun a m hm ha ↦ ?_⟩
  have hbound :
      C * (Real.log (K : ℝ) / (K : ℝ)) < γ / (γ + 2 * β * Real.log (K : ℝ)) :=
    threshold_lt_honestFrac_bound hK16 hγ hβ.le hdom
  have hfrac := round_zero_honestFrac_ge hK16 hγ hβ.le a hm ha
  have hinst :
      ∀ i : Fin K,
        C * (Real.log (K : ℝ) / (K : ℝ)) <
          honestFrac (gameHonest (staticUniformPolicy K hK γ hγ.le) a 0)
            (gameAdv (staticUniformPolicy K hK γ hγ.le) a 0) i :=
    fun i ↦ hbound.trans_le (hfrac i)
  refine ⟨?_, hinst⟩
  exact hbound.trans_le (gameWorstAvgFrac_one_eq_inf hK _ a hfrac)

/-- Parameterized refutation of the `O(log K / K)` worst-shard bound for every scoring rule
`scoreFn` instantiating the periodic latency-bounded adversary. -/
theorem prop_advlatency_refuted_scoreFn {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hsum : γ + β = 1) {C : ℝ} (hC : 0 < C) (K₀ : ℕ) :
    ∃ (K : ℕ) (hK : 0 < K),
      K₀ ≤ K ∧
      1 ≤ latencyPeriod K ∧
      ∀ scoreFn :
          (r : ℕ) → (Fin r → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ) → Fin K → ℝ,
        let τ := latencyPeriod K
        let f := staticUniformPolicy K hK γ hγ.le
        let a := latencyBoundedAdvOf K hK β hβ.le τ (latencyPeriod_pos K) scoreFn
        C * (Real.log (K : ℝ) / (K : ℝ)) < gameWorstAvgFrac hK f a 1 ∧
        ∀ i : Fin K,
          C * (Real.log (K : ℝ) / (K : ℝ)) <
            honestFrac (gameHonest f a 0) (gameAdv f a 0) i := by
  obtain ⟨K, hK, hmax, hτ_one, hall⟩ :=
    prop_advlatency_refuted_any_subset_adv hγ hβ hsum hC (max K₀ 16)
  have hK₀ : K₀ ≤ K := (le_max_left K₀ 16).trans hmax
  have hK3 : 3 ≤ K := by
    have h16 : 16 ≤ K := (le_max_right K₀ 16).trans hmax
    omega
  refine ⟨K, hK, hK₀, hτ_one, fun scoreFn ↦ ?_⟩
  let τ := latencyPeriod K
  let a := latencyBoundedAdvOf K hK β hβ.le τ (latencyPeriod_pos K) scoreFn
  have hm : Nat.floor ((K : ℝ) / Real.log (K : ℝ)) ≤ advTargetCount K 1 :=
    (advTargetCount_one_eq hK3).ge
  have ha : ∀ i : Fin K, a.choose 0 Fin.elim0 (uniformAlloc K γ) i ≤
      β / (advTargetCount K 1 : ℝ) :=
    fun i ↦ latencyBoundedAdvOf_round_zero_le hK hβ.le (latencyPeriod_pos K)
      scoreFn Fin.elim0 (uniformAlloc K γ) i
  exact hall a (advTargetCount K 1) hm ha

/-- Refutation of the claimed `O(log K / K)` worst-shard bound: for all standing budgets
`0 < γ, β` with `γ + β = 1`, any `C > 0`, and any `K₀`, there exists `K ≥ K₀` with
`1 ≤ τ = latencyPeriod K` such that against the periodic latency-bounded adversary
`latencyBoundedAdv`, the static uniform honest policy achieves both time-averaged and
instantaneous first-round worst-shard honest fraction strictly exceeding `C * (log K / K)`. -/
theorem prop_advlatency_refuted {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hsum : γ + β = 1)
    {C : ℝ} (hC : 0 < C) (K₀ : ℕ) :
    ∃ (K : ℕ) (hK : 0 < K),
      K₀ ≤ K ∧
      1 ≤ latencyPeriod K ∧
      let τ := latencyPeriod K
      let f := staticUniformPolicy K hK γ hγ.le
      let a := latencyBoundedAdv K hK β hβ.le τ (latencyPeriod_pos K)
      C * (Real.log (K : ℝ) / (K : ℝ)) < gameWorstAvgFrac hK f a 1 ∧
      ∀ i : Fin K,
        C * (Real.log (K : ℝ) / (K : ℝ)) < honestFrac (gameHonest f a 0) (gameAdv f a 0) i := by
  obtain ⟨K, hK, hK₀, hτ_one, hscore⟩ :=
    prop_advlatency_refuted_scoreFn hγ hβ hsum hC K₀
  refine ⟨K, hK, hK₀, hτ_one, ?_⟩
  simpa [latencyBoundedAdv_def] using hscore (fun _ _ g ↦ g)

/-- Refutation of the claimed `O(log K / K)` worst-shard bound for the cumulative-average
variant `latencyBoundedAvgAdv` of the periodic latency-bounded adversary. -/
theorem prop_advlatency_refuted_avg_adv {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hsum : γ + β = 1) {C : ℝ} (hC : 0 < C) (K₀ : ℕ) :
    ∃ (K : ℕ) (hK : 0 < K),
      K₀ ≤ K ∧
      1 ≤ latencyPeriod K ∧
      let τ := latencyPeriod K
      let f := staticUniformPolicy K hK γ hγ.le
      let a := latencyBoundedAvgAdv K hK β hβ.le τ (latencyPeriod_pos K)
      C * (Real.log (K : ℝ) / (K : ℝ)) < gameWorstAvgFrac hK f a 1 ∧
      ∀ i : Fin K,
        C * (Real.log (K : ℝ) / (K : ℝ)) < honestFrac (gameHonest f a 0) (gameAdv f a 0) i := by
  obtain ⟨K, hK, hK₀, hτ_one, hscore⟩ :=
    prop_advlatency_refuted_scoreFn hγ hβ hsum hC K₀
  refine ⟨K, hK, hK₀, hτ_one, ?_⟩
  simpa [latencyBoundedAvgAdv_def] using
    hscore (fun r hist _ ↦
      avgHonestFrac
        (fun k ↦ if hk : k < r then (hist ⟨k, hk⟩).1 else 0)
        (fun k ↦ if hk : k < r then (hist ⟨k, hk⟩).2 else 0) r)

/-- Explicit negation of the universal `O(log K / K)` worst-shard bound over all honest policies
and all steps `1 ≤ t ≤ τ`. -/
theorem prop_advlatency_not_O_log_div_K {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hsum : γ + β = 1) :
    ¬ ∃ (C : ℝ) (K₀ : ℕ), 0 < C ∧
      ∀ (K : ℕ) (hK : 0 < K), K₀ ≤ K →
        let τ := latencyPeriod K
        let a := latencyBoundedAdv K hK β hβ.le τ (latencyPeriod_pos K)
        ∀ (f : HonestPolicy K γ) (t : ℕ), 1 ≤ t → t ≤ τ →
          gameWorstAvgFrac hK f a t ≤ C * (Real.log (K : ℝ) / (K : ℝ)) := by
  rintro ⟨C, K₀, hC, hbound⟩
  obtain ⟨K, hK, hK₀, hτ_one, hgt, _⟩ := prop_advlatency_refuted hγ hβ hsum hC K₀
  have hle := hbound K hK hK₀ (staticUniformPolicy K hK γ hγ.le) 1 le_rfl hτ_one
  linarith

/-! ### Refutation of the reversed logarithmic-square inequality -/

/-- For every `K > exp 2`, `K / (log K)^2` is strictly smaller than `K / (2 * log K)`. -/
theorem erratum_proofs_log_sq_ineq_lt {K : ℝ} (hK : Real.exp 2 < K) :
    K / (Real.log K) ^ 2 < K / (2 * Real.log K) := by
  have hK_pos : 0 < K := (Real.exp_pos 2).trans hK
  have h2_lt : 2 < Real.log K := by
    have hlog := Real.log_lt_log (Real.exp_pos 2) hK
    rwa [Real.log_exp] at hlog
  have hden_lt : 2 * Real.log K < (Real.log K) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left hK_pos (by positivity) hden_lt

/-- Refutation of the reversed inequality `K / (2 * log K) ≤ K / (log K)^2` for `K > exp 2`.
-/
theorem erratum_proofs_log_sq_ineq_false {K : ℝ} (hK : Real.exp 2 < K) :
    ¬ (K / (2 * Real.log K) ≤ K / (Real.log K) ^ 2) :=
  not_le_of_gt (erratum_proofs_log_sq_ineq_lt hK)

/-! ### Standing-hypothesis non-vacuity witness -/

/-- Joint non-vacuity witness for the standing game hypotheses and the latency-bounded
adversary at `(K = 16, γ = 1/2, β = 1/2, τ = 2)`. -/
theorem latencyAdversary_standing_nonempty :
    ∃ (K τ : ℕ) (hK : 0 < K) (hτ : 0 < τ) (γ β : ℝ)
      (hγ : 0 ≤ γ) (hβ : 0 ≤ β),
      0 < γ ∧ 0 < β ∧ γ + β = 1 ∧ 1 ≤ τ ∧
      0 < advTargetCount K 1 ∧ advTargetCount K 1 < K ∧
      let f := staticUniformPolicy K hK γ hγ
      let a := latencyBoundedAdv K hK β hβ τ hτ
      0 ≤ gameWorstAvgFrac hK f a 1 ∧ gameWorstAvgFrac hK f a 1 ≤ 1 := by
  have hK : (0 : ℕ) < 16 := by decide
  have hτ : (0 : ℕ) < 2 := by decide
  have hγ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨16, 2, hK, hτ, 1 / 2, 1 / 2, hγ, hβ,
    by norm_num, by norm_num, by norm_num, by decide,
    advTargetCount_pos hK 1, advTargetCount_one_lt (by decide : 3 ≤ 16), ?_⟩
  exact ⟨gameWorstAvgFrac_nonneg hK _ _ 1, gameWorstAvgFrac_le_one hK _ _ 1⟩

end Papers.arxiv_2005_09610
