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

public import Papers.arxiv_2012_06961.KnownDistribution

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Batched IGD Partition Helpers and Causal Policy Construction (Section 6.5)

Formalizes batch partition helpers (`batchFinset`, `numBatches`) and the batched Informative
Gradient Descent transition, state, causality, measurability, and `CausalPolicy` construction
(`bigdPolicy`) for Algorithm 4 (`B-IGD(γ, K, α)`).

## Main declarations

* Batch partition helpers: `batchFinset`, `numBatches`, `card_batchFinset_le`,
  `div_lt_numBatches`, `sum_batchFinset_eq_univ`, `sum_card_batchFinset_sq_le`.
* Algorithm 4 (`B-IGD(γ, K, α)`): `bigdPrice`, `bigdVirtualAction`, `bigdRemCap`, `bigdAction`,
  `bigdPolicyWithSel`, `bigdPolicy`, `bigdPolicy_act`.

## Source correspondence

Supports Section 6.5 (Algorithm `\ref{alg:BatchSOA}`, `\eqref{batch003}`) of
`arXiv:2012.06961`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Batch Partition Helpers -/

/-- The 0-indexed `l`-th batch of periods `{t : Fin T | t.1 / K = l}` of size at most `K`. -/
def batchFinset (T K l : ℕ) : Finset (Fin T) :=
  Finset.univ.filter (fun t : Fin T ↦ t.1 / K = l)

lemma batchFinset_def (T K l : ℕ) :
    batchFinset T K l = Finset.univ.filter (fun t : Fin T ↦ t.1 / K = l) := by rfl

@[simp]
lemma mem_batchFinset_iff {T K l : ℕ} {t : Fin T} :
    t ∈ batchFinset T K l ↔ t.1 / K = l := by
  simp [batchFinset_def]

/-- Number of batches `⌈T / K⌉ = (T + K - 1) / K` covering `Fin T` for `K ≥ 1`. -/
def numBatches (T K : ℕ) : ℕ :=
  (T + K - 1) / K

lemma numBatches_def (T K : ℕ) : numBatches T K = (T + K - 1) / K := by rfl

/-- Each batch has cardinality at most `K` whenever `1 ≤ K`. -/
theorem card_batchFinset_le (T : ℕ) {K : ℕ} (hK : 1 ≤ K) (l : ℕ) :
    (batchFinset T K l).card ≤ K := by
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  calc (batchFinset T K l).card
      ≤ (Finset.range K).card := by
        refine Finset.card_le_card_of_injOn (fun t : Fin T ↦ t.1 % K) ?_ ?_
        · intro t _
          exact Finset.mem_range.mpr (Nat.mod_lt t.1 hK_pos)
        · intro t₁ ht₁ t₂ ht₂ hmod
          have h1 : t₁.1 / K = l := mem_batchFinset_iff.mp ht₁
          have h2 : t₂.1 / K = l := mem_batchFinset_iff.mp ht₂
          dsimp only at hmod
          ext
          rw [← Nat.div_add_mod t₁.1 K, ← Nat.div_add_mod t₂.1 K, h1, h2, hmod]
    _ = K := Finset.card_range K

/-- For `1 ≤ K`, every period `t : Fin T` falls in a batch index `< numBatches T K`. -/
lemma div_lt_numBatches {T K : ℕ} (hK : 1 ≤ K) (t : Fin T) :
    t.1 / K < numBatches T K := by
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  rw [numBatches_def, Nat.lt_div_iff_mul_lt hK_pos]
  have hle : (t.1 / K) * K ≤ t.1 := Nat.div_mul_le_self t.1 K
  have ht : t.1 + 1 ≤ T := t.2
  omega

/-- Summing over all batches `0, ..., numBatches T K - 1` partitions
`Finset.univ : Finset (Fin T)`. -/
theorem sum_batchFinset_eq_univ {α : Type*} [AddCommMonoid α] {T K : ℕ} (hK : 1 ≤ K)
    (u : Fin T → α) :
    ∑ l ∈ Finset.range (numBatches T K), ∑ t ∈ batchFinset T K l, u t = ∑ t : Fin T, u t := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (numBatches T K) : Set ℕ) (batchFinset T K) := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    exact hne ((mem_batchFinset_iff.mp ht₁).symm.trans (mem_batchFinset_iff.mp ht₂))
  have huniv : (Finset.range (numBatches T K)).biUnion (batchFinset T K) = Finset.univ := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_batchFinset_iff, Finset.mem_univ, iff_true]
    exact ⟨t.1 / K, div_lt_numBatches hK t, rfl⟩
  rw [← Finset.sum_biUnion hdisj, huniv]

/-- Sum of squared batch sizes is bounded by `T * K` for all `T` and `K ≥ 1` (without requiring
`K ∣ T`). -/
theorem sum_card_batchFinset_sq_le {T K : ℕ} (hK : 1 ≤ K) :
    ∑ l ∈ Finset.range (numBatches T K), ((batchFinset T K l).card : ℝ) ^ 2 ≤
      (T : ℝ) * (K : ℝ) := by
  have hsum_card : ∑ l ∈ Finset.range (numBatches T K), ((batchFinset T K l).card : ℝ) =
      (T : ℝ) := by
    have h := sum_batchFinset_eq_univ (T := T) hK (fun _ : Fin T ↦ (1 : ℝ))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] using h
  calc ∑ l ∈ Finset.range (numBatches T K), ((batchFinset T K l).card : ℝ) ^ 2
      ≤ ∑ l ∈ Finset.range (numBatches T K), ((batchFinset T K l).card : ℝ) * (K : ℝ) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_batchFinset_le T hK l)
          (Nat.cast_nonneg _)
    _ = (∑ l ∈ Finset.range (numBatches T K), ((batchFinset T K l).card : ℝ)) * (K : ℝ) := by
        rw [← Finset.sum_mul]
    _ = (T : ℝ) * (K : ℝ) := by rw [hsum_card]

/-! ### 2. Algorithm 4 (`B-IGD(γ, K, α)`): State, Policy, Causality, and Measurability -/

/-- Dual price `p_l` maintained by `B-IGD(γ, K, α)` (Algorithm 4) during 0-indexed batch `l`
(updated only once every `K` periods via `\eqref{batch003}`). -/
noncomputable def bigdPrice {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (K : ℕ) (α : ℝ) :
    ℕ → (Fin T → Θ) → Fin m → ℝ
  | 0, _ => 0
  | l + 1, H => fun i ↦
      max (bigdPrice g γ xSel K α l H i +
        α * ∑ t ∈ batchFinset T K l,
          (g (xSel (bigdPrice g γ xSel K α l H) (H t)) (H t) i - γ t i)) 0

/-- Virtual action `x̃_t = xSel p_{t / K} θ_t` selected by `B-IGD(γ, K, α)` at period `t`. -/
noncomputable def bigdVirtualAction {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (K : ℕ) (α : ℝ)
    (H : Fin T → Θ) (t : Fin T) : Fin k → ℝ :=
  xSel (bigdPrice g γ xSel K α (t.1 / K) H) (H t)

lemma bigdVirtualAction_def {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (K : ℕ) (α : ℝ)
    (H : Fin T → Θ) (t : Fin T) :
    bigdVirtualAction g γ xSel K α H t = xSel (bigdPrice g γ xSel K α (t.1 / K) H) (H t) := by
  rfl

/-- Remaining resource capacity `c_n` maintained by `B-IGD(γ, K, α)` before period `n`. -/
noncomputable def bigdRemCap {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (K : ℕ) (α : ℝ) :
    ℕ → (Fin T → Θ) → Fin m → ℝ
  | 0, _ => c
  | n + 1, H =>
    if hn : n < T then
      let cr := bigdRemCap g c γ xSel K α n H
      let xT := bigdVirtualAction g γ xSel K α H ⟨n, hn⟩
      let xA := by classical exact if ∀ i : Fin m, g xT (H ⟨n, hn⟩) i ≤ cr i then xT else 0
      fun i ↦ cr i - g xA (H ⟨n, hn⟩) i
    else
      bigdRemCap g c γ xSel K α n H

/-- Executed feasible action `x_t` of `B-IGD(γ, K, α)` at period `t`. -/
noncomputable def bigdAction {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (K : ℕ) (α : ℝ)
    (H : Fin T → Θ) (t : Fin T) : Fin k → ℝ := by
  classical
  exact if ∀ i : Fin m, g (bigdVirtualAction g γ xSel K α H t) (H t) i ≤
      bigdRemCap g c γ xSel K α t.1 H i then
    bigdVirtualAction g γ xSel K α H t
  else 0

lemma bigdAction_def {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (K : ℕ) (α : ℝ)
    (H : Fin T → Θ) (t : Fin T) :
    bigdAction g c γ xSel K α H t =
      if ∀ i : Fin m, g (bigdVirtualAction g γ xSel K α H t) (H t) i ≤
          bigdRemCap g c γ xSel K α t.1 H i then
        bigdVirtualAction g γ xSel K α H t
      else 0 := by rfl

section BIGDBasic

variable {k m T : ℕ} {Θ : Type*}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {c : Fin m → ℝ}
  {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} {K : ℕ} {α : ℝ}

@[simp]
lemma bigdPrice_zero (H : Fin T → Θ) : bigdPrice g γ xSel K α 0 H = 0 := by rfl

lemma bigdPrice_succ (l : ℕ) (H : Fin T → Θ) (i : Fin m) :
    bigdPrice g γ xSel K α (l + 1) H i =
      max (bigdPrice g γ xSel K α l H i +
        α * ∑ t ∈ batchFinset T K l,
          (g (bigdVirtualAction g γ xSel K α H t) (H t) i - γ t i)) 0 := by
  change max (bigdPrice g γ xSel K α l H i +
    α * ∑ t ∈ batchFinset T K l,
      (g (xSel (bigdPrice g γ xSel K α l H) (H t)) (H t) i - γ t i)) 0 = _
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [bigdVirtualAction_def, mem_batchFinset_iff.mp ht]

@[simp]
lemma bigdRemCap_zero (H : Fin T → Θ) : bigdRemCap g c γ xSel K α 0 H = c := by rfl

lemma bigdRemCap_succ_lt {n : ℕ} (hn : n < T) (H : Fin T → Θ) (i : Fin m) :
    bigdRemCap g c γ xSel K α (n + 1) H i =
      bigdRemCap g c γ xSel K α n H i -
        g (bigdAction g c γ xSel K α H ⟨n, hn⟩) (H ⟨n, hn⟩) i := by
  classical
  simp only [bigdRemCap, hn, ↓reduceDIte, bigdAction]

lemma bigdRemCap_succ_ge {n : ℕ} (hn : ¬ n < T) (H : Fin T → Θ) :
    bigdRemCap g c γ xSel K α (n + 1) H = bigdRemCap g c γ xSel K α n H := by
  simp only [bigdRemCap, hn, ↓reduceDIte]

lemma bigdVirtualAction_mem_X {X : Set (Fin k → ℝ)} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (H : Fin T → Θ) (t : Fin T) :
    bigdVirtualAction g γ xSel K α H t ∈ X :=
  hxSel_mem (bigdPrice g γ xSel K α (t.1 / K) H) (H t)

/-- Every coordinate of `bigdPrice` is nonnegative at every batch index `l`. -/
theorem bigdPrice_nonneg (l : ℕ) (H : Fin T → Θ) (i : Fin m) :
    0 ≤ bigdPrice g γ xSel K α l H i := by
  cases l with
  | zero => simp
  | succ l => rw [bigdPrice_succ]; exact le_max_right _ _

/-- Remaining capacity of `B-IGD` stays nonnegative whenever `c ≥ 0` and `g 0 = 0`. -/
theorem bigdRemCap_nonneg (hc : ∀ i, 0 ≤ c i) (hg0 : ∀ θ i, g 0 θ i = 0)
    (n : ℕ) (H : Fin T → Θ) (i : Fin m) :
    0 ≤ bigdRemCap g c γ xSel K α n H i := by
  classical
  induction n with
  | zero => exact hc i
  | succ n ih =>
    by_cases hn : n < T
    · rw [bigdRemCap_succ_lt hn]
      dsimp only [bigdAction]
      split_ifs with hcap
      · linarith [hcap i]
      · rw [hg0]; linarith
    · rw [bigdRemCap_succ_ge hn]; exact ih

/-- Remaining capacity before period `n ≤ T` equals `c` minus cumulative executed consumption
strictly before `n`. -/
theorem bigdRemCap_eq_sub_sum {n : ℕ} (hn : n ≤ T) (H : Fin T → Θ) (i : Fin m) :
    bigdRemCap g c γ xSel K α n H i =
      c i - ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < n),
        g (bigdAction g c γ xSel K α H t) (H t) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_lt : n < T := Nat.lt_of_succ_le hn
    rw [bigdRemCap_succ_lt hn_lt, ih hn_lt.le]
    have hfilt : Finset.univ.filter (fun t : Fin T ↦ t.1 < n + 1) =
        insert ⟨n, hn_lt⟩ (Finset.univ.filter (fun t : Fin T ↦ t.1 < n)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨n, hn_lt⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T ↦ t.1 < n) := by simp
    rw [hfilt, Finset.sum_insert hnotmem]
    ring

/-- The batched dual price `p_l` depends only on observations `H s` with `s.1 < l * K`. -/
theorem bigdPrice_depends_only_on_past (hK : 1 ≤ K) (l : ℕ) {H₁ H₂ : Fin T → Θ}
    (hH : ∀ s : Fin T, s.1 < l * K → H₁ s = H₂ s) :
    bigdPrice g γ xSel K α l H₁ = bigdPrice g γ xSel K α l H₂ := by
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  induction l with
  | zero => rfl
  | succ l ih =>
    have ih' : bigdPrice g γ xSel K α l H₁ = bigdPrice g γ xSel K α l H₂ :=
      ih fun s hs ↦ hH s (lt_of_lt_of_le hs (Nat.mul_le_mul_right K (Nat.le_succ l)))
    ext i
    simp only [bigdPrice, ih']
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hdiv : t.1 / K = l := mem_batchFinset_iff.mp ht
    have hlt : t.1 < (l + 1) * K := by
      have hd := Nat.div_add_mod t.1 K
      have hm := Nat.mod_lt t.1 hK_pos
      rw [hdiv] at hd
      nlinarith
    rw [hH t hlt]

/-- Updating coordinate `t` of `H` leaves `bigdPrice ... (t.1 / K) H` unchanged. -/
theorem bigdPrice_update_self (hK : 1 ≤ K) (t : Fin T) (H : Fin T → Θ) (θ : Θ) :
    bigdPrice g γ xSel K α (t.1 / K) (Function.update H t θ) =
      bigdPrice g γ xSel K α (t.1 / K) H := by
  classical
  refine bigdPrice_depends_only_on_past hK (t.1 / K) fun s hs ↦ ?_
  have hlt : s.1 < t.1 := lt_of_lt_of_le hs (Nat.div_mul_le_self t.1 K)
  exact Function.update_of_ne (Fin.ne_of_lt hlt) θ H

/-- `bigdRemCap ... n H` depends only on strictly past observations `H s` (`s.1 < n`). -/
theorem bigdRemCap_depends_only_on_past (hK : 1 ≤ K) (n : ℕ) {H₁ H₂ : Fin T → Θ}
    (hH : ∀ s : Fin T, s.1 < n → H₁ s = H₂ s) :
    bigdRemCap g c γ xSel K α n H₁ = bigdRemCap g c γ xSel K α n H₂ := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' : bigdRemCap g c γ xSel K α n H₁ = bigdRemCap g c γ xSel K α n H₂ :=
      ih fun s hs ↦ hH s (Nat.lt_succ_of_lt hs)
    by_cases hn : n < T
    · have hp : bigdPrice g γ xSel K α (n / K) H₁ = bigdPrice g γ xSel K α (n / K) H₂ :=
        bigdPrice_depends_only_on_past hK (n / K) fun s hs ↦
          hH s (lt_of_lt_of_le hs ((Nat.div_mul_le_self n K).trans (Nat.le_succ n)))
      have htn : H₁ ⟨n, hn⟩ = H₂ ⟨n, hn⟩ := hH ⟨n, hn⟩ (Nat.lt_succ_self n)
      ext i
      rw [bigdRemCap_succ_lt hn, bigdRemCap_succ_lt hn, ih']
      simp only [bigdAction, bigdVirtualAction, hp, ih', htn]
      by_cases hcond : ∀ j : Fin m,
          g (xSel (bigdPrice g γ xSel K α (n / K) H₂) (H₂ ⟨n, hn⟩)) (H₂ ⟨n, hn⟩) j ≤
            bigdRemCap g c γ xSel K α n H₂ j <;>
        simp only [hcond]
    · rw [bigdRemCap_succ_ge hn, bigdRemCap_succ_ge hn, ih']

/-- Executed `B-IGD` actions are strictly causal (depend only on `H s` for `s ≤ t`). -/
theorem bigdAction_causal (hK : 1 ≤ K) (t : Fin T) {H₁ H₂ : Fin T → Θ}
    (hH : ∀ s : Fin T, s ≤ t → H₁ s = H₂ s) :
    bigdAction g c γ xSel K α H₁ t = bigdAction g c γ xSel K α H₂ t := by
  classical
  have hp : bigdPrice g γ xSel K α (t.1 / K) H₁ = bigdPrice g γ xSel K α (t.1 / K) H₂ :=
    bigdPrice_depends_only_on_past hK (t.1 / K) fun s hs ↦
      have hlt : s.1 < t.1 := lt_of_lt_of_le hs (Nat.div_mul_le_self t.1 K)
      hH s (le_of_lt hlt)
  have hcr : bigdRemCap g c γ xSel K α t.1 H₁ = bigdRemCap g c γ xSel K α t.1 H₂ :=
    bigdRemCap_depends_only_on_past hK t.1 fun s hs ↦ hH s (le_of_lt hs)
  have ht : H₁ t = H₂ t := hH t le_rfl
  simp only [bigdAction, bigdVirtualAction, hp, hcr, ht]
  by_cases hcond : ∀ j : Fin m,
      g (xSel (bigdPrice g γ xSel K α (t.1 / K) H₂) (H₂ t)) (H₂ t) j ≤
        bigdRemCap g c γ xSel K α t.1 H₂ j <;>
    simp only [hcond]

end BIGDBasic

section BIGDPolicyBuild

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

omit [MeasurableSpace Θ] [BorelSpace Θ] in
theorem bigdAction_mem_X (h : AssumptionOne X f g q) {γ : Fin T → Fin m → ℝ}
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (K : ℕ) (α : ℝ) (H : Fin T → Θ) (t : Fin T) :
    bigdAction g c γ xSel K α H t ∈ X := by
  classical
  dsimp only [bigdAction]
  split_ifs
  · exact bigdVirtualAction_mem_X hxSel_mem H t
  · exact h.zero_mem_X

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- Every realized `B-IGD` trajectory is offline feasible whenever `c ≥ 0`. -/
theorem bigdAction_offlineFeasible (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (K : ℕ) (α : ℝ) (H : Fin T → Θ) :
    offlineFeasible X g c H (bigdAction g c γ xSel K α H) := by
  refine offlineFeasible_iff.mpr ⟨fun t ↦ bigdAction_mem_X h hxSel_mem K α H t, fun i ↦ ?_⟩
  have hrem := bigdRemCap_eq_sub_sum (g := g) (c := c) (γ := γ) (xSel := xSel) (K := K) (α := α)
    le_rfl H i
  have hnn := bigdRemCap_nonneg (g := g) (γ := γ) (xSel := xSel) (K := K) (α := α)
    hc h.g_zero T H i
  have hall : Finset.univ.filter (fun t : Fin T ↦ t.1 < T) = Finset.univ := by ext t; simp
  rw [hall] at hrem
  linarith

/-- Measurability of `bigdPrice g γ xSel K α l`. -/
theorem measurable_bigdPrice (h : AssumptionOne X f g q) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (K : ℕ) (α : ℝ) (l : ℕ) :
    Measurable (bigdPrice g γ xSel K α l) := by
  have := h.secondCountableTopology
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    refine Measurable.of_eval fun i ↦ ?_
    have hsum : Measurable (fun H : Fin T → Θ ↦ ∑ t ∈ batchFinset T K l,
        (g (xSel (bigdPrice g γ xSel K α l H) (H t)) (H t) i - γ t i)) := by
      refine Finset.measurable_sum (batchFinset T K l) fun t _ ↦ ?_
      have hx_m : Measurable (fun H : Fin T → Θ ↦ xSel (bigdPrice g γ xSel K α l H) (H t)) :=
        hxSel_meas.comp (ih.prodMk (measurable_pi_apply t))
      have hg_m : Measurable (fun H : Fin T → Θ ↦
          g (xSel (bigdPrice g γ xSel K α l H) (H t)) (H t) i) :=
        measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
          (hx_m.prodMk (measurable_pi_apply t)) fun H ↦ ⟨hxSel_mem _ _, mem_univ _⟩
      exact hg_m.sub measurable_const
    exact (((measurable_pi_apply i).comp ih).add (measurable_const.mul hsum)).max measurable_const

/-- Measurability of `H ↦ bigdVirtualAction g γ xSel K α H t`. -/
theorem measurable_bigdVirtualAction (h : AssumptionOne X f g q) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (K : ℕ) (α : ℝ) (t : Fin T) :
    Measurable (fun H ↦ bigdVirtualAction g γ xSel K α H t) :=
  hxSel_meas.comp
    ((measurable_bigdPrice h γ hxSel_meas hxSel_mem K α (t.1 / K)).prodMk (measurable_pi_apply t))

/-- Measurability of `bigdRemCap g c γ xSel K α n`. -/
theorem measurable_bigdRemCap (h : AssumptionOne X f g q) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (K : ℕ) (α : ℝ) (n : ℕ) :
    Measurable (bigdRemCap g c γ xSel K α n) := by
  classical
  have := h.secondCountableTopology
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases hn : n < T
    · have hxT := measurable_bigdVirtualAction h γ hxSel_meas hxSel_mem K α ⟨n, hn⟩
      have hθ : Measurable (fun H : Fin T → Θ ↦ H ⟨n, hn⟩) :=
        measurable_pi_apply (⟨n, hn⟩ : Fin T)
      have hgT : ∀ i : Fin m, Measurable (fun H : Fin T → Θ ↦
          g (bigdVirtualAction g γ xSel K α H ⟨n, hn⟩) (H ⟨n, hn⟩) i) := fun i ↦
        measurable_comp_continuousOn_closed (h.continuousOn_g_prod i) (hxT.prodMk hθ)
          fun H ↦ ⟨bigdVirtualAction_mem_X hxSel_mem H ⟨n, hn⟩, mem_univ _⟩
      have hset : MeasurableSet {H : Fin T → Θ | ∀ i : Fin m,
          g (bigdVirtualAction g γ xSel K α H ⟨n, hn⟩) (H ⟨n, hn⟩) i ≤
            bigdRemCap g c γ xSel K α n H i} := by
        have heq : {H : Fin T → Θ | ∀ i : Fin m,
            g (bigdVirtualAction g γ xSel K α H ⟨n, hn⟩) (H ⟨n, hn⟩) i ≤
              bigdRemCap g c γ xSel K α n H i} =
            ⋂ i : Fin m, {H : Fin T → Θ |
              g (bigdVirtualAction g γ xSel K α H ⟨n, hn⟩) (H ⟨n, hn⟩) i ≤
                bigdRemCap g c γ xSel K α n H i} := by ext H; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_le (hgT i) ((measurable_pi_apply i).comp ih)
      have hxA_m : Measurable (fun H ↦ bigdAction g c γ xSel K α H ⟨n, hn⟩) :=
        Measurable.ite hset hxT measurable_const
      have hfun : bigdRemCap g c γ xSel K α (n + 1) = fun H i ↦
          bigdRemCap g c γ xSel K α n H i -
            g (bigdAction g c γ xSel K α H ⟨n, hn⟩) (H ⟨n, hn⟩) i := by
        ext H i; exact bigdRemCap_succ_lt hn H i
      rw [hfun]
      refine Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp ih).sub ?_
      exact measurable_comp_continuousOn_closed (h.continuousOn_g_prod i) (hxA_m.prodMk hθ)
        fun H ↦ ⟨bigdAction_mem_X h hxSel_mem K α H ⟨n, hn⟩, mem_univ _⟩
    · have hfun : bigdRemCap g c γ xSel K α (n + 1) = bigdRemCap g c γ xSel K α n := by
        funext H; exact bigdRemCap_succ_ge hn H
      rw [hfun]; exact ih

/-- Measurability of `H ↦ bigdAction g c γ xSel K α H t`. -/
theorem measurable_bigdAction (h : AssumptionOne X f g q) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (K : ℕ) (α : ℝ) (t : Fin T) :
    Measurable (fun H ↦ bigdAction g c γ xSel K α H t) := by
  classical
  have := h.secondCountableTopology
  have hxT := measurable_bigdVirtualAction h γ hxSel_meas hxSel_mem K α t
  have hcr := measurable_bigdRemCap h c γ hxSel_meas hxSel_mem K α t.1
  have hθ : Measurable (fun H : Fin T → Θ ↦ H t) := measurable_pi_apply t
  have hgT : ∀ i : Fin m, Measurable (fun H : Fin T → Θ ↦
      g (bigdVirtualAction g γ xSel K α H t) (H t) i) := fun i ↦
    measurable_comp_continuousOn_closed (h.continuousOn_g_prod i) (hxT.prodMk hθ)
      fun H ↦ ⟨bigdVirtualAction_mem_X hxSel_mem H t, mem_univ _⟩
  have hset : MeasurableSet {H : Fin T → Θ | ∀ i : Fin m,
      g (bigdVirtualAction g γ xSel K α H t) (H t) i ≤ bigdRemCap g c γ xSel K α t.1 H i} := by
    have heq : {H : Fin T → Θ | ∀ i : Fin m,
        g (bigdVirtualAction g γ xSel K α H t) (H t) i ≤ bigdRemCap g c γ xSel K α t.1 H i} =
        ⋂ i : Fin m, {H : Fin T → Θ |
          g (bigdVirtualAction g γ xSel K α H t) (H t) i ≤ bigdRemCap g c γ xSel K α t.1 H i} := by
      ext H; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hgT i) ((measurable_pi_apply i).comp hcr)
  exact Measurable.ite hset hxT measurable_const

/-- Causal online policy `B-IGD(γ, K, α)` built from any measurable Lagrangian maximizer
selector. -/
noncomputable def bigdPolicyWithSel (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (K : ℕ) (hK : 1 ≤ K) (α : ℝ) : CausalPolicy X g c (T := T) where
  act := bigdAction g c γ xSel K α
  measurable_act := fun t ↦ measurable_bigdAction h c γ hxSel_meas hxSel_mem K α t
  causal := fun t _ _ hH ↦ bigdAction_causal hK t hH
  feasible := fun H ↦ bigdAction_offlineFeasible h hc hxSel_mem K α H

lemma bigdPolicyWithSel_act (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (K : ℕ) (hK : 1 ≤ K) (α : ℝ) :
    (bigdPolicyWithSel h hc γ xSel hxSel_meas hxSel_mem K hK α).act =
      bigdAction g c γ xSel K α := by rfl

/-- Canonical `B-IGD(γ, K, α)` causal policy (Algorithm 4, `alg:BatchSOA`) using
`canonicalArgmaxSel h`. -/
noncomputable def bigdPolicy (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (γ : Fin T → Fin m → ℝ) (K : ℕ) (hK : 1 ≤ K) (α : ℝ) : CausalPolicy X g c (T := T) :=
  bigdPolicyWithSel h hc γ (canonicalArgmaxSel h) (measurable_canonicalArgmaxSel h)
    (canonicalArgmaxSel_mem_X h) K hK α

lemma bigdPolicy_act (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) (γ : Fin T → Fin m → ℝ)
    (K : ℕ) (hK : 1 ≤ K) (α : ℝ) :
    (bigdPolicy h hc γ K hK α).act = bigdAction g c γ (canonicalArgmaxSel h) K α := by rfl

end BIGDPolicyBuild

end Papers.arxiv_2012_06961
