module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Pandey, "The mean and variance in
   coupons required to complete a collection", arXiv:2003.04720 (v1),
   https://arxiv.org/abs/2003.04720v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04720.Model
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# State-Indexed Recurrence Proof for the Coupon Collector's Problem

This module formalizes the state-indexed recurrence approach to the mean and variance of the
uniform coupon collector's time $N$ on the canonical sequence space `ℕ → Fin n` under
`couponLaw (uniformSimplex n)`.

Starting from a subset $A \subseteq \mathrm{Fin}\,n$ of already-collected coupons, `remainingFrom A`
measures the remaining number of draws required to complete the collection, and
`remainingTime m = remainingFrom (initialSubset n m)` represents $T_m$ (the remaining draws when
$m$ coupons have already been collected). Using shift independence and permutation symmetry of
`couponLaw (uniformSimplex n)`, we establish the distributional recurrence, first- and
second-moment recurrences, telescoping formulas for $E(T_m)$ and $E(T_0^2)$, the variance
formula $V(T_0) = n^2 H_{n,2} - n H_n$, and the sign counterexample for $T_{m+1} - T_m$.

## Main declarations

* `Papers.arxiv_2003_04720.remainingFrom`, `Papers.arxiv_2003_04720.initialSubset`,
  `Papers.arxiv_2003_04720.remainingTime`:
  state-indexed remaining collection times $T_m$, with boundary values
  `remainingTime_zero` ($T_0 = N$) and `remainingTime_self` ($T_n = 0$).
* `Papers.arxiv_2003_04720.remainingFrom_step`:
  pathwise one-step shift recurrence on any proper subset $A \neq \mathrm{Fin}\,n$.
* `Papers.arxiv_2003_04720.couponLaw_map_head_tail`,
  `Papers.arxiv_2003_04720.couponLaw_map_shift`,
  `Papers.arxiv_2003_04720.indepFun_head_shift_couponLaw`,
  `Papers.arxiv_2003_04720.identDistrib_remainingFrom_of_card_eq`:
  shift independence/invariance of `couponLaw p` and permutation symmetry of
  `couponLaw (uniformSimplex n)`.
* `Papers.arxiv_2003_04720.couponLaw_remainingTime_eq_succ`,
  `Papers.arxiv_2003_04720.identDistrib_remainingTime_step`:
  distributional recurrence for `remainingTime m`.
* `Papers.arxiv_2003_04720.memLp_remainingFrom_two`,
  `Papers.arxiv_2003_04720.integral_remainingTime_step`,
  `Papers.arxiv_2003_04720.integral_remainingTime_sub`,
  `Papers.arxiv_2003_04720.integral_sq_remainingTime_step`,
  `Papers.arxiv_2003_04720.integral_sq_remainingTime_sub`:
  `L²` integrability and first- and second-moment recurrences for $m < n$.
* `Papers.arxiv_2003_04720.integral_remainingTime_sub_eq`,
  `Papers.arxiv_2003_04720.integral_remainingTime_zero`,
  `Papers.arxiv_2003_04720.integral_sq_remainingTime_zero`,
  `Papers.arxiv_2003_04720.variance_remainingTime_zero_recurrence`,
  `Papers.arxiv_2003_04720.variance_remainingTime_zero_eq`:
  telescoped mean $E(T_0) = n H_n$, second moment, and variance $V(T_0) = n^2 H_{n,2} - n H_n$.
* `Papers.arxiv_2003_04720.remainingTime_reversed_diff_ne`:
  Section 3 sign erratum counterexample showing $E[T_1 - T_0] = -1 \neq 1$ at $n = 2, m = 0$.

## Source correspondence

* `coupon_collectors.tex`, Section 3 (, lines
  165–256):
  * Boundary identities $N = T_0$ and $T_n = 0$: `remainingTime_zero`, `remainingTime_self`.
  * Distributional recurrence (, lines 182–185):
    `identDistrib_remainingTime_step`, `couponLaw_remainingTime_eq_succ`.
  * Proof 2 of Theorem `\ref{thm:p1}` (lines 187–206): `integral_remainingTime_step`,
    `integral_remainingTime_sub`, `integral_remainingTime_sub_eq`, `integral_remainingTime_zero`.
  * Proof 2 of Theorem `\ref{thm:p3}` (lines 208–255): `integral_sq_remainingTime_step`,
    `integral_sq_remainingTime_sub`, `integral_sq_remainingTime_zero`,
    `variance_remainingTime_zero_recurrence`, `variance_remainingTime_zero_eq`.

## Formalization Notes

* In `coupon_collectors.tex` (Section 3, line 174), the incremental
  waiting time $N_m$ is written with reversed sign as $N_m = T_{m+1} - T_m$. Because $T_m$
  counts remaining coupons from state $m$, we have $T_{m+1} \le T_m$ (`remainingTime_succ_le`)
  and $E(T_m) - E(T_{m+1}) = \frac{n}{n-m} > 0$, so $N_m = T_m - T_{m+1}$. At $n = 2, m = 0$,
  `remainingTime_reversed_diff_ne` proves $E[T_1 - T_0] = -1 \neq 1$.
-/

@[expose] public section

open Convexity Finset Harmonic MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2003_04720

/-! ### State-Indexed Remaining Collection Times -/

/-- The 1-indexed number of additional coupon draws needed to complete the full collection of
`n` coupon types starting from an already-collected subset `A` (totalized to `0` on sequences
that never complete the collection from `A`). -/
noncomputable def remainingFrom {n : ℕ} (A : Finset (Fin n)) (ω : ℕ → Fin n) : ℕ :=
  by classical exact if h : ∃ k, A ∪ seenUpTo ω k = Finset.univ then Nat.find h else 0

lemma remainingFrom_def {n : ℕ} (A : Finset (Fin n)) (ω : ℕ → Fin n) :
    remainingFrom A ω =
      by classical exact if h : ∃ k, A ∪ seenUpTo ω k = Finset.univ then Nat.find h else 0 :=
  rfl

lemma remainingFrom_le_iff {n : ℕ} {A : Finset (Fin n)} {ω : ℕ → Fin n}
    (h : ∃ k, A ∪ seenUpTo ω k = Finset.univ) (m : ℕ) :
    remainingFrom A ω ≤ m ↔ A ∪ seenUpTo ω m = Finset.univ := by
  classical
  rw [remainingFrom, dite_eq_left h]
  constructor
  · intro hle
    exact Finset.univ_subset_iff.mp
      ((Nat.find_spec h).symm.trans_subset
        (Finset.union_subset_union_right (seenUpTo_mono hle)))
  · intro hm
    exact Nat.find_min' h hm

@[simp]
lemma remainingFrom_univ {n : ℕ} (ω : ℕ → Fin n) :
    remainingFrom Finset.univ ω = 0 := by
  have hex : ∃ k, Finset.univ ∪ seenUpTo ω k = Finset.univ := ⟨0, by simp⟩
  exact Nat.eq_zero_of_le_zero ((remainingFrom_le_iff hex 0).mpr (by simp))

@[simp]
lemma remainingFrom_empty {n : ℕ} (ω : ℕ → Fin n) :
    remainingFrom ∅ ω = collectionTime ω := by
  classical
  have hall : ∀ k, ((∅ : Finset (Fin n)) ∪ seenUpTo ω k = Finset.univ) ↔ allCollected ω k :=
    fun k => by rw [Finset.empty_union, Finset.eq_univ_iff_forall, ← allCollected_iff]
  by_cases hex : ∃ k, allCollected ω k
  · have hex' : ∃ k, (∅ : Finset (Fin n)) ∪ seenUpTo ω k = Finset.univ :=
      ⟨hex.choose, (hall _).mpr hex.choose_spec⟩
    refine le_antisymm ?_ ?_
    · exact (remainingFrom_le_iff hex' (collectionTime ω)).mpr
        ((hall _).mpr ((collectionTime_le_iff hex (collectionTime ω)).mp le_rfl))
    · exact (collectionTime_le_iff hex (remainingFrom ∅ ω)).mpr
        ((hall _).mp ((remainingFrom_le_iff hex' (remainingFrom ∅ ω)).mp le_rfl))
  · have hex' : ¬ ∃ k, (∅ : Finset (Fin n)) ∪ seenUpTo ω k = Finset.univ :=
      fun ⟨k, hk⟩ => hex ⟨k, (hall k).mp hk⟩
    have hrem : remainingFrom ∅ ω = 0 :=
      dite_eq_right (c := ∃ k, (∅ : Finset (Fin n)) ∪ seenUpTo ω k = Finset.univ) hex'
    have hcol : collectionTime ω = 0 :=
      dite_eq_right (c := ∃ k, allCollected ω k) hex
    rw [hrem, hcol]

lemma remainingFrom_anti {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) {ω : ℕ → Fin n}
    (h : ∃ k, A ∪ seenUpTo ω k = Finset.univ) :
    remainingFrom B ω ≤ remainingFrom A ω := by
  have hA : A ∪ seenUpTo ω (remainingFrom A ω) = Finset.univ :=
    (remainingFrom_le_iff h (remainingFrom A ω)).mp le_rfl
  have hB : B ∪ seenUpTo ω (remainingFrom A ω) = Finset.univ :=
    Finset.univ_subset_iff.mp (hA.symm.trans_subset (Finset.union_subset_union_left hAB))
  exact (remainingFrom_le_iff ⟨remainingFrom A ω, hB⟩ (remainingFrom A ω)).mpr hB

lemma remainingFrom_le_collectionTime {n : ℕ} (A : Finset (Fin n)) {ω : ℕ → Fin n}
    (h : ∃ k, allCollected ω k) :
    remainingFrom A ω ≤ collectionTime ω := by
  rw [← remainingFrom_empty ω]
  exact remainingFrom_anti (Finset.empty_subset A) h

/-- The canonical initial subset `{0, ..., m - 1}` of `Fin n` representing `m` already-collected
coupon types. -/
def initialSubset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.1 < m

lemma initialSubset_def (n m : ℕ) :
    initialSubset n m = Finset.univ.filter fun j : Fin n => j.1 < m :=
  rfl

/-- The state-indexed remaining collection time starting from `m` collected coupons. -/
noncomputable def remainingTime {n : ℕ} (m : ℕ) (ω : ℕ → Fin n) : ℕ :=
  remainingFrom (initialSubset n m) ω

lemma remainingTime_def {n : ℕ} (m : ℕ) (ω : ℕ → Fin n) :
    remainingTime m ω = remainingFrom (initialSubset n m) ω :=
  rfl

@[simp, grind =]
lemma mem_initialSubset {n m : ℕ} {j : Fin n} :
    j ∈ initialSubset n m ↔ j.1 < m := by
  simp [initialSubset]

@[simp]
lemma initialSubset_zero (n : ℕ) : initialSubset n 0 = ∅ := by
  ext j
  simp

lemma initialSubset_of_le {n m : ℕ} (hnm : n ≤ m) :
    initialSubset n m = Finset.univ := by
  ext j
  simp [lt_of_lt_of_le j.isLt hnm]

@[simp]
lemma initialSubset_self (n : ℕ) : initialSubset n n = Finset.univ :=
  initialSubset_of_le le_rfl

lemma initialSubset_mono {n a b : ℕ} (hab : a ≤ b) :
    initialSubset n a ⊆ initialSubset n b := by
  intro j hj
  rw [mem_initialSubset] at hj ⊢
  exact lt_of_lt_of_le hj hab

lemma card_initialSubset {n m : ℕ} (hmn : m ≤ n) :
    (initialSubset n m).card = m := by
  have himg : (initialSubset n m).map Fin.valEmbedding = Finset.range m := by
    ext x
    simp only [Finset.mem_map, mem_initialSubset, Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hx
      exact ⟨⟨x, lt_of_lt_of_le hx hmn⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, himg, Finset.card_range]

lemma initialSubset_ne_univ {n m : ℕ} (hmn : m < n) :
    initialSubset n m ≠ Finset.univ := by
  intro h
  have hcard := congrArg Finset.card h
  rw [card_initialSubset hmn.le, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- With `0` coupons initially collected, the remaining collection time equals `collectionTime`. -/
@[simp]
lemma remainingTime_zero {n : ℕ} (ω : ℕ → Fin n) :
    remainingTime 0 ω = collectionTime ω := by
  simp [remainingTime]

/-- With all `n` coupons already collected, the remaining collection time is `0`. -/
@[simp]
lemma remainingTime_self {n : ℕ} (ω : ℕ → Fin n) :
    remainingTime n ω = 0 := by
  simp [remainingTime]

lemma remainingTime_of_le {n m : ℕ} (hnm : n ≤ m) (ω : ℕ → Fin n) :
    remainingTime m ω = 0 := by
  simp [remainingTime, initialSubset_of_le hnm]

lemma remainingTime_antitone {n a b : ℕ} (hab : a ≤ b) {ω : ℕ → Fin n}
    (h : ∀ j : Fin n, ∃ r, ω r = j) :
    remainingTime b ω ≤ remainingTime a ω := by
  obtain ⟨k, hk⟩ := exists_allCollected_of_forall_exists h
  have hk' : seenUpTo ω k = Finset.univ := Finset.eq_univ_iff_forall.mpr (allCollected_iff.mp hk)
  have huniv : initialSubset n a ∪ seenUpTo ω k = Finset.univ := by
    simp [hk']
  exact remainingFrom_anti (initialSubset_mono hab) ⟨k, huniv⟩

lemma remainingTime_succ_le {n : ℕ} (m : ℕ) {ω : ℕ → Fin n}
    (h : ∀ j : Fin n, ∃ r, ω r = j) :
    remainingTime (m + 1) ω ≤ remainingTime m ω :=
  remainingTime_antitone (Nat.le_succ m) h

/-! ### Pathwise Shift Step -/

private lemma seenUpTo_succ_shift {n : ℕ} (ω : ℕ → Fin n) (k : ℕ) :
    seenUpTo ω (k + 1) = insert (ω 0) (seenUpTo (fun r => ω (r + 1)) k) := by
  ext j
  simp only [mem_seenUpTo_iff, Finset.mem_insert]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases r with _ | s
    · exact Or.inl rfl
    · exact Or.inr ⟨s, Nat.succ_lt_succ_iff.mp hr, rfl⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨0, Nat.zero_lt_succ k, rfl⟩
    · exact ⟨s + 1, Nat.succ_lt_succ hs, rfl⟩

/-- Pathwise one-step shift identity for `remainingFrom` on any proper subset `A` along a sequence
`ω` that sees every coupon type. -/
lemma remainingFrom_step {n : ℕ} {A : Finset (Fin n)} (hA : A ≠ Finset.univ)
    {ω : ℕ → Fin n} (hω : ∀ j : Fin n, ∃ r, ω r = j) :
    remainingFrom A ω = 1 +
      if ω 0 ∈ A then remainingFrom A (fun r => ω (r + 1))
      else remainingFrom (insert (ω 0) A) (fun r => ω (r + 1)) := by
  classical
  let B : Finset (Fin n) := if ω 0 ∈ A then A else insert (ω 0) A
  have hB : B = insert (ω 0) A := by
    dsimp [B]
    split_ifs with h
    · exact (Finset.insert_eq_of_mem h).symm
    · rfl
  have hunion : ∀ k, A ∪ seenUpTo ω (k + 1) =
      B ∪ seenUpTo (fun r => ω (r + 1)) k := by
    intro k
    rw [seenUpTo_succ_shift, hB, Finset.union_insert, Finset.insert_union]
  obtain ⟨k₀, hk₀⟩ := exists_allCollected_of_forall_exists hω
  have hk₀' : seenUpTo ω k₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr (allCollected_iff.mp hk₀)
  have hex : ∃ k, A ∪ seenUpTo ω k = Finset.univ := by
    refine ⟨k₀, ?_⟩
    simp [hk₀']
  have hne0 : Nat.find hex ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex
    rw [h0, seenUpTo_zero, Finset.union_empty] at hspec
    exact hA hspec
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  rw [Nat.succ_eq_add_one] at hk
  have hk_spec : B ∪ seenUpTo (fun r => ω (r + 1)) k = Finset.univ := by
    rw [← hunion k, ← hk]
    exact Nat.find_spec hex
  have hex' : ∃ k', B ∪ seenUpTo (fun r => ω (r + 1)) k' = Finset.univ := ⟨k, hk_spec⟩
  have hfind_eq : Nat.find hex' = k := by
    apply le_antisymm (Nat.find_min' hex' hk_spec)
    have hle : k + 1 ≤ Nat.find hex' + 1 := by
      rw [← hk]
      refine Nat.find_min' hex ?_
      rw [hunion]
      exact Nat.find_spec hex'
    omega
  have hremA : remainingFrom A ω = 1 + k := by
    rw [remainingFrom, dite_eq_left hex, hk]
    omega
  have hremB : remainingFrom B (fun r => ω (r + 1)) = k := by
    rw [remainingFrom, dite_eq_left hex', hfind_eq]
  rw [hremA, ← hremB]
  dsimp [B]
  split_ifs <;> rfl

/-! ### Measurability, `L²` Integrability, Shift Invariance, and Permutation Symmetry -/

private lemma measurableSet_union_seenUpTo {n : ℕ} (A : Finset (Fin n)) (m : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | A ∪ seenUpTo ω m = Finset.univ} := by
  have heq : {ω : ℕ → Fin n | A ∪ seenUpTo ω m = Finset.univ} =
      ⋂ j : Fin n, if j ∈ A then Set.univ else
        ⋃ r ∈ Finset.range m, ((fun ω : ℕ → Fin n => ω r) ⁻¹' {j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.eq_univ_iff_forall, Finset.mem_union,
      mem_seenUpTo_iff, Set.mem_iInter]
    refine forall_congr' fun j => ?_
    by_cases hj : j ∈ A
    · simp [hj]
    · simp [hj]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact (Finset.range m).measurableSet_biUnion fun r _ =>
      measurable_pi_apply r (measurableSet_singleton j)

private lemma measurableSet_remainingFrom_eq_succ {n : ℕ} (A : Finset (Fin n)) (k : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | remainingFrom A ω = k + 1} := by
  classical
  have hset : {ω : ℕ → Fin n | remainingFrom A ω = k + 1} =
      {ω | A ∪ seenUpTo ω (k + 1) = Finset.univ ∧ ¬ A ∪ seenUpTo ω k = Finset.univ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hrem
      have hex : ∃ m, A ∪ seenUpTo ω m = Finset.univ := by
        by_contra hno
        simp [remainingFrom, hno] at hrem
      rw [remainingFrom, dite_eq_left hex] at hrem
      exact ⟨hrem ▸ Nat.find_spec hex, Nat.find_min hex (by omega)⟩
    · rintro ⟨hk1, hk0⟩
      have hex : ∃ m, A ∪ seenUpTo ω m = Finset.univ := ⟨k + 1, hk1⟩
      rw [remainingFrom, dite_eq_left hex]
      refine le_antisymm (Nat.find_min' hex hk1) ?_
      by_contra! hlt
      exact hk0 (Finset.univ_subset_iff.mp
        ((Nat.find_spec hex).symm.trans_subset
          (Finset.union_subset_union_right (seenUpTo_mono (Nat.le_of_lt_succ hlt)))))
  rw [hset]
  exact (measurableSet_union_seenUpTo A (k + 1)).inter (measurableSet_union_seenUpTo A k).compl

lemma measurable_remainingFrom {n : ℕ} (A : Finset (Fin n)) :
    Measurable (remainingFrom A) := by
  refine measurable_to_countable' fun m => ?_
  rcases m with _ | k
  · have hcompl : (remainingFrom A) ⁻¹' {0} =
        (⋃ k : ℕ, {ω : ℕ → Fin n | remainingFrom A ω = k + 1})ᶜ := by
      ext ω
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases h : remainingFrom A ω <;> simp [h]
    rw [hcompl]
    exact MeasurableSet.compl (MeasurableSet.iUnion (measurableSet_remainingFrom_eq_succ A))
  · exact measurableSet_remainingFrom_eq_succ A k

lemma measurable_remainingTime {n : ℕ} (m : ℕ) :
    Measurable (remainingTime (n := n) m) :=
  measurable_remainingFrom (initialSubset n m)

/-- For any strictly positive coupon distribution, `remainingFrom A` is square-integrable (`L²`)
under `couponLaw p`, being bounded almost surely by `collectionTime`. -/
lemma memLp_remainingFrom_two {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) (A : Finset (Fin n)) :
    MemLp (fun ω => (remainingFrom A ω : ℝ)) 2 (couponLaw p) := by
  have hmeas : AEStronglyMeasurable (fun ω => (remainingFrom A ω : ℝ)) (couponLaw p) :=
    (Measurable.of_discrete.comp (measurable_remainingFrom A)).aestronglyMeasurable
  refine (memLp_collectionTime_two p hp).mono' hmeas ?_
  filter_upwards [ae_allCollected p hp] with ω hω
  rw [Real.norm_natCast]
  exact_mod_cast remainingFrom_le_collectionTime A hω

/-- For any strictly positive coupon distribution, `remainingTime m` is square-integrable (`L²`)
under `couponLaw p`. -/
lemma memLp_remainingTime_two {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) (m : ℕ) :
    MemLp (fun ω => (remainingTime m ω : ℝ)) 2 (couponLaw p) :=
  memLp_remainingFrom_two p hp (initialSubset n m)

/-- Under `couponLaw p`, the initial draw `ω 0` and shifted tail sequence `fun r => ω (r + 1)`
have the product law `(categoricalMeasure p).prod (couponLaw p)`. -/
lemma couponLaw_map_head_tail {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    (couponLaw p).map (fun ω : ℕ → Fin n => (ω 0, fun r => ω (r + 1))) =
      (TauCeti.Probability.categoricalMeasure p).prod (couponLaw p) := by
  have hdisj : Disjoint (Set.range fun _ : Unit => (0 : ℕ)) (Set.range Nat.succ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨b, hb⟩
    exact Nat.succ_ne_zero b hb
  have hpair : (couponLaw p).map
      (fun ω : ℕ → Fin n => (fun _ : Unit => ω 0, fun r => ω (r + 1))) =
      ((couponLaw p).map fun ω (_ : Unit) => ω 0).prod (couponLaw p) :=
    TauCeti.Probability.infinitePi_map_pair_comp
      (fun _ : ℕ => TauCeti.Probability.categoricalMeasure p) Nat.succ_injective hdisj
  let φ₁ : (ℕ → Fin n) → (Unit → Fin n) × (ℕ → Fin n) :=
    fun ω => (fun _ : Unit => ω 0, fun r => ω (r + 1))
  let φ₂ : (Unit → Fin n) × (ℕ → Fin n) → Fin n × (ℕ → Fin n) :=
    Prod.map (fun f : Unit → Fin n => f ()) id
  have hφ₁ : Measurable φ₁ :=
    (Measurable.of_eval fun _ => measurable_pi_apply 0).prodMk
      (Measurable.of_eval fun r => measurable_pi_apply (r + 1))
  have hφ₂ : Measurable φ₂ := (measurable_pi_apply ()).prodMap measurable_id
  have hmap := congrArg (Measure.map φ₂) hpair
  have hlhs : (couponLaw p).map (φ₂ ∘ φ₁) =
      (couponLaw p).map (fun ω : ℕ → Fin n => (ω 0, fun r => ω (r + 1))) := rfl
  rw [Measure.map_map hφ₂ hφ₁, hlhs] at hmap
  have hrhs : (((couponLaw p).map fun x (_ : Unit) => x 0).prod (couponLaw p)).map φ₂ =
      (TauCeti.Probability.categoricalMeasure p).prod (couponLaw p) := by
    have hae1 : AEMeasurable (fun f : Unit → Fin n => f ())
        ((couponLaw p).map fun x (_ : Unit) => x 0) :=
      (measurable_pi_apply ()).aemeasurable
    have hae2 : AEMeasurable (id : (ℕ → Fin n) → (ℕ → Fin n)) (couponLaw p) :=
      measurable_id.aemeasurable
    have hm_eval : Measurable (fun f : Unit → Fin n => f ()) := measurable_pi_apply ()
    have hm_const : Measurable (fun (x : ℕ → Fin n) (_ : Unit) => x 0) :=
      Measurable.of_eval fun _ => measurable_pi_apply 0
    have h0 : ((couponLaw p).map fun x (_ : Unit) => x 0).map
        (fun f : Unit → Fin n => f ()) =
        TauCeti.Probability.categoricalMeasure p := by
      rw [Measure.map_map hm_eval hm_const]
      exact Measure.infinitePi_map_eval
        (μ := fun _ : ℕ => TauCeti.Probability.categoricalMeasure p) (0 : ℕ)
    rw [← Measure.map_prod_map_of_aemeasurable _ _ hae1 hae2, Measure.map_id, h0]
  exact hmap.trans hrhs

/-- The left shift `fun ω r => ω (r + 1)` preserves `couponLaw p`. -/
lemma couponLaw_map_shift {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    (couponLaw p).map (fun ω : ℕ → Fin n => fun r => ω (r + 1)) = couponLaw p := by
  have hmeas : Measurable (fun ω : ℕ → Fin n => (ω 0, fun r => ω (r + 1))) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun r => measurable_pi_apply (r + 1))
  have h := congrArg (Measure.map Prod.snd) (couponLaw_map_head_tail p)
  rw [Measure.map_map measurable_snd hmeas, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- The left shift `fun ω r => ω (r + 1)` is measure-preserving for `couponLaw p`. -/
lemma measurePreserving_shift_couponLaw {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    MeasurePreserving (fun ω : ℕ → Fin n => fun r => ω (r + 1))
      (couponLaw p) (couponLaw p) where
  measurable := Measurable.of_eval fun r => measurable_pi_apply (r + 1)
  map_eq := couponLaw_map_shift p

/-- Under `couponLaw p`, the initial draw `ω 0` and shifted tail sequence `fun r => ω (r + 1)`
are independent. -/
lemma indepFun_head_shift_couponLaw {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    IndepFun (fun ω : ℕ → Fin n => ω 0) (fun ω r => ω (r + 1)) (couponLaw p) := by
  have h0 : AEMeasurable (fun ω : ℕ → Fin n => ω 0) (couponLaw p) :=
    (measurable_pi_apply 0).aemeasurable
  have h1 : AEMeasurable (fun ω : ℕ → Fin n => fun r => ω (r + 1)) (couponLaw p) :=
    (Measurable.of_eval fun r => measurable_pi_apply (r + 1)).aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map h0 h1, couponLaw_map_head_tail p, couponLaw_map_shift]
  congr 1
  exact (Measure.infinitePi_map_eval
    (μ := fun _ : ℕ => TauCeti.Probability.categoricalMeasure p) (0 : ℕ)).symm

private lemma categoricalMeasure_uniformSimplex_map_perm {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) :
    (TauCeti.Probability.categoricalMeasure (uniformSimplex n)).map σ =
      TauCeti.Probability.categoricalMeasure (uniformSimplex n) := by
  refine Measure.ext_of_singleton fun j => ?_
  rw [Measure.map_apply (Measurable.of_discrete : Measurable σ) (measurableSet_singleton j)]
  have hpre : (σ ⁻¹' ({j} : Set (Fin n))) = {σ.symm j} := by
    ext x
    simp [Equiv.eq_symm_apply]
  rw [hpre, TauCeti.Probability.categoricalMeasure_singleton,
    TauCeti.Probability.categoricalMeasure_singleton]
  simp

/-- Coordinatewise permutation by `σ : Equiv.Perm (Fin n)` preserves
`couponLaw (uniformSimplex n)`. -/
lemma couponLaw_map_perm {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (couponLaw (uniformSimplex n)).map (fun ω : ℕ → Fin n => fun r => σ (ω r)) =
      couponLaw (uniformSimplex n) := by
  have hpi : (couponLaw (uniformSimplex n)).map (fun ω : ℕ → Fin n => fun r => σ (ω r)) =
      Measure.infinitePi (fun _ : ℕ =>
        (TauCeti.Probability.categoricalMeasure (uniformSimplex n)).map σ) :=
    Measure.infinitePi_map_pi
      (fun _ : ℕ => TauCeti.Probability.categoricalMeasure (uniformSimplex n))
      (fun _ => (Measurable.of_discrete : Measurable σ))
  rw [hpi]
  simp_rw [categoricalMeasure_uniformSimplex_map_perm σ]
  rfl

/-- Coordinatewise permutation by `σ : Equiv.Perm (Fin n)` is measure-preserving for
`couponLaw (uniformSimplex n)`. -/
lemma measurePreserving_perm_couponLaw {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun ω : ℕ → Fin n => fun r => σ (ω r))
      (couponLaw (uniformSimplex n)) (couponLaw (uniformSimplex n)) where
  measurable := Measurable.of_eval fun r => Measurable.of_discrete.comp (measurable_pi_apply r)
  map_eq := couponLaw_map_perm σ

/-- Equivariance of `remainingFrom` under permuting coupon labels. -/
lemma remainingFrom_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (ω : ℕ → Fin n) :
    remainingFrom A (fun r => σ (ω r)) = remainingFrom (A.image σ.symm) ω := by
  classical
  have hseen : ∀ k, seenUpTo (fun r => σ (ω r)) k = (seenUpTo ω k).image σ := by
    intro k
    ext j
    simp only [mem_seenUpTo_iff, Finset.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨ω r, ⟨r, hr, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, rfl⟩
  have hiff : ∀ k, (A ∪ seenUpTo (fun r => σ (ω r)) k = Finset.univ) ↔
      (A.image σ.symm ∪ seenUpTo ω k = Finset.univ) := by
    intro k
    rw [hseen k]
    constructor
    · intro h
      have himg := congrArg (fun S : Finset (Fin n) => S.image σ.symm) h
      rw [Finset.image_union, Finset.image_image] at himg
      have hcancel : (seenUpTo ω k).image (σ.symm ∘ σ) = seenUpTo ω k := by
        ext x
        simp
      have huniv : (Finset.univ : Finset (Fin n)).image σ.symm = Finset.univ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨σ x, σ.symm_apply_apply x⟩
      simpa [hcancel, huniv] using himg
    · intro h
      have himg := congrArg (fun S : Finset (Fin n) => S.image σ) h
      rw [Finset.image_union, Finset.image_image] at himg
      have hcancel : A.image (σ ∘ σ.symm) = A := by
        ext x
        simp
      have huniv : (Finset.univ : Finset (Fin n)).image σ = Finset.univ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨σ.symm x, σ.apply_symm_apply x⟩
      simpa [hcancel, huniv] using himg
  simp only [remainingFrom, hiff]

private lemma exists_perm_image_eq {n : ℕ} {A B : Finset (Fin n)} (hcard : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin n), A.image σ.symm = B := by
  classical
  have hcard_compl : (Finset.univ \ A).card = (Finset.univ \ B).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, hcard]
  let e₁ : A ≃ B := Finset.equivOfCardEq hcard
  let e₂ : (Finset.univ \ A : Finset (Fin n)) ≃ (Finset.univ \ B : Finset (Fin n)) :=
    Finset.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x => if hx : x ∈ B then (e₁.symm ⟨x, hx⟩).1
        else (e₂.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
      invFun := fun y => if hy : y ∈ A then (e₁ ⟨y, hy⟩).1
        else (e₂ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ B
        · have hy : (e₁.symm ⟨x, hx⟩).1 ∈ A := (e₁.symm ⟨x, hx⟩).2
          simp [hx, hy]
        · have hy : (e₂.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 ∉ A :=
            (Finset.mem_sdiff.mp
              (e₂.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
          simp [hx, hy]
      right_inv := fun y => by
        by_cases hy : y ∈ A
        · have hx : (e₁ ⟨y, hy⟩).1 ∈ B := (e₁ ⟨y, hy⟩).2
          simp [hy, hx]
        · have hx : (e₂ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ B :=
            (Finset.mem_sdiff.mp
              (e₂ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
          simp [hy, hx] }
  refine ⟨σ, ?_⟩
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hsymm : σ.symm y = (e₁ ⟨y, hy⟩).1 := dite_eq_left hy
    rw [hsymm]
    exact (e₁ ⟨y, hy⟩).2
  · intro hx
    refine ⟨(e₁.symm ⟨x, hx⟩).1, (e₁.symm ⟨x, hx⟩).2, ?_⟩
    have hsymm : σ.symm (e₁.symm ⟨x, hx⟩).1 = (e₁ (e₁.symm ⟨x, hx⟩)).1 :=
      dite_eq_left (e₁.symm ⟨x, hx⟩).2
    rw [hsymm, e₁.apply_symm_apply]

/-- Under `couponLaw (uniformSimplex n)`, `remainingFrom A` and `remainingFrom B` are identically
distributed whenever `A.card = B.card`. -/
lemma identDistrib_remainingFrom_of_card_eq {n : ℕ} [NeZero n]
    {A B : Finset (Fin n)} (hcard : A.card = B.card) :
    IdentDistrib (remainingFrom A) (remainingFrom B)
      (couponLaw (uniformSimplex n)) (couponLaw (uniformSimplex n)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq hcard
  let φ : (ℕ → Fin n) → (ℕ → Fin n) := fun ω r => σ (ω r)
  have hmp := measurePreserving_perm_couponLaw (n := n) σ
  have hmA := measurable_remainingFrom (n := n) A
  have hcomp : remainingFrom B = (remainingFrom A) ∘ φ := by
    ext ω
    simp [φ, Function.comp_apply, remainingFrom_perm, hσ]
  rw [hcomp]
  refine ⟨hmA.aemeasurable, (hmA.comp hmp.measurable).aemeasurable, ?_⟩
  rw [← Measure.map_map hmA hmp.measurable, hmp.map_eq]

/-! ### Expectation Step, Distributional Recurrence, and Moment Recurrences -/

private lemma uniformSimplex_weights_pos (n : ℕ) [NeZero n] (j : Fin n) :
    0 < (uniformSimplex n).weights j := by
  simp [NeZero.pos n]

private lemma memLp_remainingTime_uniform {n : ℕ} [NeZero n] (m : ℕ) :
    MemLp (fun ω => (remainingTime m ω : ℝ)) 2 (couponLaw (uniformSimplex n)) :=
  memLp_remainingTime_two (uniformSimplex n) (uniformSimplex_weights_pos n) m

private lemma integrable_remainingTime_uniform {n : ℕ} [NeZero n] (m : ℕ) :
    Integrable (fun ω => (remainingTime m ω : ℝ)) (couponLaw (uniformSimplex n)) :=
  (memLp_remainingTime_uniform m).integrable one_le_two

private lemma integrable_sq_remainingTime_uniform {n : ℕ} [NeZero n] (m : ℕ) :
    Integrable (fun ω => (remainingTime m ω : ℝ) ^ 2) (couponLaw (uniformSimplex n)) :=
  (memLp_remainingTime_uniform m).integrable_sq

private lemma integral_head_tail_comp {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (F : Fin n → (ℕ → Fin n) → ℝ)
    (hFm : ∀ c : Fin n, Measurable (F c))
    (hFi : ∀ c : Fin n, Integrable (F c) (couponLaw p)) :
    (couponLaw p)[fun ω => F (ω 0) (fun r => ω (r + 1))] =
      ∑ c : Fin n, (p.weights c : ℝ) * (couponLaw p)[F c] := by
  classical
  let g : Fin n × (ℕ → Fin n) → ℝ := Function.uncurry F
  have hg_eq : g = fun z => ∑ c : Fin n, if z.1 = c then F c z.2 else 0 := by
    ext ⟨c₀, ω'⟩
    simp [g]
  have hg_meas : Measurable g := by
    rw [hg_eq]
    refine Finset.measurable_sum Finset.univ fun c _ => ?_
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((hFm c).comp measurable_snd) measurable_const
  let φ : (ℕ → Fin n) → Fin n × (ℕ → Fin n) := fun ω => (ω 0, fun r => ω (r + 1))
  have hφ : Measurable φ :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun r => measurable_pi_apply (r + 1))
  have hg_int : Integrable g ((TauCeti.Probability.categoricalMeasure p).prod (couponLaw p)) := by
    rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall hFi, Integrable.of_finite⟩
  calc
    (couponLaw p)[fun ω => F (ω 0) (fun r => ω (r + 1))]
      = ∫ z, g z ∂((couponLaw p).map φ) := by
          rw [integral_map hφ.aemeasurable hg_meas.aestronglyMeasurable]
          rfl
    _ = ∫ z, g z ∂((TauCeti.Probability.categoricalMeasure p).prod (couponLaw p)) := by
          rw [couponLaw_map_head_tail p]
    _ = ∫ c, (∫ ω', F c ω' ∂(couponLaw p)) ∂(TauCeti.Probability.categoricalMeasure p) :=
          integral_prod g hg_int
    _ = ∑ c : Fin n, (p.weights c : ℝ) * (couponLaw p)[F c] := by
          rw [TauCeti.Probability.integral_categoricalMeasure]
          simp [smul_eq_mul]

private lemma sum_uniformSimplex_ite_mem {n : ℕ} [NeZero n] {m : ℕ} (hm : m ≤ n) (a b : ℝ) :
    (∑ c : Fin n, ((uniformSimplex n).weights c : ℝ) *
      (if c ∈ initialSubset n m then a else b)) =
    (m : ℝ) / n * a + ((n - m : ℕ) : ℝ) / n * b := by
  have hsum : (∑ c : Fin n, ((uniformSimplex n).weights c : ℝ) *
      (if c ∈ initialSubset n m then a else b)) =
      (n : ℝ)⁻¹ * ∑ c : Fin n, if c ∈ initialSubset n m then a else b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [uniformSimplex_weights, NNReal.coe_inv, NNReal.coe_natCast]
  rw [hsum, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.filter_notMem_eq_sdiff]
  have hcardA : ((initialSubset n m).card : ℝ) = (m : ℝ) := by
    exact_mod_cast card_initialSubset hm
  have hcard_compl : ((Finset.univ \ initialSubset n m).card : ℝ) = ((n - m : ℕ) : ℝ) := by
    have hc : (Finset.univ \ initialSubset n m).card = n - m := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        card_initialSubset hm]
    exact_mod_cast hc
  simp only [Finset.sum_const, nsmul_eq_mul, hcardA, hcard_compl]
  ring

private lemma integral_comp_remainingTime_step {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n)
    (f : ℕ → ℝ)
    (hf0' : Integrable (fun ω => f (remainingTime m ω + 1)) (couponLaw (uniformSimplex n)))
    (hf1' : Integrable (fun ω => f (remainingTime (m + 1) ω + 1))
      (couponLaw (uniformSimplex n))) :
    (couponLaw (uniformSimplex n))[fun ω => f (remainingTime m ω)] =
      (m : ℝ) / n *
          (couponLaw (uniformSimplex n))[fun ω => f (remainingTime m ω + 1)] +
        ((n - m : ℕ) : ℝ) / n *
          (couponLaw (uniformSimplex n))[fun ω => f (remainingTime (m + 1) ω + 1)] := by
  classical
  let P := couponLaw (uniformSimplex n)
  let A := initialSubset n m
  have hA : A ≠ Finset.univ := initialSubset_ne_univ hm
  let F : Fin n → (ℕ → Fin n) → ℝ := fun c ω' =>
    if c ∈ A then f (remainingFrom A ω' + 1) else f (remainingFrom (insert c A) ω' + 1)
  have hFm : ∀ c : Fin n, Measurable (F c) := fun c => by
    dsimp [F]
    split_ifs
    · exact Measurable.of_discrete.comp ((measurable_remainingFrom A).add_const 1)
    · exact Measurable.of_discrete.comp ((measurable_remainingFrom (insert c A)).add_const 1)
  have hF_ident : ∀ c ∉ A, IdentDistrib (fun ω' => f (remainingFrom (insert c A) ω' + 1))
      (fun ω' => f (remainingTime (m + 1) ω' + 1)) P P := by
    intro c hc
    have hcard : (insert c A).card = (initialSubset n (m + 1)).card := by
      rw [Finset.card_insert_of_notMem hc, card_initialSubset hm.le, card_initialSubset hm]
    have hmeas_g : Measurable (fun r : ℕ => f (r + 1)) := Measurable.of_discrete
    exact (identDistrib_remainingFrom_of_card_eq hcard).comp hmeas_g
  have hFi : ∀ c : Fin n, Integrable (F c) P := fun c => by
    dsimp [F]
    split_ifs with hc
    · exact hf0'
    · exact (hF_ident c hc).integrable_iff.mpr hf1'
  have hae : (fun ω => f (remainingTime m ω)) =ᵐ[P] fun ω => F (ω 0) (fun r => ω (r + 1)) := by
    filter_upwards [ae_exists_hit (uniformSimplex n) (uniformSimplex_weights_pos n)] with ω hω
    have hstep := remainingFrom_step hA hω
    change remainingTime m ω = _ at hstep
    rw [hstep]
    dsimp [F]
    split_ifs <;> simp [Nat.add_comm]
  rw [integral_congr_ae hae, integral_head_tail_comp (uniformSimplex n) F hFm hFi]
  have hsum_eq :
      (∑ c : Fin n, ((uniformSimplex n).weights c : ℝ) * P[F c]) =
      ∑ c : Fin n, ((uniformSimplex n).weights c : ℝ) *
        (if c ∈ initialSubset n m then P[fun ω => f (remainingTime m ω + 1)]
         else P[fun ω => f (remainingTime (m + 1) ω + 1)]) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    dsimp [F, A]
    split_ifs with hc
    · rfl
    · exact (hF_ident c hc).integral_eq
  rw [hsum_eq]
  exact sum_uniformSimplex_ite_mem hm.le _ _

private lemma measurableSet_preimage_nat {α : Type*} [MeasurableSpace α] {X : α → ℕ}
    (hX : Measurable X) (k : ℕ) :
    MeasurableSet (X ⁻¹' {k}) :=
  hX (measurableSet_singleton k)

private lemma indicator_preimage_singleton_eq {α : Type*} (X : α → ℕ) (k : ℕ) :
    (fun ω => if X ω = k then (1 : ℝ) else 0) = (X ⁻¹' {k}).indicator (1 : α → ℝ) := by
  ext ω
  by_cases h : X ω = k <;> simp [h]

private lemma integral_indicator_eq_measureReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X : α → ℕ} (hX : Measurable X) (k : ℕ) :
    (μ[fun ω => if X ω = k then (1 : ℝ) else 0]) = μ.real (X ⁻¹' {k}) := by
  rw [indicator_preimage_singleton_eq, integral_indicator_one (measurableSet_preimage_nat hX k)]

/-- For `m < n`, `remainingTime m` vanishes with probability `0` under
`couponLaw (uniformSimplex n)`. -/
lemma couponLaw_remainingTime_eq_zero {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) :
    couponLaw (uniformSimplex n) {ω | remainingTime m ω = 0} = 0 := by
  let P := couponLaw (uniformSimplex n)
  let f : ℕ → ℝ := fun r => if r = 0 then 1 else 0
  have hf0' : Integrable (fun ω => f (remainingTime m ω + 1)) P := by
    simp [f]
  have hf1' : Integrable (fun ω => f (remainingTime (m + 1) ω + 1)) P := by
    simp [f]
  have hstep := integral_comp_remainingTime_step hm f hf0' hf1'
  have hrhs0 : P[fun ω => f (remainingTime m ω + 1)] = 0 := by
    simp [f]
  have hrhs1 : P[fun ω => f (remainingTime (m + 1) ω + 1)] = 0 := by
    simp [f]
  rw [hrhs0, hrhs1, mul_zero, mul_zero, add_zero,
    integral_indicator_eq_measureReal (measurable_remainingTime m) 0] at hstep
  have hreal : P.real {ω | remainingTime m ω = 0} = 0 := hstep
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal

/-- Distributional recurrence for singleton probabilities of `remainingTime m` under
`couponLaw (uniformSimplex n)` when `m < n`. -/
lemma couponLaw_remainingTime_eq_succ {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) (k : ℕ) :
    couponLaw (uniformSimplex n) {ω | remainingTime m ω = k + 1} =
      (m : ℝ≥0∞) / n * couponLaw (uniformSimplex n) {ω | remainingTime m ω = k} +
        ((n - m : ℕ) : ℝ≥0∞) / n *
          couponLaw (uniformSimplex n) {ω | remainingTime (m + 1) ω = k} := by
  let P := couponLaw (uniformSimplex n)
  let f : ℕ → ℝ := fun r => if r = k + 1 then 1 else 0
  have hshift_ind : ∀ j : ℕ,
      (fun ω : ℕ → Fin n => f (remainingTime j ω + 1)) =
        ((remainingTime j) ⁻¹' {k}).indicator (1 : (ℕ → Fin n) → ℝ) := by
    intro j
    rw [← indicator_preimage_singleton_eq]
    simp [f]
  have hf0' : Integrable (fun ω => f (remainingTime m ω + 1)) P := by
    rw [hshift_ind m]
    exact (integrable_const (1 : ℝ)).indicator
      (measurableSet_preimage_nat (measurable_remainingTime m) k)
  have hf1' : Integrable (fun ω => f (remainingTime (m + 1) ω + 1)) P := by
    rw [hshift_ind (m + 1)]
    exact (integrable_const (1 : ℝ)).indicator
      (measurableSet_preimage_nat (measurable_remainingTime (m + 1)) k)
  have hstep := integral_comp_remainingTime_step hm f hf0' hf1'
  rw [integral_indicator_eq_measureReal (measurable_remainingTime m) (k + 1),
    hshift_ind m,
    integral_indicator_one (measurableSet_preimage_nat (measurable_remainingTime m) k),
    hshift_ind (m + 1),
    integral_indicator_one (measurableSet_preimage_nat (measurable_remainingTime (m + 1)) k)]
    at hstep
  have hreal : P.real {ω | remainingTime m ω = k + 1} =
      (m : ℝ) / n * P.real {ω | remainingTime m ω = k} +
        ((n - m : ℕ) : ℝ) / n * P.real {ω | remainingTime (m + 1) ω = k} := hstep
  have hofReal := congrArg ENNReal.ofReal hreal
  have hpos_n : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have ht1_nonneg : 0 ≤ (m : ℝ) / n * P.real {ω | remainingTime m ω = k} := by
    positivity
  rw [ENNReal.ofReal_add ht1_nonneg (by positivity),
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos hpos_n,
    ENNReal.ofReal_div_of_pos hpos_n,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hofReal
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hofReal
  exact hofReal

/-- Distributional recurrence for `remainingTime m` under `couponLaw (uniformSimplex n)`: for
`m < n`, `remainingTime m` has the same distribution as
`1 + I_m * T_m' + (1 - I_m) * T_{m+1}'`, where `I_m` is the Bernoulli indicator of drawing an
already-collected coupon on the first trial and `T_m', T_{m+1}'` are the shifted remaining times. -/
theorem identDistrib_remainingTime_step {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) :
    IdentDistrib (remainingTime m)
      (fun ω => 1 + (if (ω 0).1 < m then 1 else 0) * remainingTime m (fun r => ω (r + 1)) +
        (1 - if (ω 0).1 < m then 1 else 0) * remainingTime (m + 1) (fun r => ω (r + 1)))
      (couponLaw (uniformSimplex n)) (couponLaw (uniformSimplex n)) := by
  let P := couponLaw (uniformSimplex n)
  let Y : (ℕ → Fin n) → ℕ := fun ω =>
    1 + (if (ω 0).1 < m then 1 else 0) * remainingTime m (fun r => ω (r + 1)) +
      (1 - if (ω 0).1 < m then 1 else 0) * remainingTime (m + 1) (fun r => ω (r + 1))
  have hshift_meas : Measurable (fun ω : ℕ → Fin n => fun r => ω (r + 1)) :=
    Measurable.of_eval fun r => measurable_pi_apply (r + 1)
  have hI_meas : Measurable (fun ω : ℕ → Fin n => if (ω 0).1 < m then (1 : ℕ) else 0) :=
    (Measurable.of_discrete : Measurable fun x : Fin n => if x.1 < m then (1 : ℕ) else 0).comp
      (measurable_pi_apply 0)
  have hY_meas : Measurable Y :=
    ((measurable_const.add (hI_meas.mul ((measurable_remainingTime m).comp hshift_meas))).add
      ((measurable_const.sub hI_meas).mul ((measurable_remainingTime (m + 1)).comp hshift_meas)))
  refine ⟨(measurable_remainingTime m).aemeasurable, hY_meas.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (measurable_remainingTime m) (measurableSet_singleton k),
    Measure.map_apply hY_meas (measurableSet_singleton k)]
  have hY_eq : ∀ ω, Y ω =
      if ω 0 ∈ initialSubset n m then remainingTime m (fun r => ω (r + 1)) + 1
      else remainingTime (m + 1) (fun r => ω (r + 1)) + 1 := by
    intro ω
    dsimp [Y]
    by_cases h : (ω 0).1 < m
    · have hm' : ω 0 ∈ initialSubset n m := mem_initialSubset.mpr h
      simp [h, hm', Nat.add_comm]
    · have hm' : ω 0 ∉ initialSubset n m := mt mem_initialSubset.mp h
      simp [h, hm', Nat.add_comm]
  let F : Fin n → (ℕ → Fin n) → ℝ := fun c ω' =>
    if c ∈ initialSubset n m then
      (if remainingTime m ω' + 1 = k then (1 : ℝ) else 0)
    else
      (if remainingTime (m + 1) ω' + 1 = k then (1 : ℝ) else 0)
  have hFm : ∀ c : Fin n, Measurable (F c) := fun c => by
    dsimp [F]
    split_ifs
    · exact (Measurable.of_discrete : Measurable fun r : ℕ => if r = k then (1 : ℝ) else 0).comp
        ((measurable_remainingTime m).add_const 1)
    · exact (Measurable.of_discrete : Measurable fun r : ℕ => if r = k then (1 : ℝ) else 0).comp
        ((measurable_remainingTime (m + 1)).add_const 1)
  have hFi : ∀ c : Fin n, Integrable (F c) P := fun c =>
    Integrable.of_bound (hFm c).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω' => by
        dsimp [F]
        split_ifs <;> norm_num)
  have hY_ind : (fun ω => if Y ω = k then (1 : ℝ) else 0) =
      fun ω => F (ω 0) (fun r => ω (r + 1)) := by
    ext ω
    rw [hY_eq ω]
    dsimp [F]
    split_ifs <;> rfl
  have hY_real : P.real (Y ⁻¹' {k}) =
      (m : ℝ) / n * (P[fun ω => if remainingTime m ω + 1 = k then (1 : ℝ) else 0]) +
        ((n - m : ℕ) : ℝ) / n *
          (P[fun ω => if remainingTime (m + 1) ω + 1 = k then (1 : ℝ) else 0]) := by
    rw [← integral_indicator_eq_measureReal hY_meas k, hY_ind,
      integral_head_tail_comp (uniformSimplex n) F hFm hFi]
    have hsum_eq :
        (∑ c : Fin n, ((uniformSimplex n).weights c : ℝ) * P[F c]) =
        ∑ c : Fin n, ((uniformSimplex n).weights c : ℝ) *
          (if c ∈ initialSubset n m then
             P[fun ω => if remainingTime m ω + 1 = k then (1 : ℝ) else 0]
           else
             P[fun ω => if remainingTime (m + 1) ω + 1 = k then (1 : ℝ) else 0]) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [F]
      split_ifs <;> rfl
    rw [hsum_eq]
    exact sum_uniformSimplex_ite_mem hm.le _ _
  rcases k with _ | j
  · have hY0 : P.real (Y ⁻¹' {0}) = 0 := by
      simp [hY_real]
    have hY_null : P (Y ⁻¹' {0}) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp hY0
    exact (couponLaw_remainingTime_eq_zero hm).trans hY_null.symm
  · have h1 : (fun ω : ℕ → Fin n => if remainingTime m ω + 1 = j + 1 then (1 : ℝ) else 0) =
        ((remainingTime m) ⁻¹' {j}).indicator (1 : (ℕ → Fin n) → ℝ) := by
      rw [← indicator_preimage_singleton_eq]
      simp
    have h2 :
        (fun ω : ℕ → Fin n => if remainingTime (m + 1) ω + 1 = j + 1 then (1 : ℝ) else 0) =
        ((remainingTime (m + 1)) ⁻¹' {j}).indicator (1 : (ℕ → Fin n) → ℝ) := by
      rw [← indicator_preimage_singleton_eq]
      simp
    rw [h1, h2,
      integral_indicator_one (measurableSet_preimage_nat (measurable_remainingTime m) j),
      integral_indicator_one (measurableSet_preimage_nat (measurable_remainingTime (m + 1)) j)]
      at hY_real
    have hofReal := congrArg ENNReal.ofReal hY_real
    have hpos_n : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have ht1_nonneg : 0 ≤ (m : ℝ) / n * P.real ((remainingTime m) ⁻¹' {j}) := by positivity
    rw [ENNReal.ofReal_add ht1_nonneg (by positivity),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos hpos_n,
      ENNReal.ofReal_div_of_pos hpos_n,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hofReal
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hofReal
    exact (couponLaw_remainingTime_eq_succ hm j).trans hofReal.symm

/-- First-moment recurrence for `remainingTime m` under `couponLaw (uniformSimplex n)` when
`m < n`. -/
theorem integral_remainingTime_step {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) :
    (couponLaw (uniformSimplex n))[fun ω => (remainingTime m ω : ℝ)] =
      1 + (m : ℝ) / n * (couponLaw (uniformSimplex n))[fun ω => (remainingTime m ω : ℝ)] +
        ((n - m : ℕ) : ℝ) / n *
          (couponLaw (uniformSimplex n))[fun ω => (remainingTime (m + 1) ω : ℝ)] := by
  let P := couponLaw (uniformSimplex n)
  have hf0' : Integrable (fun ω => ((remainingTime m ω + 1 : ℕ) : ℝ)) P := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (integrable_remainingTime_uniform (n := n) m).add (integrable_const (1 : ℝ))
  have hf1' : Integrable (fun ω => ((remainingTime (m + 1) ω + 1 : ℕ) : ℝ)) P := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (integrable_remainingTime_uniform (n := n) (m + 1)).add (integrable_const (1 : ℝ))
  have hstep := integral_comp_remainingTime_step hm (fun k : ℕ => (k : ℝ)) hf0' hf1'
  have hint0 : P[fun ω => ((remainingTime m ω + 1 : ℕ) : ℝ)] =
      P[fun ω => (remainingTime m ω : ℝ)] + 1 := by
    simp_rw [Nat.cast_add, Nat.cast_one]
    rw [integral_add (integrable_remainingTime_uniform m) (integrable_const (1 : ℝ)),
      integral_const, probReal_univ, one_smul]
  have hint1 : P[fun ω => ((remainingTime (m + 1) ω + 1 : ℕ) : ℝ)] =
      P[fun ω => (remainingTime (m + 1) ω : ℝ)] + 1 := by
    simp_rw [Nat.cast_add, Nat.cast_one]
    rw [integral_add (integrable_remainingTime_uniform (m + 1)) (integrable_const (1 : ℝ)),
      integral_const, probReal_univ, one_smul]
  rw [hint0, hint1] at hstep
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hprob : (m : ℝ) / n + ((n - m : ℕ) : ℝ) / n = 1 := by
    rw [Nat.cast_sub hm.le]
    field_simp
    ring
  calc
    P[fun ω => (remainingTime m ω : ℝ)]
      = (m : ℝ) / n * (P[fun ω => (remainingTime m ω : ℝ)] + 1) +
          ((n - m : ℕ) : ℝ) / n * (P[fun ω => (remainingTime (m + 1) ω : ℝ)] + 1) := hstep
    _ = ((m : ℝ) / n + ((n - m : ℕ) : ℝ) / n) +
          (m : ℝ) / n * P[fun ω => (remainingTime m ω : ℝ)] +
          ((n - m : ℕ) : ℝ) / n * P[fun ω => (remainingTime (m + 1) ω : ℝ)] := by ring
    _ = 1 + (m : ℝ) / n * P[fun ω => (remainingTime m ω : ℝ)] +
          ((n - m : ℕ) : ℝ) / n * P[fun ω => (remainingTime (m + 1) ω : ℝ)] := by
        rw [hprob]

/-- Expected incremental waiting time `E[T_m] - E[T_{m+1}] = n / (n - m)` for `m < n`. -/
theorem integral_remainingTime_sub {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) :
    (couponLaw (uniformSimplex n))[fun ω => (remainingTime m ω : ℝ)] -
      (couponLaw (uniformSimplex n))[fun ω => (remainingTime (m + 1) ω : ℝ)] =
    (n : ℝ) / (n - m : ℕ) := by
  have hstep := integral_remainingTime_step hm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnm0 : ((n - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hm)
  have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm.le
  rw [hsub] at hstep ⊢
  field_simp at hstep
  rw [eq_div_iff (sub_ne_zero.mpr (Nat.cast_injective.ne hm.ne'))]
  linarith

/-- Second-moment recurrence for `remainingTime m` under `couponLaw (uniformSimplex n)` when
`m < n`. -/
theorem integral_sq_remainingTime_step {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) :
    ((n - m : ℕ) : ℝ) / n *
        (couponLaw (uniformSimplex n))[fun ω => (remainingTime m ω : ℝ) ^ 2] =
      2 * (couponLaw (uniformSimplex n))[fun ω => (remainingTime m ω : ℝ)] +
        ((n - m : ℕ) : ℝ) / n *
          (couponLaw (uniformSimplex n))[fun ω => (remainingTime (m + 1) ω : ℝ) ^ 2] - 1 := by
  let P := couponLaw (uniformSimplex n)
  have hshift_sq : ∀ j : ℕ,
      (fun ω : ℕ → Fin n => ((remainingTime j ω + 1 : ℕ) : ℝ) ^ 2) =
        fun ω => (remainingTime j ω : ℝ) ^ 2 + 2 * (remainingTime j ω : ℝ) + 1 := by
    intro j
    ext ω
    push_cast
    ring
  have hf_int : ∀ j : ℕ, Integrable (fun ω => ((remainingTime j ω + 1 : ℕ) : ℝ) ^ 2) P := by
    intro j
    rw [hshift_sq j]
    exact ((integrable_sq_remainingTime_uniform j).add
      ((integrable_remainingTime_uniform j).const_mul 2)).add (integrable_const (1 : ℝ))
  have hstep := integral_comp_remainingTime_step hm (fun k : ℕ => (k : ℝ) ^ 2)
    (hf_int m) (hf_int (m + 1))
  have hint_sq : ∀ j : ℕ,
      P[fun ω => ((remainingTime j ω + 1 : ℕ) : ℝ) ^ 2] =
        P[fun ω => (remainingTime j ω : ℝ) ^ 2] +
          2 * P[fun ω => (remainingTime j ω : ℝ)] + 1 := by
    intro j
    have hi0 : Integrable (fun ω : ℕ → Fin n => (remainingTime j ω : ℝ) ^ 2) P :=
      integrable_sq_remainingTime_uniform j
    have hi1 : Integrable (fun ω : ℕ → Fin n => 2 * (remainingTime j ω : ℝ)) P :=
      (integrable_remainingTime_uniform j).const_mul 2
    have hi01 : Integrable
        (fun ω : ℕ → Fin n => (remainingTime j ω : ℝ) ^ 2 + 2 * (remainingTime j ω : ℝ)) P :=
      hi0.add hi1
    rw [hshift_sq j,
      integral_add (f := fun ω => (remainingTime j ω : ℝ) ^ 2 + 2 * (remainingTime j ω : ℝ))
        (g := fun _ => (1 : ℝ)) hi01 (integrable_const (1 : ℝ)),
      integral_add (f := fun ω => (remainingTime j ω : ℝ) ^ 2)
        (g := fun ω => 2 * (remainingTime j ω : ℝ)) hi0 hi1,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hint_sq m, hint_sq (m + 1)] at hstep
  have h1 := integral_remainingTime_step hm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm.le
  rw [hsub] at hstep h1 ⊢
  field_simp at hstep h1 ⊢
  linarith

/-- Second-moment difference recurrence `E[T_m^2] - E[T_{m+1}^2]` for `m < n`. -/
theorem integral_sq_remainingTime_sub {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) :
    (couponLaw (uniformSimplex n))[fun ω => (remainingTime m ω : ℝ) ^ 2] -
      (couponLaw (uniformSimplex n))[fun ω => (remainingTime (m + 1) ω : ℝ) ^ 2] =
    2 * (couponLaw (uniformSimplex n))[fun ω => (remainingTime m ω : ℝ)] *
      ((n : ℝ) / (n - m : ℕ)) - (n : ℝ) / (n - m : ℕ) := by
  have hstep := integral_sq_remainingTime_step hm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnm0 : ((n - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hm)
  field_simp at hstep ⊢
  linarith

/-! ### Telescoping Formulas for Mean, Second Moment, and Variance -/

/-- Telescoped expectation `E[T_{n - m}] = n * H_m` for `m ≤ n`. -/
theorem integral_remainingTime_sub_eq {n : ℕ} [NeZero n] {m : ℕ} (hm : m ≤ n) :
    (couponLaw (uniformSimplex n))[fun ω => (remainingTime (n - m) ω : ℝ)] =
      (n : ℝ) * harmonic m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    have hk : n - (m + 1) < n := Nat.sub_lt (NeZero.pos n) (Nat.succ_pos m)
    have hsucc : n - (m + 1) + 1 = n - m := by omega
    have hden : n - (n - (m + 1)) = m + 1 := by omega
    have hdiff := integral_remainingTime_sub hk
    rw [hsucc, hden, ih hm_le] at hdiff
    have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [harmonic_succ]
      push_cast
      ring
    rw [hharm]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp at hdiff ⊢
    linarith

/-- Closed-form expectation `E[T_0] = n * H_n` via the state recurrence. -/
theorem integral_remainingTime_zero {n : ℕ} [NeZero n] :
    (couponLaw (uniformSimplex n))[fun ω => (remainingTime 0 ω : ℝ)] =
      (n : ℝ) * harmonic n := by
  simpa using integral_remainingTime_sub_eq (n := n) le_rfl

private lemma harmonic_eq_sum_Icc_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    push_cast
    rw [ih, add_comm]

private lemma sum_range_sub_eq_sum_Icc {α : Type*} [AddCommMonoid α] (n : ℕ) (F : ℕ → α) :
    ∑ m ∈ Finset.range n, F (n - m) = ∑ j ∈ Finset.Icc 1 n, F j := by
  have hrefl : ∑ m ∈ Finset.range n, F (n - m) = ∑ m ∈ Finset.range n, F (m + 1) := by
    rw [← Finset.sum_range_reflect (fun m => F (n - m)) n]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m < n := Finset.mem_range.mp hm
    have hidx : n - (n - 1 - m) = m + 1 := by omega
    rw [hidx]
  have himg : (Finset.range n).image (· + 1) = Finset.Icc 1 n := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      omega
    · rintro ⟨hj1, hjn⟩
      exact ⟨j - 1, by omega, by omega⟩
  rw [hrefl, ← himg, Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]

/-- Closed-form second moment `E[T_0^2]` via telescoping the second-moment recurrence. -/
theorem integral_sq_remainingTime_zero {n : ℕ} [NeZero n] :
    (couponLaw (uniformSimplex n))[fun ω => (remainingTime 0 ω : ℝ) ^ 2] =
      2 * (n : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, ((j * k : ℕ) : ℝ)⁻¹) -
        (n : ℝ) * harmonic n := by
  let P := couponLaw (uniformSimplex n)
  let g : ℕ → ℝ := fun m => P[fun ω => (remainingTime m ω : ℝ) ^ 2]
  have htele : ∑ m ∈ Finset.range n, (g m - g (m + 1)) = g 0 - g n :=
    Finset.sum_range_sub' g n
  have hgn : g n = 0 := by
    simp [g]
  rw [hgn, sub_zero] at htele
  have hterm : ∀ m ∈ Finset.range n,
      g m - g (m + 1) =
        2 * (n : ℝ) ^ 2 * (((n - m : ℕ) : ℝ)⁻¹ * (harmonic (n - m) : ℝ)) -
          (n : ℝ) * ((n - m : ℕ) : ℝ)⁻¹ := by
    intro m hm
    have hmn : m < n := Finset.mem_range.mp hm
    have hsub := integral_sq_remainingTime_sub hmn
    have hmean := integral_remainingTime_sub_eq (n := n) (Nat.sub_le n m)
    rw [Nat.sub_sub_self hmn.le] at hmean
    change g m - g (m + 1) = _ at hsub
    rw [hsub, hmean]
    ring
  change g 0 = _
  rw [← htele, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hs1 : (∑ m ∈ Finset.range n, ((n - m : ℕ) : ℝ)⁻¹ * (harmonic (n - m) : ℝ)) =
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, ((j * k : ℕ) : ℝ)⁻¹ := by
    rw [sum_range_sub_eq_sum_Icc n (fun j => (j : ℝ)⁻¹ * (harmonic j : ℝ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [harmonic_eq_sum_Icc_real j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hs2 : (∑ m ∈ Finset.range n, ((n - m : ℕ) : ℝ)⁻¹) = (harmonic n : ℝ) := by
    rw [sum_range_sub_eq_sum_Icc n (fun j => (j : ℝ)⁻¹), harmonic_eq_sum_Icc_real]
  rw [hs1, hs2]

/-- Variance of `remainingTime 0` in double-harmonic form via the state recurrence. -/
theorem variance_remainingTime_zero_recurrence {n : ℕ} [NeZero n] :
    variance (fun ω => (remainingTime 0 ω : ℝ)) (couponLaw (uniformSimplex n)) =
      2 * (n : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, ((j * k : ℕ) : ℝ)⁻¹) -
        (n : ℝ) * harmonic n - ((n : ℝ) * harmonic n) ^ 2 := by
  rw [variance_eq_sub (memLp_remainingTime_uniform 0)]
  change (couponLaw (uniformSimplex n))[fun ω => (remainingTime 0 ω : ℝ) ^ 2] -
    ((couponLaw (uniformSimplex n))[fun ω => (remainingTime 0 ω : ℝ)]) ^ 2 = _
  rw [integral_sq_remainingTime_zero, integral_remainingTime_zero]

/-- Closed-form variance `V(T_0) = n^2 * H_{n,2} - n * H_n` via the state recurrence and
`Harmonic.two_mul_sum_Icc_inv_mul_eq`. -/
theorem variance_remainingTime_zero_eq {n : ℕ} [NeZero n] :
    variance (fun ω => (remainingTime 0 ω : ℝ)) (couponLaw (uniformSimplex n)) =
      (n : ℝ) ^ 2 * genHarmonic n 2 - (n : ℝ) * harmonic n := by
  rw [variance_remainingTime_zero_recurrence]
  have hid := Harmonic.two_mul_sum_Icc_inv_mul_eq n
  have hmul :
      2 * (n : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, ((j * k : ℕ) : ℝ)⁻¹) =
      (n : ℝ) ^ 2 * (genHarmonic n 2 + (harmonic n : ℝ) ^ 2) := by
    rw [← hid]
    ring
  rw [hmul]
  ring

/-! ### Section 3 Sign Erratum Counterexample -/

/-- For `m < n`, the reversed difference `T_{m+1} - T_m` has negative expectation `-n / (n - m)`. -/
lemma integral_remainingTime_reversed_diff {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) :
    (couponLaw (uniformSimplex n))[fun ω =>
      (remainingTime (m + 1) ω : ℝ) - (remainingTime m ω : ℝ)] =
    -((n : ℝ) / (n - m : ℕ)) := by
  rw [integral_sub (integrable_remainingTime_uniform (m + 1))
    (integrable_remainingTime_uniform m)]
  have hsub := integral_remainingTime_sub hm
  linarith

/-- At `n = 2, m = 0`, the reversed difference `T_1 - T_0` has expectation `-1`. -/
lemma integral_remainingTime_one_sub_zero_two :
    (couponLaw (uniformSimplex 2))[fun ω =>
      (remainingTime 1 ω : ℝ) - (remainingTime 0 ω : ℝ)] = -1 := by
  have h := integral_remainingTime_reversed_diff (n := 2) (m := 0) (by decide)
  have hnum : -((2 : ℝ) / ((2 - 0 : ℕ) : ℝ)) = -1 := by norm_num
  exact h.trans hnum

/-- Sign counterexample for reversed remaining-time difference: at `n = 2, m = 0`,
`E[T_1 - T_0] = -1 ≠ 1`, demonstrating that the incremental waiting time is `N_m = T_m - T_{m+1}`
rather than `T_{m+1} - T_m`. -/
theorem remainingTime_reversed_diff_ne :
    (couponLaw (uniformSimplex 2))[fun ω =>
      (remainingTime 1 ω : ℝ) - (remainingTime 0 ω : ℝ)] ≠ 1 := by
  rw [integral_remainingTime_one_sub_zero_two]
  norm_num

end Papers.arxiv_2003_04720
