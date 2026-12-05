module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Boeckenhauer, Elisabet
   Burjons, Fabian Frei, Juraj Hromkovic, Henri Lotze, Peter Rossmanith, "Online Simple Knapsack
   with Reservation Costs", arXiv:2009.14043, https://arxiv.org/abs/2009.14043. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Online Simple Knapsack with Reservation Costs — Core Definitions

This module formalizes the model of the Online Simple Knapsack Problem with Reservation Costs
(`ReserveKP`) from Section 1.2 (Preliminaries) of Boeckenhauer, Burjons, Frei, Hromkovic, Lotze,
and Rossmanith, *Online Simple Knapsack with Reservation Costs* (`arXiv:2009.14043`),
forming the foundation for all upper- and lower-bound proofs.

## Main definitions

* `ValidInstance`: a request sequence `xs : List ℝ` of item sizes in `[0, 1]`.
* `optGain`: the optimal offline simple knapsack packing value `POPT(xs)` for a unit-capacity
  knapsack.
* `Action`: the three irrevocable online decisions (`pack`, `reject`, `reserve`).
* `OnlineAlgorithm`: a deterministic online algorithm for `ReserveKP` with causal decision rule
  `decide : List ℝ → ℝ → Action`, online capacity validity, and step-`n + 1` post-sequence
  selection `finalPick` from reserved items.
* `OnlineAlgorithm.gain`: the gain `t - α * R` achieved by an algorithm on an instance.
* `IsCompetitive`: strict competitive ratio bound `0 < ρ ∧ ∀ xs, ValidInstance xs →
  optGain xs ≤ ρ * A.gain α xs`.
* `OnlineAlgorithm.IsNonrejecting`: algorithms that never reject an item before packing.
* `triggerPackLast`: predicate testing whether some optimal packing includes the final item.

## Main results

* `exists_greedy_packing`: greedy packing from an initial feasible subset with bounded extra items.
* `optGain_perm`: permutation invariance of the optimal offline packing value.
* `OnlineAlgorithm.action_eq_of_take_eq`: causal online prefix-invariance of deterministic
  algorithms.
-/

public section

namespace Papers.arxiv_2009_14043

/-! ### Request Sequences, Packings, and Optimal Offline Gain -/

/-- A valid request sequence for unit-capacity simple knapsack consists of items in `[0, 1]`. -/
def ValidInstance (xs : List ℝ) : Prop :=
  ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1

/-- Characterization of `ValidInstance`. -/
theorem validInstance_iff {xs : List ℝ} :
    ValidInstance xs ↔ ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 := by rfl

/-- Every element of a valid instance is nonnegative. -/
theorem ValidInstance.nonneg {xs : List ℝ} (h : ValidInstance xs) {x : ℝ} (hx : x ∈ xs) :
    0 ≤ x :=
  (h x hx).1

/-- Every element of a valid instance is at most `1`. -/
theorem ValidInstance.le_one {xs : List ℝ} (h : ValidInstance xs) {x : ℝ} (hx : x ∈ xs) :
    x ≤ 1 :=
  (h x hx).2

/-- Indexing into a valid instance yields a nonnegative number. -/
theorem ValidInstance.getElem_nonneg {xs : List ℝ} (h : ValidInstance xs) (i : Fin xs.length) :
    0 ≤ xs[i] :=
  h.nonneg (List.getElem_mem i.isLt)

/-- Indexing into a valid instance yields a number at most `1`. -/
theorem ValidInstance.getElem_le_one {xs : List ℝ} (h : ValidInstance xs) (i : Fin xs.length) :
    xs[i] ≤ 1 :=
  h.le_one (List.getElem_mem i.isLt)

/-- The empty request sequence is valid. -/
@[simp]
theorem validInstance_nil : ValidInstance [] := by
  intro x hx
  simp at hx

/-- Prepending an item in `[0, 1]` preserves validity. -/
theorem validInstance_cons {x : ℝ} {xs : List ℝ} :
    ValidInstance (x :: xs) ↔ (0 ≤ x ∧ x ≤ 1) ∧ ValidInstance xs := by
  simp [ValidInstance]

/-- Any prefix of a valid instance is valid. -/
theorem ValidInstance.take {xs : List ℝ} (h : ValidInstance xs) (k : ℕ) :
    ValidInstance (xs.take k) :=
  fun x hx => h x (List.mem_of_mem_take hx)

/-- Any sublist of a valid instance is valid. -/
theorem ValidInstance.sublist {xs ys : List ℝ} (hsub : xs.Sublist ys) (h : ValidInstance ys) :
    ValidInstance xs :=
  fun x hx => h x (hsub.subset hx)

/-- Any permutation of a valid instance is valid. -/
theorem ValidInstance.perm {xs ys : List ℝ} (hp : xs.Perm ys) (h : ValidInstance xs) :
    ValidInstance ys :=
  fun x hx => h x (hp.mem_iff.mpr hx)

/-- The total size of an index subset `S` of `xs`. -/
def packingSum (xs : List ℝ) (S : Finset (Fin xs.length)) : ℝ :=
  ∑ i ∈ S, xs[i]

/-- Sum formula for `packingSum`. -/
theorem packingSum_eq_sum (xs : List ℝ) (S : Finset (Fin xs.length)) :
    packingSum xs S = ∑ i ∈ S, xs[i] := by rfl

/-- `packingSum` of an `insert` splits off the inserted element when not already present. -/
theorem packingSum_insert (xs : List ℝ) {S : Finset (Fin xs.length)} {i : Fin xs.length}
    (hi : i ∉ S) : packingSum xs (insert i S) = xs[i] + packingSum xs S := by
  simp [packingSum, Finset.sum_insert hi]

/-- `packingSum` splits off an element via `erase`. -/
theorem add_packingSum_erase (xs : List ℝ) {S : Finset (Fin xs.length)} {i : Fin xs.length}
    (hi : i ∈ S) : xs[i] + packingSum xs (S.erase i) = packingSum xs S :=
  Finset.add_sum_erase _ _ hi

/-- `packingSum` of a pair of distinct indices. -/
theorem packingSum_pair (xs : List ℝ) {i j : Fin xs.length} (hne : i ≠ j) :
    packingSum xs {i, j} = xs[i] + xs[j] :=
  Finset.sum_pair hne

/-- The packing sum of the empty subset is `0`. -/
@[simp]
theorem packingSum_empty (xs : List ℝ) : packingSum xs ∅ = 0 := by
  simp [packingSum]

/-- The packing sum of a singleton is the item's size. -/
@[simp]
theorem packingSum_singleton (xs : List ℝ) (i : Fin xs.length) :
    packingSum xs {i} = xs[i] := by
  simp [packingSum]

/-- The packing sum of the full index set equals `xs.sum`. -/
theorem packingSum_univ (xs : List ℝ) : packingSum xs Finset.univ = xs.sum := by
  induction xs with
  | nil => simp [packingSum]
  | cons x xs _ =>
    unfold packingSum
    change ∑ i : Fin (xs.length + 1), (x :: xs)[i.val] = (x :: xs).sum
    rw [Fin.sum_univ_succ]
    simp [List.sum_cons]

/-- For a valid instance, every subset has nonnegative packing sum. -/
theorem packingSum_nonneg {xs : List ℝ} (h : ValidInstance xs) (S : Finset (Fin xs.length)) :
    0 ≤ packingSum xs S :=
  Finset.sum_nonneg fun i _ => h.getElem_nonneg i

/-- Monotonicity of packing sum on valid instances. -/
theorem packingSum_le_of_subset {xs : List ℝ} (h : ValidInstance xs)
    {S T : Finset (Fin xs.length)} (hST : S ⊆ T) :
    packingSum xs S ≤ packingSum xs T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ => h.getElem_nonneg i

/-- Packing sum of a disjoint union is the sum of packing sums. -/
theorem packingSum_union_disjoint (xs : List ℝ) {S T : Finset (Fin xs.length)}
    (hdisj : Disjoint S T) :
    packingSum xs (S ∪ T) = packingSum xs S + packingSum xs T :=
  Finset.sum_union hdisj

/-- A packing `S` is valid if its total size does not exceed unit capacity `1`. -/
def IsValidPacking (xs : List ℝ) (S : Finset (Fin xs.length)) : Prop :=
  packingSum xs S ≤ 1

/-- The finite collection of all valid packings of `xs`. -/
noncomputable def validPackings (xs : List ℝ) : Finset (Finset (Fin xs.length)) := by
  classical
  exact Finset.univ.filter (fun S => packingSum xs S ≤ 1)

/-- Membership in `validPackings`. -/
theorem mem_validPackings {xs : List ℝ} {S : Finset (Fin xs.length)} :
    S ∈ validPackings xs ↔ packingSum xs S ≤ 1 := by
  classical
  simp [validPackings]

/-- The empty packing is always valid, so `validPackings xs` is nonempty. -/
theorem validPackings_nonempty (xs : List ℝ) : (validPackings xs).Nonempty :=
  ⟨∅, mem_validPackings.mpr (by simp)⟩

/-- Optimal offline simple knapsack gain `POPT(xs)` for unit knapsack capacity. -/
noncomputable def optGain (xs : List ℝ) : ℝ :=
  (validPackings xs).sup' (validPackings_nonempty xs) (packingSum xs)

/-- Every valid packing has sum at most `optGain xs`. -/
theorem le_optGain {xs : List ℝ} {S : Finset (Fin xs.length)} (hS : packingSum xs S ≤ 1) :
    packingSum xs S ≤ optGain xs :=
  Finset.le_sup' (packingSum xs) (mem_validPackings.mpr hS)

/-- There exists a valid packing attaining `optGain xs`. -/
theorem exists_optPacking (xs : List ℝ) :
    ∃ S : Finset (Fin xs.length), packingSum xs S ≤ 1 ∧ packingSum xs S = optGain xs := by
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup' (validPackings_nonempty xs) (packingSum xs)
  exact ⟨S, mem_validPackings.mp hS, hEq.symm⟩

/-- `optGain xs` never exceeds the knapsack capacity `1`. -/
theorem optGain_le_one (xs : List ℝ) : optGain xs ≤ 1 :=
  Finset.sup'_le _ _ fun _ hS => mem_validPackings.mp hS

/-- `optGain xs` is always nonnegative. -/
theorem optGain_nonneg (xs : List ℝ) : 0 ≤ optGain xs := by
  simpa using le_optGain (xs := xs) (S := ∅) (by simp)

/-- For a valid instance, `optGain xs` is at most the sum of all items. -/
theorem optGain_le_sum {xs : List ℝ} (h : ValidInstance xs) : optGain xs ≤ xs.sum := by
  obtain ⟨S, _, hEq⟩ := exists_optPacking xs
  rw [← hEq, ← packingSum_univ]
  exact packingSum_le_of_subset h (Finset.subset_univ S)

/-- If all items of a valid instance fit together, `optGain xs = xs.sum`. -/
theorem optGain_eq_sum_of_sum_le_one {xs : List ℝ} (h : ValidInstance xs) (hsum : xs.sum ≤ 1) :
    optGain xs = xs.sum := by
  apply le_antisymm (optGain_le_sum h)
  rw [← packingSum_univ]
  exact le_optGain (by rwa [packingSum_univ])

/-- Every item in a valid instance is a lower bound on `optGain`. -/
theorem getElem_le_optGain {xs : List ℝ} (h : ValidInstance xs) (i : Fin xs.length) :
    xs[i] ≤ optGain xs := by
  simpa using le_optGain (xs := xs) (S := {i}) (by simpa using h.getElem_le_one i)

/-- Every member of a valid instance is a lower bound on `optGain`. -/
theorem mem_le_optGain {xs : List ℝ} (h : ValidInstance xs) {x : ℝ} (hx : x ∈ xs) :
    x ≤ optGain xs := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact getElem_le_optGain h ⟨i, hi⟩

/-- Transport a packing along an equivalence of indices preserving item values. -/
theorem optGain_le_of_equiv {xs ys : List ℝ} (e : Fin xs.length ≃ Fin ys.length)
    (he : ∀ i, ys[e i] = xs[i]) : optGain xs ≤ optGain ys := by
  obtain ⟨S, hS, hEq⟩ := exists_optPacking xs
  let T : Finset (Fin ys.length) := S.map e.toEmbedding
  have hsum : packingSum ys T = packingSum xs S := by
    simp only [packingSum, T, Finset.sum_map, Equiv.coe_toEmbedding]
    exact Finset.sum_congr rfl fun i _ => he i
  rw [← hEq, ← hsum]
  exact le_optGain (hsum.le.trans hS)

private theorem perm_exists_equiv {xs ys : List ℝ} (hp : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i, ys[e i] = xs[i] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := Fin.cases 0 (fun j => (e j).succ)
        invFun := Fin.cases 0 (fun j => (e.symm j).succ)
        left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
        right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
    refine ⟨e', fun i => Fin.cases (by simp [e']) (fun j => ?_) i⟩
    simpa [e'] using he j
  | @swap x y l =>
    let swap01 (i : Fin (y :: x :: l).length) : Fin (x :: y :: l).length :=
      if i.val = 0 then ⟨1, by simp⟩
      else if i.val = 1 then ⟨0, by simp⟩
      else ⟨i.val, by simp⟩
    let swap01' (i : Fin (x :: y :: l).length) : Fin (y :: x :: l).length :=
      if i.val = 0 then ⟨1, by simp⟩
      else if i.val = 1 then ⟨0, by simp⟩
      else ⟨i.val, by simp⟩
    let e' : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      { toFun := swap01
        invFun := swap01'
        left_inv := fun i => by
          apply Fin.ext
          simp only [swap01, swap01']
          split_ifs <;> simp_all
        right_inv := fun i => by
          apply Fin.ext
          simp only [swap01, swap01']
          split_ifs <;> simp_all }
    refine ⟨e', fun i => ?_⟩
    rcases i with ⟨_ | _ | k, hi⟩
    · simp [e', swap01]
    · simp [e', swap01]
    · simp [e', swap01]
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => by simp [he₂ (e₁ i), he₁ i]⟩

/-- `optGain` is invariant under permutations of the request sequence. -/
theorem optGain_perm {xs ys : List ℝ} (hp : xs.Perm ys) : optGain xs = optGain ys := by
  obtain ⟨e, he⟩ := perm_exists_equiv hp
  refine le_antisymm (optGain_le_of_equiv e he) (optGain_le_of_equiv e.symm fun i => ?_)
  have := he (e.symm i)
  simpa using this.symm

/-- Taking a prefix cannot increase `optGain`. -/
theorem optGain_take_le (xs : List ℝ) (k : ℕ) : optGain (xs.take k) ≤ optGain xs := by
  obtain ⟨S, hS, hEq⟩ := exists_optPacking (xs.take k)
  let emb : Fin (xs.take k).length ↪ Fin xs.length :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt (List.length_take_le' k xs)⟩,
      fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let T : Finset (Fin xs.length) := S.map emb
  have hsum : packingSum xs T = packingSum (xs.take k) S := by
    simp only [packingSum, T, Finset.sum_map, emb]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (List.getElem_take (xs := xs) (i := i.val) (j := k) (h := i.isLt)).symm
  rw [← hEq, ← hsum]
  exact le_optGain (hsum.le.trans hS)

/-- Greedy packing lemma: starting from a feasible subset `S₀` and a disjoint pool `U` of items
each of size at most `1 - μ`, if `packingSum xs S₀ + packingSum xs U > 1`, then some subset
`T ⊆ U` yields a feasible packing `S₀ ∪ T` of size strictly greater than `μ`. -/
theorem exists_greedy_packing {xs : List ℝ}
    {S₀ U : Finset (Fin xs.length)} (hdisj : Disjoint S₀ U)
    (hS₀ : packingSum xs S₀ ≤ 1)
    {μ : ℝ} (hU_small : ∀ i ∈ U, xs[i] ≤ 1 - μ)
    (hover : 1 < packingSum xs S₀ + packingSum xs U) :
    ∃ T ⊆ U, packingSum xs (S₀ ∪ T) ≤ 1 ∧ μ < packingSum xs (S₀ ∪ T) := by
  classical
  induction U using Finset.induction_on generalizing S₀ with
  | empty =>
    simp at hover
    linarith
  | @insert a U ha ih =>
    have hdisj' : Disjoint S₀ U := Disjoint.mono_right (Finset.subset_insert a U) hdisj
    have ha_not_S₀ : a ∉ S₀ := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a U)
    have hsum_ins : packingSum xs (insert a U) = xs[a] + packingSum xs U := by
      simp [packingSum, Finset.sum_insert ha]
    by_cases hfit : packingSum xs S₀ + xs[a] ≤ 1
    · have hS₁ : packingSum xs (insert a S₀) ≤ 1 := by
        simpa [packingSum, Finset.sum_insert ha_not_S₀, add_comm] using hfit
      have hdisj₁ : Disjoint (insert a S₀) U := by
        rw [Finset.disjoint_insert_left]
        exact ⟨ha, hdisj'⟩
      have hover₁ : 1 < packingSum xs (insert a S₀) + packingSum xs U := by
        have : packingSum xs (insert a S₀) = xs[a] + packingSum xs S₀ := by
          simp [packingSum, Finset.sum_insert ha_not_S₀]
        linarith
      obtain ⟨T, hTU, hTle, hTgt⟩ := ih hdisj₁ hS₁
        (fun i hi => hU_small i (Finset.mem_insert_of_mem hi)) hover₁
      refine ⟨insert a T, Finset.insert_subset_insert a hTU, ?_, ?_⟩
      · convert hTle using 2
        ext i; simp
      · convert hTgt using 2
        ext i; simp
    · push Not at hfit
      have ha_le : xs[a] ≤ 1 - μ := hU_small a (Finset.mem_insert_self a U)
      exact ⟨∅, Finset.empty_subset _, by simpa using hS₀,
        by simpa using (by linarith : μ < packingSum xs S₀)⟩

/-! ### Online Algorithms and Competitive Ratio for `ReserveKP` -/

/-- The three irrevocable online decisions on an arriving item in `ReserveKP`. -/
inductive Action
  | pack
  | reject
  | reserve
  deriving DecidableEq, Repr

/-- A deterministic online algorithm for `ReserveKP`.

At step `i`, the algorithm chooses `decide (xs.take i) xs[i] ∈ {pack, reject, reserve}` based
strictly on the prefix `xs.take i` and the current item `xs[i]`. After the final item arrives
(step `n + 1`), the algorithm chooses a subset `finalPick xs` of the reserved items that fits
together with the permanently packed items into the unit knapsack. -/
@[ext]
structure OnlineAlgorithm where
  /-- Online decision on the arriving item given the prefix of prior items. -/
  decide : List ℝ → ℝ → Action
  /-- Permanently packed items on any valid instance fit into the unit knapsack. -/
  pack_valid : ∀ xs, ValidInstance xs →
    (∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .pack),
      xs[i]) ≤ 1
  /-- Subset of reserved items packed at step `n + 1`. -/
  finalPick : (xs : List ℝ) → Finset (Fin xs.length)
  /-- Only reserved items may be selected in `finalPick`. -/
  finalPick_subset : ∀ xs, ValidInstance xs →
    finalPick xs ⊆
      Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .reserve)
  /-- Permanently packed items plus `finalPick` fit into the unit knapsack. -/
  finalPick_valid : ∀ xs, ValidInstance xs →
    (∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .pack),
      xs[i]) + (∑ i ∈ finalPick xs, xs[i]) ≤ 1

/-- The action taken by `A` on item `i` of `xs`. -/
def OnlineAlgorithm.action (A : OnlineAlgorithm) (xs : List ℝ) (i : Fin xs.length) : Action :=
  A.decide (xs.take i) xs[i]

/-- Action formula in terms of `decide`. -/
theorem OnlineAlgorithm.action_eq (A : OnlineAlgorithm) (xs : List ℝ) (i : Fin xs.length) :
    A.action xs i = A.decide (xs.take i) xs[i] := by rfl

/-- Online causality: if two instances agree on a prefix of length `k`, then `A` takes the exact
same action at every position `i < k`. -/
theorem OnlineAlgorithm.action_eq_of_take_eq (A : OnlineAlgorithm) {xs ys : List ℝ} {k : ℕ}
    (htake : xs.take k = ys.take k) {i : ℕ} (hi : i < k)
    (hix : i < xs.length) (hiy : i < ys.length) :
    A.action xs ⟨i, hix⟩ = A.action ys ⟨i, hiy⟩ := by
  have htake_i : xs.take i = ys.take i := by
    have h1 : (xs.take k).take i = xs.take i := by rw [List.take_take, Nat.min_eq_left hi.le]
    have h2 : (ys.take k).take i = ys.take i := by rw [List.take_take, Nat.min_eq_left hi.le]
    rw [← h1, ← h2, htake]
  have hget : xs[i] = ys[i] := by
    have h1 : (xs.take k)[i]'(by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hi, hix⟩) = xs[i] :=
      List.getElem_take
    have h2 : (ys.take k)[i]'(by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hi, hiy⟩) = ys[i] :=
      List.getElem_take
    rw [← h1, ← h2]
    congr 1
  simp only [OnlineAlgorithm.action, Fin.getElem_fin, htake_i, hget]

/-- Indices of items permanently packed during the online phase. -/
def OnlineAlgorithm.packedIndices (A : OnlineAlgorithm) (xs : List ℝ) :
    Finset (Fin xs.length) :=
  Finset.univ.filter (fun i : Fin xs.length => A.action xs i = .pack)

/-- Membership in `packedIndices`. -/
theorem OnlineAlgorithm.mem_packedIndices {A : OnlineAlgorithm} {xs : List ℝ}
    {i : Fin xs.length} : i ∈ A.packedIndices xs ↔ A.action xs i = .pack := by
  simp [OnlineAlgorithm.packedIndices]

/-- Indices of items reserved during the online phase. -/
def OnlineAlgorithm.reservedIndices (A : OnlineAlgorithm) (xs : List ℝ) :
    Finset (Fin xs.length) :=
  Finset.univ.filter (fun i : Fin xs.length => A.action xs i = .reserve)

/-- Membership in `reservedIndices`. -/
theorem OnlineAlgorithm.mem_reservedIndices {A : OnlineAlgorithm} {xs : List ℝ}
    {i : Fin xs.length} : i ∈ A.reservedIndices xs ↔ A.action xs i = .reserve := by
  simp [OnlineAlgorithm.reservedIndices]

/-- `finalPick xs` is a subset of `reservedIndices xs` on valid instances. -/
theorem OnlineAlgorithm.finalPick_subset_reservedIndices (A : OnlineAlgorithm) {xs : List ℝ}
    (h : ValidInstance xs) : A.finalPick xs ⊆ A.reservedIndices xs :=
  A.finalPick_subset xs h

/-- `packedIndices` and `reservedIndices` are always disjoint. -/
theorem OnlineAlgorithm.disjoint_packed_reserved (A : OnlineAlgorithm) (xs : List ℝ) :
    Disjoint (A.packedIndices xs) (A.reservedIndices xs) := by
  rw [Finset.disjoint_left]
  intro i hp hr
  simp only [OnlineAlgorithm.packedIndices, OnlineAlgorithm.reservedIndices,
    Finset.mem_filter, Finset.mem_univ, true_and] at hp hr
  rw [hp] at hr
  exact Action.noConfusion hr

/-- Total size `t_n` of items permanently packed during the online phase. -/
def OnlineAlgorithm.packedSum (A : OnlineAlgorithm) (xs : List ℝ) : ℝ :=
  packingSum xs (A.packedIndices xs)

/-- Expansion of `packedSum`. -/
theorem OnlineAlgorithm.packedSum_eq (A : OnlineAlgorithm) (xs : List ℝ) :
    A.packedSum xs = packingSum xs (A.packedIndices xs) := by rfl

/-- Total size `R` of items reserved during the online phase. -/
def OnlineAlgorithm.reservedSum (A : OnlineAlgorithm) (xs : List ℝ) : ℝ :=
  packingSum xs (A.reservedIndices xs)

/-- Expansion of `reservedSum`. -/
theorem OnlineAlgorithm.reservedSum_eq (A : OnlineAlgorithm) (xs : List ℝ) :
    A.reservedSum xs = packingSum xs (A.reservedIndices xs) := by rfl

/-- Final total size `t` packed into the knapsack after step `n + 1`. -/
def OnlineAlgorithm.finalPackedSum (A : OnlineAlgorithm) (xs : List ℝ) : ℝ :=
  A.packedSum xs + packingSum xs (A.finalPick xs)

/-- Expansion of `finalPackedSum`. -/
theorem OnlineAlgorithm.finalPackedSum_eq (A : OnlineAlgorithm) (xs : List ℝ) :
    A.finalPackedSum xs = A.packedSum xs + packingSum xs (A.finalPick xs) := by rfl

/-- The gain `gain_A(xs) = t - α * R` achieved by `A` for reservation factor `α`. -/
def OnlineAlgorithm.gain (A : OnlineAlgorithm) (α : ℝ) (xs : List ℝ) : ℝ :=
  A.finalPackedSum xs - α * A.reservedSum xs

/-- Expansion of `gain`. -/
theorem OnlineAlgorithm.gain_eq (A : OnlineAlgorithm) (α : ℝ) (xs : List ℝ) :
    A.gain α xs = A.finalPackedSum xs - α * A.reservedSum xs := by rfl

/-- The final packed size never exceeds `1` on a valid instance. -/
theorem OnlineAlgorithm.finalPackedSum_le_one (A : OnlineAlgorithm) {xs : List ℝ}
    (h : ValidInstance xs) : A.finalPackedSum xs ≤ 1 :=
  A.finalPick_valid xs h

/-- The union of online-packed and finally-picked reserved items is a valid packing whose sum
equals `A.finalPackedSum xs`. -/
theorem OnlineAlgorithm.finalPackedSum_eq_union (A : OnlineAlgorithm) {xs : List ℝ}
    (h : ValidInstance xs) :
    A.finalPackedSum xs = packingSum xs (A.packedIndices xs ∪ A.finalPick xs) := by
  have hdisj : Disjoint (A.packedIndices xs) (A.finalPick xs) :=
    Disjoint.mono_right (A.finalPick_subset xs h) (A.disjoint_packed_reserved xs)
  rw [packingSum_union_disjoint xs hdisj]
  rfl

/-- Every `gain` is bounded above by `1 - α * R`. -/
theorem OnlineAlgorithm.gain_le_one_sub (A : OnlineAlgorithm) (α : ℝ) {xs : List ℝ}
    (h : ValidInstance xs) : A.gain α xs ≤ 1 - α * A.reservedSum xs := by
  unfold OnlineAlgorithm.gain
  linarith [A.finalPackedSum_le_one h]

/-- Every `gain` is bounded above by `optGain xs - α * R`. -/
theorem OnlineAlgorithm.gain_le_optGain_sub (A : OnlineAlgorithm) (α : ℝ) {xs : List ℝ}
    (h : ValidInstance xs) : A.gain α xs ≤ optGain xs - α * A.reservedSum xs := by
  unfold OnlineAlgorithm.gain
  have hle : A.finalPackedSum xs ≤ optGain xs := by
    rw [A.finalPackedSum_eq_union h]
    exact le_optGain (by rw [← A.finalPackedSum_eq_union h]; exact A.finalPackedSum_le_one h)
  linarith

/-- Strict competitive ratio: `A` achieves competitive ratio at most `ρ` for reservation factor
`α` iff `0 < ρ` and `optGain xs ≤ ρ * A.gain α xs` for every valid request sequence `xs`. -/
def IsCompetitive (α : ℝ) (A : OnlineAlgorithm) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ xs, ValidInstance xs → optGain xs ≤ ρ * A.gain α xs

/-- Characterization of `IsCompetitive`. -/
theorem isCompetitive_iff {α ρ : ℝ} {A : OnlineAlgorithm} :
    IsCompetitive α A ρ ↔ 0 < ρ ∧ ∀ xs, ValidInstance xs → optGain xs ≤ ρ * A.gain α xs :=
  Iff.rfl

/-- If `A` is `ρ`-competitive and `ρ ≤ ρ'`, then `A` is `ρ'`-competitive. -/
theorem IsCompetitive.mono {α ρ ρ' : ℝ} {A : OnlineAlgorithm} (h : IsCompetitive α A ρ)
    (hle : ρ ≤ ρ') : IsCompetitive α A ρ' := by
  refine ⟨lt_of_lt_of_le h.1 hle, fun xs hxs => ?_⟩
  have hgain_nonneg : 0 ≤ A.gain α xs := by
    have h0 := optGain_nonneg xs
    have h1 := h.2 xs hxs
    nlinarith [h.1]
  exact (h.2 xs hxs).trans (mul_le_mul_of_nonneg_right hle hgain_nonneg)

/-- On any valid instance with positive offline optimum, `IsCompetitive` gives the ratio bound
`optGain xs / A.gain α xs ≤ ρ` with strictly positive algorithm gain. -/
theorem IsCompetitive.div_le {α ρ : ℝ} {A : OnlineAlgorithm} (h : IsCompetitive α A ρ)
    {xs : List ℝ} (hxs : ValidInstance xs) (hpos : 0 < optGain xs) :
    0 < A.gain α xs ∧ optGain xs / A.gain α xs ≤ ρ := by
  have h1 := h.2 xs hxs
  have hg : 0 < A.gain α xs := by nlinarith [h.1]
  exact ⟨hg, (div_le_iff₀ hg).mpr h1⟩

/-- Every competitive ratio is at least `1` when `0 ≤ α`. -/
theorem IsCompetitive.one_le {α ρ : ℝ} {A : OnlineAlgorithm} (hα : 0 ≤ α)
    (h : IsCompetitive α A ρ) : 1 ≤ ρ := by
  have hval : ValidInstance [1] := validInstance_cons.mpr ⟨⟨by norm_num, le_rfl⟩, validInstance_nil⟩
  have hopt : optGain [1] = 1 := by
    rw [optGain_eq_sum_of_sum_le_one hval (by simp)]
    simp
  have hgain : A.gain α [1] ≤ 1 := by
    have h1 := A.gain_le_one_sub α hval
    have hR : 0 ≤ A.reservedSum [1] := packingSum_nonneg hval _
    nlinarith
  have h2 := h.2 [1] hval
  rw [hopt] at h2
  nlinarith [h.1]

/-- A deterministic online algorithm is *nonrejecting* if it never rejects an item before
permanently packing an item into the knapsack (`main.tex:1544`). -/
def OnlineAlgorithm.IsNonrejecting (A : OnlineAlgorithm) : Prop :=
  ∀ (xs : List ℝ), ValidInstance xs →
    ∀ (i : Fin xs.length),
      (∀ (j : Fin xs.length), j < i → A.action xs j ≠ .pack) →
      A.action xs i ≠ .reject

/-- Characterization of `IsNonrejecting`. -/
theorem OnlineAlgorithm.isNonrejecting_iff {A : OnlineAlgorithm} :
    A.IsNonrejecting ↔
      ∀ (xs : List ℝ), ValidInstance xs →
        ∀ (i : Fin xs.length),
          (∀ (j : Fin xs.length), j < i → A.action xs j ≠ .pack) →
          A.action xs i ≠ .reject := by rfl

/-- Convenience constructor: given any valid online decision rule `decide`, automatically select
an optimal fitting subset of reserved items at step `n + 1`. -/
noncomputable def OnlineAlgorithm.withOptimalFinal
    (decide : List ℝ → ℝ → Action)
    (pack_valid : ∀ xs, ValidInstance xs →
      (∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .pack),
        xs[i]) ≤ 1) : OnlineAlgorithm := by
  classical
  let packed (xs : List ℝ) : Finset (Fin xs.length) :=
    Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .pack)
  let reserved (xs : List ℝ) : Finset (Fin xs.length) :=
    Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .reserve)
  let cands (xs : List ℝ) : Finset (Finset (Fin xs.length)) :=
    Finset.univ.filter (fun S => S ⊆ reserved xs ∧
      packingSum xs (packed xs) + packingSum xs S ≤ 1)
  have hne : ∀ xs, ValidInstance xs → (cands xs).Nonempty := by
    intro xs hxs
    refine ⟨∅, ?_⟩
    simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and, Finset.empty_subset,
      packingSum_empty, add_zero]
    exact pack_valid xs hxs
  let pick (xs : List ℝ) : Finset (Fin xs.length) :=
    if h : ValidInstance xs then
      (Finset.exists_mem_eq_sup' (hne xs h) (packingSum xs)).choose
    else ∅
  refine
    { decide := decide
      pack_valid := pack_valid
      finalPick := pick
      finalPick_subset := ?_
      finalPick_valid := ?_ }
  · intro xs hxs
    simp only [pick, hxs, ↓reduceDIte]
    have hmem := (Finset.exists_mem_eq_sup' (hne xs hxs) (packingSum xs)).choose_spec.1
    exact (Finset.mem_filter.mp hmem).2.1
  · intro xs hxs
    simp only [pick, hxs, ↓reduceDIte]
    have hmem := (Finset.exists_mem_eq_sup' (hne xs hxs) (packingSum xs)).choose_spec.1
    exact (Finset.mem_filter.mp hmem).2.2

/-- Action of `withOptimalFinal` equals the underlying `decide` function. -/
theorem OnlineAlgorithm.action_withOptimalFinal
    (decide : List ℝ → ℝ → Action)
    (pack_valid : ∀ xs, ValidInstance xs →
      (∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .pack),
        xs[i]) ≤ 1)
    (xs : List ℝ) (i : Fin xs.length) :
    (OnlineAlgorithm.withOptimalFinal decide pack_valid).action xs i =
      decide (xs.take i) xs[i] := by rfl

/-- `withOptimalFinal` achieves at least the packing sum of any valid subset of reserved items. -/
theorem OnlineAlgorithm.le_finalPick_withOptimalFinal
    (decide : List ℝ → ℝ → Action)
    (pack_valid : ∀ xs, ValidInstance xs →
      (∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .pack),
        xs[i]) ≤ 1)
    {xs : List ℝ} (hxs : ValidInstance xs)
    {S : Finset (Fin xs.length)}
    (hS_sub : S ⊆ (OnlineAlgorithm.withOptimalFinal decide pack_valid).reservedIndices xs)
    (hS_fit : (OnlineAlgorithm.withOptimalFinal decide pack_valid).packedSum xs +
      packingSum xs S ≤ 1) :
    packingSum xs S ≤
      packingSum xs ((OnlineAlgorithm.withOptimalFinal decide pack_valid).finalPick xs) := by
  classical
  dsimp only [OnlineAlgorithm.withOptimalFinal, OnlineAlgorithm.reservedIndices,
    OnlineAlgorithm.packedSum, OnlineAlgorithm.action] at hS_sub hS_fit ⊢
  simp only [hxs, ↓reduceDIte]
  set packed := Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .pack)
  set reserved := Finset.univ.filter (fun i : Fin xs.length => decide (xs.take i) xs[i] = .reserve)
  set cands := Finset.univ.filter (fun T => T ⊆ reserved ∧
    packingSum xs packed + packingSum xs T ≤ 1)
  have hne : cands.Nonempty := ⟨∅, by
    simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and, Finset.empty_subset,
      packingSum_empty, add_zero]
    exact pack_valid xs hxs⟩
  have hspec := (Finset.exists_mem_eq_sup' hne (packingSum xs)).choose_spec.2
  rw [← hspec]
  exact Finset.le_sup' (packingSum xs) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_sub, hS_fit⟩)

/-- For a prefix `xs` of length `k + 1`, `triggerPackLast` tests whether there exists an optimal
packing of `xs` that includes the last item `x_k`. -/
def triggerPackLast (xs : List ℝ) : Prop :=
  ∃ S : Finset (Fin xs.length),
    (∃ h : 0 < xs.length, ⟨xs.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ∈ S) ∧
    packingSum xs S ≤ 1 ∧ packingSum xs S = optGain xs

/-- Characterization of `triggerPackLast`. -/
theorem triggerPackLast_iff {xs : List ℝ} :
    triggerPackLast xs ↔
      ∃ S : Finset (Fin xs.length),
        (∃ h : 0 < xs.length, ⟨xs.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ∈ S) ∧
        packingSum xs S ≤ 1 ∧ packingSum xs S = optGain xs := by rfl

end Papers.arxiv_2009_14043
