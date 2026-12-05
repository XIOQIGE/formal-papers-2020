module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Fisman, Hadar Frenkel, Sandra Zilles,
   "On the Complexity of Symbolic Finite-State Automata", arXiv:2011.05389,
   https://arxiv.org/abs/2011.05389. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05389.MonotonicExamples
public import Papers.arxiv_2011_05389.NeatClosure
import Mathlib.Tactic.FinCases

/-!
# Product and Completion Complexity Over Monotonic Algebras (§5.2.2)

This module formalizes Lemmas `lemma:product monotonic` (`main.tex:583-593`) and
`lemma:complete_monotonic` (`main.tex:596-607`) of `arXiv:2011.05389`:

1. **Counterexample to the general `2(m₁ + m₂)` bound in Lemma `lemma:product monotonic`**:
   `prodCE1` and `prodCE2` are deterministic, complete, feasible, normalized SFAs over
   `natIntervalAlgebra` with `m₁ = m₂ = 6` (`prodCE2` is even atomic-neat), yet their feasible
   product `(prodCE1.inter prodCE2).toFeasible` has out-degree at least `26 > 24 = 2(m₁ + m₂)`
   at `(0, 0)` with 26 distinct target states (`product_monotonic_general_counterexample`).
2. **Sharp repaired product bounds**:
   - Combinatorial sweep-line lemma `card_overlapping_pairs_le`: two families `S₁, S₂` of
     pairwise-disjoint half-open intervals in any linear order have at most `|S₁| + |S₂|`
     overlapping pairs.
   - `product_monotonic_neat_outDegree`: for **neat** deterministic SFAs `M₁, M₂` over any
     `MonotonicAlgebra`, the feasible product `((M₁.product M₂ acc).toFeasible)` has
     `maxOutDegree ≤ M₁.maxOutDegree + M₂.maxOutDegree`.
   - `product_monotonic_general_outDegree`: for **general** deterministic SFAs `M₁, M₂`,
     neatening via `SFA.toNeatMonotonic` yields an equivalent feasible deterministic neat product
     with `maxOutDegree ≤ M₁.maxOutDegree * M₁.maxPredSize + M₂.maxOutDegree * M₂.maxPredSize`.
3. **Completion over monotonic algebras (Lemma `lemma:complete_monotonic`, `main.tex:596-607`)**:
   `SFA.completeMonotonic` completes any SFA over a monotonic algebra using canonical interval
   complements, preserving language, determinism, and atomic-neatness (for atomic-neat inputs),
   adding `1` sink state and at most `M.outDegree q + 1 ≤ M.maxOutDegree + 1` new transitions
   from each original state `q` when `M` is neat (`lemma_complete_monotonic`).
-/

public section

namespace Papers.arxiv_2011_05389

/-! ### Part 1: Counterexample to `2(m₁ + m₂)` for General Deterministic Monotonic SFAs -/

section ProductCounterexample

/-- Helper: half-open interval formula `[a, b)` over `natIntervalAlgebra`. -/
private def natIcoF (a b : ℕ) (h : a < b) : BoolFormula (IntervalAtom (WithTop ℕ)) :=
  .atom ⟨(a : WithTop ℕ), (b : WithTop ℕ), Nat.cast_lt.mpr h⟩

/-- Helper: ray interval formula `[a, ∞)` over `natIntervalAlgebra`. -/
private def natIciF (a : ℕ) : BoolFormula (IntervalAtom (WithTop ℕ)) :=
  .atom ⟨(a : WithTop ℕ), ⊤, WithTop.coe_lt_top a⟩

private theorem mem_denote_natIcoF {a b : ℕ} (h : a < b) (n : ℕ) :
    n ∈ natIntervalAlgebra.toEBA.denote (natIcoF a b h) ↔ a ≤ n ∧ n < b := by
  simp [natIcoF, MonotonicAlgebra.mem_intervalDenote]

private theorem mem_denote_natIciF (a n : ℕ) :
    n ∈ natIntervalAlgebra.toEBA.denote (natIciF a) ↔ a ≤ n := by
  simp [natIciF, MonotonicAlgebra.mem_intervalDenote]

/-- Predicates out of state `0` in `prodCE1`: residue classes `n % 5 = i` on `[0, 25)` for
`i < 5`, and `[25, ∞)` for `i = 5`. -/
def prodCE1Pred (i : Fin 6) : BoolFormula (IntervalAtom (WithTop ℕ)) :=
  if hi : i.val < 5 then
    BoolFormula.disjList ((List.finRange 5).map (fun j : Fin 5 ↦
      natIcoF (5 * j.val + i.val) (5 * j.val + i.val + 1) (by omega)))
  else
    natIciF 25

/-- Predicates out of state `0` in `prodCE2`: blocks `[5j, 5j + 5)` for `j < 5`, and `[25, ∞)`
for `j = 5` (all single atomic intervals). -/
def prodCE2Pred (j : Fin 6) : BoolFormula (IntervalAtom (WithTop ℕ)) :=
  if hj : j.val < 5 then
    natIcoF (5 * j.val) (5 * j.val + 5) (by omega)
  else
    natIciF 25

private theorem mem_denote_prodCE1Pred (i : Fin 6) (n : ℕ) :
    n ∈ natIntervalAlgebra.toEBA.denote (prodCE1Pred i) ↔
      (i.val < 5 ∧ n < 25 ∧ n % 5 = i.val) ∨ (i.val = 5 ∧ 25 ≤ n) := by
  unfold prodCE1Pred
  split_ifs with hi
  · rw [MonotonicAlgebra.toEBA_denote, BoolFormula.mem_denote_disjList]
    simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hd⟩
      rw [← MonotonicAlgebra.toEBA_denote] at hd
      have hd' : 5 * j.val + i.val ≤ n ∧ n < 5 * j.val + i.val + 1 :=
        (mem_denote_natIcoF (by omega) n).mp hd
      refine Or.inl ⟨hi, by omega, by omega⟩
    · rintro (⟨_, h25, hmod⟩ | ⟨h5, _⟩)
      · refine ⟨natIcoF (5 * (n / 5) + i.val) (5 * (n / 5) + i.val + 1) (by omega),
          ⟨⟨n / 5, by omega⟩, rfl⟩, ?_⟩
        rw [← MonotonicAlgebra.toEBA_denote]
        exact (mem_denote_natIcoF (by omega) n).mpr ⟨by omega, by omega⟩
      · omega
  · have hi5 : i.val = 5 := by omega
    rw [mem_denote_natIciF]
    constructor
    · intro h; exact Or.inr ⟨hi5, h⟩
    · rintro (⟨hlt, _, _⟩ | ⟨_, h25⟩)
      · omega
      · exact h25

private theorem mem_denote_prodCE2Pred (j : Fin 6) (n : ℕ) :
    n ∈ natIntervalAlgebra.toEBA.denote (prodCE2Pred j) ↔
      (j.val < 5 ∧ n < 25 ∧ n / 5 = j.val) ∨ (j.val = 5 ∧ 25 ≤ n) := by
  unfold prodCE2Pred
  split_ifs with hj
  · rw [mem_denote_natIcoF]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨hj, by omega, by omega⟩
    · rintro (⟨_, h25, hdiv⟩ | ⟨h5, _⟩)
      · omega
      · omega
  · have hj5 : j.val = 5 := by omega
    rw [mem_denote_natIciF]
    constructor
    · intro h; exact Or.inr ⟨hj5, h⟩
    · rintro (⟨hlt, _, _⟩ | ⟨_, h25⟩)
      · omega
      · exact h25

/-- First 6-state deterministic, complete, feasible, normalized SFA over `natIntervalAlgebra`
with `maxOutDegree = 6`. -/
def prodCE1 : SFA natIntervalAlgebra.toEBA (Fin 6) where
  start := 0
  transitions :=
    (Finset.univ.image (fun i : Fin 6 ↦ Transition.mk 0 (prodCE1Pred i) i)) ∪
    ((Finset.univ.filter (fun q : Fin 6 ↦ q ≠ 0)).image (fun q ↦ Transition.mk q (natIciF 0) q))
  accept := Finset.univ

/-- Second 6-state deterministic, complete, feasible, normalized, atomic-neat SFA over
`natIntervalAlgebra` with `maxOutDegree = 6`. -/
def prodCE2 : SFA natIntervalAlgebra.toEBA (Fin 6) where
  start := 0
  transitions :=
    (Finset.univ.image (fun j : Fin 6 ↦ Transition.mk 0 (prodCE2Pred j) j)) ∪
    ((Finset.univ.filter (fun q : Fin 6 ↦ q ≠ 0)).image (fun q ↦ Transition.mk q (natIciF 0) q))
  accept := Finset.univ

/-- Properties and exact out-degree (`6`) of `prodCE1`. -/
theorem prodCE1_properties :
    prodCE1.IsDeterministic ∧ prodCE1.IsComplete ∧ prodCE1.IsFeasible ∧
    prodCE1.IsNormalized ∧ prodCE1.maxOutDegree = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc n hn₁ hn₂
    simp only [prodCE1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at ht₁ ht₂
    rcases ht₁ with ⟨i₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩ <;> rcases ht₂ with ⟨i₂, rfl⟩ | ⟨q₂, hq₂, rfl⟩
    · rw [mem_denote_prodCE1Pred] at hn₁ hn₂
      have hi : i₁ = i₂ := by
        apply Fin.ext
        rcases hn₁ with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hn₂ with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
      subst hi; rfl
    · exact absurd hsrc.symm hq₂
    · exact absurd hsrc hq₁
    · dsimp only at hsrc; subst hsrc; rfl
  · rw [SFA.isComplete_iff]
    intro q n
    by_cases hq : q = 0
    · subst hq
      let i : Fin 6 := if h : n < 25 then ⟨n % 5, by omega⟩ else 5
      refine ⟨⟨0, prodCE1Pred i, i⟩, ?_, rfl, ?_⟩
      · simp only [prodCE1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl ⟨i, rfl⟩
      · rw [mem_denote_prodCE1Pred]
        dsimp only [i]
        split_ifs with h25
        · exact Or.inl ⟨by dsimp; omega, h25, rfl⟩
        · exact Or.inr ⟨rfl, by omega⟩
    · refine ⟨⟨q, natIciF 0, q⟩, ?_, rfl, (mem_denote_natIciF 0 n).mpr (Nat.zero_le n)⟩
      simp only [prodCE1, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨q, hq, rfl⟩
  · rw [SFA.isFeasible_iff]
    intro t ht
    simp only [prodCE1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at ht
    rcases ht with ⟨i, rfl⟩ | ⟨q, _, rfl⟩
    · by_cases hi : i.val < 5
      · exact ⟨i.val, (mem_denote_prodCE1Pred i i.val).mpr (Or.inl ⟨hi, by omega, by omega⟩)⟩
      · exact ⟨25, (mem_denote_prodCE1Pred i 25).mpr (Or.inr ⟨by omega, le_rfl⟩)⟩
    · exact ⟨0, (mem_denote_natIciF 0 0).mpr le_rfl⟩
  · rw [SFA.isNormalized_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc hdst
    simp only [prodCE1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at ht₁ ht₂
    rcases ht₁ with ⟨i₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩ <;> rcases ht₂ with ⟨i₂, rfl⟩ | ⟨q₂, hq₂, rfl⟩
    · dsimp only at hdst; subst hdst; rfl
    · exact absurd hsrc.symm hq₂
    · exact absurd hsrc hq₁
    · dsimp only at hsrc; subst hsrc; rfl
  · apply le_antisymm
    · rw [SFA.maxOutDegree_le_iff]
      intro q
      rw [SFA.outDegree_eq]
      by_cases hq : q = 0
      · subst hq
        have hsub : prodCE1.outTransitions 0 ⊆
            Finset.univ.image (fun i : Fin 6 ↦ Transition.mk 0 (prodCE1Pred i) i) := by
          intro t ht
          simp only [SFA.mem_outTransitions, prodCE1, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_filter] at ht ⊢
          rcases ht with ⟨⟨i, rfl⟩ | ⟨q', hq', rfl⟩, hsrc⟩
          · exact ⟨i, rfl⟩
          · exact absurd hsrc hq'
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
      · have hsub : prodCE1.outTransitions q ⊆ {Transition.mk q (natIciF 0) q} := by
          intro t ht
          simp only [SFA.mem_outTransitions, prodCE1, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_singleton] at ht ⊢
          rcases ht with ⟨⟨i, rfl⟩ | ⟨q', _, rfl⟩, hsrc⟩
          · exact absurd hsrc.symm hq
          · dsimp only at hsrc; subst hsrc; rfl
        exact le_trans (Finset.card_le_card hsub) (by simp)
    · have h0 : 6 ≤ prodCE1.outDegree 0 := by
        rw [SFA.outDegree_eq]
        have hinj : Function.Injective (fun i : Fin 6 ↦ Transition.mk 0 (prodCE1Pred i) i) := by
          intro i₁ i₂ h; exact congrArg Transition.dst h
        have hsub : Finset.univ.image (fun i : Fin 6 ↦ Transition.mk 0 (prodCE1Pred i) i) ⊆
            prodCE1.outTransitions 0 := by
          intro t ht
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
          rw [SFA.mem_outTransitions]
          refine ⟨?_, rfl⟩
          simp only [prodCE1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inl ⟨i, rfl⟩
        calc 6 = (Finset.univ : Finset (Fin 6)).card := by simp
          _ = (Finset.univ.image (fun i : Fin 6 ↦ Transition.mk 0 (prodCE1Pred i) i)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (prodCE1.outTransitions 0).card := Finset.card_le_card hsub
      exact le_trans h0 (prodCE1.outDegree_le_maxOutDegree 0)

/-- Properties and exact out-degree (`6`) of `prodCE2` (which is additionally atomic-neat). -/
theorem prodCE2_properties :
    prodCE2.IsDeterministic ∧ prodCE2.IsComplete ∧ prodCE2.IsFeasible ∧
    prodCE2.IsNormalized ∧ prodCE2.IsAtomicNeat ∧ prodCE2.maxOutDegree = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc n hn₁ hn₂
    simp only [prodCE2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at ht₁ ht₂
    rcases ht₁ with ⟨j₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩ <;> rcases ht₂ with ⟨j₂, rfl⟩ | ⟨q₂, hq₂, rfl⟩
    · rw [mem_denote_prodCE2Pred] at hn₁ hn₂
      have hj : j₁ = j₂ := by
        apply Fin.ext
        rcases hn₁ with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hn₂ with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
      subst hj; rfl
    · exact absurd hsrc.symm hq₂
    · exact absurd hsrc hq₁
    · dsimp only at hsrc; subst hsrc; rfl
  · rw [SFA.isComplete_iff]
    intro q n
    by_cases hq : q = 0
    · subst hq
      let j : Fin 6 := if h : n < 25 then ⟨n / 5, by omega⟩ else 5
      refine ⟨⟨0, prodCE2Pred j, j⟩, ?_, rfl, ?_⟩
      · simp only [prodCE2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl ⟨j, rfl⟩
      · rw [mem_denote_prodCE2Pred]
        dsimp only [j]
        split_ifs with h25
        · exact Or.inl ⟨by dsimp; omega, h25, rfl⟩
        · exact Or.inr ⟨rfl, by omega⟩
    · refine ⟨⟨q, natIciF 0, q⟩, ?_, rfl, (mem_denote_natIciF 0 n).mpr (Nat.zero_le n)⟩
      simp only [prodCE2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨q, hq, rfl⟩
  · rw [SFA.isFeasible_iff]
    intro t ht
    simp only [prodCE2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at ht
    rcases ht with ⟨j, rfl⟩ | ⟨q, _, rfl⟩
    · by_cases hj : j.val < 5
      · exact ⟨5 * j.val,
          (mem_denote_prodCE2Pred j (5 * j.val)).mpr (Or.inl ⟨hj, by omega, by omega⟩)⟩
      · exact ⟨25, (mem_denote_prodCE2Pred j 25).mpr (Or.inr ⟨by omega, le_rfl⟩)⟩
    · exact ⟨0, (mem_denote_natIciF 0 0).mpr le_rfl⟩
  · rw [SFA.isNormalized_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc hdst
    simp only [prodCE2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at ht₁ ht₂
    rcases ht₁ with ⟨j₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩ <;> rcases ht₂ with ⟨j₂, rfl⟩ | ⟨q₂, hq₂, rfl⟩
    · dsimp only at hdst; subst hdst; rfl
    · exact absurd hsrc.symm hq₂
    · exact absurd hsrc hq₁
    · dsimp only at hsrc; subst hsrc; rfl
  · rw [SFA.isAtomicNeat_iff]
    intro t ht
    simp only [prodCE2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at ht
    rcases ht with ⟨j, rfl⟩ | ⟨q, _, rfl⟩
    · dsimp only [prodCE2Pred]
      split_ifs
      · exact .atom _
      · exact .atom _
    · exact .atom _
  · apply le_antisymm
    · rw [SFA.maxOutDegree_le_iff]
      intro q
      rw [SFA.outDegree_eq]
      by_cases hq : q = 0
      · subst hq
        have hsub : prodCE2.outTransitions 0 ⊆
            Finset.univ.image (fun j : Fin 6 ↦ Transition.mk 0 (prodCE2Pred j) j) := by
          intro t ht
          simp only [SFA.mem_outTransitions, prodCE2, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_filter] at ht ⊢
          rcases ht with ⟨⟨j, rfl⟩ | ⟨q', hq', rfl⟩, hsrc⟩
          · exact ⟨j, rfl⟩
          · exact absurd hsrc hq'
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
      · have hsub : prodCE2.outTransitions q ⊆ {Transition.mk q (natIciF 0) q} := by
          intro t ht
          simp only [SFA.mem_outTransitions, prodCE2, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_singleton] at ht ⊢
          rcases ht with ⟨⟨j, rfl⟩ | ⟨q', _, rfl⟩, hsrc⟩
          · exact absurd hsrc.symm hq
          · dsimp only at hsrc; subst hsrc; rfl
        exact le_trans (Finset.card_le_card hsub) (by simp)
    · have h0 : 6 ≤ prodCE2.outDegree 0 := by
        rw [SFA.outDegree_eq]
        have hinj : Function.Injective (fun j : Fin 6 ↦ Transition.mk 0 (prodCE2Pred j) j) := by
          intro j₁ j₂ h; exact congrArg Transition.dst h
        have hsub : Finset.univ.image (fun j : Fin 6 ↦ Transition.mk 0 (prodCE2Pred j) j) ⊆
            prodCE2.outTransitions 0 := by
          intro t ht
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
          rw [SFA.mem_outTransitions]
          refine ⟨?_, rfl⟩
          simp only [prodCE2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inl ⟨j, rfl⟩
        calc 6 = (Finset.univ : Finset (Fin 6)).card := by simp
          _ = (Finset.univ.image (fun j : Fin 6 ↦ Transition.mk 0 (prodCE2Pred j) j)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (prodCE2.outTransitions 0).card := Finset.card_le_card hsub
      exact le_trans h0 (prodCE2.outDegree_le_maxOutDegree 0)

/-- Counterexample to Lemma `lemma:product monotonic` (`main.tex:583-593`) for general
deterministic SFAs over a monotonic algebra: both `prodCE1` and `prodCE2` are deterministic,
complete, feasible, and normalized with `m₁ = m₂ = 6`, yet their feasible product
`(prodCE1.inter prodCE2).toFeasible` has out-degree at least `26 > 24 = 2 * (m₁ + m₂)`. -/
theorem product_monotonic_general_counterexample :
    prodCE1.IsDeterministic ∧ prodCE1.IsComplete ∧ prodCE1.IsFeasible ∧ prodCE1.IsNormalized ∧
    prodCE2.IsDeterministic ∧ prodCE2.IsComplete ∧ prodCE2.IsFeasible ∧ prodCE2.IsNormalized ∧
    prodCE2.IsAtomicNeat ∧
    26 ≤ (prodCE1.inter prodCE2).toFeasible.maxOutDegree ∧
    2 * (prodCE1.maxOutDegree + prodCE2.maxOutDegree) <
      (prodCE1.inter prodCE2).toFeasible.maxOutDegree := by
  have h1 := prodCE1_properties
  have h2 := prodCE2_properties
  let idx : Fin 26 → Fin 6 × Fin 6 := fun k ↦
    if h : k.val < 25 then (⟨k.val % 5, by omega⟩, ⟨k.val / 5, by omega⟩) else (5, 5)
  let mkTr : Fin 26 → Transition (Fin 6 × Fin 6) (BoolFormula (IntervalAtom (WithTop ℕ))) :=
    fun k ↦
      ⟨(0, 0), natIntervalAlgebra.toEBA.and (prodCE1Pred (idx k).1) (prodCE2Pred (idx k).2), idx k⟩
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ h
    apply Fin.ext
    dsimp only [idx] at h
    split_ifs at h with h1' h2' h2'
    · have hfst : k₁.val % 5 = k₂.val % 5 := congrArg (fun p ↦ p.1.val) h
      have hsnd : k₁.val / 5 = k₂.val / 5 := congrArg (fun p ↦ p.2.val) h
      omega
    · have := congrArg (fun p ↦ p.1.val) h; dsimp at this; omega
    · have := congrArg (fun p ↦ p.1.val) h; dsimp at this; omega
    · omega
  have hmk_inj : Function.Injective mkTr := fun k₁ k₂ h ↦ hidx_inj (congrArg Transition.dst h)
  have hmk_mem :
      ∀ k : Fin 26, mkTr k ∈ (prodCE1.inter prodCE2).toFeasible.outTransitions (0, 0) := by
    intro k
    rw [SFA.mem_outTransitions]
    refine ⟨(SFA.mem_toFeasible_transitions _ _).mpr ⟨?_, ?_⟩, rfl⟩
    · rw [SFA.inter_transitions, SFA.product_transitions, Finset.mem_image]
      refine ⟨(⟨0, prodCE1Pred (idx k).1, (idx k).1⟩, ⟨0, prodCE2Pred (idx k).2, (idx k).2⟩),
        Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · simp only [prodCE1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl ⟨(idx k).1, rfl⟩
      · simp only [prodCE2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl ⟨(idx k).2, rfl⟩
    · refine ⟨k.val, ?_⟩
      simp only [mkTr, EffectiveBooleanAlgebra.denote_and, Set.mem_inter_iff,
        mem_denote_prodCE1Pred, mem_denote_prodCE2Pred]
      dsimp only [idx]
      split_ifs with hk
      · exact ⟨Or.inl ⟨by dsimp; omega, hk, rfl⟩, Or.inl ⟨by dsimp; omega, hk, rfl⟩⟩
      · exact ⟨Or.inr ⟨rfl, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
  have h26 : 26 ≤ (prodCE1.inter prodCE2).toFeasible.outDegree (0, 0) := by
    rw [SFA.outDegree_eq]
    calc 26 = (Finset.univ : Finset (Fin 26)).card := by simp
      _ = (Finset.univ.image mkTr).card := (Finset.card_image_of_injective _ hmk_inj).symm
      _ ≤ ((prodCE1.inter prodCE2).toFeasible.outTransitions (0, 0)).card :=
          Finset.card_le_card (fun t ht ↦ by
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
            exact hmk_mem k)
  have hmax : 26 ≤ (prodCE1.inter prodCE2).toFeasible.maxOutDegree :=
    le_trans h26 ((prodCE1.inter prodCE2).toFeasible.outDegree_le_maxOutDegree (0, 0))
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
    hmax, ?_⟩
  rw [h1.2.2.2.2, h2.2.2.2.2.2]
  omega

end ProductCounterexample

/-! ### Part 2: Sharp Repaired Product Bounds Over Monotonic Algebras -/

section RepairedProduct

variable {D E : Type*} [LinearOrder E]

/-- Sweep-line combinatorial bound: two finite families `S₁, S₂` of pairwise-disjoint half-open
intervals in a linear order have at most `|S₁| + |S₂|` overlapping pairs. -/
theorem card_overlapping_pairs_le (S₁ S₂ : Finset (IntervalAtom E))
    (hD₁ : ∀ I ∈ S₁, ∀ J ∈ S₁, I ≠ J → I.hi ≤ J.lo ∨ J.hi ≤ I.lo)
    (hD₂ : ∀ I ∈ S₂, ∀ J ∈ S₂, I ≠ J → I.hi ≤ J.lo ∨ J.hi ≤ I.lo) :
    ((S₁ ×ˢ S₂).filter (fun p ↦ max p.1.lo p.2.lo < min p.1.hi p.2.hi)).card ≤
      S₁.card + S₂.card := by
  classical
  -- Strong induction on `n = S₁.card + S₂.card`.
  suffices h : ∀ n (A B : Finset (IntervalAtom E)), A.card + B.card = n →
      (∀ I ∈ A, ∀ J ∈ A, I ≠ J → I.hi ≤ J.lo ∨ J.hi ≤ I.lo) →
      (∀ I ∈ B, ∀ J ∈ B, I ≠ J → I.hi ≤ J.lo ∨ J.hi ≤ I.lo) →
      ((A ×ˢ B).filter (fun p ↦ max p.1.lo p.2.lo < min p.1.hi p.2.hi)).card ≤
        A.card + B.card by
    exact h (S₁.card + S₂.card) S₁ S₂ rfl hD₁ hD₂
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hcard hA hB
    by_cases hAe : A.Nonempty
    · by_cases hBe : B.Nonempty
      · obtain ⟨I₁, hI₁, hmin₁⟩ := A.exists_min_image IntervalAtom.hi hAe
        obtain ⟨I₂, hI₂, hmin₂⟩ := B.exists_min_image IntervalAtom.hi hBe
        rcases le_total I₁.hi I₂.hi with hle | hle
        · -- `I₁` has minimum right endpoint across `A ∪ B`, so it overlaps `≤ 1` element of `B`.
          let ov := (A ×ˢ B).filter (fun p ↦ max p.1.lo p.2.lo < min p.1.hi p.2.hi)
          let ov₁ := ov.filter (fun p ↦ p.1 = I₁)
          let ovRest := ((A.erase I₁) ×ˢ B).filter (fun p ↦ max p.1.lo p.2.lo < min p.1.hi p.2.hi)
          have hsub : ov ⊆ ov₁ ∪ ovRest := by
            intro p hp
            rw [Finset.mem_union]
            by_cases hp1 : p.1 = I₁
            · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hp1⟩)
            · simp only [ov, Finset.mem_filter, Finset.mem_product] at hp
              exact Or.inr (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hp1, hp.1.1⟩, hp.1.2⟩, hp.2⟩)
          have hov1_le : ov₁.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro p hp q hq
            simp only [ov₁, ov, Finset.mem_filter, Finset.mem_product] at hp hq
            have hp1 : p.1 = I₁ := hp.2
            have hq1 : q.1 = I₁ := hq.2
            have hp2_eq : p.2 = q.2 := by
              by_contra hne
              rcases hB p.2 hp.1.1.2 q.2 hq.1.1.2 hne with hdisj | hdisj
              · have h1 : I₁.hi ≤ p.2.hi := le_trans hle (hmin₂ p.2 hp.1.1.2)
                have h2 : q.2.lo < I₁.hi := by
                  have := hq.1.2
                  rw [hq1] at this
                  exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le this (min_le_left _ _))
                exact not_lt.mpr (le_trans h1 hdisj) h2
              · have h1 : I₁.hi ≤ q.2.hi := le_trans hle (hmin₂ q.2 hq.1.1.2)
                have h2 : p.2.lo < I₁.hi := by
                  have := hp.1.2
                  rw [hp1] at this
                  exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le this (min_le_left _ _))
                exact not_lt.mpr (le_trans h1 hdisj) h2
            exact Prod.ext (hp1.trans hq1.symm) hp2_eq
          have hcard_lt : (A.erase I₁).card + B.card < n := by
            have := Finset.card_erase_lt_of_mem hI₁
            omega
          have hih := ih _ hcard_lt (A.erase I₁) B rfl
            (fun I hI J hJ ↦ hA I (Finset.mem_of_mem_erase hI) J (Finset.mem_of_mem_erase hJ)) hB
          have herase : (A.erase I₁).card + 1 = A.card := Finset.card_erase_add_one hI₁
          calc ov.card ≤ (ov₁ ∪ ovRest).card := Finset.card_le_card hsub
            _ ≤ ov₁.card + ovRest.card := Finset.card_union_le _ _
            _ ≤ 1 + ((A.erase I₁).card + B.card) := Nat.add_le_add hov1_le hih
            _ = A.card + B.card := by omega
        · -- Symmetric case: `I₂` has minimum right endpoint across `A ∪ B`.
          let ov := (A ×ˢ B).filter (fun p ↦ max p.1.lo p.2.lo < min p.1.hi p.2.hi)
          let ov₂ := ov.filter (fun p ↦ p.2 = I₂)
          let ovRest := (A ×ˢ (B.erase I₂)).filter (fun p ↦ max p.1.lo p.2.lo < min p.1.hi p.2.hi)
          have hsub : ov ⊆ ov₂ ∪ ovRest := by
            intro p hp
            rw [Finset.mem_union]
            by_cases hp2 : p.2 = I₂
            · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hp2⟩)
            · simp only [ov, Finset.mem_filter, Finset.mem_product] at hp
              exact Or.inr (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hp.1.1, Finset.mem_erase.mpr ⟨hp2, hp.1.2⟩⟩, hp.2⟩)
          have hov2_le : ov₂.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro p hp q hq
            simp only [ov₂, ov, Finset.mem_filter, Finset.mem_product] at hp hq
            have hp2 : p.2 = I₂ := hp.2
            have hq2 : q.2 = I₂ := hq.2
            have hp1_eq : p.1 = q.1 := by
              by_contra hne
              rcases hA p.1 hp.1.1.1 q.1 hq.1.1.1 hne with hdisj | hdisj
              · have h1 : I₂.hi ≤ p.1.hi := le_trans hle (hmin₁ p.1 hp.1.1.1)
                have h2 : q.1.lo < I₂.hi := by
                  have := hq.1.2
                  rw [hq2] at this
                  exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le this (min_le_right _ _))
                exact not_lt.mpr (le_trans h1 hdisj) h2
              · have h1 : I₂.hi ≤ q.1.hi := le_trans hle (hmin₁ q.1 hq.1.1.1)
                have h2 : p.1.lo < I₂.hi := by
                  have := hp.1.2
                  rw [hp2] at this
                  exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le this (min_le_right _ _))
                exact not_lt.mpr (le_trans h1 hdisj) h2
            exact Prod.ext hp1_eq (hp2.trans hq2.symm)
          have hcard_lt : A.card + (B.erase I₂).card < n := by
            have := Finset.card_erase_lt_of_mem hI₂
            omega
          have hih := ih _ hcard_lt A (B.erase I₂) rfl hA
            (fun I hI J hJ ↦ hB I (Finset.mem_of_mem_erase hI) J (Finset.mem_of_mem_erase hJ))
          have herase : (B.erase I₂).card + 1 = B.card := Finset.card_erase_add_one hI₂
          calc ov.card ≤ (ov₂ ∪ ovRest).card := Finset.card_le_card hsub
            _ ≤ ov₂.card + ovRest.card := Finset.card_union_le _ _
            _ ≤ 1 + (A.card + (B.erase I₂).card) := Nat.add_le_add hov2_le hih
            _ = A.card + B.card := by omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hBe]
        simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAe]
      simp

/-- Helper: every satisfiable basic formula over a monotonic algebra denotes a single interval. -/
private theorem exists_interval_of_basic_nonempty [OrderBot E] [OrderTop E]
    (MA : MonotonicAlgebra D E) {φ : BoolFormula (IntervalAtom E)}
    (hB : φ.IsBasic) (hne : (φ.denote MA.intervalDenote).Nonempty) :
    ∃ I : IntervalAtom E, φ.denote MA.intervalDenote = MA.intervalDenote I := by
  obtain ⟨χ, hχ, heq⟩ := obsrv_basic_monotonic_basic MA hB
  cases hχ with
  | bot =>
    obtain ⟨d, hd⟩ := hne
    rw [← heq] at hd
    simp at hd
  | top =>
    obtain ⟨d, _⟩ := hne
    refine ⟨⟨⊥, ⊤, lt_of_le_of_lt bot_le (MA.emb_lt_top d)⟩, ?_⟩
    rw [← heq]
    ext x
    simp [MonotonicAlgebra.mem_intervalDenote, MA.emb_lt_top]
  | atom I =>
    exact ⟨I, by simpa using heq.symm⟩

/-- Helper: two disjoint interval denotations over a monotonic algebra are endpoint-disjoint. -/
private theorem interval_endpoint_disjoint_of_disjoint [OrderBot E] [OrderTop E]
    (MA : MonotonicAlgebra D E) {I J : IntervalAtom E}
    (hdisj : ∀ d, ¬ (d ∈ MA.intervalDenote I ∧ d ∈ MA.intervalDenote J)) :
    I.hi ≤ J.lo ∨ J.hi ≤ I.lo := by
  by_contra h
  push Not at h
  have hlt : max I.lo J.lo < min I.hi J.hi := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨I.lt, h.1⟩, ⟨h.2, J.lt⟩⟩
  obtain ⟨d, hd1, hd2⟩ := MA.exists_mem_Ico (max I.lo J.lo) (min I.hi J.hi) hlt
  exact hdisj d
    ⟨(MA.mem_intervalDenote I d).mpr
      ⟨le_trans (le_max_left _ _) hd1, lt_of_lt_of_le hd2 (min_le_left _ _)⟩,
     (MA.mem_intervalDenote J d).mpr
      ⟨le_trans (le_max_right _ _) hd1, lt_of_lt_of_le hd2 (min_le_right _ _)⟩⟩

/-- Repaired Lemma `lemma:product monotonic` (`main.tex:583-593`), Part 1 (neat inputs):
for **neat** deterministic SFAs `M₁, M₂` over a monotonic algebra `MA`, the feasible product
`((M₁.product M₂ acc).toFeasible)` has maximum out-degree at most
`M₁.maxOutDegree + M₂.maxOutDegree`. -/
theorem product_monotonic_neat_outDegree [OrderBot E] [OrderTop E]
    {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    (MA : MonotonicAlgebra D E) {M₁ : SFA MA.toEBA Q₁} {M₂ : SFA MA.toEBA Q₂}
    (acc : Finset (Q₁ × Q₂))
    (hDet₁ : M₁.IsDeterministic) (hDet₂ : M₂.IsDeterministic)
    (hNeat₁ : M₁.IsNeat) (hNeat₂ : M₂.IsNeat) :
    ((M₁.product M₂ acc).toFeasible).maxOutDegree ≤ M₁.maxOutDegree + M₂.maxOutDegree := by
  classical
  rw [SFA.maxOutDegree_le_iff]
  rintro ⟨q₁, q₂⟩
  rw [SFA.outDegree_eq]
  let F₁ := M₁.toFeasible.outTransitions q₁
  let F₂ := M₂.toFeasible.outTransitions q₂
  -- Associate to each feasible outgoing transition its unique interval.
  have hex₁ : ∀ t : F₁, ∃ I : IntervalAtom E,
      t.1.pred.denote MA.intervalDenote = MA.intervalDenote I := by
    rintro ⟨t, ht⟩
    obtain ⟨htF, _⟩ := (M₁.toFeasible.mem_outTransitions q₁ t).mp ht
    obtain ⟨htM, hne⟩ := (M₁.mem_toFeasible_transitions t).mp htF
    rw [MonotonicAlgebra.toEBA_denote] at hne
    exact exists_interval_of_basic_nonempty MA ((SFA.isNeat_iff M₁).mp hNeat₁ t htM) hne
  have hex₂ : ∀ t : F₂, ∃ I : IntervalAtom E,
      t.1.pred.denote MA.intervalDenote = MA.intervalDenote I := by
    rintro ⟨t, ht⟩
    obtain ⟨htF, _⟩ := (M₂.toFeasible.mem_outTransitions q₂ t).mp ht
    obtain ⟨htM, hne⟩ := (M₂.mem_toFeasible_transitions t).mp htF
    rw [MonotonicAlgebra.toEBA_denote] at hne
    exact exists_interval_of_basic_nonempty MA ((SFA.isNeat_iff M₂).mp hNeat₂ t htM) hne
  choose int₁ hint₁ using hex₁
  choose int₂ hint₂ using hex₂
  let S₁ : Finset (IntervalAtom E) := Finset.univ.image int₁
  let S₂ : Finset (IntervalAtom E) := Finset.univ.image int₂
  have hS₁_disj : ∀ I ∈ S₁, ∀ J ∈ S₁, I ≠ J → I.hi ≤ J.lo ∨ J.hi ≤ I.lo := by
    intro I hI J hJ hne
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hJ
    refine interval_endpoint_disjoint_of_disjoint MA (fun d ⟨hd₁, hd₂⟩ ↦ ?_)
    have ht₁ := (M₁.toFeasible.mem_outTransitions q₁ t₁.1).mp t₁.2
    have ht₂ := (M₁.toFeasible.mem_outTransitions q₁ t₂.1).mp t₂.2
    have hM₁ := ((M₁.mem_toFeasible_transitions t₁.1).mp ht₁.1).1
    have hM₂ := ((M₁.mem_toFeasible_transitions t₂.1).mp ht₂.1).1
    have hteq : t₁.1 = t₂.1 := (SFA.isDeterministic_iff M₁).mp hDet₁ t₁.1 hM₁ t₂.1 hM₂
      (ht₁.2.trans ht₂.2.symm) d (by rw [MonotonicAlgebra.toEBA_denote, hint₁]; exact hd₁)
      (by rw [MonotonicAlgebra.toEBA_denote, hint₁]; exact hd₂)
    exact hne (congrArg int₁ (Subtype.ext hteq))
  have hS₂_disj : ∀ I ∈ S₂, ∀ J ∈ S₂, I ≠ J → I.hi ≤ J.lo ∨ J.hi ≤ I.lo := by
    intro I hI J hJ hne
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hJ
    refine interval_endpoint_disjoint_of_disjoint MA (fun d ⟨hd₁, hd₂⟩ ↦ ?_)
    have ht₁ := (M₂.toFeasible.mem_outTransitions q₂ t₁.1).mp t₁.2
    have ht₂ := (M₂.toFeasible.mem_outTransitions q₂ t₂.1).mp t₂.2
    have hM₁ := ((M₂.mem_toFeasible_transitions t₁.1).mp ht₁.1).1
    have hM₂ := ((M₂.mem_toFeasible_transitions t₂.1).mp ht₂.1).1
    have hteq : t₁.1 = t₂.1 := (SFA.isDeterministic_iff M₂).mp hDet₂ t₁.1 hM₁ t₂.1 hM₂
      (ht₁.2.trans ht₂.2.symm) d (by rw [MonotonicAlgebra.toEBA_denote, hint₂]; exact hd₁)
      (by rw [MonotonicAlgebra.toEBA_denote, hint₂]; exact hd₂)
    exact hne (congrArg int₂ (Subtype.ext hteq))
  -- Map each feasible product transition out of `(q₁, q₂)` injectively into overlapping pairs.
  let ov := (S₁ ×ˢ S₂).filter (fun p ↦ max p.1.lo p.2.lo < min p.1.hi p.2.hi)
  have hex_pair : ∀ t ∈ ((M₁.product M₂ acc).toFeasible).outTransitions (q₁, q₂),
      ∃ p ∈ ov, ∃ t₁ : F₁, ∃ t₂ : F₂,
        p = (int₁ t₁, int₂ t₂) ∧
        t = Transition.mk (t₁.1.src, t₂.1.src) (MA.toEBA.and t₁.1.pred t₂.1.pred)
          (t₁.1.dst, t₂.1.dst) := by
    intro t ht
    obtain ⟨htF, hsrc⟩ := (((M₁.product M₂ acc).toFeasible).mem_outTransitions (q₁, q₂) t).mp ht
    obtain ⟨htP, ⟨d, hd⟩⟩ := ((M₁.product M₂ acc).mem_toFeasible_transitions t).mp htF
    rw [SFA.product_transitions, Finset.mem_image] at htP
    obtain ⟨⟨u₁, u₂⟩, huv, rfl⟩ := htP
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp huv
    dsimp only at hsrc hd
    have hs₁ : u₁.src = q₁ := congrArg Prod.fst hsrc
    have hs₂ : u₂.src = q₂ := congrArg Prod.snd hsrc
    simp only [EffectiveBooleanAlgebra.denote_and, Set.mem_inter_iff] at hd
    let t₁ : F₁ := ⟨u₁, (M₁.toFeasible.mem_outTransitions q₁ u₁).mpr
      ⟨(M₁.mem_toFeasible_transitions u₁).mpr ⟨hu₁, ⟨d, hd.1⟩⟩, hs₁⟩⟩
    let t₂ : F₂ := ⟨u₂, (M₂.toFeasible.mem_outTransitions q₂ u₂).mpr
      ⟨(M₂.mem_toFeasible_transitions u₂).mpr ⟨hu₂, ⟨d, hd.2⟩⟩, hs₂⟩⟩
    have hdI₁ : d ∈ MA.intervalDenote (int₁ t₁) := by
      rw [← hint₁ t₁, ← MonotonicAlgebra.toEBA_denote]; exact hd.1
    have hdI₂ : d ∈ MA.intervalDenote (int₂ t₂) := by
      rw [← hint₂ t₂, ← MonotonicAlgebra.toEBA_denote]; exact hd.2
    rw [MonotonicAlgebra.mem_intervalDenote] at hdI₁ hdI₂
    have hov : (int₁ t₁, int₂ t₂) ∈ ov := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨t₁, Finset.mem_univ _, rfl⟩,
         Finset.mem_image.mpr ⟨t₂, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      exact lt_of_le_of_lt (max_le hdI₁.1 hdI₂.1) (lt_min hdI₁.2 hdI₂.2)
    exact ⟨(int₁ t₁, int₂ t₂), hov, t₁, t₂, rfl, rfl⟩
  have hcard_le : (((M₁.product M₂ acc).toFeasible).outTransitions (q₁, q₂)).card ≤ ov.card := by
    let POut := ((M₁.product M₂ acc).toFeasible).outTransitions (q₁, q₂)
    have hmap : ∀ t : POut, ∃ p ∈ ov, ∃ t₁ : F₁, ∃ t₂ : F₂,
        p = (int₁ t₁, int₂ t₂) ∧
        t.1 = Transition.mk (t₁.1.src, t₂.1.src) (MA.toEBA.and t₁.1.pred t₂.1.pred)
          (t₁.1.dst, t₂.1.dst) := fun t ↦ hex_pair t.1 t.2
    choose f hf_mem ft₁ ft₂ hfp hft using hmap
    have hinj : Function.Injective f := by
      intro a b hab
      have hpa := hfp a
      have hpb := hfp b
      rw [hab, hpb] at hpa
      have h1 : int₁ (ft₁ a) = int₁ (ft₁ b) := (congrArg Prod.fst hpa).symm
      have h2 : int₂ (ft₂ a) = int₂ (ft₂ b) := (congrArg Prod.snd hpa).symm
      have ht₁_eq : (ft₁ a).1 = (ft₁ b).1 := by
        obtain ⟨d, hd⟩ := MA.intervalDenote_nonempty (int₁ (ft₁ a))
        have ha1 := (M₁.toFeasible.mem_outTransitions q₁ (ft₁ a).1).mp (ft₁ a).2
        have hb1 := (M₁.toFeasible.mem_outTransitions q₁ (ft₁ b).1).mp (ft₁ b).2
        exact (SFA.isDeterministic_iff M₁).mp hDet₁ _
          ((M₁.mem_toFeasible_transitions _).mp ha1.1).1 _
          ((M₁.mem_toFeasible_transitions _).mp hb1.1).1 (ha1.2.trans hb1.2.symm) d
          (by rw [MonotonicAlgebra.toEBA_denote, hint₁]; exact hd)
          (by rw [MonotonicAlgebra.toEBA_denote, hint₁, ← h1]; exact hd)
      have ht₂_eq : (ft₂ a).1 = (ft₂ b).1 := by
        obtain ⟨d, hd⟩ := MA.intervalDenote_nonempty (int₂ (ft₂ a))
        have ha2 := (M₂.toFeasible.mem_outTransitions q₂ (ft₂ a).1).mp (ft₂ a).2
        have hb2 := (M₂.toFeasible.mem_outTransitions q₂ (ft₂ b).1).mp (ft₂ b).2
        exact (SFA.isDeterministic_iff M₂).mp hDet₂ _
          ((M₂.mem_toFeasible_transitions _).mp ha2.1).1 _
          ((M₂.mem_toFeasible_transitions _).mp hb2.1).1 (ha2.2.trans hb2.2.symm) d
          (by rw [MonotonicAlgebra.toEBA_denote, hint₂]; exact hd)
          (by rw [MonotonicAlgebra.toEBA_denote, hint₂, ← h2]; exact hd)
      apply Subtype.ext
      rw [hft a, hft b, ht₁_eq, ht₂_eq]
    calc POut.card = (Finset.univ : Finset POut).card := (Fintype.card_coe POut).symm
      _ = ((Finset.univ : Finset POut).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ov.card := Finset.card_le_card (fun p hp ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
          exact hf_mem a)
  have hS₁_card : S₁.card ≤ M₁.maxOutDegree := by
    calc S₁.card ≤ (Finset.univ : Finset F₁).card := Finset.card_image_le
      _ = F₁.card := Fintype.card_coe F₁
      _ ≤ (M₁.outTransitions q₁).card := Finset.card_le_card (fun t ht ↦ by
          obtain ⟨htF, hsrc⟩ := (M₁.toFeasible.mem_outTransitions q₁ t).mp ht
          exact (M₁.mem_outTransitions q₁ t).mpr
            ⟨((M₁.mem_toFeasible_transitions t).mp htF).1, hsrc⟩)
      _ = M₁.outDegree q₁ := (SFA.outDegree_eq M₁ q₁).symm
      _ ≤ M₁.maxOutDegree := M₁.outDegree_le_maxOutDegree q₁
  have hS₂_card : S₂.card ≤ M₂.maxOutDegree := by
    calc S₂.card ≤ (Finset.univ : Finset F₂).card := Finset.card_image_le
      _ = F₂.card := Fintype.card_coe F₂
      _ ≤ (M₂.outTransitions q₂).card := Finset.card_le_card (fun t ht ↦ by
          obtain ⟨htF, hsrc⟩ := (M₂.toFeasible.mem_outTransitions q₂ t).mp ht
          exact (M₂.mem_outTransitions q₂ t).mpr
            ⟨((M₂.mem_toFeasible_transitions t).mp htF).1, hsrc⟩)
      _ = M₂.outDegree q₂ := (SFA.outDegree_eq M₂ q₂).symm
      _ ≤ M₂.maxOutDegree := M₂.outDegree_le_maxOutDegree q₂
  exact le_trans hcard_le (le_trans (card_overlapping_pairs_le S₁ S₂ hS₁_disj hS₂_disj)
    (Nat.add_le_add hS₁_card hS₂_card))

/-- Repaired Lemma `lemma:product monotonic` (`main.tex:583-593`), Part 2 (general inputs):
for arbitrary deterministic SFAs `M₁, M₂` over a monotonic algebra `MA`, neatening via
`SFA.toNeatMonotonic` yields a feasible deterministic neat product with out-degree at most
`m₁ * l₁ + m₂ * l₂` (matching `m₁ + m₂` when `M₁, M₂` are atomic-neat, i.e. `l₁ = l₂ = 1`). -/
theorem product_monotonic_general_outDegree [OrderBot E] [OrderTop E]
    {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    (MA : MonotonicAlgebra D E) {M₁ : SFA MA.toEBA Q₁} {M₂ : SFA MA.toEBA Q₂}
    (acc : Finset (Q₁ × Q₂))
    (hDet₁ : M₁.IsDeterministic) (hDet₂ : M₂.IsDeterministic) :
    let P := ((M₁.toNeatMonotonic MA).product (M₂.toNeatMonotonic MA) acc).toFeasible
    P.IsDeterministic ∧ P.IsFeasible ∧ P.IsNeat ∧
    P.stateCount = M₁.stateCount * M₂.stateCount ∧
    P.maxOutDegree ≤ M₁.maxOutDegree * M₁.maxPredSize + M₂.maxOutDegree * M₂.maxPredSize := by
  intro P
  have hL₁ := lemma_monotonic_to_neat MA M₁
  have hL₂ := lemma_monotonic_to_neat MA M₂
  have hDetN₁ := M₁.toNeatMonotonic_isDeterministic MA hDet₁
  have hDetN₂ := M₂.toNeatMonotonic_isDeterministic MA hDet₂
  have hPDet : ((M₁.toNeatMonotonic MA).product (M₂.toNeatMonotonic MA) acc).IsDeterministic :=
    SFA.product_isDeterministic acc hDetN₁ hDetN₂
  have hPNeat : ((M₁.toNeatMonotonic MA).product (M₂.toNeatMonotonic MA) acc).IsNeat :=
    SFA.product_isNeat (fun φ ψ ↦ MA.toEBA_and φ ψ) acc hL₁.1 hL₂.1
  have hout := product_monotonic_neat_outDegree MA acc hDetN₁ hDetN₂ hL₁.1 hL₂.1
  refine ⟨(SFA.toFeasible_preserves _).1 hPDet, SFA.toFeasible_isFeasible _,
    SFA.toFeasible_isNeat hPNeat, by simp [P, SFA.stateCount_eq, Fintype.card_prod], ?_⟩
  exact le_trans hout (Nat.add_le_add hL₁.2.2.2.2.2.1 hL₂.2.2.2.2.2.1)

end RepairedProduct

/-! ### Part 3: Lemma `lemma:complete_monotonic` (`main.tex:596-607`) -/

section CompleteMonotonic

variable {D E : Type*} [LinearOrder E] [OrderBot E] [OrderTop E]

/-- Helper: canonical interval union over a list of transition predicates. -/
private def coveredIntervals (ls : List (BoolFormula (IntervalAtom E))) :
    List (IntervalAtom E) :=
  (ls.map toCanonicalIntervals).foldr unionIntervals []

private theorem isCanonicalIntervals_coveredIntervals
    (ls : List (BoolFormula (IntervalAtom E))) :
    IsCanonicalIntervals (coveredIntervals ls) := by
  induction ls with
  | nil => exact isCanonicalIntervals_nil
  | cons φ rest ih => exact isCanonicalIntervals_unionIntervals _ ih

private theorem mem_denoteIntervals_coveredIntervals (MA : MonotonicAlgebra D E)
    (ls : List (BoolFormula (IntervalAtom E))) (d : D) :
    d ∈ denoteIntervals MA (coveredIntervals ls) ↔
      ∃ φ ∈ ls, d ∈ φ.denote MA.intervalDenote := by
  induction ls with
  | nil => simp [coveredIntervals, mem_denoteIntervals]
  | cons φ rest ih =>
    simp only [coveredIntervals, List.map_cons, List.foldr_cons] at ih ⊢
    rw [mem_denoteIntervals_unionIntervals, denoteIntervals_toCanonicalIntervals, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

private theorem length_toCanonicalIntervals_basic_le_one (MA : MonotonicAlgebra D E)
    {φ : BoolFormula (IntervalAtom E)} (hB : φ.IsBasic) :
    (toCanonicalIntervals φ).length ≤ 1 := by
  by_cases hne : (φ.denote MA.intervalDenote).Nonempty
  · obtain ⟨I, hI⟩ := exists_interval_of_basic_nonempty MA hB hne
    have hcan : toCanonicalIntervals φ = [I] := by
      apply canonicalIntervals_unique MA (isCanonicalIntervals_toCanonicalIntervals φ)
        (isCanonicalIntervals_singleton I)
      rw [denoteIntervals_toCanonicalIntervals, hI]
      ext d; simp [mem_denoteIntervals]
    rw [hcan]; simp
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcan : toCanonicalIntervals φ = [] := by
      apply canonicalIntervals_unique MA (isCanonicalIntervals_toCanonicalIntervals φ)
        isCanonicalIntervals_nil
      rw [denoteIntervals_toCanonicalIntervals, hne]
      ext d; simp [mem_denoteIntervals]
    rw [hcan]; simp

private theorem length_coveredIntervals_basic_le (MA : MonotonicAlgebra D E)
    {ls : List (BoolFormula (IntervalAtom E))} (hB : ∀ φ ∈ ls, φ.IsBasic) :
    (coveredIntervals ls).length ≤ ls.length := by
  induction ls with
  | nil => simp [coveredIntervals]
  | cons φ rest ih =>
    change (unionIntervals (toCanonicalIntervals φ) (coveredIntervals rest)).length ≤
      rest.length + 1
    have h1 := length_unionIntervals_le (toCanonicalIntervals φ) (coveredIntervals rest)
    have h2 := length_toCanonicalIntervals_basic_le_one MA (hB φ (by simp))
    have h3 := ih (fun ψ hψ ↦ hB ψ (List.mem_cons_of_mem φ hψ))
    omega

/-- Completion of an SFA over a monotonic algebra `MA` (Lemma `lemma:complete_monotonic`,
`main.tex:596-607`): adds a non-accepting sink `none` with self-loop `⊤` and, from each original
state `some q`, one atomic interval transition per gap in `complIntervals` of the outgoing
predicates of `q`. -/
noncomputable def SFA.completeMonotonic {Q : Type*} [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) (M : SFA MA.toEBA Q) : SFA MA.toEBA (Option Q) :=
  let lifted : Finset (Transition (Option Q) (BoolFormula (IntervalAtom E))) :=
    M.transitions.image (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst))
  let toSink : Finset (Transition (Option Q) (BoolFormula (IntervalAtom E))) :=
    Finset.univ.biUnion (fun q : Q ↦
      (complIntervals (coveredIntervals
        ((M.outTransitions q).toList.map Transition.pred))).toFinset.image
        (fun I ↦ Transition.mk (some q) (.atom I) none))
  { start := some M.start
    transitions := insert (Transition.mk none .top none) (lifted ∪ toSink)
    accept := M.accept.image some }

/-- Lemma `lemma:complete_monotonic` (`main.tex:596-607`): completing a neat SFA `M` of size
`⟨n, m, l⟩` over a monotonic algebra adds `1` sink state and at most `m + 1` atomic interval
transitions from each original state (`outDegree (some q) ≤ M.outDegree q + (M.outDegree q + 1)`,
total new transitions `≤ n * (m + 1) + 1`), preserving language, determinism, neatness,
atomic-neatness, and (when `Nonempty D`) feasibility. -/
theorem lemma_complete_monotonic {Q : Type*} [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q} (hNeat : M.IsNeat) :
    let M' := M.completeMonotonic MA
    M'.IsComplete ∧
    M'.IsNeat ∧
    (M.IsAtomicNeat → M'.IsAtomicNeat) ∧
    (M.IsDeterministic → M'.IsDeterministic) ∧
    (Nonempty D → M.IsFeasible → M'.IsFeasible) ∧
    M'.language = M.language ∧
    M'.stateCount = M.stateCount + 1 ∧
    (∀ q : Q, (M'.outTransitions (some q) \
      (M.outTransitions q).image (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst))).card ≤
        M.outDegree q + 1) ∧
    M'.maxOutDegree ≤ 2 * M.maxOutDegree + 1 ∧
    M'.transitions.card ≤ M.transitions.card + M.stateCount * (M.maxOutDegree + 1) + 1 := by
  intro M'
  have hcov_can : ∀ q : Q, IsCanonicalIntervals
      (coveredIntervals ((M.outTransitions q).toList.map Transition.pred)) :=
    fun q ↦ isCanonicalIntervals_coveredIntervals _
  have hcov_mem : ∀ (q : Q) (d : D),
      d ∈ denoteIntervals MA (coveredIntervals ((M.outTransitions q).toList.map Transition.pred)) ↔
        ∃ t ∈ M.outTransitions q, d ∈ MA.toEBA.denote t.pred := by
    intro q d
    rw [mem_denoteIntervals_coveredIntervals]
    simp only [List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hd⟩; exact ⟨t, ht, by simpa using hd⟩
    · rintro ⟨t, ht, hd⟩; exact ⟨t.pred, ⟨t, ht, rfl⟩, by simpa using hd⟩
  have hComp' : M'.IsComplete := by
    rw [SFA.isComplete_iff]
    intro q d
    cases q with
    | none =>
      exact ⟨⟨none, .top, none⟩, by simp [M', SFA.completeMonotonic], rfl, by simp⟩
    | some q =>
      by_cases hex : ∃ t ∈ M.outTransitions q, d ∈ MA.toEBA.denote t.pred
      · obtain ⟨t, ht, hd⟩ := hex
        obtain ⟨htM, hsrc⟩ := (M.mem_outTransitions q t).mp ht
        refine ⟨⟨some t.src, t.pred, some t.dst⟩, ?_, congrArg some hsrc, hd⟩
        simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inl ⟨t, htM, rfl⟩)
      · have hnot : d ∉ denoteIntervals MA
            (coveredIntervals ((M.outTransitions q).toList.map Transition.pred)) :=
          fun h ↦ hex ((hcov_mem q d).mp h)
        have hgap := (mem_denoteIntervals_complIntervals MA (hcov_can q) d).mpr hnot
        rw [mem_denoteIntervals] at hgap
        obtain ⟨I, hI, hdI⟩ := hgap
        refine ⟨⟨some q, .atom I, none⟩, ?_, rfl, by simpa using hdI⟩
        simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset]
        exact Or.inr (Or.inr ⟨q, I, hI, rfl⟩)
  have hNeat' : M'.IsNeat := by
    rw [SFA.isNeat_iff]
    intro t ht
    simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩ | ⟨q, I, _, rfl⟩
    · exact .atomic .top
    · exact (SFA.isNeat_iff M).mp hNeat u hu
    · exact .atomic (.atom I)
  have hAtom' : M.IsAtomicNeat → M'.IsAtomicNeat := by
    intro hA
    rw [SFA.isAtomicNeat_iff] at hA ⊢
    intro t ht
    simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩ | ⟨q, I, _, rfl⟩
    · exact .top
    · exact hA u hu
    · exact .atom I
  have hDet' : M.IsDeterministic → M'.IsDeterministic := by
    intro hDet
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
    simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at ht₁ ht₂
    rcases ht₁ with rfl | ⟨u₁, hu₁, rfl⟩ | ⟨q₁, I₁, hI₁, rfl⟩ <;>
      rcases ht₂ with rfl | ⟨u₂, hu₂, rfl⟩ | ⟨q₂, I₂, hI₂, rfl⟩
    · rfl
    · cases hsrc
    · cases hsrc
    · cases hsrc
    · have hsrc' : u₁.src = u₂.src := Option.some.inj hsrc
      have heq := (SFA.isDeterministic_iff M).mp hDet u₁ hu₁ u₂ hu₂ hsrc' d hd₁ hd₂
      subst heq; rfl
    · have hq : u₁.src = q₂ := Option.some.inj hsrc
      subst hq
      have hnot := (mem_denoteIntervals_complIntervals MA (hcov_can u₁.src) d).mp
        (mem_denoteIntervals MA _ d |>.mpr ⟨I₂, hI₂, by simpa using hd₂⟩)
      exact absurd ((hcov_mem u₁.src d).mpr
        ⟨u₁, (M.mem_outTransitions u₁.src u₁).mpr ⟨hu₁, rfl⟩, hd₁⟩) hnot
    · cases hsrc
    · have hq : q₁ = u₂.src := Option.some.inj hsrc
      subst hq
      have hnot := (mem_denoteIntervals_complIntervals MA (hcov_can u₂.src) d).mp
        (mem_denoteIntervals MA _ d |>.mpr ⟨I₁, hI₁, by simpa using hd₁⟩)
      exact absurd ((hcov_mem u₂.src d).mpr
        ⟨u₂, (M.mem_outTransitions u₂.src u₂).mpr ⟨hu₂, rfl⟩, hd₂⟩) hnot
    · have hq : q₁ = q₂ := Option.some.inj hsrc
      subst hq
      by_cases hIeq : I₁ = I₂
      · subst hIeq; rfl
      · have hcan := isCanonicalIntervals_iff.mp (isCanonicalIntervals_complIntervals (hcov_can q₁))
        have hdisj : I₁.hi < I₂.lo ∨ I₂.hi < I₁.lo := by
          clear hsrc hd₁ hd₂
          set L := complIntervals
            (coveredIntervals ((M.outTransitions q₁).toList.map Transition.pred))
          clear_value L
          induction hcan with
          | nil => simp at hI₁
          | @cons x xs hx _ ih =>
            rcases List.mem_cons.mp hI₁ with rfl | h1 <;> rcases List.mem_cons.mp hI₂ with rfl | h2
            · exact absurd rfl hIeq
            · exact Or.inl (hx I₂ h2)
            · exact Or.inr (hx I₁ h1)
            · exact ih h1 h2
        simp only [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
          MonotonicAlgebra.mem_intervalDenote] at hd₁ hd₂
        rcases hdisj with hlt | hlt
        · exact absurd hd₂.1 (not_le.mpr (lt_trans hd₁.2 hlt))
        · exact absurd hd₁.1 (not_le.mpr (lt_trans hd₂.2 hlt))
  have hFeas' : Nonempty D → M.IsFeasible → M'.IsFeasible := by
    rintro ⟨d₀⟩ hF
    rw [SFA.isFeasible_iff] at hF ⊢
    intro t ht
    simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩ | ⟨q, I, _, rfl⟩
    · exact ⟨d₀, by simp⟩
    · exact hF u hu
    · simpa using MA.intervalDenote_nonempty I
  have hlang : M'.language = M.language := by
    have hnone : ∀ (w : List D) (q : Option Q), M'.RunFrom none w q → q = none := by
      intro w q hrun
      induction w generalizing q with
      | nil => cases hrun; rfl
      | cons d rest ih =>
        cases hrun with
        | cons ht _ hrest =>
          simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union,
            Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Transition.ext_iff] at ht
          rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩
          · exact ih q hrest
          · cases h1
          · cases h1
    have hfwd : ∀ (s : Option Q) (w : List D) (t : Option Q), M'.RunFrom s w t →
        ∀ (p q : Q), s = some p → t = some q → M.RunFrom p w q := by
      intro s w t hrun
      induction hrun with
      | nil q =>
        intro p₁ p₂ h1 h2
        rw [h1] at h2
        exact Option.some.inj h2 ▸ .nil p₁
      | @cons s s₁ s₂ d rest ψ ht hd hrest ih =>
        intro p₁ p₂ h1 h2
        subst h1
        simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Transition.ext_iff] at ht
        rcases ht with ⟨h, _, _⟩ | ⟨u, hu, h1, h2', h3⟩ | ⟨_, _, _, _, _, rfl⟩
        · cases h
        · have hs1 : u.src = p₁ := Option.some.inj h1
          subst hs1; subst h2'; subst h3
          have hu' : ⟨u.src, u.pred, u.dst⟩ ∈ M.transitions := hu
          exact .cons hu' hd (ih u.dst p₂ rfl h2)
        · have := hnone rest s₂ hrest
          rw [this] at h2
          cases h2
    have hbwd : ∀ (p q : Q) (w : List D), M.RunFrom p w q →
        M'.RunFrom (some p) w (some q) := by
      intro p q w hrun
      induction hrun with
      | nil q => exact .nil (some q)
      | @cons p₁ p₂ p₃ d rest ψ ht hd _ ih =>
        refine .cons (q₁ := some p₂) (ψ := ψ) ?_ hd ih
        simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inl ⟨⟨p₁, ψ, p₂⟩, ht, rfl⟩)
    ext w
    simp only [SFA.mem_language_iff, M', SFA.completeMonotonic, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
      exact ⟨q, hq, hfwd _ w _ h M.start q rfl rfl⟩
    · rintro ⟨q, hq, h⟩
      exact ⟨some q, ⟨q, hq, rfl⟩, hbwd M.start q w h⟩
  have hgaps_le : ∀ q : Q,
      (complIntervals (coveredIntervals ((M.outTransitions q).toList.map Transition.pred))).length ≤
        M.outDegree q + 1 := by
    intro q
    have hB : ∀ φ ∈ (M.outTransitions q).toList.map Transition.pred, φ.IsBasic := by
      intro φ hφ
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hφ
      exact (SFA.isNeat_iff M).mp hNeat t
        ((M.mem_outTransitions q t).mp (Finset.mem_toList.mp ht)).1
    calc (complIntervals (coveredIntervals
            ((M.outTransitions q).toList.map Transition.pred))).length
        ≤ (coveredIntervals ((M.outTransitions q).toList.map Transition.pred)).length + 1 :=
          length_complIntervals_le _
      _ ≤ ((M.outTransitions q).toList.map Transition.pred).length + 1 :=
          Nat.add_le_add_right (length_coveredIntervals_basic_le MA hB) 1
      _ = M.outDegree q + 1 := by simp [SFA.outDegree_eq]
  have hnew_per_q : ∀ q : Q, (M'.outTransitions (some q) \
      (M.outTransitions q).image (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst))).card ≤
        M.outDegree q + 1 := by
    intro q
    have hsub : M'.outTransitions (some q) \
        (M.outTransitions q).image (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst)) ⊆
        (complIntervals (coveredIntervals
          ((M.outTransitions q).toList.map Transition.pred))).toFinset.image
          (fun I ↦ Transition.mk (some q) (.atom I) none) := by
      intro t ht
      rw [Finset.mem_sdiff, SFA.mem_outTransitions] at ht
      rcases ht with ⟨⟨htM', hsrc⟩, hnot⟩
      simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at htM'
      rcases htM' with rfl | ⟨u, hu, rfl⟩ | ⟨q', I, hI, rfl⟩
      · cases hsrc
      · exfalso
        apply hnot
        exact Finset.mem_image.mpr
          ⟨u, (M.mem_outTransitions q u).mpr ⟨hu, Option.some.inj hsrc⟩, rfl⟩
      · have hq : q' = q := Option.some.inj hsrc
        subst hq
        exact Finset.mem_image.mpr ⟨I, List.mem_toFinset.mpr hI, rfl⟩
    calc (M'.outTransitions (some q) \ _).card
        ≤ ((complIntervals _).toFinset.image
            (fun I ↦ Transition.mk (some q) (.atom I) none)).card := Finset.card_le_card hsub
      _ ≤ (complIntervals _).toFinset.card := Finset.card_image_le
      _ ≤ (complIntervals _).length := List.toFinset_card_le _
      _ ≤ M.outDegree q + 1 := hgaps_le q
  have hmax_out : M'.maxOutDegree ≤ 2 * M.maxOutDegree + 1 := by
    rw [SFA.maxOutDegree_le_iff]
    intro q
    rw [SFA.outDegree_eq]
    cases q with
    | none =>
      have hsub : M'.outTransitions none ⊆ {Transition.mk none .top none} := by
        intro t ht
        rw [SFA.mem_outTransitions] at ht
        rcases ht with ⟨htM', hsrc⟩
        simp only [M', SFA.completeMonotonic, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at htM'
        rcases htM' with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact Finset.mem_singleton_self _
        · cases hsrc
        · cases hsrc
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | some q =>
      let orig := (M.outTransitions q).image
        (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst))
      have hsub : M'.outTransitions (some q) ⊆ orig ∪ (M'.outTransitions (some q) \ orig) :=
        fun t ht ↦ by
          by_cases ho : t ∈ orig
          · exact Finset.mem_union_left _ ho
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht, ho⟩)
      have horig : orig.card ≤ M.outDegree q := by
        rw [SFA.outDegree_eq]
        exact Finset.card_image_le
      have hqle := M.outDegree_le_maxOutDegree q
      have hnew := hnew_per_q q
      calc (M'.outTransitions (some q)).card
          ≤ (orig ∪ (M'.outTransitions (some q) \ orig)).card := Finset.card_le_card hsub
        _ ≤ orig.card + (M'.outTransitions (some q) \ orig).card := Finset.card_union_le _ _
        _ ≤ M.outDegree q + (M.outDegree q + 1) := Nat.add_le_add horig hnew
        _ ≤ 2 * M.maxOutDegree + 1 := by omega
  have htot :
      M'.transitions.card ≤ M.transitions.card + M.stateCount * (M.maxOutDegree + 1) + 1 := by
    dsimp only [M', SFA.completeMonotonic]
    have h1 := Finset.card_insert_le (Transition.mk none BoolFormula.top none)
      (M.transitions.image (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst)) ∪
        Finset.univ.biUnion (fun q : Q ↦
          (complIntervals (coveredIntervals
            ((M.outTransitions q).toList.map Transition.pred))).toFinset.image
            (fun I ↦ Transition.mk (some q) (BoolFormula.atom I) none)))
    have h2 := Finset.card_union_le
      (M.transitions.image (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst)))
      (Finset.univ.biUnion (fun q : Q ↦
        (complIntervals (coveredIntervals
          ((M.outTransitions q).toList.map Transition.pred))).toFinset.image
          (fun I ↦ Transition.mk (some q) (BoolFormula.atom I) none)))
    have h3 : (M.transitions.image
        (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst))).card ≤ M.transitions.card :=
      Finset.card_image_le
    have h4 : (Finset.univ.biUnion (fun q : Q ↦
        (complIntervals (coveredIntervals
          ((M.outTransitions q).toList.map Transition.pred))).toFinset.image
          (fun I ↦ Transition.mk (some q) (BoolFormula.atom I) none))).card ≤
        M.stateCount * (M.maxOutDegree + 1) := by
      calc _ ≤ ∑ q : Q, ((complIntervals (coveredIntervals
              ((M.outTransitions q).toList.map Transition.pred))).toFinset.image
              (fun I ↦ Transition.mk (some q) (BoolFormula.atom I) none)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ q : Q, (M.maxOutDegree + 1) := by
            refine Finset.sum_le_sum (fun q _ ↦ ?_)
            calc _ ≤ (complIntervals _).toFinset.card := Finset.card_image_le
              _ ≤ (complIntervals _).length := List.toFinset_card_le _
              _ ≤ M.outDegree q + 1 := hgaps_le q
              _ ≤ M.maxOutDegree + 1 := Nat.add_le_add_right (M.outDegree_le_maxOutDegree q) 1
        _ = M.stateCount * (M.maxOutDegree + 1) := by
            simp [SFA.stateCount_eq, Finset.sum_const, smul_eq_mul]
    omega
  exact ⟨hComp', hNeat', hAtom', hDet', hFeas', hlang,
    by simp [M', SFA.stateCount_eq, Fintype.card_option], hnew_per_q, hmax_out, htot⟩

end CompleteMonotonic

end Papers.arxiv_2011_05389
