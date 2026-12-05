module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Steinicke, Markus Penz, Bine
   Penz, "On a combinatorial problem in the Secret Santa ritual", arXiv:2003.06269 (v1),
   https://arxiv.org/abs/2003.06269. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2003_06269.Basic
public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.RingTheory.PowerSeries.Expand

import PaperLib.Combinatorics.Derangements.CycleClassification
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Recursions and Exponential Generating Function for $|P_N|$

Formalization of Section III.B ("A recursion for $|P_N|$") of `arXiv:2003.06269v1`:

1. **First recursions (Eq. (8))**: combinatorial cycle decomposition through the cycle
   containing the last participant yields both the binomial-factorial recurrence
   `card_twoCycleDerangements_rec_binom` and the factorial-quotient recurrence
   `card_twoCycleDerangements_rec_factorial`.
2. **Simplified three-term recursion (Eq. (11)) and table**: algebraic elimination of the
   partial sums produces the three-term integer recurrence
   `card_twoCycleDerangements_rec_three_term`, together with exact table values for
   $0 \le N \le 10$.
3. **Indicator recursion (Eq. (12))**: rewriting Eq. (8) as a full range sum with the
   cutoff indicator $\chi_{k \ge 3}$ (`card_twoCycleDerangements_rec_indicator`).
4. **Exponential generating function ODE, closed form, and double-sum formula
   (Eq. (16), Eq. (18))**: formal power series ODE
   `twoCycleDerangementsEgf_ode`, unique formal closed form
   `twoCycleDerangementsEgf_eq_closedForm`, real-analytic variation-of-constants solution
   `twoCycleDerangementsClosedForm` and its ODE `hasDerivAt_twoCycleDerangementsClosedForm`, and
   the double-sum expansion `card_twoCycleDerangements_eq_double_sum`.

## Source correspondence

- `arXiv:2003.06269v1`, Section III.B (lines 111–181), Eqs. (8), (11), (12), (16), and (18).
-/

public section

namespace Papers.arxiv_2003_06269

open Equiv Equiv.Perm Finset

/-! ### Cycle Decomposition and First Recursion (Eq. (8)) -/

section FirstRecursion

private def sumComplFinsetEquiv {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α) :
    C ⊕ (Finset.univ \ C : Finset α) ≃ α where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun a := if ha : a ∈ C then Sum.inl ⟨a, ha⟩
    else Sum.inr ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩
  left_inv := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · simp [ha]
    · have hna : a ∉ C := (Finset.mem_sdiff.mp ha).2
      simp [hna]
  right_inv a := by
    by_cases ha : a ∈ C <;> simp [ha]

private def combineSubsetPerm {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α)
    (γ : Perm C) (τ : Perm (Finset.univ \ C : Finset α)) : Perm α :=
  (sumComplFinsetEquiv C).permCongr (Perm.sumCongr γ τ)

private lemma combineSubsetPerm_apply_mem {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α)
    (γ : Perm C) (τ : Perm (Finset.univ \ C : Finset α)) {a : α} (ha : a ∈ C) :
    combineSubsetPerm C γ τ a = (γ ⟨a, ha⟩).1 := by
  simp [combineSubsetPerm, sumComplFinsetEquiv, ha]

private lemma combineSubsetPerm_apply_notMem {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α)
    (γ : Perm C) (τ : Perm (Finset.univ \ C : Finset α)) {a : α} (ha : a ∉ C) :
    combineSubsetPerm C γ τ a = (τ ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1 := by
  simp [combineSubsetPerm, sumComplFinsetEquiv, ha]

private lemma combineSubsetPerm_injective {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α) :
    Function.Injective fun p : Perm C × Perm (Finset.univ \ C : Finset α) ↦
      combineSubsetPerm C p.1 p.2 := by
  intro p q h
  have hsum : Perm.sumCongr p.1 p.2 = Perm.sumCongr q.1 q.2 :=
    (sumComplFinsetEquiv C).permCongr.injective h
  refine Prod.ext (Perm.ext fun a ↦ ?_) (Perm.ext fun b ↦ ?_)
  · exact Sum.inl.inj (DFunLike.congr_fun hsum (.inl a))
  · exact Sum.inr.inj (DFunLike.congr_fun hsum (.inr b))

private lemma cycleType_combineSubsetPerm {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α)
    (γ : Perm C) (τ : Perm (Finset.univ \ C : Finset α)) :
    (combineSubsetPerm C γ τ).cycleType = γ.cycleType + τ.cycleType := by
  rw [combineSubsetPerm, cycleType_permCongr, cycleType_sumCongr]

private lemma combineSubsetPerm_zpow_apply {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α)
    (γ : Perm C) (τ : Perm (Finset.univ \ C : Finset α)) (k : ℤ)
    (z : C ⊕ (Finset.univ \ C : Finset α)) :
    ((combineSubsetPerm C γ τ) ^ k) (sumComplFinsetEquiv C z) =
      sumComplFinsetEquiv C ((Perm.sumCongr γ τ ^ k) z) := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply]
    have h1 : combineSubsetPerm C γ τ (sumComplFinsetEquiv C z) =
        sumComplFinsetEquiv C (Perm.sumCongr γ τ z) := by
      simp [combineSubsetPerm]
    rw [h1, ih]
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply]
    have h1 : (combineSubsetPerm C γ τ)⁻¹ (sumComplFinsetEquiv C z) =
        sumComplFinsetEquiv C ((Perm.sumCongr γ τ)⁻¹ z) := by
      apply (combineSubsetPerm C γ τ).injective
      simp [combineSubsetPerm]
    rw [h1, ih]

private lemma sameCycle_combineSubsetPerm_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset α) (γ : Perm C) (τ : Perm (Finset.univ \ C : Finset α))
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) :
    (combineSubsetPerm C γ τ).SameCycle x y ↔ γ.SameCycle ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hx' : sumComplFinsetEquiv C (.inl ⟨x, hx⟩) = x := rfl
  have hy' : sumComplFinsetEquiv C (.inl ⟨y, hy⟩) = y := rfl
  have hzpow : ∀ (k : ℤ) (a : C), (Perm.sumCongr γ τ ^ k) (.inl a) = .inl ((γ ^ k) a) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply]
      exact ih (γ a)
    | pred k ih =>
      intro a
      rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply]
      have h1 : (Perm.sumCongr γ τ)⁻¹ (.inl a) = .inl (γ⁻¹ a) := by
        apply (Perm.sumCongr γ τ).injective
        simp
      rw [h1, ih]
  constructor
  · rintro ⟨k, hk⟩
    rw [← hx', ← hy', combineSubsetPerm_zpow_apply, hzpow,
      (sumComplFinsetEquiv C).injective.eq_iff, Sum.inl.injEq] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← hx', ← hy', combineSubsetPerm_zpow_apply, hzpow,
      (sumComplFinsetEquiv C).injective.eq_iff, Sum.inl.injEq]
    exact hk

private lemma not_sameCycle_combineSubsetPerm_of_mem_of_notMem {α : Type*} [Fintype α]
    [DecidableEq α] (C : Finset α) (γ : Perm C) (τ : Perm (Finset.univ \ C : Finset α))
    {x y : α} (hx : x ∈ C) (hy : y ∉ C) :
    ¬ (combineSubsetPerm C γ τ).SameCycle x y := by
  let hyD : y ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
  have hx' : sumComplFinsetEquiv C (.inl ⟨x, hx⟩) = x := rfl
  have hy' : sumComplFinsetEquiv C (.inr ⟨y, hyD⟩) = y := rfl
  rw [← hx', ← hy']
  rintro ⟨k, hk⟩
  rw [combineSubsetPerm_zpow_apply, (sumComplFinsetEquiv C).injective.eq_iff] at hk
  exact not_sameCycle_sumCongr_inl_inr γ τ ⟨x, hx⟩ ⟨y, hyD⟩ ⟨k, hk⟩

private lemma exists_combineSubsetPerm_of_sameCycle_invariant {α : Type*} [Fintype α]
    [DecidableEq α] (C : Finset α) (σ : Perm α) (hinv : ∀ x ∈ C, σ x ∈ C) :
    ∃ p : Perm C × Perm (Finset.univ \ C : Finset α),
      combineSubsetPerm C p.1 p.2 = σ := by
  have hinv_iff : ∀ x, σ x ∈ C ↔ x ∈ C := by
    intro x
    refine ⟨fun hx ↦ ?_, hinv x⟩
    by_contra hnx
    have himg : C.image σ ⊆ C := by
      rintro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact hinv z hz
    have heq : C.image σ = C :=
      Finset.eq_of_subset_of_card_le himg (by rw [Finset.card_image_of_injective _ σ.injective])
    have : σ x ∈ C.image σ := by rw [heq]; exact hx
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp this
    exact hnx (σ.injective hzx ▸ hz)
  refine ⟨⟨σ.subtypePerm hinv_iff,
    σ.subtypePerm (fun x ↦ by simp [Finset.mem_sdiff, hinv_iff x])⟩, ?_⟩
  ext x
  by_cases hx : x ∈ C
  · rw [combineSubsetPerm_apply_mem C _ _ hx]; rfl
  · rw [combineSubsetPerm_apply_notMem C _ _ hx]; rfl

private lemma forall_sameCycle_iff_cycleType_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (x₀ : α) (γ : Perm α) :
    (∀ y : α, γ.SameCycle x₀ y) ↔ γ.cycleType = {Fintype.card α} := by
  constructor
  · intro hall
    have hfull := fullCycleType_of_forall_sameCycle γ hall
    rw [← filter_fullCycleType_eq_cycleType, hfull]
    simp [hcard]
  · intro hcyc y
    obtain ⟨hcycle, hsupp⟩ := cycleType_eq_singleton_iff.mp hcyc
    have huniv : γ.support = Finset.univ := Finset.eq_univ_of_card _ hsupp
    have hx0 : x₀ ∈ γ.support := by rw [huniv]; exact Finset.mem_univ _
    have hy0 : y ∈ γ.support := by rw [huniv]; exact Finset.mem_univ _
    exact hcycle.sameCycle (mem_support.mp hx0) (mem_support.mp hy0)

private def lastFin {N : ℕ} (hN : 2 ≤ N) : Fin N := ⟨N - 1, by omega⟩

private abbrev OtherParticipants (N : ℕ) (hN : 2 ≤ N) := {y : Fin N // y ≠ lastFin hN}

private lemma card_otherParticipants {N : ℕ} (hN : 2 ≤ N) :
    Fintype.card (OtherParticipants N hN) = N - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private def cycleSetOf {N : ℕ} (hN : 2 ≤ N) (S : Finset (OtherParticipants N hN)) :
    Finset (Fin N) :=
  insert (lastFin hN) (S.map (Function.Embedding.subtype _))

private def complCycleSetOf {N : ℕ} (hN : 2 ≤ N) (S : Finset (OtherParticipants N hN)) :
    Finset (Fin N) :=
  Finset.univ \ cycleSetOf hN S

private lemma lastFin_mem_cycleSetOf {N : ℕ} (hN : 2 ≤ N)
    (S : Finset (OtherParticipants N hN)) :
    lastFin hN ∈ cycleSetOf hN S :=
  Finset.mem_insert_self _ _

private lemma card_cycleSetOf {N : ℕ} (hN : 2 ≤ N)
    (S : Finset (OtherParticipants N hN)) :
    (cycleSetOf hN S).card = S.card + 1 := by
  have hnotMem : lastFin hN ∉ S.map (Function.Embedding.subtype _) := by
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    rintro ⟨y, hy, _, rfl⟩
    exact hy rfl
  rw [cycleSetOf, Finset.card_insert_of_notMem hnotMem, Finset.card_map]

private lemma card_complCycleSetOf {N : ℕ} (hN : 2 ≤ N)
    (S : Finset (OtherParticipants N hN)) :
    (complCycleSetOf hN S).card = N - (S.card + 1) := by
  rw [complCycleSetOf, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_cycleSetOf]

private noncomputable def tailSet {N : ℕ} (hN : 2 ≤ N) (σ : Perm (Fin N)) :
    Finset (OtherParticipants N hN) :=
  Finset.univ.filter fun u ↦ σ.SameCycle (lastFin hN) u.1

private lemma cycleSetOf_tailSet {N : ℕ} (hN : 2 ≤ N) (σ : Perm (Fin N)) :
    cycleSetOf hN (tailSet hN σ) = Finset.univ.filter fun y ↦ σ.SameCycle (lastFin hN) y := by
  ext y
  simp only [cycleSetOf, tailSet, Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype,
    Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro (rfl | ⟨u, hu, hsc, rfl⟩)
    · exact SameCycle.refl σ _
    · exact hsc
  · intro hsc
    by_cases hy : y = lastFin hN
    · exact Or.inl hy
    · exact Or.inr ⟨y, hy, hsc, rfl⟩

private lemma one_le_card_tailSet_of_mem_derangements {N : ℕ} (hN : 2 ≤ N) {σ : Perm (Fin N)}
    (hσ : σ ∈ derangements (Fin N)) :
    1 ≤ (tailSet hN σ).card := by
  have hne : σ (lastFin hN) ≠ lastFin hN := hσ (lastFin hN)
  have hmem : (⟨σ (lastFin hN), hne⟩ : OtherParticipants N hN) ∈ tailSet hN σ := by
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, by simp⟩
  exact Finset.card_pos.mpr ⟨_, hmem⟩

private lemma card_fiber_tailSet {N : ℕ} (hN : 2 ≤ N)
    (S : Finset (OtherParticipants N hN)) (hS : 1 ≤ S.card) :
    ((twoCycleDerangements N).filter fun σ ↦ tailSet hN σ = S).card =
      S.card.factorial *
        (Finset.univ.filter fun τ : Perm (complCycleSetOf hN S) ↦
          τ ∈ derangements (complCycleSetOf hN S) ∧
            (S.card = 1 ∨ 2 ∈ τ.cycleType)).card := by
  classical
  let C := cycleSetOf hN S
  let D : Finset (Fin N) := complCycleSetOf hN S
  let A : Finset (Perm C) := Finset.univ.filter fun γ ↦ γ.cycleType = {S.card + 1}
  let B : Finset (Perm D) := Finset.univ.filter fun τ ↦
    τ ∈ derangements D ∧ (S.card = 1 ∨ 2 ∈ τ.cycleType)
  have hCcard : Fintype.card C = S.card + 1 := by
    rw [Fintype.card_coe, card_cycleSetOf]
  have hAcard : A.card = S.card.factorial := by
    have h := Equiv.Perm.card_of_cycleType_singleton (α := C)
      (by omega : 2 ≤ S.card + 1) (by rw [hCcard])
    rw [hCcard, Nat.add_sub_cancel, Nat.choose_self, mul_one] at h
    convert h using 2
  have hbij : ((twoCycleDerangements N).filter fun σ ↦ tailSet hN σ = S).card =
      (A ×ˢ B).card := by
    refine Finset.card_bij'
      (s := (twoCycleDerangements N).filter fun σ ↦ tailSet hN σ = S)
      (t := A ×ˢ B)
      (fun σ hσ ↦ by
        have hSσ : tailSet hN σ = S := (Finset.mem_filter.mp hσ).2
        have hCinv : ∀ x ∈ C, σ x ∈ C := by
          intro x hx
          dsimp only [C] at hx ⊢
          rw [← hSσ, cycleSetOf_tailSet, Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, hx.2.trans ⟨1, by simp⟩⟩
        exact Classical.choose (exists_combineSubsetPerm_of_sameCycle_invariant C σ hCinv))
      (fun p _ ↦ combineSubsetPerm C p.1 p.2)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hσP, hSσ⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hσder, hσ2⟩ := mem_twoCycleDerangements_iff.mp hσP
      have hCinv : ∀ x ∈ C, σ x ∈ C := by
        intro x hx
        dsimp only [C] at hx ⊢
        rw [← hSσ, cycleSetOf_tailSet, Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2.trans ⟨1, by simp⟩⟩
      set ex := exists_combineSubsetPerm_of_sameCycle_invariant C σ hCinv
      have hp : combineSubsetPerm C (Classical.choose ex).1 (Classical.choose ex).2 = σ :=
        Classical.choose_spec ex
      set γ := (Classical.choose ex).1
      set τ := (Classical.choose ex).2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · change γ.cycleType = {S.card + 1}
        rw [← hCcard, ← forall_sameCycle_iff_cycleType_eq_singleton (by omega)
          ⟨lastFin hN, lastFin_mem_cycleSetOf hN S⟩ γ]
        rintro ⟨y, hy⟩
        rw [← sameCycle_combineSubsetPerm_of_mem C γ τ (lastFin_mem_cycleSetOf hN S) hy, hp]
        have hy' : y ∈ cycleSetOf hN (tailSet hN σ) := hSσ.symm ▸ hy
        rw [cycleSetOf_tailSet, Finset.mem_filter] at hy'
        exact hy'.2
      · intro x
        have hne := hσder x.1
        rw [← hp, combineSubsetPerm_apply_notMem C γ τ (Finset.mem_sdiff.mp x.2).2] at hne
        exact fun h ↦ hne (congrArg Subtype.val h)
      · rw [← hp, cycleType_combineSubsetPerm, Multiset.mem_add] at hσ2
        rcases eq_or_lt_of_le hS with h1 | h2
        · exact Or.inl h1.symm
        · refine Or.inr ?_
          rcases hσ2 with hγ2 | hτ2
          · have hγcyc : γ.cycleType = {S.card + 1} := by
              rw [← hCcard, ← forall_sameCycle_iff_cycleType_eq_singleton (by omega)
                ⟨lastFin hN, lastFin_mem_cycleSetOf hN S⟩ γ]
              rintro ⟨y, hy⟩
              rw [← sameCycle_combineSubsetPerm_of_mem C γ τ (lastFin_mem_cycleSetOf hN S) hy, hp]
              have hy' : y ∈ cycleSetOf hN (tailSet hN σ) := hSσ.symm ▸ hy
              rw [cycleSetOf_tailSet, Finset.mem_filter] at hy'
              exact hy'.2
            rw [hγcyc, Multiset.mem_singleton] at hγ2
            omega
          · exact hτ2
    · intro p hp
      dsimp only [C, D, complCycleSetOf] at p hp ⊢
      obtain ⟨hγ, hτ⟩ := Finset.mem_product.mp hp
      have hγcyc : p.1.cycleType = {S.card + 1} := (Finset.mem_filter.mp hγ).2
      obtain ⟨_, hτder, h2⟩ := Finset.mem_filter.mp hτ
      change p.2 ∈ derangements ↥(Finset.univ \ cycleSetOf hN S) at hτder
      have hcyc_comb :
          (combineSubsetPerm (cycleSetOf hN S) p.1 p.2).cycleType =
            {S.card + 1} + p.2.cycleType := by
        rw [cycleType_combineSubsetPerm, hγcyc]
      have hsum :
          (combineSubsetPerm (cycleSetOf hN S) p.1 p.2).cycleType.sum =
            Fintype.card (Fin N) := by
        rw [hcyc_comb, Multiset.sum_add, Multiset.sum_singleton,
          mem_derangements_iff_sum_cycleType_eq_card.mp hτder, Fintype.card_coe]
        change S.card + 1 + (complCycleSetOf hN S).card = Fintype.card (Fin N)
        rw [card_complCycleSetOf, Fintype.card_fin]
        have hle : S.card + 1 ≤ N := by
          have hsub : S.card ≤ Fintype.card (OtherParticipants N hN) := Finset.card_le_univ S
          rw [card_otherParticipants] at hsub
          omega
        omega
      have h2mem : 2 ∈ (combineSubsetPerm C p.1 p.2).cycleType := by
        rw [hcyc_comb, Multiset.mem_add]
        rcases h2 with h1 | hτ2
        · exact Or.inl (by rw [h1]; simp)
        · exact Or.inr hτ2
      refine Finset.mem_filter.mpr ⟨mem_twoCycleDerangements_iff.mpr
        ⟨mem_derangements_iff_sum_cycleType_eq_card.mpr hsum, h2mem⟩, ?_⟩
      ext u
      simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hu : u ∈ S
      · refine ⟨fun _ ↦ hu, fun _ ↦ ?_⟩
        have huC : u.1 ∈ C := Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
        rw [sameCycle_combineSubsetPerm_of_mem C p.1 p.2 (lastFin_mem_cycleSetOf hN S) huC]
        have hall := (forall_sameCycle_iff_cycleType_eq_singleton
          (by rw [Fintype.card_coe, card_cycleSetOf]; omega)
          ⟨lastFin hN, lastFin_mem_cycleSetOf hN S⟩ p.1).mpr (by rw [hCcard]; exact hγcyc)
        exact hall ⟨u.1, huC⟩
      · refine ⟨fun hsc ↦ False.elim ?_, fun h ↦ absurd h hu⟩
        have huC : u.1 ∉ C := by
          simp only [C, cycleSetOf, Finset.mem_insert, Finset.mem_map,
            Function.Embedding.coe_subtype, Subtype.exists, not_or]
          refine ⟨u.2, ?_⟩
          rintro ⟨y, hy, hmem, rfl⟩
          exact hu hmem
        exact not_sameCycle_combineSubsetPerm_of_mem_of_notMem C p.1 p.2
          (lastFin_mem_cycleSetOf hN S) huC hsc
    · intro σ hσ
      obtain ⟨_, hSσ⟩ := Finset.mem_filter.mp hσ
      have hCinv : ∀ x ∈ C, σ x ∈ C := by
        intro x hx
        dsimp only [C] at hx ⊢
        rw [← hSσ, cycleSetOf_tailSet, Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2.trans ⟨1, by simp⟩⟩
      exact Classical.choose_spec (exists_combineSubsetPerm_of_sameCycle_invariant C σ hCinv)
    · intro p _
      have hCinv : ∀ x ∈ C, combineSubsetPerm C p.1 p.2 x ∈ C := by
        intro x hx
        rw [combineSubsetPerm_apply_mem C p.1 p.2 hx]
        exact (p.1 ⟨x, hx⟩).2
      exact combineSubsetPerm_injective C
        (Classical.choose_spec
          (exists_combineSubsetPerm_of_sameCycle_invariant C (combineSubsetPerm C p.1 p.2) hCinv))
  rw [hbij, Finset.card_product, hAcard]

private lemma card_twoCycleDerangements_subtype {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (hk : Fintype.card α = k) :
    (Finset.univ.filter fun τ : Perm α ↦ τ ∈ derangements α ∧ 2 ∈ τ.cycleType).card =
      (twoCycleDerangements k).card := by
  classical
  let e : α ≃ Fin k := Fintype.equivFinOfCardEq hk
  refine Finset.card_bij (fun τ _ ↦ e.permCongr τ) ?_ ?_ ?_
  · intro τ hτ
    obtain ⟨_, hτder, hτ2⟩ := Finset.mem_filter.mp hτ
    rw [mem_twoCycleDerangements_iff]
    refine ⟨mem_derangements_iff_sum_cycleType_eq_card.mpr ?_, ?_⟩
    · rw [cycleType_permCongr, mem_derangements_iff_sum_cycleType_eq_card.mp hτder,
        Fintype.card_fin, hk]
    · rwa [cycleType_permCongr]
  · intro τ₁ _ τ₂ _ h
    exact e.permCongr.injective h
  · intro σ hσ
    obtain ⟨hσder, hσ2⟩ := mem_twoCycleDerangements_iff.mp hσ
    refine ⟨e.symm.permCongr σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [mem_derangements_iff_sum_cycleType_eq_card, cycleType_permCongr,
        mem_derangements_iff_sum_cycleType_eq_card.mp hσder, Fintype.card_fin, hk]
    · rwa [cycleType_permCongr]
    · ext x; simp

/-- **First recursion (Eq. (8), binomial-factorial form).** For $N \ge 2$,
\[
  |P_N| = \sum_{k=3}^{N-2} \binom{N-1}{k-1}(k-1)! \, |P_{N-k}| + |F_{N-2}|(N-1),
\]
obtained by partitioning $P_N$ according to the length $k$ of the cycle containing $N$. -/
theorem card_twoCycleDerangements_rec_binom {N : ℕ} (hN : 2 ≤ N) :
    (twoCycleDerangements N).card =
      (∑ k ∈ Finset.Icc 3 (N - 2),
        (N - 1).choose (k - 1) * (k - 1).factorial * (twoCycleDerangements (N - k)).card) +
      numDerangements (N - 2) * (N - 1) := by
  classical
  let U := OtherParticipants N hN
  let T : Finset (Finset U) := Finset.univ.filter fun S ↦ 1 ≤ S.card
  have hmaps : ∀ σ ∈ twoCycleDerangements N, tailSet hN σ ∈ T := by
    intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      one_le_card_tailSet_of_mem_derangements hN (mem_twoCycleDerangements_iff.mp hσ).1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ T, ((twoCycleDerangements N).filter fun σ ↦ tailSet hN σ = S).card =
      if S.card = 1 then numDerangements (N - 2)
      else S.card.factorial * (twoCycleDerangements (N - (S.card + 1))).card := by
    intro S hS
    have hS1 : 1 ≤ S.card := (Finset.mem_filter.mp hS).2
    rw [card_fiber_tailSet hN S hS1]
    split_ifs with h1
    · have hfac : S.card.factorial = 1 := by rw [h1]; rfl
      rw [hfac, one_mul]
      have hset : (Finset.univ.filter fun τ : Perm (complCycleSetOf hN S) ↦
          τ ∈ derangements (complCycleSetOf hN S) ∧
            (S.card = 1 ∨ 2 ∈ τ.cycleType)) =
          (derangements (complCycleSetOf hN S)).toFinset := by
        ext τ
        simp [h1]
      rw [hset, Set.toFinset_card, card_derangements_eq_numDerangements, Fintype.card_coe,
        card_complCycleSetOf, h1]
    · have hset : (Finset.univ.filter fun τ : Perm (complCycleSetOf hN S) ↦
          τ ∈ derangements (complCycleSetOf hN S) ∧
            (S.card = 1 ∨ 2 ∈ τ.cycleType)) =
          (Finset.univ.filter fun τ : Perm (complCycleSetOf hN S) ↦
            τ ∈ derangements (complCycleSetOf hN S) ∧
              2 ∈ τ.cycleType) := by
        ext τ
        simp [h1]
      rw [hset, card_twoCycleDerangements_subtype (N - (S.card + 1))
        (by rw [Fintype.card_coe, card_complCycleSetOf])]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter_add_sum_filter_not T (fun S ↦ S.card = 1)]
  have hT1 : T.filter (fun S ↦ S.card = 1) = (Finset.univ : Finset U).powersetCard 1 := by
    ext S
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
  have hsum1 :
      (∑ S ∈ T.filter (fun S ↦ S.card = 1),
        if S.card = 1 then numDerangements (N - 2)
        else S.card.factorial * (twoCycleDerangements (N - (S.card + 1))).card) =
      numDerangements (N - 2) * (N - 1) := by
    have hcongr :
        (∑ S ∈ T.filter (fun S ↦ S.card = 1),
          if S.card = 1 then numDerangements (N - 2)
          else S.card.factorial * (twoCycleDerangements (N - (S.card + 1))).card) =
        ∑ _S ∈ T.filter (fun S ↦ S.card = 1), numDerangements (N - 2) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [ite_eq_left (Finset.mem_filter.mp hS).2]
    rw [hcongr, Finset.sum_const, hT1, Finset.card_powersetCard, Finset.card_univ,
      card_otherParticipants, Nat.choose_one_right, smul_eq_mul, mul_comm]
  rw [hsum1, add_comm]
  congr 1
  have hT2 : T.filter (fun S ↦ ¬ S.card = 1) =
      Finset.univ.filter (fun S : Finset U ↦ 2 ≤ S.card) := by
    ext S
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcongr2 :
      (∑ S ∈ T.filter (fun S ↦ ¬ S.card = 1),
        if S.card = 1 then numDerangements (N - 2)
        else S.card.factorial * (twoCycleDerangements (N - (S.card + 1))).card) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset U ↦ 2 ≤ S.card),
        S.card.factorial * (twoCycleDerangements (N - (S.card + 1))).card := by
    rw [hT2]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hge2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
    rw [ite_eq_right (by omega)]
  rw [hcongr2]
  have hmaps2 : ∀ S ∈ Finset.univ.filter (fun S : Finset U ↦ 2 ≤ S.card),
      S.card ∈ Finset.Icc 2 (N - 1) := by
    intro S hS
    have hge2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
    have hle : S.card ≤ Fintype.card U := Finset.card_le_univ S
    rw [card_otherParticipants] at hle
    exact Finset.mem_Icc.mpr ⟨hge2, hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
  have hfib_m : ∀ m ∈ Finset.Icc 2 (N - 1),
      (∑ S ∈ (Finset.univ.filter (fun S : Finset U ↦ 2 ≤ S.card)).filter (fun S ↦ S.card = m),
        S.card.factorial * (twoCycleDerangements (N - (S.card + 1))).card) =
      (N - 1).choose m * m.factorial * (twoCycleDerangements (N - (m + 1))).card := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hset : (Finset.univ.filter (fun S : Finset U ↦ 2 ≤ S.card)).filter (fun S ↦ S.card = m) =
        (Finset.univ : Finset U).powersetCard m := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
    have hcongr_m :
        (∑ S ∈ (Finset.univ.filter (fun S : Finset U ↦ 2 ≤ S.card)).filter (fun S ↦ S.card = m),
          S.card.factorial * (twoCycleDerangements (N - (S.card + 1))).card) =
        ∑ _S ∈ (Finset.univ : Finset U).powersetCard m,
          m.factorial * (twoCycleDerangements (N - (m + 1))).card := by
      rw [hset]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hcongr_m, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      card_otherParticipants, smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl hfib_m]
  have hdrop :
      (∑ m ∈ Finset.Icc 2 (N - 1),
        (N - 1).choose m * m.factorial * (twoCycleDerangements (N - (m + 1))).card) =
      ∑ m ∈ Finset.Icc 2 (N - 3),
        (N - 1).choose m * m.factorial * (twoCycleDerangements (N - (m + 1))).card := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hnot ↦ ?_
    obtain ⟨hm2, hm1⟩ := Finset.mem_Icc.mp hm
    simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
    have hgt : N - 3 < m := hnot.resolve_left (by omega)
    have hrem : N - (m + 1) = 0 ∨ N - (m + 1) = 1 := by omega
    rcases hrem with h0 | h1
    · rw [h0, card_twoCycleDerangements_zero, mul_zero]
    · rw [h1, card_twoCycleDerangements_one, mul_zero]
  rw [hdrop]
  refine Finset.sum_nbij' (fun m ↦ m + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm2, hm3⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    obtain ⟨hk3, hk2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m _
    omega
  · intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    omega
  · intro m _
    simp only [Nat.add_sub_cancel]

/-- **First recursion (Eq. (8), factorial-quotient form).** For $N \ge 2$,
\[
  |P_N| = \sum_{k=2}^{N-3} |P_k| \cdot \frac{(N-1)!}{k!} + |F_{N-2}|(N-1).
\] -/
theorem card_twoCycleDerangements_rec_factorial {N : ℕ} (hN : 2 ≤ N) :
    ((twoCycleDerangements N).card : ℚ) =
      (∑ k ∈ Finset.Icc 2 (N - 3),
        ((twoCycleDerangements k).card : ℚ) * ((N - 1).factorial : ℚ) / (k.factorial : ℚ)) +
      (numDerangements (N - 2) : ℚ) * (N - 1) := by
  have hq : ((twoCycleDerangements N).card : ℚ) =
      (∑ k ∈ Finset.Icc 3 (N - 2),
        (((N - 1).choose (k - 1) * (k - 1).factorial *
          (twoCycleDerangements (N - k)).card : ℕ) : ℚ)) +
      (numDerangements (N - 2) : ℚ) * ((N - 1 : ℕ) : ℚ) := by
    exact_mod_cast card_twoCycleDerangements_rec_binom hN
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hq
  rw [hq]
  congr 1
  refine Finset.sum_nbij' (fun k ↦ N - k) (fun j ↦ N - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk3, hk2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    obtain ⟨hj2, hj3⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    have hk2 : k ≤ N - 2 := (Finset.mem_Icc.mp hk).2
    omega
  · intro j hj
    have hj3 : j ≤ N - 3 := (Finset.mem_Icc.mp hj).2
    omega
  · intro k hk
    obtain ⟨hk3, hk2⟩ := Finset.mem_Icc.mp hk
    have hle : k - 1 ≤ N - 1 := by omega
    have hsub : (N - 1) - (k - 1) = N - k := by omega
    have hch : ((N - 1).choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ) *
        ((N - k).factorial : ℚ) = ((N - 1).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at hnat
      exact_mod_cast hnat
    have hfac0 : ((N - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
    push_cast
    rw [← hch]
    field_simp [hfac0]

end FirstRecursion

/-! ### Three-Term Recursion (Eq. (11)) and Exact Table ($0 \le N \le 10$) -/

section ThreeTermRecursion

/-- **Simplified three-term recursion (Eq. (11)).** For every $N \ge 4$,
\[
  |P_N| = (N - 1)\bigl(|P_{N-1}| + |P_{N-3}|(N - 2) + (-1)^N\bigr).
\] -/
theorem card_twoCycleDerangements_rec_three_term {N : ℕ} (hN : 4 ≤ N) :
    ((twoCycleDerangements N).card : ℤ) =
      (N - 1 : ℤ) * (((twoCycleDerangements (N - 1)).card : ℤ) +
        ((twoCycleDerangements (N - 3)).card : ℤ) * (N - 2 : ℤ) + (-1 : ℤ) ^ N) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rcases eq_or_lt_of_le hN with rfl | hN5
  · have h4 := card_twoCycleDerangements_rec_factorial (N := 4) (by omega)
    have h3 := card_twoCycleDerangements_rec_factorial (N := 3) (by omega)
    simp only [Nat.reduceSub, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 1),
      Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 0)] at h4 h3
    have hd2 : (numDerangements 2 : ℚ) = 1 := rfl
    have hd1 : (numDerangements 1 : ℚ) = 0 := rfl
    rw [h4, h3, show 4 - 3 = 1 by omega, card_twoCycleDerangements_one]
    simp only [Finset.sum_empty, zero_add, hd2, hd1, CharP.cast_eq_zero]
    norm_num
  · have hN_rec := card_twoCycleDerangements_rec_factorial (N := N) (by omega)
    have hNm1_rec := card_twoCycleDerangements_rec_factorial (N := N - 1) (by omega)
    have hIcc : Finset.Icc 2 (N - 3) = insert (N - 3) (Finset.Icc 2 (N - 4)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : N - 3 ∉ Finset.Icc 2 (N - 4) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotMem] at hN_rec
    have hNm1_sub : N - 1 - 3 = N - 4 := by omega
    have hNm1_sub2 : N - 1 - 2 = N - 3 := by omega
    have hNm1_sub1 : N - 1 - 1 = N - 2 := by omega
    rw [hNm1_sub, hNm1_sub2, hNm1_sub1] at hNm1_rec
    have hsum_scale :
        (∑ k ∈ Finset.Icc 2 (N - 4),
          ((twoCycleDerangements k).card : ℚ) * ((N - 1).factorial : ℚ) / (k.factorial : ℚ)) =
        ((N : ℚ) - 1) * ∑ k ∈ Finset.Icc 2 (N - 4),
          ((twoCycleDerangements k).card : ℚ) * ((N - 2).factorial : ℚ) / (k.factorial : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfac : ((N - 1).factorial : ℚ) = ((N : ℚ) - 1) * ((N - 2).factorial : ℚ) := by
        have hnat : (N - 1).factorial = (N - 1) * (N - 2).factorial := by
          rw [show N - 1 = (N - 2) + 1 by omega, Nat.factorial_succ]
        have hcast : (((N - 1).factorial : ℕ) : ℚ) =
            ((N - 1 : ℕ) : ℚ) * ((N - 2).factorial : ℚ) := by
          exact_mod_cast hnat
        rw [hcast, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hfac]
      ring
    have htop :
        ((twoCycleDerangements (N - 3)).card : ℚ) * ((N - 1).factorial : ℚ) /
          ((N - 3).factorial : ℚ) =
        ((twoCycleDerangements (N - 3)).card : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) := by
      have hfac : ((N - 1).factorial : ℚ) =
          ((N : ℚ) - 1) * ((N : ℚ) - 2) * ((N - 3).factorial : ℚ) := by
        have hnat : (N - 1).factorial = (N - 1) * ((N - 2) * (N - 3).factorial) := by
          have h1 : (N - 1).factorial = (N - 1) * (N - 2).factorial := by
            rw [show N - 1 = (N - 2) + 1 by omega, Nat.factorial_succ]
          have h2 : (N - 2).factorial = (N - 2) * (N - 3).factorial := by
            rw [show N - 2 = (N - 3) + 1 by omega, Nat.factorial_succ]
          rw [h1, h2]
        have hcast : (((N - 1).factorial : ℕ) : ℚ) =
            ((N - 1 : ℕ) : ℚ) * (((N - 2 : ℕ) : ℚ) * ((N - 3).factorial : ℚ)) := by
          exact_mod_cast hnat
        rw [hcast, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)]
        norm_num
        ring
      have hne : ((N - 3).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - 3))
      rw [hfac]
      field_simp [hne]
    have hder_diff :
        (numDerangements (N - 2) : ℚ) - (numDerangements (N - 3) : ℚ) * ((N : ℚ) - 2) =
          (-1 : ℚ) ^ N := by
      have hz := Nat.numDerangements_add_one_sub_self (N - 3)
      have hsub1 : N - 3 + 1 = N - 2 := by omega
      rw [hsub1] at hz
      have hq : ((numDerangements (N - 2) : ℚ) - (numDerangements (N - 3) : ℚ)) =
          ((N - 3 : ℕ) : ℚ) * (numDerangements (N - 3) : ℚ) + (-1 : ℚ) ^ (N - 2) := by
        exact_mod_cast hz
      have hpow : (-1 : ℚ) ^ N = (-1 : ℚ) ^ (N - 2) := by
        conv_lhs => rw [show N = (N - 2) + 2 by omega]
        rw [pow_add]
        norm_num
      rw [Nat.cast_sub (by omega : 3 ≤ N)] at hq
      rw [hpow]
      push_cast at hq ⊢
      linear_combination hq
    have hcast1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcast1] at hNm1_rec
    rw [hN_rec, htop, hsum_scale]
    linear_combination -((N : ℚ) - 1) * hNm1_rec + ((N : ℚ) - 1) * hder_diff

/-- Exact value $|P_4| = 3$ from the three-term recursion. -/
@[simp]
theorem card_twoCycleDerangements_four : (twoCycleDerangements 4).card = 3 := by
  have h := card_twoCycleDerangements_rec_three_term (N := 4) (by omega)
  simp only [Nat.reduceSub, card_twoCycleDerangements_three, card_twoCycleDerangements_one,
    CharP.cast_eq_zero] at h
  omega

/-- Exact value $|P_5| = 20$ from the three-term recursion. -/
@[simp]
theorem card_twoCycleDerangements_five : (twoCycleDerangements 5).card = 20 := by
  have h := card_twoCycleDerangements_rec_three_term (N := 5) (by omega)
  simp only [Nat.reduceSub, card_twoCycleDerangements_four, card_twoCycleDerangements_two] at h
  omega

/-- Exact value $|P_6| = 105$ from the three-term recursion. -/
@[simp]
theorem card_twoCycleDerangements_six : (twoCycleDerangements 6).card = 105 := by
  have h := card_twoCycleDerangements_rec_three_term (N := 6) (by omega)
  simp only [Nat.reduceSub, card_twoCycleDerangements_five, card_twoCycleDerangements_three,
    CharP.cast_eq_zero] at h
  omega

/-- Exact value $|P_7| = 714$ from the three-term recursion. -/
@[simp]
theorem card_twoCycleDerangements_seven : (twoCycleDerangements 7).card = 714 := by
  have h := card_twoCycleDerangements_rec_three_term (N := 7) (by omega)
  simp only [Nat.reduceSub, card_twoCycleDerangements_six, card_twoCycleDerangements_four] at h
  omega

/-- Exact value $|P_8| = 5845$ from the three-term recursion. -/
@[simp]
theorem card_twoCycleDerangements_eight : (twoCycleDerangements 8).card = 5845 := by
  have h := card_twoCycleDerangements_rec_three_term (N := 8) (by omega)
  simp only [Nat.reduceSub, card_twoCycleDerangements_seven, card_twoCycleDerangements_five] at h
  omega

/-- Exact value $|P_9| = 52632$ from the three-term recursion. -/
@[simp]
theorem card_twoCycleDerangements_nine : (twoCycleDerangements 9).card = 52632 := by
  have h := card_twoCycleDerangements_rec_three_term (N := 9) (by omega)
  simp only [Nat.reduceSub, card_twoCycleDerangements_eight, card_twoCycleDerangements_six] at h
  omega

/-- Exact value $|P_{10}| = 525105$ from the three-term recursion. -/
@[simp]
theorem card_twoCycleDerangements_ten : (twoCycleDerangements 10).card = 525105 := by
  have h := card_twoCycleDerangements_rec_three_term (N := 10) (by omega)
  simp only [Nat.reduceSub, card_twoCycleDerangements_nine, card_twoCycleDerangements_seven] at h
  omega

/-- Verification of the complete table of $|P_N|$ for $0 \le N \le 10$ in Section III.B:
$0, 0, 1, 0, 3, 20, 105, 714, 5845, 52632, 525105$. -/
theorem card_twoCycleDerangements_table :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map fun N ↦ (twoCycleDerangements N).card) =
      [0, 0, 1, 0, 3, 20, 105, 714, 5845, 52632, 525105] := by
  simp

end ThreeTermRecursion

/-! ### Indicator Recursion (Eq. (12)) -/

section IndicatorRecursion

/-- **Indicator recursion (Eq. (12)).** For every $N \ge 2$,
\[
  |P_N| = \sum_{k=0}^N \frac{(N-1)!}{(N-k)!} \cdot |P_{N-k}| \cdot \chi_{k \ge 3} + |F_{N-2}|(N-1).
\] -/
theorem card_twoCycleDerangements_rec_indicator {N : ℕ} (hN : 2 ≤ N) :
    ((twoCycleDerangements N).card : ℚ) =
      (∑ k ∈ Finset.range (N + 1),
        if 3 ≤ k then
          ((N - 1).factorial : ℚ) / ((N - k).factorial : ℚ) *
            ((twoCycleDerangements (N - k)).card : ℚ)
        else 0) +
      (numDerangements (N - 2) : ℚ) * (N - 1) := by
  have hq : ((twoCycleDerangements N).card : ℚ) =
      (∑ k ∈ Finset.Icc 3 (N - 2),
        (((N - 1).choose (k - 1) * (k - 1).factorial *
          (twoCycleDerangements (N - k)).card : ℕ) : ℚ)) +
      (numDerangements (N - 2) : ℚ) * ((N - 1 : ℕ) : ℚ) := by
    exact_mod_cast card_twoCycleDerangements_rec_binom hN
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hq
  rw [hq]
  congr 1
  symm
  have hsub : Finset.Icc 3 (N - 2) ⊆ Finset.range (N + 1) := by
    intro k hk
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk3, hk2⟩ := Finset.mem_Icc.mp hk
    rw [ite_eq_left hk3]
    have hle : k - 1 ≤ N - 1 := by omega
    have hsubk : (N - 1) - (k - 1) = N - k := by omega
    have hch : ((N - 1).choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ) *
        ((N - k).factorial : ℚ) = ((N - 1).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsubk] at hnat
      exact_mod_cast hnat
    have hfac0 : ((N - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
    push_cast
    rw [← hch]
    field_simp [hfac0]
  · intro k hk hnot
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt3 | hgt2
    · exact ite_eq_right (by omega)
    · split_ifs with hk3
      · have hrem : N - k = 0 ∨ N - k = 1 := by omega
        rcases hrem with h0 | h1
        · rw [h0, card_twoCycleDerangements_zero, Nat.cast_zero, mul_zero]
        · rw [h1, card_twoCycleDerangements_one, Nat.cast_zero, mul_zero]
      · rfl

end IndicatorRecursion

/-! ### Exponential Generating Function ODE, Closed Form, and Double-Sum Expansion -/

section GeneratingFunction

/-- The exponential generating function $p(x) = \sum_{N=0}^\infty |P_N| \frac{x^N}{N!}$ as a
formal power series over $\mathbb{Q}$. -/
noncomputable def twoCycleDerangementsEgf : PowerSeries ℚ :=
  PowerSeries.egf fun N ↦ ((twoCycleDerangements N).card : ℚ)

theorem twoCycleDerangementsEgf_def :
    twoCycleDerangementsEgf = PowerSeries.egf fun N ↦ ((twoCycleDerangements N).card : ℚ) := by
  unfold twoCycleDerangementsEgf; rfl

@[simp]
theorem coeff_twoCycleDerangementsEgf (N : ℕ) :
    PowerSeries.coeff N twoCycleDerangementsEgf =
      ((twoCycleDerangements N).card : ℚ) / (N.factorial : ℚ) := by
  rw [twoCycleDerangementsEgf_def, PowerSeries.coeff_egf, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

@[simp]
theorem constantCoeff_twoCycleDerangementsEgf :
    PowerSeries.constantCoeff twoCycleDerangementsEgf = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twoCycleDerangementsEgf]
  simp

/-- **Formal differential equation for the exponential generating function of $|P_N|$:**
\[
  (1 - X) p'(X) = X^2 p(X) + X e^{-X}, \quad p(0) = 0.
\] -/
theorem twoCycleDerangementsEgf_ode :
    (1 - PowerSeries.X) * PowerSeries.derivative twoCycleDerangementsEgf =
      PowerSeries.X ^ 2 * twoCycleDerangementsEgf +
        PowerSeries.X * PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub,
      PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, sub_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
      coeff_twoCycleDerangementsEgf]
    simp [sq, mul_assoc]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, coeff_twoCycleDerangementsEgf, coeff_twoCycleDerangementsEgf,
      map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply]
    cases m with
    | zero =>
      rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
      simp
      norm_num
    | succ r =>
      have hX2 : PowerSeries.coeff (r + 2)
          (PowerSeries.X ^ 2 * twoCycleDerangementsEgf) =
          PowerSeries.coeff r twoCycleDerangementsEgf := by
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      rw [hX2, coeff_twoCycleDerangementsEgf]
      cases r with
      | zero =>
        simp
        norm_num
      | succ s =>
        have hN : 4 ≤ s + 4 := by omega
        have hrec := card_twoCycleDerangements_rec_three_term hN
        have hsub3 : s + 4 - 3 = s + 1 := by omega
        rw [hsub3] at hrec
        have hrecq : ((twoCycleDerangements (s + 4)).card : ℚ) =
            ((s + 3 : ℕ) : ℚ) * (((twoCycleDerangements (s + 3)).card : ℚ) +
              ((twoCycleDerangements (s + 1)).card : ℚ) * ((s + 2 : ℕ) : ℚ) +
                (-1 : ℚ) ^ (s + 4)) := by
          have hcast : (((twoCycleDerangements (s + 4)).card : ℤ) : ℚ) =
              ((((s + 4 : ℤ) - 1) * (((twoCycleDerangements (s + 3)).card : ℤ) +
                ((twoCycleDerangements (s + 1)).card : ℤ) * ((s + 4 : ℤ) - 2) +
                  (-1 : ℤ) ^ (s + 4)) : ℤ) : ℚ) := by
            exact_mod_cast hrec
          push_cast at hcast ⊢
          linear_combination hcast
        have hfac0 : ((s + 4).factorial : ℚ) =
            ((s + 4 : ℕ) : ℚ) * ((s + 3).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_succ (s + 3)
        have hfac1 : ((s + 3).factorial : ℚ) =
            ((s + 3 : ℕ) : ℚ) * ((s + 2).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_succ (s + 2)
        have hfac2 : ((s + 2).factorial : ℚ) =
            ((s + 2 : ℕ) : ℚ) * ((s + 1).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_succ (s + 1)
        have hpow : (-1 : ℚ) ^ (s + 4) = (-1 : ℚ) ^ (s + 2) := by
          rw [show s + 4 = (s + 2) + 2 by omega, pow_add]
          norm_num
        have hne0 : ((s + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s + 1))
        have hne1 : (2 : ℚ) + (s : ℚ) ≠ 0 := by positivity
        have hne2 : (3 : ℚ) + (s : ℚ) ≠ 0 := by positivity
        have hne3 : (4 : ℚ) + (s : ℚ) ≠ 0 := by positivity
        rw [hrecq, hfac0, hfac1, hfac2, hpow]
        push_cast
        field_simp [hne0, hne1, hne2, hne3]
        ring

/-- Formal power series closed form $(1 - X)^{-1} \bigl(e^{-X} - e^{-X} e^{-X^2 / 2}\bigr)$. -/
noncomputable def twoCycleDerangementsFormalClosedForm : PowerSeries ℚ :=
  (PowerSeries.mk fun _ ↦ (1 : ℚ)) *
    (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) -
      PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) *
        PowerSeries.expand 2 (by decide) (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)))

theorem twoCycleDerangementsFormalClosedForm_def :
    twoCycleDerangementsFormalClosedForm =
      (PowerSeries.mk fun _ ↦ (1 : ℚ)) *
        (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) -
          PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) *
            PowerSeries.expand 2 (by decide)
              (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ))) := by
  unfold twoCycleDerangementsFormalClosedForm; rfl

private lemma one_sub_X_mul_geomSeries :
    (1 - PowerSeries.X) * (PowerSeries.mk fun _ ↦ (1 : ℚ)) = 1 := by
  ext n
  cases n with
  | zero =>
    simp [sub_mul, PowerSeries.coeff_one]
  | succ k =>
    simp [sub_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]

private lemma one_sub_X_mul_derivative_geomSeries :
    (1 - PowerSeries.X) * PowerSeries.derivative (PowerSeries.mk fun _ ↦ (1 : ℚ)) =
      PowerSeries.mk fun _ ↦ (1 : ℚ) := by
  have h := congrArg PowerSeries.derivative one_sub_X_mul_geomSeries
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
    zero_sub, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

private lemma derivative_rescale_neg_one_exp :
    PowerSeries.derivative (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) =
      -(PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) := by
  ext n
  rw [map_neg, PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one, pow_succ]
  have hne1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hne2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne1, hne2]

private lemma derivative_expand_two_rescale_neg_half_exp :
    PowerSeries.derivative
        (PowerSeries.expand 2 (by decide)
          (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ))) =
      -PowerSeries.X *
        PowerSeries.expand 2 (by decide)
          (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)) := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_derivative, PowerSeries.coeff_expand]
  | succ m =>
    rw [neg_mul, map_neg, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    by_cases hm : 2 ∣ m
    · obtain ⟨k, rfl⟩ := hm
      have hdvd1 : 2 ∣ 2 * k := ⟨k, rfl⟩
      have hdvd2 : 2 ∣ 2 * k + 1 + 1 := ⟨k + 1, by ring⟩
      have hdiv1 : (2 * k) / 2 = k := by omega
      have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [ite_eq_left hdvd2, ite_eq_left hdvd1, hdiv2, hdiv1, PowerSeries.coeff_rescale,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add_one, pow_succ]
      have hne1 : (k : ℚ) + 1 ≠ 0 := by positivity
      have hne2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast
      field_simp [hne1, hne2]
      ring
    · have hndvd2 : ¬ 2 ∣ m + 1 + 1 := fun h ↦ hm (by omega)
      rw [ite_eq_right hndvd2, ite_eq_right hm, zero_mul, neg_zero]

/-- **Unique closed form for the formal EGF of $|P_N|$:**
\[
  \sum_{N=0}^\infty |P_N| \frac{x^N}{N!} = \frac{e^{-x} - e^{-x^2/2 - x}}{1 - x},
\]
deduced via `PowerSeries.eq_of_mul_derivative_eq_linear`. -/
theorem twoCycleDerangementsEgf_eq_closedForm :
    twoCycleDerangementsEgf = twoCycleDerangementsFormalClosedForm := by
  refine PowerSeries.eq_of_mul_derivative_eq_linear (A := ℚ)
    (U := 1 - PowerSeries.X) (P := PowerSeries.X ^ 2)
    (R := PowerSeries.X * PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ))
    ?_ ?_ twoCycleDerangementsEgf_ode ?_
  · rw [map_sub, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, sub_zero]
    exact isUnit_one
  · rw [constantCoeff_twoCycleDerangementsEgf, twoCycleDerangementsFormalClosedForm_def,
      map_mul, map_sub, map_mul, PowerSeries.constantCoeff_rescale,
      PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_expand,
      PowerSeries.constantCoeff_rescale, PowerSeries.constantCoeff_exp]
    norm_num
  · set Xq : PowerSeries ℚ := PowerSeries.X
    set S : PowerSeries ℚ := PowerSeries.mk fun _ ↦ (1 : ℚ)
    set E₁ : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)
    set E₂ : PowerSeries ℚ :=
      PowerSeries.expand 2 (by decide) (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ))
    have hG : twoCycleDerangementsFormalClosedForm = S * (E₁ - E₁ * E₂) :=
      twoCycleDerangementsFormalClosedForm_def
    have hdG : PowerSeries.derivative (S * (E₁ - E₁ * E₂)) =
        PowerSeries.derivative S * (E₁ - E₁ * E₂) +
          S * (-E₁ + E₁ * E₂ + Xq * E₁ * E₂) := by
      rw [Derivation.leibniz, map_sub, Derivation.leibniz,
        derivative_rescale_neg_one_exp, derivative_expand_two_rescale_neg_half_exp,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      dsimp only [Xq]
      ring
    have hX2S : Xq ^ 2 * S = S - (1 + Xq) := by
      have hid : Xq ^ 2 = 1 - (1 + Xq) * (1 - Xq) := by ring
      calc
        Xq ^ 2 * S = (1 - (1 + Xq) * (1 - Xq)) * S := by rw [hid]
        _ = S - (1 + Xq) * ((1 - Xq) * S) := by ring
        _ = S - (1 + Xq) := by rw [one_sub_X_mul_geomSeries, mul_one]
    rw [hG, hdG]
    change (1 - Xq) *
        (PowerSeries.derivative S * (E₁ - E₁ * E₂) +
          S * (-E₁ + E₁ * E₂ + Xq * E₁ * E₂)) =
      Xq ^ 2 * (S * (E₁ - E₁ * E₂)) + Xq * E₁
    calc
      (1 - Xq) *
          (PowerSeries.derivative S * (E₁ - E₁ * E₂) +
            S * (-E₁ + E₁ * E₂ + Xq * E₁ * E₂))
        = ((1 - Xq) * PowerSeries.derivative S) * (E₁ - E₁ * E₂) +
            ((1 - Xq) * S) * (-E₁ + E₁ * E₂ + Xq * E₁ * E₂) := by ring
      _ = S * (E₁ - E₁ * E₂) + (-E₁ + E₁ * E₂ + Xq * E₁ * E₂) := by
          rw [one_sub_X_mul_derivative_geomSeries, one_sub_X_mul_geomSeries, one_mul]
      _ = (S - (1 + Xq)) * (E₁ - E₁ * E₂) + Xq * E₁ := by ring
      _ = Xq ^ 2 * (S * (E₁ - E₁ * E₂)) + Xq * E₁ := by
          rw [← hX2S]
          ring

/-- **Double-sum closed-form formula for $|P_N|$ (Eq. (18)):**
\[
  |P_N| = N! \sum_{k=0}^N \frac{(-1)^k}{k!} -
    N! \sum_{k=0}^N \sum_{j=0}^k
      \frac{(-1)^{k-j}(-1)^{j/2}}{(k-j)! \, (j/2)! \, 2^{j/2}} \chi_{2\mathbb{N}}(j).
\] -/
theorem card_twoCycleDerangements_eq_double_sum (N : ℕ) :
    ((twoCycleDerangements N).card : ℚ) =
      (N.factorial : ℚ) * (∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k / (k.factorial : ℚ)) -
      (N.factorial : ℚ) *
        (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
          if Even j then
            (-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (j / 2) /
              (((k - j).factorial : ℚ) * ((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
          else 0) := by
  have hcoeff := congrArg (PowerSeries.coeff N) twoCycleDerangementsEgf_eq_closedForm
  rw [twoCycleDerangementsFormalClosedForm_def, mul_sub, map_sub] at hcoeff
  have hfac0 : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hcard : ((twoCycleDerangements N).card : ℚ) =
      (N.factorial : ℚ) * PowerSeries.coeff N twoCycleDerangementsEgf := by
    rw [coeff_twoCycleDerangementsEgf]
    field_simp [hfac0]
  set S : PowerSeries ℚ := PowerSeries.mk fun _ ↦ (1 : ℚ)
  set E₁ : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)
  set E₂ : PowerSeries ℚ :=
    PowerSeries.expand 2 (by decide) (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ))
  have hE₂ : ∀ j : ℕ, PowerSeries.coeff j E₂ =
      if Even j then
        (-1 : ℚ) ^ (j / 2) / (((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
      else 0 := by
    intro j
    simp only [E₂, PowerSeries.coeff_expand, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hev : Even j
    · obtain ⟨m, rfl⟩ := hev
      have hdvd : 2 ∣ m + m := ⟨m, by ring⟩
      have hdiv : (m + m) / 2 = m := by omega
      rw [ite_eq_left hdvd, ite_eq_left ⟨m, rfl⟩, hdiv]
      have hpow : (-1 / 2 : ℚ) ^ m = (-1 : ℚ) ^ m / (2 : ℚ) ^ m := by
        rw [div_pow]
      rw [hpow]
      ring
    · have hndvd : ¬ 2 ∣ j := fun h ↦ hev (even_iff_two_dvd.mpr h)
      rw [ite_eq_right hndvd, ite_eq_right hev]
  have hSE₁ : PowerSeries.coeff N (S * E₁) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k / (k.factorial : ℚ) := by
    rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [S, E₁, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
  have hE₁E₂ : ∀ k : ℕ, PowerSeries.coeff k (E₁ * E₂) =
      ∑ j ∈ Finset.range (k + 1),
        if Even j then
          (-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (j / 2) /
            (((k - j).factorial : ℚ) * ((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
        else 0 := by
    intro k
    rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hE₂]
    simp only [E₁, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
      RingHom.id_apply]
    split_ifs with hev
    · ring
    · ring
  have hSE₁E₂ : PowerSeries.coeff N (S * (E₁ * E₂)) =
      ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
        if Even j then
          (-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (j / 2) /
            (((k - j).factorial : ℚ) * ((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
        else 0 := by
    rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap, S, PowerSeries.coeff_mk, one_mul, hE₁E₂]
  rw [hcard, hcoeff, hSE₁, hSE₁E₂]
  ring

/-- Real-analytic closed form $p(x) = \frac{e^{-x} - e^{-x^2/2 - x}}{1 - x}$ of the exponential
generating function (Eq. (16)). -/
noncomputable def twoCycleDerangementsClosedForm (x : ℝ) : ℝ :=
  (Real.exp (-x) - Real.exp (-x ^ 2 / 2 - x)) / (1 - x)

theorem twoCycleDerangementsClosedForm_def (x : ℝ) :
    twoCycleDerangementsClosedForm x =
      (Real.exp (-x) - Real.exp (-x ^ 2 / 2 - x)) / (1 - x) := by
  unfold twoCycleDerangementsClosedForm; rfl

/-- Initial condition $p(0) = 0$ for the real-analytic EGF closed form. -/
@[simp]
theorem twoCycleDerangementsClosedForm_zero : twoCycleDerangementsClosedForm 0 = 0 := by
  rw [twoCycleDerangementsClosedForm_def]
  norm_num

/-- **Real-analytic differential equation for $p(x)$ (Eq. (16)):**
for every $x < 1$,
\[
  \frac{\mathrm{d}}{\mathrm{d}x} p(x) = p(x) \cdot \frac{x^2}{1 - x} + \frac{x e^{-x}}{1 - x}.
\] -/
theorem hasDerivAt_twoCycleDerangementsClosedForm {x : ℝ} (hx : x < 1) :
    HasDerivAt twoCycleDerangementsClosedForm
      (twoCycleDerangementsClosedForm x * (x ^ 2 / (1 - x)) + x * Real.exp (-x) / (1 - x)) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2 - t) (-x - 1) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2 - t) (-(2 * x) / 2 - 1) x :=
      ((hsq.neg.div_const 2).sub (hasDerivAt_id x))
    convert h2 using 1
    ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 - t))
      (Real.exp (-x ^ 2 / 2 - x) * (-x - 1)) x :=
    Real.hasDerivAt_exp _ |>.comp x harg
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hquot := (hd1.sub hd2).div hden h1x
  change HasDerivAt twoCycleDerangementsClosedForm _ x at hquot
  convert hquot using 1
  simp only [Pi.sub_apply]
  rw [twoCycleDerangementsClosedForm_def]
  field_simp [h1x]
  ring

/-- Integrating factor antiderivative $\int_0^x \frac{y^2}{1 - y}\,\mathrm{d}y =
-\frac{x^2}{2} - x - \log(1 - x)$ for $x < 1$. -/
theorem integral_sq_div_one_sub_eq {x : ℝ} (hx : x < 1) :
    ∫ y in (0 : ℝ)..x, y ^ 2 / (1 - y) = -x ^ 2 / 2 - x - Real.log (1 - x) := by
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2 - t - Real.log (1 - t)) (y ^ 2 / (1 - y)) y := by
    intro y hy
    have hy1 : y < 1 := by
      rcases Set.mem_uIcc.mp hy with ⟨_, hyx⟩ | ⟨_, hy0⟩
      · exact lt_of_le_of_lt hyx hx
      · exact lt_of_le_of_lt hy0 zero_lt_one
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.ne'
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - y)) y :=
      ((hasDerivAt_id y).const_sub (1 : ℝ)).log h1y
    have hcomb : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2 - t - Real.log (1 - t))
        (-(2 * y) / 2 - 1 - (-1) / (1 - y)) y :=
      ((hsq.neg.div_const 2).sub (hasDerivAt_id y)).sub hlog
    convert hcomb using 1
    field_simp [h1y]
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ 2 / (1 - y)) MeasureTheory.volume 0 x := by
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    have hy1 : y < 1 := by
      rcases Set.mem_uIcc.mp hy with ⟨_, hyx⟩ | ⟨_, hy0⟩
      · exact lt_of_le_of_lt hyx hx
      · exact lt_of_le_of_lt hy0 zero_lt_one
    exact ((continuous_pow 2).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt
      (sub_ne_zero.mpr hy1.ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- **Variation-of-constants integral representation (Eq. (16)):**
for every $x < 1$,
\[
  \exp\left(-\frac{x^2}{2} - x - \log(1 - x)\right)
    \int_0^x \frac{y e^{-y}}{1 - y} \exp\left(\frac{y^2}{2} + y + \log(1 - y)\right)\,\mathrm{d}y
  = p(x).
\] -/
theorem twoCycleDerangementsClosedForm_eq_variation_of_constants {x : ℝ} (hx : x < 1) :
    Real.exp (-x ^ 2 / 2 - x - Real.log (1 - x)) *
      (∫ y in (0 : ℝ)..x,
        (y * Real.exp (-y) / (1 - y)) * Real.exp (y ^ 2 / 2 + y + Real.log (1 - y))) =
    twoCycleDerangementsClosedForm x := by
  have hxpos : 0 < 1 - x := sub_pos.mpr hx
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ (y * Real.exp (-y) / (1 - y)) * Real.exp (y ^ 2 / 2 + y + Real.log (1 - y)))
      (fun y : ℝ ↦ y * Real.exp (y ^ 2 / 2)) (Set.uIcc 0 x) := by
    intro y hy
    dsimp only
    have hy1 : y < 1 := by
      rcases Set.mem_uIcc.mp hy with ⟨_, hyx⟩ | ⟨_, hy0⟩
      · exact lt_of_le_of_lt hyx hx
      · exact lt_of_le_of_lt hy0 zero_lt_one
    have hypos : 0 < 1 - y := sub_pos.mpr hy1
    rw [Real.exp_add, Real.exp_log hypos, Real.exp_add]
    have h1y : 1 - y ≠ 0 := hypos.ne'
    have hexp_cancel : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      y * Real.exp (-y) / (1 - y) * (Real.exp (y ^ 2 / 2) * Real.exp y * (1 - y))
        = y * Real.exp (y ^ 2 / 2) * (Real.exp (-y) * Real.exp y) * ((1 - y) / (1 - y)) := by
          ring
      _ = y * Real.exp (y ^ 2 / 2) := by
          rw [hexp_cancel, div_self h1y, mul_one, mul_one]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) (y * Real.exp (y ^ 2 / 2)) y := by
    intro y _
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have harg : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
      convert hsq.div_const 2 using 1
      ring
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) (Real.exp (y ^ 2 / 2) * y) y :=
      harg.exp
    simpa only [mul_comm (Real.exp (y ^ 2 / 2)) y] using he
  have hint : IntervalIntegrable (fun y : ℝ ↦ y * Real.exp (y ^ 2 / 2))
      MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous fun y : ℝ ↦ y * Real.exp (y ^ 2 / 2)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.exp_sub,
    Real.exp_log hxpos, twoCycleDerangementsClosedForm_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero]
  have hexp_split : Real.exp (-x ^ 2 / 2 - x) = Real.exp (-x ^ 2 / 2) * Real.exp (-x) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hexp_prod : Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  rw [hexp_split]
  calc
    Real.exp (-x ^ 2 / 2) * Real.exp (-x) / (1 - x) * (Real.exp (x ^ 2 / 2) - 1)
      = (Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2) * Real.exp (-x) -
          Real.exp (-x ^ 2 / 2) * Real.exp (-x)) / (1 - x) := by ring
    _ = (Real.exp (-x) - Real.exp (-x ^ 2 / 2) * Real.exp (-x)) / (1 - x) := by
        rw [hexp_prod, one_mul]

end GeneratingFunction

end Papers.arxiv_2003_06269
