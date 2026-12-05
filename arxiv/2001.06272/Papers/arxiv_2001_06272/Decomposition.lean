module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agnishom Chattopadhyay, Filip Mazowiecki,
   Anca Muscholl, Cristian Riveros, "Pumping lemmas for weighted automata", arXiv:2001.06272,
   https://arxiv.org/abs/2001.06272. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06272.Monoids

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Unambiguous Embedding into `ℕ_{+,×}` and Weber's FA-WA Decomposition

This module formalizes:

1. **Section 2.1 embedding**: every unambiguous weighted automaton over `ℕ_{min,+}` or `ℕ_{max,+}`
   defines a function recognisable over `ℕ_{+,×}` (`unambiguous_minPlus_isRecognisableNatInf`,
   `unambiguous_maxPlus_isRecognisableNatInf`).
2. **Section 4 Weber decomposition**: every finitely-ambiguous weighted automaton over any
   commutative semiring is equivalent to a finite sum of unambiguous weighted automata
   (`finitelyAmbiguous_eq_sum_unambiguous`), yielding `finitelyAmbiguous_minPlus_isFiniteMin`:
   every FA-WA over `ℕ_{min,+}` is finite-min recognisable.
-/

public section

namespace Papers.arxiv_2001_06272

/-! ### Section 2.1: Unambiguous Tropical WA Embedded into `ℕ_{+,×}` -/

section UnambiguousEmbedding

variable {Q α S : Type*}

private def edgeWeightAuto [Zero S] [DecidableEq S] (A : WeightedAutomaton Q α S) (wt : S → ℕ) :
    WeightedAutomaton (Q ⊕ Q) α ENat where
  trans a p q := match p, q with
    | Sum.inl p₁, Sum.inl q₁ => if A.trans a p₁ q₁ ≠ 0 then 1 else 0
    | Sum.inr p₂, Sum.inr q₂ => if A.trans a p₂ q₂ ≠ 0 then 1 else 0
    | Sum.inl p₁, Sum.inr q₂ => if A.trans a p₁ q₂ ≠ 0 then (wt (A.trans a p₁ q₂) : ENat) else 0
    | Sum.inr _, Sum.inl _ => 0
  init q := match q with
    | Sum.inl q₁ => if A.init q₁ ≠ 0 then 1 else 0
    | Sum.inr _ => 0
  final q := match q with
    | Sum.inl _ => 0
    | Sum.inr q₂ => if A.final q₂ ≠ 0 then 1 else 0

private def initWeightAuto [Zero S] [DecidableEq S] (A : WeightedAutomaton Q α S) (wt : S → ℕ) :
    WeightedAutomaton Q α ENat where
  trans a p q := if A.trans a p q ≠ 0 then 1 else 0
  init q := if A.init q ≠ 0 then (wt (A.init q) : ENat) else 0
  final q := if A.final q ≠ 0 then 1 else 0

private def finalWeightAuto [Zero S] [DecidableEq S] (A : WeightedAutomaton Q α S) (wt : S → ℕ) :
    WeightedAutomaton Q α ENat where
  trans a p q := if A.trans a p q ≠ 0 then 1 else 0
  init q := if A.init q ≠ 0 then 1 else 0
  final q := if A.final q ≠ 0 then (wt (A.final q) : ENat) else 0

private def stepSet [Fintype Q] [Zero S] [DecidableEq S] (A : WeightedAutomaton Q α S)
    (T : Finset Q) (a : α) : Finset Q :=
  Finset.univ.filter fun q ↦ ∃ p ∈ T, A.trans a p q ≠ 0

private def reachSet [Fintype Q] [Zero S] [DecidableEq S] (A : WeightedAutomaton Q α S) :
    Finset Q → List α → Finset Q
  | T, [] => T
  | T, a :: w => reachSet A (stepSet A T a) w

private theorem mem_reachSet_iff [Fintype Q] [Zero S] [DecidableEq S]
    (A : WeightedAutomaton Q α S) (T : Finset Q) (w : List α) (q : Q) :
    q ∈ reachSet A T w ↔ ∃ p ∈ T, A.HasPath w p q := by
  induction w generalizing T with
  | nil =>
    simp [reachSet, WeightedAutomaton.hasPath_nil]
  | cons a w ih =>
    rw [reachSet, ih]
    constructor
    · rintro ⟨m, hm, hpath⟩
      have hm' : ∃ p ∈ T, A.trans a p m ≠ 0 := by simpa [stepSet] using hm
      obtain ⟨p, hp, hstep⟩ := hm'
      refine ⟨p, hp, ?_⟩
      rw [show a :: w = [a] ++ w from rfl, WeightedAutomaton.hasPath_append]
      exact ⟨m, (WeightedAutomaton.hasPath_singleton A).mpr hstep, hpath⟩
    · rintro ⟨p, hp, hpath⟩
      rw [show a :: w = [a] ++ w from rfl, WeightedAutomaton.hasPath_append] at hpath
      obtain ⟨m, hstep, hrest⟩ := hpath
      refine ⟨m, ?_, hrest⟩
      simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p, hp, (WeightedAutomaton.hasPath_singleton A).mp hstep⟩

private def rejectInfAuto [Fintype Q] [DecidableEq Q] [Zero S] [DecidableEq S]
    (A : WeightedAutomaton Q α S) : WeightedAutomaton (Finset Q) α ENat where
  trans a T T' := if T' = stepSet A T a then 1 else 0
  init T := if T = Finset.univ.filter (fun q ↦ A.init q ≠ 0) then 1 else 0
  final T := if ∀ q ∈ T, A.final q = 0 then ⊤ else 0

private theorem wordMatrix_rejectInfAuto [Fintype Q] [DecidableEq Q] [Zero S] [DecidableEq S]
    (A : WeightedAutomaton Q α S) (w : List α) (T T' : Finset Q) :
    (rejectInfAuto A).wordMatrix w T T' = if T' = reachSet A T w then 1 else 0 := by
  induction w generalizing T with
  | nil =>
    by_cases h : T' = T <;>
      simp [WeightedAutomaton.wordMatrix_nil, reachSet, h, eq_comm]
  | cons a w ih =>
    rw [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply]
    simp_rw [ih]
    rw [Finset.sum_eq_single (stepSet A T a)]
    · by_cases h : T' = reachSet A (stepSet A T a) w <;>
        simp [rejectInfAuto, reachSet, h]
    · intro U _ hU
      simp only [rejectInfAuto, hU, ↓reduceIte, zero_mul]
    · simp

private theorem eval_rejectInfAuto [Fintype Q] [DecidableEq Q] [Zero S] [DecidableEq S]
    (A : WeightedAutomaton Q α S) (w : List α) :
    (rejectInfAuto A).eval w = if (A.acceptingRuns w).Nonempty then 0 else ⊤ := by
  rw [WeightedAutomaton.eval_eq_dotProduct, dotProduct]
  let T₀ : Finset Q := Finset.univ.filter (fun q ↦ A.init q ≠ 0)
  rw [Finset.sum_eq_single T₀]
  · simp only [Matrix.mulVec, dotProduct]
    simp_rw [wordMatrix_rejectInfAuto]
    have hinit : (rejectInfAuto A).init T₀ = 1 := by simp [rejectInfAuto, T₀]
    rw [hinit, one_mul, Finset.sum_eq_single (reachSet A T₀ w)]
    · simp only [↓reduceIte, one_mul, rejectInfAuto]
      have hiff : (∀ q ∈ reachSet A T₀ w, A.final q = 0) ↔ ¬ (A.acceptingRuns w).Nonempty := by
        constructor
        · intro hall ⟨r, hr⟩
          rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff] at hr
          have hmem : r (Fin.last w.length) ∈ reachSet A T₀ w := by
            rw [mem_reachSet_iff]
            refine ⟨r 0, by simp [T₀, hr.1], ?_⟩
            rw [WeightedAutomaton.hasPath_iff]
            exact ⟨r, rfl, rfl, hr.2.1⟩
          exact hr.2.2 (hall _ hmem)
        · intro hne q hq
          by_contra hqf
          apply hne
          rw [mem_reachSet_iff] at hq
          obtain ⟨p, hp, hpath⟩ := hq
          obtain ⟨r, hr0, hrl, hpr⟩ := (WeightedAutomaton.hasPath_iff A w p q).mp hpath
          refine ⟨r, ?_⟩
          rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff]
          have hp' : A.init p ≠ 0 := (Finset.mem_filter.mp hp).2
          exact ⟨hr0.symm ▸ hp', hpr, hrl.symm ▸ hqf⟩
      by_cases hne : (A.acceptingRuns w).Nonempty
      · have hnot : ¬ ∀ q ∈ reachSet A T₀ w, A.final q = 0 := fun h ↦ hiff.mp h hne
        simp [hne, hnot]
      · have hall : ∀ q ∈ reachSet A T₀ w, A.final q = 0 := hiff.mpr hne
        simp only [hne, ↓reduceIte]
        rw [ite_eq_left_iff]
        intro hnot; exact absurd hall hnot
    · intro U _ hU; simp [hU]
    · simp
  · intro U _ hU; simp [rejectInfAuto, T₀, hU]
  · simp

private theorem eval_eq_sum_all_runs [Fintype Q] [DecidableEq Q] {T : Type*} [CommSemiring T]
    (B : WeightedAutomaton Q α T) (w : List α) :
    B.eval w = ∑ r : Fin (w.length + 1) → Q, B.runWeight w r := by
  classical
  rw [WeightedAutomaton.eval_eq_sum_acceptingRuns]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
    WeightedAutomaton.isPath_iff] at hr
  rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod]
  by_cases hI : B.init (r 0) = 0
  · simp [hI]
  · by_cases hP : ∀ i : Fin w.length, B.trans (w.get i) (r i.castSucc) (r i.succ) ≠ 0
    · have hF : B.final (r (Fin.last w.length)) = 0 := by
        by_contra hF; exact hr ⟨hI, hP, hF⟩
      simp [hF]
    · push Not at hP
      obtain ⟨i, hi⟩ := hP
      have hprod : (∏ j : Fin w.length, B.trans (w.get j) (r j.castSucc) (r j.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hprod, mul_zero, zero_mul]

private theorem eval_initWeightAuto [Fintype Q] [DecidableEq Q] [Zero S] [DecidableEq S]
    (A : WeightedAutomaton Q α S) (wt : S → ℕ) (w : List α) :
    (initWeightAuto A wt).eval w =
      ∑ r ∈ A.acceptingRuns w, (wt (A.init (r 0)) : ENat) := by
  classical
  rw [eval_eq_sum_all_runs]
  trans ∑ r : Fin (w.length + 1) → Q,
      if r ∈ A.acceptingRuns w then (wt (A.init (r 0)) : ENat) else 0
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod]
    by_cases hr : r ∈ A.acceptingRuns w
    · simp only [hr, ↓reduceIte]
      rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
        WeightedAutomaton.isPath_iff] at hr
      have hI : (initWeightAuto A wt).init (r 0) = (wt (A.init (r 0)) : ENat) := by
        simp [initWeightAuto, hr.1]
      have hF : (initWeightAuto A wt).final (r (Fin.last w.length)) = 1 := by
        simp [initWeightAuto, hr.2.2]
      have hP : (∏ i : Fin w.length,
          (initWeightAuto A wt).trans (w.get i) (r i.castSucc) (r i.succ)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          simp only [initWeightAuto, hr.2.1 i, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [hI, hP, hF, mul_one, mul_one]
    · simp only [hr, ↓reduceIte]
      rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
        WeightedAutomaton.isPath_iff] at hr
      by_cases hI : A.init (r 0) = 0
      · have : (initWeightAuto A wt).init (r 0) = 0 := by simp [initWeightAuto, hI]
        rw [this, zero_mul, zero_mul]
      · by_cases hP : ∀ i : Fin w.length, A.trans (w.get i) (r i.castSucc) (r i.succ) ≠ 0
        · have hF : A.final (r (Fin.last w.length)) = 0 := by
            by_contra hF; exact hr ⟨hI, hP, hF⟩
          have : (initWeightAuto A wt).final (r (Fin.last w.length)) = 0 := by
            simp [initWeightAuto, hF]
          rw [this, mul_zero]
        · push Not at hP
          obtain ⟨i, hi⟩ := hP
          have h0 : (initWeightAuto A wt).trans (w.get i) (r i.castSucc) (r i.succ) = 0 := by
            simp only [initWeightAuto, hi, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero, zero_mul]
  · simp

private theorem eval_finalWeightAuto [Fintype Q] [DecidableEq Q] [Zero S] [DecidableEq S]
    (A : WeightedAutomaton Q α S) (wt : S → ℕ) (w : List α) :
    (finalWeightAuto A wt).eval w =
      ∑ r ∈ A.acceptingRuns w, (wt (A.final (r (Fin.last w.length))) : ENat) := by
  classical
  rw [eval_eq_sum_all_runs]
  trans ∑ r : Fin (w.length + 1) → Q,
      if r ∈ A.acceptingRuns w then (wt (A.final (r (Fin.last w.length))) : ENat) else 0
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod]
    by_cases hr : r ∈ A.acceptingRuns w
    · simp only [hr, ↓reduceIte]
      rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
        WeightedAutomaton.isPath_iff] at hr
      have hI : (finalWeightAuto A wt).init (r 0) = 1 := by simp [finalWeightAuto, hr.1]
      have hF : (finalWeightAuto A wt).final (r (Fin.last w.length)) =
          (wt (A.final (r (Fin.last w.length))) : ENat) := by
        simp [finalWeightAuto, hr.2.2]
      have hP : (∏ i : Fin w.length,
          (finalWeightAuto A wt).trans (w.get i) (r i.castSucc) (r i.succ)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          simp only [finalWeightAuto, hr.2.1 i, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [hI, hP, hF, one_mul, one_mul]
    · simp only [hr, ↓reduceIte]
      rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
        WeightedAutomaton.isPath_iff] at hr
      by_cases hI : A.init (r 0) = 0
      · have : (finalWeightAuto A wt).init (r 0) = 0 := by simp [finalWeightAuto, hI]
        rw [this, zero_mul, zero_mul]
      · by_cases hP : ∀ i : Fin w.length, A.trans (w.get i) (r i.castSucc) (r i.succ) ≠ 0
        · have hF : A.final (r (Fin.last w.length)) = 0 := by
            by_contra hF; exact hr ⟨hI, hP, hF⟩
          have : (finalWeightAuto A wt).final (r (Fin.last w.length)) = 0 := by
            simp [finalWeightAuto, hF]
          rw [this, mul_zero]
        · push Not at hP
          obtain ⟨i, hi⟩ := hP
          have h0 : (finalWeightAuto A wt).trans (w.get i) (r i.castSucc) (r i.succ) = 0 := by
            simp only [finalWeightAuto, hi, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero, zero_mul]
  · simp

private def liftEdgeRun {n : ℕ} (r : Fin (n + 1) → Q) (j : Fin n) :
    Fin (n + 1) → Q ⊕ Q :=
  fun i ↦ if i.1 ≤ j.1 then Sum.inl (r i) else Sum.inr (r i)

private theorem eval_edgeWeightAuto [Fintype Q] [DecidableEq Q] [Zero S] [DecidableEq S]
    (A : WeightedAutomaton Q α S) (wt : S → ℕ) (w : List α) :
    (edgeWeightAuto A wt).eval w =
      ∑ r ∈ A.acceptingRuns w,
        ∑ j : Fin w.length, (wt (A.trans (w.get j) (r j.castSucc) (r j.succ)) : ENat) := by
  classical
  rw [eval_eq_sum_all_runs]
  let S_img : Finset (Fin (w.length + 1) → Q ⊕ Q) :=
    (A.acceptingRuns w ×ˢ (Finset.univ : Finset (Fin w.length))).image
      fun p ↦ liftEdgeRun p.1 p.2
  have hzero_out : ∀ ρ : Fin (w.length + 1) → Q ⊕ Q,
      ρ ∉ S_img → (edgeWeightAuto A wt).runWeight w ρ = 0 := by
    intro ρ hnot
    by_contra hne
    rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod] at hne
    have hI0 : (edgeWeightAuto A wt).init (ρ 0) ≠ 0 := by intro h; simp [h] at hne
    have hF0 : (edgeWeightAuto A wt).final (ρ (Fin.last w.length)) ≠ 0 := by
      intro h; simp [h] at hne
    have hstep0 : ∀ i : Fin w.length,
        (edgeWeightAuto A wt).trans (w.get i) (ρ i.castSucc) (ρ i.succ) ≠ 0 := by
      intro i hi
      apply hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_mul]
    have h0_inl : (ρ 0).isLeft := by
      cases h : ρ 0 with
      | inl _ => rfl
      | inr _ => simp [edgeWeightAuto, h] at hI0
    have hlast_inr : (ρ (Fin.last w.length)).isRight := by
      cases h : ρ (Fin.last w.length) with
      | inl _ => simp [edgeWeightAuto, h] at hF0
      | inr _ => rfl
    have hmono : ∀ i : Fin w.length, (ρ i.castSucc).isRight → (ρ i.succ).isRight := by
      intro i hi
      cases h1 : ρ i.castSucc with
      | inl _ => simp [h1] at hi
      | inr p =>
        cases h2 : ρ i.succ with
        | inl q =>
          have := hstep0 i
          simp [edgeWeightAuto, h1, h2] at this
        | inr _ => rfl
    have hmono_le : ∀ a b : Fin (w.length + 1), a ≤ b → (ρ a).isRight → (ρ b).isRight := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing b with
      | zero =>
        have hba : a = b := Fin.ext (by omega)
        subst hba; exact id
      | succ d ih =>
        have hbpos : 0 < b.1 := by omega
        let b' : Fin w.length := ⟨b.1 - 1, by omega⟩
        have hb'_succ : b'.succ = b := Fin.ext (by simp [b']; omega)
        have ha_le : a ≤ b'.castSucc := by change a.1 ≤ b.1 - 1; omega
        intro ha
        rw [← hb'_succ]
        exact hmono b' (ih b'.castSucc ha_le (by simp [b']; omega) ha)
    let R_idx : Finset (Fin (w.length + 1)) := Finset.univ.filter fun i ↦ (ρ i).isRight
    have hR_ne : R_idx.Nonempty := ⟨Fin.last w.length, by simp [R_idx, hlast_inr]⟩
    let k := R_idx.min' hR_ne
    have hk_mem : k ∈ R_idx := Finset.min'_mem R_idx hR_ne
    have hk_right : (ρ k).isRight := (Finset.mem_filter.mp hk_mem).2
    have hk_pos : 0 < k.1 := by
      by_contra h0
      have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hk0] at hk_right
      cases h : ρ 0 <;> simp [h] at h0_inl hk_right
    let j : Fin w.length := ⟨k.1 - 1, by omega⟩
    let q : Fin (w.length + 1) → Q := fun i ↦ Sum.elim id id (ρ i)
    have hρ_eq : ρ = liftEdgeRun q j := by
      funext i
      simp only [liftEdgeRun, q]
      by_cases hi : i.1 ≤ j.1
      · simp only [hi, ↓reduceIte]
        have hik : i < k := by
          change i.1 < k.1
          have : j.1 = k.1 - 1 := rfl
          omega
        have hnotR : ¬ (ρ i).isRight := by
          intro hr
          have hle : k ≤ i := Finset.min'_le R_idx i (by simp [R_idx, hr])
          exact not_lt_of_ge hle hik
        cases h : ρ i with
        | inl a => simp
        | inr _ => simp [h] at hnotR
      · simp only [hi, ↓reduceIte]
        have hki : k ≤ i := by
          change k.1 ≤ i.1
          have : j.1 = k.1 - 1 := rfl
          omega
        have hR : (ρ i).isRight := hmono_le k i hki hk_right
        cases h : ρ i with
        | inl _ => simp [h] at hR
        | inr a => simp
    have hq_acc : q ∈ A.acceptingRuns w := by
      rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
        WeightedAutomaton.isPath_iff]
      refine ⟨?_, ?_, ?_⟩
      · cases h : ρ 0 with
        | inl a =>
          simp only [edgeWeightAuto, h] at hI0
          simpa [q, h] using fun h0 ↦ hI0 (by simp [h0])
        | inr _ => simp [h] at h0_inl
      · intro i
        have hi := hstep0 i
        cases h1 : ρ i.castSucc with
        | inl p₁ =>
          cases h2 : ρ i.succ with
          | inl q₁ =>
            simp only [edgeWeightAuto, h1, h2] at hi
            simpa [q, h1, h2] using fun h0 ↦ hi (by simp [h0])
          | inr q₂ =>
            simp only [edgeWeightAuto, h1, h2] at hi
            simpa [q, h1, h2] using fun h0 ↦ hi (by simp [h0])
        | inr p₂ =>
          cases h2 : ρ i.succ with
          | inl q₁ => simp [edgeWeightAuto, h1, h2] at hi
          | inr q₂ =>
            simp only [edgeWeightAuto, h1, h2] at hi
            simpa [q, h1, h2] using fun h0 ↦ hi (by simp [h0])
      · cases h : ρ (Fin.last w.length) with
        | inl _ => simp [h] at hlast_inr
        | inr a =>
          simp only [edgeWeightAuto, h] at hF0
          simpa [q, h] using fun h0 ↦ hF0 (by simp [h0])
    apply hnot
    exact Finset.mem_image.mpr
      ⟨(q, j), Finset.mem_product.mpr ⟨hq_acc, Finset.mem_univ j⟩, hρ_eq.symm⟩
  rw [← Finset.sum_subset (Finset.subset_univ S_img) (fun ρ _ hρ ↦ hzero_out ρ hρ)]
  rw [Finset.sum_image]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
      WeightedAutomaton.isPath_iff] at hr
    rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod]
    have hI : (edgeWeightAuto A wt).init (liftEdgeRun r j 0) = 1 := by
      simp [edgeWeightAuto, liftEdgeRun, hr.1]
    have hF : (edgeWeightAuto A wt).final (liftEdgeRun r j (Fin.last w.length)) = 1 := by
      have hlt : ¬ w.length ≤ j.1 := not_le_of_gt j.2
      simp [edgeWeightAuto, liftEdgeRun, hlt, hr.2.2]
    rw [hI, hF, one_mul, mul_one]
    rw [Finset.prod_eq_single j]
    · have h1 : j.castSucc.1 ≤ j.1 := by simp
      have h2 : ¬ j.succ.1 ≤ j.1 := by simp
      simp only [edgeWeightAuto, liftEdgeRun, h1, h2, ↓reduceIte, hr.2.1 j, ne_eq,
        not_false_eq_true]
    · intro i _ hij
      by_cases hlt : i.1 < j.1
      · have h1 : i.castSucc.1 ≤ j.1 := by simp; omega
        have h2 : i.succ.1 ≤ j.1 := by simp; omega
        simp only [edgeWeightAuto, liftEdgeRun, h1, h2, ↓reduceIte, hr.2.1 i, ne_eq,
          not_false_eq_true]
      · have hgt : j.1 < i.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hij (Fin.ext h.symm))
        have h1 : ¬ i.castSucc.1 ≤ j.1 := by simp; omega
        have h2 : ¬ i.succ.1 ≤ j.1 := by simp; omega
        simp only [edgeWeightAuto, liftEdgeRun, h1, h2, ↓reduceIte, hr.2.1 i, ne_eq,
          not_false_eq_true]
    · simp
  · intro p₁ _ p₂ _ h
    have hr : p₁.1 = p₂.1 := by
      funext i
      have hi := congrFun h i
      simp only [liftEdgeRun] at hi
      split_ifs at hi <;> first | exact Sum.inl.inj hi | exact Sum.inr.inj hi
    have hj : p₁.2 = p₂.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hi := congrFun h ⟨p₁.2.1 + 1, by omega⟩
        have h1 : ¬ p₁.2.1 + 1 ≤ p₁.2.1 := by omega
        have h2 : p₁.2.1 + 1 ≤ p₂.2.1 := hlt
        simp [liftEdgeRun, h1, h2] at hi
      · have hi := congrFun h ⟨p₂.2.1 + 1, by omega⟩
        have h1 : p₂.2.1 + 1 ≤ p₁.2.1 := hgt
        have h2 : ¬ p₂.2.1 + 1 ≤ p₂.2.1 := by omega
        simp [liftEdgeRun, h1, h2] at hi
    exact Prod.ext hr hj

/-- **Section 2.1**: Every unambiguously recognisable function over `ℕ_{min,+}` is recognisable
over `ℕ_{+,×}`. -/
theorem unambiguous_minPlus_isRecognisableNatInf {α : Type*} {f : List α → ENat}
    (hU : IsUnambiguousMinPlus f) : IsRecognisableNatInf f := by
  classical
  obtain ⟨n, A, hUnamb, hf⟩ := (isUnambiguousMinPlus_iff f).mp hU
  let wt : MinTropical ENat → ℕ := fun x ↦ x.untrop.toNat
  let B := ((edgeWeightAuto A wt).sum (initWeightAuto A wt)).sum
    ((finalWeightAuto A wt).sum (rejectInfAuto A))
  refine isRecognisableNatInf_of_fintype B fun w ↦ ?_
  rw [hf, WeightedAutomaton.eval_sum, WeightedAutomaton.eval_sum, WeightedAutomaton.eval_sum,
    eval_edgeWeightAuto, eval_initWeightAuto, eval_finalWeightAuto, eval_rejectInfAuto]
  have hcard : (A.acceptingRuns w).card ≤ 1 := (WeightedAutomaton.isUnambiguous_iff A).mp hUnamb w
  by_cases hne : (A.acceptingRuns w).Nonempty
  · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
    have hmem : r ∈ A.acceptingRuns w := hr_eq ▸ Finset.mem_singleton_self r
    rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
      WeightedAutomaton.isPath_iff] at hmem
    have hAeval : A.eval w = A.runWeight w r := by
      rw [WeightedAutomaton.eval_eq_sum_acceptingRuns, hr_eq, Finset.sum_singleton]
    rw [hAeval]
    simp only [hr_eq, Finset.sum_singleton, Finset.singleton_nonempty, ↓reduceIte, add_zero]
    rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod]
    simp only [MinTropical.untrop_mul, MinTropical.untrop_prod]
    have hI_nt : (A.init (r 0)).untrop ≠ ⊤ := fun h ↦ hmem.1 (MinTropical.untrop_injective h)
    have hF_nt : (A.final (r (Fin.last w.length))).untrop ≠ ⊤ :=
      fun h ↦ hmem.2.2 (MinTropical.untrop_injective h)
    have hP_nt : ∀ i : Fin w.length, (A.trans (w.get i) (r i.castSucc) (r i.succ)).untrop ≠ ⊤ :=
      fun i h ↦ hmem.2.1 i (MinTropical.untrop_injective h)
    simp only [wt, ENat.natCast_toNat_eq_self.mpr hI_nt, ENat.natCast_toNat_eq_self.mpr hF_nt]
    have hP_eq : (∑ j : Fin w.length,
        (((A.trans (w.get j) (r j.castSucc) (r j.succ)).untrop.toNat : ℕ) : ENat)) =
        ∑ j : Fin w.length, (A.trans (w.get j) (r j.castSucc) (r j.succ)).untrop := by
      congr 1; ext j; exact ENat.natCast_toNat_eq_self.mpr (hP_nt j)
    rw [hP_eq]
    ac_rfl
  · have hemp : A.acceptingRuns w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hAeval : A.eval w = 0 := by
      rw [WeightedAutomaton.eval_eq_sum_acceptingRuns, hemp, Finset.sum_empty]
    simp [hAeval, hemp]

/-- Convert a `WithBot ℕ` value to `ENat` by sending `-∞ ↦ +∞` and `n ↦ n`. -/
def withBotToENat : WithBot ℕ → ENat
  | ⊥ => ⊤
  | (n : ℕ) => (n : ENat)

@[simp]
theorem withBotToENat_bot : withBotToENat ⊥ = ⊤ := by rfl

@[simp]
theorem withBotToENat_coe (n : ℕ) : withBotToENat (n : WithBot ℕ) = (n : ENat) := by rfl

/-- **Section 2.1**: Every unambiguously recognisable function over `ℕ_{max,+}` (with `-∞` mapped
to `∞`) is recognisable over `ℕ_{+,×}`. -/
theorem unambiguous_maxPlus_isRecognisableNatInf {α : Type*} {f : List α → WithBot ℕ}
    (hU : IsUnambiguousMaxPlus f) : IsRecognisableNatInf (fun w ↦ withBotToENat (f w)) := by
  classical
  obtain ⟨n, A, hUnamb, hf⟩ := (isUnambiguousMaxPlus_iff f).mp hU
  let wt : MaxPlusNat → ℕ := fun x ↦ match x.untrop with | ⊥ => 0 | (m : ℕ) => m
  let B := ((edgeWeightAuto A wt).sum (initWeightAuto A wt)).sum
    ((finalWeightAuto A wt).sum (rejectInfAuto A))
  refine isRecognisableNatInf_of_fintype B fun w ↦ ?_
  rw [hf, WeightedAutomaton.eval_sum, WeightedAutomaton.eval_sum, WeightedAutomaton.eval_sum,
    eval_edgeWeightAuto, eval_initWeightAuto, eval_finalWeightAuto, eval_rejectInfAuto]
  have hcard : (A.acceptingRuns w).card ≤ 1 := (WeightedAutomaton.isUnambiguous_iff A).mp hUnamb w
  by_cases hne : (A.acceptingRuns w).Nonempty
  · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
    have hmem : r ∈ A.acceptingRuns w := hr_eq ▸ Finset.mem_singleton_self r
    rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
      WeightedAutomaton.isPath_iff] at hmem
    have hAeval : A.eval w = A.runWeight w r := by
      rw [WeightedAutomaton.eval_eq_sum_acceptingRuns, hr_eq, Finset.sum_singleton]
    rw [hAeval]
    simp only [hr_eq, Finset.sum_singleton, Finset.singleton_nonempty, ↓reduceIte, add_zero]
    rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.pathWeight_eq_prod]
    simp only [MaxPlusNat.untrop_mul, MaxPlusNat.untrop_prod]
    have hcoe : ∀ x : MaxPlusNat, x ≠ 0 → x.untrop = ((wt x : ℕ) : WithBot ℕ) := by
      intro x hx
      cases h : x.untrop with
      | bot => exact absurd (MaxPlusNat.untrop_injective (h.trans MaxPlusNat.untrop_zero.symm)) hx
      | coe m => simp only [wt, h]; rfl
    have hI := hcoe _ hmem.1
    have hF := hcoe _ hmem.2.2
    have hP : (∑ j : Fin w.length, (A.trans (w.get j) (r j.castSucc) (r j.succ)).untrop) =
        ((∑ j : Fin w.length,
          wt (A.trans (w.get j) (r j.castSucc) (r j.succ)) : ℕ) : WithBot ℕ) := by
      rw [Nat.cast_sum]
      congr 1; ext j
      exact hcoe _ (hmem.2.1 j)
    rw [hI, hF, hP]
    norm_cast
    rw [withBotToENat_coe]
    push_cast
    ac_rfl
  · have hemp : A.acceptingRuns w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hAeval : A.eval w = 0 := by
      rw [WeightedAutomaton.eval_eq_sum_acceptingRuns, hemp, Finset.sum_empty]
    simp [hAeval, hemp]

end UnambiguousEmbedding

/-! ### Section 4: Weber's Decomposition of Finitely-Ambiguous WA into Unambiguous WAs -/

section WeberDecomposition

variable {α S : Type*}

private def prefixSum {n : ℕ} (f : Fin n → ℕ) (x : Fin n) : ℕ :=
  ∑ y : Fin n, if y < x then f y else 0

private theorem prefixSum_add_le_prefixSum {n : ℕ} (f : Fin n → ℕ) {x₁ x₂ : Fin n} (h : x₁ < x₂) :
    prefixSum f x₁ + f x₁ ≤ prefixSum f x₂ := by
  classical
  have hsub : insert x₁ (Finset.univ.filter (fun y : Fin n ↦ y < x₁)) ⊆
      Finset.univ.filter (fun y : Fin n ↦ y < x₂) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with rfl | hy
    · exact h
    · exact lt_trans hy h
  have hnot : x₁ ∉ Finset.univ.filter (fun y : Fin n ↦ y < x₁) := by simp
  calc
    prefixSum f x₁ + f x₁
        = (∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ y < x₁), f y) + f x₁ := by
          simp [prefixSum, Finset.sum_filter]
    _ = ∑ y ∈ insert x₁ (Finset.univ.filter (fun y : Fin n ↦ y < x₁)), f y := by
          rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ y < x₂), f y :=
          Finset.sum_le_sum_of_subset hsub
    _ = prefixSum f x₂ := by simp [prefixSum, Finset.sum_filter]

private theorem prefixSum_unique {n : ℕ} (f : Fin n → ℕ) {k : ℕ} {x₁ x₂ : Fin n}
    (h₁ : prefixSum f x₁ ≤ k ∧ k < prefixSum f x₁ + f x₁)
    (h₂ : prefixSum f x₂ ≤ k ∧ k < prefixSum f x₂ + f x₂) : x₁ = x₂ := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · have := prefixSum_add_le_prefixSum f hlt; omega
  · rfl
  · have := prefixSum_add_le_prefixSum f hgt; omega

private theorem prefixSum_add_le_sum {n : ℕ} (f : Fin n → ℕ) (x : Fin n) :
    prefixSum f x + f x ≤ ∑ y : Fin n, f y := by
  classical
  have hnot : x ∉ Finset.univ.filter (fun y : Fin n ↦ y < x) := by simp
  calc
    prefixSum f x + f x
        = ∑ y ∈ insert x (Finset.univ.filter (fun y : Fin n ↦ y < x)), f y := by
          rw [Finset.sum_insert hnot, add_comm]; simp [prefixSum, Finset.sum_filter]
    _ ≤ ∑ y : Fin n, f y := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private noncomputable def suffixRuns [Zero S] {n : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (q : Fin n) (w : List α) :
    Finset (Fin (w.length + 1) → Fin n) := by
  classical
  exact Finset.univ.filter fun r ↦
    r 0 = q ∧ A.IsPath w r ∧ A.final (r (Fin.last w.length)) ≠ 0

private theorem mem_suffixRuns [Zero S] {n : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (q : Fin n) (w : List α)
    (r : Fin (w.length + 1) → Fin n) :
    r ∈ suffixRuns A q w ↔ r 0 = q ∧ A.IsPath w r ∧ A.final (r (Fin.last w.length)) ≠ 0 := by
  classical
  simp [suffixRuns]

private noncomputable def coCount [Zero S] {n : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (w : List α) (q : Fin n) : ℕ :=
  (suffixRuns A q w).card

private theorem coCount_nil [Zero S] [DecidableEq S] {n : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (q : Fin n) :
    coCount A [] q = if A.final q ≠ 0 then 1 else 0 := by
  unfold coCount
  by_cases hF : A.final q ≠ 0
  · simp only [hF, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [Finset.card_eq_one]
    refine ⟨fun _ ↦ q, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · rw [mem_suffixRuns]
      refine ⟨rfl, ?_, hF⟩
      rw [WeightedAutomaton.isPath_iff]; intro i; exact Fin.elim0 i
    · intro r hr
      have h0 : r 0 = q := ((mem_suffixRuns A q [] r).mp hr).1
      funext i; fin_cases i; exact h0
  · simp only [hF, ↓reduceIte, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro r hr
    obtain ⟨h0, _, hf⟩ := (mem_suffixRuns A q [] r).mp hr
    exact hF (h0 ▸ hf)

private theorem coCount_cons [Zero S] [DecidableEq S] {n : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (a : α) (w : List α) (p : Fin n) :
    coCount A (a :: w) p =
      ∑ q : Fin n, if A.trans a p q ≠ 0 then coCount A w q else 0 := by
  unfold coCount
  have hbij : (suffixRuns A p (a :: w)).card =
      ((Finset.univ.filter fun q : Fin n ↦ A.trans a p q ≠ 0).sigma
        fun q ↦ suffixRuns A q w).card := by
    refine Finset.card_bij (fun r _ ↦ ⟨r 1, fun i ↦ r i.succ⟩) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr0, hrP, hrF⟩ := (mem_suffixRuns A p (a :: w) r).mp hr
      have hrP' := (WeightedAutomaton.isPath_iff A (a :: w) r).mp hrP
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, mem_suffixRuns]
      have hstep0 := hrP' 0
      have h0eq : (0 : Fin (a :: w).length).castSucc = 0 := rfl
      have h1eq : (0 : Fin (a :: w).length).succ = 1 := rfl
      rw [h0eq, h1eq, hr0] at hstep0
      refine ⟨hstep0, rfl, ?_, hrF⟩
      rw [WeightedAutomaton.isPath_iff]
      intro i
      exact hrP' i.succ
    · intro r₁ hr₁ r₂ hr₂ h
      have h1 := ((mem_suffixRuns A p (a :: w) r₁).mp hr₁).1
      have h2 := ((mem_suffixRuns A p (a :: w) r₂).mp hr₂).1
      have htail : (fun i : Fin (w.length + 1) ↦ r₁ i.succ) = fun i ↦ r₂ i.succ := by
        simpa using congrArg Sigma.snd h
      funext i
      refine Fin.cases (h1.trans h2.symm) (fun j ↦ congrFun htail j) i
    · intro ⟨q, r'⟩ hqr
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_suffixRuns] at hqr
      have hqrP := (WeightedAutomaton.isPath_iff A w r').mp hqr.2.2.1
      refine ⟨Fin.cons (α := fun _ ↦ Fin n) p r', ?_, ?_⟩
      · rw [mem_suffixRuns]
        refine ⟨by simp, ?_, hqr.2.2.2⟩
        rw [WeightedAutomaton.isPath_iff]
        intro i
        refine Fin.cases ?_ (fun j ↦ hqrP j) i
        change A.trans a p (r' 0) ≠ 0
        rw [hqr.2.1]; exact hqr.1
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · change r' 0 = q; exact hqr.2.1
        · funext i; rfl
  rw [hbij, Finset.card_sigma, Finset.sum_filter]

private theorem sum_init_coCount [Zero S] [DecidableEq S] {n : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (w : List α) :
    (∑ p : Fin n, if A.init p ≠ 0 then coCount A w p else 0) = (A.acceptingRuns w).card := by
  rw [← Finset.sum_filter]
  unfold coCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
  · rintro ⟨p, r⟩ hpr
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_suffixRuns] at hpr
    rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff]
    exact ⟨hpr.2.1.symm ▸ hpr.1, hpr.2.2.1, hpr.2.2.2⟩
  · rintro ⟨p₁, r₁⟩ h₁ ⟨p₂, r₂⟩ h₂ hr
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_suffixRuns] at h₁ h₂
    dsimp only at hr
    subst hr
    exact Sigma.ext (h₁.2.1.symm.trans h₂.2.1) (by simp)
  · intro r hr
    rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff] at hr
    refine ⟨⟨r 0, r⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, mem_suffixRuns]
    exact ⟨hr.1, hr.2.1, hr.2.2⟩

private theorem coCount_le_of_trim [Zero S] {n m : ℕ} (A : WeightedAutomaton (Fin n) α S)
    (hTrim : A.IsTrim) (hFA : ∀ w, (A.acceptingRuns w).card ≤ m) (w : List α) (q : Fin n) :
    coCount A w q ≤ m := by
  classical
  obtain ⟨u, p, hp, hpath⟩ := (WeightedAutomaton.isAccessible_iff A q).mp
    ((WeightedAutomaton.isTrim_iff A).mp hTrim q).1
  obtain ⟨r₁, hr₁0, hr₁l, hpr₁⟩ := (WeightedAutomaton.hasPath_iff A u p q).mp hpath
  have hle : (suffixRuns A q w).card ≤ (A.acceptingRuns (u ++ w)).card := by
    let concat : (Fin (w.length + 1) → Fin n) → (Fin ((u ++ w).length + 1) → Fin n) :=
      fun r₂ i ↦
        if h : i.1 ≤ u.length then r₁ ⟨i.1, Nat.lt_succ_of_le h⟩
        else r₂ ⟨i.1 - u.length, by
          have hi : i.1 < u.length + w.length + 1 := by simpa [List.length_append] using i.2
          omega⟩
    refine Finset.card_le_card_of_injOn concat ?_ ?_
    · intro r₂ hr₂
      obtain ⟨hr₂0, hr₂P, hr₂F⟩ := (mem_suffixRuns A q w r₂).mp hr₂
      simp only [Finset.mem_coe, WeightedAutomaton.mem_acceptingRuns,
        WeightedAutomaton.isAcceptingRun_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp [concat, hr₁0, hp]
      · rw [WeightedAutomaton.isPath_iff]
        intro i
        have hi_lt : i.1 < u.length + w.length := by simpa [List.length_append] using i.2
        by_cases hi : i.1 < u.length
        · have h1 : i.castSucc.1 ≤ u.length := by simp; omega
          have h2 : i.succ.1 ≤ u.length := by simp; omega
          have hget : (u ++ w).get i = u.get ⟨i.1, hi⟩ := by simp [List.getElem_append_left hi]
          simp only [concat, h1, h2, ↓reduceDIte, hget]
          exact (WeightedAutomaton.isPath_iff A u r₁).mp hpr₁ ⟨i.1, hi⟩
        · have hge : u.length ≤ i.1 := by omega
          have h2 : ¬ i.succ.1 ≤ u.length := by simp; omega
          have hget : (u ++ w).get i = w.get ⟨i.1 - u.length, by omega⟩ := by
            simp [List.getElem_append_right hge]
          simp only [concat, h2, ↓reduceDIte, hget]
          split_ifs with h1
          · have heq : i.1 = u.length := by simp at h1; omega
            have hl1 : (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (u.length + 1)) =
                Fin.last u.length := by ext; simp [heq]
            rw [hl1, hr₁l, ← hr₂0]
            have h0 : (⟨i.1 - u.length, by omega⟩ : Fin w.length).castSucc = 0 := by
              ext; simp [heq]
            have hs : (⟨i.1 - u.length, by omega⟩ : Fin w.length).succ =
                ⟨i.succ.1 - u.length, by simp only [Fin.val_succ]; omega⟩ := by
              ext; simp only [Fin.val_succ]; omega
            rw [← h0, ← hs]
            exact (WeightedAutomaton.isPath_iff A w r₂).mp hr₂P ⟨i.1 - u.length, by omega⟩
          · have h1' : (⟨i.castSucc.1 - u.length, by simp only [Fin.val_castSucc]; omega⟩ :
                Fin (w.length + 1)) =
                (⟨i.1 - u.length, by omega⟩ : Fin w.length).castSucc := by ext; simp
            have h2' : (⟨i.succ.1 - u.length, by simp only [Fin.val_succ]; omega⟩ :
                Fin (w.length + 1)) =
                (⟨i.1 - u.length, by omega⟩ : Fin w.length).succ := by
              ext; simp only [Fin.val_succ]; omega
            rw [h1', h2']
            exact (WeightedAutomaton.isPath_iff A w r₂).mp hr₂P ⟨i.1 - u.length, by omega⟩
      · simp only [concat, Fin.val_last, List.length_append]
        split_ifs with h
        · have hw0 : w.length = 0 := by omega
          have heq : (⟨u.length + w.length, Nat.lt_succ_of_le h⟩ : Fin (u.length + 1)) =
              Fin.last u.length := by ext; simp [hw0]
          rw [heq, hr₁l, ← hr₂0]
          have h0l : (0 : Fin (w.length + 1)) = Fin.last w.length := by ext; simp [hw0]
          rw [h0l]; exact hr₂F
        · have hidx : (⟨u.length + w.length - u.length, by omega⟩ : Fin (w.length + 1)) =
              Fin.last w.length := by ext; simp
          rw [hidx]; exact hr₂F
    · intro r₂ hr₂ r₂' hr₂' heq
      have hr₂0 := ((mem_suffixRuns A q w r₂).mp hr₂).1
      have hr₂'0 := ((mem_suffixRuns A q w r₂').mp hr₂').1
      funext i
      by_cases hi0 : i.1 = 0
      · have : i = 0 := Fin.ext hi0
        rw [this, hr₂0, hr₂'0]
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        have hi := congrFun heq ⟨u.length + i.1, by simp; omega⟩
        have hnot : ¬ u.length + i.1 ≤ u.length := by omega
        simp only [concat, hnot, ↓reduceDIte] at hi
        have hidx : (⟨u.length + i.1 - u.length, by omega⟩ : Fin (w.length + 1)) = i := by
          ext; simp
        rwa [hidx] at hi
  exact le_trans hle (hFA (u ++ w))

/-- State space for the `k`-th lexicographic rank automaton in Weber's decomposition. -/
private abbrev RankState (n m : ℕ) := Fin n × (Fin n → Fin (m + 1)) × Fin m

private def rankAutomaton [Zero S] [DecidableEq S] {n m : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (k : Fin m) :
    WeightedAutomaton (RankState n m) α S where
  init s :=
    let p := s.1; let c := s.2.1; let r := s.2.2
    let f : Fin n → ℕ := fun x ↦ if A.init x ≠ 0 then (c x).1 else 0
    if A.init p ≠ 0 ∧ r.1 = prefixSum f p ∧ r.1 ≤ k.1 ∧ k.1 < r.1 + (c p).1 then
      A.init p else 0
  trans a s₁ s₂ :=
    let p := s₁.1; let c := s₁.2.1; let r := s₁.2.2
    let q := s₂.1; let c' := s₂.2.1; let r' := s₂.2.2
    let f : Fin n → ℕ := fun y ↦ if A.trans a p y ≠ 0 then (c' y).1 else 0
    if A.trans a p q ≠ 0 ∧
        (∀ x : Fin n, (c x).1 = ∑ y : Fin n, if A.trans a x y ≠ 0 then (c' y).1 else 0) ∧
        r'.1 = r.1 + prefixSum f q ∧ r'.1 ≤ k.1 ∧ k.1 < r'.1 + (c' q).1 then
      A.trans a p q else 0
  final s :=
    let p := s.1; let c := s.2.1; let r := s.2.2
    if A.final p ≠ 0 ∧
        (∀ x : Fin n, (c x).1 = if A.final x ≠ 0 then 1 else 0) ∧ r = k then
      A.final p else 0

private theorem rankAutomaton_unambiguous [Zero S] [DecidableEq S] {n m : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (k : Fin m) :
    (rankAutomaton A k).IsUnambiguous := by
  rw [WeightedAutomaton.isUnambiguous_iff]
  intro w
  rw [Finset.card_le_one]
  intro ρ₁ hρ₁ ρ₂ hρ₂
  rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
    WeightedAutomaton.isPath_iff] at hρ₁ hρ₂
  have hc_eq : ∀ (ρ : Fin (w.length + 1) → RankState n m),
      (rankAutomaton A k).IsAcceptingRun w ρ →
      ∀ (i : Fin (w.length + 1)) (x : Fin n), ((ρ i).2.1 x).1 = coCount A (w.drop i.1) x := by
    intro ρ hρ
    rw [WeightedAutomaton.isAcceptingRun_iff, WeightedAutomaton.isPath_iff] at hρ
    have hback : ∀ d : ℕ, ∀ (hd : d ≤ w.length) (x : Fin n),
        ((ρ ⟨w.length - d, by omega⟩).2.1 x).1 = coCount A (w.drop (w.length - d)) x := by
      intro d
      induction d with
      | zero =>
        intro _ x
        have hlast : (⟨w.length - 0, by omega⟩ : Fin (w.length + 1)) = Fin.last w.length := by
          ext; simp
        have hF := hρ.2.2
        simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hF
        rw [hlast, hF.1.2.1 x, Nat.sub_zero, List.drop_length, coCount_nil]
      | succ d ih =>
        intro hd x
        let j : Fin w.length := ⟨w.length - (d + 1), by omega⟩
        have hj_cast : j.castSucc = ⟨w.length - (d + 1), by omega⟩ := by ext; simp [j]
        have hj_succ : j.succ = ⟨w.length - d, by omega⟩ := by ext; simp [j]; omega
        have hstep := hρ.2.1 j
        simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hstep
        have hdrop : w.drop (w.length - (d + 1)) = w.get j :: w.drop (w.length - d) := by
          have hjlt : w.length - (d + 1) < w.length := by omega
          rw [← List.cons_getElem_drop_succ (h := hjlt)]
          congr 1
          have : w.length - (d + 1) + 1 = w.length - d := by omega
          rw [this]
        rw [hdrop, coCount_cons, ← hj_cast, hstep.1.2.1 x, hj_succ]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [ih (by omega) y]
    intro i x
    have hi : w.length - (w.length - i.1) = i.1 := by omega
    have hfin : (⟨w.length - (w.length - i.1), by omega⟩ : Fin (w.length + 1)) = i :=
      Fin.ext hi
    simpa [hfin, hi] using hback (w.length - i.1) (by omega) x
  have hc₁ := hc_eq ρ₁ ((WeightedAutomaton.isAcceptingRun_iff _ _ _).mpr
    ⟨hρ₁.1, (WeightedAutomaton.isPath_iff _ _ _).mpr hρ₁.2.1, hρ₁.2.2⟩)
  have hc₂ := hc_eq ρ₂ ((WeightedAutomaton.isAcceptingRun_iff _ _ _).mpr
    ⟨hρ₂.1, (WeightedAutomaton.isPath_iff _ _ _).mpr hρ₂.2.1, hρ₂.2.2⟩)
  have hρ_eq : ∀ t : ℕ, ∀ (ht : t < w.length + 1), ρ₁ ⟨t, ht⟩ = ρ₂ ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      have h0 : (⟨0, ht⟩ : Fin (w.length + 1)) = 0 := rfl
      rw [h0]
      have hI₁ := hρ₁.1; have hI₂ := hρ₂.1
      simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hI₁ hI₂
      have hc0 : (ρ₁ 0).2.1 = (ρ₂ 0).2.1 := by
        funext x; exact Fin.ext ((hc₁ 0 x).trans (hc₂ 0 x).symm)
      let f : Fin n → ℕ := fun x ↦ if A.init x ≠ 0 then ((ρ₁ 0).2.1 x).1 else 0
      have hf1 : f (ρ₁ 0).1 = ((ρ₁ 0).2.1 (ρ₁ 0).1).1 := by
        simp only [f, ne_eq, hI₁.1.1, not_false_eq_true, ↓reduceIte]
      have hf2 : f (ρ₂ 0).1 = ((ρ₂ 0).2.1 (ρ₂ 0).1).1 := by
        simp only [f, hc0, ne_eq, hI₂.1.1, not_false_eq_true, ↓reduceIte]
      have hpr1 : (ρ₁ 0).2.2.1 = prefixSum f (ρ₁ 0).1 := hI₁.1.2.1
      have hpr2 : (ρ₂ 0).2.2.1 = prefixSum f (ρ₂ 0).1 := by
        have := hI₂.1.2.1
        simpa only [f, hc0] using this
      have hp1 : prefixSum f (ρ₁ 0).1 ≤ k.1 ∧ k.1 < prefixSum f (ρ₁ 0).1 + f (ρ₁ 0).1 := by
        rw [← hpr1, hf1]; exact ⟨hI₁.1.2.2.1, hI₁.1.2.2.2⟩
      have hp2 : prefixSum f (ρ₂ 0).1 ≤ k.1 ∧ k.1 < prefixSum f (ρ₂ 0).1 + f (ρ₂ 0).1 := by
        rw [← hpr2, hf2]; exact ⟨hI₂.1.2.2.1, hI₂.1.2.2.2⟩
      have hq : (ρ₁ 0).1 = (ρ₂ 0).1 := prefixSum_unique f hp1 hp2
      have hr : (ρ₁ 0).2.2 = (ρ₂ 0).2.2 := Fin.ext (by rw [hpr1, hpr2, hq])
      exact Prod.ext hq (Prod.ext hc0 hr)
    | succ t ih =>
      intro ht
      let j : Fin w.length := ⟨t, by omega⟩
      have hprev : ρ₁ j.castSucc = ρ₂ j.castSucc := ih (by omega)
      have hs₁ := hρ₁.2.1 j; have hs₂ := hρ₂.2.1 j
      simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs₁ hs₂
      have hc_next : (ρ₁ j.succ).2.1 = (ρ₂ j.succ).2.1 := by
        funext x; exact Fin.ext ((hc₁ j.succ x).trans (hc₂ j.succ x).symm)
      let f : Fin n → ℕ :=
        fun y ↦ if A.trans (w.get j) (ρ₁ j.castSucc).1 y ≠ 0 then ((ρ₁ j.succ).2.1 y).1 else 0
      have hf1 : f (ρ₁ j.succ).1 = ((ρ₁ j.succ).2.1 (ρ₁ j.succ).1).1 := by
        simp only [f, ne_eq, hs₁.1.1, not_false_eq_true, ↓reduceIte]
      have hf2 : f (ρ₂ j.succ).1 = ((ρ₂ j.succ).2.1 (ρ₂ j.succ).1).1 := by
        simp only [f, hprev, hc_next, ne_eq, hs₂.1.1, not_false_eq_true, ↓reduceIte]
      have hpr1 : (ρ₁ j.succ).2.2.1 = (ρ₁ j.castSucc).2.2.1 + prefixSum f (ρ₁ j.succ).1 :=
        hs₁.1.2.2.1
      have hpr2 : (ρ₂ j.succ).2.2.1 = (ρ₁ j.castSucc).2.2.1 + prefixSum f (ρ₂ j.succ).1 := by
        have := hs₂.1.2.2.1
        simpa only [f, hprev, hc_next] using this
      have hp1 : prefixSum f (ρ₁ j.succ).1 ≤ k.1 - (ρ₁ j.castSucc).2.2.1 ∧
          k.1 - (ρ₁ j.castSucc).2.2.1 < prefixSum f (ρ₁ j.succ).1 + f (ρ₁ j.succ).1 := by
        have h2 := hs₁.1.2.2.2.1; have h3 := hs₁.1.2.2.2.2
        rw [hf1]; omega
      have hp2 : prefixSum f (ρ₂ j.succ).1 ≤ k.1 - (ρ₁ j.castSucc).2.2.1 ∧
          k.1 - (ρ₁ j.castSucc).2.2.1 < prefixSum f (ρ₂ j.succ).1 + f (ρ₂ j.succ).1 := by
        have h2 := hs₂.1.2.2.2.1; have h3 := hs₂.1.2.2.2.2
        rw [hf2]; omega
      have hq : (ρ₁ j.succ).1 = (ρ₂ j.succ).1 := prefixSum_unique f hp1 hp2
      have hr : (ρ₁ j.succ).2.2 = (ρ₂ j.succ).2.2 := Fin.ext (by rw [hpr1, hpr2, hq])
      exact Prod.ext hq (Prod.ext hc_next hr)
  funext i
  exact hρ_eq i.1 i.2

private noncomputable def runRankAt [Zero S] [DecidableEq S] {n : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (w : List α) (r : Fin (w.length + 1) → Fin n) : ℕ → ℕ
  | 0 => prefixSum (fun p ↦ if A.init p ≠ 0 then coCount A w p else 0) (r 0)
  | t + 1 =>
    if h : t < w.length then
      runRankAt A w r t +
        prefixSum (fun q ↦ if A.trans (w.get ⟨t, h⟩) (r ⟨t, by omega⟩) q ≠ 0 then
          coCount A (w.drop (t + 1)) q else 0) (r ⟨t + 1, by omega⟩)
    else runRankAt A w r t

private theorem runRankAt_bounds [Zero S] [DecidableEq S] {n : ℕ}
    (A : WeightedAutomaton (Fin n) α S) {w : List α} {r : Fin (w.length + 1) → Fin n}
    (hr : A.IsAcceptingRun w r) :
    ∀ t : ℕ, (ht : t ≤ w.length) →
      runRankAt A w r t + coCount A (w.drop t) (r ⟨t, by omega⟩) ≤ (A.acceptingRuns w).card ∧
        runRankAt A w r t ≤ runRankAt A w r w.length ∧
        runRankAt A w r w.length < runRankAt A w r t + coCount A (w.drop t) (r ⟨t, by omega⟩) := by
  obtain ⟨hI, hP, hF⟩ := (WeightedAutomaton.isAcceptingRun_iff A w r).mp hr
  have hP' := (WeightedAutomaton.isPath_iff A w r).mp hP
  have hstep : ∀ t : ℕ, (ht : t < w.length) →
      runRankAt A w r t ≤ runRankAt A w r (t + 1) ∧
      runRankAt A w r (t + 1) + coCount A (w.drop (t + 1)) (r ⟨t + 1, by omega⟩) ≤
        runRankAt A w r t + coCount A (w.drop t) (r ⟨t, by omega⟩) := by
    intro t ht
    simp only [runRankAt, ht, ↓reduceDIte]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have hdrop : w.drop t = w.get ⟨t, ht⟩ :: w.drop (t + 1) :=
      (List.cons_getElem_drop_succ (h := ht)).symm
    rw [hdrop, coCount_cons]
    let f : Fin n → ℕ := fun q ↦
      if A.trans (w.get ⟨t, ht⟩) (r ⟨t, by omega⟩) q ≠ 0 then coCount A (w.drop (t + 1)) q else 0
    have hle := prefixSum_add_le_sum f (r ⟨t + 1, by omega⟩)
    have hne : A.trans (w.get ⟨t, ht⟩) (r ⟨t, by omega⟩) (r ⟨t + 1, by omega⟩) ≠ 0 :=
      hP' ⟨t, ht⟩
    have hfx : f (r ⟨t + 1, by omega⟩) = coCount A (w.drop (t + 1)) (r ⟨t + 1, by omega⟩) := by
      simp only [f, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    rw [hfx] at hle
    rw [add_assoc]
    exact Nat.add_le_add_left hle (runRankAt A w r t)
  have h0 : runRankAt A w r 0 + coCount A (w.drop 0) (r 0) ≤ (A.acceptingRuns w).card := by
    rw [List.drop_zero, ← sum_init_coCount A w]
    let f : Fin n → ℕ := fun p ↦ if A.init p ≠ 0 then coCount A w p else 0
    have hle := prefixSum_add_le_sum f (r 0)
    have hfx : f (r 0) = coCount A w (r 0) := by
      simp only [f, ne_eq, hI, not_false_eq_true, ↓reduceIte]
    rw [hfx] at hle
    exact hle
  have htop : ∀ t : ℕ, (ht : t ≤ w.length) →
      runRankAt A w r t + coCount A (w.drop t) (r ⟨t, by omega⟩) ≤ (A.acceptingRuns w).card := by
    intro t
    induction t with
    | zero => intro _; exact h0
    | succ t ih => intro ht; exact le_trans (hstep t (by omega)).2 (ih (by omega))
  have hbot : ∀ d : ℕ, (hd : d ≤ w.length) →
      runRankAt A w r (w.length - d) ≤ runRankAt A w r w.length ∧
      runRankAt A w r w.length <
        runRankAt A w r (w.length - d) +
          coCount A (w.drop (w.length - d)) (r ⟨w.length - d, by omega⟩) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, List.drop_length, coCount_nil]
      have hlast : (⟨w.length, by omega⟩ : Fin (w.length + 1)) = Fin.last w.length := rfl
      rw [hlast]
      simp [hF]
    | succ d ih =>
      intro hd
      obtain ⟨hl1, hl2⟩ := ih (by omega)
      have ht : w.length - (d + 1) < w.length := by omega
      have hnext : w.length - (d + 1) + 1 = w.length - d := by omega
      obtain ⟨hs1, hs2⟩ := hstep (w.length - (d + 1)) ht
      have hfin_eq : r ⟨w.length - (d + 1) + 1, by omega⟩ = r ⟨w.length - d, by omega⟩ :=
        congrArg r (Fin.ext hnext)
      rw [hfin_eq] at hs2
      have hdrop_eq : w.drop (w.length - (d + 1) + 1) = w.drop (w.length - d) :=
        congrArg (fun k ↦ w.drop k) hnext
      have hrank_eq : runRankAt A w r (w.length - (d + 1) + 1) = runRankAt A w r (w.length - d) :=
        congrArg (runRankAt A w r) hnext
      rw [hdrop_eq, hrank_eq] at hs2
      rw [hrank_eq] at hs1
      exact ⟨le_trans hs1 hl1, lt_of_lt_of_le hl2 hs2⟩
  intro t ht
  have hsub : w.length - (w.length - t) = t := by omega
  obtain ⟨hb1, hb2⟩ := hbot (w.length - t) (by omega)
  have hfin_eq : r ⟨w.length - (w.length - t), by omega⟩ = r ⟨t, by omega⟩ :=
    congrArg r (Fin.ext hsub)
  have hdrop_eq : w.drop (w.length - (w.length - t)) = w.drop t :=
    congrArg (fun k ↦ w.drop k) hsub
  have hrank_eq : runRankAt A w r (w.length - (w.length - t)) = runRankAt A w r t :=
    congrArg (runRankAt A w r) hsub
  rw [hrank_eq] at hb1
  rw [hrank_eq, hdrop_eq, hfin_eq] at hb2
  exact ⟨htop t ht, hb1, hb2⟩

/-- **Weber's Decomposition (Section 4)**: Every finitely-ambiguous weighted automaton on `Fin n`
over any commutative semiring `S` with ambiguity at most `m` can be decomposed into `m` unambiguous
weighted automata whose outputs sum to `A.eval w`. -/
theorem finitelyAmbiguous_eq_sum_unambiguous [CommSemiring S] {n m : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (hFA : ∀ w, (A.acceptingRuns w).card ≤ m) :
    ∃ (N : ℕ) (U : Fin m → WeightedAutomaton (Fin N) α S),
      (∀ k, (U k).IsUnambiguous) ∧ ∀ w, A.eval w = ∑ k : Fin m, (U k).eval w := by
  classical
  obtain ⟨n', B, hTrim, hBeval, hBcard⟩ := A.exists_trim_equiv
  have hBFA : ∀ w, (B.acceptingRuns w).card ≤ m := fun w ↦ by rw [hBcard]; exact hFA w
  let e := Fintype.equivFin (RankState n' m)
  refine ⟨Fintype.card (RankState n' m), fun k ↦ (rankAutomaton B k).reindex e, ?_, ?_⟩
  · intro k
    rw [WeightedAutomaton.isUnambiguous_iff]
    intro w
    rw [WeightedAutomaton.card_acceptingRuns_reindex]
    exact (WeightedAutomaton.isUnambiguous_iff _).mp (rankAutomaton_unambiguous B k) w
  · intro w
    rw [← hBeval w]
    simp_rw [WeightedAutomaton.eval_reindex]
    rw [WeightedAutomaton.eval_eq_sum_acceptingRuns]
    simp_rw [WeightedAutomaton.eval_eq_sum_acceptingRuns]
    have hrank_lt : ∀ r ∈ B.acceptingRuns w, runRankAt B w r w.length < m := by
      intro r hr
      rw [WeightedAutomaton.mem_acceptingRuns] at hr
      obtain ⟨h1, _, _⟩ := runRankAt_bounds B hr w.length le_rfl
      have hpos : 0 < coCount B (w.drop w.length) (r ⟨w.length, by omega⟩) := by
        rw [List.drop_length, coCount_nil]
        have hF := ((WeightedAutomaton.isAcceptingRun_iff B w r).mp hr).2.2
        have hlast : (⟨w.length, by omega⟩ : Fin (w.length + 1)) = Fin.last w.length := rfl
        rw [hlast]; simp [hF]
      have hcard := hBFA w
      omega
    let mkRun : ∀ (r : Fin (w.length + 1) → Fin n'), r ∈ B.acceptingRuns w →
        Fin (w.length + 1) → RankState n' m := fun r hr i ↦
      have hacc : B.IsAcceptingRun w r := (WeightedAutomaton.mem_acceptingRuns B w r).mp hr
      have hb := runRankAt_bounds B hacc i.1 (Nat.lt_succ_iff.mp i.2)
      have hle : runRankAt B w r i.1 < m := by
        have h1 := hrank_lt r hr
        omega
      (r i, fun x ↦ ⟨coCount B (w.drop i.1) x,
        Nat.lt_succ_of_le (coCount_le_of_trim B hTrim hBFA (w.drop i.1) x)⟩,
        ⟨runRankAt B w r i.1, hle⟩)
    have hmk_acc : ∀ (r : Fin (w.length + 1) → Fin n') (hr : r ∈ B.acceptingRuns w),
        mkRun r hr ∈
          (rankAutomaton B ⟨runRankAt B w r w.length, hrank_lt r hr⟩).acceptingRuns w := by
      intro r hr
      have hacc : B.IsAcceptingRun w r := (WeightedAutomaton.mem_acceptingRuns B w r).mp hr
      obtain ⟨hI, hP, hF⟩ := (WeightedAutomaton.isAcceptingRun_iff B w r).mp hacc
      have hP' := (WeightedAutomaton.isPath_iff B w r).mp hP
      rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
        WeightedAutomaton.isPath_iff]
      refine ⟨?_, ?_, ?_⟩
      · have hb0 := runRankAt_bounds B hacc 0 (Nat.zero_le _)
        simp only [rankAutomaton, mkRun, Fin.val_zero, List.drop_zero]
        have hcond : B.init (r 0) ≠ 0 ∧
            runRankAt B w r 0 =
              prefixSum (fun x ↦ if B.init x ≠ 0 then coCount B w x else 0) (r 0) ∧
            runRankAt B w r 0 ≤ runRankAt B w r w.length ∧
            runRankAt B w r w.length < runRankAt B w r 0 + coCount B w (r 0) :=
          ⟨hI, rfl, hb0.2.1, by simpa using hb0.2.2⟩
        split_ifs
        exact hI
      · intro j
        have hbj := runRankAt_bounds B hacc (j.1 + 1) j.2
        simp only [rankAutomaton, mkRun, Fin.val_castSucc, Fin.val_succ]
        have hc_step : ∀ x : Fin n', coCount B (w.drop j.1) x =
            ∑ y : Fin n',
              if B.trans (w.get j) x y ≠ 0 then coCount B (w.drop (j.1 + 1)) y else 0 := by
          intro x
          have hdrop : w.drop j.1 = w.get j :: w.drop (j.1 + 1) :=
            (List.cons_getElem_drop_succ (h := j.2)).symm
          rw [hdrop, coCount_cons]
        have hr_step : runRankAt B w r (j.1 + 1) = runRankAt B w r j.1 +
            prefixSum (fun q ↦ if B.trans (w.get j) (r j.castSucc) q ≠ 0 then
              coCount B (w.drop (j.1 + 1)) q else 0) (r j.succ) := by
          simp only [runRankAt, j.2, ↓reduceDIte]
          rfl
        have hcond : B.trans (w.get j) (r j.castSucc) (r j.succ) ≠ 0 ∧
            (∀ x : Fin n', coCount B (w.drop j.1) x =
              ∑ y : Fin n',
                if B.trans (w.get j) x y ≠ 0 then coCount B (w.drop (j.1 + 1)) y else 0) ∧
            runRankAt B w r (j.1 + 1) = runRankAt B w r j.1 +
              prefixSum (fun q ↦ if B.trans (w.get j) (r j.castSucc) q ≠ 0 then
                coCount B (w.drop (j.1 + 1)) q else 0) (r j.succ) ∧
            runRankAt B w r (j.1 + 1) ≤ runRankAt B w r w.length ∧
            runRankAt B w r w.length <
              runRankAt B w r (j.1 + 1) + coCount B (w.drop (j.1 + 1)) (r j.succ) :=
          ⟨hP' j, hc_step, hr_step, hbj.2.1, hbj.2.2⟩
        split_ifs
        exact hP' j
      · simp only [rankAutomaton, mkRun, Fin.val_last, List.drop_length]
        split_ifs with hc
        · exact hF
        · exact absurd ⟨hF, fun x ↦ coCount_nil B x, trivial⟩ hc
    have hmk_wt : ∀ (r : Fin (w.length + 1) → Fin n') (hr : r ∈ B.acceptingRuns w),
        (rankAutomaton B ⟨runRankAt B w r w.length, hrank_lt r hr⟩).runWeight w (mkRun r hr) =
          B.runWeight w r := by
      intro r hr
      have hacc := (WeightedAutomaton.mem_acceptingRuns _ _ _).mp (hmk_acc r hr)
      obtain ⟨hI, hP, hF⟩ := (WeightedAutomaton.isAcceptingRun_iff _ _ _).mp hacc
      have hP' := (WeightedAutomaton.isPath_iff _ _ _).mp hP
      rw [WeightedAutomaton.runWeight_eq_mul, WeightedAutomaton.runWeight_eq_mul,
        WeightedAutomaton.pathWeight_eq_prod, WeightedAutomaton.pathWeight_eq_prod]
      have hIeq : (rankAutomaton B ⟨runRankAt B w r w.length, hrank_lt r hr⟩).init
          (mkRun r hr 0) = B.init (r 0) := by
        simp only [rankAutomaton] at hI ⊢
        split_ifs at hI ⊢
        · rfl
        · exact absurd rfl hI
      have hFeq : (rankAutomaton B ⟨runRankAt B w r w.length, hrank_lt r hr⟩).final
          (mkRun r hr (Fin.last w.length)) = B.final (r (Fin.last w.length)) := by
        simp only [rankAutomaton] at hF ⊢
        split_ifs at hF ⊢
        · rfl
        · exact absurd rfl hF
      have hPeq : ∀ j : Fin w.length,
          (rankAutomaton B ⟨runRankAt B w r w.length, hrank_lt r hr⟩).trans (w.get j)
            (mkRun r hr j.castSucc) (mkRun r hr j.succ) =
          B.trans (w.get j) (r j.castSucc) (r j.succ) := by
        intro j
        have hj := hP' j
        simp only [rankAutomaton] at hj ⊢
        split_ifs at hj ⊢
        · rfl
        · exact absurd rfl hj
      rw [hIeq, hFeq, Finset.prod_congr rfl fun j _ ↦ hPeq j]
    trans ∑ x ∈ (Finset.univ : Finset (Fin m)).sigma
        (fun k ↦ (rankAutomaton B k).acceptingRuns w),
        (rankAutomaton B x.1).runWeight w x.2
    swap
    · exact (Finset.sum_sigma' Finset.univ
        (fun k ↦ (rankAutomaton B k).acceptingRuns w)
        (fun k ρ ↦ (rankAutomaton B k).runWeight w ρ)).symm
    refine Finset.sum_bij
      (fun r hr ↦ ⟨⟨runRankAt B w r w.length, hrank_lt r hr⟩, mkRun r hr⟩) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hmk_acc r hr⟩
    · intro r₁ hr₁ r₂ hr₂ h
      have heq_runs : mkRun r₁ hr₁ = mkRun r₂ hr₂ := eq_of_heq (Sigma.ext_iff.mp h).2
      funext i
      exact congrArg Prod.fst (congrFun heq_runs i)
    · rintro ⟨k, ρ⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hmem
      have hacc := (WeightedAutomaton.mem_acceptingRuns _ _ _).mp hmem
      obtain ⟨hI, hP, hF⟩ := (WeightedAutomaton.isAcceptingRun_iff _ _ _).mp hacc
      have hP' := (WeightedAutomaton.isPath_iff _ _ _).mp hP
      let r : Fin (w.length + 1) → Fin n' := fun i ↦ (ρ i).1
      have hr_mem : r ∈ B.acceptingRuns w := by
        rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
          WeightedAutomaton.isPath_iff]
        refine ⟨?_, ?_, ?_⟩
        · simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hI; exact hI.1.1
        · intro j
          have hj := hP' j
          simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
          exact hj.1.1
        · simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hF; exact hF.1.1
      have hck : ∀ (i : Fin (w.length + 1)) (x : Fin n'),
          ((ρ i).2.1 x).1 = coCount B (w.drop i.1) x := by
        have hback : ∀ d : ℕ, ∀ (hd : d ≤ w.length) (x : Fin n'),
            ((ρ ⟨w.length - d, by omega⟩).2.1 x).1 = coCount B (w.drop (w.length - d)) x := by
          intro d
          induction d with
          | zero =>
            intro _ x
            have hlast : (⟨w.length - 0, by omega⟩ : Fin (w.length + 1)) = Fin.last w.length := by
              ext; simp
            simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hF
            rw [hlast, hF.1.2.1 x, Nat.sub_zero, List.drop_length, coCount_nil]
          | succ d ih =>
            intro hd x
            let j : Fin w.length := ⟨w.length - (d + 1), by omega⟩
            have hj_cast : j.castSucc = ⟨w.length - (d + 1), by omega⟩ := by ext; simp [j]
            have hj_succ : j.succ = ⟨w.length - d, by omega⟩ := by ext; simp [j]; omega
            have hstep := hP' j
            simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hstep
            have hdrop : w.drop (w.length - (d + 1)) = w.get j :: w.drop (w.length - d) := by
              have hjlt : w.length - (d + 1) < w.length := by omega
              rw [← List.cons_getElem_drop_succ (h := hjlt)]
              congr 1
              have : w.length - (d + 1) + 1 = w.length - d := by omega
              rw [this]
            rw [hdrop, coCount_cons, ← hj_cast, hstep.1.2.1 x, hj_succ]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [ih (by omega) y]
        intro i x
        have hi : w.length - (w.length - i.1) = i.1 := by omega
        have hfin : (⟨w.length - (w.length - i.1), by omega⟩ : Fin (w.length + 1)) = i :=
          Fin.ext hi
        simpa [hfin, hi] using hback (w.length - i.1) (by omega) x
      have hrk : ∀ t : ℕ, (ht : t < w.length + 1) → (ρ ⟨t, ht⟩).2.2.1 = runRankAt B w r t := by
        intro t
        induction t with
        | zero =>
          intro ht
          have h0 : (⟨0, ht⟩ : Fin (w.length + 1)) = 0 := rfl
          rw [h0]
          simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hI
          rw [hI.1.2.1, runRankAt]
          congr 1; funext x; simp only [hck 0 x, Fin.val_zero, List.drop_zero]
        | succ t ih =>
          intro ht
          let j : Fin w.length := ⟨t, by omega⟩
          have hj := hP' j
          simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
          have hstep : (ρ j.succ).2.2.1 = (ρ j.castSucc).2.2.1 +
              prefixSum (fun y ↦ if B.trans (w.get j) (ρ j.castSucc).1 y ≠ 0 then
                ((ρ j.succ).2.1 y).1 else 0) (ρ j.succ).1 := hj.1.2.2.1
          change (ρ j.succ).2.2.1 = _
          have hjc : j.castSucc = ⟨t, by omega⟩ := rfl
          rw [hstep, hjc, ih (by omega)]
          have htl : t < w.length := by omega
          simp only [runRankAt, htl, ↓reduceDIte]
          congr 2; funext y
          simp only [r, hck j.succ y, Fin.val_succ, j]
      have hk_eq : (⟨runRankAt B w r w.length, hrank_lt r hr_mem⟩ : Fin m) = k := by
        apply Fin.ext
        simp only [rankAutomaton, ne_eq, ite_eq_right_iff, Classical.not_imp] at hF
        have h1 := hrk w.length (Nat.lt_succ_self _)
        have hlast :
            (⟨w.length, Nat.lt_succ_self _⟩ : Fin (w.length + 1)) = Fin.last w.length := rfl
        rw [hlast, hF.1.2.2] at h1
        exact h1.symm
      refine ⟨r, hr_mem, Sigma.ext hk_eq ?_⟩
      have hunamb := (WeightedAutomaton.isUnambiguous_iff _).mp (rankAutomaton_unambiguous B k) w
      have hmk' : mkRun r hr_mem ∈ (rankAutomaton B k).acceptingRuns w := by
        rw [← hk_eq]; exact hmk_acc r hr_mem
      have heq_run : mkRun r hr_mem = ρ := Finset.card_le_one.mp hunamb _ hmk' _ hmem
      cases hk_eq
      simpa using heq_run
    · intro r hr
      exact (hmk_wt r hr).symm

/-- **Section 4**: Every finitely-ambiguously recognisable function over `ℕ_{min,+}` is
finite-min recognisable. -/
theorem finitelyAmbiguous_minPlus_isFiniteMin {α : Type*} {f : List α → ENat}
    (hFA : IsFinitelyAmbiguousMinPlus f) : IsFiniteMinRecognisable f := by
  obtain ⟨n, A, hFA_A, hf⟩ := (isFinitelyAmbiguousMinPlus_iff f).mp hFA
  obtain ⟨m, hm⟩ := (WeightedAutomaton.isFinitelyAmbiguous_iff A).mp hFA_A
  by_cases hm0 : m = 0
  · subst hm0
    have hf_top : ∀ w, f w = ⊤ := by
      intro w
      have hemp : A.acceptingRuns w = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hm w))
      rw [hf, WeightedAutomaton.eval_eq_sum_acceptingRuns, hemp, Finset.sum_empty]
      rfl
    have htop_rec : IsRecognisableNatInf (fun _ : List α ↦ (⊤ : ENat)) := by
      let B : WeightedAutomaton Unit α ENat :=
        { trans := fun _ _ _ ↦ 1
          init := fun _ ↦ ⊤
          final := fun _ ↦ 1 }
      refine isRecognisableNatInf_of_fintype B fun w ↦ ?_
      have hwm : ∀ u : List α, B.wordMatrix u () () = 1 := by
        intro u
        induction u with
        | nil => simp
        | cons a u ih =>
          rw [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fintype.sum_unique, ih]
          simp [B]
      simp [WeightedAutomaton.eval_eq_dotProduct, dotProduct, Matrix.mulVec, B, hwm]
    rw [isFiniteMinRecognisable_iff]
    exact ⟨1, Nat.one_pos, fun _ ↦ fun _ ↦ ⊤, fun _ ↦ htop_rec, fun w ↦ by simp [hf_top w]⟩
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    obtain ⟨N, U, hU_unamb, hsum⟩ := finitelyAmbiguous_eq_sum_unambiguous A hm
    let fs : Fin m → List α → ENat := fun k w ↦ ((U k).eval w).untrop
    have hfs_rec : ∀ k : Fin m, IsRecognisableNatInf (fs k) := by
      intro k
      apply unambiguous_minPlus_isRecognisableNatInf
      rw [isUnambiguousMinPlus_iff]
      exact ⟨N, U k, hU_unamb k, fun _ ↦ rfl⟩
    rw [isFiniteMinRecognisable_iff]
    refine ⟨m, hmpos, fs, hfs_rec, fun w ↦ ?_⟩
    rw [hf, hsum w]
    change (∑ k : Fin m, (U k).eval w).untrop = ⨅ k : Fin m, ((U k).eval w).untrop
    exact MinTropical.untrop_sum (fun k : Fin m ↦ (U k).eval w)

end WeberDecomposition

end Papers.arxiv_2001_06272
