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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2001_06272.Semirings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith

/-!
# Weighted Automata, Recognizability, and Pumping Representations

This module defines weighted automata, their word-matrix and run-sum semantics, trimness,
ambiguity classes (unambiguous, finitely ambiguous, polynomially ambiguous), recognizability
predicates over `ℕ_{+,×}`, `ℕ_{min,+}`, and `ℕ_{max,+}`, and the pumping-representation,
refinement, partition, selection-set, and linear-slope machinery of `arXiv:2001.06272`.
-/

public section

namespace Papers.arxiv_2001_06272

/-! ### Weighted Automata, Runs, and Ambiguity Classes -/

/-- A weighted automaton `𝒜 = (Q, α, {M_a}_{a ∈ α}, I, F)` over alphabet `α` and semiring `S`. -/
@[ext]
structure WeightedAutomaton (Q α S : Type*) where
  /-- Transition weight matrix `M_a` for each letter `a ∈ α`. -/
  trans : α → Matrix Q Q S
  /-- Initial weight vector `I`. -/
  init : Q → S
  /-- Final weight vector `F`. -/
  final : Q → S

namespace WeightedAutomaton

section Semiring

variable {Q α S : Type*}

/-- The product of transition matrices `M_w = M_{a_1} ⋯ M_{a_n}` along a word `w`. -/
def wordMatrix [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) (w : List α) : Matrix Q Q S :=
  (w.map A.trans).prod

theorem wordMatrix_eq_list_prod [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) (w : List α) :
    A.wordMatrix w = (w.map A.trans).prod := by rfl

@[simp]
theorem wordMatrix_nil [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) : A.wordMatrix [] = 1 := by
  rfl

theorem wordMatrix_singleton [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) (a : α) : A.wordMatrix [a] = A.trans a := by
  simp [wordMatrix]

@[simp]
theorem wordMatrix_cons [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) (a : α) (w : List α) :
    A.wordMatrix (a :: w) = A.trans a * A.wordMatrix w := by
  simp [wordMatrix]

@[simp]
theorem wordMatrix_append [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) (u v : List α) :
    A.wordMatrix (u ++ v) = A.wordMatrix u * A.wordMatrix v := by
  simp [wordMatrix]

/-- Output `⟦𝒜⟧(w) = Iᵀ · M_w · F` of a weighted automaton on a word `w`. -/
def eval [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) (w : List α) : S :=
  dotProduct A.init (Matrix.mulVec (A.wordMatrix w) A.final)

theorem eval_eq_dotProduct [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) (w : List α) :
    A.eval w = dotProduct A.init (Matrix.mulVec (A.wordMatrix w) A.final) := by rfl

/-- A valid transition path `q₀ → q₁ → ⋯ → qₙ` along a word `w` with all transitions nonzero. -/
def IsPath [Zero S] (A : WeightedAutomaton Q α S) (w : List α)
    (r : Fin (w.length + 1) → Q) : Prop :=
  ∀ i : Fin w.length, A.trans (w.get i) (r i.castSucc) (r i.succ) ≠ 0

theorem isPath_iff [Zero S] (A : WeightedAutomaton Q α S) (w : List α)
    (r : Fin (w.length + 1) → Q) :
    A.IsPath w r ↔ ∀ i : Fin w.length, A.trans (w.get i) (r i.castSucc) (r i.succ) ≠ 0 := by rfl

/-- Existence of a nonzero transition path from `p` to `q` along word `w`. -/
def HasPath [Zero S] (A : WeightedAutomaton Q α S) (w : List α) (p q : Q) : Prop :=
  ∃ r : Fin (w.length + 1) → Q, r 0 = p ∧ r (Fin.last w.length) = q ∧ A.IsPath w r

theorem hasPath_iff [Zero S] (A : WeightedAutomaton Q α S) (w : List α) (p q : Q) :
    A.HasPath w p q ↔
      ∃ r : Fin (w.length + 1) → Q, r 0 = p ∧ r (Fin.last w.length) = q ∧ A.IsPath w r := by rfl

/-- A state sequence `r` is an accepting run of `A` on `w`. -/
def IsAcceptingRun [Zero S] (A : WeightedAutomaton Q α S) (w : List α)
    (r : Fin (w.length + 1) → Q) : Prop :=
  A.init (r 0) ≠ 0 ∧ A.IsPath w r ∧ A.final (r (Fin.last w.length)) ≠ 0

theorem isAcceptingRun_iff [Zero S] (A : WeightedAutomaton Q α S) (w : List α)
    (r : Fin (w.length + 1) → Q) :
    A.IsAcceptingRun w r ↔
      A.init (r 0) ≠ 0 ∧ A.IsPath w r ∧ A.final (r (Fin.last w.length)) ≠ 0 := by rfl

/-- The finite set `Run_𝒜(w)` of all accepting runs of `A` on `w`. -/
noncomputable def acceptingRuns [Fintype Q] [Zero S]
    (A : WeightedAutomaton Q α S) (w : List α) : Finset (Fin (w.length + 1) → Q) := by
  classical
  exact Finset.univ.filter (A.IsAcceptingRun w)

theorem mem_acceptingRuns [Fintype Q] [Zero S]
    (A : WeightedAutomaton Q α S) (w : List α) (r : Fin (w.length + 1) → Q) :
    r ∈ A.acceptingRuns w ↔ A.IsAcceptingRun w r := by
  classical
  simp [acceptingRuns]

/-- The product of transition weights along a state sequence `r` on `w`. -/
def pathWeight [CommSemiring S] (A : WeightedAutomaton Q α S) (w : List α)
    (r : Fin (w.length + 1) → Q) : S :=
  ∏ i : Fin w.length, A.trans (w.get i) (r i.castSucc) (r i.succ)

theorem pathWeight_eq_prod [CommSemiring S] (A : WeightedAutomaton Q α S) (w : List α)
    (r : Fin (w.length + 1) → Q) :
    A.pathWeight w r = ∏ i : Fin w.length, A.trans (w.get i) (r i.castSucc) (r i.succ) := by rfl

/-- The weight `|ρ| = I(q₀) · (∏ᵢ M_{aᵢ}(q_{i-1}, qᵢ)) · F(qₙ)` of a state sequence `r` on `w`. -/
def runWeight [CommSemiring S] (A : WeightedAutomaton Q α S) (w : List α)
    (r : Fin (w.length + 1) → Q) : S :=
  A.init (r 0) * A.pathWeight w r * A.final (r (Fin.last w.length))

theorem runWeight_eq_mul [CommSemiring S] (A : WeightedAutomaton Q α S) (w : List α)
    (r : Fin (w.length + 1) → Q) :
    A.runWeight w r = A.init (r 0) * A.pathWeight w r * A.final (r (Fin.last w.length)) := by rfl

theorem pathWeight_cons [CommSemiring S] (A : WeightedAutomaton Q α S) (a : α) (w : List α)
    (r : Fin ((a :: w).length + 1) → Q) :
    A.pathWeight (a :: w) r =
      A.trans a (r 0) (r 1) * A.pathWeight w (fun i ↦ r i.succ) := by
  simp only [pathWeight, List.length_cons]
  rw [Fin.prod_univ_succ]
  congr 1

theorem wordMatrix_apply_eq_sum_paths [Fintype Q] [DecidableEq Q] [CommSemiring S]
    (A : WeightedAutomaton Q α S) (w : List α) (p q : Q) :
    A.wordMatrix w p q =
      ∑ r : Fin (w.length + 1) → Q,
        if r 0 = p ∧ r (Fin.last w.length) = q then A.pathWeight w r else 0 := by
  induction w generalizing p with
  | nil =>
    simp only [wordMatrix_nil, List.length_nil, pathWeight, Finset.univ_eq_empty, Finset.prod_empty]
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (fun _ ↦ p)]
      · simp
      · intro r _ hr
        have : r 0 ≠ p := by
          intro h0
          apply hr
          funext i
          fin_cases i
          exact h0
        simp [this]
      · simp
    · simp only [Matrix.one_apply_ne hpq]
      symm
      apply Finset.sum_eq_zero
      intro r _
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hpq
      · rfl
  | cons a w ih =>
    rw [wordMatrix_cons, Matrix.mul_apply]
    simp_rw [ih]
    trans ∑ r' : Fin (w.length + 1) → Q,
        if r' (Fin.last w.length) = q then
          A.trans a p (r' 0) * A.pathWeight w r'
        else 0
    · calc
        (∑ mid : Q, A.trans a p mid *
            (∑ r' : Fin (w.length + 1) → Q,
              if r' 0 = mid ∧ r' (Fin.last w.length) = q then A.pathWeight w r' else 0))
            = ∑ mid : Q, ∑ r' : Fin (w.length + 1) → Q,
                (if r' 0 = mid ∧ r' (Fin.last w.length) = q then
                  A.trans a p mid * A.pathWeight w r'
                else 0) := by
              congr 1; ext mid; rw [Finset.mul_sum]; congr 1; ext r'; split_ifs <;> simp
        _ = ∑ r' : Fin (w.length + 1) → Q, ∑ mid : Q,
              (if r' 0 = mid ∧ r' (Fin.last w.length) = q then
                A.trans a p mid * A.pathWeight w r'
              else 0) := Finset.sum_comm
        _ = ∑ r' : Fin (w.length + 1) → Q,
              (if r' (Fin.last w.length) = q then
                A.trans a p (r' 0) * A.pathWeight w r'
              else 0) := by
              congr 1; ext r'
              by_cases hq : r' (Fin.last w.length) = q
              · simp [hq]
              · simp [hq]
    · symm
      let e : (Q × (Fin (w.length + 1) → Q)) ≃ (Fin (w.length + 2) → Q) :=
        { toFun := fun ⟨x, r'⟩ ↦ Fin.cons (α := fun _ ↦ Q) x r'
          invFun := fun r ↦ (r 0, fun i ↦ r i.succ)
          left_inv := fun ⟨x, r'⟩ ↦ by ext <;> simp
          right_inv := fun r ↦ by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp }
      change (∑ r : Fin (w.length + 2) → Q,
          if r 0 = p ∧ r (Fin.last (a :: w).length) = q then A.pathWeight (a :: w) r else 0) = _
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · congr 1
        ext r'
        have hlast : Fin.cons (α := fun _ ↦ Q) p r' (Fin.last (a :: w).length) =
            r' (Fin.last w.length) := by
          change Fin.cons (α := fun _ ↦ Q) p r' (Fin.last (w.length + 1)) = r' (Fin.last w.length)
          rw [← Fin.succ_last]
          simp
        have hpw : A.pathWeight (a :: w) (Fin.cons (α := fun _ ↦ Q) p r') =
            A.trans a p (r' 0) * A.pathWeight w r' := by
          rw [pathWeight_cons]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rfl
        change (if Fin.cons (α := fun _ ↦ Q) p r' 0 = p ∧
            Fin.cons (α := fun _ ↦ Q) p r' (Fin.last (a :: w).length) = q then
            A.pathWeight (a :: w) (Fin.cons (α := fun _ ↦ Q) p r') else 0) = _
        simp only [Fin.cons_zero, hlast, hpw, true_and]
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro r' _
        change (if Fin.cons (α := fun _ ↦ Q) x r' 0 = p ∧
            Fin.cons (α := fun _ ↦ Q) x r' (Fin.last (a :: w).length) = q then
            A.pathWeight (a :: w) (Fin.cons (α := fun _ ↦ Q) x r') else 0) = 0
        simp only [Fin.cons_zero, hx, false_and, ↓reduceIte]
      · simp

/-- Fundamental identity `⟦𝒜⟧(w) = ∑_{ρ ∈ Run_𝒜(w)} |ρ|`. -/
theorem eval_eq_sum_acceptingRuns [Fintype Q] [DecidableEq Q] [CommSemiring S]
    (A : WeightedAutomaton Q α S) (w : List α) :
    A.eval w = ∑ r ∈ A.acceptingRuns w, A.runWeight w r := by
  classical
  have hsum : A.eval w = ∑ r : Fin (w.length + 1) → Q, A.runWeight w r := by
    simp only [eval, dotProduct, Matrix.mulVec, Finset.mul_sum, wordMatrix_apply_eq_sum_paths]
    calc
      (∑ p : Q, ∑ q : Q, A.init p *
          ((∑ r : Fin (w.length + 1) → Q,
            if r 0 = p ∧ r (Fin.last w.length) = q then A.pathWeight w r else 0) * A.final q))
          = ∑ p : Q, ∑ q : Q, ∑ r : Fin (w.length + 1) → Q,
              (if r 0 = p ∧ r (Fin.last w.length) = q then A.runWeight w r else 0) := by
            congr 1; ext p; congr 1; ext q
            rw [Finset.sum_mul, Finset.mul_sum]
            congr 1; ext r
            split_ifs with h
            · rw [runWeight, h.1, h.2, mul_assoc]
            · simp
      _ = ∑ r : Fin (w.length + 1) → Q, ∑ p : Q, ∑ q : Q,
            (if r 0 = p ∧ r (Fin.last w.length) = q then A.runWeight w r else 0) := by
            trans ∑ p : Q, ∑ r : Fin (w.length + 1) → Q, ∑ q : Q,
              (if r 0 = p ∧ r (Fin.last w.length) = q then A.runWeight w r else 0)
            · congr 1; ext p; exact Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ r : Fin (w.length + 1) → Q, A.runWeight w r := by
            congr 1; ext r
            rw [Finset.sum_eq_single (r 0)]
            · rw [Finset.sum_eq_single (r (Fin.last w.length))]
              · simp
              · intro q _ hq; simp [Ne.symm hq]
              · simp
            · intro p _ hp
              apply Finset.sum_eq_zero
              intro q _
              simp [Ne.symm hp]
            · simp
  rw [hsum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  rw [mem_acceptingRuns] at hr
  simp only [IsAcceptingRun, IsPath, not_and, Classical.not_not] at hr
  by_cases hI : A.init (r 0) = 0
  · simp [runWeight, hI]
  · by_cases hP : ∀ i : Fin w.length, A.trans (w.get i) (r i.castSucc) (r i.succ) ≠ 0
    · have hF : A.final (r (Fin.last w.length)) = 0 := hr hI hP
      simp [runWeight, hF]
    · push Not at hP
      obtain ⟨i, hi⟩ := hP
      have hpw : A.pathWeight w r = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [runWeight, hpw]

theorem hasPath_nil [Zero S] (A : WeightedAutomaton Q α S) {p q : Q} :
    A.HasPath [] p q ↔ p = q := by
  constructor
  · rintro ⟨r, h0, hlast, _⟩
    exact h0.symm.trans hlast
  · rintro rfl
    exact ⟨fun _ ↦ p, rfl, rfl, fun i ↦ Fin.elim0 i⟩

theorem hasPath_singleton [Zero S] (A : WeightedAutomaton Q α S) {a : α} {p q : Q} :
    A.HasPath [a] p q ↔ A.trans a p q ≠ 0 := by
  constructor
  · rintro ⟨r, h0, hlast, hpath⟩
    have hi := hpath ⟨0, by simp⟩
    have h1 : (⟨0, by simp⟩ : Fin [a].length).succ = Fin.last [a].length := by
      ext; simp
    have h0' : (⟨0, by simp⟩ : Fin [a].length).castSucc = 0 := by
      ext; simp
    rw [h0', h1, h0, hlast] at hi
    simpa using hi
  · intro h
    refine ⟨![p, q], rfl, rfl, ?_⟩
    intro i
    fin_cases i
    simpa using h

theorem hasPath_append [Zero S] (A : WeightedAutomaton Q α S) {u v : List α} {p q : Q} :
    A.HasPath (u ++ v) p q ↔ ∃ m : Q, A.HasPath u p m ∧ A.HasPath v m q := by
  constructor
  · rintro ⟨r, h0, hlast, hpath⟩
    refine ⟨r ⟨u.length, by simp⟩, ?_, ?_⟩
    · refine ⟨fun i ↦ r ⟨i.1, by simp; omega⟩, h0, rfl, ?_⟩
      intro i
      have hi := hpath ⟨i.1, by simp; omega⟩
      have hget : (u ++ v).get ⟨i.1, by simp; omega⟩ = u.get i := by
        simp [List.getElem_append_left i.2]
      simpa [hget] using hi
    · refine ⟨fun i ↦ r ⟨u.length + i.1, by simp; omega⟩, by simp, ?_, ?_⟩
      · dsimp only
        have hidx : (⟨u.length + (Fin.last v.length).1, by simp⟩ : Fin ((u ++ v).length + 1)) =
            Fin.last (u ++ v).length := by ext; simp
        rw [hidx, hlast]
      · intro i
        have hi := hpath ⟨u.length + i.1, by simp⟩
        have hget : (u ++ v).get ⟨u.length + i.1, by simp⟩ = v.get i := by
          simp
        have h1 : (⟨u.length + i.1, by simp⟩ : Fin (u ++ v).length).castSucc =
            ⟨u.length + i.castSucc.1, by simp⟩ := by ext; simp
        have h2 : (⟨u.length + i.1, by simp⟩ : Fin (u ++ v).length).succ =
            ⟨u.length + i.succ.1, by simp⟩ := by ext; simp; omega
        rw [hget, h1, h2] at hi
        exact hi
  · rintro ⟨m, ⟨r₁, h₁0, h₁l, hp₁⟩, ⟨r₂, h₂0, h₂l, hp₂⟩⟩
    let r : Fin ((u ++ v).length + 1) → Q := fun i ↦
      if h : i.1 ≤ u.length then r₁ ⟨i.1, Nat.lt_succ_of_le h⟩
      else r₂ ⟨i.1 - u.length, by
        have hi : i.1 < u.length + v.length + 1 := by simpa [List.length_append] using i.2
        omega⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · simp [r, h₁0]
    · simp only [r, Fin.val_last, List.length_append]
      split_ifs with h
      · have hv0 : v.length = 0 := by omega
        have heq : (⟨u.length + v.length, Nat.lt_succ_of_le h⟩ : Fin (u.length + 1)) =
            Fin.last u.length := by ext; simp [hv0]
        rw [heq, h₁l, ← h₂0]
        have h0l : (0 : Fin (v.length + 1)) = Fin.last v.length := by ext; simp [hv0]
        rw [h0l, h₂l]
      · have hidx : (⟨u.length + v.length - u.length, by omega⟩ : Fin (v.length + 1)) =
            Fin.last v.length := by ext; simp
        rw [hidx, h₂l]
    · intro i
      have hi_lt : i.1 < u.length + v.length := by
        simpa [List.length_append] using i.2
      by_cases hi : i.1 < u.length
      · have h1 : i.castSucc.1 ≤ u.length := by simp; omega
        have h2 : i.succ.1 ≤ u.length := by simp; omega
        have hget : (u ++ v).get i = u.get ⟨i.1, hi⟩ := by
          simp [List.getElem_append_left hi]
        simp only [r, h1, h2, ↓reduceDIte, hget]
        exact hp₁ ⟨i.1, hi⟩
      · have hge : u.length ≤ i.1 := by omega
        have h2 : ¬ i.succ.1 ≤ u.length := by simp; omega
        have hget : (u ++ v).get i = v.get ⟨i.1 - u.length, by omega⟩ := by
          simp [List.getElem_append_right hge]
        simp only [r, h2, ↓reduceDIte, hget]
        split_ifs with h1
        · have heq : i.1 = u.length := by simp at h1; omega
          have hlast1 : (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (u.length + 1)) =
              Fin.last u.length := by ext; simp [heq]
          rw [hlast1, h₁l, ← h₂0]
          have h0 : (⟨i.1 - u.length, by omega⟩ : Fin v.length).castSucc = 0 := by
            ext; simp [heq]
          have hs : (⟨i.1 - u.length, by omega⟩ : Fin v.length).succ =
              ⟨i.succ.1 - u.length, by simp only [Fin.val_succ]; omega⟩ := by
            ext; simp only [Fin.val_succ]; omega
          rw [← h0, ← hs]
          exact hp₂ ⟨i.1 - u.length, by omega⟩
        · have h1' : (⟨i.castSucc.1 - u.length, by simp only [Fin.val_castSucc]; omega⟩ :
              Fin (v.length + 1)) =
              (⟨i.1 - u.length, by omega⟩ : Fin v.length).castSucc := by ext; simp
          have h2' : (⟨i.succ.1 - u.length, by simp only [Fin.val_succ]; omega⟩ :
              Fin (v.length + 1)) =
              (⟨i.1 - u.length, by omega⟩ : Fin v.length).succ := by
            ext; simp only [Fin.val_succ]; omega
          rw [h1', h2']
          exact hp₂ ⟨i.1 - u.length, by omega⟩

/-- A state `q` is accessible if it is reachable from some initial state. -/
def IsAccessible [Zero S] (A : WeightedAutomaton Q α S) (q : Q) : Prop :=
  ∃ (w : List α) (p : Q), A.init p ≠ 0 ∧ A.HasPath w p q

theorem isAccessible_iff [Zero S] (A : WeightedAutomaton Q α S) (q : Q) :
    A.IsAccessible q ↔ ∃ (w : List α) (p : Q), A.init p ≠ 0 ∧ A.HasPath w p q := by rfl

/-- A state `q` is co-accessible if some final state is reachable from `q`. -/
def IsCoaccessible [Zero S] (A : WeightedAutomaton Q α S) (q : Q) : Prop :=
  ∃ (w : List α) (r : Q), A.HasPath w q r ∧ A.final r ≠ 0

theorem isCoaccessible_iff [Zero S] (A : WeightedAutomaton Q α S) (q : Q) :
    A.IsCoaccessible q ↔ ∃ (w : List α) (r : Q), A.HasPath w q r ∧ A.final r ≠ 0 := by rfl

/-- A weighted automaton is trim if every state is both accessible and co-accessible. -/
def IsTrim [Zero S] (A : WeightedAutomaton Q α S) : Prop :=
  ∀ q : Q, A.IsAccessible q ∧ A.IsCoaccessible q

theorem isTrim_iff [Zero S] (A : WeightedAutomaton Q α S) :
    A.IsTrim ↔ ∀ q : Q, A.IsAccessible q ∧ A.IsCoaccessible q := by rfl

/-- `A` is unambiguous (U-WA) if every word has at most one accepting run. -/
def IsUnambiguous [Fintype Q] [Zero S] (A : WeightedAutomaton Q α S) : Prop :=
  ∀ w : List α, (A.acceptingRuns w).card ≤ 1

theorem isUnambiguous_iff [Fintype Q] [Zero S] (A : WeightedAutomaton Q α S) :
    A.IsUnambiguous ↔ ∀ w : List α, (A.acceptingRuns w).card ≤ 1 := by rfl

/-- `A` is finitely ambiguous (FA-WA) if the number of accepting runs is uniformly bounded. -/
def IsFinitelyAmbiguous [Fintype Q] [Zero S] (A : WeightedAutomaton Q α S) : Prop :=
  ∃ N : ℕ, ∀ w : List α, (A.acceptingRuns w).card ≤ N

theorem isFinitelyAmbiguous_iff [Fintype Q] [Zero S] (A : WeightedAutomaton Q α S) :
    A.IsFinitelyAmbiguous ↔ ∃ N : ℕ, ∀ w : List α, (A.acceptingRuns w).card ≤ N := by rfl

/-- `A` is polynomially ambiguous (PA-WA) if the number of accepting runs is bounded by a
polynomial in the word length. -/
def IsPolynomiallyAmbiguous [Fintype Q] [Zero S] (A : WeightedAutomaton Q α S) : Prop :=
  ∃ P : Polynomial ℕ, ∀ w : List α, (A.acceptingRuns w).card ≤ P.eval w.length

theorem isPolynomiallyAmbiguous_iff [Fintype Q] [Zero S] (A : WeightedAutomaton Q α S) :
    A.IsPolynomiallyAmbiguous ↔
      ∃ P : Polynomial ℕ, ∀ w : List α, (A.acceptingRuns w).card ≤ P.eval w.length := by rfl

theorem IsUnambiguous.isFinitelyAmbiguous [Fintype Q] [Zero S]
    {A : WeightedAutomaton Q α S} (h : A.IsUnambiguous) : A.IsFinitelyAmbiguous :=
  ⟨1, h⟩

theorem IsFinitelyAmbiguous.isPolynomiallyAmbiguous [Fintype Q] [Zero S]
    {A : WeightedAutomaton Q α S} (h : A.IsFinitelyAmbiguous) : A.IsPolynomiallyAmbiguous := by
  obtain ⟨N, hN⟩ := h
  exact ⟨Polynomial.C N, fun w ↦ by simpa using hN w⟩

/-- Reindex the state space of a weighted automaton along an equivalence `e : Q ≃ Q'`. -/
def reindex {Q' : Type*} (A : WeightedAutomaton Q α S) (e : Q ≃ Q') :
    WeightedAutomaton Q' α S where
  trans a p q := A.trans a (e.symm p) (e.symm q)
  init q := A.init (e.symm q)
  final q := A.final (e.symm q)

@[simp]
theorem reindex_trans {Q' : Type*} (A : WeightedAutomaton Q α S) (e : Q ≃ Q') (a : α) (p q : Q') :
    (A.reindex e).trans a p q = A.trans a (e.symm p) (e.symm q) := by rfl

@[simp]
theorem reindex_init {Q' : Type*} (A : WeightedAutomaton Q α S) (e : Q ≃ Q') (q : Q') :
    (A.reindex e).init q = A.init (e.symm q) := by rfl

@[simp]
theorem reindex_final {Q' : Type*} (A : WeightedAutomaton Q α S) (e : Q ≃ Q') (q : Q') :
    (A.reindex e).final q = A.final (e.symm q) := by rfl

theorem wordMatrix_reindex {Q' : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    [Semiring S] (A : WeightedAutomaton Q α S) (e : Q ≃ Q') (w : List α) (p q : Q') :
    (A.reindex e).wordMatrix w p q = A.wordMatrix w (e.symm p) (e.symm q) := by
  induction w generalizing p with
  | nil =>
    simp [wordMatrix_nil, Matrix.one_apply, e.symm.injective.eq_iff]
  | cons a w ih =>
    simp only [wordMatrix_cons, Matrix.mul_apply]
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ by rw [ih]; rfl

theorem eval_reindex {Q' : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    [Semiring S] (A : WeightedAutomaton Q α S) (e : Q ≃ Q') (w : List α) :
    (A.reindex e).eval w = A.eval w := by
  simp only [eval, dotProduct, Matrix.mulVec]
  refine Fintype.sum_equiv e.symm _ _ fun p ↦ ?_
  change A.init (e.symm p) * ∑ j : Q', (A.reindex e).wordMatrix w p j * A.final (e.symm j) =
    A.init (e.symm p) * ∑ j : Q, A.wordMatrix w (e.symm p) j * A.final j
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun q ↦ by rw [wordMatrix_reindex]

theorem card_acceptingRuns_reindex {Q' : Type*} [Fintype Q] [Fintype Q'] [Zero S]
    (A : WeightedAutomaton Q α S) (e : Q ≃ Q') (w : List α) :
    ((A.reindex e).acceptingRuns w).card = (A.acceptingRuns w).card := by
  classical
  refine Finset.card_bij (fun r _ ↦ e.symm ∘ r) ?_ ?_ ?_
  · intro r hr
    rw [mem_acceptingRuns] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ h
    funext i
    exact e.symm.injective (congrFun h i)
  · intro r hr
    refine ⟨e ∘ r, ?_, ?_⟩
    · rw [mem_acceptingRuns] at hr ⊢
      simpa [IsAcceptingRun, IsPath, reindex] using hr
    · funext i; simp

/-- Disjoint union `A ⊕ B` of two weighted automata, computing the sum of their outputs. -/
def sum {Q₁ Q₂ : Type*} [Zero S] (A : WeightedAutomaton Q₁ α S) (B : WeightedAutomaton Q₂ α S) :
    WeightedAutomaton (Q₁ ⊕ Q₂) α S where
  trans a p q := match p, q with
    | Sum.inl p₁, Sum.inl q₁ => A.trans a p₁ q₁
    | Sum.inr p₂, Sum.inr q₂ => B.trans a p₂ q₂
    | _, _ => 0
  init := Sum.elim A.init B.init
  final := Sum.elim A.final B.final

@[simp]
theorem sum_init_inl {Q₁ Q₂ : Type*} [Zero S] (A : WeightedAutomaton Q₁ α S)
    (B : WeightedAutomaton Q₂ α S) (q : Q₁) : (A.sum B).init (Sum.inl q) = A.init q := by rfl

@[simp]
theorem sum_init_inr {Q₁ Q₂ : Type*} [Zero S] (A : WeightedAutomaton Q₁ α S)
    (B : WeightedAutomaton Q₂ α S) (q : Q₂) : (A.sum B).init (Sum.inr q) = B.init q := by rfl

@[simp]
theorem sum_final_inl {Q₁ Q₂ : Type*} [Zero S] (A : WeightedAutomaton Q₁ α S)
    (B : WeightedAutomaton Q₂ α S) (q : Q₁) : (A.sum B).final (Sum.inl q) = A.final q := by rfl

@[simp]
theorem sum_final_inr {Q₁ Q₂ : Type*} [Zero S] (A : WeightedAutomaton Q₁ α S)
    (B : WeightedAutomaton Q₂ α S) (q : Q₂) : (A.sum B).final (Sum.inr q) = B.final q := by rfl

@[simp]
theorem sum_trans_inl_inl {Q₁ Q₂ : Type*} [Zero S] (A : WeightedAutomaton Q₁ α S)
    (B : WeightedAutomaton Q₂ α S) (a : α) (p q : Q₁) :
    (A.sum B).trans a (Sum.inl p) (Sum.inl q) = A.trans a p q := by rfl

@[simp]
theorem sum_trans_inl_inr {Q₁ Q₂ : Type*} [Zero S] (A : WeightedAutomaton Q₁ α S)
    (B : WeightedAutomaton Q₂ α S) (a : α) (p : Q₁) (q : Q₂) :
    (A.sum B).trans a (Sum.inl p) (Sum.inr q) = 0 := by rfl

@[simp]
theorem sum_trans_inr_inl {Q₁ Q₂ : Type*} [Zero S] (A : WeightedAutomaton Q₁ α S)
    (B : WeightedAutomaton Q₂ α S) (a : α) (p : Q₂) (q : Q₁) :
    (A.sum B).trans a (Sum.inr p) (Sum.inl q) = 0 := by rfl

@[simp]
theorem sum_trans_inr_inr {Q₁ Q₂ : Type*} [Zero S] (A : WeightedAutomaton Q₁ α S)
    (B : WeightedAutomaton Q₂ α S) (a : α) (p q : Q₂) :
    (A.sum B).trans a (Sum.inr p) (Sum.inr q) = B.trans a p q := by rfl

theorem wordMatrix_sum {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Semiring S] (A : WeightedAutomaton Q₁ α S) (B : WeightedAutomaton Q₂ α S) (w : List α) :
    ∀ p q : Q₁ ⊕ Q₂, (A.sum B).wordMatrix w p q = match p, q with
      | Sum.inl p₁, Sum.inl q₁ => A.wordMatrix w p₁ q₁
      | Sum.inr p₂, Sum.inr q₂ => B.wordMatrix w p₂ q₂
      | _, _ => 0 := by
  induction w with
  | nil =>
    intro p q
    cases p <;> cases q <;> simp [Matrix.one_apply]
  | cons a w ih =>
    intro p q
    simp only [wordMatrix_cons, Matrix.mul_apply, Fintype.sum_sum_type, ih]
    cases p <;> cases q <;> simp [WeightedAutomaton.sum]

theorem eval_sum {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Semiring S] (A : WeightedAutomaton Q₁ α S) (B : WeightedAutomaton Q₂ α S) (w : List α) :
    (A.sum B).eval w = A.eval w + B.eval w := by
  simp only [eval, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, wordMatrix_sum]
  simp [WeightedAutomaton.sum]

end Semiring

end WeightedAutomaton

/-! ### Recognizability Predicates -/

section Recognizability

variable {α : Type*}

/-- A function `f : α* → ℕ ∪ {∞}` is recognisable over `ℕ_{+,×}`. -/
def IsRecognisableNatInf (f : List α → ENat) : Prop :=
  ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α ENat), ∀ w, f w = A.eval w

theorem isRecognisableNatInf_iff (f : List α → ENat) :
    IsRecognisableNatInf f ↔
      ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α ENat), ∀ w, f w = A.eval w := by rfl

/-- A function `f : α* → ℕ ∪ {∞}` is finite-min recognisable if it is the pointwise minimum of
finitely many (at least one) recognisable functions over `ℕ_{+,×}`. -/
def IsFiniteMinRecognisable (f : List α → ENat) : Prop :=
  ∃ (m : ℕ), 0 < m ∧ ∃ fs : Fin m → List α → ENat,
    (∀ j, IsRecognisableNatInf (fs j)) ∧ ∀ w, f w = ⨅ j, fs j w

theorem isFiniteMinRecognisable_iff (f : List α → ENat) :
    IsFiniteMinRecognisable f ↔
      ∃ (m : ℕ), 0 < m ∧ ∃ fs : Fin m → List α → ENat,
        (∀ j, IsRecognisableNatInf (fs j)) ∧ ∀ w, f w = ⨅ j, fs j w := by rfl

/-- A function `f : α* → ℕ ∪ {+∞}` is recognisable over the min-plus semiring `ℕ_{min,+}`. -/
def IsRecognisableMinPlus (f : List α → ENat) : Prop :=
  ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α (MinTropical ENat)),
    ∀ w, f w = (A.eval w).untrop

theorem isRecognisableMinPlus_iff (f : List α → ENat) :
    IsRecognisableMinPlus f ↔
      ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α (MinTropical ENat)),
        ∀ w, f w = (A.eval w).untrop := by rfl

/-- A function `f : α* → ℕ ∪ {+∞}` is unambiguously recognisable over `ℕ_{min,+}`. -/
def IsUnambiguousMinPlus (f : List α → ENat) : Prop :=
  ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α (MinTropical ENat)),
    A.IsUnambiguous ∧ ∀ w, f w = (A.eval w).untrop

theorem isUnambiguousMinPlus_iff (f : List α → ENat) :
    IsUnambiguousMinPlus f ↔
      ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α (MinTropical ENat)),
        A.IsUnambiguous ∧ ∀ w, f w = (A.eval w).untrop := by rfl

/-- A function `f : α* → ℕ ∪ {+∞}` is finitely-ambiguously recognisable over `ℕ_{min,+}`. -/
def IsFinitelyAmbiguousMinPlus (f : List α → ENat) : Prop :=
  ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α (MinTropical ENat)),
    A.IsFinitelyAmbiguous ∧ ∀ w, f w = (A.eval w).untrop

theorem isFinitelyAmbiguousMinPlus_iff (f : List α → ENat) :
    IsFinitelyAmbiguousMinPlus f ↔
      ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α (MinTropical ENat)),
        A.IsFinitelyAmbiguous ∧ ∀ w, f w = (A.eval w).untrop := by rfl

/-- A function `f : α* → ℕ ∪ {+∞}` is polynomially-ambiguously recognisable over `ℕ_{min,+}`. -/
def IsPolynomiallyAmbiguousMinPlus (f : List α → ENat) : Prop :=
  ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α (MinTropical ENat)),
    A.IsPolynomiallyAmbiguous ∧ ∀ w, f w = (A.eval w).untrop

theorem isPolynomiallyAmbiguousMinPlus_iff (f : List α → ENat) :
    IsPolynomiallyAmbiguousMinPlus f ↔
      ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α (MinTropical ENat)),
        A.IsPolynomiallyAmbiguous ∧ ∀ w, f w = (A.eval w).untrop := by rfl

/-- A function `f : α* → ℕ ∪ {-∞}` is recognisable over the max-plus semiring `ℕ_{max,+}`. -/
def IsRecognisableMaxPlus (f : List α → WithBot ℕ) : Prop :=
  ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α MaxPlusNat),
    ∀ w, f w = (A.eval w).untrop

theorem isRecognisableMaxPlus_iff (f : List α → WithBot ℕ) :
    IsRecognisableMaxPlus f ↔
      ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α MaxPlusNat),
        ∀ w, f w = (A.eval w).untrop := by rfl

/-- A function `f : α* → ℕ ∪ {-∞}` is unambiguously recognisable over `ℕ_{max,+}`. -/
def IsUnambiguousMaxPlus (f : List α → WithBot ℕ) : Prop :=
  ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α MaxPlusNat),
    A.IsUnambiguous ∧ ∀ w, f w = (A.eval w).untrop

theorem isUnambiguousMaxPlus_iff (f : List α → WithBot ℕ) :
    IsUnambiguousMaxPlus f ↔
      ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α MaxPlusNat),
        A.IsUnambiguous ∧ ∀ w, f w = (A.eval w).untrop := by rfl

/-- A function `f : α* → ℕ ∪ {-∞}` is finitely-ambiguously recognisable over `ℕ_{max,+}`. -/
def IsFinitelyAmbiguousMaxPlus (f : List α → WithBot ℕ) : Prop :=
  ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α MaxPlusNat),
    A.IsFinitelyAmbiguous ∧ ∀ w, f w = (A.eval w).untrop

theorem isFinitelyAmbiguousMaxPlus_iff (f : List α → WithBot ℕ) :
    IsFinitelyAmbiguousMaxPlus f ↔
      ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α MaxPlusNat),
        A.IsFinitelyAmbiguous ∧ ∀ w, f w = (A.eval w).untrop := by rfl

/-- A function `f : α* → ℕ ∪ {-∞}` is polynomially-ambiguously recognisable over `ℕ_{max,+}`. -/
def IsPolynomiallyAmbiguousMaxPlus (f : List α → WithBot ℕ) : Prop :=
  ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α MaxPlusNat),
    A.IsPolynomiallyAmbiguous ∧ ∀ w, f w = (A.eval w).untrop

theorem isPolynomiallyAmbiguousMaxPlus_iff (f : List α → WithBot ℕ) :
    IsPolynomiallyAmbiguousMaxPlus f ↔
      ∃ (n : ℕ) (A : WeightedAutomaton (Fin n) α MaxPlusNat),
        A.IsPolynomiallyAmbiguous ∧ ∀ w, f w = (A.eval w).untrop := by rfl

theorem isRecognisableNatInf_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : List α → ENat} (A : WeightedAutomaton Q α ENat) (h : ∀ w, f w = A.eval w) :
    IsRecognisableNatInf f := by
  let e := Fintype.equivFin Q
  exact ⟨Fintype.card Q, A.reindex e, fun w ↦ by rw [h, WeightedAutomaton.eval_reindex]⟩

theorem isUnambiguousMinPlus_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : List α → ENat} (A : WeightedAutomaton Q α (MinTropical ENat))
    (hU : A.IsUnambiguous) (h : ∀ w, f w = (A.eval w).untrop) :
    IsUnambiguousMinPlus f := by
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, A.reindex e, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [WeightedAutomaton.card_acceptingRuns_reindex]; exact hU w
  · rw [WeightedAutomaton.eval_reindex, h]

theorem isFinitelyAmbiguousMinPlus_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : List α → ENat} (A : WeightedAutomaton Q α (MinTropical ENat))
    (hFA : A.IsFinitelyAmbiguous) (h : ∀ w, f w = (A.eval w).untrop) :
    IsFinitelyAmbiguousMinPlus f := by
  let e := Fintype.equivFin Q
  obtain ⟨N, hN⟩ := hFA
  refine ⟨Fintype.card Q, A.reindex e, ⟨N, fun w ↦ ?_⟩, fun w ↦ ?_⟩
  · rw [WeightedAutomaton.card_acceptingRuns_reindex]; exact hN w
  · rw [WeightedAutomaton.eval_reindex, h]

theorem isPolynomiallyAmbiguousMinPlus_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : List α → ENat} (A : WeightedAutomaton Q α (MinTropical ENat))
    (hPA : A.IsPolynomiallyAmbiguous) (h : ∀ w, f w = (A.eval w).untrop) :
    IsPolynomiallyAmbiguousMinPlus f := by
  let e := Fintype.equivFin Q
  obtain ⟨P, hP⟩ := hPA
  refine ⟨Fintype.card Q, A.reindex e, ⟨P, fun w ↦ ?_⟩, fun w ↦ ?_⟩
  · rw [WeightedAutomaton.card_acceptingRuns_reindex]; exact hP w
  · rw [WeightedAutomaton.eval_reindex, h]

theorem isRecognisableMinPlus_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : List α → ENat} (A : WeightedAutomaton Q α (MinTropical ENat))
    (h : ∀ w, f w = (A.eval w).untrop) :
    IsRecognisableMinPlus f := by
  let e := Fintype.equivFin Q
  exact ⟨Fintype.card Q, A.reindex e, fun w ↦ by rw [WeightedAutomaton.eval_reindex, h]⟩

theorem isUnambiguousMaxPlus_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : List α → WithBot ℕ} (A : WeightedAutomaton Q α MaxPlusNat)
    (hU : A.IsUnambiguous) (h : ∀ w, f w = (A.eval w).untrop) :
    IsUnambiguousMaxPlus f := by
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, A.reindex e, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [WeightedAutomaton.card_acceptingRuns_reindex]; exact hU w
  · rw [WeightedAutomaton.eval_reindex, h]

theorem isFinitelyAmbiguousMaxPlus_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : List α → WithBot ℕ} (A : WeightedAutomaton Q α MaxPlusNat)
    (hFA : A.IsFinitelyAmbiguous) (h : ∀ w, f w = (A.eval w).untrop) :
    IsFinitelyAmbiguousMaxPlus f := by
  let e := Fintype.equivFin Q
  obtain ⟨N, hN⟩ := hFA
  refine ⟨Fintype.card Q, A.reindex e, ⟨N, fun w ↦ ?_⟩, fun w ↦ ?_⟩
  · rw [WeightedAutomaton.card_acceptingRuns_reindex]; exact hN w
  · rw [WeightedAutomaton.eval_reindex, h]

theorem isPolynomiallyAmbiguousMaxPlus_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : List α → WithBot ℕ} (A : WeightedAutomaton Q α MaxPlusNat)
    (hPA : A.IsPolynomiallyAmbiguous) (h : ∀ w, f w = (A.eval w).untrop) :
    IsPolynomiallyAmbiguousMaxPlus f := by
  let e := Fintype.equivFin Q
  obtain ⟨P, hP⟩ := hPA
  refine ⟨Fintype.card Q, A.reindex e, ⟨P, fun w ↦ ?_⟩, fun w ↦ ?_⟩
  · rw [WeightedAutomaton.card_acceptingRuns_reindex]; exact hP w
  · rw [WeightedAutomaton.eval_reindex, h]

theorem isRecognisableMaxPlus_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : List α → WithBot ℕ} (A : WeightedAutomaton Q α MaxPlusNat)
    (h : ∀ w, f w = (A.eval w).untrop) :
    IsRecognisableMaxPlus f := by
  let e := Fintype.equivFin Q
  exact ⟨Fintype.card Q, A.reindex e, fun w ↦ by rw [WeightedAutomaton.eval_reindex, h]⟩

theorem IsUnambiguousMinPlus.isFinitelyAmbiguousMinPlus {f : List α → ENat}
    (h : IsUnambiguousMinPlus f) : IsFinitelyAmbiguousMinPlus f := by
  obtain ⟨n, A, hU, hf⟩ := h
  exact ⟨n, A, hU.isFinitelyAmbiguous, hf⟩

theorem IsFinitelyAmbiguousMinPlus.isPolynomiallyAmbiguousMinPlus {f : List α → ENat}
    (h : IsFinitelyAmbiguousMinPlus f) : IsPolynomiallyAmbiguousMinPlus f := by
  obtain ⟨n, A, hFA, hf⟩ := h
  exact ⟨n, A, hFA.isPolynomiallyAmbiguous, hf⟩

theorem IsPolynomiallyAmbiguousMinPlus.isRecognisableMinPlus {f : List α → ENat}
    (h : IsPolynomiallyAmbiguousMinPlus f) : IsRecognisableMinPlus f := by
  obtain ⟨n, A, _, hf⟩ := h
  exact ⟨n, A, hf⟩

theorem IsUnambiguousMaxPlus.isFinitelyAmbiguousMaxPlus {f : List α → WithBot ℕ}
    (h : IsUnambiguousMaxPlus f) : IsFinitelyAmbiguousMaxPlus f := by
  obtain ⟨n, A, hU, hf⟩ := h
  exact ⟨n, A, hU.isFinitelyAmbiguous, hf⟩

theorem IsFinitelyAmbiguousMaxPlus.isPolynomiallyAmbiguousMaxPlus {f : List α → WithBot ℕ}
    (h : IsFinitelyAmbiguousMaxPlus f) : IsPolynomiallyAmbiguousMaxPlus f := by
  obtain ⟨n, A, hFA, hf⟩ := h
  exact ⟨n, A, hFA.isPolynomiallyAmbiguous, hf⟩

theorem IsPolynomiallyAmbiguousMaxPlus.isRecognisableMaxPlus {f : List α → WithBot ℕ}
    (h : IsPolynomiallyAmbiguousMaxPlus f) : IsRecognisableMaxPlus f := by
  obtain ⟨n, A, _, hf⟩ := h
  exact ⟨n, A, hf⟩

end Recognizability

/-! ### Word Powers, Pumping Representations, Refinements, Partitions, and Linear Slope -/

section Pumping

variable {α : Type*}

/-- The `i`-fold repetition `v^i` of a word `v`. -/
def wordPow (v : List α) (i : ℕ) : List α :=
  (List.replicate i v).flatten

@[simp]
theorem wordPow_zero (v : List α) : wordPow v 0 = [] := by rfl

@[simp]
theorem wordPow_one (v : List α) : wordPow v 1 = v := by
  simp [wordPow]

theorem wordPow_succ (v : List α) (i : ℕ) : wordPow v (i + 1) = v ++ wordPow v i := by
  simp [wordPow, List.replicate_succ]

theorem wordPow_add (v : List α) (i j : ℕ) :
    wordPow v (i + j) = wordPow v i ++ wordPow v j := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, wordPow_succ, ih]

@[simp]
theorem length_wordPow (v : List α) (i : ℕ) : (wordPow v i).length = i * v.length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [wordPow_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem wordMatrix_wordPow {Q S : Type*} [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) (v : List α) (i : ℕ) :
    A.wordMatrix (wordPow v i) = A.wordMatrix v ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [wordPow_succ, WeightedAutomaton.wordMatrix_append, ih, pow_succ']

/-- Single-factor refinement of `u · v̲ · w` into `u' · v̲' · w'` (Section 3). -/
def IsRefinement (u v w u' v' w' : List α) : Prop :=
  v' ≠ [] ∧ ∃ p s : List α, u ++ p = u' ∧ s ++ w = w' ∧ p ++ v' ++ s = v

theorem isRefinement_iff (u v w u' v' w' : List α) :
    IsRefinement u v w u' v' w' ↔
      v' ≠ [] ∧ ∃ p s : List α, u ++ p = u' ∧ s ++ w = w' ∧ p ++ v' ++ s = v := by rfl

theorem IsRefinement.concat_eq {u v w u' v' w' : List α} (h : IsRefinement u v w u' v' w') :
    u' ++ v' ++ w' = u ++ v ++ w := by
  obtain ⟨_, p, s, rfl, rfl, rfl⟩ := h
  simp [List.append_assoc]

/-- An `n`-pumping representation `u₀ · v̲₁ · u₁ · ⋯ · v̲ₙ · uₙ` of a word (Section 4). -/
@[ext]
structure PumpingRep (α : Type*) (n : ℕ) where
  /-- Interleaved non-pumped factors `u₀, …, uₙ`. -/
  u : Fin (n + 1) → List α
  /-- Non-empty pumping factors `v₁, …, vₙ`. -/
  v : Fin n → List α
  /-- Each pumping factor is non-empty. -/
  v_ne_nil : ∀ k : Fin n, v k ≠ []

namespace PumpingRep

/-- Assemble `u₀ ++ w₁ ++ u₁ ++ ⋯ ++ wₙ ++ uₙ` from `u : Fin (n+1) → List α` and
`w : Fin n → List α`. -/
def assemble {n : ℕ} (u : Fin (n + 1) → List α) (w : Fin n → List α) : List α :=
  u 0 ++ ((List.finRange n).map fun k ↦ w k ++ u k.succ).flatten

/-- The underlying word `u₀ · v₁ · u₁ · ⋯ · vₙ · uₙ`. -/
def word {n : ℕ} (r : PumpingRep α n) : List α :=
  assemble r.u r.v

/-- The word `w(S, i)` obtained by pumping each factor `v_k` with `k ∈ S` to `v_k^i`. -/
def pumpWord {n : ℕ} (r : PumpingRep α n) (S : Finset (Fin n)) (i : ℕ) : List α :=
  assemble r.u (fun k ↦ if k ∈ S then wordPow (r.v k) i else r.v k)

/-- General pumping word with an arbitrary exponent `exp k` for each factor `k`. -/
def pumpWordMulti {n : ℕ} (r : PumpingRep α n) (exp : Fin n → ℕ) : List α :=
  assemble r.u (fun k ↦ wordPow (r.v k) (exp k))

theorem word_eq_assemble {n : ℕ} (r : PumpingRep α n) :
    r.word = assemble r.u r.v := by rfl

theorem pumpWord_eq_assemble {n : ℕ} (r : PumpingRep α n) (S : Finset (Fin n)) (i : ℕ) :
    r.pumpWord S i = assemble r.u (fun k ↦ if k ∈ S then wordPow (r.v k) i else r.v k) := by rfl

@[simp]
theorem assemble_zero (u : Fin 1 → List α) (w : Fin 0 → List α) :
    assemble u w = u 0 := by
  simp [assemble]

theorem assemble_succ {n : ℕ} (u : Fin (n + 2) → List α) (w : Fin (n + 1) → List α) :
    assemble u w =
      assemble (fun k : Fin (n + 1) ↦ u k.castSucc) (fun k : Fin n ↦ w k.castSucc) ++
        w (Fin.last n) ++ u (Fin.last (n + 1)) := by
  simp only [assemble, List.finRange_succ_last, List.map_append, List.map_singleton,
    List.flatten_append, List.flatten_singleton, List.map_map, List.append_assoc]
  rfl

theorem length_assemble {n : ℕ} (u : Fin (n + 1) → List α) (w : Fin n → List α) :
    (assemble u w).length =
      ∑ k : Fin (n + 1), (u k).length + ∑ k : Fin n, (w k).length := by
  simp only [assemble, List.length_append, List.length_flatten, List.map_map, Function.comp_def]
  rw [← Fin.sum_univ_def, Finset.sum_add_distrib, Fin.sum_univ_succ]
  omega

theorem pumpWord_eq_pumpWordMulti {n : ℕ} (r : PumpingRep α n) (S : Finset (Fin n)) (i : ℕ) :
    r.pumpWord S i = r.pumpWordMulti (fun k ↦ if k ∈ S then i else 1) := by
  simp only [pumpWord, pumpWordMulti, assemble]
  congr 3
  funext k
  split_ifs <;> simp

theorem pumpWord_one {n : ℕ} (r : PumpingRep α n) (S : Finset (Fin n)) :
    r.pumpWord S 1 = r.word := by
  simp only [pumpWord, word, assemble]
  congr 3
  funext k
  split_ifs <;> simp

theorem pumpWord_empty {n : ℕ} (r : PumpingRep α n) (i : ℕ) :
    r.pumpWord ∅ i = r.word := by
  simp [pumpWord, word]

/-- Word matrix of `assemble u w` equals the interleaved matrix product. -/
theorem wordMatrix_assemble {Q S : Type*} [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) {n : ℕ}
    (u : Fin (n + 1) → List α) (w : Fin n → List α) :
    A.wordMatrix (assemble u w) =
      A.wordMatrix (u 0) *
        ((List.finRange n).map fun k ↦ A.wordMatrix (w k) * A.wordMatrix (u k.succ)).prod := by
  have hflat : ∀ (L : List (List α)),
      A.wordMatrix L.flatten = (L.map A.wordMatrix).prod := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih]
  simp only [assemble, WeightedAutomaton.wordMatrix_append, hflat, List.map_map]
  congr 2
  ext k
  simp [Function.comp_def]

theorem wordMatrix_word {Q S : Type*} [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) {n : ℕ} (r : PumpingRep α n) :
    A.wordMatrix r.word =
      A.wordMatrix (r.u 0) *
        ((List.finRange n).map fun k ↦ A.wordMatrix (r.v k) * A.wordMatrix (r.u k.succ)).prod :=
  wordMatrix_assemble A r.u r.v

theorem wordMatrix_pumpWordMulti {Q S : Type*} [Fintype Q] [DecidableEq Q] [Semiring S]
    (A : WeightedAutomaton Q α S) {n : ℕ} (r : PumpingRep α n) (exp : Fin n → ℕ) :
    A.wordMatrix (r.pumpWordMulti exp) =
      A.wordMatrix (r.u 0) *
        ((List.finRange n).map
          fun k ↦ A.wordMatrix (r.v k) ^ exp k * A.wordMatrix (r.u k.succ)).prod := by
  rw [pumpWordMulti, wordMatrix_assemble]
  congr 2
  refine List.map_congr_left fun k _ ↦ ?_
  rw [wordMatrix_wordPow]

end PumpingRep

/-- A refinement of an `n`-pumping representation `r` (Section 4). -/
@[ext]
structure PumpingRefinement {n : ℕ} (r : PumpingRep α n) where
  /-- Left prefix `x_k` of `v_k`. -/
  x : Fin n → List α
  /-- Non-empty refined factor `y_k` of `v_k`. -/
  y : Fin n → List α
  /-- Right suffix `z_k` of `v_k`. -/
  z : Fin n → List α
  /-- Each refined factor `y_k` is non-empty. -/
  y_ne_nil : ∀ k : Fin n, y k ≠ []
  /-- Factorisation `x_k ++ y_k ++ z_k = v_k`. -/
  factor_eq : ∀ k : Fin n, x k ++ y k ++ z k = r.v k

namespace PumpingRefinement

/-- The refined non-pumped factors `u'_k = z_{k-1} · u_k · x_k` (with empty ends). -/
def u' {n : ℕ} {r : PumpingRep α n} (ref : PumpingRefinement r) (k : Fin (n + 1)) : List α :=
  (if h : 0 < k.1 then ref.z ⟨k.1 - 1, by omega⟩ else []) ++ r.u k ++
    (if h : k.1 < n then ref.x ⟨k.1, h⟩ else [])

/-- View a refinement as an `n`-pumping representation `u'_0 · y̲₁ · ⋯ · y̲ₙ · u'_n`. -/
def toPumpingRep {n : ℕ} {r : PumpingRep α n} (ref : PumpingRefinement r) : PumpingRep α n where
  u := ref.u'
  v := ref.y
  v_ne_nil := ref.y_ne_nil

@[simp]
theorem toPumpingRep_u {n : ℕ} {r : PumpingRep α n} (ref : PumpingRefinement r) :
    ref.toPumpingRep.u = ref.u' := by rfl

@[simp]
theorem toPumpingRep_v {n : ℕ} {r : PumpingRep α n} (ref : PumpingRefinement r) :
    ref.toPumpingRep.v = ref.y := by rfl

/-- The pumped word `w(S, i)` formed from the refinement `ref`. -/
def pumpWord {n : ℕ} {r : PumpingRep α n} (ref : PumpingRefinement r)
    (S : Finset (Fin n)) (i : ℕ) : List α :=
  ref.toPumpingRep.pumpWord S i

theorem pumpWord_eq {n : ℕ} {r : PumpingRep α n} (ref : PumpingRefinement r)
    (S : Finset (Fin n)) (i : ℕ) :
    ref.pumpWord S i = ref.toPumpingRep.pumpWord S i := by rfl

theorem u'_eq {n : ℕ} {r : PumpingRep α n} (ref : PumpingRefinement r) (k : Fin (n + 1)) :
    ref.u' k =
      (if h : 0 < k.1 then ref.z ⟨k.1 - 1, by omega⟩ else []) ++ r.u k ++
        (if h : k.1 < n then ref.x ⟨k.1, h⟩ else []) := by rfl

private theorem assemble_succ {n : ℕ} (u : Fin (n + 2) → List α) (w : Fin (n + 1) → List α) :
    PumpingRep.assemble u w =
      PumpingRep.assemble (fun k : Fin (n + 1) ↦ u k.castSucc) (fun k : Fin n ↦ w k.castSucc) ++
        w (Fin.last n) ++ u (Fin.last (n + 1)) := by
  simp only [PumpingRep.assemble, List.finRange_succ_last, List.map_append, List.map_singleton,
    List.flatten_append, List.flatten_singleton, List.map_map, List.append_assoc]
  rfl

/-- The refined pumping representation represents the exact same word as `r`. -/
theorem toPumpingRep_word {n : ℕ} {r : PumpingRep α n} (ref : PumpingRefinement r) :
    ref.toPumpingRep.word = r.word := by
  induction n with
  | zero =>
    simp [toPumpingRep, PumpingRep.word, PumpingRep.assemble, u']
  | succ n ih =>
    let r0 : PumpingRep α n :=
      { u := fun k ↦ r.u k.castSucc
        v := fun k ↦ r.v k.castSucc
        v_ne_nil := fun k ↦ r.v_ne_nil k.castSucc }
    let ref0 : PumpingRefinement r0 :=
      { x := fun k ↦ ref.x k.castSucc
        y := fun k ↦ ref.y k.castSucc
        z := fun k ↦ ref.z k.castSucc
        y_ne_nil := fun k ↦ ref.y_ne_nil k.castSucc
        factor_eq := fun k ↦ ref.factor_eq k.castSucc }
    have h0 : ref0.toPumpingRep.word = r0.word := ih ref0
    change PumpingRep.assemble ref.u' ref.y = PumpingRep.assemble r.u r.v
    rw [assemble_succ ref.u' ref.y, assemble_succ r.u r.v]
    have hpref : PumpingRep.assemble (fun k : Fin (n + 1) ↦ ref.u' k.castSucc)
        (fun k : Fin n ↦ ref.y k.castSucc) =
        ref0.toPumpingRep.word ++ ref.x (Fin.last n) := by
      cases n with
      | zero =>
        simp [ref0, r0, toPumpingRep, PumpingRep.word, PumpingRep.assemble, u']
      | succ m =>
        rw [assemble_succ (fun k : Fin (m + 2) ↦ ref.u' k.castSucc)
          (fun k : Fin (m + 1) ↦ ref.y k.castSucc)]
        change _ = PumpingRep.assemble ref0.u' ref0.y ++ ref.x (Fin.last (m + 1))
        rw [assemble_succ ref0.u' ref0.y]
        have heq1 :
            PumpingRep.assemble (fun k : Fin (m + 1) ↦ ref.u' k.castSucc.castSucc)
              (fun k : Fin m ↦ ref.y k.castSucc.castSucc) =
            PumpingRep.assemble (fun k : Fin (m + 1) ↦ ref0.u' k.castSucc)
              (fun k : Fin m ↦ ref0.y k.castSucc) := by
          congr 1
          funext k
          simp only [u', ref0, r0]
          have hlt : k.1 < m + 1 := k.2
          have hlt2 : k.1 < m + 2 := by omega
          simp only [Fin.val_castSucc, hlt, hlt2, ↓reduceDIte]
          congr 2
        have heq2 : ref.u' (Fin.last (m + 1)).castSucc =
            ref0.u' (Fin.last (m + 1)) ++ ref.x (Fin.last (m + 1)) := by
          simp only [u', ref0, r0, Fin.val_castSucc, Fin.val_last]
          have h1 : m + 1 < m + 2 := by omega
          have h2 : ¬ (m + 1 < m + 1) := by omega
          have h3 : 0 < m + 1 := by omega
          simp only [h1, h2, h3, ↓reduceDIte, List.append_nil]
          congr 1
        rw [heq1, heq2]
        simp [ref0, List.append_assoc]
    rw [hpref, h0]
    have hu_last : ref.u' (Fin.last (n + 1)) = ref.z (Fin.last n) ++ r.u (Fin.last (n + 1)) := by
      simp only [u', Fin.val_last]
      have h1 : 0 < n + 1 := by omega
      have h2 : ¬ (n + 1 < n + 1) := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel, List.append_nil]
      rfl
    rw [hu_last]
    have hfac := ref.factor_eq (Fin.last n)
    calc
      r0.word ++ ref.x (Fin.last n) ++ ref.y (Fin.last n) ++
          (ref.z (Fin.last n) ++ r.u (Fin.last (n + 1)))
          = r0.word ++ (ref.x (Fin.last n) ++ ref.y (Fin.last n) ++
              ref.z (Fin.last n)) ++ r.u (Fin.last (n + 1)) := by
            simp [List.append_assoc]
      _ = r0.word ++ r.v (Fin.last n) ++ r.u (Fin.last (n + 1)) := by
            rw [hfac]
      _ = PumpingRep.assemble (fun k : Fin (n + 1) ↦ r.u k.castSucc)
            (fun k : Fin n ↦ r.v k.castSucc) ++ r.v (Fin.last n) ++ r.u (Fin.last (n + 1)) := rfl

end PumpingRefinement

/-- A partition `π = (S₁, …, Sₘ)` of `{0, …, n-1}` into non-empty pairwise disjoint sets. -/
def IsPartition (n m : ℕ) (S : Fin m → Finset (Fin n)) : Prop :=
  (∀ j : Fin m, (S j).Nonempty) ∧
    Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) ∧
    Finset.univ.biUnion S = Finset.univ

theorem isPartition_iff (n m : ℕ) (S : Fin m → Finset (Fin n)) :
    IsPartition n m S ↔
      (∀ j : Fin m, (S j).Nonempty) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) ∧
        Finset.univ.biUnion S = Finset.univ := by rfl

/-- A selection set `T ⊆ {0, …, n-1}` for `S₁, …, Sₘ` meets every `S_j` in exactly one element. -/
def IsSelectionSet {n m : ℕ} (S : Fin m → Finset (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ j : Fin m, (T ∩ S j).card = 1

theorem isSelectionSet_iff {n m : ℕ} (S : Fin m → Finset (Fin n)) (T : Finset (Fin n)) :
    IsSelectionSet S T ↔ ∀ j : Fin m, (T ∩ S j).card = 1 := by rfl

/-- The maximum block size `max_j |S_j|` of a family of subsets `S₁, …, Sₘ`. -/
def maxBlockSize {n m : ℕ} (S : Fin m → Finset (Fin n)) : ℕ :=
  Finset.univ.sup (fun j ↦ (S j).card)

theorem maxBlockSize_eq {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    maxBlockSize S = Finset.univ.sup (fun j ↦ (S j).card) := by rfl

/-- For a function `f : α* → ℕ`, refinement `ref`, and subset `S`, `K` is the asymptotic linear
pumping slope of `S` if `f(w(S, i+1)) = K + f(w(S, i))` for all sufficiently large `i`. -/
def HasLinearSlope {n : ℕ} (f : List α → ℕ) {r : PumpingRep α n}
    (ref : PumpingRefinement r) (S : Finset (Fin n)) (K : ℕ) : Prop :=
  ∃ i₀ : ℕ, ∀ i ≥ i₀, f (ref.pumpWord S (i + 1)) = K + f (ref.pumpWord S i)

theorem hasLinearSlope_iff {n : ℕ} (f : List α → ℕ) {r : PumpingRep α n}
    (ref : PumpingRefinement r) (S : Finset (Fin n)) (K : ℕ) :
    HasLinearSlope f ref S K ↔
      ∃ i₀ : ℕ, ∀ i ≥ i₀, f (ref.pumpWord S (i + 1)) = K + f (ref.pumpWord S i) := by rfl

theorem HasLinearSlope.unique {n : ℕ} {f : List α → ℕ} {r : PumpingRep α n}
    {ref : PumpingRefinement r} {S : Finset (Fin n)} {K₁ K₂ : ℕ}
    (h₁ : HasLinearSlope f ref S K₁) (h₂ : HasLinearSlope f ref S K₂) : K₁ = K₂ := by
  obtain ⟨i₁, hi₁⟩ := h₁
  obtain ⟨i₂, hi₂⟩ := h₂
  have e₁ := hi₁ (max i₁ i₂) (le_max_left _ _)
  have e₂ := hi₂ (max i₁ i₂) (le_max_right _ _)
  omega

/-- A refinement `ref` is linear for `f : α* → ℕ` if every subset `S` has a linear slope
(Section 6). -/
def IsLinearRefinement {n : ℕ} (f : List α → ℕ) {r : PumpingRep α n}
    (ref : PumpingRefinement r) : Prop :=
  ∀ S : Finset (Fin n), ∃ K : ℕ, HasLinearSlope f ref S K

theorem isLinearRefinement_iff {n : ℕ} (f : List α → ℕ) {r : PumpingRep α n}
    (ref : PumpingRefinement r) :
    IsLinearRefinement f ref ↔ ∀ S : Finset (Fin n), ∃ K : ℕ, HasLinearSlope f ref S K := by rfl

/-- The unique asymptotic slope `Δ(S)` of a subset `S` (defined to be `0` if no slope exists). -/
noncomputable def pumpSlope {n : ℕ} (f : List α → ℕ) {r : PumpingRep α n}
    (ref : PumpingRefinement r) (S : Finset (Fin n)) : ℕ := by
  classical
  exact if h : ∃ K : ℕ, HasLinearSlope f ref S K then h.choose else 0

theorem pumpSlope_eq_of_hasLinearSlope {n : ℕ} {f : List α → ℕ} {r : PumpingRep α n}
    {ref : PumpingRefinement r} {S : Finset (Fin n)} {K : ℕ}
    (h : HasLinearSlope f ref S K) : pumpSlope f ref S = K := by
  classical
  have hex : ∃ K', HasLinearSlope f ref S K' := ⟨K, h⟩
  simp only [pumpSlope, hex, ↓reduceDIte]
  exact hex.choose_spec.unique h

theorem hasLinearSlope_pumpSlope {n : ℕ} {f : List α → ℕ} {r : PumpingRep α n}
    {ref : PumpingRefinement r} (hlin : IsLinearRefinement f ref) (S : Finset (Fin n)) :
    HasLinearSlope f ref S (pumpSlope f ref S) := by
  obtain ⟨K, hK⟩ := hlin S
  rwa [pumpSlope_eq_of_hasLinearSlope hK]

/-- A subset `S` is decomposable if `Δ(S) = ∑_{j ∈ S} Δ({j})` (Section 6). -/
def IsDecomposable {n : ℕ} (f : List α → ℕ) {r : PumpingRep α n}
    (ref : PumpingRefinement r) (S : Finset (Fin n)) : Prop :=
  pumpSlope f ref S = ∑ j ∈ S, pumpSlope f ref {j}

theorem isDecomposable_iff {n : ℕ} (f : List α → ℕ) {r : PumpingRep α n}
    (ref : PumpingRefinement r) (S : Finset (Fin n)) :
    IsDecomposable f ref S ↔ pumpSlope f ref S = ∑ j ∈ S, pumpSlope f ref {j} := by rfl

theorem isDecomposable_singleton {n : ℕ} (f : List α → ℕ) {r : PumpingRep α n}
    (ref : PumpingRefinement r) (j : Fin n) : IsDecomposable f ref {j} := by
  simp [IsDecomposable]

end Pumping

end Papers.arxiv_2001_06272
