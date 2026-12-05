module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gidon Ernst, "A Complete Approach to Loop
   Verification with Invariants and Summaries", arXiv:2010.05812,
   https://arxiv.org/abs/2010.05812. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05812.HoareLogic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases

/-!
# Motivating Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes the motivating verification examples from Section 2
(`sec:motivation`, `main.tex:282-653`) of Gidon Ernst, "A Complete Approach to Loop Verification
with Invariants and Summaries" (`arXiv:2010.05812`), serving simultaneously as concrete
intended-domain non-vacuity witnesses for the invariants, summaries, bridge, combined-approach,
and syntactic Hoare logic theorems.

## Main definitions

- `Papers.arxiv_2010_05812.euclidTest`, `Papers.arxiv_2010_05812.euclidBody`:
  relational model of Euclid's subtraction GCD loop (`fig:euclid`, `main.tex:282-467`) with
  explicit runtime errors when `x = 0 ∨ y = 0` (`main.tex:455-461`).
- `Papers.arxiv_2010_05812.euclidCmd`: syntactic `Cmd (Fin 8) ℕ` realization of Euclid's
  algorithm for Section 5's `HoareDeriv` calculus.
- `Papers.arxiv_2010_05812.linSearchTest`, `Papers.arxiv_2010_05812.linSearchBody`:
  linear search (`main.tex:583-594`) exercising regular steps, regular exit, early `break` exit,
  and out-of-bounds `.err`.
- `Papers.arxiv_2010_05812.arrayCopyTest`, `Papers.arxiv_2010_05812.arrayCopyBody`:
  array copy loop (`main.tex:595-613`).

## Main results

- `Papers.arxiv_2010_05812.euclid_correct_via_invariant`,
  `Papers.arxiv_2010_05812.euclid_correct_via_summary`,
  `Papers.arxiv_2010_05812.euclid_correct_via_combined`, and
  `Papers.arxiv_2010_05812.euclid_hoareDeriv`: four verification proofs of Euclid's algorithm
  (via Theorems `thm:inv`, `thm:sm`, the repaired combined approach, and syntactic Rule `SUMMARY`).
- `Papers.arxiv_2010_05812.linSearch_correct_via_invariant`,
  `Papers.arxiv_2010_05812.linSearch_correct_via_summary`, and
  `Papers.arxiv_2010_05812.linSearch_all_outcomes_witness`: verification of linear search
  with non-degenerate witnesses of `.step`, `.exit`, `.brk`, and `.err`.
- `Papers.arxiv_2010_05812.arrayCopy_correct_via_invariant` and
  `Papers.arxiv_2010_05812.arrayCopy_correct_via_summary`: invariant and summary proofs of
  array copy.
-/

public section

namespace Papers.arxiv_2010_05812

section EuclidAlgorithm

/-- Two-element vector `Fin 2 → α` helper for syntactic variable lists. -/
def vec2 {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Three-element vector `Fin 3 → α` helper for syntactic predicate arguments. -/
def vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Four-element vector `Fin 4 → α` helper for syntactic predicate arguments. -/
def vec4 {α : Type*} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- Loop guard `x ≠ y` for Euclid's algorithm (`fig:euclid`, `main.tex:291`). -/
def euclidTest (s : ℕ × ℕ) : Prop := s.1 ≠ s.2

/-- Loop body of Euclid's subtraction GCD algorithm (`fig:euclid`, `main.tex:292-293`), producing
`.err` on non-positive inputs `x = 0 ∨ y = 0` so that the safety invariant `x > 0 ∧ y > 0`
(`main.tex:455-461`) is genuinely required. -/
def euclidBody (s : ℕ × ℕ) (o : Outcome (ℕ × ℕ)) : Prop :=
  if s.1 = 0 ∨ s.2 = 0 then
    o = .err
  else if s.2 < s.1 then
    o = .ok (s.1 - s.2, s.2)
  else
    o = .ok (s.1, s.2 - s.1)

private theorem gcd_sub_left_of_lt {x y : ℕ} (h : y < x) :
    Nat.gcd (x - y) y = Nat.gcd x y := by
  have hle : y ≤ x := Nat.le_of_lt h
  have hEq : x - y + y = x := Nat.sub_add_cancel hle
  calc
    Nat.gcd (x - y) y = Nat.gcd (x - y + y) y := (Nat.gcd_add_self_left y (x - y)).symm
    _ = Nat.gcd x y := by rw [hEq]

private theorem gcd_sub_right_of_lt {x y : ℕ} (h : x < y) :
    Nat.gcd x (y - x) = Nat.gcd x y := by
  rw [Nat.gcd_comm x (y - x), Nat.gcd_comm x y]
  exact gcd_sub_left_of_lt h

/-- Safe invariant `x > 0 ∧ y > 0` for Euclid's algorithm (`main.tex:455-456`). -/
theorem euclid_safeInvariant (x₀ y₀ : ℕ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    IsSafeInvariant euclidTest euclidBody (fun s ↦ s = (x₀, y₀)) (fun s ↦ 0 < s.1 ∧ 0 < s.2) where
  init s hP := by
    subst hP
    exact ⟨hx₀, hy₀⟩
  step s s' hI ht hB := by
    have hnz : ¬ (s.1 = 0 ∨ s.2 = 0) := by omega
    unfold euclidBody at hB
    simp only [hnz, ↓reduceIte] at hB
    split_ifs at hB with hlt
    · cases hB
      exact ⟨by omega, hI.2⟩
    · cases hB
      have hgt : s.1 < s.2 := by unfold euclidTest at ht; omega
      exact ⟨hI.1, by omega⟩
  safe s hI _ hB := by
    have hnz : ¬ (s.1 = 0 ∨ s.2 = 0) := by omega
    unfold euclidBody at hB
    simp only [hnz, ↓reduceIte] at hB
    split_ifs at hB

/-- Correct loop invariant `x > 0 ∧ y > 0 ∧ gcd(x, y) = gcd(x₀, y₀)` for Euclid's algorithm
(`main.tex:422, 456`). -/
theorem euclid_correctInvariant (x₀ y₀ : ℕ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    IsCorrectInvariant euclidTest euclidBody
      (fun s ↦ s = (x₀, y₀))
      (fun s ↦ s.1 = Nat.gcd x₀ y₀)
      (fun s ↦ 0 < s.1 ∧ 0 < s.2 ∧ Nat.gcd s.1 s.2 = Nat.gcd x₀ y₀) where
  init s hP := by
    subst hP
    exact ⟨hx₀, hy₀, rfl⟩
  step s s' hI ht hB := by
    have hnz : ¬ (s.1 = 0 ∨ s.2 = 0) := by omega
    unfold euclidBody at hB
    simp only [hnz, ↓reduceIte] at hB
    split_ifs at hB with hlt
    · cases hB
      exact ⟨by omega, hI.2.1, (gcd_sub_left_of_lt hlt).trans hI.2.2⟩
    · cases hB
      have hgt : s.1 < s.2 := by unfold euclidTest at ht; omega
      exact ⟨hI.1, by omega, (gcd_sub_right_of_lt hgt).trans hI.2.2⟩
  safe s hI _ hB := by
    have hnz : ¬ (s.1 = 0 ∨ s.2 = 0) := by omega
    unfold euclidBody at hB
    simp only [hnz, ↓reduceIte] at hB
    split_ifs at hB
  brk_post s _ hI _ hB := by
    have hnz : ¬ (s.1 = 0 ∨ s.2 = 0) := by omega
    unfold euclidBody at hB
    simp only [hnz, ↓reduceIte] at hB
    split_ifs at hB
  exit_post s hI hnt := by
    have heq : s.1 = s.2 := by
      unfold euclidTest at hnt
      exact Classical.not_not.mp hnt
    calc
      s.1 = Nat.gcd s.1 s.1 := (Nat.gcd_self s.1).symm
      _ = Nat.gcd s.1 s.2 := by rw [← heq]
      _ = Nat.gcd x₀ y₀ := hI.2.2

/-- Correctness of Euclid's algorithm proved via invariants (Theorem `thm:inv`). -/
theorem euclid_correct_via_invariant (x₀ y₀ : ℕ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    HoareValid (fun s ↦ s = (x₀, y₀)) (LoopSem euclidTest euclidBody)
      (fun s ↦ s.1 = Nat.gcd x₀ y₀) :=
  soundness_invariants (euclid_correctInvariant x₀ y₀ hx₀ hy₀)

/-- Combined verification conditions for Euclid's algorithm with safe invariant `x > 0 ∧ y > 0`
and the direct summary `x_n = gcd(x, y)` (`main.tex:431, 456`). -/
theorem euclid_combinedVC (x₀ y₀ : ℕ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    IsCombinedVC euclidTest euclidBody
      (fun s ↦ s = (x₀, y₀))
      (fun s ↦ s.1 = Nat.gcd x₀ y₀)
      (fun s ↦ 0 < s.1 ∧ 0 < s.2)
      (fun s s_n ↦ s_n.1 = Nat.gcd s.1 s.2) where
  toIsSafeInvariant := euclid_safeInvariant x₀ y₀ hx₀ hy₀
  exit s_n _ hnt := by
    have heq : s_n.1 = s_n.2 := by
      unfold euclidTest at hnt
      exact Classical.not_not.mp hnt
    rw [← heq, Nat.gcd_self]
  brk s _ hI _ hB := by
    have hnz : ¬ (s.1 = 0 ∨ s.2 = 0) := by omega
    unfold euclidBody at hB
    simp only [hnz, ↓reduceIte] at hB
    split_ifs at hB
  step_sum s s' s_n hI ht hB hRs' := by
    have hnz : ¬ (s.1 = 0 ∨ s.2 = 0) := by omega
    unfold euclidBody at hB
    simp only [hnz, ↓reduceIte] at hB
    split_ifs at hB with hlt
    · cases hB
      exact hRs'.trans (gcd_sub_left_of_lt hlt)
    · cases hB
      have hgt : s.1 < s.2 := by unfold euclidTest at ht; omega
      exact hRs'.trans (gcd_sub_right_of_lt hgt)
  post s₀ s_n hP hR := by
    subst hP
    exact hR

/-- Correctness of Euclid's algorithm via the repaired combined approach. -/
theorem euclid_correct_via_combined (x₀ y₀ : ℕ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    HoareValid (fun s ↦ s = (x₀, y₀)) (LoopSem euclidTest euclidBody)
      (fun s ↦ s.1 = Nat.gcd x₀ y₀) :=
  soundness_combined_approach (euclid_combinedVC x₀ y₀ hx₀ hy₀)

/-- Correctness of Euclid's algorithm via Theorem `thm:sm` using the qualified summary
`x > 0 ∧ y > 0 → x_n = gcd(x, y)`. -/
theorem euclid_correct_via_summary (x₀ y₀ : ℕ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    HoareValid (fun s ↦ s = (x₀, y₀)) (LoopSem euclidTest euclidBody)
      (fun s ↦ s.1 = Nat.gcd x₀ y₀) := by
  have h := coincidence_combined_approach.mp (euclid_combinedVC x₀ y₀ hx₀ hy₀)
  exact soundness_summaries h.1 h.2

/-- Non-vacuity witness showing that lifting Euclid's summary via Proposition `prop:lift`
produces a valid correct invariant inhabited by `(12, 8)` with an execution to `(4, 4)`. -/
theorem euclid_lifted_invariant_witness :
    let P : ℕ × ℕ → Prop := fun s ↦ s = (12, 8)
    let Q : ℕ × ℕ → Prop := fun s ↦ s.1 = Nat.gcd 12 8
    let J : ℕ × ℕ → Prop := fun s ↦ 0 < s.1 ∧ 0 < s.2
    let R : ℕ × ℕ → ℕ × ℕ → Prop := qualifiedSummary J (fun s s_n ↦ s_n.1 = Nat.gcd s.1 s.2)
    IsCorrectInvariant euclidTest euclidBody P Q (liftInvariant P J R) ∧
      liftInvariant P J R (12, 8) ∧
      LoopSem euclidTest euclidBody (12, 8) (.ok (4, 4)) := by
  intro P Q J R
  have h := coincidence_combined_approach.mp (euclid_combinedVC 12 8 (by decide) (by decide))
  have hlift := lift_summary_to_invariant h.1 h.2
  refine ⟨hlift, hlift.init (12, 8) rfl, ?_⟩
  have hstep1 : euclidBody (12, 8) (.ok (4, 8)) := by
    unfold euclidBody
    simp only [show ¬ ((12 : ℕ) = 0 ∨ 8 = 0) by decide, show (8 : ℕ) < 12 by decide, ↓reduceIte]
  have hstep2 : euclidBody (4, 8) (.ok (4, 4)) := by
    unfold euclidBody
    simp only [show ¬ ((4 : ℕ) = 0 ∨ 8 = 0) by decide, show ¬ ((8 : ℕ) < 4) by decide, ↓reduceIte]
  exact LoopSem.step (by unfold euclidTest; decide) hstep1
    (LoopSem.step (by unfold euclidTest; decide) hstep2
      (LoopSem.exit (by unfold euclidTest; decide)))

/-- Syntactic Euclid loop on `Fin 8` variables: `0 = x`, `1 = y`, with fresh logical vectors
`xs₀ = vec2 2 3`, `xs_n = vec2 4 5`, `xs_i = vec2 6 7`. -/
def euclidCmd : Cmd (Fin 8) ℕ :=
  let t : StateForm (Fin 8) ℕ := Form.not (Form.eq 0 1)
  let gt : StateForm (Fin 8) ℕ := Form.pred (fun v ↦ v 1 < v 0) (vec2 0 1)
  let body : Cmd (Fin 8) ℕ :=
    Cmd.ite gt
      (Cmd.assign 0 (fun v ↦ v 0 - v 1) (vec2 0 1))
      (Cmd.assign 1 (fun v ↦ v 1 - v 0) (vec2 0 1))
  Cmd.whileLoop t body

/-- Full syntactic `HoareDeriv` derivation of Euclid's algorithm using Rules `SUMMARY`, `SPEC`,
`auxVar`, and `frame` (`main.tex:1173-1267`), witnessing non-vacuity of the Section 5 calculus. -/
theorem euclid_hoareDeriv :
    let xs : Fin 2 → Fin 8 := vec2 0 1
    let xs₀ : Fin 2 → Fin 8 := vec2 2 3
    let P : StateForm (Fin 8) ℕ := Form.pred (fun v ↦ 0 < v 0 ∧ 0 < v 1) (vec2 0 1)
    let Q : RelForm (Fin 8) ℕ :=
      Form.pred (fun v ↦ v 0 = Nat.gcd (v 1) (v 2))
        (vec3 (VarRef.cur 0) (VarRef.old 0) (VarRef.old 1))
    HoareDeriv (P.and (vecEq xs xs₀)) euclidCmd (substOld xs xs₀ Q) := by
  intro xs xs₀ P Q
  let xs_n : Fin 2 → Fin 8 := vec2 4 5
  let xs_i : Fin 2 → Fin 8 := vec2 6 7
  let t : StateForm (Fin 8) ℕ := Form.not (Form.eq 0 1)
  let gt : StateForm (Fin 8) ℕ := Form.pred (fun v ↦ v 1 < v 0) (vec2 0 1)
  let B : Cmd (Fin 8) ℕ :=
    Cmd.ite gt
      (Cmd.assign 0 (fun v ↦ v 0 - v 1) (vec2 0 1))
      (Cmd.assign 1 (fun v ↦ v 1 - v 0) (vec2 0 1))
  have hxs : Function.Injective xs := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [xs, vec2] at h ⊢
  have hxs_n : Function.Injective xs_n := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [xs_n, vec2] at h ⊢
  have hxs_i : Function.Injective xs_i := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [xs_i, vec2] at h ⊢
  have hmod : B.modVars ⊆ Set.range xs := by
    intro v hv
    simp only [B, Cmd.modVars_ite, Cmd.modVars_assign, Set.mem_union, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hdisj₀ : Disjoint (Set.range xs) (Set.range xs₀) := by
    rw [Set.disjoint_left]
    rintro v ⟨a, rfl⟩ ⟨b, hb⟩
    fin_cases a <;> fin_cases b <;> simp [xs, xs₀, vec2] at hb
  have hQused : Q.usedVars ⊆ {0, 1} := by
    rw [RelForm.usedVars_eq]
    rintro v ⟨r, hr, rfl⟩
    rw [Form.fv_pred] at hr
    rcases hr with ⟨a, rfl⟩
    fin_cases a <;> simp [vec3]
  have hPfv : P.fv ⊆ {0, 1} := by
    rw [Form.fv_pred]
    rintro v ⟨a, rfl⟩
    fin_cases a <;> simp [vec2]
  have hBused : B.usedVars ⊆ {0, 1} := by
    intro v hv
    simp only [B, gt, Cmd.usedVars_ite, Cmd.usedVars_assign, Form.fv_pred, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_range] at hv
    rcases hv with ((⟨a, rfl⟩ | (rfl | ⟨a, rfl⟩)) | (rfl | ⟨a, rfl⟩))
    · fin_cases a <;> simp [vec2]
    · exact Or.inl rfl
    · fin_cases a <;> simp [vec2]
    · exact Or.inr rfl
    · fin_cases a <;> simp [vec2]
  have h01_n : Disjoint ({(0 : Fin 8), 1} : Set (Fin 8)) (Set.range xs_n) := by
    rw [Set.disjoint_left]
    rintro v (rfl | rfl) ⟨b, hb⟩ <;> fin_cases b <;> simp [xs_n, vec2] at hb
  have h01_i : Disjoint ({(0 : Fin 8), 1} : Set (Fin 8)) (Set.range xs_i) := by
    rw [Set.disjoint_left]
    rintro v (rfl | rfl) ⟨b, hb⟩ <;> fin_cases b <;> simp [xs_i, vec2] at hb
  have hxs01 : Set.range xs ⊆ {0, 1} := by
    rintro v ⟨a, rfl⟩
    fin_cases a <;> simp [xs, vec2]
  have htfv : t.fv ⊆ {0, 1} := by
    simp only [t, Form.fv_not, Form.fv_eq]
    exact Set.Subset.refl _
  have hdisj_n : Disjoint (Set.range xs ∪ P.fv ∪ t.fv ∪ Q.usedVars) (Set.range xs_n) :=
    h01_n.mono_left (Set.union_subset (Set.union_subset (Set.union_subset hxs01 hPfv) htfv) hQused)
  have hdisj_i :
      Disjoint (Set.range xs ∪ P.fv ∪ t.fv ∪ Q.usedVars ∪ B.usedVars) (Set.range xs_i) :=
    h01_i.mono_left (Set.union_subset
      (Set.union_subset (Set.union_subset (Set.union_subset hxs01 hPfv) htfv) hQused) hBused)
  have hprem1 : HoareDeriv (P.and (vecEq xs xs₀)) (Cmd.spec xs P Q) (substOld xs xs₀ Q) :=
    HoareDeriv.spec xs xs₀ hxs hdisj₀ P Q
  have hdisj_xsn : Disjoint (Set.range xs) (Set.range xs_n) := h01_n.mono_left hxs01
  have hprem2 : HoareDeriv ((P.and t.not).and (vecEq xs xs_n)) Cmd.skip (substOld xs xs_n Q) := by
    refine hoareDeriv_summary_prem2 xs xs_n hxs hdisj_xsn fun s _ hnt ↦ ?_
    rw [Form.eval_not, Form.eval_eq] at hnt
    have heq : s 0 = s 1 := Classical.not_not.mp hnt
    rw [RelForm.evalRel_iff, Form.eval_pred]
    simp only [vec3, VarRef.evalState_cur, VarRef.evalState_old, ← heq, Nat.gcd_self]
  let M : StateForm (Fin 8) ℕ :=
    Form.pred (fun v ↦ 0 < v 0 ∧ 0 < v 1 ∧ Nat.gcd (v 0) (v 1) = Nat.gcd (v 2) (v 3))
      (vec4 0 1 6 7)
  let F : StateForm (Fin 8) ℕ :=
    Form.pred (fun v ↦ Nat.gcd (v 0) (v 1) = Nat.gcd (v 2) (v 3)) (vec4 4 5 6 7)
  have hB : HoareDeriv ((P.and t).and (vecEq xs xs_i)) B M := by
    refine HoareDeriv.ite ?_ ?_
    · refine HoareDeriv.assign 0 (fun v ↦ v 0 - v 1) (vec2 0 1) fun s hs ↦ ?_
      rw [Form.eval_and, Form.eval_and, Form.eval_and, Form.eval_pred, Form.eval_not,
        Form.eval_eq, vecEq_eval, Form.eval_pred] at hs
      rcases hs with ⟨⟨⟨hP, _⟩, hvec⟩, hgt⟩
      have h0 : s 0 = s 6 := hvec 0
      have h1 : s 1 = s 7 := hvec 1
      dsimp only [vec2] at hP hgt
      rw [Form.eval_pred]
      dsimp only [vec2, vec4]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (6 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 0), ← h0, ← h1]
      exact ⟨by omega, hP.2, gcd_sub_left_of_lt hgt⟩
    · refine HoareDeriv.assign 1 (fun v ↦ v 1 - v 0) (vec2 0 1) fun s hs ↦ ?_
      rw [Form.eval_and, Form.eval_and, Form.eval_and, Form.eval_pred, Form.eval_not,
        Form.eval_eq, vecEq_eval, Form.eval_not, Form.eval_pred] at hs
      rcases hs with ⟨⟨⟨hP, ht⟩, hvec⟩, hngt⟩
      have h0 : s 0 = s 6 := hvec 0
      have h1 : s 1 = s 7 := hvec 1
      dsimp only [vec2] at hP hngt
      have hlt : s 0 < s 1 := by omega
      rw [Form.eval_pred]
      dsimp only [vec2, vec4]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1),
        Function.update_of_ne (by decide : (6 : Fin 8) ≠ 1),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 1), ← h0, ← h1]
      exact ⟨hP.1, by omega, gcd_sub_right_of_lt hlt⟩
  have hdisj_j :
      Disjoint (Set.range xs ∪ M.fv ∪ (substOld xs xs_i Q).fv ∪ (Cmd.spec xs P Q).usedVars)
        (Set.range xs_n) := by
    have h0167_n : Disjoint ({(0 : Fin 8), 1, 6, 7} : Set (Fin 8)) (Set.range xs_n) := by
      rw [Set.disjoint_left]
      rintro v (rfl | rfl | rfl | rfl) ⟨b, hb⟩ <;> fin_cases b <;> simp [xs_n, vec2] at hb
    refine h0167_n.mono_left ?_
    have hsub01 : ({(0 : Fin 8), 1} : Set (Fin 8)) ⊆ {0, 1, 6, 7} := by
      rintro v (rfl | rfl) <;> simp
    have hMfv : M.fv ⊆ {0, 1, 6, 7} := by
      rw [Form.fv_pred]
      rintro v ⟨a, rfl⟩
      fin_cases a <;> simp [vec4]
    have hsubQ : (substOld xs xs_i Q).fv ⊆ {0, 1, 6, 7} := by
      refine (substOld_fv_subset xs xs_i Q).trans (Set.union_subset (hQused.trans hsub01) ?_)
      rintro v ⟨a, rfl⟩
      fin_cases a <;> simp [xs_i, vec2]
    have hspecUsed : (Cmd.spec xs P Q).usedVars ⊆ {0, 1, 6, 7} := by
      rw [Cmd.usedVars_spec]
      exact Set.union_subset (Set.union_subset (hxs01.trans hsub01) (hPfv.trans hsub01))
        (hQused.trans hsub01)
    exact Set.union_subset (Set.union_subset (Set.union_subset (hxs01.trans hsub01) hMfv) hsubQ)
      hspecUsed
  have hframeF : Disjoint F.fv (Set.range xs) := by
    rw [Set.disjoint_left]
    rintro v hv ⟨a, rfl⟩
    rw [Form.fv_pred] at hv
    rcases hv with ⟨b, hb⟩
    fin_cases a <;> fin_cases b <;> simp [xs, vec2, vec4] at hb
  have hMF : ∀ s, (M.and (vecEq xs xs_n)).eval s → ((P.and (vecEq xs xs_n)).and F).eval s := by
    intro s hs
    rw [Form.eval_and, Form.eval_pred, vecEq_eval] at hs
    rcases hs with ⟨hM, hvec⟩
    dsimp only [vec4] at hM
    rw [Form.eval_and, Form.eval_and, Form.eval_pred, vecEq_eval, Form.eval_pred]
    refine ⟨⟨⟨hM.1, hM.2.1⟩, hvec⟩, ?_⟩
    have h04 : s 0 = s 4 := hvec 0
    have h15 : s 1 = s 5 := hvec 1
    dsimp only [vec4]
    rw [← h04, ← h15]
    exact hM.2.2
  have hstep : ∀ s, ((substOld xs xs_n Q).and F).eval s → (substOld xs xs_i Q).eval s := by
    intro s hs
    rw [Form.eval_and, eval_substOld_state, RelForm.evalRel_iff, Form.eval_pred,
      Form.eval_pred] at hs
    rcases hs with ⟨hQn, hF⟩
    rw [eval_substOld_state, RelForm.evalRel_iff, Form.eval_pred]
    have hrn0 : renameVar xs xs_n 0 = 4 := renameVar_apply_eq hxs 0
    have hrn1 : renameVar xs xs_n 1 = 5 := renameVar_apply_eq hxs 1
    have hri0 : renameVar xs xs_i 0 = 6 := renameVar_apply_eq hxs 0
    have hri1 : renameVar xs xs_i 1 = 7 := renameVar_apply_eq hxs 1
    dsimp only [vec3, vec4] at hQn hF ⊢
    simp only [VarRef.evalState_cur, VarRef.evalState_old, hrn0, hrn1, hri0, hri1] at hQn ⊢
    exact hQn.trans hF
  have hprem3 :
      HoareDeriv ((P.and t).and (vecEq xs xs_i)) (Cmd.seq B (Cmd.spec xs P Q))
        (substOld xs xs_i Q) :=
    hoareDeriv_summary_prem3 xs xs_i xs_n hxs hxs_n M F hdisj_j hframeF hB hMF hstep
  exact hoareDeriv_summary_relational xs xs₀ xs_n xs_i hxs hmod hxs_n hdisj_n hxs_i hdisj_i
    hprem1 hprem2 hprem3

/-- Semantic correctness of `euclidCmd` deduced immediately from `euclid_hoareDeriv` and
`hoareDeriv_sound`. -/
theorem euclidCmd_valid :
    let xs : Fin 2 → Fin 8 := vec2 0 1
    let xs₀ : Fin 2 → Fin 8 := vec2 2 3
    let P : StateForm (Fin 8) ℕ := Form.pred (fun v ↦ 0 < v 0 ∧ 0 < v 1) (vec2 0 1)
    let Q : RelForm (Fin 8) ℕ :=
      Form.pred (fun v ↦ v 0 = Nat.gcd (v 1) (v 2))
        (vec3 (VarRef.cur 0) (VarRef.old 0) (VarRef.old 1))
    HoareValid (P.and (vecEq xs xs₀)).eval euclidCmd.sem (substOld xs xs₀ Q).eval :=
  hoareDeriv_sound euclid_hoareDeriv

end EuclidAlgorithm

section LinearSearch

universe u

variable {α : Type u}

/-- Loop guard `¬ r ∧ i < a.length` for linear search (`main.tex:585`). -/
def linSearchTest (a : List α) (s : ℕ × Bool) : Prop :=
  s.2 = false ∧ s.1 < a.length

/-- Loop body for linear search (`main.tex:585`) with explicit bounds-check error (`.err` when
`a.length ≤ i`) and early exit via `break` (`.brk (i + 1, true)` when `a[i] = x`). -/
def linSearchBody (a : List α) (x : α) (s : ℕ × Bool) (o : Outcome (ℕ × Bool)) : Prop :=
  (∃ h : s.1 < a.length, a[s.1]'h = x ∧ o = .brk (s.1 + 1, true)) ∨
  (∃ h : s.1 < a.length, a[s.1]'h ≠ x ∧ o = .ok (s.1 + 1, false)) ∨
  (a.length ≤ s.1 ∧ o = .err)

/-- Safe invariant `i ≤ a.length` for linear search. -/
theorem linSearch_safeInvariant (a : List α) (x : α) :
    IsSafeInvariant (linSearchTest a) (linSearchBody a x)
      (fun s ↦ s = (0, false)) (fun s ↦ s.1 ≤ a.length) where
  init s hP := by
    subst hP
    exact Nat.zero_le _
  step s s' _ ht hB := by
    rcases hB with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
      exact Nat.succ_le_of_lt ht.2
    · cases h
  safe _ _ ht hB := by
    rcases hB with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hge, _⟩
    · cases h
    · cases h
    · exact Nat.not_lt_of_ge hge ht.2

/-- Correct loop invariant `i ≤ a.length ∧ (r = true ↔ x ∈ a.take i)` for linear search
(`main.tex:588-589`). -/
theorem linSearch_correctInvariant (a : List α) (x : α) :
    IsCorrectInvariant (linSearchTest a) (linSearchBody a x)
      (fun s ↦ s = (0, false))
      (fun s ↦ s.2 = true ↔ x ∈ a)
      (fun s ↦ s.1 ≤ a.length ∧ (s.2 = true ↔ x ∈ a.take s.1)) where
  init s hP := by
    subst hP
    simp only [Nat.zero_le, List.take_zero, List.not_mem_nil, Bool.false_eq_true, and_self]
  step s s' hI ht hB := by
    rcases hB with ⟨_, _, h⟩ | ⟨hlt, hne, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
      refine ⟨Nat.succ_le_of_lt hlt, ?_⟩
      have hnot : x ∉ a.take s.1 := by
        intro hmem
        have hr := hI.2.mpr hmem
        rw [ht.1] at hr
        cases hr
      have htake : a.take (s.1 + 1) = a.take s.1 ++ [a[s.1]'hlt] := by
        rw [List.take_add_one]
        simp only [List.getElem?_eq_getElem hlt, Option.toList_some]
      rw [htake, List.mem_append, List.mem_singleton]
      constructor
      · intro hf; cases hf
      · rintro (hmem | rfl)
        · exact False.elim (hnot hmem)
        · exact False.elim (hne rfl)
    · cases h
  safe _ _ ht hB := by
    rcases hB with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hge, _⟩
    · cases h
    · cases h
    · exact Nat.not_lt_of_ge hge ht.2
  brk_post s s_n _ _ hB := by
    rcases hB with ⟨hlt, hx, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
    · cases h
      exact ⟨fun _ ↦ hx ▸ List.getElem_mem hlt, fun _ ↦ rfl⟩
    · cases h
    · cases h
  exit_post s_n hI hnt := by
    unfold linSearchTest at hnt
    by_cases hr : s_n.2 = true
    · exact ⟨fun _ ↦ List.mem_of_mem_take (hI.2.mp hr), fun _ ↦ hr⟩
    · have hrf : s_n.2 = false := Bool.eq_false_iff.mpr hr
      have hge : a.length ≤ s_n.1 := by
        by_contra hlt
        exact hnt ⟨hrf, Nat.lt_of_not_ge hlt⟩
      have htake : a.take s_n.1 = a := List.take_of_length_le hge
      rw [← htake]
      exact hI.2

/-- Correctness of linear search proved via invariants (Theorem `thm:inv`). -/
theorem linSearch_correct_via_invariant (a : List α) (x : α) :
    HoareValid (fun s ↦ s = (0, false)) (LoopSem (linSearchTest a) (linSearchBody a x))
      (fun s ↦ s.2 = true ↔ x ∈ a) :=
  soundness_invariants (linSearch_correctInvariant a x)

/-- Correct loop summary `r_n = true ↔ r = true ∨ x ∈ a.drop i` for linear search
(`main.tex:590-593`). -/
theorem linSearch_correctSummary (a : List α) (x : α) :
    IsCorrectSummary (linSearchTest a) (linSearchBody a x)
      (fun s ↦ s = (0, false))
      (fun s ↦ s.2 = true ↔ x ∈ a)
      (fun s s_n ↦ s_n.2 = true ↔ s.2 = true ∨ x ∈ a.drop s.1) where
  exit s_n hnt := by
    unfold linSearchTest at hnt
    by_cases hr : s_n.2 = true
    · simp only [hr, true_or]
    · have hrf : s_n.2 = false := Bool.eq_false_iff.mpr hr
      have hge : a.length ≤ s_n.1 := by
        by_contra hlt
        exact hnt ⟨hrf, Nat.lt_of_not_ge hlt⟩
      simp only [hrf, Bool.false_eq_true, false_or, List.drop_eq_nil_of_le hge, List.not_mem_nil]
  brk s s_n _ hB := by
    rcases hB with ⟨hlt, hx, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
    · cases h
      have hdrop : a.drop s.1 = a[s.1]'hlt :: a.drop (s.1 + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop, List.mem_cons]
      exact ⟨fun _ ↦ Or.inr (Or.inl hx.symm), fun _ ↦ rfl⟩
    · cases h
    · cases h
  step s s' s_n ht hB hRs' := by
    rcases hB with ⟨_, _, h⟩ | ⟨hlt, hne, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
      have hdrop : a.drop s.1 = a[s.1]'hlt :: a.drop (s.1 + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop, List.mem_cons, ht.1, hRs']
      simp only [Bool.false_eq_true, false_or]
      constructor
      · intro hmem
        exact Or.inr hmem
      · rintro (rfl | hmem)
        · exact False.elim (hne rfl)
        · exact hmem
    · cases h
  post s₀ s_n hP hR := by
    subst hP
    simpa only [Bool.false_eq_true, false_or, List.drop_zero] using hR

/-- Correctness of linear search proved via summaries (Theorem `thm:sm`). -/
theorem linSearch_correct_via_summary (a : List α) (x : α) :
    HoareValid (fun s ↦ s = (0, false)) (LoopSem (linSearchTest a) (linSearchBody a x))
      (fun s ↦ s.2 = true ↔ x ∈ a) :=
  soundness_summaries (linSearch_safeInvariant a x) (linSearch_correctSummary a x)

/-- Non-degenerate witness showing that `linSearchBody` exercises all four `LoopSem` outcomes:
multi-step `break` hit (`[10, 20, 30]` searching for `20`), regular `exit` miss (`[10, 20]`
searching for `99`), and out-of-bounds `.err` on an out-of-range index. -/
theorem linSearch_all_outcomes_witness :
    LoopSem (linSearchTest [10, 20, 30]) (linSearchBody [10, 20, 30] 20) (0, false)
      (.ok (2, true)) ∧
    LoopSem (linSearchTest [10, 20]) (linSearchBody [10, 20] 99) (0, false)
      (.ok (2, false)) ∧
    linSearchBody [10, 20] 99 (5, false) .err := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : linSearchBody [10, 20, 30] 20 (0, false) (.ok (1, false)) :=
      Or.inr (Or.inl ⟨by decide, by decide, rfl⟩)
    have h2 : linSearchBody [10, 20, 30] 20 (1, false) (.brk (2, true)) :=
      Or.inl ⟨by decide, by decide, rfl⟩
    exact LoopSem.step (by unfold linSearchTest; decide) h1
      (LoopSem.brk (by unfold linSearchTest; decide) h2)
  · have h1 : linSearchBody [10, 20] 99 (0, false) (.ok (1, false)) :=
      Or.inr (Or.inl ⟨by decide, by decide, rfl⟩)
    have h2 : linSearchBody [10, 20] 99 (1, false) (.ok (2, false)) :=
      Or.inr (Or.inl ⟨by decide, by decide, rfl⟩)
    exact LoopSem.step (by unfold linSearchTest; decide) h1
      (LoopSem.step (by unfold linSearchTest; decide) h2
        (LoopSem.exit (by unfold linSearchTest; decide)))
  · exact Or.inr (Or.inr ⟨by decide, rfl⟩)

end LinearSearch

section ArrayCopy

universe u

variable {α : Type u}

/-- Loop guard `i < n` for array copy (`main.tex:597`). -/
def arrayCopyTest (n : ℕ) (s : ℕ × (ℕ → α)) : Prop := s.1 < n

/-- Loop body `b[i] := a[i]; i := i + 1` for array copy (`main.tex:597`). -/
def arrayCopyBody (a : ℕ → α) (s : ℕ × (ℕ → α)) (o : Outcome (ℕ × (ℕ → α))) : Prop :=
  o = .ok (s.1 + 1, Function.update s.2 s.1 (a s.1))

/-- Correct invariant `i ≤ n ∧ ∀ k < i, b k = a k` for array copy (`main.tex:599-600`). -/
theorem arrayCopy_correctInvariant (a : ℕ → α) (n : ℕ) :
    IsCorrectInvariant (arrayCopyTest n) (arrayCopyBody a)
      (fun s ↦ s.1 = 0)
      (fun s ↦ ∀ k < n, s.2 k = a k)
      (fun s ↦ s.1 ≤ n ∧ ∀ k < s.1, s.2 k = a k) where
  init s hP := ⟨hP ▸ Nat.zero_le n, fun k hk ↦ False.elim (Nat.not_lt_zero k (hP ▸ hk))⟩
  step s s' hI ht hB := by
    cases hB
    refine ⟨Nat.succ_le_of_lt ht, fun k hk ↦ ?_⟩
    by_cases hks : k = s.1
    · subst hks
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hks]
      exact hI.2 k (by omega)
  safe _ _ _ hB := by cases hB
  brk_post _ _ _ _ hB := by cases hB
  exit_post s hI hnt := by
    have heq : s.1 = n := by unfold arrayCopyTest at hnt; omega
    intro k hk
    exact hI.2 k (heq ▸ hk)

/-- Correctness of array copy via invariants (Theorem `thm:inv`). -/
theorem arrayCopy_correct_via_invariant (a : ℕ → α) (n : ℕ) :
    HoareValid (fun s ↦ s.1 = 0) (LoopSem (arrayCopyTest n) (arrayCopyBody a))
      (fun s ↦ ∀ k < n, s.2 k = a k) :=
  soundness_invariants (arrayCopy_correctInvariant a n)

/-- Correct summary `∀ k, b_n k = if i ≤ k ∧ k < n then a k else b k` for array copy
(`main.tex:604-605`). -/
theorem arrayCopy_correctSummary (a : ℕ → α) (n : ℕ) :
    IsCorrectSummary (arrayCopyTest n) (arrayCopyBody a)
      (fun s ↦ s.1 = 0)
      (fun s ↦ ∀ k < n, s.2 k = a k)
      (fun s s_n ↦ ∀ k, s_n.2 k = if s.1 ≤ k ∧ k < n then a k else s.2 k) where
  exit s_n hnt k := by
    have hge : n ≤ s_n.1 := by unfold arrayCopyTest at hnt; omega
    have hcond : ¬ (s_n.1 ≤ k ∧ k < n) := by omega
    simp only [hcond, ↓reduceIte]
  brk _ _ _ hB := by cases hB
  step s s' s_n ht hB hRs' k := by
    cases hB
    have hk := hRs' k
    dsimp only at hk
    by_cases hks : k = s.1
    · subst hks
      have hc1 : ¬ (s.1 + 1 ≤ s.1 ∧ s.1 < n) := by omega
      have hc2 : s.1 ≤ s.1 ∧ s.1 < n := ⟨le_rfl, ht⟩
      simp only [hc1, ↓reduceIte, Function.update_self] at hk
      simp only [hc2]
      exact hk
    · have hiff : (s.1 + 1 ≤ k ∧ k < n) ↔ (s.1 ≤ k ∧ k < n) := by omega
      simp only [hiff, Function.update_of_ne hks] at hk
      exact hk
  post s₀ s_n hP hR k hk := by
    have h := hR k
    have hc : s₀.1 ≤ k ∧ k < n := ⟨hP ▸ Nat.zero_le k, hk⟩
    simp only [hc] at h
    exact h

/-- Correctness of array copy via summaries (Theorem `thm:sm`). -/
theorem arrayCopy_correct_via_summary (a : ℕ → α) (n : ℕ) :
    HoareValid (fun s ↦ s.1 = 0) (LoopSem (arrayCopyTest n) (arrayCopyBody a))
      (fun s ↦ ∀ k < n, s.2 k = a k) := by
  have hSafe : IsSafeInvariant (arrayCopyTest n) (arrayCopyBody a) (fun s ↦ s.1 = 0)
      (fun _ ↦ True) :=
    { init := fun _ _ ↦ trivial
      step := fun _ _ _ _ _ ↦ trivial
      safe := fun _ _ _ hB ↦ by cases hB }
  exact soundness_summaries hSafe (arrayCopy_correctSummary a n)

end ArrayCopy

end Papers.arxiv_2010_05812
