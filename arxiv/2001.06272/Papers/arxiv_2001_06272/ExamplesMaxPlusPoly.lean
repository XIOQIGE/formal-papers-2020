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


public import Papers.arxiv_2001_06272.ExamplesMaxPlus
public import Papers.arxiv_2001_06272.ExamplesMinPlus
public import Papers.arxiv_2001_06272.ExamplesMinPlusPoly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples `g₄`, `g₅`, `g₆`, Strict Hierarchy over `ℕ_{max,+}`, and Non-Vacuity Witnesses

Formalizes the remaining Section 6 examples (`g₄`, `g₅` / `ex:polymax1`, `g₆` / `ex:polymax2`),
the Section 7 strict expressiveness hierarchy `U-WA ⊊ FA-WA ⊊ PA-WA ⊊ WA` over `ℕ_{max,+}`, and
joint-hypothesis non-vacuity witnesses for all headline theorems of arXiv:2001.06272.

## Main definitions

* `listMaxNat`, `g₄`, `W₄Max`: longest maximal block of `b`'s.
* `g₅`: `#`-sum of `g₂(w_i)` (`ex:polymax1`).
* `g₆`: `#`-sum of `g₃(w_i)` (`ex:polymax2`).

## Main results

* `g₄_isPolynomiallyAmbiguousMaxPlus`, `g₄_not_isFinitelyAmbiguousMaxPlus`.
* `g₅_isRecognisableMaxPlus`, `g₅_not_isPolynomiallyAmbiguousMaxPlus`.
* `g₆_isRecognisableMaxPlus`, `g₆_not_isPolynomiallyAmbiguousMaxPlus`.
* `strict_hierarchy_maxPlus`: `U-WA ⊊ FA-WA ⊊ PA-WA ⊊ WA` over `ℕ_{max,+}`.
-/

public section

namespace Papers.arxiv_2001_06272

section ExampleG4

/-- Maximum element of a list of natural numbers (`0` on `[]`). -/
def listMaxNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

theorem listMaxNat_append (l₁ l₂ : List ℕ) :
    listMaxNat (l₁ ++ l₂) = max (listMaxNat l₁) (listMaxNat l₂) := by
  induction l₁ with
  | nil => simp [listMaxNat]
  | cons x xs ih => simp [listMaxNat, ih, max_assoc]

/-- **Section 6 Example (L1289)**: `g₄(w)` computes the length of the longest maximal contiguous
block of `b`'s in `w` (`0` if `w` contains no `b`). -/
def g₄ (w : List TwoLetter) : ℕ := listMaxNat (bBlocks w)

theorem g₄_nil : g₄ [] = 0 := by simp [g₄, bBlocks_nil, listMaxNat]

theorem g₄_append_a (u v : List TwoLetter) :
    g₄ (u ++ .a :: v) = max (g₄ u) (g₄ v) := by
  simp [g₄, bBlocks_append_a, listMaxNat_append]

theorem g₄_replicate_b (m : ℕ) : g₄ (List.replicate m .b) = m := by
  rw [g₄, bBlocks_replicate_b]
  split_ifs with h
  · subst h; simp [listMaxNat]
  · simp [listMaxNat]

private def trailBMax (w : List TwoLetter) : ℕ :=
  w.foldl (fun acc c ↦ match c with | .b => acc + 1 | .a => 0) 0

private def completedMaxB (w : List TwoLetter) : ℕ :=
  (w.foldl (fun (st : ℕ × ℕ) c ↦
    match c with
    | .b => (st.1 + 1, st.2)
    | .a => (0, max st.1 st.2)) (0, 0)).2

private theorem g₄_eq_max_completed_trail (w : List TwoLetter) :
    g₄ w = max (trailBMax w) (completedMaxB w) := by
  have hfold : ∀ u : List TwoLetter,
      u.foldl (fun (st : ℕ × ℕ) c ↦
        match c with
        | .b => (st.1 + 1, st.2)
        | .a => (0, max st.1 st.2)) (0, 0) =
      (trailBMax u, completedMaxB u) := by
    intro u
    have h1 : ∀ (init : ℕ × ℕ) (v : List TwoLetter),
        (v.foldl (fun (st : ℕ × ℕ) c ↦
          match c with
          | .b => (st.1 + 1, st.2)
          | .a => (0, max st.1 st.2)) init).1 =
        v.foldl (fun acc c ↦ match c with | .b => acc + 1 | .a => 0) init.1 := by
      intro init v
      induction v generalizing init with
      | nil => rfl
      | cons c v ih => cases c <;> exact ih _
    exact Prod.ext (h1 (0, 0) u) rfl
  have hdecomp : ∀ (v : List TwoLetter),
      ∃ (pref : List TwoLetter),
        (v = List.replicate (trailBMax v) .b ∧ completedMaxB v = 0) ∨
        (v = pref ++ .a :: List.replicate (trailBMax v) .b ∧ completedMaxB v = g₄ pref) := by
    intro v
    induction v using List.reverseRecOn with
    | nil => exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
    | append_singleton v d ihv =>
      have hs := hfold v
      cases d with
      | a =>
        refine ⟨v, Or.inr ⟨?_, ?_⟩⟩
        · simp [trailBMax]
        · rw [completedMaxB, List.foldl_append, hs]
          dsimp only [List.foldl_cons, List.foldl_nil]
          obtain ⟨p, ⟨heq, h0⟩ | ⟨heq, hfp⟩⟩ := ihv
          · rw [h0]
            conv_rhs => rw [heq]
            rw [g₄_replicate_b]; simp
          · rw [hfp]
            conv_rhs => rw [heq]
            rw [g₄_append_a, g₄_replicate_b, max_comm]
      | b =>
        obtain ⟨p, ⟨heq, h0⟩ | ⟨heq, hfp⟩⟩ := ihv
        · refine ⟨p, Or.inl ⟨?_, ?_⟩⟩
          · rw [show trailBMax (v ++ [.b]) = trailBMax v + 1 by simp [trailBMax],
              List.replicate_succ', ← heq]
          · rw [completedMaxB, List.foldl_append, hs]; exact h0
        · refine ⟨p, Or.inr ⟨?_, ?_⟩⟩
          · rw [show trailBMax (v ++ [.b]) = trailBMax v + 1 by simp [trailBMax],
              List.replicate_succ', ← List.cons_append, ← List.append_assoc, ← heq]
          · rw [completedMaxB, List.foldl_append, hs]; exact hfp
  obtain ⟨p, ⟨heq, h0⟩ | ⟨heq, hfp⟩⟩ := hdecomp w
  · conv_lhs => rw [heq]
    rw [g₄_replicate_b, h0, Nat.max_zero]
  · conv_lhs => rw [heq]
    rw [g₄_append_a, g₄_replicate_b, hfp, max_comm]

/-- 4-state polynomially-ambiguous WA `W₄Max` over `ℕ_{max,+}` computing `g₄`. -/
def W₄Max : WeightedAutomaton (Fin 4) TwoLetter MaxPlusNat where
  init p := if p = 0 ∨ p = 1 ∨ p = 3 then 1 else 0
  final q := if q = 2 ∨ q = 3 then 1 else 0
  trans c p q :=
    match c with
    | .a =>
      if (p = 0 ∧ (q = 0 ∨ q = 1)) ∨ ((p = 2 ∨ p = 3) ∧ q = 3) then 1 else 0
    | .b =>
      if (p = 0 ∧ q = 0) ∨ (p = 3 ∧ q = 3) then 1
      else if (p = 1 ∨ p = 2) ∧ q = 2 then MaxPlusNat.ofNatVal 1
      else 0

theorem W₄Max_eval (w : List TwoLetter) : (W₄Max.eval w).untrop = (g₄ w : WithBot ℕ) := by
  have hvec : ∀ u : List TwoLetter,
      Matrix.vecMul W₄Max.init (W₄Max.wordMatrix u) 0 = 1 ∧
      Matrix.vecMul W₄Max.init (W₄Max.wordMatrix u) 1 = (if trailBMax u = 0 then 1 else 0) ∧
      Matrix.vecMul W₄Max.init (W₄Max.wordMatrix u) 2 =
        (if trailBMax u = 0 then 0 else MaxPlusNat.ofNatVal (trailBMax u)) ∧
      Matrix.vecMul W₄Max.init (W₄Max.wordMatrix u) 3 =
        MaxPlusNat.ofNatVal (completedMaxB u) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [W₄Max, trailBMax, completedMaxB, maxPlusNat_ofNatVal_zero]
    | append_singleton u c ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have hfold_st : u.foldl (fun (st : ℕ × ℕ) d ↦
          match d with
          | .b => (st.1 + 1, st.2)
          | .a => (0, max st.1 st.2)) (0, 0) = (trailBMax u, completedMaxB u) := by
        have h1' : ∀ (init : ℕ × ℕ) (v : List TwoLetter),
            (v.foldl (fun (st : ℕ × ℕ) d ↦
              match d with
              | .b => (st.1 + 1, st.2)
              | .a => (0, max st.1 st.2)) init).1 =
            v.foldl (fun acc d ↦ match d with | .b => acc + 1 | .a => 0) init.1 := by
          intro init v; induction v generalizing init with
          | nil => rfl
          | cons d v ihv => cases d <;> exact ihv _
        exact Prod.ext (h1' (0, 0) u) rfl
      rw [WeightedAutomaton.wordMatrix_append, WeightedAutomaton.wordMatrix_singleton,
        ← Matrix.vecMul_vecMul]
      have hstep : ∀ (d : TwoLetter) (q : Fin 4),
          Matrix.vecMul (Matrix.vecMul W₄Max.init (W₄Max.wordMatrix u)) (W₄Max.trans d) q =
            Matrix.vecMul W₄Max.init (W₄Max.wordMatrix u) 0 * W₄Max.trans d 0 q +
            Matrix.vecMul W₄Max.init (W₄Max.wordMatrix u) 1 * W₄Max.trans d 1 q +
            Matrix.vecMul W₄Max.init (W₄Max.wordMatrix u) 2 * W₄Max.trans d 2 q +
            Matrix.vecMul W₄Max.init (W₄Max.wordMatrix u) 3 * W₄Max.trans d 3 q := by
        intro d q; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      cases c with
      | a =>
        have htr : trailBMax (u ++ [.a]) = 0 := by simp [trailBMax]
        have hcm : completedMaxB (u ++ [.a]) = max (trailBMax u) (completedMaxB u) := by
          rw [completedMaxB, List.foldl_append, hfold_st]; rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hstep, h0, h1, h2, h3]; simp [W₄Max]
        · rw [hstep, h0, h1, h2, h3, htr]; simp [W₄Max]
        · rw [hstep, h0, h1, h2, h3, htr]; simp [W₄Max]
        · rw [hstep, h0, h1, h2, h3, hcm]
          simp only [W₄Max, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, or_true,
            true_or, and_self, ↓reduceIte, mul_zero, zero_add, mul_one]
          by_cases ht : trailBMax u = 0
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            apply MaxPlusNat.untrop_injective
            simp only [MaxPlusNat.untrop_add, MaxPlusNat.untrop_ofNatVal]
            rcases le_total (trailBMax u) (completedMaxB u) with h | h
            · rw [max_eq_right h]
              exact max_eq_right (Nat.cast_le.mpr h)
            · rw [max_eq_left h]
              exact max_eq_left (Nat.cast_le.mpr h)
      | b =>
        have htr : trailBMax (u ++ [.b]) = trailBMax u + 1 := by simp [trailBMax]
        have hcm : completedMaxB (u ++ [.b]) = completedMaxB u := by
          rw [completedMaxB, List.foldl_append, hfold_st]; rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hstep, h0, h1, h2, h3]; simp [W₄Max]
        · rw [hstep, h0, h1, h2, h3, htr]; simp [W₄Max]
        · rw [hstep, h0, h1, h2, h3, htr]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, W₄Max, Fin.isValue,
            Fin.reduceEq, false_and, or_self, or_true, true_or, and_self, mul_zero, zero_add,
            add_zero]
          by_cases ht : trailBMax u = 0
          · simp [ht]
          · simp only [ht, ↓reduceIte, zero_mul, zero_add]
            apply MaxPlusNat.untrop_injective
            simp only [MaxPlusNat.untrop_mul, MaxPlusNat.untrop_ofNatVal]
            norm_cast
        · rw [hstep, h0, h1, h2, h3, hcm]; simp [W₄Max]
  rw [WeightedAutomaton.eval_eq_dotProduct, Matrix.dotProduct_mulVec]
  have hdot : dotProduct (Matrix.vecMul W₄Max.init (W₄Max.wordMatrix w)) W₄Max.final =
      Matrix.vecMul W₄Max.init (W₄Max.wordMatrix w) 0 * W₄Max.final 0 +
      Matrix.vecMul W₄Max.init (W₄Max.wordMatrix w) 1 * W₄Max.final 1 +
      Matrix.vecMul W₄Max.init (W₄Max.wordMatrix w) 2 * W₄Max.final 2 +
      Matrix.vecMul W₄Max.init (W₄Max.wordMatrix w) 3 * W₄Max.final 3 := by
    simp [dotProduct, Fin.sum_univ_four]
  rw [hdot, (hvec w).2.2.1, (hvec w).2.2.2, g₄_eq_max_completed_trail]
  simp only [W₄Max, Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
    mul_zero, zero_add, mul_one]
  by_cases ht : trailBMax w = 0
  · simp [ht]
  · simp only [ht, ↓reduceIte, MaxPlusNat.untrop_add, MaxPlusNat.untrop_ofNatVal]
    rcases le_total (trailBMax w) (completedMaxB w) with h | h
    · rw [max_eq_right h]
      exact max_eq_right (Nat.cast_le.mpr h)
    · rw [max_eq_left h]
      exact max_eq_left (Nat.cast_le.mpr h)

/-- **Section 6 Example (L1289)**: `g₄` is polynomially-ambiguously recognisable over
`ℕ_{max,+}`. -/
theorem g₄_isPolynomiallyAmbiguousMaxPlus :
    IsPolynomiallyAmbiguousMaxPlus (fun w ↦ (g₄ w : WithBot ℕ)) := by
  rw [isPolynomiallyAmbiguousMaxPlus_iff]
  refine ⟨4, W₄Max, ?_, fun w ↦ (W₄Max_eval w).symm⟩
  refine isPolynomiallyAmbiguous_of_monotone W₄Max fun c p q hne ↦ ?_
  fin_cases p <;> fin_cases q <;> cases c <;> simp [W₄Max] at hne ⊢

/-- **Section 6 Example (L1289)**: `g₄` is not finite-ambiguously recognisable over `ℕ_{max,+}`. -/
theorem g₄_not_isFinitelyAmbiguousMaxPlus :
    ¬ IsFinitelyAmbiguousMaxPlus (fun w ↦ (g₄ w : WithBot ℕ)) := by
  intro hf
  obtain ⟨N, hNpos, hpump⟩ := pumping_finAmbiguous_maxPlus hf
  let M := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hMN : N ≤ M := le_max_left N 2
  have hM1 : 1 ≤ M := by omega
  let r : PumpingRep TwoLetter M :=
    { u := fun k ↦ if k.1 = 0 then [] else [.a]
      v := fun _ ↦ List.replicate M .b
      v_ne_nil := fun _ ↦ by simp [show M ≠ 0 by omega] }
  obtain ⟨ref, _, href⟩ := hpump r (fun _ ↦ by simp [r, hMN])
  have hfac : ∀ k : Fin M, ∃ a b d : ℕ, 1 ≤ b ∧ a + b + d = M ∧
      ref.x k = List.replicate a .b ∧ ref.y k = List.replicate b .b ∧
      ref.z k = List.replicate d .b :=
    fun k ↦ refine_replicate (ref.factor_eq k) (ref.y_ne_nil k)
  choose a b d hb habd hrx hry hrz using hfac
  let Lfn : Finset (Fin M) → ℕ → Fin M → ℕ := fun T i k ↦
    if k ∈ T then a k + i * b k + d k else M
  have hg4_pump : ∀ (T : Finset (Fin M)) (i : ℕ),
      g₄ (ref.pumpWord T i) =
        (Finset.univ : Finset (Fin M)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM1⟩⟩)
          (Lfn T i) := by
    intro T i
    rw [pumpWord_eq_assemble_factors]
    have hseg : ∀ k : Fin M,
        ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k =
          List.replicate (Lfn T i k) .b := by
      intro k
      simp only [Lfn, hrx k, hry k, hrz k]
      by_cases hT : k ∈ T
      · simp only [hT, ↓reduceIte]
        rw [wordPow_replicate, ← List.replicate_add, ← List.replicate_add]
      · simp only [hT, ↓reduceIte]
        rw [← List.replicate_add, ← List.replicate_add, habd k]
    have hgen : ∀ (m : ℕ) (hm : 1 ≤ m) (L : Fin m → ℕ),
        g₄ (PumpingRep.assemble (fun k : Fin (m + 1) ↦ if k.1 = 0 then [] else [.a])
          (fun k : Fin m ↦ List.replicate (L k) .b)) =
        (Finset.univ : Finset (Fin m)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) L := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        intro L
        cases m with
        | zero =>
          rw [PumpingRep.assemble_succ, PumpingRep.assemble_zero]
          simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, List.nil_append]
          have ha := g₄_append_a (List.replicate (L (Fin.last 0)) .b) []
          rw [ha, g₄_replicate_b, g₄_nil, Nat.max_zero]
          simp
        | succ m' =>
          rw [PumpingRep.assemble_succ]
          have hlast_u : (if (Fin.last (m' + 2)).1 = 0 then ([] : List TwoLetter) else [.a]) =
              [.a] := by simp
          rw [hlast_u]
          have ha := g₄_append_a
            (PumpingRep.assemble (fun k : Fin (m' + 2) ↦ if k.castSucc.1 = 0 then [] else [.a])
              (fun k : Fin (m' + 1) ↦ List.replicate (L k.castSucc) .b) ++
              List.replicate (L (Fin.last (m' + 1))) .b) []
          rw [ha, g₄_nil, Nat.max_zero]
          have hlast_prev :
              (PumpingRep.assemble
                (fun k : Fin (m' + 2) ↦ if k.castSucc.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin (m' + 1) ↦ List.replicate (L k.castSucc) TwoLetter.b)) =
              PumpingRep.assemble (fun k : Fin (m' + 1) ↦ if k.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin m' ↦ List.replicate (L k.castSucc.castSucc) TwoLetter.b) ++
                List.replicate (L (Fin.last m').castSucc) TwoLetter.b ++ [TwoLetter.a] := by
            rw [PumpingRep.assemble_succ]
            simp only [Fin.val_castSucc, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceIte]
          have hpref_a :
              PumpingRep.assemble
                (fun k : Fin (m' + 2) ↦ if k.castSucc.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin (m' + 1) ↦ List.replicate (L k.castSucc) TwoLetter.b) ++
                List.replicate (L (Fin.last (m' + 1))) TwoLetter.b =
              (PumpingRep.assemble (fun k : Fin (m' + 1) ↦ if k.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin m' ↦ List.replicate (L k.castSucc.castSucc) TwoLetter.b) ++
                List.replicate (L (Fin.last m').castSucc) TwoLetter.b) ++
                TwoLetter.a :: List.replicate (L (Fin.last (m' + 1))) TwoLetter.b := by
            rw [hlast_prev, List.append_assoc, List.singleton_append]
          have hg_prev :
              g₄ (PumpingRep.assemble
                (fun k : Fin (m' + 1) ↦ if k.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin m' ↦ List.replicate (L k.castSucc.castSucc) TwoLetter.b) ++
                List.replicate (L (Fin.last m').castSucc) TwoLetter.b) =
              g₄ (PumpingRep.assemble
                (fun k : Fin (m' + 2) ↦ if k.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin (m' + 1) ↦ List.replicate (L k.castSucc) TwoLetter.b)) := by
            have h1 := g₄_append_a
              (PumpingRep.assemble (fun k : Fin (m' + 1) ↦ if k.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin m' ↦ List.replicate (L k.castSucc.castSucc) TwoLetter.b) ++
                List.replicate (L (Fin.last m').castSucc) TwoLetter.b) []
            rw [g₄_nil, Nat.max_zero] at h1
            rw [← h1]
            congr 1
            exact hlast_prev.symm
          rw [hpref_a, g₄_append_a, hg_prev, ih (by omega) (fun k ↦ L k.castSucc), g₄_replicate_b]
          apply le_antisymm
          · apply max_le
            · refine Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' L (Finset.mem_univ j.castSucc)
            · exact Finset.le_sup' L (Finset.mem_univ (Fin.last (m' + 1)))
          · refine Finset.sup'_le _ _ fun j _ ↦ Fin.lastCases (le_max_right _ _)
              (fun j' ↦ le_trans (Finset.le_sup' (fun k ↦ L k.castSucc) (Finset.mem_univ j'))
                (le_max_left _ _)) j
    have heq_f : (fun k : Fin M ↦
        ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k) =
        (fun k : Fin M ↦ List.replicate (Lfn T i k) .b) := funext hseg
    rw [heq_f]
    exact hgen M hM1 (Lfn T i)
  have hslope_eq : ∀ T : Finset (Fin M),
      pumpSlope g₄ ref T =
        (Finset.univ : Finset (Fin M)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM1⟩⟩)
          (fun k ↦ if k ∈ T then b k else 0) := by
    intro T
    refine pumpSlope_eq_of_hasLinearSlope
      (hasLinearSlope_of_sup'_affine g₄ ref T Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM1⟩⟩)
        (fun k ↦ if k ∈ T then b k else 0)
        (fun k ↦ if k ∈ T then a k + d k else M) fun i _ ↦ ?_)
    rw [hg4_pump]
    refine Finset.sup'_congr _ rfl fun k _ ↦ ?_
    simp only [Lfn]; split_ifs <;> ring
  have hslope_single : ∀ k : Fin M, pumpSlope g₄ ref {k} = b k := by
    intro k
    rw [hslope_eq]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      by_cases hjk : j = k <;> simp [hjk]
    · have hle : b k ≤ (if k ∈ ({k} : Finset _) then b k else 0) := by simp
      exact le_trans hle
        (Finset.le_sup' (f := fun j : Fin M ↦ if j ∈ ({k} : Finset _) then b j else 0)
          (Finset.mem_univ k))
  let S : Fin M → Finset (Fin M) := fun j ↦ {j}
  have hSne : ∀ j : Fin M, (S j).Nonempty := fun j ↦ ⟨j, by simp [S]⟩
  have hSinj : Function.Injective S := fun j₁ j₂ h ↦ Finset.singleton_injective h
  rcases href S hMN hSne hSinj with ⟨j, hnd⟩ | ⟨j₁, j₂, hne, hdec⟩
  · exact hnd (isDecomposable_singleton g₄ ref j)
  · have h12 := hdec j₁ (by simp [S]) j₂ (by simp [S])
    rw [isDecomposable_iff, Finset.sum_pair hne, hslope_single j₁, hslope_single j₂,
      hslope_eq {j₁, j₂}] at h12
    have hle : (Finset.univ : Finset (Fin M)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM1⟩⟩)
        (fun k ↦ if k ∈ ({j₁, j₂} : Finset _) then b k else 0) ≤ max (b j₁) (b j₂) := by
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      by_cases h1 : k = j₁
      · subst h1; simp
      · by_cases h2 : k = j₂
        · subst h2; simp
        · simp [h1, h2]
    have hb1 := hb j₁
    have hb2 := hb j₂
    omega

end ExampleG4

section ExampleG5AndG6

/-- **Example 6.5 (`ex:polymax1`)**: `g₅(w) = ∑ᵢ max(|wᵢ|_a, |wᵢ|_b)` across `#`-separated
segments. -/
def g₅ (w : List ThreeLetter) : ℕ := ((splitHash w).map g₂).sum

/-- **Example 6.5 (`ex:polymax1`)**: `g₅` is recognisable over `ℕ_{max,+}`. -/
theorem g₅_isRecognisableMaxPlus :
    IsRecognisableMaxPlus (fun w ↦ (g₅ w : WithBot ℕ)) := by
  rw [isRecognisableMaxPlus_iff]
  refine ⟨2, hashIter W₂Max, fun w ↦ ?_⟩
  rw [eval_hashIter]
  have hmap : (splitHash w).map W₂Max.eval =
      ((splitHash w).map g₂).map MaxPlusNat.ofNatVal := by
    rw [List.map_map]
    refine List.map_congr_left fun s _ ↦ ?_
    exact MaxPlusNat.untrop_injective ((W₂Max_eval s).trans (MaxPlusNat.untrop_ofNatVal _).symm)
  rw [hmap, untrop_list_prod_maxPlus_nat]
  rfl

/-- Paired-block `max` summand evaluated at pump index `i` for a `2m`-block refinement. -/
private def pairedMaxTerm {m : ℕ} (N : ℕ) (a b d : Fin (2 * m) → ℕ)
    (T : Finset (Fin (2 * m))) (i : ℕ) (j : Fin m) : ℕ :=
  let k0 : Fin (2 * m) := ⟨2 * j.1, by omega⟩
  let k1 : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
  max (if k0 ∈ T then a k0 + i * b k0 + d k0 else N)
      (if k1 ∈ T then a k1 + i * b k1 + d k1 else N)

/-- Helper: given a `2m`-block refinement whose value on `ref.pumpWord T i` is
`∑ j : Fin m, pairedMaxTerm N a b d T i j`, no paired block `{2j, 2j+1}` is decomposable
whereas every selection set is decomposable. -/
private theorem not_polyMax_of_paired_max {m N : ℕ} (hm1 : 1 ≤ m)
    (f : List ThreeLetter → ℕ) {r : PumpingRep ThreeLetter (2 * m)}
    (ref : PumpingRefinement r) (a b d : Fin (2 * m) → ℕ)
    (hb : ∀ k : Fin (2 * m), 1 ≤ b k)
    (hval : ∀ (T : Finset (Fin (2 * m))) (i : ℕ), 1 ≤ i →
      f (ref.pumpWord T i) = ∑ j : Fin m, pairedMaxTerm N a b d T i j) :
    let S : Fin m → Finset (Fin (2 * m)) := fun j ↦ {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
    (∀ j : Fin m, ¬ IsDecomposable f ref (S j)) ∧
    (∀ T : Finset (Fin (2 * m)), IsSelectionSet S T → IsDecomposable f ref T) := by
  intro S
  have hslope_eq : ∀ T : Finset (Fin (2 * m)),
      pumpSlope f ref T =
        ∑ j : Fin m,
          max (if (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ T then b ⟨2 * j.1, by omega⟩ else 0)
              (if (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∈ T then
                b ⟨2 * j.1 + 1, by omega⟩ else 0) := by
    intro T
    refine pumpSlope_eq_of_hasLinearSlope
      (hasLinearSlope_sum f ref T Finset.univ
        (fun (j : Fin m) (i : ℕ) ↦ pairedMaxTerm N a b d T i j)
        (fun (j : Fin m) ↦
          max (if (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ T then b ⟨2 * j.1, by omega⟩ else 0)
              (if (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∈ T then
                b ⟨2 * j.1 + 1, by omega⟩ else 0))
        (hval T) fun j _ ↦ ?_)
    let c1 := if (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ T then b ⟨2 * j.1, by omega⟩ else 0
    let d1 := if (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ T then
      a ⟨2 * j.1, by omega⟩ + d ⟨2 * j.1, by omega⟩ else N
    let c2 := if (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∈ T then b ⟨2 * j.1 + 1, by omega⟩ else 0
    let d2 := if (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∈ T then
      a ⟨2 * j.1 + 1, by omega⟩ + d ⟨2 * j.1 + 1, by omega⟩ else N
    obtain ⟨i₀, hi₀⟩ := eventually_linear_max_two c1 d1 c2 d2
    refine ⟨i₀, fun i hi ↦ ?_⟩
    have hrew : ∀ t : ℕ, pairedMaxTerm N a b d T t j = max (c1 * t + d1) (c2 * t + d2) := by
      intro t
      dsimp only [pairedMaxTerm, c1, d1, c2, d2]
      congr 1 <;> (split_ifs <;> ring)
    rw [hrew (i + 1), hrew i]
    exact hi₀ i hi
  have hslope_single : ∀ k : Fin (2 * m), pumpSlope f ref {k} = b k := by
    intro k
    rw [hslope_eq]
    let j₀ : Fin m := ⟨k.1 / 2, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · by_cases hev : k.1 % 2 = 0
      · have hk1 : (⟨2 * j₀.1, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp [j₀]; omega)
        have hk2 : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * m)) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp [j₀] at this; omega
        simp [hk1, hk2]
      · have hk1 : (⟨2 * j₀.1, by omega⟩ : Fin (2 * m)) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp [j₀] at this; omega
        have hk2 : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp [j₀]; omega)
        simp [hk1, hk2]
    · intro j _ hne
      have hk1 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ≠ k := by
        intro h; apply hne; ext; have := congrArg Fin.val h; dsimp [j₀] at this ⊢; omega
      have hk2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ≠ k := by
        intro h; apply hne; ext; have := congrArg Fin.val h; dsimp [j₀] at this ⊢; omega
      simp [hk1, hk2]
    · simp
  refine ⟨fun j hdec ↦ ?_, fun T hTsel ↦ ?_⟩
  · have hkne : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * j.1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [isDecomposable_iff, Finset.sum_pair hkne, hslope_single, hslope_single, hslope_eq] at hdec
    have hsum_eq :
        (∑ l : Fin m,
          max (if (⟨2 * l.1, by omega⟩ : Fin (2 * m)) ∈ S j then b ⟨2 * l.1, by omega⟩ else 0)
              (if (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * m)) ∈ S j then
                b ⟨2 * l.1 + 1, by omega⟩ else 0)) =
        max (b ⟨2 * j.1, by omega⟩) (b ⟨2 * j.1 + 1, by omega⟩) := by
      rw [Finset.sum_eq_single j]
      · simp [S]
      · intro l _ hlj
        have hnot1 : (⟨2 * l.1, by omega⟩ : Fin (2 * m)) ∉ S j := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have := Fin.val_ne_of_ne hlj; omega
        have hnot2 : (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * m)) ∉ S j := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have := Fin.val_ne_of_ne hlj; omega
        simp [hnot1, hnot2]
      · simp
    rw [hsum_eq] at hdec
    have hb1 := hb ⟨2 * j.1, by omega⟩
    have hb2 := hb ⟨2 * j.1 + 1, by omega⟩
    omega
  · rw [isDecomposable_iff, hslope_eq]
    have hrhs : (∑ k ∈ T, pumpSlope f ref {k}) = ∑ k ∈ T, b k :=
      Finset.sum_congr rfl fun k _ ↦ hslope_single k
    rw [hrhs]
    have hPart := (paired_partition m hm1).1
    have hPart' := (isPartition_iff (2 * m) m S).mp hPart
    have hT_eq : T = Finset.univ.biUnion (fun j : Fin m ↦ T ∩ S j) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro hk
        have hmem : k ∈ Finset.univ.biUnion S := by rw [hPart'.2.2]; exact Finset.mem_univ k
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmem
        exact ⟨j, hk, hj⟩
      · rintro ⟨_, hk, _⟩; exact hk
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) (fun j ↦ T ∩ S j) := by
      intro j₁ _ j₂ _ hne
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hPart'.2.1 hne)
    conv_rhs => rw [hT_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcard1 := (isSelectionSet_iff S T).mp hTsel j
    have hnot_both : ¬ ((⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ T ∧
        (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∈ T) := by
      rintro ⟨h1, h2⟩
      have hsub : S j ⊆ T ∩ S j := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_inter.mpr ⟨?_, by simp [S, hx]⟩
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      have h2c : (S j).card = 2 :=
        Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      omega
    have hsome : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ T ∨
        (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∈ T := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (T ∩ S j).card)
      obtain ⟨hxT, hxS⟩ := Finset.mem_inter.mp hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl
      · exact Or.inl hxT
      · exact Or.inr hxT
    rcases hsome with h1 | h2
    · have h2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∉ T := fun h2 ↦ hnot_both ⟨h1, h2⟩
      have hinter : T ∩ S j = {⟨2 * j.1, by omega⟩} := by
        ext x
        simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxT, rfl | rfl⟩
          · rfl
          · exact absurd hxT h2
        · rintro rfl; exact ⟨h1, Or.inl rfl⟩
      simp [h1, h2, hinter]
    · by_cases h1 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ T
      · exact absurd ⟨h1, h2⟩ hnot_both
      · have hinter : T ∩ S j = {⟨2 * j.1 + 1, by omega⟩} := by
          ext x
          simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxT, rfl | rfl⟩
            · exact absurd hxT h1
            · rfl
          · rintro rfl; exact ⟨h2, Or.inr rfl⟩
        simp [h1, h2, hinter]

/-- **Example 6.5 (`ex:polymax1`)**: `g₅` is not polynomially-ambiguously recognisable over
`ℕ_{max,+}`. -/
theorem g₅_not_isPolynomiallyAmbiguousMaxPlus :
    ¬ IsPolynomiallyAmbiguousMaxPlus (fun w ↦ (g₅ w : WithBot ℕ)) := by
  intro hf
  obtain ⟨N, φ, hNpos, hpump⟩ := pumping_polyAmbiguous_maxPlus hf
  let m := max (φ 2) 1
  have hm1 : 1 ≤ m := le_max_right _ _
  let r : PumpingRep ThreeLetter (2 * m) :=
    { u := fun k ↦ if k.1 = 0 ∨ k.1 = 2 * m then [] else if k.1 % 2 = 1 then [] else [.hash]
      v := fun k ↦ if k.1 % 2 = 0 then List.replicate N .a else List.replicate N .b
      v_ne_nil := fun k ↦ by split_ifs <;> simp [show N ≠ 0 by omega] }
  obtain ⟨ref, _, href⟩ := hpump r (fun k ↦ by simp only [r]; split_ifs <;> simp)
  have hfac : ∀ k : Fin (2 * m), ∃ a b d : ℕ, 1 ≤ b ∧ a + b + d = N ∧
      ref.x k = List.replicate a (if k.1 % 2 = 0 then .a else .b) ∧
      ref.y k = List.replicate b (if k.1 % 2 = 0 then .a else .b) ∧
      ref.z k = List.replicate d (if k.1 % 2 = 0 then .a else .b) := by
    intro k
    have hfe := ref.factor_eq k
    have hne := ref.y_ne_nil k
    by_cases hev : k.1 % 2 = 0
    · simp only [r, hev, ↓reduceIte] at hfe ⊢; exact refine_replicate hfe hne
    · simp only [r, hev, ↓reduceIte] at hfe ⊢; exact refine_replicate hfe hne
  choose a b d hb habd hrx hry hrz using hfac
  have hg5_pump : ∀ (T : Finset (Fin (2 * m))) (i : ℕ), 1 ≤ i →
      g₅ (ref.pumpWord T i) = ∑ j : Fin m, pairedMaxTerm N a b d T i j := by
    intro T i _
    rw [pumpWord_eq_assemble_factors]
    let Lfn : Fin (2 * m) → ℕ := fun k ↦ if k ∈ T then a k + i * b k + d k else N
    let seg : Fin (2 * m) → List TwoLetter := fun k ↦
      List.replicate (Lfn k) (if k.1 % 2 = 0 then .a else .b)
    have hseg_eq : (fun k : Fin (2 * m) ↦
        ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k) =
        (fun k : Fin (2 * m) ↦ (seg k).map TwoLetter.toThree) := by
      funext k
      simp only [seg, Lfn, hrx k, hry k, hrz k]
      by_cases hT : k ∈ T <;> by_cases hev : k.1 % 2 = 0 <;>
        simp only [hT, hev, ↓reduceIte, List.map_replicate, TwoLetter.toThree_a,
          TwoLetter.toThree_b]
      · rw [wordPow_replicate, ← List.replicate_add, ← List.replicate_add]
      · rw [wordPow_replicate, ← List.replicate_add, ← List.replicate_add]
      · rw [← List.replicate_add, ← List.replicate_add, habd k]
      · rw [← List.replicate_add, ← List.replicate_add, habd k]
    rw [hseg_eq]
    have hu_eq : r.u = (fun k : Fin (2 * m + 1) ↦
        if k.1 = 0 ∨ k.1 = 2 * m then []
        else if k.1 % 2 = 1 then ([] : List TwoLetter).map TwoLetter.toThree
        else [.hash]) := by funext k; simp [r]
    rw [hu_eq, assemble_paired_hash hm1 [] seg]
    simp only [g₅, splitHash_joinHash hm1, List.map_ofFn, List.sum_ofFn, List.append_nil,
      Function.comp_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : (2 * j.1) % 2 = 0 := by omega
    have hab_eq : (TwoLetter.a == TwoLetter.b) = false := rfl
    have hba_eq : (TwoLetter.b == TwoLetter.a) = false := rfl
    simp [g₂_eq_max_count, pairedMaxTerm, seg, Lfn, hev, List.count_replicate, hab_eq, hba_eq]
  obtain ⟨hno_block, hall_sel⟩ := not_polyMax_of_paired_max hm1 g₅ ref a b d hb hg5_pump
  let S : Fin m → Finset (Fin (2 * m)) := fun j ↦ {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
  obtain ⟨hPart, hMax⟩ := paired_partition m hm1
  have hm_ge : φ (maxBlockSize S) ≤ m := by rw [hMax]; exact le_max_left _ _
  rcases href S hPart hm_ge with ⟨j, hdec⟩ | ⟨T, hTsel, hnd⟩
  · exact hno_block j hdec
  · exact hnd (hall_sel T hTsel)

/-- **Example 6.6 (`ex:polymax2`)**: `g₆(w) = ∑ᵢ g₃(wᵢ)` across `#`-separated segments. -/
def g₆ (w : List ThreeLetter) : ℕ := ((splitHash w).map g₃).sum

/-- **Example 6.6 (`ex:polymax2`)**: `g₆` is recognisable over `ℕ_{max,+}`. -/
theorem g₆_isRecognisableMaxPlus :
    IsRecognisableMaxPlus (fun w ↦ (g₆ w : WithBot ℕ)) := by
  rw [isRecognisableMaxPlus_iff]
  refine ⟨2, hashIter W₃Max, fun w ↦ ?_⟩
  rw [eval_hashIter]
  have hmap : (splitHash w).map W₃Max.eval =
      ((splitHash w).map g₃).map MaxPlusNat.ofNatVal := by
    rw [List.map_map]
    refine List.map_congr_left fun s _ ↦ ?_
    exact MaxPlusNat.untrop_injective ((W₃Max_eval s).trans (MaxPlusNat.untrop_ofNatVal _).symm)
  rw [hmap, untrop_list_prod_maxPlus_nat]
  rfl

/-- **Example 6.6 (`ex:polymax2`)**: `g₆` is not polynomially-ambiguously recognisable over
`ℕ_{max,+}`. -/
theorem g₆_not_isPolynomiallyAmbiguousMaxPlus :
    ¬ IsPolynomiallyAmbiguousMaxPlus (fun w ↦ (g₆ w : WithBot ℕ)) := by
  intro hf
  obtain ⟨N, φ, hNpos, hpump⟩ := pumping_polyAmbiguous_maxPlus hf
  let m := max (φ 2) 1
  have hm1 : 1 ≤ m := le_max_right _ _
  let r : PumpingRep ThreeLetter (2 * m) :=
    { u := fun k ↦ if k.1 = 0 ∨ k.1 = 2 * m then [] else if k.1 % 2 = 1 then [] else [.hash]
      v := fun k ↦ if k.1 % 2 = 0 then List.replicate N .b else List.replicate N .a
      v_ne_nil := fun k ↦ by split_ifs <;> simp [show N ≠ 0 by omega] }
  obtain ⟨ref, _, href⟩ := hpump r (fun k ↦ by simp only [r]; split_ifs <;> simp)
  have hfac : ∀ k : Fin (2 * m), ∃ a b d : ℕ, 1 ≤ b ∧ a + b + d = N ∧
      ref.x k = List.replicate a (if k.1 % 2 = 0 then .b else .a) ∧
      ref.y k = List.replicate b (if k.1 % 2 = 0 then .b else .a) ∧
      ref.z k = List.replicate d (if k.1 % 2 = 0 then .b else .a) := by
    intro k
    have hfe := ref.factor_eq k
    have hne := ref.y_ne_nil k
    by_cases hev : k.1 % 2 = 0
    · simp only [r, hev, ↓reduceIte] at hfe ⊢; exact refine_replicate hfe hne
    · simp only [r, hev, ↓reduceIte] at hfe ⊢; exact refine_replicate hfe hne
  choose a b d hb habd hrx hry hrz using hfac
  have hg6_pump : ∀ (T : Finset (Fin (2 * m))) (i : ℕ), 1 ≤ i →
      g₆ (ref.pumpWord T i) = ∑ j : Fin m, pairedMaxTerm N a b d T i j := by
    intro T i _
    rw [pumpWord_eq_assemble_factors]
    let Lfn : Fin (2 * m) → ℕ := fun k ↦ if k ∈ T then a k + i * b k + d k else N
    let seg : Fin (2 * m) → List TwoLetter := fun k ↦
      List.replicate (Lfn k) (if k.1 % 2 = 0 then .b else .a)
    have hseg_eq : (fun k : Fin (2 * m) ↦
        ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k) =
        (fun k : Fin (2 * m) ↦ (seg k).map TwoLetter.toThree) := by
      funext k
      simp only [seg, Lfn, hrx k, hry k, hrz k]
      by_cases hT : k ∈ T <;> by_cases hev : k.1 % 2 = 0 <;>
        simp only [hT, hev, ↓reduceIte, List.map_replicate, TwoLetter.toThree_a,
          TwoLetter.toThree_b]
      · rw [wordPow_replicate, ← List.replicate_add, ← List.replicate_add]
      · rw [wordPow_replicate, ← List.replicate_add, ← List.replicate_add]
      · rw [← List.replicate_add, ← List.replicate_add, habd k]
      · rw [← List.replicate_add, ← List.replicate_add, habd k]
    rw [hseg_eq]
    have hu_eq : r.u = (fun k : Fin (2 * m + 1) ↦
        if k.1 = 0 ∨ k.1 = 2 * m then []
        else if k.1 % 2 = 1 then ([] : List TwoLetter).map TwoLetter.toThree
        else [.hash]) := by funext k; simp [r]
    rw [hu_eq, assemble_paired_hash hm1 [] seg]
    simp only [g₆, splitHash_joinHash hm1, List.map_ofFn, List.sum_ofFn, List.append_nil,
      Function.comp_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : (2 * j.1) % 2 = 0 := by omega
    have hodd : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
    simp only [pairedMaxTerm, seg, Lfn, hev, hodd, ↓reduceIte]
    exact g₃_replicate_b_append_a _ _
  obtain ⟨hno_block, hall_sel⟩ := not_polyMax_of_paired_max hm1 g₆ ref a b d hb hg6_pump
  let S : Fin m → Finset (Fin (2 * m)) := fun j ↦ {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
  obtain ⟨hPart, hMax⟩ := paired_partition m hm1
  have hm_ge : φ (maxBlockSize S) ≤ m := by rw [hMax]; exact le_max_left _ _
  rcases href S hPart hm_ge with ⟨j, hdec⟩ | ⟨T, hTsel, hnd⟩
  · exact hno_block j hdec
  · exact hnd (hall_sel T hTsel)

end ExampleG5AndG6

section StrictHierarchyMaxPlus

/-- **Section 7 (Strict Hierarchy over `ℕ_{max,+}`)**:
The ambiguity classes over the max-plus semiring form a strict hierarchy
`U-WA ⊊ FA-WA ⊊ PA-WA ⊊ WA` (and `U-WA ⊊ ℕ_{+,×}` via `expTwo`), with all inclusions and
separating witnesses proved unconditionally. -/
theorem strict_hierarchy_maxPlus :
    (∀ {α : Type*} (f : List α → WithBot ℕ),
      IsUnambiguousMaxPlus f → IsFinitelyAmbiguousMaxPlus f) ∧
    (∀ {α : Type*} (f : List α → WithBot ℕ),
      IsFinitelyAmbiguousMaxPlus f → IsPolynomiallyAmbiguousMaxPlus f) ∧
    (∀ {α : Type*} (f : List α → WithBot ℕ),
      IsPolynomiallyAmbiguousMaxPlus f → IsRecognisableMaxPlus f) ∧
    (∃ f : List TwoLetter → WithBot ℕ,
      IsFinitelyAmbiguousMaxPlus f ∧ ¬ IsUnambiguousMaxPlus f) ∧
    (∃ f : List TwoLetter → WithBot ℕ,
      IsPolynomiallyAmbiguousMaxPlus f ∧ ¬ IsFinitelyAmbiguousMaxPlus f) ∧
    (∃ f : List ThreeLetter → WithBot ℕ,
      IsRecognisableMaxPlus f ∧ ¬ IsPolynomiallyAmbiguousMaxPlus f) ∧
    (∀ {α : Type*} (f : List α → WithBot ℕ),
      IsUnambiguousMaxPlus f → IsRecognisableNatInf (fun w ↦ withBotToENat (f w))) ∧
    (∃ f : List TwoLetter → ℕ,
      IsRecognisableNatInf (fun w ↦ (f w : ENat)) ∧
      ¬ IsRecognisableMaxPlus (fun w ↦ (f w : WithBot ℕ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α f h
    obtain ⟨n, A, hU, hf⟩ := (isUnambiguousMaxPlus_iff f).mp h
    exact (isFinitelyAmbiguousMaxPlus_iff f).mpr ⟨n, A, hU.isFinitelyAmbiguous, hf⟩
  · intro α f h
    obtain ⟨n, A, hF, hf⟩ := (isFinitelyAmbiguousMaxPlus_iff f).mp h
    exact (isPolynomiallyAmbiguousMaxPlus_iff f).mpr ⟨n, A, hF.isPolynomiallyAmbiguous, hf⟩
  · intro α f h
    obtain ⟨n, A, _, hf⟩ := (isPolynomiallyAmbiguousMaxPlus_iff f).mp h
    exact (isRecognisableMaxPlus_iff f).mpr ⟨n, A, hf⟩
  · exact ⟨fun w ↦ (g₂ w : WithBot ℕ), g₂_isFinitelyAmbiguousMaxPlus, g₂_not_isUnambiguousMaxPlus⟩
  · exact ⟨fun w ↦ (g₃ w : WithBot ℕ), g₃_isPolynomiallyAmbiguousMaxPlus,
      g₃_not_isFinitelyAmbiguousMaxPlus⟩
  · exact ⟨fun w ↦ (g₅ w : WithBot ℕ), g₅_isRecognisableMaxPlus,
      g₅_not_isPolynomiallyAmbiguousMaxPlus⟩
  · intro α f h
    exact unambiguous_maxPlus_isRecognisableNatInf h
  · exact ⟨fun w ↦ 2 ^ w.length, expTwo_isRecognisableNatInf, expTwo_not_isRecognisableMaxPlus⟩

end StrictHierarchyMaxPlus

section NonVacuityWitnesses

/-! ### Joint-Hypothesis Non-Vacuity Witnesses

Concrete non-degenerate automata over `{a, b}` satisfying the joint hypotheses of all five
headline pumping theorems (`pumping_natInf`, `pumping_finiteMin`,
`pumping_polyAmbiguous_minPlus`, `pumping_finAmbiguous_maxPlus`, `pumping_polyAmbiguous_maxPlus`).
-/

/-- Non-vacuity witness for `pumping_natInf` on `f₁` over `{a, b}*`. -/
example : ∃ N : ℕ, 0 < N ∧
    ∀ u v w : List TwoLetter, N ≤ v.length →
      ∃ u' v' w', IsRefinement u v w u' v' w' ∧
        ((∀ i ≥ N, f₁ (u' ++ wordPow v' i ++ w') = f₁ (u' ++ wordPow v' (i + 1) ++ w')) ∨
         (∀ i ≥ N, f₁ (u' ++ wordPow v' i ++ w') < f₁ (u' ++ wordPow v' (i + 1) ++ w'))) :=
  pumping_natInf f₁_isRecognisableNatInf

/-- Non-vacuity witness for `pumping_finiteMin` on the 2-state FA-WA `W₂` computing `f₂`. -/
example : ∃ N : ℕ, 0 < N ∧
    ∀ {n : ℕ} (r : PumpingRep TwoLetter n), (∀ i : Fin n, N ≤ (r.v i).length) →
      ∃ ref : PumpingRefinement r,
        ∀ {k : ℕ} (S : Fin k → Finset (Fin n)),
          N ≤ k → (∀ j, (S j).Nonempty) → Function.Injective S →
          (∃ j : Fin k, ∃ i₀ : ℕ,
            ∀ i ≥ i₀, f₂ (ref.pumpWord (S j) i) < f₂ (ref.pumpWord (S j) (i + 1))) ∨
          (∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧ ∃ i₀ : ℕ,
            ∀ i ≥ i₀, f₂ (ref.pumpWord (S j₁ ∪ S j₂) i) =
              f₂ (ref.pumpWord (S j₁ ∪ S j₂) (i + 1))) :=
  pumping_finiteMin (finitelyAmbiguous_minPlus_isFiniteMin f₂_isFinitelyAmbiguousMinPlus)

/-- Non-vacuity witness for `pumping_polyAmbiguous_minPlus` on the 2-state PA-WA `W₃`
computing `f₃`. -/
example : ∃ (N : ℕ) (φ : ℕ → ℕ), 0 < N ∧
    ∀ {n : ℕ} (r : PumpingRep TwoLetter n), (∀ k : Fin n, N ≤ (r.v k).length) →
      ∃ ref : PumpingRefinement r,
        ∀ {m : ℕ} (S : Fin m → Finset (Fin n)),
          IsPartition n m S → φ (maxBlockSize S) ≤ m →
          (∃ j : Fin m, ∃ i₀ : ℕ,
            ∀ i ≥ i₀, f₃ (ref.pumpWord (S j) i) = f₃ (ref.pumpWord (S j) (i + 1))) ∨
          (∃ T : Finset (Fin n), IsSelectionSet S T ∧ ∃ i₀ : ℕ,
            ∀ i ≥ i₀, f₃ (ref.pumpWord T i) < f₃ (ref.pumpWord T (i + 1))) :=
  pumping_polyAmbiguous_minPlus f₃_isPolynomiallyAmbiguousMinPlus

/-- Non-vacuity witness for `pumping_finAmbiguous_maxPlus` on the 2-state FA-WA `W₂Max`
computing `g₂` over `{a, b}*`. -/
example : ∃ N : ℕ, 0 < N ∧
    ∀ {n : ℕ} (r : PumpingRep TwoLetter n), (∀ i : Fin n, N ≤ (r.v i).length) →
      ∃ ref : PumpingRefinement r, IsLinearRefinement g₂ ref ∧
        ∀ {k : ℕ} (S : Fin k → Finset (Fin n)),
          N ≤ k → (∀ j, (S j).Nonempty) → Function.Injective S →
          (∃ j : Fin k, ¬ IsDecomposable g₂ ref (S j)) ∨
          (∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
            ∀ l₁ ∈ S j₁, ∀ l₂ ∈ S j₂, IsDecomposable g₂ ref {l₁, l₂}) :=
  pumping_finAmbiguous_maxPlus g₂_isFinitelyAmbiguousMaxPlus

/-- Non-vacuity witness for `pumping_polyAmbiguous_maxPlus` on the 2-state PA-WA `W₃Max`
computing `g₃` over `{a, b}*`. -/
example : ∃ (N : ℕ) (φ : ℕ → ℕ), 0 < N ∧
    ∀ {n : ℕ} (r : PumpingRep TwoLetter n), (∀ k : Fin n, N ≤ (r.v k).length) →
      ∃ ref : PumpingRefinement r, IsLinearRefinement g₃ ref ∧
        ∀ {m : ℕ} (S : Fin m → Finset (Fin n)),
          IsPartition n m S → φ (maxBlockSize S) ≤ m →
          (∃ j : Fin m, IsDecomposable g₃ ref (S j)) ∨
          (∃ T : Finset (Fin n), IsSelectionSet S T ∧ ¬ IsDecomposable g₃ ref T) :=
  pumping_polyAmbiguous_maxPlus g₃_isPolynomiallyAmbiguousMaxPlus

end NonVacuityWitnesses

end Papers.arxiv_2001_06272
