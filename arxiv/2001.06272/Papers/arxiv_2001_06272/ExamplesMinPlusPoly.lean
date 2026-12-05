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


public import Papers.arxiv_2001_06272.ExamplesMinPlus
public import Papers.arxiv_2001_06272.PolyMinPlus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples `f₄`, `f₅`, `f₆`, and Strict Hierarchy over `ℕ_{min,+}`

Formalizes Examples 2.5, 2.6, 4.3, 5.2, 5.3, and the Section 7 strict expressiveness hierarchy
`U-WA ⊊ FA-WA ⊊ PA-WA ⊊ WA` over `ℕ_{min,+}` from arXiv:2001.06272.

## Main definitions

* `listMinENat`, `f₄`, `W₄`: shortest maximal block of `b`'s (`ex:min-b-substrings`).
* `f₅Nat`, `f₅`: `#`-sum of `min(|w_i|_a, |w_i|_b)` (`ex:no-poly-ambiguous`).
* `f₆`: `#`-sum of `f₄(w_i)` (`ex:polynomial2`).

## Main results

* `f₄_isPolynomiallyAmbiguousMinPlus`, `f₄_not_isFiniteMinRecognisable`,
  `f₄_not_isFinitelyAmbiguousMinPlus`.
* `f₅_isRecognisableMinPlus`, `f₅_not_isPolynomiallyAmbiguousMinPlus`.
* `f₆_isRecognisableMinPlus`, `f₆_not_isPolynomiallyAmbiguousMinPlus`.
* `strict_hierarchy_minPlus`: `U-WA ⊊ FA-WA ⊊ PA-WA ⊊ WA` over `ℕ_{min,+}`.
-/

public section

namespace Papers.arxiv_2001_06272

section ExampleF4

/-- Minimum element of a list of natural numbers in `ℕ ∪ {+∞}` (`+∞` on `[]`). -/
noncomputable def listMinENat : List ℕ → ENat
  | [] => ⊤
  | x :: xs => min (x : ENat) (listMinENat xs)

theorem listMinENat_append (l₁ l₂ : List ℕ) :
    listMinENat (l₁ ++ l₂) = min (listMinENat l₁) (listMinENat l₂) := by
  induction l₁ with
  | nil => simp [listMinENat]
  | cons x xs ih => simp [listMinENat, ih, min_assoc]

/-- **Example 2.5 (`ex:min-b-substrings`)**: `f₄(w)` computes the length of the shortest maximal
non-empty contiguous block of `b`'s in `w`, or `+∞` if `w` contains no `b`. -/
noncomputable def f₄ (w : List TwoLetter) : ENat := listMinENat (bBlocks w)

theorem f₄_nil : f₄ [] = ⊤ := by
  simp [f₄, bBlocks_nil, listMinENat]

theorem f₄_append_a (u v : List TwoLetter) :
    f₄ (u ++ .a :: v) = min (f₄ u) (f₄ v) := by
  simp [f₄, bBlocks_append_a, listMinENat_append]

theorem f₄_replicate_b (m : ℕ) :
    f₄ (List.replicate m .b) = if m = 0 then ⊤ else (m : ENat) := by
  rw [f₄, bBlocks_replicate_b]
  split_ifs <;> simp [listMinENat]

/-- Trailing count of `b`'s in a word `w`. -/
private def trailB (w : List TwoLetter) : ℕ :=
  w.foldl (fun acc c ↦ match c with | .b => acc + 1 | .a => 0) 0

/-- Minimum of completed `b`-blocks (those terminated by a subsequent `a`) in `w`. -/
private noncomputable def completedMinB (w : List TwoLetter) : ENat :=
  (w.foldl (fun (st : ℕ × ENat) c ↦
    match c with
    | .b => (st.1 + 1, st.2)
    | .a => (0, if st.1 = 0 then st.2 else min (st.1 : ENat) st.2)) (0, ⊤)).2

private theorem f₄_eq_min_completed_trail (w : List TwoLetter) :
    f₄ w = min (if trailB w = 0 then ⊤ else (trailB w : ENat)) (completedMinB w) := by
  have hfold : ∀ u : List TwoLetter,
      u.foldl (fun (st : ℕ × ENat) c ↦
        match c with
        | .b => (st.1 + 1, st.2)
        | .a => (0, if st.1 = 0 then st.2 else min (st.1 : ENat) st.2)) (0, ⊤) =
      (trailB u, completedMinB u) := by
    intro u
    have h1 : ∀ (init : ℕ × ENat) (v : List TwoLetter),
        (v.foldl (fun (st : ℕ × ENat) c ↦
          match c with
          | .b => (st.1 + 1, st.2)
          | .a => (0, if st.1 = 0 then st.2 else min (st.1 : ENat) st.2)) init).1 =
        v.foldl (fun acc c ↦ match c with | .b => acc + 1 | .a => 0) init.1 := by
      intro init v
      induction v generalizing init with
      | nil => rfl
      | cons c v ih => cases c <;> exact ih _
    exact Prod.ext (h1 (0, ⊤) u) rfl
  have hdecomp : ∀ (v : List TwoLetter),
      ∃ (pref : List TwoLetter),
        (v = List.replicate (trailB v) .b ∧ completedMinB v = ⊤) ∨
        (v = pref ++ .a :: List.replicate (trailB v) .b ∧ completedMinB v = f₄ pref) := by
    intro v
    induction v using List.reverseRecOn with
    | nil => exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
    | append_singleton v d ihv =>
      have hs := hfold v
      cases d with
      | a =>
        refine ⟨v, Or.inr ⟨?_, ?_⟩⟩
        · simp [trailB]
        · rw [completedMinB, List.foldl_append, hs]
          dsimp only [List.foldl_cons, List.foldl_nil]
          obtain ⟨p, ⟨heq, htop⟩ | ⟨heq, hfp⟩⟩ := ihv
          · rw [htop]
            conv_rhs => rw [heq]
            rw [f₄_replicate_b]
            split_ifs <;> simp
          · rw [hfp]
            conv_rhs => rw [heq]
            rw [f₄_append_a, f₄_replicate_b]
            split_ifs <;> simp [min_comm]
      | b =>
        obtain ⟨p, ⟨heq, htop⟩ | ⟨heq, hfp⟩⟩ := ihv
        · refine ⟨p, Or.inl ⟨?_, ?_⟩⟩
          · rw [show trailB (v ++ [.b]) = trailB v + 1 by simp [trailB],
              List.replicate_succ', ← heq]
          · rw [completedMinB, List.foldl_append, hs]
            exact htop
        · refine ⟨p, Or.inr ⟨?_, ?_⟩⟩
          · rw [show trailB (v ++ [.b]) = trailB v + 1 by simp [trailB],
              List.replicate_succ', ← List.cons_append, ← List.append_assoc, ← heq]
          · rw [completedMinB, List.foldl_append, hs]
            exact hfp
  obtain ⟨p, ⟨heq, htop⟩ | ⟨heq, hfp⟩⟩ := hdecomp w
  · conv_lhs => rw [heq]
    rw [f₄_replicate_b, htop, min_top_right]
  · conv_lhs => rw [heq]
    rw [f₄_append_a, f₄_replicate_b, hfp, min_comm]

/-- 4-state polynomially-ambiguous WA `W₄` over `ℕ_{min,+}` (Figure 1) computing `f₄`. -/
def W₄ : WeightedAutomaton (Fin 4) TwoLetter (MinTropical ENat) where
  init p := if p = 0 ∨ p = 1 then 1 else 0
  final q := if q = 2 ∨ q = 3 then 1 else 0
  trans c p q :=
    match c with
    | .a =>
      if (p = 0 ∧ (q = 0 ∨ q = 1)) ∨ ((p = 2 ∨ p = 3) ∧ q = 3) then 1 else 0
    | .b =>
      if (p = 0 ∧ q = 0) ∨ (p = 3 ∧ q = 3) then 1
      else if (p = 1 ∨ p = 2) ∧ q = 2 then MinTropical.trop 1
      else 0

theorem W₄_eval (w : List TwoLetter) : (W₄.eval w).untrop = f₄ w := by
  have hvec : ∀ u : List TwoLetter,
      Matrix.vecMul W₄.init (W₄.wordMatrix u) 0 = 1 ∧
      Matrix.vecMul W₄.init (W₄.wordMatrix u) 1 = (if trailB u = 0 then 1 else 0) ∧
      Matrix.vecMul W₄.init (W₄.wordMatrix u) 2 =
        (if trailB u = 0 then 0 else MinTropical.trop (trailB u : ENat)) ∧
      Matrix.vecMul W₄.init (W₄.wordMatrix u) 3 = MinTropical.trop (completedMinB u) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [W₄, trailB, completedMinB]
    | append_singleton u c ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have hfold_st : u.foldl (fun (st : ℕ × ENat) d ↦
          match d with
          | .b => (st.1 + 1, st.2)
          | .a => (0, if st.1 = 0 then st.2 else min (st.1 : ENat) st.2)) (0, ⊤) =
          (trailB u, completedMinB u) := by
        have h1' : ∀ (init : ℕ × ENat) (v : List TwoLetter),
            (v.foldl (fun (st : ℕ × ENat) d ↦
              match d with
              | .b => (st.1 + 1, st.2)
              | .a => (0, if st.1 = 0 then st.2 else min (st.1 : ENat) st.2)) init).1 =
            v.foldl (fun acc d ↦ match d with | .b => acc + 1 | .a => 0) init.1 := by
          intro init v; induction v generalizing init with
          | nil => rfl
          | cons d v ihv => cases d <;> exact ihv _
        exact Prod.ext (h1' (0, ⊤) u) rfl
      rw [WeightedAutomaton.wordMatrix_append, WeightedAutomaton.wordMatrix_singleton,
        ← Matrix.vecMul_vecMul]
      have hstep : ∀ (d : TwoLetter) (q : Fin 4),
          Matrix.vecMul (Matrix.vecMul W₄.init (W₄.wordMatrix u)) (W₄.trans d) q =
            Matrix.vecMul W₄.init (W₄.wordMatrix u) 0 * W₄.trans d 0 q +
            Matrix.vecMul W₄.init (W₄.wordMatrix u) 1 * W₄.trans d 1 q +
            Matrix.vecMul W₄.init (W₄.wordMatrix u) 2 * W₄.trans d 2 q +
            Matrix.vecMul W₄.init (W₄.wordMatrix u) 3 * W₄.trans d 3 q := by
        intro d q; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      cases c with
      | a =>
        have htr : trailB (u ++ [.a]) = 0 := by simp [trailB]
        have hcm : completedMinB (u ++ [.a]) =
            if trailB u = 0 then completedMinB u else min (trailB u : ENat) (completedMinB u) := by
          rw [completedMinB, List.foldl_append, hfold_st]; rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hstep, h0, h1, h2, h3]; simp [W₄]
        · rw [hstep, h0, h1, h2, h3, htr]; simp [W₄]
        · rw [hstep, h0, h1, h2, h3, htr]; simp [W₄]
        · rw [hstep, h0, h1, h2, h3, hcm]
          simp only [W₄, Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, or_true,
            true_or, and_self, ↓reduceIte, mul_zero, zero_add, mul_one]
          by_cases ht : trailB u = 0
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            apply MinTropical.untrop_injective
            simp [MinTropical.untrop_add]
      | b =>
        have htr : trailB (u ++ [.b]) = trailB u + 1 := by simp [trailB]
        have hcm : completedMinB (u ++ [.b]) = completedMinB u := by
          rw [completedMinB, List.foldl_append, hfold_st]; rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hstep, h0, h1, h2, h3]; simp [W₄]
        · rw [hstep, h0, h1, h2, h3, htr]; simp [W₄]
        · rw [hstep, h0, h1, h2, h3, htr]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, W₄, Fin.isValue,
            Fin.reduceEq, false_and, or_self, or_true, true_or, and_self, mul_zero, zero_add,
            add_zero]
          by_cases ht : trailB u = 0
          · simp [ht]
          · simp only [ht, ↓reduceIte, zero_mul, zero_add]
            apply MinTropical.untrop_injective
            simp only [MinTropical.untrop_mul, MinTropical.untrop_trop]
            rw [show (1 : ENat) = ((1 : ℕ) : ENat) from rfl]
            norm_cast
        · rw [hstep, h0, h1, h2, h3, hcm]; simp [W₄]
  rw [WeightedAutomaton.eval_eq_dotProduct, Matrix.dotProduct_mulVec]
  have hdot : dotProduct (Matrix.vecMul W₄.init (W₄.wordMatrix w)) W₄.final =
      Matrix.vecMul W₄.init (W₄.wordMatrix w) 0 * W₄.final 0 +
      Matrix.vecMul W₄.init (W₄.wordMatrix w) 1 * W₄.final 1 +
      Matrix.vecMul W₄.init (W₄.wordMatrix w) 2 * W₄.final 2 +
      Matrix.vecMul W₄.init (W₄.wordMatrix w) 3 * W₄.final 3 := by
    simp [dotProduct, Fin.sum_univ_four]
  rw [hdot, (hvec w).2.2.1, (hvec w).2.2.2, f₄_eq_min_completed_trail]
  simp only [W₄, Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
    mul_zero, zero_add, mul_one]
  by_cases ht : trailB w = 0
  · simp [ht]
  · simp [ht, MinTropical.untrop_add]

/-- **Example 2.5 (`ex:min-b-substrings`)**: `f₄` is polynomially-ambiguously recognisable over
`ℕ_{min,+}`. -/
theorem f₄_isPolynomiallyAmbiguousMinPlus : IsPolynomiallyAmbiguousMinPlus f₄ := by
  rw [isPolynomiallyAmbiguousMinPlus_iff]
  refine ⟨4, W₄, ?_, fun w ↦ (W₄_eval w).symm⟩
  refine isPolynomiallyAmbiguous_of_monotone W₄ fun c p q hne ↦ ?_
  fin_cases p <;> fin_cases q <;> cases c <;> simp [W₄] at hne ⊢

/-- **Example 4.3 (`ex:finite-min2`)**: `f₄` is not finite-min recognisable. -/
theorem f₄_not_isFiniteMinRecognisable : ¬ IsFiniteMinRecognisable f₄ := by
  intro hf
  obtain ⟨N, hNpos, hpump⟩ := pumping_finiteMin hf
  let M := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hMN : N ≤ M := le_max_left N 2
  let r : PumpingRep TwoLetter M :=
    { u := fun k ↦ if k.1 = 0 then [] else [.a]
      v := fun _ ↦ List.replicate M .b
      v_ne_nil := fun _ ↦ by simp [show M ≠ 0 by omega] }
  obtain ⟨ref, href⟩ := hpump r (fun _ ↦ by simp [r, hMN])
  have hfac : ∀ k : Fin M, ∃ a b d : ℕ, 1 ≤ b ∧ a + b + d = M ∧
      ref.x k = List.replicate a .b ∧ ref.y k = List.replicate b .b ∧
      ref.z k = List.replicate d .b :=
    fun k ↦ refine_replicate (ref.factor_eq k) (ref.y_ne_nil k)
  choose a b d hb habd hrx hry hrz using hfac
  let Lfn : Finset (Fin M) → ℕ → Fin M → ℕ := fun T i k ↦
    if k ∈ T then a k + i * b k + d k else M
  have hf4_pump : ∀ (T : Finset (Fin M)) (i : ℕ), 1 ≤ i →
      f₄ (ref.pumpWord T i) =
        (((Finset.univ : Finset (Fin M)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (Lfn T i) : ℕ) : ENat) := by
    intro T i hi
    rw [pumpWord_eq_assemble_factors]
    have hLpos : ∀ k : Fin M, 1 ≤ Lfn T i k := fun k ↦ by
      simp only [Lfn]; split_ifs <;> [nlinarith [hb k, habd k]; omega]
    have hseg : ∀ k : Fin M,
        ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k =
          List.replicate (Lfn T i k) .b := by
      intro k
      simp only [Lfn, hrx k, hry k, hrz k]
      split_ifs
      · rw [wordPow_replicate, ← List.replicate_add, ← List.replicate_add]
      · rw [← List.replicate_add, ← List.replicate_add, habd k]
    have hgen : ∀ (m : ℕ) (hm : 1 ≤ m) (L : Fin m → ℕ), (∀ k, 1 ≤ L k) →
        f₄ (PumpingRep.assemble (fun k : Fin (m + 1) ↦ if k.1 = 0 then [] else [.a])
          (fun k : Fin m ↦ List.replicate (L k) .b)) =
        (((Finset.univ : Finset (Fin m)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) L : ℕ) :
          ENat) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        intro L hLp
        cases m with
        | zero =>
          rw [PumpingRep.assemble_succ, PumpingRep.assemble_zero]
          simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, List.nil_append]
          have ha := f₄_append_a (List.replicate (L (Fin.last 0)) .b) []
          simp only [f₄_replicate_b, show L (Fin.last 0) ≠ 0 by have := hLp (Fin.last 0); omega,
            ↓reduceIte] at ha ⊢
          rw [ha, f₄_nil, min_top_right]
          simp
        | succ m' =>
          rw [PumpingRep.assemble_succ]
          have hlast_u : (if (Fin.last (m' + 2)).1 = 0 then ([] : List TwoLetter) else [.a]) =
              [.a] := by simp
          rw [hlast_u]
          have ha := f₄_append_a
            (PumpingRep.assemble (fun k : Fin (m' + 2) ↦ if k.castSucc.1 = 0 then [] else [.a])
              (fun k : Fin (m' + 1) ↦ List.replicate (L k.castSucc) .b) ++
              List.replicate (L (Fin.last (m' + 1))) .b) []
          rw [ha, f₄_nil, min_top_right]
          -- Peel the `.a` right before the last block via `PumpingRep.assemble_succ` on `m' + 1`.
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
          rw [hpref_a, f₄_append_a, f₄_replicate_b]
          simp only [show L (Fin.last (m' + 1)) ≠ 0 by have := hLp (Fin.last (m' + 1)); omega,
            ↓reduceIte]
          have hih := ih (by omega) (fun k : Fin (m' + 1) ↦ L k.castSucc) (fun k ↦ hLp k.castSucc)
          have hpref_eq :
              f₄ (PumpingRep.assemble
                (fun k : Fin (m' + 1) ↦ if k.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin m' ↦ List.replicate (L k.castSucc.castSucc) TwoLetter.b) ++
                List.replicate (L (Fin.last m').castSucc) TwoLetter.b) =
              f₄ (PumpingRep.assemble
                (fun k : Fin (m' + 2) ↦ if k.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin (m' + 1) ↦ List.replicate (L k.castSucc) TwoLetter.b)) := by
            have h1 : PumpingRep.assemble
                (fun k : Fin (m' + 2) ↦ if k.1 = 0 then [] else [TwoLetter.a])
                (fun k : Fin (m' + 1) ↦ List.replicate (L k.castSucc) TwoLetter.b) =
                (PumpingRep.assemble
                  (fun k : Fin (m' + 1) ↦ if k.1 = 0 then [] else [TwoLetter.a])
                  (fun k : Fin m' ↦ List.replicate (L k.castSucc.castSucc) TwoLetter.b) ++
                  List.replicate (L (Fin.last m').castSucc) TwoLetter.b) ++ [TwoLetter.a] := by
              rw [PumpingRep.assemble_succ]
              simp only [Fin.val_castSucc, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero,
                and_false, ↓reduceIte]
            rw [h1, f₄_append_a, f₄_nil, min_top_right]
          rw [hpref_eq, hih]
          have hinf_split :
              (Finset.univ : Finset (Fin (m' + 2))).inf'
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) L =
              min ((Finset.univ : Finset (Fin (m' + 1))).inf'
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun k ↦ L k.castSucc))
                (L (Fin.last (m' + 1))) := by
            apply le_antisymm
            · apply le_min
              · refine Finset.le_inf' _ _ fun k _ ↦ Finset.inf'_le L (Finset.mem_univ k.castSucc)
              · exact Finset.inf'_le L (Finset.mem_univ (Fin.last (m' + 1)))
            · refine Finset.le_inf' _ _ fun k _ ↦ ?_
              refine Fin.lastCases ?_ ?_ k
              · exact min_le_right _ _
              · intro k'
                exact le_trans (min_le_left _ _)
                  (Finset.inf'_le (fun j ↦ L j.castSucc) (Finset.mem_univ k'))
          rw [hinf_split]
          rcases le_total
            ((Finset.univ : Finset (Fin (m' + 1))).inf'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun k ↦ L k.castSucc))
            (L (Fin.last (m' + 1))) with h | h
          · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
          · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]
    have hfn : (fun k : Fin M ↦
        ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k) =
        (fun k : Fin M ↦ List.replicate (Lfn T i k) .b) := funext hseg
    rw [hfn]
    exact hgen M (by omega) (Lfn T i) hLpos
  let S : Fin M → Finset (Fin M) := fun j ↦ Finset.univ.erase j
  have hSne : ∀ j : Fin M, (S j).Nonempty := fun j ↦ by
    have hcard : (S j).card = M - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ j)]
    exact Finset.card_pos.mp (by omega)
  have hSinj : Function.Injective S := by
    intro j₁ j₂ heq
    by_contra hne
    have hmem : j₁ ∈ S j₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
    rw [← heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  rcases href S hMN hSne hSinj with ⟨j, i₀, hstrict⟩ | ⟨j₁, j₂, hne, i₀, hconst⟩
  · -- Contradiction: `f₄(w(S j, i)) = M` is constant for all `i ≥ 1`.
    have hval_Sj : ∀ i ≥ 1, f₄ (ref.pumpWord (S j) i) = (M : ENat) := by
      intro i hi
      rw [hf4_pump (S j) i hi]
      congr 1
      apply le_antisymm
      · refine le_trans (Finset.inf'_le (Lfn (S j) i) (Finset.mem_univ j)) ?_
        simp [Lfn, S]
      · refine Finset.le_inf' _ _ fun k _ ↦ ?_
        simp only [Lfn]; split_ifs
        · nlinarith [hb k, habd k]
        · exact le_rfl
    let i := max i₀ 1
    have hlt := hstrict i (le_max_left _ _)
    rw [hval_Sj i (le_max_right _ _), hval_Sj (i + 1) (by omega)] at hlt
    exact lt_irrefl _ hlt
  · -- Contradiction: `S j₁ ∪ S j₂ = Finset.univ`, so every block strictly increases.
    have hunion : S j₁ ∪ S j₂ = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, iff_true, S]
      by_cases h : k = j₁
      · exact Or.inr (h ▸ hne)
      · exact Or.inl h
    let i := max i₀ 1
    have heq := hconst i (le_max_left _ _)
    rw [hunion, hf4_pump Finset.univ i (le_max_right _ _),
      hf4_pump Finset.univ (i + 1) (by omega)] at heq
    norm_cast at heq
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (Fin M)))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (Lfn Finset.univ (i + 1))
    have hle1 := Finset.inf'_le (Lfn Finset.univ i) (Finset.mem_univ k₀)
    have hstrictk : Lfn Finset.univ i k₀ < Lfn Finset.univ (i + 1) k₀ := by
      simp only [Lfn, Finset.mem_univ, ↓reduceIte]
      nlinarith [hb k₀]
    omega

/-- **Example 4.3 (`ex:finite-min2`)**: `f₄` is not finite-ambiguously recognisable over
`ℕ_{min,+}`. -/
theorem f₄_not_isFinitelyAmbiguousMinPlus : ¬ IsFinitelyAmbiguousMinPlus f₄ :=
  fun h ↦ f₄_not_isFiniteMinRecognisable (finitelyAmbiguous_minPlus_isFiniteMin h)

end ExampleF4

section ExampleF5AndF6

/-- Natural-number value `f₅(w) = ∑ᵢ min(|wᵢ|_a, |wᵢ|_b)` across `#`-separated segments. -/
def f₅Nat (w : List ThreeLetter) : ℕ :=
  ((splitHash w).map fun seg ↦ min (seg.count .a) (seg.count .b)).sum

/-- **Example 2.6 (`ex:no-poly-ambiguous`)**: `f₅ : {a, b, #}* → ℕ ∪ {+∞}`. -/
def f₅ (w : List ThreeLetter) : ENat := (f₅Nat w : ENat)

private theorem untrop_list_prod_minTropical (l : List (MinTropical ENat)) :
    l.prod.untrop = (l.map MinTropical.untrop).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [MinTropical.untrop_mul, ih]

/-- **Example 2.6 (`ex:no-poly-ambiguous`)**: `f₅` is recognisable over `ℕ_{min,+}`. -/
theorem f₅_isRecognisableMinPlus : IsRecognisableMinPlus f₅ := by
  rw [isRecognisableMinPlus_iff]
  refine ⟨2, hashIter W₂, fun w ↦ ?_⟩
  rw [eval_hashIter, untrop_list_prod_minTropical, List.map_map]
  simp only [Function.comp_def, W₂_eval, f₂_eq_min_count, f₅, f₅Nat, Nat.cast_list_sum,
    List.map_map]

/-- **Example 5.2 (`ex:polynomial`)**: `f₅` is not polynomially-ambiguously recognisable over
`ℕ_{min,+}`. -/
theorem f₅_not_isPolynomiallyAmbiguousMinPlus : ¬ IsPolynomiallyAmbiguousMinPlus f₅ := by
  intro hf
  obtain ⟨N, φ, hNpos, hpump⟩ := pumping_polyAmbiguous_minPlus hf
  let m := max (φ 2) 1
  have hm1 : 1 ≤ m := le_max_right _ _
  let r : PumpingRep ThreeLetter (2 * m) :=
    { u := fun k ↦ if k.1 = 0 ∨ k.1 = 2 * m then [] else if k.1 % 2 = 1 then [] else [.hash]
      v := fun k ↦ if k.1 % 2 = 0 then List.replicate N .a else List.replicate N .b
      v_ne_nil := fun k ↦ by split_ifs <;> simp [show N ≠ 0 by omega] }
  obtain ⟨ref, href⟩ := hpump r (fun k ↦ by simp only [r]; split_ifs <;> simp)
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
  let Lfn : Finset (Fin (2 * m)) → ℕ → Fin (2 * m) → ℕ := fun T i k ↦
    if k ∈ T then a k + i * b k + d k else N
  have hf5_pump : ∀ (T : Finset (Fin (2 * m))) (i : ℕ),
      f₅Nat (ref.pumpWord T i) =
        ∑ j : Fin m, min (Lfn T i ⟨2 * j.1, by omega⟩) (Lfn T i ⟨2 * j.1 + 1, by omega⟩) := by
    intro T i
    rw [pumpWord_eq_assemble_factors]
    let seg : Fin (2 * m) → List TwoLetter := fun k ↦
      List.replicate (Lfn T i k) (if k.1 % 2 = 0 then .a else .b)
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
    simp only [f₅Nat, splitHash_joinHash hm1, List.map_ofFn, List.sum_ofFn, List.append_nil,
      Function.comp_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : (2 * j.1) % 2 = 0 := by omega
    have hab_eq : (TwoLetter.a == TwoLetter.b) = false := rfl
    have hba_eq : (TwoLetter.b == TwoLetter.a) = false := rfl
    simp [seg, hev, List.count_replicate, hab_eq, hba_eq]
  let S : Fin m → Finset (Fin (2 * m)) := fun j ↦ {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
  obtain ⟨hPart, hMax⟩ := paired_partition m hm1
  have hm_ge : φ (maxBlockSize S) ≤ m := by rw [hMax]; exact le_max_left _ _
  rcases href S hPart hm_ge with ⟨j, i₀, hconst⟩ | ⟨T, hTsel, i₀, hstrict⟩
  · -- Contradiction: `S j` pumps both `a` and `b` in segment `j`, strictly increasing `f₅`.
    let i := max i₀ 1
    have heq := hconst i (le_max_left _ _)
    simp only [f₅, hf5_pump] at heq
    norm_cast at heq
    have hle_all : ∀ l : Fin m,
        min (Lfn (S j) i ⟨2 * l.1, by omega⟩) (Lfn (S j) i ⟨2 * l.1 + 1, by omega⟩) ≤
        min (Lfn (S j) (i + 1) ⟨2 * l.1, by omega⟩)
          (Lfn (S j) (i + 1) ⟨2 * l.1 + 1, by omega⟩) := by
      intro l
      refine min_le_min ?_ ?_
      · simp only [Lfn]; split_ifs <;> [nlinarith [hb ⟨2 * l.1, by omega⟩]; exact le_rfl]
      · simp only [Lfn]; split_ifs <;> [nlinarith [hb ⟨2 * l.1 + 1, by omega⟩]; exact le_rfl]
    have hlt_j :
        min (Lfn (S j) i ⟨2 * j.1, by omega⟩) (Lfn (S j) i ⟨2 * j.1 + 1, by omega⟩) <
        min (Lfn (S j) (i + 1) ⟨2 * j.1, by omega⟩)
          (Lfn (S j) (i + 1) ⟨2 * j.1 + 1, by omega⟩) := by
      have hm1' : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ S j := by simp [S]
      have hm2' : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∈ S j := by simp [S]
      simp only [Lfn, hm1', hm2', ↓reduceIte]
      have h1 : a ⟨2 * j.1, by omega⟩ + i * b ⟨2 * j.1, by omega⟩ + d ⟨2 * j.1, by omega⟩ <
          a ⟨2 * j.1, by omega⟩ + (i + 1) * b ⟨2 * j.1, by omega⟩ + d ⟨2 * j.1, by omega⟩ := by
        nlinarith [hb ⟨2 * j.1, by omega⟩]
      let k2 : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
      have h2 : a k2 + i * b k2 + d k2 < a k2 + (i + 1) * b k2 + d k2 := by
        nlinarith [hb k2]
      dsimp only [k2] at h2
      omega
    have hsum_lt := Finset.sum_lt_sum (fun l _ ↦ hle_all l) ⟨j, Finset.mem_univ j, hlt_j⟩
    omega
  · -- Contradiction: any selection set `T` pumps one of `{2j, 2j+1}`, so `f₅` is constant `m * N`.
    have hval_T : ∀ i ≥ 1, f₅Nat (ref.pumpWord T i) = m * N := by
      intro i hi
      rw [hf5_pump]
      have hseg_N : ∀ j : Fin m,
          min (Lfn T i ⟨2 * j.1, by omega⟩) (Lfn T i ⟨2 * j.1 + 1, by omega⟩) = N := by
        intro j
        have hcard1 := (isSelectionSet_iff S T).mp hTsel j
        have hge : ∀ k : Fin (2 * m), N ≤ Lfn T i k := fun k ↦ by
          simp only [Lfn]; split_ifs <;> [nlinarith [hb k, habd k]; exact le_rfl]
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
        by_cases h1 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ T
        · have h2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∉ T := fun h2 ↦ hnot_both ⟨h1, h2⟩
          have hR : Lfn T i ⟨2 * j.1 + 1, by omega⟩ = N := by simp [Lfn, h2]
          rw [hR, min_eq_right (hge _)]
        · have hL : Lfn T i ⟨2 * j.1, by omega⟩ = N := by simp [Lfn, h1]
          rw [hL, min_eq_left (hge _)]
      simp [hseg_N]
    let i := max i₀ 1
    have hlt := hstrict i (le_max_left _ _)
    simp only [f₅] at hlt
    rw [hval_T i (le_max_right _ _), hval_T (i + 1) (by omega)] at hlt
    exact lt_irrefl _ hlt

/-- **Example 5.3 (`ex:polynomial2`)**: `f₆(w) = ∑ᵢ f₄(wᵢ)` sums the shortest `b`-block length
across `#`-separated segments. -/
noncomputable def f₆ (w : List ThreeLetter) : ENat := ((splitHash w).map f₄).sum

/-- **Example 5.3 (`ex:polynomial2`)**: `f₆` is recognisable over `ℕ_{min,+}`. -/
theorem f₆_isRecognisableMinPlus : IsRecognisableMinPlus f₆ := by
  rw [isRecognisableMinPlus_iff]
  refine ⟨4, hashIter W₄, fun w ↦ ?_⟩
  rw [eval_hashIter, untrop_list_prod_minTropical, List.map_map]
  simp only [Function.comp_def, W₄_eval, f₆]

/-- **Example 5.3 (`ex:polynomial2`)**: `f₆` is not polynomially-ambiguously recognisable over
`ℕ_{min,+}`. -/
theorem f₆_not_isPolynomiallyAmbiguousMinPlus : ¬ IsPolynomiallyAmbiguousMinPlus f₆ := by
  intro hf
  obtain ⟨N, φ, hNpos, hpump⟩ := pumping_polyAmbiguous_minPlus hf
  let m := max (φ 2) 1
  have hm1 : 1 ≤ m := le_max_right _ _
  let r : PumpingRep ThreeLetter (2 * m) :=
    { u := fun k ↦ if k.1 = 0 ∨ k.1 = 2 * m then [] else if k.1 % 2 = 1 then [.a] else [.hash]
      v := fun _ ↦ List.replicate N .b
      v_ne_nil := fun _ ↦ by simp [show N ≠ 0 by omega] }
  obtain ⟨ref, href⟩ := hpump r (fun _ ↦ by simp [r])
  have hfac : ∀ k : Fin (2 * m), ∃ a b d : ℕ, 1 ≤ b ∧ a + b + d = N ∧
      ref.x k = List.replicate a .b ∧ ref.y k = List.replicate b .b ∧
      ref.z k = List.replicate d .b :=
    fun k ↦ refine_replicate (ref.factor_eq k) (ref.y_ne_nil k)
  choose a b d hb habd hrx hry hrz using hfac
  let Lfn : Finset (Fin (2 * m)) → ℕ → Fin (2 * m) → ℕ := fun T i k ↦
    if k ∈ T then a k + i * b k + d k else N
  have hf6_pump : ∀ (T : Finset (Fin (2 * m))) (i : ℕ), 1 ≤ i →
      f₆ (ref.pumpWord T i) =
        ((∑ j : Fin m, min (Lfn T i ⟨2 * j.1, by omega⟩) (Lfn T i ⟨2 * j.1 + 1, by omega⟩) : ℕ) :
          ENat) := by
    intro T i hi
    rw [pumpWord_eq_assemble_factors]
    let seg : Fin (2 * m) → List TwoLetter := fun k ↦ List.replicate (Lfn T i k) .b
    have hseg_eq : (fun k : Fin (2 * m) ↦
        ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k) =
        (fun k : Fin (2 * m) ↦ (seg k).map TwoLetter.toThree) := by
      funext k
      simp only [seg, Lfn, hrx k, hry k, hrz k]
      by_cases hT : k ∈ T
      · simp only [hT, ↓reduceIte, List.map_replicate, TwoLetter.toThree_b]
        rw [wordPow_replicate, ← List.replicate_add, ← List.replicate_add]
      · simp only [hT, ↓reduceIte, List.map_replicate, TwoLetter.toThree_b]
        rw [← List.replicate_add, ← List.replicate_add, habd k]
    rw [hseg_eq]
    have hu_eq : r.u = (fun k : Fin (2 * m + 1) ↦
        if k.1 = 0 ∨ k.1 = 2 * m then []
        else if k.1 % 2 = 1 then ([TwoLetter.a]).map TwoLetter.toThree
        else [.hash]) := by funext k; simp [r]
    rw [hu_eq, assemble_paired_hash hm1 [.a] seg]
    simp only [f₆, splitHash_joinHash hm1, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos1 : Lfn T i ⟨2 * j.1, by omega⟩ ≠ 0 := by
      simp only [Lfn]; split_ifs <;> [nlinarith [hb ⟨2 * j.1, by omega⟩]; omega]
    have hpos2 : Lfn T i ⟨2 * j.1 + 1, by omega⟩ ≠ 0 := by
      simp only [Lfn]; split_ifs <;> [nlinarith [hb ⟨2 * j.1 + 1, by omega⟩]; omega]
    rw [List.append_assoc, List.singleton_append, f₄_append_a, f₄_replicate_b, f₄_replicate_b]
    simp only [hpos1, hpos2, ↓reduceIte]
    rcases le_total (Lfn T i ⟨2 * j.1, by omega⟩) (Lfn T i ⟨2 * j.1 + 1, by omega⟩) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
    · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]
  let S : Fin m → Finset (Fin (2 * m)) := fun j ↦ {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
  obtain ⟨hPart, hMax⟩ := paired_partition m hm1
  have hm_ge : φ (maxBlockSize S) ≤ m := by rw [hMax]; exact le_max_left _ _
  rcases href S hPart hm_ge with ⟨j, i₀, hconst⟩ | ⟨T, hTsel, i₀, hstrict⟩
  · let i := max i₀ 1
    have heq := hconst i (le_max_left _ _)
    rw [hf6_pump (S j) i (le_max_right _ _), hf6_pump (S j) (i + 1) (by omega)] at heq
    norm_cast at heq
    have hle_all : ∀ l : Fin m,
        min (Lfn (S j) i ⟨2 * l.1, by omega⟩) (Lfn (S j) i ⟨2 * l.1 + 1, by omega⟩) ≤
        min (Lfn (S j) (i + 1) ⟨2 * l.1, by omega⟩)
          (Lfn (S j) (i + 1) ⟨2 * l.1 + 1, by omega⟩) := by
      intro l
      refine min_le_min ?_ ?_
      · simp only [Lfn]; split_ifs <;> [nlinarith [hb ⟨2 * l.1, by omega⟩]; exact le_rfl]
      · simp only [Lfn]; split_ifs <;> [nlinarith [hb ⟨2 * l.1 + 1, by omega⟩]; exact le_rfl]
    have hlt_j :
        min (Lfn (S j) i ⟨2 * j.1, by omega⟩) (Lfn (S j) i ⟨2 * j.1 + 1, by omega⟩) <
        min (Lfn (S j) (i + 1) ⟨2 * j.1, by omega⟩)
          (Lfn (S j) (i + 1) ⟨2 * j.1 + 1, by omega⟩) := by
      have hm1' : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ S j := by simp [S]
      have hm2' : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∈ S j := by simp [S]
      simp only [Lfn, hm1', hm2', ↓reduceIte]
      have h1 : a ⟨2 * j.1, by omega⟩ + i * b ⟨2 * j.1, by omega⟩ + d ⟨2 * j.1, by omega⟩ <
          a ⟨2 * j.1, by omega⟩ + (i + 1) * b ⟨2 * j.1, by omega⟩ + d ⟨2 * j.1, by omega⟩ := by
        nlinarith [hb ⟨2 * j.1, by omega⟩]
      let k2 : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
      have h2 : a k2 + i * b k2 + d k2 < a k2 + (i + 1) * b k2 + d k2 := by
        nlinarith [hb k2]
      dsimp only [k2] at h2
      omega
    have hsum_lt := Finset.sum_lt_sum (fun l _ ↦ hle_all l) ⟨j, Finset.mem_univ j, hlt_j⟩
    omega
  · have hval_T : ∀ i ≥ 1, f₆ (ref.pumpWord T i) = ((m * N : ℕ) : ENat) := by
      intro i hi
      rw [hf6_pump T i hi]
      congr 1
      have hseg_N : ∀ j : Fin m,
          min (Lfn T i ⟨2 * j.1, by omega⟩) (Lfn T i ⟨2 * j.1 + 1, by omega⟩) = N := by
        intro j
        have hcard1 := (isSelectionSet_iff S T).mp hTsel j
        have hge : ∀ k : Fin (2 * m), N ≤ Lfn T i k := fun k ↦ by
          simp only [Lfn]; split_ifs <;> [nlinarith [hb k, habd k]; exact le_rfl]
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
        by_cases h1 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ∈ T
        · have h2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ∉ T := fun h2 ↦ hnot_both ⟨h1, h2⟩
          have hR : Lfn T i ⟨2 * j.1 + 1, by omega⟩ = N := by simp [Lfn, h2]
          rw [hR, min_eq_right (hge _)]
        · have hL : Lfn T i ⟨2 * j.1, by omega⟩ = N := by simp [Lfn, h1]
          rw [hL, min_eq_left (hge _)]
      simp [hseg_N]
    let i := max i₀ 1
    have hlt := hstrict i (le_max_left _ _)
    rw [hval_T i (le_max_right _ _), hval_T (i + 1) (by omega)] at hlt
    exact lt_irrefl _ hlt

end ExampleF5AndF6

section StrictHierarchyMinPlus

/-- **Section 7 (Strict Hierarchy over `ℕ_{min,+}`)**:
The ambiguity classes over the min-plus semiring form a strict hierarchy
`U-WA ⊊ FA-WA ⊊ PA-WA ⊊ WA` (and `U-WA ⊊ ℕ_{+,×}` via `expTwo`), with all inclusions and
separating witnesses proved unconditionally. -/
theorem strict_hierarchy_minPlus :
    (∀ {α : Type*} (f : List α → ENat), IsUnambiguousMinPlus f → IsFinitelyAmbiguousMinPlus f) ∧
    (∀ {α : Type*} (f : List α → ENat),
      IsFinitelyAmbiguousMinPlus f → IsPolynomiallyAmbiguousMinPlus f) ∧
    (∀ {α : Type*} (f : List α → ENat),
      IsPolynomiallyAmbiguousMinPlus f → IsRecognisableMinPlus f) ∧
    (∃ f : List TwoLetter → ENat, IsFinitelyAmbiguousMinPlus f ∧ ¬ IsUnambiguousMinPlus f) ∧
    (∃ f : List TwoLetter → ENat,
      IsPolynomiallyAmbiguousMinPlus f ∧ ¬ IsFinitelyAmbiguousMinPlus f) ∧
    (∃ f : List ThreeLetter → ENat,
      IsRecognisableMinPlus f ∧ ¬ IsPolynomiallyAmbiguousMinPlus f) ∧
    (∀ {α : Type*} (f : List α → ENat), IsUnambiguousMinPlus f → IsRecognisableNatInf f) ∧
    (∃ f : List TwoLetter → ENat, IsRecognisableNatInf f ∧ ¬ IsRecognisableMinPlus f) :=
  ⟨fun _ h ↦ h.isFinitelyAmbiguousMinPlus,
   fun _ h ↦ h.isPolynomiallyAmbiguousMinPlus,
   fun _ h ↦ h.isRecognisableMinPlus,
   ⟨f₂, f₂_isFinitelyAmbiguousMinPlus, f₂_not_isUnambiguousMinPlus⟩,
   ⟨f₃, f₃_isPolynomiallyAmbiguousMinPlus, f₃_not_isFinitelyAmbiguousMinPlus⟩,
   ⟨f₅, f₅_isRecognisableMinPlus, f₅_not_isPolynomiallyAmbiguousMinPlus⟩,
   fun _ h ↦ unambiguous_minPlus_isRecognisableNatInf h,
   ⟨expTwo, expTwo_isRecognisableNatInf, expTwo_not_isRecognisableMinPlus⟩⟩

end StrictHierarchyMinPlus

end Papers.arxiv_2001_06272
