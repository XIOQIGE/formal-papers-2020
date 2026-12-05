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


public import Papers.arxiv_2001_06272.ExampleUtils
public import Papers.arxiv_2001_06272.Decomposition
public import Papers.arxiv_2001_06272.NatSemiring
public import Papers.arxiv_2001_06272.FiniteMin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples `f₁`, `f₂`, and `f₃` over `ℕ_{+,×}` and `ℕ_{min,+}`

Formalizes Examples 2.2, 2.3, 2.4, 3.2, 3.3, and 4.2 of arXiv:2001.06272.

## Main definitions

* `suffixA`, `f₁`: longest suffix of `a`'s (`ex:in_unambiguous`).
* `f₂`, `W₂`: `min(|w|_a, |w|_b)` (`ex:min-letter`).
* `f₃Nat`, `f₃`: `min_i (|w[0..i)|_a + |w[i..n)|_b)` (`ex:min-a_to_b`).

## Main results

* `f₁_isUnambiguousMinPlus`, `f₁_isRecognisableNatInf`, `f₁_pumping_example`.
* `f₂_isFinitelyAmbiguousMinPlus`, `f₂_not_isRecognisableNatInf`, `f₂_not_isUnambiguousMinPlus`.
* `f₃_isPolynomiallyAmbiguousMinPlus`, `f₃_not_isFiniteMinRecognisable`,
  `f₃_not_isFinitelyAmbiguousMinPlus`.
-/

public section

namespace Papers.arxiv_2001_06272

section ExampleF1

/-- Length of the longest suffix of `a`'s in a word over `{a, b}`. -/
def suffixA (w : List TwoLetter) : ℕ :=
  w.foldl (fun acc c ↦ match c with | .a => acc + 1 | .b => 0) 0

@[simp]
theorem suffixA_nil : suffixA [] = 0 := by rfl

theorem suffixA_concat_a (w : List TwoLetter) : suffixA (w ++ [.a]) = suffixA w + 1 := by
  simp [suffixA]

theorem suffixA_concat_b (w : List TwoLetter) : suffixA (w ++ [.b]) = 0 := by
  simp [suffixA]

theorem suffixA_append (u v : List TwoLetter) :
    suffixA (u ++ v) = if .b ∈ v then suffixA v else suffixA u + v.length := by
  induction v using List.reverseRecOn with
  | nil => simp [suffixA]
  | append_singleton v c ih =>
    cases c with
    | a =>
      rw [← List.append_assoc, suffixA_concat_a, suffixA_concat_a, ih]
      simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false, List.length_append,
        List.length_singleton]
      split_ifs <;> omega
    | b =>
      rw [← List.append_assoc, suffixA_concat_b, suffixA_concat_b]
      simp

/-- **Example 2.2 (`ex:in_unambiguous`)**: `f₁(w)` outputs the length of the longest suffix of
`a`'s for `w ≠ ε`, and `+∞` for `w = ε`. -/
def f₁ (w : List TwoLetter) : ENat :=
  if w = [] then ⊤ else (suffixA w : ENat)

/-- 3-state unambiguous weighted automaton over `ℕ_{min,+}` computing `f₁`:
state `0` reads prefixes up to the last `b`, state `1` is the initial state for all-`a` words,
and state `2` accepts after reading at least one letter in the final suffix of `a`'s. -/
private def W₁ : WeightedAutomaton (Fin 3) TwoLetter (MinTropical ENat) where
  init p := if p = 0 ∨ p = 1 then 1 else 0
  final q := if q = 2 then 1 else 0
  trans c p q :=
    match c with
    | .a =>
      if p = 0 ∧ q = 0 then 1
      else if (p = 1 ∨ p = 2) ∧ q = 2 then MinTropical.trop 1
      else 0
    | .b =>
      if p = 0 ∧ (q = 0 ∨ q = 2) then 1 else 0

/-- **Example 2.2 (`ex:in_unambiguous`)**: `f₁` is unambiguously recognisable over `ℕ_{min,+}`. -/
theorem f₁_isUnambiguousMinPlus : IsUnambiguousMinPlus f₁ := by
  classical
  rw [isUnambiguousMinPlus_iff]
  refine ⟨3, W₁, ?_, ?_⟩
  · -- Unambiguity: backwards determinism determines the entire accepting run uniquely.
    rw [WeightedAutomaton.isUnambiguous_iff]
    intro w
    refine Finset.card_le_one.mpr fun π₁ h₁ π₂ h₂ ↦ ?_
    obtain ⟨hI1, hP1, hF1⟩ := (WeightedAutomaton.isAcceptingRun_iff W₁ w π₁).mp
      ((WeightedAutomaton.mem_acceptingRuns W₁ w π₁).mp h₁)
    obtain ⟨hI2, hP2, hF2⟩ := (WeightedAutomaton.isAcceptingRun_iff W₁ w π₂).mp
      ((WeightedAutomaton.mem_acceptingRuns W₁ w π₂).mp h₂)
    have hS1 := (WeightedAutomaton.isPath_iff W₁ w π₁).mp hP1
    have hS2 := (WeightedAutomaton.isPath_iff W₁ w π₂).mp hP2
    have hlast1 : π₁ (Fin.last w.length) = 2 := by
      by_contra h; exact hF1 (by simp [W₁, h])
    have hlast2 : π₂ (Fin.last w.length) = 2 := by
      by_contra h; exact hF2 (by simp [W₁, h])
    -- Backward induction from `Fin.last w.length` down to `0`.
    have hback : ∀ (d : ℕ) (hd : d ≤ w.length),
        π₁ ⟨w.length - d, by omega⟩ = π₂ ⟨w.length - d, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        have hl : (⟨w.length - 0, by omega⟩ : Fin (w.length + 1)) = Fin.last w.length := by
          ext; simp
        rw [hl, hlast1, hlast2]
      | succ d ih =>
        intro hd
        have heq_next := ih (by omega)
        let idx : Fin w.length := ⟨w.length - (d + 1), by omega⟩
        have hc : idx.castSucc = ⟨w.length - (d + 1), by omega⟩ := rfl
        have hs : idx.succ = ⟨w.length - d, by omega⟩ := by ext; simp [idx]; omega
        have ht1 := hS1 idx
        have ht2 := hS2 idx
        rw [hc, hs] at ht1 ht2
        rw [← heq_next] at ht2
        cases hch : w.get idx with
        | a =>
          rw [hch] at ht1 ht2
          simp only [W₁] at ht1 ht2
          by_cases hq0 : π₁ ⟨w.length - d, by omega⟩ = 0
          · have hp1 : π₁ ⟨w.length - (d + 1), by omega⟩ = 0 := by
              by_contra h; simp [hq0, h] at ht1
            have hp2 : π₂ ⟨w.length - (d + 1), by omega⟩ = 0 := by
              by_contra h; simp [hq0, h] at ht2
            rw [hp1, hp2]
          · have hq2 : π₁ ⟨w.length - d, by omega⟩ = 2 := by
              by_contra h; simp [hq0, h] at ht1
            have hp1_12 : π₁ ⟨w.length - (d + 1), by omega⟩ = 1 ∨
                π₁ ⟨w.length - (d + 1), by omega⟩ = 2 := by
              by_contra h; push Not at h; simp [hq2, h.1, h.2] at ht1
            have hp2_12 : π₂ ⟨w.length - (d + 1), by omega⟩ = 1 ∨
                π₂ ⟨w.length - (d + 1), by omega⟩ = 2 := by
              by_contra h; push Not at h; simp [hq2, h.1, h.2] at ht2
            by_cases h0 : w.length - (d + 1) = 0
            · have hz : (⟨w.length - (d + 1), by omega⟩ : Fin (w.length + 1)) = 0 := Fin.ext h0
              rw [hz] at hp1_12 hp2_12 ⊢
              have hne1 : π₁ 0 ≠ 2 := fun h ↦ hI1 (by simp [W₁, h])
              have hne2 : π₂ 0 ≠ 2 := fun h ↦ hI2 (by simp [W₁, h])
              rcases hp1_12 with h1 | h1
              · rcases hp2_12 with h2 | h2
                · rw [h1, h2]
                · exact absurd h2 hne2
              · exact absurd h1 hne1
            · -- Previous step exists, and no transition lands in state `1`.
              have hno_in1 : ∀ (π : Fin (w.length + 1) → Fin 3),
                  (∀ i : Fin w.length, W₁.trans (w.get i) (π i.castSucc) (π i.succ) ≠ 0) →
                  π ⟨w.length - (d + 1), by omega⟩ ≠ 1 := by
                intro π hS h1eq
                let pidx : Fin w.length := ⟨w.length - (d + 1) - 1, by omega⟩
                have hps : pidx.succ = ⟨w.length - (d + 1), by omega⟩ := by
                  ext; simp [pidx]; omega
                have hst := hS pidx
                rw [hps, h1eq] at hst
                cases hch' : w.get pidx <;> (rw [hch'] at hst; simp [W₁] at hst)
              have hne1 := hno_in1 π₁ hS1
              have hne2 := hno_in1 π₂ hS2
              rcases hp1_12 with h1 | h1
              · exact absurd h1 hne1
              · rcases hp2_12 with h2 | h2
                · exact absurd h2 hne2
                · rw [h1, h2]
        | b =>
          rw [hch] at ht1 ht2
          simp only [W₁] at ht1 ht2
          have hp1 : π₁ ⟨w.length - (d + 1), by omega⟩ = 0 := by
            by_contra h; simp [h] at ht1
          have hp2 : π₂ ⟨w.length - (d + 1), by omega⟩ = 0 := by
            by_contra h; simp [h] at ht2
          rw [hp1, hp2]
    funext i
    have hi := hback (w.length - i.1) (by omega)
    have hidx : (⟨w.length - (w.length - i.1), by omega⟩ : Fin (w.length + 1)) = i := by
      ext; simp; omega
    simpa [hidx] using hi
  · -- Exact evaluation via left vector invariant `vecMul W₁.init (W₁.wordMatrix w)`.
    have hvec : ∀ w : List TwoLetter,
        Matrix.vecMul W₁.init (W₁.wordMatrix w) 0 = 1 ∧
        Matrix.vecMul W₁.init (W₁.wordMatrix w) 1 = (if w = [] then 1 else 0) ∧
        Matrix.vecMul W₁.init (W₁.wordMatrix w) 2 =
          (if w = [] then 0 else MinTropical.trop (suffixA w : ENat)) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => simp [W₁]
      | append_singleton w c ih =>
        obtain ⟨h0, h1, h2⟩ := ih
        rw [WeightedAutomaton.wordMatrix_append, WeightedAutomaton.wordMatrix_singleton,
          ← Matrix.vecMul_vecMul]
        have hstep : ∀ (d : TwoLetter) (q : Fin 3),
            Matrix.vecMul (Matrix.vecMul W₁.init (W₁.wordMatrix w)) (W₁.trans d) q =
              Matrix.vecMul W₁.init (W₁.wordMatrix w) 0 * W₁.trans d 0 q +
              Matrix.vecMul W₁.init (W₁.wordMatrix w) 1 * W₁.trans d 1 q +
              Matrix.vecMul W₁.init (W₁.wordMatrix w) 2 * W₁.trans d 2 q := by
          intro d q
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
        cases c with
        | a =>
          refine ⟨?_, ?_, ?_⟩
          · rw [hstep, h0, h1, h2]; simp [W₁]
          · rw [hstep, h0, h1, h2]; simp [W₁]
          · rw [hstep, h0, h1, h2]
            have hne_a : w ++ [TwoLetter.a] ≠ [] := by simp
            simp only [W₁, hne_a, ↓reduceIte, suffixA_concat_a, mul_zero, zero_add,
              Fin.isValue, Fin.reduceEq, and_false, or_false, or_true, and_true]
            by_cases hw : w = []
            · subst hw
              simp [suffixA]
            · simp only [hw, ↓reduceIte, zero_mul, zero_add]
              apply MinTropical.untrop_injective
              rw [MinTropical.untrop_mul, MinTropical.untrop_trop, MinTropical.untrop_trop,
                MinTropical.untrop_trop, show (1 : ENat) = ((1 : ℕ) : ENat) from rfl]
              norm_cast
        | b =>
          refine ⟨?_, ?_, ?_⟩
          · rw [hstep, h0, h1, h2]; simp [W₁]
          · rw [hstep, h0, h1, h2]; simp [W₁]
          · rw [hstep, h0, h1, h2]
            simp [W₁, suffixA_concat_b]
    intro w
    rw [WeightedAutomaton.eval_eq_dotProduct, Matrix.dotProduct_mulVec]
    have hdot : dotProduct (Matrix.vecMul W₁.init (W₁.wordMatrix w)) W₁.final =
        Matrix.vecMul W₁.init (W₁.wordMatrix w) 0 * W₁.final 0 +
        Matrix.vecMul W₁.init (W₁.wordMatrix w) 1 * W₁.final 1 +
        Matrix.vecMul W₁.init (W₁.wordMatrix w) 2 * W₁.final 2 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hdot, (hvec w).2.2]
    simp only [W₁, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, mul_one]
    by_cases hw : w = [] <;> simp [f₁, hw]

/-- **Example 2.2 (`ex:in_unambiguous`)**: `f₁` is recognisable over `ℕ_{+,×}`. -/
theorem f₁_isRecognisableNatInf : IsRecognisableNatInf f₁ :=
  unambiguous_minPlus_isRecognisableNatInf f₁_isUnambiguousMinPlus

/-- **Example 3.3 (`ex:unambiguous_ok`)**: `f₁` satisfies the pumping dichotomy of Theorem 3.1
with `N = 1` on every refinement `u' · v' · w'`. -/
theorem f₁_pumping_example (u v w u' v' w' : List TwoLetter)
    (href : IsRefinement u v w u' v' w') :
    (∀ i ≥ 1, f₁ (u' ++ wordPow v' i ++ w') = f₁ (u' ++ wordPow v' (i + 1) ++ w')) ∨
    (∀ i ≥ 1, f₁ (u' ++ wordPow v' i ++ w') < f₁ (u' ++ wordPow v' (i + 1) ++ w')) := by
  have hv'ne : v' ≠ [] := ((isRefinement_iff _ _ _ _ _ _).mp href).1
  have hne : ∀ i ≥ 1, u' ++ wordPow v' i ++ w' ≠ [] := by
    intro i hi h0
    have hlen := congrArg List.length h0
    simp only [List.length_append, length_wordPow, List.length_nil] at hlen
    have : 0 < v'.length := List.length_pos_of_ne_nil hv'ne
    nlinarith
  by_cases hbw : .b ∈ w'
  · left
    intro i hi
    simp only [f₁, hne i hi, hne (i + 1) (by omega), ↓reduceIte, suffixA_append, hbw]
  · by_cases hbv : .b ∈ v'
    · left
      have hmem_pow : ∀ k : ℕ, .b ∈ wordPow v' (k + 1) := fun k ↦ by
        rw [wordPow_succ]; exact List.mem_append_left _ hbv
      have hsuf_pow : ∀ k : ℕ, suffixA (wordPow v' (k + 1)) = suffixA v' := by
        intro k
        induction k with
        | zero => simp [wordPow_succ, wordPow_zero]
        | succ k ih =>
          rw [wordPow_succ, suffixA_append]
          simp only [hmem_pow k, ↓reduceIte, ih]
      intro i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have hbi : .b ∈ wordPow v' (k + 1) := hmem_pow k
      have hbi1 : .b ∈ wordPow v' (k + 1 + 1) := hmem_pow (k + 1)
      have hsuf_eq : suffixA (wordPow v' (k + 1)) = suffixA v' := hsuf_pow k
      have hsuf_eq1 : suffixA (wordPow v' (k + 1 + 1)) = suffixA v' := hsuf_pow (k + 1)
      simp only [f₁, hne (k + 1) (by omega), hne (k + 1 + 1) (by omega), ↓reduceIte, suffixA_append,
        hbw, hbi, hbi1, hsuf_eq, hsuf_eq1]
    · right
      intro i hi
      have hnb : ∀ k : ℕ, .b ∉ wordPow v' k := by
        intro k
        induction k with
        | zero => simp [wordPow_zero]
        | succ k ih =>
          rw [wordPow_succ, List.mem_append]; push Not; exact ⟨hbv, ih⟩
      simp only [f₁, hne i hi, hne (i + 1) (by omega), ↓reduceIte, suffixA_append, hbw, hnb i,
        hnb (i + 1), length_wordPow]
      norm_cast
      have hvpos : 0 < v'.length := List.length_pos_of_ne_nil hv'ne
      nlinarith

end ExampleF1

section ExampleF2

/-- **Example 2.3 (`ex:min-letter`)**: `f₂(w) = min(|w|_a, |w|_b)`. -/
def f₂ (w : List TwoLetter) : ENat := ((min (w.count .a) (w.count .b) : ℕ) : ENat)

theorem f₂_eq_min_count (w : List TwoLetter) :
    f₂ w = ((min (w.count .a) (w.count .b) : ℕ) : ENat) := by rfl

/-- 2-state finitely-ambiguous WA `W₂` over `ℕ_{min,+}` computing `f₂`. -/
def W₂ : WeightedAutomaton (Fin 2) TwoLetter (MinTropical ENat) where
  init _ := 1
  final _ := 1
  trans c p q :=
    if p = q then
      if (c = .a ∧ p = 0) ∨ (c = .b ∧ p = 1) then MinTropical.trop 1 else 1
    else 0

theorem W₂_eval (w : List TwoLetter) : (W₂.eval w).untrop = f₂ w := by
  have hmat : ∀ u : List TwoLetter,
      W₂.wordMatrix u 0 0 = MinTropical.trop (u.count .a : ENat) ∧
      W₂.wordMatrix u 1 1 = MinTropical.trop (u.count .b : ENat) ∧
      W₂.wordMatrix u 0 1 = 0 ∧
      W₂.wordMatrix u 1 0 = 0 := by
    intro u
    induction u with
    | nil =>
      simp [WeightedAutomaton.wordMatrix_nil]
    | cons c u ih =>
      obtain ⟨h00, h11, h01, h10⟩ := ih
      cases c with
      | a =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h00, h10]
          simp only [W₂, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero,
            List.count_cons_self, and_self, true_or]
          apply MinTropical.untrop_injective
          simp only [MinTropical.untrop_mul, MinTropical.untrop_trop]
          rw [show (1 : ENat) = ((1 : ℕ) : ENat) from rfl]
          norm_cast; omega
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h01, h11]
          simp [W₂]
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h01, h11]
          simp [W₂]
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h00, h10]
          simp [W₂]
      | b =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h00, h10]
          simp [W₂]
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h01, h11]
          simp only [W₂, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_add,
            List.count_cons_self, and_self, or_true]
          apply MinTropical.untrop_injective
          simp only [MinTropical.untrop_mul, MinTropical.untrop_trop]
          rw [show (1 : ENat) = ((1 : ℕ) : ENat) from rfl]
          norm_cast; omega
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h01, h11]
          simp [W₂]
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h00, h10]
          simp [W₂]
  obtain ⟨h00, h11, h01, h10⟩ := hmat w
  rw [WeightedAutomaton.eval_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h11, h01, h10]
  simp only [W₂, one_mul, mul_one, add_zero, zero_add, MinTropical.untrop_add,
    MinTropical.untrop_trop, f₂]
  rcases le_total (w.count .a) (w.count .b) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

/-- **Example 2.3 (`ex:min-letter`)**: `f₂` is finite-ambiguously recognisable over `ℕ_{min,+}`. -/
theorem f₂_isFinitelyAmbiguousMinPlus : IsFinitelyAmbiguousMinPlus f₂ := by
  classical
  rw [isFinitelyAmbiguousMinPlus_iff]
  refine ⟨2, W₂, ?_, fun w ↦ (W₂_eval w).symm⟩
  rw [WeightedAutomaton.isFinitelyAmbiguous_iff]
  refine ⟨2, fun w ↦ ?_⟩
  have hconst : ∀ π ∈ W₂.acceptingRuns w, ∀ t : Fin (w.length + 1), π t = π 0 := by
    intro π hπ
    have hpath := ((WeightedAutomaton.isAcceptingRun_iff W₂ w π).mp
      ((WeightedAutomaton.mem_acceptingRuns W₂ w π).mp hπ)).2.1
    have hstep := (WeightedAutomaton.isPath_iff W₂ w π).mp hpath
    intro t
    obtain ⟨k, hk⟩ := t
    induction k with
    | zero => rfl
    | succ k ih =>
      have hs := hstep ⟨k, by omega⟩
      have heq : π (⟨k, by omega⟩ : Fin w.length).castSucc =
          π (⟨k, by omega⟩ : Fin w.length).succ := by
        by_contra hne
        exact hs (by simp only [W₂, hne, ↓reduceIte])
      exact heq.symm.trans (ih (by omega))
  have hinj : Set.InjOn (fun π : Fin (w.length + 1) → Fin 2 ↦ π 0)
      (W₂.acceptingRuns w : Set _) := by
    intro π₁ h₁ π₂ h₂ heq
    dsimp only at heq
    funext t
    rw [hconst π₁ (Finset.mem_coe.mp h₁) t, hconst π₂ (Finset.mem_coe.mp h₂) t, heq]
  have hle := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using hle

/-- **Example 3.2 (`ex:unambiguous`)**: `f₂` is not recognisable over `ℕ_{+,×}`. -/
theorem f₂_not_isRecognisableNatInf : ¬ IsRecognisableNatInf f₂ := by
  intro hf
  obtain ⟨N, hNpos, hpump⟩ := pumping_natInf hf
  let u := List.replicate ((N + 1) * (N + 1)) TwoLetter.a
  let v := List.replicate N TwoLetter.b
  obtain ⟨u', v', w', href, hcases⟩ := hpump u v [] (by simp [v])
  obtain ⟨hv'ne, p, s, hu', hw', hpvs⟩ := (isRefinement_iff u v [] u' v' w').mp href
  obtain ⟨a, b, d, hbpos, habd, hp, hv', hs⟩ := refine_replicate hpvs hv'ne
  have hval : ∀ i : ℕ, f₂ (u' ++ wordPow v' i ++ w') =
      ((min ((N + 1) * (N + 1)) (a + i * b + d) : ℕ) : ENat) := by
    intro i
    rw [← hu', ← hw', hp, hv', hs, List.append_nil, wordPow_replicate]
    have hab_eq : (TwoLetter.a == TwoLetter.b) = false := rfl
    have hba_eq : (TwoLetter.b == TwoLetter.a) = false := rfl
    simp [f₂, u, List.count_replicate, hab_eq, hba_eq]
  rcases hcases with hconst | hstrict
  · have hN := hconst N le_rfl
    rw [hval N, hval (N + 1)] at hN
    norm_cast at hN
    have hlt1 : a + N * b + d < (N + 1) * (N + 1) := by nlinarith
    have hlt2 : a + (N + 1) * b + d < (N + 1) * (N + 1) := by nlinarith
    rw [min_eq_right (le_of_lt hlt1), min_eq_right (le_of_lt hlt2)] at hN
    nlinarith
  · have hbig := hstrict ((N + 1) * (N + 1)) (by nlinarith)
    rw [hval ((N + 1) * (N + 1)), hval ((N + 1) * (N + 1) + 1)] at hbig
    norm_cast at hbig
    have hge1 : (N + 1) * (N + 1) ≤ a + (N + 1) * (N + 1) * b + d := by nlinarith
    have hge2 : (N + 1) * (N + 1) ≤ a + ((N + 1) * (N + 1) + 1) * b + d := by nlinarith
    rw [min_eq_left hge1, min_eq_left hge2] at hbig
    exact lt_irrefl _ hbig

/-- **Example 3.2 (`ex:unambiguous`)**: `f₂` is not unambiguously recognisable over `ℕ_{min,+}`. -/
theorem f₂_not_isUnambiguousMinPlus : ¬ IsUnambiguousMinPlus f₂ :=
  fun h ↦ f₂_not_isRecognisableNatInf (unambiguous_minPlus_isRecognisableNatInf h)

end ExampleF2

section ExampleF3

/-- Natural-number value `f₃(w) = min_{0 ≤ i ≤ |w|} (|w[0..i)|_a + |w[i..|w|)|_b)`. -/
def f₃Nat (w : List TwoLetter) : ℕ :=
  (Finset.range (w.length + 1)).inf' (by simp) fun i ↦
    (w.take i).count .a + (w.drop i).count .b

/-- **Example 2.4 (`ex:min-a_to_b`)**: `f₃ : {a, b}* → ℕ ∪ {+∞}`. -/
def f₃ (w : List TwoLetter) : ENat := (f₃Nat w : ENat)

private theorem f₃Nat_le_count_a (w : List TwoLetter) : f₃Nat w ≤ w.count .a := by
  have hmem : w.length ∈ Finset.range (w.length + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hle : f₃Nat w ≤ (w.take w.length).count .a + (w.drop w.length).count .b :=
    Finset.inf'_le (f := fun i ↦ (w.take i).count .a + (w.drop i).count .b) hmem
  simpa using hle

private theorem f₃Nat_concat_a (w : List TwoLetter) : f₃Nat (w ++ [.a]) = f₃Nat w := by
  apply le_antisymm
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.range (w.length + 1)) (by simp)
      (fun i ↦ (w.take i).count TwoLetter.a + (w.drop i).count TwoLetter.b)
    have hile : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have himem : i ∈ Finset.range ((w ++ [TwoLetter.a]).length + 1) := by
      rw [Finset.mem_range, List.length_append, List.length_singleton]; omega
    have hle : f₃Nat (w ++ [TwoLetter.a]) ≤
        ((w ++ [TwoLetter.a]).take i).count TwoLetter.a +
        ((w ++ [TwoLetter.a]).drop i).count TwoLetter.b :=
      Finset.inf'_le
        (f := fun j ↦ ((w ++ [TwoLetter.a]).take j).count TwoLetter.a +
          ((w ++ [TwoLetter.a]).drop j).count TwoLetter.b) himem
    rw [List.take_append_of_le_length hile, List.drop_append_of_le_length hile] at hle
    have hcnt : (w.drop i ++ [TwoLetter.a]).count TwoLetter.b = (w.drop i).count TwoLetter.b := by
      simp
    rw [hcnt] at hle
    exact le_trans hle (le_of_eq heq.symm)
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    rw [Finset.mem_range, List.length_append, List.length_singleton] at hi
    by_cases hile : i ≤ w.length
    · rw [List.take_append_of_le_length hile, List.drop_append_of_le_length hile]
      have hcnt : (w.drop i ++ [TwoLetter.a]).count TwoLetter.b = (w.drop i).count TwoLetter.b := by
        simp
      rw [hcnt]
      exact Finset.inf'_le
        (f := fun j ↦ (w.take j).count TwoLetter.a + (w.drop j).count TwoLetter.b)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hile))
    · have hieq : i = w.length + 1 := by omega
      subst hieq
      rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
      have := f₃Nat_le_count_a w
      simp; omega

private theorem f₃Nat_concat_b (w : List TwoLetter) :
    f₃Nat (w ++ [.b]) = min (w.count .a) (f₃Nat w + 1) := by
  apply le_antisymm
  · apply le_min
    · have himem : w.length + 1 ∈ Finset.range ((w ++ [TwoLetter.b]).length + 1) := by simp
      have hle : f₃Nat (w ++ [TwoLetter.b]) ≤
          ((w ++ [TwoLetter.b]).take (w.length + 1)).count TwoLetter.a +
          ((w ++ [TwoLetter.b]).drop (w.length + 1)).count TwoLetter.b :=
        Finset.inf'_le
          (f := fun j ↦ ((w ++ [TwoLetter.b]).take j).count TwoLetter.a +
            ((w ++ [TwoLetter.b]).drop j).count TwoLetter.b) himem
      rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp)] at hle
      simpa using hle
    · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf'
        (s := Finset.range (w.length + 1)) (by simp)
        (fun i ↦ (w.take i).count TwoLetter.a + (w.drop i).count TwoLetter.b)
      have hile : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have himem : i ∈ Finset.range ((w ++ [TwoLetter.b]).length + 1) := by
        rw [Finset.mem_range, List.length_append, List.length_singleton]; omega
      have hle : f₃Nat (w ++ [TwoLetter.b]) ≤
          ((w ++ [TwoLetter.b]).take i).count TwoLetter.a +
          ((w ++ [TwoLetter.b]).drop i).count TwoLetter.b :=
        Finset.inf'_le
          (f := fun j ↦ ((w ++ [TwoLetter.b]).take j).count TwoLetter.a +
            ((w ++ [TwoLetter.b]).drop j).count TwoLetter.b) himem
      rw [List.take_append_of_le_length hile, List.drop_append_of_le_length hile] at hle
      have hcnt : (w.drop i ++ [TwoLetter.b]).count TwoLetter.b =
          (w.drop i).count TwoLetter.b + 1 := by simp
      rw [hcnt, ← Nat.add_assoc] at hle
      have heq' : f₃Nat w = (w.take i).count TwoLetter.a + (w.drop i).count TwoLetter.b := heq
      omega
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    rw [Finset.mem_range, List.length_append, List.length_singleton] at hi
    by_cases hile : i ≤ w.length
    · rw [List.take_append_of_le_length hile, List.drop_append_of_le_length hile]
      have h1 : f₃Nat w ≤ (w.take i).count TwoLetter.a + (w.drop i).count TwoLetter.b :=
        Finset.inf'_le (f := fun j ↦ (w.take j).count TwoLetter.a + (w.drop j).count TwoLetter.b)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hile))
      simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
      exact le_trans (min_le_right _ _) (by omega)
    · have hieq : i = w.length + 1 := by omega
      subst hieq
      rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
      simp

/-- 2-state polynomially-ambiguous WA `W₃` over `ℕ_{min,+}` computing `f₃`. -/
private def W₃ : WeightedAutomaton (Fin 2) TwoLetter (MinTropical ENat) where
  init _ := 1
  final _ := 1
  trans c p q :=
    match c with
    | .a =>
      if p = 0 ∧ q = 0 then MinTropical.trop 1
      else if (p = 0 ∨ p = 1) ∧ q = 1 then 1
      else 0
    | .b =>
      if p = 0 ∧ (q = 0 ∨ q = 1) then 1
      else if p = 1 ∧ q = 1 then MinTropical.trop 1
      else 0

/-- **Example 2.4 (`ex:min-a_to_b`)**: `f₃` is polynomially-ambiguously recognisable over
`ℕ_{min,+}`. -/
theorem f₃_isPolynomiallyAmbiguousMinPlus : IsPolynomiallyAmbiguousMinPlus f₃ := by
  rw [isPolynomiallyAmbiguousMinPlus_iff]
  refine ⟨2, W₃, ?_, ?_⟩
  · refine isPolynomiallyAmbiguous_of_monotone W₃ fun c p q hne ↦ ?_
    fin_cases p <;> fin_cases q <;> cases c <;> simp [W₃] at hne ⊢
  · have hvec : ∀ w : List TwoLetter,
        Matrix.vecMul W₃.init (W₃.wordMatrix w) 0 = MinTropical.trop (w.count .a : ENat) ∧
        Matrix.vecMul W₃.init (W₃.wordMatrix w) 1 = MinTropical.trop (f₃Nat w : ENat) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => simp [W₃, f₃Nat]
      | append_singleton w c ih =>
        obtain ⟨h0, h1⟩ := ih
        rw [WeightedAutomaton.wordMatrix_append, WeightedAutomaton.wordMatrix_singleton,
          ← Matrix.vecMul_vecMul]
        have hstep : ∀ (d : TwoLetter) (q : Fin 2),
            Matrix.vecMul (Matrix.vecMul W₃.init (W₃.wordMatrix w)) (W₃.trans d) q =
              Matrix.vecMul W₃.init (W₃.wordMatrix w) 0 * W₃.trans d 0 q +
              Matrix.vecMul W₃.init (W₃.wordMatrix w) 1 * W₃.trans d 1 q := by
          intro d q; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        cases c with
        | a =>
          refine ⟨?_, ?_⟩
          · rw [hstep, h0, h1]
            simp only [W₃, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
              ↓reduceIte, mul_zero, add_zero]
            apply MinTropical.untrop_injective
            simp only [MinTropical.untrop_mul, MinTropical.untrop_trop, List.count_append,
              List.count_singleton, beq_self_eq_true, ↓reduceIte]
            rw [show (1 : ENat) = ((1 : ℕ) : ENat) from rfl]
            norm_cast
          · rw [hstep, h0, h1, f₃Nat_concat_a]
            simp only [W₃, Fin.isValue, Fin.reduceEq, and_false, true_or, or_true,
              and_self, ↓reduceIte, mul_one]
            apply MinTropical.untrop_injective
            simp only [MinTropical.untrop_add, MinTropical.untrop_trop]
            exact min_eq_right (Nat.cast_le.mpr (f₃Nat_le_count_a w))
        | b =>
          refine ⟨?_, ?_⟩
          · rw [hstep, h0, h1]
            simp [W₃]
          · rw [hstep, h0, h1, f₃Nat_concat_b]
            simp only [W₃, Fin.isValue, Fin.reduceEq, false_and, or_true, and_self,
              ↓reduceIte, mul_one]
            apply MinTropical.untrop_injective
            simp only [MinTropical.untrop_add, MinTropical.untrop_mul, MinTropical.untrop_trop]
            rw [show (1 : ENat) = ((1 : ℕ) : ENat) from rfl, ← Nat.cast_add]
            rcases le_total (w.count .a) (f₃Nat w + 1) with h | h
            · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
            · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]
    intro w
    rw [WeightedAutomaton.eval_eq_dotProduct, Matrix.dotProduct_mulVec]
    have hdot : dotProduct (Matrix.vecMul W₃.init (W₃.wordMatrix w)) W₃.final =
        Matrix.vecMul W₃.init (W₃.wordMatrix w) 0 * W₃.final 0 +
        Matrix.vecMul W₃.init (W₃.wordMatrix w) 1 * W₃.final 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [hdot, (hvec w).1, (hvec w).2]
    simp only [W₃, mul_one, MinTropical.untrop_add, MinTropical.untrop_trop, f₃]
    exact (min_eq_right (Nat.cast_le.mpr (f₃Nat_le_count_a w))).symm

/-- Exact formula for `f₃Nat` on a concatenation of `b^{B j} a^{A j}` blocks. -/
private def baBlocks {M : ℕ} (B A : Fin M → ℕ) : List TwoLetter :=
  ((List.finRange M).map fun j ↦ List.replicate (B j) .b ++ List.replicate (A j) .a).flatten

private theorem baBlocks_succ {M : ℕ} (B A : Fin (M + 1) → ℕ) :
    baBlocks B A = baBlocks (fun j : Fin M ↦ B j.castSucc) (fun j : Fin M ↦ A j.castSucc) ++
      List.replicate (B (Fin.last M)) .b ++ List.replicate (A (Fin.last M)) .a := by
  simp [baBlocks, List.finRange_succ_last, List.append_assoc, Function.comp_def]

private theorem count_baBlocks {M : ℕ} (B A : Fin M → ℕ) :
    (baBlocks B A).count .a = ∑ j : Fin M, A j ∧
    (baBlocks B A).count .b = ∑ j : Fin M, B j := by
  induction M with
  | zero => simp [baBlocks]
  | succ M ih =>
    rw [baBlocks_succ]
    obtain ⟨ha, hb⟩ := ih (fun j ↦ B j.castSucc) (fun j ↦ A j.castSucc)
    have hab_eq : (TwoLetter.a == TwoLetter.b) = false := rfl
    have hba_eq : (TwoLetter.b == TwoLetter.a) = false := rfl
    simp [List.count_replicate, hab_eq, hba_eq, ha, hb, Fin.sum_univ_castSucc]

private theorem f₃Nat_baBlocks {M : ℕ} (hM : 1 ≤ M) (B A : Fin M → ℕ) :
    f₃Nat (baBlocks B A) =
      (Finset.univ : Finset (Fin M)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) fun j ↦
        (∑ l : Fin M, if l.1 < j.1 then A l else 0) +
        (∑ l : Fin M, if j.1 < l.1 then B l else 0) := by
  have hrep_a : ∀ (w : List TwoLetter) (k : ℕ), f₃Nat (w ++ List.replicate k .a) = f₃Nat w := by
    intro w k
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ', ← List.append_assoc, f₃Nat_concat_a, ih]
  have hrep_b : ∀ (w : List TwoLetter) (k : ℕ),
      f₃Nat (w ++ List.replicate k .b) = min (w.count .a) (f₃Nat w + k) := by
    intro w k
    induction k with
    | zero =>
      simp only [List.replicate_zero, List.append_nil, add_zero]
      exact (min_eq_right (f₃Nat_le_count_a w)).symm
    | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc, f₃Nat_concat_b, ih]
      have hcnt : (w ++ List.replicate k TwoLetter.b).count TwoLetter.a = w.count TwoLetter.a := by
        simp [List.count_replicate]
      rw [hcnt]
      omega
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have heq : baBlocks B A = List.replicate (B 0) TwoLetter.b ++
          List.replicate (A 0) TwoLetter.a := by
        simp [baBlocks, List.finRange_succ]
      rw [heq, hrep_a,
        show List.replicate (B 0) TwoLetter.b = [] ++ List.replicate (B 0) TwoLetter.b from rfl,
        hrep_b]
      simp [f₃Nat]
    | succ m' =>
      let B0 : Fin (m' + 1) → ℕ := fun j ↦ B j.castSucc
      let A0 : Fin (m' + 1) → ℕ := fun j ↦ A j.castSucc
      rw [baBlocks_succ, hrep_a, hrep_b, (count_baBlocks B0 A0).1, ih (by omega) B0 A0]
      let g : Fin (m' + 2) → ℕ := fun j ↦
        (∑ l : Fin (m' + 2), if l.1 < j.1 then A l else 0) +
        (∑ l : Fin (m' + 2), if j.1 < l.1 then B l else 0)
      change min (∑ j : Fin (m' + 1), A0 j) _ = Finset.univ.inf' _ g
      have hlast : g (Fin.last (m' + 1)) = ∑ j : Fin (m' + 1), A0 j := by
        dsimp only [g]
        have h1 : (∑ l : Fin (m' + 2), if l.1 < (Fin.last (m' + 1)).1 then A l else 0) =
            ∑ l : Fin (m' + 1), A0 l := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
          exact Finset.sum_congr rfl fun l _ ↦ by simp [A0, l.2]
        have h2 : (∑ l : Fin (m' + 2), if (Fin.last (m' + 1)).1 < l.1 then B l else 0) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [Fin.val_last, show ¬ m' + 1 < l.1 by omega]
        rw [h1, h2, add_zero]
      have hcast : ∀ j : Fin (m' + 1),
          g j.castSucc =
            (∑ l : Fin (m' + 1), if l.1 < j.1 then A0 l else 0) +
            (∑ l : Fin (m' + 1), if j.1 < l.1 then B0 l else 0) + B (Fin.last (m' + 1)) := by
        intro j
        dsimp only [g]
        have h1 : (∑ l : Fin (m' + 2), if l.1 < j.castSucc.1 then A l else 0) =
            ∑ l : Fin (m' + 1), if l.1 < j.1 then A0 l else 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, show ¬ m' + 1 < j.1 by omega, ↓reduceIte,
            add_zero, A0]
        have h2 : (∑ l : Fin (m' + 2), if j.castSucc.1 < l.1 then B l else 0) =
            (∑ l : Fin (m' + 1), if j.1 < l.1 then B0 l else 0) + B (Fin.last (m' + 1)) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, j.2, ↓reduceIte, B0]
        rw [h1, h2, Nat.add_assoc]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun j _ ↦ ?_
        refine Fin.lastCases ?_ ?_ j
        · rw [hlast]; exact min_le_left _ _
        · intro j'
          rw [hcast j']
          refine le_trans (min_le_right _ _) ?_
          exact Nat.add_le_add_right (Finset.inf'_le _ (Finset.mem_univ j')) _
      · apply le_min
        · rw [← hlast]; exact Finset.inf'_le g (Finset.mem_univ (Fin.last (m' + 1)))
        · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf'
            (s := (Finset.univ : Finset (Fin (m' + 1))))
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun j ↦ (∑ l : Fin (m' + 1), if l.1 < j.1 then A0 l else 0) +
              (∑ l : Fin (m' + 1), if j.1 < l.1 then B0 l else 0))
          rw [hj₀, ← hcast j₀]
          exact Finset.inf'_le g (Finset.mem_univ j₀.castSucc)

/-- **Example 4.2 (`ex:finite-min`)**: `f₃` is not finite-min recognisable. -/
theorem f₃_not_isFiniteMinRecognisable : ¬ IsFiniteMinRecognisable f₃ := by
  intro hf
  obtain ⟨N, hNpos, hpump⟩ := pumping_finiteMin hf
  let M := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hMN : N ≤ M := le_max_left N 2
  let r : PumpingRep TwoLetter (2 * M) :=
    { u := fun _ ↦ []
      v := fun k ↦ if k.1 % 2 = 0 then List.replicate M .b else List.replicate M .a
      v_ne_nil := fun k ↦ by split_ifs <;> simp [show M ≠ 0 by omega] }
  have hrv : ∀ k : Fin (2 * M), N ≤ (r.v k).length := fun k ↦ by
    simp only [r]; split_ifs <;> simp [hMN]
  obtain ⟨ref, href⟩ := hpump r hrv
  have hfac : ∀ k : Fin (2 * M), ∃ a b d : ℕ, 1 ≤ b ∧ a + b + d = M ∧
      ref.x k = List.replicate a (if k.1 % 2 = 0 then .b else .a) ∧
      ref.y k = List.replicate b (if k.1 % 2 = 0 then .b else .a) ∧
      ref.z k = List.replicate d (if k.1 % 2 = 0 then .b else .a) := by
    intro k
    have hfe := ref.factor_eq k
    have hne := ref.y_ne_nil k
    by_cases hev : k.1 % 2 = 0
    · simp only [r, hev, ↓reduceIte] at hfe ⊢
      exact refine_replicate hfe hne
    · simp only [r, hev, ↓reduceIte] at hfe ⊢
      exact refine_replicate hfe hne
  choose a b d hb habd hrx hry hrz using hfac
  -- Compute `ref.pumpWord T i` as `baBlocks (B T i) (A T i)`.
  let Bfn : Finset (Fin (2 * M)) → ℕ → Fin M → ℕ := fun T i j ↦
    let k : Fin (2 * M) := ⟨2 * j.1, by omega⟩
    if k ∈ T then a k + i * b k + d k else M
  let Afn : Finset (Fin (2 * M)) → ℕ → Fin M → ℕ := fun T i j ↦
    let k : Fin (2 * M) := ⟨2 * j.1 + 1, by omega⟩
    if k ∈ T then a k + i * b k + d k else M
  have hpump_eq : ∀ (T : Finset (Fin (2 * M))) (i : ℕ),
      ref.pumpWord T i = baBlocks (Bfn T i) (Afn T i) := by
    intro T i
    rw [pumpWord_eq_assemble_factors]
    let seg : Fin (2 * M) → List TwoLetter := fun k ↦
      ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k
    have hseg_eq : ∀ k : Fin (2 * M),
        seg k = List.replicate (if k ∈ T then a k + i * b k + d k else M)
          (if k.1 % 2 = 0 then .b else .a) := by
      intro k
      simp only [seg, hrx k, hry k, hrz k]
      by_cases hT : k ∈ T
      · simp only [hT, ↓reduceIte]
        rw [wordPow_replicate, ← List.replicate_add, ← List.replicate_add]
      · simp only [hT, ↓reduceIte]
        rw [← List.replicate_add, ← List.replicate_add, habd k]
    have hasm_nil : ∀ (t : ℕ) (f : Fin t → List TwoLetter),
        PumpingRep.assemble (fun _ : Fin (t + 1) ↦ ([] : List TwoLetter)) f =
        ((List.finRange t).map f).flatten := by
      intro t
      induction t with
      | zero => intro f; simp [PumpingRep.assemble_zero]
      | succ t iht =>
        intro f
        rw [PumpingRep.assemble_succ, iht, List.append_nil, List.finRange_succ_last,
          List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
          List.map_map]
        rfl
    change PumpingRep.assemble (fun _ : Fin (2 * M + 1) ↦ ([] : List TwoLetter)) seg =
      baBlocks (Bfn T i) (Afn T i)
    rw [hasm_nil (2 * M) seg]
    -- Group adjacent `(2j, 2j+1)` entries of `List.finRange (2 * M)` into `baBlocks`.
    have hmap_range : ∀ (t : ℕ) (ht : t ≤ 2 * M),
        ((List.finRange t).map fun k ↦ seg ⟨k.1, by omega⟩).flatten =
        ((List.range t).map fun k ↦ if h : k < 2 * M then seg ⟨k, h⟩ else []).flatten := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t iht =>
        intro ht
        rw [List.finRange_succ_last, List.range_succ, List.map_append, List.map_append,
          List.map_singleton, List.map_singleton, List.flatten_append, List.flatten_append,
          List.flatten_singleton, List.flatten_singleton, List.map_map]
        have h1 : (List.map ((fun k : Fin (t + 1) ↦ seg ⟨k.1, by omega⟩) ∘ Fin.castSucc)
            (List.finRange t)).flatten =
            ((List.finRange t).map fun k ↦ seg ⟨k.1, by omega⟩).flatten := rfl
        rw [h1, iht (by omega)]
        simp [show t < 2 * M by omega]
    have hpair : ∀ m : ℕ, (hm : m ≤ M) →
        ((List.range (2 * m)).map fun k ↦ if h : k < 2 * M then seg ⟨k, h⟩ else []).flatten =
        ((List.finRange m).map fun j ↦
          List.replicate (Bfn T i ⟨j.1, by omega⟩) .b ++
          List.replicate (Afn T i ⟨j.1, by omega⟩) .a).flatten := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h2m, List.range_succ, List.range_succ, List.map_append, List.map_append,
          List.map_singleton, List.map_singleton, List.flatten_append, List.flatten_append,
          List.flatten_singleton, List.flatten_singleton, ihm (by omega),
          List.finRange_succ_last, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.map_map]
        have h2 : (List.map ((fun j : Fin (m + 1) ↦
            List.replicate (Bfn T i ⟨j.1, by omega⟩) TwoLetter.b ++
            List.replicate (Afn T i ⟨j.1, by omega⟩) TwoLetter.a) ∘ Fin.castSucc)
            (List.finRange m)).flatten =
            ((List.finRange m).map fun j ↦
              List.replicate (Bfn T i ⟨j.1, by omega⟩) TwoLetter.b ++
              List.replicate (Afn T i ⟨j.1, by omega⟩) TwoLetter.a).flatten := rfl
        rw [h2, List.append_assoc]
        congr 1
        have hev : (2 * m) % 2 = 0 := by omega
        have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
        have hs0 := hseg_eq ⟨2 * m, by omega⟩
        have hs1 := hseg_eq ⟨2 * m + 1, by omega⟩
        simp only [hev, hodd, ↓reduceIte] at hs0 hs1
        simp only [show 2 * m < 2 * M by omega, show 2 * m + 1 < 2 * M by omega, ↓reduceDIte,
          Fin.val_last, Bfn, Afn]
        rw [hs0, hs1]
    exact (hmap_range (2 * M) le_rfl).trans (hpair M le_rfl)
  let S : Fin M → Finset (Fin (2 * M)) := fun j ↦ {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
  have hSne : ∀ j : Fin M, (S j).Nonempty := fun j ↦ ⟨⟨2 * j.1, by omega⟩, by simp [S]⟩
  have hSinj : Function.Injective S := by
    intro j₁ j₂ heq
    have hmem : (⟨2 * j₁.1, by omega⟩ : Fin (2 * M)) ∈ S j₂ := by rw [← heq]; simp [S]
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    ext; omega
  rcases href S hMN hSne hSinj with ⟨j, i₀, hstrict⟩ | ⟨j₁, j₂, hne, i₀, hconst⟩
  · -- Contradiction: for `S j`, `f₃(w(S j, i)) = (M - 1) * M` is constant for all `i ≥ 1`.
    have hval_Sj : ∀ i ≥ 1, f₃Nat (ref.pumpWord (S j) i) = (M - 1) * M := by
      intro i hi
      rw [hpump_eq, f₃Nat_baBlocks (by omega)]
      apply le_antisymm
      · refine le_trans (Finset.inf'_le _ (Finset.mem_univ j)) ?_
        have hA : ∀ l : Fin M, l.1 < j.1 → Afn (S j) i l = M := by
          intro l hl
          have hnot : (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * M)) ∉ S j := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
          simp [Afn, hnot]
        have hB : ∀ l : Fin M, j.1 < l.1 → Bfn (S j) i l = M := by
          intro l hl
          have hnot : (⟨2 * l.1, by omega⟩ : Fin (2 * M)) ∉ S j := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
          simp [Bfn, hnot]
        have hsumA : (∑ l : Fin M, if l.1 < j.1 then Afn (S j) i l else 0) = j.1 * M := by
          have : (∑ l : Fin M, if l.1 < j.1 then Afn (S j) i l else 0) =
              ∑ l : Fin M, if l.1 < j.1 then M else 0 :=
            Finset.sum_congr rfl fun l _ ↦ by split_ifs with h <;> [exact hA l h; rfl]
          rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          congr 1
          have hbij : (Finset.univ.filter fun l : Fin M ↦ l.1 < j.1).card =
              (Finset.univ : Finset (Fin j.1)).card :=
            Finset.card_bij (fun l hl ↦ ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun u _ ↦ ⟨⟨u.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩,
                Fin.ext rfl⟩)
          simpa using hbij
        have hsumB : (∑ l : Fin M, if j.1 < l.1 then Bfn (S j) i l else 0) =
            (M - 1 - j.1) * M := by
          have : (∑ l : Fin M, if j.1 < l.1 then Bfn (S j) i l else 0) =
              ∑ l : Fin M, if j.1 < l.1 then M else 0 :=
            Finset.sum_congr rfl fun l _ ↦ by split_ifs with h <;> [exact hB l h; rfl]
          rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          congr 1
          have hbij : (Finset.univ.filter fun l : Fin M ↦ j.1 < l.1).card =
              (Finset.univ : Finset (Fin (M - 1 - j.1))).card :=
            Finset.card_bij (fun l hl ↦ ⟨l.1 - (j.1 + 1), by
              have := (Finset.mem_filter.mp hl).2; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun l₁ hl₁ l₂ hl₂ h ↦ by
                have := (Finset.mem_filter.mp hl₁).2
                have := (Finset.mem_filter.mp hl₂).2
                have := Fin.mk.inj h
                ext; omega)
              (fun u _ ↦ ⟨⟨j.1 + 1 + u.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩)
          simpa using hbij
        rw [hsumA, hsumB, ← Nat.add_mul]
        have : j.1 + (M - 1 - j.1) = M - 1 := by omega
        rw [this]
      · refine Finset.le_inf' _ _ fun l _ ↦ ?_
        have hgeA : ∀ x : Fin M, M ≤ Afn (S j) i x := fun x ↦ by
          simp only [Afn]; split_ifs
          · have := habd ⟨2 * x.1 + 1, by omega⟩
            have := hb ⟨2 * x.1 + 1, by omega⟩
            nlinarith
          · exact le_rfl
        have hgeB : ∀ x : Fin M, M ≤ Bfn (S j) i x := fun x ↦ by
          simp only [Bfn]; split_ifs
          · have := habd ⟨2 * x.1, by omega⟩
            have := hb ⟨2 * x.1, by omega⟩
            nlinarith
          · exact le_rfl
        have h1 : (∑ x : Fin M, if x.1 < l.1 then M else 0) ≤
            ∑ x : Fin M, if x.1 < l.1 then Afn (S j) i x else 0 :=
          Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact hgeA x; exact le_rfl]
        have h2 : (∑ x : Fin M, if l.1 < x.1 then M else 0) ≤
            ∑ x : Fin M, if l.1 < x.1 then Bfn (S j) i x else 0 :=
          Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact hgeB x; exact le_rfl]
        have hsumM : (∑ x : Fin M, if x.1 < l.1 then M else 0) +
            (∑ x : Fin M, if l.1 < x.1 then M else 0) = (M - 1) * M := by
          rw [← Finset.sum_add_distrib]
          have : (∑ x : Fin M, ((if x.1 < l.1 then M else 0) + (if l.1 < x.1 then M else 0))) =
              ∑ x : Fin M, if x ≠ l then M else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hxl : x = l
            · subst hxl; simp
            · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxl) with h | h
              · simp [hxl, h, show ¬ l.1 < x.1 by omega]
              · simp [hxl, h, show ¬ x.1 < l.1 by omega]
          rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          congr 1
          have hfe : (Finset.univ.filter fun x : Fin M ↦ x ≠ l) = Finset.univ.erase l := by
            ext x; simp
          rw [hfe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
        omega
    let i := max i₀ 1
    have hlt := hstrict i (le_max_left _ _)
    simp only [f₃] at hlt
    rw [hval_Sj i (le_max_right _ _), hval_Sj (i + 1) (by omega)] at hlt
    exact lt_irrefl _ hlt
  · -- Contradiction: for `S j₁ ∪ S j₂`, every split strictly increases when `i ↦ i + 1`.
    let U := S j₁ ∪ S j₂
    let i := max i₀ 1
    have hM1 : 1 ≤ M := by omega
    have heq : f₃ (ref.pumpWord U i) = f₃ (ref.pumpWord U (i + 1)) := hconst i (le_max_left _ _)
    rw [f₃, f₃, hpump_eq, hpump_eq, f₃Nat_baBlocks hM1, f₃Nat_baBlocks hM1] at heq
    have heq' := Nat.cast_injective (R := ENat) heq
    have hlt_all : ∀ l : Fin M,
        (∑ x : Fin M, if x.1 < l.1 then Afn U i x else 0) +
        (∑ x : Fin M, if l.1 < x.1 then Bfn U i x else 0) <
        (∑ x : Fin M, if x.1 < l.1 then Afn U (i + 1) x else 0) +
        (∑ x : Fin M, if l.1 < x.1 then Bfn U (i + 1) x else 0) := by
      intro l
      have hmonoA : ∀ x : Fin M, Afn U i x ≤ Afn U (i + 1) x := fun x ↦ by
        simp only [Afn]; split_ifs <;> [nlinarith [hb ⟨2 * x.1 + 1, by omega⟩]; exact le_rfl]
      have hmonoB : ∀ x : Fin M, Bfn U i x ≤ Bfn U (i + 1) x := fun x ↦ by
        simp only [Bfn]; split_ifs <;> [nlinarith [hb ⟨2 * x.1, by omega⟩]; exact le_rfl]
      have hleA : (∑ x : Fin M, if x.1 < l.1 then Afn U i x else 0) ≤
          ∑ x : Fin M, if x.1 < l.1 then Afn U (i + 1) x else 0 :=
        Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact hmonoA x; exact le_rfl]
      have hleB : (∑ x : Fin M, if l.1 < x.1 then Bfn U i x else 0) ≤
          ∑ x : Fin M, if l.1 < x.1 then Bfn U (i + 1) x else 0 :=
        Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact hmonoB x; exact le_rfl]
      -- Pick `lo = min j₁ j₂ < hi = max j₁ j₂`; either `lo < l` or `l < hi`.
      have hcases : ∃ j ∈ ({j₁, j₂} : Finset (Fin M)), j.1 < l.1 ∨ l.1 < j.1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
        · by_cases h : j₁.1 < l.1
          · exact ⟨j₁, by simp, Or.inl h⟩
          · exact ⟨j₂, by simp, Or.inr (by omega)⟩
        · by_cases h : j₂.1 < l.1
          · exact ⟨j₂, by simp, Or.inl h⟩
          · exact ⟨j₁, by simp, Or.inr (by omega)⟩
      obtain ⟨j, hj, hltj | hgtj⟩ := hcases
      · have hjA_mem : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * M)) ∈ U := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [U, S]
        have hstrictA : Afn U i j < Afn U (i + 1) j := by
          simp only [Afn, hjA_mem, ↓reduceIte]
          nlinarith [hb ⟨2 * j.1 + 1, by omega⟩]
        have hsum_lt : (∑ x : Fin M, if x.1 < l.1 then Afn U i x else 0) <
            ∑ x : Fin M, if x.1 < l.1 then Afn U (i + 1) x else 0 :=
          Finset.sum_lt_sum (fun x _ ↦ by split_ifs <;> [exact hmonoA x; exact le_rfl])
            ⟨j, Finset.mem_univ j, by simp [hltj, hstrictA]⟩
        omega
      · have hjB_mem : (⟨2 * j.1, by omega⟩ : Fin (2 * M)) ∈ U := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [U, S]
        have hstrictB : Bfn U i j < Bfn U (i + 1) j := by
          simp only [Bfn, hjB_mem, ↓reduceIte]
          nlinarith [hb ⟨2 * j.1, by omega⟩]
        have hsum_lt : (∑ x : Fin M, if l.1 < x.1 then Bfn U i x else 0) <
            ∑ x : Fin M, if l.1 < x.1 then Bfn U (i + 1) x else 0 :=
          Finset.sum_lt_sum (fun x _ ↦ by split_ifs <;> [exact hmonoB x; exact le_rfl])
            ⟨j, Finset.mem_univ j, by simp [hgtj, hstrictB]⟩
        omega
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (Fin M)))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun l ↦ (∑ x : Fin M, if x.1 < l.1 then Afn U (i + 1) x else 0) +
        (∑ x : Fin M, if l.1 < x.1 then Bfn U (i + 1) x else 0))
    have hle1 := Finset.inf'_le (f := fun l ↦
      (∑ x : Fin M, if x.1 < l.1 then Afn U i x else 0) +
      (∑ x : Fin M, if l.1 < x.1 then Bfn U i x else 0)) (Finset.mem_univ l₀)
    have hlt2 := hlt_all l₀
    omega

/-- **Example 4.2 (`ex:finite-min`)**: `f₃` is not finite-ambiguously recognisable over
`ℕ_{min,+}`. -/
theorem f₃_not_isFinitelyAmbiguousMinPlus : ¬ IsFinitelyAmbiguousMinPlus f₃ :=
  fun h ↦ f₃_not_isFiniteMinRecognisable (finitelyAmbiguous_minPlus_isFiniteMin h)

end ExampleF3

end Papers.arxiv_2001_06272
