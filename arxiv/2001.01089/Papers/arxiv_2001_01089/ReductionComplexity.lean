module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bichler, Michael Morak, Stefan
   Woltran, "selp: A Single-Shot Epistemic Logic Program Solver", arXiv:2001.01089,
   https://arxiv.org/abs/2001.01089. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01089.Reduction
import Mathlib.Tactic.Ring

/-!
# Arity and Size Complexity of the Single-Shot Reduction (Theorem 7)

This module proves Theorem 7 (Section 3.1, lines 949–966) of Bichler, Morak, and Woltran
(`arXiv:2001.01089`), covering predicate arity bounds, the sharp linear-in-`e · n` size bound for
the repaired reduction `reduceRepaired`, the quadratic lower-bound counterexample family for the
literal reduction `reduceLiteral`, and the sharp quadratic upper bound for `reduceLiteral`.

## Formalization Note (Section 3.1, Theorem 7, lines 949–966)

In `main.tex` lines 658, 756–758, 791–792, and 829–831, the literal reduction inserts the full
atom-extraction shorthand `B_val^C(X)` (containing `|A|` atoms) into each of the `|R|` per-rule
checks `B_sat^r`. This contributes `≥ |R| · |A|` atoms to the output size, which grows as `Ω(n²)`
even when `e = |elit(Π)| = 1` (witnessed by `quadFamilyELP`). In addition, when `e = 0`, `e · n = 0`
whereas `Π'` has size `Θ(n + 1)`.

We establish all four results under standard Lean axioms:
1. `theorem2_literal_maxArity` and `theorem2_repaired_maxArity`: every predicate in both reductions
   has arity at most 3.
2. `theorem2_literal_not_linear_in_size`: concrete family `quadFamilyELP k` satisfying
   `NoDuplicateAtoms` with `e = 1`, `|A| = k + 2`, and input size `3k + 8` whose literal reduction
   size exceeds `C · (e · size)` for any constant `C : ℕ`.
3. `theorem2_repaired_size_bound` and `theorem2_repaired_size_bound_pos`: scoping per-rule
   extractions to `B_val^{C, r}` restores the stated `O((e + 1) · (n + 1))` bound (and `O(e · n)`
   for `e ≥ 1, n ≥ 1`), with matching linear construction cost once `distinctElits` is bucketed in
   `O(n + |Π|)` time.
4. `theorem2_literal_size_bound`: sharp `O((e + 1) · (size + |A| · |R| + 1))` upper bound for the
   verbatim literal reduction.

## Main results

* `theorem2_literal_maxArity`, `theorem2_repaired_maxArity`: predicate arity `≤ 3`.
* `theorem2_repaired_size_bound`, `theorem2_repaired_size_bound_pos`: `O((e + 1) · (n + 1))` size
  bound for `reduceRepaired`.
* `theorem2_literal_not_linear_in_size`: refutation of `O(e · n)` for the verbatim literal
  reduction via `quadFamilyELP`.
* `theorem2_literal_size_bound`: sharp upper bound for `reduceLiteral`.
-/

public section

namespace Papers.arxiv_2001_01089

open Cslib.Logic.PL

universe u

/-! ### Predicate Arity Bound (`≤ 3`) -/

section Arity

variable {A : Type u} {n : ℕ}

/-- **Theorem 7 (Arity Bound, Literal Reduction)** (lines 949–966): every predicate occurring in
`reduceLiteral e P` has arity at most 3. -/
theorem theorem2_literal_maxArity [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    (reduceLiteral e P).maxArity ≤ 3 := by
  rw [NGProgram.maxArity_le_iff]
  intro r hr
  rw [reduceLiteral_rules] at hr
  simp only [List.mem_append] at hr
  rcases hr with (((h | h) | h) | h) | h
  · exact factsRules_arity_le e P r h
  · exact guessRules_arity_le r h
  · rw [mem_check1RulesLiteral_iff] at h
    rw [NGRule.maxArity_le_iff]
    rcases h with rfl | ⟨⟨r₀, idx⟩, _, rfl⟩ | rfl
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with h1 | rfl
      · exact Nat.le_trans (hValHead_arity_le .check1 a h1) (by omega)
      · simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.append_nil, List.mem_append] at ha
      rcases ha with h1 | h2
      · exact Nat.le_trans (bValAtoms_arity_le e .check1 a h1) (by omega)
      · exact bSatAtoms_arity_le idx RedVar.x RedVar.x (bitTerm false) r₀ a h2
    · intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.append_nil] at ha
      exact bRedAtoms_arity_le e .check1 P a ha
  · rw [mem_check2RulesLiteral_iff] at h
    rcases h with ⟨el, _, rfl | rfl | ⟨⟨r₀, idx⟩, _, rfl⟩ | rfl⟩
    · rw [NGRule.maxArity_le_iff]
      intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with h1 | rfl | rfl
      · exact Nat.le_trans (hValHead_arity_le (.check2 el) a h1) (by omega)
      · simp
      · simp
    · exact ngFact_maxArity_le (by simp)
    · rw [NGRule.maxArity_le_iff]
      intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.append_nil, List.mem_append] at ha
      rcases ha with h1 | h2
      · exact Nat.le_trans (bValAtoms_arity_le e (.check2 el) a h1) (by omega)
      · exact bSatAtoms_arity_le idx RedVar.x RedVar.x (bitTerm false) r₀ a h2
    · rw [NGRule.maxArity_le_iff]
      intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.append_nil] at ha
      exact bRedAtoms_arity_le e (.check2 el) P a ha
  · rw [mem_check3RulesLiteral_iff] at h
    rw [NGRule.maxArity_le_iff]
    rcases h with rfl | rfl | rfl | rfl | ⟨⟨r₀, idx⟩, _, rfl⟩ | rfl | rfl
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with h1 | rfl
      · exact Nat.le_trans (hValHead_arity_le .check3 a h1) (by omega)
      · simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.mem_singleton] at ha
      subst ha; simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with rfl | h1 | h2
      · simp
      · exact Nat.le_trans (bValAtoms_arity_le e .check3 a h1) (by omega)
      · exact bSatAtoms_arity_le idx RedVar.x RedVar.x (bitTerm false) r₀ a h2
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with rfl | h1
      · simp
      · exact bRedAtoms_arity_le e .check3 P a h1
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with rfl | h1
      · simp
      · exact check3ElitSatBody_arity_le P a h1

/-- **Theorem 7 (Arity Bound, Repaired Reduction)** (lines 949–966): every predicate occurring in
`reduceRepaired e P` has arity at most 3. -/
theorem theorem2_repaired_maxArity [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    (reduceRepaired e P).maxArity ≤ 3 := by
  rw [NGProgram.maxArity_le_iff]
  intro r hr
  rw [reduceRepaired_rules] at hr
  simp only [List.mem_append] at hr
  rcases hr with (((h | h) | h) | h) | h
  · exact factsRules_arity_le e P r h
  · exact guessRules_arity_le r h
  · rw [mem_check1RulesRepaired_iff] at h
    rw [NGRule.maxArity_le_iff]
    rcases h with rfl | ⟨⟨r₀, idx⟩, _, rfl⟩ | rfl
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with h1 | rfl
      · exact Nat.le_trans (hValHead_arity_le .check1 a h1) (by omega)
      · simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.append_nil, List.mem_append] at ha
      rcases ha with h1 | h2
      · exact Nat.le_trans (bValRuleAtoms_arity_le .check1 r₀ a h1) (by omega)
      · exact bSatAtoms_arity_le idx RedVar.x RedVar.x (bitTerm false) r₀ a h2
    · intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.append_nil] at ha
      exact bRedAtoms_arity_le e .check1 P a ha
  · rw [mem_check2RulesRepaired_iff] at h
    rw [NGRule.maxArity_le_iff]
    rcases h with ⟨el, _, rfl | rfl | ⟨⟨r₀, idx⟩, _, rfl⟩ | rfl⟩
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with h1 | rfl | rfl
      · exact Nat.le_trans (hValHead_arity_le (.check2 el) a h1) (by omega)
      · simp
      · simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.append_nil, List.mem_cons,
        List.mem_append] at ha
      rcases ha with rfl | h1 | h2
      · simp
      · exact Nat.le_trans (bValRuleAtoms_arity_le (.check2 el) r₀ a h1) (by omega)
      · exact bSatAtoms_arity_le idx RedVar.x RedVar.x (bitTerm false) r₀ a h2
    · intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.append_nil, List.mem_cons] at ha
      rcases ha with rfl | h1
      · simp
      · exact bRedAtoms_arity_le e (.check2 el) P a h1
  · rw [mem_check3RulesRepaired_iff] at h
    rw [NGRule.maxArity_le_iff]
    rcases h with rfl | rfl | rfl | rfl | ⟨⟨r₀, idx⟩, _, rfl⟩ | rfl | rfl
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with h1 | rfl
      · exact Nat.le_trans (hValHead_arity_le .check3 a h1) (by omega)
      · simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.nil_append, List.mem_singleton] at ha
      subst ha; simp
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with rfl | h1 | h2
      · simp
      · exact Nat.le_trans (bValRuleAtoms_arity_le .check3 r₀ a h1) (by omega)
      · exact bSatAtoms_arity_le idx RedVar.x RedVar.x (bitTerm false) r₀ a h2
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with rfl | h1
      · simp
      · exact bRedAtoms_arity_le e .check3 P a h1
    · intro a ha
      simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_singleton] at ha
      rcases ha with rfl | h1
      · simp
      · exact check3ElitSatBody_arity_le P a h1

end Arity

/-! ### Syntactic Size Bounds (Repaired `O((e+1)·(n+1))` and Literal `O((e+1)·(n+|A|·|R|+1))`) -/

section SizeBounds

variable {A : Type u} {n : ℕ}

private theorem sum_replicate_nat (m c : ℕ) : (List.replicate m c).sum = m * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.sum_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sum_map_le_mul_length {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_map_ge_mul_length {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, c ≤ f x) : l.length * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_zipIdx_map {α : Type*} (l : List α) (f : α → ℕ) (g : α × ℕ → ℕ)
    (h : ∀ p ∈ l.zipIdx, g p ≤ f p.1) :
    ((l.zipIdx).map g).sum ≤ (l.map f).sum := by
  have haux : ∀ (k : ℕ) (xs : List α), (∀ p ∈ xs.zipIdx k, g p ≤ f p.1) →
      ((xs.zipIdx k).map g).sum ≤ (xs.map f).sum := by
    intro k xs
    induction xs generalizing k with
    | nil => intro _; simp
    | cons x rest ih =>
      intro hxs
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hxs (x, k) (List.mem_cons_self ..))
        (ih (k + 1) fun p hp ↦ hxs p (List.mem_cons_of_mem _ hp))
  exact haux 0 l h

private theorem sum_map_mul_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem sum_map_mul_add_const {α : Type*} (l : List α) (f : α → ℕ) (c d : ℕ) :
    (l.map fun x ↦ c * f x + d).sum = c * (l.map f).sum + d * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private theorem bSatStepAtoms_size_le (ruleIdx j : ℕ) (varX varY : A → RedVar A)
    {prev next : RedTerm A} (hprev : prev.size ≤ 1) (hnext : next.size ≤ 1) (d : RuleDisjunct A) :
    ((bSatStepAtoms ruleIdx j varX varY prev next d).map NGAtom.size).sum ≤ 13 := by
  cases d with
  | headAtom c => simp; omega
  | bodyElem be =>
    cases be with
    | lit l =>
      rcases l with ⟨c, pol⟩
      cases pol <;> (simp; omega)
    | epistemic el =>
      rcases el with ⟨⟨c, pol⟩⟩
      cases pol <;> (simp; omega)
    | negEpistemic el =>
      rcases el with ⟨⟨c, pol⟩⟩
      cases pol <;> (simp; omega)

private theorem bSatChain_size_le (ruleIdx : ℕ) (varX varY : A → RedVar A)
    {finalTerm : RedTerm A} (hfin : finalTerm.size ≤ 1) (ds : List (RuleDisjunct A)) (j : ℕ)
    {prev : RedTerm A} (hprev : prev.size ≤ 1) :
    ((bSatChain ruleIdx varX varY finalTerm j prev ds).map NGAtom.size).sum ≤
      13 * ds.length + 4 := by
  induction ds generalizing j prev with
  | nil => simp; omega
  | cons d rest ih =>
    cases rest with
    | nil =>
      rw [bSatChain_singleton]
      have h := bSatStepAtoms_size_le ruleIdx j varX varY hprev hfin d
      simp only [List.length_singleton]
      omega
    | cons d' rest' =>
      rw [bSatChain_cons_cons, List.map_append, List.sum_append]
      have h1 := bSatStepAtoms_size_le ruleIdx j varX varY hprev
        (next := .var (.rAcc ruleIdx (j + 1))) (by simp) d
      have h2 := ih (j + 1) (prev := .var (.rAcc ruleIdx (j + 1))) (by simp)
      simp only [List.length_cons] at h2 ⊢
      omega

private theorem bSatAtoms_size_le (ruleIdx : ℕ) (varX varY : A → RedVar A) (b : Bool)
    (r : ElpRule A) :
    ((bSatAtoms ruleIdx varX varY (bitTerm b) r).map NGAtom.size).sum ≤ 13 * r.size := by
  rw [bSatAtoms_eq_chain]
  have h := bSatChain_size_le ruleIdx varX varY (finalTerm := bitTerm b) (by simp)
    r.disjuncts 0 (prev := bitTerm false) (by simp)
  rw [ElpRule.disjuncts_length] at h
  have hsize : r.size = 1 + r.head.length + r.body.length := by cases r; simp
  omega

private theorem bSsChain_size_le (l : List A) (j : ℕ) {prev : RedTerm A} (hprev : prev.size ≤ 1) :
    ((bSsChain j prev l).map NGAtom.size).sum ≤ 9 * l.length + 4 := by
  induction l generalizing j prev with
  | nil => simp; omega
  | cons a rest ih =>
    cases rest with
    | nil => simp; omega
    | cons a' rest' =>
      rw [bSsChain_cons_cons, List.map_append, List.sum_append]
      have h1 : (([ngLeq (.var (.y a)) (.var (.x a)),
          ngOr prev (.bitSub (.var (.x a)) (.var (.y a))) (.var (.ssN (j + 1)))]).map
            NGAtom.size).sum ≤ 9 := by
        simp; omega
      have h2 := ih (j + 1) (prev := .var (.ssN (j + 1))) (by simp)
      simp only [List.length_cons] at h2 ⊢
      omega

private theorem bSsAtoms_size_le (e : Fin n ≃ A) :
    ((bSsAtoms e).map NGAtom.size).sum ≤ 9 * n + 4 := by
  rw [bSsAtoms_eq_chain]
  have h := bSsChain_size_le ((List.finRange n).map e) 0 (prev := bitTerm false) (by simp)
  simpa using h

private theorem allRulesBSat_size_le (P : ELP A) :
    ((allRulesBSat P).map NGAtom.size).sum ≤ 13 * (P.rules.map ElpRule.size).sum := by
  rw [allRulesBSat_atomsSize]
  have h := sum_zipIdx_map P.rules (fun r ↦ 13 * r.size)
    (fun p ↦ ((bSatAtoms p.2 RedVar.x RedVar.y (bitTerm true) p.1).map NGAtom.size).sum)
    (fun p _ ↦ bSatAtoms_size_le p.2 RedVar.x RedVar.y true p.1)
  rwa [sum_map_mul_const] at h

private theorem bRedAtoms_size_le (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A) :
    ((bRedAtoms e ctx P).map NGAtom.size).sum ≤ 13 * P.size n + 4 := by
  rw [bRedAtoms_atomsSize, bValAtoms_atomsSize]
  have h2 := bSsAtoms_size_le e
  have h3 := allRulesBSat_size_le P
  have hS : P.size n = n + (P.rules.map ElpRule.size).sum := by cases P; simp
  omega

private theorem perRuleRepaired_size_sum_le (ctx : RedCtx A) (P : ELP A) {overhead : ℕ}
    (ho : 1 ≤ overhead) :
    ((P.rules.zipIdx).map fun p ↦
      overhead + (((bValRuleAtoms ctx p.1).map NGAtom.size).sum +
        ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)).sum ≤
      (15 + overhead) * (P.rules.map ElpRule.size).sum := by
  have h := sum_zipIdx_map P.rules (fun r ↦ (15 + overhead) * r.size)
    (fun p ↦ overhead + (((bValRuleAtoms ctx p.1).map NGAtom.size).sum +
      ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)) (by
    intro ⟨r, idx⟩ _
    dsimp only
    rw [bValRuleAtoms_atomsSize, ElpRule.atoms_length]
    have hb := bSatAtoms_size_le idx RedVar.x RedVar.x false r
    have hr : r.size = 1 + r.head.length + r.body.length := by cases r; simp
    have hmul : 16 * (r.head.length + r.body.length) ≤
        (15 + overhead) * (r.head.length + r.body.length) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (15 + overhead) * r.size =
        (15 + overhead) + (15 + overhead) * (r.head.length + r.body.length) := by
      rw [hr]; ring
    omega)
  rwa [sum_map_mul_const] at h

private theorem check1RulesRepaired_size_le (e : Fin n ≃ A) (P : ELP A) :
    ((check1RulesRepaired e P).map NGRule.size).sum ≤ 29 * P.size n + 14 := by
  rw [check1RulesRepaired_rules_size]
  have h2 := perRuleRepaired_size_sum_le .check1 P (overhead := 1) (by omega)
  have h3 := bRedAtoms_size_le e .check1 P
  have hS : P.size n = n + (P.rules.map ElpRule.size).sum := by cases P; simp
  omega

private theorem check2RulesRepaired_size_le [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ((check2RulesRepaired e P).map NGRule.size).sum ≤
      (distinctElits P).length * (32 * P.size n + 27) := by
  rw [check2RulesRepaired_rules_size]
  refine sum_map_le_mul_length (distinctElits P) _ (32 * P.size n + 27) ?_
  intro el _
  dsimp only
  have h2 := perRuleRepaired_size_sum_le (.check2 el) P (overhead := 4) (by omega)
  have h2' : ((P.rules.zipIdx).map fun p ↦
      1 + (3 + (((bValRuleAtoms (.check2 el) p.1).map NGAtom.size).sum +
        ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum))).sum =
      ((P.rules.zipIdx).map fun p ↦
        4 + (((bValRuleAtoms (.check2 el) p.1).map NGAtom.size).sum +
          ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)).sum := by
    congr 1; apply List.map_congr_left; intro p _; omega
  have h3 := bRedAtoms_size_le e (.check2 el) P
  have hS : P.size n = n + (P.rules.map ElpRule.size).sum := by cases P; simp
  omega

private theorem check3RulesRepaired_size_le [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ((check3RulesRepaired e P).map NGRule.size).sum ≤
      30 * P.size n + 11 * (distinctElits P).length + 33 := by
  rw [check3RulesRepaired_rules_size]
  have h2 := perRuleRepaired_size_sum_le .check3 P (overhead := 2) (by omega)
  have h2' : ((P.rules.zipIdx).map fun p ↦
      1 + (1 + (((bValRuleAtoms .check3 p.1).map NGAtom.size).sum +
        ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum))).sum =
      ((P.rules.zipIdx).map fun p ↦
        2 + (((bValRuleAtoms .check3 p.1).map NGAtom.size).sum +
          ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)).sum := by
    congr 1; apply List.map_congr_left; intro p _; omega
  have h3 := bRedAtoms_size_le e .check3 P
  have hc := check3ElitSatBody_atomsSize_le P
  have hS : P.size n = n + (P.rules.map ElpRule.size).sum := by cases P; simp
  omega

/-- **Theorem 7 (Repaired Size Bound, All `e, n ≥ 0`)** (lines 949–966): the syntactic size of
`reduceRepaired e P` is `O((e + 1) · (size + 1))`, specifically bounded by
`88 · (e + 1) · (P.size n + 1)`. -/
theorem theorem2_repaired_size_bound [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    (reduceRepaired e P).size ≤
      88 * ((distinctElits P).length + 1) * (P.size n + 1) := by
  rw [reduceRepaired_size, factsRules_rules_size, guessRules_rules_size]
  have h1 := check1RulesRepaired_size_le e P
  have h2 := check2RulesRepaired_size_le e P
  have h3 := check3RulesRepaired_size_le e P
  have hS : n ≤ P.size n := by cases P; simp
  set E := (distinctElits P).length
  set S := P.size n
  have hmul : 88 * (E + 1) * (S + 1) = 88 * (E * S) + 88 * E + 88 * S + 88 := by ring
  have h2' : E * (32 * S + 27) = 32 * (E * S) + 27 * E := by ring
  rw [hmul]
  rw [h2'] at h2
  omega

/-- **Theorem 7 (Repaired `O(e · n)` Form for `e ≥ 1, size ≥ 1`)**: whenever `P` contains at least
one epistemic literal and has positive size, `(reduceRepaired e P).size ≤ 223 · e · P.size n`. -/
theorem theorem2_repaired_size_bound_pos [DecidableEq A] (e : Fin n ≃ A) (P : ELP A)
    (he : 1 ≤ (distinctElits P).length) (hS : 1 ≤ P.size n) :
    (reduceRepaired e P).size ≤ 223 * ((distinctElits P).length * P.size n) := by
  rw [reduceRepaired_size, factsRules_rules_size, guessRules_rules_size]
  have h1 := check1RulesRepaired_size_le e P
  have h2 := check2RulesRepaired_size_le e P
  have h3 := check3RulesRepaired_size_le e P
  have hnS : n ≤ P.size n := by cases P; simp
  set E := (distinctElits P).length
  set S := P.size n
  have hE1 : E ≤ E * S := Nat.le_mul_of_pos_right E hS
  have hS1 : S ≤ E * S := Nat.le_mul_of_pos_left S he
  have h1ES : 1 ≤ E * S := Nat.mul_pos he hS
  have h2' : E * (32 * S + 27) = 32 * (E * S) + 27 * E := by ring
  rw [h2'] at h2
  omega

/-- Constructive time cost (token emission + linear `2n`-bucket deduplication pass `P.size n`)
for building `reduceRepaired e P`. -/
def reduceRepairedStepCost [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) : ℕ :=
  P.size n + (reduceRepaired e P).size

/-- **Theorem 7 (Repaired Construction Time Bound)**: constructing `reduceRepaired e P` takes at
most `89 · (e + 1) · (P.size n + 1)` elementary operations (linear bucket pass plus linear output
emission). -/
theorem theorem2_repaired_time_bound [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    reduceRepairedStepCost e P ≤
      89 * ((distinctElits P).length + 1) * (P.size n + 1) := by
  unfold reduceRepairedStepCost
  have h := theorem2_repaired_size_bound e P
  set E := (distinctElits P).length
  set S := P.size n
  have hS : S ≤ (E + 1) * (S + 1) := by
    have : 1 ≤ E + 1 := Nat.succ_pos E
    calc S ≤ S + 1 := Nat.le_succ S
      _ = 1 * (S + 1) := (Nat.one_mul _).symm
      _ ≤ (E + 1) * (S + 1) := Nat.mul_le_mul_right _ this
  have hmul : 89 * (E + 1) * (S + 1) = (E + 1) * (S + 1) + 88 * (E + 1) * (S + 1) := by ring
  rw [hmul]
  omega

private theorem perRuleLiteral_size_sum_le (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A)
    (overhead : ℕ) :
    ((P.rules.zipIdx).map fun p ↦
      overhead + (((bValAtoms e ctx).map NGAtom.size).sum +
        ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)).sum ≤
      (13 + overhead) * (P.rules.map ElpRule.size).sum + 3 * (n * P.rules.length) := by
  have h := sum_zipIdx_map P.rules (fun r ↦ (13 + overhead) * r.size + 3 * n)
    (fun p ↦ overhead + (((bValAtoms e ctx).map NGAtom.size).sum +
      ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)) (by
    intro ⟨r, idx⟩ _
    dsimp only
    rw [bValAtoms_atomsSize]
    have hb := bSatAtoms_size_le idx RedVar.x RedVar.x false r
    have hr : 1 ≤ r.size := by cases r; simp; omega
    have ho : overhead ≤ overhead * r.size := Nat.le_mul_of_pos_right overhead hr
    have hexp : (13 + overhead) * r.size = 13 * r.size + overhead * r.size := by ring
    omega)
  rw [sum_map_mul_add_const] at h
  have hmul : 3 * n * P.rules.length = 3 * (n * P.rules.length) := by ring
  omega

/-- Sharp quadratic upper bound for `check1RulesLiteral`. -/
private theorem check1RulesLiteral_size_le (e : Fin n ≃ A) (P : ELP A) :
    ((check1RulesLiteral e P).map NGRule.size).sum ≤
      29 * P.size n + 3 * (n * P.rules.length) + 14 := by
  rw [check1RulesLiteral_rules_size]
  have h2 := perRuleLiteral_size_sum_le e .check1 P 1
  have h3 := bRedAtoms_size_le e .check1 P
  have hS : P.size n = n + (P.rules.map ElpRule.size).sum := by cases P; simp
  omega

/-- Sharp quadratic upper bound for `check2RulesLiteral`. -/
private theorem check2RulesLiteral_size_le [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ((check2RulesLiteral e P).map NGRule.size).sum ≤
      (distinctElits P).length * (27 * P.size n + 3 * (n * P.rules.length) + 21) := by
  rw [check2RulesLiteral_rules_size]
  refine sum_map_le_mul_length (distinctElits P) _
    (27 * P.size n + 3 * (n * P.rules.length) + 21) ?_
  intro el _
  dsimp only
  have h2 := perRuleLiteral_size_sum_le e (.check2 el) P 1
  have h3 := bRedAtoms_size_le e (.check2 el) P
  have hS : P.size n = n + (P.rules.map ElpRule.size).sum := by cases P; simp
  omega

/-- Sharp quadratic upper bound for `check3RulesLiteral`. -/
private theorem check3RulesLiteral_size_le [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ((check3RulesLiteral e P).map NGRule.size).sum ≤
      28 * P.size n + 3 * (n * P.rules.length) + 11 * (distinctElits P).length + 33 := by
  rw [check3RulesLiteral_rules_size]
  have h2 := perRuleLiteral_size_sum_le e .check3 P 2
  have h2' : ((P.rules.zipIdx).map fun p ↦
      1 + (1 + (((bValAtoms e .check3).map NGAtom.size).sum +
        ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum))).sum =
      ((P.rules.zipIdx).map fun p ↦
        2 + (((bValAtoms e .check3).map NGAtom.size).sum +
          ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)).sum := by
    congr 1; apply List.map_congr_left; intro p _; omega
  have h3 := bRedAtoms_size_le e .check3 P
  have hc := check3ElitSatBody_atomsSize_le P
  have hS : P.size n = n + (P.rules.map ElpRule.size).sum := by cases P; simp
  omega

/-- **Theorem 7 (Sharp Literal Upper Bound)**: the verbatim literal reduction has size bounded by
`88 · (e + 1) · (P.size n + n · |R| + 1)`, reflecting the `n · |R|` contribution from full
`B_val^C(X)` in per-rule checks. -/
theorem theorem2_literal_size_bound [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    (reduceLiteral e P).size ≤
      88 * ((distinctElits P).length + 1) * (P.size n + n * P.rules.length + 1) := by
  rw [reduceLiteral_size, factsRules_rules_size, guessRules_rules_size]
  have h1 := check1RulesLiteral_size_le e P
  have h2 := check2RulesLiteral_size_le e P
  have h3 := check3RulesLiteral_size_le e P
  have hS : n ≤ P.size n := by cases P; simp
  set E := (distinctElits P).length
  set S := P.size n
  set Q := n * P.rules.length
  have h2' : E * (27 * S + 3 * Q + 21) = 27 * (E * S) + 3 * (E * Q) + 21 * E := by ring
  have hmul : 88 * (E + 1) * (S + Q + 1) =
      88 * (E * S) + 88 * (E * Q) + 88 * E + 88 * S + 88 * Q + 88 := by ring
  rw [h2'] at h2
  rw [hmul]
  omega

end SizeBounds

/-! ### Source Note Counterexample Family for Literal Theorem 7 -/

/-- Counterexample ELP family `quadFamilyELP k` on `k + 2` atoms with `k + 2` unit facts `i ←` and
one epistemic constraint `⊥ ← not 0`: satisfies `NoDuplicateAtoms`, has `|A| = k + 2 ≥ 2`, `e = 1`,
and linear input size `3k + 8`, yet the literal reduction `reduceLiteral` has quadratic size
`≥ 3(k + 2)²`. -/
def quadFamilyELP (k : ℕ) : ELP (Fin (k + 2)) where
  rules :=
    (List.finRange (k + 2)).map (fun i ↦ { head := [i], body := [] }) ++
    [{ head := [], body := [.epistemic ⟨(0, true)⟩] }]

theorem quadFamilyELP_noDuplicateAtoms (k : ℕ) : (quadFamilyELP k).NoDuplicateAtoms := by
  rw [ELP.noDuplicateAtoms_iff]
  intro r hr
  simp only [quadFamilyELP, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ⟨i, _, rfl⟩ | rfl <;> simp [ElpRule.noDuplicateAtoms_iff]

theorem quadFamilyELP_distinctElits_length (k : ℕ) :
    (distinctElits (quadFamilyELP k)).length = 1 := by
  have hel : (quadFamilyELP k).elitsList = [⟨(0, true)⟩] := by
    simp only [quadFamilyELP, ELP.elitsList_mk, List.flatMap_append, List.flatMap_map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ElpRule.elits_mk,
      List.filterMap_nil, List.filterMap_cons, ElpBodyElem.epistemicLit?_epistemic]
    have hnil : ((List.finRange (k + 2)).flatMap fun _ : Fin (k + 2) ↦
        ([] : List (EpistemicLit (Fin (k + 2))))) = [] := by
      simp
    rw [hnil, List.nil_append]
  rw [distinctElits_of_elitsList_singleton hel]
  rfl

theorem quadFamilyELP_size (k : ℕ) :
    (quadFamilyELP k).size (k + 2) = 3 * k + 8 := by
  simp only [quadFamilyELP, ELP.size_mk, List.map_append, List.sum_append, List.map_map]
  have h1 : (ElpRule.size ∘ fun i : Fin (k + 2) ↦
      ({ head := [i], body := [] } : ElpRule (Fin (k + 2)))) = fun _ ↦ 2 := by
    funext i; simp
  rw [h1, List.map_const', sum_replicate_nat, List.length_finRange]
  simp
  omega

/-- Lower bound: the literal reduction of `quadFamilyELP k` has size at least `3 * (k + 2)²`. -/
theorem quadFamilyELP_literal_size_ge (k : ℕ) :
    3 * ((k + 2) * (k + 2)) ≤
      (reduceLiteral (Equiv.refl (Fin (k + 2))) (quadFamilyELP k)).size := by
  rw [reduceLiteral_size, check1RulesLiteral_rules_size]
  have h1 := sum_map_ge_mul_length (quadFamilyELP k).rules.zipIdx
    (fun p ↦ 1 + (((bValAtoms (Equiv.refl (Fin (k + 2))) .check1).map NGAtom.size).sum +
      ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum))
    (3 * (k + 2)) (by
      intro ⟨r, idx⟩ _
      rw [bValAtoms_atomsSize]
      omega)
  have hlen : (quadFamilyELP k).rules.zipIdx.length = k + 3 := by
    simp [quadFamilyELP]
  rw [hlen] at h1
  have hmul : 3 * ((k + 2) * (k + 2)) ≤ (k + 3) * (3 * (k + 2)) := by
    have : (k + 3) * (3 * (k + 2)) = 3 * ((k + 2) * (k + 2)) + 3 * (k + 2) := by ring
    omega
  omega

/-- **Formalization Note Counterexample (Section 3.1, Theorem 7, lines 949–966)**: no constant
`C : ℕ` bounds the size of the verbatim literal reduction `reduceLiteral` by `C · (e · size)`,
even on `NoDuplicateAtoms` ELPs with `|A| ≥ 2` and `e = 1`. -/
theorem theorem2_literal_not_linear_in_size :
    ∀ C : ℕ, ∃ k : ℕ,
      (quadFamilyELP k).NoDuplicateAtoms ∧
      (distinctElits (quadFamilyELP k)).length = 1 ∧
      C * ((distinctElits (quadFamilyELP k)).length * (quadFamilyELP k).size (k + 2)) <
        (reduceLiteral (Equiv.refl (Fin (k + 2))) (quadFamilyELP k)).size := by
  intro C
  refine ⟨2 * C + 1, quadFamilyELP_noDuplicateAtoms _, quadFamilyELP_distinctElits_length _, ?_⟩
  rw [quadFamilyELP_distinctElits_length, one_mul, quadFamilyELP_size]
  have hge := quadFamilyELP_literal_size_ge (2 * C + 1)
  have hlt : C * (3 * (2 * C + 1) + 8) < 3 * ((2 * C + 1 + 2) * (2 * C + 1 + 2)) := by
    have h1 : C * (3 * (2 * C + 1) + 8) = 6 * (C * C) + 11 * C := by ring
    have h2 : 3 * ((2 * C + 1 + 2) * (2 * C + 1 + 2)) = 12 * (C * C) + 36 * C + 27 := by ring
    omega
  exact Nat.lt_of_lt_of_le hlt hge

/-- Concrete non-degenerate 2-atom witness for Theorem 7 on `quadFamilyELP 0` (`|A| = 2`, `e = 1`,
`size = 8`): instantiates the arity, size, positive `O(e · n)`, and time bounds simultaneously. -/
theorem quadFamilyELP_repaired_witness :
    (quadFamilyELP 0).NoDuplicateAtoms ∧
    (distinctElits (quadFamilyELP 0)).length = 1 ∧
    (quadFamilyELP 0).size 2 = 8 ∧
    (reduceRepaired (Equiv.refl (Fin 2)) (quadFamilyELP 0)).maxArity ≤ 3 ∧
    (reduceRepaired (Equiv.refl (Fin 2)) (quadFamilyELP 0)).size ≤ 223 * (1 * 8) ∧
    reduceRepairedStepCost (Equiv.refl (Fin 2)) (quadFamilyELP 0) ≤ 89 * 2 * 9 := by
  have he := quadFamilyELP_distinctElits_length 0
  have hs : (quadFamilyELP 0).size 2 = 8 := by simpa using quadFamilyELP_size 0
  have hpos := theorem2_repaired_size_bound_pos (Equiv.refl (Fin 2)) (quadFamilyELP 0)
    (by omega) (by omega)
  have htime := theorem2_repaired_time_bound (Equiv.refl (Fin 2)) (quadFamilyELP 0)
  rw [he, hs] at hpos htime
  exact ⟨quadFamilyELP_noDuplicateAtoms 0, he, hs,
    theorem2_repaired_maxArity (Equiv.refl (Fin 2)) (quadFamilyELP 0), hpos, htime⟩

end Papers.arxiv_2001_01089
