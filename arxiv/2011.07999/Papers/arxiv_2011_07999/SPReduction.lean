module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Díaz-Domínguez, Gonzalo Navarro, "A
   grammar compressor for collections of reads with applications to the construction of the
   BWT", arXiv:2011.07999, https://arxiv.org/abs/2011.07999. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2011_07999.StringIndependence

/-!
# Suffix-Pairing Grammar Reduction, Parse Trees, and Lemma 4 (`lem:stair`)

This module formalizes the grammar-size reduction step ("Reducing the grammar size",
`main.tex:167`) and **Lemma 4** (`\label{lem:stair}`, `main.tex:183-189`) of Diego Díaz-Domínguez
and Gonzalo Navarro, *A grammar compressor for collections of reads with applications to the
construction of the BWT* (`arXiv:2011.07999`).

## Main definitions

* `Rule`, `freshSymbol`, `replaceTrailingPair`: deterministic rules over `ℕ`-coded symbols and
  proper length-2 suffix replacement.
* `IsSPReduciblePair`, `spTargetId`, `spStep`, `SPReduces`, `IsSPNormalForm`: suffix-pairing (SP)
  grammar reduction, including dual-context reuse of existing length-2 rules (`main.tex:167`).
* `ParseTree`, `IsParseTree`, `IsRightStair`, `HasStairRules`: rose parse trees and right-leaning
  binary stair encapsulation of trailing children (`main.tex:184`).

## Main results

* `spMeasure_spStep_lt` and `exists_spNormalForm`: SP reduction strictly decreases
  `∑ r ∈ R, (|r.rhs| - 1)` and always terminates in an SP normal form.
* `spStep_preserves_expansion`: every SP step preserves the terminal expansion of every symbol.
* `lemma_stair`: **Lemma 4** (`\label{lem:stair}`, `main.tex:183-189`), proving that if all
  suffixes of an `LMSg` rule `X → F` up to position `k` (`1 ≤ k`, `k + 2 ≤ |F|`, i.e. 1-based
  `1 < k₁ ≤ |F| - 1`) appear as suffixes of another distinct rule, then in every parse tree of any
  SP normal form, the last `|F| - k` original children of `X` are recursively encapsulated from
  right to left in binary internal nodes.
-/

public section

namespace Papers.arxiv_2011_07999

section SPReduction

/-- A deterministic grammar rule `lhs → rhs` over `ℕ`-coded symbols (`main.tex:126,167`). -/
@[ext]
structure Rule where
  /-- Left-hand side nonterminal identifier. -/
  lhs : ℕ
  /-- Right-hand side sequence of symbols. -/
  rhs : List ℕ
  deriving DecidableEq, Repr

/-- Strictly fresh symbol ID larger than every `lhs` and every RHS symbol occurring in `R`. -/
def freshSymbol (R : List Rule) : ℕ :=
  1 + R.foldl (fun acc r => max acc (max r.lhs (r.rhs.foldl max 0))) 0

/-- Helper: `foldl max` is at least its initial accumulator. -/
private theorem le_foldl_max (l : List ℕ) (acc : ℕ) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left acc x) (ih (max acc x))

/-- Helper: every element of `l` is bounded by `l.foldl max acc`. -/
private theorem mem_le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) (acc : ℕ) :
    x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp at hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact le_trans (le_max_right acc x) (le_foldl_max rest (max acc x))
    · exact ih hrest (max acc y)

/-- Helper: rule-list `foldl max` is monotone in its accumulator. -/
private theorem le_foldl_rule_max (R : List Rule) (acc : ℕ) :
    acc ≤ R.foldl (fun a r => max a (max r.lhs (r.rhs.foldl max 0))) acc := by
  induction R generalizing acc with
  | nil => exact le_rfl
  | cons r rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

/-- Helper: `foldl max` over rules is monotone under pointwise upper bounds. -/
private theorem foldl_rule_max_le_of_forall {R : List Rule} {acc bound : ℕ}
    (hacc : acc ≤ bound)
    (hR : ∀ r ∈ R, r.lhs ≤ bound ∧ ∀ s ∈ r.rhs, s ≤ bound) :
    R.foldl (fun a r => max a (max r.lhs (r.rhs.foldl max 0))) acc ≤ bound := by
  induction R generalizing acc with
  | nil => exact hacc
  | cons r rest ih =>
    simp only [List.foldl_cons]
    have hr := hR r (List.mem_cons_self ..)
    have hrhs : r.rhs.foldl max 0 ≤ bound := by
      suffices ∀ (l : List ℕ) (a : ℕ), a ≤ bound → (∀ s ∈ l, s ≤ bound) → l.foldl max a ≤ bound
        from this r.rhs 0 (Nat.zero_le _) hr.2
      intro l
      induction l with
      | nil => intro a ha _; exact ha
      | cons x xs ihx =>
        intro a ha hx
        simp only [List.foldl_cons]
        exact ihx (max a x) (max_le ha (hx x (List.mem_cons_self ..)))
          (fun s hs => hx s (List.mem_cons_of_mem x hs))
    exact ih (max_le hacc (max_le hr.1 hrhs)) (fun r' hr' => hR r' (List.mem_cons_of_mem r hr'))

/-- Every rule's `lhs` is strictly smaller than `freshSymbol R`. -/
theorem lhs_lt_freshSymbol {R : List Rule} {r : Rule} (hr : r ∈ R) :
    r.lhs < freshSymbol R := by
  suffices ∀ (acc : ℕ), r.lhs ≤ R.foldl (fun a r => max a (max r.lhs (r.rhs.foldl max 0))) acc by
    have := this 0
    simp only [freshSymbol]; omega
  intro acc
  induction R generalizing acc with
  | nil => simp at hr
  | cons r' rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hrest
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_foldl_rule_max rest _)
    · exact ih hrest _

/-- Every symbol appearing in any rule's `rhs` is strictly smaller than `freshSymbol R`. -/
theorem rhs_mem_lt_freshSymbol {R : List Rule} {r : Rule} (hr : r ∈ R) {s : ℕ} (hs : s ∈ r.rhs) :
    s < freshSymbol R := by
  suffices ∀ (acc : ℕ), s ≤ R.foldl (fun a r => max a (max r.lhs (r.rhs.foldl max 0))) acc by
    have := this 0
    simp only [freshSymbol]; omega
  intro acc
  induction R generalizing acc with
  | nil => simp at hr
  | cons r' rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hrest
    · have h1 : s ≤ r.rhs.foldl max 0 := mem_le_foldl_max hs 0
      exact le_trans (le_trans h1 (le_trans (le_max_right _ _) (le_max_right _ _)))
        (le_foldl_rule_max rest _)
    · exact ih hrest _

/-- Replaces the proper length-2 suffix `[a, b]` of `rhs` (when `3 ≤ rhs.length`) by `[z]`,
leaving all other right-hand sides unchanged (`main.tex:167`). -/
def replaceTrailingPair (a b z : ℕ) (rhs : List ℕ) : List ℕ :=
  if 3 ≤ rhs.length ∧ [a, b] <:+ rhs then
    rhs.take (rhs.length - 2) ++ [z]
  else
    rhs

/-- Evaluation of `replaceTrailingPair` when `3 ≤ rhs.length` and `[a, b] <:+ rhs`. -/
theorem replaceTrailingPair_of_pos {a b z : ℕ} {rhs : List ℕ}
    (h3 : 3 ≤ rhs.length) (hsuf : [a, b] <:+ rhs) :
    replaceTrailingPair a b z rhs = rhs.take (rhs.length - 2) ++ [z] := by
  unfold replaceTrailingPair
  exact ite_eq_left_iff.mpr (fun h => absurd ⟨h3, hsuf⟩ h)

/-- Evaluation of `replaceTrailingPair` when the condition does not hold. -/
theorem replaceTrailingPair_of_neg {a b z : ℕ} {rhs : List ℕ}
    (h : ¬(3 ≤ rhs.length ∧ [a, b] <:+ rhs)) :
    replaceTrailingPair a b z rhs = rhs := by
  unfold replaceTrailingPair
  exact ite_eq_right_iff.mpr (fun hc => absurd hc h)

/-- Decomposition of a list ending with `[a, b]`. -/
theorem take_sub_two_append_pair {rhs : List ℕ} {a b : ℕ} (hsuf : [a, b] <:+ rhs) :
    rhs.take (rhs.length - 2) ++ [a, b] = rhs := by
  rcases hsuf with ⟨p, rfl⟩
  have hlen : (p ++ [a, b]).length - 2 = p.length := by simp
  rw [hlen, List.take_left]

/-- Length of `replaceTrailingPair a b z rhs` when the condition fires. -/
theorem length_replaceTrailingPair_of_pos {a b z : ℕ} {rhs : List ℕ}
    (h3 : 3 ≤ rhs.length) (hsuf : [a, b] <:+ rhs) :
    (replaceTrailingPair a b z rhs).length = rhs.length - 1 := by
  rw [replaceTrailingPair_of_pos h3 hsuf, List.length_append, List.length_take,
    List.length_singleton]
  omega

/-- `replaceTrailingPair` preserves `2 ≤ rhs.length`. -/
theorem two_le_length_replaceTrailingPair {a b z : ℕ} {rhs : List ℕ} (h2 : 2 ≤ rhs.length) :
    2 ≤ (replaceTrailingPair a b z rhs).length := by
  by_cases h : 3 ≤ rhs.length ∧ [a, b] <:+ rhs
  · rw [length_replaceTrailingPair_of_pos h.1 h.2]; omega
  · rw [replaceTrailingPair_of_neg h]; exact h2

/-- A pair `(a, b)` is SP-reducible in `R` (`main.tex:167`) iff it occurs as a suffix of at least
two rules in `R`, and as a proper suffix (length `≥ 3`) of at least one rule in `R`. -/
def IsSPReduciblePair (R : List Rule) (a b : ℕ) : Prop :=
  2 ≤ (R.filter (fun r => decide ([a, b] <:+ r.rhs))).length ∧
    ∃ r ∈ R, 3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs

/-- Characterization of `IsSPReduciblePair`. -/
theorem isSPReduciblePair_iff {R : List Rule} {a b : ℕ} :
    IsSPReduciblePair R a b ↔
      2 ≤ (R.filter (fun r => decide ([a, b] <:+ r.rhs))).length ∧
        ∃ r ∈ R, 3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs :=
  Iff.rfl

/-- Upper bound on `freshSymbol R` from a uniform upper bound on all rule LHSs and RHS symbols. -/
theorem freshSymbol_le_of_forall {R : List Rule} {bound : ℕ}
    (hR : ∀ r ∈ R, r.lhs ≤ bound ∧ ∀ s ∈ r.rhs, s ≤ bound) :
    freshSymbol R ≤ bound + 1 := by
  have h := foldl_rule_max_le_of_forall (Nat.zero_le bound) hR
  simp only [freshSymbol]
  omega

/-- Target nonterminal ID used by `spStep R a b`: reuses the LHS of an existing rule with
`rhs = [a, b]` if present (dual context), otherwise allocates `freshSymbol R` (`main.tex:167`). -/
def spTargetId (R : List Rule) (a b : ℕ) : ℕ :=
  match R.find? (fun r => decide (r.rhs = [a, b])) with
  | some r₀ => r₀.lhs
  | none => freshSymbol R

/-- One suffix-pairing (SP) reduction step on pair `(a, b)` (`main.tex:167`). -/
def spStep (R : List Rule) (a b : ℕ) : List Rule :=
  let z := spTargetId R a b
  let mapped := R.map fun r => ⟨r.lhs, replaceTrailingPair a b z r.rhs⟩
  match R.find? (fun r => decide (r.rhs = [a, b])) with
  | some _ => mapped
  | none => mapped ++ [⟨z, [a, b]⟩]

/-- When no existing rule has `rhs = [a, b]`, `spTargetId R a b = freshSymbol R`. -/
theorem spTargetId_of_forall_rhs_ne {R : List Rule} {a b : ℕ}
    (hnone : ∀ r ∈ R, r.rhs ≠ [a, b]) :
    spTargetId R a b = freshSymbol R := by
  have hfind : R.find? (fun r => decide (r.rhs = [a, b])) = none :=
    List.find?_eq_none.mpr fun r hr => by simp [hnone r hr]
  simp [spTargetId, hfind]

/-- Explicit formula for `spStep R a b` when no existing rule has `rhs = [a, b]`. -/
theorem spStep_of_forall_rhs_ne {R : List Rule} {a b : ℕ}
    (hnone : ∀ r ∈ R, r.rhs ≠ [a, b]) :
    spStep R a b =
      (R.map fun r => ⟨r.lhs, replaceTrailingPair a b (freshSymbol R) r.rhs⟩) ++
        [⟨freshSymbol R, [a, b]⟩] := by
  have hfind : R.find? (fun r => decide (r.rhs = [a, b])) = none := by
    refine List.find?_eq_none.mpr fun r hr => ?_
    simp [hnone r hr]
  simp [spStep, spTargetId, hfind]

/-- When a unique LHS in `R` has `rhs = [a, b]`, `spTargetId R a b` reuses that LHS. -/
theorem spTargetId_eq_of_unique_rhs_eq {R : List Rule} {a b : ℕ} {r₀ : Rule}
    (hr₀ : r₀ ∈ R) (hr₀_rhs : r₀.rhs = [a, b])
    (huniq : ∀ r ∈ R, r.rhs = [a, b] → r.lhs = r₀.lhs) :
    spTargetId R a b = r₀.lhs := by
  have hne : R.find? (fun r => decide (r.rhs = [a, b])) ≠ none := by
    intro h0
    have := List.find?_eq_none.mp h0 r₀ hr₀
    simp [hr₀_rhs] at this
  obtain ⟨r₁, hfind⟩ := Option.ne_none_iff_exists'.mp hne
  have hr₁_mem := List.mem_of_find?_eq_some hfind
  have hr₁_rhs : r₁.rhs = [a, b] := by simpa using List.find?_some hfind
  simp only [spTargetId, hfind]
  exact huniq r₁ hr₁_mem hr₁_rhs

/-- Explicit formula for `spStep R a b` when some existing rule already has `rhs = [a, b]`. -/
theorem spStep_of_exists_rhs_eq {R : List Rule} {a b : ℕ}
    (hex : ∃ r ∈ R, r.rhs = [a, b]) :
    spStep R a b = R.map fun r => ⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩ := by
  rcases hex with ⟨r₀, hr₀, hr₀_rhs⟩
  have hne : R.find? (fun r => decide (r.rhs = [a, b])) ≠ none := by
    intro h0
    have := List.find?_eq_none.mp h0 r₀ hr₀
    simp [hr₀_rhs] at this
  obtain ⟨r₁, hfind⟩ := Option.ne_none_iff_exists'.mp hne
  simp [spStep, hfind]

/-- Termination measure for SP reduction: `∑ r ∈ R, (|r.rhs| - 1)`. -/
def spMeasure (R : List Rule) : ℕ :=
  (R.map (fun r => r.rhs.length - 1)).sum

/-- Helper: mapping `replaceTrailingPair` decreases `spMeasure` by the exact number of rules
matching `3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs`. -/
private theorem spMeasure_map_replace (R : List Rule) (a b z : ℕ)
    (h2 : ∀ r ∈ R, 2 ≤ r.rhs.length) :
    spMeasure (R.map fun r => ⟨r.lhs, replaceTrailingPair a b z r.rhs⟩) +
      (R.filter fun r => decide (3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs)).length =
      spMeasure R := by
  induction R with
  | nil => simp [spMeasure]
  | cons r rest ih =>
    have hr2 : 2 ≤ r.rhs.length := h2 r (List.mem_cons_self ..)
    have hrest2 : ∀ r' ∈ rest, 2 ≤ r'.rhs.length :=
      fun r' hr' => h2 r' (List.mem_cons_of_mem r hr')
    have hih := ih hrest2
    simp only [spMeasure, List.map_cons, List.sum_cons, List.filter_cons] at hih ⊢
    by_cases h : 3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs
    · have hdec : decide (3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs) = true := decide_eq_true h
      rw [hdec, ite_eq_left_iff.mpr (fun hn => absurd rfl hn), List.length_cons,
        length_replaceTrailingPair_of_pos h.1 h.2]
      have h3 := h.1
      omega
    · have hdec : decide (3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs) = false := decide_eq_false h
      rw [hdec, replaceTrailingPair_of_neg h]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- **SP termination decrease**: every valid `spStep` strictly decreases `spMeasure`. -/
theorem spMeasure_spStep_lt {R : List Rule} {a b : ℕ}
    (h2 : ∀ r ∈ R, 2 ≤ r.rhs.length) (hred : IsSPReduciblePair R a b) :
    spMeasure (spStep R a b) < spMeasure R := by
  have hmap := spMeasure_map_replace R a b (spTargetId R a b) h2
  rcases hred with ⟨hcnt, r_prop, hr_mem, hr3, hrsuf⟩
  cases hfind : R.find? (fun r => decide (r.rhs = [a, b])) with
  | some r₀ =>
    have hstep : spStep R a b =
        R.map fun r => ⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩ := by
      simp [spStep, hfind]
    rw [hstep]
    have hpos : 0 < (R.filter fun r => decide (3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs)).length :=
      List.length_pos_of_mem (a := r_prop)
        (List.mem_filter.mpr ⟨hr_mem, decide_eq_true ⟨hr3, hrsuf⟩⟩)
    omega
  | none =>
    have hstep : spStep R a b =
        (R.map fun r => ⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩) ++
          [⟨spTargetId R a b, [a, b]⟩] := by
      simp [spStep, hfind]
    rw [hstep]
    have hnone : ∀ r ∈ R, r.rhs ≠ [a, b] := by
      intro r hr heq
      have := List.find?_eq_none.mp hfind r hr
      simp [heq] at this
    have hfeq : R.filter (fun r => decide (3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs)) =
        R.filter (fun r => decide ([a, b] <:+ r.rhs)) := by
      refine List.filter_congr fun r hr => ?_
      simp only [decide_eq_decide]
      constructor
      · exact fun h => h.2
      · intro hsuf
        refine ⟨?_, hsuf⟩
        have hlen2 : 2 ≤ r.rhs.length := h2 r hr
        by_contra hlt3
        have hlen_eq : r.rhs.length = 2 := by omega
        have hpair := take_sub_two_append_pair hsuf
        rw [hlen_eq] at hpair
        simp at hpair
        exact hnone r hr hpair.symm
    have hadd :
        spMeasure ((R.map fun r => ⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩) ++
          [⟨spTargetId R a b, [a, b]⟩]) =
        spMeasure (R.map fun r =>
          ⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩) + 1 := by
      simp [spMeasure]
    rw [hadd]
    rw [hfeq] at hmap
    omega

/-- `spStep` preserves `2 ≤ r.rhs.length` on every rule. -/
theorem spStep_preserves_two_le {R : List Rule} {a b : ℕ}
    (h2 : ∀ r ∈ R, 2 ≤ r.rhs.length) :
    ∀ r ∈ spStep R a b, 2 ≤ r.rhs.length := by
  intro r hr
  cases hfind : R.find? (fun r => decide (r.rhs = [a, b])) with
  | some r₀ =>
    simp only [spStep, hfind, List.mem_map] at hr
    rcases hr with ⟨r', hr', rfl⟩
    exact two_le_length_replaceTrailingPair (h2 r' hr')
  | none =>
    simp only [spStep, hfind, List.mem_append, List.mem_map, List.mem_singleton] at hr
    rcases hr with ⟨r', hr', rfl⟩ | rfl
    · exact two_le_length_replaceTrailingPair (h2 r' hr')
    · simp

/-- `spStep` preserves distinctness of left-hand sides. -/
theorem spStep_preserves_nodup_lhs {R : List Rule} {a b : ℕ}
    (hnd : (R.map Rule.lhs).Nodup) :
    ((spStep R a b).map Rule.lhs).Nodup := by
  have hmap_lhs :
      (R.map (fun r => (⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩ : Rule))).map
        Rule.lhs = R.map Rule.lhs := by
    simp [List.map_map, Function.comp_def]
  cases hfind : R.find? (fun r => decide (r.rhs = [a, b])) with
  | some r₀ =>
    simp only [spStep, hfind]
    change ((R.map fun r => (⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩ : Rule))).map
      Rule.lhs |>.Nodup
    rw [hmap_lhs]
    exact hnd
  | none =>
    simp only [spStep, hfind, List.map_append, List.map_singleton]
    have htid : spTargetId R a b = freshSymbol R := by simp [spTargetId, hfind]
    have hmap' :
        (R.map (fun r => (⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩ : Rule))).map
          Rule.lhs = R.map Rule.lhs := hmap_lhs
    rw [hmap', List.nodup_append]
    refine ⟨hnd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy; subst heq
    rcases List.mem_map.mp hx with ⟨r, hr, hrl⟩
    have hlt := lhs_lt_freshSymbol hr
    rw [htid] at hrl
    omega

/-- Every rule in `R` has its updated counterpart in `spStep R a b`. -/
theorem spStep_rule_of_mem {R : List Rule} {a b : ℕ} {r : Rule} (hr : r ∈ R) :
    ⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩ ∈ spStep R a b := by
  cases hfind : R.find? (fun r => decide (r.rhs = [a, b])) with
  | some r₀ =>
    simp only [spStep, hfind]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  | none =>
    simp only [spStep, hfind, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- Every rule of length `≤ 2` is permanently unchanged by `spStep`. -/
theorem spStep_mem_of_length_le_two {R : List Rule} {a b : ℕ} {r : Rule} (hr : r ∈ R)
    (hlen : r.rhs.length ≤ 2) : r ∈ spStep R a b := by
  have h := spStep_rule_of_mem (a := a) (b := b) hr
  rw [replaceTrailingPair_of_neg (by omega)] at h
  exact h

/-- In `spStep R a b`, the length-2 rule `⟨spTargetId R a b, [a, b]⟩` is always present. -/
theorem spStep_target_rule_mem {R : List Rule} {a b : ℕ} :
    ⟨spTargetId R a b, [a, b]⟩ ∈ spStep R a b := by
  cases hfind : R.find? (fun r => decide (r.rhs = [a, b])) with
  | some r₀ =>
    have hmem : r₀ ∈ R := List.mem_of_find?_eq_some hfind
    have hsome := List.find?_some hfind
    have hrhs : r₀.rhs = [a, b] := of_decide_eq_true hsome
    have htid : spTargetId R a b = r₀.lhs := by simp [spTargetId, hfind]
    rw [htid]
    have hr0_eq : (⟨r₀.lhs, [a, b]⟩ : Rule) = r₀ := by cases r₀; simp at hrhs; simp [hrhs]
    rw [hr0_eq]
    exact spStep_mem_of_length_le_two hmem (by rw [hrhs]; simp)
  | none =>
    simp [spStep, hfind]

/-- Every rule with `r.lhs` unique in `R` is uniquely determined by its `lhs`. -/
theorem rule_eq_of_lhs_eq {R : List Rule} (hnd : (R.map Rule.lhs).Nodup)
    {r₁ r₂ : Rule} (h1 : r₁ ∈ R) (h2 : r₂ ∈ R) (hlhs : r₁.lhs = r₂.lhs) : r₁ = r₂ := by
  induction R with
  | nil => simp at h1
  | cons r rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd (hlhs ▸ List.mem_map_of_mem h2') hnd.1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd (hlhs.symm ▸ List.mem_map_of_mem h1') hnd.1
      · exact ih hnd.2 h1' h2'

/-- **Expansion preservation**: any valid `spStep` preserves the terminal expansion of every symbol
occurring in `R`. -/
theorem spStep_preserves_expansion {α : Type*} {R : List Rule} {a b : ℕ} {exp : ℕ → List α}
    (hred : IsSPReduciblePair R a b)
    (hexp : ∀ r ∈ R, exp r.lhs = expandPhrase exp r.rhs) :
    ∃ exp' : ℕ → List α,
      (∀ s < freshSymbol R, exp' s = exp s) ∧
      (∀ r ∈ spStep R a b, exp' r.lhs = expandPhrase exp' r.rhs) := by
  rcases hred with ⟨_, r_wit, hr_wit, _, hsuf_wit⟩
  have ha_lt : a < freshSymbol R :=
    rhs_mem_lt_freshSymbol hr_wit (hsuf_wit.subset (by simp))
  have hb_lt : b < freshSymbol R :=
    rhs_mem_lt_freshSymbol hr_wit (hsuf_wit.subset (by simp))
  cases hfind : R.find? (fun r => decide (r.rhs = [a, b])) with
  | some r₀ =>
    refine ⟨exp, fun _ _ => rfl, ?_⟩
    have hmem : r₀ ∈ R := List.mem_of_find?_eq_some hfind
    have hsome := List.find?_some hfind
    have hrhs : r₀.rhs = [a, b] := of_decide_eq_true hsome
    have hr0_exp : exp r₀.lhs = exp a ++ exp b := by
      have h := hexp r₀ hmem
      rw [hrhs, expandPhrase_pair] at h
      exact h
    have htid : spTargetId R a b = r₀.lhs := by simp [spTargetId, hfind]
    intro r hr
    simp only [spStep, hfind, List.mem_map] at hr
    rcases hr with ⟨r', hr', rfl⟩
    simp only [htid]
    by_cases hc : 3 ≤ r'.rhs.length ∧ [a, b] <:+ r'.rhs
    · rw [replaceTrailingPair_of_pos hc.1 hc.2, expandPhrase_append, expandPhrase_singleton,
        hr0_exp]
      have hsplit := take_sub_two_append_pair hc.2
      have h := hexp r' hr'
      rw [← hsplit, expandPhrase_append, expandPhrase_pair] at h
      exact h
    · rw [replaceTrailingPair_of_neg hc]
      exact hexp r' hr'
  | none =>
    let z := freshSymbol R
    let exp' : ℕ → List α := fun s => if s = z then exp a ++ exp b else exp s
    have htid : spTargetId R a b = z := by simp only [spTargetId, hfind, z]
    have hagree : ∀ s < freshSymbol R, exp' s = exp s := fun s hs => by
      simp only [exp', z]
      exact ite_eq_right_iff.mpr (fun heq => by omega)
    have hphrase_eq : ∀ (r' : Rule), r' ∈ R → ∀ l : List ℕ, (∀ s ∈ l, s ∈ r'.rhs) →
        expandPhrase exp' l = expandPhrase exp l :=
      fun r' hr' l hl => expandPhrase_congr fun s hs =>
        hagree s (rhs_mem_lt_freshSymbol hr' (hl s hs))
    refine ⟨exp', hagree, ?_⟩
    intro r hr
    simp only [spStep, hfind, List.mem_append, List.mem_map, List.mem_singleton] at hr
    rcases hr with ⟨r', hr', rfl⟩ | rfl
    · simp only [htid]
      have hlhs : exp' r'.lhs = exp r'.lhs := hagree r'.lhs (lhs_lt_freshSymbol hr')
      rw [hlhs]
      by_cases hc : 3 ≤ r'.rhs.length ∧ [a, b] <:+ r'.rhs
      · rw [replaceTrailingPair_of_pos hc.1 hc.2, expandPhrase_append, expandPhrase_singleton]
        have hz_eq : exp' z = exp a ++ exp b := by simp [exp']
        rw [hz_eq, hphrase_eq r' hr' _ (fun s hs => List.mem_of_mem_take hs)]
        have hsplit := take_sub_two_append_pair hc.2
        have h := hexp r' hr'
        rw [← hsplit, expandPhrase_append, expandPhrase_pair] at h
        exact h
      · rw [replaceTrailingPair_of_neg hc, hphrase_eq r' hr' r'.rhs (fun _ hs => hs)]
        exact hexp r' hr'
    · simp only [htid]
      have hz_eq : exp' z = exp a ++ exp b := by simp [exp']
      rw [hz_eq, expandPhrase_pair, hagree a ha_lt, hagree b hb_lt]

/-- Single SP reduction relation on rule sets. -/
def SPStepRel (R₁ R₂ : List Rule) : Prop :=
  ∃ a b, IsSPReduciblePair R₁ a b ∧ R₂ = spStep R₁ a b

/-- Reflexive-transitive closure of SP reduction (`main.tex:167`). -/
def SPReduces (R₀ R : List Rule) : Prop :=
  Relation.ReflTransGen SPStepRel R₀ R

/-- Reflexivity of `SPReduces`. -/
theorem SPReduces.refl (R : List Rule) : SPReduces R R :=
  Relation.ReflTransGen.refl

/-- Single SP reduction step lifts to `SPReduces`. -/
theorem SPReduces.single {R : List Rule} {a b : ℕ} (hred : IsSPReduciblePair R a b) :
    SPReduces R (spStep R a b) :=
  Relation.ReflTransGen.single ⟨a, b, hred, rfl⟩

/-- Appending one SP reduction step to an existing `SPReduces` derivation. -/
theorem SPReduces.tail {R₀ R₁ : List Rule} {a b : ℕ}
    (h : SPReduces R₀ R₁) (hred : IsSPReduciblePair R₁ a b) :
    SPReduces R₀ (spStep R₁ a b) :=
  Relation.ReflTransGen.tail h ⟨a, b, hred, rfl⟩

/-- Transitivity of `SPReduces`. -/
theorem SPReduces.trans {R₀ R₁ R₂ : List Rule}
    (h₁ : SPReduces R₀ R₁) (h₂ : SPReduces R₁ R₂) : SPReduces R₀ R₂ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Induction principle for `SPReduces`. -/
theorem SPReduces.induction {R₀ R : List Rule} {P : List Rule → Prop}
    (hred : SPReduces R₀ R) (hbase : P R₀)
    (hstep : ∀ {R₁ a b}, SPReduces R₀ R₁ → IsSPReduciblePair R₁ a b → P R₁ →
      P (spStep R₁ a b)) : P R := by
  induction hred with
  | refl => exact hbase
  | tail hprev hst ih =>
    rcases hst with ⟨a, b, hpair, rfl⟩
    exact hstep hprev hpair ih

/-- A rule set `R` is in SP normal form when no length-2 suffix is SP-reducible (`main.tex:167`). -/
def IsSPNormalForm (R : List Rule) : Prop :=
  ∀ a b, ¬IsSPReduciblePair R a b

/-- Characterization of `IsSPNormalForm`. -/
theorem isSPNormalForm_iff {R : List Rule} :
    IsSPNormalForm R ↔ ∀ a b, ¬IsSPReduciblePair R a b :=
  Iff.rfl

/-- **SP termination**: every rule set with RHS lengths `≥ 2` reduces to an SP normal form in
finitely many SP steps. -/
theorem exists_spNormalForm (R₀ : List Rule) (h2 : ∀ r ∈ R₀, 2 ≤ r.rhs.length) :
    ∃ R, SPReduces R₀ R ∧ IsSPNormalForm R := by
  classical
  suffices ∀ (m : ℕ) (R : List Rule), spMeasure R ≤ m → (∀ r ∈ R, 2 ≤ r.rhs.length) →
      ∃ R', SPReduces R R' ∧ IsSPNormalForm R' from
    this (spMeasure R₀) R₀ le_rfl h2
  intro m
  induction m with
  | zero =>
    intro R hm hR2
    refine ⟨R, Relation.ReflTransGen.refl, fun a b hred => ?_⟩
    have := spMeasure_spStep_lt hR2 hred
    omega
  | succ m ih =>
    intro R hm hR2
    by_cases hnf : IsSPNormalForm R
    · exact ⟨R, Relation.ReflTransGen.refl, hnf⟩
    · simp only [IsSPNormalForm] at hnf
      push Not at hnf
      rcases hnf with ⟨a, b, hred⟩
      have hlt := spMeasure_spStep_lt hR2 hred
      obtain ⟨R', hreduces, hnf'⟩ := ih (spStep R a b) (by omega) (spStep_preserves_two_le hR2)
      exact ⟨R', Relation.ReflTransGen.head ⟨a, b, hred, rfl⟩ hreduces, hnf'⟩

/-- `freshSymbol` never decreases under `spStep`. -/
theorem freshSymbol_le_spStep {R : List Rule} {a b : ℕ} :
    freshSymbol R ≤ freshSymbol (spStep R a b) := by
  cases hfind : R.find? (fun r => decide (r.rhs = [a, b])) with
  | none =>
    have hmem : ⟨freshSymbol R, [a, b]⟩ ∈ spStep R a b := by
      simpa [spTargetId, hfind] using spStep_target_rule_mem (R := R) (a := a) (b := b)
    exact (lhs_lt_freshSymbol hmem).le
  | some r₀ =>
    have hr0_mem : r₀ ∈ R := List.mem_of_find?_eq_some hfind
    have hsome := List.find?_some hfind
    have hr0_rhs : r₀.rhs = [a, b] := of_decide_eq_true hsome
    have hr0_in : r₀ ∈ spStep R a b := spStep_mem_of_length_le_two hr0_mem (by rw [hr0_rhs]; simp)
    have hbound : R.foldl (fun acc r => max acc (max r.lhs (r.rhs.foldl max 0))) 0 ≤
        (spStep R a b).foldl (fun acc r => max acc (max r.lhs (r.rhs.foldl max 0))) 0 := by
      refine foldl_rule_max_le_of_forall (Nat.zero_le _) ?_
      intro r hr
      have hr' := spStep_rule_of_mem (a := a) (b := b) hr
      have hlhs : r.lhs < freshSymbol (spStep R a b) := by
        simpa using lhs_lt_freshSymbol hr'
      refine ⟨by simp only [freshSymbol] at hlhs; omega, fun s hs => ?_⟩
      by_cases hc : 3 ≤ r.rhs.length ∧ [a, b] <:+ r.rhs
      · have hsplit := take_sub_two_append_pair hc.2
        rw [← hsplit, List.mem_append] at hs
        rcases hs with hs_pre | hs_ab
        · have hs' :
              s ∈ (⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩ : Rule).rhs := by
            rw [replaceTrailingPair_of_pos hc.1 hc.2, List.mem_append]
            exact Or.inl hs_pre
          have hlt := rhs_mem_lt_freshSymbol hr' hs'
          simp only [freshSymbol] at hlt; omega
        · have hs' : s ∈ r₀.rhs := by rw [hr0_rhs]; exact hs_ab
          have hlt := rhs_mem_lt_freshSymbol hr0_in hs'
          simp only [freshSymbol] at hlt; omega
      · have hs' :
            s ∈ (⟨r.lhs, replaceTrailingPair a b (spTargetId R a b) r.rhs⟩ : Rule).rhs := by
          rw [replaceTrailingPair_of_neg hc]; exact hs
        have hlt := rhs_mem_lt_freshSymbol hr' hs'
        simp only [freshSymbol] at hlt; omega
    simp only [freshSymbol]
    omega

end SPReduction

section ParseTreeAndLemma4

/-- A rose parse tree of a grammar over `ℕ`-coded symbols (`main.tex:184`). -/
inductive ParseTree where
  /-- A leaf (terminal symbol). -/
  | leaf (sym : ℕ) : ParseTree
  /-- An internal node labeled by nonterminal `sym` with ordered `children`. -/
  | node (sym : ℕ) (children : List ParseTree) : ParseTree
  deriving Repr

/-- The label at the root of a `ParseTree`. -/
def ParseTree.root : ParseTree → ℕ
  | ParseTree.leaf sym => sym
  | ParseTree.node sym _ => sym

/-- Root label of a leaf parse tree. -/
@[simp] theorem ParseTree.root_leaf (sym : ℕ) : (ParseTree.leaf sym).root = sym := by rfl

/-- Root label of an internal parse tree node. -/
@[simp] theorem ParseTree.root_node (sym : ℕ) (cs : List ParseTree) :
    (ParseTree.node sym cs).root = sym := by rfl

/-- `IsParseTree R t` holds when `t` is a valid parse tree with respect to rule set `R`:
leaves have no rule in `R`, and every internal node matches a rule `r ∈ R`. -/
inductive IsParseTree (R : List Rule) : ParseTree → Prop where
  | leaf (sym : ℕ) : (∀ r ∈ R, r.lhs ≠ sym) → IsParseTree R (ParseTree.leaf sym)
  | node (sym : ℕ) (children : List ParseTree) (r : Rule) :
      r ∈ R → r.lhs = sym → children.map ParseTree.root = r.rhs →
      (∀ c ∈ children, IsParseTree R c) →
      IsParseTree R (ParseTree.node sym children)

/-- Right-leaning binary stair encapsulation of a trailing symbol list `tail` (`|tail| ≥ 2`) in a
parse tree (`main.tex:184,188`): `[a, b]` is encapsulated as `node z [ta, tb]`, and `a :: rest`
as `node z [ta, trest]` where `trest` recursively encapsulates `rest`. -/
inductive IsRightStair : List ℕ → ParseTree → Prop where
  | pair (z a b : ℕ) (ta tb : ParseTree) :
      ta.root = a → tb.root = b →
      IsRightStair [a, b] (ParseTree.node z [ta, tb])
  | step (z a : ℕ) (rest : List ℕ) (ta trest : ParseTree) :
      ta.root = a → IsRightStair rest trest →
      IsRightStair (a :: rest) (ParseTree.node z [ta, trest])

/-- Rightmost child of a `ParseTree` node. -/
def ParseTree.rightChild : ParseTree → Option ParseTree
  | ParseTree.leaf _ => none
  | ParseTree.node _ cs => cs.getLast?

/-- A leaf parse tree has no right child. -/
@[simp] theorem ParseTree.rightChild_leaf (sym : ℕ) :
    (ParseTree.leaf sym).rightChild = none := by rfl

/-- The right child of an internal node is the last element of its children list. -/
@[simp] theorem ParseTree.rightChild_node (sym : ℕ) (cs : List ParseTree) :
    (ParseTree.node sym cs).rightChild = cs.getLast? := by rfl

/-- If `t` is a right-leaning stair encapsulating `pre ++ suf` with `2 ≤ suf.length`, then
descending `pre.length` right-child steps from `t` reaches a subtree encapsulating `suf`. -/
theorem IsRightStair.exists_rightSubtree_of_suffix {pre suf : List ℕ} {t : ParseTree}
    (hsuf : 2 ≤ suf.length) (hstair : IsRightStair (pre ++ suf) t) :
    ∃ t', (Option.bind · ParseTree.rightChild)^[pre.length] (some t) = some t' ∧
      IsRightStair suf t' := by
  induction pre generalizing t with
  | nil =>
    exact ⟨t, rfl, by simpa using hstair⟩
  | cons a rest ih =>
    have hstair' : ∀ l, l = a :: (rest ++ suf) → IsRightStair l t →
        ∃ t', (Option.bind · ParseTree.rightChild)^[(a :: rest).length] (some t) = some t' ∧
          IsRightStair suf t' := by
      intro l hl hst
      cases hst with
      | pair z c d ta tb _ _ =>
        have hlen := congrArg List.length hl
        simp only [List.length_cons, List.length_nil, List.length_append] at hlen
        omega
      | step z c rest' ta trest _ hrest =>
        have heq := (List.cons.inj hl).2
        rw [heq] at hrest
        obtain ⟨t', hwalk, ht'⟩ := ih hrest
        refine ⟨t', ?_, ht'⟩
        simp only [List.length_cons, Function.iterate_succ_apply, Option.bind_some,
          ParseTree.rightChild, List.getLast?_cons_cons, List.getLast?_singleton]
        exact hwalk
    exact hstair' (a :: (rest ++ suf)) rfl (by simpa using hstair)

/-- Rule-level right-stair chain: `HasStairRules R tail z` means `R` contains a chain of length-2
rules rooted at `z` encapsulating `tail` from right to left. -/
inductive HasStairRules (R : List Rule) : List ℕ → ℕ → Prop where
  | pair (z a b : ℕ) : ⟨z, [a, b]⟩ ∈ R → HasStairRules R [a, b] z
  | step (z a z' : ℕ) (rest : List ℕ) :
      ⟨z, [a, z']⟩ ∈ R → HasStairRules R rest z' → HasStairRules R (a :: rest) z

/-- `HasStairRules` is permanently preserved by every `spStep` (because length-2 rules are never
modified). -/
theorem HasStairRules.spStep {R : List Rule} {a b : ℕ} {tail : List ℕ} {z : ℕ}
    (h : HasStairRules R tail z) : HasStairRules (spStep R a b) tail z := by
  induction h with
  | pair z c d hmem =>
    exact HasStairRules.pair z c d (spStep_mem_of_length_le_two hmem (by simp))
  | step z c z' rest hmem _ ih =>
    exact HasStairRules.step z c z' rest (spStep_mem_of_length_le_two hmem (by simp)) ih

/-- Every valid parse tree of `R` rooted at `z` (when `(R.map Rule.lhs).Nodup` and
`HasStairRules R tail z`) satisfies `IsRightStair tail t`. -/
theorem HasStairRules.isRightStair {R : List Rule} (hnd : (R.map Rule.lhs).Nodup)
    {tail : List ℕ} {z : ℕ} (hs : HasStairRules R tail z) :
    ∀ {t : ParseTree}, IsParseTree R t → t.root = z → IsRightStair tail t := by
  induction hs with
  | pair z a b hmem =>
    intro t ht hroot
    cases ht with
    | leaf sym hno => exact absurd hroot (hno ⟨z, [a, b]⟩ hmem).symm
    | node sym cs r hr hrl hcs _ =>
      have hsym : sym = z := hroot
      subst hsym
      have hreq : r = ⟨sym, [a, b]⟩ := rule_eq_of_lhs_eq hnd hr hmem hrl
      subst hreq
      rcases cs with _ | ⟨ta, _ | ⟨tb, _ | ⟨tc, rest⟩⟩⟩
      · simp at hcs
      · simp at hcs
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcs
        exact IsRightStair.pair sym a b ta tb hcs.1 hcs.2
      · simp at hcs
  | step z a z' rest hmem _ ih =>
    intro t ht hroot
    cases ht with
    | leaf sym hno => exact absurd hroot (hno ⟨z, [a, z']⟩ hmem).symm
    | node sym cs r hr hrl hcs hch =>
      have hsym : sym = z := hroot
      subst hsym
      have hreq : r = ⟨sym, [a, z']⟩ := rule_eq_of_lhs_eq hnd hr hmem hrl
      subst hreq
      rcases cs with _ | ⟨ta, _ | ⟨trest, _ | ⟨tc, rest'⟩⟩⟩
      · simp at hcs
      · simp at hcs
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcs
        have htrest : IsParseTree R trest := hch trest (by simp)
        exact IsRightStair.step sym a rest ta trest hcs.1 (ih htrest hcs.2)
      · simp at hcs

/-- Active/done tracking invariant for Lemma 4 (`lem:stair`) across arbitrary SP reduction
sequences. -/
private def StairInv (R : List Rule) (X Y : ℕ) (F : List ℕ) (k : ℕ) : Prop :=
  (R.map Rule.lhs).Nodup ∧
  (∀ r ∈ R, 2 ≤ r.rhs.length) ∧
  ∃ rX ∈ R, rX.lhs = X ∧
    ((∃ m z, 1 ≤ m ∧ m ≤ k ∧ rX.rhs = F.take m ++ [z] ∧ HasStairRules R (F.drop m) z) ∨
     (∃ rY ∈ R, rY.lhs = Y ∧ ∃ S : List ℕ, 2 ≤ S.length ∧
       rX.rhs = F.take k ++ S ∧ S <:+ rY.rhs ∧
       (S = F.drop k ∨
        ∃ d z, 1 ≤ d ∧ d + 2 ≤ (F.drop k).length ∧
          S = (F.drop k).take d ++ [z] ∧ HasStairRules R ((F.drop k).drop d) z)))

/-- Helper: `F.take m` splits off `F[m - 1]` when `1 ≤ m ≤ F.length`. -/
private theorem take_eq_take_sub_one_append {F : List ℕ} {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ F.length) :
    F.take m = F.take (m - 1) ++ [F[m - 1]'(by omega)] := by
  have h := List.take_add_one (l := F) (i := m - 1)
  have hsub : m - 1 + 1 = m := by omega
  rw [hsub, List.getElem?_eq_getElem (by omega), Option.toList_some] at h
  exact h

/-- Helper: `F[m - 1] :: F.drop m = F.drop (m - 1)`. -/
private theorem cons_drop_eq_drop_sub_one {F : List ℕ} {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ F.length) :
    F[m - 1]'(by omega) :: F.drop m = F.drop (m - 1) := by
  have h := List.drop_eq_getElem_cons (l := F) (i := m - 1) (by omega)
  have hsub : m - 1 + 1 = m := by omega
  rw [hsub] at h
  exact h.symm

/-- Helper: if two lists share a suffix `S` of length `≥ 2`, then `[a, b] <:+ l` holds iff
`[a, b] <:+ S`. -/
private theorem pair_suffix_iff_of_suffix {l S : List ℕ} {a b : ℕ}
    (hS : 2 ≤ S.length) (hsuf : S <:+ l) :
    [a, b] <:+ l ↔ [a, b] <:+ S := by
  rcases hsuf with ⟨p, rfl⟩
  constructor
  · intro ⟨q, hq⟩
    have hlen : p.length ≤ q.length := by
      have := congrArg List.length hq
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    have hdrop := congrArg (List.drop p.length) hq
    rw [List.drop_left, List.drop_append_of_le_length hlen] at hdrop
    exact ⟨q.drop p.length, hdrop⟩
  · intro ⟨q, hq⟩
    exact ⟨p ++ q, by rw [List.append_assoc, hq]⟩

/-- Helper: replacing trailing `[a, b]` inside `p ++ (q ++ [a, b])` gives `p ++ (q ++ [z])` when
the full list has length `≥ 3`. -/
private theorem replaceTrailingPair_append_pair {p q : List ℕ} {a b z : ℕ}
    (h3 : 3 ≤ (p ++ (q ++ [a, b])).length) :
    replaceTrailingPair a b z (p ++ (q ++ [a, b])) = p ++ (q ++ [z]) := by
  have hsuf : [a, b] <:+ p ++ (q ++ [a, b]) := ⟨p ++ q, by rw [List.append_assoc]⟩
  rw [replaceTrailingPair_of_pos h3 hsuf]
  have hlen : (p ++ (q ++ [a, b])).length - 2 = (p ++ q).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hlen, ← List.append_assoc, List.take_left, List.append_assoc]

/-- Helper: `StairInv` is preserved by every `spStep`. -/
private theorem stairInv_spStep {R : List Rule} {X Y k a b : ℕ} {F : List ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ F.length)
    (hinv : StairInv R X Y F k) :
    StairInv (spStep R a b) X Y F k := by
  rcases hinv with ⟨hnd, h2, rX, hrX, hrX_lhs, hcase⟩
  refine ⟨spStep_preserves_nodup_lhs hnd, spStep_preserves_two_le h2, ?_⟩
  let z := spTargetId R a b
  let rX' : Rule := ⟨rX.lhs, replaceTrailingPair a b z rX.rhs⟩
  have hrX' : rX' ∈ spStep R a b := spStep_rule_of_mem hrX
  have hz_mem : ⟨z, [a, b]⟩ ∈ spStep R a b := spStep_target_rule_mem
  refine ⟨rX', hrX', hrX_lhs, ?_⟩
  rcases hcase with ⟨m, z₀, hm1, hmk, hrX_rhs, hstair⟩ |
    ⟨rY, hrY, hrY_lhs, S, hS2, hrX_rhs, hSY, hSform⟩
  · -- Done branch: already encapsulated up to `m ≤ k`.
    left
    by_cases hc : 3 ≤ rX.rhs.length ∧ [a, b] <:+ rX.rhs
    · have hlen_rX : rX.rhs.length = m + 1 := by
        rw [hrX_rhs]; simp; omega
      have hm2 : 2 ≤ m := by omega
      have hsplit_F : F.take m = F.take (m - 1) ++ [F[m - 1]'(by omega)] :=
        take_eq_take_sub_one_append hm1 (by omega)
      have hrX_eq : rX.rhs = F.take (m - 1) ++ [F[m - 1]'(by omega), z₀] := by
        rw [hrX_rhs, hsplit_F, List.append_assoc]; rfl
      have hpair_eq : [a, b] = [F[m - 1]'(by omega), z₀] := by
        have h1 := take_sub_two_append_pair hc.2
        rw [hrX_eq] at h1
        have hlen' : (F.take (m - 1) ++ [F[m - 1]'(by omega), z₀]).length - 2 =
            (F.take (m - 1)).length := by simp
        rw [hlen', List.take_left] at h1
        exact List.append_cancel_left h1
      have ha_eq : a = F[m - 1]'(by omega) := (List.cons.inj hpair_eq).1
      have hb_eq : b = z₀ := (List.cons.inj (List.cons.inj hpair_eq).2).1
      have hrX'_rhs : rX'.rhs = F.take (m - 1) ++ [z] := by
        change replaceTrailingPair a b z rX.rhs = F.take (m - 1) ++ [z]
        rw [replaceTrailingPair_of_pos hc.1 hc.2, hrX_eq]
        have hlen' : (F.take (m - 1) ++ [F[m - 1]'(by omega), z₀]).length - 2 =
            (F.take (m - 1)).length := by simp
        rw [hlen', List.take_left]
      refine ⟨m - 1, z, by omega, by omega, hrX'_rhs, ?_⟩
      rw [← cons_drop_eq_drop_sub_one hm1 (by omega)]
      refine HasStairRules.step z (F[m - 1]'(by omega)) z₀ (F.drop m) ?_ hstair.spStep
      simpa [ha_eq, hb_eq] using hz_mem
    · have hrX'_rhs : rX'.rhs = rX.rhs := replaceTrailingPair_of_neg hc
      exact ⟨m, z₀, hm1, hmk, hrX'_rhs.trans hrX_rhs, hstair.spStep⟩
  · -- Active branch: `rX.rhs = F.take k ++ S` with `2 ≤ S.length` and `S <:+ rY.rhs`.
    by_cases hsuf_S : [a, b] <:+ S
    · have hS_split : S.take (S.length - 2) ++ [a, b] = S := take_sub_two_append_pair hsuf_S
      have h3X : 3 ≤ (F.take k ++ (S.take (S.length - 2) ++ [a, b])).length := by
        rw [hS_split, List.length_append, List.length_take]; omega
      have hrX'_rhs : rX'.rhs = F.take k ++ (S.take (S.length - 2) ++ [z]) := by
        change replaceTrailingPair a b z rX.rhs = F.take k ++ (S.take (S.length - 2) ++ [z])
        conv_lhs => rw [hrX_rhs, ← hS_split]
        exact replaceTrailingPair_append_pair h3X
      rcases hSform with hS_eq | ⟨d, z₀, hd1, hd2, hS_eq, hstair⟩
      · -- Subcase 1: `S = F.drop k`.
        have hdrop_len : 2 ≤ (F.drop k).length := by simp; omega
        by_cases hlen_fk : (F.drop k).length = 2
        · left
          have hnil : S.take (S.length - 2) = [] := by
            rw [hS_eq, hlen_fk]; simp
          have hFdrop : F.drop k = [a, b] := by
            rw [← hS_eq, ← hS_split, hnil, List.nil_append]
          rw [hnil, List.nil_append] at hrX'_rhs
          refine ⟨k, z, hk1, le_rfl, hrX'_rhs, ?_⟩
          rw [hFdrop]
          exact HasStairRules.pair z a b hz_mem
        · right
          let rY' : Rule := ⟨rY.lhs, replaceTrailingPair a b z rY.rhs⟩
          have hrY' : rY' ∈ spStep R a b := spStep_rule_of_mem hrY
          have hlen3 : 3 ≤ S.length := by rw [hS_eq]; omega
          have hS'_suf : (S.take (S.length - 2) ++ [z]) <:+ rY'.rhs := by
            rcases hSY with ⟨p, hp⟩
            refine ⟨p, ?_⟩
            change p ++ (S.take (S.length - 2) ++ [z]) = replaceTrailingPair a b z rY.rhs
            conv_rhs => rw [← hp, ← hS_split]
            have h3Y : 3 ≤ (p ++ (S.take (S.length - 2) ++ [a, b])).length := by
              rw [hS_split, List.length_append]; omega
            exact (replaceTrailingPair_append_pair h3Y).symm
          have hdrop2 : (F.drop k).drop ((F.drop k).length - 2) = [a, b] := by
            have h1 := List.take_append_drop ((F.drop k).length - 2) (F.drop k)
            have h2 : (F.drop k).take ((F.drop k).length - 2) ++ [a, b] = F.drop k := by
              simpa [hS_eq] using hS_split
            exact List.append_cancel_left (h1.trans h2.symm)
          have hlen_new_S : 2 ≤ ((F.drop k).take ((F.drop k).length - 2) ++ [z]).length := by
            simp only [List.length_append, List.length_take, List.length_singleton]; omega
          refine ⟨rY', hrY', hrY_lhs, (F.drop k).take ((F.drop k).length - 2) ++ [z],
            hlen_new_S, by simpa [hS_eq] using hrX'_rhs, by simpa [hS_eq] using hS'_suf,
            Or.inr ?_⟩
          refine ⟨(F.drop k).length - 2, z, by omega, by omega, rfl, ?_⟩
          rw [hdrop2]
          exact HasStairRules.pair z a b hz_mem
      · -- Subcase 2: `S = (F.drop k).take d ++ [z₀]` with `1 ≤ d`.
        have hlenS : S.length = d + 1 := by
          rw [hS_eq, List.length_append, List.length_take, List.length_singleton]; omega
        have hsplit_Fk : (F.drop k).take d =
            (F.drop k).take (d - 1) ++ [(F.drop k)[d - 1]'(by omega)] :=
          take_eq_take_sub_one_append hd1 (by omega)
        have hS_eq' : S = (F.drop k).take (d - 1) ++ [(F.drop k)[d - 1]'(by omega), z₀] := by
          calc S = (F.drop k).take d ++ [z₀] := hS_eq
            _ = ((F.drop k).take (d - 1) ++ [(F.drop k)[d - 1]'(by omega)]) ++ [z₀] := by
                rw [hsplit_Fk]
            _ = (F.drop k).take (d - 1) ++ [(F.drop k)[d - 1]'(by omega), z₀] := by
                rw [List.append_assoc]; rfl
        have htake_S : S.take (S.length - 2) = (F.drop k).take (d - 1) := by
          have hlen' : ((F.drop k).take (d - 1) ++ [(F.drop k)[d - 1]'(by omega), z₀]).length - 2 =
              ((F.drop k).take (d - 1)).length := by simp
          calc S.take (S.length - 2)
              = ((F.drop k).take (d - 1) ++ [(F.drop k)[d - 1]'(by omega), z₀]).take
                  (((F.drop k).take (d - 1) ++ [(F.drop k)[d - 1]'(by omega), z₀]).length - 2) := by
                  simp only [hS_eq']
            _ = (F.drop k).take (d - 1) := by rw [hlen', List.take_left]
        have hpair_eq : [a, b] = [(F.drop k)[d - 1]'(by omega), z₀] := by
          have h1 : (F.drop k).take (d - 1) ++ [a, b] =
              (F.drop k).take (d - 1) ++ [(F.drop k)[d - 1]'(by omega), z₀] :=
            (htake_S ▸ hS_split).trans hS_eq'
          exact List.append_cancel_left h1
        have ha_eq : a = (F.drop k)[d - 1]'(by omega) := (List.cons.inj hpair_eq).1
        have hb_eq : b = z₀ := (List.cons.inj (List.cons.inj hpair_eq).2).1
        have hstair_new : HasStairRules (spStep R a b) ((F.drop k).drop (d - 1)) z := by
          rw [← cons_drop_eq_drop_sub_one hd1 (by omega)]
          refine HasStairRules.step z ((F.drop k)[d - 1]'(by omega)) z₀ ((F.drop k).drop d) ?_
            hstair.spStep
          simpa [ha_eq, hb_eq] using hz_mem
        rw [htake_S] at hrX'_rhs
        by_cases hd_eq1 : d = 1
        · left
          rw [hd_eq1] at hrX'_rhs hstair_new
          simp only [Nat.sub_self, List.take_zero, List.nil_append] at hrX'_rhs
          simp only [Nat.sub_self, List.drop_zero] at hstair_new
          exact ⟨k, z, hk1, le_rfl, hrX'_rhs, hstair_new⟩
        · right
          let rY' : Rule := ⟨rY.lhs, replaceTrailingPair a b z rY.rhs⟩
          have hrY' : rY' ∈ spStep R a b := spStep_rule_of_mem hrY
          have hlenS3 : 3 ≤ S.length := by omega
          have hS'_suf : ((F.drop k).take (d - 1) ++ [z]) <:+ rY'.rhs := by
            rcases hSY with ⟨p, hp⟩
            refine ⟨p, ?_⟩
            change p ++ ((F.drop k).take (d - 1) ++ [z]) = replaceTrailingPair a b z rY.rhs
            have hSY_split : p ++ ((F.drop k).take (d - 1) ++ [a, b]) = rY.rhs := by
              rw [← htake_S, hS_split, hp]
            rw [← hSY_split]
            have h3Y : 3 ≤ (p ++ ((F.drop k).take (d - 1) ++ [a, b])).length := by
              rw [hSY_split]; exact le_trans hlenS3 (by rw [← hp]; simp)
            exact (replaceTrailingPair_append_pair h3Y).symm
          refine ⟨rY', hrY', hrY_lhs, (F.drop k).take (d - 1) ++ [z],
            by simp; omega, hrX'_rhs, hS'_suf, Or.inr ?_⟩
          exact ⟨d - 1, z, by omega, by omega, rfl, hstair_new⟩
    · -- `[a, b]` does not match the tail of `S`: neither `rX` nor `rY` changes.
      right
      have hnotX : ¬([a, b] <:+ rX.rhs) := by
        rw [hrX_rhs, pair_suffix_iff_of_suffix hS2 (List.suffix_append _ _)]
        exact hsuf_S
      have hnotY : ¬([a, b] <:+ rY.rhs) := by
        rw [pair_suffix_iff_of_suffix hS2 hSY]
        exact hsuf_S
      have hrX'_rhs : rX'.rhs = rX.rhs :=
        replaceTrailingPair_of_neg (fun h => hnotX h.2)
      have hrY' : rY ∈ spStep R a b := by
        have h := spStep_rule_of_mem (a := a) (b := b) hrY
        rw [replaceTrailingPair_of_neg (fun h => hnotY h.2)] at h
        exact h
      refine ⟨rY, hrY', hrY_lhs, S, hS2, hrX'_rhs.trans hrX_rhs, hSY, ?_⟩
      rcases hSform with rfl | ⟨d, z₀, hd1, hd2, hS_eq, hstair⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨d, z₀, hd1, hd2, hS_eq, hstair.spStep⟩

/-- **Lemma 4 (`\label{lem:stair}`, `main.tex:183-189`)**: Let `rX = (X → F) ∈ R₀` be an `LMSg`
rule and `1 ≤ k`, `k + 2 ≤ F.length` (1-based: `1 < k₁ ≤ |F| - 1`). If `F.drop k` (and hence
every shorter suffix of `F` up to position `k`) appears as a suffix of another distinct rule
`rY ∈ R₀` (`rY.lhs ≠ X`), then in ANY SP normal form `R` reached from `R₀`, every valid parse tree
`t` rooted at `X` has the form `ParseTree.node X (prefixTrees ++ [stairTree])` where
`prefixTrees.map root = F.take m` (`1 ≤ m ≤ k`) and `IsRightStair (F.drop m) stairTree`, and
descending `k - m` right-child steps from `stairTree` reaches a right-leaning stair encapsulating
the exact last `|F| - k` children `F.drop k`. -/
theorem lemma_stair {R₀ R : List Rule} (hnd : (R₀.map Rule.lhs).Nodup)
    (h2 : ∀ r ∈ R₀, 2 ≤ r.rhs.length)
    (hred : SPReduces R₀ R) (hnf : IsSPNormalForm R)
    {rX rY : Rule} (hrX : rX ∈ R₀) (hrY : rY ∈ R₀) (hne : rX.lhs ≠ rY.lhs)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ rX.rhs.length)
    (hsuf : rX.rhs.drop k <:+ rY.rhs)
    {t : ParseTree} (ht : IsParseTree R t) (hroot : t.root = rX.lhs) :
    ∃ (m : ℕ) (prefixTrees : List ParseTree) (stairTree : ParseTree),
      1 ≤ m ∧ m ≤ k ∧
      t = ParseTree.node rX.lhs (prefixTrees ++ [stairTree]) ∧
      prefixTrees.map ParseTree.root = rX.rhs.take m ∧
      IsRightStair (rX.rhs.drop m) stairTree ∧
      ∃ t_k, (Option.bind · ParseTree.rightChild)^[k - m] (some stairTree) = some t_k ∧
        IsRightStair (rX.rhs.drop k) t_k := by
  have hinit : StairInv R₀ rX.lhs rY.lhs rX.rhs k := by
    refine ⟨hnd, h2, rX, hrX, rfl, Or.inr ⟨rY, hrY, rfl, rX.rhs.drop k,
      by simp; omega, (List.take_append_drop k rX.rhs).symm, hsuf, Or.inl rfl⟩⟩
  have hfinal_aux : ∀ R', SPReduces R₀ R' → StairInv R' rX.lhs rY.lhs rX.rhs k := by
    intro R' hred'
    induction hred' with
    | refl => exact hinit
    | tail _ hstep ih =>
      rcases hstep with ⟨a, b, _, rfl⟩
      exact stairInv_spStep hk1 hk2 ih
  rcases hfinal_aux R hred with ⟨hndR, _, rX', hrX', hrX'_lhs, hcase⟩
  have hdone : ∃ m z, 1 ≤ m ∧ m ≤ k ∧ rX'.rhs = rX.rhs.take m ++ [z] ∧
      HasStairRules R (rX.rhs.drop m) z := by
    rcases hcase with hdone | ⟨rY', hrY', hrY'_lhs, S, hS2, hrX'_rhs, hSY, _⟩
    · exact hdone
    · exfalso
      let a := S[S.length - 2]'(by omega)
      let b := S[S.length - 1]'(by omega)
      have hab_S : [a, b] <:+ S := by
        refine ⟨S.take (S.length - 2), ?_⟩
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
        by_cases hi : i < S.length - 2
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp; omega)]
          have hsub : i - (S.take (S.length - 2)).length = 0 ∨
              i - (S.take (S.length - 2)).length = 1 := by simp at *; omega
          rcases hsub with h0 | h1
          · simp only [h0, List.getElem_cons_zero, a]; congr 1; simp at h0; omega
          · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, b]; congr 1
            simp at h1; omega
      have hab_X : [a, b] <:+ rX'.rhs := by
        rw [hrX'_rhs]; exact hab_S.trans (List.suffix_append _ _)
      have hab_Y : [a, b] <:+ rY'.rhs := hab_S.trans hSY
      have h3X : 3 ≤ rX'.rhs.length := by
        rw [hrX'_rhs, List.length_append, List.length_take]; omega
      have hrX_ne_rY : rX' ≠ rY' := fun heq => hne (by rw [← hrX'_lhs, heq, hrY'_lhs])
      have hcnt : 2 ≤ (R.filter fun r => decide ([a, b] <:+ r.rhs)).length := by
        have hsub : [rX', rY'].Subperm (R.filter fun r => decide ([a, b] <:+ r.rhs)) := by
          refine List.subperm_of_subset (by simp [hrX_ne_rY]) ?_
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact List.mem_filter.mpr ⟨hrX', decide_eq_true hab_X⟩
          · exact List.mem_filter.mpr ⟨hrY', decide_eq_true hab_Y⟩
        simpa using hsub.length_le
      exact hnf a b ⟨hcnt, rX', hrX', h3X, hab_X⟩
  obtain ⟨m, z, hm1, hmk, hrX'_rhs, hstair⟩ := hdone
  cases ht with
  | leaf sym hno => exact absurd (hrX'_lhs.trans hroot.symm) (hno rX' hrX')
  | node sym cs r hr hrl hcs hch =>
    have hsym : sym = rX.lhs := hroot
    subst hsym
    have hreq : r = rX' := rule_eq_of_lhs_eq hndR hr hrX' (hrl.trans hrX'_lhs.symm)
    subst hreq
    rw [hrX'_rhs] at hcs
    have hlen_cs : cs.length = (rX.rhs.take m).length + 1 := by
      have := congrArg List.length hcs
      simpa using this
    let prefixTrees := cs.take (rX.rhs.take m).length
    let stairTree := cs[(rX.rhs.take m).length]'(by omega)
    have hcs_split : cs = prefixTrees ++ [stairTree] := by
      have htd := List.take_append_drop (rX.rhs.take m).length cs
      have hdrop1 : cs.drop (rX.rhs.take m).length = [stairTree] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      rw [hdrop1] at htd
      exact htd.symm
    have hmap_split : prefixTrees.map ParseTree.root ++ [stairTree.root] =
        rX.rhs.take m ++ [z] := by
      simpa [hcs_split] using hcs
    have hpref_map : prefixTrees.map ParseTree.root = rX.rhs.take m :=
      List.append_inj_left' hmap_split (by simp)
    have hst_root : stairTree.root = z := by
      have h := List.append_inj_right' hmap_split (by simp)
      exact (List.cons.inj h).1
    have hst_pt : IsParseTree R stairTree := hch stairTree (by rw [hcs_split]; simp)
    have hst_stair : IsRightStair (rX.rhs.drop m) stairTree :=
      hstair.isRightStair hndR hst_pt hst_root
    have hdrop_split : rX.rhs.drop m = (rX.rhs.drop m).take (k - m) ++ rX.rhs.drop k := by
      have h := List.take_append_drop (k - m) (rX.rhs.drop m)
      rw [List.drop_drop] at h
      have hadd : m + (k - m) = k := by omega
      rw [hadd] at h
      exact h.symm
    have hsub_walk : ∃ t_k, (Option.bind · ParseTree.rightChild)^[k - m] (some stairTree) =
        some t_k ∧ IsRightStair (rX.rhs.drop k) t_k := by
      have hlen_pre : ((rX.rhs.drop m).take (k - m)).length = k - m := by
        simp only [List.length_take, List.length_drop]; omega
      have hst' : IsRightStair ((rX.rhs.drop m).take (k - m) ++ rX.rhs.drop k) stairTree := by
        rwa [← hdrop_split]
      obtain ⟨t_k, hw, hs_k⟩ := hst'.exists_rightSubtree_of_suffix (by simp; omega)
      rw [hlen_pre] at hw
      exact ⟨t_k, hw, hs_k⟩
    exact ⟨m, prefixTrees, stairTree, hm1, hmk, by rw [hcs_split], hpref_map, hst_stair, hsub_walk⟩

end ParseTreeAndLemma4

end Papers.arxiv_2011_07999
