module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Campbell, Jack Romo, Detlef Plump,
   "Improving the GP 2 Compiler", arXiv:2002.02914, https://arxiv.org/abs/2002.02914. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02914.Defs

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast GP 2 Simple-LHS Label Matching and Variable Consistency Checking

Formalizes constant-time label matching and variable-binding consistency checking for GP 2
rules satisfying fast-rule condition (2) (`main.tex:276`: no repeated occurrences of list,
string, or atom variables in `L`).

## Main definitions

- `AtomPat`, `SimpleLabelPat`, `SimpleLHSSpec`: standard GP 2 simple list patterns (at most
  one list variable per LHS label expression).
- `matchSimpleLabelPat`, `collectLabelBindings`, `mergeBindings`, `envToValuation`: executable
  pattern matching and environment merging with exact atom/character comparison step counts.
- `GP2Cond.vars`, `GP2Rule.CondVarsInLHS`: condition-variable scope predicate (`main.tex:263`).

## Main results

- `matchSimpleLabelPat_steps_le` & `matchSimpleLabelPat_iff`: sound, complete, host-length-
  independent pattern matching for simple LHS expressions.
- `mergeBindings_steps_bound` & `mergeBindings_iff`: under `NoRepeatedNonIntVars`
  (fast-rule condition (2)), repeated variables are strictly `int`/`char`, so merging all LHS
  bindings takes constant time independent of host list and string lengths.
-/

public section

namespace Papers.arxiv_2002_02914

/-! ### Simple LHS Patterns and Single-Label Matching -/

/-- An atomic GP 2 LHS pattern item (constant integer, constant string, or non-list variable). -/
inductive AtomPat : Type
  | constInt (z : ℤ)
  | constStr (s : String)
  | var (x : GP2Var) (hx : x.kind ≠ .listVar)
  deriving DecidableEq

/-- Convert an `AtomPat` to its corresponding `GP2Expr`. -/
@[expose] def AtomPat.toExpr : AtomPat → GP2Expr
  | .constInt z => .constInt z
  | .constStr s => .constStr s
  | .var x _ => .var x

/-- Syntactic comparison step bound for matching one `AtomPat` against any host atom. -/
@[expose] def AtomPat.stepBound : AtomPat → ℕ
  | .constInt _ => 1
  | .constStr s => s.length + 1
  | .var _ _ => 2

/-- Match one `AtomPat` against a host atom, returning an optional single-variable binding and
the exact elementary step count. -/
def matchAtomPat (p : AtomPat) (a : GP2Atom) : Option (Option (GP2Var × GP2Label)) × ℕ :=
  match p, a with
  | .constInt z₁, .int z₂ => if z₁ = z₂ then (some none, 1) else (none, 1)
  | .constInt _, .str _ => (none, 1)
  | .constStr s₁, .str s₂ =>
      if s₁ = s₂ then (some none, atomEqSteps (.str s₁) (.str s₂))
      else (none, atomEqSteps (.str s₁) (.str s₂))
  | .constStr _, .int _ => (none, 1)
  | .var x _, a =>
      match x.kind with
      | .intVar => match a with | .int z => (some (some (x, [.int z])), 1) | _ => (none, 1)
      | .charVar =>
          match a with
          | .str s => if s.length = 1 then (some (some (x, [.str s])), 2) else (none, 2)
          | _ => (none, 1)
      | .stringVar => match a with | .str s => (some (some (x, [.str s])), 1) | _ => (none, 1)
      | .atomVar => (some (some (x, [a])), 1)
      | .listVar => (none, 1)

lemma matchAtomPat_steps_le (p : AtomPat) (a : GP2Atom) :
    (matchAtomPat p a).2 ≤ p.stepBound := by
  cases p with
  | constInt z =>
      cases a with
      | int z₂ => simp only [matchAtomPat, AtomPat.stepBound]; split_ifs <;> omega
      | str _ => simp [matchAtomPat, AtomPat.stepBound]
  | constStr s =>
      cases a with
      | int _ => simp [matchAtomPat, AtomPat.stepBound]
      | str s₂ =>
          simp only [matchAtomPat, AtomPat.stepBound, atomEqSteps_str_str]
          split_ifs <;> omega
  | var x hx =>
      cases hk : x.kind <;> cases a <;> simp only [matchAtomPat, AtomPat.stepBound, hk]
      all_goals try split_ifs
      all_goals omega

/-- Standard GP 2 simple LHS list pattern: a fixed prefix of atomic patterns, an optional single
list variable capturing the middle slice, and a fixed suffix of atomic patterns (`Bak-Plump12a`,
`main.tex:276`). -/
structure SimpleLabelPat : Type where
  /-- Fixed prefix of atomic patterns. -/
  pre : List AtomPat
  /-- Optional single list variable. -/
  mid : Option GP2Var
  /-- If `mid = some x`, then `x` has sort `listVar`. -/
  mid_isList : ∀ x, mid = some x → x.kind = .listVar
  /-- Fixed suffix of atomic patterns. -/
  suf : List AtomPat

/-- Fold a list of `AtomPat`s into a right-nested `GP2Expr.listCons` chain ending in `tail`. -/
@[expose] def atomPatsToExpr (ps : List AtomPat) (tail : GP2Expr) : GP2Expr :=
  ps.foldr (fun p acc ↦ .listCons p.toExpr acc) tail

/-- Translate a `SimpleLabelPat` into its `GP2Expr`. -/
@[expose] def SimpleLabelPat.toExpr (p : SimpleLabelPat) : GP2Expr :=
  match p.mid with
  | none => atomPatsToExpr p.pre (atomPatsToExpr p.suf .empty)
  | some x => atomPatsToExpr p.pre (.listCons (.var x) (atomPatsToExpr p.suf .empty))

/-- Syntactic step bound for matching a `SimpleLabelPat` against any host label (independent of
host list and string lengths). -/
@[expose] def SimpleLabelPat.stepBound (p : SimpleLabelPat) : ℕ :=
  (p.pre.map AtomPat.stepBound).sum + (p.suf.map AtomPat.stepBound).sum +
    p.pre.length + p.suf.length + 2

/-- Match a fixed-length list of atomic patterns against a host list of the same length. -/
def matchAtomPats : List AtomPat → GP2Label → Option (List (GP2Var × GP2Label)) × ℕ
  | [], [] => (some [], 1)
  | [], _ :: _ => (none, 1)
  | _ :: _, [] => (none, 1)
  | p :: ps, a :: as =>
      let r₁ := matchAtomPat p a
      match r₁.1 with
      | none => (none, r₁.2 + 1)
      | some ob =>
          let r₂ := matchAtomPats ps as
          match r₂.1 with
          | none => (none, r₁.2 + r₂.2 + 1)
          | some bs =>
              let bs' := match ob with | none => bs | some b => b :: bs
              (some bs', r₁.2 + r₂.2 + 1)

private lemma matchAtomPats_steps_le (ps : List AtomPat) (l : GP2Label) :
    (matchAtomPats ps l).2 ≤ (ps.map AtomPat.stepBound).sum + ps.length + 1 := by
  induction ps generalizing l with
  | nil => cases l <;> simp [matchAtomPats]
  | cons p rest ih =>
      cases l with
      | nil => simp [matchAtomPats]
      | cons a as =>
          simp only [matchAtomPats, List.map_cons, List.sum_cons, List.length_cons]
          have h₁ := matchAtomPat_steps_le p a
          have h₂ := ih as
          cases h₁r : (matchAtomPat p a).1 with
          | none => simp only []; omega
          | some ob =>
              cases h₂r : (matchAtomPats rest as).1 with
              | none => simp only []; omega
              | some bs => simp only []; omega

/-- Match a `SimpleLabelPat` against a host label `l` in time bounded solely by `p.stepBound`,
using `O(1)` prefix/suffix slicing of the host list (`main.tex:276`). -/
def matchSimpleLabelPat (p : SimpleLabelPat) (l : GP2Label) :
    Option (List (GP2Var × GP2Label)) × ℕ :=
  match p.mid with
  | none =>
      if l.length = p.pre.length + p.suf.length then
        let r₁ := matchAtomPats p.pre (l.take p.pre.length)
        match r₁.1 with
        | none => (none, r₁.2)
        | some b₁ =>
            let r₂ := matchAtomPats p.suf (l.drop p.pre.length)
            match r₂.1 with
            | none => (none, r₁.2 + r₂.2)
            | some b₂ => (some (b₁ ++ b₂), r₁.2 + r₂.2)
      else (none, 1)
  | some x =>
      if p.pre.length + p.suf.length ≤ l.length then
        let r₁ := matchAtomPats p.pre (l.take p.pre.length)
        match r₁.1 with
        | none => (none, r₁.2)
        | some b₁ =>
            let midSlice := (l.drop p.pre.length).take (l.length - p.pre.length - p.suf.length)
            let sufSlice := l.drop (l.length - p.suf.length)
            let r₂ := matchAtomPats p.suf sufSlice
            match r₂.1 with
            | none => (none, r₁.2 + r₂.2)
            | some b₂ => (some (b₁ ++ (x, midSlice) :: b₂), r₁.2 + r₂.2)
      else (none, 1)

lemma matchSimpleLabelPat_steps_le (p : SimpleLabelPat) (l : GP2Label) :
    (matchSimpleLabelPat p l).2 ≤ p.stepBound := by
  unfold matchSimpleLabelPat SimpleLabelPat.stepBound
  cases p.mid with
  | none =>
      dsimp only
      split_ifs
      · have h₁ := matchAtomPats_steps_le p.pre (l.take p.pre.length)
        have h₂ := matchAtomPats_steps_le p.suf (l.drop p.pre.length)
        split
        · omega
        · split <;> omega
      · omega
  | some x =>
      dsimp only
      split_ifs
      · have h₁ := matchAtomPats_steps_le p.pre (l.take p.pre.length)
        have h₂ := matchAtomPats_steps_le p.suf (l.drop (l.length - p.suf.length))
        split
        · omega
        · split <;> omega
      · omega

private lemma matchAtomPat_iff {α : GP2Valuation} (hα : α.WellTyped) (p : AtomPat) (a : GP2Atom) :
    evalExpr α p.toExpr = some [a] ↔
      ∃ ob, (matchAtomPat p a).1 = some ob ∧ (∀ b, ob = some b → α b.1 = b.2) := by
  have hα' := (GP2Valuation.wellTyped_iff α).mp hα
  cases p with
  | constInt z =>
      cases a with
      | int z₂ =>
          simp only [AtomPat.toExpr, evalExpr_constInt, matchAtomPat, Option.some.injEq,
            List.cons.injEq, GP2Atom.int.injEq, and_true]
          by_cases h : z = z₂
          · subst h; simp
          · simp [h]
      | str s => simp [AtomPat.toExpr, matchAtomPat]
  | constStr s =>
      cases a with
      | int z => simp [AtomPat.toExpr, matchAtomPat]
      | str s₂ =>
          simp only [AtomPat.toExpr, evalExpr_constStr, matchAtomPat, Option.some.injEq,
            List.cons.injEq, GP2Atom.str.injEq, and_true]
          by_cases h : s = s₂
          · subst h; simp
          · simp [h]
  | var x hx =>
      have htx := hα' x
      cases hk : x.kind with
      | listVar => exact absurd hk hx
      | intVar =>
          simp only [hk] at htx
          rcases htx with ⟨z, hz⟩
          cases a <;> simp [AtomPat.toExpr, matchAtomPat, hk, hz]
      | charVar =>
          simp only [hk] at htx
          rcases htx with ⟨s, hs, hxs⟩
          cases a with
          | int z => simp [AtomPat.toExpr, matchAtomPat, hk, hxs]
          | str s₂ =>
              simp only [AtomPat.toExpr, evalExpr_var, matchAtomPat, hk, hxs, Option.some.injEq,
                List.cons.injEq, GP2Atom.str.injEq, and_true]
              by_cases hlen : s₂.length = 1
              · simp [hlen, hxs]
              · constructor
                · intro heq; subst heq; exact absurd hs hlen
                · rintro ⟨_, hnone, _⟩; simp [hlen] at hnone
      | stringVar =>
          simp only [hk] at htx
          rcases htx with ⟨s, hxs⟩
          cases a <;> simp [AtomPat.toExpr, matchAtomPat, hk, hxs]
      | atomVar =>
          simp only [hk] at htx
          rcases htx with ⟨a₀, hxa⟩
          simp [AtomPat.toExpr, matchAtomPat, hk, hxa]

private lemma evalExpr_atomPatsToExpr_iff {α : GP2Valuation} (hα : α.WellTyped)
    (ps : List AtomPat) (tail : GP2Expr) (l : GP2Label) :
    evalExpr α (atomPatsToExpr ps tail) = some l ↔
      ps.length ≤ l.length ∧
      (∃ bs, (matchAtomPats ps (l.take ps.length)).1 = some bs ∧
        ∀ b ∈ bs, α b.1 = b.2) ∧
      evalExpr α tail = some (l.drop ps.length) := by
  have hα' := (GP2Valuation.wellTyped_iff α).mp hα
  induction ps generalizing l with
  | nil => simp [atomPatsToExpr, matchAtomPats]
  | cons p rest ih =>
      rw [atomPatsToExpr, List.foldr_cons]
      simp only [evalExpr_listCons, List.length_cons]
      constructor
      · intro heval
        cases h₁ : evalExpr α p.toExpr with
        | none => simp [h₁] at heval
        | some l₁ =>
            cases h₂ : evalExpr α (atomPatsToExpr rest tail) with
            | none =>
                have h₂' : evalExpr α (List.foldr (fun p acc ↦ p.toExpr.listCons acc) tail rest) =
                    none := h₂
                simp [h₁, h₂'] at heval
            | some l₂ =>
                have h₂' : evalExpr α (List.foldr (fun p acc ↦ p.toExpr.listCons acc) tail rest) =
                    some l₂ := h₂
                simp only [h₁, h₂', Option.some.injEq] at heval
                have hl₁_single : ∃ a, l₁ = [a] := by
                  cases p with
                  | constInt z => simp [AtomPat.toExpr] at h₁; exact ⟨_, h₁.symm⟩
                  | constStr s => simp [AtomPat.toExpr] at h₁; exact ⟨_, h₁.symm⟩
                  | var x hx =>
                      simp only [AtomPat.toExpr, evalExpr_var, Option.some.injEq] at h₁
                      have htx := hα' x
                      cases hk : x.kind
                      · simp only [hk] at htx; rcases htx with ⟨z, hz⟩; exact ⟨_, h₁.symm.trans hz⟩
                      · simp only [hk] at htx
                        rcases htx with ⟨s, _, hs⟩; exact ⟨_, h₁.symm.trans hs⟩
                      · simp only [hk] at htx; rcases htx with ⟨s, hs⟩; exact ⟨_, h₁.symm.trans hs⟩
                      · simp only [hk] at htx; rcases htx with ⟨a, ha⟩; exact ⟨_, h₁.symm.trans ha⟩
                      · exact absurd hk hx
                rcases hl₁_single with ⟨a, rfl⟩
                rw [List.singleton_append] at heval
                subst heval
                rcases (matchAtomPat_iff hα p a).mp h₁ with ⟨ob, hob, hob_ag⟩
                rcases (ih l₂).mp h₂ with ⟨hlen, ⟨bs, hbs, hbs_ag⟩, htail⟩
                refine ⟨Nat.succ_le_succ hlen, ?_, htail⟩
                refine ⟨match ob with | none => bs | some b => b :: bs, ?_, ?_⟩
                · cases ob <;> simp [matchAtomPats, hob, hbs]
                intro b hb
                cases ob with
                | none => exact hbs_ag b hb
                | some b₀ =>
                    rcases List.mem_cons.mp hb with rfl | hmem
                    · exact hob_ag b rfl
                    · exact hbs_ag b hmem
      · rintro ⟨hlen, ⟨bs, hbs, hbs_ag⟩, htail⟩
        cases l with
        | nil => simp at hlen
        | cons a as =>
            simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
            simp only [List.take_succ_cons, List.drop_succ_cons, matchAtomPats] at hbs htail
            cases h₁ : (matchAtomPat p a).1 with
            | none => simp [h₁] at hbs
            | some ob =>
                cases h₂ : (matchAtomPats rest (as.take rest.length)).1 with
                | none => simp [h₁, h₂] at hbs
                | some bs' =>
                    simp only [h₁, h₂, Option.some.injEq] at hbs
                    subst hbs
                    have hp_eval : evalExpr α p.toExpr = some [a] := by
                      apply (matchAtomPat_iff hα p a).mpr
                      refine ⟨ob, h₁, fun b hob ↦ ?_⟩
                      subst hob
                      exact hbs_ag b List.mem_cons_self
                    have hrest_eval : evalExpr α (atomPatsToExpr rest tail) = some as := by
                      apply (ih as).mpr
                      refine ⟨hlen, ⟨bs', h₂, fun b hb ↦ ?_⟩, htail⟩
                      cases ob with
                      | none => exact hbs_ag b hb
                      | some b₀ => exact hbs_ag b (List.mem_cons_of_mem b₀ hb)
                    have hrest' : evalExpr α
                        (List.foldr (fun p acc ↦ p.toExpr.listCons acc) tail rest) = some as :=
                      hrest_eval
                    simp [hp_eval, hrest']

/-- Soundness and completeness of `matchSimpleLabelPat` against `evalExpr`. -/
theorem matchSimpleLabelPat_iff {α : GP2Valuation} (hα : α.WellTyped)
    (p : SimpleLabelPat) (l : GP2Label) :
    evalExpr α p.toExpr = some l ↔
      ∃ bs, (matchSimpleLabelPat p l).1 = some bs ∧ ∀ b ∈ bs, α b.1 = b.2 := by
  unfold SimpleLabelPat.toExpr matchSimpleLabelPat
  cases hmid : p.mid with
  | none =>
      rw [evalExpr_atomPatsToExpr_iff hα, evalExpr_atomPatsToExpr_iff hα]
      simp only [evalExpr_empty, Option.some.injEq, List.length_drop,
        eq_comm (a := ([] : GP2Label)), List.drop_eq_nil_iff]
      constructor
      · rintro ⟨h1, ⟨b₁, hb₁, hag₁⟩, h2, ⟨b₂, hb₂, hag₂⟩, h3⟩
        have hlen : l.length = p.pre.length + p.suf.length := by omega
        have ht : (l.drop p.pre.length).take p.suf.length = l.drop p.pre.length :=
          List.take_of_length_le (by simp; omega)
        rw [ht] at hb₂
        refine ⟨b₁ ++ b₂, by simp [hlen, hb₁, hb₂], fun b hb ↦ ?_⟩
        rcases List.mem_append.mp hb with h | h
        · exact hag₁ b h
        · exact hag₂ b h
      · rintro ⟨bs, hbs, hag⟩
        split_ifs at hbs with hlen
        cases h₁ : (matchAtomPats p.pre (l.take p.pre.length)).1 with
        | none => simp [h₁] at hbs
        | some b₁ =>
            cases h₂ : (matchAtomPats p.suf (l.drop p.pre.length)).1 with
            | none => simp [h₁, h₂] at hbs
            | some b₂ =>
                simp only [h₁, h₂, Option.some.injEq] at hbs
                subst hbs
                have ht : (l.drop p.pre.length).take p.suf.length = l.drop p.pre.length :=
                  List.take_of_length_le (by simp; omega)
                refine ⟨by omega, ⟨b₁, rfl, fun b h ↦ hag b (List.mem_append.mpr (Or.inl h))⟩,
                  by omega,
                  ⟨b₂, by rw [ht]; exact h₂, fun b h ↦ hag b (List.mem_append.mpr (Or.inr h))⟩,
                  by omega⟩
  | some x =>
      rw [evalExpr_atomPatsToExpr_iff hα]
      simp only [evalExpr_listCons, evalExpr_var]
      constructor
      · rintro ⟨h1, ⟨b₁, hb₁, hag₁⟩, heval⟩
        cases hsuf : evalExpr α (atomPatsToExpr p.suf .empty) with
        | none => simp [hsuf] at heval
        | some l₂ =>
            simp only [hsuf, Option.some.injEq] at heval
            rcases (evalExpr_atomPatsToExpr_iff hα p.suf .empty l₂).mp hsuf with
              ⟨h2, ⟨b₂, hb₂, hag₂⟩, hdrop⟩
            simp only [evalExpr_empty, Option.some.injEq, eq_comm (a := ([] : GP2Label)),
              List.drop_eq_nil_iff] at hdrop
            have hl₂_len : l₂.length = p.suf.length := by omega
            have hl_len : p.pre.length + p.suf.length ≤ l.length := by
              have := congrArg List.length heval
              simp only [List.length_append, List.length_drop] at this
              omega
            have hmid_eq : α x =
                (l.drop p.pre.length).take (l.length - p.pre.length - p.suf.length) := by
              rw [← heval]
              have hax_len : (α x).length = l.length - p.pre.length - p.suf.length := by
                have := congrArg List.length heval
                simp only [List.length_append, List.length_drop] at this
                omega
              rw [← hax_len, List.take_left]
            have hsuf_eq : l₂ = l.drop (l.length - p.suf.length) := by
              have hdrop_eq : l.drop (l.length - p.suf.length) =
                  (l.drop p.pre.length).drop (α x).length := by
                rw [List.drop_drop]
                congr 1
                have := congrArg List.length heval
                simp only [List.length_append, List.length_drop] at this
                omega
              rw [hdrop_eq, ← heval, List.drop_left]
            have ht₂ : l₂.take p.suf.length = l₂ := List.take_of_length_le (by omega)
            rw [ht₂, hsuf_eq] at hb₂
            refine ⟨b₁ ++ (x, (l.drop p.pre.length).take
              (l.length - p.pre.length - p.suf.length)) :: b₂, by simp [hl_len, hb₁, hb₂], ?_⟩
            intro b hb
            rcases List.mem_append.mp hb with h | h
            · exact hag₁ b h
            · rcases List.mem_cons.mp h with rfl | h'
              · exact hmid_eq
              · exact hag₂ b h'
      · rintro ⟨bs, hbs, hag⟩
        split_ifs at hbs with hlen
        cases h₁ : (matchAtomPats p.pre (l.take p.pre.length)).1 with
        | none => simp [h₁] at hbs
        | some b₁ =>
            cases h₂ : (matchAtomPats p.suf (l.drop (l.length - p.suf.length))).1 with
            | none => simp [h₁, h₂] at hbs
            | some b₂ =>
                simp only [h₁, h₂, Option.some.injEq] at hbs
                subst hbs
                let l₂ := l.drop (l.length - p.suf.length)
                have hl₂_len : l₂.length = p.suf.length := by simp [l₂]; omega
                have ht₂ : l₂.take p.suf.length = l₂ := List.take_of_length_le (by omega)
                have hsuf_eval : evalExpr α (atomPatsToExpr p.suf .empty) = some l₂ := by
                  apply (evalExpr_atomPatsToExpr_iff hα p.suf .empty l₂).mpr
                  refine ⟨by omega, ⟨b₂, by rw [ht₂]; exact h₂, fun b h ↦
                    hag b (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h)))⟩, ?_⟩
                  simp [List.drop_eq_nil_iff, hl₂_len]
                have hmid_ag : α x =
                    (l.drop p.pre.length).take (l.length - p.pre.length - p.suf.length) :=
                  hag (x, _) (List.mem_append.mpr (Or.inr List.mem_cons_self))
                refine ⟨by omega,
                  ⟨b₁, rfl, fun b h ↦ hag b (List.mem_append.mpr (Or.inl h))⟩, ?_⟩
                rw [hsuf_eval]
                simp only [Option.some.injEq]
                rw [hmid_ag]
                have hsplit : l₂ =
                    (l.drop p.pre.length).drop (l.length - p.pre.length - p.suf.length) := by
                  dsimp only [l₂]; rw [List.drop_drop]; congr 1; omega
                rw [hsplit, List.take_append_drop]

/-! ### LHS Specifications, Condition Scope, and Constant-Time Binding Merging -/

/-- A witness that every LHS node and edge expression of `L` is a standard GP 2 simple list
pattern (`SimpleLabelPat`, `Bak-Plump12a`). -/
structure SimpleLHSSpec {Vₗ Eₗ : Type*} (L : GP2RuleGraph Vₗ Eₗ) where
  /-- Simple pattern for each LHS node. -/
  nodePat : Vₗ → SimpleLabelPat
  /-- Simple pattern for each LHS edge. -/
  edgePat : Eₗ → SimpleLabelPat
  /-- Node expressions equal the pattern expressions. -/
  nodeExpr_eq : ∀ v : Vₗ, L.nodeExpr v = (nodePat v).toExpr
  /-- Edge expressions equal the pattern expressions. -/
  edgeExpr_eq : ∀ e : Eₗ, L.edgeExpr e = (edgePat e).toExpr

/-- All variables occurring in a condition `c`. -/
@[expose] def GP2Cond.vars {Vₗ : Type*} : GP2Cond Vₗ → List GP2Var
  | .tt => []
  | .ff => []
  | .edge _ _ => []
  | .eq e₁ e₂ => e₁.vars ++ e₂.vars
  | .neq e₁ e₂ => e₁.vars ++ e₂.vars
  | .lt e₁ e₂ => e₁.vars ++ e₂.vars
  | .le e₁ e₂ => e₁.vars ++ e₂.vars
  | .not c => c.vars
  | .and c₁ c₂ => c₁.vars ++ c₂.vars
  | .or c₁ c₂ => c₁.vars ++ c₂.vars

/-- Standard GP 2 rule well-formedness (`main.tex:263`): every variable occurring in the
application condition `R.cond` occurs in `R.lhs`. -/
def GP2Rule.CondVarsInLHS {Vₗ Eₗ Vᵣ Eᵣ : Type*} (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) : Prop :=
  ∀ x ∈ R.cond.vars,
    (∃ v : Vₗ, x ∈ (R.lhs.nodeExpr v).vars) ∨ (∃ e : Eₗ, x ∈ (R.lhs.edgeExpr e).vars)

/-- Characterization of `GP2Rule.CondVarsInLHS`. -/
theorem GP2Rule.condVarsInLHS_iff {Vₗ Eₗ Vᵣ Eᵣ : Type*} (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) :
    R.CondVarsInLHS ↔
      ∀ x ∈ R.cond.vars,
        (∃ v : Vₗ, x ∈ (R.lhs.nodeExpr v).vars) ∨ (∃ e : Eₗ, x ∈ (R.lhs.edgeExpr e).vars) :=
  Iff.rfl

/-- Congruence of `evalExpr` on valuations agreeing on `e.vars`. -/
lemma evalExpr_congr {α β : GP2Valuation} {e : GP2Expr}
    (h : ∀ x ∈ e.vars, α x = β x) :
    evalExpr α e = evalExpr β e := by
  induction e with
  | empty => rfl
  | constInt _ => rfl
  | constStr _ => rfl
  | var x =>
      simp only [evalExpr_var]
      exact congrArg some (h x List.mem_cons_self)
  | neg e ih => simp only [evalExpr_neg, ih h]
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [GP2Expr.vars_add, List.mem_append] at h
      simp only [evalExpr_add, ih₁ (fun x hx ↦ h x (Or.inl hx)), ih₂ (fun x hx ↦ h x (Or.inr hx))]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp only [GP2Expr.vars_sub, List.mem_append] at h
      simp only [evalExpr_sub, ih₁ (fun x hx ↦ h x (Or.inl hx)), ih₂ (fun x hx ↦ h x (Or.inr hx))]
  | mul e₁ e₂ ih₁ ih₂ =>
      simp only [GP2Expr.vars_mul, List.mem_append] at h
      simp only [evalExpr_mul, ih₁ (fun x hx ↦ h x (Or.inl hx)), ih₂ (fun x hx ↦ h x (Or.inr hx))]
  | listCons e₁ e₂ ih₁ ih₂ =>
      simp only [GP2Expr.vars_listCons, List.mem_append] at h
      simp only [evalExpr_listCons, ih₁ (fun x hx ↦ h x (Or.inl hx)),
        ih₂ (fun x hx ↦ h x (Or.inr hx))]
  | strConcat e₁ e₂ ih₁ ih₂ =>
      simp only [GP2Expr.vars_strConcat, List.mem_append] at h
      simp only [evalExpr_strConcat, ih₁ (fun x hx ↦ h x (Or.inl hx)),
        ih₂ (fun x hx ↦ h x (Or.inr hx))]

/-- Congruence of `evalCond` on valuations agreeing on `c.vars`. -/
lemma evalCond_congr {Vₗ V E : Type*} [Fintype E] [DecidableEq V]
    {G : GP2HostGraph V E} {gV : Vₗ → V} {α β : GP2Valuation} {c : GP2Cond Vₗ}
    (h : ∀ x ∈ c.vars, α x = β x) :
    evalCond G gV α c = evalCond G gV β c := by
  induction c with
  | tt => rfl
  | ff => rfl
  | edge _ _ => rfl
  | eq e₁ e₂ =>
      simp only [GP2Cond.vars, List.mem_append] at h
      simp only [evalCond_eq, evalExpr_congr (fun x hx ↦ h x (Or.inl hx)),
        evalExpr_congr (fun x hx ↦ h x (Or.inr hx))]
  | neq e₁ e₂ =>
      simp only [GP2Cond.vars, List.mem_append] at h
      simp only [evalCond_neq, evalExpr_congr (fun x hx ↦ h x (Or.inl hx)),
        evalExpr_congr (fun x hx ↦ h x (Or.inr hx))]
  | lt e₁ e₂ =>
      simp only [GP2Cond.vars, List.mem_append] at h
      simp only [evalCond_lt, evalExpr_congr (fun x hx ↦ h x (Or.inl hx)),
        evalExpr_congr (fun x hx ↦ h x (Or.inr hx))]
  | le e₁ e₂ =>
      simp only [GP2Cond.vars, List.mem_append] at h
      simp only [evalCond_le, evalExpr_congr (fun x hx ↦ h x (Or.inl hx)),
        evalExpr_congr (fun x hx ↦ h x (Or.inr hx))]
  | not c ih => exact congrArg Bool.not (ih h)
  | and c₁ c₂ ih₁ ih₂ =>
      simp only [GP2Cond.vars, List.mem_append] at h
      simp only [evalCond_and, ih₁ (fun x hx ↦ h x (Or.inl hx)), ih₂ (fun x hx ↦ h x (Or.inr hx))]
  | or c₁ c₂ ih₁ ih₂ =>
      simp only [GP2Cond.vars, List.mem_append] at h
      simp only [evalCond_or, ih₁ (fun x hx ↦ h x (Or.inl hx)), ih₂ (fun x hx ↦ h x (Or.inr hx))]

/-- Well-typedness of a single `(var, label)` binding. -/
@[expose] def BindingWellTyped (b : GP2Var × GP2Label) : Prop :=
  match b.1.kind with
  | .intVar => ∃ z, b.2 = [.int z]
  | .charVar => ∃ s, s.length = 1 ∧ b.2 = [.str s]
  | .stringVar => ∃ s, b.2 = [.str s]
  | .atomVar => ∃ a₀, b.2 = [a₀]
  | .listVar => True

/-- Default well-typed GP 2 value for any variable sort. -/
def defaultValForKind : GP2VarKind → GP2Label
  | .intVar => [.int 0]
  | .charVar => [.str "a"]
  | .stringVar => [.str ""]
  | .atomVar => [.int 0]
  | .listVar => []

/-- Turn a partial variable environment into a total `GP2Valuation`. -/
def envToValuation (env : List (GP2Var × GP2Label)) : GP2Valuation := fun x ↦
  match env.find? fun p ↦ decide (p.1 = x) with
  | some p => p.2
  | none => defaultValForKind x.kind

/-- Insert one `(x, val)` binding into `env`, comparing values with `labelEqSteps` when `x` is
already bound. -/
def insertBinding (env : List (GP2Var × GP2Label)) (x : GP2Var) (val : GP2Label) :
    Option (List (GP2Var × GP2Label)) × ℕ :=
  match env.find? fun p ↦ decide (p.1 = x) with
  | none => (some ((x, val) :: env), env.length + 1)
  | some p =>
      if p.2 = val then (some env, env.length + labelEqSteps p.2 val + 1)
      else (none, env.length + labelEqSteps p.2 val + 1)

/-- Merge a list of variable bindings into `env`, accumulating elementary comparison steps. -/
def mergeBindings (env : List (GP2Var × GP2Label)) :
    List (GP2Var × GP2Label) → Option (List (GP2Var × GP2Label)) × ℕ
  | [] => (some env, 0)
  | (x, val) :: rest =>
      let r₁ := insertBinding env x val
      match r₁.1 with
      | none => (none, r₁.2)
      | some env' =>
          let r₂ := mergeBindings env' rest
          (r₂.1, r₁.2 + r₂.2)

private lemma matchAtomPat_var_eq {p : AtomPat} {a : GP2Atom} {b : GP2Var × GP2Label}
    (h : (matchAtomPat p a).1 = some (some b)) :
    b.1 ∈ p.toExpr.vars ∧ BindingWellTyped b := by
  cases p with
  | constInt z => cases a <;> simp [matchAtomPat] at h; split_ifs at h; simp at h
  | constStr s => cases a <;> simp [matchAtomPat] at h; split_ifs at h; simp at h
  | var x hx =>
      cases hk : x.kind <;> cases a <;>
        simp only [matchAtomPat, hk, Option.some.injEq, reduceCtorEq] at h
      · subst h
        exact ⟨by simp [AtomPat.toExpr], by simp [BindingWellTyped, hk]⟩
      · split_ifs at h with hlen
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨by simp [AtomPat.toExpr], by simp [BindingWellTyped, hk, hlen]⟩
      · subst h
        exact ⟨by simp [AtomPat.toExpr], by simp [BindingWellTyped, hk]⟩
      · subst h
        exact ⟨by simp [AtomPat.toExpr], by simp [BindingWellTyped, hk]⟩
      · subst h
        exact ⟨by simp [AtomPat.toExpr], by simp [BindingWellTyped, hk]⟩

private lemma matchAtomPats_wellTyped {ps : List AtomPat} {l : GP2Label}
    {bs : List (GP2Var × GP2Label)} (h : (matchAtomPats ps l).1 = some bs) :
    ∀ b ∈ bs, BindingWellTyped b := by
  induction ps generalizing l bs with
  | nil =>
      cases l with
      | nil =>
          simp only [matchAtomPats, Option.some.injEq] at h
          subst h
          simp
      | cons _ _ => simp [matchAtomPats] at h
  | cons p rest ih =>
      cases l with
      | nil => simp [matchAtomPats] at h
      | cons a as =>
          simp only [matchAtomPats] at h
          cases h₁ : (matchAtomPat p a).1 with
          | none => simp [h₁] at h
          | some ob =>
              cases h₂ : (matchAtomPats rest as).1 with
              | none => simp [h₁, h₂] at h
              | some bs' =>
                  simp only [h₁, h₂, Option.some.injEq] at h
                  subst h
                  have hwt := ih h₂
                  cases ob with
                  | none => exact hwt
                  | some b =>
                      intro b' hb'
                      rcases List.mem_cons.mp hb' with rfl | hb''
                      · exact (matchAtomPat_var_eq h₁).2
                      · exact hwt b' hb''

private lemma atomPatsToExpr_vars (ps : List AtomPat) (tail : GP2Expr) :
    (atomPatsToExpr ps tail).vars = (atomPatsToExpr ps .empty).vars ++ tail.vars := by
  induction ps with
  | nil => simp [atomPatsToExpr]
  | cons p rest ih =>
      simp only [atomPatsToExpr, List.foldr_cons, GP2Expr.vars_listCons] at ih ⊢
      rw [ih, List.append_assoc]

private lemma matchAtomPats_sublist_vars {ps : List AtomPat} {l : GP2Label}
    {bs : List (GP2Var × GP2Label)} (h : (matchAtomPats ps l).1 = some bs) :
    (bs.map Prod.fst).Sublist (atomPatsToExpr ps .empty).vars := by
  induction ps generalizing l bs with
  | nil =>
      cases l with
      | nil =>
          simp only [matchAtomPats, Option.some.injEq] at h
          subst h
          simp
      | cons _ _ => simp [matchAtomPats] at h
  | cons p rest ih =>
      cases l with
      | nil => simp [matchAtomPats] at h
      | cons a as =>
          simp only [matchAtomPats] at h
          cases h₁ : (matchAtomPat p a).1 with
          | none => simp [h₁] at h
          | some ob =>
              cases h₂ : (matchAtomPats rest as).1 with
              | none => simp [h₁, h₂] at h
              | some bs' =>
                  simp only [h₁, h₂, Option.some.injEq] at h
                  subst h
                  have hsub := ih h₂
                  rw [atomPatsToExpr, List.foldr_cons]
                  simp only [GP2Expr.vars_listCons]
                  cases ob with
                  | none => exact hsub.trans (List.sublist_append_right _ _)
                  | some b =>
                      have hb := (matchAtomPat_var_eq h₁).1
                      have hsingle : [b.1].Sublist p.toExpr.vars := List.singleton_sublist.mpr hb
                      have happ := hsingle.append hsub
                      simpa [List.map_cons, List.singleton_append, atomPatsToExpr] using happ

private lemma matchAtomPats_covers_vars {ps : List AtomPat} {l : GP2Label}
    {bs : List (GP2Var × GP2Label)} (h : (matchAtomPats ps l).1 = some bs) :
    ∀ x ∈ (atomPatsToExpr ps .empty).vars, x ∈ bs.map Prod.fst := by
  induction ps generalizing l bs with
  | nil => simp [atomPatsToExpr]
  | cons q qs ih =>
      cases l with
      | nil => simp [matchAtomPats] at h
      | cons a as =>
          simp only [matchAtomPats] at h
          cases h₁ : (matchAtomPat q a).1 with
          | none => simp [h₁] at h
          | some ob =>
              cases h₂ : (matchAtomPats qs as).1 with
              | none => simp [h₁, h₂] at h
              | some bs' =>
                  simp only [h₁, h₂, Option.some.injEq] at h
                  subst h
                  intro x hx
                  rw [atomPatsToExpr, List.foldr_cons] at hx
                  simp only [GP2Expr.vars_listCons, List.mem_append] at hx
                  rcases hx with hx₁ | hx₂
                  · cases q with
                    | constInt _ => simp [AtomPat.toExpr] at hx₁
                    | constStr _ => simp [AtomPat.toExpr] at hx₁
                    | var y hy =>
                        simp only [AtomPat.toExpr, GP2Expr.vars_var, List.mem_singleton] at hx₁
                        subst hx₁
                        have hob_eq : ∃ v, ob = some (x, v) := by
                          cases hkx : x.kind <;> cases a <;> simp [matchAtomPat, hkx] at h₁
                          · exact ⟨_, h₁.symm⟩
                          · split_ifs at h₁ with hlen
                            simp only [Option.some.injEq] at h₁
                            exact ⟨_, h₁.symm⟩
                          · exact ⟨_, h₁.symm⟩
                          · exact ⟨_, h₁.symm⟩
                          · exact ⟨_, h₁.symm⟩
                        rcases hob_eq with ⟨v, rfl⟩
                        simp
                  · have hrec := ih h₂ x hx₂
                    cases ob with
                    | none => exact hrec
                    | some b₀ => exact List.mem_cons_of_mem _ hrec

private lemma matchSimpleLabelPat_spec {p : SimpleLabelPat} {l : GP2Label}
    {bs : List (GP2Var × GP2Label)} (h : (matchSimpleLabelPat p l).1 = some bs) :
    (bs.map Prod.fst).Sublist p.toExpr.vars ∧
    (∀ x ∈ p.toExpr.vars, x ∈ bs.map Prod.fst) ∧
    (∀ b ∈ bs, BindingWellTyped b) := by
  unfold matchSimpleLabelPat at h
  unfold SimpleLabelPat.toExpr
  cases hmid : p.mid with
  | none =>
      simp only [hmid] at h
      split_ifs at h with hlen
      · cases h₁ : (matchAtomPats p.pre (l.take p.pre.length)).1 with
        | none => simp [h₁] at h
        | some b₁ =>
            cases h₂ : (matchAtomPats p.suf (l.drop p.pre.length)).1 with
            | none => simp [h₁, h₂] at h
            | some b₂ =>
                simp only [h₁, h₂, Option.some.injEq] at h
                subst h
                rw [atomPatsToExpr_vars]
                refine ⟨?_, ?_, ?_⟩
                · rw [List.map_append]
                  exact (matchAtomPats_sublist_vars h₁).append (matchAtomPats_sublist_vars h₂)
                · intro x hx
                  rw [List.map_append, List.mem_append]
                  rcases List.mem_append.mp hx with hx₁ | hx₂
                  · exact Or.inl (matchAtomPats_covers_vars h₁ x hx₁)
                  · exact Or.inr (matchAtomPats_covers_vars h₂ x hx₂)
                · intro b hb
                  rcases List.mem_append.mp hb with hb₁ | hb₂
                  · exact matchAtomPats_wellTyped h₁ b hb₁
                  · exact matchAtomPats_wellTyped h₂ b hb₂
  | some x =>
      simp only [hmid] at h
      split_ifs at h with hlen
      · cases h₁ : (matchAtomPats p.pre (l.take p.pre.length)).1 with
        | none => simp [h₁] at h
        | some b₁ =>
            cases h₂ : (matchAtomPats p.suf (l.drop (l.length - p.suf.length))).1 with
            | none => simp [h₁, h₂] at h
            | some b₂ =>
                simp only [h₁, h₂, Option.some.injEq] at h
                subst h
                rw [atomPatsToExpr_vars]
                simp only [GP2Expr.vars_listCons, GP2Expr.vars_var, List.singleton_append]
                refine ⟨?_, ?_, ?_⟩
                · rw [List.map_append, List.map_cons]
                  exact (matchAtomPats_sublist_vars h₁).append
                    (List.Sublist.cons_cons x (matchAtomPats_sublist_vars h₂))
                · intro y hy
                  rw [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
                  rcases List.mem_append.mp hy with hy₁ | hy₂
                  · exact Or.inl (matchAtomPats_covers_vars h₁ y hy₁)
                  · rcases List.mem_cons.mp hy₂ with rfl | hy₃
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (matchAtomPats_covers_vars h₂ y hy₃))
                · intro b hb
                  rcases List.mem_append.mp hb with hb₁ | hb₂
                  · exact matchAtomPats_wellTyped h₁ b hb₁
                  · rcases List.mem_cons.mp hb₂ with rfl | hb₃
                    · simp [BindingWellTyped, p.mid_isList x hmid]
                    · exact matchAtomPats_wellTyped h₂ b hb₃

private lemma insertBinding_steps_of_noDupNonInt
    {env : List (GP2Var × GP2Label)} {x : GP2Var} {val : GP2Label}
    (hwt : ∀ p ∈ env, p.1.kind.isNonInt = false → labelCost p.2 ≤ 2)
    (hnoRepeat : x ∈ env.map Prod.fst → x.kind.isNonInt = false) :
    (insertBinding env x val).2 ≤ env.length + 4 := by
  unfold insertBinding
  cases hf : env.find? fun p ↦ decide (p.1 = x) with
  | none => simp only []; omega
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hdec : decide (p.1 = x) = true :=
        List.find?_some (p := fun q : GP2Var × GP2Label ↦ decide (q.1 = x)) hf
      have hpx : p.1 = x := of_decide_eq_true hdec
      have hx_in : x ∈ env.map Prod.fst := List.mem_map.mpr ⟨p, hmem, hpx⟩
      have hcost : labelCost p.2 ≤ 2 := hwt p hmem (hpx ▸ hnoRepeat hx_in)
      have hstep : labelEqSteps p.2 val ≤ 3 := (labelEqSteps_le_left p.2 val).trans (by omega)
      dsimp only
      split_ifs <;> omega

/-- Under fast-rule condition (2) (no duplicate list, string, or atom variables), merging all
bindings into `env` runs in time bounded by `bs.length * (M + 4)`, independent of host list
and string lengths (`main.tex:276`). -/
theorem mergeBindings_steps_bound (M : ℕ) :
    ∀ (env bs : List (GP2Var × GP2Label)),
      env.length + bs.length ≤ M →
      (∀ p ∈ env, p.1.kind.isNonInt = false → labelCost p.2 ≤ 2) →
      (∀ p ∈ bs, p.1.kind.isNonInt = false → labelCost p.2 ≤ 2) →
      (((env.map Prod.fst ++ bs.map Prod.fst).filter fun x ↦ x.kind.isNonInt).Nodup) →
      (mergeBindings env bs).2 ≤ bs.length * (M + 4)
  | env, [], _, _, _, _ => by simp [mergeBindings]
  | env, (x, val) :: rest, hlen, hwtE, hwtB, hnd => by
      simp only [mergeBindings]
      have hnoRep : x ∈ env.map Prod.fst → x.kind.isNonInt = false := by
        intro hx
        by_contra hni
        have htrue : x.kind.isNonInt = true := by cases h : x.kind.isNonInt <;> simp_all
        rw [List.filter_append] at hnd
        simp only [List.map_cons] at hnd
        rw [List.filter_cons_of_pos (p := fun y : GP2Var ↦ y.kind.isNonInt) htrue] at hnd
        have hmem_l : x ∈ (env.map Prod.fst).filter fun y ↦ y.kind.isNonInt :=
          List.mem_filter.mpr ⟨hx, htrue⟩
        exact (List.nodup_append.mp hnd).2.2 x hmem_l x List.mem_cons_self rfl
      have hstep₁ : (insertBinding env x val).2 ≤ env.length + 4 :=
        insertBinding_steps_of_noDupNonInt hwtE hnoRep
      cases hr₁ : (insertBinding env x val).1 with
      | none =>
          simp only [List.length_cons] at hlen ⊢
          have : env.length + 4 ≤ M + 4 := by omega
          have : M + 4 ≤ (rest.length + 1) * (M + 4) := by nlinarith
          omega
      | some env' =>
          have henv'_spec : env' = env ∨ env' = (x, val) :: env := by
            unfold insertBinding at hr₁
            cases hf : env.find? fun p ↦ decide (p.1 = x) with
            | none => simp [hf] at hr₁; exact Or.inr hr₁.symm
            | some p =>
                simp only [hf] at hr₁
                split_ifs at hr₁
                · simp only [Option.some.injEq] at hr₁; exact Or.inl hr₁.symm
          have hlen' : env'.length + rest.length ≤ M := by
            rcases henv'_spec with rfl | rfl <;> simp only [List.length_cons] at hlen ⊢ <;> omega
          have hwtE' : ∀ p ∈ env', p.1.kind.isNonInt = false → labelCost p.2 ≤ 2 := by
            rcases henv'_spec with rfl | rfl
            · exact hwtE
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hwtB (x, val) List.mem_cons_self
              · exact hwtE p hp'
          have hwtB' : ∀ p ∈ rest, p.1.kind.isNonInt = false → labelCost p.2 ≤ 2 :=
            fun p hp ↦ hwtB p (List.mem_cons_of_mem _ hp)
          have hnd' : ((env'.map Prod.fst ++ rest.map Prod.fst).filter
              fun y ↦ y.kind.isNonInt).Nodup := by
            rcases henv'_spec with rfl | rfl
            · rw [List.filter_append] at hnd ⊢
              simp only [List.map_cons] at hnd
              have hsub : ((rest.map Prod.fst).filter fun y ↦ y.kind.isNonInt).Sublist
                  ((x :: rest.map Prod.fst).filter fun y ↦ y.kind.isNonInt) :=
                (List.sublist_cons_self x _).filter _
              exact hnd.sublist ((List.Sublist.refl _).append hsub)
            · simp only [List.map_cons] at hnd ⊢
              rw [List.filter_append] at hnd ⊢
              by_cases hxt : x.kind.isNonInt = true
              · rw [List.filter_cons_of_pos (p := fun y : GP2Var ↦ y.kind.isNonInt) hxt] at hnd ⊢
                have hperm : List.Perm
                    ((x :: (env.map Prod.fst).filter (fun y ↦ y.kind.isNonInt)) ++
                      (rest.map Prod.fst).filter (fun y ↦ y.kind.isNonInt))
                    ((env.map Prod.fst).filter (fun y ↦ y.kind.isNonInt) ++
                      x :: (rest.map Prod.fst).filter (fun y ↦ y.kind.isNonInt)) := by
                  rw [List.cons_append]
                  exact List.perm_middle.symm
                exact hperm.nodup_iff.mpr hnd
              · have hxf : x.kind.isNonInt = false := by cases h : x.kind.isNonInt <;> simp_all
                rw [List.filter_cons_of_neg (p := fun y : GP2Var ↦ y.kind.isNonInt)
                  (by simp [hxf])] at hnd ⊢
                exact hnd
          have hrec := mergeBindings_steps_bound M env' rest hlen' hwtE' hwtB' hnd'
          simp only [List.length_cons] at hlen ⊢
          have : env.length + 4 ≤ M + 4 := by omega
          calc (insertBinding env x val).2 + (mergeBindings env' rest).2
              ≤ (M + 4) + rest.length * (M + 4) := by omega
            _ = (rest.length + 1) * (M + 4) := by ring

private lemma insertBinding_iff (env : List (GP2Var × GP2Label))
    (hnd : (env.map Prod.fst).Nodup) (x : GP2Var) (val : GP2Label) (α : GP2Valuation)
    (hag : ∀ p ∈ env, α p.1 = p.2) :
    α x = val ↔
      ∃ env', (insertBinding env x val).1 = some env' ∧
        (env'.map Prod.fst).Nodup ∧
        (∀ p ∈ env', α p.1 = p.2) ∧
        (∀ p ∈ env, p ∈ env') ∧ (x, val) ∈ env' := by
  unfold insertBinding
  cases hf : env.find? fun p ↦ decide (p.1 = x) with
  | none =>
      have hnotin : x ∉ env.map Prod.fst := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨p, hp, hpx⟩
        have hfalse := List.find?_eq_none.mp hf p hp
        simp [hpx] at hfalse
      constructor
      · intro hx
        refine ⟨(x, val) :: env, rfl, List.nodup_cons.mpr ⟨hnotin, hnd⟩, ?_,
          fun p hp ↦ List.mem_cons_of_mem _ hp, List.mem_cons_self⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hx
        · exact hag p hp'
      · rintro ⟨env', _, _, hag', _, hmem⟩
        exact hag' (x, val) hmem
  | some p =>
      have hpmem := List.mem_of_find?_eq_some hf
      have hdec : decide (p.1 = x) = true :=
        List.find?_some (p := fun q : GP2Var × GP2Label ↦ decide (q.1 = x)) hf
      have hpx : p.1 = x := of_decide_eq_true hdec
      have hαx : α x = p.2 := hpx ▸ hag p hpmem
      constructor
      · intro hx
        have heq : p.2 = val := hαx.symm.trans hx
        refine ⟨env, by simp [heq], hnd, hag, fun _ h ↦ h, ?_⟩
        rcases p with ⟨p1, p2⟩
        simp only at hpx heq
        subst hpx; subst heq
        exact hpmem
      · rintro ⟨env', _, _, hag', _, hmem⟩
        exact hag' (x, val) hmem

/-- Soundness and completeness of `mergeBindings` against a valuation `α`. -/
theorem mergeBindings_iff :
    ∀ (env bs : List (GP2Var × GP2Label)),
      (env.map Prod.fst).Nodup →
      (∀ α : GP2Valuation, (∀ p ∈ env, α p.1 = p.2) →
        ((∀ b ∈ bs, α b.1 = b.2) ↔
          ∃ env', (mergeBindings env bs).1 = some env' ∧
            (env'.map Prod.fst).Nodup ∧
            (∀ p ∈ env', α p.1 = p.2) ∧
            (∀ p ∈ env, p ∈ env') ∧
            (∀ b ∈ bs, b ∈ env')))
  | env, [], hnd, α, hag =>
      ⟨fun _ ↦ ⟨env, rfl, hnd, hag, fun _ h ↦ h, by simp⟩,
        fun _ _ h ↦ absurd h (List.not_mem_nil)⟩
  | env, (x, val) :: rest, hnd, α, hag => by
      simp only [mergeBindings]
      constructor
      · intro hbs
        have hx : α x = val := hbs (x, val) List.mem_cons_self
        rcases (insertBinding_iff env hnd x val α hag).mp hx with
          ⟨env₁, hr₁, hnd₁, hag₁, hsub₁, hxmem⟩
        simp only [hr₁]
        rcases (mergeBindings_iff env₁ rest hnd₁ α hag₁).mp
          (fun b hb ↦ hbs b (List.mem_cons_of_mem _ hb)) with
          ⟨env₂, hr₂, hnd₂, hag₂, hsub₂, hrest_mem⟩
        refine ⟨env₂, hr₂, hnd₂, hag₂, fun p hp ↦ hsub₂ p (hsub₁ p hp), ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hsub₂ _ hxmem
        · exact hrest_mem b hb'
      · rintro ⟨env₂, _, _, hag₂, _, hmem⟩
        exact fun b hb ↦ hag₂ b (hmem b hb)

/-- Structural specification of a successful `mergeBindings` result. -/
theorem mergeBindings_some_nodup_and_mem :
    ∀ (env bs env' : List (GP2Var × GP2Label)),
      (env.map Prod.fst).Nodup →
      (mergeBindings env bs).1 = some env' →
      (env'.map Prod.fst).Nodup ∧
      (∀ p ∈ env, p ∈ env') ∧
      (∀ b ∈ bs, b ∈ env') ∧
      (∀ p ∈ env', p ∈ env ∨ p ∈ bs)
  | env, [], env', hnd, h => by
      simp only [mergeBindings, Option.some.injEq] at h
      subst h
      exact ⟨hnd, fun _ h ↦ h, by simp, fun _ h ↦ Or.inl h⟩
  | env, (x, val) :: rest, env', hnd, h => by
      simp only [mergeBindings] at h
      cases hr₁ : (insertBinding env x val).1 with
      | none => simp [hr₁] at h
      | some env₁ =>
          simp only [hr₁] at h
          have h₁ : (env₁.map Prod.fst).Nodup ∧ (∀ p ∈ env, p ∈ env₁) ∧ (x, val) ∈ env₁ ∧
              (∀ p ∈ env₁, p ∈ env ∨ p = (x, val)) := by
            unfold insertBinding at hr₁
            cases hf : env.find? fun p ↦ decide (p.1 = x) with
            | none =>
                simp only [hf, Option.some.injEq] at hr₁
                subst hr₁
                have hnotin : x ∉ env.map Prod.fst := by
                  intro hmem
                  rcases List.mem_map.mp hmem with ⟨p, hp, hpx⟩
                  have hfalse := List.find?_eq_none.mp hf p hp
                  simp [hpx] at hfalse
                exact ⟨List.nodup_cons.mpr ⟨hnotin, hnd⟩,
                  fun _ h ↦ List.mem_cons_of_mem _ h, List.mem_cons_self,
                  fun p hp ↦ (List.mem_cons.mp hp).elim Or.inr Or.inl⟩
            | some p =>
                simp only [hf] at hr₁
                split_ifs at hr₁ with heq
                · simp only [Option.some.injEq] at hr₁
                  subst hr₁
                  have hpmem := List.mem_of_find?_eq_some hf
                  have hdec : decide (p.1 = x) = true :=
                    List.find?_some (p := fun q : GP2Var × GP2Label ↦ decide (q.1 = x)) hf
                  have hpx : p.1 = x := of_decide_eq_true hdec
                  refine ⟨hnd, fun _ h ↦ h, ?_, fun _ h ↦ Or.inl h⟩
                  rcases p with ⟨p1, p2⟩; simp only at hpx heq; subst hpx; subst heq; exact hpmem
          rcases mergeBindings_some_nodup_and_mem env₁ rest env' h₁.1 h with
            ⟨hnd', hsub₁, hsub₂, hmem'⟩
          refine ⟨hnd', fun p hp ↦ hsub₁ p (h₁.2.1 p hp), ?_, ?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hsub₁ _ h₁.2.2.1
            · exact hsub₂ b hb'
          · intro p hp
            rcases hmem' p hp with hp₁ | hp₂
            · rcases h₁.2.2.2 p hp₁ with hpe | rfl
              · exact Or.inl hpe
              · exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ hp₂)

/-- `envToValuation` produces a well-typed GP 2 valuation whenever every binding in `env` is
well-typed. -/
theorem envToValuation_wellTyped {env : List (GP2Var × GP2Label)}
    (hwt : ∀ b ∈ env, BindingWellTyped b) :
    (envToValuation env).WellTyped := by
  rw [GP2Valuation.wellTyped_iff]
  intro x
  unfold envToValuation
  cases hf : env.find? fun p ↦ decide (p.1 = x) with
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hdec : decide (p.1 = x) = true :=
        List.find?_some (p := fun q : GP2Var × GP2Label ↦ decide (q.1 = x)) hf
      have hpx : p.1 = x := of_decide_eq_true hdec
      have hpwt := hwt p hmem
      unfold BindingWellTyped at hpwt
      cases hk : x.kind <;> simp only [hk, hpx] at hpwt ⊢ <;> exact hpwt
  | none =>
      cases hk : x.kind with
      | intVar => exact ⟨0, rfl⟩
      | charVar => exact ⟨"a", rfl, rfl⟩
      | stringVar => exact ⟨"", rfl⟩
      | atomVar => exact ⟨.int 0, rfl⟩
      | listVar => trivial

/-- `envToValuation` agrees with every binding in a duplicate-free environment. -/
theorem envToValuation_eq_of_mem {env : List (GP2Var × GP2Label)}
    (hnd : (env.map Prod.fst).Nodup) {x : GP2Var} {val : GP2Label}
    (hmem : (x, val) ∈ env) :
    envToValuation env x = val := by
  unfold envToValuation
  induction env with
  | nil => simp at hmem
  | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simp
      · have hne : p.1 ≠ x := fun h ↦ hnd.1 (h ▸ List.mem_map.mpr ⟨(x, val), hrest, rfl⟩)
        simp [hne, ih hnd.2 hrest]

/-- Collect bindings from matching a list of `(SimpleLabelPat × GP2Label)` items in sequence. -/
def collectLabelBindings :
    List (SimpleLabelPat × GP2Label) → Option (List (GP2Var × GP2Label)) × ℕ
  | [] => (some [], 0)
  | (p, l) :: rest =>
      let r₁ := matchSimpleLabelPat p l
      match r₁.1 with
      | none => (none, r₁.2)
      | some bs₁ =>
          let r₂ := collectLabelBindings rest
          match r₂.1 with
          | none => (none, r₁.2 + r₂.2)
          | some bs₂ => (some (bs₁ ++ bs₂), r₁.2 + r₂.2)

/-- Syntactic step bound for `collectLabelBindings`. -/
theorem collectLabelBindings_steps_le (items : List (SimpleLabelPat × GP2Label)) :
    (collectLabelBindings items).2 ≤ (items.map fun x ↦ x.1.stepBound).sum := by
  induction items with
  | nil => simp [collectLabelBindings]
  | cons x rest ih =>
      rcases x with ⟨p, l⟩
      simp only [collectLabelBindings, List.map_cons, List.sum_cons]
      have h₁ := matchSimpleLabelPat_steps_le p l
      cases (matchSimpleLabelPat p l).1 with
      | none => simp only []; omega
      | some bs₁ =>
          cases (collectLabelBindings rest).1 with
          | none => simp only []; omega
          | some bs₂ => simp only []; omega

/-- Variable-coverage and well-typedness specification for `collectLabelBindings`. -/
theorem collectLabelBindings_spec (items : List (SimpleLabelPat × GP2Label))
    {bs : List (GP2Var × GP2Label)} (h : (collectLabelBindings items).1 = some bs) :
    (bs.map Prod.fst).Sublist (items.flatMap fun x ↦ x.1.toExpr.vars) ∧
    (∀ x ∈ items.flatMap fun y ↦ y.1.toExpr.vars, x ∈ bs.map Prod.fst) ∧
    (∀ b ∈ bs, BindingWellTyped b) := by
  induction items generalizing bs with
  | nil =>
      simp only [collectLabelBindings, Option.some.injEq] at h
      subst h
      simp
  | cons item rest ih =>
      rcases item with ⟨p, l⟩
      simp only [collectLabelBindings] at h
      cases h₁ : (matchSimpleLabelPat p l).1 with
      | none => simp [h₁] at h
      | some bs₁ =>
          cases h₂ : (collectLabelBindings rest).1 with
          | none => simp [h₁, h₂] at h
          | some bs₂ =>
              simp only [h₁, h₂, Option.some.injEq] at h
              subst h
              rcases matchSimpleLabelPat_spec h₁ with ⟨hsub₁, hcov₁, hwt₁⟩
              rcases ih h₂ with ⟨hsub₂, hcov₂, hwt₂⟩
              refine ⟨?_, ?_, ?_⟩
              · rw [List.map_append, List.flatMap_cons]
                exact hsub₁.append hsub₂
              · intro x hx
                rw [List.flatMap_cons, List.mem_append] at hx
                rw [List.map_append, List.mem_append]
                rcases hx with hx₁ | hx₂
                · exact Or.inl (hcov₁ x hx₁)
                · exact Or.inr (hcov₂ x hx₂)
              · intro b hb
                rcases List.mem_append.mp hb with hb₁ | hb₂
                · exact hwt₁ b hb₁
                · exact hwt₂ b hb₂

/-- Soundness and completeness of `collectLabelBindings` against `evalExpr`. -/
theorem collectLabelBindings_iff {α : GP2Valuation} (hα : α.WellTyped)
    (items : List (SimpleLabelPat × GP2Label)) :
    (∀ x ∈ items, evalExpr α x.1.toExpr = some x.2) ↔
      ∃ bs, (collectLabelBindings items).1 = some bs ∧ ∀ b ∈ bs, α b.1 = b.2 := by
  induction items with
  | nil => simp [collectLabelBindings]
  | cons item rest ih =>
      rcases item with ⟨p, l⟩
      simp only [List.mem_cons, forall_eq_or_imp, collectLabelBindings]
      constructor
      · rintro ⟨h₁, h₂⟩
        rcases (matchSimpleLabelPat_iff hα p l).mp h₁ with ⟨bs₁, hbs₁, hag₁⟩
        rcases ih.mp h₂ with ⟨bs₂, hbs₂, hag₂⟩
        refine ⟨bs₁ ++ bs₂, by simp [hbs₁, hbs₂], ?_⟩
        intro b hb
        rcases List.mem_append.mp hb with h | h
        · exact hag₁ b h
        · exact hag₂ b h
      · rintro ⟨bs, hbs, hag⟩
        cases h₁ : (matchSimpleLabelPat p l).1 with
        | none => simp [h₁] at hbs
        | some bs₁ =>
            cases h₂ : (collectLabelBindings rest).1 with
            | none => simp [h₁, h₂] at hbs
            | some bs₂ =>
                simp only [h₁, h₂, Option.some.injEq] at hbs
                subst hbs
                exact ⟨(matchSimpleLabelPat_iff hα p l).mpr
                  ⟨bs₁, h₁, fun b h ↦ hag b (List.mem_append_left _ h)⟩,
                  ih.mpr ⟨bs₂, h₂, fun b h ↦ hag b (List.mem_append_right _ h)⟩⟩

/-- From `NoRepeatedNonIntVars` on `L`, the flattened list of non-integer variable occurrences
across duplicate-free vertex and edge lists is duplicate-free. -/
theorem nodup_nonInt_of_noRepeated {Vₗ Eₗ : Type*}
    {L : GP2RuleGraph Vₗ Eₗ} (hno : L.NoRepeatedNonIntVars)
    {vs : List Vₗ} {es : List Eₗ} (hvs : vs.Nodup) (hes : es.Nodup) :
    (((vs.flatMap fun v ↦ (L.nodeExpr v).vars) ++
      (es.flatMap fun e ↦ (L.edgeExpr e).vars)).filter fun x ↦ x.kind.isNonInt).Nodup := by
  rcases (L.noRepeatedNonIntVars_iff).mp hno with ⟨hVnd, hEnd, hVdisj, hEdisj, hVEdisj⟩
  have hV_flat : ((vs.flatMap fun v ↦ (L.nodeExpr v).vars).filter
      fun x ↦ x.kind.isNonInt).Nodup := by
    induction vs with
    | nil => simp
    | cons v rest ih =>
        simp only [List.nodup_cons] at hvs
        rw [List.flatMap_cons, List.filter_append]
        refine List.nodup_append.mpr ⟨hVnd v, ih hvs.2, ?_⟩
        intro x hx₁ y hy₂ hxy
        subst hxy
        simp only [List.mem_filter, List.mem_flatMap] at hy₂
        rcases hy₂ with ⟨⟨w, hw, hxw⟩, hni⟩
        have hne : v ≠ w := fun h ↦ hvs.1 (h ▸ hw)
        exact hVdisj v w hne x hx₁ (List.mem_filter.mpr ⟨hxw, hni⟩)
  have hE_flat : ((es.flatMap fun e ↦ (L.edgeExpr e).vars).filter
      fun x ↦ x.kind.isNonInt).Nodup := by
    induction es with
    | nil => simp
    | cons e rest ih =>
        simp only [List.nodup_cons] at hes
        rw [List.flatMap_cons, List.filter_append]
        refine List.nodup_append.mpr ⟨hEnd e, ih hes.2, ?_⟩
        intro x hx₁ y hy₂ hxy
        subst hxy
        simp only [List.mem_filter, List.mem_flatMap] at hy₂
        rcases hy₂ with ⟨⟨e', he', hxe'⟩, hni⟩
        have hne : e ≠ e' := fun h ↦ hes.1 (h ▸ he')
        exact hEdisj e e' hne x hx₁ (List.mem_filter.mpr ⟨hxe', hni⟩)
  rw [List.filter_append]
  refine List.nodup_append.mpr ⟨hV_flat, hE_flat, ?_⟩
  intro x hx₁ y hy₂ hxy
  subst hxy
  simp only [List.mem_filter, List.mem_flatMap] at hx₁ hy₂
  rcases hx₁ with ⟨⟨v, _, hxv⟩, hni⟩
  rcases hy₂ with ⟨⟨e, _, hxe⟩, _⟩
  exact hVEdisj v e x (List.mem_filter.mpr ⟨hxv, hni⟩) (List.mem_filter.mpr ⟨hxe, hni⟩)

/-- Every well-typed binding for an `int` or `char` variable has label comparison cost `≤ 2`. -/
lemma BindingWellTyped.labelCost_le_two {p : GP2Var × GP2Label}
    (hwt : BindingWellTyped p) (hni : p.1.kind.isNonInt = false) :
    labelCost p.2 ≤ 2 := by
  unfold BindingWellTyped at hwt
  cases hk : p.1.kind <;> simp only [hk, GP2VarKind.isNonInt_intVar,
    GP2VarKind.isNonInt_charVar, GP2VarKind.isNonInt_stringVar,
    GP2VarKind.isNonInt_atomVar, GP2VarKind.isNonInt_listVar] at hni hwt
  · rcases hwt with ⟨z, hz⟩; simp [hz]
  · rcases hwt with ⟨s, hs, hps⟩; simp [hps, hs]
  · simp at hni
  · simp at hni
  · simp at hni

@[simp] lemma AtomPat.toExpr_constInt (z : ℤ) :
    (AtomPat.constInt z).toExpr = .constInt z := rfl
@[simp] lemma AtomPat.toExpr_constStr (s : String) :
    (AtomPat.constStr s).toExpr = .constStr s := rfl
@[simp] lemma AtomPat.toExpr_var (x : GP2Var) (hx : x.kind ≠ .listVar) :
    (AtomPat.var x hx).toExpr = .var x := rfl

@[simp] lemma atomPatsToExpr_nil (tail : GP2Expr) : atomPatsToExpr [] tail = tail := rfl
@[simp] lemma atomPatsToExpr_cons (p : AtomPat) (ps : List AtomPat) (tail : GP2Expr) :
    atomPatsToExpr (p :: ps) tail = .listCons p.toExpr (atomPatsToExpr ps tail) := rfl

@[simp] lemma SimpleLabelPat.toExpr_of_mid_none (pre suf : List AtomPat)
    (h : ∀ x, (none : Option GP2Var) = some x → x.kind = .listVar) :
    (SimpleLabelPat.mk pre none h suf).toExpr =
      atomPatsToExpr pre (atomPatsToExpr suf .empty) := rfl
@[simp] lemma SimpleLabelPat.toExpr_of_mid_some (pre suf : List AtomPat) (x : GP2Var)
    (h : ∀ y, some x = some y → y.kind = .listVar) :
    (SimpleLabelPat.mk pre (some x) h suf).toExpr =
      atomPatsToExpr pre (.listCons (.var x) (atomPatsToExpr suf .empty)) := rfl

@[simp] lemma GP2Cond.vars_tt {Vₗ : Type*} : (GP2Cond.tt : GP2Cond Vₗ).vars = [] := rfl
@[simp] lemma GP2Cond.vars_ff {Vₗ : Type*} : (GP2Cond.ff : GP2Cond Vₗ).vars = [] := rfl
@[simp] lemma GP2Cond.vars_edge {Vₗ : Type*} (u v : Vₗ) : (GP2Cond.edge u v).vars = [] := rfl
@[simp] lemma GP2Cond.vars_eq {Vₗ : Type*} (e₁ e₂ : GP2Expr) :
    (GP2Cond.eq e₁ e₂ : GP2Cond Vₗ).vars = e₁.vars ++ e₂.vars := rfl
@[simp] lemma GP2Cond.vars_neq {Vₗ : Type*} (e₁ e₂ : GP2Expr) :
    (GP2Cond.neq e₁ e₂ : GP2Cond Vₗ).vars = e₁.vars ++ e₂.vars := rfl
@[simp] lemma GP2Cond.vars_lt {Vₗ : Type*} (e₁ e₂ : GP2Expr) :
    (GP2Cond.lt e₁ e₂ : GP2Cond Vₗ).vars = e₁.vars ++ e₂.vars := rfl
@[simp] lemma GP2Cond.vars_le {Vₗ : Type*} (e₁ e₂ : GP2Expr) :
    (GP2Cond.le e₁ e₂ : GP2Cond Vₗ).vars = e₁.vars ++ e₂.vars := rfl
@[simp] lemma GP2Cond.vars_not {Vₗ : Type*} (c : GP2Cond Vₗ) :
    (GP2Cond.not c).vars = c.vars := rfl
@[simp] lemma GP2Cond.vars_and {Vₗ : Type*} (c₁ c₂ : GP2Cond Vₗ) :
    (GP2Cond.and c₁ c₂).vars = c₁.vars ++ c₂.vars := rfl
@[simp] lemma GP2Cond.vars_or {Vₗ : Type*} (c₁ c₂ : GP2Cond Vₗ) :
    (GP2Cond.or c₁ c₂).vars = c₁.vars ++ c₂.vars := rfl

end Papers.arxiv_2002_02914
