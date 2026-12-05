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

public import CslibFrontier.Computability.Circuit.Frontier.Multigraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core GP 2 Graph, Expression, Rule, and Match Definitions

Core mathematical carriers for the formalization of *Improving the GP 2 Compiler*
(Campbell, Romo, Plump, `arXiv:2002.02914`), reusing `Cslib.Circuits.Frontier.Multigraph`
for finite directed multigraphs with parallel edges and loops.

## Main definitions

- `GP2Atom`, `GP2Label`: GP 2 host-graph label atoms (integers and character strings) and
  lists (`main.tex`, §1.2).
- `GP2VarKind`, `GP2Var`, `GP2Expr`, `GP2Cond`: GP 2 label expressions, variable sorts, and
  application conditions (`main.tex`, §1.2–§1.3).
- `GP2HostGraph`, `GP2RuleGraph`, `GP2Rule`: rooted labelled directed multigraphs and
  conditional GP 2 rules (`main.tex`, §1.2–§1.3).
- `GP2Rule.IsFast`: the three-part definition of a fast conditional rule (`main.tex:276`).
- `RootedPreMatch`, `GP2Match`, `HostGraphRep`: injective rooted matches (with optional
  root-reflection mode, §2.5), the dangling condition (§1.2), and adjacency/root-list
  representations (§1.4, §2.2–§2.3).

## Main results

- `satisfiesDangling_iff_degree_eq`: exact equivalence between the DPO dangling condition
  and constant-time in-degree/out-degree equality checks on deleted nodes (§1.2, §1.4).
- `labelCost_le_exprMaxCost`: syntactic constant upper bound on the comparison cost of any
  expression containing no list, string, or atom variable (§1.3).
-/

public section

namespace Papers.arxiv_2002_02914

open Cslib.Circuits.Frontier

/-! ### GP 2 Labels, Variables, Expressions, and Conditions (§1.2–§1.3) -/

/-- An atomic value in a GP 2 label list: an integer or a character string (`main.tex:261`). -/
inductive GP2Atom : Type
  | int (z : ℤ)
  | str (s : String)
  deriving DecidableEq, Repr

/-- A GP 2 host-graph label is a list of atoms (`main.tex:261`). -/
abbrev GP2Label : Type := List GP2Atom

/-- Comparison size of a single GP 2 atom (1 for an integer, string length + 1 for a string). -/
@[expose] def atomCost : GP2Atom → ℕ
  | .int _ => 1
  | .str s => s.length + 1

/-- Comparison size of a GP 2 label list. -/
@[expose] def labelCost : GP2Label → ℕ
  | [] => 0
  | a :: l => atomCost a + labelCost l

/-- Elementary step count for comparing two GP 2 atoms for equality. -/
@[expose] def atomEqSteps : GP2Atom → GP2Atom → ℕ
  | .int _, .int _ => 1
  | .str s₁, .str s₂ => min s₁.length s₂.length + 1
  | .int _, .str _ => 1
  | .str _, .int _ => 1

/-- Elementary step count for comparing two GP 2 labels element-by-element, stopping at the
first mismatch or end of the shorter list. -/
@[expose] def labelEqSteps : GP2Label → GP2Label → ℕ
  | [], [] => 1
  | [], _ :: _ => 1
  | _ :: _, [] => 1
  | a :: l₁, b :: l₂ =>
      if a = b then atomEqSteps a b + labelEqSteps l₁ l₂ else atomEqSteps a b

lemma atomEqSteps_le_left (a b : GP2Atom) : atomEqSteps a b ≤ atomCost a := by
  cases a <;> cases b <;> simp [atomEqSteps, atomCost]

lemma atomEqSteps_le_right (a b : GP2Atom) : atomEqSteps a b ≤ atomCost b := by
  cases a <;> cases b <;> simp [atomEqSteps, atomCost]

/-- Comparing two GP 2 labels takes at most `labelCost l₁ + 1` elementary steps, regardless of
the length or contents of `l₂`. -/
theorem labelEqSteps_le_left (l₁ l₂ : GP2Label) : labelEqSteps l₁ l₂ ≤ labelCost l₁ + 1 := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [labelEqSteps, labelCost]
  | cons a t₁ ih =>
      cases l₂ with
      | nil => simp [labelEqSteps, labelCost]
      | cons b t₂ =>
          simp only [labelEqSteps, labelCost]
          split_ifs
          · have h1 := atomEqSteps_le_left a b
            have h2 := ih t₂
            omega
          · have h1 := atomEqSteps_le_left a b
            omega

/-- Comparing two GP 2 labels takes at most `labelCost l₂ + 1` elementary steps, regardless of
the length or contents of `l₁`. -/
theorem labelEqSteps_le_right (l₁ l₂ : GP2Label) : labelEqSteps l₁ l₂ ≤ labelCost l₂ + 1 := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [labelEqSteps, labelCost]
  | cons a t₁ ih =>
      cases l₂ with
      | nil => simp [labelEqSteps, labelCost]
      | cons b t₂ =>
          simp only [labelEqSteps, labelCost]
          split_ifs
          · have h1 := atomEqSteps_le_right a b
            have h2 := ih t₂
            omega
          · have h1 := atomEqSteps_le_right a b
            omega

/-- Variable sorts in GP 2 label expressions (`main.tex:276`). -/
inductive GP2VarKind : Type
  | intVar
  | charVar
  | stringVar
  | atomVar
  | listVar
  deriving DecidableEq, Repr

/-- Whether a variable sort is a list, string, or atom variable (`main.tex:276`). -/
@[expose] def GP2VarKind.isNonInt : GP2VarKind → Bool
  | .intVar => false
  | .charVar => false
  | .stringVar => true
  | .atomVar => true
  | .listVar => true

/-- A typed variable in a GP 2 rule (`main.tex:261, 276`). -/
@[ext] structure GP2Var : Type where
  /-- Identifier of the variable. -/
  name : String
  /-- Sort of the variable. -/
  kind : GP2VarKind
  deriving DecidableEq, Repr

/-- GP 2 label expression AST (`main.tex:261, 276`). -/
inductive GP2Expr : Type
  | empty
  | constInt (z : ℤ)
  | constStr (s : String)
  | var (x : GP2Var)
  | neg (e : GP2Expr)
  | add (e₁ e₂ : GP2Expr)
  | sub (e₁ e₂ : GP2Expr)
  | mul (e₁ e₂ : GP2Expr)
  | listCons (e₁ e₂ : GP2Expr)
  | strConcat (e₁ e₂ : GP2Expr)
  deriving DecidableEq, Repr

/-- Variable occurrences in a GP 2 expression (with multiplicity). -/
@[expose] def GP2Expr.vars : GP2Expr → List GP2Var
  | .empty => []
  | .constInt _ => []
  | .constStr _ => []
  | .var x => [x]
  | .neg e => e.vars
  | .add e₁ e₂ => e₁.vars ++ e₂.vars
  | .sub e₁ e₂ => e₁.vars ++ e₂.vars
  | .mul e₁ e₂ => e₁.vars ++ e₂.vars
  | .listCons e₁ e₂ => e₁.vars ++ e₂.vars
  | .strConcat e₁ e₂ => e₁.vars ++ e₂.vars

/-- List, string, or atom variable occurrences in a GP 2 expression (with multiplicity). -/
@[expose] def GP2Expr.nonIntVars (e : GP2Expr) : List GP2Var :=
  e.vars.filter fun x ↦ x.kind.isNonInt

/-- Whether an expression contains any list, string, or atom variable (`main.tex:276`). -/
@[expose] def GP2Expr.hasNonIntVar (e : GP2Expr) : Bool :=
  e.vars.any fun x ↦ x.kind.isNonInt

/-- AST node count of a GP 2 expression. -/
@[expose] def GP2Expr.size : GP2Expr → ℕ
  | .empty => 1
  | .constInt _ => 1
  | .constStr _ => 1
  | .var _ => 1
  | .neg e => e.size + 1
  | .add e₁ e₂ => e₁.size + e₂.size + 1
  | .sub e₁ e₂ => e₁.size + e₂.size + 1
  | .mul e₁ e₂ => e₁.size + e₂.size + 1
  | .listCons e₁ e₂ => e₁.size + e₂.size + 1
  | .strConcat e₁ e₂ => e₁.size + e₂.size + 1

/-- Syntactic upper bound on `labelCost` for any expression without list, string, or atom
variables. -/
@[expose] def GP2Expr.maxCost : GP2Expr → ℕ
  | .empty => 0
  | .constInt _ => 1
  | .constStr s => s.length + 1
  | .var _ => 2
  | .neg e => e.maxCost + 1
  | .add e₁ e₂ => e₁.maxCost + e₂.maxCost + 1
  | .sub e₁ e₂ => e₁.maxCost + e₂.maxCost + 1
  | .mul e₁ e₂ => e₁.maxCost + e₂.maxCost + 1
  | .listCons e₁ e₂ => e₁.maxCost + e₂.maxCost
  | .strConcat e₁ e₂ => e₁.maxCost + e₂.maxCost

/-- A valuation assigning constant GP 2 labels to typed variables. -/
abbrev GP2Valuation : Type := GP2Var → GP2Label

/-- Typing discipline for GP 2 variable valuations (`main.tex:261`). -/
def GP2Valuation.WellTyped (α : GP2Valuation) : Prop :=
  ∀ x : GP2Var,
    match x.kind with
    | .intVar => ∃ z : ℤ, α x = [.int z]
    | .charVar => ∃ s : String, s.length = 1 ∧ α x = [.str s]
    | .stringVar => ∃ s : String, α x = [.str s]
    | .atomVar => ∃ a : GP2Atom, α x = [a]
    | .listVar => True

/-- Characterization of a well-typed GP 2 valuation. -/
theorem GP2Valuation.wellTyped_iff (α : GP2Valuation) :
    α.WellTyped ↔
      ∀ x : GP2Var,
        match x.kind with
        | .intVar => ∃ z : ℤ, α x = [.int z]
        | .charVar => ∃ s : String, s.length = 1 ∧ α x = [.str s]
        | .stringVar => ∃ s : String, α x = [.str s]
        | .atomVar => ∃ a : GP2Atom, α x = [a]
        | .listVar => True := Iff.rfl

/-- Evaluate a GP 2 label expression under valuation `α`. -/
@[expose] def evalExpr (α : GP2Valuation) : GP2Expr → Option GP2Label
  | .empty => some []
  | .constInt z => some [.int z]
  | .constStr s => some [.str s]
  | .var x => some (α x)
  | .neg e =>
      match evalExpr α e with
      | some [.int z] => some [.int (-z)]
      | _ => none
  | .add e₁ e₂ =>
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => some [.int (z₁ + z₂)]
      | _, _ => none
  | .sub e₁ e₂ =>
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => some [.int (z₁ - z₂)]
      | _, _ => none
  | .mul e₁ e₂ =>
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => some [.int (z₁ * z₂)]
      | _, _ => none
  | .listCons e₁ e₂ =>
      match evalExpr α e₁, evalExpr α e₂ with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
  | .strConcat e₁ e₂ =>
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.str s₁], some [.str s₂] => some [.str (s₁ ++ s₂)]
      | _, _ => none

lemma labelCost_append (l₁ l₂ : GP2Label) :
    labelCost (l₁ ++ l₂) = labelCost l₁ + labelCost l₂ := by
  induction l₁ with
  | nil => simp [labelCost]
  | cons a t ih => simp [labelCost, ih, Nat.add_assoc]

/-- Any expression containing no list, string, or atom variable evaluates under any well-typed
valuation to a label whose comparison cost is bounded solely by `e.maxCost`. -/
theorem labelCost_le_exprMaxCost {α : GP2Valuation} (hα : α.WellTyped)
    {e : GP2Expr} (hno : e.hasNonIntVar = false) {l : GP2Label}
    (heval : evalExpr α e = some l) :
    labelCost l ≤ e.maxCost := by
  induction e generalizing l with
  | empty =>
      simp only [evalExpr, Option.some.injEq] at heval
      subst heval
      simp [labelCost, GP2Expr.maxCost]
  | constInt z =>
      simp only [evalExpr, Option.some.injEq] at heval
      subst heval
      simp [labelCost, atomCost, GP2Expr.maxCost]
  | constStr s =>
      simp only [evalExpr, Option.some.injEq] at heval
      subst heval
      simp [labelCost, atomCost, GP2Expr.maxCost]
  | var x =>
      simp only [evalExpr, Option.some.injEq] at heval
      subst heval
      simp only [GP2Expr.hasNonIntVar, GP2Expr.vars, List.any_cons, List.any_nil,
        Bool.or_false] at hno
      have hx := hα x
      cases hk : x.kind <;> simp only [hk, GP2VarKind.isNonInt] at hno hx
      · rcases hx with ⟨z, hz⟩
        simp [hz, labelCost, atomCost, GP2Expr.maxCost]
      · rcases hx with ⟨s, hs, hxs⟩
        simp [hxs, hs, labelCost, atomCost, GP2Expr.maxCost]
      · simp at hno
      · simp at hno
      · simp at hno
  | neg e _ =>
      simp only [evalExpr] at heval
      split at heval <;> simp only [Option.some.injEq, reduceCtorEq] at heval
      subst heval
      simp [labelCost, atomCost, GP2Expr.maxCost]
  | add e₁ e₂ _ _ =>
      simp only [evalExpr] at heval
      split at heval <;> simp only [Option.some.injEq, reduceCtorEq] at heval
      subst heval
      simp [labelCost, atomCost, GP2Expr.maxCost]
  | sub e₁ e₂ _ _ =>
      simp only [evalExpr] at heval
      split at heval <;> simp only [Option.some.injEq, reduceCtorEq] at heval
      subst heval
      simp [labelCost, atomCost, GP2Expr.maxCost]
  | mul e₁ e₂ _ _ =>
      simp only [evalExpr] at heval
      split at heval <;> simp only [Option.some.injEq, reduceCtorEq] at heval
      subst heval
      simp [labelCost, atomCost, GP2Expr.maxCost]
  | listCons e₁ e₂ ih₁ ih₂ =>
      simp only [GP2Expr.hasNonIntVar, GP2Expr.vars, List.any_append, Bool.or_eq_false_iff] at hno
      simp only [evalExpr] at heval
      split at heval
      · rename_i l₁ l₂ h₁ h₂
        simp only [Option.some.injEq] at heval
        subst heval
        rw [labelCost_append]
        exact Nat.add_le_add (ih₁ hno.1 h₁) (ih₂ hno.2 h₂)
      · simp at heval
  | strConcat e₁ e₂ ih₁ ih₂ =>
      simp only [GP2Expr.hasNonIntVar, GP2Expr.vars, List.any_append, Bool.or_eq_false_iff] at hno
      simp only [evalExpr] at heval
      split at heval
      · rename_i s₁ s₂ h₁ h₂
        simp only [Option.some.injEq] at heval
        subst heval
        have hb₁ := ih₁ hno.1 h₁
        have hb₂ := ih₂ hno.2 h₂
        simp only [labelCost, atomCost, Nat.add_zero] at hb₁ hb₂ ⊢
        simp only [String.length_append, GP2Expr.maxCost]
        omega
      · simp at heval

@[simp] lemma atomCost_int (z : ℤ) : atomCost (.int z) = 1 := rfl
@[simp] lemma atomCost_str (s : String) : atomCost (.str s) = s.length + 1 := rfl
@[simp] lemma labelCost_nil : labelCost [] = 0 := rfl
@[simp] lemma labelCost_cons (a : GP2Atom) (l : GP2Label) :
    labelCost (a :: l) = atomCost a + labelCost l := rfl
@[simp] lemma atomEqSteps_int_int (z₁ z₂ : ℤ) : atomEqSteps (.int z₁) (.int z₂) = 1 := rfl
@[simp] lemma atomEqSteps_str_str (s₁ s₂ : String) :
    atomEqSteps (.str s₁) (.str s₂) = min s₁.length s₂.length + 1 := rfl
@[simp] lemma atomEqSteps_int_str (z : ℤ) (s : String) : atomEqSteps (.int z) (.str s) = 1 := rfl
@[simp] lemma atomEqSteps_str_int (s : String) (z : ℤ) : atomEqSteps (.str s) (.int z) = 1 := rfl

@[simp] lemma GP2VarKind.isNonInt_intVar : GP2VarKind.intVar.isNonInt = false := rfl
@[simp] lemma GP2VarKind.isNonInt_charVar : GP2VarKind.charVar.isNonInt = false := rfl
@[simp] lemma GP2VarKind.isNonInt_stringVar : GP2VarKind.stringVar.isNonInt = true := rfl
@[simp] lemma GP2VarKind.isNonInt_atomVar : GP2VarKind.atomVar.isNonInt = true := rfl
@[simp] lemma GP2VarKind.isNonInt_listVar : GP2VarKind.listVar.isNonInt = true := rfl

@[simp] lemma GP2Expr.vars_empty : GP2Expr.empty.vars = [] := rfl
@[simp] lemma GP2Expr.vars_constInt (z : ℤ) : (GP2Expr.constInt z).vars = [] := rfl
@[simp] lemma GP2Expr.vars_constStr (s : String) : (GP2Expr.constStr s).vars = [] := rfl
@[simp] lemma GP2Expr.vars_var (x : GP2Var) : (GP2Expr.var x).vars = [x] := rfl
@[simp] lemma GP2Expr.vars_neg (e : GP2Expr) : (GP2Expr.neg e).vars = e.vars := rfl
@[simp] lemma GP2Expr.vars_add (e₁ e₂ : GP2Expr) :
    (GP2Expr.add e₁ e₂).vars = e₁.vars ++ e₂.vars := rfl
@[simp] lemma GP2Expr.vars_sub (e₁ e₂ : GP2Expr) :
    (GP2Expr.sub e₁ e₂).vars = e₁.vars ++ e₂.vars := rfl
@[simp] lemma GP2Expr.vars_mul (e₁ e₂ : GP2Expr) :
    (GP2Expr.mul e₁ e₂).vars = e₁.vars ++ e₂.vars := rfl
@[simp] lemma GP2Expr.vars_listCons (e₁ e₂ : GP2Expr) :
    (GP2Expr.listCons e₁ e₂).vars = e₁.vars ++ e₂.vars := rfl
@[simp] lemma GP2Expr.vars_strConcat (e₁ e₂ : GP2Expr) :
    (GP2Expr.strConcat e₁ e₂).vars = e₁.vars ++ e₂.vars := rfl

@[simp] lemma GP2Expr.nonIntVars_empty : GP2Expr.empty.nonIntVars = [] := rfl
@[simp] lemma GP2Expr.nonIntVars_constInt (z : ℤ) : (GP2Expr.constInt z).nonIntVars = [] := rfl
@[simp] lemma GP2Expr.nonIntVars_constStr (s : String) :
    (GP2Expr.constStr s).nonIntVars = [] := rfl
@[simp] lemma GP2Expr.nonIntVars_var (x : GP2Var) :
    (GP2Expr.var x).nonIntVars = if x.kind.isNonInt then [x] else [] := by
  simp [GP2Expr.nonIntVars, List.filter_cons]
@[simp] lemma GP2Expr.nonIntVars_listCons (e₁ e₂ : GP2Expr) :
    (GP2Expr.listCons e₁ e₂).nonIntVars = e₁.nonIntVars ++ e₂.nonIntVars := by
  simp [GP2Expr.nonIntVars, List.filter_append]

@[simp] lemma evalExpr_empty (α : GP2Valuation) : evalExpr α .empty = some [] := rfl
@[simp] lemma evalExpr_constInt (α : GP2Valuation) (z : ℤ) :
    evalExpr α (.constInt z) = some [.int z] := rfl
@[simp] lemma evalExpr_constStr (α : GP2Valuation) (s : String) :
    evalExpr α (.constStr s) = some [.str s] := rfl
@[simp] lemma evalExpr_var (α : GP2Valuation) (x : GP2Var) :
    evalExpr α (.var x) = some (α x) := rfl
@[simp] lemma evalExpr_neg (α : GP2Valuation) (e : GP2Expr) :
    evalExpr α (.neg e) =
      match evalExpr α e with | some [.int z] => some [.int (-z)] | _ => none := rfl
@[simp] lemma evalExpr_add (α : GP2Valuation) (e₁ e₂ : GP2Expr) :
    evalExpr α (.add e₁ e₂) =
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => some [.int (z₁ + z₂)]
      | _, _ => none := rfl
@[simp] lemma evalExpr_sub (α : GP2Valuation) (e₁ e₂ : GP2Expr) :
    evalExpr α (.sub e₁ e₂) =
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => some [.int (z₁ - z₂)]
      | _, _ => none := rfl
@[simp] lemma evalExpr_mul (α : GP2Valuation) (e₁ e₂ : GP2Expr) :
    evalExpr α (.mul e₁ e₂) =
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => some [.int (z₁ * z₂)]
      | _, _ => none := rfl
@[simp] lemma evalExpr_listCons (α : GP2Valuation) (e₁ e₂ : GP2Expr) :
    evalExpr α (.listCons e₁ e₂) =
      match evalExpr α e₁, evalExpr α e₂ with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none := rfl
@[simp] lemma evalExpr_strConcat (α : GP2Valuation) (e₁ e₂ : GP2Expr) :
    evalExpr α (.strConcat e₁ e₂) =
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.str s₁], some [.str s₂] => some [.str (s₁ ++ s₂)]
      | _, _ => none := rfl

/-- GP 2 application condition AST parameterized by rule LHS node identifiers (`main.tex:276`). -/
inductive GP2Cond (Vₗ : Type*) : Type _
  | tt
  | ff
  | edge (u v : Vₗ)
  | eq (e₁ e₂ : GP2Expr)
  | neq (e₁ e₂ : GP2Expr)
  | lt (e₁ e₂ : GP2Expr)
  | le (e₁ e₂ : GP2Expr)
  | not (c : GP2Cond Vₗ)
  | and (c₁ c₂ : GP2Cond Vₗ)
  | or (c₁ c₂ : GP2Cond Vₗ)
  deriving DecidableEq

/-- Condition (3) of a fast GP 2 rule (`main.tex:276`): contains neither an `edge` predicate nor
an equality/inequality test `e₁ = e₂` / `e₁ != e₂` where both `e₁` and `e₂` contain a list,
string, or atom variable. -/
@[expose] def GP2Cond.isFastCond {Vₗ : Type*} : GP2Cond Vₗ → Bool
  | .tt => true
  | .ff => true
  | .edge _ _ => false
  | .eq e₁ e₂ => !(e₁.hasNonIntVar && e₂.hasNonIntVar)
  | .neq e₁ e₂ => !(e₁.hasNonIntVar && e₂.hasNonIntVar)
  | .lt _ _ => true
  | .le _ _ => true
  | .not c => c.isFastCond
  | .and c₁ c₂ => c₁.isFastCond && c₂.isFastCond
  | .or c₁ c₂ => c₁.isFastCond && c₂.isFastCond

/-- Syntactic upper bound on the elementary comparison/evaluation steps needed to evaluate a
fast GP 2 application condition. -/
@[expose] def GP2Cond.evalStepBound {Vₗ : Type*} : GP2Cond Vₗ → ℕ
  | .tt => 1
  | .ff => 1
  | .edge _ _ => 1
  | .eq e₁ e₂ => e₁.size + e₂.size + max e₁.maxCost e₂.maxCost + 2
  | .neq e₁ e₂ => e₁.size + e₂.size + max e₁.maxCost e₂.maxCost + 2
  | .lt e₁ e₂ => e₁.size + e₂.size + 2
  | .le e₁ e₂ => e₁.size + e₂.size + 2
  | .not c => c.evalStepBound + 1
  | .and c₁ c₂ => c₁.evalStepBound + c₂.evalStepBound + 1
  | .or c₁ c₂ => c₁.evalStepBound + c₂.evalStepBound + 1

/-! ### GP 2 Host Graphs, Rule Graphs, and Conditional Rules (§1.2–§1.4) -/

/-- A GP 2 host graph: a directed multigraph (allowing parallel edges and loops) with constant
list labels on nodes and edges and a distinguished set of root nodes (`main.tex:261, 274`). -/
@[ext] structure GP2HostGraph (V E : Type*) where
  /-- Underlying directed multigraph (`src, tgt : E → V`). -/
  graph : Multigraph V E
  /-- Constant label list on each node. -/
  nodeLabel : V → GP2Label
  /-- Constant label list on each edge. -/
  edgeLabel : E → GP2Label
  /-- Whether each node is a root node. -/
  isRoot : V → Bool

/-- Outgoing edge finset of a host node. -/
def GP2HostGraph.outEdges {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.graph.src e = v

/-- Incoming edge finset of a host node. -/
def GP2HostGraph.inEdges {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.graph.tgt e = v

/-- Out-degree of a host node. -/
def GP2HostGraph.outDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) : ℕ :=
  (G.outEdges v).card

/-- In-degree of a host node. -/
def GP2HostGraph.inDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) : ℕ :=
  (G.inEdges v).card

/-- Total degree (`outDegree + inDegree`) of a host node. -/
def GP2HostGraph.degree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) : ℕ :=
  G.outDegree v + G.inDegree v

/-- Finset of root nodes in a host graph. -/
def GP2HostGraph.rootSet {V E : Type*} [Fintype V] (G : GP2HostGraph V E) : Finset V :=
  Finset.univ.filter fun v ↦ G.isRoot v = true

/-- Number of root nodes in a host graph. -/
def GP2HostGraph.numRoots {V E : Type*} [Fintype V] (G : GP2HostGraph V E) : ℕ :=
  G.rootSet.card

/-- Upper bound `d` on the maximal node degree of a host graph (`main.tex:279`). -/
def GP2HostGraph.HasBoundedDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (d : ℕ) : Prop :=
  ∀ v : V, G.degree v ≤ d

/-- Upper bound `d` on the maximal out-degree of a host graph (`main.tex:410`). -/
def GP2HostGraph.HasBoundedOutDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (d : ℕ) : Prop :=
  ∀ v : V, G.outDegree v ≤ d

/-- Upper bound `d` on the maximal in-degree of a host graph (`main.tex:410`). -/
def GP2HostGraph.HasBoundedInDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (d : ℕ) : Prop :=
  ∀ v : V, G.inDegree v ≤ d

/-- Upper bound `r` on the number of roots in a host graph (`main.tex:279`). -/
def GP2HostGraph.HasBoundedRoots {V E : Type*} [Fintype V]
    (G : GP2HostGraph V E) (r : ℕ) : Prop :=
  G.numRoots ≤ r

/-- Characterization of `HasBoundedDegree`. -/
theorem GP2HostGraph.hasBoundedDegree_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (d : ℕ) :
    G.HasBoundedDegree d ↔ ∀ v : V, G.degree v ≤ d := Iff.rfl

/-- Characterization of `HasBoundedOutDegree`. -/
theorem GP2HostGraph.hasBoundedOutDegree_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (d : ℕ) :
    G.HasBoundedOutDegree d ↔ ∀ v : V, G.outDegree v ≤ d := Iff.rfl

/-- Characterization of `HasBoundedInDegree`. -/
theorem GP2HostGraph.hasBoundedInDegree_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (d : ℕ) :
    G.HasBoundedInDegree d ↔ ∀ v : V, G.inDegree v ≤ d := Iff.rfl

/-- Characterization of `HasBoundedRoots`. -/
theorem GP2HostGraph.hasBoundedRoots_iff {V E : Type*} [Fintype V]
    (G : GP2HostGraph V E) (r : ℕ) :
    G.HasBoundedRoots r ↔ G.numRoots ≤ r := Iff.rfl

lemma GP2HostGraph.mem_outEdges {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) (e : E) :
    e ∈ G.outEdges v ↔ G.graph.src e = v := by
  simp [GP2HostGraph.outEdges]

lemma GP2HostGraph.mem_inEdges {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) (e : E) :
    e ∈ G.inEdges v ↔ G.graph.tgt e = v := by
  simp [GP2HostGraph.inEdges]

lemma GP2HostGraph.mem_rootSet {V E : Type*} [Fintype V]
    (G : GP2HostGraph V E) (v : V) :
    v ∈ G.rootSet ↔ G.isRoot v = true := by
  simp [GP2HostGraph.rootSet]

lemma GP2HostGraph.outDegree_le_degree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) :
    G.outDegree v ≤ G.degree v :=
  Nat.le_add_right _ _

lemma GP2HostGraph.inDegree_le_degree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) :
    G.inDegree v ≤ G.degree v :=
  Nat.le_add_left _ _

lemma GP2HostGraph.degree_eq_outDegree_add_inDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) :
    G.degree v = G.outDegree v + G.inDegree v := by
  rfl

lemma GP2HostGraph.outDegree_le_card_edges {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) :
    G.outDegree v ≤ Fintype.card E :=
  Finset.card_le_univ _

lemma GP2HostGraph.inDegree_le_card_edges {V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (v : V) :
    G.inDegree v ≤ Fintype.card E :=
  Finset.card_le_univ _

/-- A GP 2 rule-side graph labelled with expressions and root flags (`main.tex:261, 276`). -/
@[ext] structure GP2RuleGraph (V E : Type*) where
  /-- Underlying directed multigraph. -/
  graph : Multigraph V E
  /-- Label expression on each rule node. -/
  nodeExpr : V → GP2Expr
  /-- Label expression on each rule edge. -/
  edgeExpr : E → GP2Expr
  /-- Whether each rule node is a root node. -/
  isRoot : V → Bool

/-- Outgoing edge finset of a rule-graph node. -/
def GP2RuleGraph.outEdges {V E : Type*} [Fintype E] [DecidableEq V]
    (L : GP2RuleGraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ L.graph.src e = v

/-- Incoming edge finset of a rule-graph node. -/
def GP2RuleGraph.inEdges {V E : Type*} [Fintype E] [DecidableEq V]
    (L : GP2RuleGraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ L.graph.tgt e = v

/-- Out-degree of a rule-graph node. -/
def GP2RuleGraph.outDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (L : GP2RuleGraph V E) (v : V) : ℕ :=
  (L.outEdges v).card

/-- In-degree of a rule-graph node. -/
def GP2RuleGraph.inDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (L : GP2RuleGraph V E) (v : V) : ℕ :=
  (L.inEdges v).card

/-- Condition (1) of a fast GP 2 rule (`main.tex:276`): every node in `L` is undirectedly
reachable from some root node of `L`. -/
def GP2RuleGraph.AllNodesReachableFromRoot {V E : Type*} (L : GP2RuleGraph V E) : Prop :=
  ∀ v : V, ∃ r : V, L.isRoot r = true ∧ L.graph.toSimpleGraph.Reachable r v

/-- One-step forward directed adjacency in a rule graph. -/
def GP2RuleGraph.ForwardAdj {V E : Type*} (L : GP2RuleGraph V E) (u v : V) : Prop :=
  ∃ e : E, L.graph.src e = u ∧ L.graph.tgt e = v

/-- One-step backward directed adjacency in a rule graph. -/
def GP2RuleGraph.BackwardAdj {V E : Type*} (L : GP2RuleGraph V E) (u v : V) : Prop :=
  ∃ e : E, L.graph.tgt e = u ∧ L.graph.src e = v

/-- Directed forward reachability of all nodes from roots (used in §2.3 for bounded out-degree
matching via separate outgoing edge lists, `main.tex:410`). -/
def GP2RuleGraph.AllNodesForwardReachableFromRoot {V E : Type*}
    (L : GP2RuleGraph V E) : Prop :=
  ∀ v : V, ∃ r : V, L.isRoot r = true ∧ Relation.ReflTransGen L.ForwardAdj r v

/-- Directed backward reachability of all nodes from roots (used in §2.3 for bounded in-degree
matching via separate incoming edge lists, `main.tex:410`). -/
def GP2RuleGraph.AllNodesBackwardReachableFromRoot {V E : Type*}
    (L : GP2RuleGraph V E) : Prop :=
  ∀ v : V, ∃ r : V, L.isRoot r = true ∧ Relation.ReflTransGen L.BackwardAdj r v

/-- Condition (2) on a rule-side graph (`main.tex:276`): no list, string, or atom variable
occurs more than once across all node and edge expressions of `G`. -/
def GP2RuleGraph.NoRepeatedNonIntVars {V E : Type*} (G : GP2RuleGraph V E) : Prop :=
  (∀ v : V, (G.nodeExpr v).nonIntVars.Nodup) ∧
  (∀ e : E, (G.edgeExpr e).nonIntVars.Nodup) ∧
  (∀ v₁ v₂ : V, v₁ ≠ v₂ →
    ∀ x, x ∈ (G.nodeExpr v₁).nonIntVars → x ∉ (G.nodeExpr v₂).nonIntVars) ∧
  (∀ e₁ e₂ : E, e₁ ≠ e₂ →
    ∀ x, x ∈ (G.edgeExpr e₁).nonIntVars → x ∉ (G.edgeExpr e₂).nonIntVars) ∧
  (∀ v : V, ∀ e : E,
    ∀ x, x ∈ (G.nodeExpr v).nonIntVars → x ∉ (G.edgeExpr e).nonIntVars)

/-- A conditional GP 2 rule `(L ⇒ R, c)` with interface-node indicator (`main.tex:263, 276`). -/
@[ext] structure GP2Rule (Vₗ Eₗ Vᵣ Eᵣ : Type*) where
  /-- Left-hand side rule graph `L`. -/
  lhs : GP2RuleGraph Vₗ Eₗ
  /-- Right-hand side rule graph `R`. -/
  rhs : GP2RuleGraph Vᵣ Eᵣ
  /-- True for numbered interface nodes kept by the rule; false for deleted LHS nodes. -/
  interfaceNodes : Vₗ → Bool
  /-- Application condition `c`. -/
  cond : GP2Cond Vₗ

/-- Exact 3-part definition of a fast conditional GP 2 rule (`main.tex:276`):
(1) every LHS node is undirectedly reachable from a root,
(2) neither `L` nor `R` contains repeated list, string, or atom variables, and
(3) `cond` contains neither `edge` nor an equality/inequality test where both sides contain
a list, string, or atom variable. -/
def GP2Rule.IsFast {Vₗ Eₗ Vᵣ Eᵣ : Type*} (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) : Prop :=
  R.lhs.AllNodesReachableFromRoot ∧
  R.lhs.NoRepeatedNonIntVars ∧
  R.rhs.NoRepeatedNonIntVars ∧
  R.cond.isFastCond = true

/-- Characterization of `AllNodesReachableFromRoot`. -/
theorem GP2RuleGraph.allNodesReachableFromRoot_iff {V E : Type*} (L : GP2RuleGraph V E) :
    L.AllNodesReachableFromRoot ↔
      ∀ v : V, ∃ r : V, L.isRoot r = true ∧ L.graph.toSimpleGraph.Reachable r v := Iff.rfl

/-- Characterization of `ForwardAdj`. -/
theorem GP2RuleGraph.forwardAdj_iff {V E : Type*} (L : GP2RuleGraph V E) (u v : V) :
    L.ForwardAdj u v ↔ ∃ e : E, L.graph.src e = u ∧ L.graph.tgt e = v := Iff.rfl

/-- Characterization of `BackwardAdj`. -/
theorem GP2RuleGraph.backwardAdj_iff {V E : Type*} (L : GP2RuleGraph V E) (u v : V) :
    L.BackwardAdj u v ↔ ∃ e : E, L.graph.tgt e = u ∧ L.graph.src e = v := Iff.rfl

/-- Characterization of `AllNodesForwardReachableFromRoot`. -/
theorem GP2RuleGraph.allNodesForwardReachableFromRoot_iff {V E : Type*} (L : GP2RuleGraph V E) :
    L.AllNodesForwardReachableFromRoot ↔
      ∀ v : V, ∃ r : V, L.isRoot r = true ∧ Relation.ReflTransGen L.ForwardAdj r v := Iff.rfl

/-- Characterization of `AllNodesBackwardReachableFromRoot`. -/
theorem GP2RuleGraph.allNodesBackwardReachableFromRoot_iff {V E : Type*} (L : GP2RuleGraph V E) :
    L.AllNodesBackwardReachableFromRoot ↔
      ∀ v : V, ∃ r : V, L.isRoot r = true ∧ Relation.ReflTransGen L.BackwardAdj r v := Iff.rfl

/-- Characterization of `NoRepeatedNonIntVars`. -/
theorem GP2RuleGraph.noRepeatedNonIntVars_iff {V E : Type*} (G : GP2RuleGraph V E) :
    G.NoRepeatedNonIntVars ↔
      (∀ v : V, (G.nodeExpr v).nonIntVars.Nodup) ∧
      (∀ e : E, (G.edgeExpr e).nonIntVars.Nodup) ∧
      (∀ v₁ v₂ : V, v₁ ≠ v₂ →
        ∀ x, x ∈ (G.nodeExpr v₁).nonIntVars → x ∉ (G.nodeExpr v₂).nonIntVars) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ →
        ∀ x, x ∈ (G.edgeExpr e₁).nonIntVars → x ∉ (G.edgeExpr e₂).nonIntVars) ∧
      (∀ v : V, ∀ e : E,
        ∀ x, x ∈ (G.nodeExpr v).nonIntVars → x ∉ (G.edgeExpr e).nonIntVars) := Iff.rfl

/-- Characterization of `GP2Rule.IsFast`. -/
theorem GP2Rule.isFast_iff {Vₗ Eₗ Vᵣ Eᵣ : Type*} (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) :
    R.IsFast ↔
      R.lhs.AllNodesReachableFromRoot ∧
      R.lhs.NoRepeatedNonIntVars ∧
      R.rhs.NoRepeatedNonIntVars ∧
      R.cond.isFastCond = true := Iff.rfl

/-! ### Condition Evaluation, Pre-Matches, Dangling Condition, and Representation -/

/-- Evaluate a GP 2 application condition at a candidate match `(gV, α)` (`main.tex:263`). -/
@[expose] def evalCond {Vₗ V E : Type*} [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) (gV : Vₗ → V) (α : GP2Valuation) : GP2Cond Vₗ → Bool
  | .tt => true
  | .ff => false
  | .edge u v => decide (∃ e : E, G.graph.src e = gV u ∧ G.graph.tgt e = gV v)
  | .eq e₁ e₂ =>
      match evalExpr α e₁, evalExpr α e₂ with
      | some l₁, some l₂ => decide (l₁ = l₂)
      | _, _ => false
  | .neq e₁ e₂ =>
      match evalExpr α e₁, evalExpr α e₂ with
      | some l₁, some l₂ => decide (l₁ ≠ l₂)
      | _, _ => false
  | .lt e₁ e₂ =>
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => decide (z₁ < z₂)
      | _, _ => false
  | .le e₁ e₂ =>
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => decide (z₁ ≤ z₂)
      | _, _ => false
  | .not c => !(evalCond G gV α c)
  | .and c₁ c₂ => evalCond G gV α c₁ && evalCond G gV α c₂
  | .or c₁ c₂ => evalCond G gV α c₁ || evalCond G gV α c₂

section EvalCondSimp
variable {Vₗ V E : Type*} [Fintype E] [DecidableEq V]
  (G : GP2HostGraph V E) (gV : Vₗ → V) (α : GP2Valuation)

@[simp] lemma evalCond_tt : evalCond G gV α .tt = true := rfl
@[simp] lemma evalCond_ff : evalCond G gV α .ff = false := rfl
@[simp] lemma evalCond_edge (u v : Vₗ) :
    evalCond G gV α (.edge u v) =
      decide (∃ e : E, G.graph.src e = gV u ∧ G.graph.tgt e = gV v) := rfl
@[simp] lemma evalCond_eq (e₁ e₂ : GP2Expr) :
    evalCond G gV α (.eq e₁ e₂) =
      match evalExpr α e₁, evalExpr α e₂ with
      | some l₁, some l₂ => decide (l₁ = l₂)
      | _, _ => false := rfl
@[simp] lemma evalCond_neq (e₁ e₂ : GP2Expr) :
    evalCond G gV α (.neq e₁ e₂) =
      match evalExpr α e₁, evalExpr α e₂ with
      | some l₁, some l₂ => decide (l₁ ≠ l₂)
      | _, _ => false := rfl
@[simp] lemma evalCond_lt (e₁ e₂ : GP2Expr) :
    evalCond G gV α (.lt e₁ e₂) =
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => decide (z₁ < z₂)
      | _, _ => false := rfl
@[simp] lemma evalCond_le (e₁ e₂ : GP2Expr) :
    evalCond G gV α (.le e₁ e₂) =
      match evalExpr α e₁, evalExpr α e₂ with
      | some [.int z₁], some [.int z₂] => decide (z₁ ≤ z₂)
      | _, _ => false := rfl
@[simp] lemma evalCond_not (c : GP2Cond Vₗ) :
    evalCond G gV α (.not c) = !(evalCond G gV α c) := rfl
@[simp] lemma evalCond_and (c₁ c₂ : GP2Cond Vₗ) :
    evalCond G gV α (.and c₁ c₂) = (evalCond G gV α c₁ && evalCond G gV α c₂) := rfl
@[simp] lemma evalCond_or (c₁ c₂ : GP2Cond Vₗ) :
    evalCond G gV α (.or c₁ c₂) = (evalCond G gV α c₁ || evalCond G gV α c₂) := rfl

end EvalCondSimp

/-- Elementary step cost of evaluating a fast condition `c` under valuation `α` (not involving
`edge` queries). -/
@[expose] def evalFastCondSteps {Vₗ : Type*} (α : GP2Valuation) : GP2Cond Vₗ → ℕ
  | .tt => 1
  | .ff => 1
  | .edge _ _ => 1
  | .eq e₁ e₂ =>
      e₁.size + e₂.size +
        match evalExpr α e₁, evalExpr α e₂ with
        | some l₁, some l₂ => labelEqSteps l₁ l₂ + 1
        | _, _ => 1
  | .neq e₁ e₂ =>
      e₁.size + e₂.size +
        match evalExpr α e₁, evalExpr α e₂ with
        | some l₁, some l₂ => labelEqSteps l₁ l₂ + 1
        | _, _ => 1
  | .lt e₁ e₂ => e₁.size + e₂.size + 2
  | .le e₁ e₂ => e₁.size + e₂.size + 2
  | .not c => evalFastCondSteps α c + 1
  | .and c₁ c₂ => evalFastCondSteps α c₁ + evalFastCondSteps α c₂ + 1
  | .or c₁ c₂ => evalFastCondSteps α c₁ + evalFastCondSteps α c₂ + 1

/-- Under condition (3) of a fast rule, evaluating `c` under any well-typed valuation takes at
most `c.evalStepBound` elementary steps, independent of host-graph label lengths. -/
theorem evalFastCondSteps_le_bound {Vₗ : Type*} {α : GP2Valuation} (hα : α.WellTyped)
    {c : GP2Cond Vₗ} (hfast : c.isFastCond = true) :
    evalFastCondSteps α c ≤ c.evalStepBound := by
  induction c with
  | tt => simp [evalFastCondSteps, GP2Cond.evalStepBound]
  | ff => simp [evalFastCondSteps, GP2Cond.evalStepBound]
  | edge _ _ => simp [GP2Cond.isFastCond] at hfast
  | eq e₁ e₂ =>
      simp only [GP2Cond.isFastCond, Bool.not_eq_true', Bool.and_eq_false_iff] at hfast
      simp only [evalFastCondSteps, GP2Cond.evalStepBound]
      cases h₁ : evalExpr α e₁ <;> cases h₂ : evalExpr α e₂ <;> simp only []
      · omega
      · omega
      · omega
      · rename_i l₁ l₂
        rcases hfast with hf₁ | hf₂
        · have hc := labelCost_le_exprMaxCost hα hf₁ h₁
          have hs := labelEqSteps_le_left l₁ l₂
          have hm : e₁.maxCost ≤ max e₁.maxCost e₂.maxCost := le_max_left _ _
          omega
        · have hc := labelCost_le_exprMaxCost hα hf₂ h₂
          have hs := labelEqSteps_le_right l₁ l₂
          have hm : e₂.maxCost ≤ max e₁.maxCost e₂.maxCost := le_max_right _ _
          omega
  | neq e₁ e₂ =>
      simp only [GP2Cond.isFastCond, Bool.not_eq_true', Bool.and_eq_false_iff] at hfast
      simp only [evalFastCondSteps, GP2Cond.evalStepBound]
      cases h₁ : evalExpr α e₁ <;> cases h₂ : evalExpr α e₂ <;> simp only []
      · omega
      · omega
      · omega
      · rename_i l₁ l₂
        rcases hfast with hf₁ | hf₂
        · have hc := labelCost_le_exprMaxCost hα hf₁ h₁
          have hs := labelEqSteps_le_left l₁ l₂
          have hm : e₁.maxCost ≤ max e₁.maxCost e₂.maxCost := le_max_left _ _
          omega
        · have hc := labelCost_le_exprMaxCost hα hf₂ h₂
          have hs := labelEqSteps_le_right l₁ l₂
          have hm : e₂.maxCost ≤ max e₁.maxCost e₂.maxCost := le_max_right _ _
          omega
  | lt e₁ e₂ => simp [evalFastCondSteps, GP2Cond.evalStepBound]
  | le e₁ e₂ => simp [evalFastCondSteps, GP2Cond.evalStepBound]
  | not c ih =>
      simp only [GP2Cond.isFastCond] at hfast
      have h := ih hfast
      simp only [evalFastCondSteps, GP2Cond.evalStepBound]
      omega
  | and c₁ c₂ ih₁ ih₂ =>
      simp only [GP2Cond.isFastCond, Bool.and_eq_true] at hfast
      have h₁ := ih₁ hfast.1
      have h₂ := ih₂ hfast.2
      simp only [evalFastCondSteps, GP2Cond.evalStepBound]
      omega
  | or c₁ c₂ ih₁ ih₂ =>
      simp only [GP2Cond.isFastCond, Bool.and_eq_true] at hfast
      have h₁ := ih₁ hfast.1
      have h₂ := ih₂ hfast.2
      simp only [evalFastCondSteps, GP2Cond.evalStepBound]
      omega

/-- An injective rooted structural graph morphism from a rule LHS `L` into a host graph `G`
(`main.tex:263, 274`). -/
@[ext] structure RootedPreMatch {Vₗ Eₗ V E : Type*}
    (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E) where
  /-- Injective map on nodes. -/
  onV : Vₗ → V
  /-- Injective map on edges. -/
  onE : Eₗ → E
  /-- Node map is injective. -/
  injV : Function.Injective onV
  /-- Edge map is injective. -/
  injE : Function.Injective onE
  /-- Preserves edge sources. -/
  map_src : ∀ e : Eₗ, G.graph.src (onE e) = onV (L.graph.src e)
  /-- Preserves edge targets. -/
  map_tgt : ∀ e : Eₗ, G.graph.tgt (onE e) = onV (L.graph.tgt e)
  /-- Preserves root nodes (`main.tex:274`). -/
  map_root : ∀ v : Vₗ, L.isRoot v = true → G.isRoot (onV v) = true

/-- Root-reflecting condition on a pre-match (`main.tex:205, 424-439`): non-roots in `L` can
only match non-roots in `G`. -/
def RootedPreMatch.ReflectsRoots {Vₗ Eₗ V E : Type*}
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    (m : RootedPreMatch L G) : Prop :=
  ∀ v : Vₗ, G.isRoot (m.onV v) = true → L.isRoot v = true

/-- Characterization of `RootedPreMatch.ReflectsRoots`. -/
theorem RootedPreMatch.reflectsRoots_iff {Vₗ Eₗ V E : Type*}
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    (m : RootedPreMatch L G) :
    m.ReflectsRoots ↔ ∀ v : Vₗ, G.isRoot (m.onV v) = true → L.isRoot v = true := Iff.rfl

/-- The DPO dangling condition (`main.tex:263`): deleted LHS nodes (`interfaceNodes v = false`)
must not be incident in `G` with any edge outside the matched subgraph `range m.onE`. -/
def RootedPreMatch.SatisfiesDangling {Vₗ Eₗ Vᵣ Eᵣ V E : Type*}
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) {G : GP2HostGraph V E}
    (m : RootedPreMatch R.lhs G) : Prop :=
  ∀ v : Vₗ, R.interfaceNodes v = false →
    ∀ e : E, (G.graph.src e = m.onV v ∨ G.graph.tgt e = m.onV v) →
      ∃ eₗ : Eₗ, m.onE eₗ = e

/-- Characterization of `RootedPreMatch.SatisfiesDangling`. -/
theorem RootedPreMatch.satisfiesDangling_iff {Vₗ Eₗ Vᵣ Eᵣ V E : Type*}
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) {G : GP2HostGraph V E}
    (m : RootedPreMatch R.lhs G) :
    m.SatisfiesDangling R ↔
      ∀ v : Vₗ, R.interfaceNodes v = false →
        ∀ e : E, (G.graph.src e = m.onV v ∨ G.graph.tgt e = m.onV v) →
          ∃ eₗ : Eₗ, m.onE eₗ = e := Iff.rfl

/-- For any injective rooted pre-match `m`, the image of `R.lhs.outEdges v` under `m.onE` is a
subset of `G.outEdges (m.onV v)`. -/
lemma RootedPreMatch.image_outEdges_subset {Vₗ Eₗ V E : Type*}
    [Fintype Eₗ] [Fintype E] [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    (m : RootedPreMatch L G) (v : Vₗ) :
    (L.outEdges v).image m.onE ⊆ G.outEdges (m.onV v) := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨eₗ, heₗ, rfl⟩
  simp only [GP2RuleGraph.outEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heₗ
  simp only [GP2HostGraph.outEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [m.map_src, heₗ]

/-- For any injective rooted pre-match `m`, the image of `R.lhs.inEdges v` under `m.onE` is a
subset of `G.inEdges (m.onV v)`. -/
lemma RootedPreMatch.image_inEdges_subset {Vₗ Eₗ V E : Type*}
    [Fintype Eₗ] [Fintype E] [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    (m : RootedPreMatch L G) (v : Vₗ) :
    (L.inEdges v).image m.onE ⊆ G.inEdges (m.onV v) := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨eₗ, heₗ, rfl⟩
  simp only [GP2RuleGraph.inEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heₗ
  simp only [GP2HostGraph.inEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [m.map_tgt, heₗ]

/-- Exact characterization of the DPO dangling condition by stored node degrees
(`main.tex:263, 329`): an injective pre-match satisfies the dangling condition if and only if
every deleted LHS node has the same out-degree and in-degree in `G` as in `L`. -/
theorem satisfiesDangling_iff_degree_eq {Vₗ Eₗ Vᵣ Eᵣ V E : Type*}
    [Fintype Eₗ] [Fintype E] [DecidableEq Vₗ] [DecidableEq V]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) {G : GP2HostGraph V E}
    (m : RootedPreMatch R.lhs G) :
    m.SatisfiesDangling R ↔
      ∀ v : Vₗ, R.interfaceNodes v = false →
        G.outDegree (m.onV v) = R.lhs.outDegree v ∧
        G.inDegree (m.onV v) = R.lhs.inDegree v := by
  classical
  constructor
  · intro hdang v hv
    have hout_eq : (R.lhs.outEdges v).image m.onE = G.outEdges (m.onV v) := by
      apply Finset.Subset.antisymm (m.image_outEdges_subset v)
      intro e he
      simp only [GP2HostGraph.outEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases hdang v hv e (Or.inl he) with ⟨eₗ, rfl⟩
      refine Finset.mem_image.mpr ⟨eₗ, ?_, rfl⟩
      simp only [GP2RuleGraph.outEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact m.injV (by rw [← m.map_src, he])
    have hin_eq : (R.lhs.inEdges v).image m.onE = G.inEdges (m.onV v) := by
      apply Finset.Subset.antisymm (m.image_inEdges_subset v)
      intro e he
      simp only [GP2HostGraph.inEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases hdang v hv e (Or.inr he) with ⟨eₗ, rfl⟩
      refine Finset.mem_image.mpr ⟨eₗ, ?_, rfl⟩
      simp only [GP2RuleGraph.inEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact m.injV (by rw [← m.map_tgt, he])
    constructor
    · rw [GP2HostGraph.outDegree, ← hout_eq, Finset.card_image_of_injective _ m.injE,
        GP2RuleGraph.outDegree]
    · rw [GP2HostGraph.inDegree, ← hin_eq, Finset.card_image_of_injective _ m.injE,
        GP2RuleGraph.inDegree]
  · intro hdeg v hv e he
    have ⟨hout_deg, hin_deg⟩ := hdeg v hv
    rcases he with hsrc | htgt
    · have hcard : ((R.lhs.outEdges v).image m.onE).card = (G.outEdges (m.onV v)).card := by
        rw [Finset.card_image_of_injective _ m.injE]
        exact hout_deg.symm
      have heq := Finset.eq_of_subset_of_card_le (m.image_outEdges_subset v) (le_of_eq hcard.symm)
      have hmem : e ∈ (R.lhs.outEdges v).image m.onE := by
        rw [heq]
        exact (G.mem_outEdges (m.onV v) e).mpr hsrc
      rcases Finset.mem_image.mp hmem with ⟨eₗ, _, hme⟩
      exact ⟨eₗ, hme⟩
    · have hcard : ((R.lhs.inEdges v).image m.onE).card = (G.inEdges (m.onV v)).card := by
        rw [Finset.card_image_of_injective _ m.injE]
        exact hin_deg.symm
      have heq := Finset.eq_of_subset_of_card_le (m.image_inEdges_subset v) (le_of_eq hcard.symm)
      have hmem : e ∈ (R.lhs.inEdges v).image m.onE := by
        rw [heq]
        exact (G.mem_inEdges (m.onV v) e).mpr htgt
      rcases Finset.mem_image.mp hmem with ⟨eₗ, _, hme⟩
      exact ⟨eₗ, hme⟩

/-- A full GP 2 rule match (`main.tex:261-263, 274, 424`): an injective rooted pre-match
satisfying the dangling condition, optional root-reflection, and a well-typed variable
valuation matching all LHS node/edge labels and satisfying the application condition `c`. -/
structure GP2Match {Vₗ Eₗ Vᵣ Eᵣ V E : Type*} [Fintype E] [DecidableEq V]
    (R : GP2Rule Vₗ Eₗ Vᵣ Eᵣ) (G : GP2HostGraph V E) (rootRefl : Bool) where
  /-- Underlying injective rooted pre-match. -/
  pre : RootedPreMatch R.lhs G
  /-- Root reflection when root-reflecting mode is enabled (`-m`, §2.5). -/
  rootRefl_ok : rootRefl = true → pre.ReflectsRoots
  /-- Dangling condition on deleted LHS nodes. -/
  dangling : pre.SatisfiesDangling R
  /-- Instantiating variable valuation. -/
  val : GP2Valuation
  /-- The valuation respects GP 2 variable sorts. -/
  val_wellTyped : val.WellTyped
  /-- LHS node expressions evaluate to the matched host node labels. -/
  nodeLabel_ok : ∀ v : Vₗ, evalExpr val (R.lhs.nodeExpr v) = some (G.nodeLabel (pre.onV v))
  /-- LHS edge expressions evaluate to the matched host edge labels. -/
  edgeLabel_ok : ∀ e : Eₗ, evalExpr val (R.lhs.edgeExpr e) = some (G.edgeLabel (pre.onE e))
  /-- Rule application condition holds on the match. -/
  cond_ok : evalCond G pre.onV val R.cond = true

/-- Explicit runtime graph representation used by the improved GP 2 compiler (§1.4, §2.2–§2.3):
separate outgoing and incoming edge lists per node (`outList`, `inList`) plus a linked list
of root nodes (`rootList`). -/
structure HostGraphRep {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) where
  /-- Duplicate-free list of all root nodes of `G`. -/
  rootList : List V
  /-- `rootList` has no duplicates. -/
  rootList_nodup : rootList.Nodup
  /-- `rootList` enumerates exactly `G.rootSet`. -/
  mem_rootList : ∀ v : V, v ∈ rootList ↔ G.isRoot v = true
  /-- Duplicate-free list of outgoing edges of each node (`main.tex:408`). -/
  outList : V → List E
  /-- `outList v` has no duplicates. -/
  outList_nodup : ∀ v : V, (outList v).Nodup
  /-- `outList v` enumerates exactly the outgoing edges of `v`. -/
  mem_outList : ∀ v : V, ∀ e : E, e ∈ outList v ↔ G.graph.src e = v
  /-- Duplicate-free list of incoming edges of each node (`main.tex:408`). -/
  inList : V → List E
  /-- `inList v` has no duplicates. -/
  inList_nodup : ∀ v : V, (inList v).Nodup
  /-- `inList v` enumerates exactly the incoming edges of `v`. -/
  mem_inList : ∀ v : V, ∀ e : E, e ∈ inList v ↔ G.graph.tgt e = v

lemma HostGraphRep.rootList_length {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {G : GP2HostGraph V E} (rep : HostGraphRep G) :
    rep.rootList.length = G.numRoots := by
  have h : rep.rootList.toFinset = G.rootSet := by
    ext v
    simp [rep.mem_rootList, GP2HostGraph.mem_rootSet]
  rw [GP2HostGraph.numRoots, ← h, List.toFinset_card_of_nodup rep.rootList_nodup]

lemma HostGraphRep.outList_length {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {G : GP2HostGraph V E} (rep : HostGraphRep G) (v : V) :
    (rep.outList v).length = G.outDegree v := by
  classical
  have h : (rep.outList v).toFinset = G.outEdges v := by
    ext e
    simp [rep.mem_outList, GP2HostGraph.mem_outEdges]
  rw [GP2HostGraph.outDegree, ← h, List.toFinset_card_of_nodup (rep.outList_nodup v)]

lemma HostGraphRep.inList_length {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {G : GP2HostGraph V E} (rep : HostGraphRep G) (v : V) :
    (rep.inList v).length = G.inDegree v := by
  classical
  have h : (rep.inList v).toFinset = G.inEdges v := by
    ext e
    simp [rep.mem_inList, GP2HostGraph.mem_inEdges]
  rw [GP2HostGraph.inDegree, ← h, List.toFinset_card_of_nodup (rep.inList_nodup v)]

/-- Every finite GP 2 host graph admits a canonical `HostGraphRep` with separate outgoing and
incoming edge lists and a root list. -/
noncomputable def GP2HostGraph.canonicalRep {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : GP2HostGraph V E) : HostGraphRep G where
  rootList := G.rootSet.toList
  rootList_nodup := Finset.nodup_toList _
  mem_rootList v := by simp [GP2HostGraph.mem_rootSet]
  outList v := (G.outEdges v).toList
  outList_nodup v := Finset.nodup_toList _
  mem_outList v e := by simp [GP2HostGraph.mem_outEdges]
  inList v := (G.inEdges v).toList
  inList_nodup v := Finset.nodup_toList _
  mem_inList v e := by simp [GP2HostGraph.mem_inEdges]

end Papers.arxiv_2002_02914
