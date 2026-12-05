module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Lopes Soares, "A Deductive
   Verification Framework For Higher Order Programs", arXiv:2011.14044,
   https://arxiv.org/abs/2011.14044. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# Core ML Syntax, Scoped `VarTypeEnv`, Typing, and Higher-Order Semantics

Formalizes the source-language front end of Section 4.1 (`main.tex:265-344`) and Appendix E
(`main.tex:644-793`) of `arXiv:2011.14044`:

* Monomorphic core OCaml/WhyML types (`Ty`), operators (`BinOp`), and expressions (`Expr`),
  together with multi-argument currying desugaring (`multiLam`).
* Scoped stack dictionary `VarTypeEnv` (`varType[s].push/pop/top`, `main.tex:269, 323, 662-711`)
  and its shadow-restoration laws (`pop_push`, `popMany_pushMany`).
* Free-variable analysis (`freeVars` and computable deduplicated `freeVarList`), verified on the
  Section 4.1 examples `x + y` and `fun (x : int) (z : int) : int -> x + y`.
* Monomorphic type system (`HasType`) with complete syntax-directed type inference (`inferType`).
* Higher-order call-by-value big-step semantics (`HOVal`, `HOEval`) with free-variable
  coincidence (`hoEval_env_congr`) and type preservation (`hoEval_preservation`).

## Main definitions

* `Papers.arxiv_2011_14044.Ty`, `BinOp`, `Expr`, `multiLam`: Core ML syntax.
* `Papers.arxiv_2011_14044.VarTypeEnv`: Scoped variable-type stack dictionary.
* `Papers.arxiv_2011_14044.freeVars`, `freeVarList`: Free-variable sets and ordered lists.
* `Papers.arxiv_2011_14044.HasType`, `inferType`: Typing relation and computable checker.
* `Papers.arxiv_2011_14044.HOVal`, `HOEval`, `ValHasType`: Higher-order big-step semantics.

## Main results

* `Papers.arxiv_2011_14044.VarTypeEnv.pop_push`, `popMany_pushMany`: Shadow-restoration laws.
* `Papers.arxiv_2011_14044.inferType_eq_some_iff`: Soundness and completeness of `inferType`.
* `Papers.arxiv_2011_14044.hoEval_env_congr`: Free-variable coincidence for `HOEval`.
* `Papers.arxiv_2011_14044.hoEval_preservation`: Type preservation for `HOEval`.
-/

public section

namespace Papers.arxiv_2011_14044

/-! ### Core Types, Operators, and Expressions (Appendix E, `main.tex:656-772`) -/

/-- Simple monomorphic types from the translation scheme (`main.tex:759-765`). -/
inductive Ty : Type where
  /-- Unit type `()`. -/
  | unit : Ty
  /-- Integer type `int`. -/
  | int : Ty
  /-- Boolean type `bool`. -/
  | bool : Ty
  /-- Homogeneous list type `'a list`. -/
  | list (elem : Ty) : Ty
  /-- Product/pair type `τ₁ * τ₂`. -/
  | prod (fst snd : Ty) : Ty
  /-- Function arrow type `τ₁ -> τ₂`. -/
  | arrow (dom cod : Ty) : Ty
  deriving DecidableEq, Repr

instance instInhabitedTy : Inhabited Ty := ⟨.unit⟩

/-- Binary operators from Appendix E (`main.tex:744-757`). -/
inductive BinOp : Type where
  /-- Integer addition `+`. -/
  | add : BinOp
  /-- Integer subtraction `-`. -/
  | sub : BinOp
  /-- Integer multiplication `*`. -/
  | mul : BinOp
  /-- Integer division `/`. -/
  | div : BinOp
  /-- Boolean conjunction `&&`. -/
  | and : BinOp
  /-- Boolean disjunction `||`. -/
  | or : BinOp
  /-- Integer equality `=`. -/
  | eq : BinOp
  deriving DecidableEq, Repr

/-- Core higher-order ML expressions covering Appendix E (`main.tex:658-716`). -/
inductive Expr : Type where
  /-- Unit literal `()`. -/
  | unit : Expr
  /-- Variable reference `s`. -/
  | var (name : String) : Expr
  /-- Typed empty list `([] : τ list)`. -/
  | nil (elemTy : Ty) : Expr
  /-- Integer literal `n`. -/
  | intLit (n : ℤ) : Expr
  /-- Boolean literal `b`. -/
  | boolLit (b : Bool) : Expr
  /-- Pair construction `(e₁, e₂)`. -/
  | pair (e₁ e₂ : Expr) : Expr
  /-- Binary operator application `e₁ o e₂`. -/
  | binOp (op : BinOp) (e₁ e₂ : Expr) : Expr
  /-- List cons `e₁ :: e₂`. -/
  | cons (e₁ e₂ : Expr) : Expr
  /-- Sequencing `e₁ ; e₂`. -/
  | seq (e₁ e₂ : Expr) : Expr
  /-- Monomorphic `let x : τ = e₁ in e₂`. -/
  | letIn (x : String) (τ : Ty) (e₁ e₂ : Expr) : Expr
  /-- List pattern match `match scrut with | [] -> nilBranch | hx :: hxs -> consBranch`. -/
  | matchList (scrut nilBranch : Expr) (hx hxs : String) (consBranch : Expr) : Expr
  /-- Conditional `if cond then thenBranch else elseBranch`. -/
  | ite (cond thenBranch elseBranch : Expr) : Expr
  /-- Single-argument typed lambda `fun (x : argTy) : retTy -> body`. -/
  | lam (x : String) (argTy retTy : Ty) (body : Expr) : Expr
  /-- Function application `fn arg`. -/
  | app (fn arg : Expr) : Expr
  deriving DecidableEq, Repr

instance instInhabitedExpr : Inhabited Expr := ⟨.unit⟩

/-- Curried function type associated with a multi-argument parameter list (`main.tex:289-293`). -/
def multiLamTy : List (String × Ty) → Ty → Ty
  | [], retTy => retTy
  | (_, argTy) :: rest, retTy => .arrow argTy (multiLamTy rest retTy)

/-- Equation lemma for `multiLamTy` on `[]`. -/
@[simp]
theorem multiLamTy_nil (retTy : Ty) : multiLamTy [] retTy = retTy := by
  simp [multiLamTy]

/-- Equation lemma for `multiLamTy` on a cons list. -/
@[simp]
theorem multiLamTy_cons (x : String) (argTy : Ty) (rest : List (String × Ty)) (retTy : Ty) :
    multiLamTy ((x, argTy) :: rest) retTy = .arrow argTy (multiLamTy rest retTy) := by
  simp [multiLamTy]

/-- Currying desugaring of `fun (x₁ : τ₁) ... (xₙ : τₙ) : retTy -> body` into nested
single-argument lambdas (`main.tex:289-293, 705-712`). -/
def multiLam : List (String × Ty) → Ty → Expr → Expr
  | [], _, body => body
  | (x, argTy) :: rest, retTy, body =>
      .lam x argTy (multiLamTy rest retTy) (multiLam rest retTy body)

/-- Equation lemma for `multiLam` on `[]`. -/
@[simp]
theorem multiLam_nil (retTy : Ty) (body : Expr) : multiLam [] retTy body = body := by
  simp [multiLam]

/-- Equation lemma for `multiLam` on a cons list. -/
@[simp]
theorem multiLam_cons (x : String) (argTy : Ty) (rest : List (String × Ty))
    (retTy : Ty) (body : Expr) :
    multiLam ((x, argTy) :: rest) retTy body =
      .lam x argTy (multiLamTy rest retTy) (multiLam rest retTy body) := by
  simp [multiLam]

/-! ### Scoped `VarTypeEnv` Stack Dictionary (`main.tex:269, 323, 662-711`) -/

/-- Scoped dictionary `varType` mapping each identifier to its stack of shadowed types
(`main.tex:269, 323`). -/
@[ext]
structure VarTypeEnv : Type where
  /-- Type stack per variable name (head is the innermost active binding). -/
  bindings : String → List Ty

namespace VarTypeEnv

/-- Empty `varType` environment with no active bindings. -/
def empty : VarTypeEnv := ⟨fun _ ↦ []⟩

instance instInhabitedVarTypeEnv : Inhabited VarTypeEnv := ⟨empty⟩

/-- Innermost bound type of `x`, or `none` if unbound (`varType[s].top()`, `main.tex:662`). -/
def top (Γ : VarTypeEnv) (x : String) : Option Ty :=
  (Γ.bindings x).head?

/-- Push a new binding `(x, τ)` onto `varType[x]` (`main.tex:706`). -/
def push (Γ : VarTypeEnv) (x : String) (τ : Ty) : VarTypeEnv :=
  ⟨fun y ↦ if y = x then τ :: Γ.bindings y else Γ.bindings y⟩

/-- Pop the innermost binding of `x` from `varType[x]` (`main.tex:689, 711`). -/
def pop (Γ : VarTypeEnv) (x : String) : VarTypeEnv :=
  ⟨fun y ↦ if y = x then (Γ.bindings y).tail else Γ.bindings y⟩

/-- Push a list of parameter bindings left-to-right (`main.tex:706`). -/
def pushMany (Γ : VarTypeEnv) : List (String × Ty) → VarTypeEnv
  | [] => Γ
  | (x, τ) :: rest => (Γ.push x τ).pushMany rest

/-- Pop a list of parameter bindings in reverse order (`main.tex:711`). -/
def popMany (Γ : VarTypeEnv) : List (String × Ty) → VarTypeEnv
  | [] => Γ
  | (x, _) :: rest => (Γ.popMany rest).pop x

/-- Lookup on the empty environment is always `none`. -/
@[simp]
theorem top_empty (x : String) : empty.top x = none := by
  simp [empty, top]

/-- Pushing `(x, τ)` binds `x` to `some τ`. -/
@[simp]
theorem top_push_self (Γ : VarTypeEnv) (x : String) (τ : Ty) :
    (Γ.push x τ).top x = some τ := by
  simp [top, push]

/-- Pushing `(x, τ)` leaves distinct variables unchanged. -/
theorem top_push_ne (Γ : VarTypeEnv) {x y : String} (τ : Ty) (hne : y ≠ x) :
    (Γ.push x τ).top y = Γ.top y := by
  simp [top, push, hne]

/-- Shadow restoration law (`main.tex:323`): popping a pushed binding restores any prior shadowed
type or leaves the variable unbound. -/
@[simp]
theorem pop_push (Γ : VarTypeEnv) (x : String) (τ : Ty) :
    (Γ.push x τ).pop x = Γ := by
  ext y
  by_cases h : y = x
  · subst h; simp [push, pop]
  · simp [push, pop, h]

/-- Multi-argument shadow restoration law (`main.tex:323, 706, 711`). -/
theorem popMany_pushMany (Γ : VarTypeEnv) (args : List (String × Ty)) :
    (Γ.pushMany args).popMany args = Γ := by
  induction args generalizing Γ with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨x, τ⟩
    simp only [pushMany, popMany]
    rw [ih (Γ.push x τ), pop_push]

end VarTypeEnv

/-! ### Free-Variable Analysis (`main.tex:269-280, 663-715`) -/

/-- Free variable set of a core expression (`e.freeVar` in Appendix E). -/
def freeVars : Expr → Finset String
  | .unit => ∅
  | .var x => {x}
  | .nil _ => ∅
  | .intLit _ => ∅
  | .boolLit _ => ∅
  | .pair e₁ e₂ => freeVars e₁ ∪ freeVars e₂
  | .binOp _ e₁ e₂ => freeVars e₁ ∪ freeVars e₂
  | .cons e₁ e₂ => freeVars e₁ ∪ freeVars e₂
  | .seq e₁ e₂ => freeVars e₁ ∪ freeVars e₂
  | .letIn x _ e₁ e₂ => freeVars e₁ ∪ (freeVars e₂).erase x
  | .matchList s nb hx hxs cb =>
      freeVars s ∪ freeVars nb ∪ ((freeVars cb).erase hxs).erase hx
  | .ite c t f => freeVars c ∪ freeVars t ∪ freeVars f
  | .lam x _ _ body => (freeVars body).erase x
  | .app e₁ e₂ => freeVars e₁ ∪ freeVars e₂

/-- Equation lemma for `freeVars` on `Expr.unit`. -/
@[simp]
theorem freeVars_unit : freeVars .unit = ∅ := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.var`. -/
@[simp]
theorem freeVars_var (x : String) : freeVars (.var x) = {x} := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.nil`. -/
@[simp]
theorem freeVars_nil (τ : Ty) : freeVars (.nil τ) = ∅ := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.intLit`. -/
@[simp]
theorem freeVars_intLit (n : ℤ) : freeVars (.intLit n) = ∅ := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.boolLit`. -/
@[simp]
theorem freeVars_boolLit (b : Bool) : freeVars (.boolLit b) = ∅ := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.pair`. -/
@[simp]
theorem freeVars_pair (e₁ e₂ : Expr) :
    freeVars (.pair e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.binOp`. -/
@[simp]
theorem freeVars_binOp (op : BinOp) (e₁ e₂ : Expr) :
    freeVars (.binOp op e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.cons`. -/
@[simp]
theorem freeVars_cons (e₁ e₂ : Expr) :
    freeVars (.cons e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.seq`. -/
@[simp]
theorem freeVars_seq (e₁ e₂ : Expr) :
    freeVars (.seq e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.letIn`. -/
@[simp]
theorem freeVars_letIn (x : String) (τ : Ty) (e₁ e₂ : Expr) :
    freeVars (.letIn x τ e₁ e₂) = freeVars e₁ ∪ (freeVars e₂).erase x := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.matchList`. -/
@[simp]
theorem freeVars_matchList (s nb : Expr) (hx hxs : String) (cb : Expr) :
    freeVars (.matchList s nb hx hxs cb) =
      freeVars s ∪ freeVars nb ∪ ((freeVars cb).erase hxs).erase hx := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.ite`. -/
@[simp]
theorem freeVars_ite (c t f : Expr) :
    freeVars (.ite c t f) = freeVars c ∪ freeVars t ∪ freeVars f := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.lam`. -/
@[simp]
theorem freeVars_lam (x : String) (τ₁ τ₂ : Ty) (body : Expr) :
    freeVars (.lam x τ₁ τ₂ body) = (freeVars body).erase x := by
  simp [freeVars]

/-- Equation lemma for `freeVars` on `Expr.app`. -/
@[simp]
theorem freeVars_app (e₁ e₂ : Expr) :
    freeVars (.app e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by
  simp [freeVars]

/-- Section 4.1 example (`main.tex:268-272`): free variables of `x + y` are `{"x", "y"}`. -/
theorem freeVars_section4_add :
    freeVars (.binOp .add (.var "x") (.var "y")) = {"x", "y"} := by
  ext z
  simp

/-- Section 4.1 example (`main.tex:278-280`): free variables of
`fun (x : int) (z : int) : int -> x + y` are `{"y"}`. -/
theorem freeVars_section4_lam :
    freeVars (multiLam [("x", .int), ("z", .int)] .int (.binOp .add (.var "x") (.var "y"))) =
      {"y"} := by
  ext v
  simp only [multiLam, multiLamTy, freeVars_lam, freeVars_binOp, freeVars_var,
    Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hvx, _, rfl | rfl⟩
    · exact False.elim (hvx rfl)
    · rfl
  · rintro rfl
    decide

private def listInsertUnique (x : String) (xs : List String) : List String :=
  if x ∈ xs then xs else x :: xs

private def listUnionUnique (xs ys : List String) : List String :=
  xs.foldr listInsertUnique ys

private def listEraseAll (x : String) (xs : List String) : List String :=
  xs.filter (fun y ↦ decide (y ≠ x))

private theorem mem_listInsertUnique (z x : String) (xs : List String) :
    z ∈ listInsertUnique x xs ↔ z = x ∨ z ∈ xs := by
  unfold listInsertUnique
  split_ifs with h
  · constructor
    · intro hz; exact Or.inr hz
    · rintro (rfl | hz)
      · exact h
      · exact hz
  · simp

private theorem nodup_listInsertUnique (x : String) {xs : List String} (h : xs.Nodup) :
    (listInsertUnique x xs).Nodup := by
  unfold listInsertUnique
  split_ifs with hx
  · exact h
  · exact List.nodup_cons.mpr ⟨hx, h⟩

private theorem mem_listUnionUnique (z : String) (xs ys : List String) :
    z ∈ listUnionUnique xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs with
  | nil => simp [listUnionUnique]
  | cons x xs ih =>
    simp only [listUnionUnique, List.foldr_cons] at ih ⊢
    rw [mem_listInsertUnique, ih]
    simp only [List.mem_cons]
    tauto

private theorem nodup_listUnionUnique (xs : List String) {ys : List String} (h : ys.Nodup) :
    (listUnionUnique xs ys).Nodup := by
  induction xs with
  | nil => simpa [listUnionUnique] using h
  | cons x xs ih =>
    simp only [listUnionUnique, List.foldr_cons]
    exact nodup_listInsertUnique x ih

private theorem mem_listEraseAll (z x : String) (xs : List String) :
    z ∈ listEraseAll x xs ↔ z ∈ xs ∧ z ≠ x := by
  simp [listEraseAll]

private theorem nodup_listEraseAll (x : String) {xs : List String} (h : xs.Nodup) :
    (listEraseAll x xs).Nodup :=
  h.filter _

/-- Computable deduplicated list of free variables of an expression, used by `defuncExpr` to
populate captured closure fields in deterministic order. -/
def freeVarList : Expr → List String
  | .unit => []
  | .var x => [x]
  | .nil _ => []
  | .intLit _ => []
  | .boolLit _ => []
  | .pair e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)
  | .binOp _ e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)
  | .cons e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)
  | .seq e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)
  | .letIn x _ e₁ e₂ => listUnionUnique (freeVarList e₁) (listEraseAll x (freeVarList e₂))
  | .matchList s nb hx hxs cb =>
      listUnionUnique (listUnionUnique (freeVarList s) (freeVarList nb))
        (listEraseAll hx (listEraseAll hxs (freeVarList cb)))
  | .ite c t f => listUnionUnique (listUnionUnique (freeVarList c) (freeVarList t)) (freeVarList f)
  | .lam x _ _ body => listEraseAll x (freeVarList body)
  | .app e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)

/-- `freeVarList e` contains no duplicate variable names. -/
theorem freeVarList_nodup (e : Expr) : (freeVarList e).Nodup := by
  induction e with
  | unit => simp [freeVarList]
  | var x => simp [freeVarList]
  | nil _ => simp [freeVarList]
  | intLit _ => simp [freeVarList]
  | boolLit _ => simp [freeVarList]
  | pair e₁ e₂ _ ih₂ => exact nodup_listUnionUnique _ ih₂
  | binOp _ e₁ e₂ _ ih₂ => exact nodup_listUnionUnique _ ih₂
  | cons e₁ e₂ _ ih₂ => exact nodup_listUnionUnique _ ih₂
  | seq e₁ e₂ _ ih₂ => exact nodup_listUnionUnique _ ih₂
  | letIn x _ e₁ e₂ _ ih₂ => exact nodup_listUnionUnique _ (nodup_listEraseAll x ih₂)
  | matchList s nb hx hxs cb _ _ ihc =>
      exact nodup_listUnionUnique _ (nodup_listEraseAll hx (nodup_listEraseAll hxs ihc))
  | ite c t f _ _ ihf => exact nodup_listUnionUnique _ ihf
  | lam x _ _ body ih => exact nodup_listEraseAll x ih
  | app e₁ e₂ _ ih₂ => exact nodup_listUnionUnique _ ih₂

/-- Exact membership agreement between computable `freeVarList` and `Finset`-valued `freeVars`. -/
theorem mem_freeVarList_iff (e : Expr) (x : String) :
    x ∈ freeVarList e ↔ x ∈ freeVars e := by
  induction e with
  | unit => simp [freeVarList, freeVars]
  | var y => simp [freeVarList, freeVars]
  | nil _ => simp [freeVarList, freeVars]
  | intLit _ => simp [freeVarList, freeVars]
  | boolLit _ => simp [freeVarList, freeVars]
  | pair e₁ e₂ ih₁ ih₂ =>
      simp only [freeVarList, freeVars_pair, mem_listUnionUnique, Finset.mem_union, ih₁, ih₂]
  | binOp _ e₁ e₂ ih₁ ih₂ =>
      simp only [freeVarList, freeVars_binOp, mem_listUnionUnique, Finset.mem_union, ih₁, ih₂]
  | cons e₁ e₂ ih₁ ih₂ =>
      simp only [freeVarList, freeVars_cons, mem_listUnionUnique, Finset.mem_union, ih₁, ih₂]
  | seq e₁ e₂ ih₁ ih₂ =>
      simp only [freeVarList, freeVars_seq, mem_listUnionUnique, Finset.mem_union, ih₁, ih₂]
  | letIn y _ e₁ e₂ ih₁ ih₂ =>
      simp only [freeVarList, freeVars_letIn, mem_listUnionUnique, mem_listEraseAll,
        Finset.mem_union, Finset.mem_erase, ih₁, ih₂]
      tauto
  | matchList s nb hx hxs cb ihs ihn ihc =>
      simp only [freeVarList, freeVars_matchList, mem_listUnionUnique, mem_listEraseAll,
        Finset.mem_union, Finset.mem_erase, ihs, ihn, ihc]
      tauto
  | ite c t f ihc iht ihf =>
      simp only [freeVarList, freeVars_ite, mem_listUnionUnique, Finset.mem_union, ihc, iht, ihf]
  | lam y _ _ body ih =>
      simp only [freeVarList, freeVars_lam, mem_listEraseAll, Finset.mem_erase, ih]
      tauto
  | app e₁ e₂ ih₁ ih₂ =>
      simp only [freeVarList, freeVars_app, mem_listUnionUnique, Finset.mem_union, ih₁, ih₂]

/-! ### Monomorphic Type System and `inferType` -/

/-- Expected argument and return types of each binary operator. -/
@[expose]
def BinOp.sig : BinOp → Ty × Ty × Ty
  | .add | .sub | .mul | .div => (.int, .int, .int)
  | .and | .or => (.bool, .bool, .bool)
  | .eq => (.int, .int, .bool)

/-- Monomorphic typing judgment `Γ ⊢ e : τ` for the core ML subset. -/
inductive HasType : VarTypeEnv → Expr → Ty → Prop where
  /-- `Γ ⊢ () : unit`. -/
  | unit (Γ : VarTypeEnv) : HasType Γ .unit .unit
  /-- Variable typing via `varType[x].top()`. -/
  | var {Γ : VarTypeEnv} {x : String} {τ : Ty} (h : Γ.top x = some τ) :
      HasType Γ (.var x) τ
  /-- Typed empty list. -/
  | nil (Γ : VarTypeEnv) (τ : Ty) : HasType Γ (.nil τ) (.list τ)
  /-- Integer literal. -/
  | intLit (Γ : VarTypeEnv) (n : ℤ) : HasType Γ (.intLit n) .int
  /-- Boolean literal. -/
  | boolLit (Γ : VarTypeEnv) (b : Bool) : HasType Γ (.boolLit b) .bool
  /-- Pair introduction. -/
  | pair {Γ : VarTypeEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty}
      (h₁ : HasType Γ e₁ τ₁) (h₂ : HasType Γ e₂ τ₂) :
      HasType Γ (.pair e₁ e₂) (.prod τ₁ τ₂)
  /-- Binary operator application. -/
  | binOp {Γ : VarTypeEnv} {op : BinOp} {e₁ e₂ : Expr}
      (h₁ : HasType Γ e₁ op.sig.1) (h₂ : HasType Γ e₂ op.sig.2.1) :
      HasType Γ (.binOp op e₁ e₂) op.sig.2.2
  /-- List cons. -/
  | cons {Γ : VarTypeEnv} {e₁ e₂ : Expr} {τ : Ty}
      (h₁ : HasType Γ e₁ τ) (h₂ : HasType Γ e₂ (.list τ)) :
      HasType Γ (.cons e₁ e₂) (.list τ)
  /-- Sequencing `e₁ ; e₂` (returns type of `e₂`). -/
  | seq {Γ : VarTypeEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty}
      (h₁ : HasType Γ e₁ τ₁) (h₂ : HasType Γ e₂ τ₂) :
      HasType Γ (.seq e₁ e₂) τ₂
  /-- Monomorphic `let x : τ₁ = e₁ in e₂`. -/
  | letIn {Γ : VarTypeEnv} {x : String} {τ₁ τ₂ : Ty} {e₁ e₂ : Expr}
      (h₁ : HasType Γ e₁ τ₁) (h₂ : HasType (Γ.push x τ₁) e₂ τ₂) :
      HasType Γ (.letIn x τ₁ e₁ e₂) τ₂
  /-- List pattern match. -/
  | matchList {Γ : VarTypeEnv} {s nb cb : Expr} {hx hxs : String} {τElem τ : Ty}
      (hs : HasType Γ s (.list τElem)) (hn : HasType Γ nb τ)
      (hc : HasType ((Γ.push hx τElem).push hxs (.list τElem)) cb τ) :
      HasType Γ (.matchList s nb hx hxs cb) τ
  /-- Conditional expression. -/
  | ite {Γ : VarTypeEnv} {c t f : Expr} {τ : Ty}
      (hc : HasType Γ c .bool) (ht : HasType Γ t τ) (hf : HasType Γ f τ) :
      HasType Γ (.ite c t f) τ
  /-- Typed lambda abstraction. -/
  | lam {Γ : VarTypeEnv} {x : String} {τ₁ τ₂ : Ty} {body : Expr}
      (hb : HasType (Γ.push x τ₁) body τ₂) :
      HasType Γ (.lam x τ₁ τ₂ body) (.arrow τ₁ τ₂)
  /-- Function application. -/
  | app {Γ : VarTypeEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty}
      (h₁ : HasType Γ e₁ (.arrow τ₁ τ₂)) (h₂ : HasType Γ e₂ τ₁) :
      HasType Γ (.app e₁ e₂) τ₂

/-- Uniqueness of inferred types for the explicitly annotated core language. -/
theorem hasType_unique {Γ : VarTypeEnv} {e : Expr} {τ₁ τ₂ : Ty}
    (h₁ : HasType Γ e τ₁) (h₂ : HasType Γ e τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | unit => cases h₂; rfl
  | var h =>
    cases h₂ with
    | var h' => rw [h] at h'; exact Option.some.inj h'
  | nil _ _ => cases h₂; rfl
  | intLit _ _ => cases h₂; rfl
  | boolLit _ _ => cases h₂; rfl
  | pair _ _ ih₁ ih₂ =>
    cases h₂ with
    | pair ha hb => rw [ih₁ ha, ih₂ hb]
  | binOp _ _ => cases h₂; rfl
  | cons _ _ ih₁ _ =>
    cases h₂ with
    | cons ha _ => rw [ih₁ ha]
  | seq _ _ _ ih₂ =>
    cases h₂ with
    | seq _ hb => exact ih₂ hb
  | letIn _ _ _ ih₂ =>
    cases h₂ with
    | letIn _ hb => exact ih₂ hb
  | matchList _ _ _ _ ihn _ =>
    cases h₂ with
    | matchList _ hn' _ => exact ihn hn'
  | ite _ _ _ _ iht _ =>
    cases h₂ with
    | ite _ ht' _ => exact iht ht'
  | lam _ => cases h₂; rfl
  | app _ _ ih₁ _ =>
    cases h₂ with
    | app ha _ =>
      have heq := ih₁ ha
      injection heq

/-- Every free variable of a well-typed expression is bound in `Γ`. -/
theorem hasType_freeVar_bound {Γ : VarTypeEnv} {e : Expr} {τ : Ty}
    (ht : HasType Γ e τ) : ∀ x ∈ freeVars e, ∃ σ, Γ.top x = some σ := by
  induction ht with
  | unit => intro x hx; simp [freeVars] at hx
  | var h =>
    intro y hy
    simp only [freeVars_var, Finset.mem_singleton] at hy
    subst hy
    exact ⟨_, h⟩
  | nil _ _ => intro x hx; simp [freeVars] at hx
  | intLit _ _ => intro x hx; simp [freeVars] at hx
  | boolLit _ _ => intro x hx; simp [freeVars] at hx
  | pair _ _ ih₁ ih₂ =>
    intro x hx
    simp only [freeVars_pair, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ih₁ x h
    · exact ih₂ x h
  | binOp _ _ ih₁ ih₂ =>
    intro x hx
    simp only [freeVars_binOp, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ih₁ x h
    · exact ih₂ x h
  | cons _ _ ih₁ ih₂ =>
    intro x hx
    simp only [freeVars_cons, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ih₁ x h
    · exact ih₂ x h
  | seq _ _ ih₁ ih₂ =>
    intro x hx
    simp only [freeVars_seq, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ih₁ x h
    · exact ih₂ x h
  | letIn _ _ ih₁ ih₂ =>
    intro y hy
    simp only [freeVars_letIn, Finset.mem_union, Finset.mem_erase] at hy
    rcases hy with h | ⟨hne, h⟩
    · exact ih₁ y h
    · rcases ih₂ y h with ⟨σ, hσ⟩
      rw [VarTypeEnv.top_push_ne _ _ hne] at hσ
      exact ⟨σ, hσ⟩
  | matchList _ _ _ ihs ihn ihc =>
    intro y hy
    simp only [freeVars_matchList, Finset.mem_union, Finset.mem_erase] at hy
    rcases hy with (h | h) | ⟨hne1, hne2, h⟩
    · exact ihs y h
    · exact ihn y h
    · rcases ihc y h with ⟨σ, hσ⟩
      rw [VarTypeEnv.top_push_ne _ _ hne2, VarTypeEnv.top_push_ne _ _ hne1] at hσ
      exact ⟨σ, hσ⟩
  | ite _ _ _ ihc iht ihf =>
    intro y hy
    simp only [freeVars_ite, Finset.mem_union] at hy
    rcases hy with (h | h) | h
    · exact ihc y h
    · exact iht y h
    · exact ihf y h
  | lam _ ih =>
    intro y hy
    simp only [freeVars_lam, Finset.mem_erase] at hy
    rcases ih y hy.2 with ⟨σ, hσ⟩
    rw [VarTypeEnv.top_push_ne _ _ hy.1] at hσ
    exact ⟨σ, hσ⟩
  | app _ _ ih₁ ih₂ =>
    intro y hy
    simp only [freeVars_app, Finset.mem_union] at hy
    rcases hy with h | h
    · exact ih₁ y h
    · exact ih₂ y h

/-- Computable syntax-directed type checker computing `e.type` (`consumeArg` on applications,
Appendix E `main.tex:662-716`). -/
def inferType (Γ : VarTypeEnv) : Expr → Option Ty
  | .unit => some .unit
  | .var x => Γ.top x
  | .nil τ => some (.list τ)
  | .intLit _ => some .int
  | .boolLit _ => some .bool
  | .pair e₁ e₂ =>
      match inferType Γ e₁, inferType Γ e₂ with
      | some τ₁, some τ₂ => some (.prod τ₁ τ₂)
      | _, _ => none
  | .binOp op e₁ e₂ =>
      match inferType Γ e₁, inferType Γ e₂ with
      | some τ₁, some τ₂ =>
          if τ₁ = op.sig.1 ∧ τ₂ = op.sig.2.1 then some op.sig.2.2 else none
      | _, _ => none
  | .cons e₁ e₂ =>
      match inferType Γ e₁, inferType Γ e₂ with
      | some τ₁, some τ₂ => if τ₂ = .list τ₁ then some (.list τ₁) else none
      | _, _ => none
  | .seq e₁ e₂ =>
      match inferType Γ e₁ with
      | some _ => inferType Γ e₂
      | none => none
  | .letIn x τ₁ e₁ e₂ =>
      match inferType Γ e₁ with
      | some τ₁' => if τ₁' = τ₁ then inferType (Γ.push x τ₁) e₂ else none
      | none => none
  | .matchList s nb hx hxs cb =>
      match inferType Γ s with
      | some (.list τElem) =>
          match inferType Γ nb, inferType ((Γ.push hx τElem).push hxs (.list τElem)) cb with
          | some τn, some τc => if τn = τc then some τn else none
          | _, _ => none
      | _ => none
  | .ite c t f =>
      match inferType Γ c, inferType Γ t, inferType Γ f with
      | some .bool, some τt, some τf => if τt = τf then some τt else none
      | _, _, _ => none
  | .lam x τ₁ τ₂ body =>
      match inferType (Γ.push x τ₁) body with
      | some τb => if τb = τ₂ then some (.arrow τ₁ τ₂) else none
      | none => none
  | .app e₁ e₂ =>
      match inferType Γ e₁, inferType Γ e₂ with
      | some (.arrow τ₁ τ₂), some τa => if τa = τ₁ then some τ₂ else none
      | _, _ => none

/-- Soundness and completeness of `inferType` with respect to `HasType`. -/
theorem inferType_eq_some_iff (Γ : VarTypeEnv) (e : Expr) (τ : Ty) :
    inferType Γ e = some τ ↔ HasType Γ e τ := by
  induction e generalizing Γ τ with
  | unit =>
    constructor
    · intro h; simp only [inferType, Option.some.injEq] at h; subst h; exact .unit Γ
    · intro h; cases h; rfl
  | var x =>
    constructor
    · intro h; exact .var h
    · intro h; cases h with | var h' => exact h'
  | nil τe =>
    constructor
    · intro h; simp only [inferType, Option.some.injEq] at h; subst h; exact .nil Γ τe
    · intro h; cases h; rfl
  | intLit n =>
    constructor
    · intro h; simp only [inferType, Option.some.injEq] at h; subst h; exact .intLit Γ n
    · intro h; cases h; rfl
  | boolLit b =>
    constructor
    · intro h; simp only [inferType, Option.some.injEq] at h; subst h; exact .boolLit Γ b
    · intro h; cases h; rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      unfold inferType at h
      cases h₁ : inferType Γ e₁ <;> cases h₂ : inferType Γ e₂ <;> rw [h₁, h₂] at h
      · cases h
      · cases h
      · cases h
      · injection h with hτ; subst hτ
        exact .pair ((ih₁ Γ _).mp h₁) ((ih₂ Γ _).mp h₂)
    · intro h
      cases h with
      | pair h₁ h₂ =>
        simp [inferType, (ih₁ Γ _).mpr h₁, (ih₂ Γ _).mpr h₂]
  | binOp op e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      unfold inferType at h
      cases h₁ : inferType Γ e₁ <;> cases h₂ : inferType Γ e₂ <;> rw [h₁, h₂] at h
      · cases h
      · cases h
      · cases h
      · dsimp only at h
        split_ifs at h with hcond
        rcases hcond with ⟨rfl, rfl⟩
        injection h with hτ; subst hτ
        exact .binOp ((ih₁ Γ _).mp h₁) ((ih₂ Γ _).mp h₂)
    · intro h
      cases h with
      | binOp h₁ h₂ =>
        simp [inferType, (ih₁ Γ _).mpr h₁, (ih₂ Γ _).mpr h₂]
  | cons e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      unfold inferType at h
      cases h₁ : inferType Γ e₁ <;> cases h₂ : inferType Γ e₂ <;> rw [h₁, h₂] at h
      · cases h
      · cases h
      · cases h
      · dsimp only at h
        split_ifs at h with hcond
        subst hcond
        injection h with hτ; subst hτ
        exact .cons ((ih₁ Γ _).mp h₁) ((ih₂ Γ _).mp h₂)
    · intro h
      cases h with
      | cons h₁ h₂ =>
        simp [inferType, (ih₁ Γ _).mpr h₁, (ih₂ Γ _).mpr h₂]
  | seq e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      unfold inferType at h
      cases h₁ : inferType Γ e₁ <;> rw [h₁] at h
      · cases h
      · exact .seq ((ih₁ Γ _).mp h₁) ((ih₂ Γ _).mp h)
    · intro h
      cases h with
      | seq h₁ h₂ =>
        simp [inferType, (ih₁ Γ _).mpr h₁, (ih₂ Γ _).mpr h₂]
  | letIn x τ₁ e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      unfold inferType at h
      cases h₁ : inferType Γ e₁ <;> rw [h₁] at h
      · cases h
      · dsimp only at h
        split_ifs at h with hcond
        subst hcond
        exact .letIn ((ih₁ Γ _).mp h₁) ((ih₂ _ _).mp h)
    · intro h
      cases h with
      | letIn h₁ h₂ =>
        simp [inferType, (ih₁ Γ _).mpr h₁, (ih₂ _ _).mpr h₂]
  | matchList s nb hx hxs cb ihs ihn ihc =>
    constructor
    · intro h
      unfold inferType at h
      cases hs : inferType Γ s with
      | none => rw [hs] at h; cases h
      | some τs =>
        cases τs with
        | list τElem =>
          rw [hs] at h
          dsimp only at h
          cases hn : inferType Γ nb <;>
            cases hc : inferType ((Γ.push hx τElem).push hxs (.list τElem)) cb <;>
            rw [hn, hc] at h
          · cases h
          · cases h
          · cases h
          · dsimp only at h
            split_ifs at h with hcond
            subst hcond
            injection h with hτ; subst hτ
            exact .matchList ((ihs Γ _).mp hs) ((ihn Γ _).mp hn) ((ihc _ _).mp hc)
        | _ => rw [hs] at h; cases h
    · intro h
      cases h with
      | matchList hs hn hc =>
        simp [inferType, (ihs Γ _).mpr hs, (ihn Γ _).mpr hn, (ihc _ _).mpr hc]
  | ite c t f ihc iht ihf =>
    constructor
    · intro h
      unfold inferType at h
      cases hc : inferType Γ c with
      | none => rw [hc] at h; cases h
      | some τc =>
        cases τc with
        | bool =>
          rw [hc] at h
          cases ht : inferType Γ t <;> cases hf : inferType Γ f <;> rw [ht, hf] at h
          · cases h
          · cases h
          · cases h
          · dsimp only at h
            split_ifs at h with hcond
            subst hcond
            injection h with hτ; subst hτ
            exact .ite ((ihc Γ _).mp hc) ((iht Γ _).mp ht) ((ihf Γ _).mp hf)
        | _ => rw [hc] at h; cases h
    · intro h
      cases h with
      | ite hc ht hf =>
        simp [inferType, (ihc Γ _).mpr hc, (iht Γ _).mpr ht, (ihf Γ _).mpr hf]
  | lam x τ₁ τ₂ body ih =>
    constructor
    · intro h
      unfold inferType at h
      cases hb : inferType (Γ.push x τ₁) body <;> rw [hb] at h
      · cases h
      · dsimp only at h
        split_ifs at h with hcond
        subst hcond
        injection h with hτ; subst hτ
        exact .lam ((ih _ _).mp hb)
    · intro h
      cases h with
      | lam hb =>
        simp [inferType, (ih _ _).mpr hb]
  | app e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro h
      unfold inferType at h
      cases h₁ : inferType Γ e₁ with
      | none => rw [h₁] at h; cases h
      | some τf =>
        cases τf with
        | arrow τ₁ τ₂ =>
          rw [h₁] at h
          cases h₂ : inferType Γ e₂ <;> rw [h₂] at h
          · cases h
          · dsimp only at h
            split_ifs at h with hcond
            subst hcond
            injection h with hτ; subst hτ
            exact .app ((ih₁ Γ _).mp h₁) ((ih₂ Γ _).mp h₂)
        | _ => rw [h₁] at h; cases h
    · intro h
      cases h with
      | app h₁ h₂ =>
        simp [inferType, (ih₁ Γ _).mpr h₁, (ih₂ Γ _).mpr h₂]

/-! ### Environments and Higher-Order Big-Step Semantics -/

/-- Head-first environment lookup modeling lexical shadowing. -/
def lookupEnv {α : Type*} : List (String × α) → String → Option α
  | [], _ => none
  | (y, v) :: rest, x => if y = x then some v else lookupEnv rest x

/-- Equation lemma for `lookupEnv` on an empty environment. -/
@[simp]
theorem lookupEnv_nil {α : Type*} (x : String) :
    lookupEnv ([] : List (String × α)) x = none := by
  simp [lookupEnv]

/-- Equation lemma for `lookupEnv` on a matching head entry. -/
@[simp]
theorem lookupEnv_cons_self {α : Type*} (x : String) (v : α) (rest : List (String × α)) :
    lookupEnv ((x, v) :: rest) x = some v := by
  simp [lookupEnv]

/-- Equation lemma for `lookupEnv` on a non-matching head entry. -/
theorem lookupEnv_cons_ne {α : Type*} {x y : String} (v : α) (rest : List (String × α))
    (hne : y ≠ x) : lookupEnv ((y, v) :: rest) x = lookupEnv rest x := by
  simp [lookupEnv, hne]

/-- Restrict an environment to a deterministic list of variable names. -/
def restrictEnv {α : Type*} (vars : List String) (env : List (String × α)) : List (String × α) :=
  vars.filterMap (fun y ↦ (lookupEnv env y).map (fun v ↦ (y, v)))

/-- Lookup outside the restricted variable list returns `none`. -/
theorem lookupEnv_restrictEnv_of_notMem {α : Type*} {vars : List String}
    {env : List (String × α)} {z : String} (hz : z ∉ vars) :
    lookupEnv (restrictEnv vars env) z = none := by
  induction vars with
  | nil => simp [restrictEnv]
  | cons y ys ih =>
    have hne : y ≠ z := fun h ↦ hz (h ▸ List.mem_cons_self)
    have hzys : z ∉ ys := fun h ↦ hz (List.mem_cons_of_mem y h)
    unfold restrictEnv
    cases hly : lookupEnv env y with
    | none => simpa [restrictEnv, hly] using ih hzys
    | some v =>
      simp only [List.filterMap_cons, hly, Option.map_some, lookupEnv_cons_ne v _ hne]
      exact ih hzys

/-- Lookup inside a duplicate-free restricted variable list matches the original environment. -/
theorem lookupEnv_restrictEnv_of_mem {α : Type*} {vars : List String}
    (hnodup : vars.Nodup) {env : List (String × α)} {z : String} (hz : z ∈ vars) :
    lookupEnv (restrictEnv vars env) z = lookupEnv env z := by
  induction vars with
  | nil => cases hz
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hyys, hys⟩
    by_cases hyz : y = z
    · subst hyz
      unfold restrictEnv
      cases hly : lookupEnv env y with
      | none =>
        simpa [restrictEnv, hly] using lookupEnv_restrictEnv_of_notMem (env := env) hyys
      | some v =>
        simp [hly]
    · have hzys : z ∈ ys := by
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact False.elim (hyz rfl)
        · exact hmem
      unfold restrictEnv
      cases hly : lookupEnv env y with
      | none => simpa [restrictEnv, hly] using ih hys hzys
      | some v =>
        simp only [List.filterMap_cons, hly, Option.map_some, lookupEnv_cons_ne v _ hyz]
        exact ih hys hzys

/-- Restriction depends only on lookups for variables in `vars`. -/
theorem restrictEnv_congr {α : Type*} (vars : List String)
    {env₁ env₂ : List (String × α)}
    (h : ∀ y ∈ vars, lookupEnv env₁ y = lookupEnv env₂ y) :
    restrictEnv vars env₁ = restrictEnv vars env₂ := by
  induction vars with
  | nil => rfl
  | cons y ys ih =>
    have hy : lookupEnv env₁ y = lookupEnv env₂ y := h y List.mem_cons_self
    have hys : restrictEnv ys env₁ = restrictEnv ys env₂ :=
      ih (fun z hz ↦ h z (List.mem_cons_of_mem y hz))
    simp only [restrictEnv, List.filterMap_cons, hy] at hys ⊢
    cases lookupEnv env₂ y <;> simpa [restrictEnv] using hys

/-- Lookup in a zipped association list with duplicate-free keys retrieves the paired element. -/
theorem lookupEnv_zip_getElem {α : Type*} :
    ∀ {xs : List String} {vs : List α},
      xs.Nodup → (hlen : xs.length = vs.length) →
      ∀ (i : ℕ) (hi : i < xs.length),
        lookupEnv (xs.zip vs) xs[i] = some (vs[i]'(hlen ▸ hi))
  | [], _, _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, 0, _ => by simp
  | x :: xs, v :: vs, hnodup, hlen, i + 1, hi => by
      rcases List.nodup_cons.mp hnodup with ⟨hx, hxs⟩
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hne : x ≠ xs[i] := fun h ↦ hx (h ▸ List.getElem_mem hi')
      have hlen' : xs.length = vs.length := Nat.succ.inj hlen
      simp only [List.zip_cons_cons, List.getElem_cons_succ, lookupEnv_cons_ne v _ hne]
      exact lookupEnv_zip_getElem hxs hlen' i hi'

/-- Higher-order runtime values with closures restricting their captured environments to free
variables. -/
inductive HOVal : Type where
  /-- Unit value. -/
  | unit : HOVal
  /-- Integer value. -/
  | int (n : ℤ) : HOVal
  /-- Boolean value. -/
  | bool (b : Bool) : HOVal
  /-- List value. -/
  | list (xs : List HOVal) : HOVal
  /-- Pair value. -/
  | pair (v₁ v₂ : HOVal) : HOVal
  /-- Function closure capturing free variables, parameter, arrow type, and body. -/
  | closure (env : List (String × HOVal)) (x : String) (argTy retTy : Ty) (body : Expr) : HOVal

/-- Evaluation of binary operators on `HOVal`, guarding division against division by zero. -/
def evalBinOpHO : BinOp → HOVal → HOVal → Option HOVal
  | .add, .int a, .int b => some (.int (a + b))
  | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .div, .int a, .int b => if b ≠ 0 then some (.int (a / b)) else none
  | .and, .bool a, .bool b => some (.bool (a && b))
  | .or, .bool a, .bool b => some (.bool (a || b))
  | .eq, .int a, .int b => some (.bool (decide (a = b)))
  | _, _, _ => none

/-- Exact characterization of `evalBinOpHO op v₁ v₂ = some v`. -/
theorem evalBinOpHO_eq_some_iff (op : BinOp) (v₁ v₂ v : HOVal) :
    evalBinOpHO op v₁ v₂ = some v ↔
      (op = .add ∧ ∃ a b : ℤ, v₁ = .int a ∧ v₂ = .int b ∧ v = .int (a + b)) ∨
      (op = .sub ∧ ∃ a b : ℤ, v₁ = .int a ∧ v₂ = .int b ∧ v = .int (a - b)) ∨
      (op = .mul ∧ ∃ a b : ℤ, v₁ = .int a ∧ v₂ = .int b ∧ v = .int (a * b)) ∨
      (op = .div ∧ ∃ a b : ℤ, b ≠ 0 ∧ v₁ = .int a ∧ v₂ = .int b ∧ v = .int (a / b)) ∨
      (op = .and ∧ ∃ a b : Bool, v₁ = .bool a ∧ v₂ = .bool b ∧ v = .bool (a && b)) ∨
      (op = .or ∧ ∃ a b : Bool, v₁ = .bool a ∧ v₂ = .bool b ∧ v = .bool (a || b)) ∨
      (op = .eq ∧ ∃ a b : ℤ, v₁ = .int a ∧ v₂ = .int b ∧ v = .bool (decide (a = b))) := by
  cases op <;> cases v₁ <;> cases v₂ <;> simp [evalBinOpHO, eq_comm]

/-- Equation lemma for `evalBinOpHO .add` on integer values. -/
@[simp]
theorem evalBinOpHO_add (a b : ℤ) :
    evalBinOpHO .add (.int a) (.int b) = some (.int (a + b)) := by
  simp [evalBinOpHO]

/-- Higher-order call-by-value big-step operational semantics `HOEval env e v`. -/
inductive HOEval : List (String × HOVal) → Expr → HOVal → Prop where
  /-- Unit literal evaluation. -/
  | unit (env : List (String × HOVal)) : HOEval env .unit .unit
  /-- Variable lookup. -/
  | var {env : List (String × HOVal)} {x : String} {v : HOVal}
      (h : lookupEnv env x = some v) : HOEval env (.var x) v
  /-- Empty list evaluation. -/
  | nil (env : List (String × HOVal)) (τ : Ty) : HOEval env (.nil τ) (.list [])
  /-- Integer literal evaluation. -/
  | intLit (env : List (String × HOVal)) (n : ℤ) : HOEval env (.intLit n) (.int n)
  /-- Boolean literal evaluation. -/
  | boolLit (env : List (String × HOVal)) (b : Bool) : HOEval env (.boolLit b) (.bool b)
  /-- Pair evaluation. -/
  | pair {env : List (String × HOVal)} {e₁ e₂ : Expr} {v₁ v₂ : HOVal}
      (h₁ : HOEval env e₁ v₁) (h₂ : HOEval env e₂ v₂) :
      HOEval env (.pair e₁ e₂) (.pair v₁ v₂)
  /-- Binary operator evaluation. -/
  | binOp {env : List (String × HOVal)} {op : BinOp} {e₁ e₂ : Expr} {v₁ v₂ v : HOVal}
      (h₁ : HOEval env e₁ v₁) (h₂ : HOEval env e₂ v₂)
      (hop : evalBinOpHO op v₁ v₂ = some v) :
      HOEval env (.binOp op e₁ e₂) v
  /-- List cons evaluation. -/
  | cons {env : List (String × HOVal)} {e₁ e₂ : Expr} {hd : HOVal} {tl : List HOVal}
      (h₁ : HOEval env e₁ hd) (h₂ : HOEval env e₂ (.list tl)) :
      HOEval env (.cons e₁ e₂) (.list (hd :: tl))
  /-- Sequencing evaluation. -/
  | seq {env : List (String × HOVal)} {e₁ e₂ : Expr} {v₁ v₂ : HOVal}
      (h₁ : HOEval env e₁ v₁) (h₂ : HOEval env e₂ v₂) :
      HOEval env (.seq e₁ e₂) v₂
  /-- Let-binding evaluation. -/
  | letIn {env : List (String × HOVal)} {x : String} {τ : Ty} {e₁ e₂ : Expr} {v₁ v₂ : HOVal}
      (h₁ : HOEval env e₁ v₁) (h₂ : HOEval ((x, v₁) :: env) e₂ v₂) :
      HOEval env (.letIn x τ e₁ e₂) v₂
  /-- Pattern match on empty list. -/
  | matchNil {env : List (String × HOVal)} {s nb cb : Expr} {hx hxs : String} {v : HOVal}
      (hs : HOEval env s (.list [])) (hn : HOEval env nb v) :
      HOEval env (.matchList s nb hx hxs cb) v
  /-- Pattern match on cons list. -/
  | matchCons {env : List (String × HOVal)} {s nb cb : Expr} {hx hxs : String}
      {hd v : HOVal} {tl : List HOVal}
      (hs : HOEval env s (.list (hd :: tl)))
      (hc : HOEval ((hxs, .list tl) :: (hx, hd) :: env) cb v) :
      HOEval env (.matchList s nb hx hxs cb) v
  /-- Conditional true branch. -/
  | iteTrue {env : List (String × HOVal)} {c t f : Expr} {v : HOVal}
      (hc : HOEval env c (.bool true)) (ht : HOEval env t v) :
      HOEval env (.ite c t f) v
  /-- Conditional false branch. -/
  | iteFalse {env : List (String × HOVal)} {c t f : Expr} {v : HOVal}
      (hc : HOEval env c (.bool false)) (hf : HOEval env f v) :
      HOEval env (.ite c t f) v
  /-- Lambda evaluation capturing only its free variables. -/
  | lam (env : List (String × HOVal)) (x : String) (τ₁ τ₂ : Ty) (body : Expr) :
      HOEval env (.lam x τ₁ τ₂ body)
        (.closure (restrictEnv (freeVarList (.lam x τ₁ τ₂ body)) env) x τ₁ τ₂ body)
  /-- Function application. -/
  | app {env cenv : List (String × HOVal)} {e₁ e₂ body : Expr} {x : String} {τ₁ τ₂ : Ty}
      {v₂ v : HOVal}
      (h₁ : HOEval env e₁ (.closure cenv x τ₁ τ₂ body))
      (h₂ : HOEval env e₂ v₂)
      (hb : HOEval ((x, v₂) :: cenv) body v) :
      HOEval env (.app e₁ e₂) v

/-- Free-variable coincidence theorem: `HOEval` depends only on the values bound to variables in
`freeVars e`. -/
theorem hoEval_env_congr {env₁ env₂ : List (String × HOVal)} {e : Expr} {v : HOVal}
    (heval : HOEval env₁ e v)
    (hagree : ∀ y ∈ freeVars e, lookupEnv env₁ y = lookupEnv env₂ y) :
    HOEval env₂ e v := by
  induction heval generalizing env₂ with
  | unit => exact .unit env₂
  | @var _ x _ h =>
    have hEq := hagree x (by simp)
    exact .var (hEq ▸ h)
  | nil _ τ => exact .nil env₂ τ
  | intLit _ n => exact .intLit env₂ n
  | boolLit _ b => exact .boolLit env₂ b
  | pair _ _ ih₁ ih₂ =>
    exact .pair
      (ih₁ (fun y hy ↦ hagree y (by simp [hy])))
      (ih₂ (fun y hy ↦ hagree y (by simp [hy])))
  | binOp _ _ hop ih₁ ih₂ =>
    exact .binOp
      (ih₁ (fun y hy ↦ hagree y (by simp [hy])))
      (ih₂ (fun y hy ↦ hagree y (by simp [hy])))
      hop
  | cons _ _ ih₁ ih₂ =>
    exact .cons
      (ih₁ (fun y hy ↦ hagree y (by simp [hy])))
      (ih₂ (fun y hy ↦ hagree y (by simp [hy])))
  | seq _ _ ih₁ ih₂ =>
    exact .seq
      (ih₁ (fun y hy ↦ hagree y (by simp [hy])))
      (ih₂ (fun y hy ↦ hagree y (by simp [hy])))
  | @letIn _ x _ _ _ _ _ _ _ ih₁ ih₂ =>
    refine .letIn
      (ih₁ (fun y hy ↦ hagree y (by simp [hy])))
      (ih₂ (fun y hy ↦ ?_))
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [lookupEnv_cons_ne _ _ (Ne.symm hyx)]
      exact hagree y (by simp [hyx, hy])
  | matchNil _ _ ihs ihn =>
    refine .matchNil
      (ihs (fun y hy ↦ hagree y (by simp [hy])))
      (ihn (fun y hy ↦ hagree y (by simp [hy])))
  | @matchCons _ _ _ _ hx hxs _ _ _ _ _ ihs ihc =>
    refine .matchCons
      (ihs (fun y hy ↦ hagree y (by simp [hy])))
      (ihc (fun y hy ↦ ?_))
    by_cases hy2 : y = hxs
    · subst hy2; simp
    · simp only [lookupEnv_cons_ne _ _ (Ne.symm hy2)]
      by_cases hy1 : y = hx
      · subst hy1; simp
      · simp only [lookupEnv_cons_ne _ _ (Ne.symm hy1)]
        exact hagree y (by simp [hy1, hy2, hy])
  | iteTrue _ _ ihc iht =>
    exact .iteTrue
      (ihc (fun y hy ↦ hagree y (by simp [hy])))
      (iht (fun y hy ↦ hagree y (by simp [hy])))
  | iteFalse _ _ ihc ihf =>
    exact .iteFalse
      (ihc (fun y hy ↦ hagree y (by simp [hy])))
      (ihf (fun y hy ↦ hagree y (by simp [hy])))
  | lam env x τ₁ τ₂ body =>
    have hrest : restrictEnv (freeVarList (.lam x τ₁ τ₂ body)) env =
        restrictEnv (freeVarList (.lam x τ₁ τ₂ body)) env₂ :=
      restrictEnv_congr _ (fun y hy ↦ hagree y ((mem_freeVarList_iff _ y).mp hy))
    rw [hrest]
    exact .lam env₂ x τ₁ τ₂ body
  | app _ _ hb ih₁ ih₂ _ =>
    exact .app
      (ih₁ (fun y hy ↦ hagree y (by simp [hy])))
      (ih₂ (fun y hy ↦ hagree y (by simp [hy])))
      hb

/-- Runtime value typing `ValHasType v τ` for higher-order values. -/
inductive ValHasType : HOVal → Ty → Prop where
  /-- Unit value has type `unit`. -/
  | unit : ValHasType .unit .unit
  /-- Integer value has type `int`. -/
  | int (n : ℤ) : ValHasType (.int n) .int
  /-- Boolean value has type `bool`. -/
  | bool (b : Bool) : ValHasType (.bool b) .bool
  /-- List value typing. -/
  | list {xs : List HOVal} {τ : Ty} (h : ∀ v ∈ xs, ValHasType v τ) :
      ValHasType (.list xs) (.list τ)
  /-- Pair value typing. -/
  | pair {v₁ v₂ : HOVal} {τ₁ τ₂ : Ty} (h₁ : ValHasType v₁ τ₁) (h₂ : ValHasType v₂ τ₂) :
      ValHasType (.pair v₁ v₂) (.prod τ₁ τ₂)
  /-- Closure value typing (strictly positive formulation without nested `Exists`). -/
  | closure {Γ : VarTypeEnv} {cenv : List (String × HOVal)} {x : String} {τ₁ τ₂ : Ty}
      {body : Expr}
      (hb : HasType (Γ.push x τ₁) body τ₂)
      (hdom : ∀ y ∈ freeVars (.lam x τ₁ τ₂ body), ∃ σ hv,
        Γ.top y = some σ ∧ lookupEnv cenv y = some hv)
      (henv : ∀ y ∈ freeVars (.lam x τ₁ τ₂ body), ∀ σ hv,
        Γ.top y = some σ → lookupEnv cenv y = some hv → ValHasType hv σ) :
      ValHasType (.closure cenv x τ₁ τ₂ body) (.arrow τ₁ τ₂)

/-- Type preservation for `HOEval`. -/
theorem hoEval_preservation {Γ : VarTypeEnv} {env : List (String × HOVal)} {e : Expr}
    {τ : Ty} {v : HOVal}
    (ht : HasType Γ e τ) (heval : HOEval env e v)
    (henv : ∀ y ∈ freeVars e, ∀ σ, Γ.top y = some σ →
      ∃ hv, lookupEnv env y = some hv ∧ ValHasType hv σ) :
    ValHasType v τ := by
  induction heval generalizing Γ τ with
  | unit => cases ht; exact .unit
  | @var _ x _ h =>
    cases ht with
    | var htop =>
      rcases henv x (by simp) _ htop with ⟨hv, hlk, hvt⟩
      rw [h] at hlk
      injection hlk with heq
      exact heq ▸ hvt
  | nil _ _ => cases ht; exact .list (fun _ hv ↦ nomatch hv)
  | intLit _ n => cases ht; exact .int n
  | boolLit _ b => cases ht; exact .bool b
  | pair _ _ ih₁ ih₂ =>
    cases ht with
    | pair h₁ h₂ =>
      exact .pair
        (ih₁ h₁ (fun y hy ↦ henv y (by simp [hy])))
        (ih₂ h₂ (fun y hy ↦ henv y (by simp [hy])))
  | @binOp _ op _ _ _ _ _ _ _ hop ih₁ ih₂ =>
    cases ht with
    | binOp h₁ h₂ =>
      have hv₁ := ih₁ h₁ (fun y hy ↦ henv y (by simp [hy]))
      have hv₂ := ih₂ h₂ (fun y hy ↦ henv y (by simp [hy]))
      cases op <;> cases hv₁ <;> cases hv₂ <;> simp only [evalBinOpHO] at hop
      · injection hop with h; subst h; exact .int _
      · injection hop with h; subst h; exact .int _
      · injection hop with h; subst h; exact .int _
      · split_ifs at hop
        injection hop with h; subst h; exact .int _
      · injection hop with h; subst h; exact .bool _
      · injection hop with h; subst h; exact .bool _
      · injection hop with h; subst h; exact .bool _
  | cons _ _ ih₁ ih₂ =>
    cases ht with
    | cons h₁ h₂ =>
      have hv₁ := ih₁ h₁ (fun y hy ↦ henv y (by simp [hy]))
      have hv₂ := ih₂ h₂ (fun y hy ↦ henv y (by simp [hy]))
      cases hv₂ with
      | list hxs =>
        refine .list (fun u hu ↦ ?_)
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact hv₁
        · exact hxs u hmem
  | seq _ _ _ ih₂ =>
    cases ht with
    | seq _ h₂ =>
      exact ih₂ h₂ (fun y hy ↦ henv y (by simp [hy]))
  | @letIn _ x _ _ _ _ _ _ _ ih₁ ih₂ =>
    cases ht with
    | letIn h₁ h₂ =>
      have hv₁ := ih₁ h₁ (fun y hy ↦ henv y (by simp [hy]))
      refine ih₂ h₂ (fun y hy σ hσ ↦ ?_)
      by_cases hyx : y = x
      · subst hyx
        simp only [VarTypeEnv.top_push_self, Option.some.injEq] at hσ
        subst hσ
        exact ⟨_, by simp, hv₁⟩
      · rw [VarTypeEnv.top_push_ne _ _ hyx] at hσ
        rcases henv y (by simp [hyx, hy]) σ hσ with ⟨hv, hlk, hvt⟩
        exact ⟨hv, by simp [lookupEnv_cons_ne _ _ (Ne.symm hyx), hlk], hvt⟩
  | matchNil _ _ _ ihn =>
    cases ht with
    | matchList _ hn _ =>
      exact ihn hn (fun y hy ↦ henv y (by simp [hy]))
  | @matchCons _ _ _ _ hx hxs hd _ tl _ _ ihs ihc =>
    cases ht with
    | matchList hs _ hc =>
      have hvs := ihs hs (fun y hy ↦ henv y (by simp [hy]))
      cases hvs with
      | list hall =>
        have hhd : ValHasType hd _ := hall hd List.mem_cons_self
        have htl : ValHasType (.list tl) _ :=
          .list (fun u hu ↦ hall u (List.mem_cons_of_mem hd hu))
        refine ihc hc (fun y hy σ hσ ↦ ?_)
        by_cases hy2 : y = hxs
        · subst hy2
          simp only [VarTypeEnv.top_push_self, Option.some.injEq] at hσ
          subst hσ
          exact ⟨_, by simp, htl⟩
        · rw [VarTypeEnv.top_push_ne _ _ hy2] at hσ
          by_cases hy1 : y = hx
          · subst hy1
            simp only [VarTypeEnv.top_push_self, Option.some.injEq] at hσ
            subst hσ
            exact ⟨_, by simp [lookupEnv_cons_ne _ _ (Ne.symm hy2)], hhd⟩
          · rw [VarTypeEnv.top_push_ne _ _ hy1] at hσ
            rcases henv y (by simp [hy1, hy2, hy]) σ hσ with ⟨hv, hlk, hvt⟩
            exact ⟨hv, by
              simp [lookupEnv_cons_ne _ _ (Ne.symm hy2), lookupEnv_cons_ne _ _ (Ne.symm hy1), hlk],
              hvt⟩
  | iteTrue _ _ _ iht =>
    cases ht with
    | ite _ ht' _ =>
      exact iht ht' (fun y hy ↦ henv y (by simp [hy]))
  | iteFalse _ _ _ ihf =>
    cases ht with
    | ite _ _ hf' =>
      exact ihf hf' (fun y hy ↦ henv y (by simp [hy]))
  | lam env x τ₁ τ₂ body =>
    cases ht with
    | lam hb =>
      refine .closure hb (fun y hy ↦ ?_) (fun y hy σ hv hσ hlk ↦ ?_)
      · rcases hasType_freeVar_bound (.lam hb) y hy with ⟨σ, hσ⟩
        rcases henv y hy σ hσ with ⟨hv, hlk, _⟩
        have hmem : y ∈ freeVarList (.lam x τ₁ τ₂ body) := (mem_freeVarList_iff _ y).mpr hy
        refine ⟨σ, hv, hσ, ?_⟩
        rw [lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) hmem, hlk]
      · rcases henv y hy σ hσ with ⟨hv', hlk', hvt⟩
        have hmem : y ∈ freeVarList (.lam x τ₁ τ₂ body) := (mem_freeVarList_iff _ y).mpr hy
        rw [lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) hmem, hlk'] at hlk
        injection hlk with heq
        exact heq ▸ hvt
  | @app _ _ _ _ body x τ₁ τ₂ _ _ _ _ _ ih₁ ih₂ ihb =>
    cases ht with
    | app h₁ h₂ =>
      have hv₁ := ih₁ h₁ (fun y hy ↦ henv y (by simp [hy]))
      have hv₂ := ih₂ h₂ (fun y hy ↦ henv y (by simp [hy]))
      cases hv₁ with
      | closure hb hdom hcenv =>
        refine ihb hb (fun y hy σ hσ ↦ ?_)
        by_cases hyx : y = x
        · subst hyx
          simp only [VarTypeEnv.top_push_self, Option.some.injEq] at hσ
          subst hσ
          exact ⟨_, by simp, hv₂⟩
        · rw [VarTypeEnv.top_push_ne _ _ hyx] at hσ
          have hyfv : y ∈ freeVars (.lam x τ₁ τ₂ body) := by simp [hyx, hy]
          rcases hdom y hyfv with ⟨σ', hv, htop, hlk⟩
          rw [hσ] at htop
          injection htop with heq
          subst heq
          exact ⟨hv, by simp [lookupEnv_cons_ne _ _ (Ne.symm hyx), hlk],
            hcenv y hyfv σ hv hσ hlk⟩

end Papers.arxiv_2011_14044
