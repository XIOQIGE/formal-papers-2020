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

public import Mathlib.Data.Set.Defs
public import Papers.arxiv_2010_05812.Bridge
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Image
import Mathlib.Logic.Function.Basic

/-!
# Syntax and Semantics of Assertion Formulas, Specification Statements, and Commands

This module formalizes Section 5.1 (`main.tex:1110-1168`) of Gidon Ernst, "A Complete Approach to
Loop Verification with Invariants and Summaries" (`arXiv:2010.05812`): syntactic state and
relational formulas with `old` references, vector renaming and substitution, specification
statements `xs:[P, Q]` (Definition `def:spec`, `main.tex:1152-1161`), derived `assert`/`assume`/
`havoc` commands (`main.tex:1140-1149`), and frame/independence properties of commands.

## Main definitions

- `Papers.arxiv_2010_05812.seqSem`: relational sequential composition of commands on `Outcome S`.
- `Papers.arxiv_2010_05812.VarRef`: current (`cur`) and pre-state (`old`) variable references.
- `Papers.arxiv_2010_05812.Form`, `Papers.arxiv_2010_05812.StateForm`, and
  `Papers.arxiv_2010_05812.RelForm`: syntactic assertion formulas separating syntax from
  semantics (`main.tex:1113-1133`), with free variables `Form.fv`, renaming `Form.mapVars`,
  vector equality `vecEq`, and `old`-variable substitution `substOld`.
- `Papers.arxiv_2010_05812.SpecSem`: relational semantics of specification statements
  `xs:[P, Q]` (Definition `def:spec`, `main.tex:1152-1161`).
- `Papers.arxiv_2010_05812.Cmd` and `Papers.arxiv_2010_05812.Cmd.sem`: syntactic imperative
  command language (`skip`, `assign`, `spec`, `seq`, `ite`, `whileLoop`) together with derived
  `Cmd.assert`, `Cmd.assume`, and `Cmd.havoc` (`main.tex:1140-1149`).

## Main results

- `Papers.arxiv_2010_05812.eval_substOld` and `Papers.arxiv_2010_05812.eval_renameVec`:
  semantic substitution theorems for `Q[old(xs) ↦ xs₀]` and `P[xs ↦ xs₀]`.
- `Papers.arxiv_2010_05812.exists_updateVec_iff`: equivalence between explicit vector update
  `s(xs ↦ a)` and agreement outside `Set.range xs`.
- `Papers.arxiv_2010_05812.assert_sem_iff`, `Papers.arxiv_2010_05812.assume_sem_iff`, and
  `Papers.arxiv_2010_05812.havoc_sem_iff`: semantic characterizations of `assert`, `assume`,
  and `havoc` as special cases of specification statements (`main.tex:1140-1149`).
- `Papers.arxiv_2010_05812.Cmd.sem_no_brk`, `Papers.arxiv_2010_05812.Cmd.sem_modVars`,
  `Papers.arxiv_2010_05812.Cmd.sem_indep_err`, and `Papers.arxiv_2010_05812.Cmd.sem_indep_ok`:
  structural absence of `break`, frame preservation, and unused-variable independence.
-/

public section

namespace Papers.arxiv_2010_05812

universe u v

/-- Relational sequential composition `C₁ ; C₂` on `Outcome S`: errors and `break`s from `C₁`
short-circuit, while regular outcomes feed into `C₂`. -/
inductive seqSem {S : Type u} (C₁ C₂ : S → Outcome S → Prop) : S → Outcome S → Prop where
  /-- Error short-circuit from the first command. -/
  | err {s : S} (h₁ : C₁ s .err) : seqSem C₁ C₂ s .err
  /-- Early `break` short-circuit from the first command. -/
  | brk {s s' : S} (h₁ : C₁ s (.brk s')) : seqSem C₁ C₂ s (.brk s')
  /-- Normal composition when the first command yields a regular state `s'`. -/
  | step {s s' : S} {o : Outcome S} (h₁ : C₁ s (.ok s')) (h₂ : C₂ s' o) : seqSem C₁ C₂ s o

section Formulas

variable {V : Type u} {D : Type v}

/-- Variable reference inside a relational formula (`main.tex:1129-1132`): either a current-state
variable `cur v` or a pre-state reference `old v`. -/
inductive VarRef (V : Type u) : Type u where
  /-- Reference to the current (post-state) value of variable `v`. -/
  | cur (v : V)
  /-- Reference to the pre-state value `old(v)` of variable `v`. -/
  | old (v : V)
  deriving DecidableEq

/-- Underlying program variable of a `VarRef`. -/
def VarRef.var : VarRef V → V
  | .cur v => v
  | .old v => v

@[simp]
theorem VarRef.var_cur (v : V) : (VarRef.cur v).var = v := by rfl

@[simp]
theorem VarRef.var_old (v : V) : (VarRef.old v).var = v := by rfl

/-- Evaluation of a `VarRef` in a pair of states `(s, s')` where `old v` reads `s v` and `cur v`
reads `s' v` (`main.tex:1131-1132`). -/
def VarRef.evalState (s s' : V → D) : VarRef V → D
  | .cur v => s' v
  | .old v => s v

@[simp]
theorem VarRef.evalState_cur (s s' : V → D) (v : V) :
    VarRef.evalState s s' (.cur v) = s' v := by rfl

@[simp]
theorem VarRef.evalState_old (s s' : V → D) (v : V) :
    VarRef.evalState s s' (.old v) = s v := by rfl

/-- Syntactic assertion formulas over variable identifiers `α` and value domain `D`
(`main.tex:1113-1120`), supporting constants, equality, arbitrary finitary domain predicates, and
propositional connectives. -/
inductive Form (α : Type u) (D : Type v) : Type (max u v) where
  /-- Logical truth `true`. -/
  | tt
  /-- Logical falsehood `false`. -/
  | ff
  /-- Syntactic equality between two variable references `a = b`. -/
  | eq (a b : α)
  /-- Atomic `k`-ary predicate over values of variables `args`. -/
  | pred {k : ℕ} (P : (Fin k → D) → Prop) (args : Fin k → α)
  /-- Logical negation `¬ φ`. -/
  | not (φ : Form α D)
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Form α D)
  /-- Logical disjunction `φ ∨ ψ`. -/
  | or (φ ψ : Form α D)
  /-- Logical implication `φ → ψ`. -/
  | imp (φ ψ : Form α D)

/-- Single-state assertion formulas over variables `V` and values `D`. -/
public abbrev StateForm (V : Type u) (D : Type v) : Type (max u v) := Form V D

/-- Relational (two-state) assertion formulas over current and `old` variables. -/
public abbrev RelForm (V : Type u) (D : Type v) : Type (max u v) := Form (VarRef V) D

/-- Evaluation `⟦φ⟧(σ)` of a formula in an assignment `σ : α → D`. -/
def Form.eval {α : Type u} : Form α D → (α → D) → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .eq a b, σ => σ a = σ b
  | .pred P args, σ => P (fun k ↦ σ (args k))
  | .not φ, σ => ¬ φ.eval σ
  | .and φ ψ, σ => φ.eval σ ∧ ψ.eval σ
  | .or φ ψ, σ => φ.eval σ ∨ ψ.eval σ
  | .imp φ ψ, σ => φ.eval σ → ψ.eval σ

@[simp]
theorem Form.eval_tt {α : Type u} (σ : α → D) : (Form.tt : Form α D).eval σ ↔ True := by rfl

@[simp]
theorem Form.eval_ff {α : Type u} (σ : α → D) : (Form.ff : Form α D).eval σ ↔ False := by rfl

@[simp]
theorem Form.eval_eq {α : Type u} (a b : α) (σ : α → D) :
    (Form.eq a b : Form α D).eval σ ↔ σ a = σ b := by rfl

@[simp]
theorem Form.eval_pred {α : Type u} {k : ℕ} (P : (Fin k → D) → Prop) (args : Fin k → α)
    (σ : α → D) : (Form.pred P args).eval σ ↔ P (fun j ↦ σ (args j)) := by rfl

@[simp]
theorem Form.eval_not {α : Type u} (φ : Form α D) (σ : α → D) :
    φ.not.eval σ ↔ ¬ φ.eval σ := by rfl

@[simp]
theorem Form.eval_and {α : Type u} (φ ψ : Form α D) (σ : α → D) :
    (φ.and ψ).eval σ ↔ φ.eval σ ∧ ψ.eval σ := by rfl

@[simp]
theorem Form.eval_or {α : Type u} (φ ψ : Form α D) (σ : α → D) :
    (φ.or ψ).eval σ ↔ φ.eval σ ∨ ψ.eval σ := by rfl

@[simp]
theorem Form.eval_imp {α : Type u} (φ ψ : Form α D) (σ : α → D) :
    (φ.imp ψ).eval σ ↔ (φ.eval σ → ψ.eval σ) := by rfl

/-- Two-state evaluation `⟦Q⟧(s, s')` of a relational formula `Q` (`main.tex:1131-1132`). -/
def RelForm.evalRel (Q : RelForm V D) (s s' : V → D) : Prop :=
  Q.eval (VarRef.evalState s s')

/-- Unpacked characterization of `RelForm.evalRel`. -/
theorem RelForm.evalRel_iff (Q : RelForm V D) (s s' : V → D) :
    Q.evalRel s s' ↔ Q.eval (VarRef.evalState s s') := by
  rfl

/-- Set of variable references occurring syntactically in a formula. -/
def Form.fv {α : Type u} : Form α D → Set α
  | .tt => ∅
  | .ff => ∅
  | .eq a b => {a, b}
  | .pred _ args => Set.range args
  | .not φ => φ.fv
  | .and φ ψ => φ.fv ∪ ψ.fv
  | .or φ ψ => φ.fv ∪ ψ.fv
  | .imp φ ψ => φ.fv ∪ ψ.fv

@[simp]
theorem Form.fv_tt {α : Type u} : (Form.tt : Form α D).fv = ∅ := by rfl

@[simp]
theorem Form.fv_ff {α : Type u} : (Form.ff : Form α D).fv = ∅ := by rfl

@[simp]
theorem Form.fv_eq {α : Type u} (a b : α) : (Form.eq a b : Form α D).fv = {a, b} := by rfl

@[simp]
theorem Form.fv_pred {α : Type u} {k : ℕ} (P : (Fin k → D) → Prop) (args : Fin k → α) :
    (Form.pred P args).fv = Set.range args := by rfl

@[simp]
theorem Form.fv_not {α : Type u} (φ : Form α D) : φ.not.fv = φ.fv := by rfl

@[simp]
theorem Form.fv_and {α : Type u} (φ ψ : Form α D) : (φ.and ψ).fv = φ.fv ∪ ψ.fv := by rfl

@[simp]
theorem Form.fv_or {α : Type u} (φ ψ : Form α D) : (φ.or ψ).fv = φ.fv ∪ ψ.fv := by rfl

@[simp]
theorem Form.fv_imp {α : Type u} (φ ψ : Form α D) : (φ.imp ψ).fv = φ.fv ∪ ψ.fv := by rfl

/-- Underlying program variables referenced (either current or `old`) in a relational formula. -/
def RelForm.usedVars (Q : RelForm V D) : Set V :=
  VarRef.var '' Q.fv

/-- Characterization of `RelForm.usedVars`. -/
theorem RelForm.usedVars_eq (Q : RelForm V D) : Q.usedVars = VarRef.var '' Q.fv := by rfl

/-- Syntactic variable renaming `φ[f]` replacing each variable reference `a` by `f a`
(`main.tex:1118`). -/
def Form.mapVars {α β : Type u} (f : α → β) : Form α D → Form β D
  | .tt => .tt
  | .ff => .ff
  | .eq a b => .eq (f a) (f b)
  | .pred P args => .pred P (fun k ↦ f (args k))
  | .not φ => .not (φ.mapVars f)
  | .and φ ψ => .and (φ.mapVars f) (ψ.mapVars f)
  | .or φ ψ => .or (φ.mapVars f) (ψ.mapVars f)
  | .imp φ ψ => .imp (φ.mapVars f) (ψ.mapVars f)

/-- Free variables of a renamed formula equal the image of its free variables. -/
theorem Form.fv_mapVars {α β : Type u} (f : α → β) (φ : Form α D) :
    (φ.mapVars f).fv = f '' φ.fv := by
  induction φ with
  | tt => simp only [Form.mapVars, Form.fv_tt, Set.image_empty]
  | ff => simp only [Form.mapVars, Form.fv_ff, Set.image_empty]
  | eq a b =>
    ext y
    simp only [Form.mapVars, Form.fv_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
    · rintro ⟨x, (rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  | pred _ args =>
    ext y
    simp only [Form.mapVars, Form.fv_pred, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨args k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
  | not _ ih => simp only [Form.mapVars, Form.fv_not, ih]
  | and _ _ ih₁ ih₂ => simp only [Form.mapVars, Form.fv_and, ih₁, ih₂, Set.image_union]
  | or _ _ ih₁ ih₂ => simp only [Form.mapVars, Form.fv_or, ih₁, ih₂, Set.image_union]
  | imp _ _ ih₁ ih₂ => simp only [Form.mapVars, Form.fv_imp, ih₁, ih₂, Set.image_union]

/-- Substitution lemma for syntactic renaming `Form.mapVars`. -/
theorem Form.eval_mapVars {α β : Type u} (f : α → β) (φ : Form α D) (σ : β → D) :
    (φ.mapVars f).eval σ ↔ φ.eval (σ ∘ f) := by
  induction φ with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | eq _ _ => exact Iff.rfl
  | pred _ _ => exact Iff.rfl
  | not _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂

/-- Coincidence lemma: evaluating a formula depends only on its syntactic free variables. -/
theorem Form.eval_congr {α : Type u} {φ : Form α D} {σ₁ σ₂ : α → D}
    (h : ∀ a ∈ φ.fv, σ₁ a = σ₂ a) : φ.eval σ₁ ↔ φ.eval σ₂ := by
  induction φ with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | eq a b =>
    have ha : σ₁ a = σ₂ a := h a (Or.inl rfl)
    have hb : σ₁ b = σ₂ b := h b (Or.inr rfl)
    simp only [Form.eval_eq, ha, hb]
  | pred P args =>
    have hargs : (fun k ↦ σ₁ (args k)) = (fun k ↦ σ₂ (args k)) :=
      funext fun k ↦ h (args k) ⟨k, rfl⟩
    simp only [Form.eval_pred, hargs]
  | not _ ih => exact not_congr (ih h)
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ fun a ha ↦ h a (Or.inl ha)) (ih₂ fun a ha ↦ h a (Or.inr ha))
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ fun a ha ↦ h a (Or.inl ha)) (ih₂ fun a ha ↦ h a (Or.inr ha))
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ fun a ha ↦ h a (Or.inl ha)) (ih₂ fun a ha ↦ h a (Or.inr ha))

/-- Coincidence lemma for relational formulas `RelForm`. -/
theorem RelForm.evalRel_congr {Q : RelForm V D} {s₁ s₂ s₁' s₂' : V → D}
    (h : ∀ v ∈ Q.usedVars, s₁ v = s₂ v ∧ s₁' v = s₂' v) :
    Q.evalRel s₁ s₁' ↔ Q.evalRel s₂ s₂' := by
  apply Form.eval_congr
  intro r hr
  have hv : r.var ∈ Q.usedVars := ⟨r, hr, rfl⟩
  cases r with
  | cur v => exact (h v hv).2
  | old v => exact (h v hv).1

/-- Syntactic conjunction `xs = xs₀` asserting pointwise equality between two variable vectors
(`main.tex:1196-1205`). -/
def vecEq {n : ℕ} (xs xs₀ : Fin n → V) : StateForm V D :=
  (List.finRange n).foldr (fun k acc ↦ Form.and (Form.eq (xs k) (xs₀ k)) acc) Form.tt

private theorem vecEq_foldr_eval {n : ℕ} (xs xs₀ : Fin n → V) (s : V → D) (l : List (Fin n)) :
    (l.foldr (fun k acc ↦ Form.and (Form.eq (xs k) (xs₀ k)) acc) (Form.tt : StateForm V D)).eval s
      ↔ ∀ k ∈ l, s (xs k) = s (xs₀ k) := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, Form.eval_tt, List.not_mem_nil, false_implies, implies_true]
  | cons a t ih =>
    simp only [List.foldr_cons, Form.eval_and, Form.eval_eq, ih, List.mem_cons, forall_eq_or_imp]

/-- Semantic evaluation of `vecEq xs xs₀`: pointwise equality `∀ k, s (xs k) = s (xs₀ k)`. -/
theorem vecEq_eval {n : ℕ} (xs xs₀ : Fin n → V) (s : V → D) :
    (vecEq (D := D) xs xs₀).eval s ↔ ∀ k, s (xs k) = s (xs₀ k) := by
  unfold vecEq
  rw [vecEq_foldr_eval]
  constructor
  · intro h k
    exact h k (List.mem_finRange k)
  · intro h k _
    exact h k

/-- Pointwise vector renaming map sending `xs k` to `xs₀ k` and fixing all variables outside
`Set.range xs`. -/
def renameVar [DecidableEq V] {n : ℕ} (xs xs₀ : Fin n → V) (v : V) : V :=
  match (List.finRange n).find? (fun k ↦ decide (xs k = v)) with
  | some k => xs₀ k
  | none => v

/-- For injective `xs`, `renameVar xs xs₀` maps `xs k` to `xs₀ k`. -/
theorem renameVar_apply_eq [DecidableEq V] {n : ℕ} {xs xs₀ : Fin n → V}
    (hxs : Function.Injective xs) (k : Fin n) :
    renameVar xs xs₀ (xs k) = xs₀ k := by
  unfold renameVar
  cases hfind : (List.finRange n).find? (fun j ↦ decide (xs j = xs k)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind k (List.mem_finRange k)
    simp only [decide_true] at hnone
    exact False.elim (hnone trivial)
  | some j =>
    have hj := List.find?_some hfind
    simp only [decide_eq_true_eq] at hj
    rw [hxs hj]

/-- For variables outside `Set.range xs`, `renameVar xs xs₀` acts as the identity. -/
theorem renameVar_apply_not_mem [DecidableEq V] {n : ℕ} {xs xs₀ : Fin n → V} {v : V}
    (hv : v ∉ Set.range xs) : renameVar xs xs₀ v = v := by
  unfold renameVar
  cases hfind : (List.finRange n).find? (fun j ↦ decide (xs j = v)) with
  | none => rfl
  | some j =>
    have hj := List.find?_some hfind
    simp only [decide_eq_true_eq] at hj
    exact False.elim (hv ⟨j, hj⟩)

/-- Every value of `renameVar xs xs₀ v` is either `v` itself or lies in `Set.range xs₀`. -/
theorem renameVar_mem_or_eq [DecidableEq V] {n : ℕ} (xs xs₀ : Fin n → V) (v : V) :
    renameVar xs xs₀ v = v ∨ renameVar xs xs₀ v ∈ Set.range xs₀ := by
  unfold renameVar
  cases (List.finRange n).find? (fun j ↦ decide (xs j = v)) with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨j, rfl⟩

/-- Syntactic substitution `Q[old(xs) ↦ xs₀]` turning a relational formula into a single-state
formula (`main.tex:1176, 1198, 1203, 1206`). -/
def substOld [DecidableEq V] {n : ℕ} (xs xs₀ : Fin n → V) (Q : RelForm V D) : StateForm V D :=
  Q.mapVars fun
    | .cur v => v
    | .old v => renameVar xs xs₀ v

/-- Syntactic renaming `P[xs ↦ xs₀]` of a single-state formula (`main.tex:1118, 1181`). -/
def renameVec [DecidableEq V] {n : ℕ} (xs xs₀ : Fin n → V) (P : StateForm V D) : StateForm V D :=
  P.mapVars (renameVar xs xs₀)

/-- Direct semantic evaluation of `substOld xs xs₀ Q` in a single state `s`. -/
theorem eval_substOld_state [DecidableEq V] {n : ℕ} (xs xs₀ : Fin n → V) (Q : RelForm V D)
    (s : V → D) :
    (substOld xs xs₀ Q).eval s ↔ Q.evalRel (fun v ↦ s (renameVar xs xs₀ v)) s := by
  unfold substOld RelForm.evalRel
  rw [Form.eval_mapVars]
  have hfun : (s ∘ fun r : VarRef V ↦ match r with
      | .cur v => v
      | .old v => renameVar xs xs₀ v) = VarRef.evalState (fun v ↦ s (renameVar xs xs₀ v)) s := by
    funext r
    cases r <;> rfl
  rw [hfun]

/-- Free variables of `substOld xs xs₀ Q` are contained in `Q.usedVars ∪ Set.range xs₀`. -/
theorem substOld_fv_subset [DecidableEq V] {n : ℕ} (xs xs₀ : Fin n → V) (Q : RelForm V D) :
    (substOld xs xs₀ Q).fv ⊆ Q.usedVars ∪ Set.range xs₀ := by
  unfold substOld
  rw [Form.fv_mapVars]
  rintro v ⟨r, hr, rfl⟩
  cases r with
  | cur w => exact Or.inl ⟨.cur w, hr, rfl⟩
  | old w =>
    dsimp only
    rcases renameVar_mem_or_eq xs xs₀ w with heq | hmem
    · rw [heq]
      exact Or.inl ⟨.old w, hr, rfl⟩
    · exact Or.inr hmem

/-- Core semantic substitution theorem for `substOld`: if `s'` agrees with `s` outside `xs`,
`xs` and `xs₀` are disjoint, and `s` satisfies `xs = xs₀`, then evaluating `Q[old(xs) ↦ xs₀]` in
`s'` is equivalent to evaluating `Q` on `(s, s')`. -/
theorem eval_substOld [DecidableEq V] {n : ℕ} {xs xs₀ : Fin n → V} {Q : RelForm V D}
    {s s' : V → D} (hxs : Function.Injective xs) (hdisj : Disjoint (Set.range xs) (Set.range xs₀))
    (heq : ∀ k, s (xs k) = s (xs₀ k)) (hframe : ∀ v, v ∉ Set.range xs → s' v = s v) :
    (substOld xs xs₀ Q).eval s' ↔ Q.evalRel s s' := by
  rw [eval_substOld_state]
  have hfun : (fun v ↦ s' (renameVar xs xs₀ v)) = s := by
    funext v
    classical
    by_cases hv : v ∈ Set.range xs
    · rcases hv with ⟨k, rfl⟩
      rw [renameVar_apply_eq hxs k]
      have hnot : xs₀ k ∉ Set.range xs := fun hmem ↦
        Set.disjoint_left.mp hdisj hmem ⟨k, rfl⟩
      rw [hframe (xs₀ k) hnot, heq k]
    · rw [renameVar_apply_not_mem hv, hframe v hv]
  rw [hfun]

/-- Core semantic renaming theorem for `renameVec` (justifying `main.tex:1181`). -/
theorem eval_renameVec [DecidableEq V] {n : ℕ} {xs xs₀ : Fin n → V} {P : StateForm V D}
    {s s' : V → D} (hxs : Function.Injective xs) (hdisj : Disjoint (Set.range xs) (Set.range xs₀))
    (heq : ∀ k, s (xs k) = s (xs₀ k)) (hframe : ∀ v, v ∉ Set.range xs → s' v = s v) :
    (renameVec xs xs₀ P).eval s' ↔ P.eval s := by
  unfold renameVec
  rw [Form.eval_mapVars]
  have hfun : s' ∘ renameVar xs xs₀ = s := by
    funext v
    change s' (renameVar xs xs₀ v) = s v
    classical
    by_cases hv : v ∈ Set.range xs
    · rcases hv with ⟨k, rfl⟩
      rw [renameVar_apply_eq hxs k]
      have hnot : xs₀ k ∉ Set.range xs := fun hmem ↦
        Set.disjoint_left.mp hdisj hmem ⟨k, rfl⟩
      rw [hframe (xs₀ k) hnot, heq k]
    · rw [renameVar_apply_not_mem hv, hframe v hv]
  rw [hfun]

end Formulas

section CommandsAndSemantics

variable {V : Type u} {D : Type v}

/-- Simultaneous state update `s(xs ↦ a)` overwriting each `xs k` with `a k` (`main.tex:1158`). -/
def updateVec [DecidableEq V] {n : ℕ} (s : V → D) (xs : Fin n → V) (a : Fin n → D) (v : V) : D :=
  match (List.finRange n).find? (fun k ↦ decide (xs k = v)) with
  | some k => a k
  | none => s v

/-- Updating `s` on a variable vector `xs` with arbitrary values `a` characterizes exact agreement
outside `Set.range xs` (`main.tex:1158`). -/
theorem exists_updateVec_iff [DecidableEq V] {n : ℕ} {xs : Fin n → V} (s s' : V → D) :
    (∃ a : Fin n → D, s' = updateVec s xs a) ↔ ∀ v, v ∉ Set.range xs → s' v = s v := by
  constructor
  · rintro ⟨a, rfl⟩ v hv
    unfold updateVec
    cases hfind : (List.finRange n).find? (fun j ↦ decide (xs j = v)) with
    | none => rfl
    | some j =>
      have hj := List.find?_some hfind
      simp only [decide_eq_true_eq] at hj
      exact False.elim (hv ⟨j, hj⟩)
  · intro hframe
    refine ⟨fun k ↦ s' (xs k), ?_⟩
    funext v
    unfold updateVec
    cases hfind : (List.finRange n).find? (fun j ↦ decide (xs j = v)) with
    | none =>
      have hv : v ∉ Set.range xs := by
        rintro ⟨k, rfl⟩
        have hnone := List.find?_eq_none.mp hfind k (List.mem_finRange k)
        simp only [decide_true] at hnone
        exact hnone trivial
      exact hframe v hv
    | some j =>
      have hj := List.find?_some hfind
      simp only [decide_eq_true_eq] at hj
      dsimp only
      rw [hj]

/-- Semantics `⟦xs:[P, Q]⟧` of a specification statement (Definition `def:spec`,
`main.tex:1152-1161`). -/
inductive SpecSem {n : ℕ} (xs : Fin n → V) (P : StateForm V D) (Q : RelForm V D) :
    (V → D) → Outcome (V → D) → Prop where
  /-- Violated precondition yields runtime error `err` (`main.tex:1156`). -/
  | err {s : V → D} (hnP : ¬ P.eval s) : SpecSem xs P Q s .err
  /-- Satisfied precondition permits any successor state agreeing outside `xs` and satisfying
  `Q(s, s')` (`main.tex:1158`). -/
  | ok {s s' : V → D} (hP : P.eval s) (hframe : ∀ v, v ∉ Set.range xs → s' v = s v)
      (hQ : Q.evalRel s s') : SpecSem xs P Q s (.ok s')

/-- Syntactic imperative command language with specification statements (`main.tex:1110-1208`),
omitting `break` as stated at `main.tex:1121`. -/
inductive Cmd (V : Type u) (D : Type v) : Type (max u v) where
  /-- No-op command `skip`. -/
  | skip
  /-- Variable assignment `x := f(args)`. -/
  | assign (x : V) {k : ℕ} (f : (Fin k → D) → D) (args : Fin k → V)
  /-- Specification statement `xs:[P, Q]` (Definition `def:spec`). -/
  | spec {n : ℕ} (xs : Fin n → V) (P : StateForm V D) (Q : RelForm V D)
  /-- Sequential composition `c₁ ; c₂`. -/
  | seq (c₁ c₂ : Cmd V D)
  /-- Conditional branch `if b then c₁ else c₂`. -/
  | ite (b : StateForm V D) (c₁ c₂ : Cmd V D)
  /-- While loop `while t do body`. -/
  | whileLoop (t : StateForm V D) (body : Cmd V D)

/-- Assertion command `assert P ≡ <>:[P, true]` (`main.tex:1141`). -/
def Cmd.assert (P : StateForm V D) : Cmd V D :=
  Cmd.spec Fin.elim0 P Form.tt

/-- Assumption command `assume Q ≡ <>:[true, Q]` (`main.tex:1144`), lifting a single-state
formula `Q` to current-state references. -/
def Cmd.assume (Q : StateForm V D) : Cmd V D :=
  Cmd.spec Fin.elim0 Form.tt (Q.mapVars VarRef.cur)

/-- Havoc command `havoc xs ≡ xs:[true, true]` (`main.tex:1147`). -/
def Cmd.havoc {n : ℕ} (xs : Fin n → V) : Cmd V D :=
  Cmd.spec xs Form.tt Form.tt

/-- Big-step relational semantics `⟦c⟧` of syntactic commands `c : Cmd V D`. -/
def Cmd.sem [DecidableEq V] : Cmd V D → (V → D) → Outcome (V → D) → Prop
  | .skip, s, o => o = .ok s
  | .assign x f args, s, o => o = .ok (Function.update s x (f (fun k ↦ s (args k))))
  | .spec xs P Q, s, o => SpecSem xs P Q s o
  | .seq c₁ c₂, s, o => seqSem c₁.sem c₂.sem s o
  | .ite b c₁ c₂, s, o => (b.eval s ∧ c₁.sem s o) ∨ (¬ b.eval s ∧ c₂.sem s o)
  | .whileLoop t body, s, o => LoopSem t.eval body.sem s o

@[simp]
theorem Cmd.sem_skip [DecidableEq V] (s : V → D) (o : Outcome (V → D)) :
    (Cmd.skip : Cmd V D).sem s o ↔ o = .ok s := by rfl

@[simp]
theorem Cmd.sem_assign [DecidableEq V] (x : V) {k : ℕ} (f : (Fin k → D) → D) (args : Fin k → V)
    (s : V → D) (o : Outcome (V → D)) :
    (Cmd.assign x f args).sem s o ↔
      o = .ok (Function.update s x (f (fun j ↦ s (args j)))) := by rfl

@[simp]
theorem Cmd.sem_spec [DecidableEq V] {n : ℕ} (xs : Fin n → V) (P : StateForm V D)
    (Q : RelForm V D) (s : V → D) (o : Outcome (V → D)) :
    (Cmd.spec xs P Q).sem s o ↔ SpecSem xs P Q s o := by rfl

@[simp]
theorem Cmd.sem_seq [DecidableEq V] (c₁ c₂ : Cmd V D) (s : V → D) (o : Outcome (V → D)) :
    (Cmd.seq c₁ c₂).sem s o ↔ seqSem c₁.sem c₂.sem s o := by rfl

@[simp]
theorem Cmd.sem_ite [DecidableEq V] (b : StateForm V D) (c₁ c₂ : Cmd V D) (s : V → D)
    (o : Outcome (V → D)) :
    (Cmd.ite b c₁ c₂).sem s o ↔ (b.eval s ∧ c₁.sem s o) ∨ (¬ b.eval s ∧ c₂.sem s o) := by rfl

@[simp]
theorem Cmd.sem_whileLoop [DecidableEq V] (t : StateForm V D) (body : Cmd V D) (s : V → D)
    (o : Outcome (V → D)) :
    (Cmd.whileLoop t body).sem s o ↔ LoopSem t.eval body.sem s o := by rfl

/-- Semantic characterization of `Cmd.assert P` (`main.tex:1141`): errs when `¬ P(s)`, otherwise
acts as `skip`. -/
theorem assert_sem_iff [DecidableEq V] (P : StateForm V D) (s : V → D) (o : Outcome (V → D)) :
    (Cmd.assert P).sem s o ↔ (¬ P.eval s ∧ o = .err) ∨ (P.eval s ∧ o = .ok s) := by
  unfold Cmd.assert
  rw [Cmd.sem_spec]
  constructor
  · intro h
    cases h with
    | err hnP => exact Or.inl ⟨hnP, rfl⟩
    | ok hP hframe _ =>
      have hs : _ = s := funext fun v ↦ hframe v (by rintro ⟨k, _⟩; exact Fin.elim0 k)
      exact Or.inr ⟨hP, congrArg Outcome.ok hs⟩
  · rintro (⟨hnP, rfl⟩ | ⟨hP, rfl⟩)
    · exact SpecSem.err hnP
    · exact SpecSem.ok hP (fun _ _ ↦ rfl) trivial

/-- Semantic characterization of `Cmd.assume Q` (`main.tex:1144`): succeeds as `skip` when `Q(s)`
holds and blocks (no outgoing transition) otherwise. -/
theorem assume_sem_iff [DecidableEq V] (Q : StateForm V D) (s : V → D) (o : Outcome (V → D)) :
    (Cmd.assume Q).sem s o ↔ Q.eval s ∧ o = .ok s := by
  unfold Cmd.assume
  rw [Cmd.sem_spec]
  have hcur : VarRef.evalState s s ∘ VarRef.cur = s := funext fun _ ↦ rfl
  constructor
  · intro h
    cases h with
    | err hnP => exact False.elim (hnP trivial)
    | ok _ hframe hQ =>
      have hs : _ = s := funext fun v ↦ hframe v (by rintro ⟨k, _⟩; exact Fin.elim0 k)
      rw [hs] at hQ
      rw [RelForm.evalRel_iff, Form.eval_mapVars, hcur] at hQ
      exact ⟨hQ, congrArg Outcome.ok hs⟩
  · rintro ⟨hQ, rfl⟩
    refine SpecSem.ok trivial (fun _ _ ↦ rfl) ?_
    rw [RelForm.evalRel_iff, Form.eval_mapVars, hcur]
    exact hQ

/-- Semantic characterization of `Cmd.havoc xs` (`main.tex:1147`): nondeterministically updates
only variables in `Set.range xs` without errors. -/
theorem havoc_sem_iff [DecidableEq V] {n : ℕ} (xs : Fin n → V) (s : V → D)
    (o : Outcome (V → D)) :
    (Cmd.havoc (D := D) xs).sem s o ↔ ∃ s', o = .ok s' ∧ ∀ v, v ∉ Set.range xs → s' v = s v := by
  unfold Cmd.havoc
  rw [Cmd.sem_spec]
  constructor
  · intro h
    cases h with
    | err hnP => exact False.elim (hnP trivial)
    | ok _ hframe _ => exact ⟨_, rfl, hframe⟩
  · rintro ⟨s', rfl, hframe⟩
    exact SpecSem.ok trivial hframe trivial

/-- Syntactic set `mod(c)` of variables potentially modified by command `c` (`main.tex:1189`). -/
def Cmd.modVars : Cmd V D → Set V
  | .skip => ∅
  | .assign x _ _ => {x}
  | .spec xs _ _ => Set.range xs
  | .seq c₁ c₂ => c₁.modVars ∪ c₂.modVars
  | .ite _ c₁ c₂ => c₁.modVars ∪ c₂.modVars
  | .whileLoop _ body => body.modVars

@[simp]
theorem Cmd.modVars_skip : (Cmd.skip : Cmd V D).modVars = ∅ := by rfl

@[simp]
theorem Cmd.modVars_assign (x : V) {k : ℕ} (f : (Fin k → D) → D) (args : Fin k → V) :
    (Cmd.assign x f args).modVars = {x} := by rfl

@[simp]
theorem Cmd.modVars_spec {n : ℕ} (xs : Fin n → V) (P : StateForm V D) (Q : RelForm V D) :
    (Cmd.spec xs P Q).modVars = Set.range xs := by rfl

@[simp]
theorem Cmd.modVars_seq (c₁ c₂ : Cmd V D) :
    (Cmd.seq c₁ c₂).modVars = c₁.modVars ∪ c₂.modVars := by rfl

@[simp]
theorem Cmd.modVars_ite (b : StateForm V D) (c₁ c₂ : Cmd V D) :
    (Cmd.ite b c₁ c₂).modVars = c₁.modVars ∪ c₂.modVars := by rfl

@[simp]
theorem Cmd.modVars_whileLoop (t : StateForm V D) (body : Cmd V D) :
    (Cmd.whileLoop t body).modVars = body.modVars := by rfl

/-- Syntactic set of all variables read or modified by command `c`. -/
def Cmd.usedVars : Cmd V D → Set V
  | .skip => ∅
  | .assign x _ args => {x} ∪ Set.range args
  | .spec xs P Q => Set.range xs ∪ P.fv ∪ Q.usedVars
  | .seq c₁ c₂ => c₁.usedVars ∪ c₂.usedVars
  | .ite b c₁ c₂ => b.fv ∪ c₁.usedVars ∪ c₂.usedVars
  | .whileLoop t body => t.fv ∪ body.usedVars

@[simp]
theorem Cmd.usedVars_skip : (Cmd.skip : Cmd V D).usedVars = ∅ := by rfl

@[simp]
theorem Cmd.usedVars_assign (x : V) {k : ℕ} (f : (Fin k → D) → D) (args : Fin k → V) :
    (Cmd.assign x f args).usedVars = {x} ∪ Set.range args := by rfl

@[simp]
theorem Cmd.usedVars_spec {n : ℕ} (xs : Fin n → V) (P : StateForm V D) (Q : RelForm V D) :
    (Cmd.spec xs P Q).usedVars = Set.range xs ∪ P.fv ∪ Q.usedVars := by rfl

@[simp]
theorem Cmd.usedVars_seq (c₁ c₂ : Cmd V D) :
    (Cmd.seq c₁ c₂).usedVars = c₁.usedVars ∪ c₂.usedVars := by rfl

@[simp]
theorem Cmd.usedVars_ite (b : StateForm V D) (c₁ c₂ : Cmd V D) :
    (Cmd.ite b c₁ c₂).usedVars = b.fv ∪ c₁.usedVars ∪ c₂.usedVars := by rfl

@[simp]
theorem Cmd.usedVars_whileLoop (t : StateForm V D) (body : Cmd V D) :
    (Cmd.whileLoop t body).usedVars = t.fv ∪ body.usedVars := by rfl

/-- Every modified variable is also a used variable. -/
theorem Cmd.modVars_subset_usedVars (c : Cmd V D) : c.modVars ⊆ c.usedVars := by
  induction c with
  | skip => exact Set.Subset.refl _
  | assign _ _ _ => exact Set.subset_union_left
  | spec _ _ _ => exact Set.subset_union_left.trans Set.subset_union_left
  | seq _ _ ih₁ ih₂ => exact Set.union_subset_union ih₁ ih₂
  | ite _ _ _ ih₁ ih₂ =>
    intro v hv
    rcases hv with hv | hv
    · exact Or.inl (Or.inr (ih₁ hv))
    · exact Or.inr (ih₂ hv)
  | whileLoop _ _ ih => exact ih.trans Set.subset_union_right

/-- Commands in the Section 5 language (which omits `break`) never produce `.brk` outcomes. -/
theorem Cmd.sem_no_brk [DecidableEq V] (c : Cmd V D) (s s' : V → D) :
    ¬ c.sem s (.brk s') := by
  induction c generalizing s s' with
  | skip => intro h; cases h
  | assign _ _ _ => intro h; cases h
  | spec _ _ _ => intro h; cases h
  | seq c₁ c₂ ih₁ ih₂ =>
    intro h
    cases h with
    | brk h₁ => exact ih₁ s s' h₁
    | step _ h₂ => exact ih₂ _ s' h₂
  | ite _ _ _ ih₁ ih₂ =>
    rintro (⟨_, h₁⟩ | ⟨_, h₂⟩)
    · exact ih₁ s s' h₁
    · exact ih₂ s s' h₂
  | whileLoop _ _ _ =>
    intro h
    exact loopSem_not_brk h

/-- Frame property: normal execution of `c` leaves every variable outside `c.modVars` unchanged. -/
theorem Cmd.sem_modVars [DecidableEq V] (c : Cmd V D) {s s' : V → D}
    (h : c.sem s (.ok s')) : ∀ v, v ∉ c.modVars → s' v = s v := by
  induction c generalizing s s' with
  | skip =>
    cases h
    intro _ _
    rfl
  | assign x _ _ =>
    cases h
    intro v hv
    have hne : v ≠ x := fun hEq ↦ hv hEq
    exact Function.update_of_ne hne _ s
  | spec _ _ _ =>
    cases h with
    | ok _ hframe _ => exact hframe
  | seq c₁ c₂ ih₁ ih₂ =>
    cases h with
    | step h₁ h₂ =>
      intro v hv
      have h₂v := ih₂ h₂ v (fun hmem ↦ hv (Or.inr hmem))
      have h₁v := ih₁ h₁ v (fun hmem ↦ hv (Or.inl hmem))
      exact h₂v.trans h₁v
  | ite _ c₁ c₂ ih₁ ih₂ =>
    rcases h with ⟨_, h₁⟩ | ⟨_, h₂⟩
    · intro v hv
      exact ih₁ h₁ v (fun hmem ↦ hv (Or.inl hmem))
    · intro v hv
      exact ih₂ h₂ v (fun hmem ↦ hv (Or.inr hmem))
  | whileLoop t body ih =>
    change LoopSem t.eval body.sem s (.ok s') at h
    generalize ho : Outcome.ok s' = o at h
    induction h generalizing s' with
    | exit _ =>
      cases ho
      intro _ _
      rfl
    | err _ _ => cases ho
    | brk _ hB => exact False.elim (body.sem_no_brk _ _ hB)
    | step _ hB _ ihW =>
      intro v hv
      exact (ihW ho v hv).trans (ih hB v hv)

/-- Independence of commands from unused variables: modifying a state on a set `U` disjoint from
`c.usedVars` preserves error and normal transitions (keeping `U`-values unchanged). -/
private theorem Cmd.sem_indep [DecidableEq V] (c : Cmd V D) {U : Set V}
    (hdisj : Disjoint c.usedVars U) :
    (∀ s₁ s₂, (∀ v, v ∉ U → s₁ v = s₂ v) → c.sem s₁ .err → c.sem s₂ .err) ∧
    (∀ s₁ s₂ s₁', (∀ v, v ∉ U → s₁ v = s₂ v) → c.sem s₁ (.ok s₁') →
      ∃ s₂', (∀ v, v ∉ U → s₂' v = s₁' v) ∧ (∀ v, v ∈ U → s₂' v = s₂ v) ∧
        c.sem s₂ (.ok s₂')) := by
  induction c with
  | skip =>
    refine ⟨(fun _ _ _ h ↦ by cases h), fun s₁ s₂ s₁' hag h ↦ ?_⟩
    cases h
    exact ⟨s₂, fun v hv ↦ (hag v hv).symm, fun _ _ ↦ rfl, rfl⟩
  | assign x f args =>
    have hxU : x ∉ U := fun hx ↦ Set.disjoint_left.mp hdisj (Or.inl rfl) hx
    have hargsU : ∀ k, args k ∉ U := fun k hk ↦
      Set.disjoint_left.mp hdisj (Or.inr ⟨k, rfl⟩) hk
    refine ⟨(fun _ _ _ h ↦ by cases h), fun s₁ s₂ s₁' hag h ↦ ?_⟩
    cases h
    refine ⟨Function.update s₂ x (f (fun k ↦ s₂ (args k))), ?_, ?_, rfl⟩
    · intro v hv
      have hargEq : (fun k ↦ s₂ (args k)) = (fun k ↦ s₁ (args k)) :=
        funext fun k ↦ (hag (args k) (hargsU k)).symm
      by_cases hvx : v = x
      · subst hvx
        simp only [Function.update_self, hargEq]
      · simp only [Function.update_of_ne hvx, hag v hv]
    · intro v hv
      have hvx : v ≠ x := fun hEq ↦ hxU (hEq ▸ hv)
      exact Function.update_of_ne hvx _ s₂
  | spec xs P Q =>
    have hPU : Disjoint P.fv U :=
      hdisj.mono_left (Set.subset_union_right.trans Set.subset_union_left)
    have hQU : Disjoint Q.usedVars U :=
      hdisj.mono_left Set.subset_union_right
    constructor
    · intro s₁ s₂ hag h
      cases h with
      | err hnP =>
        refine SpecSem.err fun hP₂ ↦ hnP ?_
        exact (Form.eval_congr fun v hv ↦ hag v (Set.disjoint_left.mp hPU hv)).mpr hP₂
    · intro s₁ s₂ s₁' hag h
      cases h with
      | ok hP₁ hframe hQ₁ =>
        classical
        let s₂' : V → D := fun v ↦ if v ∈ U then s₂ v else s₁' v
        refine ⟨s₂', fun v hv ↦ by simp only [s₂', hv, ↓reduceIte],
          fun v hv ↦ by simp only [s₂', hv, ↓reduceIte], ?_⟩
        refine SpecSem.ok ?_ ?_ ?_
        · exact (Form.eval_congr fun v hv ↦ hag v (Set.disjoint_left.mp hPU hv)).mp hP₁
        · intro v hv
          by_cases hvU : v ∈ U
          · simp only [s₂', hvU, ↓reduceIte]
          · simp only [s₂', hvU, ↓reduceIte, hframe v hv, hag v hvU]
        · refine (RelForm.evalRel_congr ?_).mp hQ₁
          intro v hv
          have hvU : v ∉ U := Set.disjoint_left.mp hQU hv
          exact ⟨hag v hvU, by simp only [s₂', hvU, ↓reduceIte]⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    have hd₁ : Disjoint c₁.usedVars U := hdisj.mono_left Set.subset_union_left
    have hd₂ : Disjoint c₂.usedVars U := hdisj.mono_left Set.subset_union_right
    rcases ih₁ hd₁ with ⟨ih₁e, ih₁o⟩
    rcases ih₂ hd₂ with ⟨ih₂e, ih₂o⟩
    constructor
    · intro s₁ s₂ hag h
      cases h with
      | err h₁ => exact seqSem.err (ih₁e s₁ s₂ hag h₁)
      | step h₁ h₂ =>
        rcases ih₁o s₁ s₂ _ hag h₁ with ⟨s₂', hag', _, h₁'⟩
        exact seqSem.step h₁' (ih₂e _ s₂' (fun v hv ↦ (hag' v hv).symm) h₂)
    · intro s₁ s₂ s₁' hag h
      cases h with
      | step h₁ h₂ =>
        rcases ih₁o s₁ s₂ _ hag h₁ with ⟨sm, hagm, hUm, h₁'⟩
        rcases ih₂o _ sm s₁' (fun v hv ↦ (hagm v hv).symm) h₂ with ⟨s₂', hag', hU', h₂'⟩
        exact ⟨s₂', hag', fun v hv ↦ (hU' v hv).trans (hUm v hv), seqSem.step h₁' h₂'⟩
  | ite b c₁ c₂ ih₁ ih₂ =>
    have hdb : Disjoint b.fv U :=
      hdisj.mono_left (Set.subset_union_left.trans Set.subset_union_left)
    have hd₁ : Disjoint c₁.usedVars U :=
      hdisj.mono_left (Set.subset_union_right.trans Set.subset_union_left)
    have hd₂ : Disjoint c₂.usedVars U :=
      hdisj.mono_left Set.subset_union_right
    rcases ih₁ hd₁ with ⟨ih₁e, ih₁o⟩
    rcases ih₂ hd₂ with ⟨ih₂e, ih₂o⟩
    constructor
    · intro s₁ s₂ hag h
      have hb : b.eval s₁ ↔ b.eval s₂ :=
        Form.eval_congr fun v hv ↦ hag v (Set.disjoint_left.mp hdb hv)
      rcases h with ⟨hb₁, h₁⟩ | ⟨hnb₁, h₂⟩
      · exact Or.inl ⟨hb.mp hb₁, ih₁e s₁ s₂ hag h₁⟩
      · exact Or.inr ⟨fun hb₂ ↦ hnb₁ (hb.mpr hb₂), ih₂e s₁ s₂ hag h₂⟩
    · intro s₁ s₂ s₁' hag h
      have hb : b.eval s₁ ↔ b.eval s₂ :=
        Form.eval_congr fun v hv ↦ hag v (Set.disjoint_left.mp hdb hv)
      rcases h with ⟨hb₁, h₁⟩ | ⟨hnb₁, h₂⟩
      · rcases ih₁o s₁ s₂ s₁' hag h₁ with ⟨s₂', hag', hU', h₁'⟩
        exact ⟨s₂', hag', hU', Or.inl ⟨hb.mp hb₁, h₁'⟩⟩
      · rcases ih₂o s₁ s₂ s₁' hag h₂ with ⟨s₂', hag', hU', h₂'⟩
        exact ⟨s₂', hag', hU', Or.inr ⟨fun hb₂ ↦ hnb₁ (hb.mpr hb₂), h₂'⟩⟩
  | whileLoop t body ih =>
    have hdt : Disjoint t.fv U := hdisj.mono_left Set.subset_union_left
    have hdb : Disjoint body.usedVars U := hdisj.mono_left Set.subset_union_right
    rcases ih hdb with ⟨ihe, iho⟩
    have hmain : ∀ s₁ o, LoopSem t.eval body.sem s₁ o →
        ∀ s₂, (∀ v, v ∉ U → s₁ v = s₂ v) →
          (o = .err → LoopSem t.eval body.sem s₂ .err) ∧
          (∀ s₁', o = .ok s₁' →
            ∃ s₂', (∀ v, v ∉ U → s₂' v = s₁' v) ∧ (∀ v, v ∈ U → s₂' v = s₂ v) ∧
              LoopSem t.eval body.sem s₂ (.ok s₂')) := by
      intro s₁ o hW
      induction hW with
      | @exit s hnt =>
        intro s₂ hag
        have ht : t.eval s ↔ t.eval s₂ :=
          Form.eval_congr fun v hv ↦ hag v (Set.disjoint_left.mp hdt hv)
        refine ⟨(fun h ↦ by cases h), fun s₁' ho ↦ ?_⟩
        cases ho
        exact ⟨s₂, fun v hv ↦ (hag v hv).symm, fun _ _ ↦ rfl,
          LoopSem.exit (fun ht₂ ↦ hnt (ht.mpr ht₂))⟩
      | @err s ht hB =>
        intro s₂ hag
        have hteq : t.eval s ↔ t.eval s₂ :=
          Form.eval_congr fun v hv ↦ hag v (Set.disjoint_left.mp hdt hv)
        exact ⟨fun _ ↦ LoopSem.err (hteq.mp ht) (ihe s s₂ hag hB), (fun _ h ↦ by cases h)⟩
      | brk _ hB => exact False.elim (body.sem_no_brk _ _ hB)
      | @step s s' o ht hB _ ihW =>
        intro s₂ hag
        have hteq : t.eval s ↔ t.eval s₂ :=
          Form.eval_congr fun v hv ↦ hag v (Set.disjoint_left.mp hdt hv)
        rcases iho s s₂ s' hag hB with ⟨sm, hagm, hUm, hB₂⟩
        rcases ihW sm (fun v hv ↦ (hagm v hv).symm) with ⟨ihWe, ihWo⟩
        refine ⟨fun ho ↦ LoopSem.step (hteq.mp ht) hB₂ (ihWe ho), fun s₁' ho ↦ ?_⟩
        rcases ihWo s₁' ho with ⟨s₂', hag', hU', hW₂⟩
        exact ⟨s₂', hag', fun v hv ↦ (hU' v hv).trans (hUm v hv),
          LoopSem.step (hteq.mp ht) hB₂ hW₂⟩
    exact ⟨fun s₁ s₂ hag h ↦ (hmain s₁ .err h s₂ hag).1 rfl,
      fun s₁ s₂ s₁' hag h ↦ (hmain s₁ (.ok s₁') h s₂ hag).2 s₁' rfl⟩

/-- Error-preservation half of command independence from unused variables. -/
theorem Cmd.sem_indep_err [DecidableEq V] {c : Cmd V D} {U : Set V}
    (hdisj : Disjoint c.usedVars U) {s₁ s₂ : V → D}
    (hag : ∀ v, v ∉ U → s₁ v = s₂ v) (h : c.sem s₁ .err) : c.sem s₂ .err :=
  (c.sem_indep hdisj).1 s₁ s₂ hag h

/-- Normal-transition half of command independence from unused variables. -/
theorem Cmd.sem_indep_ok [DecidableEq V] {c : Cmd V D} {U : Set V}
    (hdisj : Disjoint c.usedVars U) {s₁ s₂ s₁' : V → D}
    (hag : ∀ v, v ∉ U → s₁ v = s₂ v) (h : c.sem s₁ (.ok s₁')) :
    ∃ s₂', (∀ v, v ∉ U → s₂' v = s₁' v) ∧ (∀ v, v ∈ U → s₂' v = s₂ v) ∧
      c.sem s₂ (.ok s₂') :=
  (c.sem_indep hdisj).2 s₁ s₂ s₁' hag h

/-- Snapshot copy helper writing `s_src (xs k)` into each fresh variable `xs_f k` while leaving
all other variables at `s v`. -/
def copyVec [DecidableEq V] {n : ℕ} (xs xs_f : Fin n → V) (s_src s : V → D) : V → D :=
  updateVec s xs_f (fun k ↦ s_src (xs k))

/-- On injective `xs_f`, `copyVec xs xs_f s_src s` evaluates to `s_src (xs k)` at `xs_f k`. -/
theorem copyVec_eq [DecidableEq V] {n : ℕ} {xs xs_f : Fin n → V}
    (hxsf : Function.Injective xs_f) (s_src s : V → D) (k : Fin n) :
    copyVec xs xs_f s_src s (xs_f k) = s_src (xs k) := by
  unfold copyVec updateVec
  cases hfind : (List.finRange n).find? (fun j ↦ decide (xs_f j = xs_f k)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind k (List.mem_finRange k)
    simp only [decide_true] at hnone
    exact False.elim (hnone trivial)
  | some j =>
    have hj := List.find?_some hfind
    simp only [decide_eq_true_eq] at hj
    dsimp only
    rw [hxsf hj]

/-- Outside `Set.range xs_f`, `copyVec xs xs_f s_src s` agrees with `s`. -/
theorem copyVec_not_mem [DecidableEq V] {n : ℕ} {xs xs_f : Fin n → V}
    (s_src s : V → D) {v : V} (hv : v ∉ Set.range xs_f) :
    copyVec xs xs_f s_src s v = s v := by
  unfold copyVec updateVec
  cases hfind : (List.finRange n).find? (fun j ↦ decide (xs_f j = v)) with
  | none => rfl
  | some j =>
    have hj := List.find?_some hfind
    simp only [decide_eq_true_eq] at hj
    exact False.elim (hv ⟨j, hj⟩)

end CommandsAndSemantics

end Papers.arxiv_2010_05812
