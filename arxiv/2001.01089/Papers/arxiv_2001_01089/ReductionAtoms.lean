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

public import Papers.arxiv_2001_01089.ELP

/-!
# Predicates, Atoms, and Shorthands of the Single-Shot ELP-to-ASP Reduction

This module defines the typed predicates, Herbrand domain, variables, atom constructors, and
shorthand conjunctions (`H_val`, `B_val`, `B_sat`, `B_ss`, `B_red`) from Section 3.1 of Bichler,
Morak, and Woltran (`arXiv:2001.01089`), together with their semantic projection,
constructor-equation, evaluation, membership, arity, and size APIs.

## Main definitions

* `RedCtx`, `RedPred`, `RedDom`, `RedVar`: typed predicates (arity `≤ 3`), Herbrand domain, and
  first-order variables of the reduction.
* `gAtom`, `gElit`, `gLeq`, `gOr`, `gGuess`, `gVal`, `gSat`, `ngAtom`, `ngElit`, `ngLeq`, `ngOr`,
  `ngGuess`, `ngVal`, `ngSat`, `bitTerm`, `ngFact`: ground and non-ground atom/rule constructors.
* `RuleDisjunct`, `ElpRule.disjuncts`, `bSatStepAtoms`, `bSatChain`, `bSatAtoms`, `hValHead`,
  `bValAtoms`, `bValRuleAtoms`, `bSsChain`, `bSsAtoms`, `allRulesBSat`, `bRedAtoms`: Section 3.1
  shorthands.
-/

public section

namespace Papers.arxiv_2001_01089

open Cslib.Logic.PL

universe u

private theorem sum_map_const_nat {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem sum_map_flatMap_nat {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x ↦ ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x rest ih => simp [ih]

/-! ### Predicates, Domain, and Variables of the Reduction -/

/-- Context identifier `C` distinguishing independent truth-assignment predicates `v_C`. -/
inductive RedCtx (A : Type u) where
  /-- Context `check_1` for Condition 1 of Definition 3. -/
  | check1
  /-- Context `ℓ` for Condition 2 of Definition 3, one per epistemic literal `not ℓ`. -/
  | check2 (e : EpistemicLit A)
  /-- Context `check_3` for Condition 3 of Definition 3 (saturation). -/
  | check3
  deriving DecidableEq

/-- Predicates of the reduced non-ground ASP program `Π'`, all of arity at most 3. -/
inductive RedPred (A : Type u) where
  /-- Unary predicate `atom(a)` for `a ∈ A`. -/
  | atom
  /-- Unary predicate `elit(ℓ)` for `not ℓ ∈ elit(Π)`. -/
  | elit
  /-- Binary Boolean order predicate `leq(b₁, b₂)`. -/
  | leq
  /-- Ternary Boolean disjunction predicate `or(b₁, b₂, b₃)`. -/
  | or
  /-- Binary epistemic-guess predicate `g(ℓ, b)`. -/
  | g
  /-- Binary context-indexed truth assignment predicate `v_C(a, b)`. -/
  | v (ctx : RedCtx A)
  /-- Nullary saturation atom `sat`. -/
  | sat
  deriving DecidableEq

/-- Herbrand domain `Δ` of the reduced non-ground ASP program `Π'`. -/
inductive RedDom (A : Type u) where
  /-- Propositional atom constant `a ∈ A`. -/
  | atom (a : A)
  /-- Literal constant `ℓ` (positive or negative) used in `elit` and `g`. -/
  | lit (l : Literal A)
  /-- Boolean constant `0` (`false`) or `1` (`true`). -/
  | bit (b : Bool)
  deriving DecidableEq

namespace RedDom

variable {A : Type u}

/-- Embed a Boolean `{false, true}` as `{0, 1}` in `RedDom A`. -/
def ofBit (b : Bool) : RedDom A := .bit b

/-- Extract a Boolean from `RedDom A`, returning `none` on non-Boolean constants. -/
def asBit : RedDom A → Option Bool
  | .bit b => some b
  | _ => none

/-- `asBit` is a left inverse to `ofBit`. -/
theorem asBit_ofBit (b : Bool) : asBit (ofBit b : RedDom A) = some b := by rfl

@[simp] theorem asBit_bit (b : Bool) : asBit (.bit b : RedDom A) = some b := by rfl

@[simp] theorem asBit_atom (a : A) : asBit (.atom a : RedDom A) = none := by rfl

@[simp] theorem asBit_lit (l : Literal A) : asBit (.lit l : RedDom A) = none := by rfl

/-- If `asBit d = some b`, then `d = .bit b`. -/
theorem eq_bit_of_asBit {d : RedDom A} {b : Bool} (h : asBit d = some b) : d = .bit b := by
  cases d with
  | atom _ => simp only [asBit, reduceCtorEq] at h
  | lit _ => simp only [asBit, reduceCtorEq] at h
  | bit b' =>
    simp only [asBit, Option.some.injEq] at h
    exact congrArg RedDom.bit h

/-- `ofBit b` is `.bit b`. -/
@[simp] theorem ofBit_eq (b : Bool) : (ofBit b : RedDom A) = .bit b := by rfl

end RedDom

/-- Variables of the non-ground ASP rules in `Π'`. -/
inductive RedVar (A : Type u) where
  /-- Universal atom variable `A` in `H_val^C(A) ← atom(A)`. -/
  | atomArg
  /-- Universal literal variable `L` in `g(L, 1) ∨ g(L, 0) ← elit(L)`. -/
  | litArg
  /-- Truth-value variable `X_a` for atom `a ∈ A`. -/
  | x (a : A)
  /-- Subset truth-value variable `Y_a` for atom `a ∈ A`. -/
  | y (a : A)
  /-- Accumulator variable `R_j` in `B_sat^r` for rule index `ruleIdx` and step `j`. -/
  | rAcc (ruleIdx : ℕ) (step : ℕ)
  /-- Guessed epistemic value `N_j` in `B_sat^r` for rule index `ruleIdx` and step `j`. -/
  | nElit (ruleIdx : ℕ) (step : ℕ)
  /-- Helper variable `T_j` in `B_sat^r` for `not a` and `not ¬a`. -/
  | tAux (ruleIdx : ℕ) (step : ℕ)
  /-- Splitting variable `H_j` reducing 4-ary `or` to two ternary `or` atoms in `B_sat^r`. -/
  | hAux (ruleIdx : ℕ) (step : ℕ)
  /-- Running strict-subset flag `N_i` in `B_ss`. -/
  | ssN (step : ℕ)
  /-- Epistemic guess variable `N_a` / `N_a^¬` in the final saturation rule of `Π'_{check_3}`. -/
  | c3N (e : EpistemicLit A)
  /-- Atom truth variable `X_a` / `X_a^¬` in the final saturation rule of `Π'_{check_3}`. -/
  | c3X (e : EpistemicLit A)
  deriving DecidableEq

/-- Abbreviation for non-ground terms of the reduction. -/
abbrev RedTerm (A : Type u) := NGTerm (RedDom A) (RedVar A)

/-- Abbreviation for non-ground atoms of the reduction. -/
abbrev RedNGAtom (A : Type u) := NGAtom (RedPred A) (RedDom A) (RedVar A)

/-- Abbreviation for ground atoms of the reduction. -/
abbrev RedGroundAtom (A : Type u) := GroundAtom (RedPred A) (RedDom A)

/-- Abbreviation for non-ground rules of the reduction. -/
abbrev RedNGRule (A : Type u) := NGRule (RedPred A) (RedDom A) (RedVar A)

/-- Abbreviation for non-ground programs of the reduction. -/
abbrev RedNGProgram (A : Type u) := NGProgram (RedPred A) (RedDom A) (RedVar A)

/-- Evaluate `1 - t` on a Boolean-valued reduction term. -/
theorem eval_oneSub_bit {A : Type u} {θ : RedVar A → RedDom A} {t : RedTerm A} {b : Bool}
    (ht : t.eval RedDom.ofBit RedDom.asBit θ = some (.bit b)) :
    t.oneSub.eval RedDom.ofBit RedDom.asBit θ = some (.bit (!b)) := by
  simpa [RedDom.ofBit_eq] using NGTerm.eval_oneSub_of_asBit ht (RedDom.asBit_bit b)

/-- Evaluate `t₁ - t₂` on Boolean-valued reduction terms satisfying `b₂ ≤ b₁`. -/
theorem eval_bitSub_bit {A : Type u} {θ : RedVar A → RedDom A} {t₁ t₂ : RedTerm A}
    {b₁ b₂ : Bool}
    (h₁ : t₁.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₁))
    (h₂ : t₂.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₂))
    (hle : (!b₂ || b₁) = true) :
    (t₁.bitSub t₂).eval RedDom.ofBit RedDom.asBit θ = some (.bit (b₁ && !b₂)) := by
  simpa [RedDom.ofBit_eq] using
    NGTerm.eval_bitSub_of_asBit h₁ h₂ (RedDom.asBit_bit b₁) (RedDom.asBit_bit b₂) hle

/-! ### Atom Constructors and Ground-Atom Constructors -/

section Constructors

variable {A : Type u}

/-- Ground atom `atom(a)`. -/
def gAtom (a : A) : RedGroundAtom A := ⟨.atom, [.atom a]⟩

/-- Ground atom `elit(ℓ)`. -/
def gElit (l : Literal A) : RedGroundAtom A := ⟨.elit, [.lit l]⟩

/-- Ground atom `leq(b₁, b₂)`. -/
def gLeq (b₁ b₂ : Bool) : RedGroundAtom A := ⟨.leq, [.bit b₁, .bit b₂]⟩

/-- Ground atom `or(b₁, b₂, b₃)`. -/
def gOr (b₁ b₂ b₃ : Bool) : RedGroundAtom A := ⟨.or, [.bit b₁, .bit b₂, .bit b₃]⟩

/-- Ground atom `g(ℓ, b)`. -/
def gGuess (l : Literal A) (b : Bool) : RedGroundAtom A := ⟨.g, [.lit l, .bit b]⟩

/-- Ground atom `v_C(a, b)`. -/
def gVal (ctx : RedCtx A) (a : A) (b : Bool) : RedGroundAtom A :=
  ⟨.v ctx, [.atom a, .bit b]⟩

/-- Ground atom `sat`. -/
def gSat : RedGroundAtom A := ⟨.sat, []⟩

@[simp] theorem gAtom_pred (a : A) : (gAtom a).pred = .atom := by rfl
@[simp] theorem gAtom_args (a : A) : (gAtom a).args = [.atom a] := by rfl
@[simp] theorem gElit_pred (l : Literal A) : (gElit l).pred = .elit := by rfl
@[simp] theorem gElit_args (l : Literal A) : (gElit l).args = [.lit l] := by rfl
@[simp] theorem gLeq_pred (b₁ b₂ : Bool) : (gLeq (A := A) b₁ b₂).pred = .leq := by rfl
@[simp] theorem gLeq_args (b₁ b₂ : Bool) :
    (gLeq (A := A) b₁ b₂).args = [.bit b₁, .bit b₂] := by rfl
@[simp] theorem gOr_pred (b₁ b₂ b₃ : Bool) : (gOr (A := A) b₁ b₂ b₃).pred = .or := by rfl
@[simp] theorem gOr_args (b₁ b₂ b₃ : Bool) :
    (gOr (A := A) b₁ b₂ b₃).args = [.bit b₁, .bit b₂, .bit b₃] := by rfl
@[simp] theorem gGuess_pred (l : Literal A) (b : Bool) : (gGuess l b).pred = .g := by rfl
@[simp] theorem gGuess_args (l : Literal A) (b : Bool) :
    (gGuess l b).args = [.lit l, .bit b] := by rfl
@[simp] theorem gVal_pred (ctx : RedCtx A) (a : A) (b : Bool) :
    (gVal ctx a b).pred = .v ctx := by rfl
@[simp] theorem gVal_args (ctx : RedCtx A) (a : A) (b : Bool) :
    (gVal ctx a b).args = [.atom a, .bit b] := by rfl
@[simp] theorem gSat_pred : (gSat (A := A)).pred = .sat := by rfl
@[simp] theorem gSat_args : (gSat (A := A)).args = [] := by rfl

/-- Equality characterization for `gVal`. -/
theorem eq_gVal_iff (g : RedGroundAtom A) (ctx : RedCtx A) (a : A) (b : Bool) :
    g = gVal ctx a b ↔ g.pred = .v ctx ∧ g.args = [.atom a, .bit b] := by
  cases g; simp [gVal]

/-- Equality characterization for `gGuess`. -/
theorem eq_gGuess_iff (g : RedGroundAtom A) (l : Literal A) (b : Bool) :
    g = gGuess l b ↔ g.pred = .g ∧ g.args = [.lit l, .bit b] := by
  cases g; simp [gGuess]

/-- Equality characterization for `gAtom`. -/
theorem eq_gAtom_iff (g : RedGroundAtom A) (a : A) :
    g = gAtom a ↔ g.pred = .atom ∧ g.args = [.atom a] := by
  cases g; simp [gAtom]

/-- Equality characterization for `gElit`. -/
theorem eq_gElit_iff (g : RedGroundAtom A) (l : Literal A) :
    g = gElit l ↔ g.pred = .elit ∧ g.args = [.lit l] := by
  cases g; simp [gElit]

/-- Equality characterization for `gLeq`. -/
theorem eq_gLeq_iff (g : RedGroundAtom A) (b₁ b₂ : Bool) :
    g = gLeq b₁ b₂ ↔ g.pred = .leq ∧ g.args = [.bit b₁, .bit b₂] := by
  cases g; simp [gLeq]

/-- Equality characterization for `gOr`. -/
theorem eq_gOr_iff (g : RedGroundAtom A) (b₁ b₂ b₃ : Bool) :
    g = gOr b₁ b₂ b₃ ↔ g.pred = .or ∧ g.args = [.bit b₁, .bit b₂, .bit b₃] := by
  cases g; simp [gOr]

/-- Equality characterization for `gSat`. -/
theorem eq_gSat_iff (g : RedGroundAtom A) :
    g = gSat ↔ g.pred = .sat ∧ g.args = [] := by
  cases g; simp [gSat]

/-- Non-ground atom `atom(t)`. -/
def ngAtom (t : RedTerm A) : RedNGAtom A := ⟨.atom, [t]⟩

/-- Non-ground atom `elit(t)`. -/
def ngElit (t : RedTerm A) : RedNGAtom A := ⟨.elit, [t]⟩

/-- Non-ground atom `leq(t₁, t₂)`. -/
def ngLeq (t₁ t₂ : RedTerm A) : RedNGAtom A := ⟨.leq, [t₁, t₂]⟩

/-- Non-ground atom `or(t₁, t₂, t₃)`. -/
def ngOr (t₁ t₂ t₃ : RedTerm A) : RedNGAtom A := ⟨.or, [t₁, t₂, t₃]⟩

/-- Non-ground atom `g(t₁, t₂)`. -/
def ngGuess (t₁ t₂ : RedTerm A) : RedNGAtom A := ⟨.g, [t₁, t₂]⟩

/-- Non-ground atom `v_C(t₁, t₂)`. -/
def ngVal (ctx : RedCtx A) (t₁ t₂ : RedTerm A) : RedNGAtom A := ⟨.v ctx, [t₁, t₂]⟩

/-- Non-ground atom `sat`. -/
def ngSat : RedNGAtom A := ⟨.sat, []⟩

@[simp] theorem ngAtom_pred (t : RedTerm A) : (ngAtom t).pred = .atom := by rfl
@[simp] theorem ngAtom_args (t : RedTerm A) : (ngAtom t).args = [t] := by rfl
@[simp] theorem ngAtom_arity (t : RedTerm A) : (ngAtom t).arity = 1 := by simp [ngAtom]
@[simp] theorem ngAtom_vars (t : RedTerm A) : (ngAtom t).vars = t.vars := by simp [ngAtom]
@[simp] theorem ngAtom_size (t : RedTerm A) : (ngAtom t).size = 1 + t.size := by simp [ngAtom]

@[simp] theorem ngElit_pred (t : RedTerm A) : (ngElit t).pred = .elit := by rfl
@[simp] theorem ngElit_args (t : RedTerm A) : (ngElit t).args = [t] := by rfl
@[simp] theorem ngElit_arity (t : RedTerm A) : (ngElit t).arity = 1 := by simp [ngElit]
@[simp] theorem ngElit_vars (t : RedTerm A) : (ngElit t).vars = t.vars := by simp [ngElit]
@[simp] theorem ngElit_size (t : RedTerm A) : (ngElit t).size = 1 + t.size := by simp [ngElit]

@[simp] theorem ngLeq_pred (t₁ t₂ : RedTerm A) : (ngLeq t₁ t₂).pred = .leq := by rfl
@[simp] theorem ngLeq_args (t₁ t₂ : RedTerm A) : (ngLeq t₁ t₂).args = [t₁, t₂] := by rfl
@[simp] theorem ngLeq_arity (t₁ t₂ : RedTerm A) : (ngLeq t₁ t₂).arity = 2 := by simp [ngLeq]
@[simp] theorem ngLeq_vars (t₁ t₂ : RedTerm A) : (ngLeq t₁ t₂).vars = t₁.vars ++ t₂.vars := by
  simp [ngLeq]
@[simp] theorem ngLeq_size (t₁ t₂ : RedTerm A) :
    (ngLeq t₁ t₂).size = 1 + (t₁.size + t₂.size) := by simp [ngLeq]

@[simp] theorem ngOr_pred (t₁ t₂ t₃ : RedTerm A) : (ngOr t₁ t₂ t₃).pred = .or := by rfl
@[simp] theorem ngOr_args (t₁ t₂ t₃ : RedTerm A) : (ngOr t₁ t₂ t₃).args = [t₁, t₂, t₃] := by rfl
@[simp] theorem ngOr_arity (t₁ t₂ t₃ : RedTerm A) : (ngOr t₁ t₂ t₃).arity = 3 := by simp [ngOr]
@[simp] theorem ngOr_vars (t₁ t₂ t₃ : RedTerm A) :
    (ngOr t₁ t₂ t₃).vars = t₁.vars ++ (t₂.vars ++ t₃.vars) := by simp [ngOr]
@[simp] theorem ngOr_size (t₁ t₂ t₃ : RedTerm A) :
    (ngOr t₁ t₂ t₃).size = 1 + (t₁.size + (t₂.size + t₃.size)) := by simp [ngOr]

@[simp] theorem ngGuess_pred (t₁ t₂ : RedTerm A) : (ngGuess t₁ t₂).pred = .g := by rfl
@[simp] theorem ngGuess_args (t₁ t₂ : RedTerm A) : (ngGuess t₁ t₂).args = [t₁, t₂] := by rfl
@[simp] theorem ngGuess_arity (t₁ t₂ : RedTerm A) : (ngGuess t₁ t₂).arity = 2 := by simp [ngGuess]
@[simp] theorem ngGuess_vars (t₁ t₂ : RedTerm A) : (ngGuess t₁ t₂).vars = t₁.vars ++ t₂.vars := by
  simp [ngGuess]
@[simp] theorem ngGuess_size (t₁ t₂ : RedTerm A) :
    (ngGuess t₁ t₂).size = 1 + (t₁.size + t₂.size) := by simp [ngGuess]

@[simp] theorem ngVal_pred (ctx : RedCtx A) (t₁ t₂ : RedTerm A) :
    (ngVal ctx t₁ t₂).pred = .v ctx := by rfl
@[simp] theorem ngVal_args (ctx : RedCtx A) (t₁ t₂ : RedTerm A) :
    (ngVal ctx t₁ t₂).args = [t₁, t₂] := by rfl
@[simp] theorem ngVal_arity (ctx : RedCtx A) (t₁ t₂ : RedTerm A) :
    (ngVal ctx t₁ t₂).arity = 2 := by simp [ngVal]
@[simp] theorem ngVal_vars (ctx : RedCtx A) (t₁ t₂ : RedTerm A) :
    (ngVal ctx t₁ t₂).vars = t₁.vars ++ t₂.vars := by simp [ngVal]
@[simp] theorem ngVal_size (ctx : RedCtx A) (t₁ t₂ : RedTerm A) :
    (ngVal ctx t₁ t₂).size = 1 + (t₁.size + t₂.size) := by simp [ngVal]

@[simp] theorem ngSat_pred : (ngSat (A := A)).pred = .sat := by rfl
@[simp] theorem ngSat_args : (ngSat (A := A)).args = [] := by rfl
@[simp] theorem ngSat_arity : (ngSat (A := A)).arity = 0 := by simp [ngSat]
@[simp] theorem ngSat_vars : (ngSat (A := A)).vars = [] := by simp [ngSat]
@[simp] theorem ngSat_size : (ngSat (A := A)).size = 1 := by simp [ngSat]

/-- Evaluation of `ngSat` always yields `gSat`. -/
@[simp] theorem eval_ngSat (θ : RedVar A → RedDom A) :
    (ngSat (A := A)).eval RedDom.ofBit RedDom.asBit θ = some gSat := by
  simp [ngSat, gSat]

/-- Evaluation of `ngAtom` given evaluation of its argument. -/
theorem eval_ngAtom_of_eval {θ : RedVar A → RedDom A} {t : RedTerm A} {d : RedDom A}
    (ht : t.eval RedDom.ofBit RedDom.asBit θ = some d) :
    (ngAtom t).eval RedDom.ofBit RedDom.asBit θ = some ⟨.atom, [d]⟩ :=
  NGAtom.eval_singleton ht

/-- Evaluation of `ngAtom` on an atom-valued term yields `gAtom`. -/
theorem eval_ngAtom_atom {θ : RedVar A → RedDom A} {t : RedTerm A} {a : A}
    (ht : t.eval RedDom.ofBit RedDom.asBit θ = some (.atom a)) :
    (ngAtom t).eval RedDom.ofBit RedDom.asBit θ = some (gAtom a) :=
  NGAtom.eval_singleton ht

/-- Evaluation of `ngAtom` on an atom constant yields `gAtom`. -/
@[simp] theorem eval_ngAtom_const (θ : RedVar A → RedDom A) (a : A) :
    (ngAtom (.const (.atom a))).eval RedDom.ofBit RedDom.asBit θ = some (gAtom a) :=
  eval_ngAtom_atom (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.atom a))

/-- Evaluation of `ngElit` on a literal-valued term yields `gElit`. -/
theorem eval_ngElit_lit {θ : RedVar A → RedDom A} {t : RedTerm A} {l : Literal A}
    (ht : t.eval RedDom.ofBit RedDom.asBit θ = some (.lit l)) :
    (ngElit t).eval RedDom.ofBit RedDom.asBit θ = some (gElit l) :=
  NGAtom.eval_singleton ht

/-- Evaluation of `ngElit` on a literal constant yields `gElit`. -/
@[simp] theorem eval_ngElit_const (θ : RedVar A → RedDom A) (l : Literal A) :
    (ngElit (.const (.lit l))).eval RedDom.ofBit RedDom.asBit θ = some (gElit l) :=
  eval_ngElit_lit (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.lit l))

/-- Evaluation of `ngElit` given evaluation of its argument. -/
theorem eval_ngElit_of_eval {θ : RedVar A → RedDom A} {t : RedTerm A} {d : RedDom A}
    (ht : t.eval RedDom.ofBit RedDom.asBit θ = some d) :
    (ngElit t).eval RedDom.ofBit RedDom.asBit θ = some ⟨.elit, [d]⟩ :=
  NGAtom.eval_singleton ht

/-- Evaluation of `ngLeq` given evaluations of its arguments. -/
theorem eval_ngLeq_of_eval {θ : RedVar A → RedDom A} {t₁ t₂ : RedTerm A} {d₁ d₂ : RedDom A}
    (h₁ : t₁.eval RedDom.ofBit RedDom.asBit θ = some d₁)
    (h₂ : t₂.eval RedDom.ofBit RedDom.asBit θ = some d₂) :
    (ngLeq t₁ t₂).eval RedDom.ofBit RedDom.asBit θ = some ⟨.leq, [d₁, d₂]⟩ :=
  NGAtom.eval_pair h₁ h₂

/-- Evaluation of `ngLeq` on Boolean values yields `gLeq`. -/
theorem eval_ngLeq_bit {θ : RedVar A → RedDom A} {t₁ t₂ : RedTerm A} {b₁ b₂ : Bool}
    (h₁ : t₁.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₁))
    (h₂ : t₂.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₂)) :
    (ngLeq t₁ t₂).eval RedDom.ofBit RedDom.asBit θ = some (gLeq b₁ b₂) :=
  NGAtom.eval_pair h₁ h₂

/-- Evaluation of `ngOr` given evaluations of its arguments. -/
theorem eval_ngOr_of_eval {θ : RedVar A → RedDom A} {t₁ t₂ t₃ : RedTerm A}
    {d₁ d₂ d₃ : RedDom A}
    (h₁ : t₁.eval RedDom.ofBit RedDom.asBit θ = some d₁)
    (h₂ : t₂.eval RedDom.ofBit RedDom.asBit θ = some d₂)
    (h₃ : t₃.eval RedDom.ofBit RedDom.asBit θ = some d₃) :
    (ngOr t₁ t₂ t₃).eval RedDom.ofBit RedDom.asBit θ = some ⟨.or, [d₁, d₂, d₃]⟩ :=
  NGAtom.eval_triple h₁ h₂ h₃

/-- Evaluation of `ngOr` on Boolean values yields `gOr`. -/
theorem eval_ngOr_bit {θ : RedVar A → RedDom A} {t₁ t₂ t₃ : RedTerm A} {b₁ b₂ b₃ : Bool}
    (h₁ : t₁.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₁))
    (h₂ : t₂.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₂))
    (h₃ : t₃.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₃)) :
    (ngOr t₁ t₂ t₃).eval RedDom.ofBit RedDom.asBit θ = some (gOr b₁ b₂ b₃) :=
  NGAtom.eval_triple h₁ h₂ h₃

/-- Evaluation of `ngGuess` given evaluations of its arguments. -/
theorem eval_ngGuess_of_eval {θ : RedVar A → RedDom A} {t₁ t₂ : RedTerm A} {d₁ d₂ : RedDom A}
    (h₁ : t₁.eval RedDom.ofBit RedDom.asBit θ = some d₁)
    (h₂ : t₂.eval RedDom.ofBit RedDom.asBit θ = some d₂) :
    (ngGuess t₁ t₂).eval RedDom.ofBit RedDom.asBit θ = some ⟨.g, [d₁, d₂]⟩ :=
  NGAtom.eval_pair h₁ h₂

/-- Evaluation of `ngGuess` on a literal and Boolean value yields `gGuess`. -/
theorem eval_ngGuess_lit_bit {θ : RedVar A → RedDom A} {t₁ t₂ : RedTerm A}
    {l : Literal A} {b : Bool}
    (h₁ : t₁.eval RedDom.ofBit RedDom.asBit θ = some (.lit l))
    (h₂ : t₂.eval RedDom.ofBit RedDom.asBit θ = some (.bit b)) :
    (ngGuess t₁ t₂).eval RedDom.ofBit RedDom.asBit θ = some (gGuess l b) :=
  NGAtom.eval_pair h₁ h₂

/-- Evaluation of `ngVal` given evaluations of its arguments. -/
theorem eval_ngVal_of_eval {ctx : RedCtx A} {θ : RedVar A → RedDom A} {t₁ t₂ : RedTerm A}
    {d₁ d₂ : RedDom A}
    (h₁ : t₁.eval RedDom.ofBit RedDom.asBit θ = some d₁)
    (h₂ : t₂.eval RedDom.ofBit RedDom.asBit θ = some d₂) :
    (ngVal ctx t₁ t₂).eval RedDom.ofBit RedDom.asBit θ = some ⟨.v ctx, [d₁, d₂]⟩ :=
  NGAtom.eval_pair h₁ h₂

/-- Evaluation of `ngVal` on an atom and Boolean value yields `gVal`. -/
theorem eval_ngVal_atom_bit {ctx : RedCtx A} {θ : RedVar A → RedDom A} {t₁ t₂ : RedTerm A}
    {a : A} {b : Bool}
    (h₁ : t₁.eval RedDom.ofBit RedDom.asBit θ = some (.atom a))
    (h₂ : t₂.eval RedDom.ofBit RedDom.asBit θ = some (.bit b)) :
    (ngVal ctx t₁ t₂).eval RedDom.ofBit RedDom.asBit θ = some (gVal ctx a b) :=
  NGAtom.eval_pair h₁ h₂

/-- Constant Boolean term `0` or `1`. -/
def bitTerm (b : Bool) : RedTerm A := .const (.bit b)

@[simp] theorem bitTerm_vars (b : Bool) : (bitTerm (A := A) b).vars = [] := by simp [bitTerm]

@[simp] theorem bitTerm_size (b : Bool) : (bitTerm (A := A) b).size = 1 := by simp [bitTerm]

@[simp] theorem eval_bitTerm (θ : RedVar A → RedDom A) (b : Bool) :
    (bitTerm b).eval RedDom.ofBit RedDom.asBit θ = some (.bit b) := by
  simp [bitTerm]

/-- Non-ground fact rule `a ←`. -/
def ngFact (a : RedNGAtom A) : RedNGRule A := ⟨[a], [], []⟩

@[simp] theorem ngFact_head (a : RedNGAtom A) : (ngFact a).head = [a] := by rfl
@[simp] theorem ngFact_posBody (a : RedNGAtom A) : (ngFact a).posBody = [] := by rfl
@[simp] theorem ngFact_negBody (a : RedNGAtom A) : (ngFact a).negBody = [] := by rfl
@[simp] theorem ngFact_atoms (a : RedNGAtom A) : (ngFact a).atoms = [a] := by simp [ngFact]
@[simp] theorem ngFact_size (a : RedNGAtom A) : (ngFact a).size = 1 + a.size := by simp [ngFact]

/-- Arity bound for a non-ground fact rule `ngFact a`. -/
theorem ngFact_maxArity_le {a : RedNGAtom A} {k : ℕ} (ha : a.arity ≤ k) :
    (ngFact a).maxArity ≤ k := by
  rw [NGRule.maxArity_le_iff]
  intro b hb
  simp only [ngFact_atoms, List.mem_singleton] at hb
  exact hb ▸ ha

/-- Grounding of `ngFact a` succeeds iff `a` evaluates to `g`, yielding the ground fact `g ←`. -/
theorem ngFact_groundWith_eq_some_iff (a : RedNGAtom A) (θ : RedVar A → RedDom A)
    (r : AspRule (RedGroundAtom A)) :
    (ngFact a).groundWith RedDom.ofBit RedDom.asBit θ = some r ↔
      ∃ g, a.eval RedDom.ofBit RedDom.asBit θ = some g ∧ r = ⟨[g], [], []⟩ := by
  rw [NGRule.groundWith_eq_some_iff]
  simp only [ngFact, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def]
  constructor
  · rintro ⟨hh, hp, hn⟩
    cases he : a.eval RedDom.ofBit RedDom.asBit θ with
    | none => simp [he] at hh
    | some g =>
      simp only [he, Option.bind_some, Option.some.injEq] at hh
      rcases r with ⟨rh, rp, rn⟩
      simp only at hh hp hn
      have hp' : rp = [] := (Option.some.inj hp).symm
      have hn' : rn = [] := (Option.some.inj hn).symm
      exact ⟨g, rfl, by subst hh hp' hn'; rfl⟩
  · rintro ⟨g, he, rfl⟩
    simp [he]

end Constructors

/-! ### Shorthands `H_val`, `B_val`, `B_sat`, `B_ss`, `B_red` (Section 3.1) -/

/-- A single disjunct in the satisfaction check `B_sat^r`: either a head atom or a body element. -/
inductive RuleDisjunct (A : Type u) where
  /-- Head atom `a ∈ H(r)`. -/
  | headAtom (a : A)
  /-- Body element `b ∈ B(r)`. -/
  | bodyElem (b : ElpBodyElem A)
  deriving DecidableEq

/-- Convert an ELP rule `r` into its ordered list of disjuncts (head atoms then body elements). -/
def ElpRule.disjuncts {A : Type u} (r : ElpRule A) : List (RuleDisjunct A) :=
  r.head.map RuleDisjunct.headAtom ++ r.body.map RuleDisjunct.bodyElem

@[simp] theorem ElpRule.disjuncts_mk {A : Type u} (h : List A) (b : List (ElpBodyElem A)) :
    (⟨h, b⟩ : ElpRule A).disjuncts =
      h.map RuleDisjunct.headAtom ++ b.map RuleDisjunct.bodyElem := by
  rfl

/-- Expansion of `r.disjuncts` in terms of `r.head` and `r.body`. -/
theorem ElpRule.disjuncts_eq_append {A : Type u} (r : ElpRule A) :
    r.disjuncts = r.head.map RuleDisjunct.headAtom ++ r.body.map RuleDisjunct.bodyElem := by
  rfl

@[simp] theorem ElpRule.disjuncts_length {A : Type u} (r : ElpRule A) :
    r.disjuncts.length = r.head.length + r.body.length := by
  simp [ElpRule.disjuncts]

/-- Membership characterization for `ElpRule.disjuncts`. -/
theorem ElpRule.mem_disjuncts_iff {A : Type u} (r : ElpRule A) (d : RuleDisjunct A) :
    d ∈ r.disjuncts ↔
      (∃ a ∈ r.head, d = .headAtom a) ∨ (∃ b ∈ r.body, d = .bodyElem b) := by
  simp only [ElpRule.disjuncts, List.mem_append, List.mem_map, eq_comm]

/-- Boolean satisfaction value of a single `RuleDisjunct` w.r.t. `(Φb, X, Y)`. -/
def RuleDisjunct.evalBool {A : Type u} (Φb : EpistemicLit A → Bool) (X Y : A → Bool) :
    RuleDisjunct A → Bool
  | .headAtom a => Y a
  | .bodyElem (.lit (a, true)) => !(Y a)
  | .bodyElem (.lit (a, false)) => X a
  | .bodyElem (.epistemic ⟨(a, true)⟩) => !(Φb ⟨(a, true)⟩ || !(X a))
  | .bodyElem (.epistemic ⟨(a, false)⟩) => !(Φb ⟨(a, false)⟩ || Y a)
  | .bodyElem (.negEpistemic ⟨(a, true)⟩) => Φb ⟨(a, true)⟩ || !(Y a)
  | .bodyElem (.negEpistemic ⟨(a, false)⟩) => Φb ⟨(a, false)⟩ || X a

@[simp] theorem RuleDisjunct.evalBool_headAtom {A : Type u} (Φb : EpistemicLit A → Bool)
    (X Y : A → Bool) (a : A) :
    RuleDisjunct.evalBool Φb X Y (.headAtom a) = Y a := by rfl

@[simp] theorem RuleDisjunct.evalBool_lit_pos {A : Type u} (Φb : EpistemicLit A → Bool)
    (X Y : A → Bool) (a : A) :
    RuleDisjunct.evalBool Φb X Y (.bodyElem (.lit (a, true))) = !(Y a) := by rfl

@[simp] theorem RuleDisjunct.evalBool_lit_neg {A : Type u} (Φb : EpistemicLit A → Bool)
    (X Y : A → Bool) (a : A) :
    RuleDisjunct.evalBool Φb X Y (.bodyElem (.lit (a, false))) = X a := by rfl

@[simp] theorem RuleDisjunct.evalBool_epistemic_pos {A : Type u} (Φb : EpistemicLit A → Bool)
    (X Y : A → Bool) (a : A) :
    RuleDisjunct.evalBool Φb X Y (.bodyElem (.epistemic ⟨(a, true)⟩)) =
      !(Φb ⟨(a, true)⟩ || !(X a)) := by rfl

@[simp] theorem RuleDisjunct.evalBool_epistemic_neg {A : Type u} (Φb : EpistemicLit A → Bool)
    (X Y : A → Bool) (a : A) :
    RuleDisjunct.evalBool Φb X Y (.bodyElem (.epistemic ⟨(a, false)⟩)) =
      !(Φb ⟨(a, false)⟩ || Y a) := by rfl

@[simp] theorem RuleDisjunct.evalBool_negEpistemic_pos {A : Type u} (Φb : EpistemicLit A → Bool)
    (X Y : A → Bool) (a : A) :
    RuleDisjunct.evalBool Φb X Y (.bodyElem (.negEpistemic ⟨(a, true)⟩)) =
      (Φb ⟨(a, true)⟩ || !(Y a)) := by rfl

@[simp] theorem RuleDisjunct.evalBool_negEpistemic_neg {A : Type u} (Φb : EpistemicLit A → Bool)
    (X Y : A → Bool) (a : A) :
    RuleDisjunct.evalBool Φb X Y (.bodyElem (.negEpistemic ⟨(a, false)⟩)) =
      (Φb ⟨(a, false)⟩ || X a) := by rfl

/-- Boolean satisfaction of `r` matches FLP-reduct satisfaction when `Y ⊆ X`. -/
theorem RuleDisjunct.evalBool_eq_true_iff {A : Type u} (Φ : Set (EpistemicLit A))
    (Φb : EpistemicLit A → Bool) (hΦ : ∀ e, Φb e = true ↔ e ∈ Φ)
    (X Y : A → Bool) (d : RuleDisjunct A) :
    d.evalBool Φb X Y = true ↔
      match d with
      | .headAtom a => a ∈ {a | Y a = true}
      | .bodyElem b => ¬ (b.reduct Φ).HoldsInPair {a | X a = true} {a | Y a = true} := by
  cases d with
  | headAtom a => simp [evalBool]
  | bodyElem b =>
    dsimp only
    rw [ElpBodyElem.not_holdsInPair_reduct_iff]
    cases b with
    | lit l =>
      rcases l with ⟨a, pol⟩
      cases pol <;> simp [evalBool]
    | epistemic e =>
      rcases e with ⟨⟨a, pol⟩⟩
      cases pol
      · cases h1 : Φb ⟨(a, false)⟩ <;> cases h2 : Y a <;> simp [evalBool, ← hΦ, h1, h2]
      · cases h1 : Φb ⟨(a, true)⟩ <;> cases h2 : X a <;> simp [evalBool, ← hΦ, h1, h2]
    | negEpistemic e =>
      rcases e with ⟨⟨a, pol⟩⟩
      cases pol
      · cases h1 : Φb ⟨(a, false)⟩ <;> cases h2 : X a <;> simp [evalBool, ← hΦ, h1, h2]
      · cases h1 : Φb ⟨(a, true)⟩ <;> cases h2 : Y a <;> simp [evalBool, ← hΦ, h1, h2]

/-- Atoms emitted by one step `j` of `B_sat^r` (lines 682–705), with 4-ary `or` split into two
ternary `or` atoms using helper variable `hAux ruleIdx j`. -/
def bSatStepAtoms {A : Type u} (ruleIdx j : ℕ) (varX varY : A → RedVar A)
    (prev next : RedTerm A) : RuleDisjunct A → List (RedNGAtom A)
  | .headAtom a =>
      [ngOr prev (.var (varY a)) next]
  | .bodyElem (.lit (a, true)) =>
      [ngOr prev (.oneSub (.var (varY a))) next]
  | .bodyElem (.lit (a, false)) =>
      [ngOr prev (.var (varX a)) next]
  | .bodyElem (.epistemic ⟨(a, true)⟩) =>
      [ngGuess (.const (.lit (a, true))) (.var (.nElit ruleIdx j)),
       ngOr (.var (.nElit ruleIdx j)) (.oneSub (.var (varX a))) (.var (.tAux ruleIdx j)),
       ngOr prev (.oneSub (.var (.tAux ruleIdx j))) next]
  | .bodyElem (.epistemic ⟨(a, false)⟩) =>
      [ngGuess (.const (.lit (a, false))) (.var (.nElit ruleIdx j)),
       ngOr (.var (.nElit ruleIdx j)) (.var (varY a)) (.var (.tAux ruleIdx j)),
       ngOr prev (.oneSub (.var (.tAux ruleIdx j))) next]
  | .bodyElem (.negEpistemic ⟨(a, true)⟩) =>
      [ngGuess (.const (.lit (a, true))) (.var (.nElit ruleIdx j)),
       ngOr prev (.var (.nElit ruleIdx j)) (.var (.hAux ruleIdx j)),
       ngOr (.var (.hAux ruleIdx j)) (.oneSub (.var (varY a))) next]
  | .bodyElem (.negEpistemic ⟨(a, false)⟩) =>
      [ngGuess (.const (.lit (a, false))) (.var (.nElit ruleIdx j)),
       ngOr prev (.var (.nElit ruleIdx j)) (.var (.hAux ruleIdx j)),
       ngOr (.var (.hAux ruleIdx j)) (.var (varX a)) next]

@[simp] theorem bSatStepAtoms_headAtom {A : Type u} (ruleIdx j : ℕ) (varX varY : A → RedVar A)
    (prev next : RedTerm A) (a : A) :
    bSatStepAtoms ruleIdx j varX varY prev next (.headAtom a) =
      [ngOr prev (.var (varY a)) next] := by rfl

@[simp] theorem bSatStepAtoms_lit_pos {A : Type u} (ruleIdx j : ℕ) (varX varY : A → RedVar A)
    (prev next : RedTerm A) (a : A) :
    bSatStepAtoms ruleIdx j varX varY prev next (.bodyElem (.lit (a, true))) =
      [ngOr prev (.oneSub (.var (varY a))) next] := by rfl

@[simp] theorem bSatStepAtoms_lit_neg {A : Type u} (ruleIdx j : ℕ) (varX varY : A → RedVar A)
    (prev next : RedTerm A) (a : A) :
    bSatStepAtoms ruleIdx j varX varY prev next (.bodyElem (.lit (a, false))) =
      [ngOr prev (.var (varX a)) next] := by rfl

@[simp] theorem bSatStepAtoms_epistemic_pos {A : Type u} (ruleIdx j : ℕ)
    (varX varY : A → RedVar A) (prev next : RedTerm A) (a : A) :
    bSatStepAtoms ruleIdx j varX varY prev next (.bodyElem (.epistemic ⟨(a, true)⟩)) =
      [ngGuess (.const (.lit (a, true))) (.var (.nElit ruleIdx j)),
       ngOr (.var (.nElit ruleIdx j)) (.oneSub (.var (varX a))) (.var (.tAux ruleIdx j)),
       ngOr prev (.oneSub (.var (.tAux ruleIdx j))) next] := by rfl

@[simp] theorem bSatStepAtoms_epistemic_neg {A : Type u} (ruleIdx j : ℕ)
    (varX varY : A → RedVar A) (prev next : RedTerm A) (a : A) :
    bSatStepAtoms ruleIdx j varX varY prev next (.bodyElem (.epistemic ⟨(a, false)⟩)) =
      [ngGuess (.const (.lit (a, false))) (.var (.nElit ruleIdx j)),
       ngOr (.var (.nElit ruleIdx j)) (.var (varY a)) (.var (.tAux ruleIdx j)),
       ngOr prev (.oneSub (.var (.tAux ruleIdx j))) next] := by rfl

@[simp] theorem bSatStepAtoms_negEpistemic_pos {A : Type u} (ruleIdx j : ℕ)
    (varX varY : A → RedVar A) (prev next : RedTerm A) (a : A) :
    bSatStepAtoms ruleIdx j varX varY prev next (.bodyElem (.negEpistemic ⟨(a, true)⟩)) =
      [ngGuess (.const (.lit (a, true))) (.var (.nElit ruleIdx j)),
       ngOr prev (.var (.nElit ruleIdx j)) (.var (.hAux ruleIdx j)),
       ngOr (.var (.hAux ruleIdx j)) (.oneSub (.var (varY a))) next] := by rfl

@[simp] theorem bSatStepAtoms_negEpistemic_neg {A : Type u} (ruleIdx j : ℕ)
    (varX varY : A → RedVar A) (prev next : RedTerm A) (a : A) :
    bSatStepAtoms ruleIdx j varX varY prev next (.bodyElem (.negEpistemic ⟨(a, false)⟩)) =
      [ngGuess (.const (.lit (a, false))) (.var (.nElit ruleIdx j)),
       ngOr prev (.var (.nElit ruleIdx j)) (.var (.hAux ruleIdx j)),
       ngOr (.var (.hAux ruleIdx j)) (.var (varX a)) next] := by rfl

/-- Every atom emitted by `bSatStepAtoms` has arity at most 3. -/
theorem bSatStepAtoms_arity_le {A : Type u} (ruleIdx j : ℕ) (varX varY : A → RedVar A)
    (prev next : RedTerm A) (d : RuleDisjunct A) :
    ∀ a ∈ bSatStepAtoms ruleIdx j varX varY prev next d, a.arity ≤ 3 := by
  intro a ha
  cases d with
  | headAtom c => simp only [bSatStepAtoms_headAtom, List.mem_singleton] at ha; subst ha; simp
  | bodyElem be =>
    cases be with
    | lit l =>
      rcases l with ⟨c, pol⟩
      cases pol <;>
        (simp only [bSatStepAtoms_lit_neg, bSatStepAtoms_lit_pos, List.mem_singleton] at ha;
         subst ha; simp)
    | epistemic el =>
      rcases el with ⟨⟨c, pol⟩⟩
      cases pol <;>
        (simp only [bSatStepAtoms_epistemic_neg, bSatStepAtoms_epistemic_pos,
          List.mem_cons, List.not_mem_nil, or_false] at ha;
         rcases ha with rfl | rfl | rfl <;> simp)
    | negEpistemic el =>
      rcases el with ⟨⟨c, pol⟩⟩
      cases pol <;>
        (simp only [bSatStepAtoms_negEpistemic_neg, bSatStepAtoms_negEpistemic_pos,
          List.mem_cons, List.not_mem_nil, or_false] at ha;
         rcases ha with rfl | rfl | rfl <;> simp)

/-- Recursive chain implementing `B_sat^r` over a list of disjuncts starting from step `j` with
incoming accumulator term `prev` and final output term `finalTerm`. -/
def bSatChain {A : Type u} (ruleIdx : ℕ) (varX varY : A → RedVar A)
    (finalTerm : RedTerm A) : ℕ → RedTerm A → List (RuleDisjunct A) → List (RedNGAtom A)
  | _, prev, [] =>
      [ngOr prev (bitTerm false) finalTerm]
  | j, prev, [d] =>
      bSatStepAtoms ruleIdx j varX varY prev finalTerm d
  | j, prev, d :: d' :: rest =>
      let next := NGTerm.var (RedVar.rAcc ruleIdx (j + 1))
      bSatStepAtoms ruleIdx j varX varY prev next d ++
        bSatChain ruleIdx varX varY finalTerm (j + 1) next (d' :: rest)

@[simp] theorem bSatChain_nil {A : Type u} (ruleIdx j : ℕ) (varX varY : A → RedVar A)
    (finalTerm prev : RedTerm A) :
    bSatChain ruleIdx varX varY finalTerm j prev [] = [ngOr prev (bitTerm false) finalTerm] := by
  rfl

@[simp] theorem bSatChain_singleton {A : Type u} (ruleIdx j : ℕ) (varX varY : A → RedVar A)
    (finalTerm prev : RedTerm A) (d : RuleDisjunct A) :
    bSatChain ruleIdx varX varY finalTerm j prev [d] =
      bSatStepAtoms ruleIdx j varX varY prev finalTerm d := by
  rfl

@[simp] theorem bSatChain_cons_cons {A : Type u} (ruleIdx j : ℕ) (varX varY : A → RedVar A)
    (finalTerm prev : RedTerm A) (d d' : RuleDisjunct A) (rest : List (RuleDisjunct A)) :
    bSatChain ruleIdx varX varY finalTerm j prev (d :: d' :: rest) =
      bSatStepAtoms ruleIdx j varX varY prev (.var (.rAcc ruleIdx (j + 1))) d ++
        bSatChain ruleIdx varX varY finalTerm (j + 1)
          (.var (.rAcc ruleIdx (j + 1))) (d' :: rest) := by
  rfl

/-- Every atom emitted by `bSatChain` has arity at most 3. -/
theorem bSatChain_arity_le {A : Type u} (ruleIdx : ℕ) (varX varY : A → RedVar A)
    (finalTerm : RedTerm A) (ds : List (RuleDisjunct A)) (j : ℕ) (prev : RedTerm A) :
    ∀ a ∈ bSatChain ruleIdx varX varY finalTerm j prev ds, a.arity ≤ 3 := by
  induction ds generalizing j prev with
  | nil =>
    intro a ha
    simp only [bSatChain_nil, List.mem_singleton] at ha
    subst ha; simp
  | cons d rest ih =>
    cases rest with
    | nil =>
      intro a ha
      exact bSatStepAtoms_arity_le ruleIdx j varX varY prev finalTerm d a ha
    | cons d' tail =>
      intro a ha
      rw [bSatChain_cons_cons, List.mem_append] at ha
      rcases ha with h1 | h2
      · exact bSatStepAtoms_arity_le ruleIdx j varX varY prev _ d a h1
      · exact ih (j + 1) _ a h2

/-- The core satisfaction shorthand `B_sat^r(varX, varY, finalTerm)` from lines 682–705. -/
def bSatAtoms {A : Type u} (ruleIdx : ℕ) (varX varY : A → RedVar A)
    (finalTerm : RedTerm A) (r : ElpRule A) : List (RedNGAtom A) :=
  bSatChain ruleIdx varX varY finalTerm 0 (bitTerm false) r.disjuncts

/-- Characterization of `bSatAtoms` via `bSatChain` on `r.disjuncts`. -/
theorem bSatAtoms_eq_chain {A : Type u} (ruleIdx : ℕ) (varX varY : A → RedVar A)
    (finalTerm : RedTerm A) (r : ElpRule A) :
    bSatAtoms ruleIdx varX varY finalTerm r =
      bSatChain ruleIdx varX varY finalTerm 0 (bitTerm false) r.disjuncts := by
  rfl

/-- Every atom emitted by `bSatAtoms` has arity at most 3. -/
theorem bSatAtoms_arity_le {A : Type u} (ruleIdx : ℕ) (varX varY : A → RedVar A)
    (finalTerm : RedTerm A) (r : ElpRule A) :
    ∀ a ∈ bSatAtoms ruleIdx varX varY finalTerm r, a.arity ≤ 3 :=
  bSatChain_arity_le ruleIdx varX varY finalTerm r.disjuncts 0 (bitTerm false)

/-- The shorthand `H_val^C(A) = v_C(A, 1) ∨ v_C(A, 0)` (line 651). -/
def hValHead {A : Type u} (ctx : RedCtx A) : List (RedNGAtom A) :=
  [ngVal ctx (.var .atomArg) (bitTerm true), ngVal ctx (.var .atomArg) (bitTerm false)]

@[simp] theorem hValHead_length {A : Type u} (ctx : RedCtx A) : (hValHead ctx).length = 2 := by
  rfl

/-- Membership characterization for `hValHead`. -/
theorem mem_hValHead_iff {A : Type u} (ctx : RedCtx A) (a : RedNGAtom A) :
    a ∈ hValHead ctx ↔
      a = ngVal ctx (.var .atomArg) (bitTerm true) ∨
      a = ngVal ctx (.var .atomArg) (bitTerm false) := by
  simp [hValHead]

/-- Every atom in `hValHead` has arity at most 2. -/
theorem hValHead_arity_le {A : Type u} (ctx : RedCtx A) :
    ∀ a ∈ hValHead ctx, a.arity ≤ 2 := by
  intro a ha
  rw [mem_hValHead_iff] at ha
  rcases ha with rfl | rfl <;> simp

/-- Exact total syntactic size of `hValHead`. -/
theorem hValHead_atomsSize {A : Type u} (ctx : RedCtx A) :
    ((hValHead ctx).map NGAtom.size).sum = 6 := by
  simp [hValHead]

/-- Evaluation of `hValHead` under any substitution `θ`. -/
theorem mapM_eval_hValHead_eq_some_iff {A : Type u} (ctx : RedCtx A)
    (θ : RedVar A → RedDom A) (gs : List (RedGroundAtom A)) :
    (hValHead ctx).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ↔
      gs = [⟨.v ctx, [θ .atomArg, .bit true]⟩, ⟨.v ctx, [θ .atomArg, .bit false]⟩] := by
  have h1 : (ngVal ctx (.var .atomArg) (bitTerm true)).eval RedDom.ofBit RedDom.asBit θ =
      some ⟨.v ctx, [θ .atomArg, .bit true]⟩ :=
    eval_ngVal_of_eval (NGTerm.eval_var ..) (eval_bitTerm θ true)
  have h0 : (ngVal ctx (.var .atomArg) (bitTerm false)).eval RedDom.ofBit RedDom.asBit θ =
      some ⟨.v ctx, [θ .atomArg, .bit false]⟩ :=
    eval_ngVal_of_eval (NGTerm.eval_var ..) (eval_bitTerm θ false)
  simp only [hValHead, List.mapM_cons, List.mapM_nil, h1, h0, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Option.some.injEq, eq_comm]

/-- Evaluation of `hValHead` when `θ .atomArg = .atom a` yields
`[gVal ctx a true, gVal ctx a false]`. -/
theorem mapM_eval_hValHead_atom {A : Type u} (ctx : RedCtx A)
    {θ : RedVar A → RedDom A} {a : A} (hθ : θ .atomArg = .atom a) :
    (hValHead ctx).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) =
      some [gVal ctx a true, gVal ctx a false] := by
  have h := (mapM_eval_hValHead_eq_some_iff ctx θ [gVal ctx a true, gVal ctx a false]).2
  rw [hθ] at h
  exact h rfl

/-- The full extraction shorthand `B_val^C(X) = ⋀_{a_i ∈ A} v_C(a_i, X_i)` (line 658). -/
def bValAtoms {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A) : List (RedNGAtom A) :=
  (List.finRange n).map fun i ↦ ngVal ctx (.const (.atom (e i))) (.var (.x (e i)))

@[simp] theorem bValAtoms_length {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A) :
    (bValAtoms e ctx).length = n := by
  simp [bValAtoms]

/-- Membership characterization for `bValAtoms`. -/
theorem mem_bValAtoms_iff {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A)
    (a : RedNGAtom A) :
    a ∈ bValAtoms e ctx ↔ ∃ i : Fin n, a = ngVal ctx (.const (.atom (e i))) (.var (.x (e i))) := by
  simp only [bValAtoms, List.mem_map, List.mem_finRange, true_and, eq_comm]

/-- Every atom in `bValAtoms` has arity at most 2. -/
theorem bValAtoms_arity_le {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A) :
    ∀ a ∈ bValAtoms e ctx, a.arity ≤ 2 := by
  intro a ha
  obtain ⟨i, rfl⟩ := (mem_bValAtoms_iff e ctx a).1 ha
  simp

/-- Exact syntactic size of `bValAtoms`. -/
theorem bValAtoms_atomsSize {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A) :
    ((bValAtoms e ctx).map NGAtom.size).sum = 3 * n := by
  simp only [bValAtoms, List.map_map, Function.comp_def, ngVal_size, NGTerm.size_const,
    NGTerm.size_var]
  rw [sum_map_const_nat, List.length_finRange]

/-- Evaluation of `bValAtoms` always succeeds and yields the corresponding list of `v_C` atoms. -/
theorem mapM_eval_bValAtoms {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A)
    (θ : RedVar A → RedDom A) :
    (bValAtoms e ctx).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) =
      some ((List.finRange n).map fun i ↦ ⟨.v ctx, [.atom (e i), θ (.x (e i))]⟩) := by
  unfold bValAtoms
  have haux : ∀ l : List (Fin n),
      (l.map fun i ↦ ngVal ctx (.const (.atom (e i))) (.var (.x (e i)))).mapM
        (NGAtom.eval RedDom.ofBit RedDom.asBit θ) =
      some (l.map fun i ↦ (⟨.v ctx, [.atom (e i), θ (.x (e i))]⟩ : RedGroundAtom A)) := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      have hi := eval_ngVal_of_eval (ctx := ctx) (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ
        (.atom (e i))) (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ (.x (e i)))
      simp [hi, ih]
  exact haux (List.finRange n)

/-- Rule-scoped extraction shorthand `B_val^{C, r}(X) = ⋀_{a ∈ atoms(r)} v_C(a, X_a)` used in the
linear-size repaired reduction. -/
def bValRuleAtoms {A : Type u} (ctx : RedCtx A) (r : ElpRule A) : List (RedNGAtom A) :=
  r.atoms.map fun a ↦ ngVal ctx (.const (.atom a)) (.var (.x a))

@[simp] theorem bValRuleAtoms_length {A : Type u} (ctx : RedCtx A) (r : ElpRule A) :
    (bValRuleAtoms ctx r).length = r.atoms.length := by
  simp [bValRuleAtoms]

/-- Membership characterization for `bValRuleAtoms`. -/
theorem mem_bValRuleAtoms_iff {A : Type u} (ctx : RedCtx A) (r : ElpRule A) (a : RedNGAtom A) :
    a ∈ bValRuleAtoms ctx r ↔ ∃ x ∈ r.atoms, a = ngVal ctx (.const (.atom x)) (.var (.x x)) := by
  simp only [bValRuleAtoms, List.mem_map, eq_comm]

/-- Every atom in `bValRuleAtoms` has arity at most 2. -/
theorem bValRuleAtoms_arity_le {A : Type u} (ctx : RedCtx A) (r : ElpRule A) :
    ∀ a ∈ bValRuleAtoms ctx r, a.arity ≤ 2 := by
  intro a ha
  obtain ⟨x, _, rfl⟩ := (mem_bValRuleAtoms_iff ctx r a).1 ha
  simp

/-- Exact syntactic size of `bValRuleAtoms`. -/
theorem bValRuleAtoms_atomsSize {A : Type u} (ctx : RedCtx A) (r : ElpRule A) :
    ((bValRuleAtoms ctx r).map NGAtom.size).sum = 3 * r.atoms.length := by
  simp only [bValRuleAtoms, List.map_map, Function.comp_def, ngVal_size, NGTerm.size_const,
    NGTerm.size_var]
  exact sum_map_const_nat r.atoms 3

/-- Evaluation of `bValRuleAtoms` succeeds and yields the corresponding list of `v_C` atoms. -/
theorem mapM_eval_bValRuleAtoms {A : Type u} (ctx : RedCtx A) (r : ElpRule A)
    (θ : RedVar A → RedDom A) :
    (bValRuleAtoms ctx r).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) =
      some (r.atoms.map fun x ↦ ⟨.v ctx, [.atom x, θ (.x x)]⟩) := by
  unfold bValRuleAtoms
  have haux : ∀ l : List A,
      (l.map fun x ↦ ngVal ctx (.const (.atom x)) (.var (.x x))).mapM
        (NGAtom.eval RedDom.ofBit RedDom.asBit θ) =
      some (l.map fun x ↦ (⟨.v ctx, [.atom x, θ (.x x)]⟩ : RedGroundAtom A)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      have hx := eval_ngVal_of_eval (ctx := ctx) (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ
        (.atom x)) (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ (.x x))
      simp [hx, ih]
  exact haux r.atoms

/-- Recursive chain implementing `B_ss(X, Y)` (lines 735–740) over an ordered list of atoms. -/
def bSsChain {A : Type u} : ℕ → RedTerm A → List A → List (RedNGAtom A)
  | _, prev, [] =>
      [ngOr prev (bitTerm false) (bitTerm true)]
  | _, prev, [a] =>
      [ngLeq (.var (.y a)) (.var (.x a)),
       ngOr prev (.bitSub (.var (.x a)) (.var (.y a))) (bitTerm true)]
  | j, prev, a :: a' :: rest =>
      let next := NGTerm.var (RedVar.ssN (j + 1))
      [ngLeq (.var (.y a)) (.var (.x a)),
       ngOr prev (.bitSub (.var (.x a)) (.var (.y a))) next] ++
        bSsChain (j + 1) next (a' :: rest)

@[simp] theorem bSsChain_nil {A : Type u} (j : ℕ) (prev : RedTerm A) :
    bSsChain j prev ([] : List A) = [ngOr prev (bitTerm false) (bitTerm true)] := by rfl

@[simp] theorem bSsChain_singleton {A : Type u} (j : ℕ) (prev : RedTerm A) (a : A) :
    bSsChain j prev [a] =
      [ngLeq (.var (.y a)) (.var (.x a)),
       ngOr prev (.bitSub (.var (.x a)) (.var (.y a))) (bitTerm true)] := by rfl

@[simp] theorem bSsChain_cons_cons {A : Type u} (j : ℕ) (prev : RedTerm A) (a a' : A)
    (rest : List A) :
    bSsChain j prev (a :: a' :: rest) =
      [ngLeq (.var (.y a)) (.var (.x a)),
       ngOr prev (.bitSub (.var (.x a)) (.var (.y a))) (.var (.ssN (j + 1)))] ++
        bSsChain (j + 1) (.var (.ssN (j + 1))) (a' :: rest) := by rfl

/-- Every atom emitted by `bSsChain` has arity at most 3. -/
theorem bSsChain_arity_le {A : Type u} (l : List A) (j : ℕ) (prev : RedTerm A) :
    ∀ a ∈ bSsChain j prev l, a.arity ≤ 3 := by
  induction l generalizing j prev with
  | nil =>
    intro a ha; simp only [bSsChain_nil, List.mem_singleton] at ha; subst ha; simp
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro a ha
      simp only [bSsChain_singleton, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp
    | cons x' tail =>
      intro a ha
      rw [bSsChain_cons_cons, List.mem_append] at ha
      rcases ha with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp
      · exact ih (j + 1) _ a h2

/-- The strict-subset shorthand `B_ss(X, Y)` over `A = {e 0, ..., e (n-1)}` (lines 735–740). -/
def bSsAtoms {A : Type u} {n : ℕ} (e : Fin n ≃ A) : List (RedNGAtom A) :=
  bSsChain 0 (bitTerm false) ((List.finRange n).map e)

/-- Characterization of `bSsAtoms` via `bSsChain`. -/
theorem bSsAtoms_eq_chain {A : Type u} {n : ℕ} (e : Fin n ≃ A) :
    bSsAtoms e = bSsChain 0 (bitTerm false) ((List.finRange n).map e) := by rfl

/-- Every atom in `bSsAtoms` has arity at most 3. -/
theorem bSsAtoms_arity_le {A : Type u} {n : ℕ} (e : Fin n ≃ A) :
    ∀ a ∈ bSsAtoms e, a.arity ≤ 3 :=
  bSsChain_arity_le ((List.finRange n).map e) 0 (bitTerm false)

/-- For every atom `a : A`, the order check `leq(Y_a, X_a)` occurs in `bSsAtoms e`. -/
theorem mem_bSsAtoms_leq {A : Type u} {n : ℕ} (e : Fin n ≃ A) (a : A) :
    ngLeq (.var (.y a)) (.var (.x a)) ∈ bSsAtoms e := by
  have hchain : ∀ (l : List A) (j : ℕ) (prev : RedTerm A), a ∈ l →
      ngLeq (.var (.y a)) (.var (.x a)) ∈ bSsChain j prev l := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
      intro j prev h
      cases rest with
      | nil =>
        have hax : a = x := by simpa using h
        subst hax; simp
      | cons x' rest' =>
        rcases List.mem_cons.1 h with rfl | h'
        · simp
        · rw [bSsChain_cons_cons, List.mem_append]
          exact Or.inr (ih (j + 1) _ h')
  have haMem : a ∈ (List.finRange n).map e :=
    List.mem_map.2 ⟨e.symm a, List.mem_finRange _, e.apply_symm_apply a⟩
  exact hchain _ 0 (bitTerm false) haMem

/-- Conjunction `⋀_{r ∈ R} B_sat^r(X, Y, 1)` with distinct rule indices. -/
def allRulesBSat {A : Type u} (P : ELP A) : List (RedNGAtom A) :=
  (P.rules.zipIdx).flatMap fun ⟨r, idx⟩ ↦
    bSatAtoms idx RedVar.x RedVar.y (bitTerm true) r

/-- Membership characterization for `allRulesBSat`. -/
theorem mem_allRulesBSat_iff {A : Type u} (P : ELP A) (a : RedNGAtom A) :
    a ∈ allRulesBSat P ↔
      ∃ p ∈ P.rules.zipIdx, a ∈ bSatAtoms p.2 RedVar.x RedVar.y (bitTerm true) p.1 := by
  simp [allRulesBSat]

/-- Every atom in `allRulesBSat` has arity at most 3. -/
theorem allRulesBSat_arity_le {A : Type u} (P : ELP A) :
    ∀ a ∈ allRulesBSat P, a.arity ≤ 3 := by
  intro a ha
  obtain ⟨⟨r, idx⟩, _, h⟩ := (mem_allRulesBSat_iff P a).1 ha
  exact bSatAtoms_arity_le idx RedVar.x RedVar.y (bitTerm true) r a h

/-- Syntactic size decomposition of `allRulesBSat`. -/
theorem allRulesBSat_atomsSize {A : Type u} (P : ELP A) :
    ((allRulesBSat P).map NGAtom.size).sum =
      ((P.rules.zipIdx).map fun p ↦
        ((bSatAtoms p.2 RedVar.x RedVar.y (bitTerm true) p.1).map NGAtom.size).sum).sum := by
  exact sum_map_flatMap_nat P.rules.zipIdx
    (fun p ↦ bSatAtoms p.2 RedVar.x RedVar.y (bitTerm true) p.1) NGAtom.size

/-- Evaluation of `allRulesBSat` into a target set `I`. -/
theorem exists_mapM_eval_allRulesBSat_subset_iff {A : Type u} (P : ELP A)
    (θ : RedVar A → RedDom A) (I : Set (RedGroundAtom A)) :
    (∃ gs, (allRulesBSat P).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧
        ∀ g ∈ gs, g ∈ I) ↔
      ∀ p ∈ P.rules.zipIdx,
        ∃ gs, (bSatAtoms p.2 RedVar.x RedVar.y (bitTerm true) p.1).mapM
          (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧ ∀ g ∈ gs, g ∈ I := by
  have hflat : ∀ (l : List (ElpRule A × ℕ)),
      (∃ gs, (l.flatMap fun p ↦ bSatAtoms p.2 RedVar.x RedVar.y (bitTerm true) p.1).mapM
          (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧ ∀ g ∈ gs, g ∈ I) ↔
      ∀ p ∈ l, ∃ gs, (bSatAtoms p.2 RedVar.x RedVar.y (bitTerm true) p.1).mapM
          (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧ ∀ g ∈ gs, g ∈ I := by
    intro l
    induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨gs, hgs, hgsI⟩
        rw [List.mapM_append] at hgs
        cases h1 : (bSatAtoms p.2 RedVar.x RedVar.y (bitTerm true) p.1).mapM
            (NGAtom.eval RedDom.ofBit RedDom.asBit θ) with
        | none => simp [h1] at hgs
        | some gs1 =>
          cases h2 : (rest.flatMap fun q ↦ bSatAtoms q.2 RedVar.x RedVar.y (bitTerm true) q.1).mapM
              (NGAtom.eval RedDom.ofBit RedDom.asBit θ) with
          | none => simp [h1, h2] at hgs
          | some gs2 =>
            have hEq : gs1 ++ gs2 = gs := by simpa [h1, h2] using hgs
            subst hEq
            exact ⟨⟨gs1, rfl, fun g hg ↦ hgsI g (List.mem_append_left _ hg)⟩,
              ih.1 ⟨gs2, h2, fun g hg ↦ hgsI g (List.mem_append_right _ hg)⟩⟩
      · rintro ⟨⟨gs1, h1, h1I⟩, hrest⟩
        obtain ⟨gs2, h2, h2I⟩ := ih.2 hrest
        refine ⟨gs1 ++ gs2, by rw [List.mapM_append, h1, h2]; rfl, fun g hg ↦ ?_⟩
        rcases List.mem_append.1 hg with hg1 | hg2
        · exact h1I g hg1
        · exact h2I g hg2
  exact hflat P.rules.zipIdx

/-- The GL/FLP-reduct check shorthand `B_red^C` (lines 768–770). -/
def bRedAtoms {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A) :
    List (RedNGAtom A) :=
  bValAtoms e ctx ++ bSsAtoms e ++ allRulesBSat P

/-- Append decomposition of `bRedAtoms`. -/
theorem bRedAtoms_eq_append {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A) :
    bRedAtoms e ctx P = bValAtoms e ctx ++ bSsAtoms e ++ allRulesBSat P := by rfl

/-- Every atom in `bRedAtoms` has arity at most 3. -/
theorem bRedAtoms_arity_le {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A) :
    ∀ a ∈ bRedAtoms e ctx P, a.arity ≤ 3 := by
  intro a ha
  rw [bRedAtoms_eq_append, List.mem_append, List.mem_append] at ha
  rcases ha with (h1 | h2) | h3
  · exact Nat.le_trans (bValAtoms_arity_le e ctx a h1) (by omega)
  · exact bSsAtoms_arity_le e a h2
  · exact allRulesBSat_arity_le P a h3

/-- Exact syntactic size decomposition of `bRedAtoms`. -/
theorem bRedAtoms_atomsSize {A : Type u} {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A) :
    ((bRedAtoms e ctx P).map NGAtom.size).sum =
      ((bValAtoms e ctx).map NGAtom.size).sum + ((bSsAtoms e).map NGAtom.size).sum +
        ((allRulesBSat P).map NGAtom.size).sum := by
  simp only [bRedAtoms, List.map_append, List.sum_append]

end Papers.arxiv_2001_01089
