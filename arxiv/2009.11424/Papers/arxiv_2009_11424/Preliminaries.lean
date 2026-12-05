module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anggha Nugraha, Maarten McKubre-Jordens,
   Hannes Diener, "Na\"ive Infinitesimal Analysis: Its Construction and Its Properties",
   arXiv:2009.11424, https://arxiv.org/abs/2009.11424. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2009_11424.Defs

import Mathlib.ModelTheory.Ultraproducts

/-!
# Formal Languages, Hyperreals, Paraconsistent Logic, Ordered-Field Axioms, and Grossone

This module formalizes the background and foundational constructions of the paper under standard
Lean axioms: first-order languages and models for `ℤ`, `ℝ`, and `ℝ*`; hyperreal extensions of
relations and functions and Łoś's transfer principle; well-ordering failure on infinite
hypernaturals; paraconsistent consequence relations witnessed by Priest's three-valued logic
**LP**; ordered-field axioms and the inconsistency of combining completeness or the Archimedean
property with nonzero infinitesimals; models for Chunk 1 (`Rzl`) and Chunk 2 (`ℝ`); explicit
multiplicative inverses in `Rzl`; and the Grossone model equations.
-/

public section

namespace Papers.arxiv_2009_11424

noncomputable section

open FirstOrder FirstOrder.Language Filter

/-! ### Formal Languages and Models for `ℤ`, `ℝ`, and `ℝ*` -/

/-- Function symbols of the first-order language over `ℤ`: integer constants, unary squaring,
binary addition, and binary multiplication. -/
inductive LangIntFunc : ℕ → Type
  | const (k : ℤ) : LangIntFunc 0
  | sq : LangIntFunc 1
  | add : LangIntFunc 2
  | mul : LangIntFunc 2

/-- Relation symbols of the first-order language over `ℤ`: unary positivity and binary equality. -/
inductive LangIntRel : ℕ → Type
  | pos : LangIntRel 1
  | eqRel : LangIntRel 2

/-- The first-order language over the integers. -/
@[expose] def langInt : Language.{0, 0} where
  Functions := LangIntFunc
  Relations := LangIntRel

theorem langInt_def : langInt = ⟨LangIntFunc, LangIntRel⟩ := by rfl

/-- Standard `langInt`-structure on `ℤ`. -/
scoped instance instLangIntStructureInt : langInt.Structure ℤ where
  funMap {n} f v :=
    match n, f with
    | 0, LangIntFunc.const k => k
    | 1, LangIntFunc.sq => (v 0) ^ 2
    | 2, LangIntFunc.add => v 0 + v 1
    | 2, LangIntFunc.mul => v 0 * v 1
  RelMap {n} r v :=
    match n, r with
    | 1, LangIntRel.pos => 0 < v 0
    | 2, LangIntRel.eqRel => v 0 = v 1

/-- The sentence $\forall x, P(q(x))$ ("squaring any integer yields a positive integer"). -/
def langIntSqPosSentence : langInt.Sentence :=
  BoundedFormula.all
    (BoundedFormula.rel LangIntRel.pos ![Term.func LangIntFunc.sq ![Term.var (Sum.inr 0)] ])

theorem realize_langIntSqPosSentence :
    (ℤ ⊨ langIntSqPosSentence) ↔ ∀ x : ℤ, 0 < x ^ 2 := by
  simp only [langIntSqPosSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
  rfl

/-- Function symbols of the full first-order language of `ℝ`: `0`-ary constants are real numbers
and `(n + 1)`-ary symbols are all functions `(Fin (n + 1) → ℝ) → ℝ`. -/
@[expose] def LangRealFunc : ℕ → Type
  | 0 => ℝ
  | n + 1 => (Fin (n + 1) → ℝ) → ℝ

/-- The full first-order language of `ℝ` with a constant for every real number and symbols for
every finitary function and relation on `ℝ`. -/
@[expose] def langReal : Language.{0, 0} where
  Functions := LangRealFunc
  Relations n := (Fin n → ℝ) → Prop

theorem langReal_def : langReal = ⟨LangRealFunc, fun n => (Fin n → ℝ) → Prop⟩ := by rfl

/-- Standard `langReal`-structure on `ℝ`. -/
scoped instance instLangRealStructureReal : langReal.Structure ℝ where
  funMap {n} f v :=
    match n, f with
    | 0, r => r
    | _ + 1, g => g v
  RelMap {_} R v := R v

/-- The real number system `ℝ` is a model of `langReal`. -/
theorem reals_as_model : Nonempty (langReal.Structure ℝ) :=
  ⟨instLangRealStructureReal⟩

/-- Extension of a `k`-ary relation `R` on `ℝ` to `ℝ*` via the hyperfilter on `ℕ`. -/
def extRel {k : ℕ} (R : (Fin k → ℝ) → Prop) (v : Fin k → ℝ*) : Prop :=
  ∀ᶠ n in Filter.hyperfilter ℕ,
    R (fun i => Classical.choose (Hyperreal.ofSeq_surjective (v i)) n)

theorem extRel_def {k : ℕ} (R : (Fin k → ℝ) → Prop) (v : Fin k → ℝ*) :
    extRel R v = (∀ᶠ n in Filter.hyperfilter ℕ,
      R (fun i => Classical.choose (Hyperreal.ofSeq_surjective (v i)) n)) := by rfl

/-- Extension of a `k`-ary function `f` on `ℝ` to `ℝ*` via coordinatewise application on
representing sequences. -/
def extFun {k : ℕ} (f : (Fin k → ℝ) → ℝ) (v : Fin k → ℝ*) : ℝ* :=
  Hyperreal.ofSeq fun n =>
    f (fun i => Classical.choose (Hyperreal.ofSeq_surjective (v i)) n)

theorem extFun_def {k : ℕ} (f : (Fin k → ℝ) → ℝ) (v : Fin k → ℝ*) :
    extFun f v = Hyperreal.ofSeq (fun n =>
      f (fun i => Classical.choose (Hyperreal.ofSeq_surjective (v i)) n)) := by rfl

private theorem ofSeq_eq_ofSeq_iff {f g : ℕ → ℝ} :
    Hyperreal.ofSeq f = Hyperreal.ofSeq g ↔ ∀ᶠ n in Filter.hyperfilter ℕ, f n = g n :=
  Filter.Germ.coe_eq

/-- `extRel` is independent of the choice of representing sequences. -/
theorem extRel_ofSeq {k : ℕ} (R : (Fin k → ℝ) → Prop) (f : Fin k → ℕ → ℝ) :
    extRel R (fun i => Hyperreal.ofSeq (f i)) ↔
      ∀ᶠ n in Filter.hyperfilter ℕ, R (fun i => f i n) := by
  have hall : ∀ᶠ n in Filter.hyperfilter ℕ, ∀ i : Fin k,
      Classical.choose (Hyperreal.ofSeq_surjective (Hyperreal.ofSeq (f i))) n = f i n :=
    Filter.eventually_all.mpr fun i => ofSeq_eq_ofSeq_iff.mp
      (Classical.choose_spec (Hyperreal.ofSeq_surjective (Hyperreal.ofSeq (f i))))
  rw [extRel_def]
  exact Filter.eventually_congr <| hall.mono fun n hn => by rw [show
    (fun i => Classical.choose (Hyperreal.ofSeq_surjective (Hyperreal.ofSeq (f i))) n) =
      fun i => f i n from funext hn]

/-- `extFun` is independent of the choice of representing sequences. -/
theorem extFun_ofSeq {k : ℕ} (f : (Fin k → ℝ) → ℝ) (g : Fin k → ℕ → ℝ) :
    extFun f (fun i => Hyperreal.ofSeq (g i)) =
      Hyperreal.ofSeq (fun n => f (fun i => g i n)) := by
  have hall : ∀ᶠ n in Filter.hyperfilter ℕ, ∀ i : Fin k,
      Classical.choose (Hyperreal.ofSeq_surjective (Hyperreal.ofSeq (g i))) n = g i n :=
    Filter.eventually_all.mpr fun i => ofSeq_eq_ofSeq_iff.mp
      (Classical.choose_spec (Hyperreal.ofSeq_surjective (Hyperreal.ofSeq (g i))))
  rw [extFun_def, ofSeq_eq_ofSeq_iff]
  exact hall.mono fun n hn => congrArg f (funext hn)

/-- The sequence `(1, 2, 3, ...)` in `ℝ*` satisfies the extended integer predicate. -/
theorem hyperinteger_example :
    extRel (fun v : Fin 1 → ℝ => ∃ m : ℤ, v 0 = m)
      ![Hyperreal.ofSeq (fun n : ℕ => ((n + 1 : ℕ) : ℝ))] := by
  have hvec : (![Hyperreal.ofSeq (fun n : ℕ => ((n + 1 : ℕ) : ℝ))] : Fin 1 → ℝ*) =
      fun _ => Hyperreal.ofSeq (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := by
    ext i; fin_cases i; rfl
  rw [hvec, extRel_ofSeq]
  exact Filter.Eventually.of_forall fun n => ⟨(n + 1 : ℤ), by push_cast; rfl⟩

/-- The extended sine function maps `(2, 4, 6, ...)` to `(sin 2, sin 4, sin 6, ...)`. -/
theorem hypersin_example :
    extFun (fun v : Fin 1 → ℝ => Real.sin (v 0))
      ![Hyperreal.ofSeq (fun n : ℕ => (2 * (n + 1) : ℝ))] =
      Hyperreal.ofSeq (fun n : ℕ => Real.sin (2 * (n + 1))) := by
  have hvec : (![Hyperreal.ofSeq (fun n : ℕ => (2 * (n + 1) : ℝ))] : Fin 1 → ℝ*) =
      fun _ => Hyperreal.ofSeq (fun n : ℕ => (2 * (n + 1) : ℝ)) := by
    ext i; fin_cases i; rfl
  rw [hvec, extFun_ofSeq]

/-- Canonical `langReal`-structure on `ℝ*` using `Hyperreal.ofReal`, `extFun`, and `extRel`. -/
scoped instance instLangRealStructureHyperreal : langReal.Structure ℝ* where
  funMap {n} f v :=
    match n, f with
    | 0, r => Hyperreal.ofReal r
    | _ + 1, g => extFun g v
  RelMap {_} R v := extRel R v

theorem isInfinitesimal_hyperreal_epsilon : IsInfinitesimal Hyperreal.epsilon := by
  rw [isInfinitesimal_def]
  intro n
  rw [abs_of_pos Hyperreal.epsilon_pos]
  have hcast : ((1 / (n : ℝ) : ℝ) : ℝ*) = (1 : ℝ*) / (n : ℝ*) := by
    rw [Hyperreal.coe_div, Hyperreal.coe_one]
    exact congrArg ((1 : ℝ*) / ·) (map_natCast Hyperreal.coeRingHom (n : ℕ))
  rw [← hcast]
  exact Hyperreal.epsilon_lt_of_pos (div_pos one_pos (Nat.cast_pos.mpr n.pos))

theorem isInfinite_hyperreal_omega : IsInfinite Hyperreal.omega := by
  rw [isInfinite_def]
  intro n
  rw [Hyperreal.abs_omega]
  have hcast : ((n : ℝ) : ℝ*) = (n : ℝ*) := map_natCast Hyperreal.coeRingHom n
  rw [← hcast]
  exact Hyperreal.coe_lt_omega (n : ℝ)

/-- The hyperreal field `ℝ*` is a model of `langReal` containing nonzero infinitesimals and
infinite numbers. -/
theorem hyperreal_is_model_with_infinitesimals_and_infinities :
    Nonempty (langReal.Structure ℝ*) ∧
      (∃ ε : ℝ*, ε ≠ 0 ∧ IsInfinitesimal ε) ∧
      (∃ ω : ℝ*, IsInfinite ω) :=
  ⟨⟨instLangRealStructureHyperreal⟩,
    ⟨Hyperreal.epsilon, Hyperreal.epsilon_ne_zero, isInfinitesimal_hyperreal_epsilon⟩,
    ⟨Hyperreal.omega, isInfinite_hyperreal_omega⟩⟩

/-- The first-order transfer principle between `ℝ` and `ℝ*` in `langReal`. -/
def TransferPrinciple : Prop :=
  ∀ φ : langReal.Sentence, (ℝ ⊨ φ) ↔ (ℝ* ⊨ φ)

theorem transferPrinciple_def :
    TransferPrinciple = (∀ φ : langReal.Sentence, (ℝ ⊨ φ) ↔ (ℝ* ⊨ φ)) := by rfl

private abbrev RealUltraproduct : Type :=
  (Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ => ℝ)

private def toUltraproduct : ℝ* → RealUltraproduct :=
  Quotient.lift (fun f : ℕ → ℝ => (f : RealUltraproduct)) fun _ _ h => Quotient.sound h

private def ofUltraproduct : RealUltraproduct → ℝ* :=
  Quotient.lift (fun f : ℕ → ℝ => Hyperreal.ofSeq f) fun _ _ h => Quotient.sound h

private theorem toUltraproduct_ofSeq (f : ℕ → ℝ) :
    toUltraproduct (Hyperreal.ofSeq f) = (f : RealUltraproduct) := rfl

private def hyperrealEquivUltraproduct : ℝ* ≃[langReal] RealUltraproduct where
  toFun := toUltraproduct
  invFun := ofUltraproduct
  left_inv x := by rcases Hyperreal.ofSeq_surjective x with ⟨f, rfl⟩; rfl
  right_inv x := by rcases Quotient.exists_rep x with ⟨f, rfl⟩; rfl
  map_fun' {n} f v := by
    have hrep : ∀ i : Fin n, ∃ g : ℕ → ℝ, v i = Hyperreal.ofSeq g := fun i =>
      let ⟨g, hg⟩ := Hyperreal.ofSeq_surjective (v i); ⟨g, hg.symm⟩
    choose g hg using hrep
    have hv : v = fun i => Hyperreal.ofSeq (g i) := funext hg
    subst hv
    have hcomp : (toUltraproduct ∘ fun i => Hyperreal.ofSeq (g i)) =
        fun i => ((g i : ℕ → ℝ) : RealUltraproduct) :=
      funext fun i => toUltraproduct_ofSeq (g i)
    rw [hcomp]
    have huc : Structure.funMap (L := langReal) (M := RealUltraproduct) f
          (fun i => ((g i : ℕ → ℝ) : RealUltraproduct)) =
        ((fun k => Structure.funMap (L := langReal) (M := ℝ) f (fun i => g i k) : ℕ → ℝ) :
          RealUltraproduct) :=
      Ultraproduct.funMap_cast (u := Filter.hyperfilter ℕ) (M := fun _ => ℝ) f g
    rw [huc]
    cases n with
    | zero => rfl
    | succ m =>
      exact (congrArg toUltraproduct (extFun_ofSeq f g)).trans (toUltraproduct_ofSeq _)
  map_rel' {n} R v := by
    have hrep : ∀ i : Fin n, ∃ g : ℕ → ℝ, v i = Hyperreal.ofSeq g := fun i =>
      let ⟨g, hg⟩ := Hyperreal.ofSeq_surjective (v i); ⟨g, hg.symm⟩
    choose g hg using hrep
    have hv : v = fun i => Hyperreal.ofSeq (g i) := funext hg
    subst hv
    have hcomp : (toUltraproduct ∘ fun i => Hyperreal.ofSeq (g i)) =
        fun i => ((g i : ℕ → ℝ) : RealUltraproduct) :=
      funext fun i => toUltraproduct_ofSeq (g i)
    rw [hcomp]
    have hur : Structure.RelMap (L := langReal) (M := RealUltraproduct) R
          (fun i => ((g i : ℕ → ℝ) : RealUltraproduct)) ↔
        ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ),
          Structure.RelMap (L := langReal) (M := ℝ) R (fun i => g i k) := by
      have h := Ultraproduct.realize_formula_cast (u := Filter.hyperfilter ℕ) (M := fun _ => ℝ)
        (Relations.formula R FirstOrder.Language.Term.var) g
      simp only [Formula.realize_rel, Term.realize_var] at h
      exact h
    exact hur.trans (extRel_ofSeq R g).symm

/-- Proof of the transfer principle between `ℝ` and `ℝ*` via Łoś's theorem. -/
theorem transferPrinciple_hyperreal : TransferPrinciple := by
  intro φ
  have h1 : (ℝ* ⊨ φ) ↔ (RealUltraproduct ⊨ φ) :=
    StrongHomClass.realize_sentence hyperrealEquivUltraproduct φ
  have h2 : (RealUltraproduct ⊨ φ) ↔ ∀ᶠ _ : ℕ in Filter.hyperfilter ℕ, (ℝ ⊨ φ) :=
    Ultraproduct.sentence_realize (u := Filter.hyperfilter ℕ) (M := fun _ : ℕ => ℝ) φ
  rw [h1, h2, Filter.eventually_const]

/-! ### Failure of Well-Ordering on Infinite Hypernaturals -/

/-- The set of infinite hypernatural numbers in `ℝ*`. -/
def infiniteHypernaturals : Set ℝ* :=
  {x : ℝ* | (∃ f : ℕ → ℕ, x = Hyperreal.ofSeq (fun n => (f n : ℝ))) ∧ IsInfinite x}

theorem infiniteHypernaturals_def :
    infiniteHypernaturals =
      {x : ℝ* | (∃ f : ℕ → ℕ, x = Hyperreal.ofSeq (fun n => (f n : ℝ))) ∧ IsInfinite x} := by rfl

theorem omega_mem_infiniteHypernaturals : Hyperreal.omega ∈ infiniteHypernaturals :=
  ⟨⟨id, rfl⟩, isInfinite_hyperreal_omega⟩

theorem infiniteHypernaturals_nonempty : infiniteHypernaturals.Nonempty :=
  ⟨Hyperreal.omega, omega_mem_infiniteHypernaturals⟩

theorem sub_one_mem_infiniteHypernaturals {s : ℝ*} (hs : s ∈ infiniteHypernaturals) :
    s - 1 ∈ infiniteHypernaturals ∧ s - 1 < s := by
  rcases hs with ⟨⟨f, rfl⟩, hinf⟩
  rw [isInfinite_def] at hinf
  have hnonneg : (0 : ℝ*) ≤ Hyperreal.ofSeq (fun n => (f n : ℝ)) := by
    have h0 : (0 : ℝ*) = Hyperreal.ofSeq (fun _ => (0 : ℝ)) := rfl
    rw [h0, Hyperreal.ofSeq_le_ofSeq]
    exact Filter.Eventually.of_forall fun n => Nat.cast_nonneg (f n)
  have h1lt : (1 : ℝ*) < Hyperreal.ofSeq (fun n => (f n : ℝ)) := by
    have h := hinf 1
    rw [abs_of_nonneg hnonneg] at h
    simpa using h
  have hge1 : ∀ᶠ n in Filter.hyperfilter ℕ, 1 ≤ f n := by
    have h1 : (1 : ℝ*) = Hyperreal.ofSeq (fun _ => (1 : ℝ)) := rfl
    rw [h1, Hyperreal.ofSeq_lt_ofSeq] at h1lt
    exact h1lt.mono fun n hn => by
      have : (1 : ℕ) < f n := by exact_mod_cast hn
      omega
  have hsub_eq : Hyperreal.ofSeq (fun n => (f n : ℝ)) - 1 =
      Hyperreal.ofSeq (fun n => ((f n - 1 : ℕ) : ℝ)) := by
    change Hyperreal.ofSeq (fun n => (f n : ℝ) - 1) =
      Hyperreal.ofSeq (fun n => ((f n - 1 : ℕ) : ℝ))
    rw [ofSeq_eq_ofSeq_iff]
    exact hge1.mono fun n hn => by rw [Nat.cast_sub hn, Nat.cast_one]
  refine ⟨⟨⟨fun n => f n - 1, hsub_eq⟩, ?_⟩, sub_lt_self _ one_pos⟩
  rw [isInfinite_def]
  intro k
  have hk : ((k + 1 : ℕ) : ℝ*) < |Hyperreal.ofSeq (fun n => (f n : ℝ))| := hinf (k + 1)
  rw [abs_of_nonneg hnonneg, Nat.cast_succ] at hk
  rw [abs_of_nonneg (sub_nonneg.mpr h1lt.le)]
  linarith

/-- The nonempty set of infinite hypernaturals has no least element. -/
theorem infiniteHypernaturals_no_least :
    ¬ ∃ s ∈ infiniteHypernaturals, ∀ t ∈ infiniteHypernaturals, s ≤ t := by
  rintro ⟨s, hs, hmin⟩
  rcases sub_one_mem_infiniteHypernaturals hs with ⟨hmem, hlt⟩
  exact not_le_of_gt hlt (hmin (s - 1) hmem)

/-! ### Paraconsistent Logic and Priest's Three-Valued Logic **LP** -/

/-- A consequence relation satisfies *ex contradictione quodlibet* (ECQ) iff every formula follows
from every contradiction $A \land \neg A$. -/
def SatisfiesECQ {Form : Type*} (entails : Set Form → Form → Prop)
    (neg : Form → Form) (and : Form → Form → Form) : Prop :=
  ∀ A B : Form, entails {and A (neg A)} B

theorem satisfiesECQ_def {Form : Type*} (entails : Set Form → Form → Prop)
    (neg : Form → Form) (and : Form → Form → Form) :
    SatisfiesECQ entails neg and = ∀ A B : Form, entails {and A (neg A)} B := by rfl

/-- A consequence relation is *paraconsistent* iff there exist $A, B$ with
$A \land \neg A \nvdash B$. -/
def IsParaconsistent {Form : Type*} (entails : Set Form → Form → Prop)
    (neg : Form → Form) (and : Form → Form → Form) : Prop :=
  ∃ A B : Form, ¬ entails {and A (neg A)} B

theorem isParaconsistent_def {Form : Type*} (entails : Set Form → Form → Prop)
    (neg : Form → Form) (and : Form → Form → Form) :
    IsParaconsistent entails neg and = ∃ A B : Form, ¬ entails {and A (neg A)} B := by rfl

theorem isParaconsistent_iff_not_satisfiesECQ {Form : Type*}
    (entails : Set Form → Form → Prop) (neg : Form → Form) (and : Form → Form → Form) :
    IsParaconsistent entails neg and ↔ ¬ SatisfiesECQ entails neg and := by
  rw [isParaconsistent_def, satisfiesECQ_def]; push Not; rfl

/-- Truth values of Priest's three-valued paraconsistent logic **LP**: false (`F`),
both true and false (`B`), and true (`T`). -/
inductive LPVal : Type | F | B | T deriving DecidableEq

/-- Propositional formulas for **LP** over atomic propositions `α`. -/
inductive LPForm (α : Type*) : Type _
  | atom (a : α) | neg (φ : LPForm α) | and (φ ψ : LPForm α) | or (φ ψ : LPForm α)

/-- Negation truth table in **LP**. -/
def lpNeg : LPVal → LPVal | .F => .T | .B => .B | .T => .F

/-- Conjunction truth table in **LP** (`min` under `F < B < T`). -/
def lpAnd : LPVal → LPVal → LPVal
  | .F, _ => .F | _, .F => .F | .B, _ => .B | _, .B => .B | .T, .T => .T

/-- Disjunction truth table in **LP** (`max` under `F < B < T`). -/
def lpOr : LPVal → LPVal → LPVal
  | .T, _ => .T | _, .T => .T | .B, _ => .B | _, .B => .B | .F, .F => .F

/-- Designated truth values in **LP**: `{B, T}`. -/
def lpDesignated : LPVal → Prop | .F => False | .B => True | .T => True

/-- Valuation semantics for **LP** formulas. -/
def lpEval {α : Type*} (v : α → LPVal) : LPForm α → LPVal
  | .atom a => v a
  | .neg φ => lpNeg (lpEval v φ)
  | .and φ ψ => lpAnd (lpEval v φ) (lpEval v ψ)
  | .or φ ψ => lpOr (lpEval v φ) (lpEval v ψ)

/-- Semantic consequence in **LP**. -/
def lpEntails {α : Type*} (Γ : Set (LPForm α)) (φ : LPForm α) : Prop :=
  ∀ v : α → LPVal, (∀ γ ∈ Γ, lpDesignated (lpEval v γ)) → lpDesignated (lpEval v φ)

theorem lpEntails_def {α : Type*} (Γ : Set (LPForm α)) (φ : LPForm α) :
    lpEntails Γ φ =
      ∀ v : α → LPVal, (∀ γ ∈ Γ, lpDesignated (lpEval v γ)) → lpDesignated (lpEval v φ) := by rfl

/-- Priest's logic **LP** is paraconsistent (non-vacuity witness). -/
theorem lp_isParaconsistent :
    IsParaconsistent (lpEntails (α := Bool)) LPForm.neg LPForm.and := by
  refine ⟨.atom true, .atom false, fun h => h (fun b => if b then .B else .F) ?_⟩
  intro γ hγ; rw [Set.mem_singleton_iff] at hγ; subst hγ; trivial

theorem lp_not_satisfiesECQ :
    ¬ SatisfiesECQ (lpEntails (α := Bool)) LPForm.neg LPForm.and :=
  (isParaconsistent_iff_not_satisfiesECQ _ _ _).mp lp_isParaconsistent

/-- Conjunction elimination holds in **LP** (confirming non-triviality of `lpEntails`). -/
theorem lp_and_elim_left {α : Type*} (φ ψ : LPForm α) :
    lpEntails {LPForm.and φ ψ} φ := by
  intro v hv
  have h := hv (LPForm.and φ ψ) rfl
  simp only [lpEval] at h
  cases hφ : lpEval v φ <;> cases hψ : lpEval v ψ <;> simp [hφ, hψ, lpAnd, lpDesignated] at h ⊢

/-! ### Ordered-Field Axioms and Inconsistency of Completeness/Archimedean with Infinitesimals -/

/-- Additive group axioms on a type `R`. -/
def HasAdditiveProp (R : Type*) [Add R] [Zero R] [Neg R] : Prop :=
  (∀ x y : R, x + y = y + x) ∧ (∀ x y z : R, (x + y) + z = x + (y + z)) ∧
  (∀ x : R, x + 0 = x) ∧ (∀ x : R, x + (-x) = 0)

theorem hasAdditiveProp_def (R : Type*) [Add R] [Zero R] [Neg R] :
    HasAdditiveProp R = ((∀ x y : R, x + y = y + x) ∧ (∀ x y z : R, (x + y) + z = x + (y + z)) ∧
      (∀ x : R, x + 0 = x) ∧ (∀ x : R, x + (-x) = 0)) := by rfl

/-- Multiplicative field axioms on a type `R`. -/
def HasMultiplicativeProp (R : Type*) [Mul R] [Zero R] [One R] : Prop :=
  (∀ x y : R, x * y = y * x) ∧ (∀ x y z : R, (x * y) * z = x * (y * z)) ∧
  ((1 : R) ≠ 0 ∧ ∀ x : R, x * 1 = x) ∧ (∀ x : R, x ≠ 0 → ∃ y : R, x * y = 1)

theorem hasMultiplicativeProp_def (R : Type*) [Mul R] [Zero R] [One R] :
    HasMultiplicativeProp R = ((∀ x y : R, x * y = y * x) ∧
      (∀ x y z : R, (x * y) * z = x * (y * z)) ∧ ((1 : R) ≠ 0 ∧ ∀ x : R, x * 1 = x) ∧
      (∀ x : R, x ≠ 0 → ∃ y : R, x * y = 1)) := by rfl

/-- Left distributivity axiom on a type `R`. -/
def HasDistributiveProp (R : Type*) [Add R] [Mul R] : Prop :=
  ∀ x y z : R, x * (y + z) = x * y + x * z

theorem hasDistributiveProp_def (R : Type*) [Add R] [Mul R] :
    HasDistributiveProp R = ∀ x y z : R, x * (y + z) = x * y + x * z := by rfl

/-- Total ordered ring axioms on a type `R`. -/
def HasTotalOrderProp (R : Type*) [Add R] [Mul R] [Zero R] [LE R] : Prop :=
  (∀ x : R, x ≤ x) ∧ (∀ x y z : R, x ≤ y ∧ y ≤ z → x ≤ z) ∧
  (∀ x y : R, (x ≤ y ∧ y ≤ x) ↔ x = y) ∧ (∀ x y : R, ¬ (x ≤ y) → y ≤ x) ∧
  (∀ x y z : R, x ≤ y → x + z ≤ y + z) ∧ (∀ x y z : R, x ≤ y ∧ 0 ≤ z → x * z ≤ y * z)

theorem hasTotalOrderProp_def (R : Type*) [Add R] [Mul R] [Zero R] [LE R] :
    HasTotalOrderProp R = ((∀ x : R, x ≤ x) ∧ (∀ x y z : R, x ≤ y ∧ y ≤ z → x ≤ z) ∧
      (∀ x y : R, (x ≤ y ∧ y ≤ x) ↔ x = y) ∧ (∀ x y : R, ¬ (x ≤ y) → y ≤ x) ∧
      (∀ x y z : R, x ≤ y → x + z ≤ y + z) ∧ (∀ x y z : R, x ≤ y ∧ 0 ≤ z → x * z ≤ y * z)) := by rfl

/-- Dedekind completeness: every nonempty bounded-above subset has a least upper bound. -/
def HasCompleteness (R : Type*) [LinearOrder R] : Prop :=
  ∀ S : Set R, S.Nonempty → BddAbove S → ∃ t : R, IsLUB S t

theorem hasCompleteness_def (R : Type*) [LinearOrder R] :
    HasCompleteness R = ∀ S : Set R, S.Nonempty → BddAbove S → ∃ t : R, IsLUB S t := by rfl

/-- Existence of a nonzero infinitesimal in an ordered field `R`. -/
def HasNonzeroInfinitesimal (R : Type*) [Field R] [LinearOrder R] : Prop :=
  ∃ x : R, x ≠ 0 ∧ IsInfinitesimal x

theorem hasNonzeroInfinitesimal_def (R : Type*) [Field R] [LinearOrder R] :
    HasNonzeroInfinitesimal R = ∃ x : R, x ≠ 0 ∧ IsInfinitesimal x := by rfl

/-- The Archimedean property on an ordered field `R`. -/
def HasArchimedeanProp (R : Type*) [Field R] [LinearOrder R] : Prop :=
  ∀ x y : R, 0 < x → 0 < y → ∃ n : ℕ, y < (n : R) * x

theorem hasArchimedeanProp_def (R : Type*) [Field R] [LinearOrder R] :
    HasArchimedeanProp R = ∀ x y : R, 0 < x → 0 < y → ∃ n : ℕ, y < (n : R) * x := by rfl

/-- Order operator equivalences on any linear order. -/
theorem ge_iff_not_lt_order {R : Type*} [LinearOrder R] (x y : R) : x ≥ y ↔ ¬ (x < y) :=
  not_lt.symm

theorem lt_iff_le_and_ne_order {R : Type*} [LinearOrder R] (x y : R) : x < y ↔ x ≤ y ∧ x ≠ y :=
  lt_iff_le_and_ne

private theorem gt_iff_ge_and_ne_order {R : Type*} [LinearOrder R] (x y : R) :
    x > y ↔ x ≥ y ∧ x ≠ y := by
  rw [gt_iff_lt, ge_iff_le, lt_iff_le_and_ne, ne_comm]

/-- No linearly ordered field can satisfy both Dedekind completeness and the existence of a
nonzero infinitesimal. -/
theorem inconsistent_complete_and_infinitesimal {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hcomp : HasCompleteness R) (hinf : HasNonzeroInfinitesimal R) : False := by
  rcases hinf with ⟨x, hx0, hxinf⟩
  have habs_mem : |x| ∈ InfinitesimalSet R := by
    rw [mem_infinitesimalSet_iff, isInfinitesimal_def]
    rw [isInfinitesimal_def] at hxinf
    intro n; simpa [abs_abs] using hxinf n
  have hbdd : BddAbove (InfinitesimalSet R) := by
    refine ⟨1, fun s hs => ?_⟩
    rw [mem_infinitesimalSet_iff, isInfinitesimal_def] at hs
    have h1 := hs 1
    simp only [PNat.val_ofNat, Nat.cast_one, div_one] at h1
    exact (le_abs_self s).trans h1.le
  rcases hcomp (InfinitesimalSet R) ⟨|x|, habs_mem⟩ hbdd with ⟨z, hz_lub⟩
  have hz_pos : 0 < z := lt_of_lt_of_le (abs_pos.mpr hx0) (hz_lub.1 habs_mem)
  have hz_inf : IsInfinitesimal z := by
    by_contra hnot
    rw [isInfinitesimal_def] at hnot
    push Not at hnot
    rcases hnot with ⟨n, hn⟩
    rw [abs_of_pos hz_pos] at hn
    have hub : z / 2 ∈ upperBounds (InfinitesimalSet R) := by
      intro s hs
      rw [mem_infinitesimalSet_iff, isInfinitesimal_def] at hs
      have hs2 := hs (2 * n)
      have hdiv : (1 : R) / ((2 * n : ℕ+) : R) = ((1 : R) / (n : R)) / 2 := by
        have hn0 : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
        push_cast; field_simp [hn0]
      have hle : (1 : R) / ((2 * n : ℕ+) : R) ≤ z / 2 := by
        rw [hdiv]; exact div_le_div_of_nonneg_right hn (by norm_num)
      exact (le_abs_self s).trans (hs2.le.trans hle)
    have hle_half : z ≤ z / 2 := hz_lub.2 hub
    linarith
  have h2z_mem : z + z ∈ InfinitesimalSet R :=
    mem_infinitesimalSet_iff.mpr (isInfinitesimal_add hz_inf hz_inf)
  have h2z_le : z + z ≤ z := hz_lub.1 h2z_mem
  linarith

/-- No linearly ordered field can satisfy both the Archimedean property and the existence of a
nonzero infinitesimal. -/
theorem inconsistent_archimedean_and_infinitesimal {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (harch : HasArchimedeanProp R) (hinf : HasNonzeroInfinitesimal R) : False := by
  rcases hinf with ⟨x, hx0, hxinf⟩
  rw [isInfinitesimal_def] at hxinf
  rcases harch |x| 1 (abs_pos.mpr hx0) one_pos with ⟨n, hn⟩
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0; simp at hn; linarith
  have hlt := hxinf ⟨n, hn_pos⟩
  simp only [PNat.mk_coe] at hlt
  have hmul : (n : R) * |x| < 1 := by
    have hn_cast : (0 : R) < (n : R) := Nat.cast_pos.mpr hn_pos
    calc (n : R) * |x| < (n : R) * ((1 : R) / (n : R)) := mul_lt_mul_of_pos_left hlt hn_cast
      _ = 1 := by field_simp [hn_cast.ne']
  linarith

/-! ### Sequences $\mathbb{R}^Z$, Chunks 1 & 2, and Inverses in $\mathbb{R}^{Z_<}$ -/

/-- Bi-infinite sequences $\mathbb{R}^Z = \mathbb{Z} \to \mathbb{R}$. -/
public abbrev Rz : Type := ℤ → ℝ

/-- Forgetful embedding of `Rzl` into `Rz`. -/
def toRz (x : Rzl) : Rz := coeff x

theorem toRz_def (x : Rzl) : toRz x = coeff x := by rfl

/-- Explicit coefficient representation of `1`, `eps`, `omega`, and `2 + 2ε - ω²` in `Rzl`
(and via `toRz` in `Rz`). -/
theorem example_numbers_coeffs (z : ℤ) :
    coeff (1 : Rzl) z = (if z = 0 then 1 else 0) ∧
    coeff eps z = (if z = 1 then 1 else 0) ∧
    coeff omega z = (if z = -1 then 1 else 0) ∧
    coeff (ofReal 2 + ofReal 2 * eps - omega ^ 2) z =
      (if z = -2 then -1 else if z = 0 then 2 else if z = 1 then 2 else 0) := by
  refine ⟨coeff_one z, coeff_eps z, coeff_omega z, ?_⟩
  rw [coeff_sub, coeff_add, coeff_ofReal, coeff_ofReal_mul, coeff_eps, omega_pow]
  simp only [Nat.cast_ofNat, coeff_single]
  by_cases h1 : z = -2
  · subst h1; norm_num
  · by_cases h2 : z = 0
    · subst h2; norm_num
    · by_cases h3 : z = 1
      · subst h3; norm_num
      · simp [h1, h2, h3]

private theorem hasAdditiveProp_of_addCommGroup (R : Type*) [AddCommGroup R] :
    HasAdditiveProp R :=
  ⟨add_comm, add_assoc, add_zero, add_neg_cancel⟩

private theorem hasMultiplicativeProp_of_field (R : Type*) [Field R] :
    HasMultiplicativeProp R :=
  ⟨mul_comm, mul_assoc, ⟨one_ne_zero, mul_one⟩, fun x hx => ⟨x⁻¹, mul_inv_cancel₀ hx⟩⟩

private theorem hasDistributiveProp_of_ring (R : Type*) [Ring R] : HasDistributiveProp R :=
  left_distrib

private theorem hasTotalOrderProp_of_strictOrderedRing (R : Type*)
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] : HasTotalOrderProp R :=
  ⟨le_refl, fun _ _ _ h => h.1.trans h.2,
    fun _ _ => ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩,
    fun _ _ h => (not_le.mp h).le,
    fun _ _ _ h => add_le_add h le_rfl,
    fun _ _ _ h => mul_le_mul_of_nonneg_right h.1 h.2⟩

theorem rzl_hasAdditiveProp : HasAdditiveProp Rzl := hasAdditiveProp_of_addCommGroup Rzl
theorem rzl_hasMultiplicativeProp : HasMultiplicativeProp Rzl := hasMultiplicativeProp_of_field Rzl
theorem rzl_hasDistributiveProp : HasDistributiveProp Rzl := hasDistributiveProp_of_ring Rzl
theorem rzl_hasTotalOrderProp : HasTotalOrderProp Rzl :=
  hasTotalOrderProp_of_strictOrderedRing Rzl
theorem rzl_hasNonzeroInfinitesimal : HasNonzeroInfinitesimal Rzl :=
  ⟨eps, eps_ne_zero, isInfinitesimal_eps⟩

/-- `Rzl` is a model of Chunk 1 (ordered-field axioms plus a nonzero infinitesimal). -/
theorem rzl_models_chunk1 :
    HasAdditiveProp Rzl ∧ HasMultiplicativeProp Rzl ∧ HasDistributiveProp Rzl ∧
      HasTotalOrderProp Rzl ∧ HasNonzeroInfinitesimal Rzl :=
  ⟨rzl_hasAdditiveProp, rzl_hasMultiplicativeProp, rzl_hasDistributiveProp,
    rzl_hasTotalOrderProp, rzl_hasNonzeroInfinitesimal⟩

theorem real_hasCompleteness : HasCompleteness ℝ :=
  fun S hne hbdd => ⟨sSup S, isLUB_csSup hne hbdd⟩

theorem real_hasArchimedeanProp : HasArchimedeanProp ℝ := fun x y hx _ =>
  let ⟨n, hn⟩ := exists_nat_gt (y / x); ⟨n, (div_lt_iff₀ hx).mp hn⟩

/-- `ℝ` is a model of Chunk 2 (ordered-field axioms, completeness, and Archimedean property). -/
theorem real_models_chunk2 :
    HasAdditiveProp ℝ ∧ HasMultiplicativeProp ℝ ∧ HasDistributiveProp ℝ ∧
      HasTotalOrderProp ℝ ∧ HasCompleteness ℝ ∧ HasArchimedeanProp ℝ :=
  ⟨hasAdditiveProp_of_addCommGroup ℝ, hasMultiplicativeProp_of_field ℝ,
    hasDistributiveProp_of_ring ℝ, hasTotalOrderProp_of_strictOrderedRing ℝ,
    real_hasCompleteness, real_hasArchimedeanProp⟩

/-- Explicit series inverse of `1 + ω` in `Rzl`: `ε - ε² + ε³ - ε⁴ + ...`. -/
def invOneAddOmega : Rzl :=
  ofLeftFinite (fun z => if 1 ≤ z then (-1 : ℝ) ^ (z.toNat - 1) else 0) 1 fun z hz =>
    ite_eq_right_iff.mpr fun h => False.elim (by omega)

theorem invOneAddOmega_def :
    invOneAddOmega =
      ofLeftFinite (fun z => if 1 ≤ z then (-1 : ℝ) ^ (z.toNat - 1) else 0) 1 (fun z hz =>
        ite_eq_right_iff.mpr fun h => False.elim (by omega)) := by rfl

@[simp]
theorem coeff_invOneAddOmega (z : ℤ) :
    coeff invOneAddOmega z = if 1 ≤ z then (-1 : ℝ) ^ (z.toNat - 1) else 0 := by
  rw [invOneAddOmega_def, coeff_ofLeftFinite]

theorem one_add_omega_mul_invOneAddOmega : (1 + omega) * invOneAddOmega = 1 := by
  ext z
  rw [add_mul, one_mul, coeff_add, coeff_omega_mul, coeff_invOneAddOmega, coeff_invOneAddOmega,
    coeff_one]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h1 : ¬ (1 ≤ z) := by omega
    have h2 : ¬ (1 ≤ z + 1) := by omega
    simp [h1, h2, hz.ne]
  · simp
  · have h1 : 1 ≤ z := by omega
    have h2 : 1 ≤ z + 1 := by omega
    have hpow : (z + 1).toNat - 1 = (z.toNat - 1) + 1 := by omega
    simp only [h1, h2, ↓reduceIte, hpow, pow_succ, hz.ne']
    ring

/-- The element `1 + ω` has a unique multiplicative inverse in `Rzl`, with explicit alternating
series coefficients. -/
theorem inv_one_add_omega_unique :
    ∃! y : Rzl, (1 + omega) * y = 1 ∧
      ∀ z : ℤ, coeff y z = if 1 ≤ z then (-1 : ℝ) ^ (z.toNat - 1) else 0 := by
  refine ⟨invOneAddOmega, ⟨one_add_omega_mul_invOneAddOmega, coeff_invOneAddOmega⟩, ?_⟩
  rintro y ⟨hy, _⟩
  calc y = 1 * y := (one_mul y).symm
    _ = (invOneAddOmega * (1 + omega)) * y := by
        rw [mul_comm invOneAddOmega, one_add_omega_mul_invOneAddOmega]
    _ = invOneAddOmega * ((1 + omega) * y) := mul_assoc _ _ _
    _ = invOneAddOmega := by rw [hy, mul_one]

theorem inv_one_add_omega_eq : (1 + omega)⁻¹ = invOneAddOmega :=
  inv_eq_of_mul_eq_one_right one_add_omega_mul_invOneAddOmega

/-- Explicit series inverse of `ω + ε` in `Rzl`: `ε - ε³ + ε⁵ - ε⁷ + ...`. -/
def invOmegaAddEps : Rzl :=
  ofLeftFinite
    (fun z => if 1 ≤ z ∧ z % 2 = 1 then (-1 : ℝ) ^ ((z.toNat - 1) / 2) else 0) 1 fun z hz =>
      ite_eq_right_iff.mpr fun h => False.elim (by omega)

theorem invOmegaAddEps_def :
    invOmegaAddEps =
      ofLeftFinite
        (fun z => if 1 ≤ z ∧ z % 2 = 1 then (-1 : ℝ) ^ ((z.toNat - 1) / 2) else 0) 1
        (fun z hz => ite_eq_right_iff.mpr fun h => False.elim (by omega)) := by rfl

@[simp]
theorem coeff_invOmegaAddEps (z : ℤ) :
    coeff invOmegaAddEps z =
      if 1 ≤ z ∧ z % 2 = 1 then (-1 : ℝ) ^ ((z.toNat - 1) / 2) else 0 := by
  rw [invOmegaAddEps_def, coeff_ofLeftFinite]

theorem omega_add_eps_mul_invOmegaAddEps : (omega + eps) * invOmegaAddEps = 1 := by
  ext z
  rw [add_mul, coeff_add, coeff_omega_mul, coeff_eps_mul, coeff_invOmegaAddEps,
    coeff_invOmegaAddEps, coeff_one]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h1 : ¬ (1 ≤ z + 1 ∧ (z + 1) % 2 = 1) := by omega
    have h2 : ¬ (1 ≤ z - 1 ∧ (z - 1) % 2 = 1) := by omega
    rw [ite_eq_right_iff.mpr fun h => False.elim (h1 h),
      ite_eq_right_iff.mpr fun h => False.elim (h2 h),
      ite_eq_right_iff.mpr fun h => False.elim (hz.ne h), add_zero]
  · simp
  · by_cases hz1 : z = 1
    · subst hz1; simp
    · by_cases hmod : z % 2 = 0
      · have h1 : 1 ≤ z + 1 ∧ (z + 1) % 2 = 1 := by omega
        have h2 : 1 ≤ z - 1 ∧ (z - 1) % 2 = 1 := by omega
        have hpow : ((z + 1).toNat - 1) / 2 = ((z - 1).toNat - 1) / 2 + 1 := by omega
        simp only [h1, h2, and_self, ↓reduceIte, hpow, pow_succ, hz.ne']
        ring
      · have h1 : ¬ (1 ≤ z + 1 ∧ (z + 1) % 2 = 1) := by omega
        have h2 : ¬ (1 ≤ z - 1 ∧ (z - 1) % 2 = 1) := by omega
        rw [ite_eq_right_iff.mpr fun h => False.elim (h1 h),
          ite_eq_right_iff.mpr fun h => False.elim (h2 h),
          ite_eq_right_iff.mpr fun h => False.elim (hz.ne' h), add_zero]

/-- The element `ω + ε` has a unique multiplicative inverse in `Rzl`, with explicit odd-power
alternating series coefficients. -/
theorem inv_omega_add_eps_unique :
    ∃! y : Rzl, (omega + eps) * y = 1 ∧
      ∀ z : ℤ, coeff y z =
        if 1 ≤ z ∧ z % 2 = 1 then (-1 : ℝ) ^ ((z.toNat - 1) / 2) else 0 := by
  refine ⟨invOmegaAddEps, ⟨omega_add_eps_mul_invOmegaAddEps, coeff_invOmegaAddEps⟩, ?_⟩
  rintro y ⟨hy, _⟩
  calc y = 1 * y := (one_mul y).symm
    _ = (invOmegaAddEps * (omega + eps)) * y := by
        rw [mul_comm invOmegaAddEps, omega_add_eps_mul_invOmegaAddEps]
    _ = invOmegaAddEps * ((omega + eps) * y) := mul_assoc _ _ _
    _ = invOmegaAddEps := by rw [hy, mul_one]

theorem inv_omega_add_eps_eq : (omega + eps)⁻¹ = invOmegaAddEps :=
  inv_eq_of_mul_eq_one_right omega_add_eps_mul_invOmegaAddEps

/-- Every nonzero linear combination `rε + sω` has a unique multiplicative inverse in `Rzl`. -/
theorem inv_r_eps_add_s_omega_unique (r s : ℝ) (hrs : r ≠ 0 ∨ s ≠ 0) :
    ∃! y : Rzl, (ofReal r * eps + ofReal s * omega) * y = 1 := by
  have hne : ofReal r * eps + ofReal s * omega ≠ 0 := by
    intro h0
    rcases hrs with hr | hs
    · have h1 : r = 0 := by simpa using congrArg (fun x => coeff x 1) h0
      exact hr h1
    · have h1 : s = 0 := by simpa using congrArg (fun x => coeff x (-1)) h0
      exact hs h1
  exact ⟨(ofReal r * eps + ofReal s * omega)⁻¹, mul_inv_cancel₀ hne,
    fun _ hy => eq_inv_of_mul_eq_one_right hy⟩

/-- For every real `r`, both `r + ω` and `r + ε` have unique multiplicative inverses in `Rzl`. -/
theorem inv_r_add_omega_and_eps_unique (r : ℝ) :
    (∃! y : Rzl, (ofReal r + omega) * y = 1) ∧
    (∃! y : Rzl, (ofReal r + eps) * y = 1) := by
  have hne1 : ofReal r + omega ≠ 0 := fun h0 => by
    have h : (1 : ℝ) = 0 := by simpa using congrArg (fun x => coeff x (-1)) h0
    exact one_ne_zero h
  have hne2 : ofReal r + eps ≠ 0 := fun h0 => by
    have h : (1 : ℝ) = 0 := by simpa using congrArg (fun x => coeff x 1) h0
    exact one_ne_zero h
  exact ⟨⟨(ofReal r + omega)⁻¹, mul_inv_cancel₀ hne1, fun _ hy => eq_inv_of_mul_eq_one_right hy⟩,
    ⟨(ofReal r + eps)⁻¹, mul_inv_cancel₀ hne2, fun _ hy => eq_inv_of_mul_eq_one_right hy⟩⟩

/-- Every nonzero element of `Rzl` has a unique multiplicative inverse. -/
theorem inv_unique_rzl (x : Rzl) (hx : x ≠ 0) : ∃! y : Rzl, x * y = 1 :=
  ⟨x⁻¹, mul_inv_cancel₀ hx, fun _ hy => eq_inv_of_mul_eq_one_right hy⟩

/-! ### Grossone Theory in `Rzl` -/

/-- Every finite element of `Rzl` is strictly less than Grossone. -/
theorem finite_lt_grossone (r : Rzl) (hr : IsFinite r) : r < grossone := by
  rw [isFinite_iff_coeff] at hr
  rw [grossone_def, lt_iff_lex]
  refine ⟨-1, fun j hj => ?_, ?_⟩
  · rw [hr j (by omega), coeff_omega]
    exact (ite_eq_right_iff.mpr fun h => False.elim (by omega)).symm
  · rw [hr (-1) (by omega), coeff_omega]; simp

/-- Grossone satisfies the Identity Axiom equations and fractional form in `Rzl`. -/
theorem grossone_identity_axioms :
    grossone - grossone = 0 ∧
    grossone * 0 = 0 ∧
    0 * grossone = 0 ∧
    grossone * 0 = 0 * grossone ∧
    grossone ^ (0 : ℕ) = 1 ∧
    grossone / grossone = 1 ∧
    1 / grossone = eps ∧
    ∀ n : ℕ+, grossone / (n : Rzl) = single (-1) (1 / (n : ℝ)) := by
  refine ⟨sub_self _, mul_zero _, zero_mul _, by simp, pow_zero _,
    div_self (by rw [grossone_def]; exact omega_ne_zero),
    by rw [one_div, grossone_def, inv_omega], ?_⟩
  intro n
  have hdiv : (1 : Rzl) / (n : Rzl) = single 0 (1 / (n : ℝ)) := by
    rw [← ofReal_def, map_div₀, map_one, ofReal_natCast]
  rw [div_eq_mul_one_div, hdiv, grossone_def, omega_def, single_mul_single]
  simp

/-- Comparison of `(1 / ① + ①)⁻¹` with the explicit alternating series
`∑_{n ≥ 1} (-1)^{n+1} ①^{-(2n-1)}` in `Rzl`. -/
theorem grossone_inverse_comparison :
    (∀ z : ℤ, coeff (1 / grossone + grossone)⁻¹ z =
      if 1 ≤ z ∧ z % 2 = 1 then (-1 : ℝ) ^ ((z.toNat - 1) / 2) else 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      coeff (1 / grossone + grossone)⁻¹ (2 * (n : ℤ) - 1) = (-1 : ℝ) ^ (n + 1)) := by
  have heq : (1 / grossone + grossone)⁻¹ = invOmegaAddEps := by
    rw [one_div, grossone_def, inv_omega, add_comm, inv_omega_add_eps_eq]
  refine ⟨fun z => by rw [heq, coeff_invOmegaAddEps], fun n hn => ?_⟩
  rw [heq, coeff_invOmegaAddEps]
  have h1 : 1 ≤ 2 * (n : ℤ) - 1 := by omega
  have h2 : (2 * (n : ℤ) - 1) % 2 = 1 := by omega
  have hdiv : ((2 * (n : ℤ) - 1).toNat - 1) / 2 = n - 1 := by omega
  rw [ite_eq_left_iff.mpr fun h => False.elim (h ⟨h1, h2⟩), hdiv]
  have hpow : n + 1 = (n - 1) + 2 := by omega
  rw [hpow, pow_add]
  norm_num

end

end Papers.arxiv_2009_11424

end
