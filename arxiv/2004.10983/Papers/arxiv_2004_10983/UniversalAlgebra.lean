module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Fujii, "Introduction to universal
   algebra and clones", arXiv:2004.10983 (v1), https://arxiv.org/abs/2004.10983v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import PaperLib.ModelTheory.UniversalAlgebra.TermAlgebra
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis

import TauCeti.ModelTheory.Term.Substitution

/-!
# Universal Algebra and Equational Logic (Section 2 of `arXiv:2004.10983v1`)

This module formalizes Section 2 of Soichiro Fujii's *Introduction to universal algebra and
clones* (`arXiv:2004.10983v1`) under standard Lean axioms, bridging graded sets and functional
signatures to `FirstOrder.Language` and universal-algebraic equational theory infrastructure.

## Main declarations

- `GradedSet`, `GradedElem`, `GradedMap`, `GradedSubset`, `GradedProd`, `GradedEquivRel`,
  `GradedQuot`: $\mathbb{N}$-graded sets, morphisms, subsets, products, equivalence relations,
  and quotients (`def:graded_set`).
- `signatureLanguage`, `mkSigmaAlgebra`, `sigmaAlgebra_ext`, `emptySigmaAlgebra`, `mkSigmaHom`:
  algebraic first-order language associated to a graded functional signature, $\Sigma$-algebras
  (including empty carriers), and $\Sigma$-homomorphisms (`def:Sigma_alg`).
- `SigmaTerm`, `interpTerm`, `EqPresentation`, `AlgSatisfies`, `IsPresModel`, `SemConseq`:
  $\Sigma$-terms, term interpretation, $\Sigma$-equations, equational presentations, models, and
  semantic consequence (`def:Sigma_term`–`def:semantical_consequence_rel`).
- `EqProof`, `DerivesEq`, `derivesEqSet`, `derivesEq_iff_derives`: Fujii's inductive proof-tree
  equational logic and equivalence with `FirstOrder.Language.Derives` (`def:eq_logic`).
- `FreePresModel`, `eq_logic_soundness`, `eq_logic_completeness`, `freeModelLift`,
  `freeModel_universal`, `freeModelHomEquiv`: syntactic quotient term models, soundness and
  completeness of equational logic (`thm:eq_logic_sound_complete`), and the free model universal
  property (`prop:free_model`).
-/

public section

universe u v w w'

open FirstOrder

namespace Papers.arxiv_2004_10983

/-! ### Graded Sets (`def:graded_set`) -/

section GradedSets

/-- An `ℕ`-graded set `Γ = (Γ n)_{n ∈ ℕ}` (Definition `def:graded_set`). -/
abbrev GradedSet : Type (u + 1) := ℕ → Type u

/-- Elements of a graded set `Γ`, given by the disjoint union `Σ n : ℕ, Γ n`. -/
abbrev GradedElem (Γ : GradedSet.{u}) : Type u := Σ n : ℕ, Γ n

/-- Definitional unfolding of `GradedElem`. -/
theorem gradedElem_def (Γ : GradedSet.{u}) : GradedElem Γ = (Σ n : ℕ, Γ n) := rfl

/-- Constructs an element of `GradedElem Γ` at arity `n`. -/
def GradedElem.mk {Γ : GradedSet.{u}} (n : ℕ) (x : Γ n) : GradedElem Γ := ⟨n, x⟩

/-- Definitional unfolding of `GradedElem.mk`. -/
theorem GradedElem.mk_def {Γ : GradedSet.{u}} (n : ℕ) (x : Γ n) :
    GradedElem.mk n x = (⟨n, x⟩ : Σ k : ℕ, Γ k) := by rfl

/-- A morphism of graded sets `Γ → Γ'`, consisting of a family of maps `Γ n → Γ' n`. -/
abbrev GradedMap (Γ : GradedSet.{u}) (Γ' : GradedSet.{v}) : Type (max u v) :=
  ∀ n : ℕ, Γ n → Γ' n

/-- A graded subset of a graded set `Γ`, consisting of a subset of `Γ n` at each degree `n`. -/
abbrev GradedSubset (Γ : GradedSet.{u}) : Type u := ∀ n : ℕ, Set (Γ n)

/-- The Cartesian product `Γ × Γ'` of two graded sets, computed degreewise. -/
abbrev GradedProd (Γ : GradedSet.{u}) (Γ' : GradedSet.{v}) : GradedSet.{max u v} :=
  fun n ↦ Γ n × Γ' n

/-- An equivalence relation on a graded set `Γ`, consisting of an equivalence relation on each
degree `Γ n`. -/
@[ext] structure GradedEquivRel (Γ : GradedSet.{u}) : Type u where
  /-- The equivalence relation on `Γ n` at degree `n`. -/
  rel : ∀ n : ℕ, Setoid (Γ n)

/-- The graded subset of `GradedProd Γ Γ` associated to a graded equivalence relation `R`. -/
def GradedEquivRel.toGradedSubset {Γ : GradedSet.{u}} (R : GradedEquivRel Γ) :
    GradedSubset (GradedProd Γ Γ) :=
  fun n ↦ {p | (R.rel n).r p.1 p.2}

/-- Definitional unfolding of `GradedEquivRel.toGradedSubset`. -/
theorem GradedEquivRel.toGradedSubset_def {Γ : GradedSet.{u}} (R : GradedEquivRel Γ) :
    R.toGradedSubset = fun n ↦ {p | (R.rel n).r p.1 p.2} := by rfl

/-- Membership in `R.toGradedSubset n` agrees with `(R.rel n).r`. -/
@[simp] theorem GradedEquivRel.mem_toGradedSubset_iff {Γ : GradedSet.{u}}
    (R : GradedEquivRel Γ) {n : ℕ} {x y : Γ n} :
    (x, y) ∈ R.toGradedSubset n ↔ (R.rel n).r x y := by rfl

/-- The quotient graded set `Γ / R`, formed degreewise by taking `Quotient (R.rel n)`. -/
abbrev GradedQuot (Γ : GradedSet.{u}) (R : GradedEquivRel Γ) : GradedSet.{u} :=
  fun n ↦ Quotient (R.rel n)

/-- Definitional unfolding of `GradedQuot`. -/
theorem gradedQuot_def (Γ : GradedSet.{u}) (R : GradedEquivRel Γ) (n : ℕ) :
    GradedQuot Γ R n = Quotient (R.rel n) := rfl

/-- Canonical quotient projection at degree `n` onto `GradedQuot Γ R n`. -/
def GradedQuot.mk {Γ : GradedSet.{u}} (R : GradedEquivRel Γ) {n : ℕ} (x : Γ n) :
    GradedQuot Γ R n :=
  Quotient.mk (R.rel n) x

/-- Definitional unfolding of `GradedQuot.mk`. -/
theorem GradedQuot.mk_def {Γ : GradedSet.{u}} (R : GradedEquivRel Γ) {n : ℕ} (x : Γ n) :
    GradedQuot.mk R x = Quotient.mk (R.rel n) x := by rfl

/-- Two elements have equal images in `GradedQuot Γ R n` iff they are related by `R.rel n`. -/
@[simp] theorem GradedQuot.mk_eq_iff {Γ : GradedSet.{u}} (R : GradedEquivRel Γ) {n : ℕ}
    {x y : Γ n} : GradedQuot.mk R x = GradedQuot.mk R y ↔ (R.rel n).r x y := by
  exact Quotient.eq

/-- The quotient projection `GradedQuot.mk R` is surjective at every degree `n`. -/
theorem GradedQuot.mk_surjective {Γ : GradedSet.{u}} (R : GradedEquivRel Γ) (n : ℕ) :
    Function.Surjective (GradedQuot.mk R (n := n)) := by
  exact Quotient.mk_surjective

/-- Induction principle for `GradedQuot Γ R n`. -/
@[elab_as_elim] protected theorem GradedQuot.induction_on {Γ : GradedSet.{u}}
    {R : GradedEquivRel Γ} {n : ℕ} {p : GradedQuot Γ R n → Prop} (q : GradedQuot Γ R n)
    (h : ∀ x : Γ n, p (GradedQuot.mk R x)) : p q := by
  exact Quotient.inductionOn q h

end GradedSets

/-! ### Algebraic Signature Language and `Σ`-Algebras (`def:Sigma_alg`) -/

section SignatureAlgebras

/-- The algebraic first-order language associated to a functional signature `Sig : GradedSet`,
with `n`-ary function symbols `Sig n` and empty relation symbols `PEmpty`. -/
@[expose] def signatureLanguage (Sig : GradedSet.{u}) : FirstOrder.Language.{u, 0} :=
  ⟨Sig, fun _ ↦ PEmpty⟩

/-- Definitional unfolding of `signatureLanguage`. -/
theorem signatureLanguage_def (Sig : GradedSet.{u}) :
    signatureLanguage Sig = ⟨Sig, fun _ ↦ PEmpty⟩ := rfl

/-- The `n`-ary function symbols of `signatureLanguage Sig` are `Sig n`. -/
theorem signatureLanguage_functions (Sig : GradedSet.{u}) (n : ℕ) :
    (signatureLanguage Sig).Functions n = Sig n := rfl

/-- The `n`-ary relation symbols of `signatureLanguage Sig` are `PEmpty`. -/
theorem signatureLanguage_relations (Sig : GradedSet.{u}) (n : ℕ) :
    (signatureLanguage Sig).Relations n = PEmpty := rfl

/-- `signatureLanguage Sig` is algebraic for every graded set `Sig`. -/
instance instIsAlgebraicSignatureLanguage (Sig : GradedSet.{u}) :
    (signatureLanguage Sig).IsAlgebraic :=
  fun _ ↦ ⟨fun r ↦ PEmpty.elim r⟩

/-- Constructs a `Σ`-algebra (`(signatureLanguage Sig).Structure A`) from operation
interpretations `interp : ∀ {n : ℕ}, Sig n → (Fin n → A) → A`. Empty carriers `A` are allowed. -/
@[instance_reducible] def mkSigmaAlgebra {Sig : GradedSet.{u}} {A : Type w}
    (interp : ∀ {n : ℕ}, Sig n → (Fin n → A) → A) :
    (signatureLanguage Sig).Structure A where
  funMap := interp
  RelMap {_} r _ := PEmpty.elim r

/-- Definitional unfolding of `mkSigmaAlgebra`. -/
theorem mkSigmaAlgebra_def {Sig : GradedSet.{u}} {A : Type w}
    (interp : ∀ {n : ℕ}, Sig n → (Fin n → A) → A) :
    mkSigmaAlgebra interp = ⟨interp, fun {_} r _ ↦ PEmpty.elim r⟩ := by rfl

/-- Function symbol interpretation on `mkSigmaAlgebra interp` equals `interp`. -/
@[simp] theorem funMap_mkSigmaAlgebra {Sig : GradedSet.{u}} {A : Type w}
    (interp : ∀ {n : ℕ}, Sig n → (Fin n → A) → A) {n : ℕ} (σ : Sig n) (a : Fin n → A) :
    @Language.Structure.funMap (signatureLanguage Sig) A (mkSigmaAlgebra interp) n σ a =
      interp σ a := by rfl

/-- Two `Σ`-algebra structures on `A` are equal iff they agree on all operation symbols. -/
theorem sigmaAlgebra_ext {Sig : GradedSet.{u}} {A : Type w}
    {S₁ S₂ : (signatureLanguage Sig).Structure A}
    (h : ∀ {n : ℕ} (σ : Sig n) (a : Fin n → A),
      @Language.Structure.funMap (signatureLanguage Sig) A S₁ n σ a =
        @Language.Structure.funMap (signatureLanguage Sig) A S₂ n σ a) :
    S₁ = S₂ := by
  ext n σ a
  · exact h σ a
  · exact PEmpty.elim σ

/-- An empty `Σ`-algebra on `PEmpty` whenever the signature has no nullary operations. -/
@[instance_reducible] def emptySigmaAlgebra {Sig : GradedSet.{u}} (h0 : IsEmpty (Sig 0)) :
    (signatureLanguage Sig).Structure PEmpty.{w + 1} :=
  mkSigmaAlgebra fun {n} σ a ↦
    match n with
    | 0 => False.elim (h0.false σ)
    | _ + 1 => PEmpty.elim (a 0)

/-- Definitional unfolding of `emptySigmaAlgebra`. -/
theorem emptySigmaAlgebra_def {Sig : GradedSet.{u}} (h0 : IsEmpty (Sig 0)) :
    emptySigmaAlgebra.{u, w} h0 =
      mkSigmaAlgebra fun {n} σ a ↦
        match n with
        | 0 => False.elim (h0.false σ)
        | _ + 1 => PEmpty.elim (a 0) := by rfl

/-- Conversely, any empty `Σ`-algebra forces the set of nullary operations `Sig 0` to be empty. -/
theorem isEmpty_zero_of_isEmpty_algebra {Sig : GradedSet.{u}} {A : Type w}
    [(signatureLanguage Sig).Structure A] [IsEmpty A] : IsEmpty (Sig 0) :=
  ⟨fun σ ↦ isEmptyElim
    (Language.Structure.funMap (L := signatureLanguage Sig) σ (Fin.elim0 : Fin 0 → A))⟩

/-- Constructs a `Σ`-homomorphism `A →[signatureLanguage Sig] B` from a function commuting with
all operation symbols. -/
def mkSigmaHom {Sig : GradedSet.{u}} {A : Type w} {B : Type w'}
    [(signatureLanguage Sig).Structure A] [(signatureLanguage Sig).Structure B]
    (f : A → B)
    (hf : ∀ {n : ℕ} (σ : Sig n) (a : Fin n → A),
      f (Language.Structure.funMap (L := signatureLanguage Sig) σ a) =
        Language.Structure.funMap (L := signatureLanguage Sig) σ (f ∘ a)) :
    A →[signatureLanguage Sig] B where
  toFun := f
  map_fun' := hf
  map_rel' {_} r := PEmpty.elim r

/-- Definitional unfolding of `mkSigmaHom`. -/
theorem mkSigmaHom_def {Sig : GradedSet.{u}} {A : Type w} {B : Type w'}
    [(signatureLanguage Sig).Structure A] [(signatureLanguage Sig).Structure B]
    (f : A → B)
    (hf : ∀ {n : ℕ} (σ : Sig n) (a : Fin n → A),
      f (Language.Structure.funMap (L := signatureLanguage Sig) σ a) =
        Language.Structure.funMap (L := signatureLanguage Sig) σ (f ∘ a)) :
    mkSigmaHom f hf = ⟨f, hf, fun {_} r ↦ PEmpty.elim r⟩ := by rfl

/-- Applying `mkSigmaHom f hf` evaluates `f`. -/
@[simp] theorem mkSigmaHom_apply {Sig : GradedSet.{u}} {A : Type w} {B : Type w'}
    [(signatureLanguage Sig).Structure A] [(signatureLanguage Sig).Structure B]
    (f : A → B)
    (hf : ∀ {n : ℕ} (σ : Sig n) (a : Fin n → A),
      f (Language.Structure.funMap (L := signatureLanguage Sig) σ a) =
        Language.Structure.funMap (L := signatureLanguage Sig) σ (f ∘ a))
    (x : A) :
    mkSigmaHom f hf x = f x := by rfl

end SignatureAlgebras

/-! ### `Σ`-Terms and Term Interpretation (`def:Sigma_term`, `def:interp_Sigma_term`) -/

section TermsAndInterpretation

/-- The graded set `T(Σ)_n` of `n`-ary `Σ`-terms (Definition `def:Sigma_term`). -/
abbrev SigmaTerm (Sig : GradedSet.{u}) (n : ℕ) : Type u :=
  (signatureLanguage Sig).Term (Fin n)

/-- Interpretation `⟦t⟧^A : (Fin n → A) → A` of a `Σ`-term `t : SigmaTerm Sig n` in a
`Σ`-algebra `A` (Definition `def:interp_Sigma_term`). -/
def interpTerm {Sig : GradedSet.{u}} (A : Type w) [(signatureLanguage Sig).Structure A]
    {n : ℕ} (t : SigmaTerm Sig n) : (Fin n → A) → A :=
  fun a ↦ t.realize a

/-- Definitional unfolding of `interpTerm`. -/
theorem interpTerm_def {Sig : GradedSet.{u}} (A : Type w) [(signatureLanguage Sig).Structure A]
    {n : ℕ} (t : SigmaTerm Sig n) :
    interpTerm A t = fun a ↦ t.realize a := by rfl

/-- Pointwise evaluation of `interpTerm A t` at a tuple `a : Fin n → A`. -/
theorem interpTerm_apply {Sig : GradedSet.{u}} (A : Type w) [(signatureLanguage Sig).Structure A]
    {n : ℕ} (t : SigmaTerm Sig n) (a : Fin n → A) :
    interpTerm A t a = t.realize a := by rfl

/-- Interpreting a variable term `Term.var i` returns the `i`-th coordinate projection. -/
@[simp] theorem interpTerm_var {Sig : GradedSet.{u}} (A : Type w)
    [(signatureLanguage Sig).Structure A] {n : ℕ} (i : Fin n) (a : Fin n → A) :
    interpTerm A (Language.Term.var i : SigmaTerm Sig n) a = a i := by rfl

/-- Interpreting a compound term `Term.func σ ts` applies `funMap σ` to the interpreted
subterms. -/
@[simp] theorem interpTerm_func {Sig : GradedSet.{u}} (A : Type w)
    [(signatureLanguage Sig).Structure A] {k n : ℕ}
    (σ : (signatureLanguage Sig).Functions k)
    (ts : Fin k → SigmaTerm Sig n) (a : Fin n → A) :
    interpTerm A (Language.Term.func σ ts) a =
      Language.Structure.funMap σ (fun i ↦ interpTerm A (ts i) a) := by rfl

/-- Interpreting a substituted term `s.subst t` composes interpretations. -/
theorem interpTerm_subst {Sig : GradedSet.{u}} (A : Type w)
    [(signatureLanguage Sig).Structure A] {k n : ℕ} (s : SigmaTerm Sig k)
    (t : Fin k → SigmaTerm Sig n) (a : Fin n → A) :
    interpTerm A (s.subst t) a = interpTerm A s (fun i ↦ interpTerm A (t i) a) := by
  exact Language.Term.realize_subst

/-- Interpreting `σ(x₁, …, xₙ)` recovers the basic operation interpretation `funMap σ`. -/
theorem interpTerm_func_var {Sig : GradedSet.{u}} (A : Type w)
    [(signatureLanguage Sig).Structure A] {n : ℕ}
    (σ : (signatureLanguage Sig).Functions n) :
    interpTerm A (Language.Term.func σ Language.Term.var) = Language.Structure.funMap σ := by
  funext a
  simp only [interpTerm_func, interpTerm_var]

/-- `Σ`-homomorphisms commute with arbitrary `Σ`-term interpretations. -/
theorem hom_comp_interpTerm {Sig : GradedSet.{u}} {A : Type w} {B : Type w'}
    [(signatureLanguage Sig).Structure A] [(signatureLanguage Sig).Structure B]
    (f : A →[signatureLanguage Sig] B) {n : ℕ} (t : SigmaTerm Sig n) (a : Fin n → A) :
    f (interpTerm A t a) = interpTerm B t (f ∘ a) := by
  exact (Language.HomClass.realize_term f).symm

end TermsAndInterpretation

/-! ### `Σ`-Equations, Presentations, Models, and Semantic Consequence -/

section PresentationsAndSemantics

/-- A `Σ`-equation `(n, (t, s))` in `T(Σ) × T(Σ)` (Definition `def:Sigma_eq`). -/
abbrev SigmaEq (Sig : GradedSet.{u}) : Type u :=
  (signatureLanguage Sig).FinEquation

/-- A presentation `⟨Σ | E⟩` of an equational theory (Definition
`defn:univ_alg_pres_eq_thy`). -/
structure EqPresentation : Type (u + 1) where
  /-- The graded set `Σ` of basic operation symbols. -/
  sig : GradedSet.{u}
  /-- The graded set `E ⊆ T(Σ) × T(Σ)` of equational axioms. -/
  axioms : GradedSubset (GradedProd (SigmaTerm sig) (SigmaTerm sig))

/-- Converts the graded axiom set `P.axioms` to a set of `FinEquation`s over
`signatureLanguage P.sig`. -/
def EqPresentation.toFinEquations (P : EqPresentation.{u}) :
    Set (signatureLanguage P.sig).FinEquation :=
  {e | e.2 ∈ P.axioms e.1}

/-- Definitional unfolding of `EqPresentation.toFinEquations`. -/
theorem EqPresentation.toFinEquations_def (P : EqPresentation.{u}) :
    P.toFinEquations = {e | e.2 ∈ P.axioms e.1} := by rfl

/-- Membership characterization for `EqPresentation.toFinEquations`. -/
@[simp] theorem EqPresentation.mem_toFinEquations_iff (P : EqPresentation.{u})
    {e : (signatureLanguage P.sig).FinEquation} :
    e ∈ P.toFinEquations ↔ e.2 ∈ P.axioms e.1 := by rfl

/-- Semantic satisfaction `A ⊨ t ≈ₙ s` of a `Σ`-equation in a `Σ`-algebra `A` (Definition
`def:semantical_consequence_rel` (1)). -/
def AlgSatisfies {Sig : GradedSet.{u}} (A : Type w) [(signatureLanguage Sig).Structure A]
    {n : ℕ} (t s : SigmaTerm Sig n) : Prop :=
  interpTerm A t = interpTerm A s

/-- Definitional unfolding of `AlgSatisfies`. -/
theorem algSatisfies_def {Sig : GradedSet.{u}} (A : Type w) [(signatureLanguage Sig).Structure A]
    {n : ℕ} (t s : SigmaTerm Sig n) :
    AlgSatisfies A t s = (interpTerm A t = interpTerm A s) := by rfl

/-- Pointwise characterization of `AlgSatisfies A t s`. -/
theorem algSatisfies_iff {Sig : GradedSet.{u}} (A : Type w) [(signatureLanguage Sig).Structure A]
    {n : ℕ} {t s : SigmaTerm Sig n} :
    AlgSatisfies A t s ↔ ∀ a : Fin n → A, t.realize a = s.realize a := by
  exact funext_iff

/-- Bridge between `AlgSatisfies` and `FirstOrder.Language.SatisfiesEquation`. -/
theorem algSatisfies_iff_satisfiesEquation {Sig : GradedSet.{u}} (A : Type w)
    [(signatureLanguage Sig).Structure A] {n : ℕ} {t s : SigmaTerm Sig n} :
    AlgSatisfies A t s ↔ Language.SatisfiesEquation A t s := by
  exact funext_iff

/-- Reflexivity of `AlgSatisfies`. -/
theorem algSatisfies_refl {Sig : GradedSet.{u}} (A : Type w)
    [(signatureLanguage Sig).Structure A] {n : ℕ} (t : SigmaTerm Sig n) :
    AlgSatisfies A t t := by rfl

/-- Symmetry of `AlgSatisfies`. -/
theorem algSatisfies_symm {Sig : GradedSet.{u}} {A : Type w}
    [(signatureLanguage Sig).Structure A] {n : ℕ} {t s : SigmaTerm Sig n}
    (h : AlgSatisfies A t s) : AlgSatisfies A s t := by exact h.symm

/-- Transitivity of `AlgSatisfies`. -/
theorem algSatisfies_trans {Sig : GradedSet.{u}} {A : Type w}
    [(signatureLanguage Sig).Structure A] {n : ℕ} {t s r : SigmaTerm Sig n}
    (h₁ : AlgSatisfies A t s) (h₂ : AlgSatisfies A s r) : AlgSatisfies A t r := by
  exact h₁.trans h₂

/-- Closure of `AlgSatisfies` under simultaneous term substitution. -/
theorem algSatisfies_subst {Sig : GradedSet.{u}} {A : Type w}
    [(signatureLanguage Sig).Structure A] {k n : ℕ} {s s' : SigmaTerm Sig k}
    (h : AlgSatisfies A s s') (t : Fin k → SigmaTerm Sig n) :
    AlgSatisfies A (s.subst t) (s'.subst t) := by
  funext a
  rw [interpTerm_subst, interpTerm_subst]
  exact congrFun h _

/-- Predicate asserting that a `P.sig`-algebra `A` is a model of the equational presentation
`P` (Definition `defn:univ_alg_model`). -/
def IsPresModel (P : EqPresentation.{u}) (A : Type w)
    [(signatureLanguage P.sig).Structure A] : Prop :=
  ∀ {n : ℕ} {t s : SigmaTerm P.sig n}, (t, s) ∈ P.axioms n → AlgSatisfies A t s

/-- Definitional unfolding of `IsPresModel`. -/
theorem isPresModel_def (P : EqPresentation.{u}) (A : Type w)
    [(signatureLanguage P.sig).Structure A] :
    IsPresModel P A =
      ∀ {n : ℕ} {t s : SigmaTerm P.sig n}, (t, s) ∈ P.axioms n → AlgSatisfies A t s := by rfl

/-- Characterization of `IsPresModel P A` by axiom satisfaction. -/
theorem isPresModel_iff (P : EqPresentation.{u}) (A : Type w)
    [(signatureLanguage P.sig).Structure A] :
    IsPresModel P A ↔
      ∀ {n : ℕ} {t s : SigmaTerm P.sig n}, (t, s) ∈ P.axioms n → AlgSatisfies A t s := by rfl

/-- Bridge between `IsPresModel P A` and `FirstOrder.Language.modelsFinEquations`. -/
theorem isPresModel_iff_mem_modelsFinEquations (P : EqPresentation.{u}) (A : Type w)
    [(signatureLanguage P.sig).Structure A] :
    IsPresModel P A ↔
      CategoryTheory.Bundled.of (c := (signatureLanguage P.sig).Structure) A ∈
        Language.modelsFinEquations.{u, 0, w} P.toFinEquations := by
  rw [isPresModel_iff, Language.mem_modelsFinEquations_iff]
  constructor
  · intro h ⟨n, t, s⟩ he
    exact (algSatisfies_iff_satisfiesEquation A).mp (h ((P.mem_toFinEquations_iff).mp he))
  · intro h n t s hts
    exact (algSatisfies_iff_satisfiesEquation A).mpr
      (h ⟨n, t, s⟩ ((P.mem_toFinEquations_iff).mpr hts))

/-- Isomorphic `Σ`-algebras satisfy the same presentations. -/
theorem isPresModel_of_equiv {P : EqPresentation.{u}} {A : Type w} {B : Type w'}
    [(signatureLanguage P.sig).Structure A] [(signatureLanguage P.sig).Structure B]
    (e : A ≃[signatureLanguage P.sig] B) (hA : IsPresModel P A) : IsPresModel P B := by
  intro n t s hts
  rw [algSatisfies_iff_satisfiesEquation]
  exact (Language.Equiv.satisfiesEquation_iff e).mp
    ((algSatisfies_iff_satisfiesEquation A).mp (hA hts))

/-- Semantic consequence relation `P ⊨ t ≈ₙ s` across all `P`-models in universe `w`
(Definition `def:semantical_consequence_rel` (2)). -/
def SemConseq (P : EqPresentation.{u}) {n : ℕ} (t s : SigmaTerm P.sig n) : Prop :=
  ∀ (A : Type w) [(signatureLanguage P.sig).Structure A], IsPresModel P A → AlgSatisfies A t s

/-- Definitional unfolding of `SemConseq`. -/
theorem semConseq_def (P : EqPresentation.{u}) {n : ℕ} (t s : SigmaTerm P.sig n) :
    SemConseq.{u, w} P t s =
      ∀ (A : Type w) [(signatureLanguage P.sig).Structure A],
        IsPresModel P A → AlgSatisfies A t s := by rfl

/-- Characterization of `SemConseq P t s`. -/
theorem semConseq_iff (P : EqPresentation.{u}) {n : ℕ} {t s : SigmaTerm P.sig n} :
    SemConseq.{u, w} P t s ↔
      ∀ (A : Type w) [(signatureLanguage P.sig).Structure A],
        IsPresModel P A → AlgSatisfies A t s := by rfl

end PresentationsAndSemantics

/-! ### Equational Logic Proof Trees (`def:eq_logic`) -/

section EquationalLogic

/-- Finite rooted proof trees for Fujii's equational logic (Definition `def:eq_logic` (1)). -/
inductive EqProof (P : EqPresentation.{u}) :
    ∀ {n : ℕ}, SigmaTerm P.sig n → SigmaTerm P.sig n → Type u
  /-- Axiom leaf `(Ax)` for an equation `(t, s) ∈ P.axioms n`. -/
  | ax {n : ℕ} {t s : SigmaTerm P.sig n} (h : (t, s) ∈ P.axioms n) : EqProof P t s
  /-- Reflexivity leaf `(Refl)` for `t ≈ₙ t`. -/
  | refl {n : ℕ} (t : SigmaTerm P.sig n) : EqProof P t t
  /-- Symmetry rule `(Sym)` inverting a proof of `t ≈ₙ s`. -/
  | sym {n : ℕ} {t s : SigmaTerm P.sig n} (p : EqProof P t s) : EqProof P s t
  /-- Transitivity rule `(Trans)` composing proofs of `t ≈ₙ s` and `s ≈ₙ u`. -/
  | trans {n : ℕ} {t s u : SigmaTerm P.sig n} (p₁ : EqProof P t s) (p₂ : EqProof P s u) :
      EqProof P t u
  /-- Congruence-substitution rule `(Cong)` substituting `t` and `t'` into `s` and `s'`. -/
  | cong {k n : ℕ} {s s' : SigmaTerm P.sig k} {t t' : Fin k → SigmaTerm P.sig n}
      (ps : EqProof P s s') (pt : ∀ i : Fin k, EqProof P (t i) (t' i)) :
      EqProof P (s.subst t) (s'.subst t')

/-- Syntactic derivability `P ⊢ t ≈ₙ s` as existence of an `EqProof` tree (Definition
`def:eq_logic` (2)). -/
def DerivesEq (P : EqPresentation.{u}) {n : ℕ} (t s : SigmaTerm P.sig n) : Prop :=
  Nonempty (EqProof P t s)

/-- Definitional unfolding of `DerivesEq`. -/
theorem derivesEq_def (P : EqPresentation.{u}) {n : ℕ} (t s : SigmaTerm P.sig n) :
    DerivesEq P t s = Nonempty (EqProof P t s) := by rfl

/-- Characterization of `DerivesEq P t s` as nonemptiness of `EqProof P t s`. -/
theorem derivesEq_iff (P : EqPresentation.{u}) {n : ℕ} {t s : SigmaTerm P.sig n} :
    DerivesEq P t s ↔ Nonempty (EqProof P t s) := by rfl

/-- The graded set `Ē` of all equational theorems of `P`. -/
def derivesEqSet (P : EqPresentation.{u}) :
    GradedSubset (GradedProd (SigmaTerm P.sig) (SigmaTerm P.sig)) :=
  fun _ ↦ {p | DerivesEq P p.1 p.2}

/-- Definitional unfolding of `derivesEqSet`. -/
theorem derivesEqSet_def (P : EqPresentation.{u}) :
    derivesEqSet P = fun _ ↦ {p | DerivesEq P p.1 p.2} := by rfl

/-- Membership in `derivesEqSet P n` holds iff `DerivesEq P t s`. -/
@[simp] theorem mem_derivesEqSet_iff (P : EqPresentation.{u}) {n : ℕ}
    {t s : SigmaTerm P.sig n} :
    (t, s) ∈ derivesEqSet P n ↔ DerivesEq P t s := by rfl

/-- Every equational axiom of `P` is an equational theorem of `P`. -/
theorem derivesEq_ax {P : EqPresentation.{u}} {n : ℕ} {t s : SigmaTerm P.sig n}
    (h : (t, s) ∈ P.axioms n) : DerivesEq P t s :=
  ⟨EqProof.ax h⟩

/-- Reflexivity of `DerivesEq`. -/
theorem derivesEq_refl {P : EqPresentation.{u}} {n : ℕ} (t : SigmaTerm P.sig n) :
    DerivesEq P t t :=
  ⟨EqProof.refl t⟩

/-- Symmetry of `DerivesEq`. -/
theorem derivesEq_sym {P : EqPresentation.{u}} {n : ℕ} {t s : SigmaTerm P.sig n}
    (h : DerivesEq P t s) : DerivesEq P s t :=
  h.elim fun p ↦ ⟨EqProof.sym p⟩

/-- Transitivity of `DerivesEq`. -/
theorem derivesEq_trans {P : EqPresentation.{u}} {n : ℕ} {t s r : SigmaTerm P.sig n}
    (h₁ : DerivesEq P t s) (h₂ : DerivesEq P s r) : DerivesEq P t r :=
  h₁.elim fun p₁ ↦ h₂.elim fun p₂ ↦ ⟨EqProof.trans p₁ p₂⟩

/-- Congruence-substitution closure of `DerivesEq`. -/
theorem derivesEq_cong {P : EqPresentation.{u}} {k n : ℕ} {s s' : SigmaTerm P.sig k}
    {t t' : Fin k → SigmaTerm P.sig n} (hs : DerivesEq P s s')
    (ht : ∀ i : Fin k, DerivesEq P (t i) (t' i)) :
    DerivesEq P (s.subst t) (s'.subst t') := by
  rcases hs with ⟨ps⟩
  exact ⟨EqProof.cong ps fun i ↦ Classical.choice (ht i)⟩

/-- Closure of `DerivesEq` under simultaneous substitution. -/
theorem derivesEq_subst {P : EqPresentation.{u}} {k n : ℕ} {s s' : SigmaTerm P.sig k}
    (hs : DerivesEq P s s') (t : Fin k → SigmaTerm P.sig n) :
    DerivesEq P (s.subst t) (s'.subst t) :=
  derivesEq_cong hs fun i ↦ derivesEq_refl (t i)

/-- Closure of `DerivesEq` under application of a basic operation symbol. -/
theorem derivesEq_func {P : EqPresentation.{u}} {k n : ℕ}
    (σ : (signatureLanguage P.sig).Functions k)
    {t t' : Fin k → SigmaTerm P.sig n} (ht : ∀ i : Fin k, DerivesEq P (t i) (t' i)) :
    DerivesEq P (Language.Term.func σ t) (Language.Term.func σ t') :=
  derivesEq_cong (derivesEq_refl (Language.Term.func σ Language.Term.var)) ht

/-- Equivalence between Fujii's proof-tree derivability `DerivesEq P` and Birkhoff's calculus
`FirstOrder.Language.Derives P.toFinEquations`. -/
theorem derivesEq_iff_derives (P : EqPresentation.{u}) {n : ℕ} {t s : SigmaTerm P.sig n} :
    DerivesEq P t s ↔ Language.Derives P.toFinEquations t s := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | ax h =>
      exact Language.Derives.of_mem_self (e := ⟨_, (_, _)⟩) ((P.mem_toFinEquations_iff).mpr h)
    | refl t => exact Language.Derives.refl t
    | sym _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cong _ _ ihs iht => exact (ihs.subst _).trans (Language.Derives.subst_congr iht _)
  · intro h
    induction h with
    | of_mem he σ => exact derivesEq_subst (derivesEq_ax ((P.mem_toFinEquations_iff).mp he)) σ
    | refl t => exact derivesEq_refl t
    | symm _ ih => exact derivesEq_sym ih
    | trans _ _ ih₁ ih₂ => exact derivesEq_trans ih₁ ih₂
    | func f _ ih => exact derivesEq_func f ih

end EquationalLogic

/-! ### Quotient Term Model and Soundness / Completeness (`thm:eq_logic_sound_complete`) -/

section SoundnessAndCompleteness

/-- Equivalence relation `DerivesEq P` as a `Setoid` on `SigmaTerm P.sig n`. -/
def derivesEqSetoid (P : EqPresentation.{u}) (n : ℕ) : Setoid (SigmaTerm P.sig n) where
  r := DerivesEq P
  iseqv := ⟨derivesEq_refl, fun h ↦ derivesEq_sym h, fun h₁ h₂ ↦ derivesEq_trans h₁ h₂⟩

/-- Definitional unfolding of `derivesEqSetoid`. -/
theorem derivesEqSetoid_def (P : EqPresentation.{u}) (n : ℕ) :
    derivesEqSetoid P n =
      ⟨DerivesEq P, ⟨derivesEq_refl, fun h ↦ derivesEq_sym h, fun h₁ h₂ ↦ derivesEq_trans h₁ h₂⟩⟩ :=
  by rfl

/-- Underlying relation of `derivesEqSetoid P n`. -/
@[simp] theorem derivesEqSetoid_rel (P : EqPresentation.{u}) {n : ℕ}
    {t s : SigmaTerm P.sig n} : (derivesEqSetoid P n).r t s ↔ DerivesEq P t s := by rfl

/-- Graded equivalence relation `Ē` on `SigmaTerm P.sig`. -/
def derivesEqGradedRel (P : EqPresentation.{u}) : GradedEquivRel (SigmaTerm P.sig) where
  rel := derivesEqSetoid P

/-- Definitional unfolding of `derivesEqGradedRel`. -/
theorem derivesEqGradedRel_def (P : EqPresentation.{u}) :
    derivesEqGradedRel P = ⟨derivesEqSetoid P⟩ := by rfl

/-- Degree-`n` component of `derivesEqGradedRel P` is `derivesEqSetoid P n`. -/
@[simp] theorem derivesEqGradedRel_rel (P : EqPresentation.{u}) (n : ℕ) :
    (derivesEqGradedRel P).rel n = derivesEqSetoid P n := by rfl

/-- The quotient term carrier `T^{⟨Σ | E⟩}_n = T(Σ)_n / Ē_n` used in the completeness proof
and as the free `⟨Σ | E⟩`-model on `n` generators. -/
@[expose] def FreePresModel (P : EqPresentation.{u}) (n : ℕ) : Type u :=
  Quotient (derivesEqSetoid P n)

/-- Canonical quotient map `T(Σ)_n → T^{⟨Σ | E⟩}_n`. -/
def freePresModelMk (P : EqPresentation.{u}) {n : ℕ} (t : SigmaTerm P.sig n) :
    FreePresModel P n :=
  Quotient.mk (derivesEqSetoid P n) t

/-- Definitional unfolding of `freePresModelMk`. -/
theorem freePresModelMk_def (P : EqPresentation.{u}) {n : ℕ} (t : SigmaTerm P.sig n) :
    freePresModelMk P t = Quotient.mk (derivesEqSetoid P n) t := by rfl

/-- Two terms have equal classes in `FreePresModel P n` iff `DerivesEq P t s`. -/
@[simp] theorem freePresModelMk_eq_iff (P : EqPresentation.{u}) {n : ℕ}
    {t s : SigmaTerm P.sig n} :
    freePresModelMk P t = freePresModelMk P s ↔ DerivesEq P t s := by
  exact Quotient.eq

/-- The quotient projection `freePresModelMk P` is surjective. -/
theorem freePresModelMk_surjective (P : EqPresentation.{u}) (n : ℕ) :
    Function.Surjective (freePresModelMk P (n := n)) := by
  exact Quotient.mk_surjective

/-- Induction principle for `FreePresModel P n`. -/
@[elab_as_elim] theorem freePresModel_induction_on (P : EqPresentation.{u}) {n : ℕ}
    {p : FreePresModel P n → Prop} (q : FreePresModel P n)
    (h : ∀ t : SigmaTerm P.sig n, p (freePresModelMk P t)) : p q := by
  exact Quotient.inductionOn q h

/-- Induction principle for `Fin k`-tuples in `FreePresModel P n`. -/
@[elab_as_elim] theorem freePresModel_induction_on_fin (P : EqPresentation.{u})
    {k n : ℕ} {p : (Fin k → FreePresModel P n) → Prop} (q : Fin k → FreePresModel P n)
    (h : ∀ t : Fin k → SigmaTerm P.sig n, p (fun i ↦ freePresModelMk P (t i))) : p q := by
  exact Quotient.induction_on_fintype_pi (S := fun _ : Fin k ↦ derivesEqSetoid P n) q h

/-- The `Σ`-algebra structure on `FreePresModel P n`, interpreting `σ` on congruence classes
via `[[t₁], …, [tₖ]] ↦ [σ(t₁, …, tₖ)]`. -/
instance instStructureFreePresModel (P : EqPresentation.{u}) (n : ℕ) :
    (signatureLanguage P.sig).Structure (FreePresModel P n) :=
  mkSigmaAlgebra fun {k} (σ : P.sig k) (u : Fin k → FreePresModel P n) ↦
    Quotient.finLiftOn (S := fun _ : Fin k ↦ derivesEqSetoid P n) u
      (fun ts ↦ freePresModelMk P (Language.Term.func (L := signatureLanguage P.sig) σ ts))
      fun _ _ h ↦ (freePresModelMk_eq_iff P).mpr
        (derivesEq_func σ fun i ↦ (derivesEqSetoid_rel P).mp (h i))

/-- Basic operation interpretation on `FreePresModel P n` acts syntactically on term classes. -/
@[simp] theorem funMap_freePresModelMk (P : EqPresentation.{u}) {k n : ℕ}
    (σ : (signatureLanguage P.sig).Functions k) (t : Fin k → SigmaTerm P.sig n) :
    Language.Structure.funMap σ (fun i ↦ freePresModelMk P (t i)) =
      freePresModelMk P (Language.Term.func σ t) := by
  exact congrFun₂ (Quotient.finLiftOn_mk (S := fun _ : Fin k ↦ derivesEqSetoid P n)
    (β := FreePresModel P n) t)
    (fun ts ↦ freePresModelMk P (Language.Term.func σ ts)) _

/-- Interpreting a `k`-ary term `s` at `[t₁], …, [tₖ]` in `FreePresModel P n` yields the class
of the simultaneous substitution `s.subst t`. -/
theorem realize_freePresModelMk (P : EqPresentation.{u}) {k n : ℕ}
    (s : SigmaTerm P.sig k) (t : Fin k → SigmaTerm P.sig n) :
    interpTerm (FreePresModel P n) s (fun i ↦ freePresModelMk P (t i)) =
      freePresModelMk P (s.subst t) := by
  induction s with
  | var i => rfl
  | func σ args ih =>
    simp only [interpTerm_func, ih, funMap_freePresModelMk]
    rfl

/-- For every `n : ℕ`, `FreePresModel P n` is a model of `P`. -/
theorem isPresModel_freePresModel (P : EqPresentation.{u}) (n : ℕ) :
    IsPresModel P (FreePresModel P n) := by
  intro k s s' hs
  funext u
  induction u using freePresModel_induction_on_fin P with | h t
  rw [realize_freePresModelMk, realize_freePresModelMk, freePresModelMk_eq_iff]
  exact ⟨EqProof.cong (EqProof.ax hs) (fun i ↦ EqProof.refl (t i))⟩

/-- **Theorem `thm:eq_logic_sound_complete` (1) — Soundness**: every equational theorem of
`P` is a semantic consequence of `P` in every carrier universe `w`. -/
theorem eq_logic_soundness (P : EqPresentation.{u}) {n : ℕ} {t s : SigmaTerm P.sig n}
    (h : DerivesEq P t s) : SemConseq.{u, w} P t s := by
  rcases h with ⟨p⟩
  intro A _ hA
  induction p with
  | ax hax => exact hA hax
  | refl t => exact algSatisfies_refl A t
  | sym _ ih => exact algSatisfies_symm ih
  | trans _ _ ih₁ ih₂ => exact algSatisfies_trans ih₁ ih₂
  | cong _ _ ihs iht =>
    funext a
    rw [interpTerm_subst, interpTerm_subst]
    have hsub : (fun i ↦ interpTerm A _ a) = (fun i ↦ interpTerm A _ a) :=
      funext fun i ↦ congrFun (iht i) a
    rw [congrFun ihs (fun i ↦ interpTerm A _ a)]
    exact congrArg (interpTerm A _) hsub

/-- **Theorem `thm:eq_logic_sound_complete` (2) — Completeness**: every semantic consequence
of `P` across models in universe `max u w` is an equational theorem of `P`. -/
theorem eq_logic_completeness (P : EqPresentation.{u}) {n : ℕ} {t s : SigmaTerm P.sig n}
    (h : SemConseq.{u, max u w} P t s) : DerivesEq P t s := by
  let Q := FreePresModel P n
  let e : ULift.{w} Q ≃[signatureLanguage P.sig] Q :=
    Language.Equiv.ulift (signatureLanguage P.sig) Q
  have hQ : IsPresModel P (ULift.{w} Q) :=
    isPresModel_of_equiv e.symm (isPresModel_freePresModel P n)
  have hsat : AlgSatisfies Q t s := by
    rw [algSatisfies_iff_satisfiesEquation]
    exact (Language.Equiv.satisfiesEquation_iff e).mp
      ((algSatisfies_iff_satisfiesEquation (ULift.{w} Q)).mp (h (ULift.{w} Q) hQ))
  have hv := congrFun hsat (fun i : Fin n ↦ freePresModelMk P (Language.Term.var i))
  have ht : interpTerm Q t (fun i ↦ freePresModelMk P (Language.Term.var i)) =
      freePresModelMk P t := by
    rw [realize_freePresModelMk, Language.Term.subst_var]
  have hs : interpTerm Q s (fun i ↦ freePresModelMk P (Language.Term.var i)) =
      freePresModelMk P s := by
    rw [realize_freePresModelMk, Language.Term.subst_var]
  rw [ht, hs, freePresModelMk_eq_iff] at hv
  exact hv

/-- Soundness and completeness of equational logic (`thm:eq_logic_sound_complete`). -/
theorem eq_logic_sound_and_complete (P : EqPresentation.{u}) {n : ℕ}
    {t s : SigmaTerm P.sig n} :
    DerivesEq P t s ↔ SemConseq.{u, max u w} P t s :=
  ⟨eq_logic_soundness P, eq_logic_completeness P⟩

/-- Completeness of equational logic for presentations in universe `0` over arbitrary carrier
universes `w`. -/
theorem eq_logic_completeness_zero (P : EqPresentation.{0}) {n : ℕ} {t s : SigmaTerm P.sig n}
    (h : SemConseq.{0, w} P t s) : DerivesEq P t s :=
  eq_logic_completeness.{0, w} P h

end SoundnessAndCompleteness

/-! ### Free Model Universal Property (`prop:free_model`) -/

section FreeModelUniversal

/-- Canonical insertion of the `n` generators `i ↦ [xᵢ⁽ⁿ⁾]` into `FreePresModel P n`. -/
def freeModelEta (P : EqPresentation.{u}) (n : ℕ) : Fin n → FreePresModel P n :=
  fun i ↦ freePresModelMk P (Language.Term.var i)

/-- Definitional unfolding of `freeModelEta`. -/
theorem freeModelEta_def (P : EqPresentation.{u}) (n : ℕ) :
    freeModelEta P n = fun i ↦ freePresModelMk P (Language.Term.var i) := by rfl

/-- Evaluating `freeModelEta P n` at `i : Fin n` yields `freePresModelMk P (Term.var i)`. -/
theorem freeModelEta_apply (P : EqPresentation.{u}) (n : ℕ) (i : Fin n) :
    freeModelEta P n i = freePresModelMk P (Language.Term.var i) := by rfl

/-- Canonical `Σ`-homomorphism `FreePresModel P n →[signatureLanguage P.sig] A` extending
`f : Fin n → A` into any `P`-model `A`. -/
def freeModelLift (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A) (f : Fin n → A) :
    FreePresModel P n →[signatureLanguage P.sig] A :=
  mkSigmaHom
    (Quotient.lift (fun t : SigmaTerm P.sig n ↦ t.realize f)
      fun _ _ hts ↦ (algSatisfies_iff A).mp
        ((semConseq_iff P).mp (eq_logic_soundness P ((derivesEqSetoid_rel P).mp hts)) A hA) f)
    fun {k} σ u ↦ by
      induction u using freePresModel_induction_on_fin P with | h ts
      rw [funMap_freePresModelMk P (σ := (σ : (signatureLanguage P.sig).Functions k))]
      change (Language.Term.func (L := signatureLanguage P.sig) σ ts).realize f =
        Language.Structure.funMap (L := signatureLanguage P.sig) σ
          (fun i ↦ (ts i).realize f)
      exact Language.Term.realize_func f σ ts

/-- Definitional unfolding of `freeModelLift`. -/
theorem freeModelLift_def (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A) (f : Fin n → A) :
    ⇑(freeModelLift P n hA f) =
      Quotient.lift (fun t : SigmaTerm P.sig n ↦ t.realize f)
        fun _ _ hts ↦ (algSatisfies_iff A).mp
          ((semConseq_iff P).mp
            (eq_logic_soundness P ((derivesEqSetoid_rel P).mp hts)) A hA) f := by
  rfl

/-- Evaluating `freeModelLift P n hA f` on `freePresModelMk P t` computes `t.realize f`. -/
@[simp] theorem freeModelLift_mk (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A) (f : Fin n → A)
    (t : SigmaTerm P.sig n) :
    freeModelLift P n hA f (freePresModelMk P t) = t.realize f := by rfl

/-- Evaluating `freeModelLift P n hA f` on a generator `freeModelEta P n i` returns `f i`. -/
@[simp] theorem freeModelLift_eta (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A) (f : Fin n → A)
    (i : Fin n) :
    freeModelLift P n hA f (freeModelEta P n i) = f i := by rfl

/-- Restricting `freeModelLift P n hA f` along `freeModelEta P n` recovers `f`. -/
@[simp] theorem freeModelLift_comp_eta (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A) (f : Fin n → A) :
    (freeModelLift P n hA f : FreePresModel P n → A) ∘ freeModelEta P n = f := by rfl

/-- Two `Σ`-homomorphisms out of `FreePresModel P n` agree if they agree on all generators
`freeModelEta P n i`. -/
theorem freeModel_hom_ext (P : EqPresentation.{u}) {n : ℕ} {A : Type w}
    [(signatureLanguage P.sig).Structure A]
    {g₁ g₂ : FreePresModel P n →[signatureLanguage P.sig] A}
    (h : ∀ i : Fin n, g₁ (freeModelEta P n i) = g₂ (freeModelEta P n i)) : g₁ = g₂ := by
  ext q
  induction q using freePresModel_induction_on P with | h t
  induction t with
  | var i => exact h i
  | func σ ts ih =>
    rw [← funMap_freePresModelMk, g₁.map_fun, g₂.map_fun]
    exact congrArg (Language.Structure.funMap σ) (funext ih)

/-- **Proposition `prop:free_model`**: `FreePresModel P n` is the free `P`-model on `Fin n`
via `freeModelEta P n`. -/
theorem freeModel_universal (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A) (f : Fin n → A) :
    ∃! g : FreePresModel P n →[signatureLanguage P.sig] A,
      (g : FreePresModel P n → A) ∘ freeModelEta P n = f := by
  refine ⟨freeModelLift P n hA f, freeModelLift_comp_eta P n hA f, fun g hg ↦ ?_⟩
  exact freeModel_hom_ext P fun i ↦ (congrFun hg i).trans (freeModelLift_eta P n hA f i).symm

/-- Universal mapping bijection `(FreePresModel P n →[signatureLanguage P.sig] A) ≃ (Fin n → A)`
for any `P`-model `A`. -/
def freeModelHomEquiv (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A) :
    (FreePresModel P n →[signatureLanguage P.sig] A) ≃ (Fin n → A) where
  toFun g := (g : FreePresModel P n → A) ∘ freeModelEta P n
  invFun := freeModelLift P n hA
  left_inv _ := freeModel_hom_ext P fun i ↦ freeModelLift_eta P n hA _ i
  right_inv f := freeModelLift_comp_eta P n hA f

/-- Definitional unfolding of `freeModelHomEquiv`. -/
theorem freeModelHomEquiv_def (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A) :
    freeModelHomEquiv P n hA =
      ⟨fun g ↦ (g : FreePresModel P n → A) ∘ freeModelEta P n, freeModelLift P n hA,
        fun _ ↦ freeModel_hom_ext P fun i ↦ freeModelLift_eta P n hA _ i,
        freeModelLift_comp_eta P n hA⟩ := by rfl

/-- Forward map of `freeModelHomEquiv` evaluates `g` on generator `freeModelEta P n i`. -/
@[simp] theorem freeModelHomEquiv_apply (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A)
    (g : FreePresModel P n →[signatureLanguage P.sig] A) (i : Fin n) :
    freeModelHomEquiv P n hA g i = g (freeModelEta P n i) := by rfl

/-- Inverse map of `freeModelHomEquiv` lifts `f` via `freeModelLift`. -/
@[simp] theorem freeModelHomEquiv_symm_apply (P : EqPresentation.{u}) (n : ℕ) {A : Type w}
    [(signatureLanguage P.sig).Structure A] (hA : IsPresModel P A) (f : Fin n → A) :
    (freeModelHomEquiv P n hA).symm f = freeModelLift P n hA f := by rfl

end FreeModelUniversal

end Papers.arxiv_2004_10983
