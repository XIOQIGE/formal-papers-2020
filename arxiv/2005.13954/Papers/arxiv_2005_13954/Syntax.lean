module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán Dunne, J. B. Wells, Fairouz
   Kamareddine, "Adding an Abstraction Barrier to ZF Set Theory", arXiv:2005.13954,
   https://arxiv.org/abs/2005.13954. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics

/-!
# First-Order Syntax, Definite Descriptions, and Set-Theoretic Languages

This module formalizes Section 2.1 (`sec:fol-zf`) and the abbreviation syntax of Sections 2.2,
2.3, and 3.1 of Ciarán Dunne, J. B. Wells, and Fairouz Kamareddine,
*Adding an Abstraction Barrier to ZF Set Theory* (`arXiv:2005.13954`).

## Main definitions

* `binRelLang`: Relational `FirstOrder.Language` with binary relation symbols indexed by `R`.
* `ZfpRel`, `L_ZF`, `L_ZFP`: First-order languages of ZF (`∈`) and ZFP (`∈`, `π₁`, `π₂`).
* `all₁`, `ex₁`, `exUnique₁`, `allF`, `exF`, `exUniqueF`: Variable-binding combinators on
  `FirstOrder.Language.Formula`.
* `DescPred`, `DescTerm`, `DescFormula`: First-order syntax with equality and definite
  descriptions (`ι x : φ`), matching the MBNF grammar in Section 2.1.
* `evalTerm`, `DescFormula.Realize`: Semantics with undefined value `⊥` (`Option.none`) where
  every atomic predicate (including equality) evaluates to `False` on `⊥`.
* `elimFormula`, `elimSentence`: Syntactic elimination of definite descriptions into
  `FirstOrder.Language.Formula` and `FirstOrder.Language.Sentence`.
* Section 2.2, 2.3, and 3.1 abbreviations (set operations, Kuratowski pairs, `Set`/`Pair` guards).

## Main results

* `realize_elimFormula`: Semantic equivalence between `⊥`-semantics for definite descriptions and
  the syntactic definite-description elimination rule of Section 2.1.
-/

public section

namespace Papers.arxiv_2005_13954

universe u

open FirstOrder Language

/-! ### Relational First-Order Languages for ZF and ZFP -/

/-- The three non-equality binary relation symbols of ZFP: set membership `∈`, first projection
`π₁`, and second projection `π₂`. -/
inductive ZfpRel : Type
  | mem
  | proj1
  | proj2
  deriving DecidableEq

/-- A purely relational first-order language whose only symbols are binary relations indexed by
`R`. -/
@[expose] def binRelLang (R : Type) : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => R
    | _ => Empty

instance (R : Type) : (binRelLang R).IsRelational := fun _ ↦
  show IsEmpty Empty from inferInstance

/-- The first-order language of ZF set theory, with a single binary relation symbol `∈`. -/
abbrev L_ZF : FirstOrder.Language.{0, 0} := binRelLang Unit

/-- The first-order language of ZFP set theory, with binary relation symbols `∈`, `π₁`, `π₂`. -/
abbrev L_ZFP : FirstOrder.Language.{0, 0} := binRelLang ZfpRel

/-- Binary relation interpretation in a `binRelLang R`-structure. -/
@[expose] def binRel {R : Type} {M : Type*} [(binRelLang R).Structure M] (r : R) (a b : M) : Prop :=
  Structure.RelMap (L := binRelLang R) (n := 2) r ![a, b]

/-- Semantic characterization of `binRel` in terms of `Structure.RelMap`. -/
theorem binRel_eq_relMap {R : Type} {M : Type*} [(binRelLang R).Structure M] (r : R) (a b : M) :
    binRel r a b ↔ Structure.RelMap (L := binRelLang R) (n := 2) r ![a, b] :=
  Iff.rfl

/-- Set membership `a ∈ b` in an `L_ZF`-structure. -/
@[expose] def zfMem {M : Type*} [L_ZF.Structure M] (a b : M) : Prop :=
  binRel () a b

/-- Set membership `a ∈ b` in an `L_ZFP`-structure. -/
@[expose] def zfpMem {M : Type*} [L_ZFP.Structure M] (a b : M) : Prop :=
  binRel ZfpRel.mem a b

/-- First-projection relation `a π₁ p` in an `L_ZFP`-structure. -/
@[expose] def zfpProj1 {M : Type*} [L_ZFP.Structure M] (a b : M) : Prop :=
  binRel ZfpRel.proj1 a b

/-- Second-projection relation `b π₂ p` in an `L_ZFP`-structure. -/
@[expose] def zfpProj2 {M : Type*} [L_ZFP.Structure M] (a b : M) : Prop :=
  binRel ZfpRel.proj2 a b

theorem zfpMem_iff_relMap {M : Type*} [L_ZFP.Structure M] (a b : M) :
    zfpMem a b ↔ Structure.RelMap (L := L_ZFP) (n := 2) (ZfpRel.mem : L_ZFP.Relations 2) ![a, b] :=
  Iff.rfl

theorem zfpProj1_iff_relMap {M : Type*} [L_ZFP.Structure M] (a b : M) :
    zfpProj1 a b ↔
      Structure.RelMap (L := L_ZFP) (n := 2) (ZfpRel.proj1 : L_ZFP.Relations 2) ![a, b] :=
  Iff.rfl

theorem zfpProj2_iff_relMap {M : Type*} [L_ZFP.Structure M] (a b : M) :
    zfpProj2 a b ↔
      Structure.RelMap (L := L_ZFP) (n := 2) (ZfpRel.proj2 : L_ZFP.Relations 2) ![a, b] :=
  Iff.rfl

/-! ### Variable-Binding Combinators on `FirstOrder.Language.Formula` -/

/-- Maps `Option α` to `α ⊕ Unit`, sending `none` to the bound coordinate `Sum.inr ()`. -/
def sumOfOpt {α : Type*} : Option α → α ⊕ Unit
  | none => .inr ()
  | some a => .inl a

/-- Maps `Fin (n + 1)` to `Fin n ⊕ Unit`, sending `0` to `Sum.inr ()` and `i.succ` to `.inl i`. -/
def sumOfFinSucc {n : ℕ} : Fin (n + 1) → Fin n ⊕ Unit :=
  Fin.cases (.inr ()) Sum.inl

/-- Equality formula `a = b` between free variables in any first-order language. -/
def eqF {L : FirstOrder.Language} {α : Type*} (a b : α) : L.Formula α :=
  Term.equal (.var a) (.var b)

/-- Binary relation formula `r(a, b)` in `binRelLang R`. -/
def rel₂F {R : Type} {α : Type*} (r : R) (a b : α) : (binRelLang R).Formula α :=
  Relations.formula₂ (L := binRelLang R) (r : (binRelLang R).Relations 2) (.var a) (.var b)

/-- Membership formula `a ∈ b` in `L_ZF`. -/
def memF {α : Type*} (a b : α) : L_ZF.Formula α :=
  rel₂F () a b

/-- Membership formula `a ∈ b` in `L_ZFP`. -/
def zfpMemF {α : Type*} (a b : α) : L_ZFP.Formula α :=
  rel₂F ZfpRel.mem a b

/-- First-projection formula `a π₁ b` in `L_ZFP`. -/
def zfpProj1F {α : Type*} (a b : α) : L_ZFP.Formula α :=
  rel₂F ZfpRel.proj1 a b

/-- Second-projection formula `a π₂ b` in `L_ZFP`. -/
def zfpProj2F {α : Type*} (a b : α) : L_ZFP.Formula α :=
  rel₂F ZfpRel.proj2 a b

/-- Universal quantification over the `none` variable of an `Option α`-indexed formula. -/
noncomputable def all₁ {L : FirstOrder.Language} {α : Type*}
    (φ : L.Formula (Option α)) : L.Formula α :=
  (φ.relabel sumOfOpt).iAlls Unit

/-- Existential quantification over the `none` variable of an `Option α`-indexed formula. -/
noncomputable def ex₁ {L : FirstOrder.Language} {α : Type*}
    (φ : L.Formula (Option α)) : L.Formula α :=
  (φ.relabel sumOfOpt).iExs Unit

/-- Unique-existence quantification `∃!` over the `none` variable of an `Option α`-indexed
formula. -/
noncomputable def exUnique₁ {L : FirstOrder.Language} {α : Type*}
    (φ : L.Formula (Option α)) : L.Formula α :=
  (φ.relabel sumOfOpt).iExsUnique Unit

/-- Universal quantification over variable `0` of a `Fin (n + 1)`-indexed formula. -/
noncomputable def allF {L : FirstOrder.Language} {n : ℕ}
    (φ : L.Formula (Fin (n + 1))) : L.Formula (Fin n) :=
  (φ.relabel sumOfFinSucc).iAlls Unit

/-- Existential quantification over variable `0` of a `Fin (n + 1)`-indexed formula. -/
noncomputable def exF {L : FirstOrder.Language} {n : ℕ}
    (φ : L.Formula (Fin (n + 1))) : L.Formula (Fin n) :=
  (φ.relabel sumOfFinSucc).iExs Unit

/-- Unique-existence quantification `∃!` over variable `0` of a `Fin (n + 1)`-indexed formula. -/
noncomputable def exUniqueF {L : FirstOrder.Language} {n : ℕ}
    (φ : L.Formula (Fin (n + 1))) : L.Formula (Fin n) :=
  (φ.relabel sumOfFinSucc).iExsUnique Unit

/-- Converts a `Fin 0`-indexed formula into a `FirstOrder.Language.Sentence`. -/
def sentenceOfFin0 {L : FirstOrder.Language} (φ : L.Formula (Fin 0)) : L.Sentence :=
  φ.relabel Fin.elim0

private theorem sumElim_comp_sumOfOpt {α M : Type*} (v : α → M) (f : Unit → M) :
    Sum.elim v f ∘ sumOfOpt = Option.elim' (f ()) v := by
  funext x
  cases x <;> rfl

private theorem sumElim_comp_sumOfFinSucc {n : ℕ} {M : Type*} (v : Fin n → M) (f : Unit → M) :
    Sum.elim v f ∘ sumOfFinSucc = Fin.cons (f ()) v := by
  funext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

@[simp]
theorem realize_eqF {L : FirstOrder.Language} {α M : Type*} [L.Structure M]
    (a b : α) (v : α → M) :
    (eqF (L := L) a b).Realize v ↔ v a = v b := by
  simp [eqF]

@[simp]
theorem realize_rel₂F {R : Type} {α M : Type*} [(binRelLang R).Structure M]
    (r : R) (a b : α) (v : α → M) :
    (rel₂F r a b).Realize v ↔ binRel r (v a) (v b) := by
  exact Formula.realize_rel₂ (L := binRelLang R) (R := r) (t₁ := .var a) (t₂ := .var b)

@[simp]
theorem realize_memF {α M : Type*} [L_ZF.Structure M] (a b : α) (v : α → M) :
    (memF a b).Realize v ↔ zfMem (v a) (v b) := by
  simp [memF, zfMem]

@[simp]
theorem realize_zfpMemF {α M : Type*} [L_ZFP.Structure M] (a b : α) (v : α → M) :
    (zfpMemF a b).Realize v ↔ zfpMem (v a) (v b) := by
  simp [zfpMemF, zfpMem]

@[simp]
theorem realize_zfpProj1F {α M : Type*} [L_ZFP.Structure M] (a b : α) (v : α → M) :
    (zfpProj1F a b).Realize v ↔ zfpProj1 (v a) (v b) := by
  simp [zfpProj1F, zfpProj1]

@[simp]
theorem realize_zfpProj2F {α M : Type*} [L_ZFP.Structure M] (a b : α) (v : α → M) :
    (zfpProj2F a b).Realize v ↔ zfpProj2 (v a) (v b) := by
  simp [zfpProj2F, zfpProj2]

@[simp]
theorem realize_all₁ {L : FirstOrder.Language} {α M : Type*} [L.Structure M]
    (φ : L.Formula (Option α)) (v : α → M) :
    (all₁ φ).Realize v ↔ ∀ x : M, φ.Realize (Option.elim' x v) := by
  rw [all₁, Formula.realize_iAlls]
  constructor
  · intro h x
    simpa [Formula.realize_relabel, sumElim_comp_sumOfOpt] using h (fun _ ↦ x)
  · intro h f
    simpa [Formula.realize_relabel, sumElim_comp_sumOfOpt] using h (f ())

@[simp]
theorem realize_ex₁ {L : FirstOrder.Language} {α M : Type*} [L.Structure M]
    (φ : L.Formula (Option α)) (v : α → M) :
    (ex₁ φ).Realize v ↔ ∃ x : M, φ.Realize (Option.elim' x v) := by
  rw [ex₁, Formula.realize_iExs]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f (), by simpa [Formula.realize_relabel, sumElim_comp_sumOfOpt] using hf⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ ↦ x, by simpa [Formula.realize_relabel, sumElim_comp_sumOfOpt] using hx⟩

@[simp]
theorem realize_exUnique₁ {L : FirstOrder.Language} {α M : Type*} [L.Structure M]
    (φ : L.Formula (Option α)) (v : α → M) :
    (exUnique₁ φ).Realize v ↔ ∃! x : M, φ.Realize (Option.elim' x v) := by
  rw [exUnique₁, Formula.realize_iExsUnique]
  constructor
  · rintro ⟨f, hf, huniq⟩
    refine ⟨f (), by simpa [Formula.realize_relabel, sumElim_comp_sumOfOpt] using hf,
      fun y hy ↦ ?_⟩
    have hfun : (fun _ : Unit ↦ y) = f :=
      huniq (fun _ ↦ y) (by simpa [Formula.realize_relabel, sumElim_comp_sumOfOpt] using hy)
    exact congrFun hfun ()
  · rintro ⟨x, hx, huniq⟩
    refine ⟨fun _ ↦ x, by simpa [Formula.realize_relabel, sumElim_comp_sumOfOpt] using hx,
      fun g hg ↦ ?_⟩
    funext u
    cases u
    exact huniq (g ()) (by simpa [Formula.realize_relabel, sumElim_comp_sumOfOpt] using hg)

@[simp]
theorem realize_allF {L : FirstOrder.Language} {n : ℕ} {M : Type*} [L.Structure M]
    (φ : L.Formula (Fin (n + 1))) (v : Fin n → M) :
    (allF φ).Realize v ↔ ∀ x : M, φ.Realize (Fin.cons x v) := by
  rw [allF, Formula.realize_iAlls]
  constructor
  · intro h x
    simpa [Formula.realize_relabel, sumElim_comp_sumOfFinSucc] using h (fun _ ↦ x)
  · intro h f
    simpa [Formula.realize_relabel, sumElim_comp_sumOfFinSucc] using h (f ())

@[simp]
theorem realize_exF {L : FirstOrder.Language} {n : ℕ} {M : Type*} [L.Structure M]
    (φ : L.Formula (Fin (n + 1))) (v : Fin n → M) :
    (exF φ).Realize v ↔ ∃ x : M, φ.Realize (Fin.cons x v) := by
  rw [exF, Formula.realize_iExs]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f (), by simpa [Formula.realize_relabel, sumElim_comp_sumOfFinSucc] using hf⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ ↦ x, by simpa [Formula.realize_relabel, sumElim_comp_sumOfFinSucc] using hx⟩

@[simp]
theorem realize_exUniqueF {L : FirstOrder.Language} {n : ℕ} {M : Type*} [L.Structure M]
    (φ : L.Formula (Fin (n + 1))) (v : Fin n → M) :
    (exUniqueF φ).Realize v ↔ ∃! x : M, φ.Realize (Fin.cons x v) := by
  rw [exUniqueF, Formula.realize_iExsUnique]
  constructor
  · rintro ⟨f, hf, huniq⟩
    refine ⟨f (), by simpa [Formula.realize_relabel, sumElim_comp_sumOfFinSucc] using hf,
      fun y hy ↦ ?_⟩
    have hfun : (fun _ : Unit ↦ y) = f :=
      huniq (fun _ ↦ y) (by simpa [Formula.realize_relabel, sumElim_comp_sumOfFinSucc] using hy)
    exact congrFun hfun ()
  · rintro ⟨x, hx, huniq⟩
    refine ⟨fun _ ↦ x, by simpa [Formula.realize_relabel, sumElim_comp_sumOfFinSucc] using hx,
      fun g hg ↦ ?_⟩
    funext u
    cases u
    exact huniq (g ()) (by simpa [Formula.realize_relabel, sumElim_comp_sumOfFinSucc] using hg)

@[simp]
theorem realize_sentenceOfFin0 {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    (φ : L.Formula (Fin 0)) :
    M ⊨ sentenceOfFin0 φ ↔ φ.Realize (Fin.elim0 : Fin 0 → M) := by
  rw [sentenceOfFin0, Sentence.Realize, Formula.realize_relabel]
  have h : (default : Empty → M) ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → M) := by
    funext i; exact i.elim0
  rw [h]

/-! ### First-Order Logic with Equality and Definite Descriptions (Section 2.1) -/

/-- Binary predicate symbols in the paper's MBNF syntax: either a relation symbol from `R` or
equality `=`. -/
inductive DescPred (R : Type) : Type
  | rel : R → DescPred R
  | eq : DescPred R
  deriving DecidableEq

mutual
  /-- First-order terms with definite descriptions (`x` or `ι x : φ`) in `n` free de Bruijn
  variables `Fin n`. Binders (`iota`, `all`) bind variable `0` and shift outer variables via
  `Fin.succ`, so `α`-equivalence is structural. -/
  inductive DescTerm (R : Type) : ℕ → Type
    | var {n : ℕ} : Fin n → DescTerm R n
    | iota {n : ℕ} : DescFormula R (n + 1) → DescTerm R n

  /-- First-order formulas with definite descriptions (`X ~ Y`, `φ → ψ`, `¬φ`, `∀ x : φ`) in
  `n` free de Bruijn variables `Fin n`. -/
  inductive DescFormula (R : Type) : ℕ → Type
    | atom {n : ℕ} : DescPred R → DescTerm R n → DescTerm R n → DescFormula R n
    | imp {n : ℕ} : DescFormula R n → DescFormula R n → DescFormula R n
    | not {n : ℕ} : DescFormula R n → DescFormula R n
    | all {n : ℕ} : DescFormula R (n + 1) → DescFormula R n
end

/-- Lifts a variable renaming `f : Fin m → Fin n` under a single binder. -/
def liftVar {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i ↦ (f i).succ)

mutual
  /-- Renaming free variables in a `DescTerm`. -/
  def DescTerm.map {R : Type} {m n : ℕ} (f : Fin m → Fin n) : DescTerm R m → DescTerm R n
    | .var i => .var (f i)
    | .iota φ => .iota (φ.map (liftVar f))

  /-- Renaming free variables in a `DescFormula`. -/
  def DescFormula.map {R : Type} {m n : ℕ} (f : Fin m → Fin n) :
      DescFormula R m → DescFormula R n
    | .atom p X Y => .atom p (X.map f) (Y.map f)
    | .imp φ ψ => .imp (φ.map f) (ψ.map f)
    | .not φ => .not (φ.map f)
    | .all φ => .all (φ.map (liftVar f))
end

/-- Weakens a `DescTerm` by shifting all free variables up by 1 (`Fin.succ`). -/
def DescTerm.shift {R : Type} {n : ℕ} (t : DescTerm R n) : DescTerm R (n + 1) :=
  t.map Fin.succ

/-- Weakens a `DescFormula` by shifting all free variables up by 1 (`Fin.succ`). -/
def DescFormula.shift {R : Type} {n : ℕ} (φ : DescFormula R n) : DescFormula R (n + 1) :=
  φ.map Fin.succ

mutual
  /-- Syntactic size of a `DescTerm`, invariant under variable renaming. -/
  @[expose] def DescTerm.size {R : Type} {n : ℕ} : DescTerm R n → ℕ
    | .var _ => 1
    | .iota φ => φ.size + 2

  /-- Syntactic size of a `DescFormula`, invariant under variable renaming. -/
  @[expose] def DescFormula.size {R : Type} {n : ℕ} : DescFormula R n → ℕ
    | .atom _ X Y => X.size + Y.size + 2
    | .imp φ ψ => φ.size + ψ.size + 1
    | .not φ => φ.size + 1
    | .all φ => φ.size + 1
end

private theorem DescTerm.size_pos {R : Type} {n : ℕ} (t : DescTerm R n) : 1 ≤ t.size := by
  cases t <;> simp [DescTerm.size]

private theorem DescFormula.size_pos {R : Type} {n : ℕ} (φ : DescFormula R n) : 1 ≤ φ.size := by
  cases φ <;> simp [DescFormula.size]

mutual
  private theorem DescTerm.size_map {R : Type} {m n : ℕ} (f : Fin m → Fin n) :
      ∀ t : DescTerm R m, (t.map f).size = t.size
    | .var _ => rfl
    | .iota φ => by simp [DescTerm.map, DescTerm.size, φ.size_map]

  private theorem DescFormula.size_map {R : Type} {m n : ℕ} (f : Fin m → Fin n) :
      ∀ φ : DescFormula R m, (φ.map f).size = φ.size
    | .atom _ X Y => by simp [DescFormula.map, DescFormula.size, X.size_map, Y.size_map]
    | .imp φ ψ => by simp [DescFormula.map, DescFormula.size, φ.size_map, ψ.size_map]
    | .not φ => by simp [DescFormula.map, DescFormula.size, φ.size_map]
    | .all φ => by simp [DescFormula.map, DescFormula.size, φ.size_map]
end

/-- Evaluates a binary predicate symbol `DescPred R` on two elements of a `binRelLang R`-structure.
-/
def evalDescPred {R : Type} {M : Type*} [(binRelLang R).Structure M] :
    DescPred R → M → M → Prop
  | .rel r, x, y => binRel r x y
  | .eq, x, y => x = y

@[simp]
theorem evalDescPred_rel {R : Type} {M : Type*} [(binRelLang R).Structure M]
    (r : R) (x y : M) : evalDescPred (.rel r) x y ↔ binRel r x y :=
  Iff.rfl

@[simp]
theorem evalDescPred_eq {R : Type} {M : Type*} [(binRelLang R).Structure M]
    (x y : M) : evalDescPred (R := R) .eq x y ↔ x = y :=
  Iff.rfl

mutual
  private noncomputable def evalTermAux {R : Type} {M : Type u} [(binRelLang R).Structure M]
      {n : ℕ} : DescTerm R n → (Fin n → M) → Option M
    | .var i, v => some (v i)
    | .iota φ, v => by
        classical
        exact if h : ∃! x : M, (realizeAux φ (Fin.cons x v)).down
          then some h.choose else none

  private noncomputable def realizeAux {R : Type} {M : Type u} [(binRelLang R).Structure M]
      {n : ℕ} : DescFormula R n → (Fin n → M) → ULift.{u} Prop
    | .atom p X Y, v =>
        ⟨match evalTermAux X v, evalTermAux Y v with
        | some x, some y => evalDescPred p x y
        | _, _ => False⟩
    | .imp φ ψ, v => ⟨(realizeAux φ v).down → (realizeAux ψ v).down⟩
    | .not φ, v => ⟨¬ (realizeAux φ v).down⟩
    | .all φ, v => ⟨∀ x : M, (realizeAux φ (Fin.cons x v)).down⟩
end

/-- Evaluates a `DescTerm` in a `binRelLang R`-structure under assignment `v`.
A definite description `ι x : φ` evaluates to `some x` if `x` is the unique element satisfying
`φ`, and to `none` (`⊥`, outside the domain of discourse) otherwise. -/
noncomputable def evalTerm {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (t : DescTerm R n) (v : Fin n → M) : Option M :=
  evalTermAux t v

/-- Evaluates a `DescFormula` under the paper's `⊥`-semantics: any atomic predicate (including
equality) applied to `none` (`⊥`) evaluates to `False`. -/
noncomputable def DescFormula.Realize {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (φ : DescFormula R n) (v : Fin n → M) : Prop :=
  (realizeAux φ v).down

@[simp]
theorem evalTerm_var {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (i : Fin n) (v : Fin n → M) :
    evalTerm (R := R) (.var i) v = some (v i) := by
  simp [evalTerm, evalTermAux]

theorem evalTerm_iota_eq_some {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} {φ : DescFormula R (n + 1)} {v : Fin n → M} {x : M}
    (hx : φ.Realize (Fin.cons x v)) (huniq : ∀ y, φ.Realize (Fin.cons y v) → y = x) :
    evalTerm (.iota φ) v = some x := by
  have hu : ∃! y : M, (realizeAux φ (Fin.cons y v)).down := ⟨x, hx, huniq⟩
  simp only [evalTerm, evalTermAux, dite_eq_left_of_eq_true (eq_true hu)]
  congr 1
  exact huniq hu.choose hu.choose_spec.1

theorem evalTerm_iota_eq_none {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} {φ : DescFormula R (n + 1)} {v : Fin n → M}
    (h : ¬ ∃! x : M, φ.Realize (Fin.cons x v)) :
    evalTerm (.iota φ) v = none := by
  have h' : ¬ ∃! x : M, (realizeAux φ (Fin.cons x v)).down := h
  simp only [evalTerm, evalTermAux, dite_eq_right_of_eq_false (eq_false h')]

@[simp]
theorem DescFormula.realize_atom {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (p : DescPred R) (X Y : DescTerm R n) (v : Fin n → M) :
    (DescFormula.atom p X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => evalDescPred p x y
      | _, _ => False := by
  simp only [DescFormula.Realize, realizeAux, evalTerm]
  exact Iff.rfl

@[simp]
theorem DescFormula.realize_imp {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (φ ψ : DescFormula R n) (v : Fin n → M) :
    (DescFormula.imp φ ψ).Realize v ↔ (φ.Realize v → ψ.Realize v) := by
  simp [DescFormula.Realize, realizeAux]

@[simp]
theorem DescFormula.realize_not {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (φ : DescFormula R n) (v : Fin n → M) :
    (DescFormula.not φ).Realize v ↔ ¬ φ.Realize v := by
  simp [DescFormula.Realize, realizeAux]

@[simp]
theorem DescFormula.realize_all {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (φ : DescFormula R (n + 1)) (v : Fin n → M) :
    (DescFormula.all φ).Realize v ↔ ∀ x : M, φ.Realize (Fin.cons x v) := by
  simp [DescFormula.Realize, realizeAux]

/-- A term is *defined* under assignment `v` iff it does not evaluate to `⊥` (`none`). -/
def DescTerm.IsDefined {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (t : DescTerm R n) (v : Fin n → M) : Prop :=
  (evalTerm t v).isSome

/-- Satisfaction of a closed `DescFormula` (sentence) in a `binRelLang R`-structure. -/
def DescFormula.Models {R : Type} (M : Type*) [(binRelLang R).Structure M]
    (φ : DescFormula R 0) : Prop :=
  φ.Realize (Fin.elim0 : Fin 0 → M)

theorem DescFormula.models_eq {R : Type} (M : Type*) [(binRelLang R).Structure M]
    (φ : DescFormula R 0) :
    φ.Models M ↔ φ.Realize (Fin.elim0 : Fin 0 → M) :=
  Iff.rfl

@[simp]
theorem DescTerm.shift_var {R : Type} {n : ℕ} (i : Fin n) :
    (DescTerm.var (R := R) i).shift = .var i.succ := by
  rfl

private theorem finCons_comp_liftVar {m n : ℕ} {M : Type*} (f : Fin m → Fin n)
    (x : M) (v : Fin n → M) :
    Fin.cons x v ∘ liftVar f = Fin.cons x (v ∘ f) := by
  funext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

mutual
  theorem evalTerm_map {R : Type} {M : Type*} [(binRelLang R).Structure M]
      {m n : ℕ} (f : Fin m → Fin n) (v : Fin n → M) :
      ∀ t : DescTerm R m, evalTerm (t.map f) v = evalTerm t (v ∘ f)
    | .var _ => rfl
    | .iota φ => by
        classical
        simp only [DescTerm.map]
        have hiff : ∀ x : M,
            (φ.map (liftVar f)).Realize (Fin.cons x v) ↔
            φ.Realize (Fin.cons x (v ∘ f)) := fun x ↦ by
          rw [DescFormula.realize_map, finCons_comp_liftVar]
        have hex : (∃! x : M, (φ.map (liftVar f)).Realize (Fin.cons x v)) ↔
            (∃! x : M, φ.Realize (Fin.cons x (v ∘ f))) := by
          simp_rw [hiff]
        by_cases h1 : ∃! x : M, (φ.map (liftVar f)).Realize (Fin.cons x v)
        · rcases h1 with ⟨x, hx, huniq⟩
          rw [evalTerm_iota_eq_some hx huniq,
            evalTerm_iota_eq_some ((hiff x).1 hx) (fun y hy ↦ huniq y ((hiff y).2 hy))]
        · have h2 : ¬ ∃! x : M, φ.Realize (Fin.cons x (v ∘ f)) := fun h ↦ h1 (hex.2 h)
          rw [evalTerm_iota_eq_none h1, evalTerm_iota_eq_none h2]

  theorem DescFormula.realize_map {R : Type} {M : Type*} [(binRelLang R).Structure M]
      {m n : ℕ} (f : Fin m → Fin n) (v : Fin n → M) :
      ∀ φ : DescFormula R m, (φ.map f).Realize v ↔ φ.Realize (v ∘ f)
    | .atom p X Y => by
        simp only [DescFormula.map, DescFormula.realize_atom, evalTerm_map]
    | .imp φ ψ => by
        simp only [DescFormula.map, DescFormula.realize_imp, φ.realize_map, ψ.realize_map]
    | .not φ => by
        simp only [DescFormula.map, DescFormula.realize_not, φ.realize_map]
    | .all φ => by
        simp only [DescFormula.map, DescFormula.realize_all]
        refine forall_congr' fun x ↦ ?_
        rw [φ.realize_map, finCons_comp_liftVar]
end

@[simp]
theorem evalTerm_shift {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (t : DescTerm R n) (x : M) (v : Fin n → M) :
    evalTerm t.shift (Fin.cons x v) = evalTerm t v := by
  rw [DescTerm.shift, evalTerm_map]
  rfl

@[simp]
theorem DescFormula.realize_shift {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (φ : DescFormula R n) (x : M) (v : Fin n → M) :
    φ.shift.Realize (Fin.cons x v) ↔ φ.Realize v := by
  rw [DescFormula.shift, DescFormula.realize_map]
  rfl

/-! ### Syntactic Elimination of Definite Descriptions (Section 2.1, L659–672) -/

/-- Atomic formula in `binRelLang R` for a `DescPred R` on variables `a` and `b`. -/
def descPredF {R : Type} {α : Type*} : DescPred R → α → α → (binRelLang R).Formula α
  | .rel r, a, b => rel₂F r a b
  | .eq, a, b => eqF a b

@[simp]
theorem realize_descPredF {R : Type} {α M : Type*} [(binRelLang R).Structure M]
    (p : DescPred R) (a b : α) (v : α → M) :
    (descPredF p a b).Realize v ↔ evalDescPred p (v a) (v b) := by
  cases p <;> simp [descPredF, evalDescPred]

mutual
  /-- Eliminates definite descriptions from an atomic formula `X ~ Y` using the paper's left/right
  elimination rule:
  `((ι x : φ) ~ Y) := (∃ x, x ~ Y ∧ φ) ∧ (∃! x, φ)`. -/
  noncomputable def elimAtom {R : Type} {n : ℕ} (p : DescPred R) :
      (X Y : DescTerm R n) → (binRelLang R).Formula (Fin n)
    | .var a, .var b => descPredF p a b
    | .iota φ, Y =>
        exF (elimAtom p (.var 0) Y.shift ⊓ elimFormula φ) ⊓
          exUniqueF (elimFormula φ)
    | .var a, .iota ψ =>
        exF (elimAtom p (.var a.succ) (.var 0) ⊓ elimFormula ψ) ⊓
          exUniqueF (elimFormula ψ)
  termination_by X Y => X.size + Y.size + 1
  decreasing_by
    all_goals simp only [DescTerm.size, DescTerm.shift, DescTerm.size_map]; omega

  /-- Eliminates all definite descriptions from a `DescFormula`, producing an equivalent formula
  in Mathlib's canonical `FirstOrder.Language.Formula`. -/
  noncomputable def elimFormula {R : Type} {n : ℕ} :
      DescFormula R n → (binRelLang R).Formula (Fin n)
    | .atom p X Y => elimAtom p X Y
    | .imp φ ψ => (elimFormula φ).imp (elimFormula ψ)
    | .not φ => (elimFormula φ).not
    | .all φ => allF (elimFormula φ)
  termination_by φ => φ.size
  decreasing_by
    all_goals simp only [DescFormula.size]; omega
end

/-- Eliminates definite descriptions from a closed `DescFormula` to obtain a canonical
`FirstOrder.Language.Sentence`. -/
noncomputable def elimSentence {R : Type} (φ : DescFormula R 0) : (binRelLang R).Sentence :=
  sentenceOfFin0 (elimFormula φ)

mutual
  private theorem realize_elimAtom {R : Type} {M : Type*} [(binRelLang R).Structure M]
      {n : ℕ} (p : DescPred R) (X Y : DescTerm R n) (v : Fin n → M) :
      (elimAtom p X Y).Realize v ↔ (DescFormula.atom p X Y).Realize v := by
    match X, Y with
    | .var a, .var b =>
        simp [elimAtom]
    | .iota φ, Y =>
        classical
        rw [elimAtom]
        simp only [Formula.realize_inf, realize_exF, realize_exUniqueF]
        have hsub : ∀ x : M,
            (elimAtom p (.var 0) Y.shift).Realize (Fin.cons x v) ↔
            match evalTerm Y v with
            | some y => evalDescPred p x y
            | none => False := fun x ↦ by
          rw [realize_elimAtom p (.var 0) Y.shift (Fin.cons x v)]
          simp only [DescFormula.realize_atom, evalTerm_var, Fin.cons_zero, evalTerm_shift]
          cases evalTerm Y v <;> rfl
        have hφ : ∀ x : M,
            (elimFormula φ).Realize (Fin.cons x v) ↔ φ.Realize (Fin.cons x v) :=
          fun x ↦ realize_elimFormula φ (Fin.cons x v)
        simp_rw [hsub, hφ]
        simp only [DescFormula.realize_atom]
        by_cases hu : ∃! x : M, φ.Realize (Fin.cons x v)
        · rcases hu with ⟨x₀, hx₀, huniq⟩
          rw [evalTerm_iota_eq_some hx₀ huniq]
          have hu' : ∃! x : M, φ.Realize (Fin.cons x v) := ⟨x₀, hx₀, huniq⟩
          simp only [hu', and_true]
          cases evalTerm Y v with
          | none => simp
          | some y =>
              constructor
              · rintro ⟨x, hxy, hx⟩
                rwa [← huniq x hx]
              · intro h
                exact ⟨x₀, h, hx₀⟩
        · rw [evalTerm_iota_eq_none hu]
          simp [hu]
    | .var a, .iota ψ =>
        classical
        rw [elimAtom]
        simp only [Formula.realize_inf, realize_exF, realize_exUniqueF]
        have hsub : ∀ y : M,
            (elimAtom p (.var a.succ) (.var 0)).Realize (Fin.cons y v) ↔
            evalDescPred p (v a) y := fun y ↦ by
          rw [realize_elimAtom p (.var a.succ) (.var 0) (Fin.cons y v)]
          simp
        have hψ : ∀ y : M,
            (elimFormula ψ).Realize (Fin.cons y v) ↔ ψ.Realize (Fin.cons y v) :=
          fun y ↦ realize_elimFormula ψ (Fin.cons y v)
        simp_rw [hsub, hψ]
        simp only [DescFormula.realize_atom, evalTerm_var]
        by_cases hu : ∃! y : M, ψ.Realize (Fin.cons y v)
        · rcases hu with ⟨y₀, hy₀, huniq⟩
          rw [evalTerm_iota_eq_some hy₀ huniq]
          have hu' : ∃! y : M, ψ.Realize (Fin.cons y v) := ⟨y₀, hy₀, huniq⟩
          simp only [hu', and_true]
          constructor
          · rintro ⟨y, hxy, hy⟩
            rwa [← huniq y hy]
          · intro h
            exact ⟨y₀, h, hy₀⟩
        · rw [evalTerm_iota_eq_none hu]
          simp [hu]
  termination_by X.size + Y.size + 1
  decreasing_by
    all_goals simp only [DescTerm.size, DescTerm.shift, DescTerm.size_map]; omega

  /-- **Definite-Description Elimination Soundness (Section 2.1, L659–672)**:
  For every formula `φ` with definite descriptions, eliminating definite descriptions yields a
  first-order formula in `binRelLang R` semantically equivalent to `φ` under `⊥`-semantics. -/
  theorem realize_elimFormula {R : Type} {M : Type*} [(binRelLang R).Structure M]
      {n : ℕ} (φ : DescFormula R n) (v : Fin n → M) :
      (elimFormula φ).Realize v ↔ φ.Realize v := by
    match φ with
    | .atom p X Y =>
        rw [elimFormula]
        exact realize_elimAtom p X Y v
    | .imp φ ψ =>
        rw [elimFormula]
        simp only [Formula.realize_imp, DescFormula.realize_imp]
        rw [realize_elimFormula φ v, realize_elimFormula ψ v]
    | .not φ =>
        rw [elimFormula]
        simp only [Formula.realize_not, DescFormula.realize_not]
        rw [realize_elimFormula φ v]
    | .all φ =>
        rw [elimFormula]
        simp only [realize_allF, DescFormula.realize_all]
        refine forall_congr' fun x ↦ realize_elimFormula φ (Fin.cons x v)
  termination_by φ.size
  decreasing_by
    all_goals simp only [DescFormula.size]; omega
end

/-- Sentence-level corollary of `realize_elimFormula`. -/
@[simp]
theorem models_elimSentence {R : Type} {M : Type*} [(binRelLang R).Structure M]
    (φ : DescFormula R 0) :
    M ⊨ elimSentence φ ↔ φ.Models M := by
  rw [elimSentence, realize_sentenceOfFin0, realize_elimFormula, DescFormula.Models]

/-! ### Logical Abbreviations on `DescFormula` (Section 2.1) -/

namespace DescFormula

variable {R : Type} {n : ℕ}

/-- Conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
def and (φ ψ : DescFormula R n) : DescFormula R n :=
  (φ.imp ψ.not).not

/-- Disjunction `φ ∨ ψ := ¬φ → ψ`. -/
def or (φ ψ : DescFormula R n) : DescFormula R n :=
  φ.not.imp ψ

/-- Biimplication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : DescFormula R n) : DescFormula R n :=
  and (φ.imp ψ) (ψ.imp φ)

/-- Existential quantification `∃ x : φ := ¬∀ x : ¬φ`. -/
@[expose] def ex (φ : DescFormula R (n + 1)) : DescFormula R n :=
  φ.not.all.not

theorem ex_eq_not_all_not (φ : DescFormula R (n + 1)) : ex φ = φ.not.all.not :=
  rfl

/-- Unique existence `∃! x : φ := ∃ x : φ(x) ∧ ∀ y : φ(y) → y = x`. -/
def exUnique (φ : DescFormula R (n + 1)) : DescFormula R n :=
  ex (and φ (all ((φ.map (liftVar Fin.succ)).imp (.atom .eq (.var 0) (.var 1)))))

/-- Equality `X = Y`. -/
def eq (X Y : DescTerm R n) : DescFormula R n :=
  .atom .eq X Y

/-- Disequality `X ≠ Y`. -/
def neq (X Y : DescTerm R n) : DescFormula R n :=
  (eq X Y).not

/-- Membership `X ∈ Y` in `ZF` (`R = Unit`). -/
def zfMem (X Y : DescTerm Unit n) : DescFormula Unit n :=
  .atom (.rel ()) X Y

/-- Non-membership `X ∉ Y` in `ZF`. -/
def zfNotMem (X Y : DescTerm Unit n) : DescFormula Unit n :=
  (zfMem X Y).not

/-- Membership `X ∈ Y` in `ZFP` (`R = ZfpRel`). -/
def zfpMem (X Y : DescTerm ZfpRel n) : DescFormula ZfpRel n :=
  .atom (.rel .mem) X Y

/-- Non-membership `X ∉ Y` in `ZFP`. -/
def zfpNotMem (X Y : DescTerm ZfpRel n) : DescFormula ZfpRel n :=
  (zfpMem X Y).not

/-- First projection `X π₁ Y` in `ZFP`. -/
@[expose] def zfpProj1 (X Y : DescTerm ZfpRel n) : DescFormula ZfpRel n :=
  .atom (.rel .proj1) X Y

theorem zfpProj1_eq_atom (X Y : DescTerm ZfpRel n) : zfpProj1 X Y = .atom (.rel .proj1) X Y :=
  rfl

/-- Second projection `X π₂ Y` in `ZFP`. -/
def zfpProj2 (X Y : DescTerm ZfpRel n) : DescFormula ZfpRel n :=
  .atom (.rel .proj2) X Y

@[simp]
theorem realize_and {M : Type*} [(binRelLang R).Structure M] (φ ψ : DescFormula R n)
    (v : Fin n → M) : (and φ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := by
  simp [and]

@[simp]
theorem realize_or {M : Type*} [(binRelLang R).Structure M] (φ ψ : DescFormula R n)
    (v : Fin n → M) : (or φ ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v := by
  simp [or, imp_iff_not_or]

@[simp]
theorem realize_iff {M : Type*} [(binRelLang R).Structure M] (φ ψ : DescFormula R n)
    (v : Fin n → M) : (iff φ ψ).Realize v ↔ (φ.Realize v ↔ ψ.Realize v) := by
  simp [iff, iff_iff_implies_and_implies]

@[simp]
theorem realize_ex {M : Type*} [(binRelLang R).Structure M] (φ : DescFormula R (n + 1))
    (v : Fin n → M) : (ex φ).Realize v ↔ ∃ x : M, φ.Realize (Fin.cons x v) := by
  simp [ex]

@[simp]
theorem realize_exUnique {M : Type*} [(binRelLang R).Structure M]
    (φ : DescFormula R (n + 1)) (v : Fin n → M) :
    (exUnique φ).Realize v ↔ ∃! x : M, φ.Realize (Fin.cons x v) := by
  simp only [exUnique, realize_ex, realize_and, realize_all, realize_imp, realize_atom,
    evalTerm_var, Fin.cons_zero, Fin.cons_one, evalDescPred, ExistsUnique]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [φ.realize_map, finCons_comp_liftVar]
  rfl

@[simp]
theorem realize_eq {M : Type*} [(binRelLang R).Structure M] (X Y : DescTerm R n) (v : Fin n → M) :
    (eq X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => x = y
      | _, _ => False := by
  simp [eq]

theorem realize_eq_var {M : Type*} [(binRelLang R).Structure M] (a b : Fin n) (v : Fin n → M) :
    (eq (R := R) (.var a) (.var b)).Realize v ↔ v a = v b := by
  simp [eq]

@[simp]
theorem realize_zfMem {M : Type*} [L_ZF.Structure M] (X Y : DescTerm Unit n) (v : Fin n → M) :
    (zfMem X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => Papers.arxiv_2005_13954.zfMem x y
      | _, _ => False := by
  simp [zfMem, Papers.arxiv_2005_13954.zfMem]

theorem realize_zfMem_var {M : Type*} [L_ZF.Structure M] (a b : Fin n) (v : Fin n → M) :
    (zfMem (.var a) (.var b)).Realize v ↔ Papers.arxiv_2005_13954.zfMem (v a) (v b) := by
  simp

@[simp]
theorem realize_zfNotMem_var {M : Type*} [L_ZF.Structure M] (a b : Fin n) (v : Fin n → M) :
    (zfNotMem (.var a) (.var b)).Realize v ↔ ¬ Papers.arxiv_2005_13954.zfMem (v a) (v b) := by
  simp [zfNotMem]

@[simp]
theorem realize_zfpMem {M : Type*} [L_ZFP.Structure M] (X Y : DescTerm ZfpRel n)
    (v : Fin n → M) :
    (zfpMem X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => Papers.arxiv_2005_13954.zfpMem x y
      | _, _ => False := by
  simp [zfpMem, Papers.arxiv_2005_13954.zfpMem]

theorem realize_zfpMem_var {M : Type*} [L_ZFP.Structure M] (a b : Fin n) (v : Fin n → M) :
    (zfpMem (.var a) (.var b)).Realize v ↔ Papers.arxiv_2005_13954.zfpMem (v a) (v b) := by
  simp

@[simp]
theorem realize_zfpNotMem_var {M : Type*} [L_ZFP.Structure M] (a b : Fin n) (v : Fin n → M) :
    (zfpNotMem (.var a) (.var b)).Realize v ↔ ¬ Papers.arxiv_2005_13954.zfpMem (v a) (v b) := by
  simp [zfpNotMem]

@[simp]
theorem realize_zfpProj1 {M : Type*} [L_ZFP.Structure M] (X Y : DescTerm ZfpRel n)
    (v : Fin n → M) :
    (zfpProj1 X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => Papers.arxiv_2005_13954.zfpProj1 x y
      | _, _ => False := by
  simp [zfpProj1, Papers.arxiv_2005_13954.zfpProj1]

theorem realize_zfpProj1_var {M : Type*} [L_ZFP.Structure M] (a b : Fin n) (v : Fin n → M) :
    (zfpProj1 (.var a) (.var b)).Realize v ↔
      Papers.arxiv_2005_13954.zfpProj1 (v a) (v b) := by
  simp

@[simp]
theorem realize_zfpProj2 {M : Type*} [L_ZFP.Structure M] (X Y : DescTerm ZfpRel n)
    (v : Fin n → M) :
    (zfpProj2 X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => Papers.arxiv_2005_13954.zfpProj2 x y
      | _, _ => False := by
  simp [zfpProj2, Papers.arxiv_2005_13954.zfpProj2]

theorem realize_zfpProj2_var {M : Type*} [L_ZFP.Structure M] (a b : Fin n) (v : Fin n → M) :
    (zfpProj2 (.var a) (.var b)).Realize v ↔
      Papers.arxiv_2005_13954.zfpProj2 (v a) (v b) := by
  simp

end DescFormula

/-! ### Abbreviations for ZF (Sections 2.2 and 2.3) -/

/-- Bounded universal quantification `∀ b ∈ X : φ` in ZF (`DescFormula`). -/
def zfAllMem {n : ℕ} (X : DescTerm Unit n) (φ : DescFormula Unit (n + 1)) : DescFormula Unit n :=
  .all ((DescFormula.zfMem (.var 0) X.shift).imp φ)

/-- Bounded existential quantification `∃ b ∈ X : φ` in ZF (`DescFormula`). -/
def zfExMem {n : ℕ} (X : DescTerm Unit n) (φ : DescFormula Unit (n + 1)) : DescFormula Unit n :=
  DescFormula.ex (DescFormula.and (DescFormula.zfMem (.var 0) X.shift) φ)

/-- Subset abbreviation `X ⊆ Y := ∀ c ∈ X : c ∈ Y` in ZF. -/
def zfSubsetDesc {n : ℕ} (X Y : DescTerm Unit n) : DescFormula Unit n :=
  zfAllMem X (DescFormula.zfMem (.var 0) Y.shift)

/-- Empty set term `∅ := ι x : ∀ a : a ∉ x` in ZF. -/
def zfEmptyTerm {n : ℕ} : DescTerm Unit n :=
  .iota (.all (DescFormula.zfNotMem (.var 0) (.var 1)))

/-- Prefix union term `⋃ X := ι y : ∀ a : a ∈ y ↔ ∃ z ∈ X : a ∈ z` in ZF. -/
def zfSUnionTerm {n : ℕ} (X : DescTerm Unit n) : DescTerm Unit n :=
  .iota (.all (DescFormula.iff
    (DescFormula.zfMem (.var 0) (.var 1))
    (zfExMem X.shift.shift (DescFormula.zfMem (.var 1) (.var 0)))))

/-- Unordered pair term `{A, B} := ι x : ∀ c : c ∈ x ↔ (c = A ∨ c = B)` in ZF. -/
def zfUPairTerm {n : ℕ} (A B : DescTerm Unit n) : DescTerm Unit n :=
  .iota (.all (DescFormula.iff
    (DescFormula.zfMem (.var 0) (.var 1))
    (DescFormula.or
      (DescFormula.eq (.var 0) A.shift.shift)
      (DescFormula.eq (.var 0) B.shift.shift))))

/-- Binary union term `X ∪ Y := ⋃ {X, Y}` in ZF. -/
def zfUnionTerm {n : ℕ} (X Y : DescTerm Unit n) : DescTerm Unit n :=
  zfSUnionTerm (zfUPairTerm X Y)

/-- Power set term `P(X) := ι y : ∀ z : z ∈ y ↔ z ⊆ X` in ZF. -/
def zfPowersetTerm {n : ℕ} (X : DescTerm Unit n) : DescTerm Unit n :=
  .iota (.all (DescFormula.iff
    (DescFormula.zfMem (.var 0) (.var 1))
    (zfSubsetDesc (.var 0) X.shift.shift)))

/-- Singleton term `{A} := {A, A}` in ZF. -/
def zfSingletonTerm {n : ℕ} (A : DescTerm Unit n) : DescTerm Unit n :=
  zfUPairTerm A A

/-- Set comprehension term `{b ∈ X | φ} := ι y : ∀ b : b ∈ y ↔ (b ∈ X ∧ φ)` in ZF. -/
def zfSepTerm {n : ℕ} (X : DescTerm Unit n) (φ : DescFormula Unit (n + 1)) : DescTerm Unit n :=
  .iota (.all (DescFormula.iff
    (DescFormula.zfMem (.var 0) (.var 1))
    (DescFormula.and
      (DescFormula.zfMem (.var 0) X.shift.shift)
      (φ.map (liftVar Fin.succ)))))

/-- Successor term `X⁺ := X ∪ {X}` in ZF. -/
def zfSuccTerm {n : ℕ} (X : DescTerm Unit n) : DescTerm Unit n :=
  zfUnionTerm X (zfSingletonTerm X)

/-- Kuratowski ordered pair term `⟨A, B⟩ := {{A}, {A, B}}` in ZF (Section 2.3). -/
def zfKPairTerm {n : ℕ} (A B : DescTerm Unit n) : DescTerm Unit n :=
  zfUPairTerm (zfSingletonTerm A) (zfUPairTerm A B)

/-- Kuratowski first-projection abbreviation `A π₁ Q := ∀ x ∈ Q : A ∈ x` in ZF (Section 2.3). -/
def zfKProj1Desc {n : ℕ} (A Q : DescTerm Unit n) : DescFormula Unit n :=
  zfAllMem Q (DescFormula.zfMem A.shift (.var 0))

/-- Kuratowski second-projection abbreviation `B π₂ Q := ∃! x ∈ Q : B ∈ x` in ZF (Section 2.3). -/
def zfKProj2Desc {n : ℕ} (B Q : DescTerm Unit n) : DescFormula Unit n :=
  DescFormula.exUnique (DescFormula.and
    (DescFormula.zfMem (.var 0) Q.shift)
    (DescFormula.zfMem B.shift (.var 0)))

/-! ### Abbreviations for ZFP (Section 3.1) -/

/-- `Pair(Q) := ∃ b : b π₁ Q` in ZFP (`DescFormula`). -/
@[expose] def zfpPairPredDesc {n : ℕ} (Q : DescTerm ZfpRel n) : DescFormula ZfpRel n :=
  DescFormula.ex (DescFormula.zfpProj1 (.var 0) Q.shift)

/-- `Set(X) := ¬Pair(X)` in ZFP (`DescFormula`). -/
@[expose] def zfpSetPredDesc {n : ℕ} (X : DescTerm ZfpRel n) : DescFormula ZfpRel n :=
  (zfpPairPredDesc X).not

theorem zfpSetPredDesc_eq_not {n : ℕ} (X : DescTerm ZfpRel n) :
    zfpSetPredDesc X = (zfpPairPredDesc X).not :=
  rfl

theorem zfpPairPredDesc_var {n : ℕ} (i : Fin n) :
    zfpPairPredDesc (.var i) = DescFormula.ex (DescFormula.zfpProj1 (.var 0) (.var i.succ)) := by
  simp [zfpPairPredDesc, DescTerm.shift, DescTerm.map]

/-- Bounded universal quantification over sets `∀_Set x : φ`. -/
def zfpAllSetDesc {n : ℕ} (φ : DescFormula ZfpRel (n + 1)) : DescFormula ZfpRel n :=
  .all ((zfpSetPredDesc (.var 0)).imp φ)

/-- Bounded universal quantification over pairs `∀_Pair p : φ`. -/
def zfpAllPairDesc {n : ℕ} (φ : DescFormula ZfpRel (n + 1)) : DescFormula ZfpRel n :=
  .all ((zfpPairPredDesc (.var 0)).imp φ)

/-- Bounded existential quantification over sets `∃_Set x : φ`. -/
def zfpExSetDesc {n : ℕ} (φ : DescFormula ZfpRel (n + 1)) : DescFormula ZfpRel n :=
  DescFormula.ex (DescFormula.and (zfpSetPredDesc (.var 0)) φ)

/-- Bounded existential quantification over pairs `∃_Pair p : φ`. -/
def zfpExPairDesc {n : ℕ} (φ : DescFormula ZfpRel (n + 1)) : DescFormula ZfpRel n :=
  DescFormula.ex (DescFormula.and (zfpPairPredDesc (.var 0)) φ)

/-- Definite description over sets `ι_Set x : φ`. -/
def zfpIotaSetTerm {n : ℕ} (φ : DescFormula ZfpRel (n + 1)) : DescTerm ZfpRel n :=
  .iota (DescFormula.and (zfpSetPredDesc (.var 0)) φ)

/-- Definite description over pairs `ι_Pair p : φ`. -/
def zfpIotaPairTerm {n : ℕ} (φ : DescFormula ZfpRel (n + 1)) : DescTerm ZfpRel n :=
  .iota (DescFormula.and (zfpPairPredDesc (.var 0)) φ)

/-- Primitive ordered pair term `(A, B) := ι q : A π₁ q ∧ B π₂ q` in ZFP. -/
def zfpPairTerm {n : ℕ} (A B : DescTerm ZfpRel n) : DescTerm ZfpRel n :=
  .iota (DescFormula.and
    (DescFormula.zfpProj1 A.shift (.var 0))
    (DescFormula.zfpProj2 B.shift (.var 0)))

/-- ZFP subset abbreviation `X ⊆ Y := Set(X) ∧ Set(Y) ∧ ∀ c ∈ X : c ∈ Y`. -/
def zfpSubsetDesc {n : ℕ} (X Y : DescTerm ZfpRel n) : DescFormula ZfpRel n :=
  DescFormula.and (zfpSetPredDesc X)
    (DescFormula.and (zfpSetPredDesc Y)
      (.all ((DescFormula.zfpMem (.var 0) X.shift).imp
        (DescFormula.zfpMem (.var 0) Y.shift))))

/-- ZFP empty set term `∅ := ι_Set x : ∀ a : a ∉ x`. -/
def zfpEmptyTerm {n : ℕ} : DescTerm ZfpRel n :=
  zfpIotaSetTerm (.all (DescFormula.zfpNotMem (.var 0) (.var 1)))

/-- ZFP Cartesian product term as literally displayed at L938–940 (using unrestricted `ι x`). -/
def zfpCartProdRawTerm {n : ℕ} (A B : DescTerm ZfpRel n) : DescTerm ZfpRel n :=
  .iota (.all (DescFormula.iff
    (DescFormula.zfpMem (.var 0) (.var 1))
    (DescFormula.ex (DescFormula.and
      (DescFormula.zfpMem (.var 0) A.shift.shift.shift)
      (DescFormula.ex (DescFormula.and
        (DescFormula.zfpMem (.var 0) B.shift.shift.shift.shift)
        (DescFormula.eq (.var 2) (zfpPairTerm (.var 1) (.var 0)))))))))

/-- ZFP Cartesian product term restricted to sets `ι_Set x`, ensuring uniqueness even when
`A` or `B` is empty. -/
def zfpCartProdSetTerm {n : ℕ} (A B : DescTerm ZfpRel n) : DescTerm ZfpRel n :=
  zfpIotaSetTerm (.all (DescFormula.iff
    (DescFormula.zfpMem (.var 0) (.var 1))
    (DescFormula.ex (DescFormula.and
      (DescFormula.zfpMem (.var 0) A.shift.shift.shift)
      (DescFormula.ex (DescFormula.and
        (DescFormula.zfpMem (.var 0) B.shift.shift.shift.shift)
        (DescFormula.eq (.var 2) (zfpPairTerm (.var 1) (.var 0)))))))))

/-! ### Semantic Realization Lemmas for ZF and ZFP Abbreviations -/

@[simp]
theorem realize_zfAllMem_var {M : Type*} [L_ZF.Structure M] {n : ℕ} (i : Fin n)
    (φ : DescFormula Unit (n + 1)) (v : Fin n → M) :
    (zfAllMem (.var i) φ).Realize v ↔ ∀ x : M, zfMem x (v i) → φ.Realize (Fin.cons x v) := by
  simp [zfAllMem]

@[simp]
theorem realize_zfExMem_var {M : Type*} [L_ZF.Structure M] {n : ℕ} (i : Fin n)
    (φ : DescFormula Unit (n + 1)) (v : Fin n → M) :
    (zfExMem (.var i) φ).Realize v ↔ ∃ x : M, zfMem x (v i) ∧ φ.Realize (Fin.cons x v) := by
  simp [zfExMem]

@[simp]
theorem realize_zfSubsetDesc_var {M : Type*} [L_ZF.Structure M] {n : ℕ} (i j : Fin n)
    (v : Fin n → M) :
    (zfSubsetDesc (.var i) (.var j)).Realize v ↔ ∀ c : M, zfMem c (v i) → zfMem c (v j) := by
  simp [zfSubsetDesc]

theorem evalTerm_zfEmptyTerm_eq_some {M : Type*} [L_ZF.Structure M] {n : ℕ} (v : Fin n → M)
    {e : M} (he : ∀ a : M, ¬ zfMem a e) (huniq : ∀ y : M, (∀ a : M, ¬ zfMem a y) → y = e) :
    evalTerm (zfEmptyTerm (n := n)) v = some e := by
  refine evalTerm_iota_eq_some ?_ ?_
  · simpa using he
  · intro y hy; exact huniq y (by simpa using hy)

@[simp]
theorem realize_zfpPairPredDesc_var {M : Type*} [L_ZFP.Structure M] {n : ℕ} (i : Fin n)
    (v : Fin n → M) :
    (zfpPairPredDesc (.var i)).Realize v ↔ ∃ b : M, zfpProj1 b (v i) := by
  simp [zfpPairPredDesc]

@[simp]
theorem realize_zfpSetPredDesc_var {M : Type*} [L_ZFP.Structure M] {n : ℕ} (i : Fin n)
    (v : Fin n → M) :
    (zfpSetPredDesc (.var i)).Realize v ↔ ¬ ∃ b : M, zfpProj1 b (v i) := by
  simp [zfpSetPredDesc]

@[simp]
theorem realize_zfpAllSetDesc {M : Type*} [L_ZFP.Structure M] {n : ℕ}
    (φ : DescFormula ZfpRel (n + 1)) (v : Fin n → M) :
    (zfpAllSetDesc φ).Realize v ↔
      ∀ x : M, (¬ ∃ b : M, zfpProj1 b x) → φ.Realize (Fin.cons x v) := by
  simp [zfpAllSetDesc]

@[simp]
theorem realize_zfpAllPairDesc {M : Type*} [L_ZFP.Structure M] {n : ℕ}
    (φ : DescFormula ZfpRel (n + 1)) (v : Fin n → M) :
    (zfpAllPairDesc φ).Realize v ↔
      ∀ p : M, (∃ b : M, zfpProj1 b p) → φ.Realize (Fin.cons p v) := by
  simp [zfpAllPairDesc]

@[simp]
theorem realize_zfpExSetDesc {M : Type*} [L_ZFP.Structure M] {n : ℕ}
    (φ : DescFormula ZfpRel (n + 1)) (v : Fin n → M) :
    (zfpExSetDesc φ).Realize v ↔
      ∃ x : M, (¬ ∃ b : M, zfpProj1 b x) ∧ φ.Realize (Fin.cons x v) := by
  simp [zfpExSetDesc]

@[simp]
theorem realize_zfpExPairDesc {M : Type*} [L_ZFP.Structure M] {n : ℕ}
    (φ : DescFormula ZfpRel (n + 1)) (v : Fin n → M) :
    (zfpExPairDesc φ).Realize v ↔
      ∃ p : M, (∃ b : M, zfpProj1 b p) ∧ φ.Realize (Fin.cons p v) := by
  simp [zfpExPairDesc]

@[simp]
theorem realize_zfpSubsetDesc_var {M : Type*} [L_ZFP.Structure M] {n : ℕ} (i j : Fin n)
    (v : Fin n → M) :
    (zfpSubsetDesc (.var i) (.var j)).Realize v ↔
      (¬ ∃ b : M, zfpProj1 b (v i)) ∧ (¬ ∃ b : M, zfpProj1 b (v j)) ∧
      ∀ c : M, zfpMem c (v i) → zfpMem c (v j) := by
  simp [zfpSubsetDesc]

theorem evalTerm_zfpEmptyTerm_eq_some {M : Type*} [L_ZFP.Structure M] {n : ℕ} (v : Fin n → M)
    {e : M} (hset : ¬ ∃ b : M, zfpProj1 b e) (he : ∀ a : M, ¬ zfpMem a e)
    (huniq : ∀ y : M, (¬ ∃ b : M, zfpProj1 b y) → (∀ a : M, ¬ zfpMem a y) → y = e) :
    evalTerm (zfpEmptyTerm (n := n)) v = some e := by
  refine evalTerm_iota_eq_some ?_ ?_
  · simp [hset, he]
  · intro y hy
    simp only [DescFormula.realize_and, realize_zfpSetPredDesc_var, DescFormula.realize_all,
      DescFormula.realize_zfpNotMem_var, Fin.cons_zero, Fin.cons_one] at hy
    exact huniq y hy.1 hy.2

theorem evalTerm_zfpPairTerm_eq_some {M : Type*} [L_ZFP.Structure M] {n : ℕ}
    {A B : DescTerm ZfpRel n} {v : Fin n → M} {a b p : M}
    (hA : evalTerm A v = some a) (hB : evalTerm B v = some b)
    (hp1 : zfpProj1 a p) (hp2 : zfpProj2 b p)
    (huniq : ∀ q : M, zfpProj1 a q → zfpProj2 b q → q = p) :
    evalTerm (zfpPairTerm A B) v = some p := by
  refine evalTerm_iota_eq_some ?_ ?_
  · simp [hA, hB, hp1, hp2]
  · intro q hq
    simp only [DescFormula.realize_and, DescFormula.realize_zfpProj1, DescFormula.realize_zfpProj2,
      evalTerm_shift, evalTerm_var, Fin.cons_zero, hA, hB] at hq
    exact huniq q hq.1 hq.2

private theorem finCons_two_syntax {n : ℕ} {α : Type*} (a b c : α) (v : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c v)) : Fin (n + 3) → α) 2 = c :=
  rfl

private theorem realize_zfpMem_var_left {M : Type*} [L_ZFP.Structure M] {n : ℕ} (a : Fin n)
    (Y : DescTerm ZfpRel n) (v : Fin n → M) :
    (DescFormula.zfpMem (.var a) Y).Realize v ↔
      match evalTerm Y v with | some y => zfpMem (v a) y | none => False := by
  simp only [DescFormula.realize_zfpMem, evalTerm_var]
  cases evalTerm Y v <;> rfl

private theorem realize_eq_var_left {R : Type} {M : Type*} [(binRelLang R).Structure M] {n : ℕ}
    (a : Fin n) (Y : DescTerm R n) (v : Fin n → M) :
    (DescFormula.eq (.var a) Y).Realize v ↔
      match evalTerm Y v with | some y => v a = y | none => False := by
  simp only [DescFormula.realize_eq, evalTerm_var]
  cases evalTerm Y v <;> rfl

theorem evalTerm_zfpCartProdRawTerm_eq_none {M : Type*} [L_ZFP.Structure M] {n : ℕ}
    {A B : DescTerm ZfpRel n} {v : Fin n → M} {x₁ x₂ : M} (hne : x₁ ≠ x₂)
    (hx₁ : ∀ p : M, zfpMem p x₁ ↔
      ∃ c : M, (match evalTerm A v with | some a => zfpMem c a | none => False) ∧
        ∃ d : M, (match evalTerm B v with | some b => zfpMem d b | none => False) ∧
          (match evalTerm (zfpPairTerm (.var 1) (.var 0))
              (Fin.cons d (Fin.cons c (Fin.cons p (Fin.cons x₁ v)))) with
           | some q => p = q
           | none => False))
    (hx₂ : ∀ p : M, zfpMem p x₂ ↔
      ∃ c : M, (match evalTerm A v with | some a => zfpMem c a | none => False) ∧
        ∃ d : M, (match evalTerm B v with | some b => zfpMem d b | none => False) ∧
          (match evalTerm (zfpPairTerm (.var 1) (.var 0))
              (Fin.cons d (Fin.cons c (Fin.cons p (Fin.cons x₂ v)))) with
           | some q => p = q
           | none => False)) :
    evalTerm (zfpCartProdRawTerm A B) v = none := by
  refine evalTerm_iota_eq_none ?_
  rintro ⟨z, _, huniq⟩
  have h1 : (DescFormula.all (DescFormula.iff
      (DescFormula.zfpMem (.var 0) (.var 1))
      (DescFormula.ex (DescFormula.and
        (DescFormula.zfpMem (.var 0) A.shift.shift.shift)
        (DescFormula.ex (DescFormula.and
          (DescFormula.zfpMem (.var 0) B.shift.shift.shift.shift)
          (DescFormula.eq (.var 2) (zfpPairTerm (.var 1) (.var 0))))))))).Realize
      (Fin.cons x₁ v) := by
    simp only [DescFormula.realize_all, DescFormula.realize_iff,
      DescFormula.realize_ex, DescFormula.realize_and,
      realize_zfpMem_var_left, realize_eq_var_left, evalTerm_var, evalTerm_shift, Fin.cons_zero,
      Fin.cons_one, finCons_two_syntax]
    exact hx₁
  have h2 : (DescFormula.all (DescFormula.iff
      (DescFormula.zfpMem (.var 0) (.var 1))
      (DescFormula.ex (DescFormula.and
        (DescFormula.zfpMem (.var 0) A.shift.shift.shift)
        (DescFormula.ex (DescFormula.and
          (DescFormula.zfpMem (.var 0) B.shift.shift.shift.shift)
          (DescFormula.eq (.var 2) (zfpPairTerm (.var 1) (.var 0))))))))).Realize
      (Fin.cons x₂ v) := by
    simp only [DescFormula.realize_all, DescFormula.realize_iff,
      DescFormula.realize_ex, DescFormula.realize_and,
      realize_zfpMem_var_left, realize_eq_var_left, evalTerm_var, evalTerm_shift, Fin.cons_zero,
      Fin.cons_one, finCons_two_syntax]
    exact hx₂
  exact hne ((huniq x₁ h1).trans (huniq x₂ h2).symm)

theorem evalTerm_zfpCartProdSetTerm_eq_some {M : Type*} [L_ZFP.Structure M] {n : ℕ}
    {A B : DescTerm ZfpRel n} {v : Fin n → M} {z : M}
    (hzset : ¬ ∃ b : M, zfpProj1 b z)
    (hz : ∀ p : M, zfpMem p z ↔
      ∃ c : M, (match evalTerm A v with | some a => zfpMem c a | none => False) ∧
        ∃ d : M, (match evalTerm B v with | some b => zfpMem d b | none => False) ∧
          (match evalTerm (zfpPairTerm (.var 1) (.var 0))
              (Fin.cons d (Fin.cons c (Fin.cons p (Fin.cons z v)))) with
           | some q => p = q
           | none => False))
    (huniq : ∀ y : M, (¬ ∃ b : M, zfpProj1 b y) →
      (∀ p : M, zfpMem p y ↔
        ∃ c : M, (match evalTerm A v with | some a => zfpMem c a | none => False) ∧
          ∃ d : M, (match evalTerm B v with | some b => zfpMem d b | none => False) ∧
            (match evalTerm (zfpPairTerm (.var 1) (.var 0))
                (Fin.cons d (Fin.cons c (Fin.cons p (Fin.cons y v)))) with
             | some q => p = q
             | none => False)) → y = z) :
    evalTerm (zfpCartProdSetTerm A B) v = some z := by
  refine evalTerm_iota_eq_some ?_ ?_
  · simp only [DescFormula.realize_and, realize_zfpSetPredDesc_var, DescFormula.realize_all,
      DescFormula.realize_iff, DescFormula.realize_ex,
      realize_zfpMem_var_left, realize_eq_var_left, evalTerm_var, evalTerm_shift, Fin.cons_zero,
      Fin.cons_one, finCons_two_syntax]
    exact ⟨hzset, hz⟩
  · intro y hy
    simp only [DescFormula.realize_and, realize_zfpSetPredDesc_var, DescFormula.realize_all,
      DescFormula.realize_iff, DescFormula.realize_ex,
      realize_zfpMem_var_left, realize_eq_var_left, evalTerm_var, evalTerm_shift, Fin.cons_zero,
      Fin.cons_one, finCons_two_syntax] at hy
    exact huniq y hy.1 hy.2

end Papers.arxiv_2005_13954

end
