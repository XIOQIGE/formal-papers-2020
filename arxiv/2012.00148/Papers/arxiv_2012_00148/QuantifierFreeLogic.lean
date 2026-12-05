module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Tatyana Ivanova, "Contact join-semilattices", arXiv:2012.00148,
   https://arxiv.org/abs/2012.00148, DOI: https://doi.org/10.1007/s11225-022-09994-1. Original
   paper copyright (c) 2020 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement implied. See README.md. -/
public import PaperLib.Logic.ProofTheory.HilbertCompleteness
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2012_00148.DcjsRepresentation
import Mathlib.Data.Fintype.Powerset
/-!
# Quantifier-Free Logic for Contact Join-Semilattices: Completeness and Decidability
This module develops Section 7 of Ivanova (2022):
1. The quantifier-free language $\mathcal{L}$ (`ContactTerm α`, `ContactAtom α`,
   `ContactFormula α`) with constants `0` and `1`, binary join `+`, and predicate symbols
   `≤` and `C`, together with satisfaction `ContactFormula.Satisfies` and syntactic variable
   support `ContactFormula.varSet` / `ContactFormula.varCount`.
2. The Hilbert-style quantifier-free logic $L$ (`IsCjsAxiom`, `CjsAxioms`, `LProves`) axiomatized
   by all substitution instances of the CJS axioms `(1)–(10)`, `(14) A^1_{m,i}`, and `(15) A_{n,i}`
   with modus ponens and classical propositional tautologies.
3. Soundness into arbitrary CJS, DCJS, and topological contact algebras, plus the quotient CJS
   model `ContactFormula.TermQuotient` proving completeness against finite CJS subalgebras of size
   at most $2^n + 1$ (`ContactFormula.completeness_tfae`: six-way `List.TFAE` equivalence of
   Theorem 7.1).
4. Computable finite-model decision procedure `ContactFormula.decideLProves` over finite
   union-closed set families (via Lemma 4.2 and Theorem 5.6), yielding
   `ContactFormula.decidableLProves : DecidablePred LProves` (Corollary 7.2), together with
   positive and negative provability witnesses.
## Main declarations
- `ContactTerm`, `ContactAtom`, `ContactFormula`, `ContactTerm.eval`, `ContactAtom.Holds`,
  `ContactFormula.Satisfies`, `ContactFormula.varSet`, `ContactFormula.varCount`
- `IsCjsAxiom`, `CjsAxioms`, `LProves`, `ContactFormula.lProves_iff_semanticEntails`
- `ContactFormula.TermQuotient`, `ContactFormula.TermQuotient.instIsContactJoinSemilattice`
- `ContactFormula.ValidIn`, `ContactFormula.ValidInTopological`, `ContactFormula.ValidInDCJS`,
  `ContactFormula.ValidInCJS`, `ContactFormula.ValidInBoundedCJS`,
  `ContactFormula.completeness_tfae`
- `ContactFormula.decideLProves`, `ContactFormula.decideLProves_eq_true_iff`,
  `ContactFormula.decidableLProves`, `ContactFormula.lProves_le_sup_witness`,
  `ContactFormula.not_lProves_contact_witness`, `ContactFormula.not_lProves_neg_one_le_zero`
## Source correspondence
From Ivanova (2022), *Contact join-semilattices* (`arXiv:2012.00148`), Section 7:
- Language $\mathcal{L}$ and logic $L$: `ContactTerm`, `ContactAtom`, `ContactFormula`,
  `CjsAxioms`, `LProves`.
- Theorem 7.1 (Completeness theorem): `ContactFormula.completeness_tfae`.
- Corollary 7.2 (Decidability of $L$): `ContactFormula.decideLProves_eq_true_iff`,
  `ContactFormula.decidableLProves`.
## Formalization Notes
None. When `φ` has `n = 0` variables, `{⊥, ⊤}` has size `≤ 2 = 2^0 + 1`; moreover, including the
one-element (`0 = 1`) model `PUnit` in CJS ensures completeness (`not_lProves_neg_one_le_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2012_00148

universe u v

/-! ### Quantifier-Free Language `L`, Term Evaluation, and Variable Support -/

/-- Terms of the quantifier-free contact language $\mathcal{L}$ over variable type `α`, built from
variables `var`, constants `zero` (`0`) and `one` (`1`), and binary join `sup` (`+`). -/
inductive ContactTerm (α : Type u) : Type u
  /-- Variable $p_a$. -/
  | var (a : α) : ContactTerm α
  /-- Constant zero $0$. -/
  | zero : ContactTerm α
  /-- Constant unit $1$. -/
  | one : ContactTerm α
  /-- Binary join $s + t$. -/
  | sup (s t : ContactTerm α) : ContactTerm α
  deriving DecidableEq

namespace ContactTerm

variable {α : Type u}

/-- Default inhabitant `ContactTerm.zero`. -/
instance instInhabited : Inhabited (ContactTerm α) := ⟨.zero⟩

/-- Evaluation of a `ContactTerm α` in a bounded join-semilattice `B` under `σ : α → B`. -/
def eval {B : Type v} [SemilatticeSup B] [BoundedOrder B] (σ : α → B) : ContactTerm α → B
  | var a => σ a
  | zero => ⊥
  | one => ⊤
  | sup s t => s.eval σ ⊔ t.eval σ

/-- Definitional expansion of `ContactTerm.eval`. -/
lemma eval_def {B : Type v} [SemilatticeSup B] [BoundedOrder B] (σ : α → B) (t : ContactTerm α) :
    t.eval σ = match t with
      | var a => σ a
      | zero => ⊥
      | one => ⊤
      | sup s u => s.eval σ ⊔ u.eval σ := by
  cases t <;> rfl

@[simp, grind =]
lemma eval_var {B : Type v} [SemilatticeSup B] [BoundedOrder B] (σ : α → B) (a : α) :
    (var a).eval σ = σ a := rfl

@[simp, grind =]
lemma eval_zero {B : Type v} [SemilatticeSup B] [BoundedOrder B] (σ : α → B) :
    (zero : ContactTerm α).eval σ = ⊥ := rfl

@[simp, grind =]
lemma eval_one {B : Type v} [SemilatticeSup B] [BoundedOrder B] (σ : α → B) :
    (one : ContactTerm α).eval σ = ⊤ := rfl

@[simp, grind =]
lemma eval_sup {B : Type v} [SemilatticeSup B] [BoundedOrder B] (σ : α → B)
    (s t : ContactTerm α) : (sup s t).eval σ = s.eval σ ⊔ t.eval σ := rfl

/-- Syntactic `(k + 1)`-fold join of terms `Fin (k + 1) → ContactTerm α`. -/
def finSup : ∀ {k : ℕ}, (Fin (k + 1) → ContactTerm α) → ContactTerm α
  | 0, f => f 0
  | _ + 1, f => .sup (finSup fun c ↦ f c.castSucc) (f (Fin.last _))

private lemma finset_univ_sup_succ {B : Type v} [SemilatticeSup B] [OrderBot B] (k : ℕ)
    (g : Fin (k + 2) → B) :
    Finset.univ.sup g = (Finset.univ.sup fun c : Fin (k + 1) ↦ g c.castSucc) ⊔ g (Fin.last _) := by
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (sup_le (Finset.sup_le fun c _ ↦ ?_) ?_)
  · cases i using Fin.lastCases with
    | last => exact le_sup_right
    | cast c =>
      exact le_sup_of_le_left
        (Finset.le_sup (f := fun c : Fin (k + 1) ↦ g c.castSucc) (Finset.mem_univ c))
  · exact Finset.le_sup (Finset.mem_univ c.castSucc)
  · exact Finset.le_sup (Finset.mem_univ (Fin.last _))

/-- Evaluation of `ContactTerm.finSup` equals `Finset.univ.sup`. -/
@[simp, grind =]
lemma eval_finSup {B : Type v} [SemilatticeSup B] [BoundedOrder B] (σ : α → B) :
    ∀ {k : ℕ} (f : Fin (k + 1) → ContactTerm α),
      (finSup f).eval σ = Finset.univ.sup fun c ↦ (f c).eval σ
  | 0, f => by
    refine le_antisymm (Finset.le_sup (f := fun c ↦ (f c).eval σ) (Finset.mem_univ (0 : Fin 1)))
      (Finset.sup_le fun c _ ↦ ?_)
    rw [Fin.eq_zero c]
    exact le_rfl
  | k + 1, f => by
    rw [finSup, eval_sup, eval_finSup σ (fun c ↦ f c.castSucc), finset_univ_sup_succ]

/-- Set of variables occurring in a `ContactTerm α`. -/
def varSet : ContactTerm α → Set α
  | var a => {a}
  | zero | one => ∅
  | sup s t => s.varSet ∪ t.varSet

@[simp, grind =] lemma varSet_var (a : α) : (var a).varSet = {a} := rfl
@[simp, grind =] lemma varSet_zero : (zero : ContactTerm α).varSet = ∅ := rfl
@[simp, grind =] lemma varSet_one : (one : ContactTerm α).varSet = ∅ := rfl
@[simp, grind =] lemma varSet_sup (s t : ContactTerm α) :
    (sup s t).varSet = s.varSet ∪ t.varSet := rfl

/-- Every term contains only finitely many variables. -/
lemma varSet_finite : ∀ t : ContactTerm α, t.varSet.Finite
  | var _ => Set.finite_singleton _
  | zero | one => Set.finite_empty
  | sup s t => s.varSet_finite.union t.varSet_finite

/-- Agreement of two assignments on `t.varSet` implies agreement on `t.eval`. -/
lemma eval_congr {B : Type v} [SemilatticeSup B] [BoundedOrder B] {σ₁ σ₂ : α → B} :
    ∀ {t : ContactTerm α}, (∀ a ∈ t.varSet, σ₁ a = σ₂ a) → t.eval σ₁ = t.eval σ₂
  | var a, h => h a rfl
  | zero, _ => rfl
  | one, _ => rfl
  | sup s t, h => by
    simp only [eval_sup]
    rw [eval_congr (fun a ha ↦ h a (Or.inl ha)), eval_congr (fun a ha ↦ h a (Or.inr ha))]

/-- Homomorphism transport of `ContactTerm.eval` along any `(⊥, ⊤, ⊔)`-preserving map. -/
lemma eval_map {B₁ B₂ : Type*} [SemilatticeSup B₁] [BoundedOrder B₁]
    [SemilatticeSup B₂] [BoundedOrder B₂] (h : B₁ → B₂) (hbot : h ⊥ = ⊥) (htop : h ⊤ = ⊤)
    (hsup : ∀ x y, h (x ⊔ y) = h x ⊔ h y) (σ : α → B₁) :
    ∀ t : ContactTerm α, t.eval (fun a ↦ h (σ a)) = h (t.eval σ)
  | var _ => rfl
  | zero => hbot.symm
  | one => htop.symm
  | sup s t => by simp [eval_map h hbot htop hsup σ s, eval_map h hbot htop hsup σ t, hsup]

/-- List of variables occurring in a `ContactTerm α` (computable, without `[DecidableEq α]`). -/
def varsList : ContactTerm α → List α
  | var a => [a]
  | zero | one => []
  | sup s t => s.varsList ++ t.varsList

@[simp, grind =]
lemma mem_varsList_iff : ∀ {t : ContactTerm α} {a : α}, a ∈ t.varsList ↔ a ∈ t.varSet
  | var _, _ | zero, _ | one, _ => by simp [varsList]
  | sup _ _, _ => by simp [varsList, mem_varsList_iff]

/-- Set of elements of `t.varsList` equals `t.varSet`. -/
lemma setOf_mem_varsList (t : ContactTerm α) : {a | a ∈ t.varsList} = t.varSet :=
  Set.ext fun _ ↦ mem_varsList_iff

end ContactTerm

/-- Atomic formulas of the quantifier-free language $\mathcal{L}$: inclusion `s ≤ t` and
contact `s C t`. -/
inductive ContactAtom (α : Type u) : Type u
  /-- Inequality atomic formula $s \leq t$. -/
  | le (s t : ContactTerm α) : ContactAtom α
  /-- Contact atomic formula $s C t$. -/
  | contact (s t : ContactTerm α) : ContactAtom α
  deriving DecidableEq

namespace ContactAtom

variable {α : Type u}

/-- Truth of an atomic formula `ContactAtom α` in `(B, ≤, ⊥, ⊤, ⊔, C)` under assignment
`σ : α → B`. -/
def Holds {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) : ContactAtom α → Prop
  | le s t => s.eval σ ≤ t.eval σ
  | contact s t => ContactRel.contact (s.eval σ) (t.eval σ)

@[simp, grind =]
lemma holds_le {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (s t : ContactTerm α) :
    (le s t).Holds σ ↔ s.eval σ ≤ t.eval σ := Iff.rfl

@[simp, grind =]
lemma holds_contact {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (s t : ContactTerm α) :
    (contact s t).Holds σ ↔ ContactRel.contact (s.eval σ) (t.eval σ) := Iff.rfl

/-- Set of variables occurring in a `ContactAtom α`. -/
def varSet : ContactAtom α → Set α
  | le s t | contact s t => s.varSet ∪ t.varSet

@[simp, grind =] lemma varSet_le (s t : ContactTerm α) :
    (le s t).varSet = s.varSet ∪ t.varSet := rfl
@[simp, grind =] lemma varSet_contact (s t : ContactTerm α) :
    (contact s t).varSet = s.varSet ∪ t.varSet := rfl

/-- Every atomic formula contains only finitely many variables. -/
lemma varSet_finite : ∀ a : ContactAtom α, a.varSet.Finite
  | le s t | contact s t => s.varSet_finite.union t.varSet_finite

/-- List of variables occurring in a `ContactAtom α`. -/
def varsList : ContactAtom α → List α
  | le s t | contact s t => s.varsList ++ t.varsList

/-- Set of elements of `a.varsList` equals `a.varSet`. -/
@[simp, grind =]
lemma setOf_mem_varsList (a : ContactAtom α) : {x | x ∈ a.varsList} = a.varSet := by
  cases a with | le s t | contact s t => ext x; simp [varsList, ContactTerm.mem_varsList_iff]

end ContactAtom

/-- Formulas of the quantifier-free language $\mathcal{L}$, constructed from `ContactAtom α` via
classical propositional connectives (`PropForm`). -/
abbrev ContactFormula (α : Type u) : Type u := PropForm (ContactAtom α)

namespace ContactFormula

variable {α : Type u}

/-- Semantic satisfaction $\mathcal{B}, \sigma \models \varphi$ in a structure
`(B, ≤, ⊥, ⊤, ⊔, C)`. -/
def Satisfies {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) : ContactFormula α → Prop
  | .var a => a.Holds σ
  | .bot => False
  | .imp φ ψ => Satisfies σ φ → Satisfies σ ψ

@[simp, grind =]
lemma satisfies_var {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (a : ContactAtom α) : Satisfies σ (.var a) ↔ a.Holds σ := Iff.rfl

@[simp, grind =]
lemma satisfies_bot {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) : Satisfies σ .bot ↔ False := Iff.rfl

@[simp, grind =]
lemma satisfies_imp {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (φ ψ : ContactFormula α) :
    Satisfies σ (φ.imp ψ) ↔ (Satisfies σ φ → Satisfies σ ψ) := Iff.rfl

@[simp, grind =]
lemma satisfies_neg {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (φ : ContactFormula α) :
    Satisfies σ φ.neg ↔ ¬ Satisfies σ φ := by
  rw [PropForm.neg_def, satisfies_imp, satisfies_bot]

@[simp, grind =]
lemma satisfies_top {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) : Satisfies σ .top ↔ True := by
  rw [PropForm.top_def, satisfies_imp, satisfies_bot]
  exact iff_true_intro False.elim

@[simp, grind =]
lemma satisfies_or {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (φ ψ : ContactFormula α) :
    Satisfies σ (φ.or ψ) ↔ Satisfies σ φ ∨ Satisfies σ ψ := by
  rw [PropForm.or_def, satisfies_imp, satisfies_imp, satisfies_bot]
  tauto

@[simp, grind =]
lemma satisfies_and {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (φ ψ : ContactFormula α) :
    Satisfies σ (φ.and ψ) ↔ Satisfies σ φ ∧ Satisfies σ ψ := by
  rw [PropForm.and_def, satisfies_imp, satisfies_imp, satisfies_imp, satisfies_bot]
  tauto

/-- Canonical Boolean valuation on `ContactAtom α` induced by an assignment `σ : α → B`. -/
noncomputable def atomValuation {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (a : ContactAtom α) : Bool := by
  classical exact decide (a.Holds σ)

@[simp]
lemma atomValuation_eq_true_iff {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (a : ContactAtom α) :
    atomValuation σ a = true ↔ a.Holds σ := by
  classical simp [atomValuation]

/-- `ContactFormula.Satisfies σ φ` coincides with Boolean truth evaluation under
`atomValuation σ`. -/
theorem satisfies_iff_eval_atomValuation {B : Type v} [SemilatticeSup B] [BoundedOrder B]
    [ContactRel B] (σ : α → B) :
    ∀ φ : ContactFormula α, φ.Satisfies σ ↔ φ.eval (atomValuation σ) = true
  | .var a => by simp [atomValuation_eq_true_iff]
  | .bot => by simp
  | .imp φ ψ => by
    rw [satisfies_imp, PropForm.eval_imp_eq_true_iff,
      satisfies_iff_eval_atomValuation σ φ, satisfies_iff_eval_atomValuation σ ψ]

/-- Set of term variables occurring anywhere in a `ContactFormula α`. -/
def varSet : ContactFormula α → Set α
  | .var a => a.varSet
  | .bot => ∅
  | .imp φ ψ => varSet φ ∪ varSet ψ

@[simp, grind =] lemma varSet_var (a : ContactAtom α) : varSet (.var a) = a.varSet := rfl
@[simp, grind =] lemma varSet_bot : varSet (.bot : ContactFormula α) = ∅ := rfl
@[simp, grind =] lemma varSet_imp (φ ψ : ContactFormula α) :
    varSet (φ.imp ψ) = varSet φ ∪ varSet ψ := rfl

/-- Every formula contains only finitely many term variables. -/
lemma varSet_finite : ∀ φ : ContactFormula α, (varSet φ).Finite
  | .var a => a.varSet_finite
  | .bot => Set.finite_empty
  | .imp φ ψ => (varSet_finite φ).union (varSet_finite ψ)

/-- Number `n ≥ 0` of distinct term variables occurring in `φ`. -/
noncomputable def varCount (φ : ContactFormula α) : ℕ :=
  (varSet φ).ncard

/-- Definitional unfolding of `ContactFormula.varCount`. -/
lemma varCount_def (φ : ContactFormula α) : varCount φ = (varSet φ).ncard := rfl

/-- List of term variables occurring in `φ`. -/
def varsList : ContactFormula α → List α
  | .var a => a.varsList
  | .bot => []
  | .imp φ ψ => varsList φ ++ varsList ψ

/-- Set of elements of `varsList φ` equals `varSet φ`. -/
@[simp, grind =]
lemma setOf_mem_varsList : ∀ φ : ContactFormula α, {x | x ∈ varsList φ} = varSet φ
  | .var a => a.setOf_mem_varsList
  | .bot => by ext x; simp [varsList]
  | .imp φ ψ => by
    ext x
    simp only [varsList, List.mem_append, Set.mem_ofPred_eq, varSet_imp, Set.mem_union]
    rw [← Set.mem_ofPred_eq (p := fun y ↦ y ∈ varsList φ), setOf_mem_varsList φ,
      ← Set.mem_ofPred_eq (p := fun y ↦ y ∈ varsList ψ), setOf_mem_varsList ψ]

/-- Coerced finset of variables in `varsList φ` equals `varSet φ`. -/
lemma toFinset_varsList_coe [DecidableEq α] (φ : ContactFormula α) :
    ((varsList φ).toFinset : Set α) = varSet φ := by
  rw [← setOf_mem_varsList φ]
  ext x
  simp

/-- Cardinality of `(varsList φ).toFinset` equals `varCount φ`. -/
lemma toFinset_varsList_card [DecidableEq α] (φ : ContactFormula α) :
    (varsList φ).toFinset.card = varCount φ := by
  rw [varCount, ← toFinset_varsList_coe φ, Set.ncard_coe_finset]

/-- Length of `(varsList φ).dedup` equals `varCount φ`. -/
lemma dedup_varsList_length [DecidableEq α] (φ : ContactFormula α) :
    (varsList φ).dedup.length = varCount φ := by
  rw [← toFinset_varsList_card φ, ← List.card_toFinset]

/-- Satisfaction depends only on assignment values at variables in `varSet φ`. -/
theorem satisfies_congr_varSet {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    {σ₁ σ₂ : α → B} :
    ∀ {φ : ContactFormula α}, (∀ a ∈ varSet φ, σ₁ a = σ₂ a) →
      (Satisfies σ₁ φ ↔ Satisfies σ₂ φ)
  | .var a, h => by
    cases a with
    | le s t =>
      simp only [satisfies_var, ContactAtom.holds_le]
      rw [ContactTerm.eval_congr (fun p hp ↦ h p (Or.inl hp)),
        ContactTerm.eval_congr (fun p hp ↦ h p (Or.inr hp))]
    | contact s t =>
      simp only [satisfies_var, ContactAtom.holds_contact]
      rw [ContactTerm.eval_congr (fun p hp ↦ h p (Or.inl hp)),
        ContactTerm.eval_congr (fun p hp ↦ h p (Or.inr hp))]
  | .bot, _ => Iff.rfl
  | .imp φ ψ, h => by
    simp only [satisfies_imp]
    rw [satisfies_congr_varSet (fun a ha ↦ h a (Or.inl ha)),
      satisfies_congr_varSet (fun a ha ↦ h a (Or.inr ha))]

/-- Embedding invariance: any map `h : B₁ → B₂` preserving `⊥`, `⊤`, `⊔`, and preserving and
reflecting `≤` and `ContactRel.contact`, preserves satisfaction of every quantifier-free
formula `φ`. -/
theorem satisfies_map {B₁ B₂ : Type*} [SemilatticeSup B₁] [BoundedOrder B₁] [ContactRel B₁]
    [SemilatticeSup B₂] [BoundedOrder B₂] [ContactRel B₂]
    (h : B₁ → B₂) (hbot : h ⊥ = ⊥) (htop : h ⊤ = ⊤) (hsup : ∀ x y, h (x ⊔ y) = h x ⊔ h y)
    (hle : ∀ x y, h x ≤ h y ↔ x ≤ y)
    (hc : ∀ x y, ContactRel.contact (h x) (h y) ↔ ContactRel.contact x y)
    (σ : α → B₁) :
    ∀ φ : ContactFormula α, Satisfies (fun a ↦ h (σ a)) φ ↔ Satisfies σ φ
  | .var (.le s t) => by
    simp [ContactTerm.eval_map h hbot htop hsup σ s, ContactTerm.eval_map h hbot htop hsup σ t, hle]
  | .var (.contact s t) => by
    simp [ContactTerm.eval_map h hbot htop hsup σ s, ContactTerm.eval_map h hbot htop hsup σ t, hc]
  | .bot => Iff.rfl
  | .imp φ ψ => by
    simp only [satisfies_imp, satisfies_map h hbot htop hsup hle hc σ φ,
      satisfies_map h hbot htop hsup hle hc σ ψ]

end ContactFormula

/-! ### The Quantifier-Free Logic `L` (`CjsAxioms` and `LProves`) -/

section LogicL

namespace ContactFormula

variable {α : Type u}

/-- Equality abbreviation `s = t` in $\mathcal{L}$ defined as `s ≤ t ∧ t ≤ s`. -/
def eqTerms (s t : ContactTerm α) : ContactFormula α :=
  (PropForm.var (ContactAtom.le s t)).and (PropForm.var (ContactAtom.le t s))

@[simp, grind =]
lemma eval_eqTerms (v : ContactAtom α → Bool) (s t : ContactTerm α) :
    (eqTerms s t).eval v = true ↔ v (.le s t) = true ∧ v (.le t s) = true := by
  simp [eqTerms]

@[simp, grind =]
lemma satisfies_eqTerms {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (σ : α → B) (s t : ContactTerm α) :
    Satisfies σ (eqTerms s t) ↔ s.eval σ = t.eval σ := by
  simp only [eqTerms, satisfies_and, satisfies_var, ContactAtom.holds_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.symm.le⟩⟩

/-- Finite conjunction over a list of formulas. -/
def bigAnd : List (ContactFormula α) → ContactFormula α
  | [] => .top
  | φ :: l => φ.and (bigAnd l)

@[simp]
lemma eval_bigAnd (v : ContactAtom α → Bool) :
    ∀ l : List (ContactFormula α), (bigAnd l).eval v = true ↔ ∀ φ ∈ l, φ.eval v = true
  | [] => by simp [bigAnd]
  | φ :: l => by
    simp only [bigAnd, PropForm.eval_and, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
      eval_bigAnd v l]

/-- Finite disjunction over a list of formulas. -/
def bigOr : List (ContactFormula α) → ContactFormula α
  | [] => .bot
  | φ :: l => φ.or (bigOr l)

@[simp]
lemma eval_bigOr (v : ContactAtom α → Bool) :
    ∀ l : List (ContactFormula α), (bigOr l).eval v = true ↔ ∃ φ ∈ l, φ.eval v = true
  | [] => by simp [bigOr]
  | φ :: l => by
    simp only [bigOr, PropForm.eval_or, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp,
      eval_bigOr v l]

/-- Computable list enumerating all functions `Fin a → Fin b`. -/
def finFunList : ∀ a b : ℕ, List (Fin a → Fin b)
  | 0, _ => [Fin.elim0]
  | a + 1, b =>
    (List.finRange b).flatMap fun head ↦ (finFunList a b).map fun tail ↦ Fin.cons head tail

/-- Every function `f : Fin a → Fin b` appears in `finFunList a b`. -/
lemma mem_finFunList : ∀ {a b : ℕ} (f : Fin a → Fin b), f ∈ finFunList a b
  | 0, _, f => by
    rw [finFunList, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | a + 1, b, f => by
    rw [finFunList, List.mem_flatMap]
    refine ⟨f 0, List.mem_finRange (f 0), List.mem_map.mpr
      ⟨fun j ↦ f j.succ, mem_finFunList _, ?_⟩⟩
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- Formula encoding the substitution instance of axiom `(14) A^1_{m, i}` on terms
`x, y, s, t, s', t'`. -/
def axiomA1Formula (m i : ℕ) (x y : ContactTerm α) (s t : Fin (m + 1) → ContactTerm α)
    (s' t' : Fin (m + 1) → Fin (i + 1) → ContactTerm α) : ContactFormula α :=
  let js := List.finRange (m + 1)
  let prem : ContactFormula α :=
    (PropForm.var (ContactAtom.contact x y)).and <|
      (bigAnd (js.map fun j ↦ PropForm.var (ContactAtom.le x (s j)))).and <|
      (bigAnd (js.map fun j ↦ PropForm.var (ContactAtom.le y (t j)))).and <|
      (bigAnd (js.map fun j ↦ eqTerms (s j) (ContactTerm.finSup (s' j)))).and <|
      bigAnd (js.map fun j ↦ eqTerms (t j) (ContactTerm.finSup (t' j)))
  let pairs := js.flatMap fun j ↦ js.filterMap fun u ↦ if j ≤ u then some (j, u) else none
  let allPairs := js.flatMap fun j ↦ js.map fun u ↦ (j, u)
  let choices :=
    (finFunList (m + 1) (i + 1)).flatMap fun l ↦
      (finFunList (m + 1) (i + 1)).map fun k ↦ (l, k)
  let concl : ContactFormula α :=
    bigOr <| choices.map fun (l, k) ↦
      (bigAnd (pairs.map fun (j, u) ↦ PropForm.var (.contact (s' j (l j)) (s' u (l u))))).and <|
      (bigAnd (pairs.map fun (j, u) ↦ PropForm.var (.contact (t' j (k j)) (t' u (k u))))).and <|
      bigAnd (allPairs.map fun (j, u) ↦ PropForm.var (.contact (s' j (l j)) (t' u (k u))))
  prem.imp concl

/-- Formula encoding the substitution instance of axiom `(15) A_{n, i}` on terms
`t, u, x, x'`. -/
def axiomAFormula (n i : ℕ) (t u : ContactTerm α) (x : Fin (n + 1) → ContactTerm α)
    (x' : Fin (n + 1) → Fin (i + 1) → ContactTerm α) : ContactFormula α :=
  let ks := List.finRange (n + 1)
  let prem : ContactFormula α :=
    (PropForm.var (ContactAtom.le t u)).neg.and <|
      (bigAnd (ks.map fun j ↦ PropForm.var (ContactAtom.le t (x j)))).and <|
      bigAnd (ks.map fun j ↦ eqTerms (x j) (ContactTerm.finSup (x' j)))
  let allPairs := ks.flatMap fun k ↦ ks.map fun l ↦ (k, l)
  let choices := finFunList (n + 1) (i + 1)
  let concl : ContactFormula α :=
    bigOr <| choices.map fun c ↦
      (bigAnd (ks.map fun k ↦ (PropForm.var (ContactAtom.le (x' k (c k)) u)).neg)).and <|
      bigAnd (allPairs.map fun (k, l) ↦ PropForm.var (.contact (x' k (c k)) (x' l (c l))))
  prem.imp concl

/-- Inductive characterization of all substitution instances of the CJS axioms `(1)–(10)`, `(14)`,
and `(15)` forming the non-logical axioms of logic $L$. -/
inductive IsCjsAxiom : ContactFormula α → Prop
  /-- `(1) s ≤ s`. -/
  | ax1 (s : ContactTerm α) : IsCjsAxiom (PropForm.var (.le s s))
  /-- `(2) s ≤ t ∧ t ≤ s → s = t`. -/
  | ax2 (s t : ContactTerm α) :
      IsCjsAxiom (((PropForm.var (.le s t)).and (PropForm.var (.le t s))).imp (eqTerms s t))
  /-- `(3) s ≤ t ∧ t ≤ u → s ≤ u`. -/
  | ax3 (s t u : ContactTerm α) :
      IsCjsAxiom (((PropForm.var (.le s t)).and (PropForm.var (.le t u))).imp
        (PropForm.var (.le s u)))
  /-- `(4) s + t = t + s`. -/
  | ax4 (s t : ContactTerm α) : IsCjsAxiom (eqTerms (.sup s t) (.sup t s))
  /-- `(5) s ≤ s + t`. -/
  | ax5 (s t : ContactTerm α) : IsCjsAxiom (PropForm.var (.le s (.sup s t)))
  /-- `(6) s ≤ u ∧ t ≤ u → s + t ≤ u`. -/
  | ax6 (s t u : ContactTerm α) :
      IsCjsAxiom (((PropForm.var (.le s u)).and (PropForm.var (.le t u))).imp
        (PropForm.var (.le (.sup s t) u)))
  /-- `(7) 0 ≤ s`. -/
  | ax7 (s : ContactTerm α) : IsCjsAxiom (PropForm.var (.le .zero s))
  /-- `(8) s ≤ 1`. -/
  | ax8 (s : ContactTerm α) : IsCjsAxiom (PropForm.var (.le s .one))
  /-- `(9) s C t → s ≠ 0`. -/
  | ax9 (s t : ContactTerm α) :
      IsCjsAxiom ((PropForm.var (.contact s t)).imp (eqTerms s .zero).neg)
  /-- `(10) s C t → t C s`. -/
  | ax10 (s t : ContactTerm α) :
      IsCjsAxiom ((PropForm.var (.contact s t)).imp (PropForm.var (.contact t s)))
  /-- `(14) A^1_{m,i}`. -/
  | ax14 (m i : ℕ) (x y : ContactTerm α) (s t : Fin (m + 1) → ContactTerm α)
      (s' t' : Fin (m + 1) → Fin (i + 1) → ContactTerm α) :
      IsCjsAxiom (axiomA1Formula m i x y s t s' t')
  /-- `(15) A_{n,i}`. -/
  | ax15 (n i : ℕ) (t u : ContactTerm α) (x : Fin (n + 1) → ContactTerm α)
      (x' : Fin (n + 1) → Fin (i + 1) → ContactTerm α) :
      IsCjsAxiom (axiomAFormula n i t u x x')

/-- Set of axioms `T` of the quantifier-free contact join-semilattice logic `L`. -/
def CjsAxioms (α : Type u) : Set (ContactFormula α) := {φ | IsCjsAxiom φ}

/-- Provability `L ⊢ φ`: `φ` is classically derivable from `CjsAxioms α` using modus ponens. -/
def LProves (φ : ContactFormula α) : Prop :=
  PropForm.HilbertProves (CjsAxioms α) φ

/-- Definitional unfolding of `ContactFormula.LProves`. -/
lemma lProves_def (φ : ContactFormula α) :
    LProves φ = PropForm.HilbertProves (CjsAxioms α) φ := rfl

/-- Characterization of `LProves φ` as classical semantic entailment `CjsAxioms α ⊨ φ`. -/
theorem lProves_iff_semanticEntails (φ : ContactFormula α) :
    LProves φ ↔ PropForm.SemanticEntails (CjsAxioms α) φ :=
  PropForm.hilbertProves_iff_semanticEntails (CjsAxioms α) φ

private lemma eval_axiomA1Formula_iff (v : ContactAtom α → Bool) (m i : ℕ)
    (x y : ContactTerm α) (s t : Fin (m + 1) → ContactTerm α)
    (s' t' : Fin (m + 1) → Fin (i + 1) → ContactTerm α) :
    (axiomA1Formula m i x y s t s' t').eval v = true ↔
      (v (.contact x y) = true →
        (∀ j, v (.le x (s j)) = true) →
        (∀ j, v (.le y (t j)) = true) →
        (∀ j, (eqTerms (s j) (ContactTerm.finSup (s' j))).eval v = true) →
        (∀ j, (eqTerms (t j) (ContactTerm.finSup (t' j))).eval v = true) →
        ∃ l k : Fin (m + 1) → Fin (i + 1),
          (∀ ⦃j u⦄, j ≤ u → v (.contact (s' j (l j)) (s' u (l u))) = true) ∧
          (∀ ⦃j u⦄, j ≤ u → v (.contact (t' j (k j)) (t' u (k u))) = true) ∧
          (∀ j u, v (.contact (s' j (l j)) (t' u (k u))) = true)) := by
  simp only [axiomA1Formula, PropForm.eval_imp_eq_true_iff, PropForm.eval_and,
    Bool.and_eq_true, eval_bigAnd, eval_bigOr, List.mem_map, PropForm.eval_var]
  constructor
  · intro h hxy hs ht hs' ht'
    obtain ⟨_, ⟨⟨l, k⟩, _, rfl⟩, hcond⟩ :=
      h ⟨hxy, fun _ ⟨j, _, hj⟩ ↦ hj ▸ hs j, fun _ ⟨j, _, hj⟩ ↦ hj ▸ ht j,
        fun _ ⟨j, _, hj⟩ ↦ hj ▸ hs' j, fun _ ⟨j, _, hj⟩ ↦ hj ▸ ht' j⟩
    simp only [PropForm.eval_and, Bool.and_eq_true, eval_bigAnd, List.mem_map] at hcond
    refine ⟨l, k, ?_, ?_, ?_⟩
    · intro j u hju
      exact hcond.1 _ ⟨(j, u), List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_filterMap.mpr ⟨u, List.mem_finRange u, by simp [hju]⟩⟩, rfl⟩
    · intro j u hju
      exact hcond.2.1 _ ⟨(j, u), List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_filterMap.mpr ⟨u, List.mem_finRange u, by simp [hju]⟩⟩, rfl⟩
    · intro j u
      exact hcond.2.2 _ ⟨(j, u), List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩⟩, rfl⟩
  · rintro h ⟨hxy, hs, ht, hs', ht'⟩
    obtain ⟨l, k, hss, htt, hst⟩ :=
      h hxy (fun j ↦ hs _ ⟨j, List.mem_finRange j, rfl⟩)
        (fun j ↦ ht _ ⟨j, List.mem_finRange j, rfl⟩)
        (fun j ↦ hs' _ ⟨j, List.mem_finRange j, rfl⟩)
        (fun j ↦ ht' _ ⟨j, List.mem_finRange j, rfl⟩)
    refine ⟨_, ⟨(l, k), List.mem_flatMap.mpr ⟨l, mem_finFunList l,
      List.mem_map.mpr ⟨k, mem_finFunList k, rfl⟩⟩, rfl⟩, ?_⟩
    have mem_pairs : ∀ {j u},
        (j, u) ∈ (List.finRange (m + 1)).flatMap (fun j ↦ (List.finRange (m + 1)).filterMap
          fun u ↦ if j ≤ u then some (j, u) else none) → j ≤ u := by
      rintro j u hju
      rcases List.mem_flatMap.mp hju with ⟨j', _, hu'⟩
      rcases List.mem_filterMap.mp hu' with ⟨u', _, hif⟩
      split_ifs at hif with hcmp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      exact hcmp
    simp only [PropForm.eval_and, Bool.and_eq_true, eval_bigAnd, List.mem_map]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨j, u⟩, hju, rfl⟩; exact hss (mem_pairs hju)
    · rintro _ ⟨⟨j, u⟩, hju, rfl⟩; exact htt (mem_pairs hju)
    · rintro _ ⟨⟨j, u⟩, _, rfl⟩; exact hst j u

private lemma eval_axiomAFormula_iff (v : ContactAtom α → Bool) (n i : ℕ)
    (t u : ContactTerm α) (x : Fin (n + 1) → ContactTerm α)
    (x' : Fin (n + 1) → Fin (i + 1) → ContactTerm α) :
    (axiomAFormula n i t u x x').eval v = true ↔
      (v (.le t u) ≠ true →
        (∀ j, v (.le t (x j)) = true) →
        (∀ j, (eqTerms (x j) (ContactTerm.finSup (x' j))).eval v = true) →
        ∃ c : Fin (n + 1) → Fin (i + 1),
          (∀ k, v (.le (x' k (c k)) u) ≠ true) ∧
          (∀ k l, v (.contact (x' k (c k)) (x' l (c l))) = true)) := by
  simp only [axiomAFormula, PropForm.eval_imp_eq_true_iff, PropForm.eval_and,
    Bool.and_eq_true, PropForm.eval_neg, Bool.not_eq_true', eval_bigAnd, eval_bigOr,
    List.mem_map, PropForm.eval_var]
  constructor
  · intro h htu hx hx'
    obtain ⟨_, ⟨c, _, rfl⟩, hcond⟩ :=
      h ⟨Bool.eq_false_iff.mpr htu, fun _ ⟨j, _, hj⟩ ↦ hj ▸ hx j,
        fun _ ⟨j, _, hj⟩ ↦ hj ▸ hx' j⟩
    simp only [PropForm.eval_and, Bool.and_eq_true, eval_bigAnd, List.mem_map] at hcond
    refine ⟨c, ?_, ?_⟩
    · intro k hk
      have hkf := hcond.1 _ ⟨k, List.mem_finRange k, rfl⟩
      simp only [PropForm.eval_neg, PropForm.eval_var, Bool.not_eq_true'] at hkf
      rw [hkf] at hk
      exact Bool.false_ne_true hk
    · intro k l
      exact hcond.2 _ ⟨(k, l), List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩, rfl⟩
  · rintro h ⟨htuF, hx, hx'⟩
    obtain ⟨c, hcnot, hcc⟩ :=
      h (Bool.eq_false_iff.mp htuF) (fun j ↦ hx _ ⟨j, List.mem_finRange j, rfl⟩)
        (fun j ↦ hx' _ ⟨j, List.mem_finRange j, rfl⟩)
    refine ⟨_, ⟨c, mem_finFunList c, rfl⟩, ?_⟩
    simp only [PropForm.eval_and, Bool.and_eq_true, eval_bigAnd, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, _, rfl⟩
      simp only [PropForm.eval_neg, PropForm.eval_var, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (hcnot k)
    · rintro _ ⟨⟨k, l⟩, _, rfl⟩
      exact hcc k l

/-- Every CJS `B : Type v` validates all axioms in `CjsAxioms α`. -/
theorem atomValuation_satisfies_cjsAxioms {B : Type v} [SemilatticeSup B] [BoundedOrder B]
    [ContactRel B] [IsContactJoinSemilattice B] (σ : α → B) :
    PropForm.SatisfiesTheory (atomValuation σ) (CjsAxioms α) := by
  intro φ hφ
  change IsCjsAxiom φ at hφ
  rw [← satisfies_iff_eval_atomValuation σ]
  cases hφ with
  | ax1 s => exact le_rfl
  | ax2 s t =>
    simp only [satisfies_imp, satisfies_and, satisfies_var, ContactAtom.holds_le, satisfies_eqTerms]
    exact fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2
  | ax3 s t u =>
    simp only [satisfies_imp, satisfies_and, satisfies_var, ContactAtom.holds_le]
    exact fun ⟨h1, h2⟩ ↦ h1.trans h2
  | ax4 s t => rw [satisfies_eqTerms]; exact sup_comm _ _
  | ax5 s t => exact le_sup_left
  | ax6 s t u =>
    simp only [satisfies_imp, satisfies_and, satisfies_var, ContactAtom.holds_le]
    exact fun ⟨h1, h2⟩ ↦ sup_le h1 h2
  | ax7 s => exact bot_le
  | ax8 s => exact le_top
  | ax9 s t =>
    simp only [satisfies_imp, satisfies_neg, satisfies_var, ContactAtom.holds_contact,
      satisfies_eqTerms]
    exact fun h hbot ↦ IsContactJoinSemilattice.ne_bot_of_contact h hbot
  | ax10 s t => exact fun h ↦ IsContactJoinSemilattice.contact_symm h
  | ax14 m i x y s t s' t' =>
    rw [satisfies_iff_eval_atomValuation, eval_axiomA1Formula_iff]
    intro hxy hs ht hs' ht'
    simp only [atomValuation_eq_true_iff, ContactAtom.holds_contact,
      ContactAtom.holds_le] at hxy hs ht
    have hs'_eq : ∀ j, (s j).eval σ = Finset.univ.sup fun c ↦ (s' j c).eval σ := fun j ↦ by
      have h := (satisfies_iff_eval_atomValuation σ _).mpr (hs' j)
      rwa [satisfies_eqTerms, ContactTerm.eval_finSup] at h
    have ht'_eq : ∀ j, (t j).eval σ = Finset.univ.sup fun c ↦ (t' j c).eval σ := fun j ↦ by
      have h := (satisfies_iff_eval_atomValuation σ _).mpr (ht' j)
      rwa [satisfies_eqTerms, ContactTerm.eval_finSup] at h
    obtain ⟨l, k, hss, htt, hst⟩ :=
      IsContactJoinSemilattice.axiomA1 m i (fun j ↦ (s j).eval σ) (fun j ↦ (t j).eval σ)
        (fun j c ↦ (s' j c).eval σ) (fun j c ↦ (t' j c).eval σ) hxy hs ht hs'_eq ht'_eq
    exact ⟨l, k, fun j u hju ↦ (atomValuation_eq_true_iff σ _).mpr (hss hju),
      fun j u hju ↦ (atomValuation_eq_true_iff σ _).mpr (htt hju),
      fun j u ↦ (atomValuation_eq_true_iff σ _).mpr (hst j u)⟩
  | ax15 n i t u x x' =>
    rw [satisfies_iff_eval_atomValuation, eval_axiomAFormula_iff]
    intro htu hx hx'
    simp only [ne_eq, atomValuation_eq_true_iff, ContactAtom.holds_le] at htu hx
    have hx'_eq : ∀ j, (x j).eval σ = Finset.univ.sup fun c ↦ (x' j c).eval σ := fun j ↦ by
      have h := (satisfies_iff_eval_atomValuation σ _).mpr (hx' j)
      rwa [satisfies_eqTerms, ContactTerm.eval_finSup] at h
    obtain ⟨c, hcnot, hcc⟩ :=
      IsContactJoinSemilattice.axiomA n i (fun j ↦ (x j).eval σ) (fun j c ↦ (x' j c).eval σ)
        htu hx hx'_eq
    exact ⟨c, fun k hk ↦ hcnot k ((atomValuation_eq_true_iff σ _).mp hk),
      fun k l ↦ (atomValuation_eq_true_iff σ _).mpr (hcc k l)⟩

/-- Soundness of logic `L` across all contact join-semilattices in any universe. -/
theorem LProves.satisfies_of_cjs {φ : ContactFormula α} (h : LProves φ)
    {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    [IsContactJoinSemilattice B] (σ : α → B) : φ.Satisfies σ :=
  (satisfies_iff_eval_atomValuation σ φ).mpr
    ((lProves_iff_semanticEntails φ).mp h (atomValuation σ)
      (atomValuation_satisfies_cjsAxioms σ))

/-- Soundness of logic `L` across all distributive contact join-semilattices in any universe. -/
theorem LProves.satisfies_of_dcjs {φ : ContactFormula α} (h : LProves φ)
    {B : Type v} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    [IsDistribContactJoinSemilattice B] (σ : α → B) : φ.Satisfies σ :=
  h.satisfies_of_cjs σ

/-- Soundness of logic `L` across all topological contact algebras `RegularCloseds X` in any
universe. -/
theorem LProves.satisfies_of_topological {φ : ContactFormula α} (h : LProves φ)
    {X : Type v} [TopologicalSpace X] (σ : α → TopologicalSpace.RegularCloseds X) :
    φ.Satisfies σ :=
  h.satisfies_of_cjs σ

end ContactFormula

end LogicL

/-! ### Quotient CJS Construction (`TermQuotient`) for Completeness -/

section QuotientModel

namespace ContactFormula

/-- Term-equivalence setoid induced by a Boolean valuation `v` validating `CjsAxioms α`. -/
def termSetoid {α : Type u} (v : ContactAtom α → Bool)
    (hv : PropForm.SatisfiesTheory v (CjsAxioms α)) : Setoid (ContactTerm α) where
  r s t := v (.le s t) = true ∧ v (.le t s) = true
  iseqv :=
    { refl s := ⟨hv _ (.ax1 s), hv _ (.ax1 s)⟩
      symm h := ⟨h.2, h.1⟩
      trans {s t u} hst htu := by
        have h3a := hv _ (.ax3 s t u)
        have h3b := hv _ (.ax3 u t s)
        simp only [PropForm.eval_imp_eq_true_iff, PropForm.eval_and, Bool.and_eq_true,
          PropForm.eval_var] at h3a h3b
        exact ⟨h3a ⟨hst.1, htu.1⟩, h3b ⟨htu.2, hst.2⟩⟩ }

/-- Quotient CJS model constructed from any Boolean valuation `v` satisfying `CjsAxioms α`. -/
def TermQuotient {α : Type u} (v : ContactAtom α → Bool)
    (hv : PropForm.SatisfiesTheory v (CjsAxioms α)) : Type u :=
  Quotient (termSetoid v hv)

namespace TermQuotient

variable {α : Type u} {v : ContactAtom α → Bool}
variable {hv : PropForm.SatisfiesTheory v (CjsAxioms α)}

/-- Canonical quotient projection `ContactTerm α → TermQuotient v hv`. -/
def mk (t : ContactTerm α) : TermQuotient v hv :=
  Quotient.mk (termSetoid v hv) t

/-- Induction principle on `TermQuotient v hv` by term representatives. -/
@[elab_as_elim]
lemma ind {motive : TermQuotient v hv → Prop} (h : ∀ t : ContactTerm α, motive (mk t))
    (x : TermQuotient v hv) : motive x :=
  Quotient.ind h x

/-- Equality in `TermQuotient v hv` holds iff both inequalities evaluate to `true` under `v`. -/
lemma mk_eq_iff {s t : ContactTerm α} :
    mk (hv := hv) s = mk t ↔ v (.le s t) = true ∧ v (.le t s) = true :=
  Quotient.eq

/-- Transitivity of `v (.le · ·) = true` for any `v` satisfying `CjsAxioms α`. -/
lemma le_trans_val (hv : PropForm.SatisfiesTheory v (CjsAxioms α)) {a b c : ContactTerm α}
    (hab : v (.le a b) = true) (hbc : v (.le b c) = true) : v (.le a c) = true := by
  have h3 := hv _ (.ax3 a b c)
  simp only [PropForm.eval_imp_eq_true_iff, PropForm.eval_and, Bool.and_eq_true,
    PropForm.eval_var] at h3
  exact h3 ⟨hab, hbc⟩

/-- Compatibility of `v (.le · ·) = true` with `termSetoid v hv`. -/
lemma le_well_defined {s₁ s₂ t₁ t₂ : ContactTerm α}
    (hs : (termSetoid v hv).r s₁ s₂) (ht : (termSetoid v hv).r t₁ t₂) :
    (v (.le s₁ t₁) = true) = (v (.le s₂ t₂) = true) :=
  propext ⟨fun h ↦ le_trans_val hv (le_trans_val hv hs.2 h) ht.1,
    fun h ↦ le_trans_val hv (le_trans_val hv hs.1 h) ht.2⟩

/-- Join monotonicity for `v (.le · ·) = true`. -/
lemma sup_le_sup_val (hv : PropForm.SatisfiesTheory v (CjsAxioms α)) {s₁ s₂ t₁ t₂ : ContactTerm α}
    (hs : v (.le s₁ s₂) = true) (ht : v (.le t₁ t₂) = true) :
    v (.le (.sup s₁ t₁) (.sup s₂ t₂)) = true := by
  have h5a : v (.le s₂ (.sup s₂ t₂)) = true := hv _ (.ax5 s₂ t₂)
  have h5b : v (.le t₂ (.sup t₂ s₂)) = true := hv _ (.ax5 t₂ s₂)
  have h4 := hv _ (.ax4 t₂ s₂)
  simp only [eval_eqTerms] at h4
  have h1 := le_trans_val hv hs h5a
  have h2 := le_trans_val hv ht (le_trans_val hv h5b h4.1)
  have h6 := hv _ (.ax6 s₁ t₁ (.sup s₂ t₂))
  simp only [PropForm.eval_imp_eq_true_iff, PropForm.eval_and, Bool.and_eq_true,
    PropForm.eval_var] at h6
  exact h6 ⟨h1, h2⟩

/-- Compatibility of `v (.contact · ·) = true` with `termSetoid v hv`. -/
lemma contact_well_defined {s₁ s₂ t₁ t₂ : ContactTerm α}
    (hs : (termSetoid v hv).r s₁ s₂) (ht : (termSetoid v hv).r t₁ t₂) :
    (v (.contact s₁ t₁) = true) = (v (.contact s₂ t₂) = true) := by
  have dir : ∀ {a₁ a₂ b₁ b₂ : ContactTerm α}, v (.le a₁ a₂) = true → v (.le b₁ b₂) = true →
      v (.contact a₁ b₁) = true → v (.contact a₂ b₂) = true := fun {a₁ a₂ b₁ b₂} ha hb hc ↦ by
    have h14 := (eval_axiomA1Formula_iff v 0 0 a₁ b₁ (fun _ ↦ a₂) (fun _ ↦ b₂)
      (fun _ _ ↦ a₂) (fun _ _ ↦ b₂)).mp
      (hv _ (.ax14 0 0 a₁ b₁ (fun _ ↦ a₂) (fun _ ↦ b₂) (fun _ _ ↦ a₂) (fun _ _ ↦ b₂)))
    obtain ⟨_, _, -, -, hst⟩ := h14 hc (fun _ ↦ ha) (fun _ ↦ hb)
      (fun _ ↦ (eval_eqTerms v a₂ a₂).mpr ⟨hv _ (.ax1 a₂), hv _ (.ax1 a₂)⟩)
      (fun _ ↦ (eval_eqTerms v b₂ b₂).mpr ⟨hv _ (.ax1 b₂), hv _ (.ax1 b₂)⟩)
    exact hst 0 0
  exact propext ⟨dir hs.1 ht.1, dir hs.2 ht.2⟩

/-- Semilattice-with-join structure on `TermQuotient v hv`. -/
instance instSemilatticeSup : SemilatticeSup (TermQuotient v hv) where
  le := Quotient.lift₂ (fun s t ↦ v (.le s t) = true) (fun _ _ _ _ ↦ le_well_defined)
  sup := Quotient.map₂ ContactTerm.sup fun _ _ hs _ _ ht ↦
    ⟨sup_le_sup_val hv hs.1 ht.1, sup_le_sup_val hv hs.2 ht.2⟩
  le_refl := Quotient.ind fun s ↦ hv _ (.ax1 s)
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ le_trans_val hv
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h1 h2 ↦ Quotient.sound ⟨h1, h2⟩
  le_sup_left := Quotient.ind fun s ↦ Quotient.ind fun t ↦ hv _ (.ax5 s t)
  le_sup_right := Quotient.ind fun s ↦ Quotient.ind fun t ↦ by
    have h4 := hv _ (.ax4 t s)
    simp only [eval_eqTerms] at h4
    exact le_trans_val hv (hv _ (.ax5 t s)) h4.1
  sup_le := Quotient.ind fun s ↦ Quotient.ind fun t ↦ Quotient.ind fun u hxz hyz ↦ by
    have h6 := hv _ (.ax6 s t u)
    simp only [PropForm.eval_imp_eq_true_iff, PropForm.eval_and, Bool.and_eq_true,
      PropForm.eval_var] at h6
    exact h6 ⟨hxz, hyz⟩

/-- Bounded-order structure (`⊥ = mk .zero`, `⊤ = mk .one`) on `TermQuotient v hv`. -/
instance instBoundedOrder : BoundedOrder (TermQuotient v hv) where
  top := mk .one
  bot := mk .zero
  le_top := Quotient.ind fun s ↦ hv _ (.ax8 s)
  bot_le := Quotient.ind fun s ↦ hv _ (.ax7 s)

/-- Contact relation on `TermQuotient v hv` induced by `v (.contact · ·) = true`. -/
instance instContactRel : ContactRel (TermQuotient v hv) where
  contact := Quotient.lift₂ (fun s t ↦ v (.contact s t) = true) (fun _ _ _ _ ↦ contact_well_defined)

@[simp] lemma mk_le_iff {s t : ContactTerm α} : mk (hv := hv) s ≤ mk t ↔ v (.le s t) = true :=
  Iff.rfl

@[simp] lemma mk_contact_iff {s t : ContactTerm α} :
    ContactRel.contact (mk (hv := hv) s) (mk t) ↔ v (.contact s t) = true := Iff.rfl

@[simp] lemma mk_zero : mk (hv := hv) .zero = ⊥ := rfl
@[simp] lemma mk_one : mk (hv := hv) .one = ⊤ := rfl
@[simp] lemma mk_sup (s t : ContactTerm α) : mk (hv := hv) (.sup s t) = mk s ⊔ mk t := rfl

@[simp] lemma mk_finSup : ∀ {k : ℕ} (f : Fin (k + 1) → ContactTerm α),
    mk (hv := hv) (ContactTerm.finSup f) = Finset.univ.sup fun c ↦ mk (f c)
  | 0, f => by
    refine le_antisymm (Finset.le_sup (f := fun c ↦ mk (f c)) (Finset.mem_univ (0 : Fin 1)))
      (Finset.sup_le fun c _ ↦ ?_)
    rw [Fin.eq_zero c]; exact le_rfl
  | k + 1, f => by
    rw [ContactTerm.finSup, mk_sup, mk_finSup (fun c ↦ f c.castSucc),
      ContactTerm.finset_univ_sup_succ]

private lemma mk_out (x : TermQuotient v hv) : mk (Quotient.out x) = x := Quotient.out_eq x

/-- `TermQuotient v hv` is a contact join-semilattice whenever `v` satisfies `CjsAxioms α`. -/
instance instIsContactJoinSemilattice : IsContactJoinSemilattice (TermQuotient v hv) where
  ne_bot_of_contact {x y} := by
    induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t =>
    intro hxy hbot
    have h9 := hv _ (.ax9 s t)
    simp only [PropForm.eval_imp_eq_true_iff, PropForm.eval_var, PropForm.eval_neg,
      Bool.not_eq_true'] at h9
    have heq : (eqTerms s .zero).eval v = true := (eval_eqTerms v s .zero).mpr (mk_eq_iff.mp hbot)
    exact Bool.false_ne_true ((h9 hxy).symm.trans heq)
  contact_symm {x y} := by
    induction x using Quotient.ind with | _ s =>
    induction y using Quotient.ind with | _ t =>
    intro hxy
    have h10 := hv _ (.ax10 s t)
    simp only [PropForm.eval_imp_eq_true_iff, PropForm.eval_var] at h10
    exact h10 hxy
  axiomA1 m i {x y} s t s' t' hxy hs ht hs' ht' := by
    let sr j := Quotient.out (s j); let tr j := Quotient.out (t j)
    let s'r j c := Quotient.out (s' j c); let t'r j c := Quotient.out (t' j c)
    have h14 := (eval_axiomA1Formula_iff v m i (Quotient.out x) (Quotient.out y)
      sr tr s'r t'r).mp (hv _ (.ax14 m i _ _ sr tr s'r t'r))
    obtain ⟨l, k, hss, htt, hst⟩ := h14
      (by rw [← mk_contact_iff, mk_out x, mk_out y]; exact hxy)
      (fun j ↦ by rw [← mk_le_iff, mk_out x, mk_out (s j)]; exact hs j)
      (fun j ↦ by rw [← mk_le_iff, mk_out y, mk_out (t j)]; exact ht j)
      (fun j ↦ by
        rw [eval_eqTerms, ← mk_eq_iff, mk_out (s j), mk_finSup, hs' j]
        exact Finset.sup_congr rfl fun c _ ↦ (mk_out (s' j c)).symm)
      (fun j ↦ by
        rw [eval_eqTerms, ← mk_eq_iff, mk_out (t j), mk_finSup, ht' j]
        exact Finset.sup_congr rfl fun c _ ↦ (mk_out (t' j c)).symm)
    exact ⟨l, k,
      fun j u hju ↦ by rw [← mk_out (s' j (l j)), ← mk_out (s' u (l u))]; exact hss hju,
      fun j u hju ↦ by rw [← mk_out (t' j (k j)), ← mk_out (t' u (k u))]; exact htt hju,
      fun j u ↦ by rw [← mk_out (s' j (l j)), ← mk_out (t' u (k u))]; exact hst j u⟩
  axiomA n i {t u} x x' htu hx hx' := by
    let xr j := Quotient.out (x j); let x'r j c := Quotient.out (x' j c)
    have h15 := (eval_axiomAFormula_iff v n i (Quotient.out t) (Quotient.out u) xr x'r).mp
      (hv _ (.ax15 n i _ _ xr x'r))
    obtain ⟨c, hcnot, hcc⟩ := h15
      (fun h ↦ htu (by rw [← mk_out t, ← mk_out u]; exact h))
      (fun j ↦ by rw [← mk_le_iff, mk_out t, mk_out (x j)]; exact hx j)
      (fun j ↦ by
        rw [eval_eqTerms, ← mk_eq_iff, mk_out (x j), mk_finSup, hx' j]
        exact Finset.sup_congr rfl fun c _ ↦ (mk_out (x' j c)).symm)
    exact ⟨c,
      fun k hk ↦ hcnot k (by rw [← mk_le_iff, mk_out (x' k (c k)), mk_out u]; exact hk),
      fun k l ↦ by rw [← mk_out (x' k (c k)), ← mk_out (x' l (c l))]; exact hcc k l⟩

/-- Canonical variable assignment `a ↦ mk (.var a)` into `TermQuotient v hv`. -/
def quotientVar (v : ContactAtom α → Bool) (hv : PropForm.SatisfiesTheory v (CjsAxioms α))
    (a : α) : TermQuotient v hv :=
  mk (.var a)

/-- Evaluation of a term under `quotientVar v hv` yields its quotient class `mk t`. -/
@[simp] lemma eval_quotientVar (v : ContactAtom α → Bool)
    (hv : PropForm.SatisfiesTheory v (CjsAxioms α)) :
    ∀ t : ContactTerm α, t.eval (quotientVar v hv) = mk t
  | .var _ | .zero | .one => rfl
  | .sup s t => by simp [eval_quotientVar v hv s, eval_quotientVar v hv t]

/-- Truth lemma for `TermQuotient v hv`: satisfaction at `quotientVar v hv` coincides with `v`. -/
theorem satisfies_quotientVar_iff (v : ContactAtom α → Bool)
    (hv : PropForm.SatisfiesTheory v (CjsAxioms α)) :
    ∀ φ : ContactFormula α, φ.Satisfies (quotientVar v hv) ↔ φ.eval v = true
  | .var (.le s t) => by simp [eval_quotientVar]
  | .var (.contact s t) => by simp [eval_quotientVar]
  | .bot => by simp
  | .imp φ ψ => by
    rw [satisfies_imp, PropForm.eval_imp_eq_true_iff,
      satisfies_quotientVar_iff v hv φ, satisfies_quotientVar_iff v hv ψ]

end TermQuotient

end ContactFormula

end QuotientModel

/-! ### Completeness Theorem (Theorem 7.1) -/

section Completeness

namespace ContactFormula

variable {α : Type u}

/-- A quantifier-free formula `φ` is valid in a structure `B` if every assignment `σ : α → B`
satisfies `φ`. -/
def ValidIn (B : Type v) [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    (φ : ContactFormula α) : Prop :=
  ∀ σ : α → B, φ.Satisfies σ

/-- Validity of `φ` in all topological contact algebras `TopologicalSpace.RegularCloseds X`. -/
def ValidInTopological (φ : ContactFormula α) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], φ.ValidIn (TopologicalSpace.RegularCloseds X)

/-- Validity of `φ` in all distributive contact join-semilattices. -/
def ValidInDCJS (φ : ContactFormula α) : Prop :=
  ∀ (B : Type u) [SemilatticeSup B] [BoundedOrder B] [ContactRel B],
    IsDistribContactJoinSemilattice B → φ.ValidIn B

/-- Validity of `φ` in all contact join-semilattices. -/
def ValidInCJS (φ : ContactFormula α) : Prop :=
  ∀ (B : Type u) [SemilatticeSup B] [BoundedOrder B] [ContactRel B],
    IsContactJoinSemilattice B → φ.ValidIn B

/-- Validity of `φ` in all finite contact join-semilattices of cardinality at most `bound`. -/
def ValidInBoundedCJS (bound : ℕ) (φ : ContactFormula α) : Prop :=
  ∀ (B : Type u) [Fintype B] [SemilatticeSup B] [BoundedOrder B] [ContactRel B],
    IsContactJoinSemilattice B → Fintype.card B ≤ bound → φ.ValidIn B

/-- **Completeness theorem for the quantifier-free CJS logic `L`**: for any formula `φ`, syntactic
provability in `L`, Hilbert semantic entailment from `CjsAxioms α`, validity in all topological
contact algebras, validity in all DCJS, validity in all CJS, and validity in all finite CJS of
cardinality at most `2 ^ φ.varCount + 1` are mutually equivalent (`List.TFAE`). -/
theorem completeness_tfae (φ : ContactFormula α) :
    List.TFAE
      [LProves φ,
       PropForm.SemanticEntails (CjsAxioms α) φ,
       φ.ValidInTopological,
       φ.ValidInDCJS,
       φ.ValidInCJS,
       φ.ValidInBoundedCJS (2 ^ φ.varCount + 1)] := by
  have h1_ent : LProves φ ↔ PropForm.SemanticEntails (CjsAxioms α) φ :=
    lProves_iff_semanticEntails φ
  have hent_top : PropForm.SemanticEntails (CjsAxioms α) φ → φ.ValidInTopological :=
    fun h X _ σ ↦ (h1_ent.mpr h).satisfies_of_topological σ
  have htop_dcjs : φ.ValidInTopological → φ.ValidInDCJS := by
    intro htop B _ _ _ hB σ
    obtain ⟨X, tX, _, _, _, _, h, _, hbot, htop_map, hsup, hle, hc⟩ :=
      @IsDistribContactJoinSemilattice.exists_compact_semiregular_t0_dcjs_embedding B _ _ _ hB
    let _ : TopologicalSpace X := tX
    exact (satisfies_map h hbot htop_map hsup hle hc σ φ).mp (htop X fun a ↦ h (σ a))
  have hdcjs_cjs : φ.ValidInDCJS → φ.ValidInCJS := by
    intro hdcjs B _ _ _ hB σ
    obtain ⟨X, tX, _, _, _, h, _, hbot, htop_map, hsup, hle, hc⟩ :=
      @IsContactJoinSemilattice.exists_compact_semiregular_t0_cjs_embedding B _ _ _ hB
    let _ : TopologicalSpace X := tX
    have hsat := hdcjs (TopologicalSpace.RegularCloseds X)
      (regularCloseds_instIsDistribContactJoinSemilattice X) (fun a ↦ h (σ a))
    exact (satisfies_map h hbot htop_map hsup hle hc σ φ).mp hsat
  have hcjs_bnd : φ.ValidInCJS → φ.ValidInBoundedCJS (2 ^ φ.varCount + 1) :=
    fun h B _ _ _ _ hB _ σ ↦ h B hB σ
  have hbnd_ent : φ.ValidInBoundedCJS (2 ^ φ.varCount + 1) →
      PropForm.SemanticEntails (CjsAxioms α) φ := by
    intro hbnd v hv
    classical
    let B := TermQuotient v hv
    let V : Finset α := φ.varSet_finite.toFinset
    have hVcoe : (V : Set α) = φ.varSet := Set.Finite.coe_toFinset φ.varSet_finite
    have hVcard : V.card = φ.varCount := by rw [varCount, ← hVcoe, Set.ncard_coe_finset]
    let f : α → B := TermQuotient.quotientVar v hv
    let sCarrier : Set B :=
      {x : B | (∃ T ∈ V.powerset.erase ∅, x = T.sup f) ∨ x = ⊥ ∨ x = ⊤}
    let S : BoundedSupSubalgebra B :=
      { carrier := sCarrier
        bot_mem' := Or.inr (Or.inl rfl)
        top_mem' := Or.inr (Or.inr rfl)
        sup_mem' := by
          rintro x y (⟨T₁, hT₁, rfl⟩ | rfl | rfl) (⟨T₂, hT₂, rfl⟩ | rfl | rfl)
          · refine Or.inl ⟨T₁ ∪ T₂, Finset.mem_erase.mpr ⟨?_, ?_⟩, (Finset.sup_union).symm⟩
            · exact fun hne ↦ (Finset.mem_erase.mp hT₁).1 (Finset.union_eq_empty.mp hne).1
            · exact Finset.mem_powerset.mpr <| Finset.union_subset
                (Finset.mem_powerset.mp (Finset.mem_erase.mp hT₁).2)
                (Finset.mem_powerset.mp (Finset.mem_erase.mp hT₂).2)
          · exact Or.inl ⟨T₁, hT₁, sup_bot_eq _⟩
          · exact Or.inr (Or.inr (sup_top_eq _))
          · exact Or.inl ⟨T₂, hT₂, bot_sup_eq _⟩
          · exact Or.inr (Or.inl (bot_sup_eq _))
          · exact Or.inr (Or.inr (bot_sup_eq _))
          all_goals exact Or.inr (Or.inr (top_sup_eq _)) }
    let sFin : Finset B := (V.powerset.erase ∅).image (fun T ↦ T.sup f) ∪ {⊥, ⊤}
    have hmem_fin : ∀ x : S, (x : B) ∈ sFin := by
      rintro ⟨x, (⟨T, hT, rfl⟩ | rfl | rfl)⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hSfin : Finite S := Finite.of_injective (fun x : S ↦ (⟨x.1, hmem_fin x⟩ : sFin))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    let _ : Fintype S := Fintype.ofFinite S
    have hScard : Fintype.card S ≤ 2 ^ φ.varCount + 1 := by
      have h1 : Fintype.card S ≤ sFin.card := by
        simpa using Fintype.card_le_of_injective (fun x : S ↦ (⟨x.1, hmem_fin x⟩ : sFin))
          (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      have h2 : sFin.card ≤ (V.powerset.erase ∅).card + ({⊥, ⊤} : Finset B).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le le_rfl)
      have h3 : (V.powerset.erase ∅).card = 2 ^ V.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset V)),
          Finset.card_powerset]
      have h4 : ({⊥, ⊤} : Finset B).card ≤ 2 := Finset.card_le_two
      have hpow : 1 ≤ 2 ^ V.card := Nat.one_le_two_pow
      rw [← hVcard]; omega
    let σS : α → S := fun a ↦
      if ha : a ∈ V then ⟨f a, Or.inl ⟨{a}, Finset.mem_erase.mpr
        ⟨Finset.singleton_ne_empty a, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha)⟩,
        by simp⟩⟩
      else ⊥
    have hsatS := @hbnd S _ _ _ _ (BoundedSupSubalgebra.instIsContactJoinSemilattice S) hScard σS
    have hsatB : φ.Satisfies (fun a ↦ (σS a : B)) :=
      (satisfies_map ((↑) : S → B) S.coe_bot S.coe_top S.coe_sup
        (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ S.contact_coe_iff _ _) σS φ).mpr hsatS
    have hcongr : φ.Satisfies f := (satisfies_congr_varSet (fun a ha ↦ by
      have haV : a ∈ V := Finset.mem_coe.mp (hVcoe.symm ▸ ha)
      simp [σS, haV])).mp hsatB
    exact (TermQuotient.satisfies_quotientVar_iff v hv φ).mp hcongr
  tfae_have 1 ↔ 2 := h1_ent
  tfae_have 2 → 3 := hent_top
  tfae_have 3 → 4 := htop_dcjs
  tfae_have 4 → 5 := hdcjs_cjs
  tfae_have 5 → 6 := hcjs_bnd
  tfae_have 6 → 2 := hbnd_ent
  tfae_finish

end ContactFormula

end Completeness

/-! ### Finite-Model Decision Procedure and Decidability of `L` (Corollary 7.2) -/

section Decidability

namespace ContactFormula

section ComputableDecision

variable {α : Type u}

/-- Computable list of all `Finset (Fin w)` subsets. -/
def allFinsets (w : ℕ) : List (Finset (Fin w)) :=
  (List.finRange w).sublists.map List.toFinset

/-- Every `s : Finset (Fin w)` appears in `allFinsets w`. -/
lemma mem_allFinsets {w : ℕ} (s : Finset (Fin w)) : s ∈ allFinsets w := by
  rw [allFinsets, List.mem_map]
  refine ⟨(List.finRange w).filter (fun i ↦ i ∈ s),
    List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp

/-- Computable list of all `n`-element lists with entries in `carrier`. -/
def allAssignments {β : Type*} (carrier : List β) : ℕ → List (List β)
  | 0 => [[]]
  | n + 1 => carrier.flatMap fun x ↦ (allAssignments carrier n).map (x :: ·)

/-- Completeness characterization of `allAssignments carrier n`. -/
lemma mem_allAssignments {β : Type*} (carrier : List β) :
    ∀ {n : ℕ} {xs : List β}, xs ∈ allAssignments carrier n ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ carrier
  | 0, [] | 0, _ :: _ | _ + 1, [] => by simp [allAssignments]
  | n + 1, x :: xs => by
    simp only [allAssignments, List.mem_flatMap, List.mem_map, List.cons.injEq,
      List.length_cons, Nat.succ.injEq, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨_, hy, _, hts, rfl, rfl⟩ ↦
        have h := (mem_allAssignments carrier).mp hts; ⟨h.1, hy, h.2⟩,
      fun ⟨hlen, hx, hxs⟩ ↦ ⟨x, hx, xs, (mem_allAssignments carrier).mpr ⟨hlen, hxs⟩, rfl, rfl⟩⟩

/-- Variable assignment extracted from parallel lists `vars : List α` and `vals : List β`. -/
def lookupVal [DecidableEq α] {β : Type*} (default : β) : List α → List β → α → β
  | [], _, _ | _, [], _ => default
  | v :: vs, b :: bs, a => if a = v then b else lookupVal default vs bs a

/-- Range invariant for `lookupVal`: if `default` and every entry of `vals` lie in `carrier`, then
every output of `lookupVal default vars vals` lies in `carrier`. -/
lemma lookupVal_range [DecidableEq α] {β : Type*} {carrier : List β} (default : β)
    (hdef : default ∈ carrier) :
    ∀ (vars : List α) (vals : List β), (∀ b ∈ vals, b ∈ carrier) → ∀ a,
      lookupVal default vars vals a ∈ carrier
  | [], _, _, _ | _ :: _, [], _, _ => hdef
  | v :: vs, b :: bs, hvals, a => by
    dsimp [lookupVal]; split_ifs
    · exact hvals b List.mem_cons_self
    · exact lookupVal_range default hdef vs bs (fun x hx ↦ hvals x (List.mem_cons_of_mem b hx)) a

/-- Pointwise agreement of `lookupVal default vars (vars.map σ)` with `σ` on `a ∈ vars`. -/
lemma lookupVal_map [DecidableEq α] {β : Type*} (default : β) (σ : α → β) :
    ∀ (vars : List α) {a : α}, a ∈ vars → lookupVal default vars (vars.map σ) a = σ a
  | [], _, ha => False.elim (List.not_mem_nil ha)
  | v :: vs, a, ha => by
    change (if a = v then σ v else lookupVal default vs (vs.map σ) a) = σ a
    split_ifs with hav
    · exact congrArg σ hav.symm
    · exact lookupVal_map default σ vs ((List.mem_cons.mp ha).resolve_left hav)

/-- Computable term evaluation in `(Finset (Fin w), ∅, univ, ∪)`. -/
def evalTermFinset {w : ℕ} (σ : α → Finset (Fin w)) : ContactTerm α → Finset (Fin w)
  | .var a => σ a
  | .zero => ∅
  | .one => Finset.univ
  | .sup s t => evalTermFinset σ s ∪ evalTermFinset σ t

/-- Computable quantifier-free formula evaluation in `(Finset (Fin w), ⊆, ∪, overlap)`. -/
def evalFormulaFinset {w : ℕ} (σ : α → Finset (Fin w)) : ContactFormula α → Bool
  | .var (.le s t) => decide (evalTermFinset σ s ⊆ evalTermFinset σ t)
  | .var (.contact s t) => decide ((evalTermFinset σ s ∩ evalTermFinset σ t).Nonempty)
  | .bot => false
  | .imp φ ψ => !(evalFormulaFinset σ φ) || evalFormulaFinset σ ψ

/-- Computable quantifier-free formula evaluation in the one-element (`⊥ = ⊤`) model `Unit`. -/
def evalFormulaUnit : ContactFormula α → Bool
  | .var (.le _ _) => true
  | .var (.contact _ _) => false
  | .bot => false
  | .imp φ ψ => !(evalFormulaUnit φ) || evalFormulaUnit ψ

/-- Computable check that `S : List (Finset (Fin w))` has `≤ M` distinct elements, contains `∅`
and `Finset.univ`, and is closed under binary union `∪`. -/
def isValidSubalgebraList {w : ℕ} (M : ℕ) (S : List (Finset (Fin w))) : Bool :=
  S.dedup.length ≤ M && S.contains ∅ && S.contains Finset.univ &&
    S.all fun a ↦ S.all fun b ↦ S.contains (a ∪ b)

/-- Computable decision procedure for quantifier-free provability `LProves φ`: tests the
one-element model `Unit` and all bounded union-closed families of `Finset (Fin w)` (`1 ≤ w ≤ 2^M`,
size `≤ M = 2^n + 1`). -/
def decideLProves [DecidableEq α] (φ : ContactFormula α) : Bool :=
  let vars := φ.varsList.dedup
  let M := 2 ^ vars.length + 1
  evalFormulaUnit φ &&
    ((List.range (2 ^ M)).map (· + 1)).all fun w ↦
      (allFinsets w).sublists.all fun S ↦
        !isValidSubalgebraList M S ||
          (allAssignments S vars.length).all fun vals ↦
            evalFormulaFinset (lookupVal ∅ vars vals) φ

end ComputableDecision

section DecidabilityProof

private lemma evalFormulaUnit_eq_true_iff_satisfies {α : Type u} {B : Type v}
    [SemilatticeSup B] [BoundedOrder B] [ContactRel B] [IsContactJoinSemilattice B]
    [Subsingleton B] (σ : α → B) :
    ∀ φ : ContactFormula α, evalFormulaUnit φ = true ↔ φ.Satisfies σ
  | .var (.le s t) => by simp [evalFormulaUnit, Subsingleton.elim (s.eval σ) (t.eval σ)]
  | .var (.contact s t) => by
    simp only [evalFormulaUnit, satisfies_var, ContactAtom.holds_contact, Bool.false_eq_true,
      false_iff]
    rw [Subsingleton.elim (s.eval σ) (⊥ : B)]
    exact IsContactJoinSemilattice.not_contact_bot_left (t.eval σ)
  | .bot => by simp [evalFormulaUnit]
  | .imp φ ψ => by
    rw [evalFormulaUnit, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      satisfies_imp, evalFormulaUnit_eq_true_iff_satisfies σ φ,
      evalFormulaUnit_eq_true_iff_satisfies σ ψ]
    exact imp_iff_not_or.symm

private lemma coe_evalTermFinset {α : Type u} {w : ℕ} (σ : α → Finset (Fin w)) :
    ∀ t : ContactTerm α, (evalTermFinset σ t : Set (Fin w)) =
      t.eval (fun a ↦ (σ a : Set (Fin w)))
  | .var _ => rfl
  | .zero => by simp [evalTermFinset]
  | .one => by simp [evalTermFinset]
  | .sup s t => by
    simp only [evalTermFinset, Finset.coe_union, ContactTerm.eval_sup,
      coe_evalTermFinset σ s, coe_evalTermFinset σ t]

private lemma evalFormulaFinset_eq_true_iff_satisfies {α : Type u} {w : ℕ}
    (σ : α → Finset (Fin w)) :
    ∀ φ : ContactFormula α, evalFormulaFinset σ φ = true ↔
      @ContactFormula.Satisfies α (Set (Fin w)) _ _ (ContactRel.overlap (Fin w))
        (fun a ↦ (σ a : Set (Fin w))) φ
  | .var (.le s t) => by
    simp only [evalFormulaFinset, decide_eq_true_eq, satisfies_var, ContactAtom.holds_le,
      ← coe_evalTermFinset]
    exact Finset.coe_subset.symm
  | .var (.contact s t) => by
    simp only [evalFormulaFinset, decide_eq_true_eq, satisfies_var, ContactAtom.holds_contact,
      ← coe_evalTermFinset]
    change (evalTermFinset σ s ∩ evalTermFinset σ t).Nonempty ↔
      ((evalTermFinset σ s : Set (Fin w)) ∩ (evalTermFinset σ t : Set (Fin w))).Nonempty
    rw [← Finset.coe_inter, Finset.coe_nonempty]
  | .bot => by simp [evalFormulaFinset]
  | .imp φ ψ => by
    let _ := ContactRel.overlap (Fin w)
    rw [evalFormulaFinset, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      satisfies_imp, evalFormulaFinset_eq_true_iff_satisfies σ φ,
      evalFormulaFinset_eq_true_iff_satisfies σ ψ]
    exact imp_iff_not_or.symm

private def listBoundedSupSubalgebra {w : ℕ} (S : List (Finset (Fin w)))
    (hbot : (∅ : Finset (Fin w)) ∈ S) (htop : Finset.univ ∈ S)
    (hsup : ∀ a ∈ S, ∀ b ∈ S, a ∪ b ∈ S) : BoundedSupSubalgebra (Set (Fin w)) where
  carrier := {s : Set (Fin w) | ∃ t ∈ S, (t : Set (Fin w)) = s}
  bot_mem' := ⟨∅, hbot, by simp⟩
  top_mem' := ⟨Finset.univ, htop, by simp⟩
  sup_mem' := by
    rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
    exact ⟨t₁ ∪ t₂, hsup t₁ ht₁ t₂ ht₂, by push_cast; rfl⟩

private lemma satisfies_of_validInBoundedCJS_ulift {α : Type u} {B : Type} [Fintype B]
    [SemilatticeSup B] [BoundedOrder B] [ContactRel B] (hB : IsContactJoinSemilattice B)
    {M : ℕ} {φ : ContactFormula α} (hφ : φ.ValidInBoundedCJS M)
    (hcard : Fintype.card B ≤ M) (σ : α → B) : φ.Satisfies σ := by
  let _ := hB
  let _ : ContactRel (ULift.{u} B) := ⟨fun x y ↦ ContactRel.contact x.down y.down⟩
  have hcjs := IsContactJoinSemilattice.of_orderIso
    (⟨Equiv.ulift.symm, Iff.rfl⟩ : B ≃o ULift.{u} B) (fun _ _ ↦ Iff.rfl)
  have hcard' : Fintype.card (ULift.{u} B) ≤ M := by rwa [Fintype.card_congr Equiv.ulift]
  exact (satisfies_map ULift.up rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl)
    (fun _ _ ↦ Iff.rfl) σ φ).mp (hφ (ULift.{u} B) hcjs hcard' fun a ↦ ⟨σ a⟩)

/-- `decideLProves φ = true` if and only if `φ` is provable in `L` (`LProves φ`). -/
theorem decideLProves_eq_true_iff {α : Type u} [DecidableEq α] (φ : ContactFormula α) :
    decideLProves φ = true ↔ LProves φ := by
  classical
  have hcomplete : LProves φ ↔ φ.ValidInBoundedCJS (2 ^ φ.varCount + 1) :=
    (completeness_tfae φ).out 1 6
  rw [hcomplete]
  set vars := φ.varsList.dedup
  set M := 2 ^ vars.length + 1
  have hMeq : M = 2 ^ φ.varCount + 1 := by simp [M, vars, dedup_varsList_length]
  rw [← hMeq]
  constructor
  · intro hdec B _ _ _ _ hB hcard σ
    have hdec' := hdec
    dsimp only [decideLProves] at hdec'
    rw [Bool.and_eq_true, List.all_eq_true] at hdec'
    rcases hdec' with ⟨hunit, hmodels⟩
    by_cases hsub : Subsingleton B
    · exact (evalFormulaUnit_eq_true_iff_satisfies σ φ).mp hunit
    · have hnt : Nontrivial B := not_subsingleton_iff_nontrivial.mp hsub
      have hne : Nonempty (ContactClan B) :=
        (@IsContactJoinSemilattice.nonempty_contactClan_iff_nontrivial B _ _ _ hB).mpr hnt
      let f : ContactClan B → Finset B := fun Γ ↦ Finset.univ.filter fun b : B ↦ b ∈ Γ
      have hf_inj : Function.Injective f := fun Γ₁ Γ₂ h ↦ SetLike.ext fun b ↦ by
        simpa [f] using Finset.ext_iff.mp h b
      have hfinClan : Finite (ContactClan B) := Finite.of_injective f hf_inj
      let _ : Fintype (ContactClan B) := Fintype.ofFinite (ContactClan B)
      let w := Fintype.card (ContactClan B)
      have hw_pos : 1 ≤ w := Nat.succ_le_of_lt Fintype.card_pos
      have hw_le : w ≤ 2 ^ M := calc
        w ≤ Fintype.card (Finset B) := Fintype.card_le_of_injective f hf_inj
        _ = 2 ^ Fintype.card B := Fintype.card_finset
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hcard
      have hw_mem : w ∈ (List.range (2 ^ M)).map (· + 1) :=
        List.mem_map.mpr ⟨w - 1, List.mem_range.mpr (by omega), by omega⟩
      let e : ContactClan B ≃ Fin w := Fintype.equivFin (ContactClan B)
      let emb : B → Finset (Fin w) := fun b ↦ Finset.univ.filter fun i : Fin w ↦ b ∈ e.symm i
      have hemb_bot : emb ⊥ = ∅ := by ext i; simp [emb]
      have hemb_top : emb ⊤ = Finset.univ := by ext i; simp [emb]
      have hemb_sup : ∀ a b : B, emb (a ⊔ b) = emb a ∪ emb b := fun a b ↦ by ext i; simp [emb]
      have hemb_le : ∀ a b : B, emb a ⊆ emb b ↔ a ≤ b := fun a b ↦ by
        rw [← @IsContactJoinSemilattice.clanEmbedding_le_iff B _ _ _ hB a b]
        refine ⟨fun h Γ (hΓa : a ∈ Γ) ↦ ?_, fun h i hi ↦ ?_⟩
        · have h' := h (by simp only [emb, Finset.mem_filter, Finset.mem_univ,
            Equiv.symm_apply_apply, true_and]; exact hΓa : e Γ ∈ emb a)
          simpa [emb] using h'
        · simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h hi
      have hemb_contact : ∀ a b : B, (emb a ∩ emb b).Nonempty ↔ ContactRel.contact a b :=
        fun a b ↦ by
        rw [← @IsContactJoinSemilattice.clanEmbedding_contact_iff B _ _ _ hB a b]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨Γ, haΓ, hbΓ⟩ ↦ ⟨e Γ, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; exact haΓ⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; exact hbΓ⟩⟩⟩⟩
        simp only [Finset.mem_inter, emb, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨e.symm i, hi.1, hi.2⟩
      let S : List (Finset (Fin w)) :=
        (allFinsets w).filter fun s ↦ decide (∃ b : B, emb b = s)
      have hS_sub : S ∈ (allFinsets w).sublists := List.mem_sublists.mpr List.filter_sublist
      have hS_mem : ∀ s : Finset (Fin w), s ∈ S ↔ ∃ b : B, emb b = s := fun s ↦ by
        simp only [S, List.mem_filter, decide_eq_true_eq, mem_allFinsets s, true_and]
      have hS_valid : isValidSubalgebraList M S = true := by
        simp only [isValidSubalgebraList, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_iff_mem, List.all_eq_true]
        refine ⟨⟨⟨?_, (hS_mem _).mpr ⟨⊥, hemb_bot⟩⟩, (hS_mem _).mpr ⟨⊤, hemb_top⟩⟩, ?_⟩
        · have himg : S.toFinset ⊆ Finset.univ.image emb := fun s hs ↦ by
            obtain ⟨b, rfl⟩ := (hS_mem s).mp (List.mem_toFinset.mp hs)
            exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
          have hcardS : S.toFinset.card ≤ Fintype.card B :=
            (Finset.card_le_card himg).trans Finset.card_image_le
          rw [List.card_toFinset] at hcardS; exact hcardS.trans hcard
        · rintro a ha b hb; obtain ⟨x, rfl⟩ := (hS_mem a).mp ha; obtain ⟨y, rfl⟩ := (hS_mem b).mp hb
          exact (hS_mem _).mpr ⟨x ⊔ y, hemb_sup x y⟩
      let vals : List (Finset (Fin w)) := vars.map (fun a ↦ emb (σ a))
      have hvals_mem : vals ∈ allAssignments S vars.length :=
        (mem_allAssignments S).mpr ⟨List.length_map _, fun s hs ↦ by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs; exact (hS_mem _).mpr ⟨σ a, rfl⟩⟩
      have hforS := List.all_eq_true.mp (hmodels w hw_mem) S hS_sub
      rw [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at hforS
      change isValidSubalgebraList M S = false ∨ _ at hforS
      have hsatSet := (evalFormulaFinset_eq_true_iff_satisfies (lookupVal ∅ vars vals) φ).mp
        (hforS.resolve_left (by simp [hS_valid]) vals hvals_mem)
      have hlookup : ∀ a ∈ φ.varSet,
          (lookupVal (β := Finset (Fin w)) ∅ vars vals a : Set (Fin w)) =
            (emb (σ a) : Set (Fin w)) := fun a ha ↦ by
        have ha_vars : a ∈ vars := List.mem_dedup.mpr (by
          rw [← toFinset_varsList_coe φ] at ha
          simpa [List.mem_toFinset] using Finset.mem_coe.mp ha)
        exact congrArg (fun s : Finset (Fin w) ↦ (s : Set (Fin w))) (by
          dsimp only [vals]; rw [lookupVal_map ∅ (fun x ↦ emb (σ x)) vars ha_vars])
      have hsatCongr : @ContactFormula.Satisfies α (Set (Fin w)) _ _ (ContactRel.overlap (Fin w))
          (fun a ↦ (emb (σ a) : Set (Fin w))) φ :=
        (@satisfies_congr_varSet α (Set (Fin w)) _ _ (ContactRel.overlap (Fin w))
          (fun a ↦ (lookupVal (β := Finset (Fin w)) ∅ vars vals a : Set (Fin w)))
          (fun a ↦ (emb (σ a) : Set (Fin w))) φ hlookup).mp hsatSet
      exact (@satisfies_map α B (Set (Fin w)) _ _ _ _ _ (ContactRel.overlap (Fin w))
        (fun b ↦ (emb b : Set (Fin w))) (by simp [hemb_bot]) (by simp [hemb_top])
        (fun x y ↦ by simp [hemb_sup]) (fun x y ↦ by rw [Finset.coe_subset, hemb_le x y])
        (fun x y ↦ by
          change ((emb x : Set (Fin w)) ∩ (emb y : Set (Fin w))).Nonempty ↔
            ContactRel.contact x y
          rw [← Finset.coe_inter, Finset.coe_nonempty, hemb_contact x y]) σ φ).mp hsatCongr
  · intro hbnd
    dsimp only [decideLProves]; rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun w _ ↦ List.all_eq_true.mpr fun S _ ↦ ?_⟩
    · let _ := punit_instContactRel
      let _ := punit_isContactJoinSemilattice
      have hcardP : Fintype.card PUnit ≤ M :=
        hMeq.symm ▸ by rw [Fintype.card_punit]; exact Nat.le_add_left 1 _
      have hsatP := satisfies_of_validInBoundedCJS_ulift punit_isContactJoinSemilattice
        hbnd hcardP (fun _ : α ↦ PUnit.unit)
      exact (evalFormulaUnit_eq_true_iff_satisfies (fun _ : α ↦ PUnit.unit) φ).mpr hsatP
    · rw [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true]
      by_cases hS : isValidSubalgebraList M S = true
      · refine Or.inr fun vals hvals ↦ ?_
        have hS' := hS
        simp only [isValidSubalgebraList, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_iff_mem, List.all_eq_true] at hS'
        rcases hS' with ⟨⟨⟨hlen, hbot⟩, htop⟩, hsup⟩
        let sub := listBoundedSupSubalgebra S hbot htop hsup
        let _ : ContactRel sub := sub.contactRelOverlap
        let surj : S.toFinset → sub :=
          fun t ↦ ⟨(t.1 : Set (Fin w)), t.1, List.mem_toFinset.mp t.2, rfl⟩
        have hsurj : Function.Surjective surj := by
          rintro ⟨_, t, ht, rfl⟩; exact ⟨⟨t, List.mem_toFinset.mpr ht⟩, rfl⟩
        let _ : Fintype sub := @Fintype.ofFinite sub (Finite.of_surjective surj hsurj)
        have hcard_sub : Fintype.card sub ≤ M := calc
          Fintype.card sub ≤ Fintype.card S.toFinset := Fintype.card_le_of_surjective surj hsurj
          _ = S.dedup.length := by rw [Fintype.card_coe, List.card_toFinset]
          _ ≤ M := hlen
        obtain ⟨_, hvals_mem⟩ := (mem_allAssignments S).mp hvals
        let valOf : α → sub := fun a ↦ let s := lookupVal ∅ vars vals a
          ⟨(s : Set (Fin w)), s, lookupVal_range ∅ hbot vars vals hvals_mem a, rfl⟩
        have hsat_sub := satisfies_of_validInBoundedCJS_ulift sub.isContactJoinSemilattice_overlap
          hbnd hcard_sub valOf
        have hsat_set : @ContactFormula.Satisfies α (Set (Fin w)) _ _ (ContactRel.overlap (Fin w))
            (fun a ↦ (lookupVal (β := Finset (Fin w)) ∅ vars vals a : Set (Fin w))) φ :=
          (@satisfies_map α sub (Set (Fin w)) _ _ _ _ _ (ContactRel.overlap (Fin w))
            (fun x ↦ (x : Set (Fin w))) sub.coe_bot sub.coe_top sub.coe_sup
            (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) valOf φ).mpr hsat_sub
        exact (evalFormulaFinset_eq_true_iff_satisfies (lookupVal ∅ vars vals) φ).mpr hsat_set
      · exact Or.inl (Bool.eq_false_iff.mpr hS)

/-- Computable `DecidablePred` for quantifier-free provability in logic `L`. -/
@[instance_reducible]
def decidableLProves {α : Type u} [DecidableEq α] : DecidablePred (LProves (α := α)) :=
  fun φ ↦ decidable_of_iff (decideLProves φ = true) (decideLProves_eq_true_iff φ)

/-! ### Positive and Negative Witnesses for `LProves` -/

/-- Positive witness: `p₀ ≤ p₀ ⊔ p₁` is provable in `L`. -/
theorem lProves_le_sup_witness :
    LProves (.var (.le (.var (0 : Fin 2)) (.sup (.var 0) (.var 1)))) :=
  ⟨.ax (.ax5 (.var 0) (.var 1))⟩

/-- Negative witness: `p₀ C p₁` is not provable in `L`, refuted in the two-element CJS `Bool`. -/
theorem not_lProves_contact_witness :
    ¬ LProves (.var (.contact (.var (0 : Fin 2)) (.var 1))) := by
  intro h
  let _ := bool_instContactRel
  let _ := bool_isContactJoinSemilattice
  have hsat := h.satisfies_of_cjs (B := Bool) (fun _ ↦ false)
  change (false = true ∧ false = true) at hsat
  exact Bool.false_ne_true hsat.1

/-- Negative witness: `¬(1 ≤ 0)` is not provable in `L`, refuted in the one-element CJS
`PUnit` (showing why `0 ≠ 1` is absent from `L` and CJS). -/
theorem not_lProves_neg_one_le_zero :
    ¬ LProves (PropForm.var (.le (.one : ContactTerm ℕ) .zero)).neg := by
  intro h
  let _ := punit_instContactRel.{0}
  let _ := punit_isContactJoinSemilattice.{0}
  have hsat := h.satisfies_of_cjs (B := Unit) (fun _ ↦ ())
  simp at hsat

end DecidabilityProof

end ContactFormula

end Decidability

end Papers.arxiv_2012_00148
