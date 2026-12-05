module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Miquel, "Implicative algebras II:
   completeness w.r.t. Set-based triposes", arXiv:2011.09085v1, https://arxiv.org/abs/2011.09085v1.
   Original paper copyright (c) 2020 Alexandre Miquel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09085.Adjunctions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Anatomy of a Set-Based Tripos

Formalizes Sections 2.1–2.4 of Alexandre Miquel, *Implicative algebras II: completeness w.r.t.
Set-based triposes* (`arXiv:2011.09085v1`), under standard Lean axioms.

## Main declarations

- **Generic predicate and decoding (`anatomy.tex`, §2.1, lines 6–95)**:
  `decode`, `constCode`, `unitCode`, `constCode_eq_unitCode_comp_termMap`, `decode_comp`,
  `isGenericPredicate_reindex_of_hasRightInverse`, `isGenericPredicate_reindex_of_surjective`,
  `exists_conversion_maps_of_isGenericPredicate`.
- **Connective and unit codes on `Σ` (`anatomy.tex`, §2.2, lines 97–178)**:
  `dand`, `dor`, `dimp`, `decode_dand`, `decode_dor`, `decode_dimp`, `connSigma`, `dbot`,
  `dtop`, `decode_const_dbot`, `decode_const_dtop`, `unitSigma`.
- **Quantifier codes on `Σ` (`anatomy.tex`, §2.3, lines 179–269)**:
  `MemRel`, `memFst`, `memSnd`, `dbigvee`, `dbigwedge`, `decode_dbigvee_fiber`,
  `decode_dbigwedge_fiber`, `quantSigma`.
- **The pseudo-filter `Φ` and non-Heyting code witness (`anatomy.tex`, §2.4, lines 270–360)**:
  `pseudoFilter`, `orderPhi`, `le_iff_mem_pseudoFilter`,
  `exists_non_idempotent_codes`.
-/

public section

namespace Papers.arxiv_2011_09085

universe u

open CategoryTheory Opposite

/-! ### The Generic Predicate and Decoding -/

/-- Decoding map `⟦_⟧_X : Σ^X → P(X)` sending `σ : X → Sigma` to `P(σ)(tr)`. -/
def decode (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {Sigma X : Type u}
    (tr : P.obj (op Sigma)) (σ : X → Sigma) : P.obj (op X) := SetTripos.reindex P σ tr

/-- Definitional unfolding of `decode`. -/
theorem decode_def (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {Sigma X : Type u}
    (tr : P.obj (op Sigma)) (σ : X → Sigma) :
    decode P tr σ = SetTripos.reindex P σ tr := by rfl

@[simp, grind =]
theorem decode_id (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {Sigma : Type u} (tr : P.obj (op Sigma)) :
    decode P tr (id : Sigma → Sigma) = tr := by rw [decode_def, SetTripos.reindex_id]

/-- Surjectivity of `decode P tr` on every fiber `X` when `tr` is a generic predicate. -/
theorem surjective_decode {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} {Sigma : Type u}
    {tr : P.obj (op Sigma)} (htr : SetTripos.IsGenericPredicate P tr) (X : Type u) :
    Function.Surjective (decode P tr (X := X)) := htr X

/-- Constant code `(ξ)_{x ∈ X} : X → Sigma` with value `ξ`. -/
def constCode (X : Type u) {Sigma : Type u} (ξ : Sigma) : X → Sigma := fun _ ↦ ξ

/-- Definitional unfolding of `constCode`. -/
theorem constCode_def (X : Type u) {Sigma : Type u} (ξ : Sigma) :
    constCode X ξ = fun _ ↦ ξ := by rfl

@[simp, grind =]
theorem constCode_apply (X : Type u) {Sigma : Type u} (ξ : Sigma) (x : X) :
    constCode X ξ x = ξ := by rfl

@[simp, grind =]
theorem constCode_comp {X Y Sigma : Type u} (ξ : Sigma) (f : X → Y) :
    constCode Y ξ ∘ f = constCode X ξ := by rfl

/-- Singleton constant code `(ξ)_{_ ∈ 1} : 1 → Sigma` indexed by `PUnit.{u + 1}`. -/
def unitCode {Sigma : Type u} (ξ : Sigma) : PUnit.{u + 1} → Sigma := fun _ ↦ ξ

/-- Definitional unfolding of `unitCode`. -/
theorem unitCode_def {Sigma : Type u} (ξ : Sigma) : unitCode ξ = fun _ ↦ ξ := by rfl

@[simp, grind =]
theorem unitCode_apply {Sigma : Type u} (ξ : Sigma) (u : PUnit.{u + 1}) :
    unitCode ξ u = ξ := by rfl

/-- Every function out of `PUnit.{u + 1}` equals `unitCode` at `PUnit.unit`. -/
theorem eq_unitCode {Sigma : Type u} (f : PUnit.{u + 1} → Sigma) :
    f = unitCode (f PUnit.unit) := by ext ⟨⟩; rfl

/-- Factoring `constCode X ξ` through `unitCode ξ` and `termMap X : X → 1`. -/
theorem constCode_eq_unitCode_comp_termMap (X : Type u) {Sigma : Type u} (ξ : Sigma) :
    constCode X ξ = unitCode ξ ∘ termMap X := by rfl

/-- Naturality of decoding `⟦_⟧_X` in `X`: `⟦σ ∘ f⟧_X = P(f)(⟦σ⟧_Y)`. -/
@[simp, grind =]
theorem decode_comp (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {Sigma X Y : Type u}
    (tr : P.obj (op Sigma)) (f : X → Y) (σ : Y → Sigma) :
    decode P tr (σ ∘ f) = SetTripos.reindex P f (decode P tr σ) := by
  rw [decode_def, decode_def, SetTripos.reindex_comp]

/-- Decoding `constCode X ξ` equals reindexing `⟦ξ⟧_{_ ∈ 1}` along `1_X : X → 1`. -/
theorem decode_constCode (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {Sigma : Type u}
    (tr : P.obj (op Sigma)) (X : Type u) (ξ : Sigma) :
    decode P tr (constCode X ξ) =
      SetTripos.reindex P (termMap X) (decode P tr (unitCode ξ)) := by
  rw [constCode_eq_unitCode_comp_termMap, decode_comp]

/-- If `tr ∈ P(Sigma)` is a generic predicate and `h : Sigma' → Sigma` has a right inverse, then
`P(h)(tr) ∈ P(Sigma')` is also a generic predicate. -/
theorem isGenericPredicate_reindex_of_hasRightInverse {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}}
    {Sigma Sigma' : Type u} {tr : P.obj (op Sigma)} (htr : SetTripos.IsGenericPredicate P tr)
    {h : Sigma' → Sigma} (hh : Function.HasRightInverse h) :
    SetTripos.IsGenericPredicate P (SetTripos.reindex P h tr) := by
  obtain ⟨h', hh'⟩ := hh
  intro X p
  obtain ⟨σ, hσ⟩ := htr X p
  refine ⟨h' ∘ σ, ?_⟩
  have hcomp : h ∘ (h' ∘ σ) = σ := by ext x; exact hh' (σ x)
  change SetTripos.reindex P (h' ∘ σ) (SetTripos.reindex P h tr) = p
  rw [← SetTripos.reindex_comp, hcomp]; exact hσ

/-- If `tr ∈ P(Sigma)` is a generic predicate and `h : Sigma' → Sigma` is surjective, then
`P(h)(tr) ∈ P(Sigma')` is also a generic predicate. -/
theorem isGenericPredicate_reindex_of_surjective {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}}
    {Sigma Sigma' : Type u} {tr : P.obj (op Sigma)} (htr : SetTripos.IsGenericPredicate P tr)
    {h : Sigma' → Sigma} (hh : Function.Surjective h) :
    SetTripos.IsGenericPredicate P (SetTripos.reindex P h tr) :=
  isGenericPredicate_reindex_of_hasRightInverse htr hh.hasRightInverse

/-- Any two generic predicates `tr ∈ P(Sigma)` and `tr' ∈ P(Sigma')` of the same functor `P`
admit conversion maps `h : Sigma' → Sigma` and `h' : Sigma → Sigma'` with `tr' = P(h)(tr)` and
`tr = P(h')(tr')`. -/
theorem exists_conversion_maps_of_isGenericPredicate {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}}
    {Sigma Sigma' : Type u} {tr : P.obj (op Sigma)} {tr' : P.obj (op Sigma')}
    (htr : SetTripos.IsGenericPredicate P tr) (htr' : SetTripos.IsGenericPredicate P tr') :
    ∃ (h : Sigma' → Sigma) (h' : Sigma → Sigma'),
      tr' = SetTripos.reindex P h tr ∧ tr = SetTripos.reindex P h' tr' := by
  obtain ⟨h, hh⟩ := htr Sigma' tr'; obtain ⟨h', hh'⟩ := htr' Sigma tr
  exact ⟨h, h', hh.symm, hh'.symm⟩

/-! ### Defining Connectives and Units on `Σ` -/

section Connectives

variable {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} {Sigma : Type u} {tr : P.obj (op Sigma)}

/-- Chosen conjunction code `(ḋ∧) : Sigma → Sigma → Sigma`. -/
noncomputable def dand (htr : SetTripos.IsGenericPredicate P tr) : Sigma → Sigma → Sigma :=
  Function.curry
    (htr (Sigma × Sigma) (decode P tr Prod.fst ⊓ decode P tr Prod.snd)).choose

/-- Definitional unfolding of `dand`. -/
theorem dand_def (htr : SetTripos.IsGenericPredicate P tr) :
    dand htr = Function.curry
      (htr (Sigma × Sigma) (decode P tr Prod.fst ⊓ decode P tr Prod.snd)).choose := by rfl

/-- Chosen disjunction code `(ḋ∨) : Sigma → Sigma → Sigma`. -/
noncomputable def dor (htr : SetTripos.IsGenericPredicate P tr) : Sigma → Sigma → Sigma :=
  Function.curry
    (htr (Sigma × Sigma) (decode P tr Prod.fst ⊔ decode P tr Prod.snd)).choose

/-- Definitional unfolding of `dor`. -/
theorem dor_def (htr : SetTripos.IsGenericPredicate P tr) :
    dor htr = Function.curry
      (htr (Sigma × Sigma) (decode P tr Prod.fst ⊔ decode P tr Prod.snd)).choose := by rfl

/-- Chosen implication code `(ḋ→) : Sigma → Sigma → Sigma`. -/
noncomputable def dimp (htr : SetTripos.IsGenericPredicate P tr) : Sigma → Sigma → Sigma :=
  Function.curry
    (htr (Sigma × Sigma) (decode P tr Prod.fst ⇨ decode P tr Prod.snd)).choose

/-- Definitional unfolding of `dimp`. -/
theorem dimp_def (htr : SetTripos.IsGenericPredicate P tr) :
    dimp htr = Function.curry
      (htr (Sigma × Sigma) (decode P tr Prod.fst ⇨ decode P tr Prod.snd)).choose := by rfl

@[simp, grind =]
theorem decode_dand_uncurry (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (Function.uncurry (dand htr)) =
      decode P tr Prod.fst ⊓ decode P tr Prod.snd := by
  rw [dand_def, Function.uncurry_curry]
  exact (htr (Sigma × Sigma) (decode P tr Prod.fst ⊓ decode P tr Prod.snd)).choose_spec

@[simp, grind =]
theorem decode_dor_uncurry (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (Function.uncurry (dor htr)) =
      decode P tr Prod.fst ⊔ decode P tr Prod.snd := by
  rw [dor_def, Function.uncurry_curry]
  exact (htr (Sigma × Sigma) (decode P tr Prod.fst ⊔ decode P tr Prod.snd)).choose_spec

@[simp, grind =]
theorem decode_dimp_uncurry (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (Function.uncurry (dimp htr)) =
      decode P tr Prod.fst ⇨ decode P tr Prod.snd := by
  rw [dimp_def, Function.uncurry_curry]
  exact (htr (Sigma × Sigma) (decode P tr Prod.fst ⇨ decode P tr Prod.snd)).choose_spec

/-- Pointwise conjunction of codes decodes to fiberwise meet:
`⟦σ_x ḋ∧ τ_x⟧_{x ∈ X} = ⟦σ⟧_X ⊓ ⟦τ⟧_X`. -/
@[simp]
theorem decode_dand {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ τ : X → Sigma) :
    decode P tr (fun x ↦ dand htr (σ x) (τ x)) = decode P tr σ ⊓ decode P tr τ := by
  have hpair : (fun x ↦ dand htr (σ x) (τ x)) = Function.uncurry (dand htr) ∘ prodPair σ τ := by
    ext x; simp
  calc decode P tr (fun x ↦ dand htr (σ x) (τ x))
    _ = decode P tr (Function.uncurry (dand htr) ∘ prodPair σ τ) := by rw [hpair]
    _ = SetTripos.reindex P (prodPair σ τ) (decode P tr (Function.uncurry (dand htr))) :=
          decode_comp P tr (prodPair σ τ) (Function.uncurry (dand htr))
    _ = SetTripos.reindex P (prodPair σ τ) (decode P tr Prod.fst ⊓ decode P tr Prod.snd) := by
          rw [decode_dand_uncurry]
    _ = SetTripos.reindex P (prodPair σ τ) (decode P tr Prod.fst) ⊓
          SetTripos.reindex P (prodPair σ τ) (decode P tr Prod.snd) :=
          map_inf (SetTripos.reindex P (prodPair σ τ)) _ _
    _ = decode P tr (Prod.fst ∘ prodPair σ τ) ⊓ decode P tr (Prod.snd ∘ prodPair σ τ) := by
          rw [← decode_comp, ← decode_comp]
    _ = decode P tr σ ⊓ decode P tr τ := by rw [fst_comp_prodPair, snd_comp_prodPair]

/-- Pointwise disjunction of codes decodes to fiberwise join:
`⟦σ_x ḋ∨ τ_x⟧_{x ∈ X} = ⟦σ⟧_X ⊔ ⟦τ⟧_X`. -/
@[simp]
theorem decode_dor {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ τ : X → Sigma) :
    decode P tr (fun x ↦ dor htr (σ x) (τ x)) = decode P tr σ ⊔ decode P tr τ := by
  have hpair : (fun x ↦ dor htr (σ x) (τ x)) = Function.uncurry (dor htr) ∘ prodPair σ τ := by
    ext x; simp
  calc decode P tr (fun x ↦ dor htr (σ x) (τ x))
    _ = decode P tr (Function.uncurry (dor htr) ∘ prodPair σ τ) := by rw [hpair]
    _ = SetTripos.reindex P (prodPair σ τ) (decode P tr (Function.uncurry (dor htr))) :=
          decode_comp P tr (prodPair σ τ) (Function.uncurry (dor htr))
    _ = SetTripos.reindex P (prodPair σ τ) (decode P tr Prod.fst ⊔ decode P tr Prod.snd) := by
          rw [decode_dor_uncurry]
    _ = SetTripos.reindex P (prodPair σ τ) (decode P tr Prod.fst) ⊔
          SetTripos.reindex P (prodPair σ τ) (decode P tr Prod.snd) :=
          map_sup (SetTripos.reindex P (prodPair σ τ)) _ _
    _ = decode P tr (Prod.fst ∘ prodPair σ τ) ⊔ decode P tr (Prod.snd ∘ prodPair σ τ) := by
          rw [← decode_comp, ← decode_comp]
    _ = decode P tr σ ⊔ decode P tr τ := by rw [fst_comp_prodPair, snd_comp_prodPair]

/-- Pointwise implication of codes decodes to fiberwise Heyting implication:
`⟦σ_x ḋ→ τ_x⟧_{x ∈ X} = ⟦σ⟧_X ⇨ ⟦τ⟧_X`. -/
@[simp]
theorem decode_dimp {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ τ : X → Sigma) :
    decode P tr (fun x ↦ dimp htr (σ x) (τ x)) = decode P tr σ ⇨ decode P tr τ := by
  have hpair : (fun x ↦ dimp htr (σ x) (τ x)) = Function.uncurry (dimp htr) ∘ prodPair σ τ := by
    ext x; simp
  calc decode P tr (fun x ↦ dimp htr (σ x) (τ x))
    _ = decode P tr (Function.uncurry (dimp htr) ∘ prodPair σ τ) := by rw [hpair]
    _ = SetTripos.reindex P (prodPair σ τ) (decode P tr (Function.uncurry (dimp htr))) :=
          decode_comp P tr (prodPair σ τ) (Function.uncurry (dimp htr))
    _ = SetTripos.reindex P (prodPair σ τ) (decode P tr Prod.fst ⇨ decode P tr Prod.snd) := by
          rw [decode_dimp_uncurry]
    _ = SetTripos.reindex P (prodPair σ τ) (decode P tr Prod.fst) ⇨
          SetTripos.reindex P (prodPair σ τ) (decode P tr Prod.snd) :=
          map_himp (SetTripos.reindex P (prodPair σ τ)) _ _
    _ = decode P tr (Prod.fst ∘ prodPair σ τ) ⇨ decode P tr (Prod.snd ∘ prodPair σ τ) := by
          rw [← decode_comp, ← decode_comp]
    _ = decode P tr σ ⇨ decode P tr τ := by rw [fst_comp_prodPair, snd_comp_prodPair]

/-- Pointwise `ḋ∧`, `ḋ∨`, and `ḋ→` on `Sigma^X` represent `⊓`, `⊔`, and `⇨` in `P(X)`. -/
theorem connSigma {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ τ : X → Sigma) :
    decode P tr (fun x ↦ dand htr (σ x) (τ x)) = decode P tr σ ⊓ decode P tr τ ∧
      decode P tr (fun x ↦ dor htr (σ x) (τ x)) = decode P tr σ ⊔ decode P tr τ ∧
      decode P tr (fun x ↦ dimp htr (σ x) (τ x)) = decode P tr σ ⇨ decode P tr τ :=
  ⟨decode_dand htr σ τ, decode_dor htr σ τ, decode_dimp htr σ τ⟩

/-- Chosen bottom code `ḋ⊥ ∈ Sigma`. -/
noncomputable def dbot (htr : SetTripos.IsGenericPredicate P tr) : Sigma :=
  (htr PUnit.{u + 1} ⊥).choose PUnit.unit

/-- Definitional unfolding of `dbot`. -/
theorem dbot_def (htr : SetTripos.IsGenericPredicate P tr) :
    dbot htr = (htr PUnit.{u + 1} ⊥).choose PUnit.unit := by rfl

/-- Chosen top code `ḋ⊤ ∈ Sigma`. -/
noncomputable def dtop (htr : SetTripos.IsGenericPredicate P tr) : Sigma :=
  (htr PUnit.{u + 1} ⊤).choose PUnit.unit

/-- Definitional unfolding of `dtop`. -/
theorem dtop_def (htr : SetTripos.IsGenericPredicate P tr) :
    dtop htr = (htr PUnit.{u + 1} ⊤).choose PUnit.unit := by rfl

@[simp, grind =]
theorem decode_unitCode_dbot (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (unitCode (dbot htr)) = ⊥ := by
  rw [dbot_def, ← eq_unitCode (htr PUnit.{u + 1} ⊥).choose]
  exact (htr PUnit.{u + 1} ⊥).choose_spec

@[simp, grind =]
theorem decode_unitCode_dtop (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (unitCode (dtop htr)) = ⊤ := by
  rw [dtop_def, ← eq_unitCode (htr PUnit.{u + 1} ⊤).choose]
  exact (htr PUnit.{u + 1} ⊤).choose_spec

/-- The constant code `ḋ⊥` on `X` decodes to `⊥` in `P(X)`. -/
@[simp]
theorem decode_const_dbot (htr : SetTripos.IsGenericPredicate P tr) (X : Type u) :
    decode P tr (fun _ : X ↦ dbot htr) = ⊥ := by
  have hconst : (fun _ : X ↦ dbot htr) = unitCode (dbot htr) ∘ termMap X := by ext x; simp
  calc decode P tr (fun _ : X ↦ dbot htr)
    _ = decode P tr (unitCode (dbot htr) ∘ termMap X) := by rw [hconst]
    _ = SetTripos.reindex P (termMap X) (decode P tr (unitCode (dbot htr))) :=
          decode_comp P tr (termMap X) (unitCode (dbot htr))
    _ = SetTripos.reindex P (termMap X) ⊥ := by rw [decode_unitCode_dbot]
    _ = ⊥ := map_bot (SetTripos.reindex P (termMap X))

/-- The constant code `ḋ⊤` on `X` decodes to `⊤` in `P(X)`. -/
@[simp]
theorem decode_const_dtop (htr : SetTripos.IsGenericPredicate P tr) (X : Type u) :
    decode P tr (fun _ : X ↦ dtop htr) = ⊤ := by
  have hconst : (fun _ : X ↦ dtop htr) = unitCode (dtop htr) ∘ termMap X := by ext x; simp
  calc decode P tr (fun _ : X ↦ dtop htr)
    _ = decode P tr (unitCode (dtop htr) ∘ termMap X) := by rw [hconst]
    _ = SetTripos.reindex P (termMap X) (decode P tr (unitCode (dtop htr))) :=
          decode_comp P tr (termMap X) (unitCode (dtop htr))
    _ = SetTripos.reindex P (termMap X) ⊤ := by rw [decode_unitCode_dtop]
    _ = ⊤ := map_top (SetTripos.reindex P (termMap X))

@[simp, grind =]
theorem decode_constCode_dbot (htr : SetTripos.IsGenericPredicate P tr) (X : Type u) :
    decode P tr (constCode X (dbot htr)) = ⊥ := by
  rw [constCode_def, decode_const_dbot]

@[simp, grind =]
theorem decode_constCode_dtop (htr : SetTripos.IsGenericPredicate P tr) (X : Type u) :
    decode P tr (constCode X (dtop htr)) = ⊤ := by
  rw [constCode_def, decode_const_dtop]

/-- Constant codes `ḋ⊥` and `ḋ⊤` represent `⊥` and `⊤` in every fiber `P(X)`. -/
theorem unitSigma (htr : SetTripos.IsGenericPredicate P tr) (X : Type u) :
    decode P tr (fun _ : X ↦ dbot htr) = ⊥ ∧ decode P tr (fun _ : X ↦ dtop htr) = ⊤ :=
  ⟨decode_const_dbot htr X, decode_const_dtop htr X⟩

end Connectives

/-! ### Defining Quantifiers on `Σ` -/

/-- Membership relation `E = {(ξ, s) : ξ ∈ s} ⊆ Σ × P(Σ)`. -/
abbrev MemRel (Sigma : Type u) : Type u :=
  {p : Sigma × Set Sigma // p.1 ∈ p.2}

/-- Definitional unfolding of `MemRel`. -/
theorem MemRel_def (Sigma : Type u) :
    MemRel Sigma = {p : Sigma × Set Sigma // p.1 ∈ p.2} := by rfl

/-- First projection `e₁ : E → Σ` of the membership relation `MemRel Sigma`. -/
def memFst {Sigma : Type u} (z : MemRel Sigma) : Sigma := z.1.1

/-- Second projection `e₂ : E → Set Σ` of the membership relation `MemRel Sigma`. -/
def memSnd {Sigma : Type u} (z : MemRel Sigma) : Set Sigma := z.1.2

/-- Definitional unfolding of `memFst`. -/
theorem memFst_def {Sigma : Type u} : (memFst : MemRel Sigma → Sigma) = fun z ↦ z.1.1 := by rfl

/-- Definitional unfolding of `memSnd`. -/
theorem memSnd_def {Sigma : Type u} :
    (memSnd : MemRel Sigma → Set Sigma) = fun z ↦ z.1.2 := by rfl

@[simp, grind =]
theorem memFst_mk {Sigma : Type u} (ξ : Sigma) (s : Set Sigma) (h : ξ ∈ s) :
    memFst (⟨(ξ, s), h⟩ : MemRel Sigma) = ξ := by rfl

@[simp, grind =]
theorem memSnd_mk {Sigma : Type u} (ξ : Sigma) (s : Set Sigma) (h : ξ ∈ s) :
    memSnd (⟨(ξ, s), h⟩ : MemRel Sigma) = s := by rfl

/-- Membership witness `e₁(z) ∈ e₂(z)` for `z ∈ E`. -/
theorem memFst_mem_memSnd {Sigma : Type u} (z : MemRel Sigma) : memFst z ∈ memSnd z := z.2

section Quantifiers

variable {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P] {Sigma : Type u}
  {tr : P.obj (op Sigma)}

/-- Chosen infinitary join code `ḋ⋁ : Set Sigma → Sigma`. -/
noncomputable def dbigvee (htr : SetTripos.IsGenericPredicate P tr) : Set Sigma → Sigma :=
  (htr (Set Sigma) (SetTripos.existsMap P memSnd (decode P tr memFst))).choose

/-- Definitional unfolding of `dbigvee`. -/
theorem dbigvee_def (htr : SetTripos.IsGenericPredicate P tr) :
    dbigvee htr =
      (htr (Set Sigma) (SetTripos.existsMap P memSnd (decode P tr memFst))).choose := by rfl

/-- Chosen infinitary meet code `ḋ⋀ : Set Sigma → Sigma`. -/
noncomputable def dbigwedge (htr : SetTripos.IsGenericPredicate P tr) : Set Sigma → Sigma :=
  (htr (Set Sigma) (SetTripos.forallMap P memSnd (decode P tr memFst))).choose

/-- Definitional unfolding of `dbigwedge`. -/
theorem dbigwedge_def (htr : SetTripos.IsGenericPredicate P tr) :
    dbigwedge htr =
      (htr (Set Sigma) (SetTripos.forallMap P memSnd (decode P tr memFst))).choose := by rfl

@[simp, grind =]
theorem decode_dbigvee (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (dbigvee htr) = SetTripos.existsMap P memSnd (decode P tr memFst) := by
  rw [dbigvee_def]
  exact (htr (Set Sigma) (SetTripos.existsMap P memSnd (decode P tr memFst))).choose_spec

@[simp, grind =]
theorem decode_dbigwedge (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (dbigwedge htr) = SetTripos.forallMap P memSnd (decode P tr memFst) := by
  rw [dbigwedge_def]
  exact (htr (Set Sigma) (SetTripos.forallMap P memSnd (decode P tr memFst))).choose_spec

/-- Existential and universal quantification along `f : X → Y` are represented by `ḋ⋁` and `ḋ⋀`
on fiber images `{σ_x : x ∈ f⁻¹(y)}`. -/
theorem quantSigma {X Y : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ : X → Sigma) (f : X → Y) :
    decode P tr (fun y ↦ dbigvee htr (σ '' (f ⁻¹' {y}))) =
        SetTripos.existsMap P f (decode P tr σ) ∧
      decode P tr (fun y ↦ dbigwedge htr (σ '' (f ⁻¹' {y}))) =
        SetTripos.forallMap P f (decode P tr σ) := by
  let h : Y → Set Sigma := fun y ↦ σ '' (f ⁻¹' {y})
  let G : Type u := {p : Sigma × Y // ∃ x : X, σ x = p.1 ∧ f x = p.2}
  let g : G → Y := fun z ↦ z.1.2
  let g' : G → MemRel Sigma := fun z ↦
    ⟨(z.1.1, h z.1.2), by obtain ⟨x, hxσ, hxf⟩ := z.2; exact ⟨x, hxf, hxσ⟩⟩
  have hpb : IsPullback (TypeCat.ofHom g) (TypeCat.ofHom g')
      (TypeCat.ofHom h) (TypeCat.ofHom (memSnd (Sigma := Sigma))) := by
    rw [Limits.Types.isPullback_iff]
    refine ⟨by ext z; rfl, fun z₁ z₂ ⟨hg, hg'⟩ ↦ ?_, fun y e hye ↦ ?_⟩
    · exact Subtype.ext (Prod.ext (congrArg memFst hg') hg)
    · change h y = memSnd e at hye
      have hmem : memFst e ∈ h y := hye ▸ memFst_mem_memSnd e
      obtain ⟨x, hxf, hxσ⟩ := hmem
      exact ⟨⟨(memFst e, y), ⟨x, hxσ, hxf⟩⟩, rfl, Subtype.ext (Prod.ext rfl hye)⟩
  let q : X → G := fun x ↦ ⟨(σ x, f x), ⟨x, rfl, rfl⟩⟩
  have hq : Function.Surjective q := by
    rintro ⟨⟨ξ, y⟩, ⟨x, hxσ, hxf⟩⟩
    exact ⟨x, Subtype.ext (Prod.ext hxσ hxf)⟩
  have hgq : g ∘ q = f := rfl
  have heq : memFst ∘ (g' ∘ q) = σ := by ext x; rfl
  refine ⟨?_, ?_⟩
  · calc decode P tr (fun y ↦ dbigvee htr (σ '' (f ⁻¹' {y})))
      _ = SetTripos.reindex P h (decode P tr (dbigvee htr)) := decode_comp P tr h (dbigvee htr)
      _ = SetTripos.reindex P h (SetTripos.existsMap P memSnd (decode P tr memFst)) := by
            rw [decode_dbigvee]
      _ = SetTripos.existsMap P g (SetTripos.reindex P g' (decode P tr memFst)) :=
            (SetTripos.existsMap_reindex_of_isPullback P g g' h memSnd hpb
              (decode P tr memFst)).symm
      _ = SetTripos.existsMap P g (SetTripos.existsMap P q
            (SetTripos.reindex P q (SetTripos.reindex P g' (decode P tr memFst)))) := by
            rw [(simplAdj_surjective P hq).1]
      _ = SetTripos.existsMap P (g ∘ q) (SetTripos.reindex P (g' ∘ q) (decode P tr memFst)) := by
            rw [SetTripos.existsMap_comp, SetTripos.reindex_comp]
      _ = SetTripos.existsMap P f (decode P tr (memFst ∘ (g' ∘ q))) := by rw [hgq, decode_comp]
      _ = SetTripos.existsMap P f (decode P tr σ) := by rw [heq]
  · calc decode P tr (fun y ↦ dbigwedge htr (σ '' (f ⁻¹' {y})))
      _ = SetTripos.reindex P h (decode P tr (dbigwedge htr)) :=
            decode_comp P tr h (dbigwedge htr)
      _ = SetTripos.reindex P h (SetTripos.forallMap P memSnd (decode P tr memFst)) := by
            rw [decode_dbigwedge]
      _ = SetTripos.forallMap P g (SetTripos.reindex P g' (decode P tr memFst)) :=
            (SetTripos.forallMap_reindex_of_isPullback P g g' h memSnd hpb
              (decode P tr memFst)).symm
      _ = SetTripos.forallMap P g (SetTripos.forallMap P q
            (SetTripos.reindex P q (SetTripos.reindex P g' (decode P tr memFst)))) := by
            rw [(simplAdj_surjective P hq).2]
      _ = SetTripos.forallMap P (g ∘ q) (SetTripos.reindex P (g' ∘ q) (decode P tr memFst)) := by
            rw [SetTripos.forallMap_comp, SetTripos.reindex_comp]
      _ = SetTripos.forallMap P f (decode P tr (memFst ∘ (g' ∘ q))) := by rw [hgq, decode_comp]
      _ = SetTripos.forallMap P f (decode P tr σ) := by rw [heq]

/-- Fiberwise `ḋ⋁` represents existential quantification `∃_f(⟦σ⟧_X)`. -/
@[simp]
theorem decode_dbigvee_fiber {X Y : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ : X → Sigma) (f : X → Y) :
    decode P tr (fun y ↦ dbigvee htr (σ '' (f ⁻¹' {y}))) =
      SetTripos.existsMap P f (decode P tr σ) :=
  (quantSigma htr σ f).1

/-- Fiberwise `ḋ⋀` represents universal quantification `∀_f(⟦σ⟧_X)`. -/
@[simp]
theorem decode_dbigwedge_fiber {X Y : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ : X → Sigma) (f : X → Y) :
    decode P tr (fun y ↦ dbigwedge htr (σ '' (f ⁻¹' {y}))) =
      SetTripos.forallMap P f (decode P tr σ) :=
  (quantSigma htr σ f).2

/-- Specializing `decode_dbigvee_fiber` to `termMap X : X → 1` identifies `⟦ḋ⋁(range σ)⟧_{_ ∈ 1}`
with `∃_{1_X}(⟦σ⟧_X)`. -/
theorem decode_unitCode_dbigvee_range {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ : X → Sigma) :
    decode P tr (unitCode (dbigvee htr (Set.range σ))) =
      SetTripos.existsMap P (termMap X) (decode P tr σ) := by
  have hfib : (fun y : PUnit.{u + 1} ↦ dbigvee htr (σ '' (termMap X ⁻¹' {y}))) =
      unitCode (dbigvee htr (Set.range σ)) := by
    ext ⟨⟩; rw [unitCode_apply]; congr 1; ext ξ; simp
  rw [← hfib, decode_dbigvee_fiber]

/-- Specializing `decode_dbigwedge_fiber` to `termMap X : X → 1` identifies
`⟦ḋ⋀(range σ)⟧_{_ ∈ 1}` with `∀_{1_X}(⟦σ⟧_X)`. -/
theorem decode_unitCode_dbigwedge_range {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ : X → Sigma) :
    decode P tr (unitCode (dbigwedge htr (Set.range σ))) =
      SetTripos.forallMap P (termMap X) (decode P tr σ) := by
  have hfib : (fun y : PUnit.{u + 1} ↦ dbigwedge htr (σ '' (termMap X ⁻¹' {y}))) =
      unitCode (dbigwedge htr (Set.range σ)) := by
    ext ⟨⟩; rw [unitCode_apply]; congr 1; ext ξ; simp
  rw [← hfib, decode_dbigwedge_fiber]

end Quantifiers

/-! ### Defining the Pseudo-Filter `Φ` -/

section FilterSection

variable {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} {Sigma : Type u} {tr : P.obj (op Sigma)}

/-- If `σ` and `τ` decode to `p` and `q`, then `fun x ↦ σ x ḋ∧ τ x` decodes to `p ⊓ q`. -/
theorem decode_dand_of_eq {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    {p q : P.obj (op X)} {σ τ : X → Sigma} (hσ : decode P tr σ = p) (hτ : decode P tr τ = q) :
    decode P tr (fun x ↦ dand htr (σ x) (τ x)) = p ⊓ q := by rw [decode_dand, hσ, hτ]

/-- If `σ` and `τ` decode to `p` and `q`, then `fun x ↦ σ x ḋ∨ τ x` decodes to `p ⊔ q`. -/
theorem decode_dor_of_eq {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    {p q : P.obj (op X)} {σ τ : X → Sigma} (hσ : decode P tr σ = p) (hτ : decode P tr τ = q) :
    decode P tr (fun x ↦ dor htr (σ x) (τ x)) = p ⊔ q := by rw [decode_dor, hσ, hτ]

/-- If `σ` and `τ` decode to `p` and `q`, then `fun x ↦ σ x ḋ→ τ x` decodes to `p ⇨ q`. -/
theorem decode_dimp_of_eq {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    {p q : P.obj (op X)} {σ τ : X → Sigma} (hσ : decode P tr σ = p) (hτ : decode P tr τ = q) :
    decode P tr (fun x ↦ dimp htr (σ x) (τ x)) = p ⇨ q := by rw [decode_dimp, hσ, hτ]

/-- If `σ` decodes to `p`, then fiberwise `ḋ⋁` along `f` decodes to `∃_f(p)`. -/
theorem decode_dbigvee_fiber_of_eq [IsSetTripos P] {X Y : Type u}
    (htr : SetTripos.IsGenericPredicate P tr) {p : P.obj (op X)} {σ : X → Sigma}
    (hσ : decode P tr σ = p) (f : X → Y) :
    decode P tr (fun y ↦ dbigvee htr (σ '' (f ⁻¹' {y}))) = SetTripos.existsMap P f p := by
  rw [decode_dbigvee_fiber, hσ]

/-- If `σ` decodes to `p`, then fiberwise `ḋ⋀` along `f` decodes to `∀_f(p)`. -/
theorem decode_dbigwedge_fiber_of_eq [IsSetTripos P] {X Y : Type u}
    (htr : SetTripos.IsGenericPredicate P tr) {p : P.obj (op X)} {σ : X → Sigma}
    (hσ : decode P tr σ = p) (f : X → Y) :
    decode P tr (fun y ↦ dbigwedge htr (σ '' (f ⁻¹' {y}))) = SetTripos.forallMap P f p := by
  rw [decode_dbigwedge_fiber, hσ]

end FilterSection

/-- Pseudo-filter `Φ = {ξ ∈ Σ : ⟦ξ⟧_{_ ∈ 1} = ⊤_1} ⊆ Σ`. -/
def pseudoFilter (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {Sigma : Type u}
    (tr : P.obj (op Sigma)) : Set Sigma :=
  {ξ : Sigma | decode P tr (unitCode ξ) = ⊤}

/-- Definitional unfolding of `pseudoFilter`. -/
theorem pseudoFilter_def (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {Sigma : Type u}
    (tr : P.obj (op Sigma)) :
    pseudoFilter P tr = {ξ : Sigma | decode P tr (unitCode ξ) = ⊤} := by rfl

@[simp, grind =]
theorem mem_pseudoFilter_iff {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} {Sigma : Type u}
    {tr : P.obj (op Sigma)} {ξ : Sigma} :
    ξ ∈ pseudoFilter P tr ↔ decode P tr (unitCode ξ) = ⊤ := by rfl

/-- Top code `ḋ⊤` belongs to the pseudo-filter `Φ`. -/
theorem dtop_mem_pseudoFilter {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} {Sigma : Type u}
    {tr : P.obj (op Sigma)} (htr : SetTripos.IsGenericPredicate P tr) :
    dtop htr ∈ pseudoFilter P tr := by
  rw [mem_pseudoFilter_iff, decode_unitCode_dtop]

/-- Order characterization via `Φ`: `⟦σ⟧_X ≤ ⟦τ⟧_X ↔ ḋ⋀{σ_x ḋ→ τ_x : x ∈ X} ∈ Φ`. -/
theorem orderPhi {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P]
    {Sigma X : Type u} {tr : P.obj (op Sigma)}
    (htr : SetTripos.IsGenericPredicate P tr) (σ τ : X → Sigma) :
    decode P tr σ ≤ decode P tr τ ↔
      dbigwedge htr (Set.range fun x : X ↦ dimp htr (σ x) (τ x)) ∈ pseudoFilter P tr := by
  calc decode P tr σ ≤ decode P tr τ
    _ ↔ (⊤ : P.obj (op X)) ≤ decode P tr σ ⇨ decode P tr τ := by rw [le_himp_iff, top_inf_eq]
    _ ↔ SetTripos.reindex P (termMap X) ⊤ ≤ decode P tr (fun x ↦ dimp htr (σ x) (τ x)) := by
          rw [map_top (SetTripos.reindex P (termMap X)), decode_dimp]
    _ ↔ (⊤ : P.obj (op PUnit.{u + 1})) ≤
          SetTripos.forallMap P (termMap X) (decode P tr (fun x ↦ dimp htr (σ x) (τ x))) :=
          (SetTripos.le_forallMap_iff P (termMap X)).symm
    _ ↔ (⊤ : P.obj (op PUnit.{u + 1})) ≤
          decode P tr
            (unitCode (dbigwedge htr (Set.range fun x : X ↦ dimp htr (σ x) (τ x)))) := by
          rw [decode_unitCode_dbigwedge_range]
    _ ↔ dbigwedge htr (Set.range fun x : X ↦ dimp htr (σ x) (τ x)) ∈ pseudoFilter P tr := by
          rw [mem_pseudoFilter_iff, top_le_iff]

/-- If `σ, τ : X → Sigma` are codes for `p, q ∈ P(X)`, then
`p ≤ q ↔ ḋ⋀_{x ∈ X} (σ_x ḋ→ τ_x) ∈ Φ`. -/
theorem le_iff_mem_pseudoFilter {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P]
    {Sigma X : Type u} {tr : P.obj (op Sigma)} (htr : SetTripos.IsGenericPredicate P tr)
    {p q : P.obj (op X)} {σ τ : X → Sigma}
    (hσ : decode P tr σ = p) (hτ : decode P tr τ = q) :
    p ≤ q ↔
      dbigwedge htr (Set.range fun x : X ↦ dimp htr (σ x) (τ x)) ∈ pseudoFilter P tr := by
  rw [← hσ, ← hτ]; exact orderPhi htr σ τ

/-- For every `Set`-based tripos `P`, there exist a generic predicate `tr' ∈ P(Sigma')` and valid
connective, unit, and quantifier code operations on `Sigma'` satisfying all defining equations
for which `ξ ḋ∧ ξ ≠ ξ`, `ξ ḋ∧ ξ' ≠ ξ' ḋ∧ ξ`, `ξ ḋ→ ξ ≠ ḋ⊤`, and `ḋ⋁{ξ}`, `ḋ⋀{ξ}`, `ξ` are
pairwise distinct. -/
theorem exists_non_idempotent_codes (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P] :
    ∃ (Sigma' : Type u) (tr' : P.obj (op Sigma')) (_ : SetTripos.IsGenericPredicate P tr')
      (dand' dor' dimp' : Sigma' → Sigma' → Sigma') (dbot' dtop' : Sigma')
      (dbigvee' dbigwedge' : Set Sigma' → Sigma') (ξ ξ' : Sigma'),
      decode P tr' (Function.uncurry dand') =
          decode P tr' Prod.fst ⊓ decode P tr' Prod.snd ∧
      decode P tr' (Function.uncurry dor') =
          decode P tr' Prod.fst ⊔ decode P tr' Prod.snd ∧
      decode P tr' (Function.uncurry dimp') =
          decode P tr' Prod.fst ⇨ decode P tr' Prod.snd ∧
      decode P tr' (unitCode dbot') = ⊥ ∧ decode P tr' (unitCode dtop') = ⊤ ∧
      decode P tr' dbigvee' = SetTripos.existsMap P memSnd (decode P tr' memFst) ∧
      decode P tr' dbigwedge' = SetTripos.forallMap P memSnd (decode P tr' memFst) ∧
      dand' ξ ξ ≠ ξ ∧ dand' ξ ξ' ≠ dand' ξ' ξ ∧ dimp' ξ ξ ≠ dtop' ∧
      dbigvee' {ξ} ≠ dbigwedge' {ξ} ∧ dbigwedge' {ξ} ≠ ξ ∧ dbigvee' {ξ} ≠ ξ := by
  let S₀ : Type u := SetTripos.genericObj P
  let tr₀ : P.obj (op S₀) := SetTripos.genericPred P
  have htr₀ : SetTripos.IsGenericPredicate P tr₀ := SetTripos.isGenericPredicate_genericPred P
  let Sigma' : Type u := S₀ × (Bool × Bool)
  let tr' : P.obj (op Sigma') := SetTripos.reindex P Prod.fst tr₀
  have htr' : SetTripos.IsGenericPredicate P tr' :=
    isGenericPredicate_reindex_of_hasRightInverse htr₀ ⟨fun s ↦ (s, (false, false)), fun _ ↦ rfl⟩
  have hdec : ∀ {A : Type u} (w : A → Sigma'),
      decode P tr' w = decode P tr₀ (fun a ↦ (w a).1) := fun w ↦ by
    change SetTripos.reindex P w (SetTripos.reindex P Prod.fst tr₀) =
      SetTripos.reindex P (Prod.fst ∘ w) tr₀
    rw [SetTripos.reindex_comp]
  have hfib : ∀ S : Set Sigma',
      Prod.fst '' S = (fun z : MemRel Sigma' ↦ (memFst z).1) '' (memSnd ⁻¹' {S}) := by
    intro S; ext s
    exact ⟨fun ⟨z, hz, hs⟩ ↦ ⟨⟨(z, S), hz⟩, rfl, hs⟩,
      fun ⟨z, hzS, hs⟩ ↦ ⟨memFst z, (hzS : memSnd z = S) ▸ memFst_mem_memSnd z, hs⟩⟩
  let dand' : Sigma' → Sigma' → Sigma' := fun a b ↦
    (dand htr₀ a.1 b.1, if a.2 = b.2 then (!a.2.1, a.2.2) else a.2)
  let dor' : Sigma' → Sigma' → Sigma' := fun a b ↦ (dor htr₀ a.1 b.1, (false, false))
  let dimp' : Sigma' → Sigma' → Sigma' := fun a b ↦ (dimp htr₀ a.1 b.1, (true, true))
  let dbot' : Sigma' := (dbot htr₀, (false, false))
  let dtop' : Sigma' := (dtop htr₀, (false, false))
  let dbigvee' : Set Sigma' → Sigma' := fun S ↦ (dbigvee htr₀ (Prod.fst '' S), (true, false))
  let dbigwedge' : Set Sigma' → Sigma' := fun S ↦ (dbigwedge htr₀ (Prod.fst '' S), (false, true))
  let ξ : Sigma' := (dtop htr₀, (false, false))
  let ξ' : Sigma' := (dtop htr₀, (false, true))
  refine ⟨Sigma', tr', htr', dand', dor', dimp', dbot', dtop', dbigvee', dbigwedge', ξ, ξ',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdec, hdec, hdec]
    exact decode_dand htr₀ (fun p : Sigma' × Sigma' ↦ p.1.1) (fun p : Sigma' × Sigma' ↦ p.2.1)
  · rw [hdec, hdec, hdec]
    exact decode_dor htr₀ (fun p : Sigma' × Sigma' ↦ p.1.1) (fun p : Sigma' × Sigma' ↦ p.2.1)
  · rw [hdec, hdec, hdec]
    exact decode_dimp htr₀ (fun p : Sigma' × Sigma' ↦ p.1.1) (fun p : Sigma' × Sigma' ↦ p.2.1)
  · rw [hdec]; exact decode_const_dbot htr₀ PUnit.{u + 1}
  · rw [hdec]; exact decode_const_dtop htr₀ PUnit.{u + 1}
  · rw [hdec, hdec]
    change decode P tr₀ (fun S : Set Sigma' ↦ dbigvee htr₀ (Prod.fst '' S)) = _
    simp_rw [hfib]; exact decode_dbigvee_fiber htr₀ _ memSnd
  · rw [hdec, hdec]
    change decode P tr₀ (fun S : Set Sigma' ↦ dbigwedge htr₀ (Prod.fst '' S)) = _
    simp_rw [hfib]; exact decode_dbigwedge_fiber htr₀ _ memSnd
  · intro h; have h2 := congrArg Prod.snd h; simp [dand', ξ] at h2
  · intro h; have h2 := congrArg Prod.snd h; simp [dand', ξ, ξ'] at h2
  · intro h; have h2 := congrArg Prod.snd h; simp [dimp', dtop'] at h2
  · intro h; have h2 := congrArg Prod.snd h; simp [dbigvee', dbigwedge'] at h2
  · intro h; have h2 := congrArg Prod.snd h; simp [dbigwedge', ξ] at h2
  · intro h; have h2 := congrArg Prod.snd h; simp [dbigvee', ξ] at h2

end Papers.arxiv_2011_09085
