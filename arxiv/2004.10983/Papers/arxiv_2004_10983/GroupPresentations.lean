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

public import Papers.arxiv_2004_10983.UniversalAlgebra
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.ConcreteCategory.Forget

import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Group Presentations and Redundant Presentations (Sections 2–3 of `arXiv:2004.10983v1`)

Formalization of the running group-presentation examples and footnotes in Sections 2 and 3 of
Soichiro Fujii's *Introduction to universal algebra and clones* (`arXiv:2004.10983v1`) under
standard Lean axioms.

## Main declarations

- `GrpOp`, `grpSig`, `groupToSigmaAlgebra`, `groupHomEquivSigmaHom`: group signature
  $\Sigma^{\mathrm{Grp}}$ (`ms.tex:367-377`), induced $\Sigma^{\mathrm{Grp}}$-algebra on
  `Group G`, and bijection between group homomorphisms and $\Sigma^{\mathrm{Grp}}$-homomorphisms.
- `grpOneTerm`, `grpInvTerm`, `grpMulTerm`, `grpRightUnitAx`, `grpRightInvAx`, `grpAssocAx`,
  `grpPres`, `isPresModel_grpPres_of_group`, `sigmaAlgebraToGroup`,
  `groupToSigmaAlgebra_sigmaAlgebraToGroup`: group presentation
  $\langle \Sigma^{\mathrm{Grp}} \mid E^{\mathrm{Grp}} \rangle$ (`ms.tex:267-282, 495-505`) and
  exact correspondence with `Group`.
- `grpLeftUnitAx`, `grpLeftInvAx`, `grpInvInvAx`, `grpMulInvAx`, `derivesEq_grp_left_unit`,
  `derivesEq_grp_left_inv`, `derivesEq_grp_inv_inv`, `derivesEq_grp_mul_inv`: derived group
  identities (Footnote 1 and `ms.tex:730-735`).
- `grpSig'`, `grpPres'`, `isPresModel_grpPres'_iff`, `derivesEq_grpPres'_iff`: redundant
  presentation $\langle \Sigma^{\mathrm{Grp}'} \mid E^{\mathrm{Grp}'} \rangle$ (`ms.tex:713-735`).
- `GrpOp''`, `grpSig''`, `grpPres''`, `PresModel`, `PresModelHom`, `grpToGrp''Functor`,
  `grp''ToGrpFunctor`, `grpPresCatIsoGrpPres''Cat`: two-unit presentation
  $\langle \Sigma^{\mathrm{Grp}''} \mid E^{\mathrm{Grp}''} \rangle$ (`ms.tex:736-760`) and strict
  isomorphism of categories commuting with `CategoryTheory.forget` (Footnote 4).
-/

public section

universe u w w'

open FirstOrder CategoryTheory

namespace Papers.arxiv_2004_10983

/-! ### Group Signature `Σ^Grp` (`ms.tex:367-377`) -/

section GroupSignature

/-- Basic operation symbols of `Σ^Grp`: unit `e`, inverse `i`, and multiplication `m`
(`ms.tex:367-369`). -/
inductive GrpOp : ℕ → Type | e : GrpOp 0 | i : GrpOp 1 | m : GrpOp 2 deriving DecidableEq

/-- `GrpOp n` is empty for every arity `n ≥ 3` (`ms.tex:369`). -/
theorem isEmpty_grpOp_of_three_le {n : ℕ} (hn : 3 ≤ n) : IsEmpty (GrpOp n) :=
  ⟨fun σ ↦ by cases σ <;> omega⟩

/-- Singleton equivalences `GrpOp 0 ≃ Unit`, `GrpOp 1 ≃ Unit`, `GrpOp 2 ≃ Unit`
(`ms.tex:368-369`). -/
def grpOpZeroEquiv : GrpOp 0 ≃ Unit :=
  ⟨fun _ ↦ (), fun _ ↦ GrpOp.e, fun σ ↦ by cases σ; rfl, fun u ↦ by cases u; rfl⟩
theorem grpOpZeroEquiv_def : grpOpZeroEquiv =
    ⟨fun _ ↦ (), fun _ ↦ GrpOp.e, fun σ ↦ by cases σ; rfl, fun u ↦ by cases u; rfl⟩ := by rfl
@[simp] theorem grpOpZeroEquiv_apply (σ : GrpOp 0) : grpOpZeroEquiv σ = () := by rfl
@[simp] theorem grpOpZeroEquiv_symm_apply (u : Unit) : grpOpZeroEquiv.symm u = GrpOp.e := by rfl

/-- Equivalence identifying the singleton of unary group operations with `Unit`. -/
def grpOpOneEquiv : GrpOp 1 ≃ Unit :=
  ⟨fun _ ↦ (), fun _ ↦ GrpOp.i, fun σ ↦ by cases σ; rfl, fun u ↦ by cases u; rfl⟩
theorem grpOpOneEquiv_def : grpOpOneEquiv =
    ⟨fun _ ↦ (), fun _ ↦ GrpOp.i, fun σ ↦ by cases σ; rfl, fun u ↦ by cases u; rfl⟩ := by rfl
@[simp] theorem grpOpOneEquiv_apply (σ : GrpOp 1) : grpOpOneEquiv σ = () := by rfl
@[simp] theorem grpOpOneEquiv_symm_apply (u : Unit) : grpOpOneEquiv.symm u = GrpOp.i := by rfl

/-- Equivalence identifying the singleton of binary group operations with `Unit`. -/
def grpOpTwoEquiv : GrpOp 2 ≃ Unit :=
  ⟨fun _ ↦ (), fun _ ↦ GrpOp.m, fun σ ↦ by cases σ; rfl, fun u ↦ by cases u; rfl⟩
theorem grpOpTwoEquiv_def : grpOpTwoEquiv =
    ⟨fun _ ↦ (), fun _ ↦ GrpOp.m, fun σ ↦ by cases σ; rfl, fun u ↦ by cases u; rfl⟩ := by rfl
@[simp] theorem grpOpTwoEquiv_apply (σ : GrpOp 2) : grpOpTwoEquiv σ = () := by rfl
@[simp] theorem grpOpTwoEquiv_symm_apply (u : Unit) : grpOpTwoEquiv.symm u = GrpOp.m := by rfl

/-- The graded set `Σ^Grp` of basic group operations (`ms.tex:367-369`). -/
abbrev grpSig : GradedSet.{0} := GrpOp
theorem grpSig_def : grpSig = GrpOp := by rfl

/-- Giving an element of `G` is equivalent to giving a nullary operation `(Fin 0 → G) → G`
(`ms.tex:372-374`). -/
def nullaryOpEquiv (G : Type w) : ((Fin 0 → G) → G) ≃ G :=
  ⟨fun f ↦ f Fin.elim0, fun g _ ↦ g,
    fun f ↦ funext fun a ↦ congrArg f (Subsingleton.elim Fin.elim0 a), fun _ ↦ rfl⟩
theorem nullaryOpEquiv_def (G : Type w) : nullaryOpEquiv G =
    ⟨fun f ↦ f Fin.elim0, fun g _ ↦ g,
      fun f ↦ funext fun a ↦ congrArg f (Subsingleton.elim Fin.elim0 a), fun _ ↦ rfl⟩ := by rfl
@[simp] theorem nullaryOpEquiv_apply (G : Type w) (f : (Fin 0 → G) → G) :
    nullaryOpEquiv G f = f Fin.elim0 := by rfl
@[simp] theorem nullaryOpEquiv_symm_apply (G : Type w) (g : G) (a : Fin 0 → G) :
    (nullaryOpEquiv G).symm g a = g := by rfl

/-- Canonical `Σ^Grp`-algebra structure induced by a `Group G` instance (`ms.tex:370-371`). -/
@[instance_reducible] def groupToSigmaAlgebra (G : Type w) [Group G] :
    (signatureLanguage grpSig).Structure G :=
  mkSigmaAlgebra fun {_} σ a ↦ match σ with | .e => 1 | .i => (a 0)⁻¹ | .m => a 0 * a 1
theorem groupToSigmaAlgebra_def (G : Type w) [Group G] : groupToSigmaAlgebra G =
    mkSigmaAlgebra fun {_} σ a ↦
      match σ with | .e => (1 : G) | .i => (a 0)⁻¹ | .m => a 0 * a 1 := by rfl
theorem funMap_groupToSigmaAlgebra_e (G : Type w) [Group G] (a : Fin 0 → G) :
    @Language.Structure.funMap (signatureLanguage grpSig) G (groupToSigmaAlgebra G) 0 GrpOp.e a =
      1 := by rw [groupToSigmaAlgebra_def, funMap_mkSigmaAlgebra]
theorem funMap_groupToSigmaAlgebra_i (G : Type w) [Group G] (a : Fin 1 → G) :
    @Language.Structure.funMap (signatureLanguage grpSig) G (groupToSigmaAlgebra G) 1 GrpOp.i a =
      (a 0)⁻¹ := by rw [groupToSigmaAlgebra_def, funMap_mkSigmaAlgebra]
theorem funMap_groupToSigmaAlgebra_m (G : Type w) [Group G] (a : Fin 2 → G) :
    @Language.Structure.funMap (signatureLanguage grpSig) G (groupToSigmaAlgebra G) 2 GrpOp.m a =
      a 0 * a 1 := by rw [groupToSigmaAlgebra_def, funMap_mkSigmaAlgebra]

/-- Between groups equipped with `groupToSigmaAlgebra`, group homomorphisms `G →* H` coincide
with `Σ^Grp`-homomorphisms (`ms.tex:375-376`). -/
def groupHomEquivSigmaHom (G : Type w) (H : Type w') [Group G] [Group H] :
    (G →* H) ≃
      @Language.Hom (signatureLanguage grpSig) G H
        (groupToSigmaAlgebra G) (groupToSigmaAlgebra H) where
  toFun φ :=
    @mkSigmaHom grpSig G H (groupToSigmaAlgebra G) (groupToSigmaAlgebra H) φ fun {_} σ a ↦ by
      cases σ <;> simp
  invFun f :=
    { toFun := f
      map_one' := by
        simpa using @Language.Hom.map_fun (signatureLanguage grpSig) G H
          (groupToSigmaAlgebra G) (groupToSigmaAlgebra H) f 0 GrpOp.e Fin.elim0
      map_mul' := fun x y ↦ by
        simpa using @Language.Hom.map_fun (signatureLanguage grpSig) G H
          (groupToSigmaAlgebra G) (groupToSigmaAlgebra H) f 2 GrpOp.m ![x, y] }
  left_inv φ := DFunLike.ext _ _ fun x ↦
    @mkSigmaHom_apply grpSig G H (groupToSigmaAlgebra G) (groupToSigmaAlgebra H) φ _ x
  right_inv f := DFunLike.ext _ _ fun x ↦
    @mkSigmaHom_apply grpSig G H (groupToSigmaAlgebra G) (groupToSigmaAlgebra H) f _ x

theorem groupHomEquivSigmaHom_def (G : Type w) (H : Type w') [Group G] [Group H] (φ : G →* H) :
    ⇑(groupHomEquivSigmaHom G H φ) = ⇑φ := by
  ext x; dsimp only [groupHomEquivSigmaHom, Equiv.coe_fn_mk]
  apply @mkSigmaHom_apply grpSig G H (groupToSigmaAlgebra G) (groupToSigmaAlgebra H)
  intro _ σ a; cases σ <;> simp
@[simp] theorem groupHomEquivSigmaHom_apply (G : Type w) (H : Type w') [Group G] [Group H]
    (φ : G →* H) (x : G) : groupHomEquivSigmaHom G H φ x = φ x :=
  congrFun (groupHomEquivSigmaHom_def G H φ) x
@[simp] theorem groupHomEquivSigmaHom_symm_apply (G : Type w) (H : Type w') [Group G] [Group H]
    (f : @Language.Hom (signatureLanguage grpSig) G H
      (groupToSigmaAlgebra G) (groupToSigmaAlgebra H)) (x : G) :
    (groupHomEquivSigmaHom G H).symm f x = f x := by
  dsimp only [groupHomEquivSigmaHom, Equiv.coe_fn_symm_mk]; rfl

end GroupSignature

/-! ### Group Presentation `⟨Σ^Grp | E^Grp⟩` (`ms.tex:267-282, 495-505`) -/

section GroupPresentation

/-- Constant unit `n`-ary term `e` in `SigmaTerm grpSig n`. -/
def grpOneTerm (n : ℕ) : SigmaTerm grpSig n :=
  Language.Term.func (L := signatureLanguage grpSig) GrpOp.e Fin.elim0
theorem grpOneTerm_def (n : ℕ) :
    grpOneTerm n = Language.Term.func (L := signatureLanguage grpSig) GrpOp.e Fin.elim0 := by rfl
@[simp] theorem interpTerm_grpOneTerm (A : Type w) [(signatureLanguage grpSig).Structure A]
    (n : ℕ) (a : Fin n → A) : interpTerm A (grpOneTerm n) a =
      Language.Structure.funMap (L := signatureLanguage grpSig) GrpOp.e Fin.elim0 := by
  rw [grpOneTerm_def,
    @interpTerm_func grpSig A _ 0 n (GrpOp.e : (signatureLanguage grpSig).Functions 0) Fin.elim0 a]
  congr 1; ext i; exact Fin.elim0 i

/-- Unary inverse term `i(t)` in `SigmaTerm grpSig n`. -/
def grpInvTerm {n : ℕ} (t : SigmaTerm grpSig n) : SigmaTerm grpSig n :=
  Language.Term.func (L := signatureLanguage grpSig) GrpOp.i ![t]
theorem grpInvTerm_def {n : ℕ} (t : SigmaTerm grpSig n) :
    grpInvTerm t = Language.Term.func (L := signatureLanguage grpSig) GrpOp.i ![t] := by rfl
@[simp] theorem interpTerm_grpInvTerm (A : Type w) [(signatureLanguage grpSig).Structure A]
    {n : ℕ} (t : SigmaTerm grpSig n) (a : Fin n → A) : interpTerm A (grpInvTerm t) a =
      Language.Structure.funMap (L := signatureLanguage grpSig) GrpOp.i ![interpTerm A t a] := by
  rw [grpInvTerm_def,
    @interpTerm_func grpSig A _ 1 n (GrpOp.i : (signatureLanguage grpSig).Functions 1) ![t] a]
  congr 1; ext i; fin_cases i; rfl

/-- Binary multiplication term `m(t₁, t₂)` in `SigmaTerm grpSig n`. -/
def grpMulTerm {n : ℕ} (t₁ t₂ : SigmaTerm grpSig n) : SigmaTerm grpSig n :=
  Language.Term.func (L := signatureLanguage grpSig) GrpOp.m ![t₁, t₂]
theorem grpMulTerm_def {n : ℕ} (t₁ t₂ : SigmaTerm grpSig n) : grpMulTerm t₁ t₂ =
    Language.Term.func (L := signatureLanguage grpSig) GrpOp.m ![t₁, t₂] := by rfl
@[simp] theorem interpTerm_grpMulTerm (A : Type w) [(signatureLanguage grpSig).Structure A]
    {n : ℕ} (t₁ t₂ : SigmaTerm grpSig n) (a : Fin n → A) : interpTerm A (grpMulTerm t₁ t₂) a =
      Language.Structure.funMap (L := signatureLanguage grpSig) GrpOp.m
        ![interpTerm A t₁ a, interpTerm A t₂ a] := by
  rw [grpMulTerm_def,
    @interpTerm_func grpSig A _ 2 n (GrpOp.m : (signatureLanguage grpSig).Functions 2) ![t₁, t₂] a]
  congr 1; ext i; fin_cases i <;> rfl

/-- Right unit axiom `m(x₀, e) ≈₁ x₀` (`ms.tex:273, 497`). -/
def grpRightUnitAx : SigmaTerm grpSig 1 × SigmaTerm grpSig 1 :=
  (grpMulTerm (Language.Term.var 0) (grpOneTerm 1), Language.Term.var 0)
theorem grpRightUnitAx_def : grpRightUnitAx =
    (grpMulTerm (Language.Term.var 0) (grpOneTerm 1), Language.Term.var 0) := by rfl

/-- Right inverse axiom `m(x₀, i(x₀)) ≈₁ e` (`ms.tex:274, 498`). -/
def grpRightInvAx : SigmaTerm grpSig 1 × SigmaTerm grpSig 1 :=
  (grpMulTerm (Language.Term.var 0) (grpInvTerm (Language.Term.var 0)), grpOneTerm 1)
theorem grpRightInvAx_def : grpRightInvAx =
    (grpMulTerm (Language.Term.var 0) (grpInvTerm (Language.Term.var 0)), grpOneTerm 1) := by rfl

/-- Associativity axiom `m(m(x₀, x₁), x₂) ≈₃ m(x₀, m(x₁, x₂))` (`ms.tex:275, 500-501`). -/
def grpAssocAx : SigmaTerm grpSig 3 × SigmaTerm grpSig 3 :=
  (grpMulTerm (grpMulTerm (Language.Term.var 0) (Language.Term.var 1)) (Language.Term.var 2),
   grpMulTerm (Language.Term.var 0) (grpMulTerm (Language.Term.var 1) (Language.Term.var 2)))
theorem grpAssocAx_def : grpAssocAx =
    (grpMulTerm (grpMulTerm (Language.Term.var 0) (Language.Term.var 1)) (Language.Term.var 2),
     grpMulTerm (Language.Term.var 0)
       (grpMulTerm (Language.Term.var 1) (Language.Term.var 2))) := by rfl

/-- The standard equational presentation `⟨Σ^Grp | E^Grp⟩` of groups (`ms.tex:495-504`). -/
abbrev grpPres : EqPresentation.{0} where
  sig := grpSig
  axioms
    | 1 => {p | p = grpRightUnitAx ∨ p = grpRightInvAx}
    | 3 => {p | p = grpAssocAx}
    | _ => ∅

theorem grpPres_def : grpPres =
    ⟨grpSig, fun n ↦ match n with
      | 1 => {p | p = grpRightUnitAx ∨ p = grpRightInvAx}
      | 3 => {p | p = grpAssocAx}
      | _ => ∅⟩ := by rfl
@[simp] theorem grpPres_sig : grpPres.sig = grpSig := by rfl
theorem mem_grpPres_axioms_one {p : SigmaTerm grpSig 1 × SigmaTerm grpSig 1} :
    p ∈ grpPres.axioms 1 ↔ p = grpRightUnitAx ∨ p = grpRightInvAx := Iff.rfl
theorem mem_grpPres_axioms_three {p : SigmaTerm grpSig 3 × SigmaTerm grpSig 3} :
    p ∈ grpPres.axioms 3 ↔ p = grpAssocAx := Iff.rfl

theorem grpPres_axioms_of_ne {n : ℕ} (hn1 : n ≠ 1) (hn3 : n ≠ 3) : grpPres.axioms n = ∅ := by
  rcases n with _ | _ | _ | _ | n <;> simp_all

/-- Every `Group G` becomes a model of `grpPres` via `groupToSigmaAlgebra G` (`ms.tex:503-504`). -/
theorem isPresModel_grpPres_of_group (G : Type w) [Group G] :
    @IsPresModel grpPres G (groupToSigmaAlgebra G) := by
  let : (signatureLanguage grpSig).Structure G := groupToSigmaAlgebra G
  rw [@isPresModel_iff grpPres G (groupToSigmaAlgebra G)]
  intro n t s hts
  rcases n with _ | _ | _ | _ | n
  · simp at hts
  · rw [mem_grpPres_axioms_one] at hts
    rcases hts with h | h <;> rw [Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩
    · rw [algSatisfies_def]; funext a; simp [grpRightUnitAx_def, mul_one]
    · rw [algSatisfies_def]; funext a; simp [grpRightInvAx_def, mul_inv_cancel]
  · simp at hts
  · rw [mem_grpPres_axioms_three, Prod.mk.injEq] at hts; rcases hts with ⟨rfl, rfl⟩
    rw [algSatisfies_def]; funext a; simp [grpAssocAx_def, mul_assoc]
  · simp at hts

/-- Conversely, every model `A` of `grpPres` carries a canonical `Group A` instance
(`ms.tex:503-504`). -/
@[instance_reducible] noncomputable def sigmaAlgebraToGroup (A : Type w)
    (S : (signatureLanguage grpSig).Structure A) (hA : @IsPresModel grpPres A S) : Group A :=
  let : (signatureLanguage grpSig).Structure A := S
  let : One A := ⟨Language.Structure.funMap (L := signatureLanguage grpSig) GrpOp.e Fin.elim0⟩
  let : Inv A := ⟨fun x ↦ Language.Structure.funMap (L := signatureLanguage grpSig) GrpOp.i ![x]⟩
  let : Mul A :=
    ⟨fun x y ↦ Language.Structure.funMap (L := signatureLanguage grpSig) GrpOp.m ![x, y]⟩
  Group.ofRightAxioms
    (fun a b c ↦ by
      have h := congrFun ((algSatisfies_def _ _ _).mp
        ((@isPresModel_iff grpPres A S).mp hA (n := 3) (by simp : grpAssocAx ∈ grpPres.axioms 3)))
        ![a, b, c]
      simp only [interpTerm_grpMulTerm, interpTerm_var, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two] at h; exact h)
    (fun a ↦ by
      have h := congrFun ((algSatisfies_def _ _ _).mp
        ((@isPresModel_iff grpPres A S).mp hA (n := 1)
          (by simp : grpRightUnitAx ∈ grpPres.axioms 1))) ![a]
      simp only [interpTerm_grpMulTerm, interpTerm_grpOneTerm, interpTerm_var,
        Matrix.cons_val_zero] at h; exact h)
    (fun a ↦ by
      have h := congrFun ((algSatisfies_def _ _ _).mp
        ((@isPresModel_iff grpPres A S).mp hA (n := 1)
          (by simp : grpRightInvAx ∈ grpPres.axioms 1))) ![a]
      simp only [interpTerm_grpMulTerm, interpTerm_grpInvTerm, interpTerm_grpOneTerm,
        interpTerm_var, Matrix.cons_val_zero] at h; exact h)

@[simp] theorem sigmaAlgebraToGroup_one (A : Type w) (S : (signatureLanguage grpSig).Structure A)
    (hA : @IsPresModel grpPres A S) : @One.one A (@Monoid.toOne A (@DivInvMonoid.toMonoid A
      (@Group.toDivInvMonoid A (sigmaAlgebraToGroup A S hA)))) =
      @Language.Structure.funMap (signatureLanguage grpSig) A S 0 GrpOp.e Fin.elim0 := by rfl
@[simp] theorem sigmaAlgebraToGroup_inv (A : Type w) (S : (signatureLanguage grpSig).Structure A)
    (hA : @IsPresModel grpPres A S) (x : A) : @Inv.inv A (@DivInvMonoid.toInv A
      (@Group.toDivInvMonoid A (sigmaAlgebraToGroup A S hA))) x =
      @Language.Structure.funMap (signatureLanguage grpSig) A S 1 GrpOp.i ![x] := by rfl
@[simp] theorem sigmaAlgebraToGroup_mul (A : Type w) (S : (signatureLanguage grpSig).Structure A)
    (hA : @IsPresModel grpPres A S) (x y : A) : @Mul.mul A (@MulOneClass.toMul A
      (@Monoid.toMulOneClass A (@DivInvMonoid.toMonoid A
        (@Group.toDivInvMonoid A (sigmaAlgebraToGroup A S hA))))) x y =
      @Language.Structure.funMap (signatureLanguage grpSig) A S 2 GrpOp.m ![x, y] := by rfl

/-- Reconstructing `Group A` from a `grpPres`-model `S` and converting back recovers `S` on the
nose, and conversely reconstructing `Group G` from `groupToSigmaAlgebra G` recovers `‹Group G›`. -/
theorem groupToSigmaAlgebra_sigmaAlgebraToGroup (A : Type w)
    (S : (signatureLanguage grpSig).Structure A) (hA : @IsPresModel grpPres A S) :
    @groupToSigmaAlgebra A (sigmaAlgebraToGroup A S hA) = S := by
  apply sigmaAlgebra_ext; intro n σ a
  cases σ
  · have ha : a = Fin.elim0 := Subsingleton.elim a Fin.elim0
    subst ha; rw [funMap_groupToSigmaAlgebra_e]; rfl
  · have ha : a = ![a 0] := by ext j; fin_cases j; rfl
    rw [funMap_groupToSigmaAlgebra_i]
    exact congrArg (@Language.Structure.funMap (signatureLanguage grpSig) A S 1 GrpOp.i) ha.symm
  · have ha : a = ![a 0, a 1] := by ext j; fin_cases j <;> rfl
    rw [funMap_groupToSigmaAlgebra_m]
    exact congrArg (@Language.Structure.funMap (signatureLanguage grpSig) A S 2 GrpOp.m) ha.symm

theorem sigmaAlgebraToGroup_groupToSigmaAlgebra (G : Type w) [Group G] :
    sigmaAlgebraToGroup G (groupToSigmaAlgebra G) (isPresModel_grpPres_of_group G) = ‹Group G› := by
  refine Group.ext (funext fun x ↦ funext fun y ↦ ?_)
  change @Mul.mul G (@MulOneClass.toMul G (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G
    (@Group.toDivInvMonoid G
      (sigmaAlgebraToGroup G (groupToSigmaAlgebra G) (isPresModel_grpPres_of_group G)))))) x y =
    x * y
  rw [sigmaAlgebraToGroup_mul, funMap_groupToSigmaAlgebra_m]; rfl

end GroupPresentation

/-! ### Footnote 1 and Section 3 Derived Group Identities (`ms.tex:276-278, 730-735`) -/

section DerivedGroupIdentities

/-- Left unit, left inverse, double inverse, and anti-homomorphism of inverse equations. -/
def grpLeftUnitAx : SigmaTerm grpSig 1 × SigmaTerm grpSig 1 :=
  (grpMulTerm (grpOneTerm 1) (Language.Term.var 0), Language.Term.var 0)
theorem grpLeftUnitAx_def : grpLeftUnitAx =
    (grpMulTerm (grpOneTerm 1) (Language.Term.var 0), Language.Term.var 0) := by rfl

/-- Left inverse equation `m(i(x₀), x₀) ≈₁ e` (Footnote 1, `ms.tex:278`). -/
def grpLeftInvAx : SigmaTerm grpSig 1 × SigmaTerm grpSig 1 :=
  (grpMulTerm (grpInvTerm (Language.Term.var 0)) (Language.Term.var 0), grpOneTerm 1)
theorem grpLeftInvAx_def : grpLeftInvAx =
    (grpMulTerm (grpInvTerm (Language.Term.var 0)) (Language.Term.var 0), grpOneTerm 1) := by rfl

/-- Double inverse equation `i(i(x₀)) ≈₁ x₀` (`ms.tex:732`). -/
def grpInvInvAx : SigmaTerm grpSig 1 × SigmaTerm grpSig 1 :=
  (grpInvTerm (grpInvTerm (Language.Term.var 0)), Language.Term.var 0)
theorem grpInvInvAx_def : grpInvInvAx =
    (grpInvTerm (grpInvTerm (Language.Term.var 0)), Language.Term.var 0) := by rfl

/-- Anti-homomorphism of inverse equation `i(m(x₀, x₁)) ≈₂ m(i(x₁), i(x₀))` (`ms.tex:732`). -/
def grpMulInvAx : SigmaTerm grpSig 2 × SigmaTerm grpSig 2 :=
  (grpInvTerm (grpMulTerm (Language.Term.var 0) (Language.Term.var 1)),
   grpMulTerm (grpInvTerm (Language.Term.var 1)) (grpInvTerm (Language.Term.var 0)))
theorem grpMulInvAx_def : grpMulInvAx =
    (grpInvTerm (grpMulTerm (Language.Term.var 0) (Language.Term.var 1)),
     grpMulTerm (grpInvTerm (Language.Term.var 1)) (grpInvTerm (Language.Term.var 0))) := by rfl

private theorem semConseq_grpPres_of_forall_group {n : ℕ} {t s : SigmaTerm grpSig n}
    (h : ∀ (G : Type w) [Group G] (a : Fin n → G),
      @interpTerm grpSig G (groupToSigmaAlgebra G) n t a =
        @interpTerm grpSig G (groupToSigmaAlgebra G) n s a) :
    SemConseq.{0, w} grpPres t s := by
  rw [semConseq_iff]; intro A S hA
  let : Group A := sigmaAlgebraToGroup A S hA
  rw [algSatisfies_def, ← groupToSigmaAlgebra_sigmaAlgebraToGroup A S hA]
  exact funext (h A)

/-- Semantic and syntactic derivations of left unit, left inverse, double inverse,
anti-homomorphism of inverse, and reflexivity (`ms.tex:276-278, 730-735`). -/
theorem semConseq_grp_left_unit : SemConseq.{0, w} grpPres grpLeftUnitAx.1 grpLeftUnitAx.2 :=
  semConseq_grpPres_of_forall_group fun G _ _ ↦ by
    let := groupToSigmaAlgebra G; simp [grpLeftUnitAx_def, one_mul]
theorem derivesEq_grp_left_unit : DerivesEq grpPres grpLeftUnitAx.1 grpLeftUnitAx.2 :=
  eq_logic_completeness_zero.{0} grpPres semConseq_grp_left_unit.{0}

theorem semConseq_grp_left_inv : SemConseq.{0, w} grpPres grpLeftInvAx.1 grpLeftInvAx.2 :=
  semConseq_grpPres_of_forall_group fun G _ _ ↦ by
    let := groupToSigmaAlgebra G; simp [grpLeftInvAx_def, inv_mul_cancel]
theorem derivesEq_grp_left_inv : DerivesEq grpPres grpLeftInvAx.1 grpLeftInvAx.2 :=
  eq_logic_completeness_zero.{0} grpPres semConseq_grp_left_inv.{0}

theorem semConseq_grp_inv_inv : SemConseq.{0, w} grpPres grpInvInvAx.1 grpInvInvAx.2 :=
  semConseq_grpPres_of_forall_group fun G _ _ ↦ by
    let := groupToSigmaAlgebra G; simp [grpInvInvAx_def, inv_inv]
theorem derivesEq_grp_inv_inv : DerivesEq grpPres grpInvInvAx.1 grpInvInvAx.2 :=
  eq_logic_completeness_zero.{0} grpPres semConseq_grp_inv_inv.{0}

theorem semConseq_grp_mul_inv : SemConseq.{0, w} grpPres grpMulInvAx.1 grpMulInvAx.2 :=
  semConseq_grpPres_of_forall_group fun G _ _ ↦ by
    let := groupToSigmaAlgebra G; simp [grpMulInvAx_def, mul_inv_rev]
theorem derivesEq_grp_mul_inv : DerivesEq grpPres grpMulInvAx.1 grpMulInvAx.2 :=
  eq_logic_completeness_zero.{0} grpPres semConseq_grp_mul_inv.{0}

theorem semConseq_grp_refl :
    SemConseq.{0, w} grpPres (Language.Term.var (0 : Fin 1)) (Language.Term.var 0) := by
  rw [semConseq_iff]; exact fun A _ _ ↦ algSatisfies_refl A _
theorem derivesEq_grp_refl :
    DerivesEq grpPres (Language.Term.var (0 : Fin 1)) (Language.Term.var 0) :=
  derivesEq_refl _

end DerivedGroupIdentities

/-! ### Redundant Group Presentation `⟨Σ^{Grp'} | E^{Grp'}⟩` (`ms.tex:713-735`) -/

section RedundantPresentation

/-- Signature `Σ^{Grp'} = Σ^Grp` (`ms.tex:716`). -/
abbrev grpSig' : GradedSet.{0} := grpSig
theorem grpSig'_def : grpSig' = grpSig := by rfl

/-- Redundant group presentation `⟨Σ^{Grp'} | E^{Grp'}⟩` adding left unit and left inverse to
degree-1 axioms (`ms.tex:713-726`). -/
abbrev grpPres' : EqPresentation.{0} where
  sig := grpSig'
  axioms
    | 1 => {p | p = grpRightUnitAx ∨ p = grpLeftUnitAx ∨ p = grpRightInvAx ∨ p = grpLeftInvAx}
    | 3 => {p | p = grpAssocAx}
    | _ => ∅

theorem grpPres'_def : grpPres' =
    ⟨grpSig', fun n ↦ match n with
      | 1 => {p | p = grpRightUnitAx ∨ p = grpLeftUnitAx ∨ p = grpRightInvAx ∨ p = grpLeftInvAx}
      | 3 => {p | p = grpAssocAx}
      | _ => ∅⟩ := by rfl
@[simp] theorem grpPres'_sig : grpPres'.sig = grpSig := by rfl
theorem mem_grpPres'_axioms_one {p : SigmaTerm grpSig 1 × SigmaTerm grpSig 1} :
    p ∈ grpPres'.axioms 1 ↔
      p = grpRightUnitAx ∨ p = grpLeftUnitAx ∨ p = grpRightInvAx ∨ p = grpLeftInvAx := Iff.rfl
theorem mem_grpPres'_axioms_three {p : SigmaTerm grpSig 3 × SigmaTerm grpSig 3} :
    p ∈ grpPres'.axioms 3 ↔ p = grpAssocAx := Iff.rfl

theorem grpPres_axioms_subset_grpPres' (n : ℕ) : grpPres.axioms n ⊆ grpPres'.axioms n := by
  rcases n with _ | _ | _ | _ | n <;> try exact Set.Subset.rfl
  intro p hp; rw [mem_grpPres_axioms_one] at hp; rw [mem_grpPres'_axioms_one]
  rcases hp with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Adding arbitrary equational theorems `E_extra ⊆ derivesEqSet P` preserves the model class of
any presentation `P` (`ms.tex:730-734`). -/
theorem isPresModel_union_theorems_iff (P : EqPresentation.{u})
    (E_extra : GradedSubset (GradedProd (SigmaTerm P.sig) (SigmaTerm P.sig)))
    (hsub : ∀ n : ℕ, E_extra n ⊆ derivesEqSet P n)
    (A : Type w) [(signatureLanguage P.sig).Structure A] :
    IsPresModel ⟨P.sig, fun n ↦ P.axioms n ∪ E_extra n⟩ A ↔ IsPresModel P A := by
  rw [isPresModel_iff, isPresModel_iff]
  refine ⟨fun h n t s hts ↦ h (Set.mem_union_left _ hts), fun h n t s hts ↦ ?_⟩
  rcases hts with hts | hts
  · exact h hts
  · exact (semConseq_iff P).mp
      (eq_logic_soundness.{u, w} P ((mem_derivesEqSet_iff P).mp (hsub n hts))) A
      ((isPresModel_iff P A).mpr h)

/-- Models and equational theorems of `grpPres'` coincide with those of `grpPres`
(`ms.tex:727-729`). -/
theorem isPresModel_grpPres'_iff (A : Type w) [(signatureLanguage grpSig).Structure A] :
    IsPresModel grpPres' A ↔ IsPresModel grpPres A := by
  rw [isPresModel_iff, isPresModel_iff]
  refine ⟨fun h n t s hts ↦ h (grpPres_axioms_subset_grpPres' n hts), fun h n t s hts ↦ ?_⟩
  rcases n with _ | _ | _ | _ | n
  · exact False.elim hts
  · rw [mem_grpPres'_axioms_one] at hts
    rcases hts with h1 | h1 | h1 | h1 <;> rw [Prod.mk.injEq] at h1 <;> rcases h1 with ⟨rfl, rfl⟩
    · exact h (by simp)
    · exact (semConseq_iff grpPres).mp semConseq_grp_left_unit.{w} A
        ((isPresModel_iff grpPres A).mpr h)
    · exact h (by simp)
    · exact (semConseq_iff grpPres).mp semConseq_grp_left_inv.{w} A
        ((isPresModel_iff grpPres A).mpr h)
  · exact False.elim hts
  · exact h hts
  · exact False.elim hts

theorem derivesEq_grpPres'_iff {n : ℕ} {t s : SigmaTerm grpSig n} :
    DerivesEq grpPres' t s ↔ DerivesEq grpPres t s := by
  rw [eq_logic_sound_and_complete.{0, 0} grpPres', eq_logic_sound_and_complete.{0, 0} grpPres,
    semConseq_iff, semConseq_iff]
  exact ⟨fun h A S hA ↦ @h A S ((isPresModel_grpPres'_iff A).mpr hA),
    fun h A S hA ↦ @h A S ((isPresModel_grpPres'_iff A).mp hA)⟩

end RedundantPresentation

/-! ### Two-Unit Presentation `⟨Σ^{Grp''} | E^{Grp''}⟩` and Footnote 4 (`ms.tex:736-760`) -/

section TwoUnitPresentation

/-- Basic operation symbols of `Σ^{Grp''}`, with two nullary unit symbols `e, e'` and the same
unary and binary symbols `i, m` as `Σ^Grp` (`ms.tex:738-741`). -/
inductive GrpOp'' : ℕ → Type
  | e : GrpOp'' 0 | e' : GrpOp'' 0 | i : GrpOp'' 1 | m : GrpOp'' 2 deriving DecidableEq

/-- The graded set `Σ^{Grp''}` (`ms.tex:738-741`). -/
abbrev grpSig'' : GradedSet.{0} := GrpOp''
theorem grpSig''_def : grpSig'' = GrpOp'' := by rfl

/-- Canonical inclusion of graded sets `Σ^Grp → Σ^{Grp''}` and induced language morphism. -/
def grpToGrp''Op : GradedMap grpSig grpSig'' | 0, .e => .e | 1, .i => .i | 2, .m => .m
theorem grpToGrp''Op_def : grpToGrp''Op = fun n (σ : grpSig n) ↦ match n, σ with
    | 0, .e => GrpOp''.e | 1, .i => GrpOp''.i | 2, .m => GrpOp''.m := by rfl
@[simp] theorem grpToGrp''Op_e : grpToGrp''Op 0 GrpOp.e = GrpOp''.e := by rfl
@[simp] theorem grpToGrp''Op_i : grpToGrp''Op 1 GrpOp.i = GrpOp''.i := by rfl
@[simp] theorem grpToGrp''Op_m : grpToGrp''Op 2 GrpOp.m = GrpOp''.m := by rfl

/-- First-order language morphism `signatureLanguage grpSig →ᴸ signatureLanguage grpSig''`
induced by `grpToGrp''Op`. -/
def grpToGrp''Hom : signatureLanguage grpSig →ᴸ signatureLanguage grpSig'' where
  onFunction {n} := grpToGrp''Op n
  onRelation {_} r := PEmpty.elim r
theorem grpToGrp''Hom_def :
    grpToGrp''Hom = ⟨fun {n} ↦ grpToGrp''Op n, fun {_} r ↦ PEmpty.elim r⟩ := by rfl
@[simp] theorem grpToGrp''Hom_onFunction {n : ℕ} (σ : grpSig n) :
    grpToGrp''Hom.onFunction σ = grpToGrp''Op n σ := by rfl

/-- The nullary axiom `e ≈₀ e'` in `E^{Grp''}_0` (`ms.tex:743`). -/
def grp''TwoUnitsAx : SigmaTerm grpSig'' 0 × SigmaTerm grpSig'' 0 :=
  (Language.Term.func (L := signatureLanguage grpSig'') GrpOp''.e Fin.elim0,
   Language.Term.func (L := signatureLanguage grpSig'') GrpOp''.e' Fin.elim0)
theorem grp''TwoUnitsAx_def : grp''TwoUnitsAx =
    (Language.Term.func (L := signatureLanguage grpSig'') GrpOp''.e Fin.elim0,
     Language.Term.func (L := signatureLanguage grpSig'') GrpOp''.e' Fin.elim0) := by rfl

/-- The two-unit equational presentation `⟨Σ^{Grp''} | E^{Grp''}⟩` (`ms.tex:736-745`). -/
abbrev grpPres'' : EqPresentation.{0} where
  sig := grpSig''
  axioms
    | 0 => {p | p = grp''TwoUnitsAx}
    | n =>
        {p | ∃ q ∈ grpPres.axioms n,
          (grpToGrp''Hom.onTerm q.1, grpToGrp''Hom.onTerm q.2) = p}

theorem grpPres''_def : grpPres'' =
    ⟨grpSig'', fun n ↦ match n with
      | 0 => {p | p = grp''TwoUnitsAx}
      | n =>
          {p | ∃ q ∈ grpPres.axioms n,
            (grpToGrp''Hom.onTerm q.1, grpToGrp''Hom.onTerm q.2) = p}⟩ := by rfl
@[simp] theorem grpPres''_sig : grpPres''.sig = grpSig'' := by rfl
theorem mem_grpPres''_axioms_zero {p : SigmaTerm grpSig'' 0 × SigmaTerm grpSig'' 0} :
    p ∈ grpPres''.axioms 0 ↔ p = grp''TwoUnitsAx := Iff.rfl
theorem mem_grpPres''_axioms_succ {n : ℕ}
    {p : SigmaTerm grpSig'' (n + 1) × SigmaTerm grpSig'' (n + 1)} :
    p ∈ grpPres''.axioms (n + 1) ↔
      ∃ q ∈ grpPres.axioms (n + 1),
        (grpToGrp''Hom.onTerm q.1, grpToGrp''Hom.onTerm q.2) = p := Iff.rfl

/-- Expands a `Σ^Grp`-algebra `S` to a `Σ^{Grp''}`-algebra by interpreting both `e` and `e'` as
`funMap GrpOp.e Fin.elim0` (`ms.tex:746-750`). -/
@[instance_reducible] noncomputable def toGrp''Structure {A : Type w}
    (S : (signatureLanguage grpSig).Structure A) :
    (signatureLanguage grpSig'').Structure A :=
  mkSigmaAlgebra fun {_} σ a ↦ match σ with
    | .e | .e' => @Language.Structure.funMap (signatureLanguage grpSig) A S 0 GrpOp.e Fin.elim0
    | .i => @Language.Structure.funMap (signatureLanguage grpSig) A S 1 GrpOp.i a
    | .m => @Language.Structure.funMap (signatureLanguage grpSig) A S 2 GrpOp.m a

theorem toGrp''Structure_def {A : Type w} (S : (signatureLanguage grpSig).Structure A) :
    toGrp''Structure S = mkSigmaAlgebra fun {_} σ a ↦ match σ with
      | .e | .e' => @Language.Structure.funMap (signatureLanguage grpSig) A S 0 GrpOp.e Fin.elim0
      | .i => @Language.Structure.funMap (signatureLanguage grpSig) A S 1 GrpOp.i a
      | .m => @Language.Structure.funMap (signatureLanguage grpSig) A S 2 GrpOp.m a := by rfl

theorem funMap_toGrp''Structure_e {A : Type w}
    (S : (signatureLanguage grpSig).Structure A) (a : Fin 0 → A) :
    @Language.Structure.funMap (signatureLanguage grpSig'') A (toGrp''Structure S) 0 GrpOp''.e a =
      @Language.Structure.funMap (signatureLanguage grpSig) A S 0 GrpOp.e Fin.elim0 := by
  rw [toGrp''Structure_def, funMap_mkSigmaAlgebra]
theorem funMap_toGrp''Structure_e' {A : Type w}
    (S : (signatureLanguage grpSig).Structure A) (a : Fin 0 → A) :
    @Language.Structure.funMap (signatureLanguage grpSig'') A (toGrp''Structure S) 0 GrpOp''.e' a =
      @Language.Structure.funMap (signatureLanguage grpSig) A S 0 GrpOp.e Fin.elim0 := by
  rw [toGrp''Structure_def, funMap_mkSigmaAlgebra]
theorem funMap_toGrp''Structure_i {A : Type w}
    (S : (signatureLanguage grpSig).Structure A) (a : Fin 1 → A) :
    @Language.Structure.funMap (signatureLanguage grpSig'') A (toGrp''Structure S) 1
      GrpOp''.i a = @Language.Structure.funMap (signatureLanguage grpSig) A S 1 GrpOp.i a := by
  rw [toGrp''Structure_def, funMap_mkSigmaAlgebra]
theorem funMap_toGrp''Structure_m {A : Type w}
    (S : (signatureLanguage grpSig).Structure A) (a : Fin 2 → A) :
    @Language.Structure.funMap (signatureLanguage grpSig'') A (toGrp''Structure S) 2
      GrpOp''.m a = @Language.Structure.funMap (signatureLanguage grpSig) A S 2 GrpOp.m a := by
  rw [toGrp''Structure_def, funMap_mkSigmaAlgebra]

/-- Restricts a `Σ^{Grp''}`-algebra `S''` along `grpToGrp''Op` to a `Σ^Grp`-algebra. -/
@[instance_reducible] noncomputable def toGrpStructure {A : Type w}
    (S'' : (signatureLanguage grpSig'').Structure A) :
    (signatureLanguage grpSig).Structure A :=
  mkSigmaAlgebra fun {n} σ a ↦
    @Language.Structure.funMap (signatureLanguage grpSig'') A S'' n (grpToGrp''Op n σ) a

theorem toGrpStructure_def {A : Type w} (S'' : (signatureLanguage grpSig'').Structure A) :
    toGrpStructure S'' = mkSigmaAlgebra fun {n} σ a ↦
      @Language.Structure.funMap (signatureLanguage grpSig'') A S'' n (grpToGrp''Op n σ) a := by rfl
theorem funMap_toGrpStructure {A : Type w}
    (S'' : (signatureLanguage grpSig'').Structure A) {n : ℕ} (σ : grpSig n) (a : Fin n → A) :
    @Language.Structure.funMap (signatureLanguage grpSig) A (toGrpStructure S'') n σ a =
      @Language.Structure.funMap (signatureLanguage grpSig'') A S'' n (grpToGrp''Op n σ) a := by
  rw [toGrpStructure_def, funMap_mkSigmaAlgebra]

/-- `toGrpStructure` and `toGrp''Structure` are strict mutual inverses on `grpPres''`-models. -/
theorem toGrpStructure_toGrp''Structure {A : Type w}
    (S : (signatureLanguage grpSig).Structure A) : toGrpStructure (toGrp''Structure S) = S := by
  apply sigmaAlgebra_ext; intro n σ a
  cases σ
  · have ha : a = Fin.elim0 := Subsingleton.elim a Fin.elim0
    subst ha; rw [funMap_toGrpStructure, grpToGrp''Op_e, funMap_toGrp''Structure_e]
  · rw [funMap_toGrpStructure, grpToGrp''Op_i, funMap_toGrp''Structure_i]
  · rw [funMap_toGrpStructure, grpToGrp''Op_m, funMap_toGrp''Structure_m]

theorem funMap_e'_eq_funMap_e_of_isPresModel {A : Type w}
    (S'' : (signatureLanguage grpSig'').Structure A) (hS'' : @IsPresModel grpPres'' A S'') :
    @Language.Structure.funMap (signatureLanguage grpSig'') A S'' 0 GrpOp''.e' Fin.elim0 =
      @Language.Structure.funMap (signatureLanguage grpSig'') A S'' 0 GrpOp''.e Fin.elim0 := by
  have h := (@isPresModel_iff grpPres'' A S'').mp hS''
    (by simp : grp''TwoUnitsAx ∈ grpPres''.axioms 0)
  rw [@algSatisfies_def grpSig'' A S''] at h; have h0 := congrFun h Fin.elim0
  rw [@interpTerm_func grpSig'' A S'' 0 0 (GrpOp''.e : (signatureLanguage grpSig'').Functions 0),
    @interpTerm_func grpSig'' A S'' 0 0 (GrpOp''.e' : (signatureLanguage grpSig'').Functions 0)]
    at h0
  have hfin : (fun i : Fin 0 ↦ @interpTerm grpSig'' A S'' 0 i.elim0 Fin.elim0) = Fin.elim0 :=
    funext fun i ↦ Fin.elim0 i
  rw [hfin] at h0; exact h0.symm

theorem toGrp''Structure_toGrpStructure {A : Type w}
    (S'' : (signatureLanguage grpSig'').Structure A) (hS'' : @IsPresModel grpPres'' A S'') :
    toGrp''Structure (toGrpStructure S'') = S'' := by
  apply sigmaAlgebra_ext; intro n σ a
  cases σ
  · have ha : a = Fin.elim0 := Subsingleton.elim a Fin.elim0
    subst ha; rw [funMap_toGrp''Structure_e, funMap_toGrpStructure, grpToGrp''Op_e]
  · have ha : a = Fin.elim0 := Subsingleton.elim a Fin.elim0
    subst ha; rw [funMap_toGrp''Structure_e', funMap_toGrpStructure, grpToGrp''Op_e]
    exact (funMap_e'_eq_funMap_e_of_isPresModel S'' hS'').symm
  · rw [funMap_toGrp''Structure_i, funMap_toGrpStructure, grpToGrp''Op_i]
  · rw [funMap_toGrp''Structure_m, funMap_toGrpStructure, grpToGrp''Op_m]

private theorem interpTerm_grpToGrp''Hom_onTerm {A : Type w}
    (S'' : (signatureLanguage grpSig'').Structure A) {n : ℕ} (t : SigmaTerm grpSig n)
    (a : Fin n → A) :
    @interpTerm grpSig'' A S'' n (grpToGrp''Hom.onTerm t) a =
      @interpTerm grpSig A (toGrpStructure S'') n t a := by
  induction t with
  | var i => rw [Language.LHom.onTerm, interpTerm_var, interpTerm_var]
  | func σ ts ih =>
    rw [Language.LHom.onTerm, interpTerm_func, interpTerm_func]
    have hfun := @funMap_toGrpStructure A S'' _ (σ : grpSig _)
      (fun i ↦ @interpTerm grpSig A (toGrpStructure S'') n (ts i) a)
    exact (congrArg _ (funext ih)).trans hfun.symm

/-- `toGrp''Structure` and `toGrpStructure` preserve models in both directions. -/
theorem isPresModel_toGrp''Structure {A : Type w}
    (S : (signatureLanguage grpSig).Structure A) (hS : @IsPresModel grpPres A S) :
    @IsPresModel grpPres'' A (toGrp''Structure S) := by
  rw [@isPresModel_iff grpPres A S] at hS
  rw [@isPresModel_iff grpPres'' A (toGrp''Structure S)]
  intro n t s hts
  cases n with
  | zero =>
    rw [mem_grpPres''_axioms_zero, Prod.mk.injEq] at hts; rcases hts with ⟨rfl, rfl⟩
    rw [@algSatisfies_def grpSig'' A (toGrp''Structure S), grp''TwoUnitsAx_def]; funext a
    rw [@interpTerm_func grpSig'' A (toGrp''Structure S) 0 0
        (GrpOp''.e : (signatureLanguage grpSig'').Functions 0),
      @interpTerm_func grpSig'' A (toGrp''Structure S) 0 0
        (GrpOp''.e' : (signatureLanguage grpSig'').Functions 0)]
    exact (funMap_toGrp''Structure_e S _).trans (funMap_toGrp''Structure_e' S _).symm
  | succ n =>
    rw [mem_grpPres''_axioms_succ] at hts
    rcases hts with ⟨⟨t₀, s₀⟩, hmem, hp⟩; rw [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
    rw [@algSatisfies_def grpSig'' A (toGrp''Structure S)]; funext a
    rw [interpTerm_grpToGrp''Hom_onTerm, interpTerm_grpToGrp''Hom_onTerm,
      toGrpStructure_toGrp''Structure]
    exact congrFun ((algSatisfies_def _ _ _).mp (hS hmem)) a

theorem isPresModel_toGrpStructure {A : Type w}
    (S'' : (signatureLanguage grpSig'').Structure A) (hS'' : @IsPresModel grpPres'' A S'') :
    @IsPresModel grpPres A (toGrpStructure S'') := by
  rw [@isPresModel_iff grpPres'' A S''] at hS''
  rw [@isPresModel_iff grpPres A (toGrpStructure S'')]
  intro n t s hts
  cases n with
  | zero => simp at hts
  | succ n =>
    rw [@algSatisfies_def grpSig A (toGrpStructure S'')]; funext a
    rw [← interpTerm_grpToGrp''Hom_onTerm, ← interpTerm_grpToGrp''Hom_onTerm]
    exact congrFun ((algSatisfies_def _ _ _).mp
      (hS'' (mem_grpPres''_axioms_succ.mpr ⟨(t, s), hts, rfl⟩))) a

private theorem grpHom_preserves_toGrp'' {A : Type w} {B : Type w'}
    {S_A : (signatureLanguage grpSig).Structure A}
    {S_B : (signatureLanguage grpSig).Structure B}
    (f : @Language.Hom (signatureLanguage grpSig) A B S_A S_B) {n : ℕ}
    (σ : grpSig'' n) (a : Fin n → A) :
    f (@Language.Structure.funMap (signatureLanguage grpSig'') A (toGrp''Structure S_A) n σ a) =
      @Language.Structure.funMap (signatureLanguage grpSig'') B (toGrp''Structure S_B) n σ
        (f ∘ a) := by
  cases σ
  · have ha : a = Fin.elim0 := Subsingleton.elim a Fin.elim0
    subst ha; rw [funMap_toGrp''Structure_e, funMap_toGrp''Structure_e]
    exact (f.map_fun GrpOp.e Fin.elim0).trans (congrArg _ (Subsingleton.elim _ _))
  · have ha : a = Fin.elim0 := Subsingleton.elim a Fin.elim0
    subst ha; rw [funMap_toGrp''Structure_e', funMap_toGrp''Structure_e']
    exact (f.map_fun GrpOp.e Fin.elim0).trans (congrArg _ (Subsingleton.elim _ _))
  · rw [funMap_toGrp''Structure_i, funMap_toGrp''Structure_i]; exact f.map_fun GrpOp.i a
  · rw [funMap_toGrp''Structure_m, funMap_toGrp''Structure_m]; exact f.map_fun GrpOp.m a

private theorem grp''Hom_preserves_toGrp {A : Type w} {B : Type w'}
    {S_A : (signatureLanguage grpSig).Structure A}
    {S_B : (signatureLanguage grpSig).Structure B}
    (g : @Language.Hom (signatureLanguage grpSig'') A B
      (toGrp''Structure S_A) (toGrp''Structure S_B)) {n : ℕ}
    (σ : grpSig n) (a : Fin n → A) :
    g (@Language.Structure.funMap (signatureLanguage grpSig) A S_A n σ a) =
      @Language.Structure.funMap (signatureLanguage grpSig) B S_B n σ (g ∘ a) := by
  cases σ
  · have ha : a = Fin.elim0 := Subsingleton.elim a Fin.elim0
    subst ha
    have hg := @Language.Hom.map_fun (signatureLanguage grpSig'') A B
      (toGrp''Structure S_A) (toGrp''Structure S_B) g 0 GrpOp''.e Fin.elim0
    rw [funMap_toGrp''Structure_e, funMap_toGrp''Structure_e] at hg
    exact hg.trans (congrArg _ (Subsingleton.elim _ _))
  · simpa [funMap_toGrp''Structure_i] using @Language.Hom.map_fun (signatureLanguage grpSig'') A B
      (toGrp''Structure S_A) (toGrp''Structure S_B) g 1 GrpOp''.i a
  · simpa [funMap_toGrp''Structure_m] using @Language.Hom.map_fun (signatureLanguage grpSig'') A B
      (toGrp''Structure S_A) (toGrp''Structure S_B) g 2 GrpOp''.m a

/-- Homomorphism bijections between `Σ^Grp`-algebras and `Σ^{Grp''}`-algebras. -/
noncomputable def grpHomEquivGrp''Hom {A : Type w} {B : Type w'}
    (S_A : (signatureLanguage grpSig).Structure A)
    (S_B : (signatureLanguage grpSig).Structure B) :
    @Language.Hom (signatureLanguage grpSig) A B S_A S_B ≃
      @Language.Hom (signatureLanguage grpSig'') A B
        (toGrp''Structure S_A) (toGrp''Structure S_B) where
  toFun f := @mkSigmaHom grpSig'' A B (toGrp''Structure S_A) (toGrp''Structure S_B) f
    (grpHom_preserves_toGrp'' f)
  invFun g := @mkSigmaHom grpSig A B S_A S_B g (grp''Hom_preserves_toGrp g)
  left_inv f := DFunLike.ext _ _ fun x ↦ by
    dsimp only; exact (@mkSigmaHom_apply grpSig A B S_A S_B _ _ x).trans
      (@mkSigmaHom_apply grpSig'' A B (toGrp''Structure S_A) (toGrp''Structure S_B) f _ x)
  right_inv g := DFunLike.ext _ _ fun x ↦ by
    dsimp only; exact (@mkSigmaHom_apply grpSig'' A B (toGrp''Structure S_A) (toGrp''Structure S_B)
      _ _ x).trans (@mkSigmaHom_apply grpSig A B S_A S_B g _ x)

theorem grpHomEquivGrp''Hom_def {A : Type w} {B : Type w'}
    (S_A : (signatureLanguage grpSig).Structure A)
    (S_B : (signatureLanguage grpSig).Structure B)
    (f : @Language.Hom (signatureLanguage grpSig) A B S_A S_B) :
    ⇑(grpHomEquivGrp''Hom S_A S_B f) = ⇑f := by
  ext x; dsimp only [grpHomEquivGrp''Hom, Equiv.coe_fn_mk]
  exact @mkSigmaHom_apply grpSig'' A B (toGrp''Structure S_A) (toGrp''Structure S_B) f
    (grpHom_preserves_toGrp'' f) x
@[simp] theorem grpHomEquivGrp''Hom_apply {A : Type w} {B : Type w'}
    (S_A : (signatureLanguage grpSig).Structure A)
    (S_B : (signatureLanguage grpSig).Structure B)
    (f : @Language.Hom (signatureLanguage grpSig) A B S_A S_B) (x : A) :
    grpHomEquivGrp''Hom S_A S_B f x = f x := congrFun (grpHomEquivGrp''Hom_def S_A S_B f) x
@[simp] theorem grpHomEquivGrp''Hom_symm_apply {A : Type w} {B : Type w'}
    (S_A : (signatureLanguage grpSig).Structure A)
    (S_B : (signatureLanguage grpSig).Structure B)
    (g : @Language.Hom (signatureLanguage grpSig'') A B
      (toGrp''Structure S_A) (toGrp''Structure S_B)) (x : A) :
    (grpHomEquivGrp''Hom S_A S_B).symm g x = g x := by
  dsimp only [grpHomEquivGrp''Hom, Equiv.coe_fn_symm_mk]
  exact @mkSigmaHom_apply grpSig A B S_A S_B g (grp''Hom_preserves_toGrp g) x

/-- Restricts a `Σ^{Grp''}`-homomorphism along `grpToGrp''Op` to a `Σ^Grp`-homomorphism. -/
noncomputable def grp''HomToGrpHom {A : Type w} {B : Type w'}
    (S''_A : (signatureLanguage grpSig'').Structure A)
    (S''_B : (signatureLanguage grpSig'').Structure B)
    (g : @Language.Hom (signatureLanguage grpSig'') A B S''_A S''_B) :
    @Language.Hom (signatureLanguage grpSig) A B (toGrpStructure S''_A) (toGrpStructure S''_B) :=
  @mkSigmaHom grpSig A B (toGrpStructure S''_A) (toGrpStructure S''_B) g fun {n} σ a ↦ by
    rw [funMap_toGrpStructure, funMap_toGrpStructure]
    exact @Language.Hom.map_fun (signatureLanguage grpSig'') A B S''_A S''_B
      g n (grpToGrp''Op n σ) a

theorem grp''HomToGrpHom_def {A : Type w} {B : Type w'}
    (S''_A : (signatureLanguage grpSig'').Structure A)
    (S''_B : (signatureLanguage grpSig'').Structure B)
    (g : @Language.Hom (signatureLanguage grpSig'') A B S''_A S''_B) :
    ⇑(grp''HomToGrpHom S''_A S''_B g) = ⇑g := by
  ext x; dsimp only [grp''HomToGrpHom]
  apply @mkSigmaHom_apply grpSig A B (toGrpStructure S''_A) (toGrpStructure S''_B)
  intro n σ a; rw [funMap_toGrpStructure, funMap_toGrpStructure]
  exact @Language.Hom.map_fun (signatureLanguage grpSig'') A B S''_A S''_B
    g n (grpToGrp''Op n σ) a
@[simp] theorem grp''HomToGrpHom_apply {A : Type w} {B : Type w'}
    (S''_A : (signatureLanguage grpSig'').Structure A)
    (S''_B : (signatureLanguage grpSig'').Structure B)
    (g : @Language.Hom (signatureLanguage grpSig'') A B S''_A S''_B) (x : A) :
    grp''HomToGrpHom S''_A S''_B g x = g x := congrFun (grp''HomToGrpHom_def S''_A S''_B g) x

/-- Bundled model of an equational presentation `P` and concrete category structure. -/
structure PresModel (P : EqPresentation.{u}) : Type (max u (w + 1)) where
  /-- Underlying carrier type of the model. -/
  carrier : Type w
  /-- Underlying `P.sig`-algebra structure on `carrier`. -/
  str : (signatureLanguage P.sig).Structure carrier
  /-- Proof that `str` satisfies all equational axioms of `P`. -/
  isModel : @IsPresModel P carrier str

private theorem presModel_mk_eq {P : EqPresentation.{u}} {carrier : Type w}
    {str₁ str₂ : (signatureLanguage P.sig).Structure carrier}
    (hstr : str₁ = str₂) (h₁ : @IsPresModel P carrier str₁)
    (h₂ : @IsPresModel P carrier str₂) :
    PresModel.mk carrier str₁ h₁ = PresModel.mk carrier str₂ h₂ := by subst hstr; rfl

instance (P : EqPresentation.{u}) : CoeSort (PresModel.{u, w} P) (Type w) where coe M := M.carrier
instance (P : EqPresentation.{u}) (M : PresModel.{u, w} P) :
    (signatureLanguage P.sig).Structure M := M.str

/-- Morphism between bundled models of an equational presentation `P`. -/
@[ext] structure PresModelHom {P : EqPresentation.{u}} (M N : PresModel.{u, w} P) : Type w where
  /-- Underlying `P.sig`-homomorphism between the model carriers. -/
  toHom : M →[signatureLanguage P.sig] N

instance {P : EqPresentation.{u}} {M N : PresModel.{u, w} P} :
    FunLike (PresModelHom M N) M N where
  coe f := f.toHom; coe_injective f g h := by ext x; exact congrFun h x

instance (P : EqPresentation.{u}) : Category (PresModel.{u, w} P) where
  Hom M N := PresModelHom M N
  id M := ⟨Language.Hom.id (signatureLanguage P.sig) M⟩
  comp f g := ⟨g.toHom.comp f.toHom⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

instance (P : EqPresentation.{u}) :
    ConcreteCategory.{w} (PresModel.{u, w} P) PresModelHom where
  hom f := f; ofHom f := f; hom_ofHom _ := rfl; ofHom_hom _ := rfl
  id_apply _ := rfl; comp_apply _ _ _ := rfl

private theorem presModel_eqToHom_apply {P : EqPresentation.{u}} {M N : PresModel.{u, w} P}
    (h : M = N) (x : M) :
    (eqToHom h : M ⟶ N).toHom x = cast (congrArg PresModel.carrier h) x := by subst h; rfl

/-- Functor expanding `grpPres`-models to `grpPres''`-models over `Type w` (Footnote 4). -/
@[expose] noncomputable def grpToGrp''Functor :
    PresModel.{0, w} grpPres ⥤ PresModel.{0, w} grpPres'' where
  obj M := ⟨M.carrier, toGrp''Structure M.str, isPresModel_toGrp''Structure M.str M.isModel⟩
  map {M N} f := ⟨grpHomEquivGrp''Hom M.str N.str f.toHom⟩
  map_id M := by
    apply PresModelHom.ext; refine DFunLike.ext _ _ fun x ↦ ?_
    change grpHomEquivGrp''Hom M.str M.str (PresModelHom.toHom (𝟙 M)) x = x
    rw [grpHomEquivGrp''Hom_apply M.str M.str]; rfl
  map_comp {X Y Z} f g := by
    apply PresModelHom.ext; refine DFunLike.ext _ _ fun x ↦ ?_
    change grpHomEquivGrp''Hom X.str Z.str (PresModelHom.toHom (f ≫ g)) x =
      grpHomEquivGrp''Hom Y.str Z.str g.toHom (grpHomEquivGrp''Hom X.str Y.str f.toHom x)
    rw [grpHomEquivGrp''Hom_apply X.str Z.str, grpHomEquivGrp''Hom_apply Y.str Z.str,
      grpHomEquivGrp''Hom_apply X.str Y.str]; rfl

theorem grpToGrp''Functor_obj_def (M : PresModel.{0, w} grpPres) :
    grpToGrp''Functor.obj M =
      ⟨M.carrier, toGrp''Structure M.str, isPresModel_toGrp''Structure M.str M.isModel⟩ := by rfl
@[simp] theorem grpToGrp''Functor_obj_carrier (M : PresModel.{0, w} grpPres) :
    (grpToGrp''Functor.obj M).carrier = M.carrier := by rfl
theorem grpToGrp''Functor_map_apply {M N : PresModel.{0, w} grpPres} (f : M ⟶ N) (x : M) :
    (grpToGrp''Functor.map f).toHom x = f.toHom x := by
  change grpHomEquivGrp''Hom M.str N.str f.toHom x = f.toHom x
  exact grpHomEquivGrp''Hom_apply M.str N.str f.toHom x

/-- Functor restricting `grpPres''`-models to `grpPres`-models over `Type w` (Footnote 4). -/
@[expose] noncomputable def grp''ToGrpFunctor :
    PresModel.{0, w} grpPres'' ⥤ PresModel.{0, w} grpPres where
  obj M := ⟨M.carrier, toGrpStructure M.str, isPresModel_toGrpStructure M.str M.isModel⟩
  map {M N} f := ⟨grp''HomToGrpHom M.str N.str f.toHom⟩
  map_id M := by
    apply PresModelHom.ext; refine DFunLike.ext _ _ fun x ↦ ?_
    change grp''HomToGrpHom M.str M.str (PresModelHom.toHom (𝟙 M)) x = x
    rw [grp''HomToGrpHom_apply M.str M.str]; rfl
  map_comp {X Y Z} f g := by
    apply PresModelHom.ext; refine DFunLike.ext _ _ fun x ↦ ?_
    change grp''HomToGrpHom X.str Z.str (PresModelHom.toHom (f ≫ g)) x =
      grp''HomToGrpHom Y.str Z.str g.toHom (grp''HomToGrpHom X.str Y.str f.toHom x)
    rw [grp''HomToGrpHom_apply X.str Z.str, grp''HomToGrpHom_apply Y.str Z.str,
      grp''HomToGrpHom_apply X.str Y.str]; rfl

theorem grp''ToGrpFunctor_obj_def (M : PresModel.{0, w} grpPres'') :
    grp''ToGrpFunctor.obj M =
      ⟨M.carrier, toGrpStructure M.str, isPresModel_toGrpStructure M.str M.isModel⟩ := by rfl
@[simp] theorem grp''ToGrpFunctor_obj_carrier (M : PresModel.{0, w} grpPres'') :
    (grp''ToGrpFunctor.obj M).carrier = M.carrier := by rfl
theorem grp''ToGrpFunctor_map_apply {M N : PresModel.{0, w} grpPres''} (f : M ⟶ N) (x : M) :
    (grp''ToGrpFunctor.map f).toHom x = f.toHom x := by
  change grp''HomToGrpHom M.str N.str f.toHom x = f.toHom x
  exact grp''HomToGrpHom_apply M.str N.str f.toHom x

theorem grpToGrp''Functor_comp_grp''ToGrpFunctor :
    grpToGrp''Functor.{w} ⋙ grp''ToGrpFunctor.{w} = 𝟭 (PresModel.{0, w} grpPres) := by
  refine CategoryTheory.Functor.ext (fun M ↦ ?_) (fun M N f ↦ ?_)
  · cases M with | mk carrier str isModel =>
      simp only [Functor.comp_obj, Functor.id_obj, grpToGrp''Functor_obj_def,
        grp''ToGrpFunctor_obj_def]
      exact presModel_mk_eq (toGrpStructure_toGrp''Structure str) _ _
  · apply PresModelHom.ext; apply DFunLike.ext; intro x
    refine (grp''ToGrpFunctor_map_apply (grpToGrp''Functor.map f) x).trans
      ((grpToGrp''Functor_map_apply f x).trans ?_)
    change f.toHom x =
      (eqToHom _ : (𝟭 (PresModel.{0, w} grpPres)).obj N ⟶
        (grpToGrp''Functor.{w} ⋙ grp''ToGrpFunctor.{w}).obj N).toHom
        (f.toHom ((eqToHom _ : (grpToGrp''Functor.{w} ⋙ grp''ToGrpFunctor.{w}).obj M ⟶
          (𝟭 (PresModel.{0, w} grpPres)).obj M).toHom x))
    rw [presModel_eqToHom_apply, presModel_eqToHom_apply]; rfl

theorem grp''ToGrpFunctor_comp_grpToGrp''Functor :
    grp''ToGrpFunctor.{w} ⋙ grpToGrp''Functor.{w} = 𝟭 (PresModel.{0, w} grpPres'') := by
  refine CategoryTheory.Functor.ext (fun M ↦ ?_) (fun M N f ↦ ?_)
  · cases M with | mk carrier str isModel =>
      simp only [Functor.comp_obj, Functor.id_obj, grp''ToGrpFunctor_obj_def,
        grpToGrp''Functor_obj_def]
      exact presModel_mk_eq (toGrp''Structure_toGrpStructure str isModel) _ _
  · apply PresModelHom.ext; apply DFunLike.ext; intro x
    refine (grpToGrp''Functor_map_apply (grp''ToGrpFunctor.map f) x).trans
      ((grp''ToGrpFunctor_map_apply f x).trans ?_)
    change f.toHom x =
      (eqToHom _ : (𝟭 (PresModel.{0, w} grpPres'')).obj N ⟶
        (grp''ToGrpFunctor.{w} ⋙ grpToGrp''Functor.{w}).obj N).toHom
        (f.toHom ((eqToHom _ : (grp''ToGrpFunctor.{w} ⋙ grpToGrp''Functor.{w}).obj M ⟶
          (𝟭 (PresModel.{0, w} grpPres'')).obj M).toHom x))
    rw [presModel_eqToHom_apply, presModel_eqToHom_apply]; rfl

theorem grpToGrp''Functor_comp_forget :
    grpToGrp''Functor.{w} ⋙ CategoryTheory.forget (PresModel.{0, w} grpPres'') =
      CategoryTheory.forget (PresModel.{0, w} grpPres) := by
  refine CategoryTheory.Functor.ext (fun M ↦ ?_) (fun M N f ↦ ?_)
  · exact grpToGrp''Functor_obj_carrier M
  · ext x; simp only [Functor.comp_map]; exact grpToGrp''Functor_map_apply f x

theorem grp''ToGrpFunctor_comp_forget :
    grp''ToGrpFunctor.{w} ⋙ CategoryTheory.forget (PresModel.{0, w} grpPres) =
      CategoryTheory.forget (PresModel.{0, w} grpPres'') := by
  refine CategoryTheory.Functor.ext (fun M ↦ ?_) (fun M N f ↦ ?_)
  · exact grp''ToGrpFunctor_obj_carrier M
  · ext x; simp only [Functor.comp_map]; exact grp''ToGrpFunctor_map_apply f x

/-- **Footnote 4 (`ms.tex:754-759`)**: strict isomorphism of categories between
`PresModel.{0, w} grpPres` and `PresModel.{0, w} grpPres''` in `CategoryTheory.Cat`. -/
noncomputable def grpPresCatIsoGrpPres''Cat :
    CategoryTheory.Cat.of (PresModel.{0, w} grpPres) ≅
      CategoryTheory.Cat.of (PresModel.{0, w} grpPres'') where
  hom := grpToGrp''Functor.toCatHom
  inv := grp''ToGrpFunctor.toCatHom
  hom_inv_id := by
    apply CategoryTheory.Cat.ext
    simpa [Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor] using
      grpToGrp''Functor_comp_grp''ToGrpFunctor.{w}
  inv_hom_id := by
    apply CategoryTheory.Cat.ext
    simpa [Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor] using
      grp''ToGrpFunctor_comp_grpToGrp''Functor.{w}

theorem grpPresCatIsoGrpPres''Cat_def : grpPresCatIsoGrpPres''Cat.{w} =
    ⟨grpToGrp''Functor.toCatHom, grp''ToGrpFunctor.toCatHom,
      by apply CategoryTheory.Cat.ext; simpa [Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor] using
        grpToGrp''Functor_comp_grp''ToGrpFunctor.{w},
      by apply CategoryTheory.Cat.ext; simpa [Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor] using
        grp''ToGrpFunctor_comp_grpToGrp''Functor.{w}⟩ := by rfl
@[simp] theorem grpPresCatIsoGrpPres''Cat_hom_toFunctor :
    grpPresCatIsoGrpPres''Cat.{w}.hom.toFunctor = grpToGrp''Functor.{w} := by rfl
@[simp] theorem grpPresCatIsoGrpPres''Cat_inv_toFunctor :
    grpPresCatIsoGrpPres''Cat.{w}.inv.toFunctor = grp''ToGrpFunctor.{w} := by rfl

end TwoUnitPresentation

end Papers.arxiv_2004_10983
