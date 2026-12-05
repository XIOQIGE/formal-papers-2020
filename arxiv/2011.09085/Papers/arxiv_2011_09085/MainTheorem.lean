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

public import PaperLib.CategoryTheory.Logic.SetTriposModels
public import PaperLib.Logic.ProofTheory.ImplicativeAlgebra.Krivine
public import Papers.arxiv_2011_09085.ExtractedAlgebra

/-!
# Completeness of Implicative Triposes and Krivine Realizability for Classical Triposes

Formalizes Section 1.2 and Sections 3.7–3.8 of Alexandre Miquel, *Implicative algebras II:
completeness w.r.t. Set-based triposes* (`arXiv:2011.09085v1`, `intro.tex` lines 18–20, 244–299
and `impalg.tex` lines 546–592), under standard Lean axioms, together with joint non-vacuity checks
on the classical power-set tripos and the three-element chain localic tripos.

## Main declarations

- **Fiberwise and natural tripos isomorphism (`impalg.tex`, §3.7, lines 546–578)**:
  `extractedFiberOrderIso`, `extractedFiberOrderIso_apply_mk`,
  `extractedFiberOrderIso_symm_eq_iff`, `extractedFiberOrderIso_reindex`, `extractedTriposIso`,
  `extractedTriposIso_hom_app_mk`, `isTriposIso_extractedTripos`.
- **Main completeness theorem (`intro.tex`, lines 18–20, )**:
  `setTripos_iso_implicativeTripos`, `setTripos_isTriposIso_implicativeTripos`.
- **Classical completeness w.r.t. Krivine triposes (`impalg.tex`, §3.8, lines 579–592)**:
  `classicalSetTripos_iso_krivineTripos`, `classicalBoolTripos_iso_krivineBoolTripos`.
- **Joint non-vacuity checks**:
  `finThreeFrame_implicativeTripos_nontrivial_nonclassical`,
  `powerSetBool_krivineTripos_nontrivial`.
-/

public section

namespace Papers.arxiv_2011_09085

universe u

open CategoryTheory Opposite ImplicativeAlgebra Krivine

/-! ### Constructing the Isomorphism (`P' ≅ P`) -/

section ExtractedIso

variable {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P] {Sigma : Type u}
  {tr : P.obj (op Sigma)}

/-- Fiberwise order isomorphism between `FiberQuot (extractedSeparator htr) X` and `P(X)`
induced by `cdecode htr : (X → ImpCarrier htr) → P(X)`. -/
noncomputable def extractedFiberOrderIso (htr : SetTripos.IsGenericPredicate P tr) (X : Type u) :
    ImplicativeAlgebra.FiberQuot (extractedSeparator htr) X ≃o P.obj (op X) where
  toFun := ImplicativeAlgebra.FiberQuot.lift (extractedSeparator htr) (cdecode htr)
    fun a b ⟨h₁, h₂⟩ ↦
      le_antisymm ((characSeparA htr a b).mpr h₁) ((characSeparA htr b a).mpr h₂)
  invFun p := ImplicativeAlgebra.FiberQuot.mk (extractedSeparator htr)
    (surjective_cdecode htr X p).choose
  left_inv q := by
    obtain ⟨a, rfl⟩ := ImplicativeAlgebra.FiberQuot.mk_surjective (extractedSeparator htr) q
    simp only [ImplicativeAlgebra.FiberQuot.lift_mk]
    have hspec : cdecode htr (surjective_cdecode htr X (cdecode htr a)).choose = cdecode htr a :=
      (surjective_cdecode htr X (cdecode htr a)).choose_spec
    rw [ImplicativeAlgebra.FiberQuot.mk_eq_mk_iff]
    exact ⟨(characSeparA htr _ a).mp hspec.le, (characSeparA htr a _).mp hspec.symm.le⟩
  right_inv p := by
    simp only [ImplicativeAlgebra.FiberQuot.lift_mk]
    exact (surjective_cdecode htr X p).choose_spec
  map_rel_iff' {q₁ q₂} := by
    obtain ⟨a, rfl⟩ := ImplicativeAlgebra.FiberQuot.mk_surjective (extractedSeparator htr) q₁
    obtain ⟨b, rfl⟩ := ImplicativeAlgebra.FiberQuot.mk_surjective (extractedSeparator htr) q₂
    simp only [Equiv.coe_fn_mk, ImplicativeAlgebra.FiberQuot.lift_mk,
      ImplicativeAlgebra.FiberQuot.mk_le_mk_iff]
    exact characSeparA htr a b

/-- Forward action of `extractedFiberOrderIso` on a quotient representative `mk _ a`. -/
@[simp, grind =]
theorem extractedFiberOrderIso_apply_mk (htr : SetTripos.IsGenericPredicate P tr)
    {X : Type u} (a : X → ImpCarrier htr) :
    extractedFiberOrderIso htr X (ImplicativeAlgebra.FiberQuot.mk (extractedSeparator htr) a) =
      cdecode htr a := by
  change ImplicativeAlgebra.FiberQuot.lift (extractedSeparator htr) (cdecode htr) _
    (ImplicativeAlgebra.FiberQuot.mk (extractedSeparator htr) a) = _
  rw [ImplicativeAlgebra.FiberQuot.lift_mk]

/-- Inverse characterization for `extractedFiberOrderIso`. -/
theorem extractedFiberOrderIso_symm_eq_iff (htr : SetTripos.IsGenericPredicate P tr)
    {X : Type u} {p : P.obj (op X)} {a : X → ImpCarrier htr} :
    (extractedFiberOrderIso htr X).symm p =
        ImplicativeAlgebra.FiberQuot.mk (extractedSeparator htr) a ↔
      cdecode htr a = p := by
  rw [(extractedFiberOrderIso htr X).symm_apply_eq, extractedFiberOrderIso_apply_mk, eq_comm]

/-- `extractedFiberOrderIso` commutes with reindexing along every map `f : X → Y`. -/
theorem extractedFiberOrderIso_reindex (htr : SetTripos.IsGenericPredicate P tr)
    {X Y : Type u} (f : X → Y)
    (q : (ImplicativeAlgebra.triposFunctor (ImpCarrier htr)
      (extractedSeparator htr)).obj (op Y)) :
    extractedFiberOrderIso htr X
        (SetTripos.reindex
          (ImplicativeAlgebra.triposFunctor (ImpCarrier htr) (extractedSeparator htr)) f q) =
      SetTripos.reindex P f (extractedFiberOrderIso htr Y q) := by
  obtain ⟨b, rfl⟩ := ImplicativeAlgebra.FiberQuot.mk_surjective (extractedSeparator htr) q
  rw [ImplicativeAlgebra.reindex_triposFunctor_mk, extractedFiberOrderIso_apply_mk,
    extractedFiberOrderIso_apply_mk, cdecode_comp]

/-- Natural isomorphism between the implicative tripos induced by
`(ImpCarrier htr, extractedSeparator htr)` and `P`. -/
noncomputable def extractedTriposIso (htr : SetTripos.IsGenericPredicate P tr) :
    ImplicativeAlgebra.triposFunctor (ImpCarrier htr) (extractedSeparator htr) ≅ P :=
  SetTripos.natIsoOfOrderIso (extractedFiberOrderIso htr)
    (fun f q ↦ extractedFiberOrderIso_reindex htr f q)

/-- Componentwise evaluation of `(extractedTriposIso htr).hom` on a quotient representative. -/
@[simp, grind =]
theorem extractedTriposIso_hom_app_mk (htr : SetTripos.IsGenericPredicate P tr)
    {X : Type u} (a : X → ImpCarrier htr) :
    (extractedTriposIso htr).hom.app (op X)
        (ImplicativeAlgebra.FiberQuot.mk (extractedSeparator htr) a) =
      cdecode htr a := by
  exact (SetTripos.natIsoOfOrderIso_hom_app_apply
    (P := ImplicativeAlgebra.triposFunctor (ImpCarrier htr) (extractedSeparator htr))
    (P' := P) (extractedFiberOrderIso htr) (fun f q ↦ extractedFiberOrderIso_reindex htr f q) X
    (ImplicativeAlgebra.FiberQuot.mk (extractedSeparator htr) a)).trans
    (extractedFiberOrderIso_apply_mk htr a)

/-- The implicative tripos induced by `(ImpCarrier htr, extractedSeparator htr)` is isomorphic to
`P` in the sense of `IsTriposIso`. -/
theorem isTriposIso_extractedTripos (htr : SetTripos.IsGenericPredicate P tr) :
    IsTriposIso (ImplicativeAlgebra.triposFunctor (ImpCarrier htr) (extractedSeparator htr)) P :=
  (isTriposIso_iff _ _).mpr ⟨extractedTriposIso htr⟩

end ExtractedIso

/-! ### Completeness of Implicative Triposes -/

/-- Every `Set`-based tripos `P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}` is naturally isomorphic to an
implicative tripos `ImplicativeAlgebra.triposFunctor A S`. -/
theorem setTripos_iso_implicativeTripos (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P] :
    ∃ (A : Type u) (_ : ImplicativeStructure A) (S : Set A)
      (_ : ImplicativeAlgebra.IsSeparator A S),
      Nonempty (P ≅ ImplicativeAlgebra.triposFunctor A S) := by
  let htr := SetTripos.isGenericPredicate_genericPred P
  exact ⟨ImpCarrier htr, inferInstance, extractedSeparator htr, inferInstance,
    ⟨(extractedTriposIso htr).symm⟩⟩

/-- Symmetric `IsTriposIso` completeness formulation: every `Set`-based tripos `P` is isomorphic
to the implicative tripos of some implicative algebra `(A, S)`. -/
theorem setTripos_isTriposIso_implicativeTripos (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P] :
    ∃ (A : Type u) (_ : ImplicativeStructure A) (S : Set A)
      (_ : ImplicativeAlgebra.IsSeparator A S),
      IsTriposIso P (ImplicativeAlgebra.triposFunctor A S) := by
  obtain ⟨A, instA, S, instS, h⟩ := setTripos_iso_implicativeTripos P
  exact ⟨A, instA, S, instS, (isTriposIso_iff _ _).mpr h⟩

/-! ### Completeness of Krivine Triposes for Classical Triposes -/

/-- Every classical `Set`-based tripos `P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}` is naturally isomorphic
to the Krivine tripos `K.triposFunctor` of some abstract Krivine structure `K`. -/
theorem classicalSetTripos_iso_krivineTripos (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u})
    [IsSetTripos P] [IsClassicalSetTripos P] :
    ∃ K : AbstractKrivineStructure.{u, u}, Nonempty (P ≅ K.triposFunctor) := by
  let htr := SetTripos.isGenericPredicate_genericPred P
  let K := ImplicativeAlgebra.toAbstractKrivineStructure (ImpCarrier htr) (extractedSeparator htr)
  exact ⟨K, ⟨(extractedTriposIso htr).symm ≪≫
    ImplicativeAlgebra.triposIsoKrivineTripos (ImpCarrier htr) (extractedSeparator htr)⟩⟩

/-- Every classical tripos `P_B : (Type u)ᵒᵖ ⥤ BoolAlg.{u}` (whose post-composition with
`forget₂ BoolAlg HeytAlg` is a `Set`-based tripos) is naturally isomorphic in
`(Type u)ᵒᵖ ⥤ BoolAlg.{u}` to the Boolean Krivine tripos `K.boolTriposFunctor` of some abstract
Krivine structure `K`. -/
theorem classicalBoolTripos_iso_krivineBoolTripos (P_B : (Type u)ᵒᵖ ⥤ BoolAlg.{u})
    [IsSetTripos (P_B ⋙ forget₂ BoolAlg HeytAlg)] :
    ∃ K : AbstractKrivineStructure.{u, u}, Nonempty (P_B ≅ K.boolTriposFunctor) := by
  let P := P_B ⋙ forget₂ BoolAlg HeytAlg
  let htr := SetTripos.isGenericPredicate_genericPred P
  let K := ImplicativeAlgebra.toAbstractKrivineStructure (ImpCarrier htr) (extractedSeparator htr)
  let φ : P_B ⋙ forget₂ BoolAlg HeytAlg ≅ K.boolTriposFunctor ⋙ forget₂ BoolAlg HeytAlg :=
    (extractedTriposIso htr).symm ≪≫
      ImplicativeAlgebra.triposIsoKrivineTripos (ImpCarrier htr) (extractedSeparator htr)
  exact ⟨K, ⟨SetTripos.boolNatIsoOfHeytIso φ⟩⟩

/-! ### Joint Non-Vacuity Checks -/

/-- Joint non-vacuity check in the intuitionistic regime: applying the completeness construction to
the three-element chain localic tripos `SetTripos.finThreeFrameFunctor.{u}` yields a nontrivial,
non-classical implicative tripos naturally isomorphic to `SetTripos.finThreeFrameFunctor.{u}`. -/
theorem finThreeFrame_implicativeTripos_nontrivial_nonclassical :
    ∃ (A : Type u) (_ : ImplicativeStructure A) (S : Set A)
      (_ : ImplicativeAlgebra.IsSeparator A S),
      Nonempty (SetTripos.finThreeFrameFunctor.{u} ≅ ImplicativeAlgebra.triposFunctor A S) ∧
      Nontrivial ((ImplicativeAlgebra.triposFunctor A S).obj (op PUnit.{u + 1})) ∧
      ¬ IsClassicalSetTripos (ImplicativeAlgebra.triposFunctor A S) := by
  let htr := SetTripos.isGenericPredicate_genericPred SetTripos.finThreeFrameFunctor.{u}
  let φ : SetTripos.finThreeFrameFunctor.{u} ≅
      ImplicativeAlgebra.triposFunctor (ImpCarrier htr) (extractedSeparator htr) :=
    (extractedTriposIso htr).symm
  have hnt_src : Nontrivial (SetTripos.finThreeFrameFunctor.{u}.obj (op PUnit.{u + 1})) :=
    SetTripos.nontrivial_finThreeFrameFunctor_obj PUnit.{u + 1}
  have hnt_tgt : Nontrivial
      ((ImplicativeAlgebra.triposFunctor (ImpCarrier htr) (extractedSeparator htr)).obj
        (op PUnit.{u + 1})) := by
    let e := SetTripos.orderIsoOfNatIso φ PUnit.{u + 1}
    obtain ⟨x, y, hxy⟩ := hnt_src
    exact ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩
  have hnot_cl : ¬ IsClassicalSetTripos
      (ImplicativeAlgebra.triposFunctor (ImpCarrier htr) (extractedSeparator htr)) := by
    intro hcl
    apply SetTripos.not_isClassicalSetTripos_finThreeFrameFunctor.{u}
    refine (isClassicalSetTripos_iff_peirce SetTripos.finThreeFrameFunctor.{u}).mpr fun X p q ↦ ?_
    let e := SetTripos.orderIsoOfNatIso φ X
    have hpeirce := IsClassicalSetTripos.peirce
      (ImplicativeAlgebra.triposFunctor (ImpCarrier htr) (extractedSeparator htr)) X (e p) (e q)
    have hinv := congrArg e.symm hpeirce
    have hhimp : ∀ a b, e.symm (a ⇨ b) = e.symm a ⇨ e.symm b := orderIso_map_himp e.symm
    have htop : e.symm
        (⊤ : (ImplicativeAlgebra.triposFunctor (ImpCarrier htr)
          (extractedSeparator htr)).obj (op X)) = ⊤ :=
      map_top e.symm
    simpa only [hhimp, htop, OrderIso.symm_apply_apply] using hinv
  exact ⟨ImpCarrier htr, inferInstance, extractedSeparator htr, inferInstance,
    ⟨φ⟩, hnt_tgt, hnot_cl⟩

/-- Joint non-vacuity check in the classical regime: applying completeness for Boolean triposes to
the classical power-set tripos `SetTripos.powerSetBoolFunctor.{u}` yields an abstract Krivine
structure `K` whose Boolean Krivine tripos is naturally isomorphic to
`SetTripos.powerSetBoolFunctor.{u}` and has a nontrivial Boolean fiber over `PUnit.{u + 1}`. -/
theorem powerSetBool_krivineTripos_nontrivial :
    ∃ K : AbstractKrivineStructure.{u, u},
      Nonempty (SetTripos.powerSetBoolFunctor.{u} ≅ K.boolTriposFunctor) ∧
      Nontrivial (K.boolTriposFunctor.obj (op PUnit.{u + 1})) := by
  let htr := SetTripos.isGenericPredicate_genericPred SetTripos.powerSetFunctor.{u}
  let K := ImplicativeAlgebra.toAbstractKrivineStructure (ImpCarrier htr) (extractedSeparator htr)
  let φHeyt : SetTripos.powerSetFunctor.{u} ≅
      K.boolTriposFunctor ⋙ forget₂ BoolAlg HeytAlg :=
    (extractedTriposIso htr).symm ≪≫
      ImplicativeAlgebra.triposIsoKrivineTripos (ImpCarrier htr) (extractedSeparator htr)
  let φ : SetTripos.powerSetBoolFunctor.{u} ≅ K.boolTriposFunctor :=
    SetTripos.boolNatIsoOfHeytIso φHeyt
  have hnt_src : Nontrivial (SetTripos.powerSetFunctor.{u}.obj (op PUnit.{u + 1})) :=
    ⟨⟨(∅ : Set PUnit.{u + 1}), (Set.univ : Set PUnit.{u + 1}), fun h ↦ by
      have hm : PUnit.unit.{u + 1} ∈ (∅ : Set PUnit.{u + 1}) :=
        h ▸ Set.mem_univ PUnit.unit.{u + 1}
      exact hm⟩⟩
  have hnt_tgt : Nontrivial (K.boolTriposFunctor.obj (op PUnit.{u + 1})) := by
    let e := SetTripos.orderIsoOfNatIso φHeyt PUnit.{u + 1}
    obtain ⟨x, y, hxy⟩ := hnt_src
    exact ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩
  exact ⟨K, ⟨φ⟩, hnt_tgt⟩

end Papers.arxiv_2011_09085
