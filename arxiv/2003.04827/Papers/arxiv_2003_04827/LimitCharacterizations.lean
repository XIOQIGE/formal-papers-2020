module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, David Jaz Myers,
   "Dirichlet Polynomials form a Topos", arXiv:2003.04827, https://arxiv.org/abs/2003.04827.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04827.Defs
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Finset.Image

import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Limit Characterizations of Polynomial and Dirichlet Functors

Formalizes the limit and colimit characterizations of polynomial and Dirichlet functors from
Spivak and Myers, *Dirichlet Polynomials form a Topos* (`arXiv:2003.04827`), using standard
Lean axioms:
- Connected limits commute with finite sums in `FintypeCat` (shared helper for `polySum` and
  `dirSum`).
- Theorems 1.2 and 4.8 (`dirichlet_tfae` and standalone biconditionals): a functor
  `FintypeCatᵒᵖ ⥤ FintypeCat` is Dirichlet iff it preserves connected limits, iff it preserves
  wide pullbacks, iff it preserves finite wide pullbacks, iff it sends connected colimits to
  limits.
- Theorem 1.1 (`polynomial_tfae`, Kock 2012, and standalone biconditionals): a functor
  `FintypeCat ⥤ FintypeCat` is polynomial iff it preserves connected limits, iff it preserves
  wide pullbacks, iff it preserves finite wide pullbacks, iff it preserves binary pullbacks.
- Concrete non-vacuity and negative sharpness witnesses (`polyExample`, `dirExample`,
  `covariantPowerset`, `constBoolPresheaf`).
-/

public section

namespace Papers.arxiv_2003_04827

universe u w w'

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Connected limits commute with finite sums in `FintypeCat` -/

private lemma tfae_of_cycle4 {a b c d : Prop}
    (hab : a → b) (hbc : b → c) (hcd : c → d) (hda : d → a) :
    List.TFAE [a, b, c, d] :=
  List.tfae_of_forall (b := a) fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact ⟨hda ∘ hcd ∘ hbc, hab⟩
    · exact ⟨hda ∘ hcd, hbc ∘ hab⟩
    · exact ⟨hda, hcd ∘ hbc ∘ hab⟩

private lemma tfae_of_cycle5 {a b c d e : Prop}
    (hab : a → b) (hbc : b → c) (hcd : c → d) (hde : d → e) (hea : e → a) :
    List.TFAE [a, b, c, d, e] :=
  List.tfae_of_forall (b := a) fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact ⟨hea ∘ hde ∘ hcd ∘ hbc, hab⟩
    · exact ⟨hea ∘ hde ∘ hcd, hbc ∘ hab⟩
    · exact ⟨hea ∘ hde, hcd ∘ hbc ∘ hab⟩
    · exact ⟨hea, hde ∘ hcd ∘ hbc ∘ hab⟩

private noncomputable def fintypeCat_isLimit_of_existsUnique {J : Type w} [Category.{w'} J]
    {K : J ⥤ FintypeCat.{u}} (c : Cone K)
    (h : ∀ s : ∀ j, K.obj j, (∀ {j₁ j₂ : J} (f : j₁ ⟶ j₂), K.map f (s j₁) = s j₂) →
      ∃! x : c.pt, ∀ j, c.π.app j x = s j) :
    IsLimit c where
  lift t := FintypeCat.homMk fun y ↦
    (h (fun j ↦ t.π.app j y) fun f ↦ by
      change (t.π.app _ ≫ K.map f) y = t.π.app _ y; rw [t.w f]).choose
  fac t j := FintypeCat.hom_ext _ _ fun y ↦
    (h (fun j' ↦ t.π.app j' y) fun f ↦ by
      change (t.π.app _ ≫ K.map f) y = t.π.app _ y; rw [t.w f]).choose_spec.1 j
  uniq t m hm := FintypeCat.hom_ext _ _ fun y ↦
    (h (fun j' ↦ t.π.app j' y) fun f ↦ by
      change (t.π.app _ ≫ K.map f) y = t.π.app _ y; rw [t.w f]).choose_spec.2
      (m y) fun j ↦ congrArg (fun φ ↦ φ y) (hm j)

private lemma poly_hom_eq_of_sigma_eq {I : FintypeCat.{u}} {p : I → FintypeCat.{u}}
    {X : FintypeCat.{u}} {i₀ i₁ i₂ : I} {g₁ : p i₁ ⟶ X} {g₂ : p i₂ ⟶ X}
    (h : (⟨i₁, g₁⟩ : (i : I) × (p i ⟶ X)) = ⟨i₂, g₂⟩) (h₁ : i₁ = i₀) (h₂ : i₂ = i₀) :
    eqToHom (congrArg p h₁.symm) ≫ g₁ = eqToHom (congrArg p h₂.symm) ≫ g₂ := by
  subst h₁ h₂; simp only [eqToHom_refl, Category.id_comp]
  exact eq_of_heq (Sigma.ext_iff.mp h).2

private lemma poly_sigma_eq_of_eqToHom {I : FintypeCat.{u}} {p : I → FintypeCat.{u}}
    {X : FintypeCat.{u}} {i₀ i₁ : I} {g₀ : p i₀ ⟶ X} {g₁ : p i₁ ⟶ X}
    (h₁ : i₁ = i₀) (hg : g₀ = eqToHom (congrArg p h₁.symm) ≫ g₁) :
    (⟨i₀, g₀⟩ : (i : I) × (p i ⟶ X)) = ⟨i₁, g₁⟩ := by
  subst h₁ hg; simp only [eqToHom_refl, Category.id_comp]

private lemma dir_hom_eq_of_sigma_eq {I : FintypeCat.{u}} {d : I → FintypeCat.{u}}
    {X : FintypeCat.{u}} {i₀ i₁ i₂ : I} {g₁ : X ⟶ d i₁} {g₂ : X ⟶ d i₂}
    (h : (⟨i₁, g₁⟩ : (i : I) × (X ⟶ d i)) = ⟨i₂, g₂⟩) (h₁ : i₁ = i₀) (h₂ : i₂ = i₀) :
    g₁ ≫ eqToHom (congrArg d h₁) = g₂ ≫ eqToHom (congrArg d h₂) := by
  subst h₁ h₂; simp only [eqToHom_refl, Category.comp_id]
  exact eq_of_heq (Sigma.ext_iff.mp h).2

private lemma dir_sigma_eq_of_eqToHom {I : FintypeCat.{u}} {d : I → FintypeCat.{u}}
    {X : FintypeCat.{u}} {i₀ i₁ : I} {g₀ : X ⟶ d i₀} {g₁ : X ⟶ d i₁}
    (h₁ : i₁ = i₀) (hg : g₀ = g₁ ≫ eqToHom (congrArg d h₁)) :
    (⟨i₀, g₀⟩ : (i : I) × (X ⟶ d i)) = ⟨i₁, g₁⟩ := by
  subst h₁ hg; simp only [eqToHom_refl, Category.comp_id]

/-- A polynomial functor `polySum p` preserves all connected limits. -/
theorem preservesLimitsOfShape_polySum {I : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (J : Type w) [Category.{w'} J] [IsConnected J] :
    PreservesLimitsOfShape J (polySum p) where
  preservesLimit {F} :=
    ⟨fun {c} hc ↦ ⟨fintypeCat_isLimit_of_existsUnique ((polySum p).mapCone c) fun s hs ↦ by
      have hconst : ∀ j₁ j₂ : J, (s j₁).1 = (s j₂).1 :=
        constant_of_preserves_morphisms (fun j ↦ (s j).1) fun _ _ f ↦ congrArg Sigma.fst (hs f)
      let j₀ : J := Classical.arbitrary J
      let i₀ : I := (s j₀).1
      let cs : Cone F :=
        { pt := p i₀
          π :=
            { app := fun j ↦ eqToHom (congrArg p (hconst j j₀).symm) ≫ (s j).2
              naturality := fun {j₁ j₂} f ↦ by
                simpa using (poly_hom_eq_of_sigma_eq (hs f) (hconst j₁ j₀) (hconst j₂ j₀)).symm } }
      refine ⟨⟨i₀, hc.lift cs⟩, fun j ↦ poly_sigma_eq_of_eqToHom (hconst j j₀) (hc.fac cs j),
        fun ⟨i', g'⟩ hg' ↦ ?_⟩
      have hi' : i' = i₀ := congrArg Sigma.fst (hg' j₀)
      subst hi'
      exact congrArg (Sigma.mk i₀) (by
        simpa using hc.uniq cs g' fun j ↦ poly_hom_eq_of_sigma_eq (hg' j) rfl (hconst j j₀))⟩⟩

/-- A Dirichlet functor `dirSum d` preserves all connected limits. -/
theorem preservesLimitsOfShape_dirSum {I : FintypeCat.{u}} (d : I → FintypeCat.{u})
    (J : Type w) [Category.{w'} J] [IsConnected J] :
    PreservesLimitsOfShape J (dirSum d) where
  preservesLimit {F} :=
    ⟨fun {c} hc ↦ ⟨fintypeCat_isLimit_of_existsUnique ((dirSum d).mapCone c) fun s hs ↦ by
      have hconst : ∀ j₁ j₂ : J, (s j₁).1 = (s j₂).1 :=
        constant_of_preserves_morphisms (fun j ↦ (s j).1) fun _ _ f ↦ congrArg Sigma.fst (hs f)
      let j₀ : J := Classical.arbitrary J
      let i₀ : I := (s j₀).1
      let cs : Cone F :=
        { pt := op (d i₀)
          π :=
            { app := fun j ↦ ((s j).2 ≫ eqToHom (congrArg d (hconst j j₀))).op
              naturality := fun {j₁ j₂} f ↦ Quiver.Hom.unop_inj <| by
                simpa using (dir_hom_eq_of_sigma_eq (hs f) (hconst j₁ j₀) (hconst j₂ j₀)).symm } }
      refine ⟨⟨i₀, (hc.lift cs).unop⟩, fun j ↦
          dir_sigma_eq_of_eqToHom (hconst j j₀) (congrArg Quiver.Hom.unop (hc.fac cs j)),
        fun ⟨i', g'⟩ hg' ↦ ?_⟩
      have hi' : i' = i₀ := congrArg Sigma.fst (hg' j₀)
      subst hi'
      exact congrArg (Sigma.mk i₀) (congrArg Quiver.Hom.unop <| hc.uniq cs g'.op fun j ↦
        Quiver.Hom.unop_inj (dir_hom_eq_of_sigma_eq (hg' j) rfl (hconst j j₀)))⟩⟩

/-- Any polynomial functor preserves connected limits of arbitrary universe size. -/
theorem IsPolynomialFunctor.preservesLimitsOfShape {P : FintypeCat.{u} ⥤ FintypeCat.{u}}
    (hP : IsPolynomialFunctor P) (J : Type w) [Category.{w'} J] [IsConnected J] :
    PreservesLimitsOfShape J P := by
  obtain ⟨I, p, ⟨iso⟩⟩ := hP
  have : PreservesLimitsOfShape J (polySum p) := preservesLimitsOfShape_polySum p J
  exact preservesLimitsOfShape_of_natIso iso.symm

/-- Any Dirichlet functor preserves connected limits of arbitrary universe size. -/
theorem IsDirichletFunctor.preservesLimitsOfShape {D : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}}
    (hD : IsDirichletFunctor D) (J : Type w) [Category.{w'} J] [IsConnected J] :
    PreservesLimitsOfShape J D := by
  obtain ⟨I, d, ⟨iso⟩⟩ := hD
  have : PreservesLimitsOfShape J (dirSum d) := preservesLimitsOfShape_dirSum d J
  exact preservesLimitsOfShape_of_natIso iso.symm

/-! ### 2. Theorems 1.2 & 4.8: Limit characterizations of Dirichlet functors -/

private noncomputable def widePushoutDiagram (X : FintypeCat.{u}) :
    WidePushoutShape X ⥤ FintypeCat.{u} :=
  WidePushoutShape.wideSpan finZero.{u} (fun _ : X ↦ finOne.{u}) fun _ ↦ finZeroToOne.{u}

private noncomputable def widePushoutCocone (X : FintypeCat.{u}) :
    Cocone (widePushoutDiagram X) where
  pt := X
  ι :=
    { app := fun | none => finZeroTo X | some x => finPt x
      naturality := fun j j' f ↦ by
        rcases j with _ | x <;> rcases j' with _ | y <;> cases f
        · change (widePushoutDiagram X).map (𝟙 _) ≫ _ =
            _ ≫ ((CategoryTheory.Functor.const (WidePushoutShape X)).obj X).map (𝟙 _)
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
        · simp [widePushoutDiagram]
        · change (widePushoutDiagram X).map (𝟙 _) ≫ _ =
            _ ≫ ((CategoryTheory.Functor.const (WidePushoutShape X)).obj X).map (𝟙 _)
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id] }

private noncomputable def isColimitWidePushoutCocone (X : FintypeCat.{u}) :
    IsColimit (widePushoutCocone X) where
  desc s := FintypeCat.homMk fun x ↦ s.ι.app (some x) PUnit.unit
  fac s j := by
    cases j with
    | none => exact (finZeroTo_unique _).trans (finZeroTo_unique _).symm
    | some x => exact FintypeCat.hom_ext _ _ fun _ ↦ rfl
  uniq s m hm := FintypeCat.hom_ext _ _ fun x ↦ congrArg (fun φ ↦ φ PUnit.unit) (hm (some x))

private lemma dir_subtype_sigma_ext {I : Type u} {A : Type u} [Finite A] {π : A → I}
    {X : FintypeCat.{u}} {i₁ i₂ : I} {f₁ : X ⟶ FintypeCat.of { a : A // π a = i₁ }}
    {f₂ : X ⟶ FintypeCat.of { a : A // π a = i₂ }}
    (hi : i₁ = i₂) (hf : ∀ x, (f₁ x).1 = (f₂ x).1) :
    (⟨i₁, f₁⟩ : (i : I) × (X ⟶ FintypeCat.of { a : A // π a = i })) = ⟨i₂, f₂⟩ := by
  subst hi; congr 1; exact FintypeCat.hom_ext _ _ fun x ↦ Subtype.ext (hf x)

private lemma isDirichletFunctor_of_widePushout_limit
    (D : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u})
    (h : ∀ X : FintypeCat.{u}, Nonempty (IsLimit (D.mapCone (widePushoutCocone X).op))) :
    IsDirichletFunctor D := by
  let I : FintypeCat.{u} := D.obj (op finZero.{u})
  let d : I → FintypeCat.{u} := fun i ↦
    FintypeCat.of { a : D.obj (op finOne.{u}) // D.map finZeroToOne.{u}.op a = i }
  refine ⟨I, d, ⟨NatIso.ofComponents (fun Xop ↦ ?_) (fun {Xop Yop} g ↦ ?_)⟩⟩
  · let X : FintypeCat.{u} := Xop.unop
    have hlim : IsLimit (D.mapCone (widePushoutCocone X).op) := (h X).some
    let toDir : D.obj Xop ⟶ (dirSum d).obj Xop := FintypeCat.homMk fun u ↦
      ⟨D.map (finZeroTo X).op u, FintypeCat.homMk fun x ↦
        ⟨D.map (finPt x).op u, by
          change (D.map (finPt x).op ≫ D.map finZeroToOne.{u}.op) u = _
          rw [← D.map_comp, ← op_comp, ← finZeroTo_eq_finZeroToOne_comp_finPt]⟩⟩
    let mkCone : (dirSum d).obj Xop → Cone ((widePushoutDiagram X).op ⋙ D) := fun ⟨i, f⟩ ↦
      { pt := finOne.{u}
        π :=
          { app := fun | op none => finPt i | op (some x) => finPt (f x).1
            naturality := fun {j₁ j₂} φ ↦ by
              rcases j₁ with ⟨_ | x⟩ <;> rcases j₂ with ⟨_ | y⟩ <;> obtain ⟨ψ⟩ := φ
              · cases ψ
                change ((CategoryTheory.Functor.const _).obj finOne.{u}).map (𝟙 _) ≫ _ =
                  _ ≫ ((widePushoutDiagram X).op ⋙ D).map (𝟙 _)
                rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                  Category.id_comp, Category.comp_id]
              · cases ψ
              · cases ψ
                change 𝟙 _ ≫ finPt i = finPt (f x).1 ≫ D.map finZeroToOne.{u}.op
                rw [Category.id_comp, finPt_comp, (f x).2]
              · cases ψ
                change ((CategoryTheory.Functor.const _).obj finOne.{u}).map (𝟙 _) ≫ _ =
                  _ ≫ ((widePushoutDiagram X).op ⋙ D).map (𝟙 _)
                rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                  Category.id_comp, Category.comp_id] } }
    let fromDir : (dirSum d).obj Xop ⟶ D.obj Xop :=
      FintypeCat.homMk fun p ↦ (hlim.lift (mkCone p)) PUnit.unit
    refine { hom := toDir, inv := fromDir, hom_inv_id := ?_, inv_hom_id := ?_ }
    · refine FintypeCat.hom_ext _ _ fun u ↦ ?_
      have hu : finPt u = hlim.lift (mkCone (toDir u)) :=
        hlim.uniq (mkCone (toDir u)) (finPt u) fun j ↦ by rcases j with ⟨_ | _⟩ <;> rfl
      exact (congrArg (fun φ ↦ φ PUnit.unit) hu).symm
    · refine FintypeCat.hom_ext _ _ fun ⟨i, f⟩ ↦ ?_
      have h0 : D.map (finZeroTo X).op ((hlim.lift (mkCone ⟨i, f⟩)) PUnit.unit) = i :=
        congrArg (fun φ ↦ φ PUnit.unit) (hlim.fac (mkCone ⟨i, f⟩) (op none))
      refine dir_subtype_sigma_ext h0 fun x ↦ ?_
      exact congrArg (fun φ ↦ φ PUnit.unit) (hlim.fac (mkCone ⟨i, f⟩) (op (some x)))
  · refine FintypeCat.hom_ext _ _ fun u ↦ ?_
    have h0 : D.map (finZeroTo Yop.unop).op (D.map g u) = D.map (finZeroTo Xop.unop).op u := by
      change (D.map g ≫ D.map (finZeroTo Yop.unop).op) u = _
      rw [← D.map_comp]
      exact congrArg (fun φ ↦ D.map φ u) (Quiver.Hom.unop_inj (finZeroTo_comp g.unop))
    refine dir_subtype_sigma_ext h0 fun y ↦ ?_
    change D.map (finPt y).op (D.map g u) = D.map (finPt (g.unop y)).op u
    rw [← FintypeCat.comp_apply, ← D.map_comp]
    exact congrArg (fun φ ↦ D.map φ u) (Quiver.Hom.unop_inj (finPt_comp y g.unop))

/-- Theorems 1.2 and 4.8 (`thm.dir_equiv`): four equivalent characterizations of Dirichlet
functors `FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}` via connected limits and wide pullbacks. -/
theorem dirichlet_tfae (D : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) :
    List.TFAE
      [ IsDirichletFunctor D
      , ∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J D
      , ∀ (ι : Type u), PreservesLimitsOfShape (WidePullbackShape ι) D
      , ∀ (ι : Type u) [Finite ι], PreservesLimitsOfShape (WidePullbackShape ι) D ] := by
  refine tfae_of_cycle4 (fun hD J _ _ ↦ hD.preservesLimitsOfShape J)
    (fun hJ ι ↦ hJ (WidePullbackShape ι)) (fun hι ι _ ↦ hι ι) fun hfin ↦
    isDirichletFunctor_of_widePushout_limit D fun X ↦ by
      have : PreservesLimitsOfShape (WidePullbackShape (X : Type u)) D := hfin X
      have : PreservesLimitsOfShape (WidePushoutShape (X : Type u))ᵒᵖ D :=
        preservesLimitsOfShape_of_equiv (widePushoutShapeOpEquiv (X : Type u)).symm D
      exact ⟨isLimitOfPreserves D (isColimitWidePushoutCocone X).op⟩

/-- A functor `FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}` is Dirichlet iff it preserves all connected
limits. -/
theorem isDirichletFunctor_iff_preserves_connected_limits
    (D : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) :
    IsDirichletFunctor D ↔
      ∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J D :=
  (dirichlet_tfae D).out 1 2

/-- A functor `FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}` is Dirichlet iff it preserves all wide
pullbacks. -/
theorem isDirichletFunctor_iff_preserves_wide_pullbacks
    (D : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) :
    IsDirichletFunctor D ↔ ∀ (ι : Type u), PreservesLimitsOfShape (WidePullbackShape ι) D :=
  (dirichlet_tfae D).out 1 3

/-- A functor `FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}` is Dirichlet iff it preserves all finite wide
pullbacks. -/
theorem isDirichletFunctor_iff_preserves_finite_wide_pullbacks
    (D : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) :
    IsDirichletFunctor D ↔
      ∀ (ι : Type u) [Finite ι], PreservesLimitsOfShape (WidePullbackShape ι) D :=
  (dirichlet_tfae D).out 1 4

/-- Theorem 1.2(3): a functor `FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}` is Dirichlet iff it sends
connected colimits in `FintypeCat.{u}` to limits in `FintypeCat.{u}`. -/
theorem isDirichletFunctor_iff_sends_connected_colimits_to_limits
    (D : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) :
    IsDirichletFunctor D ↔
      ∀ (J : Type u) [SmallCategory J] [IsConnected J] (F : J ⥤ FintypeCat.{u})
        (c : Cocone F), IsColimit c → Nonempty (IsLimit (D.mapCone c.op)) := by
  refine ⟨fun hD J _ _ F c hc ↦ ?_, fun h ↦ ?_⟩
  · have : PreservesLimitsOfShape Jᵒᵖ D := hD.preservesLimitsOfShape Jᵒᵖ
    exact ⟨isLimitOfPreserves D hc.op⟩
  · exact isDirichletFunctor_of_widePushout_limit D fun X ↦
      h (WidePushoutShape (X : Type u)) (widePushoutDiagram X) (widePushoutCocone X)
        (isColimitWidePushoutCocone X)

/-! ### 3. Theorem 1.1: Limit characterizations of polynomial functors (Kock 2012) -/

private lemma isPullback_existsUnique {W X Y Z : FintypeCat.{u}}
    {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (h : IsPullback a b c d) (x : X) (y : Y) (hxy : c x = d y) :
    ∃! w : W, a w = x ∧ b w = y := by
  have hw : finPt x ≫ c = finPt y ≫ d := by simp [hxy]
  refine ⟨h.lift (finPt x) (finPt y) hw PUnit.unit, ⟨?_, ?_⟩, fun w' ⟨hx, hy⟩ ↦ ?_⟩
  · exact congrArg (fun φ ↦ φ PUnit.unit) (h.lift_fst (finPt x) (finPt y) hw)
  · exact congrArg (fun φ ↦ φ PUnit.unit) (h.lift_snd (finPt x) (finPt y) hw)
  · exact congrArg (fun φ ↦ φ PUnit.unit) (h.hom_ext (k := finPt w')
      (l := h.lift (finPt x) (finPt y) hw) (by simp [hx]) (by simp [hy]))

private lemma isPullback_ext_elem {W X Y Z : FintypeCat.{u}}
    {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (h : IsPullback a b c d) {w₁ w₂ : W} (ha : a w₁ = a w₂) (hb : b w₁ = b w₂) :
    w₁ = w₂ :=
  congrArg (fun φ ↦ φ PUnit.unit)
    (h.hom_ext (k := finPt w₁) (l := finPt w₂) (by simp [ha]) (by simp [hb]))

private lemma prod_isPullback (X Y : FintypeCat.{u}) :
    IsPullback (FintypeCat.homMk (X := FintypeCat.of (X × Y)) Prod.fst)
      (FintypeCat.homMk (X := FintypeCat.of (X × Y)) Prod.snd) (finToOne X) (finToOne Y) :=
  IsPullback.mk' (FintypeCat.hom_ext _ _ fun _ ↦ rfl)
    (fun _ _ _ h₁ h₂ ↦ FintypeCat.hom_ext _ _ fun z ↦
      Prod.ext (congrArg (fun φ ↦ φ z) h₁) (congrArg (fun φ ↦ φ z) h₂))
    (fun _ h k _ ↦ ⟨FintypeCat.homMk fun z ↦ (h z, k z), rfl, rfl⟩)

private lemma equalizer_isPullback {X Y : FintypeCat.{u}} (f g : X ⟶ Y) :
    IsPullback
      (FintypeCat.homMk (X := FintypeCat.of { x : X // f x = g x }) Subtype.val)
      (FintypeCat.homMk (X := FintypeCat.of { x : X // f x = g x }) Subtype.val)
      (FintypeCat.homMk (Y := FintypeCat.of (X × Y)) fun x ↦ (x, f x))
      (FintypeCat.homMk (Y := FintypeCat.of (X × Y)) fun x ↦ (x, g x)) :=
  IsPullback.mk' (FintypeCat.hom_ext _ _ fun ⟨_, hx⟩ ↦ Prod.ext rfl hx)
    (fun _ _ _ h₁ _ ↦ FintypeCat.hom_ext _ _ fun z ↦ Subtype.ext (congrArg (fun φ ↦ φ z) h₁))
    (fun _ h _ hk ↦ ⟨FintypeCat.homMk fun z ↦ ⟨h z,
        (congrArg (fun φ ↦ (φ z).2) hk).trans (congrArg g (congrArg (fun φ ↦ (φ z).1) hk).symm)⟩,
      rfl, FintypeCat.hom_ext _ _ fun z ↦ congrArg (fun φ ↦ (φ z).1) hk⟩)

private def polyFiber (P : FintypeCat.{u} ⥤ FintypeCat.{u}) (i : P.obj finOne.{u})
    (X : FintypeCat.{u}) : Type u :=
  { z : P.obj X // P.map (finToOne X) z = i }

private def polyFiberMap {P : FintypeCat.{u} ⥤ FintypeCat.{u}} {i : P.obj finOne.{u}}
    {X Y : FintypeCat.{u}} (f : X ⟶ Y) (z : polyFiber P i X) : polyFiber P i Y :=
  ⟨P.map f z.1, by rw [← FintypeCat.comp_apply, ← P.map_comp, comp_finToOne]; exact z.2⟩

private lemma polyFiberMap_id {P : FintypeCat.{u} ⥤ FintypeCat.{u}} {i : P.obj finOne.{u}}
    {X : FintypeCat.{u}} (z : polyFiber P i X) : polyFiberMap (𝟙 X) z = z := by
  apply Subtype.ext; simp [polyFiberMap]

private lemma polyFiberMap_comp {P : FintypeCat.{u} ⥤ FintypeCat.{u}} {i : P.obj finOne.{u}}
    {X Y Z : FintypeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (z : polyFiber P i X) :
    polyFiberMap (f ≫ g) z = polyFiberMap g (polyFiberMap f z) := by
  apply Subtype.ext; simp [polyFiberMap]

private lemma polyFiberMap_bijective_of_iso {P : FintypeCat.{u} ⥤ FintypeCat.{u}}
    {i : P.obj finOne.{u}} {X Y : FintypeCat.{u}} (e : X ≅ Y) :
    Function.Bijective (polyFiberMap (P := P) (i := i) e.hom) :=
  ⟨fun z₁ z₂ h ↦ by
    have h2 := congrArg (polyFiberMap e.inv) h
    simpa [← polyFiberMap_comp, e.hom_inv_id, polyFiberMap_id] using h2,
   fun w ↦ ⟨polyFiberMap e.inv w, by simp [← polyFiberMap_comp, e.inv_hom_id, polyFiberMap_id]⟩⟩

private lemma polyFiber_finOne_unique (P : FintypeCat.{u} ⥤ FintypeCat.{u})
    (i : P.obj finOne.{u}) (z : polyFiber P i finOne.{u}) :
    z = ⟨i, by rw [← finToOne_unique (𝟙 finOne.{u})]; simp⟩ :=
  Subtype.ext (by
    have hz : P.map (finToOne finOne.{u}) z.1 = i := z.2
    have h1 : finToOne finOne.{u} = 𝟙 finOne.{u} := (finToOne_unique (𝟙 finOne.{u})).symm
    simpa [h1] using hz)

private lemma polyFiber_prod_bijective (P : FintypeCat.{u} ⥤ FintypeCat.{u})
    [PreservesLimitsOfShape WalkingCospan P] (i : P.obj finOne.{u}) (X Y : FintypeCat.{u}) :
    Function.Bijective fun z : polyFiber P i (FintypeCat.of (X × Y)) ↦
      (polyFiberMap (FintypeCat.homMk Prod.fst) z,
        polyFiberMap (FintypeCat.homMk Prod.snd) z) := by
  have hpb := P.map_isPullback (prod_isPullback X Y)
  refine ⟨fun _ _ heq ↦ Subtype.ext (isPullback_ext_elem hpb
      (congrArg (fun p ↦ p.1.1) heq) (congrArg (fun p ↦ p.2.1) heq)),
    fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ?_⟩
  obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := isPullback_existsUnique hpb x y (hx.trans hy.symm)
  have hw : P.map (finToOne (FintypeCat.of (X × Y))) w = i := by
    have hcomm : finToOne (FintypeCat.of (X × Y)) =
        FintypeCat.homMk Prod.fst ≫ finToOne X := (comp_finToOne _).symm
    rw [hcomm, P.map_comp, FintypeCat.comp_apply, hw1, hx]
  exact ⟨⟨w, hw⟩, Prod.ext (Subtype.ext hw1) (Subtype.ext hw2)⟩

private lemma polyFiber_finPow_bijective (P : FintypeCat.{u} ⥤ FintypeCat.{u})
    [PreservesLimitsOfShape WalkingCospan P] (i : P.obj finOne.{u}) (B : FintypeCat.{u}) :
    ∀ n : ℕ, Function.Bijective (fun (z : polyFiber P i (FintypeCat.of (Fin n → B))) (k : Fin n) ↦
      polyFiberMap (FintypeCat.homMk fun f : Fin n → B ↦ f k) z)
  | 0 => by
    let e : FintypeCat.of (Fin 0 → B) ≅ finOne.{u} :=
      { hom := finToOne _, inv := FintypeCat.homMk fun _ k ↦ Fin.elim0 k,
        hom_inv_id := FintypeCat.hom_ext _ _ fun _ ↦ funext fun k ↦ Fin.elim0 k,
        inv_hom_id := finToOne_unique _ }
    refine ⟨fun _ _ _ ↦ (polyFiberMap_bijective_of_iso e).1
        ((polyFiber_finOne_unique P i _).trans (polyFiber_finOne_unique P i _).symm),
      fun _ ↦ ⟨polyFiberMap e.inv ⟨i, by rw [← finToOne_unique (𝟙 finOne.{u})]; simp⟩,
        funext fun k ↦ Fin.elim0 k⟩⟩
  | n + 1 => by
    have ih := polyFiber_finPow_bijective P i B n
    let e : FintypeCat.of (Fin (n + 1) → B) ≅ FintypeCat.of (B × (Fin n → B)) :=
      { hom := FintypeCat.homMk fun f ↦ (f 0, fun k ↦ f k.succ),
        inv := FintypeCat.homMk fun (b, f) ↦ Fin.cons b f,
        hom_inv_id := FintypeCat.hom_ext _ _ fun f ↦ funext fun k ↦
          congrFun (Fin.cons_self_tail f) k,
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ Prod.ext rfl rfl }
    have hprod := (polyFiber_prod_bijective P i B (FintypeCat.of (Fin n → B))).comp
      (polyFiberMap_bijective_of_iso e)
    have hsec : Function.Bijective
        (fun p : polyFiber P i B × polyFiber P i (FintypeCat.of (Fin n → B)) ↦
          (p.1, fun k : Fin n ↦
            polyFiberMap (FintypeCat.homMk fun f : Fin n → B ↦ f k) p.2)) :=
      Function.Bijective.prodMap Function.bijective_id ih
    have hpair : Function.Bijective
        (fun z : polyFiber P i (FintypeCat.of (Fin (n + 1) → B)) ↦
          (polyFiberMap (FintypeCat.homMk fun f : Fin (n + 1) → B ↦ f 0) z,
            fun k : Fin n ↦
              polyFiberMap (FintypeCat.homMk fun f : Fin (n + 1) → B ↦ f k.succ) z)) := by
      convert hsec.comp hprod using 1
      funext z
      refine Prod.ext (polyFiberMap_comp e.hom (FintypeCat.homMk Prod.fst) z) ?_
      funext k
      let proj : FintypeCat.of (B × (Fin n → B)) ⟶ FintypeCat.of (Fin n → B) :=
        FintypeCat.homMk Prod.snd
      let ev : FintypeCat.of (Fin n → B) ⟶ B := FintypeCat.homMk fun f ↦ f k
      exact (polyFiberMap_comp e.hom (proj ≫ ev) z).trans
        (polyFiberMap_comp proj ev (polyFiberMap e.hom z))
    have hsplit : Function.Bijective fun g : Fin (n + 1) → polyFiber P i B ↦
        (g 0, fun k : Fin n ↦ g k.succ) :=
      ⟨fun _ _ h ↦ funext fun k ↦ Fin.cases (congrArg Prod.fst h)
          (fun k' ↦ congrFun (congrArg Prod.snd h) k') k,
        fun ⟨a, g⟩ ↦ ⟨Fin.cons a g, rfl⟩⟩
    convert (Equiv.ofBijective _ hsplit).symm.bijective.comp hpair using 1
    funext z; exact ((Equiv.ofBijective _ hsplit).left_inv _).symm

private lemma polyFiber_pi_bijective (P : FintypeCat.{u} ⥤ FintypeCat.{u})
    [PreservesLimitsOfShape WalkingCospan P] (i : P.obj finOne.{u})
    (K : Type u) [Finite K] (B : FintypeCat.{u}) :
    Function.Bijective (fun (z : polyFiber P i (FintypeCat.of (K → B))) (k : K) ↦
      polyFiberMap (FintypeCat.homMk fun f : K → B ↦ f k) z) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  let iso : FintypeCat.of (K → B) ≅ FintypeCat.of (Fin n → B) :=
    { hom := FintypeCat.homMk fun f ↦ f ∘ e.symm,
      inv := FintypeCat.homMk fun g ↦ g ∘ e,
      hom_inv_id := FintypeCat.hom_ext _ _ fun f ↦ funext fun k ↦ congrArg f (e.symm_apply_apply k),
      inv_hom_id := FintypeCat.hom_ext _ _ fun g ↦ funext fun j ↦
        congrArg g (e.apply_symm_apply j) }
  have h2 := (polyFiber_finPow_bijective P i B n).comp (polyFiberMap_bijective_of_iso iso)
  have h3 : Function.Bijective (fun (g : Fin n → polyFiber P i B) (k : K) ↦ g (e k)) :=
    ⟨fun _ _ h ↦ funext fun j ↦ by simpa using congrFun h (e.symm j),
      fun g ↦ ⟨fun j ↦ g (e.symm j), funext fun k ↦ by simp⟩⟩
  convert h3.comp h2 using 1
  funext z k; dsimp only [Function.comp_def]; rw [← polyFiberMap_comp]
  congr 1; exact FintypeCat.hom_ext _ _ fun f ↦ congrArg f (e.symm_apply_apply k).symm

private lemma polyFiber_equalizer_bijective (P : FintypeCat.{u} ⥤ FintypeCat.{u})
    [PreservesLimitsOfShape WalkingCospan P] (i : P.obj finOne.{u})
    {X Y : FintypeCat.{u}} (f g : X ⟶ Y) :
    Function.Bijective (fun z : polyFiber P i (FintypeCat.of { x : X // f x = g x }) ↦
      (⟨polyFiberMap (FintypeCat.homMk Subtype.val) z, by
        rw [← polyFiberMap_comp, ← polyFiberMap_comp]
        congr 1; exact FintypeCat.hom_ext _ _ fun x ↦ x.2⟩ :
        { z : polyFiber P i X // polyFiberMap f z = polyFiberMap g z })) := by
  let ι : FintypeCat.of { x : X // f x = g x } ⟶ X := FintypeCat.homMk Subtype.val
  let p₁ : X ⟶ FintypeCat.of (X × Y) := FintypeCat.homMk fun x ↦ (x, f x)
  let p₂ : X ⟶ FintypeCat.of (X × Y) := FintypeCat.homMk fun x ↦ (x, g x)
  have hpb := P.map_isPullback (equalizer_isPullback f g)
  refine ⟨fun _ _ heq ↦ Subtype.ext (isPullback_ext_elem hpb
      (congrArg (fun p ↦ p.1.1) heq) (congrArg (fun p ↦ p.1.1) heq)), fun ⟨z, hfg⟩ ↦ ?_⟩
  have hp12 : polyFiberMap p₁ z = polyFiberMap p₂ z := by
    apply (polyFiber_prod_bijective P i X Y).1; dsimp only
    rw [← polyFiberMap_comp, ← polyFiberMap_comp, ← polyFiberMap_comp, ← polyFiberMap_comp]
    exact Prod.ext rfl hfg
  obtain ⟨w, ⟨hw1, _⟩, _⟩ := isPullback_existsUnique hpb z.1 z.1 (congrArg Subtype.val hp12)
  have hw : P.map (finToOne (FintypeCat.of { x : X // f x = g x })) w = i := by
    have hcomm : finToOne (FintypeCat.of { x : X // f x = g x }) = ι ≫ finToOne X :=
      (comp_finToOne ι).symm
    rw [hcomm, P.map_comp, FintypeCat.comp_apply, hw1, z.2]
  exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext hw1)⟩

private lemma poly_representable_fiber (P : FintypeCat.{u} ⥤ FintypeCat.{u})
    [PreservesLimitsOfShape WalkingCospan P] (i : P.obj finOne.{u}) :
    ∃ (p_i : FintypeCat.{u}) (u : polyFiber P i p_i),
      ∀ (X : FintypeCat.{u}) (x : polyFiber P i X), ∃! f : p_i ⟶ X, polyFiberMap f u = x := by
  classical
  let two : FintypeCat.{u} := FintypeCat.of (ULift.{u} Bool)
  let A : Type u := polyFiber P i two
  have hfinA : Finite A := Subtype.finite
  let M : FintypeCat.{u} := FintypeCat.of (A → two)
  let evalM : A → (M ⟶ two) := fun a ↦ FintypeCat.homMk fun m : A → two ↦ m a
  obtain ⟨d, hd⟩ := (polyFiber_pi_bijective P i A two).2 id
  have hd_apply : ∀ a : A, polyFiberMap (evalM a) d = a := fun a ↦ congrFun hd a
  let _ : Fintype M := FintypeCat.fintype
  let Supporting : Finset M → Prop := fun S ↦
    ∃ v : polyFiber P i (FintypeCat.of { m : M // m ∈ S }),
      polyFiberMap (FintypeCat.homMk Subtype.val) v = d
  have h_univ : Supporting Finset.univ := by
    let e : FintypeCat.of { m : M // m ∈ (Finset.univ : Finset M) } ≅ M :=
      { hom := FintypeCat.homMk Subtype.val,
        inv := FintypeCat.homMk fun m ↦ ⟨m, Finset.mem_univ m⟩,
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl, inv_hom_id := rfl }
    refine ⟨polyFiberMap e.inv d, ?_⟩
    rw [← polyFiberMap_comp]
    change polyFiberMap (e.inv ≫ e.hom) d = d
    rw [e.inv_hom_id, polyFiberMap_id]
  have hex : ∃ n : ℕ, ∃ S : Finset M, Supporting S ∧ S.card = n := ⟨_, Finset.univ, h_univ, rfl⟩
  let S₀ : Finset M := (Nat.find_spec hex).choose
  have hS₀ : Supporting S₀ := (Nat.find_spec hex).choose_spec.1
  have hmin : ∀ S : Finset M, Supporting S → S₀.card ≤ S.card := fun S hS ↦
    (Nat.find_spec hex).choose_spec.2.trans_le (Nat.find_min' hex ⟨S, hS, rfl⟩)
  let p_i : FintypeCat.{u} := FintypeCat.of { m : M // m ∈ S₀ }
  let incS : p_i ⟶ M := FintypeCat.homMk Subtype.val
  obtain ⟨u, hu⟩ := hS₀
  have huniq : ∀ {X : FintypeCat.{u}} {f g : p_i ⟶ X},
      polyFiberMap f u = polyFiberMap g u → f = g := by
    intro X f g hfg
    obtain ⟨u_E, hu_E⟩ := (polyFiber_equalizer_bijective P i f g).2 ⟨u, hfg⟩
    have hu_E' : polyFiberMap (FintypeCat.homMk Subtype.val) u_E = u := congrArg Subtype.val hu_E
    let S_E : Finset M := S₀.filter fun m ↦ ∃ hm : m ∈ S₀, f ⟨m, hm⟩ = g ⟨m, hm⟩
    let φ : FintypeCat.of { m : p_i // f m = g m } ⟶ FintypeCat.of { m : M // m ∈ S_E } :=
      FintypeCat.homMk fun ⟨⟨m, hm⟩, heq⟩ ↦ ⟨m, Finset.mem_filter.mpr ⟨hm, hm, heq⟩⟩
    have hsupE : Supporting S_E := ⟨polyFiberMap φ u_E, by
      rw [← polyFiberMap_comp]
      have hcomp : φ ≫ FintypeCat.homMk Subtype.val =
          FintypeCat.homMk Subtype.val ≫ incS := rfl
      rw [hcomp, polyFiberMap_comp, hu_E', hu]⟩
    have hEq : S_E = S₀ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hmin S_E hsupE)
    refine FintypeCat.hom_ext _ _ fun ⟨m, hm⟩ ↦ ?_
    obtain ⟨_, _, hfgm⟩ := Finset.mem_filter.mp (hEq.symm ▸ hm)
    exact hfgm
  refine ⟨p_i, u, fun X x ↦ ?_⟩
  let Y : FintypeCat.{u} := FintypeCat.of ((X → two) → two)
  let j : X ⟶ Y := FintypeCat.homMk fun x' h ↦ h x'
  have hj_inj : Function.Injective j := by
    intro x₁ x₂ hx
    have htest := congrFun hx fun x' ↦ if x' = x₁ then ULift.up true else ULift.up false
    simp only [j, FintypeCat.homMk_apply, ↓reduceIte] at htest
    split_ifs at htest with h
    · exact h.symm
    · exact False.elim (Bool.noConfusion (congrArg ULift.down htest))
  let fY : p_i ⟶ Y := FintypeCat.homMk fun m h ↦ m.1 (polyFiberMap (FintypeCat.homMk h) x)
  have hfY : polyFiberMap fY u = polyFiberMap j x := by
    apply (polyFiber_pi_bijective P i (X → two) two).1; funext h
    let evalY : Y ⟶ two := FintypeCat.homMk fun y ↦ y h
    change polyFiberMap evalY (polyFiberMap fY u) = polyFiberMap evalY (polyFiberMap j x)
    rw [← polyFiberMap_comp, ← polyFiberMap_comp]
    have hL : fY ≫ evalY = incS ≫ evalM (polyFiberMap (FintypeCat.homMk h) x) := rfl
    have hR : j ≫ evalY = FintypeCat.homMk h := rfl
    rw [hL, hR, polyFiberMap_comp, hu, hd_apply]
  let χ : Y ⟶ two := FintypeCat.homMk fun y ↦
    if y ∈ Set.range j then ULift.up true else ULift.up false
  let ct : Y ⟶ two := FintypeCat.homMk fun _ ↦ ULift.up true
  have hjχ : j ≫ χ = j ≫ ct := FintypeCat.hom_ext _ _ fun x' ↦ by
    change (if j x' ∈ Set.range j then ULift.up true else ULift.up false) = ULift.up true
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨x', rfl⟩)
  have hfY_eq : fY ≫ χ = fY ≫ ct := huniq (by
    rw [polyFiberMap_comp, hfY, ← polyFiberMap_comp, hjχ, polyFiberMap_comp, ← hfY,
      ← polyFiberMap_comp])
  have hmem_of_eq : ∀ y : Y, χ y = ct y → y ∈ Set.range j := fun y hy ↦ by
    change (if y ∈ Set.range j then ULift.up true else ULift.up false) = ULift.up true at hy
    by_contra hnot
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hy
    exact Bool.noConfusion (congrArg ULift.down hy)
  have hfY_mem : ∀ m : p_i, fY m ∈ Set.range j := fun m ↦
    hmem_of_eq (fY m) (congrArg (fun φ ↦ φ m) hfY_eq)
  let f : p_i ⟶ X := FintypeCat.homMk fun m ↦ (hfY_mem m).choose
  have hfj : f ≫ j = fY := FintypeCat.hom_ext _ _ fun m ↦ (hfY_mem m).choose_spec
  let E_j : FintypeCat.{u} := FintypeCat.of { y : Y // χ y = ct y }
  let e_j : X ≅ E_j :=
    { hom := FintypeCat.homMk fun x' ↦ ⟨j x', congrArg (fun φ ↦ φ x') hjχ⟩,
      inv := FintypeCat.homMk fun ⟨y, hy⟩ ↦ (hmem_of_eq y hy).choose,
      hom_inv_id := FintypeCat.hom_ext _ _ fun x' ↦
        hj_inj (hmem_of_eq (j x') (congrArg (fun φ ↦ φ x') hjχ)).choose_spec,
      inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨y, hy⟩ ↦
        Subtype.ext (hmem_of_eq y hy).choose_spec }
  have hj_fiber_inj : Function.Injective (polyFiberMap (P := P) (i := i) j) := by
    have hj_fac : j = e_j.hom ≫ FintypeCat.homMk Subtype.val := rfl
    rw [hj_fac]; intro x₁ x₂ hx
    rw [polyFiberMap_comp, polyFiberMap_comp] at hx
    exact (polyFiberMap_bijective_of_iso e_j).1
      ((polyFiber_equalizer_bijective P i χ ct).1 (Subtype.ext hx))
  refine ⟨f, ?_, fun g hg ↦ huniq (hg.trans ?_)⟩ <;>
    exact hj_fiber_inj (by rw [← polyFiberMap_comp, hfj, hfY])

private lemma poly_rep_heq {P : FintypeCat.{u} ⥤ FintypeCat.{u}}
    {p : P.obj finOne.{u} → FintypeCat.{u}} {u : ∀ i, polyFiber P i (p i)}
    (hu : ∀ i X x, ∃! f : p i ⟶ X, polyFiberMap f (u i) = x)
    {X : FintypeCat.{u}} {i i' : P.obj finOne.{u}} {f : p i ⟶ X}
    (hi : i' = i) (f' : p i' ⟶ X)
    (hf' : polyFiberMap f' (u i') = ⟨P.map f (u i).1, hi ▸ (polyFiberMap f (u i)).2⟩) :
    (⟨i', f'⟩ : (k : P.obj finOne.{u}) × (p k ⟶ X)) = ⟨i, f⟩ := by
  subst hi; have hu_eq : f' = f := (hu i' X (polyFiberMap f (u i'))).unique hf' rfl
  subst hu_eq; rfl

private lemma isPolynomialFunctor_of_preservesPullbacks
    (P : FintypeCat.{u} ⥤ FintypeCat.{u}) [PreservesLimitsOfShape WalkingCospan P] :
    IsPolynomialFunctor P := by
  let I : FintypeCat.{u} := P.obj finOne.{u}
  have hrep : ∀ i : I, ∃ (p_i : FintypeCat.{u}) (u : polyFiber P i p_i),
      ∀ (X : FintypeCat.{u}) (x : polyFiber P i X), ∃! f : p_i ⟶ X, polyFiberMap f u = x :=
    fun i ↦ poly_representable_fiber P i
  let p : I → FintypeCat.{u} := fun i ↦ (hrep i).choose
  let u : ∀ i : I, polyFiber P i (p i) := fun i ↦ (hrep i).choose_spec.choose
  have hu : ∀ (i : I) (X : FintypeCat.{u}) (x : polyFiber P i X),
      ∃! f : p i ⟶ X, polyFiberMap f (u i) = x := fun i ↦ (hrep i).choose_spec.choose_spec
  let toP : ∀ X : FintypeCat.{u}, (polySum p).obj X ⟶ P.obj X := fun X ↦
    FintypeCat.homMk fun ⟨i, f⟩ ↦ P.map f (u i).1
  let invP : ∀ X : FintypeCat.{u}, P.obj X ⟶ (polySum p).obj X := fun X ↦
    FintypeCat.homMk fun z ↦
      ⟨P.map (finToOne X) z, (hu (P.map (finToOne X) z) X ⟨z, rfl⟩).choose⟩
  refine ⟨I, p, ⟨(NatIso.ofComponents (fun X ↦
    { hom := toP X, inv := invP X,
      hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨i, f⟩ ↦ poly_rep_heq hu
        (polyFiberMap f (u i)).2 _ (hu _ X ⟨P.map f (u i).1, rfl⟩).choose_spec.1,
      inv_hom_id := FintypeCat.hom_ext _ _ fun z ↦
        congrArg Subtype.val (hu (P.map (finToOne X) z) X ⟨z, rfl⟩).choose_spec.1 })
    (fun {X Y} g ↦ FintypeCat.hom_ext _ _ fun ⟨i, f⟩ ↦ by
      change P.map (f ≫ g) (u i).1 = P.map g (P.map f (u i).1)
      rw [P.map_comp, FintypeCat.comp_apply])).symm⟩⟩

/-- Theorem 1.1 (`thm.poly_equiv`, Kock 2012): five equivalent characterizations of polynomial
functors `FintypeCat.{u} ⥤ FintypeCat.{u}` via connected limits, wide pullbacks, and
binary pullbacks. -/
theorem polynomial_tfae (P : FintypeCat.{u} ⥤ FintypeCat.{u}) :
    List.TFAE
      [ IsPolynomialFunctor P
      , ∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J P
      , ∀ (ι : Type u), PreservesLimitsOfShape (WidePullbackShape ι) P
      , ∀ (ι : Type u) [Finite ι], PreservesLimitsOfShape (WidePullbackShape ι) P
      , PreservesLimitsOfShape WalkingCospan P ] :=
  tfae_of_cycle5 (fun hP J _ _ ↦ hP.preservesLimitsOfShape J)
    (fun hJ ι ↦ hJ (WidePullbackShape ι)) (fun hι ι _ ↦ hι ι)
    (fun hfin ↦ by
      have : PreservesLimitsOfShape (WidePullbackShape (ULift.{u} WalkingPair)) P :=
        hfin (ULift.{u} WalkingPair)
      exact preservesLimitsOfShape_of_equiv
        (WidePullbackShape.equivalenceOfEquiv (J := ULift.{u} WalkingPair)
          WalkingPair Equiv.ulift) P)
    fun _ ↦ isPolynomialFunctor_of_preservesPullbacks P

/-- A functor `FintypeCat.{u} ⥤ FintypeCat.{u}` is polynomial iff it preserves all connected
limits. -/
theorem isPolynomialFunctor_iff_preserves_connected_limits
    (P : FintypeCat.{u} ⥤ FintypeCat.{u}) :
    IsPolynomialFunctor P ↔
      ∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J P :=
  (polynomial_tfae P).out 1 2

/-- A functor `FintypeCat.{u} ⥤ FintypeCat.{u}` is polynomial iff it preserves all wide
pullbacks. -/
theorem isPolynomialFunctor_iff_preserves_wide_pullbacks
    (P : FintypeCat.{u} ⥤ FintypeCat.{u}) :
    IsPolynomialFunctor P ↔ ∀ (ι : Type u), PreservesLimitsOfShape (WidePullbackShape ι) P :=
  (polynomial_tfae P).out 1 3

/-- A functor `FintypeCat.{u} ⥤ FintypeCat.{u}` is polynomial iff it preserves binary
pullbacks. -/
theorem isPolynomialFunctor_iff_preserves_pullbacks
    (P : FintypeCat.{u} ⥤ FintypeCat.{u}) :
    IsPolynomialFunctor P ↔ PreservesLimitsOfShape WalkingCospan P :=
  (polynomial_tfae P).out 1 5

/-! ### 4. Non-vacuity and negative sharpness witnesses -/

/-- Concrete nontrivial polynomial functor corresponding to `2 y^2 + 1`. -/
@[expose] def polyExample : FintypeCat.{0} ⥤ FintypeCat.{0} :=
  polySum (I := FintypeCat.of (Fin 3)) fun | 0 => finCard 2 | 1 => finCard 2 | 2 => finCard 0

theorem polyExample_def :
    polyExample = polySum (I := FintypeCat.of (Fin 3))
      fun | 0 => finCard 2 | 1 => finCard 2 | 2 => finCard 0 := rfl

theorem isPolynomialFunctor_polyExample : IsPolynomialFunctor polyExample :=
  isPolynomialFunctor_polySum _

theorem polyExample_preserves_connected_limits (J : Type) [SmallCategory J] [IsConnected J] :
    PreservesLimitsOfShape J polyExample :=
  isPolynomialFunctor_polyExample.preservesLimitsOfShape J

/-- Concrete nontrivial Dirichlet functor corresponding to `2 * 3^y + 2^y + 3 * 0^y`. -/
@[expose] def dirExample : FintypeCat.{0}ᵒᵖ ⥤ FintypeCat.{0} :=
  dirSum (I := FintypeCat.of (Fin 6)) fun
    | 0 => finCard 3 | 1 => finCard 3 | 2 => finCard 2 | _ => finCard 0

theorem dirExample_def :
    dirExample = dirSum (I := FintypeCat.of (Fin 6)) fun
      | 0 => finCard 3 | 1 => finCard 3 | 2 => finCard 2 | _ => finCard 0 := rfl

theorem isDirichletFunctor_dirExample : IsDirichletFunctor dirExample :=
  isDirichletFunctor_dirSum _

theorem dirExample_preserves_connected_limits (J : Type) [SmallCategory J] [IsConnected J] :
    PreservesLimitsOfShape J dirExample :=
  isDirichletFunctor_dirExample.preservesLimitsOfShape J

/-- The covariant powerset functor `X ↦ Finset X` on `FintypeCat.{0}`. -/
@[expose] noncomputable def covariantPowerset : FintypeCat.{0} ⥤ FintypeCat.{0} where
  obj X := ⟨Finset X, @Finite.of_fintype _ (@Finset.fintype X FintypeCat.fintype)⟩
  map f := by
    classical
    exact FintypeCat.homMk (Finset.image f)
  map_id _ := FintypeCat.hom_ext _ _ fun _ ↦ by
    classical
    exact Finset.image_id
  map_comp f g := FintypeCat.hom_ext _ _ fun _ ↦ by
    classical
    exact (Finset.image_image (g := g) (f := f)).symm

@[simp] lemma covariantPowerset_obj (X : FintypeCat.{0}) :
    covariantPowerset.obj X =
      ⟨Finset X, @Finite.of_fintype _ (@Finset.fintype X FintypeCat.fintype)⟩ := rfl

lemma covariantPowerset_map_apply {X Y : FintypeCat.{0}} (f : X ⟶ Y) (s : Finset X) :
    covariantPowerset.map f s = @Finset.image _ _ (Classical.typeDecidableEq Y) f s := rfl

/-- The covariant powerset functor is not polynomial, as it fails to preserve pullbacks. -/
theorem not_isPolynomialFunctor_covariantPowerset :
    ¬ IsPolynomialFunctor covariantPowerset := by
  classical
  intro hpoly
  have : PreservesLimitsOfShape WalkingCospan covariantPowerset :=
    (isPolynomialFunctor_iff_preserves_pullbacks covariantPowerset).mp hpoly
  let two : FintypeCat.{0} := FintypeCat.of (Fin 2)
  let pair : FintypeCat.{0} := FintypeCat.of (two × two)
  let hpb := covariantPowerset.map_isPullback (prod_isPullback two two)
  let t₁ : Finset (two × two) := {(0, 0), (1, 1)}
  let t₂ : Finset (two × two) := {(0, 1), (1, 0)}
  have hfst : covariantPowerset.map (FintypeCat.homMk (X := pair) Prod.fst) t₁ =
      covariantPowerset.map (FintypeCat.homMk (X := pair) Prod.fst) t₂ := by
    change @Finset.image _ _ (Classical.typeDecidableEq two) Prod.fst t₁ =
      @Finset.image _ _ (Classical.typeDecidableEq two) Prod.fst t₂
    refine Finset.ext fun _ ↦ ?_
    simp only [t₁, t₂, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨1, 0, Or.inr ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩
      · exact ⟨0, 0, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨1, 1, Or.inr ⟨rfl, rfl⟩, rfl⟩
  have hsnd : covariantPowerset.map (FintypeCat.homMk (X := pair) Prod.snd) t₁ =
      covariantPowerset.map (FintypeCat.homMk (X := pair) Prod.snd) t₂ := by
    change @Finset.image _ _ (Classical.typeDecidableEq two) Prod.snd t₁ =
      @Finset.image _ _ (Classical.typeDecidableEq two) Prod.snd t₂
    refine Finset.ext fun _ ↦ ?_
    simp only [t₁, t₂, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩
      · exact ⟨1, 0, Or.inr ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩
      · exact ⟨1, 1, Or.inr ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨0, 0, Or.inl ⟨rfl, rfl⟩, rfl⟩
  have heq : t₁ = t₂ := isPullback_ext_elem hpb (w₁ := t₁) (w₂ := t₂) hfst hsnd
  have hmem : (0, 0) ∈ t₂ := heq ▸ (by simp [t₁])
  simp [t₂] at hmem

/-- The presheaf of constant `Bool`-valued functions on `FintypeCat.{0}`. -/
@[expose] def constBoolPresheaf : FintypeCat.{0}ᵒᵖ ⥤ FintypeCat.{0} where
  obj X := FintypeCat.of { f : X.unop → Bool // ∀ x y, f x = f y }
  map g := FintypeCat.homMk fun ⟨f, hf⟩ ↦ ⟨fun y ↦ f (g.unop y), fun _ _ ↦ hf _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma constBoolPresheaf_obj (X : FintypeCat.{0}ᵒᵖ) :
    constBoolPresheaf.obj X = FintypeCat.of { f : X.unop → Bool // ∀ x y, f x = f y } := rfl

@[simp] lemma constBoolPresheaf_map {X Y : FintypeCat.{0}ᵒᵖ} (g : X ⟶ Y) :
    constBoolPresheaf.map g = FintypeCat.homMk (X := constBoolPresheaf.obj X)
      (Y := constBoolPresheaf.obj Y)
      fun ⟨f, hf⟩ ↦ ⟨fun y ↦ f (g.unop y), fun _ _ ↦ hf _ _⟩ := rfl

lemma constBoolPresheaf_map_apply {X Y : FintypeCat.{0}ᵒᵖ} (g : X ⟶ Y)
    (f : constBoolPresheaf.obj X) (y : Y.unop) :
    (constBoolPresheaf.map g f).1 y = f.1 (g.unop y) := rfl

/-- The constant-`Bool` presheaf is not Dirichlet, as it fails to send wide pushouts to wide
pullbacks. -/
theorem not_isDirichletFunctor_constBoolPresheaf :
    ¬ IsDirichletFunctor constBoolPresheaf := by
  intro hdir
  let two : FintypeCat.{0} := FintypeCat.of (Fin 2)
  have hlim : IsLimit (constBoolPresheaf.mapCone (widePushoutCocone two).op) :=
    ((isDirichletFunctor_iff_sends_connected_colimits_to_limits constBoolPresheaf).mp hdir
      (WidePushoutShape (two : Type)) (widePushoutDiagram two)
      (widePushoutCocone two) (isColimitWidePushoutCocone two)).some
  let s : Cone ((widePushoutDiagram two).op ⋙ constBoolPresheaf) :=
    { pt := finOne.{0}
      π :=
        { app := fun | op none => finPt ⟨fun z ↦ PEmpty.elim z, fun z ↦ PEmpty.elim z⟩
                     | op (some x) => finPt ⟨fun _ ↦ decide (x = 0), fun _ _ ↦ rfl⟩
          naturality := fun {j₁ j₂} φ ↦ by
            rcases j₁ with ⟨_ | x⟩ <;> rcases j₂ with ⟨_ | y⟩ <;> obtain ⟨ψ⟩ := φ
            · cases ψ
              change ((CategoryTheory.Functor.const _).obj finOne.{0}).map (𝟙 _) ≫ _ =
                _ ≫ ((widePushoutDiagram two).op ⋙ constBoolPresheaf).map (𝟙 _)
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
            · cases ψ
            · cases ψ
              refine FintypeCat.hom_ext _ _ fun _ ↦ Subtype.ext (funext fun z ↦ PEmpty.elim z)
            · cases ψ
              change ((CategoryTheory.Functor.const _).obj finOne.{0}).map (𝟙 _) ≫ _ =
                _ ≫ ((widePushoutDiagram two).op ⋙ constBoolPresheaf).map (𝟙 _)
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id] } }
  let f : constBoolPresheaf.obj (op two) := (hlim.lift s) PUnit.unit
  have h0 : f.1 0 = true :=
    congrArg (fun φ ↦ (φ PUnit.unit).1 PUnit.unit) (hlim.fac s (op (some (0 : Fin 2))))
  have h1 : f.1 1 = false :=
    congrArg (fun φ ↦ (φ PUnit.unit).1 PUnit.unit) (hlim.fac s (op (some (1 : Fin 2))))
  exact Bool.noConfusion (h0.symm.trans ((f.2 0 1).trans h1))

end Papers.arxiv_2003_04827
