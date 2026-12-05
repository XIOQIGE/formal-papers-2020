module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Sneha K K, "Generalized groups
   and module groupoids", arXiv:2010.05756 (v1), https://arxiv.org/abs/2010.05756. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Pi.Basic
public import Papers.arxiv_2010_05756.GeneralizedGroups
public import Papers.arxiv_2010_05756.GeneralizedModules

/-!
# Generalized Module Groupoids, the Pair Functor $\mathcal{GM} \to \mathcal{GMG}$, and Products

This module formalizes the remaining categorical and groupoid results of Section 3 of Romeo and
Sneha (arXiv:2010.05756v1):
1. Note 6: The category $\mathcal{GM}$ (`GenModuleCat R`) of generalized $R$-modules and their
   homomorphisms.
2. Example 9: For any generalized $R$-module $M$, the pair groupoid $M \times M$ over object set
   $M$ with componentwise generalized $R$-module operations is a generalized $R$-module groupoid.
3. Category $\mathcal{GMG}$ (`GenModuleGroupoidCat R`) of generalized $R$-module groupoids and
   their homomorphisms.
4. Proposition 3: The pair functor $F : \mathcal{GM} \to \mathcal{GMG}$ sending
   $M \mapsto M \times M$ and $f : M_1 \to M_2$ to $(m, n) \mapsto (f(m), f(n))$.
5. Proposition 4: Arbitrary indexed products $\prod_{i \in I} M_i$ of generalized $R$-module
   groupoids form a generalized $R$-module groupoid under componentwise operations.

## Main declarations

- `Papers.arxiv_2010_05756.GenModuleCat`: category $\mathcal{GM}$ of generalized $R$-modules
  (Note 6).
- `Papers.arxiv_2010_05756.instGeneralizedModuleGroupoidCodiscrete`: pair generalized module
  groupoid $M \times M$ over a generalized $R$-module $M$ (Example 9).
- `Papers.arxiv_2010_05756.GenModuleGroupoidCat`: category $\mathcal{GMG}$ of generalized
  $R$-module groupoids.
- `Papers.arxiv_2010_05756.pairFunctor`: the functor $F : \mathcal{GM} \to \mathcal{GMG}$
  (Proposition 3).
- `Papers.arxiv_2010_05756.Pi.instGeneralizedGroupGroupoid`,
  `Papers.arxiv_2010_05756.Pi.instGeneralizedModuleGroupoid`: arbitrary indexed product
  $\prod_{i \in I} M_i$ of generalized $R$-module groupoids (Proposition 4).

## Source correspondence

- `main.tex` (arXiv:2010.05756v1):
  - Section 3: Note 6 (lines 648–653), Example 9 (lines 678–700), category $\mathcal{GMG}$
    (lines 709–710), Proposition 3 (lines 711–741), and Proposition 4 (lines 743–780).
-/

@[expose] public section

namespace Papers.arxiv_2010_05756

open CategoryTheory PaperLib

/-! ### Section 3: Note 6 — Category $\mathcal{GM}$ of Generalized $R$-Modules -/

/-- Bundled object in the category $\mathcal{GM}$ (`GenModuleCat R`) of generalized $R$-modules. -/
structure GenModuleCat (R : Type*) [Ring R] where
  /-- Underlying carrier type. -/
  carrier : Type*
  /-- Additive semigroup structure. -/
  [addSemigroup : AddSemigroup carrier]
  /-- Additive generalized group structure. -/
  [isAddGeneralizedGroup : IsAddGeneralizedGroup carrier]
  /-- Scalar action by `R`. -/
  [smul : SMul R carrier]
  /-- Generalized $R$-module axioms. -/
  [generalizedModule : GeneralizedModule R carrier]

instance GenModuleCat.instAddSemigroup {R : Type*} [Ring R] (M : GenModuleCat R) :
    AddSemigroup M.carrier :=
  M.addSemigroup

instance GenModuleCat.instIsAddGeneralizedGroup {R : Type*} [Ring R] (M : GenModuleCat R) :
    IsAddGeneralizedGroup M.carrier :=
  M.isAddGeneralizedGroup

instance GenModuleCat.instSMul {R : Type*} [Ring R] (M : GenModuleCat R) :
    SMul R M.carrier :=
  M.smul

instance GenModuleCat.instGeneralizedModule {R : Type*} [Ring R] (M : GenModuleCat R) :
    GeneralizedModule R M.carrier :=
  M.generalizedModule

/-- Note 6: Category $\mathcal{GM}$ of generalized $R$-modules and their homomorphisms. -/
instance instCategoryGenModuleCat (R : Type*) [Ring R] : Category (GenModuleCat R) where
  Hom M N := GenModuleHom R M.carrier N.carrier
  id M := GenModuleHom.id R M.carrier
  comp f g := g.comp f

/-! ### Section 3: Example 9 — Pair Generalized Module Groupoid $M \times M$ -/

section PairModuleGroupoid

variable {R M : Type*} [Ring R] [AddSemigroup M] [IsAddGeneralizedGroup M]
  [SMul R M] [GeneralizedModule R M]

/-- Total arrow in the pair groupoid `Codiscrete X` from `a` to `b`. -/
abbrev codiscreteModArrow {X : Type*} (a b : X) : GrpdArrow (Codiscrete X) :=
  GrpdArrow.mk (a := Codiscrete.mk a) (b := Codiscrete.mk b) ()

/-- Scalar multiplication on total arrows of `Codiscrete M`. -/
@[instance_reducible]
def instSMulGrpdArrowCodiscrete : SMul R (GrpdArrow (Codiscrete M)) where
  smul r f := codiscreteModArrow (r • f.1.1.as) (r • f.1.2.as)

theorem generalizedModuleGrpdArrowCodiscrete :
    @GeneralizedModule R _ (GrpdArrow (Codiscrete M)) _ _ instSMulGrpdArrowCodiscrete := by
  let : SMul R (GrpdArrow (Codiscrete M)) := instSMulGrpdArrowCodiscrete
  refine
    { add_smul := fun r s f ↦ ?_
      smul_add := fun r f g ↦ ?_
      mul_smul := fun r s f ↦ ?_
      smul_localId := fun r f ↦ ?_
      one_smul := fun f ↦ ?_ }
  · rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    change codiscreteModArrow ((r + s) • a) ((r + s) • b) =
      codiscreteModArrow (r • a + s • a) (r • b + s • b)
    simp
  · rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    rcases g with ⟨⟨⟨c⟩, ⟨d⟩⟩, ⟨⟩⟩
    change codiscreteModArrow (r • (a + c)) (r • (b + d)) =
      codiscreteModArrow (r • a + r • c) (r • b + r • d)
    simp
  · rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    change codiscreteModArrow (r • (s • a)) (r • (s • b)) =
      codiscreteModArrow ((r * s) • a) ((r * s) • b)
    simp
  · rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    have hloc : AddGeneralizedGroup.localId (codiscreteModArrow a b) =
        codiscreteModArrow (AddGeneralizedGroup.localId a) (AddGeneralizedGroup.localId b) := by
      refine (AddGeneralizedGroup.localId_unique ?_ ?_).symm
      · change codiscreteModArrow (a + AddGeneralizedGroup.localId a)
          (b + AddGeneralizedGroup.localId b) = codiscreteModArrow a b
        simp
      · change codiscreteModArrow (AddGeneralizedGroup.localId a + a)
          (AddGeneralizedGroup.localId b + b) = codiscreteModArrow a b
        simp
    have hloc' : AddGeneralizedGroup.localId
        (⟨({ as := a }, { as := b }), PUnit.unit⟩ : GrpdArrow (Codiscrete M)) =
        codiscreteModArrow (AddGeneralizedGroup.localId a) (AddGeneralizedGroup.localId b) :=
      hloc
    rw [hloc']
    change codiscreteModArrow (r • AddGeneralizedGroup.localId a)
      (r • AddGeneralizedGroup.localId b) =
      codiscreteModArrow (AddGeneralizedGroup.localId a) (AddGeneralizedGroup.localId b)
    simp
  · rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    change codiscreteModArrow ((1 : R) • a) ((1 : R) • b) = codiscreteModArrow a b
    simp

/-- Example 9: For any generalized $R$-module `M`, the pair groupoid `Codiscrete M` ($M \times M$
over object set $M$) is a generalized $R$-module groupoid under componentwise operations. -/
noncomputable instance instGeneralizedModuleGroupoidCodiscrete :
    GeneralizedModuleGroupoid R (Codiscrete M) where
  smul := instSMulGrpdArrowCodiscrete
  generalizedModule := generalizedModuleGrpdArrowCodiscrete
  smulObj r a := Codiscrete.mk (r • a.as)
  dom_smul _ _ := rfl
  cod_smul _ _ := rfl
  smul_id _ _ := rfl
  smul_comp _ {a b c} _ _ := by
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rcases c with ⟨c⟩
    rfl

end PairModuleGroupoid

/-! ### Section 3: Category $\mathcal{GMG}$ and Proposition 3 — Pair Functor -/

/-- Bundled object in the category $\mathcal{GMG}$ (`GenModuleGroupoidCat R`) of generalized
$R$-module groupoids. -/
structure GenModuleGroupoidCat.{u, v} (R : Type*) [Ring R] where
  /-- Underlying object type of the groupoid. -/
  obj : Type u
  /-- Groupoid structure on `obj`. -/
  [groupoid : Groupoid.{v, u} obj]
  /-- Generalized $R$-module groupoid structure on `obj`. -/
  [genModGrpd : GeneralizedModuleGroupoid R obj]

instance GenModuleGroupoidCat.instGroupoid.{u, v} {R : Type*} [Ring R]
    (V : GenModuleGroupoidCat.{u, v} R) : Groupoid.{v, u} V.obj :=
  V.groupoid

instance GenModuleGroupoidCat.instGeneralizedModuleGroupoid.{u, v} {R : Type*} [Ring R]
    (V : GenModuleGroupoidCat.{u, v} R) : GeneralizedModuleGroupoid R V.obj :=
  V.genModGrpd

/-- Category $\mathcal{GMG}$ of generalized $R$-module groupoids and their homomorphisms. -/
instance instCategoryGenModuleGroupoidCat (R : Type*) [Ring R] :
    Category (GenModuleGroupoidCat R) where
  Hom V W := GenModuleGroupoidHom R V.obj W.obj
  id V := GenModuleGroupoidHom.id R V.obj
  comp f g := g.comp f

/-- Morphism map of the pair functor $F : \mathcal{GM} \to \mathcal{GMG}$ sending
$f : M_1 \to M_2$ to $(m, n) \mapsto (f(m), f(n))$. -/
noncomputable def pairFunctorMap {R : Type*} [Ring R] {M₁ M₂ : GenModuleCat R}
    (f : GenModuleHom R M₁.carrier M₂.carrier) :
    GenModuleGroupoidHom R (Codiscrete M₁.carrier) (Codiscrete M₂.carrier) where
  toFunctor :=
    { obj := fun x ↦ Codiscrete.mk (f x.as)
      map := fun _ ↦ () }
  map_add' x y := by
    rcases x with ⟨⟨⟨a₁⟩, ⟨b₁⟩⟩, ⟨⟩⟩
    rcases y with ⟨⟨⟨a₂⟩, ⟨b₂⟩⟩, ⟨⟩⟩
    change codiscreteModArrow (f (a₁ + a₂)) (f (b₁ + b₂)) =
      codiscreteModArrow (f a₁ + f a₂) (f b₁ + f b₂)
    simp
  map_smul' r x := by
    rcases x with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    change codiscreteModArrow (f (r • a)) (f (r • b)) =
      codiscreteModArrow (r • f a) (r • f b)
    simp

/-- Proposition 3: The functor $F : \mathcal{GM} \to \mathcal{GMG}$ mapping a generalized
$R$-module $M$ to the pair generalized $R$-module groupoid $M \times M$ (`Codiscrete M`) and a
homomorphism $f$ to $(m, n) \mapsto (f(m), f(n))$. -/
noncomputable def pairFunctor (R : Type*) [Ring R] :
    GenModuleCat R ⥤ GenModuleGroupoidCat R where
  obj M := ⟨Codiscrete M.carrier⟩
  map f := pairFunctorMap f
  map_id M :=
    GenModuleGroupoidHom.ext
      (CategoryTheory.Functor.ext (fun x ↦ by cases x; rfl) (fun _ _ _ ↦ rfl))
  map_comp f g :=
    GenModuleGroupoidHom.ext
      (CategoryTheory.Functor.ext (fun x ↦ by cases x; rfl) (fun _ _ _ ↦ rfl))

/-! ### Section 3: Proposition 4 — Arbitrary Products of Generalized $R$-Module Groupoids -/

section PiGroupGroupoid

variable {I : Type*} {M : I → Type*}
  [∀ i, Groupoid (M i)] [∀ i, GeneralizedGroupGroupoid (M i)]

omit [∀ i, GeneralizedGroupGroupoid (M i)] in
/-- Projection of a total arrow of `∀ i, M i` to the `i`-th component groupoid. -/
def piProjArrow (i : I) (f : GrpdArrow (∀ j, M j)) : GrpdArrow (M i) :=
  GrpdArrow.mk (f.2 i)

/-- Componentwise addition of total arrows in `∀ i, M i`. -/
def piAddArrow (f g : GrpdArrow (∀ j, M j)) : GrpdArrow (∀ j, M j) :=
  ⟨(fun i ↦ (piProjArrow i f + piProjArrow i g).1.1,
    fun i ↦ (piProjArrow i f + piProjArrow i g).1.2),
   fun i ↦ (piProjArrow i f + piProjArrow i g).2⟩

omit [∀ i, GeneralizedGroupGroupoid (M i)] in
lemma piArrow_ext_of_proj {f g : GrpdArrow (∀ j, M j)}
    (hcomp : ∀ i : I, piProjArrow i f = piProjArrow i g) : f = g := by
  rcases f with ⟨⟨fa, fb⟩, ff⟩
  rcases g with ⟨⟨ga, gb⟩, gg⟩
  have hdom : fa = ga := funext fun i ↦ congrArg (fun u : GrpdArrow (M i) ↦ u.1.1) (hcomp i)
  have hcod : fb = gb := funext fun i ↦ congrArg (fun u : GrpdArrow (M i) ↦ u.1.2) (hcomp i)
  subst hdom hcod
  congr 1
  funext i
  exact eq_of_heq (Sigma.ext_iff.mp (hcomp i)).2

lemma grpdArrow_eq_of_snd_eq {V : Type*} [Category V]
    {a b : V} {f g : a ⟶ b} (h : f = g) :
    (⟨(a, b), f⟩ : GrpdArrow V) = ⟨(a, b), g⟩ := by
  subst h
  rfl

lemma grpdArrow_pi_comp_eq {I : Type*} {M : I → Type*} [∀ i, Groupoid (M i)] (i : I)
    (a₁' b₁' c₁' : ∀ j, M j)
    {a₂ b₂ c₂ d₂ : M i}
    {a₂' b₂' c₂' d₂' : ∀ j, M j}
    (ha₁ : a₁' i = a₂) (hb₁ : b₂ = b₁' i) (hb₂ : b₁' i = c₂) (hc₁ : d₂ = c₁' i)
    (ha₁' : a₁' = a₂') (hb₁' : b₂' = b₁') (hb₂' : b₁' = c₂') (hc₁' : d₂' = c₁')
    {m₁ : a₂ ⟶ b₂} {m₂ : c₂ ⟶ d₂}
    (m₁' : ∀ j, a₂' j ⟶ b₂' j) (m₂' : ∀ j, c₂' j ⟶ d₂' j)
    (hm₁ : m₁ ≍ m₁' i) (hm₂ : m₂ ≍ m₂' i) :
    (eqToHom ha₁ ≫ m₁ ≫ eqToHom hb₁) ≫
      (eqToHom hb₂ ≫ m₂ ≫ eqToHom hc₁) =
    (GrpdArrow.mk ((eqToHom ha₁' ≫ m₁' ≫ eqToHom hb₁') ≫
      (eqToHom hb₂' ≫ m₂' ≫ eqToHom hc₁'))).2 i := by
  subst ha₁' hb₁' hb₂' hc₁' ha₁ hb₁ hb₂ hc₁
  cases hm₁
  cases hm₂
  simp only [GrpdArrow.mk_snd, CategoryTheory.eqToHom_refl, Pi.comp_apply,
    Category.id_comp, Category.comp_id]

/-- Componentwise additive semigroup structure on total arrows of `∀ j, M j`. -/
@[instance_reducible]
def instAddSemigroupPiGrpdArrow : AddSemigroup (GrpdArrow (∀ j, M j)) where
  add := piAddArrow
  add_assoc f g h :=
    piArrow_ext_of_proj fun i ↦ add_assoc (piProjArrow i f) (piProjArrow i g) (piProjArrow i h)

private noncomputable def piLocalIdArrow (f : GrpdArrow (∀ j, M j)) : GrpdArrow (∀ j, M j) :=
  ⟨(fun i ↦ (AddGeneralizedGroup.localId (piProjArrow i f)).1.1,
    fun i ↦ (AddGeneralizedGroup.localId (piProjArrow i f)).1.2),
   fun i ↦ (AddGeneralizedGroup.localId (piProjArrow i f)).2⟩

private noncomputable def piNegArrow (f : GrpdArrow (∀ j, M j)) : GrpdArrow (∀ j, M j) :=
  ⟨(fun i ↦ (AddGeneralizedGroup.neg (piProjArrow i f)).1.1,
    fun i ↦ (AddGeneralizedGroup.neg (piProjArrow i f)).1.2),
   fun i ↦ (AddGeneralizedGroup.neg (piProjArrow i f)).2⟩

private lemma piAddArrow_localId_right (f : GrpdArrow (∀ j, M j)) :
    piAddArrow f (piLocalIdArrow f) = f :=
  piArrow_ext_of_proj fun i ↦ AddGeneralizedGroup.add_localId (piProjArrow i f)

private lemma piLocalId_addArrow_left (f : GrpdArrow (∀ j, M j)) :
    piAddArrow (piLocalIdArrow f) f = f :=
  piArrow_ext_of_proj fun i ↦ AddGeneralizedGroup.localId_add (piProjArrow i f)

private lemma piAddArrow_neg_right (f : GrpdArrow (∀ j, M j)) :
    piAddArrow f (piNegArrow f) = piLocalIdArrow f :=
  piArrow_ext_of_proj fun i ↦ AddGeneralizedGroup.add_neg (piProjArrow i f)

private lemma piNeg_addArrow_left (f : GrpdArrow (∀ j, M j)) :
    piAddArrow (piNegArrow f) f = piLocalIdArrow f :=
  piArrow_ext_of_proj fun i ↦ AddGeneralizedGroup.neg_add (piProjArrow i f)

theorem isAddGeneralizedGroupPiGrpdArrow :
    @IsAddGeneralizedGroup (GrpdArrow (∀ j, M j)) instAddSemigroupPiGrpdArrow := by
  let : AddSemigroup (GrpdArrow (∀ j, M j)) := instAddSemigroupPiGrpdArrow
  refine IsAddGeneralizedGroup.ofMultiplicative ?_
  refine
    { nonempty' := ?_
      existsUnique_id := fun f ↦ ?_
      exists_inv := fun f ↦ ?_ }
  · have hobj : ∀ i : I, M i := fun i ↦
      (Multiplicative.toAdd
        (Classical.choice
          (IsGeneralizedGroup.nonempty' (G := Multiplicative (GrpdArrow (M i)))))).1.1
    exact ⟨Multiplicative.ofAdd (GrpdArrow.mk (𝟙 hobj))⟩
  · refine ⟨Multiplicative.ofAdd (piLocalIdArrow f),
      ⟨piAddArrow_localId_right f, piLocalId_addArrow_left f⟩, ?_⟩
    intro e ⟨hfe, hef⟩
    refine piArrow_ext_of_proj fun i ↦ ?_
    exact AddGeneralizedGroup.localId_unique
      (congrArg (piProjArrow i) hfe) (congrArg (piProjArrow i) hef)
  · exact ⟨Multiplicative.ofAdd (piNegArrow f), Multiplicative.ofAdd (piLocalIdArrow f),
      ⟨piAddArrow_localId_right f, piLocalId_addArrow_left f⟩,
      piAddArrow_neg_right f, piNeg_addArrow_left f⟩

private lemma piLocalId_eq (f : GrpdArrow (∀ j, M j)) :
    @AddGeneralizedGroup.localId (GrpdArrow (∀ j, M j)) instAddSemigroupPiGrpdArrow
      isAddGeneralizedGroupPiGrpdArrow f = piLocalIdArrow f := by
  let : AddSemigroup (GrpdArrow (∀ j, M j)) := instAddSemigroupPiGrpdArrow
  let : IsAddGeneralizedGroup (GrpdArrow (∀ j, M j)) := isAddGeneralizedGroupPiGrpdArrow
  exact (AddGeneralizedGroup.localId_unique
    (piAddArrow_localId_right f) (piLocalId_addArrow_left f)).symm

private lemma piNeg_eq (f : GrpdArrow (∀ j, M j)) :
    @AddGeneralizedGroup.neg (GrpdArrow (∀ j, M j)) instAddSemigroupPiGrpdArrow
      isAddGeneralizedGroupPiGrpdArrow f = piNegArrow f := by
  let : AddSemigroup (GrpdArrow (∀ j, M j)) := instAddSemigroupPiGrpdArrow
  let : IsAddGeneralizedGroup (GrpdArrow (∀ j, M j)) := isAddGeneralizedGroupPiGrpdArrow
  refine (AddGeneralizedGroup.neg_unique ?_ ?_).symm
  · rw [piLocalId_eq]; exact piAddArrow_neg_right f
  · rw [piLocalId_eq]; exact piNeg_addArrow_left f

/-- Componentwise generalized group groupoid structure on `∀ i : I, M i`. -/
noncomputable instance Pi.instGeneralizedGroupGroupoid :
    GeneralizedGroupGroupoid (∀ i : I, M i) where
  addSemigroup := instAddSemigroupPiGrpdArrow
  isAddGeneralizedGroup := isAddGeneralizedGroupPiGrpdArrow
  addObj a b i := GeneralizedGroupGroupoid.addObj (a i) (b i)
  dom_add f g := funext fun i ↦ GeneralizedGroupGroupoid.dom_add (piProjArrow i f) (piProjArrow i g)
  cod_add f g := funext fun i ↦ GeneralizedGroupGroupoid.cod_add (piProjArrow i f) (piProjArrow i g)
  id_add_id a b :=
    piArrow_ext_of_proj fun i ↦ GeneralizedGroupGroupoid.id_add_id (a i) (b i)
  interchange f₁ g₁ f₂ g₂ :=
    piArrow_ext_of_proj fun i ↦
      (GeneralizedGroupGroupoid.interchange (f₁ i) (g₁ i) (f₂ i) (g₂ i)).trans
        (grpdArrow_eq_of_snd_eq
          (grpdArrow_pi_comp_eq i
            (fun j ↦ GeneralizedGroupGroupoid.addObj
              (GrpdArrow.mk (f₁ j)).dom (GrpdArrow.mk (f₂ j)).dom)
            (fun j ↦ GeneralizedGroupGroupoid.addObj
              (GrpdArrow.mk (f₁ j)).cod (GrpdArrow.mk (f₂ j)).cod)
            (fun j ↦ GeneralizedGroupGroupoid.addObj
              (GrpdArrow.mk (g₁ j)).cod (GrpdArrow.mk (g₂ j)).cod)
            _ _ _ _ _ _ _ _
            (piAddArrow (GrpdArrow.mk f₁) (GrpdArrow.mk f₂)).2
            (piAddArrow (GrpdArrow.mk g₁) (GrpdArrow.mk g₂)).2
            (HEq.refl _) (HEq.refl _)))
  negObj a i := GeneralizedGroupGroupoid.negObj (a i)
  dom_neg f := by
    rw [piNeg_eq]
    exact funext fun i ↦ GeneralizedGroupGroupoid.dom_neg (piProjArrow i f)
  cod_neg f := by
    rw [piNeg_eq]
    exact funext fun i ↦ GeneralizedGroupGroupoid.cod_neg (piProjArrow i f)
  neg_id a := by
    rw [piNeg_eq]
    exact piArrow_ext_of_proj fun i ↦ GeneralizedGroupGroupoid.neg_id (a i)
  neg_comp f g := by
    rw [piNeg_eq]
    refine piArrow_ext_of_proj fun i ↦ ?_
    let : AddSemigroup (GrpdArrow (∀ j, M j)) := instAddSemigroupPiGrpdArrow
    let : IsAddGeneralizedGroup (GrpdArrow (∀ j, M j)) := isAddGeneralizedGroupPiGrpdArrow
    have hnegf : (AddGeneralizedGroup.neg (GrpdArrow.mk f)) = piNegArrow (GrpdArrow.mk f) :=
      piNeg_eq _
    have hnegg : (AddGeneralizedGroup.neg (GrpdArrow.mk g)) = piNegArrow (GrpdArrow.mk g) :=
      piNeg_eq _
    exact (GeneralizedGroupGroupoid.neg_comp (f i) (g i)).trans
      (grpdArrow_eq_of_snd_eq
        (grpdArrow_pi_comp_eq i
          (fun j ↦ GeneralizedGroupGroupoid.negObj (GrpdArrow.mk (f j)).dom)
          (fun j ↦ GeneralizedGroupGroupoid.negObj (GrpdArrow.mk (f j)).cod)
          (fun j ↦ GeneralizedGroupGroupoid.negObj (GrpdArrow.mk (g j)).cod)
          _ _ _ _ _ _ _ _
          (AddGeneralizedGroup.neg (GrpdArrow.mk f)).2
          (AddGeneralizedGroup.neg (GrpdArrow.mk g)).2
          (Sigma.ext_iff.mp (congrArg (piProjArrow i) hnegf)).2.symm
          (Sigma.ext_iff.mp (congrArg (piProjArrow i) hnegg)).2.symm))
  localIdObj a i := GeneralizedGroupGroupoid.localIdObj (a i)
  dom_localId f := by
    rw [piLocalId_eq]
    exact funext fun i ↦ GeneralizedGroupGroupoid.dom_localId (piProjArrow i f)
  cod_localId f := by
    rw [piLocalId_eq]
    exact funext fun i ↦ GeneralizedGroupGroupoid.cod_localId (piProjArrow i f)
  localId_id a := by
    rw [piLocalId_eq]
    exact piArrow_ext_of_proj fun i ↦ GeneralizedGroupGroupoid.localId_id (a i)
  localId_comp f g := by
    rw [piLocalId_eq]
    refine piArrow_ext_of_proj fun i ↦ ?_
    let : AddSemigroup (GrpdArrow (∀ j, M j)) := instAddSemigroupPiGrpdArrow
    let : IsAddGeneralizedGroup (GrpdArrow (∀ j, M j)) := isAddGeneralizedGroupPiGrpdArrow
    have hlocf :
        (AddGeneralizedGroup.localId (GrpdArrow.mk f)) = piLocalIdArrow (GrpdArrow.mk f) :=
      piLocalId_eq _
    have hlocg :
        (AddGeneralizedGroup.localId (GrpdArrow.mk g)) = piLocalIdArrow (GrpdArrow.mk g) :=
      piLocalId_eq _
    exact (GeneralizedGroupGroupoid.localId_comp (f i) (g i)).trans
      (grpdArrow_eq_of_snd_eq
        (grpdArrow_pi_comp_eq i
          (fun j ↦ GeneralizedGroupGroupoid.localIdObj (GrpdArrow.mk (f j)).dom)
          (fun j ↦ GeneralizedGroupGroupoid.localIdObj (GrpdArrow.mk (f j)).cod)
          (fun j ↦ GeneralizedGroupGroupoid.localIdObj (GrpdArrow.mk (g j)).cod)
          _ _ _ _ _ _ _ _
          (AddGeneralizedGroup.localId (GrpdArrow.mk f)).2
          (AddGeneralizedGroup.localId (GrpdArrow.mk g)).2
          (Sigma.ext_iff.mp (congrArg (piProjArrow i) hlocf)).2.symm
          (Sigma.ext_iff.mp (congrArg (piProjArrow i) hlocg)).2.symm))

end PiGroupGroupoid

section PiModuleGroupoid

variable {R : Type*} [Ring R] {I : Type*} {M : I → Type*}
  [∀ i, Groupoid (M i)] [∀ i, GeneralizedModuleGroupoid R (M i)]

/-- Componentwise scalar multiplication on total arrows of `∀ i, M i`. -/
def piSmulArrow (r : R) (f : GrpdArrow (∀ j, M j)) : GrpdArrow (∀ j, M j) :=
  ⟨(fun i ↦ (r • piProjArrow i f).1.1,
    fun i ↦ (r • piProjArrow i f).1.2),
   fun i ↦ (r • piProjArrow i f).2⟩

/-- Componentwise scalar multiplication structure on total arrows of `∀ j, M j`. -/
@[instance_reducible]
def instSMulPiGrpdArrow : SMul R (GrpdArrow (∀ j, M j)) where
  smul := piSmulArrow

/-- Componentwise scalar multiplication instance on total arrows of `∀ j, M j`. -/
local instance : SMul R (GrpdArrow (∀ j, M j)) := instSMulPiGrpdArrow

private lemma piProjArrow_add (f g : GrpdArrow (∀ j, M j)) (i : I) :
    piProjArrow i (f + g) = piProjArrow i f + piProjArrow i g :=
  Sigma.ext Prod.mk.eta (HEq.refl _)

private lemma piProjArrow_smul (r : R) (f : GrpdArrow (∀ j, M j)) (i : I) :
    piProjArrow i (r • f) = r • piProjArrow i f :=
  Sigma.ext Prod.mk.eta (HEq.refl _)

theorem generalizedModulePiGrpdArrow :
    @GeneralizedModule R _ (GrpdArrow (∀ j, M j))
      Pi.instGeneralizedGroupGroupoid.addSemigroup
      Pi.instGeneralizedGroupGroupoid.isAddGeneralizedGroup
      instSMulPiGrpdArrow where
  add_smul r s f :=
    piArrow_ext_of_proj fun i ↦ by
      rw [piProjArrow_smul, piProjArrow_add, piProjArrow_smul, piProjArrow_smul]
      exact GeneralizedModule.add_smul' r s (piProjArrow i f)
  smul_add r f g :=
    piArrow_ext_of_proj fun i ↦ by
      rw [piProjArrow_smul, piProjArrow_add, piProjArrow_add, piProjArrow_smul,
        piProjArrow_smul]
      exact GeneralizedModule.smul_add' r (piProjArrow i f) (piProjArrow i g)
  mul_smul r s f :=
    piArrow_ext_of_proj fun i ↦ by
      rw [piProjArrow_smul, piProjArrow_smul, piProjArrow_smul]
      exact GeneralizedModule.mul_smul' r s (piProjArrow i f)
  smul_localId r f := by
    have hlocf :
        @AddGeneralizedGroup.localId (GrpdArrow (∀ j, M j))
          Pi.instGeneralizedGroupGroupoid.addSemigroup
          Pi.instGeneralizedGroupGroupoid.isAddGeneralizedGroup f = piLocalIdArrow f :=
      piLocalId_eq f
    rw [hlocf]
    refine piArrow_ext_of_proj fun i ↦ ?_
    rw [piProjArrow_smul]
    have hloc : piProjArrow i (piLocalIdArrow f) =
        AddGeneralizedGroup.localId (piProjArrow i f) :=
      Sigma.ext Prod.mk.eta (HEq.refl _)
    rw [hloc]
    exact GeneralizedModule.smul_localId' r (piProjArrow i f)
  one_smul f :=
    piArrow_ext_of_proj fun i ↦ by
      rw [piProjArrow_smul]
      exact GeneralizedModule.one_smul' (piProjArrow i f)

/-- Proposition 4: For any family `{M_i}_{i : I}` of generalized $R$-module groupoids, the
product groupoid `∀ i : I, M i` is a generalized $R$-module groupoid under componentwise
operations. -/
noncomputable instance Pi.instGeneralizedModuleGroupoid :
    GeneralizedModuleGroupoid R (∀ i : I, M i) where
  smul := instSMulPiGrpdArrow
  generalizedModule := generalizedModulePiGrpdArrow
  smulObj r a i := GeneralizedModuleGroupoid.smulObj r (a i)
  dom_smul r f := funext fun i ↦ GeneralizedModuleGroupoid.dom_smul r (piProjArrow i f)
  cod_smul r f := funext fun i ↦ GeneralizedModuleGroupoid.cod_smul r (piProjArrow i f)
  smul_id r a :=
    piArrow_ext_of_proj fun i ↦ GeneralizedModuleGroupoid.smul_id r (a i)
  smul_comp r {_ _ _} f g :=
    piArrow_ext_of_proj fun i ↦
      (GeneralizedModuleGroupoid.smul_comp r (f i) (g i)).trans
        (grpdArrow_eq_of_snd_eq
          (grpdArrow_pi_comp_eq i
            (fun j ↦ GeneralizedModuleGroupoid.smulObj r (GrpdArrow.mk (f j)).dom)
            (fun j ↦ GeneralizedModuleGroupoid.smulObj r (GrpdArrow.mk (f j)).cod)
            (fun j ↦ GeneralizedModuleGroupoid.smulObj r (GrpdArrow.mk (g j)).cod)
            _ _ _ _ _ _ _ _
            (piSmulArrow r (GrpdArrow.mk f)).2
            (piSmulArrow r (GrpdArrow.mk g)).2
            (HEq.refl _) (HEq.refl _)))

end PiModuleGroupoid

end Papers.arxiv_2010_05756
