module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Chen, "Homotopy Type Theory in
   Isabelle", arXiv:2002.09282, https://arxiv.org/abs/2002.09282. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09282.EckmannHilton
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.Topology.Homotopy.Path
import Mathlib.GroupTheory.EckmannHilton

/-!
# Groupoid & Bicategorical Semantics, Engeler Model & Non-Vacuity Witnesses

Provides semantic models and unconditional non-degenerate joint-hypothesis witnesses for the
intensional MLTT object logic and proof infrastructure of Joshua Chen, *Homotopy Type Theory in
Isabelle* (`arXiv:2002.09282`, Sections 2–5, `main.tex:152-327`):

1. **Hofmann–Streicher Groupoid Semantics (`Mathlib.CategoryTheory.Groupoid`)**: constructs the
   path groupoid `PathGrpd G`, strict groupoid path induction `idIndGrpd` satisfying `Id-β`
   on the nose, and the delooping groupoid `DeloopZ2` ($B(\mathbb{Z}/2\mathbb{Z})$) witnessing
   failure of UIP (`deloopZ2_not_uip`) and separation of loops under `IdInd`
   (`deloopZ2_idInd_distinguishes_loops`).
2. **Bicategorical Horizontal Composition & Eckmann–Hilton (`Mathlib.CategoryTheory.Bicategory`,
   `Mathlib.GroupTheory.EckmannHilton`)**: proves equality of the two bicategorical horizontal
   compositions via `Bicategory.whisker_exchange` and commutativity of `End (𝟙 a)` directly via
   `EckmannHilton.mul_comm`.
3. **Calculational-Type Instances (`Mathlib.Topology.Homotopy.Path`)**: exhibits groupoid and
   topological path/homotopy instances of `CalculationalType` (`main.tex:286-293`).
4. **Engeler Graph Model `engelerModel`**: constructs an uncountable, capture-free
   `ValidMLTTModel` on `Set EngelerAtom`, proving `Conv` does not collapse universes
   (`not_conv_univ_zero_succ`), no closed derivation types a schematic metavariable
   (`not_derives_empty_metaVar`), and giving unconditional non-degenerate joint-hypothesis
   witnesses for every major structure and theorem in the formalization.

## Main definitions

* `Papers.arxiv_2002_09282.PathGrpd`, `idIndGrpd`, `DeloopZ2`, `z2SignMotive`: Hofmann–Streicher
  groupoid `Id`-elimination and non-UIP countermodel.
* `Papers.arxiv_2002_09282.bicatHorizComp`, `bicatHorizComp'`: bicategorical horizontal
  compositions of 2-morphisms.
* `Papers.arxiv_2002_09282.CalculationalType.ofGroupoid`, `CalculationalType.topologicalPath`,
  `CalculationalType.pathHomotopy`: groupoid and topological calculational types.
* `Papers.arxiv_2002_09282.EngelerAtom`, `engelerModel`: Engeler graph model of the embedded
  MLTT object logic.

## Main results

* `idIndGrpd_refl`, `deloopZ2_not_uip`, `deloopZ2_idInd_distinguishes_loops`.
* `bicatHorizComp_eq_bicatHorizComp'`, `bicat_omega2_comm`.
* `validMLTTModel_engelerModel`, `not_conv_univ_zero_succ`, `not_derives_empty_metaVar`.
* `pureModel_encodeRule_witness`, `sortIndices_out_of_order_witness`,
  `telescope_abstract_instantiate_witness`, `objCalcId_chain_witness`,
  `eckmannHilton_open_loops_witness`.
-/

public section

namespace Papers.arxiv_2002_09282

universe u v w

open CategoryTheory
open scoped CategoryTheory.Bicategory

/-! ### 1. Hofmann–Streicher Groupoid Semantics & Non-UIP Model -/

/-- Object of the path groupoid `PathGrpd G` of a groupoid `G`: a pair of endpoints `(src, tgt)`
together with a morphism `path : src ⟶ tgt`. -/
@[ext]
structure PathGrpd (G : Type u) [CategoryTheory.Groupoid.{v} G] : Type max u v where
  /-- Source object. -/
  src : G
  /-- Target object. -/
  tgt : G
  /-- Path morphism between `src` and `tgt`. -/
  path : src ⟶ tgt

/-- Morphism in `PathGrpd G`: a commutative square `(srcHom, tgtHom)` relating two paths. -/
@[ext]
structure PathGrpdHom {G : Type u} [CategoryTheory.Groupoid.{v} G]
    (x y : PathGrpd G) : Type v where
  /-- Source morphism. -/
  srcHom : x.src ⟶ y.src
  /-- Target morphism. -/
  tgtHom : x.tgt ⟶ y.tgt
  /-- Naturality square `x.path ≫ tgtHom = srcHom ≫ y.path`. -/
  comm : x.path ≫ tgtHom = srcHom ≫ y.path

/-- Groupoid structure on `PathGrpd G`. -/
public instance instGroupoidPathGrpd (G : Type u) [CategoryTheory.Groupoid.{v} G] :
    CategoryTheory.Groupoid.{v} (PathGrpd G) where
  Hom := PathGrpdHom
  id x := ⟨𝟙 x.src, 𝟙 x.tgt, by simp⟩
  comp f g :=
    ⟨f.srcHom ≫ g.srcHom, f.tgtHom ≫ g.tgtHom, by
      rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]⟩
  id_comp f := by ext <;> simp
  comp_id f := by ext <;> simp
  assoc f g h := by ext <;> simp
  inv {X Y} f :=
    ⟨Groupoid.inv f.srcHom, Groupoid.inv f.tgtHom, by
      calc Y.path ≫ Groupoid.inv f.tgtHom
          = Groupoid.inv f.srcHom ≫ (f.srcHom ≫ Y.path ≫ Groupoid.inv f.tgtHom) := by simp
        _ = Groupoid.inv f.srcHom ≫ (f.srcHom ≫ Y.path) ≫ Groupoid.inv f.tgtHom := by
            simp [Category.assoc]
        _ = Groupoid.inv f.srcHom ≫ (X.path ≫ f.tgtHom) ≫ Groupoid.inv f.tgtHom := by
            rw [← f.comm]
        _ = Groupoid.inv f.srcHom ≫ X.path := by simp [Category.assoc]⟩
  inv_comp f := by ext <;> simp
  comp_inv f := by ext <;> simp

/-- Canonical contraction morphism `(x, x, 𝟙 x) ⟶ (x, y, p)` in `PathGrpd G`. -/
@[expose] public def reflToPath {G : Type u} [CategoryTheory.Groupoid.{v} G]
    {x y : G} (p : x ⟶ y) : PathGrpd.mk x x (𝟙 x) ⟶ PathGrpd.mk x y p :=
  ⟨𝟙 x, p, by simp⟩

/-- On reflexivity `𝟙 x`, `reflToPath` is literally the identity morphism. -/
theorem reflToPath_id {G : Type u} [CategoryTheory.Groupoid.{v} G] (x : G) :
    reflToPath (𝟙 x) = 𝟙 (PathGrpd.mk x x (𝟙 x)) :=
  rfl

/-- A Hofmann–Streicher dependent type family (covariant presheaf of types) over the path groupoid
`PathGrpd G`. -/
structure PathGrpdFamily (G : Type u) [CategoryTheory.Groupoid.{v} G] :
    Type max u v (w + 1) where
  /-- Fiber type over each path object `(x, y, p)`. -/
  obj : PathGrpd G → Type w
  /-- Functorial transport along morphisms of `PathGrpd G`. -/
  map : ∀ {a b : PathGrpd G}, (a ⟶ b) → obj a → obj b
  /-- Identity law for transport. -/
  map_id : ∀ (a : PathGrpd G) (u : obj a), map (𝟙 a) u = u
  /-- Composition law for transport. -/
  map_comp : ∀ {a b c : PathGrpd G} (f : a ⟶ b) (g : b ⟶ c) (u : obj a),
    map (f ≫ g) u = map g (map f u)

/-- Hofmann–Streicher groupoid path induction (`Id`-eliminator) for any functorial motive
`C : PathGrpdFamily G` (`main.tex:152-154, 202`). -/
@[expose] public def idIndGrpd {G : Type u} [CategoryTheory.Groupoid.{v} G]
    (C : PathGrpdFamily.{u, v, w} G) (d : ∀ x : G, C.obj (PathGrpd.mk x x (𝟙 x)))
    {x y : G} (p : x ⟶ y) : C.obj (PathGrpd.mk x y p) :=
  C.map (reflToPath p) (d x)

/-- Groupoid path induction satisfies the strict judgmental `Id-β` computation rule on the nose. -/
theorem idIndGrpd_refl {G : Type u} [CategoryTheory.Groupoid.{v} G]
    (C : PathGrpdFamily.{u, v, w} G) (d : ∀ x : G, C.obj (PathGrpd.mk x x (𝟙 x))) (x : G) :
    idIndGrpd C d (𝟙 x) = d x := by
  change C.map (𝟙 (PathGrpd.mk x x (𝟙 x))) (d x) = d x
  exact C.map_id _ _

/-- Delooping groupoid `B(ℤ/2ℤ)` with one object and loop group `Bool` under `xor`. -/
inductive DeloopZ2 : Type where
  /-- Unique basepoint of `B(ℤ/2ℤ)`. -/
  | pt : DeloopZ2
  deriving DecidableEq, Repr

/-- Groupoid instance on `DeloopZ2 = B(ℤ/2ℤ)`. -/
public instance instGroupoidDeloopZ2 : CategoryTheory.Groupoid.{0} DeloopZ2 where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp a := by cases a <;> rfl
  comp_id a := by cases a <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  inv a := a
  inv_comp a := by cases a <;> rfl
  comp_inv a := by cases a <;> rfl

/-- Uniqueness of Identity Proofs (UIP) strictly fails in the groupoid model `DeloopZ2`:
there exist distinct loops `false ≠ true : pt ⟶ pt`. -/
theorem deloopZ2_not_uip :
    ¬ ∀ (x y : DeloopZ2) (p q : x ⟶ y), p = q := by
  intro h
  have hft : (false : DeloopZ2.pt ⟶ DeloopZ2.pt) = (true : DeloopZ2.pt ⟶ DeloopZ2.pt) :=
    h .pt .pt false true
  exact Bool.false_ne_true hft

/-- Nontrivial functorial motive `PathGrpdFamily DeloopZ2` transporting `Bool` by `xor (α ⊕ β)`. -/
@[expose] public def z2SignMotive : PathGrpdFamily.{0, 0, 0} DeloopZ2 where
  obj _ := Bool
  map f b := xor (xor f.srcHom f.tgtHom) b
  map_id _ b := by cases b <;> rfl
  map_comp f g b := by
    rcases f with ⟨a₁, b₁, _⟩
    rcases g with ⟨a₂, b₂, _⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases b <;> rfl

/-- Groupoid path induction distinguishes the two loops `false` and `true` in `DeloopZ2`,
confirming intensional proof relevance of `Id` without UIP. -/
theorem deloopZ2_idInd_distinguishes_loops :
    idIndGrpd z2SignMotive (fun _ ↦ false) (x := .pt) (y := .pt)
        (false : DeloopZ2.pt ⟶ DeloopZ2.pt) ≠
      idIndGrpd z2SignMotive (fun _ ↦ false) (x := .pt) (y := .pt)
        (true : DeloopZ2.pt ⟶ DeloopZ2.pt) :=
  Bool.false_ne_true

/-! ### 2. Bicategorical Horizontal Composition & Eckmann–Hilton (`Mathlib`) -/

/-- First bicategorical horizontal composition of 2-morphisms: `(α ▷ q) ≫ (p' ◁ β)`
(`main.tex:318-319`, Figure 1). -/
@[expose] public def bicatHorizComp (B : Type u) [CategoryTheory.Bicategory.{w, v} B]
    {a b c : B} {p p' : a ⟶ b} {q q' : b ⟶ c} (α : p ⟶ p') (β : q ⟶ q') :
    p ≫ q ⟶ p' ≫ q' :=
  (α ▷ q) ≫ (p' ◁ β)

/-- Second bicategorical horizontal composition of 2-morphisms: `(p ◁ β) ≫ (α ▷ q')`
(`main.tex:318-319`, Figure 1). -/
@[expose] public def bicatHorizComp' (B : Type u) [CategoryTheory.Bicategory.{w, v} B]
    {a b c : B} {p p' : a ⟶ b} {q q' : b ⟶ c} (α : p ⟶ p') (β : q ⟶ q') :
    p ≫ q ⟶ p' ≫ q' :=
  (p ◁ β) ≫ (α ▷ q')

/-- The two bicategorical horizontal compositions agree by the interchange law
(`CategoryTheory.Bicategory.whisker_exchange`, corresponding to Figure 1 at `main.tex:318`). -/
theorem bicatHorizComp_eq_bicatHorizComp' (B : Type u) [CategoryTheory.Bicategory.{w, v} B]
    {a b c : B} {p p' : a ⟶ b} {q q' : b ⟶ c} (α : p ⟶ p') (β : q ⟶ q') :
    bicatHorizComp B α β = bicatHorizComp' B α β :=
  (CategoryTheory.Bicategory.whisker_exchange α β).symm

/-- **Bicategorical Eckmann–Hilton Theorem**: for any object `a` in a bicategory `B`, vertical
composition on 2-endomorphisms `End (𝟙 a) := (𝟙 a ⟶ 𝟙 a)` is commutative, derived directly from
`EckmannHilton.mul_comm` (`Mathlib.GroupTheory.EckmannHilton`). -/
theorem bicat_omega2_comm (B : Type u) [CategoryTheory.Bicategory.{w, v} B]
    (a : B) (α β : 𝟙 a ⟶ 𝟙 a) : α ≫ β = β ≫ α := by
  let hMul : (𝟙 a ⟶ 𝟙 a) → (𝟙 a ⟶ 𝟙 a) → (𝟙 a ⟶ 𝟙 a) :=
    fun f g ↦ (λ_ (𝟙 a)).inv ≫ (f ▷ 𝟙 a) ≫ (𝟙 a ◁ g) ≫ (λ_ (𝟙 a)).hom
  have hU1 : EckmannHilton.IsUnital hMul (𝟙 (𝟙 a)) :=
    { left_id := fun f ↦ by
        dsimp [hMul]
        rw [Bicategory.id_whiskerRight, Category.id_comp]
        exact (Bicategory.id_whiskerLeft_symm f).symm
      right_id := fun f ↦ by
        dsimp [hMul]
        rw [Bicategory.whiskerLeft_id, Category.id_comp,
          Bicategory.unitors_inv_equal, Bicategory.unitors_equal]
        exact (Bicategory.whiskerRight_id_symm f).symm }
  have hU2 : EckmannHilton.IsUnital (fun f g : 𝟙 a ⟶ 𝟙 a ↦ f ≫ g) (𝟙 (𝟙 a)) :=
    { left_id := Category.id_comp, right_id := Category.comp_id }
  have hDist : ∀ f₁ f₂ g₁ g₂ : 𝟙 a ⟶ 𝟙 a,
      hMul (f₁ ≫ f₂) (g₁ ≫ g₂) = hMul f₁ g₁ ≫ hMul f₂ g₂ := by
    intro f₁ f₂ g₁ g₂
    dsimp [hMul]
    rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
    calc (λ_ (𝟙 a)).inv ≫ (f₁ ▷ 𝟙 a ≫ f₂ ▷ 𝟙 a) ≫ (𝟙 a ◁ g₁ ≫ 𝟙 a ◁ g₂) ≫ (λ_ (𝟙 a)).hom
        = (λ_ (𝟙 a)).inv ≫ f₁ ▷ 𝟙 a ≫ (f₂ ▷ 𝟙 a ≫ 𝟙 a ◁ g₁) ≫ 𝟙 a ◁ g₂ ≫ (λ_ (𝟙 a)).hom := by
            simp only [Category.assoc]
      _ = (λ_ (𝟙 a)).inv ≫ f₁ ▷ 𝟙 a ≫ (𝟙 a ◁ g₁ ≫ f₂ ▷ 𝟙 a) ≫ 𝟙 a ◁ g₂ ≫ (λ_ (𝟙 a)).hom := by
            rw [Bicategory.whisker_exchange]
      _ = (λ_ (𝟙 a)).inv ≫ f₁ ▷ 𝟙 a ≫ 𝟙 a ◁ g₁ ≫ ((λ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv) ≫
            f₂ ▷ 𝟙 a ≫ 𝟙 a ◁ g₂ ≫ (λ_ (𝟙 a)).hom := by
            simp only [Iso.hom_inv_id, Category.id_comp, Category.assoc]
      _ = ((λ_ (𝟙 a)).inv ≫ f₁ ▷ 𝟙 a ≫ 𝟙 a ◁ g₁ ≫ (λ_ (𝟙 a)).hom) ≫
            ((λ_ (𝟙 a)).inv ≫ f₂ ▷ 𝟙 a ≫ 𝟙 a ◁ g₂ ≫ (λ_ (𝟙 a)).hom) := by
            simp only [Category.assoc]
  exact (EckmannHilton.mul_comm hU1 hU2 hDist).comm α β

/-! ### 3. Groupoid & Topological Calculational-Type Instances (`main.tex:286-293`) -/

/-- Every `CategoryTheory.Groupoid` carries a `CalculationalType` structure with morphisms as
proof-relevant calculational steps. -/
@[expose] public def CalculationalType.ofGroupoid (G : Type u) [CategoryTheory.Groupoid.{v} G] :
    CalculationalType.{u, v} G where
  rel x y := x ⟶ y
  comp p q := p ≫ q

/-- Every topological space `X` carries a `CalculationalType` whose relations are homotopy classes
of paths (`Path.Homotopic.Quotient`, `Mathlib.Topology.Homotopy.Path`). -/
@[expose] public noncomputable def CalculationalType.topologicalPath (X : Type u)
    [TopologicalSpace X] : CalculationalType.{u, u} X where
  rel x y := Path.Homotopic.Quotient x y
  comp p q := p.trans q

/-- For fixed endpoints `x₀ x₁ : X` in a topological space, paths `Path x₀ x₁` form a
`CalculationalType` under explicit path homotopies `Path.Homotopy`. -/
@[expose] public noncomputable def CalculationalType.pathHomotopy (X : Type u) [TopologicalSpace X]
    (x₀ x₁ : X) : CalculationalType.{u, u} (Path x₀ x₁) where
  rel p q := Path.Homotopy p q
  comp F G := F.trans G

/-! ### 4. Engeler Graph Model `engelerModel` & Consistency Corollaries -/

/-- Atoms of Engeler's graph model `D = Set EngelerAtom` for the untyped reduction semantics of
`IsabelleHoTTSystem`. Even base atoms model schematic metavariables; odd base atoms `2*i + 1`
model universe levels `U i`. -/
inductive EngelerAtom : Type where
  /-- Ground atom indexed by `ℕ`. -/
  | base : ℕ → EngelerAtom
  /-- Function-graph atom `L → b` for a finite list of input atoms `L`. -/
  | arrow : List EngelerAtom → EngelerAtom → EngelerAtom

/-- Graph-model application on `Set EngelerAtom`. -/
@[expose] public def appE (f x : Set EngelerAtom) : Set EngelerAtom :=
  { b | ∃ L : List EngelerAtom, .arrow L b ∈ f ∧ ∀ a ∈ L, a ∈ x }

/-- Graph-model abstraction on `Set EngelerAtom`. -/
@[expose] public def lamE (F : Set EngelerAtom → Set EngelerAtom) : Set EngelerAtom :=
  { a | ∃ (L : List EngelerAtom) (b : EngelerAtom),
      a = .arrow L b ∧ b ∈ F { u | u ∈ L } }

/-- Bound-variable environment extension (`cons` at index `0`). -/
@[expose] public def consEnv (v : Set EngelerAtom) (β : ℕ → Set EngelerAtom) :
    ℕ → Set EngelerAtom
  | 0 => v
  | n + 1 => β n

/-- Denotational evaluation of `Term` into `Set EngelerAtom`. -/
@[expose] public def evalE (ρ β : ℕ → Set EngelerAtom) : Term → Set EngelerAtom
  | .bvar n => β n
  | .fvar x => ρ x
  | .metaVar m => { .base (2 * m) }
  | .univ i => { .base (2 * i.toNat + 1) }
  | .pi _ _ => ∅
  | .lam _ b => lamE fun v ↦ evalE ρ (consEnv v β) b
  | .app f a => appE (evalE ρ β f) (evalE ρ β a)
  | .sig _ _ => ∅
  | .pair a b => lamE fun f ↦ appE (appE f (evalE ρ β a)) (evalE ρ β b)
  | .sigInd _ _ _ f p =>
      appE (evalE ρ β p) (lamE fun x ↦ lamE fun y ↦ evalE ρ (consEnv y (consEnv x β)) f)
  | .idTy _ _ _ => ∅
  | .refl _ x => lamE fun d ↦ appE d (evalE ρ β x)
  | .idInd _ _ d _ _ p => appE (evalE ρ β p) (lamE fun x ↦ evalE ρ (consEnv x β) d)

private theorem appE_mono {f₁ f₂ x₁ x₂ : Set EngelerAtom} (hf : f₁ ⊆ f₂) (hx : x₁ ⊆ x₂) :
    appE f₁ x₁ ⊆ appE f₂ x₂ := by
  rintro b ⟨L, hL, hsub⟩
  exact ⟨L, hf hL, fun a ha ↦ hx (hsub a ha)⟩

private theorem lamE_mono {F₁ F₂ : Set EngelerAtom → Set EngelerAtom} (h : ∀ v, F₁ v ⊆ F₂ v) :
    lamE F₁ ⊆ lamE F₂ := by
  rintro a ⟨L, b, rfl, hb⟩
  exact ⟨L, b, rfl, h _ hb⟩

private theorem consEnv_mono {v₁ v₂ : Set EngelerAtom} {β₁ β₂ : ℕ → Set EngelerAtom}
    (hv : v₁ ⊆ v₂) (hβ : ∀ k, β₁ k ⊆ β₂ k) : ∀ k, consEnv v₁ β₁ k ⊆ consEnv v₂ β₂ k
  | 0 => hv
  | _ + 1 => hβ _

private theorem evalE_mono {t : Term} {ρ : ℕ → Set EngelerAtom}
    {β₁ β₂ : ℕ → Set EngelerAtom} (hβ : ∀ k, β₁ k ⊆ β₂ k) :
    evalE ρ β₁ t ⊆ evalE ρ β₂ t := by
  induction t generalizing β₁ β₂ with
  | bvar n => exact hβ n
  | fvar _ | metaVar _ | univ _ | pi _ _ | sig _ _ | idTy _ _ _ => exact Set.Subset.rfl
  | lam _ _ _ ihb => exact lamE_mono fun v ↦ ihb (consEnv_mono Set.Subset.rfl hβ)
  | app _ _ ihf iha => exact appE_mono (ihf hβ) (iha hβ)
  | pair _ _ iha ihb =>
      exact lamE_mono fun f ↦ appE_mono (appE_mono Set.Subset.rfl (iha hβ)) (ihb hβ)
  | sigInd _ _ _ _ _ _ _ _ ihf ihp =>
      exact appE_mono (ihp hβ)
        (lamE_mono fun x ↦ lamE_mono fun y ↦
          ihf (consEnv_mono Set.Subset.rfl (consEnv_mono Set.Subset.rfl hβ)))
  | refl _ _ _ ihx => exact lamE_mono fun d ↦ appE_mono Set.Subset.rfl (ihx hβ)
  | idInd _ _ _ _ _ _ _ _ ihd _ _ ihp =>
      exact appE_mono (ihp hβ) (lamE_mono fun x ↦ ihd (consEnv_mono Set.Subset.rfl hβ))

private abbrev FinEnv (γ : ℕ → List EngelerAtom) : ℕ → Set EngelerAtom :=
  fun k ↦ { a | a ∈ γ k }

private theorem finEnv_sub_append_left (γ₁ γ₂ : ℕ → List EngelerAtom) :
    ∀ k, FinEnv γ₁ k ⊆ FinEnv (fun j ↦ γ₁ j ++ γ₂ j) k :=
  fun _ _ ha ↦ List.mem_append_left _ ha

private theorem finEnv_sub_append_right (γ₁ γ₂ : ℕ → List EngelerAtom) :
    ∀ k, FinEnv γ₂ k ⊆ FinEnv (fun j ↦ γ₁ j ++ γ₂ j) k :=
  fun _ _ ha ↦ List.mem_append_right _ ha

private theorem list_compact {P : (ℕ → Set EngelerAtom) → EngelerAtom → Prop}
    (hmono : ∀ {β₁ β₂ : ℕ → Set EngelerAtom}, (∀ k, β₁ k ⊆ β₂ k) → ∀ a, P β₁ a → P β₂ a)
    (hcomp : ∀ {β : ℕ → Set EngelerAtom} {a : EngelerAtom}, P β a →
      ∃ γ : ℕ → List EngelerAtom, (∀ k x, x ∈ γ k → x ∈ β k) ∧ P (FinEnv γ) a)
    {β : ℕ → Set EngelerAtom} {L : List EngelerAtom} (hL : ∀ a ∈ L, P β a) :
    ∃ γ : ℕ → List EngelerAtom, (∀ k x, x ∈ γ k → x ∈ β k) ∧ ∀ a ∈ L, P (FinEnv γ) a := by
  induction L with
  | nil =>
      exact ⟨fun _ ↦ [], fun _ _ h ↦ absurd h (List.not_mem_nil),
        fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | cons a L ih =>
      obtain ⟨γ₁, hsub₁, ha₁⟩ := hcomp (hL a (List.mem_cons_self ..))
      obtain ⟨γ₂, hsub₂, hL₂⟩ := ih fun b hb ↦ hL b (List.mem_cons_of_mem _ hb)
      refine ⟨fun k ↦ γ₁ k ++ γ₂ k, fun k x hx ↦ ?_, fun b hb ↦ ?_⟩
      · rcases List.mem_append.mp hx with h | h
        · exact hsub₁ k x h
        · exact hsub₂ k x h
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact hmono (finEnv_sub_append_left γ₁ γ₂) _ ha₁
        · exact hmono (finEnv_sub_append_right γ₁ γ₂) _ (hL₂ b hb)

private theorem appE_compact {F G : (ℕ → Set EngelerAtom) → Set EngelerAtom}
    (hFm : ∀ {β₁ β₂}, (∀ k, β₁ k ⊆ β₂ k) → F β₁ ⊆ F β₂)
    (hGm : ∀ {β₁ β₂}, (∀ k, β₁ k ⊆ β₂ k) → G β₁ ⊆ G β₂)
    (hFc : ∀ {β a}, a ∈ F β →
      ∃ γ : ℕ → List EngelerAtom, (∀ k x, x ∈ γ k → x ∈ β k) ∧ a ∈ F (FinEnv γ))
    (hGc : ∀ {β a}, a ∈ G β →
      ∃ γ : ℕ → List EngelerAtom, (∀ k x, x ∈ γ k → x ∈ β k) ∧ a ∈ G (FinEnv γ))
    {β : ℕ → Set EngelerAtom} {a : EngelerAtom} (ha : a ∈ appE (F β) (G β)) :
    ∃ γ : ℕ → List EngelerAtom, (∀ k x, x ∈ γ k → x ∈ β k) ∧
      a ∈ appE (F (FinEnv γ)) (G (FinEnv γ)) := by
  rcases ha with ⟨L, hLF, hLG⟩
  obtain ⟨γ₁, hsub₁, hLF₁⟩ := hFc hLF
  obtain ⟨γ₂, hsub₂, hLG₂⟩ := list_compact (P := fun β x ↦ x ∈ G β)
    (fun hsub _ hx ↦ hGm hsub hx) hGc hLG
  refine ⟨fun k ↦ γ₁ k ++ γ₂ k, fun k x hx ↦ ?_, L,
    hFm (finEnv_sub_append_left γ₁ γ₂) hLF₁,
    fun b hb ↦ hGm (finEnv_sub_append_right γ₁ γ₂) (hLG₂ b hb)⟩
  rcases List.mem_append.mp hx with h | h
  · exact hsub₁ k x h
  · exact hsub₂ k x h

private theorem lamE_compact {F : (ℕ → Set EngelerAtom) → Set EngelerAtom}
    (hFm : ∀ {β₁ β₂}, (∀ k, β₁ k ⊆ β₂ k) → F β₁ ⊆ F β₂)
    (hFc : ∀ {β a}, a ∈ F β →
      ∃ γ : ℕ → List EngelerAtom, (∀ k x, x ∈ γ k → x ∈ β k) ∧ a ∈ F (FinEnv γ))
    {β : ℕ → Set EngelerAtom} {a : EngelerAtom} (ha : a ∈ lamE fun v ↦ F (consEnv v β)) :
    ∃ γ : ℕ → List EngelerAtom, (∀ k x, x ∈ γ k → x ∈ β k) ∧
      a ∈ lamE fun v ↦ F (consEnv v (FinEnv γ)) := by
  rcases ha with ⟨L, b, rfl, hb⟩
  obtain ⟨γ, hsub, hbγ⟩ := hFc hb
  refine ⟨fun k ↦ γ (k + 1), fun k x hx ↦ hsub (k + 1) x hx, L, b, rfl, ?_⟩
  refine hFm ?_ hbγ
  intro k
  cases k with
  | zero => exact fun x hx ↦ hsub 0 x hx
  | succ k => exact Set.Subset.rfl

private theorem evalE_compact {t : Term} {ρ : ℕ → Set EngelerAtom} :
    ∀ {β : ℕ → Set EngelerAtom} {a : EngelerAtom}, a ∈ evalE ρ β t →
      ∃ γ : ℕ → List EngelerAtom, (∀ k x, x ∈ γ k → x ∈ β k) ∧ a ∈ evalE ρ (FinEnv γ) t := by
  induction t with
  | bvar n =>
      intro β a ha
      refine ⟨fun k ↦ if k = n then [a] else [], fun k x hx ↦ ?_, by simp [evalE, FinEnv]⟩
      by_cases hkn : k = n
      · subst hkn; simp only [↓reduceIte, List.mem_singleton] at hx; subst hx; exact ha
      · simp [hkn] at hx
  | fvar _ | metaVar _ | univ _ | pi _ _ | sig _ _ | idTy _ _ _ =>
      intro β a ha
      exact ⟨fun _ ↦ [], fun _ _ h ↦ absurd h (List.not_mem_nil), ha⟩
  | lam _ _ _ ihb =>
      intro β a ha
      exact lamE_compact (fun h ↦ evalE_mono h) ihb ha
  | app _ _ ihf iha =>
      intro β a ha
      exact appE_compact (fun h ↦ evalE_mono h) (fun h ↦ evalE_mono h) ihf iha ha
  | pair a b iha ihb =>
      intro β u hu
      have hbodyM : ∀ {β₁ β₂ : ℕ → Set EngelerAtom}, (∀ k, β₁ k ⊆ β₂ k) →
          appE (appE (β₁ 0) (evalE ρ (fun k ↦ β₁ (k + 1)) a)) (evalE ρ (fun k ↦ β₁ (k + 1)) b) ⊆
          appE (appE (β₂ 0) (evalE ρ (fun k ↦ β₂ (k + 1)) a)) (evalE ρ (fun k ↦ β₂ (k + 1)) b) :=
        fun h ↦ appE_mono (appE_mono (h 0) (evalE_mono fun k ↦ h (k + 1)))
          (evalE_mono fun k ↦ h (k + 1))
      have hbodyC : ∀ {β : ℕ → Set EngelerAtom} {u : EngelerAtom},
          u ∈ appE (appE (β 0) (evalE ρ (fun k ↦ β (k + 1)) a))
            (evalE ρ (fun k ↦ β (k + 1)) b) →
          ∃ γ : ℕ → List EngelerAtom, (∀ k x, x ∈ γ k → x ∈ β k) ∧
            u ∈ appE (appE (FinEnv γ 0) (evalE ρ (fun k ↦ FinEnv γ (k + 1)) a))
              (evalE ρ (fun k ↦ FinEnv γ (k + 1)) b) := by
        intro β u hu
        refine appE_compact
          (F := fun β ↦ appE (β 0) (evalE ρ (fun k ↦ β (k + 1)) a))
          (G := fun β ↦ evalE ρ (fun k ↦ β (k + 1)) b)
          (fun h ↦ appE_mono (h 0) (evalE_mono fun k ↦ h (k + 1)))
          (fun h ↦ evalE_mono fun k ↦ h (k + 1))
          (fun {β' x} hx ↦ appE_compact (F := fun β ↦ β 0)
            (G := fun β ↦ evalE ρ (fun k ↦ β (k + 1)) a)
            (fun h ↦ h 0) (fun h ↦ evalE_mono fun k ↦ h (k + 1))
            (fun {β'' y} hy ↦ ⟨fun k ↦ if k = 0 then [y] else [], fun k z hz ↦ by
                by_cases hk : k = 0
                · subst hk; simp only [↓reduceIte, List.mem_singleton] at hz; subst hz; exact hy
                · simp [hk] at hz, by simp [FinEnv]⟩)
            (fun {β'' y} hy ↦ by
              obtain ⟨γ, hsub, hyγ⟩ := iha hy
              exact ⟨fun k ↦ match k with | 0 => [] | k + 1 => γ k, fun k z hz ↦ by
                cases k with
                | zero => exact absurd hz (List.not_mem_nil)
                | succ k => exact hsub k z hz, hyγ⟩) hx)
          (fun {β' x} hx ↦ by
            obtain ⟨γ, hsub, hxγ⟩ := ihb hx
            exact ⟨fun k ↦ match k with | 0 => [] | k + 1 => γ k, fun k z hz ↦ by
              cases k with
              | zero => exact absurd hz (List.not_mem_nil)
              | succ k => exact hsub k z hz, hxγ⟩) hu
      exact lamE_compact (F := fun β ↦ appE (appE (β 0) (evalE ρ (fun k ↦ β (k + 1)) a))
        (evalE ρ (fun k ↦ β (k + 1)) b)) hbodyM hbodyC hu
  | sigInd _ _ _ f p _ _ _ ihf ihp =>
      intro β u hu
      exact appE_compact
        (F := fun β ↦ evalE ρ β p)
        (G := fun β ↦ lamE fun x ↦ lamE fun y ↦ evalE ρ (consEnv y (consEnv x β)) f)
        (fun h ↦ evalE_mono h)
        (fun h ↦ lamE_mono fun x ↦ lamE_mono fun y ↦
          evalE_mono (consEnv_mono Set.Subset.rfl (consEnv_mono Set.Subset.rfl h)))
        ihp
        (fun {β' x} hx ↦ lamE_compact
          (F := fun β ↦ lamE fun y ↦ evalE ρ (consEnv y β) f)
          (fun h ↦ lamE_mono fun y ↦ evalE_mono (consEnv_mono Set.Subset.rfl h))
          (fun {β'' y} hy ↦ lamE_compact (fun h ↦ evalE_mono h) ihf hy) hx) hu
  | refl _ x _ ihx =>
      intro β u hu
      have hbodyM : ∀ {β₁ β₂ : ℕ → Set EngelerAtom}, (∀ k, β₁ k ⊆ β₂ k) →
          appE (β₁ 0) (evalE ρ (fun k ↦ β₁ (k + 1)) x) ⊆
          appE (β₂ 0) (evalE ρ (fun k ↦ β₂ (k + 1)) x) :=
        fun h ↦ appE_mono (h 0) (evalE_mono fun k ↦ h (k + 1))
      have hbodyC : ∀ {β : ℕ → Set EngelerAtom} {u : EngelerAtom},
          u ∈ appE (β 0) (evalE ρ (fun k ↦ β (k + 1)) x) →
          ∃ γ : ℕ → List EngelerAtom, (∀ k z, z ∈ γ k → z ∈ β k) ∧
            u ∈ appE (FinEnv γ 0) (evalE ρ (fun k ↦ FinEnv γ (k + 1)) x) :=
        fun {β' u} hu ↦ appE_compact (F := fun β ↦ β 0)
          (G := fun β ↦ evalE ρ (fun k ↦ β (k + 1)) x)
          (fun h ↦ h 0) (fun h ↦ evalE_mono fun k ↦ h (k + 1))
          (fun {β'' y} hy ↦ ⟨fun k ↦ if k = 0 then [y] else [], fun k z hz ↦ by
              by_cases hk : k = 0
              · subst hk; simp only [↓reduceIte, List.mem_singleton] at hz; subst hz; exact hy
              · simp [hk] at hz, by simp [FinEnv]⟩)
          (fun {β'' y} hy ↦ by
            obtain ⟨γ, hsub, hyγ⟩ := ihx hy
            exact ⟨fun k ↦ match k with | 0 => [] | k + 1 => γ k, fun k z hz ↦ by
              cases k with
              | zero => exact absurd hz (List.not_mem_nil)
              | succ k => exact hsub k z hz, hyγ⟩) hu
      exact lamE_compact (F := fun β ↦ appE (β 0) (evalE ρ (fun k ↦ β (k + 1)) x))
        hbodyM hbodyC hu
  | idInd _ _ d _ _ p _ _ ihd _ _ ihp =>
      intro β u hu
      exact appE_compact
        (F := fun β ↦ evalE ρ β p)
        (G := fun β ↦ lamE fun x ↦ evalE ρ (consEnv x β) d)
        (fun h ↦ evalE_mono h)
        (fun h ↦ lamE_mono fun x ↦ evalE_mono (consEnv_mono Set.Subset.rfl h))
        ihp
        (fun {β' x} hx ↦ lamE_compact (fun h ↦ evalE_mono h) ihd hx) hu

private theorem appE_lamE_of_compact {F : Set EngelerAtom → Set EngelerAtom}
    (hmono : ∀ x y, x ⊆ y → F x ⊆ F y)
    (hcomp : ∀ x a, a ∈ F x → ∃ L : List EngelerAtom, (∀ u ∈ L, u ∈ x) ∧ a ∈ F { u | u ∈ L })
    (x : Set EngelerAtom) : appE (lamE F) x = F x := by
  ext a
  constructor
  · rintro ⟨L, ⟨L', b, hEq, hb⟩, hsub⟩
    injection hEq with hL hbEq
    subst hL; subst hbEq
    exact hmono _ _ (fun u hu ↦ hsub u hu) hb
  · intro ha
    obtain ⟨L, hsub, haL⟩ := hcomp x a ha
    exact ⟨L, ⟨L, a, rfl, haL⟩, hsub⟩

private theorem appE_lamE_evalE (ρ β : ℕ → Set EngelerAtom) (t : Term) (x : Set EngelerAtom) :
    appE (lamE fun v ↦ evalE ρ (consEnv v β) t) x = evalE ρ (consEnv x β) t := by
  refine appE_lamE_of_compact
    (fun _ _ h ↦ evalE_mono (consEnv_mono h fun _ ↦ Set.Subset.rfl)) ?_ x
  intro y a ha
  obtain ⟨γ, hsub, haγ⟩ := evalE_compact ha
  refine ⟨γ 0, fun u hu ↦ hsub 0 u hu, evalE_mono ?_ haγ⟩
  intro k
  cases k with
  | zero => exact Set.Subset.rfl
  | succ k => exact fun u hu ↦ hsub (k + 1) u hu

private theorem appE_lamE_lamE_evalE (ρ β : ℕ → Set EngelerAtom) (t : Term)
    (x : Set EngelerAtom) :
    appE (lamE fun u ↦ lamE fun v ↦ evalE ρ (consEnv v (consEnv u β)) t) x =
      lamE fun v ↦ evalE ρ (consEnv v (consEnv x β)) t := by
  refine appE_lamE_of_compact
    (fun _ _ h ↦ lamE_mono fun v ↦ evalE_mono (consEnv_mono (Set.Subset.rfl : v ⊆ v)
      (consEnv_mono h fun _ ↦ Set.Subset.rfl))) ?_ x
  intro y a ha
  rcases ha with ⟨L, b, rfl, hb⟩
  obtain ⟨γ, hsub, hbγ⟩ := evalE_compact hb
  refine ⟨γ 1, fun u hu ↦ hsub 1 u hu, L, b, rfl, evalE_mono ?_ hbγ⟩
  intro k
  cases k with
  | zero => exact fun u hu ↦ hsub 0 u hu
  | succ k =>
      cases k with
      | zero => exact Set.Subset.rfl
      | succ k => exact fun u hu ↦ hsub (k + 2) u hu

private theorem appE_lamE_apply2 (a b f : Set EngelerAtom) :
    appE (lamE fun g ↦ appE (appE g a) b) f = appE (appE f a) b := by
  refine appE_lamE_of_compact
    (fun _ _ h ↦ appE_mono (appE_mono h Set.Subset.rfl) Set.Subset.rfl) ?_ f
  intro g x hx
  rcases hx with ⟨L₂, ⟨L₁, hmem, hL₁⟩, hL₂⟩
  exact ⟨[.arrow L₁ (.arrow L₂ x)],
    fun u hu ↦ by rw [List.mem_singleton.mp hu]; exact hmem,
    L₂, ⟨L₁, List.mem_singleton_self _, hL₁⟩, hL₂⟩

private theorem appE_lamE_apply1 (a d : Set EngelerAtom) :
    appE (lamE fun g ↦ appE g a) d = appE d a := by
  refine appE_lamE_of_compact (fun _ _ h ↦ appE_mono h Set.Subset.rfl) ?_ d
  intro g x hx
  rcases hx with ⟨L, hmem, hL⟩
  exact ⟨[.arrow L x], fun u hu ↦ by rw [List.mem_singleton.mp hu]; exact hmem,
    L, List.mem_singleton_self _, hL⟩

private theorem evalE_eq_of_lcAt {k : ℕ} {t : Term} (ht : t.lcAt k) {ρ β₁ β₂ : ℕ → Set EngelerAtom}
    (hβ : ∀ j < k, β₁ j = β₂ j) : evalE ρ β₁ t = evalE ρ β₂ t := by
  induction t generalizing k β₁ β₂ with
  | bvar n => exact hβ n ht
  | fvar _ | metaVar _ | univ _ | pi _ _ | sig _ _ | idTy _ _ _ => rfl
  | lam _ _ _ ihb =>
      simp only [evalE]
      congr 1; funext v
      exact ihb ht.2 fun j hj ↦ by cases j with | zero => rfl | succ j => exact hβ j (by omega)
  | app _ _ ihf iha => simp only [evalE, ihf ht.1 hβ, iha ht.2 hβ]
  | pair _ _ iha ihb => simp only [evalE, iha ht.1 hβ, ihb ht.2 hβ]
  | sigInd _ _ _ _ _ _ _ _ ihf ihp =>
      simp only [evalE, ihp ht.2.2.2.2 hβ]
      congr 2; funext x; congr 1; funext y
      exact ihf ht.2.2.2.1 fun j hj ↦ by
        cases j with
        | zero => rfl
        | succ j => cases j with | zero => rfl | succ j => exact hβ j (by omega)
  | refl _ _ _ ihx => simp only [evalE, ihx ht.2 hβ]
  | idInd _ _ _ _ _ _ _ _ ihd _ _ ihp =>
      simp only [evalE, ihp ht.2.2.2.2.2 hβ]
      congr 2; funext x
      exact ihd ht.2.2.1 fun j hj ↦ by cases j with | zero => rfl | succ j => exact hβ j (by omega)

private theorem evalE_lc {t : Term} (ht : t.LocallyClosed) (ρ β₁ β₂ : ℕ → Set EngelerAtom) :
    evalE ρ β₁ t = evalE ρ β₂ t :=
  evalE_eq_of_lcAt ht fun _ h ↦ absurd h (Nat.not_lt_zero _)

private theorem evalE_openBVar {k : ℕ} {u t : Term} (hu : u.LocallyClosed) (ht : t.lcAt (k + 1))
    (ρ β : ℕ → Set EngelerAtom) :
    evalE ρ β (Term.openBVar k u t) =
      evalE ρ (Function.update β k (evalE ρ β u)) t := by
  induction t generalizing k β with
  | bvar n =>
      by_cases hnk : n = k
      · subst hnk; simp [evalE]
      · simp [hnk, evalE]
  | fvar _ | metaVar _ | univ _ | pi _ _ | sig _ _ | idTy _ _ _ => rfl
  | lam _ b _ ihb =>
      change lamE _ = lamE _
      congr 1; funext v
      rw [ihb ht.2 (consEnv v β), evalE_lc hu ρ (consEnv v β) β]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv, Function.update_of_ne]
      | succ j =>
          by_cases hjk : j = k
          · subst hjk; simp [consEnv]
          · simp [consEnv, Function.update_of_ne hjk,
              Function.update_of_ne (by omega : j + 1 ≠ k + 1)]
  | app _ _ ihf iha => simp [evalE, ihf ht.1 β, iha ht.2 β]
  | pair _ _ iha ihb => simp [evalE, iha ht.1 β, ihb ht.2 β]
  | sigInd _ _ _ f p _ _ _ ihf ihp =>
      change appE (evalE ρ β (Term.openBVar k u p)) (lamE _) =
        appE (evalE ρ (Function.update β k (evalE ρ β u)) p) (lamE _)
      rw [ihp ht.2.2.2.2 β]
      congr 2; funext x; congr 1; funext y
      rw [ihf ht.2.2.2.1 (consEnv y (consEnv x β)), evalE_lc hu ρ (consEnv y (consEnv x β)) β]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv, Function.update_of_ne]
      | succ j =>
          cases j with
          | zero => simp [consEnv, Function.update_of_ne]
          | succ j =>
              by_cases hjk : j = k
              · subst hjk; simp [consEnv]
              · simp [consEnv, Function.update_of_ne hjk,
                  Function.update_of_ne (by omega : j + 2 ≠ k + 2)]
  | refl _ _ _ ihx => simp [evalE, ihx ht.2 β]
  | idInd _ _ d _ _ p _ _ ihd _ _ ihp =>
      change appE (evalE ρ β (Term.openBVar k u p)) (lamE _) =
        appE (evalE ρ (Function.update β k (evalE ρ β u)) p) (lamE _)
      rw [ihp ht.2.2.2.2.2 β]
      congr 2; funext x
      rw [ihd ht.2.2.1 (consEnv x β), evalE_lc hu ρ (consEnv x β) β]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv, Function.update_of_ne]
      | succ j =>
          by_cases hjk : j = k
          · subst hjk; simp [consEnv]
          · simp [consEnv, Function.update_of_ne hjk,
              Function.update_of_ne (by omega : j + 1 ≠ k + 1)]

private theorem evalE_open0 {u t : Term} (hu : u.LocallyClosed) (ht : t.lcAt 1)
    (ρ β : ℕ → Set EngelerAtom) :
    evalE ρ β (Term.open0 u t) = evalE ρ (consEnv (evalE ρ β u) β) t := by
  rw [evalE_openBVar hu ht ρ β]
  exact evalE_eq_of_lcAt ht fun j hj ↦ by
    have hj0 : j = 0 := by omega
    subst hj0; simp [consEnv]

private theorem evalE_open2 {u v t : Term} (hu : u.LocallyClosed) (hv : v.LocallyClosed)
    (ht : t.lcAt 2) (ρ β : ℕ → Set EngelerAtom) :
    evalE ρ β (Term.open2 u v t) = evalE ρ (consEnv (evalE ρ β v) (consEnv (evalE ρ β u) β)) t := by
  have ht1 : (Term.openBVar 1 u t).lcAt 1 := Term.lcAt_openBVar hu ht
  rw [evalE_openBVar hv ht1 ρ β, evalE_openBVar hu ht ρ _]
  rw [evalE_lc hu ρ (Function.update β 0 (evalE ρ β v)) β]
  exact evalE_eq_of_lcAt ht fun j hj ↦ by
    cases j with
    | zero => simp [consEnv, Function.update_of_ne]
    | succ j =>
        have hj0 : j = 0 := by omega
        subst hj0; simp [consEnv]

private theorem evalE_update_fresh {ρ β : ℕ → Set EngelerAtom} {x : ℕ} {v : Set EngelerAtom}
    {t : Term} (hx : x ∉ t.freeVars) :
    evalE (Function.update ρ x v) β t = evalE ρ β t := by
  induction t generalizing β with
  | bvar _ | metaVar _ | univ _ | pi _ _ | sig _ _ | idTy _ _ _ => rfl
  | fvar y =>
      have hne : y ≠ x := fun h ↦ hx (by simp [h])
      simp [evalE, Function.update_of_ne hne]
  | lam _ _ _ ihb =>
      rcases Finset.notMem_union.mp hx with ⟨_, h2⟩
      simp only [evalE]; congr 1; funext w; exact ihb h2
  | app _ _ ihf iha =>
      rcases Finset.notMem_union.mp hx with ⟨h1, h2⟩
      simp only [evalE, ihf h1, iha h2]
  | pair _ _ iha ihb =>
      rcases Finset.notMem_union.mp hx with ⟨h1, h2⟩
      simp only [evalE, iha h1, ihb h2]
  | sigInd _ _ _ _ _ _ _ _ ihf ihp =>
      rcases Finset.notMem_union.mp hx with ⟨h1, h5⟩
      rcases Finset.notMem_union.mp h1 with ⟨_, h4⟩
      simp only [evalE, ihp h5]
      congr 2; funext u; congr 1; funext w; exact ihf h4
  | refl _ _ _ ihx =>
      rcases Finset.notMem_union.mp hx with ⟨_, h2⟩
      simp only [evalE, ihx h2]
  | idInd _ _ _ _ _ _ _ _ ihd _ _ ihp =>
      rcases Finset.notMem_union.mp hx with ⟨h1, h6⟩
      rcases Finset.notMem_union.mp h1 with ⟨h1, _⟩
      rcases Finset.notMem_union.mp h1 with ⟨h1, _⟩
      rcases Finset.notMem_union.mp h1 with ⟨_, h3⟩
      simp only [evalE, ihp h6]
      congr 2; funext u; exact ihd h3

private theorem evalE_conv {ρ : ℕ → Set EngelerAtom} {a b : Term} (h : Conv a b)
    (β : ℕ → Set EngelerAtom) : evalE ρ β a = evalE ρ β b := by
  induction h generalizing β with
  | refl _ => rfl
  | symm _ ih => exact (ih β).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ β).trans (ih₂ β)
  | congPi _ _ _ _ => rfl
  | congLam _ _ _ ihb => simp only [evalE]; congr 1; funext v; exact ihb (consEnv v β)
  | congApp _ _ ihf iha => simp only [evalE, ihf β, iha β]
  | congSig _ _ _ _ => rfl
  | congPair _ _ iha ihb => simp only [evalE, iha β, ihb β]
  | congSigInd _ _ _ _ _ _ _ _ ihf ihp =>
      simp only [evalE, ihp β]
      congr 2; funext x; congr 1; funext y; exact ihf (consEnv y (consEnv x β))
  | congIdTy _ _ _ _ _ _ => rfl
  | congRefl _ _ _ iha => simp only [evalE, iha β]
  | congIdInd _ _ _ _ _ _ _ _ ihd _ _ ihp =>
      simp only [evalE, ihp β]
      congr 2; funext x; exact ihd (consEnv x β)
  | betaPi A b a hb ha =>
      simp only [evalE]
      rw [appE_lamE_evalE, evalE_open0 ha hb]
  | betaSig A B C f a b hf ha hb =>
      simp only [evalE]
      rw [appE_lamE_apply2, appE_lamE_lamE_evalE, appE_lamE_evalE, evalE_open2 ha hb hf]
  | betaId A C d x hd hx =>
      simp only [evalE]
      rw [appE_lamE_apply1, appE_lamE_evalE, evalE_open0 hx hd]

private theorem evalE_openBVar_fvar (ρ : ℕ → Set EngelerAtom) (x : ℕ) (v : Set EngelerAtom) :
    ∀ (t : Term) (k : ℕ) (β : ℕ → Set EngelerAtom), x ∉ t.freeVars →
      evalE (Function.update ρ x v) β (Term.openBVar k (.fvar x) t) =
        evalE ρ (Function.update β k v) t := by
  intro t
  induction t with
  | bvar n =>
      intro k β _
      by_cases hnk : n = k
      · subst hnk; simp [evalE]
      · simp [hnk, evalE]
  | fvar y =>
      intro k β hxt
      have hne : y ≠ x := fun h ↦ hxt (by simp [h])
      simp [evalE, Function.update_of_ne hne]
  | metaVar _ | univ _ | pi _ _ | sig _ _ | idTy _ _ _ => intro _ _ _; rfl
  | lam _ _ _ ihb =>
      intro k β hxt
      rcases Finset.notMem_union.mp hxt with ⟨_, h2⟩
      change lamE _ = lamE _; congr 1; funext w
      rw [ihb (k + 1) (consEnv w β) h2]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv, Function.update_of_ne]
      | succ j =>
          by_cases hjk : j = k
          · subst hjk; simp [consEnv]
          · simp [consEnv, Function.update_of_ne hjk,
              Function.update_of_ne (by omega : j + 1 ≠ k + 1)]
  | app _ _ ihf iha =>
      intro k β hxt
      rcases Finset.notMem_union.mp hxt with ⟨h1, h2⟩
      simp [evalE, ihf k β h1, iha k β h2]
  | pair _ _ iha ihb =>
      intro k β hxt
      rcases Finset.notMem_union.mp hxt with ⟨h1, h2⟩
      simp [evalE, iha k β h1, ihb k β h2]
  | sigInd _ _ _ _ p _ _ _ ihf ihp =>
      intro k β hxt
      rcases Finset.notMem_union.mp hxt with ⟨h1, h5⟩
      rcases Finset.notMem_union.mp h1 with ⟨_, h4⟩
      change appE (evalE (Function.update ρ x v) β (Term.openBVar k (.fvar x) p)) (lamE _) =
        appE (evalE ρ (Function.update β k v) p) (lamE _)
      rw [ihp k β h5]
      congr 2; funext u; congr 1; funext w
      rw [ihf (k + 2) (consEnv w (consEnv u β)) h4]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv, Function.update_of_ne]
      | succ j =>
          cases j with
          | zero => simp [consEnv, Function.update_of_ne]
          | succ j =>
              by_cases hjk : j = k
              · subst hjk; simp [consEnv]
              · simp [consEnv, Function.update_of_ne hjk,
                  Function.update_of_ne (by omega : j + 2 ≠ k + 2)]
  | refl _ _ _ ihx =>
      intro k β hxt
      rcases Finset.notMem_union.mp hxt with ⟨_, h2⟩
      simp [evalE, ihx k β h2]
  | idInd _ _ _ _ _ p _ _ ihd _ _ ihp =>
      intro k β hxt
      rcases Finset.notMem_union.mp hxt with ⟨h1, h6⟩
      rcases Finset.notMem_union.mp h1 with ⟨h1, _⟩
      rcases Finset.notMem_union.mp h1 with ⟨h1, _⟩
      rcases Finset.notMem_union.mp h1 with ⟨_, h3⟩
      change appE (evalE (Function.update ρ x v) β (Term.openBVar k (.fvar x) p)) (lamE _) =
        appE (evalE ρ (Function.update β k v) p) (lamE _)
      rw [ihp k β h6]
      congr 2; funext u
      rw [ihd (k + 1) (consEnv u β) h3]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv, Function.update_of_ne]
      | succ j =>
          by_cases hjk : j = k
          · subst hjk; simp [consEnv]
          · simp [consEnv, Function.update_of_ne hjk,
              Function.update_of_ne (by omega : j + 1 ≠ k + 1)]

private theorem evalE_openBVar_fvar2 (ρ : ℕ → Set EngelerAtom) (x y : ℕ) (hxy : y ≠ x)
    (v w : Set EngelerAtom) :
    ∀ (t : Term) (k : ℕ) (β : ℕ → Set EngelerAtom), x ∉ t.freeVars → y ∉ t.freeVars →
      evalE (Function.update (Function.update ρ x v) y w) β
        (Term.openBVar k (.fvar y) (Term.openBVar (k + 1) (.fvar x) t)) =
        evalE ρ (Function.update (Function.update β (k + 1) v) k w) t := by
  intro t
  induction t with
  | bvar n =>
      intro k β _ _
      by_cases hnk1 : n = k + 1
      · subst hnk1
        simp [evalE, Function.update_of_ne hxy.symm]
      · by_cases hnk : n = k
        · subst hnk; simp [evalE]
        · simp [hnk1, hnk, evalE]
  | fvar z =>
      intro k β hxt hyt
      have hzx : z ≠ x := fun h ↦ hxt (by simp [h])
      have hzy : z ≠ y := fun h ↦ hyt (by simp [h])
      simp [evalE, Function.update_of_ne hzy, Function.update_of_ne hzx]
  | metaVar _ | univ _ | pi _ _ | sig _ _ | idTy _ _ _ => intro _ _ _ _; rfl
  | lam _ _ _ ihb =>
      intro k β hxt hyt
      rcases Finset.notMem_union.mp hxt with ⟨_, hx2⟩
      rcases Finset.notMem_union.mp hyt with ⟨_, hy2⟩
      change lamE _ = lamE _; congr 1; funext u
      rw [ihb (k + 1) (consEnv u β) hx2 hy2]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv, Function.update_of_ne]
      | succ j =>
          by_cases hjk : j = k
          · subst hjk; simp [consEnv]
          · by_cases hjk1 : j = k + 1
            · subst hjk1; simp [consEnv]
            · simp [consEnv, Function.update_of_ne hjk, Function.update_of_ne hjk1,
                Function.update_of_ne (by omega : j + 1 ≠ k + 1),
                Function.update_of_ne (by omega : j + 1 ≠ k + 2)]
  | app _ _ ihf iha =>
      intro k β hxt hyt
      rcases Finset.notMem_union.mp hxt with ⟨hx1, hx2⟩
      rcases Finset.notMem_union.mp hyt with ⟨hy1, hy2⟩
      simp [evalE, ihf k β hx1 hy1, iha k β hx2 hy2]
  | pair _ _ iha ihb =>
      intro k β hxt hyt
      rcases Finset.notMem_union.mp hxt with ⟨hx1, hx2⟩
      rcases Finset.notMem_union.mp hyt with ⟨hy1, hy2⟩
      simp [evalE, iha k β hx1 hy1, ihb k β hx2 hy2]
  | sigInd _ _ _ _ q _ _ _ ihg ihq =>
      intro k β hxt hyt
      rcases Finset.notMem_union.mp hxt with ⟨hx1, hx5⟩
      rcases Finset.notMem_union.mp hx1 with ⟨_, hx4⟩
      rcases Finset.notMem_union.mp hyt with ⟨hy1, hy5⟩
      rcases Finset.notMem_union.mp hy1 with ⟨_, hy4⟩
      change appE (evalE (Function.update (Function.update ρ x v) y w) β
          (Term.openBVar k (.fvar y) (Term.openBVar (k + 1) (.fvar x) q))) (lamE _) =
        appE (evalE ρ (Function.update (Function.update β (k + 1) v) k w) q) (lamE _)
      rw [ihq k β hx5 hy5]
      congr 2; funext u; congr 1; funext u'
      rw [ihg (k + 2) (consEnv u' (consEnv u β)) hx4 hy4]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv, Function.update_of_ne]
      | succ j =>
          cases j with
          | zero => simp [consEnv, Function.update_of_ne]
          | succ j =>
              by_cases hjk : j = k
              · subst hjk; simp [consEnv]
              · by_cases hjk1 : j = k + 1
                · subst hjk1; simp [consEnv]
                · simp [consEnv, Function.update_of_ne hjk, Function.update_of_ne hjk1,
                    Function.update_of_ne (by omega : j + 2 ≠ k + 2),
                    Function.update_of_ne (by omega : j + 2 ≠ k + 3)]
  | refl _ _ _ ihx =>
      intro k β hxt hyt
      rcases Finset.notMem_union.mp hxt with ⟨_, hx2⟩
      rcases Finset.notMem_union.mp hyt with ⟨_, hy2⟩
      simp [evalE, ihx k β hx2 hy2]
  | idInd _ _ _ _ _ q _ _ ihd _ _ ihq =>
      intro k β hxt hyt
      rcases Finset.notMem_union.mp hxt with ⟨hx1, hx6⟩
      rcases Finset.notMem_union.mp hx1 with ⟨hx1, _⟩
      rcases Finset.notMem_union.mp hx1 with ⟨hx1, _⟩
      rcases Finset.notMem_union.mp hx1 with ⟨_, hx3⟩
      rcases Finset.notMem_union.mp hyt with ⟨hy1, hy6⟩
      rcases Finset.notMem_union.mp hy1 with ⟨hy1, _⟩
      rcases Finset.notMem_union.mp hy1 with ⟨hy1, _⟩
      rcases Finset.notMem_union.mp hy1 with ⟨_, hy3⟩
      change appE (evalE (Function.update (Function.update ρ x v) y w) β
          (Term.openBVar k (.fvar y) (Term.openBVar (k + 1) (.fvar x) q))) (lamE _) =
        appE (evalE ρ (Function.update (Function.update β (k + 1) v) k w) q) (lamE _)
      rw [ihq k β hx6 hy6]
      congr 2; funext u
      rw [ihd (k + 1) (consEnv u β) hx3 hy3]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv, Function.update_of_ne]
      | succ j =>
          by_cases hjk : j = k
          · subst hjk; simp [consEnv]
          · by_cases hjk1 : j = k + 1
            · subst hjk1; simp [consEnv]
            · simp [consEnv, Function.update_of_ne hjk, Function.update_of_ne hjk1,
                Function.update_of_ne (by omega : j + 1 ≠ k + 1),
                Function.update_of_ne (by omega : j + 1 ≠ k + 2)]

/-- Hereditary metavariable-free predicate on `EngelerAtom`: odd base atoms (universes) are clean,
even base atoms (schematic metavariables) are unclean, and arrow atoms preserve cleanliness. -/
@[expose] public def AtomClean : EngelerAtom → Prop
  | .base k => k % 2 = 1
  | .arrow L b => (∀ a ∈ L, AtomClean a) → AtomClean b

/-- A graph-model element is clean if all its atoms are clean. -/
@[expose] public def SetClean (S : Set EngelerAtom) : Prop :=
  ∀ a ∈ S, AtomClean a

private theorem appE_clean {f x : Set EngelerAtom} (hf : SetClean f) (hx : SetClean x) :
    SetClean (appE f x) := by
  rintro b ⟨L, hL, hsub⟩
  have hcl := hf (.arrow L b) hL
  rw [AtomClean] at hcl
  exact hcl fun a ha ↦ hx a (hsub a ha)

private theorem lamE_clean {F : Set EngelerAtom → Set EngelerAtom}
    (hF : ∀ v, SetClean v → SetClean (F v)) : SetClean (lamE F) := by
  rintro a ⟨L, b, rfl, hb⟩
  rw [AtomClean]
  intro hL
  exact hF { u | u ∈ L } hL b hb

/-- Engeler's graph model instantiated as an Isabelle/Pure meta-model `PureModel`. -/
@[expose] public def engelerModel : PureModel where
  Obj := Set EngelerAtom
  typingRel := { p | SetClean p.1 }
  eval ρ t := evalE ρ (fun _ ↦ ∅) t

/-- `engelerModel` satisfies every inference rule of `IsabelleHoTTSystem` (`ValidMLTTModel`). -/
theorem validMLTTModel_engelerModel : ValidMLTTModel engelerModel where
  eval_fvar _ _ := rfl
  eval_update_fresh _ _ _ _ hx := evalE_update_fresh hx
  conv_sound _ _ _ h := evalE_conv h (fun _ ↦ ∅)
  univ_sound _ i := by
    rintro a ha
    simp only [engelerModel, evalE, Set.mem_singleton_iff] at ha
    subst ha; simp [AtomClean]
  cumul_sound _ _ _ _ _ hA := hA
  piForm_sound _ _ _ _ _ _ _ _ ha := False.elim ha
  piIntro_sound ρ A b B i L _ hb := by
    change SetClean (lamE fun v ↦ evalE ρ (consEnv v (fun _ ↦ ∅)) b)
    refine lamE_clean fun v hv ↦ ?_
    obtain ⟨x, hx⟩ := exists_fresh_var (L ∪ b.freeVars)
    simp only [Finset.mem_union, not_or] at hx
    have hstep : SetClean (evalE (Function.update ρ x v) (fun _ ↦ ∅) (Term.open0 (.fvar x) b)) :=
      hb x hx.1 v hv
    have heval : evalE (Function.update ρ x v) (fun _ ↦ ∅) (Term.open0 (.fvar x) b) =
        evalE ρ (consEnv v (fun _ ↦ ∅)) b := by
      rw [evalE_openBVar_fvar ρ x v b 0 (fun _ ↦ ∅) hx.2]
      congr 1; funext j; cases j <;> simp [consEnv]
    rw [← heval]
    exact hstep
  piElim_sound _ _ _ _ _ hf ha := appE_clean hf ha
  sigForm_sound _ _ _ _ _ _ _ _ ha := False.elim ha
  sigIntro_sound _ _ _ _ _ _ _ _ _ ha hb :=
    lamE_clean fun _ hf ↦ appE_clean (appE_clean hf ha) hb
  sigElim_sound ρ A B C f p i j L _ _ _ hf hp := by
    change SetClean (appE (evalE ρ (fun _ ↦ ∅) p)
      (lamE fun v ↦ lamE fun w ↦ evalE ρ (consEnv w (consEnv v (fun _ ↦ ∅))) f))
    refine appE_clean hp (lamE_clean fun v hv ↦ lamE_clean fun w hw ↦ ?_)
    obtain ⟨x, hx⟩ := exists_fresh_var (L ∪ f.freeVars)
    obtain ⟨y, hy⟩ := exists_fresh_var (insert x (L ∪ f.freeVars))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hx hy
    have hstep : SetClean (evalE (Function.update (Function.update ρ x v) y w) (fun _ ↦ ∅)
        (Term.open2 (.fvar x) (.fvar y) f)) :=
      hf x hx.1 y (by
        intro hm; rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hy.1 rfl
        · exact hy.2.1 hm) v hv w hw
    have heval : evalE (Function.update (Function.update ρ x v) y w) (fun _ ↦ ∅)
        (Term.open2 (.fvar x) (.fvar y) f) = evalE ρ (consEnv w (consEnv v (fun _ ↦ ∅))) f := by
      rw [evalE_openBVar_fvar2 ρ x y hy.1 v w f 0 (fun _ ↦ ∅) hx.2 hy.2.2]
      congr 1; funext j
      cases j with
      | zero => simp [consEnv]
      | succ j => cases j <;> simp [consEnv]
    rw [← heval]
    exact hstep
  idForm_sound _ _ _ _ _ _ _ _ _ ha := False.elim ha
  idIntro_sound _ _ _ _ _ hx := lamE_clean fun _ hd ↦ appE_clean hd hx
  idElim_sound ρ A C d a b p i j L _ _ hd _ _ hp := by
    change SetClean (appE (evalE ρ (fun _ ↦ ∅) p)
      (lamE fun v ↦ evalE ρ (consEnv v (fun _ ↦ ∅)) d))
    refine appE_clean hp (lamE_clean fun v hv ↦ ?_)
    obtain ⟨x, hx⟩ := exists_fresh_var (L ∪ d.freeVars)
    simp only [Finset.mem_union, not_or] at hx
    have hstep : SetClean (evalE (Function.update ρ x v) (fun _ ↦ ∅) (Term.open0 (.fvar x) d)) :=
      hd x hx.1 v hv
    have heval : evalE (Function.update ρ x v) (fun _ ↦ ∅) (Term.open0 (.fvar x) d) =
        evalE ρ (consEnv v (fun _ ↦ ∅)) d := by
      rw [evalE_openBVar_fvar ρ x v d 0 (fun _ ↦ ∅) hx.2]
      congr 1; funext j; cases j <;> simp [consEnv]
    rw [← heval]
    exact hstep

/-- **Non-degeneracy of judgmental equality `Conv`**: distinct universe levels `U 0` and `U 1`
are not judgmentally convertible (proved via `engelerModel`). -/
theorem not_conv_univ_zero_succ : ¬ Conv (.univ .zero) (.univ (.succ .zero)) := by
  intro h
  have heq : ({ EngelerAtom.base 1 } : Set EngelerAtom) = { EngelerAtom.base 3 } := by
    simpa [evalE] using evalE_conv (ρ := fun _ ↦ ∅) h (fun _ ↦ ∅)
  have hmem : EngelerAtom.base 1 ∈ ({ EngelerAtom.base 3 } : Set EngelerAtom) := heq ▸ rfl
  simp at hmem

/-- **Semantic consistency corollary of `Derives.sound_in_pureModel`**: no closed derivation in
`IsabelleHoTTSystem` can type an uninstantiated schematic metavariable `metaVar m`. -/
theorem not_derives_empty_metaVar (m : ℕ) (T : Term) : ¬ Derives [] (.metaVar m) T := by
  intro h
  have hclean : SetClean ({ EngelerAtom.base (2 * m) } : Set EngelerAtom) :=
    Derives.sound_in_pureModel validMLTTModel_engelerModel h (fun _ ↦ (∅ : Set EngelerAtom))
      (fun _ hp ↦ absurd hp (List.not_mem_nil))
  have hodd : AtomClean (.base (2 * m)) := hclean (.base (2 * m)) rfl
  rw [AtomClean] at hodd
  omega

/-! ### 5. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness instantiating `PureModel.encodeRule_holds_iff` and
`PureModel.encodeHyp_holds_iff` on `engelerModel` for a genuine 2-premise inference rule
(`Syntax.lean`). -/
theorem pureModel_encodeRule_witness :
    let r : InferenceRule :=
      { premises :=
          [{ vars := [], premises := [], concl := .hasType (.fvar 0) (.univ .zero) },
           { vars := [], premises := [], concl := .hasType (.fvar 1) (.fvar 0) }]
        conclusion :=
          { vars := [], premises := [],
            concl := .hasType (.refl (.fvar 0) (.fvar 1))
              (.idTy (.fvar 0) (.fvar 1) (.fvar 1)) } }
    let ρ : ℕ → engelerModel.Obj := fun _ ↦ ({ EngelerAtom.base 1 } : Set EngelerAtom)
    engelerModel.holds ρ (encodeRule r) := by
  intro r ρ
  rw [PureModel.encodeRule_holds_iff]
  intro _
  rw [PureModel.encodeHyp_holds_iff]
  intro vs hlen _
  cases vs with
  | nil =>
      have hx : SetClean ({ EngelerAtom.base 1 } : Set EngelerAtom) := by
        rintro a ha
        rw [Set.mem_singleton_iff.mp ha]
        simp [AtomClean]
      exact validMLTTModel_engelerModel.idIntro_sound _ (.fvar 0) (.fvar 1) .zero hx hx
  | cons _ _ => simp at hlen

/-- Non-degenerate witness instantiating `sortIndices_isTopologicalOrder_iff` and
`sortIndices_respects_dep` on an out-of-order 3-premise dependent Isar context
(`ProofInfra.lean`, `main.tex:283`): `(2 : Id A x x), (0 : U 0), (1 : A)` sorts into a valid
dependency-respecting order `[1, 2, 0]`. -/
theorem sortIndices_out_of_order_witness :
    let ctx : Fin 3 → ℕ × Term :=
      ![(2, .idTy (.fvar 0) (.fvar 1) (.fvar 1)), (0, .univ .zero), (1, .fvar 0)]
    sortIndices ctx = [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩] := by
  decide

/-- Non-degenerate witness instantiating `TelescopeOver` (`n = 2` dependent assumptions) and
`elim_push_assumptions_iff` (`ProofInfra.lean`, `main.tex:278-284`). -/
theorem telescope_abstract_instantiate_witness :
    let Γ₀ : Ctx := [(0, .univ .zero)]
    let Δ : Ctx := [(2, .idTy (.fvar 0) (.fvar 1) (.fvar 1)), (1, .fvar 0)]
    ∃ _hTel : TelescopeOver Γ₀ Δ,
      ∃ e : Term, Derives Γ₀ e (iterPi Δ (.idTy (.fvar 0) (.fvar 1) (.fvar 1))) := by
  intro Γ₀ Δ
  have hA₀ : Derives Γ₀ (.fvar 0) (.univ .zero) := ⟨.var (List.mem_cons_self ..) trivial⟩
  have hTel1 : TelescopeOver Γ₀ [(1, .fvar 0)] :=
    .cons .nil (i := .zero) (by simp [Γ₀]) (by simp) hA₀
  have hA₁ : Derives ((1, .fvar 0) :: Γ₀) (.fvar 0) (.univ .zero) :=
    hA₀.mono fun _ h ↦ List.mem_cons_of_mem _ h
  have hx₁ : Derives ((1, .fvar 0) :: Γ₀) (.fvar 1) (.fvar 0) :=
    ⟨.var (List.mem_cons_self ..) trivial⟩
  have hId₁ : Derives ((1, .fvar 0) :: Γ₀) (.idTy (.fvar 0) (.fvar 1) (.fvar 1)) (.univ .zero) :=
    ⟨.idForm (Classical.choice hA₁) (Classical.choice hx₁) (Classical.choice hx₁)⟩
  have hTel2 : TelescopeOver Γ₀ Δ :=
    .cons hTel1 (i := .zero) (by simp [Γ₀]) (by simp) hId₁
  have hp : Derives (Δ ++ Γ₀) (.fvar 2) (.idTy (.fvar 0) (.fvar 1) (.fvar 1)) :=
    ⟨.var (List.mem_cons_self ..) ⟨trivial, trivial, trivial⟩⟩
  exact ⟨hTel2, iterLam Δ (.fvar 2), abstract_open_to_closed hTel2 hp⟩

/-- Non-degenerate witness instantiating `objCalcId` and `ObjCalculationalType.chain_derives` on
a 2-step calculational chain of open paths `p : Id A x y`, `q : Id A y z` (`main.tex:291-293`). -/
theorem objCalcId_chain_witness :
    let Γ : Ctx :=
      [(5, .idTy (.fvar 0) (.fvar 2) (.fvar 3)),
       (4, .idTy (.fvar 0) (.fvar 1) (.fvar 2)),
       (3, .fvar 0), (2, .fvar 0), (1, .fvar 0), (0, .univ .zero)]
    ∃ e : Term, Derives Γ e (.idTy (.fvar 0) (.fvar 1) (.fvar 3)) := by
  intro Γ
  have hA : Derives Γ (.fvar 0) (.univ .zero) := ⟨.var (by simp [Γ]) trivial⟩
  have hx : Derives Γ (.fvar 1) (.fvar 0) := ⟨.var (by simp [Γ]) trivial⟩
  have hy : Derives Γ (.fvar 2) (.fvar 0) := ⟨.var (by simp [Γ]) trivial⟩
  have hz : Derives Γ (.fvar 3) (.fvar 0) := ⟨.var (by simp [Γ]) trivial⟩
  have hp : Derives Γ (.fvar 4) (.idTy (.fvar 0) (.fvar 1) (.fvar 2)) :=
    ⟨.var (by simp [Γ]) ⟨trivial, trivial, trivial⟩⟩
  have hq : Derives Γ (.fvar 5) (.idTy (.fvar 0) (.fvar 2) (.fvar 3)) :=
    ⟨.var (by simp [Γ]) ⟨trivial, trivial, trivial⟩⟩
  let C := objCalcId hA
  have hopen2 : ∀ u v t : Term, Term.open2 u v t = Term.openBVar 0 v (Term.openBVar 1 u t) :=
    fun _ _ _ ↦ rfl
  have hchain := C.chain_derives
    [(.fvar 1, .fvar 2, .fvar 4), (.fvar 2, .fvar 3, .fvar 5)]
    (by simp)
    (fun s hs ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨hx, hy, by simpa [C, objCalcId_rel, hopen2] using hp⟩
      · exact ⟨hy, hz, by simpa [C, objCalcId_rel, hopen2] using hq⟩)
    (fun k hk ↦ by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; rfl)
  simpa [C, objCalcId_rel, hopen2] using hchain

/-- Unconditional non-degenerate joint-hypothesis witness firing both
`horizPathComp_eq_horizPathComp'` and `eckmannHilton_derives` on arbitrary open 2-loops
`α = fvar 2`, `β = fvar 3 : Ω²(fvar 0, fvar 1)` in a nonempty context (`main.tex:318`). -/
theorem eckmannHilton_open_loops_witness :
    let A : Term := .fvar 0
    let a : Term := .fvar 1
    let Γ : Ctx := [(3, omega2 A a), (2, omega2 A a), (1, A), (0, .univ .zero)]
    (Derives Γ
        (horizPathCompEqTerm A a a a (.refl A a) (.refl A a) (.refl A a) (.refl A a)
          (.fvar 2) (.fvar 3))
        (.idTy
          (.idTy (.idTy A a a)
            (pathComp A a a a (.refl A a) (.refl A a))
            (pathComp A a a a (.refl A a) (.refl A a)))
          (horizPathComp A a a a (.refl A a) (.refl A a) (.refl A a) (.refl A a)
            (.fvar 2) (.fvar 3))
          (horizPathComp' A a a a (.refl A a) (.refl A a) (.refl A a) (.refl A a)
            (.fvar 2) (.fvar 3)))) ∧
      (∃ e : Term, Derives Γ e
        (.idTy (omega2 A a)
          (pathComp (.idTy A a a) (.refl A a) (.refl A a) (.refl A a) (.fvar 2) (.fvar 3))
          (pathComp (.idTy A a a) (.refl A a) (.refl A a) (.refl A a) (.fvar 3) (.fvar 2)))) := by
  intro A a Γ
  have hA : Derives Γ A (.univ .zero) := ⟨.var (by simp [Γ]) trivial⟩
  have ha : Derives Γ a A := ⟨.var (by simp [Γ]) trivial⟩
  have hRefl : Derives Γ (.refl A a) (.idTy A a a) :=
    ⟨.idIntro (Classical.choice hA) (Classical.choice ha)⟩
  have hlcOm2 : (omega2 A a).LocallyClosed :=
    ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  have hα : Derives Γ (.fvar 2) (omega2 A a) := ⟨.var (by simp [Γ]) hlcOm2⟩
  have hβ : Derives Γ (.fvar 3) (omega2 A a) := ⟨.var (by simp [Γ]) hlcOm2⟩
  exact ⟨horizPathComp_eq_horizPathComp' hA ha ha ha hRefl hRefl hRefl hRefl hα hβ,
    eckmannHilton_derives hA ha hα hβ⟩

end Papers.arxiv_2002_09282
