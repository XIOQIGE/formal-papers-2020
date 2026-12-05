module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Pardo G. and Gabriel A. Silva,
   "A category theory approach using preradicals to model information flows in networks",
   arXiv:2012.02886 (v1), https://arxiv.org/abs/2012.02886. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import PaperLib.CategoryTheory.Abelian.ModulePreradical
public import PaperLib.CategoryTheory.Abelian.PreradicalGenerators
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic

/-!
# Diagram-Restricted Alpha/Omega Preradicals and Concrete Separation Witnesses

This module collects the paper-specific diagram-restricted $\alpha$ and $\omega$
subrepresentations, the opening `2`-torsion preradical `twoTorsionPreradical` on
`ModuleCat.{v} ℤ`, and the concrete `2ℤ ≤ ℤ`, `ZMod 4`, `DirectSum`, and `ℚ` evaluation and
separation witnesses for Sebastian Pardo G. and Gabriel A. Silva, *A category theory approach
using preradicals to model information flows in networks*
(`main.tex`, `arXiv:2012.02886v1`), over standard Lean axioms:

1. **Diagram-restricted $\alpha$ and $\omega$ subrepresentations** (Section 4, lines 271–340,
   411–426): `diagramAlphaRestricted`, `diagramAlpha`, `diagramOmegaRestricted`, `diagramOmega`,
   functoriality along diagram morphisms, monomorphic subfunctor bundles
   `diagramAlphaRestrictedFunctor`, `diagramAlphaFunctor`, `diagramOmegaRestrictedFunctor`,
   `diagramOmegaFunctor` with their inclusions `diagramAlpha*ι`, `diagramOmega*ι`, and comparison
   bounds against `ModuleCat.alphaPreradical` and `ModuleCat.omegaPreradical`.
2. **Opening `2`-torsion preradical** (Section 3, Example, lines 187–202): `twoTorsionPreradical`
   defined directly on `(ModuleCat.torsionPreradical ℤ (2 : ℤ)).toModulePreradical`, together
   with idempotence, self-colon characterization `(4 : ℤ) • x = 0`, concrete evaluations on `ℤ`,
   `ZMod 2`, and `ZMod 4`, and the strict four-level chain `⊥ < 𝔱₂ < (𝔱₂ : 𝔱₂) < ⊤`.
3. **Concrete separation and direct-sum witnesses** over `ℤ`, `ZMod 4`, `ZMod 2`, and `ℚ`:
   `twoIntSubmodule`, strict chain `⊥ < α_{2ℤ}^ℤ < ω_{2ℤ}^ℤ < ⊤`, product/direct-sum evaluations
   of `twoTorsionPreradical` on `ZMod 4 × ZMod 2` and `⨁ b : Bool, ZMod (cond b 2 4)`,
   `torsionPreradical_zmod_four_two_chain`, `torsionPreradical_rat_two`, and `two_smul_top_rat`.

## Main declarations

- **Diagram-restricted $\alpha$ and $\omega$ subrepresentations**:
  `diagramAlphaRestricted`, `diagramAlpha`, `diagramOmegaRestricted`, `diagramOmega`,
  `diagramAlphaRestrictedFunctor`, `diagramAlphaRestrictedι`, `diagramAlphaFunctor`,
  `diagramAlphaι`, `diagramOmegaRestrictedFunctor`, `diagramOmegaRestrictedι`,
  `diagramOmegaFunctor`, `diagramOmegaι`, `diagramAlpha_le_alphaPreradical`,
  `omegaPreradical_le_diagramOmega`.
- **Opening `2`-torsion preradical**:
  `twoTorsionPreradical`, `mem_twoTorsionPreradical_iff`, `twoTorsionPreradical_mul_self`,
  `twoTorsionPreradical_int`, `twoTorsionPreradical_zmod_two`, `twoTorsionPreradical_zmod_four`,
  `bot_lt_twoTorsionPreradical_zmod_four_lt_top`, `twoTorsionPreradical_colon_self_zmod_four`,
  `mem_twoTorsionPreradical_colon_self_iff`, `twoTorsionPreradical_colon_strict_chain`.
- **Concrete separation witnesses**:
  `twoIntSubmodule`, `alphaPreradical_twoIntSubmodule_apply`,
  `alpha_omega_twoIntSubmodule_strict_chain`, `twoTorsionPreradical_zmod_four_prod_zmod_two`,
  `mem_twoTorsionPreradical_directSum_zmod_four_two_iff`, `torsionPreradical_zmod_four_two_chain`,
  `torsionPreradical_rat_two`, `two_smul_top_rat`.

## Source correspondence

- `main.tex` (`arXiv:2012.02886v1`):
  - Section 3 (opening Example, lines 187–202): `twoTorsionPreradical*`.
  - Section 4 (lines 271–340, 411–426): `diagramAlpha*`,
    `diagramOmega*`.

## Formalization notes

None.
-/

public section

universe v u v' u'

namespace Papers.arxiv_2012_02886

open CategoryTheory DirectSum
open scoped Pointwise

/-! ### Section 1: Diagram-Restricted Alpha and Omega Subrepresentations -/

section DiagramAlphaOmega

variable {J : Type u'} [Category.{v'} J] {R : Type u} [Ring R]

/-- The `H`-restricted `α`-subrepresentation submodule
`⨆ (p : u ⟶ v) (_ : p ∈ H v), N.map (F.map p).hom` of `F.obj v` for `F : J ⥤ ModuleCat.{v} R`. -/
def diagramAlphaRestricted (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u))
    (H : ∀ v : J, Set (u ⟶ v)) (v : J) : Submodule R (F.obj v) :=
  ⨆ (p : u ⟶ v) (_ : p ∈ H v), N.map (F.map p).hom

/-- Definitional formula for `diagramAlphaRestricted`. -/
lemma diagramAlphaRestricted_def (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u))
    (H : ∀ v : J, Set (u ⟶ v)) (v : J) :
    diagramAlphaRestricted F u N H v = ⨆ (p : u ⟶ v) (_ : p ∈ H v), N.map (F.map p).hom := by
  rfl

/-- The diagram-restricted `α`-subrepresentation submodule `⨆ p : u ⟶ v, N.map (F.map p).hom` of
`F.obj v` associated to `F : J ⥤ ModuleCat.{v} R`, `u : J`, and `N : Submodule R (F.obj u)`. -/
def diagramAlpha (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u)) (v : J) :
    Submodule R (F.obj v) :=
  ⨆ p : u ⟶ v, N.map (F.map p).hom

/-- Definitional formula for `diagramAlpha`. -/
lemma diagramAlpha_def (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u)) (v : J) :
    diagramAlpha F u N v = ⨆ p : u ⟶ v, N.map (F.map p).hom := by
  rfl

/-- `diagramAlpha F u N v` coincides with `diagramAlphaRestricted F u N (fun _ ↦ Set.univ) v`. -/
theorem diagramAlpha_eq_restricted_univ (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    diagramAlpha F u N v = diagramAlphaRestricted F u N (fun _ ↦ Set.univ) v := by
  simp [diagramAlpha_def, diagramAlphaRestricted_def]

/-- Evaluating `diagramAlphaRestricted` on `fun _ ↦ Set.univ` recovers `diagramAlpha`. -/
@[simp, grind =] theorem diagramAlphaRestricted_univ (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    diagramAlphaRestricted F u N (fun _ ↦ Set.univ) v = diagramAlpha F u N v :=
  (diagramAlpha_eq_restricted_univ F u N v).symm

/-- The `K`-restricted `ω`-subrepresentation submodule
`⨅ (p : v ⟶ u) (_ : p ∈ K v), N.comap (F.map p).hom` of `F.obj v` for `F : J ⥤ ModuleCat.{v} R`. -/
def diagramOmegaRestricted (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u))
    (K : ∀ v : J, Set (v ⟶ u)) (v : J) : Submodule R (F.obj v) :=
  ⨅ (p : v ⟶ u) (_ : p ∈ K v), N.comap (F.map p).hom

/-- Definitional formula for `diagramOmegaRestricted`. -/
lemma diagramOmegaRestricted_def (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u))
    (K : ∀ v : J, Set (v ⟶ u)) (v : J) :
    diagramOmegaRestricted F u N K v = ⨅ (p : v ⟶ u) (_ : p ∈ K v), N.comap (F.map p).hom := by
  rfl

/-- The diagram-restricted `ω`-subrepresentation submodule `⨅ p : v ⟶ u, N.comap (F.map p).hom` of
`F.obj v` associated to `F : J ⥤ ModuleCat.{v} R`, `u : J`, and `N : Submodule R (F.obj u)`. -/
def diagramOmega (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u)) (v : J) :
    Submodule R (F.obj v) :=
  ⨅ p : v ⟶ u, N.comap (F.map p).hom

/-- Definitional formula for `diagramOmega`. -/
lemma diagramOmega_def (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u)) (v : J) :
    diagramOmega F u N v = ⨅ p : v ⟶ u, N.comap (F.map p).hom := by
  rfl

/-- `diagramOmega F u N v` coincides with `diagramOmegaRestricted F u N (fun _ ↦ Set.univ) v`. -/
theorem diagramOmega_eq_restricted_univ (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    diagramOmega F u N v = diagramOmegaRestricted F u N (fun _ ↦ Set.univ) v := by
  simp [diagramOmega_def, diagramOmegaRestricted_def]

/-- Evaluating `diagramOmegaRestricted` on `fun _ ↦ Set.univ` recovers `diagramOmega`. -/
@[simp, grind =] theorem diagramOmegaRestricted_univ (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    diagramOmegaRestricted F u N (fun _ ↦ Set.univ) v = diagramOmega F u N v :=
  (diagramOmega_eq_restricted_univ F u N v).symm

/-- Membership characterization for `diagramOmegaRestricted F u N K v`. -/
@[simp, grind =] theorem mem_diagramOmegaRestricted_iff {F : J ⥤ ModuleCat.{v} R} {u : J}
    {N : Submodule R (F.obj u)} {K : ∀ v : J, Set (v ⟶ u)} {v : J} {x : F.obj v} :
    x ∈ diagramOmegaRestricted F u N K v ↔ ∀ p ∈ K v, (F.map p).hom x ∈ N := by
  simp [diagramOmegaRestricted_def]

/-- Membership characterization for `diagramOmega F u N v`. -/
@[simp, grind =] theorem mem_diagramOmega_iff {F : J ⥤ ModuleCat.{v} R} {u : J}
    {N : Submodule R (F.obj u)} {v : J} {x : F.obj v} :
    x ∈ diagramOmega F u N v ↔ ∀ p : v ⟶ u, (F.map p).hom x ∈ N := by
  simp [diagramOmega_def]

/-- At `u` itself, `N` is contained in `diagramAlpha F u N u` via `𝟙 u`. -/
theorem le_diagramAlpha_self (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u)) :
    N ≤ diagramAlpha F u N u := by
  rw [diagramAlpha_def]
  refine (le_of_eq ?_).trans (le_iSup (fun p : u ⟶ u ↦ N.map (F.map p).hom) (𝟙 u))
  rw [F.map_id]
  exact (Submodule.map_id N).symm

/-- At `u` itself, `diagramOmega F u N u` is contained in `N` via `𝟙 u`. -/
theorem diagramOmega_self_le (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u)) :
    diagramOmega F u N u ≤ N := fun _ hx ↦ by
  have h := mem_diagramOmega_iff.mp hx (𝟙 u)
  rwa [F.map_id] at h

/-- Postcomposition closure of `H` implies functoriality of `diagramAlphaRestricted F u N H`. -/
theorem diagramAlphaRestricted_map_le (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (H : ∀ v : J, Set (u ⟶ v))
    (hH : ∀ ⦃v w : J⦄ {p : u ⟶ v} (q : v ⟶ w), p ∈ H v → (p ≫ q) ∈ H w) ⦃v w : J⦄ (q : v ⟶ w) :
    (diagramAlphaRestricted F u N H v).map (F.map q).hom ≤
      diagramAlphaRestricted F u N H w := by
  rw [diagramAlphaRestricted_def, diagramAlphaRestricted_def, Submodule.map_iSup]
  refine iSup_le fun p ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hp ↦ ?_
  rw [← Submodule.map_comp, ← ModuleCat.hom_comp, ← F.map_comp]
  exact le_biSup (fun p' : u ⟶ w ↦ N.map (F.map p').hom) (hH q hp)

/-- Unconditional functoriality of `diagramAlpha F u N` along every morphism `q : v ⟶ w`. -/
theorem diagramAlpha_map_le (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u))
    ⦃v w : J⦄ (q : v ⟶ w) :
    (diagramAlpha F u N v).map (F.map q).hom ≤ diagramAlpha F u N w := by
  rw [diagramAlpha_eq_restricted_univ, diagramAlpha_eq_restricted_univ]
  exact diagramAlphaRestricted_map_le F u N (fun _ ↦ Set.univ) (fun _ _ _ _ _ ↦ trivial) q

/-- Precomposition closure of `K` implies functoriality of `diagramOmegaRestricted F u N K`. -/
theorem diagramOmegaRestricted_map_le (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (K : ∀ v : J, Set (v ⟶ u))
    (hK : ∀ ⦃v w : J⦄ {p : w ⟶ u} (q : v ⟶ w), p ∈ K w → (q ≫ p) ∈ K v) ⦃v w : J⦄ (q : v ⟶ w) :
    (diagramOmegaRestricted F u N K v).map (F.map q).hom ≤
      diagramOmegaRestricted F u N K w := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_diagramOmegaRestricted_iff] at hx
  refine mem_diagramOmegaRestricted_iff.mpr fun p hp ↦ ?_
  have hqp : (F.map p).hom ((F.map q).hom x) = (F.map (q ≫ p)).hom x := by
    rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hqp]
  exact hx (q ≫ p) (hK q hp)

/-- Unconditional functoriality of `diagramOmega F u N` along every morphism `q : v ⟶ w`. -/
theorem diagramOmega_map_le (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u))
    ⦃v w : J⦄ (q : v ⟶ w) :
    (diagramOmega F u N v).map (F.map q).hom ≤ diagramOmega F u N w := by
  rw [diagramOmega_eq_restricted_univ, diagramOmega_eq_restricted_univ]
  exact diagramOmegaRestricted_map_le F u N (fun _ ↦ Set.univ) (fun _ _ _ _ _ ↦ trivial) q

/-- Bundled `H`-restricted `α`-subrepresentation functor `J ⥤ ModuleCat.{v} R`. -/
@[expose] def diagramAlphaRestrictedFunctor (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (H : ∀ v : J, Set (u ⟶ v))
    (hH : ∀ ⦃v w : J⦄ {p : u ⟶ v} (q : v ⟶ w), p ∈ H v → (p ≫ q) ∈ H w) :
    J ⥤ ModuleCat.{v} R where
  obj v := ModuleCat.of R ↥(diagramAlphaRestricted F u N H v)
  map q := ModuleCat.ofHom <|
    ((F.map q).hom.comp (diagramAlphaRestricted F u N H _).subtype).codRestrict
      (diagramAlphaRestricted F u N H _) fun x ↦
        diagramAlphaRestricted_map_le F u N H hH q (Submodule.mem_map_of_mem x.2)
  map_id _ := by ext x; simp
  map_comp _ _ := by ext x; simp

/-- Monomorphic natural inclusion `diagramAlphaRestrictedFunctor F u N H hH ⟶ F`. -/
def diagramAlphaRestrictedι (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u))
    (H : ∀ v : J, Set (u ⟶ v))
    (hH : ∀ ⦃v w : J⦄ {p : u ⟶ v} (q : v ⟶ w), p ∈ H v → (p ≫ q) ∈ H w) :
    diagramAlphaRestrictedFunctor F u N H hH ⟶ F where
  app v := ModuleCat.ofHom (diagramAlphaRestricted F u N H v).subtype
  naturality _ _ _ := by ext x; rfl

/-- Object evaluation of `diagramAlphaRestrictedFunctor F u N H hH` at `v : J`. -/
@[simp, grind =] theorem diagramAlphaRestrictedFunctor_obj (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (H : ∀ v : J, Set (u ⟶ v))
    (hH : ∀ ⦃v w : J⦄ {p : u ⟶ v} (q : v ⟶ w), p ∈ H v → (p ≫ q) ∈ H w) (v : J) :
    (diagramAlphaRestrictedFunctor F u N H hH).obj v =
      ModuleCat.of R ↥(diagramAlphaRestricted F u N H v) :=
  rfl

/-- Component evaluation of `diagramAlphaRestrictedι F u N H hH` at `v : J`. -/
@[simp, grind =] theorem diagramAlphaRestrictedι_app (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (H : ∀ v : J, Set (u ⟶ v))
    (hH : ∀ ⦃v w : J⦄ {p : u ⟶ v} (q : v ⟶ w), p ∈ H v → (p ≫ q) ∈ H w) (v : J) :
    (diagramAlphaRestrictedι F u N H hH).app v =
      ModuleCat.ofHom (diagramAlphaRestricted F u N H v).subtype := by
  rfl

/-- Componentwise monomorphism instance for `diagramAlphaRestrictedι`. -/
instance instMonoDiagramAlphaRestrictedιApp (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (H : ∀ v : J, Set (u ⟶ v))
    (hH : ∀ ⦃v w : J⦄ {p : u ⟶ v} (q : v ⟶ w), p ∈ H v → (p ≫ q) ∈ H w) (v : J) :
    Mono ((diagramAlphaRestrictedι F u N H hH).app v) :=
  ModuleCat.mono_as_hom'_subtype (diagramAlphaRestricted F u N H v)

/-- Monomorphism instance for `diagramAlphaRestrictedι` in `J ⥤ ModuleCat.{v} R`. -/
instance instMonoDiagramAlphaRestrictedι (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (H : ∀ v : J, Set (u ⟶ v))
    (hH : ∀ ⦃v w : J⦄ {p : u ⟶ v} (q : v ⟶ w), p ∈ H v → (p ≫ q) ∈ H w) :
    Mono (diagramAlphaRestrictedι F u N H hH) :=
  NatTrans.mono_of_mono_app (diagramAlphaRestrictedι F u N H hH)

/-- Bundled diagram-restricted `α`-subrepresentation functor `J ⥤ ModuleCat.{v} R`. -/
@[expose] def diagramAlphaFunctor (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) : J ⥤ ModuleCat.{v} R where
  obj v := ModuleCat.of R ↥(diagramAlpha F u N v)
  map q := ModuleCat.ofHom <|
    ((F.map q).hom.comp (diagramAlpha F u N _).subtype).codRestrict
      (diagramAlpha F u N _) fun x ↦
        diagramAlpha_map_le F u N q (Submodule.mem_map_of_mem x.2)
  map_id _ := by ext x; simp
  map_comp _ _ := by ext x; simp

/-- Monomorphic natural inclusion `diagramAlphaFunctor F u N ⟶ F`. -/
def diagramAlphaι (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u)) :
    diagramAlphaFunctor F u N ⟶ F where
  app v := ModuleCat.ofHom (diagramAlpha F u N v).subtype
  naturality _ _ _ := by ext x; rfl

/-- Object evaluation of `diagramAlphaFunctor F u N` at `v : J`. -/
@[simp, grind =] theorem diagramAlphaFunctor_obj (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    (diagramAlphaFunctor F u N).obj v = ModuleCat.of R ↥(diagramAlpha F u N v) :=
  rfl

/-- Component evaluation of `diagramAlphaι F u N` at `v : J`. -/
@[simp, grind =] theorem diagramAlphaι_app (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    (diagramAlphaι F u N).app v = ModuleCat.ofHom (diagramAlpha F u N v).subtype := by
  rfl

/-- Componentwise monomorphism instance for `diagramAlphaι`. -/
instance instMonoDiagramAlphaιApp (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) : Mono ((diagramAlphaι F u N).app v) :=
  ModuleCat.mono_as_hom'_subtype (diagramAlpha F u N v)

/-- Monomorphism instance for `diagramAlphaι` in `J ⥤ ModuleCat.{v} R`. -/
instance instMonoDiagramAlphaι (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) : Mono (diagramAlphaι F u N) :=
  NatTrans.mono_of_mono_app (diagramAlphaι F u N)

/-- Bundled `K`-restricted `ω`-subrepresentation functor `J ⥤ ModuleCat.{v} R`. -/
@[expose] def diagramOmegaRestrictedFunctor (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (K : ∀ v : J, Set (v ⟶ u))
    (hK : ∀ ⦃v w : J⦄ {p : w ⟶ u} (q : v ⟶ w), p ∈ K w → (q ≫ p) ∈ K v) :
    J ⥤ ModuleCat.{v} R where
  obj v := ModuleCat.of R ↥(diagramOmegaRestricted F u N K v)
  map q := ModuleCat.ofHom <|
    ((F.map q).hom.comp (diagramOmegaRestricted F u N K _).subtype).codRestrict
      (diagramOmegaRestricted F u N K _) fun x ↦
        diagramOmegaRestricted_map_le F u N K hK q (Submodule.mem_map_of_mem x.2)
  map_id _ := by ext x; simp
  map_comp _ _ := by ext x; simp

/-- Monomorphic natural inclusion `diagramOmegaRestrictedFunctor F u N K hK ⟶ F`. -/
def diagramOmegaRestrictedι (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u))
    (K : ∀ v : J, Set (v ⟶ u))
    (hK : ∀ ⦃v w : J⦄ {p : w ⟶ u} (q : v ⟶ w), p ∈ K w → (q ≫ p) ∈ K v) :
    diagramOmegaRestrictedFunctor F u N K hK ⟶ F where
  app v := ModuleCat.ofHom (diagramOmegaRestricted F u N K v).subtype
  naturality _ _ _ := by ext x; rfl

/-- Object evaluation of `diagramOmegaRestrictedFunctor F u N K hK` at `v : J`. -/
@[simp, grind =] theorem diagramOmegaRestrictedFunctor_obj (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (K : ∀ v : J, Set (v ⟶ u))
    (hK : ∀ ⦃v w : J⦄ {p : w ⟶ u} (q : v ⟶ w), p ∈ K w → (q ≫ p) ∈ K v) (v : J) :
    (diagramOmegaRestrictedFunctor F u N K hK).obj v =
      ModuleCat.of R ↥(diagramOmegaRestricted F u N K v) :=
  rfl

/-- Component evaluation of `diagramOmegaRestrictedι F u N K hK` at `v : J`. -/
@[simp, grind =] theorem diagramOmegaRestrictedι_app (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (K : ∀ v : J, Set (v ⟶ u))
    (hK : ∀ ⦃v w : J⦄ {p : w ⟶ u} (q : v ⟶ w), p ∈ K w → (q ≫ p) ∈ K v) (v : J) :
    (diagramOmegaRestrictedι F u N K hK).app v =
      ModuleCat.ofHom (diagramOmegaRestricted F u N K v).subtype := by
  rfl

/-- Componentwise monomorphism instance for `diagramOmegaRestrictedι`. -/
instance instMonoDiagramOmegaRestrictedιApp (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (K : ∀ v : J, Set (v ⟶ u))
    (hK : ∀ ⦃v w : J⦄ {p : w ⟶ u} (q : v ⟶ w), p ∈ K w → (q ≫ p) ∈ K v) (v : J) :
    Mono ((diagramOmegaRestrictedι F u N K hK).app v) :=
  ModuleCat.mono_as_hom'_subtype (diagramOmegaRestricted F u N K v)

/-- Monomorphism instance for `diagramOmegaRestrictedι` in `J ⥤ ModuleCat.{v} R`. -/
instance instMonoDiagramOmegaRestrictedι (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (K : ∀ v : J, Set (v ⟶ u))
    (hK : ∀ ⦃v w : J⦄ {p : w ⟶ u} (q : v ⟶ w), p ∈ K w → (q ≫ p) ∈ K v) :
    Mono (diagramOmegaRestrictedι F u N K hK) :=
  NatTrans.mono_of_mono_app (diagramOmegaRestrictedι F u N K hK)

/-- Bundled diagram-restricted `ω`-subrepresentation functor `J ⥤ ModuleCat.{v} R`. -/
@[expose] def diagramOmegaFunctor (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) : J ⥤ ModuleCat.{v} R where
  obj v := ModuleCat.of R ↥(diagramOmega F u N v)
  map q := ModuleCat.ofHom <|
    ((F.map q).hom.comp (diagramOmega F u N _).subtype).codRestrict
      (diagramOmega F u N _) fun x ↦
        diagramOmega_map_le F u N q (Submodule.mem_map_of_mem x.2)
  map_id _ := by ext x; simp
  map_comp _ _ := by ext x; simp

/-- Monomorphic natural inclusion `diagramOmegaFunctor F u N ⟶ F`. -/
def diagramOmegaι (F : J ⥤ ModuleCat.{v} R) (u : J) (N : Submodule R (F.obj u)) :
    diagramOmegaFunctor F u N ⟶ F where
  app v := ModuleCat.ofHom (diagramOmega F u N v).subtype
  naturality _ _ _ := by ext x; rfl

/-- Object evaluation of `diagramOmegaFunctor F u N` at `v : J`. -/
@[simp, grind =] theorem diagramOmegaFunctor_obj (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    (diagramOmegaFunctor F u N).obj v = ModuleCat.of R ↥(diagramOmega F u N v) :=
  rfl

/-- Component evaluation of `diagramOmegaι F u N` at `v : J`. -/
@[simp, grind =] theorem diagramOmegaι_app (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    (diagramOmegaι F u N).app v = ModuleCat.ofHom (diagramOmega F u N v).subtype := by
  rfl

/-- Componentwise monomorphism instance for `diagramOmegaι`. -/
instance instMonoDiagramOmegaιApp (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) : Mono ((diagramOmegaι F u N).app v) :=
  ModuleCat.mono_as_hom'_subtype (diagramOmega F u N v)

/-- Monomorphism instance for `diagramOmegaι` in `J ⥤ ModuleCat.{v} R`. -/
instance instMonoDiagramOmegaι (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) : Mono (diagramOmegaι F u N) :=
  NatTrans.mono_of_mono_app (diagramOmegaι F u N)

/-- Restricting the indexing morphism set shrinks the `α`-subrepresentation:
`diagramAlphaRestricted F u N H v ≤ diagramAlpha F u N v`. -/
theorem diagramAlphaRestricted_le_diagramAlpha (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (H : ∀ v : J, Set (u ⟶ v)) (v : J) :
    diagramAlphaRestricted F u N H v ≤ diagramAlpha F u N v := by
  rw [diagramAlphaRestricted_def, diagramAlpha_def]
  exact iSup_le fun p ↦ iSup_le fun _ ↦ le_iSup (fun q : u ⟶ v ↦ N.map (F.map q).hom) p

/-- Every diagram `α`-subrepresentation is contained in the ambient trace prototype
`ModuleCat.alphaPreradical (F.obj u) N (F.obj v)`. -/
theorem diagramAlpha_le_alphaPreradical (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    diagramAlpha F u N v ≤ ModuleCat.alphaPreradical (F.obj u) N (F.obj v) := by
  rw [diagramAlpha_def, ModuleCat.alphaPreradical_apply]
  exact iSup_le fun p ↦ ModuleCat.map_le_alphaSubmodule (F.obj u) N (F.map p).hom

/-- Transitive bound `diagramAlphaRestricted F u N H v ≤ alphaPreradical (F.obj u) N (F.obj v)`. -/
theorem diagramAlphaRestricted_le_alphaPreradical (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (H : ∀ v : J, Set (u ⟶ v)) (v : J) :
    diagramAlphaRestricted F u N H v ≤ ModuleCat.alphaPreradical (F.obj u) N (F.obj v) :=
  (diagramAlphaRestricted_le_diagramAlpha F u N H v).trans
    (diagramAlpha_le_alphaPreradical F u N v)

/-- The ambient reject prototype `ModuleCat.omegaPreradical (F.obj u) N (F.obj v)` is contained in
the diagram `ω`-subrepresentation `diagramOmega F u N v`. -/
theorem omegaPreradical_le_diagramOmega (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (v : J) :
    ModuleCat.omegaPreradical (F.obj u) N (F.obj v) ≤ diagramOmega F u N v := fun _ hx ↦ by
  rw [ModuleCat.omegaPreradical_apply, ModuleCat.mem_omegaSubmodule_iff] at hx
  exact mem_diagramOmega_iff.mpr fun p ↦ hx (F.map p).hom

/-- Restricting the indexing morphism set enlarges the `ω`-subrepresentation:
`diagramOmega F u N v ≤ diagramOmegaRestricted F u N K v`. -/
theorem diagramOmega_le_diagramOmegaRestricted (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (K : ∀ v : J, Set (v ⟶ u)) (v : J) :
    diagramOmega F u N v ≤ diagramOmegaRestricted F u N K v :=
  fun _ hx ↦ mem_diagramOmegaRestricted_iff.mpr fun p _ ↦ mem_diagramOmega_iff.mp hx p

/-- Transitive bound
`omegaPreradical (F.obj u) N (F.obj v) ≤ diagramOmegaRestricted F u N K v`. -/
theorem omegaPreradical_le_diagramOmegaRestricted (F : J ⥤ ModuleCat.{v} R) (u : J)
    (N : Submodule R (F.obj u)) (K : ∀ v : J, Set (v ⟶ u)) (v : J) :
    ModuleCat.omegaPreradical (F.obj u) N (F.obj v) ≤ diagramOmegaRestricted F u N K v :=
  (omegaPreradical_le_diagramOmega F u N v).trans
    (diagramOmega_le_diagramOmegaRestricted F u N K v)

end DiagramAlphaOmega

/-! ### Section 2: Opening `2`-Torsion Preradical on `ModuleCat.{v} ℤ` -/

section TwoTorsion

/-- The opening `2`-torsion module preradical on `ModuleCat.{v} ℤ`, defined directly on
`(ModuleCat.torsionPreradical.{v, 0} ℤ (2 : ℤ)).toModulePreradical`. -/
noncomputable def twoTorsionPreradical : ModuleCat.ModulePreradical.{v, 0} ℤ :=
  (ModuleCat.torsionPreradical.{v, 0} ℤ (2 : ℤ)).toModulePreradical

/-- Definitional formula for `twoTorsionPreradical`. -/
lemma twoTorsionPreradical_def :
    twoTorsionPreradical.{v} =
      (ModuleCat.torsionPreradical.{v, 0} ℤ (2 : ℤ)).toModulePreradical := by
  rfl

/-- Evaluation of `twoTorsionPreradical.{v}` at `X` equals `ModuleCat.torsionSubmodule ℤ 2 X`. -/
@[grind =] theorem twoTorsionPreradical_apply (X : ModuleCat.{v} ℤ) :
    twoTorsionPreradical.{v} X = ModuleCat.torsionSubmodule ℤ (2 : ℤ) X :=
  ModuleCat.toModulePreradical_torsionPreradical_apply (2 : ℤ) X

/-- Membership characterization for `twoTorsionPreradical.{v} X`. -/
@[simp, grind =] theorem mem_twoTorsionPreradical_iff {X : ModuleCat.{v} ℤ} {x : X} :
    x ∈ twoTorsionPreradical.{v} X ↔ (2 : ℤ) • x = 0 := by
  rw [twoTorsionPreradical_def, ModuleCat.mem_toModulePreradical_torsionPreradical_iff]
  exact iff_of_eq (congrArg (· = (0 : X)) (int_smul_eq_zsmul X.isModule 2 x))

/-- `twoTorsionPreradical` is idempotent (`twoTorsionPreradical * twoTorsionPreradical =
twoTorsionPreradical`). -/
@[simp, grind =] theorem twoTorsionPreradical_mul_self :
    twoTorsionPreradical.{v} * twoTorsionPreradical.{v} = twoTorsionPreradical.{v} :=
  ModuleCat.toModulePreradical_torsionPreradical_mul_self ℤ (2 : ℤ)

/-- On `ℤ`, the `2`-torsion preradical vanishes (`⊥`). -/
@[simp, grind =] theorem twoTorsionPreradical_int :
    twoTorsionPreradical.{0} (ModuleCat.of ℤ ℤ) = ⊥ :=
  ModuleCat.toModulePreradical_torsionPreradical_eq_bot_of_isDomain_ne_zero ℤ
    (by decide : (2 : ℤ) ≠ 0) (ModuleCat.of ℤ ℤ)

/-- On `ZMod 2`, the `2`-torsion preradical equals the whole module (`⊤`). -/
@[simp, grind =] theorem twoTorsionPreradical_zmod_two :
    twoTorsionPreradical.{0} (ModuleCat.of ℤ (ZMod 2)) = ⊤ := by
  ext (x : ZMod 2)
  rw [mem_twoTorsionPreradical_iff]
  simp only [Submodule.mem_top, iff_true]
  change (2 : ℤ) • x = (0 : ZMod 2)
  fin_cases x <;> decide

/-- On `ZMod 4`, the `2`-torsion preradical equals the proper nontrivial submodule
`Submodule.span ℤ {(2 : ZMod 4)}`. -/
theorem twoTorsionPreradical_zmod_four :
    twoTorsionPreradical.{0} (ModuleCat.of ℤ (ZMod 4)) =
      Submodule.span ℤ ({(2 : ZMod 4)} : Set (ZMod 4)) := by
  ext (x : ZMod 4)
  rw [mem_twoTorsionPreradical_iff, Submodule.mem_span_singleton]
  change (2 : ℤ) • x = (0 : ZMod 4) ↔ ∃ a : ℤ, a • (2 : ZMod 4) = x
  fin_cases x
  · exact ⟨fun _ ↦ ⟨0, zero_smul ℤ _⟩, fun _ ↦ by decide⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨k, hk⟩ ↦ ?_⟩
    have h2 : (2 : ℤ) • (k • (2 : ZMod 4)) = (2 : ℤ) • (1 : ZMod 4) := congrArg ((2 : ℤ) • ·) hk
    rw [← mul_smul, mul_comm, mul_smul] at h2
    have h0 : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
    rw [h0, smul_zero] at h2
    exact absurd h2.symm (by decide)
  · exact ⟨fun _ ↦ ⟨1, one_smul ℤ _⟩, fun _ ↦ by decide⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨k, hk⟩ ↦ ?_⟩
    have h2 : (2 : ℤ) • (k • (2 : ZMod 4)) = (2 : ℤ) • (3 : ZMod 4) := congrArg ((2 : ℤ) • ·) hk
    rw [← mul_smul, mul_comm, mul_smul] at h2
    have h0 : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
    rw [h0, smul_zero] at h2
    exact absurd h2.symm (by decide)

/-- On `ZMod 4`, `twoTorsionPreradical` is strictly between `⊥` and `⊤`. -/
theorem bot_lt_twoTorsionPreradical_zmod_four_lt_top :
    (⊥ : Submodule ℤ (ModuleCat.of ℤ (ZMod 4))) <
        twoTorsionPreradical.{0} (ModuleCat.of ℤ (ZMod 4)) ∧
      twoTorsionPreradical.{0} (ModuleCat.of ℤ (ZMod 4)) < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, lt_of_le_of_ne le_top fun h ↦ ?_⟩
  · have h2 : ((2 : ZMod 4) : ModuleCat.of ℤ (ZMod 4)) ∈
        twoTorsionPreradical.{0} (ModuleCat.of ℤ (ZMod 4)) := by
      rw [mem_twoTorsionPreradical_iff]
      change (2 : ℤ) • (2 : ZMod 4) = (0 : ZMod 4)
      decide
    rw [← h, Submodule.mem_bot] at h2
    exact absurd h2 (by decide)
  · have h1 : ((1 : ZMod 4) : ModuleCat.of ℤ (ZMod 4)) ∈
        (⊤ : Submodule ℤ (ModuleCat.of ℤ (ZMod 4))) := trivial
    rw [← h, mem_twoTorsionPreradical_iff] at h1
    change (2 : ℤ) • (1 : ZMod 4) = (0 : ZMod 4) at h1
    exact absurd h1 (by decide)

/-- Membership characterization for `(twoTorsionPreradical.colon twoTorsionPreradical) W`
as `(4 : ℤ) • x = 0`. -/
@[grind =] theorem mem_twoTorsionPreradical_colon_self_iff {W : ModuleCat.{v} ℤ} {x : W} :
    x ∈ (twoTorsionPreradical.{v}.colon twoTorsionPreradical.{v}) W ↔ (4 : ℤ) • x = 0 := by
  rw [twoTorsionPreradical_def, ModuleCat.toModulePreradical_torsionPreradical_colon,
    ModuleCat.mem_toModulePreradical_torsionPreradical_iff]
  rw [show (2 : ℤ) * 2 = 4 from rfl]
  exact iff_of_eq (congrArg (· = (0 : W)) (int_smul_eq_zsmul W.isModule 4 x))

/-- Carrier set formula `((twoTorsionPreradical.colon twoTorsionPreradical) W : Set W) =
{x : W | (4 : ℤ) • x = 0}` on any `ℤ`-module `W`. -/
theorem twoTorsionPreradical_colon_self_set (W : ModuleCat.{v} ℤ) :
    ((twoTorsionPreradical.{v}.colon twoTorsionPreradical.{v}) W : Set W) =
      {x : W | (4 : ℤ) • x = 0} := by
  ext x
  exact mem_twoTorsionPreradical_colon_self_iff

/-- Evaluating `twoTorsionPreradical.colon twoTorsionPreradical` on `ℤ` yields `⊥`. -/
@[grind =] theorem twoTorsionPreradical_colon_self_int :
    (twoTorsionPreradical.{0}.colon twoTorsionPreradical.{0}) (ModuleCat.of ℤ ℤ) = ⊥ := by
  rw [twoTorsionPreradical_def, ModuleCat.toModulePreradical_torsionPreradical_colon]
  exact ModuleCat.toModulePreradical_torsionPreradical_eq_bot_of_isDomain_ne_zero ℤ
    (by decide : (2 : ℤ) * 2 ≠ 0) (ModuleCat.of ℤ ℤ)

/-- On `ZMod 4`, the self-colon `twoTorsionPreradical.colon twoTorsionPreradical` evaluates to `⊤`.
-/
@[grind =] theorem twoTorsionPreradical_colon_self_zmod_four :
    (twoTorsionPreradical.{0}.colon twoTorsionPreradical.{0}) (ModuleCat.of ℤ (ZMod 4)) = ⊤ := by
  ext (x : ZMod 4)
  rw [mem_twoTorsionPreradical_colon_self_iff]
  simp only [Submodule.mem_top, iff_true]
  change (4 : ℤ) • x = (0 : ZMod 4)
  fin_cases x <;> decide

/-- `twoTorsionPreradical.{0}` is strictly smaller than its self-colon (not a radical). -/
theorem twoTorsionPreradical_lt_colon_self :
    twoTorsionPreradical.{0} < twoTorsionPreradical.{0}.colon twoTorsionPreradical.{0} := by
  refine lt_of_le_of_ne (ModuleCat.ModulePreradical.le_colon_left _ _) fun h ↦ ?_
  have h4 := congrArg (fun σ ↦ σ (ModuleCat.of ℤ (ZMod 4))) h
  rw [twoTorsionPreradical_colon_self_zmod_four] at h4
  exact bot_lt_twoTorsionPreradical_zmod_four_lt_top.2.ne h4

/-- Strict lattice inequality `⊥ < twoTorsionPreradical` in every universe `v`. -/
theorem bot_lt_twoTorsionPreradical :
    (⊥ : ModuleCat.ModulePreradical.{v, 0} ℤ) < twoTorsionPreradical.{v} := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  let X : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} (ZMod 2))
  have hx : (ULift.up (1 : ZMod 2) : X) ∈ twoTorsionPreradical.{v} X := by
    rw [mem_twoTorsionPreradical_iff]
    ext
    decide
  have hbot : (⊥ : Submodule ℤ X) = twoTorsionPreradical.{v} X := congrArg (fun σ ↦ σ X) h
  rw [← hbot, Submodule.mem_bot] at hx
  exact absurd (congrArg ULift.down hx) (by decide)

/-- Strict lattice inequality `twoTorsionPreradical < ⊤` in every universe `v`. -/
theorem twoTorsionPreradical_lt_top :
    twoTorsionPreradical.{v} < (⊤ : ModuleCat.ModulePreradical.{v, 0} ℤ) :=
  ModuleCat.toModulePreradical_torsionPreradical_lt_top.{v, 0} (by decide : (2 : ℤ) ≠ 0)

/-- In every universe `v`, `twoTorsionPreradical.{v}` is strictly smaller than its self-colon. -/
theorem twoTorsionPreradical_lt_colon_self_univ :
    twoTorsionPreradical.{v} < twoTorsionPreradical.{v}.colon twoTorsionPreradical.{v} := by
  refine lt_of_le_of_ne (ModuleCat.ModulePreradical.le_colon_left _ _) fun h ↦ ?_
  let W : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} (ZMod 4))
  have hx : (ULift.up (1 : ZMod 4) : W) ∈
      (twoTorsionPreradical.{v}.colon twoTorsionPreradical.{v}) W := by
    rw [mem_twoTorsionPreradical_colon_self_iff]
    ext
    decide
  have hW := congrArg (fun σ ↦ σ W) h
  rw [← hW, mem_twoTorsionPreradical_iff] at hx
  exact absurd (congrArg ULift.down hx) (by decide)

/-- In every universe `v`, `twoTorsionPreradical.{v}.colon twoTorsionPreradical.{v} < ⊤`. -/
theorem twoTorsionPreradical_colon_self_lt_top :
    twoTorsionPreradical.{v}.colon twoTorsionPreradical.{v} <
      (⊤ : ModuleCat.ModulePreradical.{v, 0} ℤ) := by
  rw [twoTorsionPreradical_def, ModuleCat.toModulePreradical_torsionPreradical_colon]
  exact ModuleCat.toModulePreradical_torsionPreradical_lt_top.{v, 0} (by decide : (2 : ℤ) * 2 ≠ 0)

/-- Strict four-level lattice chain `⊥ < 𝔱₂ < (𝔱₂ : 𝔱₂) < ⊤` on `ModuleCat.{v} ℤ`. -/
theorem twoTorsionPreradical_colon_strict_chain :
    (⊥ : ModuleCat.ModulePreradical.{v, 0} ℤ) < twoTorsionPreradical.{v} ∧
      twoTorsionPreradical.{v} < twoTorsionPreradical.{v}.colon twoTorsionPreradical.{v} ∧
      twoTorsionPreradical.{v}.colon twoTorsionPreradical.{v} <
        (⊤ : ModuleCat.ModulePreradical.{v, 0} ℤ) :=
  ⟨bot_lt_twoTorsionPreradical, twoTorsionPreradical_lt_colon_self_univ,
    twoTorsionPreradical_colon_self_lt_top⟩

end TwoTorsion

/-! ### Section 3: Concrete Evaluations and Separation Witnesses over `ℤ`, `ZMod 4`, and `ℚ` -/

section ConcreteWitnesses

private lemma lsmul_two_eq_zsmul {W : ModuleCat.{v} ℤ} (w : W) :
    LinearMap.lsmul ℤ W (2 : ℤ) w = (2 : ℤ) • w := by
  have h1 : LinearMap.lsmul ℤ W (2 : ℤ) w = w + w := by
    rw [show (2 : ℤ) = 1 + 1 from rfl, map_add, LinearMap.add_apply, LinearMap.lsmul_apply,
      W.isModule.one_smul w]
  exact h1.trans (two_zsmul w).symm

/-- The submodule `2ℤ ≤ ℤ` in `ModuleCat.{0} ℤ` generated by `(2 : ℤ)`. -/
def twoIntSubmodule : Submodule ℤ (ModuleCat.of ℤ ℤ) :=
  Submodule.span ℤ ({(2 : ℤ)} : Set (ModuleCat.of ℤ ℤ))

/-- Definitional formula for `twoIntSubmodule`. -/
lemma twoIntSubmodule_def :
    twoIntSubmodule = Submodule.span ℤ ({(2 : ℤ)} : Set (ModuleCat.of ℤ ℤ)) := by
  rfl

/-- Membership characterization for `twoIntSubmodule`. -/
@[simp, grind =] theorem mem_twoIntSubmodule_iff {n : ModuleCat.of ℤ ℤ} :
    n ∈ twoIntSubmodule ↔ ∃ k : ℤ, k * 2 = n :=
  Submodule.mem_span_singleton

/-- `twoIntSubmodule` coincides with `LinearMap.range (LinearMap.lsmul ℤ (ModuleCat.of ℤ ℤ) 2)`.
-/
theorem twoIntSubmodule_eq_range_lsmul :
    twoIntSubmodule = LinearMap.range (LinearMap.lsmul ℤ (ModuleCat.of ℤ ℤ) (2 : ℤ)) := by
  ext (n : ℤ)
  rw [mem_twoIntSubmodule_iff, LinearMap.mem_range]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [lsmul_two_eq_zsmul]
    change (2 : ℤ) * k = n
    omega
  · rw [lsmul_two_eq_zsmul] at hk
    change (2 : ℤ) * k = n at hk
    omega

/-- On every abelian group `W`, `alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule W = 2W`. -/
@[grind =] theorem alphaPreradical_twoIntSubmodule_apply (W : ModuleCat.{0} ℤ) :
    ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule W =
      LinearMap.range (LinearMap.lsmul ℤ W (2 : ℤ)) := by
  rw [ModuleCat.alphaPreradical_apply]
  refine le_antisymm (ModuleCat.alphaSubmodule_le_iff.mpr fun f ↦ ?_) ?_
  · rintro _ ⟨n, hn, rfl⟩
    rcases mem_twoIntSubmodule_iff.mp hn with ⟨k, rfl⟩
    refine ⟨f k, ?_⟩
    rw [lsmul_two_eq_zsmul, ← map_zsmul]
    exact congrArg f (by change (2 : ℤ) * k = k * 2; ring)
  · rintro _ ⟨y, rfl⟩
    let f : ModuleCat.of ℤ ℤ →ₗ[ℤ] W := LinearMap.toSpanSingleton ℤ W y
    have h2 : ((2 : ℤ) : ModuleCat.of ℤ ℤ) ∈ twoIntSubmodule :=
      mem_twoIntSubmodule_iff.mpr ⟨1, one_mul 2⟩
    have hf2 : f ((2 : ℤ) : ModuleCat.of ℤ ℤ) = LinearMap.lsmul ℤ W (2 : ℤ) y := rfl
    rw [← hf2]
    exact ModuleCat.apply_mem_alphaSubmodule f h2

/-- Membership characterization for `alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule W`. -/
@[grind =] theorem mem_alphaPreradical_twoIntSubmodule_iff {W : ModuleCat.{0} ℤ} {w : W} :
    w ∈ ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule W ↔
      ∃ y : W, (2 : ℤ) • y = w := by
  rw [alphaPreradical_twoIntSubmodule_apply, LinearMap.mem_range]
  exact exists_congr fun y ↦ by rw [lsmul_two_eq_zsmul]

/-- Evaluating `alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule` on `ℤ` yields `2ℤ`. -/
@[grind =] theorem alphaPreradical_twoIntSubmodule_int :
    ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule (ModuleCat.of ℤ ℤ) =
      twoIntSubmodule := by
  rw [alphaPreradical_twoIntSubmodule_apply, twoIntSubmodule_eq_range_lsmul]

/-- Evaluating `alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule` on `ZMod 2` yields `⊥`. -/
@[grind =] theorem alphaPreradical_twoIntSubmodule_zmod_two :
    ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule (ModuleCat.of ℤ (ZMod 2)) =
      ⊥ := by
  ext (x : ZMod 2)
  rw [mem_alphaPreradical_twoIntSubmodule_iff, Submodule.mem_bot]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨0, by rw [hx, smul_zero]⟩⟩
  rw [← hy]
  fin_cases y <;> decide

/-- Evaluating `alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule` on `ℚ` yields `⊤`. -/
@[grind =] theorem alphaPreradical_twoIntSubmodule_rat :
    ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule (ModuleCat.of ℤ ℚ) = ⊤ := by
  ext (q : ℚ)
  rw [mem_alphaPreradical_twoIntSubmodule_iff]
  simp only [Submodule.mem_top, iff_true]
  refine ⟨q / 2, ?_⟩
  change (2 : ℤ) • (q / 2) = q
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- Evaluating `omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule` on `ℤ` yields `2ℤ`. -/
@[grind =] theorem omegaPreradical_twoIntSubmodule_int :
    ModuleCat.omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule (ModuleCat.of ℤ ℤ) =
      twoIntSubmodule := by
  let σ := ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule
  have hσ : σ (ModuleCat.of ℤ ℤ) = twoIntSubmodule := alphaPreradical_twoIntSubmodule_int
  rw [← hσ]
  exact ModuleCat.omegaPreradical_self_apply σ (ModuleCat.of ℤ ℤ)

/-- Evaluating `omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule` on `ZMod 2` yields `⊤`. -/
@[grind =] theorem omegaPreradical_twoIntSubmodule_zmod_two :
    ModuleCat.omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule (ModuleCat.of ℤ (ZMod 2)) =
      ⊤ := by
  ext (x : ZMod 2)
  rw [ModuleCat.omegaPreradical_apply, ModuleCat.mem_omegaSubmodule_iff]
  simp only [Submodule.mem_top, iff_true]
  intro f
  have hx : (2 : ℤ) • x = 0 := by fin_cases x <;> decide
  have hf : (2 : ℤ) * (f x : ℤ) = 0 := by
    change (2 : ℤ) • f x = 0
    rw [← f.map_smul, hx, map_zero]
  have h0 : (f x : ℤ) = 0 := by omega
  rw [h0]
  exact zero_mem twoIntSubmodule

private lemma linearMap_rat_to_int_eq_zero (g : ModuleCat.of ℤ ℚ →ₗ[ℤ] ModuleCat.of ℤ ℤ)
    (q : ModuleCat.of ℤ ℚ) : g q = 0 := by
  by_contra hm
  let m : ℤ := g q
  let n : ℕ := m.natAbs + 1
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m.natAbs)
  have hdiv : (n : ℤ) • ((q : ℚ) / (n : ℚ)) = (q : ℚ) := by
    rw [zsmul_eq_mul, Int.cast_natCast]
    exact mul_div_cancel₀ (q : ℚ) hn_ne
  let r : ModuleCat.of ℤ ℚ := (q : ℚ) / (n : ℚ)
  have hmul : m = (n : ℤ) * (g r : ℤ) := by
    change g q = (n : ℤ) • g r
    rw [← g.map_smul]
    exact congrArg g hdiv.symm
  have hgr_ne : (g r : ℤ) ≠ 0 := fun h0 ↦ hm (by change m = 0; rw [hmul, h0, mul_zero])
  have habs : m.natAbs = n * (g r : ℤ).natAbs := by
    have h := congrArg Int.natAbs hmul
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hle : n * 1 ≤ n * (g r : ℤ).natAbs := Nat.mul_le_mul_left n (Int.natAbs_pos.mpr hgr_ne)
  omega

/-- Evaluating `omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule` on `ℚ` yields `⊤`. -/
@[grind =] theorem omegaPreradical_twoIntSubmodule_rat :
    ModuleCat.omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule (ModuleCat.of ℤ ℚ) = ⊤ := by
  ext (q : ℚ)
  rw [ModuleCat.omegaPreradical_apply, ModuleCat.mem_omegaSubmodule_iff]
  simp only [Submodule.mem_top, iff_true]
  intro g
  rw [linearMap_rat_to_int_eq_zero g q]
  exact zero_mem twoIntSubmodule

/-- Strict inequality `⊥ < alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule`. -/
theorem bot_lt_alphaPreradical_twoIntSubmodule :
    (⊥ : ModuleCat.ModulePreradical.{0, 0} ℤ) <
      ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hZ := congrArg (fun σ ↦ σ (ModuleCat.of ℤ ℤ)) h
  rw [ModuleCat.ModulePreradical.bot_apply, alphaPreradical_twoIntSubmodule_int] at hZ
  have h2 : ((2 : ℤ) : ModuleCat.of ℤ ℤ) ∈ twoIntSubmodule :=
    mem_twoIntSubmodule_iff.mpr ⟨1, one_mul 2⟩
  rw [← hZ, Submodule.mem_bot] at h2
  exact absurd h2 (by decide)

/-- Strict inequality `α_{2ℤ}^ℤ < ω_{2ℤ}^ℤ` in `ModuleCat.ModulePreradical.{0, 0} ℤ`. -/
theorem alphaPreradical_twoIntSubmodule_lt_omegaPreradical :
    ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule <
      ModuleCat.omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule := by
  refine lt_of_le_of_ne
    (ModuleCat.le_omegaPreradical_iff.mpr alphaPreradical_twoIntSubmodule_int.le) fun h ↦ ?_
  have h2 := congrArg (fun σ ↦ σ (ModuleCat.of ℤ (ZMod 2))) h
  rw [alphaPreradical_twoIntSubmodule_zmod_two, omegaPreradical_twoIntSubmodule_zmod_two] at h2
  have h1 : ((1 : ZMod 2) : ModuleCat.of ℤ (ZMod 2)) ∈
      (⊤ : Submodule ℤ (ModuleCat.of ℤ (ZMod 2))) := trivial
  rw [← h2, Submodule.mem_bot] at h1
  exact absurd h1 (by decide)

/-- Strict inequality `omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule < ⊤`. -/
theorem omegaPreradical_twoIntSubmodule_lt_top :
    ModuleCat.omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule <
      (⊤ : ModuleCat.ModulePreradical.{0, 0} ℤ) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hZ := congrArg (fun σ ↦ σ (ModuleCat.of ℤ ℤ)) h
  rw [omegaPreradical_twoIntSubmodule_int, ModuleCat.ModulePreradical.top_apply] at hZ
  have h1 : ((1 : ℤ) : ModuleCat.of ℤ ℤ) ∈ (⊤ : Submodule ℤ (ModuleCat.of ℤ ℤ)) := trivial
  rw [← hZ, mem_twoIntSubmodule_iff] at h1
  rcases h1 with ⟨k, hk⟩
  change k * 2 = (1 : ℤ) at hk
  omega

/-- Strict four-level lattice chain `⊥ < α_{2ℤ}^ℤ < ω_{2ℤ}^ℤ < ⊤` in
`ModuleCat.ModulePreradical.{0, 0} ℤ`. -/
theorem alpha_omega_twoIntSubmodule_strict_chain :
    (⊥ : ModuleCat.ModulePreradical.{0, 0} ℤ) <
        ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule ∧
      ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule <
        ModuleCat.omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule ∧
      ModuleCat.omegaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule <
        (⊤ : ModuleCat.ModulePreradical.{0, 0} ℤ) :=
  ⟨bot_lt_alphaPreradical_twoIntSubmodule, alphaPreradical_twoIntSubmodule_lt_omegaPreradical,
    omegaPreradical_twoIntSubmodule_lt_top⟩

/-- Direct-sum / product evaluation of `twoTorsionPreradical` on `ZMod 4 × ZMod 2`. -/
theorem twoTorsionPreradical_zmod_four_prod_zmod_two :
    twoTorsionPreradical.{0} (ModuleCat.of ℤ (ZMod 4 × ZMod 2)) =
      (Submodule.span ℤ ({(2 : ZMod 4)} : Set (ZMod 4))).prod ⊤ := by
  rw [ModuleCat.ModulePreradical.prod_eq, twoTorsionPreradical_zmod_four,
    twoTorsionPreradical_zmod_two]

/-- Direct-sum evaluation of `twoTorsionPreradical` on `⨁ b : Bool, ZMod (cond b 2 4)`. -/
theorem mem_twoTorsionPreradical_directSum_zmod_four_two_iff
    (x : ⨁ b : Bool, ZMod (cond b 2 4)) :
    x ∈ twoTorsionPreradical.{0} (ModuleCat.of ℤ (⨁ b : Bool, ZMod (cond b 2 4))) ↔
      x false ∈ Submodule.span ℤ ({(2 : ZMod 4)} : Set (ZMod 4)) := by
  rw [ModuleCat.ModulePreradical.mem_directSum_iff.{0, 0, 0}, Bool.forall_bool]
  change (x false ∈ twoTorsionPreradical.{0} (ModuleCat.of ℤ (ZMod 4)) ∧
    x true ∈ twoTorsionPreradical.{0} (ModuleCat.of ℤ (ZMod 2))) ↔ _
  rw [twoTorsionPreradical_zmod_four, twoTorsionPreradical_zmod_two]
  simp

/-- Over `ZMod 4`, `(ModuleCat.torsionPreradical.{v, 0} (ZMod 4) 2).toModulePreradical` satisfies
`⊥ < t_2 < (t_2 : t_2) = ⊤`. -/
theorem torsionPreradical_zmod_four_two_chain :
    let t₂ := (ModuleCat.torsionPreradical.{v, 0} (ZMod 4) 2).toModulePreradical
    (⊥ : ModuleCat.ModulePreradical.{v, 0} (ZMod 4)) < t₂ ∧
      t₂ < t₂.colon t₂ ∧
      t₂.colon t₂ = ⊤ := by
  intro t₂
  have hcol : t₂.colon t₂ = ⊤ := by
    change (ModuleCat.torsionPreradical.{v, 0} (ZMod 4) 2).toModulePreradical.colon
        (ModuleCat.torsionPreradical.{v, 0} (ZMod 4) 2).toModulePreradical = ⊤
    rw [ModuleCat.toModulePreradical_torsionPreradical_colon,
      show ((2 : ZMod 4) * 2) = 0 by decide,
      ModuleCat.toModulePreradical_torsionPreradical_zero]
  have hne : t₂ ≠ ⊥ :=
    ModuleCat.toModulePreradical_torsionPreradical_ne_bot.{v, 0} (A := ZMod 4) (r := 2)
      (by decide) (by decide)
  have hlt :=
    ModuleCat.bot_lt_toModulePreradical_torsionPreradical_lt_colon.{v, 0} (A := ZMod 4) (r := 2)
      (by decide) (by decide)
  exact ⟨lt_of_le_of_ne bot_le hne.symm, hlt.2, hcol⟩

/-- Over `ℚ`, multiplication by `2` is injective on every vector space `V`, so `t_2 = ⊥`. -/
theorem torsionPreradical_rat_two :
    (ModuleCat.torsionPreradical.{v, 0} ℚ 2).toModulePreradical = ⊥ := by
  ext V v
  rw [ModuleCat.mem_toModulePreradical_torsionPreradical_iff,
    ModuleCat.ModulePreradical.bot_apply, Submodule.mem_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  calc v = ((2⁻¹ : ℚ) * 2) • v := by norm_num
    _ = (2⁻¹ : ℚ) • (2 : ℚ) • v := mul_smul (2⁻¹ : ℚ) 2 v
    _ = 0 := by rw [h, smul_zero]

/-- Over `ℚ`, multiplication by `2` is surjective on every vector space `V`, so `(2 : ℚ) • ⊤ = ⊤`
and `(ModuleCat.imagePreradical.{v, 0} ℚ 2).toModulePreradical = ⊤`. -/
theorem two_smul_top_rat (V : ModuleCat.{v} ℚ) :
    (2 : ℚ) • (⊤ : Submodule ℚ V) = ⊤ ∧
      (ModuleCat.imagePreradical.{v, 0} ℚ 2).toModulePreradical = ⊤ := by
  have htop : (ModuleCat.imagePreradical.{v, 0} ℚ 2).toModulePreradical = ⊤ :=
    ModuleCat.toModulePreradical_imagePreradical_eq_top_of_divisionRing_ne_zero ℚ
      (by norm_num : (2 : ℚ) ≠ 0)
  refine ⟨?_, htop⟩
  rw [← ModuleCat.imageSubmodule_eq_smul_top,
    ← ModuleCat.toModulePreradical_imagePreradical_apply, htop,
    ModuleCat.ModulePreradical.top_apply]

end ConcreteWitnesses

end Papers.arxiv_2012_02886
