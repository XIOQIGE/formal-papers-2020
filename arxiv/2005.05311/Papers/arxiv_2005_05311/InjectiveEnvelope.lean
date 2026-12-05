module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Fujii, "Completeness and
   injectivity", arXiv:2005.05311, https://arxiv.org/abs/2005.05311v1, DOI:
   https://doi.org/10.1016/j.topol.2020.107503. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Formal Theory of Injective Envelopes

Given an arbitrary category `X` and a class of morphisms `H : CategoryTheory.MorphismProperty X`
(whose elements are called embeddings), this module formalizes `H`-injective objects,
`H`-essential embeddings, and `H`-injective envelopes under standard Lean axioms, together with
their fundamental categorical properties:

- uniqueness of injective envelopes up to isomorphism;
- closure of `H`-injective objects under isomorphism and characterization of `H`-injective objects
  as those whose injective envelope morphism is an isomorphism;
- extremality of an injective envelope with respect to essential embeddings out of the source and
  embeddings into injective objects.

## Main declarations

- `Papers.arxiv_2005_05311.IsHInjective`: injectivity of an object with respect to morphisms in
  `H`.
- `Papers.arxiv_2005_05311.IsEssential`: essentialness of an embedding in `H`.
- `Papers.arxiv_2005_05311.IsInjectiveEnvelope`: an injective envelope `(D, f)` of an object
  `C`.
- `Papers.arxiv_2005_05311.IsEssential.comp` and
  `Papers.arxiv_2005_05311.isEssential_of_isIso`: closure of essential embeddings under
  composition and inclusion of isomorphisms.
- `Papers.arxiv_2005_05311.IsEssential.isIso_of_comp_eq` and
  `Papers.arxiv_2005_05311.inj_hull_uniqueness`: uniqueness of injective envelopes up to
  isomorphism.
- `Papers.arxiv_2005_05311.IsHInjective.of_iso` and
  `Papers.arxiv_2005_05311.cor_inj_env_iso`: isomorphism invariance of injectivity and the
  isomorphism criterion for injective envelopes.
- `Papers.arxiv_2005_05311.inj_env_property_essential` and
  `Papers.arxiv_2005_05311.inj_env_property_injective`: extremality properties of injective
  envelopes.

## Source correspondence

Formalizes Section 5 of Soichiro Fujii, *Completeness and
injectivity*, `arXiv:2005.05311v1`:

-  → `IsHInjective`, `IsEssential`, `IsInjectiveEnvelope`
-  → `IsEssential.isIso_of_comp_eq`, `inj_hull_uniqueness`
-  → `IsHInjective.of_iso`, `cor_inj_env_iso`
-  → `inj_env_property_essential`, `inj_env_property_injective`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_05311

universe v u

open CategoryTheory

variable {X : Type u} [Category.{v} X]

/-! ### Injectivity, Essential Embeddings, and Injective Envelopes -/

/-- An object `E` of `X` is `H`-injective if every morphism `f : C ⟶ E` extends along every
embedding `i : C ⟶ D` in `H` to some morphism `g : D ⟶ E` with `i ≫ g = f`. -/
def IsHInjective (H : MorphismProperty X) (E : X) : Prop :=
  ∀ {C D : X} (f : C ⟶ E) (i : C ⟶ D), H i → ∃ g : D ⟶ E, i ≫ g = f

theorem isHInjective_def (H : MorphismProperty X) (E : X) :
    IsHInjective H E ↔ ∀ {C D : X} (f : C ⟶ E) (i : C ⟶ D), H i → ∃ g : D ⟶ E, i ≫ g = f :=
  Iff.rfl

@[simp, grind =]
theorem isHInjective_iff (H : MorphismProperty X) (E : X) :
    IsHInjective H E ↔ ∀ {C D : X} (f : C ⟶ E) (i : C ⟶ D), H i → ∃ g : D ⟶ E, i ≫ g = f :=
  Iff.rfl

/-- Extension property of an `H`-injective object along an embedding in `H`. -/
theorem IsHInjective.exists_extension {H : MorphismProperty X} {E : X} (hE : IsHInjective H E)
    {C D : X} (f : C ⟶ E) (i : C ⟶ D) (hi : H i) :
    ∃ g : D ⟶ E, i ≫ g = f :=
  hE f i hi

/-- A morphism `f : C ⟶ D` in `X` is an `H`-essential embedding if `H f` holds and for every
morphism `g : D ⟶ E`, `H (f ≫ g)` implies `H g`. -/
def IsEssential (H : MorphismProperty X) {C D : X} (f : C ⟶ D) : Prop :=
  H f ∧ ∀ {E : X} (g : D ⟶ E), H (f ≫ g) → H g

theorem isEssential_def (H : MorphismProperty X) {C D : X} (f : C ⟶ D) :
    IsEssential H f ↔ H f ∧ ∀ {E : X} (g : D ⟶ E), H (f ≫ g) → H g :=
  Iff.rfl

@[simp, grind =]
theorem isEssential_iff (H : MorphismProperty X) {C D : X} (f : C ⟶ D) :
    IsEssential H f ↔ H f ∧ ∀ {E : X} (g : D ⟶ E), H (f ≫ g) → H g :=
  Iff.rfl

/-- An `H`-essential embedding lies in `H`. -/
theorem IsEssential.mem {H : MorphismProperty X} {C D : X} {f : C ⟶ D} (hf : IsEssential H f) :
    H f :=
  hf.1

/-- Right cancellation into `H` for an `H`-essential embedding. -/
theorem IsEssential.of_comp {H : MorphismProperty X} {C D : X} {f : C ⟶ D}
    (hf : IsEssential H f) {E : X} (g : D ⟶ E) (hfg : H (f ≫ g)) :
    H g :=
  hf.2 g hfg

/-- An `H`-injective envelope of an object `C` consists of an `H`-injective object `D` and an
`H`-essential embedding `f : C ⟶ D`. -/
def IsInjectiveEnvelope (H : MorphismProperty X) (C D : X) (f : C ⟶ D) : Prop :=
  IsHInjective H D ∧ IsEssential H f

theorem isInjectiveEnvelope_def (H : MorphismProperty X) (C D : X) (f : C ⟶ D) :
    IsInjectiveEnvelope H C D f ↔ IsHInjective H D ∧ IsEssential H f :=
  Iff.rfl

@[simp, grind =]
theorem isInjectiveEnvelope_iff (H : MorphismProperty X) (C D : X) (f : C ⟶ D) :
    IsInjectiveEnvelope H C D f ↔ IsHInjective H D ∧ IsEssential H f :=
  Iff.rfl

/-- The target object of an `H`-injective envelope is `H`-injective. -/
theorem IsInjectiveEnvelope.isHInjective {H : MorphismProperty X} {C D : X} {f : C ⟶ D}
    (hf : IsInjectiveEnvelope H C D f) :
    IsHInjective H D :=
  hf.1

/-- The morphism of an `H`-injective envelope is an `H`-essential embedding. -/
theorem IsInjectiveEnvelope.isEssential {H : MorphismProperty X} {C D : X} {f : C ⟶ D}
    (hf : IsInjectiveEnvelope H C D f) :
    IsEssential H f :=
  hf.2

/-! ### Closure Properties of Essential Embeddings -/

/-- The composite of two `H`-essential embeddings is `H`-essential whenever `H (f ≫ g)` holds. -/
theorem IsEssential.comp_of_mem {H : MorphismProperty X} {C D E : X}
    {f : C ⟶ D} {g : D ⟶ E} (hf : IsEssential H f) (hg : IsEssential H g)
    (hfg : H (f ≫ g)) :
    IsEssential H (f ≫ g) := by
  refine ⟨hfg, fun {F} k hfgk ↦ ?_⟩
  rw [Category.assoc] at hfgk
  exact hg.2 k (hf.2 (g ≫ k) hfgk)

/-- The composite of two `H`-essential embeddings is `H`-essential whenever `H` is stable under
composition. -/
theorem IsEssential.comp {H : MorphismProperty X} [H.IsStableUnderComposition] {C D E : X}
    {f : C ⟶ D} {g : D ⟶ E} (hf : IsEssential H f) (hg : IsEssential H g) :
    IsEssential H (f ≫ g) :=
  hf.comp_of_mem hg (H.comp_mem f g hf.1 hg.1)

/-- The identity morphism on any object is `H`-essential whenever `H` contains identities. -/
theorem isEssential_id (H : MorphismProperty X) [H.ContainsIdentities] (C : X) :
    IsEssential H (𝟙 C) := by
  refine ⟨H.id_mem C, fun g hg ↦ ?_⟩
  rwa [Category.id_comp] at hg

/-- Every isomorphism in `X` is `H`-essential whenever `H` contains identities and respects
isomorphisms. -/
theorem isEssential_of_isIso (H : MorphismProperty X) [H.ContainsIdentities]
    [H.RespectsIso] {C D : X} (f : C ⟶ D) [IsIso f] :
    IsEssential H f := by
  refine ⟨H.of_isIso f, fun {E} g hfg ↦ ?_⟩
  have hinv : H (inv f ≫ (f ≫ g)) :=
    MorphismProperty.RespectsIso.precomp H (inv f) (f ≫ g) hfg
  rwa [IsIso.inv_hom_id_assoc] at hinv

/-- The forward morphism of an isomorphism `e : C ≅ D` is `H`-essential whenever `H` contains
identities and respects isomorphisms. -/
theorem isEssential_of_iso (H : MorphismProperty X) [H.ContainsIdentities]
    [H.RespectsIso] {C D : X} (e : C ≅ D) :
    IsEssential H e.hom :=
  isEssential_of_isIso H e.hom

/-! ### Uniqueness of Injective Envelopes -/

/-- Any morphism `g : D ⟶ D'` commuting with two injective envelopes `(D, f)` and `(D', f')`
of `C` admits a retraction `h : D' ⟶ D` with `g ≫ h = 𝟙 D`. -/
private lemma exists_retraction_of_comp_eq {H : MorphismProperty X} {C D D' : X}
    {f : C ⟶ D} {f' : C ⟶ D'} (hf : IsInjectiveEnvelope H C D f)
    (hf' : IsInjectiveEnvelope H C D' f') {g : D ⟶ D'} (hfg : f ≫ g = f') :
    ∃ h : D' ⟶ D, g ≫ h = 𝟙 D := by
  have hg : H g := hf.2.2 g (hfg.symm ▸ hf'.2.1)
  exact hf.1 (𝟙 D) g hg

/-- Any morphism `g : D ⟶ D'` between two `H`-injective envelopes `(D, f)` and `(D', f')` of `C`
satisfying `f ≫ g = f'` is an isomorphism. -/
theorem IsEssential.isIso_of_comp_eq {H : MorphismProperty X} {C D D' : X}
    {f : C ⟶ D} {f' : C ⟶ D'} (hf : IsInjectiveEnvelope H C D f)
    (hf' : IsInjectiveEnvelope H C D' f') {g : D ⟶ D'} (hfg : f ≫ g = f') :
    IsIso g := by
  obtain ⟨h, hgh⟩ := exists_retraction_of_comp_eq hf hf' hfg
  have hfh : f' ≫ h = f := by
    rw [← hfg, Category.assoc, hgh, Category.comp_id]
  obtain ⟨k, hhk⟩ := exists_retraction_of_comp_eq hf' hf hfh
  have hgk : g = k := by
    calc
      g = g ≫ 𝟙 D' := (Category.comp_id g).symm
      _ = g ≫ (h ≫ k) := by rw [hhk]
      _ = (g ≫ h) ≫ k := (Category.assoc g h k).symm
      _ = 𝟙 D ≫ k := by rw [hgh]
      _ = k := Category.id_comp k
  refine ⟨⟨h, hgh, ?_⟩⟩
  rwa [hgk]

/-- Any two `H`-injective envelopes `(D, f)` and `(D', f')` of an object `C` are isomorphic via
an isomorphism `g : D ≅ D'` satisfying `f ≫ g.hom = f'`. -/
theorem inj_hull_uniqueness {H : MorphismProperty X} {C D D' : X}
    {f : C ⟶ D} {f' : C ⟶ D'} (hf : IsInjectiveEnvelope H C D f)
    (hf' : IsInjectiveEnvelope H C D' f') :
    ∃ g : D ≅ D', f ≫ g.hom = f' := by
  obtain ⟨g, hfg⟩ := hf'.1 f' f hf.2.1
  have : IsIso g := IsEssential.isIso_of_comp_eq hf hf' hfg
  exact ⟨asIso g, hfg⟩

/-! ### Isomorphism Invariance and Extremality Properties -/

/-- The property of being `H`-injective is closed under isomorphism. -/
theorem IsHInjective.of_iso {H : MorphismProperty X} {D D' : X}
    (hD : IsHInjective H D) (e : D ≅ D') :
    IsHInjective H D' := by
  intro C₀ D₀ f i hi
  obtain ⟨g, hg⟩ := hD (f ≫ e.inv) i hi
  refine ⟨g ≫ e.hom, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- When `H` contains all identities and `(D, f)` is an `H`-injective envelope of `C`, the
object `C` is `H`-injective if and only if `f` is an isomorphism. -/
theorem cor_inj_env_iso {H : MorphismProperty X} [H.ContainsIdentities] {C D : X}
    {f : C ⟶ D} (hf : IsInjectiveEnvelope H C D f) :
    IsHInjective H C ↔ IsIso f := by
  constructor
  · intro hC
    have hid : IsInjectiveEnvelope H C C (𝟙 C) := ⟨hC, isEssential_id H C⟩
    obtain ⟨g, hgf⟩ := inj_hull_uniqueness hid hf
    rw [Category.id_comp] at hgf
    rw [← hgf]
    infer_instance
  · intro h_iso
    exact IsHInjective.of_iso hf.1 (asIso f).symm

/-- Let `(E, g)` be an `H`-injective envelope of `C`. For any `H`-essential embedding
`f : C ⟶ D`, there exists an embedding `i : D ⟶ E` in `H` such that `f ≫ i = g`. -/
theorem inj_env_property_essential {H : MorphismProperty X} {C E : X} {g : C ⟶ E}
    (hg : IsInjectiveEnvelope H C E g) {D : X} (f : C ⟶ D) (hf : IsEssential H f) :
    ∃ i : D ⟶ E, H i ∧ f ≫ i = g := by
  obtain ⟨i, hfi⟩ := hg.1 g f hf.1
  exact ⟨i, hf.2 i (hfi.symm ▸ hg.2.1), hfi⟩

/-- Let `(E, g)` be an `H`-injective envelope of `C`. For any embedding `h : C ⟶ F` in `H`
into an `H`-injective object `F`, there exists an embedding `k : E ⟶ F` in `H` such that
`g ≫ k = h`. -/
theorem inj_env_property_injective {H : MorphismProperty X} {C E : X} {g : C ⟶ E}
    (hg : IsInjectiveEnvelope H C E g) {F : X} (hF : IsHInjective H F)
    (h : C ⟶ F) (hh : H h) :
    ∃ k : E ⟶ F, H k ∧ g ≫ k = h := by
  obtain ⟨k, hgk⟩ := hF h g hg.2.1
  exact ⟨k, hg.2.2 k (hgk.symm ▸ hh), hgk⟩

/-! ### Benchmark Checks on Isomorphisms -/

/-- When `H` is the class of isomorphisms, every object `E` of `X` is `H`-injective. -/
theorem isHInjective_isomorphisms (E : X) :
    IsHInjective (MorphismProperty.isomorphisms X) E := by
  intro C D f i hi
  have : IsIso i := hi
  refine ⟨inv i ≫ f, ?_⟩
  rw [IsIso.hom_inv_id_assoc]

/-- When `H` is the class of isomorphisms, `(C, 𝟙 C)` is an `H`-injective envelope of `C`. -/
theorem isInjectiveEnvelope_id_isomorphisms (C : X) :
    IsInjectiveEnvelope (MorphismProperty.isomorphisms X) C C (𝟙 C) :=
  ⟨isHInjective_isomorphisms C, isEssential_id (MorphismProperty.isomorphisms X) C⟩

end Papers.arxiv_2005_05311
