module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrej Zarikian, "A Generalization of
   Whyburn's Theorem, and Aperiodicity for Abelian C*-Inclusions", arXiv:2011.13460,
   https://arxiv.org/abs/2011.13460v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.InjectiveEnvelope
public import Papers.arxiv_2011_13460.GeneralizedWhyburn
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Pseudo-Expectations, Extension Properties, and Abelian $C^*$-Inclusions

This module formalizes pure state extension properties, Pitts's pseudo-expectations into Hamana's
injective envelope, the Gelfand–Naimark dictionary for unital abelian $C^*$-inclusions, the
Pitts–Zarikian topological characterization of unique pseudo-expectations, the split-interval
$C^*$-inclusion counterexample, and the separable abelian equivalence between the almost extension
property and unique pseudo-expectations under standard Lean axioms:

1. **Pure and almost extension properties**: weak-$*$ continuous restriction (`restrictWeakDual`),
   unique pure state extension (`HasUniquePureStateExtension`), existence of pure state extensions
   (`exists_pureState_extension_of_injective`), the pure and almost extension properties
   (`HasPureExtensionProperty`, `HasAlmostExtensionProperty`), and $\mathrm{PEP} \implies
   \mathrm{AEP}$ (`HasPureExtensionProperty.hasAlmostExtensionProperty`).
2. **Pseudo-expectations and conditional expectations**: completely positive extensions
   $\theta : \mathcal{B} \to_{\mathrm{CP}} I(\mathcal{A})$ fixing $\mathcal{A}$
   (`PseudoExpectation`) with $\mathcal{A}$-bimodule multiplicativity, existence for injective
   inclusions (`nonempty_pseudoExpectation`), injective embedding of conditional expectations
   (`conditionalExpectationToPseudoExpectation`), uniqueness (`HasUniquePseudoExpectation`), and
   at-most-one conditional expectation (`subsingleton_conditionalExpectation`).
3. **Abelian Gelfand–Naimark dictionary and Pitts–Zarikian characterization**: surjectivity of
   character-space pullback (`surjective_compContinuousMap_of_injective`), singleton-fiber density
   characterization of AEP (`hasAlmostExtensionProperty_iff_dense_singleton_fibers`), Gleason
   lift $*$-homomorphisms (`gleasonLiftStarAlgHom`), and minimal-surjecting-set characterization
   of unique pseudo-expectations together with $*$-homomorphism upgrade and kernel description
   (`hasUniquePseudoExpectation_iff_existsUnique_minimal`,
   `exists_unique_pseudoExpectation_starAlgHom`).
4. **Abelian implication chain, split-interval counterexample, and separable equivalence**:
   $\mathrm{AEP} \implies \exists!\,\mathrm{PsExp}$ for abelian inclusions
   (`HasAlmostExtensionProperty.hasUniquePseudoExpectation`), the split-interval counterexample
   (`splitIntervalInclusion`), metrizability vs. separability of $C(Y, \mathbb{C})$
   (`compact_t2_separableSpace_continuousMap_iff_metrizableSpace`), and $\mathrm{AEP} \iff
   \exists!\,\mathrm{PsExp}$ for separable abelian $C^*$-inclusions
   (`hasAlmostExtensionProperty_iff_hasUniquePseudoExpectation_of_separable`).

## Main declarations

All declarations belong to `namespace Papers.arxiv_2011_13460`:

- `restrictWeakDual`, `HasUniquePureStateExtension`, `HasPureExtensionProperty`,
  `HasAlmostExtensionProperty`, `exists_pureState_extension_of_injective`
- `PseudoExpectation`, `nonempty_pseudoExpectation`,
  `conditionalExpectationToPseudoExpectation`, `HasUniquePseudoExpectation`
- `surjective_compContinuousMap_of_injective`,
  `hasAlmostExtensionProperty_iff_dense_singleton_fibers`, `gleasonLiftStarAlgHom`,
  `hasUniquePseudoExpectation_iff_existsUnique_minimal`,
  `exists_unique_pseudoExpectation_starAlgHom`
- `HasAlmostExtensionProperty.hasUniquePseudoExpectation`, `splitIntervalInclusion`,
  `compact_t2_separableSpace_continuousMap_iff_metrizableSpace`,
  `hasAlmostExtensionProperty_iff_hasUniquePseudoExpectation_of_separable`

## Source correspondence

In `main.tex`:

- Section 1 (`main.tex:143–153`):
  `hasAlmostExtensionProperty_iff_hasUniquePseudoExpectation_of_separable`.
- Section 6 (`main.tex:297–301`, display `(6.1)`): `restrictWeakDual`,
  `HasUniquePureStateExtension`, `HasPureExtensionProperty`, `HasAlmostExtensionProperty`,
  `HasPureExtensionProperty.hasAlmostExtensionProperty`, `PseudoExpectation`,
  `nonempty_pseudoExpectation`, `conditionalExpectationToPseudoExpectation`,
  `HasUniquePseudoExpectation`, `HasUniquePseudoExpectation.subsingleton_conditionalExpectation`,
  `HasAlmostExtensionProperty.hasUniquePseudoExpectation`.
- Section 6 (`main.tex:303–307, 336, 344–348`, Pitts–Zarikian Corollary 3.21 and split-interval
  example): `surjective_compContinuousMap_of_injective`,
  `hasAlmostExtensionProperty_iff_dense_singleton_fibers`, `gleasonLiftStarAlgHom`,
  `hasUniquePseudoExpectation_iff_existsUnique_minimal`,
  `exists_unique_pseudoExpectation_starAlgHom`, `splitIntervalInclusion`,
  `hasUniquePseudoExpectation_splitIntervalInclusion`,
  `not_hasAlmostExtensionProperty_splitIntervalInclusion`,
  `compact_t2_separableSpace_continuousMap_iff_metrizableSpace`.
-/

public section

namespace Papers.arxiv_2011_13460

open Filter Function Set Topology WeakDual
open scoped ComplexOrder CStarAlgebra

universe u v

/-! ### 1. Pure Extension Property and Almost Extension Property -/

section PureExtension

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]

/-- Pullback of $\psi \in \mathrm{WeakDual}(\mathbb{C}, B)$ along a unital $*$-homomorphism
$\iota : A \to_{\star\mathrm{a}} B$. -/
noncomputable def restrictWeakDual (ι : A →⋆ₐ[ℂ] B) (ψ : WeakDual ℂ B) : WeakDual ℂ A :=
  StrongDual.toWeakDual
    ((WeakDual.toStrongDual ψ).comp ι.toNonUnitalStarAlgHom.toContinuousLinearMap)

/-- Equational unfolding of `restrictWeakDual`. -/
theorem restrictWeakDual_def (ι : A →⋆ₐ[ℂ] B) :
    restrictWeakDual ι = fun ψ ↦ StrongDual.toWeakDual
      ((WeakDual.toStrongDual ψ).comp ι.toNonUnitalStarAlgHom.toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `restrictWeakDual`. -/
@[simp, grind =]
theorem restrictWeakDual_apply (ι : A →⋆ₐ[ℂ] B) (ψ : WeakDual ℂ B) (a : A) :
    restrictWeakDual ι ψ a = ψ (ι a) := by rfl

/-- `restrictWeakDual ι` is continuous for the weak-$*$ topologies. -/
theorem continuous_restrictWeakDual (ι : A →⋆ₐ[ℂ] B) : Continuous (restrictWeakDual ι) :=
  WeakDual.continuous_of_continuous_eval fun a ↦ WeakDual.eval_continuous (ι a)

/-- `restrictWeakDual ι` maps states on $B$ into states on $A$. -/
theorem mapsTo_restrictWeakDual_stateSpace [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (ι : A →⋆ₐ[ℂ] B) :
    MapsTo (restrictWeakDual ι) (TauCeti.stateSpace B) (TauCeti.stateSpace A) := fun ψ hψ ↦ by
  rw [TauCeti.mem_stateSpace_iff_map_one] at hψ ⊢
  exact ⟨fun a ha ↦ hψ.1 (ι a) (map_nonneg ι ha), by rw [restrictWeakDual_apply, map_one, hψ.2]⟩

/-- A functional $\varphi$ on $A$ has a *unique pure state extension* across $\iota : A \to B$ if
there is a unique pure state $\psi$ on $B$ whose restriction along $\iota$ equals $\varphi$. -/
def HasUniquePureStateExtension [PartialOrder B] (ι : A →⋆ₐ[ℂ] B) (φ : WeakDual ℂ A) : Prop :=
  ({ψ ∈ extremePoints ℝ (TauCeti.stateSpace B) | restrictWeakDual ι ψ = φ}).encard = 1

/-- Equational unfolding of `HasUniquePureStateExtension`. -/
theorem hasUniquePureStateExtension_def [PartialOrder B] (ι : A →⋆ₐ[ℂ] B) (φ : WeakDual ℂ A) :
    HasUniquePureStateExtension ι φ =
      (({ψ ∈ extremePoints ℝ (TauCeti.stateSpace B) | restrictWeakDual ι ψ = φ}).encard = 1) := by
  rfl

/-- Logical characterization of `HasUniquePureStateExtension`. -/
@[simp, grind =]
theorem hasUniquePureStateExtension_iff [PartialOrder B] {ι : A →⋆ₐ[ℂ] B} {φ : WeakDual ℂ A} :
    HasUniquePureStateExtension ι φ ↔
      ({ψ ∈ extremePoints ℝ (TauCeti.stateSpace B) | restrictWeakDual ι ψ = φ}).encard = 1 := by
  rfl

/-- A unital $C^*$-inclusion $\iota : A \to_{\star\mathrm{a}} B$ has the *pure extension property*
if every pure state on $A$ extends uniquely to a pure state on $B$. -/
def HasPureExtensionProperty [PartialOrder A] [PartialOrder B] (ι : A →⋆ₐ[ℂ] B) : Prop :=
  ∀ φ ∈ extremePoints ℝ (TauCeti.stateSpace A), HasUniquePureStateExtension ι φ

/-- Equational unfolding of `HasPureExtensionProperty`. -/
theorem hasPureExtensionProperty_def [PartialOrder A] [PartialOrder B] (ι : A →⋆ₐ[ℂ] B) :
    HasPureExtensionProperty ι =
      ∀ φ ∈ extremePoints ℝ (TauCeti.stateSpace A), HasUniquePureStateExtension ι φ := by rfl

/-- Logical characterization of `HasPureExtensionProperty`. -/
@[simp, grind =]
theorem hasPureExtensionProperty_iff [PartialOrder A] [PartialOrder B] {ι : A →⋆ₐ[ℂ] B} :
    HasPureExtensionProperty ι ↔
      ∀ φ ∈ extremePoints ℝ (TauCeti.stateSpace A), HasUniquePureStateExtension ι φ := by rfl

/-- A unital $C^*$-inclusion $\iota : A \to_{\star\mathrm{a}} B$ has the *almost extension
property* if the pure states on $A$ admitting a unique pure state extension to $B$ form a dense
subset of the pure state space of $A$ in the induced weak-$*$ topology. -/
def HasAlmostExtensionProperty [PartialOrder A] [PartialOrder B] (ι : A →⋆ₐ[ℂ] B) : Prop :=
  Dense {φ : extremePoints ℝ (TauCeti.stateSpace A) | HasUniquePureStateExtension ι φ.1}

/-- Equational unfolding of `HasAlmostExtensionProperty`. -/
theorem hasAlmostExtensionProperty_def [PartialOrder A] [PartialOrder B] (ι : A →⋆ₐ[ℂ] B) :
    HasAlmostExtensionProperty ι =
      Dense {φ : extremePoints ℝ (TauCeti.stateSpace A) | HasUniquePureStateExtension ι φ.1} := by
  rfl

/-- Logical characterization of `HasAlmostExtensionProperty`. -/
@[simp, grind =]
theorem hasAlmostExtensionProperty_iff [PartialOrder A] [PartialOrder B] {ι : A →⋆ₐ[ℂ] B} :
    HasAlmostExtensionProperty ι ↔
      Dense {φ : extremePoints ℝ (TauCeti.stateSpace A) | HasUniquePureStateExtension ι φ.1} := by
  rfl

/-- Every unital $C^*$-inclusion with the pure extension property has the almost extension
property. -/
theorem HasPureExtensionProperty.hasAlmostExtensionProperty [PartialOrder A] [PartialOrder B]
    {ι : A →⋆ₐ[ℂ] B} (hpep : HasPureExtensionProperty ι) : HasAlmostExtensionProperty ι := by
  rw [hasAlmostExtensionProperty_iff]
  have heq : {φ : extremePoints ℝ (TauCeti.stateSpace A) |
      HasUniquePureStateExtension ι φ.1} = Set.univ :=
    eq_univ_of_forall fun φ ↦ hpep φ.1 φ.2
  rw [heq]; exact dense_univ

/-- Every pure state on $A$ extends across an injective unital $*$-homomorphism
$\iota : A \to_{\star\mathrm{a}} B$ to a pure state on $B$. -/
theorem exists_pureState_extension_of_injective [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι)
    {φ : WeakDual ℂ A} (hφ : φ ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    ∃ ψ ∈ extremePoints ℝ (TauCeti.stateSpace B), restrictWeakDual ι ψ = φ := by
  have hφ_state : φ ∈ TauCeti.stateSpace A := extremePoints_subset hφ
  let S : OperatorSubsystem B := OperatorSubsystem.ofStarSubalgebra ι.range
  have hex (x : S) : ∃ a : A, ι a = (x : B) :=
    (OperatorSubsystem.mem_ofStarSubalgebra ι.range x.1).mp x.2
  let f₀ : S →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ φ (hex x).choose
      map_add' := fun x y ↦ by
        have heq : (hex (x + y)).choose = (hex x).choose + (hex y).choose := hι <| by
          rw [map_add, (hex x).choose_spec, (hex y).choose_spec]; exact (hex (x + y)).choose_spec
        rw [heq, map_add]
      map_smul' := fun c x ↦ by
        have heq : (hex (c • x)).choose = c • (hex x).choose := hι <| by
          rw [map_smul, (hex x).choose_spec]; exact (hex (c • x)).choose_spec
        simp [heq, map_smul] }
  have hf₀_pos : ∀ x : S, 0 ≤ (x : B) → 0 ≤ f₀ x := fun x hx ↦ by
    have ha : 0 ≤ (hex x).choose :=
      (NonUnitalStarAlgHom.map_le_map_iff ι.toNonUnitalStarAlgHom hι).mp
        (by rw [map_zero]; simpa [(hex x).choose_spec] using hx)
    exact TauCeti.map_nonneg_of_mem_stateSpace hφ_state ha
  obtain ⟨ω, hω_ext, -⟩ := S.exists_positive_extension f₀ hf₀_pos
  let ψ_ext : WeakDual ℂ B := StrongDual.toWeakDual (ω : B →L[ℂ] ℂ)
  have hψ_apply (a : A) : ψ_ext (ι a) = φ a := by
    let x : S := ⟨ι a, (OperatorSubsystem.mem_ofStarSubalgebra ι.range (ι a)).mpr ⟨a, rfl⟩⟩
    exact (hω_ext x).trans (congrArg φ (hι (hex x).choose_spec))
  have hψ_state : ψ_ext ∈ TauCeti.stateSpace B := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    exact ⟨fun _ hb ↦ ω.map_nonneg hb,
      by rw [← map_one ι, hψ_apply 1]; exact TauCeti.map_one_of_mem_stateSpace hφ_state⟩
  let F : Set (WeakDual ℂ B) := {ψ ∈ TauCeti.stateSpace B | restrictWeakDual ι ψ = φ}
  have hF_comp : IsCompact F :=
    TauCeti.isCompact_stateSpace.inter_right
      (isClosed_singleton.preimage (continuous_restrictWeakDual ι))
  obtain ⟨ψ₀, hψ₀⟩ := hF_comp.extremePoints_nonempty ⟨ψ_ext, hψ_state, DFunLike.ext _ _ hψ_apply⟩
  rcases mem_extremePoints.mp hψ₀ with ⟨⟨hψ₀_state, hψ₀_res⟩, hψ₀_ext⟩
  refine ⟨ψ₀, mem_extremePoints.mpr ⟨hψ₀_state, fun ψ₁ hψ₁ ψ₂ hψ₂ hseg ↦ ?_⟩, hψ₀_res⟩
  let L : WeakDual ℂ B →ₗ[ℝ] WeakDual ℂ A :=
    { toFun := restrictWeakDual ι
      map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
      map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }
  have hφ_seg : φ ∈ openSegment ℝ (restrictWeakDual ι ψ₁) (restrictWeakDual ι ψ₂) := by
    change φ ∈ openSegment ℝ (L.toAffineMap ψ₁) (L.toAffineMap ψ₂)
    rw [← image_openSegment ℝ L.toAffineMap ψ₁ ψ₂, ← hψ₀_res]; exact mem_image_of_mem _ hseg
  have hpair := (mem_extremePoints.mp hφ).2 _
    (mapsTo_restrictWeakDual_stateSpace ι hψ₁) _ (mapsTo_restrictWeakDual_stateSpace ι hψ₂) hφ_seg
  exact hψ₀_ext ψ₁ ⟨hψ₁, hpair.1⟩ ψ₂ ⟨hψ₂, hpair.2⟩ hseg

end PureExtension

/-! ### 2. Pseudo-Expectations and Conditional Expectations -/

private def cpComp {A B C : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (ψ : B →CP C) (φ : A →CP B) : A →CP C where
  toLinearMap := ψ.toLinearMap.comp φ.toLinearMap
  map_cstarMatrix_nonneg' _ X hX := by
    have heq : X.map (ψ.toLinearMap.comp φ.toLinearMap) = (X.map φ).map ψ := by ext; rfl
    rw [heq]; exact ψ.map_cstarMatrix_nonneg _ (φ.map_cstarMatrix_nonneg _ hX)

private def cpOfStarAlgHom {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) : A →CP B where
  toLinearMap := f.toLinearMap
  map_cstarMatrix_nonneg' _ X hX := by
    have heq : X.map f.toLinearMap = CStarMatrix.mapₙₐ f.toNonUnitalStarAlgHom X := by ext; rfl
    rw [heq]; exact map_nonneg (CStarMatrix.mapₙₐ f.toNonUnitalStarAlgHom) hX

private lemma nonneg_of_forall_pos_add_smul_nonneg {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {a b : C} (h : ∀ n : ℕ, 0 ≤ a + ((n : ℝ) + 1)⁻¹ • b) : 0 ≤ a := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun n : ℕ ↦ a + ((n : ℝ) + 1)⁻¹ • b) atTop (𝓝 a) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := a)).add (hinv.smul (tendsto_const_nhds (x := b)))
  exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend (Filter.Eventually.of_forall h)

private lemma map_star_mul_of_star_mul_eq {B I : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra I] [PartialOrder I] [StarOrderedRing I]
    (θ : B →CP I) (hθ1 : θ 1 = 1) {u : B}
    (hu : θ (star u * u) = star (θ u) * θ u) (v : B) :
    θ (star u * v) = star (θ u) * θ v := by
  have hsum (y : B) :
      (θ (star u * y) - star (θ u) * θ y) + (θ (star y * u) - star (θ y) * θ u) = 0 := by
    set H : I := (θ (star u * y) - star (θ u) * θ y) + (θ (star y * u) - star (θ y) * θ u)
    set P : I := θ (star y * y) - star (θ y) * θ y
    have hquad (t : ℝ) : 0 ≤ t • H + (t ^ 2) • P := by
      let w : B := u + (t : ℂ) • y
      have hks : 0 ≤ θ (star w * w) - star (θ w) * θ w :=
        sub_nonneg.mpr (θ.star_map_mul_map_le hθ1 w)
      have hexp1 : star w * w = star u * u + (t : ℂ) • (star u * y + star y * u) +
          ((t ^ 2 : ℝ) : ℂ) • (star y * y) := by
        simp only [w, star_add, star_smul, Complex.star_def, Complex.conj_ofReal, mul_add,
          add_mul, mul_smul_comm, smul_mul_assoc, smul_smul, smul_add]
        push_cast; rw [sq]; abel
      have hexp2 : star (θ w) * θ w = star (θ u) * θ u +
          (t : ℂ) • (star (θ u) * θ y + star (θ y) * θ u) +
          ((t ^ 2 : ℝ) : ℂ) • (star (θ y) * θ y) := by
        simp only [w, map_add, map_smul, star_add, star_smul, Complex.star_def,
          Complex.conj_ofReal, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
          smul_add]
        push_cast; rw [sq]; abel
      have heq : θ (star w * w) - star (θ w) * θ w = t • H + (t ^ 2) • P := by
        rw [hexp1, hexp2, map_add, map_add, map_smul, map_smul, map_add, hu,
          Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul]
        simp only [H, P, smul_add, smul_sub]; abel
      rwa [heq] at hks
    have hH_ge : 0 ≤ H := nonneg_of_forall_pos_add_smul_nonneg fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 := smul_nonneg hn.le (hquad ((n : ℝ) + 1)⁻¹)
      have h2 : ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ ^ 2) = ((n : ℝ) + 1)⁻¹ := by
        field_simp [hn.ne']
      rwa [smul_add, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, smul_smul, h2] at h1
    have hH_le : 0 ≤ -H := nonneg_of_forall_pos_add_smul_nonneg fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 := smul_nonneg hn.le (hquad (-((n : ℝ) + 1)⁻¹))
      have h2 : ((n : ℝ) + 1) * ((-((n : ℝ) + 1)⁻¹) ^ 2) = ((n : ℝ) + 1)⁻¹ := by
        field_simp [hn.ne']
      rwa [smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hn.ne', neg_one_smul, smul_smul,
        h2] at h1
    exact le_antisymm (neg_nonneg.mp hH_le) hH_ge
  have h1 := hsum v
  have h2 := hsum (Complex.I • v)
  simp only [mul_smul_comm, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
    smul_mul_assoc, neg_mul, map_smul, map_neg] at h2
  have h3 : (θ (star u * v) - star (θ u) * θ v) - (θ (star v * u) - star (θ v) * θ u) = 0 := by
    have hmul := congrArg (fun z : I ↦ (-Complex.I) • z) h2
    simp only [smul_add, smul_sub, smul_neg, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul, smul_zero] at hmul
    convert hmul using 1; abel
  have h2eq : (2 : ℂ) • (θ (star u * v) - star (θ u) * θ v) = 0 := by
    rw [two_smul]
    calc (θ (star u * v) - star (θ u) * θ v) + (θ (star u * v) - star (θ u) * θ v)
        = ((θ (star u * v) - star (θ u) * θ v) + (θ (star v * u) - star (θ v) * θ u)) +
          ((θ (star u * v) - star (θ u) * θ v) - (θ (star v * u) - star (θ v) * θ u)) := by abel
      _ = 0 := by rw [h1, h3, add_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2eq).resolve_left two_ne_zero)

/-- Scoped bridge instance aligning `StarOrderedRing (CStarAlgebra.InjectiveEnvelope A)` with the
`NonUnitalSemiring` projection of `CStarAlgebra.toNonUnitalCStarAlgebra`. -/
scoped instance instStarOrderedRingNonUnitalInjectiveEnvelope (A : Type u) [CStarAlgebra A] :
    let R := CStarAlgebra.toNonUnitalCStarAlgebra (CStarAlgebra.InjectiveEnvelope A)
    @StarOrderedRing (CStarAlgebra.InjectiveEnvelope A) R.toNonUnitalSemiring _ _ :=
  CStarAlgebra.instStarOrderedRingInjectiveEnvelope A

/-- A *pseudo-expectation* for a unital $C^*$-inclusion $\iota : A \to_{\star\mathrm{a}} B$ is a
completely positive map $\theta : B \to_{\mathrm{CP}} I(A)$ into Hamana's injective envelope of
$A$ satisfying $\theta(\iota(a)) = \kappa_A(a)$ for all $a \in A$. -/
@[ext]
structure PseudoExpectation {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (ι : A →⋆ₐ[ℂ] B) extends
    B →CP CStarAlgebra.InjectiveEnvelope A where
  /-- Restriction of the pseudo-expectation along $\iota$ agrees with the canonical embedding of
  $A$ into `CStarAlgebra.InjectiveEnvelope A`. -/
  map_inclusion' : ∀ a : A, toCompletelyPositiveMap (ι a) = CStarAlgebra.injectiveEnvelopeHom A a

namespace PseudoExpectation

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
  [PartialOrder B] [StarOrderedRing B] {ι : A →⋆ₐ[ℂ] B}

instance instFunLike : FunLike (PseudoExpectation ι) B (CStarAlgebra.InjectiveEnvelope A) where
  coe θ := θ.toCompletelyPositiveMap
  coe_injective θ₁ θ₂ h := by cases θ₁; cases θ₂; congr 1; exact DFunLike.coe_injective h

/-- Evaluation of `θ.toCompletelyPositiveMap` agrees with `θ`. -/
@[simp, grind =]
theorem toCompletelyPositiveMap_apply (θ : PseudoExpectation ι) (b : B) :
    θ.toCompletelyPositiveMap b = θ b := by rfl

/-- Equational unfolding of `θ.toCompletelyPositiveMap` as a function. -/
theorem coe_toCompletelyPositiveMap (θ : PseudoExpectation ι) :
    (θ.toCompletelyPositiveMap : B → CStarAlgebra.InjectiveEnvelope A) = θ := by rfl

instance instLinearMapClass :
    LinearMapClass (PseudoExpectation ι) ℂ B (CStarAlgebra.InjectiveEnvelope A) where
  map_add θ := map_add θ.toCompletelyPositiveMap
  map_smulₛₗ θ := map_smul θ.toCompletelyPositiveMap

instance instOrderHomClass :
    OrderHomClass (PseudoExpectation ι) B (CStarAlgebra.InjectiveEnvelope A) where
  map_rel θ _ _ h := OrderHomClass.mono θ.toCompletelyPositiveMap h

instance instStarHomClass :
    StarHomClass (PseudoExpectation ι) B (CStarAlgebra.InjectiveEnvelope A) where
  map_star θ b := LinearMap.map_star_of_cstarMatrix_fin_two θ.toCompletelyPositiveMap.toLinearMap
    (θ.toCompletelyPositiveMap.map_cstarMatrix_nonneg' 2) b

/-- Every pseudo-expectation restricts to `CStarAlgebra.injectiveEnvelopeHom A` along $\iota$. -/
@[simp, grind =]
theorem map_inclusion (θ : PseudoExpectation ι) (a : A) :
    θ (ι a) = CStarAlgebra.injectiveEnvelopeHom A a :=
  θ.map_inclusion' a

instance instOneHomClass :
    OneHomClass (PseudoExpectation ι) B (CStarAlgebra.InjectiveEnvelope A) where
  map_one θ := by rw [← map_one ι, θ.map_inclusion, map_one]

/-- Every pseudo-expectation is continuous. -/
theorem continuous (θ : PseudoExpectation ι) : Continuous θ :=
  θ.toCompletelyPositiveMap.continuous

/-- Every pseudo-expectation is contractive: $\|\theta(b)\| \le \|b\|$. -/
theorem norm_apply_le (θ : PseudoExpectation ι) (b : B) : ‖θ b‖ ≤ ‖b‖ := by
  have h1 : ‖(1 : CStarAlgebra.InjectiveEnvelope A)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (CStarAlgebra.InjectiveEnvelope A) with _ | _
    · rw [Subsingleton.elim (1 : CStarAlgebra.InjectiveEnvelope A) 0, norm_zero]
      exact zero_le_one
    · exact le_of_eq norm_one
  calc ‖θ b‖ ≤ ‖θ 1‖ * ‖b‖ := θ.toCompletelyPositiveMap.norm_apply_le b
    _ = ‖(1 : CStarAlgebra.InjectiveEnvelope A)‖ * ‖b‖ := by rw [map_one]
    _ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg b)
    _ = ‖b‖ := one_mul _

/-- Left $A$-bimodule identity: $\theta(\iota(a) b) = \kappa_A(a) \theta(b)$. -/
theorem map_mul_inclusion_left (θ : PseudoExpectation ι) (a : A) (b : B) :
    θ (ι a * b) = CStarAlgebra.injectiveEnvelopeHom A a * θ b := by
  have hu : θ.toCompletelyPositiveMap (star (ι (star a)) * ι (star a)) =
      star (θ.toCompletelyPositiveMap (ι (star a))) * θ.toCompletelyPositiveMap (ι (star a)) := by
    simp only [toCompletelyPositiveMap_apply]
    rw [← map_star, ← map_mul, θ.map_inclusion, θ.map_inclusion, map_mul, map_star]
  have h := map_star_mul_of_star_mul_eq θ.toCompletelyPositiveMap (map_one θ) hu b
  simp only [toCompletelyPositiveMap_apply] at h
  rwa [← map_star, star_star, θ.map_inclusion, ← map_star, star_star] at h

/-- Right $A$-bimodule identity: $\theta(b \iota(a)) = \theta(b) \kappa_A(a)$. -/
theorem map_mul_inclusion_right (θ : PseudoExpectation ι) (b : B) (a : A) :
    θ (b * ι a) = θ b * CStarAlgebra.injectiveEnvelopeHom A a := by
  have h := congrArg star (θ.map_mul_inclusion_left (star a) (star b))
  rwa [← map_star, star_mul, star_star, ← map_star, star_star, star_mul, ← map_star,
    ← map_star, star_star, star_star] at h

end PseudoExpectation

section PseudoExpectationAPI

variable {A : Type u} {B : Type v}

/-- Every injective unital $*$-homomorphism $\iota : A \to_{\star\mathrm{a}} B$ admits at least
one pseudo-expectation. -/
theorem nonempty_pseudoExpectation [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) :
    Nonempty (PseudoExpectation ι) := by
  obtain ⟨φ, -, hφ⟩ :=
    (CStarAlgebra.isInjectiveCStarAlgebra_injectiveEnvelope A).exists_ucp_of_injective_starAlgHom
      hι (CStarAlgebra.injectiveEnvelopeHom A)
  exact ⟨⟨φ, hφ⟩⟩

/-- Canonical embedding of conditional expectations $E : B \to A$ into `PseudoExpectation ι`
by composing with `CStarAlgebra.injectiveEnvelopeHom A`. -/
noncomputable def conditionalExpectationToPseudoExpectation
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (E : TauCeti.CStarConditionalExpectation ι) : PseudoExpectation ι where
  toCompletelyPositiveMap :=
    cpComp (cpOfStarAlgHom (CStarAlgebra.injectiveEnvelopeHom A)) E.toCompletelyPositiveMap
  map_inclusion' a := by
    change CStarAlgebra.injectiveEnvelopeHom A (E (ι a)) = CStarAlgebra.injectiveEnvelopeHom A a
    rw [E.map_inclusion]

/-- Equational unfolding of `conditionalExpectationToPseudoExpectation`. -/
theorem conditionalExpectationToPseudoExpectation_def
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (E : TauCeti.CStarConditionalExpectation ι) :
    (conditionalExpectationToPseudoExpectation E : B → CStarAlgebra.InjectiveEnvelope A) =
      fun b ↦ CStarAlgebra.injectiveEnvelopeHom A (E b) := by rfl

/-- Pointwise evaluation of `conditionalExpectationToPseudoExpectation`. -/
@[simp, grind =]
theorem conditionalExpectationToPseudoExpectation_apply
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (E : TauCeti.CStarConditionalExpectation ι) (b : B) :
    conditionalExpectationToPseudoExpectation E b =
      CStarAlgebra.injectiveEnvelopeHom A (E b) := by rfl

/-- `conditionalExpectationToPseudoExpectation` is injective. -/
theorem conditionalExpectationToPseudoExpectation_injective
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : A →⋆ₐ[ℂ] B} :
    Injective (conditionalExpectationToPseudoExpectation (ι := ι)) := fun _ _ h ↦ by
  ext b
  exact CStarAlgebra.injectiveEnvelopeHom_injective A (by simpa using DFunLike.congr_fun h b)

/-- A unital $C^*$-inclusion $\iota : A \to_{\star\mathrm{a}} B$ *has a unique pseudo-expectation*
if `PseudoExpectation ι` has a unique element. -/
def HasUniquePseudoExpectation [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (ι : A →⋆ₐ[ℂ] B) : Prop :=
  ∃! _ : PseudoExpectation ι, True

/-- Equational unfolding of `HasUniquePseudoExpectation`. -/
theorem hasUniquePseudoExpectation_def [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (ι : A →⋆ₐ[ℂ] B) :
    HasUniquePseudoExpectation ι = (∃! _ : PseudoExpectation ι, True) := by rfl

/-- Logical characterization of `HasUniquePseudoExpectation`. -/
@[simp, grind =]
theorem hasUniquePseudoExpectation_iff [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {ι : A →⋆ₐ[ℂ] B} :
    HasUniquePseudoExpectation ι ↔ ∃! _ : PseudoExpectation ι, True := by rfl

/-- Characterization of `HasUniquePseudoExpectation` as `Nonempty` plus `Subsingleton`. -/
theorem hasUniquePseudoExpectation_iff_nonempty_and_subsingleton [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {ι : A →⋆ₐ[ℂ] B} :
    HasUniquePseudoExpectation ι ↔
      Nonempty (PseudoExpectation ι) ∧ Subsingleton (PseudoExpectation ι) :=
  ⟨fun ⟨θ, _, hu⟩ ↦ ⟨⟨θ⟩, ⟨fun θ₁ θ₂ ↦ (hu θ₁ trivial).trans (hu θ₂ trivial).symm⟩⟩,
    fun ⟨⟨θ⟩, hsub⟩ ↦ ⟨θ, trivial, fun θ' _ ↦ hsub.elim θ' θ⟩⟩

/-- If $\iota : A \to_{\star\mathrm{a}} B$ has a unique pseudo-expectation, then there is at most
one conditional expectation of $B$ onto $A$. -/
theorem HasUniquePseudoExpectation.subsingleton_conditionalExpectation
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (h : HasUniquePseudoExpectation ι) :
    Subsingleton (TauCeti.CStarConditionalExpectation ι) := by
  have _ := (hasUniquePseudoExpectation_iff_nonempty_and_subsingleton.mp h).2
  exact conditionalExpectationToPseudoExpectation_injective.subsingleton

end PseudoExpectationAPI

/-! ### 3. Abelian Gelfand–Naimark Dictionary and Pitts–Zarikian Characterization -/

private lemma dense_preimage_homeomorph {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) {s : Set Z} : Dense (e ⁻¹' s) ↔ Dense s := by
  rw [dense_iff_closure_eq, dense_iff_closure_eq, ← e.preimage_closure]
  refine ⟨fun h ↦ eq_univ_of_forall fun z ↦ ?_, fun h ↦ by rw [h, preimage_univ]⟩
  have hz : e (e.symm z) ∈ closure s := mem_preimage.mp (h.symm ▸ mem_univ (e.symm z))
  rwa [e.apply_symm_apply] at hz

/-- For an injective unital $*$-homomorphism $\iota : A \to_{\star\mathrm{a}} B$ between
commutative unital $C^*$-algebras, `CharacterSpace.compContinuousMap ι` is surjective. -/
theorem surjective_compContinuousMap_of_injective {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [CommCStarAlgebra B] {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) :
    Surjective (CharacterSpace.compContinuousMap ι) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  intro χ
  have hχ_ext : (χ : WeakDual ℂ A) ∈ extremePoints ℝ (TauCeti.stateSpace A) :=
    TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.mpr χ.2
  obtain ⟨ψ, hψ_ext, hψ_res⟩ := exists_pureState_extension_of_injective hι hχ_ext
  exact ⟨⟨ψ, TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.mp hψ_ext⟩,
    Subtype.ext (DFunLike.ext _ _ fun a ↦ DFunLike.congr_fun hψ_res a)⟩

/-- For a unital $*$-homomorphism $\iota : A \to_{\star\mathrm{a}} B$ between commutative unital
$C^*$-algebras, the almost extension property holds if and only if the singleton-fiber locus of
`CharacterSpace.compContinuousMap ι` is dense in `characterSpace ℂ A`. -/
theorem hasAlmostExtensionProperty_iff_dense_singleton_fibers {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : A →⋆ₐ[ℂ] B} :
    HasAlmostExtensionProperty ι ↔ Dense
      {x : characterSpace ℂ A | (CharacterSpace.compContinuousMap ι ⁻¹' {x}).encard = 1} := by
  let e : characterSpace ℂ A ≃ₜ extremePoints ℝ (TauCeti.stateSpace A) :=
    Homeomorph.setCongr (Set.ext fun _ ↦
      TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.symm)
  have hpre : e ⁻¹' {φ : extremePoints ℝ (TauCeti.stateSpace A) |
      HasUniquePureStateExtension ι φ.1} =
      {x : characterSpace ℂ A | (CharacterSpace.compContinuousMap ι ⁻¹' {x}).encard = 1} := by
    ext x
    change ({ψ ∈ extremePoints ℝ (TauCeti.stateSpace B) |
      restrictWeakDual ι ψ = x.1}).encard = 1 ↔ _
    have himg : (Subtype.val : characterSpace ℂ B → WeakDual ℂ B) ''
        (CharacterSpace.compContinuousMap ι ⁻¹' {x}) =
        {ψ ∈ extremePoints ℝ (TauCeti.stateSpace B) | restrictWeakDual ι ψ = x.1} := by
      ext ψ
      simp only [mem_image, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
        TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace]
      refine ⟨?_, fun ⟨hψB, hres⟩ ↦ ⟨⟨ψ, hψB⟩,
        Subtype.ext (DFunLike.ext _ _ fun a ↦ DFunLike.congr_fun hres a), rfl⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, DFunLike.ext _ _ fun a ↦ DFunLike.congr_fun (congrArg Subtype.val hy) a⟩
    rw [← himg, Subtype.val_injective.encard_image]; rfl
  rw [hasAlmostExtensionProperty_iff, ← hpre, dense_preimage_homeomorph e]

section GleasonLift

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- Canonical continuous map $\mathrm{GleasonCover}(X) \to Y$ associated to a minimal closed
surjecting subset $K \subseteq Y$ of a continuous map $j : Y \to X$. -/
noncomputable def minimalGleasonLift {j : Y → X} (hj_cont : Continuous j) {K : Set Y}
    (hK : IsMinimalSurjectingClosed j K) : C(TopologicalSpace.GleasonCover X, Y) :=
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  ⟨Subtype.val ∘ (hK.isIrreducibleMap_restrict hj_cont).gleasonCoverLift,
    continuous_subtype_val.comp
      (hK.isIrreducibleMap_restrict hj_cont).isIrreducibleMap_gleasonCoverLift.continuous⟩

/-- For a continuous map $j : Y \to X$ between compact Hausdorff spaces and a minimal closed
surjecting subset $K \subseteq Y$, the induced unital $*$-homomorphism
$C(Y, \mathbb{C}) \to_{\star\mathrm{a}} C(\mathrm{GleasonCover}(X), \mathbb{C})$ pulling back
along `minimalGleasonLift hj_cont hK`. -/
noncomputable def gleasonLiftStarAlgHom {j : Y → X} (hj_cont : Continuous j) {K : Set Y}
    (hK : IsMinimalSurjectingClosed j K) :
    C(Y, ℂ) →⋆ₐ[ℂ] C(TopologicalSpace.GleasonCover X, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ (minimalGleasonLift hj_cont hK)

/-- Equational unfolding of `gleasonLiftStarAlgHom`. -/
theorem gleasonLiftStarAlgHom_def {j : Y → X} (hj_cont : Continuous j) {K : Set Y}
    (hK : IsMinimalSurjectingClosed j K) :
    gleasonLiftStarAlgHom hj_cont hK =
      ContinuousMap.compStarAlgHom' ℂ ℂ (minimalGleasonLift hj_cont hK) := by rfl

/-- Pointwise evaluation of `gleasonLiftStarAlgHom`. -/
@[simp, grind =]
theorem gleasonLiftStarAlgHom_apply {j : Y → X} (hj_cont : Continuous j) {K : Set Y}
    (hK : IsMinimalSurjectingClosed j K) (g : C(Y, ℂ)) (p : TopologicalSpace.GleasonCover X) :
    gleasonLiftStarAlgHom hj_cont hK g p = g (minimalGleasonLift hj_cont hK p) := by rfl

/-- `gleasonLiftStarAlgHom` extends `ContinuousMap.gleasonCoverStarAlgHom X` along pullback by
$j$. -/
@[simp, grind =]
theorem gleasonLiftStarAlgHom_comp [CompactSpace X] {j : Y → X} (hj_cont : Continuous j)
    {K : Set Y} (hK : IsMinimalSurjectingClosed j K) (f : C(X, ℂ)) :
    gleasonLiftStarAlgHom hj_cont hK (f.comp ⟨j, hj_cont⟩) =
      ContinuousMap.gleasonCoverStarAlgHom X f := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  ext p
  rw [gleasonLiftStarAlgHom_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.gleasonCoverStarAlgHom_apply]
  exact congrArg f ((hK.isIrreducibleMap_restrict hj_cont).comp_gleasonCoverLift p)

/-- The kernel of `gleasonLiftStarAlgHom hj_cont hK` consists precisely of functions in
$C(Y, \mathbb{C})$ vanishing on $K$. -/
theorem gleasonLiftStarAlgHom_eq_zero_iff {j : Y → X} (hj_cont : Continuous j) {K : Set Y}
    (hK : IsMinimalSurjectingClosed j K) (g : C(Y, ℂ)) :
    gleasonLiftStarAlgHom hj_cont hK g = 0 ↔ ∀ y ∈ K, g y = 0 := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  let hπ := hK.isIrreducibleMap_restrict hj_cont
  refine ⟨fun h0 y hy ↦ ?_, fun hvan ↦ by ext p; exact hvan _ (hπ.gleasonCoverLift p).2⟩
  obtain ⟨p, hp⟩ := hπ.isIrreducibleMap_gleasonCoverLift.surjective ⟨y, hy⟩
  have hval : g (hπ.gleasonCoverLift p).1 = 0 := DFunLike.congr_fun h0 p
  rwa [hp] at hval

private lemma dense_preimage_of_isIrreducibleMap {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {π : Z → X} (hπ : TopologicalSpace.IsIrreducibleMap π) {W : Set X} (hW : Dense W) :
    Dense (π ⁻¹' W) := by
  rw [dense_iff_inter_open]; intro U hU hne
  obtain ⟨x, hx_sm, hxW⟩ := hW.inter_open_nonempty (TopologicalSpace.smallImage π U)
    (hπ.isOpen_smallImage hU) (hπ.nonempty_smallImage hU hne)
  obtain ⟨z, rfl⟩ := hπ.surjective x
  exact ⟨z, TopologicalSpace.preimage_smallImage_subset π U hx_sm, hxW⟩

omit [T2Space Y] in
private lemma ucp_vanishes_of_unique_minimal_real [CompactSpace X] {j : Y → X}
    (hj_cont : Continuous j) {K : Set Y} (hK : IsMinimalSurjectingClosed j K)
    (huniq : ∃! K' : Set Y, IsMinimalSurjectingClosed j K')
    (θ : C(Y, ℂ) →CP C(TopologicalSpace.GleasonCover X, ℂ)) (hθ1 : θ 1 = 1)
    (hθ_fix : ∀ f : C(X, ℂ),
      θ (f.comp ⟨j, hj_cont⟩) = ContinuousMap.gleasonCoverStarAlgHom X f)
    (g : C(Y, ℝ)) (hg_nonneg : ∀ y : Y, 0 ≤ g y) (hg_K : ∀ y ∈ K, g y = 0) :
    θ ⟨fun y ↦ (g y : ℂ), Complex.continuous_ofReal.comp g.continuous⟩ = 0 := by
  let gC : C(Y, ℂ) := ⟨fun y ↦ (g y : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hgC_nonneg : 0 ≤ gC :=
    ContinuousMap.le_def.mpr fun y ↦ Complex.le_def.mpr ⟨hg_nonneg y, by simp [gC]⟩
  have hθg_nonneg : 0 ≤ θ gC := by simpa only [map_zero] using OrderHomClass.mono θ hgC_nonneg
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  let L : Set Y := {y : Y | ε ≤ g y}
  have hL_closed : IsClosed L := isClosed_le continuous_const g.continuous
  have hKL_disj : Disjoint K L := Set.disjoint_left.mpr fun y hyK hyL ↦ by
    have hyL' : ε ≤ g y := hyL
    linarith [hg_K y hyK]
  let W : Set X := (j '' L)ᶜ
  have hjL_closed : IsClosed (j '' L) := (hL_closed.isCompact.image hj_cont).isClosed
  have hW_dense : Dense W := by
    rw [dense_iff_inter_open]; intro V hV_open hV_ne
    by_contra h_empty
    have hV_sub : V ⊆ j '' L := fun x hxV ↦
      by_contra fun hx_not ↦ h_empty ⟨x, hxV, hx_not⟩
    let F' : Set Y := L ∪ j ⁻¹' Vᶜ
    have hF'_closed : IsClosed F' := hL_closed.union (hV_open.isClosed_compl.preimage hj_cont)
    have hF'_surj : j '' F' = Set.univ := eq_univ_of_forall fun x ↦ by
      by_cases hxV : x ∈ V
      · obtain ⟨y, hyL, rfl⟩ := hV_sub hxV; exact ⟨y, Or.inl hyL, rfl⟩
      · obtain ⟨y, _, rfl⟩ : x ∈ j '' K := hK.image_eq_univ.symm ▸ mem_univ x
        exact ⟨y, Or.inr hxV, rfl⟩
    have hK_sub : K ⊆ F' := hK.subset_of_existsUnique hj_cont huniq hF'_closed hF'_surj
    obtain ⟨x₀, hx₀V⟩ := hV_ne
    obtain ⟨y₀, hy₀K, rfl⟩ : x₀ ∈ j '' K := hK.image_eq_univ.symm ▸ mem_univ x₀
    exact ((hK_sub hy₀K).resolve_left (Set.disjoint_left.mp hKL_disj hy₀K)) hx₀V
  have h_bound_W : TopologicalSpace.gleasonCoverMap X ⁻¹' W ⊆ {p | ‖θ gC p‖ ≤ ε} :=
      fun p hpW ↦ by
    let x := TopologicalSpace.gleasonCoverMap X p
    obtain ⟨f₀, hf₀_0, hf₀_1, hf₀_Icc⟩ := exists_continuous_zero_one_of_isClosed hjL_closed
      isClosed_singleton (Set.disjoint_singleton_right.mpr fun h ↦ hpW h)
    let fC : C(X, ℂ) := ⟨fun z ↦ (f₀ z : ℂ), Complex.continuous_ofReal.comp f₀.continuous⟩
    have hdom : gC ≤ (‖g‖ : ℂ) • (1 - fC.comp ⟨j, hj_cont⟩) + (ε : ℂ) • (1 : C(Y, ℂ)) := by
      rw [ContinuousMap.le_def]; intro y
      by_cases hyL : y ∈ L
      · have hfj : f₀ (j y) = 0 := hf₀_0 (mem_image_of_mem j hyL)
        have hgy : g y ≤ ‖g‖ := g.apply_le_norm y
        simp only [gC, fC, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, hfj]
        exact Complex.le_def.mpr ⟨by simp; linarith, by simp⟩
      · have hgy : g y < ε := not_le.mp hyL
        have hprod : 0 ≤ ‖g‖ * (1 - f₀ (j y)) :=
          mul_nonneg (norm_nonneg g) (sub_nonneg.mpr (hf₀_Icc (j y)).2)
        simp only [gC, fC, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
        exact Complex.le_def.mpr ⟨by simp; linarith, by simp⟩
    have hmono := OrderHomClass.mono θ hdom
    rw [map_add, map_smul, map_sub, hθ1, hθ_fix fC, map_smul, hθ1] at hmono
    have hp_le := ContinuousMap.le_def.mp hmono p
    have hfp : ContinuousMap.gleasonCoverStarAlgHom X fC p = 1 := by
      rw [ContinuousMap.gleasonCoverStarAlgHom_apply]
      exact (congrArg Complex.ofReal (hf₀_1 (mem_singleton x))).trans Complex.ofReal_one
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, hfp, sub_self, smul_eq_mul, mul_zero, zero_add, mul_one] at hp_le
    rcases Complex.le_def.mp (ContinuousMap.le_def.mp hθg_nonneg p) with ⟨hre_ge, him_eq⟩
    rcases Complex.le_def.mp hp_le with ⟨hre_le, -⟩
    have heq_re : θ gC p = ((θ gC p).re : ℂ) := Complex.ext rfl (by simpa using him_eq.symm)
    change ‖θ gC p‖ ≤ ε
    rw [heq_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre_ge]
    simpa using hre_le
  have hd_pre :=
    dense_preimage_of_isIrreducibleMap TopologicalSpace.isIrreducibleMap_gleasonCoverMap hW_dense
  have hcl := closure_minimal h_bound_W
    (isClosed_le (continuous_norm.comp (θ gC).continuous) continuous_const)
  rw [hd_pre.closure_eq] at hcl
  exact (ContinuousMap.norm_le _ hε.le).mpr fun p ↦ hcl (mem_univ p)

private lemma ucp_eq_gleasonLiftStarAlgHom_of_unique_minimal [CompactSpace X] {j : Y → X}
    (hj_cont : Continuous j) {K : Set Y} (hK : IsMinimalSurjectingClosed j K)
    (huniq : ∃! K' : Set Y, IsMinimalSurjectingClosed j K')
    (θ : C(Y, ℂ) →CP C(TopologicalSpace.GleasonCover X, ℂ)) (hθ1 : θ 1 = 1)
    (hθ_fix : ∀ f : C(X, ℂ),
      θ (f.comp ⟨j, hj_cont⟩) = ContinuousMap.gleasonCoverStarAlgHom X f)
    (g : C(Y, ℂ)) : θ g = gleasonLiftStarAlgHom hj_cont hK g := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  have hker (h : C(Y, ℂ)) (hhK : ∀ y ∈ K, h y = 0) : θ h = 0 := by
    let rP : C(Y, ℝ) := ⟨fun y ↦ max 0 (h y).re,
      continuous_const.max (Complex.continuous_re.comp h.continuous)⟩
    let rN : C(Y, ℝ) := ⟨fun y ↦ max 0 (-(h y).re),
      continuous_const.max (Complex.continuous_re.comp h.continuous).neg⟩
    let iP : C(Y, ℝ) := ⟨fun y ↦ max 0 (h y).im,
      continuous_const.max (Complex.continuous_im.comp h.continuous)⟩
    let iN : C(Y, ℝ) := ⟨fun y ↦ max 0 (-(h y).im),
      continuous_const.max (Complex.continuous_im.comp h.continuous).neg⟩
    let liftR : C(Y, ℝ) → C(Y, ℂ) := fun u ↦
      ⟨fun y ↦ (u y : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
    have hmax (r : ℝ) : max 0 r - max 0 (-r) = r := by
      by_cases hr : 0 ≤ r
      · rw [max_eq_right hr, max_eq_left (neg_nonpos.mpr hr), sub_zero]
      · push Not at hr; rw [max_eq_left hr.le, max_eq_right (neg_nonneg.mpr hr.le)]; ring
    have hdecomp : h = (liftR rP - liftR rN) + Complex.I • (liftR iP - liftR iN) := by
      ext y; exact Complex.ext (by simp [liftR, rP, rN, iP, iN, hmax])
        (by simp [liftR, rP, rN, iP, iN, hmax])
    have hv := ucp_vanishes_of_unique_minimal_real hj_cont hK huniq θ hθ1 hθ_fix
    rw [hdecomp, map_add, map_sub, map_smul, map_sub,
      hv rP (fun _ ↦ le_max_left 0 _) (fun y hy ↦ by simp [rP, hhK y hy]),
      hv rN (fun _ ↦ le_max_left 0 _) (fun y hy ↦ by simp [rN, hhK y hy]),
      hv iP (fun _ ↦ le_max_left 0 _) (fun y hy ↦ by simp [iP, hhK y hy]),
      hv iN (fun _ ↦ le_max_left 0 _) (fun y hy ↦ by simp [iN, hhK y hy])]
    simp
  have hext (u : C(K, ℂ)) : ∃ v : C(Y, ℂ), v.restrict K = u :=
    ContinuousMap.exists_restrict_eq hK.isClosed u
  have hwell {v₁ v₂ : C(Y, ℂ)} (hv : v₁.restrict K = v₂.restrict K) : θ v₁ = θ v₂ :=
    sub_eq_zero.mp <| by
      rw [← map_sub]
      exact hker (v₁ - v₂) fun y hy ↦ sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨y, hy⟩)
  let θ₀_lin : C(K, ℂ) →ₗ[ℂ] C(TopologicalSpace.GleasonCover X, ℂ) :=
    { toFun := fun u ↦ θ (hext u).choose
      map_add' := fun u₁ u₂ ↦ by
        rw [← map_add]; exact hwell <| by
          ext k
          simpa using congrArg₂ (· + ·) (DFunLike.congr_fun (hext u₁).choose_spec k)
            (DFunLike.congr_fun (hext u₂).choose_spec k) |>.symm |>
            (DFunLike.congr_fun (hext (u₁ + u₂)).choose_spec k).trans
      map_smul' := fun c u ↦ by
        rw [← map_smul, RingHom.id_apply]; exact hwell <| by
          ext k
          have hk : (hext u).choose k = u k := DFunLike.congr_fun (hext u).choose_spec k
          exact (DFunLike.congr_fun (hext (c • u)).choose_spec k).trans
            (by change c * u k = c * (hext u).choose k; rw [hk]) }
  have hθ₀_res (v : C(Y, ℂ)) : θ₀_lin (v.restrict K) = θ v :=
    hwell (hext (v.restrict K)).choose_spec
  have hθ₀_pos : ∀ u : C(K, ℂ), 0 ≤ u → 0 ≤ θ₀_lin u := fun u hu ↦ by
    obtain ⟨w, hw⟩ := hext (CFC.sqrt u)
    have hsq : (star w * w).restrict K = u := by
      ext k
      have hsa : star (CFC.sqrt u) = CFC.sqrt u :=
        (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg u)).star_eq
      have hwk : w k = CFC.sqrt u k := DFunLike.congr_fun hw k
      change star (w k) * w k = u k
      rw [hwk, ← ContinuousMap.star_apply, hsa, ← ContinuousMap.mul_apply,
        CFC.sqrt_mul_sqrt_self u hu]
    rw [← hsq, hθ₀_res]
    simpa only [map_zero] using OrderHomClass.mono θ (star_mul_self_nonneg w)
  let θ₀ : C(K, ℂ) →CP C(TopologicalSpace.GleasonCover X, ℂ) :=
    ContinuousMap.completelyPositiveOfPositive (PositiveLinearMap.mk₀ θ₀_lin hθ₀_pos)
  have hθ₀_apply (v : C(Y, ℂ)) : θ₀ (v.restrict K) = θ v := by
    rw [ContinuousMap.completelyPositiveOfPositive_apply]; exact hθ₀_res v
  have hθ₀_one : θ₀ 1 = 1 := by
    have h1 : (1 : C(Y, ℂ)).restrict K = 1 := rfl
    rw [← h1, hθ₀_apply, hθ1]
  let κK := ContinuousMap.gleasonCoverStarAlgHom K
  have hκK_inj : Injective κK := ContinuousMap.gleasonCoverStarAlgHom_injective K
  let SK : OperatorSubsystem C(TopologicalSpace.GleasonCover K, ℂ) :=
    OperatorSubsystem.ofStarSubalgebra κK.range
  have hexK (x : SK) : ∃ u : C(K, ℂ), κK u = (x : C(TopologicalSpace.GleasonCover K, ℂ)) :=
    (OperatorSubsystem.mem_ofStarSubalgebra κK.range x.1).mp x.2
  let invK : SK →ₗ[ℂ] (⊤ : OperatorSubsystem C(K, ℂ)) :=
    { toFun := fun x ↦ OperatorSubsystem.topEquiv C(K, ℂ) (hexK x).choose
      map_add' := fun x y ↦ by
        have heq : (hexK (x + y)).choose = (hexK x).choose + (hexK y).choose := hκK_inj <| by
          rw [map_add, (hexK x).choose_spec, (hexK y).choose_spec]
          exact (hexK (x + y)).choose_spec
        simp [heq, map_add]
      map_smul' := fun c x ↦ by
        have heq : (hexK (c • x)).choose = c • (hexK x).choose := hκK_inj <| by
          rw [map_smul, (hexK x).choose_spec]; exact (hexK (c • x)).choose_spec
        simp [heq, map_smul] }
  have hinvK_cp : OperatorSubsystem.IsCompletelyPositive invK := fun k M hM ↦ by
    let N : CStarMatrix (Fin k) (Fin k) C(K, ℂ) :=
      CStarMatrix.ofMatrix (Matrix.of fun i m ↦ (hexK (M i m)).choose)
    have hinjM : Injective (CStarMatrix.mapₙₐ (n := Fin k) κK.toNonUnitalStarAlgHom) :=
      fun M₁ M₂ h ↦ CStarMatrix.ext fun i m ↦ hκK_inj (CStarMatrix.ext_iff.mpr h i m)
    have hN1 : CStarMatrix.mapₙₐ κK.toNonUnitalStarAlgHom N = M.map SK.subtype :=
      CStarMatrix.ext fun i m ↦ (hexK (M i m)).choose_spec
    have hN_nonneg : 0 ≤ N :=
      (NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.mapₙₐ κK.toNonUnitalStarAlgHom) hinjM).mp
        (by rwa [map_zero, hN1])
    have hN2 : (M.map invK).map (⊤ : OperatorSubsystem C(K, ℂ)).subtype = N :=
      CStarMatrix.ext fun _ _ ↦ rfl
    rwa [hN2]
  let φK : SK →ₗ[ℂ] (⊤ : OperatorSubsystem C(TopologicalSpace.GleasonCover X, ℂ)) :=
    (OperatorSubsystem.mapTop θ₀.toLinearMap).comp invK
  have hφK_1 : OperatorSubsystem.IsUnital φK := Subtype.ext <| by
    let oneK : SK := ⟨κK 1, (OperatorSubsystem.mem_ofStarSubalgebra κK.range (κK 1)).mpr ⟨1, rfl⟩⟩
    have h1 : (1 : SK) = oneK := Subtype.ext (map_one κK).symm
    rw [h1, LinearMap.comp_apply, OperatorSubsystem.coe_mapTop]
    change θ₀ (hexK oneK).choose = 1
    rw [hκK_inj (hexK oneK).choose_spec, hθ₀_one]
  obtain ⟨θ₁, hθ₁_1, hθ₁_ext⟩ :=
    (ContinuousMap.isInjectiveCStarAlgebra (TopologicalSpace.GleasonCover X)).extend_universe
      SK φK hφK_1 ((OperatorSubsystem.isCompletelyPositive_mapTop θ₀).comp hinvK_cp)
  have hθ₁_κK (u : C(K, ℂ)) : θ₁ (κK u) = θ₀ u := by
    let x : SK := ⟨κK u, (OperatorSubsystem.mem_ofStarSubalgebra κK.range (κK u)).mpr ⟨u, rfl⟩⟩
    exact (hθ₁_ext x).trans
      (by change θ₀ (hexK x).choose = θ₀ u; rw [hκK_inj (hexK x).choose_spec])
  let hπ := hK.isIrreducibleMap_restrict hj_cont
  let e := hπ.gleasonCoverHomeomorph
  let Epull : C(TopologicalSpace.GleasonCover X, ℂ) →⋆ₐ[ℂ]
      C(TopologicalSpace.GleasonCover K, ℂ) :=
    ContinuousMap.compStarAlgHom' ℂ ℂ
      (e : C(TopologicalSpace.GleasonCover K, TopologicalSpace.GleasonCover X))
  let Θ : C(TopologicalSpace.GleasonCover X, ℂ) →CP C(TopologicalSpace.GleasonCover X, ℂ) :=
    cpComp θ₁ (cpOfStarAlgHom Epull)
  have hΘ_1 : Θ 1 = 1 := by change θ₁ (Epull 1) = 1; rw [map_one, hθ₁_1]
  have hΘ_fix (f : C(X, ℂ)) : Θ (ContinuousMap.gleasonCoverStarAlgHom X f) =
      ContinuousMap.gleasonCoverStarAlgHom X f := by
    have heq_pull : Epull (ContinuousMap.gleasonCoverStarAlgHom X f) =
        κK ((f.comp ⟨j, hj_cont⟩).restrict K) := by
      ext q
      simp only [Epull, κK, ContinuousMap.compStarAlgHom'_apply, ContinuousMap.comp_apply,
        ContinuousMap.gleasonCoverStarAlgHom_apply, ContinuousMap.restrict_apply,
        ContinuousMap.coe_mk]
      exact congrArg f (hπ.gleasonCoverMap_gleasonCoverHomeomorph q)
    change θ₁ (Epull (ContinuousMap.gleasonCoverStarAlgHom X f)) = _
    rw [heq_pull, hθ₁_κK, hθ₀_apply, hθ_fix]
  have heq_lift : Epull (gleasonLiftStarAlgHom hj_cont hK g) = κK (g.restrict K) := by
    ext q
    simp only [Epull, κK, ContinuousMap.compStarAlgHom'_apply, ContinuousMap.comp_apply,
      gleasonLiftStarAlgHom_apply, ContinuousMap.gleasonCoverStarAlgHom_apply,
      ContinuousMap.restrict_apply]
    change g (hπ.gleasonCoverLift (e q)).1 = g (TopologicalSpace.gleasonCoverMap K q).1
    rw [hπ.gleasonCoverLift_def (e q), e.symm_apply_apply]
  calc θ g = θ₀ (g.restrict K) := (hθ₀_apply g).symm
    _ = θ₁ (κK (g.restrict K)) := (hθ₁_κK _).symm
    _ = θ₁ (Epull (gleasonLiftStarAlgHom hj_cont hK g)) := by rw [heq_lift]
    _ = gleasonLiftStarAlgHom hj_cont hK g :=
      ContinuousMap.gleasonCoverStarAlgHom_rigid_cp Θ hΘ_1 hΘ_fix _

end GleasonLift

/-- **Pitts–Zarikian uniqueness characterization**: an injective unital $*$-homomorphism
$\iota : A \to_{\star\mathrm{a}} B$ between commutative unital $C^*$-algebras has a unique
pseudo-expectation if and only if `CharacterSpace.compContinuousMap ι` admits a unique minimal
closed surjecting subset $K \subseteq \mathrm{Spec}(B)$. -/
theorem hasUniquePseudoExpectation_iff_existsUnique_minimal {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) :
    HasUniquePseudoExpectation ι ↔
      ∃! K : Set (characterSpace ℂ B),
        IsMinimalSurjectingClosed (CharacterSpace.compContinuousMap ι) K := by
  let X := characterSpace ℂ A
  let Y := characterSpace ℂ B
  let jmap := CharacterSpace.compContinuousMap ι
  have hj_cont : Continuous jmap := jmap.continuous
  have hj_surj : Surjective jmap := surjective_compContinuousMap_of_injective hι
  let eA := gelfandStarTransform A
  let eB := gelfandStarTransform B
  let eI := CStarAlgebra.commInjectiveEnvelopeEquiv A
  have hnat (a : A) : eB (ι a) = (eA a).comp jmap :=
    DFunLike.congr_fun (gelfandStarTransform_naturality ι) a
  have hnat_symm (f : C(X, ℂ)) : eB.symm (f.comp jmap) = ι (eA.symm f) := eB.injective <| by
    change eB (eB.symm (f.comp jmap)) = eB (ι (eA.symm f))
    rw [eB.apply_symm_apply, hnat (eA.symm f), eA.apply_symm_apply]
  let mkPsExp : (Σ' θ' : C(Y, ℂ) →CP C(TopologicalSpace.GleasonCover X, ℂ),
      (∀ f : C(X, ℂ), θ' (f.comp jmap) = ContinuousMap.gleasonCoverStarAlgHom X f)) →
      PseudoExpectation ι := fun ⟨θ', hfix⟩ ↦
    { toCompletelyPositiveMap :=
        cpComp (cpOfStarAlgHom eI.symm.toStarAlgHom) (cpComp θ' (cpOfStarAlgHom eB.toStarAlgHom))
      map_inclusion' := fun a ↦ by
        change eI.symm (θ' (eB (ι a))) = CStarAlgebra.injectiveEnvelopeHom A a
        rw [hnat a, hfix (eA a)]
        exact eI.injective (by
          change eI (eI.symm _) = eI _
          rw [eI.apply_symm_apply,
            CStarAlgebra.commInjectiveEnvelopeEquiv_injectiveEnvelopeHom]) }
  refine ⟨fun huniq_ps ↦ ?_, fun huniq_K ↦ ?_⟩
  · obtain ⟨K₁, hK₁⟩ := exists_isMinimalSurjectingClosed hj_cont hj_surj
    refine ⟨K₁, hK₁, fun K₂ hK₂ ↦ by_contra fun hne ↦ ?_⟩
    have hnot_sub : ¬ K₁ ⊆ K₂ := fun hsub ↦
      hne (hK₂.eq_of_subset hK₁.isClosed hsub hK₁.image_eq_univ).symm
    obtain ⟨y₁, hy₁_K₁, hy₁_notK₂⟩ := not_subset.mp hnot_sub
    obtain ⟨g₀, hg₀_0, hg₀_1, -⟩ := exists_continuous_zero_one_of_isClosed
      hK₂.isClosed isClosed_singleton (Set.disjoint_singleton_right.mpr hy₁_notK₂)
    let g : C(Y, ℂ) := ⟨fun y ↦ (g₀ y : ℂ), Complex.continuous_ofReal.comp g₀.continuous⟩
    let θ₁ := mkPsExp ⟨cpOfStarAlgHom (gleasonLiftStarAlgHom hj_cont hK₁),
      fun f ↦ gleasonLiftStarAlgHom_comp hj_cont hK₁ f⟩
    let θ₂ := mkPsExp ⟨cpOfStarAlgHom (gleasonLiftStarAlgHom hj_cont hK₂),
      fun f ↦ gleasonLiftStarAlgHom_comp hj_cont hK₂ f⟩
    have hθ_eq : θ₁ = θ₂ :=
      (hasUniquePseudoExpectation_iff_nonempty_and_subsingleton.mp huniq_ps).2.elim θ₁ θ₂
    have heval := congrArg eI (DFunLike.congr_fun hθ_eq (eB.symm g))
    change eI (eI.symm (gleasonLiftStarAlgHom hj_cont hK₁ (eB (eB.symm g)))) =
      eI (eI.symm (gleasonLiftStarAlgHom hj_cont hK₂ (eB (eB.symm g)))) at heval
    simp only [eI.apply_symm_apply, eB.apply_symm_apply] at heval
    have hz₂ : gleasonLiftStarAlgHom hj_cont hK₂ g = 0 :=
      (gleasonLiftStarAlgHom_eq_zero_iff hj_cont hK₂ g).mpr fun y hy ↦ by simp [g, hg₀_0 hy]
    have hnz₁ : gleasonLiftStarAlgHom hj_cont hK₁ g ≠ 0 := fun hz₁ ↦ by
      have h := (gleasonLiftStarAlgHom_eq_zero_iff hj_cont hK₁ g).mp hz₁ y₁ hy₁_K₁
      have h1 : g y₁ = 1 := by change (g₀ y₁ : ℂ) = 1; simp [hg₀_1 rfl]
      exact one_ne_zero (h1.symm.trans h)
    exact hnz₁ (heval.trans hz₂)
  · rw [hasUniquePseudoExpectation_iff_nonempty_and_subsingleton]
    refine ⟨nonempty_pseudoExpectation hι, ⟨fun θ₁ θ₂ ↦ ?_⟩⟩
    rcases huniq_K with ⟨K, hK, hK_uniq⟩
    have hu : ∃! K' : Set Y, IsMinimalSurjectingClosed jmap K' := ⟨K, hK, hK_uniq⟩
    have toLift (θ : PseudoExpectation ι) (g : C(Y, ℂ)) :
        eI (θ (eB.symm g)) = gleasonLiftStarAlgHom hj_cont hK g := by
      let θ' : C(Y, ℂ) →CP C(TopologicalSpace.GleasonCover X, ℂ) :=
        cpComp (cpOfStarAlgHom eI.toStarAlgHom)
          (cpComp θ.toCompletelyPositiveMap (cpOfStarAlgHom eB.symm.toStarAlgHom))
      have hθ'_1 : θ' 1 = 1 := by
        change eI (θ (eB.symm 1)) = 1; rw [map_one, map_one, map_one]
      have hθ'_fix (f : C(X, ℂ)) :
          θ' (f.comp jmap) = ContinuousMap.gleasonCoverStarAlgHom X f := by
        change eI (θ (eB.symm (f.comp jmap))) = _
        rw [hnat_symm f, θ.map_inclusion,
          CStarAlgebra.commInjectiveEnvelopeEquiv_injectiveEnvelopeHom, eA.apply_symm_apply]
      exact ucp_eq_gleasonLiftStarAlgHom_of_unique_minimal hj_cont hK hu θ' hθ'_1 hθ'_fix g
    refine DFunLike.ext θ₁ θ₂ fun b ↦ eI.injective ?_
    change eI (θ₁ b) = eI (θ₂ b)
    have hb : b = eB.symm (eB b) := (eB.symm_apply_apply b).symm
    rw [hb, toLift θ₁ (eB b), toLift θ₂ (eB b)]

/-- When an injective unital abelian $C^*$-inclusion $\iota : A \to_{\star\mathrm{a}} B$ has a
unique pseudo-expectation, that unique pseudo-expectation upgrades to a unital $*$-homomorphism
$E : B \to_{\star\mathrm{a}} I(A)$ whose kernel consists of the elements vanishing on the unique
minimal closed surjecting set $K \subseteq \mathrm{Spec}(B)$. -/
theorem exists_unique_pseudoExpectation_starAlgHom {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) (huniq : HasUniquePseudoExpectation ι) :
    ∃ (E : B →⋆ₐ[ℂ] CStarAlgebra.InjectiveEnvelope A) (K : Set (characterSpace ℂ B)),
      IsMinimalSurjectingClosed (CharacterSpace.compContinuousMap ι) K ∧
      (∀ a : A, E (ι a) = CStarAlgebra.injectiveEnvelopeHom A a) ∧
      (∀ θ : PseudoExpectation ι, ∀ b : B, θ b = E b) ∧
      (∀ b : B, E b = 0 ↔ ∀ y ∈ K, gelfandStarTransform B b y = 0) := by
  rcases (hasUniquePseudoExpectation_iff_existsUnique_minimal hι).mp huniq with ⟨K, hK, _⟩
  let jmap := CharacterSpace.compContinuousMap ι
  let eA := gelfandStarTransform A
  let eB := gelfandStarTransform B
  let eI := CStarAlgebra.commInjectiveEnvelopeEquiv A
  let E : B →⋆ₐ[ℂ] CStarAlgebra.InjectiveEnvelope A :=
    eI.symm.toStarAlgHom.comp ((gleasonLiftStarAlgHom jmap.continuous hK).comp eB.toStarAlgHom)
  have hE_inc (a : A) : E (ι a) = CStarAlgebra.injectiveEnvelopeHom A a := by
    have hnat : eB (ι a) = (eA a).comp ⟨⇑jmap, jmap.continuous⟩ :=
      DFunLike.congr_fun (gelfandStarTransform_naturality ι) a
    change eI.symm (gleasonLiftStarAlgHom jmap.continuous hK (eB (ι a))) = _
    rw [hnat, gleasonLiftStarAlgHom_comp]
    exact eI.injective (by
      change eI (eI.symm _) = eI _
      rw [eI.apply_symm_apply, CStarAlgebra.commInjectiveEnvelopeEquiv_injectiveEnvelopeHom])
  let θE : PseudoExpectation ι := ⟨cpOfStarAlgHom E, hE_inc⟩
  have hsub := (hasUniquePseudoExpectation_iff_nonempty_and_subsingleton.mp huniq).2
  refine ⟨E, K, hK, hE_inc, fun θ b ↦ DFunLike.congr_fun (hsub.elim θ θE) b, fun b ↦ ?_⟩
  change eI.symm (gleasonLiftStarAlgHom jmap.continuous hK (eB b)) = 0 ↔ _
  rw [map_eq_zero_iff eI.symm eI.symm.injective, gleasonLiftStarAlgHom_eq_zero_iff]

/-! ### 4. Abelian Implication Chain, Split-Interval Counterexample, and Separable Equivalence -/

/-- For an injective unital $*$-homomorphism $\iota : A \to_{\star\mathrm{a}} B$ between
commutative unital $C^*$-algebras, the almost extension property implies existence of a unique
pseudo-expectation. -/
theorem HasAlmostExtensionProperty.hasUniquePseudoExpectation {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) (haep : HasAlmostExtensionProperty ι) :
    HasUniquePseudoExpectation ι := by
  rw [hasUniquePseudoExpectation_iff_existsUnique_minimal hι]
  exact existsUnique_isMinimalSurjectingClosed_of_dense_singleton_fibers
    (CharacterSpace.compContinuousMap ι).continuous
    (hasAlmostExtensionProperty_iff_dense_singleton_fibers.mp haep)

/-- Unital abelian $C^*$-inclusion $C([0, 1], \mathbb{C}) \to_{\star\mathrm{a}}
C(\ddot{\mathbb{I}}, \mathbb{C})$ induced by `splitIntervalProj`. -/
noncomputable def splitIntervalInclusion :
    C(Set.Icc (0 : ℝ) 1, ℂ) →⋆ₐ[ℂ] C(SplitIntervalSpace, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ ⟨splitIntervalProj, continuous_splitIntervalProj⟩

/-- Equational unfolding of `splitIntervalInclusion`. -/
theorem splitIntervalInclusion_def :
    splitIntervalInclusion = ContinuousMap.compStarAlgHom' ℂ ℂ
      ⟨splitIntervalProj, continuous_splitIntervalProj⟩ := by rfl

/-- Pointwise evaluation of `splitIntervalInclusion`. -/
@[simp, grind =]
theorem splitIntervalInclusion_apply (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (p : SplitIntervalSpace) :
    splitIntervalInclusion f p = f (splitIntervalProj p) := by rfl

/-- `splitIntervalInclusion` is injective. -/
theorem injective_splitIntervalInclusion : Injective splitIntervalInclusion := fun _ _ h ↦ by
  ext x; obtain ⟨p, rfl⟩ := surjective_splitIntervalProj x; exact DFunLike.congr_fun h p

private lemma isMinimalSurjectingClosed_conj_homeomorph {Y₁ Y₂ X₁ X₂ : Type*}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace X₁] [TopologicalSpace X₂]
    {j₁ : Y₁ → X₁} {j₂ : Y₂ → X₂} (eY : Y₁ ≃ₜ Y₂) (eX : X₁ ≃ₜ X₂)
    (hcomm : ∀ y : Y₁, j₂ (eY y) = eX (j₁ y)) (K : Set Y₁) :
    IsMinimalSurjectingClosed j₂ (eY '' K) ↔ IsMinimalSurjectingClosed j₁ K := by
  have himg (F : Set Y₁) : j₂ '' (eY '' F) = Set.univ ↔ j₁ '' F = Set.univ := by
    have heq : j₂ '' (eY '' F) = eX '' (j₁ '' F) := by
      ext z; simp only [mem_image, exists_exists_and_eq_and, hcomm]
    rw [heq]
    exact ⟨fun h ↦ eq_univ_of_forall fun x ↦ by
        obtain ⟨x', hx', hx'eq⟩ := h.symm ▸ mem_univ (eX x)
        exact eX.injective hx'eq ▸ hx',
      fun h ↦ by rw [h, image_univ, eX.surjective.range_eq]⟩
  rw [isMinimalSurjectingClosed_iff, isMinimalSurjectingClosed_iff]
  refine ⟨fun ⟨hKc, him, hmin⟩ ↦ ⟨eY.isClosed_image.mp hKc, (himg K).mp him,
      fun F hFc hFK hFim ↦ ?_⟩,
    fun ⟨hKc, him, hmin⟩ ↦ ⟨eY.isClosed_image.mpr hKc, (himg K).mpr him,
      fun F' hF'c hF'K hF'im ↦ ?_⟩⟩
  · have heq := hmin (eY '' F) (eY.isClosed_image.mpr hFc) (image_mono hFK) ((himg F).mpr hFim)
    simpa [Set.preimage_image_eq _ eY.injective] using congrArg (Set.preimage eY) heq
  · have hsub : eY ⁻¹' F' ⊆ K := fun y hy ↦ by
      obtain ⟨y', hy'K, hy'eq⟩ := hF'K hy; exact eY.injective hy'eq ▸ hy'K
    have him' : j₂ '' (eY '' (eY ⁻¹' F')) = Set.univ := by
      rwa [image_preimage_eq _ eY.surjective]
    have heq := hmin (eY ⁻¹' F') (hF'c.preimage eY.continuous) hsub ((himg _).mp him')
    simpa [image_preimage_eq _ eY.surjective] using congrArg (Set.image eY) heq

/-- The split-interval $C^*$-inclusion `splitIntervalInclusion` admits a unique
pseudo-expectation. -/
theorem hasUniquePseudoExpectation_splitIntervalInclusion :
    HasUniquePseudoExpectation splitIntervalInclusion := by
  rw [hasUniquePseudoExpectation_iff_existsUnique_minimal injective_splitIntervalInclusion]
  let eY := CharacterSpace.homeoEval SplitIntervalSpace ℂ
  let eX := CharacterSpace.homeoEval (Set.Icc (0 : ℝ) 1) ℂ
  have hcomm (p : SplitIntervalSpace) :
      CharacterSpace.compContinuousMap splitIntervalInclusion (eY p) = eX (splitIntervalProj p) :=
    (DFunLike.congr_fun (CharacterSpace.homeoEval_naturality
      (𝕜 := ℂ) ⟨splitIntervalProj, continuous_splitIntervalProj⟩) p).symm
  rcases existsUnique_isMinimalSurjectingClosed_splitIntervalProj with ⟨K, hK, hK_uniq⟩
  refine ⟨eY '' K,
    (isMinimalSurjectingClosed_conj_homeomorph eY eX hcomm K).mpr hK, fun K' hK' ↦ ?_⟩
  have hpre : IsMinimalSurjectingClosed splitIntervalProj (eY ⁻¹' K') := by
    refine (isMinimalSurjectingClosed_conj_homeomorph eY eX hcomm (eY ⁻¹' K')).mp ?_
    rwa [image_preimage_eq _ eY.surjective]
  rw [← hK_uniq (eY ⁻¹' K') hpre, image_preimage_eq _ eY.surjective]

/-- The split-interval $C^*$-inclusion `splitIntervalInclusion` does not have the almost extension
property. -/
theorem not_hasAlmostExtensionProperty_splitIntervalInclusion :
    ¬ HasAlmostExtensionProperty splitIntervalInclusion := by
  rw [hasAlmostExtensionProperty_iff_dense_singleton_fibers]
  let eY := CharacterSpace.homeoEval SplitIntervalSpace ℂ
  let eX := CharacterSpace.homeoEval (Set.Icc (0 : ℝ) 1) ℂ
  have hcomm (p : SplitIntervalSpace) :
      CharacterSpace.compContinuousMap splitIntervalInclusion (eY p) = eX (splitIntervalProj p) :=
    (DFunLike.congr_fun (CharacterSpace.homeoEval_naturality
      (𝕜 := ℂ) ⟨splitIntervalProj, continuous_splitIntervalProj⟩) p).symm
  have hfib (x : Set.Icc (0 : ℝ) 1) :
      (CharacterSpace.compContinuousMap splitIntervalInclusion ⁻¹' {eX x}).encard =
        (splitIntervalProj ⁻¹' {x}).encard := by
    have himg : eY '' (splitIntervalProj ⁻¹' {x}) =
        CharacterSpace.compContinuousMap splitIntervalInclusion ⁻¹' {eX x} := by
      ext q
      simp only [mem_image, mem_preimage, mem_singleton_iff]
      refine ⟨?_, fun hq ↦ ⟨eY.symm q, ?_, eY.apply_symm_apply q⟩⟩
      · rintro ⟨p, hp, rfl⟩; rw [hcomm p, hp]
      · exact eX.injective (by rw [← hcomm (eY.symm q), eY.apply_symm_apply, hq])
    rw [← himg, eY.injective.encard_image]
  rw [← dense_preimage_homeomorph eX]
  have heq : eX ⁻¹' {z |
      (CharacterSpace.compContinuousMap splitIntervalInclusion ⁻¹' {z}).encard = 1} =
      {x : Set.Icc (0 : ℝ) 1 | (splitIntervalProj ⁻¹' {x}).encard = 1} :=
    Set.ext fun x ↦ by simp [hfib x]
  rw [heq]; exact not_dense_singleton_fibers_splitIntervalProj

/-- For a compact Hausdorff space $Y$, the Banach space $C(Y, \mathbb{C})$ is separable if and
only if $Y$ is metrizable. -/
theorem compact_t2_separableSpace_continuousMap_iff_metrizableSpace {Y : Type u}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    TopologicalSpace.SeparableSpace C(Y, ℂ) ↔ TopologicalSpace.MetrizableSpace Y := by
  refine ⟨fun hsep ↦ ?_, fun hmet ↦ ?_⟩
  · obtain ⟨f, hf_dense⟩ := TopologicalSpace.exists_dense_seq C(Y, ℂ)
    let Φ : Y → (ℕ → ℂ) := fun y n ↦ f n y
    have hΦ_cont : Continuous Φ := continuous_pi fun n ↦ (f n).continuous
    have hΦ_inj : Injective Φ := fun y₁ y₂ hy ↦ by
      by_contra hne
      obtain ⟨g₀, hg₀_0, hg₀_1, -⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := y₁)) (isClosed_singleton (x := y₂))
        (Set.disjoint_singleton.mpr hne)
      let g : C(Y, ℂ) := ⟨fun y ↦ (g₀ y : ℂ), Complex.continuous_ofReal.comp g₀.continuous⟩
      obtain ⟨_, ⟨n, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (hf_dense.closure_eq ▸ mem_univ g) (1 / 2) (by norm_num)
      have hd₁ : dist (g y₁) (f n y₁) < 1 / 2 :=
        (ContinuousMap.dist_apply_le_dist y₁).trans_lt hdist
      have hd₂ : dist (f n y₂) (g y₂) < 1 / 2 := by
        rw [dist_comm]; exact (ContinuousMap.dist_apply_le_dist y₂).trans_lt hdist
      have h01 : dist (g y₁) (g y₂) = 1 := by
        have h1 : g y₁ = 0 := by change (g₀ y₁ : ℂ) = 0; simp [hg₀_0 rfl]
        have h2 : g y₂ = 1 := by change (g₀ y₂ : ℂ) = 1; simp [hg₀_1 rfl]
        rw [h1, h2]; simp
      have hfn : f n y₁ = f n y₂ := congrFun hy n
      have htri : dist (g y₁) (g y₂) ≤ dist (g y₁) (f n y₁) + dist (f n y₂) (g y₂) := by
        rw [hfn]; exact dist_triangle (g y₁) (f n y₂) (g y₂)
      linarith
    exact hΦ_cont.isClosedEmbedding hΦ_inj |>.isEmbedding.metrizableSpace
  · let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
    exact inferInstance

/-- **Operator-algebraic generalized Whyburn theorem for separable abelian $C^*$-inclusions**:
for an injective unital $*$-homomorphism $\iota : A \to_{\star\mathrm{a}} B$ between commutative
unital $C^*$-algebras with $B$ separable, the almost extension property holds if and only if
$\iota$ has a unique pseudo-expectation. -/
theorem hasAlmostExtensionProperty_iff_hasUniquePseudoExpectation_of_separable
    {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [TopologicalSpace.SeparableSpace B] {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) :
    HasAlmostExtensionProperty ι ↔ HasUniquePseudoExpectation ι := by
  have hsep_CB : TopologicalSpace.SeparableSpace C(characterSpace ℂ B, ℂ) :=
    (gelfandStarTransform B).surjective.denseRange.separableSpace
      (gelfandTransform_isometry B).continuous
  have _ : TopologicalSpace.MetrizableSpace (characterSpace ℂ B) :=
    compact_t2_separableSpace_continuousMap_iff_metrizableSpace.mp hsep_CB
  have hiso_ι : Isometry ι :=
    AddMonoidHomClass.isometry_of_norm ι (NonUnitalStarAlgHom.norm_map ι.toNonUnitalStarAlgHom hι)
  have _ : SecondCountableTopology A := hiso_ι.isEmbedding.secondCountableTopology
  have hsep_CA : TopologicalSpace.SeparableSpace C(characterSpace ℂ A, ℂ) :=
    (gelfandStarTransform A).surjective.denseRange.separableSpace
      (gelfandTransform_isometry A).continuous
  have _ : TopologicalSpace.MetrizableSpace (characterSpace ℂ A) :=
    compact_t2_separableSpace_continuousMap_iff_metrizableSpace.mp hsep_CA
  let _ : MetricSpace (characterSpace ℂ A) :=
    TopologicalSpace.metrizableSpaceMetric (characterSpace ℂ A)
  let _ : MetricSpace (characterSpace ℂ B) :=
    TopologicalSpace.metrizableSpaceMetric (characterSpace ℂ B)
  rw [hasAlmostExtensionProperty_iff_dense_singleton_fibers,
    hasUniquePseudoExpectation_iff_existsUnique_minimal hι,
    generalized_whyburn (CharacterSpace.compContinuousMap ι).continuous
      (surjective_compContinuousMap_of_injective hι)]

end Papers.arxiv_2011_13460
