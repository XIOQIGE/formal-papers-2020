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

public import Papers.arxiv_2011_13460.AperiodicBimodule
public import Papers.arxiv_2011_13460.PseudoExpectation

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.Topology.UrysohnsLemma

/-!
# Aperiodicity for Abelian $C^*$-Inclusions

This module formalizes the characterization of aperiodicity for unital abelian $C^*$-inclusions in
terms of unique pseudo-expectations, the separable abelian equivalence diagram, and concrete
separating abelian $C^*$-inclusion witnesses under standard Lean axioms:

1. **Invariance under $*$-isomorphisms and injective-envelope aperiodicity**: invariance of
   `IsAperiodicInclusion` under intertwining $*$-isomorphisms (`isAperiodicInclusion_congr`) and
   aperiodicity of $\mathcal{A} \hookrightarrow I(\mathcal{A})$ for commutative unital
   $C^*$-algebras (`isAperiodicInclusion_injectiveEnvelopeHom`).
2. **Closed hereditary $C^*$-subalgebras of $C(X, \mathbb{C})$**: the subalgebra of continuous
   functions vanishing on $F \subseteq X$ (`vanishingStarSubalgebra`) and identification of every
   $D \in \mathbb{H}(C(X, \mathbb{C}))$ with `vanishingStarSubalgebra F` for a proper closed
   subset $F \subsetneq X$ (`exists_closed_vanishing_of_isNonzeroHereditary`).
3. **Equivalence of aperiodicity and unique pseudo-expectations**: both directions of the abelian
   characterization (`HasUniquePseudoExpectation.isAperiodicInclusion`,
   `IsAperiodicInclusion.hasUniquePseudoExpectation`, `aperiodic_iff_hasUniquePseudoExpectation`),
   $\mathrm{AEP} \implies \text{aperiodicity}$
   (`HasAlmostExtensionProperty.isAperiodicInclusion`), and the separable abelian `List.TFAE`
   equivalence (`separable_abelian_inclusion_tfae`).
4. **Concrete separating abelian $C^*$-inclusion witnesses**: aperiodicity without AEP on the
   split-interval inclusion (`isAperiodicInclusion_splitIntervalInclusion`) and the separable
   abelian L-shaped inclusion (`lShapedInclusion`) satisfying AEP, aperiodicity, and unique
   pseudo-expectation while failing PEP (`not_hasPureExtensionProperty_lShapedInclusion`).

## Source correspondence

In `main.tex`:
- Section 1 (`main.tex:116–152`, Example 1.1 and implication diagram):
  `separable_abelian_inclusion_tfae`, `lShapedInclusion`, `injective_lShapedInclusion`,
  `separableSpace_continuousMap_lShapedSpace`, `hasAlmostExtensionProperty_lShapedInclusion`,
  `isAperiodicInclusion_lShapedInclusion`, `hasUniquePseudoExpectation_lShapedInclusion`,
  `not_hasPureExtensionProperty_lShapedInclusion`.
- Section 6 (`main.tex:307–353`, Theorem 6.2  and `[KM2020, Remark 3.17]`):
  `isAperiodicInclusion_congr`, `isAperiodicInclusion_injectiveEnvelopeHom`,
  `vanishingStarSubalgebra`, `isNonzeroHereditary_vanishingStarSubalgebra`,
  `exists_closed_vanishing_of_isNonzeroHereditary`,
  `HasUniquePseudoExpectation.isAperiodicInclusion`,
  `IsAperiodicInclusion.hasUniquePseudoExpectation`, `aperiodic_iff_hasUniquePseudoExpectation`,
  `HasAlmostExtensionProperty.isAperiodicInclusion`,
  `isAperiodicInclusion_splitIntervalInclusion`.
-/

public section

namespace Papers.arxiv_2011_13460

open Filter Function Set Topology WeakDual
open scoped ComplexOrder CStarAlgebra

universe u v

/-! ### 1. $*$-Isomorphism Invariance and Aperiodicity of $\mathcal{A} \hookrightarrow I$ -/

private theorem eq_zero_of_mem_bot_subalgebra {B : Type*} [NonUnitalCStarAlgebra B]
    {x : B} (hx : x ∈ (⊥ : NonUnitalStarSubalgebra ℂ B)) : x = 0 :=
  (bot_le : (⊥ : NonUnitalStarSubalgebra ℂ B) ≤
    { carrier := {0}, mul_mem' := by rintro _ _ rfl rfl; exact mul_zero 0,
      add_mem' := by rintro _ _ rfl rfl; exact add_zero 0, zero_mem' := rfl,
      smul_mem' := by rintro c _ rfl; exact smul_zero c,
      star_mem' := by rintro _ rfl; exact star_zero B }) hx

private theorem norm_starAlgHom_le_self {C D : Type*} [CStarAlgebra C] [CStarAlgebra D]
    (φ : C →⋆ₐ[ℂ] D) (x : C) : ‖φ x‖ ≤ ‖x‖ := by
  let ψ := φ.toNonUnitalStarAlgHom
  have hmk : ψ.quotientKerHom (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker ψ) x) = φ x :=
    ψ.quotientKerHom_mk x
  rw [← hmk, ψ.isometry_quotientKerHom.norm_map_of_map_zero (map_zero _)]
  exact TwoSidedIdeal.Quotient.norm_mk_le (TwoSidedIdeal.ker ψ) x

private theorem norm_starAlgEquiv_eq {C D : Type*} [CStarAlgebra C] [CStarAlgebra D]
    (e : C ≃⋆ₐ[ℂ] D) (x : C) : ‖e x‖ = ‖x‖ := by
  refine le_antisymm (norm_starAlgHom_le_self e.toStarAlgHom x) ?_
  have h := norm_starAlgHom_le_self e.symm.toStarAlgHom (e x)
  change ‖e.symm (e x)‖ ≤ ‖e x‖ at h; rwa [e.symm_apply_apply] at h

private theorem mem_posNormOneSet_starAlgEquiv {A A' : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
    (e : A ≃⋆ₐ[ℂ] A') (a : A) : e a ∈ posNormOneSet A' ↔ a ∈ posNormOneSet A := by
  rw [mem_posNormOneSet_iff, mem_posNormOneSet_iff]
  have h0 : 0 ≤ e a ↔ 0 ≤ a := by
    rw [← map_zero e]
    exact NonUnitalStarAlgHom.map_le_map_iff e.toNonUnitalStarAlgHom e.injective
  have hn : ‖e a‖ = ‖a‖ := NonUnitalStarAlgHom.norm_map e.toNonUnitalStarAlgHom e.injective a
  rw [h0, hn]

private theorem isNonzeroHereditary_map_starAlgEquiv {A A' : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
    (e : A ≃⋆ₐ[ℂ] A') {D : NonUnitalStarSubalgebra ℂ A} (hD : IsNonzeroHereditary D) :
    IsNonzeroHereditary (D.map e.toNonUnitalStarAlgHom) := by
  have hiso_symm : Isometry e.symm := AddMonoidHomClass.isometry_of_norm e.symm
    (NonUnitalStarAlgHom.norm_map e.symm.toNonUnitalStarAlgHom e.symm.injective)
  have hset : (D.map e.toNonUnitalStarAlgHom : Set A') = e.symm ⁻¹' (D : Set A) := by
    ext x; change (∃ a ∈ D, e a = x) ↔ e.symm x ∈ D
    exact ⟨by rintro ⟨a, ha, rfl⟩; rwa [e.symm_apply_apply],
      fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
  have hmem (x : A') : x ∈ D.map e.toNonUnitalStarAlgHom ↔ e.symm x ∈ D := by
    change x ∈ (D.map e.toNonUnitalStarAlgHom : Set A') ↔ e.symm x ∈ D; rw [hset]; rfl
  have hclosed : IsClosed (D.map e.toNonUnitalStarAlgHom : Set A') :=
    hset ▸ hD.isClosed.preimage hiso_symm.continuous
  have hhered : (D.map e.toNonUnitalStarAlgHom).IsHereditary := by
    refine NonUnitalStarSubalgebra.isHereditary_iff.mpr ⟨hclosed, fun a' b' hb' ha'0 hab' ↦ ?_⟩
    have ha0 : 0 ≤ e.symm a' := (NonUnitalStarAlgHom.map_le_map_iff
      e.toNonUnitalStarAlgHom e.injective).mp
      (by change e 0 ≤ e (e.symm a'); rwa [map_zero, e.apply_symm_apply])
    have hab : e.symm a' ≤ e.symm b' := (NonUnitalStarAlgHom.map_le_map_iff
      e.toNonUnitalStarAlgHom e.injective).mp
      (by change e (e.symm a') ≤ e (e.symm b'); rwa [e.apply_symm_apply, e.apply_symm_apply])
    exact (hmem a').mpr (hD.isHereditary.mem_of_nonneg_of_le ((hmem b').mp hb') ha0 hab)
  have hne : D.map e.toNonUnitalStarAlgHom ≠ ⊥ := by
    obtain ⟨d₀, hd₀D, hd₀_pos⟩ := hD.exists_mem_posNormOneSet
    intro hbot
    have hmem₀ : e d₀ ∈ (⊥ : NonUnitalStarSubalgebra ℂ A') := hbot ▸ ⟨d₀, hd₀D, rfl⟩
    exact ne_zero_of_mem_posNormOneSet ((mem_posNormOneSet_starAlgEquiv e d₀).mpr hd₀_pos)
      (eq_zero_of_mem_bot_subalgebra hmem₀)
  exact isNonzeroHereditary_iff.mpr ⟨hclosed, hhered, hne⟩

private theorem isAperiodicInclusion_of_starAlgEquiv {A A' B B' : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
    [CStarAlgebra B] [CStarAlgebra B'] {ι : A →⋆ₐ[ℂ] B} {ι' : A' →⋆ₐ[ℂ] B'}
    (eA : A ≃⋆ₐ[ℂ] A') (eB : B ≃⋆ₐ[ℂ] B') (hcomm : ∀ a : A, eB (ι a) = ι' (eA a))
    (hι' : IsAperiodicInclusion ι') : IsAperiodicInclusion ι := by
  rw [isAperiodicInclusion_iff] at hι' ⊢; intro b ε hε D hD
  obtain ⟨d', hd'D', hd'_pos, a', hlt⟩ :=
    hι' (eB b) ε hε (D.map eA.toNonUnitalStarAlgHom) (isNonzeroHereditary_map_starAlgEquiv eA hD)
  rcases hd'D' with ⟨d, hdD, rfl⟩
  refine ⟨d, hdD, (mem_posNormOneSet_starAlgEquiv eA d).mp hd'_pos, eA.symm a', ?_⟩
  rw [← norm_starAlgEquiv_eq eB (ι d * b * ι d - ι (eA.symm a'))]
  have heq : eB (ι d * b * ι d - ι (eA.symm a')) = ι' (eA d) * eB b * ι' (eA d) - ι' a' := by
    rw [map_sub, map_mul, map_mul, hcomm d, hcomm (eA.symm a'), eA.apply_symm_apply]
  rwa [heq]

/-- Two unital $C^*$-inclusions intertwined by unital $*$-isomorphisms have equivalent
aperiodicity. -/
theorem isAperiodicInclusion_congr {A A' B B' : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
    [CStarAlgebra B] [CStarAlgebra B'] {ι : A →⋆ₐ[ℂ] B} {ι' : A' →⋆ₐ[ℂ] B'}
    (eA : A ≃⋆ₐ[ℂ] A') (eB : B ≃⋆ₐ[ℂ] B') (hcomm : ∀ a : A, eB (ι a) = ι' (eA a)) :
    IsAperiodicInclusion ι ↔ IsAperiodicInclusion ι' := by
  refine ⟨fun hι ↦ isAperiodicInclusion_of_starAlgEquiv eA.symm eB.symm (fun a' ↦ ?_) hι,
    isAperiodicInclusion_of_starAlgEquiv eA eB hcomm⟩
  exact eB.injective <| by
    change eB (eB.symm (ι' a')) = eB (ι (eA.symm a'))
    rw [eB.apply_symm_apply, hcomm (eA.symm a'), eA.apply_symm_apply]

/-- For every commutative unital $C^*$-algebra $\mathcal{A}$, the canonical embedding
$\mathcal{A} \hookrightarrow I(\mathcal{A})$ into Hamana's injective envelope is an aperiodic
$C^*$-inclusion. -/
theorem isAperiodicInclusion_injectiveEnvelopeHom (A : Type u)
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsAperiodicInclusion (CStarAlgebra.injectiveEnvelopeHom A) :=
  (isAperiodicInclusion_congr (gelfandStarTransform A)
    (CStarAlgebra.commInjectiveEnvelopeEquiv A)
    fun a ↦ CStarAlgebra.commInjectiveEnvelopeEquiv_injectiveEnvelopeHom a).mpr
    (isAperiodicInclusion_gleasonCoverStarAlgHom (characterSpace ℂ A))

/-! ### 2. Closed Hereditary $C^*$-Subalgebras of $C(X, \mathbb{C})$ -/

/-- The non-unital $*$-subalgebra $\{f \in C(X, \mathbb{C}) \mid \forall x \in F,\, f(x) = 0\}$ of
continuous functions vanishing on $F \subseteq X$. -/
def vanishingStarSubalgebra {X : Type*} [TopologicalSpace X] (F : Set X) :
    NonUnitalStarSubalgebra ℂ C(X, ℂ) where
  carrier := {f : C(X, ℂ) | ∀ x ∈ F, f x = 0}
  mul_mem' ha hb x hx := by simp [ha x hx]
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha x hx := by simp [ha x hx]
  star_mem' ha x hx := by simp [ha x hx]

/-- Equational unfolding of `vanishingStarSubalgebra` as a set. -/
theorem vanishingStarSubalgebra_def {X : Type*} [TopologicalSpace X] (F : Set X) :
    (vanishingStarSubalgebra F : Set C(X, ℂ)) = {f : C(X, ℂ) | ∀ x ∈ F, f x = 0} := by rfl

/-- Membership characterization for `vanishingStarSubalgebra`. -/
@[simp, grind =]
theorem mem_vanishingStarSubalgebra_iff {X : Type*} [TopologicalSpace X] {F : Set X}
    {f : C(X, ℂ)} : f ∈ vanishingStarSubalgebra F ↔ ∀ x ∈ F, f x = 0 := by rfl

/-- For every proper closed subset $F \subsetneq X$ of a compact Hausdorff space $X$,
`vanishingStarSubalgebra F` is a nonzero hereditary $C^*$-subalgebra of $C(X, \mathbb{C})$. -/
theorem isNonzeroHereditary_vanishingStarSubalgebra {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {F : Set X} (hF_closed : IsClosed F) (hF_ne : F ≠ Set.univ) :
    IsNonzeroHereditary (vanishingStarSubalgebra F) := by
  have hset : (vanishingStarSubalgebra F : Set C(X, ℂ)) =
      (ContinuousMap.idealOfSet ℂ Fᶜ : Set C(X, ℂ)) :=
    Set.ext fun f ↦ by simp [mem_vanishingStarSubalgebra_iff, ContinuousMap.mem_idealOfSet]
  have hclosed : IsClosed (vanishingStarSubalgebra F : Set C(X, ℂ)) :=
    hset ▸ ContinuousMap.idealOfSet_closed ℂ Fᶜ
  have hhered : (vanishingStarSubalgebra F).IsHereditary :=
    NonUnitalStarSubalgebra.isHereditary_iff.mpr ⟨hclosed, fun a b hb ha0 hab x hx ↦
      le_antisymm (by simpa [hb x hx] using ContinuousMap.le_def.mp hab x)
        (ContinuousMap.le_def.mp ha0 x)⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ F := not_forall.mp fun h ↦ hF_ne (eq_univ_of_forall h)
  obtain ⟨f₀, hf₀_0, hf₀_1, -⟩ := exists_continuous_zero_one_of_isClosed hF_closed
    isClosed_singleton (Set.disjoint_singleton_right.mpr hx₀)
  let f : C(X, ℂ) := ⟨fun x ↦ (f₀ x : ℂ), Complex.continuous_ofReal.comp f₀.continuous⟩
  have hf_mem : f ∈ vanishingStarSubalgebra F := fun x hx ↦ by
    have h0x : f₀ x = 0 := hf₀_0 hx; change (f₀ x : ℂ) = 0; rw [h0x, Complex.ofReal_zero]
  have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1x : f₀ x₀ = 1 := hf₀_1 rfl
    have h1 : f x₀ = 1 := by change (f₀ x₀ : ℂ) = 1; rw [h1x, Complex.ofReal_one]
    exact h1.symm.trans (DFunLike.congr_fun h0 x₀)
  exact isNonzeroHereditary_iff.mpr ⟨hclosed, hhered,
    fun hbot ↦ hf_ne (eq_zero_of_mem_bot_subalgebra (hbot ▸ hf_mem))⟩

/-- Every nonzero hereditary $C^*$-subalgebra $D \in \mathbb{H}(C(X, \mathbb{C}))$ of a compact
Hausdorff space $X$ equals `vanishingStarSubalgebra F` for a proper closed subset
$F \subsetneq X$. -/
theorem exists_closed_vanishing_of_isNonzeroHereditary {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {D : NonUnitalStarSubalgebra ℂ C(X, ℂ)}
    (hD : IsNonzeroHereditary D) :
    ∃ F : Set X, IsClosed F ∧ F ≠ Set.univ ∧ D = vanishingStarSubalgebra F := by
  let hH := hD.isHereditary; let hL := hH.isClosedLeftIdeal_associatedLeftIdeal
  have hmemL (f : C(X, ℂ)) : f ∈ D ↔ f ∈ hH.associatedLeftIdeal := by
    conv_lhs => rw [← hH.symmetricCore_associatedLeftIdeal]
    rw [hL.mem_symmetricCore_iff]; refine ⟨And.left, fun hf ↦ ⟨hf, ?_⟩⟩
    rw [hH.mem_associatedLeftIdeal_iff, star_star, mul_comm]
    exact hH.mem_associatedLeftIdeal_iff.mp hf
  let I : Ideal C(X, ℂ) :=
    { carrier := D, add_mem' := D.add_mem', zero_mem' := D.zero_mem',
      smul_mem' := fun g f hf ↦ (hmemL (g * f)).mpr (hL.mul_mem g ((hmemL f).mp hf)) }
  have hI_eq : ContinuousMap.idealOfSet ℂ (ContinuousMap.setOfIdeal I) = I :=
    ContinuousMap.idealOfSet_ofIdeal_isClosed hD.isClosed
  let F : Set X := (ContinuousMap.setOfIdeal I)ᶜ
  have hD_eq : D = vanishingStarSubalgebra F := by
    ext f; change f ∈ I ↔ f ∈ vanishingStarSubalgebra F
    rw [← hI_eq, ContinuousMap.mem_idealOfSet, mem_vanishingStarSubalgebra_iff]
  refine ⟨F, (ContinuousMap.setOfIdeal_open I).isClosed_compl, fun hF_univ ↦ ?_, hD_eq⟩
  obtain ⟨d₀, hd₀D, hd₀_pos⟩ := hD.exists_mem_posNormOneSet
  exact ne_zero_of_mem_posNormOneSet hd₀_pos <| ContinuousMap.ext fun x ↦
    mem_vanishingStarSubalgebra_iff.mp (hD_eq ▸ hd₀D) x (hF_univ.symm ▸ mem_univ x)

/-! ### 3. Main Theorem: Equivalence of Aperiodicity and Unique Pseudo-Expectations -/

/-- If an injective unital $*$-homomorphism
$\iota : \mathcal{A} \to_{\star\mathrm{a}} \mathcal{B}$ between commutative unital $C^*$-algebras
has a unique pseudo-expectation, then $\iota$ is an aperiodic $C^*$-inclusion. -/
theorem HasUniquePseudoExpectation.isAperiodicInclusion {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) (huniq : HasUniquePseudoExpectation ι) :
    IsAperiodicInclusion ι := by
  obtain ⟨E, K, hK, hE_inc, -, hE_ker⟩ := exists_unique_pseudoExpectation_starAlgHom hι huniq
  have huniq_K : ∃! K' : Set (characterSpace ℂ B),
      IsMinimalSurjectingClosed (CharacterSpace.compContinuousMap ι) K' :=
    (hasUniquePseudoExpectation_iff_existsUnique_minimal hι).mp huniq
  let J : TwoSidedIdeal B := TwoSidedIdeal.ker E.toNonUnitalStarAlgHom
  have : IsClosed (J : Set B) := NonUnitalStarAlgHom.isClosed_ker E.toNonUnitalStarAlgHom
  have hJ_zero : ∀ b ∈ J, E b = 0 := fun b hb ↦
    (TwoSidedIdeal.mem_ker E.toNonUnitalStarAlgHom).mp hb
  let dotE : B ⧸ J →⋆ₐ[ℂ] CStarAlgebra.InjectiveEnvelope A :=
    TwoSidedIdeal.Quotient.liftUnitalStarAlgHom J E hJ_zero
  have hdotE_inj : Injective dotE := by
    have hcoe : (dotE : B ⧸ J → CStarAlgebra.InjectiveEnvelope A) =
        TwoSidedIdeal.Quotient.liftStarAlgHom J E.toNonUnitalStarAlgHom hJ_zero :=
      congrArg DFunLike.coe
        (TwoSidedIdeal.Quotient.toNonUnitalStarAlgHom_liftUnitalStarAlgHom J E hJ_zero)
    rw [hcoe]
    exact TwoSidedIdeal.Quotient.liftStarAlgHom_injective_of_ker_le hJ_zero le_rfl
  have hdotE_comp : dotE.comp ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom J).comp ι) =
      CStarAlgebra.injectiveEnvelopeHom A := by
    ext a; simp only [StarAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
      dotE, TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk]; exact hE_inc a
  refine isAperiodicInclusion_of_ideal_and_quotient J ?_
    (isAperiodicInclusion_of_comp_injective hdotE_inj hdotE_comp
      (isAperiodicInclusion_injectiveEnvelopeHom A))
  rw [isAperiodicBimodule_idealBimodule_iff]
  intro b hb ε hε D hD
  have hbK : ∀ y ∈ K, gelfandStarTransform B b y = 0 := (hE_ker b).mp (hJ_zero b hb)
  let eA := gelfandStarTransform A; let eB := gelfandStarTransform B
  let j := CharacterSpace.compContinuousMap ι
  have hj_surj : Surjective j := surjective_compContinuousMap_of_injective hι
  obtain ⟨F, hF_closed, hF_ne, hD_map⟩ :=
    exists_closed_vanishing_of_isNonzeroHereditary (isNonzeroHereditary_map_starAlgEquiv eA hD)
  let g : C(characterSpace ℂ B, ℂ) := eB b
  let U : Set (characterSpace ℂ B) := {y | ‖g y‖ < ε}
  have hU_open : IsOpen U := isOpen_lt (continuous_norm.comp g.continuous) continuous_const
  have hKU : K ⊆ U := fun y hy ↦ by change ‖g y‖ < ε; rw [hbK y hy, norm_zero]; exact hε
  have hUc_closed : IsClosed Uᶜ := hU_open.isClosed_compl
  have hjUc_closed : IsClosed (j '' Uᶜ) := (hUc_closed.isCompact.image j.continuous).isClosed
  have h_not_univ : j '' Uᶜ ∪ F ≠ Set.univ := fun h_univ ↦ hF_ne <| by
    let K' : Set (characterSpace ℂ B) := Uᶜ ∪ j ⁻¹' F
    have hK'_closed : IsClosed K' := hUc_closed.union (hF_closed.preimage j.continuous)
    have hK'_surj : j '' K' = Set.univ := eq_univ_of_forall fun x ↦ by
      rcases (h_univ.symm ▸ mem_univ x : x ∈ j '' Uᶜ ∪ F) with ⟨y, hyUc, rfl⟩ | hxF
      · exact ⟨y, Or.inl hyUc, rfl⟩
      · obtain ⟨y, rfl⟩ := hj_surj x; exact ⟨y, Or.inr hxF, rfl⟩
    have hK_sub : K ⊆ K' := hK.subset_of_existsUnique j.continuous huniq_K hK'_closed hK'_surj
    have hK_F : K ⊆ j ⁻¹' F := fun y hyK ↦ (hK_sub hyK).resolve_left fun hy ↦ hy (hKU hyK)
    exact univ_subset_iff.mp <|
      hK.image_eq_univ.symm.trans_subset ((image_mono hK_F).trans (image_preimage_subset j F))
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ j '' Uᶜ ∪ F :=
    not_forall.mp fun h ↦ h_not_univ (eq_univ_of_forall h)
  obtain ⟨f₀, hf₀_0, hf₀_1, hf₀_Icc⟩ := exists_continuous_zero_one_of_isClosed
    (hjUc_closed.union hF_closed) isClosed_singleton (Set.disjoint_singleton_right.mpr hx₀)
  let f : C(characterSpace ℂ A, ℂ) :=
    ⟨fun x ↦ (f₀ x : ℂ), Complex.continuous_ofReal.comp f₀.continuous⟩
  have hf_pos : f ∈ posNormOneSet C(characterSpace ℂ A, ℂ) := by
    refine mem_posNormOneSet_iff.mpr
      ⟨ContinuousMap.le_def.mpr fun x ↦ Complex.nonneg_iff.mpr ⟨(hf₀_Icc x).1, rfl⟩,
        le_antisymm ?_ ?_⟩
    · refine (ContinuousMap.norm_le f zero_le_one).mpr fun x ↦ ?_
      change ‖(f₀ x : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (hf₀_Icc x).1]; exact (hf₀_Icc x).2
    · have h1x : f₀ x₀ = 1 := hf₀_1 rfl
      have hx₀1 : f x₀ = 1 := by change (f₀ x₀ : ℂ) = 1; rw [h1x, Complex.ofReal_one]
      have hle := ContinuousMap.norm_coe_le_norm f x₀; rwa [hx₀1, norm_one] at hle
  let d : A := eA.symm f
  have hdD : d ∈ D := by
    have hf_mem : f ∈ D.map eA.toNonUnitalStarAlgHom := by
      rw [hD_map, mem_vanishingStarSubalgebra_iff]; intro x hxF
      have h0x : f₀ x = 0 := hf₀_0 (Or.inr hxF)
      change (f₀ x : ℂ) = 0; rw [h0x, Complex.ofReal_zero]
    rcases hf_mem with ⟨a, haD, ha_eq⟩
    have had : a = d := eA.injective (ha_eq.trans (eA.apply_symm_apply f).symm)
    rwa [← had]
  refine ⟨d, hdD, (mem_posNormOneSet_starAlgEquiv eA.symm f).mpr hf_pos, ?_⟩
  rw [← norm_starAlgEquiv_eq eB (ι d * b * ι d),
    ContinuousMap.norm_lt_iff (eB (ι d * b * ι d)) hε]
  intro y
  have hnat : eB (ι d) = f.comp j := by
    have h := DFunLike.congr_fun (gelfandStarTransform_naturality ι) d
    change eB (ι d) = (eA d).comp j at h; simpa only [d, eA.apply_symm_apply] using h
  rw [map_mul, map_mul, hnat]; change ‖f (j y) * g y * f (j y)‖ < ε
  by_cases hyU : y ∈ U
  · have hfj_le : ‖f (j y)‖ ≤ 1 := by
      change ‖(f₀ (j y) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (hf₀_Icc (j y)).1]; exact (hf₀_Icc (j y)).2
    calc ‖f (j y) * g y * f (j y)‖ = ‖f (j y)‖ * ‖g y‖ * ‖f (j y)‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * ‖g y‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hfj_le (norm_nonneg _))
          hfj_le (norm_nonneg _) (by positivity)
      _ = ‖g y‖ := by ring
      _ < ε := hyU
  · have h0jy : f₀ (j y) = 0 := hf₀_0 (Or.inl (mem_image_of_mem j hyU))
    have hfj0 : f (j y) = 0 := by change (f₀ (j y) : ℂ) = 0; rw [h0jy, Complex.ofReal_zero]
    rw [hfj0, zero_mul, zero_mul, norm_zero]; exact hε

/-- If an injective unital $*$-homomorphism
$\iota : \mathcal{A} \to_{\star\mathrm{a}} \mathcal{B}$ between commutative unital $C^*$-algebras
is an aperiodic $C^*$-inclusion, then $\iota$ admits a unique pseudo-expectation. -/
theorem IsAperiodicInclusion.hasUniquePseudoExpectation {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) (haper : IsAperiodicInclusion ι) :
    HasUniquePseudoExpectation ι := by
  rw [hasUniquePseudoExpectation_iff_nonempty_and_subsingleton]
  refine ⟨nonempty_pseudoExpectation hι, ⟨fun θ₁ θ₂ ↦ DFunLike.ext θ₁ θ₂ fun b ↦ ?_⟩⟩
  by_contra hne
  let X := characterSpace ℂ A; let eA := gelfandStarTransform A
  let eI := CStarAlgebra.commInjectiveEnvelopeEquiv A
  let z : C(TopologicalSpace.GleasonCover X, ℂ) := eI (θ₁ b - θ₂ b)
  have hz_ne : z ≠ 0 := fun hz0 ↦
    hne (sub_eq_zero.mp (eI.injective (hz0.trans (map_zero eI).symm)))
  let M : ℝ := ‖z‖
  have hM_pos : 0 < M := norm_pos_iff.mpr hz_ne
  let O : Set (TopologicalSpace.GleasonCover X) := {p | 2 * M / 3 < ‖z p‖}
  have hO_open : IsOpen O := isOpen_lt continuous_const (continuous_norm.comp z.continuous)
  have hO_ne : O.Nonempty := by_contra fun hO_empty ↦ by
    have hle : M ≤ 2 * M / 3 := (ContinuousMap.norm_le z (by positivity)).mpr fun p ↦
      not_lt.mp fun hp ↦ hO_empty ⟨p, hp⟩
    linarith
  let π := TopologicalSpace.gleasonCoverMap X
  have hπ_irr : TopologicalSpace.IsIrreducibleMap π :=
    TopologicalSpace.isIrreducibleMap_gleasonCoverMap (X := X)
  let W : Set X := TopologicalSpace.smallImage π O
  have hW_open : IsOpen W := hπ_irr.isOpen_smallImage hO_open
  obtain ⟨x₀, hx₀W⟩ := hπ_irr.nonempty_smallImage hO_open hO_ne
  have hDX : IsNonzeroHereditary (vanishingStarSubalgebra Wᶜ) :=
    isNonzeroHereditary_vanishingStarSubalgebra hW_open.isClosed_compl
      fun huniv ↦ (huniv.symm ▸ mem_univ x₀) hx₀W
  let D := (vanishingStarSubalgebra Wᶜ).map eA.symm.toNonUnitalStarAlgHom
  obtain ⟨d, hdD, hd_pos, a, hlt⟩ := isAperiodicInclusion_iff.mp haper b (M / 3) (by positivity)
    D (isNonzeroHereditary_map_starAlgEquiv eA.symm hDX)
  let κ := CStarAlgebra.injectiveEnvelopeHom A
  have hθ_ident (θ : PseudoExpectation ι) :
      θ (ι d * b * ι d - ι a) = κ d * θ b * κ d - κ a := by
    rw [map_sub, θ.map_mul_inclusion_right, θ.map_mul_inclusion_left, θ.map_inclusion]
  have hdiff_eq :
      κ d * (θ₁ b - θ₂ b) * κ d = θ₁ (ι d * b * ι d - ι a) - θ₂ (ι d * b * ι d - ι a) := by
    rw [hθ_ident θ₁, hθ_ident θ₂, mul_sub, sub_mul]; abel
  have hnorm_upper : ‖κ d * (θ₁ b - θ₂ b) * κ d‖ < 2 * M / 3 := by
    rw [hdiff_eq]
    calc ‖θ₁ (ι d * b * ι d - ι a) - θ₂ (ι d * b * ι d - ι a)‖
        ≤ ‖θ₁ (ι d * b * ι d - ι a)‖ + ‖θ₂ (ι d * b * ι d - ι a)‖ := norm_sub_le _ _
      _ ≤ ‖ι d * b * ι d - ι a‖ + ‖ι d * b * ι d - ι a‖ :=
          add_le_add (θ₁.norm_apply_le _) (θ₂.norm_apply_le _)
      _ < M / 3 + M / 3 := add_lt_add hlt hlt
      _ = 2 * M / 3 := by ring
  let f : C(X, ℂ) := eA d
  have hf_van : ∀ x ∈ Wᶜ, f x = 0 := by
    rcases hdD with ⟨f', hf'W, rfl⟩
    have hff' : f' = f := (eA.apply_symm_apply f').symm; rwa [← hff']
  have hf_norm : ‖f‖ = 1 :=
    norm_eq_one_of_mem_posNormOneSet ((mem_posNormOneSet_starAlgEquiv eA d).mpr hd_pos)
  obtain ⟨x₁, -, hx₁_max⟩ := isCompact_univ.exists_isMaxOn ⟨x₀, mem_univ x₀⟩
    (continuous_norm.comp f.continuous).continuousOn
  have hfx₁_norm : ‖f x₁‖ = 1 := le_antisymm
    (hf_norm ▸ ContinuousMap.norm_coe_le_norm f x₁)
    (hf_norm ▸ (ContinuousMap.norm_le f (norm_nonneg (f x₁))).mpr fun x ↦ hx₁_max (mem_univ x))
  have hx₁W : x₁ ∈ W := by_contra fun hx₁Wc ↦
    zero_ne_one (by rw [hf_van x₁ hx₁Wc, norm_zero] at hfx₁_norm; exact hfx₁_norm)
  obtain ⟨p₁, hp₁⟩ := TopologicalSpace.surjective_gleasonCoverMap (X := X) x₁
  have hp₁' : π p₁ = x₁ := hp₁
  have hp₁O : p₁ ∈ O :=
    TopologicalSpace.preimage_smallImage_subset π O (by change π p₁ ∈ W; rwa [hp₁'])
  have hpt_le : ‖(eI (κ d * (θ₁ b - θ₂ b) * κ d)) p₁‖ ≤ ‖κ d * (θ₁ b - θ₂ b) * κ d‖ := by
    rw [← norm_starAlgEquiv_eq eI (κ d * (θ₁ b - θ₂ b) * κ d)]
    exact ContinuousMap.norm_coe_le_norm _ p₁
  have hpt_eq : ‖(eI (κ d * (θ₁ b - θ₂ b) * κ d)) p₁‖ = ‖z p₁‖ := by
    have heval : (eI (κ d * (θ₁ b - θ₂ b) * κ d)) p₁ = f x₁ * z p₁ * f x₁ := by
      rw [map_mul, map_mul, CStarAlgebra.commInjectiveEnvelopeEquiv_injectiveEnvelopeHom]
      simp only [ContinuousMap.mul_apply, ContinuousMap.gleasonCoverStarAlgHom_apply]
      change f (π p₁) * z p₁ * f (π p₁) = f x₁ * z p₁ * f x₁; rw [hp₁']
    rw [heval, norm_mul, norm_mul, hfx₁_norm, one_mul, mul_one]
  have hp₁_gt : 2 * M / 3 < ‖z p₁‖ := hp₁O
  linarith

/-- **Characterization of aperiodic abelian $C^*$-inclusions**: for an injective unital
$*$-homomorphism $\iota : \mathcal{A} \to_{\star\mathrm{a}} \mathcal{B}$ between commutative
unital $C^*$-algebras, $\iota$ is aperiodic if and only if $\iota$ admits a unique
pseudo-expectation. -/
theorem aperiodic_iff_hasUniquePseudoExpectation {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) :
    IsAperiodicInclusion ι ↔ HasUniquePseudoExpectation ι :=
  ⟨fun h ↦ h.hasUniquePseudoExpectation hι, fun h ↦ h.isAperiodicInclusion hι⟩

/-- For an injective unital $*$-homomorphism
$\iota : \mathcal{A} \to_{\star\mathrm{a}} \mathcal{B}$ between commutative unital $C^*$-algebras,
the almost extension property implies aperiodicity. -/
theorem HasAlmostExtensionProperty.isAperiodicInclusion {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) (haep : HasAlmostExtensionProperty ι) :
    IsAperiodicInclusion ι :=
  (haep.hasUniquePseudoExpectation hι).isAperiodicInclusion hι

/-- **Separable abelian $C^*$-inclusion equivalence**: for an injective unital $*$-homomorphism
$\iota : \mathcal{A} \to_{\star\mathrm{a}} \mathcal{B}$ between commutative unital $C^*$-algebras
with $\mathcal{B}$ separable, the almost extension property, aperiodicity, and existence of a
unique pseudo-expectation are mutually equivalent. -/
theorem separable_abelian_inclusion_tfae {A : Type u} {B : Type v}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [TopologicalSpace.SeparableSpace B] {ι : A →⋆ₐ[ℂ] B} (hι : Injective ι) :
    List.TFAE [HasAlmostExtensionProperty ι, IsAperiodicInclusion ι,
      HasUniquePseudoExpectation ι] := by
  tfae_have 1 → 2 := fun h ↦ h.isAperiodicInclusion hι
  tfae_have 2 → 3 := fun h ↦ h.hasUniquePseudoExpectation hι
  tfae_have 3 → 1 :=
    (hasAlmostExtensionProperty_iff_hasUniquePseudoExpectation_of_separable hι).mpr
  tfae_finish

/-! ### 4. Concrete Separating Abelian $C^*$-Inclusion Witnesses -/

/-- The non-separable abelian split-interval inclusion `splitIntervalInclusion` is aperiodic
(while failing `HasAlmostExtensionProperty`). -/
theorem isAperiodicInclusion_splitIntervalInclusion :
    IsAperiodicInclusion splitIntervalInclusion :=
  hasUniquePseudoExpectation_splitIntervalInclusion.isAperiodicInclusion
    injective_splitIntervalInclusion

/-- Unital abelian $C^*$-inclusion
$C([0, 1], \mathbb{C}) \to_{\star\mathrm{a}} C(\mathrm{LShapedSpace}, \mathbb{C})$ induced by the
first-coordinate projection `lShapedProj` on the planar L-shaped compact metric space. -/
noncomputable def lShapedInclusion :
    C(Set.Icc (0 : ℝ) 1, ℂ) →⋆ₐ[ℂ] C(LShapedSpace, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ ⟨lShapedProj, continuous_lShapedProj⟩

/-- Equational unfolding of `lShapedInclusion`. -/
theorem lShapedInclusion_def : lShapedInclusion =
    ContinuousMap.compStarAlgHom' ℂ ℂ ⟨lShapedProj, continuous_lShapedProj⟩ := by rfl

/-- Pointwise evaluation of `lShapedInclusion`. -/
@[simp, grind =]
theorem lShapedInclusion_apply (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (p : LShapedSpace) :
    lShapedInclusion f p = f (lShapedProj p) := by rfl

/-- `lShapedInclusion` is injective. -/
theorem injective_lShapedInclusion : Injective lShapedInclusion := fun _ _ h ↦ by
  ext x; obtain ⟨p, rfl⟩ := surjective_lShapedProj x; exact DFunLike.congr_fun h p

/-- The Banach algebra $C(\mathrm{LShapedSpace}, \mathbb{C})$ is separable. -/
theorem separableSpace_continuousMap_lShapedSpace :
    TopologicalSpace.SeparableSpace C(LShapedSpace, ℂ) :=
  compact_t2_separableSpace_continuousMap_iff_metrizableSpace.mpr inferInstance

/-- The L-shaped abelian $C^*$-inclusion satisfies the almost extension property. -/
theorem hasAlmostExtensionProperty_lShapedInclusion :
    HasAlmostExtensionProperty lShapedInclusion := by
  rw [hasAlmostExtensionProperty_iff_dense_singleton_fibers]
  let eY := CharacterSpace.homeoEval LShapedSpace ℂ
  let eX := CharacterSpace.homeoEval (Set.Icc (0 : ℝ) 1) ℂ
  have hcomm (p : LShapedSpace) :
      CharacterSpace.compContinuousMap lShapedInclusion (eY p) = eX (lShapedProj p) :=
    (DFunLike.congr_fun (CharacterSpace.homeoEval_naturality
      (𝕜 := ℂ) ⟨lShapedProj, continuous_lShapedProj⟩) p).symm
  have hfib (x : Set.Icc (0 : ℝ) 1) :
      (CharacterSpace.compContinuousMap lShapedInclusion ⁻¹' {eX x}).encard =
        (lShapedProj ⁻¹' {x}).encard := by
    have himg : eY '' (lShapedProj ⁻¹' {x}) =
        CharacterSpace.compContinuousMap lShapedInclusion ⁻¹' {eX x} :=
      Set.ext fun q ↦ ⟨by rintro ⟨p, hp, rfl⟩; simp [hcomm p, mem_singleton_iff.mp hp],
        fun hq ↦ ⟨eY.symm q, eX.injective (by rw [← hcomm (eY.symm q), eY.apply_symm_apply,
          mem_singleton_iff.mp hq]), eY.apply_symm_apply q⟩⟩
    rw [← himg, eY.injective.encard_image]
  rw [dense_iff_closure_eq]; refine eq_univ_of_forall fun z ↦ ?_
  have hx : eX.symm z ∈ closure {x : Set.Icc (0 : ℝ) 1 | (lShapedProj ⁻¹' {x}).encard = 1} :=
    dense_singleton_fibers_lShapedProj.closure_eq ▸ mem_univ (eX.symm z)
  have heq : {x : Set.Icc (0 : ℝ) 1 | (lShapedProj ⁻¹' {x}).encard = 1} =
      eX ⁻¹' {w | (CharacterSpace.compContinuousMap lShapedInclusion ⁻¹' {w}).encard = 1} :=
    Set.ext fun x ↦ by simp [hfib x]
  rw [heq, ← eX.preimage_closure] at hx
  have hz : eX (eX.symm z) ∈ _ := mem_preimage.mp hx; rwa [eX.apply_symm_apply] at hz

/-- The L-shaped abelian $C^*$-inclusion is aperiodic. -/
theorem isAperiodicInclusion_lShapedInclusion : IsAperiodicInclusion lShapedInclusion :=
  hasAlmostExtensionProperty_lShapedInclusion.isAperiodicInclusion injective_lShapedInclusion

/-- The L-shaped abelian $C^*$-inclusion admits a unique pseudo-expectation. -/
theorem hasUniquePseudoExpectation_lShapedInclusion :
    HasUniquePseudoExpectation lShapedInclusion :=
  isAperiodicInclusion_lShapedInclusion.hasUniquePseudoExpectation injective_lShapedInclusion

/-- The L-shaped abelian $C^*$-inclusion does not satisfy the pure extension property. -/
theorem not_hasPureExtensionProperty_lShapedInclusion :
    ¬ HasPureExtensionProperty lShapedInclusion := by
  rw [hasPureExtensionProperty_iff]; intro hpep
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let p₀ : LShapedSpace := ⟨(1, 0), mem_lShapedSet_iff.mpr (Or.inl ⟨⟨zero_le_one, le_rfl⟩, rfl⟩)⟩
  let p₁ : LShapedSpace := ⟨(1, 1), mem_lShapedSet_iff.mpr (Or.inr ⟨rfl, zero_le_one, le_rfl⟩)⟩
  let φ := CharacterSpace.continuousMapEval (Set.Icc (0 : ℝ) 1) ℂ x₁
  let ψ := CharacterSpace.continuousMapEval LShapedSpace ℂ
  have hφ_pure : φ.1 ∈ extremePoints ℝ (TauCeti.stateSpace C(Set.Icc (0 : ℝ) 1, ℂ)) :=
    TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.mpr φ.2
  have hmem (p : LShapedSpace) (hp : p.1.1 = 1) :
      (ψ p).1 ∈ {ω ∈ extremePoints ℝ (TauCeti.stateSpace C(LShapedSpace, ℂ)) |
        restrictWeakDual lShapedInclusion ω = φ.1} :=
    ⟨TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.mpr (ψ p).2,
      DFunLike.ext _ _ fun f ↦ by
        rw [restrictWeakDual_apply]; change ψ p (lShapedInclusion f) = φ f
        rw [CharacterSpace.continuousMapEval_apply_apply,
          CharacterSpace.continuousMapEval_apply_apply, lShapedInclusion_apply]
        exact congrArg f (Subtype.ext (by rw [coe_lShapedProj, hp]))⟩
  rcases Set.encard_eq_one.mp (hasUniquePureStateExtension_iff.mp (hpep φ.1 hφ_pure)) with ⟨ω, hω⟩
  have heq : (ψ p₀).1 = (ψ p₁).1 := (mem_singleton_iff.mp (hω ▸ hmem p₀ rfl)).trans
    (mem_singleton_iff.mp (hω ▸ hmem p₁ rfl)).symm
  let g : C(LShapedSpace, ℂ) := ⟨fun p ↦ (p.1.2 : ℂ),
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)⟩
  have hval : ψ p₀ g = ψ p₁ g := DFunLike.congr_fun heq g
  rw [CharacterSpace.continuousMapEval_apply_apply,
    CharacterSpace.continuousMapEval_apply_apply] at hval
  simp [g, p₀, p₁] at hval

end Papers.arxiv_2011_13460
