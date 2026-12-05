module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Mishra, Rene Schoof, Lawrence C.
   Washington, "Class groups of real cyclotomic fields", arXiv:2011.07409v1,
   https://arxiv.org/abs/2011.07409, DOI: https://doi.org/10.1007/s00605-020-01499-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.RingTheory.ClassGroup.RelNorm

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Norm
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import TauCeti.NumberTheory.Cyclotomic.OddLevel
import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient
import TauCeti.NumberTheory.LocalField.UnitsDecomposition
import TauCeti.NumberTheory.NumberField.Cyclotomic.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Cyclotomic Class-Group Norm Exponents and $q$-Primary Surjectivity

This module formalizes the class-group norm exponent theorem, genus-theoretic Galois exponent
bounds, and $q$-primary norm surjectivity for intermediate fields
$\mathbb{Q}(\zeta_m) \subseteq F \subseteq \mathbb{Q}(\zeta_n)$ from Sections 2 and 5 of
Mishra–Schoof–Washington (*Class groups of real cyclotomic fields*, `arXiv:2011.07409v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2011_07409.maxAbelianFiniteUnramifiedExt`: the maximal extension of $F$ inside
  its narrow Hilbert class field that is abelian over $\mathbb{Q}$.
* `Papers.arxiv_2011_07409.maxAbelianUnramifiedExt`: the maximal extension of $F$ inside its
  Hilbert class field that is abelian over $\mathbb{Q}$.
* `Papers.arxiv_2011_07409.prop5_gal_maxAbelianFiniteUnramifiedExt_pow_eq_one`: Proposition 5
  (`\mathrm{Gal}(K / \mathbb{Q}(\zeta_m))` has exponent dividing $[F : \mathbb{Q}(\zeta_m)]$).
* `Papers.arxiv_2011_07409.cor6_gal_maxAbelianUnramifiedExt_pow_eq_one`: Corollary 6
  (`\mathrm{Gal}(K' / \mathbb{Q}(\zeta_m))` has exponent dividing $[F : \mathbb{Q}(\zeta_m)]$).
* `Papers.arxiv_2011_07409.thm4_pow_finrank_mem_range_relNorm`: Theorem 4 ($c^d$ lies in the
  image of $N_{\mathbb{Q}(\zeta_n)/F}$ for every $c \in \mathrm{Cl}(\mathcal{O}_F)$, where
  $d = [F : \mathbb{Q}(\zeta_m)]$).
* `Papers.arxiv_2011_07409.prop3_surjective_relNorm_qPrimary`: Proposition 3 (surjectivity of
  $N_{\mathbb{Q}(\zeta_n)/F}$ on $q$-primary parts when $q \nmid [F : \mathbb{Q}(\zeta_m)]$).
* `Papers.arxiv_2011_07409.prop3_surjective_relNorm_qPrimary_hom`: subgroup-homomorphism
  restriction form of Proposition 3.

## Source correspondence

* `main.tex`:
  * Section 2, Proposition 3 (`lines 100–142`):
    `prop3_surjective_relNorm_qPrimary`, `prop3_surjective_relNorm_qPrimary_hom`.
  * Section 5, Proposition 5 (`lines 199–220`):
    `maxAbelianFiniteUnramifiedExt`, `prop5_gal_maxAbelianFiniteUnramifiedExt_pow_eq_one`,
    `prop5_exponent_gal_maxAbelianFiniteUnramifiedExt_dvd`.
  * Section 5, Corollary 6 (`lines 221–225`):
    `maxAbelianUnramifiedExt`, `cor6_gal_maxAbelianUnramifiedExt_pow_eq_one`,
    `cor6_exponent_gal_maxAbelianUnramifiedExt_dvd`.
  * Section 5, Theorem 4 (`lines 192–194`, `226–232`):
    `thm4_pow_finrank_mem_range_relNorm`, `thm4_exponent_quotient_range_relNorm_dvd`.
-/

public section

open IntermediateField IsDedekindDomain NumberField
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors AdicCompletionExtension

namespace Papers.arxiv_2011_07409

/-! ### Part 1: Galois Closure and Maximal Abelian Subextensions of Hilbert Class Fields -/

section HilbertClassGalois

/-- A finite subextension `H / F` inside `SeparableClosure F` that is stable under twisting `F`
by `ℚ`-automorphisms of `F` is Galois over `ℚ` whenever `F / ℚ` is Galois. -/
private theorem isGalois_rat_of_twisted_le {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (H : IntermediateField F (SeparableClosure F)) [FiniteDimensional F H]
    (htwist : ∀ (σ : F ≃ₐ[ℚ] F) (ι : H →ₐ[ℚ] SeparableClosure F),
      (∀ x : F, ι (algebraMap F H (σ x)) = algebraMap F (SeparableClosure F) x) →
        ∀ y : H, ι y ∈ H) :
    IsGalois ℚ H := by
  have hfin : FiniteDimensional ℚ H := FiniteDimensional.trans ℚ F H
  have hsep : Algebra.IsSeparable ℚ H := inferInstance
  have _ : Algebra.IsAlgebraic ℚ (SeparableClosure F) :=
    Algebra.IsAlgebraic.trans ℚ F (SeparableClosure F)
  refine { to_isSeparable := hsep, to_normal := ⟨fun y ↦ ?_⟩ }
  set Ω := AlgebraicClosure ℚ
  let α : SeparableClosure F →ₐ[ℚ] Ω := IsAlgClosed.lift
  let _ : Algebra F Ω :=
    (α.comp (IsScalarTower.toAlgHom ℚ F (SeparableClosure F))).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ F Ω :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by
      change algebraMap ℚ Ω q = α (algebraMap F (SeparableClosure F) (algebraMap ℚ F q))
      rw [← IsScalarTower.algebraMap_apply ℚ F (SeparableClosure F), α.commutes]
  let _ : Algebra (SeparableClosure F) Ω := α.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (SeparableClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (α.commutes q).symm
  let ι₀ : H →ₐ[ℚ] Ω := α.comp (H.val.restrictScalars ℚ)
  have hsplits : (Polynomial.map (algebraMap ℚ Ω) (minpoly ℚ y)).Splits :=
    IsAlgClosed.splits _
  have hroots : ∀ r : Ω, Polynomial.aeval r (minpoly ℚ y) = 0 →
      r ∈ Set.range ι₀ := by
    intro r hr
    have hy_int : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
    let φ0 : AdjoinRoot (minpoly ℚ y) →ₐ[ℚ] Ω :=
      AdjoinRoot.liftAlgHom (minpoly ℚ y) (Algebra.ofId ℚ Ω) r hr
    let eAdjoin : AdjoinRoot (minpoly ℚ y) ≃ₐ[ℚ] ℚ⟮y⟯ :=
      IntermediateField.adjoinRootEquivAdjoin ℚ hy_int
    let φy : ℚ⟮y⟯ →ₐ[ℚ] Ω := φ0.comp eAdjoin.symm.toAlgHom
    have hφy : φy ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩ = r := by
      have he : eAdjoin (AdjoinRoot.root (minpoly ℚ y)) =
          ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩ :=
        IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hy_int
      rw [← he]
      simp [φy, φ0, AdjoinRoot.liftAlgHom, AdjoinRoot.lift_root]
    let ι₀_y : ℚ⟮y⟯ →ₐ[ℚ] Ω := ι₀.comp (ℚ⟮y⟯.val.restrictScalars ℚ)
    obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq (Ω ≃ₐ[ℚ] Ω) ι₀_y φy
    let ψ : H →ₐ[ℚ] Ω := g₁.toAlgHom.comp ι₀
    have hψy : ψ y = r := by
      have h1 := AlgHom.congr_fun hg₁ ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩
      simpa [ψ, ι₀_y, hφy] using h1
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Ω ≃ₐ[ℚ] Ω) ι₀ ψ
    have _ : Normal ℚ (SeparableClosure F) := ⟨fun _ ↦ IsAlgClosed.splits _⟩
    let gF : F ≃ₐ[ℚ] F := g.restrictNormal F
    let gSep : SeparableClosure F ≃ₐ[ℚ] SeparableClosure F := g.restrictNormal (SeparableClosure F)
    let ι : H →ₐ[ℚ] SeparableClosure F :=
      gSep.toAlgHom.comp (H.val.restrictScalars ℚ)
    have hι_comm : ∀ x : F, ι (algebraMap F H (gF.symm x)) =
        algebraMap F (SeparableClosure F) x := by
      intro x
      apply α.injective
      have hα_gSep : ∀ z : SeparableClosure F, α (gSep z) = g (α z) := fun z ↦
        g.restrictNormal_commutes (SeparableClosure F) z
      have hα_gF : ∀ u : F, α (algebraMap F (SeparableClosure F) (gF u)) =
          g (α (algebraMap F (SeparableClosure F) u)) := fun u ↦
        g.restrictNormal_commutes F u
      calc α (ι (algebraMap F H (gF.symm x)))
          = g (α (algebraMap F (SeparableClosure F) (gF.symm x))) := hα_gSep _
        _ = α (algebraMap F (SeparableClosure F) (gF (gF.symm x))) := (hα_gF _).symm
        _ = α (algebraMap F (SeparableClosure F) x) := by simp
    have hy' : ι y ∈ H := htwist gF.symm ι hι_comm y
    refine ⟨⟨ι y, hy'⟩, ?_⟩
    have hgy : g (α (y : SeparableClosure F)) = ψ y := by
      simpa [ι₀] using AlgHom.congr_fun hg y
    calc ι₀ ⟨ι y, hy'⟩
        = α (ι y) := rfl
      _ = g (α (y : SeparableClosure F)) :=
          g.restrictNormal_commutes (SeparableClosure F) (y : SeparableClosure F)
      _ = ψ y := hgy
      _ = r := hψy
  have hy_int : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  set pH : Polynomial H := Polynomial.map (algebraMap ℚ H) (minpoly ℚ y)
  have hpΩ : Polynomial.map ι₀.toRingHom pH = Polynomial.map (algebraMap ℚ Ω) (minpoly ℚ y) := by
    dsimp only [pH]
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp [ι₀]
  have hpΩ_ne : Polynomial.map ι₀.toRingHom pH ≠ 0 := by
    rw [hpΩ]
    exact Polynomial.map_ne_zero (minpoly.ne_zero hy_int)
  have hnodup : (Polynomial.map ι₀.toRingHom pH).roots.Nodup := by
    rw [hpΩ]
    exact Polynomial.nodup_roots ((minpoly.irreducible hy_int).separable.map)
  have hsub : (Polynomial.map ι₀.toRingHom pH).roots ≤ pH.roots.map ι₀.toRingHom := by
    rw [Multiset.le_iff_subset hnodup]
    intro r hr
    rw [Polynomial.mem_roots hpΩ_ne, Polynomial.IsRoot, hpΩ, Polynomial.eval_map,
      ← Polynomial.aeval_def] at hr
    obtain ⟨z, rfl⟩ := hroots r hr
    refine Multiset.mem_map.mpr ⟨z, ?_, rfl⟩
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hy_int)), Polynomial.IsRoot]
    apply ι₀.injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, hpΩ, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hr
  have hcard : pH.roots.card = pH.natDegree := by
    have h1 := Multiset.card_le_card hsub
    have hdeg : pH.natDegree = (minpoly ℚ y).natDegree :=
      Polynomial.natDegree_map (algebraMap ℚ H)
    rw [Multiset.card_map, hpΩ, Polynomial.splits_iff_card_roots.mp hsplits,
      Polynomial.natDegree_map, ← hdeg] at h1
    exact le_antisymm (Polynomial.card_roots' pH) h1
  exact Polynomial.splits_iff_card_roots.mpr hcard

/-- Transporting `Algebra.IsUnramifiedAt` along a ring isomorphism of base rings. -/
private theorem isUnramifiedAt_of_ringEquiv {R R' S : Type*} [CommRing R] [CommRing R']
    [CommRing S] [Algebra R S] [Algebra R' S] (e : R ≃+* R')
    (hcomp : (algebraMap R' S).comp e.toRingHom = algebraMap R S)
    (Q : Ideal S) [Q.IsPrime] [Algebra.IsUnramifiedAt R Q] :
    Algebra.IsUnramifiedAt R' Q := by
  let _ : Algebra R R' := e.toRingHom.toAlgebra
  have _ : IsScalarTower R R' S := IsScalarTower.of_algebraMap_eq fun x ↦
    DFunLike.congr_fun hcomp.symm x
  exact Algebra.IsUnramifiedAt.of_restrictScalars R Q

/-- Type synonym for twisting an `F`-algebra `H` by a `ℚ`-automorphism `σ : Gal(F/ℚ)`,
with `x : F` acting via `σ x`. -/
private def TwistedField (F H : Type) [Field F] [NumberField F] (_σ : Gal(F/ℚ)) : Type :=
  H

private instance (F H : Type) [Field F] [NumberField F] [Field H] (σ : Gal(F/ℚ)) :
    Field (TwistedField F H σ) :=
  ‹Field H›

private instance (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    (σ : Gal(F/ℚ)) :
    NumberField (TwistedField F H σ) :=
  ‹NumberField H›

@[instance_reducible]
private def instAlgebraTwistedField (F H : Type) [Field F] [NumberField F] [Field H]
    [Algebra F H] (σ : Gal(F/ℚ)) : Algebra F (TwistedField F H σ) :=
  RingHom.toAlgebra ((algebraMap F H).comp σ.toRingHom)

attribute [local instance] instAlgebraTwistedField

private instance (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (σ : Gal(F/ℚ)) :
    IsScalarTower ℚ F (TwistedField F H σ) :=
  IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ H q = algebraMap F H (σ (algebraMap ℚ F q))
    rw [σ.commutes, ← IsScalarTower.algebraMap_apply ℚ F H]

private lemma isAbelianGalois_twistedField (F H : Type) [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H] (σ : Gal(F/ℚ)) :
    IsAbelianGalois F (TwistedField F H σ) := by
  have _ : Module.Finite F (TwistedField F H σ) :=
    Module.Finite.of_restrictScalars_finite ℚ F (TwistedField F H σ)
  have _ : Normal F (TwistedField F H σ) :=
    Normal.of_equiv_equiv (f := σ.symm.toRingEquiv) (g := RingEquiv.refl H) (by
      ext x
      change algebraMap F H (σ (σ.symm x)) = algebraMap F H x
      rw [σ.apply_symm_apply])
  have _ : IsGalois F (TwistedField F H σ) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  refine { is_comm := ⟨fun τ₁ τ₂ ↦ ?_⟩ }
  let liftAut (τ : Gal(TwistedField F H σ/F)) : Gal(H/F) :=
    { toRingEquiv := τ.toRingEquiv
      commutes' := fun x ↦ by
        have h1 : τ (algebraMap F (TwistedField F H σ) (σ.symm x)) =
            algebraMap F (TwistedField F H σ) (σ.symm x) :=
          τ.commutes (σ.symm x)
        change τ (algebraMap F H (σ (σ.symm x))) = algebraMap F H (σ (σ.symm x)) at h1
        rw [σ.apply_symm_apply] at h1
        exact h1 }
  have hcomm : liftAut τ₁ * liftAut τ₂ = liftAut τ₂ * liftAut τ₁ :=
    ‹IsAbelianGalois F H›.is_comm.comm _ _
  exact AlgEquiv.ext fun z ↦ AlgEquiv.congr_fun hcomm z

private lemma isUnramifiedAt_twistedField (F H : Type) [Field F] [NumberField F]
    [Field H] [Algebra F H] (σ : Gal(F/ℚ))
    (hur : ∀ w : HeightOneSpectrum (𝓞 H), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 (TwistedField F H σ))) :
    Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
  let w0 : HeightOneSpectrum (𝓞 H) := w
  have _ : w0.asIdeal.IsPrime := w0.isPrime
  have _ : Algebra.IsUnramifiedAt (𝓞 F) w0.asIdeal := hur w0
  let eF : 𝓞 F ≃+* 𝓞 F := NumberField.RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv
  refine @isUnramifiedAt_of_ringEquiv (𝓞 F) (𝓞 F) (𝓞 (TwistedField F H σ)) _ _ _
    (@inst_ringOfIntegersAlgebra F H _ _ _)
    (@inst_ringOfIntegersAlgebra F (TwistedField F H σ) _ _ _) eF ?_ w0.asIdeal w0.isPrime (hur w0)
  ext ⟨x, hx⟩
  change algebraMap F H (σ (σ.symm x)) = algebraMap F H x
  rw [σ.apply_symm_apply]

/-- The narrow Hilbert class field of a Galois number field `F / ℚ` is Galois over `ℚ`. -/
theorem isGalois_narrowHilbertClassField_rat (F : Type) [Field F] [NumberField F]
    [IsGalois ℚ F] :
    IsGalois ℚ (narrowHilbertClassField F) := by
  refine isGalois_rat_of_twisted_le (narrowHilbertClassField F) fun σ ι hι y ↦ ?_
  have _ := isAbelianGalois_twistedField F (narrowHilbertClassField F) σ
  let ι' : TwistedField F (narrowHilbertClassField F) σ →ₐ[F] SeparableClosure F :=
    { toRingHom := ι.toRingHom
      commutes' := fun x ↦ hι x }
  have hle := (fieldRange_le_narrowHilbertClassField_iff ι').2
    (isUnramifiedAt_twistedField F (narrowHilbertClassField F) σ
      (isUnramifiedAt_narrowHilbertClassField F))
  exact hle ⟨y, rfl⟩

/-- The Hilbert class field of a Galois number field `F / ℚ` is Galois over `ℚ`. -/
theorem isGalois_hilbertClassField_rat (F : Type) [Field F] [NumberField F]
    [IsGalois ℚ F] :
    IsGalois ℚ (hilbertClassField F) := by
  refine isGalois_rat_of_twisted_le (hilbertClassField F) fun σ ι hι y ↦ ?_
  have _ := isAbelianGalois_twistedField F (hilbertClassField F) σ
  have hinf : IsUnramifiedAtInfinitePlaces F (TwistedField F (hilbertClassField F) σ) := by
    refine ⟨fun w ↦ ?_⟩
    let w0 : InfinitePlace (hilbertClassField F) := w
    have h0 := (isUnramifiedAtInfinitePlaces_hilbertClassField (K := F)).isUnramified w0
    set v0 := w0.comap (algebraMap F (hilbertClassField F))
    have hv_eq : w.comap (algebraMap F (TwistedField F (hilbertClassField F) σ)) =
        InfinitePlace.mk (v0.embedding.comp σ.toRingHom) := by
      ext x
      rw [InfinitePlace.comap_apply]
      have h1 : w (algebraMap F (TwistedField F (hilbertClassField F) σ) x) = v0 (σ x) := rfl
      rw [h1, ← InfinitePlace.norm_embedding_eq]
      rfl
    have hreal_iff : (w.comap (algebraMap F (TwistedField F (hilbertClassField F) σ))).IsReal ↔
        v0.IsReal := by
      rw [hv_eq, InfinitePlace.isReal_mk_iff, InfinitePlace.isReal_iff]
      refine ⟨fun hr ↦ RingHom.ext fun x ↦ ?_, fun hr ↦ RingHom.ext fun x ↦ ?_⟩
      · have h1 := DFunLike.congr_fun hr (σ.symm x)
        simpa [ComplexEmbedding.conjugate] using h1
      · have h1 := DFunLike.congr_fun hr (σ x)
        simpa [ComplexEmbedding.conjugate] using h1
    rw [InfinitePlace.isUnramified_iff] at h0 ⊢
    rcases h0 with hreal | hcomp
    · exact Or.inl hreal
    · refine Or.inr (InfinitePlace.not_isReal_iff_isComplex.mp fun hr ↦ ?_)
      exact InfinitePlace.not_isReal_iff_isComplex.mpr hcomp (hreal_iff.mp hr)
  let ι' : TwistedField F (hilbertClassField F) σ →ₐ[F] SeparableClosure F :=
    { toRingHom := ι.toRingHom
      commutes' := fun x ↦ hι x }
  have hle := (fieldRange_le_hilbertClassField_iff ι').2
    ⟨isUnramifiedAt_twistedField F (hilbertClassField F) σ
      (isUnramifiedAt_hilbertClassField F), hinf⟩
  exact hle ⟨y, rfl⟩

/-- The maximal extension of a Galois number field `F / ℚ` inside `narrowHilbertClassField F`
that is abelian over `ℚ`, defined as the fixed field of the commutator subgroup of
`Gal(narrowHilbertClassField F / ℚ)`. -/
noncomputable def maxAbelianFiniteUnramifiedExt (F : Type) [Field F] [NumberField F]
    [IsGalois ℚ F] :
    IntermediateField ℚ (narrowHilbertClassField F) :=
  have _ : IsGalois ℚ (narrowHilbertClassField F) := isGalois_narrowHilbertClassField_rat F
  IntermediateField.fixedField (_root_.commutator Gal(narrowHilbertClassField F/ℚ))

/-- The maximal extension of a Galois number field `F / ℚ` inside `hilbertClassField F`
that is abelian over `ℚ`, defined as the fixed field of the commutator subgroup of
`Gal(hilbertClassField F / ℚ)`. -/
noncomputable def maxAbelianUnramifiedExt (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    IntermediateField ℚ (hilbertClassField F) :=
  have _ : IsGalois ℚ (hilbertClassField F) := isGalois_hilbertClassField_rat F
  IntermediateField.fixedField (_root_.commutator Gal(hilbertClassField F/ℚ))

end HilbertClassGalois

/-! ### Part 2: Genus-Theoretic Galois Exponent Bounds (Proposition 5 and Corollary 6) -/

section GenusExponent

/-- Any number field embedding into `CyclotomicField n ℚ` over `ℚ` is abelian Galois over `ℚ`. -/
private theorem isAbelianGalois_of_algHom_cyclotomic (n : ℕ) [NeZero n]
    (F : Type*) [Field F] [NumberField F] (f : F →ₐ[ℚ] CyclotomicField n ℚ) :
    IsAbelianGalois ℚ F := by
  have _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have _ : IsAbelianGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {n} ℚ (CyclotomicField n ℚ)
  exact IsAbelianGalois.of_algHom f

/-- The fixed field of the commutator subgroup of a finite Galois extension is Galois. -/
private theorem isGalois_fixedField_commutator {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] :
    IsGalois K (IntermediateField.fixedField (_root_.commutator Gal(L/K))) := by
  have _ : (_root_.commutator Gal(L/K)).Normal := Subgroup.commutator_normal ⊤ ⊤
  exact { to_isSeparable := inferInstance, to_normal := inferInstance }

/-- The fixed field of the commutator subgroup of a finite Galois extension is abelian Galois. -/
private theorem isAbelianGalois_fixedField_commutator {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    IsAbelianGalois K (IntermediateField.fixedField (_root_.commutator Gal(L/K))) := by
  let M := IntermediateField.fixedField (_root_.commutator Gal(L/K))
  have _ : IsGalois K M := isGalois_fixedField_commutator
  refine { is_comm := ⟨fun σ τ ↦ ?_⟩ }
  obtain ⟨g₁, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
  obtain ⟨g₂, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
  have hcomm : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ M.fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_fixedField]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)
  have hres : AlgEquiv.restrictNormalHom M (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1 := by
    ext x
    have h1 := ((g₁ * g₂ * g₁⁻¹ * g₂⁻¹).restrictNormal_commutes M x).symm
    have h2 : (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) (algebraMap M L x) = algebraMap M L x :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hcomm x x.2
    exact h1.symm.trans h2
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at hres
  calc AlgEquiv.restrictNormalHom M g₁ * AlgEquiv.restrictNormalHom M g₂
      = (AlgEquiv.restrictNormalHom M g₁ * AlgEquiv.restrictNormalHom M g₂ *
          (AlgEquiv.restrictNormalHom M g₁)⁻¹ * (AlgEquiv.restrictNormalHom M g₂)⁻¹) *
          AlgEquiv.restrictNormalHom M g₂ * AlgEquiv.restrictNormalHom M g₁ := by group
    _ = AlgEquiv.restrictNormalHom M g₂ * AlgEquiv.restrictNormalHom M g₁ := by
        rw [hres, one_mul]

/-- When `F / ℚ` is abelian Galois, `F` embeds into `maxAbelianFiniteUnramifiedExt F`. -/
private theorem algebraMap_mem_maxAbelianFiniteUnramifiedExt (F : Type) [Field F] [NumberField F]
    [IsAbelianGalois ℚ F] (x : F) :
    algebraMap F (narrowHilbertClassField F) x ∈ maxAbelianFiniteUnramifiedExt F := by
  have _ : IsGalois ℚ (narrowHilbertClassField F) := isGalois_narrowHilbertClassField_rat F
  let H := narrowHilbertClassField F
  change algebraMap F H x ∈ IntermediateField.fixedField (_root_.commutator Gal(H/ℚ))
  rw [IntermediateField.mem_fixedField_iff]
  have hstab : _root_.commutator Gal(H/ℚ) ≤
      MulAction.stabilizer Gal(H/ℚ) (algebraMap F H x) := by
    rw [_root_.commutator, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [MulAction.mem_stabilizer_iff, commutatorElement_def]
    have hgF : AlgEquiv.restrictNormalHom F (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      have hcomm : AlgEquiv.restrictNormalHom F g₁ * AlgEquiv.restrictNormalHom F g₂ =
          AlgEquiv.restrictNormalHom F g₂ * AlgEquiv.restrictNormalHom F g₁ :=
        ‹IsAbelianGalois ℚ F›.is_comm.comm _ _
      rw [hcomm]
      group
    calc (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) (algebraMap F H x)
        = algebraMap F H ((AlgEquiv.restrictNormalHom F (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)) x) :=
          ((g₁ * g₂ * g₁⁻¹ * g₂⁻¹).restrictNormal_commutes F x).symm
      _ = algebraMap F H x := by rw [hgF, AlgEquiv.one_apply]
  exact fun g hg ↦ hstab hg

/-- When `F / ℚ` is abelian Galois, `F` embeds into `maxAbelianUnramifiedExt F`. -/
private theorem algebraMap_mem_maxAbelianUnramifiedExt (F : Type) [Field F] [NumberField F]
    [IsAbelianGalois ℚ F] (x : F) :
    algebraMap F (hilbertClassField F) x ∈ maxAbelianUnramifiedExt F := by
  have _ : IsGalois ℚ (hilbertClassField F) := isGalois_hilbertClassField_rat F
  let H := hilbertClassField F
  change algebraMap F H x ∈ IntermediateField.fixedField (_root_.commutator Gal(H/ℚ))
  rw [IntermediateField.mem_fixedField_iff]
  have hstab : _root_.commutator Gal(H/ℚ) ≤
      MulAction.stabilizer Gal(H/ℚ) (algebraMap F H x) := by
    rw [_root_.commutator, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [MulAction.mem_stabilizer_iff, commutatorElement_def]
    have hgF : AlgEquiv.restrictNormalHom F (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      have hcomm : AlgEquiv.restrictNormalHom F g₁ * AlgEquiv.restrictNormalHom F g₂ =
          AlgEquiv.restrictNormalHom F g₂ * AlgEquiv.restrictNormalHom F g₁ :=
        ‹IsAbelianGalois ℚ F›.is_comm.comm _ _
      rw [hcomm]
      group
    calc (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) (algebraMap F H x)
        = algebraMap F H ((AlgEquiv.restrictNormalHom F (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)) x) :=
          ((g₁ * g₂ * g₁⁻¹ * g₂⁻¹).restrictNormal_commutes F x).symm
      _ = algebraMap F H x := by rw [hgF, AlgEquiv.one_apply]
  exact fun g hg ↦ hstab hg

/-- `maxAbelianFiniteUnramifiedExt F` viewed as an intermediate field over a subfield `E` of
`F` when `F / ℚ` is abelian. -/
noncomputable def maxAbelianFiniteUnramifiedExtOver (E F : Type) [Field E]
    [Field F] [NumberField F] [IsAbelianGalois ℚ F] [Algebra E F] :
    IntermediateField E (narrowHilbertClassField F) where
  carrier := maxAbelianFiniteUnramifiedExt F
  mul_mem' ha hb := (maxAbelianFiniteUnramifiedExt F).mul_mem ha hb
  one_mem' := (maxAbelianFiniteUnramifiedExt F).one_mem
  add_mem' ha hb := (maxAbelianFiniteUnramifiedExt F).add_mem ha hb
  zero_mem' := (maxAbelianFiniteUnramifiedExt F).zero_mem
  algebraMap_mem' e := by
    rw [IsScalarTower.algebraMap_apply E F (narrowHilbertClassField F)]
    exact algebraMap_mem_maxAbelianFiniteUnramifiedExt F (algebraMap E F e)
  inv_mem' _ ha := (maxAbelianFiniteUnramifiedExt F).inv_mem ha

/-- `maxAbelianUnramifiedExt F` viewed as an intermediate field over a subfield `E` of `F` when
`F / ℚ` is abelian. -/
noncomputable def maxAbelianUnramifiedExtOver (E F : Type) [Field E]
    [Field F] [NumberField F] [IsAbelianGalois ℚ F] [Algebra E F] :
    IntermediateField E (hilbertClassField F) where
  carrier := maxAbelianUnramifiedExt F
  mul_mem' ha hb := (maxAbelianUnramifiedExt F).mul_mem ha hb
  one_mem' := (maxAbelianUnramifiedExt F).one_mem
  add_mem' ha hb := (maxAbelianUnramifiedExt F).add_mem ha hb
  zero_mem' := (maxAbelianUnramifiedExt F).zero_mem
  algebraMap_mem' e := by
    rw [IsScalarTower.algebraMap_apply E F (hilbertClassField F)]
    exact algebraMap_mem_maxAbelianUnramifiedExt F (algebraMap E F e)
  inv_mem' _ ha := (maxAbelianUnramifiedExt F).inv_mem ha

private def intermediateFieldAlgEquivOfCarrierEq {K F₁ F₂ L : Type*} [Field K] [Field F₁] [Field F₂]
    [Field L] [Algebra K F₁] [Algebra K F₂] [Algebra F₁ L] [Algebra F₂ L] [Algebra K L]
    [IsScalarTower K F₁ L] [IsScalarTower K F₂ L]
    (E₁ : IntermediateField F₁ L) (E₂ : IntermediateField F₂ L)
    (h : ∀ x : L, x ∈ E₁ ↔ x ∈ E₂) : ↥E₁ ≃ₐ[K] ↥E₂ where
  toFun x := ⟨x.1, (h x.1).mp x.2⟩
  invFun x := ⟨x.1, (h x.1).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem isGalois_maxAbelianFiniteUnramifiedExtOver (m : ℕ)
    (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    [Algebra (CyclotomicField m ℚ) F] :
    IsGalois ℚ (maxAbelianFiniteUnramifiedExtOver (CyclotomicField m ℚ) F) := by
  have _ : IsGalois ℚ (narrowHilbertClassField F) := isGalois_narrowHilbertClassField_rat F
  have _ : FiniteDimensional ℚ (narrowHilbertClassField F) :=
    FiniteDimensional.trans ℚ F (narrowHilbertClassField F)
  have _ : IsGalois ℚ (maxAbelianFiniteUnramifiedExt F) := isGalois_fixedField_commutator
  exact IsGalois.of_algEquiv
    (intermediateFieldAlgEquivOfCarrierEq (K := ℚ) (maxAbelianFiniteUnramifiedExt F)
      (maxAbelianFiniteUnramifiedExtOver (CyclotomicField m ℚ) F) fun _ ↦ Iff.rfl)

private theorem isAbelianGalois_maxAbelianFiniteUnramifiedExtOver (m : ℕ)
    (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    [Algebra (CyclotomicField m ℚ) F] :
    IsAbelianGalois ℚ (maxAbelianFiniteUnramifiedExtOver (CyclotomicField m ℚ) F) := by
  have _ : IsGalois ℚ (narrowHilbertClassField F) := isGalois_narrowHilbertClassField_rat F
  have _ : FiniteDimensional ℚ (narrowHilbertClassField F) :=
    FiniteDimensional.trans ℚ F (narrowHilbertClassField F)
  have _ : IsAbelianGalois ℚ (maxAbelianFiniteUnramifiedExt F) :=
    isAbelianGalois_fixedField_commutator
  exact IsAbelianGalois.of_algHom
    (intermediateFieldAlgEquivOfCarrierEq (K := ℚ)
      (maxAbelianFiniteUnramifiedExtOver (CyclotomicField m ℚ) F)
      (maxAbelianFiniteUnramifiedExt F) fun _ ↦ Iff.rfl).toAlgHom

private theorem isGalois_maxAbelianUnramifiedExtOver (m : ℕ)
    (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    [Algebra (CyclotomicField m ℚ) F] :
    IsGalois ℚ (maxAbelianUnramifiedExtOver (CyclotomicField m ℚ) F) := by
  have _ : IsGalois ℚ (hilbertClassField F) := isGalois_hilbertClassField_rat F
  have _ : FiniteDimensional ℚ (hilbertClassField F) :=
    FiniteDimensional.trans ℚ F (hilbertClassField F)
  have _ : IsGalois ℚ (maxAbelianUnramifiedExt F) := isGalois_fixedField_commutator
  exact IsGalois.of_algEquiv
    (intermediateFieldAlgEquivOfCarrierEq (K := ℚ) (maxAbelianUnramifiedExt F)
      (maxAbelianUnramifiedExtOver (CyclotomicField m ℚ) F) fun _ ↦ Iff.rfl)

private theorem isScalarTower_maxAbelianFiniteUnramifiedExtOver (E F : Type)
    [Field E] [NumberField E]
    [Field F] [NumberField F] [IsAbelianGalois ℚ F] [Algebra E F] :
    IsScalarTower ℚ E (maxAbelianFiniteUnramifiedExtOver E F) :=
  IsScalarTower.of_algebraMap_eq fun q ↦
    Subtype.ext (IsScalarTower.algebraMap_apply ℚ E (narrowHilbertClassField F) q)

private theorem localArtinAt_narrowHilbert_sub_eq_one (E F K : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [IsAbelianGalois ℚ F] [Algebra E F]
    [Field K] [NumberField K] [IsAbelianGalois ℚ K] [Algebra E K] [IsScalarTower ℚ E K]
    (fK : K →ₐ[E] narrowHilbertClassField F)
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : (v.adicCompletion ℚ)ˣ)
    (hx_unit : x ∈ TauCeti.unitFiltration (v.adicCompletion ℚ) 0)
    (hx_F : localArtinAt ℚ F v x = 1) :
    localArtinAt ℚ K v x = 1 := by
  let fK_rat : K →ₐ[ℚ] narrowHilbertClassField F := fK.restrictScalars ℚ
  let _ : Algebra K (narrowHilbertClassField F) := fK_rat.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K (narrowHilbertClassField F) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ (fK_rat.commutes q).symm)
  obtain ⟨wF, hwF⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 F) v
  obtain ⟨W, hW⟩ :=
    HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 (narrowHilbertClassField F)) wF
  let wK : HeightOneSpectrum (𝓞 K) := W.under (𝓞 K)
  have _ : wF.asIdeal.LiesOver v.asIdeal :=
    congrArg HeightOneSpectrum.asIdeal hwF ▸
      Ideal.over_under (A := 𝓞 ℚ) (B := 𝓞 F) wF.asIdeal
  have _ : W.asIdeal.LiesOver wF.asIdeal :=
    congrArg HeightOneSpectrum.asIdeal hW ▸
      Ideal.over_under (A := 𝓞 F) (B := 𝓞 (narrowHilbertClassField F)) W.asIdeal
  have _ : W.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans (A := 𝓞 ℚ) (B := 𝓞 F) (C := 𝓞 (narrowHilbertClassField F))
      W.asIdeal wF.asIdeal v.asIdeal
  have _ : W.asIdeal.LiesOver wK.asIdeal :=
    Ideal.over_under (A := 𝓞 K) (B := 𝓞 (narrowHilbertClassField F)) W.asIdeal
  have hv_eq : v = wK.under (𝓞 ℚ) := by
    rw [← hwF, ← hW]
    exact HeightOneSpectrum.ext
      ((Ideal.under_under (A := 𝓞 ℚ) (B := 𝓞 F) W.asIdeal).trans
        (Ideal.under_under (A := 𝓞 ℚ) (B := 𝓞 K) W.asIdeal).symm)
  have _ : wK.asIdeal.LiesOver v.asIdeal :=
    congrArg HeightOneSpectrum.asIdeal hv_eq.symm ▸
      Ideal.over_under (A := 𝓞 ℚ) (B := 𝓞 K) wK.asIdeal
  have hnormF : x ∈
      TauCeti.normGroup (v.adicCompletion ℚ) (wF.adicCompletion F) :=
    (localArtinAt_eq_one_iff_mem_normGroup v wF x).mp hx_F
  obtain ⟨y, hy⟩ := (TauCeti.mem_normGroup_iff_exists_normUnits
    (K := v.adicCompletion ℚ) (L := wF.adicCompletion F)).mp hnormF
  have hy_unit : y ∈ TauCeti.unitFiltration (wF.adicCompletion F) 0 := by
    rw [← TauCeti.normUnits_mem_unitFiltration_zero_iff
      (K := v.adicCompletion ℚ) (L := wF.adicCompletion F), hy]
    exact hx_unit
  have hadm_FH : IsAdmissibleModulus F (narrowHilbertClassField F) (narrowModulus F) :=
    isAdmissibleModulus_narrowModulus_iff.mpr (isUnramifiedAt_narrowHilbertClassField F)
  have hcond_FH : conductorExponent (wF.adicCompletion F)
      (W.adicCompletion (narrowHilbertClassField F)) = 0 := by
    rw [← exponent_abelianConductor (v := wF) (w := W)]
    have hdvd := (isAdmissibleModulus_iff_abelianConductor_dvd _).mp hadm_FH
    have h0 : (narrowModulus F).exponent wF = 0 := by
      classical
      rw [Modulus.exponent_def, narrowModulus_finitePart, ← Ideal.one_eq_top (R := 𝓞 F),
        Associates.mk_one, Associates.factors_one]
      have hirr : Irreducible (Associates.mk wF.asIdeal) :=
        Associates.irreducible_mk.mpr wF.prime.irreducible
      exact @Associates.count_zero (Ideal (𝓞 F)) _ _ _ (Associates.mk wF.asIdeal) hirr
    exact Nat.eq_zero_of_le_zero (h0 ▸ Modulus.exponent_mono hdvd wF)
  have hy_norm : y ∈ TauCeti.normGroup (wF.adicCompletion F)
      (W.adicCompletion (narrowHilbertClassField F)) := by
    have hle := TauCeti.ClassFieldTheory.unitFiltration_conductorExponent_le_normGroup
      (K := wF.adicCompletion F) (L := W.adicCompletion (narrowHilbertClassField F))
    rw [hcond_FH] at hle
    exact hle hy_unit
  have _ : IsScalarTower (v.adicCompletion ℚ) (wF.adicCompletion F)
      (W.adicCompletion (narrowHilbertClassField F)) :=
    IsScalarTower.of_algebraMap_eq' (by
      rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      refine (HeightOneSpectrum.eq_adicCompletionExtension_of_continuous
        (K := ℚ) (L := narrowHilbertClassField F) (v := v) (w := W) ?_ fun q ↦ ?_).symm
      · simp only [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
        exact (HeightOneSpectrum.continuous_adicCompletionExtension _ _ _ _).comp
          (HeightOneSpectrum.continuous_adicCompletionExtension _ _ _ _)
      · simp only [RingHom.comp_apply, HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra,
          HeightOneSpectrum.adicCompletionExtension_coe,
          IsScalarTower.algebraMap_apply ℚ F (narrowHilbertClassField F) q])
  obtain ⟨z, hz⟩ := (TauCeti.mem_normGroup_iff_exists_normUnits
    (K := wF.adicCompletion F) (L := W.adicCompletion (narrowHilbertClassField F))).mp hy_norm
  have hx_normH : x ∈ TauCeti.normGroup (v.adicCompletion ℚ)
      (W.adicCompletion (narrowHilbertClassField F)) := by
    have hxz : TauCeti.Algebra.normUnits (v.adicCompletion ℚ) z = x := by
      apply Units.ext
      have hy' : Algebra.norm (wF.adicCompletion F)
          (z : W.adicCompletion (narrowHilbertClassField F)) = y :=
        (TauCeti.Algebra.coe_normUnits (R := wF.adicCompletion F) z).symm.trans
          (congrArg Units.val hz)
      rw [TauCeti.Algebra.coe_normUnits,
        ← Algebra.norm_norm (R := v.adicCompletion ℚ) (S := wF.adicCompletion F),
        hy', ← TauCeti.Algebra.coe_normUnits, hy]
    rw [← hxz]
    exact TauCeti.normUnits_mem_normGroup (K := v.adicCompletion ℚ)
      (L := W.adicCompletion (narrowHilbertClassField F)) z
  have _ : IsScalarTower (v.adicCompletion ℚ) (wK.adicCompletion K)
      (W.adicCompletion (narrowHilbertClassField F)) :=
    IsScalarTower.of_algebraMap_eq' (by
      rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      refine (HeightOneSpectrum.eq_adicCompletionExtension_of_continuous
        (K := ℚ) (L := narrowHilbertClassField F) (v := v) (w := W) ?_ fun q ↦ ?_).symm
      · simp only [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
        exact (HeightOneSpectrum.continuous_adicCompletionExtension _ _ _ _).comp
          (HeightOneSpectrum.continuous_adicCompletionExtension _ _ _ _)
      · simp only [RingHom.comp_apply, HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra,
          HeightOneSpectrum.adicCompletionExtension_coe,
          IsScalarTower.algebraMap_apply ℚ K (narrowHilbertClassField F) q])
  have hx_normK : x ∈
      TauCeti.normGroup (v.adicCompletion ℚ) (wK.adicCompletion K) :=
    AlgHom.normGroup_le_normGroup
      (IsScalarTower.toAlgHom (v.adicCompletion ℚ)
        (wK.adicCompletion K) (W.adicCompletion (narrowHilbertClassField F))) hx_normH
  have h0 := normGroup_le_ker_localArtinAt v wK hx_normK
  rwa [MonoidHom.mem_ker] at h0

private theorem prop5_aux (m : ℕ) [NeZero m]
    (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    [Algebra (CyclotomicField m ℚ) F]
    (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    [Algebra (CyclotomicField m ℚ) K]
    (fK : K →ₐ[CyclotomicField m ℚ] narrowHilbertClassField F)
    (σ : Gal(K/CyclotomicField m ℚ)) :
    σ ^ Module.finrank (CyclotomicField m ℚ) F = 1 := by
  set d := Module.finrank (CyclotomicField m ℚ) F
  have _ : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have _ : IsAbelianGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {m} ℚ (CyclotomicField m ℚ)
  let ιF : F →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let σ₀ : Gal(K/ℚ) := σ.restrictScalars ℚ
  obtain ⟨c, hc⟩ := ideleClassArtinMap_surjective ℚ K σ₀
  let fQm : CyclotomicField m ℚ →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ (CyclotomicField m ℚ) K
  have hσ₀_Qm : fQm.restrictNormalHom σ₀ = 1 := by
    ext x
    have hcomm := fQm.restrictNormalHom_commutes σ₀ x
    have hfix : σ₀ (fQm x) = fQm x := σ.commutes x
    rw [hfix] at hcomm
    exact fQm.injective hcomm
  have hc_Qm : ideleClassArtinMap ℚ (CyclotomicField m ℚ) c = 1 := by
    apply Group.Abelianization.of_injective
    apply ofMul_eq_zero.mp
    rw [of_ideleClassArtinMap ℚ (CyclotomicField m ℚ) (IsSepClosed.lift.comp fQm) c]
    have hcomp := DFunLike.congr_fun
      (globalArtinMap_comp (K := ℚ) (M := CyclotomicField m ℚ) (L := K) fQm IsSepClosed.lift)
      (Additive.ofMul c)
    rw [← hcomp, AddMonoidHom.comp_apply]
    change Additive.ofMul (Group.Abelianization.map fQm.restrictNormalHom
      ((globalArtinMap ℚ K IsSepClosed.lift (Additive.ofMul c)).toMul)) = 0
    rw [← of_ideleClassArtinMap ℚ K IsSepClosed.lift c, hc, Group.Abelianization.map_of,
      hσ₀_Qm, map_one]
    rfl
  have hc_ray : c ∈ raySubgroup (ratModulus m (NeZero.ne m)) := by
    rw [← range_ideleClassNormMap_eq_raySubgroup_ratModulus m (CyclotomicField m ℚ),
      ← ker_ideleClassArtinMap]
    exact hc_Qm
  obtain ⟨a, ha_cong, ha_eq⟩ := mem_raySubgroup_iff.mp hc_ray
  have hfin : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      localArtinAt ℚ K v (v.ideleFiniteCoord (a ^ d)) = 1 := by
    intro v
    let uv := v.ideleFiniteCoord a
    have huv_filt : uv ∈ TauCeti.unitFiltration (v.adicCompletion ℚ)
        ((ratModulus m (NeZero.ne m)).exponent v) :=
      ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration ha_cong v
    have hadm : IsAdmissibleModulus ℚ (CyclotomicField m ℚ) (ratModulus m (NeZero.ne m)) :=
      isAdmissibleModulus_ratModulus m (CyclotomicField m ℚ)
    have hcond : (abelianConductor ℚ (CyclotomicField m ℚ)).exponent v ≤
        (ratModulus m (NeZero.ne m)).exponent v :=
      Modulus.exponent_mono ((isAdmissibleModulus_iff_abelianConductor_dvd _).mp hadm) v
    have huv_norm : (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v uv : IdeleClassGroup (𝓞 ℚ) ℚ) ∈
        (ideleClassNormMap ℚ (CyclotomicField m ℚ) :
          IdeleClassGroup (𝓞 (CyclotomicField m ℚ)) (CyclotomicField m ℚ) →*
            IdeleClassGroup (𝓞 ℚ) ℚ).range :=
      (exponent_abelianConductor_le_iff v).mp hcond uv huv_filt
    obtain ⟨z, hz⟩ := huv_norm
    have huvd_norm : (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v (uv ^ d) : IdeleClassGroup (𝓞 ℚ) ℚ) ∈
        (ideleClassNormMap ℚ F : IdeleClassGroup (𝓞 F) F →* IdeleClassGroup (𝓞 ℚ) ℚ).range := by
      refine ⟨ideleClassExtension (CyclotomicField m ℚ) F z, ?_⟩
      calc (ideleClassNormMap ℚ F
              (ideleClassExtension (CyclotomicField m ℚ) F z) : IdeleClassGroup (𝓞 ℚ) ℚ)
          = ideleClassNormMap ℚ (CyclotomicField m ℚ)
              (ideleClassNormMap (CyclotomicField m ℚ) F
                (ideleClassExtension (CyclotomicField m ℚ) F z)) :=
            (DFunLike.congr_fun (ideleClassNormMap_comp ℚ (CyclotomicField m ℚ) F)
              (ideleClassExtension (CyclotomicField m ℚ) F z)).symm
        _ = ideleClassNormMap ℚ (CyclotomicField m ℚ) (z ^ d) := by
            rw [ideleClassNormMap_ideleClassExtension]
        _ = ((IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v (uv ^ d) : IdeleGroup (𝓞 ℚ) ℚ) :
              IdeleClassGroup (𝓞 ℚ) ℚ) := by
            have hz' : ideleClassNormMap ℚ (CyclotomicField m ℚ) z =
                ((IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v uv : IdeleGroup (𝓞 ℚ) ℚ) :
                  IdeleClassGroup (𝓞 ℚ) ℚ) := hz
            rw [map_pow, hz', ← QuotientGroup.mk_pow, map_pow]
    have hArtinF : localArtinAt ℚ F v (uv ^ d) = 1 := by
      apply ofMul_eq_zero.mp
      exact (globalArtinMap_local (K := ℚ) (L := F) ιF v (uv ^ d)).symm.trans
        ((globalArtinMap_eq_zero_iff (K := ℚ) (L := F) ιF _).mpr huvd_norm)
    have huvd_unit : uv ^ d ∈ TauCeti.unitFiltration (v.adicCompletion ℚ) 0 :=
      pow_mem (TauCeti.unitFiltration_antitone (Nat.zero_le _) huv_filt) d
    have hres := localArtinAt_narrowHilbert_sub_eq_one
      (CyclotomicField m ℚ) F K fK v (uv ^ d) huvd_unit hArtinF
    simpa only [map_pow] using hres
  have hinf : ∀ w : InfinitePlace ℚ,
      infiniteLocalArtinAt ℚ K w (w.ideleInfiniteCoord (a ^ d)) = 1 := by
    intro w
    have hw_eq : w = Rat.infinitePlace := by
      apply InfinitePlace.ext
      intro x
      rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
        Subsingleton.elim w.embedding Rat.infinitePlace.embedding]
    subst hw_eq
    have hinf_mem : (⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ :
        {w : InfinitePlace ℚ // w.IsReal}) ∈ (ratModulus m (NeZero.ne m)).infinitePart := by
      rw [ratModulus_infinitePart]
      exact Finset.mem_singleton.mpr (Subtype.ext rfl)
    have ha_pos : 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (Rat.infinitePlace.ideleInfiniteCoord a : Rat.infinitePlace.Completion) :=
      (mem_ideleCongruenceSubgroup_iff.mp ha_cong).2.2
        ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ hinf_mem
    have had_pos : 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (Rat.infinitePlace.ideleInfiniteCoord (a ^ d) : Rat.infinitePlace.Completion) := by
      rw [map_pow, Units.val_pow_eq_pow_val, map_pow]
      exact pow_pos ha_pos d
    exact infiniteLocalArtinAt_eq_one_of_pos Rat.isReal_infinitePlace had_pos
  have hglobal0 := globalArtinMap_eq_zero_of_forall_eq_one ℚ K IsSepClosed.lift hfin hinf
  have hσ₀d : σ₀ ^ d = 1 := by
    apply Group.Abelianization.of_injective
    apply ofMul_eq_zero.mp
    have hmk : ((a ^ d : IdeleGroup (𝓞 ℚ) ℚ) : IdeleClassGroup (𝓞 ℚ) ℚ) = c ^ d := by
      rw [← ha_eq, QuotientGroup.mk'_apply, QuotientGroup.mk_pow]
    rw [← hc, ← map_pow, ← hmk, of_ideleClassArtinMap ℚ K IsSepClosed.lift, hglobal0]
    rfl
  exact AlgEquiv.ext fun x ↦ by
    have hx := AlgEquiv.congr_fun hσ₀d x
    simpa [σ₀] using hx

/-- **Section 5, Proposition 5**: For an abelian number field $F / \mathbb{Q}$ containing
$\mathbb{Q}(\zeta_m)$ ($m \ge 1$; in particular $\mathbb{Q}(\zeta_m) \subseteq F \subseteq
\mathbb{Q}(\zeta_n)$) and $d = [F : \mathbb{Q}(\zeta_m)]$, every automorphism
$\sigma \in \mathrm{Gal}(K / \mathbb{Q}(\zeta_m))$ of the maximal extension $K$ of $F$ unramified
at all finite primes and abelian over $\mathbb{Q}$ satisfies $\sigma^d = 1$. -/
theorem prop5_gal_maxAbelianFiniteUnramifiedExt_pow_eq_one (m : ℕ) [NeZero m]
    (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    [Algebra (CyclotomicField m ℚ) F]
    (σ : Gal(maxAbelianFiniteUnramifiedExtOver (CyclotomicField m ℚ) F/CyclotomicField m ℚ)) :
    σ ^ Module.finrank (CyclotomicField m ℚ) F = 1 := by
  let K := maxAbelianFiniteUnramifiedExtOver (CyclotomicField m ℚ) F
  have _ : IsGalois ℚ K := isGalois_maxAbelianFiniteUnramifiedExtOver m F
  have _ : IsAbelianGalois ℚ K := isAbelianGalois_maxAbelianFiniteUnramifiedExtOver m F
  exact prop5_aux m F K K.val σ

/-- **Section 5, Proposition 5 (exponent form)**: The exponent of
$\mathrm{Gal}(K / \mathbb{Q}(\zeta_m))$ divides $[F : \mathbb{Q}(\zeta_m)]$. -/
theorem prop5_exponent_gal_maxAbelianFiniteUnramifiedExt_dvd (m : ℕ) [NeZero m]
    (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    [Algebra (CyclotomicField m ℚ) F] :
    Monoid.exponent
      Gal(maxAbelianFiniteUnramifiedExtOver (CyclotomicField m ℚ) F/CyclotomicField m ℚ) ∣
        Module.finrank (CyclotomicField m ℚ) F :=
  Monoid.exponent_dvd_of_forall_pow_eq_one
    (prop5_gal_maxAbelianFiniteUnramifiedExt_pow_eq_one m F)

private theorem cor6_aux (m : ℕ) [NeZero m]
    (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    [Algebra (CyclotomicField m ℚ) F]
    (K : IntermediateField (CyclotomicField m ℚ) (narrowHilbertClassField F))
    (hK : K = maxAbelianFiniteUnramifiedExtOver (CyclotomicField m ℚ) F)
    (K' : IntermediateField (CyclotomicField m ℚ) (hilbertClassField F))
    (hK' : K' = maxAbelianUnramifiedExtOver (CyclotomicField m ℚ) F)
    (σ : Gal(K'/CyclotomicField m ℚ)) :
    σ ^ Module.finrank (CyclotomicField m ℚ) F = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank (CyclotomicField m ℚ) F = d := ⟨_, rfl⟩
  rw [hd]
  have _ : IsGalois ℚ (hilbertClassField F) := isGalois_hilbertClassField_rat F
  have _ : IsGalois ℚ (narrowHilbertClassField F) := isGalois_narrowHilbertClassField_rat F
  have _ : FiniteDimensional ℚ (hilbertClassField F) :=
    FiniteDimensional.trans ℚ F (hilbertClassField F)
  have _ : FiniteDimensional ℚ (narrowHilbertClassField F) :=
    FiniteDimensional.trans ℚ F (narrowHilbertClassField F)
  have _ : IsGalois ℚ K' := hK' ▸ isGalois_maxAbelianUnramifiedExtOver m F
  have _ : IsGalois ℚ K := hK ▸ isGalois_maxAbelianFiniteUnramifiedExtOver m F
  have _ : IsAbelianGalois ℚ K := hK ▸ isAbelianGalois_maxAbelianFiniteUnramifiedExtOver m F
  have _ : IsScalarTower ℚ (CyclotomicField m ℚ) K :=
    hK ▸ isScalarTower_maxAbelianFiniteUnramifiedExtOver (CyclotomicField m ℚ) F
  have _ : IsGalois (CyclotomicField m ℚ) K' :=
    IsGalois.tower_top_of_isGalois ℚ (CyclotomicField m ℚ) K'
  have _ : IsGalois (CyclotomicField m ℚ) K :=
    IsGalois.tower_top_of_isGalois ℚ (CyclotomicField m ℚ) K
  have hle_hn : hilbertClassField F ≤ narrowHilbertClassField F :=
    hilbertClassField_le_narrowHilbertClassField F
  have hmem : ∀ y : K', IntermediateField.inclusion hle_hn (y : hilbertClassField F) ∈ K := by
    rintro ⟨y, hy⟩
    rw [hK]
    change IntermediateField.inclusion hle_hn y ∈
      IntermediateField.fixedField (_root_.commutator Gal(narrowHilbertClassField F/ℚ))
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    let gH : Gal(hilbertClassField F/ℚ) :=
      ((IntermediateField.inclusion hle_hn).restrictScalars ℚ).restrictNormalHom g
    have hgH : gH ∈ _root_.commutator Gal(hilbertClassField F/ℚ) := by
      have hstab : _root_.commutator Gal(narrowHilbertClassField F/ℚ) ≤
          (_root_.commutator Gal(hilbertClassField F/ℚ)).comap
            ((IntermediateField.inclusion hle_hn).restrictScalars ℚ).restrictNormalHom := by
        rw [_root_.commutator, Subgroup.commutator_le]
        intro a _ b _
        rw [Subgroup.mem_comap, map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact hstab hg
    have hy' : y ∈ IntermediateField.fixedField (_root_.commutator Gal(hilbertClassField F/ℚ)) := by
      change y ∈ (K' : Set (hilbertClassField F)) at hy
      rw [hK'] at hy
      exact hy
    have hy_fix : gH y = y :=
      (IntermediateField.mem_fixedField_iff _ _).mp hy' gH hgH
    calc g (IntermediateField.inclusion hle_hn y)
        = IntermediateField.inclusion hle_hn (gH y) :=
          (((IntermediateField.inclusion hle_hn).restrictScalars ℚ).restrictNormalHom_commutes
            g y).symm
      _ = IntermediateField.inclusion hle_hn y := by rw [hy_fix]
  let ι : K' →ₐ[CyclotomicField m ℚ] K :=
    { toFun := fun y ↦ ⟨IntermediateField.inclusion hle_hn (y : hilbertClassField F), hmem y⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun q ↦ by
        apply Subtype.ext
        change IntermediateField.inclusion hle_hn
          (algebraMap (CyclotomicField m ℚ) (hilbertClassField F) q) =
          algebraMap (CyclotomicField m ℚ) (narrowHilbertClassField F) q
        rw [IsScalarTower.algebraMap_apply (CyclotomicField m ℚ) F (hilbertClassField F),
          IsScalarTower.algebraMap_apply (CyclotomicField m ℚ) F (narrowHilbertClassField F)]
        rfl }
  let τ' : Gal(K/CyclotomicField m ℚ) :=
    (ι.equivFieldRange.symm.trans (ι.comp σ.toAlgHom).equivFieldRange).liftNormal K
  have hτ'_apply : ∀ y : K', τ' (ι y) = ι (σ y) := fun y ↦
    AlgHom.liftNormal_equivFieldRange_apply ι (ι.comp σ.toAlgHom) y
  have hpow : τ' ^ d = 1 := hd ▸ prop5_aux m F K K.val τ'
  have hiter : ∀ (k : ℕ) (y : K'), (τ' ^ k) (ι y) = ι ((σ ^ k) y) := by
    intro k y
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      calc (τ' ^ (k + 1)) (ι y)
          = (τ' ^ k) (τ' (ι y)) := AlgEquiv.mul_apply (τ' ^ k) τ' (ι y)
        _ = (τ' ^ k) (ι (σ y)) := congrArg (τ' ^ k) (hτ'_apply y)
        _ = ι ((σ ^ k) (σ y)) := ih (σ y)
        _ = ι ((σ ^ (k + 1)) y) := congrArg ι (AlgEquiv.mul_apply (σ ^ k) σ y).symm
  refine AlgEquiv.ext fun y ↦ Subtype.ext (Subtype.ext ?_)
  have h1 : (τ' ^ d) (ι y) = ι ((σ ^ d) y) := hiter d y
  have h2 : (τ' ^ d) (ι y) = ι y :=
    (congrArg (fun g : Gal(K/CyclotomicField m ℚ) ↦ g (ι y)) hpow).trans
      (AlgEquiv.one_apply (ι y))
  have h3 : ι ((σ ^ d) y) = ι y := h1.symm.trans h2
  have h4 := congrArg (fun z : K ↦ ((z : narrowHilbertClassField F) : SeparableClosure F)) h3
  exact h4.trans
    (congrArg (fun w : K' ↦ ((w : hilbertClassField F) : SeparableClosure F))
      (AlgEquiv.one_apply (R := CyclotomicField m ℚ) y).symm)

/-- **Section 5, Corollary 6**: For an abelian number field $F / \mathbb{Q}$ containing
$\mathbb{Q}(\zeta_m)$ ($m \ge 1$; in particular $\mathbb{Q}(\zeta_m) \subseteq F \subseteq
\mathbb{Q}(\zeta_n)$) and $d = [F : \mathbb{Q}(\zeta_m)]$, every automorphism
$\sigma \in \mathrm{Gal}(K' / \mathbb{Q}(\zeta_m))$ of the maximal extension $K'$ of $F$
unramified at all primes (finite and infinite) and abelian over $\mathbb{Q}$ satisfies
$\sigma^d = 1$. -/
theorem cor6_gal_maxAbelianUnramifiedExt_pow_eq_one (m : ℕ) [NeZero m]
    (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    [Algebra (CyclotomicField m ℚ) F]
    (σ : Gal(maxAbelianUnramifiedExtOver (CyclotomicField m ℚ) F/CyclotomicField m ℚ)) :
    σ ^ Module.finrank (CyclotomicField m ℚ) F = 1 :=
  cor6_aux m F _ rfl _ rfl σ

/-- **Section 5, Corollary 6 (exponent form)**: The exponent of
$\mathrm{Gal}(K' / \mathbb{Q}(\zeta_m))$ divides $[F : \mathbb{Q}(\zeta_m)]$. -/
theorem cor6_exponent_gal_maxAbelianUnramifiedExt_dvd (m : ℕ) [NeZero m]
    (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    [Algebra (CyclotomicField m ℚ) F] :
    Monoid.exponent
      Gal(maxAbelianUnramifiedExtOver (CyclotomicField m ℚ) F/CyclotomicField m ℚ) ∣
        Module.finrank (CyclotomicField m ℚ) F :=
  Monoid.exponent_dvd_of_forall_pow_eq_one
    (cor6_gal_maxAbelianUnramifiedExt_pow_eq_one m F)

end GenusExponent

/-! ### Part 3: Relative Norm Exponent Theorem (Theorem 4) -/

section NormExponent

/-- The idele-class norm maps the principal ray subgroup `raySubgroup (Modulus.one L)` into
`raySubgroup (Modulus.one K)`. -/
private theorem ideleClassNormMap_mem_raySubgroup_one (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {c : IdeleClassGroup (𝓞 L) L} (hc : c ∈ raySubgroup (Modulus.one L)) :
    ideleClassNormMap K L c ∈ raySubgroup (Modulus.one K) := by
  obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc
  rw [QuotientGroup.mk'_apply, ideleClassNormMap_mk, ← QuotientGroup.mk'_apply]
  refine mem_raySubgroup_iff.mpr ⟨ideleNormMap K L x, ?_, rfl⟩
  rw [mem_ideleCongruenceSubgroup_iff]
  refine ⟨fun v _ ↦ ?_, fun v hv ↦ ?_,
    fun w hw ↦ by simp [Modulus.one_infinitePart] at hw⟩
  · rw [← HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff,
      ideleFiniteCoord_ideleNormMap, finprod_eq_prod _ (Set.toFinite _)]
    refine prod_mem fun w _ ↦ ?_
    have _ := w.2
    have hw0 : w.1.ideleFiniteCoord x ∈
        TauCeti.unitFiltration (w.1.adicCompletion L) ((Modulus.one L).exponent w.1) :=
      ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx w.1
    have hexp : (Modulus.one L).exponent w.1 = 0 := by
      classical
      rw [Modulus.exponent_def, Modulus.one_finitePart, ← Ideal.one_eq_top (R := 𝓞 L),
        Associates.mk_one, Associates.factors_one]
      have hirr : Irreducible (Associates.mk w.1.asIdeal) :=
        Associates.irreducible_mk.mpr w.1.prime.irreducible
      exact @Associates.count_zero (Ideal (𝓞 L)) _ _ _ (Associates.mk w.1.asIdeal) hirr
    rw [hexp] at hw0
    exact TauCeti.normUnits_mem_unitFiltration_zero_iff.mpr hw0
  · simp only [Modulus.one_finitePart] at hv
    exact (v.prime.not_dvd_one ((Ideal.one_eq_top (R := 𝓞 K)) ▸ hv)).elim

/-- At the trivial modulus `Modulus.one K`, the class of an idele concentrated as a uniformizer
at a finite place `v` maps to `ClassGroup.mk0 v`. -/
private theorem oneEquivClassGroup_rayClassQuotient_ofAdicCompletion_of_isUniformizer
    (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (π : (v.adicCompletion K)ˣ) (hπ : TauCeti.IsUniformizer (v.adicCompletion K) π) :
    oneEquivClassGroup (rayClassQuotient (Modulus.one K)
      (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π)) =
      ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩ := by
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [IdeleClassGroup.ofAdicCompletion_apply, oneEquivClassGroup_rayClassQuotient_mk,
    FiniteAdeleRing.toClassGroup_apply,
    HeightOneSpectrum.toFractionalIdeal_toFiniteIdele_ofAdicCompletion_of_eq_exp_neg_one v
      (v.isUniformizer_iff_valued_eq_exp_neg_one.1 hπ),
    ← ClassGroup.mk_mk0 (K := K)]
  exact congrArg (ClassGroup.mk K)
    (Units.ext (HeightOneSpectrum.coe_unitOfPrime v K) :
      v.unitOfPrime K = FractionalIdeal.mk0 K
        ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)

/-- The idele-class norm map induces `ClassGroup.relNorm` on class groups via the trivial-modulus
ray class quotient. -/
private theorem oneEquivClassGroup_rayClassQuotient_ideleClassNormMap (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (c : IdeleClassGroup (𝓞 L) L) :
    oneEquivClassGroup (rayClassQuotient (Modulus.one K) (ideleClassNormMap K L c)) =
      ClassGroup.relNorm (𝓞 K) (oneEquivClassGroup (rayClassQuotient (Modulus.one L) c)) := by
  let f : IdeleClassGroup (𝓞 L) L →* ClassGroup (𝓞 K) :=
    (oneEquivClassGroup.toMonoidHom.comp (rayClassQuotient (Modulus.one K))).comp
      (ideleClassNormMap K L).toMonoidHom
  let g : IdeleClassGroup (𝓞 L) L →* ClassGroup (𝓞 K) :=
    (ClassGroup.relNorm (𝓞 K)).comp
      (oneEquivClassGroup.toMonoidHom.comp (rayClassQuotient (Modulus.one L)))
  suffices hfg : f = g from DFunLike.congr_fun hfg c
  refine ideleClassGroup_hom_ext_of_raySubgroup_le (𝔪 := Modulus.one L) ?_ ?_ ?_
  · intro y hy
    rw [MonoidHom.mem_ker]
    have hmem : ideleClassNormMap K L y ∈ (rayClassQuotient (Modulus.one K)).ker :=
      (ker_rayClassQuotient (Modulus.one K)).symm ▸ ideleClassNormMap_mem_raySubgroup_one K L hy
    have h1 : rayClassQuotient (Modulus.one K) (ideleClassNormMap K L y) = 1 := hmem
    change oneEquivClassGroup (rayClassQuotient (Modulus.one K) (ideleClassNormMap K L y)) = 1
    rw [h1, map_one]
  · intro y hy
    rw [MonoidHom.mem_ker]
    have hmem : y ∈ (rayClassQuotient (Modulus.one L)).ker :=
      (ker_rayClassQuotient (Modulus.one L)).symm ▸ hy
    have h1 : rayClassQuotient (Modulus.one L) y = 1 := hmem
    change ClassGroup.relNorm (𝓞 K) (oneEquivClassGroup (rayClassQuotient (Modulus.one L) y)) = 1
    rw [h1, map_one, map_one]
  · intro w _ π hπ
    have hw_nzd : w.asIdeal ∈ (Ideal (𝓞 L))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr w.ne_bot
    have hv_nzd : (w.under (𝓞 K)).asIdeal ∈ (Ideal (𝓞 K))⁰ :=
      mem_nonZeroDivisors_iff_ne_zero.mpr (w.under (𝓞 K)).ne_bot
    have hg_val : g (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w π) =
        (ClassGroup.mk0 ⟨(w.under (𝓞 K)).asIdeal, hv_nzd⟩) ^
          (w.asIdeal.inertiaDeg (𝓞 K)) := by
      change ClassGroup.relNorm (𝓞 K) (oneEquivClassGroup (rayClassQuotient (Modulus.one L)
        (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w π))) = _
      rw [oneEquivClassGroup_rayClassQuotient_ofAdicCompletion_of_isUniformizer L w π hπ,
        ClassGroup.relNorm_mk0]
      have hnorm : Ideal.relNorm0 (𝓞 K) ⟨w.asIdeal, hw_nzd⟩ =
          ⟨(w.under (𝓞 K)).asIdeal, hv_nzd⟩ ^ (w.asIdeal.inertiaDeg (𝓞 K)) := by
        apply Subtype.ext
        rw [Ideal.coe_relNorm0, SubmonoidClass.coe_pow]
        have _ : w.asIdeal.IsMaximal := w.isMaximal
        have _ : (w.under (𝓞 K)).asIdeal.IsMaximal := (w.under (𝓞 K)).isMaximal
        exact Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal
      rw [hnorm, map_pow]
    set v := w.under (𝓞 K)
    have _ : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under (A := 𝓞 K) (B := 𝓞 L) w.asIdeal
    obtain ⟨πv, hπv⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    let u0 : (v.adicCompletion K)ˣ :=
      TauCeti.Algebra.normUnits (v.adicCompletion K) π *
        πv ^ (-(TauCeti.normalizedValuation (v.adicCompletion K)
          (TauCeti.Algebra.normUnits (v.adicCompletion K) π)).toAdd)
    have hu0_mem : u0 ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 :=
      TauCeti.mul_zpow_neg_mem_unitFiltration_zero ((TauCeti.isUniformizer_def πv).mp hπv) _
    have hu0_ray : IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u0 ∈ raySubgroup (Modulus.one K) := by
      rw [IdeleClassGroup.ofAdicCompletion_apply,
        TauCeti.GlobalNumberFields.mk_mem_raySubgroup_iff]
      refine Subgroup.mem_sup_left ?_
      rw [mem_ideleCongruenceSubgroup_iff]
      refine ⟨fun v' _ ↦ ?_, fun v' hv' ↦ ?_,
        fun w' hw' ↦ by simp [Modulus.one_infinitePart] at hw'⟩
      · by_cases hv' : v' = v
        · subst hv'
          rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self,
            ← HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
          exact hu0_mem
        · rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v' hv',
            Units.val_one, map_one]
      · simp only [Modulus.one_finitePart] at hv'
        exact (v'.prime.not_dvd_one ((Ideal.one_eq_top (R := 𝓞 K)) ▸ hv')).elim
    have hdeg_eq : (TauCeti.normalizedValuation (v.adicCompletion K)
        (TauCeti.Algebra.normUnits (v.adicCompletion K) π)).toAdd =
        (w.asIdeal.inertiaDeg (𝓞 K) : ℤ) := by
      rw [TauCeti.toAdd_normalizedValuation_norm, (TauCeti.isUniformizer_def π).mp hπ,
        toAdd_ofAdd, mul_one]
      have hfin_eq : TauCeti.inertiaDegree (v.adicCompletion K) (w.adicCompletion L) =
          w.asIdeal.inertiaDeg (𝓞 K) :=
        (TauCeti.inertiaDegree_def (v.adicCompletion K) (w.adicCompletion L)).trans
          (v.finrank_residueField_adicCompletion (K := K) (L := L) (w := w))
      exact congrArg Nat.cast hfin_eq
    have hnorm_fac : TauCeti.Algebra.normUnits (v.adicCompletion K) π =
        u0 * πv ^ (w.asIdeal.inertiaDeg (𝓞 K)) := by
      dsimp only [u0]
      rw [hdeg_eq, zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel, mul_one]
    have hf_val : f (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w π) =
        (ClassGroup.mk0 ⟨v.asIdeal, hv_nzd⟩) ^ (w.asIdeal.inertiaDeg (𝓞 K)) := by
      change oneEquivClassGroup (rayClassQuotient (Modulus.one K)
        (ideleClassNormMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w π))) = _
      rw [ideleClassNormMap_ofAdicCompletion v w π, hnorm_fac, map_mul, map_pow, map_mul, map_pow]
      have hu0_one : rayClassQuotient (Modulus.one K)
          (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u0) = 1 := by
        rw [← MonoidHom.mem_ker, ker_rayClassQuotient]
        exact hu0_ray
      rw [hu0_one, one_mul, map_pow,
        oneEquivClassGroup_rayClassQuotient_ofAdicCompletion_of_isUniformizer K v πv hπv]
    exact hf_val.trans hg_val.symm

private theorem ideleClass_pow_mem_range_ideleClassNormMap_sub
    (m n : ℕ) [NeZero m] [NeZero n]
    (F E : Type) [Field F] [NumberField F]
    [Algebra (CyclotomicField m ℚ) F]
    [Algebra F (CyclotomicField n ℚ)]
    [Field E] [NumberField E] [Algebra F E] [IsScalarTower ℚ F E] [IsAbelianGalois F E]
    (fE1 : E →ₐ[F] CyclotomicField n ℚ)
    (fE2 : E →ₐ[F] hilbertClassField F)
    (xF : IdeleClassGroup (𝓞 F) F) :
    xF ^ Module.finrank (CyclotomicField m ℚ) F ∈
      (ideleClassNormMap F E : IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range := by
  let Qm := CyclotomicField m ℚ
  let Qn := CyclotomicField n ℚ
  let d : ℕ := Module.finrank (CyclotomicField m ℚ) F
  have _ : IsCyclotomicExtension {n} ℚ Qn := CyclotomicField.isCyclotomicExtension n ℚ
  have _ : IsAbelianGalois ℚ Qn := IsCyclotomicExtension.isAbelianGalois {n} ℚ Qn
  have _ : IsAbelianGalois ℚ F :=
    isAbelianGalois_of_algHom_cyclotomic n F (IsScalarTower.toAlgHom ℚ F Qn)
  have _ : IsGalois ℚ (hilbertClassField F) := isGalois_hilbertClassField_rat F
  have _ : FiniteDimensional ℚ (hilbertClassField F) :=
    FiniteDimensional.trans ℚ F (hilbertClassField F)
  have hE_ab : IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom (fE1.restrictScalars ℚ)
  let fE2_rat : E →ₐ[ℚ] hilbertClassField F := fE2.restrictScalars ℚ
  let _ : Algebra E (hilbertClassField F) := fE2_rat.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ E (hilbertClassField F) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ (fE2_rat.commutes q).symm)
  have hE_le : ∀ z : E, fE2 z ∈ maxAbelianUnramifiedExt F := by
    intro z
    rw [maxAbelianUnramifiedExt, IntermediateField.mem_fixedField_iff
      (F := ℚ) (E := hilbertClassField F)]
    have hstab : _root_.commutator Gal(hilbertClassField F/ℚ) ≤
        MulAction.stabilizer Gal(hilbertClassField F/ℚ) (fE2 z) := by
      rw [_root_.commutator, Subgroup.commutator_le]
      intro g₁ _ g₂ _
      rw [MulAction.mem_stabilizer_iff, commutatorElement_def]
      have hcomm : AlgEquiv.restrictNormalHom E g₁ * AlgEquiv.restrictNormalHom E g₂ =
          AlgEquiv.restrictNormalHom E g₂ * AlgEquiv.restrictNormalHom E g₁ :=
        hE_ab.is_comm.comm _ _
      have hgE : AlgEquiv.restrictNormalHom E (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcomm]
        group
      change (g₁ * g₂ * g₁⁻¹ * g₂⁻¹).restrictNormal E = 1 at hgE
      have h1 := ((g₁ * g₂ * g₁⁻¹ * g₂⁻¹).restrictNormal_commutes E z).symm
      rw [hgE, AlgEquiv.one_apply] at h1
      exact h1
    exact fun g hg ↦ hstab hg
  let τ : Gal(hilbertClassField F/F) :=
    hilbertClassArtinEquiv F (oneEquivClassGroup (rayClassQuotient (Modulus.one F) xF))
  have hτ_eq : τ = ideleClassArtinMap F (hilbertClassField F) xF :=
    (hilbertClassArtinEquiv_oneEquivClassGroup (rayClassQuotient (Modulus.one F) xF)).trans
      ((rayClassArtinEquiv_apply (Modulus.one F)
          (rayClassQuotient (Modulus.one F) xF)).trans
        (rayClassArtinMap_rayClassQuotient (L := hilbertClassField F)
          (isAdmissibleModulus_rayClassField (Modulus.one F)) xF))
  let K' := maxAbelianUnramifiedExtOver Qm F
  have _ : IsGalois ℚ K' := isGalois_maxAbelianUnramifiedExtOver m F
  let τ_K'_rat : Gal(K'/ℚ) :=
    (IsScalarTower.toAlgHom ℚ K' (hilbertClassField F)).restrictNormalHom (τ.restrictScalars ℚ)
  let σ_K' : Gal(K'/Qm) :=
    { toRingEquiv := τ_K'_rat.toRingEquiv
      commutes' := fun q ↦ by
        apply Subtype.ext
        have h1 : ((τ_K'_rat ⟨algebraMap Qm (hilbertClassField F) q, K'.algebraMap_mem q⟩ : K') :
            hilbertClassField F) =
            (τ.restrictScalars ℚ) (algebraMap Qm (hilbertClassField F) q) :=
          (IsScalarTower.toAlgHom ℚ K' (hilbertClassField F)).restrictNormalHom_commutes
            (τ.restrictScalars ℚ) ⟨algebraMap Qm (hilbertClassField F) q, K'.algebraMap_mem q⟩
        change ((τ_K'_rat ⟨algebraMap Qm (hilbertClassField F) q, K'.algebraMap_mem q⟩ : K') :
            hilbertClassField F) = algebraMap Qm (hilbertClassField F) q
        rw [h1]
        change τ (algebraMap Qm (hilbertClassField F) q) = algebraMap Qm (hilbertClassField F) q
        rw [IsScalarTower.algebraMap_apply Qm F (hilbertClassField F)]
        exact τ.commutes (algebraMap Qm F q) }
  have hσ_pow : σ_K' ^ d = 1 := cor6_gal_maxAbelianUnramifiedExt_pow_eq_one m F σ_K'
  have hτd_fix_E : ∀ z : E, (τ ^ d) (fE2 z) = fE2 z := by
    intro z
    let zK' : K' := ⟨fE2 z, hE_le z⟩
    have hiter : ∀ k : ℕ, ((τ ^ k) (fE2 z) : hilbertClassField F) =
        ((σ_K' ^ k) zK' : hilbertClassField F) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ih]
        exact ((IsScalarTower.toAlgHom ℚ K' (hilbertClassField F)).restrictNormalHom_commutes
          (τ.restrictScalars ℚ) (σ_K' ^ k • zK')).symm
    rw [hiter d, hσ_pow, AlgEquiv.one_apply]
  have hxFd_E : ideleClassArtinMap F E (xF ^ d) = 1 := by
    apply Group.Abelianization.of_injective
    apply ofMul_eq_zero.mp
    let ιH : hilbertClassField F →ₐ[F] SeparableClosure F :=
      IsScalarTower.toAlgHom F (hilbertClassField F) (SeparableClosure F)
    rw [of_ideleClassArtinMap F E (ιH.comp fE2) (xF ^ d)]
    have hcomp :=
      DFunLike.congr_fun
        (globalArtinMap_comp (K := F) (M := E) (L := hilbertClassField F) fE2 ιH)
        (Additive.ofMul (xF ^ d))
    rw [← hcomp, AddMonoidHom.comp_apply, MonoidHom.coe_toAdditive,
      Function.comp_apply, Function.comp_apply, ofMul_toMul,
      ← of_ideleClassArtinMap F (hilbertClassField F) ιH (xF ^ d),
      map_pow, ← hτ_eq, Group.Abelianization.map_of]
    have hresE : fE2.restrictNormalHom (τ ^ d) = 1 := by
      ext z
      apply fE2.injective
      exact (fE2.restrictNormalHom_commutes (τ ^ d) z).trans (hτd_fix_E z)
    rw [hresE, map_one]
    rfl
  rw [← ker_ideleClassArtinMap]
  exact hxFd_E

private theorem exists_rayClassQuotient_relNorm_eq_of_mem_range_norm_sub
    (F Qn E : Type) [Field F] [NumberField F]
    [Field Qn] [NumberField Qn]
    [Algebra F Qn] [IsGalois F Qn]
    [Field E] [NumberField E] [Algebra F E]
    (ιn : Qn →ₐ[F] SeparableClosure F)
    (ιE : E →ₐ[F] SeparableClosure F)
    (hιE : ιE.fieldRange = ιn.fieldRange ⊓ hilbertClassField F)
    (xF : IdeleClassGroup (𝓞 F) F) (d : ℕ)
    (hxFd_normE : xF ^ d ∈
      (ideleClassNormMap F E : IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range) :
    (oneEquivClassGroup (rayClassQuotient (Modulus.one F) xF)) ^ d ∈
      (ClassGroup.relNorm (𝓞 F) : ClassGroup (𝓞 Qn) →* ClassGroup (𝓞 F)).range := by
  let H : Subgroup (IdeleClassGroup (𝓞 F) F) :=
    (ideleClassNormMap F Qn : IdeleClassGroup (𝓞 Qn) Qn →* IdeleClassGroup (𝓞 F) F).range ⊔
      raySubgroup (Modulus.one F)
  have hH_open : IsOpen (H : Set (IdeleClassGroup (𝓞 F) F)) :=
    Subgroup.isOpen_mono le_sup_left (isOpen_range_ideleClassNormMap F Qn)
  have _ : (ideleClassNormMap F Qn).range.FiniteIndex := finiteIndex_range_ideleClassNormMap F Qn
  have hH_fin : H.FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  let NH : GlobalNormSubgroups F := ⟨⟨H, hH_open⟩, hH_fin⟩
  let LH : IntermediateField F (SeparableClosure F) := classField F (globalClassField NH).1
  have _ : IsAbelianGalois F LH :=
    (isAbelianGalois_classField_iff).mpr (globalClassField NH).2
  have hLH_norm : (ideleClassNormMap F LH :
      IdeleClassGroup (𝓞 LH) LH →* IdeleClassGroup (𝓞 F) F).range = H := by
    rw [← TauCeti.ClassFieldTheory.globalNormSubgroup_fixingOpenNormalSubgroup (K := F) (L := LH),
      TauCeti.ClassFieldTheory.fixingOpenNormalSubgroup_classField,
      TauCeti.ClassFieldTheory.globalClassField_normSubgroup]
  have hLH_le_Qn : LH ≤ ιn.fieldRange := by
    have hnorm_le : (ideleClassNormMap F Qn :
        IdeleClassGroup (𝓞 Qn) Qn →* IdeleClassGroup (𝓞 F) F).range ≤
        (ideleClassNormMap F LH :
          IdeleClassGroup (𝓞 LH) LH →* IdeleClassGroup (𝓞 F) F).range := by
      rw [hLH_norm]
      exact le_sup_left
    obtain ⟨f1⟩ := (range_ideleClassNormMap_le_iff_nonempty_algHom Qn LH).mp hnorm_le
    let emb : LH →ₐ[F] SeparableClosure F := ιn.comp f1
    have hrange : emb.fieldRange ≤ ιn.fieldRange := by
      rintro _ ⟨y, rfl⟩
      exact ⟨f1 y, rfl⟩
    let ιLH : LH →ₐ[F] SeparableClosure F :=
      IsScalarTower.toAlgHom F LH (SeparableClosure F)
    have heq_range : emb.fieldRange = LH := by
      have _ : Normal F LH := IsGalois.to_normal
      ext z
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨y, rfl⟩
        change emb y ∈ LH
        let σ := (emb.equivFieldRange.symm.trans ιLH.equivFieldRange).liftNormal
          (SeparableClosure F)
        have h1 : σ (emb y) = ιLH y :=
          AlgHom.liftNormal_equivFieldRange_apply emb ιLH y
        have h2 : emb y = σ.symm (ιLH y) := by
          rw [← h1, AlgEquiv.symm_apply_apply]
        have h3 := (σ.symm.restrictNormal_commutes LH y).symm
        change σ.symm (ιLH y) = ιLH (σ.symm.restrictNormal LH y) at h3
        rw [h2, h3]
        exact (σ.symm.restrictNormal LH y).2
      · let τ := (ιLH.equivFieldRange.symm.trans emb.equivFieldRange).liftNormal
          (SeparableClosure F)
        obtain ⟨y, hy⟩ := (τ.restrictNormal LH).surjective ⟨z, hz⟩
        refine ⟨y, ?_⟩
        have h1 : τ (ιLH y) = emb y :=
          AlgHom.liftNormal_equivFieldRange_apply ιLH emb y
        have h2 := (τ.restrictNormal_commutes LH y).symm
        change τ (ιLH y) = ιLH (τ.restrictNormal LH y) at h2
        rw [hy] at h2
        exact h1.symm.trans h2
    exact heq_range ▸ hrange
  have hLH_le_HF : LH ≤ hilbertClassField F := by
    have hadm : IsAdmissibleModulus F LH (Modulus.one F) := by
      rw [isAdmissibleModulus_iff, hLH_norm]
      exact le_sup_right
    have hr := (isAdmissibleModulus_iff_le_rayClassField (𝔪 := Modulus.one F)
      (IsScalarTower.toAlgHom F LH (SeparableClosure F))).mp hadm
    intro z hz
    exact hr ⟨⟨z, hz⟩, rfl⟩
  have hLH_le_E : LH ≤ ιE.fieldRange := by
    rw [hιE]
    exact le_inf hLH_le_Qn hLH_le_HF
  let fLH_E : LH →ₐ[F] E :=
    ιE.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion hLH_le_E)
  have hxFd_H : xF ^ d ∈ H := by
    have hnorm_le : (ideleClassNormMap F E :
        IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range ≤
        (ideleClassNormMap F LH :
          IdeleClassGroup (𝓞 LH) LH →* IdeleClassGroup (𝓞 F) F).range :=
      range_ideleClassNormMap_le_of_algHom fLH_E
    exact hLH_norm ▸ hnorm_le hxFd_normE
  obtain ⟨a, ha, u, hu, hxu⟩ := Subgroup.mem_sup.mp hxFd_H
  obtain ⟨yn, rfl⟩ := ha
  refine ⟨oneEquivClassGroup (rayClassQuotient (Modulus.one Qn) yn), ?_⟩
  rw [← oneEquivClassGroup_rayClassQuotient_ideleClassNormMap F Qn yn]
  have hu_one : rayClassQuotient (Modulus.one F) u = 1 := by
    rw [← MonoidHom.mem_ker, ker_rayClassQuotient]
    exact hu
  rw [← map_pow, ← map_pow, ← hxu, map_mul, map_mul, hu_one, map_one, mul_one]
  rfl

/-- **Section 5, Theorem 4**: For a number field $F$ with $\mathbb{Q}(\zeta_m) \subseteq F
\subseteq \mathbb{Q}(\zeta_n)$ ($m, n \ge 1$) and $d = [F : \mathbb{Q}(\zeta_m)]$, for every
ideal class $c \in \mathrm{Cl}(\mathcal{O}_F)$, $c^d$ lies in the image of the relative norm
$N_{\mathbb{Q}(\zeta_n)/F} : \mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_n)}) \to
\mathrm{Cl}(\mathcal{O}_F)$. -/
theorem thm4_pow_finrank_mem_range_relNorm (m n : ℕ) [NeZero m] [NeZero n]
    (F : Type) [Field F] [NumberField F]
    [Algebra (CyclotomicField m ℚ) F]
    [Algebra F (CyclotomicField n ℚ)]
    (c : ClassGroup (𝓞 F)) :
    c ^ Module.finrank (CyclotomicField m ℚ) F ∈
      (ClassGroup.relNorm (𝓞 F) :
        ClassGroup (𝓞 (CyclotomicField n ℚ)) →* ClassGroup (𝓞 F)).range := by
  have _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have _ : IsAbelianGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {n} ℚ (CyclotomicField n ℚ)
  have _ : IsGalois F (CyclotomicField n ℚ) :=
    IsGalois.tower_top_of_isGalois ℚ F (CyclotomicField n ℚ)
  obtain ⟨rc, rfl⟩ := oneEquivClassGroup.surjective c
  obtain ⟨xF, rfl⟩ := rayClassQuotient_surjective (Modulus.one F) rc
  let ιn : CyclotomicField n ℚ →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let E : IntermediateField F (SeparableClosure F) := ιn.fieldRange ⊓ hilbertClassField F
  have _ : FiniteDimensional F E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion inf_le_right).toLinearMap
      (IntermediateField.inclusion inf_le_right).injective
  have _ : NumberField E :=
    { to_charZero := inferInstance
      to_finiteDimensional := FiniteDimensional.trans ℚ F E }
  have _ : IsAbelianGalois F E :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion inf_le_right)
  let fE1 : E →ₐ[F] CyclotomicField n ℚ :=
    ιn.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion inf_le_left)
  let fE2 : E →ₐ[F] hilbertClassField F := IntermediateField.inclusion inf_le_right
  let ιE : E →ₐ[F] SeparableClosure F := IsScalarTower.toAlgHom F E (SeparableClosure F)
  have hιE : ιE.fieldRange = ιn.fieldRange ⊓ hilbertClassField F := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact exists_rayClassQuotient_relNorm_eq_of_mem_range_norm_sub F (CyclotomicField n ℚ) E
    ιn ιE hιE xF (Module.finrank (CyclotomicField m ℚ) F)
    (ideleClass_pow_mem_range_ideleClassNormMap_sub m n F E fE1 fE2 xF)

/-- **Section 5, Theorem 4 (exponent form)**: The quotient
$\mathrm{Cl}(\mathcal{O}_F) / \mathrm{Image}(N_{\mathbb{Q}(\zeta_n)/F})$ has exponent dividing
$[F : \mathbb{Q}(\zeta_m)]$. -/
theorem thm4_exponent_quotient_range_relNorm_dvd (m n : ℕ) [NeZero m] [NeZero n]
    (F : Type) [Field F] [NumberField F]
    [Algebra (CyclotomicField m ℚ) F]
    [Algebra F (CyclotomicField n ℚ)] :
    Monoid.exponent (ClassGroup (𝓞 F) ⧸
      (ClassGroup.relNorm (𝓞 F) :
        ClassGroup (𝓞 (CyclotomicField n ℚ)) →* ClassGroup (𝓞 F)).range) ∣
      Module.finrank (CyclotomicField m ℚ) F := by
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H c =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact thm4_pow_finrank_mem_range_relNorm m n F c

end NormExponent

/-! ### Part 4: Surjectivity on $q$-Primary Parts (Section 2, Proposition 3) -/

section QPrimarySurjectivity

private theorem exists_qPrimary_preimage_of_pow_mem_range
    {G H : Type*} [CommGroup G] [Finite G] [CommGroup H]
    (f : G →* H) {q d : ℕ} (hq : q.Prime) (hq_ndvd : ¬ q ∣ d)
    (hpow : ∀ c : H, c ^ d ∈ f.range)
    (c : H) (hc : c ∈ CommGroup.primaryComponent H q) :
    ∃ y ∈ CommGroup.primaryComponent G q, f y = c := by
  obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp hc
  have hcop1 : Nat.Coprime (q ^ k) d := (hq.coprime_iff_not_dvd.mpr hq_ndvd).pow_left k
  have hbez1 : (1 : ℤ) = (q ^ k : ℕ) * Nat.gcdA (q ^ k) d + (d : ℕ) * Nat.gcdB (q ^ k) d := by
    have h := Nat.gcd_eq_gcd_ab (q ^ k) d
    rwa [hcop1.gcd_eq_one, Nat.cast_one] at h
  obtain ⟨x, hx⟩ := hpow c
  let b : ℤ := Nat.gcdB (q ^ k) d
  have hfb : f (x ^ b) = c := by
    rw [map_zpow, hx, ← zpow_natCast, ← zpow_mul, zpow_mul, zpow_natCast]
    have hc1 : c ^ (1 : ℤ) =
        c ^ ((q ^ k : ℕ) * Nat.gcdA (q ^ k) d + (d : ℕ) * b) :=
      congrArg (c ^ ·) hbez1
    rw [zpow_one, zpow_add, zpow_mul, zpow_natCast, hk, one_zpow, one_mul, zpow_mul,
      zpow_natCast] at hc1
    exact hc1.symm
  let N : ℕ := Nat.card G
  have hN_pos : 0 < N := Nat.card_pos
  let r : ℕ := N.factorization q
  let m' : ℕ := ordCompl[q] N
  have hN_eq : q ^ r * m' = N := Nat.ordProj_mul_ordCompl_eq_self N q
  have hq_ndvd_m' : ¬ q ∣ m' := Nat.not_dvd_ordCompl hq hN_pos.ne'
  have hcop2 : Nat.Coprime (q ^ k) m' := (hq.coprime_iff_not_dvd.mpr hq_ndvd_m').pow_left k
  have hbez2 : (1 : ℤ) = (q ^ k : ℕ) * Nat.gcdA (q ^ k) m' + (m' : ℕ) * Nat.gcdB (q ^ k) m' := by
    have h := Nat.gcd_eq_gcd_ab (q ^ k) m'
    rwa [hcop2.gcd_eq_one, Nat.cast_one] at h
  let v : ℤ := Nat.gcdB (q ^ k) m'
  refine ⟨(x ^ b) ^ (v * (m' : ℤ)), ?_, ?_⟩
  · rw [CommGroup.mem_primaryComponent]
    refine ⟨r, ?_⟩
    rw [← zpow_natCast, ← zpow_mul]
    have hexp : v * (m' : ℤ) * (q ^ r : ℕ) = v * (N : ℤ) := by
      calc v * (m' : ℤ) * (q ^ r : ℕ)
          = v * ((q ^ r : ℕ) * (m' : ℕ)) := by ring
        _ = v * (N : ℤ) := by exact_mod_cast congrArg (v * ·) (congrArg Nat.cast hN_eq)
    rw [hexp, zpow_mul, zpow_natCast]
    dsimp only [N]
    let _ : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, pow_card_eq_one]
  · rw [map_zpow, hfb, mul_comm v (m' : ℤ), zpow_mul]
    have hc2 : c ^ (1 : ℤ) =
        c ^ ((q ^ k : ℕ) * Nat.gcdA (q ^ k) m' + (m' : ℕ) * v) :=
      congrArg (c ^ ·) hbez2
    rw [zpow_one, zpow_add, zpow_mul, zpow_natCast, hk, one_zpow, one_mul, zpow_mul] at hc2
    exact hc2.symm

/-- **Section 2, Proposition 3**: Let $F$ be a number field with $\mathbb{Q}(\zeta_m) \subseteq F
\subseteq \mathbb{Q}(\zeta_n)$ for some $m, n \ge 1$, and let $q$ be a prime not dividing
$[F : \mathbb{Q}(\zeta_m)]$. Then the relative norm map
$N_{\mathbb{Q}(\zeta_n)/F} : \mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_n)}) \to
\mathrm{Cl}(\mathcal{O}_F)$ maps the $q$-primary part of
$\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_n)})$ surjectively onto the $q$-primary part of
$\mathrm{Cl}(\mathcal{O}_F)$. -/
theorem prop3_surjective_relNorm_qPrimary (m n q : ℕ) [NeZero m] [NeZero n]
    (hq : q.Prime) (F : Type) [Field F] [NumberField F]
    [Algebra (CyclotomicField m ℚ) F]
    [Algebra F (CyclotomicField n ℚ)]
    (hq_ndvd : ¬ q ∣ Module.finrank (CyclotomicField m ℚ) F)
    (c : ClassGroup (𝓞 F)) (hc : c ∈ CommGroup.primaryComponent (ClassGroup (𝓞 F)) q) :
    ∃ y ∈ CommGroup.primaryComponent (ClassGroup (𝓞 (CyclotomicField n ℚ))) q,
      (ClassGroup.relNorm (𝓞 F) :
        ClassGroup (𝓞 (CyclotomicField n ℚ)) →* ClassGroup (𝓞 F)) y = c :=
  exists_qPrimary_preimage_of_pow_mem_range
    (ClassGroup.relNorm (𝓞 F)) hq hq_ndvd
    (thm4_pow_finrank_mem_range_relNorm m n F) c hc

/-- **Section 2, Proposition 3 (subgroup homomorphism form)**: The restriction of
$N_{\mathbb{Q}(\zeta_n)/F}$ to the $q$-primary components of the ideal class groups is
surjective whenever $q \nmid [F : \mathbb{Q}(\zeta_m)]$. -/
theorem prop3_surjective_relNorm_qPrimary_hom (m n q : ℕ) [NeZero m] [NeZero n]
    (hq : q.Prime) (F : Type) [Field F] [NumberField F]
    [Algebra (CyclotomicField m ℚ) F]
    [Algebra F (CyclotomicField n ℚ)]
    (hq_ndvd : ¬ q ∣ Module.finrank (CyclotomicField m ℚ) F) :
    Function.Surjective
      ((ClassGroup.relNorm (𝓞 F) :
        ClassGroup (𝓞 (CyclotomicField n ℚ)) →* ClassGroup (𝓞 F)).restrict
        (fun _ hy ↦ by
          obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp hy
          exact CommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_pow, hk, map_one]⟩) :
        CommGroup.primaryComponent (ClassGroup (𝓞 (CyclotomicField n ℚ))) q →*
          CommGroup.primaryComponent (ClassGroup (𝓞 F)) q) := by
  rintro ⟨c, hc⟩
  obtain ⟨y, hy, rfl⟩ := prop3_surjective_relNorm_qPrimary m n q hq F hq_ndvd c hc
  exact ⟨⟨y, hy⟩, rfl⟩

end QPrimarySurjectivity

end Papers.arxiv_2011_07409
