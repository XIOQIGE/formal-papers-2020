module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Algebra.Lie.Solvable
public import Papers.arxiv_2012_11054.CenterDimOneModels

/-!
# Base Lie Algebra Invariants for Table 1 Families

Formalizes the central-extension reduction lemma, derived-series / bracket invariants
(`IsHalfDerivedAction`, `IsTwoDerivedAction`), and the computed derived ideals, centers, and
bracket invariants for all eight $4$-dimensional base Lie algebras (`re2Lie` through
`abelian4Lie`), supporting Theorem 3.2 of `arXiv:2012.11054`
(Section 3).

## Main declarations

* `Papers.arxiv_2012_11054.exists_isIsometricLieEquiv_norm_end_of_centralExt_iso`: reduction of
  isometric Lie isomorphism on central extensions to base equivalence preserving `‖S ·‖`.
* `Papers.arxiv_2012_11054.LieEquiv.finrank_derivedSeries_eq`,
  `Papers.arxiv_2012_11054.finrank_derivedSeries_derivedSeries_one_eq`,
  `Papers.arxiv_2012_11054.IsHalfDerivedAction`,
  `Papers.arxiv_2012_11054.IsTwoDerivedAction`: invariant dimensions and bracket invariants
  distinguishing all eight base Lie algebras.
* `re2Lie_finrank_derivedSeries_one` .. `abelian4Lie_finrank_derivedSeries_one`: invariant
  computations across all eight Table 1 families.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 3, Theorem 3.2 and Table 1.

## Formalization Notes

None in this module (Example 1 coefficient erratum is in `CenterDimOneModels.lean`).
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054
/-! ### 1. Central-Extension Reduction and General Lie-Algebra Invariants -/

section GeneralInvariants

/-- Any isometric Lie isomorphism between central extensions `H₁ ⊕_{μ₁} ℝξ` and `H₂ ⊕_{μ₂} ℝξ`
associated to invertible skew-symmetric endomorphisms `S₁, S₂` yields an isometric Lie equivalence
`e : H₁ ≃ₗᵢ[ℝ] H₂` preserving the pointwise norm `‖S₂ (e x)‖ = ‖S₁ x‖`. -/
theorem exists_isIsometricLieEquiv_norm_end_of_centralExt_iso {H₁ H₂ : Type*}
    [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁] [FiniteDimensional ℝ H₁]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂] [FiniteDimensional ℝ H₂]
    {S₁ : H₁ →ₗ[ℝ] H₁} (hS₁ : IsSkewSymmetric S₁) (hbij₁ : Function.Bijective S₁)
    (hμ₁ : IsClosedForm (centralExtTwoForm S₁ hS₁ hbij₁))
    {S₂ : H₂ →ₗ[ℝ] H₂} (hS₂ : IsSkewSymmetric S₂) (hbij₂ : Function.Bijective S₂)
    (hμ₂ : IsClosedForm (centralExtTwoForm S₂ hS₂ hbij₂)) {r : ℝ} (hr : 0 < r)
    (h : IsIsometricLieIsomorphic
      (CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ r hr)
      (CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ r hr)) :
    ∃ e : H₁ ≃ₗᵢ[ℝ] H₂, IsIsometricLieEquiv e ∧ ∀ x : H₁, ‖S₂ (e x)‖ = ‖S₁ x‖ := by
  rcases (centralExt_isIsometricLieIsomorphic_iff_areEquivalentEnds hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂
    hr).mp h with ⟨e, he, hconj⟩ | ⟨e, he, hconj⟩
  · exact ⟨e, he, fun x ↦ by rw [← hconj x, e.norm_map]⟩
  · refine ⟨e, he, fun x ↦ ?_⟩
    have hc := congrArg norm (hconj x)
    simpa [LinearMap.neg_apply, norm_neg, e.norm_map] using hc.symm

/-- A Lie equivalence `e : H₁ ≃ₗ⁅ℝ⁆ H₂` preserves membership in `derivedSeries ℝ · k`. -/
theorem LieEquiv.mem_derivedSeries_iff {H₁ H₂ : Type*} [LieRing H₁] [LieAlgebra ℝ H₁]
    [LieRing H₂] [LieAlgebra ℝ H₂] (e : H₁ ≃ₗ⁅ℝ⁆ H₂) (k : ℕ) (x : H₁) :
    e x ∈ LieAlgebra.derivedSeries ℝ H₂ k ↔ x ∈ LieAlgebra.derivedSeries ℝ H₁ k := by
  have hmap := LieIdeal.derivedSeries_map_eq (R := ℝ) (f := (e : H₁ →ₗ⁅ℝ⁆ H₂)) k e.surjective
  have hsub : (LieAlgebra.derivedSeries ℝ H₁ k).toSubmodule.map (e : H₁ →ₗ⁅ℝ⁆ H₂).toLinearMap =
      (LieAlgebra.derivedSeries ℝ H₂ k).toSubmodule := by
    rw [← LieIdeal.coe_map_of_surjective e.surjective, hmap]
  rw [← LieSubmodule.mem_toSubmodule, ← LieSubmodule.mem_toSubmodule, ← hsub, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (e.injective hyx) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- A Lie equivalence `e : H₁ ≃ₗ⁅ℝ⁆ H₂` preserves `finrank ℝ (derivedSeries ℝ · k)`. -/
theorem LieEquiv.finrank_derivedSeries_eq {H₁ H₂ : Type*} [LieRing H₁] [LieAlgebra ℝ H₁]
    [LieRing H₂] [LieAlgebra ℝ H₂] (e : H₁ ≃ₗ⁅ℝ⁆ H₂) (k : ℕ) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H₁ k) =
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H₂ k) := by
  have hmap := LieIdeal.derivedSeries_map_eq (R := ℝ) (f := (e : H₁ →ₗ⁅ℝ⁆ H₂)) k e.surjective
  have hsub : (LieAlgebra.derivedSeries ℝ H₁ k).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (LieAlgebra.derivedSeries ℝ H₂ k).toSubmodule := by
    have h1 := congrArg LieSubmodule.toSubmodule hmap
    rw [LieIdeal.coe_map_of_surjective e.surjective] at h1
    exact h1
  exact (LinearEquiv.ofSubmodules e.toLinearEquiv (LieAlgebra.derivedSeries ℝ H₁ k).toSubmodule
    (LieAlgebra.derivedSeries ℝ H₂ k).toSubmodule hsub).finrank_eq

/-- An isometric Lie equivalence preserves `finrank ℝ (derivedSeries ℝ · k)`. -/
theorem IsIsometricLieEquiv.finrank_derivedSeries_eq {H₁ H₂ : Type*}
    [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂]
    {e : H₁ ≃ₗᵢ[ℝ] H₂} (he : IsIsometricLieEquiv e) (k : ℕ) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H₁ k) =
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H₂ k) :=
  LieEquiv.finrank_derivedSeries_eq he.toLieEquiv k

/-- The derived algebra of `derivedSeries ℝ H 1` has the same dimension as
`derivedSeries ℝ H 2`. -/
theorem finrank_derivedSeries_derivedSeries_one_eq (H : Type*) [LieRing H] [LieAlgebra ℝ H] :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (LieAlgebra.derivedSeries ℝ H 1) 1) =
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 2) := by
  let D := LieAlgebra.derivedSeries ℝ H 1
  have hsub : (LieAlgebra.derivedSeries ℝ D 1).toSubmodule.map D.toSubmodule.subtype =
      (LieAlgebra.derivedSeries ℝ H 2).toSubmodule := by
    have hd : (LieAlgebra.derivedSeries ℝ D 1).toSubmodule =
        Submodule.span ℝ {x : D | ∃ a b : D, ⁅a, b⁆ = x} := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
    rw [hd, Submodule.map_span]
    have himg : D.toSubmodule.subtype '' {x : D | ∃ a b : D, ⁅a, b⁆ = x} =
        {x : H | ∃ a ∈ D, ∃ b ∈ D, ⁅a, b⁆ = x} := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
      exact ⟨by rintro ⟨w, ⟨a, b, rfl⟩, rfl⟩; exact ⟨a.1, a.2, b.1, b.2, rfl⟩,
        by rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨⁅(⟨a, ha⟩ : D), (⟨b, hb⟩ : D)⁆, ⟨_, _, rfl⟩, rfl⟩⟩
    rw [himg]
    exact (LieSubmodule.lieIdeal_oper_eq_linear_span' D D).symm
  have heq := (Submodule.equivMapOfInjective D.toSubmodule.subtype
    (Submodule.injective_subtype D.toSubmodule)
    (LieAlgebra.derivedSeries ℝ D 1).toSubmodule).finrank_eq
  exact heq.trans (congrArg (fun S : Submodule ℝ H ↦ Module.finrank ℝ S) hsub)

/-- An isometric Lie equivalence preserves `finrank ℝ (derivedSeries ℝ (derivedSeries ℝ · 1) 1)`. -/
theorem IsIsometricLieEquiv.finrank_derivedSeries_derivedSeries_one_eq {H₁ H₂ : Type*}
    [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂]
    {e : H₁ ≃ₗᵢ[ℝ] H₂} (he : IsIsometricLieEquiv e) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (LieAlgebra.derivedSeries ℝ H₁ 1) 1) =
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (LieAlgebra.derivedSeries ℝ H₂ 1) 1) := by
  rw [Papers.arxiv_2012_11054.finrank_derivedSeries_derivedSeries_one_eq H₁,
    Papers.arxiv_2012_11054.finrank_derivedSeries_derivedSeries_one_eq H₂,
    he.finrank_derivedSeries_eq 2]

/-- Bracket invariant: every `x` satisfying `[x, z] = z` on a nonzero `z ∈ D²` acts on `D` as
`(1/2) • id` modulo `D²`, where `D = derivedSeries ℝ H 1` and `D² = derivedSeries ℝ H 2`. -/
def IsHalfDerivedAction (H : Type*) [LieRing H] [LieAlgebra ℝ H] : Prop :=
  ∀ x : H, ∀ z ∈ LieAlgebra.derivedSeries ℝ H 2, z ≠ 0 → ⁅x, z⁆ = z →
    ∀ u ∈ LieAlgebra.derivedSeries ℝ H 1,
      ⁅x, u⁆ - (1 / 2 : ℝ) • u ∈ LieAlgebra.derivedSeries ℝ H 2

theorem isHalfDerivedAction_def (H : Type*) [LieRing H] [LieAlgebra ℝ H] :
    IsHalfDerivedAction H ↔
      ∀ x : H, ∀ z ∈ LieAlgebra.derivedSeries ℝ H 2, z ≠ 0 → ⁅x, z⁆ = z →
        ∀ u ∈ LieAlgebra.derivedSeries ℝ H 1,
          ⁅x, u⁆ - (1 / 2 : ℝ) • u ∈ LieAlgebra.derivedSeries ℝ H 2 :=
  Iff.rfl

/-- Bracket invariant: there exist `x`, nonzero `z ∈ D²` with `[x, z] = z`, and `u ∈ D \ D²`
such that `[x, u] - 2 • u ∈ D²`, where `D = derivedSeries ℝ H 1` and
`D² = derivedSeries ℝ H 2`. -/
def IsTwoDerivedAction (H : Type*) [LieRing H] [LieAlgebra ℝ H] : Prop :=
  ∃ x : H, ∃ z ∈ LieAlgebra.derivedSeries ℝ H 2, z ≠ 0 ∧ ⁅x, z⁆ = z ∧
    ∃ u ∈ LieAlgebra.derivedSeries ℝ H 1, u ∉ LieAlgebra.derivedSeries ℝ H 2 ∧
      ⁅x, u⁆ - (2 : ℝ) • u ∈ LieAlgebra.derivedSeries ℝ H 2

theorem isTwoDerivedAction_def (H : Type*) [LieRing H] [LieAlgebra ℝ H] :
    IsTwoDerivedAction H ↔
      ∃ x : H, ∃ z ∈ LieAlgebra.derivedSeries ℝ H 2, z ≠ 0 ∧ ⁅x, z⁆ = z ∧
        ∃ u ∈ LieAlgebra.derivedSeries ℝ H 1, u ∉ LieAlgebra.derivedSeries ℝ H 2 ∧
          ⁅x, u⁆ - (2 : ℝ) • u ∈ LieAlgebra.derivedSeries ℝ H 2 :=
  Iff.rfl

private lemma isHalfDerivedAction_of_lieEquiv {A B : Type*} [LieRing A] [LieAlgebra ℝ A]
    [LieRing B] [LieAlgebra ℝ B] (f : A ≃ₗ⁅ℝ⁆ B) (hA : IsHalfDerivedAction A) :
    IsHalfDerivedAction B := by
  intro x z hz hzne hxz u hu
  obtain ⟨x₀, rfl⟩ := show ∃ a, f a = x from ⟨f.symm x, f.apply_symm_apply x⟩
  obtain ⟨z₀, rfl⟩ := show ∃ a, f a = z from ⟨f.symm z, f.apply_symm_apply z⟩
  obtain ⟨u₀, rfl⟩ := show ∃ a, f a = u from ⟨f.symm u, f.apply_symm_apply u⟩
  rw [LieEquiv.mem_derivedSeries_iff f] at hz hu
  have hz0 : z₀ ≠ 0 := fun h0 ↦ hzne (by rw [h0, map_zero])
  have hxz0 : ⁅x₀, z₀⁆ = z₀ := f.injective ((LieEquiv.map_lie f x₀ z₀).trans hxz)
  have hres := hA x₀ z₀ hz hz0 hxz0 u₀ hu
  have heq : ⁅f x₀, f u₀⁆ - (1 / 2 : ℝ) • f u₀ = f (⁅x₀, u₀⁆ - (1 / 2 : ℝ) • u₀) := by
    simp only [map_sub, map_smul, LieEquiv.map_lie]
  rw [heq, LieEquiv.mem_derivedSeries_iff f]
  exact hres

/-- `IsHalfDerivedAction` is preserved by Lie algebra equivalences. -/
theorem LieEquiv.isHalfDerivedAction_iff {H₁ H₂ : Type*} [LieRing H₁] [LieAlgebra ℝ H₁]
    [LieRing H₂] [LieAlgebra ℝ H₂] (e : H₁ ≃ₗ⁅ℝ⁆ H₂) :
    IsHalfDerivedAction H₁ ↔ IsHalfDerivedAction H₂ :=
  ⟨isHalfDerivedAction_of_lieEquiv e, isHalfDerivedAction_of_lieEquiv e.symm⟩

private lemma isTwoDerivedAction_of_lieEquiv {A B : Type*} [LieRing A] [LieAlgebra ℝ A]
    [LieRing B] [LieAlgebra ℝ B] (f : A ≃ₗ⁅ℝ⁆ B) :
    IsTwoDerivedAction A → IsTwoDerivedAction B := by
  rintro ⟨x, z, hz, hzne, hxz, u, hu, hunot, hxu⟩
  refine ⟨f x, f z, (LieEquiv.mem_derivedSeries_iff f 2 z).mpr hz, fun h0 ↦ hzne (f.injective (by
    simpa using h0)), ?_, f u, (LieEquiv.mem_derivedSeries_iff f 1 u).mpr hu,
    fun hu2 ↦ hunot ((LieEquiv.mem_derivedSeries_iff f 2 u).mp hu2), ?_⟩
  · rw [← LieEquiv.map_lie, hxz]
  · have heq : ⁅f x, f u⁆ - (2 : ℝ) • f u = f (⁅x, u⁆ - (2 : ℝ) • u) := by
      simp only [map_sub, map_smul, LieEquiv.map_lie]
    rw [heq, LieEquiv.mem_derivedSeries_iff f]; exact hxu

/-- `IsTwoDerivedAction` is preserved by Lie algebra equivalences. -/
theorem LieEquiv.isTwoDerivedAction_iff {H₁ H₂ : Type*} [LieRing H₁] [LieAlgebra ℝ H₁]
    [LieRing H₂] [LieAlgebra ℝ H₂] (e : H₁ ≃ₗ⁅ℝ⁆ H₂) :
    IsTwoDerivedAction H₁ ↔ IsTwoDerivedAction H₂ :=
  ⟨isTwoDerivedAction_of_lieEquiv e, isTwoDerivedAction_of_lieEquiv e.symm⟩

theorem IsIsometricLieEquiv.isHalfDerivedAction_iff {H₁ H₂ : Type*}
    [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂]
    {e : H₁ ≃ₗᵢ[ℝ] H₂} (he : IsIsometricLieEquiv e) :
    IsHalfDerivedAction H₁ ↔ IsHalfDerivedAction H₂ :=
  LieEquiv.isHalfDerivedAction_iff he.toLieEquiv

theorem IsIsometricLieEquiv.isTwoDerivedAction_iff {H₁ H₂ : Type*}
    [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂]
    {e : H₁ ≃ₗᵢ[ℝ] H₂} (he : IsIsometricLieEquiv e) :
    IsTwoDerivedAction H₁ ↔ IsTwoDerivedAction H₂ :=
  LieEquiv.isTwoDerivedAction_iff he.toLieEquiv

end GeneralInvariants

/-! ### 2. Shared Coordinate-Basis Helpers for `MetricFinLie 4` Models -/

section CoordHelpers

private lemma finrank_span_pair_basis {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ V) {i j : Fin n} (hij : i ≠ j) :
    Module.finrank ℝ (Submodule.span ℝ {b i, b j}) = 2 := by
  let f : Fin 2 → Fin n := ![i, j]
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [f, hij, hij.symm] at hab ⊢
  have hrg : Set.range (b ∘ f) = {b i, b j} := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; fin_cases y <;> simp [f]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrg, finrank_span_eq_card (b.linearIndependent.comp f hf), Fintype.card_fin]

private lemma finrank_span_triple_basis {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ V) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Module.finrank ℝ (Submodule.span ℝ {b i, b j, b k}) = 3 := by
  let f : Fin 3 → Fin n := ![i, j, k]
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [f, hij, hij.symm, hik, hik.symm, hjk, hjk.symm] at hab ⊢
  have hrg : Set.range (b ∘ f) = {b i, b j, b k} := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; fin_cases y <;> simp [f]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← hrg, finrank_span_eq_card (b.linearIndependent.comp f hf), Fintype.card_fin]

private lemma span_singleton_basis_iff {d : FinLieData 4} {G : Matrix (Fin 4) (Fin 4) ℝ}
    {hG : G.PosDef} (i m₁ m₂ m₃ : Fin 4) (x : MetricFinLie d G hG) (h1 : i ≠ m₁ := by decide)
    (h2 : i ≠ m₂ := by decide) (h3 : i ≠ m₃ := by decide)
    (hc : ∀ r : Fin 4, r = i ∨ r = m₁ ∨ r = m₂ ∨ r = m₃ := by intro r; fin_cases r <;> decide) :
    x ∈ ℝ ∙ MetricFinLie.basis i ↔
      x.toLie.toFun m₁ = 0 ∧ x.toLie.toFun m₂ = 0 ∧ x.toLie.toFun m₃ = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨by rintro ⟨c, rfl⟩; simp [h1.symm, h2.symm, h3.symm], fun ⟨hm1, hm2, hm3⟩ ↦
    ⟨x.toLie.toFun i, MetricFinLie.ext_coords fun r ↦ ?_⟩⟩
  rcases hc r with rfl | rfl | rfl | rfl
  · simp
  · simp [h1.symm, hm1]
  · simp [h2.symm, hm2]
  · simp [h3.symm, hm3]

private lemma span_pair_basis_iff {d : FinLieData 4} {G : Matrix (Fin 4) (Fin 4) ℝ}
    {hG : G.PosDef} (i j m₁ m₂ : Fin 4) (x : MetricFinLie d G hG)
    (hij : i ≠ j := by decide) (hi1 : i ≠ m₁ := by decide) (hi2 : i ≠ m₂ := by decide)
    (hj1 : j ≠ m₁ := by decide) (hj2 : j ≠ m₂ := by decide)
    (hc : ∀ r : Fin 4, r = i ∨ r = j ∨ r = m₁ ∨ r = m₂ := by intro r; fin_cases r <;> decide) :
    x ∈ Submodule.span ℝ {MetricFinLie.basis i, MetricFinLie.basis j} ↔
      x.toLie.toFun m₁ = 0 ∧ x.toLie.toFun m₂ = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hm1, hm2⟩ ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem z hz => rcases hz with rfl | rfl <;> simp [hi1.symm, hi2.symm, hj1.symm, hj2.symm]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul _ _ _ h₁ => simp [h₁]
  · have hx : x = x.toLie.toFun i • MetricFinLie.basis i +
        x.toLie.toFun j • MetricFinLie.basis j := by
      apply MetricFinLie.ext_coords; intro r
      rcases hc r with rfl | rfl | rfl | rfl
      · simp [hij]
      · simp [hij.symm]
      · simp [hi1.symm, hj1.symm, hm1]
      · simp [hi2.symm, hj2.symm, hm2]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private lemma span_triple_basis_iff {d : FinLieData 4} {G : Matrix (Fin 4) (Fin 4) ℝ}
    {hG : G.PosDef} (i j k m : Fin 4) (x : MetricFinLie d G hG)
    (hij : i ≠ j := by decide) (hik : i ≠ k := by decide) (hjk : j ≠ k := by decide)
    (hi : i ≠ m := by decide) (hj : j ≠ m := by decide) (hk : k ≠ m := by decide)
    (hc : ∀ r : Fin 4, r = i ∨ r = j ∨ r = k ∨ r = m := by intro r; fin_cases r <;> decide) :
    x ∈ Submodule.span ℝ {MetricFinLie.basis i, MetricFinLie.basis j, MetricFinLie.basis k} ↔
      x.toLie.toFun m = 0 := by
  refine ⟨fun hx ↦ ?_, fun hm ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem z hz => rcases hz with rfl | rfl | rfl <;> simp [hi.symm, hj.symm, hk.symm]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul _ _ _ h₁ => simp [h₁]
  · have hx : x = x.toLie.toFun i • MetricFinLie.basis i +
        x.toLie.toFun j • MetricFinLie.basis j + x.toLie.toFun k • MetricFinLie.basis k := by
      apply MetricFinLie.ext_coords; intro r
      rcases hc r with rfl | rfl | rfl | rfl
      · simp [hij, hik]
      · simp [hij.symm, hjk]
      · simp [hik.symm, hjk.symm]
      · simp [hi.symm, hj.symm, hk.symm, hm]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

private lemma mem_derived_one_of_bracket {H : Type*} [LieRing H] [LieAlgebra ℝ H] (x y : H) :
    ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ H 1 :=
  LieSubmodule.lie_mem_lie (by trivial) (by trivial)

private lemma mem_derived_two_of_bracket {H : Type*} [LieRing H] [LieAlgebra ℝ H] {x y : H}
    (hx : x ∈ LieAlgebra.derivedSeries ℝ H 1) (hy : y ∈ LieAlgebra.derivedSeries ℝ H 1) :
    ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ H 2 :=
  LieSubmodule.lie_mem_lie hx hy

private lemma basis_mem_derived_one {d : FinLieData 4} {G : Matrix (Fin 4) (Fin 4) ℝ}
    {hG : G.PosDef} {i j m : Fin 4}
    (hbr : ⁅(MetricFinLie.basis (d := d) (G := G) (hG := hG) i),
      MetricFinLie.basis (d := d) (G := G) (hG := hG) j⁆ =
      MetricFinLie.basis (d := d) (G := G) (hG := hG) m) :
    (MetricFinLie.basis (d := d) (G := G) (hG := hG) m) ∈
      LieAlgebra.derivedSeries ℝ (MetricFinLie d G hG) 1 :=
  hbr ▸ mem_derived_one_of_bracket _ _

private lemma basis_mem_derived_one_of_smul {d : FinLieData 4} {G : Matrix (Fin 4) (Fin 4) ℝ}
    {hG : G.PosDef} {i j m : Fin 4} {c : ℝ} (hc : c ≠ 0)
    (hbr : ⁅(MetricFinLie.basis (d := d) (G := G) (hG := hG) i),
      MetricFinLie.basis (d := d) (G := G) (hG := hG) j⁆ =
      c • MetricFinLie.basis (d := d) (G := G) (hG := hG) m) :
    (MetricFinLie.basis (d := d) (G := G) (hG := hG) m) ∈
      LieAlgebra.derivedSeries ℝ (MetricFinLie d G hG) 1 := by
  have h := congrArg (c⁻¹ • ·) hbr
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  exact h ▸ (LieAlgebra.derivedSeries ℝ _ 1).smul_mem c⁻¹ (mem_derived_one_of_bracket _ _)

private lemma basis_mem_derived_two {d : FinLieData 4} {G : Matrix (Fin 4) (Fin 4) ℝ}
    {hG : G.PosDef} {i j m : Fin 4}
    (hi : (MetricFinLie.basis (d := d) (G := G) (hG := hG) i) ∈
      LieAlgebra.derivedSeries ℝ (MetricFinLie d G hG) 1)
    (hj : (MetricFinLie.basis (d := d) (G := G) (hG := hG) j) ∈
      LieAlgebra.derivedSeries ℝ (MetricFinLie d G hG) 1)
    (hbr : ⁅(MetricFinLie.basis (d := d) (G := G) (hG := hG) i),
      MetricFinLie.basis (d := d) (G := G) (hG := hG) j⁆ =
      MetricFinLie.basis (d := d) (G := G) (hG := hG) m) :
    (MetricFinLie.basis (d := d) (G := G) (hG := hG) m) ∈
      LieAlgebra.derivedSeries ℝ (MetricFinLie d G hG) 2 :=
  hbr ▸ mem_derived_two_of_bracket hi hj

private lemma derivedSeries_one_le_span {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    (W : Submodule ℝ H) (h : ∀ x y : H, ⁅x, y⁆ ∈ W) :
    (LieAlgebra.derivedSeries ℝ H 1).toSubmodule ≤ W := by
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
    Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩; exact h x y

private lemma derivedSeries_two_le_span {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    (W : Submodule ℝ H)
    (h : ∀ x ∈ LieAlgebra.derivedSeries ℝ H 1, ∀ y ∈ LieAlgebra.derivedSeries ℝ H 1,
      ⁅x, y⁆ ∈ W) :
    (LieAlgebra.derivedSeries ℝ H 2).toSubmodule ≤ W := by
  change (LieSubmodule.toSubmodule ⁅LieAlgebra.derivedSeries ℝ H 1,
    LieAlgebra.derivedSeries ℝ H 1⁆) ≤ W
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy

private lemma finrank_ideal_bot {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    {I : LieIdeal ℝ H} (hI : I = ⊥) : Module.finrank ℝ I = 0 := by
  rw [hI]; change Module.finrank ℝ (⊥ : LieIdeal ℝ H).toSubmodule = 0
  rw [LieSubmodule.bot_toSubmodule, finrank_bot]

lemma eq_zero_of_sq_add_sq_eq_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 :=
  ⟨sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg x, sq_nonneg y]),
   sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg x, sq_nonneg y])⟩

lemma metricFinLie_inner_diag4 {d : FinLieData 4} {t₁ t₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    (u v : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG) :
    ⟪u, v⟫ = t₁ * (u.toLie.toFun 0 * v.toLie.toFun 0 + u.toLie.toFun 1 * v.toLie.toFun 1) +
      t₂ * (u.toLie.toFun 2 * v.toLie.toFun 2 + u.toLie.toFun 3 * v.toLie.toFun 3) := by
  rw [MetricFinLie.inner_eq]
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_four, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte]
  ring

lemma metricFinLie_norm_sq_diag4 {d : FinLieData 4} {t₁ t₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    (u : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG) :
    ‖u‖ ^ 2 = t₁ * (u.toLie.toFun 0 ^ 2 + u.toLie.toFun 1 ^ 2) +
      t₂ * (u.toLie.toFun 2 ^ 2 + u.toLie.toFun 3 ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, metricFinLie_inner_diag4]; ring

lemma adaptedEnd_norm_sq_diag4 {d : FinLieData 4} {t₁ t₂ a₁ a₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    (u : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG) :
    ‖MetricFinLie.adaptedEnd a₁ a₂ u‖ ^ 2 =
      t₁ * a₁ ^ 2 * (u.toLie.toFun 0 ^ 2 + u.toLie.toFun 1 ^ 2) +
        t₂ * a₂ ^ 2 * (u.toLie.toFun 2 ^ 2 + u.toLie.toFun 3 ^ 2) := by
  rw [metricFinLie_norm_sq_diag4]; simp [MetricFinLie.adaptedEnd_toFun]; ring

end CoordHelpers

/-! ### 3. Base Lie Algebra Invariants for the Eight Table 1 Families -/

section BaseInvariants

/-! #### Row 1: `re2Lie` -/

theorem re2Lie_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    (LieAlgebra.derivedSeries ℝ (re2Lie t ht) 1).toSubmodule =
      Submodule.span ℝ {re2Basis t ht 2, re2Basis t ht 3} := by
  rw [re2Basis_def]
  refine le_antisymm (derivedSeries_one_le_span _ fun x y ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [span_pair_basis_iff 2 3 0 1]; simp [MetricFinLie.bracket_toFun, re2Data_br]
  · rintro z (rfl | rfl) <;> change _ ∈ LieAlgebra.derivedSeries ℝ (re2Lie t ht) 1
    · exact basis_mem_derived_one (i := 0) (j := 3)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [re2Data_br])
    · exact basis_mem_derived_one_of_smul (c := -1) (by norm_num) (i := 0) (j := 2)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [re2Data_br])

theorem re2Lie_mem_derivedSeries_one_iff {t : ℝ} (ht : 0 < t) (x : re2Lie t ht) :
    x ∈ LieAlgebra.derivedSeries ℝ (re2Lie t ht) 1 ↔
      x.toLie.toFun 0 = 0 ∧ x.toLie.toFun 1 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, re2Lie_derivedSeries_one ht, re2Basis_def]
  exact span_pair_basis_iff 2 3 0 1 x

theorem re2Lie_finrank_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (re2Lie t ht) 1) = 2 := by
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (re2Lie t ht) 1).toSubmodule = 2
  rw [re2Lie_derivedSeries_one ht]; exact finrank_span_pair_basis (re2Basis t ht) (by decide)

theorem re2Lie_center {t : ℝ} (ht : 0 < t) :
    (LieAlgebra.center ℝ (re2Lie t ht)).toSubmodule = ℝ ∙ re2Basis t ht 1 := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rw [LieSubmodule.mem_toSubmodule, LieAlgebra.center, LieModule.mem_maxTrivSubmodule] at hx
    have hx2 := congrArg (fun u : re2Lie t ht ↦ u.toLie.toFun 3) (hx (re2Basis t ht 2))
    have hx02 := congrArg (fun u : re2Lie t ht ↦ u.toLie.toFun 2) (hx (re2Basis t ht 0))
    have hx03 := congrArg (fun u : re2Lie t ht ↦ u.toLie.toFun 3) (hx (re2Basis t ht 0))
    simp only [re2Basis_def, MetricFinLie.bracket_toFun, re2Data_br, MetricFinLie.toFun_basis_apply,
      MetricFinLie.toFun_zero, Matrix.cons_val, Fin.reduceEq, ↓reduceIte,
      one_mul] at hx2 hx02 hx03
    rw [re2Basis_def, span_singleton_basis_iff 1 0 2 3]
    exact ⟨by linarith only [hx2], by linarith only [hx03], by linarith only [hx02]⟩
  · change re2Basis t ht 1 ∈ LieAlgebra.center ℝ (re2Lie t ht)
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]; intro y
    apply MetricFinLie.ext_coords; intro k; fin_cases k <;>
      simp [re2Basis_def, MetricFinLie.bracket_toFun, re2Data_br]

theorem re2Lie_mem_center_iff {t : ℝ} (ht : 0 < t) (x : re2Lie t ht) :
    x ∈ LieAlgebra.center ℝ (re2Lie t ht) ↔
      x.toLie.toFun 0 = 0 ∧ x.toLie.toFun 2 = 0 ∧ x.toLie.toFun 3 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, re2Lie_center ht, re2Basis_def]
  exact span_singleton_basis_iff 1 0 2 3 x

theorem re2Lie_finrank_center {t : ℝ} (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.center ℝ (re2Lie t ht)) = 1 := by
  change Module.finrank ℝ (LieAlgebra.center ℝ (re2Lie t ht)).toSubmodule = 1
  rw [re2Lie_center ht, finrank_span_singleton ((re2Basis t ht).ne_zero 1)]

/-! #### Row 2: `r2AffLie` -/

theorem r2AffLie_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    (LieAlgebra.derivedSeries ℝ (r2AffLie t ht) 1).toSubmodule = ℝ ∙ r2AffBasis t ht 3 := by
  rw [r2AffBasis_def]
  refine le_antisymm (derivedSeries_one_le_span _ fun x y ↦ ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rw [span_singleton_basis_iff 3 0 1 2]; simp [MetricFinLie.bracket_toFun, r2AffData_br]
  · exact basis_mem_derived_one (i := 2) (j := 3)
      (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [r2AffData_br])

theorem r2AffLie_mem_derivedSeries_one_iff {t : ℝ} (ht : 0 < t) (x : r2AffLie t ht) :
    x ∈ LieAlgebra.derivedSeries ℝ (r2AffLie t ht) 1 ↔
      x.toLie.toFun 0 = 0 ∧ x.toLie.toFun 1 = 0 ∧ x.toLie.toFun 2 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, r2AffLie_derivedSeries_one ht, r2AffBasis_def]
  exact span_singleton_basis_iff 3 0 1 2 x

theorem r2AffLie_finrank_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (r2AffLie t ht) 1) = 1 := by
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (r2AffLie t ht) 1).toSubmodule = 1
  rw [r2AffLie_derivedSeries_one ht, finrank_span_singleton ((r2AffBasis t ht).ne_zero 3)]

theorem r2AffLie_center {t : ℝ} (ht : 0 < t) :
    (LieAlgebra.center ℝ (r2AffLie t ht)).toSubmodule =
      Submodule.span ℝ {r2AffBasis t ht 0, r2AffBasis t ht 1} := by
  rw [r2AffBasis_def]
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [LieSubmodule.mem_toSubmodule, LieAlgebra.center, LieModule.mem_maxTrivSubmodule] at hx
    have hx3 := congrArg (fun u : r2AffLie t ht ↦ u.toLie.toFun 3) (hx (MetricFinLie.basis 3))
    have hx2 := congrArg (fun u : r2AffLie t ht ↦ u.toLie.toFun 3) (hx (MetricFinLie.basis 2))
    simp only [MetricFinLie.bracket_toFun, r2AffData_br, MetricFinLie.toFun_basis_apply,
      MetricFinLie.toFun_zero, Matrix.cons_val, Fin.reduceEq, ↓reduceIte, one_mul] at hx3 hx2
    rw [span_pair_basis_iff 0 1 2 3]
    exact ⟨by linarith only [hx3], by linarith only [hx2]⟩
  · rintro z (rfl | rfl) <;> change _ ∈ LieAlgebra.center ℝ (r2AffLie t ht) <;>
      rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule] <;> intro y <;>
      apply MetricFinLie.ext_coords <;> intro k <;> fin_cases k <;>
      simp [MetricFinLie.bracket_toFun, r2AffData_br]

theorem r2AffLie_mem_center_iff {t : ℝ} (ht : 0 < t) (x : r2AffLie t ht) :
    x ∈ LieAlgebra.center ℝ (r2AffLie t ht) ↔ x.toLie.toFun 2 = 0 ∧ x.toLie.toFun 3 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, r2AffLie_center ht, r2AffBasis_def]
  exact span_pair_basis_iff 0 1 2 3 x

/-! #### Row 3: `r4LamLie` -/

theorem r4LamLie_derivedSeries_one {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) :
    (LieAlgebra.derivedSeries ℝ (r4LamLie lam t ht) 1).toSubmodule =
      Submodule.span ℝ {r4LamBasis lam t ht 1, r4LamBasis lam t ht 2, r4LamBasis lam t ht 3} := by
  rw [r4LamBasis_def]
  refine le_antisymm (derivedSeries_one_le_span _ fun x y ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [span_triple_basis_iff 1 2 3 0]; simp [MetricFinLie.bracket_toFun, r4LamData_br]
  · rintro z (rfl | rfl | rfl) <;> change _ ∈ LieAlgebra.derivedSeries ℝ (r4LamLie lam t ht) 1
    · exact basis_mem_derived_one_of_smul hlam (i := 0) (j := 1)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [r4LamData_br])
    · exact basis_mem_derived_one_of_smul (c := -1) (by norm_num) (i := 0) (j := 3)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [r4LamData_br])
    · exact basis_mem_derived_one (i := 0) (j := 2)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [r4LamData_br])

theorem r4LamLie_mem_derivedSeries_one_iff {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t)
    (x : r4LamLie lam t ht) :
    x ∈ LieAlgebra.derivedSeries ℝ (r4LamLie lam t ht) 1 ↔ x.toLie.toFun 0 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, r4LamLie_derivedSeries_one hlam ht, r4LamBasis_def]
  exact span_triple_basis_iff 1 2 3 0 x

theorem r4LamLie_finrank_derivedSeries_one {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (r4LamLie lam t ht) 1) = 3 := by
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (r4LamLie lam t ht) 1).toSubmodule = 3
  rw [r4LamLie_derivedSeries_one hlam ht]
  exact finrank_span_triple_basis (r4LamBasis lam t ht) (by decide) (by decide) (by decide)

theorem r4LamLie_derivedSeries_two {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) :
    LieAlgebra.derivedSeries ℝ (r4LamLie lam t ht) 2 = ⊥ := by
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, eq_bot_iff]
  refine derivedSeries_two_le_span ⊥ fun x hx y hy ↦ ?_
  rw [r4LamLie_mem_derivedSeries_one_iff hlam ht] at hx hy
  rw [Submodule.mem_bot]; apply MetricFinLie.ext_coords; intro k
  fin_cases k <;> simp [MetricFinLie.bracket_toFun, r4LamData_br, hx, hy]

theorem r4LamLie_finrank_derivedSeries_two {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (r4LamLie lam t ht) 2) = 0 :=
  finrank_ideal_bot (r4LamLie_derivedSeries_two hlam ht)

theorem r4LamLie_finrank_derivedSeries_derivedSeries_one {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ
      (LieAlgebra.derivedSeries ℝ (r4LamLie lam t ht) 1) 1) = 0 := by
  rw [finrank_derivedSeries_derivedSeries_one_eq, r4LamLie_finrank_derivedSeries_two hlam ht]

/-! #### Row 4: `affAffLie` -/

theorem affAffLie_derivedSeries_one {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (LieAlgebra.derivedSeries ℝ (affAffLie t s ht hs) 1).toSubmodule =
      Submodule.span ℝ {affAffBasis t s ht hs 1, affAffBasis t s ht hs 3} := by
  rw [affAffBasis_def]
  refine le_antisymm (derivedSeries_one_le_span _ fun x y ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [span_pair_basis_iff 1 3 0 2]; simp [MetricFinLie.bracket_toFun, affAffData_br]
  · rintro z (rfl | rfl) <;> change _ ∈ LieAlgebra.derivedSeries ℝ (affAffLie t s ht hs) 1
    · exact basis_mem_derived_one (i := 0) (j := 1)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [affAffData_br])
    · exact basis_mem_derived_one (i := 2) (j := 3)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [affAffData_br])

theorem affAffLie_mem_derivedSeries_one_iff {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : affAffLie t s ht hs) :
    x ∈ LieAlgebra.derivedSeries ℝ (affAffLie t s ht hs) 1 ↔
      x.toLie.toFun 0 = 0 ∧ x.toLie.toFun 2 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, affAffLie_derivedSeries_one ht hs, affAffBasis_def]
  exact span_pair_basis_iff 1 3 0 2 x

theorem affAffLie_finrank_derivedSeries_one {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (affAffLie t s ht hs) 1) = 2 := by
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (affAffLie t s ht hs) 1).toSubmodule = 2
  rw [affAffLie_derivedSeries_one ht hs]
  exact finrank_span_pair_basis (affAffBasis t s ht hs) (by decide)

theorem affAffLie_center {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    LieAlgebra.center ℝ (affAffLie t s ht hs) = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule] at hx
  have h0 := congrArg (fun u : affAffLie t s ht hs ↦ u.toLie.toFun 1) (hx (affAffBasis t s ht hs 1))
  have h1 := congrArg (fun u : affAffLie t s ht hs ↦ u.toLie.toFun 1) (hx (affAffBasis t s ht hs 0))
  have h2 := congrArg (fun u : affAffLie t s ht hs ↦ u.toLie.toFun 3) (hx (affAffBasis t s ht hs 3))
  have h3 := congrArg (fun u : affAffLie t s ht hs ↦ u.toLie.toFun 3) (hx (affAffBasis t s ht hs 2))
  simp only [affAffBasis_def, MetricFinLie.bracket_toFun, affAffData_br,
    MetricFinLie.toFun_basis_apply, MetricFinLie.toFun_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceEq, ↓reduceIte, one_mul] at h0 h1 h2 h3
  rw [LieSubmodule.mem_bot]; apply MetricFinLie.ext_coords; intro k
  fin_cases k <;> simp <;> linarith only [h0, h1, h2, h3]

theorem affAffLie_finrank_center {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Module.finrank ℝ (LieAlgebra.center ℝ (affAffLie t s ht hs)) = 0 :=
  finrank_ideal_bot (affAffLie_center ht hs)

/-! #### Row 5: `d4HalfLie` -/

theorem d4HalfLie_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    (LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 1).toSubmodule =
      Submodule.span ℝ {d4HalfBasis t ht 1, d4HalfBasis t ht 2, d4HalfBasis t ht 3} := by
  rw [d4HalfBasis_def]
  refine le_antisymm (derivedSeries_one_le_span _ fun x y ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [span_triple_basis_iff 1 2 3 0]; simp [MetricFinLie.bracket_toFun, d4HalfData_br]
  · rintro z (rfl | rfl | rfl) <;> change _ ∈ LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 1
    · exact basis_mem_derived_one (i := 0) (j := 1)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4HalfData_br])
    · exact basis_mem_derived_one_of_smul (c := 1 / 2) (by norm_num) (i := 0) (j := 2)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4HalfData_br])
    · exact basis_mem_derived_one_of_smul (c := 1 / 2) (by norm_num) (i := 0) (j := 3)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4HalfData_br])

theorem d4HalfLie_mem_derivedSeries_one_iff {t : ℝ} (ht : 0 < t) (x : d4HalfLie t ht) :
    x ∈ LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 1 ↔ x.toLie.toFun 0 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, d4HalfLie_derivedSeries_one ht, d4HalfBasis_def]
  exact span_triple_basis_iff 1 2 3 0 x

theorem d4HalfLie_finrank_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 1) = 3 := by
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 1).toSubmodule = 3
  rw [d4HalfLie_derivedSeries_one ht]
  exact finrank_span_triple_basis (d4HalfBasis t ht) (by decide) (by decide) (by decide)

theorem d4HalfLie_derivedSeries_two {t : ℝ} (ht : 0 < t) :
    (LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 2).toSubmodule = ℝ ∙ d4HalfBasis t ht 1 := by
  rw [d4HalfBasis_def]
  refine le_antisymm (derivedSeries_two_le_span _ fun x hx y hy ↦ ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rw [d4HalfLie_mem_derivedSeries_one_iff ht] at hx hy
    rw [span_singleton_basis_iff 1 0 2 3]; simp [MetricFinLie.bracket_toFun, d4HalfData_br, hx, hy]
  · exact basis_mem_derived_two (i := 2) (j := 3)
      ((d4HalfLie_mem_derivedSeries_one_iff ht _).mpr (by simp))
      ((d4HalfLie_mem_derivedSeries_one_iff ht _).mpr (by simp))
      (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4HalfData_br])

theorem d4HalfLie_mem_derivedSeries_two_iff {t : ℝ} (ht : 0 < t) (x : d4HalfLie t ht) :
    x ∈ LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 2 ↔
      x.toLie.toFun 0 = 0 ∧ x.toLie.toFun 2 = 0 ∧ x.toLie.toFun 3 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, d4HalfLie_derivedSeries_two ht, d4HalfBasis_def]
  exact span_singleton_basis_iff 1 0 2 3 x

theorem d4HalfLie_finrank_derivedSeries_two {t : ℝ} (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 2) = 1 := by
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 2).toSubmodule = 1
  rw [d4HalfLie_derivedSeries_two ht, finrank_span_singleton ((d4HalfBasis t ht).ne_zero 1)]

theorem d4HalfLie_finrank_derivedSeries_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ
      (LieAlgebra.derivedSeries ℝ (d4HalfLie t ht) 1) 1) = 1 := by
  rw [finrank_derivedSeries_derivedSeries_one_eq, d4HalfLie_finrank_derivedSeries_two ht]

theorem d4HalfLie_isHalfDerivedAction {t : ℝ} (ht : 0 < t) :
    IsHalfDerivedAction (d4HalfLie t ht) := by
  intro x z hz hzne hxz u hu
  rw [d4HalfLie_mem_derivedSeries_two_iff ht] at hz ⊢
  rw [d4HalfLie_mem_derivedSeries_one_iff ht] at hu
  have hz1 : z.toLie.toFun 1 ≠ 0 := fun h1 ↦ hzne (MetricFinLie.ext_coords fun k ↦ by
    fin_cases k <;> simp [hz.1, hz.2.1, hz.2.2, h1])
  have hx0 : x.toLie.toFun 0 = 1 := by
    have h1 := congrArg (fun w : d4HalfLie t ht ↦ w.toLie.toFun 1) hxz
    simp only [MetricFinLie.bracket_toFun, d4HalfData_br, Matrix.cons_val_one,
      Matrix.cons_val_zero, hz.1, hz.2.1, hz.2.2, mul_zero, sub_zero, add_zero] at h1
    exact mul_right_cancel₀ hz1 (by linarith only [h1])
  simp [MetricFinLie.bracket_toFun, d4HalfData_br, hx0, hu]

/-! #### Row 6: `d4TwoLie` -/

theorem d4TwoLie_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    (LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 1).toSubmodule =
      Submodule.span ℝ {d4TwoBasis t ht 0, d4TwoBasis t ht 2, d4TwoBasis t ht 3} := by
  rw [d4TwoBasis_def]
  refine le_antisymm (derivedSeries_one_le_span _ fun x y ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [span_triple_basis_iff 0 2 3 1]; simp [MetricFinLie.bracket_toFun, d4TwoData_br]
  · rintro z (rfl | rfl | rfl) <;> change _ ∈ LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 1
    · exact basis_mem_derived_one_of_smul (c := -1) (by norm_num) (i := 0) (j := 1)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4TwoData_br])
    · exact basis_mem_derived_one_of_smul (c := -1 / 2) (by norm_num) (i := 1) (j := 2)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4TwoData_br]; norm_num)
    · exact basis_mem_derived_one (i := 0) (j := 2)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4TwoData_br])

theorem d4TwoLie_mem_derivedSeries_one_iff {t : ℝ} (ht : 0 < t) (x : d4TwoLie t ht) :
    x ∈ LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 1 ↔ x.toLie.toFun 1 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, d4TwoLie_derivedSeries_one ht, d4TwoBasis_def]
  exact span_triple_basis_iff 0 2 3 1 x

theorem d4TwoLie_finrank_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 1) = 3 := by
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 1).toSubmodule = 3
  rw [d4TwoLie_derivedSeries_one ht]
  exact finrank_span_triple_basis (d4TwoBasis t ht) (by decide) (by decide) (by decide)

theorem d4TwoLie_derivedSeries_two {t : ℝ} (ht : 0 < t) :
    (LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 2).toSubmodule = ℝ ∙ d4TwoBasis t ht 3 := by
  rw [d4TwoBasis_def]
  refine le_antisymm (derivedSeries_two_le_span _ fun x hx y hy ↦ ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rw [d4TwoLie_mem_derivedSeries_one_iff ht] at hx hy
    rw [span_singleton_basis_iff 3 0 1 2]; simp [MetricFinLie.bracket_toFun, d4TwoData_br, hx, hy]
  · exact basis_mem_derived_two (i := 0) (j := 2)
      ((d4TwoLie_mem_derivedSeries_one_iff ht _).mpr (by simp))
      ((d4TwoLie_mem_derivedSeries_one_iff ht _).mpr (by simp))
      (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4TwoData_br])

theorem d4TwoLie_mem_derivedSeries_two_iff {t : ℝ} (ht : 0 < t) (x : d4TwoLie t ht) :
    x ∈ LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 2 ↔
      x.toLie.toFun 0 = 0 ∧ x.toLie.toFun 1 = 0 ∧ x.toLie.toFun 2 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, d4TwoLie_derivedSeries_two ht, d4TwoBasis_def]
  exact span_singleton_basis_iff 3 0 1 2 x

theorem d4TwoLie_finrank_derivedSeries_two {t : ℝ} (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 2) = 1 := by
  change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 2).toSubmodule = 1
  rw [d4TwoLie_derivedSeries_two ht, finrank_span_singleton ((d4TwoBasis t ht).ne_zero 3)]

theorem d4TwoLie_finrank_derivedSeries_derivedSeries_one {t : ℝ} (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ
      (LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 1) 1) = 1 := by
  rw [finrank_derivedSeries_derivedSeries_one_eq, d4TwoLie_finrank_derivedSeries_two ht]

theorem d4TwoLie_not_isHalfDerivedAction {t : ℝ} (ht : 0 < t) :
    ¬ IsHalfDerivedAction (d4TwoLie t ht) := by
  intro h; let b := d4TwoBasis t ht
  have hz : b 3 ∈ LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 2 :=
    (d4TwoLie_mem_derivedSeries_two_iff ht _).mpr (by simp [b, d4TwoBasis_def])
  have hxz : ⁅(2 : ℝ) • b 1, b 3⁆ = b 3 := MetricFinLie.ext_coords fun k ↦ by
    rw [MetricFinLie.bracket_toFun]; fin_cases k <;> simp [b, d4TwoBasis_def, d4TwoData_br]
  have hu : b 0 ∈ LieAlgebra.derivedSeries ℝ (d4TwoLie t ht) 1 :=
    (d4TwoLie_mem_derivedSeries_one_iff ht _).mpr (by simp [b, d4TwoBasis_def])
  have h0 := ((d4TwoLie_mem_derivedSeries_two_iff ht _).mp
    (h ((2 : ℝ) • b 1) (b 3) hz (b.ne_zero 3) hxz (b 0) hu)).1
  rw [MetricFinLie.toFun_sub, MetricFinLie.toFun_smul, MetricFinLie.bracket_toFun] at h0
  simp [b, d4TwoBasis_def, d4TwoData_br] at h0; norm_num at h0

theorem d4TwoLie_isTwoDerivedAction {t : ℝ} (ht : 0 < t) :
    IsTwoDerivedAction (d4TwoLie t ht) := by
  let b := d4TwoBasis t ht
  refine ⟨(2 : ℝ) • b 1, b 3, (d4TwoLie_mem_derivedSeries_two_iff ht _).mpr
    (by simp [b, d4TwoBasis_def]), b.ne_zero 3, ?_, b 0,
    (d4TwoLie_mem_derivedSeries_one_iff ht _).mpr (by simp [b, d4TwoBasis_def]), ?_, ?_⟩
  · apply MetricFinLie.ext_coords; intro k; rw [MetricFinLie.bracket_toFun]
    fin_cases k <;> simp [b, d4TwoBasis_def, d4TwoData_br]
  · intro hmem; have h0 := ((d4TwoLie_mem_derivedSeries_two_iff ht _).mp hmem).1
    simp [b, d4TwoBasis_def] at h0
  · rw [d4TwoLie_mem_derivedSeries_two_iff ht]
    simp only [MetricFinLie.toFun_sub, MetricFinLie.toFun_smul, MetricFinLie.bracket_toFun]
    refine ⟨?_, ?_, ?_⟩ <;> simp [b, d4TwoBasis_def, d4TwoData_br]

/-! #### Row 7: `d4PrimeLie` -/

theorem d4PrimeLie_derivedSeries_one {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t) :
    (LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 1).toSubmodule =
      Submodule.span ℝ {d4PrimeBasis delta t hdelta ht 1, d4PrimeBasis delta t hdelta ht 2,
        d4PrimeBasis delta t hdelta ht 3} := by
  rw [d4PrimeBasis_def]
  refine le_antisymm (derivedSeries_one_le_span _ fun x y ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [span_triple_basis_iff 1 2 3 0]; simp [MetricFinLie.bracket_toFun, d4PrimeData_br]
  · have hpos : (1 / 4 : ℝ) + delta⁻¹ ^ 2 ≠ 0 := by positivity
    have h02 : ⁅(MetricFinLie.basis (0 : Fin 4) : d4PrimeLie delta t hdelta ht),
          MetricFinLie.basis (2 : Fin 4)⁆ =
        (1 / 2 : ℝ) • MetricFinLie.basis (2 : Fin 4) -
          delta⁻¹ • MetricFinLie.basis (3 : Fin 4) :=
      MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4PrimeData_br]
    have h03 : ⁅(MetricFinLie.basis (0 : Fin 4) : d4PrimeLie delta t hdelta ht),
          MetricFinLie.basis (3 : Fin 4)⁆ =
        delta⁻¹ • MetricFinLie.basis (2 : Fin 4) +
          (1 / 2 : ℝ) • MetricFinLie.basis (3 : Fin 4) :=
      MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4PrimeData_br]
    let D := LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 1
    rintro z (rfl | rfl | rfl) <;> change _ ∈ D
    · exact basis_mem_derived_one (i := 0) (j := 1)
        (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4PrimeData_br])
    · have h2 : ((1 / 4 : ℝ) + delta⁻¹ ^ 2)⁻¹ •
          ((1 / 2 : ℝ) • ⁅(MetricFinLie.basis (0 : Fin 4) : d4PrimeLie delta t hdelta ht),
            (MetricFinLie.basis (2 : Fin 4) : d4PrimeLie delta t hdelta ht)⁆ +
          delta⁻¹ • ⁅(MetricFinLie.basis (0 : Fin 4) : d4PrimeLie delta t hdelta ht),
            (MetricFinLie.basis (3 : Fin 4) : d4PrimeLie delta t hdelta ht)⁆) =
          MetricFinLie.basis (2 : Fin 4) := by
        rw [h02, h03]
        apply MetricFinLie.ext_coords; intro k
        fin_cases k <;> simp [-mul_eq_zero, -inv_eq_zero] <;> field_simp [hpos, hdelta.ne'] <;> ring
      exact h2 ▸ D.smul_mem _ (D.add_mem (D.smul_mem _ (mem_derived_one_of_bracket _ _))
        (D.smul_mem _ (mem_derived_one_of_bracket _ _)))
    · have h3 : ((1 / 4 : ℝ) + delta⁻¹ ^ 2)⁻¹ •
          ((1 / 2 : ℝ) • ⁅(MetricFinLie.basis (0 : Fin 4) : d4PrimeLie delta t hdelta ht),
            (MetricFinLie.basis (3 : Fin 4) : d4PrimeLie delta t hdelta ht)⁆ -
          delta⁻¹ • ⁅(MetricFinLie.basis (0 : Fin 4) : d4PrimeLie delta t hdelta ht),
            (MetricFinLie.basis (2 : Fin 4) : d4PrimeLie delta t hdelta ht)⁆) =
          MetricFinLie.basis (3 : Fin 4) := by
        rw [h02, h03]
        apply MetricFinLie.ext_coords; intro k
        fin_cases k <;> simp [-mul_eq_zero, -inv_eq_zero] <;> field_simp [hpos, hdelta.ne'] <;> ring
      exact h3 ▸ D.smul_mem _ (D.sub_mem (D.smul_mem _ (mem_derived_one_of_bracket _ _))
        (D.smul_mem _ (mem_derived_one_of_bracket _ _)))

theorem d4PrimeLie_mem_derivedSeries_one_iff {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t)
    (x : d4PrimeLie delta t hdelta ht) :
    x ∈ LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 1 ↔ x.toLie.toFun 0 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, d4PrimeLie_derivedSeries_one hdelta ht, d4PrimeBasis_def]
  exact span_triple_basis_iff 1 2 3 0 x

theorem d4PrimeLie_finrank_derivedSeries_one {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 1) = 3 := by
  change Module.finrank ℝ
    (LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 1).toSubmodule = 3
  rw [d4PrimeLie_derivedSeries_one hdelta ht]
  exact finrank_span_triple_basis (d4PrimeBasis delta t hdelta ht)
    (by decide) (by decide) (by decide)

theorem d4PrimeLie_derivedSeries_two {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t) :
    (LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 2).toSubmodule =
      ℝ ∙ d4PrimeBasis delta t hdelta ht 1 := by
  rw [d4PrimeBasis_def]
  refine le_antisymm (derivedSeries_two_le_span _ fun x hx y hy ↦ ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rw [d4PrimeLie_mem_derivedSeries_one_iff hdelta ht] at hx hy
    rw [span_singleton_basis_iff 1 0 2 3]; simp [MetricFinLie.bracket_toFun, d4PrimeData_br, hx, hy]
  · exact basis_mem_derived_two (i := 2) (j := 3)
      ((d4PrimeLie_mem_derivedSeries_one_iff hdelta ht _).mpr (by simp))
      ((d4PrimeLie_mem_derivedSeries_one_iff hdelta ht _).mpr (by simp))
      (MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4PrimeData_br])

theorem d4PrimeLie_mem_derivedSeries_two_iff {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t)
    (x : d4PrimeLie delta t hdelta ht) :
    x ∈ LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 2 ↔
      x.toLie.toFun 0 = 0 ∧ x.toLie.toFun 2 = 0 ∧ x.toLie.toFun 3 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, d4PrimeLie_derivedSeries_two hdelta ht, d4PrimeBasis_def]
  exact span_singleton_basis_iff 1 0 2 3 x

theorem d4PrimeLie_finrank_derivedSeries_two {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 2) = 1 := by
  change Module.finrank ℝ
    (LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 2).toSubmodule = 1
  rw [d4PrimeLie_derivedSeries_two hdelta ht,
    finrank_span_singleton ((d4PrimeBasis delta t hdelta ht).ne_zero 1)]

theorem d4PrimeLie_finrank_derivedSeries_derivedSeries_one {delta t : ℝ} (hdelta : 0 < delta)
    (ht : 0 < t) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ
      (LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 1) 1) = 1 := by
  rw [finrank_derivedSeries_derivedSeries_one_eq, d4PrimeLie_finrank_derivedSeries_two hdelta ht]

theorem d4PrimeLie_not_isHalfDerivedAction {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t) :
    ¬ IsHalfDerivedAction (d4PrimeLie delta t hdelta ht) := by
  intro h; let b := d4PrimeBasis delta t hdelta ht
  have hz : b 1 ∈ LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 2 :=
    (d4PrimeLie_mem_derivedSeries_two_iff hdelta ht _).mpr (by simp [b, d4PrimeBasis_def])
  have hxz : ⁅b 0, b 1⁆ = b 1 := MetricFinLie.ext_coords fun k ↦ by
    rw [MetricFinLie.bracket_toFun]; fin_cases k <;> simp [b, d4PrimeBasis_def, d4PrimeData_br]
  have hu : b 2 ∈ LieAlgebra.derivedSeries ℝ (d4PrimeLie delta t hdelta ht) 1 :=
    (d4PrimeLie_mem_derivedSeries_one_iff hdelta ht _).mpr (by simp [b, d4PrimeBasis_def])
  have h3 := ((d4PrimeLie_mem_derivedSeries_two_iff hdelta ht _).mp
    (h (b 0) (b 1) hz (b.ne_zero 1) hxz (b 2) hu)).2.2
  rw [MetricFinLie.toFun_sub, MetricFinLie.toFun_smul, MetricFinLie.bracket_toFun] at h3
  simp only [b, d4PrimeBasis_def, d4PrimeData_br, MetricFinLie.toFun_basis_apply,
    Matrix.cons_val, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero] at h3
  exact (inv_pos.mpr hdelta).ne' (by linarith only [h3])

theorem d4PrimeLie_not_isTwoDerivedAction {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t) :
    ¬ IsTwoDerivedAction (d4PrimeLie delta t hdelta ht) := by
  rintro ⟨x, z, hz, hzne, hxz, u, hu, hunot, hxu⟩
  rw [d4PrimeLie_mem_derivedSeries_two_iff hdelta ht] at hz hxu
  rw [d4PrimeLie_mem_derivedSeries_one_iff hdelta ht] at hu
  have hz1 : z.toLie.toFun 1 ≠ 0 := fun h1 ↦ hzne (MetricFinLie.ext_coords fun k ↦ by
    fin_cases k <;> simp [hz.1, hz.2.1, hz.2.2, h1])
  have hx0 : x.toLie.toFun 0 = 1 := by
    have h1 := congrArg (fun w : d4PrimeLie delta t hdelta ht ↦ w.toLie.toFun 1) hxz
    simp only [MetricFinLie.bracket_toFun, d4PrimeData_br, Matrix.cons_val_one,
      Matrix.cons_val_zero, hz.1, hz.2.1, hz.2.2, mul_zero, sub_zero, add_zero] at h1
    exact mul_right_cancel₀ hz1 (by linarith only [h1])
  have h2 := hxu.2.1; have h3 := hxu.2.2
  simp only [MetricFinLie.toFun_sub, MetricFinLie.toFun_smul, MetricFinLie.bracket_toFun,
    d4PrimeData_br, Matrix.cons_val, hx0, hu, mul_zero, sub_zero, one_mul] at h2 h3
  have hsum : ((3 / 2 : ℝ) ^ 2 + delta⁻¹ ^ 2) *
      (u.toLie.toFun 2 ^ 2 + u.toLie.toFun 3 ^ 2) = 0 := by
    have hid : ((3 / 2 : ℝ) ^ 2 + delta⁻¹ ^ 2) * (u.toLie.toFun 2 ^ 2 + u.toLie.toFun 3 ^ 2) =
        ((1 / 2 : ℝ) * u.toLie.toFun 2 + delta⁻¹ * u.toLie.toFun 3 - 2 * u.toLie.toFun 2) ^ 2 +
        (-delta⁻¹ * u.toLie.toFun 2 + (1 / 2 : ℝ) * u.toLie.toFun 3 - 2 * u.toLie.toFun 3) ^ 2 := by
      ring
    rw [hid, h2, h3]; norm_num
  obtain ⟨hu2, hu3⟩ := eq_zero_of_sq_add_sq_eq_zero
    ((mul_eq_zero.mp hsum).resolve_left (by positivity))
  exact hunot ((d4PrimeLie_mem_derivedSeries_two_iff hdelta ht u).mpr ⟨hu, hu2, hu3⟩)

/-! #### Row 8: `abelian4Lie` -/

theorem abelian4Lie_derivedSeries_one :
    LieAlgebra.derivedSeries ℝ abelian4Lie 1 = ⊥ := by
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, eq_bot_iff]
  refine derivedSeries_one_le_span ⊥ fun x y ↦ ?_
  rw [Submodule.mem_bot]; apply MetricFinLie.ext_coords; intro k
  fin_cases k <;> simp [MetricFinLie.bracket_toFun, abelian4Data_br]

theorem abelian4Lie_finrank_derivedSeries_one :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ abelian4Lie 1) = 0 :=
  finrank_ideal_bot abelian4Lie_derivedSeries_one

end BaseInvariants

end Papers.arxiv_2012_11054

end
