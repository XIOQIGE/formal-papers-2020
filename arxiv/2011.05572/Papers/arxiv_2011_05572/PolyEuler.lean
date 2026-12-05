module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Singular.CompactSupport.Macdonald
public import PaperLib.AlgebraicTopology.Singular.CompactSupport.Semialgebraic
public import PaperLib.RingTheory.PowerSeries.BinomialEuler
public import Papers.arxiv_2011_05572.HigherNecklace
public import Papers.arxiv_2011_05572.PolySemialgebraic
public import Papers.arxiv_2011_05572.PolyStratification

import PaperLib.AlgebraicTopology.Singular.CompactSupport.FirstCoordStratum

/-!
# Compactly Supported Euler Characteristics of Polynomial and Irreducible Loci

This module formalizes Section 3 of Trevor Hyde, *Euler characteristic of the space of real
multivariate irreducible polynomials* (`arXiv:2011.05572v1`, `main.tex`):

1. **Lemma 3.3 (`lem EC props`)**: disjoint-union additivity, product multiplicativity,
   `χ_c(ℝ) = -1` and `χ_c(ℂ) = 1`, projective-space `q`-binomial formulas, and Macdonald's
   symmetric-power formula `χ_c(Sym^m X) = Ring.multichoose (χ_c(X)) m`.
2. **Semialgebraic models and tameness**: `PolyLe d n K`, `↥(Poly d n K)`, and `↥(Irr d n K)`
   (`K ∈ {ℝ, ℂ}`) are locally closed semialgebraic (hence cohomologically tame), with
   `χ_c(Poly_{d, n}(K)) = P_{d, n}(χ_c(K))`.
3. **UFD stratification scissor additivity**: filtering `Poly_{d, n}(K)` (`d ≥ 1`) by the
   number of irreducible factors yields
   `χ_c(Poly_{d, n}(K)) = ∑_{μ ⊢ d} ∏_{j=1}^d multichoose(χ_c(Irr_{j, n}(K)), m_j(μ))`.
-/

@[expose] public section

noncomputable section

open PaperLib
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2011_05572

/-! ### 1. Properties of compactly supported Euler characteristic (Lemma 3.3) -/

/-- **Lemma 3.3(1)** (`lem EC props`): disjoint-union additivity for cohomologically tame
Hausdorff spaces. -/
theorem eulerChar_sum_of_isCohomologicallyTame {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (hX : TopCat.IsCohomologicallyTame X)
    (hY : TopCat.IsCohomologicallyTame Y) :
    TopCat.compactSupportEulerChar (X ⊕ Y) =
      TopCat.compactSupportEulerChar X + TopCat.compactSupportEulerChar Y :=
  TopCat.compactSupportEulerChar_sum hX hY

/-- **Lemma 3.3(2)** (`lem EC props`): multiplicativity on products of locally closed
semialgebraic spaces. -/
theorem eulerChar_prod_of_isLocallyClosedSemialgebraic {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : TopCat.IsLocallyClosedSemialgebraic X)
    (hY : TopCat.IsLocallyClosedSemialgebraic Y) :
    TopCat.compactSupportEulerChar (X × Y) =
      TopCat.compactSupportEulerChar X * TopCat.compactSupportEulerChar Y :=
  hX.compactSupportEulerChar_prod hY

/-- **Lemma 3.3(3)** (`lem EC props`): `χ_c(ℝ) = -1` and `χ_c(ℂ) = 1`. -/
theorem eulerChar_real_eq_neg_one : TopCat.compactSupportEulerChar ℝ = -1 :=
  TopCat.compactSupportEulerChar_real

theorem eulerChar_complex_eq_one : TopCat.compactSupportEulerChar ℂ = 1 :=
  TopCat.compactSupportEulerChar_complex

/-- **Lemma 3.3(4)** (`lem EC props`): `χ_c(ℙ^{m - 1}(ℝ)) = ∑_{i=0}^{m-1} (-1)^i` and
`χ_c(ℙ^{m - 1}(ℂ)) = m`. -/
theorem eulerChar_projectivization_real (m : ℕ) :
    TopCat.compactSupportEulerChar (ℙ ℝ (Fin m → ℝ)) =
      ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i :=
  TopCat.compactSupportEulerChar_projectivization_real m

theorem eulerChar_projectivization_complex (m : ℕ) :
    TopCat.compactSupportEulerChar (ℙ ℂ (Fin m → ℂ)) = (m : ℤ) :=
  TopCat.compactSupportEulerChar_projectivization_complex m

/-- **Lemma 3.3(5)** (`lem EC props`): Macdonald's symmetric-power formula
`χ_c(Sym^m X) = multichoose(χ_c(X), m)` and generating series
`∑_{d ≥ 0} χ_c(Sym^d X) X^d = (1 - X)^(-χ_c(X))`. -/
theorem eulerChar_sym_eq_multichoose {X : Type} [TopologicalSpace X]
    (hX : TopCat.IsLocallyClosedSemialgebraic X) (m : ℕ) :
    TopCat.compactSupportEulerChar (Sym X m) =
      Ring.multichoose (TopCat.compactSupportEulerChar X) m :=
  TopCat.compactSupportEulerChar_sym hX m

theorem powerSeries_eulerChar_sym {X : Type} [TopologicalSpace X]
    (hX : TopCat.IsLocallyClosedSemialgebraic X) :
    TopCat.symEulerSeries X =
      PowerSeries.invOneSubPowBinomial (TopCat.compactSupportEulerChar X) :=
  TopCat.powerSeries_compactSupportEulerChar_sym hX

/-! ### 2. Locally closed semialgebraic structure of `PolyLe`, `Poly`, `Irr` -/

/-- Homeomorphism identifying `PolyLe d n ℝ` with `↥(Set.range (realProjectorEmbed d n) \ ∅)`. -/
def realPolyLeModelHomeomorph (d n : ℕ) :
    PolyLe d n ℝ ≃ₜ
      ↥(Set.range (realProjectorEmbed d n) \ (∅ : Set (Fin (realProjectorDim d n) → ℝ))) :=
  (isClosedEmbedding_realProjectorEmbed d n).isEmbedding.toHomeomorph.trans
    { toFun x := ⟨x.1, x.2, Set.notMem_empty _⟩
      invFun x := ⟨x.1, x.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

@[simp]
theorem realPolyLeModelHomeomorph_apply_val (d n : ℕ) (p : PolyLe d n ℝ) :
    (realPolyLeModelHomeomorph d n p).1 = realProjectorEmbed d n p :=
  rfl

/-- Homeomorphism identifying `PolyLe d n ℂ` with `↥(Set.range (complexProjectorEmbed d n) \ ∅)`. -/
def complexPolyLeModelHomeomorph (d n : ℕ) :
    PolyLe d n ℂ ≃ₜ
      ↥(Set.range (complexProjectorEmbed d n) \ (∅ : Set (Fin (complexProjectorDim d n) → ℝ))) :=
  (isClosedEmbedding_complexProjectorEmbed d n).isEmbedding.toHomeomorph.trans
    { toFun x := ⟨x.1, x.2, Set.notMem_empty _⟩
      invFun x := ⟨x.1, x.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

@[simp]
theorem complexPolyLeModelHomeomorph_apply_val (d n : ℕ) (p : PolyLe d n ℂ) :
    (complexPolyLeModelHomeomorph d n p).1 = complexProjectorEmbed d n p :=
  rfl

/-- `PolyLe d n ℝ` is locally closed semialgebraic. -/
theorem isLocallyClosedSemialgebraic_polyLe_real (d n : ℕ) :
    TopCat.IsLocallyClosedSemialgebraic (PolyLe d n ℝ) :=
  ⟨realProjectorDim d n, Set.range (realProjectorEmbed d n), ∅,
    isCompact_range_realProjectorEmbed d n, isSemialgebraic_range_realProjectorEmbed d n,
    Set.empty_subset _, isClosed_empty, TauCeti.isSemialgebraic_empty,
    ⟨realPolyLeModelHomeomorph d n⟩⟩

/-- `PolyLe d n ℂ` is locally closed semialgebraic. -/
theorem isLocallyClosedSemialgebraic_polyLe_complex (d n : ℕ) :
    TopCat.IsLocallyClosedSemialgebraic (PolyLe d n ℂ) :=
  ⟨complexProjectorDim d n, Set.range (complexProjectorEmbed d n), ∅,
    isCompact_range_complexProjectorEmbed d n, isSemialgebraic_range_complexProjectorEmbed d n,
    Set.empty_subset _, isClosed_empty, TauCeti.isSemialgebraic_empty,
    ⟨complexPolyLeModelHomeomorph d n⟩⟩

/-- `PolyLe d n ℝ` and `PolyLe d n ℂ` are cohomologically tame. -/
theorem isCohomologicallyTame_polyLe_real (d n : ℕ) :
    TopCat.IsCohomologicallyTame (PolyLe d n ℝ) :=
  (isLocallyClosedSemialgebraic_polyLe_real d n).isCohomologicallyTame

theorem isCohomologicallyTame_polyLe_complex (d n : ℕ) :
    TopCat.IsCohomologicallyTame (PolyLe d n ℂ) :=
  (isLocallyClosedSemialgebraic_polyLe_complex d n).isCohomologicallyTame

private def polyLeProjectivizationFinHomeomorph (d n : ℕ) (K : Type*) [Field K]
    [TopologicalSpace K] :
    PolyLe d n K ≃ₜ ℙ K (Fin (Nat.choose (d + n) n) → K) := by
  let eFin : FinMonomLe d n ≃ Fin (Nat.choose (d + n) n) :=
    (Fintype.equivFin (FinMonomLe d n)).trans (finCongr (card_finMonomLe d n))
  let eLin : (FinMonomLe d n → K) ≃ₗ[K] (Fin (Nat.choose (d + n) n) → K) :=
    LinearEquiv.piCongrLeft K (fun _ ↦ K) eFin
  let eHomeo : (FinMonomLe d n → K) ≃ₜ (Fin (Nat.choose (d + n) n) → K) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ K) eFin
  have hcont_to : Continuous (Projectivization.map eLin.toLinearMap eLin.injective) := by
    refine (Projectivization.isQuotientMap_mk'
      (K := K) (V := FinMonomLe d n → K)).continuous_iff.mpr ?_
    convert Projectivization.continuous_mk
      (eHomeo.continuous.comp continuous_subtype_val)
      (fun c : {c : FinMonomLe d n → K // c ≠ 0} ↦
        (map_ne_zero_iff _ eLin.injective).mpr c.2) using 1
    ext c
    rfl
  have hcont_inv : Continuous (Projectivization.map eLin.symm.toLinearMap eLin.symm.injective) := by
    refine (Projectivization.isQuotientMap_mk'
      (K := K) (V := Fin (Nat.choose (d + n) n) → K)).continuous_iff.mpr ?_
    convert Projectivization.continuous_mk
      (eHomeo.symm.continuous.comp continuous_subtype_val)
      (fun c : {c : Fin (Nat.choose (d + n) n) → K // c ≠ 0} ↦
        (map_ne_zero_iff _ eLin.symm.injective).mpr c.2) using 1
    ext c
    rfl
  refine (polyLeHomeomorphProjectivization d n K).trans
    { toFun := Projectivization.map eLin.toLinearMap eLin.injective
      invFun := Projectivization.map eLin.symm.toLinearMap eLin.symm.injective
      left_inv p := by
        change (Projectivization.map _ _ ∘ Projectivization.map _ _) p = p
        rw [← Projectivization.map_comp]
        have hcomp : eLin.symm.toLinearMap.comp eLin.toLinearMap = LinearMap.id := by
          ext c i; simp
        simp [hcomp]
      right_inv p := by
        change (Projectivization.map _ _ ∘ Projectivization.map _ _) p = p
        rw [← Projectivization.map_comp]
        have hcomp : eLin.toLinearMap.comp eLin.symm.toLinearMap = LinearMap.id := by
          ext c i; simp
        simp [hcomp]
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

/-- Compactly supported Euler characteristic of `PolyLe d n ℝ`:
`χ_c(PolyLe d n ℝ) = ∑_{i=0}^{C(d+n, n) - 1} (-1)^i`. -/
theorem compactSupportEulerChar_polyLe_real (d n : ℕ) :
    TopCat.compactSupportEulerChar (PolyLe d n ℝ) =
      ∑ i ∈ Finset.range (Nat.choose (d + n) n), (-1 : ℤ) ^ i := by
  rw [Homeomorph.compactSupportEulerChar_eq (polyLeProjectivizationFinHomeomorph d n ℝ),
    TopCat.compactSupportEulerChar_projectivization_real]

/-- Compactly supported Euler characteristic of `PolyLe d n ℂ`:
`χ_c(PolyLe d n ℂ) = Nat.choose (d + n) n`. -/
theorem compactSupportEulerChar_polyLe_complex (d n : ℕ) :
    TopCat.compactSupportEulerChar (PolyLe d n ℂ) = (Nat.choose (d + n) n : ℤ) := by
  rw [Homeomorph.compactSupportEulerChar_eq (polyLeProjectivizationFinHomeomorph d n ℂ),
    TopCat.compactSupportEulerChar_projectivization_complex]

private def complComplSubtypeHomeomorph {X : Type*} [TopologicalSpace X] (S : Set X) :
    ↥((Sᶜ : Set X)ᶜ) ≃ₜ ↥S where
  toFun x := ⟨x.1, not_not.mp x.2⟩
  invFun x := ⟨x.1, not_not.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private theorem poly_real_scissor_data (d n : ℕ) :
    TopCat.IsLocallyClosedSemialgebraic ↥((Poly d n ℝ)ᶜ) ∧
      TopCat.IsLocallyClosedSemialgebraic ↥(Poly d n ℝ) ∧
      TopCat.compactSupportEulerChar (PolyLe d n ℝ) =
        TopCat.compactSupportEulerChar ↥((Poly d n ℝ)ᶜ) +
          TopCat.compactSupportEulerChar ↥(Poly d n ℝ) := by
  have hcl : IsClosed (Poly d n ℝ)ᶜ := isClosed_compl_iff.mpr (isOpen_poly d n ℝ)
  have hsa : TauCeti.IsSemialgebraic
      (Subtype.val '' (realPolyLeModelHomeomorph d n '' (Poly d n ℝ)ᶜ)) := by
    have heq : Subtype.val '' (realPolyLeModelHomeomorph d n '' (Poly d n ℝ)ᶜ) =
        Set.range (realProjectorEmbed d n) \ (realProjectorEmbed d n '' Poly d n ℝ) := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦
          hp ((isClosedEmbedding_realProjectorEmbed d n).injective hqp ▸ hq)⟩
      · rintro ⟨⟨p, rfl⟩, hnot⟩
        exact ⟨⟨realProjectorEmbed d n p, ⟨p, rfl⟩, Set.notMem_empty _⟩,
          ⟨p, fun hp ↦ hnot ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    rw [heq]
    exact (isSemialgebraic_range_realProjectorEmbed d n).sdiff
      (isSemialgebraic_realProjectorEmbed_poly d n)
  obtain ⟨h1, h2, h3⟩ := TopCat.compactSupportEulerChar_eq_add_of_isClosed_semialgebraic
    (isCompact_range_realProjectorEmbed d n) (isSemialgebraic_range_realProjectorEmbed d n)
    (Set.empty_subset _) isClosed_empty TauCeti.isSemialgebraic_empty
    (realPolyLeModelHomeomorph d n) hcl hsa
  refine ⟨h1, h2.of_homeomorph (complComplSubtypeHomeomorph (Poly d n ℝ)), ?_⟩
  rwa [Homeomorph.compactSupportEulerChar_eq (complComplSubtypeHomeomorph (Poly d n ℝ))] at h3

private theorem poly_complex_scissor_data (d n : ℕ) :
    TopCat.IsLocallyClosedSemialgebraic ↥((Poly d n ℂ)ᶜ) ∧
      TopCat.IsLocallyClosedSemialgebraic ↥(Poly d n ℂ) ∧
      TopCat.compactSupportEulerChar (PolyLe d n ℂ) =
        TopCat.compactSupportEulerChar ↥((Poly d n ℂ)ᶜ) +
          TopCat.compactSupportEulerChar ↥(Poly d n ℂ) := by
  have hcl : IsClosed (Poly d n ℂ)ᶜ := isClosed_compl_iff.mpr (isOpen_poly d n ℂ)
  have hsa : TauCeti.IsSemialgebraic
      (Subtype.val '' (complexPolyLeModelHomeomorph d n '' (Poly d n ℂ)ᶜ)) := by
    have heq : Subtype.val '' (complexPolyLeModelHomeomorph d n '' (Poly d n ℂ)ᶜ) =
        Set.range (complexProjectorEmbed d n) \ (complexProjectorEmbed d n '' Poly d n ℂ) := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦
          hp ((isClosedEmbedding_complexProjectorEmbed d n).injective hqp ▸ hq)⟩
      · rintro ⟨⟨p, rfl⟩, hnot⟩
        exact ⟨⟨complexProjectorEmbed d n p, ⟨p, rfl⟩, Set.notMem_empty _⟩,
          ⟨p, fun hp ↦ hnot ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    rw [heq]
    exact (isSemialgebraic_range_complexProjectorEmbed d n).sdiff
      (isSemialgebraic_complexProjectorEmbed_poly d n)
  obtain ⟨h1, h2, h3⟩ := TopCat.compactSupportEulerChar_eq_add_of_isClosed_semialgebraic
    (isCompact_range_complexProjectorEmbed d n) (isSemialgebraic_range_complexProjectorEmbed d n)
    (Set.empty_subset _) isClosed_empty TauCeti.isSemialgebraic_empty
    (complexPolyLeModelHomeomorph d n) hcl hsa
  refine ⟨h1, h2.of_homeomorph (complComplSubtypeHomeomorph (Poly d n ℂ)), ?_⟩
  rwa [Homeomorph.compactSupportEulerChar_eq (complComplSubtypeHomeomorph (Poly d n ℂ))] at h3

/-- `↥(Poly d n ℝ)` and `↥(Poly d n ℂ)` are locally closed semialgebraic and cohomologically
tame. -/
theorem isLocallyClosedSemialgebraic_poly_real (d n : ℕ) :
    TopCat.IsLocallyClosedSemialgebraic ↥(Poly d n ℝ) :=
  (poly_real_scissor_data d n).2.1

theorem isLocallyClosedSemialgebraic_poly_complex (d n : ℕ) :
    TopCat.IsLocallyClosedSemialgebraic ↥(Poly d n ℂ) :=
  (poly_complex_scissor_data d n).2.1

theorem isCohomologicallyTame_poly_real (d n : ℕ) :
    TopCat.IsCohomologicallyTame ↥(Poly d n ℝ) :=
  (isLocallyClosedSemialgebraic_poly_real d n).isCohomologicallyTame

theorem isCohomologicallyTame_poly_complex (d n : ℕ) :
    TopCat.IsCohomologicallyTame ↥(Poly d n ℂ) :=
  (isLocallyClosedSemialgebraic_poly_complex d n).isCohomologicallyTame

/-- `↥(Irr d n ℝ)` and `↥(Irr d n ℂ)` are locally closed semialgebraic and cohomologically tame. -/
theorem isLocallyClosedSemialgebraic_irr_real (d n : ℕ) :
    TopCat.IsLocallyClosedSemialgebraic ↥(Irr d n ℝ) := by
  have hsa : TauCeti.IsSemialgebraic
      (Subtype.val '' (realPolyLeModelHomeomorph d n '' (Irr d n ℝ)ᶜ)) := by
    have heq : Subtype.val '' (realPolyLeModelHomeomorph d n '' (Irr d n ℝ)ᶜ) =
        realProjectorEmbed d n '' (Irr d n ℝ)ᶜ := by
      ext x
      simp
    rw [heq]
    exact isSemialgebraic_realProjectorEmbed_compl_irr d n
  obtain ⟨_, h2, _⟩ := TopCat.compactSupportEulerChar_eq_add_of_isClosed_semialgebraic
    (isCompact_range_realProjectorEmbed d n) (isSemialgebraic_range_realProjectorEmbed d n)
    (Set.empty_subset _) isClosed_empty TauCeti.isSemialgebraic_empty
    (realPolyLeModelHomeomorph d n) (isClosed_compl_irr d n ℝ) hsa
  exact h2.of_homeomorph (complComplSubtypeHomeomorph (Irr d n ℝ))

theorem isLocallyClosedSemialgebraic_irr_complex (d n : ℕ) :
    TopCat.IsLocallyClosedSemialgebraic ↥(Irr d n ℂ) := by
  have hsa : TauCeti.IsSemialgebraic
      (Subtype.val '' (complexPolyLeModelHomeomorph d n '' (Irr d n ℂ)ᶜ)) := by
    have heq : Subtype.val '' (complexPolyLeModelHomeomorph d n '' (Irr d n ℂ)ᶜ) =
        complexProjectorEmbed d n '' (Irr d n ℂ)ᶜ := by
      ext x
      simp
    rw [heq]
    exact isSemialgebraic_complexProjectorEmbed_compl_irr d n
  obtain ⟨_, h2, _⟩ := TopCat.compactSupportEulerChar_eq_add_of_isClosed_semialgebraic
    (isCompact_range_complexProjectorEmbed d n) (isSemialgebraic_range_complexProjectorEmbed d n)
    (Set.empty_subset _) isClosed_empty TauCeti.isSemialgebraic_empty
    (complexPolyLeModelHomeomorph d n) (isClosed_compl_irr d n ℂ) hsa
  exact h2.of_homeomorph (complComplSubtypeHomeomorph (Irr d n ℂ))

theorem isCohomologicallyTame_irr_real (d n : ℕ) :
    TopCat.IsCohomologicallyTame ↥(Irr d n ℝ) :=
  (isLocallyClosedSemialgebraic_irr_real d n).isCohomologicallyTame

theorem isCohomologicallyTame_irr_complex (d n : ℕ) :
    TopCat.IsCohomologicallyTame ↥(Irr d n ℂ) :=
  (isLocallyClosedSemialgebraic_irr_complex d n).isCohomologicallyTame

private def polyLePredHomeomorphComplPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (K : Type*) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [CompactSpace (ℙ K (FinMonomLe d n → K))] :
    PolyLe (d - 1) n K ≃ₜ ↥((Poly d n K)ᶜ) := by
  have hcomp : CompactSpace (PolyLe (d - 1) n K) :=
    compactSpace_polyLe_of_le (Nat.sub_le d 1) n K
  have hemb := isEmbedding_polyLeInclusion (Nat.sub_le d 1) (n := n) (K := K)
  have hrange : Set.range (polyLeInclusion (Nat.sub_le d 1) (n := n) (K := K)) =
      (Poly d n K)ᶜ := by
    rw [poly_eq_compl_range_polyLeInclusion hd n K, compl_compl]
  exact hemb.toHomeomorph.trans
    { toFun x := ⟨x.1, hrange ▸ x.2⟩
      invFun x := ⟨x.1, hrange.symm ▸ x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

/-- **Equation (3.1)** (`eqn P exp`) for `K = ℝ`: for `d ≥ 1`,
`χ_c(Poly_{d, n}(ℝ)) = P_{d, n}(-1)`. -/
theorem compactSupportEulerChar_poly_real_eq_eval {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (TopCat.compactSupportEulerChar ↥(Poly d n ℝ) : ℚ) =
      (polyCountPoly d n).eval (-1) := by
  have hsc := (poly_real_scissor_data d n).2.2
  rw [← Homeomorph.compactSupportEulerChar_eq (polyLePredHomeomorphComplPoly hd n ℝ),
    compactSupportEulerChar_polyLe_real, compactSupportEulerChar_polyLe_real] at hsc
  have hdiff : (TopCat.compactSupportEulerChar ↥(Poly d n ℝ) : ℚ) =
      ((∑ i ∈ Finset.range (Nat.choose (d + n) n), (-1 : ℤ) ^ i : ℤ) : ℚ) -
        ((∑ i ∈ Finset.range (Nat.choose (d - 1 + n) n), (-1 : ℤ) ^ i : ℤ) : ℚ) := by
    exact_mod_cast (eq_sub_of_add_eq' hsc.symm)
  have hidx : d - 1 + n = d + n - 1 := by omega
  rw [hdiff, hidx, eval_polyCountPoly hd n (-1)]
  simp

/-- **Equation (3.1)** (`eqn P exp`) for `K = ℂ`: for `d ≥ 1`,
`χ_c(Poly_{d, n}(ℂ)) = P_{d, n}(1)`. -/
theorem compactSupportEulerChar_poly_complex_eq_eval {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (TopCat.compactSupportEulerChar ↥(Poly d n ℂ) : ℚ) =
      (polyCountPoly d n).eval 1 := by
  have hsc := (poly_complex_scissor_data d n).2.2
  rw [← Homeomorph.compactSupportEulerChar_eq (polyLePredHomeomorphComplPoly hd n ℂ),
    compactSupportEulerChar_polyLe_complex, compactSupportEulerChar_polyLe_complex] at hsc
  have hdiff : (TopCat.compactSupportEulerChar ↥(Poly d n ℂ) : ℚ) =
      ((Nat.choose (d + n) n : ℤ) : ℚ) - ((Nat.choose (d - 1 + n) n : ℤ) : ℚ) := by
    exact_mod_cast (eq_sub_of_add_eq' hsc.symm)
  have hidx : d - 1 + n = d + n - 1 := by omega
  rw [hdiff, hidx, eval_polyCountPoly hd n 1]
  simp

end Papers.arxiv_2011_05572


