module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Grigor'yan, Yong Lin, Shing-Tung
   Yau, "Torsion of digraphs and path complexes", arXiv:2012.07302 (v1),
   https://arxiv.org/abs/2012.07302. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2012_07302.ReidemeisterTorsion

import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Analytic Torsion, Ray–Singer Equivalence, and Künneth Spectral Engine

This module formalizes the Hodge Laplacian spectrum, spectral zeta function `ζ_p(s)`, analytic
torsion `T(C, ι)`, the finite-dimensional Ray–Singer equivalence `τ(C, ι) = T(C, ι)` with
arbitrary homology, the closed/coclosed eigenspace decomposition, and the unified Künneth spectral
torsion formula for bounded `ℤ`-graded finite-dimensional real chain complexes, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2012_07302.laplacianEigenvalues`,
  `Papers.arxiv_2012_07302.laplacianEigenvalues_nonneg`,
  `Papers.arxiv_2012_07302.laplacianEigenspace`,
  `Papers.arxiv_2012_07302.closedEigenspace`,
  `Papers.arxiv_2012_07302.coclosedEigenspace`,
  `Papers.arxiv_2012_07302.card_laplacianEigenvalues_eq_finrank_eigenspace`
* `Papers.arxiv_2012_07302.spectralZeta`,
  `Papers.arxiv_2012_07302.spectralZeta_eq_finsum_eigenspace`,
  `Papers.arxiv_2012_07302.deriv_spectralZeta_zero`,
  `Papers.arxiv_2012_07302.logAnalyticTorsion`,
  `Papers.arxiv_2012_07302.analyticTorsion`
* `Papers.arxiv_2012_07302.log_metricReidemeisterTorsion_eq_logAnalyticTorsion`,
  `Papers.arxiv_2012_07302.metricReidemeisterTorsion_eq_analyticTorsion`
* `Papers.arxiv_2012_07302.mem_closedEigenspace_iff_of_ne_zero`,
  `Papers.arxiv_2012_07302.mem_coclosedEigenspace_iff_of_ne_zero`,
  `Papers.arxiv_2012_07302.laplacianEigenspace_eq_sup_of_ne_zero`,
  `Papers.arxiv_2012_07302.coclosedToClosedEquiv`,
  `Papers.arxiv_2012_07302.finsum_negOnePow_finrank_laplacianEigenspace_eq_zero`
* `Papers.arxiv_2012_07302.spectralZeta_of_bilinear_eigenpair`,
  `Papers.arxiv_2012_07302.logAnalyticTorsion_of_bilinear_eigenpair`

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 3.4: Definition 3.13, Theorem 3.14.
* `arXiv:2012.07302v1` (`Torsione.tex`), Section 4.4 & Section 5.4: Lemma 4.7, Lemma 4.8, Lemma
  4.9, spectral proof core of Theorem 4.8 and Theorem 5.7.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_07302

open CategoryTheory Module
open scoped InnerProductSpace

universe u v w

section ChainCast

/-- Linear identification `C.X m →ₗ[ℝ] C.X r` along an equality of chain degrees `h : m = r`. -/
def chainCast (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {m r : ℤ} (h : m = r) :
    C.X m →ₗ[ℝ] C.X r :=
  (CategoryTheory.eqToHom (congrArg C.X h)).hom

@[simp]
theorem chainCast_rfl (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (m : ℤ) (x : C.X m) :
    chainCast C rfl x = x := by
  simp [chainCast]

@[simp]
theorem chainCast_chainCast (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {m n r : ℤ}
    (h₁ : m = n) (h₂ : n = r) (x : C.X m) :
    chainCast C h₂ (chainCast C h₁ x) = chainCast C (h₁.trans h₂) x := by
  subst h₁ h₂
  simp

/-- `chainCast` preserves the inner product structure `ι`. -/
theorem inner_chainCast (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (ι : InnerStructure C)
    {m r : ℤ} (h : m = r) (x y : C.X m) :
    (ι r).inner (chainCast C h x) (chainCast C h y) = (ι m).inner x y := by
  subst h
  simp

/-- `chainCast` commutes with `hodgeLaplacian`. -/
theorem hodgeLaplacian_chainCast (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C)
    {m r : ℤ} (h : m = r) (x : C.X m) :
    hodgeLaplacian C ι r (chainCast C h x) = chainCast C h (hodgeLaplacian C ι m x) := by
  subst h
  simp

end ChainCast

section SpectrumAndZeta

private theorem eigenspace_eq_span_of_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E) (lam : κ → ℝ)
    (heig : ∀ k : κ, T (b k) = lam k • b k) (μ : ℝ) :
    Module.End.eigenspace T μ = Submodule.span ℝ (b '' {k : κ | lam k = μ}) := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun _ ⟨k, hk, hkb⟩ ↦ by
    subst hkb; rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, heig k, hk])
  rw [Module.End.mem_eigenspace_iff] at hx
  let s : Finset κ := Finset.univ.filter (fun k ↦ lam k = μ)
  have hsupp : ∀ k : κ, k ∉ s → b.repr x k = 0 := fun k hk ↦ by
    have hne : lam k ≠ μ := by simpa [s] using hk
    have h1 : ⟪b k, T x⟫_ℝ = μ * b.repr x k := by
      rw [hx, real_inner_smul_right, b.repr_apply_apply]
    have h2 : ⟪b k, T x⟫_ℝ = lam k * b.repr x k := by
      rw [← hT (b k) x, heig k, real_inner_smul_left, b.repr_apply_apply]
    exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hne)
  rw [← b.sum_repr x, ← Finset.sum_subset (Finset.subset_univ s)
    (fun k _ hk ↦ by rw [hsupp k hk, zero_smul])]
  exact sum_mem fun k hk ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, by simpa [s] using hk, rfl⟩)

private theorem finrank_eigenspace_eq_card_of_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E) (lam : κ → ℝ)
    (heig : ∀ k : κ, T (b k) = lam k • b k) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace T μ) =
      (Finset.univ.filter (fun k : κ ↦ lam k = μ)).card := by
  classical
  let s : Finset κ := Finset.univ.filter (fun k ↦ lam k = μ)
  have hspan : Module.End.eigenspace T μ = Submodule.span ℝ (Set.range fun x : ↥s ↦ b x.1) := by
    rw [eigenspace_eq_span_of_orthonormalBasis hT b lam heig μ]; congr 1; ext v; simp [s]
  have hli : LinearIndependent ℝ (fun x : ↥s ↦ b x.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

private theorem sum_eq_finsum_eigenspace_of_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E) (lam : κ → ℝ)
    (heig : ∀ k : κ, T (b k) = lam k • b k) (g : ℝ → ℝ) :
    (∑ k : κ, g (lam k)) =
      ∑ᶠ μ : ℝ, (Module.finrank ℝ (Module.End.eigenspace T μ) : ℝ) * g μ := by
  classical
  let M : Finset ℝ := Finset.univ.image lam
  rw [← Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_image_of_mem lam (Finset.mem_univ k))
    (fun k ↦ g (lam k))]
  have hsum_M : (∑ μ ∈ M, ∑ k ∈ Finset.univ.filter (fun k : κ ↦ lam k = μ), g (lam k)) =
      ∑ μ ∈ M, (Module.finrank ℝ (Module.End.eigenspace T μ) : ℝ) * g μ :=
    Finset.sum_congr rfl fun μ _ ↦ by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2],
        Finset.sum_const, nsmul_eq_mul,
        finrank_eigenspace_eq_card_of_orthonormalBasis hT b lam heig μ]
  rw [hsum_M]; symm; refine finsum_eq_sum_of_support_subset _ fun μ hμ ↦ ?_
  rw [Function.mem_support] at hμ; by_contra hμM
  have hempty : Finset.univ.filter (fun k : κ ↦ lam k = μ) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ hlk ↦
      hμM (hlk ▸ Finset.mem_image_of_mem lam (Finset.mem_univ k))
  exact hμ (by simp [finrank_eigenspace_eq_card_of_orthonormalBasis hT b lam heig μ, hempty])

variable (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
  (ι : InnerStructure C)

/-- Ordered spectrum of `hodgeLaplacian C ι p` on `C.X p`, indexed by
`Fin (Module.finrank ℝ (C.X p))`. -/
def laplacianEigenvalues (p : ℤ) : Fin (Module.finrank ℝ (C.X p)) → ℝ :=
  (isSymmetric_equippedHodgeLaplacian C ι p).eigenvalues
    (toEquippedLinearEquiv ι p).finrank_eq.symm

theorem laplacianEigenvalues_def (p : ℤ) :
    laplacianEigenvalues C ι p =
      (isSymmetric_equippedHodgeLaplacian C ι p).eigenvalues
        (toEquippedLinearEquiv ι p).finrank_eq.symm := by rfl

/-- All eigenvalues of the Hodge Laplacian `Δ_p` are nonnegative (`0 ≤ λ_k`). -/
theorem laplacianEigenvalues_nonneg (p : ℤ) (k : Fin (Module.finrank ℝ (C.X p))) :
    0 ≤ laplacianEigenvalues C ι p k := by
  let hn := (toEquippedLinearEquiv ι p).finrank_eq.symm
  let hSymm := isSymmetric_equippedHodgeLaplacian C ι p
  let v : EquippedTerm ι p := hSymm.eigenvectorBasis hn k
  have hv_inner : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (hSymm.eigenvectorBasis hn).orthonormal.1 k, one_pow]
  have hv_eig : (equippedHodgeLaplacian C ι p).toLinearMap v =
      (laplacianEigenvalues C ι p k) • v := by
    rw [laplacianEigenvalues_def]; exact hSymm.apply_eigenvectorBasis hn k
  have hinner_eq : ⟪(equippedHodgeLaplacian C ι p).toLinearMap v, v⟫_ℝ =
      laplacianEigenvalues C ι p k := by
    rw [hv_eig, real_inner_smul_left, hv_inner, mul_one]
  have hnonneg : 0 ≤ ⟪equippedHodgeLaplacian C ι p (EquippedTerm.ofChain v.toChain),
      EquippedTerm.ofChain v.toChain⟫_ℝ := by
    rw [← ofChain_hodgeLaplacian, inner_ofChain, inner_hodgeLaplacian_self]
    exact add_nonneg (inner_self_nonneg_core ι (p - 1) _) (inner_self_nonneg_core ι (p + 1) _)
  exact hinner_eq ▸ hnonneg

/-- The `μ`-eigenspace `E_p(μ) = {φ ∈ C.X p | Δ_p φ = μ • φ}` of `hodgeLaplacian C ι p`. -/
def laplacianEigenspace (p : ℤ) (μ : ℝ) : Submodule ℝ (C.X p) :=
  Module.End.eigenspace (hodgeLaplacian C ι p) μ

theorem laplacianEigenspace_def (p : ℤ) (μ : ℝ) :
    laplacianEigenspace C ι p μ = Module.End.eigenspace (hodgeLaplacian C ι p) μ := by rfl

@[simp]
theorem mem_laplacianEigenspace_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] {ι : InnerStructure C} {p : ℤ} {μ : ℝ} {φ : C.X p} :
    φ ∈ laplacianEigenspace C ι p μ ↔ hodgeLaplacian C ι p φ = μ • φ := by
  rw [laplacianEigenspace_def, Module.End.mem_eigenspace_iff]

/-- The `0`-eigenspace `E_p(0)` of `hodgeLaplacian C ι p` coincides with
`harmonicSubspace C ι p`. -/
@[simp]
theorem laplacianEigenspace_zero (p : ℤ) :
    laplacianEigenspace C ι p 0 = harmonicSubspace C ι p := by
  rw [laplacianEigenspace_def, Module.End.eigenspace_zero, harmonicSubspace_def]

/-- For `μ < 0`, the `μ`-eigenspace of `hodgeLaplacian C ι p` is trivial (`E_p(μ) = ⊥`). -/
theorem laplacianEigenspace_eq_bot_of_neg (p : ℤ) {μ : ℝ} (hμ : μ < 0) :
    laplacianEigenspace C ι p μ = ⊥ := by
  rw [eq_bot_iff]; intro φ hφ; rw [Submodule.mem_bot]
  have h1 := inner_hodgeLaplacian_self C ι p φ
  rw [mem_laplacianEigenspace_iff.mp hφ, inner_smul_left_core] at h1
  have hnn1 := inner_self_nonneg_core ι (p - 1) (boundaryMap C p φ)
  have hnn2 := inner_self_nonneg_core ι (p + 1) (coboundaryMap C ι p φ)
  have hnn_self := inner_self_nonneg_core ι p φ
  exact (inner_self_eq_zero_core ι p φ).mp (by nlinarith)

/-- The subspace `E_p'(μ) = {φ ∈ E_p(μ) | ∂_p φ = 0}` of closed `μ`-eigenvectors. -/
def closedEigenspace (p : ℤ) (μ : ℝ) : Submodule ℝ (C.X p) :=
  laplacianEigenspace C ι p μ ⊓ cyclesSubspace C p

theorem closedEigenspace_def (p : ℤ) (μ : ℝ) :
    closedEigenspace C ι p μ = laplacianEigenspace C ι p μ ⊓ cyclesSubspace C p := by rfl

@[simp]
theorem mem_closedEigenspace_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] {ι : InnerStructure C} {p : ℤ} {μ : ℝ} {φ : C.X p} :
    φ ∈ closedEigenspace C ι p μ ↔ hodgeLaplacian C ι p φ = μ • φ ∧ boundaryMap C p φ = 0 := by
  rw [closedEigenspace_def, Submodule.mem_inf, mem_laplacianEigenspace_iff, mem_cyclesSubspace_iff]

/-- The subspace `E_p''(μ) = {φ ∈ E_p(μ) | ∂_{p+1}* φ = 0}` of coclosed `μ`-eigenvectors. -/
def coclosedEigenspace (p : ℤ) (μ : ℝ) : Submodule ℝ (C.X p) :=
  laplacianEigenspace C ι p μ ⊓ LinearMap.ker (coboundaryMap C ι p)

theorem coclosedEigenspace_def (p : ℤ) (μ : ℝ) :
    coclosedEigenspace C ι p μ =
      laplacianEigenspace C ι p μ ⊓ LinearMap.ker (coboundaryMap C ι p) := by rfl

@[simp]
theorem mem_coclosedEigenspace_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] {ι : InnerStructure C} {p : ℤ} {μ : ℝ} {φ : C.X p} :
    φ ∈ coclosedEigenspace C ι p μ ↔
      hodgeLaplacian C ι p φ = μ • φ ∧ coboundaryMap C ι p φ = 0 := by
  rw [coclosedEigenspace_def, Submodule.mem_inf, mem_laplacianEigenspace_iff, LinearMap.mem_ker]

private theorem finrank_equipped_eigenspace_eq (p : ℤ) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (equippedHodgeLaplacian C ι p).toLinearMap μ) =
      Module.finrank ℝ (laplacianEigenspace C ι p μ) := by
  have hmap : (laplacianEigenspace C ι p μ).map (toEquippedLinearEquiv ι p).toLinearMap =
      Module.End.eigenspace (equippedHodgeLaplacian C ι p).toLinearMap μ := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, toEquippedLinearEquiv_apply,
      mem_laplacianEigenspace_iff, Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe]
    refine ⟨by rintro ⟨u, hu, rfl⟩; rw [← ofChain_hodgeLaplacian, hu, ofChain_smul],
      fun hx ↦ ⟨x.toChain, (toEquippedLinearEquiv ι p).injective (by
        rw [toEquippedLinearEquiv_apply, ofChain_hodgeLaplacian, toEquippedLinearEquiv_apply,
          ofChain_smul]; exact hx), rfl⟩⟩
  rw [← hmap]
  exact ((toEquippedLinearEquiv ι p).submoduleMap (laplacianEigenspace C ι p μ)).symm.finrank_eq

/-- Any `ι p`-orthonormal eigenfamily of `hodgeLaplacian C ι p` of size `finrank ℝ (C.X p)` computes
all spectral sums `∑ k, g (lam k) = ∑ᶠ μ, dim E_p(μ) * g μ`. -/
theorem sum_eq_finsum_laplacianEigenspace_of_orthonormal {p : ℤ} {κ : Type*} [Fintype κ]
    (hcard : Fintype.card κ = Module.finrank ℝ (C.X p))
    (v : κ → C.X p) (lam : κ → ℝ)
    (hv : Orthonormal ℝ (fun k ↦ (EquippedTerm.ofChain (v k) : EquippedTerm ι p)))
    (heig : ∀ k : κ, hodgeLaplacian C ι p (v k) = lam k • v k) (g : ℝ → ℝ) :
    (∑ k : κ, g (lam k)) =
      ∑ᶠ μ : ℝ, (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ) * g μ := by
  by_cases hκ : IsEmpty κ
  · have : Subsingleton (C.X p) := finrank_zero_iff.mp (hcard ▸ Fintype.card_eq_zero)
    have hzero : ∀ μ : ℝ, Module.finrank ℝ (laplacianEigenspace C ι p μ) = 0 := fun μ ↦
      Module.finrank_zero_of_subsingleton
    simp [hzero]
  · have : Nonempty κ := not_isEmpty_iff.mp hκ
    have hcard_eq : Fintype.card κ = Module.finrank ℝ (EquippedTerm ι p) :=
      hcard.trans (toEquippedLinearEquiv ι p).finrank_eq
    let B : Module.Basis κ ℝ (EquippedTerm ι p) :=
      basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard_eq
    have hB : ⇑B = fun k ↦ (EquippedTerm.ofChain (v k) : EquippedTerm ι p) :=
      coe_basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard_eq
    let b : OrthonormalBasis κ ℝ (EquippedTerm ι p) := B.toOrthonormalBasis (hB.symm ▸ hv)
    have heig_eq : ∀ k : κ, (equippedHodgeLaplacian C ι p).toLinearMap (b k) = lam k • b k :=
      fun k ↦ by
        rw [show b k = EquippedTerm.ofChain (v k) by rw [Module.Basis.coe_toOrthonormalBasis, hB]]
        change equippedHodgeLaplacian C ι p (EquippedTerm.ofChain (v k)) =
          lam k • EquippedTerm.ofChain (v k)
        rw [← ofChain_hodgeLaplacian, heig k, ofChain_smul]
    rw [sum_eq_finsum_eigenspace_of_orthonormalBasis
      (isSymmetric_equippedHodgeLaplacian C ι p) b lam heig_eq g]
    simp_rw [finrank_equipped_eigenspace_eq]

/-- Multiplicity of `μ` in `laplacianEigenvalues C ι p` equals `dim E_p(μ)`. -/
theorem card_laplacianEigenvalues_eq_finrank_eigenspace (p : ℤ) (μ : ℝ) :
    (Finset.univ.filter (fun k ↦ laplacianEigenvalues C ι p k = μ)).card =
      Module.finrank ℝ (laplacianEigenspace C ι p μ) := by
  let hn := (toEquippedLinearEquiv ι p).finrank_eq.symm
  let hSymm := isSymmetric_equippedHodgeLaplacian C ι p
  rw [← finrank_equipped_eigenspace_eq C ι p μ, laplacianEigenvalues_def]
  exact (finrank_eigenspace_eq_card_of_orthonormalBasis hSymm (hSymm.eigenvectorBasis hn)
    (hSymm.eigenvalues hn) (hSymm.apply_eigenvectorBasis hn) μ).symm

/-- Spectral sum over `laplacianEigenvalues C ι p` equals the multiplicity-weighted `finsum` over
`laplacianEigenspace C ι p μ`. -/
theorem sum_laplacianEigenvalues_eq_finsum_eigenspace (p : ℤ) (g : ℝ → ℝ) :
    (∑ k : Fin (Module.finrank ℝ (C.X p)), g (laplacianEigenvalues C ι p k)) =
      ∑ᶠ μ : ℝ, (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ) * g μ := by
  let hn := (toEquippedLinearEquiv ι p).finrank_eq.symm
  let hSymm := isSymmetric_equippedHodgeLaplacian C ι p
  rw [laplacianEigenvalues_def, sum_eq_finsum_eigenspace_of_orthonormalBasis hSymm
    (hSymm.eigenvectorBasis hn) (hSymm.eigenvalues hn) (hSymm.apply_eigenvectorBasis hn) g]
  simp_rw [finrank_equipped_eigenspace_eq]

/-- Spectral zeta function `ζ_p(s) = ∑_{λ_k > 0} λ_k^{-s}` of `hodgeLaplacian C ι p`. -/
def spectralZeta (p : ℤ) (s : ℝ) : ℝ :=
  ∑ k : Fin (Module.finrank ℝ (C.X p)),
    if 0 < laplacianEigenvalues C ι p k then (laplacianEigenvalues C ι p k) ^ (-s) else 0

theorem spectralZeta_def (p : ℤ) :
    spectralZeta C ι p = fun s : ℝ ↦
      ∑ k : Fin (Module.finrank ℝ (C.X p)),
        if 0 < laplacianEigenvalues C ι p k then
          (laplacianEigenvalues C ι p k) ^ (-s) else 0 := by rfl

@[simp]
theorem spectralZeta_apply (p : ℤ) (s : ℝ) :
    spectralZeta C ι p s =
      ∑ k : Fin (Module.finrank ℝ (C.X p)),
        if 0 < laplacianEigenvalues C ι p k then
          (laplacianEigenvalues C ι p k) ^ (-s) else 0 := by rfl

/-- Intrinsic eigenspace representation `ζ_p(s) = ∑_{μ > 0} dim E_p(μ) * μ^{-s}`. -/
theorem spectralZeta_eq_finsum_eigenspace (p : ℤ) (s : ℝ) :
    spectralZeta C ι p s =
      ∑ᶠ μ : ℝ, if 0 < μ then (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ) * μ ^ (-s)
        else 0 := by
  rw [spectralZeta_apply,
    sum_laplacianEigenvalues_eq_finsum_eigenspace C ι p (fun μ ↦ if 0 < μ then μ ^ (-s) else 0)]
  exact finsum_congr fun μ ↦ by split_ifs <;> ring

/-- Vanishing of `spectralZeta C ι p` when `Module.finrank ℝ (C.X p) = 0`. -/
theorem spectralZeta_eq_zero_of_finrank_eq_zero {p : ℤ}
    (h0 : Module.finrank ℝ (C.X p) = 0) :
    spectralZeta C ι p = 0 := by
  ext s; rw [spectralZeta_apply, Pi.zero_apply]
  have : IsEmpty (Fin (Module.finrank ℝ (C.X p))) := by rw [h0]; infer_instance
  simp

/-- Pointwise derivative `HasDerivAt` of `spectralZeta C ι p` at any `s : ℝ`. -/
theorem hasDerivAt_spectralZeta (p : ℤ) (s : ℝ) :
    HasDerivAt (spectralZeta C ι p)
      (- ∑ k : Fin (Module.finrank ℝ (C.X p)),
          if 0 < laplacianEigenvalues C ι p k then
            Real.log (laplacianEigenvalues C ι p k) * (laplacianEigenvalues C ι p k) ^ (-s)
          else 0) s := by
  rw [spectralZeta_def, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  by_cases hk : 0 < laplacianEigenvalues C ι p k
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    exact (((Real.hasStrictDerivAt_const_rpow hk (-s)).hasDerivAt.comp s
      (hasDerivAt_neg s)).congr_deriv (by ring) :
        HasDerivAt (fun x : ℝ ↦ (laplacianEigenvalues C ι p k) ^ (-x))
          (-(Real.log (laplacianEigenvalues C ι p k) * (laplacianEigenvalues C ι p k) ^ (-s))) s)
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hk, neg_zero]
    exact hasDerivAt_const s 0

/-- Smooth differentiability of `spectralZeta C ι p` on `ℝ`. -/
theorem differentiable_spectralZeta (p : ℤ) :
    Differentiable ℝ (spectralZeta C ι p) :=
  fun s ↦ (hasDerivAt_spectralZeta C ι p s).differentiableAt

/-- Derivative formula `ζ_p'(s) = - ∑_{λ_k > 0} (log λ_k) λ_k^{-s}` for all `s : ℝ`. -/
theorem deriv_spectralZeta (p : ℤ) (s : ℝ) :
    deriv (spectralZeta C ι p) s =
      - ∑ k : Fin (Module.finrank ℝ (C.X p)),
          if 0 < laplacianEigenvalues C ι p k then
            Real.log (laplacianEigenvalues C ι p k) * (laplacianEigenvalues C ι p k) ^ (-s)
          else 0 :=
  (hasDerivAt_spectralZeta C ι p s).deriv

/-- Derivative at zero `ζ_p'(0) = - ∑_{λ_k > 0} log λ_k`. -/
theorem deriv_spectralZeta_zero (p : ℤ) :
    deriv (spectralZeta C ι p) 0 =
      - ∑ k : Fin (Module.finrank ℝ (C.X p)),
          if 0 < laplacianEigenvalues C ι p k then
            Real.log (laplacianEigenvalues C ι p k)
          else 0 := by
  rw [deriv_spectralZeta, neg_zero]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp

/-- Intrinsic eigenspace formula `ζ_p'(0) = - ∑_{μ > 0} dim E_p(μ) * log μ`. -/
theorem deriv_spectralZeta_zero_eq_finsum_eigenspace (p : ℤ) :
    deriv (spectralZeta C ι p) 0 =
      - ∑ᶠ μ : ℝ,
          if 0 < μ then (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ) * Real.log μ
          else 0 := by
  rw [deriv_spectralZeta_zero, sum_laplacianEigenvalues_eq_finsum_eigenspace C ι p
    (fun μ ↦ if 0 < μ then Real.log μ else 0)]
  congr 1; exact finsum_congr fun μ ↦ by split_ifs <;> ring

/-- Vanishing of `deriv (spectralZeta C ι p) 0` when `Module.finrank ℝ (C.X p) = 0`. -/
theorem deriv_spectralZeta_zero_of_finrank_eq_zero {p : ℤ}
    (h0 : Module.finrank ℝ (C.X p) = 0) :
    deriv (spectralZeta C ι p) 0 = 0 := by
  rw [spectralZeta_eq_zero_of_finrank_eq_zero C ι h0]; exact deriv_const (0 : ℝ) (0 : ℝ)

/-- Logarithm of the analytic torsion `log T(C, ι) = (1/2) ∑_p (-1)^p p ζ_p'(0)`. -/
def logAnalyticTorsion : ℝ :=
  (1 / 2 : ℝ) * ∑ᶠ p : ℤ, (-1 : ℝ) ^ p * (p : ℝ) * deriv (spectralZeta C ι p) 0

theorem logAnalyticTorsion_def :
    logAnalyticTorsion C ι =
      (1 / 2 : ℝ) * ∑ᶠ p : ℤ, (-1 : ℝ) ^ p * (p : ℝ) * deriv (spectralZeta C ι p) 0 := by rfl

/-- Analytic torsion `T(C, ι) = exp(logAnalyticTorsion C ι)` of `(C, ι)`. -/
def analyticTorsion : ℝ := Real.exp (logAnalyticTorsion C ι)

theorem analyticTorsion_def :
    analyticTorsion C ι = Real.exp (logAnalyticTorsion C ι) := by rfl

/-- Strict positivity `0 < T(C, ι)` of analytic torsion. -/
theorem analyticTorsion_pos : 0 < analyticTorsion C ι := by
  rw [analyticTorsion_def]; exact Real.exp_pos _

@[simp]
theorem log_analyticTorsion :
    Real.log (analyticTorsion C ι) = logAnalyticTorsion C ι := by
  rw [analyticTorsion_def, Real.log_exp]

/-- Finite-sum expansion of `logAnalyticTorsion C ι` over any `S : Finset ℤ` containing
`GradedObject.finrankSupport C.X`. -/
theorem logAnalyticTorsion_eq_sum_of_finrankSupport_subset (S : Finset ℤ)
    (hS : GradedObject.finrankSupport C.X ⊆ S) :
    logAnalyticTorsion C ι =
      (1 / 2 : ℝ) * ∑ p ∈ S, (-1 : ℝ) ^ p * (p : ℝ) * deriv (spectralZeta C ι p) 0 := by
  rw [logAnalyticTorsion_def]; congr 1
  refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
  rw [Function.mem_support] at hp; by_contra hpS
  exact hp (by
    rw [deriv_spectralZeta_zero_of_finrank_eq_zero C ι
      ((GradedObject.finrankSupport_subset_iff C.X S).mp hS p hpS), mul_zero])

/-- Closed-interval expansion of `logAnalyticTorsion C ι` over `Finset.Icc a b`. -/
theorem logAnalyticTorsion_eq_sum_Icc (a b : ℤ)
    (h : ∀ p : ℤ, p < a ∨ b < p → Module.finrank ℝ (C.X p) = 0) :
    logAnalyticTorsion C ι =
      (1 / 2 : ℝ) *
        ∑ p ∈ Finset.Icc a b, (-1 : ℝ) ^ p * (p : ℝ) * deriv (spectralZeta C ι p) 0 :=
  logAnalyticTorsion_eq_sum_of_finrankSupport_subset C ι (Finset.Icc a b) (by
    rw [GradedObject.finrankSupport_subset_iff]
    exact fun p hp ↦
      h p (by simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hp; exact hp))

/-- Standard `[0, N]` expansion of `logAnalyticTorsion C ι` for nonnegatively graded complexes
supported in `[0, N]`. -/
theorem logAnalyticTorsion_eq_sum_range (N : ℕ)
    (h : ∀ p : ℤ, p < 0 ∨ (N : ℤ) < p → Module.finrank ℝ (C.X p) = 0) :
    logAnalyticTorsion C ι =
      (1 / 2 : ℝ) *
        ∑ p ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ p * (p : ℝ) * deriv (spectralZeta C ι (p : ℤ)) 0 := by
  rw [logAnalyticTorsion_eq_sum_Icc C ι 0 N h]; congr 1
  have hmap : Finset.Icc (0 : ℤ) (N : ℤ) =
      (Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨h0, hN⟩ ↦ ⟨x.toNat, by omega, Int.toNat_of_nonneg h0⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩; omega
  rw [hmap, Finset.sum_map]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [zpow_natCast]

end SpectrumAndZeta

section RaySingerEquivalence

/-- On `boundariesSubspace C p`, the Hodge Laplacian reduces to `∂_{p+1} ∘ ∂_{p+1}*`. -/
theorem hodgeLaplacian_apply_of_mem_boundariesSubspace (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (p : ℤ) {u : C.X p}
    (hu : u ∈ boundariesSubspace C p) :
    hodgeLaplacian C ι p u = (C.d (p + 1) p).hom (coboundaryMap C ι p u) := by
  obtain ⟨v, rfl⟩ := mem_boundariesSubspace_iff.mp hu
  rw [hodgeLaplacian_apply, boundaryMap_incoming_apply, map_zero, zero_add]

/-- `hodgeLaplacian C ι p` preserves `boundariesSubspace C p`. -/
theorem hodgeLaplacian_mem_boundariesSubspace (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (p : ℤ) {u : C.X p}
    (hu : u ∈ boundariesSubspace C p) :
    hodgeLaplacian C ι p u ∈ boundariesSubspace C p := by
  rw [hodgeLaplacian_apply_of_mem_boundariesSubspace C ι p hu]
  exact mem_boundariesSubspace_iff.mpr ⟨coboundaryMap C ι p u, rfl⟩

private def boundarySubspaceEquipped (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    (ι : InnerStructure C) (p : ℤ) : Submodule ℝ (EquippedTerm ι p) :=
  (boundariesSubspace C p).map (toEquippedLinearEquiv ι p).toLinearMap

private def boundaryLaplacian (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (p : ℤ) :
    ↥(boundarySubspaceEquipped C ι p) →ₗ[ℝ] ↥(boundarySubspaceEquipped C ι p) where
  toFun x := ⟨equippedHodgeLaplacian C ι p x.1, by
    obtain ⟨u, hu, hux⟩ := Submodule.mem_map.mp x.2
    have hux' : (EquippedTerm.ofChain u : EquippedTerm ι p) = x.1 := hux
    refine Submodule.mem_map.mpr ⟨hodgeLaplacian C ι p u,
      hodgeLaplacian_mem_boundariesSubspace C ι p hu, ?_⟩
    change (EquippedTerm.ofChain (hodgeLaplacian C ι p u) : EquippedTerm ι p) =
      equippedHodgeLaplacian C ι p x.1
    rw [ofChain_hodgeLaplacian, hux']⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private theorem isSymmetric_boundaryLaplacian (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (p : ℤ) :
    (boundaryLaplacian C ι p).IsSymmetric := fun x y ↦
  isSymmetric_equippedHodgeLaplacian C ι p x.1 y.1

private theorem inner_chainCast_dAdjoint {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C)
    {p q : ℤ} (hq : q = p) (z : C.X p) (u : C.X (p - 1)) :
    (ι p).inner z (chainCast C hq (dAdjoint C ι q (p - 1) u)) =
      (ι (p - 1)).inner (boundaryMap C p z) u := by
  subst q
  rw [chainCast_rfl, inner_comm_core ι p, inner_dAdjoint_left, boundaryMap_apply,
    inner_comm_core ι (p - 1)]

private theorem orthonormal_append {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℕ} {f : Fin a → E} {g : Fin b → E}
    (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g)
    (hfg : ∀ i j, ⟪f i, g j⟫_ℝ = 0) :
    Orthonormal ℝ (Fin.append f g) := by
  rw [orthonormal_iff_ite]; intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simpa [Fin.append_left] using orthonormal_iff_ite.mp hf _ _
  · simp only [Fin.append_left, Fin.append_right, hfg]; symm; rw [ite_eq_right_iff]
    exact fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
  · simp only [Fin.append_right, Fin.append_left, real_inner_comm, hfg]; symm; rw [ite_eq_right_iff]
    exact fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
  · simpa [Fin.append_right] using orthonormal_iff_ite.mp hg _ _

private theorem orthonormal_comp_cast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℕ} (h : a = b) {f : Fin b → E} (hf : Orthonormal ℝ f) :
    Orthonormal ℝ (f ∘ Fin.cast h) := by
  subst h; exact hf

/-- Logarithmic Ray–Singer equivalence (`Torsione.tex`, Theorem 3.14): for any bounded
finite-dimensional real chain complex `C` with inner product structure `ι`,
`log τ(C, ι) = log T(C, ι)`. -/
theorem log_metricReidemeisterTorsion_eq_logAnalyticTorsion
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (hC : HasBoundedSupport C) (ι : InnerStructure C) :
    Real.log (metricReidemeisterTorsion C ι) = logAnalyticTorsion C ι := by
  classical
  let nB : ℤ → ℕ := fun p ↦ Module.finrank ℝ (boundariesSubspace C p)
  let m : ℤ → ℕ := fun p ↦ Module.finrank ℝ (C.homology p)
  let hfinB : ∀ p : ℤ, Module.finrank ℝ ↥(boundarySubspaceEquipped C ι p) = nB p := fun p ↦
    ((toEquippedLinearEquiv ι p).submoduleMap (boundariesSubspace C p)).symm.finrank_eq
  let eB : ∀ p : ℤ, OrthonormalBasis (Fin (nB p)) ℝ ↥(boundarySubspaceEquipped C ι p) :=
    fun p ↦ (isSymmetric_boundaryLaplacian C ι p).eigenvectorBasis (hfinB p)
  let β : ∀ p : ℤ, Fin (nB p) → ℝ :=
    fun p ↦ (isSymmetric_boundaryLaplacian C ι p).eigenvalues (hfinB p)
  let b : ∀ p : ℤ, Module.Basis (Fin (nB p)) ℝ (boundariesSubspace C p) := fun p ↦
    (eB p).toBasis.map ((toEquippedLinearEquiv ι p).submoduleMap (boundariesSubspace C p)).symm
  let bR : ∀ p : ℤ, Module.Basis (Fin (nB p)) ℝ (LinearMap.range (C.d (p + 1) p).hom) :=
    fun p ↦ (b p).map (LinearEquiv.ofEq _ _ (boundariesSubspace_def C p))
  have hb_on : ∀ p : ℤ,
      Orthonormal ℝ (fun k ↦ (EquippedTerm.ofChain (b p k).1 : EquippedTerm ι p)) := fun p ↦
    (boundarySubspaceEquipped C ι p).subtypeₗᵢ.orthonormal_comp_iff.mpr (eB p).orthonormal
  have hb_eig : ∀ (p : ℤ) (k : Fin (nB p)),
      hodgeLaplacian C ι p (b p k).1 = β p k • (b p k).1 := fun p k ↦ by
    apply (toEquippedLinearEquiv ι p).injective
    rw [toEquippedLinearEquiv_apply, toEquippedLinearEquiv_apply, ofChain_hodgeLaplacian,
      ofChain_smul]
    exact congrArg Subtype.val ((isSymmetric_boundaryLaplacian C ι p).apply_eigenvectorBasis
      (hfinB p) k)
  have hd_coboundary : ∀ (p : ℤ) (k : Fin (nB p)),
      (C.d (p + 1) p).hom (coboundaryMap C ι p (b p k).1) = β p k • (b p k).1 := fun p k ↦ by
    rw [← hodgeLaplacian_apply_of_mem_boundariesSubspace C ι p (b p k).2]; exact hb_eig p k
  have hβ_pos : ∀ (p : ℤ) (k : Fin (nB p)), 0 < β p k := fun p k ↦ by
    have hnorm : (ι p).inner (b p k).1 (b p k).1 = 1 := by
      rw [← norm_ofChain_sq, (hb_on p).1 k, one_pow]
    have h0 : 0 ≤ β p k := by
      have hself := inner_hodgeLaplacian_self C ι p (b p k).1
      rw [hb_eig, inner_smul_left_core, hnorm, mul_one] at hself
      linarith [inner_self_nonneg_core ι (p - 1) (boundaryMap C p (b p k).1),
        inner_self_nonneg_core ι (p + 1) (coboundaryMap C ι p (b p k).1)]
    refine lt_of_le_of_ne h0 fun h ↦ ?_
    have hharm : (b p k).1 ∈ harmonicSubspace C ι p := by
      rw [harmonicSubspace_def, LinearMap.mem_ker, hb_eig, ← h, zero_smul]
    have hzero := Submodule.disjoint_def.mp
      (areOrthogonal_boundaries_harmonic C ι p).disjoint _ (b p k).2 hharm
    rw [hzero, inner_zero_left_core] at hnorm; norm_num at hnorm
  let s : ∀ j : ℤ, Fin (nB j) → C.X (j + 1) := fun j k ↦
    (β j k)⁻¹ • coboundaryMap C ι j (b j k).1
  have hs : ∀ (j : ℤ) (k : Fin (nB j)), (C.d (j + 1) j).hom (s j k) = (bR j k).1 := fun j k ↦ by
    change (C.d (j + 1) j).hom (s j k) = (b j k).1
    simp only [s, map_smul, hd_coboundary, smul_smul, inv_mul_cancel₀ (hβ_pos j k).ne', one_smul]
  have hLap_s : ∀ (j : ℤ) (k : Fin (nB j)),
      hodgeLaplacian C ι (j + 1) (s j k) = β j k • s j k := fun j k ↦ by
    rw [hodgeLaplacian_apply]
    simp only [s, map_smul, coboundaryMap_coboundaryMap_apply, smul_zero, map_zero, add_zero,
      boundaryAdjoint_boundaryMap_succ, hd_coboundary, smul_smul,
      inv_mul_cancel₀ (hβ_pos j k).ne', one_smul]
    rw [mul_inv_cancel₀ (hβ_pos j k).ne', one_smul]
  have hinner_s : ∀ (j : ℤ) (k₁ k₂ : Fin (nB j)),
      (ι (j + 1)).inner (s j k₁) (s j k₂) = if k₁ = k₂ then (β j k₁)⁻¹ else 0 := fun j k₁ k₂ ↦ by
    have h1 := orthonormal_iff_ite.mp (hb_on j) k₁ k₂
    rw [inner_ofChain] at h1
    simp only [s, inner_smul_left_core, inner_smul_right_core, inner_coboundaryMap_left,
      hd_coboundary, h1]
    split_ifs with hk
    · subst hk; rw [mul_one, inv_mul_cancel₀ (hβ_pos j k₁).ne', mul_one]
    · ring
  let sNorm : ∀ p : ℤ, Fin (nB (p - 1)) → C.X p := fun p k ↦
    chainCast C (sub_add_cancel p 1) (Real.sqrt (β (p - 1) k) • s (p - 1) k)
  have hsNorm_succ : ∀ (j : ℤ) (k : Fin (nB j)),
      sNorm (j + 1) (Fin.cast (congrArg nB (add_sub_cancel_right j 1).symm) k) =
        Real.sqrt (β j k) • s j k := fun j k ↦ by
    have hgen : ∀ (m : ℤ) (hm : m = j) (h : m + 1 = j + 1),
        chainCast C h (Real.sqrt (β m (Fin.cast (congrArg nB hm.symm) k)) •
          s m (Fin.cast (congrArg nB hm.symm) k)) = Real.sqrt (β j k) • s j k := by
      intro m hm h; subst hm; simp
    exact hgen (j + 1 - 1) (add_sub_cancel_right j 1) (sub_add_cancel (j + 1) 1)
  have hsNorm_on : ∀ p : ℤ,
      Orthonormal ℝ (fun k ↦ (EquippedTerm.ofChain (sNorm p k) : EquippedTerm ι p)) := fun p ↦ by
    rw [orthonormal_iff_ite]; intro k₁ k₂
    rw [inner_ofChain, inner_chainCast, inner_smul_left_core, inner_smul_right_core, hinner_s]
    split_ifs with hk
    · subst hk
      rw [← mul_assoc, Real.mul_self_sqrt (hβ_pos (p - 1) k₁).le,
        mul_inv_cancel₀ (hβ_pos (p - 1) k₁).ne']
    · ring
  have hsNorm_eig : ∀ (p : ℤ) (k : Fin (nB (p - 1))),
      hodgeLaplacian C ι p (sNorm p k) = β (p - 1) k • sNorm p k := fun p k ↦ by
    dsimp only [sNorm]
    rw [hodgeLaplacian_chainCast, map_smul, hLap_s, map_smul, map_smul, smul_comm, ← map_smul]
  let h := orthonormalHomologyBasis C ι
  have hh : IsOrthonormalHomologyBasis C ι h :=
    isOrthonormalHomologyBasis_orthonormalHomologyBasis C ι
  let hHarm : ∀ p : ℤ, Fin (m p) → harmonicSubspace C ι p := fun p k ↦
    (harmonicHomologyEquiv C ι p).symm (h p k)
  have hhHarm_on : ∀ p : ℤ,
      Orthonormal ℝ (fun k ↦ (EquippedTerm.ofChain (hHarm p k).1 : EquippedTerm ι p)) :=
    isOrthonormalHomologyBasis_iff.mp hh
  let y : ∀ p : ℤ, Fin (m p) → C.cycles p := fun p k ↦ harmonicToCycles C ι p (hHarm p k)
  have hy : ∀ (p : ℤ) (k : Fin (m p)), C.homologyπ p (y p k) = h p k := fun p k ↦ by
    dsimp only [y]; rw [← harmonicHomologyEquiv_apply, LinearEquiv.apply_symm_apply]
  have hfin : ∀ p : ℤ, Module.finrank ℝ (C.X p) = nB p + m p + nB (p - 1) :=
    finrank_X_eq_boundaries_add_homology_add_prev C
  let vE : ∀ p : ℤ, Fin (nB p + m p + nB (p - 1)) → EquippedTerm ι p := fun p ↦
    Fin.append (Fin.append (fun k ↦ EquippedTerm.ofChain (b p k).1)
      (fun k ↦ EquippedTerm.ofChain (hHarm p k).1)) (fun k ↦ EquippedTerm.ofChain (sNorm p k))
  have hvE_on : ∀ p : ℤ, Orthonormal ℝ (vE p) := fun p ↦
    orthonormal_append (orthonormal_append (hb_on p) (hhHarm_on p) fun i j ↦
      (areOrthogonal_def ι _ _).mp (areOrthogonal_boundaries_harmonic C ι p) _
        (b p i).2 _ (hHarm p j).2) (hsNorm_on p) fun i j ↦ by
      have hcyc : (Fin.append (fun k ↦ (EquippedTerm.ofChain (b p k).1 : EquippedTerm ι p))
          (fun k ↦ (EquippedTerm.ofChain (hHarm p k).1 : EquippedTerm ι p)) i).toChain ∈
          cyclesSubspace C p := by
        induction i using Fin.addCases with
        | left i =>
          simp only [Fin.append_left, toChain_ofChain]
          exact boundariesSubspace_le_cyclesSubspace C p (b p i).2
        | right i =>
          simp only [Fin.append_right, toChain_ofChain]
          exact harmonicSubspace_le_cyclesSubspace C ι p (hHarm p i).2
      rw [← ofChain_toChain (Fin.append _ _ i), inner_ofChain]
      simp only [sNorm, s, smul_smul, inner_smul_right_core, map_smul, coboundaryMap_def]
      rw [inner_chainCast_dAdjoint ι (sub_add_cancel p 1) _ (b (p - 1) j).1,
        mem_cyclesSubspace_iff.mp hcyc, inner_zero_left_core, mul_zero]
  let ω : ∀ p : ℤ, Module.Basis (Fin (Module.finrank ℝ (C.X p))) ℝ (C.X p) := fun p ↦
    (basisOfLinearIndependentOfCardEqFinrank' (vE p ∘ Fin.cast (hfin p))
      (orthonormal_comp_cast (hfin p) (hvE_on p)).linearIndependent
      (by simp [(toEquippedLinearEquiv ι p).finrank_eq])).map
      (toEquippedLinearEquiv ι p).symm
  have hω_apply : ∀ (p : ℤ) (k : Fin (Module.finrank ℝ (C.X p))),
      ω p k = (vE p (Fin.cast (hfin p) k)).toChain := fun p k ↦ by
    simp only [ω, Module.Basis.map_apply, coe_basisOfLinearIndependentOfCardEqFinrank',
      Function.comp_apply, toEquippedLinearEquiv_symm_apply]
  have hω : IsOrthonormalChainBasis C ι ω := by
    rw [isOrthonormalChainBasis_iff]; intro p
    have h_eq : (fun k ↦ (EquippedTerm.ofChain (ω p k) : EquippedTerm ι p)) =
        vE p ∘ Fin.cast (hfin p) := funext fun k ↦ by
      rw [hω_apply, ofChain_toChain]; rfl
    rw [h_eq]; exact orthonormal_comp_cast (hfin p) (hvE_on p)
  let lam : ∀ p : ℤ, Fin (Module.finrank ℝ (C.X p)) → ℝ := fun p ↦
    Fin.append (Fin.append (β p) (fun _ ↦ 0)) (β (p - 1)) ∘ Fin.cast (hfin p)
  have hω_eig : ∀ (p : ℤ) (k : Fin (Module.finrank ℝ (C.X p))),
      hodgeLaplacian C ι p (ω p k) = lam p k • ω p k := fun p k ↦ by
    rw [hω_apply]; dsimp only [vE, lam, Function.comp_apply]
    induction Fin.cast (hfin p) k using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simp [Fin.append_left, hb_eig]
      | right i =>
        simp only [Fin.append_left, Fin.append_right, toChain_ofChain, zero_smul]
        exact LinearMap.mem_ker.mp ((harmonicSubspace_def C ι p) ▸ (hHarm p i).2)
    | right i => simp [Fin.append_right, hsNorm_eig]
  let L : ℤ → ℝ := fun p ↦ ∑ k : Fin (nB p), Real.log (β p k)
  have hzeta_p : ∀ p : ℤ, deriv (spectralZeta C ι p) 0 = -(L p + L (p - 1)) := fun p ↦ by
    rw [deriv_spectralZeta_zero_eq_finsum_eigenspace]
    have hsplit : (∑ᶠ μ : ℝ, if 0 < μ then
        (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ) * Real.log μ else 0) =
        ∑ᶠ μ : ℝ, (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ) *
          (if 0 < μ then Real.log μ else 0) :=
      finsum_congr fun μ ↦ by split_ifs <;> ring
    rw [hsplit, ← sum_eq_finsum_laplacianEigenspace_of_orthonormal C ι (Fintype.card_fin _)
      (ω p) (lam p) ((isOrthonormalChainBasis_iff.mp hω) p) (hω_eig p)
      (fun μ ↦ if 0 < μ then Real.log μ else 0)]
    congr 1
    rw [← (finCongr (hfin p)).symm.sum_comp]
    simp only [lam, Function.comp_apply, finCongr_symm, finCongr_apply, Fin.cast_cast,
      Fin.cast_refl, id_eq, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      lt_self_iff_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hβ_pos p k) h
    · refine Finset.sum_congr rfl fun k _ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (hβ_pos (p - 1) k) h
  have hbracket : ∀ j : ℤ,
      Real.log |C.torsionBracketWithHomology ω (bR (j + 1)) (h (j + 1)) (y (j + 1))
        (hy (j + 1)) (bR j) (s j) (hs j)| = -(1 / 2 : ℝ) * L j := fun j ↦ by
    have hn_j : Module.finrank ℝ (C.X (j + 1)) = nB (j + 1) + m (j + 1) + nB j := by
      simpa [add_sub_cancel_right] using hfin (j + 1)
    let uβ : Fin (nB j) → ℝˣ := fun k ↦
      Units.mk0 (Real.sqrt (β j k))⁻¹ (inv_ne_zero (Real.sqrt_pos.mpr (hβ_pos j k)).ne')
    let w : Fin (Module.finrank ℝ (C.X (j + 1))) → ℝˣ :=
      Fin.append (Fin.append (fun _ ↦ (1 : ℝˣ)) (fun _ ↦ (1 : ℝˣ))) uβ ∘ Fin.cast hn_j
    have hsmul_eq :
        (Fin.append (Fin.append (fun k ↦ (bR (j + 1) k : C.X (j + 1)))
          (fun k ↦ C.iCycles (j + 1) (y (j + 1) k))) (s j) ∘ Fin.cast hn_j) =
          ⇑((ω (j + 1)).unitsSMul w) := by
      ext i; obtain ⟨i, rfl⟩ := (finCongr hn_j.symm).surjective i
      rw [Module.Basis.unitsSMul_apply, hω_apply]
      dsimp only [Function.comp_apply, w, vE]
      rw [finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
      induction i using Fin.addCases with
      | left i₁ =>
        induction i₁ using Fin.addCases with
        | left k =>
          have hc : Fin.cast (hfin (j + 1)) (Fin.cast hn_j.symm
              (Fin.castAdd (nB j) (Fin.castAdd (m (j + 1)) k))) =
              Fin.castAdd (nB (j + 1 - 1)) (Fin.castAdd (m (j + 1)) k) := Fin.ext rfl
          rw [hc]; simp [bR]
        | right k =>
          have hc : Fin.cast (hfin (j + 1)) (Fin.cast hn_j.symm
              (Fin.castAdd (nB j) (Fin.natAdd (nB (j + 1)) k))) =
              Fin.castAdd (nB (j + 1 - 1)) (Fin.natAdd (nB (j + 1)) k) := Fin.ext rfl
          rw [hc]; simp [y]
      | right k =>
        have hc : Fin.cast (hfin (j + 1)) (Fin.cast hn_j.symm
            (Fin.natAdd (nB (j + 1) + m (j + 1)) k)) =
            Fin.natAdd (nB (j + 1) + m (j + 1))
              (Fin.cast (congrArg nB (add_sub_cancel_right j 1).symm) k) := Fin.ext rfl
        rw [hc, Fin.append_right, Fin.append_right, Fin.append_right, toChain_ofChain,
          hsNorm_succ, Units.smul_def]
        simp [uβ, (Real.sqrt_pos.mpr (hβ_pos j k)).ne']
    rw [HomologicalComplex.torsionBracketWithHomology_eq_det_append ω (bR (j + 1)) (h (j + 1))
      (y (j + 1)) (hy (j + 1)) (bR j) (s j) (hs j) hn_j, hsmul_eq,
      Module.Basis.det_unitsSMul_self]
    have hprod_eq : (∏ i, (w i : ℝ)) = ∏ k : Fin (nB j), (Real.sqrt (β j k))⁻¹ := by
      rw [← (finCongr hn_j).symm.prod_comp]
      simp only [w, Function.comp_apply, finCongr_symm, finCongr_apply, Fin.cast_cast,
        Fin.cast_refl, id_eq, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Units.val_one,
        Finset.prod_const_one, one_mul, uβ, Units.val_mk0]
    have hpos_prod : 0 < ∏ k : Fin (nB j), (Real.sqrt (β j k))⁻¹ :=
      Finset.prod_pos fun k _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hβ_pos j k))
    rw [hprod_eq, abs_of_pos hpos_prod,
      Real.log_prod (fun k _ ↦ (inv_pos.mpr (Real.sqrt_pos.mpr (hβ_pos j k))).ne')]
    simp only [Real.log_inv, Real.log_sqrt (hβ_pos j _).le, L, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← metricReidemeisterTorsion_eq_of_orthonormal C ι ω h hω hh,
    log_reidemeisterTorsion_eq_finsum C ω h (hasBoundedSupport_iff.mp hC) bR y hy s hs,
    logAnalyticTorsion_def]
  simp_rw [hbracket, hzeta_p]
  have hL_supp : Function.HasFiniteSupport L := (hasBoundedSupport_iff.mp hC).subset fun p hp ↦ by
    contrapose hp
    have hX0 : Module.finrank ℝ (C.X p) = 0 := by simpa [GradedObject.finrankSupport] using hp
    have hnB0 : nB p = 0 := Nat.eq_zero_of_le_zero (hX0 ▸ Submodule.finrank_le _)
    have : IsEmpty (Fin (nB p)) := by rw [hnB0]; infer_instance
    simp [L]
  have hf1_supp : Function.HasFiniteSupport (fun p : ℤ ↦ -((-1 : ℝ) ^ p * (p : ℝ) * L p)) :=
    hL_supp.subset fun p hp ↦ by contrapose hp; simp [Function.mem_support.not.mp hp]
  have hf2_supp :
      Function.HasFiniteSupport (fun p : ℤ ↦ -((-1 : ℝ) ^ p * (p : ℝ) * L (p - 1))) :=
    (hL_supp.preimage (Equiv.subRight (1 : ℤ)).injective.injOn).subset fun p hp ↦ by
      contrapose hp
      have h0 : L (p - 1) = 0 := by simpa using hp
      simp [h0]
  have hf2s_supp :
      Function.HasFiniteSupport (fun q : ℤ ↦ (-1 : ℝ) ^ q * ((q : ℝ) + 1) * L q) :=
    hL_supp.subset fun q hq ↦ by contrapose hq; simp [Function.mem_support.not.mp hq]
  have hleft : (∑ᶠ j : ℤ, (-1 : ℝ) ^ (j + 1) * (-(1 / 2 : ℝ) * L j)) =
      (1 / 2 : ℝ) * ∑ᶠ j : ℤ, (-1 : ℝ) ^ j * L j := by
    rw [mul_finsum]; refine finsum_congr fun j ↦ ?_
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have hright_split :
      (∑ᶠ p : ℤ, (-1 : ℝ) ^ p * (p : ℝ) * -(L p + L (p - 1))) =
        (∑ᶠ p : ℤ, -((-1 : ℝ) ^ p * (p : ℝ) * L p)) +
          ∑ᶠ p : ℤ, -((-1 : ℝ) ^ p * (p : ℝ) * L (p - 1)) := by
    rw [← finsum_add_distrib hf1_supp hf2_supp]; exact finsum_congr fun p ↦ by ring
  have hshift :
      (∑ᶠ p : ℤ, -((-1 : ℝ) ^ p * (p : ℝ) * L (p - 1))) =
        ∑ᶠ q : ℤ, (-1 : ℝ) ^ q * ((q : ℝ) + 1) * L q := by
    rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ))]
    refine finsum_congr fun q ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, Int.cast_add, Int.cast_one]
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  rw [hleft, hright_split, hshift, ← finsum_add_distrib hf1_supp hf2s_supp]
  congr 1; exact finsum_congr fun q ↦ by ring

/-- Ray–Singer equivalence (`Torsione.tex`, Theorem 3.14): for any bounded finite-dimensional real
chain complex `C` with inner product structure `ι`, `τ(C, ι) = T(C, ι)`. -/
theorem metricReidemeisterTorsion_eq_analyticTorsion
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (hC : HasBoundedSupport C) (ι : InnerStructure C) :
    metricReidemeisterTorsion C ι = analyticTorsion C ι := by
  rw [← Real.exp_log (metricReidemeisterTorsion_pos C ι hC),
    log_metricReidemeisterTorsion_eq_logAnalyticTorsion C hC ι, analyticTorsion_def]

end RaySingerEquivalence

section ClosedAndCoclosedEigenspaces

/-- Characterization of `closedEigenspace C ι p μ` for `μ ≠ 0` (`Torsione.tex`, Lemma 4.7):
`φ ∈ E_p'(μ) ↔ ∂_{p+1} (∂_{p+1}* φ) = μ • φ`. -/
theorem mem_closedEigenspace_iff_of_ne_zero {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] {ι : InnerStructure C} {p : ℤ} {μ : ℝ}
    (hμ : μ ≠ 0) {φ : C.X p} :
    φ ∈ closedEigenspace C ι p μ ↔ (C.d (p + 1) p).hom (coboundaryMap C ι p φ) = μ • φ := by
  rw [mem_closedEigenspace_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ by rwa [hodgeLaplacian_apply, h2, map_zero, zero_add] at h1, fun h ↦ ?_⟩
  have hbd : boundaryMap C p φ = 0 := (smul_eq_zero.mp
    (by rw [← map_smul, ← h, boundaryMap_incoming_apply])).resolve_left hμ
  exact ⟨by rw [hodgeLaplacian_apply, hbd, map_zero, zero_add, h], hbd⟩

/-- Characterization of `coclosedEigenspace C ι p μ` for `μ ≠ 0` (`Torsione.tex`, Lemma 4.7):
`φ ∈ E_p''(μ) ↔ ∂_p* (∂_p φ) = μ • φ`. -/
theorem mem_coclosedEigenspace_iff_of_ne_zero {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] {ι : InnerStructure C} {p : ℤ} {μ : ℝ}
    (hμ : μ ≠ 0) {φ : C.X p} :
    φ ∈ coclosedEigenspace C ι p μ ↔ boundaryAdjoint C ι p (boundaryMap C p φ) = μ • φ := by
  rw [mem_coclosedEigenspace_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ by rwa [hodgeLaplacian_apply, h2, map_zero, add_zero] at h1, fun h ↦ ?_⟩
  have hcob : coboundaryMap C ι p φ = 0 := (smul_eq_zero.mp
    (by rw [← map_smul, ← h, coboundaryMap_boundaryAdjoint_apply])).resolve_left hμ
  exact ⟨by rw [hodgeLaplacian_apply, hcob, map_zero, add_zero, h], hcob⟩

/-- For `μ ≠ 0`, `closedEigenspace C ι p μ` and `coclosedEigenspace C ι p μ` are `ι p`-orthogonal
(`Torsione.tex`, Lemma 4.7). -/
theorem areOrthogonal_closedEigenspace_coclosedEigenspace
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) (p : ℤ) {μ : ℝ} (hμ : μ ≠ 0) :
    AreOrthogonal ι (closedEigenspace C ι p μ) (coclosedEigenspace C ι p μ) := by
  rw [areOrthogonal_def]
  intro φ hφ ψ hψ
  have h1 := (mem_closedEigenspace_iff_of_ne_zero hμ).mp hφ
  have h2 := (mem_coclosedEigenspace_iff.mp hψ).2
  exact (mul_eq_zero.mp (by
    rw [← inner_smul_left_core, ← h1, inner_incoming_left, h2, inner_zero_right_core])).resolve_left
    hμ

/-- Orthogonal eigenspace decomposition `E_p(μ) = E_p'(μ) ⊔ E_p''(μ)` for `μ ≠ 0`
(`Torsione.tex`, Lemma 4.7). -/
theorem laplacianEigenspace_eq_sup_of_ne_zero
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) (p : ℤ) {μ : ℝ} (hμ : μ ≠ 0) :
    laplacianEigenspace C ι p μ = closedEigenspace C ι p μ ⊔ coclosedEigenspace C ι p μ := by
  refine le_antisymm (fun φ hφ ↦ ?_) (sup_le
    (by rw [closedEigenspace_def]; exact inf_le_left)
    (by rw [coclosedEigenspace_def]; exact inf_le_left))
  rw [mem_laplacianEigenspace_iff] at hφ
  let φ₁ : C.X p := μ⁻¹ • (C.d (p + 1) p).hom (coboundaryMap C ι p φ)
  let φ₂ : C.X p := μ⁻¹ • boundaryAdjoint C ι p (boundaryMap C p φ)
  have hsum : φ₁ + φ₂ = φ := by
    dsimp only [φ₁, φ₂]; rw [← smul_add, add_comm, ← hodgeLaplacian_apply, hφ, inv_smul_smul₀ hμ]
  have hmem₁ : φ₁ ∈ closedEigenspace C ι p μ := by
    rw [mem_closedEigenspace_iff_of_ne_zero hμ]
    have hcob : coboundaryMap C ι p ((C.d (p + 1) p).hom (coboundaryMap C ι p φ)) =
        μ • coboundaryMap C ι p φ := by
      calc coboundaryMap C ι p ((C.d (p + 1) p).hom (coboundaryMap C ι p φ))
          = coboundaryMap C ι p (hodgeLaplacian C ι p φ) := by
            rw [hodgeLaplacian_apply, map_add, coboundaryMap_boundaryAdjoint_apply, zero_add]
        _ = μ • coboundaryMap C ι p φ := by rw [hφ, map_smul]
    dsimp only [φ₁]; rw [map_smul, map_smul, hcob, map_smul, smul_comm]
  have hmem₂ : φ₂ ∈ coclosedEigenspace C ι p μ := by
    rw [mem_coclosedEigenspace_iff_of_ne_zero hμ]
    have hbd : boundaryMap C p (boundaryAdjoint C ι p (boundaryMap C p φ)) =
        μ • boundaryMap C p φ := by
      calc boundaryMap C p (boundaryAdjoint C ι p (boundaryMap C p φ))
          = boundaryMap C p (hodgeLaplacian C ι p φ) := by
            rw [hodgeLaplacian_apply, map_add, boundaryMap_incoming_apply, add_zero]
        _ = μ • boundaryMap C p φ := by rw [hφ, map_smul]
    dsimp only [φ₂]; rw [map_smul, map_smul, hbd, map_smul, smul_comm]
  exact hsum ▸ Submodule.add_mem_sup hmem₁ hmem₂

/-- For `0 < μ`, the normalized boundary operator `μ^{-1/2} ∂_p` is an isometric linear
isomorphism from `coclosedEigenspace C ι p μ` onto `closedEigenspace C ι (p - 1) μ`, with inverse
`μ^{-1/2} ∂_p*` (`Torsione.tex`, Lemma 4.8). -/
@[expose]
def coclosedToClosedEquiv (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (p : ℤ) {μ : ℝ}
    (hμ : 0 < μ) :
    coclosedEigenspace C ι p μ ≃ₗ[ℝ] closedEigenspace C ι (p - 1) μ where
  toFun φ := ⟨(Real.sqrt μ)⁻¹ • boundaryMap C p φ.1, by
    rw [mem_closedEigenspace_iff_of_ne_zero hμ.ne', map_smul, map_smul,
      incoming_coboundaryMap_prev, (mem_coclosedEigenspace_iff_of_ne_zero hμ.ne').mp φ.2,
      map_smul, smul_comm]⟩
  map_add' _ _ := Subtype.ext (by simp [map_add, smul_add])
  map_smul' _ _ := Subtype.ext (by
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply, SetLike.mk_smul_mk]; rw [smul_comm])
  invFun ψ := ⟨(Real.sqrt μ)⁻¹ • boundaryAdjoint C ι p ψ.1, by
    rw [mem_coclosedEigenspace_iff_of_ne_zero hμ.ne', map_smul, map_smul,
      ← incoming_coboundaryMap_prev,
      (mem_closedEigenspace_iff_of_ne_zero hμ.ne').mp ψ.2, map_smul, smul_comm]⟩
  left_inv φ := Subtype.ext <| by
    simp only [map_smul, smul_smul, (mem_coclosedEigenspace_iff_of_ne_zero hμ.ne').mp φ.2]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hμ.le, inv_mul_cancel₀ hμ.ne', one_smul]
  right_inv ψ := Subtype.ext <| by
    simp only [map_smul, smul_smul, ← incoming_coboundaryMap_prev,
      (mem_closedEigenspace_iff_of_ne_zero hμ.ne').mp ψ.2]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hμ.le, inv_mul_cancel₀ hμ.ne', one_smul]

@[simp]
theorem coclosedToClosedEquiv_apply (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (p : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (φ : coclosedEigenspace C ι p μ) :
    ((coclosedToClosedEquiv C ι p hμ φ : closedEigenspace C ι (p - 1) μ) : C.X (p - 1)) =
      (Real.sqrt μ)⁻¹ • boundaryMap C p φ.1 :=
  rfl

@[simp]
theorem coclosedToClosedEquiv_symm_apply (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (p : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (ψ : closedEigenspace C ι (p - 1) μ) :
    (((coclosedToClosedEquiv C ι p hμ).symm ψ : coclosedEigenspace C ι p μ) : C.X p) =
      (Real.sqrt μ)⁻¹ • boundaryAdjoint C ι p ψ.1 :=
  rfl

/-- `chainCast` identification expressing the inverse of `coclosedToClosedEquiv` in terms of
`coboundaryMap C ι (p - 1)`. -/
theorem coclosedToClosedEquiv_symm_apply_chainCast (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (p : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (ψ : closedEigenspace C ι (p - 1) μ) :
    (((coclosedToClosedEquiv C ι p hμ).symm ψ : coclosedEigenspace C ι p μ) : C.X p) =
      (Real.sqrt μ)⁻¹ •
        chainCast C (sub_add_cancel p 1) (coboundaryMap C ι (p - 1) ψ.1) := by
  rw [coclosedToClosedEquiv_symm_apply, boundaryAdjoint_def, coboundaryMap_def]
  congr 1
  exact (fun (q : ℤ) (hq : q = p) ↦ by subst q; simp :
    ∀ (q : ℤ) (hq : q = p), dAdjoint C ι p (p - 1) ψ.1 =
      chainCast C hq (dAdjoint C ι q (p - 1) ψ.1)) (p - 1 + 1) (sub_add_cancel p 1)

/-- `coclosedToClosedEquiv` preserves the chain inner product structure `ι`. -/
theorem inner_coclosedToClosedEquiv (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (p : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (φ₁ φ₂ : coclosedEigenspace C ι p μ) :
    (ι (p - 1)).inner ((coclosedToClosedEquiv C ι p hμ φ₁ : closedEigenspace C ι (p - 1) μ) :
      C.X (p - 1)) ((coclosedToClosedEquiv C ι p hμ φ₂ : closedEigenspace C ι (p - 1) μ) :
      C.X (p - 1)) = (ι p).inner φ₁.1 φ₂.1 := by
  rw [coclosedToClosedEquiv_apply, coclosedToClosedEquiv_apply, inner_smul_left_core,
    inner_smul_right_core, inner_boundaryMap_left,
    (mem_coclosedEigenspace_iff_of_ne_zero hμ.ne').mp φ₂.2, inner_smul_right_core,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hμ.le, inv_mul_cancel_left₀ hμ.ne']

/-- Dimension equality `dim E_p''(μ) = dim E_{p-1}'(μ)` for `0 < μ`. -/
theorem finrank_coclosedEigenspace_eq_closedEigenspace
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) (p : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Module.finrank ℝ (coclosedEigenspace C ι p μ) =
      Module.finrank ℝ (closedEigenspace C ι (p - 1) μ) :=
  (coclosedToClosedEquiv C ι p hμ).finrank_eq

/-- Dimension decomposition `dim E_p(μ) = dim E_p'(μ) + dim E_p''(μ)` for `μ ≠ 0`. -/
theorem finrank_laplacianEigenspace_eq_closed_add_coclosed
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) (p : ℤ) {μ : ℝ} (hμ : μ ≠ 0) :
    Module.finrank ℝ (laplacianEigenspace C ι p μ) =
      Module.finrank ℝ (closedEigenspace C ι p μ) +
        Module.finrank ℝ (coclosedEigenspace C ι p μ) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (closedEigenspace C ι p μ) (coclosedEigenspace C ι p μ)
  rw [← laplacianEigenspace_eq_sup_of_ne_zero C ι p hμ,
    (areOrthogonal_closedEigenspace_coclosedEigenspace C ι p hμ).disjoint.eq_bot,
    finrank_bot, add_zero] at hsup
  exact hsup

private theorem hasFiniteSupport_negOnePow_finrank_submodule
    {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (hC : HasBoundedSupport C) (W : ∀ p : ℤ, Submodule ℝ (C.X p)) :
    Function.HasFiniteSupport (fun p : ℤ ↦ (-1 : ℝ) ^ p * (Module.finrank ℝ (W p) : ℝ)) :=
  (hasBoundedSupport_iff.mp hC).subset fun p hp ↦ by
    contrapose hp
    have hX0 : Module.finrank ℝ (C.X p) = 0 := by simpa [GradedObject.finrankSupport] using hp
    simp [Nat.eq_zero_of_le_zero (hX0 ▸ Submodule.finrank_le _)]

/-- Alternating eigenspace trace vanishing (`Torsione.tex`, Lemma 4.9 & eq. `(sumnp)`):
for any bounded finite-dimensional real chain complex `C` and any `0 < μ`,
`∑ᶠ p : ℤ, (-1)^p * dim E_p(μ) = 0`. -/
theorem finsum_negOnePow_finrank_laplacianEigenspace_eq_zero
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (hC : HasBoundedSupport C) (ι : InnerStructure C) {μ : ℝ} (hμ : 0 < μ) :
    ∑ᶠ p : ℤ, (-1 : ℝ) ^ p * (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ) = 0 := by
  let f' : ℤ → ℝ := fun p ↦ (-1 : ℝ) ^ p * (Module.finrank ℝ (closedEigenspace C ι p μ) : ℝ)
  let f'' : ℤ → ℝ :=
    fun p ↦ (-1 : ℝ) ^ p * (Module.finrank ℝ (coclosedEigenspace C ι p μ) : ℝ)
  have hf''_eq : (fun p : ℤ ↦ f'' p) = fun p : ℤ ↦ -f' (p - 1) := funext fun p ↦ by
    dsimp only [f'', f']
    have hp : (-1 : ℝ) ^ p = -((-1 : ℝ) ^ (p - 1)) := by
      (conv_lhs => rw [show p = (p - 1) + 1 by ring, zpow_add₀ (by norm_num), zpow_one]); ring
    rw [finrank_coclosedEigenspace_eq_closedEigenspace C ι p hμ, hp, neg_mul]
  rw [show (∑ᶠ p : ℤ, (-1 : ℝ) ^ p * (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ)) =
      ∑ᶠ p : ℤ, (f' p + f'' p) from finsum_congr fun p ↦ by
    rw [finrank_laplacianEigenspace_eq_closed_add_coclosed C ι p hμ.ne', Nat.cast_add, mul_add],
    finsum_add_distrib (hasFiniteSupport_negOnePow_finrank_submodule hC _)
      (hasFiniteSupport_negOnePow_finrank_submodule hC _),
    hf''_eq, finsum_neg_distrib,
    show (∑ᶠ i : ℤ, f' (i - 1)) = ∑ᶠ i : ℤ, f' i from finsum_comp_equiv (Equiv.subRight 1),
    add_neg_cancel]

end ClosedAndCoclosedEigenspaces

section BilinearKunnethEngine

private theorem finrank_laplacianEigenspace_eq_zero_of_not_mem
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) {S : Finset ℤ} (hS : GradedObject.finrankSupport C.X ⊆ S)
    {p : ℤ} (hp : p ∉ S) (μ : ℝ) :
    Module.finrank ℝ (laplacianEigenspace C ι p μ) = 0 :=
  Nat.eq_zero_of_le_zero
    ((GradedObject.finrankSupport_subset_iff C.X S).mp hS p hp ▸ Submodule.finrank_le _)

private noncomputable def spectrumFinset (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) (S : Finset ℤ) : Finset ℝ :=
  insert 0 (S.biUnion (fun p ↦ Finset.univ.image (laplacianEigenvalues C ι p)))

private theorem nonneg_of_mem_spectrumFinset (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) {S : Finset ℤ} {μ : ℝ}
    (hμ : μ ∈ spectrumFinset C ι S) : 0 ≤ μ := by
  rcases Finset.mem_insert.mp hμ with rfl | hmem
  · exact le_rfl
  · obtain ⟨p, _, himg⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
    exact laplacianEigenvalues_nonneg C ι p i

private theorem finrank_laplacianEigenspace_eq_zero_of_not_mem_spectrumFinset
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) {S : Finset ℤ} (hS : GradedObject.finrankSupport C.X ⊆ S)
    (p : ℤ) {μ : ℝ} (hμ : μ ∉ spectrumFinset C ι S) :
    Module.finrank ℝ (laplacianEigenspace C ι p μ) = 0 := by
  by_cases hp : p ∈ S
  · have hnot : μ ∉ Finset.univ.image (laplacianEigenvalues C ι p) := fun h ↦
      hμ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, hp, h⟩))
    have hempty : Finset.univ.filter (fun i ↦ laplacianEigenvalues C ι p i = μ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hi ↦
        hnot (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [← card_laplacianEigenvalues_eq_finrank_eigenspace, hempty, Finset.card_empty]
  · exact finrank_laplacianEigenspace_eq_zero_of_not_mem C ι hS hp μ

private theorem sum_laplacianEigenvalues_eq_sum_spectrumFinset
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) {S : Finset ℤ} (hS : GradedObject.finrankSupport C.X ⊆ S)
    (p : ℤ) (f : ℝ → ℝ) :
    (∑ i : Fin (Module.finrank ℝ (C.X p)), f (laplacianEigenvalues C ι p i)) =
      ∑ μ ∈ spectrumFinset C ι S, (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ) * f μ := by
  rw [sum_laplacianEigenvalues_eq_finsum_eigenspace]
  refine finsum_eq_sum_of_support_subset _ fun μ hμ ↦ ?_
  rw [Function.mem_support] at hμ; by_contra hμM
  exact hμ (by simp [finrank_laplacianEigenspace_eq_zero_of_not_mem_spectrumFinset C ι hS p hμM])

private theorem sum_finsum_laplacianEigenspace_of_bilinear_eigenpair
    (C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)]
    (ι₁ : InnerStructure C₁)
    (C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    (ι₂ : InnerStructure C₂)
    (C : ChainComplex (ModuleCat.{w} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) (k : ℤ)
    (mul : ∀ p q : ℤ, C₁.X p →ₗ[ℝ] C₂.X q →ₗ[ℝ] C.X (p + q + k))
    (hmul_inner_eq : ∀ {p q : ℤ} (u₁ v₁ : C₁.X p) (u₂ v₂ : C₂.X q),
      (ι (p + q + k)).inner (mul p q u₁ u₂) (mul p q v₁ v₂) =
        (ι₁ p).inner u₁ v₁ * (ι₂ q).inner u₂ v₂)
    (hmul_inner_ne : ∀ {p₁ q₁ p₂ q₂ : ℤ} (h : p₁ + q₁ + k = p₂ + q₂ + k), p₁ ≠ p₂ →
      ∀ (u₁ : C₁.X p₁) (u₂ : C₂.X q₁) (v₁ : C₁.X p₂) (v₂ : C₂.X q₂),
        (ι (p₂ + q₂ + k)).inner (chainCast C h (mul p₁ q₁ u₁ u₂)) (mul p₂ q₂ v₁ v₂) = 0)
    (hmul_laplacian : ∀ (p q : ℤ) (u : C₁.X p) (v : C₂.X q),
      hodgeLaplacian C ι (p + q + k) (mul p q u v) =
        mul p q (hodgeLaplacian C₁ ι₁ p u) v + mul p q u (hodgeLaplacian C₂ ι₂ q v))
    (hmul_finrank : ∀ r : ℤ, Module.finrank ℝ (C.X r) =
      ∑ᶠ p : ℤ, Module.finrank ℝ (C₁.X p) * Module.finrank ℝ (C₂.X (r - p - k)))
    {S₁ S₂ : Finset ℤ} (hS₁ : GradedObject.finrankSupport C₁.X ⊆ S₁)
    (hS₂ : GradedObject.finrankSupport C₂.X ⊆ S₂) (r : ℤ) (g : ℝ → ℝ) :
    (∑ᶠ μ : ℝ, (Module.finrank ℝ (laplacianEigenspace C ι r μ) : ℝ) * g μ) =
      ∑ p ∈ S₁, ∑ μ₁ ∈ spectrumFinset C₁ ι₁ S₁, ∑ μ₂ ∈ spectrumFinset C₂ ι₂ S₂,
        (Module.finrank ℝ (laplacianEigenspace C₁ ι₁ p μ₁) : ℝ) *
          (Module.finrank ℝ (laplacianEigenspace C₂ ι₂ (r - p - k) μ₂) : ℝ) * g (μ₁ + μ₂) := by
  classical
  let b₁ := fun p : ℤ ↦ (isSymmetric_equippedHodgeLaplacian C₁ ι₁ p).eigenvectorBasis
    (toEquippedLinearEquiv ι₁ p).finrank_eq.symm
  let b₂ := fun q : ℤ ↦ (isSymmetric_equippedHodgeLaplacian C₂ ι₂ q).eigenvectorBasis
    (toEquippedLinearEquiv ι₂ q).finrank_eq.symm
  let u₁ : ∀ p : ℤ, Fin (Module.finrank ℝ (C₁.X p)) → C₁.X p := fun p i ↦ (b₁ p i).toChain
  let u₂ : ∀ q : ℤ, Fin (Module.finrank ℝ (C₂.X q)) → C₂.X q := fun q j ↦ (b₂ q j).toChain
  have hu₁_eig : ∀ (p : ℤ) (i : Fin (Module.finrank ℝ (C₁.X p))),
      hodgeLaplacian C₁ ι₁ p (u₁ p i) = laplacianEigenvalues C₁ ι₁ p i • u₁ p i := fun p i ↦ by
    apply (toEquippedLinearEquiv ι₁ p).injective
    rw [toEquippedLinearEquiv_apply, toEquippedLinearEquiv_apply, ofChain_hodgeLaplacian,
      ofChain_smul, laplacianEigenvalues_def]
    exact (isSymmetric_equippedHodgeLaplacian C₁ ι₁ p).apply_eigenvectorBasis _ i
  have hu₂_eig : ∀ (q : ℤ) (j : Fin (Module.finrank ℝ (C₂.X q))),
      hodgeLaplacian C₂ ι₂ q (u₂ q j) = laplacianEigenvalues C₂ ι₂ q j • u₂ q j := fun q j ↦ by
    apply (toEquippedLinearEquiv ι₂ q).injective
    rw [toEquippedLinearEquiv_apply, toEquippedLinearEquiv_apply, ofChain_hodgeLaplacian,
      ofChain_smul, laplacianEigenvalues_def]
    exact (isSymmetric_equippedHodgeLaplacian C₂ ι₂ q).apply_eigenvectorBasis _ j
  let κ :=
    Σ p : ↥S₁, Fin (Module.finrank ℝ (C₁.X p.1)) × Fin (Module.finrank ℝ (C₂.X (r - p.1 - k)))
  have hcard : Fintype.card κ = Module.finrank ℝ (C.X r) := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_prod, Fintype.card_fin]
    rw [Finset.sum_coe_sort S₁ fun p ↦
      Module.finrank ℝ (C₁.X p) * Module.finrank ℝ (C₂.X (r - p - k)), hmul_finrank r]
    symm; refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
    rw [Function.mem_support] at hp; by_contra hpS
    exact hp (by simp [(GradedObject.finrankSupport_subset_iff C₁.X S₁).mp hS₁ p hpS])
  let v : κ → C.X r := fun x ↦
    chainCast C (by omega : x.1.1 + (r - x.1.1 - k) + k = r)
      (mul x.1.1 (r - x.1.1 - k) (u₁ x.1.1 x.2.1) (u₂ (r - x.1.1 - k) x.2.2))
  let lam : κ → ℝ := fun x ↦
    laplacianEigenvalues C₁ ι₁ x.1.1 x.2.1 + laplacianEigenvalues C₂ ι₂ (r - x.1.1 - k) x.2.2
  have hv_on : Orthonormal ℝ (fun x : κ ↦ (EquippedTerm.ofChain (v x) : EquippedTerm ι r)) := by
    rw [orthonormal_iff_ite]; rintro ⟨⟨p₁, hp₁⟩, i₁, j₁⟩ ⟨⟨p₂, hp₂⟩, i₂, j₂⟩
    rw [inner_ofChain]
    by_cases hp : p₁ = p₂
    · subst hp; dsimp only [v]; rw [inner_chainCast, hmul_inner_eq]
      have hi := orthonormal_iff_ite.mp (b₁ p₁).orthonormal i₁ i₂
      have hj := orthonormal_iff_ite.mp (b₂ (r - p₁ - k)).orthonormal j₁ j₂
      rw [← ofChain_toChain (b₁ p₁ _), ← ofChain_toChain (b₁ p₁ _), inner_ofChain] at hi
      rw [← ofChain_toChain (b₂ _ _), ← ofChain_toChain (b₂ _ _), inner_ofChain] at hj
      change (ι₁ p₁).inner (u₁ p₁ i₁) (u₁ p₁ i₂) = _ at hi
      change (ι₂ (r - p₁ - k)).inner (u₂ (r - p₁ - k) j₁) (u₂ (r - p₁ - k) j₂) = _ at hj
      rw [hi, hj]
      by_cases hi' : i₁ = i₂
      · subst hi'; by_cases hj' : j₁ = j₂
        · subst hj'; simp only [↓reduceIte, mul_one]
        · simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hj', mul_zero]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd (by cases h; rfl) hj').symm
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hi', zero_mul]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (by cases h; rfl) hi').symm
    · dsimp only [v]
      have hp12 : p₁ + (r - p₁ - k) + k = p₂ + (r - p₂ - k) + k := by omega
      rw [← chainCast_chainCast C hp12 (by omega : p₂ + (r - p₂ - k) + k = r), inner_chainCast,
        hmul_inner_ne hp12 hp]
      symm; rw [ite_eq_right_iff]; intro heq; cases heq; exact (hp rfl).elim
  have hv_eig : ∀ x : κ, hodgeLaplacian C ι r (v x) = lam x • v x := by
    rintro ⟨p, i, j⟩; dsimp only [v, lam]
    rw [hodgeLaplacian_chainCast, hmul_laplacian, hu₁_eig, hu₂_eig, map_smul,
      LinearMap.smul_apply, map_smul, map_add, map_smul, map_smul, add_smul]
  rw [← sum_eq_finsum_laplacianEigenspace_of_orthonormal C ι hcard v lam hv_on hv_eig g,
    Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_coe_sort S₁ fun p ↦
    ∑ i : Fin (Module.finrank ℝ (C₁.X p)), ∑ j : Fin (Module.finrank ℝ (C₂.X (r - p - k))),
      g (laplacianEigenvalues C₁ ι₁ p i + laplacianEigenvalues C₂ ι₂ (r - p - k) j)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_congr rfl fun i _ ↦ sum_laplacianEigenvalues_eq_sum_spectrumFinset C₂ ι₂ hS₂
    (r - p - k) (fun μ₂ ↦ g (laplacianEigenvalues C₁ ι₁ p i + μ₂)), Finset.sum_comm]
  refine (Finset.sum_congr rfl fun μ₂ _ ↦ ?_).trans Finset.sum_comm
  rw [← Finset.mul_sum, sum_laplacianEigenvalues_eq_sum_spectrumFinset C₁ ι₁ hS₁ p
    (fun μ₁ ↦ g (μ₁ + μ₂)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ₁ _ ↦ by ring

/-- Spectral zeta factorization for any bilinear eigenpair system
(`Torsione.tex`, eq. `(zetan)` & Section 5.4):
`ζ_{r, C}(s) = ∑_{p} ∑_{μ₁ + μ₂ > 0} dim E_p(μ₁, C₁) dim E_{r-p-k}(μ₂, C₂) (μ₁ + μ₂)^{-s}`. -/
theorem spectralZeta_of_bilinear_eigenpair
    (C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)]
    (h₁ : HasBoundedSupport C₁) (ι₁ : InnerStructure C₁)
    (C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    (h₂ : HasBoundedSupport C₂) (ι₂ : InnerStructure C₂)
    (C : ChainComplex (ModuleCat.{w} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) (k : ℤ)
    (mul : ∀ p q : ℤ, C₁.X p →ₗ[ℝ] C₂.X q →ₗ[ℝ] C.X (p + q + k))
    (hmul_inner_eq : ∀ {p q : ℤ} (u₁ v₁ : C₁.X p) (u₂ v₂ : C₂.X q),
      (ι (p + q + k)).inner (mul p q u₁ u₂) (mul p q v₁ v₂) =
        (ι₁ p).inner u₁ v₁ * (ι₂ q).inner u₂ v₂)
    (hmul_inner_ne : ∀ {p₁ q₁ p₂ q₂ : ℤ} (h : p₁ + q₁ + k = p₂ + q₂ + k), p₁ ≠ p₂ →
      ∀ (u₁ : C₁.X p₁) (u₂ : C₂.X q₁) (v₁ : C₁.X p₂) (v₂ : C₂.X q₂),
        (ι (p₂ + q₂ + k)).inner (chainCast C h (mul p₁ q₁ u₁ u₂)) (mul p₂ q₂ v₁ v₂) = 0)
    (hmul_laplacian : ∀ (p q : ℤ) (u : C₁.X p) (v : C₂.X q),
      hodgeLaplacian C ι (p + q + k) (mul p q u v) =
        mul p q (hodgeLaplacian C₁ ι₁ p u) v + mul p q u (hodgeLaplacian C₂ ι₂ q v))
    (hmul_finrank : ∀ r : ℤ, Module.finrank ℝ (C.X r) =
      ∑ᶠ p : ℤ, Module.finrank ℝ (C₁.X p) * Module.finrank ℝ (C₂.X (r - p - k)))
    (r : ℤ) (s : ℝ) :
    spectralZeta C ι r s =
      ∑ᶠ p : ℤ, ∑ᶠ μ₁ : ℝ, ∑ᶠ μ₂ : ℝ,
        if 0 < μ₁ + μ₂ then
          (Module.finrank ℝ (laplacianEigenspace C₁ ι₁ p μ₁) : ℝ) *
            (Module.finrank ℝ (laplacianEigenspace C₂ ι₂ (r - p - k) μ₂) : ℝ) *
            (μ₁ + μ₂) ^ (-s)
        else 0 := by
  classical
  let S₁ : Finset ℤ := (hasBoundedSupport_iff.mp h₁).toFinset
  let S₂ : Finset ℤ := (hasBoundedSupport_iff.mp h₂).toFinset
  have hS₁ : GradedObject.finrankSupport C₁.X ⊆ S₁ := fun _ h ↦
    (hasBoundedSupport_iff.mp h₁).mem_toFinset.mpr h
  have hS₂ : GradedObject.finrankSupport C₂.X ⊆ S₂ := fun _ h ↦
    (hasBoundedSupport_iff.mp h₂).mem_toFinset.mpr h
  rw [spectralZeta_eq_finsum_eigenspace,
    show (∑ᶠ μ : ℝ, if 0 < μ then
        (Module.finrank ℝ (laplacianEigenspace C ι r μ) : ℝ) * μ ^ (-s) else 0) =
      ∑ᶠ μ : ℝ, (Module.finrank ℝ (laplacianEigenspace C ι r μ) : ℝ) *
        (if 0 < μ then μ ^ (-s) else 0) from finsum_congr fun μ ↦ by split_ifs <;> ring,
    sum_finsum_laplacianEigenspace_of_bilinear_eigenpair C₁ ι₁ C₂ ι₂ C ι k mul
      hmul_inner_eq hmul_inner_ne hmul_laplacian hmul_finrank hS₁ hS₂ r
      (fun μ ↦ if 0 < μ then μ ^ (-s) else 0)]
  symm
  rw [finsum_eq_sum_of_support_subset _ fun p hp ↦ by
    rw [Function.mem_support] at hp; by_contra hpS
    exact hp (by simp [finrank_laplacianEigenspace_eq_zero_of_not_mem C₁ ι₁ hS₁ hpS])]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [finsum_eq_sum_of_support_subset _ fun μ₁ hμ₁ ↦ by
    rw [Function.mem_support] at hμ₁; by_contra hμ₁M
    exact hμ₁ (by simp [finrank_laplacianEigenspace_eq_zero_of_not_mem_spectrumFinset
      C₁ ι₁ hS₁ p hμ₁M])]
  refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
  rw [finsum_eq_sum_of_support_subset _ fun μ₂ hμ₂ ↦ by
    rw [Function.mem_support] at hμ₂; by_contra hμ₂M
    exact hμ₂ (by simp [finrank_laplacianEigenspace_eq_zero_of_not_mem_spectrumFinset
      C₂ ι₂ hS₂ (r - p - k) hμ₂M])]
  exact Finset.sum_congr rfl fun μ₂ _ ↦ by split_ifs <;> ring

private theorem sum_negOnePow_finrank_laplacianEigenspace_zero
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (hC : HasBoundedSupport C) (ι : InnerStructure C)
    (S : Finset ℤ) (hS : GradedObject.finrankSupport C.X ⊆ S) :
    (∑ p ∈ S, (-1 : ℝ) ^ p * (Module.finrank ℝ (laplacianEigenspace C ι p 0) : ℝ)) =
      (C.eulerChar : ℝ) := by
  have hsuppH : GradedObject.finrankSupport (fun i ↦ C.homology i) ⊆ S := fun i hi ↦ by
    by_contra hni
    exact hi (Nat.eq_zero_of_le_zero ((GradedObject.finrankSupport_subset_iff C.X S).mp
      hS i hni ▸ C.finrank_homology_le_finrank_X i))
  have hchi := congrArg (Int.cast : ℤ → ℝ) (eulerChar_eq_homologyEulerChar C hC)
  rw [C.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset S hsuppH] at hchi
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ComplexShape.eulerCharSignsDownInt_χ, negOnePow_coe_real] at hchi
  rw [hchi]; exact Finset.sum_congr rfl fun p _ ↦ by
    rw [laplacianEigenspace_zero, finrank_harmonicSubspace]

private theorem sum_negOnePow_finrank_laplacianEigenspace_eq_zero_of_pos
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (hC : HasBoundedSupport C) (ι : InnerStructure C)
    (S : Finset ℤ) (hS : GradedObject.finrankSupport C.X ⊆ S) {μ : ℝ} (hμ : 0 < μ) :
    (∑ p ∈ S, (-1 : ℝ) ^ p * (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ)) = 0 := by
  rw [← finsum_negOnePow_finrank_laplacianEigenspace_eq_zero C hC ι hμ]
  symm; refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
  rw [Function.mem_support] at hp; by_contra hpS
  exact hp (by simp [finrank_laplacianEigenspace_eq_zero_of_not_mem C ι hS hpS μ])

private theorem sum_spectrumFinset_collapse (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (hC : HasBoundedSupport C) (ι : InnerStructure C)
    {S : Finset ℤ} (hS : GradedObject.finrankSupport C.X ⊆ S) (f : ℝ → ℝ) :
    (∑ μ ∈ spectrumFinset C ι S,
      f μ * ∑ p ∈ S, (-1 : ℝ) ^ p * (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ)) =
      f 0 * (C.eulerChar : ℝ) := by
  rw [Finset.sum_eq_single 0]
  · rw [sum_negOnePow_finrank_laplacianEigenspace_zero C hC ι S hS]
  · intro μ hμ hne
    rw [sum_negOnePow_finrank_laplacianEigenspace_eq_zero_of_pos C hC ι S hS
      (lt_of_le_of_ne (nonneg_of_mem_spectrumFinset C ι hμ) hne.symm), mul_zero]
  · exact fun h0 ↦ absurd (Finset.mem_insert_self 0 _) h0

private theorem sum_negOnePow_mul_finrank_log_eq_logAnalyticTorsion
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) (S : Finset ℤ) (hS : GradedObject.finrankSupport C.X ⊆ S) :
    (∑ μ ∈ spectrumFinset C ι S, (if 0 < μ then Real.log μ else 0) *
      ∑ p ∈ S, (-1 : ℝ) ^ p * (p : ℝ) *
        (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ)) =
      -2 * logAnalyticTorsion C ι := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, logAnalyticTorsion_eq_sum_of_finrankSupport_subset C ι S hS]
  have hsum :
      (∑ p ∈ S, ∑ μ ∈ spectrumFinset C ι S, (if 0 < μ then Real.log μ else 0) *
        ((-1 : ℝ) ^ p * (p : ℝ) * (Module.finrank ℝ (laplacianEigenspace C ι p μ) : ℝ))) =
      ∑ p ∈ S, (-1 : ℝ) ^ p * (p : ℝ) * (-deriv (spectralZeta C ι p) 0) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [deriv_spectralZeta_zero_eq_finsum_eigenspace, neg_neg,
      finsum_eq_sum_of_support_subset _ fun μ hμ ↦ by
        rw [Function.mem_support] at hμ; by_contra hμM
        exact hμ (by simp [finrank_laplacianEigenspace_eq_zero_of_not_mem_spectrumFinset
          C ι hS p hμM]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by split_ifs <;> ring
  rw [hsum, ← mul_assoc, show (-2 : ℝ) * (1 / 2 : ℝ) = -1 by norm_num, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

private theorem factor_sum_mul_sum_3 {α β : Type*} (s : Finset α) (t : Finset β)
    (a b c : α → β → ℝ) (k x : ℝ) :
    x * ((∑ i ∈ s, ∑ j ∈ t, a i j) + (∑ i ∈ s, ∑ j ∈ t, b i j) +
      k * ∑ i ∈ s, ∑ j ∈ t, c i j) =
    ∑ i ∈ s, ∑ j ∈ t, x * (a i j + b i j + k * c i j) := by
  simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]

private theorem sum_shift_mul_eq (S₁ S₂ : Finset ℤ) (k : ℤ) (a₁ a₂ : ℤ → ℝ) (c : ℝ) :
    (-1 : ℝ) ^ k *
      (c * (∑ p ∈ S₁, (-1 : ℝ) ^ p * (p : ℝ) * a₁ p) * (∑ q ∈ S₂, (-1 : ℝ) ^ q * a₂ q) +
      c * (∑ p ∈ S₁, (-1 : ℝ) ^ p * a₁ p) * (∑ q ∈ S₂, (-1 : ℝ) ^ q * (q : ℝ) * a₂ q) +
      (k : ℝ) * (c * (∑ p ∈ S₁, (-1 : ℝ) ^ p * a₁ p) * (∑ q ∈ S₂, (-1 : ℝ) ^ q * a₂ q))) =
    ∑ p ∈ S₁, ∑ q ∈ S₂, (-1 : ℝ) ^ (p + q + k) * ((p : ℝ) + (q : ℝ) + (k : ℝ)) *
      (a₁ p * a₂ q * c) := by
  simp_rw [mul_assoc c, Finset.sum_mul_sum, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]; ring

private theorem sum_four_comm {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (v : Finset δ) (f : α → β → γ → δ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d) =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  have h1 : ∀ a ∈ s, (∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d) =
      ∑ c ∈ u, ∑ d ∈ v, ∑ b ∈ t, f a b c d := fun a _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Unified bilinear Künneth logarithmic analytic torsion formula (`Torsione.tex`, Theorems 4.8
and 5.7): under orthogonal degree-`k` shifted bilinear multiplication satisfying the Laplacian
Leibniz rule and Künneth dimension identity,
`log T(C, ι) = (-1)^k * (χ(C₂) * log T(C₁, ι₁) + χ(C₁) * log T(C₂, ι₂))`. -/
theorem logAnalyticTorsion_of_bilinear_eigenpair
    (C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)]
    (h₁ : HasBoundedSupport C₁) (ι₁ : InnerStructure C₁)
    (C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    (h₂ : HasBoundedSupport C₂) (ι₂ : InnerStructure C₂)
    (C : ChainComplex (ModuleCat.{w} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) (k : ℤ)
    (mul : ∀ p q : ℤ, C₁.X p →ₗ[ℝ] C₂.X q →ₗ[ℝ] C.X (p + q + k))
    (hmul_inner_eq : ∀ {p q : ℤ} (u₁ v₁ : C₁.X p) (u₂ v₂ : C₂.X q),
      (ι (p + q + k)).inner (mul p q u₁ u₂) (mul p q v₁ v₂) =
        (ι₁ p).inner u₁ v₁ * (ι₂ q).inner u₂ v₂)
    (hmul_inner_ne : ∀ {p₁ q₁ p₂ q₂ : ℤ} (h : p₁ + q₁ + k = p₂ + q₂ + k), p₁ ≠ p₂ →
      ∀ (u₁ : C₁.X p₁) (u₂ : C₂.X q₁) (v₁ : C₁.X p₂) (v₂ : C₂.X q₂),
        (ι (p₂ + q₂ + k)).inner (chainCast C h (mul p₁ q₁ u₁ u₂)) (mul p₂ q₂ v₁ v₂) = 0)
    (hmul_laplacian : ∀ (p q : ℤ) (u : C₁.X p) (v : C₂.X q),
      hodgeLaplacian C ι (p + q + k) (mul p q u v) =
        mul p q (hodgeLaplacian C₁ ι₁ p u) v + mul p q u (hodgeLaplacian C₂ ι₂ q v))
    (hmul_finrank : ∀ r : ℤ, Module.finrank ℝ (C.X r) =
      ∑ᶠ p : ℤ, Module.finrank ℝ (C₁.X p) * Module.finrank ℝ (C₂.X (r - p - k))) :
    logAnalyticTorsion C ι =
      (-1 : ℝ) ^ k * ((C₂.eulerChar : ℝ) * logAnalyticTorsion C₁ ι₁ +
        (C₁.eulerChar : ℝ) * logAnalyticTorsion C₂ ι₂) := by
  classical
  let S₁ : Finset ℤ := (hasBoundedSupport_iff.mp h₁).toFinset
  let S₂ : Finset ℤ := (hasBoundedSupport_iff.mp h₂).toFinset
  have hS₁ : GradedObject.finrankSupport C₁.X ⊆ S₁ := fun _ h ↦
    (hasBoundedSupport_iff.mp h₁).mem_toFinset.mpr h
  have hS₂ : GradedObject.finrankSupport C₂.X ⊆ S₂ := fun _ h ↦
    (hasBoundedSupport_iff.mp h₂).mem_toFinset.mpr h
  let S : Finset ℤ := S₁.biUnion (fun p ↦ S₂.image (fun q ↦ p + q + k))
  have hS : GradedObject.finrankSupport C.X ⊆ S := fun r hr ↦ by
    by_contra hrS
    have hterm : ∀ p : ℤ, Module.finrank ℝ (C₁.X p) * Module.finrank ℝ (C₂.X (r - p - k)) = 0 :=
      fun p ↦ by
        by_cases hp : p ∈ S₁
        · have hq : r - p - k ∉ S₂ := fun hm ↦
            hrS (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨r - p - k, hm, by omega⟩⟩)
          simp [(GradedObject.finrankSupport_subset_iff C₂.X S₂).mp hS₂ (r - p - k) hq]
        · simp [(GradedObject.finrankSupport_subset_iff C₁.X S₁).mp hS₁ p hp]
    exact hr (show Module.finrank ℝ (C.X r) = 0 by rw [hmul_finrank r]; simp [hterm])
  let M₁ := spectrumFinset C₁ ι₁ S₁; let M₂ := spectrumFinset C₂ ι₂ S₂
  let g : ℝ → ℝ := fun μ ↦ if 0 < μ then Real.log μ else 0
  let n₁ : ℤ → ℝ → ℝ := fun p μ₁ ↦ (Module.finrank ℝ (laplacianEigenspace C₁ ι₁ p μ₁) : ℝ)
  let n₂ : ℤ → ℝ → ℝ := fun q μ₂ ↦ (Module.finrank ℝ (laplacianEigenspace C₂ ι₂ q μ₂) : ℝ)
  have hderiv : ∀ r : ℤ, deriv (spectralZeta C ι r) 0 =
      - ∑ p ∈ S₁, ∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, n₁ p μ₁ * n₂ (r - p - k) μ₂ * g (μ₁ + μ₂) := fun r ↦ by
    rw [deriv_spectralZeta_zero_eq_finsum_eigenspace,
      show (∑ᶠ μ : ℝ, if 0 < μ then
          (Module.finrank ℝ (laplacianEigenspace C ι r μ) : ℝ) * Real.log μ else 0) =
        ∑ᶠ μ : ℝ, (Module.finrank ℝ (laplacianEigenspace C ι r μ) : ℝ) * g μ from
      finsum_congr fun μ ↦ by simp only [g]; split_ifs <;> ring,
      sum_finsum_laplacianEigenspace_of_bilinear_eigenpair C₁ ι₁ C₂ ι₂ C ι k mul
        hmul_inner_eq hmul_inner_ne hmul_laplacian hmul_finrank hS₁ hS₂ r g]
  rw [logAnalyticTorsion_eq_sum_of_finrankSupport_subset C ι S hS]
  simp_rw [hderiv, mul_neg, Finset.sum_neg_distrib]
  have hr_pull : ∀ r : ℤ, (-1 : ℝ) ^ r * (r : ℝ) *
      (∑ p ∈ S₁, ∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, n₁ p μ₁ * n₂ (r - p - k) μ₂ * g (μ₁ + μ₂)) =
      ∑ p ∈ S₁, (-1 : ℝ) ^ r * (r : ℝ) *
        ∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, n₁ p μ₁ * n₂ (r - p - k) μ₂ * g (μ₁ + μ₂) :=
    fun _ ↦ Finset.mul_sum ..
  simp_rw [hr_pull]
  rw [Finset.sum_comm]
  have hr_shift : ∀ p ∈ S₁,
      (∑ r ∈ S, (-1 : ℝ) ^ r * (r : ℝ) *
        ∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, n₁ p μ₁ * n₂ (r - p - k) μ₂ * g (μ₁ + μ₂)) =
      ∑ q ∈ S₂, (-1 : ℝ) ^ (p + q + k) * ((p : ℝ) + (q : ℝ) + (k : ℝ)) *
        ∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, n₁ p μ₁ * n₂ q μ₂ * g (μ₁ + μ₂) := fun p hp ↦ by
    rw [← Finset.sum_subset (fun r hr ↦ Finset.mem_biUnion.mpr ⟨p, hp, hr⟩) fun r _ hnr ↦ by
        have hq : r - p - k ∉ S₂ := fun hm ↦
          hnr (Finset.mem_image.mpr ⟨r - p - k, hm, by omega⟩)
        simp [n₂, finrank_laplacianEigenspace_eq_zero_of_not_mem C₂ ι₂ hS₂ hq],
      Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show p + q + k - p - k = q by omega]; push_cast; rfl
  rw [Finset.sum_congr rfl hr_shift]
  have hfactor :
      (∑ p ∈ S₁, ∑ q ∈ S₂, (-1 : ℝ) ^ (p + q + k) * ((p : ℝ) + (q : ℝ) + (k : ℝ)) *
        ∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, n₁ p μ₁ * n₂ q μ₂ * g (μ₁ + μ₂)) =
      (-1 : ℝ) ^ k *
        ((∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, g (μ₁ + μ₂) *
          (∑ p ∈ S₁, (-1 : ℝ) ^ p * (p : ℝ) * n₁ p μ₁) * (∑ q ∈ S₂, (-1 : ℝ) ^ q * n₂ q μ₂)) +
        (∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, g (μ₁ + μ₂) *
          (∑ p ∈ S₁, (-1 : ℝ) ^ p * n₁ p μ₁) * (∑ q ∈ S₂, (-1 : ℝ) ^ q * (q : ℝ) * n₂ q μ₂)) +
        (k : ℝ) * (∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, g (μ₁ + μ₂) *
          (∑ p ∈ S₁, (-1 : ℝ) ^ p * n₁ p μ₁) * (∑ q ∈ S₂, (-1 : ℝ) ^ q * n₂ q μ₂))) := by
    have hpull_pq : ∀ (p q : ℤ),
        (-1 : ℝ) ^ (p + q + k) * ((p : ℝ) + (q : ℝ) + (k : ℝ)) *
          (∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, n₁ p μ₁ * n₂ q μ₂ * g (μ₁ + μ₂)) =
        ∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, (-1 : ℝ) ^ (p + q + k) * ((p : ℝ) + (q : ℝ) + (k : ℝ)) *
          (n₁ p μ₁ * n₂ q μ₂ * g (μ₁ + μ₂)) := fun _ _ ↦ by simp_rw [Finset.mul_sum]
    simp_rw [hpull_pq]
    rw [sum_four_comm, factor_sum_mul_sum_3]; symm
    exact Finset.sum_congr rfl fun μ₁ _ ↦ Finset.sum_congr rfl fun μ₂ _ ↦
      sum_shift_mul_eq S₁ S₂ k (fun p ↦ n₁ p μ₁) (fun q ↦ n₂ q μ₂) (g (μ₁ + μ₂))
  have hterm1 :
      (∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, g (μ₁ + μ₂) *
        (∑ p ∈ S₁, (-1 : ℝ) ^ p * (p : ℝ) * n₁ p μ₁) * (∑ q ∈ S₂, (-1 : ℝ) ^ q * n₂ q μ₂)) =
      -2 * logAnalyticTorsion C₁ ι₁ * (C₂.eulerChar : ℝ) := by
    have hcol : ∀ μ₁ ∈ M₁, (∑ μ₂ ∈ M₂, g (μ₁ + μ₂) * (∑ p ∈ S₁, (-1 : ℝ) ^ p * (p : ℝ) * n₁ p μ₁) *
          (∑ q ∈ S₂, (-1 : ℝ) ^ q * n₂ q μ₂)) =
        g μ₁ * (∑ p ∈ S₁, (-1 : ℝ) ^ p * (p : ℝ) * n₁ p μ₁) * (C₂.eulerChar : ℝ) := fun μ₁ _ ↦ by
      simpa only [mul_assoc, add_zero] using sum_spectrumFinset_collapse C₂ h₂ ι₂ hS₂
        (fun μ₂ ↦ g (μ₁ + μ₂) * ∑ p ∈ S₁, (-1 : ℝ) ^ p * (p : ℝ) * n₁ p μ₁)
    rw [Finset.sum_congr rfl hcol]; simp_rw [← Finset.sum_mul]; congr 1
    exact sum_negOnePow_mul_finrank_log_eq_logAnalyticTorsion C₁ ι₁ S₁ hS₁
  have hterm2 :
      (∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, g (μ₁ + μ₂) *
        (∑ p ∈ S₁, (-1 : ℝ) ^ p * n₁ p μ₁) * (∑ q ∈ S₂, (-1 : ℝ) ^ q * (q : ℝ) * n₂ q μ₂)) =
      (C₁.eulerChar : ℝ) * (-2 * logAnalyticTorsion C₂ ι₂) := by
    rw [Finset.sum_comm]
    have hcol : ∀ μ₂ ∈ M₂, (∑ μ₁ ∈ M₁, g (μ₁ + μ₂) * (∑ p ∈ S₁, (-1 : ℝ) ^ p * n₁ p μ₁) *
          (∑ q ∈ S₂, (-1 : ℝ) ^ q * (q : ℝ) * n₂ q μ₂)) =
        (C₁.eulerChar : ℝ) * (g μ₂ * ∑ q ∈ S₂, (-1 : ℝ) ^ q * (q : ℝ) * n₂ q μ₂) := fun μ₂ _ ↦ by
      calc (∑ μ₁ ∈ M₁, g (μ₁ + μ₂) * (∑ p ∈ S₁, (-1 : ℝ) ^ p * n₁ p μ₁) *
            (∑ q ∈ S₂, (-1 : ℝ) ^ q * (q : ℝ) * n₂ q μ₂))
          = ∑ μ₁ ∈ M₁, (g (μ₁ + μ₂) * ∑ q ∈ S₂, (-1 : ℝ) ^ q * (q : ℝ) * n₂ q μ₂) *
              ∑ p ∈ S₁, (-1 : ℝ) ^ p * n₁ p μ₁ := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (C₁.eulerChar : ℝ) * (g μ₂ * ∑ q ∈ S₂, (-1 : ℝ) ^ q * (q : ℝ) * n₂ q μ₂) := by
            rw [sum_spectrumFinset_collapse C₁ h₁ ι₁ hS₁, zero_add, mul_comm]
    rw [Finset.sum_congr rfl hcol, ← Finset.mul_sum]; congr 1
    exact sum_negOnePow_mul_finrank_log_eq_logAnalyticTorsion C₂ ι₂ S₂ hS₂
  have hterm3 :
      (∑ μ₁ ∈ M₁, ∑ μ₂ ∈ M₂, g (μ₁ + μ₂) *
        (∑ p ∈ S₁, (-1 : ℝ) ^ p * n₁ p μ₁) * (∑ q ∈ S₂, (-1 : ℝ) ^ q * n₂ q μ₂)) = 0 :=
    Finset.sum_eq_zero fun μ₁ hμ₁ ↦ Finset.sum_eq_zero fun μ₂ hμ₂ ↦ by
      by_cases hp : 0 < μ₁ + μ₂
      · rcases lt_or_eq_of_le (nonneg_of_mem_spectrumFinset C₁ ι₁ hμ₁) with h | h
        · rw [sum_negOnePow_finrank_laplacianEigenspace_eq_zero_of_pos C₁ h₁ ι₁ S₁ hS₁ h,
            mul_zero, zero_mul]
        · rw [sum_negOnePow_finrank_laplacianEigenspace_eq_zero_of_pos C₂ h₂ ι₂ S₂ hS₂
            (by linarith), mul_zero]
      · simp only [g, hp, ↓reduceIte, zero_mul]
  rw [hfactor, hterm1, hterm2, hterm3, mul_zero, add_zero]; ring

end BilinearKunnethEngine

end Papers.arxiv_2012_07302

end
end
