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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Homology
public import Papers.arxiv_2012_07302.HodgeTheory

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Reidemeister Torsion and Metric R-Torsion of Finite Chain Complexes

This module formalizes positive Reidemeister torsion `τ(C, ω, h)` and metric Reidemeister torsion
`τ(C, ι)` for bounded `ℤ`-graded finite-dimensional real chain complexes
`C : ChainComplex (ModuleCat ℝ) ℤ` equipped with an inner product structure `ι : InnerStructure C`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_07302.reidemeisterTorsion`,
  `Papers.arxiv_2012_07302.reidemeisterTorsion_pos`
* `Papers.arxiv_2012_07302.log_reidemeisterTorsion_eq_sum`,
  `Papers.arxiv_2012_07302.log_reidemeisterTorsion_eq_finsum`,
  `Papers.arxiv_2012_07302.log_reidemeisterTorsion_basis_change`
* `Papers.arxiv_2012_07302.IsOrthonormalChainBasis`,
  `Papers.arxiv_2012_07302.IsOrthonormalHomologyBasis`,
  `Papers.arxiv_2012_07302.metricReidemeisterTorsion`,
  `Papers.arxiv_2012_07302.metricReidemeisterTorsion_pos`,
  `Papers.arxiv_2012_07302.metricReidemeisterTorsion_eq_of_orthonormal`
* `Papers.arxiv_2012_07302.metricReidemeisterTorsion_rescale`,
  `Papers.arxiv_2012_07302.metricReidemeisterTorsion_const_rescale`

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 3.2: Definition 3.6, Lemma 3.7, Corollary 3.8.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_07302

open CategoryTheory Module
open scoped InnerProductSpace

universe u

section ReidemeisterTorsion

/-- Cast identity `((i.negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ i` for integer parity signs. -/
theorem negOnePow_coe_real (i : ℤ) : ((i.negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ i := by
  rcases Int.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k : ℤ) = 2 * k by ring, Int.negOnePow_two_mul, zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    norm_num
  · rw [Int.negOnePow_two_mul_add_one, zpow_add₀ (by norm_num), zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    norm_num

/-- Positive Reidemeister torsion `τ(C, ω, h) = |C.reidemeisterTorsionWithHomology ω h|⁻¹` of a
real chain complex `C` with preferred chain bases `ω` and homology bases `h`. -/
def reidemeisterTorsion (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {n m : ℤ → ℕ}
    (ω : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i))
    (h : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i)) : ℝ :=
  |C.reidemeisterTorsionWithHomology ω h|⁻¹

theorem reidemeisterTorsion_def (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {n m : ℤ → ℕ}
    (ω : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i))
    (h : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i)) :
    reidemeisterTorsion C ω h = |C.reidemeisterTorsionWithHomology ω h|⁻¹ := by
  rfl

/-- For a bounded real chain complex, `reidemeisterTorsion C ω h` is strictly positive. -/
theorem reidemeisterTorsion_pos (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {n m : ℤ → ℕ}
    (ω : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i))
    (h : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i))
    (hn : {i : ℤ | n i ≠ 0}.Finite) :
    0 < reidemeisterTorsion C ω h := by
  rw [reidemeisterTorsion_def]
  exact inv_pos.mpr (abs_pos.mpr (C.reidemeisterTorsionWithHomology_ne_zero hn))

/-- Logarithmic expansion of `reidemeisterTorsion C ω h` over any `S : Finset ℤ` outside which
`n (j + 1) = 0`, valid for arbitrary boundary bases `b`, cycle representatives `y`, and lifts `s`
(simultaneously proving independence of `b`, `y`, `s`). -/
theorem log_reidemeisterTorsion_eq_sum (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {n m r : ℤ → ℕ}
    (ω : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i))
    (h : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i))
    (S : Finset ℤ) (hS : ∀ j : ℤ, j ∉ S → n (j + 1) = 0)
    (b : ∀ j, Module.Basis (Fin (r j)) ℝ (LinearMap.range (C.d (j + 1) j).hom))
    (y : ∀ i, Fin (m i) → C.cycles i) (hy : ∀ i k, C.homologyπ i (y i k) = h i k)
    (s : ∀ j, Fin (r j) → C.X (j + 1)) (hs : ∀ j k, (C.d (j + 1) j).hom (s j k) = b j k) :
    Real.log (reidemeisterTorsion C ω h) =
      ∑ j ∈ S, (-1 : ℝ) ^ (j + 1) *
        Real.log |C.torsionBracketWithHomology ω (b (j + 1)) (h (j + 1)) (y (j + 1))
          (hy (j + 1)) (b j) (s j) (hs j)| := by
  have hn : {i : ℤ | n i ≠ 0}.Finite := by
    refine (S.map ⟨fun j ↦ j + 1, add_left_injective 1⟩).finite_toSet.subset fun i hi ↦ ?_
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
    refine ⟨i - 1, ?_, sub_add_cancel i 1⟩
    by_contra hni
    exact hi (by simpa [sub_add_cancel] using hS (i - 1) hni)
  let B : ℤ → ℝ := fun j ↦ C.torsionBracketWithHomology ω (b (j + 1)) (h (j + 1)) (y (j + 1))
    (hy (j + 1)) (b j) (s j) (hs j)
  have hB_ne : ∀ j, B j ≠ 0 := fun j ↦
    HomologicalComplex.torsionBracketWithHomology_ne_zero ω _ _ _ _ _ _ _
  have hsupp : Function.mulSupport (fun j : ℤ ↦ B j ^ (j.negOnePow : ℤ)) ⊆ S := fun j hj ↦ by
    by_contra hjS
    exact hj (by simp [B, HomologicalComplex.torsionBracketWithHomology_eq_one ω _ _ _ _ _ _ _
      (hS j hjS)])
  rw [reidemeisterTorsion_def, C.reidemeisterTorsionWithHomology_eq_finprod hn b y hy s hs]
  change Real.log |∏ᶠ j : ℤ, B j ^ (j.negOnePow : ℤ)|⁻¹ = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Real.log_inv, Finset.abs_prod,
    Real.log_prod (fun j _ ↦ abs_ne_zero.mpr (zpow_ne_zero _ (hB_ne j))), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_zpow, Real.log_zpow, negOnePow_coe_real, zpow_add₀ (by norm_num), zpow_one]
  ring

/-- `finsum` form of `log_reidemeisterTorsion_eq_sum` for any bounded real chain complex. -/
theorem log_reidemeisterTorsion_eq_finsum (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {n m r : ℤ → ℕ}
    (ω : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i))
    (h : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i))
    (hn : {i : ℤ | n i ≠ 0}.Finite)
    (b : ∀ j, Module.Basis (Fin (r j)) ℝ (LinearMap.range (C.d (j + 1) j).hom))
    (y : ∀ i, Fin (m i) → C.cycles i) (hy : ∀ i k, C.homologyπ i (y i k) = h i k)
    (s : ∀ j, Fin (r j) → C.X (j + 1)) (hs : ∀ j k, (C.d (j + 1) j).hom (s j k) = b j k) :
    Real.log (reidemeisterTorsion C ω h) =
      ∑ᶠ j : ℤ, (-1 : ℝ) ^ (j + 1) *
        Real.log |C.torsionBracketWithHomology ω (b (j + 1)) (h (j + 1)) (y (j + 1))
          (hy (j + 1)) (b j) (s j) (hs j)| := by
  classical
  let hs_fin := hn.preimage (add_left_injective (1 : ℤ)).injOn
  have hT : ∀ j ∉ hs_fin.toFinset, n (j + 1) = 0 := fun j hjT ↦ by
    by_contra h0; exact hjT (hs_fin.mem_toFinset.mpr h0)
  rw [log_reidemeisterTorsion_eq_sum C ω h hs_fin.toFinset hT b y hy s hs]
  symm
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  rw [Function.mem_support] at hj
  by_contra hjT
  exact hj (by simp [HomologicalComplex.torsionBracketWithHomology_eq_one ω _ _ _ _ _ _ _
    (hT j hjT)])

/-- Logarithmic basis-change formula for `reidemeisterTorsion`: replacing `(ω, h)` by `(ω', h')`
adds `∑_{i ∈ S} (-1)^i (log |(ω' i).det (ω i)| + log |(h i).det (h' i)|)`. -/
theorem log_reidemeisterTorsion_basis_change (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {n m : ℤ → ℕ}
    (ω ω' : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i))
    (h h' : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i))
    (S : Finset ℤ) (hS : ∀ i ∉ S, n i = 0) :
    Real.log (reidemeisterTorsion C ω' h') =
      Real.log (reidemeisterTorsion C ω h) +
        ∑ i ∈ S, (-1 : ℝ) ^ i *
          (Real.log |(ω' i).det (ω i)| + Real.log |(h i).det (h' i)|) := by
  have hn : {i : ℤ | n i ≠ 0}.Finite :=
    S.finite_toSet.subset fun i hi ↦ by by_contra hiS; exact hi (hS i hiS)
  have h1 := C.reidemeisterTorsionWithHomology_eq_mul_finprod_det (c := ω) (h := h) ω'
  have h2 := C.reidemeisterTorsionWithHomology_eq_mul_finprod_det_homology (c := ω') (h := h) h'
  have hsupp_ω : Function.mulSupport (fun i : ℤ ↦ (ω i).det (ω' i) ^ (i.negOnePow : ℤ)) ⊆ S :=
    fun i hi ↦ by
      by_contra hiS; have : IsEmpty (Fin (n i)) := by rw [hS i hiS]; infer_instance
      exact hi (by simp)
  have hsupp_h :
      Function.mulSupport (fun i : ℤ ↦ (h i).det (h' i) ^ ((i + 1).negOnePow : ℤ)) ⊆ S :=
    fun i hi ↦ by
      by_contra hiS; have : IsEmpty (Fin (n i)) := by rw [hS i hiS]; infer_instance
      have := (ω i).repr.toEquiv.subsingleton
      have hEx : C.ExactAt i := .of_isZero (ModuleCat.isZero_of_subsingleton _)
      have := ModuleCat.subsingleton_of_isZero hEx.isZero_homology
      have : IsEmpty (Fin (m i)) := ⟨fun k ↦ (h i).ne_zero k (Subsingleton.elim _ _)⟩
      exact hi (by simp)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_ω] at h1
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_h, h1] at h2
  have hτ_ne := C.reidemeisterTorsionWithHomology_ne_zero (c := ω) (h := h) hn
  have hprod_ω_ne : (∏ i ∈ S, (ω i).det (ω' i) ^ (i.negOnePow : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (Basis.isUnit_det _ _).ne_zero
  have hprod_h_ne : (∏ i ∈ S, (h i).det (h' i) ^ ((i + 1).negOnePow : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (Basis.isUnit_det _ _).ne_zero
  rw [reidemeisterTorsion_def, reidemeisterTorsion_def, h2, Real.log_inv, Real.log_inv,
    abs_mul, Real.log_mul (abs_ne_zero.mpr (mul_ne_zero hτ_ne hprod_ω_ne))
      (abs_ne_zero.mpr hprod_h_ne),
    abs_mul, Real.log_mul (abs_ne_zero.mpr hτ_ne) (abs_ne_zero.mpr hprod_ω_ne),
    Finset.abs_prod, Finset.abs_prod,
    Real.log_prod (fun _ _ ↦ abs_ne_zero.mpr (zpow_ne_zero _ (Basis.isUnit_det _ _).ne_zero)),
    Real.log_prod (fun _ _ ↦ abs_ne_zero.mpr (zpow_ne_zero _ (Basis.isUnit_det _ _).ne_zero))]
  have hsum :
      -(∑ i ∈ S, Real.log |(ω i).det (ω' i) ^ (i.negOnePow : ℤ)|) -
        (∑ i ∈ S, Real.log |(h i).det (h' i) ^ ((i + 1).negOnePow : ℤ)|) =
      ∑ i ∈ S, (-1 : ℝ) ^ i * (Real.log |(ω' i).det (ω i)| + Real.log |(h i).det (h' i)|) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinv_ω : |(ω i).det (ω' i)| = |(ω' i).det (ω i)|⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← abs_mul, Basis.det_mul_det, Basis.det_self, abs_one])
    rw [abs_zpow, abs_zpow, Real.log_zpow, Real.log_zpow, hinv_ω, Real.log_inv,
      Int.negOnePow_succ, Units.val_neg, Int.cast_neg, negOnePow_coe_real]
    ring
  linarith

section MetricReidemeisterTorsion

private theorem abs_det_eq_one_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (b₁ b₂ : Module.Basis (Fin n) ℝ E) (hb₁ : Orthonormal ℝ b₁) (hb₂ : Orthonormal ℝ b₂) :
    |b₁.det b₂| = 1 := by
  have hn : Module.finrank ℝ E = n := by rw [finrank_eq_card_basis b₁, Fintype.card_fin]
  let s : OrthonormalBasis (Fin n) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  have hgram : ∀ (v : Fin n → E), Orthonormal ℝ v → |s.toBasis.det v| = 1 := fun v hv ↦ by
    have hg : Matrix.gram ℝ v = 1 := by
      ext j k; simp [Matrix.gram_apply, orthonormal_iff_ite.mp hv j k, Matrix.one_apply]
    have hsq : (1 : ℝ) = |s.toBasis.det v| ^ 2 := by
      simpa [hg] using s.det_gram_eq_norm_det_sq v
    nlinarith [abs_nonneg (s.toBasis.det v)]
  have hmul : |s.toBasis.det b₁| * |b₁.det b₂| = |s.toBasis.det b₂| := by
    rw [← abs_mul, Basis.det_mul_det]
  rw [hgram b₁ hb₁, hgram b₂ hb₂, one_mul] at hmul
  exact hmul

variable (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
  (ι : InnerStructure C)

/-- Any two `ι i`-orthonormal bases of `C.X i` have transition determinant of absolute value `1`. -/
theorem abs_det_eq_one_of_orthonormal_chain (i : ℤ) {n : ℕ}
    (b₁ b₂ : Module.Basis (Fin n) ℝ (C.X i))
    (hb₁ : Orthonormal ℝ (fun k ↦ (EquippedTerm.ofChain (b₁ k) : EquippedTerm ι i)))
    (hb₂ : Orthonormal ℝ (fun k ↦ (EquippedTerm.ofChain (b₂ k) : EquippedTerm ι i))) :
    |b₁.det b₂| = 1 := by
  have hmap : ((b₁.map (toEquippedLinearEquiv ι i)).det
      (b₂.map (toEquippedLinearEquiv ι i))) = b₁.det b₂ := by
    rw [Module.Basis.det_map]
    rfl
  rw [← hmap]
  refine abs_det_eq_one_of_orthonormal _ _ ?_ ?_
  · convert hb₁ using 1; ext k; simp
  · convert hb₂ using 1; ext k; simp

/-- Inner product core on `C.homology i` transported from `harmonicSubspace C ι i` along
`harmonicHomologyEquiv C ι i`. -/
@[instance_reducible]
def homologyInnerCore (i : ℤ) : InnerProductSpace.Core ℝ (C.homology i) where
  inner x y := (ι i).inner ((harmonicHomologyEquiv C ι i).symm x).1
    ((harmonicHomologyEquiv C ι i).symm y).1
  conj_inner_symm _ _ := (ι i).conj_inner_symm _ _
  re_inner_nonneg _ := (ι i).re_inner_nonneg _
  add_left _ _ _ := by simp only [map_add, Submodule.coe_add]; exact (ι i).add_left _ _ _
  smul_left _ _ _ := by
    simp only [map_smul, Submodule.coe_smul_of_tower]; exact (ι i).smul_left _ _ _
  definite x hx := (harmonicHomologyEquiv C ι i).symm.injective
    (Subtype.ext (((ι i).definite _ hx).trans (by simp)))

/-- Predicate stating that `ω i` is an `ι i`-orthonormal basis of `C.X i` in every degree `i`. -/
def IsOrthonormalChainBasis (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (ι : InnerStructure C)
    {n : ℤ → ℕ} (ω : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i)) : Prop :=
  ∀ i : ℤ, Orthonormal ℝ (fun k ↦ (EquippedTerm.ofChain (ω i k) : EquippedTerm ι i))

omit [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] in
@[simp]
theorem isOrthonormalChainBasis_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ} {ι : InnerStructure C}
    {n : ℤ → ℕ} {ω : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i)} :
    IsOrthonormalChainBasis C ι ω ↔
      ∀ i : ℤ, Orthonormal ℝ (fun k ↦ (EquippedTerm.ofChain (ω i k) : EquippedTerm ι i)) := by
  rfl

/-- Predicate stating that `h i` is an orthonormal basis of `C.homology i` with respect to the
inner product transported from `harmonicSubspace C ι i`. -/
def IsOrthonormalHomologyBasis {m : ℤ → ℕ}
    (h : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i)) : Prop :=
  ∀ i : ℤ, Orthonormal ℝ (fun k ↦
    (EquippedTerm.ofChain ((harmonicHomologyEquiv C ι i).symm (h i k)).1 : EquippedTerm ι i))

@[simp]
theorem isOrthonormalHomologyBasis_iff {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] {ι : InnerStructure C} {m : ℤ → ℕ}
    {h : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i)} :
    IsOrthonormalHomologyBasis C ι h ↔
      ∀ i : ℤ, Orthonormal ℝ (fun k ↦
        (EquippedTerm.ofChain ((harmonicHomologyEquiv C ι i).symm (h i k)).1 :
          EquippedTerm ι i)) := by
  rfl

/-- Canonical `ι i`-orthonormal basis of `C.X i` transported from `stdOrthonormalBasis`. -/
def orthonormalChainBasis (i : ℤ) :
    Module.Basis (Fin (Module.finrank ℝ (C.X i))) ℝ (C.X i) :=
  ((stdOrthonormalBasis ℝ (EquippedTerm ι i)).toBasis.map
    (toEquippedLinearEquiv ι i).symm).reindex
      (finCongr (toEquippedLinearEquiv ι i).symm.finrank_eq)

/-- `orthonormalChainBasis C ι` is an `ι`-orthonormal chain basis. -/
theorem isOrthonormalChainBasis_orthonormalChainBasis :
    IsOrthonormalChainBasis C ι (orthonormalChainBasis C ι) := by
  rw [isOrthonormalChainBasis_iff]
  intro i
  convert ((stdOrthonormalBasis ℝ (EquippedTerm ι i)).reindex
    (finCongr (toEquippedLinearEquiv ι i).symm.finrank_eq)).orthonormal using 1
  ext k
  simp [orthonormalChainBasis]

/-- Canonical `ι`-orthonormal basis of `C.homology i` transported from an orthonormal basis of
`harmonicSubspace C ι i`. -/
def orthonormalHomologyBasis (i : ℤ) :
    Module.Basis (Fin (Module.finrank ℝ (C.homology i))) ℝ (C.homology i) :=
  let H' : Submodule ℝ (EquippedTerm ι i) :=
    (harmonicSubspace C ι i).map (toEquippedLinearEquiv ι i).toLinearMap
  let e : H' ≃ₗ[ℝ] C.homology i :=
    ((toEquippedLinearEquiv ι i).submoduleMap (harmonicSubspace C ι i)).symm.trans
      (harmonicHomologyEquiv C ι i)
  ((stdOrthonormalBasis ℝ H').toBasis.map e).reindex (finCongr e.finrank_eq)

/-- `orthonormalHomologyBasis C ι` is an `ι`-orthonormal homology basis. -/
theorem isOrthonormalHomologyBasis_orthonormalHomologyBasis :
    IsOrthonormalHomologyBasis C ι (orthonormalHomologyBasis C ι) := by
  rw [isOrthonormalHomologyBasis_iff]
  intro i
  let H' : Submodule ℝ (EquippedTerm ι i) :=
    (harmonicSubspace C ι i).map (toEquippedLinearEquiv ι i).toLinearMap
  let e : H' ≃ₗ[ℝ] C.homology i :=
    ((toEquippedLinearEquiv ι i).submoduleMap (harmonicSubspace C ι i)).symm.trans
      (harmonicHomologyEquiv C ι i)
  have hon_sub := ((stdOrthonormalBasis ℝ H').reindex (finCongr e.finrank_eq)).orthonormal
  convert (H'.subtypeₗᵢ.orthonormal_comp_iff).mpr hon_sub using 1
  ext k
  have hk : orthonormalHomologyBasis C ι i k =
      e ((stdOrthonormalBasis ℝ H').reindex (finCongr e.finrank_eq) k) := by
    dsimp only [orthonormalHomologyBasis, H', e]
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, OrthonormalBasis.reindex_apply,
      OrthonormalBasis.coe_toBasis]
  rw [hk]
  have hsymm : (harmonicHomologyEquiv C ι i).symm
      (e ((stdOrthonormalBasis ℝ H').reindex (finCongr e.finrank_eq) k)) =
      ((toEquippedLinearEquiv ι i).submoduleMap (harmonicSubspace C ι i)).symm
        ((stdOrthonormalBasis ℝ H').reindex (finCongr e.finrank_eq) k) := by
    dsimp only [e]
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [hsymm]
  simp

/-- Metric Reidemeister torsion `τ(C, ι)` of a finite-dimensional real chain complex `C` equipped
with an inner product structure `ι`, computed in `ι`-orthonormal bases of `C.X i` and
`C.homology i`. -/
def metricReidemeisterTorsion : ℝ :=
  reidemeisterTorsion C (orthonormalChainBasis C ι) (orthonormalHomologyBasis C ι)

theorem metricReidemeisterTorsion_def :
    metricReidemeisterTorsion C ι =
      reidemeisterTorsion C (orthonormalChainBasis C ι) (orthonormalHomologyBasis C ι) := by
  rfl

/-- For a bounded finite-dimensional real chain complex, `metricReidemeisterTorsion C ι > 0`. -/
theorem metricReidemeisterTorsion_pos (hC : HasBoundedSupport C) :
    0 < metricReidemeisterTorsion C ι := by
  rw [metricReidemeisterTorsion_def]
  exact reidemeisterTorsion_pos C _ _ (hasBoundedSupport_iff.mp hC)

/-- Independence of orthonormal bases: for any `ι`-orthonormal chain bases `ω` and
`ι`-orthonormal homology bases `h`, `reidemeisterTorsion C ω h = metricReidemeisterTorsion C ι`. -/
theorem metricReidemeisterTorsion_eq_of_orthonormal {n m : ℤ → ℕ}
    (ω : ∀ i, Module.Basis (Fin (n i)) ℝ (C.X i))
    (h : ∀ i, Module.Basis (Fin (m i)) ℝ (C.homology i))
    (hω : IsOrthonormalChainBasis C ι ω)
    (hh : IsOrthonormalHomologyBasis C ι h) :
    reidemeisterTorsion C ω h = metricReidemeisterTorsion C ι := by
  have hn_fin : n = fun i ↦ Module.finrank ℝ (C.X i) := funext fun i ↦ by
    rw [finrank_eq_card_basis (ω i), Fintype.card_fin]
  have hm_fin : m = fun i ↦ Module.finrank ℝ (C.homology i) := funext fun i ↦ by
    rw [finrank_eq_card_basis (h i), Fintype.card_fin]
  subst hn_fin hm_fin
  rw [metricReidemeisterTorsion_def]
  by_cases hC : HasBoundedSupport C
  swap
  · have hfin_inf : ¬{i : ℤ | Module.finrank ℝ (C.X i) ≠ 0}.Finite := by
      simpa [hasBoundedSupport_iff] using hC
    rw [reidemeisterTorsion_def, reidemeisterTorsion_def,
      C.reidemeisterTorsionWithHomology_of_not_finite ω h hfin_inf,
      C.reidemeisterTorsionWithHomology_of_not_finite _ _ hfin_inf]
  classical
  have hfC := hasBoundedSupport_iff.mp hC
  let ω₀ := orthonormalChainBasis C ι
  let h₀ := orthonormalHomologyBasis C ι
  have hpos1 : 0 < reidemeisterTorsion C ω h := reidemeisterTorsion_pos C ω h hfC
  have hpos0 : 0 < reidemeisterTorsion C ω₀ h₀ := reidemeisterTorsion_pos C ω₀ h₀ hfC
  rw [← Real.exp_log hpos1, ← Real.exp_log hpos0]
  congr 1
  let S : Finset ℤ := hfC.toFinset
  have hS : ∀ i ∉ S, Module.finrank ℝ (C.X i) = 0 := fun i hi ↦ by
    by_contra hni; exact hi (hfC.mem_toFinset.mpr hni)
  rw [log_reidemeisterTorsion_basis_change C ω₀ ω h₀ h S hS]
  suffices ∑ i ∈ S, (-1 : ℝ) ^ i * (Real.log |(ω i).det (ω₀ i)| + Real.log |(h₀ i).det (h i)|) = 0
    by linarith
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdet_ω : |(ω i).det (ω₀ i)| = 1 :=
    abs_det_eq_one_of_orthonormal_chain C ι i (ω i) (ω₀ i) (isOrthonormalChainBasis_iff.mp hω i)
      (isOrthonormalChainBasis_iff.mp (isOrthonormalChainBasis_orthonormalChainBasis C ι) i)
  have hdet_h : |(h₀ i).det (h i)| = 1 := by
    let H' : Submodule ℝ (EquippedTerm ι i) :=
      (harmonicSubspace C ι i).map (toEquippedLinearEquiv ι i).toLinearMap
    let e : C.homology i ≃ₗ[ℝ] H' :=
      (harmonicHomologyEquiv C ι i).symm.trans
        ((toEquippedLinearEquiv ι i).submoduleMap (harmonicSubspace C ι i))
    have hmap : ((h₀ i).map e).det ((h i).map e) = (h₀ i).det (h i) := by
      rw [Module.Basis.det_map]; congr 1; ext k; simp
    rw [← hmap]
    have hcoe : ∀ x : C.homology i,
        (e x : EquippedTerm ι i) =
          EquippedTerm.ofChain ((harmonicHomologyEquiv C ι i).symm x).1 := fun _ ↦ rfl
    refine abs_det_eq_one_of_orthonormal _ _ ?_ ?_
    · rw [← H'.subtypeₗᵢ.orthonormal_comp_iff]
      convert isOrthonormalHomologyBasis_iff.mp
        (isOrthonormalHomologyBasis_orthonormalHomologyBasis C ι) i using 1
      funext k; exact hcoe (h₀ i k)
    · rw [← H'.subtypeₗᵢ.orthonormal_comp_iff]
      convert isOrthonormalHomologyBasis_iff.mp hh i using 1
      funext k; exact hcoe (h i k)
  simp [hdet_ω, hdet_h]

private theorem orthonormal_inv_sqrt_smul {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    {ι ι' : InnerStructure C} {i : ℤ} {c : ℝ} (hc : 0 < c)
    (hscale : ∀ u v : C.X i, (ι' i).inner u v = c * (ι i).inner u v) {k : ℕ} {v : Fin k → C.X i}
    (hv : Orthonormal ℝ (fun j ↦ (EquippedTerm.ofChain (v j) : EquippedTerm ι i))) :
    Orthonormal ℝ (fun j ↦ (EquippedTerm.ofChain ((Real.sqrt c)⁻¹ • v j) : EquippedTerm ι' i)) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro a b
  have hab := hv a b
  rw [inner_ofChain] at hab
  rw [ofChain_smul, ofChain_smul, real_inner_smul_left, real_inner_smul_right, inner_ofChain,
    hscale, hab]
  split_ifs
  · have hsq := Real.mul_self_sqrt hc.le
    field_simp [(Real.sqrt_pos.mpr hc).ne']
    linarith
  · ring

/-- Rescaling formula for `metricReidemeisterTorsion`: if
`(ι' i).inner u v = c i * (ι i).inner u v` with `c i > 0` on a finite set `S` containing
`finrankSupport C.X`, then
`τ(C, ι') = τ(C, ι) * ∏_{i ∈ S} c_i^{(1/2) (-1)^i (dim C_i - dim H_i(C))}`. -/
theorem metricReidemeisterTorsion_rescale {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι ι' : InnerStructure C)
    (S : Finset ℤ) (hS : GradedObject.finrankSupport C.X ⊆ S)
    {c : ℤ → ℝ} (hc : ∀ i ∈ S, 0 < c i)
    (hscale : ∀ i ∈ S, ∀ u v : C.X i, (ι' i).inner u v = c i * (ι i).inner u v) :
    metricReidemeisterTorsion C ι' =
      metricReidemeisterTorsion C ι *
        ∏ i ∈ S, (c i) ^
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ i *
            ((Module.finrank ℝ (C.X i) : ℝ) - (Module.finrank ℝ (C.homology i) : ℝ))) := by
  classical
  have hfC : {i : ℤ | Module.finrank ℝ (C.X i) ≠ 0}.Finite := S.finite_toSet.subset hS
  have hS_zero : ∀ i ∉ S, Module.finrank ℝ (C.X i) = 0 :=
    (GradedObject.finrankSupport_subset_iff C.X S).mp hS
  let c' : ℤ → ℝ := fun i ↦ if i ∈ S then c i else 1
  have hc'_pos : ∀ i : ℤ, 0 < c' i := fun i ↦ by by_cases hi : i ∈ S <;> simp [c', hi, hc i]
  have hscale_all : ∀ (i : ℤ) (u v : C.X i), (ι' i).inner u v = c' i * (ι i).inner u v := by
    intro i u v
    by_cases hi : i ∈ S
    · simp [c', hi, hscale i hi u v]
    · have : Subsingleton (C.X i) := finrank_zero_iff.mp (hS_zero i hi)
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0, inner_zero_left_core,
        inner_zero_left_core, mul_zero]
  have hharm_eq : ∀ i : ℤ, harmonicSubspace C ι' i = harmonicSubspace C ι i := fun i ↦ by
    ext u
    simp only [mem_harmonicSubspace_iff_mem_cycles_and_ortho, hscale_all, mul_eq_zero,
      (hc'_pos i).ne', false_or]
  have hsymm_val : ∀ (i : ℤ) (x : C.homology i),
      ((harmonicHomologyEquiv C ι' i).symm x).1 = ((harmonicHomologyEquiv C ι i).symm x).1 := by
    intro i x
    let y : harmonicSubspace C ι i := (harmonicHomologyEquiv C ι i).symm x
    let y' : harmonicSubspace C ι' i := ⟨y.1, (hharm_eq i).symm ▸ y.2⟩
    have hy' : harmonicHomologyEquiv C ι' i y' = x := by
      have heq_cyc : harmonicToCycles C ι' i y' = harmonicToCycles C ι i y :=
        C.moduleCat_iCycles_injective (n := i) (by simp [y'])
      rw [harmonicHomologyEquiv_apply, heq_cyc, ← harmonicHomologyEquiv_apply,
        LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).mpr hy'.symm)
  let uUnit : ∀ i : ℤ, ℝˣ := fun i ↦
    Units.mk0 (Real.sqrt (c' i))⁻¹ (inv_ne_zero (Real.sqrt_pos.mpr (hc'_pos i)).ne')
  let ω := orthonormalChainBasis C ι
  let h := orthonormalHomologyBasis C ι
  let ω' := fun i ↦ (ω i).unitsSMul (fun _ ↦ uUnit i)
  let h' := fun i ↦ (h i).unitsSMul (fun _ ↦ uUnit i)
  have hω'_on : IsOrthonormalChainBasis C ι' ω' := by
    rw [isOrthonormalChainBasis_iff]
    intro i
    have h0 := isOrthonormalChainBasis_iff.mp (isOrthonormalChainBasis_orthonormalChainBasis C ι) i
    convert orthonormal_inv_sqrt_smul (hc'_pos i) (hscale_all i) h0 using 1
    ext k
    simp [ω', ω, uUnit, Module.Basis.unitsSMul_apply, Units.smul_def]
  have hh'_on : IsOrthonormalHomologyBasis C ι' h' := by
    rw [isOrthonormalHomologyBasis_iff]
    intro i
    have h0 := isOrthonormalHomologyBasis_iff.mp
      (isOrthonormalHomologyBasis_orthonormalHomologyBasis C ι) i
    convert orthonormal_inv_sqrt_smul (hc'_pos i) (hscale_all i) h0 using 1
    ext k
    simp [h', h, uUnit, hsymm_val, Module.Basis.unitsSMul_apply, Units.smul_def, map_smul]
  rw [← metricReidemeisterTorsion_eq_of_orthonormal C ι' ω' h' hω'_on hh'_on,
    ← metricReidemeisterTorsion_eq_of_orthonormal C ι ω h
      (isOrthonormalChainBasis_orthonormalChainBasis C ι)
      (isOrthonormalHomologyBasis_orthonormalHomologyBasis C ι)]
  have hpos' : 0 < reidemeisterTorsion C ω' h' := reidemeisterTorsion_pos C ω' h' hfC
  have hpos : 0 < reidemeisterTorsion C ω h := reidemeisterTorsion_pos C ω h hfC
  rw [← Real.exp_log hpos', ← Real.exp_log hpos,
    log_reidemeisterTorsion_basis_change C ω ω' h h' S hS_zero, Real.exp_add, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hci : c' i = c i := ite_eq_left_iff.mpr fun hni ↦ absurd hi hni
  have hc_pos : 0 < c i := hc i hi
  have hself_ω : |(ω i).det (ω' i)| = ((Real.sqrt (c i)) ^ Module.finrank ℝ (C.X i))⁻¹ := by
    simp [ω', Module.Basis.det_unitsSMul_self, uUnit, hci,
      abs_of_pos (Real.sqrt_pos.mpr hc_pos)]
  have hdet_ω : |(ω' i).det (ω i)| = (Real.sqrt (c i)) ^ Module.finrank ℝ (C.X i) := by
    have hmul : |(ω' i).det (ω i)| * |(ω i).det (ω' i)| = 1 := by
      rw [← abs_mul, Basis.det_mul_det, Basis.det_self, abs_one]
    rw [hself_ω] at hmul
    exact eq_of_mul_inv_eq_one hmul
  have hdet_h : |(h i).det (h' i)| = ((Real.sqrt (c i)) ^ Module.finrank ℝ (C.homology i))⁻¹ := by
    simp [h', Module.Basis.det_unitsSMul_self, uUnit, hci,
      abs_of_pos (Real.sqrt_pos.mpr hc_pos)]
  rw [hdet_ω, hdet_h, Real.log_pow, Real.log_inv, Real.log_pow, Real.log_sqrt hc_pos.le,
    Real.rpow_def_of_pos hc_pos]
  congr 1; ring

/-- Uniform rescaling invariance of `metricReidemeisterTorsion`: if
`(ι' i).inner = c * (ι i).inner` for the same constant `c > 0` across all degrees, then
`τ(C, ι') = τ(C, ι)`. -/
theorem metricReidemeisterTorsion_const_rescale {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (hC : HasBoundedSupport C)
    (ι ι' : InnerStructure C) {c : ℝ} (hc : 0 < c)
    (hscale : ∀ (i : ℤ) (u v : C.X i), (ι' i).inner u v = c * (ι i).inner u v) :
    metricReidemeisterTorsion C ι' = metricReidemeisterTorsion C ι := by
  classical
  have hfC := hasBoundedSupport_iff.mp hC
  let S : Finset ℤ := hfC.toFinset
  have hS : GradedObject.finrankSupport C.X ⊆ S := fun i hi ↦ hfC.mem_toFinset.mpr hi
  rw [metricReidemeisterTorsion_rescale ι ι' S hS (fun _ _ ↦ hc) (fun i _ ↦ hscale i)]
  suffices ∏ i ∈ S, c ^ ((1 / 2 : ℝ) * (-1 : ℝ) ^ i *
      ((Module.finrank ℝ (C.X i) : ℝ) - (Module.finrank ℝ (C.homology i) : ℝ))) = 1 by
    rw [this, mul_one]
  simp_rw [Real.rpow_def_of_pos hc, ← Real.exp_sum, ← Finset.mul_sum]
  have hchi := eulerChar_eq_homologyEulerChar C hC
  have hsuppH : GradedObject.finrankSupport (fun i ↦ C.homology i) ⊆ S := fun i hi ↦ by
    by_contra hni
    exact hi (Nat.eq_zero_of_le_zero ((GradedObject.finrankSupport_subset_iff C.X S).mp
      hS i hni ▸ C.finrank_homology_le_finrank_X i))
  rw [C.eulerChar_eq_sum_finSet_of_finrankSupport_subset S hS,
    C.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset S hsuppH] at hchi
  have hchi_real :
      (∑ i ∈ S, (-1 : ℝ) ^ i * (Module.finrank ℝ (C.X i) : ℝ)) =
        ∑ i ∈ S, (-1 : ℝ) ^ i * (Module.finrank ℝ (C.homology i) : ℝ) := by
    have hcast : ((∑ i ∈ S, ((ComplexShape.down ℤ).χ i : ℤ) * Module.finrank ℝ (C.X i) : ℤ) : ℝ) =
        ((∑ i ∈ S, ((ComplexShape.down ℤ).χ i : ℤ) * Module.finrank ℝ (C.homology i) : ℤ) : ℝ) :=
      congrArg Int.cast hchi
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ComplexShape.eulerCharSignsDownInt_χ,
      negOnePow_coe_real] at hcast
    exact hcast
  have hexp0 : ∑ i ∈ S, (1 / 2 : ℝ) * (-1 : ℝ) ^ i *
      ((Module.finrank ℝ (C.X i) : ℝ) - (Module.finrank ℝ (C.homology i) : ℝ)) = 0 := by
    have : ∑ i ∈ S, (1 / 2 : ℝ) * (-1 : ℝ) ^ i *
        ((Module.finrank ℝ (C.X i) : ℝ) - (Module.finrank ℝ (C.homology i) : ℝ)) =
      (1 / 2 : ℝ) * ((∑ i ∈ S, (-1 : ℝ) ^ i * (Module.finrank ℝ (C.X i) : ℝ)) -
        (∑ i ∈ S, (-1 : ℝ) ^ i * (Module.finrank ℝ (C.homology i) : ℝ))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, hchi_real, sub_self, mul_zero]
  rw [hexp0, mul_zero, Real.exp_zero]

end MetricReidemeisterTorsion

end ReidemeisterTorsion

end Papers.arxiv_2012_07302

end
end
