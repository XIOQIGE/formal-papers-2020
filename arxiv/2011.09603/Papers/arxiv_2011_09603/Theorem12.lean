module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Sharafutdinov, "Killing tensor
   fields of third rank on a two-dimensional Riemannian torus", arXiv:2011.09603v1,
   https://arxiv.org/abs/2011.09603. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09603.FourierKilling
public import Papers.arxiv_2011_09603.TrilinearSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Reduction of Shift-Invariant Killing Metrics and Theorem 1.2

Formalization of Section 3 of Sharafutdinov's paper (`arXiv:2011.09603v1`) on third-rank Killing
tensor fields on two-dimensional Riemannian tori, proving Theorem 1.2 in both its quadratic
Fourier-system form Eq. (1.6) and its nonlocal pseudodifferential Wirtinger form Eq. (1.8)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_09603.fourierKillingKernel_eq_re`,
  `Papers.arxiv_2011_09603.fourierKillingKernel_mul_left`,
  `Papers.arxiv_2011_09603.satisfiesFourierKillingSystem_comp_mulLeft`,
  `Papers.arxiv_2011_09603.isOneDimensionalPeriodic_comp_mulLeft`: complex similarity invariance.
* `Papers.arxiv_2011_09603.exists_normalized_basis_with_unit_real`,
  `Papers.arxiv_2011_09603.three_line_lattice_params`: normalized dual-lattice basis
  `(1, b + i d)` and integer generators `(p₁, p₂)`, `(q₁, q₂)` of the three spectral lines.
* `Papers.arxiv_2011_09603.theorem_1_2`, `Papers.arxiv_2011_09603.theorem_1_2_pseudodiff`:
  Theorem 1.2 for Eqs. (1.6) and (1.8).

## Source correspondence

* Eqs. (3.2)–(3.8): `exists_normalized_basis_with_unit_real`,
  `three_line_lattice_params`.
* Eqs. (3.9)–(3.42): `psi1Kernel_div_d_line0`, `psi1Kernel_div_d_line1`,
  `psi1Kernel_div_d_line2`, `three_line_master_eq`, `three_line_A1_A2_eq_zero`.
* Eqs. (3.43)–(3.56): `three_line_version1`, `three_line_version2`,
  `three_line_version3`, `not_three_active_lines_normalized`.
* Theorem 1.2: `theorem_1_2`, `theorem_1_2_pseudodiff`.
-/

public section

open Complex Filter Function Module Set Submodule Topology
open scoped ContDiff ComplexConjugate Pointwise Real RealInnerProductSpace

namespace Papers.arxiv_2011_09603

/-! ### Complex similarity invariance (rotations and homotheties) -/

/-- Complex multiplication `z ↦ w * z` as a real continuous linear equivalence for `w ≠ 0`. -/
noncomputable def mulLeftCLE (w : ℂ) (hw : w ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ({ toFun := fun z ↦ w * z, invFun := fun z ↦ w⁻¹ * z, map_add' := mul_add w,
     map_smul' := fun r x ↦ by simp [real_smul]; ring,
     left_inv := fun z ↦ by simp [← mul_assoc, inv_mul_cancel₀ hw],
     right_inv := fun z ↦ by simp [← mul_assoc, mul_inv_cancel₀ hw] } :
      ℂ ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv

/-- Unfolding lemma for `mulLeftCLE`. -/
theorem mulLeftCLE_apply (w : ℂ) (hw : w ≠ 0) (z : ℂ) : mulLeftCLE w hw z = w * z := by rfl

/-- Inverse evaluation for `mulLeftCLE`. -/
theorem mulLeftCLE_symm_apply (w : ℂ) (hw : w ≠ 0) (z : ℂ) :
    (mulLeftCLE w hw).symm z = w⁻¹ * z := by rfl

/-- Complex-algebraic formula for `fourierKillingKernel`:
`fourierKillingKernel c₁ c₂ n k = -(conj (c₁ + i c₂) * n * k²) .re / normSq k`. -/
theorem fourierKillingKernel_eq_re (c₁ c₂ : ℝ) (n k : ℂ) :
    fourierKillingKernel c₁ c₂ n k =
      -(conj ((c₁ : ℂ) + Complex.I * c₂) * n * k ^ 2).re / Complex.normSq k := by
  rw [fourierKillingKernel_def, Complex.normSq_apply]
  simp only [map_add, conj_ofReal, map_mul, conj_I, sq, mul_re, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, neg_re, neg_im, Complex.I_re, Complex.I_im]; ring

/-- Similarity transformation of `fourierKillingKernel` under `n ↦ u * n, k ↦ u * k` (`u ≠ 0`). -/
theorem fourierKillingKernel_mul_left (c₁ c₂ : ℝ) {u : ℂ} (hu : u ≠ 0) (n k : ℂ) :
    let c' : ℂ := ((c₁ : ℂ) + Complex.I * c₂) * (u / conj u ^ 2)
    fourierKillingKernel c'.re c'.im (u * n) (u * k) = fourierKillingKernel c₁ c₂ n k := by
  intro c'
  rw [fourierKillingKernel_eq_re, fourierKillingKernel_eq_re,
    show (c'.re : ℂ) + Complex.I * c'.im = c' by rw [mul_comm Complex.I, Complex.re_add_im]]
  have hnum : conj c' * (u * n) * (u * k) ^ 2 =
      ((Complex.normSq u : ℝ) : ℂ) * (conj ((c₁ : ℂ) + Complex.I * c₂) * n * k ^ 2) := by
    simp only [c', map_mul, map_div₀, map_pow, conj_conj]
    rw [Complex.normSq_eq_conj_mul_self]; field_simp [hu]
  rw [hnum, Complex.re_ofReal_mul, map_mul Complex.normSq u k, neg_div, neg_div,
    mul_div_mul_left _ _ (Complex.normSq_pos.mpr hu).ne']

/-- One-dimensional periodicity transfers back along `z ↦ w * z` for any `w ≠ 0`. -/
theorem isOneDimensionalPeriodic_comp_mulLeft {Γ : Submodule ℤ ℂ} {w : ℂ} (hw : w ≠ 0)
    {lam : ℂ → ℝ} (hper : IsLatticePeriodic Γ lam)
    (h1D : IsOneDimensionalPeriodic (ZLattice.comap ℝ Γ (mulLeftCLE w hw).toLinearMap)
      (fun z ↦ lam (w * z))) :
    IsOneDimensionalPeriodic Γ lam := by
  obtain ⟨-, μ, α, β, hμ, hval⟩ := isOneDimensionalPeriodic_iff.mp h1D
  refine isOneDimensionalPeriodic_iff.mpr ⟨hper, μ,
    α * w⁻¹.re + β * w⁻¹.im, -α * w⁻¹.im + β * w⁻¹.re, hμ, fun z ↦ ?_⟩
  have h := hval (w⁻¹ * z); rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul] at h
  rw [h]; congr 1; simp only [mul_re, mul_im]; ring

private theorem inner_conj_mul_inv_mul {w : ℂ} (hw : w ≠ 0) (k γ : ℂ) :
    ⟪conj w * k, w⁻¹ * γ⟫ = ⟪k, γ⟫ := by
  rw [Complex.inner, Complex.inner]; congr 1; simp only [map_mul, conj_conj]; field_simp [hw]

private theorem mem_dualLattice2Pi_comap_mulLeftCLE {Γ : Submodule ℤ ℂ} {w : ℂ} (hw : w ≠ 0)
    (k : ℂ) :
    conj w * k ∈ dualLattice2Pi (ZLattice.comap ℝ Γ (mulLeftCLE w hw).toLinearMap) ↔
      k ∈ dualLattice2Pi Γ := by
  rw [mem_dualLattice2Pi_iff_inner, mem_dualLattice2Pi_iff_inner]
  refine ⟨fun h γ hγ ↦ ?_, fun h γ' hγ' ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h (w⁻¹ * γ) (by
      rw [ZLattice.mem_comap]; change w * (w⁻¹ * γ) ∈ Γ
      rwa [← mul_assoc, mul_inv_cancel₀ hw, one_mul])
    exact ⟨m, by rwa [inner_conj_mul_inv_mul hw] at hm⟩
  · obtain ⟨m, hm⟩ := h (w * γ') (by simpa [ZLattice.mem_comap, mulLeftCLE] using hγ')
    have h1 := inner_conj_mul_inv_mul hw k (w * γ')
    rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul] at h1; exact ⟨m, h1.trans hm⟩

private theorem isLatticePeriodic_comp_mulLeft {α : Type*} {Γ : Submodule ℤ ℂ} {w : ℂ}
    (hw : w ≠ 0) {f : ℂ → α} (hf : IsLatticePeriodic Γ f) :
    IsLatticePeriodic (ZLattice.comap ℝ Γ (mulLeftCLE w hw).toLinearMap) (fun z ↦ f (w * z)) :=
  isLatticePeriodic_iff.mpr fun γ hγ z ↦ by
    rw [mul_add]; exact isLatticePeriodic_iff.mp hf (w * γ)
      (by simpa [ZLattice.mem_comap, mulLeftCLE] using hγ) (w * z)

section SimilarityInvariance

variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

private theorem fourierCoeffLattice_comp_mulLeft {w : ℂ} (hw : w ≠ 0) {f : ℂ → ℂ}
    (hf : IsLatticePeriodic Γ f) (k : ℂ) :
    fourierCoeffLattice (ZLattice.comap ℝ Γ (mulLeftCLE w hw).toLinearMap)
        (fun z ↦ f (w * z)) (conj w * k) =
      fourierCoeffLattice Γ f k := by
  let e := mulLeftCLE w hw; let Γ' := ZLattice.comap ℝ Γ e.toLinearMap
  have hper' := isLatticePeriodic_comp_mulLeft hw hf
  by_cases hk : k ∈ dualLattice2Pi Γ
  · have hk' : conj w * k ∈ dualLattice2Pi Γ' := (mem_dualLattice2Pi_comap_mulLeftCLE hw k).mpr hk
    let b := stdBasis Γ; let b' := b.ofZLatticeComap ℝ Γ e.toLinearEquiv
    have hn := inner_eq_two_pi_mul_dualLatticeBasis_equivFun b ⟨k, hk⟩
    have hb'_coe (i : Fin 2) : (b' i : ℂ) = w⁻¹ * (b i : ℂ) := rfl
    have htd : torusDescent b' (fun z ↦ f (w * z)) = torusDescent b f := by
      ext u; obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe u
      rw [torusDescent_coe b' hper' x, torusDescent_coe b hf x]; congr 1
      rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        b.ofZLatticeBasis_apply ℝ Γ 0, b.ofZLatticeBasis_apply ℝ Γ 1,
        b'.ofZLatticeBasis_apply ℝ Γ' 0, b'.ofZLatticeBasis_apply ℝ Γ' 1, hb'_coe 0, hb'_coe 1]
      simp only [real_smul]; field_simp [hw]
    rw [fourierCoeffLattice_eq_mFourierCoeff b' hper' hk' fun i ↦ by
          rw [hb'_coe i, inner_conj_mul_inv_mul hw, hn i],
      fourierCoeffLattice_eq_mFourierCoeff b hf hk hn, htd]
  · rw [fourierCoeffLattice_of_notMem Γ' _ (mt (mem_dualLattice2Pi_comap_mulLeftCLE hw k).mp hk),
      fourierCoeffLattice_of_notMem Γ _ hk]

private theorem mem_latticeSpectrum_comp_mulLeft {w : ℂ} (hw : w ≠ 0) {lam : ℂ → ℝ}
    (hper : IsLatticePeriodic Γ lam) (k : ℂ) :
    conj w * k ∈ latticeSpectrum (ZLattice.comap ℝ Γ (mulLeftCLE w hw).toLinearMap)
        (fun z ↦ (lam (w * z) : ℂ)) ↔
      k ∈ latticeSpectrum Γ (fun z ↦ (lam z : ℂ)) := by
  simp only [mem_latticeSpectrum_iff, mem_dualLattice2Pi_comap_mulLeftCLE hw,
    fourierCoeffLattice_comp_mulLeft hw hper.ofReal]

/-- Rotation and homothety invariance of the quadratic Fourier Killing system under `z ↦ w * z`. -/
theorem satisfiesFourierKillingSystem_comp_mulLeft {w : ℂ} (hw : w ≠ 0) {lam : ℂ → ℝ}
    (hper : IsLatticePeriodic Γ lam) {a₁ a₂ c₁ c₂ : ℝ}
    (hsol : SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam) :
    let u : ℂ := conj w
    let c' : ℂ := ((c₁ : ℂ) + Complex.I * c₂) * (u / conj u ^ 2)
    let a' : ℂ := ((a₁ : ℂ) + Complex.I * a₂) * (conj u)⁻¹
    SatisfiesFourierKillingSystem (ZLattice.comap ℝ Γ (mulLeftCLE w hw).toLinearMap)
      a'.re a'.im c'.re c'.im (fun z ↦ lam (w * z)) := by
  intro u c' a'; rw [satisfiesFourierKillingSystem_def] at hsol ⊢; intro n'
  let Γ' := ZLattice.comap ℝ Γ (mulLeftCLE w hw).toLinearMap
  have hu : u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw
  have hmem_inv {z : ℂ} (hz : z ∈ dualLattice2Pi Γ') : u⁻¹ * z ∈ dualLattice2Pi Γ := by
    rw [← mem_dualLattice2Pi_comap_mulLeftCLE hw]
    rwa [show conj w * (u⁻¹ * z) = z by change u * (u⁻¹ * z) = z; field_simp [hu]]
  let n : dualLattice2Pi Γ := ⟨u⁻¹ * n'.1, hmem_inv n'.2⟩
  have hn' : n'.1 = u * n.1 := by dsimp only [n]; field_simp [hu]
  let eqv : {k : dualLattice2Pi Γ' // k ≠ 0} ≃ {k : dualLattice2Pi Γ // k ≠ 0} :=
    { toFun := fun k ↦ ⟨⟨u⁻¹ * k.1.1, hmem_inv k.1.2⟩, fun h0 ↦ k.2 (Subtype.ext <|
        (mul_eq_zero.mp (congrArg Subtype.val h0)).resolve_left (inv_ne_zero hu))⟩
      invFun := fun k ↦ ⟨⟨u * k.1.1, (mem_dualLattice2Pi_comap_mulLeftCLE hw k.1.1).mpr k.1.2⟩,
        fun h0 ↦ k.2 (Subtype.ext <| (mul_eq_zero.mp (congrArg Subtype.val h0)).resolve_left hu)⟩
      left_inv := fun k ↦ Subtype.ext (Subtype.ext <| by simp [← mul_assoc, mul_inv_cancel₀ hu])
      right_inv := fun k ↦ Subtype.ext (Subtype.ext <| by simp [← mul_assoc, inv_mul_cancel₀ hu]) }
  have hlin : a'.re * n'.1.re + a'.im * n'.1.im = a₁ * n.1.re + a₂ * n.1.im := by
    rw [show a'.re * n'.1.re + a'.im * n'.1.im = (conj a' * n'.1).re by simp [mul_re],
      show a₁ * n.1.re + a₂ * n.1.im = (conj ((a₁ : ℂ) + Complex.I * a₂) * n.1).re by
        simp [mul_re, mul_im], hn']
    congr 1; simp only [a', map_mul, map_inv₀, conj_conj]; field_simp [hu]
  rw [hlin, hn', fourierCoeffLattice_comp_mulLeft hw hper.ofReal n.1]
  refine (eqv.hasSum_iff.mpr (hsol n)).congr_fun fun k' ↦ ?_
  dsimp only [Function.comp_apply]
  have hk' : k'.1.1 = u * (eqv k').1.1 := by change k'.1.1 = u * (u⁻¹ * k'.1.1); field_simp [hu]
  rw [hk', show u * n.1 - u * (eqv k').1.1 = u * (n.1 - (eqv k').1.1) by ring,
    fourierKillingKernel_mul_left c₁ c₂ hu,
    fourierCoeffLattice_comp_mulLeft hw hper.ofReal (eqv k').1.1,
    fourierCoeffLattice_comp_mulLeft hw hper.ofReal (n.1 - (eqv k').1.1)]

private theorem similarity_transform {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hper : IsLatticePeriodic Γ lam) {a₁ a₂ c₁ c₂ : ℝ} (hc : (c₁, c₂) ≠ (0, 0))
    (hsol : SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam) {lam₀ : ℝ} (hlam₀ : lam₀ ≠ 0)
    (hshift : SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ (fun z ↦ lam z + lam₀))
    {u : ℂ} (hu : u ≠ 0) :
    let w : ℂ := conj u
    have hw : w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu
    let Γ' := ZLattice.comap ℝ Γ (mulLeftCLE w hw).toLinearMap
    let lam' : ℂ → ℝ := fun z ↦ lam (w * z)
    ∃ a₁' a₂' c₁' c₂' : ℝ, (c₁', c₂') ≠ (0, 0) ∧ ContDiff ℝ ∞ lam' ∧ IsLatticePeriodic Γ' lam' ∧
      SatisfiesFourierKillingSystem Γ' a₁' a₂' c₁' c₂' lam' ∧
      SatisfiesThirdOrderWirtingerEq ((c₁' : ℂ) + Complex.I * c₂') lam' ∧
      SatisfiesFourierKillingSystem Γ' a₁' a₂' c₁' c₂' (fun z ↦ lam' z + lam₀) ∧
      (∀ k : ℂ, u * k ∈ dualLattice2Pi Γ' ↔ k ∈ dualLattice2Pi Γ) ∧
      (∀ k : ℂ, u * k ∈ latticeSpectrum Γ' (fun z ↦ (lam' z : ℂ)) ↔
        k ∈ latticeSpectrum Γ (fun z ↦ (lam z : ℂ))) := by
  intro w hw Γ' lam'; have hcw : conj w = u := conj_conj u
  let c : ℂ := (c₁ : ℂ) + Complex.I * c₂; let c' : ℂ := c * (u / conj u ^ 2)
  let a' : ℂ := ((a₁ : ℂ) + Complex.I * a₂) * (conj u)⁻¹
  have hc_ne : c ≠ 0 := fun h0 ↦ hc (Prod.ext (by simpa [c] using congrArg Complex.re h0)
    (by simpa [c] using congrArg Complex.im h0))
  have hc'_ne : (c'.re, c'.im) ≠ (0, 0) := fun h0 ↦
    mul_ne_zero hc_ne (div_ne_zero hu (pow_ne_zero 2 hw))
      (Complex.ext (Prod.mk.inj h0).1 (Prod.mk.inj h0).2)
  have hlam' : ContDiff ℝ ∞ lam' := hlam.comp (contDiff_const.mul contDiff_id)
  have hper' : IsLatticePeriodic Γ' lam' := isLatticePeriodic_comp_mulLeft hw hper
  have hsol' : SatisfiesFourierKillingSystem Γ' a'.re a'.im c'.re c'.im lam' := by
    have h := satisfiesFourierKillingSystem_comp_mulLeft hw hper hsol; rwa [hcw] at h
  have hshift' : SatisfiesFourierKillingSystem Γ' a'.re a'.im c'.re c'.im
      (fun z ↦ lam' z + lam₀) := by
    have h := satisfiesFourierKillingSystem_comp_mulLeft hw
      (hper.fun_add (isLatticePeriodic_const Γ lam₀)) hshift; rwa [hcw] at h
  exact ⟨a'.re, a'.im, c'.re, c'.im, hc'_ne, hlam', hper', hsol',
    (proposition_1_1_fourier (hlam'.of_le (by simp)) hper' a'.re a'.im c'.re c'.im).1
      ⟨lam₀, hlam₀, hsol', hshift'⟩, hshift',
    fun k ↦ by rw [← hcw]; exact mem_dualLattice2Pi_comap_mulLeftCLE hw k,
    fun k ↦ by rw [← hcw]; exact mem_latticeSpectrum_comp_mulLeft hw hper k⟩

end SimilarityInvariance

/-! ### Discrete line generators and normalized dual-lattice basis (Eqs. (3.2)–(3.8)) -/

private theorem exists_min_pos_line_generator (Δ : Submodule ℤ ℂ) [DiscreteTopology Δ]
    {v : ℂ} (hv : v ≠ 0) (hex : ∃ t : ℝ, t ≠ 0 ∧ (t : ℂ) * v ∈ Δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ (t₀ : ℂ) * v ∈ Δ ∧ ∀ t : ℝ, (t : ℂ) * v ∈ Δ → ∃ m : ℤ, t = m * t₀ := by
  obtain ⟨t₁, ht₁_ne, ht₁_mem⟩ := hex
  obtain ⟨T, hT_pos, hT_mem⟩ : ∃ T : ℝ, 0 < T ∧ (T : ℂ) * v ∈ Δ := by
    rcases lt_or_gt_of_ne ht₁_ne with hlt | hgt
    · exact ⟨-t₁, neg_pos.mpr hlt, by rw [ofReal_neg, neg_mul]; exact Δ.neg_mem ht₁_mem⟩
    · exact ⟨t₁, hgt, ht₁_mem⟩
  let S : Set ℝ := {t : ℝ | 0 < t ∧ t ≤ T ∧ (t : ℂ) * v ∈ Δ}
  have hS_fin : S.Finite := by
    have hfin : (Metric.closedBall (0 : ℂ) (T * ‖v‖) ∩ (Δ : Set ℂ)).Finite :=
      Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
        Metric.isBounded_closedBall Δ.toAddSubgroup.isClosed_of_discreteTopology
    refine (hfin.preimage (Function.Injective.injOn fun _ _ hab ↦
        Complex.ofReal_injective (mul_right_cancel₀ hv hab))).subset fun t ht ↦ ⟨?_, ht.2.2⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_right ht.2.1 (norm_nonneg v)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := Set.exists_min_image S id hS_fin ⟨T, hT_pos, le_rfl, hT_mem⟩
  refine ⟨t₀, ht₀_mem.1, ht₀_mem.2.2, fun t ht ↦ ?_⟩
  let m : ℤ := ⌊t / t₀⌋; let r : ℝ := t - (m : ℝ) * t₀
  have hr_nn : 0 ≤ r := by linarith [(le_div_iff₀ ht₀_mem.1).mp (Int.floor_le (t / t₀))]
  have hr_lt : r < t₀ := by linarith [(div_lt_iff₀ ht₀_mem.1).mp (Int.lt_floor_add_one (t / t₀))]
  have hr_mem : (r : ℂ) * v ∈ Δ := by
    have hsub := Δ.sub_mem ht (Δ.smul_mem m ht₀_mem.2.2)
    rwa [zsmul_eq_mul, ← mul_assoc, ← sub_mul, ← ofReal_intCast, ← ofReal_mul, ← ofReal_sub] at hsub
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hle : t₀ ≤ r :=
      ht₀_min r ⟨lt_of_le_of_ne hr_nn (Ne.symm hr_ne), hr_lt.le.trans ht₀_mem.2.1, hr_mem⟩
    linarith
  exact ⟨m, by linarith⟩

private def int2x2Equiv (a b c d s : ℤ) (hs : s * s = 1) (hdet : a * d - b * c = s) :
    (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![a * x 0 + b * x 1, c * x 0 + d * x 1]
  invFun y := ![s * (d * y 0 - b * y 1), s * (-c * y 0 + a * y 1)]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i
    · change s * (d * (a * x 0 + b * x 1) - b * (c * x 0 + d * x 1)) = x 0
      linear_combination s * x 0 * hdet + x 0 * hs
    · change s * (-c * (a * x 0 + b * x 1) + a * (c * x 0 + d * x 1)) = x 1
      linear_combination s * x 1 * hdet + x 1 * hs
  right_inv y := by
    ext i; fin_cases i
    · change a * (s * (d * y 0 - b * y 1)) + b * (s * (-c * y 0 + a * y 1)) = y 0
      linear_combination s * y 0 * hdet + y 0 * hs
    · change c * (s * (d * y 0 - b * y 1)) + d * (s * (-c * y 0 + a * y 1)) = y 1
      linear_combination s * y 1 * hdet + y 1 * hs

/-- Completion of a primitive real dual-lattice generator `1 ∈ Γ'` to a normalized `ℤ`-basis
`(1, b + i d)` of `Γ'` with `0 ≤ b < 1` and `0 < d`. -/
theorem exists_normalized_basis_with_unit_real (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (h1 : (1 : ℂ) ∈ dualLattice2Pi Γ)
    (hmin : ∀ x : ℝ, (x : ℂ) ∈ dualLattice2Pi Γ → ∃ m : ℤ, x = m) :
    ∃ (e : Module.Basis (Fin 2) ℤ (dualLattice2Pi Γ)) (b d : ℝ),
      0 ≤ b ∧ b < 1 ∧ 0 < d ∧
        (e 0 : ℂ) = 1 ∧ (e 1 : ℂ) = (b : ℂ) + (d : ℂ) * Complex.I := by
  let Δ := dualLattice2Pi Γ; let e' : Module.Basis (Fin 2) ℤ Δ := dualLatticeBasis (stdBasis Γ)
  let u1 : Δ := ⟨1, h1⟩; let n₁ : ℤ := e'.equivFun u1 0; let n₂ : ℤ := e'.equivFun u1 1
  have hu1_eq : (1 : ℂ) = (n₁ : ℂ) * (e' 0 : ℂ) + (n₂ : ℂ) * (e' 1 : ℂ) := by
    have hsum := congrArg Subtype.val (e'.sum_equivFun u1).symm
    rw [Submodule.coe_sum, Fin.sum_univ_two] at hsum
    simpa [u1, n₁, n₂, SetLike.val_smul, zsmul_eq_mul] using hsum
  have hgcd : Int.gcd n₁ n₂ = 1 := by
    let g : ℕ := Int.gcd n₁ n₂
    have hg_ne : g ≠ 0 := fun hg0 ↦ by
      rw [(Int.gcd_eq_zero_iff.mp hg0).1, (Int.gcd_eq_zero_iff.mp hg0).2] at hu1_eq
      norm_num at hu1_eq
    obtain ⟨m₁, hm₁⟩ := Int.gcd_dvd_left n₁ n₂; obtain ⟨m₂, hm₂⟩ := Int.gcd_dvd_right n₁ n₂
    let z : Δ := m₁ • e' 0 + m₂ • e' 1
    have hz_eq : (z : ℂ) = (((g : ℝ)⁻¹ : ℝ) : ℂ) :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_ne : (g : ℂ) ≠ 0) (by
        rw [ofReal_inv, ofReal_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hg_ne),
          show (z : ℂ) = (m₁ : ℂ) * (e' 0 : ℂ) + (m₂ : ℂ) * (e' 1 : ℂ) by
            simp [z, SetLike.val_smul, zsmul_eq_mul], hu1_eq,
          show n₁ = (g : ℤ) * m₁ from hm₁, show n₂ = (g : ℤ) * m₂ from hm₂]; push_cast; ring)
    obtain ⟨k, hk⟩ := hmin (g : ℝ)⁻¹ (hz_eq ▸ z.2)
    have hkg : (k : ℤ) * (g : ℤ) = 1 := by
      exact_mod_cast (show (k : ℝ) * (g : ℝ) = 1 by
        rw [← hk, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hg_ne)])
    exact Nat.dvd_one.mp (Int.ofNat_dvd_left.mp ⟨k, hkg.symm.trans (mul_comm _ _)⟩)
  let l₂ : ℤ := Int.gcdA n₁ n₂; let l₁ : ℤ := -Int.gcdB n₁ n₂
  have hdet : n₁ * l₂ - l₁ * n₂ = 1 := by
    have h := Int.gcd_eq_gcd_ab n₁ n₂; rw [hgcd] at h; push_cast at h; dsimp only [l₁, l₂]; linarith
  let M₁ := int2x2Equiv n₁ l₁ n₂ l₂ 1 rfl hdet
  let e'' : Module.Basis (Fin 2) ℤ Δ := e'.map (e'.equivFun.trans (M₁.trans e'.equivFun.symm))
  have he''0 : (e'' 0 : ℂ) = 1 := by
    change (e'.equivFun.symm (M₁ (e'.equivFun (e' 0))) : ℂ) = 1
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum, Fin.sum_univ_two]
    simpa [M₁, int2x2Equiv, SetLike.val_smul, zsmul_eq_mul] using hu1_eq.symm
  let τ : ℂ := (e'' 1 : ℂ)
  have hτ_im : τ.im ≠ 0 := fun him0 ↦ by
    let β := e''.ofZLatticeBasis ℝ Δ
    have hβ1 : β 1 = τ.re • β 0 := by
      rw [(e''.ofZLatticeBasis_apply ℝ Δ 0).trans he''0, real_smul, mul_one,
        e''.ofZLatticeBasis_apply ℝ Δ 1]; exact Complex.ext rfl (by simp [τ, him0])
    have hr := congrArg (fun x ↦ β.repr x 1) hβ1; rw [map_smul] at hr; simp [β.repr_self] at hr
  let s : ℤ := if 0 < τ.im then 1 else -1
  have hs2 : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hd_pos : 0 < (s : ℝ) * τ.im := by
    dsimp only [s]; split_ifs with h
    · simpa using h
    · have := lt_of_le_of_ne (not_lt.mp h) hτ_im; simp; linarith
  let m : ℤ := ⌊(s : ℝ) * τ.re⌋; let M₂ := int2x2Equiv 1 (-m) 0 s s hs2 (by ring)
  let e : Module.Basis (Fin 2) ℤ Δ := e''.map (e''.equivFun.trans (M₂.trans e''.equivFun.symm))
  refine ⟨e, Int.fract ((s : ℝ) * τ.re), (s : ℝ) * τ.im, Int.fract_nonneg _, Int.fract_lt_one _,
    hd_pos, ?_, ?_⟩
  · change (e''.equivFun.symm (M₂ (e''.equivFun (e'' 0))) : ℂ) = 1
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum, Fin.sum_univ_two]
    simp [M₂, int2x2Equiv, he''0]
  · change (e''.equivFun.symm (M₂ (e''.equivFun (e'' 1))) : ℂ) = _
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum, Fin.sum_univ_two]
    simp only [M₂, int2x2Equiv, Basis.equivFun_self, Fin.isValue, one_ne_zero, ↓reduceIte,
      mul_zero, mul_one, zero_add, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, SetLike.val_smul, zsmul_eq_mul, he''0]
    rw [show Int.fract ((s : ℝ) * τ.re) = (s : ℝ) * τ.re - m from rfl]
    apply Complex.ext <;> simp [τ]; ring

private noncomputable def latticeNode (b d : ℝ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℝ) + b * p.2 : ℝ) + ((d * p.2 : ℝ) : ℂ) * Complex.I

private theorem latticeNode_re (b d : ℝ) (p : ℤ × ℤ) :
    (latticeNode b d p).re = (p.1 : ℝ) + b * p.2 := by simp [latticeNode]

private theorem latticeNode_im (b d : ℝ) (p : ℤ × ℤ) :
    (latticeNode b d p).im = d * p.2 := by simp [latticeNode]

private theorem latticeNode_injective {b d : ℝ} (hd : d ≠ 0) :
    Function.Injective (latticeNode b d) := fun p q hpq ↦ by
  have hp2 : p.2 = q.2 := Int.cast_injective (mul_left_cancel₀ hd (by
    simpa [latticeNode_im] using congrArg Complex.im hpq))
  have hre : (p.1 : ℝ) + b * p.2 = (q.1 : ℝ) + b * q.2 := by
    simpa [latticeNode_re] using congrArg Complex.re hpq
  rw [hp2] at hre; exact Prod.ext (Int.cast_injective (add_right_cancel hre)) hp2

private theorem latticeNode_mem {Γ : Submodule ℤ ℂ}
    (e : Module.Basis (Fin 2) ℤ (dualLattice2Pi Γ)) {b d : ℝ}
    (he0 : (e 0 : ℂ) = 1) (he1 : (e 1 : ℂ) = (b : ℂ) + (d : ℂ) * Complex.I) (p : ℤ × ℤ) :
    latticeNode b d p ∈ dualLattice2Pi Γ :=
  (show (p.1 • e 0 + p.2 • e 1 : dualLattice2Pi Γ).1 = latticeNode b d p by
    simp only [Submodule.coe_add, SetLike.val_smul, zsmul_eq_mul, he0, he1, mul_one, latticeNode]
    push_cast; ring) ▸ (p.1 • e 0 + p.2 • e 1).2

private theorem coe_eq_latticeNode {Γ : Submodule ℤ ℂ}
    (e : Module.Basis (Fin 2) ℤ (dualLattice2Pi Γ)) {b d : ℝ}
    (he0 : (e 0 : ℂ) = 1) (he1 : (e 1 : ℂ) = (b : ℂ) + (d : ℂ) * Complex.I)
    (u : dualLattice2Pi Γ) : (u : ℂ) = latticeNode b d (e.equivFun u 0, e.equivFun u 1) := by
  have hsum := congrArg Subtype.val (e.sum_equivFun u).symm
  rw [Submodule.coe_sum, Fin.sum_univ_two] at hsum
  simp only [SetLike.val_smul, zsmul_eq_mul, he0, he1, mul_one] at hsum
  rw [hsum, latticeNode]; push_cast; ring

/-- Integer parameterization `(p₁, p₂)`, `(q₁, q₂)` of the three lines `L₀, L₁, L₂` in a normalized
dual-lattice basis `(1, b + i d)`. -/
theorem three_line_lattice_params (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (e : Module.Basis (Fin 2) ℤ (dualLattice2Pi Γ)) {b d : ℝ} (hd : 0 < d)
    (he0 : (e 0 : ℂ) = 1) (he1 : (e 1 : ℂ) = (b : ℂ) + (d : ℂ) * Complex.I)
    (hL1 : ∃ t : ℝ, t ≠ 0 ∧ (t : ℂ) * ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) ∈
      dualLattice2Pi Γ)
    (hL2 : ∃ t : ℝ, t ≠ 0 ∧ (t : ℂ) * ((-1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) ∈
      dualLattice2Pi Γ) :
    ∃ p₁ p₂ q₁ q₂ : ℤ, 0 < p₂ ∧ 0 < q₂ ∧ 0 < p₁ * q₂ - p₂ * q₁ ∧
      b = -(((p₁ : ℝ) / p₂ + (q₁ : ℝ) / q₂) / 2) ∧
      d = (Real.sqrt 3 / 2) * ((p₁ : ℝ) / p₂ - (q₁ : ℝ) / q₂) ∧
      (∀ p : ℤ × ℤ, (((p.1 : ℝ) + b * p.2 : ℝ) + ((d * p.2 : ℝ) : ℂ) * Complex.I) ∈
          (ℝ ∙ (1 : ℂ) : Submodule ℝ ℂ) ↔ p.2 = 0) ∧
      (∀ p : ℤ × ℤ, (((p.1 : ℝ) + b * p.2 : ℝ) + ((d * p.2 : ℝ) : ℂ) * Complex.I) ∈
          (ℝ ∙ ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) : Submodule ℝ ℂ) ↔
            ∃ m : ℤ, p = (m * p₁, m * p₂)) ∧
      (∀ p : ℤ × ℤ, (((p.1 : ℝ) + b * p.2 : ℝ) + ((d * p.2 : ℝ) : ℂ) * Complex.I) ∈
          (ℝ ∙ ((-1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) : Submodule ℝ ℂ) ↔
            ∃ m : ℤ, p = (m * q₁, m * q₂)) := by
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdir (s : ℝ) (hs : s ≠ 0)
      (hL : ∃ t : ℝ, t ≠ 0 ∧ (t : ℂ) * ((s : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) ∈
        dualLattice2Pi Γ) :
      ∃ r₁ r₂ : ℤ, 0 < r₂ ∧ (r₁ : ℝ) / r₂ = -b + s * d / Real.sqrt 3 ∧
        ∀ p : ℤ × ℤ, latticeNode b d p ∈
            (ℝ ∙ ((s : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) : Submodule ℝ ℂ) ↔
          ∃ m : ℤ, p = (m * r₁, m * r₂) := by
    let v : ℂ := (s : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I
    obtain ⟨t₀, ht₀_pos, ht₀_mem, ht₀_gen⟩ := exists_min_pos_line_generator (dualLattice2Pi Γ)
      (fun h0 ↦ hs (by simpa [v] using congrArg Complex.re h0)) hL
    let u : dualLattice2Pi Γ := ⟨(t₀ : ℂ) * v, ht₀_mem⟩
    let r₁ : ℤ := e.equivFun u 0; let r₂ : ℤ := e.equivFun u 1
    have hu : (t₀ : ℂ) * v = latticeNode b d (r₁, r₂) := coe_eq_latticeNode e he0 he1 u
    have hre : (r₁ : ℝ) + b * r₂ = s * t₀ := by
      simpa [v, latticeNode_re, mul_comm] using (congrArg Complex.re hu).symm
    have him : d * r₂ = Real.sqrt 3 * t₀ := by
      simpa [v, latticeNode_im, mul_comm] using (congrArg Complex.im hu).symm
    have hr₂_pos : 0 < r₂ := by exact_mod_cast (show (0 : ℝ) < r₂ by nlinarith)
    have hr₂_ne : (r₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr₂_pos.ne'
    refine ⟨r₁, r₂, hr₂_pos, ?_, fun p ↦ ?_⟩
    · rw [show t₀ = d * r₂ / Real.sqrt 3 by rw [him, mul_div_cancel_left₀ _ hsqrt3.ne']] at hre
      field_simp [hr₂_ne, hsqrt3.ne'] at hre ⊢; linarith
    · rw [Submodule.mem_span_singleton]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨(m : ℝ) * t₀, ?_⟩⟩
      · obtain ⟨m, rfl⟩ := ht₀_gen t (by rw [← real_smul, ht]; exact latticeNode_mem e he0 he1 p)
        refine ⟨m, latticeNode_injective (b := b) hd.ne' ?_⟩
        rw [← ht, real_smul, ofReal_mul, mul_assoc, hu, latticeNode, latticeNode]; push_cast; ring
      · rw [hm, real_smul, ofReal_mul, mul_assoc, hu, latticeNode, latticeNode]; push_cast; ring
  obtain ⟨p₁, p₂, hp₂_pos, hratio_p, hmem1⟩ := hdir 1 one_ne_zero (by simpa using hL1)
  obtain ⟨q₁, q₂, hq₂_pos, hratio_q, hmem2⟩ := hdir (-1) (by norm_num) (by simpa using hL2)
  rw [one_mul] at hratio_p; rw [neg_one_mul, neg_div] at hratio_q
  have hd_eq : d = (Real.sqrt 3 / 2) * ((p₁ : ℝ) / p₂ - (q₁ : ℝ) / q₂) := by
    rw [show (p₁ : ℝ) / p₂ - (q₁ : ℝ) / q₂ = 2 * (d / Real.sqrt 3) by linarith]
    field_simp [hsqrt3.ne']
  have hΔ_pos : 0 < p₁ * q₂ - p₂ * q₁ := by
    have h1 := mul_pos (show 0 < (p₁ : ℝ) / p₂ - (q₁ : ℝ) / q₂ by nlinarith)
      (mul_pos (Int.cast_pos.mpr hp₂_pos) (Int.cast_pos.mpr hq₂_pos))
    field_simp [Int.cast_ne_zero.mpr hp₂_pos.ne', Int.cast_ne_zero.mpr hq₂_pos.ne'] at h1
    exact_mod_cast (show (0 : ℝ) < p₁ * q₂ - p₂ * q₁ by linarith)
  refine ⟨p₁, p₂, q₁, q₂, hp₂_pos, hq₂_pos, hΔ_pos, by linarith, hd_eq, fun p ↦ ?_,
    by simpa only [latticeNode, ofReal_one] using hmem1,
    by simpa only [latticeNode, ofReal_neg, ofReal_one] using hmem2⟩
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ Int.cast_eq_zero.mp ((mul_eq_zero.mp (by
      simpa using congrArg Complex.im hr.symm : d * p.2 = 0)).resolve_left hd.ne'),
    fun hp2 ↦ ⟨(p.1 : ℝ), by simp [hp2, real_smul]⟩⟩

/-! ### Elimination of the two-line spectral configuration -/

private theorem c1_eq_zero_of_real_spec {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ 3 lam) (hper : IsLatticePeriodic Γ lam) {c₁ c₂ : ℝ}
    (h3 : SatisfiesThirdOrderWirtingerEq ((c₁ : ℂ) + Complex.I * c₂) lam)
    {r : ℝ} (hr_ne : r ≠ 0) (hr_spec : (r : ℂ) ∈ latticeSpectrum Γ (fun z ↦ (lam z : ℂ))) :
    c₁ = 0 := by
  have hcub := (satisfiesThirdOrderWirtingerEq_iff_cubic_spectrum hlam hper
    ((c₁ : ℂ) + Complex.I * c₂)).mp h3 (r : ℂ) hr_spec
  simp only [add_re, ofReal_re, mul_re, Complex.I_re, Complex.I_im, ofReal_im, mul_zero,
    zero_mul, sub_zero, add_zero, add_im, mul_im, one_mul, zero_add] at hcub
  exact (mul_eq_zero.mp (by linarith : c₁ * r ^ 3 = 0)).resolve_right (pow_ne_zero 3 hr_ne)

private theorem not_two_active_lines {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ 3 lam) (hper : IsLatticePeriodic Γ lam)
    {a₁ a₂ c₁ c₂ : ℝ} (hc : (c₁, c₂) ≠ (0, 0))
    (hsol : SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam)
    (h3 : SatisfiesThirdOrderWirtingerEq ((c₁ : ℂ) + Complex.I * c₂) lam)
    (hspec : latticeSpectrum Γ (fun z ↦ (lam z : ℂ)) ⊆
      ((ℝ ∙ (1 : ℂ) : Submodule ℝ ℂ) : Set ℂ) ∪
        ((ℝ ∙ ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) : Submodule ℝ ℂ) : Set ℂ))
    (hact0 : ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) ∈ latticeSpectrum Γ (fun z ↦ (lam z : ℂ)))
    (hact1 : ∃ s : ℝ, s ≠ 0 ∧ (s : ℂ) * ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) ∈
      latticeSpectrum Γ (fun z ↦ (lam z : ℂ))) : False := by
  let Λ : ℂ → ℂ := fun z ↦ (lam z : ℂ); let v₁ : ℂ := (1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨r, hr_ne, hr_spec⟩ := hact0; obtain ⟨s, hs_ne, hs_spec⟩ := hact1
  have hc1_zero : c₁ = 0 := c1_eq_zero_of_real_spec hlam hper h3 hr_ne hr_spec
  have hc2_ne : c₂ ≠ 0 := fun hc2 ↦ hc (Prod.ext hc1_zero hc2)
  rw [satisfiesFourierKillingSystem_def] at hsol
  have hrel (t : ℝ) (ht_ne : t ≠ 0) (ht_spec : (t : ℂ) * v₁ ∈ latticeSpectrum Γ Λ) :
      t + r / 2 = 0 := by
    obtain ⟨hr_mem, hr_coeff⟩ := mem_latticeSpectrum_iff.mp hr_spec
    obtain ⟨ht_mem, ht_coeff⟩ := mem_latticeSpectrum_iff.mp ht_spec
    let u₀ : dualLattice2Pi Γ := ⟨(r : ℂ), hr_mem⟩
    let v₀ : dualLattice2Pi Γ := ⟨(t : ℂ) * v₁, ht_mem⟩; let n : dualLattice2Pi Γ := u₀ + v₀
    have hv₀_im : v₀.1.im = t * Real.sqrt 3 := by simp [v₀, v₁]
    have ht3 : t * Real.sqrt 3 ≠ 0 := mul_ne_zero ht_ne hsqrt3.ne'
    have huv_ne : u₀ ≠ v₀ := fun heq ↦
      ht_ne (by simpa [u₀, hv₀_im] using congrArg (fun x : dualLattice2Pi Γ ↦ x.1.im) heq)
    have hn_not0 : n.1 ∉ (ℝ ∙ (1 : ℂ) : Submodule ℝ ℂ) := fun h ↦ by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
      exact ht3 (by simpa [n, u₀, hv₀_im, real_smul] using (congrArg Complex.im ha).symm)
    have hn_not1 : n.1 ∉ (ℝ ∙ v₁ : Submodule ℝ ℂ) := fun h ↦ by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
      have hre : a = r + t := by simpa [n, u₀, v₀, v₁, real_smul] using congrArg Complex.re ha
      have := mul_right_cancel₀ hsqrt3.ne' (by
        simpa [n, u₀, hv₀_im, v₁, real_smul] using congrArg Complex.im ha : a * √3 = t * √3)
      exact hr_ne (by linarith)
    have hn_coeff : fourierCoeffLattice Γ Λ n.1 = 0 := by
      by_contra hne; exact (hspec (mem_latticeSpectrum_iff.mpr ⟨n.2, hne⟩)).elim hn_not0 hn_not1
    let g : {k : dualLattice2Pi Γ // k ≠ 0} → ℂ := fun k ↦
      (fourierKillingKernel c₁ c₂ n.1 k.1.1 : ℂ) *
        fourierCoeffLattice Γ Λ k.1.1 * fourierCoeffLattice Γ Λ (n.1 - k.1.1)
    let p_u : {k : dualLattice2Pi Γ // k ≠ 0} :=
      ⟨u₀, fun h0 ↦ hr_ne (Complex.ofReal_eq_zero.mp (congrArg Subtype.val h0))⟩
    let p_v : {k : dualLattice2Pi Γ // k ≠ 0} := ⟨v₀, fun h0 ↦
      ht3 (by simpa [hv₀_im] using congrArg (fun x : dualLattice2Pi Γ ↦ x.1.im) h0)⟩
    have hzero_out : ∀ k : {k : dualLattice2Pi Γ // k ≠ 0}, k ∉ ({p_u, p_v} : Finset _) →
        g k = 0 := fun k hk_not ↦ by
      by_contra hgk
      have hfk : fourierCoeffLattice Γ Λ k.1.1 ≠ 0 := fun h0 ↦ hgk (by simp [g, h0])
      have hfnk : fourierCoeffLattice Γ Λ (n.1 - k.1.1) ≠ 0 := fun h0 ↦ hgk (by simp [g, h0])
      rcases hspec (mem_latticeSpectrum_iff.mpr ⟨k.1.2, hfk⟩) with hk0 | hk1 <;>
        rcases hspec (mem_latticeSpectrum_iff.mpr ⟨Submodule.sub_mem _ n.2 k.1.2, hfnk⟩) with
          hnk0 | hnk1
      · exact hn_not0 (by simpa using (ℝ ∙ (1 : ℂ) : Submodule ℝ ℂ).add_mem hk0 hnk0)
      · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hk0
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hnk1
        have hre : a + b = r + t := by
          simpa [n, u₀, v₀, v₁, real_smul] using congrArg Complex.re (congrArg₂ (· + ·) ha hb)
        have hb_eq : b = t := mul_right_cancel₀ hsqrt3.ne' (by
          simpa [n, u₀, hv₀_im, v₁, real_smul] using congrArg Complex.im (congrArg₂ (· + ·) ha hb))
        exact hk_not (by simp [show k = p_u from Subtype.ext (Subtype.ext <| by
            rw [← ha, show a = r by linarith]; simp [p_u, u₀, real_smul])])
      · obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hk1
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hnk0
        have hb_eq : b = t := mul_right_cancel₀ hsqrt3.ne' (by
          simpa [n, u₀, hv₀_im, v₁, real_smul] using congrArg Complex.im (congrArg₂ (· + ·) hb ha))
        exact hk_not (by simp [show k = p_v from Subtype.ext (Subtype.ext <| by
            rw [← hb, hb_eq]; simp [p_v, v₀, v₁, real_smul]; ring)])
      · exact hn_not1 (by simpa using (ℝ ∙ v₁ : Submodule ℝ ℂ).add_mem hk1 hnk1)
    have hsum_eq : g p_u + g p_v = 0 := by
      have h2 := hsol n; rw [hn_coeff, mul_zero] at h2
      have h3 := (hasSum_sum_of_ne_finset_zero hzero_out).unique h2
      rwa [Finset.sum_pair (fun h ↦ huv_ne (congrArg Subtype.val h))] at h3
    have hkern_zero : fourierKillingKernel 0 c₂ n.1 u₀.1 +
        fourierKillingKernel 0 c₂ n.1 v₀.1 = 0 := by
      dsimp only [g, p_u, p_v] at hsum_eq
      rw [hc1_zero, show n.1 - u₀.1 = v₀.1 by simp [n],
        show n.1 - v₀.1 = u₀.1 by simp [n]] at hsum_eq
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by
        push_cast; linear_combination hsum_eq :
          ((fourierKillingKernel 0 c₂ n.1 u₀.1 + fourierKillingKernel 0 c₂ n.1 v₀.1 : ℝ) : ℂ) *
            (fourierCoeffLattice Γ Λ u₀.1 * fourierCoeffLattice Γ Λ v₀.1) = 0)).resolve_right
        (mul_ne_zero hr_coeff ht_coeff))
    have hn_re : n.1.re = r + t := by simp [n, u₀, v₀, v₁]
    have hn_im : n.1.im = t * Real.sqrt 3 := by simp [n, u₀, hv₀_im]
    have hu_kern : fourierKillingKernel 0 c₂ n.1 u₀.1 = -c₂ * Real.sqrt 3 * t := by
      rw [fourierKillingKernel_def, hn_re, hn_im]; simp only [u₀, ofReal_re, ofReal_im]
      field_simp [hr_ne]; ring
    have hv_kern : fourierKillingKernel 0 c₂ n.1 v₀.1 = -c₂ * Real.sqrt 3 * (r / 2) := by
      have hv_re : v₀.1.re = t := by simp [v₀, v₁]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [fourierKillingKernel_def, hn_re, hn_im, hv_re, hv₀_im, zero_mul, zero_add,
        show t ^ 2 + (t * Real.sqrt 3) ^ 2 = 4 * t ^ 2 by rw [mul_pow, hsq]; ring,
        show c₂ * (-(t * Real.sqrt 3) * t ^ 2 - 2 * (r + t) * t * (t * Real.sqrt 3) +
          t * Real.sqrt 3 * (t * Real.sqrt 3) ^ 2) = -2 * c₂ * Real.sqrt 3 * r * t ^ 2 by
          rw [mul_pow, hsq]; ring]; field_simp [ht_ne]; ring
    rw [hu_kern, hv_kern, show -c₂ * Real.sqrt 3 * t + -c₂ * Real.sqrt 3 * (r / 2) =
      -c₂ * Real.sqrt 3 * (t + r / 2) by ring] at hkern_zero
    exact (mul_eq_zero.mp hkern_zero).resolve_left (mul_ne_zero (neg_ne_zero.mpr hc2_ne) hsqrt3.ne')
  have h1 : s + r / 2 = 0 := hrel s hs_ne hs_spec
  have h2 : -s + r / 2 = 0 := hrel (-s) (neg_ne_zero.mpr hs_ne) <| by
    obtain ⟨hm, hcf⟩ := mem_latticeSpectrum_iff.mp hs_spec
    rw [show ((-s : ℝ) : ℂ) * v₁ = -((s : ℂ) * v₁) by rw [ofReal_neg, neg_mul]]
    exact mem_latticeSpectrum_iff.mpr ⟨Submodule.neg_mem _ hm, by
      rw [fourierCoeffLattice_neg_ofReal]; exact (map_ne_zero (starRingEnd ℂ)).mpr hcf⟩
  exact hr_ne (by linarith)

/-! ### Three-line integer reduction and master identity (Eqs. (3.12)–(3.42)) -/

private theorem psi1Kernel_div_d_line0 (n₁ n₂ m : ℤ) (hm : m ≠ 0) (b d : ℝ) (hd : d ≠ 0) :
    psi1Kernel n₁ n₂ m 0 b d / d = (n₂ : ℝ) := by
  rw [psi1Kernel_def]; have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  simp only [Int.cast_zero, mul_zero, add_zero, zero_pow two_ne_zero]; field_simp [hd, hm']

private theorem psi1Kernel_div_d_line_aux {r₁ r₂ s₁ s₂ : ℤ} (hr₂ : r₂ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hdet : r₁ * s₂ - r₂ * s₁ ≠ 0) {b d : ℝ} (hd_ne : d ≠ 0)
    (hb : b = -(((r₁ : ℝ) / r₂ + (s₁ : ℝ) / s₂) / 2))
    (hd2 : d ^ 2 = 3 / 4 * ((r₁ : ℝ) / r₂ - (s₁ : ℝ) / s₂) ^ 2)
    (n₁ n₂ m : ℤ) (hm : m ≠ 0) :
    psi1Kernel n₁ n₂ (m * r₁) (m * r₂) b d / d =
      (s₂ : ℝ) * ((r₂ : ℝ) * n₁ - (r₁ : ℝ) * n₂) / ((r₁ : ℝ) * s₂ - (r₂ : ℝ) * s₁) := by
  have hr2 : (r₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr₂
  have hs2 : (s₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs₂
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hdet' : (r₁ : ℝ) * s₂ - (r₂ : ℝ) * s₁ ≠ 0 := by exact_mod_cast hdet
  rw [psi1Kernel_def, div_right_comm, mul_div_cancel_left₀ _ hd_ne]; push_cast; rw [hd2, hb]
  have hden : ((m : ℝ) * r₁ + -(((r₁ : ℝ) / r₂ + (s₁ : ℝ) / s₂) / 2) * ((m : ℝ) * r₂)) ^ 2 +
      3 / 4 * ((r₁ : ℝ) / r₂ - (s₁ : ℝ) / s₂) ^ 2 * ((m : ℝ) * r₂) ^ 2 =
      (m : ℝ) ^ 2 * ((r₁ : ℝ) * s₂ - (r₂ : ℝ) * s₁) ^ 2 / (s₂ : ℝ) ^ 2 := by
    field_simp [hr2, hs2]; ring
  have hden_ne : ((m : ℝ) * r₁ + -(((r₁ : ℝ) / r₂ + (s₁ : ℝ) / s₂) / 2) * ((m : ℝ) * r₂)) ^ 2 +
      3 / 4 * ((r₁ : ℝ) / r₂ - (s₁ : ℝ) / s₂) ^ 2 * ((m : ℝ) * r₂) ^ 2 ≠ 0 := by
    rw [hden]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hm') (pow_ne_zero 2 hdet')) (pow_ne_zero 2 hs2)
  rw [div_eq_div_iff hden_ne hdet', hden]; field_simp [hr2, hs2]; ring

private theorem psi1Kernel_div_d_line1 {p₁ p₂ q₁ q₂ : ℤ} (hp₂ : 0 < p₂) (hq₂ : 0 < q₂)
    (hΔ : 0 < p₁ * q₂ - p₂ * q₁) {b d : ℝ} (hd_ne : d ≠ 0)
    (hb : b = -(((p₁ : ℝ) / p₂ + (q₁ : ℝ) / q₂) / 2))
    (hd : d = (Real.sqrt 3 / 2) * ((p₁ : ℝ) / p₂ - (q₁ : ℝ) / q₂)) (n₁ n₂ m : ℤ) (hm : m ≠ 0) :
    psi1Kernel n₁ n₂ (m * p₁) (m * p₂) b d / d =
      (q₂ : ℝ) * ((p₂ : ℝ) * n₁ - (p₁ : ℝ) * n₂) / ((p₁ : ℝ) * q₂ - (p₂ : ℝ) * q₁) :=
  psi1Kernel_div_d_line_aux (r₁ := p₁) (s₁ := q₁) (b := b) (d := d) hp₂.ne' hq₂.ne' hΔ.ne' hd_ne hb
    (by rw [hd, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring) n₁ n₂ m hm

private theorem psi1Kernel_div_d_line2 {p₁ p₂ q₁ q₂ : ℤ} (hp₂ : 0 < p₂) (hq₂ : 0 < q₂)
    (hΔ : 0 < p₁ * q₂ - p₂ * q₁) {b d : ℝ} (hd_ne : d ≠ 0)
    (hb : b = -(((p₁ : ℝ) / p₂ + (q₁ : ℝ) / q₂) / 2))
    (hd : d = (Real.sqrt 3 / 2) * ((p₁ : ℝ) / p₂ - (q₁ : ℝ) / q₂)) (n₁ n₂ m : ℤ) (hm : m ≠ 0) :
    psi1Kernel n₁ n₂ (m * q₁) (m * q₂) b d / d =
      -(p₂ : ℝ) * ((q₂ : ℝ) * n₁ - (q₁ : ℝ) * n₂) / ((p₁ : ℝ) * q₂ - (p₂ : ℝ) * q₁) := by
  have h := psi1Kernel_div_d_line_aux (r₁ := q₁) (s₁ := p₁) (b := b) (d := d) hq₂.ne' hp₂.ne'
    (by linarith) hd_ne (by rw [hb, add_comm])
    (by rw [hd, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring) n₁ n₂ m hm
  rw [h, show (q₁ : ℝ) * p₂ - (q₂ : ℝ) * p₁ = -((p₁ : ℝ) * q₂ - (p₂ : ℝ) * q₁) by ring,
    div_neg, ← neg_div, neg_mul]

private def term01 (p₁ p₂ q₁ q₂ : ℤ) (F : ℤ × ℤ → ℂ) (n : ℤ × ℤ) : ℂ :=
  if p₂ ∣ n.2 ∧ n.2 ≠ 0 ∧ n.1 ≠ (n.2 / p₂) * p₁ then
    ((p₂ * (q₂ * n.1 - q₁ * n.2) : ℤ) : ℂ) *
      F (n.1 - (n.2 / p₂) * p₁, 0) * F ((n.2 / p₂) * p₁, (n.2 / p₂) * p₂) else 0

private def term02 (p₁ p₂ q₁ q₂ : ℤ) (F : ℤ × ℤ → ℂ) (n : ℤ × ℤ) : ℂ :=
  if q₂ ∣ n.2 ∧ n.2 ≠ 0 ∧ n.1 ≠ (n.2 / q₂) * q₁ then
    -(((q₂ * (p₂ * n.1 - p₁ * n.2) : ℤ) : ℂ)) *
      F (n.1 - (n.2 / q₂) * q₁, 0) * F ((n.2 / q₂) * q₁, (n.2 / q₂) * q₂) else 0

private def term12 (p₁ p₂ q₁ q₂ : ℤ) (F : ℤ × ℤ → ℂ) (n : ℤ × ℤ) : ℂ :=
  let Δ := p₁ * q₂ - p₂ * q₁; let numS := q₂ * n.1 - q₁ * n.2; let numT := p₁ * n.2 - p₂ * n.1
  if Δ ∣ numS ∧ Δ ∣ numT ∧ numS ≠ 0 ∧ numT ≠ 0 then
    -(((n.2 * Δ : ℤ) : ℂ)) *
      F ((numS / Δ) * p₁, (numS / Δ) * p₂) * F ((numT / Δ) * q₁, (numT / Δ) * q₂) else 0

private theorem three_line_master_eq {p₁ p₂ q₁ q₂ : ℤ} (hp₂ : 0 < p₂) (hq₂ : 0 < q₂)
    (hΔ : 0 < p₁ * q₂ - p₂ * q₁) {b d A₁ A₂ : ℝ} (hd_pos : 0 < d)
    (hb : b = -(((p₁ : ℝ) / p₂ + (q₁ : ℝ) / q₂) / 2))
    (hd : d = (Real.sqrt 3 / 2) * ((p₁ : ℝ) / p₂ - (q₁ : ℝ) / q₂)) {F : ℤ × ℤ → ℂ}
    (hsupp : ∀ k : ℤ × ℤ, F k ≠ 0 →
      k.2 = 0 ∨ (∃ m : ℤ, k = (m * p₁, m * p₂)) ∨ (∃ m : ℤ, k = (m * q₁, m * q₂)))
    (heq : ∀ n : ℤ × ℤ,
      HasSum (fun k : {k : ℤ × ℤ // k ≠ (0, 0)} ↦
          ((psi1Kernel n.1 n.2 k.1.1 k.1.2 b d / d : ℝ) : ℂ) *
            F k.1 * F (n.1 - k.1.1, n.2 - k.1.2))
        (((A₁ * n.1 + A₂ * n.2 : ℝ) : ℂ) * F n)) (n : ℤ × ℤ) :
    term01 p₁ p₂ q₁ q₂ F n + term02 p₁ p₂ q₁ q₂ F n + term12 p₁ p₂ q₁ q₂ F n =
      ((((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) * (A₁ * n.1 + A₂ * n.2) : ℝ) : ℂ) * F n := by
  let Δ : ℤ := p₁ * q₂ - p₂ * q₁
  have hΔ_ne : Δ ≠ 0 := hΔ.ne'; have hΔc_ne : (Δ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hΔ_ne
  have hΔc : ((p₁ : ℂ) * q₂ - (p₂ : ℂ) * q₁) = (Δ : ℂ) := by dsimp only [Δ]; push_cast; ring
  have hdet0 {r u : ℤ} (h1 : r * p₁ = u * q₁) (h2 : r * p₂ = u * q₂) : r = 0 :=
    (mul_eq_zero.mp (by dsimp only [Δ]; linear_combination q₂ * h1 - q₁ * h2 : r * Δ = 0)
      ).resolve_right hΔ_ne
  let G : ℤ × ℤ → ℂ := fun k ↦ if k = (0, 0) then 0 else
    ((Δ : ℤ) : ℂ) * (((psi1Kernel n.1 n.2 k.1 k.2 b d / d : ℝ) : ℂ) *
      F k * F (n.1 - k.1, n.2 - k.2))
  have hG_sum : HasSum G (((((Δ : ℤ) : ℝ) * (A₁ * n.1 + A₂ * n.2) : ℝ) : ℂ) * F n) := by
    refine (hasSum_subtype_iff_of_support_subset (s := {k : ℤ × ℤ | k ≠ (0, 0)})
      fun k hk h0 ↦ hk (by simp [G, h0])).mp ?_
    have h1 := ((heq n).mul_left ((Δ : ℤ) : ℂ)).congr_fun (g := fun k ↦ G k.1) fun k ↦ by
      dsimp only [G]; split_ifs with h0; exacts [(k.2 h0).elim, rfl]
    rwa [← mul_assoc, ← ofReal_intCast, ← ofReal_mul] at h1
  let c01 : Prop := p₂ ∣ n.2 ∧ n.2 ≠ 0 ∧ n.1 ≠ (n.2 / p₂) * p₁
  let c02 : Prop := q₂ ∣ n.2 ∧ n.2 ≠ 0 ∧ n.1 ≠ (n.2 / q₂) * q₁
  let numS : ℤ := q₂ * n.1 - q₁ * n.2; let numT : ℤ := p₁ * n.2 - p₂ * n.1
  let c12 : Prop := Δ ∣ numS ∧ Δ ∣ numT ∧ numS ≠ 0 ∧ numT ≠ 0
  let S01 : Finset (ℤ × ℤ) :=
    if c01 then {(n.1 - (n.2 / p₂) * p₁, 0), ((n.2 / p₂) * p₁, (n.2 / p₂) * p₂)} else ∅
  let S02 : Finset (ℤ × ℤ) :=
    if c02 then {(n.1 - (n.2 / q₂) * q₁, 0), ((n.2 / q₂) * q₁, (n.2 / q₂) * q₂)} else ∅
  let S12 : Finset (ℤ × ℤ) :=
    if c12 then {((numS / Δ) * p₁, (numS / Δ) * p₂), ((numT / Δ) * q₁, (numT / Δ) * q₂)} else ∅
  have hst_sum (h : c12) :
      (numS / Δ) * p₁ + (numT / Δ) * q₁ = n.1 ∧ (numS / Δ) * p₂ + (numT / Δ) * q₂ = n.2 := by
    have hsΔ := Int.ediv_mul_cancel h.1; have htΔ := Int.ediv_mul_cancel h.2.1
    exact ⟨mul_right_cancel₀ hΔ_ne (by linear_combination p₁ * hsΔ + q₁ * htΔ),
      mul_right_cancel₀ hΔ_ne (by linear_combination p₂ * hsΔ + q₂ * htΔ)⟩
  have hst_ne (h : c12) : numS / Δ ≠ 0 ∧ numT / Δ ≠ 0 :=
    ⟨fun h0 ↦ h.2.2.1 (by rw [← Int.ediv_mul_cancel h.1, h0, zero_mul]),
     fun h0 ↦ h.2.2.2 (by rw [← Int.ediv_mul_cancel h.2.1, h0, zero_mul])⟩
  have hsum_pair0 (r₁ r₂ : ℤ) (h : r₂ ∣ n.2 ∧ n.2 ≠ 0 ∧ n.1 ≠ (n.2 / r₂) * r₁) (val : ℝ) (C : ℂ)
      (hpsi : psi1Kernel n.1 n.2 ((n.2 / r₂) * r₁) ((n.2 / r₂) * r₂) b d / d = val)
      (hc : ((Δ : ℤ) : ℂ) * ((n.2 : ℝ) : ℂ) + ((Δ : ℤ) : ℂ) * (val : ℂ) = C) :
      ∑ k ∈ ({(n.1 - (n.2 / r₂) * r₁, 0), ((n.2 / r₂) * r₁, (n.2 / r₂) * r₂)} : Finset (ℤ × ℤ)),
        G k = C * F (n.1 - (n.2 / r₂) * r₁, 0) * F ((n.2 / r₂) * r₁, (n.2 / r₂) * r₂) := by
    set r := n.2 / r₂; have hr2 : r * r₂ = n.2 := Int.ediv_mul_cancel h.1
    have ha_ne : n.1 - r * r₁ ≠ 0 := sub_ne_zero.mpr h.2.2
    rw [Finset.sum_pair (fun heq ↦ h.2.1 (hr2.symm.trans (Prod.mk.inj heq).2.symm))]
    have hz1 : (n.1 - r * r₁, (0 : ℤ)) ≠ (0, 0) := fun h0 ↦ ha_ne (Prod.mk.inj h0).1
    have hz2 : (r * r₁, r * r₂) ≠ (0, 0) := fun h0 ↦ h.2.1 (hr2.symm.trans (Prod.mk.inj h0).2)
    simp only [G, hz1, hz2, ↓reduceIte]
    rw [psi1Kernel_div_d_line0 n.1 n.2 _ ha_ne b d hd_pos.ne', hpsi,
      show (n.1 - (n.1 - r * r₁), n.2 - 0) = (r * r₁, r * r₂) from
        Prod.ext (by ring) (by rw [sub_zero, hr2]),
      show (n.1 - r * r₁, n.2 - r * r₂) = (n.1 - r * r₁, 0) from
        Prod.ext rfl (by rw [hr2, sub_self])]
    linear_combination F (n.1 - r * r₁, 0) * F (r * r₁, r * r₂) * hc
  have hsum01 : ∑ k ∈ S01, G k = term01 p₁ p₂ q₁ q₂ F n := by
    dsimp only [S01, term01, c01]; split_ifs with h
    · exact hsum_pair0 p₁ p₂ h _ _ (psi1Kernel_div_d_line1 hp₂ hq₂ hΔ hd_pos.ne' hb hd n.1 n.2 _
          fun h0 ↦ h.2.1 (by rw [← Int.ediv_mul_cancel h.1, h0, zero_mul]))
        (by push_cast; rw [hΔc]; field_simp [hΔc_ne]; dsimp only [Δ]; push_cast; ring)
    · simp
  have hsum02 : ∑ k ∈ S02, G k = term02 p₁ p₂ q₁ q₂ F n := by
    dsimp only [S02, term02, c02]; split_ifs with h
    · exact hsum_pair0 q₁ q₂ h _ _ (psi1Kernel_div_d_line2 hp₂ hq₂ hΔ hd_pos.ne' hb hd n.1 n.2 _
          fun h0 ↦ h.2.1 (by rw [← Int.ediv_mul_cancel h.1, h0, zero_mul]))
        (by push_cast; rw [hΔc]; field_simp [hΔc_ne]; dsimp only [Δ]; push_cast; ring)
    · simp
  have hsum12 : ∑ k ∈ S12, G k = term12 p₁ p₂ q₁ q₂ F n := by
    dsimp only [S12, term12, c12]; split_ifs with h
    · set s := numS / Δ; set t := numT / Δ
      obtain ⟨hs_ne, ht_ne⟩ := hst_ne h; obtain ⟨hn1_eq, hn2_eq⟩ := hst_sum h
      rw [Finset.sum_pair (fun heq ↦ hs_ne (hdet0 (Prod.mk.inj heq).1 (Prod.mk.inj heq).2))]
      have hz1 : (s * p₁, s * p₂) ≠ (0, 0) :=
        fun h0 ↦ mul_ne_zero hs_ne hp₂.ne' (Prod.mk.inj h0).2
      have hz2 : (t * q₁, t * q₂) ≠ (0, 0) :=
        fun h0 ↦ mul_ne_zero ht_ne hq₂.ne' (Prod.mk.inj h0).2
      simp only [G, hz1, hz2, ↓reduceIte]
      rw [psi1Kernel_div_d_line1 hp₂ hq₂ hΔ hd_pos.ne' hb hd n.1 n.2 s hs_ne,
        psi1Kernel_div_d_line2 hp₂ hq₂ hΔ hd_pos.ne' hb hd n.1 n.2 t ht_ne,
        show (n.1 - s * p₁, n.2 - s * p₂) = (t * q₁, t * q₂) from
          Prod.ext (by linarith) (by linarith),
        show (n.1 - t * q₁, n.2 - t * q₂) = (s * p₁, s * p₂) from
          Prod.ext (by linarith) (by linarith)]
      have hc : ((Δ : ℤ) : ℂ) * ((((q₂ : ℝ) * ((p₂ : ℝ) * n.1 - (p₁ : ℝ) * n.2) /
            ((p₁ : ℝ) * q₂ - (p₂ : ℝ) * q₁) : ℝ) : ℂ)) +
          ((Δ : ℤ) : ℂ) * (((-(p₂ : ℝ) * ((q₂ : ℝ) * n.1 - (q₁ : ℝ) * n.2) /
            ((p₁ : ℝ) * q₂ - (p₂ : ℝ) * q₁) : ℝ) : ℂ)) = -(((n.2 * Δ : ℤ) : ℂ)) := by
        push_cast; rw [hΔc]; field_simp [hΔc_ne]; dsimp only [Δ]; push_cast; ring
      linear_combination F (s * p₁, s * p₂) * F (t * q₁, t * q₂) * hc
    · simp
  have hdisj01_02 : Disjoint S01 S02 := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    dsimp only [S01, S02] at hk1 hk2; split_ifs at hk1 with h1 <;> split_ifs at hk2 with h2
    · have hrp2 := Int.ediv_mul_cancel h1.1; have huq2 := Int.ediv_mul_cancel h2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
      rcases hk1 with rfl | rfl <;> rcases hk2 with h | h <;> have heq := Prod.mk.inj h
      · exact h1.2.1 (by rw [← hrp2, hdet0 (by linarith [heq.1]) (hrp2.trans huq2.symm), zero_mul])
      · exact h2.2.1 (huq2.symm.trans heq.2.symm)
      · exact h1.2.1 (hrp2.symm.trans heq.2)
      · exact h1.2.1 (by rw [← hrp2, hdet0 heq.1 heq.2, zero_mul])
    all_goals simp at hk1 hk2
  have hdisj01_12 : Disjoint S01 S12 := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    dsimp only [S01, S12] at hk1 hk2; split_ifs at hk1 with h1 <;> split_ifs at hk2 with h2
    · have hrp2 := Int.ediv_mul_cancel h1.1; obtain ⟨hs_ne, ht_ne⟩ := hst_ne h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
      rcases hk1 with rfl | rfl <;> rcases hk2 with h | h <;> have heq := Prod.mk.inj h
      · exact hs_ne ((mul_eq_zero.mp heq.2.symm).resolve_right hp₂.ne')
      · exact ht_ne ((mul_eq_zero.mp heq.2.symm).resolve_right hq₂.ne')
      · have h2' := (hst_sum h2).2; rw [← mul_right_cancel₀ hp₂.ne' heq.2, hrp2] at h2'
        exact ht_ne ((mul_eq_zero.mp (by linarith : (numT / Δ) * q₂ = 0)).resolve_right hq₂.ne')
      · exact h1.2.1 (by rw [← hrp2, hdet0 heq.1 heq.2, zero_mul])
    all_goals simp at hk1 hk2
  have hdisj02_12 : Disjoint S02 S12 := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    dsimp only [S02, S12] at hk1 hk2; split_ifs at hk1 with h1 <;> split_ifs at hk2 with h2
    · have huq2 := Int.ediv_mul_cancel h1.1; obtain ⟨hs_ne, ht_ne⟩ := hst_ne h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
      rcases hk1 with rfl | rfl <;> rcases hk2 with h | h <;> have heq := Prod.mk.inj h
      · exact hs_ne ((mul_eq_zero.mp heq.2.symm).resolve_right hp₂.ne')
      · exact ht_ne ((mul_eq_zero.mp heq.2.symm).resolve_right hq₂.ne')
      · exact hs_ne (hdet0 heq.1.symm heq.2.symm)
      · have h2' := (hst_sum h2).2; rw [← mul_right_cancel₀ hq₂.ne' heq.2, huq2] at h2'
        exact hs_ne ((mul_eq_zero.mp (by linarith : (numS / Δ) * p₂ = 0)).resolve_right hp₂.ne')
    all_goals simp at hk1 hk2
  have hST {s t : ℤ} (h1 : n.1 - s * p₁ = t * q₁) (h2 : n.2 - s * p₂ = t * q₂) :
      numS = s * Δ ∧ numT = t * Δ :=
    ⟨by dsimp only [numS, Δ]; linear_combination q₂ * h1 - q₁ * h2,
     by dsimp only [numT, Δ]; linear_combination p₁ * h2 - p₂ * h1⟩
  have hzero_out : ∀ k : ℤ × ℤ, k ∉ (S01 ∪ S02) ∪ S12 → G k = 0 := fun k hk_not ↦ by
    by_contra hGk
    have hk0_ne : k ≠ (0, 0) := fun h0 ↦ hGk (by simp [G, h0])
    have hfk : F k ≠ 0 := fun h0 ↦ hGk (by simp [G, hk0_ne, h0])
    have hfnk : F (n.1 - k.1, n.2 - k.2) ≠ 0 := fun h0 ↦ hGk (by simp [G, hk0_ne, h0])
    have hkern : psi1Kernel n.1 n.2 k.1 k.2 b d / d ≠ 0 := fun h0 ↦ hGk (by
      dsimp only [G]; split_ifs with h; exacts [(hk0_ne h).elim, by rw [h0]; simp])
    have hc_line0 {r₁ r₂ r : ℤ} (hr₂ : r₂ ≠ 0) (hk1 : k.1 ≠ 0) (hk0 : k.2 = 0) (hn2 : n.2 ≠ 0)
        (h : (n.1 - k.1, n.2 - k.2) = (r * r₁, r * r₂)) :
        (r₂ ∣ n.2 ∧ n.2 ≠ 0 ∧ n.1 ≠ (n.2 / r₂) * r₁) ∧ k = (n.1 - (n.2 / r₂) * r₁, 0) := by
      have hr2 : n.2 = r * r₂ := by simpa [hk0] using (Prod.mk.inj h).2
      have hdiv : n.2 / r₂ = r := by rw [hr2, Int.mul_ediv_cancel _ hr₂]
      have hk1_eq : k.1 = n.1 - r * r₁ := by linarith [(Prod.mk.inj h).1]
      exact ⟨⟨⟨r, by linarith⟩, hn2, fun h' ↦ hk1 (by rw [hk1_eq, ← hdiv, h', sub_self])⟩,
        Prod.ext (by rw [hk1_eq, hdiv]) hk0⟩
    have hc_to0 {r₁ r₂ s : ℤ} (hr₂ : r₂ ≠ 0) (hs : s ≠ 0) (hks : k = (s * r₁, s * r₂))
        (hnk0 : n.2 - k.2 = 0) (hne : r₂ * n.1 - r₁ * n.2 ≠ 0) :
        (r₂ ∣ n.2 ∧ n.2 ≠ 0 ∧ n.1 ≠ (n.2 / r₂) * r₁) ∧ k = ((n.2 / r₂) * r₁, (n.2 / r₂) * r₂) := by
      have hn2 : n.2 = s * r₂ := by linarith [show n.2 - s * r₂ = 0 by simpa [hks] using hnk0]
      have hdiv : n.2 / r₂ = s := by rw [hn2, Int.mul_ediv_cancel _ hr₂]
      exact ⟨⟨⟨s, by linarith⟩, by rw [hn2]; exact mul_ne_zero hs hr₂,
        fun h ↦ hne (by rw [hdiv] at h; rw [h, hn2]; ring)⟩, by rw [hks, hdiv]⟩
    rcases hsupp k hfk with hk0 | ⟨s, hks⟩ | ⟨t, hkt⟩
    · have hk1_ne : k.1 ≠ 0 := fun h0 ↦ hk0_ne (Prod.ext h0 hk0)
      have hn2_ne : n.2 ≠ 0 := by
        rw [hk0, psi1Kernel_div_d_line0 n.1 n.2 k.1 hk1_ne b d hd_pos.ne'] at hkern
        exact Int.cast_ne_zero.mp hkern
      rcases hsupp (n.1 - k.1, n.2 - k.2) hfnk with hnk0 | ⟨r, hnkr⟩ | ⟨u, hnku⟩
      · exact hn2_ne (by simpa [hk0] using hnk0)
      · obtain ⟨hc01, hk_eq⟩ := hc_line0 hp₂.ne' hk1_ne hk0 hn2_ne hnkr
        exact hk_not (by simp [S01, c01, hc01, hk_eq])
      · obtain ⟨hc02, hk_eq⟩ := hc_line0 hq₂.ne' hk1_ne hk0 hn2_ne hnku
        exact hk_not (by simp [S02, c02, hc02, hk_eq])
    · have hs_ne : s ≠ 0 := fun h0 ↦ hk0_ne (by rw [hks, h0, zero_mul, zero_mul])
      have hnumT_ne : numT ≠ 0 := fun h0 ↦ hkern (by
        rw [congrArg Prod.fst hks, congrArg Prod.snd hks,
          psi1Kernel_div_d_line1 hp₂ hq₂ hΔ hd_pos.ne' hb hd n.1 n.2 s hs_ne,
          show (p₂ : ℝ) * n.1 - (p₁ : ℝ) * n.2 = 0 by
            exact_mod_cast (by dsimp only [numT] at h0; linarith), mul_zero, zero_div])
      rcases hsupp (n.1 - k.1, n.2 - k.2) hfnk with hnk0 | ⟨m, hnkm⟩ | ⟨t, hnkt⟩
      · obtain ⟨hc01, hk_eq⟩ :=
          hc_to0 hp₂.ne' hs_ne hks hnk0 (fun h ↦ hnumT_ne (by dsimp only [numT]; linarith))
        exact hk_not (by simp [S01, c01, hc01, hk_eq])
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hnkm; rw [hks] at h1 h2
        exact hnumT_ne (by dsimp only [numT]; linear_combination p₁ * h2 - p₂ * h1)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hnkt; rw [hks] at h1 h2; obtain ⟨hS_eq, hT_eq⟩ := hST h1 h2
        have hc12 : c12 := ⟨⟨s, by linarith⟩, ⟨t, by linarith⟩,
          by rw [hS_eq]; exact mul_ne_zero hs_ne hΔ_ne, hnumT_ne⟩
        exact hk_not (by simp only [Finset.mem_union, S12, hc12, ↓reduceIte, Finset.mem_insert,
          hks, hS_eq, Int.mul_ediv_cancel _ hΔ_ne, true_or, or_true])
    · have ht_ne : t ≠ 0 := fun h0 ↦ hk0_ne (by rw [hkt, h0, zero_mul, zero_mul])
      have hnumS_ne : numS ≠ 0 := fun h0 ↦ hkern (by
        rw [congrArg Prod.fst hkt, congrArg Prod.snd hkt,
          psi1Kernel_div_d_line2 hp₂ hq₂ hΔ hd_pos.ne' hb hd n.1 n.2 t ht_ne,
          show (q₂ : ℝ) * n.1 - (q₁ : ℝ) * n.2 = 0 by
            exact_mod_cast (by dsimp only [numS] at h0; linarith), mul_zero, zero_div])
      rcases hsupp (n.1 - k.1, n.2 - k.2) hfnk with hnk0 | ⟨s, hnks⟩ | ⟨m, hnkm⟩
      · obtain ⟨hc02, hk_eq⟩ := hc_to0 hq₂.ne' ht_ne hkt hnk0 hnumS_ne
        exact hk_not (by simp [S02, c02, hc02, hk_eq])
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hnks; rw [hkt] at h1 h2
        obtain ⟨hS_eq, hT_eq⟩ := hST (s := s) (t := t) (by linarith) (by linarith)
        have hc12 : c12 := ⟨⟨s, by linarith⟩, ⟨t, by linarith⟩, hnumS_ne,
          by rw [hT_eq]; exact mul_ne_zero ht_ne hΔ_ne⟩
        exact hk_not (by simp only [Finset.mem_union, S12, hc12, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton, hkt, hT_eq, Int.mul_ediv_cancel _ hΔ_ne, or_true])
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hnkm; rw [hkt] at h1 h2
        exact hnumS_ne (by dsimp only [numS]; linear_combination q₂ * h1 - q₁ * h2)
  have hS_eq := (hasSum_sum_of_ne_finset_zero hzero_out).unique hG_sum
  rwa [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj01_12, hdisj02_12⟩),
    Finset.sum_union hdisj01_02, hsum01, hsum02, hsum12] at hS_eq

private theorem three_line_A1_A2_eq_zero {p₁ p₂ q₁ q₂ : ℤ} (hp₂ : 0 < p₂)
    (hΔ : 0 < p₁ * q₂ - p₂ * q₁) {A₁ A₂ : ℝ} {F : ℤ × ℤ → ℂ}
    (hmaster : ∀ n : ℤ × ℤ,
      term01 p₁ p₂ q₁ q₂ F n + term02 p₁ p₂ q₁ q₂ F n + term12 p₁ p₂ q₁ q₂ F n =
        ((((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) * (A₁ * n.1 + A₂ * n.2) : ℝ) : ℂ) * F n)
    (hα : ∃ m : ℤ, m ≠ 0 ∧ F (m, 0) ≠ 0) (hβ : ∃ m : ℤ, m ≠ 0 ∧ F (m * p₁, m * p₂) ≠ 0) :
    A₁ = 0 ∧ A₂ = 0 := by
  have hA1 : A₁ = 0 := by
    obtain ⟨m, hm_ne, hFm⟩ := hα; have h := hmaster (m, 0)
    simp only [term01, term02, term12, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
      zero_mul, Int.cast_zero, neg_zero, add_zero, ite_self] at h
    have hreal : ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) * (A₁ * (m : ℝ)) = 0 := by
      simpa using Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hFm)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hreal).resolve_left (Int.cast_ne_zero.mpr hΔ.ne'))
      ).resolve_right (Int.cast_ne_zero.mpr hm_ne)
  refine ⟨hA1, ?_⟩
  obtain ⟨m, hm_ne, hFm⟩ := hβ; have h := hmaster (m * p₁, m * p₂); rw [hA1] at h
  rw [show term01 p₁ p₂ q₁ q₂ F (m * p₁, m * p₂) = 0 by
      simp only [term01, Int.mul_ediv_cancel _ hp₂.ne', ne_eq, not_true_eq_false, and_false,
        ↓reduceIte],
    show term02 p₁ p₂ q₁ q₂ F (m * p₁, m * p₂) = 0 by
      simp only [term02]; split_ifs <;> simp [show p₂ * (m * p₁) - p₁ * (m * p₂) = 0 by ring],
    show term12 p₁ p₂ q₁ q₂ F (m * p₁, m * p₂) = 0 by
      simp only [term12, show p₁ * (m * p₂) - p₂ * (m * p₁) = 0 by ring, ne_eq,
        not_true_eq_false, and_false, ↓reduceIte], add_zero, add_zero] at h
  have hreal : ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) * (A₂ * ((m * p₂ : ℤ) : ℝ)) = 0 := by
    simpa using Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hFm)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hreal).resolve_left (Int.cast_ne_zero.mpr hΔ.ne'))
    ).resolve_right (Int.cast_ne_zero.mpr (mul_ne_zero hm_ne hp₂.ne'))

/-! ### Versions 1, 2, 3 and reduction to Theorem 1.5 (Eqs. (3.43)–(3.56)) -/

private theorem three_line_version1 {p₁ p₂ q₁ q₂ : ℤ} (hΔ : 0 < p₁ * q₂ - p₂ * q₁) {F : ℤ × ℤ → ℂ}
    (hmaster : ∀ n : ℤ × ℤ,
      term01 p₁ p₂ q₁ q₂ F n + term02 p₁ p₂ q₁ q₂ F n + term12 p₁ p₂ q₁ q₂ F n = 0)
    {d₀ p₂' q₂' u v : ℤ} (hd₀ : 0 < d₀) (hp₂_eq : p₂ = d₀ * p₂') (hq₂_eq : q₂ = d₀ * q₂')
    (hbez : p₂' * u + q₂' * v = 1)
    {s t : ℤ} (hs : s ≠ 0) (hs_ndvd : ¬(q₂' ∣ s)) (ht : t ≠ 0) (ht_ndvd : ¬(p₂' ∣ t)) :
    F (s * p₁, s * p₂) * F (t * q₁, t * q₂) = 0 := by
  let n : ℤ × ℤ := (s * p₁ + t * q₁, s * p₂ + t * q₂); let Δ : ℤ := p₁ * q₂ - p₂ * q₁
  have hnp2 : ¬(p₂ ∣ n.2) := fun ⟨k, hk⟩ ↦ ht_ndvd ⟨t * u + (k - s) * v, by
    have h2 : s * p₂' + t * q₂' = p₂' * k :=
      mul_left_cancel₀ hd₀.ne' (by dsimp only [n] at hk; rw [hp₂_eq, hq₂_eq] at hk; linarith)
    linear_combination -t * hbez + v * h2⟩
  have hnq2 : ¬(q₂ ∣ n.2) := fun ⟨k, hk⟩ ↦ hs_ndvd ⟨(k - t) * u + s * v, by
    have h2 : s * p₂' + t * q₂' = q₂' * k :=
      mul_left_cancel₀ hd₀.ne' (by dsimp only [n] at hk; rw [hp₂_eq, hq₂_eq] at hk; linarith)
    linear_combination -s * hbez + u * h2⟩
  have hn2_ne : n.2 ≠ 0 := fun h0 ↦ hnp2 (h0 ▸ dvd_zero p₂)
  have hS : q₂ * n.1 - q₁ * n.2 = s * Δ := by dsimp only [n, Δ]; ring
  have hT : p₁ * n.2 - p₂ * n.1 = t * Δ := by dsimp only [n, Δ]; ring
  have ht12 : term12 p₁ p₂ q₁ q₂ F n =
      -(((n.2 * Δ : ℤ) : ℂ)) * F (s * p₁, s * p₂) * F (t * q₁, t * q₂) := by
    dsimp only [term12]; split_ifs with h
    · rw [hS, hT, Int.mul_ediv_cancel _ hΔ.ne', Int.mul_ediv_cancel _ hΔ.ne']
    · exact (h ⟨⟨s, by linarith [hS]⟩, ⟨t, by linarith [hT]⟩,
        by rw [hS]; exact mul_ne_zero hs hΔ.ne', by rw [hT]; exact mul_ne_zero ht hΔ.ne'⟩).elim
  have h := hmaster n
  rw [show term01 p₁ p₂ q₁ q₂ F n = 0 by simp [term01, hnp2],
    show term02 p₁ p₂ q₁ q₂ F n = 0 by simp [term02, hnq2],
    ht12, zero_add, zero_add, mul_assoc] at h
  exact (mul_eq_zero.mp h).resolve_left
    (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (mul_ne_zero hn2_ne hΔ.ne')))

private theorem term01_add_term02_at {p₁ p₂ q₁ q₂ d₀ p₂' q₂' : ℤ} (hp₂ : 0 < p₂) (hq₂ : 0 < q₂)
    (hd₀ : 0 < d₀) (hp₂_eq : p₂ = d₀ * p₂') (hq₂_eq : q₂ = d₀ * q₂') (F : ℤ × ℤ → ℂ)
    {a m₂ : ℤ} (ha : a ≠ 0) (hm₂ : m₂ ≠ 0) (haδ : a + (p₁ * q₂' - p₂' * q₁) * m₂ ≠ 0) :
    let δ : ℤ := p₁ * q₂' - p₂' * q₁; let n : ℤ × ℤ := (a + p₁ * q₂' * m₂, d₀ * p₂' * q₂' * m₂)
    term01 p₁ p₂ q₁ q₂ F n + term02 p₁ p₂ q₁ q₂ F n = ((d₀ * d₀ * p₂' * q₂' : ℤ) : ℂ) *
      (((a + δ * m₂ : ℤ) : ℂ) * F (a, 0) * F ((q₂' * m₂) * p₁, (q₂' * m₂) * p₂) -
        (a : ℂ) * F (a + δ * m₂, 0) * F ((p₂' * m₂) * q₁, (p₂' * m₂) * q₂)) := by
  intro δ n; have hq₂'_pos : 0 < q₂' := by nlinarith
  have hn2_p : n.2 = (q₂' * m₂) * p₂ := by dsimp only [n]; rw [hp₂_eq]; ring
  have hn2_q : n.2 = (p₂' * m₂) * q₂ := by dsimp only [n]; rw [hq₂_eq]; ring
  have hn2_ne : n.2 ≠ 0 := by rw [hn2_p]; exact mul_ne_zero (mul_ne_zero hq₂'_pos.ne' hm₂) hp₂.ne'
  have hdiv_p : n.2 / p₂ = q₂' * m₂ := by rw [hn2_p, Int.mul_ediv_cancel _ hp₂.ne']
  have hdiv_q : n.2 / q₂ = p₂' * m₂ := by rw [hn2_q, Int.mul_ediv_cancel _ hq₂.ne']
  have hsub_p : n.1 - (n.2 / p₂) * p₁ = a := by rw [hdiv_p]; dsimp only [n]; ring
  have hsub_q : n.1 - (n.2 / q₂) * q₁ = a + δ * m₂ := by rw [hdiv_q]; dsimp only [n, δ]; ring
  have ht01 : term01 p₁ p₂ q₁ q₂ F n = ((d₀ * d₀ * p₂' * q₂' : ℤ) : ℂ) *
      (((a + δ * m₂ : ℤ) : ℂ) * F (a, 0) * F ((q₂' * m₂) * p₁, (q₂' * m₂) * p₂)) := by
    dsimp only [term01]; split_ifs with h
    · rw [hsub_p, hdiv_p, show p₂ * (q₂ * n.1 - q₁ * n.2) = (d₀ * d₀ * p₂' * q₂') * (a + δ * m₂)
        by dsimp only [n, δ]; rw [hp₂_eq, hq₂_eq]; ring]; push_cast; ring
    · exact (h ⟨⟨q₂' * m₂, by linarith [hn2_p]⟩, hn2_ne, fun h1 ↦ ha (by linarith [hsub_p])⟩).elim
  have ht02 : term02 p₁ p₂ q₁ q₂ F n = -((d₀ * d₀ * p₂' * q₂' : ℤ) : ℂ) *
      ((a : ℂ) * F (a + δ * m₂, 0) * F ((p₂' * m₂) * q₁, (p₂' * m₂) * q₂)) := by
    dsimp only [term02]; split_ifs with h
    · rw [hsub_q, hdiv_q, show q₂ * (p₂ * n.1 - p₁ * n.2) = (d₀ * d₀ * p₂' * q₂') * a
        by dsimp only [n]; rw [hp₂_eq, hq₂_eq]; ring]; push_cast; ring
    · exact (h ⟨⟨p₂' * m₂, by linarith [hn2_q]⟩, hn2_ne, fun h1 ↦ haδ (by linarith [hsub_q])⟩).elim
  rw [ht01, ht02]; ring

private theorem three_line_version2 {p₁ p₂ q₁ q₂ : ℤ} (hp₂ : 0 < p₂) (hq₂ : 0 < q₂)
    {F : ℤ × ℤ → ℂ} (hmaster : ∀ n : ℤ × ℤ,
      term01 p₁ p₂ q₁ q₂ F n + term02 p₁ p₂ q₁ q₂ F n + term12 p₁ p₂ q₁ q₂ F n = 0)
    {d₀ p₂' q₂' u v : ℤ} (hd₀ : 0 < d₀) (hp₂_eq : p₂ = d₀ * p₂') (hq₂_eq : q₂ = d₀ * q₂')
    (hbez : p₂' * u + q₂' * v = 1)
    {m₁ m₂ : ℤ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hndvd : ¬(p₁ * q₂' - p₂' * q₁ ∣ m₁)) :
    (((m₁ + (p₁ * q₂' - p₂' * q₁) * m₂ : ℤ) : ℂ) *
        F (m₁, 0) * F ((q₂' * m₂) * p₁, (q₂' * m₂) * p₂) -
      (m₁ : ℂ) * F (m₁ + (p₁ * q₂' - p₂' * q₁) * m₂, 0) *
        F ((p₂' * m₂) * q₁, (p₂' * m₂) * q₂)) = 0 := by
  let δ : ℤ := p₁ * q₂' - p₂' * q₁; let n : ℤ × ℤ := (m₁ + p₁ * q₂' * m₂, d₀ * p₂' * q₂' * m₂)
  have hΔ_eq : p₁ * q₂ - p₂ * q₁ = d₀ * δ := by rw [hp₂_eq, hq₂_eq]; dsimp only [δ]; ring
  have ht12 : term12 p₁ p₂ q₁ q₂ F n = 0 := by
    dsimp only [term12]; split_ifs with h
    · obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, _, _⟩ := h
      have hs_eq : q₂' * (m₁ + δ * m₂) = δ * s := mul_left_cancel₀ hd₀.ne' (by
        rw [← show q₂ * n.1 - q₁ * n.2 = d₀ * (q₂' * (m₁ + δ * m₂)) by
          dsimp only [n, δ]; rw [hq₂_eq]; ring, hs, hΔ_eq]; ring)
      have ht_eq : -(p₂' * m₁) = δ * t := mul_left_cancel₀ hd₀.ne' (by
        rw [← show p₁ * n.2 - p₂ * n.1 = d₀ * (-(p₂' * m₁)) by
          dsimp only [n]; rw [hp₂_eq]; ring, ht, hΔ_eq]; ring)
      exact (hndvd ⟨(-t) * u + (s - q₂' * m₂) * v, by
        linear_combination -m₁ * hbez - u * ht_eq + v * hs_eq⟩).elim
    · rfl
  have h := hmaster n
  rw [term01_add_term02_at hp₂ hq₂ hd₀ hp₂_eq hq₂_eq F hm₁ hm₂
    (fun h0 ↦ hndvd ⟨-m₂, by linarith⟩), ht12, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr (by
    rw [show d₀ * d₀ * p₂' * q₂' = p₂ * q₂ by rw [hp₂_eq, hq₂_eq]; ring]; positivity))

private theorem three_line_version3 {p₁ p₂ q₁ q₂ : ℤ} (hp₂ : 0 < p₂) (hq₂ : 0 < q₂)
    (hΔ : 0 < p₁ * q₂ - p₂ * q₁) {F : ℤ × ℤ → ℂ} (hmaster : ∀ n : ℤ × ℤ,
      term01 p₁ p₂ q₁ q₂ F n + term02 p₁ p₂ q₁ q₂ F n + term12 p₁ p₂ q₁ q₂ F n = 0)
    {d₀ p₂' q₂' : ℤ} (hd₀ : 0 < d₀) (hp₂_eq : p₂ = d₀ * p₂') (hq₂_eq : q₂ = d₀ * q₂') :
    let δ : ℤ := p₁ * q₂' - p₂' * q₁
    IsTrilinearSolution (fun m ↦ F (δ * m, 0) / (m : ℂ))
      (fun m ↦ F ((q₂' * m) * p₁, (q₂' * m) * p₂) / (m : ℂ))
      (fun m ↦ F ((p₂' * m) * q₁, (p₂' * m) * q₂) / (m : ℂ)) := by
  intro δ; rw [isTrilinearSolution_iff]; intro m₁ m₂ hm₁ hm₂ hm₁₂
  have hp₂'_pos : 0 < p₂' := by nlinarith
  have hq₂'_pos : 0 < q₂' := by nlinarith
  have hΔ_eq : p₁ * q₂ - p₂ * q₁ = d₀ * δ := by rw [hp₂_eq, hq₂_eq]; dsimp only [δ]; ring
  have hδ_pos : 0 < δ := by nlinarith
  let n : ℤ × ℤ := (δ * m₁ + p₁ * q₂' * m₂, d₀ * p₂' * q₂' * m₂)
  have h012 := term01_add_term02_at hp₂ hq₂ hd₀ hp₂_eq hq₂_eq F (mul_ne_zero hδ_pos.ne' hm₁) hm₂
    (by rw [show δ * m₁ + δ * m₂ = δ * (m₁ + m₂) by ring]; exact mul_ne_zero hδ_pos.ne' hm₁₂)
  have ht12 : term12 p₁ p₂ q₁ q₂ F n = -((d₀ * d₀ * p₂' * q₂' * δ : ℤ) : ℂ) * ((m₂ : ℂ) *
      F ((q₂' * (m₁ + m₂)) * p₁, (q₂' * (m₁ + m₂)) * p₂) *
      F ((p₂' * (-m₁)) * q₁, (p₂' * (-m₁)) * q₂)) := by
    let Δ : ℤ := p₁ * q₂ - p₂ * q₁
    have hS : q₂ * n.1 - q₁ * n.2 = (q₂' * (m₁ + m₂)) * Δ := by
      dsimp only [n, Δ, δ]; rw [hp₂_eq, hq₂_eq]; ring
    have hT : p₁ * n.2 - p₂ * n.1 = (p₂' * (-m₁)) * Δ := by
      dsimp only [n, Δ, δ]; rw [hp₂_eq, hq₂_eq]; ring
    dsimp only [term12]; split_ifs with h
    · rw [hS, hT, Int.mul_ediv_cancel _ hΔ.ne', Int.mul_ediv_cancel _ hΔ.ne',
        show n.2 * Δ = (d₀ * d₀ * p₂' * q₂' * δ) * m₂ by dsimp only [n, Δ]; rw [hΔ_eq]; ring]
      push_cast; ring
    · exact (h ⟨⟨q₂' * (m₁ + m₂), by linarith [hS]⟩, ⟨p₂' * (-m₁), by linarith [hT]⟩,
        by rw [hS]; exact mul_ne_zero (mul_ne_zero hq₂'_pos.ne' hm₁₂) hΔ.ne',
        by rw [hT]; exact mul_ne_zero (mul_ne_zero hp₂'_pos.ne' (neg_ne_zero.mpr hm₁)) hΔ.ne'⟩).elim
  have h := hmaster n; rw [h012, ht12, show δ * m₁ + δ * m₂ = δ * (m₁ + m₂) by ring] at h
  have hpoly : ((m₁ + m₂ : ℤ) : ℂ) * F (δ * m₁, 0) * F ((q₂' * m₂) * p₁, (q₂' * m₂) * p₂) -
      (m₁ : ℂ) * F (δ * (m₁ + m₂), 0) * F ((p₂' * m₂) * q₁, (p₂' * m₂) * q₂) -
      (m₂ : ℂ) * F ((q₂' * (m₁ + m₂)) * p₁, (q₂' * (m₁ + m₂)) * p₂) *
        F ((p₂' * (-m₁)) * q₁, (p₂' * (-m₁)) * q₂) = 0 :=
    (mul_eq_zero.mp (by push_cast at h ⊢; linear_combination h :
      ((d₀ * d₀ * p₂' * q₂' * δ : ℤ) : ℂ) * _ = 0)).resolve_left
      (Int.cast_ne_zero.mpr (by positivity))
  rw [Int.cast_neg, Int.cast_add]; rw [Int.cast_add] at hpoly
  field_simp [Int.cast_ne_zero.mpr hm₁, Int.cast_ne_zero.mpr hm₂,
    show (m₁ : ℂ) + (m₂ : ℂ) ≠ 0 by exact_mod_cast hm₁₂]; linear_combination hpoly

private theorem summable_line_fourierCoeff_div {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hper : IsLatticePeriodic Γ lam)
    {v : ℂ} (hv_mem : v ∈ dualLattice2Pi Γ) (hv_ne : v ≠ 0) :
    Summable (fun n : ℕ ↦
      ‖fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ)) ((((n : ℤ) + 1 : ℤ) : ℂ) * v) /
          (((n : ℤ) + 1 : ℤ) : ℂ)‖) := by
  have hlamC : ContDiff ℝ ∞ (fun z ↦ (lam z : ℂ)) := Complex.ofRealCLM.contDiff.comp hlam
  obtain ⟨C, hC⟩ := exists_norm_fourierCoeffLattice_le hlamC hper.ofReal 1
  have hns : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv_ne
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
      (max C 0 / Complex.normSq v)).congr fun n ↦ by push_cast; rfl)
  let m : ℤ := (n : ℤ) + 1; let k : dualLattice2Pi Γ := m • ⟨v, hv_mem⟩
  have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk_val : k.1 = ((m : ℤ) : ℂ) * v := by simp [k, zsmul_eq_mul]
  have hm_cast : ((m : ℤ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by dsimp only [m]; push_cast; ring
  have hden_ge : Complex.normSq v * ((n : ℝ) + 1) ^ 2 ≤ k.1.re ^ 2 + k.1.im ^ 2 + 1 := by
    rw [show k.1.re ^ 2 + k.1.im ^ 2 = Complex.normSq k.1 by rw [Complex.normSq_apply]; ring,
      hk_val, map_mul, hm_cast, Complex.normSq_ofReal]; nlinarith
  rw [norm_div, show ‖((m : ℤ) : ℂ)‖ = (n : ℝ) + 1 by
      rw [hm_cast, Complex.norm_real, Real.norm_of_nonneg hm_pos.le], ← hk_val]
  refine (div_le_self (norm_nonneg _) (by linarith)).trans <|
    ((by simpa only [pow_one] using hC k : _ ≤ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))).trans <|
    (mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hns (sq_pos_of_pos hm_pos)) hden_ge)
      (le_max_right C 0)).trans_eq (by rw [mul_inv, div_eq_mul_inv, one_div]; ring)

private theorem not_three_active_lines_normalized {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hper : IsLatticePeriodic Γ lam)
    {a₁ a₂ c₁ c₂ : ℝ} (hc : (c₁, c₂) ≠ (0, 0))
    (hsol : SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam)
    (h3 : SatisfiesThirdOrderWirtingerEq ((c₁ : ℂ) + Complex.I * c₂) lam)
    (e : Module.Basis (Fin 2) ℤ (dualLattice2Pi Γ)) {b d : ℝ} (hd : 0 < d)
    (he0 : (e 0 : ℂ) = 1) (he1 : (e 1 : ℂ) = (b : ℂ) + (d : ℂ) * Complex.I)
    (hspec : latticeSpectrum Γ (fun z ↦ (lam z : ℂ)) ⊆
      ((ℝ ∙ (1 : ℂ) : Submodule ℝ ℂ) : Set ℂ) ∪
        ((ℝ ∙ ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) : Submodule ℝ ℂ) : Set ℂ) ∪
        ((ℝ ∙ ((-1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) : Submodule ℝ ℂ) : Set ℂ))
    (hact0 : ∃ k ∈ latticeSpectrum Γ (fun z ↦ (lam z : ℂ)),
      k ≠ 0 ∧ k ∈ (ℝ ∙ (1 : ℂ) : Submodule ℝ ℂ))
    (hact1 : ∃ k ∈ latticeSpectrum Γ (fun z ↦ (lam z : ℂ)),
      k ≠ 0 ∧ k ∈ (ℝ ∙ ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) : Submodule ℝ ℂ))
    (hact2 : ∃ k ∈ latticeSpectrum Γ (fun z ↦ (lam z : ℂ)),
      k ≠ 0 ∧ k ∈ (ℝ ∙ ((-1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) : Submodule ℝ ℂ)) : False := by
  let Λ : ℂ → ℂ := fun z ↦ (lam z : ℂ)
  have hL_ex {v : ℂ} (hact : ∃ k ∈ latticeSpectrum Γ Λ, k ≠ 0 ∧ k ∈ (ℝ ∙ v : Submodule ℝ ℂ)) :
      ∃ t : ℝ, t ≠ 0 ∧ (t : ℂ) * v ∈ dualLattice2Pi Γ := by
    obtain ⟨k, hs, hne, hL⟩ := hact; obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hL
    exact ⟨t, fun h0 ↦ hne (by rw [← ht, h0, zero_smul]),
      by rw [← real_smul, ht]; exact (mem_latticeSpectrum_iff.mp hs).1⟩
  obtain ⟨p₁, p₂, q₁, q₂, hp₂, hq₂, hΔ, hb, hd_eq, hmem0, hmem1, hmem2⟩ :=
    three_line_lattice_params Γ e hd he0 he1 (hL_ex hact1) (hL_ex hact2)
  have hc1_zero : c₁ = 0 := by
    obtain ⟨k, hs, hne, hL0⟩ := hact0; obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hL0
    exact c1_eq_zero_of_real_spec (hlam.of_le (by simp)) hper h3 (r := r)
      (fun h0 ↦ hne (by rw [← hr, h0, zero_smul]))
      (by rwa [show (r : ℂ) = k by simpa [real_smul] using hr])
  have hc2_ne : c₂ ≠ 0 := fun hc2 ↦ hc (Prod.ext hc1_zero hc2)
  let F : ℤ × ℤ → ℂ := fun p ↦ fourierCoeffLattice Γ Λ (latticeNode b d p)
  have hint := (satisfiesFourierKillingSystem_iff_int e he0 he1 a₁ a₂ c₁ c₂ lam).mp hsol
  rw [hc1_zero, satisfiesIntFourierKillingSystem_def] at hint
  let A₁ : ℝ := a₁ / (-c₂ * d); let A₂ : ℝ := (b * a₁ + d * a₂) / (-c₂ * d)
  have heq : ∀ n : ℤ × ℤ, HasSum (fun k : {k : ℤ × ℤ // k ≠ (0, 0)} ↦
      ((psi1Kernel n.1 n.2 k.1.1 k.1.2 b d / d : ℝ) : ℂ) * F k.1 * F (n.1 - k.1.1, n.2 - k.1.2))
      (((A₁ * n.1 + A₂ * n.2 : ℝ) : ℂ) * F n) := fun n ↦ by
    have h1 := ((hint n).mul_left (((-c₂ * d : ℝ)⁻¹ : ℝ) : ℂ)).congr_fun
      (g := fun k ↦ ((psi1Kernel n.1 n.2 k.1.1 k.1.2 b d / d : ℝ) : ℂ) *
        F k.1 * F (n.1 - k.1.1, n.2 - k.1.2)) fun k ↦ by
      dsimp only [F, Λ, latticeNode]
      rw [psiKernel_def, zero_mul, add_zero, ← mul_assoc, ← mul_assoc, ← ofReal_mul,
        show (-c₂ * d)⁻¹ * (-c₂ * psi1Kernel n.1 n.2 k.1.1 k.1.2 b d) =
          psi1Kernel n.1 n.2 k.1.1 k.1.2 b d / d by field_simp [hc2_ne, hd.ne']]
    dsimp only [F, Λ, latticeNode]
    rwa [← mul_assoc, ← ofReal_mul, show (-c₂ * d)⁻¹ * (a₁ * n.1 + (b * a₁ + d * a₂) * n.2) =
      A₁ * n.1 + A₂ * n.2 by dsimp only [A₁, A₂]; field_simp [hc2_ne, hd.ne']; ring] at h1
  have hsupp : ∀ k : ℤ × ℤ, F k ≠ 0 →
      k.2 = 0 ∨ (∃ m : ℤ, k = (m * p₁, m * p₂)) ∨ (∃ m : ℤ, k = (m * q₁, m * q₂)) := fun k hk ↦ by
    rcases hspec (mem_latticeSpectrum_iff.mpr ⟨latticeNode_mem e he0 he1 k, hk⟩) with (h0 | h1) | h2
    exacts [Or.inl ((hmem0 k).mp h0), Or.inr (Or.inl ((hmem1 k).mp h1)),
      Or.inr (Or.inr ((hmem2 k).mp h2))]
  have hact_line {L : Submodule ℝ ℂ} (hact : ∃ k ∈ latticeSpectrum Γ Λ, k ≠ 0 ∧ k ∈ L) :
      ∃ p : ℤ × ℤ, p ≠ (0, 0) ∧ F p ≠ 0 ∧ latticeNode b d p ∈ L := by
    obtain ⟨k, hs, hne, hL⟩ := hact; obtain ⟨hm, hcf⟩ := mem_latticeSpectrum_iff.mp hs
    have hkp : k = latticeNode b d _ := coe_eq_latticeNode e he0 he1 ⟨k, hm⟩
    exact ⟨_, fun h0 ↦ hne (by rw [hkp, h0]; simp [latticeNode]), by dsimp only [F]; rwa [← hkp],
      hkp ▸ hL⟩
  have hα_ex : ∃ m : ℤ, m ≠ 0 ∧ F (m, 0) ≠ 0 := by
    obtain ⟨p, hne, hFp, hL⟩ := hact_line hact0; have hp2 : p.2 = 0 := (hmem0 p).mp hL
    exact ⟨p.1, fun h0 ↦ hne (Prod.ext h0 hp2), (Prod.ext rfl hp2.symm : (p.1, (0 : ℤ)) = p) ▸ hFp⟩
  have hβ_ex : ∃ m : ℤ, m ≠ 0 ∧ F (m * p₁, m * p₂) ≠ 0 := by
    obtain ⟨p, hne, hFp, hL⟩ := hact_line hact1; obtain ⟨m, rfl⟩ := (hmem1 p).mp hL
    exact ⟨m, fun h0 ↦ hne (by simp [h0]), hFp⟩
  have hγ_ex : ∃ m : ℤ, m ≠ 0 ∧ F (m * q₁, m * q₂) ≠ 0 := by
    obtain ⟨p, hne, hFp, hL⟩ := hact_line hact2; obtain ⟨m, rfl⟩ := (hmem2 p).mp hL
    exact ⟨m, fun h0 ↦ hne (by simp [h0]), hFp⟩
  have hmaster0 := three_line_master_eq hp₂ hq₂ hΔ hd hb hd_eq hsupp heq
  obtain ⟨hA1, hA2⟩ := three_line_A1_A2_eq_zero hp₂ hΔ hmaster0 hα_ex hβ_ex
  have hmaster : ∀ n : ℤ × ℤ,
      term01 p₁ p₂ q₁ q₂ F n + term02 p₁ p₂ q₁ q₂ F n + term12 p₁ p₂ q₁ q₂ F n = 0 :=
    fun n ↦ by simpa [hA1, hA2] using hmaster0 n
  let d₀ : ℤ := (Int.gcd p₂ q₂ : ℤ); let p₂' : ℤ := p₂ / d₀; let q₂' : ℤ := q₂ / d₀
  have hd₀_pos : 0 < d₀ :=
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hp₂.ne' (Int.gcd_eq_zero_iff.mp h0).1)
  have hp₂_eq : p₂ = d₀ * p₂' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left p₂ q₂)).symm
  have hq₂_eq : q₂ = d₀ * q₂' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right p₂ q₂)).symm
  have hp₂'_pos : 0 < p₂' := by nlinarith
  have hq₂'_pos : 0 < q₂' := by nlinarith
  let uB : ℤ := Int.gcdA p₂ q₂; let vB : ℤ := Int.gcdB p₂ q₂
  have hbez : p₂' * uB + q₂' * vB = 1 := by
    have h := Int.gcd_eq_gcd_ab p₂ q₂; change d₀ = p₂ * uB + q₂ * vB at h
    rw [hp₂_eq, hq₂_eq] at h; exact mul_left_cancel₀ hd₀_pos.ne' (by linarith)
  let δ : ℤ := p₁ * q₂' - p₂' * q₁
  have hδ_pos : 0 < δ := by
    have : p₁ * q₂ - p₂ * q₁ = d₀ * δ := by rw [hp₂_eq, hq₂_eq]; dsimp only [δ]; ring
    nlinarith
  have hanti_dir (r₁ r₂ m : ℤ) :
      F ((-m) * r₁, (-m) * r₂) / ((-m : ℤ) : ℂ) = -conj (F (m * r₁, m * r₂) / (m : ℂ)) := by
    have hnode : latticeNode b d ((-m) * r₁, (-m) * r₂) = -latticeNode b d (m * r₁, m * r₂) := by
      simp only [latticeNode]; push_cast; ring
    dsimp only [F]; rw [hnode, fourierCoeffLattice_neg_ofReal Γ lam]; simp [div_neg, Λ]
  have hsum_dir (a₁ a₂ : ℤ) (hne : (a₁, a₂) ≠ (0, 0)) :
      Summable (fun n : ℕ ↦ ‖Complex.I * (F (((n : ℤ) + 1) * a₁, ((n : ℤ) + 1) * a₂) /
        (((n : ℤ) + 1 : ℤ) : ℂ))‖) :=
    (summable_line_fourierCoeff_div hlam hper (latticeNode_mem e he0 he1 (a₁, a₂))
      fun h0 ↦ hne (latticeNode_injective hd.ne' (by simpa [latticeNode] using h0))).congr
      fun n ↦ by
        simp only [norm_mul, Complex.norm_I, one_mul, F, Λ]
        congr 1; congr 1; congr 1; simp only [latticeNode]; push_cast; ring
  have h1d := theorem_1_3 ((three_line_version3 hp₂ hq₂ hΔ hmaster hd₀_pos hp₂_eq hq₂_eq
      ).smul_complex Complex.I)
    (isHermitianSeq_I_smul fun m _ ↦ by
      rw [show (p₁ * q₂' - p₂' * q₁) * (-m) = (-m) * δ by dsimp only [δ]; ring,
        show (p₁ * q₂' - p₂' * q₁) * m = m * δ by dsimp only [δ]; ring]
      simpa only [mul_zero] using hanti_dir δ 0 m)
    (isHermitianSeq_I_smul fun m _ ↦ by
      simpa [mul_assoc, mul_left_comm q₂'] using hanti_dir (q₂' * p₁) (q₂' * p₂) m)
    (isHermitianSeq_I_smul fun m _ ↦ by
      simpa [mul_assoc, mul_left_comm p₂'] using hanti_dir (p₂' * q₁) (p₂' * q₂) m)
    (hasL1Decay_iff.mpr ((((hsum_dir δ 0 fun h ↦ hδ_pos.ne' (Prod.mk.inj h).1).congr fun n ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm ((n : ℤ) + 1), zero_mul, δ]).add
      ((hsum_dir (q₂' * p₁) (q₂' * p₂) fun h ↦
        mul_ne_zero hq₂'_pos.ne' hp₂.ne' (Prod.mk.inj h).2).congr fun n ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm q₂'])).add
      ((hsum_dir (p₂' * q₁) (p₂' * q₂) fun h ↦
        mul_ne_zero hp₂'_pos.ne' hq₂.ne' (Prod.mk.inj h).2).congr fun n ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm p₂'])))
  have hvan {w : ℤ → ℂ} {m : ℤ} (hm : m ≠ 0) (h : (Complex.I • (fun k ↦ w k / (k : ℂ))) m = 0) :
      w m = 0 :=
    (div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left Complex.I_ne_zero)).resolve_right
      (Int.cast_ne_zero.mpr hm)
  have hcase1 (hβ0 : ∀ m : ℤ, m ≠ 0 → F ((q₂' * m) * p₁, (q₂' * m) * p₂) = 0)
      (hγ0 : ∀ m : ℤ, m ≠ 0 → F ((p₂' * m) * q₁, (p₂' * m) * q₂) = 0) : False := by
    obtain ⟨m, hm_ne, hFm⟩ := hβ_ex; obtain ⟨l, hl_ne, hFl⟩ := hγ_ex
    exact mul_ne_zero hFm hFl (three_line_version1 hΔ hmaster hd₀_pos hp₂_eq hq₂_eq hbez hm_ne
      (fun ⟨k, hk⟩ ↦ hFm (hk ▸ hβ0 k fun h0 ↦ hm_ne (by rw [hk, h0, mul_zero]))) hl_ne
      (fun ⟨k, hk⟩ ↦ hFl (hk ▸ hγ0 k fun h0 ↦ hl_ne (by rw [hk, h0, mul_zero]))))
  have hα_ndvd (hα0 : ∀ m : ℤ, m ≠ 0 → F (δ * m, 0) = 0) :
      ∃ m : ℤ, m ≠ 0 ∧ ¬(δ ∣ m) ∧ F (m, 0) ≠ 0 := by
    obtain ⟨m, hm_ne, hFm⟩ := hα_ex
    exact ⟨m, hm_ne, fun ⟨k, hk⟩ ↦ hFm (hk ▸ hα0 k fun h0 ↦ hm_ne (by rw [hk, h0, mul_zero])), hFm⟩
  rcases isOneDimSeqSolution_iff.mp h1d with h1 | h2 | h3
  · exact hcase1 (fun m hm ↦ hvan hm (h1 m hm).1) (fun m hm ↦ hvan hm (h1 m hm).2)
  · obtain ⟨m, hm_ne, hdvd, hFm⟩ := hα_ndvd fun m hm ↦ hvan hm (h2 m hm).1
    have hγ0 : ∀ m : ℤ, m ≠ 0 → F ((p₂' * m) * q₁, (p₂' * m) * q₂) = 0 :=
      fun m hm ↦ hvan hm (h2 m hm).2
    refine hcase1 (fun m₂ hm₂ ↦ ?_) hγ0
    have hv2 := three_line_version2 hp₂ hq₂ hmaster hd₀_pos hp₂_eq hq₂_eq hbez hm_ne hm₂ hdvd
    rw [hγ0 m₂ hm₂, mul_zero, sub_zero] at hv2
    exact (mul_eq_zero.mp hv2).resolve_left (mul_ne_zero
      (Int.cast_ne_zero.mpr fun h0 ↦ hdvd ⟨-m₂, by linarith⟩) hFm)
  · obtain ⟨m, hm_ne, hdvd, hFm⟩ := hα_ndvd fun m hm ↦ hvan hm (h3 m hm).1
    have hβ0 : ∀ m : ℤ, m ≠ 0 → F ((q₂' * m) * p₁, (q₂' * m) * p₂) = 0 :=
      fun m hm ↦ hvan hm (h3 m hm).2
    refine hcase1 hβ0 (fun m₂ hm₂ ↦ ?_)
    let m₁ : ℤ := m - δ * m₂
    have hm₁_ndvd : ¬(δ ∣ m₁) := fun ⟨k, hk⟩ ↦ hdvd ⟨k + m₂, by dsimp only [m₁] at hk; linarith⟩
    have hm₁_ne : m₁ ≠ 0 := fun h0 ↦ hm₁_ndvd (h0 ▸ dvd_zero δ)
    have hv2 := three_line_version2 hp₂ hq₂ hmaster hd₀_pos hp₂_eq hq₂_eq hbez hm₁_ne hm₂ hm₁_ndvd
    rw [hβ0 m₂ hm₂, mul_zero, zero_sub, neg_eq_zero,
      show m₁ + (p₁ * q₂' - p₂' * q₁) * m₂ = m by dsimp only [m₁, δ]; ring] at hv2
    exact (mul_eq_zero.mp hv2).resolve_left (mul_ne_zero (Int.cast_ne_zero.mpr hm₁_ne) hFm)

/-! ### Main Theorem 1.2 -/

private theorem exp_mul_span_mem {θ φ r : ℝ} {v z : ℂ}
    (heq : Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) = (r : ℂ) * v)
    (hz : z ∈ (ℝ ∙ Complex.exp (Complex.I * (φ : ℂ)) : Submodule ℝ ℂ)) :
    Complex.exp (Complex.I * (θ : ℂ)) * z ∈ (ℝ ∙ v : Submodule ℝ ℂ) := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine Submodule.mem_span_singleton.mpr ⟨t * r, ?_⟩
  rw [real_smul, real_smul, ofReal_mul, mul_assoc, ← heq, ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem exp_pi_div_three_eq : Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) =
    ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]; simp
  · rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]; simp; ring

/-- Shift rigidity for the quadratic Fourier Killing system: if a smooth `Γ`-periodic real
function `lam` solves the quadratic Fourier Killing system for some `(c₁, c₂) ≠ (0, 0)` and
`lam + lam₀` also solves the same system for some `lam₀ ≠ 0`, then `lam` is a one-dimensional
periodic function. -/
theorem theorem_1_2 (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hper : IsLatticePeriodic Γ lam)
    {a₁ a₂ c₁ c₂ : ℝ} (hc : (c₁, c₂) ≠ (0, 0))
    (hsol : SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam)
    {lam₀ : ℝ} (hlam₀ : lam₀ ≠ 0)
    (hshift : SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ (fun z ↦ lam z + lam₀)) :
    IsOneDimensionalPeriodic Γ lam := by
  let Λ : ℂ → ℂ := fun z ↦ (lam z : ℂ); let c : ℂ := (c₁ : ℂ) + Complex.I * c₂
  let R₀ : Submodule ℝ ℂ := ℝ ∙ (1 : ℂ)
  let R₁ : Submodule ℝ ℂ := ℝ ∙ ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I)
  let R₂ : Submodule ℝ ℂ := ℝ ∙ ((-1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I)
  have hc_ne : c ≠ 0 := fun h0 ↦ hc (Prod.ext (by simpa [c] using congrArg Complex.re h0)
    (by simpa [c] using congrArg Complex.im h0))
  have hlam3 : ContDiff ℝ 3 lam := hlam.of_le (by simp)
  have h3 := (proposition_1_1_fourier hlam3 hper a₁ a₂ c₁ c₂).1 ⟨lam₀, hlam₀, hsol, hshift⟩
  obtain ⟨α, L₀, L₁, L₂, -, hL₀, hL₁, hL₂, hfr0, hfr1, hfr2, -, -, -, hiff⟩ :=
    proposition_1_2 Γ hc_ne
  have hspec : latticeSpectrum Γ Λ ⊆ (L₀ : Set ℂ) ∪ (L₁ : Set ℂ) ∪ (L₂ : Set ℂ) :=
    (hiff lam hlam3 hper).mp h3
  let Act (L : Submodule ℝ ℂ) : Prop := ∃ k ∈ latticeSpectrum Γ Λ, k ≠ 0 ∧ k ∈ L
  have h1d (L : Submodule ℝ ℂ) (hfr : Module.finrank ℝ L = 1)
      (h : ∀ k ∈ latticeSpectrum Γ Λ, k ≠ 0 → k ∈ L) : IsOneDimensionalPeriodic Γ lam :=
    (isOneDimensionalPeriodic_iff_spectrum_subset_line hlam hper).mpr
      ⟨L, hfr, fun k hk ↦ by by_cases h0 : k = 0; exacts [h0 ▸ L.zero_mem, h k hk h0]⟩
  have hpair (LA LB : Submodule ℝ ℂ) (h : ∀ k ∈ latticeSpectrum Γ Λ, k ≠ 0 → k ∈ LA ∨ k ∈ LB) :
      latticeSpectrum Γ Λ ⊆ (LA : Set ℂ) ∪ LB :=
    fun k hk ↦ by by_cases h0 : k = 0; exacts [Or.inl (h0 ▸ LA.zero_mem), h k hk h0]
  have hno_pair (θ : ℝ) (LA LB : Submodule ℝ ℂ)
      (hLA : LA = ℝ ∙ Complex.exp (Complex.I * (θ : ℂ)))
      (hLB : LB = ℝ ∙ Complex.exp (Complex.I * ((θ + Real.pi / 3 : ℝ) : ℂ)) ∨
        LB = ℝ ∙ Complex.exp (Complex.I * ((θ - 2 * (Real.pi / 3) : ℝ) : ℂ)))
      (hsub : latticeSpectrum Γ Λ ⊆ (LA : Set ℂ) ∪ (LB : Set ℂ))
      (hA : Act LA) (hB : Act LB) : False := by
    let u : ℂ := Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
    let Γ' := ZLattice.comap ℝ Γ
      (mulLeftCLE (conj u) ((map_ne_zero (starRingEnd ℂ)).mpr hu_ne)).toLinearMap
    let lam' : ℂ → ℝ := fun z ↦ lam (conj u * z)
    obtain ⟨a₁', a₂', c₁', c₂', hc', hlam', hper', hsol', h3', -, -, hspec_iff⟩ :=
      similarity_transform hlam hper hc hsol hlam₀ hshift hu_ne
    have hmapA {k : ℂ} (hk : k ∈ LA) : u * k ∈ R₀ := exp_mul_span_mem (r := 1) (by simp) (hLA ▸ hk)
    have hmapB {k : ℂ} (hk : k ∈ LB) : u * k ∈ R₁ := by
      rcases hLB with rfl | rfl
      · exact exp_mul_span_mem (r := 1 / 2)
          (by rw [show -θ + (θ + Real.pi / 3) = Real.pi / 3 by ring, exp_pi_div_three_eq]) hk
      · exact exp_mul_span_mem (r := -1 / 2) (by
          rw [show Complex.I * ((-θ + (θ - 2 * (Real.pi / 3)) : ℝ) : ℂ) =
              Complex.I * ((Real.pi / 3 : ℝ) : ℂ) - Real.pi * Complex.I by push_cast; ring,
            Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, exp_pi_div_three_eq]
          push_cast; ring) hk
    have hspec' : latticeSpectrum Γ' (fun z ↦ (lam' z : ℂ)) ⊆ (R₀ : Set ℂ) ∪ R₁ := fun k' hk' ↦ by
      have hmul : u * (u⁻¹ * k') = k' := mul_inv_cancel_left₀ hu_ne k'
      rcases hsub ((hspec_iff (u⁻¹ * k')).mp (by rwa [hmul])) with hA' | hB'
      exacts [Or.inl (hmul ▸ hmapA hA'), Or.inr (hmul ▸ hmapB hB')]
    obtain ⟨k0, h0s, h0ne, h0L⟩ := hA; obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hmapA h0L)
    obtain ⟨k1, h1s, h1ne, h1L⟩ := hB; obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hmapB h1L)
    exact not_two_active_lines (hlam'.of_le (by simp)) hper' hc' hsol' h3' hspec'
      ⟨r, fun h0 ↦ mul_ne_zero hu_ne h0ne (by rw [← hr, h0, zero_smul]), by
        rw [← mul_one (r : ℂ), ← real_smul, hr]; exact (hspec_iff k0).mpr h0s⟩
      ⟨s, fun h0 ↦ mul_ne_zero hu_ne h1ne (by rw [← hs, h0, zero_smul]), by
        rw [← real_smul, hs]; exact (hspec_iff k1).mpr h1s⟩
  by_cases h0 : Act L₀ <;> by_cases h1 : Act L₁ <;> by_cases h2 : Act L₂
  · -- All three lines active: combine rotation by `exp(-I * α)` and rescaling by `x₀⁻¹`.
    obtain ⟨x₀, hx₀_pos, hx₀_mem, hx₀_gen⟩ :=
      exists_min_pos_line_generator (dualLattice2Pi Γ) (Complex.exp_ne_zero _) <| by
        obtain ⟨k, hs, hne, hL⟩ := h0; obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hL₀ ▸ hL)
        exact ⟨t, fun ht0 ↦ hne (by rw [← ht, ht0, zero_smul]),
          by rw [← real_smul, ht]; exact (mem_latticeSpectrum_iff.mp hs).1⟩
    let u : ℂ := ((x₀⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ))
    have hu_ne : u ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero hx₀_pos.ne'))
      (Complex.exp_ne_zero _)
    let Γ' := ZLattice.comap ℝ Γ
      (mulLeftCLE (conj u) ((map_ne_zero (starRingEnd ℂ)).mpr hu_ne)).toLinearMap
    let lam' : ℂ → ℝ := fun z ↦ lam (conj u * z)
    obtain ⟨a₁', a₂', c₁', c₂', hc', hlam', hper', hsol', h3', -, hdual_iff, hspec_iff⟩ :=
      similarity_transform hlam hper hc hsol hlam₀ hshift hu_ne
    have hsmul_u {L : Submodule ℝ ℂ} {k : ℂ}
        (h : Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) * k ∈ L) : u * k ∈ L := by
      simpa [u, real_smul, mul_assoc] using L.smul_mem x₀⁻¹ h
    have hmap0 {k : ℂ} (hk : k ∈ L₀) : u * k ∈ R₀ :=
      hsmul_u (exp_mul_span_mem (r := 1) (by simp) (hL₀ ▸ hk))
    have hmap1 {k : ℂ} (hk : k ∈ L₁) : u * k ∈ R₁ := hsmul_u (exp_mul_span_mem (r := 1 / 2)
      (by rw [show -α + (α + Real.pi / 3) = Real.pi / 3 by ring, exp_pi_div_three_eq]) (hL₁ ▸ hk))
    have hmap2 {k : ℂ} (hk : k ∈ L₂) : u * k ∈ R₂ := hsmul_u (exp_mul_span_mem (r := 1 / 2) (by
      rw [show -α + (α + 2 * (Real.pi / 3)) = Real.pi - Real.pi / 3 by ring]
      apply Complex.ext
      · rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]; simp
      · rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]; simp; ring)
      (hL₂ ▸ hk))
    have hmul_exp (t : ℝ) : u * ((t : ℂ) * Complex.exp (Complex.I * (α : ℂ))) =
        ((x₀⁻¹ * t : ℝ) : ℂ) := by
      dsimp only [u]; rw [mul_assoc, mul_left_comm (Complex.exp _), ← Complex.exp_add, ← mul_add,
        ← ofReal_add, neg_add_cancel, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ofReal_mul]
    have h1_mem : (1 : ℂ) ∈ dualLattice2Pi Γ' := by
      have h := (hdual_iff ((x₀ : ℂ) * Complex.exp (Complex.I * (α : ℂ)))).mpr hx₀_mem
      rwa [hmul_exp x₀, inv_mul_cancel₀ hx₀_pos.ne', ofReal_one] at h
    have h1_min : ∀ x : ℝ, (x : ℂ) ∈ dualLattice2Pi Γ' → ∃ m : ℤ, x = m := fun x hx ↦ by
      obtain ⟨m, hm⟩ := hx₀_gen (x₀ * x) ((hdual_iff _).mp (by
        rwa [hmul_exp (x₀ * x), ← mul_assoc, inv_mul_cancel₀ hx₀_pos.ne', one_mul]))
      exact ⟨m, mul_left_cancel₀ hx₀_pos.ne' (by linarith)⟩
    obtain ⟨e', b', d', -, -, hd', he'0, he'1⟩ :=
      exists_normalized_basis_with_unit_real Γ' h1_mem h1_min
    have hspec' : latticeSpectrum Γ' (fun z ↦ (lam' z : ℂ)) ⊆ (R₀ : Set ℂ) ∪ R₁ ∪ R₂ :=
      fun k' hk' ↦ by
        have hmul : u * (u⁻¹ * k') = k' := mul_inv_cancel_left₀ hu_ne k'
        rcases hspec ((hspec_iff (u⁻¹ * k')).mp (by rwa [hmul])) with (hA | hB) | hC
        exacts [Or.inl (Or.inl (hmul ▸ hmap0 hA)), Or.inl (Or.inr (hmul ▸ hmap1 hB)),
          Or.inr (hmul ▸ hmap2 hC)]
    have hact_lift {L L' : Submodule ℝ ℂ} (hmap : ∀ {k}, k ∈ L → u * k ∈ L')
        (hact : Act L) : ∃ k ∈ latticeSpectrum Γ' (fun z ↦ (lam' z : ℂ)), k ≠ 0 ∧ k ∈ L' := by
      obtain ⟨k, hs, hne, hL⟩ := hact
      exact ⟨u * k, (hspec_iff k).mpr hs, mul_ne_zero hu_ne hne, hmap hL⟩
    exact (not_three_active_lines_normalized hlam' hper' hc' hsol' h3' e' hd' he'0 he'1 hspec'
      (hact_lift hmap0 h0) (hact_lift hmap1 h1) (hact_lift hmap2 h2)).elim
  · exact (hno_pair α L₀ L₁ hL₀ (Or.inl hL₁) (hpair L₀ L₁ fun k hk hne ↦
      (hspec hk).elim id fun hC ↦ (h2 ⟨k, hk, hne, hC⟩).elim) h0 h1).elim
  · exact (hno_pair (α + 2 * (Real.pi / 3)) L₂ L₀ hL₂
      (Or.inr (by rw [hL₀, show α + 2 * (Real.pi / 3) - 2 * (Real.pi / 3) = α by ring]))
      (hpair L₂ L₀ fun k hk hne ↦ (hspec hk).elim
        (fun h ↦ h.elim Or.inr fun hB ↦ (h1 ⟨k, hk, hne, hB⟩).elim) Or.inl) h2 h0).elim
  · exact h1d L₀ hfr0 fun k hk hne ↦ (hspec hk).elim
      (fun h ↦ h.elim id fun hB ↦ (h1 ⟨k, hk, hne, hB⟩).elim) fun hC ↦ (h2 ⟨k, hk, hne, hC⟩).elim
  · exact (hno_pair (α + Real.pi / 3) L₁ L₂ hL₁
      (Or.inl (by rw [hL₂, show α + Real.pi / 3 + Real.pi / 3 = α + 2 * (Real.pi / 3) by ring]))
      (hpair L₁ L₂ fun k hk hne ↦ (hspec hk).elim
        (fun h ↦ h.elim (fun hA ↦ (h0 ⟨k, hk, hne, hA⟩).elim) Or.inl) Or.inr) h1 h2).elim
  · exact h1d L₁ hfr1 fun k hk hne ↦ (hspec hk).elim
      (fun h ↦ h.elim (fun hA ↦ (h0 ⟨k, hk, hne, hA⟩).elim) id) fun hC ↦ (h2 ⟨k, hk, hne, hC⟩).elim
  · exact h1d L₂ hfr2 fun k hk hne ↦ (hspec hk).elim
      (fun h ↦ h.elim (fun hA ↦ (h0 ⟨k, hk, hne, hA⟩).elim) fun hB ↦ (h1 ⟨k, hk, hne, hB⟩).elim) id
  · exact h1d L₀ hfr0 fun k hk hne ↦ (hspec hk).elim
      (fun h ↦ h.elim id fun hB ↦ (h1 ⟨k, hk, hne, hB⟩).elim) fun hC ↦ (h2 ⟨k, hk, hne, hC⟩).elim

/-- Shift rigidity for the nonlocal Wirtinger Killing equation: if a smooth `Γ`-periodic real
function `lam` solves the nonlocal Wirtinger Killing equation for some `c ≠ 0` and `lam + lam₀`
also solves the same equation for some `lam₀ ≠ 0`, then `lam` is a one-dimensional periodic
function. -/
theorem theorem_1_2_pseudodiff (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hper : IsLatticePeriodic Γ lam)
    {a c : ℂ} (hc : c ≠ 0) (hsol : SatisfiesPseudodiffKillingEq Γ a c lam)
    {lam₀ : ℝ} (hlam₀ : lam₀ ≠ 0)
    (hshift : SatisfiesPseudodiffKillingEq Γ a c (fun z ↦ lam z + lam₀)) :
    IsOneDimensionalPeriodic Γ lam := by
  have ha : (((4 * a.re : ℝ) : ℂ) + Complex.I * (4 * a.im : ℝ)) / 4 = a := by
    apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring
  have hc_eq : ((c.re : ℂ) + Complex.I * c.im) = c := by rw [mul_comm Complex.I, Complex.re_add_im]
  exact theorem_1_2 Γ hlam hper
    (fun h0 ↦ hc (Complex.ext (Prod.mk.inj h0).1 (Prod.mk.inj h0).2))
    ((satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem (hlam.of_le (by simp)) hper
      (4 * a.re) (4 * a.im) c.re c.im).mp (by rwa [ha, hc_eq])) hlam₀
    ((satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem
      ((hlam.add contDiff_const).of_le (by simp)) (hper.fun_add (isLatticePeriodic_const Γ lam₀))
      (4 * a.re) (4 * a.im) c.re c.im).mp (by rwa [ha, hc_eq]))

end Papers.arxiv_2011_09603
