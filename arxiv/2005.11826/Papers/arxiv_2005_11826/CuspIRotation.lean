module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_11826.CuspI
public import Papers.arxiv_2005_11826.CuspIGenusTwo

import PaperLib.Analysis.HyperellipticPeriod.BergmanSubharmonic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Slit-Free Cusp I Asymptotics via Unit-Modulus Rotation

This module eliminates the branch-cut hypothesis `∀ k, a k ∈ Complex.slitPlane` from all Type I
cuspidal degeneration results of Robert Xin Dong, *Boundary asymptotics of the relative Bergman
kernel metric for curves* (`arXiv:2005.11826v3`):

1. **Unit-modulus slit-avoiding rotation**: `exists_unit_mul_mem_slitPlane`, `cuspIRotation`,
   and `cuspIRotatedRoots`, selecting a unit complex number `u` (`u = 1` when all outer roots
   already lie in `Complex.slitPlane`) such that every rotated root `u * a k` lies in
   `Complex.slitPlane`.
2. **Exact unit-modulus rotation invariance**: `evalPoly_unit_mul`, `gramMatrix_unit_mul`,
   `bergmanKernelX_unit_mul`, `bergmanKernelZ_unit_mul`, `bergmanKernelZ_cuspIRoots_eq_rotated`,
   and `bergmanKernelZ_cuspNormRoots_eq_rotated`.
3. **Unconditional (slit-free) genuine Bergman kernel theorems**:
  `cuspI_log_bergmanKernelZ_isBigO_half_uncond`, `cuspI_log_bergmanKernelZ_isBigO_uncond`,
   `cuspI_bergmanKernelZ_tendsto_uncond`, `cuspI_genusTwo_bergmanKernelZ_tendsto_uncond`,
   and `cuspI_genusTwo_log_bergmanKernelZ_isBigO_uncond`.
4. **Rotated-slit homology period matrices and slit-free Lemmas 5.2, 5.3, 6.1, 6.2,
   Theorems 1.2 & 5.1 (`paperBergmanKernelZ`), and Cusp I Jacobian asymptotics**:
  `cuspIRotDiag`, `cuspIARot`, `cuspIBRot`, `cuspIZRot`, `cuspIZNormRot`, `cuspIANormRot`,
   `cuspI_log_inv_det_im_periodMatrix_isBigO_uncond`,
   `cuspI_genusTwo_log_inv_det_im_periodMatrix_isBigO_uncond`,
   `cuspI_periodA_asymp_uncond`, `cuspI_periodB_asymp_uncond`,
   `cuspI_genusTwo_periodA_asymp_uncond`, `cuspI_genusTwo_periodB_asymp_uncond`,
   `cuspI_log_paperBergmanKernelZ_asymp_uncond`, `cuspI_paperBergmanKernelZ_tendsto_uncond`,
   `cuspI_genusTwo_paperBergmanKernelZ_tendsto_uncond`, and
   `cuspI_genusTwo_log_paperBergmanKernelZ_asymp_uncond`.

All results are proved under standard Lean axioms.
-/

public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2005_11826

noncomputable section

/-! ### 1. Unit-modulus rotation avoiding `(-∞, 0]` -/

section SlitAvoidingRotation

/-- For any cuspidal outer-root tuple `a`, there exists a unit-modulus complex number `u` such
that every rotated root `u * a k` lies in `Complex.slitPlane = ℂ \ (-∞, 0]`. -/
theorem exists_unit_mul_mem_slitPlane {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k : Fin (2 * g - 2), u * a k ∈ Complex.slitPlane := by
  classical
  let f : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  have hIoo_inf : (Set.Ioo (0 : ℝ) Real.pi).Infinite := Set.Ioo_infinite Real.pi_pos
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) Real.pi) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      have hre := congrArg Complex.re heq
      simpa [f, Complex.exp_ofReal_mul_I_re] using hre
    exact Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self h₁)
      (Set.Ioo_subset_Icc_self h₂) hcos
  have hS_inf : (f '' Set.Ioo (0 : ℝ) Real.pi).Infinite := hIoo_inf.image hinj
  let bad : Finset ℂ := Finset.univ.image fun k : Fin (2 * g - 2) ↦ -((‖a k‖ : ℂ) / a k)
  obtain ⟨u, ⟨θ, _, rfl⟩, hu_not_bad⟩ := hS_inf.exists_notMem_finset bad
  have hu_norm : ‖f θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  refine ⟨f θ, hu_norm, fun k ↦ ?_⟩
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot
  push Not at hnot
  obtain ⟨hre_le, him_eq⟩ := hnot
  have hprod_real : f θ * a k = ((f θ * a k).re : ℂ) := by
    apply Complex.ext <;> simp [him_eq]
  have hnorm_prod : ‖f θ * a k‖ = ‖a k‖ := by rw [norm_mul, hu_norm, one_mul]
  have hre_eq : (f θ * a k).re = -‖a k‖ := by
    have habs : |(f θ * a k).re| = ‖a k‖ := by
      calc |(f θ * a k).re| = ‖((f θ * a k).re : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖f θ * a k‖ := by rw [← hprod_real]
        _ = ‖a k‖ := hnorm_prod
    linarith [abs_of_nonpos hre_le]
  have hprod_eq : f θ * a k = -(‖a k‖ : ℂ) := by rw [hprod_real, hre_eq]; simp
  have hu_eq : f θ = -((‖a k‖ : ℂ) / a k) := by
    have hak : a k ≠ 0 := ha.ne_zero k
    rw [eq_neg_iff_add_eq_zero]
    field_simp [hak]
    linear_combination hprod_eq
  exact hu_not_bad (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hu_eq.symm⟩)

/-- Canonical unit-modulus rotation for `a`: equal to `1` when all `a k ∈ Complex.slitPlane`, and
otherwise choosing a unit complex number `u` with `∀ k, u * a k ∈ Complex.slitPlane`. -/
def cuspIRotation {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : ℂ :=
  @ite _ (∀ k, a k ∈ Complex.slitPlane) (Classical.propDecidable _) 1
    (@dite _ (IsCuspOuterRoots a) (Classical.propDecidable _)
      (fun h ↦ (exists_unit_mul_mem_slitPlane h).choose) (fun _ ↦ 1))

/-- Definitional formula for `cuspIRotation`. -/
theorem cuspIRotation_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    cuspIRotation a =
      @ite _ (∀ k, a k ∈ Complex.slitPlane) (Classical.propDecidable _) 1
        (@dite _ (IsCuspOuterRoots a) (Classical.propDecidable _)
          (fun h ↦ (exists_unit_mul_mem_slitPlane h).choose) (fun _ ↦ 1)) := by
  rfl

/-- `cuspIRotation a` always has modulus `1`. -/
@[simp, grind =]
theorem norm_cuspIRotation {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : ‖cuspIRotation a‖ = 1 := by
  rw [cuspIRotation_def]
  split_ifs with h1 h2
  · exact norm_one
  · exact (exists_unit_mul_mem_slitPlane h2).choose_spec.1
  · exact norm_one

/-- `cuspIRotation a` is always nonzero. -/
theorem cuspIRotation_ne_zero {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : cuspIRotation a ≠ 0 := by
  intro h0
  have h1 := norm_cuspIRotation a
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- When every outer root already lies in `Complex.slitPlane`, `cuspIRotation a = 1`. -/
theorem cuspIRotation_eq_one_of_slit {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (hslit : ∀ k, a k ∈ Complex.slitPlane) : cuspIRotation a = 1 := by
  rw [cuspIRotation_def]
  split_ifs
  rfl

/-- For every cuspidal outer-root tuple `a`, every rotated root `cuspIRotation a * a k` lies in
`Complex.slitPlane`. -/
theorem cuspIRotation_mul_mem_slitPlane {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (k : Fin (2 * g - 2)) :
    cuspIRotation a * a k ∈ Complex.slitPlane := by
  rw [cuspIRotation_def]
  split_ifs with hslit
  · rw [one_mul]; exact hslit k
  · exact (exists_unit_mul_mem_slitPlane ha).choose_spec.2 k

/-- The rotated outer-root tuple `k ↦ cuspIRotation a * a k`. -/
def cuspIRotatedRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Fin (2 * g - 2) → ℂ :=
  fun k ↦ cuspIRotation a * a k

/-- Definitional formula for `cuspIRotatedRoots`. -/
theorem cuspIRotatedRoots_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    cuspIRotatedRoots a = fun k ↦ cuspIRotation a * a k := by rfl

/-- Pointwise evaluation of `cuspIRotatedRoots`. -/
@[simp, grind =]
theorem cuspIRotatedRoots_apply {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (k : Fin (2 * g - 2)) :
    cuspIRotatedRoots a k = cuspIRotation a * a k := by rfl

/-- When all outer roots lie in `Complex.slitPlane`, `cuspIRotatedRoots a = a`. -/
theorem cuspIRotatedRoots_eq_self_of_slit {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (hslit : ∀ k, a k ∈ Complex.slitPlane) : cuspIRotatedRoots a = a := by
  ext k
  rw [cuspIRotatedRoots_apply, cuspIRotation_eq_one_of_slit hslit, one_mul]

/-- Every entry of `cuspIRotatedRoots a` lies in `Complex.slitPlane`. -/
theorem cuspIRotatedRoots_mem_slitPlane {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (k : Fin (2 * g - 2)) :
    cuspIRotatedRoots a k ∈ Complex.slitPlane :=
  cuspIRotation_mul_mem_slitPlane ha k

/-- Rotating by `cuspIRotation a` preserves `IsCuspOuterRoots`. -/
theorem isCuspOuterRoots_cuspIRotatedRoots {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) : IsCuspOuterRoots (cuspIRotatedRoots a) := by
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa [cuspIRotatedRoots_apply, norm_mul, norm_cuspIRotation] using ha.1 k
  · simpa [cuspIRotatedRoots_apply, norm_mul, norm_cuspIRotation] using ha.2 hij

end SlitAvoidingRotation

/-! ### 2. Exact unit-modulus rotation invariance of `gramMatrix` and Bergman kernels -/

section RotationInvariance

private def unitMulIsometryEquiv {u : ℂ} (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun x ↦ u * x
      map_add' := fun x y ↦ mul_add u x y
      map_smul' := fun r x ↦ by
        simp only [Complex.real_smul, RingHom.id_apply]
        ring
      invFun := fun x ↦ u⁻¹ * x
      left_inv := fun x ↦ by
        have hu0 : u ≠ 0 := by intro h; simp [h] at hu
        exact inv_mul_cancel_left₀ hu0 x
      right_inv := fun x ↦ by
        have hu0 : u ≠ 0 := by intro h; simp [h] at hu
        exact mul_inv_cancel_left₀ hu0 x }
  norm_map' := fun x ↦ by rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, hu,
    one_mul]

/-- Scaling both the roots `r` and evaluation point `x` by `u` scales `evalPoly 1 r x` by
`u ^ (2 * g + 1)`. -/
theorem evalPoly_unit_mul {g : ℕ} (u : ℂ) (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    Hyperelliptic.evalPoly 1 (fun k ↦ u * r k) (u * x) =
      u ^ (2 * g + 1) * Hyperelliptic.evalPoly 1 r x := by
  rw [Hyperelliptic.evalPoly_def, Hyperelliptic.evalPoly_def, one_mul, one_mul]
  have hfac : (∏ k : Fin (2 * g + 1), (u * x - u * r k)) =
      ∏ k : Fin (2 * g + 1), (u * (x - r k)) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact unit-modulus rotation transformation of `Hyperelliptic.gramMatrix`:
`gramMatrix 1 (u • r) = D * gramMatrix 1 r * Dᴴ` with `D = diagonal (fun i ↦ u ^ i.val)`. -/
theorem gramMatrix_unit_mul {g : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (r : Fin (2 * g + 1) → ℂ) :
    Hyperelliptic.gramMatrix 1 (fun k ↦ u * r k) =
      Matrix.diagonal (fun i : Fin g ↦ u ^ i.val) * Hyperelliptic.gramMatrix 1 r *
        (Matrix.diagonal (fun i : Fin g ↦ u ^ i.val))ᴴ := by
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := unitMulIsometryEquiv hu
  have hmp : MeasureTheory.MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
    e.measurePreserving
  ext i j
  rw [Hyperelliptic.gramMatrix_apply, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Hyperelliptic.gramMatrix_apply, Pi.star_apply, Complex.star_def]
  have hint_eq : (∫ x : ℂ, Hyperelliptic.gramIntegrand 1 (fun k ↦ u * r k) i j x) =
      ∫ x : ℂ, Hyperelliptic.gramIntegrand 1 (fun k ↦ u * r k) i j (u * x) :=
    (hmp.integral_comp' (Hyperelliptic.gramIntegrand 1 (fun k ↦ u * r k) i j)).symm
  have hpt : ∀ x : ℂ, Hyperelliptic.gramIntegrand 1 (fun k ↦ u * r k) i j (u * x) =
      (u ^ i.val * conj (u ^ j.val)) * Hyperelliptic.gramIntegrand 1 r i j x := fun x ↦ by
    rw [Hyperelliptic.gramIntegrand_apply, Hyperelliptic.gramIntegrand_apply,
      evalPoly_unit_mul, norm_mul, norm_pow, hu, one_pow, one_mul, mul_pow, mul_pow, map_mul]
    ring
  rw [hint_eq, show (fun x : ℂ ↦ Hyperelliptic.gramIntegrand 1 (fun k ↦ u * r k) i j (u * x)) =
      fun x : ℂ ↦ (u ^ i.val * conj (u ^ j.val)) * Hyperelliptic.gramIntegrand 1 r i j x from
      funext hpt, MeasureTheory.integral_const_mul]
  ring

/-- Exact unit-modulus rotation invariance of `Hyperelliptic.bergmanKernelX`. -/
theorem bergmanKernelX_unit_mul {g : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    Hyperelliptic.bergmanKernelX 1 (fun k ↦ u * r k) (u * x) =
      Hyperelliptic.bergmanKernelX 1 r x := by
  let D : Matrix (Fin g) (Fin g) ℂ := Matrix.diagonal (fun i : Fin g ↦ u ^ i.val)
  have hu_conj : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hD_unitary : Dᴴ * D = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def]
    split_ifs with hij
    · rw [map_pow, ← mul_pow, hu_conj, one_pow]
    · rfl
  have hD_unitary' : D * Dᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def]
    split_ifs with hij
    · rw [map_pow, ← mul_pow, mul_comm, hu_conj, one_pow]
    · rfl
  have hD_inv : D⁻¹ = Dᴴ := Matrix.inv_eq_left_inv hD_unitary
  have hDH_inv : (Dᴴ)⁻¹ = D := Matrix.inv_eq_left_inv hD_unitary'
  have hG_inv : (Hyperelliptic.gramMatrix 1 (fun k ↦ u * r k))⁻¹ =
      D * (Hyperelliptic.gramMatrix 1 r)⁻¹ * Dᴴ := by
    rw [gramMatrix_unit_mul hu r, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hD_inv, hDH_inv,
      Matrix.mul_assoc]
  have hmon : Hyperelliptic.monomialVec g (u * x) = D *ᵥ Hyperelliptic.monomialVec g x := by
    ext i
    simp [D, Hyperelliptic.monomialVec_apply, Matrix.mulVec_diagonal, mul_pow]
  have hquad : star (Hyperelliptic.monomialVec g (u * x)) ⬝ᵥ
        (Hyperelliptic.gramMatrix 1 (fun k ↦ u * r k))⁻¹ *ᵥ
          Hyperelliptic.monomialVec g (u * x) =
      star (Hyperelliptic.monomialVec g x) ⬝ᵥ
        (Hyperelliptic.gramMatrix 1 r)⁻¹ *ᵥ Hyperelliptic.monomialVec g x := by
    rw [hmon, hG_inv, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc Dᴴ, ← Matrix.mul_assoc Dᴴ, hD_unitary,
      Matrix.one_mul, Matrix.mul_assoc, hD_unitary, Matrix.mul_one]
  rw [Hyperelliptic.bergmanKernelX_def, Hyperelliptic.bergmanKernelX_def, hquad,
    evalPoly_unit_mul, norm_mul, norm_pow, hu, one_pow, one_mul]

/-- Exact unit-modulus rotation invariance of `Hyperelliptic.bergmanKernelZ`. -/
theorem bergmanKernelZ_unit_mul {g : ℕ} {u w : ℂ} (hu : ‖u‖ = 1) (hw : w ^ 2 = u)
    (r : Fin (2 * g + 1) → ℂ) (z : ℂ) :
    Hyperelliptic.bergmanKernelZ 1 (fun k ↦ u * r k) (w * z) =
      Hyperelliptic.bergmanKernelZ 1 r z := by
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hu]
    nlinarith [norm_nonneg w]
  rw [Hyperelliptic.bergmanKernelZ_def, Hyperelliptic.bergmanKernelZ_def, norm_mul, hw_norm,
    one_mul, mul_pow, hw, bergmanKernelX_unit_mul hu r (z ^ 2)]

private lemma cuspIRoots_neg_swap_rot {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIRoots a (-s) =
      cuspIRoots a s ∘ Equiv.swap (⟨0, by omega⟩ : Fin (2 * g + 1)) ⟨2, by omega⟩ := by
  ext k
  have hk := k.isLt
  rcases eq_or_ne k.val 0 with h0 | h0
  · have hk0 : k = 0 := Fin.ext h0
    rw [hk0, Function.comp_apply,
      show (0 : Fin (2 * g + 1)) = ⟨0, by omega⟩ from Fin.ext rfl,
      Equiv.swap_apply_left, cuspIRoots_two (by omega),
      show (⟨0, by omega⟩ : Fin (2 * g + 1)) = 0 from Fin.ext rfl, cuspIRoots_zero, neg_neg]
  · rcases eq_or_ne k.val 1 with h1 | h1
    · have hk1 : k = ⟨1, by omega⟩ := Fin.ext h1
      rw [hk1, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        cuspIRoots_one (by omega), cuspIRoots_one (by omega)]
    · rcases eq_or_ne k.val 2 with h2 | h2
      · have hk2 : k = ⟨2, by omega⟩ := Fin.ext h2
        rw [hk2, Function.comp_apply, Equiv.swap_apply_right, cuspIRoots_two (by omega),
          show (⟨0, by omega⟩ : Fin (2 * g + 1)) = 0 from Fin.ext rfl, cuspIRoots_zero]
      · let k' : Fin (2 * g - 2) := ⟨k.val - 3, by omega⟩
        have hkk : k = ⟨k'.val + 3, by omega⟩ := Fin.ext (by dsimp [k']; omega)
        rw [hkk, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          cuspIRoots_add_three, cuspIRoots_add_three]

private lemma cuspIRoots_unit_mul {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (u s : ℂ) :
    (fun k : Fin (2 * g + 1) ↦ u * cuspIRoots a s k) =
      cuspIRoots (fun k ↦ u * a k) (u * s) := by
  ext k
  have hk := k.isLt
  rcases eq_or_ne k.val 0 with h0 | h0
  · have hk0 : k = 0 := Fin.ext h0
    rw [hk0, cuspIRoots_zero, cuspIRoots_zero]; ring
  · rcases eq_or_ne k.val 1 with h1 | h1
    · have hk1 : k = ⟨1, by omega⟩ := Fin.ext h1
      rw [hk1, cuspIRoots_one (by omega), cuspIRoots_one (by omega), mul_zero]
    · rcases eq_or_ne k.val 2 with h2 | h2
      · have hk2 : k = ⟨2, by omega⟩ := Fin.ext h2
        rw [hk2, cuspIRoots_two (by omega), cuspIRoots_two (by omega)]
      · let k' : Fin (2 * g - 2) := ⟨k.val - 3, by omega⟩
        have hkk : k = ⟨k'.val + 3, by omega⟩ := Fin.ext (by dsimp [k']; omega)
        rw [hkk, cuspIRoots_add_three, cuspIRoots_add_three]

private lemma cuspNormRoots_unit_mul {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (u : ℂ) :
    (fun k : Fin (2 * (g - 1) + 1) ↦ u * cuspNormRoots a k) =
      cuspNormRoots (fun k ↦ u * a k) := by
  ext k
  have hk := k.isLt
  rcases eq_or_ne k.val 0 with h0 | h0
  · have hk0 : k = 0 := Fin.ext h0
    rw [hk0, cuspNormRoots_zero, cuspNormRoots_zero, mul_zero]
  · let k' : Fin (2 * g - 2) := ⟨k.val - 1, by omega⟩
    have hkk : k = ⟨k'.val + 1, by omega⟩ := Fin.ext (by dsimp [k']; omega)
    rw [hkk, cuspNormRoots_succ, cuspNormRoots_succ]

private lemma cpow_half_sq_rot (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [show ((1 : ℂ) / 2) = (2⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_ofNat_inv_pow z 2

/-- Rotation identity linking the Cusp I genuine Bergman kernel for arbitrary outer roots `a` to
the rotated slit-plane tuple `cuspIRotatedRoots a`. -/
theorem bergmanKernelZ_cuspIRoots_eq_rotated {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) (lam z : ℂ) :
    Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z =
      Hyperelliptic.bergmanKernelZ 1
        (cuspIRoots (cuspIRotatedRoots a) (cuspISqrt ((cuspIRotation a) ^ 2 * lam)))
        ((cuspIRotation a) ^ ((1 : ℂ) / 2) * z) := by
  set u := cuspIRotation a
  set w := u ^ ((1 : ℂ) / 2)
  have hu : ‖u‖ = 1 := norm_cuspIRotation a
  have hw : w ^ 2 = u := cpow_half_sq_rot u
  rw [← bergmanKernelZ_unit_mul hu hw (cuspIRoots a (cuspISqrt lam)) z,
    cuspIRoots_unit_mul hg a u (cuspISqrt lam)]
  have hdiff_sq :
      (u * cuspISqrt lam - cuspISqrt (u ^ 2 * lam)) *
        (u * cuspISqrt lam + cuspISqrt (u ^ 2 * lam)) = 0 := by
    have h1 : (u * cuspISqrt lam) ^ 2 = u ^ 2 * lam := by rw [mul_pow, cuspISqrt_sq]
    have h2 : (cuspISqrt (u ^ 2 * lam)) ^ 2 = u ^ 2 * lam := cuspISqrt_sq _
    linear_combination h1 - h2
  rcases mul_eq_zero.mp hdiff_sq with hsub | hadd
  · rw [sub_eq_zero.mp hsub]; rfl
  · have hneg : u * cuspISqrt lam = -cuspISqrt (u ^ 2 * lam) := by linear_combination hadd
    rw [hneg, Hyperelliptic.bergmanKernelZ_def, Hyperelliptic.bergmanKernelZ_def,
      cuspIRoots_neg_swap_rot hg, Hyperelliptic.bergmanKernelX_comp_equiv]
    rfl

/-- Rotation identity linking the limiting cuspidal normalization genuine Bergman kernel for
arbitrary outer roots `a` to `cuspIRotatedRoots a`. -/
theorem bergmanKernelZ_cuspNormRoots_eq_rotated {g : ℕ}
    (a : Fin (2 * g - 2) → ℂ) (z : ℂ) :
    Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z =
      Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots (cuspIRotatedRoots a))
        ((cuspIRotation a) ^ ((1 : ℂ) / 2) * z) := by
  set u := cuspIRotation a
  set w := u ^ ((1 : ℂ) / 2)
  have hu : ‖u‖ = 1 := norm_cuspIRotation a
  have hw : w ^ 2 = u := cpow_half_sq_rot u
  rw [← bergmanKernelZ_unit_mul hu hw (cuspNormRoots a) z, cuspNormRoots_unit_mul a u]
  rfl

end RotationInvariance

/-! ### 3. Slit-free Cusp I genuine Bergman kernel theorems -/

section SlitFreeBergmanKernel

private lemma tendsto_const_mul_nhdsWithin_zero {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun lam : ℂ ↦ c * lam) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (eventually_nhdsWithin_of_forall fun _ hlam ↦ mul_ne_zero hc hlam)
  simpa using ((continuous_const_mul c).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds

private lemma tendsto_unit_mul_cuspISqrt {u : ℂ} (hu : u ≠ 0) :
    Tendsto (fun lam : ℂ ↦ u * cuspISqrt lam) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
  (tendsto_const_mul_nhdsWithin_zero hu).comp tendsto_cuspISqrt_nhdsWithin

/-- **Slit-free Theorem 1.2 for the genuine Bergman kernel (`O(‖λ‖^(1/2))`)**:
`log k_λ(z) - log k_0(z) = O(‖λ‖^(1/2))` for arbitrary `IsCuspOuterRoots a`
with no slit-plane restriction. -/
theorem cuspI_log_bergmanKernelZ_isBigO_half_uncond {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
      Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z) -
        Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  set u := cuspIRotation a
  set w := u ^ ((1 : ℂ) / 2)
  have hu : ‖u‖ = 1 := norm_cuspIRotation a
  have hu0 : u ≠ 0 := cuspIRotation_ne_zero a
  have hw_sq : w ^ 2 = u := cpow_half_sq_rot u
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hw_sq; exact hu0 hw_sq.symm
  have hz' : w * z ≠ 0 := mul_ne_zero hw0 hz
  have hz'a' : ∀ k : Fin (2 * g - 2), (w * z) ^ 2 ≠ cuspIRotatedRoots a k := fun k heq ↦ by
    rw [mul_pow, hw_sq, cuspIRotatedRoots_apply] at heq
    exact hza k (mul_left_cancel₀ hu0 heq)
  have hrot := (cuspI_log_bergmanKernelZ_isBigO_half hg (isCuspOuterRoots_cuspIRotatedRoots ha)
    (cuspIRotatedRoots_mem_slitPlane ha) hz' hz'a').comp_tendsto
    (tendsto_const_mul_nhdsWithin_zero (pow_ne_zero 2 hu0))
  refine hrot.congr' (Eventually.of_forall fun lam ↦ ?_) (Eventually.of_forall fun lam ↦ ?_)
  · dsimp only [Function.comp_def]
    rw [bergmanKernelZ_cuspIRoots_eq_rotated hg a lam z,
      bergmanKernelZ_cuspNormRoots_eq_rotated a z]
  · dsimp only [Function.comp_def]
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]

/-- **Slit-free Theorem 1.2 for the genuine Bergman kernel (`O(‖λ‖^(1/4))`)**:
`log k_λ(z) - log k_0(z) = O(‖λ‖^(1/4))` for arbitrary `IsCuspOuterRoots a`. -/
theorem cuspI_log_bergmanKernelZ_isBigO_uncond {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    (fun lam : ℂ ↦
      Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z) -
        Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
  refine (cuspI_log_bergmanKernelZ_isBigO_half_uncond hg ha hz hza).trans
    (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with lam hlam_ne hball
  rw [mem_ball_zero_iff] at hball
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hpos hball.le (by norm_num)

/-- **Slit-free Theorem 1.2(i) for the genuine Bergman kernel**:
`bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z → bergmanKernelZ 1 (cuspNormRoots a) z`
as `λ → 0` (`λ ≠ 0`), for arbitrary `IsCuspOuterRoots a`. -/
theorem cuspI_bergmanKernelZ_tendsto_uncond {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦ Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) := by
  set u := cuspIRotation a
  set w := u ^ ((1 : ℂ) / 2)
  have hu0 : u ≠ 0 := cuspIRotation_ne_zero a
  have hw_sq : w ^ 2 = u := cpow_half_sq_rot u
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hw_sq; exact hu0 hw_sq.symm
  have hz' : w * z ≠ 0 := mul_ne_zero hw0 hz
  have hz'a' : ∀ k : Fin (2 * g - 2), (w * z) ^ 2 ≠ cuspIRotatedRoots a k := fun k heq ↦ by
    rw [mul_pow, hw_sq, cuspIRotatedRoots_apply] at heq
    exact hza k (mul_left_cancel₀ hu0 heq)
  have hrot := (cuspI_bergmanKernelZ_tendsto hg (isCuspOuterRoots_cuspIRotatedRoots ha)
    (cuspIRotatedRoots_mem_slitPlane ha) hz' hz'a').comp
    (tendsto_const_mul_nhdsWithin_zero (pow_ne_zero 2 hu0))
  rw [← bergmanKernelZ_cuspNormRoots_eq_rotated a z] at hrot
  exact hrot.congr fun lam ↦ (bergmanKernelZ_cuspIRoots_eq_rotated hg a lam z).symm

/-- **Slit-free Theorem 5.1 for the genuine Bergman kernel**:
convergence for genus two under `0 < ‖a‖ < ‖b‖` with no slit-plane hypothesis. -/
theorem cuspI_genusTwo_bergmanKernelZ_tendsto_uncond {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦
        Hyperelliptic.bergmanKernelZ 1 (cuspIRoots (outerRootsTwo a b) (cuspISqrt lam)) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots (outerRootsTwo a b)) z)) :=
  cuspI_bergmanKernelZ_tendsto_uncond (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab) hz (fun k ↦ by fin_cases k; exacts [hza, hzb])

/-- **Slit-free Theorem 5.1 for `log` of the genuine Bergman kernel**:
`log k_λ(z) - log k_0(z) = O(‖λ‖^(1/4))` for genus two under `0 < ‖a‖ < ‖b‖`. -/
theorem cuspI_genusTwo_log_bergmanKernelZ_isBigO_uncond {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    (fun lam : ℂ ↦
      Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots (outerRootsTwo a b) (cuspISqrt lam)) z) -
        Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots (outerRootsTwo a b)) z))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) :=
  cuspI_log_bergmanKernelZ_isBigO_uncond (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab) hz (fun k ↦ by fin_cases k; exacts [hza, hzb])

end SlitFreeBergmanKernel

/-! ### 4. Rotated-slit homology basis period matrices and slit-free period/kernel/Jacobian laws -/

section RotatedHomologyBasis

/-- Diagonal differential-form pullback scaling matrix associated with the coordinate rotation
`x ↦ u * x` on the hyperelliptic curve of genus `g`. -/
def cuspIRotDiag (g : ℕ) (u : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.diagonal fun i : Fin g ↦ u ^ ((2 * g + 1 : ℂ) / 2) / u ^ (i.val + 1)

/-- Definitional formula for `cuspIRotDiag`. -/
theorem cuspIRotDiag_def (g : ℕ) (u : ℂ) :
    cuspIRotDiag g u =
      Matrix.diagonal fun i : Fin g ↦ u ^ ((2 * g + 1 : ℂ) / 2) / u ^ (i.val + 1) := by rfl

/-- At `u = 1`, `cuspIRotDiag g 1 = 1`. -/
@[simp, grind =]
theorem cuspIRotDiag_one (g : ℕ) : cuspIRotDiag g 1 = 1 := by
  rw [cuspIRotDiag_def]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- For every `u ≠ 0`, `cuspIRotDiag g u` has unit determinant. -/
theorem isUnit_det_cuspIRotDiag (g : ℕ) {u : ℂ} (hu : u ≠ 0) :
    IsUnit (cuspIRotDiag g u).det := by
  rw [cuspIRotDiag_def, Matrix.det_diagonal]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  exact div_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, _⟩; exact hu h)
    (pow_ne_zero _ hu)

/-- Rotated-slit Cusp I $A$-period matrix in the standard monomial basis `x^i dx / y`. -/
def cuspIARot {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  cuspIRotDiag g (cuspIRotation a) * cuspIA (cuspIRotatedRoots a) (cuspIRotation a * s)

/-- Definitional formula for `cuspIARot`. -/
theorem cuspIARot_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIARot a s =
      cuspIRotDiag g (cuspIRotation a) * cuspIA (cuspIRotatedRoots a) (cuspIRotation a * s) := by
  rfl

/-- Rotated-slit Cusp I $B$-period matrix in the standard monomial basis `x^i dx / y`. -/
def cuspIBRot {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  cuspIRotDiag g (cuspIRotation a) * cuspIB (cuspIRotatedRoots a) (cuspIRotation a * s)

/-- Definitional formula for `cuspIBRot`. -/
theorem cuspIBRot_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIBRot a s =
      cuspIRotDiag g (cuspIRotation a) * cuspIB (cuspIRotatedRoots a) (cuspIRotation a * s) := by
  rfl

/-- Normalized Cusp I period matrix `Z_λ` in the rotated-slit homology basis. -/
def cuspIZRot {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  cuspIZ (cuspIRotatedRoots a) (cuspISqrt ((cuspIRotation a) ^ 2 * lam))

/-- Definitional formula for `cuspIZRot`. -/
theorem cuspIZRot_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) :
    cuspIZRot a lam =
      cuspIZ (cuspIRotatedRoots a) (cuspISqrt ((cuspIRotation a) ^ 2 * lam)) := by rfl

/-- Normalized period matrix `Z_0` of the limiting cuspidal normalization in the rotated-slit
homology basis. -/
def cuspIZNormRot {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Matrix (Fin (g - 1)) (Fin (g - 1)) ℂ :=
  Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (cuspIRotatedRoots a))

/-- Definitional formula for `cuspIZNormRot`. -/
theorem cuspIZNormRot_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    cuspIZNormRot a =
      Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots (cuspIRotatedRoots a)) := by rfl

/-- $A$-period matrix `A_0` of the limiting cuspidal normalization in the rotated-slit
homology basis. -/
def cuspIANormRot {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Matrix (Fin (g - 1)) (Fin (g - 1)) ℂ :=
  Hyperelliptic.periodA 1 (cuspNormRoots (cuspIRotatedRoots a))

/-- Definitional formula for `cuspIANormRot`. -/
theorem cuspIANormRot_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    cuspIANormRot a = Hyperelliptic.periodA 1 (cuspNormRoots (cuspIRotatedRoots a)) := by rfl

/-- Reduction of `cuspIARot` to `cuspIA` when all outer roots lie in `Complex.slitPlane`. -/
theorem cuspIARot_eq_of_slit {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (hslit : ∀ k, a k ∈ Complex.slitPlane) (s : ℂ) :
    cuspIARot a s = cuspIA a s := by
  rw [cuspIARot_def, cuspIRotation_eq_one_of_slit hslit, cuspIRotatedRoots_eq_self_of_slit hslit,
    cuspIRotDiag_one, Matrix.one_mul, one_mul]

/-- Reduction of `cuspIBRot` to `cuspIB` when all outer roots lie in `Complex.slitPlane`. -/
theorem cuspIBRot_eq_of_slit {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (hslit : ∀ k, a k ∈ Complex.slitPlane) (s : ℂ) :
    cuspIBRot a s = cuspIB a s := by
  rw [cuspIBRot_def, cuspIRotation_eq_one_of_slit hslit, cuspIRotatedRoots_eq_self_of_slit hslit,
    cuspIRotDiag_one, Matrix.one_mul, one_mul]

/-- Reduction of `cuspIZRot` to `cuspIZ` when all outer roots lie in `Complex.slitPlane`. -/
theorem cuspIZRot_eq_of_slit {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (hslit : ∀ k, a k ∈ Complex.slitPlane) (lam : ℂ) :
    cuspIZRot a lam = cuspIZ a (cuspISqrt lam) := by
  rw [cuspIZRot_def, cuspIRotation_eq_one_of_slit hslit, cuspIRotatedRoots_eq_self_of_slit hslit,
    one_pow, one_mul]

/-- Reduction of `cuspIZNormRot` when all outer roots lie in `Complex.slitPlane`. -/
theorem cuspIZNormRot_eq_of_slit {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    cuspIZNormRot a = Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a) := by
  rw [cuspIZNormRot_def, cuspIRotatedRoots_eq_self_of_slit hslit]

/-- Reduction of `cuspIANormRot` when all outer roots lie in `Complex.slitPlane`. -/
theorem cuspIANormRot_eq_of_slit {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    cuspIANormRot a = Hyperelliptic.periodA 1 (cuspNormRoots a) := by
  rw [cuspIANormRot_def, cuspIRotatedRoots_eq_self_of_slit hslit]

/-- Exact diagonal-factor cancellation: `(cuspIARot a s)⁻¹ * cuspIBRot a s` equals
`cuspIZ (cuspIRotatedRoots a) (cuspIRotation a * s)`. -/
theorem cuspIARot_inv_mul_cuspIBRot {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    (cuspIARot a s)⁻¹ * cuspIBRot a s =
      cuspIZ (cuspIRotatedRoots a) (cuspIRotation a * s) := by
  have hD_unit : IsUnit (cuspIRotDiag g (cuspIRotation a)).det :=
    isUnit_det_cuspIRotDiag g (cuspIRotation_ne_zero a)
  rw [cuspIARot_def, cuspIBRot_def, Matrix.mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cuspIRotDiag g (cuspIRotation a))⁻¹,
    Matrix.nonsing_inv_mul _ hD_unit, Matrix.one_mul, cuspIZ_eq_inv_mul]

/-- The limiting rotated normalized period matrix `cuspIZNormRot a` lies in the Siegel upper
half-space for every `IsCuspOuterRoots a`. -/
theorem isSiegelUpperHalf_cuspIZNormRot {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) : (cuspIZNormRot a).IsSiegelUpperHalf :=
  Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero
    (isOrderedModuli_cuspNormRoots (isCuspOuterRoots_cuspIRotatedRoots ha))

/-- Eventually as `λ → 0` (`λ ≠ 0`), `cuspIZRot a lam` lies in the Siegel upper half-space. -/
theorem isSiegelUpperHalf_cuspIZRot {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), (cuspIZRot a lam).IsSiegelUpperHalf := by
  have hcomp := tendsto_const_mul_nhdsWithin_zero (pow_ne_zero 2 (cuspIRotation_ne_zero a))
  have hev := hcomp.eventually
    (eventually_cuspIShifted_ordered_lam (isCuspOuterRoots_cuspIRotatedRoots ha))
  refine hev.mono fun lam hord ↦ ?_
  rw [cuspIZRot_def, cuspIZ_def]
  exact Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord

/-- **Slit-free Theorem 1.5 (Cusp I branch)**:
`log (det (Im (cuspIZRot a lam)))⁻¹ = -log (det (Im (cuspIZNormRot a))) + O(‖λ‖^(1/2))`
with no slit-plane restriction. -/
theorem cuspI_log_inv_det_im_periodMatrix_isBigO_uncond {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      Real.log (((cuspIZRot a lam).map Complex.im).det)⁻¹ -
        (-Real.log ((cuspIZNormRot a).map Complex.im).det))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  set u := cuspIRotation a
  have hu : ‖u‖ = 1 := norm_cuspIRotation a
  have hu0 : u ≠ 0 := cuspIRotation_ne_zero a
  have hrot := (cuspI_log_inv_det_im_periodMatrix_isBigO hg
    (isCuspOuterRoots_cuspIRotatedRoots ha) (cuspIRotatedRoots_mem_slitPlane ha)).comp_tendsto
    (tendsto_const_mul_nhdsWithin_zero (pow_ne_zero 2 hu0))
  refine hrot.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun lam ↦ ?_)
  dsimp only [Function.comp_def]
  rw [norm_mul, norm_pow, hu, one_pow, one_mul]

/-- **Slit-free Genus-two Cusp I Jacobian branch (Theorem 1.5)**:
`log (det (Im (cuspIZRot (outerRootsTwo a b) lam)))⁻¹` converges to
`-log (Im (cuspIZNormRot (outerRootsTwo a b)) 0 0)` with `O(‖λ‖^(1/2))` error under
`0 < ‖a‖ < ‖b‖`, with no slit-plane hypothesis. -/
theorem cuspI_genusTwo_log_inv_det_im_periodMatrix_isBigO_uncond {a b : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    (fun lam : ℂ ↦
      Real.log (((cuspIZRot (outerRootsTwo a b) lam).map Complex.im).det)⁻¹ -
        (-Real.log (cuspIZNormRot (outerRootsTwo a b) 0 0).im))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have h := cuspI_log_inv_det_im_periodMatrix_isBigO_uncond (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab)
  have hdet : ((cuspIZNormRot (outerRootsTwo a b)).map Complex.im).det =
      (cuspIZNormRot (outerRootsTwo a b) 0 0).im := Matrix.det_fin_one _
  rwa [hdet] at h

private lemma cuspIARot_apply {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) (i j : Fin g) :
    cuspIARot a s i j =
      cuspIRotDiag g (cuspIRotation a) i i *
        cuspIA (cuspIRotatedRoots a) (cuspIRotation a * s) i j := by
  rw [cuspIARot_def, cuspIRotDiag_def, Matrix.diagonal_mul]
  simp

private lemma cuspIBRot_apply {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) (i j : Fin g) :
    cuspIBRot a s i j =
      cuspIRotDiag g (cuspIRotation a) i i *
        cuspIB (cuspIRotatedRoots a) (cuspIRotation a * s) i j := by
  rw [cuspIBRot_def, cuspIRotDiag_def, Matrix.diagonal_mul]
  simp

private lemma cuspIRotDiag_diag_ne_zero (g : ℕ) {u : ℂ} (hu : u ≠ 0) (i : Fin g) :
    cuspIRotDiag g u i i ≠ 0 := by
  rw [cuspIRotDiag_def, Matrix.diagonal_apply_eq]
  exact div_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, _⟩; exact hu h)
    (pow_ne_zero _ hu)

/-- **Slit-free Lemma 6.1**:
complete four-block asymptotic expansion of the rotated-slit Cusp I $A$-period matrix `cuspIARot`
for arbitrary `IsCuspOuterRoots a` (`2 ≤ g`) with no slit-plane restriction. -/
theorem cuspI_periodA_asymp_uncond {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    let a' := cuspIRotatedRoots a
    let u := cuspIRotation a
    let D := cuspIRotDiag g u
    ((fun s : ℂ ↦ cuspIARot a s ⟨0, by omega⟩ ⟨0, by omega⟩ -
        D ⟨0, by omega⟩ ⟨0, by omega⟩ *
          (cuspILeadingConst hg a' * (cuspIConstC5 : ℂ) * ((u * s) ^ ((1 : ℂ) / 2))⁻¹))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2)) ∧
    (∀ i : Fin (g - 1),
      (fun s : ℂ ↦ cuspIARot a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ -
          D ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ * cuspIStarCol hg a' (u * s) i)
        =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 3 / 2)) ∧
    (∀ m : Fin (g - 1),
      (fun lam : ℂ ↦ cuspIARot a (cuspISqrt lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ -
          D ⟨0, by omega⟩ ⟨0, by omega⟩ * cuspIA0Col a' m)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) ∧
    (∀ i m : Fin (g - 1),
      (fun lam : ℂ ↦
          cuspIARot a (cuspISqrt lam) ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
            D ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ * cuspIANormRot a i m)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) := by
  intro a' u D
  have ha' := isCuspOuterRoots_cuspIRotatedRoots ha
  have hslit' := cuspIRotatedRoots_mem_slitPlane ha
  have hu : ‖u‖ = 1 := norm_cuspIRotation a
  have hu0 : u ≠ 0 := cuspIRotation_ne_zero a
  refine ⟨?_, fun i ↦ ?_, fun m ↦ ?_, fun i m ↦ ?_⟩
  · have h0 := ((cuspI_periodA_zero_zero_isBigO hg ha' hslit').comp_tendsto
      (tendsto_const_mul_nhdsWithin_zero hu0)).const_mul_left (D ⟨0, by omega⟩ ⟨0, by omega⟩)
    refine h0.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_)
    · dsimp only [Function.comp_def]; rw [cuspIARot_apply]; ring
    · dsimp only [Function.comp_def]; rw [norm_mul, hu, one_mul]
  · have h1 := ((cuspI_periodA_succ_zero_sub_isBigO hg ha' hslit' i).comp_tendsto
      (tendsto_const_mul_nhdsWithin_zero hu0)).const_mul_left
      (D ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)
    refine h1.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_)
    · dsimp only [Function.comp_def]; rw [cuspIARot_apply]; ring
    · dsimp only [Function.comp_def]; rw [norm_mul, hu, one_mul]
  · have h2 := ((cuspI_periodA_zero_succ_isBigO_s hg ha' hslit' m).comp_tendsto
      (tendsto_unit_mul_cuspISqrt hu0)).const_mul_left (D ⟨0, by omega⟩ ⟨0, by omega⟩)
    refine h2.congr' (Eventually.of_forall fun lam ↦ ?_) (Eventually.of_forall fun lam ↦ ?_)
    · dsimp only [Function.comp_def]; rw [cuspIARot_apply]; ring
    · dsimp only [Function.comp_def]
      rw [norm_mul, hu, one_mul, ← norm_pow, cuspISqrt_sq]
  · have h3 := ((cuspI_periodA_succ_succ_isBigO_s hg ha' hslit' i m).comp_tendsto
      (tendsto_unit_mul_cuspISqrt hu0)).const_mul_left
      (D ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)
    refine h3.congr' (Eventually.of_forall fun lam ↦ ?_) (Eventually.of_forall fun lam ↦ ?_)
    · dsimp only [Function.comp_def]; rw [cuspIARot_apply, cuspIANormRot_def]; ring
    · dsimp only [Function.comp_def]
      rw [norm_mul, hu, one_mul, ← norm_pow, cuspISqrt_sq]

/-- **Slit-free Lemma 6.2**:
complete four-block asymptotic expansion of the rotated-slit Cusp I $B$-period matrix `cuspIBRot`
(including `B_{0,0} / A_{0,0} = i + O(‖λ‖^(1/2))`) for arbitrary `IsCuspOuterRoots a` (`2 ≤ g`)
with no slit-plane restriction. -/
theorem cuspI_periodB_asymp_uncond {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    let a' := cuspIRotatedRoots a
    let u := cuspIRotation a
    let D := cuspIRotDiag g u
    ((fun lam : ℂ ↦
        cuspIBRot a (cuspISqrt lam) ⟨0, by omega⟩ ⟨0, by omega⟩ /
          cuspIARot a (cuspISqrt lam) ⟨0, by omega⟩ ⟨0, by omega⟩ - Complex.I)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ ((1 : ℝ) / 2)) ∧
    (∀ i : Fin (g - 1),
      (fun s : ℂ ↦ cuspIBRot a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ -
          D ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ * cuspIDiamondCol hg a' (u * s) i)
        =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 3 / 2)) ∧
    (∀ m : Fin (g - 1),
      (fun lam : ℂ ↦ cuspIBRot a (cuspISqrt lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ -
          D ⟨0, by omega⟩ ⟨0, by omega⟩ * cuspIB0Col a' m)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) ∧
    (∀ i m : Fin (g - 1),
      (fun lam : ℂ ↦
          cuspIBRot a (cuspISqrt lam) ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
            D ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ *
              Hyperelliptic.periodB 1 (cuspNormRoots a') i m)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) := by
  intro a' u D
  have ha' := isCuspOuterRoots_cuspIRotatedRoots ha
  have hslit' := cuspIRotatedRoots_mem_slitPlane ha
  have hu : ‖u‖ = 1 := norm_cuspIRotation a
  have hu0 : u ≠ 0 := cuspIRotation_ne_zero a
  have hD0_ne : D ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := cuspIRotDiag_diag_ne_zero g hu0 ⟨0, by omega⟩
  refine ⟨?_, fun i ↦ ?_, fun m ↦ ?_, fun i m ↦ ?_⟩
  · have h0 := (cuspI_periodB_div_periodA_zero_zero_isBigO_s hg ha' hslit').comp_tendsto
      (tendsto_unit_mul_cuspISqrt hu0)
    refine h0.congr' (Eventually.of_forall fun lam ↦ ?_) (Eventually.of_forall fun lam ↦ ?_)
    · dsimp only [Function.comp_def]
      rw [cuspIBRot_apply, cuspIARot_apply, mul_div_mul_left _ _ hD0_ne]
    · dsimp only [Function.comp_def]
      rw [norm_mul, hu, one_mul, norm_cuspISqrt_eq_rpow]
  · have h1 := ((cuspI_periodB_succ_zero_sub_isBigO hg ha' hslit' i).comp_tendsto
      (tendsto_const_mul_nhdsWithin_zero hu0)).const_mul_left
      (D ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)
    refine h1.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_)
    · dsimp only [Function.comp_def]; rw [cuspIBRot_apply]; ring
    · dsimp only [Function.comp_def]; rw [norm_mul, hu, one_mul]
  · have h2 := ((cuspI_periodB_zero_succ_isBigO_s hg ha' hslit' m).comp_tendsto
      (tendsto_unit_mul_cuspISqrt hu0)).const_mul_left (D ⟨0, by omega⟩ ⟨0, by omega⟩)
    refine h2.congr' (Eventually.of_forall fun lam ↦ ?_) (Eventually.of_forall fun lam ↦ ?_)
    · dsimp only [Function.comp_def]; rw [cuspIBRot_apply]; ring
    · dsimp only [Function.comp_def]
      rw [norm_mul, hu, one_mul, ← norm_pow, cuspISqrt_sq]
  · have h3 := ((cuspI_periodB_succ_succ_isBigO_s hg ha' hslit' i m).comp_tendsto
      (tendsto_unit_mul_cuspISqrt hu0)).const_mul_left
      (D ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)
    refine h3.congr' (Eventually.of_forall fun lam ↦ ?_) (Eventually.of_forall fun lam ↦ ?_)
    · dsimp only [Function.comp_def]; rw [cuspIBRot_apply]; ring
    · dsimp only [Function.comp_def]
      rw [norm_mul, hu, one_mul, ← norm_pow, cuspISqrt_sq]

/-- **Slit-free Lemma 5.2**:
genus-two entrywise asymptotic expansion of `cuspIARot (outerRootsTwo a b)` under `0 < ‖a‖ < ‖b‖`
with no slit-plane restriction. -/
theorem cuspI_genusTwo_periodA_asymp_uncond {a b : ℂ} (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    let r_a := outerRootsTwo a b
    let a' := cuspIRotatedRoots r_a
    let u := cuspIRotation r_a
    let D := cuspIRotDiag 2 u
    ((fun s : ℂ ↦ cuspIARot r_a s 0 0 -
        D 0 0 * (cuspILeadingConst (g := 2) le_rfl a' * (cuspIConstC5 : ℂ) *
          ((u * s) ^ ((1 : ℂ) / 2))⁻¹))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2)) ∧
    ((fun s : ℂ ↦ cuspIARot r_a s 1 0 -
        D 1 1 * cuspIStarCol (g := 2) le_rfl a' (u * s) 0)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((3 : ℝ) / 2)) ∧
    ((fun lam : ℂ ↦ cuspIARot r_a (cuspISqrt lam) 0 1 - D 0 0 * cuspIA0Col a' 0)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) ∧
    ((fun lam : ℂ ↦ cuspIARot r_a (cuspISqrt lam) 1 1 - D 1 1 * cuspIANormRot r_a 0 0)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) := by
  intro r_a a' u D
  obtain ⟨h00, h10, h01, h11⟩ :=
    cuspI_periodA_asymp_uncond (g := 2) le_rfl (isCuspOuterRoots_outerRootsTwo ha hab)
  exact ⟨h00, by simpa using h10 0, h01 0, h11 0 0⟩

/-- **Slit-free Lemma 5.3**:
genus-two entrywise asymptotic expansion of `cuspIBRot (outerRootsTwo a b)` under `0 < ‖a‖ < ‖b‖`
with no slit-plane restriction. -/
theorem cuspI_genusTwo_periodB_asymp_uncond {a b : ℂ} (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    let r_a := outerRootsTwo a b
    let a' := cuspIRotatedRoots r_a
    let u := cuspIRotation r_a
    let D := cuspIRotDiag 2 u
    ((fun lam : ℂ ↦ cuspIBRot r_a (cuspISqrt lam) 0 0 / cuspIARot r_a (cuspISqrt lam) 0 0 -
        Complex.I)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ ((1 : ℝ) / 2)) ∧
    ((fun s : ℂ ↦ cuspIBRot r_a s 1 0 -
        D 1 1 * cuspIDiamondCol (g := 2) le_rfl a' (u * s) 0)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((3 : ℝ) / 2)) ∧
    ((fun lam : ℂ ↦ cuspIBRot r_a (cuspISqrt lam) 0 1 - D 0 0 * cuspIB0Col a' 0)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) ∧
    ((fun lam : ℂ ↦ cuspIBRot r_a (cuspISqrt lam) 1 1 -
        D 1 1 * Hyperelliptic.periodB 1 (cuspNormRoots a') 0 0)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) := by
  intro r_a a' u D
  obtain ⟨h00, h10, h01, h11⟩ :=
    cuspI_periodB_asymp_uncond (g := 2) le_rfl (isCuspOuterRoots_outerRootsTwo ha hab)
  exact ⟨h00, by simpa using h10 0, h01 0, h11 0 0⟩

private lemma isBigO_fun_sum_rot {α κ E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset κ) {f : κ → α → E} {g : α → ℝ} (h : ∀ k ∈ s, f k =O[l] g) :
    (fun x ↦ ∑ k ∈ s, f k x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma isBigO_im_of_complex_rot {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).im) =O[l] g := by
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans h
  rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_im_le_norm (f x)

private lemma isBigO_re_of_complex_rot {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).re) =O[l] g := by
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans h
  rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_re_le_norm (f x)

private lemma isBigO_rpow_sq_to_half_rot :
    (fun lam : ℂ ↦ (‖lam‖ ^ (1 / 4 : ℝ)) ^ 2) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)
      := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le,
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, one_mul]

private lemma isBigO_rpow_le_rpow_rot {p q : ℝ} (hpq : q ≤ p) :
    (fun lam : ℂ ↦ ‖lam‖ ^ p) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ q := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with lam hlam_ne hball
  rw [mem_ball_zero_iff] at hball
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hpos hball.le hpq

private lemma tendsto_rpow_nhdsWithin_zero_rot {p : ℝ} (hp : 0 < p) :
    Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ p) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hnorm : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).tendsto 0).comp hnorm

/-- **Slit-free Theorem 1.2(ii) for `paperBergmanKernelZ`**:
quantitative `O(‖λ‖^(1/2))` asymptotic expansion of `log paperBergmanKernelZ` using the
rotated-slit homology period matrix `cuspIZRot`, valid for arbitrary `IsCuspOuterRoots a`. -/
theorem cuspI_log_paperBergmanKernelZ_asymp_uncond {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    let a' := cuspIRotatedRoots a
    let u := cuspIRotation a
    (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (cuspIZRot a lam)
          (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z) -
        Real.log (paperBergmanKernelZ (cuspIZNormRot a)
          (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z +
          4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖) -
        (-2 * (∑ i : Fin (g - 1),
          ((((cuspIZNormRot a).map Complex.im)⁻¹ *ᵥ
            fun r : Fin (g - 1) ↦
              (((cuspIANormRot a)⁻¹ *ᵥ
                (cuspIDiamondCol hg a' (cuspISqrt (u ^ 2 * lam)) -
                  Complex.I • cuspIStarCol hg a' (cuspISqrt (u ^ 2 * lam)))) r).im) i : ℂ) *
            (z ^ 2) ^ (i.val + 1)).re) /
          (1 + Matrix.siegelQuadForm (cuspIZNormRot a)
            (fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1))))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  intro a' u
  have ha' := isCuspOuterRoots_cuspIRotatedRoots ha
  have hslit' := cuspIRotatedRoots_mem_slitPlane ha
  have hu : ‖u‖ = 1 := norm_cuspIRotation a
  have hu0 : u ≠ 0 := cuspIRotation_ne_zero a
  have hcomp := tendsto_const_mul_nhdsWithin_zero (pow_ne_zero 2 hu0)
  have hnorm_u2 : ∀ lam : ℂ, ‖u ^ 2 * lam‖ = ‖lam‖ := fun lam ↦ by
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]
  have hz4_ne : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
  have hz6_ne : z ^ 6 ≠ 0 := pow_ne_zero 6 hz
  have hP_ne : outerPoly a (z ^ 2) ≠ 0 := (outerPoly_ne_zero_iff a (z ^ 2)).mpr hza
  obtain ⟨hV₀, hV_symm', hε', hreidx', hLO', huO', hVO'⟩ :=
    cuspI_im_periodMatrix_bordered_setup hg ha' hslit'
  let Lr : ℂ → ℝ := fun lam ↦ cuspIImL hg a' (u ^ 2 * lam)
  let Ur : ℂ → Fin (g - 1) → ℝ := fun lam ↦ cuspIImU hg a' (u ^ 2 * lam)
  let Vr : ℂ → Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ := fun lam ↦ cuspIImV hg a' (u ^ 2 * lam)
  let ε : ℂ → ℝ := fun lam ↦ ‖lam‖ ^ (1 / 4 : ℝ)
  have hV_symm : ∀ᶠ lam in 𝓝[≠] (0 : ℂ), (Vr lam).IsSymm := hcomp.eventually hV_symm'
  have hε : Tendsto ε (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_rpow_nhdsWithin_zero_rot (by norm_num)
  have hreidx : ∀ᶠ lam in 𝓝[≠] (0 : ℂ),
      ((cuspIZRot a lam).map Complex.im).reindex
        (finSplitEquiv (by omega : 1 ≤ g)) (finSplitEquiv (by omega : 1 ≤ g)) =
        Matrix.borderedSymm (Lr lam) (Ur lam) (Vr lam) := hcomp.eventually hreidx'
  have hLO : (fun lam ↦ Lr lam - 1) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ (ε lam) ^ 2 :=
    (hLO'.comp_tendsto hcomp).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun lam ↦ by dsimp only [Function.comp_def, ε]; rw [hnorm_u2])
  have huO : ∀ i : Fin (g - 1), (fun lam ↦ Ur lam i) =O[𝓝[≠] (0 : ℂ)] ε := fun i ↦
    ((huO' i).comp_tendsto hcomp).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun lam ↦ by dsimp only [Function.comp_def, ε]; rw [hnorm_u2])
  have hVO : ∀ i j : Fin (g - 1),
      (fun lam ↦ Vr lam i j - cuspIImV₀ a' i j) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ (ε lam) ^ 2 :=
    fun i j ↦ ((hVO' i j).comp_tendsto hcomp).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun lam ↦ by dsimp only [Function.comp_def, ε]; rw [hnorm_u2])
  let w : Fin (g - 1) → ℂ := fun i ↦ (z ^ 2) ^ (i.val + 1)
  have hquad := isBigO_log_inv_borderedSymm_quadForm_nondeg hV₀ hV_symm hε hLO huO hVO
    one_ne_zero w
  set Q₀ : ℝ := 1 + Matrix.siegelQuadForm (cuspIZNormRot a) w
  have hQ₀_eq : ‖(1 : ℂ)‖ ^ 2 +
      ((star w) ⬝ᵥ ((cuspIImV₀ a')⁻¹.map Complex.ofReal *ᵥ w)).re = Q₀ := by
    simp only [norm_one, one_pow, Matrix.siegelQuadForm_def, cuspIImV₀_def, cuspIZNormRot_def, Q₀]
    rfl
  have hQ₀_pos : 0 < Q₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Matrix.siegelQuadForm_nonneg (isSiegelUpperHalf_cuspIZNormRot ha) w)
  let u_lead : ℂ → Fin (g - 1) → ℝ := fun lam r ↦
    (((cuspIANormRot a)⁻¹ *ᵥ
      (cuspIDiamondCol hg a' (cuspISqrt (u ^ 2 * lam)) -
        Complex.I • cuspIStarCol hg a' (cuspISqrt (u ^ 2 * lam)))) r).im
  have hu_diff_O : ∀ r : Fin (g - 1),
      (fun lam ↦ Ur lam r - u_lead lam r) =O[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    intro r
    refine ((isBigO_im_of_complex_rot
      (cuspI_periodMatrix_succ_zero_sub_isBigO hg ha' hslit' r)).comp_tendsto hcomp).congr'
      ?_ (Eventually.of_forall fun lam ↦ by dsimp only [Function.comp_def]; rw [hnorm_u2])
    filter_upwards [hcomp.eventually (eventually_cuspIShifted_ordered_lam ha')] with lam hord
    have hsym := Hyperelliptic.isSymm_normalizedPeriodMatrix one_ne_zero hord
    have hij : Hyperelliptic.normalizedPeriodMatrix 1
        (cuspIShiftedRoots a' (cuspISqrt (u ^ 2 * lam))) ⟨0, by omega⟩ ⟨r.val + 1, by omega⟩ =
        Hyperelliptic.normalizedPeriodMatrix 1
          (cuspIShiftedRoots a' (cuspISqrt (u ^ 2 * lam))) ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩ :=
      congrFun (congrFun hsym.eq ⟨r.val + 1, by omega⟩) ⟨0, by omega⟩
    dsimp only [Function.comp_def, Ur, u_lead]
    rw [cuspIImU_def, Complex.sub_im, cuspIZ_def, cuspIANormRot_def, hij]
  have hlin_replace : (fun lam : ℂ ↦
      2 * ((1 : ℂ) * ∑ i : Fin (g - 1), (((cuspIImV₀ a')⁻¹ *ᵥ Ur lam) i : ℂ) * w i).re / Q₀ -
        2 * (∑ i : Fin (g - 1), (((cuspIImV₀ a')⁻¹ *ᵥ u_lead lam) i : ℂ) * w i).re / Q₀)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    have hsum_O : (fun lam : ℂ ↦
        (∑ i : Fin (g - 1), (((cuspIImV₀ a')⁻¹ *ᵥ Ur lam) i : ℂ) * w i).re -
          (∑ i : Fin (g - 1), (((cuspIImV₀ a')⁻¹ *ᵥ u_lead lam) i : ℂ) * w i).re)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
      have heq : ∀ lam,
          (∑ i : Fin (g - 1), (((cuspIImV₀ a')⁻¹ *ᵥ Ur lam) i : ℂ) * w i).re -
            (∑ i : Fin (g - 1), (((cuspIImV₀ a')⁻¹ *ᵥ u_lead lam) i : ℂ) * w i).re =
          ∑ i : Fin (g - 1), ∑ j : Fin (g - 1),
            (cuspIImV₀ a')⁻¹ i j * (w i).re * (Ur lam j - u_lead lam j) := fun lam ↦ by
        simp only [Complex.re_sum, ← Finset.sum_sub_distrib, Matrix.mulVec, dotProduct,
          Complex.ofReal_sum, Finset.sum_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [heq]
      exact isBigO_fun_sum_rot Finset.univ fun i _ ↦ isBigO_fun_sum_rot Finset.univ fun j _ ↦
        (hu_diff_O j).const_mul_left _
    refine (hsum_O.const_mul_left (2 / Q₀)).congr'
      (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
    simp only [one_mul]; ring
  have hlim_val : paperBergmanKernelZ (cuspIZNormRot a)
      (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z +
      4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖ =
      4 * ‖z‖ ^ 2 * Q₀ / ‖z ^ 6 * outerPoly a (z ^ 2)‖ := by
    rw [paperBergmanKernelZ_eq_shifted _ _ hz, evalPoly_cuspNormRoots]
    have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have hz4n : ‖z ^ 4 * outerPoly a (z ^ 2)‖ ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero hz4_ne hP_ne)
    have hmul_z4 : ‖z‖ ^ 2 * ‖z ^ 2 * outerPoly a (z ^ 2)‖ = ‖z ^ 4 * outerPoly a (z ^ 2)‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]; ring
    have hmul_z6 : ‖z ^ 6 * outerPoly a (z ^ 2)‖ = ‖z‖ ^ 2 * ‖z ^ 4 * outerPoly a (z ^ 2)‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]; ring
    rw [hmul_z4, hmul_z6]; dsimp only [Q₀, w]
    field_simp [hzn, hz4n]; ring
  have hquad' : (fun lam : ℂ ↦
      Real.log (Matrix.siegelQuadForm (cuspIZRot a lam) (Hyperelliptic.monomialVec g (z ^ 2))) -
        Real.log Q₀ +
        2 * (∑ i : Fin (g - 1), (((cuspIImV₀ a')⁻¹ *ᵥ u_lead lam) i : ℂ) * w i).re / Q₀)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
    have hq_rpow : (fun lam : ℂ ↦
        Real.log ((star (Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) w)) ⬝ᵥ
            ((Matrix.borderedSymm (Lr lam) (Ur lam) (Vr lam))⁻¹.map Complex.ofReal *ᵥ
              Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) w)).re -
          Real.log Q₀ +
          2 * (conj (1 : ℂ) * ∑ i : Fin (g - 1),
            (((cuspIImV₀ a')⁻¹ *ᵥ Ur lam) i : ℂ) * w i).re / Q₀)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) :=
      (hquad.trans isBigO_rpow_sq_to_half_rot).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [hQ₀_eq]) EventuallyEq.rfl
    refine (hq_rpow.sub hlin_replace).congr' ?_ EventuallyEq.rfl
    filter_upwards [hreidx] with lam hlam
    rw [siegelQuadForm_reindex_finSplitEquiv (by omega : 1 ≤ g), hlam,
      monomialVec_comp_finSplitEquiv_symm (by omega : 1 ≤ g), map_one]
    dsimp only [w]; ring
  refine (hquad'.sub (cuspI_evalPoly_ratio_half_isBigO hg hz hza)).congr' ?_ EventuallyEq.rfl
  filter_upwards [isSiegelUpperHalf_cuspIZRot ha,
    cuspI_evalPoly_eventually_ne_zero hg hz hza] with lam hZlam hlam_poly_ne
  have h4z_pos : 0 < 4 * ‖z‖ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hQlam_pos : 0 < Matrix.siegelQuadForm (cuspIZRot a lam)
      (Hyperelliptic.monomialVec g (z ^ 2)) :=
    Matrix.siegelQuadForm_pos hZlam (Hyperelliptic.monomialVec_ne_zero (by omega : 1 ≤ g) (z ^ 2))
  have hbase_pos : 0 < ‖z ^ 6 * outerPoly a (z ^ 2)‖ :=
    norm_pos_iff.mpr (mul_ne_zero hz6_ne hP_ne)
  rw [hlim_val, paperBergmanKernelZ_def,
    Real.log_div (mul_pos h4z_pos hQlam_pos).ne' (norm_pos_iff.mpr hlam_poly_ne).ne',
    Real.log_mul h4z_pos.ne' hQlam_pos.ne',
    Real.log_div (mul_pos h4z_pos hQ₀_pos).ne' hbase_pos.ne',
    Real.log_mul h4z_pos.ne' hQ₀_pos.ne', cuspIImV₀_def, cuspIZNormRot_def]
  dsimp only [u_lead, w]
  ring

/-- **Slit-free Theorem 1.2(i) for `paperBergmanKernelZ`**:
convergence `paperBergmanKernelZ (cuspIZRot a lam) ... z →
  paperBergmanKernelZ (cuspIZNormRot a) ... z + 4 / ‖z^4 P(z²)‖`
for arbitrary `IsCuspOuterRoots a` with no slit-plane restriction. -/
theorem cuspI_paperBergmanKernelZ_tendsto_uncond {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k) :
    Tendsto (fun lam : ℂ ↦
        paperBergmanKernelZ (cuspIZRot a lam)
          (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (paperBergmanKernelZ (cuspIZNormRot a)
        (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z +
        4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖)) := by
  set a' := cuspIRotatedRoots a
  set u := cuspIRotation a
  have hu : ‖u‖ = 1 := norm_cuspIRotation a
  have hu0 : u ≠ 0 := cuspIRotation_ne_zero a
  have hcomp := tendsto_const_mul_nhdsWithin_zero (pow_ne_zero 2 hu0)
  have hnorm_u2 : ∀ lam : ℂ, ‖u ^ 2 * lam‖ = ‖lam‖ := fun lam ↦ by
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hz4_ne : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
  have hP_ne : outerPoly a (z ^ 2) ≠ 0 := (outerPoly_ne_zero_iff a (z ^ 2)).mpr hza
  have h0_ne : Hyperelliptic.evalPoly 1 (cuspNormRoots a) (z ^ 2) ≠ 0 := by
    rw [evalPoly_cuspNormRoots]; exact mul_ne_zero hz2_ne hP_ne
  set K_lim : ℝ := paperBergmanKernelZ (cuspIZNormRot a)
    (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z + 4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖
  have hKlim_pos : 0 < K_lim := add_pos
    (paperBergmanKernelZ_pos (by omega : 1 ≤ g - 1) (isSiegelUpperHalf_cuspIZNormRot ha) hz h0_ne)
    (div_pos (by norm_num) (norm_pos_iff.mpr (mul_ne_zero hz4_ne hP_ne)))
  have hlin_O : (fun lam : ℂ ↦
      (-2 * (∑ i : Fin (g - 1),
        ((((cuspIZNormRot a).map Complex.im)⁻¹ *ᵥ
          fun r : Fin (g - 1) ↦
            (((cuspIANormRot a)⁻¹ *ᵥ
              (cuspIDiamondCol hg a' (cuspISqrt (u ^ 2 * lam)) -
                Complex.I • cuspIStarCol hg a' (cuspISqrt (u ^ 2 * lam)))) r).im) i : ℂ) *
          (z ^ 2) ^ (i.val + 1)).re) /
        (1 + Matrix.siegelQuadForm (cuspIZNormRot a)
          (fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1))))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
    let V₀ := (cuspIZNormRot a).map Complex.im
    let A₀ := cuspIANormRot a
    have hcol_O : ∀ r : Fin (g - 1),
        (fun lam : ℂ ↦ ((A₀⁻¹ *ᵥ (cuspIDiamondCol hg a' (cuspISqrt (u ^ 2 * lam)) -
          Complex.I • cuspIStarCol hg a' (cuspISqrt (u ^ 2 * lam)))) r).im)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := fun r ↦ by
      have hs_O : (fun s : ℂ ↦ (A₀⁻¹ *ᵥ (cuspIDiamondCol hg a' s -
          Complex.I • cuspIStarCol hg a' s)) r) =O[𝓝[≠] (0 : ℂ)]
            fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ) := by
        change (fun s : ℂ ↦ ∑ k : Fin (g - 1),
          A₀⁻¹ r k * (cuspIDiamondCol hg a' s k - Complex.I * cuspIStarCol hg a' s k))
          =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ (1 / 2 : ℝ)
        exact isBigO_fun_sum_rot Finset.univ fun k _ ↦
          ((cuspIDiamondCol_isBigO_s hg k).sub
            ((cuspIStarCol_isBigO_s hg k).const_mul_left Complex.I)).const_mul_left _
      have hlam_O := (isBigO_comp_cuspISqrt_rpow hs_O).comp_tendsto hcomp
      rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hlam_O
      exact isBigO_im_of_complex_rot (hlam_O.congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun lam ↦ by dsimp only [Function.comp_def]; rw [hnorm_u2]))
    have hnum_O : (fun lam : ℂ ↦
        (∑ i : Fin (g - 1),
          (((V₀⁻¹ *ᵥ fun r ↦ ((A₀⁻¹ *ᵥ (cuspIDiamondCol hg a' (cuspISqrt (u ^ 2 * lam)) -
            Complex.I • cuspIStarCol hg a' (cuspISqrt (u ^ 2 * lam)))) r).im) i : ℂ) *
            (z ^ 2) ^ (i.val + 1))).re)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
      refine isBigO_re_of_complex_rot (isBigO_fun_sum_rot Finset.univ fun i _ ↦ ?_)
      have hVi : (fun lam : ℂ ↦
          ((V₀⁻¹ *ᵥ fun r ↦ ((A₀⁻¹ *ᵥ (cuspIDiamondCol hg a' (cuspISqrt (u ^ 2 * lam)) -
            Complex.I • cuspIStarCol hg a' (cuspISqrt (u ^ 2 * lam)))) r).im) i : ℂ))
          =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
        have hreal : (fun lam : ℂ ↦
            (V₀⁻¹ *ᵥ fun r ↦ ((A₀⁻¹ *ᵥ (cuspIDiamondCol hg a' (cuspISqrt (u ^ 2 * lam)) -
              Complex.I • cuspIStarCol hg a' (cuspISqrt (u ^ 2 * lam)))) r).im) i)
            =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
          change (fun lam : ℂ ↦ ∑ r : Fin (g - 1), V₀⁻¹ i r * _) =O[𝓝[≠] (0 : ℂ)] _
          exact isBigO_fun_sum_rot Finset.univ fun r _ ↦ (hcol_O r).const_mul_left _
        exact (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ by
          rw [one_mul, Complex.norm_real])).trans hreal
      exact (hVi.const_mul_left ((z ^ 2) ^ (i.val + 1))).congr'
        (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl
    simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
      (hnum_O.const_mul_left (-2)).const_mul_left
        (1 + Matrix.siegelQuadForm (cuspIZNormRot a)
          (fun i : Fin (g - 1) ↦ (z ^ 2) ^ (i.val + 1)))⁻¹
  have hlog_sub_O : (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (cuspIZRot a lam)
        (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z) - Real.log K_lim)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 4 : ℝ) := by
    have h1 := (cuspI_log_paperBergmanKernelZ_asymp_uncond hg ha hz hza).trans
      (isBigO_rpow_le_rpow_rot (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    exact (h1.add hlin_O).congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  have hlog_lim : Tendsto (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (cuspIZRot a lam)
        (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log K_lim)) := by
    simpa using (hlog_sub_O.trans_tendsto
      (tendsto_rpow_nhdsWithin_zero_rot (by norm_num))).add_const (Real.log K_lim)
  have hexp_lim := (Real.continuous_exp.tendsto _).comp hlog_lim
  rw [Real.exp_log hKlim_pos] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [isSiegelUpperHalf_cuspIZRot ha,
    cuspI_evalPoly_eventually_ne_zero hg hz hza] with lam hZlam hlam_poly_ne
  exact Real.exp_log (paperBergmanKernelZ_pos (by omega : 1 ≤ g) hZlam hz hlam_poly_ne)

/-- **Slit-free Theorem 5.1(i)**:
genus-two convergence of `paperBergmanKernelZ` using `cuspIZRot` under `0 < ‖a‖ < ‖b‖` with no
slit-plane hypothesis. -/
theorem cuspI_genusTwo_paperBergmanKernelZ_tendsto_uncond {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    Tendsto (fun lam : ℂ ↦
        paperBergmanKernelZ (cuspIZRot (outerRootsTwo a b) lam)
          (Hyperelliptic.evalPoly 1 (cuspIRoots (outerRootsTwo a b) (cuspISqrt lam))) z)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (paperBergmanKernelZ (cuspIZNormRot (outerRootsTwo a b))
        (Hyperelliptic.evalPoly 1 (cuspNormRoots (outerRootsTwo a b))) z +
        4 / ‖z ^ 4 * ((z ^ 2 - a) * (z ^ 2 - b))‖)) := by
  have h := cuspI_paperBergmanKernelZ_tendsto_uncond (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab) hz (fun k ↦ by fin_cases k; exacts [hza, hzb])
  rwa [outerPoly_two] at h

/-- **Slit-free Theorem 5.1(ii)**:
genus-two `O(‖λ‖^(1/2))` asymptotic expansion of `log paperBergmanKernelZ` using `cuspIZRot` under
`0 < ‖a‖ < ‖b‖` with no slit-plane hypothesis. -/
theorem cuspI_genusTwo_log_paperBergmanKernelZ_asymp_uncond {a b z : ℂ}
    (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) (hz : z ≠ 0) (hza : z ^ 2 ≠ a) (hzb : z ^ 2 ≠ b) :
    let r_a := outerRootsTwo a b
    let a' := cuspIRotatedRoots r_a
    let u := cuspIRotation r_a
    (fun lam : ℂ ↦
      Real.log (paperBergmanKernelZ (cuspIZRot r_a lam)
          (Hyperelliptic.evalPoly 1 (cuspIRoots r_a (cuspISqrt lam))) z) -
        Real.log (paperBergmanKernelZ (cuspIZNormRot r_a)
          (Hyperelliptic.evalPoly 1 (cuspNormRoots r_a)) z +
          4 / ‖z ^ 4 * ((z ^ 2 - a) * (z ^ 2 - b))‖) -
        (-2 * (∑ i : Fin 1,
          ((((cuspIZNormRot r_a).map Complex.im)⁻¹ *ᵥ
            fun r : Fin 1 ↦
              (((cuspIANormRot r_a)⁻¹ *ᵥ
                (cuspIDiamondCol (g := 2) le_rfl a' (cuspISqrt (u ^ 2 * lam)) -
                  Complex.I • cuspIStarCol (g := 2) le_rfl a' (cuspISqrt (u ^ 2 * lam)))) r).im)
            i : ℂ) *
            (z ^ 2) ^ (i.val + 1)).re) /
          (1 + Matrix.siegelQuadForm (cuspIZNormRot r_a)
            (fun i : Fin 1 ↦ (z ^ 2) ^ (i.val + 1))))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  have h := cuspI_log_paperBergmanKernelZ_asymp_uncond (g := 2) le_rfl
    (isCuspOuterRoots_outerRootsTwo ha hab) hz (fun k ↦ by fin_cases k; exacts [hza, hzb])
  rwa [outerPoly_two] at h

end RotatedHomologyBasis

end

end Papers.arxiv_2005_11826
