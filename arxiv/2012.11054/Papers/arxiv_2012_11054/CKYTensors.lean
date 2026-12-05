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

public import Papers.arxiv_2012_11054.Defs

/-!
# Isometric Form Transport and Skew-Symmetric CKY Tensor Formulation

Transport of left-invariant differential operators and CKY/KY/$*$-KY $p$-forms along isometric Lie
equivalences, together with the skew-symmetric endomorphism (`T`) formulation of left-invariant CKY
$2$-forms and Semmelmann's algebraic equivalence (`isCKY_iff_mem_ckyFormSubmodule`).

## Main declarations

* `Papers.arxiv_2012_11054.pullbackFormEquiv`,
  `Papers.arxiv_2012_11054.IsIsometricLieEquiv.ckyFormEquiv`,
  `Papers.arxiv_2012_11054.IsIsometricLieEquiv.kyFormEquiv`,
  `Papers.arxiv_2012_11054.IsIsometricLieEquiv.starKyFormEquiv`: isometric transport of CKY, KY,
  and $*$-KY $p$-forms.
* `Papers.arxiv_2012_11054.IsSkewSymmetric`,
  `Papers.arxiv_2012_11054.twoFormOfEnd`,
  `Papers.arxiv_2012_11054.endOfTwoForm`,
  `Papers.arxiv_2012_11054.covariantDerivEnd`,
  `Papers.arxiv_2012_11054.IsParallelEnd`,
  `Papers.arxiv_2012_11054.IsCKYWith`,
  `Papers.arxiv_2012_11054.IsCKY`,
  `Papers.arxiv_2012_11054.IsKY`,
  `Papers.arxiv_2012_11054.IsStrictCKY`,
  `Papers.arxiv_2012_11054.codiffVector`,
  `Papers.arxiv_2012_11054.ckyVector`: skew-symmetric endomorphism formulation of CKY $2$-forms.
* `Papers.arxiv_2012_11054.isCKY_iff_mem_ckyFormSubmodule`,
  `Papers.arxiv_2012_11054.isKY_iff_mem_kyFormSubmodule`,
  `Papers.arxiv_2012_11054.IsIsometricLieEquiv.isCKYWith_conj`: Semmelmann's algebraic
  equivalence and isometric transport of CKY tensors.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 2.1 and Section 2.2: `IsSkewSymmetric`, `twoFormOfEnd`, `endOfTwoForm`,
  `covariantDerivEnd`, `IsParallelEnd`, `IsCKYWith`, `IsCKY`, `IsKY`, `IsStrictCKY`,
  `codiffVector`, `ckyVector`, `isCKY_iff_mem_ckyFormSubmodule`, `isKY_iff_mem_kyFormSubmodule`,
  `isCKYWith_iff_eq_ckyVector`.

## Formalization Notes

None.
-/

@[expose] public section

open Module TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 1. Transport of $p$-Forms Under Isometric Lie Equivalences -/

section FormTransport

variable {L₁ L₂ : Type*}
  [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
  [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]

/-- Pullback linear equivalence on alternating `p`-forms along a linear isometry equivalence. -/
def pullbackFormEquiv (e : L₁ ≃ₗᵢ[ℝ] L₂) (p : ℕ) :
    (L₂ [⋀^Fin p]→L[ℝ] ℝ) ≃ₗ[ℝ] (L₁ [⋀^Fin p]→L[ℝ] ℝ) where
  toFun η := η.compContinuousLinearMap e.toContinuousLinearMap
  invFun ω := ω.compContinuousLinearMap e.symm.toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv η := by
    ext v
    change η (fun i ↦ e (e.symm (v i))) = η v
    simp
  right_inv ω := by
    ext v
    change ω (fun i ↦ e.symm (e (v i))) = ω v
    simp

@[simp]
theorem pullbackFormEquiv_apply (e : L₁ ≃ₗᵢ[ℝ] L₂) (p : ℕ) (η : L₂ [⋀^Fin p]→L[ℝ] ℝ)
    (v : Fin p → L₁) : pullbackFormEquiv e p η v = η (e ∘ v) := rfl

theorem pullbackFormEquiv_wedgeLeftForm (e : L₁ ≃ₗᵢ[ℝ] L₂) (p : ℕ) (x : L₁)
    (α : L₂ [⋀^Fin p]→L[ℝ] ℝ) :
    pullbackFormEquiv e (p + 1) (wedgeLeftForm (e x) α) =
      wedgeLeftForm x (pullbackFormEquiv e p α) := by
  ext v
  simp only [pullbackFormEquiv_apply, wedgeLeftForm_apply, Function.comp_apply,
    e.inner_map_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : i.removeNth (e ∘ v) = e ∘ i.removeNth v := by ext j; simp [Fin.removeNth]
  rw [hr]

theorem pullbackFormEquiv_covariantDerivForm {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e)
    (p : ℕ) (x : L₁) (η : L₂ [⋀^Fin p]→L[ℝ] ℝ) :
    pullbackFormEquiv e p (covariantDerivForm (e x) η) =
      covariantDerivForm x (pullbackFormEquiv e p η) := by
  ext v
  simp only [pullbackFormEquiv_apply, covariantDerivForm_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hu : Function.update (e ∘ v) i (LieAlgebra.metricLeviCivita (e x) (e (v i))) =
      e ∘ Function.update v i (LieAlgebra.metricLeviCivita x (v i)) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [he.map_metricLeviCivita]
    · simp [Function.update_of_ne hji]
  exact congrArg η hu

theorem pullbackFormEquiv_extDerivForm {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e)
    (p : ℕ) (η : L₂ [⋀^Fin p]→L[ℝ] ℝ) :
    pullbackFormEquiv e (p + 1) (extDerivForm p η) =
      extDerivForm p (pullbackFormEquiv e p η) := by
  ext v
  simp only [pullbackFormEquiv_apply, extDerivForm_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : i.removeNth (e ∘ v) = e ∘ i.removeNth v := by ext j; simp [Fin.removeNth]
  rw [hr, ← pullbackFormEquiv_apply, pullbackFormEquiv_covariantDerivForm he]

theorem pullbackFormEquiv_codiffSucc {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e)
    (p : ℕ) (η : L₂ [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    pullbackFormEquiv e p (codiffSucc p η) = codiffSucc p (pullbackFormEquiv e (p + 1) η) := by
  let b := stdOrthonormalBasis ℝ L₁
  rw [codiffSucc_eq_neg_sum (b.map e), codiffSucc_eq_neg_sum b]
  ext v
  simp only [pullbackFormEquiv_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    OrthonormalBasis.map_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : Matrix.vecCons (e (b i)) (e ∘ v) = e ∘ Matrix.vecCons (b i) v := by
    ext j; refine Fin.cases ?_ ?_ j <;> simp
  rw [hc, ← pullbackFormEquiv_apply, pullbackFormEquiv_covariantDerivForm he]

theorem isCKYForm_pullback_iff {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e)
    (p : ℕ) (η : L₂ [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    IsCKYForm (pullbackFormEquiv e (p + 1) η) ↔ IsCKYForm η := by
  have hdim : Module.finrank ℝ L₁ = Module.finrank ℝ L₂ := he.finrank_eq
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    apply (pullbackFormEquiv e (p + 1)).injective
    rw [pullbackFormEquiv_covariantDerivForm he, h x, hdim]
    ext v
    simp only [pullbackFormEquiv_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      smul_eq_mul, ← pullbackFormEquiv_codiffSucc he, ← pullbackFormEquiv_wedgeLeftForm,
      ← pullbackFormEquiv_extDerivForm he]
    have hc : Matrix.vecCons (e x) (e ∘ v) = e ∘ Matrix.vecCons x v := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [hc]
  · rw [← pullbackFormEquiv_covariantDerivForm he, h (e x), hdim]
    ext v
    simp only [pullbackFormEquiv_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      smul_eq_mul, ← pullbackFormEquiv_codiffSucc he, ← pullbackFormEquiv_wedgeLeftForm,
      ← pullbackFormEquiv_extDerivForm he]
    have hc : Matrix.vecCons (e x) (e ∘ v) = e ∘ Matrix.vecCons x v := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [hc]

theorem isClosedForm_pullback_iff {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e)
    (p : ℕ) (η : L₂ [⋀^Fin p]→L[ℝ] ℝ) :
    IsClosedForm (pullbackFormEquiv e p η) ↔ IsClosedForm η := by
  rw [isClosedForm_iff, isClosedForm_iff, ← pullbackFormEquiv_extDerivForm he,
    map_eq_zero_iff _ (pullbackFormEquiv e (p + 1)).injective]

theorem isCoclosedForm_pullback_iff {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e)
    (p : ℕ) (η : L₂ [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    IsCoclosedForm (pullbackFormEquiv e (p + 1) η) ↔ IsCoclosedForm η := by
  rw [isCoclosedForm_iff, isCoclosedForm_iff, ← pullbackFormEquiv_codiffSucc he,
    map_eq_zero_iff _ (pullbackFormEquiv e p).injective]

/-- Induced linear equivalence on `ckyFormSubmodule` along an isometric Lie equivalence. -/
def IsIsometricLieEquiv.ckyFormEquiv {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) (p : ℕ) :
    ckyFormSubmodule L₂ p ≃ₗ[ℝ] ckyFormSubmodule L₁ p :=
  LinearEquiv.ofSubmodules (pullbackFormEquiv e (p + 1)) (ckyFormSubmodule L₂ p)
    (ckyFormSubmodule L₁ p) (by
      ext ω
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_ckyFormSubmodule_iff]
      exact ⟨by rintro ⟨η, hη, rfl⟩; exact (isCKYForm_pullback_iff he p η).mpr hη,
        fun hω ↦ ⟨(pullbackFormEquiv e (p + 1)).symm ω,
          (isCKYForm_pullback_iff he p _).mp (by simpa using hω),
          (pullbackFormEquiv e (p + 1)).apply_symm_apply ω⟩⟩)

/-- Induced linear equivalence on `kyFormSubmodule` along an isometric Lie equivalence. -/
def IsIsometricLieEquiv.kyFormEquiv {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) (p : ℕ) :
    kyFormSubmodule L₂ p ≃ₗ[ℝ] kyFormSubmodule L₁ p :=
  LinearEquiv.ofSubmodules (pullbackFormEquiv e (p + 1)) (kyFormSubmodule L₂ p)
    (kyFormSubmodule L₁ p) (by
      ext ω
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_kyFormSubmodule_iff, isKYForm_iff]
      refine ⟨by rintro ⟨η, ⟨h1, h2⟩, rfl⟩
                 exact ⟨(isCKYForm_pullback_iff he p η).mpr h1,
                   (isCoclosedForm_pullback_iff he p η).mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(pullbackFormEquiv e (p + 1)).symm ω,
          ⟨(isCKYForm_pullback_iff he p _).mp (by simpa using h1),
           (isCoclosedForm_pullback_iff he p _).mp (by simpa using h2)⟩,
          (pullbackFormEquiv e (p + 1)).apply_symm_apply ω⟩⟩)

/-- Induced linear equivalence on `starKyFormSubmodule` along an isometric Lie equivalence. -/
def IsIsometricLieEquiv.starKyFormEquiv {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) (p : ℕ) :
    starKyFormSubmodule L₂ p ≃ₗ[ℝ] starKyFormSubmodule L₁ p :=
  LinearEquiv.ofSubmodules (pullbackFormEquiv e (p + 1)) (starKyFormSubmodule L₂ p)
    (starKyFormSubmodule L₁ p) (by
      ext ω
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_starKyFormSubmodule_iff,
        isStarKYForm_iff]
      refine ⟨by rintro ⟨η, ⟨h1, h2⟩, rfl⟩
                 exact ⟨(isCKYForm_pullback_iff he p η).mpr h1,
                   (isClosedForm_pullback_iff he (p + 1) η).mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(pullbackFormEquiv e (p + 1)).symm ω,
          ⟨(isCKYForm_pullback_iff he p _).mp (by simpa using h1),
           (isClosedForm_pullback_iff he (p + 1) _).mp (by simpa using h2)⟩,
          (pullbackFormEquiv e (p + 1)).apply_symm_apply ω⟩⟩)

end FormTransport

/-! ### 2. Skew-Symmetric Endomorphisms, CKY Tensors, and Semmelmann's Equivalence -/

section CKYTensors

/-- An endomorphism `T` of a real inner product space is *skew-symmetric* if
`⟪T x, y⟫ = -⟪x, T y⟫` for all `x, y`. -/
def IsSkewSymmetric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] V) : Prop :=
  ∀ x y : V, ⟪T x, y⟫ = -⟪x, T y⟫

@[simp, grind =]
theorem isSkewSymmetric_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] V) : IsSkewSymmetric T ↔ ∀ x y : V, ⟪T x, y⟫ = -⟪x, T y⟫ := Iff.rfl

theorem IsSkewSymmetric.inner_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : V →ₗ[ℝ] V} (hT : IsSkewSymmetric T) (x : V) : ⟪T x, x⟫ = 0 := by
  have h := hT x x
  have hc : ⟪x, T x⟫ = ⟪T x, x⟫ := real_inner_comm (T x) x
  linarith

theorem IsSkewSymmetric.add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T₁ T₂ : V →ₗ[ℝ] V} (h₁ : IsSkewSymmetric T₁) (h₂ : IsSkewSymmetric T₂) :
    IsSkewSymmetric (T₁ + T₂) := fun x y ↦ by
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, h₁ x y, h₂ x y]; ring

theorem IsSkewSymmetric.smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : V →ₗ[ℝ] V} (c : ℝ) (hT : IsSkewSymmetric T) : IsSkewSymmetric (c • T) := fun x y ↦ by
  simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hT x y]; ring

theorem IsSkewSymmetric.zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsSkewSymmetric (0 : V →ₗ[ℝ] V) := fun _ _ ↦ by simp

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- The `2`-form `ω_T(x, y) = ⟪T x, y⟫` associated to a skew-symmetric endomorphism `T`. -/
def twoFormOfEnd (T : L →ₗ[ℝ] L) (hT : IsSkewSymmetric T) : L [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.mkContinuous
    ({ toFun := fun (v : Fin 2 → L) ↦ ⟪T (v 0), v 1⟫
       map_update_add' := fun v i x y ↦ by
         fin_cases i
         · simp [inner_add_left]
         · simp [inner_add_right]
       map_update_smul' := fun v i c x ↦ by
         fin_cases i
         · simp [real_inner_smul_left]
         · simp [real_inner_smul_right]
       map_eq_zero_of_eq' := fun v i j hv hij ↦ by
         fin_cases i <;> fin_cases j
         · exact absurd rfl hij
         · change v 0 = v 1 at hv; rw [hv]; exact hT.inner_self _
         · change v 1 = v 0 at hv; rw [← hv]; exact hT.inner_self _
         · exact absurd rfl hij } : L [⋀^Fin 2]→ₗ[ℝ] ℝ)
    ‖T.toContinuousLinearMap‖
    (fun v ↦ by
      let Tc : L →L[ℝ] L := T.toContinuousLinearMap
      rw [Fin.prod_univ_two]
      calc ‖⟪Tc (v 0), v 1⟫‖
          ≤ ‖Tc (v 0)‖ * ‖v 1‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖Tc‖ * ‖v 0‖) * ‖v 1‖ := mul_le_mul_of_nonneg_right (Tc.le_opNorm _) (norm_nonneg _)
        _ = ‖Tc‖ * (‖v 0‖ * ‖v 1‖) := by ring)

@[simp, grind =]
theorem twoFormOfEnd_apply (T : L →ₗ[ℝ] L) (hT : IsSkewSymmetric T) (v : Fin 2 → L) :
    twoFormOfEnd T hT v = ⟪T (v 0), v 1⟫ := rfl

/-- The skew-symmetric endomorphism `T_ω` associated to a `2`-form `ω`, characterized by
`⟪T_ω x, y⟫ = ω ![x, y]`. -/
def endOfTwoForm (ω : L [⋀^Fin 2]→L[ℝ] ℝ) : L →ₗ[ℝ] L where
  toFun x := (InnerProductSpace.toDual ℝ L).symm
    (LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ ω ![x, y]
        map_add' := fun y₁ y₂ ↦ by
          have h := ω.map_update_add ![x, y₁] (1 : Fin 2) y₁ y₂
          have h1 : Function.update ![x, y₁] 1 (y₁ + y₂) = ![x, y₁ + y₂] := by
            ext i; fin_cases i <;> rfl
          have h2 : Function.update ![x, y₁] 1 y₁ = ![x, y₁] := by ext i; fin_cases i <;> rfl
          have h3 : Function.update ![x, y₁] 1 y₂ = ![x, y₂] := by ext i; fin_cases i <;> rfl
          rw [h1, h2, h3] at h; exact h
        map_smul' := fun c y ↦ by
          have h := ω.map_update_smul ![x, y] (1 : Fin 2) c y
          have h1 : Function.update ![x, y] 1 (c • y) = ![x, c • y] := by
            ext i; fin_cases i <;> rfl
          have h2 : Function.update ![x, y] 1 y = ![x, y] := by ext i; fin_cases i <;> rfl
          rw [h1, h2] at h; exact h })
  map_add' x₁ x₂ := by
    refine ext_inner_right ℝ fun y ↦ ?_
    simp only [inner_add_left, InnerProductSpace.toDual_symm_apply]
    change ω ![x₁ + x₂, y] = ω ![x₁, y] + ω ![x₂, y]
    have h := ω.map_update_add ![x₁, y] (0 : Fin 2) x₁ x₂
    have h1 : Function.update ![x₁, y] 0 (x₁ + x₂) = ![x₁ + x₂, y] := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := by ext i; fin_cases i <;> rfl
    have h3 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := by ext i; fin_cases i <;> rfl
    rw [h1, h2, h3] at h; exact h
  map_smul' c x := by
    refine ext_inner_right ℝ fun y ↦ ?_
    simp only [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, RingHom.id_apply]
    change ω ![c • x, y] = c * ω ![x, y]
    have h := ω.map_update_smul ![x, y] (0 : Fin 2) c x
    have h1 : Function.update ![x, y] 0 (c • x) = ![c • x, y] := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, y] 0 x = ![x, y] := by ext i; fin_cases i <;> rfl
    rw [h1, h2] at h; exact h

@[simp, grind =]
theorem inner_endOfTwoForm (ω : L [⋀^Fin 2]→L[ℝ] ℝ) (x y : L) :
    ⟪endOfTwoForm ω x, y⟫ = ω ![x, y] := by
  rw [endOfTwoForm]; simp [InnerProductSpace.toDual_symm_apply]

theorem isSkewSymmetric_endOfTwoForm (ω : L [⋀^Fin 2]→L[ℝ] ℝ) :
    IsSkewSymmetric (endOfTwoForm ω) := fun x y ↦ by
  rw [inner_endOfTwoForm, real_inner_comm, inner_endOfTwoForm]
  have h := ω.map_perm ![y, x] (Equiv.swap (0 : Fin 2) 1)
  have hsw : ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x, y] := by ext i; fin_cases i <;> rfl
  rw [hsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h
  simpa using h

@[simp]
theorem twoFormOfEnd_endOfTwoForm (ω : L [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormOfEnd (endOfTwoForm ω) (isSkewSymmetric_endOfTwoForm ω) = ω := by
  ext v
  rw [twoFormOfEnd_apply, inner_endOfTwoForm]
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  rw [hv]

@[simp]
theorem endOfTwoForm_twoFormOfEnd (T : L →ₗ[ℝ] L) (hT : IsSkewSymmetric T) :
    endOfTwoForm (twoFormOfEnd T hT) = T := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_endOfTwoForm, twoFormOfEnd_apply]; rfl

theorem endOfTwoForm_add (ω₁ ω₂ : L [⋀^Fin 2]→L[ℝ] ℝ) :
    endOfTwoForm (ω₁ + ω₂) = endOfTwoForm ω₁ + endOfTwoForm ω₂ := by
  ext x; refine ext_inner_right ℝ fun y ↦ by simp [inner_add_left]

theorem endOfTwoForm_smul (c : ℝ) (ω : L [⋀^Fin 2]→L[ℝ] ℝ) :
    endOfTwoForm (c • ω) = c • endOfTwoForm ω := by
  ext x; refine ext_inner_right ℝ fun y ↦ by simp [real_inner_smul_left]

/-- Covariant derivative `(∇_x T) y = ∇_x(T y) - T(∇_x y)` of an endomorphism `T`. -/
def covariantDerivEnd (x : L) (T : L →ₗ[ℝ] L) : L →ₗ[ℝ] L where
  toFun y := LieAlgebra.metricLeviCivita x (T y) - T (LieAlgebra.metricLeviCivita x y)
  map_add' y₁ y₂ := by
    simp only [map_add, LieAlgebra.metricLeviCivita_add_right]; abel
  map_smul' c y := by
    simp only [map_smul, LieAlgebra.metricLeviCivita_smul_right, RingHom.id_apply, smul_sub]

@[simp, grind =]
theorem covariantDerivEnd_apply (x : L) (T : L →ₗ[ℝ] L) (y : L) :
    covariantDerivEnd x T y =
      LieAlgebra.metricLeviCivita x (T y) - T (LieAlgebra.metricLeviCivita x y) := rfl

theorem inner_covariantDerivEnd (x : L) {T : L →ₗ[ℝ] L} (hT : IsSkewSymmetric T) (y z : L) :
    ⟪covariantDerivEnd x T y, z⟫ =
      ⟪LieAlgebra.metricLeviCivita x (T y), z⟫ + ⟪LieAlgebra.metricLeviCivita x y, T z⟫ := by
  rw [covariantDerivEnd_apply, inner_sub_left, hT (LieAlgebra.metricLeviCivita x y) z,
    sub_neg_eq_add]

theorem isSkewSymmetric_covariantDerivEnd (x : L) {T : L →ₗ[ℝ] L} (hT : IsSkewSymmetric T) :
    IsSkewSymmetric (covariantDerivEnd x T) := fun y z ↦ by
  rw [inner_covariantDerivEnd x hT, real_inner_comm (covariantDerivEnd x T z) y,
    inner_covariantDerivEnd x hT]
  have h1 := LieAlgebra.inner_metricLeviCivita_add x (T y) z
  have h2 := LieAlgebra.inner_metricLeviCivita_add x y (T z)
  have hc1 : ⟪T y, LieAlgebra.metricLeviCivita x z⟫ = ⟪LieAlgebra.metricLeviCivita x z, T y⟫ :=
    real_inner_comm _ _
  have hc2 : ⟪LieAlgebra.metricLeviCivita x y, T z⟫ = ⟪T z, LieAlgebra.metricLeviCivita x y⟫ :=
    real_inner_comm _ _
  have hc3 : ⟪y, LieAlgebra.metricLeviCivita x (T z)⟫ =
      ⟪LieAlgebra.metricLeviCivita x (T z), y⟫ := real_inner_comm _ _
  linarith

/-- Bridge between covariant derivative of `2`-forms and of endomorphisms:
`(∇_x ω_T)(y, z) = ⟪(∇_x T) y, z⟫`. -/
theorem covariantDerivForm_twoFormOfEnd (x : L) (T : L →ₗ[ℝ] L) (hT : IsSkewSymmetric T)
    (y z : L) :
    covariantDerivForm x (twoFormOfEnd T hT) ![y, z] = ⟪covariantDerivEnd x T y, z⟫ := by
  rw [covariantDerivForm_two_apply, twoFormOfEnd_apply, twoFormOfEnd_apply,
    covariantDerivEnd_apply, inner_sub_left]
  have h1 := LieAlgebra.inner_metricLeviCivita_add x (T y) z
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

/-- An endomorphism `T` is *parallel* if `∇_x T = 0` for all `x ∈ L`. -/
def IsParallelEnd (T : L →ₗ[ℝ] L) : Prop :=
  ∀ x : L, covariantDerivEnd x T = 0

@[simp, grind =]
theorem isParallelEnd_iff (T : L →ₗ[ℝ] L) :
    IsParallelEnd T ↔ ∀ x : L, covariantDerivEnd x T = 0 := Iff.rfl

/-- An endomorphism `T` is a *CKY tensor with associated vector `ξ`* (equation
`\label{ckyequationliealgebra}`) if `T` is skew-symmetric and
`⟪(∇_x T) y, z⟫ + ⟪(∇_y T) x, z⟫ = 2⟪x, y⟫⟪ξ, z⟫ - ⟪y, z⟫⟪ξ, x⟫ - ⟪x, z⟫⟪ξ, y⟫`. -/
def IsCKYWith (T : L →ₗ[ℝ] L) (ξ : L) : Prop :=
  IsSkewSymmetric T ∧ ∀ x y z : L,
    ⟪covariantDerivEnd x T y, z⟫ + ⟪covariantDerivEnd y T x, z⟫ =
      2 * ⟪x, y⟫ * ⟪ξ, z⟫ - ⟪y, z⟫ * ⟪ξ, x⟫ - ⟪x, z⟫ * ⟪ξ, y⟫

theorem isCKYWith_def (T : L →ₗ[ℝ] L) (ξ : L) :
    IsCKYWith T ξ ↔ IsSkewSymmetric T ∧ ∀ x y z : L,
      ⟪covariantDerivEnd x T y, z⟫ + ⟪covariantDerivEnd y T x, z⟫ =
        2 * ⟪x, y⟫ * ⟪ξ, z⟫ - ⟪y, z⟫ * ⟪ξ, x⟫ - ⟪x, z⟫ * ⟪ξ, y⟫ := Iff.rfl

/-- An endomorphism `T` is a *CKY tensor* if `IsCKYWith T ξ` holds for some `ξ ∈ L`. -/
def IsCKY (T : L →ₗ[ℝ] L) : Prop :=
  ∃ ξ : L, IsCKYWith T ξ

/-- An endomorphism `T` is a *Killing-Yano* (KY) tensor if `IsCKYWith T 0`. -/
def IsKY (T : L →ₗ[ℝ] L) : Prop :=
  IsCKYWith T 0

/-- An endomorphism `T` is a *strict CKY tensor* if `IsCKYWith T ξ` for some nonzero `ξ ∈ L`. -/
def IsStrictCKY (T : L →ₗ[ℝ] L) : Prop :=
  ∃ ξ : L, ξ ≠ 0 ∧ IsCKYWith T ξ

/-- The vector `codiffVector T` metric-dual to `d*ω_T`, given by
`⟪codiffVector T, z⟫ = -∑ i, ⟪(∇_{e_i} T) e_i, z⟫`. -/
def codiffVector (T : L →ₗ[ℝ] L) : L :=
  -∑ i, covariantDerivEnd (stdOrthonormalBasis ℝ L i) T (stdOrthonormalBasis ℝ L i)

/-- Definitional unfolding of `codiffVector`. -/
theorem codiffVector_def (T : L →ₗ[ℝ] L) :
    codiffVector T =
      -∑ i, covariantDerivEnd (stdOrthonormalBasis ℝ L i) T (stdOrthonormalBasis ℝ L i) := rfl

theorem inner_codiffVector_eq_codiffSucc (T : L →ₗ[ℝ] L) (hT : IsSkewSymmetric T) (z : L) :
    ⟪codiffVector T, z⟫ = codiffSucc 1 (twoFormOfEnd T hT) ![z] := by
  simp only [codiffVector, inner_neg_left, sum_inner, codiffSucc_def,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcons : Matrix.vecCons (stdOrthonormalBasis ℝ L i) ![z] =
      ![stdOrthonormalBasis ℝ L i, z] := by ext j; fin_cases j <;> rfl
  rw [hcons, covariantDerivForm_twoFormOfEnd]

/-- The canonical associated vector `ξ_T = -(1 / (dim L - 1)) codiffVector T` of `T`. -/
def ckyVector (T : L →ₗ[ℝ] L) : L :=
  (-(((Module.finrank ℝ L : ℝ) - 1)⁻¹)) • codiffVector T

/-- Definitional unfolding of `ckyVector`. -/
theorem ckyVector_def (T : L →ₗ[ℝ] L) :
    ckyVector T = (-(((Module.finrank ℝ L : ℝ) - 1)⁻¹)) • codiffVector T := rfl

theorem inner_ckyVector_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ L)
    (T : L →ₗ[ℝ] L) (hT : IsSkewSymmetric T) (z : L) :
    ⟪ckyVector T, z⟫ =
      (((Module.finrank ℝ L : ℝ) - 1)⁻¹) * ∑ i, ⟪covariantDerivEnd (e i) T (e i), z⟫ := by
  rw [ckyVector, real_inner_smul_left, inner_codiffVector_eq_codiffSucc T hT,
    codiffSucc_eq_neg_sum e 1]
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, mul_neg, neg_mul, neg_neg]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcons : Matrix.vecCons (e i) ![z] = ![e i, z] := by ext j; fin_cases j <;> rfl
  rw [hcons, covariantDerivForm_twoFormOfEnd]

/-- Uniqueness of the associated vector `ξ` when `dim L ≥ 2`: `IsCKYWith T ξ` forces
`ξ = ckyVector T`. -/
theorem IsCKYWith.eq_ckyVector (hdim : 2 ≤ Module.finrank ℝ L) {T : L →ₗ[ℝ] L} {ξ : L}
    (h : IsCKYWith T ξ) : ξ = ckyVector T := by
  let b := stdOrthonormalBasis ℝ L
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_ckyVector_eq_sum b T h.1 z]
  have hsum : ∑ i, ⟪covariantDerivEnd (b i) T (b i), z⟫ =
      ((Module.finrank ℝ L : ℝ) - 1) * ⟪ξ, z⟫ := by
    have hterm : ∀ i, ⟪covariantDerivEnd (b i) T (b i), z⟫ =
        ⟪ξ, z⟫ - ⟪b i, z⟫ * ⟪ξ, b i⟫ := fun i ↦ by
      have hi := h.2 (b i) (b i) z
      have hbi : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      rw [hbi] at hi; linarith
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hparse : ∑ i, ⟪b i, z⟫ * ⟪ξ, b i⟫ = ⟪ξ, z⟫ := by
      have hp := b.sum_inner_mul_inner ξ z
      simpa only [mul_comm] using hp
    rw [hparse]; ring
  have hne : (Module.finrank ℝ L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ L : ℝ) := by exact_mod_cast hdim
    linarith
  rw [hsum, inv_mul_cancel_left₀ hne]

/-- Characterization of `IsCKYWith T ξ` via `IsCKY T` and `ξ = ckyVector T` when `dim L ≥ 2`. -/
theorem isCKYWith_iff_eq_ckyVector (hdim : 2 ≤ Module.finrank ℝ L) {T : L →ₗ[ℝ] L} {ξ : L} :
    IsCKYWith T ξ ↔ IsCKY T ∧ ξ = ckyVector T :=
  ⟨fun h ↦ ⟨⟨ξ, h⟩, h.eq_ckyVector hdim⟩, fun ⟨⟨ξ', h'⟩, hξ⟩ ↦ by
    rwa [hξ, ← h'.eq_ckyVector hdim]⟩

/-- **Semmelmann's algebraic equivalence**: for `dim L ≥ 2`, a
skew-symmetric endomorphism `T` is CKY iff its associated `2`-form `ω_T` satisfies the CKY
`2`-form equation `\label{ckyManifolds}`. -/
theorem isCKY_iff_mem_ckyFormSubmodule (hdim : 2 ≤ Module.finrank ℝ L)
    (T : L →ₗ[ℝ] L) (hT : IsSkewSymmetric T) :
    IsCKY T ↔ twoFormOfEnd T hT ∈ ckyFormSubmodule L 1 := by
  have hdim_ne : (Module.finrank ℝ L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ L : ℝ) := by exact_mod_cast hdim
    linarith
  rw [mem_ckyFormSubmodule_iff, isCKYForm_def]
  refine ⟨fun ⟨ξ, hξ⟩ x ↦ ?_, fun h ↦ ?_⟩
  · have hξeq := hξ.eq_ckyVector hdim
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    set y := v 0; set z := v 1
    rw [covariantDerivForm_twoFormOfEnd, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul, smul_eq_mul,
      wedgeLeftForm_one_apply]
    have hcons : Matrix.vecCons x ![y, z] = ![x, y, z] := by ext i; fin_cases i <;> rfl
    rw [hcons, extDerivForm_apply, Fin.sum_univ_three]
    have hr0 : (0 : Fin 3).removeNth ![x, y, z] = ![y, z] := by ext i; fin_cases i <;> rfl
    have hr1 : (1 : Fin 3).removeNth ![x, y, z] = ![x, z] := by ext i; fin_cases i <;> rfl
    have hr2 : (2 : Fin 3).removeNth ![x, y, z] = ![x, y] := by ext i; fin_cases i <;> rfl
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hr0, hr1, hr2]
    rw [covariantDerivForm_twoFormOfEnd, covariantDerivForm_twoFormOfEnd,
      covariantDerivForm_twoFormOfEnd]
    have hcd : ∀ u : L, codiffSucc 1 (twoFormOfEnd T hT) ![u] =
        -((Module.finrank ℝ L : ℝ) - 1) * ⟪ξ, u⟫ := fun u ↦ by
      rw [← inner_codiffVector_eq_codiffSucc T hT]
      have h1 : ⟪ckyVector T, u⟫ =
          -(((Module.finrank ℝ L : ℝ) - 1)⁻¹) * ⟪codiffVector T, u⟫ := by
        rw [ckyVector, real_inner_smul_left]
      rw [← hξeq] at h1
      have h2 := congrArg (((Module.finrank ℝ L : ℝ) - 1) * ·) h1
      field_simp [hdim_ne] at h2; linarith
    rw [hcd y, hcd z]
    have hxy := hξ.2 x y z
    have hxz := hξ.2 x z y
    have hsk1 := isSkewSymmetric_covariantDerivEnd x hT y z
    have hsk2 := isSkewSymmetric_covariantDerivEnd y hT x z
    have hsk3 := isSkewSymmetric_covariantDerivEnd z hT x y
    rw [real_inner_comm (covariantDerivEnd x T z) y] at hsk1
    rw [real_inner_comm (covariantDerivEnd y T z) x] at hsk2
    rw [real_inner_comm (covariantDerivEnd z T y) x] at hsk3
    have hsym : ⟪z, y⟫ = ⟪y, z⟫ := real_inner_comm y z
    rw [hsym] at hxz
    have hnat1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [hnat1]
    field_simp [hdim_ne]
    linarith
  · refine ⟨ckyVector T, hT, fun x y z ↦ ?_⟩
    have hx := DFunLike.congr_fun (h x) ![y, z]
    have hy := DFunLike.congr_fun (h y) ![x, z]
    rw [covariantDerivForm_twoFormOfEnd, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, wedgeLeftForm_one_apply] at hx hy
    have hcx : Matrix.vecCons x ![y, z] = ![x, y, z] := by ext i; fin_cases i <;> rfl
    have hcy : Matrix.vecCons y ![x, z] = ![y, x, z] := by ext i; fin_cases i <;> rfl
    rw [hcx] at hx; rw [hcy] at hy
    have halt : extDerivForm 2 (twoFormOfEnd T hT) ![x, y, z] +
        extDerivForm 2 (twoFormOfEnd T hT) ![y, x, z] = 0 := by
      have hsw := (extDerivForm 2 (twoFormOfEnd T hT)).map_perm ![x, y, z]
        (Equiv.swap (0 : Fin 3) 1)
      have hfeq : ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] := by
        ext i; fin_cases i <;> rfl
      rw [hfeq, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.smul_def, Units.val_neg,
        Units.val_one, neg_smul, one_smul] at hsw
      change (extDerivForm 2 (twoFormOfEnd T hT)) ![y, x, z] =
        -(extDerivForm 2 (twoFormOfEnd T hT)) ![x, y, z] at hsw
      linarith
    have hcd : ∀ u : L, -(((Module.finrank ℝ L : ℝ) - (1 : ℕ))⁻¹) *
        codiffSucc 1 (twoFormOfEnd T hT) ![u] = ⟪ckyVector T, u⟫ := fun u ↦ by
      rw [← inner_codiffVector_eq_codiffSucc T hT, ckyVector, real_inner_smul_left]; simp
    have hcd_x := hcd x; have hcd_y := hcd y; have hcd_z := hcd z
    have hcomm : ⟪y, x⟫ = ⟪x, y⟫ := real_inner_comm x y
    simp only [smul_eq_mul] at hx hy
    have hsum : ⟪covariantDerivEnd x T y, z⟫ + ⟪covariantDerivEnd y T x, z⟫ =
        ((1 + 2 : ℝ)⁻¹) * (extDerivForm 2 (twoFormOfEnd T hT) ![x, y, z] +
          extDerivForm 2 (twoFormOfEnd T hT) ![y, x, z]) +
        2 * ⟪x, y⟫ * (-(((Module.finrank ℝ L : ℝ) - (1 : ℕ))⁻¹) *
          codiffSucc 1 (twoFormOfEnd T hT) ![z]) -
        ⟪y, z⟫ * (-(((Module.finrank ℝ L : ℝ) - (1 : ℕ))⁻¹) *
          codiffSucc 1 (twoFormOfEnd T hT) ![x]) -
        ⟪x, z⟫ * (-(((Module.finrank ℝ L : ℝ) - (1 : ℕ))⁻¹) *
          codiffSucc 1 (twoFormOfEnd T hT) ![y]) := by
      rw [hx, hy, hcomm]; ring
    rw [hsum, halt, mul_zero, zero_add, hcd_x, hcd_y, hcd_z]

/-- Equivalence between KY tensors and KY `2`-forms when `dim L ≥ 2`. -/
theorem isKY_iff_mem_kyFormSubmodule (hdim : 2 ≤ Module.finrank ℝ L)
    (T : L →ₗ[ℝ] L) (hT : IsSkewSymmetric T) :
    IsKY T ↔ twoFormOfEnd T hT ∈ kyFormSubmodule L 1 := by
  have hdim_ne : (Module.finrank ℝ L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ L : ℝ) := by exact_mod_cast hdim
    linarith
  rw [mem_kyFormSubmodule_iff, isKYForm_iff, ← mem_ckyFormSubmodule_iff,
    ← isCKY_iff_mem_ckyFormSubmodule hdim T hT]
  refine ⟨fun h ↦ ⟨⟨0, h⟩, ?_⟩, fun ⟨hcky, hcocl⟩ ↦ ?_⟩
  · rw [isCoclosedForm_iff]
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, ← inner_codiffVector_eq_codiffSucc T hT]
    change ⟪codiffVector T, v 0⟫ = 0
    have h0 : (0 : L) = ckyVector T := h.eq_ckyVector hdim
    have h1 : ⟪ckyVector T, v 0⟫ = 0 := by rw [← h0, inner_zero_left]
    rw [ckyVector, real_inner_smul_left] at h1
    have hinv : (((Module.finrank ℝ L : ℝ) - 1)⁻¹) ≠ 0 := inv_ne_zero hdim_ne
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hinv)
  · rw [IsKY, isCKYWith_iff_eq_ckyVector hdim]
    refine ⟨hcky, ?_⟩
    symm; refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_zero_left, ckyVector, real_inner_smul_left,
      inner_codiffVector_eq_codiffSucc T hT, (isCoclosedForm_iff _).mp hcocl]
    simp

/-- Every parallel skew-symmetric endomorphism is a KY tensor. -/
theorem IsParallelEnd.isKY {T : L →ₗ[ℝ] L} (hT : IsSkewSymmetric T) (hp : IsParallelEnd T) :
    IsKY T :=
  ⟨hT, fun x y z ↦ by simp [hp x, hp y]⟩

/-- The `2`-form of any parallel skew-symmetric endomorphism is closed. -/
theorem IsParallelEnd.isClosedForm {T : L →ₗ[ℝ] L} (hT : IsSkewSymmetric T)
    (hp : IsParallelEnd T) : IsClosedForm (twoFormOfEnd T hT) := by
  rw [isClosedForm_iff]
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, extDerivForm_apply, Fin.sum_univ_three]
  have hr0 : (0 : Fin 3).removeNth ![v 0, v 1, v 2] = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
  have hr1 : (1 : Fin 3).removeNth ![v 0, v 1, v 2] = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
  have hr2 : (2 : Fin 3).removeNth ![v 0, v 1, v 2] = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  simp only [hr0, hr1, hr2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [covariantDerivForm_twoFormOfEnd, covariantDerivForm_twoFormOfEnd,
    covariantDerivForm_twoFormOfEnd, hp, hp, hp]
  simp

/-- Transport of `IsCKYWith` under an isometric Lie equivalence `e : L₁ ≃ₗᵢ[ℝ] L₂`. -/
theorem IsIsometricLieEquiv.isCKYWith_conj {L₁ L₂ : Type*}
    [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) {T : L₁ →ₗ[ℝ] L₁} {ξ : L₁}
    (h : IsCKYWith T ξ) :
    IsCKYWith (e.toLinearEquiv.conj T) (e ξ) := by
  have hconj : ∀ y : L₂, (e.toLinearEquiv.conj T) y = e (T (e.symm y)) := fun _ ↦ rfl
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [hconj, hconj, ← e.apply_symm_apply y, e.inner_map_map, h.1, ← e.inner_map_map,
      e.apply_symm_apply]
    simp [e.apply_symm_apply]
  · obtain ⟨x₁, rfl⟩ := e.surjective x
    obtain ⟨y₁, rfl⟩ := e.surjective y
    obtain ⟨z₁, rfl⟩ := e.surjective z
    have hcov : ∀ u v : L₁, covariantDerivEnd (e u) (e.toLinearEquiv.conj T) (e v) =
        e (covariantDerivEnd u T v) := fun u v ↦ by
      simp only [covariantDerivEnd_apply, hconj, e.symm_apply_apply,
        ← he.map_metricLeviCivita, map_sub]
    rw [hcov x₁ y₁, hcov y₁ x₁, e.inner_map_map, e.inner_map_map, e.inner_map_map,
      e.inner_map_map, e.inner_map_map, e.inner_map_map, e.inner_map_map, e.inner_map_map]
    exact h.2 x₁ y₁ z₁

end CKYTensors

end Papers.arxiv_2012_11054
