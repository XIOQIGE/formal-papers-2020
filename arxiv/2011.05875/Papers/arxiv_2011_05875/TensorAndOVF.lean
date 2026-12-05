module
/- Source paper attribution (adapted work):
   Authors: K. Mahesh Krishna, P. Sam Johnson.
   Title: "Factorable Weak Operator-Valued Frames", arXiv:2011.05875 (v1),
   https://arxiv.org/abs/2011.05875. Copyright (c) 2020 K. Mahesh Krishna, P. Sam Johnson.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Adaptation notice: this Lean 4 formalization is an AI-generated adaptation of the
   source preprint; no endorsement by the authors or licensor is implied. -/

public import PaperLib.Analysis.GeneralizedFrame.Operators
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic

/-!
# Tensor Coordinates, Operator-Valued Frames, and Analysis Operators

Foundational tensor coordinate embeddings `l2BasisVec`, `ovfEmbed`, the unitary equivalence
`ovfTensorEquivLp` between `HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀` and `lp (fun _ : ι ↦ H₀) 2`,
sequential strong-operator-topology convergence `HasSeqSOTSum`, sequential operator-valued frames
`IsOVF`, the OVF analysis operator `ovfAnalysis`, and Section 1 bridges (`isOVF_iff_isGFrame` and
Theorem 1.4) for `arXiv:2011.05875v1` (*Factorable Weak Operator-Valued Frames* by K. Mahesh Krishna
and P. Sam Johnson).

## Main declarations

- Tensor coordinate embeddings: `l2BasisVec`, `ovfEmbed`, `ovfEmbedIsometry`,
  `ovfTensorEquivLp`, `adjoint_ovfEmbed_tmul`, `adjoint_ovfEmbed_comp_ovfEmbed`,
  `hasSum_ovfEmbed_adjoint`, `hasSum_norm_adjoint_ovfEmbed_sq`,
  `tendsto_sum_range_ovfEmbed_adjoint`.
- Sequential SOT and OVFs: `HasSeqSOTSum`, `IsOVF`, `ovfAnalysis`,
  `eq_ovfAnalysis_of_hasSum`, `eq_ovfAnalysis_of_tendsto_sum_range`,
  `exists_hasSum_ovfEmbed_iff_isGBessel`, `exists_tendsto_sum_range_ovfEmbed_iff_isGBessel`,
  `norm_ovfAnalysis_apply_sq`, `ovfAnalysis_comp`, `adjoint_ovfAnalysis_ovfEmbed`.
- Section 1 bridges & Theorem 1.4:
  `exists_isHilbertFrame_nat_iff_exists_isPositive_isUnit`, `isOVF_iff_isGFrame`,
  `IsOVF.injective_ovfAnalysis`, `IsOVF.surjective_adjoint_ovfAnalysis`,
  `IsOVF.gFrameCLM_eq_adjoint_comp_ovfAnalysis`, `ovfRangeProj`,
  `IsOVF.isStarProjection_ovfRangeProj`.

## Source correspondence

From `FACTORABLE.tex`:

- Definitions 1.1–1.2 and Equations (1)–(3):
  bridges between `IsHilbertFrame`, `IsGFrame`, and sequential SOT convergence.
- Definition 1.3, Equation (4), and Theorem 1.4: `l2BasisVec`, `ovfEmbed`, `ovfTensorEquivLp`,
  `HasSeqSOTSum`, `IsOVF`, `isOVF_iff_isGFrame`, and the four-part OVF structure theorem.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### 1. Tensor Coordinate Embeddings and Unitary Equivalence with `ℓ²(ι, H₀)` -/

section TensorCoordinates

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Standard orthonormal basis vector `eᵢ` in `lp (fun _ : ι ↦ 𝕜) 2`. -/
noncomputable def l2BasisVec {ι : Type*} (i : ι) : lp (fun _ : ι ↦ 𝕜) 2 := by
  classical exact lp.single 2 i (1 : 𝕜)

/-- Definitional equation for `l2BasisVec` when `[DecidableEq ι]` is in scope. -/
theorem l2BasisVec_eq_single {ι : Type*} [DecidableEq ι] (i : ι) :
    l2BasisVec 𝕜 i = lp.single 2 i (1 : 𝕜) := by
  ext j
  change @Pi.single ι (fun _ ↦ 𝕜) _ (Classical.decEq ι) i (1 : 𝕜) j =
    (lp.single 2 i (1 : 𝕜) : ∀ _, 𝕜) j
  rw [lp.coeFn_single]
  by_cases h : j = i
  · subst h; simp
  · rw [@Pi.single_eq_of_ne ι (fun _ ↦ 𝕜) _ (Classical.decEq ι) _ _ h, Pi.single_eq_of_ne h]

/-- Evaluation of `l2BasisVec 𝕜 i` at an arbitrary index `j`. -/
theorem l2BasisVec_apply {ι : Type*} [DecidableEq ι] (i j : ι) :
    (l2BasisVec 𝕜 i : ι → 𝕜) j = if j = i then 1 else 0 := by
  rw [l2BasisVec_eq_single, lp.single_apply, Pi.single_apply]

/-- Coordinate of `l2BasisVec 𝕜 i` at `i` is `1`. -/
@[simp, grind =] theorem l2BasisVec_apply_self {ι : Type*} (i : ι) :
    (l2BasisVec 𝕜 i : ι → 𝕜) i = 1 := by
  classical rw [l2BasisVec_apply]; simp

/-- Coordinate of `l2BasisVec 𝕜 i` at `j ≠ i` is `0`. -/
@[simp, grind =] theorem l2BasisVec_apply_ne {ι : Type*} {i j : ι} (hij : j ≠ i) :
    (l2BasisVec 𝕜 i : ι → 𝕜) j = 0 := by
  classical rw [l2BasisVec_apply]; simp [hij]

/-- Inner product with `l2BasisVec 𝕜 i` on the left extracts the `i`-th coordinate. -/
@[simp, grind =] theorem inner_l2BasisVec_left {ι : Type*} (i : ι) (a : lp (fun _ : ι ↦ 𝕜) 2) :
    ⟪l2BasisVec 𝕜 i, a⟫_𝕜 = a i := by
  classical rw [l2BasisVec_eq_single, lp.inner_single_left]; simp

/-- Inner product with `l2BasisVec 𝕜 i` on the right extracts the conjugate of the `i`-th
coordinate. -/
@[simp, grind =] theorem inner_l2BasisVec_right {ι : Type*} (i : ι) (a : lp (fun _ : ι ↦ 𝕜) 2) :
    ⟪a, l2BasisVec 𝕜 i⟫_𝕜 = star (a i) := by
  rw [← inner_conj_symm, inner_l2BasisVec_left, starRingEnd_apply]

/-- Norm of `l2BasisVec 𝕜 i` is `1`. -/
@[simp, grind =] theorem norm_l2BasisVec {ι : Type*} (i : ι) : ‖l2BasisVec 𝕜 i‖ = 1 := by
  classical rw [l2BasisVec_eq_single, lp.norm_single (by norm_num), norm_one]

/-- Orthonormality of the standard basis vectors `l2BasisVec 𝕜` in `lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem orthonormal_l2BasisVec {ι : Type*} :
    Orthonormal 𝕜 (l2BasisVec 𝕜 (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_l2BasisVec_left]
  by_cases h : j = i
  · subst h; simp
  · simp [Ne.symm h]

/-- Coordinate embedding `Lᵢ : H₀ →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀` sending
`h ↦ eᵢ ⊗̂ h`. -/
noncomputable def ovfEmbed {ι H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
    (i : ι) : H₀ →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ :=
  HilbertTensor.tmulRight 𝕜 (l2BasisVec 𝕜 i)

/-- Definitional equation for `ovfEmbed`. -/
theorem ovfEmbed_def {ι H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] (i : ι) :
    (ovfEmbed 𝕜 i : H₀ →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) =
      HilbertTensor.tmulRight 𝕜 (l2BasisVec 𝕜 i) := by rfl

/-- Evaluation of `ovfEmbed 𝕜 i` at `y` is `HilbertTensor.tmul 𝕜 (l2BasisVec 𝕜 i) y`. -/
@[simp, grind =] theorem ovfEmbed_apply {ι H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace 𝕜 H₀] (i : ι) (y : H₀) :
    ovfEmbed 𝕜 i y = HilbertTensor.tmul 𝕜 (l2BasisVec 𝕜 i) y := by
  rw [ovfEmbed_def, HilbertTensor.tmulRight_apply]

/-- Norm preservation `‖ovfEmbed 𝕜 i y‖ = ‖y‖`. -/
@[grind =] theorem norm_ovfEmbed_apply {ι H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace 𝕜 H₀] (i : ι) (y : H₀) : ‖ovfEmbed 𝕜 i y‖ = ‖y‖ := by
  rw [ovfEmbed_apply, HilbertTensor.norm_tmul, norm_l2BasisVec, one_mul]

/-- Each coordinate embedding `ovfEmbed 𝕜 i` is an isometry. -/
theorem isometry_ovfEmbed {ι H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
    (i : ι) : Isometry (ovfEmbed 𝕜 i : H₀ →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :=
  AddMonoidHomClass.isometry_of_norm (ovfEmbed 𝕜 i) (norm_ovfEmbed_apply 𝕜 i)

/-- Operator norm of `ovfEmbed 𝕜 i` is at most `1`. -/
theorem opNorm_ovfEmbed_le {ι H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
    (i : ι) : ‖(ovfEmbed 𝕜 i : H₀ →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp

/-- Inner product between two coordinate embeddings `ovfEmbed 𝕜 i x` and `ovfEmbed 𝕜 j y` with
explicit `[DecidableEq ι]`. -/
@[grind =] theorem inner_ovfEmbed_ite {ι H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace 𝕜 H₀] [DecidableEq ι] (i j : ι) (x y : H₀) :
    ⟪ovfEmbed 𝕜 i x, ovfEmbed 𝕜 j y⟫_𝕜 = if i = j then ⟪x, y⟫_𝕜 else 0 := by
  rw [ovfEmbed_apply, ovfEmbed_apply, HilbertTensor.inner_tmul, inner_l2BasisVec_left]
  by_cases h : j = i
  · subst h; simp
  · simp [Ne.symm h]

/-- Linear isometry version of `ovfEmbed 𝕜 i`. -/
noncomputable def ovfEmbedIsometry {ι H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace 𝕜 H₀] (i : ι) :
    H₀ →ₗᵢ[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ where
  toLinearMap := (ovfEmbed 𝕜 i).toLinearMap
  norm_map' := norm_ovfEmbed_apply 𝕜 i

@[simp, grind =] theorem ovfEmbedIsometry_apply {ι H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace 𝕜 H₀] (i : ι) (y : H₀) :
    ovfEmbedIsometry 𝕜 i y = ovfEmbed 𝕜 i y := by rfl

theorem toContinuousLinearMap_ovfEmbedIsometry {ι H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace 𝕜 H₀] (i : ι) :
    (ovfEmbedIsometry 𝕜 i).toContinuousLinearMap =
      (ovfEmbed 𝕜 i : H₀ →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) := by
  ext y; rfl

/-- Orthogonality of the family of linear isometries `ovfEmbedIsometry 𝕜`. -/
theorem orthogonalFamily_ovfEmbedIsometry {ι H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace 𝕜 H₀] :
    OrthogonalFamily 𝕜 (fun _ : ι ↦ H₀) (ovfEmbedIsometry 𝕜 (ι := ι) (H₀ := H₀)) := by
  classical
  intro i j hij x y
  simp only [ovfEmbedIsometry_apply]
  simpa [hij] using inner_ovfEmbed_ite 𝕜 i j x y

section CompleteFiber

variable {ι H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Adjoint of `ovfEmbed 𝕜 i` evaluated on a completed pure tensor `a ⊗̂ y` gives `(a i) • y`. -/
@[simp, grind =] theorem adjoint_ovfEmbed_tmul (i : ι) (a : lp (fun _ : ι ↦ 𝕜) 2) (y : H₀) :
    (ovfEmbed 𝕜 i).adjoint (HilbertTensor.tmul 𝕜 a y) = (a i) • y := by
  refine ext_inner_left 𝕜 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ovfEmbed_apply, HilbertTensor.inner_tmul,
    inner_l2BasisVec_left, inner_smul_right]

/-- Diagonal orthogonality relation `Lᵢ^* Lᵢ = I_{H₀}`. -/
@[simp, grind =] theorem adjoint_ovfEmbed_comp_ovfEmbed_self (i : ι) :
    (ovfEmbed 𝕜 i).adjoint.comp (ovfEmbed 𝕜 i) = ContinuousLinearMap.id 𝕜 H₀ := by
  ext y
  have h := adjoint_ovfEmbed_tmul 𝕜 i (l2BasisVec 𝕜 i) y
  simp only [l2BasisVec_apply_self, one_smul] at h
  rw [ContinuousLinearMap.comp_apply, ovfEmbed_apply, h, ContinuousLinearMap.id_apply]

/-- Off-diagonal orthogonality relation `Lᵢ^* Lⱼ = 0` for `i ≠ j`. -/
theorem adjoint_ovfEmbed_comp_ovfEmbed_of_ne {i j : ι} (hij : i ≠ j) :
    (ovfEmbed 𝕜 i (H₀ := H₀)).adjoint.comp (ovfEmbed 𝕜 j) = 0 := by
  ext y
  have h := adjoint_ovfEmbed_tmul 𝕜 i (l2BasisVec 𝕜 j) y
  rw [l2BasisVec_apply_ne 𝕜 hij, zero_smul] at h
  rw [ContinuousLinearMap.comp_apply, ovfEmbed_apply, h, zero_apply]

/-- Kronecker-delta orthogonality relation `Lᵢ^* Lⱼ = δ_{i,j} I_{H₀}`. -/
@[simp, grind =] theorem adjoint_ovfEmbed_comp_ovfEmbed [DecidableEq ι] (i j : ι) :
    (ovfEmbed 𝕜 i (H₀ := H₀)).adjoint.comp (ovfEmbed 𝕜 j) =
      if i = j then ContinuousLinearMap.id 𝕜 H₀ else 0 := by
  split_ifs with h
  · subst h; exact adjoint_ovfEmbed_comp_ovfEmbed_self 𝕜 i
  · exact adjoint_ovfEmbed_comp_ovfEmbed_of_ne 𝕜 h

/-- `HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀` is a Hilbert sum of copies of `H₀` via
`ovfEmbedIsometry 𝕜`. -/
theorem isHilbertSum_ovfEmbedIsometry :
    IsHilbertSum 𝕜 (fun _ : ι ↦ H₀) (ovfEmbedIsometry 𝕜 (ι := ι) (H₀ := H₀)) := by
  refine IsHilbertSum.mk (orthogonalFamily_ovfEmbedIsometry 𝕜) ?_
  let S : Submodule 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :=
    (⨆ i : ι, LinearMap.range (ovfEmbedIsometry 𝕜 i).toLinearMap).topologicalClosure
  have hpure : ∀ (a : lp (fun _ : ι ↦ 𝕜) 2) (y : H₀), HilbertTensor.tmul 𝕜 a y ∈ S := by
    intro a y
    classical
    have ha : HasSum (fun i : ι ↦ lp.single 2 i (a i)) a :=
      lp.hasSum_single (E := fun _ : ι ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top a
    have htmul : HasSum (fun i : ι ↦ (HilbertTensor.tmulLeft 𝕜 y) (lp.single 2 i (a i)))
        (HilbertTensor.tmul 𝕜 a y) := by
      simpa [HilbertTensor.tmulLeft_apply] using (HilbertTensor.tmulLeft 𝕜 y).hasSum ha
    refine mem_closure_of_tendsto htmul (Eventually.of_forall fun s ↦ ?_)
    rw [SetLike.mem_coe]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨a i • y, ?_⟩
    change ovfEmbed 𝕜 i (a i • y) = HilbertTensor.tmulLeft 𝕜 y (lp.single 2 i (a i))
    rw [ovfEmbed_apply, HilbertTensor.tmulLeft_apply, HilbertTensor.tmul_smul,
      ← HilbertTensor.smul_tmul', l2BasisVec_eq_single, ← lp.single_smul, smul_eq_mul, mul_one]
  have hspan : Submodule.span 𝕜
      {z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ |
        ∃ (a : lp (fun _ : ι ↦ 𝕜) 2) (y : H₀), HilbertTensor.tmul 𝕜 a y = z} ≤ S :=
    Submodule.span_le.mpr fun z ⟨a, y, hz⟩ ↦ hz ▸ hpure a y
  have hclosure : (Submodule.span 𝕜
      {z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ |
        ∃ (a : lp (fun _ : ι ↦ 𝕜) 2) (y : H₀), HilbertTensor.tmul 𝕜 a y = z}).topologicalClosure ≤
      S := Submodule.topologicalClosure_minimal _ hspan (Submodule.isClosed_topologicalClosure _)
  rw [HilbertTensor.topologicalClosure_span_tmul] at hclosure
  exact hclosure

variable (ι H₀) in
/-- Canonical unitary equivalence
`HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ H₀) 2`. -/
noncomputable def ovfTensorEquivLp :
    HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ H₀) 2 :=
  (isHilbertSum_ovfEmbedIsometry 𝕜).linearIsometryEquiv

/-- Action of `(ovfTensorEquivLp 𝕜 ι H₀).symm` on `lp.single 2 i y` is `ovfEmbed 𝕜 i y`. -/
@[simp, grind =] theorem ovfTensorEquivLp_symm_single [DecidableEq ι] (i : ι) (y : H₀) :
    (ovfTensorEquivLp 𝕜 ι H₀).symm (lp.single 2 i y) = ovfEmbed 𝕜 i y := by
  simp [ovfTensorEquivLp]

/-- Coordinate formula `(ovfTensorEquivLp 𝕜 ι H₀ z : ∀ i, H₀) i = (ovfEmbed 𝕜 i).adjoint z`. -/
@[simp, grind =] theorem ovfTensorEquivLp_apply (z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)
    (i : ι) : (ovfTensorEquivLp 𝕜 ι H₀ z : ∀ _, H₀) i = (ovfEmbed 𝕜 i).adjoint z := by
  classical
  refine ext_inner_right 𝕜 fun y ↦ ?_
  calc ⟪(ovfTensorEquivLp 𝕜 ι H₀ z : ∀ _, H₀) i, y⟫_𝕜
      = ⟪ovfTensorEquivLp 𝕜 ι H₀ z, lp.single 2 i y⟫_𝕜 :=
        (lp.inner_single_right (𝕜 := 𝕜) i y (ovfTensorEquivLp 𝕜 ι H₀ z)).symm
    _ = ⟪z, (ovfTensorEquivLp 𝕜 ι H₀).symm (lp.single 2 i y)⟫_𝕜 := by
      simpa using ((ovfTensorEquivLp 𝕜 ι H₀).symm.inner_map_map
        (ovfTensorEquivLp 𝕜 ι H₀ z) (lp.single 2 i y)).symm
    _ = ⟪z, ovfEmbed 𝕜 i y⟫_𝕜 := by rw [ovfTensorEquivLp_symm_single]
    _ = ⟪(ovfEmbed 𝕜 i).adjoint z, y⟫_𝕜 :=
      (ContinuousLinearMap.adjoint_inner_left (ovfEmbed 𝕜 i) y z).symm

/-- Action of `ovfTensorEquivLp 𝕜 ι H₀` on `ovfEmbed 𝕜 i y` is `lp.single 2 i y`. -/
@[grind =] theorem ovfTensorEquivLp_ovfEmbed [DecidableEq ι] (i : ι) (y : H₀) :
    ovfTensorEquivLp 𝕜 ι H₀ (ovfEmbed 𝕜 i y) = lp.single 2 i y := by
  rw [← ovfTensorEquivLp_symm_single 𝕜 i y, LinearIsometryEquiv.apply_symm_apply]

/-- Unconditional expansion `HasSum (fun i ↦ ovfEmbed 𝕜 i ((ovfEmbed 𝕜 i).adjoint z)) z`
(i.e. `∑ Lᵢ Lᵢ^* = I` in SOT). -/
theorem hasSum_ovfEmbed_adjoint (z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :
    HasSum (fun i : ι ↦ ovfEmbed 𝕜 i ((ovfEmbed 𝕜 i).adjoint z)) z := by
  have h := (isHilbertSum_ovfEmbedIsometry 𝕜 (ι := ι) (H₀ := H₀)).hasSum_linearIsometryEquiv_symm
    (ovfTensorEquivLp 𝕜 ι H₀ z)
  simp only [ovfTensorEquivLp_apply, ovfEmbedIsometry_apply] at h
  change HasSum (fun i : ι ↦ ovfEmbed 𝕜 i ((ovfEmbed 𝕜 i).adjoint z))
    ((ovfTensorEquivLp 𝕜 ι H₀).symm (ovfTensorEquivLp 𝕜 ι H₀ z)) at h
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

/-- Squared-norm Parseval identity `HasSum (fun i ↦ ‖(ovfEmbed 𝕜 i).adjoint z‖ ^ 2) (‖z‖ ^ 2)`. -/
theorem hasSum_norm_adjoint_ovfEmbed_sq (z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :
    HasSum (fun i : ι ↦ ‖(ovfEmbed 𝕜 i).adjoint z‖ ^ 2) (‖z‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (ovfTensorEquivLp 𝕜 ι H₀ z)
  rw [h2, (ovfTensorEquivLp 𝕜 ι H₀).norm_map z] at hn
  simpa [Real.rpow_two, ovfTensorEquivLp_apply] using hn

/-- Summability of `i ↦ ‖(ovfEmbed 𝕜 i).adjoint z‖ ^ 2`. -/
theorem summable_norm_adjoint_ovfEmbed_sq (z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :
    Summable (fun i : ι ↦ ‖(ovfEmbed 𝕜 i).adjoint z‖ ^ 2) :=
  (hasSum_norm_adjoint_ovfEmbed_sq 𝕜 z).summable

/-- Tsum identity `∑' i, ‖(ovfEmbed 𝕜 i).adjoint z‖ ^ 2 = ‖z‖ ^ 2`. -/
theorem tsum_norm_adjoint_ovfEmbed_sq (z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :
    (∑' i : ι, ‖(ovfEmbed 𝕜 i).adjoint z‖ ^ 2) = ‖z‖ ^ 2 :=
  (hasSum_norm_adjoint_ovfEmbed_sq 𝕜 z).tsum_eq

/-- Sequential SOT convergence `∑_{n < m} Lₙ Lₙ^* z → z` on `ι = ℕ`. -/
theorem tendsto_sum_range_ovfEmbed_adjoint
    (z : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀) :
    Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n ((ovfEmbed 𝕜 n).adjoint z))
      atTop (𝓝 z) :=
  (hasSum_ovfEmbed_adjoint 𝕜 z).tendsto_sum_nat

end CompleteFiber

end TensorCoordinates

/-! ### 2. Sequential SOT Convergence, OVFs, and Factorable Analysis Operator -/

section SeqSOTAndOVF

variable {𝕜 H H₀ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]

/-- Sequential strong-operator-topology (SOT) convergence of a series `∑_{n=0}^∞ Tₙ` to `S`:
for every `x`, the partial sums `∑ n ∈ Finset.range m, T n x` converge to `S x`. -/
def HasSeqSOTSum {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : ℕ → E →L[𝕜] F) (S : E →L[𝕜] F) : Prop :=
  ∀ x : E, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, T n x) atTop (𝓝 (S x))

/-- Definitional equation for `HasSeqSOTSum`. -/
theorem hasSeqSOTSum_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : ℕ → E →L[𝕜] F) (S : E →L[𝕜] F) :
    HasSeqSOTSum T S =
      ∀ x : E, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, T n x) atTop (𝓝 (S x)) := by rfl

/-- Characterization of `HasSeqSOTSum`. -/
@[simp, grind =] theorem hasSeqSOTSum_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T : ℕ → E →L[𝕜] F} {S : E →L[𝕜] F} :
    HasSeqSOTSum T S ↔
      ∀ x : E, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, T n x) atTop (𝓝 (S x)) := by rfl

/-- Uniqueness of sequential SOT limits. -/
theorem HasSeqSOTSum.unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T : ℕ → E →L[𝕜] F} {S₁ S₂ : E →L[𝕜] F}
    (h₁ : HasSeqSOTSum T S₁) (h₂ : HasSeqSOTSum T S₂) : S₁ = S₂ := by
  ext x; exact tendsto_nhds_unique (h₁ x) (h₂ x)

/-- Left composition preserves `HasSeqSOTSum`. -/
theorem HasSeqSOTSum.comp_left {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {T : ℕ → E →L[𝕜] F} {S : E →L[𝕜] F} (R : F →L[𝕜] G) (h : HasSeqSOTSum T S) :
    HasSeqSOTSum (fun n ↦ R.comp (T n)) (R.comp S) := fun x ↦ by
  have hlim := (R.continuous.tendsto (S x)).comp (h x)
  simpa only [Function.comp_def, map_sum, ContinuousLinearMap.comp_apply] using hlim

/-- Right composition preserves `HasSeqSOTSum`. -/
theorem HasSeqSOTSum.comp_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {T : ℕ → E →L[𝕜] F} {S : E →L[𝕜] F} (R : G →L[𝕜] E) (h : HasSeqSOTSum T S) :
    HasSeqSOTSum (fun n ↦ (T n).comp R) (S.comp R) := fun y ↦ h (R y)

/-- A sequential operator-valued frame (OVF) is a sequence `A : ℕ → H →L[𝕜] H₀` such that
`∑_{n=0}^∞ Aₙ^* Aₙ` converges sequentially in SOT to a bounded invertible operator `S`. -/
def IsOVF [CompleteSpace H] [CompleteSpace H₀] (A : ℕ → H →L[𝕜] H₀) : Prop :=
  ∃ S : H →L[𝕜] H, IsUnit S ∧ HasSeqSOTSum (fun n ↦ (A n).adjoint.comp (A n)) S

/-- Definitional equation for `IsOVF`. -/
theorem isOVF_def [CompleteSpace H] [CompleteSpace H₀] (A : ℕ → H →L[𝕜] H₀) :
    IsOVF A = ∃ S : H →L[𝕜] H, IsUnit S ∧ HasSeqSOTSum (fun n ↦ (A n).adjoint.comp (A n)) S := by
  rfl

/-- Characterization of `IsOVF`. -/
@[simp, grind =] theorem isOVF_iff [CompleteSpace H] [CompleteSpace H₀] {A : ℕ → H →L[𝕜] H₀} :
    IsOVF A ↔ ∃ S : H →L[𝕜] H, IsUnit S ∧ HasSeqSOTSum (fun n ↦ (A n).adjoint.comp (A n)) S := by
  rfl

end SeqSOTAndOVF

section FactorableOperators

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]

/-- The bounded linear OVF analysis operator
`θ_A : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀`, defined via `ovfTensorEquivLp` and
`gAnalysisCLM A` (vanishing when `¬ IsGBessel A`). -/
noncomputable def ovfAnalysis [CompleteSpace H₀] (A : ι → H →L[𝕜] H₀) :
    H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ :=
  (ovfTensorEquivLp 𝕜 ι H₀).symm.toLinearIsometry.toContinuousLinearMap.comp (gAnalysisCLM A)

/-- Definitional equation for `ovfAnalysis`. -/
theorem ovfAnalysis_def [CompleteSpace H₀] (A : ι → H →L[𝕜] H₀) :
    ovfAnalysis A =
      (ovfTensorEquivLp 𝕜 ι H₀).symm.toLinearIsometry.toContinuousLinearMap.comp
        (gAnalysisCLM A) := by rfl

/-- When `A` is not a g-Bessel family, `ovfAnalysis A = 0`. -/
theorem ovfAnalysis_of_not_isGBessel [CompleteSpace H₀] {A : ι → H →L[𝕜] H₀}
    (hA : ¬ IsGBessel A) : ovfAnalysis A = 0 := by
  rw [ovfAnalysis_def, gAnalysisCLM_of_not_isGBessel hA, ContinuousLinearMap.comp_zero]

section CompleteFiberOnly

variable [CompleteSpace H₀]

/-- Composition of `(ovfEmbed 𝕜 i).adjoint` with `ovfAnalysis A` recovers `A i` when
`IsGBessel A`. -/
@[grind =] theorem adjoint_ovfEmbed_comp_ovfAnalysis {A : ι → H →L[𝕜] H₀} (hA : IsGBessel A)
    (i : ι) : (ovfEmbed 𝕜 i).adjoint.comp (ovfAnalysis A) = A i := by
  ext h
  rw [ContinuousLinearMap.comp_apply, ovfAnalysis_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  change (ovfEmbed 𝕜 i).adjoint ((ovfTensorEquivLp 𝕜 ι H₀).symm (gAnalysisCLM A h)) = A i h
  have h1 := ovfTensorEquivLp_apply 𝕜 ((ovfTensorEquivLp 𝕜 ι H₀).symm (gAnalysisCLM A h)) i
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  rw [← h1, gAnalysisCLM_apply hA]

/-- Pointwise evaluation `(ovfEmbed 𝕜 i).adjoint (ovfAnalysis A h) = A i h` under `IsGBessel A`. -/
theorem adjoint_ovfEmbed_ovfAnalysis_apply {A : ι → H →L[𝕜] H₀} (hA : IsGBessel A) (i : ι)
    (h : H) : (ovfEmbed 𝕜 i).adjoint (ovfAnalysis A h) = A i h :=
  DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfAnalysis hA i) h

/-- Unconditional series expansion `HasSum (fun i ↦ ovfEmbed 𝕜 i (A i h)) (ovfAnalysis A h)` for
any g-Bessel family `A`. -/
theorem hasSum_ovfAnalysis {A : ι → H →L[𝕜] H₀} (hA : IsGBessel A) (h : H) :
    HasSum (fun i ↦ ovfEmbed 𝕜 i (A i h)) (ovfAnalysis A h) := by
  have hs := hasSum_ovfEmbed_adjoint 𝕜 (ovfAnalysis A h)
  simpa [adjoint_ovfEmbed_ovfAnalysis_apply hA] using hs

/-- Sequential SOT expansion of `ovfAnalysis A` on `ι = ℕ` under `IsGBessel A`. -/
theorem tendsto_sum_range_ovfAnalysis {A : ℕ → H →L[𝕜] H₀} (hA : IsGBessel A) (h : H) :
    Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h))
      atTop (𝓝 (ovfAnalysis A h)) :=
  (hasSum_ovfAnalysis hA h).tendsto_sum_nat

private lemma isGBessel_of_hasSum_ovfEmbed {A : ι → H →L[𝕜] H₀}
    {θ : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀}
    (hθ : ∀ h : H, HasSum (fun i ↦ ovfEmbed 𝕜 i (A i h)) (θ h)) :
    IsGBessel A := by
  rw [isGBessel_iff]
  refine ⟨‖θ‖ ^ 2, isGBesselWithBound_iff.mpr ⟨sq_nonneg ‖θ‖, fun h ↦ ?_⟩⟩
  have hsum : HasSum (fun i ↦ ‖(ovfEmbed 𝕜 i).adjoint (θ h)‖ ^ 2) (‖θ h‖ ^ 2) :=
    hasSum_norm_adjoint_ovfEmbed_sq 𝕜 (θ h)
  have hcoord : ∀ i : ι, (ovfEmbed 𝕜 i).adjoint (θ h) = A i h := fun i ↦ by
    classical
    have hs := (ovfEmbed 𝕜 i).adjoint.hasSum (hθ h)
    have hterm : (fun j ↦ (ovfEmbed 𝕜 i).adjoint (ovfEmbed 𝕜 j (A j h))) =
        (fun j ↦ if j = i then A i h else 0) := by
      funext j
      by_cases hj : j = i
      · subst hj
        have h1 := DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfEmbed_self 𝕜 j) (A j h)
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
        rw [h1, ite_eq_left_iff.mpr fun hneq ↦ (hneq rfl).elim]
      · have h0 := DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfEmbed_of_ne 𝕜 (Ne.symm hj))
          (A j h)
        rw [ContinuousLinearMap.comp_apply, zero_apply] at h0
        rw [h0, ite_eq_right_iff.mpr fun hjeq ↦ (hj hjeq).elim]
    rw [hterm] at hs
    exact hs.unique (hasSum_ite_eq i (A i h))
  simp_rw [hcoord] at hsum
  have hle : (∑' i, ‖A i h‖ ^ 2) ≤ ‖θ‖ ^ 2 * ‖h‖ ^ 2 := by
    rw [hsum.tsum_eq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (θ.le_opNorm h) 2).trans_eq (mul_pow ‖θ‖ ‖h‖ 2)
  exact ⟨hsum.summable, hle⟩

/-- Uniqueness of a bounded linear operator represented unconditionally by `∑' i, Lᵢ Aᵢ h`. -/
theorem eq_ovfAnalysis_of_hasSum {A : ι → H →L[𝕜] H₀}
    {θ : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀}
    (hθ : ∀ h : H, HasSum (fun i ↦ ovfEmbed 𝕜 i (A i h)) (θ h)) :
    θ = ovfAnalysis A := by
  have hBess := isGBessel_of_hasSum_ovfEmbed hθ
  ext h
  exact (hθ h).unique (hasSum_ovfAnalysis hBess h)

omit [CompleteSpace H₀] in
private lemma isGBessel_of_tendsto_sum_range_ovfEmbed {A : ℕ → H →L[𝕜] H₀}
    {θ : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀}
    (hθ : ∀ h : H, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h))
      atTop (𝓝 (θ h))) :
    IsGBessel A := by
  rw [isGBessel_iff]
  refine ⟨‖θ‖ ^ 2, isGBesselWithBound_iff.mpr ⟨sq_nonneg ‖θ‖, fun h ↦ ?_⟩⟩
  have hbound : ∀ m : ℕ, ∑ n ∈ Finset.range m, ‖A n h‖ ^ 2 ≤ ‖θ‖ ^ 2 * ‖h‖ ^ 2 := fun m ↦ by
    have hsum_norm : ‖∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h)‖ ^ 2 =
        ∑ n ∈ Finset.range m, ‖A n h‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
      simp_rw [inner_sum, inner_ovfEmbed_ite]
      have hdiag : ∀ n ∈ Finset.range m,
          ∑ k ∈ Finset.range m, (if n = k then ⟪A n h, A k h⟫_𝕜 else 0) =
            ⟪A n h, A n h⟫_𝕜 := fun n hn ↦ by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [Ne.symm hkn]
        · intro hni; exact (hni hn).elim
      rw [Finset.sum_congr rfl hdiag, map_sum]
      simp_rw [inner_self_eq_norm_sq]
    have hle_partial : ∑ n ∈ Finset.range m, ‖A n h‖ ^ 2 ≤ ‖θ h‖ ^ 2 := by
      have horth : ∀ n ∈ Finset.range m,
          ⟪ovfEmbed 𝕜 n (A n h), θ h - ∑ k ∈ Finset.range m, ovfEmbed 𝕜 k (A k h)⟫_𝕜 = 0 := by
        intro n hn
        have hlim : Tendsto (fun M : ℕ ↦
            ⟪ovfEmbed 𝕜 n (A n h),
              (∑ k ∈ Finset.range M, ovfEmbed 𝕜 k (A k h)) -
                ∑ k ∈ Finset.range m, ovfEmbed 𝕜 k (A k h)⟫_𝕜)
            atTop (𝓝 ⟪ovfEmbed 𝕜 n (A n h),
              θ h - ∑ k ∈ Finset.range m, ovfEmbed 𝕜 k (A k h)⟫_𝕜) :=
          ((continuous_const.inner continuous_id).continuousAt.tendsto.comp
            ((hθ h).sub tendsto_const_nhds))
        have hev : ∀ᶠ M in atTop,
            0 = ⟪ovfEmbed 𝕜 n (A n h),
              (∑ k ∈ Finset.range M, ovfEmbed 𝕜 k (A k h)) -
                ∑ k ∈ Finset.range m, ovfEmbed 𝕜 k (A k h)⟫_𝕜 := by
          rw [eventually_atTop]
          refine ⟨m, fun M hmM ↦ ?_⟩
          rw [eq_comm, inner_sub_right, inner_sum, inner_sum, sub_eq_zero]
          have hnm : n < m := Finset.mem_range.mp hn
          have hnM : n < M := lt_of_lt_of_le hnm hmM
          rw [Finset.sum_eq_single n
            (fun k _ hkn ↦ by rw [inner_ovfEmbed_ite, ite_eq_right_iff.mpr fun heq ↦
              (hkn heq.symm).elim])
            (fun hni ↦ (hni (Finset.mem_range.mpr hnM)).elim),
            Finset.sum_eq_single n
            (fun k _ hkn ↦ by rw [inner_ovfEmbed_ite, ite_eq_right_iff.mpr fun heq ↦
              (hkn heq.symm).elim])
            (fun hni ↦ (hni hn).elim)]
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)
      have hpyth : ‖θ h‖ ^ 2 =
          ‖∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h)‖ ^ 2 +
            ‖θ h - ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h)‖ ^ 2 := by
        set u := ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h)
        set v := θ h - u
        have huv : θ h = u + v := by simp [v]
        have horth_uv : ⟪u, v⟫_𝕜 = 0 := by
          rw [show u = ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h) from rfl, sum_inner]
          exact Finset.sum_eq_zero fun n hn ↦ horth n hn
        rw [huv, ← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_add_left, inner_add_right,
          inner_add_right, horth_uv, show ⟪v, u⟫_𝕜 = 0 by
            rw [← inner_conj_symm, horth_uv, map_zero],
          add_zero, zero_add, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
      linarith [hsum_norm, hpyth, sq_nonneg ‖θ h - ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h)‖]
    exact hle_partial.trans
      ((pow_le_pow_left₀ (norm_nonneg _) (θ.le_opNorm h) 2).trans_eq (mul_pow ‖θ‖ ‖h‖ 2))
  have hfin : ∀ F : Finset ℕ, ∑ n ∈ F, ‖A n h‖ ^ 2 ≤ ‖θ‖ ^ 2 * ‖h‖ ^ 2 := fun F ↦ by
    obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range F
    exact (Finset.sum_le_sum_of_subset_of_nonneg hm fun _ _ _ ↦ sq_nonneg _).trans (hbound m)
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Uniqueness of a bounded linear operator represented sequentially by `∑_{n=0}^∞ Lₙ Aₙ h`. -/
theorem eq_ovfAnalysis_of_tendsto_sum_range {A : ℕ → H →L[𝕜] H₀}
    {θ : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀}
    (hθ : ∀ h : H, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h))
      atTop (𝓝 (θ h))) :
    θ = ovfAnalysis A := by
  have hBess := isGBessel_of_tendsto_sum_range_ovfEmbed hθ
  ext h
  exact tendsto_nhds_unique (hθ h) (tendsto_sum_range_ovfAnalysis hBess h)

/-- Existence of a bounded linear operator represented unconditionally by `∑' i, Lᵢ Aᵢ h` is
equivalent to `IsGBessel A`. -/
theorem exists_hasSum_ovfEmbed_iff_isGBessel {A : ι → H →L[𝕜] H₀} :
    (∃ θ : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀,
      ∀ h : H, HasSum (fun i ↦ ovfEmbed 𝕜 i (A i h)) (θ h)) ↔ IsGBessel A :=
  ⟨fun ⟨_, hθ⟩ ↦ isGBessel_of_hasSum_ovfEmbed hθ, fun hA ↦ ⟨ovfAnalysis A, hasSum_ovfAnalysis hA⟩⟩

/-- Existence of a bounded linear operator represented sequentially by `∑_{n=0}^∞ Lₙ Aₙ h` on `ℕ`
is equivalent to `IsGBessel A`. -/
theorem exists_tendsto_sum_range_ovfEmbed_iff_isGBessel {A : ℕ → H →L[𝕜] H₀} :
    (∃ θ : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ∀ h : H, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h))
        atTop (𝓝 (θ h))) ↔ IsGBessel A :=
  ⟨fun ⟨_, hθ⟩ ↦ isGBessel_of_tendsto_sum_range_ovfEmbed hθ,
   fun hA ↦ ⟨ovfAnalysis A, tendsto_sum_range_ovfAnalysis hA⟩⟩

/-- Norm squared identity `‖ovfAnalysis A h‖ ^ 2 = ∑' i, ‖A i h‖ ^ 2` for a g-Bessel family. -/
theorem norm_ovfAnalysis_apply_sq {A : ι → H →L[𝕜] H₀} (hA : IsGBessel A) (h : H) :
    ‖ovfAnalysis A h‖ ^ 2 = ∑' i, ‖A i h‖ ^ 2 := by
  rw [ovfAnalysis_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map,
    norm_gAnalysisCLM_apply_sq hA]

/-- Functoriality of `ovfAnalysis` under right composition `i ↦ (A i).comp R`. -/
theorem ovfAnalysis_comp {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    {A : ι → H →L[𝕜] H₀} (hA : IsGBessel A) (R : H' →L[𝕜] H) :
    IsGBessel (fun i ↦ (A i).comp R) ∧
      ovfAnalysis (fun i ↦ (A i).comp R) = (ovfAnalysis A).comp R := by
  obtain ⟨B, hB⟩ := isGBessel_iff.mp hA
  have hBess : IsGBessel (fun i ↦ (A i).comp R) := by
    rw [isGBessel_iff]
    refine ⟨B * ‖R‖ ^ 2, isGBesselWithBound_iff.mpr
      ⟨mul_nonneg hB.nonneg (sq_nonneg ‖R‖), fun h' ↦ ?_⟩⟩
    refine ⟨hB.summable (R h'), ?_⟩
    have h1 : (∑' i, ‖((A i).comp R) h'‖ ^ 2) ≤ B * ‖R h'‖ ^ 2 := hB.tsum_le (R h')
    have h2 : B * ‖R h'‖ ^ 2 ≤ (B * ‖R‖ ^ 2) * ‖h'‖ ^ 2 := by
      have hn : ‖R h'‖ ^ 2 ≤ (‖R‖ * ‖h'‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm h') 2
      rw [mul_pow] at hn
      nlinarith [hB.nonneg]
    exact h1.trans h2
  refine ⟨hBess, ?_⟩
  ext h'
  have hs1 : HasSum (fun i ↦ ovfEmbed 𝕜 i (((A i).comp R) h')) (((ovfAnalysis A).comp R) h') := by
    simpa [ContinuousLinearMap.comp_apply] using hasSum_ovfAnalysis hA (R h')
  have hs2 := hasSum_ovfAnalysis hBess h'
  exact hs2.unique hs1

/-- If `∀ i, A i = (ovfEmbed 𝕜 i).adjoint.comp U` for some bounded linear `U`, then `IsGBessel A`
and `ovfAnalysis A = U`. -/
theorem isGBessel_of_eq_adjoint_ovfEmbed_comp {A : ι → H →L[𝕜] H₀}
    {U : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀}
    (hU : ∀ i : ι, A i = (ovfEmbed 𝕜 i).adjoint.comp U) :
    IsGBessel A ∧ ovfAnalysis A = U := by
  have hsum : ∀ h : H, HasSum (fun i ↦ ovfEmbed 𝕜 i (A i h)) (U h) := fun h ↦ by
    have hs := hasSum_ovfEmbed_adjoint 𝕜 (U h)
    simpa [hU] using hs
  exact ⟨isGBessel_of_hasSum_ovfEmbed hsum, (eq_ovfAnalysis_of_hasSum hsum).symm⟩

section CompleteDomain

variable [CompleteSpace H]

/-- Adjoint of `ovfAnalysis` evaluated on a coordinate embedding `ovfEmbed 𝕜 i y` equals
`(A i).adjoint y` when `IsGBessel A`. -/
@[grind =] theorem adjoint_ovfAnalysis_ovfEmbed {A : ι → H →L[𝕜] H₀} (hA : IsGBessel A)
    (i : ι) (y : H₀) : (ovfAnalysis A).adjoint (ovfEmbed 𝕜 i y) = (A i).adjoint y := by
  refine ext_inner_right 𝕜 fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_ovfEmbed_ovfAnalysis_apply hA]

/-- Composition `(ovfAnalysis A).adjoint.comp (ovfEmbed 𝕜 i)` equals `(A i).adjoint`. -/
@[grind =] theorem adjoint_ovfAnalysis_comp_ovfEmbed {A : ι → H →L[𝕜] H₀} (hA : IsGBessel A)
    (i : ι) : (ovfAnalysis A).adjoint.comp (ovfEmbed 𝕜 i) = (A i).adjoint := by
  ext y
  exact adjoint_ovfAnalysis_ovfEmbed hA i y

/-- Unconditional series expansion of `(ovfAnalysis Ψ).adjoint z` for a g-Bessel family `Ψ`. -/
theorem hasSum_adjoint_ovfAnalysis {Ψ : ι → H →L[𝕜] H₀} (hΨ : IsGBessel Ψ)
    (z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :
    HasSum (fun i : ι ↦ (Ψ i).adjoint ((ovfEmbed 𝕜 i).adjoint z))
      ((ovfAnalysis Ψ).adjoint z) := by
  have hs := (ovfAnalysis Ψ).adjoint.hasSum (hasSum_ovfEmbed_adjoint 𝕜 z)
  have hterm : (fun i ↦ (ovfAnalysis Ψ).adjoint (ovfEmbed 𝕜 i ((ovfEmbed 𝕜 i).adjoint z))) =
      (fun i ↦ (Ψ i).adjoint ((ovfEmbed 𝕜 i).adjoint z)) := by
    funext i
    exact adjoint_ovfAnalysis_ovfEmbed hΨ i _
  rwa [hterm] at hs

/-- Sequential SOT expansion of `(ovfAnalysis Ψ).adjoint z` on `ι = ℕ` under `IsGBessel Ψ`. -/
theorem tendsto_sum_range_adjoint_ovfAnalysis {Ψ : ℕ → H →L[𝕜] H₀} (hΨ : IsGBessel Ψ)
    (z : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀) :
    Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (Ψ n).adjoint ((ovfEmbed 𝕜 n).adjoint z))
      atTop (𝓝 ((ovfAnalysis Ψ).adjoint z)) :=
  (hasSum_adjoint_ovfAnalysis hΨ z).tendsto_sum_nat

/-- Relation between `(ovfAnalysis Ψ).adjoint` and `gSynthesisCLM Ψ`. -/
theorem adjoint_ovfAnalysis_eq_gSynthesisCLM_comp (Ψ : ι → H →L[𝕜] H₀) :
    (ovfAnalysis Ψ).adjoint =
      (gSynthesisCLM Ψ).comp
        (ovfTensorEquivLp 𝕜 ι H₀).toLinearIsometry.toContinuousLinearMap := by
  rw [ovfAnalysis_def, ContinuousLinearMap.adjoint_comp, ← gSynthesisCLM_def]
  congr 1
  rw [LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]

end CompleteDomain

end CompleteFiberOnly

end FactorableOperators

/-! ### 3. Section 1: Bridges Between Hilbert Frames, G-Frames, and Sequential OVFs -/

section SectionOneBridges

variable {𝕜 H H₀ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Equivalence between classical Hilbert frames (`∃ a b, IsHilbertFrame 𝕜 τ a b`) and sequential
SOT convergence of `∑ ⟪τ n, h⟫ τ n` to a positive invertible operator `S`. -/
theorem exists_isHilbertFrame_nat_iff_exists_isPositive_isUnit {τ : ℕ → H} :
    (∃ a b : ℝ, IsHilbertFrame 𝕜 τ a b) ↔
      ∃ S : H →L[𝕜] H, S.IsPositive ∧ IsUnit S ∧
        ∀ h : H, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ⟪τ n, h⟫_𝕜 • τ n)
          atTop (𝓝 (S h)) := by
  refine ⟨fun ⟨a, b, hτ⟩ ↦ ?_, fun ⟨S, _, huS, hS⟩ ↦ ?_⟩
  · have hg : IsGFrame (scalarGFamily 𝕜 τ) :=
      isGFrame_scalarGFamily_iff.mpr ⟨a, b, hτ⟩
    refine ⟨gFrameCLM (scalarGFamily 𝕜 τ), isPositive_gFrameCLM _,
      isGFrame_iff_isUnit_gFrameCLM.mp hg, fun h ↦ ?_⟩
    have hs := (hasSum_gFrameCLM hg.isGBessel h).tendsto_sum_nat
    simpa [scalarGFamily_apply, adjoint_scalarGFamily_apply] using hs
  · have hsum_b : ∀ h : H,
        Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ‖⟪τ n, h⟫_𝕜‖ ^ 2)
          atTop (𝓝 (RCLike.re ⟪S h, h⟫_𝕜)) := fun h ↦ by
      have hre : ∀ m : ℕ,
          ∑ n ∈ Finset.range m, ‖⟪τ n, h⟫_𝕜‖ ^ 2 =
            RCLike.re ⟪∑ n ∈ Finset.range m, ⟪τ n, h⟫_𝕜 • τ n, h⟫_𝕜 := fun m ↦ by
        simp_rw [sum_inner, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow,
          map_sum, RCLike.ofReal_re]
      simp_rw [hre]
      exact (RCLike.continuous_re.continuousAt.tendsto.comp
        ((continuous_id.inner continuous_const).continuousAt.tendsto.comp (hS h)))
    have hBess : IsBesselFamily 𝕜 τ ‖S‖ := by
      refine isBesselFamily_iff.mpr ⟨norm_nonneg S, fun h ↦ ?_⟩
      have hbound : ∀ m : ℕ, ∑ n ∈ Finset.range m, ‖⟪τ n, h⟫_𝕜‖ ^ 2 ≤ ‖S‖ * ‖h‖ ^ 2 := fun m ↦ by
        have hle : ∑ n ∈ Finset.range m, ‖⟪τ n, h⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪S h, h⟫_𝕜 := by
          have hmono : Monotone (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ‖⟪τ n, h⟫_𝕜‖ ^ 2) :=
            fun i j hij ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
              fun _ _ _ ↦ sq_nonneg _
          exact hmono.ge_of_tendsto (hsum_b h) m
        have hcs : RCLike.re ⟪S h, h⟫_𝕜 ≤ ‖S‖ * ‖h‖ ^ 2 := by
          calc RCLike.re ⟪S h, h⟫_𝕜 ≤ ‖⟪S h, h⟫_𝕜‖ := RCLike.re_le_norm _
            _ ≤ ‖S h‖ * ‖h‖ := norm_inner_le_norm _ _
            _ ≤ (‖S‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (S.le_opNorm h) (norm_nonneg _)
            _ = ‖S‖ * ‖h‖ ^ 2 := by ring
        exact hle.trans hcs
      have hfin : ∀ F : Finset ℕ, ∑ n ∈ F, ‖⟪τ n, h⟫_𝕜‖ ^ 2 ≤ ‖S‖ * ‖h‖ ^ 2 := fun F ↦ by
        obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range F
        exact (Finset.sum_le_sum_of_subset_of_nonneg hm fun _ _ _ ↦ sq_nonneg _).trans (hbound m)
      have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
      exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
    have hG : IsGBessel (scalarGFamily 𝕜 τ) :=
      isGBessel_iff.mpr ⟨‖S‖, isGBesselWithBound_scalarGFamily_iff.mpr hBess⟩
    have hS_eq : gFrameCLM (scalarGFamily 𝕜 τ) = S := by
      ext h
      have hs1 := (hasSum_gFrameCLM hG h).tendsto_sum_nat
      simp only [scalarGFamily_apply, adjoint_scalarGFamily_apply] at hs1
      exact tendsto_nhds_unique hs1 (hS h)
    have hg : IsGFrame (scalarGFamily 𝕜 τ) :=
      isGFrame_iff_isUnit_gFrameCLM.mpr (hS_eq ▸ huS)
    exact isGFrame_scalarGFamily_iff.mp hg

/-- Equivalent formulation of `exists_isHilbertFrame_nat_iff_exists_isPositive_isUnit` via
`scalarGFamily 𝕜 τ`. -/
theorem exists_isHilbertFrame_nat_iff_hasSeqSOTSum_scalarGFamily {τ : ℕ → H} :
    (∃ a b : ℝ, IsHilbertFrame 𝕜 τ a b) ↔
      ∃ S : H →L[𝕜] H, S.IsPositive ∧ IsUnit S ∧
        HasSeqSOTSum (fun n ↦ (scalarGFamily 𝕜 τ n).adjoint.comp (scalarGFamily 𝕜 τ n)) S := by
  simp only [hasSeqSOTSum_iff, ContinuousLinearMap.comp_apply, scalarGFamily_apply,
    adjoint_scalarGFamily_apply]
  exact exists_isHilbertFrame_nat_iff_exists_isPositive_isUnit

variable [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Equivalence between `IsOVF A` (sequential SOT convergence of `∑ Aₙ^* Aₙ` to an invertible
operator) and `IsGFrame A` (`0 < a ≤ b` frame bounds). -/
theorem isOVF_iff_isGFrame {A : ℕ → H →L[𝕜] H₀} :
    IsOVF A ↔ IsGFrame A := by
  refine ⟨fun ⟨S, huS, hS⟩ ↦ ?_, fun hG ↦ ?_⟩
  · have hsum_norm : ∀ h : H,
        Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ‖A n h‖ ^ 2)
          atTop (𝓝 (RCLike.re ⟪S h, h⟫_𝕜)) := fun h ↦ by
      have hre : ∀ m : ℕ,
          ∑ n ∈ Finset.range m, ‖A n h‖ ^ 2 =
            RCLike.re ⟪∑ n ∈ Finset.range m, (A n).adjoint (A n h), h⟫_𝕜 := fun m ↦ by
        simp_rw [sum_inner, ContinuousLinearMap.adjoint_inner_left, map_sum,
          inner_self_eq_norm_sq]
      simp_rw [hre]
      have hs : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (A n).adjoint (A n h))
          atTop (𝓝 (S h)) := hS h
      exact (RCLike.continuous_re.continuousAt.tendsto.comp
        ((continuous_id.inner continuous_const).continuousAt.tendsto.comp hs))
    have hBess : IsGBessel A := by
      rw [isGBessel_iff]
      refine ⟨‖S‖, isGBesselWithBound_iff.mpr ⟨norm_nonneg S, fun h ↦ ?_⟩⟩
      have hbound : ∀ m : ℕ, ∑ n ∈ Finset.range m, ‖A n h‖ ^ 2 ≤ ‖S‖ * ‖h‖ ^ 2 := fun m ↦ by
        have hle : ∑ n ∈ Finset.range m, ‖A n h‖ ^ 2 ≤ RCLike.re ⟪S h, h⟫_𝕜 := by
          have hmono : Monotone (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ‖A n h‖ ^ 2) :=
            fun i j hij ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
              fun _ _ _ ↦ sq_nonneg _
          exact hmono.ge_of_tendsto (hsum_norm h) m
        have hcs : RCLike.re ⟪S h, h⟫_𝕜 ≤ ‖S‖ * ‖h‖ ^ 2 := by
          calc RCLike.re ⟪S h, h⟫_𝕜 ≤ ‖⟪S h, h⟫_𝕜‖ := RCLike.re_le_norm _
            _ ≤ ‖S h‖ * ‖h‖ := norm_inner_le_norm _ _
            _ ≤ (‖S‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (S.le_opNorm h) (norm_nonneg _)
            _ = ‖S‖ * ‖h‖ ^ 2 := by ring
        exact hle.trans hcs
      have hfin : ∀ F : Finset ℕ, ∑ n ∈ F, ‖A n h‖ ^ 2 ≤ ‖S‖ * ‖h‖ ^ 2 := fun F ↦ by
        obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range F
        exact (Finset.sum_le_sum_of_subset_of_nonneg hm fun _ _ _ ↦ sq_nonneg _).trans (hbound m)
      have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
      exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
    have hS_eq : gFrameCLM A = S := by
      ext h
      exact tendsto_nhds_unique (hasSum_gFrameCLM hBess h).tendsto_sum_nat (hS h)
    exact isGFrame_iff_isUnit_gFrameCLM.mpr (hS_eq ▸ huS)
  · refine ⟨gFrameCLM A, isGFrame_iff_isUnit_gFrameCLM.mp hG, fun h ↦ ?_⟩
    exact (hasSum_gFrameCLM hG.isGBessel h).tendsto_sum_nat

/-- Frame operator of an OVF coincides with `gFrameCLM A`. -/
theorem IsOVF.hasSeqSOTSum_gFrameCLM {A : ℕ → H →L[𝕜] H₀} (hA : IsOVF A) :
    HasSeqSOTSum (fun n ↦ (A n).adjoint.comp (A n)) (gFrameCLM A) := fun h ↦
  (hasSum_gFrameCLM (isOVF_iff_isGFrame.mp hA).isGBessel h).tendsto_sum_nat

/-- Injectivity of the analysis operator `ovfAnalysis A` for any OVF `A`. -/
theorem IsOVF.injective_ovfAnalysis {A : ℕ → H →L[𝕜] H₀} (hA : IsOVF A) :
    Function.Injective (ovfAnalysis A) := by
  have hg := isOVF_iff_isGFrame.mp hA
  have hcomp : IsGComplete A := hg.isGComplete
  intro h₁ h₂ hEq
  have hsub : ovfAnalysis A (h₁ - h₂) = 0 := by rw [map_sub, hEq, sub_self]
  have hker : h₁ - h₂ ∈ LinearMap.ker (gAnalysisCLM A).toLinearMap := by
    rw [LinearMap.mem_ker]
    apply (ovfTensorEquivLp 𝕜 ℕ H₀).symm.injective
    rw [map_zero]
    exact hsub
  rw [isGComplete_iff_ker_gAnalysisCLM_eq_bot hg.isGBessel] at hcomp
  rw [hcomp, Submodule.mem_bot] at hker
  exact sub_eq_zero.mp hker

/-- Sequential SOT expansion of `ovfAnalysis A` for an OVF `A`. -/
theorem IsOVF.tendsto_sum_range_ovfAnalysis {A : ℕ → H →L[𝕜] H₀} (hA : IsOVF A) (h : H) :
    Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h))
      atTop (𝓝 (ovfAnalysis A h)) :=
  Papers.arxiv_2011_05875.tendsto_sum_range_ovfAnalysis (isOVF_iff_isGFrame.mp hA).isGBessel h

/-- Surjectivity of `(ovfAnalysis A).adjoint` for any OVF `A`. -/
theorem IsOVF.surjective_adjoint_ovfAnalysis {A : ℕ → H →L[𝕜] H₀} (hA : IsOVF A) :
    Function.Surjective (ovfAnalysis A).adjoint := by
  have hg := isOVF_iff_isGFrame.mp hA
  have hunit : IsUnit (gFrameCLM A) := isGFrame_iff_isUnit_gFrameCLM.mp hg
  have hfact : (ovfAnalysis A).adjoint.comp (ovfAnalysis A) = gFrameCLM A := by
    ext h
    have hs1 := (ovfAnalysis A).adjoint.hasSum (hasSum_ovfAnalysis hg.isGBessel h)
    have hterm : (fun i ↦ (ovfAnalysis A).adjoint (ovfEmbed 𝕜 i (A i h))) =
        (fun i ↦ (A i).adjoint (A i h)) := by
      funext i
      exact adjoint_ovfAnalysis_ovfEmbed hg.isGBessel i (A i h)
    rw [hterm] at hs1
    exact hs1.unique (hasSum_gFrameCLM hg.isGBessel h)
  intro y
  refine ⟨ovfAnalysis A (Ring.inverse (gFrameCLM A) y), ?_⟩
  rw [← ContinuousLinearMap.comp_apply, hfact, apply_ringInverse_apply hunit]

/-- Sequential SOT expansion of `(ovfAnalysis A).adjoint` for an OVF `A`. -/
theorem IsOVF.tendsto_sum_range_adjoint_ovfAnalysis {A : ℕ → H →L[𝕜] H₀} (hA : IsOVF A)
    (z : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀) :
    Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint z))
      atTop (𝓝 ((ovfAnalysis A).adjoint z)) :=
  Papers.arxiv_2011_05875.tendsto_sum_range_adjoint_ovfAnalysis
    (isOVF_iff_isGFrame.mp hA).isGBessel z

/-- Factorization `gFrameCLM A = (ovfAnalysis A).adjoint.comp (ovfAnalysis A)` of the frame
operator of an OVF `A`. -/
theorem IsOVF.gFrameCLM_eq_adjoint_comp_ovfAnalysis {A : ℕ → H →L[𝕜] H₀} (hA : IsOVF A) :
    gFrameCLM A = (ovfAnalysis A).adjoint.comp (ovfAnalysis A) := by
  have hg := isOVF_iff_isGFrame.mp hA
  ext h
  have hs1 := (ovfAnalysis A).adjoint.hasSum (hasSum_ovfAnalysis hg.isGBessel h)
  have hterm : (fun i ↦ (ovfAnalysis A).adjoint (ovfEmbed 𝕜 i (A i h))) =
      (fun i ↦ (A i).adjoint (A i h)) := by
    funext i
    exact adjoint_ovfAnalysis_ovfEmbed hg.isGBessel i (A i h)
  rw [hterm] at hs1
  exact (hasSum_gFrameCLM hg.isGBessel h).unique hs1

/-- The canonical orthogonal range projection `P_A := θ_A S_A⁻¹ θ_A^*` of an OVF `A`. -/
noncomputable def ovfRangeProj (A : ℕ → H →L[𝕜] H₀) :
    HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜]
      HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ :=
  (ovfAnalysis A).comp ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint)

/-- For an OVF `A`, `ovfRangeProj A` is a star projection (`IsStarProjection`) with range equal to
`LinearMap.range (ovfAnalysis A).toLinearMap`. -/
theorem IsOVF.isStarProjection_ovfRangeProj {A : ℕ → H →L[𝕜] H₀} (hA : IsOVF A) :
    IsStarProjection (ovfRangeProj A) ∧
      LinearMap.range (ovfRangeProj A).toLinearMap =
        LinearMap.range (ovfAnalysis A).toLinearMap := by
  have hg := isOVF_iff_isGFrame.mp hA
  have hunit : IsUnit (gFrameCLM A) := isGFrame_iff_isUnit_gFrameCLM.mp hg
  have hfact := hA.gFrameCLM_eq_adjoint_comp_ovfAnalysis
  have hidem : IsIdempotentElem (ovfRangeProj A) := by
    rw [IsIdempotentElem, ovfRangeProj]
    change ((ovfAnalysis A).comp ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint)).comp
        ((ovfAnalysis A).comp ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint)) =
      (ovfAnalysis A).comp ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint)
    calc ((ovfAnalysis A).comp
          ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint)).comp
          ((ovfAnalysis A).comp ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint))
        = (ovfAnalysis A).comp ((Ring.inverse (gFrameCLM A)).comp
            (((ovfAnalysis A).adjoint.comp (ovfAnalysis A)).comp
              ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint))) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (ovfAnalysis A).comp ((Ring.inverse (gFrameCLM A)).comp
            ((gFrameCLM A).comp ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint))) := by
          rw [← hfact]
      _ = (ovfAnalysis A).comp (((Ring.inverse (gFrameCLM A)).comp (gFrameCLM A)).comp
            ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (ovfAnalysis A).comp ((Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint) := by
          rw [ringInverse_comp_gFrameCLM hg, ContinuousLinearMap.one_def,
            ContinuousLinearMap.id_comp]
  have hsa : IsSelfAdjoint (ovfRangeProj A) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ovfRangeProj,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint,
      (isSelfAdjoint_ringInverse_gFrameCLM A).adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hproj : IsStarProjection (ovfRangeProj A) := ⟨hidem, hsa⟩
  have hrange : LinearMap.range (ovfRangeProj A).toLinearMap =
      LinearMap.range (ovfAnalysis A).toLinearMap := by
    apply le_antisymm
    · rintro z ⟨w, rfl⟩
      exact ⟨(Ring.inverse (gFrameCLM A)).comp (ovfAnalysis A).adjoint w, rfl⟩
    · rintro z ⟨h, rfl⟩
      refine ⟨ovfAnalysis A h, ?_⟩
      change (ovfAnalysis A) ((Ring.inverse (gFrameCLM A))
        (((ovfAnalysis A).adjoint.comp (ovfAnalysis A)) h)) = ovfAnalysis A h
      rw [← hfact, ringInverse_apply_apply hunit]
  exact ⟨hproj, hrange⟩

end SectionOneBridges

end Papers.arxiv_2011_05875
