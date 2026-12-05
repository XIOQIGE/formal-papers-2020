module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.BakhvalovMesh
public import Papers.arxiv_2011_12718.FiniteElement

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reflection Covariance and Layer-Adapted Cell Helpers (`arXiv:2011.12718v1`, §4)

Establishes reflection covariance of `TensorMesh.lagrangeInterp` and Sobolev/energy norms on
`[0, 1]²`, symmetric Bakhvalov-mesh parameter and scaling packages (`SymmMeshParams`,
`SymmScaling`), cell-weight summation (`cellWeight`), and anisotropic Apel, Ciarlet inverse, and
`C^1` cellwise Lagrange error bounds.

## Main declarations
- Reflection covariance: `lagrangeInterp_comp_reflectX`, `lagrangeInterp_comp_reflectY`,
  `l2Norm_comp_reflectX`, `l2Norm_comp_reflectY`, `l2Norm_partialDerivX_comp_reflectX`,
  `l2Norm_partialDerivX_comp_reflectY`, `energyNorm_comp_reflectX`, `energyNorm_comp_reflectY`,
  `bakhvalov_interp_reflectX`, `bakhvalov_interp_reflectY`,
  `bakhvalov_interp_dx_reflectX`, `bakhvalov_interp_dx_reflectY`.
- Symmetric mesh & cell helpers: `SymmMeshParams`, `SymmScaling`, `cellWeight`, `symm_step_le`,
  `cell_l2_apel_sep`, `cell_h1_apel_sep`, `fine_x_l2_fac`, `fine_y_l2_fac`,
  `fine_x_h1_fac`, `fine_y_h1_fac`, `coarse_cell_l2_le`, `cell_dx_err_le_of_c1`,
  `cell_dy_err_le_of_c1`, `coarse_x_dx_ciarlet`, `coarse_y_dy_ciarlet`.

## Source correspondence
- `V6-11-20.tex`: §4 (setup for `\label{eq:Interpolation-L2}`,
  `\label{eq:Interpolation-E-energy}`, `\label{eq:Interpolation-E-2}`, and
  `\label{interpolation-H-nome}`).

## Formalization notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set
open scoped ContDiff

/-! ### 1. Reflection Covariance, Norm Invariance, and Symmetric Mesh Helpers -/

section ReflectionAndMeshHelpers

private lemma lagrangeInterp1D_comp_one_sub {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a ≠ b)
    (g : ℝ → ℝ) (x : ℝ) :
    lagrangeInterp1D k (1 - b) (1 - a) (fun z ↦ g (1 - z)) x =
      lagrangeInterp1D k a b g (1 - x) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : 1 - b ≠ 1 - a := fun h ↦ hab (by linarith)
  set t := (x - (1 - b)) / (b - a)
  have hx : 1 - b + t * (1 - a - (1 - b)) = x := by
    dsimp [t]; rw [show 1 - a - (1 - b) = b - a by ring, div_mul_cancel₀ _ hba]; ring
  have h1x : a + (0 + 1 - t) * (b - a) = 1 - x := by dsimp [t]; field_simp [hba]; ring
  have hfn : (fun u ↦ g (1 - (1 - b + u * (1 - a - (1 - b))))) =
      fun u ↦ g (a + (0 + 1 - u) * (b - a)) := funext fun _ ↦ congrArg g (by ring)
  rw [← hx, ← lagrangeInterp1D_comp_affine k hab' (fun z ↦ g (1 - z)) t, hfn,
    lagrangeInterp1D_comp_sub hk zero_ne_one (fun u ↦ g (a + u * (b - a))) t,
    lagrangeInterp1D_comp_affine k hab g (0 + 1 - t), h1x, hx]

/-- Horizontal reflection covariance of `TensorMesh.lagrangeInterp` on `unitSquareClosed`. -/
theorem lagrangeInterp_comp_reflectX {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) :
    T.reflectXMesh.lagrangeInterp k (v ∘ reflectX) p = T.lagrangeInterp k v (reflectX p) := by
  have hTr : T.reflectXMesh.IsRegular := hT.reflectXMesh
  have hp' := hTr.unitSquareClosed_eq_biUnion_rect ▸ hp
  simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, exists_prop, Prod.exists] at hp'
  rcases hp' with ⟨i, j, ⟨hi, hj⟩, hpij⟩; rw [T.reflectXMesh_N] at hi hj
  set i' := T.N - 1 - i; have hi' : i' < T.N := by omega
  have hx1 : T.reflectXMesh.x i = 1 - T.x (i' + 1) := by
    simp only [TensorMesh.reflectXMesh_def]; rw [show T.N - i = i' + 1 by omega]
  have hx2 : T.reflectXMesh.x (i + 1) = 1 - T.x i' := by
    simp only [TensorMesh.reflectXMesh_def]; rw [show T.N - (i + 1) = i' by omega]
  have href_mem : reflectX p ∈ T.rect i' j := by
    rw [T.reflectXMesh.rect_eq_rectSet, hx1, hx2, mem_rectSet_iff] at hpij
    change _ ∧ _ ∧ T.y j ≤ p.2 ∧ p.2 ≤ T.y (j + 1) at hpij
    rw [T.rect_eq_rectSet, mem_rectSet_iff, reflectX_fst, reflectX_snd]
    exact ⟨by linarith [hpij.2.1], by linarith [hpij.1], hpij.2.2.1, hpij.2.2.2⟩
  have h2d_1 : T.reflectXMesh.lagrangeInterp k (v ∘ reflectX) p = lagrangeInterp2D k
      (1 - T.x (i' + 1)) (1 - T.x i') (T.y j) (T.y (j + 1)) (v ∘ reflectX) p := by
    rw [hTr.lagrangeInterp_eq_on_rect hk (v ∘ reflectX) hi hj hpij, hx1, hx2, lagrangeInterp2D_def]
    simp only [TensorMesh.reflectXMesh_def, rectNode_def, rectBasis_def, mul_assoc]
  have h2d_2 : T.lagrangeInterp k v (reflectX p) =
      lagrangeInterp2D k (T.x i') (T.x (i' + 1)) (T.y j) (T.y (j + 1)) v (reflectX p) := by
    rw [hT.lagrangeInterp_eq_on_rect hk v hi' hj href_mem, lagrangeInterp2D_def]
    simp only [rectNode_def, rectBasis_def, mul_assoc]
  rw [h2d_1, h2d_2, lagrangeInterp2D_eq_iterated, lagrangeInterp2D_eq_iterated]
  simpa [reflectX_def] using lagrangeInterp1D_comp_one_sub hk (hT.x_lt_x (lt_add_one i') hi').ne
    (fun x ↦ lagrangeInterp1D k (T.y j) (T.y (j + 1)) (fun y ↦ v (x, y)) p.2) p.1

/-- Vertical reflection covariance of `TensorMesh.lagrangeInterp` on `unitSquareClosed`. -/
theorem lagrangeInterp_comp_reflectY {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) :
    T.reflectYMesh.lagrangeInterp k (v ∘ reflectY) p = T.lagrangeInterp k v (reflectY p) := by
  have hTr : T.reflectYMesh.IsRegular := hT.reflectYMesh
  have hp' := hTr.unitSquareClosed_eq_biUnion_rect ▸ hp
  simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, exists_prop, Prod.exists] at hp'
  rcases hp' with ⟨i, j, ⟨hi, hj⟩, hpij⟩; rw [T.reflectYMesh_N] at hi hj
  set j' := T.N - 1 - j; have hj' : j' < T.N := by omega
  have hy1 : T.reflectYMesh.y j = 1 - T.y (j' + 1) := by
    simp only [TensorMesh.reflectYMesh_def]; rw [show T.N - j = j' + 1 by omega]
  have hy2 : T.reflectYMesh.y (j + 1) = 1 - T.y j' := by
    simp only [TensorMesh.reflectYMesh_def]; rw [show T.N - (j + 1) = j' by omega]
  have href_mem : reflectY p ∈ T.rect i j' := by
    rw [T.reflectYMesh.rect_eq_rectSet, hy1, hy2, mem_rectSet_iff] at hpij
    change T.x i ≤ p.1 ∧ p.1 ≤ T.x (i + 1) ∧ _ ∧ _ at hpij
    rw [T.rect_eq_rectSet, mem_rectSet_iff, reflectY_fst, reflectY_snd]
    exact ⟨hpij.1, hpij.2.1, by linarith [hpij.2.2.2], by linarith [hpij.2.2.1]⟩
  have h2d_1 : T.reflectYMesh.lagrangeInterp k (v ∘ reflectY) p = lagrangeInterp2D k
      (T.x i) (T.x (i + 1)) (1 - T.y (j' + 1)) (1 - T.y j') (v ∘ reflectY) p := by
    rw [hTr.lagrangeInterp_eq_on_rect hk (v ∘ reflectY) hi hj hpij, hy1, hy2, lagrangeInterp2D_def]
    simp only [TensorMesh.reflectYMesh_def, rectNode_def, rectBasis_def, mul_assoc]
  have h2d_2 : T.lagrangeInterp k v (reflectY p) =
      lagrangeInterp2D k (T.x i) (T.x (i + 1)) (T.y j') (T.y (j' + 1)) v (reflectY p) := by
    rw [hT.lagrangeInterp_eq_on_rect hk v hi hj' href_mem, lagrangeInterp2D_def]
    simp only [rectNode_def, rectBasis_def, mul_assoc]
  rw [h2d_1, h2d_2, lagrangeInterp2D_eq_iterated_swap, lagrangeInterp2D_eq_iterated_swap]
  simpa only [Function.comp_apply, reflectY_def, reflectY_fst, reflectY_snd] using
    lagrangeInterp1D_comp_one_sub hk (hT.y_lt_y (lt_add_one j') hj').ne
      (fun y ↦ lagrangeInterp1D k (T.x i) (T.x (i + 1)) (fun x ↦ v (x, y)) p.1) p.2

private lemma measurePreserving_one_sub : MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left volume (1 : ℝ)).comp (LinearIsometryEquiv.neg ℝ).measurePreserving

private lemma setIntegral_unitSquareOpen_comp_reflectX (g : ℝ × ℝ → ℝ) :
    (∫ p in unitSquareOpen, g (reflectX p)) = ∫ p in unitSquareOpen, g p := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.subLeft (1 : ℝ)).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume :=
    Measure.volume_eq_prod ℝ ℝ ▸ measurePreserving_one_sub.prod (MeasurePreserving.id volume)
  have hpre : reflectX ⁻¹' unitSquareOpen = unitSquareOpen :=
    Set.ext fun _ ↦ reflectX_mem_unitSquareOpen_iff
  have heq : (e : ℝ × ℝ → ℝ × ℝ) = reflectX := funext fun ⟨_, _⟩ ↦ rfl
  simpa [heq, hpre] using hmp.setIntegral_preimage_emb e.measurableEmbedding g unitSquareOpen

private lemma setIntegral_unitSquareOpen_comp_reflectY (g : ℝ × ℝ → ℝ) :
    (∫ p in unitSquareOpen, g (reflectY p)) = ∫ p in unitSquareOpen, g p := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subLeft (1 : ℝ))
  have hmp : MeasurePreserving e volume volume :=
    Measure.volume_eq_prod ℝ ℝ ▸ (MeasurePreserving.id volume).prod measurePreserving_one_sub
  have hpre : reflectY ⁻¹' unitSquareOpen = unitSquareOpen :=
    Set.ext fun _ ↦ reflectY_mem_unitSquareOpen_iff
  have heq : (e : ℝ × ℝ → ℝ × ℝ) = reflectY := funext fun ⟨_, _⟩ ↦ rfl
  simpa [heq, hpre] using hmp.setIntegral_preimage_emb e.measurableEmbedding g unitSquareOpen

@[simp] theorem l2NormSq_comp_reflectX (f : ℝ × ℝ → ℝ) : l2NormSq (f ∘ reflectX) = l2NormSq f :=
  setIntegral_unitSquareOpen_comp_reflectX fun p ↦ f p ^ 2
@[simp] theorem l2NormSq_comp_reflectY (f : ℝ × ℝ → ℝ) : l2NormSq (f ∘ reflectY) = l2NormSq f :=
  setIntegral_unitSquareOpen_comp_reflectY fun p ↦ f p ^ 2
@[simp] theorem l2Norm_comp_reflectX (f : ℝ × ℝ → ℝ) : l2Norm (f ∘ reflectX) = l2Norm f :=
  congrArg Real.sqrt (l2NormSq_comp_reflectX f)
@[simp] theorem l2Norm_comp_reflectY (f : ℝ × ℝ → ℝ) : l2Norm (f ∘ reflectY) = l2Norm f :=
  congrArg Real.sqrt (l2NormSq_comp_reflectY f)

@[simp] theorem l2NormSq_partialDerivX_comp_reflectX (f : ℝ × ℝ → ℝ) :
    l2NormSq (partialDerivX (f ∘ reflectX)) = l2NormSq (partialDerivX f) := by
  have hx : (fun p ↦ partialDerivX (f ∘ reflectX) p ^ 2) =
      fun p ↦ partialDerivX f (reflectX p) ^ 2 := funext fun _ ↦ by
    rw [← sq_abs, ← iteratedPartialDeriv_one_zero, abs_iteratedPartialDeriv_comp_reflectX,
      iteratedPartialDeriv_one_zero, sq_abs]
  simp only [l2NormSq_def, l2NormSqOn_def, hx]
  exact setIntegral_unitSquareOpen_comp_reflectX fun p ↦ partialDerivX f p ^ 2

@[simp] theorem l2NormSq_partialDerivX_comp_reflectY (f : ℝ × ℝ → ℝ) :
    l2NormSq (partialDerivX (f ∘ reflectY)) = l2NormSq (partialDerivX f) := by
  have hx : (fun p ↦ partialDerivX (f ∘ reflectY) p ^ 2) =
      fun p ↦ partialDerivX f (reflectY p) ^ 2 := funext fun _ ↦ by
    rw [← sq_abs, ← iteratedPartialDeriv_one_zero, abs_iteratedPartialDeriv_comp_reflectY,
      iteratedPartialDeriv_one_zero, sq_abs]
  simp only [l2NormSq_def, l2NormSqOn_def, hx]
  exact setIntegral_unitSquareOpen_comp_reflectY fun p ↦ partialDerivX f p ^ 2

@[simp] theorem l2Norm_partialDerivX_comp_reflectX (f : ℝ × ℝ → ℝ) :
    l2Norm (partialDerivX (f ∘ reflectX)) = l2Norm (partialDerivX f) :=
  congrArg Real.sqrt (l2NormSq_partialDerivX_comp_reflectX f)

@[simp] theorem l2Norm_partialDerivX_comp_reflectY (f : ℝ × ℝ → ℝ) :
    l2Norm (partialDerivX (f ∘ reflectY)) = l2Norm (partialDerivX f) :=
  congrArg Real.sqrt (l2NormSq_partialDerivX_comp_reflectY f)

@[simp] theorem h1SeminormSq_comp_reflectX (f : ℝ × ℝ → ℝ) :
    h1SeminormSq (f ∘ reflectX) = h1SeminormSq f := by
  have hy : (fun p ↦ partialDerivY (f ∘ reflectX) p ^ 2) =
      fun p ↦ partialDerivY f (reflectX p) ^ 2 := funext fun _ ↦ by
    rw [← sq_abs, ← iteratedPartialDeriv_zero_one, abs_iteratedPartialDeriv_comp_reflectX,
      iteratedPartialDeriv_zero_one, sq_abs]
  rw [h1SeminormSq_def, h1SeminormSqOn_def, ← l2NormSq_def, l2NormSq_partialDerivX_comp_reflectX,
    l2NormSq_def]
  refine congrArg (_ + ·) ?_
  simp only [l2NormSqOn_def, hy]
  exact setIntegral_unitSquareOpen_comp_reflectX fun p ↦ partialDerivY f p ^ 2

@[simp] theorem h1SeminormSq_comp_reflectY (f : ℝ × ℝ → ℝ) :
    h1SeminormSq (f ∘ reflectY) = h1SeminormSq f := by
  have hy : (fun p ↦ partialDerivY (f ∘ reflectY) p ^ 2) =
      fun p ↦ partialDerivY f (reflectY p) ^ 2 := funext fun _ ↦ by
    rw [← sq_abs, ← iteratedPartialDeriv_zero_one, abs_iteratedPartialDeriv_comp_reflectY,
      iteratedPartialDeriv_zero_one, sq_abs]
  rw [h1SeminormSq_def, h1SeminormSqOn_def, ← l2NormSq_def, l2NormSq_partialDerivX_comp_reflectY,
    l2NormSq_def]
  refine congrArg (_ + ·) ?_
  simp only [l2NormSqOn_def, hy]
  exact setIntegral_unitSquareOpen_comp_reflectY fun p ↦ partialDerivY f p ^ 2

@[simp] theorem energyNormSq_comp_reflectX (ε₁ : ℝ) (f : ℝ × ℝ → ℝ) :
    energyNormSq ε₁ (f ∘ reflectX) = energyNormSq ε₁ f := by
  simp only [energyNormSq_def, energyNormSqOn_def, ← h1SeminormSq_def, ← l2NormSq_def,
    h1SeminormSq_comp_reflectX, l2NormSq_comp_reflectX]
@[simp] theorem energyNormSq_comp_reflectY (ε₁ : ℝ) (f : ℝ × ℝ → ℝ) :
    energyNormSq ε₁ (f ∘ reflectY) = energyNormSq ε₁ f := by
  simp only [energyNormSq_def, energyNormSqOn_def, ← h1SeminormSq_def, ← l2NormSq_def,
    h1SeminormSq_comp_reflectY, l2NormSq_comp_reflectY]
@[simp] theorem energyNorm_comp_reflectX (ε₁ : ℝ) (f : ℝ × ℝ → ℝ) :
    energyNorm ε₁ (f ∘ reflectX) = energyNorm ε₁ f :=
  congrArg Real.sqrt (energyNormSq_comp_reflectX ε₁ f)
@[simp] theorem energyNorm_comp_reflectY (ε₁ : ℝ) (f : ℝ × ℝ → ℝ) :
    energyNorm ε₁ (f ∘ reflectY) = energyNorm ε₁ f :=
  congrArg Real.sqrt (energyNormSq_comp_reflectY ε₁ f)

private lemma norms_eq_of_eqOn_unitSquareClosed {f g : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn f g unitSquareClosed) (ε₁ : ℝ) :
    l2Norm f = l2Norm g ∧ energyNorm ε₁ f = energyNorm ε₁ g ∧
      l2Norm (partialDerivX f) = l2Norm (partialDerivX g) := by
  have hl2 := l2NormSqOn_congr measurableSet_unitSquareOpen
    (hEq.mono unitSquareOpen_subset_unitSquareClosed)
  have hdx := l2NormSqOn_congr measurableSet_unitSquareOpen fun _ hp ↦
    partialDerivX_eq_of_hasC1ExtensionOn (rectSet_zero_one.symm ▸ hEq)
      (mem_openRectSet_iff.mpr (mem_unitSquareOpen_iff.mp hp))
  have hdy := l2NormSqOn_congr measurableSet_unitSquareOpen fun _ hp ↦
    partialDerivY_eq_of_hasC1ExtensionOn (rectSet_zero_one.symm ▸ hEq)
      (mem_openRectSet_iff.mpr (mem_unitSquareOpen_iff.mp hp))
  refine ⟨congrArg Real.sqrt hl2, ?_, congrArg Real.sqrt hdx⟩
  simp only [energyNorm_def, energyNormOn_def, energyNormSqOn_def, h1SeminormSqOn_def,
    hl2, hdx, hdy]

private lemma isRegular_of_nodes_eq {T₁ T₂ : TensorMesh} (hT₁ : T₁.IsRegular) (hN : T₁.N = T₂.N)
    (hx : ∀ i ≤ T₁.N, T₁.x i = T₂.x i) (hy : ∀ j ≤ T₁.N, T₁.y j = T₂.y j) : T₂.IsRegular := by
  rw [TensorMesh.isRegular_iff, ← hN]
  exact ⟨hT₁.pos, fun a ha b hb hab ↦ hx a ha ▸ hx b hb ▸ hT₁.2.1 ha hb hab,
    fun a ha b hb hab ↦ hy a ha ▸ hy b hb ▸ hT₁.2.2.1 ha hb hab,
    (hx 0 (Nat.zero_le _)).symm.trans hT₁.2.2.2.1, (hx T₁.N le_rfl).symm.trans hT₁.2.2.2.2.1,
    (hy 0 (Nat.zero_le _)).symm.trans hT₁.2.2.2.2.2.1,
    (hy T₁.N le_rfl).symm.trans hT₁.2.2.2.2.2.2⟩

private lemma lagrangeInterp_eqOn_of_nodes_eq {T₁ T₂ : TensorMesh} (hT₁ : T₁.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) (hN : T₁.N = T₂.N)
    (hx : ∀ i ≤ T₁.N, T₁.x i = T₂.x i) (hy : ∀ j ≤ T₁.N, T₁.y j = T₂.y j) (v : ℝ × ℝ → ℝ) :
    Set.EqOn (T₁.lagrangeInterp k v) (T₂.lagrangeInterp k v) unitSquareClosed := by
  have hT₂ : T₂.IsRegular := isRegular_of_nodes_eq hT₁ hN hx hy
  intro p hp; have hp' := hT₁.unitSquareClosed_eq_biUnion_rect ▸ hp
  simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, exists_prop, Prod.exists] at hp'
  rcases hp' with ⟨m, n, ⟨hm, hn⟩, hpmn⟩
  have hrect : T₁.rect m n = T₂.rect m n := by
    simp only [TensorMesh.rect_def, hx m hm.le, hx (m + 1) hm, hy n hn.le, hy (n + 1) hn]
  rw [hT₁.lagrangeInterp_eq_on_rect hk v hm hn hpmn,
    hT₂.lagrangeInterp_eq_on_rect hk v (hN ▸ hm) (hN ▸ hn) (hrect ▸ hpmn),
    hx m hm.le, hx (m + 1) hm, hy n hn.le, hy (n + 1) hn]

private lemma bakhvalov_sub_interp_eqOn_reflectX {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (hk : 1 ≤ k)
    (hreg : (bakhvalovMesh N tau p delta muA muB ε₁).IsRegular) (v : ℝ × ℝ → ℝ) :
    let TA := bakhvalovMesh N tau p delta muA muB ε₁
    let TB := bakhvalovMesh N tau p delta muB muA ε₁
    Set.EqOn (fun q ↦ (v ∘ reflectX) q - TB.lagrangeInterp k (v ∘ reflectX) q)
      ((fun q ↦ v q - TA.lagrangeInterp k v q) ∘ reflectX) unitSquareClosed := by
  intro TA TB
  have hnodes := lagrangeInterp_eqOn_of_nodes_eq (T₁ := TA.reflectXMesh) (T₂ := TB)
    hreg.reflectXMesh hk rfl (fun i hi ↦ by
      dsimp only [TA, TB] at hi ⊢
      simp only [TensorMesh.reflectXMesh_def, bakhvalovMesh_N, bakhvalovMesh_x] at hi ⊢
      rw [bakhvalovX_sub hN4 hN tau p muA muB hi, sub_sub_cancel]) (fun _ _ ↦ rfl) (v ∘ reflectX)
  intro q hq
  dsimp only [Function.comp_apply]; rw [← hnodes hq, lagrangeInterp_comp_reflectX hreg hk v hq]

private lemma bakhvalov_sub_interp_eqOn_reflectY {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (hk : 1 ≤ k)
    (hreg : (bakhvalovMesh N tau p delta muA muB ε₁).IsRegular) (v : ℝ × ℝ → ℝ) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    Set.EqOn (fun q ↦ (v ∘ reflectY) q - T.lagrangeInterp k (v ∘ reflectY) q)
      ((fun q ↦ v q - T.lagrangeInterp k v q) ∘ reflectY) unitSquareClosed := by
  intro T
  have hnodes := lagrangeInterp_eqOn_of_nodes_eq (T₁ := T.reflectYMesh) (T₂ := T)
    hreg.reflectYMesh hk rfl (fun _ _ ↦ rfl) (fun j hj ↦ by
      dsimp only [T] at hj ⊢
      simp only [TensorMesh.reflectYMesh_def, bakhvalovMesh_N, bakhvalovMesh_y] at hj ⊢
      rw [bakhvalovY_sub hN4 hN tau delta ε₁ hj, sub_sub_cancel]) (v ∘ reflectY)
  intro q hq
  dsimp only [Function.comp_apply]; rw [← hnodes hq, lagrangeInterp_comp_reflectY hreg hk v hq]

/-- Horizontal reflection identity for `L^2` and energy Lagrange interpolation errors on
  `bakhvalovMesh`, swapping `(muA, muB)` to `(muB, muA)`. -/
theorem bakhvalov_interp_reflectX {N k : ℕ} {tau p delta muA muB ε₁ : ℝ} (hN4 : 4 ∣ N)
    (hN : 0 < N) (hk : 1 ≤ k) (hreg : (bakhvalovMesh N tau p delta muA muB ε₁).IsRegular)
    (v : ℝ × ℝ → ℝ) :
    let TA := bakhvalovMesh N tau p delta muA muB ε₁
    let TB := bakhvalovMesh N tau p delta muB muA ε₁
    l2Norm (fun q ↦ v q - TA.lagrangeInterp k v q) =
      l2Norm (fun q ↦ (v ∘ reflectX) q - TB.lagrangeInterp k (v ∘ reflectX) q) ∧
    energyNorm ε₁ (fun q ↦ v q - TA.lagrangeInterp k v q) =
      energyNorm ε₁ (fun q ↦ (v ∘ reflectX) q - TB.lagrangeInterp k (v ∘ reflectX) q) := by
  rcases norms_eq_of_eqOn_unitSquareClosed
    (bakhvalov_sub_interp_eqOn_reflectX hN4 hN hk hreg v) ε₁ with ⟨hl2, hen, _⟩
  rw [l2Norm_comp_reflectX] at hl2; rw [energyNorm_comp_reflectX] at hen
  exact ⟨hl2.symm, hen.symm⟩

/-- Vertical reflection identity for `L^2` and energy Lagrange interpolation errors on
  `bakhvalovMesh`. -/
theorem bakhvalov_interp_reflectY {N k : ℕ} {tau p delta muA muB ε₁ : ℝ} (hN4 : 4 ∣ N)
    (hN : 0 < N) (hk : 1 ≤ k) (hreg : (bakhvalovMesh N tau p delta muA muB ε₁).IsRegular)
    (v : ℝ × ℝ → ℝ) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    l2Norm (fun q ↦ v q - T.lagrangeInterp k v q) =
      l2Norm (fun q ↦ (v ∘ reflectY) q - T.lagrangeInterp k (v ∘ reflectY) q) ∧
    energyNorm ε₁ (fun q ↦ v q - T.lagrangeInterp k v q) =
      energyNorm ε₁ (fun q ↦ (v ∘ reflectY) q - T.lagrangeInterp k (v ∘ reflectY) q) := by
  rcases norms_eq_of_eqOn_unitSquareClosed
    (bakhvalov_sub_interp_eqOn_reflectY hN4 hN hk hreg v) ε₁ with ⟨hl2, hen, _⟩
  rw [l2Norm_comp_reflectY] at hl2; rw [energyNorm_comp_reflectY] at hen
  exact ⟨hl2.symm, hen.symm⟩

/-- Horizontal reflection identity for directional `∂_x` Lagrange interpolation errors on
  `bakhvalovMesh`, swapping `(muA, muB)` to `(muB, muA)`. -/
theorem bakhvalov_interp_dx_reflectX {N k : ℕ} {tau p delta muA muB ε₁ : ℝ} (hN4 : 4 ∣ N)
    (hN : 0 < N) (hk : 1 ≤ k) (hreg : (bakhvalovMesh N tau p delta muA muB ε₁).IsRegular)
    (v : ℝ × ℝ → ℝ) :
    let TA := bakhvalovMesh N tau p delta muA muB ε₁
    let TB := bakhvalovMesh N tau p delta muB muA ε₁
    l2Norm (partialDerivX (fun q ↦ v q - TA.lagrangeInterp k v q)) =
      l2Norm (partialDerivX
        (fun q ↦ (v ∘ reflectX) q - TB.lagrangeInterp k (v ∘ reflectX) q)) := by
  have hdx := (norms_eq_of_eqOn_unitSquareClosed
    (bakhvalov_sub_interp_eqOn_reflectX hN4 hN hk hreg v) ε₁).2.2
  rw [l2Norm_partialDerivX_comp_reflectX] at hdx; exact hdx.symm

/-- Vertical reflection identity for directional `∂_x` Lagrange interpolation errors on
  `bakhvalovMesh`. -/
theorem bakhvalov_interp_dx_reflectY {N k : ℕ} {tau p delta muA muB ε₁ : ℝ} (hN4 : 4 ∣ N)
    (hN : 0 < N) (hk : 1 ≤ k) (hreg : (bakhvalovMesh N tau p delta muA muB ε₁).IsRegular)
    (v : ℝ × ℝ → ℝ) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    l2Norm (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) =
      l2Norm (partialDerivX
        (fun q ↦ (v ∘ reflectY) q - T.lagrangeInterp k (v ∘ reflectY) q)) := by
  have hdx := (norms_eq_of_eqOn_unitSquareClosed
    (bakhvalov_sub_interp_eqOn_reflectY hN4 hN hk hreg v) ε₁).2.2
  rw [l2Norm_partialDerivX_comp_reflectY] at hdx; exact hdx.symm

/-- Smoothness of `reflectX` of arbitrary order `n`. -/
theorem contDiff_reflectX {n : WithTop ℕ∞} : ContDiff ℝ n reflectX :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- Smoothness of `reflectY` of arbitrary order `n`. -/
theorem contDiff_reflectY {n : WithTop ℕ∞} : ContDiff ℝ n reflectY :=
  contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

/-- Symmetric Bakhvalov mesh hypotheses closed under swapping `(muA, muB)`. -/
def SymmMeshParams (N k : ℕ) (tau p delta muA muB ε₁ : ℝ) : Prop :=
  8 ≤ N ∧ 4 ∣ N ∧ 1 ≤ k ∧ ((k + 1 : ℕ) : ℝ) ≤ tau ∧ 0 < p ∧ p < 1 ∧ 0 < delta ∧
    0 < ε₁ ∧ Real.sqrt ε₁ ≤ 3 / 4 ∧ 0 < muA ∧ 0 < muB ∧ muA⁻¹ ≤ (N : ℝ)⁻¹ ∧ muB⁻¹ ≤ (N : ℝ)⁻¹ ∧
    sigmaX tau p muA ≤ 1 / 4 ∧ sigmaX tau p muB ≤ 1 / 4 ∧ sigmaY tau delta ε₁ ≤ 1 / 4

@[simp] theorem symmMeshParams_iff {N k : ℕ} {tau p delta muA muB ε₁ : ℝ} :
    SymmMeshParams N k tau p delta muA muB ε₁ ↔
      8 ≤ N ∧ 4 ∣ N ∧ 1 ≤ k ∧ ((k + 1 : ℕ) : ℝ) ≤ tau ∧ 0 < p ∧ p < 1 ∧ 0 < delta ∧
        0 < ε₁ ∧ Real.sqrt ε₁ ≤ 3 / 4 ∧ 0 < muA ∧ 0 < muB ∧ muA⁻¹ ≤ (N : ℝ)⁻¹ ∧
        muB⁻¹ ≤ (N : ℝ)⁻¹ ∧ sigmaX tau p muA ≤ 1 / 4 ∧ sigmaX tau p muB ≤ 1 / 4 ∧
        sigmaY tau delta ε₁ ≤ 1 / 4 := Iff.rfl

theorem SymmMeshParams.N_ge_eight {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : 8 ≤ N := h.1
theorem SymmMeshParams.N_pos {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : 0 < N := by have := h.1; omega
theorem SymmMeshParams.four_dvd {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : 4 ∣ N := h.2.1
theorem SymmMeshParams.k_ge_one {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : 1 ≤ k := h.2.2.1
theorem SymmMeshParams.tau_ge {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : ((k + 1 : ℕ) : ℝ) ≤ tau := h.2.2.2.1
theorem SymmMeshParams.p_pos {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : 0 < p := h.2.2.2.2.1
theorem SymmMeshParams.delta_pos {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : 0 < delta := h.2.2.2.2.2.2.1
theorem SymmMeshParams.eps1_pos {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : 0 < ε₁ := h.2.2.2.2.2.2.2.1
theorem SymmMeshParams.sqrt_eps1_le {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : Real.sqrt ε₁ ≤ 3 / 4 :=
  h.2.2.2.2.2.2.2.2.1
theorem SymmMeshParams.muA_pos {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : 0 < muA := h.2.2.2.2.2.2.2.2.2.1
theorem SymmMeshParams.muB_pos {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : 0 < muB := h.2.2.2.2.2.2.2.2.2.2.1
theorem SymmMeshParams.inv_muA_le_inv_N {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) : muA⁻¹ ≤ (N : ℝ)⁻¹ :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Relaxation from `IsBakhvalovMeshParams` to `SymmMeshParams`. -/
theorem SymmMeshParams.of_bakhvalov {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ : ℝ}
    (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    SymmMeshParams N k tau p delta mu0Val mu1Val ε₁ :=
  ⟨h.N_ge_eight, h.four_dvd, h.k_ge_one, h.tau_ge, h.p_pos, h.p_lt_one, h.delta_pos,
    h.eps1_pos, h.sqrt_eps1_le, h.mu0_pos, h.mu1_pos, h.inv_mu0_le_inv_N,
    h.inv_mu1_le_inv_mu0.trans h.inv_mu0_le_inv_N, h.sigmaX0_le, h.sigmaX1_le, h.sigmaY_le⟩

/-- Symmetry of `SymmMeshParams` under swapping `(muA, muB)`. -/
theorem SymmMeshParams.swap_mu {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) :
    SymmMeshParams N k tau p delta muB muA ε₁ := by
  rcases h with ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmA, hmB, hiA, hiB, hsA, hsB, hsY⟩
  exact ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmB, hmA, hiB, hiA, hsB, hsA, hsY⟩

/-- Diagonal specialization `(muA, muA)` of `SymmMeshParams` into `IsBakhvalovMeshParams`. -/
theorem SymmMeshParams.left_diag {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) :
    IsBakhvalovMeshParams N k tau p delta muA muA ε₁ := by
  rcases h with ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmA, _, hiA, _, hsA, _, hsY⟩
  exact ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmA, hmA, le_rfl, hiA, hsA, hsA, hsY⟩

/-- Mesh regularity of `bakhvalovMesh` under `SymmMeshParams`. -/
theorem SymmMeshParams.isRegular {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) :
    (bakhvalovMesh N tau p delta muA muB ε₁).IsRegular := by
  rcases h with ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmA, hmB, hiA, hiB, hsA, hsB, hsY⟩
  rcases le_total muB⁻¹ muA⁻¹ with hBA | hAB
  · exact isRegular_bakhvalovMesh
      ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmA, hmB, hBA, hiA, hsA, hsB, hsY⟩
  · have hregB := isRegular_bakhvalovMesh
      ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmB, hmA, hAB, hiB, hsB, hsA, hsY⟩
    exact isRegular_of_nodes_eq hregB.reflectXMesh rfl (fun i hi ↦ by
      simp only [TensorMesh.reflectXMesh_def, bakhvalovMesh_N, bakhvalovMesh_x] at hi ⊢
      rw [bakhvalovX_sub h4 (by omega) tau p muB muA hi, sub_sub_cancel]) (fun _ _ ↦ rfl)

/-- Global horizontal step bounds under `SymmMeshParams`. -/
theorem SymmMeshParams.hx_bounds {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) {i : ℕ} (hi : i < N) :
    min (tau / (2 * p)) 1 * (max muA muB)⁻¹ * (N : ℝ)⁻¹ ≤
        (bakhvalovMesh N tau p delta muA muB ε₁).hx i ∧
      (bakhvalovMesh N tau p delta muA muB ε₁).hx i ≤ max (4 * tau / p) 2 * (N : ℝ)⁻¹ := by
  rcases h with ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmA, hmB, hiA, hiB, hsA, hsB, hsY⟩
  rcases le_total muB⁻¹ muA⁻¹ with hBA | hAB
  · have hmAB : muA ≤ muB := by
      have := inv_anti₀ (inv_pos.mpr hmB) hBA; rwa [inv_inv, inv_inv] at this
    rw [max_eq_right hmAB]; exact hx_global_bounds
      ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmA, hmB, hBA, hiA, hsA, hsB, hsY⟩ hi
  · have hmBA : muB ≤ muA := by
      have := inv_anti₀ (inv_pos.mpr hmA) hAB; rwa [inv_inv, inv_inv] at this
    rw [max_eq_left hmBA, ← hx_bakhvalovMesh_sub h4 (by omega) tau p delta muB muA ε₁ hi]
    exact hx_global_bounds
      ⟨hN8, h4, hk, htau, hp0, hp1, hd, he, hse, hmB, hmA, hAB, hiB, hsB, hsA, hsY⟩ (by omega)

private lemma bakhvalovMesh_x_eq_diag {N i : ℕ} (tau p delta muA muB ε₁ : ℝ) (hi : i ≤ N / 4) :
    (bakhvalovMesh N tau p delta muA muB ε₁).x i =
      (bakhvalovMesh N tau p delta muA muA ε₁).x i := by
  simp only [bakhvalovMesh_x]; rw [bakhvalovX_eq_left hi, bakhvalovX_eq_left hi]

/-- Left-layer horizontal step-times-exponential grading bound under `SymmMeshParams`. -/
theorem SymmMeshParams.hx_rpow_mul_exp_left {N k : ℕ} {tau p delta muA muB ε₁ m : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) (hm : m ∈ Set.Icc (0 : ℝ) tau)
    {i : ℕ} (hi : i ≤ N / 4 - 2) :
    ((bakhvalovMesh N tau p delta muA muB ε₁).hx i) ^ m *
        Real.exp (-p * muA * (bakhvalovMesh N tau p delta muA muB ε₁).x i) ≤
      (max 1 (8 * tau / p)) ^ tau * muA ^ (-m) * (N : ℝ) ^ (-m) := by
  have hN8 := h.1
  rw [TensorMesh.hx_def, bakhvalovMesh_x_eq_diag _ _ _ _ _ _ (by omega : i + 1 ≤ N / 4),
    bakhvalovMesh_x_eq_diag _ _ _ _ _ _ (by omega : i ≤ N / 4), ← TensorMesh.hx_def]
  exact hx_rpow_mul_exp_left_le h.left_diag hm hi

/-- Left transition-point exponential tail bound under `SymmMeshParams`. -/
theorem SymmMeshParams.exp_x_left_trans {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) :
    Real.exp (-p * muA * (bakhvalovMesh N tau p delta muA muB ε₁).x (N / 4 - 1)) ≤
      (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
  have hN8 := h.1; rw [bakhvalovMesh_x_eq_diag _ _ _ _ _ _ (by omega : N / 4 - 1 ≤ N / 4)]
  exact exp_x_left_trans_le h.left_diag

/-- Global vertical step bounds under `SymmMeshParams`. -/
theorem SymmMeshParams.hy_bounds {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) {j : ℕ} (hj : j < N) :
    (tau / delta) * Real.sqrt ε₁ * (N : ℝ)⁻¹ ≤ (bakhvalovMesh N tau p delta muA muB ε₁).hy j ∧
      (bakhvalovMesh N tau p delta muA muB ε₁).hy j ≤ max (4 * tau / delta) 2 * (N : ℝ)⁻¹ := by
  simpa only [TensorMesh.hy_def, bakhvalovMesh_y] using hy_global_bounds h.left_diag hj

/-- Bottom-layer vertical step-times-exponential grading bound under `SymmMeshParams`. -/
theorem SymmMeshParams.hy_rpow_mul_exp_bottom {N k : ℕ} {tau p delta muA muB ε₁ m : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) (hm : m ∈ Set.Icc (0 : ℝ) tau)
    {j : ℕ} (hj : j ≤ N / 4 - 2) :
    ((bakhvalovMesh N tau p delta muA muB ε₁).hy j) ^ m *
        Real.exp (-delta * (bakhvalovMesh N tau p delta muA muB ε₁).y j / Real.sqrt ε₁) ≤
      (max 1 (8 * tau / delta)) ^ tau * ε₁ ^ (m / 2) * (N : ℝ) ^ (-m) := by
  simpa only [TensorMesh.hy_def, bakhvalovMesh_y] using hy_rpow_mul_exp_bottom_le h.left_diag hm hj

/-- Bottom transition-point exponential tail bound under `SymmMeshParams`. -/
theorem SymmMeshParams.exp_y_bottom_trans {N k : ℕ} {tau p delta muA muB ε₁ c0 : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) (hc0 : 0 < c0)
    (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ)) :
    Real.exp (-delta * (bakhvalovMesh N tau p delta muA muB ε₁).y (N / 4 - 1) / Real.sqrt ε₁) ≤
      (Real.sqrt c0 + 4) ^ tau * (N : ℝ) ^ (-tau) := by
  simpa only [bakhvalovMesh_y] using exp_y_bottom_trans_le h.left_diag hc0 hε

/-- Symmetric perturbation-scaling bounds closed under swapping `(muA, muB)`. -/
def SymmScaling (N : ℕ) (bStar lam beta muA muB ε₁ ε₂ : ℝ) : Prop :=
  ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) ∧ Real.sqrt ε₁ ≤ Real.sqrt beta * (N : ℝ)⁻¹ ∧ ε₁ ≤ 1 ∧
    ε₁ * max muA muB ≤ (max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta)) *
      (ε₁ ^ (1 / 2 : ℝ) + ε₂) ∧
    ε₁ ^ (1 / 2 : ℝ) + ε₂ ≤ (Real.sqrt beta + beta / lam) * (N : ℝ)⁻¹

@[simp] theorem symmScaling_iff {N : ℕ} {bStar lam beta muA muB ε₁ ε₂ : ℝ} :
    SymmScaling N bStar lam beta muA muB ε₁ ε₂ ↔
      ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) ∧ Real.sqrt ε₁ ≤ Real.sqrt beta * (N : ℝ)⁻¹ ∧ ε₁ ≤ 1 ∧
        ε₁ * max muA muB ≤ (max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta)) *
          (ε₁ ^ (1 / 2 : ℝ) + ε₂) ∧
        ε₁ ^ (1 / 2 : ℝ) + ε₂ ≤ (Real.sqrt beta + beta / lam) * (N : ℝ)⁻¹ := Iff.rfl

theorem SymmScaling.eps1_le {N : ℕ} {bStar lam beta muA muB ε₁ ε₂ : ℝ}
    (h : SymmScaling N bStar lam beta muA muB ε₁ ε₂) : ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) := h.1
theorem SymmScaling.sqrt_eps1_le {N : ℕ} {bStar lam beta muA muB ε₁ ε₂ : ℝ}
    (h : SymmScaling N bStar lam beta muA muB ε₁ ε₂) :
    Real.sqrt ε₁ ≤ Real.sqrt beta * (N : ℝ)⁻¹ := h.2.1
theorem SymmScaling.eps1_le_one {N : ℕ} {bStar lam beta muA muB ε₁ ε₂ : ℝ}
    (h : SymmScaling N bStar lam beta muA muB ε₁ ε₂) : ε₁ ≤ 1 := h.2.2.1
theorem SymmScaling.eps1_mul_max_mu_le {N : ℕ} {bStar lam beta muA muB ε₁ ε₂ : ℝ}
    (h : SymmScaling N bStar lam beta muA muB ε₁ ε₂) :
    ε₁ * max muA muB ≤ (max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta)) *
      (ε₁ ^ (1 / 2 : ℝ) + ε₂) := h.2.2.2.1
theorem SymmScaling.sum_eps_le {N : ℕ} {bStar lam beta muA muB ε₁ ε₂ : ℝ}
    (h : SymmScaling N bStar lam beta muA muB ε₁ ε₂) :
    ε₁ ^ (1 / 2 : ℝ) + ε₂ ≤ (Real.sqrt beta + beta / lam) * (N : ℝ)⁻¹ := h.2.2.2.2

/-- Symmetry of `SymmScaling` under swapping `(muA, muB)`. -/
theorem SymmScaling.swap_mu {N : ℕ} {bStar lam beta muA muB ε₁ ε₂ : ℝ}
    (h : SymmScaling N bStar lam beta muA muB ε₁ ε₂) :
    SymmScaling N bStar lam beta muB muA ε₁ ε₂ :=
  ⟨h.1, h.2.1, h.2.2.1, by simpa only [max_comm] using h.2.2.2.1, h.2.2.2.2⟩

/-- Derivation of `SymmScaling` from `IsBakhvalovMeshParams` on `(mu0, mu1)`. -/
theorem SymmScaling.of_bakhvalov {N k : ℕ} {tau p delta bStar lam beta ε₁ ε₂ : ℝ}
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hε₂ : 0 < ε₂)
    (hmesh : IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁) :
    SymmScaling N bStar lam beta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ ε₂ := by
  have hb : 0 < bStar := hlam.trans_le hlb; have hε₁ := hmesh.eps1_pos
  rcases eps1_and_eps2_le_of_inv_mu0_le hb hbeta hε₁ hε₂ hmesh.N_pos hmesh.inv_mu0_le_inv_N with
    ⟨he1, he2⟩
  have hse1 : Real.sqrt ε₁ ≤ Real.sqrt beta * (N : ℝ)⁻¹ := by
    refine (Real.sqrt_le_sqrt (y := (Real.sqrt beta * (N : ℝ)⁻¹) ^ 2) ?_).trans_eq
      (Real.sqrt_sq (by positivity))
    rw [mul_pow, Real.sq_sqrt hbeta.le, sq ((N : ℝ)⁻¹), ← mul_inv]
    simpa only [zpow_neg, zpow_two, sq] using he1
  have he1_1 : ε₁ ≤ 1 := by
    nlinarith [hmesh.sqrt_eps1_le, Real.mul_self_sqrt hε₁.le, Real.sqrt_nonneg ε₁]
  have hmax : ε₁ * max (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ≤
      (max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta)) *
        (ε₁ ^ (1 / 2 : ℝ) + ε₂) := by
    rw [max_eq_right (mu0_le_mu1 hε₁ hε₂.le hlam hlb hbeta), ← Real.sqrt_eq_rpow,
      add_comm (Real.sqrt ε₁) ε₂]
    exact (le_max_right _ _).trans (max_inv_mu0_eps1_mu1_le hb hlam hbeta hε₁ hε₂)
  have hsum : ε₁ ^ (1 / 2 : ℝ) + ε₂ ≤ (Real.sqrt beta + beta / lam) * (N : ℝ)⁻¹ := by
    rw [← Real.sqrt_eq_rpow]; rw [zpow_neg_one] at he2
    linarith [he2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hbeta.le hlam hlb) (by positivity))]
  exact ⟨he1, hse1, he1_1, hmax, hsum⟩

/-- Tensor-product cell weight `(h_{x,i} + N⁻¹)(h_{y,j} + N⁻¹)` summing to `4` over `[0, 1]²`. -/
def cellWeight (T : TensorMesh) (i j : ℕ) : ℝ :=
  (T.hx i + (T.N : ℝ)⁻¹) * (T.hy j + (T.N : ℝ)⁻¹)

theorem cellWeight_def (T : TensorMesh) (i j : ℕ) :
    cellWeight T i j = (T.hx i + (T.N : ℝ)⁻¹) * (T.hy j + (T.N : ℝ)⁻¹) := rfl

private lemma cellWeight_bounds {T : TensorMesh} (hT : T.IsRegular) {i j : ℕ}
    (hi : i < T.N) (hj : j < T.N) :
    T.hx i * T.hy j ≤ cellWeight T i j ∧ (T.N : ℝ)⁻¹ * T.hy j ≤ cellWeight T i j ∧
      T.hx i * (T.N : ℝ)⁻¹ ≤ cellWeight T i j ∧ (T.N : ℝ)⁻¹ * (T.N : ℝ)⁻¹ ≤ cellWeight T i j := by
  have := (hT.hx_pos hi).le; have := (hT.hy_pos hj).le
  have : 0 ≤ (T.N : ℝ)⁻¹ := by positivity
  rw [cellWeight_def]; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem hx_hy_le_cellWeight {T : TensorMesh} (hT : T.IsRegular) {i j : ℕ}
    (hi : i < T.N) (hj : j < T.N) : T.hx i * T.hy j ≤ cellWeight T i j :=
  (cellWeight_bounds hT hi hj).1

theorem inv_hy_le_cellWeight {T : TensorMesh} (hT : T.IsRegular) {i j : ℕ}
    (hi : i < T.N) (hj : j < T.N) : (T.N : ℝ)⁻¹ * T.hy j ≤ cellWeight T i j :=
  (cellWeight_bounds hT hi hj).2.1

theorem hx_inv_le_cellWeight {T : TensorMesh} (hT : T.IsRegular) {i j : ℕ}
    (hi : i < T.N) (hj : j < T.N) : T.hx i * (T.N : ℝ)⁻¹ ≤ cellWeight T i j :=
  (cellWeight_bounds hT hi hj).2.2.1

theorem inv_inv_le_cellWeight {T : TensorMesh} (hT : T.IsRegular) {i j : ℕ}
    (hi : i < T.N) (hj : j < T.N) : (T.N : ℝ)⁻¹ * (T.N : ℝ)⁻¹ ≤ cellWeight T i j :=
  (cellWeight_bounds hT hi hj).2.2.2

theorem cellWeight_nonneg {T : TensorMesh} (hT : T.IsRegular) {i j : ℕ}
    (hi : i < T.N) (hj : j < T.N) : 0 ≤ cellWeight T i j :=
  (mul_nonneg (hT.hx_pos hi).le (hT.hy_pos hj).le).trans (hx_hy_le_cellWeight hT hi hj)

/-- Summation identity `∑_{i,j} B * cellWeight T i j = 4 * B` on a regular tensor mesh. -/
theorem sum_cellWeight_eq_four {T : TensorMesh} (hT : T.IsRegular) (B : ℝ) :
    (∑ i ∈ Finset.range T.N, ∑ j ∈ Finset.range T.N, B * cellWeight T i j) = 4 * B := by
  have hNp : (T.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.pos.ne'
  have hsx : (∑ i ∈ Finset.range T.N, (T.hx i + (T.N : ℝ)⁻¹)) = 2 := by
    rw [Finset.sum_add_distrib, hT.sum_hx_eq_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_inv_cancel₀ hNp]; norm_num
  have hsy : (∑ j ∈ Finset.range T.N, (T.hy j + (T.N : ℝ)⁻¹)) = 2 := by
    rw [Finset.sum_add_distrib, hT.sum_hy_eq_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_inv_cancel₀ hNp]; norm_num
  calc (∑ i ∈ Finset.range T.N, ∑ j ∈ Finset.range T.N, B * cellWeight T i j)
      = ∑ i ∈ Finset.range T.N, (B * (T.hx i + (T.N : ℝ)⁻¹)) *
          ∑ j ∈ Finset.range T.N, (T.hy j + (T.N : ℝ)⁻¹) := Finset.sum_congr rfl fun _ _ ↦ by
          simp_rw [cellWeight_def, ← mul_assoc]; rw [← Finset.mul_sum]
    _ = B * (∑ i ∈ Finset.range T.N, (T.hx i + (T.N : ℝ)⁻¹)) *
          (∑ j ∈ Finset.range T.N, (T.hy j + (T.N : ℝ)⁻¹)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    _ = 4 * B := by rw [hsx, hsy]; ring

/-- Cellwise decomposition of `L^2`, `∂_x`, and `∂_y` squared Lagrange interpolation errors. -/
theorem interp_err_cell_sums {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    let e := fun q ↦ v q - T.lagrangeInterp k v q
    l2NormSq e = ∑ i ∈ Finset.range T.N, ∑ j ∈ Finset.range T.N, l2NormSqOn (T.rect i j) e ∧
    l2NormSq (partialDerivX e) =
      ∑ i ∈ Finset.range T.N, ∑ j ∈ Finset.range T.N, l2NormSqOn (T.rect i j) (partialDerivX e) ∧
    l2NormSq (partialDerivY e) =
      ∑ i ∈ Finset.range T.N, ∑ j ∈ Finset.range T.N, l2NormSqOn (T.rect i j) (partialDerivY e) :=
  let hc1 : T.IsPiecewiseC1 (fun q ↦ v q - T.lagrangeInterp k v q) :=
    (TensorMesh.IsPiecewiseC1.of_contDiff (hv.of_le (by norm_cast; omega))).sub
      (hT.lagrangeInterp_isPiecewiseQk hk v).isPiecewiseC1
  ⟨hT.l2NormSq_eq_sum_cells fun _ hm _ hn ↦ hc1.integrableOn_sq_rect hT hm hn,
    hT.l2NormSq_eq_sum_cells fun _ hm _ hn ↦ hc1.integrableOn_partialDerivX_sq_rect hm hn,
    hT.l2NormSq_eq_sum_cells fun _ hm _ hn ↦ hc1.integrableOn_partialDerivY_sq_rect hm hn⟩

/-- Global `L^2` Lagrange interpolation error bound from cellwise `cellWeight` bounds. -/
theorem l2Norm_interp_err_le_of_cellWeight {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) {B : ℝ}
    (hB : 0 ≤ B) (hcell : ∀ i < T.N, ∀ j < T.N,
      l2NormSqOn (T.rect i j) (fun q ↦ v q - T.lagrangeInterp k v q) ≤ B ^ 2 * cellWeight T i j) :
    l2Norm (fun q ↦ v q - T.lagrangeInterp k v q) ≤ 2 * B := by
  have hsum : l2NormSq (fun q ↦ v q - T.lagrangeInterp k v q) ≤ (2 * B) ^ 2 := by
    rw [(interp_err_cell_sums hT hk hv).1]
    exact (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
      hcell i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).trans_eq
        (by rw [sum_cellWeight_eq_four hT (B ^ 2)]; ring)
  rw [l2Norm_def, l2NormOn_def, ← l2NormSq_def]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Global directional `∂_x` squared Lagrange error bound from cellwise `cellWeight` bounds. -/
theorem dx_interp_err_sq_le_of_cellWeight {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) {Bx : ℝ}
    (hdx : ∀ i < T.N, ∀ j < T.N,
      l2NormSqOn (T.rect i j) (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        Bx * cellWeight T i j) :
    l2NormSq (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤ 4 * Bx :=
  (interp_err_cell_sums hT hk hv).2.1.trans_le ((Finset.sum_le_sum fun i hi ↦
    Finset.sum_le_sum fun j hj ↦
      hdx i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).trans_eq
        (sum_cellWeight_eq_four hT Bx))

/-- Global `∂_x` and `∂_y` squared Lagrange error bounds from cellwise `cellWeight` bounds. -/
theorem h1_interp_err_sq_le_of_cellWeight {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) {Bx By : ℝ}
    (hdx : ∀ i < T.N, ∀ j < T.N,
      l2NormSqOn (T.rect i j) (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        Bx * cellWeight T i j)
    (hdy : ∀ i < T.N, ∀ j < T.N,
      l2NormSqOn (T.rect i j) (partialDerivY (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        By * cellWeight T i j) :
    l2NormSq (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤ 4 * Bx ∧
      l2NormSq (partialDerivY (fun q ↦ v q - T.lagrangeInterp k v q)) ≤ 4 * By :=
  ⟨dx_interp_err_sq_le_of_cellWeight hT hk hv hdx,
    (interp_err_cell_sums hT hk hv).2.2.trans_le ((Finset.sum_le_sum fun i hi ↦
      Finset.sum_le_sum fun j hj ↦
        hdy i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).trans_eq
          (sum_cellWeight_eq_four hT By))⟩

private lemma inv_pow_two_mul_eq {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x⁻¹ ^ (2 * m) = (x ^ (-(m : ℝ))) ^ 2 := by
  rw [mul_comm 2 m, pow_mul, inv_pow, ← Real.rpow_natCast x m, ← Real.rpow_neg hx]

private lemma rpow_neg_le_of_le {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) :
    (N : ℝ) ^ (-b) ≤ (N : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ N) (neg_le_neg hab)

theorem rpow_neg_add_nat_sq {N : ℕ} (l r m : ℕ) (hN : 0 < N) (hlr : l + r = m) :
    ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 = ((N : ℝ) ^ (-(m : ℝ))) ^ 2 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← mul_pow, ← Real.rpow_add hNp]; congr 2; subst hlr; push_cast; ring

theorem step_pow_le_rpow_neg_sq {N : ℕ} (r m : ℕ) {hstep H : ℝ}
    (hstep0 : 0 ≤ hstep) (hle : hstep ≤ H * (N : ℝ)⁻¹) (hH1 : 1 ≤ H) (hrm : r ≤ m) :
    hstep ^ (2 * r) ≤ H ^ (2 * m) * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 :=
  (pow_le_pow_left₀ hstep0 hle _).trans <|
    (by rw [mul_pow, inv_pow_two_mul_eq (Nat.cast_nonneg N) r] :
      (H * (N : ℝ)⁻¹) ^ (2 * r) = H ^ (2 * r) * ((N : ℝ) ^ (-(r : ℝ))) ^ 2).trans_le <|
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH1 (by omega)) (sq_nonneg _)

theorem inv_sqrt_pow_eq_rpow {ε₁ : ℝ} (hε₁ : 0 < ε₁) (r : ℕ) :
    (Real.sqrt ε₁)⁻¹ ^ r = ε₁ ^ (-(r : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε₁.le, ← Real.rpow_natCast, ← Real.rpow_mul hε₁.le]
  congr 1; ring

private lemma cell_iterated_l2_le {T : TensorMesh} (hT : T.IsRegular) {k i j a b : ℕ}
    (hi : i < T.N) (hj : j < T.N) (hab : a + b ≤ k + 1) {v : ℝ × ℝ → ℝ} {C_u Ax Ay Mx My : ℝ}
    (hbd : ∀ q ∈ T.rect i j, ∀ a' b' : ℕ, a' + b' ≤ k + 1 →
      |iteratedPartialDeriv a' b' v q| ≤ C_u * Ax ^ a' * Ay ^ b' * Mx * My) :
    l2NormSqOn (T.rect i j) (iteratedPartialDeriv a b v) ≤
      T.hx i * T.hy j * (C_u * Ax ^ a * Ay ^ b * Mx * My) ^ 2 := by
  rw [T.rect_eq_rectSet]
  exact (l2NormSqOn_rectSet_le_of_forall_abs_le (M := C_u * Ax ^ a * Ay ^ b * Mx * My)
    (hT.x_lt_x (lt_add_one i) hi).le (hT.y_lt_y (lt_add_one j) hj).le fun q hq ↦
      hbd q (T.rect_eq_rectSet i j ▸ hq) a b hab).trans_eq
    (by rw [TensorMesh.hx_def, TensorMesh.hy_def])

/-- Separable anisotropic Apel `L^2` cell error bound on `T.rect i j`. -/
theorem cell_l2_apel_sep {T : TensorMesh} (hT : T.IsRegular) {k N i j : ℕ}
    (hk : 1 ≤ k) (hN : 0 < N) (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) {C_u Ax Ay Mx My Kx Ky : ℝ} (hKx : 0 ≤ Kx)
    (hbd : ∀ q ∈ T.rect i j, ∀ a b : ℕ, a + b ≤ k + 1 →
      |iteratedPartialDeriv a b v q| ≤ C_u * Ax ^ a * Ay ^ b * Mx * My)
    (hfx : ∀ l ≤ k + 1, (T.hx i) ^ (2 * l) * (Ax ^ l * Mx) ^ 2 ≤ Kx * ((N : ℝ) ^ (-(l : ℝ))) ^ 2)
    (hfy : ∀ r ≤ k + 1, (T.hy j) ^ (2 * r) * (Ay ^ r * My) ^ 2 ≤ Ky * ((N : ℝ) ^ (-(r : ℝ))) ^ 2) :
    l2NormSqOn (T.rect i j) (fun q ↦ v q - T.lagrangeInterp k v q) ≤
      apelL2Const k * (k + 2 : ℝ) * Kx * Ky * C_u ^ 2 *
        ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 * (T.hx i * T.hy j) := by
  refine (l2NormSqOn_sub_lagrangeInterp_rect_le hT hk hi hj hv).trans ?_
  have hr_bd : ∀ r ∈ Finset.range (k + 2), (T.hx i) ^ (2 * (k + 1 - r)) * (T.hy j) ^ (2 * r) *
      l2NormSqOn (T.rect i j) (iteratedPartialDeriv (k + 1 - r) r v) ≤
      Kx * Ky * C_u ^ 2 * ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 * (T.hx i * T.hy j) := by
    intro r hr; have hr' := Finset.mem_range.mp hr; set l := k + 1 - r
    have hprod := mul_le_mul (hfx l (by omega)) (hfy r (by omega))
      (mul_nonneg (pow_nonneg (hT.hy_pos hj).le _) (sq_nonneg _)) (mul_nonneg hKx (sq_nonneg _))
    calc (T.hx i) ^ (2 * l) * (T.hy j) ^ (2 * r) *
            l2NormSqOn (T.rect i j) (iteratedPartialDeriv l r v)
        ≤ (T.hx i) ^ (2 * l) * (T.hy j) ^ (2 * r) *
            (T.hx i * T.hy j * (C_u * Ax ^ l * Ay ^ r * Mx * My) ^ 2) :=
          mul_le_mul_of_nonneg_left (cell_iterated_l2_le hT hi hj (by omega) hbd)
            (mul_nonneg (pow_nonneg (hT.hx_pos hi).le _) (pow_nonneg (hT.hy_pos hj).le _))
      _ = ((T.hx i) ^ (2 * l) * (Ax ^ l * Mx) ^ 2) *
            ((T.hy j) ^ (2 * r) * (Ay ^ r * My) ^ 2) * (C_u ^ 2 * (T.hx i * T.hy j)) := by ring
      _ ≤ (Kx * ((N : ℝ) ^ (-(l : ℝ))) ^ 2) * (Ky * ((N : ℝ) ^ (-(r : ℝ))) ^ 2) *
            (C_u ^ 2 * (T.hx i * T.hy j)) := mul_le_mul_of_nonneg_right hprod
          (mul_nonneg (sq_nonneg C_u) (mul_nonneg (hT.hx_pos hi).le (hT.hy_pos hj).le))
      _ = Kx * Ky * C_u ^ 2 * ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 * (T.hx i * T.hy j) := by
          rw [← rpow_neg_add_nat_sq l r (k + 1) hN (by omega)]; ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr_bd) (apelL2Const_pos k).le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Separable anisotropic Apel `H^1` (`∂_x` and `∂_y`) cell error bounds on `T.rect i j`. -/
theorem cell_h1_apel_sep {T : TensorMesh} (hT : T.IsRegular) {k N i j : ℕ}
    (hk : 1 ≤ k) (hN : 0 < N) (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v)
    {C_u Ax Ay Mx My Kx0 Kx1 Ky0 Ky1 wx wy : ℝ} (hKx0 : 0 ≤ Kx0) (hKx1 : 0 ≤ Kx1) (hwx : 0 ≤ wx)
    (hbd : ∀ q ∈ T.rect i j, ∀ a b : ℕ, a + b ≤ k + 1 →
      |iteratedPartialDeriv a b v q| ≤ C_u * Ax ^ a * Ay ^ b * Mx * My)
    (hx0 : ∀ l ≤ k, (T.hx i) ^ (2 * l) * T.hx i * (Ax ^ l * Mx) ^ 2 ≤
      Kx0 * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * wx)
    (hx1 : ∀ l ≤ k, (T.hx i) ^ (2 * l) * T.hx i * (Ax ^ (l + 1) * Mx) ^ 2 ≤
      Kx1 * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * wx)
    (hy0 : ∀ r ≤ k, (T.hy j) ^ (2 * r) * T.hy j * (Ay ^ r * My) ^ 2 ≤
      Ky0 * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * wy)
    (hy1 : ∀ r ≤ k, (T.hy j) ^ (2 * r) * T.hy j * (Ay ^ (r + 1) * My) ^ 2 ≤
      Ky1 * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * wy) :
    l2NormSqOn (T.rect i j) (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        apelH1Const k * (k + 1 : ℝ) * Kx1 * Ky0 * C_u ^ 2 *
          ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (wx * wy) ∧
      l2NormSqOn (T.rect i j) (partialDerivY (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        apelH1Const k * (k + 1 : ℝ) * Kx0 * Ky1 * C_u ^ 2 *
          ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (wx * wy) := by
  have hab_term : ∀ (l r a b : ℕ) (Ka Kb : ℝ), l + r = k → a + b ≤ k + 1 → 0 ≤ Ka →
      (T.hx i) ^ (2 * l) * T.hx i * (Ax ^ a * Mx) ^ 2 ≤ Ka * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * wx →
      (T.hy j) ^ (2 * r) * T.hy j * (Ay ^ b * My) ^ 2 ≤ Kb * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * wy →
      (T.hx i) ^ (2 * l) * (T.hy j) ^ (2 * r) * l2NormSqOn (T.rect i j) (iteratedPartialDeriv a b v)
        ≤ Ka * Kb * C_u ^ 2 * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (wx * wy) :=
    fun l r a b Ka Kb hlr hab hKa hxa hyb ↦ by
      have hp := mul_le_mul hxa hyb
        (mul_nonneg (mul_nonneg (pow_nonneg (hT.hy_pos hj).le _) (hT.hy_pos hj).le) (sq_nonneg _))
        (mul_nonneg (mul_nonneg hKa (sq_nonneg _)) hwx)
      calc (T.hx i) ^ (2 * l) * (T.hy j) ^ (2 * r) *
            l2NormSqOn (T.rect i j) (iteratedPartialDeriv a b v)
          ≤ (T.hx i) ^ (2 * l) * (T.hy j) ^ (2 * r) *
              (T.hx i * T.hy j * (C_u * Ax ^ a * Ay ^ b * Mx * My) ^ 2) :=
            mul_le_mul_of_nonneg_left (cell_iterated_l2_le hT hi hj hab hbd)
              (mul_nonneg (pow_nonneg (hT.hx_pos hi).le _) (pow_nonneg (hT.hy_pos hj).le _))
        _ = ((T.hx i) ^ (2 * l) * T.hx i * (Ax ^ a * Mx) ^ 2) *
              ((T.hy j) ^ (2 * r) * T.hy j * (Ay ^ b * My) ^ 2) * C_u ^ 2 := by ring
        _ ≤ (Ka * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * wx) *
              (Kb * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * wy) * C_u ^ 2 :=
            mul_le_mul_of_nonneg_right hp (sq_nonneg C_u)
        _ = Ka * Kb * C_u ^ 2 * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (wx * wy) := by
            rw [← rpow_neg_add_nat_sq l r k hN hlr]; ring
  refine ⟨(l2NormSqOn_partialDerivX_sub_lagrangeInterp_rect_le hT hk hi hj hv).trans ?_,
    (l2NormSqOn_partialDerivY_sub_lagrangeInterp_rect_le hT hk hi hj hv).trans ?_⟩
  · have hsum : ∑ r ∈ Finset.range (k + 1),
        (T.hx i) ^ (2 * (k - r)) * (T.hy j) ^ (2 * r) *
          l2NormSqOn (T.rect i j) (iteratedPartialDeriv (k - r + 1) r v) ≤
        ∑ _r ∈ Finset.range (k + 1),
          Kx1 * Ky0 * C_u ^ 2 * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (wx * wy) :=
      Finset.sum_le_sum fun r hr ↦ by
        have hr' := Finset.mem_range.mp hr
        exact hab_term (k - r) r (k - r + 1) r Kx1 Ky0 (by omega) (by omega) hKx1
          (hx1 _ (by omega)) (hy0 _ (by omega))
    refine (mul_le_mul_of_nonneg_left hsum (apelH1Const_pos k).le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  · have hsum : ∑ r ∈ Finset.range (k + 1),
        (T.hx i) ^ (2 * (k - r)) * (T.hy j) ^ (2 * r) *
          l2NormSqOn (T.rect i j) (iteratedPartialDeriv (k - r) (r + 1) v) ≤
        ∑ _r ∈ Finset.range (k + 1),
          Kx0 * Ky1 * C_u ^ 2 * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (wx * wy) :=
      Finset.sum_le_sum fun r hr ↦ by
        have hr' := Finset.mem_range.mp hr
        exact hab_term (k - r) r (k - r) (r + 1) Kx0 Ky1 (by omega) (by omega) hKx0
          (hx0 _ (by omega)) (hy1 _ (by omega))
    refine (mul_le_mul_of_nonneg_left hsum (apelH1Const_pos k).le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Square-root reduction from `S ≤ K₁ A² + K₂ B²` to `√S ≤ (√K₁ + √K₂ + 1)(A + B)`. -/
theorem sqrt_le_of_sq_add_bounds {S K₁ K₂ A B : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hle : S ≤ K₁ * A ^ 2 + K₂ * B ^ 2) :
    Real.sqrt S ≤ (Real.sqrt K₁ + Real.sqrt K₂ + 1) * (A + B) := by
  have hsq : S ≤ (Real.sqrt K₁ * A + Real.sqrt K₂ * B) ^ 2 := by
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hK₁, Real.sq_sqrt hK₂]
    linarith [show 0 ≤ 2 * (Real.sqrt K₁ * A) * (Real.sqrt K₂ * B) by positivity]
  exact (Real.sqrt_le_sqrt hsq).trans ((Real.sqrt_sq (by positivity)).trans_le
    (by nlinarith [Real.sqrt_nonneg K₁, Real.sqrt_nonneg K₂]))

/-- Square-root reduction for `energyNorm` from two-term squared bounds. -/
theorem energyNorm_le_of_sq_bounds {N k : ℕ} {ε₁ ε₂ K₁ K₂ : ℝ} {e : ℝ × ℝ → ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hen : energyNormSq ε₁ e ≤ K₁ * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 +
      K₂ * ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2) :
    energyNorm ε₁ e ≤ (Real.sqrt K₁ + Real.sqrt K₂ + 1) *
      ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
        (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  have hs0 : 0 ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ := add_nonneg (Real.rpow_nonneg hε₁ _) hε₂
  have hAsq : K₁ * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 =
      K₁ * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) ^ 2 := by
    rw [mul_pow, ← Real.sqrt_eq_rpow (ε₁ ^ (1 / 2 : ℝ) + ε₂), Real.sq_sqrt hs0, mul_assoc]
  rw [energyNorm_def, energyNormOn_def, ← energyNormSq_def]
  exact sqrt_le_of_sq_add_bounds hK₁ hK₂ (by positivity) (by positivity) (by rwa [← hAsq])

/-- Square-root reduction for `energyNorm` from a single `O(N^{-2(k+1)})` squared bound. -/
theorem energyNorm_le_of_sq_single {N k : ℕ} {ε₁ K : ℝ} {e : ℝ × ℝ → ℝ} (hK : 0 ≤ K)
    (hen : energyNormSq ε₁ e ≤ K * ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2) :
    energyNorm ε₁ e ≤ (Real.sqrt K + 1) * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  have hB : 0 ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : energyNormSq ε₁ e ≤ (Real.sqrt K * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hK]
  rw [energyNorm_def, energyNormOn_def, ← energyNormSq_def]
  exact (Real.sqrt_le_sqrt hsq).trans ((Real.sqrt_sq (by positivity)).trans_le
    (by nlinarith [Real.sqrt_nonneg K]))

/-- Combined global step bound `h_{x,i}, h_{y,j} ≤ H N⁻¹` with `1 ≤ H` under `SymmMeshParams`. -/
theorem symm_step_le {N k i j : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (hsymm : SymmMeshParams N k tau p delta muA muB ε₁) (hi : i < N) (hj : j < N) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    let H := 4 * tau / p + 4 * tau / delta + 2
    1 ≤ H ∧ T.hx i ≤ H * (N : ℝ)⁻¹ ∧ T.hy j ≤ H * (N : ℝ)⁻¹ := by
  intro T H
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) hsymm.tau_ge
  have hp0 := hsymm.p_pos; have hdelta := hsymm.delta_pos
  have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hxp : 0 < 4 * tau / p := by positivity
  have hyp : 0 < 4 * tau / delta := by positivity
  exact ⟨by dsimp [H]; linarith,
    (hsymm.hx_bounds hi).2.trans (mul_le_mul_of_nonneg_right
      (max_le (by dsimp [H]; linarith) (by dsimp [H]; linarith)) hNi),
    (hsymm.hy_bounds hj).2.trans (mul_le_mul_of_nonneg_right
      (max_le (by dsimp [H]; linarith) (by dsimp [H]; linarith)) hNi)⟩

end ReflectionAndMeshHelpers

/-! ### 2. Layer-Adapted Cellwise Helpers (Apel Fine Grading, Ciarlet Inverse, `C^1` Bounds) -/

section LayerCellHelpers

theorem exp_x_mono_on_rect {T : TensorMesh} {i j : ℕ} {p muA : ℝ}
    (hp : 0 < p) (hmu : 0 < muA) {q : ℝ × ℝ} (hq : q ∈ T.rect i j) :
    Real.exp (-p * muA * q.1) ≤ Real.exp (-p * muA * T.x i) := by
  have hxi := (mem_rectSet_iff.mp (T.rect_eq_rectSet i j ▸ hq)).1
  exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hp hmu])

theorem exp_y_mono_on_rect {T : TensorMesh} {i j : ℕ} {delta : ℝ} (ε₁ : ℝ)
    (hd : 0 < delta) {q : ℝ × ℝ} (hq : q ∈ T.rect i j) :
    Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤ Real.exp (-delta * T.y j / Real.sqrt ε₁) := by
  have hyj := (mem_rectSet_iff.mp (T.rect_eq_rectSet i j ▸ hq)).2.2.1
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg ε₁))

private lemma sq_rpow_half_shift {x : ℝ} (hx : 0 < x) (l : ℕ) :
    (x ^ ((l : ℝ) + 1 / 2)) ^ 2 = x ^ (2 * l) * x := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le,
    show ((l : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * l + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_succ]

private lemma sq_rpow_neg_half_shift {x : ℝ} (hx : 0 < x) (l : ℕ) :
    (x ^ (-((l : ℝ) + 1 / 2))) ^ 2 = (x ^ (-(l : ℝ))) ^ 2 * x⁻¹ := by
  rw [Real.rpow_neg hx.le, inv_pow, sq_rpow_half_shift hx l, mul_inv,
    mul_comm 2 l, pow_mul, ← inv_pow, Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma max_one_eight_rpow_le {tau c : ℝ} (htau : 0 < tau) (hc : 0 < c) :
    (max 1 (8 * tau / c)) ^ tau ≤ (1 + 8 * tau / c) ^ tau :=
  Real.rpow_le_rpow (by positivity)
    (max_le (by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 8) htau) hc]) (by linarith))
    htau.le

private lemma inv_sqrt_rpow_neg {ε₁ m : ℝ} (hε₁ : 0 < ε₁) :
    ((Real.sqrt ε₁)⁻¹) ^ (-m) = ε₁ ^ (m / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε₁.le, ← Real.rpow_mul hε₁.le]; congr 1; ring

private lemma fine_step_exp_l2 {N l : ℕ} {h A E G : ℝ} (hh : 0 ≤ h) (hA : 0 < A) (hE : 0 ≤ E)
    (h1 : h ^ l * E ≤ G * A ^ (-(l : ℝ)) * (N : ℝ) ^ (-(l : ℝ))) :
    h ^ (2 * l) * (A ^ l * E) ^ 2 ≤ G ^ 2 * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 := by
  have h2 : h ^ l * E * A ^ l ≤ G * (N : ℝ) ^ (-(l : ℝ)) :=
    (mul_le_mul_of_nonneg_right h1 (pow_nonneg hA.le _)).trans_eq <| by
      rw [Real.rpow_neg hA.le, Real.rpow_natCast]; field_simp [hA.ne']
  have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (pow_nonneg hh _) hE) (pow_nonneg hA.le _))
    h2 2
  exact (by rw [mul_comm 2 l, pow_mul]; ring : _ = _).trans_le (hsq.trans_eq (mul_pow _ _ 2))

private lemma fine_step_exp_h1 {N l : ℕ} {h A E G : ℝ}
    (hh : 0 < h) (hA : 0 < A) (hN : 0 < (N : ℝ)) (hE : 0 ≤ E)
    (h1 : h ^ ((l : ℝ) + 1 / 2) * E ≤
      G * A ^ (-((l : ℝ) + 1 / 2)) * (N : ℝ) ^ (-((l : ℝ) + 1 / 2))) :
    h ^ (2 * l) * h * (A ^ l * E) ^ 2 ≤ (G ^ 2 * A⁻¹) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * (N : ℝ)⁻¹ ∧
      h ^ (2 * l) * h * (A ^ (l + 1) * E) ^ 2 ≤
        (G ^ 2 * A) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * (N : ℝ)⁻¹ := by
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hh.le _) hE) h1 2
  rw [mul_pow, mul_pow, mul_pow, sq_rpow_half_shift hh l, sq_rpow_neg_half_shift hA l,
    sq_rpow_neg_half_shift hN l, Real.rpow_neg hA.le, Real.rpow_natCast] at hsq
  refine ⟨?_, ?_⟩
  · calc h ^ (2 * l) * h * (A ^ l * E) ^ 2 = (h ^ (2 * l) * h * E ^ 2) * (A ^ l) ^ 2 := by ring
      _ ≤ (G ^ 2 * ((A ^ l)⁻¹ ^ 2 * A⁻¹) * (((N : ℝ) ^ (-(l : ℝ))) ^ 2 * (N : ℝ)⁻¹)) *
            (A ^ l) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (G ^ 2 * A⁻¹) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * (N : ℝ)⁻¹ := by field_simp [hA.ne']
  · calc h ^ (2 * l) * h * (A ^ (l + 1) * E) ^ 2
        = (h ^ (2 * l) * h * E ^ 2) * (A ^ (l + 1)) ^ 2 := by ring
      _ ≤ (G ^ 2 * ((A ^ l)⁻¹ ^ 2 * A⁻¹) * (((N : ℝ) ^ (-(l : ℝ))) ^ 2 * (N : ℝ)⁻¹)) *
            (A ^ (l + 1)) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (G ^ 2 * A) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * (N : ℝ)⁻¹ := by
          rw [pow_succ]; field_simp [hA.ne']; ring

/-- Fine-mesh horizontal `L^2` grading factor bound for `i ≤ N / 4 - 2`. -/
theorem fine_x_l2_fac {N k l i : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) (hl : (l : ℝ) ≤ tau) (hi : i ≤ N / 4 - 2) :
    ((bakhvalovMesh N tau p delta muA muB ε₁).hx i) ^ (2 * l) *
        (muA ^ l * Real.exp (-p * muA * (bakhvalovMesh N tau p delta muA muB ε₁).x i)) ^ 2 ≤
      ((1 + 8 * tau / p) ^ tau) ^ 2 * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) h.tau_ge
  have hmA := h.muA_pos
  have hiN : i < (bakhvalovMesh N tau p delta muA muB ε₁).N := by
    rw [bakhvalovMesh_N]; have := h.N_ge_eight; omega
  have h1 := h.hx_rpow_mul_exp_left ⟨Nat.cast_nonneg l, hl⟩ hi; rw [Real.rpow_natCast] at h1
  exact fine_step_exp_l2 (h.isRegular.hx_pos hiN).le hmA (Real.exp_pos _).le <|
    h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (max_one_eight_rpow_le htau0 h.p_pos)
        (Real.rpow_nonneg hmA.le _)) (Real.rpow_nonneg (Nat.cast_nonneg N) _))

/-- Fine-mesh vertical `L^2` grading factor bound for `j ≤ N / 4 - 2`. -/
theorem fine_y_l2_fac {N k r j : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) (hr : (r : ℝ) ≤ tau) (hj : j ≤ N / 4 - 2) :
    ((bakhvalovMesh N tau p delta muA muB ε₁).hy j) ^ (2 * r) *
        ((Real.sqrt ε₁)⁻¹ ^ r *
          Real.exp (-delta * (bakhvalovMesh N tau p delta muA muB ε₁).y j / Real.sqrt ε₁)) ^ 2 ≤
      ((1 + 8 * tau / delta) ^ tau) ^ 2 * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) h.tau_ge
  have hε₁ := h.eps1_pos; have hsε : 0 < (Real.sqrt ε₁)⁻¹ := by positivity
  have hjN : j < (bakhvalovMesh N tau p delta muA muB ε₁).N := by
    rw [bakhvalovMesh_N]; have := h.N_ge_eight; omega
  have h1 := h.hy_rpow_mul_exp_bottom ⟨Nat.cast_nonneg r, hr⟩ hj
  rw [Real.rpow_natCast, ← inv_sqrt_rpow_neg hε₁] at h1
  exact fine_step_exp_l2 (h.isRegular.hy_pos hjN).le hsε (Real.exp_pos _).le <|
    h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (max_one_eight_rpow_le htau0 h.delta_pos)
        (Real.rpow_nonneg hsε.le _)) (Real.rpow_nonneg (Nat.cast_nonneg N) _))

/-- Fine-mesh horizontal `H^1` grading factor bounds (`l` and `l + 1`) for `i ≤ N / 4 - 2`. -/
theorem fine_x_h1_fac {N k l i : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) (hl : l ≤ k) (hi : i ≤ N / 4 - 2) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    let Gx := (1 + 8 * tau / p) ^ tau
    (T.hx i) ^ (2 * l) * T.hx i * (muA ^ l * Real.exp (-p * muA * T.x i)) ^ 2 ≤
        (Gx ^ 2 * muA⁻¹) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * (N : ℝ)⁻¹ ∧
      (T.hx i) ^ (2 * l) * T.hx i * (muA ^ (l + 1) * Real.exp (-p * muA * T.x i)) ^ 2 ≤
        (Gx ^ 2 * muA) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * (N : ℝ)⁻¹ := by
  intro T Gx; have htau := h.tau_ge; have hmA := h.muA_pos
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr h.N_pos
  have hiN : i < T.N := by rw [bakhvalovMesh_N]; have := h.N_ge_eight; omega
  have hlk : (l : ℝ) ≤ k := by exact_mod_cast hl
  have hm : (l : ℝ) + 1 / 2 ∈ Set.Icc (0 : ℝ) tau := ⟨by positivity, by push_cast at htau; linarith⟩
  exact fine_step_exp_h1 (h.isRegular.hx_pos hiN) hmA hNp (Real.exp_pos _).le <|
    (h.hx_rpow_mul_exp_left hm hi).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (max_one_eight_rpow_le htau0 h.p_pos)
          (Real.rpow_nonneg hmA.le _)) (Real.rpow_nonneg hNp.le _)

/-- Fine-mesh vertical `H^1` grading factor bounds (`r` and `r + 1`) for `j ≤ N / 4 - 2`. -/
theorem fine_y_h1_fac {N k r j : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) (hr : r ≤ k) (hj : j ≤ N / 4 - 2) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    let Gy := (1 + 8 * tau / delta) ^ tau
    (T.hy j) ^ (2 * r) * T.hy j *
        ((Real.sqrt ε₁)⁻¹ ^ r * Real.exp (-delta * T.y j / Real.sqrt ε₁)) ^ 2 ≤
        (Gy ^ 2 * Real.sqrt ε₁) * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * (N : ℝ)⁻¹ ∧
      (T.hy j) ^ (2 * r) * T.hy j *
        ((Real.sqrt ε₁)⁻¹ ^ (r + 1) * Real.exp (-delta * T.y j / Real.sqrt ε₁)) ^ 2 ≤
        (Gy ^ 2 * (Real.sqrt ε₁)⁻¹) * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * (N : ℝ)⁻¹ := by
  intro T Gy; have htau := h.tau_ge; have hε₁ := h.eps1_pos
  have hsε : 0 < (Real.sqrt ε₁)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hε₁)
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr h.N_pos
  have hjN : j < T.N := by rw [bakhvalovMesh_N]; have := h.N_ge_eight; omega
  have hrk : (r : ℝ) ≤ k := by exact_mod_cast hr
  have hm : (r : ℝ) + 1 / 2 ∈ Set.Icc (0 : ℝ) tau := ⟨by positivity, by push_cast at htau; linarith⟩
  have h1 := h.hy_rpow_mul_exp_bottom hm hj; rw [← inv_sqrt_rpow_neg hε₁] at h1
  simpa only [inv_inv] using fine_step_exp_h1 (h.isRegular.hy_pos hjN) hsε hNp (Real.exp_pos _).le
    (h1.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (max_one_eight_rpow_le htau0 h.delta_pos)
        (Real.rpow_nonneg hsε.le _)) (Real.rpow_nonneg hNp.le _))

/-- Restriction of `v - T.lagrangeInterp k v` to a cell `T.rect i j` as local `lagrangeInterp2D`. -/
theorem sub_interp_eqOn_rect {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i j : ℕ} (hi : i < T.N) (hj : j < T.N) (v : ℝ × ℝ → ℝ) :
    Set.EqOn (fun p ↦ v p - T.lagrangeInterp k v p)
      (fun p ↦ v p - lagrangeInterp2D k (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)) v p)
      (T.rect i j) := fun p hp ↦ by
  dsimp only; rw [hT.lagrangeInterp_eq_on_rect hk v hi hj hp, lagrangeInterp2D_def]
  simp only [rectNode_def, rectBasis_def, mul_assoc]

/-- Cellwise `L^2` Lagrange error bound from a uniform `L^∞` bound on `T.rect i j`. -/
theorem cell_l2_err_le_of_linf {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i j : ℕ} (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ} {M : ℝ}
    (hv : ∀ p ∈ T.rect i j, |v p| ≤ M) :
    l2NormSqOn (T.rect i j) (fun p ↦ v p - T.lagrangeInterp k v p) ≤
      (1 + (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 * T.hx i * T.hy j * M ^ 2 := by
  have hx_lt := hT.x_lt_x (lt_add_one i) hi; have hy_lt := hT.y_lt_y (lt_add_one j) hj
  rw [l2NormSqOn_congr (T.measurableSet_rect i j) (sub_interp_eqOn_rect hT hk hi hj v),
    T.rect_eq_rectSet]
  refine (l2NormSqOn_rectSet_le_of_forall_abs_le
    (M := (1 + (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) * M) hx_lt.le hy_lt.le
    fun p hp ↦ ?_).trans_eq (by rw [TensorMesh.hx_def, TensorMesh.hy_def]; ring)
  have hI := abs_lagrangeInterp2D_le (k := k) hx_lt hy_lt
    (fun s t ↦ hv _ (T.rect_eq_rectSet i j ▸ rectNode_mem_rectSet k hx_lt.le hy_lt.le s t)) hp
  exact (abs_sub _ _).trans (by linarith [hv p (T.rect_eq_rectSet i j ▸ hp)])

/-- Identification of the cellwise `∂_x` interpolation error with local `lagrangeInterp2D`. -/
theorem cell_dx_err_eq_local {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i j : ℕ} (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ} (hv1 : ContDiff ℝ 1 v) :
    l2NormSqOn (T.rect i j) (partialDerivX (fun p ↦ v p - T.lagrangeInterp k v p)) =
      l2NormSqOn (rectSet (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)))
        (fun p ↦ partialDerivX v p -
          partialDerivX (lagrangeInterp2D k (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)) v) p) := by
  have hEq := T.rect_eq_rectSet i j ▸ sub_interp_eqOn_rect hT hk hi hj v
  rw [T.rect_eq_rectSet, l2NormSqOn_congr_set (rectSet_ae_eq_openRectSet _ _ _ _),
    l2NormSqOn_congr_set (rectSet_ae_eq_openRectSet _ _ _ _)]
  refine l2NormSqOn_congr (measurableSet_openRectSet _ _ _ _) fun p hp ↦ ?_
  rw [partialDerivX_eq_of_hasC1ExtensionOn hEq hp]
  exact partialDerivX_sub
    ((hv1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1)
    (((contDiff_lagrangeInterp2D (n := 1) k _ _ _ _ v).comp
      (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1)

/-- Identification of the cellwise `∂_y` interpolation error with local `lagrangeInterp2D`. -/
theorem cell_dy_err_eq_local {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i j : ℕ} (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ} (hv1 : ContDiff ℝ 1 v) :
    l2NormSqOn (T.rect i j) (partialDerivY (fun p ↦ v p - T.lagrangeInterp k v p)) =
      l2NormSqOn (rectSet (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)))
        (fun p ↦ partialDerivY v p -
          partialDerivY (lagrangeInterp2D k (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)) v) p) := by
  have hEq := T.rect_eq_rectSet i j ▸ sub_interp_eqOn_rect hT hk hi hj v
  rw [T.rect_eq_rectSet, l2NormSqOn_congr_set (rectSet_ae_eq_openRectSet _ _ _ _),
    l2NormSqOn_congr_set (rectSet_ae_eq_openRectSet _ _ _ _)]
  refine l2NormSqOn_congr (measurableSet_openRectSet _ _ _ _) fun p hp ↦ ?_
  rw [partialDerivY_eq_of_hasC1ExtensionOn hEq hp]
  exact partialDerivY_sub
    ((hv1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2)
    (((contDiff_lagrangeInterp2D (n := 1) k _ _ _ _ v).comp
      (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2)

/-- Inverse-free `C^1` cellwise `∂_x` Lagrange error bound from `|∂_x v| ≤ M` on `T.rect i j`. -/
theorem cell_dx_err_le_of_c1 {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i j : ℕ} (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ} (hv1 : ContDiff ℝ (1 : ℕ) v)
    {M : ℝ} (hM : ∀ p ∈ T.rect i j, |partialDerivX v p| ≤ M) :
    l2NormSqOn (T.rect i j) (partialDerivX (fun p ↦ v p - T.lagrangeInterp k v p)) ≤
      (1 + c1Deriv2DConst k) ^ 2 * T.hx i * T.hy j * M ^ 2 := by
  have hx_lt := hT.x_lt_x (lt_add_one i) hi; have hy_lt := hT.y_lt_y (lt_add_one j) hj
  rw [cell_dx_err_eq_local hT hk hi hj hv1]
  refine (l2NormSqOn_rectSet_le_of_forall_abs_le (M := (1 + c1Deriv2DConst k) * M)
    hx_lt.le hy_lt.le fun p hp ↦ ?_).trans_eq (by rw [TensorMesh.hx_def, TensorMesh.hy_def]; ring)
  have hI := abs_partialDerivX_lagrangeInterp2D_le_of_le k hx_lt hy_lt hv1
    (fun q hq ↦ hM q (T.rect_eq_rectSet i j ▸ hq)) hp
  exact (abs_sub _ _).trans (by linarith [hM p (T.rect_eq_rectSet i j ▸ hp)])

/-- Inverse-free `C^1` cellwise `∂_y` Lagrange error bound from `|∂_y v| ≤ M` on `T.rect i j`. -/
theorem cell_dy_err_le_of_c1 {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i j : ℕ} (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ} (hv1 : ContDiff ℝ (1 : ℕ) v)
    {M : ℝ} (hM : ∀ p ∈ T.rect i j, |partialDerivY v p| ≤ M) :
    l2NormSqOn (T.rect i j) (partialDerivY (fun p ↦ v p - T.lagrangeInterp k v p)) ≤
      (1 + c1Deriv2DConst k) ^ 2 * T.hx i * T.hy j * M ^ 2 := by
  have hx_lt := hT.x_lt_x (lt_add_one i) hi; have hy_lt := hT.y_lt_y (lt_add_one j) hj
  rw [cell_dy_err_eq_local hT hk hi hj hv1]
  refine (l2NormSqOn_rectSet_le_of_forall_abs_le (M := (1 + c1Deriv2DConst k) * M)
    hx_lt.le hy_lt.le fun p hp ↦ ?_).trans_eq (by rw [TensorMesh.hx_def, TensorMesh.hy_def]; ring)
  have hI := abs_partialDerivY_lagrangeInterp2D_le_of_le k hx_lt hy_lt hv1
    (fun q hq ↦ hM q (T.rect_eq_rectSet i j ▸ hq)) hp
  exact (abs_sub _ _).trans (by linarith [hM p (T.rect_eq_rectSet i j ▸ hp)])

private lemma l2NormSqOn_sub_le_two {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hK : IsCompact D)
    {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    l2NormSqOn D (fun p ↦ f p - g p) ≤ 2 * l2NormSqOn D f + 2 * l2NormSqOn D g := by
  have hfi : IntegrableOn (fun p ↦ f p ^ 2) D := (hf.pow 2).continuousOn.integrableOn_compact hK
  have hgi : IntegrableOn (fun p ↦ g p ^ 2) D := (hg.pow 2).continuousOn.integrableOn_compact hK
  have hfgi : IntegrableOn (fun p ↦ (f p - g p) ^ 2) D :=
    ((hf.sub hg).pow 2).continuousOn.integrableOn_compact hK
  refine (setIntegral_mono_on hfgi ((hfi.const_mul 2).add (hgi.const_mul 2)) hD fun p _ ↦ by
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f p + g p)]).trans_eq ?_
  change (∫ p in D, (fun q ↦ 2 * f q ^ 2) p + (fun q ↦ 2 * g q ^ 2) p) = _
  rw [integral_add (hfi.const_mul 2) (hgi.const_mul 2), integral_const_mul, integral_const_mul,
    l2NormSqOn_def, l2NormSqOn_def]

private lemma cell_dx_err_le_ciarlet {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i j : ℕ} (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) v) {M : ℝ} (hM : ∀ p ∈ T.rect i j, |v p| ≤ M) :
    l2NormSqOn (T.rect i j) (partialDerivX (fun p ↦ v p - T.lagrangeInterp k v p)) ≤
      2 * l2NormSqOn (T.rect i j) (partialDerivX v) + 2 * ciarletInv1DConst k *
        ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 * (T.hx i)⁻¹ * T.hy j * M ^ 2 := by
  have hx := hT.x_lt_x (lt_add_one i) hi; have hy := hT.y_lt_y (lt_add_one j) hj
  have hsp := l2NormSqOn_sub_le_two (D := rectSet (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)))
    (measurableSet_rectSet _ _ _ _) (isCompact_rectSet _ _ _ _)
    (contDiff_partialDerivX (m := 1) hv).continuous (contDiff_partialDerivX (m := 0)
      (contDiff_lagrangeInterp2D (n := 1) k (T.x i) (T.x (i + 1))
        (T.y j) (T.y (j + 1)) v)).continuous
  have hinv := l2NormSqOn_partialDerivX_le_linf_of_isQkOn k hx hy
    (isQkOn_lagrangeInterp2D k _ _ _ _ v _) fun p hp ↦ abs_lagrangeInterp2D_le (k := k) hx hy
      (fun s t ↦ hM _ (T.rect_eq_rectSet i j ▸ rectNode_mem_rectSet k hx.le hy.le s t)) hp
  rw [← T.hx_def i, ← T.hy_def j, mul_pow] at hinv
  rw [cell_dx_err_eq_local hT hk hi hj (hv.of_le (by norm_num)), T.rect_eq_rectSet]
  linarith [show 2 * (ciarletInv1DConst k * (T.hx i)⁻¹ * T.hy j *
    (((k + 1 : ℝ) ^ 2 * refBasisLinfConst k ^ 2) ^ 2 * M ^ 2)) = 2 * ciarletInv1DConst k *
    ((k + 1 : ℝ) ^ 2 * refBasisLinfConst k ^ 2) ^ 2 * (T.hx i)⁻¹ * T.hy j * M ^ 2 by ring]

private lemma cell_dy_err_le_ciarlet {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i j : ℕ} (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) v) {M : ℝ} (hM : ∀ p ∈ T.rect i j, |v p| ≤ M) :
    l2NormSqOn (T.rect i j) (partialDerivY (fun p ↦ v p - T.lagrangeInterp k v p)) ≤
      2 * l2NormSqOn (T.rect i j) (partialDerivY v) + 2 * ciarletInv1DConst k *
        ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 * T.hx i * (T.hy j)⁻¹ * M ^ 2 := by
  have hx := hT.x_lt_x (lt_add_one i) hi; have hy := hT.y_lt_y (lt_add_one j) hj
  have hsp := l2NormSqOn_sub_le_two (D := rectSet (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)))
    (measurableSet_rectSet _ _ _ _) (isCompact_rectSet _ _ _ _)
    (contDiff_partialDerivY (m := 1) hv).continuous (contDiff_partialDerivY (m := 0)
      (contDiff_lagrangeInterp2D (n := 1) k (T.x i) (T.x (i + 1))
        (T.y j) (T.y (j + 1)) v)).continuous
  have hinv := l2NormSqOn_partialDerivY_le_linf_of_isQkOn k hx hy
    (isQkOn_lagrangeInterp2D k _ _ _ _ v _) fun p hp ↦ abs_lagrangeInterp2D_le (k := k) hx hy
      (fun s t ↦ hM _ (T.rect_eq_rectSet i j ▸ rectNode_mem_rectSet k hx.le hy.le s t)) hp
  rw [← T.hx_def i, ← T.hy_def j, mul_pow] at hinv
  rw [cell_dy_err_eq_local hT hk hi hj (hv.of_le (by norm_num)), T.rect_eq_rectSet]
  linarith [show 2 * (ciarletInv1DConst k * T.hx i * (T.hy j)⁻¹ *
    (((k + 1 : ℝ) ^ 2 * refBasisLinfConst k ^ 2) ^ 2 * M ^ 2)) = 2 * ciarletInv1DConst k *
    ((k + 1 : ℝ) ^ 2 * refBasisLinfConst k ^ 2) ^ 2 * T.hx i * (T.hy j)⁻¹ * M ^ 2 by ring]

private lemma integral_exp_neg_mul_le {a x₀ x₁ : ℝ} (ha : 0 < a) :
    (∫ x in x₀..x₁, Real.exp (-a * x)) ≤ a⁻¹ * Real.exp (-a * x₀) := by
  have hd : ∀ x ∈ Set.uIcc x₀ x₁,
      HasDerivAt (fun t ↦ -a⁻¹ * Real.exp (-a * t)) (Real.exp (-a * x)) x := fun x _ ↦
    ((((hasDerivAt_id' x).const_mul (-a)).exp).const_mul (-a⁻¹)).congr_deriv
      (by field_simp [ha.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable x₀ x₁)]
  linarith [mul_pos (inv_pos.mpr ha) (Real.exp_pos (-a * x₁))]

private lemma l2NormSqOn_rectSet_le_exp_x {ax bx ay by_ M a : ℝ}
    (hx : ax ≤ bx) (hy : ay ≤ by_) (ha : 0 < a) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hbd : ∀ p ∈ rectSet ax bx ay by_, |f p| ≤ M * Real.exp (-a * p.1)) :
    l2NormSqOn (rectSet ax bx ay by_) f ≤
      M ^ 2 * (by_ - ay) * (2 * a)⁻¹ * Real.exp (-(2 * a) * ax) := by
  have hfi : IntegrableOn (fun p ↦ f p ^ 2) (rectSet ax bx ay by_) :=
    (hf.pow 2).continuousOn.integrableOn_compact (isCompact_rectSet ax bx ay by_)
  have hgi : IntegrableOn (fun p : ℝ × ℝ ↦ M ^ 2 * Real.exp (-(2 * a) * p.1))
      (rectSet ax bx ay by_) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).continuousOn.integrableOn_compact
      (isCompact_rectSet ax bx ay by_)
  have hmono := setIntegral_mono_on hfi hgi (measurableSet_rectSet ax bx ay by_) fun p hp ↦ by
    rw [← sq_abs (f p)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hbd p hp) 2).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
  rw [← l2NormSqOn_def, setIntegral_rectSet_eq_iterated hx hy hgi] at hmono
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    at hmono
  have h2a := integral_exp_neg_mul_le (x₀ := ax) (x₁ := bx) (by positivity : 0 < 2 * a)
  nlinarith [mul_le_mul_of_nonneg_left h2a (mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hy))]

private lemma l2NormSqOn_rectSet_le_exp_y {ax bx ay by_ M b : ℝ}
    (hx : ax ≤ bx) (hy : ay ≤ by_) (hb : 0 < b) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hbd : ∀ p ∈ rectSet ax bx ay by_, |f p| ≤ M * Real.exp (-b * p.2)) :
    l2NormSqOn (rectSet ax bx ay by_) f ≤
      M ^ 2 * (bx - ax) * (2 * b)⁻¹ * Real.exp (-(2 * b) * ay) := by
  have hswap := l2NormSqOn_rectSet_le_exp_x hy hx hb (f := f ∘ Prod.swap)
    (hf.comp continuous_swap) fun p hp ↦
      hbd p.swap (by rw [mem_rectSet_iff] at hp ⊢; exact ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩)
  rwa [← preimage_swap_rectSet ax bx ay by_, l2NormSqOn_comp_swap] at hswap

/-- Coarse-region horizontal exponential tail bound for `¬ i ≤ N / 4 - 2`. -/
theorem coarse_exp_x_le {N k i j : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (hsymm : SymmMeshParams N k tau p delta muA muB ε₁) (hi : i < N) (hi_c : ¬ i ≤ N / 4 - 2) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    Real.exp (-p * muA * T.x i) ≤ (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) ∧
      ∀ q ∈ T.rect i j, Real.exp (-p * muA * q.1) ≤ (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
  intro T; have hN8 := hsymm.N_ge_eight; have hp0 := hsymm.p_pos; have hmA := hsymm.muA_pos
  have hxi : T.x (N / 4 - 1) ≤ T.x i :=
    hsymm.isRegular.x_le_x (by omega) (by rw [bakhvalovMesh_N]; exact hi.le)
  have h0 : Real.exp (-p * muA * T.x i) ≤ (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) :=
    (Real.exp_le_exp.mpr (by nlinarith [mul_pos hp0 hmA])).trans hsymm.exp_x_left_trans
  exact ⟨h0, fun q hq ↦ (exp_x_mono_on_rect hp0 hmA hq).trans h0⟩

/-- Coarse-region vertical exponential tail bound for `¬ j ≤ N / 4 - 2`. -/
theorem coarse_exp_y_le {N k i j : ℕ} {tau p delta muA muB ε₁ c0 : ℝ}
    (hsymm : SymmMeshParams N k tau p delta muA muB ε₁) (hc0 : 0 < c0)
    (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ)) (hj : j < N) (hj_c : ¬ j ≤ N / 4 - 2) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    Real.exp (-delta * T.y j / Real.sqrt ε₁) ≤ (Real.sqrt c0 + 4) ^ tau * (N : ℝ) ^ (-tau) ∧
      ∀ q ∈ T.rect i j,
        Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤ (Real.sqrt c0 + 4) ^ tau * (N : ℝ) ^ (-tau) := by
  intro T; have hN8 := hsymm.N_ge_eight; have hd := hsymm.delta_pos
  have hyj : T.y (N / 4 - 1) ≤ T.y j :=
    hsymm.isRegular.y_le_y (by omega) (by rw [bakhvalovMesh_N]; exact hj.le)
  have h0 : Real.exp (-delta * T.y j / Real.sqrt ε₁) ≤
      (Real.sqrt c0 + 4) ^ tau * (N : ℝ) ^ (-tau) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith)
      (Real.sqrt_nonneg ε₁))).trans (hsymm.exp_y_bottom_trans hc0 hε)
  exact ⟨h0, fun q hq ↦ (exp_y_mono_on_rect ε₁ hd hq).trans h0⟩

/-- Coarse-cell `L^2` Lagrange error bound from `|v| ≤ C_u * G * N^{-τ}`. -/
theorem coarse_cell_l2_le {T : TensorMesh} (hT : T.IsRegular) {k N i j : ℕ}
    (hk : 1 ≤ k) (hN : 0 < N) {tau C_u G : ℝ} (htau : ((k + 1 : ℕ) : ℝ) ≤ tau)
    (hCu : 0 ≤ C_u) (hG : 0 ≤ G) (hi : i < T.N) (hj : j < T.N) {v : ℝ × ℝ → ℝ}
    (hv : ∀ q ∈ T.rect i j, |v q| ≤ C_u * G * (N : ℝ) ^ (-tau)) :
    l2NormSqOn (T.rect i j) (fun q ↦ v q - T.lagrangeInterp k v q) ≤
      ((1 + (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) * G * C_u) ^ 2 *
        ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 * cellWeight T i j := by
  have hM : ∀ q ∈ T.rect i j, |v q| ≤ C_u * G * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := fun q hq ↦
    (hv q hq).trans (mul_le_mul_of_nonneg_left (rpow_neg_le_of_le hN htau) (mul_nonneg hCu hG))
  refine (cell_l2_err_le_of_linf hT hk hi hj hM).trans ?_
  refine ((by ring : _ = ((1 + (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) * G * C_u) ^ 2 *
    ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 * (T.hx i * T.hy j)).trans_le ?_)
  exact mul_le_mul_of_nonneg_left (hx_hy_le_cellWeight hT hi hj) (by positivity)

theorem sq_N_mul_rpow_neg_tau_sq_le {N k : ℕ} {tau : ℝ} (hN : 0 < N)
    (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) :
    (N : ℝ) ^ 2 * ((N : ℝ) ^ (-tau)) ^ 2 ≤ ((N : ℝ) ^ (-(k : ℝ))) ^ 2 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (N : ℝ) * (N : ℝ) ^ (-tau) ≤ (N : ℝ) ^ (-(k : ℝ)) := by
    calc (N : ℝ) * (N : ℝ) ^ (-tau)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-tau) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (1 + -tau) := (Real.rpow_add hNp 1 (-tau)).symm
      _ ≤ (N : ℝ) ^ (-(k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by push_cast at htau; linarith)
  exact (mul_pow (N : ℝ) ((N : ℝ) ^ (-tau)) 2).symm.trans_le
    (pow_le_pow_left₀ (by positivity) h1 2)

/-- Coarse-`x` Ciarlet inverse-estimate `∂_x` cell error bound for `¬ i ≤ N / 4 - 2`. -/
theorem coarse_x_dx_ciarlet {N k i j : ℕ} {tau p delta muA muB ε₁ C_y : ℝ}
    (hsymm : SymmMeshParams N k tau p delta muA muB ε₁)
    (hi : i < N) (hj : j < N) (hi_c : ¬ i ≤ N / 4 - 2) (hCy : 0 ≤ C_y)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v)
    (hv0 : ∀ q ∈ (bakhvalovMesh N tau p delta muA muB ε₁).rect i j,
      |v q| ≤ C_y * Real.exp (-p * muA * q.1))
    (hv1 : ∀ q ∈ (bakhvalovMesh N tau p delta muA muB ε₁).rect i j,
      |partialDerivX v q| ≤ C_y * muA * Real.exp (-p * muA * q.1)) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    let K_cx := (p⁻¹ + 2 * ciarletInv1DConst k *
      ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 * (min (tau / (2 * p)) 1)⁻¹) *
      ((5 : ℝ) ^ tau) ^ 2
    l2NormSqOn (T.rect i j) (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
      K_cx * max muA muB * (N : ℝ) * ((N : ℝ) ^ (-tau)) ^ 2 * (T.hy j * C_y ^ 2) := by
  intro T K_cx; have hN8 := hsymm.N_ge_eight; have hk := hsymm.k_ge_one; have htau := hsymm.tau_ge
  have hp0 := hsymm.p_pos; have hmA := hsymm.muA_pos; have hT := hsymm.isRegular
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have hiN : i < T.N := by rw [bakhvalovMesh_N]; exact hi
  have hjN : j < T.N := by rw [bakhvalovMesh_N]; exact hj
  have hv2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) v := hv.of_le (by norm_cast; omega)
  rcases coarse_exp_x_le (j := j) hsymm hi hi_c with ⟨hex0, hexq⟩
  have hM : ∀ q ∈ T.rect i j, |v q| ≤ C_y * ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) := fun q hq ↦
    (hv0 q hq).trans (mul_le_mul_of_nonneg_left (hexq q hq) hCy)
  have hci := cell_dx_err_le_ciarlet hT hk hiN hjN hv2 hM
  have hex_int : 2 * l2NormSqOn (T.rect i j) (partialDerivX v) ≤
      p⁻¹ * ((5 : ℝ) ^ tau) ^ 2 * max muA muB * (N : ℝ) * ((N : ℝ) ^ (-tau)) ^ 2 *
        (T.hy j * C_y ^ 2) := by
    have h1 := l2NormSqOn_rectSet_le_exp_x (hT.x_lt_x (lt_add_one i) hiN).le
      (hT.y_lt_y (lt_add_one j) hjN).le (mul_pos hp0 hmA)
      (contDiff_partialDerivX (m := 1) hv2).continuous
      fun q hq ↦ by simpa only [neg_mul] using hv1 q (T.rect_eq_rectSet i j ▸ hq)
    rw [← T.rect_eq_rectSet, ← TensorMesh.hy_def,
      show Real.exp (-(2 * (p * muA)) * T.x i) = (Real.exp (-p * muA * T.x i)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring] at h1
    have h1' : 2 * l2NormSqOn (T.rect i j) (partialDerivX v) ≤
        p⁻¹ * muA * (T.hy j * C_y ^ 2) * ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) ^ 2 := by
      refine ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq ?_).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hex0 2)
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) hmA.le)
            (mul_nonneg (hT.hy_pos hjN).le (sq_nonneg C_y))))
      dsimp only [T]; field_simp [hp0.ne', hmA.ne']
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hfac : muA ≤ max muA muB * (N : ℝ) := by
      simpa only [mul_one] using
        mul_le_mul (le_max_left _ _) hN1 zero_le_one (hmA.le.trans (le_max_left _ _))
    have hW : 0 ≤ p⁻¹ * (T.hy j * C_y ^ 2) * ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) ^ 2 :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le)
        (mul_nonneg (hT.hy_pos hjN).le (sq_nonneg C_y))) (sq_nonneg _)
    exact h1'.trans (((by ring : p⁻¹ * muA * (T.hy j * C_y ^ 2) *
        ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) ^ 2 =
      muA * (p⁻¹ * (T.hy j * C_y ^ 2) * ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) ^ 2)).trans_le
        (mul_le_mul_of_nonneg_right hfac hW)).trans_eq (by ring))
  have hinv_hx : (T.hx i)⁻¹ ≤ (min (tau / (2 * p)) 1)⁻¹ * max muA muB * (N : ℝ) := by
    have hm_pos : 0 < min (tau / (2 * p)) 1 := lt_min (by positivity) zero_lt_one
    have hmx_pos : 0 < max muA muB := hmA.trans_le (le_max_left _ _)
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    exact (inv_anti₀ (by positivity) (hsymm.hx_bounds hi).1).trans_eq
      (by field_simp [hm_pos.ne', hmx_pos.ne', hNp.ne'])
  have hcpos := ciarletInv1DConst_pos k
  have hci_term : 2 * ciarletInv1DConst k * ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 *
      (T.hx i)⁻¹ * T.hy j * (C_y * ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau))) ^ 2 ≤
      2 * ciarletInv1DConst k * ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 *
        (min (tau / (2 * p)) 1)⁻¹ * ((5 : ℝ) ^ tau) ^ 2 * max muA muB * (N : ℝ) *
        ((N : ℝ) ^ (-tau)) ^ 2 * (T.hy j * C_y ^ 2) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_hx (by positivity)) (hT.hy_pos hjN).le)
      (sq_nonneg _)).trans_eq (by dsimp only [T]; ring)
  exact hci.trans ((add_le_add hex_int hci_term).trans_eq (by dsimp [T, K_cx]; ring))

/-- Coarse-`y` Ciarlet inverse-estimate `∂_y` cell error bound for `¬ j ≤ N / 4 - 2`. -/
theorem coarse_y_dy_ciarlet {N k i j : ℕ} {tau p delta muA muB ε₁ c0 C_u : ℝ}
    (hsymm : SymmMeshParams N k tau p delta muA muB ε₁) (hc0 : 0 < c0)
    (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ))
    (hi : i < N) (hj : j < N) (hj_c : ¬ j ≤ N / 4 - 2) (hCu : 0 ≤ C_u)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v)
    (hv0 : ∀ q ∈ (bakhvalovMesh N tau p delta muA muB ε₁).rect i j,
      |v q| ≤ C_u * Real.exp (-delta * q.2 / Real.sqrt ε₁))
    (hv1 : ∀ q ∈ (bakhvalovMesh N tau p delta muA muB ε₁).rect i j,
      |partialDerivY v q| ≤ C_u * (Real.sqrt ε₁)⁻¹ * Real.exp (-delta * q.2 / Real.sqrt ε₁)) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    let K_cy := (delta⁻¹ + 2 * ciarletInv1DConst k *
      ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 * (delta / tau)) *
      ((Real.sqrt c0 + 4) ^ tau) ^ 2
    l2NormSqOn (T.rect i j) (partialDerivY (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
      K_cy * (Real.sqrt ε₁)⁻¹ * C_u ^ 2 * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
        (T.hx i * (N : ℝ)⁻¹) := by
  intro T K_cy; have hN8 := hsymm.N_ge_eight; have hk := hsymm.k_ge_one; have htau := hsymm.tau_ge
  have hd := hsymm.delta_pos; have hε₁ := hsymm.eps1_pos; have hT := hsymm.isRegular
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have hsε : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hiN : i < T.N := by rw [bakhvalovMesh_N]; exact hi
  have hjN : j < T.N := by rw [bakhvalovMesh_N]; exact hj
  have hhx_pos := hT.hx_pos hiN
  have hv2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) v := hv.of_le (by norm_cast; omega)
  rcases coarse_exp_y_le (i := i) hsymm hc0 hε hj hj_c with ⟨hey0, heyq⟩
  set Gc := (Real.sqrt c0 + 4) ^ tau
  have hM : ∀ q ∈ T.rect i j, |v q| ≤ C_u * (Gc * (N : ℝ) ^ (-tau)) := fun q hq ↦
    (hv0 q hq).trans (mul_le_mul_of_nonneg_left (heyq q hq) hCu)
  have hci := cell_dy_err_le_ciarlet hT hk hiN hjN hv2 hM
  have hey_int : 2 * l2NormSqOn (T.rect i j) (partialDerivY v) ≤
      delta⁻¹ * Gc ^ 2 * (Real.sqrt ε₁)⁻¹ * C_u ^ 2 * ((N : ℝ) ^ 2 * ((N : ℝ) ^ (-tau)) ^ 2) *
        (T.hx i * (N : ℝ)⁻¹) := by
    have h1 := l2NormSqOn_rectSet_le_exp_y (hT.x_lt_x (lt_add_one i) hiN).le
      (hT.y_lt_y (lt_add_one j) hjN).le (div_pos hd hsε)
      (contDiff_partialDerivY (m := 1) hv2).continuous fun q hq ↦ by
        rw [show -(delta / Real.sqrt ε₁) * q.2 = -delta * q.2 / Real.sqrt ε₁ by ring]
        exact hv1 q (T.rect_eq_rectSet i j ▸ hq)
    rw [← T.rect_eq_rectSet, ← TensorMesh.hx_def,
      show Real.exp (-(2 * (delta / Real.sqrt ε₁)) * T.y j) =
        (Real.exp (-delta * T.y j / Real.sqrt ε₁)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring] at h1
    have h1' : 2 * l2NormSqOn (T.rect i j) (partialDerivY v) ≤
        delta⁻¹ * (Real.sqrt ε₁)⁻¹ * (T.hx i * C_u ^ 2) * (Gc * (N : ℝ) ^ (-tau)) ^ 2 := by
      refine ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq ?_).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hey0 2) (by positivity))
      dsimp only [T]; field_simp [hd.ne', hsε.ne']
    have hN1 : (1 : ℝ) ≤ N ^ 2 * (N : ℝ)⁻¹ := by
      rw [sq, mul_assoc, mul_inv_cancel₀ hNp.ne', mul_one]; exact_mod_cast (by omega : 1 ≤ N)
    have hW : 0 ≤ delta⁻¹ * (Real.sqrt ε₁)⁻¹ * (T.hx i * C_u ^ 2) *
        (Gc * (N : ℝ) ^ (-tau)) ^ 2 := by positivity
    exact h1'.trans (((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hN1 hW)).trans_eq
      (by ring))
  have hinv_hy : (T.hy j)⁻¹ ≤ (delta / tau) * (Real.sqrt ε₁)⁻¹ * (N : ℝ) :=
    (inv_anti₀ (by positivity) (hsymm.hy_bounds hj).1).trans_eq
      (by field_simp [hd.ne', htau0.ne', hsε.ne', hNp.ne'])
  have hcpos := ciarletInv1DConst_pos k
  have hci_term : 2 * ciarletInv1DConst k * ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 *
      T.hx i * (T.hy j)⁻¹ * (C_u * (Gc * (N : ℝ) ^ (-tau))) ^ 2 ≤
      2 * ciarletInv1DConst k * ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 *
        (delta / tau) * Gc ^ 2 * (Real.sqrt ε₁)⁻¹ * C_u ^ 2 *
        ((N : ℝ) ^ 2 * ((N : ℝ) ^ (-tau)) ^ 2) * (T.hx i * (N : ℝ)⁻¹) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_hy (mul_nonneg (by positivity) hhx_pos.le))
      (sq_nonneg _)).trans_eq (by dsimp only [T]; field_simp [hNp.ne'])
  have hcomb : l2NormSqOn (T.rect i j) (partialDerivY (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
      K_cy * (Real.sqrt ε₁)⁻¹ * C_u ^ 2 * ((N : ℝ) ^ 2 * ((N : ℝ) ^ (-tau)) ^ 2) *
        (T.hx i * (N : ℝ)⁻¹) :=
    hci.trans ((add_le_add hey_int hci_term).trans_eq (by dsimp [T, K_cy]; ring))
  exact hcomb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sq_N_mul_rpow_neg_tau_sq_le (by omega) htau) (by positivity))
    (mul_nonneg (hT.hx_pos hiN).le (inv_nonneg.mpr hNp.le)))

theorem rect_exp_le_one {T : TensorMesh} (hT : T.IsRegular) {i j : ℕ}
    (hi : i < T.N) (hj : j < T.N) {p muA delta : ℝ} (ε₁ : ℝ)
    (hp : 0 ≤ p) (hmu : 0 ≤ muA) (hd : 0 ≤ delta) {q : ℝ × ℝ} (hq : q ∈ T.rect i j) :
    Real.exp (-p * muA * q.1) ≤ 1 ∧ Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤ 1 := by
  rcases mem_unitSquareClosed_iff.mp (hT.rect_subset_unitSquareClosed hi hj hq) with
    ⟨hq1, _, hq2, _⟩
  exact ⟨Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hp hmu]),
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.sqrt_nonneg ε₁))⟩

theorem sq_mul_le_add_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 * c ^ 2 ≤ ((a + b) * (c + 1)) ^ 2 ∧ b ^ 2 * c ^ 2 ≤ ((a + b) * (c + 1)) ^ 2 :=
  ⟨(mul_pow a c 2).symm.trans_le (pow_le_pow_left₀ (mul_nonneg ha hc) (by nlinarith) 2),
    (mul_pow b c 2).symm.trans_le (pow_le_pow_left₀ (mul_nonneg hb hc) (by nlinarith) 2)⟩

end LayerCellHelpers

end Papers.arxiv_2011_12718
end
