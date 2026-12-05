module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import PaperLib.NumericalAnalysis.AnisotropicLagrange.ApelError
public import PaperLib.NumericalAnalysis.AnisotropicLagrange.PiecewiseIBP
public import Papers.arxiv_2011_12718.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite Element Method and Layer-Adapted Interpolation (`arXiv:2011.12718v1`, §§3.2, 4)

Formalizes the weak formulation on `H_0^1((0, 1)²)` and on the conforming piecewise-`\mathcal{Q}_k`
finite element space `V^N`, variational consistency, energy-norm coercivity
(`\eqref{eq:coercivity}`), discrete existence and uniqueness (`\eqref{eq:FE-1d}`), Galerkin
orthogonality, the Zhang–Lv layer-adapted interpolant `\Pi u` (`\eqref{eq:Interpolation-u}`–
`\eqref{eq:piu}`) with strip localization identities, and Lemma 5 (`\label{eq:Interpolation-error}`)
with nodal basis norm bounds.

## Main declarations
- Weak form & consistency: `TwoParamCoeffs.bilinearForm`, `TwoParamCoeffs.w1p0BilinearForm`,
  `TwoParamCoeffs.IsWeakSolutionW1p0`, `TwoParamCoeffs.w1p0BilinearForm_finiteElementToW1p0`,
  `TwoParamCoeffs.bilinearForm_eq_l2Inner_of_isClassicalSolution`.
- Coercivity & discrete FEM: `TwoParamCoeffs.IsDiscreteFEMSolution`,
  `TwoParamCoeffs.coercivity_bilinearForm`, `eq_zero_on_unitSquareClosed_of_energyNormSq_le_zero`,
  `TwoParamCoeffs.exists_isDiscreteFEMSolution`,
  `TwoParamCoeffs.isDiscreteFEMSolution_unique_on_unitSquareClosed`,
  `TwoParamCoeffs.isDiscreteFEMSolution_unique_zeroExtended`, `TwoParamCoeffs.femSolution`,
  `TwoParamCoeffs.galerkin_orthogonality`, `TwoParamCoeffs.bilinearForm_sub_femSolution_eq`.
- Modified interpolant: `projP`, `projTheta`, `piMod`, `zhangLvInterp`, `projP_sub_projTheta_eq`,
  `projP_sub_projTheta_memFiniteElementSpace`, `zhangLvInterp_eq_lagrangeInterp_sub`,
  `zhangLvInterp_memFiniteElementSpace`, `piMod_eq_lagrangeInterp_of_le_left`,
  `piMod_eq_lagrangeInterp_of_ge_right`, `piMod_eq_on_transition_right`,
  `piMod_eq_on_transition_left`.
- Lemma 5 & basis bounds: `l2NormSqOn_sub_lagrangeInterp_rect_le`,
  `l2NormSqOn_partialDerivX_sub_lagrangeInterp_rect_le`,
  `l2NormSqOn_partialDerivY_sub_lagrangeInterp_rect_le`, `l2NormOn_sub_lagrangeInterp_rect_le`,
  `l2NormOn_partialDerivX_sub_lagrangeInterp_rect_le`,
  `l2NormOn_partialDerivY_sub_lagrangeInterp_rect_le`, `l2NormSqOn_hat2D_rect_le`,
  `l2NormSqOn_partialDerivX_hat2D_rect_le`, `l2NormSqOn_partialDerivY_hat2D_rect_le`,
  `energyNormSqOn_hat2D_rect_le`.

## Source correspondence
- `V6-11-20.tex`: §3.2 (`\eqref{eq:weak form-1d}`–
  `\eqref{eq:bilinear form}`, `\eqref{eq:FE-1d}`, `\eqref{eq:coercivity}`) and §4 setup
  (`\eqref{eq:Interpolation-u}`–`\eqref{eq:piu}`, Lemma 5 `\label{eq:Interpolation-error}`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set
open scoped InnerProductSpace

/-! ### 1. Bilinear Form, $H_0^1(\Omega)$ Weak Formulation, and Variational Consistency -/

section WeakForm

/-- Bilinear form `a(u, v) = ε₁ (∇u, ∇v) + (ε₂ b u_x + c u, v)` on `(0, 1)²`. -/
def TwoParamCoeffs.bilinearForm (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (u v : ℝ × ℝ → ℝ) : ℝ :=
  ε₁ * gradInner u v + l2Inner (fun p ↦ ε₂ * M.b p.1 * partialDerivX u p + M.c p.1 * u p) v
theorem TwoParamCoeffs.bilinearForm_def (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (u v : ℝ × ℝ → ℝ) :
    M.bilinearForm ε₁ ε₂ u v =
      ε₁ * gradInner u v +
        l2Inner (fun p ↦ ε₂ * M.b p.1 * partialDerivX u p + M.c p.1 * u p) v := rfl
@[simp] theorem TwoParamCoeffs.bilinearForm_zero_left (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ)
    (v : ℝ × ℝ → ℝ) : M.bilinearForm ε₁ ε₂ 0 v = 0 := by
  rw [bilinearForm_def, gradInner_def, gradInnerOn_zero_left, mul_zero, zero_add,
    show (fun p : ℝ × ℝ ↦ ε₂ * M.b p.1 * partialDerivX 0 p + M.c p.1 * (0 : ℝ × ℝ → ℝ) p) = 0 from
      funext fun _ ↦ by simp, l2Inner_def, l2InnerOn_zero_left]
@[simp] theorem TwoParamCoeffs.bilinearForm_zero_right (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ)
    (u : ℝ × ℝ → ℝ) : M.bilinearForm ε₁ ε₂ u 0 = 0 := by
  rw [bilinearForm_def, gradInner_def, gradInnerOn_zero_right, mul_zero, zero_add,
    l2Inner_def, l2InnerOn_zero_right]

private lemma integrableOn_open_of_cont {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f unitSquareClosed) :
    IntegrableOn f unitSquareOpen volume :=
  (hf.integrableOn_compact isCompact_unitSquareClosed).mono_set
    unitSquareOpen_subset_unitSquareClosed
private lemma continuousOn_fst_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.1) unitSquareClosed :=
  hg.comp continuous_fst.continuousOn fun _ hp ↦
    ⟨(mem_unitSquareClosed_iff.mp hp).1, (mem_unitSquareClosed_iff.mp hp).2.1⟩
private lemma measurableSet_openRect (T : TensorMesh) (m n : ℕ) :
    MeasurableSet (T.openRect m n) := by
  rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
private lemma integrableOn_cell_congr {T : TensorMesh} (hT : T.IsRegular) {f : ℝ × ℝ → ℝ}
    (hf : ∀ m < T.N, ∀ n < T.N,
      ∃ g : ℝ × ℝ → ℝ, ContinuousOn g (T.rect m n) ∧ Set.EqOn g f (T.openRect m n)) :
    IntegrableOn f unitSquareOpen := by
  have hu : IntegrableOn f (⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.rect q.1 q.2) :=
    integrableOn_finset_iUnion.mpr fun q hq ↦ by
      obtain ⟨g, hg, hEq⟩ := hf q.1 (Finset.mem_range.mp (Finset.mem_product.mp hq).1)
        q.2 (Finset.mem_range.mp (Finset.mem_product.mp hq).2)
      have hsub : T.openRect q.1 q.2 ⊆ T.rect q.1 q.2 := by
        rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
        exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      exact (((hg.integrableOn_compact (T.isCompact_rect q.1 q.2)).mono_set hsub).congr_fun
        hEq (measurableSet_openRect T q.1 q.2)).mono_set_ae (T.rect_ae_eq_openRect q.1 q.2).subset
  exact (hT.unitSquareClosed_eq_biUnion_rect ▸ hu).mono_set unitSquareOpen_subset_unitSquareClosed
private lemma integrableOn_dX_mul_dX {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v) :
    IntegrableOn (fun p ↦ partialDerivX u p * partialDerivX v p) unitSquareOpen :=
  integrableOn_cell_congr hT fun m hm n hn ↦ by
    rcases hu.2 m hm n hn with ⟨gu, hgu, hEqu⟩; rcases hv.2 m hm n hn with ⟨gv, hgv, hEqv⟩
    refine ⟨_, ((contDiff_partialDerivX (m := 0) hgu).continuous.mul
      (contDiff_partialDerivX (m := 0) hgv).continuous).continuousOn, fun p hp ↦ ?_⟩
    rw [T.openRect_eq_openRectSet] at hp; rw [T.rect_eq_rectSet] at hEqu hEqv
    exact congrArg₂ (· * ·) (partialDerivX_eq_of_hasC1ExtensionOn hEqu hp).symm
      (partialDerivX_eq_of_hasC1ExtensionOn hEqv hp).symm
private lemma integrableOn_dY_mul_dY {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v) :
    IntegrableOn (fun p ↦ partialDerivY u p * partialDerivY v p) unitSquareOpen :=
  integrableOn_cell_congr hT fun m hm n hn ↦ by
    rcases hu.2 m hm n hn with ⟨gu, hgu, hEqu⟩; rcases hv.2 m hm n hn with ⟨gv, hgv, hEqv⟩
    refine ⟨_, ((contDiff_partialDerivY (m := 0) hgu).continuous.mul
      (contDiff_partialDerivY (m := 0) hgv).continuous).continuousOn, fun p hp ↦ ?_⟩
    rw [T.openRect_eq_openRectSet] at hp; rw [T.rect_eq_rectSet] at hEqu hEqv
    exact congrArg₂ (· * ·) (partialDerivY_eq_of_hasC1ExtensionOn hEqu hp).symm
      (partialDerivY_eq_of_hasC1ExtensionOn hEqv hp).symm
private lemma integrableOn_dX_mul_cont {T : TensorMesh} (hT : T.IsRegular)
    {u g : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hg : ContinuousOn g unitSquareClosed) :
    IntegrableOn (fun p ↦ partialDerivX u p * g p) unitSquareOpen :=
  integrableOn_cell_congr hT fun m hm n hn ↦ by
    rcases hu.2 m hm n hn with ⟨gu, hgu, hEqu⟩
    refine ⟨_, (contDiff_partialDerivX (m := 0) hgu).continuous.continuousOn.mul
      (hg.mono (hT.rect_subset_unitSquareClosed hm hn)), fun p hp ↦ ?_⟩
    rw [T.openRect_eq_openRectSet] at hp; rw [T.rect_eq_rectSet] at hEqu
    exact congrArg (· * g p) (partialDerivX_eq_of_hasC1ExtensionOn hEqu hp).symm
private lemma integrableOn_lowOrder_mul {M : TwoParamCoeffs} {T : TensorMesh} (hT : T.IsRegular)
    (ε₂ : ℝ) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) {u v : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v) :
    IntegrableOn (fun p ↦ (ε₂ * M.b p.1 * partialDerivX u p + M.c p.1 * u p) * v p)
      unitSquareOpen :=
  ((integrableOn_dX_mul_cont hT hu (g := fun p ↦ ε₂ * M.b p.1 * v p)
    ((continuousOn_const.mul (continuousOn_fst_Icc hb)).mul hv.1)).add
    (integrableOn_open_of_cont (f := fun p ↦ M.c p.1 * u p * v p)
      (((continuousOn_fst_Icc hc).mul hu.1).mul hv.1))).congr_fun
    (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_unitSquareOpen
private lemma partialDeriv_add_ae {T : TensorMesh} (hT : T.IsRegular)
    {u₁ u₂ : ℝ × ℝ → ℝ} (hu₁ : T.IsPiecewiseC1 u₁) (hu₂ : T.IsPiecewiseC1 u₂) :
    ∀ᵐ p ∂volume.restrict unitSquareOpen,
      partialDerivX (u₁ + u₂) p = partialDerivX u₁ p + partialDerivX u₂ p ∧
      partialDerivY (u₁ + u₂) p = partialDerivY u₁ p + partialDerivY u₂ p := by
  have h0 : volume (unitSquareClosed \
      (⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.openRect q.1 q.2)) = 0 := by
    rw [hT.unitSquareClosed_eq_biUnion_rect]
    refine measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ ?_) <|
      (measure_biUnion_null_iff (Finset.range T.N ×ˢ Finset.range T.N).countable_toSet).mpr
        fun q _ ↦ ae_subset.mp (T.rect_ae_eq_openRect q.1 q.2).subset
    simp only [Set.mem_iUnion, exists_prop] at hp1 hp2 ⊢
    rcases hp1 with ⟨q, hq, hpq⟩; exact ⟨q, hq, hpq, fun ho ↦ hp2 ⟨q, hq, ho⟩⟩
  rw [ae_restrict_iff' measurableSet_unitSquareOpen]
  filter_upwards [compl_mem_ae_iff.mpr h0] with p hp hpo
  have hp' : p ∈ ⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.openRect q.1 q.2 :=
    by_contra fun hnot ↦ hp ⟨unitSquareOpen_subset_unitSquareClosed hpo, hnot⟩
  simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, exists_prop, Prod.exists] at hp'
  rcases hp' with ⟨m, n, ⟨hm, hn⟩, hpmn⟩
  rcases hu₁.2 m hm n hn with ⟨g₁, hg₁, hEq₁⟩; rcases hu₂.2 m hm n hn with ⟨g₂, hg₂, hEq₂⟩
  rw [T.openRect_eq_openRectSet] at hpmn; rw [T.rect_eq_rectSet] at hEq₁ hEq₂
  have h12 : Set.EqOn (u₁ + u₂) (g₁ + g₂) (rectSet (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1))) :=
    fun _ hq ↦ congrArg₂ (· + ·) (hEq₁ hq) (hEq₂ hq)
  exact ⟨by
    rw [partialDerivX_eq_of_hasC1ExtensionOn h12 hpmn,
      partialDerivX_eq_of_hasC1ExtensionOn hEq₁ hpmn,
      partialDerivX_eq_of_hasC1ExtensionOn hEq₂ hpmn]
    exact partialDerivX_add
      ((hg₁.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1)
      ((hg₂.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1), by
    rw [partialDerivY_eq_of_hasC1ExtensionOn h12 hpmn,
      partialDerivY_eq_of_hasC1ExtensionOn hEq₁ hpmn,
      partialDerivY_eq_of_hasC1ExtensionOn hEq₂ hpmn]
    exact partialDerivY_add
      ((hg₁.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2)
      ((hg₂.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2)⟩
private lemma integral_split_ae {f f₁ f₂ : ℝ × ℝ → ℝ}
    (h₁ : IntegrableOn f₁ unitSquareOpen) (h₂ : IntegrableOn f₂ unitSquareOpen)
    (hae : ∀ᵐ p ∂volume.restrict unitSquareOpen, f p = f₁ p + f₂ p) :
    (∫ p in unitSquareOpen, f p) = (∫ p in unitSquareOpen, f₁ p) + ∫ p in unitSquareOpen, f₂ p :=
  (integral_congr_ae hae).trans (integral_add h₁ h₂)

/-- Left additivity of `TwoParamCoeffs.bilinearForm` on `T.IsPiecewiseC1` functions. -/
theorem TwoParamCoeffs.bilinearForm_add_left (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) (ε₁ ε₂ : ℝ) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) {u₁ u₂ v : ℝ × ℝ → ℝ}
    (hu₁ : T.IsPiecewiseC1 u₁) (hu₂ : T.IsPiecewiseC1 u₂) (hv : T.IsPiecewiseC1 v) :
    M.bilinearForm ε₁ ε₂ (u₁ + u₂) v =
      M.bilinearForm ε₁ ε₂ u₁ v + M.bilinearForm ε₁ ε₂ u₂ v := by
  have hd := partialDeriv_add_ae hT hu₁ hu₂
  simp only [bilinearForm_def, gradInner_def, gradInnerOn_def, l2Inner_def, l2InnerOn_def]
  have hx := integral_split_ae (integrableOn_dX_mul_dX hT hu₁ hv) (integrableOn_dX_mul_dX hT hu₂ hv)
    (hd.mono fun p hp ↦ show partialDerivX (u₁ + u₂) p * partialDerivX v p = _ by
      rw [hp.1, add_mul])
  have hy := integral_split_ae (integrableOn_dY_mul_dY hT hu₁ hv) (integrableOn_dY_mul_dY hT hu₂ hv)
    (hd.mono fun p hp ↦ show partialDerivY (u₁ + u₂) p * partialDerivY v p = _ by
      rw [hp.2, add_mul])
  have hl := integral_split_ae (integrableOn_lowOrder_mul hT ε₂ hb hc hu₁ hv)
    (integrableOn_lowOrder_mul hT ε₂ hb hc hu₂ hv)
    (hd.mono fun p hp ↦ show (ε₂ * M.b p.1 * partialDerivX (u₁ + u₂) p + M.c p.1 * (u₁ + u₂) p) *
      v p = _ by simp only [hp.1, Pi.add_apply]; ring)
  rw [hx, hy, hl]; ring

/-- Right additivity of `TwoParamCoeffs.bilinearForm` on `T.IsPiecewiseC1` functions. -/
theorem TwoParamCoeffs.bilinearForm_add_right (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) (ε₁ ε₂ : ℝ) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) {u v₁ v₂ : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseC1 u) (hv₁ : T.IsPiecewiseC1 v₁) (hv₂ : T.IsPiecewiseC1 v₂) :
    M.bilinearForm ε₁ ε₂ u (v₁ + v₂) =
      M.bilinearForm ε₁ ε₂ u v₁ + M.bilinearForm ε₁ ε₂ u v₂ := by
  have hd := partialDeriv_add_ae hT hv₁ hv₂
  simp only [bilinearForm_def, gradInner_def, gradInnerOn_def, l2Inner_def, l2InnerOn_def]
  have hx := integral_split_ae (integrableOn_dX_mul_dX hT hu hv₁) (integrableOn_dX_mul_dX hT hu hv₂)
    (hd.mono fun p hp ↦ show partialDerivX u p * partialDerivX (v₁ + v₂) p = _ by
      rw [hp.1, mul_add])
  have hy := integral_split_ae (integrableOn_dY_mul_dY hT hu hv₁) (integrableOn_dY_mul_dY hT hu hv₂)
    (hd.mono fun p hp ↦ show partialDerivY u p * partialDerivY (v₁ + v₂) p = _ by
      rw [hp.2, mul_add])
  have hl := integral_split_ae (integrableOn_lowOrder_mul hT ε₂ hb hc hu hv₁)
    (integrableOn_lowOrder_mul hT ε₂ hb hc hu hv₂)
    (Filter.Eventually.of_forall fun p ↦ show (ε₂ * M.b p.1 * partialDerivX u p + M.c p.1 * u p) *
      (v₁ + v₂) p = _ by simp only [Pi.add_apply]; ring)
  rw [hx, hy, hl]; ring

/-- Left scalar homogeneity of `TwoParamCoeffs.bilinearForm`. -/
theorem TwoParamCoeffs.bilinearForm_smul_left (M : TwoParamCoeffs) (ε₁ ε₂ c : ℝ) (u v : ℝ × ℝ → ℝ) :
    M.bilinearForm ε₁ ε₂ (fun p ↦ c * u p) v = c * M.bilinearForm ε₁ ε₂ u v := by
  simp only [bilinearForm_def, gradInner_def, gradInnerOn_def, l2Inner_def]
  rw [funext (partialDerivX_const_mul c u), funext (partialDerivY_const_mul c u),
    l2InnerOn_const_mul_left, l2InnerOn_const_mul_left,
    show (fun p ↦ ε₂ * M.b p.1 * (c * partialDerivX u p) + M.c p.1 * (c * u p)) =
      fun p ↦ c * (ε₂ * M.b p.1 * partialDerivX u p + M.c p.1 * u p) from funext fun _ ↦ by ring,
    l2InnerOn_const_mul_left]; ring
/-- Right scalar homogeneity of `TwoParamCoeffs.bilinearForm`. -/
theorem TwoParamCoeffs.bilinearForm_smul_right (M : TwoParamCoeffs) (ε₁ ε₂ c : ℝ)
    (u v : ℝ × ℝ → ℝ) :
    M.bilinearForm ε₁ ε₂ u (fun p ↦ c * v p) = c * M.bilinearForm ε₁ ε₂ u v := by
  simp only [bilinearForm_def, gradInner_def, gradInnerOn_def, l2Inner_def]
  rw [funext (partialDerivX_const_mul c v), funext (partialDerivY_const_mul c v),
    l2InnerOn_const_mul_right, l2InnerOn_const_mul_right, l2InnerOn_const_mul_right]; ring
theorem TwoParamCoeffs.bilinearForm_neg_left (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (u v : ℝ × ℝ → ℝ) :
    M.bilinearForm ε₁ ε₂ (-u) v = -M.bilinearForm ε₁ ε₂ u v := by
  rw [show -u = fun p ↦ (-1 : ℝ) * u p from funext fun _ ↦ by simp, M.bilinearForm_smul_left]; ring
theorem TwoParamCoeffs.bilinearForm_neg_right (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (u v : ℝ × ℝ → ℝ) :
    M.bilinearForm ε₁ ε₂ u (-v) = -M.bilinearForm ε₁ ε₂ u v := by
  rw [show -v = fun p ↦ (-1 : ℝ) * v p from funext fun _ ↦ by simp, M.bilinearForm_smul_right]; ring
/-- Left subtraction linearity of `TwoParamCoeffs.bilinearForm` on `T.IsPiecewiseC1` functions. -/
theorem TwoParamCoeffs.bilinearForm_sub_left (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) (ε₁ ε₂ : ℝ) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) {u₁ u₂ v : ℝ × ℝ → ℝ}
    (hu₁ : T.IsPiecewiseC1 u₁) (hu₂ : T.IsPiecewiseC1 u₂) (hv : T.IsPiecewiseC1 v) :
    M.bilinearForm ε₁ ε₂ (u₁ - u₂) v = M.bilinearForm ε₁ ε₂ u₁ v - M.bilinearForm ε₁ ε₂ u₂ v := by
  rw [sub_eq_add_neg, M.bilinearForm_add_left hT ε₁ ε₂ hb hc hu₁ hu₂.neg hv,
    M.bilinearForm_neg_left, sub_eq_add_neg]
/-- Right subtraction linearity of `TwoParamCoeffs.bilinearForm` on `T.IsPiecewiseC1` functions. -/
theorem TwoParamCoeffs.bilinearForm_sub_right (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) (ε₁ ε₂ : ℝ) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) {u v₁ v₂ : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseC1 u) (hv₁ : T.IsPiecewiseC1 v₁) (hv₂ : T.IsPiecewiseC1 v₂) :
    M.bilinearForm ε₁ ε₂ u (v₁ - v₂) = M.bilinearForm ε₁ ε₂ u v₁ - M.bilinearForm ε₁ ε₂ u v₂ := by
  rw [sub_eq_add_neg, M.bilinearForm_add_right hT ε₁ ε₂ hb hc hu hv₁ hv₂.neg,
    M.bilinearForm_neg_right, sub_eq_add_neg]
/-- Congruence of `TwoParamCoeffs.bilinearForm` under agreement on `unitSquareClosed`. -/
theorem TwoParamCoeffs.bilinearForm_congr_unitSquareClosed (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ)
    {u₁ u₂ v₁ v₂ : ℝ × ℝ → ℝ}
    (hu : Set.EqOn u₁ u₂ unitSquareClosed) (hv : Set.EqOn v₁ v₂ unitSquareClosed) :
    M.bilinearForm ε₁ ε₂ u₁ v₁ = M.bilinearForm ε₁ ε₂ u₂ v₂ := by
  have hdx : ∀ {w₁ w₂ : ℝ × ℝ → ℝ}, Set.EqOn w₁ w₂ unitSquareClosed →
      Set.EqOn (partialDerivX w₁) (partialDerivX w₂) unitSquareOpen := fun hw _ hp ↦
    partialDerivX_eq_of_hasC1ExtensionOn (rectSet_zero_one.symm ▸ hw)
      (mem_openRectSet_iff.mpr (mem_unitSquareOpen_iff.mp hp))
  have hdy : ∀ {w₁ w₂ : ℝ × ℝ → ℝ}, Set.EqOn w₁ w₂ unitSquareClosed →
      Set.EqOn (partialDerivY w₁) (partialDerivY w₂) unitSquareOpen := fun hw _ hp ↦
    partialDerivY_eq_of_hasC1ExtensionOn (rectSet_zero_one.symm ▸ hw)
      (mem_openRectSet_iff.mpr (mem_unitSquareOpen_iff.mp hp))
  simp only [bilinearForm_def, gradInner_def, gradInnerOn_def, l2Inner_def]
  rw [l2InnerOn_congr measurableSet_unitSquareOpen (hdx hu) (hdx hv),
    l2InnerOn_congr measurableSet_unitSquareOpen (hdy hu) (hdy hv),
    l2InnerOn_congr measurableSet_unitSquareOpen (fun p hp ↦ by
      rw [hdx hu hp, hu (unitSquareOpen_subset_unitSquareClosed hp)])
      (hv.mono unitSquareOpen_subset_unitSquareClosed)]

/-- Weak bilinear form `a(u, v)` on `TauCeti.W1p0 volume unitSquareOpenBox 2`
(`\eqref{eq:bilinear form}`). -/
def TwoParamCoeffs.w1p0BilinearForm (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ)
    (u v : TauCeti.W1p0 volume unitSquareOpenBox 2) : ℝ :=
  ε₁ * ∫ x in unitSquareOpenBox,
      inner ℝ (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2) x)
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpenBox 2) x) ∂volume +
    ∫ x in unitSquareOpenBox,
      (ε₂ * M.b (ofEuc2 x).1 * TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2) x 0
        + M.c (ofEuc2 x).1 * TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpenBox 2) x) *
        TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpenBox 2) x ∂volume
theorem TwoParamCoeffs.w1p0BilinearForm_def (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ)
    (u v : TauCeti.W1p0 volume unitSquareOpenBox 2) :
    M.w1p0BilinearForm ε₁ ε₂ u v = ε₁ * ∫ x in unitSquareOpenBox,
        inner ℝ (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2) x)
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpenBox 2) x) ∂volume +
      ∫ x in unitSquareOpenBox,
        (ε₂ * M.b (ofEuc2 x).1 *
            TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2) x 0 +
          M.c (ofEuc2 x).1 * TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpenBox 2) x) *
          TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpenBox 2) x ∂volume := rfl
/-- Continuous weak solution predicate on `H_0^1((0, 1)²)` (`\eqref{eq:weak form-1d}`). -/
def TwoParamCoeffs.IsWeakSolutionW1p0 (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (f : ℝ × ℝ → ℝ)
    (u : TauCeti.W1p0 volume unitSquareOpenBox 2) : Prop :=
  ∀ v : TauCeti.W1p0 volume unitSquareOpenBox 2, M.w1p0BilinearForm ε₁ ε₂ u v =
    ∫ x in unitSquareOpenBox,
      f (ofEuc2 x) * TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpenBox 2) x ∂volume
@[simp] theorem TwoParamCoeffs.isWeakSolutionW1p0_iff {M : TwoParamCoeffs} {ε₁ ε₂ : ℝ}
    {f : ℝ × ℝ → ℝ} {u : TauCeti.W1p0 volume unitSquareOpenBox 2} :
    M.IsWeakSolutionW1p0 ε₁ ε₂ f u ↔ ∀ v : TauCeti.W1p0 volume unitSquareOpenBox 2,
      M.w1p0BilinearForm ε₁ ε₂ u v = ∫ x in unitSquareOpenBox,
        f (ofEuc2 x) * TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpenBox 2) x ∂volume :=
  Iff.rfl

/-- Compatibility between `w1p0BilinearForm` on `TauCeti.W1p0 volume unitSquareOpenBox 2` and
`bilinearForm` on `T.finiteElementSubmodule k` via `finiteElementToW1p0`. -/
theorem TwoParamCoeffs.w1p0BilinearForm_finiteElementToW1p0 (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) (k : ℕ) (ε₁ ε₂ : ℝ) (u v : T.finiteElementSubmodule k) :
    M.w1p0BilinearForm ε₁ ε₂ (finiteElementToW1p0 hT k u) (finiteElementToW1p0 hT k v) =
      M.bilinearForm ε₁ ε₂ (u : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ) := by
  have hgu := gradient_piecewiseC1ToW1p_ae hT u.2.isPiecewiseC1
  have hgv := gradient_piecewiseC1ToW1p_ae hT v.2.isPiecewiseC1
  have hvu := value_piecewiseC1ToW1p_ae hT u.2.isPiecewiseC1
  have hvv := value_piecewiseC1ToW1p_ae hT v.2.isPiecewiseC1
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    ⟨⟨ofEuc2, toEuc2, toEuc2_ofEuc2, ofEuc2_toEuc2⟩, continuous_ofEuc2.measurable,
      continuous_toEuc2.measurable⟩
  have hcov : ∀ F : ℝ × ℝ → ℝ,
      (∫ x in (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))), F (ofEuc2 x) ∂volume) =
        ∫ p in unitSquareOpen, F p := fun F ↦ by
    rw [coe_unitSquareOpenBox]
    exact measurePreserving_ofEuc2.setIntegral_preimage_emb e.measurableEmbedding F unitSquareOpen
  let f1 : ℝ × ℝ → ℝ := fun p ↦
    partialDerivX (u : ℝ × ℝ → ℝ) p * partialDerivX (v : ℝ × ℝ → ℝ) p +
      partialDerivY (u : ℝ × ℝ → ℝ) p * partialDerivY (v : ℝ × ℝ → ℝ) p
  let f2 : ℝ × ℝ → ℝ := fun p ↦
    (ε₂ * M.b p.1 * partialDerivX (u : ℝ × ℝ → ℝ) p + M.c p.1 * (u : ℝ × ℝ → ℝ) p) *
      (v : ℝ × ℝ → ℝ) p
  rw [w1p0BilinearForm_def, coe_finiteElementToW1p0, coe_finiteElementToW1p0, bilinearForm_def]
  congr 1
  · congr 1
    rw [integral_congr_ae (g := fun x ↦ f1 (ofEuc2 x)) (by
      filter_upwards [hgu, hgv] with x hxu hxv
      rw [hxu, hxv, PiLp.inner_apply, Fin.sum_univ_two]; simp [f1, grad2D_def, mul_comm]),
      hcov f1, gradInner_def, gradInnerOn_def, l2InnerOn_def, l2InnerOn_def]
    exact integral_add (integrableOn_dX_mul_dX hT u.2.isPiecewiseC1 v.2.isPiecewiseC1)
      (integrableOn_dY_mul_dY hT u.2.isPiecewiseC1 v.2.isPiecewiseC1)
  · rw [integral_congr_ae (g := fun x ↦ f2 (ofEuc2 x)) (by
      filter_upwards [hgu, hvu, hvv] with x hxu hvu_x hvv_x
      rw [hxu, hvu_x, hvv_x]; simp [f2, grad2D_def]), hcov f2, l2Inner_def, l2InnerOn_def]

/-- **Variational consistency**: any classical `C^2` solution `u` of `L u = f` satisfies
`a(u, v) = (f, v)_{L^2((0, 1)²)}` for every piecewise-`C^1` test function `v` vanishing on
`unitSquareBoundary`. -/
theorem TwoParamCoeffs.bilinearForm_eq_l2Inner_of_isClassicalSolution (M : TwoParamCoeffs)
    {T : TensorMesh} (hT : T.IsRegular) {ε₁ ε₂ : ℝ} {f u v : ℝ × ℝ → ℝ}
    (hsol : M.IsClassicalSolution ε₁ ε₂ f u) (hu : ContDiff ℝ 2 u)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1)) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    M.bilinearForm ε₁ ε₂ u v = l2Inner f v := by
  have hlap : Continuous (laplacian2D u) := by
    rw [funext (laplacian2D_eq_partialDeriv u)]
    exact (contDiff_partialDerivX (m := 0) (contDiff_partialDerivX (m := 1) hu)).continuous.add
      (contDiff_partialDerivY (m := 0) (contDiff_partialDerivY (m := 1) hu)).continuous
  have h1 : IntegrableOn (fun p ↦ (ε₁ * -laplacian2D u p) * v p) unitSquareOpen :=
    integrableOn_open_of_cont ((continuousOn_const.mul hlap.neg.continuousOn).mul hv.1)
  have h2 : IntegrableOn
      (fun p ↦ (ε₂ * M.b p.1 * partialDerivX u p + M.c p.1 * u p) * v p) unitSquareOpen :=
    integrableOn_open_of_cont
      ((((continuousOn_const.mul (continuousOn_fst_Icc hb)).mul
        (contDiff_partialDerivX (m := 1) hu).continuous.continuousOn).add
        ((continuousOn_fst_Icc hc).mul hu.continuous.continuousOn)).mul hv.1)
  rw [bilinearForm_def, ← l2Inner_neg_laplacian2D_eq_gradInner hT hu hv hv_bc, l2Inner_def,
    ← l2InnerOn_const_mul_left, l2Inner_def, l2Inner_def, l2InnerOn_def, l2InnerOn_def,
    l2InnerOn_def, ← integral_add h1 h2]
  refine setIntegral_congr_fun measurableSet_unitSquareOpen fun p hp ↦ ?_
  have hpde := hsol.1 p hp; rw [TwoParamCoeffs.pdeOp_def] at hpde; rw [← hpde]; ring

/-- Variational consistency specialized to test functions `v ∈ V^N`. -/
theorem TwoParamCoeffs.bilinearForm_eq_l2Inner_of_memFiniteElementSpace (M : TwoParamCoeffs)
    {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} {ε₁ ε₂ : ℝ} {f u v : ℝ × ℝ → ℝ}
    (hsol : M.IsClassicalSolution ε₁ ε₂ f u) (hu : ContDiff ℝ 2 u)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1)) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hv : T.MemFiniteElementSpace k v) :
    M.bilinearForm ε₁ ε₂ u v = l2Inner f v :=
  M.bilinearForm_eq_l2Inner_of_isClassicalSolution hT hsol hu hb hc
    hv.isPiecewiseC1 hv.vanishesOnBoundary

end WeakForm

/-! ### 2. Coercivity, Discrete Well-Posedness, and Galerkin Orthogonality -/

section CoercivityAndFEM

/-- Discrete finite element solution predicate (`\eqref{eq:FE-1d}`):
`u^N ∈ V^N` and `a(u^N, v^N) = (f, v^N)` for all `v^N ∈ V^N`. -/
def TwoParamCoeffs.IsDiscreteFEMSolution (M : TwoParamCoeffs) (T : TensorMesh) (k : ℕ)
    (ε₁ ε₂ : ℝ) (f uN : ℝ × ℝ → ℝ) : Prop :=
  T.MemFiniteElementSpace k uN ∧
    ∀ vN : ℝ × ℝ → ℝ, T.MemFiniteElementSpace k vN → M.bilinearForm ε₁ ε₂ uN vN = l2Inner f vN
@[simp] theorem TwoParamCoeffs.isDiscreteFEMSolution_iff {M : TwoParamCoeffs} {T : TensorMesh}
    {k : ℕ} {ε₁ ε₂ : ℝ} {f uN : ℝ × ℝ → ℝ} :
    M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN ↔
      T.MemFiniteElementSpace k uN ∧
        ∀ vN : ℝ × ℝ → ℝ, T.MemFiniteElementSpace k vN →
          M.bilinearForm ε₁ ε₂ uN vN = l2Inner f vN := Iff.rfl

/-- **Coercivity (`\eqref{eq:coercivity}`)**: under `M.IsCoerciveCoeffs lam beta gamma ε₂`,
`b ∈ C^1`, `c ∈ C([0, 1])`, and `0 ≤ ε₁`, every piecewise-`C^1` function `v` vanishing on
`unitSquareBoundary` satisfies `min 1 γ * ‖v‖_E² ≤ a(v, v)`. -/
theorem TwoParamCoeffs.coercivity_bilinearForm (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) {lam beta gamma ε₁ ε₂ : ℝ} (hco : M.IsCoerciveCoeffs lam beta gamma ε₂)
    (hb : ContDiff ℝ 1 M.b) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hε₁ : 0 ≤ ε₁) {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    coercivityConst gamma * energyNormSq ε₁ v ≤ M.bilinearForm ε₁ ε₂ v v := by
  have hb_c : ContinuousOn (fun p : ℝ × ℝ ↦ M.b p.1) unitSquareClosed :=
    (hb.continuous.comp continuous_fst).continuousOn
  have hdb_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv M.b p.1) unitSquareClosed :=
    ((hb.continuous_deriv le_rfl).comp continuous_fst).continuousOn
  have hc_c := continuousOn_fst_Icc hc
  have hconv : IntegrableOn (fun p ↦ ε₂ * M.b p.1 * partialDerivX v p * v p) unitSquareOpen :=
    (integrableOn_dX_mul_cont hT hv (g := fun p ↦ ε₂ * M.b p.1 * v p)
      ((continuousOn_const.mul hb_c).mul hv.1)).congr_fun
      (fun _ _ ↦ by ring) measurableSet_unitSquareOpen
  have hreac : IntegrableOn (fun p ↦ M.c p.1 * v p * v p) unitSquareOpen :=
    integrableOn_open_of_cont ((hc_c.mul hv.1).mul hv.1)
  have hdb_int : IntegrableOn (fun p ↦ -(1 / 2 : ℝ) * ε₂ * (deriv M.b p.1 * v p ^ 2))
      unitSquareOpen :=
    integrableOn_open_of_cont (continuousOn_const.mul (hdb_c.mul (hv.1.pow 2)))
  have hsplit : l2Inner (fun p ↦ ε₂ * M.b p.1 * partialDerivX v p + M.c p.1 * v p) v =
      ∫ p in unitSquareOpen, (M.c p.1 - (1 / 2 : ℝ) * ε₂ * deriv M.b p.1) * v p ^ 2 := by
    rw [l2Inner_def, l2InnerOn_def,
      show (fun p ↦ (ε₂ * M.b p.1 * partialDerivX v p + M.c p.1 * v p) * v p) =
        fun p ↦ ε₂ * M.b p.1 * partialDerivX v p * v p + M.c p.1 * v p * v p from
        funext fun _ ↦ add_mul _ _ _, integral_add hconv hreac,
      show (∫ p in unitSquareOpen, ε₂ * M.b p.1 * partialDerivX v p * v p) =
          ∫ p in unitSquareOpen, -(1 / 2 : ℝ) * ε₂ * (deriv M.b p.1 * v p ^ 2) from by
        rw [show (fun p ↦ ε₂ * M.b p.1 * partialDerivX v p * v p) =
            fun p ↦ ε₂ * (M.b p.1 * partialDerivX v p * v p) from funext fun _ ↦ by ring,
          integral_const_mul, setIntegral_unitSquareOpen_mul_partialDerivX_self_eq hT hb hv hv_bc,
          integral_const_mul]; ring,
      ← integral_add hdb_int hreac]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hlower : gamma * l2NormSqOn unitSquareOpen v ≤
      ∫ p in unitSquareOpen, (M.c p.1 - (1 / 2 : ℝ) * ε₂ * deriv M.b p.1) * v p ^ 2 := by
    rw [l2NormSqOn_def, ← integral_const_mul]
    exact setIntegral_mono_on
      (integrableOn_open_of_cont (continuousOn_const.mul (hv.1.pow 2)))
      (integrableOn_open_of_cont ((hc_c.sub (continuousOn_const.mul hdb_c)).mul (hv.1.pow 2)))
      measurableSet_unitSquareOpen fun p hp ↦ mul_le_mul_of_nonneg_right
        (hco.gamma_le_skew ⟨(mem_unitSquareOpen_iff.mp hp).1.le,
          (mem_unitSquareOpen_iff.mp hp).2.1.le⟩) (sq_nonneg _)
  have hgrad : gradInner v v = h1SeminormSqOn unitSquareOpen v := by
    rw [gradInner_def, gradInnerOn_def, l2InnerOn_self, l2InnerOn_self, h1SeminormSqOn_def]
  have hc1 : coercivityConst gamma ≤ 1 := min_le_left 1 gamma
  have hcg : coercivityConst gamma ≤ gamma := min_le_right 1 gamma
  rw [bilinearForm_def, hgrad, hsplit, energyNormSq_def, energyNormSqOn_def]
  nlinarith [hc1, hcg,
    mul_nonneg hε₁ (h1SeminormSqOn_nonneg unitSquareOpen v), l2NormSqOn_nonneg unitSquareOpen v]

/-- Coercivity `\eqref{eq:coercivity}` specialized to `vN ∈ V^N`. -/
theorem TwoParamCoeffs.coercivity_bilinearForm_fem (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) {k : ℕ} {lam beta gamma ε₁ ε₂ : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂)
    (hb : ContDiff ℝ 1 M.b) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hε₁ : 0 ≤ ε₁) {vN : ℝ × ℝ → ℝ} (hvN : T.MemFiniteElementSpace k vN) :
    coercivityConst gamma * energyNormSq ε₁ vN ≤ M.bilinearForm ε₁ ε₂ vN vN :=
  M.coercivity_bilinearForm hT hco hb hc hε₁ hvN.isPiecewiseC1 hvN.vanishesOnBoundary

/-- **Definiteness of the energy norm on continuous functions**: if `v` is continuous on
`unitSquareClosed`, `0 ≤ ε₁`, and `energyNormSq ε₁ v ≤ 0`, then `v = 0` on `unitSquareClosed`. -/
theorem eq_zero_on_unitSquareClosed_of_energyNormSq_le_zero {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    {v : ℝ × ℝ → ℝ} (hv : ContinuousOn v unitSquareClosed) (hE : energyNormSq ε₁ v ≤ 0) :
    ∀ p ∈ unitSquareClosed, v p = 0 := by
  have hl2_0 : l2NormSqOn unitSquareOpen v = 0 := by
    rw [energyNormSq_def, energyNormSqOn_def] at hE
    linarith [mul_nonneg hε₁ (h1SeminormSqOn_nonneg unitSquareOpen v),
      l2NormSqOn_nonneg unitSquareOpen v]
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (integrableOn_open_of_cont (hv.pow 2))).mp (by rwa [l2NormSqOn_def] at hl2_0)
  have hopen : Set.EqOn v 0 unitSquareOpen := fun p hp ↦ by
    by_contra hne
    obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp
      (((hv.pow 2).continuousAt (Filter.mem_of_superset (isOpen_unitSquareOpen.mem_nhds hp)
        unitSquareOpen_subset_unitSquareClosed)).preimage_mem_nhds
        (Ioi_mem_nhds (sq_pos_of_ne_zero hne)))
    have hnull : volume.restrict unitSquareOpen (U ∩ unitSquareOpen) = 0 :=
      measure_mono_null (fun _ hq ↦ (hUsub hq.1).ne') hae
    rw [Measure.restrict_apply (hUopen.inter isOpen_unitSquareOpen).measurableSet,
      Set.inter_eq_left.mpr Set.inter_subset_right] at hnull
    exact ((hUopen.inter isOpen_unitSquareOpen).measure_pos volume ⟨p, hpU, hp⟩).ne' hnull
  exact hopen.of_subset_closure hv continuousOn_const unitSquareOpen_subset_unitSquareClosed
    closure_unitSquareOpen.symm.subset

private def interiorNodeFinset (N k : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range N ×ˢ Finset.range k).filter fun q ↦ ¬ (q.1 = 0 ∧ q.2 = 0)) ×ˢ
    ((Finset.range N ×ˢ Finset.range k).filter fun q ↦ ¬ (q.1 = 0 ∧ q.2 = 0))
private lemma mem_interiorNodeFinset_iff {N k : ℕ} {idx : (ℕ × ℕ) × (ℕ × ℕ)} :
    idx ∈ interiorNodeFinset N k ↔
      idx.1.1 < N ∧ idx.1.2 < k ∧ ¬ (idx.1.1 = 0 ∧ idx.1.2 = 0) ∧
        idx.2.1 < N ∧ idx.2.2 < k ∧ ¬ (idx.2.1 = 0 ∧ idx.2.2 = 0) := by
  simp only [interiorNodeFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_range]; tauto
private lemma bilinearForm_finset_sum_right {M : TwoParamCoeffs} {T : TensorMesh} (hT : T.IsRegular)
    (ε₁ ε₂ : ℝ) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) {ι : Type*} (S : Finset ι)
    {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u)
    {v : ι → ℝ × ℝ → ℝ} (hv : ∀ i ∈ S, T.IsPiecewiseC1 (v i)) :
    M.bilinearForm ε₁ ε₂ u (fun p ↦ ∑ i ∈ S, v i p) =
      ∑ i ∈ S, M.bilinearForm ε₁ ε₂ u (v i) := by
  classical
  suffices T.IsPiecewiseC1 (fun p ↦ ∑ i ∈ S, v i p) ∧
      M.bilinearForm ε₁ ε₂ u (fun p ↦ ∑ i ∈ S, v i p) =
        ∑ i ∈ S, M.bilinearForm ε₁ ε₂ u (v i) from this.2
  induction S using Finset.induction_on with
  | empty =>
    rw [show (fun _ : ℝ × ℝ ↦ ∑ i ∈ (∅ : Finset ι), v i _) = 0 from funext fun _ ↦ Finset.sum_empty]
    exact ⟨T.isPiecewiseC1_zero, by rw [M.bilinearForm_zero_right, Finset.sum_empty]⟩
  | @insert a S ha ih =>
    obtain ⟨hc1, hsum⟩ := ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    have hva := hv a (Finset.mem_insert_self a S)
    rw [show (fun p ↦ ∑ i ∈ insert a S, v i p) = v a + fun p ↦ ∑ i ∈ S, v i p from
      funext fun _ ↦ Finset.sum_insert ha]
    exact ⟨hva.add hc1, by
      rw [M.bilinearForm_add_right hT ε₁ ε₂ hb hc hu hva hc1, Finset.sum_insert ha, hsum]⟩
private lemma l2Inner_finset_sum_right {ι : Type*} (S : Finset ι) {f : ℝ × ℝ → ℝ}
    {v : ι → ℝ × ℝ → ℝ}
    (hfv : ∀ i ∈ S, IntegrableOn (fun p ↦ f p * v i p) unitSquareOpen) :
    l2Inner f (fun p ↦ ∑ i ∈ S, v i p) = ∑ i ∈ S, l2Inner f (v i) := by
  classical
  suffices IntegrableOn (fun p ↦ f p * ∑ i ∈ S, v i p) unitSquareOpen ∧
      l2Inner f (fun p ↦ ∑ i ∈ S, v i p) = ∑ i ∈ S, l2Inner f (v i) from this.2
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp [l2Inner_def, l2InnerOn_def]⟩
    rw [show (fun p : ℝ × ℝ ↦ f p * ∑ i ∈ (∅ : Finset ι), v i p) = 0 from funext fun _ ↦ by simp]
    exact integrable_zero (ℝ × ℝ) ℝ (volume.restrict unitSquareOpen)
  | @insert a S ha ih =>
    obtain ⟨hint, hsum⟩ := ih fun i hi ↦ hfv i (Finset.mem_insert_of_mem hi)
    have hfa := hfv a (Finset.mem_insert_self a S)
    refine ⟨(hfa.add hint).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.add_apply]; rw [Finset.sum_insert ha, mul_add])
      measurableSet_unitSquareOpen, ?_⟩
    rw [l2Inner_def, l2InnerOn_def, Finset.sum_insert ha, ← hsum, l2Inner_def, l2Inner_def,
      l2InnerOn_def, l2InnerOn_def, ← integral_add hfa hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply]; rw [Finset.sum_insert ha, mul_add])
private lemma subnodeX_bounds_of_mem {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {q : ℕ × ℕ} (hq : q ∈ nodeFinset T.N k) :
    T.x q.1 ≤ T.subnodeX k q.1 q.2 ∧ (q.1 < T.N → T.subnodeX k q.1 q.2 < T.x (q.1 + 1)) := by
  rcases mem_nodeFinset_iff.mp hq with ⟨hi, hs⟩ | ⟨h1, h2⟩
  · have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hxp : 0 < T.hx q.1 := hT.hx_pos hi
    rw [TensorMesh.subnodeX_def]
    refine ⟨by linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg q.2) hkr.le) hxp.le], fun _ ↦ ?_⟩
    have hlt1 : ((q.2 : ℝ) / k) * T.hx q.1 < T.hx q.1 :=
      mul_lt_of_lt_one_left hxp ((div_lt_one hkr).mpr (Nat.cast_lt.mpr hs))
    rw [TensorMesh.hx_def] at hlt1 ⊢; linarith
  · rw [h1, h2, TensorMesh.subnodeX_zero]; exact ⟨le_rfl, fun h ↦ absurd h (Nat.lt_irrefl _)⟩
private lemma subnodeX_injOn_nodeFinset {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {q₁ q₂ : ℕ × ℕ} (hq₁ : q₁ ∈ nodeFinset T.N k) (hq₂ : q₂ ∈ nodeFinset T.N k)
    (heq : T.subnodeX k q₁.1 q₁.2 = T.subnodeX k q₂.1 q₂.2) : q₁ = q₂ := by
  have hleN : ∀ {q : ℕ × ℕ}, q ∈ nodeFinset T.N k → q.1 ≤ T.N := fun hq ↦
    (mem_nodeFinset_iff.mp hq).elim (fun h ↦ h.1.le) (fun h ↦ h.1.le)
  have hnot_lt : ∀ {a b : ℕ × ℕ}, a ∈ nodeFinset T.N k → b ∈ nodeFinset T.N k →
      T.subnodeX k a.1 a.2 = T.subnodeX k b.1 b.2 → ¬ a.1 < b.1 := fun ha hb hab hlt ↦ by
    have ha_hi := (subnodeX_bounds_of_mem hT hk ha).2 (hlt.trans_le (hleN hb))
    have hmono := hT.2.1.monotoneOn (Nat.succ_le_of_lt hlt |>.trans (hleN hb)) (hleN hb)
      (Nat.succ_le_of_lt hlt)
    linarith [(subnodeX_bounds_of_mem hT hk hb).1]
  have h1 : q₁.1 = q₂.1 := le_antisymm (not_lt.mp (hnot_lt hq₂ hq₁ heq.symm))
    (not_lt.mp (hnot_lt hq₁ hq₂ heq))
  rcases mem_nodeFinset_iff.mp hq₁ with ⟨hi₁, _⟩ | ⟨hiN₁, hs₁⟩
  · rw [h1, TensorMesh.subnodeX_def, TensorMesh.subnodeX_def] at heq
    have hxp : T.hx q₂.1 ≠ 0 := (hT.hx_pos (h1 ▸ hi₁)).ne'
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (q₁.2 : ℝ) / k = (q₂.2 : ℝ) / k :=
      mul_right_cancel₀ hxp (add_left_cancel heq)
    exact Prod.ext h1 (Nat.cast_inj.mp (div_left_inj₀ hkr |>.mp hdiv))
  · have hq₂' : q₂.2 = 0 := by
      rcases mem_nodeFinset_iff.mp hq₂ with ⟨hi₂, _⟩ | ⟨_, hs₂⟩
      · exact absurd (h1 ▸ hiN₁) hi₂.ne
      · exact hs₂
    exact Prod.ext h1 (hs₁.trans hq₂'.symm)
private lemma subnodeY_injOn_nodeFinset {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {q₁ q₂ : ℕ × ℕ} (hq₁ : q₁ ∈ nodeFinset T.N k) (hq₂ : q₂ ∈ nodeFinset T.N k)
    (heq : T.subnodeY k q₁.1 q₁.2 = T.subnodeY k q₂.1 q₂.2) : q₁ = q₂ :=
  subnodeX_injOn_nodeFinset (T := T.swap) (T.isRegular_swap_iff.mpr hT) hk hq₁ hq₂ heq
private lemma lagrangeInterp_delta_eq_hat2D {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i s j t : ℕ} (hix : (i, s) ∈ nodeFinset T.N k) (hjy : (j, t) ∈ nodeFinset T.N k)
    (p : ℝ × ℝ) :
    T.lagrangeInterp k
      (fun q ↦ if q = (T.subnodeX k i s, T.subnodeY k j t) then 1 else 0) p =
      T.hat2D k i s j t p := by
  rw [TensorMesh.lagrangeInterp_def, Finset.sum_eq_single (i, s)
    (fun q₁ hq₁ hne ↦ Finset.sum_eq_zero fun q₂ _ ↦ by
      rw [ite_eq_right (fun h ↦ hne (subnodeX_injOn_nodeFinset hT hk hq₁ hix (Prod.mk.inj h).1)),
        zero_mul]) (fun h ↦ absurd hix h),
    Finset.sum_eq_single (j, t) (fun q₂ hq₂ hne ↦ by
      rw [ite_eq_right (fun h ↦ hne (subnodeY_injOn_nodeFinset hT hk hq₂ hjy (Prod.mk.inj h).2)),
        zero_mul]) (fun h ↦ absurd hjy h), ite_eq_left rfl, one_mul]
private lemma hat2D_eval_subnode {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i s j t i' s' j' t' : ℕ} (hix : (i, s) ∈ nodeFinset T.N k) (hjy : (j, t) ∈ nodeFinset T.N k)
    (hix' : (i', s') ∈ nodeFinset T.N k) (hjy' : (j', t') ∈ nodeFinset T.N k) :
    T.hat2D k i s j t (T.subnodeX k i' s', T.subnodeY k j' t') =
      if (i, s) = (i', s') ∧ (j, t) = (j', t') then 1 else 0 := by
  rw [← lagrangeInterp_delta_eq_hat2D hT hk hix hjy, hT.lagrangeInterp_eval_subnode hk _ hix' hjy']
  have hx_iff : T.subnodeX k i' s' = T.subnodeX k i s ↔ (i, s) = (i', s') :=
    ⟨fun h ↦ (subnodeX_injOn_nodeFinset hT hk hix' hix h).symm,
      fun h ↦ by rw [Prod.mk.injEq] at h; rw [h.1, h.2]⟩
  have hy_iff : T.subnodeY k j' t' = T.subnodeY k j t ↔ (j, t) = (j', t') :=
    ⟨fun h ↦ (subnodeY_injOn_nodeFinset hT hk hjy' hjy h).symm,
      fun h ↦ by rw [Prod.mk.injEq] at h; rw [h.1, h.2]⟩
  simp only [Prod.mk.injEq, hx_iff, hy_iff]
private lemma eq_sum_interiorNodeFinset {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {w : ℝ × ℝ → ℝ} (hw : T.MemFiniteElementSpace k w) {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) :
    w p = ∑ idx : {idx // idx ∈ interiorNodeFinset T.N k},
      w (T.subnodeX k idx.1.1.1 idx.1.1.2, T.subnodeY k idx.1.2.1 idx.1.2.2) *
        T.hat2D k idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2 p := by
  let g : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun idx ↦
    if (idx.1.1 = 0 ∧ idx.1.2 = 0) ∨ (idx.2.1 = 0 ∧ idx.2.2 = 0) then 0
    else w (T.subnodeX k idx.1.1 idx.1.2, T.subnodeY k idx.2.1 idx.2.2) *
      T.hat2D k idx.1.1 idx.1.2 idx.2.1 idx.2.2 p
  have h1 : w p = ∑ idx ∈ (Finset.range T.N ×ˢ Finset.range k) ×ˢ
      (Finset.range T.N ×ˢ Finset.range k), g idx := by
    rw [hT.eq_sum_interior_hat2D_of_memFiniteElementSpace hk hw hp, Finset.sum_product]
    simp only [Finset.sum_product, g]
  have hsub : interiorNodeFinset T.N k ⊆
      (Finset.range T.N ×ˢ Finset.range k) ×ˢ (Finset.range T.N ×ˢ Finset.range k) :=
    Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [h1, ← Finset.sum_subset hsub]
  · rw [← Finset.sum_coe_sort (interiorNodeFinset T.N k) g]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    obtain ⟨_, _, hx0, _, _, hy0⟩ := mem_interiorNodeFinset_iff.mp idx.2; simp [g, hx0, hy0]
  · intro idx hmem hnot
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    rw [show g idx = 0 from ite_eq_left (by_contra fun h ↦ hnot (mem_interiorNodeFinset_iff.mpr
      ⟨hmem.1.1, hmem.1.2, fun a ↦ h (Or.inl a), hmem.2.1, hmem.2.2, fun b ↦ h (Or.inr b)⟩))]

/-- **Existence of the discrete FEM solution (`\eqref{eq:FE-1d}`)**: under coercivity,
`b ∈ C^1`, `c ∈ C([0, 1])`, `0 ≤ ε₁`, `1 ≤ k`, and `IntegrableOn f unitSquareOpen`, there exists
`uN` solving `M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN` and vanishing outside `unitSquareClosed`. -/
theorem TwoParamCoeffs.exists_isDiscreteFEMSolution (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k) {lam beta gamma ε₁ ε₂ : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hb : ContDiff ℝ 1 M.b)
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) (hε₁ : 0 ≤ ε₁)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f unitSquareOpen) :
    ∃ uN, M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN ∧ ∀ p ∉ unitSquareClosed, uN p = 0 := by
  let I := {idx // idx ∈ interiorNodeFinset T.N k}
  let φ : I → ℝ × ℝ → ℝ := fun idx ↦ T.hat2D k idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2
  have hφ : ∀ idx : I, T.MemFiniteElementSpace k (φ idx) := fun idx ↦ by
    obtain ⟨hi, hs, hx0, hj, ht, hy0⟩ := mem_interiorNodeFinset_iff.mp idx.2
    exact hT.hat2D_memFiniteElementSpace hk (mem_nodeFinset_iff.mpr (Or.inl ⟨hi, hs⟩))
      (mem_nodeFinset_iff.mpr (Or.inl ⟨hj, ht⟩)) hx0 (fun h ↦ hi.ne h.1) hy0 (fun h ↦ hj.ne h.1)
  let combine : (I → ℝ) → ℝ × ℝ → ℝ := fun c p ↦ ∑ idx : I, c idx * φ idx p
  have hcomb : ∀ c : I → ℝ, T.MemFiniteElementSpace k (combine c) := fun c ↦
    ⟨TensorMesh.IsPiecewiseQk.finset_sum Finset.univ fun idx _ ↦ (hφ idx).1.const_mul (c idx),
      fun p hp ↦ Finset.sum_eq_zero fun idx _ ↦ by rw [(hφ idx).2 p hp, mul_zero]⟩
  have hhb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1) := hb.continuous.continuousOn
  let Φ : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun c j ↦ M.bilinearForm ε₁ ε₂ (combine c) (φ j)
      map_add' := fun c₁ c₂ ↦ funext fun j ↦ by
        rw [show combine (c₁ + c₂) = combine c₁ + combine c₂ from funext fun _ ↦ by
          simp only [combine, Pi.add_apply, add_mul, Finset.sum_add_distrib]]
        exact M.bilinearForm_add_left hT ε₁ ε₂ hhb hc (hcomb c₁).isPiecewiseC1
          (hcomb c₂).isPiecewiseC1 (hφ j).isPiecewiseC1
      map_smul' := fun r c ↦ funext fun j ↦ by
        rw [show combine (r • c) = fun p ↦ r * combine c p from funext fun _ ↦ by
          simp only [combine, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum],
          M.bilinearForm_smul_left]; rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro c hc0
    have hdiag : M.bilinearForm ε₁ ε₂ (combine c) (combine c) = 0 := by
      rw [bilinearForm_finset_sum_right hT ε₁ ε₂ hhb hc Finset.univ (hcomb c).isPiecewiseC1
        (fun j _ ↦ (hφ j).isPiecewiseC1.const_mul (c j))]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [M.bilinearForm_smul_right, show M.bilinearForm ε₁ ε₂ (combine c) (φ j) = Φ c j from rfl,
        congrFun hc0 j, Pi.zero_apply, mul_zero]
    have hE0 : energyNormSq ε₁ (combine c) ≤ 0 := by
      nlinarith [M.coercivity_bilinearForm_fem hT hco hb hc hε₁ (hcomb c),
        coercivityConst_pos hco.gamma_pos]
    have hzero := eq_zero_on_unitSquareClosed_of_energyNormSq_le_zero hε₁ (hcomb c).1.1 hE0
    ext j; obtain ⟨hi', hs', _, hj', ht', _⟩ := mem_interiorNodeFinset_iff.mp j.2
    have hpt : (T.subnodeX k j.1.1.1 j.1.1.2, T.subnodeY k j.1.2.1 j.1.2.2) ∈ unitSquareClosed :=
      mem_unitSquareClosed_iff.mpr ⟨(hT.subnodeX_mem_Icc hi' hs'.le).1,
        (hT.subnodeX_mem_Icc hi' hs'.le).2, (hT.subnodeY_mem_Icc hj' ht'.le).1,
        (hT.subnodeY_mem_Icc hj' ht'.le).2⟩
    have hterm : ∀ idx : I, φ idx (T.subnodeX k j.1.1.1 j.1.1.2, T.subnodeY k j.1.2.1 j.1.2.2) =
        if idx = j then 1 else 0 := fun idx ↦ by
      obtain ⟨hi, hs, _, hj1, ht, _⟩ := mem_interiorNodeFinset_iff.mp idx.2; dsimp only [φ]
      rw [hat2D_eval_subnode hT hk (mem_nodeFinset_iff.mpr (Or.inl ⟨hi, hs⟩))
        (mem_nodeFinset_iff.mpr (Or.inl ⟨hj1, ht⟩))
        (mem_nodeFinset_iff.mpr (Or.inl ⟨hi', hs'⟩))
        (mem_nodeFinset_iff.mpr (Or.inl ⟨hj', ht'⟩))]
      have hiff : ((idx.1.1.1, idx.1.1.2) = (j.1.1.1, j.1.1.2) ∧
          (idx.1.2.1, idx.1.2.2) = (j.1.2.1, j.1.2.2)) ↔ idx = j :=
        ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2), fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
      simp only [hiff]
    simpa [combine, hterm] using hzero _ hpt
  obtain ⟨c, hc_eq⟩ := (LinearMap.injective_iff_surjective.mp hΦ_inj) (fun j ↦ l2Inner f (φ j))
  let uN : ℝ × ℝ → ℝ := unitSquareClosed.indicator (combine c)
  have huN_eq : Set.EqOn uN (combine c) unitSquareClosed := fun _ hp ↦ Set.indicator_of_mem hp _
  have huN_mem : T.MemFiniteElementSpace k uN :=
    ⟨⟨(continuous_indicator_unitSquareClosed (hcomb c).1.1 (hcomb c).2).continuousOn,
      fun m hm n hn ↦ let ⟨cf, hcf⟩ := (hcomb c).1.2 m hm n hn
        ⟨cf, fun p hp ↦ (huN_eq (hT.rect_subset_unitSquareClosed hm hn hp)).trans (hcf p hp)⟩⟩,
      fun p hp ↦ (huN_eq (mem_unitSquareBoundary_iff.mp hp).1).trans ((hcomb c).2 p hp)⟩
  refine ⟨uN, ⟨huN_mem, fun vN hvN ↦ ?_⟩, fun _ hp ↦ Set.indicator_of_notMem hp _⟩
  let vN_exp : ℝ × ℝ → ℝ := fun p ↦ ∑ j : I,
    vN (T.subnodeX k j.1.1.1 j.1.1.2, T.subnodeY k j.1.2.1 j.1.2.2) * φ j p
  have hv_eq : Set.EqOn vN vN_exp unitSquareClosed :=
    fun _ hp ↦ eq_sum_interiorNodeFinset hT hk hvN hp
  have hv_int : ∀ j ∈ (Finset.univ : Finset I), IntegrableOn (fun p ↦ f p *
      (vN (T.subnodeX k j.1.1.1 j.1.1.2, T.subnodeY k j.1.2.1 j.1.2.2) * φ j p))
      unitSquareOpen := fun j _ ↦ by
    obtain ⟨Mφ, _, hMφ⟩ := exists_bound_on_unitSquareOpen_of_continuousOn (hφ j).1.1
    set coeff := vN (T.subnodeX k j.1.1.1 j.1.1.2, T.subnodeY k j.1.2.1 j.1.2.2)
    refine (hf.norm.const_mul (|coeff| * Mφ)).mono'
      (hf.aestronglyMeasurable.mul (((continuousOn_const.mul (hφ j).1.1).mono
        unitSquareOpen_subset_unitSquareClosed).aestronglyMeasurable measurableSet_unitSquareOpen))
      (ae_restrict_of_forall_mem measurableSet_unitSquareOpen fun p hp ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (hMφ p hp) (abs_nonneg coeff), abs_nonneg (f p)]
  rw [M.bilinearForm_congr_unitSquareClosed ε₁ ε₂ huN_eq hv_eq,
    bilinearForm_finset_sum_right hT ε₁ ε₂ hhb hc Finset.univ (hcomb c).isPiecewiseC1
      (fun j _ ↦ (hφ j).isPiecewiseC1.const_mul _),
    l2Inner_def, l2InnerOn_congr measurableSet_unitSquareOpen (Set.eqOn_refl f _)
      (hv_eq.mono unitSquareOpen_subset_unitSquareClosed), ← l2Inner_def,
    l2Inner_finset_sum_right Finset.univ hv_int]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [M.bilinearForm_smul_right, l2Inner_def, l2InnerOn_const_mul_right, ← l2Inner_def,
    show M.bilinearForm ε₁ ε₂ (combine c) (φ j) = l2Inner f (φ j) from congrFun hc_eq j]
/-- **Uniqueness of the discrete FEM solution on `unitSquareClosed`**. -/
theorem TwoParamCoeffs.isDiscreteFEMSolution_unique_on_unitSquareClosed (M : TwoParamCoeffs)
    {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} {lam beta gamma ε₁ ε₂ : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hb : ContDiff ℝ 1 M.b)
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) (hε₁ : 0 ≤ ε₁) {f uN₁ uN₂ : ℝ × ℝ → ℝ}
    (h₁ : M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN₁) (h₂ : M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN₂) :
    (∀ p ∈ unitSquareClosed, uN₁ p = uN₂ p) ∧ energyNorm ε₁ (uN₁ - uN₂) = 0 := by
  have hdiff : T.MemFiniteElementSpace k (uN₁ - uN₂) := h₁.1.sub h₂.1
  have hbil0 : M.bilinearForm ε₁ ε₂ (uN₁ - uN₂) (uN₁ - uN₂) = 0 := by
    rw [M.bilinearForm_sub_left hT ε₁ ε₂ hb.continuous.continuousOn hc h₁.1.isPiecewiseC1
      h₂.1.isPiecewiseC1 hdiff.isPiecewiseC1, h₁.2 _ hdiff, h₂.2 _ hdiff, sub_self]
  have hE_le : energyNormSq ε₁ (uN₁ - uN₂) ≤ 0 := by
    nlinarith [M.coercivity_bilinearForm_fem hT hco hb hc hε₁ hdiff,
      coercivityConst_pos hco.gamma_pos]
  have hE0 : energyNormSq ε₁ (uN₁ - uN₂) = 0 := le_antisymm hE_le
    (add_nonneg (mul_nonneg hε₁ (h1SeminormSqOn_nonneg _ _)) (l2NormSqOn_nonneg _ _))
  exact ⟨fun p hp ↦ sub_eq_zero.mp
      (eq_zero_on_unitSquareClosed_of_energyNormSq_le_zero hε₁ hdiff.1.1 hE_le p hp),
    by rw [energyNorm_def, energyNormOn_def, ← energyNormSq_def, hE0, Real.sqrt_zero]⟩
/-- Strict function-level uniqueness in `T.zeroExtendedFiniteElementSubmodule k`. -/
theorem TwoParamCoeffs.isDiscreteFEMSolution_unique_zeroExtended (M : TwoParamCoeffs)
    {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} {lam beta gamma ε₁ ε₂ : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hb : ContDiff ℝ 1 M.b)
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) (hε₁ : 0 ≤ ε₁) {f : ℝ × ℝ → ℝ}
    {uN₁ uN₂ : T.zeroExtendedFiniteElementSubmodule k}
    (h₁ : M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN₁) (h₂ : M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN₂) :
    uN₁ = uN₂ := by
  have hcl := (M.isDiscreteFEMSolution_unique_on_unitSquareClosed hT hco hb hc hε₁ h₁ h₂).1
  ext p; by_cases hp : p ∈ unitSquareClosed
  · exact hcl p hp
  · rw [uN₁.2.2 p hp, uN₂.2.2 p hp]
/-- Canonical chosen discrete finite element solution `u^N ∈ V^N` (extended by `0` outside
`unitSquareClosed`), defaulting to `0` when no discrete solution exists. -/
def TwoParamCoeffs.femSolution (M : TwoParamCoeffs) (T : TensorMesh) (k : ℕ)
    (ε₁ ε₂ : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := by
  classical
  exact if h : ∃ uN : ℝ × ℝ → ℝ, M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN ∧
      ∀ p ∉ unitSquareClosed, uN p = 0 then Classical.choose h else 0
/-- Specification of `TwoParamCoeffs.femSolution`. -/
theorem TwoParamCoeffs.femSolution_isDiscreteFEMSolution (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k) {lam beta gamma ε₁ ε₂ : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hb : ContDiff ℝ 1 M.b)
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) (hε₁ : 0 ≤ ε₁)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f unitSquareOpen) :
    M.IsDiscreteFEMSolution T k ε₁ ε₂ f (M.femSolution T k ε₁ ε₂ f) ∧
      ∀ p ∉ unitSquareClosed, M.femSolution T k ε₁ ε₂ f p = 0 := by
  classical
  have hex := M.exists_isDiscreteFEMSolution hT hk hco hb hc hε₁ hf
  unfold TwoParamCoeffs.femSolution; rw [dite_eq_left hex]; exact Classical.choose_spec hex
/-- **Galerkin orthogonality**: `a(u - u^N, v^N) = 0` for every `v^N ∈ V^N`. -/
theorem TwoParamCoeffs.galerkin_orthogonality (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) {k : ℕ} {ε₁ ε₂ : ℝ} {f u uN vN : ℝ × ℝ → ℝ}
    (hsol : M.IsClassicalSolution ε₁ ε₂ f u) (hu : ContDiff ℝ 2 u)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1)) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hfem : M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN) (hvN : T.MemFiniteElementSpace k vN) :
    M.bilinearForm ε₁ ε₂ (u - uN) vN = 0 := by
  rw [M.bilinearForm_sub_left hT ε₁ ε₂ hb hc (.of_contDiff (hu.of_le (by norm_num)))
      hfem.1.isPiecewiseC1 hvN.isPiecewiseC1,
    M.bilinearForm_eq_l2Inner_of_memFiniteElementSpace hT hsol hu hb hc hvN,
    hfem.2 vN hvN, sub_self]

/-- Shifted Galerkin orthogonality (`a(w - u^N, v^N) = a(w - u, v^N)`). -/
theorem TwoParamCoeffs.bilinearForm_sub_femSolution_eq (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) {k : ℕ} {ε₁ ε₂ : ℝ} {f u uN w vN : ℝ × ℝ → ℝ}
    (hsol : M.IsClassicalSolution ε₁ ε₂ f u) (hu : ContDiff ℝ 2 u)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1)) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hfem : M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN) (hw : T.IsPiecewiseC1 w)
    (hvN : T.MemFiniteElementSpace k vN) :
    M.bilinearForm ε₁ ε₂ (w - uN) vN = M.bilinearForm ε₁ ε₂ (w - u) vN := by
  have hu_c1 : T.IsPiecewiseC1 u := .of_contDiff (hu.of_le (by norm_num))
  linarith [M.bilinearForm_sub_left hT ε₁ ε₂ hb hc hw hfem.1.isPiecewiseC1 hvN.isPiecewiseC1,
    M.bilinearForm_sub_left hT ε₁ ε₂ hb hc hw hu_c1 hvN.isPiecewiseC1,
    M.galerkin_orthogonality hT hsol hu hb hc hfem hvN,
    M.bilinearForm_sub_left hT ε₁ ε₂ hb hc hu_c1 hfem.1.isPiecewiseC1 hvN.isPiecewiseC1]

end CoercivityAndFEM

/-! ### 3. Zhang–Lv Layer-Adapted Interpolant $\Pi u$ and Strip Localization -/

section ZhangLvInterpolant

/-- Vertical-strip projection `P v` at transition column `i = 3N / 4` (`\eqref{eq:define-piE}`,
line 567). -/
def projP (T : TensorMesh) (k : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 k, ((∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
      v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k j t) * T.hat2D k (3 * T.N / 4) s j t p) +
    v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k T.N 0) * T.hat2D k (3 * T.N / 4) s T.N 0 p)
theorem projP_def (T : TensorMesh) (k : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    projP T k v p = ∑ s ∈ Finset.Icc 1 k, ((∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
        v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k j t) * T.hat2D k (3 * T.N / 4) s j t p) +
      v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k T.N 0) *
        T.hat2D k (3 * T.N / 4) s T.N 0 p) := rfl
/-- Boundary-correction operator `\Theta v` at `y = 0` and `y = 1` along `i = 3N / 4`
(`\eqref{eq:define-piE}`, line 574). -/
def projTheta (T : TensorMesh) (k : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 k,
    v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k 0 0) * T.hat2D k (3 * T.N / 4) s 0 0 p +
  ∑ s ∈ Finset.Icc 1 k,
    v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k T.N 0) * T.hat2D k (3 * T.N / 4) s T.N 0 p
theorem projTheta_def (T : TensorMesh) (k : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    projTheta T k v p = ∑ s ∈ Finset.Icc 1 k,
        v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k 0 0) * T.hat2D k (3 * T.N / 4) s 0 0 p +
      ∑ s ∈ Finset.Icc 1 k,
        v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k T.N 0) *
          T.hat2D k (3 * T.N / 4) s T.N 0 p := rfl
/-- Modified interpolant `\pi_a E_a = E_a^I - P E_a + \Theta E_a` (`\eqref{eq:define-piE}`). -/
def piMod (T : TensorMesh) (k : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  T.lagrangeInterp k v p - projP T k v p + projTheta T k v p
theorem piMod_def (T : TensorMesh) (k : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    piMod T k v p = T.lagrangeInterp k v p - projP T k v p + projTheta T k v p := rfl
/-- Zhang–Lv layer-adapted interpolant `\Pi u` (`\eqref{eq:Interpolation-u}`). -/
def zhangLvInterp (T : TensorMesh) (k : ℕ) (d : NineTermDecomp) (p : ℝ × ℝ) : ℝ :=
  T.lagrangeInterp k d.S p + T.lagrangeInterp k d.E10 p + piMod T k d.E11 p +
    T.lagrangeInterp k d.E20 p + T.lagrangeInterp k d.E21 p + T.lagrangeInterp k d.E31 p +
    piMod T k d.E32 p + piMod T k d.E33 p + T.lagrangeInterp k d.E34 p
theorem zhangLvInterp_def (T : TensorMesh) (k : ℕ) (d : NineTermDecomp) (p : ℝ × ℝ) :
    zhangLvInterp T k d p =
      T.lagrangeInterp k d.S p + T.lagrangeInterp k d.E10 p + piMod T k d.E11 p +
        T.lagrangeInterp k d.E20 p + T.lagrangeInterp k d.E21 p + T.lagrangeInterp k d.E31 p +
        piMod T k d.E32 p + piMod T k d.E33 p + T.lagrangeInterp k d.E34 p := rfl

/-- Piecewise-`\mathcal{Q}_k` regularity of `projP T k v`. -/
theorem projP_isPiecewiseQk {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) : T.IsPiecewiseQk k (projP T k v) :=
  TensorMesh.IsPiecewiseQk.finset_sum _ fun _ _ ↦ TensorMesh.IsPiecewiseQk.add
    (TensorMesh.IsPiecewiseQk.finset_sum _ fun _ _ ↦ TensorMesh.IsPiecewiseQk.finset_sum _
      fun _ _ ↦ (hT.hat2D_isPiecewiseQk hk _ _ _ _).const_mul _)
    ((hT.hat2D_isPiecewiseQk hk _ _ _ _).const_mul _)
/-- Piecewise-`\mathcal{Q}_k` regularity of `projTheta T k v`. -/
theorem projTheta_isPiecewiseQk {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) : T.IsPiecewiseQk k (projTheta T k v) :=
  TensorMesh.IsPiecewiseQk.add
    (TensorMesh.IsPiecewiseQk.finset_sum _ fun _ _ ↦
      (hT.hat2D_isPiecewiseQk hk _ _ _ _).const_mul _)
    (TensorMesh.IsPiecewiseQk.finset_sum _ fun _ _ ↦
      (hT.hat2D_isPiecewiseQk hk _ _ _ _).const_mul _)
/-- Piecewise-`\mathcal{Q}_k` regularity of `piMod T k v`. -/
theorem piMod_isPiecewiseQk {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) : T.IsPiecewiseQk k (piMod T k v) :=
  ((hT.lagrangeInterp_isPiecewiseQk hk v).sub (projP_isPiecewiseQk hT hk v)).add
    (projTheta_isPiecewiseQk hT hk v)
theorem projP_isPiecewiseC1 {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) : T.IsPiecewiseC1 (projP T k v) := (projP_isPiecewiseQk hT hk v).isPiecewiseC1
theorem projTheta_isPiecewiseC1 {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) : T.IsPiecewiseC1 (projTheta T k v) :=
  (projTheta_isPiecewiseQk hT hk v).isPiecewiseC1
theorem piMod_isPiecewiseC1 {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) : T.IsPiecewiseC1 (piMod T k v) := (piMod_isPiecewiseQk hT hk v).isPiecewiseC1
theorem projP_isPiecewiseContinuous {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) : T.IsPiecewiseContinuous (projP T k v) :=
  (projP_isPiecewiseC1 hT hk v).isPiecewiseContinuous hT
theorem projTheta_isPiecewiseContinuous {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) : T.IsPiecewiseContinuous (projTheta T k v) :=
  (projTheta_isPiecewiseC1 hT hk v).isPiecewiseContinuous hT
theorem piMod_isPiecewiseContinuous {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) : T.IsPiecewiseContinuous (piMod T k v) :=
  (piMod_isPiecewiseC1 hT hk v).isPiecewiseContinuous hT

/-- Explicit interior-node expansion of `projP T k v - projTheta T k v`. -/
theorem projP_sub_projTheta_eq {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    projP T k v p - projTheta T k v p =
      ∑ s ∈ Finset.Icc 1 k, ∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
        if j = 0 ∧ t = 0 then 0
        else v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k j t) *
          T.hat2D k (3 * T.N / 4) s j t p := by
  rw [projP_def, projTheta_def, Finset.sum_add_distrib, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let f : ℕ → ℕ → ℝ := fun j t ↦
    v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k j t) * T.hat2D k (3 * T.N / 4) s j t p
  have h0 : (∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
      if j = 0 ∧ t = 0 then f 0 0 else 0) = f 0 0 := by
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_range.mpr hT.pos) h),
      Finset.sum_eq_single 0 (fun t _ ht ↦ by simp [ht])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]; simp
  have hsplit : (∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k, f j t) = f 0 0 +
      ∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k, if j = 0 ∧ t = 0 then 0 else f j t := by
    rw [← h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs with h00
      · rcases h00 with ⟨rfl, rfl⟩; ring
      · ring
  linarith

/-- `projP T k v - projTheta T k v` belongs to `V^N` whenever `T.IsRegular`, `8 ≤ T.N`, `1 ≤ k`. -/
theorem projP_sub_projTheta_memFiniteElementSpace {T : TensorMesh} (hT : T.IsRegular)
    (hN : 8 ≤ T.N) {k : ℕ} (hk : 1 ≤ k) (v : ℝ × ℝ → ℝ) :
    T.MemFiniteElementSpace k (projP T k v - projTheta T k v) := by
  refine ⟨(projP_isPiecewiseQk hT hk v).sub (projTheta_isPiecewiseQk hT hk v), fun p hp ↦ ?_⟩
  change projP T k v p - projTheta T k v p = 0; rw [projP_sub_projTheta_eq hT hk v p]
  refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun j hj ↦
    Finset.sum_eq_zero fun t ht ↦ ?_
  split_ifs with h00
  · rfl
  · have hs' := Finset.mem_Icc.mp hs
    have hj' := Finset.mem_range.mp hj; have ht' := Finset.mem_range.mp ht
    rcases eq_or_lt_of_le hs'.2 with rfl | hsk
    · rw [TensorMesh.hat2D_def, TensorMesh.hatX_def, hat1D_last_eq_succ_zero hk (by omega),
        ← TensorMesh.hatX_def, ← TensorMesh.hat2D_def,
        hT.hat2D_vanishesOnBoundary hk (mem_nodeFinset_iff.mpr (Or.inl ⟨by omega, hk⟩))
          (mem_nodeFinset_iff.mpr (Or.inl ⟨hj', ht'⟩)) (by omega) (by omega) h00 (by omega) p hp,
        mul_zero]
    · rw [hT.hat2D_vanishesOnBoundary hk (mem_nodeFinset_iff.mpr (Or.inl ⟨by omega, hsk⟩))
          (mem_nodeFinset_iff.mpr (Or.inl ⟨hj', ht'⟩)) (by omega) (by omega) h00 (by omega) p hp,
        mul_zero]

private lemma subnodeX_mem_Icc_of_mem {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    {q : ℕ × ℕ} (hq : q ∈ nodeFinset T.N k) : T.subnodeX k q.1 q.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases mem_nodeFinset_iff.mp hq with ⟨hi, hs⟩ | ⟨h1, h2⟩
  · exact hT.subnodeX_mem_Icc hi hs.le
  · rw [h1, h2, TensorMesh.subnodeX_zero]; exact hT.x_mem_Icc le_rfl

/-- **Representation `\eqref{eq:piu}`**: whenever `d.DecomposesOnClosed u`,
`\Pi u = u^I - (P E_{11} - \Theta E_{11}) - (P E_{32} - \Theta E_{32}) - (P E_{33} - \Theta E_{33})`
identically on `ℝ × ℝ`. -/
theorem zhangLvInterp_eq_lagrangeInterp_sub {T : TensorMesh} (hT : T.IsRegular) (k : ℕ)
    {d : NineTermDecomp} {u : ℝ × ℝ → ℝ} (hd : d.DecomposesOnClosed u) (p : ℝ × ℝ) :
    zhangLvInterp T k d p = T.lagrangeInterp k u p -
      ((projP T k d.E11 p - projTheta T k d.E11 p) +
       (projP T k d.E32 p - projTheta T k d.E32 p) +
       (projP T k d.E33 p - projTheta T k d.E33 p)) := by
  have hadd : ∀ a b : ℝ × ℝ → ℝ,
      T.lagrangeInterp k (fun q ↦ a q + b q) p = T.lagrangeInterp k a p + T.lagrangeInterp k b p :=
    fun _ _ ↦ by simp only [TensorMesh.lagrangeInterp_def, add_mul, Finset.sum_add_distrib]
  have hc : T.lagrangeInterp k u p = T.lagrangeInterp k d.total p := by
    rw [TensorMesh.lagrangeInterp_def, TensorMesh.lagrangeInterp_def]
    refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
    have hx := subnodeX_mem_Icc_of_mem hT hq₁
    have hy := subnodeX_mem_Icc_of_mem (T.isRegular_swap_iff.mpr hT) hq₂
    rw [hd _ (mem_unitSquareClosed_iff.mpr ⟨hx.1, hx.2, hy.1, hy.2⟩)]
  have huI : T.lagrangeInterp k u p =
      T.lagrangeInterp k d.S p + T.lagrangeInterp k d.E10 p + T.lagrangeInterp k d.E11 p +
        T.lagrangeInterp k d.E20 p + T.lagrangeInterp k d.E21 p + T.lagrangeInterp k d.E31 p +
        T.lagrangeInterp k d.E32 p + T.lagrangeInterp k d.E33 p + T.lagrangeInterp k d.E34 p := by
    rw [hc]; change T.lagrangeInterp k (fun q ↦ d.S q + d.E10 q + d.E11 q + d.E20 q +
      d.E21 q + d.E31 q + d.E32 q + d.E33 q + d.E34 q) p = _; simp only [hadd]
  rw [zhangLvInterp_def, piMod_def, piMod_def, piMod_def, huI]; ring

/-- If `u` satisfies `IsDirichletBC u`, then `T.lagrangeInterp k u ∈ V^N`. -/
theorem lagrangeInterp_memFiniteElementSpace {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) :
    T.MemFiniteElementSpace k (T.lagrangeInterp k u) := by
  refine ⟨hT.lagrangeInterp_isPiecewiseQk hk u, fun p hp ↦ ?_⟩
  rw [TensorMesh.lagrangeInterp_def]
  refine Finset.sum_eq_zero fun q₁ hq₁ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦ ?_
  by_cases hbd : (q₁.1 = 0 ∧ q₁.2 = 0) ∨ (q₁.1 = T.N ∧ q₁.2 = 0) ∨
      (q₂.1 = 0 ∧ q₂.2 = 0) ∨ (q₂.1 = T.N ∧ q₂.2 = 0)
  · have hx := subnodeX_mem_Icc_of_mem hT hq₁
    have hy := subnodeX_mem_Icc_of_mem (T.isRegular_swap_iff.mpr hT) hq₂
    have hu0 : u (T.subnodeX k q₁.1 q₁.2, T.subnodeY k q₂.1 q₂.2) = 0 := by
      apply hu; refine mem_unitSquareBoundary_iff_sides.mpr ⟨⟨hx.1, hx.2, hy.1, hy.2⟩, ?_⟩
      rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, TensorMesh.subnodeX_zero]; exact Or.inl hT.2.2.2.1
      · rw [h1, h2, TensorMesh.subnodeX_zero]; exact Or.inr (Or.inl hT.2.2.2.2.1)
      · rw [h1, h2, TensorMesh.subnodeY_zero]; exact Or.inr (Or.inr (Or.inl hT.2.2.2.2.2.1))
      · rw [h1, h2, TensorMesh.subnodeY_zero]; exact Or.inr (Or.inr (Or.inr hT.2.2.2.2.2.2))
    rw [hu0, zero_mul]
  · rw [hT.hat2D_vanishesOnBoundary hk hq₁ hq₂ (fun h ↦ hbd (Or.inl h))
      (fun h ↦ hbd (Or.inr (Or.inl h))) (fun h ↦ hbd (Or.inr (Or.inr (Or.inl h))))
      (fun h ↦ hbd (Or.inr (Or.inr (Or.inr h)))) p hp, mul_zero]

/-- **Conforming membership `\Pi u ∈ V^N` (line 593)**. -/
theorem zhangLvInterp_memFiniteElementSpace {T : TensorMesh} (hT : T.IsRegular)
    (hN : 8 ≤ T.N) {k : ℕ} (hk : 1 ≤ k) {d : NineTermDecomp} {u : ℝ × ℝ → ℝ}
    (hd : d.DecomposesOnClosed u) (hbc : IsDirichletBC u) :
    T.MemFiniteElementSpace k (zhangLvInterp T k d) := by
  rw [show zhangLvInterp T k d = T.lagrangeInterp k u -
      ((projP T k d.E11 - projTheta T k d.E11) + (projP T k d.E32 - projTheta T k d.E32) +
        (projP T k d.E33 - projTheta T k d.E33)) from
      funext (zhangLvInterp_eq_lagrangeInterp_sub hT k hd)]
  exact (lagrangeInterp_memFiniteElementSpace hT hk hbc).sub
    (((projP_sub_projTheta_memFiniteElementSpace hT hN hk d.E11).add
      (projP_sub_projTheta_memFiniteElementSpace hT hN hk d.E32)).add
      (projP_sub_projTheta_memFiniteElementSpace hT hN hk d.E33))

/-! #### Strip Localization of `projP`, `projTheta`, and `piMod` -/

private def cellNode (k m : ℕ) (r : Fin (k + 1)) : ℕ × ℕ :=
  if (r : ℕ) < k then (m, (r : ℕ)) else (m + 1, 0)
private lemma cellNode_mem_nodeFinset {N k m : ℕ} (hk : 1 ≤ k) (hm : m < N) (r : Fin (k + 1)) :
    cellNode k m r ∈ nodeFinset N k := by
  unfold cellNode; split_ifs with hr
  · exact mem_nodeFinset_iff.mpr (Or.inl ⟨hm, hr⟩)
  · exact (eq_or_lt_of_le (Nat.succ_le_of_lt hm)).elim
      (fun hEq ↦ mem_nodeFinset_iff.mpr (Or.inr ⟨hEq, rfl⟩))
      (fun hlt ↦ mem_nodeFinset_iff.mpr (Or.inl ⟨hlt, hk⟩))
private lemma subnodeX_cellNode (T : TensorMesh) {k m : ℕ} (hk : 1 ≤ k) (r : Fin (k + 1)) :
    T.subnodeX k (cellNode k m r).1 (cellNode k m r).2 = localNode k (T.x m) (T.x (m + 1)) r := by
  unfold cellNode; split_ifs with hr
  · simp [TensorMesh.subnodeX_def, TensorMesh.hx_def, localNode_def, refNode_def]
  · have hlast : r = Fin.last k := by ext; simp; omega
    rw [hlast, TensorMesh.subnodeX_zero, localNode_last hk]
private lemma cellNode_injective (k m : ℕ) : Function.Injective (cellNode k m) := fun r₁ r₂ h ↦ by
  unfold cellNode at h; by_cases h1 : (r₁ : ℕ) < k <;> by_cases h2 : (r₂ : ℕ) < k <;>
    simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h <;> (ext; omega)
private lemma localNode_eq_subnodeX_iff {T : TensorMesh} (hT : T.IsRegular) {k m i s : ℕ}
    (hk : 1 ≤ k) (hm : m < T.N) (hi : (i, s) ∈ nodeFinset T.N k) (r : Fin (k + 1)) :
    localNode k (T.x m) (T.x (m + 1)) r = T.subnodeX k i s ↔ cellNode k m r = (i, s) := by
  rw [← subnodeX_cellNode T hk r]
  exact ⟨fun h ↦ subnodeX_injOn_nodeFinset hT hk (cellNode_mem_nodeFinset hk hm r) hi h,
    fun h ↦ by rw [h]⟩
private lemma hat2D_eq_sum_on_rect {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i s j t m n : ℕ} (hix : (i, s) ∈ nodeFinset T.N k) (hjy : (j, t) ∈ nodeFinset T.N k)
    (hm : m < T.N) (hn : n < T.N) {p : ℝ × ℝ} (hp : p ∈ T.rect m n) :
    T.hat2D k i s j t p = ∑ r₁ : Fin (k + 1), ∑ r₂ : Fin (k + 1),
      (if cellNode k m r₁ = (i, s) ∧ cellNode k n r₂ = (j, t) then 1 else 0) *
        scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 *
        scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 := by
  rw [← lagrangeInterp_delta_eq_hat2D hT hk hix hjy p, hT.lagrangeInterp_eq_on_rect hk _ hm hn hp]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hy_iff : localNode k (T.y n) (T.y (n + 1)) r₂ = T.subnodeY k j t ↔
      cellNode k n r₂ = (j, t) :=
    localNode_eq_subnodeX_iff (T.isRegular_swap_iff.mpr hT) hk hn hjy r₂
  simp only [Prod.mk.injEq, localNode_eq_subnodeX_iff hT hk hm hix r₁, hy_iff]
private lemma hat2D_eq_zero_of_x_ne {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i s j t m n : ℕ} (hix : (i, s) ∈ nodeFinset T.N k) (hjy : (j, t) ∈ nodeFinset T.N k)
    (hm : m < T.N) (hn : n < T.N) {p : ℝ × ℝ} (hp : p ∈ T.rect m n)
    (h1 : ¬ (i = m ∧ s < k)) (h2 : ¬ (i = m + 1 ∧ s = 0)) :
    T.hat2D k i s j t p = 0 := by
  rw [hat2D_eq_sum_on_rect hT hk hix hjy hm hn hp]
  refine Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
  have hne : cellNode k m r₁ ≠ (i, s) := by
    unfold cellNode; split_ifs with hr
    · exact fun h ↦ h1 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2 ▸ hr⟩
    · exact fun h ↦ h2 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
  simp [hne]
private lemma hat2D_col_zero_of_ne {T : TensorMesh} (hT : T.IsRegular) (hN : 8 ≤ T.N) {k : ℕ}
    (hk : 1 ≤ k) {s j t m n : ℕ} (hs : s ∈ Finset.Icc 1 k) (hjy : (j, t) ∈ nodeFinset T.N k)
    (hm : m < T.N) (hn : n < T.N) {p : ℝ × ℝ} (hp : p ∈ T.rect m n)
    (hne0 : m ≠ 3 * T.N / 4) (hne1 : m ≠ 3 * T.N / 4 + 1) :
    T.hat2D k (3 * T.N / 4) s j t p = 0 := by
  have hs' := Finset.mem_Icc.mp hs
  rcases eq_or_lt_of_le hs'.2 with rfl | hsk
  · rw [TensorMesh.hat2D_def, TensorMesh.hatX_def, hat1D_last_eq_succ_zero hk (by omega),
      ← TensorMesh.hatX_def, ← TensorMesh.hat2D_def]
    exact hat2D_eq_zero_of_x_ne hT hk (mem_nodeFinset_iff.mpr (Or.inl ⟨by omega, hk⟩)) hjy
      hm hn hp (by omega) (by omega)
  · exact hat2D_eq_zero_of_x_ne hT hk (mem_nodeFinset_iff.mpr (Or.inl ⟨by omega, hsk⟩)) hjy
      hm hn hp (by omega) (by omega)
private lemma exists_cell_of_subRect {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ < i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ < j₂) (hj₂ : j₂ ≤ T.N)
    {p : ℝ × ℝ} (hp : p ∈ T.subRect i₁ i₂ j₁ j₂) :
    ∃ m < T.N, ∃ n < T.N, i₁ ≤ m ∧ m < i₂ ∧ j₁ ≤ n ∧ n < j₂ ∧ p ∈ T.rect m n := by
  rw [hT.subRect_eq_biUnion_rect hi hi₂ hj hj₂] at hp
  simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_Ico, exists_prop, Prod.exists] at hp
  rcases hp with ⟨m, n, ⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hpmn⟩
  exact ⟨m, hm2.trans_le hi₂, n, hn2.trans_le hj₂, hm1, hm2, hn1, hn2, hpmn⟩
private lemma projP_projTheta_piMod_of_hat2D_zero {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) (v : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hhat0 : ∀ s ∈ Finset.Icc 1 k, ∀ q ∈ nodeFinset T.N k,
      T.hat2D k (3 * T.N / 4) s q.1 q.2 p = 0) :
    projP T k v p = 0 ∧ projTheta T k v p = 0 ∧ piMod T k v p = T.lagrangeInterp k v p := by
  have hP : projP T k v p = 0 := by
    rw [projP_def]; refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [hhat0 s hs (T.N, 0) (mem_nodeFinset_iff.mpr (Or.inr ⟨rfl, rfl⟩)), mul_zero, add_zero]
    exact Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun t ht ↦ by
      rw [hhat0 s hs (j, t) (mem_nodeFinset_iff.mpr
        (Or.inl ⟨Finset.mem_range.mp hj, Finset.mem_range.mp ht⟩)), mul_zero]
  have hTh : projTheta T k v p = 0 := by
    rw [projTheta_def, Finset.sum_eq_zero fun s hs ↦ by
      rw [hhat0 s hs (0, 0) (mem_nodeFinset_iff.mpr (Or.inl ⟨hT.pos, hk⟩)), mul_zero],
      Finset.sum_eq_zero fun s hs ↦ by
      rw [hhat0 s hs (T.N, 0) (mem_nodeFinset_iff.mpr (Or.inr ⟨rfl, rfl⟩)), mul_zero], add_zero]
  exact ⟨hP, hTh, by rw [piMod_def, hP, hTh]; ring⟩

/-- Left-strip vanishing: for `p ∈ unitSquareClosed` with `p.1 ≤ T.x (3 * T.N / 4)`,
`projP T k v p = 0`, `projTheta T k v p = 0`, and `piMod T k v p = T.lagrangeInterp k v p`. -/
theorem piMod_eq_lagrangeInterp_of_le_left {T : TensorMesh} (hT : T.IsRegular)
    (hN : 8 ≤ T.N) {k : ℕ} (hk : 1 ≤ k) (v : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) (hx : p.1 ≤ T.x (3 * T.N / 4)) :
    projP T k v p = 0 ∧ projTheta T k v p = 0 ∧ piMod T k v p = T.lagrangeInterp k v p := by
  have hsub : p ∈ T.subRect 0 (3 * T.N / 4) 0 T.N := by
    rw [T.subRect_eq_rectSet, mem_rectSet_iff, hT.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2]
    rw [mem_unitSquareClosed_iff] at hp; exact ⟨hp.1, hx, hp.2.2.1, hp.2.2.2⟩
  obtain ⟨m, hm, n, hn, _, hm_lt, _, _, hpmn⟩ :=
    exists_cell_of_subRect hT (by omega) (by omega) hT.pos le_rfl hsub
  exact projP_projTheta_piMod_of_hat2D_zero hT hk v fun s hs q hq ↦
    hat2D_col_zero_of_ne hT hN hk hs hq hm hn hpmn (by omega) (by omega)

/-- Right-strip vanishing: for `p ∈ unitSquareClosed` with `T.x (3 * T.N / 4 + 2) ≤ p.1`,
`projP T k v p = 0`, `projTheta T k v p = 0`, and `piMod T k v p = T.lagrangeInterp k v p`. -/
theorem piMod_eq_lagrangeInterp_of_ge_right {T : TensorMesh} (hT : T.IsRegular)
    (hN : 8 ≤ T.N) {k : ℕ} (hk : 1 ≤ k) (v : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) (hx : T.x (3 * T.N / 4 + 2) ≤ p.1) :
    projP T k v p = 0 ∧ projTheta T k v p = 0 ∧ piMod T k v p = T.lagrangeInterp k v p := by
  refine projP_projTheta_piMod_of_hat2D_zero hT hk v fun s hs q hq ↦ ?_
  have hs' := Finset.mem_Icc.mp hs
  rcases eq_or_lt_of_le (show 3 * T.N / 4 + 2 ≤ T.N by omega) with hEq | hlt
  · have hsub : p ∈ T.subRect (T.N - 1) T.N 0 T.N := by
      rw [T.subRect_eq_rectSet, mem_rectSet_iff, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2]
      rw [mem_unitSquareClosed_iff] at hp; rw [hEq, hT.2.2.2.2.1] at hx
      exact ⟨(hT.x_mem_Icc (by omega)).2.trans (by linarith), hp.2.1, hp.2.2.1, hp.2.2.2⟩
    have hx1 : p.1 = T.x T.N := by
      rw [mem_unitSquareClosed_iff] at hp; rw [hEq] at hx; linarith [hT.2.2.2.2.1]
    obtain ⟨m, hm, n, hn, hm_ge, _, _, _, hpmn⟩ :=
      exists_cell_of_subRect hT (by omega) le_rfl hT.pos le_rfl hsub
    have hm_eq : m = 3 * T.N / 4 + 1 := by omega
    rcases eq_or_lt_of_le hs'.2 with hsk_eq | hsk
    · rw [hsk_eq, TensorMesh.hat2D_def, TensorMesh.hatX_def, hat1D_last_eq_succ_zero hk (by omega),
        ← TensorMesh.hatX_def, ← TensorMesh.hat2D_def, ← hm_eq,
        hat2D_eq_sum_on_rect hT hk (mem_nodeFinset_iff.mpr (Or.inl ⟨hm, hk⟩)) hq hm hn hpmn]
      refine Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
      by_cases hr0 : r₁ = 0
      · subst hr0; rw [hx1, show T.N = m + 1 by omega]
        have hne0 : (0 : Fin (k + 1)) ≠ Fin.last k := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hz : scaledBasis k (T.x m) (T.x (m + 1)) 0 (T.x (m + 1)) = 0 := by
          simpa [localNode_last hk, hne0] using scaledBasis_eval_localNode k
            (hT.x_lt_x (lt_add_one m) hm).ne 0 (Fin.last k)
        rw [hz]; ring
      · have hne : cellNode k m r₁ ≠ (m, 0) := by
          unfold cellNode; split_ifs with hr
          · exact fun h ↦ hr0 (Fin.ext (Prod.mk.inj h).2)
          · simp
        simp [hne]
    · exact hat2D_eq_zero_of_x_ne hT hk (mem_nodeFinset_iff.mpr (Or.inl ⟨by omega, hsk⟩)) hq
        hm hn hpmn (by omega) (by omega)
  · have hsub : p ∈ T.subRect (3 * T.N / 4 + 2) T.N 0 T.N := by
      rw [T.subRect_eq_rectSet, mem_rectSet_iff, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2]
      rw [mem_unitSquareClosed_iff] at hp; exact ⟨hx, hp.2.1, hp.2.2.1, hp.2.2.2⟩
    obtain ⟨m, hm, n, hn, hm_ge, _, _, _, hpmn⟩ :=
      exists_cell_of_subRect hT hlt le_rfl hT.pos le_rfl hsub
    exact hat2D_col_zero_of_ne hT hN hk hs hq hm hn hpmn (by omega) (by omega)

/-- Right transition strip localization on `[x_{3N/4 + 1}, x_{3N/4 + 2}] × [0, 1]`: only the
`s = k` term of `projP - projTheta` survives. -/
theorem piMod_eq_on_transition_right {T : TensorMesh} (hT : T.IsRegular)
    (hN : 8 ≤ T.N) {k : ℕ} (hk : 1 ≤ k) (v : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ T.subRect (3 * T.N / 4 + 1) (3 * T.N / 4 + 2) 0 T.N) :
    piMod T k v p = T.lagrangeInterp k v p -
      ∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
        if j = 0 ∧ t = 0 then 0
        else v (T.x (3 * T.N / 4 + 1), T.subnodeY k j t) *
          T.hat2D k (3 * T.N / 4 + 1) 0 j t p := by
  obtain ⟨m, hm, n, hn, hm1, hm2, _, _, hpmn⟩ :=
    exists_cell_of_subRect hT (by omega) (by omega) hT.pos le_rfl hp
  rw [show piMod T k v p = T.lagrangeInterp k v p - (projP T k v p - projTheta T k v p) by
      rw [piMod_def]; ring, projP_sub_projTheta_eq hT hk v p]
  congr 1; rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h0
    · rfl
    · rw [T.subnodeX_self hk, TensorMesh.hat2D_def, TensorMesh.hatX_def,
        hat1D_last_eq_succ_zero hk (by omega), ← TensorMesh.hatX_def, ← TensorMesh.hat2D_def]
  · intro s hs hsk
    have hslt : s < k := lt_of_le_of_ne (Finset.mem_Icc.mp hs).2 hsk
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun t ht ↦ ?_
    split_ifs with h0
    · rfl
    · rw [hat2D_eq_zero_of_x_ne hT hk (mem_nodeFinset_iff.mpr (Or.inl ⟨by omega, hslt⟩))
        (mem_nodeFinset_iff.mpr (Or.inl ⟨Finset.mem_range.mp hj, Finset.mem_range.mp ht⟩))
        hm hn hpmn (by omega) (by omega), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) h

/-- Left transition strip localization on `[x_{3N/4}, x_{3N/4 + 1}] × [0, 1]` (lines 1932, 2079):
`piMod T k v` reduces to the left-edge values at `x_{3N/4}` plus the bottom/top boundary terms. -/
theorem piMod_eq_on_transition_left {T : TensorMesh} (hT : T.IsRegular)
    (hN : 8 ≤ T.N) {k : ℕ} (hk : 1 ≤ k) (v : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ T.subRect (3 * T.N / 4) (3 * T.N / 4 + 1) 0 T.N) :
    piMod T k v p =
      (∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
          v (T.x (3 * T.N / 4), T.subnodeY k j t) * T.hat2D k (3 * T.N / 4) 0 j t p) +
        (∑ s ∈ Finset.Icc 1 k,
          v (T.subnodeX k (3 * T.N / 4) s, 0) * T.hat2D k (3 * T.N / 4) s 0 0 p) +
        (∑ s ∈ Finset.range (k + 1),
          v (T.subnodeX k (3 * T.N / 4) s, 1) * T.hat2D k (3 * T.N / 4) s T.N 0 p) := by
  obtain ⟨m, hm, n, hn, hm1, hm2, _, _, hpmn⟩ :=
    exists_cell_of_subRect hT (by omega) (by omega) hT.pos le_rfl hp
  have hm_eq : m = 3 * T.N / 4 := by omega
  let rowSum : ℕ → ℕ → ℝ := fun a b ↦
    (∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
      v (T.subnodeX k a b, T.subnodeY k j t) * T.hat2D k a b j t p) +
    v (T.subnodeX k a b, T.subnodeY k T.N 0) * T.hat2D k a b T.N 0 p
  have hlag_col : T.lagrangeInterp k v p = rowSum m 0 + projP T k v p := by
    rw [TensorMesh.lagrangeInterp_def]
    let activeX : Finset (ℕ × ℕ) := insert (m + 1, 0) ((Finset.range k).image fun s ↦ (m, s))
    have hact_sub : activeX ⊆ nodeFinset T.N k := fun q hq ↦ by
      simp only [activeX, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hq
      rcases hq with rfl | ⟨s, hs, rfl⟩
      · exact mem_nodeFinset_iff.mpr (Or.inl ⟨by omega, hk⟩)
      · exact mem_nodeFinset_iff.mpr (Or.inl ⟨hm, hs⟩)
    rw [← Finset.sum_subset hact_sub]
    · rw [Finset.sum_insert (by simp : (m + 1, 0) ∉ (Finset.range k).image fun s ↦ (m, s)),
        Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      have hsplit_y : ∀ a b : ℕ, (∑ q₂ ∈ nodeFinset T.N k,
          v (T.subnodeX k a b, T.subnodeY k q₂.1 q₂.2) * T.hat2D k a b q₂.1 q₂.2 p) =
          rowSum a b := fun a b ↦ by
        rw [nodeFinset_def, Finset.sum_insert (by simp), Finset.sum_product, add_comm]
      simp_rw [hsplit_y]
      have hrk : Finset.range k = insert 0 (Finset.Ico 1 k) := by
        ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hik : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hlast : rowSum m k = rowSum (m + 1) 0 := by
        have hx_eq : T.subnodeX k m k = T.subnodeX k (m + 1) 0 := by
          rw [T.subnodeX_self hk, TensorMesh.subnodeX_zero]
        have hhat_eq : ∀ j t, T.hat2D k m k j t p = T.hat2D k (m + 1) 0 j t p := fun j t ↦ by
          rw [TensorMesh.hat2D_def, TensorMesh.hat2D_def, TensorMesh.hatX_def, TensorMesh.hatX_def,
            hat1D_last_eq_succ_zero hk hm]
        simp only [rowSum, hx_eq, hhat_eq]
      rw [projP_def, ← hm_eq]; change rowSum (m + 1) 0 + ∑ s ∈ Finset.range k, rowSum m s =
        rowSum m 0 + ∑ s ∈ Finset.Icc 1 k, rowSum m s
      rw [hrk, Finset.sum_insert (by simp [Finset.mem_Ico]),
        hik, Finset.sum_insert (by simp [Finset.mem_Ico]), hlast]; ring
    · intro q₁ hq₁ hnot; refine Finset.sum_eq_zero fun q₂ hq₂ ↦ ?_
      simp only [activeX, Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
        not_and] at hnot
      rw [hat2D_eq_zero_of_x_ne hT hk hq₁ hq₂ hm hn hpmn
        (fun h ↦ hnot.2 q₁.2 h.2 (Prod.ext h.1.symm rfl))
        (fun h ↦ hnot.1 (Prod.ext h.1 h.2)), mul_zero]
  rw [piMod_def, hlag_col, projTheta_def, ← hm_eq]; dsimp only [rowSum]
  have hrsucc : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrsucc, Finset.sum_insert (by simp [Finset.mem_Icc]), TensorMesh.subnodeX_zero,
    TensorMesh.subnodeY_zero, TensorMesh.subnodeY_zero, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2]; ring

end ZhangLvInterpolant

/-! ### 4. Lemma 5: Cellwise Anisotropic Interpolation Error and Nodal Basis Norm Bounds -/

section Lemma5AndBasisBounds

private lemma l2NormSqOn_dX_eq_of_eqOn_rect (T : TensorMesh) (m n : ℕ)
    {u g : ℝ × ℝ → ℝ} (hEq : Set.EqOn u g (T.rect m n)) :
    l2NormSqOn (T.rect m n) (partialDerivX u) = l2NormSqOn (T.rect m n) (partialDerivX g) := by
  rw [T.rect_eq_rectSet] at hEq
  rw [l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n),
    l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n)]
  exact l2NormSqOn_congr (measurableSet_openRect T m n) fun p hp ↦ by
    rw [T.openRect_eq_openRectSet] at hp; exact partialDerivX_eq_of_hasC1ExtensionOn hEq hp
private lemma l2NormSqOn_dY_eq_of_eqOn_rect (T : TensorMesh) (m n : ℕ)
    {u g : ℝ × ℝ → ℝ} (hEq : Set.EqOn u g (T.rect m n)) :
    l2NormSqOn (T.rect m n) (partialDerivY u) = l2NormSqOn (T.rect m n) (partialDerivY g) := by
  rw [T.rect_eq_rectSet] at hEq
  rw [l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n),
    l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n)]
  exact l2NormSqOn_congr (measurableSet_openRect T m n) fun p hp ↦ by
    rw [T.openRect_eq_openRectSet] at hp; exact partialDerivY_eq_of_hasC1ExtensionOn hEq hp
private lemma sub_lagrangeInterp_eqOn_rect {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {i j : ℕ} (hi : i < T.N) (hj : j < T.N) (v : ℝ × ℝ → ℝ) :
    Set.EqOn (fun p ↦ v p - T.lagrangeInterp k v p)
      (fun p ↦ v p - lagrangeInterp2D k (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)) v p)
      (T.rect i j) := fun p hp ↦ by
  dsimp only; rw [hT.lagrangeInterp_eq_on_rect hk v hi hj hp, lagrangeInterp2D_def]
  simp only [rectNode_def, rectBasis_def, mul_assoc]

/-- Squared $L^2$ form of **Lemma 5** (`\label{eq:Interpolation-error}`) on `T.rect i j`. -/
theorem l2NormSqOn_sub_lagrangeInterp_rect_le {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {i j : ℕ} (hi : i < T.N) (hj : j < T.N)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (T.rect i j) (fun p ↦ v p - T.lagrangeInterp k v p) ≤
      apelL2Const k * ∑ r ∈ Finset.range (k + 2), (T.hx i) ^ (2 * (k + 1 - r)) * (T.hy j) ^ (2 * r)
        * l2NormSqOn (T.rect i j) (iteratedPartialDeriv (k + 1 - r) r v) := by
  rw [l2NormSqOn_congr (T.measurableSet_rect i j) (sub_lagrangeInterp_eqOn_rect hT hk hi hj v),
    T.rect_eq_rectSet]
  simpa only [TensorMesh.hx_def, TensorMesh.hy_def] using l2NormSqOn_sub_lagrangeInterp2D_le_sum hk
    (hT.x_lt_x (lt_add_one i) hi) (hT.y_lt_y (lt_add_one j) hj) hv
/-- Squared $H^1$-in-$x$ form of **Lemma 5** (`\label{eq:Interpolation-error}`) on `T.rect i j`. -/
theorem l2NormSqOn_partialDerivX_sub_lagrangeInterp_rect_le {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) {i j : ℕ} (hi : i < T.N) (hj : j < T.N)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (T.rect i j) (partialDerivX (fun p ↦ v p - T.lagrangeInterp k v p)) ≤
      apelH1Const k * ∑ r ∈ Finset.range (k + 1), (T.hx i) ^ (2 * (k - r)) * (T.hy j) ^ (2 * r) *
        l2NormSqOn (T.rect i j) (iteratedPartialDeriv (k - r + 1) r v) := by
  rw [l2NormSqOn_dX_eq_of_eqOn_rect T i j (sub_lagrangeInterp_eqOn_rect hT hk hi hj v),
    T.rect_eq_rectSet]
  simpa only [TensorMesh.hx_def, TensorMesh.hy_def] using
    l2NormSqOn_partialDerivX_sub_lagrangeInterp2D_le_sum hk (hT.x_lt_x (lt_add_one i) hi)
      (hT.y_lt_y (lt_add_one j) hj) hv
/-- Squared $H^1$-in-$y$ form of **Lemma 5** (`\label{eq:Interpolation-error}`) on `T.rect i j`. -/
theorem l2NormSqOn_partialDerivY_sub_lagrangeInterp_rect_le {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) {i j : ℕ} (hi : i < T.N) (hj : j < T.N)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (T.rect i j) (partialDerivY (fun p ↦ v p - T.lagrangeInterp k v p)) ≤
      apelH1Const k * ∑ r ∈ Finset.range (k + 1), (T.hx i) ^ (2 * (k - r)) * (T.hy j) ^ (2 * r) *
        l2NormSqOn (T.rect i j) (iteratedPartialDeriv (k - r) (r + 1) v) := by
  rw [l2NormSqOn_dY_eq_of_eqOn_rect T i j (sub_lagrangeInterp_eqOn_rect hT hk hi hj v),
    T.rect_eq_rectSet]
  simpa only [TensorMesh.hx_def, TensorMesh.hy_def] using
    l2NormSqOn_partialDerivY_sub_lagrangeInterp2D_le_sum hk (hT.x_lt_x (lt_add_one i) hi)
      (hT.y_lt_y (lt_add_one j) hj) hv
/-- Non-squared $L^2$ form of **Lemma 5** (`\label{eq:Interpolation-error}`) on `T.rect i j`. -/
theorem l2NormOn_sub_lagrangeInterp_rect_le {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {i j : ℕ} (hi : i < T.N) (hj : j < T.N)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormOn (T.rect i j) (fun p ↦ v p - T.lagrangeInterp k v p) ≤
      Real.sqrt (apelL2Const k) * ∑ r ∈ Finset.range (k + 2), (T.hx i) ^ (k + 1 - r) *
        (T.hy j) ^ r * l2NormOn (T.rect i j) (iteratedPartialDeriv (k + 1 - r) r v) := by
  rw [l2NormOn_def, l2NormSqOn_congr (T.measurableSet_rect i j)
    (sub_lagrangeInterp_eqOn_rect hT hk hi hj v), ← l2NormOn_def, T.rect_eq_rectSet]
  simpa only [TensorMesh.hx_def, TensorMesh.hy_def] using l2NormOn_sub_lagrangeInterp2D_le_sum hk
    (hT.x_lt_x (lt_add_one i) hi) (hT.y_lt_y (lt_add_one j) hj) hv
/-- Non-squared $H^1$-in-$x$ form of **Lemma 5** (`\label{eq:Interpolation-error}`). -/
theorem l2NormOn_partialDerivX_sub_lagrangeInterp_rect_le {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) {i j : ℕ} (hi : i < T.N) (hj : j < T.N)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormOn (T.rect i j) (partialDerivX (fun p ↦ v p - T.lagrangeInterp k v p)) ≤
      Real.sqrt (apelH1Const k) * ∑ r ∈ Finset.range (k + 1), (T.hx i) ^ (k - r) * (T.hy j) ^ r *
        l2NormOn (T.rect i j) (iteratedPartialDeriv (k - r + 1) r v) := by
  rw [l2NormOn_def, l2NormSqOn_dX_eq_of_eqOn_rect T i j
    (sub_lagrangeInterp_eqOn_rect hT hk hi hj v), ← l2NormOn_def, T.rect_eq_rectSet]
  simpa only [TensorMesh.hx_def, TensorMesh.hy_def] using
    l2NormOn_partialDerivX_sub_lagrangeInterp2D_le_sum hk (hT.x_lt_x (lt_add_one i) hi)
      (hT.y_lt_y (lt_add_one j) hj) hv
/-- Non-squared $H^1$-in-$y$ form of **Lemma 5** (`\label{eq:Interpolation-error}`). -/
theorem l2NormOn_partialDerivY_sub_lagrangeInterp_rect_le {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) {i j : ℕ} (hi : i < T.N) (hj : j < T.N)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormOn (T.rect i j) (partialDerivY (fun p ↦ v p - T.lagrangeInterp k v p)) ≤
      Real.sqrt (apelH1Const k) * ∑ r ∈ Finset.range (k + 1), (T.hx i) ^ (k - r) * (T.hy j) ^ r *
        l2NormOn (T.rect i j) (iteratedPartialDeriv (k - r) (r + 1) v) := by
  rw [l2NormOn_def, l2NormSqOn_dY_eq_of_eqOn_rect T i j
    (sub_lagrangeInterp_eqOn_rect hT hk hi hj v), ← l2NormOn_def, T.rect_eq_rectSet]
  simpa only [TensorMesh.hx_def, TensorMesh.hy_def] using
    l2NormOn_partialDerivY_sub_lagrangeInterp2D_le_sum hk (hT.x_lt_x (lt_add_one i) hi)
      (hT.y_lt_y (lt_add_one j) hj) hv

private lemma hat2D_cell_cases {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i s j t m n : ℕ} (hi : (i, s) ∈ nodeFinset T.N k ∨ (s = k ∧ i < T.N))
    (hj : (j, t) ∈ nodeFinset T.N k ∨ (t = k ∧ j < T.N)) (hm : m < T.N) (hn : n < T.N) :
    Set.EqOn (T.hat2D k i s j t) 0 (T.rect m n) ∨
      ∃ r₁ r₂ : Fin (k + 1), Set.EqOn (T.hat2D k i s j t)
        (fun p ↦ scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 *
          scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2) (T.rect m n) := by
  have norm1D : ∀ {a b : ℕ} {xs : ℕ → ℝ}, (a, b) ∈ nodeFinset T.N k ∨ (b = k ∧ a < T.N) →
      ∃ a' b', (a', b') ∈ nodeFinset T.N k ∧
        ∀ z, hat1D T.N k xs a b z = hat1D T.N k xs a' b' z := by
    rintro a b xs (h | ⟨rfl, hilt⟩)
    · exact ⟨a, b, h, fun _ ↦ rfl⟩
    · exact ⟨a + 1, 0, (eq_or_lt_of_le (Nat.succ_le_of_lt hilt)).elim
        (fun hEq ↦ mem_nodeFinset_iff.mpr (Or.inr ⟨hEq, rfl⟩))
        (fun hlt' ↦ mem_nodeFinset_iff.mpr (Or.inl ⟨hlt', hk⟩)),
        fun z ↦ hat1D_last_eq_succ_zero hk hilt xs z⟩
  obtain ⟨i', s', hix', hxEq⟩ := norm1D (xs := T.x) hi
  obtain ⟨j', t', hjy', hyEq⟩ := norm1D (xs := T.y) hj
  have h2d : ∀ p, T.hat2D k i s j t p = T.hat2D k i' s' j' t' p := fun p ↦ by
    simp only [TensorMesh.hat2D_def, TensorMesh.hatX_def, TensorMesh.hatY_def, hxEq, hyEq]
  by_cases hex : ∃ r₁ r₂ : Fin (k + 1), cellNode k m r₁ = (i', s') ∧ cellNode k n r₂ = (j', t')
  · obtain ⟨r₁, r₂, hr₁, hr₂⟩ := hex; refine Or.inr ⟨r₁, r₂, fun p hp ↦ ?_⟩
    rw [h2d p, hat2D_eq_sum_on_rect hT hk hix' hjy' hm hn hp,
      Finset.sum_eq_single r₁ (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right (fun h ↦ hu (cellNode_injective k m (h.1.trans hr₁.symm)))]; simp)
        (fun h ↦ absurd (Finset.mem_univ r₁) h),
      Finset.sum_eq_single r₂ (fun u _ hu ↦ by
        rw [ite_eq_right (fun h ↦ hu (cellNode_injective k n (h.2.trans hr₂.symm)))]; simp)
        (fun h ↦ absurd (Finset.mem_univ r₂) h), ite_eq_left ⟨hr₁, hr₂⟩, one_mul]
  · refine Or.inl fun p hp ↦ ?_
    rw [h2d p, hat2D_eq_sum_on_rect hT hk hix' hjy' hm hn hp]
    exact Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ by
      rw [ite_eq_right (fun h ↦ hex ⟨r₁, r₂, h⟩)]; simp

/-- Cellwise $L^2$ norm bound for a nodal basis function `T.hat2D k i s j t` on `T.rect m n`. -/
theorem l2NormSqOn_hat2D_rect_le {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i s j t m n : ℕ} (hi : (i, s) ∈ nodeFinset T.N k ∨ (s = k ∧ i < T.N))
    (hj : (j, t) ∈ nodeFinset T.N k ∨ (t = k ∧ j < T.N)) (hm : m < T.N) (hn : n < T.N) :
    l2NormSqOn (T.rect m n) (T.hat2D k i s j t) ≤ (refBasisLinfConst k) ^ 4 * T.hx m * T.hy n := by
  have hx_lt := hT.x_lt_x (lt_add_one m) hm; have hy_lt := hT.y_lt_y (lt_add_one n) hn
  rcases hat2D_cell_cases hT hk hi hj hm hn with h0 | ⟨r₁, r₂, heq⟩
  · rw [l2NormSqOn_congr (T.measurableSet_rect m n) h0, l2NormSqOn_zero]
    positivity [refBasisLinfConst_pos k, hT.hx_pos hm, hT.hy_pos hn]
  · have hpt : ∀ p ∈ rectSet (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1)),
        |T.hat2D k i s j t p| ≤ (refBasisLinfConst k) ^ 2 := fun p hp ↦ by
      rw [← T.rect_eq_rectSet] at hp; rw [heq hp, abs_mul, sq]
      rw [T.rect_eq_rectSet, mem_rectSet_iff] at hp
      exact mul_le_mul (abs_scaledBasis_le hx_lt r₁ ⟨hp.1, hp.2.1⟩)
        (abs_scaledBasis_le hy_lt r₂ ⟨hp.2.2.1, hp.2.2.2⟩)
        (abs_nonneg _) (refBasisLinfConst_pos k).le
    rw [T.rect_eq_rectSet]
    refine (l2NormSqOn_rectSet_le_of_forall_abs_le hx_lt.le hy_lt.le hpt).trans_eq ?_
    rw [TensorMesh.hx_def, TensorMesh.hy_def]; ring

/-- Cellwise squared `∂_x` norm bound for `T.hat2D k i s j t` on `T.rect m n`. -/
theorem l2NormSqOn_partialDerivX_hat2D_rect_le {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {i s j t m n : ℕ} (hi : (i, s) ∈ nodeFinset T.N k ∨ (s = k ∧ i < T.N))
    (hj : (j, t) ∈ nodeFinset T.N k ∨ (t = k ∧ j < T.N)) (hm : m < T.N) (hn : n < T.N) :
    l2NormSqOn (T.rect m n) (partialDerivX (T.hat2D k i s j t)) ≤
      (refBasisDerivLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 * (T.hx m)⁻¹ * T.hy n := by
  have hx_lt := hT.x_lt_x (lt_add_one m) hm; have hy_lt := hT.y_lt_y (lt_add_one n) hn
  rcases hat2D_cell_cases hT hk hi hj hm hn with h0 | ⟨r₁, r₂, heq⟩
  · rw [l2NormSqOn_dX_eq_of_eqOn_rect T m n h0, (funext partialDerivX_zero : partialDerivX 0 = 0),
      l2NormSqOn_zero]
    positivity [refBasisDerivLinfConst_pos k, refBasisLinfConst_pos k, hT.hx_pos hm, hT.hy_pos hn]
  · let g : ℝ × ℝ → ℝ := fun p ↦
      scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 * scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2
    have hdx_bound : ∀ p ∈ rectSet (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1)),
        |partialDerivX g p| ≤ refBasisDerivLinfConst k * (T.hx m)⁻¹ * refBasisLinfConst k := by
      intro p hp; rw [mem_rectSet_iff] at hp
      have hdg : partialDerivX g p = deriv (scaledBasis k (T.x m) (T.x (m + 1)) r₁) p.1 *
          scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 := by
        rw [partialDerivX_def]; dsimp only [g]; rw [deriv_mul_const_field]
      rw [hdg, abs_mul, TensorMesh.hx_def]
      exact mul_le_mul (abs_deriv_scaledBasis_le hx_lt r₁ ⟨hp.1, hp.2.1⟩)
        (abs_scaledBasis_le hy_lt r₂ ⟨hp.2.2.1, hp.2.2.2⟩) (abs_nonneg _)
        (mul_nonneg (refBasisDerivLinfConst_pos k).le (inv_nonneg.mpr (sub_pos.mpr hx_lt).le))
    rw [l2NormSqOn_dX_eq_of_eqOn_rect T m n heq, T.rect_eq_rectSet]
    refine (l2NormSqOn_rectSet_le_of_forall_abs_le hx_lt.le hy_lt.le hdx_bound).trans_eq ?_
    have hxp : T.hx m ≠ 0 := (hT.hx_pos hm).ne'
    rw [← TensorMesh.hx_def, ← TensorMesh.hy_def]; field_simp [hxp]

/-- Cellwise squared `∂_y` norm bound for `T.hat2D k i s j t` on `T.rect m n`. -/
theorem l2NormSqOn_partialDerivY_hat2D_rect_le {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {i s j t m n : ℕ} (hi : (i, s) ∈ nodeFinset T.N k ∨ (s = k ∧ i < T.N))
    (hj : (j, t) ∈ nodeFinset T.N k ∨ (t = k ∧ j < T.N)) (hm : m < T.N) (hn : n < T.N) :
    l2NormSqOn (T.rect m n) (partialDerivY (T.hat2D k i s j t)) ≤
      (refBasisLinfConst k) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * T.hx m * (T.hy n)⁻¹ := by
  have hswap := l2NormSqOn_partialDerivX_hat2D_rect_le (T := T.swap) (T.isRegular_swap_iff.mpr hT)
    hk hj hi hn hm
  have hcell : Prod.swap ⁻¹' T.rect m n = T.swap.rect n m := by
    rw [T.rect_eq_rectSet, T.swap.rect_eq_rectSet, T.swap_x, T.swap_y, preimage_swap_rectSet]
  have hfn : partialDerivX (T.swap.hat2D k j t i s) =
      partialDerivY (T.hat2D k i s j t) ∘ Prod.swap := by
    ext p; rw [Function.comp_apply, ← partialDerivX_comp_swap]
    congr 1; ext q; simp [TensorMesh.hat2D_def, TensorMesh.hatX_def, TensorMesh.hatY_def, mul_comm]
  rw [← l2NormSqOn_comp_swap (T.rect m n) (partialDerivY (T.hat2D k i s j t)), hcell, ← hfn]
  simpa [TensorMesh.hx_def, TensorMesh.hy_def, mul_comm, mul_left_comm, mul_assoc] using hswap

/-- Cellwise squared energy-norm bound for `T.hat2D k i s j t` on `T.rect m n` (`0 ≤ ε₁`). -/
theorem energyNormSqOn_hat2D_rect_le {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) {i s j t m n : ℕ}
    (hi : (i, s) ∈ nodeFinset T.N k ∨ (s = k ∧ i < T.N))
    (hj : (j, t) ∈ nodeFinset T.N k ∨ (t = k ∧ j < T.N)) (hm : m < T.N) (hn : n < T.N) :
    energyNormSqOn ε₁ (T.rect m n) (T.hat2D k i s j t) ≤
      ε₁ * ((refBasisDerivLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 *
          ((T.hx m)⁻¹ * T.hy n + T.hx m * (T.hy n)⁻¹)) +
        (refBasisLinfConst k) ^ 4 * T.hx m * T.hy n := by
  have hl2 := l2NormSqOn_hat2D_rect_le hT hk hi hj hm hn
  have hdx := l2NormSqOn_partialDerivX_hat2D_rect_le hT hk hi hj hm hn
  have hdy := l2NormSqOn_partialDerivY_hat2D_rect_le hT hk hi hj hm hn
  rw [energyNormSqOn_def, h1SeminormSqOn_def]
  have hh1 : l2NormSqOn (T.rect m n) (partialDerivX (T.hat2D k i s j t)) +
      l2NormSqOn (T.rect m n) (partialDerivY (T.hat2D k i s j t)) ≤
      (refBasisDerivLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 *
        ((T.hx m)⁻¹ * T.hy n + T.hx m * (T.hy n)⁻¹) := by linarith
  nlinarith

end Lemma5AndBasisBounds
end Papers.arxiv_2011_12718
end
