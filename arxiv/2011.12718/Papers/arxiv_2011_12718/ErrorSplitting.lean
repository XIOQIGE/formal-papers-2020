module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.DirectionalError
public import Papers.arxiv_2011_12718.Theorem1

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5 Error Splitting and Estimates for $I$–$III$, $VI$, $VII$ (`arXiv:2011.12718v1`, §5)

Formalizes the bilinear error decomposition and the primary error bounds of Section 5:
- `bilinearForm_zhangLvInterp_sub_eq_seven_terms` (`\label{eq:uniform convergence-chi}`):
  splits `a(Π u - u, χ)` into `I + II + III + IV + V + VI + VII` via the nine-term layer
  decomposition and piecewise integration by parts on `π₁₁ E₁₁`, `π₃₂ E₃₂`, and `π₃₃ E₃₃`.
- `bound_I_VI_VII` (`\eqref{eq:I-VI-VII}`): bounds `|(I + VII) + VI|` using Theorem 1.
- `bound_II_III` (`\eqref{eq:III}`): bounds `|II + III|` using the smooth directional error,
  repaired Lemma 9 (`lemma9_directional_dx_bounds`), and `ε₂ μ₀ ≤ λ⁻¹ ‖c‖_∞`.

## Main declarations
- `Papers.«arxiv-2011.12718».bilinearForm_zhangLvInterp_sub_eq_seven_terms`
- `Papers.«arxiv-2011.12718».bound_I_VI_VII`
- `Papers.«arxiv-2011.12718».bound_II_III`

## Source correspondence
- `V6-11-20.tex`: §5 (`\label{eq:uniform convergence-chi}`,
  `\eqref{eq:I-VI-VII}`, `\eqref{eq:III}`, lines 1759–1804).

## Formalization notes
- Downstream of **Erratum 2** (`DirectionalError.lean`, Lemma 9), the `E₁₀` fine-layer bound
  `‖(E₁₀ - E₁₀^I)_x‖ ≤ C (μ₀^{1/2} N^{-k} + μ₀ N^{-(k+1)})` yields
  `ε₂ μ₀^{1/2} N^{-k} = ε₂^{1/2} (ε₂ μ₀)^{1/2} N^{-k} ≤ C ε₂^{1/2} N^{-k}` in `\eqref{eq:III}`
  rather than `C ε₂ N^{-k}`. Since `ε₂^{1/2} ≤ (ε₁^{1/2} + ε₂)^{1/2}`, the overall convergence
  bound `(ε₁^{1/2} + ε₂)^{1/2} N^{-k} + N^{-(k+1)}` holds unchanged.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Piecewise-`C^1` Integrability, IBP, Cauchy–Schwarz, and Scaling Helpers -/

section Helpers

private lemma integrableOn_cont_mul_dx_open {T : TensorMesh} (hT : T.IsRegular)
    {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w unitSquareClosed)
    {e : ℝ × ℝ → ℝ} (he : T.IsPiecewiseC1 e) :
    IntegrableOn (fun p ↦ w p * partialDerivX e p) unitSquareOpen := by
  have hunion : IntegrableOn (fun p ↦ w p * partialDerivX e p)
      (⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.rect q.1 q.2) :=
    integrableOn_finset_iUnion.mpr fun q hq ↦ by
      have hm := Finset.mem_range.mp (Finset.mem_product.mp hq).1
      have hn := Finset.mem_range.mp (Finset.mem_product.mp hq).2
      rcases he.2 q.1 hm q.2 hn with ⟨g, hg, hEq⟩
      have hsub : T.rect q.1 q.2 ⊆ unitSquareClosed := hT.rect_subset_unitSquareClosed hm hn
      have hcont : ContinuousOn (fun p ↦ w p * partialDerivX g p) (T.rect q.1 q.2) :=
        (hw.mono hsub).mul (contDiff_partialDerivX (m := 0) hg).continuous.continuousOn
      have hopen : T.openRect q.1 q.2 ⊆ T.rect q.1 q.2 := by
        rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
        exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      have heq_open : Set.EqOn (fun p ↦ w p * partialDerivX g p)
          (fun p ↦ w p * partialDerivX e p) (T.openRect q.1 q.2) := fun p hp ↦ by
        dsimp only; rw [T.openRect_eq_openRectSet] at hp; rw [T.rect_eq_rectSet] at hEq
        rw [partialDerivX_eq_of_hasC1ExtensionOn hEq hp]
      have hm_open : MeasurableSet (T.openRect q.1 q.2) := by
        rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
      exact (((hcont.integrableOn_compact (T.isCompact_rect q.1 q.2)).mono_set hopen).congr_fun
        heq_open hm_open).mono_set_ae (T.rect_ae_eq_openRect q.1 q.2).subset
  rw [← hT.unitSquareClosed_eq_biUnion_rect] at hunion
  exact hunion.mono_set unitSquareOpen_subset_unitSquareClosed

private lemma integrableOn_dx_mul_sq_open {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1))
    {e : ℝ × ℝ → ℝ} (he : T.IsPiecewiseC1 e) :
    IntegrableOn (fun p ↦ (b p.1 * partialDerivX e p) ^ 2) unitSquareOpen := by
  have hunion : IntegrableOn (fun p ↦ (b p.1 * partialDerivX e p) ^ 2)
      (⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.rect q.1 q.2) :=
    integrableOn_finset_iUnion.mpr fun q hq ↦ by
      have hm := Finset.mem_range.mp (Finset.mem_product.mp hq).1
      have hn := Finset.mem_range.mp (Finset.mem_product.mp hq).2
      rcases he.2 q.1 hm q.2 hn with ⟨g, hg, hEq⟩
      have hsub : T.rect q.1 q.2 ⊆ unitSquareClosed := hT.rect_subset_unitSquareClosed hm hn
      have hcont : ContinuousOn (fun p ↦ (b p.1 * partialDerivX g p) ^ 2) (T.rect q.1 q.2) :=
        (((continuousOn_fst_unitSquareClosed hb).mono hsub).mul
          (contDiff_partialDerivX (m := 0) hg).continuous.continuousOn).pow 2
      have hopen : T.openRect q.1 q.2 ⊆ T.rect q.1 q.2 := by
        rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
        exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      have heq_open : Set.EqOn (fun p ↦ (b p.1 * partialDerivX g p) ^ 2)
          (fun p ↦ (b p.1 * partialDerivX e p) ^ 2) (T.openRect q.1 q.2) := fun p hp ↦ by
        dsimp only; rw [T.openRect_eq_openRectSet] at hp; rw [T.rect_eq_rectSet] at hEq
        rw [partialDerivX_eq_of_hasC1ExtensionOn hEq hp]
      have hm_open : MeasurableSet (T.openRect q.1 q.2) := by
        rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
      exact (((hcont.integrableOn_compact (T.isCompact_rect q.1 q.2)).mono_set hopen).congr_fun
        heq_open hm_open).mono_set_ae (T.rect_ae_eq_openRect q.1 q.2).subset
  rw [← hT.unitSquareClosed_eq_biUnion_rect] at hunion
  exact hunion.mono_set unitSquareOpen_subset_unitSquareClosed

private lemma partialDerivX_add_ae {T : TensorMesh} (hT : T.IsRegular)
    {u₁ u₂ : ℝ × ℝ → ℝ} (hu₁ : T.IsPiecewiseC1 u₁) (hu₂ : T.IsPiecewiseC1 u₂) :
    ∀ᵐ p ∂volume.restrict unitSquareOpen,
      partialDerivX (u₁ + u₂) p = partialDerivX u₁ p + partialDerivX u₂ p := by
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
  have h12 : Set.EqOn (u₁ + u₂) (g₁ + g₂)
      (rectSet (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1))) :=
    fun _ hq ↦ congrArg₂ (· + ·) (hEq₁ hq) (hEq₂ hq)
  rw [partialDerivX_eq_of_hasC1ExtensionOn h12 hpmn,
    partialDerivX_eq_of_hasC1ExtensionOn hEq₁ hpmn,
    partialDerivX_eq_of_hasC1ExtensionOn hEq₂ hpmn]
  exact partialDerivX_add
    ((hg₁.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1)
    ((hg₂.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1)

private lemma setIntegral_mul_dx_add_left {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1))
    {u₁ u₂ χ : ℝ × ℝ → ℝ} (hu₁ : T.IsPiecewiseC1 u₁) (hu₂ : T.IsPiecewiseC1 u₂)
    (hχ : T.IsPiecewiseC1 χ) :
    (∫ p in unitSquareOpen, b p.1 * partialDerivX (u₁ + u₂) p * χ p) =
      (∫ p in unitSquareOpen, b p.1 * partialDerivX u₁ p * χ p) +
        ∫ p in unitSquareOpen, b p.1 * partialDerivX u₂ p * χ p := by
  have hbχ : ContinuousOn (fun p ↦ b p.1 * χ p) unitSquareClosed :=
    (continuousOn_fst_unitSquareClosed hb).mul hχ.1
  have h1 : IntegrableOn (fun p ↦ b p.1 * partialDerivX u₁ p * χ p) unitSquareOpen :=
    (integrableOn_cont_mul_dx_open hT hbχ hu₁).congr_fun (fun _ _ ↦ by ring)
      measurableSet_unitSquareOpen
  have h2 : IntegrableOn (fun p ↦ b p.1 * partialDerivX u₂ p * χ p) unitSquareOpen :=
    (integrableOn_cont_mul_dx_open hT hbχ hu₂).congr_fun (fun _ _ ↦ by ring)
      measurableSet_unitSquareOpen
  have hae : (fun p ↦ b p.1 * partialDerivX (u₁ + u₂) p * χ p) =ᵐ[volume.restrict unitSquareOpen]
      fun p ↦ b p.1 * partialDerivX u₁ p * χ p + b p.1 * partialDerivX u₂ p * χ p :=
    (partialDerivX_add_ae hT hu₁ hu₂).mono fun _ hp ↦ by dsimp only; rw [hp]; ring
  exact (integral_congr_ae hae).trans (integral_add h1 h2)

private lemma ibp_convection_error {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) {e χ : ℝ × ℝ → ℝ}
    (he : T.IsPiecewiseC1 e) (hχ : T.IsPiecewiseC1 χ) (hχ_bc : VanishesOnBoundary χ) :
    (∫ p in unitSquareOpen, b p.1 * partialDerivX e p * χ p) =
      -(∫ p in unitSquareOpen, e p * b p.1 * partialDerivX χ p) -
        ∫ p in unitSquareOpen, e p * deriv b p.1 * χ p := by
  rw [setIntegral_unitSquareOpen_mul_partialDerivX_eq_neg hT hb he hχ (Or.inr hχ_bc)]
  have hdb : ContinuousOn (fun p : ℝ × ℝ ↦ e p * deriv b p.1 * χ p) unitSquareClosed :=
    (he.1.mul ((hb.continuous_deriv le_rfl).comp continuous_fst).continuousOn).mul hχ.1
  have h1 : IntegrableOn (fun p ↦ e p * deriv b p.1 * χ p) unitSquareOpen :=
    integrableOn_open_of_continuousOn hdb
  have h2 : IntegrableOn (fun p ↦ e p * b p.1 * partialDerivX χ p) unitSquareOpen :=
    integrableOn_cont_mul_dx_open hT
      (he.1.mul (hb.continuous.comp continuous_fst).continuousOn) hχ
  have hsum : (∫ p in unitSquareOpen, e p * (deriv b p.1 * χ p + b p.1 * partialDerivX χ p)) =
      (∫ p in unitSquareOpen, e p * deriv b p.1 * χ p) +
        ∫ p in unitSquareOpen, e p * b p.1 * partialDerivX χ p := by
    rw [← integral_add h1 h2]
    exact setIntegral_congr_fun measurableSet_unitSquareOpen fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma abs_setIntegral_mul_dx_le {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1))
    {e χ : ℝ × ℝ → ℝ} (he : T.IsPiecewiseC1 e) (hχ : T.IsPiecewiseC1 χ) :
    |∫ p in unitSquareOpen, b p.1 * partialDerivX e p * χ p| ≤
      supNormUnit1D b * l2Norm (partialDerivX e) * l2Norm χ := by
  have hB0 : 0 ≤ supNormUnit1D b := (abs_nonneg (b 0)).trans
    (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
  have hcs := abs_l2InnerOn_le (integrableOn_dx_mul_sq_open hT hb he)
    hχ.integrableOn_sq_unitSquareOpen
  have he_sq := he.integrableOn_partialDerivX_sq_unitSquareOpen hT
  have hle_sq : l2NormSqOn unitSquareOpen (fun p ↦ b p.1 * partialDerivX e p) ≤
      (supNormUnit1D b) ^ 2 * l2NormSqOn unitSquareOpen (partialDerivX e) := by
    rw [l2NormSqOn_def, l2NormSqOn_def, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_dx_mul_sq_open hT hb he) (he_sq.const_mul _)
      measurableSet_unitSquareOpen fun p hp ↦ ?_
    have hp' := mem_unitSquareClosed_iff.mp (unitSquareOpen_subset_unitSquareClosed hp)
    have hbp : |b p.1| ≤ supNormUnit1D b := abs_le_supNormUnit1D hb ⟨hp'.1, hp'.2.1⟩
    rw [mul_pow, ← sq_abs (b p.1)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg (b p.1)]) hbp)
      (sq_nonneg _)
  have hle_norm : l2NormOn unitSquareOpen (fun p ↦ b p.1 * partialDerivX e p) ≤
      supNormUnit1D b * l2Norm (partialDerivX e) := by
    rw [l2NormOn_def, l2Norm_def, l2NormOn_def, ← Real.sqrt_sq hB0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hle_sq
  rw [l2InnerOn_def] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hle_norm (l2NormOn_nonneg _ _))

private lemma abs_setIntegral_mul_left_le {T : TensorMesh} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {e χ : ℝ × ℝ → ℝ} (he : T.IsPiecewiseC1 e) (hχ : T.IsPiecewiseC1 χ) :
    |∫ p in unitSquareOpen, e p * g p.1 * χ p| ≤ supNormUnit1D g * l2Norm e * l2Norm χ := by
  have hG0 : 0 ≤ supNormUnit1D g := (abs_nonneg (g 0)).trans
    (abs_le_supNormUnit1D hg ⟨le_rfl, zero_le_one⟩)
  have heg_sq : IntegrableOn (fun p ↦ (e p * g p.1) ^ 2) unitSquareOpen :=
    integrableOn_open_of_continuousOn ((he.1.mul (continuousOn_fst_unitSquareClosed hg)).pow 2)
  have hcs := abs_l2InnerOn_le heg_sq hχ.integrableOn_sq_unitSquareOpen
  have he_sq := he.integrableOn_sq_unitSquareOpen
  have hle_sq : l2NormSqOn unitSquareOpen (fun p ↦ e p * g p.1) ≤
      (supNormUnit1D g) ^ 2 * l2NormSqOn unitSquareOpen e := by
    rw [l2NormSqOn_def, l2NormSqOn_def, ← integral_const_mul]
    refine setIntegral_mono_on heg_sq (he_sq.const_mul _) measurableSet_unitSquareOpen fun p hp ↦ ?_
    have hp' := mem_unitSquareClosed_iff.mp (unitSquareOpen_subset_unitSquareClosed hp)
    have hgp : |g p.1| ≤ supNormUnit1D g := abs_le_supNormUnit1D hg ⟨hp'.1, hp'.2.1⟩
    rw [mul_pow, ← sq_abs (g p.1), mul_comm (e p ^ 2)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg (g p.1)]) hgp)
      (sq_nonneg _)
  have hle_norm : l2NormOn unitSquareOpen (fun p ↦ e p * g p.1) ≤ supNormUnit1D g * l2Norm e := by
    rw [l2NormOn_def, l2Norm_def, l2NormOn_def, ← Real.sqrt_sq hG0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hle_sq
  rw [l2InnerOn_def] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hle_norm (l2NormOn_nonneg _ _))

private lemma abs_eps_gradInner_le {T : TensorMesh} (hT : T.IsRegular) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v) :
    |ε₁ * gradInner u v| ≤ energyNorm ε₁ u * energyNorm ε₁ v := by
  have hcs := abs_gradInnerOn_le (hu.integrableOn_partialDerivX_sq_unitSquareOpen hT)
    (hu.integrableOn_partialDerivY_sq_unitSquareOpen hT)
    (hv.integrableOn_partialDerivX_sq_unitSquareOpen hT)
    (hv.integrableOn_partialDerivY_sq_unitSquareOpen hT)
  have hs := Real.sqrt_nonneg ε₁
  have h1 := sqrt_eps_mul_h1SeminormOn_le_energyNormOn hε₁ unitSquareOpen u
  have h2 := sqrt_eps_mul_h1SeminormOn_le_energyNormOn hε₁ unitSquareOpen v
  calc |ε₁ * gradInner u v|
      = Real.sqrt ε₁ * (Real.sqrt ε₁ * |gradInnerOn unitSquareOpen u v|) := by
        rw [abs_mul, abs_of_nonneg hε₁, ← mul_assoc, Real.mul_self_sqrt hε₁]; rfl
    _ ≤ Real.sqrt ε₁ * (Real.sqrt ε₁ * (h1SeminormOn unitSquareOpen u *
          h1SeminormOn unitSquareOpen v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hs) hs
    _ = (Real.sqrt ε₁ * h1SeminormOn unitSquareOpen u) *
          (Real.sqrt ε₁ * h1SeminormOn unitSquareOpen v) := by ring
    _ ≤ energyNorm ε₁ u * energyNorm ε₁ v :=
        mul_le_mul h1 h2 (mul_nonneg hs (h1SeminormOn_nonneg _ _)) (energyNormOn_nonneg _ _ _)

private lemma eps2_mul_sqrt_mu0_le {M : TwoParamCoeffs} {lam beta gamma ε₁ ε₂ K : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hmu0 : 0 < mu0 M.maxB beta ε₁ ε₂)
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) (hK : lam⁻¹ * supNormUnit1D M.c ≤ K) :
    ε₂ * (mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ) ≤
      Real.sqrt K * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) := by
  have hm := (eps2_mul_mu0_le hco hb hc hε₁ hε₂).trans hK
  have h1 : (ε₂ * mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ) ≤ Real.sqrt K := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hm
  have h2 := rpow_half_le_sum_rpow_half hε₁.le hε₂.le
  have h12 : ε₂ * (mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ) =
      (ε₂ * mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ) * ε₂ ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hε₂.le hmu0.le]
    have hs : ε₂ ^ (1 / 2 : ℝ) * ε₂ ^ (1 / 2 : ℝ) = ε₂ := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hε₂.le]
    calc ε₂ * (mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ)
        = (ε₂ ^ (1 / 2 : ℝ) * ε₂ ^ (1 / 2 : ℝ)) *
            (mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ) := by rw [hs]
      _ = _ := by ring
  rw [h12]
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hε₂.le _) (Real.sqrt_nonneg _)

private lemma l2Norm_dx_sub_comm (u v : ℝ × ℝ → ℝ) :
    l2Norm (partialDerivX (u - v)) = l2Norm (partialDerivX (fun q ↦ v q - u q)) := by
  have hx : partialDerivX (u - v) = -partialDerivX (fun q ↦ v q - u q) := by
    ext p; rw [Pi.neg_apply, ← partialDerivX_neg]; congr 1; ext q; simp
  rw [hx, l2Norm_def, l2NormOn_neg, ← l2Norm_def]

end Helpers

/-! ### 2. Section 5 Error Splitting and Bounds on $I$–$III$, $VI$, $VII$ -/

section SplittingAndBounds

/-- **Section 5 Error Splitting** (`\label{eq:uniform convergence-chi}`, lines 1774–1780):
decomposes `a(Π u - u, χ)` into `I + II + III + IV + V + VI + VII` via the nine-term layer
decomposition and piecewise integration by parts on `π₁₁ E₁₁`, `π₃₂ E₃₂`, and `π₃₃ E₃₃`. -/
theorem bilinearForm_zhangLvInterp_sub_eq_seven_terms (M : TwoParamCoeffs) {T : TensorMesh}
    (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k) (ε₁ ε₂ : ℝ)
    (hb : ContDiff ℝ 1 M.b) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    {d : NineTermDecomp} {u χ : ℝ × ℝ → ℝ}
    (hd : d.DecomposesOnClosed u) (hsm : d.SmoothComponents k)
    (hχ : T.IsPiecewiseC1 χ) (hχ_bc : VanishesOnBoundary χ) :
    let w := zhangLvInterp T k d - u
    let termI := ε₁ * gradInner w χ
    let termII := ε₂ * ∫ p in unitSquareOpen,
      M.b p.1 * partialDerivX (T.lagrangeInterp k d.S - d.S) p * χ p
    let termIII := ε₂ * (
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX (T.lagrangeInterp k d.E10 - d.E10) p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX (T.lagrangeInterp k d.E20 - d.E20) p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX (T.lagrangeInterp k d.E21 - d.E21) p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX (T.lagrangeInterp k d.E31 - d.E31) p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX (T.lagrangeInterp k d.E34 - d.E34) p * χ p))
    let termIV := -(ε₂ * ∫ p in unitSquareOpen,
      (piMod T k d.E11 p - d.E11 p) * M.b p.1 * partialDerivX χ p)
    let termV := -(ε₂ * (∫ p in unitSquareOpen,
      (piMod T k d.E32 p - d.E32 p) * M.b p.1 * partialDerivX χ p) +
      ε₂ * (∫ p in unitSquareOpen,
      (piMod T k d.E33 p - d.E33 p) * M.b p.1 * partialDerivX χ p))
    let termVI := -ε₂ * (
      (∫ p in unitSquareOpen, (piMod T k d.E11 p - d.E11 p) * deriv M.b p.1 * χ p) +
      (∫ p in unitSquareOpen, (piMod T k d.E32 p - d.E32 p) * deriv M.b p.1 * χ p) +
      (∫ p in unitSquareOpen, (piMod T k d.E33 p - d.E33 p) * deriv M.b p.1 * χ p))
    let termVII := l2Inner (fun p ↦ M.c p.1 * w p) χ
    M.bilinearForm ε₁ ε₂ w χ =
      termI + termII + termIII + termIV + termV + termVI + termVII := by
  rcases hsm with ⟨hsS, hs10, hs11, hs20, hs21, hs31, hs32, hs33, hs34⟩
  have hlag_c1 : ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v →
      T.IsPiecewiseC1 (T.lagrangeInterp k v - v) := fun hv ↦
    (hT.lagrangeInterp_isPiecewiseQk hk _).isPiecewiseC1.sub
      (.of_contDiff (contDiff_one_of_succ hk hv))
  have hmod_c1 : ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v →
      T.IsPiecewiseC1 (piMod T k v - v) := fun hv ↦
    (piMod_isPiecewiseC1 hT hk _).sub (.of_contDiff (contDiff_one_of_succ hk hv))
  have hS := hlag_c1 hsS; have h10 := hlag_c1 hs10; have h11 := hmod_c1 hs11
  have h20 := hlag_c1 hs20; have h21 := hlag_c1 hs21; have h31 := hlag_c1 hs31
  have h32 := hmod_c1 hs32; have h33 := hmod_c1 hs33; have h34 := hlag_c1 hs34
  let w := zhangLvInterp T k d - u
  let eS := T.lagrangeInterp k d.S - d.S
  let e10 := T.lagrangeInterp k d.E10 - d.E10
  let e11 := piMod T k d.E11 - d.E11
  let e20 := T.lagrangeInterp k d.E20 - d.E20
  let e21 := T.lagrangeInterp k d.E21 - d.E21
  let e31 := T.lagrangeInterp k d.E31 - d.E31
  let e32 := piMod T k d.E32 - d.E32
  let e33 := piMod T k d.E33 - d.E33
  let e34 := T.lagrangeInterp k d.E34 - d.E34
  let wTot := eS + e10 + e11 + e20 + e21 + e31 + e32 + e33 + e34
  have hwTot_c1 : T.IsPiecewiseC1 wTot :=
    ((((((((hS.add h10).add h11).add h20).add h21).add h31).add h32).add h33).add h34)
  have hEq : Set.EqOn w wTot unitSquareClosed := zhangLvInterp_sub_eqOn_closed hT k hd
  have hb_cont : ContinuousOn M.b (Set.Icc (0 : ℝ) 1) := hb.continuous.continuousOn
  have hI1 : IntegrableOn (fun p ↦ ε₂ * M.b p.1 * partialDerivX wTot p * χ p) unitSquareOpen :=
    (integrableOn_cont_mul_dx_open hT
      (((continuousOn_fst_unitSquareClosed hb_cont).const_mul ε₂).mul hχ.1)
      hwTot_c1).congr_fun
      (fun _ _ ↦ by dsimp only; simp only [Pi.mul_apply]; ring) measurableSet_unitSquareOpen
  have hI2 : IntegrableOn (fun p ↦ M.c p.1 * wTot p * χ p) unitSquareOpen :=
    integrableOn_open_of_continuousOn
      (((continuousOn_fst_unitSquareClosed hc).mul hwTot_c1.1).mul hχ.1)
  have hbil : M.bilinearForm ε₁ ε₂ w χ =
      ε₁ * gradInner w χ +
        ε₂ * (∫ p in unitSquareOpen, M.b p.1 * partialDerivX wTot p * χ p) +
        l2Inner (fun p ↦ M.c p.1 * w p) χ := by
    rw [M.bilinearForm_congr_unitSquareClosed ε₁ ε₂ hEq (Set.eqOn_refl χ unitSquareClosed),
      TwoParamCoeffs.bilinearForm_def, l2Inner_def, l2InnerOn_def]
    have hsplit_add : (∫ p in unitSquareOpen,
          (ε₂ * M.b p.1 * partialDerivX wTot p + M.c p.1 * wTot p) * χ p) =
        (∫ p in unitSquareOpen, ε₂ * M.b p.1 * partialDerivX wTot p * χ p) +
          ∫ p in unitSquareOpen, M.c p.1 * wTot p * χ p := by
      rw [← integral_add hI1 hI2]
      exact setIntegral_congr_fun measurableSet_unitSquareOpen fun _ _ ↦ by ring
    have hconst : (∫ p in unitSquareOpen, ε₂ * M.b p.1 * partialDerivX wTot p * χ p) =
        ε₂ * ∫ p in unitSquareOpen, M.b p.1 * partialDerivX wTot p * χ p := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_unitSquareOpen fun _ _ ↦ by ring
    have hgrad_eq : gradInner wTot χ = gradInner w χ := by
      rw [gradInner_def, gradInnerOn_def,
        l2InnerOn_congr measurableSet_unitSquareOpen
          (partialDerivX_eqOn_open_of_closed hEq.symm) (Set.eqOn_refl _ _),
        l2InnerOn_congr measurableSet_unitSquareOpen
          (partialDerivY_eqOn_open_of_closed hEq.symm) (Set.eqOn_refl _ _),
        ← gradInnerOn_def, ← gradInner_def]
    have hreac_eq : (∫ p in unitSquareOpen, M.c p.1 * wTot p * χ p) =
        l2Inner (fun p ↦ M.c p.1 * w p) χ := by
      rw [l2Inner_def, l2InnerOn_def]
      exact setIntegral_congr_fun measurableSet_unitSquareOpen fun p hp ↦ by
        rw [hEq (unitSquareOpen_subset_unitSquareClosed hp)]
    rw [hsplit_add, hconst, hgrad_eq, hreac_eq]; ring
  have hsum_dx : (∫ p in unitSquareOpen, M.b p.1 * partialDerivX wTot p * χ p) =
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX eS p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX e10 p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX e11 p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX e20 p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX e21 p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX e31 p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX e32 p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX e33 p * χ p) +
      (∫ p in unitSquareOpen, M.b p.1 * partialDerivX e34 p * χ p) := by
    rw [show wTot = ((((((((eS + e10) + e11) + e20) + e21) + e31) + e32) + e33) + e34) from rfl,
      setIntegral_mul_dx_add_left hT hb_cont (((((((hS.add h10).add h11).add h20).add h21).add
        h31).add h32).add h33) h34 hχ,
      setIntegral_mul_dx_add_left hT hb_cont ((((((hS.add h10).add h11).add h20).add h21).add
        h31).add h32) h33 hχ,
      setIntegral_mul_dx_add_left hT hb_cont (((((hS.add h10).add h11).add h20).add h21).add
        h31) h32 hχ,
      setIntegral_mul_dx_add_left hT hb_cont ((((hS.add h10).add h11).add h20).add h21) h31 hχ,
      setIntegral_mul_dx_add_left hT hb_cont (((hS.add h10).add h11).add h20) h21 hχ,
      setIntegral_mul_dx_add_left hT hb_cont ((hS.add h10).add h11) h20 hχ,
      setIntegral_mul_dx_add_left hT hb_cont (hS.add h10) h11 hχ,
      setIntegral_mul_dx_add_left hT hb_cont hS h10 hχ]
  have hibp11 := ibp_convection_error hT hb h11 hχ hχ_bc
  have hibp32 := ibp_convection_error hT hb h32 hχ hχ_bc
  have hibp33 := ibp_convection_error hT hb h33 hχ hχ_bc
  simp only [Pi.sub_apply] at hibp11 hibp32 hibp33
  dsimp only
  rw [hbil, hsum_dx, hibp11, hibp32, hibp33]
  dsimp only [eS, e10, e20, e21, e31, e34, w]
  ring

/-- **Section 5 Bound `\eqref{eq:I-VI-VII}`** (lines 1785–1791):
`|(I + VII) + VI| ≤ C ((ε₁^{1/2} + ε₂)^{1/2} N^{-k} + N^{-(k+1)}) ‖χ‖_E`. -/
theorem bound_I_VI_VII (M : TwoParamCoeffs) (k : ℕ) (tau p delta lam beta C_u : ℝ)
    (hb : ContDiff ℝ 1 M.b) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hp1 : p < 1)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {d : NineTermDecomp} {u χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.DecomposesOnClosed u →
      d.SmoothComponents k →
      d.HasComponentBounds k p (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.IsPiecewiseC1 χ →
      let w := zhangLvInterp T k d - u
      let termI := ε₁ * gradInner w χ
      let termVII := l2Inner (fun p ↦ M.c p.1 * w p) χ
      let termVI := -ε₂ * (
        (∫ p in unitSquareOpen, (piMod T k d.E11 p - d.E11 p) * deriv M.b p.1 * χ p) +
        (∫ p in unitSquareOpen, (piMod T k d.E32 p - d.E32 p) * deriv M.b p.1 * χ p) +
        (∫ p in unitSquareOpen, (piMod T k d.E33 p - d.E33 p) * deriv M.b p.1 * χ p))
      |(termI + termVII) + termVI| ≤
        C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) * energyNorm ε₁ χ := by
  obtain ⟨C1, hC1, hT1⟩ := theorem1_interp_error k tau p delta M.maxB lam beta C_u hk htau hp0 hp1
    hdelta hlam hlb hbeta hCu
  have hMmax : 0 < M.maxB := hlam.trans_le hlb
  let B_c : ℝ := supNormUnit1D M.c
  let B_db : ℝ := supNormUnit1D (deriv M.b)
  have hBc : 0 ≤ B_c := (abs_nonneg (M.c 0)).trans (abs_le_supNormUnit1D hc ⟨le_rfl, zero_le_one⟩)
  have hdb_cont : ContinuousOn (deriv M.b) (Set.Icc (0 : ℝ) 1) :=
    (hb.continuous_deriv le_rfl).continuousOn
  have hBdb : 0 ≤ B_db := (abs_nonneg (deriv M.b 0)).trans
    (abs_le_supNormUnit1D hdb_cont ⟨le_rfl, zero_le_one⟩)
  let K_eps2 : ℝ := beta / (8 * M.maxB)
  let C_tot : ℝ := (1 + B_c + K_eps2 * B_db) * C1 + 1
  refine ⟨C_tot, by positivity, fun {N ε₁ ε₂ d u χ} hε₂ hmesh hd hsm hbd hχ ↦ ?_⟩
  let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
  have hT_eq : T = bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def M N tau p delta lam beta ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hmesh
  have hε₁ := hmesh.eps1_pos
  have hu_c1 : T.IsPiecewiseC1 u := isPiecewiseC1_of_eqOn_closed hT hd
    (.of_contDiff ((contDiff_total_of_smoothComponents hk hsm).of_le (by norm_num)))
  have hw_c1 : T.IsPiecewiseC1 (zhangLvInterp T k d - u) :=
    (zhangLvInterp_isPiecewiseC1 hT hk d).sub hu_c1
  have h1 := hT1 hε₂ hmesh hd hsm hbd
  rw [← hT_eq] at h1
  let W : ℝ := (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
    (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hR_le : (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ W := le_add_of_nonneg_left (by positivity)
  have hw_en : energyNorm ε₁ (zhangLvInterp T k d - u) ≤ C1 * W := by
    have hcomm : energyNorm ε₁ (zhangLvInterp T k d - u) =
        energyNorm ε₁ (u - zhangLvInterp T k d) := by
      rw [energyNorm_def, energyNormOn_sub_comm, ← energyNorm_def]
    have hnn := energyNormOn_nonneg ε₁ unitSquareOpen (u - T.lagrangeInterp k u)
    rw [← energyNorm_def] at hnn
    rw [hcomm]; exact le_trans (le_add_of_nonneg_left hnn) h1.2
  have hw_l2 : l2Norm (zhangLvInterp T k d - u) ≤ energyNorm ε₁ (zhangLvInterp T k d - u) :=
    l2NormOn_le_energyNormOn hε₁.le unitSquareOpen _
  have hχ_l2 : l2Norm χ ≤ energyNorm ε₁ χ := l2NormOn_le_energyNormOn hε₁.le unitSquareOpen _
  have hEχ : 0 ≤ energyNorm ε₁ χ := energyNormOn_nonneg _ _ _
  have hI : |ε₁ * gradInner (zhangLvInterp T k d - u) χ| ≤ C1 * W * energyNorm ε₁ χ :=
    (abs_eps_gradInner_le hT hε₁.le hw_c1 hχ).trans
      (mul_le_mul_of_nonneg_right hw_en hEχ)
  have hVII : |l2Inner (fun p ↦ M.c p.1 * (zhangLvInterp T k d - u) p) χ| ≤
      B_c * C1 * W * energyNorm ε₁ χ := by
    rw [l2Inner_def, l2InnerOn_def]
    have heq : (∫ p in unitSquareOpen, M.c p.1 * (zhangLvInterp T k d - u) p * χ p) =
        ∫ p in unitSquareOpen, (zhangLvInterp T k d - u) p * M.c p.1 * χ p :=
      setIntegral_congr_fun measurableSet_unitSquareOpen fun _ _ ↦ by ring
    rw [heq]
    refine (abs_setIntegral_mul_left_le hc hw_c1 hχ).trans ?_
    have hmul : B_c * l2Norm (zhangLvInterp T k d - u) * l2Norm χ ≤
        B_c * (C1 * W) * energyNorm ε₁ χ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hw_l2.trans hw_en) hBc) hχ_l2
        (l2NormOn_nonneg _ _) (by positivity)
    exact hmul.trans_eq (by ring)
  have heps2 : ε₂ ≤ K_eps2 := eps2_le_beta_div_eight_maxB hlam hlb hbeta hε₂ hmesh
  have hmod_c1 : ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v →
      T.IsPiecewiseC1 (piMod T k v - v) := fun hv ↦
    (piMod_isPiecewiseC1 hT hk _).sub (.of_contDiff (contDiff_one_of_succ hk hv))
  have h11 := abs_setIntegral_mul_left_le hdb_cont (hmod_c1 hsm.2.2.1) hχ
  have h32 := abs_setIntegral_mul_left_le hdb_cont (hmod_c1 hsm.2.2.2.2.2.2.1) hχ
  have h33 := abs_setIntegral_mul_left_le hdb_cont (hmod_c1 hsm.2.2.2.2.2.2.2.1) hχ
  have hVI : |-ε₂ * ((∫ p in unitSquareOpen, (piMod T k d.E11 p - d.E11 p) * deriv M.b p.1 * χ p) +
        (∫ p in unitSquareOpen, (piMod T k d.E32 p - d.E32 p) * deriv M.b p.1 * χ p) +
        (∫ p in unitSquareOpen, (piMod T k d.E33 p - d.E33 p) * deriv M.b p.1 * χ p))| ≤
      K_eps2 * B_db * C1 * W * energyNorm ε₁ χ := by
    rw [abs_mul, abs_neg, abs_of_pos hε₂]
    have hsum_abs : |(∫ p in unitSquareOpen, (piMod T k d.E11 p - d.E11 p) * deriv M.b p.1 * χ p) +
        (∫ p in unitSquareOpen, (piMod T k d.E32 p - d.E32 p) * deriv M.b p.1 * χ p) +
        (∫ p in unitSquareOpen, (piMod T k d.E33 p - d.E33 p) * deriv M.b p.1 * χ p)| ≤
        B_db * (C1 * W) * energyNorm ε₁ χ := by
      have htri3 := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add h11 h32)) h33)
      have hl2_tot : l2Norm (piMod T k d.E11 - d.E11) + l2Norm (piMod T k d.E32 - d.E32) +
          l2Norm (piMod T k d.E33 - d.E33) ≤ C1 * W :=
        h1.1.trans (mul_le_mul_of_nonneg_left hR_le hC1.le)
      calc _ ≤ B_db * l2Norm (piMod T k d.E11 - d.E11) * l2Norm χ +
              B_db * l2Norm (piMod T k d.E32 - d.E32) * l2Norm χ +
              B_db * l2Norm (piMod T k d.E33 - d.E33) * l2Norm χ := htri3
        _ = B_db * (l2Norm (piMod T k d.E11 - d.E11) + l2Norm (piMod T k d.E32 - d.E32) +
              l2Norm (piMod T k d.E33 - d.E33)) * l2Norm χ := by ring
        _ ≤ B_db * (C1 * W) * energyNorm ε₁ χ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hl2_tot hBdb) hχ_l2
              (l2NormOn_nonneg _ _) (by positivity)
    exact (mul_le_mul heps2 hsum_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hI hVII)) hVI)
  have hcle : (1 + B_c + K_eps2 * B_db) * C1 ≤ C_tot := by dsimp only [C_tot]; linarith
  calc _ ≤ (1 + B_c + K_eps2 * B_db) * C1 * W * energyNorm ε₁ χ := by
        linarith [htri, show (1 + B_c + K_eps2 * B_db) * C1 * W * energyNorm ε₁ χ =
          C1 * W * energyNorm ε₁ χ + B_c * C1 * W * energyNorm ε₁ χ +
          K_eps2 * B_db * C1 * W * energyNorm ε₁ χ by ring]
    _ ≤ C_tot * W * energyNorm ε₁ χ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle hW_nn) hEχ

/-- **Section 5 Bound `\eqref{eq:III}`** (lines 1794–1802):
`|II + III| ≤ C ((ε₁^{1/2} + ε₂)^{1/2} N^{-k} + N^{-(k+1)}) ‖χ‖_E`, combining
`exists_regular_dx_interp_error`, repaired Lemma 9 (`lemma9_directional_dx_bounds`), and the
scaling relation `ε₂ μ₀ ≤ λ⁻¹ ‖c‖_∞` (`\eqref{cos:conclusions-2}`). -/
theorem bound_II_III (M : TwoParamCoeffs) (k : ℕ) (tau p delta lam beta gamma C_u : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1)) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {d : NineTermDecomp} {χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      M.IsCoerciveCoeffs lam beta gamma ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.SmoothComponents k →
      d.HasComponentBounds k p (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.IsPiecewiseC1 χ →
      let termII := ε₂ * ∫ p in unitSquareOpen,
        M.b p.1 * partialDerivX (T.lagrangeInterp k d.S - d.S) p * χ p
      let termIII := ε₂ * (
        (∫ p in unitSquareOpen,
          M.b p.1 * partialDerivX (T.lagrangeInterp k d.E10 - d.E10) p * χ p) +
        (∫ p in unitSquareOpen,
          M.b p.1 * partialDerivX (T.lagrangeInterp k d.E20 - d.E20) p * χ p) +
        (∫ p in unitSquareOpen,
          M.b p.1 * partialDerivX (T.lagrangeInterp k d.E21 - d.E21) p * χ p) +
        (∫ p in unitSquareOpen,
          M.b p.1 * partialDerivX (T.lagrangeInterp k d.E31 - d.E31) p * χ p) +
        (∫ p in unitSquareOpen,
          M.b p.1 * partialDerivX (T.lagrangeInterp k d.E34 - d.E34) p * χ p))
      |termII + termIII| ≤
        C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) * energyNorm ε₁ χ := by
  by_cases hlb : lam ≤ M.maxB
  · have hMmax : 0 < M.maxB := hlam.trans_le hlb
    obtain ⟨CS, hCS, hRS⟩ :=
      exists_regular_dx_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
    obtain ⟨C9, hC9, hL9⟩ := lemma9_directional_dx_bounds k tau p delta M.maxB lam beta C_u hk htau
      hp0 hdelta hlam hlb hbeta hCu
    let B_b : ℝ := supNormUnit1D M.b
    have hBb : 0 ≤ B_b := (abs_nonneg (M.b 0)).trans (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
    let K_eps2 : ℝ := beta / (8 * M.maxB)
    let K_m : ℝ := lam⁻¹ * supNormUnit1D M.c
    have hKm : 0 ≤ K_m := by
      have hc0 : 0 ≤ supNormUnit1D M.c :=
        (abs_nonneg (M.c 0)).trans (abs_le_supNormUnit1D hc ⟨le_rfl, zero_le_one⟩)
      dsimp only [K_m]; positivity
    let C_tot : ℝ := B_b * (CS * Real.sqrt K_eps2 +
      C9 * (3 * (Real.sqrt K_m + K_m) + 2 * K_eps2)) + 1
    refine ⟨C_tot, by positivity, fun {N ε₁ ε₂ d χ} hε₂ hco hmesh hsm hbd hχ ↦ ?_⟩
    let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
    have hT_eq : T = bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ :=
      TwoParamCoeffs.bakhvalovMesh_def M N tau p delta lam beta ε₁ ε₂
    have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hmesh
    have hε₁ := hmesh.eps1_pos
    have hmu0 := hmesh.mu0_pos
    have hEχ : 0 ≤ energyNorm ε₁ χ := energyNormOn_nonneg _ _ _
    have hχ_l2 : l2Norm χ ≤ energyNorm ε₁ χ := l2NormOn_le_energyNormOn hε₁.le unitSquareOpen _
    let W : ℝ := (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
      (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
    have heps1_le1 : ε₁ ≤ 1 := by
      nlinarith [hmesh.sqrt_eps1_le, Real.mul_self_sqrt hε₁.le, Real.sqrt_nonneg ε₁]
    have hε14_le1 : ε₁ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε₁.le heps1_le1 (by norm_num)
    have hε14_0 : 0 ≤ ε₁ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hε₁.le _
    have heps2 : ε₂ ≤ K_eps2 := eps2_le_beta_div_eight_maxB hlam hlb hbeta hε₂ hmesh
    have heps2_mix := eps2_le_sqrt_mul_sum_rpow_half hε₁.le hε₂.le heps2
    have heps2_mu0 : ε₂ * mu0 M.maxB beta ε₁ ε₂ ≤ K_m :=
      eps2_mul_mu0_le hco hb hc hε₁ hε₂
    have heps2_smu0 : ε₂ * (mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ) ≤
        Real.sqrt K_m * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) :=
      eps2_mul_sqrt_mu0_le hε₁ hε₂ hmu0 hco hb hc le_rfl
    have h14_mix : ε₁ ^ (1 / 4 : ℝ) ≤ (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, Real.rpow_mul hε₁.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hε₁.le _) (le_add_of_nonneg_right hε₂.le)
        (by norm_num)
    have heps2_e14 : ε₂ * ε₁ ^ (1 / 4 : ℝ) ≤ K_eps2 * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) :=
      mul_le_mul heps2 h14_mix hε14_0 (by positivity)
    have hNk_nn : 0 ≤ (N : ℝ) ^ (-(k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hNk1_nn : 0 ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hA_nn : 0 ≤ (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) := by positivity
    have hKm_W : Real.sqrt K_m * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) +
        K_m * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ (Real.sqrt K_m + K_m) * W := by
      have ht1 : Real.sqrt K_m * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) ≤
          Real.sqrt K_m * W :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hNk1_nn) (Real.sqrt_nonneg _)
      have ht2 : K_m * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ K_m * W :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_nn) hKm
      linarith
    have hS_l2 : ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.S - d.S)) ≤
        CS * Real.sqrt K_eps2 * W := by
      rw [l2Norm_dx_sub_comm, hT_eq]
      have hs := hRS hmesh hsm.1 (NineTermDecomp.hasComponentBounds_iff.mp hbd).1
      calc ε₂ * _ ≤ ε₂ * (CS * (N : ℝ) ^ (-(k : ℝ))) := mul_le_mul_of_nonneg_left hs hε₂.le
        _ = CS * (ε₂ * (N : ℝ) ^ (-(k : ℝ))) := by ring
        _ ≤ CS * (Real.sqrt K_eps2 * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) *
              (N : ℝ) ^ (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right heps2_mix hNk_nn) hCS.le
        _ = (CS * Real.sqrt K_eps2) *
              ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) := by ring
        _ ≤ (CS * Real.sqrt K_eps2) * W :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hNk1_nn) (by positivity)
    have hL9' := hL9 hε₂ hmesh hsm hbd
    have hE10_l2 : ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E10 - d.E10)) ≤
        C9 * (Real.sqrt K_m + K_m) * W := by
      rw [l2Norm_dx_sub_comm, hT_eq]
      have h10 := hL9'.1
      calc ε₂ * _ ≤ ε₂ * (C9 * ((mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            mu0 M.maxB beta ε₁ ε₂ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left h10 hε₂.le
        _ = C9 * ((ε₂ * (mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) +
              (ε₂ * mu0 M.maxB beta ε₁ ε₂) * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by ring
        _ ≤ C9 * ((Real.sqrt K_m * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) +
              K_m * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by gcongr
        _ ≤ C9 * ((Real.sqrt K_m + K_m) * W) :=
            mul_le_mul_of_nonneg_left (by linarith [hKm_W]) hC9.le
        _ = C9 * (Real.sqrt K_m + K_m) * W := by ring
    have hE20_l2 : ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E20 - d.E20)) ≤
        C9 * K_eps2 * W := by
      rw [l2Norm_dx_sub_comm, hT_eq]
      have h20 := hL9'.2.1
      calc ε₂ * _ ≤ ε₂ * (C9 * (ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) := mul_le_mul_of_nonneg_left h20 hε₂.le
        _ = C9 * ((ε₂ * ε₁ ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) +
              ε₂ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by ring
        _ ≤ C9 * ((K_eps2 * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) +
              K_eps2 * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by gcongr
        _ = C9 * K_eps2 * W := by dsimp only [W]; ring
    have hE21_l2 : ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E21 - d.E21)) ≤
        C9 * K_eps2 * W := by
      rw [l2Norm_dx_sub_comm, hT_eq]
      have h21 := hL9'.2.2.1
      calc ε₂ * _ ≤ ε₂ * (C9 * (ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) := mul_le_mul_of_nonneg_left h21 hε₂.le
        _ = C9 * ((ε₂ * ε₁ ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) +
              ε₂ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by ring
        _ ≤ C9 * ((K_eps2 * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) +
              K_eps2 * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by gcongr
        _ = C9 * K_eps2 * W := by dsimp only [W]; ring
    have hE31_l2 : ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E31 - d.E31)) ≤
        C9 * (Real.sqrt K_m + K_m) * W := by
      rw [l2Norm_dx_sub_comm, hT_eq]
      have h31 := hL9'.2.2.2.1
      calc ε₂ * _ ≤ ε₂ * (C9 * ((mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ) * ε₁ ^ (1 / 4 : ℝ) *
            (N : ℝ) ^ (-(k : ℝ)) + mu0 M.maxB beta ε₁ ε₂ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left h31 hε₂.le
        _ = C9 * ((ε₂ * (mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) *
              (N : ℝ) ^ (-(k : ℝ)) + (ε₂ * mu0 M.maxB beta ε₁ ε₂) *
              (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by ring
        _ ≤ C9 * ((Real.sqrt K_m * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ)) * 1 *
              (N : ℝ) ^ (-(k : ℝ)) + K_m * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by gcongr
        _ ≤ C9 * ((Real.sqrt K_m + K_m) * W) :=
            mul_le_mul_of_nonneg_left (by linarith [hKm_W]) hC9.le
        _ = C9 * (Real.sqrt K_m + K_m) * W := by ring
    have hE34_l2 : ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E34 - d.E34)) ≤
        C9 * (Real.sqrt K_m + K_m) * W := by
      rw [l2Norm_dx_sub_comm, hT_eq]
      have h34 := hL9'.2.2.2.2
      calc ε₂ * _ ≤ ε₂ * (C9 * ((mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ) * ε₁ ^ (1 / 4 : ℝ) *
            (N : ℝ) ^ (-(k : ℝ)) + mu0 M.maxB beta ε₁ ε₂ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left h34 hε₂.le
        _ = C9 * ((ε₂ * (mu0 M.maxB beta ε₁ ε₂) ^ (1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) *
              (N : ℝ) ^ (-(k : ℝ)) + (ε₂ * mu0 M.maxB beta ε₁ ε₂) *
              (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by ring
        _ ≤ C9 * ((Real.sqrt K_m * (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ)) * 1 *
              (N : ℝ) ^ (-(k : ℝ)) + K_m * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by gcongr
        _ ≤ C9 * ((Real.sqrt K_m + K_m) * W) :=
            mul_le_mul_of_nonneg_left (by linarith [hKm_W]) hC9.le
        _ = C9 * (Real.sqrt K_m + K_m) * W := by ring
    have hlag_c1 : ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v →
        T.IsPiecewiseC1 (T.lagrangeInterp k v - v) := fun hv ↦
      (hT.lagrangeInterp_isPiecewiseQk hk _).isPiecewiseC1.sub
        (.of_contDiff (contDiff_one_of_succ hk hv))
    have hI : ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v →
        |∫ q in unitSquareOpen, M.b q.1 * partialDerivX (T.lagrangeInterp k v - v) q * χ q| ≤
          B_b * l2Norm (partialDerivX (T.lagrangeInterp k v - v)) * energyNorm ε₁ χ := fun hv ↦
      (abs_setIntegral_mul_dx_le hT hb (hlag_c1 hv) hχ).trans
        (mul_le_mul_of_nonneg_left hχ_l2 (mul_nonneg hBb (l2NormOn_nonneg _ _)))
    have hIS := hI hsm.1
    have hI10 := hI hsm.2.1
    have hI20 := hI hsm.2.2.2.1
    have hI21 := hI hsm.2.2.2.2.1
    have hI31 := hI hsm.2.2.2.2.2.1
    have hI34 := hI hsm.2.2.2.2.2.2.2.2
    let jS := ∫ q in unitSquareOpen, M.b q.1 * partialDerivX (T.lagrangeInterp k d.S - d.S) q * χ q
    let j10 := ∫ q in unitSquareOpen,
      M.b q.1 * partialDerivX (T.lagrangeInterp k d.E10 - d.E10) q * χ q
    let j20 := ∫ q in unitSquareOpen,
      M.b q.1 * partialDerivX (T.lagrangeInterp k d.E20 - d.E20) q * χ q
    let j21 := ∫ q in unitSquareOpen,
      M.b q.1 * partialDerivX (T.lagrangeInterp k d.E21 - d.E21) q * χ q
    let j31 := ∫ q in unitSquareOpen,
      M.b q.1 * partialDerivX (T.lagrangeInterp k d.E31 - d.E31) q * χ q
    let j34 := ∫ q in unitSquareOpen,
      M.b q.1 * partialDerivX (T.lagrangeInterp k d.E34 - d.E34) q * χ q
    have htri1 : |ε₂ * jS + ε₂ * (j10 + j20 + j21 + j31 + j34)| ≤
        ε₂ * |jS| + ε₂ * (|j10| + |j20| + |j21| + |j31| + |j34|) := by
      have hsum5 : |j10 + j20 + j21 + j31 + j34| ≤ |j10| + |j20| + |j21| + |j31| + |j34| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
      have hA := abs_add_le (ε₂ * jS) (ε₂ * (j10 + j20 + j21 + j31 + j34))
      rw [abs_mul, abs_mul, abs_of_pos hε₂] at hA
      exact hA.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum5 hε₂.le))
    have hb_sum : ε₂ * |jS| + ε₂ * (|j10| + |j20| + |j21| + |j31| + |j34|) ≤
        B_b * (ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.S - d.S)) +
          ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E10 - d.E10)) +
          ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E20 - d.E20)) +
          ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E21 - d.E21)) +
          ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E31 - d.E31)) +
          ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E34 - d.E34))) * energyNorm ε₁ χ := by
      have hstep1 := mul_le_mul_of_nonneg_left hIS hε₂.le
      have hstep2 := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add hI10 hI20) hI21) hI31) hI34) hε₂.le
      linarith [hstep1, hstep2]
    have hsum_w : ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.S - d.S)) +
        ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E10 - d.E10)) +
        ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E20 - d.E20)) +
        ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E21 - d.E21)) +
        ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E31 - d.E31)) +
        ε₂ * l2Norm (partialDerivX (T.lagrangeInterp k d.E34 - d.E34)) ≤
        (CS * Real.sqrt K_eps2 + C9 * (3 * (Real.sqrt K_m + K_m) + 2 * K_eps2)) * W := by
      linarith [hS_l2, hE10_l2, hE20_l2, hE21_l2, hE31_l2, hE34_l2]
    have hcomb : |ε₂ * jS + ε₂ * (j10 + j20 + j21 + j31 + j34)| ≤
        B_b * (CS * Real.sqrt K_eps2 + C9 * (3 * (Real.sqrt K_m + K_m) + 2 * K_eps2)) * W *
          energyNorm ε₁ χ :=
      htri1.trans (hb_sum.trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_w hBb) hEχ).trans_eq
          (by ring)))
    have hcle : B_b * (CS * Real.sqrt K_eps2 + C9 * (3 * (Real.sqrt K_m + K_m) + 2 * K_eps2)) ≤
        C_tot := by dsimp only [C_tot]; linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcle (by dsimp only [W]; positivity)) hEχ)
  · exact ⟨1, zero_lt_one, fun _ hco _ _ _ _ ↦ False.elim (hlb (M.lam_le_maxB hco hb))⟩

end SplittingAndBounds

end Papers.arxiv_2011_12718
end
