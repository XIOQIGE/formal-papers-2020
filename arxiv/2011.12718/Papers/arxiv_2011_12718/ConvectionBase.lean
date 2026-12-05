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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Strip-Integral and Transition-Layer Convection Helpers (`arXiv:2011.12718v1`, §5)

Establishes cellwise and stripwise Cauchy–Schwarz bounds for convective error integrals
`∫ (w · b · χ_x)` on `TensorMesh` sub-rectangles together with the shared right-transition-strip
estimate `convection_transition_strips_le` across `[x_{3N/4}, x_{3N/4+1}] × [0, 1]` and
`[x_{3N/4+1}, x_{3N/4+2}] × [0, 1]` used in both Lemma 10 (`E₁₁`) and Lemma 11 (`E₃₂`, `E₃₃`).

## Main declarations
- Cell & sub-rectangle convective integral helpers: `integrableOn_conv_cell`,
  `abs_setIntegral_conv_rect_le`, `l2NormOn_subRect_dx_le`, `l2NormOn_subRect_le`,
  `l2Norm_dx_le_inv_sqrt_eps1`, `l2NormOn_rect_le_of_abs_le`,
  `l2NormOn_partialDerivX_le_ciarlet`, `abs_setIntegral_subRect_sum_le`,
  `abs_setIntegral_subRect_le_of_cell_l2`, `abs_setIntegral_subRect_le_of_l2`.
- Right-layer mesh & transition-strip helpers: `N_le_mu1_of_params`,
  `exp_one_sub_x_right_penult_le`, `convection_transition_strips_le`.

## Source correspondence
- `V6-11-20.tex`: §5, shared transition-strip arguments in
  Lemma 10 (`\eqref{eq:O2}`–`\eqref{eq:O3}`, lines 1868–2029) and Lemma 11
  (`\eqref{eq:M2}`–`\eqref{eq:M3}`, lines 2078–2190).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### Shared Strip-Integral, Cauchy–Schwarz, and Transition-Strip Bounds -/

section SharedHelpers
theorem integrableOn_conv_cell {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1))
    {w χ : ℝ × ℝ → ℝ} (hw : ContinuousOn w unitSquareClosed) (hχ : T.IsPiecewiseC1 χ)
    {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    IntegrableOn (fun q ↦ w q * b q.1 * partialDerivX χ q) (T.rect m n) := by
  have hsub := hT.rect_subset_unitSquareClosed hm hn
  have hwb : ContinuousOn (fun q : ℝ × ℝ ↦ w q * b q.1) (T.rect m n) :=
    (hw.mono hsub).mul
      ((hb.comp continuous_fst.continuousOn fun _ hp ↦
        ⟨(mem_unitSquareClosed_iff.mp hp).1, (mem_unitSquareClosed_iff.mp hp).2.1⟩).mono hsub)
  rcases hχ.2 m hm n hn with ⟨g, hg, hEq⟩
  have hcont : ContinuousOn (fun q ↦ w q * b q.1 * partialDerivX g q) (T.rect m n) :=
    hwb.mul (contDiff_partialDerivX (m := 0) hg).continuous.continuousOn
  have hg_int : IntegrableOn (fun q ↦ w q * b q.1 * partialDerivX g q) (T.openRect m n) :=
    (hcont.integrableOn_compact (T.isCompact_rect m n)).mono_set (by
      rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
      exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have heq_open : Set.EqOn (fun q ↦ w q * b q.1 * partialDerivX g q)
      (fun q ↦ w q * b q.1 * partialDerivX χ q) (T.openRect m n) := fun q hq ↦ by
    dsimp only
    rw [T.openRect_eq_openRectSet] at hq; rw [T.rect_eq_rectSet] at hEq
    rw [partialDerivX_eq_of_hasC1ExtensionOn hEq hq]
  exact (hg_int.congr_fun heq_open (by
    rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _)).mono_set_ae
    (T.rect_ae_eq_openRect m n).subset

theorem abs_setIntegral_conv_rect_le {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1))
    {w χ : ℝ × ℝ → ℝ} (hw : ContinuousOn w unitSquareClosed) (hχ : T.IsPiecewiseC1 χ)
    {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    |∫ q in T.rect m n, w q * b q.1 * partialDerivX χ q| ≤
      supNormUnit1D b * l2NormOn (T.rect m n) w * l2NormOn (T.rect m n) (partialDerivX χ) := by
  have hsub := hT.rect_subset_unitSquareClosed hm hn
  have hwb_sq : IntegrableOn (fun q ↦ (w q * b q.1) ^ 2) (T.rect m n) :=
    (((hw.mono hsub).mul ((hb.comp continuous_fst.continuousOn fun _ hp ↦
      ⟨(mem_unitSquareClosed_iff.mp hp).1, (mem_unitSquareClosed_iff.mp hp).2.1⟩).mono hsub)).pow
      2).integrableOn_compact (T.isCompact_rect m n)
  have hcs := abs_l2InnerOn_le hwb_sq (hχ.integrableOn_partialDerivX_sq_rect hm hn)
  have hB0 : 0 ≤ supNormUnit1D b := (abs_nonneg (b 0)).trans
    (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
  have hw_sq : IntegrableOn (fun q ↦ w q ^ 2) (T.rect m n) :=
    ((hw.mono hsub).pow 2).integrableOn_compact (T.isCompact_rect m n)
  have hwb_le : l2NormSqOn (T.rect m n) (fun q ↦ w q * b q.1) ≤
      (supNormUnit1D b) ^ 2 * l2NormSqOn (T.rect m n) w := by
    rw [l2NormSqOn_def, l2NormSqOn_def, ← integral_const_mul]
    refine setIntegral_mono_on hwb_sq (hw_sq.const_mul _) (T.measurableSet_rect m n) fun q hq ↦ ?_
    have hq' := mem_unitSquareClosed_iff.mp (hsub hq)
    have hbq : |b q.1| ≤ supNormUnit1D b := abs_le_supNormUnit1D hb ⟨hq'.1, hq'.2.1⟩
    rw [mul_pow, ← sq_abs (b q.1), mul_comm (w q ^ 2)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg (b q.1)]) hbq)
      (sq_nonneg (w q))
  have hnorm_le : l2NormOn (T.rect m n) (fun q ↦ w q * b q.1) ≤
      supNormUnit1D b * l2NormOn (T.rect m n) w := by
    rw [l2NormOn_def, l2NormOn_def, ← Real.sqrt_sq hB0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hwb_le
  exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_le (l2NormOn_nonneg _ _))

private lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s a b
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq))

private lemma finset_sum_abs_mul_le_const {ι : Type*} (s : Finset ι) (A : ℝ) (hA : 0 ≤ A)
    (b : ι → ℝ) :
    ∑ i ∈ s, A * b i ≤ A * Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hcs := finset_cauchy_schwarz s (fun _ ↦ A) b
  rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hA] at hcs
  linarith

theorem l2NormOn_subRect_dx_le {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₂ : i₂ ≤ T.N) (hj₂ : j₂ ≤ T.N)
    {χ : ℝ × ℝ → ℝ} (hχ : T.IsPiecewiseC1 χ) :
    Real.sqrt (∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂,
        l2NormSqOn (T.rect m n) (partialDerivX χ)) ≤
      l2Norm (partialDerivX χ) := by
  rw [l2Norm_def, l2NormOn_def, ← l2NormSq_def, hT.l2NormSq_eq_sum_cells
    (fun m hm n hn ↦ hχ.integrableOn_partialDerivX_sq_rect hm hn)]
  refine Real.sqrt_le_sqrt ?_
  have hsubI : Finset.Ico i₁ i₂ ⊆ Finset.range T.N := fun m hm ↦
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hm).2.trans_le hi₂)
  have hsubJ : Finset.Ico j₁ j₂ ⊆ Finset.range T.N := fun n hn ↦
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hn).2.trans_le hj₂)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsubI
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ l2NormSqOn_nonneg _ _)).trans' ?_
  exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsubJ
    (fun _ _ _ ↦ l2NormSqOn_nonneg _ _)

theorem l2NormOn_subRect_le {T : TensorMesh} (hT : T.IsRegular)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₂ : i₂ ≤ T.N) (hj₂ : j₂ ≤ T.N)
    {χ : ℝ × ℝ → ℝ} (hχ : T.IsPiecewiseC1 χ) :
    Real.sqrt (∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂, l2NormSqOn (T.rect m n) χ) ≤
      l2Norm χ := by
  rw [l2Norm_def, l2NormOn_def, ← l2NormSq_def, hT.l2NormSq_eq_sum_cells
    (fun m hm n hn ↦ hχ.integrableOn_sq_rect hT hm hn)]
  refine Real.sqrt_le_sqrt ?_
  have hsubI : Finset.Ico i₁ i₂ ⊆ Finset.range T.N := fun m hm ↦
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hm).2.trans_le hi₂)
  have hsubJ : Finset.Ico j₁ j₂ ⊆ Finset.range T.N := fun n hn ↦
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hn).2.trans_le hj₂)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsubI
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ l2NormSqOn_nonneg _ _)).trans' ?_
  exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsubJ
    (fun _ _ _ ↦ l2NormSqOn_nonneg _ _)

theorem l2Norm_dx_le_inv_sqrt_eps1 {ε₁ : ℝ} (hε₁ : 0 < ε₁) (χ : ℝ × ℝ → ℝ) :
    l2Norm (partialDerivX χ) ≤ ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ := by
  have h := sqrt_eps_mul_l2NormOn_partialDerivX_le_energyNormOn hε₁.le unitSquareOpen χ
  have hinv : ε₁ ^ (-(1 / 2 : ℝ)) = (Real.sqrt ε₁)⁻¹ := by
    rw [Real.rpow_neg hε₁.le, ← Real.sqrt_eq_rpow]
  rw [hinv, l2Norm_def, energyNorm_def]
  have hs := Real.sqrt_pos.mpr hε₁
  calc l2NormOn unitSquareOpen (partialDerivX χ)
      = (Real.sqrt ε₁)⁻¹ * (Real.sqrt ε₁ * l2NormOn unitSquareOpen (partialDerivX χ)) := by
        field_simp [hs.ne']
    _ ≤ (Real.sqrt ε₁)⁻¹ * energyNormOn ε₁ unitSquareOpen χ :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)

theorem l2NormOn_rect_le_of_abs_le {T : TensorMesh} (hT : T.IsRegular)
    {m n : ℕ} (hm : m < T.N) (hn : n < T.N) {u : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ p ∈ T.rect m n, |u p| ≤ M) :
    l2NormOn (T.rect m n) u ≤ Real.sqrt (T.hx m) * Real.sqrt (T.hy n) * M := by
  rw [l2NormOn_def, T.rect_eq_rectSet]
  have hle := l2NormSqOn_rectSet_le_of_forall_abs_le (hT.x_lt_x (lt_add_one m) hm).le
    (hT.y_lt_y (lt_add_one n) hn).le (by simpa [T.rect_eq_rectSet] using hu)
  rw [← TensorMesh.hx_def, ← TensorMesh.hy_def] at hle
  refine (Real.sqrt_le_sqrt hle).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (hT.hx_pos hm).le (hT.hy_pos hn).le),
    Real.sqrt_mul (hT.hx_pos hm).le, Real.sqrt_sq hM]

theorem l2NormOn_partialDerivX_le_ciarlet {T : TensorMesh} (hT : T.IsRegular)
    {k m n : ℕ} (hm : m < T.N) (hn : n < T.N) {χ : ℝ × ℝ → ℝ} (hχ : T.IsPiecewiseQk k χ) :
    l2NormOn (T.rect m n) (partialDerivX χ) ≤
      Real.sqrt (ciarletInv1DConst k) * (T.hx m)⁻¹ * l2NormOn (T.rect m n) χ := by
  have hqk : IsQkOn k (rectSet (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1))) χ := by
    rw [← T.rect_eq_rectSet]; exact hχ.2 m hm n hn
  have hsq := l2NormSqOn_partialDerivX_le_of_isQkOn k (hT.x_lt_x (lt_add_one m) hm)
    (hT.y_lt_y (lt_add_one n) hn) hqk
  rw [← T.rect_eq_rectSet, ← TensorMesh.hx_def] at hsq
  have hci := (ciarletInv1DConst_pos k).le
  have hxi := inv_nonneg.mpr (hT.hx_pos hm).le
  rw [l2NormOn_def, l2NormOn_def]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg hci (sq_nonneg _)), Real.sqrt_mul hci, Real.sqrt_sq hxi]

theorem abs_setIntegral_subRect_sum_le {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1))
    {w χ : ℝ × ℝ → ℝ} (hw : ContinuousOn w unitSquareClosed) (hχ : T.IsPiecewiseC1 χ)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N) :
    |∫ q in T.subRect i₁ i₂ j₁ j₂, w q * b q.1 * partialDerivX χ q| ≤
      supNormUnit1D b * ∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂,
        l2NormOn (T.rect m n) w * l2NormOn (T.rect m n) (partialDerivX χ) := by
  rw [hT.setIntegral_subRect_eq_sum hi hi₂ hj hj₂ (fun m hm n hn ↦
    integrableOn_conv_cell hT hb hw hχ ((Finset.mem_Ico.mp hm).2.trans_le hi₂)
      ((Finset.mem_Ico.mp hn).2.trans_le hj₂))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn ↦ by
    simpa [mul_assoc] using abs_setIntegral_conv_rect_le hT hb hw hχ
      ((Finset.mem_Ico.mp hm).2.trans_le hi₂) ((Finset.mem_Ico.mp hn).2.trans_le hj₂)

theorem abs_setIntegral_subRect_le_of_cell_l2 {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1))
    {w χ : ℝ × ℝ → ℝ} (hw : ContinuousOn w unitSquareClosed) (hχ : T.IsPiecewiseC1 χ)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N)
    {A : ℝ} (hA : 0 ≤ A)
    (hcell : ∀ m ∈ Finset.Ico i₁ i₂, ∀ n ∈ Finset.Ico j₁ j₂, l2NormOn (T.rect m n) w ≤ A) :
    |∫ q in T.subRect i₁ i₂ j₁ j₂, w q * b q.1 * partialDerivX χ q| ≤
      supNormUnit1D b * A * Real.sqrt ((i₂ - i₁ : ℕ) * (j₂ - j₁ : ℕ) : ℝ) *
        l2Norm (partialDerivX χ) := by
  have hB0 : 0 ≤ supNormUnit1D b := (abs_nonneg (b 0)).trans
    (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
  refine (abs_setIntegral_subRect_sum_le hT hb hw hχ hi hi₂ hj hj₂).trans ?_
  have hstep1 : ∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂,
      l2NormOn (T.rect m n) w * l2NormOn (T.rect m n) (partialDerivX χ) ≤
      ∑ p ∈ Finset.Ico i₁ i₂ ×ˢ Finset.Ico j₁ j₂,
        A * l2NormOn (T.rect p.1 p.2) (partialDerivX χ) := by
    rw [Finset.sum_product]
    exact Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦
      mul_le_mul_of_nonneg_right (hcell m hm n hn) (l2NormOn_nonneg _ _)
  have hcs := finset_sum_abs_mul_le_const (Finset.Ico i₁ i₂ ×ˢ Finset.Ico j₁ j₂) A hA
    (fun p ↦ l2NormOn (T.rect p.1 p.2) (partialDerivX χ))
  have hcard : ((Finset.Ico i₁ i₂ ×ˢ Finset.Ico j₁ j₂).card : ℝ) =
      ((i₂ - i₁ : ℕ) * (j₂ - j₁ : ℕ) : ℝ) := by
    simp [Finset.card_product, Nat.card_Ico]
  have hdx : Real.sqrt (∑ p ∈ Finset.Ico i₁ i₂ ×ˢ Finset.Ico j₁ j₂,
      l2NormOn (T.rect p.1 p.2) (partialDerivX χ) ^ 2) ≤ l2Norm (partialDerivX χ) := by
    rw [Finset.sum_product]
    simp_rw [sq_l2NormOn]
    exact l2NormOn_subRect_dx_le hT hi₂ hj₂ hχ
  have htot : ∑ m ∈ Finset.Ico i₁ i₂, ∑ n ∈ Finset.Ico j₁ j₂,
      l2NormOn (T.rect m n) w * l2NormOn (T.rect m n) (partialDerivX χ) ≤
      A * Real.sqrt ((i₂ - i₁ : ℕ) * (j₂ - j₁ : ℕ) : ℝ) * l2Norm (partialDerivX χ) := by
    refine hstep1.trans (hcs.trans ?_)
    rw [hcard]
    exact mul_le_mul_of_nonneg_left hdx (by positivity)
  calc supNormUnit1D b * _ ≤ supNormUnit1D b *
        (A * Real.sqrt ((i₂ - i₁ : ℕ) * (j₂ - j₁ : ℕ) : ℝ) * l2Norm (partialDerivX χ)) :=
      mul_le_mul_of_nonneg_left htot hB0
    _ = _ := by ring

theorem abs_setIntegral_subRect_le_of_l2 {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1))
    {w χ : ℝ × ℝ → ℝ} (hw : ContinuousOn w unitSquareClosed) (hχ : T.IsPiecewiseC1 χ)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ T.N) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ T.N) :
    |∫ q in T.subRect i₁ i₂ j₁ j₂, w q * b q.1 * partialDerivX χ q| ≤
      supNormUnit1D b * l2NormOn (T.subRect i₁ i₂ j₁ j₂) w * l2Norm (partialDerivX χ) := by
  have hB0 : 0 ≤ supNormUnit1D b := (abs_nonneg (b 0)).trans
    (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
  refine (abs_setIntegral_subRect_sum_le hT hb hw hχ hi hi₂ hj hj₂).trans ?_
  have hcs := finset_cauchy_schwarz (Finset.Ico i₁ i₂ ×ˢ Finset.Ico j₁ j₂)
    (fun p ↦ l2NormOn (T.rect p.1 p.2) w) (fun p ↦ l2NormOn (T.rect p.1 p.2) (partialDerivX χ))
  rw [Finset.sum_product] at hcs
  have hw_eq : Real.sqrt (∑ p ∈ Finset.Ico i₁ i₂ ×ˢ Finset.Ico j₁ j₂,
      l2NormOn (T.rect p.1 p.2) w ^ 2) = l2NormOn (T.subRect i₁ i₂ j₁ j₂) w := by
    rw [Finset.sum_product]; simp_rw [sq_l2NormOn]
    rw [l2NormOn_def, hT.l2NormSqOn_subRect_eq_sum hi hi₂ hj hj₂ (fun m hm n hn ↦
      ((hw.mono (hT.rect_subset_unitSquareClosed ((Finset.mem_Ico.mp hm).2.trans_le hi₂)
        ((Finset.mem_Ico.mp hn).2.trans_le hj₂))).pow 2).integrableOn_compact
        (T.isCompact_rect m n))]
  have hdx : Real.sqrt (∑ p ∈ Finset.Ico i₁ i₂ ×ˢ Finset.Ico j₁ j₂,
      l2NormOn (T.rect p.1 p.2) (partialDerivX χ) ^ 2) ≤ l2Norm (partialDerivX χ) := by
    rw [Finset.sum_product]; simp_rw [sq_l2NormOn]
    exact l2NormOn_subRect_dx_le hT hi₂ hj₂ hχ
  rw [hw_eq] at hcs
  calc supNormUnit1D b * _ ≤ supNormUnit1D b *
        (l2NormOn (T.subRect i₁ i₂ j₁ j₂) w * l2Norm (partialDerivX χ)) :=
      mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_left hdx (l2NormOn_nonneg _ _))) hB0
    _ = _ := by ring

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
  have hdelta : T.lagrangeInterp k
      (fun q ↦ if q = (T.subnodeX k i s, T.subnodeY k j t) then 1 else 0) p =
      T.hat2D k i s j t p := by
    rw [TensorMesh.lagrangeInterp_def, Finset.sum_eq_single (i, s)
      (fun q₁ hq₁ hne ↦ Finset.sum_eq_zero fun q₂ _ ↦ by
        rw [ite_eq_right (fun h ↦ hne (subnodeX_injOn_nodeFinset hT hk hq₁ hix (Prod.mk.inj h).1)),
          zero_mul]) (fun h ↦ absurd hix h),
      Finset.sum_eq_single (j, t) (fun q₂ hq₂ hne ↦ by
        rw [ite_eq_right (fun h ↦ hne (subnodeY_injOn_nodeFinset hT hk hq₂ hjy (Prod.mk.inj h).2)),
          zero_mul]) (fun h ↦ absurd hjy h), ite_eq_left rfl, one_mul]
  rw [← hdelta, hT.lagrangeInterp_eq_on_rect hk _ hm hn hp]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hy_iff : localNode k (T.y n) (T.y (n + 1)) r₂ = T.subnodeY k j t ↔
      cellNode k n r₂ = (j, t) :=
    localNode_eq_subnodeX_iff (T.isRegular_swap_iff.mpr hT) hk hn hjy r₂
  simp only [Prod.mk.injEq, localNode_eq_subnodeX_iff hT hk hm hix r₁, hy_iff]

private lemma hat2D_norm_x {T : TensorMesh} {k i s j t : ℕ} (hk : 1 ≤ k)
    (hi : (i, s) ∈ nodeFinset T.N k ∨ (s = k ∧ i < T.N)) :
    ∃ i' s', (i', s') ∈ nodeFinset T.N k ∧ ∀ p, T.hat2D k i s j t p = T.hat2D k i' s' j t p := by
  rcases hi with h | ⟨rfl, hilt⟩
  · exact ⟨i, s, h, fun _ ↦ rfl⟩
  · refine ⟨i + 1, 0, (eq_or_lt_of_le (Nat.succ_le_of_lt hilt)).elim
      (fun hEq ↦ mem_nodeFinset_iff.mpr (Or.inr ⟨hEq, rfl⟩))
      (fun hlt' ↦ mem_nodeFinset_iff.mpr (Or.inl ⟨hlt', hk⟩)), fun p ↦ ?_⟩
    simp only [TensorMesh.hat2D_def, TensorMesh.hatX_def, hat1D_last_eq_succ_zero hk hilt]

private lemma hat2D_eq_zero_of_y_ne {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i s j t m n : ℕ} (hi : (i, s) ∈ nodeFinset T.N k ∨ (s = k ∧ i < T.N))
    (hjy : (j, t) ∈ nodeFinset T.N k) (hm : m < T.N) (hn : n < T.N)
    {p : ℝ × ℝ} (hp : p ∈ T.rect m n)
    (h1 : ¬ (j = n ∧ t < k)) (h2 : ¬ (j = n + 1 ∧ t = 0)) :
    T.hat2D k i s j t p = 0 := by
  obtain ⟨i', s', hix', hxEq⟩ := hat2D_norm_x (j := j) (t := t) hk hi
  rw [hxEq p, hat2D_eq_sum_on_rect hT hk hix' hjy hm hn hp]
  refine Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
  have hne : cellNode k n r₂ ≠ (j, t) := by
    unfold cellNode; split_ifs with hr
    · exact fun h ↦ h1 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2 ▸ hr⟩
    · exact fun h ↦ h2 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
  simp [hne]

private lemma abs_hat2D_le_on_rect {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {i s j t m n : ℕ} (hi : (i, s) ∈ nodeFinset T.N k ∨ (s = k ∧ i < T.N))
    (hjy : (j, t) ∈ nodeFinset T.N k) (hm : m < T.N) (hn : n < T.N)
    {p : ℝ × ℝ} (hp : p ∈ T.rect m n) :
    |T.hat2D k i s j t p| ≤ (refBasisLinfConst k) ^ 2 := by
  obtain ⟨i', s', hix', hxEq⟩ := hat2D_norm_x (j := j) (t := t) hk hi
  rw [hxEq p]
  have hx_lt := hT.x_lt_x (lt_add_one m) hm
  have hy_lt := hT.y_lt_y (lt_add_one n) hn
  by_cases hex : ∃ r₁ r₂ : Fin (k + 1), cellNode k m r₁ = (i', s') ∧ cellNode k n r₂ = (j, t)
  · obtain ⟨r₁, r₂, hr₁, hr₂⟩ := hex
    have heq : T.hat2D k i' s' j t p =
        scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 *
          scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 := by
      rw [hat2D_eq_sum_on_rect hT hk hix' hjy hm hn hp,
        Finset.sum_eq_single r₁ (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [ite_eq_right (fun h ↦ hu (cellNode_injective k m (h.1.trans hr₁.symm)))]; simp)
          (fun h ↦ absurd (Finset.mem_univ r₁) h),
        Finset.sum_eq_single r₂ (fun u _ hu ↦ by
          rw [ite_eq_right (fun h ↦ hu (cellNode_injective k n (h.2.trans hr₂.symm)))]; simp)
          (fun h ↦ absurd (Finset.mem_univ r₂) h), ite_eq_left ⟨hr₁, hr₂⟩, one_mul]
    rw [heq, abs_mul, sq]
    rw [T.rect_eq_rectSet, mem_rectSet_iff] at hp
    exact mul_le_mul (abs_scaledBasis_le hx_lt r₁ ⟨hp.1, hp.2.1⟩)
      (abs_scaledBasis_le hy_lt r₂ ⟨hp.2.2.1, hp.2.2.2⟩)
      (abs_nonneg _) (refBasisLinfConst_pos k).le
  · have heq : T.hat2D k i' s' j t p = 0 := by
      rw [hat2D_eq_sum_on_rect hT hk hix' hjy hm hn hp]
      exact Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ by
        rw [ite_eq_right (fun h ↦ hex ⟨r₁, r₂, h⟩)]; simp
    rw [heq, abs_zero]
    exact sq_nonneg _

/-- Pointwise bound on a column sum `∑ j < N, ∑ t < k, c j t * hat2D i₀ 0 j t p` on any cell
`T.rect m n`: at most `k + 1` vertical basis terms are nonzero on `T.rect m n`. -/
private lemma abs_col_sum_le_on_rect {T : TensorMesh} (hT : T.IsRegular) {k m n i₀ : ℕ}
    (hk : 1 ≤ k) (hi₀ : i₀ < T.N) (hm : m < T.N) (hn : n < T.N)
    {c : ℕ → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j < T.N, ∀ t < k, |c j t| ≤ M) {p : ℝ × ℝ} (hp : p ∈ T.rect m n) :
    |∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k, c j t * T.hat2D k i₀ 0 j t p| ≤
      (k + 1 : ℝ) * (refBasisLinfConst k) ^ 2 * M := by
  have hi₀_mem : (i₀, 0) ∈ nodeFinset T.N k ∨ (0 = k ∧ i₀ < T.N) :=
    Or.inl (mem_nodeFinset_iff.mpr (Or.inl ⟨hi₀, hk⟩))
  have hhat_bd : ∀ j < T.N, ∀ t < k, |T.hat2D k i₀ 0 j t p| ≤ (refBasisLinfConst k) ^ 2 :=
    fun j hj t ht ↦ abs_hat2D_le_on_rect hT hk hi₀_mem (mem_nodeFinset_iff.mpr (Or.inl ⟨hj, ht⟩))
      hm hn hp
  have hzero : ∀ j ∈ Finset.range T.N, ∀ t ∈ Finset.range k,
      j ≠ n → ¬ (j = n + 1 ∧ t = 0) → T.hat2D k i₀ 0 j t p = 0 := fun j hj t ht hjn hjn1 ↦
    hat2D_eq_zero_of_y_ne hT hk hi₀_mem
      (mem_nodeFinset_iff.mpr (Or.inl ⟨Finset.mem_range.mp hj, Finset.mem_range.mp ht⟩))
      hm hn hp (fun h ↦ hjn h.1) hjn1
  let S : Finset (ℕ × ℕ) := Finset.range T.N ×ˢ Finset.range k
  let A : Finset (ℕ × ℕ) := insert (n + 1, 0) ((Finset.range k).image fun t ↦ (n, t))
  have hcardA : (A.card : ℝ) ≤ (k + 1 : ℝ) := by
    have h1 : A.card ≤ ((Finset.range k).image fun t ↦ (n, t)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ((Finset.range k).image fun t ↦ (n, t)).card ≤ k :=
      (Finset.card_image_le).trans (by simp)
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 1)
  have hsum_eq : (∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k, c j t * T.hat2D k i₀ 0 j t p) =
      ∑ q ∈ S ∩ A, c q.1 q.2 * T.hat2D k i₀ 0 q.1 q.2 p := by
    rw [← Finset.sum_product']
    symm; refine Finset.sum_subset Finset.inter_subset_left fun q hqS hqnot ↦ ?_
    have hqnotA : q ∉ A := fun hA ↦ hqnot (Finset.mem_inter.mpr ⟨hqS, hA⟩)
    simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
      not_and] at hqnotA
    have hqS' := Finset.mem_product.mp hqS
    rw [hzero q.1 hqS'.1 q.2 hqS'.2
      (fun h ↦ hqnotA.2 q.2 (Finset.mem_range.mp hqS'.2) (Prod.ext h.symm rfl))
      (fun h ↦ hqnotA.1 (Prod.ext h.1 h.2)), mul_zero]
  rw [hsum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ q ∈ S ∩ A,
      |c q.1 q.2 * T.hat2D k i₀ 0 q.1 q.2 p| ≤ (refBasisLinfConst k) ^ 2 * M := fun q hq ↦ by
    have hqS := Finset.mem_product.mp (Finset.mem_inter.mp hq).1
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hhat_bd q.1 (Finset.mem_range.mp hqS.1) q.2 (Finset.mem_range.mp hqS.2))
      (hc q.1 (Finset.mem_range.mp hqS.1) q.2 (Finset.mem_range.mp hqS.2)) (abs_nonneg _)
      (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((S ∩ A).card : ℝ) ≤ (k + 1 : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hcardA
  calc ((S ∩ A).card : ℝ) * ((refBasisLinfConst k) ^ 2 * M)
      ≤ (k + 1 : ℝ) * ((refBasisLinfConst k) ^ 2 * M) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (sq_nonneg _) hM)
    _ = (k + 1 : ℝ) * (refBasisLinfConst k) ^ 2 * M := by ring

private lemma rpow_le_rpow_of_exponent_le_of_ge_one {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx hab

theorem N_le_mu1_of_params {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ : ℝ}
    (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (1 : ℝ) ≤ N ∧ (N : ℝ) ≤ mu1Val ∧ (1 : ℝ) ≤ mu1Val := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by have := h.N_ge_eight; omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h.N_pos
  have hinv : mu1Val⁻¹ ≤ (N : ℝ)⁻¹ := h.inv_mu1_le_inv_mu0.trans h.inv_mu0_le_inv_N
  have hmu : (N : ℝ) ≤ mu1Val := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hNpos.le) h.mu1_pos.le
    simpa [h.mu1_pos.ne', hNpos.ne'] using hmul
  exact ⟨hN1, hmu, hN1.trans hmu⟩

theorem exp_one_sub_x_right_penult_le {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ : ℝ}
    (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    Real.exp (-p * mu1Val *
        (1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x (3 * N / 4 + 2))) ≤
      (9 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
  have hN := h.N_pos; have hN8 := h.N_ge_eight; rcases h.four_dvd with ⟨r, rfl⟩
  have hNpos : (0 : ℝ) < (4 * r : ℕ) := Nat.cast_pos.mpr hN
  have hp := h.p_pos; have hm1 := h.mu1_pos
  have hm1_lt1 : mu1Val⁻¹ < 1 := lt_of_le_of_lt h.inv_mu1_le_eighth (by norm_num)
  have hm1N : mu1Val⁻¹ ≤ ((4 * r : ℕ) : ℝ)⁻¹ := h.inv_mu1_le_inv_mu0.trans h.inv_mu0_le_inv_N
  rw [bakhvalovMesh_x, show 3 * (4 * r) / 4 + 2 = 4 * r - (4 * r / 4 - 2) by omega,
    bakhvalovX_sub ⟨r, rfl⟩ hN tau p mu0Val mu1Val (by omega : 4 * r / 4 - 2 ≤ 4 * r),
    sub_sub_cancel, bakhvalovX_eq_left (by omega : 4 * r / 4 - 2 ≤ 4 * r / 4), phiBakhvalov0_def]
  have hfrac : (((4 * r / 4 - 2 : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ)) =
      1 / 4 - 2 * ((4 * r : ℕ) : ℝ)⁻¹ := by
    have hr2 : 2 ≤ r := by omega
    rw [show 4 * r / 4 = r by omega, Nat.cast_sub hr2, Nat.cast_mul]; push_cast
    field_simp [hNpos.ne']
  set d : ℝ := 1 - 4 * (1 - mu1Val⁻¹) * (((4 * r / 4 - 2 : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))
  have hd_eq : d = mu1Val⁻¹ + 8 * (1 - mu1Val⁻¹) * ((4 * r : ℕ) : ℝ)⁻¹ := by
    dsimp [d]; rw [hfrac]; ring
  have hd_pos : 0 < d := by rw [hd_eq]; have : 0 < 1 - mu1Val⁻¹ := sub_pos.mpr hm1_lt1; positivity
  have hd_le : d ≤ 9 * ((4 * r : ℕ) : ℝ)⁻¹ := by
    rw [hd_eq]; nlinarith [hm1N, inv_pos.mpr hm1, inv_pos.mpr hNpos]
  have hexp_eq : Real.exp (-p * mu1Val * ((tau / (p * mu1Val)) * -Real.log d)) = d ^ tau := by
    rw [show -p * mu1Val * ((tau / (p * mu1Val)) * -Real.log d) = Real.log d * tau by
      field_simp [hp.ne', hm1.ne'], Real.rpow_def_of_pos hd_pos]
  rw [hexp_eq]
  calc d ^ tau ≤ (9 * ((4 * r : ℕ) : ℝ)⁻¹) ^ tau := Real.rpow_le_rpow hd_pos.le hd_le h.tau_pos.le
    _ = (9 : ℝ) ^ tau * ((4 * r : ℕ) : ℝ) ^ (-tau) := by
        rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hNpos.le), Real.inv_rpow hNpos.le,
          Real.rpow_neg hNpos.le]

private lemma continuous_finset_sum_fn {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun q ↦ ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convection_strip2_le (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta C_u : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C_st2 > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {v χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContinuousOn v unitSquareClosed →
      (∀ q ∈ unitSquareClosed, |v q| ≤ C_u * Real.exp (-p * mu1 lam beta ε₁ ε₂ * (1 - q.1))) →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.MemFiniteElementSpace k χ →
      |ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
          (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
        C_st2 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have hbMax : 0 < M.maxB := hlam.trans_le hlb
  have hB0 : 0 ≤ supNormUnit1D M.b := (abs_nonneg (M.b 0)).trans
    (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
  let Hy : ℝ := max (4 * tau / delta) 2
  have hHy_pos : 0 < Hy := lt_of_lt_of_le two_pos (le_max_right _ _)
  let K_col : ℝ := (k + 1 : ℝ) * (refBasisLinfConst k) ^ 2
  have hKcol_pos : 0 < K_col := by have := refBasisLinfConst_pos k; positivity
  let Chx4 : ℝ := (tau / p) * (Real.log 5 + 2)
  have hChx4_pos : 0 < Chx4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5); positivity
  let C_s1 : ℝ := supNormUnit1D M.b * K_col * C_u * Real.sqrt (4 * tau / p) * Real.sqrt Hy *
    lam ^ (-(1 / 2 : ℝ))
  let C_s2 : ℝ := supNormUnit1D M.b * C_u * (Real.sqrt (2 * p))⁻¹ * (5 : ℝ) ^ tau *
    lam ^ (-(1 / 2 : ℝ))
  let C_s34 : ℝ := 2 * (supNormUnit1D M.b * K_col * C_u * (5 : ℝ) ^ tau * Real.sqrt Chx4 *
    Real.sqrt (tau / delta) * Real.sqrt (lam ^ (-(1 / 2 : ℝ)) * Real.sqrt (beta / M.maxB)))
  have hpre1 : 0 ≤ supNormUnit1D M.b * K_col * C_u * Real.sqrt (4 * tau / p) * Real.sqrt Hy :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB0 hKcol_pos.le) hCu)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hpre2 : 0 ≤ supNormUnit1D M.b * C_u * (Real.sqrt (2 * p))⁻¹ * (5 : ℝ) ^ tau :=
    mul_nonneg (mul_nonneg (mul_nonneg hB0 hCu) (by positivity)) (by positivity)
  have hpre34 : 0 ≤ supNormUnit1D M.b * K_col * C_u * (5 : ℝ) ^ tau * Real.sqrt Chx4 *
      Real.sqrt (tau / delta) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB0 hKcol_pos.le) hCu)
      (by positivity)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hCs1 : 0 ≤ C_s1 := mul_nonneg hpre1 (by positivity)
  have hCs2 : 0 ≤ C_s2 := mul_nonneg hpre2 (by positivity)
  have hCs34 : 0 ≤ C_s34 := mul_nonneg zero_le_two (mul_nonneg hpre34 (Real.sqrt_nonneg _))
  refine ⟨C_s1 + C_s2 + C_s34 + 1, by linarith, ?_⟩
  intro N ε₁ ε₂ v χ hε₂ h hv_cont hv_bd T hχ
  have hT : T.IsRegular := isRegular_bakhvalovMesh h
  have hTN : T.N = N := rfl
  have hN8 := h.N_ge_eight; have hN := h.N_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases N_le_mu1_of_params h with ⟨hN1, hN_mu1, h1_mu1⟩
  set μ₁ := mu1 lam beta ε₁ ε₂
  have hT_eq : T = bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) μ₁ ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def M N tau p delta lam beta ε₁ ε₂
  have hμ₁_pos : 0 < μ₁ := h.mu1_pos
  have hpμ : 0 < p * μ₁ := mul_pos hp0 hμ₁_pos
  have hε₁_pos : 0 < ε₁ := h.eps1_pos
  rcases eps1_and_eps2_le_of_inv_mu0_le hbMax hbeta hε₁_pos hε₂ hN h.inv_mu0_le_inv_N
    with ⟨heps1, heps2⟩
  have hcos' : ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ)) ≤
      lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) := by
    calc ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))
        = ε₂ * (ε₁ * μ₁) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow hε₁_pos.le hμ₁_pos.le]; ring
      _ ≤ lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) :=
            eps2_mul_rpow_eps1_mu1_le hlam hbeta hε₁_pos hε₂
  have hχ_c1 : T.IsPiecewiseC1 χ := hχ.isPiecewiseC1
  have hdx_E : l2Norm (partialDerivX χ) ≤ ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ :=
    l2Norm_dx_le_inv_sqrt_eps1 hε₁_pos χ
  have hE0 : 0 ≤ energyNorm ε₁ χ := energyNormOn_nonneg _ _ _
  have hN_tau_le_k1 : (N : ℝ) ^ (-tau) ≤ (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) :=
    rpow_le_rpow_of_exponent_le_of_ge_one hN1 (by
      have : (k : ℝ) + 1 ≤ tau := by exact_mod_cast htau
      linarith)
  set g_left : ℝ × ℝ → ℝ := fun q ↦ ∑ j ∈ Finset.range N, ∑ t ∈ Finset.range k,
    v (T.x (3 * N / 4), T.subnodeY k j t) * T.hat2D k (3 * N / 4) 0 j t q
  set g_bot : ℝ × ℝ → ℝ := fun q ↦ ∑ s ∈ Finset.Icc 1 k,
    v (T.subnodeX k (3 * N / 4) s, 0) * T.hat2D k (3 * N / 4) s 0 0 q
  set g_top : ℝ × ℝ → ℝ := fun q ↦ ∑ s ∈ Finset.range (k + 1),
    v (T.subnodeX k (3 * N / 4) s, 1) * T.hat2D k (3 * N / 4) s N 0 q
  have hg_left_cont : ContinuousOn g_left unitSquareClosed :=
    (continuous_finset_sum_fn _ fun j _ ↦ continuous_finset_sum_fn _ fun t _ ↦
      continuous_const.mul (hT.hat2D_continuous hk _ _ j t)).continuousOn
  have hg_bot_cont : ContinuousOn g_bot unitSquareClosed :=
    (continuous_finset_sum_fn _ fun s _ ↦
      continuous_const.mul (hT.hat2D_continuous hk _ s 0 0)).continuousOn
  have hg_top_cont : ContinuousOn g_top unitSquareClosed :=
    (continuous_finset_sum_fn _ fun s _ ↦
      continuous_const.mul (hT.hat2D_continuous hk _ s N 0)).continuousOn
  have hst2_eq : ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q =
      (∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
        g_left q * M.b q.1 * partialDerivX χ q) +
      (∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
        g_bot q * M.b q.1 * partialDerivX χ q) +
      (∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
        g_top q * M.b q.1 * partialDerivX χ q) -
      (∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
        v q * M.b q.1 * partialDerivX χ q) := by
    have hcongr : Set.EqOn (fun q ↦ (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q)
        (fun q ↦ ((g_left q + g_bot q + g_top q) - v q) * M.b q.1 * partialDerivX χ q)
        (T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N) := fun q hq ↦ by
      dsimp only
      have hloc := piMod_eq_on_transition_left hT (by rw [hTN]; exact hN8) hk v
        (by simpa [hTN] using hq)
      simp only [hTN] at hloc
      rw [hloc]
    rw [setIntegral_congr_fun (T.measurableSet_subRect _ _ _ _) hcongr,
      hT.setIntegral_subRect_eq_sum
        (f := fun q ↦ ((g_left q + g_bot q + g_top q) - v q) * M.b q.1 * partialDerivX χ q)
        (by omega) (by rw [hTN]; omega) (Nat.zero_le _) (by rw [hTN])
        (fun m hm n hn ↦ integrableOn_conv_cell hT hb
          (((hg_left_cont.add hg_bot_cont).add hg_top_cont).sub hv_cont) hχ_c1
          ((Finset.mem_Ico.mp hm).2.trans_le (by rw [hTN]; omega))
          ((Finset.mem_Ico.mp hn).2.trans_le (by rw [hTN]))),
      hT.setIntegral_subRect_eq_sum (by omega) (by rw [hTN]; omega) (Nat.zero_le _)
        (by rw [hTN]) (fun m hm n hn ↦ integrableOn_conv_cell hT hb hg_left_cont hχ_c1
          ((Finset.mem_Ico.mp hm).2.trans_le (by rw [hTN]; omega))
          ((Finset.mem_Ico.mp hn).2.trans_le (by rw [hTN]))),
      hT.setIntegral_subRect_eq_sum (by omega) (by rw [hTN]; omega) (Nat.zero_le _)
        (by rw [hTN]) (fun m hm n hn ↦ integrableOn_conv_cell hT hb hg_bot_cont hχ_c1
          ((Finset.mem_Ico.mp hm).2.trans_le (by rw [hTN]; omega))
          ((Finset.mem_Ico.mp hn).2.trans_le (by rw [hTN]))),
      hT.setIntegral_subRect_eq_sum (by omega) (by rw [hTN]; omega) (Nat.zero_le _)
        (by rw [hTN]) (fun m hm n hn ↦ integrableOn_conv_cell hT hb hg_top_cont hχ_c1
          ((Finset.mem_Ico.mp hm).2.trans_le (by rw [hTN]; omega))
          ((Finset.mem_Ico.mp hn).2.trans_le (by rw [hTN]))),
      hT.setIntegral_subRect_eq_sum (by omega) (by rw [hTN]; omega) (Nat.zero_le _)
        (by rw [hTN]) (fun m hm n hn ↦ integrableOn_conv_cell hT hb hv_cont hχ_c1
          ((Finset.mem_Ico.mp hm).2.trans_le (by rw [hTN]; omega))
          ((Finset.mem_Ico.mp hn).2.trans_le (by rw [hTN])))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hm' : m < T.N := (Finset.mem_Ico.mp hm).2.trans_le (by rw [hTN]; omega)
    have hn' : n < T.N := (Finset.mem_Ico.mp hn).2.trans_le (by rw [hTN])
    have hi1 := integrableOn_conv_cell hT hb hg_left_cont hχ_c1 hm' hn'
    have hi2 := integrableOn_conv_cell hT hb hg_bot_cont hχ_c1 hm' hn'
    have hi3 := integrableOn_conv_cell hT hb hg_top_cont hχ_c1 hm' hn'
    have hi4 := integrableOn_conv_cell hT hb hv_cont hχ_c1 hm' hn'
    have h12 := integral_add hi1 hi2
    have h123 := integral_add (hi1.add hi2) hi3
    have h1234 := integral_sub ((hi1.add hi2).add hi3) hi4
    simp only [Pi.add_apply] at h12 h123 h1234
    have hfun : (fun q ↦ ((g_left q + g_bot q + g_top q) - v q) * M.b q.1 * partialDerivX χ q) =
        fun q ↦ ((g_left q * M.b q.1 * partialDerivX χ q +
          g_bot q * M.b q.1 * partialDerivX χ q) +
          g_top q * M.b q.1 * partialDerivX χ q) -
          v q * M.b q.1 * partialDerivX χ q := by ext q; ring
    rw [hfun, h1234, h123, h12]
  have hS1 : |ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
      g_left q * M.b q.1 * partialDerivX χ q| ≤
      C_s1 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
    have hnod : ∀ j < T.N, ∀ t < k,
        |v (T.x (3 * N / 4), T.subnodeY k j t)| ≤ C_u * μ₁ ^ (-tau) := fun j hj t ht ↦ by
      have hx_mem := hT.x_mem_Icc (by rw [hTN]; omega : 3 * N / 4 ≤ T.N)
      have hy_mem := hT.subnodeY_mem_Icc hj ht.le
      refine (hv_bd _
        (mem_unitSquareClosed_iff.mpr ⟨hx_mem.1, hx_mem.2, hy_mem.1, hy_mem.2⟩)).trans_eq ?_
      rw [hT_eq, exp_one_sub_x_three_quarters_eq h]
    have hcell_l2 : ∀ m ∈ Finset.Ico (3 * N / 4) (3 * N / 4 + 1), ∀ n ∈ Finset.Ico 0 N,
        l2NormOn (T.rect m n) g_left ≤
          K_col * C_u * Real.sqrt (4 * tau / p) * Real.sqrt Hy * μ₁ ^ (-tau) * (N : ℝ)⁻¹ := by
      intro m hm n hn
      have hm_eq : m = 3 * N / 4 := by have := Finset.mem_Ico.mp hm; omega
      subst hm_eq
      have hn' : n < N := (Finset.mem_Ico.mp hn).2
      have hpt : ∀ q ∈ T.rect (3 * N / 4) n, |g_left q| ≤ K_col * (C_u * μ₁ ^ (-tau)) :=
        fun q hq ↦ abs_col_sum_le_on_rect hT hk (by rw [hTN]; omega) (by rw [hTN]; omega)
          (by rw [hTN]; exact hn') (by positivity) hnod hq
      refine (l2NormOn_rect_le_of_abs_le hT (by rw [hTN]; omega) (by rw [hTN]; exact hn')
        (by positivity) hpt).trans ?_
      have hhx := (hx_right_trans_bounds h).2
      have hhy := (hy_global_bounds h hn').2
      have hsx : Real.sqrt (T.hx (3 * N / 4)) ≤
          Real.sqrt (4 * tau / p) * Real.sqrt ((N : ℝ)⁻¹) :=
        (Real.sqrt_le_sqrt hhx).trans_eq (Real.sqrt_mul (by positivity) _)
      have hsy : Real.sqrt (T.hy n) ≤ Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹) :=
        (Real.sqrt_le_sqrt hhy).trans_eq (Real.sqrt_mul hHy_pos.le _)
      have hprod : Real.sqrt (T.hx (3 * N / 4)) * Real.sqrt (T.hy n) ≤
          Real.sqrt (4 * tau / p) * Real.sqrt Hy * (N : ℝ)⁻¹ :=
        (mul_le_mul hsx hsy (Real.sqrt_nonneg _) (by positivity)).trans_eq (by
          rw [show Real.sqrt (4 * tau / p) * Real.sqrt ((N : ℝ)⁻¹) *
            (Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹)) =
            Real.sqrt (4 * tau / p) * Real.sqrt Hy *
              (Real.sqrt ((N : ℝ)⁻¹) * Real.sqrt ((N : ℝ)⁻¹)) by ring,
            Real.mul_self_sqrt (inv_nonneg.mpr hNpos.le)])
      exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans_eq (by ring)
    have hint := abs_setIntegral_subRect_le_of_cell_l2 hT hb hg_left_cont hχ_c1
      (i₁ := 3 * N / 4) (i₂ := 3 * N / 4 + 1) (j₁ := 0) (j₂ := N)
      (by omega) (by rw [hTN]; omega) (Nat.zero_le _) (by rw [hTN]) (by positivity) hcell_l2
    rw [show (3 * N / 4 + 1 - 3 * N / 4 : ℕ) = 1 by omega, Nat.sub_zero, Nat.cast_one, one_mul]
      at hint
    have hmu_pow : μ₁ ^ ((1 / 2 : ℝ) - tau) ≤ (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) := by
      have hexp : (1 / 2 : ℝ) - tau ≤ -(k : ℝ) - (1 / 2 : ℝ) := by
        have : (k : ℝ) + 1 ≤ tau := by exact_mod_cast htau
        linarith
      calc μ₁ ^ ((1 / 2 : ℝ) - tau) ≤ μ₁ ^ (-(k : ℝ) - (1 / 2 : ℝ)) :=
            rpow_le_rpow_of_exponent_le_of_ge_one h1_mu1 hexp
        _ ≤ (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) := by
            rw [Real.rpow_def_of_pos hμ₁_pos, Real.rpow_def_of_pos hNpos]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
              (Real.log_le_log hNpos hN_mu1) (by linarith))
    have hN_sqrt : (N : ℝ)⁻¹ * Real.sqrt (N : ℝ) ≤ 1 := by
      have h1 : (N : ℝ)⁻¹ * Real.sqrt (N : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
        have hs : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        apply mul_left_cancel₀ hs
        calc Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * Real.sqrt (N : ℝ))
            = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (N : ℝ)⁻¹ := by ring
          _ = 1 := by rw [Real.mul_self_sqrt hNpos.le, mul_inv_cancel₀ hNpos.ne']
          _ = Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ))⁻¹ := (mul_inv_cancel₀ hs).symm
      rw [h1]; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hN1)
    have hmu_split : μ₁ ^ (-tau) = μ₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ ((1 / 2 : ℝ) - tau) := by
      rw [← Real.rpow_add hμ₁_pos]; congr 1; ring
    rw [abs_mul, abs_of_pos hε₂]
    calc ε₂ * |∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
            g_left q * M.b q.1 * partialDerivX χ q|
        ≤ ε₂ * (supNormUnit1D M.b *
            (K_col * C_u * Real.sqrt (4 * tau / p) * Real.sqrt Hy * μ₁ ^ (-tau) * (N : ℝ)⁻¹) *
            Real.sqrt (N : ℝ) * (ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ)) :=
          mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_left hdx_E
            (mul_nonneg (mul_nonneg hB0 (by positivity)) (Real.sqrt_nonneg _))))
            hε₂.le
      _ = (supNormUnit1D M.b * K_col * C_u * Real.sqrt (4 * tau / p) * Real.sqrt Hy) *
            (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))) *
            ((N : ℝ)⁻¹ * Real.sqrt (N : ℝ)) * μ₁ ^ ((1 / 2 : ℝ) - tau) * energyNorm ε₁ χ := by
          rw [hmu_split]; ring
      _ ≤ (supNormUnit1D M.b * K_col * C_u * Real.sqrt (4 * tau / p) * Real.sqrt Hy) *
            (lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ)) * 1 *
            (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ :=
          mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hcos' hpre1) hN_sqrt
              (by positivity) (mul_nonneg hpre1 (by positivity)))
            hmu_pow (by positivity) (mul_nonneg (mul_nonneg hpre1 (by positivity)) zero_le_one)) hE0
      _ = C_s1 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
          dsimp [C_s1]; ring
  have hS2 : |ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
      v q * M.b q.1 * partialDerivX χ q| ≤
      C_s2 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
    set ax := T.x (3 * N / 4)
    set bx := T.x (3 * N / 4 + 1)
    have hax_lt : ax < bx := hT.x_lt_x (lt_add_one _) (by rw [hTN]; omega)
    have hsubR_eq : T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N = rectSet ax bx 0 1 := by
      rw [T.subRect_eq_rectSet, hT.2.2.2.2.2.1, show T.y N = 1 by rw [← hTN]; exact hT.2.2.2.2.2.2]
    have hsubR_sub : rectSet ax bx 0 1 ⊆ unitSquareClosed := by
      rw [← hsubR_eq]
      exact hT.subRect_subset_unitSquareClosed
        (by rw [hTN]; omega) (by rw [hTN]; omega) (Nat.zero_le _) (by rw [hTN])
    have hv_sq_int : IntegrableOn (fun q ↦ v q ^ 2) (rectSet ax bx 0 1) :=
      ((hv_cont.mono hsubR_sub).pow 2).integrableOn_compact (isCompact_rectSet ax bx 0 1)
    let Efun : ℝ × ℝ → ℝ := fun q ↦ C_u ^ 2 * Real.exp (2 * p * μ₁ * (q.1 - 1))
    have hE_int : IntegrableOn Efun (rectSet ax bx 0 1) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.sub continuous_const)))).continuousOn
          ).integrableOn_compact (isCompact_rectSet ax bx 0 1)
    have hv_le_E : l2NormSqOn (rectSet ax bx 0 1) v ≤ ∫ q in rectSet ax bx 0 1, Efun q := by
      refine setIntegral_mono_on hv_sq_int hE_int (measurableSet_rectSet ax bx 0 1) fun q hq ↦ ?_
      have hq_cl : q ∈ unitSquareClosed := hsubR_sub hq
      have h1 := hv_bd q hq_cl
      have hsq := sq_le_sq' (by linarith [abs_nonneg (v q)]) h1
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_
      dsimp [Efun]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hE_eval : (∫ q in rectSet ax bx 0 1, Efun q) ≤
        C_u ^ 2 * (2 * p * μ₁)⁻¹ * ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) ^ 2 := by
      rw [setIntegral_rectSet_eq_iterated hax_lt.le zero_le_one hE_int]
      simp only [Efun, intervalIntegral.integral_const, sub_zero, one_smul]
      have hd : ∀ x ∈ Set.uIcc ax bx, HasDerivAt
          (fun t ↦ C_u ^ 2 * (2 * p * μ₁)⁻¹ * Real.exp (2 * p * μ₁ * (t - 1)))
          (C_u ^ 2 * Real.exp (2 * p * μ₁ * (x - 1))) x := fun x _ ↦ by
        have h1 := (((hasDerivAt_id' x).sub_const 1).const_mul (2 * p * μ₁)).exp.const_mul
          (C_u ^ 2 * (2 * p * μ₁)⁻¹)
        exact h1.congr_deriv (by field_simp [hp0.ne', hμ₁_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable ax bx)]
      have hnonneg : 0 ≤ C_u ^ 2 * (2 * p * μ₁)⁻¹ * Real.exp (2 * p * μ₁ * (ax - 1)) := by
        positivity
      have hbx_exp : Real.exp (2 * p * μ₁ * (bx - 1)) ≤
          ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) ^ 2 := by
        rw [show 2 * p * μ₁ * (bx - 1) = (2 : ℕ) * (-p * μ₁ * (1 - bx)) by push_cast; ring,
          Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_one_sub_x_right_trans_le h) 2
      linarith [mul_le_mul_of_nonneg_left hbx_exp
        (show 0 ≤ C_u ^ 2 * (2 * p * μ₁)⁻¹ by positivity)]
    have hl2_v : l2NormOn (T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N) v ≤
        C_u * (Real.sqrt (2 * p))⁻¹ * μ₁ ^ (-(1 / 2 : ℝ)) * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
      rw [l2NormOn_def, hsubR_eq]
      refine (Real.sqrt_le_sqrt (hv_le_E.trans hE_eval)).trans_eq ?_
      have h5N : 0 ≤ (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by positivity
      have hmu_sq : (Real.sqrt μ₁)⁻¹ = μ₁ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hμ₁_pos.le, ← Real.sqrt_eq_rpow]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h5N, Real.sqrt_mul (sq_nonneg C_u),
        Real.sqrt_sq hCu, Real.sqrt_inv, Real.sqrt_mul (by positivity), mul_inv, hmu_sq]
      ring
    have hint := abs_setIntegral_subRect_le_of_l2 hT hb hv_cont hχ_c1
      (i₁ := 3 * N / 4) (i₂ := 3 * N / 4 + 1) (j₁ := 0) (j₂ := N)
      (by omega) (by rw [hTN]; omega) (Nat.zero_le _) (by rw [hTN])
    rw [abs_mul, abs_of_pos hε₂]
    calc ε₂ * |∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
            v q * M.b q.1 * partialDerivX χ q|
        ≤ ε₂ * (supNormUnit1D M.b *
            (C_u * (Real.sqrt (2 * p))⁻¹ * μ₁ ^ (-(1 / 2 : ℝ)) * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau))
            * (ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ)) :=
          mul_le_mul_of_nonneg_left
            (hint.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl2_v hB0) hdx_E
              (l2NormOn_nonneg _ _) (mul_nonneg hB0 (by positivity)))) hε₂.le
      _ = (supNormUnit1D M.b * C_u * (Real.sqrt (2 * p))⁻¹ * (5 : ℝ) ^ tau) *
            (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))) *
            (N : ℝ) ^ (-tau) * energyNorm ε₁ χ := by ring
      _ ≤ (supNormUnit1D M.b * C_u * (Real.sqrt (2 * p))⁻¹ * (5 : ℝ) ^ tau) *
            (lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ)) *
            (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ :=
          mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_left hcos' hpre2)
            hN_tau_le_k1 (by positivity) (mul_nonneg hpre2 (by positivity))) hE0
      _ = C_s2 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
          dsimp [C_s2]; ring
  have hhy0 : T.hy 0 ≤ (tau / delta) * Real.sqrt ε₁ := by
    rw [hT_eq]
    exact (hy_mono_left h (i := 0) (j := N / 4 - 2) (Nat.zero_le _) le_rfl).trans
      (hy_left_penult_bounds h hbeta heps1).2
  have hhyN : T.hy (N - 1) ≤ (tau / delta) * Real.sqrt ε₁ := by
    rw [hT_eq] at hhy0 ⊢
    have href := hy_bakhvalovMesh_sub h.four_dvd hN tau p delta
      (mu0 M.maxB beta ε₁ ε₂) μ₁ ε₁ (j := 0) hN
    rw [Nat.sub_zero] at href
    exact href.le.trans hhy0
  have hsubnode_bd : ∀ s ≤ k, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |v (T.subnodeX k (3 * N / 4) s, y)| ≤ C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) :=
    fun s hs y hy ↦ by
      have hx_mem := hT.subnodeX_mem_Icc (by rw [hTN]; omega : 3 * N / 4 < T.N) hs
      have hx_le : T.subnodeX k (3 * N / 4) s ≤ T.x (3 * N / 4 + 1) := by
        rw [TensorMesh.subnodeX_def, TensorMesh.hx_def]
        have h1 : ((s : ℝ) / (k : ℝ)) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hs)
        have h2 : 0 ≤ T.x (3 * N / 4 + 1) - T.x (3 * N / 4) :=
          (hT.hx_pos (by rw [hTN]; omega)).le
        linarith [mul_le_of_le_one_left h2 h1]
      refine (hv_bd _ (mem_unitSquareClosed_iff.mpr ⟨hx_mem.1, hx_mem.2, hy.1, hy.2⟩)).trans ?_
      have hexp : Real.exp (-p * μ₁ * (1 - T.subnodeX k (3 * N / 4) s)) ≤
          (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
        have hmono : -p * μ₁ * (1 - T.subnodeX k (3 * N / 4) s) ≤
            -p * μ₁ * (1 - (bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) μ₁ ε₁).x
              (3 * N / 4 + 1)) := by
          rw [hT_eq] at hx_le
          exact mul_le_mul_of_nonpos_left (sub_le_sub_left hx_le 1) (by linarith)
        exact (Real.exp_le_exp.mpr hmono).trans (exp_one_sub_x_right_trans_le h)
      exact (mul_le_mul_of_nonneg_left hexp hCu).trans_eq (by ring)
  have hS34_single : ∀ (g_b : ℝ × ℝ → ℝ) (hg_c : ContinuousOn g_b unitSquareClosed) (n₀ : ℕ)
      (hn₀ : n₀ < N) (hhy_n₀ : T.hy n₀ ≤ (tau / delta) * Real.sqrt ε₁)
      (hvan : ∀ n < N, n ≠ n₀ → Set.EqOn g_b 0 (T.rect (3 * N / 4) n))
      (hpt : ∀ q ∈ T.rect (3 * N / 4) n₀,
        |g_b q| ≤ K_col * (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau))),
      |ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
          g_b q * M.b q.1 * partialDerivX χ q| ≤
        (C_s34 / 2) * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
    intro g_b hg_c n₀ hn₀ hhy_n₀ hvan hpt
    have hsum_single : ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
        g_b q * M.b q.1 * partialDerivX χ q =
        ∫ q in T.rect (3 * N / 4) n₀, g_b q * M.b q.1 * partialDerivX χ q := by
      rw [hT.setIntegral_subRect_eq_sum (by omega) (by rw [hTN]; omega) (Nat.zero_le _)
        (by rw [hTN]) (fun m hm n hn ↦ integrableOn_conv_cell hT hb hg_c hχ_c1
          ((Finset.mem_Ico.mp hm).2.trans_le (by rw [hTN]; omega))
          ((Finset.mem_Ico.mp hn).2.trans_le (by rw [hTN]))),
        Finset.sum_eq_single (3 * N / 4) (fun m hm hne ↦ by
          have := Finset.mem_Ico.mp hm; omega) (fun hm ↦ absurd (Finset.mem_Ico.mpr
          ⟨le_rfl, lt_add_one _⟩) hm),
        Finset.sum_eq_single n₀ (fun n hn hne ↦ ?_)
          (fun hn ↦ absurd (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hn₀⟩) hn)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
      have h0 : g_b q = 0 := hvan n (Finset.mem_Ico.mp hn).2 hne hq
      rw [h0, zero_mul, zero_mul]
    rw [hsum_single, abs_mul, abs_of_pos hε₂]
    have hcs_cell := abs_setIntegral_conv_rect_le hT hb hg_c hχ_c1 (m := 3 * N / 4) (n := n₀)
      (by rw [hTN]; omega) (by rw [hTN]; exact hn₀)
    have hdx_cell : l2NormOn (T.rect (3 * N / 4) n₀) (partialDerivX χ) ≤
        l2Norm (partialDerivX χ) := by
      have h1 := l2NormOn_subRect_dx_le hT (i₁ := 3 * N / 4) (i₂ := 3 * N / 4 + 1)
        (j₁ := n₀) (j₂ := n₀ + 1) (by rw [hTN]; omega) (by rw [hTN]; omega) hχ_c1
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.Ico_succ_singleton,
        Finset.sum_singleton, ← l2NormOn_def] at h1
      exact h1
    have hl2_gb : l2NormOn (T.rect (3 * N / 4) n₀) g_b ≤
        Real.sqrt Chx4 * Real.sqrt (μ₁ ^ (-(1 / 2 : ℝ))) * Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (tau / delta) * Real.sqrt (Real.sqrt ε₁) *
          (K_col * (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau))) := by
      refine (l2NormOn_rect_le_of_abs_le hT (by rw [hTN]; omega) (by rw [hTN]; exact hn₀)
        (by positivity) hpt).trans ?_
      have hsx : Real.sqrt (T.hx (3 * N / 4)) ≤
          Real.sqrt Chx4 * Real.sqrt (μ₁ ^ (-(1 / 2 : ℝ))) *
            Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ))) := by
        refine (Real.sqrt_le_sqrt (hx_right_trans_sqrt_le h)).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hChx4_pos.le]
      have hsy : Real.sqrt (T.hy n₀) ≤ Real.sqrt (tau / delta) * Real.sqrt (Real.sqrt ε₁) :=
        (Real.sqrt_le_sqrt hhy_n₀).trans_eq (Real.sqrt_mul (by positivity) _)
      have hxy := mul_le_mul hsx hsy (Real.sqrt_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hxy (by positivity)).trans_eq (by ring)
    have hN_q : Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 :=
      Real.sqrt_le_one.mpr (by
        rw [Real.rpow_neg hNpos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hN1 (by norm_num)))
    have heps2_const : ε₂ ≤ beta / M.maxB := by
      rw [zpow_neg_one] at heps2
      exact heps2.trans (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hN1))
    have hparam_id : ε₂ * Real.sqrt (μ₁ ^ (-(1 / 2 : ℝ))) * Real.sqrt (Real.sqrt ε₁) *
        ε₁ ^ (-(1 / 2 : ℝ)) ≤
        Real.sqrt (lam ^ (-(1 / 2 : ℝ)) * Real.sqrt (beta / M.maxB)) * ε₂ ^ (1 / 2 : ℝ) := by
      have hinv : ε₁ ^ (-(1 / 2 : ℝ)) = (Real.sqrt ε₁)⁻¹ := by
        rw [Real.rpow_neg hε₁_pos.le, ← Real.sqrt_eq_rpow]
      have hsε := Real.sqrt_pos.mpr hε₁_pos
      have hlhs_sq : (ε₂ * Real.sqrt (μ₁ ^ (-(1 / 2 : ℝ))) * Real.sqrt (Real.sqrt ε₁) *
          ε₁ ^ (-(1 / 2 : ℝ))) ^ 2 =
          ε₂ * (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))) := by
        rw [hinv, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hsε.le]
        field_simp [hsε.ne']
      have he2_sqrt : ε₂ ^ (1 / 2 : ℝ) ≤ Real.sqrt (beta / M.maxB) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt heps2_const
      have hprod_le : ε₂ * (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))) ≤
          (Real.sqrt (lam ^ (-(1 / 2 : ℝ)) * Real.sqrt (beta / M.maxB)) *
            ε₂ ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (ε₂ ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hε₂.le]
        norm_num
        calc ε₂ * (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ)))
            ≤ ε₂ * (lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hcos' hε₂.le
          _ ≤ ε₂ * (lam ^ (-(1 / 2 : ℝ)) * Real.sqrt (beta / M.maxB)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left he2_sqrt (by positivity)) hε₂.le
          _ = lam ^ (-(1 / 2 : ℝ)) * Real.sqrt (beta / M.maxB) * ε₂ := by ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε₂ * Real.sqrt (μ₁ ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (Real.sqrt ε₁) * ε₁ ^ (-(1 / 2 : ℝ))),
        ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (lam ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (beta / M.maxB)) * ε₂ ^ (1 / 2 : ℝ)), hlhs_sq]
      exact Real.sqrt_le_sqrt hprod_le
    calc ε₂ * |∫ q in T.rect (3 * N / 4) n₀, g_b q * M.b q.1 * partialDerivX χ q|
        ≤ ε₂ * (supNormUnit1D M.b *
            (Real.sqrt Chx4 * Real.sqrt (μ₁ ^ (-(1 / 2 : ℝ))) *
              Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
              Real.sqrt (tau / delta) * Real.sqrt (Real.sqrt ε₁) *
              (K_col * (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)))) *
            (ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ)) :=
          mul_le_mul_of_nonneg_left (hcs_cell.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hl2_gb hB0) (hdx_cell.trans hdx_E)
            (l2NormOn_nonneg _ _) (mul_nonneg hB0 (by positivity)))) hε₂.le
      _ = (supNormUnit1D M.b * K_col * C_u * (5 : ℝ) ^ tau * Real.sqrt Chx4 *
            Real.sqrt (tau / delta)) *
          (ε₂ * Real.sqrt (μ₁ ^ (-(1 / 2 : ℝ))) * Real.sqrt (Real.sqrt ε₁) *
            ε₁ ^ (-(1 / 2 : ℝ))) *
          Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ))) * (N : ℝ) ^ (-tau) * energyNorm ε₁ χ := by ring
      _ ≤ (supNormUnit1D M.b * K_col * C_u * (5 : ℝ) ^ tau * Real.sqrt Chx4 *
            Real.sqrt (tau / delta)) *
          (Real.sqrt (lam ^ (-(1 / 2 : ℝ)) * Real.sqrt (beta / M.maxB)) * ε₂ ^ (1 / 2 : ℝ)) *
          1 * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ :=
          mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hparam_id hpre34) hN_q (by positivity)
              (mul_nonneg hpre34 (mul_nonneg (Real.sqrt_nonneg _) (by positivity))))
            hN_tau_le_k1 (by positivity)
            (mul_nonneg (mul_nonneg hpre34 (mul_nonneg (Real.sqrt_nonneg _) (by positivity)))
              zero_le_one)) hE0
      _ = (C_s34 / 2) * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) *
            energyNorm ε₁ χ := by dsimp [C_s34]; ring
  have hhis : ∀ {s : ℕ}, s ≤ k →
      (3 * N / 4, s) ∈ nodeFinset T.N k ∨ (s = k ∧ 3 * N / 4 < T.N) := fun {s} hs ↦
    (eq_or_lt_of_le hs).elim (fun heq ↦ Or.inr ⟨heq, by rw [hTN]; omega⟩)
      (fun hlt ↦ Or.inl (mem_nodeFinset_iff.mpr (Or.inl ⟨by rw [hTN]; omega, hlt⟩)))
  have hS3 : |ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
      g_bot q * M.b q.1 * partialDerivX χ q| ≤
      (C_s34 / 2) * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
    refine hS34_single g_bot hg_bot_cont 0 hN hhy0 (fun n hn hne q hq ↦ ?_) (fun q hq ↦ ?_)
    · dsimp [g_bot]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [hat2D_eq_zero_of_y_ne hT hk (hhis (Finset.mem_Icc.mp hs).2)
        (mem_nodeFinset_iff.mpr (Or.inl ⟨hT.pos, hk⟩)) (by rw [hTN]; omega) (by rw [hTN]; exact hn)
        hq (fun h ↦ hne h.1.symm) (by omega), mul_zero]
    · dsimp [g_bot]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ s ∈ Finset.Icc 1 k,
          |v (T.subnodeX k (3 * N / 4) s, 0) * T.hat2D k (3 * N / 4) s 0 0 q| ≤
            (refBasisLinfConst k) ^ 2 * (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) := fun s hs ↦ by
        rw [abs_mul, mul_comm]
        exact mul_le_mul
          (abs_hat2D_le_on_rect hT hk (hhis (Finset.mem_Icc.mp hs).2)
            (mem_nodeFinset_iff.mpr (Or.inl ⟨hT.pos, hk⟩)) (by rw [hTN]; omega) hT.pos hq)
          (hsubnode_bd s (Finset.mem_Icc.mp hs).2 0 ⟨le_rfl, zero_le_one⟩)
          (abs_nonneg _) (sq_nonneg _)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show k + 1 - 1 = k by omega]
      have hkle : (k : ℝ) ≤ (k + 1 : ℝ) := by linarith
      calc (k : ℝ) * ((refBasisLinfConst k) ^ 2 * (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)))
          ≤ (k + 1 : ℝ) *
              ((refBasisLinfConst k) ^ 2 * (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau))) :=
            mul_le_mul_of_nonneg_right hkle (by positivity)
        _ = K_col * (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) := by dsimp [K_col]; ring
  have hS4 : |ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
      g_top q * M.b q.1 * partialDerivX χ q| ≤
      (C_s34 / 2) * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
    refine hS34_single g_top hg_top_cont (N - 1) (by omega) hhyN
      (fun n hn hne q hq ↦ ?_) (fun q hq ↦ ?_)
    · dsimp [g_top]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [hat2D_eq_zero_of_y_ne hT hk
        (hhis (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
        (mem_nodeFinset_iff.mpr (Or.inr ⟨hTN.symm, rfl⟩)) (by rw [hTN]; omega)
        (by rw [hTN]; exact hn) hq (by omega) (by omega), mul_zero]
    · dsimp [g_top]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ s ∈ Finset.range (k + 1),
          |v (T.subnodeX k (3 * N / 4) s, 1) * T.hat2D k (3 * N / 4) s N 0 q| ≤
            (refBasisLinfConst k) ^ 2 * (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) := fun s hs ↦ by
        rw [abs_mul, mul_comm]
        exact mul_le_mul
          (abs_hat2D_le_on_rect hT hk
            (hhis (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
            (mem_nodeFinset_iff.mpr (Or.inr ⟨hTN.symm, rfl⟩)) (by rw [hTN]; omega)
            (by rw [hTN]; omega) hq)
          (hsubnode_bd s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) 1 ⟨zero_le_one, le_rfl⟩)
          (abs_nonneg _) (sq_nonneg _)
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; dsimp [K_col]; push_cast; ring
  rw [hst2_eq, mul_sub, mul_add, mul_add]
  have h1_nonneg : 0 ≤ ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) *
      energyNorm ε₁ χ := mul_nonneg (by positivity) hE0
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  linarith [hS1, hS2, hS3, hS4, h1_nonneg]

private lemma convection_strip3_le (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta C_u : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (_hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C_st3 > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {v χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContinuousOn v unitSquareClosed →
      (∀ q ∈ unitSquareClosed, |v q| ≤ C_u * Real.exp (-p * mu1 lam beta ε₁ ε₂ * (1 - q.1))) →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.MemFiniteElementSpace k χ →
      |ε₂ * ∫ q in T.subRect (3 * N / 4 + 1) (3 * N / 4 + 2) 0 N,
          (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
        C_st3 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have hB0 : 0 ≤ supNormUnit1D M.b := (abs_nonneg (M.b 0)).trans
    (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
  let Hy : ℝ := max (4 * tau / delta) 2
  have hHy_pos : 0 < Hy := lt_of_lt_of_le two_pos (le_max_right _ _)
  let K_col : ℝ := (k + 1 : ℝ) * (refBasisLinfConst k) ^ 2
  have hKcol_pos : 0 < K_col := by have := refBasisLinfConst_pos k; positivity
  let K_int : ℝ := (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 + 1
  have hKint_pos : 0 < K_int := by have := refBasisLinfConst_pos k; positivity
  let C_st3 : ℝ := supNormUnit1D M.b * (K_int * (9 : ℝ) ^ tau + K_col * (5 : ℝ) ^ tau) * C_u *
    Real.sqrt (tau / p) * Real.sqrt Hy * lam ^ (-(1 / 2 : ℝ))
  refine ⟨C_st3 + 1, by positivity, ?_⟩
  intro N ε₁ ε₂ v χ hε₂ h hv_cont hv_bd T hχ
  have hT : T.IsRegular := isRegular_bakhvalovMesh h
  have hTN : T.N = N := rfl
  have hN8 := h.N_ge_eight; have hN := h.N_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases N_le_mu1_of_params h with ⟨hN1, _, _⟩
  set μ₁ := mu1 lam beta ε₁ ε₂
  have hT_eq : T = bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) μ₁ ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def M N tau p delta lam beta ε₁ ε₂
  have hμ₁_pos : 0 < μ₁ := h.mu1_pos
  have hpμ : 0 < p * μ₁ := mul_pos hp0 hμ₁_pos
  have hε₁_pos : 0 < ε₁ := h.eps1_pos
  have hcos' : ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ)) ≤
      lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) := by
    calc ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))
        = ε₂ * (ε₁ * μ₁) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow hε₁_pos.le hμ₁_pos.le]; ring
      _ ≤ lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) :=
            eps2_mul_rpow_eps1_mu1_le hlam hbeta hε₁_pos hε₂
  have hχ_c1 : T.IsPiecewiseC1 χ := hχ.isPiecewiseC1
  have hdx_E : l2Norm (partialDerivX χ) ≤ ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ :=
    l2Norm_dx_le_inv_sqrt_eps1 hε₁_pos χ
  have hE0 : 0 ≤ energyNorm ε₁ χ := energyNormOn_nonneg _ _ _
  have hN_tau_le_k1 : (N : ℝ) ^ (-tau) ≤ (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) :=
    rpow_le_rpow_of_exponent_le_of_ge_one hN1 (by
      have : (k : ℝ) + 1 ≤ tau := by exact_mod_cast htau
      linarith)
  have hw_cont : ContinuousOn (fun q ↦ piMod T k v q - v q) unitSquareClosed :=
    (piMod_isPiecewiseC1 hT hk v).1.sub hv_cont
  have hcell_st3 : ∀ m ∈ Finset.Ico (3 * N / 4 + 1) (3 * N / 4 + 2), ∀ n ∈ Finset.Ico 0 N,
      l2NormOn (T.rect m n) (fun q ↦ piMod T k v q - v q) ≤
        (K_int * (9 : ℝ) ^ tau + K_col * (5 : ℝ) ^ tau) * C_u * Real.sqrt (tau / p) *
          Real.sqrt Hy * μ₁ ^ (-(1 / 2 : ℝ)) *
          ((N : ℝ) ^ (-tau) * Real.sqrt ((N : ℝ)⁻¹)) := by
    intro m hm n hn
    have hm_eq : m = 3 * N / 4 + 1 := by have := Finset.mem_Ico.mp hm; omega
    subst hm_eq
    have hn' : n < N := (Finset.mem_Ico.mp hn).2
    have hpt : ∀ q ∈ T.rect (3 * N / 4 + 1) n,
        |piMod T k v q - v q| ≤
          (K_int * (9 : ℝ) ^ tau + K_col * (5 : ℝ) ^ tau) * C_u * (N : ℝ) ^ (-tau) := by
      intro q hq
      have hq_sub : q ∈ T.subRect (3 * N / 4 + 1) (3 * N / 4 + 2) 0 N := by
        rw [T.subRect_def, Set.mem_prod]; rw [T.rect_def, Set.mem_prod] at hq
        exact ⟨hq.1, (hT.y_le_y (Nat.zero_le n) (by rw [hTN]; omega)).trans hq.2.1,
          hq.2.2.trans (hT.y_le_y (by omega) (by rw [hTN]))⟩
      have hloc := piMod_eq_on_transition_right hT (by rw [hTN]; exact hN8) hk v
        (by simpa [hTN] using hq_sub)
      simp only [hTN] at hloc
      have hsum_eq : (∑ j ∈ Finset.range N, ∑ t ∈ Finset.range k,
            if j = 0 ∧ t = 0 then 0
            else v (T.x (3 * N / 4 + 1), T.subnodeY k j t) *
              T.hat2D k (3 * N / 4 + 1) 0 j t q) =
          ∑ j ∈ Finset.range N, ∑ t ∈ Finset.range k,
            (if j = 0 ∧ t = 0 then 0 else v (T.x (3 * N / 4 + 1), T.subnodeY k j t)) *
              T.hat2D k (3 * N / 4 + 1) 0 j t q :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
      rw [hloc, hsum_eq, sub_right_comm]
      have hcell_v : ∀ r ∈ T.rect (3 * N / 4 + 1) n,
          |v r| ≤ C_u * (9 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := fun r hr ↦ by
        have hr_sq := hT.rect_subset_unitSquareClosed (by rw [hTN]; omega)
          (by rw [hTN]; exact hn') hr
        have hrx : r.1 ≤ T.x (3 * N / 4 + 2) := by
          rw [T.rect_def, Set.mem_prod] at hr; exact hr.1.2
        refine (hv_bd r hr_sq).trans ?_
        have hexp : Real.exp (-p * μ₁ * (1 - r.1)) ≤ (9 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
          have hmono : -p * μ₁ * (1 - r.1) ≤
              -p * μ₁ * (1 - (bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) μ₁ ε₁).x
                (3 * N / 4 + 2)) := by
            rw [hT_eq] at hrx
            exact mul_le_mul_of_nonpos_left (sub_le_sub_left hrx 1) (by linarith)
          exact (Real.exp_le_exp.mpr hmono).trans (exp_one_sub_x_right_penult_le h)
        exact (mul_le_mul_of_nonneg_left hexp hCu).trans_eq (by ring)
      have hlag_eq : T.lagrangeInterp k v q =
          lagrangeInterp2D k (T.x (3 * N / 4 + 1)) (T.x (3 * N / 4 + 2))
            (T.y n) (T.y (n + 1)) v q := by
        rw [hT.lagrangeInterp_eq_on_rect hk v (by rw [hTN]; omega) (by rw [hTN]; exact hn') hq,
          lagrangeInterp2D_def]
        simp only [rectNode_def, rectBasis_def, mul_assoc]
      have hlag_bd : |T.lagrangeInterp k v q - v q| ≤
          K_int * C_u * (9 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
        rw [hlag_eq]
        have hx_lt : T.x (3 * N / 4 + 1) < T.x (3 * N / 4 + 2) :=
          hT.x_lt_x (lt_add_one (3 * N / 4 + 1)) (by rw [hTN]; omega)
        have hy_lt := hT.y_lt_y (lt_add_one n) (by rw [hTN]; exact hn')
        have hq_rect : q ∈ rectSet (T.x (3 * N / 4 + 1)) (T.x (3 * N / 4 + 2))
            (T.y n) (T.y (n + 1)) := by rwa [← T.rect_eq_rectSet]
        have h1 := abs_lagrangeInterp2D_le hx_lt hy_lt (fun s t ↦ hcell_v _ (by
          rw [T.rect_eq_rectSet]; exact rectNode_mem_rectSet k hx_lt.le hy_lt.le s t)) hq_rect
        have h2 := hcell_v q hq
        refine (abs_sub _ _).trans ?_
        dsimp [K_int]; linarith
      have hcol_bd : |∑ j ∈ Finset.range N, ∑ t ∈ Finset.range k,
          (if j = 0 ∧ t = 0 then 0 else v (T.x (3 * N / 4 + 1), T.subnodeY k j t)) *
            T.hat2D k (3 * N / 4 + 1) 0 j t q| ≤
          K_col * (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) := by
        conv_lhs => rw [← hTN]
        refine abs_col_sum_le_on_rect hT hk (by rw [hTN]; omega) (by rw [hTN]; omega)
          (by rw [hTN]; exact hn') (by positivity) (fun j hj t ht ↦ ?_) hq
        split_ifs
        · rw [abs_zero]; positivity
        · have hx_mem := hT.x_mem_Icc (by rw [hTN]; omega : 3 * N / 4 + 1 ≤ T.N)
          have hy_mem := hT.subnodeY_mem_Icc hj ht.le
          refine (hv_bd _ (mem_unitSquareClosed_iff.mpr
            ⟨hx_mem.1, hx_mem.2, hy_mem.1, hy_mem.2⟩)).trans ?_
          rw [hT_eq]
          exact (mul_le_mul_of_nonneg_left (exp_one_sub_x_right_trans_le h) hCu).trans_eq
            (by ring)
      refine (abs_sub _ _).trans ?_
      linarith
    refine (l2NormOn_rect_le_of_abs_le hT (by rw [hTN]; omega) (by rw [hTN]; exact hn')
      (by positivity) hpt).trans ?_
    have hhx := (hx_right_penult_bounds h).2
    have hhy := (hy_global_bounds h hn').2
    have hsx : Real.sqrt (T.hx (3 * N / 4 + 1)) ≤
        Real.sqrt (tau / p) * μ₁ ^ (-(1 / 2 : ℝ)) := by
      refine (Real.sqrt_le_sqrt hhx).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.rpow_neg hμ₁_pos.le,
        ← Real.sqrt_eq_rpow]
    have hsy : Real.sqrt (T.hy n) ≤ Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹) :=
      (Real.sqrt_le_sqrt hhy).trans_eq (Real.sqrt_mul hHy_pos.le _)
    have hxy := mul_le_mul hsx hsy (Real.sqrt_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right hxy (by positivity)).trans_eq (by ring)
  have hint := abs_setIntegral_subRect_le_of_cell_l2 hT hb hw_cont hχ_c1
    (i₁ := 3 * N / 4 + 1) (i₂ := 3 * N / 4 + 2) (j₁ := 0) (j₂ := N)
    (by omega) (by rw [hTN]; omega) (Nat.zero_le _) (by rw [hTN]) (by positivity) hcell_st3
  rw [show (3 * N / 4 + 2 - (3 * N / 4 + 1) : ℕ) = 1 by omega, Nat.sub_zero, Nat.cast_one,
    one_mul] at hint
  have hN_cancel : Real.sqrt ((N : ℝ)⁻¹) * Real.sqrt (N : ℝ) = 1 := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hNpos.le), inv_mul_cancel₀ hNpos.ne', Real.sqrt_one]
  rw [abs_mul, abs_of_pos hε₂]
  have hStrip3 : ε₂ * |∫ q in T.subRect (3 * N / 4 + 1) (3 * N / 4 + 2) 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
      C_st3 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
    calc ε₂ * |∫ q in T.subRect (3 * N / 4 + 1) (3 * N / 4 + 2) 0 N,
            (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q|
        ≤ ε₂ * (supNormUnit1D M.b *
            ((K_int * (9 : ℝ) ^ tau + K_col * (5 : ℝ) ^ tau) * C_u * Real.sqrt (tau / p) *
              Real.sqrt Hy * μ₁ ^ (-(1 / 2 : ℝ)) * ((N : ℝ) ^ (-tau) * Real.sqrt ((N : ℝ)⁻¹))) *
            Real.sqrt (N : ℝ) * (ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ)) :=
          mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_left hdx_E (by positivity)))
            hε₂.le
      _ = (supNormUnit1D M.b * (K_int * (9 : ℝ) ^ tau + K_col * (5 : ℝ) ^ tau) * C_u *
            Real.sqrt (tau / p) * Real.sqrt Hy) *
          (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))) *
          (Real.sqrt ((N : ℝ)⁻¹) * Real.sqrt (N : ℝ)) * (N : ℝ) ^ (-tau) * energyNorm ε₁ χ := by
          ring
      _ ≤ (supNormUnit1D M.b * (K_int * (9 : ℝ) ^ tau + K_col * (5 : ℝ) ^ tau) * C_u *
            Real.sqrt (tau / p) * Real.sqrt Hy) *
          (lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ)) * 1 *
          (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
          rw [hN_cancel]
          exact mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcos' (by positivity)) zero_le_one)
            hN_tau_le_k1 (by positivity) (by positivity)) hE0
      _ = C_st3 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
          dsimp [C_st3]; ring
  have h1_nonneg : 0 ≤ ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) *
      energyNorm ε₁ χ := mul_nonneg (by positivity) hE0
  linarith

/-- Shared convection bound on the right transition strips `[x_{3N/4}, x_{3N/4+1}] × [0, 1]` and
`[x_{3N/4+1}, x_{3N/4+2}] × [0, 1]` for any `v` continuous on `[0, 1]²` satisfying
`|v(x, y)| ≤ C_u exp(-p μ₁ (1 - x))` (used for `E₁₁` in Lemma 10 and `E₃₂, E₃₃` in Lemma 11). -/
theorem convection_transition_strips_le (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta C_u : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C_tr > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {v χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContinuousOn v unitSquareClosed →
      (∀ q ∈ unitSquareClosed, |v q| ≤ C_u * Real.exp (-p * mu1 lam beta ε₁ ε₂ * (1 - q.1))) →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.MemFiniteElementSpace k χ →
      |ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
          (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| +
      |ε₂ * ∫ q in T.subRect (3 * N / 4 + 1) (3 * N / 4 + 2) 0 N,
          (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
        C_tr * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
  obtain ⟨C₂, hC₂, h₂⟩ :=
    convection_strip2_le M k tau p delta lam beta C_u hb hk htau hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C₃, hC₃, h₃⟩ :=
    convection_strip3_le M k tau p delta lam beta C_u hb hk htau hp0 hdelta hlam hlb hbeta hCu
  exact ⟨C₂ + C₃, add_pos hC₂ hC₃, fun hε₂ h hv_cont hv_bd hχ ↦ by
    linarith [h₂ hε₂ h hv_cont hv_bd hχ, h₃ hε₂ h hv_cont hv_bd hχ]⟩

end SharedHelpers


end Papers.arxiv_2011_12718
end
