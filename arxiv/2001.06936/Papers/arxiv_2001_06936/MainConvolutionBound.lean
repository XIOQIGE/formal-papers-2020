module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06936.AnalyticInterpolation
public import Papers.arxiv_2001_06936.PoolTwistedConv

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Theorem 3 and Vertical-$L^2$ Convolution Bounds on $\mathbb{H}^n$

This module establishes the vertical Fourier transform identity for right convolution by
graph-supported measures on $\mathbb{H}^n$, proves **Theorem 3** of Pablo Rocha,
*"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`)—namely $L^{(2n+2)/(2n+1)}(\mathbb{H}^n) \to L^{2n+2}(\mathbb{H}^n)$
boundedness of $T_{\mu_A}$ whenever $A$ is symmetric and $\det(2A \pm J) \ne 0$—together with
its `IsLpImproving` and `bestVertex` corollaries, and derives the universal Pool vertical-$L^2$
off-diagonal point $\bigl(\frac{n+1}{n+2}, \frac{1}{n+2}\bigr) \in E_{\nu_0}$ for Remark 7.

## Main declarations

- `Papers.arxiv_2001_06936.det_two_smul_neg_add_symplecticJ`.
- `Papers.arxiv_2001_06936.verticalFourier_rightConv_muA_eq`,
  `Papers.arxiv_2001_06936.verticalFourier_rightConv_nuZero_eq`.
- `Papers.arxiv_2001_06936.hasLpBoundWith_muA`,
  `Papers.arxiv_2001_06936.hasLpBoundedness_muA`,
  `Papers.arxiv_2001_06936.isLpImproving_muA`,
  `Papers.arxiv_2001_06936.bestVertex_mem_typeSet_nuZero`.
- `Papers.arxiv_2001_06936.pool_midVertex_mem_typeSet_nuZero`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 3 (`L248–L297`): Theorem 3 and vertical Fourier twisted-convolution identity.
  - Section 3 (`L382–L384`): vertical-$L^2$ Pool interpolation step for Remark 7.

## Implementation notes

- At `main.tex` `L285–L288`, the displayed formula writes $e_{\lambda A}$ where the inverse group
  translation $(x, t) \cdot (y, \varphi(y))^{-1} = (x - y, t - \varphi(y) - \langle x, y\rangle)$
  gives $e_{-\lambda A} = \mathrm{quadExp}(\lambda \cdot (-A))$; since $A$ is symmetric and
  $\det(2(-A) + J) = \det(2A - J) = \det(2A + J)$, the resulting $L^2$ multiplier bound is
  unaffected.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

section VerticalL2Bounds

variable {n : ℕ}

/-- Determinant invariance under $A \mapsto -A$ for real symmetric matrices:
$\det(2(-A) + J) = \det(2A + J)$. -/
theorem det_two_smul_neg_add_symplecticJ
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm) :
    ((2 : ℝ) • (-A) + symplecticJ n).det = ((2 : ℝ) • A + symplecticJ n).det := by
  have hneg : (2 : ℝ) • (-A) + symplecticJ n = -((2 : ℝ) • A - symplecticJ n) := by
    ext i j; simp; ring
  rw [hneg, Matrix.det_neg, Fintype.card_fin, pow_mul, neg_one_sq, one_pow, one_mul]
  exact det_sub_symplecticJ_eq_det_add_symplecticJ (Matrix.IsSymm.smul hA 2)

private lemma exists_hBox_subset (C : Set (HeisenbergGroup n)) (hC : IsCompact C) :
    ∃ N : ℕ, C ⊆ hBox n N := by
  obtain ⟨Rx, hRx⟩ := (hC.image HeisenbergGroup.continuous_x).isBounded.subset_closedBall 0
  obtain ⟨Rt, hRt⟩ := (hC.image HeisenbergGroup.continuous_t).isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge (max Rx Rt)
  refine ⟨N, fun x hx ↦ ?_⟩
  have h1 : ‖x.x‖ ≤ Rx := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hRx ⟨x, hx, rfl⟩
  have h2 : |x.t| ≤ Rt := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hRt ⟨x, hx, rfl⟩
  exact mem_hBox_iff.mpr
    ⟨h1.trans ((le_max_left _ _).trans hN), h2.trans ((le_max_right _ _).trans hN)⟩

private lemma measurable_verticalFourier_of_measurable {f : HeisenbergGroup n → ℂ}
    (hf : Measurable f) (lam : ℝ) : Measurable (verticalFourier f lam) := by
  have hk : StronglyMeasurable (Function.uncurry fun
      (x : EuclideanSpace ℝ (Fin (2 * n))) (t : ℝ) ↦
      f ⟨x, t⟩ * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))) :=
    ((hf.comp (HeisenbergGroup.continuous_mk.measurable.comp
      (measurable_fst.prodMk measurable_snd))).mul (Continuous.measurable (by fun_prop))
      ).stronglyMeasurable
  rw [show verticalFourier f lam = fun x ↦
      ∫ t : ℝ, f ⟨x, t⟩ * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) from
    funext (verticalFourier_def f lam)]
  exact (hk.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

private lemma verticalFourier_compact_integrable_memLp
    (u : SimpleFunc (HeisenbergGroup n) ℂ) {C : Set (HeisenbergGroup n)} (hC : IsCompact C)
    (hsupp : ∀ p, p ∉ C → u p = 0) (lam : ℝ) :
    Integrable (verticalFourier u lam) volume ∧ MemLp (verticalFourier u lam) 2 volume := by
  obtain ⟨N, hCN⟩ := exists_hBox_subset C hC
  let B : ℝ := (u.range.sup fun c ↦ ‖c‖₊ : ℝ≥0)
  have hu_bnd : ∀ p, ‖u p‖ ≤ B := simpleFunc_norm_le_sup u
  have hu_supp : ∀ p, p ∉ hBox n N → u p = 0 := fun p hp ↦ hsupp p fun h ↦ hp (hCN h)
  have hvf_meas : Measurable (verticalFourier u lam) :=
    measurable_verticalFourier_of_measurable u.measurable lam
  let Kx : Set (EuclideanSpace ℝ (Fin (2 * n))) := Metric.closedBall 0 (N : ℝ)
  have hvan_x : ∀ x ∉ Kx, verticalFourier u lam x = 0 := fun x hx ↦ by
    have hx_gt : (N : ℝ) < ‖x‖ := by
      simpa [Kx, Metric.mem_closedBall, dist_zero_right] using hx
    rw [verticalFourier_def]
    simp_rw [show ∀ t : ℝ, u ⟨x, t⟩ = 0 from fun t ↦
      hu_supp ⟨x, t⟩ fun h ↦ hx_gt.not_ge (mem_hBox_iff.mp h).1, zero_mul, integral_zero]
  have hbnd_x : ∀ x, ‖verticalFourier u lam x‖ ≤ 2 * (N : ℝ) * B := fun x ↦ by
    rw [verticalFourier_def]
    have hint_t : Integrable (fun t : ℝ ↦
        u ⟨x, t⟩ * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))) volume :=
      integrable_Icc_of_bound (R := (N : ℝ)) (B := B)
        ((u.measurable.comp (HeisenbergGroup.continuous_mk.measurable.comp
          (measurable_const.prodMk measurable_id))).mul
          (Continuous.measurable (by fun_prop))).stronglyMeasurable
        (fun t _ ↦ by
          rw [norm_mul, Complex.norm_exp, show (-Complex.I * (lam : ℂ) * (t : ℂ)).re = 0 by simp,
            Real.exp_zero, mul_one]
          exact hu_bnd _)
        (fun t ht ↦ by
          rw [hu_supp ⟨x, t⟩ fun h ↦ ht.not_ge (mem_hBox_iff.mp h).2, zero_mul])
    calc ‖∫ t : ℝ, u ⟨x, t⟩ * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))‖
        ≤ ∫ t : ℝ, ‖u ⟨x, t⟩ * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t in Set.Icc (-(N : ℝ)) N,
            ‖u ⟨x, t⟩ * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))‖ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            rw [hu_supp ⟨x, t⟩ fun h ↦ ht (abs_le.mp (mem_hBox_iff.mp h).2), zero_mul,
              norm_zero]).symm
      _ ≤ ∫ _ in Set.Icc (-(N : ℝ)) N, B :=
          setIntegral_mono_on hint_t.norm.integrableOn
            (integrableOn_const (μ := volume) isCompact_Icc.measure_lt_top.ne)
            measurableSet_Icc fun t _ ↦ by
              rw [norm_mul, Complex.norm_exp, show (-Complex.I * (lam : ℂ) * (t : ℂ)).re = 0 by
                simp, Real.exp_zero, mul_one]
              exact hu_bnd _
      _ = 2 * (N : ℝ) * B := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith : 0 ≤ (N : ℝ) - -(N : ℝ))]
          ring
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))).restrict Kx) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have h_int_on : IntegrableOn (verticalFourier u lam) Kx volume :=
    Integrable.of_bound hvf_meas.aestronglyMeasurable.restrict (2 * (N : ℝ) * B)
      (ae_of_all _ fun x ↦ hbnd_x x)
  have hint : Integrable (verticalFourier u lam) volume :=
    h_int_on.integrable_of_forall_notMem_eq_zero hvan_x
  have hmem : MemLp (verticalFourier u lam) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hvf_meas.aestronglyMeasurable).mpr
      ((hint.norm.const_mul (2 * (N : ℝ) * B)).mono'
        (hvf_meas.norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right (hbnd_x x) (norm_nonneg _)))
  exact ⟨hint, hmem⟩

private lemma integrable_rightConv_weighted_prod
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {w : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hw_m : Measurable w)
    (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∀ y, w y ≤ 1)
    {u : HeisenbergGroup n → ℂ} (hu_m : Measurable u) {N : ℕ}
    (hu_supp : ∀ p, p ∉ hBox n N → u p = 0)
    {B : ℝ} (hu_bnd : ∀ p, ‖u p‖ ≤ B)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    Integrable (Function.uncurry fun (t : ℝ) (y : EuclideanSpace ℝ (Fin (2 * n))) ↦
      (w y : ℂ) * u (⟨x, t⟩ * (graphMap A y)⁻¹) *
        Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))) (volume.prod volume) := by
  let K : Set (EuclideanSpace ℝ (Fin (2 * n))) := Metric.closedBall 0 (‖x‖ + N)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hq_cont : Continuous fun y : EuclideanSpace ℝ (Fin (2 * n)) ↦
      |quadForm A y| + |symplecticForm n x y| :=
    ((contDiff_quadForm (m := 0) A).continuous.abs).add
      (((continuous_symplecticForm n).comp (continuous_const.prodMk continuous_id)).abs)
  obtain ⟨M₀, hM₀⟩ := (hK.image hq_cont).bddAbove
  let M : ℝ := max 0 M₀
  let R : ℝ := N + M
  have hR : 0 ≤ R := by positivity
  let S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * n))) := Set.Icc (-R) R ×ˢ K
  have hS_fin : (volume.prod volume) S ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne hK.measure_lt_top.ne
  let H : ℝ × EuclideanSpace ℝ (Fin (2 * n)) → ℂ := Function.uncurry fun t y ↦
    (w y : ℂ) * u (⟨x, t⟩ * (graphMap A y)⁻¹) * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))
  have hH_meas : Measurable H := by
    have hmul : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin (2 * n)) ↦
        ⟨x, p.1⟩ * (graphMap A p.2)⁻¹ :=
      (HeisenbergGroup.continuous_mk.measurable.comp (measurable_const.prodMk measurable_fst)).mul
        (((continuous_graphMap A).measurable.comp measurable_snd).inv)
    exact ((hw_m.complex_ofReal.comp measurable_snd).mul (hu_m.comp hmul)).mul
      (Continuous.measurable (by fun_prop))
  have hH_supp : ∀ p, p ∉ S → H p = 0 := by
    rintro ⟨t, y⟩ hp
    by_cases hy : y ∈ K
    · have ht : t ∉ Set.Icc (-R) R := fun h ↦ hp ⟨h, hy⟩
      have hgt : R < |t| := not_le.mp fun hle ↦ ht (abs_le.mp hle)
      have hmy : |quadForm A y| + |symplecticForm n x y| ≤ M :=
        (hM₀ ⟨y, hy, rfl⟩).trans (le_max_right _ _)
      have h_t_gt : (N : ℝ) < |(⟨x, t⟩ * (graphMap A y)⁻¹).t| := by
        simp only [HeisenbergGroup.mul_t, HeisenbergGroup.inv_x, HeisenbergGroup.inv_t,
          graphMap_x, graphMap_t, symplecticForm_neg_right]
        have htri : |t| ≤ |t + -quadForm A y + -symplecticForm n x y| +
            |quadForm A y| + |symplecticForm n x y| := by
          have h1 := abs_sub_abs_le_abs_sub t (quadForm A y + symplecticForm n x y)
          have h2 := abs_add_le (quadForm A y) (symplecticForm n x y)
          have heq : t - (quadForm A y + symplecticForm n x y) =
              t + -quadForm A y + -symplecticForm n x y := by ring
          rw [heq] at h1
          linarith
        linarith
      simp only [H, Function.uncurry_apply_pair,
        hu_supp _ fun h ↦ h_t_gt.not_ge (mem_hBox_iff.mp h).2, mul_zero, zero_mul]
    · have hy_gt : ‖x‖ + N < ‖y‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
      have h_x_gt : (N : ℝ) < ‖(⟨x, t⟩ * (graphMap A y)⁻¹).x‖ := by
        simp only [HeisenbergGroup.mul_x, HeisenbergGroup.inv_x, graphMap_x]
        have hsub : ‖y‖ - ‖x‖ ≤ ‖x + -y‖ := by
          have := norm_sub_le (x + -y) x
          rw [show x + -y - x = -y by abel, norm_neg] at this
          linarith
        linarith
      simp only [H, Function.uncurry_apply_pair,
        hu_supp _ fun h ↦ h_x_gt.not_ge (mem_hBox_iff.mp h).1, mul_zero, zero_mul]
  have hH_bnd : ∀ p, ‖H p‖ ≤ B := fun ⟨t, y⟩ ↦ by
    dsimp only [H, Function.uncurry_apply_pair]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 y),
      Complex.norm_exp, show (-Complex.I * (lam : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero,
      mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw1 y)).trans (hu_bnd _)
  have : IsFiniteMeasure ((volume.prod volume).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin.lt_top⟩
  have h_on : IntegrableOn H S (volume.prod volume) :=
    Integrable.of_bound hH_meas.aestronglyMeasurable.restrict B (ae_of_all _ hH_bnd)
  exact h_on.integrable_of_forall_notMem_eq_zero hH_supp

private lemma verticalFourier_rightConv_weighted_eq
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {w : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hw_m : Measurable w)
    (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∀ y, w y ≤ 1)
    (u : SimpleFunc (HeisenbergGroup n) ℂ) {C : Set (HeisenbergGroup n)} (hC : IsCompact C)
    (hsupp : ∀ p, p ∉ C → u p = 0) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    let μ : Measure (HeisenbergGroup n) :=
      Measure.map (graphMap A) (volume.withDensity fun y ↦ ENNReal.ofReal (w y))
    verticalFourier (rightConv μ u) lam x =
      twistedConv lam (verticalFourier u lam)
        (fun y ↦ (w y : ℂ) * quadExp (lam • (-A)) y) x := by
  intro μ
  obtain ⟨N, hCN⟩ := exists_hBox_subset C hC
  have hu_supp : ∀ p, p ∉ hBox n N → u p = 0 := fun p hp ↦ hsupp p fun h ↦ hp (hCN h)
  have hH_int := integrable_rightConv_weighted_prod A hw_m hw0 hw1 u.measurable hu_supp
    (simpleFunc_norm_le_sup u) lam x
  have hrc_eq (t : ℝ) : rightConv μ u ⟨x, t⟩ =
      ∫ y : EuclideanSpace ℝ (Fin (2 * n)), (w y : ℂ) * u (⟨x, t⟩ * (graphMap A y)⁻¹) := by
    rw [rightConv_def]
    have hm1 : Measurable fun q : HeisenbergGroup n ↦ u (⟨x, t⟩ * q⁻¹) :=
      u.measurable.comp ((measurable_const (a := (⟨x, t⟩ : HeisenbergGroup n))).mul measurable_inv)
    rw [integral_map (continuous_graphMap A).measurable.aemeasurable hm1.aestronglyMeasurable]
    have hwd : ∀ᵐ y ∂volume, ENNReal.ofReal (w y) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) hwd]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw0 y), Complex.real_smul]
  rw [verticalFourier_def]
  calc ∫ t : ℝ, rightConv μ u ⟨x, t⟩ * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))
      = ∫ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin (2 * n)),
          (w y : ℂ) * u (⟨x, t⟩ * (graphMap A y)⁻¹) *
            Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) :=
        integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [hrc_eq t, ← integral_mul_const])
    _ = ∫ y : EuclideanSpace ℝ (Fin (2 * n)), ∫ t : ℝ,
          (w y : ℂ) * u (⟨x, t⟩ * (graphMap A y)⁻¹) *
            Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) :=
        integral_integral_swap hH_int
    _ = twistedConv lam (verticalFourier u lam)
          (fun y ↦ (w y : ℂ) * quadExp (lam • (-A)) y) x := by
        rw [twistedConv_def]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        let shift : ℝ := quadForm A y + symplecticForm n x y
        have hmul (t : ℝ) : ⟨x, t⟩ * (graphMap A y)⁻¹ = ⟨x - y, t - shift⟩ := by
          ext
          · simp [sub_eq_add_neg]
          · simp [HeisenbergGroup.mul_t, HeisenbergGroup.inv_x, HeisenbergGroup.inv_t,
              graphMap_x, graphMap_t, symplecticForm_neg_right, shift]; ring
        have hinner :
            (∫ t : ℝ, (w y : ℂ) * u (⟨x, t⟩ * (graphMap A y)⁻¹) *
              Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))) =
            ∫ s : ℝ, (w y : ℂ) * u ⟨x - y, s⟩ *
              Complex.exp (-Complex.I * (lam : ℂ) * ((s + shift : ℝ) : ℂ)) := by
          simp_rw [hmul]
          rw [← integral_add_right_eq_self _ shift]
          refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
          simp only [add_sub_cancel_right]
        dsimp only
        rw [hinner, verticalFourier_def, ← integral_mul_const, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        have hexp :
            Complex.exp (-Complex.I * (lam : ℂ) * ((s + shift : ℝ) : ℂ)) =
              Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ)) * quadExp (lam • (-A)) y *
                Complex.exp (-Complex.I * (lam : ℂ) * (symplecticForm n x y : ℂ)) := by
          rw [quadExp_def, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          simp only [quadForm_def, Matrix.smul_mulVec, Matrix.neg_mulVec, dotProduct_smul,
            dotProduct_neg, smul_eq_mul, shift]
          push_cast
          ring
        dsimp only
        rw [hexp]
        ring

/-- Vertical Fourier identity for `rightConv (muA A) u` on compactly supported simple
functions `u`: `(u * μ_A)^λ = u^λ ×_λ e_{-λA}`. -/
theorem verticalFourier_rightConv_muA_eq
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (u : SimpleFunc (HeisenbergGroup n) ℂ) {C : Set (HeisenbergGroup n)} (hC : IsCompact C)
    (hsupp : ∀ p, p ∉ C → u p = 0) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    verticalFourier (rightConv (muA A) u) lam x =
      twistedConv lam (verticalFourier u lam) (quadExp (lam • (-A))) x := by
  have hmu : muA A =
      Measure.map (graphMap A) (volume.withDensity fun _ ↦ ENNReal.ofReal (1 : ℝ)) := by
    rw [muA_def, show (fun _ : EuclideanSpace ℝ (Fin (2 * n)) ↦ ENNReal.ofReal (1 : ℝ)) = 1 from
      by ext; simp, withDensity_one]
  simpa only [hmu, Complex.ofReal_one, one_mul] using
    verticalFourier_rightConv_weighted_eq A measurable_const (fun _ ↦ zero_le_one)
      (fun _ ↦ le_rfl) u hC hsupp lam x

/-- Vertical Fourier identity for `rightConv (nuGamma A η 0) u` on compactly supported simple
functions `u`: `(u * ν_0)^λ = u^λ ×_λ (η · e_{-λA})`. -/
theorem verticalFourier_rightConv_nuZero_eq
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    (u : SimpleFunc (HeisenbergGroup n) ℂ) {C : Set (HeisenbergGroup n)} (hC : IsCompact C)
    (hsupp : ∀ p, p ∉ C → u p = 0) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    verticalFourier (rightConv (nuGamma A η 0) u) lam x =
      twistedConv lam (verticalFourier u lam)
        (fun y ↦ (η y : ℂ) * quadExp (lam • (-A)) y) x := by
  have hnu : nuGamma A η 0 =
      Measure.map (graphMap A) (volume.withDensity fun y ↦ ENNReal.ofReal (η y)) := by
    rw [nuGamma_def]; simp
  simpa only [hnu] using
    verticalFourier_rightConv_weighted_eq A hη.measurable hη.nonneg hη.le_one u hC hsupp lam x

private lemma lintegral_enorm_sq_le_of_eLpNorm_le {E : Type*} [MeasureSpace E]
    {f g : E → ℂ} (hf : Measurable f) (hg : Measurable g) {c : ℝ} (hc : 0 ≤ c)
    (hle : eLpNorm f 2 volume ≤ ENNReal.ofReal c * eLpNorm g 2 volume) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := by
  have hpow := ENNReal.rpow_le_rpow hle zero_le_two
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg hc zero_le_two] at hpow
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one] at hpow
  exact_mod_cast hpow

private lemma eLpNorm_verticalFourier_rightConv_muA_sq
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0)
    (u : SimpleFunc (HeisenbergGroup n) ℂ) {C : Set (HeisenbergGroup n)} (hC : IsCompact C)
    (hsupp : ∀ p, p ∉ C → u p = 0) {lam : ℝ} (hlam : lam ≠ 0) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
        ‖verticalFourier (rightConv (muA A) u) lam x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal
          ((((2 * Real.pi) ^ (n : ℝ) * |((2 : ℝ) • A + symplecticJ n).det| ^ (-(1 / 2 : ℝ))) *
            |lam| ^ (-(n : ℝ))) ^ 2) *
        ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ‖verticalFourier u lam x‖ₑ ^ (2 : ℝ) := by
  obtain ⟨hint, hmem⟩ := verticalFourier_compact_integrable_memLp u hC hsupp lam
  have h2smul : (2 : ℕ) • (-A) = (2 : ℝ) • (-A) := by ext i j; simp [two_smul]; ring
  have hdet_neg : (2 • (-A) + symplecticJ n).det ≠ 0 := by
    rwa [h2smul, det_two_smul_neg_add_symplecticJ hA]
  have heq_f : verticalFourier (rightConv (muA A) u) lam =
      twistedConv lam (verticalFourier u lam) (quadExp (lam • (-A))) :=
    funext (verticalFourier_rightConv_muA_eq A u hC hsupp lam)
  have h_eq := eLpNorm_twistedConv_quadExp_two hlam hA.neg hdet_neg hint hmem
  rw [← heq_f, h2smul, det_two_smul_neg_add_symplecticJ hA] at h_eq
  have hm_lhs : Measurable (verticalFourier (rightConv (muA A) u) lam) :=
    measurable_verticalFourier_of_measurable (measurable_rightConv u.measurable) lam
  have hm_rhs : Measurable (verticalFourier u lam) :=
    measurable_verticalFourier_of_measurable u.measurable lam
  have hle : eLpNorm (verticalFourier (rightConv (muA A) u) lam) 2 volume ≤
      ENNReal.ofReal (((2 * Real.pi) ^ (n : ℝ) *
        |((2 : ℝ) • A + symplecticJ n).det| ^ (-(1 / 2 : ℝ))) * |lam| ^ (-(n : ℝ))) *
        eLpNorm (verticalFourier u lam) 2 volume := by
    refine h_eq.le.trans_eq ?_; congr 2; ring
  exact lintegral_enorm_sq_le_of_eLpNorm_le hm_lhs hm_rhs (by positivity) hle

private lemma eLpNorm_verticalFourier_rightConv_nuZero_sq
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    (u : SimpleFunc (HeisenbergGroup n) ℂ) {C : Set (HeisenbergGroup n)} (hC : IsCompact C)
    (hsupp : ∀ p, p ∉ C → u p = 0) {lam : ℝ} (hlam : lam ≠ 0) :
    let B₂ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 2
    let K := Real.pi ^ ((n : ℝ) / 2) * Real.sqrt ((volume : Measure _) B₂).toReal
    ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
        ‖verticalFourier (rightConv (nuGamma A η 0) u) lam x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((K * |lam| ^ (-((n : ℝ) / 2))) ^ 2) *
        ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ‖verticalFourier u lam x‖ₑ ^ (2 : ℝ) := by
  intro B₂ K
  have : IsFiniteMeasure (nuGamma A η 0) := isFiniteMeasure_nuZero n A hη
  obtain ⟨hint, hmem⟩ := verticalFourier_compact_integrable_memLp u hC hsupp lam
  let g : EuclideanSpace ℝ (Fin (2 * n)) → ℂ := fun y ↦ (η y : ℂ) * quadExp (lam • (-A)) y
  have hg_cont : Continuous (quadExp (lam • (-A))) := by
    rw [show quadExp (lam • (-A)) = fun y ↦
        Complex.exp (Complex.I * (quadForm (lam • (-A)) y : ℂ)) from
      funext (quadExp_def (lam • (-A)))]
    exact Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (contDiff_quadForm (m := 0) _).continuous))
  have hg_meas : Measurable g := hη.measurable.complex_ofReal.mul hg_cont.measurable
  have hg_bnd : ∀ y, ‖g y‖ ≤ 1 := fun y ↦ by
    dsimp [g]; rw [norm_mul, norm_quadExp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hη.nonneg y)]
    exact hη.le_one y
  have hg_supp : ∀ y ∉ B₂, g y = 0 := fun y hy ↦ by
    have hgt : 2 ≤ ‖y‖ := by
      have := not_le.mp (by simpa [B₂, Metric.mem_closedBall, dist_zero_right] using hy)
      exact this.le
    simp [g, hη.eq_zero_of_two_le_norm hgt]
  have hB₂_lt : (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) B₂ < ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))).restrict B₂) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB₂_lt⟩
  have hg_on : IntegrableOn g B₂ volume :=
    Integrable.of_bound hg_meas.aestronglyMeasurable.restrict 1 (ae_of_all _ hg_bnd)
  have hg_int : Integrable g volume := hg_on.integrable_of_forall_notMem_eq_zero hg_supp
  have hg_mem : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).mpr
      ((hg_int.norm.const_mul 1).mono' (hg_meas.norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), one_mul, sq]
          exact mul_le_of_le_one_left (norm_nonneg _) (hg_bnd y)))
  have hg_l2_le : eLpNorm g 2 volume ≤
      ENNReal.ofReal (Real.sqrt ((volume : Measure _) B₂).toReal) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg_meas.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have hle_ind : ∀ y, ‖g y‖ₑ ^ (2 : ℝ) ≤ B₂.indicator 1 y := fun y ↦ by
      by_cases hy : y ∈ B₂
      · rw [Set.indicator_of_mem hy, Pi.one_apply, ← ofReal_norm]
        refine ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr (hg_bnd y)) zero_le_two
      · rw [hg_supp y hy, Set.indicator_of_notMem hy, eNorm_zero,
          ENNReal.zero_rpow_of_pos two_pos]
    have hlint : ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ≤ volume B₂ :=
      (lintegral_mono hle_ind).trans_eq (lintegral_indicator_one measurableSet_closedBall)
    rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hB₂_lt.ne]
    exact ENNReal.rpow_le_rpow hlint (by positivity)
  have heq_f : verticalFourier (rightConv (nuGamma A η 0) u) lam =
      twistedConv lam (verticalFourier u lam) g :=
    funext (verticalFourier_rightConv_nuZero_eq A hη u hC hsupp lam)
  have hpool := eLpNorm_twistedConv_two_le hlam hint hmem hg_int hg_mem
  rw [← heq_f] at hpool
  have hle : eLpNorm (verticalFourier (rightConv (nuGamma A η 0) u) lam) 2 volume ≤
      ENNReal.ofReal (K * |lam| ^ (-((n : ℝ) / 2))) *
        eLpNorm (verticalFourier u lam) 2 volume := by
    calc eLpNorm (verticalFourier (rightConv (nuGamma A η 0) u) lam) 2 volume
        ≤ ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * |lam| ^ (-(n : ℝ) / 2)) *
            eLpNorm (verticalFourier u lam) 2 volume * eLpNorm g 2 volume := hpool
      _ ≤ ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * |lam| ^ (-(n : ℝ) / 2)) *
            eLpNorm (verticalFourier u lam) 2 volume *
            ENNReal.ofReal (Real.sqrt ((volume : Measure _) B₂).toReal) :=
          mul_le_mul_of_nonneg_left hg_l2_le zero_le
      _ = ENNReal.ofReal (K * |lam| ^ (-((n : ℝ) / 2))) *
            eLpNorm (verticalFourier u lam) 2 volume := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp [K]; ring_nf
  exact lintegral_enorm_sq_le_of_eLpNorm_le
    (measurable_verticalFourier_of_measurable (measurable_rightConv u.measurable) lam)
    (measurable_verticalFourier_of_measurable u.measurable lam) (by positivity) hle

end VerticalL2Bounds

section Theorem3AndPool

variable {n : ℕ}

/-- **Theorem 3** (quantitative form): if $A$ is real symmetric with $\det(2A \pm J) \ne 0$,
there exists $C \ge 0$ such that $\|f * \mu_A\|_{L^{2n+2}} \le C \|f\|_{L^{(2n+2)/(2n+1)}}$. -/
theorem hasLpBoundWith_muA {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0) :
    ∃ C : ℝ≥0, HasLpBoundWith n (muA A)
      (ENNReal.ofReal ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)))
      (ENNReal.ofReal (2 * (n : ℝ) + 2)) C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (EuclideanSpace ℝ (Fin (2 * 0))) :=
      ⟨fun a b ↦ by ext i; exact Fin.elim0 i⟩
    have hlt : (volume : Measure (EuclideanSpace ℝ (Fin (2 * 0)))) Set.univ < ⊤ := by
      have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin (2 * 0)))) = Metric.closedBall 0 1 := by
        ext x; simp [Subsingleton.elim x 0]
      rw [huniv]
      exact (isCompact_closedBall _ _).measure_lt_top
    let C₀ : ℝ≥0 := ((volume : Measure (EuclideanSpace ℝ (Fin (2 * 0)))) Set.univ).toNNReal
    refine ⟨C₀, hasLpBoundWith_iff.mpr fun f hf _ ↦ ?_⟩
    have hpt (p : HeisenbergGroup 0) : rightConv (muA A) f p = (C₀ : ℝ) • f p := by
      rw [rightConv_def, muA_def]
      rw [integral_map (f := fun q : HeisenbergGroup 0 ↦ f (p * q⁻¹))
        (continuous_graphMap A).measurable.aemeasurable
        (hf.comp ((measurable_const (a := p)).mul measurable_inv)).aestronglyMeasurable]
      have hconst (y : EuclideanSpace ℝ (Fin (2 * 0))) : f (p * (graphMap A y)⁻¹) = f p := by
        have hy : y = 0 := Subsingleton.elim y 0
        have hg : graphMap A y = 1 := by
          ext
          · simp [hy]
          · simp [hy, quadForm_zero]
        rw [hg, inv_one, mul_one]
      simp_rw [hconst, integral_const, Measure.real_def]
      rfl
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, ENNReal.ofReal_ofNat]
    rw [show rightConv (muA A) f = (C₀ : ℝ) • f from funext hpt, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact hasLpBoundWith_rightConv_of_verticalL2_concrete A le_rfl hn_pos (by positivity)
      (fun u C hC hsupp lam hlam ↦
        eLpNorm_verticalFourier_rightConv_muA_sq hA hdet u hC hsupp hlam)

/-- **Theorem 3** (`main.tex` L248–L249): if $A$ is a $2n \times 2n$ real symmetric matrix with
$\det(2A \pm J) \ne 0$, then $T_{\mu_A}$ is bounded from $L^{\frac{2n+2}{2n+1}}(\mathbb{H}^n)$
to $L^{2n+2}(\mathbb{H}^n)$. -/
theorem hasLpBoundedness_muA {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0) :
    HasLpBoundedness n (muA A) (ENNReal.ofReal ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)))
      (ENNReal.ofReal (2 * (n : ℝ) + 2)) :=
  (hasLpBoundWith_muA hA hdet).elim fun _ hC ↦ hC.hasLpBoundedness

/-- For $1 \le n$, if $A$ is symmetric with $\det(2A \pm J) \ne 0$, then $\mu_A$ is
$L^p$-improving. -/
theorem isLpImproving_muA (hn : 1 ≤ n) {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0) :
    IsLpImproving n (muA A) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [isLpImproving_iff]
  refine ⟨ENNReal.ofReal ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)),
    ENNReal.ofReal (2 * (n : ℝ) + 2), ?_, ?_, ENNReal.ofReal_lt_top,
    hasLpBoundedness_muA hA hdet⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr (by linarith))
  · refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- Optimal vertex membership (`bestVertex n ∈ E_{ν_0}`) under $\det(2A \pm J) \ne 0$. -/
theorem bestVertex_mem_typeSet_nuZero (hn : 1 ≤ n)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : ((2 : ℝ) • A + symplecticJ n).det ≠ 0)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    bestVertex n ∈ typeSet n (nuGamma A η 0) := by
  rw [mem_typeSet_iff, bestVertex_fst, bestVertex_snd]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩,
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩, ?_⟩
  have h1 : (ENNReal.ofReal ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)))⁻¹ =
      ENNReal.ofReal ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  have h2 : (ENNReal.ofReal (1 / (2 * (n : ℝ) + 2)))⁻¹ = ENNReal.ofReal (2 * (n : ℝ) + 2) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), one_div, inv_inv]
  rw [h1, h2]
  have hq0 : ENNReal.ofReal (2 * (n : ℝ) + 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine hasLpBoundedness_mono_measure (K := 1) (μ₂ := muA A) ?_ hq0
    (hasLpBoundedness_muA hA hdet)
  simpa only [ENNReal.coe_one, one_smul] using nuZero_le_muA A hη

/-- Pool vertical-$L^2$ off-diagonal vertex for Remark 7: for every real symmetric matrix $A$
(with no nondegeneracy assumption on $\det(2A \pm J)$) and smooth cut-off $\eta$,
$\bigl(\frac{n + 1}{n + 2}, \frac{1}{n + 2}\bigr) \in E_{\nu_0(A, \eta)}$. -/
theorem pool_midVertex_mem_typeSet_nuZero (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    (((n : ℝ) + 1) / ((n : ℝ) + 2), 1 / ((n : ℝ) + 2)) ∈
      typeSet n (nuGamma A η 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha₀ : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  let B₂ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 2
  let K : ℝ := Real.pi ^ ((n : ℝ) / 2) * Real.sqrt ((volume : Measure _) B₂).toReal
  have hmem := mem_typeSet_of_verticalL2 A (nuZero_le_muA A hη) ha₀ (by positivity)
    (fun u C hC hsupp lam hlam ↦
      eLpNorm_verticalFourier_rightConv_nuZero_sq hη u hC hsupp hlam)
  have heq : (((2 : ℝ) * ((n : ℝ) / 2) + 1) / (2 * ((n : ℝ) / 2) + 2),
      1 / (2 * ((n : ℝ) / 2) + 2)) =
      (((n : ℝ) + 1) / ((n : ℝ) + 2), 1 / ((n : ℝ) + 2)) := by
    ext <;> ring_nf
  rwa [heq] at hmem

end Theorem3AndPool

end Papers.arxiv_2001_06936
